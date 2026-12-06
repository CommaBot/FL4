(* Read typed terms and declaration metadata from an Isabelle heap. *)
structure Export_ASpec =
struct

fun quote s =
  let
    fun escape #"\"" = "\\\""
      | escape #"\\" = "\\\\"
      | escape c =
          if Char.ord c < 32 then
            let
              val digits = "0123456789abcdef"
              val n = Char.ord c
            in "\\u00" ^ str (String.sub (digits, n div 16)) ^ str (String.sub (digits, n mod 16)) end
          else str c
  in "\"" ^ String.translate escape s ^ "\"" end

fun array values = "[" ^ commas values ^ "]"
fun object entries = "{" ^ commas (map (fn (k, v) => quote k ^ ":" ^ v) entries) ^ "}"
fun tagged name items = array (quote name :: items)
fun option f = the_default "null" o Option.map f
fun strings ss = array (map quote ss)
fun bool b = if b then "true" else "false"
fun number n = if n < 0 then "-" ^ Int.toString (~ n) else Int.toString n

fun typ (Type (name, args)) = tagged "Type" [quote name, array (map typ args)]
  | typ (TFree (name, sorts)) = tagged "TFree" [quote name, strings sorts]
  | typ (TVar ((name, index), sorts)) = tagged "TVar" [quote name, number index, strings sorts]

fun term (Const (name, T)) = tagged "Const" [quote name, typ T]
  | term (Free (name, T)) = tagged "Free" [quote name, typ T]
  | term (Var ((name, index), T)) = tagged "Var" [quote name, number index, typ T]
  | term (Bound index) = tagged "Bound" [number index]
  | term (Abs (name, T, body)) = tagged "Abs" [quote name, typ T, term body]
  | term (f $ x) = tagged "App" [term f, term x]

fun origin pos =
  object [("file", option quote (Position.file_of pos)),
          ("line", option number (Position.line_of pos)),
          ("offset", option number (Position.offset_of pos))]

fun declaration space name = origin (#pos (Name_Space.the_entry space name))
fun theory_name thy = Context.theory_long_name thy

fun ctr_kind Ctr_Sugar.Datatype = "datatype"
  | ctr_kind Ctr_Sugar.Codatatype = "codatatype"
  | ctr_kind Ctr_Sugar.Record = "record_sugar"
  | ctr_kind Ctr_Sugar.Unknown = "constructor_sugar"

fun classification (Spec_Rules.Equational (Spec_Rules.Primrec _)) = "primrec"
  | classification (Spec_Rules.Equational Spec_Rules.Recdef) = "recdef"
  | classification (Spec_Rules.Equational (Spec_Rules.Primcorec _)) = "primcorec"
  | classification (Spec_Rules.Equational Spec_Rules.Corec) = "corec"
  | classification (Spec_Rules.Equational Spec_Rules.Unknown_Recursion) = "equational"
  | classification Spec_Rules.Inductive = "inductive"
  | classification Spec_Rules.Co_Inductive = "coinductive"
  | classification Spec_Rules.Unknown = "unknown"

fun head_constant t =
  (case Term.head_of t of Const (name, _) => SOME name | _ => NONE)

fun local_to parents space name =
  not (exists (fn parent => Name_Space.declared (space parent) name) parents)

fun read_theory thy =
  let
    val name = theory_name thy
    val parents = Theory.parents_of thy
    val {types, ...} = Type.rep_tsig (Sign.tsig_of thy)
    val consts = #constants (Consts.dest (Sign.consts_of thy))
    val new_types = Name_Space.dest_table types |> filter (local_to parents Sign.type_space o #1)
    val new_consts = consts |> filter (local_to parents Sign.const_space o #1)
    val definitions = Defs.dest_constdefs (map Theory.defs_of parents) (Theory.defs_of thy)
      |> sort (prod_ord string_ord string_ord)
    val rules = Spec_Rules.dest_theory thy
    val record_infos = map_filter (fn (c, _) =>
      Option.map (pair c) (Record.get_info thy c)) new_types
    val constructor_infos = map_filter (fn (c, _) =>
      Option.map (pair c) (Ctr_Sugar.ctr_sugar_of_global thy c)) new_types
    val axioms = Theory.all_axioms_of thy |> filter (local_to parents Theory.axiom_space o #1)
    val dependencies = Locale.dest_dependencies parents thy
    val locales = Locale.get_locales thy |> filter (local_to parents Locale.locale_space)
    val classes = Name_Space.get_names (Sign.class_space thy) |> filter (local_to parents Sign.class_space)
    val facts = Name_Space.get_names (Global_Theory.fact_space thy)
      |> filter (local_to parents Global_Theory.fact_space)
  in
    {thy = thy, new_types = new_types, new_consts = new_consts, definitions = definitions,
     rules = rules, record_infos = record_infos, constructor_infos = constructor_infos,
     axioms = axioms, dependencies = dependencies, locales = locales, classes = classes, facts = facts}
  end

fun definition_props thy axiom_table fact =
  (case Symtab.lookup axiom_table fact of
    SOME prop => ("definitional_axiom", [prop])
  | NONE => ("named_theorem", map Thm.prop_of (Global_Theory.get_thms thy fact)))

fun generated_family name =
  let
    fun has prefix = exists (String.isPrefix prefix) (Long_Name.explode name)
    fun under prefix = String.isPrefix prefix name
  in
    if under "Quickcheck_" orelse under "Random_Pred." orelse under "Random." orelse
       under "Predicate_Compile." orelse has "random_" orelse has "exhaustive_" orelse
       has "full_exhaustive_" orelse has "narrowing_" orelse has "partial_term_of_"
    then SOME "isabelle_generated_quickcheck"
    else if under "Typerep." orelse under "Code_Evaluation." orelse
       has "typerep_" orelse has "term_of_"
    then SOME "isabelle_generated_type_representation"
    else NONE
  end

type reference_audit =
  {omitted: Symtab.set, roots: string Symtab.table, traversed: int,
   candidate_count: int, missing_definitions: (string * string) list}

fun audit_references theories : reference_audit =
  let
    val roots = Unsynchronized.ref Symtab.empty
    val generated_edges = Unsynchronized.ref Symtab.empty
    val traversed = Unsynchronized.ref 0
    val missing_definitions = Unsynchronized.ref []
    val all_candidates = fold
      (fn data => fold (fn (name, _) =>
        if is_some (generated_family name) then Symtab.insert_set name else I) (#new_consts data))
      theories Symtab.empty
    fun candidate name = Symtab.defined all_candidates name
    fun visit owners origin terms =
      let
        val _ = traversed := !traversed + 1
        val refs = build (fold Term.add_const_names terms) |> filter candidate |> distinct (op =)
      in
        if null refs then ()
        else if not (null owners) andalso forall candidate owners
        then generated_edges := fold (fn owner => Symtab.map_default (owner, []) (append refs))
          owners (!generated_edges)
        else roots := fold (fn ref_name => Symtab.default (ref_name, origin)) refs (!roots)
      end
    fun scan {thy, new_types = _, new_consts, definitions, rules, record_infos = _,
        constructor_infos, axioms, dependencies, locales, classes = _, facts = _} =
      let
        val axiom_table = Symtab.make axioms
        val def_names = Symtab.make_set (map #2 definitions)
        fun scan_def (c, fact) =
          (case Exn.capture (definition_props thy axiom_table) fact of
            Exn.Res (_, props) => visit [c] fact props
          | Exn.Exn exn =>
              if Exn.is_interrupt exn then Exn.reraise exn
              else missing_definitions := (c, fact) :: !missing_definitions)
        fun scan_rule ({name, terms, rules, ...}: Spec_Rules.spec_rule) =
          visit (map_filter head_constant terms) name (terms @ map Thm.prop_of rules)
        fun scan_constructor (type_name, {ctrs, casex, discs, selss, ...}: Ctr_Sugar.ctr_sugar) =
          visit [] type_name (ctrs @ [casex] @ discs @ flat selss)
        fun scan_locale ({source, morphism, ...}: Locale.locale_dependency) =
          let
            val (_, params) = Locale.parameters_of thy source
          in
            visit [] source (map (Morphism.term morphism o Free o #1) params)
          end
        fun scan_locale_spec name =
          let val (assumption, definitions) = Locale.specification_of thy name
          in visit [] name (the_list assumption @ definitions) end
      in
        List.app scan_def definitions;
        List.app scan_rule rules;
        List.app scan_constructor constructor_infos;
        List.app scan_locale dependencies;
        List.app scan_locale_spec locales;
        List.app (fn (c, (_, abbrev)) => Option.app (fn t => visit [c] c [t]) abbrev) new_consts;
        List.app (fn (a, p) => if Symtab.defined def_names a then () else visit [] a [p]) axioms
      end
    val _ = List.app scan theories
    fun reachable [] seen = seen
      | reachable ((parent, edge) :: pending) seen =
          if Symtab.defined seen edge then reachable pending seen
          else reachable
            (map (pair edge) (Symtab.lookup_list (!generated_edges) edge) @ pending)
            (Symtab.update (edge, parent) seen)
    val retained = reachable (map swap (Symtab.dest (!roots))) Symtab.empty
    val omitted =
      if null (!missing_definitions)
      then Symtab.fold (fn (c, _) => if Symtab.defined retained c then I else Symtab.insert_set c)
        all_candidates Symtab.empty
      else Symtab.empty
  in
    {omitted = omitted, roots = retained, traversed = !traversed,
     candidate_count = Symtab.size all_candidates, missing_definitions = rev (!missing_definitions)}
  end

fun emit_theory put include_terms audit
    {thy, new_types, new_consts, definitions, rules, record_infos, constructor_infos,
     axioms, dependencies, locales, classes, facts} =
  let
    val name = theory_name thy
    val parents = Theory.parents_of thy
    val axiom_table = Symtab.make axioms
    fun omitted c = exists (fn ({omitted, ...}: reference_audit) => Symtab.defined omitted c) (the_list audit)
    fun skip_group names = not (null names) andalso forall omitted names
    fun names_of ts = map_filter head_constant ts
    val constructors = Symtab.make_set (maps (names_of o #ctrs o #2) constructor_infos)
    val case_operators = Symtab.make_set (map_filter (head_constant o #casex o #2) constructor_infos)
    val record_fields = Symtab.make_set (maps (map #1 o #fields o #2) record_infos)
    val defined_names = Symtab.make_set (map #1 definitions)
    fun bnf_ops bnf =
      names_of (BNF_Def.map_of_bnf bnf :: BNF_Def.pred_of_bnf bnf ::
        BNF_Def.rel_of_bnf bnf :: BNF_Def.sets_of_bnf bnf)
    fun datatype_ops (c, _) =
      let
        val bnf = maps bnf_ops (the_list (BNF_Def.bnf_of_global thy c))
        val recs = map_filter (head_constant o #co_rec)
          (maps (the_list o #fp_co_induct_sugar) (the_list (BNF_FP_Def_Sugar.fp_sugar_of_global thy c)))
        val sizes = map (#1) (the_list (BNF_LFP_Size.size_of_global thy c))
      in
        map (rpair "bnf_boilerplate") bnf @ map (rpair "datatype_recursion") (recs @ sizes)
      end
    fun lhs_name theorem =
      let val (lhs, _) = Logic.dest_equals (Thm.prop_of theorem)
      in head_constant lhs end
      handle TERM _ => NONE
    fun record_ops (_, {ext_def, select_defs, update_defs, defs, ...}: Record.info) =
      map (rpair "record_package") (map_filter lhs_name (ext_def :: select_defs @ update_defs @ defs))
    val package_roles = Symtab.make (distinct (eq_fst (op =))
      (maps datatype_ops constructor_infos @ maps record_ops record_infos))
    fun const_class c =
      (case generated_family c of
        SOME kind => kind
      | NONE =>
          if Symtab.defined constructors c then "datatype_constructor"
          else if Symtab.defined case_operators c then "datatype_case"
          else if Symtab.defined record_fields c then "record_field"
          else if Symtab.defined defined_names c then "defined_constant"
          else "declared_or_abbreviated_constant")
    val fact_space = Global_Theory.fact_space thy
    val axiom_space = Theory.axiom_space thy

    fun row kind fields = put (object (("kind", quote kind) :: ("theory", quote name) :: fields))
    fun constant_entry (c, (T, abbrev)) =
      object [("name", quote c), ("type", typ T),
              ("abbreviation", if omitted c then "null" else option term abbrev),
              ("body_omitted", bool (omitted c)),
              ("source", declaration (Sign.const_space thy) c),
              ("classification", quote (const_class c))]
    fun type_entry (c, decl) =
      object [("name", quote c), ("source", declaration (Sign.type_space thy) c),
        ("declaration",
          (case decl of
            Type.Logical_Type n => tagged "logical" [number n]
          | Type.Abbreviation (args, T, syntactic) =>
              tagged "abbreviation" [strings args, typ T, bool syntactic]
          | Type.Nonterminal => tagged "nonterminal" []))]
    fun record_entry (c, {parent, fields, extension, ...}: Record.info) =
      object [("name", quote c), ("source", declaration (Sign.type_space thy) c),
        ("parent", option (fn (Ts, p) => array [quote p, array (map typ Ts)]) parent),
        ("fields", array (map (fn (f, T) => array [quote f, typ T]) fields)),
        ("extension", array [quote (#1 extension), array (map typ (#2 extension))])]
    fun constructors_entry (c, {kind, ctrs, casex, discs, selss, ...}: Ctr_Sugar.ctr_sugar) =
      object [("name", quote c), ("source", declaration (Sign.type_space thy) c),
        ("constructor_kind", quote (ctr_kind kind)),
        ("constructors", array (map term ctrs)), ("case", term casex),
        ("discriminators", array (map term discs)),
        ("selectors", array (map (array o map term) selss))]
    fun export_rule ({pos, name = rule, rough_classification, terms, rules}: Spec_Rules.spec_rule) =
      let val heads = map_filter head_constant terms in
        row "spec_rule" ([("name", quote rule), ("source", origin pos),
          ("classification", quote (classification rough_classification)), ("heads", strings heads)] @
          (if skip_group heads then [("body_omitted", quote "unreferenced_generated")]
           else [("terms", array (map term terms)), ("propositions", array (map (term o Thm.prop_of) rules))]))
      end
    fun definition_source c fact =
      if Name_Space.declared axiom_space fact then declaration axiom_space fact
      else if Name_Space.declared fact_space fact then declaration fact_space fact
      else declaration (Sign.const_space thy) c
    fun export_definition (c, fact) =
      let
        val content =
          if omitted c then [("provider", quote "unreferenced_generated")]
          else
            (case Exn.capture (definition_props thy axiom_table) fact of
              Exn.Res (provider, props) =>
                [("provider", quote provider), ("propositions", array (map term props))]
            | Exn.Exn exn =>
                if Exn.is_interrupt exn then Exn.reraise exn
                else [("provider", quote "unresolved"), ("error", quote (Runtime.exn_message exn))])
      in row "definition" ([("constant", quote c), ("fact", quote fact),
        ("source", definition_source c fact)] @ content) end
    fun export_dependency ({source, target, prefix, morphism, pos, ...}: Locale.locale_dependency) =
      let
        val (type_params, params) = Locale.parameters_of thy source
        val param_terms = map (Free o #1) params
        val type_params' = fold (Term.add_tfreesT o #2 o #1) params type_params
        fun type_subst v =
          let val T = TFree v; val U = Morphism.typ morphism T
          in if T = U then NONE else SOME (array [typ T, typ U]) end
        fun term_subst t =
          let val u = Morphism.term morphism t
          in if t aconv u then NONE else SOME (array [term t, term u]) end
      in row "locale_dependency"
        [("locale", quote source), ("target", quote target), ("source", origin pos),
         ("prefix", array (map (fn (p, mandatory) => array [quote p, bool mandatory]) prefix)),
         ("type_substitutions", array (map_filter type_subst type_params')),
         ("term_substitutions", array (map_filter term_subst param_terms))]
      end
    fun export_locale locale =
      let val (assumption, definitions) = Locale.specification_of thy locale in
        row "locale" [("name", quote locale),
          ("source", declaration (Locale.locale_space thy) locale),
          ("parameters", array (map (fn ((n, T), _) => array [quote n, typ T]) (Locale.params_of thy locale))),
          ("propositions", array (map term (the_list assumption @ definitions)))]
      end

    val datatype_names = map_filter (fn (c, {kind, ...}: Ctr_Sugar.ctr_sugar) =>
      if kind = Ctr_Sugar.Datatype orelse kind = Ctr_Sugar.Codatatype then SOME c else NONE)
      constructor_infos
    val def_names = distinct (op =) (map #1 definitions)
    val def_fact_names = Symtab.make_set (map #2 definitions)
    val const_names = map #1 new_consts
    val abbreviation_names = map_filter (fn (c, (_, abbrev)) =>
      if is_some abbrev then SOME c else NONE) new_consts

    val _ = row "inventory"
      [("parents", strings (map theory_name parents)),
       ("file", quote (Path.implode (Resources.master_directory thy +
         Path.basic (Context.theory_base_name thy ^ ".thy")))),
       ("datatypes", strings datatype_names), ("records", strings (map #1 record_infos)),
       ("classes", strings classes), ("locales", strings locales), ("named_facts", strings facts),
       ("constant_declarations", strings const_names), ("constant_abbreviations", strings abbreviation_names),
       ("symbol_classes", object (map (fn c => (c, quote (const_class c))) const_names)),
       ("package_roles", object (map (fn (c, role) => (c, quote role)) (Symtab.dest package_roles))),
       ("omitted_generated_bodies", strings (filter omitted const_names)),
       ("definition_facts", array (map (fn (c, f) => array [quote c, quote f]) definitions)),
       ("defined_constants", strings def_names), ("axioms", strings (map #1 axioms)),
       ("non_definition_axioms", strings (map #1 (filter_out (Symtab.defined def_fact_names o #1) axioms))),
       ("spec_rules", array (map (fn ({name, rough_classification, terms, ...}: Spec_Rules.spec_rule) =>
         object [("name", quote name), ("classification", quote (classification rough_classification)),
          ("heads", strings (map_filter head_constant terms))]) rules)),
       ("locale_dependencies", number (length dependencies))]
    val _ =
      if include_terms then
        (List.app (fn t => row "type" [("entry", type_entry t)]) new_types;
         List.app (fn c => row "constant" [("entry", constant_entry c)]) new_consts;
         List.app (fn r => row "record" [("entry", record_entry r)]) record_infos;
         List.app (fn s => row "constructors" [("entry", constructors_entry s)]) constructor_infos;
         List.app export_definition definitions;
         List.app export_rule rules;
         List.app export_dependency dependencies;
         List.app export_locale locales;
         List.app (fn c => row "class"
          [("name", quote c), ("source", declaration (Sign.class_space thy) c),
           ("super_classes", strings (Sorts.super_classes (Sign.classes_of thy) c))]) classes;
         if is_some audit then
           List.app (fn f => row "fact" [("name", quote f), ("source", declaration fact_space f),
             ("body_status", quote (if Symtab.defined def_fact_names f then "reference_definition" else "not_exported"))]) facts
         else ();
         List.app (fn (a, p) =>
           row "axiom" ([("name", quote a), ("source", declaration axiom_space a)] @
             (if is_some audit andalso Symtab.defined def_fact_names a
              then [("body_ref", quote "definition")]
              else [("proposition", term p)]))) axioms)
      else ()
  in () end

fun run_export check_generated root_name slice output =
  let
    val root = Thy_Info.get_theory root_name
    val closure = insert (op =) root_name (map theory_name (Theory.ancestors_of root))
    val _ = List.app (fn name =>
      if member (op =) closure name then () else error ("Slice theory outside root closure: " ^ name)) slice
    val theory_names = filter (member (op =) closure) (Thy_Info.get_names ())
    val _ = if length theory_names = length closure then () else error "Incomplete loaded theory closure"
    val theories = map (read_theory o Thy_Info.get_theory) theory_names
    val audit = if check_generated then SOME (audit_references theories) else NONE
  in
    File_Stream.open_output (fn stream =>
      let fun put row = File_Stream.output stream (row ^ "\n")
        fun summary ({omitted, roots, traversed, candidate_count, missing_definitions}: reference_audit) =
          put (object [("kind", quote "generated_reference_audit"),
            ("scanned_root_and_dependency_groups", number traversed),
            ("candidate_count", number candidate_count),
            ("omitted", strings (Symtab.keys omitted)),
            ("retained", object (map (apsnd quote) (Symtab.dest roots))),
            ("unresolved_definition_facts",
              array (map (fn (c, f) => array [quote c, quote f]) missing_definitions))])
        val _ = Option.app summary audit
      in List.app (fn data =>
        emit_theory put (member (op =) slice (theory_name (#thy data))) audit data) theories end)
      (Path.explode output)
  end

val run = run_export false
val run_audit = run_export true

end;
