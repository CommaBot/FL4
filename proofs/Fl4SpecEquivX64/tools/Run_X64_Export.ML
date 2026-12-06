local
  val root_name = "ASpec.Syscall_A"
  val theory_list = File.read (Path.explode (getenv "ASPEC_THEORY_LIST"))
  val theories = filter_out (fn s => s = "") (split_lines theory_list)
  val output = getenv "ASPEC_EXPORT_OUTPUT"
in
  val _ = Export_ASpec.run_audit root_name theories output
end
