import Lake
open Lake DSL

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0-rc2"

package table {
  -- Mathlib is designed for the module system; this package does not use it yet
  allowNonModules := true
}

@[default_target]
lean_lib Table {
  roots := #[`Table]
  globs := #[Glob.submodules `Table]
}

@[test_driver]
lean_lib Tests {
  globs := #[Glob.submodules `Tests]
}
