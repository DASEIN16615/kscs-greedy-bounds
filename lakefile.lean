import Lake
open Lake DSL

package kscs_greedy_bounds where
  moreLeanArgs := #["-DwarningAsError=true"]
  moreServerOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib KSCS where
  globs := #[.submodules `KSCS]

lean_lib Audit where
  roots := #[`Audit]
