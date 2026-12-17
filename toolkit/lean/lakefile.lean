import Lake
open Lake DSL

package Toolkit where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Toolkit
