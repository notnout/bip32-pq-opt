import Lake
open Lake DSL

package Bip32PqLean where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Bip32PqLean
