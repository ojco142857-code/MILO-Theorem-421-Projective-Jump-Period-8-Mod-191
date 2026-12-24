import Lake
open Lake DSL

package «Teorema421SaltoMod191» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema421SaltoMod191» where
  roots := #[`Teorema421SaltoMod191, `Teorema421SaltoMod191Verificado]
