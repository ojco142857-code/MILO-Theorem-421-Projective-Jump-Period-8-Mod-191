import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace MILO.Codigo04B4

abbrev R := ZMod 191
def step (z : R × R) : R × R := (-7*z.1+24*z.2,-24*z.1-7*z.2)
def raw : Nat → R × R
  | 0 => (1,0)
  | n+1 => step (raw n)
def sc (s : R) (z : R × R) := (s*z.1,s*z.2)

/-- Teorema #421 del Índice Maestro de MILO
    (FORMAL_N3/Codigo04_Bloque4_RaicesYFase.lean, líneas 30-36). -/
theorem salto (n : Nat) : raw (n+8)=sc (-(25:R)^8) (raw n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change step (raw (n+8))=sc _ (step (raw n))
    rw [ih]
    apply Prod.ext <;> simp [step,sc] <;> ring

#print axioms salto

end MILO.Codigo04B4
