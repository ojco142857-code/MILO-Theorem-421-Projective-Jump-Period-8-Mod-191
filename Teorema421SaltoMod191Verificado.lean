import Teorema421SaltoMod191
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace MILO.Teorema421Verificado

open MILO.Codigo04B4

/-- Motor 1: Identidad pitagórica 7² + 24² = 25² = 625 y norma exacta (raw n) = 25^(2n) en ZMod 191. -/
theorem norma_exacta_step_y_raw_421 :
    (7 : ℕ) ^ 2 + 24 ^ 2 = 25 ^ 2 ∧
    (∀ z : R × R, (step z).1 ^ 2 + (step z).2 ^ 2 = (25 : R) ^ 2 * (z.1 ^ 2 + z.2 ^ 2)) ∧
    (∀ n : ℕ, (raw n).1 ^ 2 + (raw n).2 ^ 2 = (25 : R) ^ (2 * n)) := by
  have hstep : ∀ z : R × R, (step z).1 ^ 2 + (step z).2 ^ 2 = (25 : R) ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by
    intro z
    simp only [step]
    ring
  refine ⟨by norm_num, hstep, ?_⟩
  intro n
  induction n with
  | zero => simp [raw]
  | succ k ih =>
    change (step (raw k)).1 ^ 2 + (step (raw k)).2 ^ 2 = (25 : R) ^ (2 * (k + 1))
    rw [hstep, ih]
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add]

/-- Motor 2: Homogeneidad de step, composición de escalas y ley iterada raw (8*t + b). -/
theorem linealidad_step_y_salto_iterado_421 :
    (∀ s : R, ∀ z : R × R, step (sc s z) = sc s (step z)) ∧
    (∀ s1 s2 : R, ∀ z : R × R, sc s1 (sc s2 z) = sc (s1 * s2) z) ∧
    (∀ t b : ℕ, raw (8 * t + b) = sc ((-1 : R) ^ t * (25 : R) ^ (8 * t)) (raw b)) := by
  have hlin : ∀ s : R, ∀ z : R × R, step (sc s z) = sc s (step z) := by
    intro s z
    apply Prod.ext <;> simp [step, sc] <;> ring
  have hcomp : ∀ s1 s2 : R, ∀ z : R × R, sc s1 (sc s2 z) = sc (s1 * s2) z := by
    intro s1 s2 z
    apply Prod.ext <;> simp [sc, mul_assoc]
  refine ⟨hlin, hcomp, ?_⟩
  intro t b
  induction t with
  | zero =>
    simp [sc]
  | succ k ih =>
    have he : 8 * (k + 1) + b = (8 * k + b) + 8 := by omega
    rw [he, salto, ih, hcomp]
    congr 1
    rw [pow_succ (-1 : R) k, show 8 * (k + 1) = 8 * k + 8 by omega, pow_add (25 : R)]
    ring

/-- Motor 3: Doble salto positivo raw (n + 16) = sc (25^16) (raw n) y minimalidad proyectiva del salto 8. -/
theorem doble_salto_16_y_orden_proyectivo_8_421 :
    (∀ n : ℕ, raw (n + 16) = sc ((25 : R) ^ 16) (raw n)) ∧
    (∀ k : Fin 8, k.val ≠ 0 → (raw k.val).2 ≠ 0) := by
  refine ⟨?_, by decide⟩
  intro n
  have h16 : n + 16 = (n + 8) + 8 := by omega
  rw [h16, salto, salto, linealidad_step_y_salto_iterado_421.2.1]
  have hs : -(25 : R) ^ 8 * -(25 : R) ^ 8 = (25 : R) ^ 16 := by ring
  rw [hs]

/-- Motor 4: Inercia de 191 en ℤ[i] (x² ≠ -1), aritmética 191 + 1 = 16 * 12 y escala invertible. -/
theorem inercia_191_y_escala_no_nula_421 :
    (∀ x : R, x ^ 2 ≠ (-1 : R)) ∧
    (191 % 4 = 3 ∧ 191 + 1 = 16 * 12) ∧
    ((-(25 : R) ^ 8) = 55 ∧ (25 : R) * 107 = 1) := by
  refine ⟨?_, by norm_num, by decide, by decide⟩
  intro x hx
  have hval : (x.val * x.val) % 191 = 190 := by
    have h1 : (x ^ 2).val = (-1 : R).val := congrArg ZMod.val hx
    have h2 : (-1 : R).val = 190 := by decide
    rw [h2, sq, ZMod.val_mul] at h1
    exact h1
  have htab : ∀ q : Fin 12, ∀ r : Fin 16,
      ((16 * q.val + r.val) * (16 * q.val + r.val)) % 191 ≠ 190 := by decide
  have hq : x.val / 16 < 12 := by have := x.val_lt; omega
  have hr : x.val % 16 < 16 := Nat.mod_lt _ (by decide)
  have hspec := htab ⟨x.val / 16, hq⟩ ⟨x.val % 16, hr⟩
  have hrec : 16 * (x.val / 16) + x.val % 16 = x.val := Nat.div_add_mod x.val 16
  dsimp only at hspec
  rw [hrec] at hspec
  exact hspec hval

/-- Motor 5: Caracterización global exacta de los ceros imaginarios: (raw n).2 = 0 ↔ 8 ∣ n. -/
theorem ceros_imaginarios_mod8_421 (n : ℕ) :
    (raw n).2 = 0 ↔ 8 ∣ n := by
  have hdiv : 8 * (n / 8) + n % 8 = n := Nat.div_add_mod n 8
  have hiter := linealidad_step_y_salto_iterado_421.2.2 (n / 8) (n % 8)
  rw [hdiv] at hiter
  have h2eq : (raw n).2 = ((-1 : R) ^ (n / 8) * (25 : R) ^ (8 * (n / 8))) * (raw (n % 8)).2 := by
    have := congrArg Prod.snd hiter
    simpa [sc] using this
  have hinv : ((-1 : R) ^ (n / 8) * (107 : R) ^ (8 * (n / 8))) *
      ((-1 : R) ^ (n / 8) * (25 : R) ^ (8 * (n / 8))) = 1 := by
    have hneg : (-1 : R) ^ (n / 8) * (-1 : R) ^ (n / 8) = 1 := by
      rw [← mul_pow]
      have : (-1 : R) * (-1 : R) = 1 := by ring
      rw [this, one_pow]
    have h25 : (107 : R) ^ (8 * (n / 8)) * (25 : R) ^ (8 * (n / 8)) = 1 := by
      rw [← mul_pow]
      have : (107 : R) * (25 : R) = 1 := by decide
      rw [this, one_pow]
    calc
      ((-1 : R) ^ (n / 8) * (107 : R) ^ (8 * (n / 8))) *
          ((-1 : R) ^ (n / 8) * (25 : R) ^ (8 * (n / 8)))
          = ((-1 : R) ^ (n / 8) * (-1 : R) ^ (n / 8)) *
            ((107 : R) ^ (8 * (n / 8)) * (25 : R) ^ (8 * (n / 8))) := by ring
      _ = 1 * 1 := by rw [hneg, h25]
      _ = 1 := one_mul 1
  have hlt : n % 8 < 8 := Nat.mod_lt n (by decide)
  constructor
  · intro hz
    have hr0 : (raw (n % 8)).2 = 0 := by
      calc
        (raw (n % 8)).2 = 1 * (raw (n % 8)).2 := (one_mul _).symm
        _ = (((-1 : R) ^ (n / 8) * (107 : R) ^ (8 * (n / 8))) *
              ((-1 : R) ^ (n / 8) * (25 : R) ^ (8 * (n / 8)))) * (raw (n % 8)).2 := by rw [hinv]
        _ = ((-1 : R) ^ (n / 8) * (107 : R) ^ (8 * (n / 8))) *
              (((-1 : R) ^ (n / 8) * (25 : R) ^ (8 * (n / 8))) * (raw (n % 8)).2) := by rw [mul_assoc]
        _ = ((-1 : R) ^ (n / 8) * (107 : R) ^ (8 * (n / 8))) * (raw n).2 := by rw [← h2eq]
        _ = ((-1 : R) ^ (n / 8) * (107 : R) ^ (8 * (n / 8))) * 0 := by rw [hz]
        _ = 0 := mul_zero _
    have hmod0 : n % 8 = 0 := by
      by_contra hne
      exact doble_salto_16_y_orden_proyectivo_8_421.2 ⟨n % 8, hlt⟩ hne hr0
    omega
  · intro hd
    have hmod0 : n % 8 = 0 := by omega
    rw [h2eq, hmod0]
    simp [raw]

/-- Teorema Maestro del paquete 101 (Teorema #421 de MILO). -/
theorem teorema_421_maestro :
    (∀ n : ℕ, raw (n + 8) = sc (-(25 : R) ^ 8) (raw n)) ∧
    (∀ t b : ℕ, raw (8 * t + b) = sc ((-1 : R) ^ t * (25 : R) ^ (8 * t)) (raw b)) ∧
    (∀ n : ℕ, (raw n).1 ^ 2 + (raw n).2 ^ 2 = (25 : R) ^ (2 * n)) ∧
    (∀ n : ℕ, (raw n).2 = 0 ↔ 8 ∣ n) := by
  exact ⟨salto, linealidad_step_y_salto_iterado_421.2.2,
         norma_exacta_step_y_raw_421.2.2, ceros_imaginarios_mod8_421⟩

#print axioms MILO.Codigo04B4.salto
#print axioms norma_exacta_step_y_raw_421
#print axioms linealidad_step_y_salto_iterado_421
#print axioms doble_salto_16_y_orden_proyectivo_8_421
#print axioms inercia_191_y_escala_no_nula_421
#print axioms ceros_imaginarios_mod8_421
#print axioms teorema_421_maestro

end MILO.Teorema421Verificado
