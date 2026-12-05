module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04101.LinearLowerBound
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weyl–Pauli Operators, Clifford Conjugation, and Stabilizer Fidelity Bias

This module develops the `n`-qubit Weyl–Pauli algebra and stabilizer-fidelity sixth-moment bias
bound needed for the pseudorandom-state distinguisher corollary (`main.tex:190-196`):
- `pauliMat`, `pauliOp`: Hermitian unitary `n`-qubit Weyl–Pauli operators `W_{z,x}` with exact
  trace orthogonality, commutation relations, Pauli expansion (`pauli_expansion_entry`), and
  symplectic Walsh–Hadamard self-duality (`sum_sympSignR_pauliExp_sq`).
- `pureFidelity_pow_six_le_pauliBias` and `stabilizerFidelity_pow_six_le_pauliBias`:
  `F(|ψ⟩)^6 ≤ pauliBias ψ := 2^{-n} ∑_a ⟨ψ|W_a|ψ⟩^6`.
- `pauliBias_ge_of_stabilizerRank`: combining with `thm_fid_vs_rank` gives
  `(e * (2 χ(ψ))^{2 χ(ψ) + 1})^{-6} ≤ pauliBias ψ`.
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset

/-! ### `n`-Qubit Hermitian Weyl–Pauli Operators -/

/-- Phase factor `φ_{z,x}(y)` of the single-qubit Hermitian Pauli operator `W_{z,x}` (`I, Z, X, Y`)
applied to computational basis state `|y⟩`: `W_{z,x} |y⟩ = φ_{z,x}(y) |y ⊕ x⟩`. -/
def pauliBitPhase (z x y : Bool) : ℂ :=
  match z, x with
  | false, false => 1
  | true, false => if y then -1 else 1
  | false, true => 1
  | true, true => if y then -Complex.I else Complex.I

theorem pauliBitPhase_star (z x y : Bool) :
    star (pauliBitPhase z x y) = pauliBitPhase z x (y ^^ x) := by
  cases z <;> cases x <;> cases y <;> simp [pauliBitPhase]

theorem pauliBitPhase_mul_self (z x y : Bool) :
    pauliBitPhase z x (y ^^ x) * pauliBitPhase z x y = 1 := by
  cases z <;> cases x <;> cases y <;> simp [pauliBitPhase]

theorem pauliBitPhase_conj_sign (z x y : Bool) :
    star (pauliBitPhase z x y) = (if z && x then -1 else 1) * pauliBitPhase z x y := by
  cases z <;> cases x <;> cases y <;> simp [pauliBitPhase]

/-- Phase factor for multiplying two single-qubit Paulis:
`W_{z₁,x₁} W_{z₂,x₂} = ω W_{z₁⊕z₂,x₁⊕x₂}`. -/
def pauliBitMulPhase (z₁ x₁ z₂ x₂ : Bool) : ℂ :=
  pauliBitPhase z₁ x₁ x₂ * pauliBitPhase z₂ x₂ false *
    star (pauliBitPhase (z₁ ^^ z₂) (x₁ ^^ x₂) false)

theorem pauliBitPhase_mul_eq (z₁ x₁ z₂ x₂ y : Bool) :
    pauliBitPhase z₁ x₁ (y ^^ x₂) * pauliBitPhase z₂ x₂ y =
      pauliBitMulPhase z₁ x₁ z₂ x₂ * pauliBitPhase (z₁ ^^ z₂) (x₁ ^^ x₂) y := by
  cases z₁ <;> cases x₁ <;> cases z₂ <;> cases x₂ <;> cases y <;>
    simp [pauliBitMulPhase, pauliBitPhase]

theorem pauliBitMulPhase_comm (z₁ x₁ z₂ x₂ : Bool) :
    pauliBitMulPhase z₁ x₁ z₂ x₂ =
      (if (z₁ && x₂) ^^ (x₁ && z₂) then -1 else 1) * pauliBitMulPhase z₂ x₂ z₁ x₁ := by
  cases z₁ <;> cases x₁ <;> cases z₂ <;> cases x₂ <;> simp [pauliBitMulPhase, pauliBitPhase]

theorem pauliBitMulPhase_self (z x : Bool) : pauliBitMulPhase z x z x = 1 := by
  cases z <;> cases x <;> simp [pauliBitMulPhase, pauliBitPhase]

/-- Symplectic commutation sign `(-1)^{⟨a, b⟩_s}` between two `n`-qubit Pauli indices
`a, b : (Fin n → Bool) × (Fin n → Bool)`. -/
def sympSign {n : ℕ} (a b : (Fin n → Bool) × (Fin n → Bool)) : ℂ :=
  ∏ i : Fin n, if (a.1 i && b.2 i) ^^ (a.2 i && b.1 i) then -1 else 1

/-- Real symplectic commutation sign `(-1)^{⟨a, b⟩_s} ∈ {1, -1}`. -/
def sympSignR {n : ℕ} (a b : (Fin n → Bool) × (Fin n → Bool)) : ℝ :=
  ∏ i : Fin n, if (a.1 i && b.2 i) ^^ (a.2 i && b.1 i) then -1 else 1

/-- Complex-conjugation sign `(-1)^{|a.1 ∧ a.2|}` (`W_a^* = conjSign a • W_a`). -/
def conjSignR {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) : ℝ :=
  ∏ i : Fin n, if a.1 i && a.2 i then -1 else 1

theorem sympSign_eq_ofReal {n : ℕ} (a b : (Fin n → Bool) × (Fin n → Bool)) :
    sympSign a b = (sympSignR a b : ℂ) := by
  simp only [sympSign, sympSignR, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases (a.1 i && b.2 i) ^^ (a.2 i && b.1 i) <;> simp

theorem sympSignR_comm {n : ℕ} (a b : (Fin n → Bool) × (Fin n → Bool)) :
    sympSignR a b = sympSignR b a := by
  simp only [sympSignR]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Bool.xor_comm, Bool.and_comm (a.2 i), Bool.and_comm (a.1 i)]

theorem sympSignR_xor_left {n : ℕ} (a₁ a₂ b : (Fin n → Bool) × (Fin n → Bool)) :
    sympSignR (fun i ↦ a₁.1 i ^^ a₂.1 i, fun i ↦ a₁.2 i ^^ a₂.2 i) b =
      sympSignR a₁ b * sympSignR a₂ b := by
  simp only [sympSignR, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h : ∀ p₁ p₂ q₁ q₂ r₁ r₂ : Bool,
      (if ((p₁ ^^ p₂) && r₂) ^^ ((q₁ ^^ q₂) && r₁) then (-1 : ℝ) else 1) =
        (if (p₁ && r₂) ^^ (q₁ && r₁) then -1 else 1) *
          (if (p₂ && r₂) ^^ (q₂ && r₁) then -1 else 1) := by
    intro p₁ p₂ q₁ q₂ r₁ r₂
    cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;> cases r₁ <;> cases r₂ <;> norm_num
  exact h (a₁.1 i) (a₂.1 i) (a₁.2 i) (a₂.2 i) (b.1 i) (b.2 i)

theorem sympSignR_xor_right {n : ℕ} (a b₁ b₂ : (Fin n → Bool) × (Fin n → Bool)) :
    sympSignR a (fun i ↦ b₁.1 i ^^ b₂.1 i, fun i ↦ b₁.2 i ^^ b₂.2 i) =
      sympSignR a b₁ * sympSignR a b₂ := by
  rw [sympSignR_comm a, sympSignR_xor_left, sympSignR_comm b₁ a, sympSignR_comm b₂ a]

theorem conjSignR_sq {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) :
    conjSignR a * conjSignR a = 1 := by
  simp only [conjSignR, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  cases a.1 i <;> cases a.2 i <;> norm_num

theorem sum_sympSignR {n : ℕ} (u v : (Fin n → Bool) × (Fin n → Bool)) :
    ∑ a : (Fin n → Bool) × (Fin n → Bool), sympSignR a u * sympSignR a v =
      if u = v then (2 : ℝ) ^ (2 * n) else 0 := by
  have hprod :
      ∑ a : (Fin n → Bool) × (Fin n → Bool), sympSignR a u * sympSignR a v =
        ∏ i : Fin n,
          ∑ p : Bool × Bool,
            (if (p.1 && (u.2 i ^^ v.2 i)) ^^ (p.2 && (u.1 i ^^ v.1 i)) then (-1 : ℝ) else 1) := by
    let e : (Fin n → Bool × Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
      { toFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
        invFun := fun a i ↦ (a.1 i, a.2 i)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.sum_comp, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, sympSignR, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h : ∀ p₁ p₂ u₁ u₂ v₁ v₂ : Bool,
        (if (p₁ && u₂) ^^ (p₂ && u₁) then (-1 : ℝ) else 1) *
            (if (p₁ && v₂) ^^ (p₂ && v₁) then -1 else 1) =
          if (p₁ && (u₂ ^^ v₂)) ^^ (p₂ && (u₁ ^^ v₁)) then -1 else 1 := by
      intro p₁ p₂ u₁ u₂ v₁ v₂
      cases p₁ <;> cases p₂ <;> cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;> norm_num
    exact h (f i).1 (f i).2 (u.1 i) (u.2 i) (v.1 i) (v.2 i)
  rw [hprod]
  have hsingle (i : Fin n) :
      (∑ p : Bool × Bool,
          if (p.1 && (u.2 i ^^ v.2 i)) ^^ (p.2 && (u.1 i ^^ v.1 i)) then (-1 : ℝ) else 1) =
        if u.1 i = v.1 i ∧ u.2 i = v.2 i then 4 else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    cases u.1 i <;> cases u.2 i <;> cases v.1 i <;> cases v.2 i <;> norm_num
  simp_rw [hsingle]
  by_cases huv : u = v
  · subst huv
    simp only [and_self, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [pow_mul]
    norm_num
  · rw [ite_eq_right huv]
    have hex : ∃ i : Fin n, ¬ (u.1 i = v.1 i ∧ u.2 i = v.2 i) := by
      by_contra h
      push Not at h
      apply huv
      exact Prod.ext (funext fun i ↦ (h i).1) (funext fun i ↦ (h i).2)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- The `n`-qubit Hermitian Weyl–Pauli matrix `W_{z,x}`. -/
def pauliMat {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun u y ↦ if u = fun i ↦ y i ^^ a.2 i then ∏ i : Fin n, pauliBitPhase (a.1 i) (a.2 i) (y i)
    else 0

theorem pauliMat_isHermitian {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) :
    (pauliMat a).conjTranspose = pauliMat a := by
  ext u y
  simp only [Matrix.conjTranspose_apply, pauliMat]
  have heq : (y = fun i ↦ u i ^^ a.2 i) ↔ (u = fun i ↦ y i ^^ a.2 i) := by
    constructor <;> intro h <;> funext i <;> simp [h]
  by_cases h : u = fun i ↦ y i ^^ a.2 i
  · have h' : y = fun i ↦ u i ^^ a.2 i := heq.mpr h
    rw [ite_eq_left h', ite_eq_left h, star_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pauliBitPhase_star]
    have hui : u i = (y i ^^ a.2 i) := congrFun h i
    rw [hui, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · have h' : y ≠ fun i ↦ u i ^^ a.2 i := fun h1 ↦ h (heq.mp h1)
    rw [ite_eq_right h', ite_eq_right h, star_zero]

theorem pauliMat_mul {n : ℕ} (a b : (Fin n → Bool) × (Fin n → Bool)) :
    pauliMat a * pauliMat b =
      (∏ i : Fin n, pauliBitMulPhase (a.1 i) (a.2 i) (b.1 i) (b.2 i)) •
        pauliMat (fun i ↦ a.1 i ^^ b.1 i, fun i ↦ a.2 i ^^ b.2 i) := by
  ext u y
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliMat]
  let w : Fin n → Bool := fun i ↦ y i ^^ b.2 i
  rw [Finset.sum_eq_single w]
  · simp only [w, ↓reduceIte]
    have hcond : (u = fun i ↦ (y i ^^ b.2 i) ^^ a.2 i) ↔ (u = fun i ↦ y i ^^ (a.2 i ^^ b.2 i)) := by
      have : (fun i ↦ (y i ^^ b.2 i) ^^ a.2 i) = fun i ↦ y i ^^ (a.2 i ^^ b.2 i) :=
        funext fun i ↦ by cases y i <;> cases a.2 i <;> cases b.2 i <;> rfl
      rw [this]
    by_cases h : u = fun i ↦ y i ^^ (a.2 i ^^ b.2 i)
    · have h' : u = fun i ↦ (y i ^^ b.2 i) ^^ a.2 i := hcond.mpr h
      rw [ite_eq_left h', ite_eq_left h, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ pauliBitPhase_mul_eq _ _ _ _ _
    · have h' : u ≠ fun i ↦ (y i ^^ b.2 i) ^^ a.2 i := fun h1 ↦ h (hcond.mp h1)
      rw [ite_eq_right h', ite_eq_right h, zero_mul, mul_zero]
  · intro z _ hzw
    rw [ite_eq_right hzw, mul_zero]
  · intro h; exact absurd (Finset.mem_univ w) h

theorem pauliMat_mul_self {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) :
    pauliMat a * pauliMat a = 1 := by
  rw [pauliMat_mul]
  have hph : (∏ i : Fin n, pauliBitMulPhase (a.1 i) (a.2 i) (a.1 i) (a.2 i)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ pauliBitMulPhase_self _ _
  rw [hph, one_smul]
  ext u y
  simp only [pauliMat, Bool.xor_self, Bool.xor_false, Matrix.one_apply]
  by_cases h : u = y
  · subst h
    simp [pauliBitPhase]
  · simp [h]

theorem pauliMat_comm {n : ℕ} (a b : (Fin n → Bool) × (Fin n → Bool)) :
    pauliMat a * pauliMat b = sympSign a b • (pauliMat b * pauliMat a) := by
  rw [pauliMat_mul, pauliMat_mul, smul_smul]
  have hidx : ((fun i ↦ a.1 i ^^ b.1 i), (fun i ↦ a.2 i ^^ b.2 i)) =
      ((fun i ↦ b.1 i ^^ a.1 i), (fun i ↦ b.2 i ^^ a.2 i)) :=
    Prod.ext (funext fun i ↦ Bool.xor_comm _ _) (funext fun i ↦ Bool.xor_comm _ _)
  rw [hidx]
  congr 1
  simp only [sympSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ pauliBitMulPhase_comm _ _ _ _

theorem pauliMat_mem_unitaryGroup {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) :
    pauliMat a ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hH : star (pauliMat a) = pauliMat a := pauliMat_isHermitian a
  rw [hH]
  exact pauliMat_mul_self a

/-- The `n`-qubit Pauli operator as an element of `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
def pauliOp {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliMat a, pauliMat_mem_unitaryGroup a⟩

theorem unitaryEquiv_pauliOp_apply {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool))
    (ψ : Qubits n) (u : Fin n → Bool) :
    (unitaryEquiv (pauliOp a) ψ).ofLp u =
      (∏ i : Fin n, pauliBitPhase (a.1 i) (a.2 i) (u i ^^ a.2 i)) *
        ψ.ofLp (fun i ↦ u i ^^ a.2 i) := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  let y₀ : Fin n → Bool := fun i ↦ u i ^^ a.2 i
  rw [Finset.sum_eq_single y₀]
  · change pauliMat a u y₀ * ψ.ofLp y₀ = _
    have hu : u = fun i ↦ y₀ i ^^ a.2 i := funext fun i ↦ by simp [y₀]
    dsimp only [pauliMat]
    rw [ite_eq_left hu]
  · intro y _ hy
    change pauliMat a u y * ψ.ofLp y = 0
    have hne : u ≠ fun i ↦ y i ^^ a.2 i := by
      intro h; apply hy; funext i; simp [y₀, h]
    simp [pauliMat, hne]
  · intro h; exact absurd (Finset.mem_univ y₀) h

theorem pauliMat_trace {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) :
    (pauliMat a).trace = if a = (fun _ ↦ false, fun _ ↦ false) then (2 : ℂ) ^ n else 0 := by
  rw [Matrix.trace]
  by_cases ha : a = (fun _ ↦ false, fun _ ↦ false)
  · subst ha
    simp only [Matrix.diag_apply, pauliMat, Bool.xor_false, ↓reduceIte, pauliBitPhase,
      Finset.prod_const_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right ha]
    by_cases hx : a.2 = fun _ ↦ false
    · have hz : a.1 ≠ fun _ ↦ false := fun h ↦ ha (Prod.ext h hx)
      have hex : ∃ i₀ : Fin n, a.1 i₀ = true := by
        by_contra h; push Not at h
        exact hz (funext fun i ↦ Bool.eq_false_iff.mpr (h i))
      rcases hex with ⟨i₀, hi₀⟩
      let f : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun y ↦ Function.update y i₀ (!y i₀)
          invFun := fun y ↦ Function.update y i₀ (!y i₀)
          left_inv := fun y ↦ funext fun i ↦ by
            by_cases hi : i = i₀
            · subst hi; simp
            · simp [Function.update_of_ne hi]
          right_inv := fun y ↦ funext fun i ↦ by
            by_cases hi : i = i₀
            · subst hi; simp
            · simp [Function.update_of_ne hi] }
      have hneg (y : Fin n → Bool) : (pauliMat a).diag (f y) = -(pauliMat a).diag y := by
        simp only [Matrix.diag_apply, pauliMat, hx, Bool.xor_false, ↓reduceIte]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        have hrest :
            ∏ i ∈ Finset.univ.erase i₀, pauliBitPhase (a.1 i) false (f y i) =
              ∏ i ∈ Finset.univ.erase i₀, pauliBitPhase (a.1 i) false (y i) :=
          Finset.prod_congr rfl fun i hi ↦ by
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp [f, Function.update_of_ne hne]
        rw [hrest, ← neg_mul]
        congr 1
        have hfy : f y i₀ = !y i₀ := by simp [f]
        rw [hfy, hi₀]
        cases y i₀ <;> simp [pauliBitPhase]
      have hsum : ∑ y, (pauliMat a).diag y = -∑ y, (pauliMat a).diag y := by
        calc ∑ y, (pauliMat a).diag y = ∑ y, (pauliMat a).diag (f y) := (f.sum_comp _).symm
          _ = ∑ y, -(pauliMat a).diag y := Finset.sum_congr rfl fun y _ ↦ hneg y
          _ = -∑ y, (pauliMat a).diag y := by rw [Finset.sum_neg_distrib]
      have h2 : (2 : ℂ) * ∑ y, (pauliMat a).diag y = 0 := by linear_combination hsum
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp only [Matrix.diag_apply, pauliMat]
      have hne : y ≠ fun i ↦ y i ^^ a.2 i := by
        intro h; apply hx; funext i
        have hi := congrFun h i
        cases hy : y i <;> cases ha2 : a.2 i <;> simp [hy, ha2] at hi ⊢
      simp [hne]

theorem pauliMat_trace_mul {n : ℕ} (a b : (Fin n → Bool) × (Fin n → Bool)) :
    (pauliMat a * pauliMat b).trace = if a = b then (2 : ℂ) ^ n else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [pauliMat_mul_self, ite_eq_left rfl, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hab, pauliMat_mul, Matrix.trace_smul, pauliMat_trace]
    have hne : ((fun i ↦ a.1 i ^^ b.1 i), (fun i ↦ a.2 i ^^ b.2 i)) ≠
        (fun _ ↦ false, fun _ ↦ false) := by
      intro h
      apply hab
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext
        (funext fun i ↦ by
          have hi := congrFun h1 i
          cases ha1 : a.1 i <;> cases hb1 : b.1 i <;> simp [ha1, hb1] at hi ⊢)
        (funext fun i ↦ by
          have hi := congrFun h2 i
          cases ha2 : a.2 i <;> cases hb2 : b.2 i <;> simp [ha2, hb2] at hi ⊢)
    simp [hne]

/-- Real Pauli expectation `⟨ψ | W_a | ψ⟩ ∈ ℝ`. -/
noncomputable def pauliExp {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) (ψ : Qubits n) : ℝ :=
  (inner ℂ ψ (unitaryEquiv (pauliOp a) ψ)).re

/-- Sixth-moment Pauli bias `B_n(ψ) = 2^{-n} ∑_a ⟨ψ | W_a | ψ⟩^6`. -/
noncomputable def pauliBias {n : ℕ} (ψ : Qubits n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ a : (Fin n → Bool) × (Fin n → Bool), pauliExp a ψ ^ 6

theorem inner_pauliOp_eq_ofReal {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) (ψ : Qubits n) :
    inner ℂ ψ (unitaryEquiv (pauliOp a) ψ) = (pauliExp a ψ : ℂ) := by
  have hconj : star (inner ℂ ψ (unitaryEquiv (pauliOp a) ψ)) =
      inner ℂ ψ (unitaryEquiv (pauliOp a) ψ) := by
    rw [Complex.star_def, inner_conj_symm]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      unitaryEquiv_apply, dotProduct, dotProduct]
    have h1 : ∀ x, ψ.ofLp x * star ((pauliMat a *ᵥ ψ.ofLp) x) =
        ∑ y, ψ.ofLp x * star (pauliMat a x y) * star (ψ.ofLp y) := fun x ↦ by
      rw [mulVec, dotProduct, star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [star_mul, mul_comm (star (ψ.ofLp y)), mul_assoc]
    have h2 : ∀ y, (pauliMat a *ᵥ ψ.ofLp) y * star (ψ.ofLp y) =
        ∑ x, pauliMat a y x * ψ.ofLp x * star (ψ.ofLp y) := fun y ↦ by
      rw [mulVec, dotProduct, Finset.sum_mul]
    simp only [Pi.star_apply]
    change ∑ x, ψ.ofLp x * star ((pauliMat a *ᵥ ψ.ofLp) x) =
      ∑ y, (pauliMat a *ᵥ ψ.ofLp) y * star (ψ.ofLp y)
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    have hH : star (pauliMat a x y) = pauliMat a y x := by
      have := congrFun (congrFun (pauliMat_isHermitian a) y) x
      simpa [Matrix.conjTranspose_apply] using this
    rw [hH]
    ring
  have him : (inner ℂ ψ (unitaryEquiv (pauliOp a) ψ)).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rfl
  · simp [him]

/-- Exact Pauli expansion of `|ψ⟩⟨ψ|`: `2^n ψ_u ψ_v^* = ∑_a ⟨ψ|W_a|ψ⟩ (W_a)_{u,v}`. -/
theorem pauli_expansion_entry {n : ℕ} (ψ : Qubits n) (u v : Fin n → Bool) :
    ∑ a : (Fin n → Bool) × (Fin n → Bool), (pauliExp a ψ : ℂ) * pauliMat a u v =
      (2 : ℂ) ^ n * (ψ.ofLp u * star (ψ.ofLp v)) := by
  rw [Fintype.sum_prod_type]
  let x₀ : Fin n → Bool := fun i ↦ u i ^^ v i
  have hinner_sum (z x : Fin n → Bool) :
      (pauliExp (z, x) ψ : ℂ) =
        ∑ w : Fin n → Bool,
          (∏ i : Fin n, pauliBitPhase (z i) (x i) (w i ^^ x i)) *
            ψ.ofLp (fun i ↦ w i ^^ x i) * star (ψ.ofLp w) := by
    rw [← inner_pauliOp_eq_ofReal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [unitaryEquiv_pauliOp_apply, Pi.star_apply]
  simp_rw [hinner_sum, pauliMat]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single x₀]
  · have hux : u = fun i ↦ v i ^^ x₀ i := funext fun i ↦ by
      simp [x₀]; cases u i <;> cases v i <;> rfl
    simp only [hux, ↓reduceIte]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm (w : Fin n → Bool) :
        ∑ z : Fin n → Bool,
            (∏ i, pauliBitPhase (z i) (x₀ i) (w i ^^ x₀ i)) *
              ψ.ofLp (fun i ↦ w i ^^ x₀ i) * star (ψ.ofLp w) *
              (∏ i, pauliBitPhase (z i) (x₀ i) (v i)) =
          (if w = v then (2 : ℂ) ^ n else 0) *
            (ψ.ofLp (fun i ↦ w i ^^ x₀ i) * star (ψ.ofLp w)) := by
      have hfactor :
          ∑ z : Fin n → Bool,
              (∏ i, pauliBitPhase (z i) (x₀ i) (w i ^^ x₀ i)) *
                ψ.ofLp (fun i ↦ w i ^^ x₀ i) * star (ψ.ofLp w) *
                (∏ i, pauliBitPhase (z i) (x₀ i) (v i)) =
            (∑ z : Fin n → Bool,
                ∏ i, pauliBitPhase (z i) (x₀ i) (w i ^^ x₀ i) *
                  pauliBitPhase (z i) (x₀ i) (v i)) *
              (ψ.ofLp (fun i ↦ w i ^^ x₀ i) * star (ψ.ofLp w)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.prod_mul_distrib]
        ring
      rw [hfactor]
      congr 1
      rw [← Fintype.prod_sum
        (f := fun i b ↦ pauliBitPhase b (x₀ i) (w i ^^ x₀ i) * pauliBitPhase b (x₀ i) (v i))]
      have hbit (i : Fin n) :
          (∑ b : Bool, pauliBitPhase b (x₀ i) (w i ^^ x₀ i) * pauliBitPhase b (x₀ i) (v i)) =
            if w i = v i then 2 else 0 := by
        simp only [Fintype.sum_bool]
        cases x₀ i <;> cases w i <;> cases v i <;> simp [pauliBitPhase] <;> ring
      simp_rw [hbit]
      by_cases hwv : w = v
      · subst hwv
        simp
      · rw [ite_eq_right hwv]
        have hex : ∃ i, w i ≠ v i := by
          by_contra h; push Not at h; exact hwv (funext h)
        rcases hex with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp_rw [hterm]
    rw [Finset.sum_eq_single v]
    · simp only [↓reduceIte, ← hux]
    · intro w _ hwv; simp [hwv]
    · intro h; exact absurd (Finset.mem_univ v) h
  · intro x _ hx
    have hne : u ≠ fun i ↦ v i ^^ x i := by
      intro h; apply hx; funext i
      have hi := congrFun h i
      cases hu : u i <;> cases hv : v i <;> cases hx' : x i <;> simp [x₀, hu, hv, hx'] at hi ⊢
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ x₀) h

/-- Self-duality of `c_a^2` under the symplectic Walsh–Hadamard transform:
`2^{-n} ∑_c (-1)^{⟨c, u⟩_s} c_c^2 = c_u^2`. -/
theorem sum_sympSignR_pauliExp_sq {n : ℕ} (ψ : Qubits n)
    (u : (Fin n → Bool) × (Fin n → Bool)) :
    ∑ c : (Fin n → Bool) × (Fin n → Bool), sympSignR c u * pauliExp c ψ ^ 2 =
      (2 : ℝ) ^ n * pauliExp u ψ ^ 2 := by
  suffices hC :
      (∑ c : (Fin n → Bool) × (Fin n → Bool), sympSign c u * (pauliExp c ψ : ℂ) ^ 2) =
        (((2 : ℝ) ^ n * pauliExp u ψ ^ 2 : ℝ) : ℂ) by
    have hre := congrArg Complex.re hC
    simp only [sympSign_eq_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.ofReal_re] at hre
    exact hre
  push_cast
  let ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun x y ↦ ψ.ofLp x * star (ψ.ofLp y)
  have hρ_exp : (2 : ℂ) ^ n • ρ =
      ∑ c : (Fin n → Bool) × (Fin n → Bool), (pauliExp c ψ : ℂ) • pauliMat c := by
    ext x y
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ρ]
    exact (pauli_expansion_entry ψ x y).symm
  -- Compute `Tr(W_u (2^n ρ) W_u (2^n ρ))` in two ways.
  have hlhs : (pauliMat u * ((2 : ℂ) ^ n • ρ) * pauliMat u * ((2 : ℂ) ^ n • ρ)).trace =
      (2 : ℂ) ^ (2 * n) * (pauliExp u ψ : ℂ) ^ 2 := by
    have htr_direct : (pauliMat u * ρ * pauliMat u * ρ).trace = (pauliExp u ψ : ℂ) ^ 2 := by
      have h1 : (pauliExp u ψ : ℂ) = ∑ x, ∑ y, star (ψ.ofLp x) * pauliMat u x y * ψ.ofLp y := by
        rw [← inner_pauliOp_eq_ofReal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          unitaryEquiv_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change (pauliMat u *ᵥ ψ.ofLp) x * star (ψ.ofLp x) = _
        rw [mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      have hstep : (pauliMat u * ρ * pauliMat u * ρ).trace =
          ∑ x, ∑ z, ∑ y, ∑ w,
            pauliMat u x w * (ψ.ofLp w * star (ψ.ofLp y)) * pauliMat u y z *
              (ψ.ofLp z * star (ψ.ofLp x)) := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
        dsimp only [ρ]
      rw [hstep, h1, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      calc ∑ z, ∑ y, ∑ w,
              pauliMat u x w * (ψ.ofLp w * star (ψ.ofLp y)) * pauliMat u y z *
                (ψ.ofLp z * star (ψ.ofLp x))
          = ∑ y, ∑ z, ∑ w,
              pauliMat u x w * (ψ.ofLp w * star (ψ.ofLp y)) * pauliMat u y z *
                (ψ.ofLp z * star (ψ.ofLp x)) := Finset.sum_comm
        _ = ∑ y, ∑ z, ∑ w,
              (star (ψ.ofLp x) * pauliMat u x w * ψ.ofLp w) *
                (star (ψ.ofLp y) * pauliMat u y z * ψ.ofLp z) := by
            refine Finset.sum_congr rfl fun y _ ↦
              Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
    calc (pauliMat u * ((2 : ℂ) ^ n • ρ) * pauliMat u * ((2 : ℂ) ^ n • ρ)).trace
        = ((2 : ℂ) ^ n * (2 : ℂ) ^ n) * (pauliMat u * ρ * pauliMat u * ρ).trace := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_smul]
      _ = (2 : ℂ) ^ (2 * n) * (pauliExp u ψ : ℂ) ^ 2 := by
          rw [htr_direct, two_mul, pow_add]
  have hrhs : (pauliMat u * ((2 : ℂ) ^ n • ρ) * pauliMat u * ((2 : ℂ) ^ n • ρ)).trace =
      (2 : ℂ) ^ n * ∑ c, sympSign c u * (pauliExp c ψ : ℂ) ^ 2 := by
    rw [hρ_exp]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single c]
    · have hcomm : pauliMat u * pauliMat c * pauliMat u = sympSign c u • pauliMat c := by
        rw [pauliMat_comm u c, Matrix.smul_mul, Matrix.mul_assoc, pauliMat_mul_self, Matrix.mul_one,
          sympSign_eq_ofReal, sympSignR_comm, ← sympSign_eq_ofReal]
      rw [hcomm, Matrix.smul_mul, Matrix.trace_smul, pauliMat_trace_mul, ite_eq_left rfl,
        smul_eq_mul]
      ring
    · intro d _ hdc
      have hcomm : pauliMat u * pauliMat d * pauliMat u = sympSign d u • pauliMat d := by
        rw [pauliMat_comm u d, Matrix.smul_mul, Matrix.mul_assoc, pauliMat_mul_self, Matrix.mul_one,
          sympSign_eq_ofReal, sympSignR_comm, ← sympSign_eq_ofReal]
      rw [hcomm, Matrix.smul_mul, Matrix.trace_smul, pauliMat_trace_mul, ite_eq_right hdc,
        smul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ c) h
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have heq : (2 : ℂ) ^ n * ∑ c, sympSign c u * (pauliExp c ψ : ℂ) ^ 2 =
      (2 : ℂ) ^ n * ((2 : ℂ) ^ n * (pauliExp u ψ : ℂ) ^ 2) := by
    rw [← hrhs, hlhs, two_mul, pow_add, mul_assoc]
  exact mul_left_cancel₀ h2n heq

/-! ### Clifford Conjugation of Paulis and Stabilizer Fidelity Sixth-Moment Bound -/

private theorem gateS_conj_pauliBit (z x : Bool) :
    ∃ (s : Bool) (z' x' : Bool),
      x' = x ∧
        ∀ y : Bool,
          (if y then Complex.I else 1) * pauliBitPhase z x (y ^^ x) *
            (if y ^^ x then -Complex.I else 1) =
            (if s then -1 else 1) * pauliBitPhase z' x' (y ^^ x') := by
  cases z <;> cases x
  · exact ⟨false, false, false, rfl, fun y ↦ by cases y <;> simp [pauliBitPhase]⟩
  · exact ⟨false, true, true, rfl, fun y ↦ by cases y <;> simp [pauliBitPhase]⟩
  · exact ⟨false, true, false, rfl, fun y ↦ by cases y <;> simp [pauliBitPhase]⟩
  · exact ⟨true, false, true, rfl, fun y ↦ by cases y <;> simp [pauliBitPhase]⟩

private theorem gateH_conj_pauliBit_aux (z0 x0 u0 : Bool) (R ψ₀ ψ₁ : ℂ) :
    (2 : ℂ)⁻¹ *
        (pauliBitPhase z0 x0 (false ^^ x0) * (ψ₀ + (if false ^^ x0 then -1 else 1) * ψ₁) +
          (if u0 then -1 else 1) * pauliBitPhase z0 x0 (true ^^ x0) *
            (ψ₀ + (if true ^^ x0 then -1 else 1) * ψ₁)) * R =
      (if z0 && x0 then (-1 : ℂ) else 1) *
        (pauliBitPhase x0 z0 (u0 ^^ z0) * R * if u0 ^^ z0 then ψ₁ else ψ₀) := by
  cases z0 <;> cases x0 <;> cases u0 <;> simp [pauliBitPhase] <;> ring

private theorem clifford_conj_pauliMat {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : U ∈ cliffordGroup n) :
    ∀ a : (Fin n → Bool) × (Fin n → Bool),
      ∃ (s : Bool) (b : (Fin n → Bool) × (Fin n → Bool)),
        (U : Matrix _ _ ℂ) * pauliMat a * star (U : Matrix _ _ ℂ) =
          (if s then (-1 : ℂ) else 1) • pauliMat b := by
  refine Submonoid.closure_induction
    (motive := fun (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) _ ↦
      ∀ a, ∃ (s : Bool) (b : (Fin n → Bool) × (Fin n → Bool)),
        (U : Matrix _ _ ℂ) * pauliMat a * star (U : Matrix _ _ ℂ) =
          (if s then (-1 : ℂ) else 1) • pauliMat b)
    (mem := fun U hU a ↦ ?_)
    (one := fun a ↦ ⟨false, a, by simp⟩)
    (mul := fun U V _ _ ihU ihV a ↦ ?_)
    (mem_submonoid_closure_cliffordGenerators hU)
  · rcases (mem_cliffordGenerators_iff U).mp hU with ⟨A, rfl⟩ | ⟨A, rfl⟩ | ⟨A, rfl⟩
    · -- Generator `S` on qubit `A 0`.
      let i₀ : Fin n := A 0
      obtain ⟨s, z', x', hx', hs⟩ := gateS_conj_pauliBit (a.1 i₀) (a.2 i₀)
      refine ⟨s, (Function.update a.1 i₀ z', Function.update a.2 i₀ x'), ?_⟩
      ext u y
      have hS_apply (p q : Fin n → Bool) :
          (place A gateS : Matrix _ _ ℂ) p q =
            if p = q then (if p i₀ then Complex.I else 1) else 0 := by
        rw [place_apply]
        by_cases hpq : p = q
        · subst hpq
          rw [ite_eq_left (fun _ _ ↦ rfl), ite_eq_left rfl, gateS_apply]
          simp [i₀]
        · rw [ite_eq_right hpq]
          split_ifs with h
          · rw [gateS_apply]
            have hne : p i₀ ≠ q i₀ := by
              intro heq; apply hpq; funext j
              by_cases hj : j = i₀
              · subst hj; exact heq
              · exact h j (fun ⟨k, hk⟩ ↦ hj (by rw [← hk, Fin.eq_zero k]))
            simp [hne, i₀]
          · rfl
      have hSi_apply (p q : Fin n → Bool) :
          (star (place A gateS : Matrix _ _ ℂ)) p q =
            if p = q then (if p i₀ then -Complex.I else 1) else 0 := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hS_apply]
        by_cases hpq : p = q
        · subst hpq; cases p i₀ <;> simp
        · have hqp : q ≠ p := Ne.symm hpq
          simp [hpq, hqp]
      simp only [Matrix.mul_apply, hS_apply, hSi_apply, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, pauliMat]
      have hx_eq : (fun i ↦ y i ^^ Function.update a.2 i₀ x' i) = fun i ↦ y i ^^ a.2 i := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [hx']
        · simp [Function.update_of_ne hi]
      rw [hx_eq]
      by_cases hu : u = fun i ↦ y i ^^ a.2 i
      · subst hu
        simp only [↓reduceIte]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        have hrest :
            ∏ i ∈ Finset.univ.erase i₀,
              pauliBitPhase (Function.update a.1 i₀ z' i) (Function.update a.2 i₀ x' i) (y i) =
              ∏ i ∈ Finset.univ.erase i₀, pauliBitPhase (a.1 i) (a.2 i) (y i) :=
          Finset.prod_congr rfl fun i hi ↦ by
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            simp [Function.update_of_ne hne]
        rw [hrest]
        have hbit := hs (y i₀ ^^ a.2 i₀)
        have hxor : ((y i₀ ^^ a.2 i₀) ^^ a.2 i₀) = y i₀ := by simp
        rw [hx', hxor] at hbit
        simp only [Function.update_self, hx']
        have hfact :
            (if y i₀ = true then
                if (y i₀ ^^ a.2 i₀) = true then
                  Complex.I *
                      (pauliBitPhase (a.1 i₀) (a.2 i₀) (y i₀) *
                        ∏ x ∈ Finset.univ.erase i₀, pauliBitPhase (a.1 x) (a.2 x) (y x)) *
                    -Complex.I
                else
                  1 *
                      (pauliBitPhase (a.1 i₀) (a.2 i₀) (y i₀) *
                        ∏ x ∈ Finset.univ.erase i₀, pauliBitPhase (a.1 x) (a.2 x) (y x)) *
                    -Complex.I
              else
                if (y i₀ ^^ a.2 i₀) = true then
                  Complex.I *
                      (pauliBitPhase (a.1 i₀) (a.2 i₀) (y i₀) *
                        ∏ x ∈ Finset.univ.erase i₀, pauliBitPhase (a.1 x) (a.2 x) (y x)) *
                    1
                else
                  1 *
                      (pauliBitPhase (a.1 i₀) (a.2 i₀) (y i₀) *
                        ∏ x ∈ Finset.univ.erase i₀, pauliBitPhase (a.1 x) (a.2 x) (y x)) *
                    1) =
              ((if (y i₀ ^^ a.2 i₀) = true then Complex.I else 1) *
                  pauliBitPhase (a.1 i₀) (a.2 i₀) (y i₀) *
                  (if y i₀ = true then -Complex.I else 1)) *
                ∏ x ∈ Finset.univ.erase i₀, pauliBitPhase (a.1 x) (a.2 x) (y x) := by
          split_ifs <;> ring
        rw [hfact, hbit]
        split_ifs <;> ring
      · simp [hu]
    · -- Generator `H` on qubit `A 0`: swaps `z i₀ ↔ x i₀` and negates if `z i₀ && x i₀`.
      let i₀ : Fin n := A 0
      let s : Bool := a.1 i₀ && a.2 i₀
      let b : (Fin n → Bool) × (Fin n → Bool) :=
        (Function.update a.1 i₀ (a.2 i₀), Function.update a.2 i₀ (a.1 i₀))
      refine ⟨s, b, ?_⟩
      -- Check action on every computational basis vector `ket y`.
      suffices hvec : ∀ ψ : Qubits n,
          unitaryEquiv (place A gateH)
              (unitaryEquiv (pauliOp a) (unitaryEquiv (place A gateH)⁻¹ ψ)) =
            (if s then (-1 : ℂ) else 1) • unitaryEquiv (pauliOp b) ψ by
        ext u y
        have hky := congrArg (fun q : Qubits n ↦ q.ofLp u) (hvec (ket y))
        simp only [unitaryEquiv_apply, PiLp.smul_apply, smul_eq_mul] at hky
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hky
        have hket (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : (M *ᵥ (ket y).ofLp) u = M u y := by
          simp [mulVec, dotProduct, ket_apply]
        have hinv : (((place A gateH)⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
            star (place A gateH : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := rfl
        simpa [hket, pauliOp, hinv] using hky
      intro ψ
      have hH_inv : (place A gateH)⁻¹ = place A gateH := by
        rw [← map_inv, show gateH⁻¹ = gateH from inv_eq_of_mul_eq_one_right gateH_mul_self]
      rw [hH_inv]
      ext u
      rw [unitaryEquiv_place_gateH, unitaryEquiv_pauliOp_apply, unitaryEquiv_pauliOp_apply,
        unitaryEquiv_place_gateH, unitaryEquiv_place_gateH, PiLp.smul_apply, smul_eq_mul,
        unitaryEquiv_pauliOp_apply]
      have hupd (p q : Bool) :
          Function.update (fun i ↦ Function.update u i₀ p i ^^ a.2 i) i₀ q =
            Function.update (fun i ↦ u i ^^ a.2 i) i₀ q := by
        funext i; by_cases hi : i = i₀ <;> simp [hi, Function.update]
      have hrest_prod (p : Bool) :
          (∏ i : Fin n, pauliBitPhase (a.1 i) (a.2 i) (Function.update u i₀ p i ^^ a.2 i)) =
            pauliBitPhase (a.1 i₀) (a.2 i₀) (p ^^ a.2 i₀) *
              ∏ i ∈ Finset.univ.erase i₀, pauliBitPhase (a.1 i) (a.2 i) (u i ^^ a.2 i) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun i hi ↦ by
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hrest_b :
          (∏ i : Fin n, pauliBitPhase (b.1 i) (b.2 i) (u i ^^ b.2 i)) =
            pauliBitPhase (a.2 i₀) (a.1 i₀) (u i₀ ^^ a.1 i₀) *
              ∏ i ∈ Finset.univ.erase i₀, pauliBitPhase (a.1 i) (a.2 i) (u i ^^ a.2 i) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [b]
        · refine Finset.prod_congr rfl fun i hi ↦ by
            have hne := Finset.ne_of_mem_erase hi
            simp [b, Function.update_of_ne hne]
      have harg_b : (fun i ↦ u i ^^ b.2 i) =
          Function.update (fun i ↦ u i ^^ a.2 i) i₀ (u i₀ ^^ a.1 i₀) := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [b]
        · simp [b, Function.update_of_ne hi]
      rw [hrest_prod false, hrest_prod true, hrest_b, harg_b, hupd, hupd, hupd, hupd]
      simp only [Function.update_self]
      have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      set R : ℂ := ∏ i ∈ Finset.univ.erase i₀, pauliBitPhase (a.1 i) (a.2 i) (u i ^^ a.2 i)
      set ψ₀ : ℂ := ψ.ofLp (Function.update (fun i ↦ u i ^^ a.2 i) i₀ false)
      set ψ₁ : ℂ := ψ.ofLp (Function.update (fun i ↦ u i ^^ a.2 i) i₀ true)
      have hmain :
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (pauliBitPhase (a.1 i₀) (a.2 i₀) (false ^^ a.2 i₀) * R *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                  (ψ₀ + (if false ^^ a.2 i₀ then -1 else 1) * ψ₁)) +
               (if u i₀ then -1 else 1) *
                (pauliBitPhase (a.1 i₀) (a.2 i₀) (true ^^ a.2 i₀) * R *
                  ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    (ψ₀ + (if true ^^ a.2 i₀ then -1 else 1) * ψ₁)))) =
            (if s then (-1 : ℂ) else 1) *
              (pauliBitPhase (a.2 i₀) (a.1 i₀) (u i₀ ^^ a.1 i₀) * R *
                if u i₀ ^^ a.1 i₀ then ψ₁ else ψ₀) := by
        have hfac : ∀ c₁ c₂ d₁ d₂ : ℂ,
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (c₁ * R * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * d₁) +
                c₂ * R * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * d₂)) =
              (2 : ℂ)⁻¹ * (c₁ * d₁ + c₂ * d₂) * R := fun c₁ c₂ d₁ d₂ ↦ by
          calc _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                    (c₁ * d₁ + c₂ * d₂) * R := by ring
            _ = (2 : ℂ)⁻¹ * (c₁ * d₁ + c₂ * d₂) * R := by rw [hsq2]
        have hstep :
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (pauliBitPhase (a.1 i₀) (a.2 i₀) (false ^^ a.2 i₀) * R *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                  (ψ₀ + (if false ^^ a.2 i₀ then -1 else 1) * ψ₁)) +
               (if u i₀ then -1 else 1) *
                (pauliBitPhase (a.1 i₀) (a.2 i₀) (true ^^ a.2 i₀) * R *
                  ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    (ψ₀ + (if true ^^ a.2 i₀ then -1 else 1) * ψ₁)))) =
              (2 : ℂ)⁻¹ *
                (pauliBitPhase (a.1 i₀) (a.2 i₀) (false ^^ a.2 i₀) *
                    (ψ₀ + (if false ^^ a.2 i₀ then -1 else 1) * ψ₁) +
                  ((if u i₀ then -1 else 1) * pauliBitPhase (a.1 i₀) (a.2 i₀) (true ^^ a.2 i₀)) *
                    (ψ₀ + (if true ^^ a.2 i₀ then -1 else 1) * ψ₁)) * R := by
          have := hfac (pauliBitPhase (a.1 i₀) (a.2 i₀) (false ^^ a.2 i₀))
            ((if u i₀ then -1 else 1) * pauliBitPhase (a.1 i₀) (a.2 i₀) (true ^^ a.2 i₀))
            (ψ₀ + (if false ^^ a.2 i₀ then -1 else 1) * ψ₁)
            (ψ₀ + (if true ^^ a.2 i₀ then -1 else 1) * ψ₁)
          linear_combination this
        rw [hstep]
        exact gateH_conj_pauliBit_aux (a.1 i₀) (a.2 i₀) (u i₀) R ψ₀ ψ₁
      have hpsi_eq : ψ.ofLp (Function.update (fun i ↦ u i ^^ a.2 i) i₀ (u i₀ ^^ a.1 i₀)) =
          if u i₀ ^^ a.1 i₀ then ψ₁ else ψ₀ := by
        cases u i₀ ^^ a.1 i₀ <;> rfl
      rw [hpsi_eq]
      exact hmain
    · -- Generator `CX` on `(A 0, A 1)`: `z₀' = z₀ ^^ z₁`, `x₁' = x₁ ^^ x₀`.
      let i₀ : Fin n := A 0
      let i₁ : Fin n := A 1
      have h01 : i₀ ≠ i₁ := fun h ↦ by have := A.injective h; simp at this
      let z' : Fin n → Bool := Function.update a.1 i₀ (a.1 i₀ ^^ a.1 i₁)
      let x' : Fin n → Bool := Function.update a.2 i₁ (a.2 i₁ ^^ a.2 i₀)
      have h2q : ∃ s₀ : Bool, ∀ y₀ y₁ : Bool,
          pauliBitPhase (a.1 i₀) (a.2 i₀) (y₀ ^^ a.2 i₀) *
              pauliBitPhase (a.1 i₁) (a.2 i₁) ((y₁ ^^ y₀) ^^ a.2 i₁) =
            (if s₀ then (-1 : ℂ) else 1) *
              (pauliBitPhase (a.1 i₀ ^^ a.1 i₁) (a.2 i₀) (y₀ ^^ a.2 i₀) *
                pauliBitPhase (a.1 i₁) (a.2 i₁ ^^ a.2 i₀) (y₁ ^^ (a.2 i₁ ^^ a.2 i₀))) := by
        cases a.1 i₀ <;> cases a.2 i₀ <;> cases a.1 i₁ <;> cases a.2 i₁
        all_goals first
          | (refine ⟨false, fun y₀ y₁ ↦ ?_⟩;
              cases y₀ <;> cases y₁ <;> simp [pauliBitPhase, Complex.I_mul_I]; done)
          | (refine ⟨true, fun y₀ y₁ ↦ ?_⟩;
              cases y₀ <;> cases y₁ <;> simp [pauliBitPhase, Complex.I_mul_I])
      rcases h2q with ⟨s₀, hs₀⟩
      refine ⟨s₀, (z', x'), ?_⟩
      suffices hvec : ∀ ψ : Qubits n,
          unitaryEquiv (place A gateCX)
              (unitaryEquiv (pauliOp a) (unitaryEquiv (place A gateCX)⁻¹ ψ)) =
            (if s₀ then (-1 : ℂ) else 1) • unitaryEquiv (pauliOp (z', x')) ψ by
        ext u y
        have hky := congrArg (fun q : Qubits n ↦ q.ofLp u) (hvec (ket y))
        simp only [unitaryEquiv_apply, PiLp.smul_apply, smul_eq_mul] at hky
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hky
        have hket (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : (M *ᵥ (ket y).ofLp) u = M u y := by
          simp [mulVec, dotProduct, ket_apply]
        have hinv : (((place A gateCX)⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
            star (place A gateCX : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := rfl
        simpa [hket, pauliOp, hinv] using hky
      intro ψ
      have hCX_inv : (place A gateCX)⁻¹ = place A gateCX := by
        rw [← map_inv, show gateCX⁻¹ = gateCX from inv_eq_of_mul_eq_one_right gateCX_mul_self]
      rw [hCX_inv]
      ext u
      rw [unitaryEquiv_place_gateCX, unitaryEquiv_pauliOp_apply, unitaryEquiv_place_gateCX,
        PiLp.smul_apply, smul_eq_mul, unitaryEquiv_pauliOp_apply]
      have harg :
          Function.update (fun i ↦ Function.update u i₁ (u i₁ ^^ u i₀) i ^^ a.2 i) i₁
              ((Function.update u i₁ (u i₁ ^^ u i₀) i₁ ^^ a.2 i₁) ^^
                (Function.update u i₁ (u i₁ ^^ u i₀) i₀ ^^ a.2 i₀)) =
            fun i ↦ u i ^^ x' i := by
        funext i
        by_cases hi1 : i = i₁
        · subst hi1
          simp only [Function.update_self, Function.update_of_ne h01, x']
          cases u i₁ <;> cases u i₀ <;> cases a.2 i₁ <;> cases a.2 i₀ <;> rfl
        · simp only [Function.update_of_ne hi1, x']
      rw [harg]
      rw [← mul_assoc]
      congr 1
      have h10 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase _ _ h10,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase _ _ h10]
      have hrest :
          ∏ i ∈ (Finset.univ.erase i₀).erase i₁,
            pauliBitPhase (a.1 i) (a.2 i) (Function.update u i₁ (u i₁ ^^ u i₀) i ^^ a.2 i) =
            ∏ i ∈ (Finset.univ.erase i₀).erase i₁, pauliBitPhase (z' i) (x' i) (u i ^^ x' i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hi1 : i ≠ i₁ := Finset.ne_of_mem_erase hi
          have hi0 : i ≠ i₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          simp [z', x', Function.update_of_ne hi0, Function.update_of_ne hi1]
      rw [hrest]
      have h01' : A 0 ≠ A 1 := h01
      have hu0 : Function.update u (A 1) (u (A 1) ^^ u (A 0)) i₀ = u i₀ :=
        Function.update_of_ne h01' _ _
      have hu1 : Function.update u (A 1) (u (A 1) ^^ u (A 0)) i₁ = (u i₁ ^^ u i₀) :=
        Function.update_self (A 1) _ _
      rw [hu0, hu1]
      simp only [Function.update_of_ne h01, Function.update_of_ne h01.symm, Function.update_self,
        z', x']
      have hpair := hs₀ (u i₀) (u i₁)
      linear_combination
        (∏ i ∈ (Finset.univ.erase i₀).erase i₁,
          pauliBitPhase (Function.update a.1 i₀ (a.1 i₀ ^^ a.1 i₁) i)
            (Function.update a.2 i₁ (a.2 i₁ ^^ a.2 i₀) i)
            (u i ^^ Function.update a.2 i₁ (a.2 i₁ ^^ a.2 i₀) i)) * hpair
  · -- Multiplicative step `U * V`.
    obtain ⟨s₁, b₁, hV⟩ := ihV a
    obtain ⟨s₂, b₂, hU⟩ := ihU b₁
    refine ⟨s₁ ^^ s₂, b₂, ?_⟩
    have hmul_eq :
        ((U * V : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) * pauliMat a *
            star ((U * V : Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ) =
          (U : Matrix _ _ ℂ) * ((V : Matrix _ _ ℂ) * pauliMat a * star (V : Matrix _ _ ℂ)) *
            star (U : Matrix _ _ ℂ) := by
      simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    rw [hmul_eq, hV, Matrix.mul_smul, Matrix.smul_mul, hU, smul_smul]
    congr 1
    cases s₁ <;> cases s₂ <;> simp

/-- For every stabilizer state `s` and every state `ψ`, `F(s, ψ)^6 ≤ pauliBias ψ`. -/
theorem pureFidelity_pow_six_le_pauliBias {n : ℕ} {s ψ : Qubits n} (hs : IsStabilizerState s) :
    pureFidelity s ψ ^ 6 ≤ pauliBias ψ := by
  obtain ⟨U, hU, rfl⟩ := (isStabilizerState_iff s).mp hs
  let φ : Qubits n := unitaryEquiv U⁻¹ ψ
  have hfid_eq : (2 : ℝ) ^ n * pureFidelity (unitaryEquiv U (ketZero n)) ψ =
      ∑ z : Fin n → Bool, pauliExp (z, fun _ ↦ false) φ := by
    suffices hC :
        (((2 : ℝ) ^ n * pureFidelity (unitaryEquiv U (ketZero n)) ψ : ℝ) : ℂ) =
          ∑ z : Fin n → Bool, (pauliExp (z, fun _ ↦ false) φ : ℂ) by
      have hre := congrArg Complex.re hC
      simp only [← Complex.ofReal_sum, Complex.ofReal_re] at hre
      exact hre
    push_cast
    have hinner_eq : inner ℂ (unitaryEquiv U (ketZero n)) ψ = φ.ofLp (fun _ ↦ false) := by
      have h1 : inner ℂ (unitaryEquiv U (ketZero n)) ψ = inner ℂ (ketZero n) φ := by
        dsimp only [φ]
        have := (unitaryEquiv U).inner_map_map (ketZero n) (unitaryEquiv U⁻¹ ψ)
        rw [← unitaryEquiv_mul, mul_inv_cancel, unitaryEquiv_one] at this
        exact this
      rw [h1, ketZero_eq_ket, inner_ket_left]
    have hpf : (pureFidelity (unitaryEquiv U (ketZero n)) ψ : ℂ) =
        φ.ofLp (fun _ ↦ false) * star (φ.ofLp (fun _ ↦ false)) := by
      rw [pureFidelity_eq, hinner_eq, ← Complex.normSq_eq_norm_sq, Complex.star_def,
        Complex.mul_conj]
    rw [hpf, ← pauli_expansion_entry φ (fun _ ↦ false) (fun _ ↦ false), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · have hpb (b : Bool) : pauliBitPhase b false false = 1 := by cases b <;> rfl
      simp [pauliMat, hpb]
    · intro x _ hx
      have hne : (fun _ : Fin n ↦ false) ≠ fun i ↦ false ^^ x i := by
        intro h; apply hx; funext i; simpa using (congrFun h i).symm
      rw [pauliMat, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Express each `pauliExp (z, 0) φ` as `± pauliExp (π z) ψ` via Clifford conjugation.
  have hconj_all : ∀ z : Fin n → Bool,
      ∃ (sg : Bool) (b : (Fin n → Bool) × (Fin n → Bool)),
        (U : Matrix _ _ ℂ) * pauliMat (z, fun _ ↦ false) * star (U : Matrix _ _ ℂ) =
          (if sg then (-1 : ℂ) else 1) • pauliMat b :=
    fun z ↦ clifford_conj_pauliMat hU (z, fun _ ↦ false)
  choose sg b hb using hconj_all
  have hb_inj : Function.Injective b := by
    intro z₁ z₂ hEq
    have h1 := hb z₁
    have h2 := hb z₂
    rw [hEq] at h1
    let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U
    have hUiU : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have htr : (M * pauliMat (z₁, fun _ ↦ false) * star M *
        (M * pauliMat (z₂, fun _ ↦ false) * star M)).trace =
        (pauliMat (z₁, fun _ ↦ false) * pauliMat (z₂, fun _ ↦ false)).trace := by
      have hmul : M * pauliMat (z₁, fun _ ↦ false) * star M *
          (M * pauliMat (z₂, fun _ ↦ false) * star M) =
          M * (pauliMat (z₁, fun _ ↦ false) * pauliMat (z₂, fun _ ↦ false)) * star M := by
        simp only [Matrix.mul_assoc]
        conv_lhs => rw [← Matrix.mul_assoc (star M) M, hUiU, Matrix.one_mul]
      rw [hmul, Matrix.trace_mul_cycle, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star M) M, hUiU, Matrix.one_mul]
    rw [show M * pauliMat (z₁, fun _ ↦ false) * star M = (if sg z₁ then (-1 : ℂ) else 1) •
        pauliMat (b z₂) from h1,
      show M * pauliMat (z₂, fun _ ↦ false) * star M = (if sg z₂ then (-1 : ℂ) else 1) •
        pauliMat (b z₂) from h2,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      pauliMat_trace_mul, pauliMat_trace_mul, ite_eq_left rfl] at htr
    by_contra hne
    have hpair : (z₁, fun _ : Fin n ↦ false) ≠ (z₂, fun _ : Fin n ↦ false) := fun h ↦
      hne (congrArg Prod.fst h)
    rw [ite_eq_right hpair] at htr
    have hne0 :
        ((if sg z₁ then (-1 : ℂ) else 1) • (if sg z₂ then (-1 : ℂ) else 1) • (2 : ℂ) ^ n) ≠ 0 := by
      cases sg z₁ <;> cases sg z₂ <;> simp [pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0)]
    exact hne0 htr
  have hexp_eq (z : Fin n → Bool) :
      pauliExp (z, fun _ ↦ false) φ = (if sg z then -1 else 1) * pauliExp (b z) ψ := by
    have hC : (pauliExp (z, fun _ ↦ false) φ : ℂ) =
        (if sg z then (-1 : ℂ) else 1) * (pauliExp (b z) ψ : ℂ) := by
      rw [← inner_pauliOp_eq_ofReal, ← inner_pauliOp_eq_ofReal]
      dsimp only [φ]
      have h1 : inner ℂ (unitaryEquiv U⁻¹ ψ)
            (unitaryEquiv (pauliOp (z, fun _ ↦ false)) (unitaryEquiv U⁻¹ ψ)) =
          inner ℂ ψ (unitaryEquiv (U * pauliOp (z, fun _ ↦ false) * U⁻¹) ψ) := by
        have := (unitaryEquiv U).inner_map_map (unitaryEquiv U⁻¹ ψ)
          (unitaryEquiv (pauliOp (z, fun _ ↦ false)) (unitaryEquiv U⁻¹ ψ))
        rw [← unitaryEquiv_mul, mul_inv_cancel, unitaryEquiv_one] at this
        rw [← this, ← unitaryEquiv_mul, ← unitaryEquiv_mul, mul_assoc]
      rw [h1]
      have h2 : unitaryEquiv (U * pauliOp (z, fun _ ↦ false) * U⁻¹) ψ =
          (if sg z then (-1 : ℂ) else 1) • unitaryEquiv (pauliOp (b z)) ψ := by
        ext u
        rw [unitaryEquiv_apply, PiLp.smul_apply, smul_eq_mul, unitaryEquiv_apply]
        have hinv : ((U⁻¹ : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
            star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := rfl
        have hm : ((U * pauliOp (z, fun _ ↦ false) * U⁻¹ :
            Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
            (if sg z then (-1 : ℂ) else 1) • pauliMat (b z) := by
          simpa [pauliOp, hinv] using hb z
        rw [hm, Matrix.smul_mulVec]
        rfl
      rw [h2, inner_smul_right]
    have hre := congrArg Complex.re hC
    cases hsg : sg z
    · simp only [hsg, Bool.false_eq_true, ↓reduceIte, one_mul, Complex.ofReal_re] at hre ⊢
      exact hre
    · simp only [hsg, ↓reduceIte, neg_mul, one_mul, Complex.neg_re, Complex.ofReal_re] at hre ⊢
      exact hre
  have hfid_nn : 0 ≤ pureFidelity (unitaryEquiv U (ketZero n)) ψ := pureFidelity_nonneg _ _
  have havg : pureFidelity (unitaryEquiv U (ketZero n)) ψ ≤
      ∑ z : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * |pauliExp (b z) ψ| := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [← Finset.mul_sum, ← div_eq_inv_mul, le_div_iff₀' h2n_pos, hfid_eq]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [hexp_eq z]
    cases sg z <;> simp [le_abs_self, neg_le_abs]
  have hpow6 : pureFidelity (unitaryEquiv U (ketZero n)) ψ ^ 6 ≤
      ∑ z : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * |pauliExp (b z) ψ| ^ 6 := by
    calc pureFidelity (unitaryEquiv U (ketZero n)) ψ ^ 6
        ≤ (∑ z : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * |pauliExp (b z) ψ|) ^ 6 :=
          pow_le_pow_left₀ hfid_nn havg 6
      _ ≤ ∑ z : Fin n → Bool, ((2 : ℝ) ^ n)⁻¹ * |pauliExp (b z) ψ| ^ 6 :=
          Real.pow_arith_mean_le_arith_mean_pow Finset.univ
            (fun _ ↦ ((2 : ℝ) ^ n)⁻¹) (fun z ↦ |pauliExp (b z) ψ|)
            (fun _ _ ↦ by positivity)
            (by simp [Fintype.card_bool, Fintype.card_fin])
            (fun _ _ ↦ abs_nonneg _) 6
  have hsub : ∑ z : Fin n → Bool, pauliExp (b z) ψ ^ 6 ≤
      ∑ a : (Fin n → Bool) × (Fin n → Bool), pauliExp a ψ ^ 6 := by
    have himg : ∑ z : Fin n → Bool, pauliExp (b z) ψ ^ 6 =
        ∑ a ∈ Finset.univ.image b, pauliExp a ψ ^ 6 := by
      rw [Finset.sum_image (fun x _ y _ h ↦ hb_inj h)]
    rw [himg]
    exact Finset.sum_le_univ_sum_of_nonneg fun a ↦ by positivity
  have habs6 (x : ℝ) : |x| ^ 6 = x ^ 6 := by
    have : (6 : ℕ) = 2 * 3 := rfl
    rw [this, pow_mul, pow_mul, sq_abs]
  simp_rw [habs6, ← Finset.mul_sum] at hpow6
  exact hpow6.trans (mul_le_mul_of_nonneg_left hsub (by positivity))

/-- Sixth-moment Pauli bias lower bound by stabilizer fidelity: `F(ψ)^6 ≤ pauliBias ψ`. -/
theorem stabilizerFidelity_pow_six_le_pauliBias {n : ℕ} (ψ : Qubits n) :
    stabilizerFidelity ψ ^ 6 ≤ pauliBias ψ := by
  obtain ⟨s, hs, hEq⟩ := exists_isStabilizerState_pureFidelity_eq_stabilizerFidelity ψ
  rw [← hEq]
  exact pureFidelity_pow_six_le_pauliBias hs

/-- Quantitative lower bound on `pauliBias ψ` in terms of stabilizer rank `χ(ψ)` via
`thm_fid_vs_rank` (`main.tex:182-196`). -/
theorem pauliBias_ge_of_stabilizerRank {n : ℕ} {ψ : Qubits n} (hψ : ‖ψ‖ = 1) :
    (Real.exp 1 * (2 * (stabilizerRank ψ : ℝ)) ^ (2 * stabilizerRank ψ + 1))⁻¹ ^ 6 ≤
      pauliBias ψ := by
  have hfid := thm_fid_vs_rank hψ hψ
  rw [inner_self_eq_norm_sq_to_K, hψ] at hfid
  simp only [one_pow, RCLike.ofReal_one, norm_one] at hfid
  have hψ0 : ψ ≠ 0 := norm_ne_zero_iff.mp (by rw [hψ]; norm_num)
  have hF_pos : 0 < stabilizerFidelity ψ := stabilizerFidelity_pos hψ0
  have hk_pos : 0 < (stabilizerRank ψ : ℝ) := Nat.cast_pos.mpr (stabilizerRank_pos hψ0)
  have hB_pos : 0 < Real.exp 1 * (2 * (stabilizerRank ψ : ℝ)) ^ (2 * stabilizerRank ψ + 1) := by
    positivity
  have hsq_le : 1 / stabilizerFidelity ψ ≤
      Real.exp 1 * (2 * (stabilizerRank ψ : ℝ)) ^ (2 * stabilizerRank ψ + 1) := by
    have h1 := pow_le_pow_left₀ (by positivity) hfid 2
    rw [div_pow, one_pow, Real.sq_sqrt hF_pos.le, mul_pow, Real.sq_sqrt (Real.exp_pos 1).le,
      ← Real.rpow_natCast ((2 * (stabilizerRank ψ : ℝ)) ^ _), ← Real.rpow_mul (by positivity)] at h1
    have hexp : (((2 * (stabilizerRank ψ : ℝ) + 1) / 2) * (2 : ℕ) : ℝ) =
        ((2 * stabilizerRank ψ + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_natCast] at h1
    exact h1
  have hF_ge : (Real.exp 1 * (2 * (stabilizerRank ψ : ℝ)) ^ (2 * stabilizerRank ψ + 1))⁻¹ ≤
      stabilizerFidelity ψ := by
    rw [one_div] at hsq_le
    exact (inv_le_comm₀ hF_pos hB_pos).mp hsq_le
  calc (Real.exp 1 * (2 * (stabilizerRank ψ : ℝ)) ^ (2 * stabilizerRank ψ + 1))⁻¹ ^ 6
      ≤ stabilizerFidelity ψ ^ 6 := pow_le_pow_left₀ (by positivity) hF_ge 6
    _ ≤ pauliBias ψ := stabilizerFidelity_pow_six_le_pauliBias ψ


theorem pauliBitPhase_eq (z x y : Bool) :
    pauliBitPhase z x y =
      match z, x with
      | false, false => 1
      | true, false => if y then -1 else 1
      | false, true => 1
      | true, true => if y then -Complex.I else Complex.I := by
  rfl

theorem pauliMat_apply {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) (u y : Fin n → Bool) :
    pauliMat a u y =
      if u = fun i ↦ y i ^^ a.2 i then ∏ i : Fin n, pauliBitPhase (a.1 i) (a.2 i) (y i)
      else 0 := by
  rfl

theorem pauliOp_coe {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) :
    (pauliOp a : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliMat a := by
  rfl

theorem pauliBias_eq {n : ℕ} (ψ : Qubits n) :
    pauliBias ψ = ((2 : ℝ) ^ n)⁻¹ * ∑ a : (Fin n → Bool) × (Fin n → Bool), pauliExp a ψ ^ 6 := by
  rfl

theorem conjSignR_eq {n : ℕ} (a : (Fin n → Bool) × (Fin n → Bool)) :
    conjSignR a = ∏ i : Fin n, if a.1 i && a.2 i then -1 else 1 := by
  rfl

end Papers.arxiv_2503_04101

end
