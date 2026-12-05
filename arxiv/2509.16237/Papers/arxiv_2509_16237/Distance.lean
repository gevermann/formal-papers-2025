module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Krahl, Matthias Güdemann, Stefan
   Wallentowitz, "parSAT: Parallel Solving of Floating-Point Satisfiability", arXiv:2509.16237,
   https://arxiv.org/abs/2509.16237, DOI: https://doi.org/10.4204/EPTCS.427.8. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2509_16237.IEEE754Arith

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Floating-Point Distance `θ` and Negation-Aware Comparison Encoding `d`

Formalizes Equations (3)–(17) (`eq:d-eq` through `eq:theta-prop4`, `main.tex:296-359`) of
Krahl–Güdemann–Wallentowitz (`arXiv:2509.16237`):

* The IEEE-754 bit-difference distance function `θ` (`thetaNat`, `theta`, and `thetaFP`),
  together with all four claimed properties (14)–(17) (`theta_nonneg`, `theta_eq_zero_imp_fpEq`,
  `theta_symm`, `theta_pos_of_isNaN`).
* The negation-aware comparison distance encoding `d(⋈ₙ, e₁, e₂)` (`compDistNat`, `compDist`,
  and `compDistFP`) for all six comparison operators `<, ≤, >, ≥, ==, ≠` under both unnegated
  (`n = 0`) and De Morgan-negated (`n = 1`) polarities.
* Exact zero-characterization `compDist_eq_zero_iff` and the NaN-negation counterexample
  (`main.tex:300-308`) explaining why naive `¬(a < b) ↦ (a ≥ b)` rewriting fails on IEEE-754 NaN.

## Main definitions

* `CompOp`, `evalComp`, `evalLit`: floating-point comparison operators and signed literals.
* `thetaNat`, `theta`, `thetaFP`: bit-representation distance `θ` (Equation 13).
* `compDistNat`, `compDist`, `compDistFP`: comparison distance `d` (Equations 3–12).

## Main results

* `theta_nonneg` (Eq. 14), `theta_eq_zero_imp_fpEq` (Eq. 15), `theta_eq_zero_iff_fpEq`,
  `theta_symm` (Eq. 16), `theta_pos_of_isNaN` (Eq. 17).
* `compDist_nonneg`, `compDist_eq_zero_iff`: exact literal root characterization for Equations
  (3)–(12).
* `nan_negation_rewriting_fails`: IEEE-754 NaN breaks `¬(a < b) ↔ a ≥ b` while `compDist .lt true`
  handles NaN faithfully.
* `compDistFP_spec`, `compDistFP_isNonnegTerm`, `compDistFP_fpEq_posZero_iff`: exact
  `Float64` invariants for FP-valued literal distances.
-/

public section

namespace Papers.arxiv_2509_16237

open IEEE754

/-- Comparison operators `⋈ ∈ {<, ≤, >, ≥, ==, ≠}` of `L_{FP-SMT}` (`main.tex:272`). -/
inductive CompOp
  /-- Strict less-than `<`. -/
  | lt
  /-- Less-than-or-equal `≤`. -/
  | le
  /-- Strict greater-than `>`. -/
  | gt
  /-- Greater-than-or-equal `≥`. -/
  | ge
  /-- IEEE-754 equality `==`. -/
  | eq
  /-- IEEE-754 inequality `≠` (`!(a == b)`). -/
  | neq
deriving DecidableEq, Repr

variable {eb sb : ℕ}

/-- Evaluate a comparison operator `⋈` on two IEEE-754 floating-point values. -/
def evalComp (op : CompOp) (a b : IEEE754 eb sb) : Bool :=
  match op with
  | .lt => fpLt a b
  | .le => fpLe a b
  | .gt => fpGt a b
  | .ge => fpGe a b
  | .eq => fpEq a b
  | .neq => fpNeq a b

/-- Evaluate a tagged comparison literal `⋈ₙ`: `negated = false` (`n = 0`) evaluates `a ⋈ b`;
`negated = true` (`n = 1`, from De Morgan's law) evaluates `¬(a ⋈ b)`. -/
def evalLit (op : CompOp) (negated : Bool) (a b : IEEE754 eb sb) : Bool :=
  if negated then !(evalComp op a b) else evalComp op a b

/-! ### Bit-representation distance `θ` (Equations 13–17, `main.tex:344-358`) -/

/-- Exact natural-number bit-difference distance `θ(e₁, e₂)` (Equation 13, `eq:theta`):
returns `1` if either operand is NaN, `0` if `e₁ == e₂`, and `|bits(e₁) - bits(e₂)|` otherwise. -/
def thetaNat (e₁ e₂ : IEEE754 eb sb) : ℕ :=
  if e₁.isNaN || e₂.isNaN then 1
  else if fpEq e₁ e₂ then 0
  else Int.natAbs ((e₁.toBitsNat : ℤ) - (e₂.toBitsNat : ℤ))

/-- Real-valued bit-difference distance `θ(e₁, e₂)` (Equation 13, `eq:theta`). -/
def theta (e₁ e₂ : IEEE754 eb sb) : ℝ := (thetaNat e₁ e₂ : ℝ)

/-- `thetaNat` is strictly positive whenever `fpEq e₁ e₂ = false`. -/
theorem thetaNat_pos_of_fpEq_false {e₁ e₂ : IEEE754 eb sb} (h : fpEq e₁ e₂ = false) :
    0 < thetaNat e₁ e₂ := by
  unfold thetaNat
  split_ifs with hNaN hEq
  · omega
  · simp [h] at hEq
  · have haN : e₁.isNaN = false := by
      cases h1 : e₁.isNaN <;> simp_all
    have hNe : e₁ ≠ e₂ := by
      intro heq
      have hT := fpEq_of_eq_of_not_isNaN heq haN
      simp [h] at hT
    have hBitsNe : e₁.toBitsNat ≠ e₂.toBitsNat := fun hb ↦ hNe (toBitsNat_injective hb)
    have hSubNe : (e₁.toBitsNat : ℤ) - (e₂.toBitsNat : ℤ) ≠ 0 := by omega
    exact Int.natAbs_pos.mpr hSubNe

/-- `thetaNat e₁ e₂ = 0` iff `e₁` and `e₂` are IEEE-754 equal (`fpEq e₁ e₂ = true`). -/
theorem thetaNat_eq_zero_iff_fpEq (e₁ e₂ : IEEE754 eb sb) :
    thetaNat e₁ e₂ = 0 ↔ fpEq e₁ e₂ = true := by
  constructor
  · intro h
    cases hEq : fpEq e₁ e₂
    · have hPos := thetaNat_pos_of_fpEq_false hEq
      omega
    · rfl
  · intro h
    have haN : e₁.isNaN = false := by
      cases h1 : e₁.isNaN
      · rfl
      · simp [fpEq_eq_false_of_isNaN (Or.inl h1)] at h
    have hbN : e₂.isNaN = false := by
      cases h2 : e₂.isNaN
      · rfl
      · simp [fpEq_eq_false_of_isNaN (Or.inr h2)] at h
    unfold thetaNat
    simp [haN, hbN, h]

/-- `thetaNat` is symmetric. -/
theorem thetaNat_symm (e₁ e₂ : IEEE754 eb sb) : thetaNat e₁ e₂ = thetaNat e₂ e₁ := by
  unfold thetaNat
  rw [Bool.or_comm e₁.isNaN e₂.isNaN, fpEq_symm e₁ e₂]
  split_ifs
  · rfl
  · rfl
  · rw [← Int.natAbs_neg, neg_sub]

/-- `thetaNat` is strictly positive if either operand is NaN. -/
theorem thetaNat_pos_of_isNaN {e₁ e₂ : IEEE754 eb sb}
    (h : e₁.isNaN = true ∨ e₂.isNaN = true) : 0 < thetaNat e₁ e₂ := by
  unfold thetaNat
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

/-- **Equation (14)** (`eq:theta-prop1`, `main.tex:352`): `θ(f₁, f₂) ≥ 0`. -/
theorem theta_nonneg (f₁ f₂ : IEEE754 eb sb) : 0 ≤ theta f₁ f₂ :=
  Nat.cast_nonneg _

/-- **Equation (15)** (`eq:theta-prop2`, `main.tex:353`): `θ(f₁, f₂) = 0 → f₁ == f₂`
(under IEEE-754 numerical equality `fpEq`). -/
theorem theta_eq_zero_imp_fpEq {f₁ f₂ : IEEE754 eb sb} (h : theta f₁ f₂ = 0) :
    fpEq f₁ f₂ = true := by
  unfold theta at h
  exact (thetaNat_eq_zero_iff_fpEq f₁ f₂).mp (Nat.cast_eq_zero.mp h)

/-- Full biconditional characterization of `θ(f₁, f₂) = 0`: holds iff `fpEq f₁ f₂ = true`. -/
theorem theta_eq_zero_iff_fpEq (f₁ f₂ : IEEE754 eb sb) :
    theta f₁ f₂ = 0 ↔ fpEq f₁ f₂ = true := by
  unfold theta
  rw [Nat.cast_eq_zero, thetaNat_eq_zero_iff_fpEq]

/-- **Equation (16)** (`eq:theta-prop3`, `main.tex:355`): `θ(f₁, f₂) = θ(f₂, f₁)`. -/
theorem theta_symm (f₁ f₂ : IEEE754 eb sb) : theta f₁ f₂ = theta f₂ f₁ := by
  unfold theta
  rw [thetaNat_symm]

/-- **Equation (17)** (`eq:theta-prop4`, `main.tex:357`):
`isnan(f₁) ∨ isnan(f₂) → θ(f₁, f₂) > 0`. -/
theorem theta_pos_of_isNaN {f₁ f₂ : IEEE754 eb sb}
    (h : f₁.isNaN = true ∨ f₂.isNaN = true) : 0 < theta f₁ f₂ := by
  unfold theta
  exact Nat.cast_pos.mpr (thetaNat_pos_of_isNaN h)

/-- Signed-zero clarification for Equation (15): `θ(+0.0, -0.0) = 0` under IEEE-754 equality
(`fpEq (+0.0) (-0.0) = true`), while `+0.0` and `-0.0` have distinct bit representations. -/
theorem theta_posZero_negZero :
    theta (posZero : IEEE754 eb sb) negZero = 0 ∧ (posZero : IEEE754 eb sb) ≠ negZero :=
  ⟨(theta_eq_zero_iff_fpEq posZero negZero).mpr fpEq_posZero_negZero, posZero_ne_negZero⟩

/-! ### Negation-aware comparison distance `d(⋈ₙ, e₁, e₂)` (Equations 3–12, `main.tex:313-333`) -/

/-- Exact natural-number comparison distance `d(⋈ₙ, e₁, e₂)` implementing Equations (3)–(12)
(`eq:d-eq` through `eq:d-not-geq`, `main.tex:313-333`). -/
def compDistNat (op : CompOp) (negated : Bool) (e₁ e₂ : IEEE754 eb sb) : ℕ :=
  match op, negated with
  | .eq, false => thetaNat e₁ e₂
  | .neq, true => thetaNat e₁ e₂
  | .neq, false => if fpNeq e₁ e₂ then 0 else 1
  | .eq, true => if fpNeq e₁ e₂ then 0 else 1
  | .lt, false => if fpLt e₁ e₂ then 0 else thetaNat e₁ e₂ + 1
  | .lt, true =>
      if e₁.isNaN || e₂.isNaN then 0
      else if fpGe e₁ e₂ then 0 else thetaNat e₁ e₂
  | .le, false => if fpLe e₁ e₂ then 0 else thetaNat e₁ e₂
  | .le, true =>
      if e₁.isNaN || e₂.isNaN then 0
      else if fpGt e₁ e₂ then 0 else thetaNat e₁ e₂ + 1
  | .gt, false => if fpGt e₁ e₂ then 0 else thetaNat e₁ e₂ + 1
  | .gt, true =>
      if e₁.isNaN || e₂.isNaN then 0
      else if fpLe e₁ e₂ then 0 else thetaNat e₁ e₂
  | .ge, false => if fpGe e₁ e₂ then 0 else thetaNat e₁ e₂
  | .ge, true =>
      if e₁.isNaN || e₂.isNaN then 0
      else if fpLt e₁ e₂ then 0 else thetaNat e₁ e₂ + 1

/-- Real-valued comparison distance `d(⋈ₙ, e₁, e₂)` (Equations 3–12). -/
def compDist (op : CompOp) (negated : Bool) (e₁ e₂ : IEEE754 eb sb) : ℝ :=
  (compDistNat op negated e₁ e₂ : ℝ)

/-- **Equation (3)** (`eq:d-eq`, `main.tex:314`): `d(==₀, e₁, e₂) = d(≠₁, e₁, e₂) = θ(e₁, e₂)`. -/
theorem compDist_eq_zero_and_neq_one (e₁ e₂ : IEEE754 eb sb) :
    compDist .eq false e₁ e₂ = theta e₁ e₂ ∧ compDist .neq true e₁ e₂ = theta e₁ e₂ := by
  exact ⟨rfl, rfl⟩

/-- **Equation (4)** (`eq:d-neq`, `main.tex:316`): `d(≠₀, e₁, e₂) = d(==₁, e₁, e₂)`. -/
theorem compDist_neq_zero_eq_eq_one (e₁ e₂ : IEEE754 eb sb) :
    compDist .neq false e₁ e₂ = compDist .eq true e₁ e₂ := by rfl

/-- **Equations (6), (8), (10), (12)** (`main.tex:320-332`): negated order comparisons delegate
to their non-NaN duals after checking for NaN. -/
theorem compDist_negated_order_eq (e₁ e₂ : IEEE754 eb sb) :
    (compDist .lt true e₁ e₂ = if e₁.isNaN || e₂.isNaN then 0 else compDist .ge false e₁ e₂) ∧
    (compDist .le true e₁ e₂ = if e₁.isNaN || e₂.isNaN then 0 else compDist .gt false e₁ e₂) ∧
    (compDist .gt true e₁ e₂ = if e₁.isNaN || e₂.isNaN then 0 else compDist .le false e₁ e₂) ∧
    (compDist .ge true e₁ e₂ = if e₁.isNaN || e₂.isNaN then 0 else compDist .lt false e₁ e₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (unfold compDist compDistNat; split_ifs <;> simp)

/-- Non-negativity of `compDist`: `d(⋈ₙ, e₁, e₂) ≥ 0` for all operators and polarities. -/
theorem compDist_nonneg (op : CompOp) (negated : Bool) (e₁ e₂ : IEEE754 eb sb) :
    0 ≤ compDist op negated e₁ e₂ :=
  Nat.cast_nonneg _

/-- Exact zero characterization of `compDistNat`: `compDistNat op negated e₁ e₂ = 0` iff the
corresponding tagged literal `evalLit op negated e₁ e₂` holds. -/
theorem compDistNat_eq_zero_iff (heb : 1 ≤ eb) (op : CompOp) (negated : Bool)
    (e₁ e₂ : IEEE754 eb sb) :
    compDistNat op negated e₁ e₂ = 0 ↔ evalLit op negated e₁ e₂ = true := by
  cases op <;> cases negated
  · -- lt, false
    unfold compDistNat evalLit evalComp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h : fpLt e₁ e₂ <;> simp
  · -- lt, true
    unfold compDistNat evalLit evalComp
    simp only [↓reduceIte]
    cases h1 : e₁.isNaN <;> cases h2 : e₂.isNaN
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, not_fpLt_eq_fpGe heb h1 h2]
      cases hGe : fpGe e₁ e₂
      · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
        intro h0
        have hEq := (thetaNat_eq_zero_iff_fpEq e₁ e₂).mp h0
        have := fpGe_of_fpEq hEq
        simp_all
      · simp
    · simp [fpLt_eq_false_of_isNaN (Or.inr h2)]
    · simp [fpLt_eq_false_of_isNaN (Or.inl h1)]
    · simp [fpLt_eq_false_of_isNaN (Or.inl h1)]
  · -- le, false
    unfold compDistNat evalLit evalComp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hLe : fpLe e₁ e₂
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
      intro h0
      have hEq := (thetaNat_eq_zero_iff_fpEq e₁ e₂).mp h0
      have := fpLe_of_fpEq hEq
      simp_all
    · simp
  · -- le, true
    unfold compDistNat evalLit evalComp
    simp only [↓reduceIte]
    cases h1 : e₁.isNaN <;> cases h2 : e₂.isNaN
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, not_fpLe_eq_fpGt heb h1 h2]
      cases fpGt e₁ e₂ <;> simp
    · simp [fpLe_eq_false_of_isNaN (Or.inr h2)]
    · simp [fpLe_eq_false_of_isNaN (Or.inl h1)]
    · simp [fpLe_eq_false_of_isNaN (Or.inl h1)]
  · -- gt, false
    unfold compDistNat evalLit evalComp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases fpGt e₁ e₂ <;> simp
  · -- gt, true
    unfold compDistNat evalLit evalComp
    simp only [↓reduceIte]
    cases h1 : e₁.isNaN <;> cases h2 : e₂.isNaN
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, not_fpGt_eq_fpLe heb h1 h2]
      cases hLe : fpLe e₁ e₂
      · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
        intro h0
        have hEq := (thetaNat_eq_zero_iff_fpEq e₁ e₂).mp h0
        have := fpLe_of_fpEq hEq
        simp_all
      · simp
    · simp [fpGt_eq_false_of_isNaN (Or.inr h2)]
    · simp [fpGt_eq_false_of_isNaN (Or.inl h1)]
    · simp [fpGt_eq_false_of_isNaN (Or.inl h1)]
  · -- ge, false
    unfold compDistNat evalLit evalComp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hGe : fpGe e₁ e₂
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
      intro h0
      have hEq := (thetaNat_eq_zero_iff_fpEq e₁ e₂).mp h0
      have := fpGe_of_fpEq hEq
      simp_all
    · simp
  · -- ge, true
    unfold compDistNat evalLit evalComp
    simp only [↓reduceIte]
    cases h1 : e₁.isNaN <;> cases h2 : e₂.isNaN
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, not_fpGe_eq_fpLt heb h1 h2]
      cases fpLt e₁ e₂ <;> simp
    · simp [fpGe_eq_false_of_isNaN (Or.inr h2)]
    · simp [fpGe_eq_false_of_isNaN (Or.inl h1)]
    · simp [fpGe_eq_false_of_isNaN (Or.inl h1)]
  · -- eq, false
    unfold compDistNat evalLit evalComp
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact thetaNat_eq_zero_iff_fpEq e₁ e₂
  · -- eq, true
    unfold compDistNat evalLit evalComp
    rw [fpNeq_eq_not_fpEq]
    simp only [↓reduceIte]
    cases fpEq e₁ e₂ <;> simp
  · -- neq, false
    unfold compDistNat evalLit evalComp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases fpNeq e₁ e₂ <;> simp
  · -- neq, true
    unfold compDistNat evalLit evalComp
    rw [fpNeq_eq_not_fpEq]
    simp only [↓reduceIte, Bool.not_not]
    exact thetaNat_eq_zero_iff_fpEq e₁ e₂

/-- Exact zero characterization of real-valued `compDist` (`main.tex:313-361`):
`d(⋈ₙ, e₁, e₂) = 0` iff the tagged literal `evalLit op negated e₁ e₂` holds. -/
theorem compDist_eq_zero_iff (heb : 1 ≤ eb) (op : CompOp) (negated : Bool)
    (e₁ e₂ : IEEE754 eb sb) :
    compDist op negated e₁ e₂ = 0 ↔ evalLit op negated e₁ e₂ = true := by
  unfold compDist
  rw [Nat.cast_eq_zero, compDistNat_eq_zero_iff heb]

/-- NaN negation counterexample (`main.tex:300-308`): for `f_a = +0.0` and `f_b = qNaN`,
`¬(f_a < f_b)` is true while `f_a ≥ f_b` is false, so naive De Morgan rewriting fails (`d(≥₀) > 0`),
whereas parSAT's negation-tagged `d(<₁, f_a, f_b)` returns `0`. -/
theorem nan_negation_rewriting_fails (heb : 1 ≤ eb) (hsb : 2 ≤ sb) :
    let fa : IEEE754 eb sb := posZero
    let fb : IEEE754 eb sb := qNaN
    evalLit .lt true fa fb = true ∧
    evalComp .ge fa fb = false ∧
    compDist .lt true fa fb = 0 ∧
    0 < compDist .ge false fa fb := by
  have hNaN : (qNaN : IEEE754 eb sb).isNaN = true := isNaN_qNaN hsb
  have hLt : fpLt (posZero : IEEE754 eb sb) qNaN = false := fpLt_eq_false_of_isNaN (Or.inr hNaN)
  have hGe : fpGe (posZero : IEEE754 eb sb) qNaN = false := fpGe_eq_false_of_isNaN (Or.inr hNaN)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [evalLit, evalComp, hLt]
  · simp [evalComp, hGe]
  · exact (compDist_eq_zero_iff heb .lt true posZero qNaN).mpr (by simp [evalLit, evalComp, hLt])
  · unfold compDist compDistNat
    simp only [hGe, Bool.false_eq_true, ↓reduceIte]
    exact Nat.cast_pos.mpr (thetaNat_pos_of_isNaN (Or.inr hNaN))

/-! ### IEEE-754 `Float64`-valued distance `θ_FP` and `d_FP` (`main.tex:296-297, 440-466`) -/

/-- `Float64`-valued distance `θ_FP(e₁, e₂)` obtained by converting `thetaNat e₁ e₂` to
IEEE-754 double precision via `RNE`. -/
def thetaFP (e₁ e₂ : Float64) : Float64 :=
  roundRNE 11 53 false (thetaNat e₁ e₂ : ℚ)

/-- `Float64`-valued literal distance `d_FP(⋈ₙ, e₁, e₂)` evaluating Equations (3)–(12) directly
in IEEE-754 double precision (`main.tex:296-297`). -/
def compDistFP (op : CompOp) (negated : Bool) (e₁ e₂ : Float64) : Float64 :=
  match op, negated with
  | .eq, false => thetaFP e₁ e₂
  | .neq, true => thetaFP e₁ e₂
  | .neq, false => if fpNeq e₁ e₂ then posZero else one
  | .eq, true => if fpNeq e₁ e₂ then posZero else one
  | .lt, false => if fpLt e₁ e₂ then posZero else fpAdd (thetaFP e₁ e₂) one
  | .lt, true =>
      if e₁.isNaN || e₂.isNaN then posZero
      else if fpGe e₁ e₂ then posZero else thetaFP e₁ e₂
  | .le, false => if fpLe e₁ e₂ then posZero else thetaFP e₁ e₂
  | .le, true =>
      if e₁.isNaN || e₂.isNaN then posZero
      else if fpGt e₁ e₂ then posZero else fpAdd (thetaFP e₁ e₂) one
  | .gt, false => if fpGt e₁ e₂ then posZero else fpAdd (thetaFP e₁ e₂) one
  | .gt, true =>
      if e₁.isNaN || e₂.isNaN then posZero
      else if fpLe e₁ e₂ then posZero else thetaFP e₁ e₂
  | .ge, false => if fpGe e₁ e₂ then posZero else thetaFP e₁ e₂
  | .ge, true =>
      if e₁.isNaN || e₂.isNaN then posZero
      else if fpLt e₁ e₂ then posZero else fpAdd (thetaFP e₁ e₂) one

/-- `thetaNat` on `Float64` is strictly below `2 ^ 64`. -/
theorem thetaNat_lt_two_pow_64 (e₁ e₂ : Float64) : thetaNat e₁ e₂ < 2 ^ 64 := by
  have h1 : e₁.toBitsNat < 2 ^ 64 := by simpa using e₁.toBitsNat_lt
  have h2 : e₂.toBitsNat < 2 ^ 64 := by simpa using e₂.toBitsNat_lt
  unfold thetaNat
  split_ifs
  · norm_num
  · norm_num
  · omega

/-- `thetaFP e₁ e₂` is always finite (never NaN or `±∞`). -/
theorem thetaFP_isFinite (e₁ e₂ : Float64) : (thetaFP e₁ e₂).isFinite = true := by
  unfold thetaFP
  apply roundRNE_finite_of_lt (by omega) false (Nat.cast_nonneg _)
  have hLt : (thetaNat e₁ e₂ : ℚ) < (2 : ℚ) ^ (64 : ℕ) := by
    exact_mod_cast thetaNat_lt_two_pow_64 e₁ e₂
  have hEmax11 : (64 : ℤ) ≤ emax 11 := by rw [emax_eq, bias_eq]; norm_num
  have hPow : (2 : ℚ) ^ (64 : ℕ) ≤ (2 : ℚ) ^ (emax 11) := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hEmax11
  exact lt_of_lt_of_le hLt hPow

/-- `thetaFP e₁ e₂` satisfies `IsNonnegTerm` (`{±0.0} ∪ [1, +∞]`). -/
theorem thetaFP_isNonnegTerm (e₁ e₂ : Float64) : IsNonnegTerm (thetaFP e₁ e₂) := by
  rw [isNonnegTerm_iff]
  by_cases h0 : thetaNat e₁ e₂ = 0
  · left; unfold thetaFP; rw [h0, Nat.cast_zero, roundRNE_zero]; exact isZero_zero false
  · right
    have hGe1 : (1 : ℚ) ≤ (thetaNat e₁ e₂ : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    exact roundRNE_isGeOne_of_one_le (eb := 11) (sb := 53) (by omega) (by omega) false hGe1

/-- `thetaFP e₁ e₂` satisfies `IsGeOne` whenever `fpEq e₁ e₂ = false`. -/
theorem thetaFP_isGeOne_of_fpEq_false {e₁ e₂ : Float64} (h : fpEq e₁ e₂ = false) :
    IsGeOne (thetaFP e₁ e₂) := by
  have hGe1 : (1 : ℚ) ≤ (thetaNat e₁ e₂ : ℚ) := by
    exact_mod_cast thetaNat_pos_of_fpEq_false h
  exact roundRNE_isGeOne_of_one_le (eb := 11) (sb := 53) (by omega) (by omega) false hGe1

/-- `thetaFP e₁ e₂ = posZero` whenever `fpEq e₁ e₂ = true`. -/
theorem thetaFP_eq_posZero_of_fpEq {e₁ e₂ : Float64} (h : fpEq e₁ e₂ = true) :
    thetaFP e₁ e₂ = posZero := by
  unfold thetaFP
  rw [(thetaNat_eq_zero_iff_fpEq e₁ e₂).mpr h, Nat.cast_zero, roundRNE_zero]
  exact zero_false_eq_posZero

private theorem isGeOne_one64 : IsGeOne (one : Float64) :=
  isGeOne_one (by omega)

private theorem isGeOne_thetaFP_add_one (e₁ e₂ : Float64) :
    IsGeOne (fpAdd (thetaFP e₁ e₂) one) :=
  fpAdd_isGeOne_right (by omega) (by omega) (thetaFP_isNonnegTerm e₁ e₂) isGeOne_one64

/-- Every `compDistFP` literal distance satisfies `IsGeOne` when the literal is false, and
equals `posZero` when the literal is true. -/
theorem compDistFP_spec (op : CompOp) (negated : Bool) (e₁ e₂ : Float64) :
    (evalLit op negated e₁ e₂ = true → compDistFP op negated e₁ e₂ = posZero) ∧
    (evalLit op negated e₁ e₂ = false → IsGeOne (compDistFP op negated e₁ e₂)) := by
  have h1 : 1 ≤ (11 : ℕ) := by omega
  cases op <;> cases negated
  · -- lt, false
    unfold compDistFP evalLit evalComp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases fpLt e₁ e₂ <;> simp [isGeOne_thetaFP_add_one]
  · -- lt, true
    unfold compDistFP evalLit evalComp
    simp only [↓reduceIte]
    cases hNaN1 : e₁.isNaN <;> cases hNaN2 : e₂.isNaN
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, not_fpLt_eq_fpGe h1 hNaN1 hNaN2]
      cases hGe : fpGe e₁ e₂
      · refine ⟨by simp, fun _ ↦ ?_⟩
        have hEqF : fpEq e₁ e₂ = false := by
          cases hEq : fpEq e₁ e₂
          · rfl
          · have := fpGe_of_fpEq hEq; simp_all
        simpa [hGe] using thetaFP_isGeOne_of_fpEq_false hEqF
      · simp
    · simp [fpLt_eq_false_of_isNaN (Or.inr hNaN2)]
    · simp [fpLt_eq_false_of_isNaN (Or.inl hNaN1)]
    · simp [fpLt_eq_false_of_isNaN (Or.inl hNaN1)]
  · -- le, false
    unfold compDistFP evalLit evalComp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hLe : fpLe e₁ e₂
    · refine ⟨by simp, fun _ ↦ ?_⟩
      have hEqF : fpEq e₁ e₂ = false := by
        cases hEq : fpEq e₁ e₂
        · rfl
        · have := fpLe_of_fpEq hEq; simp_all
      exact thetaFP_isGeOne_of_fpEq_false hEqF
    · simp
  · -- le, true
    unfold compDistFP evalLit evalComp
    simp only [↓reduceIte]
    cases hNaN1 : e₁.isNaN <;> cases hNaN2 : e₂.isNaN
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, not_fpLe_eq_fpGt h1 hNaN1 hNaN2]
      cases fpGt e₁ e₂ <;> simp [isGeOne_thetaFP_add_one]
    · simp [fpLe_eq_false_of_isNaN (Or.inr hNaN2)]
    · simp [fpLe_eq_false_of_isNaN (Or.inl hNaN1)]
    · simp [fpLe_eq_false_of_isNaN (Or.inl hNaN1)]
  · -- gt, false
    unfold compDistFP evalLit evalComp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases fpGt e₁ e₂ <;> simp [isGeOne_thetaFP_add_one]
  · -- gt, true
    unfold compDistFP evalLit evalComp
    simp only [↓reduceIte]
    cases hNaN1 : e₁.isNaN <;> cases hNaN2 : e₂.isNaN
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, not_fpGt_eq_fpLe h1 hNaN1 hNaN2]
      cases hLe : fpLe e₁ e₂
      · refine ⟨by simp, fun _ ↦ ?_⟩
        have hEqF : fpEq e₁ e₂ = false := by
          cases hEq : fpEq e₁ e₂
          · rfl
          · have := fpLe_of_fpEq hEq; simp_all
        simpa [hLe] using thetaFP_isGeOne_of_fpEq_false hEqF
      · simp
    · simp [fpGt_eq_false_of_isNaN (Or.inr hNaN2)]
    · simp [fpGt_eq_false_of_isNaN (Or.inl hNaN1)]
    · simp [fpGt_eq_false_of_isNaN (Or.inl hNaN1)]
  · -- ge, false
    unfold compDistFP evalLit evalComp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hGe : fpGe e₁ e₂
    · refine ⟨by simp, fun _ ↦ ?_⟩
      have hEqF : fpEq e₁ e₂ = false := by
        cases hEq : fpEq e₁ e₂
        · rfl
        · have := fpGe_of_fpEq hEq; simp_all
      exact thetaFP_isGeOne_of_fpEq_false hEqF
    · simp
  · -- ge, true
    unfold compDistFP evalLit evalComp
    simp only [↓reduceIte]
    cases hNaN1 : e₁.isNaN <;> cases hNaN2 : e₂.isNaN
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, not_fpGe_eq_fpLt h1 hNaN1 hNaN2]
      cases fpLt e₁ e₂ <;> simp [isGeOne_thetaFP_add_one]
    · simp [fpGe_eq_false_of_isNaN (Or.inr hNaN2)]
    · simp [fpGe_eq_false_of_isNaN (Or.inl hNaN1)]
    · simp [fpGe_eq_false_of_isNaN (Or.inl hNaN1)]
  · -- eq, false
    unfold compDistFP evalLit evalComp
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨thetaFP_eq_posZero_of_fpEq, thetaFP_isGeOne_of_fpEq_false⟩
  · -- eq, true
    unfold compDistFP evalLit evalComp
    rw [fpNeq_eq_not_fpEq]
    simp only [↓reduceIte]
    cases fpEq e₁ e₂ <;> simp [isGeOne_one64]
  · -- neq, false
    unfold compDistFP evalLit evalComp
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases fpNeq e₁ e₂ <;> simp [isGeOne_one64]
  · -- neq, true
    unfold compDistFP evalLit evalComp
    rw [fpNeq_eq_not_fpEq]
    simp only [↓reduceIte, Bool.not_not]
    exact ⟨thetaFP_eq_posZero_of_fpEq, thetaFP_isGeOne_of_fpEq_false⟩

/-- Every `Float64`-valued literal distance lies in `{±0.0} ∪ [1, +∞]`. -/
theorem compDistFP_isNonnegTerm (op : CompOp) (negated : Bool) (e₁ e₂ : Float64) :
    IsNonnegTerm (compDistFP op negated e₁ e₂) := by
  rw [isNonnegTerm_iff]
  cases h : evalLit op negated e₁ e₂
  · exact Or.inr ((compDistFP_spec op negated e₁ e₂).2 h)
  · left
    rw [(compDistFP_spec op negated e₁ e₂).1 h]
    exact isZero_posZero

/-- `compDistFP` is IEEE-754 equal to `+0.0` iff the tagged literal holds. -/
theorem compDistFP_fpEq_posZero_iff (op : CompOp) (negated : Bool) (e₁ e₂ : Float64) :
    fpEq (compDistFP op negated e₁ e₂) posZero = true ↔ evalLit op negated e₁ e₂ = true := by
  cases h : evalLit op negated e₁ e₂
  · have h1 := (compDistFP_spec op negated e₁ e₂).2 h
    simp [not_fpEq_posZero_of_isGeOne (by omega) h1]
  · rw [(compDistFP_spec op negated e₁ e₂).1 h]
    simp [fpEq_refl_of_not_isNaN isNaN_posZero]

/-- `compDistFP .eq false e₁ e₂` equals `thetaFP e₁ e₂`. -/
theorem compDistFP_eq_false (e₁ e₂ : Float64) :
    compDistFP .eq false e₁ e₂ = thetaFP e₁ e₂ := by rfl

/-- `thetaFP e₁ e₂` equals `roundRNE 11 53 false (thetaNat e₁ e₂ : ℚ)`. -/
theorem thetaFP_eq_roundRNE (e₁ e₂ : Float64) :
    thetaFP e₁ e₂ = roundRNE 11 53 false (thetaNat e₁ e₂ : ℚ) := by rfl

/-- Lower bound on `thetaNat` when neither operand is NaN and they are not IEEE-754 equal. -/
theorem thetaNat_of_not_isNaN_not_fpEq {e₁ e₂ : IEEE754 eb sb}
    (h1 : e₁.isNaN = false) (h2 : e₂.isNaN = false) (hNeq : fpEq e₁ e₂ = false) :
    thetaNat e₁ e₂ = Int.natAbs ((e₁.toBitsNat : ℤ) - (e₂.toBitsNat : ℤ)) := by
  unfold thetaNat
  simp [h1, h2, hNeq]

/-- Equation lemma for `evalComp` on `.eq`. -/
@[simp]
theorem evalComp_eq (a b : IEEE754 eb sb) : evalComp .eq a b = fpEq a b := by rfl

/-- Equation lemma for `evalComp` on `.lt`. -/
@[simp]
theorem evalComp_lt (a b : IEEE754 eb sb) : evalComp .lt a b = fpLt a b := by rfl

/-- Equation lemma for `evalComp` on `.ge`. -/
@[simp]
theorem evalComp_ge (a b : IEEE754 eb sb) : evalComp .ge a b = fpGe a b := by rfl

/-- Equation lemma for `evalLit`. -/
theorem evalLit_eq_if (op : CompOp) (negated : Bool) (a b : IEEE754 eb sb) :
    evalLit op negated a b = if negated then !(evalComp op a b) else evalComp op a b := by rfl

/-- Real-valued `compDist` equals the cast of `compDistNat`. -/
theorem compDist_eq_natCast (op : CompOp) (negated : Bool) (e₁ e₂ : IEEE754 eb sb) :
    compDist op negated e₁ e₂ = (compDistNat op negated e₁ e₂ : ℝ) := by rfl

end Papers.arxiv_2509_16237
