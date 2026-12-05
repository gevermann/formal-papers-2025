module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar Rahmatullaev, Akbarkhuja
   Tukhtabaev, "Gibbs measure for mixed spins and mixed types model", arXiv:2511.01507,
   https://arxiv.org/abs/2511.01507. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01507.CayleyGibbs
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Translation-Invariant Gibbs Measures, Invariant Set $I_1$, and Theorem `nti`

Section 3 (general translation-invariant compatibility, invariant set $I_1$, Preston's equation,
and Theorem `nti`) of M. Rahmatullaev and A. Tukhtabaev, *"Gibbs measure for mixed spins and
mixed types model"*, `arXiv:2511.01507v1`, formalized under standard Lean axioms.

## Main declarations

* Translation-invariant compatibility & measures: `constField`, `logField`, `operatorW`,
  `SatisfiesTransInvEq`, `satisfiesCompatEq_constField_iff`, `transInvConsistent_two_le`,
  `transInvMeasure`, `map_ballFinset_restrict_transInvMeasure`,
  `finiteGibbsMeasure_constField_ratio`, `transInvMeasure_ne_of_ne`,
  `satisfiesTransInvEq_const_one`, `SatisfiesSysFa1`, `satisfiesSysFa1_eq_one_of_ne`,
  `constVec`, `constVec_satisfiesTransInvEq_iff`, `counterexample_sysFa1_thetaI_eq_one`.
* Invariant set $I_1$: `i1Vec`, `InInvariantI1`, `operatorW_i1Vec`,
  `satisfiesTransInvEq_i1Vec_iff`.
* Preston equation, Theorem `nti`, and counterexamples: `thetaCrit`, `prestonCurve`,
  `PrestonCriticalEq`, `i1Eq_iff_prestonEq`, `preston_unique_of_le`,
  `preston_trichotomy_of_gt`, `thetaCrit_lt_iff_critB`, `theorem_nti_i1`, `pureIsingVec`,
  `counterexample_nti_phase_transition_below_thetaCrit`,
  `counterexample_nti_no_phase_transition_above_thetaCrit`.

## Source correspondence

`Ising-Potts.tex` (`arXiv:2511.01507` v1, lines 367–435):
Eqs. (20)–(21), Remark 2, operator `W`, invariant set $I_1$, Preston's
equation Eq. (25), and Theorem 2.
-/

public section

namespace Papers.arxiv_2511_01507

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal

/-! ### Translation-invariant compatibility equations, operator $W$, and TIGMs -/

section TransInvCompat

/-- Constant boundary field assigning the same vector `h₀ : Bool × Fin q → ℝ` to all sites. -/
@[expose] def constField {V : Type*} {q : ℕ} (h₀ : Bool × Fin q → ℝ) :
    V → Bool × Fin q → ℝ := fun _ ↦ h₀

/-- Definitional unfolding of `constField`. -/
theorem constField_def {V : Type*} {q : ℕ} (h₀ : Bool × Fin q → ℝ) :
    constField (V := V) h₀ = fun _ ↦ h₀ := rfl

/-- Evaluating `constField h₀` at any vertex and spin pair. -/
@[simp, grind =] theorem constField_apply {V : Type*} {q : ℕ} (h₀ : Bool × Fin q → ℝ) (x : V)
    (uv : Bool × Fin q) : constField h₀ x uv = h₀ uv := rfl

/-- Logarithmic boundary field $h_{i,j} = \log z_{i,j}$ recovered from a positive `z` vector. -/
@[expose] noncomputable def logField {q : ℕ} (z : Bool × Fin q → ℝ) (uv : Bool × Fin q) : ℝ :=
  Real.log (z uv)

/-- Definitional unfolding of `logField`. -/
theorem logField_def {q : ℕ} (z : Bool × Fin q → ℝ) (uv : Bool × Fin q) :
    logField z uv = Real.log (z uv) := rfl

/-- Evaluating `zField` on `constField (logField z)` recovers `z` when positive and normalized. -/
theorem zField_constField_logField {V : Type*} {q : ℕ} [NeZero q] {z : Bool × Fin q → ℝ}
    (hzpos : ∀ uv, 0 < z uv) (hzref : z (refSpin q) = 1) (x : V) (i : Bool) (j : Fin q) :
    zField (constField (logField z)) x i j = z (i, j) := by
  rw [zField_def, constField_apply, constField_apply, logField, logField, hzref, Real.log_one,
    sub_zero, Real.exp_log (hzpos (i, j))]

/-- Nonlinear tree-recursion operator $W$ on $\mathbb{R}^{2q-1}$ (represented via normalized
`z : Bool × Fin q → ℝ` with `z (refSpin q) = 1`). -/
@[expose] noncomputable def operatorW {q : ℕ} [NeZero q] (k : ℕ) (θ_I θ_P α : ℝ)
    (z : Bool × Fin q → ℝ) (uv : Bool × Fin q) : ℝ :=
  ((∑ v : Fin q, (θ_I ^ (α * isingSpin uv.1) * z (true, v) +
        θ_I ^ (-(α * isingSpin uv.1)) * z (false, v)) +
      (θ_P ^ (1 - α) - 1) * (θ_I ^ (α * isingSpin uv.1) * z (true, uv.2) +
        θ_I ^ (-(α * isingSpin uv.1)) * z (false, uv.2))) /
    (∑ v ∈ Finset.univ.erase (refPotts q),
        (θ_I ^ (-α) * z (true, v) + θ_I ^ α * z (false, v)) +
      θ_P ^ (1 - α) * (θ_I ^ (-α) * z (true, refPotts q) + θ_I ^ α))) ^ k

/-- Definitional unfolding of `operatorW`. -/
theorem operatorW_def {q : ℕ} [NeZero q] (k : ℕ) (θ_I θ_P α : ℝ) (z : Bool × Fin q → ℝ)
    (uv : Bool × Fin q) : operatorW k θ_I θ_P α z uv =
    ((∑ v : Fin q, (θ_I ^ (α * isingSpin uv.1) * z (true, v) +
          θ_I ^ (-(α * isingSpin uv.1)) * z (false, v)) +
        (θ_P ^ (1 - α) - 1) * (θ_I ^ (α * isingSpin uv.1) * z (true, uv.2) +
          θ_I ^ (-(α * isingSpin uv.1)) * z (false, uv.2))) /
      (∑ v ∈ Finset.univ.erase (refPotts q),
          (θ_I ^ (-α) * z (true, v) + θ_I ^ α * z (false, v)) +
        θ_P ^ (1 - α) * (θ_I ^ (-α) * z (true, refPotts q) + θ_I ^ α))) ^ k := rfl

private lemma operatorW_num_eq_erase {q : ℕ} (θ_I θ_P α : ℝ)
    (z : Bool × Fin q → ℝ) (uv : Bool × Fin q) :
    (∑ v : Fin q, (θ_I ^ (α * isingSpin uv.1) * z (true, v) +
        θ_I ^ (-(α * isingSpin uv.1)) * z (false, v)) +
      (θ_P ^ (1 - α) - 1) * (θ_I ^ (α * isingSpin uv.1) * z (true, uv.2) +
        θ_I ^ (-(α * isingSpin uv.1)) * z (false, uv.2))) =
      ∑ v ∈ Finset.univ.erase uv.2, (θ_I ^ (α * isingSpin uv.1) * z (true, v) +
          θ_I ^ (-(α * isingSpin uv.1)) * z (false, v)) +
        θ_P ^ (1 - α) * (θ_I ^ (α * isingSpin uv.1) * z (true, uv.2) +
          θ_I ^ (-(α * isingSpin uv.1)) * z (false, uv.2)) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ uv.2)]; ring

private lemma operatorW_den_pos {q : ℕ} [NeZero q] {θ_I θ_P α : ℝ}
    (hθI : 0 < θ_I) (hθP : 0 < θ_P) {z : Bool × Fin q → ℝ} (hzpos : ∀ uv, 0 < z uv) :
    0 < ∑ v ∈ Finset.univ.erase (refPotts q),
        (θ_I ^ (-α) * z (true, v) + θ_I ^ α * z (false, v)) +
      θ_P ^ (1 - α) * (θ_I ^ (-α) * z (true, refPotts q) + θ_I ^ α) :=
  add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg
      (mul_pos (Real.rpow_pos_of_pos hθI _) (hzpos _)).le
      (mul_pos (Real.rpow_pos_of_pos hθI _) (hzpos _)).le)
    (mul_pos (Real.rpow_pos_of_pos hθP _)
      (add_pos (mul_pos (Real.rpow_pos_of_pos hθI _) (hzpos _)) (Real.rpow_pos_of_pos hθI _)))

private lemma operatorW_num_pos {q : ℕ} {θ_I θ_P α : ℝ}
    (hθI : 0 < θ_I) (hθP : 0 < θ_P) {z : Bool × Fin q → ℝ} (hzpos : ∀ uv, 0 < z uv)
    (uv : Bool × Fin q) :
    0 < ∑ v : Fin q, (θ_I ^ (α * isingSpin uv.1) * z (true, v) +
        θ_I ^ (-(α * isingSpin uv.1)) * z (false, v)) +
      (θ_P ^ (1 - α) - 1) * (θ_I ^ (α * isingSpin uv.1) * z (true, uv.2) +
        θ_I ^ (-(α * isingSpin uv.1)) * z (false, uv.2)) := by
  rw [operatorW_num_eq_erase]
  exact add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg
      (mul_pos (Real.rpow_pos_of_pos hθI _) (hzpos _)).le
      (mul_pos (Real.rpow_pos_of_pos hθI _) (hzpos _)).le)
    (mul_pos (Real.rpow_pos_of_pos hθP _)
      (add_pos (mul_pos (Real.rpow_pos_of_pos hθI _) (hzpos _))
        (mul_pos (Real.rpow_pos_of_pos hθI _) (hzpos _))))

/-- Evaluating `operatorW` at `(-1, q)` returns `1` whenever `z (-1, q) = 1` and parameters are
positive. -/
theorem operatorW_ref {q : ℕ} [NeZero q] (k : ℕ) {θ_I θ_P α : ℝ} (hθI : 0 < θ_I) (hθP : 0 < θ_P)
    {z : Bool × Fin q → ℝ} (hzpos : ∀ uv, 0 < z uv) (hzref : z (refSpin q) = 1) :
    operatorW k θ_I θ_P α z (refSpin q) = 1 := by
  have hden := (operatorW_den_pos (α := α) hθI hθP hzpos).ne'
  have href : z (false, refPotts q) = 1 := hzref
  rw [operatorW_def, operatorW_num_eq_erase]
  simp only [refSpin_def, isingSpin_false, mul_neg_one, neg_neg, href, mul_one, div_self hden,
    one_pow]

/-- Positivity of `operatorW` under strictly positive interactions and field ratios. -/
theorem operatorW_pos {q : ℕ} [NeZero q] (k : ℕ) {θ_I θ_P α : ℝ} (hθI : 0 < θ_I) (hθP : 0 < θ_P)
    {z : Bool × Fin q → ℝ} (hzpos : ∀ uv, 0 < z uv) (uv : Bool × Fin q) :
    0 < operatorW k θ_I θ_P α z uv :=
  pow_pos (div_pos (operatorW_num_pos hθI hθP hzpos uv) (operatorW_den_pos hθI hθP hzpos)) k

/-- Translation-invariant compatibility equation for a normalized positive boundary ratio vector
`z : Bool × Fin q → ℝ` on the Cayley tree of order `k`. -/
@[expose] def SatisfiesTransInvEq {q : ℕ} [NeZero q] (k : ℕ) (θ_I θ_P α : ℝ)
    (z : Bool × Fin q → ℝ) : Prop :=
  (∀ uv, 0 < z uv) ∧ z (refSpin q) = 1 ∧ ∀ uv, z uv = operatorW k θ_I θ_P α z uv

/-- Definitional unfolding of `SatisfiesTransInvEq`. -/
theorem satisfiesTransInvEq_def {q : ℕ} [NeZero q] (k : ℕ) (θ_I θ_P α : ℝ)
    (z : Bool × Fin q → ℝ) :
    SatisfiesTransInvEq k θ_I θ_P α z ↔
      (∀ uv, 0 < z uv) ∧ z (refSpin q) = 1 ∧ ∀ uv, z uv = operatorW k θ_I θ_P α z uv := Iff.rfl

/-- Characterization of `SatisfiesTransInvEq`. -/
theorem satisfiesTransInvEq_iff {q : ℕ} [NeZero q] (k : ℕ) (θ_I θ_P α : ℝ)
    (z : Bool × Fin q → ℝ) :
    SatisfiesTransInvEq k θ_I θ_P α z ↔
      (∀ uv, 0 < z uv) ∧ z (refSpin q) = 1 ∧ ∀ uv, z uv = operatorW k θ_I θ_P α z uv := Iff.rfl

private lemma compatFactor_constField_logField {V : Type*} {q : ℕ} [NeZero q]
    (J_I₀ J_P₀ α β : ℝ) {z : Bool × Fin q → ℝ} (hzpos : ∀ uv, 0 < z uv)
    (hzref : z (refSpin q) = 1) (x y : V) (i : Bool) (j : Fin q) :
    compatFactor (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀) α β (constField (logField z)) x y i j =
      (∑ v : Fin q, ((Real.exp (β * J_I₀)) ^ (α * isingSpin i) * z (true, v) +
            (Real.exp (β * J_I₀)) ^ (-(α * isingSpin i)) * z (false, v)) +
          ((Real.exp (β * J_P₀)) ^ (1 - α) - 1) *
            ((Real.exp (β * J_I₀)) ^ (α * isingSpin i) * z (true, j) +
              (Real.exp (β * J_I₀)) ^ (-(α * isingSpin i)) * z (false, j))) /
        (∑ v ∈ Finset.univ.erase (refPotts q),
            ((Real.exp (β * J_I₀)) ^ (-α) * z (true, v) +
              (Real.exp (β * J_I₀)) ^ α * z (false, v)) +
          (Real.exp (β * J_P₀)) ^ (1 - α) *
            ((Real.exp (β * J_I₀)) ^ (-α) * z (true, refPotts q) +
              (Real.exp (β * J_I₀)) ^ α)) := by
  let θI := Real.exp (β * J_I₀); let θP := Real.exp (β * J_P₀)
  have hθI : 0 < θI := Real.exp_pos _; have ha : 0 < θI ^ α := Real.rpow_pos_of_pos hθI α
  have hp1 : θI ^ (α * (1 - isingSpin i)) = θI ^ α * θI ^ (-(α * isingSpin i)) := by
    rw [← Real.rpow_add hθI]; congr 1; ring
  have hp2 : θI ^ (-(α * isingSpin i)) * θI ^ (2 * α * isingSpin i) = θI ^ (α * isingSpin i) := by
    rw [← Real.rpow_add hθI]; congr 1; ring
  have hp3 : θI ^ (2 * α) = θI ^ α * θI ^ α := by rw [← Real.rpow_add hθI]; congr 1; ring
  have hp4 : (1 : ℝ) = θI ^ α * θI ^ (-α) := by
    rw [← Real.rpow_add hθI, add_neg_cancel, Real.rpow_zero]
  change ((thetaI β (fun _ _ ↦ J_I₀) x y) ^ (α * (1 - isingSpin i)) *
      ((∑ v : Fin q, ((thetaI β (fun _ _ ↦ J_I₀) x y) ^ (2 * α * isingSpin i) *
            zField (constField (logField z)) y true v +
          zField (constField (logField z)) y false v)) +
        ((thetaP β (fun _ _ ↦ J_P₀) x y) ^ (1 - α) - 1) *
          ((thetaI β (fun _ _ ↦ J_I₀) x y) ^ (2 * α * isingSpin i) *
            zField (constField (logField z)) y true j +
          zField (constField (logField z)) y false j))) /
    (∑ v ∈ Finset.univ.erase (refPotts q),
        (zField (constField (logField z)) y true v +
          (thetaI β (fun _ _ ↦ J_I₀) x y) ^ (2 * α) *
            zField (constField (logField z)) y false v) +
      (thetaP β (fun _ _ ↦ J_P₀) x y) ^ (1 - α) *
        (zField (constField (logField z)) y true (refPotts q) +
          (thetaI β (fun _ _ ↦ J_I₀) x y) ^ (2 * α))) = _
  simp_rw [thetaI_def, thetaP_def, zField_constField_logField hzpos hzref]
  have hnum : θI ^ (α * (1 - isingSpin i)) *
        ((∑ v : Fin q, (θI ^ (2 * α * isingSpin i) * z (true, v) + z (false, v))) +
          (θP ^ (1 - α) - 1) * (θI ^ (2 * α * isingSpin i) * z (true, j) + z (false, j))) =
      θI ^ α * (∑ v : Fin q, (θI ^ (α * isingSpin i) * z (true, v) +
          θI ^ (-(α * isingSpin i)) * z (false, v)) +
        (θP ^ (1 - α) - 1) * (θI ^ (α * isingSpin i) * z (true, j) +
          θI ^ (-(α * isingSpin i)) * z (false, j))) := by
    rw [hp1, mul_assoc]; congr 1; rw [mul_add, Finset.mul_sum]
    exact congr_arg₂ (· + ·)
      (Finset.sum_congr rfl fun v _ ↦ by linear_combination z (true, v) * hp2)
      (by linear_combination (θP ^ (1 - α) - 1) * z (true, j) * hp2)
  have hden : ∑ v ∈ Finset.univ.erase (refPotts q),
          (z (true, v) + θI ^ (2 * α) * z (false, v)) +
        θP ^ (1 - α) * (z (true, refPotts q) + θI ^ (2 * α)) =
      θI ^ α * (∑ v ∈ Finset.univ.erase (refPotts q),
          (θI ^ (-α) * z (true, v) + θI ^ α * z (false, v)) +
        θP ^ (1 - α) * (θI ^ (-α) * z (true, refPotts q) + θI ^ α)) := by
    conv_rhs => rw [mul_add, Finset.mul_sum]
    exact congr_arg₂ (· + ·)
      (Finset.sum_congr rfl fun v _ ↦ by linear_combination z (true, v) * hp4 + z (false, v) * hp3)
      (by linear_combination θP ^ (1 - α) * z (true, refPotts q) * hp4 + θP ^ (1 - α) * hp3)
  rw [hnum, hden, mul_div_mul_left _ _ ha.ne']

/-- Equivalence connecting non-root compatibility on `RegularTreeVertex (k + 1)` with constant
couplings `J_I₀, J_P₀` and `constField (logField z)` to `SatisfiesTransInvEq`. -/
theorem satisfiesCompatEq_constField_iff {k q : ℕ} [NeZero q] (J_I₀ J_P₀ α β : ℝ)
    {z : Bool × Fin q → ℝ} (hzpos : ∀ uv, 0 < z uv) (hzref : z (refSpin q) = 1) :
    (∀ x : RegularTreeVertex (k + 1), x ≠ regularTreeRoot (k + 1) →
        SatisfiesCompatEq (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
          (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀) α β (constField (logField z)) x) ↔
      SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z := by
  have hprod : ∀ (x : RegularTreeVertex (k + 1)), x ≠ regularTreeRoot (k + 1) → ∀ i j,
      (∏ y ∈ directSuccessors (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1)) x,
          compatFactor (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀) α β
            (constField (logField z)) x y i j) =
        operatorW k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z (i, j) := fun x hx i j ↦ by
    rw [Finset.prod_congr rfl fun y _ ↦
        compatFactor_constField_logField J_I₀ J_P₀ α β hzpos hzref x y i j,
      Finset.prod_const, card_directSuccessors_of_ne_root k hx, operatorW_def]
  refine ⟨fun hc ↦ ⟨hzpos, hzref, fun ⟨i, j⟩ ↦ ?_⟩, fun hti x hx i j ↦ ?_⟩
  · let x₀ : RegularTreeVertex (k + 1) := RegularTreeBranch.branch ⟨0, Nat.succ_pos k⟩ []
    have hx₀ : x₀ ≠ regularTreeRoot (k + 1) := by
      change (RegularTreeBranch.branch ⟨0, Nat.succ_pos k⟩ [] : RegularTreeBranch k) ≠
        RegularTreeBranch.base; simp
    have h := hc x₀ hx₀ i j; rwa [zField_constField_logField hzpos hzref, hprod x₀ hx₀ i j] at h
  · rw [zField_constField_logField hzpos hzref, hprod x hx i j]; exact hti.2.2 (i, j)

/-- A solution of `SatisfiesTransInvEq` yields consistent finite-volume Gibbs measures for all
$n \ge 2$ on `RegularTreeVertex (k + 1)`. -/
theorem transInvConsistent_two_le {k q : ℕ} [NeZero q] (J_I₀ J_P₀ α β : ℝ)
    {z : Bool × Fin q → ℝ}
    (hz : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z) :
    ∀ n : ℕ, 2 ≤ n →
      IsConsistent (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α β
        (constField (logField z)) n :=
  (forall_two_le_isConsistent_iff (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
      (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α β
      (constField (logField z))).mpr
    ((satisfiesCompatEq_constField_iff J_I₀ J_P₀ α β hz.1 hz.2.1).mpr hz)

/-- Translation-invariant splitting Gibbs probability measure (TIGM) on
`RegularTreeVertex (k + 1)` associated with a fixed point `z` of `operatorW`. -/
noncomputable def transInvMeasure {k q : ℕ} [NeZero q] (J_I₀ J_P₀ α β : ℝ)
    {z : Bool × Fin q → ℝ}
    (hz : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z) :
    Measure (RegularTreeVertex (k + 1) → Bool × Fin q) :=
  splittingGibbsMeasureFromOne (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
    (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α β
    (constField (logField z)) (transInvConsistent_two_le J_I₀ J_P₀ α β hz)

/-- `transInvMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTransInvMeasure {k q : ℕ} [NeZero q] (J_I₀ J_P₀ α β : ℝ)
    {z : Bool × Fin q → ℝ}
    (hz : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z) :
    IsProbabilityMeasure (transInvMeasure J_I₀ J_P₀ α β hz) :=
  instIsProbabilityMeasureSplittingGibbsMeasureFromOne _ _ _ _ _ _ _ _ _ _

/-- Restricting `transInvMeasure` to $V_n$ ($n \ge 1$) recovers the finite-volume Gibbs measure. -/
theorem map_ballFinset_restrict_transInvMeasure {k q : ℕ} [NeZero q] (J_I₀ J_P₀ α β : ℝ)
    {z : Bool × Fin q → ℝ}
    (hz : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z)
    {n : ℕ} (hn : 1 ≤ n) :
    (transInvMeasure J_I₀ J_P₀ α β hz).map
        (ballFinset (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1)) n).restrict =
      finiteGibbsMeasure (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α β
        (constField (logField z)) n :=
  map_ballFinset_restrict_splittingGibbsMeasureFromOne _ _ _ _ _ _ _ _ _ _ hn

/-- Chosen first-generation child `y₀ ∈ W₁` of `regularTreeRoot (k + 1)`. -/
@[expose] def chosenFirstChild (k : ℕ) : RegularTreeVertex (k + 1) :=
  RegularTreeBranch.branch ⟨0, Nat.succ_pos k⟩ []

/-- Configuration on $V_1$ assigning `uv` at `chosenFirstChild k` and `refSpin q` elsewhere. -/
@[expose] noncomputable def singleSiteBallOneConfig {k q : ℕ} [NeZero q] (uv : Bool × Fin q) :
    ballFinset (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1)) 1 → Bool × Fin q :=
  fun v ↦ if v.1 = chosenFirstChild k then uv else refSpin q

private lemma chosenFirstChild_mem_directSuccessors (k : ℕ) :
    chosenFirstChild k ∈ directSuccessors (isTree_regularTreeGraph (k + 1))
      (regularTreeRoot (k + 1)) (regularTreeRoot (k + 1)) := by
  rw [directSuccessors_regularTreeRoot]
  exact Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos k⟩, Finset.mem_univ _, rfl⟩

/-- Exact finite-volume probability ratio on $V_1$ comparing `singleSiteBallOneConfig uv` to the
all-reference configuration, isolating `z uv` cleanly up to a strictly positive edge factor. -/
theorem finiteGibbsMeasure_constField_ratio {k q : ℕ} [NeZero q] (J_I₀ J_P₀ α β : ℝ)
    {z : Bool × Fin q → ℝ} (hzpos : ∀ uv, 0 < z uv) (hzref : z (refSpin q) = 1)
    (uv : Bool × Fin q) :
    (finiteGibbsMeasure (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α β
        (constField (logField z)) 1).real {singleSiteBallOneConfig uv} /
      (finiteGibbsMeasure (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α β
        (constField (logField z)) 1).real {fun _ ↦ refSpin q} =
      Real.exp (-β * (α * J_I₀ * (isingSpin uv.1 + 1) +
        (1 - α) * J_P₀ * (1 - if refPotts q = uv.2 then 1 else 0))) * z uv := by
  let hT := isTree_regularTreeGraph (k + 1); let r := regularTreeRoot (k + 1)
  let y₀ := chosenFirstChild k; let h := constField (logField z) (V := RegularTreeVertex (k + 1))
  let σ₁ := singleSiteBallOneConfig (k := k) uv
  let σ₀ : ballFinset hT r 1 → Bool × Fin q := fun _ ↦ refSpin q
  have hZpos := partitionFunction_pos hT r (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α β h 1
  rw [finiteGibbsMeasure_real_singleton, finiteGibbsMeasure_real_singleton,
    div_div_div_cancel_right₀ hZpos.ne']
  have hy₀_succ : y₀ ∈ directSuccessors hT r r := chosenFirstChild_mem_directSuccessors k
  have hy₀_ne_r : y₀ ≠ r := by
    change (RegularTreeBranch.branch ⟨0, Nat.succ_pos k⟩ [] : RegularTreeBranch k) ≠
      RegularTreeBranch.base; simp
  have hW1 : shellFinset hT r 1 = directSuccessors hT r r := by
    rw [shellFinset_eq_biUnion_directSuccessors hT r le_rfl, shellFinset_zero]
    ext a; simp only [Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left]
  have hex_r₁ : extendConfig (ballFinset hT r 1) σ₁ r = refSpin q := by
    rw [extendConfig_of_mem _ (root_mem_ballFinset hT r 1)]
    exact ite_eq_right_iff.mpr fun e ↦ absurd e.symm hy₀_ne_r
  have hex_r₀ : extendConfig (ballFinset hT r 1) σ₀ r = refSpin q :=
    extendConfig_of_mem _ (root_mem_ballFinset hT r 1)
  have hex_y₁ : ∀ y ∈ directSuccessors hT r r,
      extendConfig (ballFinset hT r 1) σ₁ y = if y = y₀ then uv else refSpin q := fun y hy ↦ by
    rw [extendConfig_of_mem _ (shellFinset_subset_ballFinset hT r 1 (hW1 ▸ hy))]; rfl
  have hex_y₀ : ∀ y ∈ directSuccessors hT r r,
      extendConfig (ballFinset hT r 1) σ₀ y = refSpin q := fun y hy ↦
    extendConfig_of_mem _ (shellFinset_subset_ballFinset hT r 1 (hW1 ▸ hy))
  have hL1 : ∀ (f : RegularTreeVertex (k + 1) → RegularTreeVertex (k + 1) → ℝ)
      (hf : ∀ a b, f a b = f b a), (∑ e ∈ edgeFinsetInBall hT r 1, Sym2.lift ⟨f, hf⟩ e) =
        ∑ y ∈ directSuccessors hT r r, f r y := fun f hf ↦ by
    rw [sum_edgeFinsetInBall_eq_add hT r le_rfl f hf, edgeFinsetInBall_zero, Finset.sum_empty,
      zero_add, shellFinset_zero, Finset.sum_singleton]
  have hsum_succ : ∀ (g : Bool × Fin q → ℝ), (∑ y ∈ directSuccessors hT r r,
        (g (extendConfig (ballFinset hT r 1) σ₁ y) - g (extendConfig (ballFinset hT r 1) σ₀ y))) =
      g uv - g (refSpin q) := fun g ↦ by
    rw [← Finset.add_sum_erase _ _ hy₀_succ, Finset.sum_eq_zero fun y hy ↦ by
      rw [hex_y₁ y (Finset.mem_of_mem_erase hy), hex_y₀ y (Finset.mem_of_mem_erase hy)]
      simp only [Finset.ne_of_mem_erase hy, ite_false, sub_self],
      add_zero, hex_y₁ y₀ hy₀_succ, hex_y₀ y₀ hy₀_succ]; simp only [ite_true]
  have hI_diff : (∑ e ∈ edgeFinsetInBall hT r 1, Sym2.lift ⟨fun x y ↦ J_I₀ *
        isingSpin (extendConfig (ballFinset hT r 1) σ₁ x).1 *
        isingSpin (extendConfig (ballFinset hT r 1) σ₁ y).1,
        symm_ising_prod (fun _ _ ↦ J_I₀) (fun _ _ ↦ rfl) _⟩ e) -
      (∑ e ∈ edgeFinsetInBall hT r 1, Sym2.lift ⟨fun x y ↦ J_I₀ *
        isingSpin (extendConfig (ballFinset hT r 1) σ₀ x).1 *
        isingSpin (extendConfig (ballFinset hT r 1) σ₀ y).1,
        symm_ising_prod (fun _ _ ↦ J_I₀) (fun _ _ ↦ rfl) _⟩ e) = -J_I₀ * (isingSpin uv.1 + 1) := by
    rw [hL1, hL1, ← Finset.sum_sub_distrib]; simp_rw [hex_r₁, hex_r₀, refSpin_def, isingSpin_false]
    have hs := hsum_succ fun s ↦ J_I₀ * (-1) * isingSpin s.1
    simp only [refSpin_def, isingSpin_false] at hs; rw [hs]; ring
  have hP_diff : (∑ e ∈ edgeFinsetInBall hT r 1, Sym2.lift ⟨fun x y ↦ J_P₀ *
        if (extendConfig (ballFinset hT r 1) σ₁ x).2 =
          (extendConfig (ballFinset hT r 1) σ₁ y).2 then 1 else 0,
        symm_potts_prod (fun _ _ ↦ J_P₀) (fun _ _ ↦ rfl) _⟩ e) -
      (∑ e ∈ edgeFinsetInBall hT r 1, Sym2.lift ⟨fun x y ↦ J_P₀ *
        if (extendConfig (ballFinset hT r 1) σ₀ x).2 =
          (extendConfig (ballFinset hT r 1) σ₀ y).2 then 1 else 0,
        symm_potts_prod (fun _ _ ↦ J_P₀) (fun _ _ ↦ rfl) _⟩ e) =
      -J_P₀ * (1 - if refPotts q = uv.2 then 1 else 0) := by
    rw [hL1, hL1, ← Finset.sum_sub_distrib]; simp_rw [hex_r₁, hex_r₀, refSpin_def]
    have hs := hsum_succ fun s ↦ J_P₀ * if refPotts q = s.2 then 1 else 0
    simp only [refSpin_def, ite_true] at hs
    calc _ = (J_P₀ * if refPotts q = uv.2 then 1 else 0) - J_P₀ * 1 := hs
      _ = _ := by split_ifs <;> ring
  have hbd_diff : (∑ x ∈ shellFinset hT r 1, h x (extendConfig (ballFinset hT r 1) σ₁ x)) -
      (∑ x ∈ shellFinset hT r 1, h x (extendConfig (ballFinset hT r 1) σ₀ x)) = logField z uv := by
    rw [hW1, ← Finset.sum_sub_distrib]
    simpa [h, constField_apply, logField, hzref] using hsum_succ (logField z)
  rw [boltzmannWeight_def, boltzmannWeight_def, ← Real.exp_sub]
  have hH : isingPottsHamiltonian hT r (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α 1 σ₁ -
      isingPottsHamiltonian hT r (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α 1 σ₀ =
      -α * (-J_I₀ * (isingSpin uv.1 + 1)) -
        (1 - α) * (-J_P₀ * (1 - if refPotts q = uv.2 then 1 else 0)) := by
    rw [isingPottsHamiltonian_def, isingPottsHamiltonian_def, ← hI_diff, ← hP_diff]; ring
  have harg : (-β * isingPottsHamiltonian hT r (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α 1 σ₁ +
        ∑ x ∈ shellFinset hT r 1, h x (extendConfig (ballFinset hT r 1) σ₁ x)) -
      (-β * isingPottsHamiltonian hT r (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α 1 σ₀ +
        ∑ x ∈ shellFinset hT r 1, h x (extendConfig (ballFinset hT r 1) σ₀ x)) =
      -β * (α * J_I₀ * (isingSpin uv.1 + 1) +
        (1 - α) * J_P₀ * (1 - if refPotts q = uv.2 then 1 else 0)) + Real.log (z uv) := by
    rw [logField] at hbd_diff; linear_combination -β * hH + hbd_diff
  rw [harg, Real.exp_add, Real.exp_log (hzpos uv)]

/-- Distinct solutions of `SatisfiesTransInvEq` induce distinct translation-invariant splitting
Gibbs measures on `RegularTreeVertex (k + 1)`. -/
theorem transInvMeasure_ne_of_ne {k q : ℕ} [NeZero q] (J_I₀ J_P₀ α β : ℝ)
    {z₁ z₂ : Bool × Fin q → ℝ}
    (hz₁ : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₁)
    (hz₂ : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₂)
    (hne : z₁ ≠ z₂) :
    transInvMeasure J_I₀ J_P₀ α β hz₁ ≠ transInvMeasure J_I₀ J_P₀ α β hz₂ := by
  intro hmu
  have hmap := congrArg (Measure.map
    (ballFinset (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1)) 1).restrict) hmu
  rw [map_ballFinset_restrict_transInvMeasure J_I₀ J_P₀ α β hz₁ le_rfl,
    map_ballFinset_restrict_transInvMeasure J_I₀ J_P₀ α β hz₂ le_rfl] at hmap
  apply hne; ext uv
  have h1 := finiteGibbsMeasure_constField_ratio (k := k) J_I₀ J_P₀ α β hz₁.1 hz₁.2.1 uv
  have h2 := finiteGibbsMeasure_constField_ratio (k := k) J_I₀ J_P₀ α β hz₂.1 hz₂.2.1 uv
  rw [hmap] at h1; exact mul_left_cancel₀ (Real.exp_ne_zero _) (h1.symm.trans h2)

/-- Two `transInvMeasure`s coincide iff their fixed-point vectors coincide. -/
theorem transInvMeasure_eq_iff {k q : ℕ} [NeZero q] (J_I₀ J_P₀ α β : ℝ)
    {z₁ z₂ : Bool × Fin q → ℝ}
    (hz₁ : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₁)
    (hz₂ : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₂) :
    transInvMeasure J_I₀ J_P₀ α β hz₁ = transInvMeasure J_I₀ J_P₀ α β hz₂ ↔ z₁ = z₂ :=
  ⟨fun h ↦ by_contra fun hne ↦ transInvMeasure_ne_of_ne J_I₀ J_P₀ α β hz₁ hz₂ hne h,
    fun h ↦ by subst h; rfl⟩

/-- Remark (`trivial`): the all-ones vector `fun _ ↦ 1` always solves `SatisfiesTransInvEq`. -/
theorem satisfiesTransInvEq_const_one {q : ℕ} [NeZero q] (k : ℕ) {θ_I θ_P : ℝ}
    (hθI : 0 < θ_I) (hθP : 0 < θ_P) (α : ℝ) :
    SatisfiesTransInvEq k θ_I θ_P α (fun _ : Bool × Fin q ↦ 1) := by
  refine ⟨fun _ ↦ one_pos, rfl, fun ⟨i, j⟩ ↦ ?_⟩
  let z1 : Bool × Fin q → ℝ := fun _ ↦ 1; change z1 (i, j) = operatorW k θ_I θ_P α z1 (i, j)
  have hden := (operatorW_den_pos (α := α) hθI hθP (fun _ : Bool × Fin q ↦ one_pos)).ne'
  rw [operatorW_def, operatorW_num_eq_erase]
  have hsum : ∀ (a : ℝ) (c : Fin q),
      ∑ v ∈ Finset.univ.erase c, (θ_I ^ a * z1 (true, v) + θ_I ^ (-a) * z1 (false, v)) +
          θ_P ^ (1 - α) * (θ_I ^ a * z1 (true, c) + θ_I ^ (-a) * z1 (false, c)) =
        (θ_I ^ a + θ_I ^ (-a)) * ((q : ℝ) - 1 + θ_P ^ (1 - α)) := fun a c ↦ by
    simp only [z1, mul_one, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos q), Nat.cast_one]; ring
  have hsymm : θ_I ^ (α * isingSpin i) + θ_I ^ (-(α * isingSpin i)) = θ_I ^ α + θ_I ^ (-α) := by
    cases i <;> simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg_one, neg_neg, add_comm]
  have hden_eq : ∑ v ∈ Finset.univ.erase (refPotts q),
        (θ_I ^ (-α) * z1 (true, v) + θ_I ^ α * z1 (false, v)) +
      θ_P ^ (1 - α) * (θ_I ^ (-α) * z1 (true, refPotts q) + θ_I ^ α) =
      (θ_I ^ α + θ_I ^ (-α)) * ((q : ℝ) - 1 + θ_P ^ (1 - α)) := by
    have h := hsum (-α) (refPotts q); simp only [z1, neg_neg, mul_one, add_comm (θ_I ^ (-α))] at h ⊢
    exact h
  rw [hsum, hsymm, ← hden_eq, div_self hden, one_pow]

/-- The all-ones vector induces `constField (logField (fun _ ↦ 1)) = 0`, satisfying
`SatisfiesCompatEq` at every vertex including `regularTreeRoot (k + 1)`. -/
theorem forall_compatEq_constField_const_one {k q : ℕ} [NeZero q] (J_I₀ J_P₀ α β : ℝ) :
    ∀ x : RegularTreeVertex (k + 1),
      SatisfiesCompatEq (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀) α β
        (constField (logField (fun _ : Bool × Fin q ↦ 1))) x := fun x i j ↦ by
  rw [zField_constField_logField (fun _ ↦ one_pos) rfl]
  refine (Finset.prod_eq_one fun y _ ↦ ?_).symm
  rw [compatFactor_constField_logField J_I₀ J_P₀ α β (fun _ ↦ one_pos) rfl]
  simpa [operatorW_def] using ((satisfiesTransInvEq_const_one 1 (Real.exp_pos (β * J_I₀))
    (Real.exp_pos (β * J_P₀)) α (q := q)).2.2 (i, j)).symm

/-- Constant-`1` boundary field is consistent at every radius $n \ge 1$. -/
theorem forall_isConsistent_constField_const_one {k q : ℕ} [NeZero q] (J_I₀ J_P₀ α β : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      IsConsistent (isTree_regularTreeGraph (k + 1)) (regularTreeRoot (k + 1))
        (fun _ _ ↦ J_I₀) (fun _ _ ↦ J_P₀) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) α β
        (constField (logField (fun _ : Bool × Fin q ↦ 1))) n :=
  (forall_isConsistent_iff _ _ _ _ _ _ _ _ _).mpr
    (forall_compatEq_constField_const_one J_I₀ J_P₀ α β)

/-- Constant vector `(z, ..., z)` in $\mathbb{R}^{2q-1}$, normalized to `1` at `refSpin q`. -/
@[expose] def constVec {q : ℕ} [NeZero q] (c : ℝ) (uv : Bool × Fin q) : ℝ :=
  if uv = refSpin q then 1 else c

/-- Definitional unfolding of `constVec`. -/
theorem constVec_def {q : ℕ} [NeZero q] (c : ℝ) (uv : Bool × Fin q) :
    constVec c uv = if uv = refSpin q then 1 else c := rfl

/-- Evaluating `constVec`. -/
@[simp, grind =] theorem constVec_apply {q : ℕ} [NeZero q] (c : ℝ) (uv : Bool × Fin q) :
    constVec c uv = if uv = refSpin q then 1 else c := rfl

/-- System `(sys fa1)` obtained by evaluating `(funceqti)` on `(z, ..., z)` at $j \ne q$. -/
@[expose] noncomputable def SatisfiesSysFa1 (k q : ℕ) (θ_I θ_P α z : ℝ) : Prop :=
  z = ((z * (θ_I ^ α + θ_I ^ (-α)) * (θ_P ^ (1 - α) + q - 2) + θ_I ^ α * z + θ_I ^ (-α)) /
      (z * (θ_I ^ α + θ_I ^ (-α)) * (q - 1) +
        θ_P ^ (1 - α) * (θ_I ^ (-α) * z + θ_I ^ α))) ^ k ∧
  z = ((z * (θ_I ^ α + θ_I ^ (-α)) * (θ_P ^ (1 - α) + q - 2) + θ_I ^ (-α) * z + θ_I ^ α) /
      (z * (θ_I ^ α + θ_I ^ (-α)) * (q - 1) +
        θ_P ^ (1 - α) * (θ_I ^ (-α) * z + θ_I ^ α))) ^ k

/-- Definitional unfolding of `SatisfiesSysFa1`. -/
theorem satisfiesSysFa1_def (k q : ℕ) (θ_I θ_P α z : ℝ) :
    SatisfiesSysFa1 k q θ_I θ_P α z ↔
      z = ((z * (θ_I ^ α + θ_I ^ (-α)) * (θ_P ^ (1 - α) + q - 2) + θ_I ^ α * z + θ_I ^ (-α)) /
          (z * (θ_I ^ α + θ_I ^ (-α)) * (q - 1) +
            θ_P ^ (1 - α) * (θ_I ^ (-α) * z + θ_I ^ α))) ^ k ∧
      z = ((z * (θ_I ^ α + θ_I ^ (-α)) * (θ_P ^ (1 - α) + q - 2) + θ_I ^ (-α) * z + θ_I ^ α) /
          (z * (θ_I ^ α + θ_I ^ (-α)) * (q - 1) +
            θ_P ^ (1 - α) * (θ_I ^ (-α) * z + θ_I ^ α))) ^ k := Iff.rfl

/-- Under $\theta_I^\alpha \ne 1$, the system `(sys fa1)` has unique positive solution $z = 1$. -/
theorem satisfiesSysFa1_eq_one_of_ne {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q)
    {θ_I θ_P α z : ℝ} (hθI : 0 < θ_I) (hθP : 0 < θ_P) (hz : 0 < z) (ha : θ_I ^ α ≠ 1)
    (hsys : SatisfiesSysFa1 k q θ_I θ_P α z) : z = 1 := by
  let a := θ_I ^ α; let b := θ_P ^ (1 - α)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hθI α
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hθP (1 - α)
  have hneg : θ_I ^ (-α) = a⁻¹ := Real.rpow_neg hθI.le α
  have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hbq : 0 < b + (q : ℝ) - 2 := by linarith
  have hD : 0 < z * (a + a⁻¹) * (q - 1) + b * (a⁻¹ * z + a) := by positivity
  have hN1 : 0 < z * (a + a⁻¹) * (b + q - 2) + a * z + a⁻¹ := by positivity
  have hN2 : 0 < z * (a + a⁻¹) * (b + q - 2) + a⁻¹ * z + a := by positivity
  obtain ⟨h1, h2⟩ := hsys
  change z = ((z * (a + θ_I ^ (-α)) * (b + q - 2) + a * z + θ_I ^ (-α)) /
    (z * (a + θ_I ^ (-α)) * (q - 1) + b * (θ_I ^ (-α) * z + a))) ^ k at h1
  change z = ((z * (a + θ_I ^ (-α)) * (b + q - 2) + θ_I ^ (-α) * z + a) /
    (z * (a + θ_I ^ (-α)) * (q - 1) + b * (θ_I ^ (-α) * z + a))) ^ k at h2
  rw [hneg] at h1 h2
  have hdiv := (pow_left_inj₀ (div_pos hN1 hD).le (div_pos hN2 hD).le (by omega : k ≠ 0)).mp
    (h1.symm.trans h2)
  have hfac : (a - a⁻¹) * (z - 1) = 0 := by linarith [(div_left_inj₀ hD.ne').mp hdiv]
  have ha_ne : a - a⁻¹ ≠ 0 := fun e ↦ by
    have hm := congrArg (· * a) (sub_eq_zero.mp e); rw [inv_mul_cancel₀ ha_pos.ne'] at hm
    rcases mul_eq_zero.mp (show (a - 1) * (a + 1) = 0 by linarith) with h | h
    · exact ha (sub_eq_zero.mp h)
    · linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ha_ne)

private lemma constVec_erase_sum {q : ℕ} [NeZero q] (c₁ c₂ z : ℝ) :
    ∑ v ∈ Finset.univ.erase (refPotts q),
        (c₁ * constVec z (true, v) + c₂ * constVec z (false, v)) =
      z * (c₁ + c₂) * ((q : ℝ) - 1) := by
  have ht : ∀ v ∈ Finset.univ.erase (refPotts q),
      c₁ * constVec z (true, v) + c₂ * constVec z (false, v) = z * (c₁ + c₂) := fun v hv ↦ by
    have h1 : ((true, v) : Bool × Fin q) ≠ refSpin q := fun e ↦ by cases congrArg Prod.fst e
    have h2 : ((false, v) : Bool × Fin q) ≠ refSpin q :=
      fun e ↦ (Finset.ne_of_mem_erase hv) (congrArg Prod.snd e)
    simp only [constVec_apply, h1, h2, ite_false]; ring
  rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos q), Nat.cast_one]; ring

/-- For all `θ_I > 0, θ_P > 0, α : ℝ, k ≥ 1, q ≥ 2`, `constVec z` solves `SatisfiesTransInvEq`
if and only if `z = 1` (using `(1, q)` when `θ_I ^ α = 1` and `(sys fa1)` otherwise). -/
theorem constVec_satisfiesTransInvEq_iff {k q : ℕ} [NeZero q] (hk : 1 ≤ k) (hq : 2 ≤ q)
    {θ_I θ_P : ℝ} (hθI : 0 < θ_I) (hθP : 0 < θ_P) (α z : ℝ) :
    SatisfiesTransInvEq k θ_I θ_P α (constVec (q := q) z) ↔ z = 1 := by
  refine ⟨fun h ↦ ?_, fun hz ↦ ?_⟩
  · let j₀ : Fin q := ⟨0, Nat.lt_of_lt_of_le (by decide) hq⟩
    have hj₀ : j₀ ≠ refPotts q := fun e ↦ by have : (0 : ℕ) = q - 1 := congrArg Fin.val e; omega
    have hne_t : ((true, j₀) : Bool × Fin q) ≠ refSpin q := fun e ↦ by cases congrArg Prod.fst e
    have hne_f : ((false, j₀) : Bool × Fin q) ≠ refSpin q := fun e ↦ hj₀ (congrArg Prod.snd e)
    have htr : ((true, refPotts q) : Bool × Fin q) ≠ refSpin q := fun e ↦ by
      cases congrArg Prod.fst e
    have hz_pos : 0 < z := by simpa [constVec_apply, hne_t] using h.1 (true, j₀)
    have hsum_d : ∑ v ∈ Finset.univ.erase (refPotts q),
          (θ_I ^ (-α) * constVec z (true, v) + θ_I ^ α * constVec z (false, v)) +
        θ_P ^ (1 - α) * (θ_I ^ (-α) * constVec z (true, refPotts q) + θ_I ^ α) =
        z * (θ_I ^ α + θ_I ^ (-α)) * ((q : ℝ) - 1) +
          θ_P ^ (1 - α) * (θ_I ^ (-α) * z + θ_I ^ α) := by
      rw [constVec_erase_sum]; simp only [constVec_apply, htr, ite_false]; ring
    by_cases ha : θ_I ^ α = 1
    · have hna : θ_I ^ (-α) = 1 := by rw [Real.rpow_neg hθI.le, ha, inv_one]
      have hq_eq := h.2.2 (true, refPotts q)
      rw [operatorW_def, operatorW_num_eq_erase, hsum_d, isingSpin_true, mul_one,
        constVec_erase_sum, show constVec (q := q) z (false, refPotts q) = 1 from
          ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne] at hq_eq
      simp only [constVec_apply, htr, ite_false, mul_one, ha, hna] at hq_eq
      have hsame : z * (1 + 1) * ((q : ℝ) - 1) + θ_P ^ (1 - α) * (1 * z + 1) ≠ 0 := by
        have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq
        have hb : 0 < θ_P ^ (1 - α) := Real.rpow_pos_of_pos hθP _; nlinarith
      rwa [show z * (1 + 1) * ((q : ℝ) - 1) + θ_P ^ (1 - α) * (1 * z + 1) =
          z * (1 + 1) * ((q : ℝ) - 1) + θ_P ^ (1 - α) * (1 * z + 1) from rfl,
        div_self hsame, one_pow] at hq_eq
    · refine satisfiesSysFa1_eq_one_of_ne hk hq hθI hθP hz_pos ha ⟨?_, ?_⟩
      · have ht := h.2.2 (true, j₀)
        rw [operatorW_def, hsum_d, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _),
          constVec_erase_sum] at ht
        simp only [isingSpin_true, mul_one, constVec_apply, htr, hne_t, hne_f, ite_false,
          show (false, refPotts q) = refSpin q from rfl, ite_true] at ht
        convert ht using 3; ring
      · have hf := h.2.2 (false, j₀)
        rw [operatorW_def, hsum_d, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _),
          constVec_erase_sum] at hf
        simp only [isingSpin_false, mul_neg_one, neg_neg, constVec_apply, htr, hne_t, hne_f,
          ite_false, show (false, refPotts q) = refSpin q from rfl, ite_true] at hf
        convert hf using 3; ring
  · subst hz
    rw [show constVec (q := q) (1 : ℝ) = fun _ ↦ 1 from funext fun uv ↦ by simp [constVec_apply]]
    exact satisfiesTransInvEq_const_one k hθI hθP α

/-- Counterexample for `(sys fa1)` when $\theta_I^\alpha = 1$: both at $(\alpha = 1/2, J_I = 0,
J_P = \log 100)$ and at $(\alpha = 0, J_I = 1, J_P = \log 10)$ ($k = 2, q = 3, \beta = 1$), we have
$\theta_I^\alpha = 1$ and `(sys fa1)` admits $z = 1/4 \ne 1$, whereas full compatibility
`SatisfiesTransInvEq` on `constVec (1 / 4)` still fails. -/
theorem counterexample_sysFa1_thetaI_eq_one :
    (let θ_I := Real.exp (1 * 0); let θ_P := Real.exp (1 * Real.log 100)
      θ_I ^ (1 / 2 : ℝ) = 1 ∧ SatisfiesSysFa1 2 3 θ_I θ_P (1 / 2) (1 / 4) ∧
        (1 / 4 : ℝ) ≠ 1 ∧ ¬ SatisfiesTransInvEq 2 θ_I θ_P (1 / 2) (constVec (q := 3) (1 / 4))) ∧
    (let θ_I := Real.exp (1 * 1); let θ_P := Real.exp (1 * Real.log 10)
      θ_I ^ (0 : ℝ) = 1 ∧ SatisfiesSysFa1 2 3 θ_I θ_P 0 (1 / 4) ∧
        (1 / 4 : ℝ) ≠ 1 ∧ ¬ SatisfiesTransInvEq 2 θ_I θ_P 0 (constVec (q := 3) (1 / 4))) := by
  refine ⟨?_, ?_⟩
  · intro θ_I θ_P
    have hθI : θ_I = 1 := by simp [θ_I]
    have hθP : θ_P = 100 := by dsimp [θ_P]; rw [one_mul, Real.exp_log (by norm_num)]
    have hb : θ_P ^ (1 - (1 / 2 : ℝ)) = 10 := by
      rw [hθP, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨by rw [hθI, Real.one_rpow], ?_, by norm_num, ?_⟩
    · rw [satisfiesSysFa1_def, hθI, Real.one_rpow, Real.rpow_neg zero_le_one, Real.one_rpow,
        inv_one, hb]; norm_num
    · rw [constVec_satisfiesTransInvEq_iff (by decide) (by decide) (Real.exp_pos _)
        (Real.exp_pos _)]; norm_num
  · intro θ_I θ_P
    have hθP : θ_P = 10 := by dsimp [θ_P]; rw [one_mul, Real.exp_log (by norm_num)]
    have ha : θ_I ^ (0 : ℝ) = 1 := Real.rpow_zero θ_I
    have hna : θ_I ^ (-(0 : ℝ)) = 1 := by rw [neg_zero, Real.rpow_zero]
    have hb : θ_P ^ (1 - (0 : ℝ)) = 10 := by rw [sub_zero, Real.rpow_one, hθP]
    refine ⟨ha, ?_, by norm_num, ?_⟩
    · rw [satisfiesSysFa1_def, ha, hna, hb]; norm_num
    · rw [constVec_satisfiesTransInvEq_iff (by decide) (by decide) (Real.exp_pos _)
        (Real.exp_pos _)]; norm_num

end TransInvCompat

/-! ### Invariant set $I_1$ and Case 1 reduction -/

section InvariantI1

/-- Parametrization of $I_1$: `1` when $j = q$ (`refPotts q`) and `t` for $j \ne q$. -/
@[expose] def i1Vec {q : ℕ} [NeZero q] (t : ℝ) (p : Bool × Fin q) : ℝ :=
  if p.2 = refPotts q then 1 else t

/-- Definitional unfolding of `i1Vec`. -/
theorem i1Vec_def {q : ℕ} [NeZero q] (t : ℝ) (p : Bool × Fin q) :
    i1Vec t p = if p.2 = refPotts q then 1 else t := rfl

/-- Evaluating `i1Vec`. -/
@[simp, grind =] theorem i1Vec_apply {q : ℕ} [NeZero q] (t : ℝ) (p : Bool × Fin q) :
    i1Vec t p = if p.2 = refPotts q then 1 else t := rfl

/-- On `refSpin q`, `i1Vec t` evaluates to `1`. -/
theorem i1Vec_ref {q : ℕ} [NeZero q] (t : ℝ) : i1Vec t (refSpin q) = 1 := by
  rw [i1Vec_def, refSpin_def]; simp

/-- When $q \ge 2$, `i1Vec : ℝ → Bool × Fin q → ℝ` is injective. -/
theorem i1Vec_injective {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    Function.Injective (i1Vec (q := q)) := fun t₁ t₂ h ↦ by
  let j₀ : Fin q := ⟨0, Nat.lt_of_lt_of_le (by decide) hq⟩
  have hj₀ : j₀ ≠ refPotts q := fun heq ↦ by have : (0 : ℕ) = q - 1 := congrArg Fin.val heq; omega
  simpa [i1Vec_apply, hj₀] using congrFun h (true, j₀)

/-- Predicate asserting membership in the invariant set $I_1$. -/
@[expose] def InInvariantI1 {q : ℕ} [NeZero q] (z : Bool × Fin q → ℝ) : Prop :=
  ∃ t : ℝ, z = i1Vec t

/-- Definitional unfolding of `InInvariantI1`. -/
theorem inInvariantI1_def {q : ℕ} [NeZero q] (z : Bool × Fin q → ℝ) :
    InInvariantI1 z ↔ ∃ t : ℝ, z = i1Vec t := Iff.rfl

/-- Characterization of `InInvariantI1`. -/
theorem inInvariantI1_iff {q : ℕ} [NeZero q] (z : Bool × Fin q → ℝ) :
    InInvariantI1 z ↔ ∃ t : ℝ, z = i1Vec t := Iff.rfl

/-- Explicit $W$-invariance of $I_1$ for all $q \ge 2$, $\theta_I, \theta_P > 0$, $t > 0$. -/
theorem operatorW_i1Vec {q : ℕ} [NeZero q] (k : ℕ) (hq : 2 ≤ q) {θ_I θ_P t : ℝ}
    (hθI : 0 < θ_I) (hθP : 0 < θ_P) (ht : 0 < t) (α : ℝ) :
    operatorW k θ_I θ_P α (i1Vec (q := q) t) =
      i1Vec (((t * (θ_P ^ (1 - α) + q - 2) + 1) / (t * (q - 1) + θ_P ^ (1 - α))) ^ k) := by
  ext ⟨i, j⟩
  let b := θ_P ^ (1 - α)
  have haa : 0 < θ_I ^ α + θ_I ^ (-α) :=
    add_pos (Real.rpow_pos_of_pos hθI α) (Real.rpow_pos_of_pos hθI (-α))
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hθP (1 - α)
  have hsymm : θ_I ^ (α * isingSpin i) + θ_I ^ (-(α * isingSpin i)) = θ_I ^ α + θ_I ^ (-α) := by
    cases i <;> simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg_one, neg_neg, add_comm]
  have hcard : (Finset.univ.erase (refPotts q) : Finset (Fin q)).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have her : ∀ c₁ c₂ : ℝ, c₁ + c₂ = θ_I ^ α + θ_I ^ (-α) →
      ∑ v ∈ Finset.univ.erase (refPotts q), (c₁ * i1Vec t (true, v) + c₂ * i1Vec t (false, v)) =
        (θ_I ^ α + θ_I ^ (-α)) * t * ((q : ℝ) - 1) := fun c₁ c₂ hc ↦ by
    have ht1 : ∀ v ∈ Finset.univ.erase (refPotts q),
        c₁ * i1Vec t (true, v) + c₂ * i1Vec t (false, v) = (θ_I ^ α + θ_I ^ (-α)) * t :=
      fun v hv ↦ by
        simp only [i1Vec_apply, Finset.ne_of_mem_erase hv, ite_false]; linear_combination t * hc
    rw [Finset.sum_congr rfl ht1, Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.cast_sub (NeZero.pos q), Nat.cast_one]; ring
  have hden : ∑ v ∈ Finset.univ.erase (refPotts q),
        (θ_I ^ (-α) * i1Vec t (true, v) + θ_I ^ α * i1Vec t (false, v)) +
      b * (θ_I ^ (-α) * i1Vec t (true, refPotts q) + θ_I ^ α) =
      (θ_I ^ α + θ_I ^ (-α)) * (t * ((q : ℝ) - 1) + b) := by
    rw [her _ _ (add_comm _ _)]; simp only [i1Vec_apply, ite_true]; ring
  have hsum_v : ∑ v : Fin q, (θ_I ^ (α * isingSpin i) * i1Vec t (true, v) +
        θ_I ^ (-(α * isingSpin i)) * i1Vec t (false, v)) =
      (θ_I ^ α + θ_I ^ (-α)) * (t * ((q : ℝ) - 1) + 1) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (refPotts q)), her _ _ hsymm]
    simp only [i1Vec_apply, ite_true, mul_one]; linear_combination hsymm
  have hden_pos : 0 < t * ((q : ℝ) - 1) + b := by
    have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  rw [operatorW_def]; change (_ / _) ^ k = _; rw [hden, hsum_v]
  by_cases hj : j = refPotts q
  · subst hj; simp only [i1Vec_apply, ite_true, mul_one, hsymm]
    rw [show (θ_I ^ α + θ_I ^ (-α)) * (t * ((q : ℝ) - 1) + 1) + (b - 1) * (θ_I ^ α + θ_I ^ (-α)) =
        (θ_I ^ α + θ_I ^ (-α)) * (t * ((q : ℝ) - 1) + b) by ring,
      div_self (mul_pos haa hden_pos).ne', one_pow]
  · simp only [i1Vec_apply, hj, ite_false]
    have hnum : (θ_I ^ α + θ_I ^ (-α)) * (t * ((q : ℝ) - 1) + 1) +
        (b - 1) * (θ_I ^ (α * isingSpin i) * t + θ_I ^ (-(α * isingSpin i)) * t) =
        (θ_I ^ α + θ_I ^ (-α)) * (t * (b + q - 2) + 1) := by linear_combination (b - 1) * t * hsymm
    rw [hnum, mul_div_mul_left _ _ haa.ne']

/-- Reduction of `SatisfiesTransInvEq` on `i1Vec t` to the scalar fixed-point equation. -/
theorem satisfiesTransInvEq_i1Vec_iff {k q : ℕ} [NeZero q] (hq : 2 ≤ q) {θ_I θ_P : ℝ}
    (hθI : 0 < θ_I) (hθP : 0 < θ_P) (α t : ℝ) :
    SatisfiesTransInvEq k θ_I θ_P α (i1Vec (q := q) t) ↔
      0 < t ∧ t = ((t * (θ_P ^ (1 - α) + q - 2) + 1) / (t * (q - 1) + θ_P ^ (1 - α))) ^ k := by
  let j₀ : Fin q := ⟨0, Nat.lt_of_lt_of_le (by decide) hq⟩
  have hj₀ : j₀ ≠ refPotts q := fun heq ↦ by have : (0 : ℕ) = q - 1 := congrArg Fin.val heq; omega
  refine ⟨fun h ↦ ?_, fun ⟨ht, heq⟩ ↦ ⟨fun uv ↦ ?_, i1Vec_ref t, fun uv ↦ ?_⟩⟩
  · have ht : 0 < t := by simpa [i1Vec_apply, hj₀] using h.1 (true, j₀)
    have heq := h.2.2 (true, j₀); rw [operatorW_i1Vec k hq hθI hθP ht α] at heq
    simp only [i1Vec_apply, hj₀, ite_false] at heq; exact ⟨ht, heq⟩
  · simp only [i1Vec_apply]; split_ifs <;> [exact one_pos; exact ht]
  · rw [operatorW_i1Vec k hq hθI hθP ht α, ← heq]

end InvariantI1

/-! ### Preston's equation, Theorem 2 (`nti`), and counterexamples -/

section PrestonAndNti

/-- Critical Potts parameter $\theta_c(k, q, \alpha)$ on the invariant set $I_1$. -/
@[expose] noncomputable def thetaCrit (k q : ℕ) (α : ℝ) : ℝ :=
  ((Real.sqrt (((q : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ 2 + 4 * ((q : ℝ) - 1) * ((k : ℝ) + 1) ^ 2) -
      ((q : ℝ) - 2) * ((k : ℝ) - 1)) / (2 * ((k : ℝ) - 1))) ^ (1 / (1 - α))

/-- Definitional unfolding of `thetaCrit`. -/
theorem thetaCrit_def (k q : ℕ) (α : ℝ) :
    thetaCrit k q α =
      ((Real.sqrt (((q : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ 2 +
            4 * ((q : ℝ) - 1) * ((k : ℝ) + 1) ^ 2) -
          ((q : ℝ) - 2) * ((k : ℝ) - 1)) / (2 * ((k : ℝ) - 1))) ^ (1 / (1 - α)) := rfl

private lemma thetaCrit_base_pos {k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) :
    0 < (Real.sqrt (((q : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ 2 +
          4 * ((q : ℝ) - 1) * ((k : ℝ) + 1) ^ 2) -
        ((q : ℝ) - 2) * ((k : ℝ) - 1)) / (2 * ((k : ℝ) - 1)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hsq : (((q : ℝ) - 2) * ((k : ℝ) - 1)) ^ 2 <
      ((q : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ 2 + 4 * ((q : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 := by
    have : 0 < 4 * ((q : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 := by positivity
    linarith [show (((q : ℝ) - 2) * ((k : ℝ) - 1)) ^ 2 = ((q : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ 2
      by ring]
  have hsqrt : ((q : ℝ) - 2) * ((k : ℝ) - 1) < Real.sqrt (((q : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ 2 +
      4 * ((q : ℝ) - 1) * ((k : ℝ) + 1) ^ 2) := by
    rw [← Real.sqrt_sq (by nlinarith : 0 ≤ ((q : ℝ) - 2) * ((k : ℝ) - 1))]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  exact div_pos (sub_pos.mpr hsqrt) (by linarith)

/-- Positivity of `thetaCrit k q α` when $k \ge 2$ and $q \ge 2$. -/
theorem thetaCrit_pos {k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) (α : ℝ) : 0 < thetaCrit k q α :=
  Real.rpow_pos_of_pos (thetaCrit_base_pos hk hq) _

/-- Preston function $f(x) = \left(\frac{1+x}{B+x}\right)^k \big/ x$ on $(0, \infty)$. -/
@[expose] noncomputable def prestonCurve (B : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ((1 + x) / (B + x)) ^ k / x

/-- Definitional unfolding of `prestonCurve`. -/
theorem prestonCurve_def (B : ℝ) (k : ℕ) (x : ℝ) :
    prestonCurve B k x = ((1 + x) / (B + x)) ^ k / x := rfl

/-- Positivity of `prestonCurve` for $B > 0$ and $x > 0$. -/
theorem prestonCurve_pos {B : ℝ} (k : ℕ) (hB : 0 < B) {x : ℝ} (hx : 0 < x) :
    0 < prestonCurve B k x := div_pos (pow_pos (div_pos (by linarith) (by linarith)) k) hx

/-- Quadratic numerator $x^2 + (2 - (B - 1)(k - 1))x + B = 0$ governing critical points of
`prestonCurve B k`. -/
@[expose] def PrestonCriticalEq (B : ℝ) (k : ℕ) (x : ℝ) : Prop :=
  x ^ 2 + (2 - (B - 1) * ((k : ℝ) - 1)) * x + B = 0

/-- Definitional unfolding of `PrestonCriticalEq`. -/
theorem prestonCriticalEq_def (B : ℝ) (k : ℕ) (x : ℝ) :
    PrestonCriticalEq B k x ↔ x ^ 2 + (2 - (B - 1) * ((k : ℝ) - 1)) * x + B = 0 := Iff.rfl

/-- Exact equivalence between the scalar $I_1$ equation and Preston's equation under
$x = t(b + q - 2)$, $B = b(b + q - 2)/(q - 1)$, $A = (q - 1)^k / (b + q - 2)^{k+1}$. -/
theorem i1Eq_iff_prestonEq {k q : ℕ} (hq : 2 ≤ q) {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    t = ((t * (b + q - 2) + 1) / (t * (q - 1) + b)) ^ k ↔
      ((q : ℝ) - 1) ^ k / (b + q - 2) ^ (k + 1) * (t * (b + q - 2)) =
        ((1 + t * (b + q - 2)) / (b * (b + q - 2) / ((q : ℝ) - 1) + t * (b + q - 2))) ^ k := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : 0 < b + q - 2 := by linarith
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have hden1 : t * ((q : ℝ) - 1) + b ≠ 0 := by positivity
  have hden2 : b * (b + q - 2) / ((q : ℝ) - 1) + t * (b + q - 2) ≠ 0 := by positivity
  have hrat : (t * (b + q - 2) + 1) / (t * (q - 1) + b) = ((b + q - 2) / ((q : ℝ) - 1)) *
      ((1 + t * (b + q - 2)) / (b * (b + q - 2) / ((q : ℝ) - 1) + t * (b + q - 2))) := by
    field_simp; ring
  rw [hrat, mul_pow, div_pow]
  have hmul : 0 < ((q : ℝ) - 1) ^ k / (b + q - 2) ^ k := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ mul_left_cancel₀ hmul.ne' ?_⟩
  · have h' := congrArg (((q : ℝ) - 1) ^ k / (b + q - 2) ^ k * ·) h
    rw [← mul_assoc] at h'
    calc ((q : ℝ) - 1) ^ k / (b + q - 2) ^ (k + 1) * (t * (b + q - 2))
        = ((q : ℝ) - 1) ^ k / (b + q - 2) ^ k * t := by rw [pow_succ]; field_simp
      _ = _ := by rw [h']; field_simp
  · calc ((q : ℝ) - 1) ^ k / (b + q - 2) ^ k * t
        = ((q : ℝ) - 1) ^ k / (b + q - 2) ^ (k + 1) * (t * (b + q - 2)) := by
            rw [pow_succ]; field_simp
      _ = _ := h
      _ = _ := by field_simp

private lemma hasDerivAt_prestonCurve {B : ℝ} {k : ℕ} (hk : 1 ≤ k) (hB : 0 < B)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (prestonCurve B k)
      (-(((1 + x) / (B + x)) ^ (k - 1) / (x ^ 2 * (B + x) ^ 2)) *
        (x ^ 2 + (2 - (B - 1) * ((k : ℝ) - 1)) * x + B)) x := by
  have hd := (((hasDerivAt_id x).const_add 1 |>.div ((hasDerivAt_id x).const_add B)
    (add_pos hB hx).ne').pow k).div (hasDerivAt_id x) hx.ne'
  refine hd.congr_deriv ?_; simp only [Pi.div_def, Pi.pow_def, id_eq]
  have hk_eq : ((1 + x) / (B + x)) ^ k = ((1 + x) / (B + x)) ^ (k - 1) * ((1 + x) / (B + x)) := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
  have hBx : B + x ≠ 0 := (add_pos hB hx).ne'; rw [hk_eq]; field_simp; ring

private lemma continuousOn_prestonCurve_Ioi {B : ℝ} (k : ℕ) (hB : 0 < B) :
    ContinuousOn (prestonCurve B k) (Set.Ioi 0) := fun _ hx ↦
  (ContinuousAt.div (ContinuousAt.pow (ContinuousAt.div (continuousAt_const.add continuousAt_id)
    (continuousAt_const.add continuousAt_id) (add_pos hB hx).ne') k)
    continuousAt_id hx.ne').continuousWithinAt

private lemma exists_prestonCurve_gt {B : ℝ} (k : ℕ) (hB : 0 < B) {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ x ∈ Set.Ioo 0 c, M < prestonCurve B k x := by
  let L := (1 / (B + 1)) ^ k; let M₁ := max M 1
  have hL : 0 < L := by positivity
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let x₀ := min (c / 2) (min (1 : ℝ) (L / (2 * M₁)))
  have hx₀ : 0 < x₀ := lt_min (by linarith) (lt_min one_pos (by positivity))
  have hx₀1 : x₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hfrac : 1 / (B + 1) ≤ (1 + x₀) / (B + x₀) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hval : 2 * M₁ ≤ prestonCurve B k x₀ := by
    rw [prestonCurve_def, le_div_iff₀ hx₀]
    calc 2 * M₁ * x₀ ≤ 2 * M₁ * (L / (2 * M₁)) := by
          gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = L := by field_simp
      _ ≤ ((1 + x₀) / (B + x₀)) ^ k := pow_le_pow_left₀ (by positivity) hfrac k
  exact ⟨x₀, ⟨hx₀, (min_le_left _ _).trans_lt (by linarith)⟩, by linarith [le_max_left M 1]⟩

private lemma exists_prestonCurve_lt {B : ℝ} (k : ℕ) (hB : 0 < B) {c M : ℝ} (hM : 0 < M) :
    ∃ x ∈ Set.Ioi c, prestonCurve B k x < M := by
  let U := (max 1 (1 / B)) ^ k; have hU : 0 < U := by positivity
  let x₁ := max (c + 1) (2 * U / M)
  have hx₁ : 0 < x₁ := lt_of_lt_of_le (by positivity : 0 < 2 * U / M) (le_max_right _ _)
  have hfrac : (1 + x₁) / (B + x₁) ≤ max 1 (1 / B) := by
    rw [div_le_iff₀ (by linarith)]
    have hB1 : 1 ≤ max 1 (1 / B) * B :=
      calc (1 : ℝ) = (1 / B) * B := by field_simp
        _ ≤ max 1 (1 / B) * B := by gcongr; exact le_max_right _ _
    nlinarith [le_max_left (1 : ℝ) (1 / B)]
  have hval : prestonCurve B k x₁ ≤ M / 2 := by
    rw [prestonCurve_def, div_le_iff₀ hx₁]
    calc ((1 + x₁) / (B + x₁)) ^ k ≤ U := pow_le_pow_left₀ (by positivity) hfrac k
      _ = M / 2 * (2 * U / M) := by field_simp
      _ ≤ M / 2 * x₁ := by gcongr; exact le_max_right _ _
  exact ⟨x₁, lt_of_lt_of_le (by linarith) (le_max_left _ _), by linarith⟩

private lemma prestonCurve_strictAntiOn_of_pos {B : ℝ} {k : ℕ} (hk : 1 ≤ k) (hB : 0 < B)
    {S : Set ℝ} (hconv : Convex ℝ S) (hpos : S ⊆ Set.Ioi 0)
    (hQ : ∀ x ∈ interior S, 0 < x ^ 2 + (2 - (B - 1) * ((k : ℝ) - 1)) * x + B) :
    StrictAntiOn (prestonCurve B k) S :=
  strictAntiOn_of_hasDerivWithinAt_neg hconv ((continuousOn_prestonCurve_Ioi k hB).mono hpos)
    (fun x hx ↦ (hasDerivAt_prestonCurve hk hB (hpos (interior_subset hx))).hasDerivWithinAt)
    fun x hx ↦ by
      have hx0 : 0 < x := hpos (interior_subset hx)
      have hp : 0 < ((1 + x) / (B + x)) ^ (k - 1) / (x ^ 2 * (B + x) ^ 2) := by positivity
      nlinarith [hQ x hx]

private lemma prestonCurve_strictMonoOn_of_neg {B : ℝ} {k : ℕ} (hk : 1 ≤ k) (hB : 0 < B)
    {S : Set ℝ} (hconv : Convex ℝ S) (hpos : S ⊆ Set.Ioi 0)
    (hQ : ∀ x ∈ interior S, x ^ 2 + (2 - (B - 1) * ((k : ℝ) - 1)) * x + B < 0) :
    StrictMonoOn (prestonCurve B k) S :=
  strictMonoOn_of_hasDerivWithinAt_pos hconv ((continuousOn_prestonCurve_Ioi k hB).mono hpos)
    (fun x hx ↦ (hasDerivAt_prestonCurve hk hB (hpos (interior_subset hx))).hasDerivWithinAt)
    fun x hx ↦ by
      have hx0 : 0 < x := hpos (interior_subset hx)
      have hp : 0 < ((1 + x) / (B + x)) ^ (k - 1) / (x ^ 2 * (B + x) ^ 2) := by positivity
      nlinarith [hQ x hx]

/-- Uniqueness branch of Preston's theorem: if $k = 1$ or $(B - 1)(k - 1) \le 2 + 2\sqrt{B}$,
then `A * x = ((1 + x) / (B + x))^k` has a unique positive solution on $(0, \infty)$. -/
theorem preston_unique_of_le {k : ℕ} (hk : 1 ≤ k) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hle : k = 1 ∨ (B - 1) * ((k : ℝ) - 1) ≤ 2 + 2 * Real.sqrt B) :
    ∃! x : ℝ, 0 < x ∧ A * x = ((1 + x) / (B + x)) ^ k := by
  have hm : (B - 1) * ((k : ℝ) - 1) ≤ 2 + 2 * Real.sqrt B := by
    rcases hle with rfl | h
    · simp only [Nat.cast_one, sub_self, mul_zero]; positivity
    · exact h
  have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
  have hrt : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hanti_lo : StrictAntiOn (prestonCurve B k) (Set.Ioc 0 (Real.sqrt B)) :=
    prestonCurve_strictAntiOn_of_pos hk hB (convex_Ioc 0 _) (fun _ h ↦ h.1) fun x hx ↦ by
      rw [interior_Ioc] at hx
      have hs : 0 < (x - Real.sqrt B) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne)
      nlinarith [hx.1]
  have hanti_hi : StrictAntiOn (prestonCurve B k) (Set.Ici (Real.sqrt B)) :=
    prestonCurve_strictAntiOn_of_pos hk hB (convex_Ici _) (fun _ hx ↦ hrt.trans_le hx) fun x hx ↦ by
      rw [interior_Ici] at hx
      have hs : 0 < (x - Real.sqrt B) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne')
      nlinarith [hrt, Set.mem_Ioi.mp hx]
  have hanti : StrictAntiOn (prestonCurve B k) (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    rcases le_or_gt x (Real.sqrt B) with hxle | hxgt
    · rcases le_or_gt y (Real.sqrt B) with hyle | hygt
      · exact hanti_lo ⟨hx, hxle⟩ ⟨hy, hyle⟩ hxy
      · exact lt_of_lt_of_le (hanti_hi (le_rfl : Real.sqrt B ∈ Set.Ici _) hygt.le hygt)
          (hanti_lo.antitoneOn ⟨hx, hxle⟩ ⟨hrt, le_rfl⟩ hxle)
    · exact hanti_hi hxgt.le (hxgt.trans hxy).le hxy
  obtain ⟨x₀, hx₀, hx₀A⟩ := exists_prestonCurve_gt k hB hrt A
  obtain ⟨x₁, hx₁, hx₁A⟩ := exists_prestonCurve_lt k hB (c := Real.sqrt B) hA
  obtain ⟨r, hr, hrA⟩ := intermediate_value_Icc' (hx₀.2.trans hx₁).le
    ((continuousOn_prestonCurve_Ioi k hB).mono fun _ h ↦ hx₀.1.trans_le h.1) ⟨hx₁A.le, hx₀A.le⟩
  have hrpos : 0 < r := hx₀.1.trans_le hr.1
  refine ⟨r, ⟨hrpos, ?_⟩, fun y ⟨hy, hyA⟩ ↦ hanti.injOn hy hrpos ?_⟩
  · rw [← hrA, prestonCurve_def]; field_simp
  · rw [prestonCurve_def, ← hyA, mul_div_cancel_right₀ _ hy.ne', hrA]

/-- Trichotomy branch of Preston's theorem: when $k \ge 2$ and $(B - 1)(k - 1) > 2 + 2\sqrt{B}$,
there exist $0 < x_1 < x_2$ with $\eta_1 = f(x_1) < \eta_2 = f(x_2)$ giving exact root
counts $3$ for $A \in (\eta_1, \eta_2)$, $2$ for $A \in \{\eta_1, \eta_2\}$, and $1$ for
$A < \eta_1$ or $A > \eta_2$. -/
theorem preston_trichotomy_of_gt {k : ℕ} (hk : 2 ≤ k) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hgt : 2 + 2 * Real.sqrt B < (B - 1) * ((k : ℝ) - 1)) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      (∀ x, 0 < x → (PrestonCriticalEq B k x ↔ x = x₁ ∨ x = x₂)) ∧
      prestonCurve B k x₁ < prestonCurve B k x₂ ∧
      (A ∈ Set.Ioo (prestonCurve B k x₁) (prestonCurve B k x₂) →
        {x : ℝ | 0 < x ∧ A * x = ((1 + x) / (B + x)) ^ k}.ncard = 3) ∧
      (A = prestonCurve B k x₁ ∨ A = prestonCurve B k x₂ →
        {x : ℝ | 0 < x ∧ A * x = ((1 + x) / (B + x)) ^ k}.ncard = 2) ∧
      (A < prestonCurve B k x₁ ∨ prestonCurve B k x₂ < A →
        {x : ℝ | 0 < x ∧ A * x = ((1 + x) / (B + x)) ^ k}.ncard = 1) := by
  let m := (B - 1) * ((k : ℝ) - 1)
  have hD : 0 < (m - 2) ^ 2 - 4 * B := by
    have hsq : (2 * Real.sqrt B) ^ 2 = 4 * B := by rw [mul_pow, Real.sq_sqrt hB.le]; ring
    nlinarith [Real.sqrt_pos.mpr hB]
  let x₁ := ((m - 2) - Real.sqrt ((m - 2) ^ 2 - 4 * B)) / 2
  let x₂ := ((m - 2) + Real.sqrt ((m - 2) ^ 2 - 4 * B)) / 2
  have hsD_pos : 0 < Real.sqrt ((m - 2) ^ 2 - 4 * B) := Real.sqrt_pos.mpr hD
  have hsD_sq : Real.sqrt ((m - 2) ^ 2 - 4 * B) ^ 2 = (m - 2) ^ 2 - 4 * B := Real.sq_sqrt hD.le
  have hsD_lt : Real.sqrt ((m - 2) ^ 2 - 4 * B) < m - 2 := by
    have h2 := Real.sqrt_lt_sqrt hD.le (show (m - 2) ^ 2 - 4 * B < (m - 2) ^ 2 by linarith)
    rwa [Real.sqrt_sq (by linarith [Real.sqrt_pos.mpr hB])] at h2
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; linarith
  have hx₁₂ : x₁ < x₂ := by dsimp [x₁, x₂]; linarith
  have hx₂_pos : 0 < x₂ := hx₁_pos.trans hx₁₂
  have hQ_fac : ∀ x : ℝ, x ^ 2 + (2 - m) * x + B = (x - x₁) * (x - x₂) := fun x ↦ by
    dsimp [x₁, x₂]
    have hp : ((m - 2 - Real.sqrt ((m - 2) ^ 2 - 4 * B)) / 2) *
        ((m - 2 + Real.sqrt ((m - 2) ^ 2 - 4 * B)) / 2) = B := by linarith [hsD_sq]
    nlinarith
  have hk1 : 1 ≤ k := by omega
  have hanti1 : StrictAntiOn (prestonCurve B k) (Set.Ioc 0 x₁) :=
    prestonCurve_strictAntiOn_of_pos hk1 hB (convex_Ioc 0 x₁) (fun _ h ↦ h.1) fun x hx ↦ by
      rw [interior_Ioc] at hx; rw [show (B - 1) * ((k : ℝ) - 1) = m from rfl, hQ_fac]
      exact mul_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2, hx₁₂])
  have hmono2 : StrictMonoOn (prestonCurve B k) (Set.Icc x₁ x₂) :=
    prestonCurve_strictMonoOn_of_neg hk1 hB (convex_Icc x₁ x₂) (fun _ h ↦ hx₁_pos.trans_le h.1)
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [show (B - 1) * ((k : ℝ) - 1) = m from rfl, hQ_fac]
        exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])
  have hanti3 : StrictAntiOn (prestonCurve B k) (Set.Ici x₂) :=
    prestonCurve_strictAntiOn_of_pos hk1 hB (convex_Ici x₂) (fun _ h ↦ hx₂_pos.trans_le h)
      fun x hx ↦ by
        rw [interior_Ici] at hx; have hx2 : x₂ < x := hx
        rw [show (B - 1) * ((k : ℝ) - 1) = m from rfl, hQ_fac]
        exact mul_pos (by linarith [hx2, hx₁₂]) (by linarith [hx2])
  let η₁ := prestonCurve B k x₁; let η₂ := prestonCurve B k x₂
  have hη₁₂ : η₁ < η₂ := hmono2 ⟨le_rfl, hx₁₂.le⟩ ⟨hx₁₂.le, le_rfl⟩ hx₁₂
  let S : Set ℝ := {x : ℝ | 0 < x ∧ A * x = ((1 + x) / (B + x)) ^ k}
  have hmem : ∀ x, x ∈ S ↔ 0 < x ∧ prestonCurve B k x = A := fun x ↦
    and_congr_right fun hx ↦ by rw [prestonCurve_def, div_eq_iff hx.ne', eq_comm]
  have hex1 : η₁ < A → ∃! r, r ∈ Set.Ioo 0 x₁ ∧ prestonCurve B k r = A := fun hA1 ↦ by
    obtain ⟨x₀, hx₀, hx₀A⟩ := exists_prestonCurve_gt k hB hx₁_pos A
    obtain ⟨r, hr, hrA⟩ := intermediate_value_Icc' hx₀.2.le
      ((continuousOn_prestonCurve_Ioi k hB).mono fun _ h ↦ hx₀.1.trans_le h.1) ⟨hA1.le, hx₀A.le⟩
    have hlt : r < x₁ := lt_of_le_of_ne hr.2 fun e ↦ by rw [e] at hrA; linarith
    exact ⟨r, ⟨⟨hx₀.1.trans_le hr.1, hlt⟩, hrA⟩, fun y ⟨⟨hy0, hy1⟩, hyA⟩ ↦
      hanti1.injOn ⟨hy0, hy1.le⟩ ⟨hx₀.1.trans_le hr.1, hlt.le⟩ (hyA.trans hrA.symm)⟩
  have hex2 : η₁ < A → A < η₂ → ∃! r, r ∈ Set.Ioo x₁ x₂ ∧ prestonCurve B k r = A := fun h1 h2 ↦ by
    obtain ⟨r, hr, hrA⟩ := intermediate_value_Icc hx₁₂.le
      ((continuousOn_prestonCurve_Ioi k hB).mono fun _ h ↦ hx₁_pos.trans_le h.1) ⟨h1.le, h2.le⟩
    have hr1 : x₁ < r := lt_of_le_of_ne hr.1 fun e ↦ by rw [← e] at hrA; linarith
    have hr2 : r < x₂ := lt_of_le_of_ne hr.2 fun e ↦ by rw [e] at hrA; linarith
    exact ⟨r, ⟨⟨hr1, hr2⟩, hrA⟩, fun y ⟨hy, hyA⟩ ↦
      hmono2.injOn ⟨hy.1.le, hy.2.le⟩ ⟨hr1.le, hr2.le⟩ (hyA.trans hrA.symm)⟩
  have hex3 : A < η₂ → ∃! r, r ∈ Set.Ioi x₂ ∧ prestonCurve B k r = A := fun h2 ↦ by
    obtain ⟨x₃, hx₃, hx₃A⟩ := exists_prestonCurve_lt k hB (c := x₂) hA
    obtain ⟨r, hr, hrA⟩ := intermediate_value_Icc' hx₃.le
      ((continuousOn_prestonCurve_Ioi k hB).mono fun _ h ↦ hx₂_pos.trans_le h.1) ⟨hx₃A.le, h2.le⟩
    have hr2 : x₂ < r := lt_of_le_of_ne hr.1 fun e ↦ by rw [← e] at hrA; linarith
    exact ⟨r, ⟨hr2, hrA⟩, fun y ⟨hy, hyA⟩ ↦ hanti3.injOn hy.le hr2.le (hyA.trans hrA.symm)⟩
  refine ⟨x₁, x₂, hx₁_pos, hx₁₂, fun x _ ↦ ?_, hη₁₂, ?_, ?_, ?_⟩
  · rw [prestonCriticalEq_def, show (B - 1) * ((k : ℝ) - 1) = m from rfl, hQ_fac, mul_eq_zero,
      sub_eq_zero, sub_eq_zero]
  · rintro ⟨h1, h2⟩
    obtain ⟨r₁, ⟨⟨hr₁0, hr₁1⟩, hr₁A⟩, hr₁u⟩ := hex1 h1
    obtain ⟨r₂, ⟨⟨hr₂1, hr₂2⟩, hr₂A⟩, hr₂u⟩ := hex2 h1 h2
    obtain ⟨r₃, ⟨hr₃2, hr₃A⟩, hr₃u⟩ := hex3 h2
    have h3 : x₂ < r₃ := Set.mem_Ioi.mp hr₃2
    have hS : S = {r₁, r₂, r₃} := Set.ext fun y ↦ by
      rw [hmem]; refine ⟨fun ⟨hy0, hyA⟩ ↦ ?_, fun h ↦ by
        rcases h with rfl | rfl | rfl <;>
          [exact ⟨hr₁0, hr₁A⟩; exact ⟨hx₁_pos.trans hr₂1, hr₂A⟩;
            exact ⟨hx₂_pos.trans hr₃2, hr₃A⟩]⟩
      rcases lt_trichotomy y x₁ with hy1 | rfl | hy1
      · exact Or.inl (hr₁u y ⟨⟨hy0, hy1⟩, hyA⟩)
      · exact absurd hyA h1.ne
      · rcases lt_trichotomy y x₂ with hy2 | rfl | hy2
        · exact Or.inr (Or.inl (hr₂u y ⟨⟨hy1, hy2⟩, hyA⟩))
        · exact absurd hyA h2.ne'
        · exact Or.inr (Or.inr (hr₃u y ⟨hy2, hyA⟩))
    change S.ncard = 3; rw [hS, Set.ncard_insert_of_notMem, Set.ncard_pair (by linarith)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    push Not; exact ⟨by linarith, by linarith⟩
  · rintro (rfl | rfl)
    · obtain ⟨r₃, ⟨hr₃2, hr₃A⟩, hr₃u⟩ := hex3 hη₁₂; have h3 : x₂ < r₃ := Set.mem_Ioi.mp hr₃2
      have hS : S = {x₁, r₃} := Set.ext fun y ↦ by
        rw [hmem]; refine ⟨fun ⟨hy0, hyA⟩ ↦ ?_, fun h ↦ by
          rcases h with rfl | rfl <;> [exact ⟨hx₁_pos, rfl⟩; exact ⟨hx₂_pos.trans hr₃2, hr₃A⟩]⟩
        rcases lt_trichotomy y x₁ with hy1 | rfl | hy1
        · exact absurd hyA (hanti1 ⟨hy0, hy1.le⟩ ⟨hx₁_pos, le_rfl⟩ hy1).ne'
        · exact Or.inl rfl
        · rcases le_or_gt y x₂ with hy2 | hy2
          · exact absurd hyA (hmono2 ⟨le_rfl, hx₁₂.le⟩ ⟨hy1.le, hy2⟩ hy1).ne'
          · exact Or.inr (hr₃u y ⟨hy2, hyA⟩)
      change S.ncard = 2; rw [hS, Set.ncard_pair (by linarith)]
    · obtain ⟨r₁, ⟨⟨hr₁0, hr₁1⟩, hr₁A⟩, hr₁u⟩ := hex1 hη₁₂
      have hS : S = {r₁, x₂} := Set.ext fun y ↦ by
        rw [hmem]; refine ⟨fun ⟨hy0, hyA⟩ ↦ ?_, fun h ↦ by
          rcases h with rfl | rfl <;> [exact ⟨hr₁0, hr₁A⟩; exact ⟨hx₂_pos, rfl⟩]⟩
        rcases lt_trichotomy y x₂ with hy2 | rfl | hy2
        · rcases lt_or_ge y x₁ with hy1 | hy1
          · exact Or.inl (hr₁u y ⟨⟨hy0, hy1⟩, hyA⟩)
          · exact absurd hyA (hmono2 ⟨hy1, hy2.le⟩ ⟨hx₁₂.le, le_rfl⟩ hy2).ne
        · exact Or.inr rfl
        · exact absurd hyA (hanti3 le_rfl hy2.le hy2).ne
      change S.ncard = 2; rw [hS, Set.ncard_pair (by linarith)]
  · rintro (hA1 | hA2)
    · obtain ⟨r₃, ⟨hr₃2, hr₃A⟩, hr₃u⟩ := hex3 (hA1.trans hη₁₂)
      have hS : S = {r₃} := Set.ext fun y ↦ by
        rw [hmem]; refine ⟨fun ⟨hy0, hyA⟩ ↦ ?_, fun h ↦ h ▸ ⟨hx₂_pos.trans hr₃2, hr₃A⟩⟩
        rcases le_or_gt y x₂ with hy2 | hy2
        · rcases le_or_gt y x₁ with hy1 | hy1
          · linarith [hanti1.antitoneOn ⟨hy0, hy1⟩ ⟨hx₁_pos, le_rfl⟩ hy1]
          · linarith [hmono2.monotoneOn ⟨le_rfl, hx₁₂.le⟩ ⟨hy1.le, hy2⟩ hy1.le]
        · exact hr₃u y ⟨hy2, hyA⟩
      change S.ncard = 1; rw [hS, Set.ncard_singleton]
    · obtain ⟨r₁, ⟨⟨hr₁0, hr₁1⟩, hr₁A⟩, hr₁u⟩ := hex1 (hη₁₂.trans hA2)
      have hS : S = {r₁} := Set.ext fun y ↦ by
        rw [hmem]; refine ⟨fun ⟨hy0, hyA⟩ ↦ ?_, fun h ↦ h ▸ ⟨hr₁0, hr₁A⟩⟩
        rcases lt_or_ge y x₁ with hy1 | hy1
        · exact hr₁u y ⟨⟨hy0, hy1⟩, hyA⟩
        · rcases le_or_gt y x₂ with hy2 | hy2
          · linarith [hmono2.monotoneOn ⟨hy1, hy2⟩ ⟨hx₁₂.le, le_rfl⟩ hy2]
          · linarith [hanti3.antitoneOn (le_rfl : x₂ ∈ Set.Ici _) hy2.le hy2.le]
      change S.ncard = 1; rw [hS, Set.ncard_singleton]

/-- Equivalence between $\theta_P > \theta_c(k, q, \alpha)$ and the Preston bifurcation condition
$(B - 1)(k - 1) > 2 + 2\sqrt{B}$. -/
theorem thetaCrit_lt_iff_critB {k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) {α θ_P : ℝ}
    (hα : α < 1) (hθP : 0 < θ_P) :
    thetaCrit k q α < θ_P ↔
      2 + 2 * Real.sqrt (θ_P ^ (1 - α) * (θ_P ^ (1 - α) + q - 2) / ((q : ℝ) - 1)) <
        (θ_P ^ (1 - α) * (θ_P ^ (1 - α) + q - 2) / ((q : ℝ) - 1) - 1) * ((k : ℝ) - 1) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  let b := θ_P ^ (1 - α); have hb : 0 < b := Real.rpow_pos_of_pos hθP (1 - α)
  let bc := (Real.sqrt (((q : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ 2 +
      4 * ((q : ℝ) - 1) * ((k : ℝ) + 1) ^ 2) - ((q : ℝ) - 2) * ((k : ℝ) - 1)) /
    (2 * ((k : ℝ) - 1))
  have hbc : 0 < bc := thetaCrit_base_pos hk hq
  have hpow : thetaCrit k q α < θ_P ↔ bc < b := by
    rw [thetaCrit_def]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := Real.rpow_lt_rpow (Real.rpow_nonneg hbc.le _) h h1α
      rwa [← Real.rpow_mul hbc.le, one_div_mul_cancel h1α.ne', Real.rpow_one] at h'
    · have h' := Real.rpow_lt_rpow hbc.le h (one_div_pos.mpr h1α)
      rwa [← Real.rpow_mul hθP.le, mul_one_div_cancel h1α.ne', Real.rpow_one] at h'
  have hbc_sq : ((k : ℝ) - 1) ^ 2 * bc ^ 2 + ((q : ℝ) - 2) * ((k : ℝ) - 1) ^ 2 * bc =
      ((q : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 := by
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hs := Real.sq_sqrt (by positivity :
      0 ≤ ((q : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ 2 + 4 * ((q : ℝ) - 1) * ((k : ℝ) + 1) ^ 2)
    have heq : 2 * ((k : ℝ) - 1) * bc + ((q : ℝ) - 2) * ((k : ℝ) - 1) =
        Real.sqrt (((q : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ 2 +
          4 * ((q : ℝ) - 1) * ((k : ℝ) + 1) ^ 2) := by
      dsimp [bc]; rw [mul_div_cancel₀ _ (by linarith : 2 * ((k : ℝ) - 1) ≠ 0)]; ring
    linarith [congrArg (· ^ 2) heq, hs]
  let B := b * (b + q - 2) / ((q : ℝ) - 1)
  have hB : 0 < B := by
    have hbq : 0 < b + (q : ℝ) - 2 := by linarith
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    positivity
  have hB_iff : bc < b ↔ ((k : ℝ) + 1) ^ 2 / ((k : ℝ) - 1) ^ 2 < B := by
    have hdiff : ((k : ℝ) - 1) ^ 2 * (b * (b + q - 2)) - ((q : ℝ) - 1) * ((k : ℝ) + 1) ^ 2 =
        (b - bc) * (((k : ℝ) - 1) ^ 2 * (b + bc + (q - 2))) := by linear_combination hbc_sq
    have hpf : 0 < ((k : ℝ) - 1) ^ 2 * (b + bc + (q - 2)) :=
      mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
    rw [← sub_pos, ← mul_pos_iff_of_pos_right hpf, ← hdiff, sub_pos]
    dsimp [B]; rw [div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]; ring_nf
  rw [hpow, hB_iff]
  have hu : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have husq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
  calc ((k : ℝ) + 1) ^ 2 / ((k : ℝ) - 1) ^ 2 < B
      ↔ (((k : ℝ) + 1) / ((k : ℝ) - 1)) ^ 2 < Real.sqrt B ^ 2 := by rw [div_pow, husq]
    _ ↔ ((k : ℝ) + 1) / ((k : ℝ) - 1) < Real.sqrt B :=
          sq_lt_sq₀ (div_nonneg (by linarith) (by linarith)) hu.le
    _ ↔ 2 < (Real.sqrt B - 1) * ((k : ℝ) - 1) := by
          rw [div_lt_iff₀ (by linarith)]; constructor <;> intro h <;> linarith
    _ ↔ 2 + 2 * Real.sqrt B < (B - 1) * ((k : ℝ) - 1) := by
          have h1 : 0 < Real.sqrt B + 1 := by linarith
          constructor <;> intro h <;> nlinarith [husq]

/-- Set of solutions to `SatisfiesTransInvEq` lying in $I_1$. -/
@[expose] def transInvI1Solutions (k q : ℕ) [NeZero q] (θ_I θ_P α : ℝ) :
    Set (Bool × Fin q → ℝ) := {z | InInvariantI1 z ∧ SatisfiesTransInvEq k θ_I θ_P α z}

/-- Set of TIGMs on `RegularTreeVertex (k + 1)` arising from $I_1$-solutions. -/
@[expose] noncomputable def transInvI1Measures (k q : ℕ) [NeZero q] (J_I₀ J_P₀ α β : ℝ) :
    Set (Measure (RegularTreeVertex (k + 1) → Bool × Fin q)) :=
  {μ | ∃ (z : Bool × Fin q → ℝ)
    (hz : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z),
    InInvariantI1 z ∧ μ = transInvMeasure J_I₀ J_P₀ α β hz}

private lemma ncard_transInvI1Measures_eq {k q : ℕ} [NeZero q] (J_I₀ J_P₀ α β : ℝ) :
    (transInvI1Measures k q J_I₀ J_P₀ α β).ncard =
      (transInvI1Solutions k q (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α).ncard :=
  (Set.ncard_congr
    (s := transInvI1Solutions k q (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α)
    (t := transInvI1Measures k q J_I₀ J_P₀ α β)
    (fun _ hz ↦ transInvMeasure J_I₀ J_P₀ α β hz.2)
    (fun _ hz ↦ ⟨_, hz.2, hz.1, rfl⟩)
    (fun _ _ h₁ h₂ heq ↦ (transInvMeasure_eq_iff J_I₀ J_P₀ α β h₁.2 h₂.2).mp heq)
    (fun _ ⟨_, hz, hi, hμ⟩ ↦ ⟨_, ⟨hi, hz⟩, hμ.symm⟩)).symm

private lemma ncard_i1Solutions_eq_preston {k q : ℕ} [NeZero q] (hq : 2 ≤ q) {θ_I θ_P : ℝ}
    (hθI : 0 < θ_I) (hθP : 0 < θ_P) (α : ℝ) :
    (transInvI1Solutions k q θ_I θ_P α).ncard =
      {x : ℝ | 0 < x ∧
        ((q : ℝ) - 1) ^ k / (θ_P ^ (1 - α) + q - 2) ^ (k + 1) * x =
          ((1 + x) / (θ_P ^ (1 - α) * (θ_P ^ (1 - α) + q - 2) / ((q : ℝ) - 1) + x)) ^ k}.ncard := by
  let b := θ_P ^ (1 - α); have hb : 0 < b := Real.rpow_pos_of_pos hθP _
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : 0 < b + q - 2 := by linarith
  refine Set.ncard_congr (fun z hz ↦ (Classical.choose hz.1) * (b + q - 2))
    (fun _ hz ↦ ?_) (fun z₁ z₂ h₁ h₂ heq ↦ ?_) (fun x hx ↦ ?_)
  · have hst :=
      (satisfiesTransInvEq_i1Vec_iff hq hθI hθP α _).mp (Classical.choose_spec hz.1 ▸ hz.2)
    exact ⟨mul_pos hst.1 hs, (i1Eq_iff_prestonEq hq hb hst.1).mp hst.2⟩
  · rw [Classical.choose_spec h₁.1, Classical.choose_spec h₂.1, mul_right_cancel₀ hs.ne' heq]
  · refine ⟨i1Vec (x / (b + q - 2)), ⟨⟨_, rfl⟩,
      (satisfiesTransInvEq_i1Vec_iff hq hθI hθP α _).mpr ⟨div_pos hx.1 hs, ?_⟩⟩, ?_⟩
    · rw [i1Eq_iff_prestonEq hq hb (div_pos hx.1 hs), div_mul_cancel₀ _ hs.ne']; exact hx.2
    · rw [← i1Vec_injective hq (Classical.choose_spec
        (⟨x / (b + q - 2), rfl⟩ : InInvariantI1 (i1Vec (q := q) _))), div_mul_cancel₀ _ hs.ne']

/-- Theorem 2 (`\label{nti}`), faithful $I_1$ characterization: exact positive-solution and
distinct-TIGM counts on $I_1$ in terms of $\theta_c(k, q, \alpha)$ and Preston's thresholds
$\eta_i = \mathrm{prestonCurve}\,B\,k\,x_i$ ($i = 1, 2$) at the roots $x_1 < x_2$ of
`PrestonCriticalEq B k`. -/
theorem theorem_nti_i1 {k q : ℕ} [NeZero q] (hk : 1 ≤ k) (hq : 2 ≤ q) (J_I₀ J_P₀ α β : ℝ)
    (hα : α < 1) :
    (k = 1 ∨ Real.exp (β * J_P₀) ≤ thetaCrit k q α →
        (transInvI1Solutions k q (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α).ncard = 1 ∧
        (transInvI1Measures k q J_I₀ J_P₀ α β).ncard = 1) ∧
    (2 ≤ k → thetaCrit k q α < Real.exp (β * J_P₀) →
        let b := Real.exp (β * J_P₀) ^ (1 - α)
        let A := ((q : ℝ) - 1) ^ k / (b + q - 2) ^ (k + 1)
        let B := b * (b + q - 2) / ((q : ℝ) - 1)
        ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
          (∀ x, 0 < x → (PrestonCriticalEq B k x ↔ x = x₁ ∨ x = x₂)) ∧
          let η₁ := prestonCurve B k x₁
          let η₂ := prestonCurve B k x₂
          0 < η₁ ∧ η₁ < η₂ ∧
            (A ∈ Set.Ioo η₁ η₂ →
              (transInvI1Solutions k q (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α).ncard = 3 ∧
              (transInvI1Measures k q J_I₀ J_P₀ α β).ncard = 3) ∧
            (A = η₁ ∨ A = η₂ →
              (transInvI1Solutions k q (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α).ncard = 2 ∧
              (transInvI1Measures k q J_I₀ J_P₀ α β).ncard = 2) ∧
            (A < η₁ ∨ η₂ < A →
              (transInvI1Solutions k q (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α).ncard = 1 ∧
              (transInvI1Measures k q J_I₀ J_P₀ α β).ncard = 1)) := by
  let θI := Real.exp (β * J_I₀); let θP := Real.exp (β * J_P₀)
  have hθI : 0 < θI := Real.exp_pos _; have hθP : 0 < θP := Real.exp_pos _
  let b := θP ^ (1 - α); have hb : 0 < b := Real.rpow_pos_of_pos hθP _
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : 0 < b + q - 2 := by linarith
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let A := ((q : ℝ) - 1) ^ k / (b + q - 2) ^ (k + 1); let B := b * (b + q - 2) / ((q : ℝ) - 1)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hnc := ncard_i1Solutions_eq_preston (k := k) hq hθI hθP α
  have hm := ncard_transInvI1Measures_eq (k := k) (q := q) J_I₀ J_P₀ α β
  constructor
  · intro hcond
    have hle : k = 1 ∨ (B - 1) * ((k : ℝ) - 1) ≤ 2 + 2 * Real.sqrt B := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · exact Or.inl rfl
      · right; rcases hcond with rfl | hle'
        · exact absurd hk2 (by omega)
        · exact not_lt.mp fun hgt ↦ hle'.not_gt ((thetaCrit_lt_iff_critB hk2 hq hα hθP).mpr hgt)
    obtain ⟨r, hr, hru⟩ := preston_unique_of_le hk hA hB hle
    rw [hm, hnc, show {x : ℝ | 0 < x ∧ A * x = ((1 + x) / (B + x)) ^ k} = {r} from
      Set.ext fun y ↦ ⟨fun hy ↦ hru y hy, fun hy ↦ hy ▸ hr⟩, Set.ncard_singleton]; exact ⟨rfl, rfl⟩
  · intro hk2 hgt
    obtain ⟨x₁, x₂, hx₁, hx₁₂, hcrit, hη, h3, h2, h1⟩ :=
      preston_trichotomy_of_gt hk2 hA hB ((thetaCrit_lt_iff_critB hk2 hq hα hθP).mp hgt)
    refine ⟨x₁, x₂, hx₁, hx₁₂, hcrit, prestonCurve_pos k hB hx₁, hη, ?_, ?_, ?_⟩ <;>
      intro h <;> [rw [hm, hnc, h3 h]; rw [hm, hnc, h2 h]; rw [hm, hnc, h1 h]] <;> exact ⟨rfl, rfl⟩

/-- Pure-Ising directional vector `t` for `i = true` and `1` for `i = false`. -/
@[expose] def pureIsingVec {q : ℕ} (t : ℝ) (uv : Bool × Fin q) : ℝ := if uv.1 then t else 1

/-- Definitional unfolding of `pureIsingVec`. -/
theorem pureIsingVec_def {q : ℕ} (t : ℝ) (uv : Bool × Fin q) :
    pureIsingVec t uv = if uv.1 then t else 1 := rfl

/-- Evaluating `pureIsingVec`. -/
@[simp, grind =] theorem pureIsingVec_apply {q : ℕ} (t : ℝ) (uv : Bool × Fin q) :
    pureIsingVec t uv = if uv.1 then t else 1 := rfl

/-- When $\theta_P^{1-\alpha} = 1$, `pureIsingVec` is $W$-invariant and reduces to the pure
Ising recursion. -/
theorem operatorW_pureIsingVec_of_rpow_eq_one {q : ℕ} [NeZero q] (k : ℕ) {θ_I θ_P α t : ℝ}
    (hθI : 0 < θ_I) (ht : 0 < t) (hb : θ_P ^ (1 - α) = 1) :
    operatorW k θ_I θ_P α (pureIsingVec (q := q) t) =
      pureIsingVec (((θ_I ^ α * t + θ_I ^ (-α)) / (θ_I ^ (-α) * t + θ_I ^ α)) ^ k) := by
  ext ⟨i, j⟩
  have hden_pos : 0 < θ_I ^ (-α) * t + θ_I ^ α :=
    add_pos (mul_pos (Real.rpow_pos_of_pos hθI _) ht) (Real.rpow_pos_of_pos hθI _)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have ht_er : ∀ v ∈ Finset.univ.erase (refPotts q),
      θ_I ^ (-α) * pureIsingVec (q := q) t (true, v) +
        θ_I ^ α * pureIsingVec (q := q) t (false, v) = θ_I ^ (-α) * t + θ_I ^ α :=
    fun v _ ↦ by simp [pureIsingVec_apply]
  have hden : ∑ v ∈ Finset.univ.erase (refPotts q),
        (θ_I ^ (-α) * pureIsingVec (q := q) t (true, v) +
          θ_I ^ α * pureIsingVec (q := q) t (false, v)) +
      θ_P ^ (1 - α) * (θ_I ^ (-α) * pureIsingVec (q := q) t (true, refPotts q) + θ_I ^ α) =
      (q : ℝ) * (θ_I ^ (-α) * t + θ_I ^ α) := by
    rw [Finset.sum_congr rfl ht_er, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos q), Nat.cast_one]
    simp only [pureIsingVec_apply, ite_true, hb, one_mul]; ring
  have hnum : ∀ b : Bool, ∑ v : Fin q,
      (θ_I ^ (α * isingSpin b) * pureIsingVec (q := q) t (true, v) +
        θ_I ^ (-(α * isingSpin b)) * pureIsingVec (q := q) t (false, v)) =
      (q : ℝ) * (θ_I ^ (α * isingSpin b) * t + θ_I ^ (-(α * isingSpin b))) := fun b ↦ by
    have ht_all : ∀ v : Fin q,
        θ_I ^ (α * isingSpin b) * pureIsingVec (q := q) t (true, v) +
          θ_I ^ (-(α * isingSpin b)) * pureIsingVec (q := q) t (false, v) =
          θ_I ^ (α * isingSpin b) * t + θ_I ^ (-(α * isingSpin b)) :=
      fun v ↦ by simp [pureIsingVec_apply]
    rw [Finset.sum_congr rfl fun v _ ↦ ht_all v, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [operatorW_def]; change (_ / _) ^ k = _; rw [hden, hb, sub_self, zero_mul, add_zero, hnum]
  cases i
  · simp only [isingSpin_false, mul_neg_one, neg_neg, pureIsingVec_apply, Bool.false_eq_true,
      ite_false]
    rw [div_self (mul_pos hq_pos hden_pos).ne', one_pow]
  · simp only [isingSpin_true, mul_one, pureIsingVec_apply, ite_true,
      mul_div_mul_left _ _ hq_pos.ne']

/-- Reduction of `SatisfiesTransInvEq` on `pureIsingVec t` when $\theta_P^{1-\alpha} = 1$. -/
theorem satisfiesTransInvEq_pureIsingVec_iff {q : ℕ} [NeZero q] (k : ℕ) {θ_I θ_P α t : ℝ}
    (hθI : 0 < θ_I) (hb : θ_P ^ (1 - α) = 1) :
    SatisfiesTransInvEq k θ_I θ_P α (pureIsingVec (q := q) t) ↔
      0 < t ∧ t = ((θ_I ^ α * t + θ_I ^ (-α)) / (θ_I ^ (-α) * t + θ_I ^ α)) ^ k := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, heq⟩ ↦ ⟨fun uv ↦ ?_, rfl, fun uv ↦ ?_⟩⟩
  · have ht : 0 < t := by simpa [pureIsingVec_apply] using h.1 (true, refPotts q)
    have heq := h.2.2 (true, refPotts q)
    rw [operatorW_pureIsingVec_of_rpow_eq_one k hθI ht hb] at heq
    simpa [pureIsingVec_apply] using ⟨ht, heq⟩
  · simp only [pureIsingVec_apply]; split_ifs <;> [exact ht; exact one_pos]
  · rw [operatorW_pureIsingVec_of_rpow_eq_one k hθI ht hb, ← heq]

/-- **Counterexample to Theorem 2 (`\label{nti}`) below $\theta_c$**: for $k = 2, q = 3,
\alpha = 1/2, \beta = 1, J_I = \log 16, J_P = 0$, we have $\theta_P = 1 \le \theta_c(2, 3, 1/2)$,
yet the model admits $3$ pairwise distinct TIGMs along `pureIsingVec`. -/
theorem counterexample_nti_phase_transition_below_thetaCrit :
    let k := 2; let q := 3; let α : ℝ := 1 / 2; let β : ℝ := 1
    let J_I₀ : ℝ := Real.log 16; let J_P₀ : ℝ := 0
    Real.exp (β * J_P₀) ≤ thetaCrit k q α ∧
      ∃ (z₁ z₂ z₃ : Bool × Fin q → ℝ)
        (hz₁ : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₁)
        (hz₂ : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₂)
        (hz₃ : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z₃),
        transInvMeasure J_I₀ J_P₀ α β hz₁ ≠ transInvMeasure J_I₀ J_P₀ α β hz₂ ∧
        transInvMeasure J_I₀ J_P₀ α β hz₁ ≠ transInvMeasure J_I₀ J_P₀ α β hz₃ ∧
        transInvMeasure J_I₀ J_P₀ α β hz₂ ≠ transInvMeasure J_I₀ J_P₀ α β hz₃ := by
  intro k q α β J_I₀ J_P₀
  have hθP : Real.exp (β * J_P₀) = 1 := by simp [β, J_P₀]
  have hθI : Real.exp (β * J_I₀) = 16 := by
    dsimp [β, J_I₀]; rw [one_mul, Real.exp_log (by norm_num)]
  have hcrit : 1 ≤ thetaCrit k q α := by
    rw [thetaCrit_def]
    have h73 : (3 : ℝ) < Real.sqrt 73 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact Real.one_le_rpow (by norm_num [k, q]; linarith) (by norm_num [α])
  have ha : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hna : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), ha]; norm_num
  have hb : (1 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 1 := Real.one_rpow _
  have h221 : Real.sqrt 221 ^ 2 = 221 := Real.sq_sqrt (by norm_num)
  let u₁ := (15 - Real.sqrt 221) / 2; let u₂ := (15 + Real.sqrt 221) / 2
  have hu₁_pos : 0 < u₁ := by
    have : Real.sqrt 221 < 15 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 15)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [u₁]; linarith
  have hu₁_lt : u₁ < 1 := by
    have : (13 : ℝ) < Real.sqrt 221 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [u₁]; linarith
  have hu₂_gt : 1 < u₂ := by
    have : 0 < Real.sqrt 221 := Real.sqrt_pos.mpr (by norm_num); dsimp [u₂]; linarith
  have hroot : ∀ u : ℝ, u ^ 2 - 15 * u + 1 = 0 →
      u ^ 2 = ((16 ^ (1 / 2 : ℝ) * u ^ 2 + 16 ^ (-(1 / 2 : ℝ))) /
        (16 ^ (-(1 / 2 : ℝ)) * u ^ 2 + 16 ^ (1 / 2 : ℝ))) ^ 2 := fun u hq0 ↦ by
    rw [ha, hna, show (4 * u ^ 2 + 1 / 4) / ((1 / 4 : ℝ) * u ^ 2 + 4) = u from
      (div_eq_iff (by positivity : (1 / 4 : ℝ) * u ^ 2 + 4 ≠ 0)).mpr (by nlinarith)]
  have hz1 : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α
      (pureIsingVec (q := q) (u₁ ^ 2)) := by
    rw [hθI, hθP]; exact (satisfiesTransInvEq_pureIsingVec_iff k (by norm_num) hb).mpr
      ⟨sq_pos_of_pos hu₁_pos, hroot u₁ (by dsimp [u₁]; nlinarith [h221])⟩
  have hz2 : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α
      (fun _ : Bool × Fin q ↦ 1) :=
    satisfiesTransInvEq_const_one k (Real.exp_pos _) (Real.exp_pos _) α
  have hz3 : SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α
      (pureIsingVec (q := q) (u₂ ^ 2)) := by
    rw [hθI, hθP]; exact (satisfiesTransInvEq_pureIsingVec_iff k (by norm_num) hb).mpr
      ⟨sq_pos_of_pos (zero_lt_one.trans hu₂_gt), hroot u₂ (by dsimp [u₂]; nlinarith [h221])⟩
  refine ⟨hθP.symm ▸ hcrit, pureIsingVec (q := q) (u₁ ^ 2), fun _ ↦ 1,
    pureIsingVec (q := q) (u₂ ^ 2), hz1, hz2, hz3, ?_, ?_, ?_⟩ <;>
    exact transInvMeasure_ne_of_ne _ _ _ _ _ _ fun h ↦ by
      have := congrFun h (true, 0); simp only [pureIsingVec_apply, ite_true] at this; nlinarith

private lemma above_thetaCrit_u_aux {u₀ u₁ : ℝ}
    (h0 : u₀ * (u₀ ^ 2 + u₁ ^ 2 + 19 / 5) = 19 / 5 * u₀ ^ 2 + u₁ ^ 2 + 1)
    (h1 : u₁ * (u₀ ^ 2 + u₁ ^ 2 + 19 / 5) = u₀ ^ 2 + 19 / 5 * u₁ ^ 2 + 1) :
    u₀ = 1 ∧ u₁ = 1 := by
  by_cases h01 : u₀ = u₁
  · have hq : (u₀ - 1) * (10 * u₀ ^ 2 - 14 * u₀ + 5) = 0 := by rw [← h01] at h0; linarith
    have he : u₀ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_right
      (by nlinarith [sq_nonneg (10 * u₀ - 7)]))
    exact ⟨he, h01 ▸ he⟩
  · have hsum : u₀ ^ 2 + u₁ ^ 2 + 19 / 5 = 14 / 5 * (u₀ + u₁) := sub_eq_zero.mp
      ((mul_eq_zero.mp (show (u₀ - u₁) * (u₀ ^ 2 + u₁ ^ 2 + 19 / 5 - 14 / 5 * (u₀ + u₁)) = 0
        by linarith)).resolve_left (sub_ne_zero.mpr h01))
    rcases mul_eq_zero.mp (show 5 * (u₀ - 1) * (u₁ - 1) = 0 by nlinarith) with h5u | hu1
    · have hu0 : u₀ = 1 := by linarith [(mul_eq_zero.mp h5u).resolve_left (by norm_num)]
      exfalso; nlinarith [sq_nonneg (5 * u₁ - 7)]
    · have hu1' : u₁ = 1 := sub_eq_zero.mp hu1
      exfalso; nlinarith [sq_nonneg (5 * u₀ - 7)]

/-- **Counterexample to Theorem 2 (`\label{nti}`) above $\theta_c$**: for $k = 2, q = 3,
\alpha = 1/2, \beta = 1, J_I = 0, J_P = \log(361/25)$, we have $\theta_c(2, 3, 1/2) < \theta_P$,
yet every solution of `SatisfiesTransInvEq` equals `fun _ ↦ 1`. -/
theorem counterexample_nti_no_phase_transition_above_thetaCrit :
    let k := 2; let q := 3; let α : ℝ := 1 / 2; let β : ℝ := 1
    let J_I₀ : ℝ := 0; let J_P₀ : ℝ := Real.log (361 / 25)
    thetaCrit k q α < Real.exp (β * J_P₀) ∧
      ∀ z : Bool × Fin q → ℝ,
        SatisfiesTransInvEq k (Real.exp (β * J_I₀)) (Real.exp (β * J_P₀)) α z →
          z = fun _ ↦ 1 := by
  intro k q α β J_I₀ J_P₀
  have hθI : Real.exp (β * J_I₀) = 1 := by simp [β, J_I₀]
  have hθP : Real.exp (β * J_P₀) = 361 / 25 := by
    dsimp [β, J_P₀]; rw [one_mul, Real.exp_log (by norm_num)]
  have hcrit : thetaCrit k q α < 361 / 25 := by
    rw [thetaCrit_def]
    have h73 : Real.sqrt 73 < 43 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 43 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hbase : (Real.sqrt (((q : ℝ) - 2) ^ 2 * ((k : ℝ) - 1) ^ 2 +
        4 * ((q : ℝ) - 1) * ((k : ℝ) + 1) ^ 2) - ((q : ℝ) - 2) * ((k : ℝ) - 1)) /
        (2 * ((k : ℝ) - 1)) < 19 / 5 := by norm_num [k, q]; linarith
    calc _ < (19 / 5 : ℝ) ^ (1 / (1 - α)) :=
          Real.rpow_lt_rpow (thetaCrit_base_pos (by decide) (by decide)).le hbase (by norm_num [α])
      _ = 361 / 25 := by norm_num [α]
  refine ⟨hθP.symm ▸ hcrit, fun z hz ↦ ?_⟩
  rw [hθI, hθP] at hz
  have hb : (361 / 25 : ℝ) ^ (1 - α) = 19 / 5 := by
    rw [show (1 - α) = 1 / 2 by norm_num [α], ← Real.sqrt_eq_rpow,
      show (361 / 25 : ℝ) = (19 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hW_indep : ∀ i j, operatorW k 1 (361 / 25) α z (i, j) =
      ((∑ v : Fin 3, (z (true, v) + z (false, v)) +
        (19 / 5 - 1) * (z (true, j) + z (false, j))) /
      (∑ v ∈ Finset.univ.erase (refPotts 3), (z (true, v) + z (false, v)) +
        19 / 5 * (z (true, refPotts 3) + 1))) ^ 2 := fun i j ↦ by
    rw [operatorW_def]; simp only [Real.one_rpow, one_mul, hb]; rfl
  have hsymm : ∀ j : Fin 3, z (true, j) = z (false, j) := fun j ↦ by
    rw [hz.2.2 (true, j), hz.2.2 (false, j), hW_indep, hW_indep]
  have href2 : (refPotts 3) = (2 : Fin 3) := rfl
  have h2f : z (false, 2) = 1 := href2 ▸ hz.2.1; have h2t : z (true, 2) = 1 := (hsymm 2).trans h2f
  let x₀ := z (true, 0); let x₁ := z (true, 1)
  have hx₀ : 0 < x₀ := hz.1 (true, 0); have hx₁ : 0 < x₁ := hz.1 (true, 1)
  have he0 := hz.2.2 (true, 0); have he1 := hz.2.2 (true, 1); rw [hW_indep] at he0 he1
  have hden_eq : ∑ v ∈ Finset.univ.erase (refPotts 3), (z (true, v) + z (false, v)) +
      19 / 5 * (z (true, refPotts 3) + 1) = 2 * (x₀ + x₁ + 19 / 5) := by
    have her : Finset.univ.erase (refPotts 3) = ({0, 1} : Finset (Fin 3)) := by decide
    rw [her, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), href2, h2t, ← hsymm 0, ← hsymm 1]; ring
  have hsum3 : ∑ v : Fin 3, (z (true, v) + z (false, v)) = 2 * (x₀ + x₁ + 1) := by
    rw [Fin.sum_univ_three, ← hsymm 0, ← hsymm 1, h2t, h2f]; ring
  rw [hden_eq, hsum3, ← hsymm 0] at he0; rw [hden_eq, hsum3, ← hsymm 1] at he1
  let u₀ := Real.sqrt x₀; let u₁ := Real.sqrt x₁
  have hu₀ : 0 < u₀ := Real.sqrt_pos.mpr hx₀; have hu₁ : 0 < u₁ := Real.sqrt_pos.mpr hx₁
  have hu₀2 : u₀ ^ 2 = x₀ := Real.sq_sqrt hx₀.le; have hu₁2 : u₁ ^ 2 = x₁ := Real.sq_sqrt hx₁.le
  have hden_pos : 0 < u₀ ^ 2 + u₁ ^ 2 + 19 / 5 := by positivity
  have he0' : x₀ = ((19 / 5 * u₀ ^ 2 + u₁ ^ 2 + 1) / (u₀ ^ 2 + u₁ ^ 2 + 19 / 5)) ^ 2 := by
    change x₀ = _ at he0; rw [he0, hu₀2, hu₁2]; congr 1; field_simp; ring
  have he1' : x₁ = ((u₀ ^ 2 + 19 / 5 * u₁ ^ 2 + 1) / (u₀ ^ 2 + u₁ ^ 2 + 19 / 5)) ^ 2 := by
    change x₁ = _ at he1; rw [he1, hu₀2, hu₁2]; congr 1; field_simp; ring
  obtain ⟨hu0_one, hu1_one⟩ := above_thetaCrit_u_aux
    ((eq_div_iff hden_pos.ne').mp ((sq_eq_sq₀ hu₀.le (by positivity)).mp (hu₀2.trans he0')))
    ((eq_div_iff hden_pos.ne').mp ((sq_eq_sq₀ hu₁.le (by positivity)).mp (hu₁2.trans he1')))
  have hx₀1 : x₀ = 1 := by rw [← hu₀2, hu0_one, one_pow]
  have hx₁1 : x₁ = 1 := by rw [← hu₁2, hu1_one, one_pow]
  ext ⟨i, j⟩; fin_cases j <;> cases i
  · exact (hsymm 0).symm.trans hx₀1
  · exact hx₀1
  · exact (hsymm 1).symm.trans hx₁1
  · exact hx₁1
  · exact h2f
  · exact h2t

end PrestonAndNti

end Papers.arxiv_2511_01507

