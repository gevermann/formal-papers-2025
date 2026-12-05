module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_01058.BinomialApprox
public import Papers.arxiv_2511_01058.FiberComparison

import PaperLib.Probability.MarkovChain.MixingMcDiarmid
import Papers.arxiv_2511_01058.DoubleCosetBounds

/-!
# Non-Asymptotic Mixing Bounds for the Sylow--Burnside Process

This module proves the non-asymptotic total-variation mixing bounds for the Sylow--Burnside
process on `Equiv.Perm (Fin (p * k))` (`p` prime, `k < p`):

* **Index-set equivalence**: `sylowCosetLogIccEquiv` identifies `sylowCosetLogIcc k` with
  `↥(Finset.Icc k (2 * k))`.
* **Binomial-absorbing perturbation (`lem:Qapprox`)**: the lumped Sylow--Burnside chain
  `sylowLumpedMatrix p k` satisfies
  `‖\overline{P}^t_a - Q^t_a‖_TV ≤ t / (p - 2)!`
  for all `t : ℕ` and `a : sylowCosetLogIcc k`.
* **Lumped stationary approximation (`lem:pi_approx`)**: for `p ≥ 11` and `k < p`,
  `‖\overline{π} - δ_{2k}‖_TV ≤ 2 * p^4 / (p - 1)!`.
* **Two-sided non-asymptotic mixing bounds (`thrm:bound`)**: for `p ≥ 11`, `k < p`, `t ≥ 1`, any
  Sylow `p`-subgroup `P` (and canonically `sylowBlockSubgroup p k`), and any `σ ∈ S_{pk}` with
  log double-coset size `a = T(σ)`,
  `|‖P^t_σ - π‖_TV - (1 - (1 - (1 - 1/p)^t)^(2k - a))| ≤ 4 p^4 / (p - 1)! + t / (p - 2)!`,
  together with the worst-case total-variation bound
  `|d(t) - (1 - (1 - (1 - 1/p)^t)^k)| ≤ 4 p^4 / (p - 1)! + t / (p - 2)!`.
* **Submultiplicative boosting and concrete `p = 11` error witness**: exponential decay from
  `d(t₀) ≤ 1/4` and exact numerical error `< 0.02` for `p = 11`, `t ≤ 1000`.

## Main declarations

In `Papers.arxiv_2511_01058`:
* `sylowCosetLogIccEquiv`, `sylowCosetLogIccEquiv_apply`, `sylowCosetLogIccEquiv_symm_apply`.
* `sylowLumpedMatrix_ge_one_sub_mul_binomialAbsorbingMatrix`,
  `tvDistVec_sylowLumpedMatrix_binomialAbsorbingMatrix_le`,
  `tvDistVec_sylowLumpedMatrix_pow_binomialAbsorbingMatrix_pow_le`.
* `tvDistVec_sylowLumpedStatDist_single_le`, `abs_tvDistVec_sylowLumpedMatrix_pow_sub_le`.
* `abs_tvDistVec_sylowBurnsideMatrix_pow_sub_le`, `tvDistVec_sylowBurnsideMatrix_pow_le`,
  `abs_tvDistVec_sylow_pow_sub_le`, `tvDistVec_sylow_pow_le`, `doubleCosetSizeLog_one`,
  `sylowCosetLog_one`, `abs_maxTvDist_sylowBurnsideMatrix_pow_sub_le`,
  `abs_maxTvDist_sylow_pow_sub_le`.
* `maxTvDist_sylow_mul_le_pow`, `maxTvDist_sylow_le_half_pow_div`, `burnsideError_eleven_lt`.

## Source correspondence

`main.tex` (`arXiv:2511.01058v1`):
* `\label{lem:Qapprox}`: `tvDistVec_sylowLumpedMatrix_pow_binomialAbsorbingMatrix_pow_le`.
* `\label{lem:pi_approx}`: `tvDistVec_sylowLumpedStatDist_single_le`.
* `\label{thrm:bound}`,
  `\label{eq:bound-variable-sigma}`: `abs_tvDistVec_sylowBurnsideMatrix_pow_sub_le`,
  `tvDistVec_sylowBurnsideMatrix_pow_le`, `abs_tvDistVec_sylow_pow_sub_le`,
  `tvDistVec_sylow_pow_le`.
* Proof of `\label{thrm:mix}` worst-case bound: `abs_maxTvDist_sylow_pow_sub_le`.
* Section 1.1 remarks: `maxTvDist_sylow_mul_le_pow`, `maxTvDist_sylow_le_half_pow_div`,
  `burnsideError_eleven_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise

namespace Papers.arxiv_2511_01058

/-! ### 1. Index-set equivalence and perturbation of stochastic matrix powers (`lem:Qapprox`) -/

section LumpedPerturbation

/-- Canonical equivalence identifying `sylowCosetLogIcc k` with `↥(Finset.Icc k (2 * k))`. -/
def sylowCosetLogIccEquiv (k : ℕ) : sylowCosetLogIcc k ≃ ↥(Finset.Icc k (2 * k)) where
  toFun a := ⟨a.1, Finset.mem_Icc.mpr (mem_sylowCosetLogIcc.mp a.2)⟩
  invFun b := ⟨b.1, mem_sylowCosetLogIcc.mpr (Finset.mem_Icc.mp b.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sylowCosetLogIccEquiv_def (k : ℕ) :
    sylowCosetLogIccEquiv k =
      { toFun := fun a ↦ ⟨a.1, Finset.mem_Icc.mpr (mem_sylowCosetLogIcc.mp a.2)⟩
        invFun := fun b ↦ ⟨b.1, mem_sylowCosetLogIcc.mpr (Finset.mem_Icc.mp b.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =]
theorem sylowCosetLogIccEquiv_apply (k : ℕ) (a : sylowCosetLogIcc k) :
    (sylowCosetLogIccEquiv k a : ℕ) = a.1 := rfl

@[simp, grind =]
theorem sylowCosetLogIccEquiv_symm_apply (k : ℕ) (b : ↥(Finset.Icc k (2 * k))) :
    ((sylowCosetLogIccEquiv k).symm b : ℕ) = b.1 := rfl

private lemma tvDistVec_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (μ ν : β → ℝ) :
    ProbabilityTheory.tvDistVec (fun a ↦ μ (e a)) (fun a ↦ ν (e a)) =
      ProbabilityTheory.tvDistVec μ ν := by
  rw [ProbabilityTheory.tvDistVec_apply, ProbabilityTheory.tvDistVec_apply]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma reindex_pow_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℝ) (t : ℕ) :
    (M.reindex e e) ^ t = (M ^ t).reindex e e := by
  induction t with
  | zero =>
    ext x y
    simp only [pow_zero, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      e.symm.injective.eq_iff]
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    ext x y
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm
      (fun z ↦ (M ^ t) (e.symm x) (e.symm z) * M (e.symm z) (e.symm y))
      (fun z ↦ (M ^ t) (e.symm x) z * M z (e.symm y))
      fun _ ↦ rfl

private lemma isStochasticMatrix_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {M : Matrix α α ℝ} (hM : ProbabilityTheory.IsStochasticMatrix M) :
    ProbabilityTheory.IsStochasticMatrix (M.reindex e e) := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun x y ↦ hM.nonneg _ _, fun x ↦ ?_⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).trans (hM.row_sum _)

private lemma tvDistVec_vecMul_sub_vecMul_le {S : Type*} [Fintype S]
    {M₁ M₂ : Matrix S S ℝ} {ν : S → ℝ} {ε : ℝ} (hν : ProbabilityTheory.IsProbDist ν)
    (hM : ∀ z : S, ProbabilityTheory.tvDistVec (M₁ z) (M₂ z) ≤ ε) :
    ProbabilityTheory.tvDistVec (ν ᵥ* M₁) (ν ᵥ* M₂) ≤ ε := by
  rw [ProbabilityTheory.tvDistVec_apply]
  have h1 (y : S) : (ν ᵥ* M₁) y - (ν ᵥ* M₂) y = ∑ z : S, ν z * (M₁ z y - M₂ z y) := by
    simp only [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]
  calc (1 / 2 : ℝ) * ∑ y : S, |(ν ᵥ* M₁) y - (ν ᵥ* M₂) y|
      = (1 / 2 : ℝ) * ∑ y : S, |∑ z : S, ν z * (M₁ z y - M₂ z y)| := by simp_rw [h1]
    _ ≤ (1 / 2 : ℝ) * ∑ y : S, ∑ z : S, |ν z * (M₁ z y - M₂ z y)| := by
          gcongr with y; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : S, ν z * ProbabilityTheory.tvDistVec (M₁ z) (M₂ z) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hz (y : S) : |ν z * (M₁ z y - M₂ z y)| = ν z * |M₁ z y - M₂ z y| := by
            rw [abs_mul, abs_of_nonneg (hν.nonneg z)]
          simp_rw [hz, ProbabilityTheory.tvDistVec_apply, ← Finset.mul_sum]
          ring
    _ ≤ ∑ z : S, ν z * ε :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hM z) (hν.nonneg z)
    _ = ε := by rw [← Finset.sum_mul, hν.sum_eq_one, one_mul]

private lemma tvDistVec_pow_sub_pow_le_of_isStochasticMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {M₁ M₂ : Matrix S S ℝ} (hM₁ : ProbabilityTheory.IsStochasticMatrix M₁)
    (hM₂ : ProbabilityTheory.IsStochasticMatrix M₂) {ε : ℝ}
    (hstep : ∀ z : S, ProbabilityTheory.tvDistVec (M₁ z) (M₂ z) ≤ ε) (t : ℕ) (a : S) :
    ProbabilityTheory.tvDistVec ((M₁ ^ t) a) ((M₂ ^ t) a) ≤ (t : ℝ) * ε := by
  induction t with
  | zero => simp [pow_zero]
  | succ t ih =>
    have hmul (M : Matrix S S ℝ) : (M ^ (t + 1)) a = ((M ^ t) a) ᵥ* M := by
      ext y; rw [pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [hmul M₁, hmul M₂]
    have htri := ProbabilityTheory.tvDistVec_triangle
      (((M₁ ^ t) a) ᵥ* M₁) (((M₂ ^ t) a) ᵥ* M₁) (((M₂ ^ t) a) ᵥ* M₂)
    have h1 : ProbabilityTheory.tvDistVec (((M₁ ^ t) a) ᵥ* M₁) (((M₂ ^ t) a) ᵥ* M₁) ≤
        (t : ℝ) * ε := (hM₁.tvDistVec_vecMul_le _ _).trans ih
    have hrow : ProbabilityTheory.IsProbDist ((M₂ ^ t) a) :=
      ProbabilityTheory.isProbDist_iff.mpr ⟨(hM₂.pow t).nonneg a, (hM₂.pow t).row_sum a⟩
    have h2 : ProbabilityTheory.tvDistVec (((M₂ ^ t) a) ᵥ* M₁) (((M₂ ^ t) a) ᵥ* M₂) ≤ ε :=
      tvDistVec_vecMul_sub_vecMul_le hrow hstep
    push_cast; linarith

variable (p k : ℕ)

/-- Entrywise lower bound comparing the lumped Sylow--Burnside transition matrix to the
binomial-absorbing matrix:
`(1 - 1 / (p - 2)!) * Q(a, b) ≤ \overline{P}(a, b)`. -/
theorem sylowLumpedMatrix_ge_one_sub_mul_binomialAbsorbingMatrix [hp : Fact p.Prime]
    (a b : sylowCosetLogIcc k) :
    (1 - 1 / (Nat.factorial (p - 2) : ℝ)) *
        binomialAbsorbingMatrix p k (sylowCosetLogIccEquiv k a) (sylowCosetLogIccEquiv k b) ≤
      sylowLumpedMatrix p k a b := by
  by_cases hab : a.1 ≤ b.1
  · have ha := mem_sylowCosetLogIcc.mp a.2
    have hb := mem_sylowCosetLogIcc.mp b.2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
    have hq_nonneg : 0 ≤ ((p : ℝ) - 1) / (p : ℝ) := div_nonneg (sub_nonneg.mpr hp1) hp_pos.le
    let term : ℕ → ℝ := fun y ↦
      ((2 * k - a.1).choose y : ℝ) * (((p : ℝ) - 1) / p) ^ y *
        ((p : ℝ) ^ (a.1 + b.1 - 2 * k) / (Nat.factorial (p * (k - y)) : ℝ)) *
        (doubleCosetCount p (k - y) (b.1 - y) : ℝ)
    have hterm_nonneg : ∀ y, 0 ≤ term y := fun y ↦ by dsimp only [term]; positivity
    have hmem : 2 * k - b.1 ∈ Finset.range (2 * k - max a.1 b.1 + 1) := by
      rw [Finset.mem_range, max_eq_right hab]; omega
    have hle_sum : term (2 * k - b.1) ≤ sylowLumpedMatrix p k a b := by
      rw [sylowLumpedMatrix_apply]
      exact Finset.single_le_sum (fun y _ ↦ hterm_nonneg y) hmem
    have hky : k - (2 * k - b.1) = b.1 - k := by omega
    have hby : b.1 - (2 * k - b.1) = 2 * (b.1 - k) := by omega
    have hm_top := (doubleCosetCount_top_bounds p (b.1 - k)).1
    have hpref_nonneg : 0 ≤ ((2 * k - a.1).choose (2 * k - b.1) : ℝ) *
        (((p : ℝ) - 1) / p) ^ (2 * k - b.1) *
        ((p : ℝ) ^ (a.1 + b.1 - 2 * k) / (Nat.factorial (p * (b.1 - k)) : ℝ)) := by positivity
    have hterm_eq : term (2 * k - b.1) = ((2 * k - a.1).choose (2 * k - b.1) : ℝ) *
        (((p : ℝ) - 1) / p) ^ (2 * k - b.1) *
        ((p : ℝ) ^ (a.1 + b.1 - 2 * k) / (Nat.factorial (p * (b.1 - k)) : ℝ)) *
        (doubleCosetCount p (b.1 - k) (2 * (b.1 - k)) : ℝ) := by
      dsimp only [term]; rw [hky, hby]
    have hmul := mul_le_mul_of_nonneg_left hm_top hpref_nonneg
    rw [← hterm_eq] at hmul
    have hpow_eq : (p : ℝ) ^ (2 * (b.1 - k)) =
        (p : ℝ) ^ (a.1 + b.1 - 2 * k) * (p : ℝ) ^ (b.1 - a.1) := by
      rw [← pow_add]; congr 1; omega
    have hfac_ne : (Nat.factorial (p * (b.1 - k)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_comm : Nat.factorial ((b.1 - k) * p) = Nat.factorial (p * (b.1 - k)) := by
      rw [mul_comm]
    have hp_ba_ne : (p : ℝ) ^ (b.1 - a.1) ≠ 0 := pow_ne_zero _ hp_pos.ne'
    have hrhs_eq : ((2 * k - a.1).choose (2 * k - b.1) : ℝ) *
          (((p : ℝ) - 1) / p) ^ (2 * k - b.1) *
          ((p : ℝ) ^ (a.1 + b.1 - 2 * k) / (Nat.factorial (p * (b.1 - k)) : ℝ)) *
          ((Nat.factorial ((b.1 - k) * p) : ℝ) / (p : ℝ) ^ (2 * (b.1 - k)) *
            (1 - 1 / (Nat.factorial (p - 2) : ℝ))) =
        (1 - 1 / (Nat.factorial (p - 2) : ℝ)) *
          binomialAbsorbingMatrix p k (sylowCosetLogIccEquiv k a) (sylowCosetLogIccEquiv k b) := by
      rw [binomialAbsorbingMatrix_of_le p k
          (show (sylowCosetLogIccEquiv k a).1 ≤ (sylowCosetLogIccEquiv k b).1 from hab),
        sylowCosetLogIccEquiv_apply, sylowCosetLogIccEquiv_apply, hfac_comm, hpow_eq]
      simp only [one_div, inv_pow]
      field_simp [hfac_ne, hp_pos.ne', hp_ba_ne]
    rw [hrhs_eq] at hmul
    exact hmul.trans hle_sum
  · have hlt : b.1 < a.1 := Nat.lt_of_not_ge hab
    rw [binomialAbsorbingMatrix_of_gt p k
        (show (sylowCosetLogIccEquiv k b).1 < (sylowCosetLogIccEquiv k a).1 from hlt),
      mul_zero]
    exact (isStochasticMatrix_sylowLumpedMatrix p k).nonneg a b

/-- One-step total-variation error between `sylowLumpedMatrix p k` and
`binomialAbsorbingMatrix p k` is at most `1 / (p - 2)!`. -/
theorem tvDistVec_sylowLumpedMatrix_binomialAbsorbingMatrix_le [Fact p.Prime]
    (a : sylowCosetLogIcc k) :
    ProbabilityTheory.tvDistVec (sylowLumpedMatrix p k a)
        (fun b ↦ binomialAbsorbingMatrix p k (sylowCosetLogIccEquiv k a)
          (sylowCosetLogIccEquiv k b)) ≤
      1 / (Nat.factorial (p - 2) : ℝ) := by
  let Q' := (binomialAbsorbingMatrix p k).reindex
    (sylowCosetLogIccEquiv k).symm (sylowCosetLogIccEquiv k).symm
  have hQ'_apply (x y : sylowCosetLogIcc k) :
      Q' x y = binomialAbsorbingMatrix p k (sylowCosetLogIccEquiv k x)
        (sylowCosetLogIccEquiv k y) := by
    simp [Q', Matrix.reindex_apply, Matrix.submatrix_apply]
  have hP := isStochasticMatrix_sylowLumpedMatrix p k
  have hQ := isStochasticMatrix_reindex (sylowCosetLogIccEquiv k).symm
    (isStochasticMatrix_binomialAbsorbingMatrix_of_prime p k)
  change ProbabilityTheory.tvDistVec (sylowLumpedMatrix p k a) (Q' a) ≤ _
  have hsum : ∑ b : sylowCosetLogIcc k, Q' a b =
      ∑ b : sylowCosetLogIcc k, sylowLumpedMatrix p k a b := by
    rw [hQ.row_sum a, hP.row_sum a]
  rw [ProbabilityTheory.tvDistVec_comm, ProbabilityTheory.tvDistVec_eq_sum_max_sub_zero hsum]
  set eps : ℝ := 1 / (Nat.factorial (p - 2) : ℝ)
  have heps_nonneg : 0 ≤ eps := by positivity
  calc ∑ b : sylowCosetLogIcc k, max (Q' a b - sylowLumpedMatrix p k a b) 0
      ≤ ∑ b : sylowCosetLogIcc k, eps * Q' a b := by
        refine Finset.sum_le_sum fun b _ ↦ max_le ?_ (mul_nonneg heps_nonneg (hQ.nonneg a b))
        have hle := sylowLumpedMatrix_ge_one_sub_mul_binomialAbsorbingMatrix p k a b
        rw [← hQ'_apply a b] at hle
        linarith
    _ = eps * ∑ b : sylowCosetLogIcc k, Q' a b := (Finset.mul_sum ..).symm
    _ = eps := by rw [hQ.row_sum a, mul_one]

/-- Multi-step total-variation approximation: for all `t : ℕ` and
`a : sylowCosetLogIcc k`,
`‖\overline{P}^t_a - Q^t_a‖_TV ≤ t / (p - 2)!`. -/
theorem tvDistVec_sylowLumpedMatrix_pow_binomialAbsorbingMatrix_pow_le [Fact p.Prime]
    (t : ℕ) (a : sylowCosetLogIcc k) :
    ProbabilityTheory.tvDistVec ((sylowLumpedMatrix p k ^ t) a)
        (fun b ↦ (binomialAbsorbingMatrix p k ^ t)
          (sylowCosetLogIccEquiv k a) (sylowCosetLogIccEquiv k b)) ≤
      (t : ℝ) / (Nat.factorial (p - 2) : ℝ) := by
  let Q' := (binomialAbsorbingMatrix p k).reindex
    (sylowCosetLogIccEquiv k).symm (sylowCosetLogIccEquiv k).symm
  have hQ : ProbabilityTheory.IsStochasticMatrix Q' :=
    isStochasticMatrix_reindex (sylowCosetLogIccEquiv k).symm
      (isStochasticMatrix_binomialAbsorbingMatrix_of_prime p k)
  have hQpow : Q' ^ t = (binomialAbsorbingMatrix p k ^ t).reindex
      (sylowCosetLogIccEquiv k).symm (sylowCosetLogIccEquiv k).symm :=
    reindex_pow_eq (sylowCosetLogIccEquiv k).symm (binomialAbsorbingMatrix p k) t
  have hstep : ∀ z : sylowCosetLogIcc k,
      ProbabilityTheory.tvDistVec (sylowLumpedMatrix p k z) (Q' z) ≤
        1 / (Nat.factorial (p - 2) : ℝ) :=
    fun z ↦ tvDistVec_sylowLumpedMatrix_binomialAbsorbingMatrix_le p k z
  have h := tvDistVec_pow_sub_pow_le_of_isStochasticMatrix
    (isStochasticMatrix_sylowLumpedMatrix p k) hQ hstep t a
  have hrow : (Q' ^ t) a = fun b ↦ (binomialAbsorbingMatrix p k ^ t)
      (sylowCosetLogIccEquiv k a) (sylowCosetLogIccEquiv k b) := by
    ext b
    rw [hQpow, Matrix.reindex_apply, Matrix.submatrix_apply]
    rfl
  rw [hrow] at h
  simpa only [div_eq_mul_inv, one_mul] using h

end LumpedPerturbation

/-! ### 2. Lumped stationary approximation (`lem:pi_approx`) -/

section LumpedStationaryApprox

variable (p k : ℕ)

/-- Stationary distribution approximation: for prime `p ≥ 11` and
`k < p`, `‖\overline{π} - δ_{2k}‖_TV ≤ 2 * p^4 / (p - 1)!`. -/
theorem tvDistVec_sylowLumpedStatDist_single_le [Fact p.Prime] (hp11 : 11 ≤ p)
    (hk : k < p) :
    ProbabilityTheory.tvDistVec (sylowLumpedStatDist p k)
        (Pi.single ((sylowCosetLogIccEquiv k).symm (maxCosetLogIcc k)) (1 : ℝ)) ≤
      2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) := by
  rw [tvDistVec_pi_single_of_isProbDist (isProbDist_sylowLumpedStatDist p k)
      ((sylowCosetLogIccEquiv k).symm (maxCosetLogIcc k)),
    sylowLumpedStatDist_apply, sylowCosetLogIccEquiv_symm_apply, coe_maxCosetLogIcc]
  have hbd := (doubleCosetCount_top_div_total_bounds p k hp11 hk).1
  have hZ_pos : (0 : ℝ) < (totalDoubleCosetCount p k (sylowBlockSubgroup p k) : ℝ) :=
    Nat.cast_pos.mpr (totalDoubleCosetCount_pos p k _)
  rw [mul_comm] at hbd
  have hdiv := (le_div_iff₀ hZ_pos).mpr hbd
  linarith

/-- Two-sided total-variation bound for the lumped Sylow--Burnside chain against the geometric
maximum distribution: for prime `p ≥ 11`, `k < p`, `t : ℕ`, and `a : sylowCosetLogIcc k`,
`|‖\overline{P}^t_a - \overline{π}‖_TV - (1 - (1 - (1 - 1/p)^t)^(2k - a))|`
`≤ 2 p^4 / (p - 1)! + t / (p - 2)!`. -/
theorem abs_tvDistVec_sylowLumpedMatrix_pow_sub_le [Fact p.Prime] (hp11 : 11 ≤ p)
    (hk : k < p) (t : ℕ) (a : sylowCosetLogIcc k) :
    |ProbabilityTheory.tvDistVec ((sylowLumpedMatrix p k ^ t) a) (sylowLumpedStatDist p k) -
        (1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - a.1))| ≤
      2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) + (t : ℝ) / (Nat.factorial (p - 2) : ℝ) := by
  let qRow : sylowCosetLogIcc k → ℝ := fun b ↦ (binomialAbsorbingMatrix p k ^ t)
    (sylowCosetLogIccEquiv k a) (sylowCosetLogIccEquiv k b)
  let deltaTop : sylowCosetLogIcc k → ℝ :=
    Pi.single ((sylowCosetLogIccEquiv k).symm (maxCosetLogIcc k)) (1 : ℝ)
  have hdelta_comp : (fun b : sylowCosetLogIcc k ↦
      (Pi.single (maxCosetLogIcc k) (1 : ℝ) : ↥(Finset.Icc k (2 * k)) → ℝ)
        (sylowCosetLogIccEquiv k b)) = deltaTop := by
    ext b
    by_cases hb : b = (sylowCosetLogIccEquiv k).symm (maxCosetLogIcc k)
    · subst hb; simp [deltaTop]
    · have hne : sylowCosetLogIccEquiv k b ≠ maxCosetLogIcc k := fun h ↦
        hb (by rw [← h, Equiv.symm_apply_apply])
      simp [deltaTop, hb, hne]
  have hQmix : ProbabilityTheory.tvDistVec qRow deltaTop =
      1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - a.1) := by
    rw [← hdelta_comp, tvDistVec_comp_equiv (sylowCosetLogIccEquiv k)
        ((binomialAbsorbingMatrix p k ^ t) (sylowCosetLogIccEquiv k a))
        (Pi.single (maxCosetLogIcc k) (1 : ℝ)),
      tvDistVec_binomialAbsorbingMatrix_pow_eq_of_prime p k t (sylowCosetLogIccEquiv k a),
      sylowCosetLogIccEquiv_apply]
  have hQ := tvDistVec_sylowLumpedMatrix_pow_binomialAbsorbingMatrix_pow_le p k t a
  have hpi := tvDistVec_sylowLumpedStatDist_single_le p k hp11 hk
  have hpi' : ProbabilityTheory.tvDistVec deltaTop (sylowLumpedStatDist p k) ≤
      2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) := by
    rw [ProbabilityTheory.tvDistVec_comm]; exact hpi
  change |ProbabilityTheory.tvDistVec ((sylowLumpedMatrix p k ^ t) a) (sylowLumpedStatDist p k) -
      (1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - a.1))| ≤ _
  rw [← hQmix, abs_sub_le_iff]
  have htri1 := ProbabilityTheory.tvDistVec_triangle
    ((sylowLumpedMatrix p k ^ t) a) qRow (sylowLumpedStatDist p k)
  have htri2 := ProbabilityTheory.tvDistVec_triangle
    qRow deltaTop (sylowLumpedStatDist p k)
  have htri3 := ProbabilityTheory.tvDistVec_triangle
    qRow ((sylowLumpedMatrix p k ^ t) a) deltaTop
  have htri4 := ProbabilityTheory.tvDistVec_triangle
    ((sylowLumpedMatrix p k ^ t) a) (sylowLumpedStatDist p k) deltaTop
  rw [ProbabilityTheory.tvDistVec_comm qRow ((sylowLumpedMatrix p k ^ t) a)] at htri3
  constructor <;> linarith

end LumpedStationaryApprox

/-! ### 3. Non-asymptotic mixing bounds (`thrm:bound`) -/

section NonAsymptoticBounds

variable (p k : ℕ)

/-- Non-asymptotic two-sided total-variation bound (`\label{thrm:bound}` / `\label{eq:bounds}` /
`\label{eq:bound-variable-sigma}`) for the canonical Sylow subgroup `sylowBlockSubgroup p k`:
for prime `p ≥ 11`, `k < p`, `t ≥ 1`, and `σ : Equiv.Perm (Fin (p * k))`,
`|‖P^t_σ - π‖_TV - (1 - (1 - (1 - 1/p)^t)^(2k - T(σ)))| ≤ 4 p^4 / (p - 1)! + t / (p - 2)!`. -/
theorem abs_tvDistVec_sylowBurnsideMatrix_pow_sub_le [Fact p.Prime] (hp11 : 11 ≤ p)
    (hk : k < p) (σ : Equiv.Perm (Fin (p * k))) {t : ℕ} (ht : 1 ≤ t) :
    |ProbabilityTheory.tvDistVec
          ((sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ)
          (sylowBurnsideStatDist p k (sylowBlockSubgroup p k)) -
        (1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - doubleCosetSizeLog p k σ))| ≤
      4 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) + (t : ℝ) / (Nat.factorial (p - 2) : ℝ) := by
  have hlo := tvDistVec_lumped_le p k σ t
  have hhi := tvDistVec_sylowBurnside_le_lumped_add p k hp11 hk σ ht
  have hlump := abs_tvDistVec_sylowLumpedMatrix_pow_sub_le p k hp11 hk t (doubleCosetLogMap p k σ)
  rw [coe_doubleCosetLogMap] at hlump
  have h4 : 2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) +
      2 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) =
      4 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) := by ring
  rw [abs_sub_le_iff] at hlump ⊢
  constructor <;> linarith

/-- Non-asymptotic total-variation upper bound for
`sylowBlockSubgroup p k`. -/
theorem tvDistVec_sylowBurnsideMatrix_pow_le [Fact p.Prime] (hp11 : 11 ≤ p)
    (hk : k < p) (σ : Equiv.Perm (Fin (p * k))) {t : ℕ} (ht : 1 ≤ t) :
    ProbabilityTheory.tvDistVec
        ((sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ)
        (sylowBurnsideStatDist p k (sylowBlockSubgroup p k)) ≤
      1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - doubleCosetSizeLog p k σ) +
        4 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) +
        (t : ℝ) / (Nat.factorial (p - 2) : ℝ) := by
  have h := (abs_sub_le_iff.mp
    (abs_tvDistVec_sylowBurnsideMatrix_pow_sub_le p k hp11 hk σ ht)).1
  linarith

/-- Non-asymptotic two-sided total-variation bound (`\label{thrm:bound}` / `\label{eq:bounds}`)
for an arbitrary Sylow `p`-subgroup `P` of `Equiv.Perm (Fin (p * k))` (`p ≥ 11` prime, `k < p`,
`t ≥ 1`). -/
theorem abs_tvDistVec_sylow_pow_sub_le [Fact p.Prime] (hp11 : 11 ≤ p) (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k))) {t : ℕ}
    (ht : 1 ≤ t) :
    |ProbabilityTheory.tvDistVec
          ((sylowBurnsideMatrix p k (P : Subgroup _) ^ t) σ)
          (sylowBurnsideStatDist p k (P : Subgroup _)) -
        (1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - sylowCosetLog p k P σ))| ≤
      4 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) + (t : ℝ) / (Nat.factorial (p - 2) : ℝ) := by
  obtain ⟨σ₀, hlog, htv⟩ := exists_tvDistVec_sylow_eq p k hk P σ
  rw [htv t, ← hlog]
  exact abs_tvDistVec_sylowBurnsideMatrix_pow_sub_le p k hp11 hk σ₀ ht

/-- Non-asymptotic total-variation upper bound for an arbitrary
Sylow `p`-subgroup `P` of `Equiv.Perm (Fin (p * k))`. -/
theorem tvDistVec_sylow_pow_le [Fact p.Prime] (hp11 : 11 ≤ p) (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) (σ : Equiv.Perm (Fin (p * k))) {t : ℕ}
    (ht : 1 ≤ t) :
    ProbabilityTheory.tvDistVec
        ((sylowBurnsideMatrix p k (P : Subgroup _) ^ t) σ)
        (sylowBurnsideStatDist p k (P : Subgroup _)) ≤
      1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - sylowCosetLog p k P σ) +
        4 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) +
        (t : ℝ) / (Nat.factorial (p - 2) : ℝ) := by
  have h := (abs_sub_le_iff.mp (abs_tvDistVec_sylow_pow_sub_le p k hp11 hk P σ ht)).1
  linarith

/-- For prime `p`, the identity permutation has `doubleCosetSizeLog p k 1 = k`. -/
theorem doubleCosetSizeLog_one [hp : Fact p.Prime] :
    doubleCosetSizeLog p k 1 = k := by
  have hnz : NeZero p := ⟨hp.out.ne_zero⟩
  have huniv : blockConjSet p k 1 = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true, mem_blockConjSet_iff, one_mul, inv_one, mul_one]
    rw [sylowBlockSubgroup_eq_range]
    exact ⟨Pi.mulSingle j (Multiplicative.ofAdd 1), blockShiftHom_mulSingle_one p k j⟩
  rw [doubleCosetSizeLog_def, huniv, Finset.card_univ, Fintype.card_fin]
  omega

/-- For prime `p`, `k < p`, and any Sylow `p`-subgroup `P` of `Equiv.Perm (Fin (p * k))`, the
identity permutation has `sylowCosetLog p k P 1 = k`. -/
theorem sylowCosetLog_one [hp : Fact p.Prime] (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) :
    sylowCosetLog p k P 1 = k := by
  obtain ⟨g, rfl⟩ := Sylow.isPretransitive_of_finite.exists_smul_eq (sylowBlock p k hk) P
  let P' : Subgroup (Equiv.Perm (Fin (p * k))) := ↑(g • sylowBlock p k hk)
  have hset : (P' : Set (Equiv.Perm (Fin (p * k)))) =
      ↑(MulAut.conj g • sylowBlockSubgroup p k) := rfl
  have hcard : Nat.card (DoubleCoset.doubleCoset (1 : Equiv.Perm (Fin (p * k))) (P' : Set _) P') =
      p ^ k := by
    have h1 : (1 : Equiv.Perm (Fin (p * k))) = g * 1 * g⁻¹ := by simp
    conv_lhs => rw [hset, h1]
    rw [card_doubleCoset_conj (sylowBlockSubgroup p k) g 1,
      card_doubleCoset_sylowBlockSubgroup, doubleCosetSizeLog_one]
  change sylowCosetLog p k P' 1 = k
  rw [sylowCosetLog_def, hcard, Nat.log_pow hp.out.one_lt]

/-- Worst-case total-variation error bound for `sylowBlockSubgroup p k`: for prime `p ≥ 11`,
`k < p`, and `t ≥ 1`,
`|d(t) - (1 - (1 - (1 - 1/p)^t)^k)| ≤ 4 p^4 / (p - 1)! + t / (p - 2)!`. -/
theorem abs_maxTvDist_sylowBurnsideMatrix_pow_sub_le [hp : Fact p.Prime] (hp11 : 11 ≤ p)
    (hk : k < p) {t : ℕ} (ht : 1 ≤ t) :
    |(sylowBurnsideMatrix p k (sylowBlockSubgroup p k)).maxTvDist
          (sylowBurnsideStatDist p k (sylowBlockSubgroup p k)) t -
        (1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ k)| ≤
      4 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) + (t : ℝ) / (Nat.factorial (p - 2) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hq0 : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hp1 hp_pos.le)
  have hq1 : 1 - 1 / (p : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  have hr0 : 0 ≤ 1 - (1 - 1 / (p : ℝ)) ^ t := sub_nonneg.mpr (pow_le_one₀ hq0 hq1)
  have hr1 : 1 - (1 - 1 / (p : ℝ)) ^ t ≤ 1 := sub_le_self 1 (pow_nonneg hq0 t)
  have hupper : (sylowBurnsideMatrix p k (sylowBlockSubgroup p k)).maxTvDist
        (sylowBurnsideStatDist p k (sylowBlockSubgroup p k)) t ≤
      1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ k +
        4 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) + (t : ℝ) / (Nat.factorial (p - 2) : ℝ) := by
    rw [Matrix.maxTvDist_eq_sup']
    refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    have hσ := tvDistVec_sylowBurnsideMatrix_pow_le p k hp11 hk σ ht
    have hmem := doubleCosetSizeLog_mem_Icc p k σ
    have hpow : (1 - (1 - 1 / (p : ℝ)) ^ t) ^ k ≤
        (1 - (1 - 1 / (p : ℝ)) ^ t) ^ (2 * k - doubleCosetSizeLog p k σ) :=
      pow_le_pow_of_le_one hr0 hr1 (by omega)
    linarith
  have hlower : 1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ k -
        (4 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) +
          (t : ℝ) / (Nat.factorial (p - 2) : ℝ)) ≤
      (sylowBurnsideMatrix p k (sylowBlockSubgroup p k)).maxTvDist
        (sylowBurnsideStatDist p k (sylowBlockSubgroup p k)) t := by
    have h1 := (abs_sub_le_iff.mp
      (abs_tvDistVec_sylowBurnsideMatrix_pow_sub_le p k hp11 hk 1 ht)).2
    have hlog1 : 2 * k - doubleCosetSizeLog p k 1 = k := by
      rw [doubleCosetSizeLog_one]; omega
    rw [hlog1] at h1
    have hsup : ProbabilityTheory.tvDistVec
          ((sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) 1)
          (sylowBurnsideStatDist p k (sylowBlockSubgroup p k)) ≤
        (sylowBurnsideMatrix p k (sylowBlockSubgroup p k)).maxTvDist
          (sylowBurnsideStatDist p k (sylowBlockSubgroup p k)) t := by
      rw [Matrix.maxTvDist_eq_sup']
      exact Finset.le_sup' (fun σ ↦ ProbabilityTheory.tvDistVec
        ((sylowBurnsideMatrix p k (sylowBlockSubgroup p k) ^ t) σ)
        (sylowBurnsideStatDist p k (sylowBlockSubgroup p k))) (Finset.mem_univ 1)
    linarith
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Worst-case total-variation error bound for any Sylow `p`-subgroup `P` of
`Equiv.Perm (Fin (p * k))`: for prime `p ≥ 11`, `k < p`, and `t ≥ 1`,
`|d(t) - (1 - (1 - (1 - 1/p)^t)^k)| ≤ 4 p^4 / (p - 1)! + t / (p - 2)!`. -/
theorem abs_maxTvDist_sylow_pow_sub_le [Fact p.Prime] (hp11 : 11 ≤ p) (hk : k < p)
    (P : Sylow p (Equiv.Perm (Fin (p * k)))) {t : ℕ} (ht : 1 ≤ t) :
    |(sylowBurnsideMatrix p k (P : Subgroup _)).maxTvDist
          (sylowBurnsideStatDist p k (P : Subgroup _)) t -
        (1 - (1 - (1 - 1 / (p : ℝ)) ^ t) ^ k)| ≤
      4 * (p : ℝ) ^ 4 / (Nat.factorial (p - 1) : ℝ) + (t : ℝ) / (Nat.factorial (p - 2) : ℝ) := by
  rw [maxTvDist_sylowBurnsideMatrix_sylow_eq p k hk P t]
  exact abs_maxTvDist_sylowBurnsideMatrix_pow_sub_le p k hp11 hk ht

end NonAsymptoticBounds

/-! ### 4. Submultiplicative boosting and concrete `p = 11` error witness -/

section SubmultiplicativityAndWitness

private lemma maxTvDist_eq_mixingDist {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    P.maxTvDist π t = ProbabilityTheory.mixingDist P π t := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.maxTvDist_eq_sup']
    exact Finset.sup'_le _ _ fun x _ ↦ ProbabilityTheory.tvDistVec_pow_le_mixingDist P π t x
  · refine (ProbabilityTheory.mixingDist_le_iff (P.maxTvDist_nonneg π t)).mpr fun x ↦ ?_
    rw [Matrix.maxTvDist_eq_sup']
    exact Finset.le_sup' (fun z ↦ ProbabilityTheory.tvDistVec ((P ^ t) z) π) (Finset.mem_univ x)

/-- Submultiplicative boosting for the Sylow--Burnside process (for any subgroup `H ≤ S_{pk}`):
`d(ℓ * t) ≤ (2 * d(t))^ℓ`. -/
theorem maxTvDist_sylow_mul_le_pow (p k : ℕ) (H : Subgroup (Equiv.Perm (Fin (p * k))))
    (ℓ t : ℕ) :
    (sylowBurnsideMatrix p k H).maxTvDist (sylowBurnsideStatDist p k H) (ℓ * t) ≤
      (2 * (sylowBurnsideMatrix p k H).maxTvDist (sylowBurnsideStatDist p k H) t) ^ ℓ := by
  let P := sylowBurnsideMatrix p k H
  let π := sylowBurnsideStatDist p k H
  have hP := isStochasticMatrix_sylowBurnsideMatrix p k H
  have hπ_prob := isProbDist_sylowBurnsideStatDist p k H
  have hπ_stat := isStationaryMeasure_sylowBurnsideMatrix p k H
  have hstat_sum : ∀ v, ∑ u, π u * P u v = π v := fun v ↦
    congrFun hπ_stat v
  rw [maxTvDist_eq_mixingDist, maxTvDist_eq_mixingDist]
  have h1 := ProbabilityTheory.mixingDist_le_pairwiseMixingDist
    hπ_prob.nonneg hπ_prob.sum_eq_one hstat_sum (ℓ * t)
  have h2 := ProbabilityTheory.pairwiseMixingDist_mul_le_pow hP.nonneg hP.row_sum ℓ t
  have h3 := pow_le_pow_left₀ (ProbabilityTheory.pairwiseMixingDist_nonneg P t)
    (ProbabilityTheory.pairwiseMixingDist_le_two_mul_mixingDist P π t) ℓ
  exact h1.trans (h2.trans h3)

/-- Exponential tail decay from `d(t₀) ≤ 1 / 4`: for all `t₀ t : ℕ`,
`d(t) ≤ (1 / 2) ^ (t / t₀)`. -/
theorem maxTvDist_sylow_le_half_pow_div (p k : ℕ) (H : Subgroup (Equiv.Perm (Fin (p * k))))
    {t₀ t : ℕ}
    (hd : (sylowBurnsideMatrix p k H).maxTvDist (sylowBurnsideStatDist p k H) t₀ ≤ 1 / 4) :
    (sylowBurnsideMatrix p k H).maxTvDist (sylowBurnsideStatDist p k H) t ≤
      (1 / 2 : ℝ) ^ (t / t₀) := by
  let P := sylowBurnsideMatrix p k H
  let π := sylowBurnsideStatDist p k H
  have hanti : Antitone (P.maxTvDist π) := Matrix.maxTvDist_antitone
    (isStochasticMatrix_sylowBurnsideMatrix p k H)
    (isStationaryMeasure_sylowBurnsideMatrix p k H)
  have hmul : (t / t₀) * t₀ ≤ t := Nat.div_mul_le_self t t₀
  calc P.maxTvDist π t
      ≤ P.maxTvDist π ((t / t₀) * t₀) := hanti hmul
    _ ≤ (2 * P.maxTvDist π t₀) ^ (t / t₀) := maxTvDist_sylow_mul_le_pow p k H (t / t₀) t₀
    _ ≤ (2 * (1 / 4 : ℝ)) ^ (t / t₀) :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) (P.maxTvDist_nonneg π t₀)) (by linarith) _
    _ = (1 / 2 : ℝ) ^ (t / t₀) := by norm_num

/-- Concrete `p = 11` error witness: `4 * 11^4 / 10! < 0.017`, `1 / 9! < 3e-6`, and for every
`t ≤ 1000` the total-variation error bound is strictly less than `0.02`. -/
theorem burnsideError_eleven_lt {t : ℕ} (ht : t ≤ 1000) :
    4 * (11 : ℝ) ^ 4 / (Nat.factorial 10 : ℝ) < 0.017 ∧
      1 / (Nat.factorial 9 : ℝ) < 3e-6 ∧
      4 * (11 : ℝ) ^ 4 / (Nat.factorial 10 : ℝ) + (t : ℝ) / (Nat.factorial 9 : ℝ) < 0.02 := by
  have h10 : Nat.factorial 10 = 3628800 := by decide
  have h9 : Nat.factorial 9 = 362880 := by decide
  have htR : (t : ℝ) ≤ 1000 := by exact_mod_cast ht
  rw [h10, h9]
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hdiv : (t : ℝ) / (362880 : ℝ) ≤ (1000 : ℝ) / (362880 : ℝ) := by gcongr
  linarith

end SubmultiplicativityAndWitness

end Papers.arxiv_2511_01058
