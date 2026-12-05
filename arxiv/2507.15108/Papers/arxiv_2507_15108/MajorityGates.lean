module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyang Sun, "Noise Quantification and
   Control in Circuits via Strong Data-Processing Inequalities", arXiv:2507.15108 (v1),
   https://arxiv.org/abs/2507.15108v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15108.Appendix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Section 3: Noise Control via Majority Gates

Formalization of Section 3 of Chenyang Sun, *Noise Quantification and Control in Circuits via
Strong Data-Processing Inequalities* (`arXiv:2507.15108v1`), under standard Lean axioms.

## Main declarations

- `majority3`, `majority3InputErr`, `majority3OutputErr`,
  `vonNeumann_three_majority_no_reduction`, `vonNeumann_three_majority_reduction_exists`.
- `majorityGate`, `majorityInputErr`, `majorityGateOutputErr`, `majorityInputMeasure`,
  `majorityGateMeasure`, `majorityGateMeasure_real_wrong_eq`, `hasDerivAt_majorityInputErr`,
  `deriv_majorityInputErr_half`, `strictMonoOn_majorityInputErr`,
  `strictConvexOn_majorityInputErr`, `majorityGate_inhomogeneous_input_err_le`,
  `majorityGate_inhomogeneous_output_err_le`.
- `majorityNoiseThreshold`, `general_vonNeumann_no_reduction`,
  `general_vonNeumann_no_reduction_prob`, `general_vonNeumann_reduction_exists`,
  `general_vonNeumann_reduction_exists_prob`, `majorityNoiseThreshold_lt_es_threshold`.
- `majorityInputErr_le_four_pow_mul`, `sufficientMajorityOrder`, `majorityGate_sufficient_order`,
  `exists_majority3_witness`, `exists_sufficientMajorityOrder_witness`.

## Source correspondence

Section 3 of `main.tex` (`arXiv:2507.15108v1`): `\label{thm: vN}`
(L640–L689, factoring `D_ε(p) = (1 - 2p) * ((1 - 2ε)p^2 - (1 - 2ε)p + ε)` in
`majority3OutputErr_sub_eq`), `\label{thm: generalvN}` (L694–L759), `\label{lem: thetabound}`
(L767–L796), and the unlabelled Theorem on sufficient order `n(ε, δ, p)` (L800–L814).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_15108

open Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval

/-! ### Subsection 3.1: Von Neumann's 3-Majority Gate -/
/-- Boolean 3-majority gate returning `true` iff at least two of the three inputs are `true`. -/
def majority3 (x y z : Bool) : Bool := (x && y) || (y && z) || (x && z)
/-- Definitional unfolding of `majority3`. -/
theorem majority3_def : majority3 = fun x y z : Bool ↦ (x && y) || (y && z) || (x && z) := by rfl
/-- Simp-friendly evaluation of `majority3`. -/
@[simp] theorem majority3_apply (x y z : Bool) :
    majority3 x y z = ((x && y) || (y && z) || (x && z)) := by rfl
/-- Fixing the third input of `majority3` to `true` realizes Boolean `OR`. -/
theorem majority3_or_right (x y : Bool) : majority3 x y true = (x || y) := by
  cases x <;> cases y <;> rfl
/-- Fixing the third input of `majority3` to `false` realizes Boolean `AND`. -/
theorem majority3_and_right (x y : Bool) : majority3 x y false = (x && y) := by
  cases x <;> cases y <;> rfl
/-- Negating all inputs of `majority3` negates its output. -/
theorem majority3_not (x y z : Bool) : majority3 (!x) (!y) (!z) = !majority3 x y z := by
  cases x <;> cases y <;> cases z <;> rfl

noncomputable section
/-- Probability `Θ(p) = 3p^2 - 2p^3` that at least two of three i.i.d. inputs err. -/
def majority3InputErr (p : ℝ) : ℝ := 3 * p ^ 2 - 2 * p ^ 3
/-- Definitional unfolding of `majority3InputErr`. -/
theorem majority3InputErr_def : majority3InputErr = fun p : ℝ ↦ 3 * p ^ 2 - 2 * p ^ 3 := by rfl
/-- Simp-friendly evaluation of `majority3InputErr`. -/
@[simp] theorem majority3InputErr_apply (p : ℝ) :
    majority3InputErr p = 3 * p ^ 2 - 2 * p ^ 3 := by rfl
/-- Overall error probability `f_ε(p) = ε + (1 - 2ε) * Θ(p)` of a noisy 3-majority gate. -/
def majority3OutputErr (ε p : ℝ) : ℝ := ε + (1 - 2 * ε) * majority3InputErr p
/-- Definitional unfolding of `majority3OutputErr`. -/
theorem majority3OutputErr_def :
    majority3OutputErr = fun ε p : ℝ ↦ ε + (1 - 2 * ε) * majority3InputErr p := by rfl
/-- Simp-friendly evaluation of `majority3OutputErr`. -/
@[simp] theorem majority3OutputErr_apply (ε p : ℝ) :
    majority3OutputErr ε p = ε + (1 - 2 * ε) * majority3InputErr p := by rfl
/-- Convex-combination form `Θ(p)(1 - ε) + (1 - Θ(p))ε` of `majority3OutputErr`. -/
theorem majority3OutputErr_eq_convex_comb (ε p : ℝ) : majority3OutputErr ε p =
    majority3InputErr p * (1 - ε) + (1 - majority3InputErr p) * ε := by simp; ring
/-- Exact factorization of `D_ε(p) = f_ε(p) - p` isolating the root at `p = 1 / 2`. -/
theorem majority3OutputErr_sub_eq (ε p : ℝ) : majority3OutputErr ε p - p =
    (1 - 2 * p) * ((1 - 2 * ε) * p ^ 2 - (1 - 2 * ε) * p + ε) := by simp; ring
/-- **Von Neumann's 3-majority threshold (`\label{thm: vN}`, `1 / 6 ≤ ε ≤ 1 / 2`)**. -/
theorem vonNeumann_three_majority_no_reduction_of_le_half {ε p : ℝ} (hε : 1 / 6 ≤ ε)
    (hε' : ε ≤ 1 / 2) (hp : p < 1 / 2) : ¬ majority3OutputErr ε p < p := by
  have hquad : 0 ≤ (1 - 2 * ε) * p ^ 2 - (1 - 2 * ε) * p + ε := by
    rw [show (1 - 2 * ε) * p ^ 2 - (1 - 2 * ε) * p + ε =
        (1 - 2 * ε) * (p - 1 / 2) ^ 2 + (6 * ε - 1) / 4 by ring]
    nlinarith [sq_nonneg (p - 1 / 2)]
  linarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * p) hquad, majority3OutputErr_sub_eq ε p]
/-- **Von Neumann's 3-majority threshold**: for `ε ≥ 1 / 6` and
`p ∈ [0, 1 / 2)`, triplication cannot reduce noise. -/
theorem vonNeumann_three_majority_no_reduction {ε p : ℝ} (hε : 1 / 6 ≤ ε) (hp0 : 0 ≤ p)
    (hp : p < 1 / 2) : ¬ majority3OutputErr ε p < p := by
  rcases le_or_gt ε (1 / 2) with hε' | hε'
  · exact vonNeumann_three_majority_no_reduction_of_le_half hε hε' hp
  · have hquad : 0 ≤ (1 - 2 * ε) * p ^ 2 - (1 - 2 * ε) * p + ε := by
      rw [show (1 - 2 * ε) * p ^ 2 - (1 - 2 * ε) * p + ε =
        (1 - 2 * ε) * (p * (p - 1)) + ε by ring]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hp0 (by linarith : p - 1 ≤ 0)]
    linarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * p) hquad, majority3OutputErr_sub_eq ε p]
/-- Below `1 / 6`, some `p ∈ (0, 1 / 2)` achieves `f_ε(p) < p`. -/
theorem vonNeumann_three_majority_reduction_exists {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 6) :
    ∃ p : ℝ, 0 < p ∧ p < 1 / 2 ∧ majority3OutputErr ε p < p := by
  refine ⟨(1 + 6 * ε) / 4, by linarith, by linarith, ?_⟩
  have hdiff : majority3OutputErr ε ((1 + 6 * ε) / 4) - (1 + 6 * ε) / 4 =
      (1 - 6 * ε) ^ 2 / 32 * ((1 - 2 * ε) * (1 - 6 * ε) - 4) := by simp; ring
  have h1 : 0 < 1 - 6 * ε := by linarith
  nlinarith [show 0 < (1 - 6 * ε) ^ 2 / 32 by positivity,
    show (1 - 2 * ε) * (1 - 6 * ε) ≤ 1 by nlinarith]

/-! ### Subsection 3.2: Higher-Order `(2n + 1)`-Majority Gates & Probabilistic Realization -/
/-- `(2n + 1)`-majority gate returning `true` iff at least `n + 1` inputs are `true`. -/
def majorityGate (n : ℕ) (x : Fin (2 * n + 1) → Bool) : Bool :=
  decide (n + 1 ≤ Finset.card (Finset.univ.filter fun i ↦ x i = true))
/-- Definitional unfolding of `majorityGate`. -/
theorem majorityGate_def : majorityGate = fun (n : ℕ) (x : Fin (2 * n + 1) → Bool) ↦
    decide (n + 1 ≤ Finset.card (Finset.univ.filter fun i ↦ x i = true)) := by rfl
/-- Simp-friendly evaluation of `majorityGate`. -/
@[simp] theorem majorityGate_apply (n : ℕ) (x : Fin (2 * n + 1) → Bool) : majorityGate n x =
    decide (n + 1 ≤ Finset.card (Finset.univ.filter fun i ↦ x i = true)) := by rfl
/-- Negating all `2n + 1` inputs of `majorityGate` negates the output. -/
theorem majorityGate_not (n : ℕ) (x : Fin (2 * n + 1) → Bool) :
    majorityGate n (fun i ↦ !(x i)) = !(majorityGate n x) := by
  rw [majorityGate_apply, majorityGate_apply,
    show (Finset.univ.filter fun i : Fin (2 * n + 1) ↦ (!x i) = true) =
      (Finset.univ.filter fun i : Fin (2 * n + 1) ↦ x i = true)ᶜ from by
      ext i; cases x i <;> simp, Finset.card_compl, Fintype.card_fin]
  cases h : decide (n + 1 ≤ (Finset.univ.filter fun i ↦ x i = true).card) <;>
    simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_le, Bool.not_false,
      Bool.not_true] at h ⊢ <;> omega
/-- `majorityGate 1` specializes to `majority3`. -/
theorem majorityGate_one (x : Fin 3 → Bool) : majorityGate 1 x = majority3 (x 0) (x 1) (x 2) := by
  rw [show x = ![x 0, x 1, x 2] from by ext i; fin_cases i <;> rfl,
    majorityGate_apply, majority3_apply]; cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
/-- `majorityGate 0` is the single-wire identity gate. -/
theorem majorityGate_zero (x : Fin 1 → Bool) : majorityGate 0 x = x 0 := by
  rw [show x = ![x 0] from by ext i; fin_cases i; rfl, majorityGate_apply]; cases x 0 <;> decide

/-- Tail probability `Θ_n(p) = ∑_{k=n+1}^{2n+1} C(2n+1, k) p^k (1-p)^{2n+1-k}`. -/
def majorityInputErr (n : ℕ) (p : ℝ) : ℝ := ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1),
  ((2 * n + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (2 * n + 1 - k)
/-- Definitional unfolding of `majorityInputErr`. -/
theorem majorityInputErr_def : majorityInputErr = fun (n : ℕ) (p : ℝ) ↦
    ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1),
      ((2 * n + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (2 * n + 1 - k) := by rfl
/-- Simp-friendly evaluation of `majorityInputErr`. -/
@[simp] theorem majorityInputErr_apply (n : ℕ) (p : ℝ) : majorityInputErr n p =
    ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1),
      ((2 * n + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (2 * n + 1 - k) := by rfl
/-- Base case `Θ_0(p) = p`. -/
theorem majorityInputErr_zero (p : ℝ) : majorityInputErr 0 p = p := by simp
/-- Specialization `Θ_1(p) = Θ(p)` recovering the 3-majority input error polynomial. -/
theorem majorityInputErr_one_eq_majority3InputErr (p : ℝ) :
    majorityInputErr 1 p = majority3InputErr p := by
  rw [majorityInputErr_apply, majority3InputErr_apply]
  norm_num [show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide, Nat.choose]; ring
/-- Symmetry identity `Θ_n(p) + Θ_n(1 - p) = 1`. -/
theorem majorityInputErr_add_compl (n : ℕ) (p : ℝ) :
    majorityInputErr n p + majorityInputErr n (1 - p) = 1 := by
  have hbij : majorityInputErr n (1 - p) = ∑ j ∈ Finset.range (n + 1),
      ((2 * n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (2 * n + 1 - j) := by
    rw [majorityInputErr_apply]
    refine Finset.sum_bij (fun k _ ↦ 2 * n + 1 - k)
      (fun k hk ↦ Finset.mem_range.2 (by rw [Finset.mem_Icc] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨2 * n + 1 - j, Finset.mem_Icc.2
        (by rw [Finset.mem_range] at hj; omega), by rw [Finset.mem_range] at hj; omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [Nat.choose_symm hk.2,
          show 2 * n + 1 - (2 * n + 1 - k) = k by omega, show 1 - (1 - p) = p by ring]; ring)
  have hdisj : Disjoint (Finset.range (n + 1)) (Finset.Icc (n + 1) (2 * n + 1)) :=
    Finset.disjoint_left.2 fun k hk1 hk2 ↦ by
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2; omega
  have hunion :
      Finset.range (n + 1) ∪ Finset.Icc (n + 1) (2 * n + 1) = Finset.range (2 * n + 2) := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  rw [hbij, majorityInputErr_apply, add_comm, ← Finset.sum_union hdisj, hunion,
    show 2 * n + 2 = 2 * n + 1 + 1 by omega]
  have hbin := add_pow p (1 - p) (2 * n + 1); rw [add_sub_cancel, one_pow] at hbin
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans hbin.symm
/-- Midpoint value `Θ_n(1 / 2) = 1 / 2`. -/
theorem majorityInputErr_half (n : ℕ) : majorityInputErr n (1 / 2) = 1 / 2 := by
  have h := majorityInputErr_add_compl n (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h; linarith
/-- Nonnegativity of `Θ_n(p)` for `p ∈ [0, 1]`. -/
theorem majorityInputErr_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ majorityInputErr n p := by
  rw [majorityInputErr_apply]; exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
      (pow_nonneg (sub_nonneg.2 hp1) _)
/-- Upper bound `Θ_n(p) ≤ 1` for `p ∈ [0, 1]`. -/
theorem majorityInputErr_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    majorityInputErr n p ≤ 1 := by
  linarith [majorityInputErr_add_compl n p,
    majorityInputErr_nonneg (n := n) (p := 1 - p) (by linarith) (by linarith)]

/-- Overall error probability `ε + (1 - 2ε) * Θ_n(p)` of a noisy `(2n + 1)`-majority gate. -/
def majorityGateOutputErr (n : ℕ) (ε p : ℝ) : ℝ := ε + (1 - 2 * ε) * majorityInputErr n p
/-- Definitional unfolding of `majorityGateOutputErr`. -/
theorem majorityGateOutputErr_def : majorityGateOutputErr =
    fun (n : ℕ) (ε p : ℝ) ↦ ε + (1 - 2 * ε) * majorityInputErr n p := by rfl
/-- Simp-friendly evaluation of `majorityGateOutputErr`. -/
@[simp] theorem majorityGateOutputErr_apply (n : ℕ) (ε p : ℝ) :
    majorityGateOutputErr n ε p = ε + (1 - 2 * ε) * majorityInputErr n p := by rfl
/-- Specialization `majorityGateOutputErr 1 ε p = majority3OutputErr ε p`. -/
theorem majorityGateOutputErr_one_eq_majority3OutputErr (ε p : ℝ) :
    majorityGateOutputErr 1 ε p = majority3OutputErr ε p := by
  rw [majorityGateOutputErr_apply, majorityInputErr_one_eq_majority3InputErr,
    majority3OutputErr_apply]
/-- Convex-combination form `Θ_n(p)(1 - ε) + (1 - Θ_n(p))ε` of `majorityGateOutputErr`. -/
theorem majorityGateOutputErr_eq_convex_comb (n : ℕ) (ε p : ℝ) : majorityGateOutputErr n ε p =
    majorityInputErr n p * (1 - ε) + (1 - majorityInputErr n p) * ε := by
  rw [majorityGateOutputErr_apply]; ring

/-- Product probability measure on `Fin (2 * n + 1) → Bool` with i.i.d. `Ber(true, false, p)`. -/
def majorityInputMeasure (n : ℕ) (p : unitInterval) : Measure (Fin (2 * n + 1) → Bool) :=
  Measure.pi fun _ ↦ Ber(true, false, p)
/-- Definitional unfolding of `majorityInputMeasure`. -/
theorem majorityInputMeasure_def : majorityInputMeasure = fun (n : ℕ) (p : unitInterval) ↦
    Measure.pi fun _ : Fin (2 * n + 1) ↦ Ber(true, false, p) := by rfl
/-- Simp-friendly evaluation of `majorityInputMeasure`. -/
@[simp] theorem majorityInputMeasure_apply (n : ℕ) (p : unitInterval) :
    majorityInputMeasure n p = Measure.pi fun _ ↦ Ber(true, false, p) := by rfl

/-- Joint measure on `(Fin (2 * n + 1) → Bool) × Bool` for wire errors and gate flip. -/
def majorityGateMeasure (n : ℕ) (p ε : unitInterval) :
    Measure ((Fin (2 * n + 1) → Bool) × Bool) :=
  (majorityInputMeasure n p).prod Ber(true, false, ε)
/-- Definitional unfolding of `majorityGateMeasure`. -/
theorem majorityGateMeasure_def : majorityGateMeasure = fun (n : ℕ) (p ε : unitInterval) ↦
    (majorityInputMeasure n p).prod Ber(true, false, ε) := by rfl
/-- Simp-friendly evaluation of `majorityGateMeasure`. -/
@[simp] theorem majorityGateMeasure_apply (n : ℕ) (p ε : unitInterval) :
    majorityGateMeasure n p ε = (majorityInputMeasure n p).prod Ber(true, false, ε) := by rfl
private lemma isProbabilityMeasure_majorityInputMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (majorityInputMeasure n p) := by
  rw [majorityInputMeasure_apply]; infer_instance

/-- Tail mass of `Bin(2n + 1, p)` on `{k | n + 1 ≤ k}` equals `majorityInputErr n p`. -/
theorem binomial_real_ge_eq_majorityInputErr (n : ℕ) (p : unitInterval) :
    (ProbabilityTheory.binomial (2 * n + 1) p).real {k : ℕ | n + 1 ≤ k} =
      majorityInputErr n p := by
  have hae : ∀ᵐ k ∂(ProbabilityTheory.binomial (2 * n + 1) p), k ≤ 2 * n + 1 :=
    ProbabilityTheory.ae_le_of_hasLaw_binomial (HasLaw.id (μ := _))
  have hset : {k : ℕ | n + 1 ≤ k} =ᵐ[ProbabilityTheory.binomial (2 * n + 1) p]
      (⋃ k ∈ Finset.Icc (n + 1) (2 * n + 1), ({k} : Set ℕ)) := by
    filter_upwards [hae] with k hk
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_singleton_iff, exists_prop]
    exact ⟨fun h ↦ ⟨k, ⟨h, hk⟩, rfl⟩, fun ⟨_, hm, hmk⟩ ↦ hmk ▸ hm.1⟩
  rw [measureReal_congr hset, measureReal_biUnion_finset
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun k _ ↦ measurableSet_singleton k),
    majorityInputErr_apply]
  exact Finset.sum_congr rfl fun k _ ↦ ProbabilityTheory.binomial_real_singleton _ k p

/-- Under `majorityInputMeasure n p`, the noiseless `(2n + 1)`-majority gate errs with
probability `majorityInputErr n p`. -/
theorem majorityInputMeasure_real_wrong_eq (n : ℕ) (p : unitInterval) :
    (majorityInputMeasure n p).real {x | majorityGate n x = true} = majorityInputErr n p := by
  have := isProbabilityMeasure_majorityInputMeasure n p
  let μ := majorityInputMeasure n p
  have hμ : μ = Measure.pi fun _ ↦ Ber(true, false, p) := majorityInputMeasure_apply n p
  have hindep :
      iIndepFun (fun (i : Fin (2 * n + 1)) (x : Fin (2 * n + 1) → Bool) ↦ (x i).toNat) μ :=
    (hμ ▸ iIndepFun_pi (μ := fun _ : Fin (2 * n + 1) ↦ Ber(true, false, p))
      fun _ ↦ aemeasurable_id).comp (fun _ ↦ Bool.toNat) fun _ ↦ measurable_of_finite _
  have hcoord : ∀ i : Fin (2 * n + 1),
      HasLaw (fun x : Fin (2 * n + 1) → Bool ↦ (x i).toNat) Ber((1 : ℕ), 0, p) μ := fun i ↦
    HasLaw.comp ⟨(measurable_of_finite Bool.toNat).aemeasurable,
        ProbabilityTheory.map_bernoulliMeasure true false Bool.toNat p⟩
      (hμ ▸ (measurePreserving_eval (fun _ : Fin (2 * n + 1) ↦ Ber(true, false, p)) i).hasLaw)
  have hsum : HasLaw (fun x : Fin (2 * n + 1) → Bool ↦ ∑ i, (x i).toNat)
      (ProbabilityTheory.binomial (2 * n + 1) p) μ := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hcoord
  have hcard (x : Fin (2 * n + 1) → Bool) :
      ∑ i, (x i).toNat = (Finset.univ.filter fun i ↦ x i = true).card :=
    (Finset.sum_congr rfl fun i _ ↦ by cases x i <;> rfl).trans (Finset.card_filter _ _).symm
  rw [show {x : Fin (2 * n + 1) → Bool | majorityGate n x = true} =
      {x : Fin (2 * n + 1) → Bool | n + 1 ≤ ∑ i, (x i).toNat} from by
        ext x; simp only [Set.mem_ofPred_eq, majorityGate_apply, decide_eq_true_eq, hcard],
    hsum.measureReal_eq (p := fun k : ℕ ↦ n + 1 ≤ k) MeasurableSet.of_discrete,
    binomial_real_ge_eq_majorityInputErr]
private lemma wrong_event_eq_union (n : ℕ) (b : Bool) :
    {ω : (Fin (2 * n + 1) → Bool) × Bool |
        xor (majorityGate n fun i ↦ xor (ω.1 i) b) ω.2 ≠ b} =
      ({x : Fin (2 * n + 1) → Bool | majorityGate n x = true} ×ˢ ({false} : Set Bool)) ∪
        ({x : Fin (2 * n + 1) → Bool | majorityGate n x = false} ×ˢ ({true} : Set Bool)) := by
  ext ⟨x, g⟩; cases b <;>
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      Bool.xor_false, Bool.xor_true, ne_eq, majorityGate_not] <;>
    cases majorityGate n x <;> cases g <;> decide
private lemma pi_bernoulli_measureReal_wrong_prod (n : ℕ)
    (μin : Measure (Fin (2 * n + 1) → Bool)) [IsProbabilityMeasure μin]
    (ε : unitInterval) (b : Bool) : (μin.prod Ber(true, false, ε)).real
        {ω : (Fin (2 * n + 1) → Bool) × Bool |
          xor (majorityGate n fun i ↦ xor (ω.1 i) b) ω.2 ≠ b} =
      ε + (1 - 2 * ε) * μin.real {x | majorityGate n x = true} := by
  have hdisj : Disjoint
      ({x : Fin (2 * n + 1) → Bool | majorityGate n x = true} ×ˢ ({false} : Set Bool))
      ({x : Fin (2 * n + 1) → Bool | majorityGate n x = false} ×ˢ ({true} : Set Bool)) := by
    rw [Set.disjoint_left]; intro ⟨_, _⟩ h1 h2; exact Bool.false_ne_true (h1.2.symm.trans h2.2)
  have hcompl : μin.real {x | majorityGate n x = false} =
      1 - μin.real {x | majorityGate n x = true} := by
    rw [show {x : Fin (2 * n + 1) → Bool | majorityGate n x = false} =
        ({x : Fin (2 * n + 1) → Bool | majorityGate n x = true})ᶜ from by
      ext x; cases majorityGate n x <;> simp, measureReal_compl MeasurableSet.of_discrete]; simp
  rw [wrong_event_eq_union,
    measureReal_union hdisj ((MeasurableSet.of_discrete).prod (measurableSet_singleton true)),
    measureReal_def, measureReal_def, Measure.prod_prod, Measure.prod_prod,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← measureReal_def, ← measureReal_def,
    bernoulliMeasure_real_apply_of_notMem_of_mem ε (measurableSet_singleton false)
      Bool.false_ne_true.symm rfl,
    bernoulliMeasure_real_apply_of_mem_of_notMem ε (measurableSet_singleton true)
      rfl Bool.false_ne_true, hcompl]; ring
/-- **Probabilistic realization of `majorityGateOutputErr`**: for any intended bit `b`, the noisy
`(2n + 1)`-majority gate under `majorityGateMeasure n p ε` errs with probability
`majorityGateOutputErr n ε p`. -/
theorem majorityGateMeasure_real_wrong_eq (n : ℕ) (p ε : unitInterval) (b : Bool) :
    (majorityGateMeasure n p ε).real
        {ω | xor (majorityGate n fun i ↦ xor (ω.1 i) b) ω.2 ≠ b} =
      majorityGateOutputErr n ε p := by
  have := isProbabilityMeasure_majorityInputMeasure n p
  rw [majorityGateMeasure_apply,
    pi_bernoulli_measureReal_wrong_prod n (majorityInputMeasure n p) ε b,
    majorityInputMeasure_real_wrong_eq, majorityGateOutputErr_apply]
/-- Probabilistic realization of `majorityGateOutputErr` for real `p, ε ∈ [0, 1]`. -/
theorem majorityGateMeasure_real_wrong_eq_of_mem_Icc (n : ℕ) {p ε : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (b : Bool) :
    (majorityGateMeasure n ⟨p, hp0, hp1⟩ ⟨ε, hε0, hε1⟩).real
        {ω | xor (majorityGate n fun i ↦ xor (ω.1 i) b) ω.2 ≠ b} = majorityGateOutputErr n ε p :=
  majorityGateMeasure_real_wrong_eq n ⟨p, hp0, hp1⟩ ⟨ε, hε0, hε1⟩ b

/-! #### Derivative, Monotonicity, and Convexity of `Θ_n(p)` -/
private noncomputable def binomTerm (n k : ℕ) (p : ℝ) : ℝ :=
  ((2 * n + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (2 * n + 1 - k)
private noncomputable def telescopingTerm (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 2 * n + 1 then
    (2 * n + 1 : ℝ) * ((2 * n).choose (k - 1) : ℝ) * p ^ (k - 1) * (1 - p) ^ (2 * n + 1 - k)
  else 0
private lemma mul_choose_eq_choose_mul (n k : ℕ) (hk1 : 1 ≤ k) :
    (2 * n + 1) * (2 * n).choose (k - 1) = (2 * n + 1).choose k * k := by
  rcases k with _ | m <;> [omega; rw [Nat.succ_sub_one, Nat.add_one_mul_choose_eq]]
private lemma mul_choose_symm_eq_choose_sub (n k : ℕ) (hk : k ≤ 2 * n) :
    (2 * n + 1) * (2 * n).choose k = (2 * n + 1).choose k * (2 * n + 1 - k) := by
  have hm : 2 * n + 1 - k = (2 * n - k) + 1 := by omega
  rw [← Nat.choose_symm hk, show (2 * n + 1).choose k = (2 * n + 1).choose ((2 * n - k) + 1) from
    hm ▸ (Nat.choose_symm (by omega : k ≤ 2 * n + 1)).symm, hm, Nat.add_one_mul_choose_eq]
private lemma sum_Ico_telescoping (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega)]; ring
private lemma hasDerivAt_binomTerm (n k : ℕ) (p : ℝ) :
    HasDerivAt (binomTerm n k) (((2 * n + 1).choose k : ℝ) *
      ((k : ℝ) * p ^ (k - 1) * (1 - p) ^ (2 * n + 1 - k) -
        ((2 * n + 1 - k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (2 * n + 1 - k - 1))) p := by
  have hp := (hasDerivAt_pow k p).const_mul ((2 * n + 1).choose k : ℝ)
  have hq := (hasDerivAt_pow (2 * n + 1 - k) (1 - p)).comp p
    (by simpa using (hasDerivAt_id p).const_sub 1)
  exact ((hp.mul hq).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by dsimp; ring)
private lemma majorityInputErr_eq_sum_binomTerm (n : ℕ) :
    majorityInputErr n = ∑ k ∈ Finset.Icc (n + 1) (2 * n + 1), binomTerm n k := by
  ext t; simp [majorityInputErr_apply, binomTerm]
/-- Telescoping derivative of `Θ_n`: `Θ_n'(p) = (2n + 1) C(2n, n) p^n (1 - p)^n`. -/
theorem hasDerivAt_majorityInputErr (n : ℕ) (p : ℝ) : HasDerivAt (majorityInputErr n)
    ((2 * n + 1 : ℝ) * ((2 * n).choose n : ℝ) * p ^ n * (1 - p) ^ n) p := by
  have hterm : ∀ k ∈ Finset.Icc (n + 1) (2 * n + 1),
      HasDerivAt (binomTerm n k) (telescopingTerm n p k - telescopingTerm n p (k + 1)) p := by
    intro k hk; rw [Finset.mem_Icc] at hk; refine (hasDerivAt_binomTerm n k p).congr_deriv ?_
    rcases eq_or_lt_of_le hk.2 with rfl | hk_lt
    · simp only [telescopingTerm, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
        Nat.cast_zero, zero_mul, sub_zero, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one,
        show ¬ (2 * n + 1 + 1 ≤ 2 * n + 1) by omega]; push_cast; ring
    · have hc1 : (2 * n + 1 : ℝ) * (2 * n).choose (k - 1) = (2 * n + 1).choose k * k := by
        exact_mod_cast mul_choose_eq_choose_mul n k (by omega)
      have hc2 :
          (2 * n + 1 : ℝ) * (2 * n).choose k = (2 * n + 1).choose k * (2 * n + 1 - k : ℕ) := by
        exact_mod_cast mul_choose_symm_eq_choose_sub n k (by omega)
      simp only [telescopingTerm, hk.2, show k + 1 ≤ 2 * n + 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel, show 2 * n + 1 - k - 1 = 2 * n + 1 - (k + 1) by omega]
      linear_combination -(p ^ (k - 1) * (1 - p) ^ (2 * n + 1 - k)) * hc1 +
        (p ^ k * (1 - p) ^ (2 * n + 1 - (k + 1))) * hc2
  refine ((majorityInputErr_eq_sum_binomTerm n) ▸ HasDerivAt.sum hterm).congr_deriv ?_
  rw [← Finset.Ico_succ_right_eq_Icc, show Order.succ (2 * n + 1) = 2 * n + 2 from rfl,
    sum_Ico_telescoping _ (n + 1) (2 * n + 2) (by omega)]
  simp only [telescopingTerm, show n + 1 ≤ 2 * n + 1 by omega,
    show ¬ (2 * n + 2 ≤ 2 * n + 1) by omega, ↓reduceIte, Nat.add_sub_cancel,
    show 2 * n + 1 - (n + 1) = n by omega, sub_zero]
/-- Derivative function of `majorityInputErr n` at any real `p`. -/
theorem deriv_majorityInputErr (n : ℕ) (p : ℝ) : deriv (majorityInputErr n) p =
    (2 * n + 1 : ℝ) * ((2 * n).choose n : ℝ) * p ^ n * (1 - p) ^ n :=
  (hasDerivAt_majorityInputErr n p).deriv
/-- Slope at `p = 1 / 2` via `Appendix.binomial_weighted_tail_sum` (L734–743):
`HasDerivAt (majorityInputErr n) (majoritySlopeCoeff n) (1 / 2)`. -/
theorem hasDerivAt_majorityInputErr_half (n : ℕ) :
    HasDerivAt (majorityInputErr n) (majoritySlopeCoeff n) (1 / 2) := by
  have hterm : ∀ k ∈ Finset.Icc (n + 1) (2 * n + 1), HasDerivAt (binomTerm n k)
      ((2⁻¹ : ℝ) ^ (2 * n) * (((2 * n + 1).choose k : ℝ) * (2 * (k : ℝ) - 2 * n - 1)))
      (1 / 2) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    refine (hasDerivAt_binomTerm n k (1 / 2)).congr_deriv ?_
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
    rcases eq_or_lt_of_le hk.2 with rfl | hk_lt
    · simp only [Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, zero_mul, sub_zero,
        Nat.add_sub_cancel]; push_cast; ring
    · have hp1 : (2⁻¹ : ℝ) ^ (k - 1) * (2⁻¹ : ℝ) ^ (2 * n + 1 - k) = (2⁻¹ : ℝ) ^ (2 * n) := by
        rw [← pow_add, show (k - 1) + (2 * n + 1 - k) = 2 * n by omega]
      have hp2 : (2⁻¹ : ℝ) ^ k * (2⁻¹ : ℝ) ^ (2 * n + 1 - k - 1) = (2⁻¹ : ℝ) ^ (2 * n) := by
        rw [← pow_add, show k + (2 * n + 1 - k - 1) = 2 * n by omega]
      rw [show ((2 * n + 1 - k : ℕ) : ℝ) = 2 * (n : ℝ) + 1 - k by
        rw [Nat.cast_sub hk.2]; push_cast; ring, mul_assoc (k : ℝ), hp1,
        mul_assoc (2 * (n : ℝ) + 1 - k), hp2]; ring
  have hsum := (majorityInputErr_eq_sum_binomTerm n) ▸ HasDerivAt.sum hterm
  rwa [← Finset.mul_sum, binomial_weighted_tail_sum, ← mul_assoc, ← majoritySlopeCoeff_apply]
    at hsum
/-- Derivative of `majorityInputErr n` at `1 / 2` equals `majoritySlopeCoeff n`. -/
theorem deriv_majorityInputErr_half (n : ℕ) :
    deriv (majorityInputErr n) (1 / 2) = majoritySlopeCoeff n :=
  (hasDerivAt_majorityInputErr_half n).deriv
/-- `Θ_n` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_majorityInputErr (n : ℕ) :
    StrictMonoOn (majorityInputErr n) (Set.Icc 0 1) := by
  have hc : Continuous (majorityInputErr n) :=
    continuous_iff_continuousAt.2 fun p ↦ (hasDerivAt_majorityInputErr n p).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.continuousOn fun p hp ↦ ?_
  rw [interior_Icc] at hp; rw [deriv_majorityInputErr]
  have h1p : 0 < 1 - p := by linarith [hp.2]
  have hcb : (0 : ℝ) < (2 * n).choose n := Nat.cast_pos.2 (Nat.centralBinom_pos n)
  have hp0 : 0 < p := hp.1
  positivity
/-- For every `n ≥ 1`, `Θ_n` is strictly convex on `[0, 1 / 2]`. -/
theorem strictConvexOn_majorityInputErr {n : ℕ} (hn : 1 ≤ n) :
    StrictConvexOn ℝ (Set.Icc 0 (1 / 2)) (majorityInputErr n) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 (1 / 2))
    (fun p _ ↦ (hasDerivAt_majorityInputErr n p).continuousAt.continuousWithinAt)
    fun x hx y hy hxy ↦ ?_
  rw [interior_Icc] at hx hy; rw [deriv_majorityInputErr, deriv_majorityInputErr]
  have hcb : (0 : ℝ) < (2 * n).choose n := Nat.cast_pos.2 (Nat.centralBinom_pos n)
  have hpow := pow_lt_pow_left₀ (by nlinarith [hx.2, hy.2] : x * (1 - x) < y * (1 - y))
    (mul_nonneg hx.1.le (by linarith [hx.2])) (by omega : n ≠ 0)
  rw [mul_pow, mul_pow] at hpow
  nlinarith [show (0 : ℝ) < (2 * n + 1 : ℝ) * (2 * n).choose n by positivity]

/-! #### Componentwise Monotonicity for Inhomogeneous Wire/Gate Noise (L662) -/
private noncomputable def bernoulliPiProb {m : ℕ} (p : Fin m → ℝ) (A : (Fin m → Bool) → Bool) :
    ℝ := ∑ x : Fin m → Bool,
  if A x = true then ∏ i : Fin m, (if x i = true then p i else 1 - p i) else 0
private lemma bernoulliPiProb_eq_measureReal {m : ℕ} (p : Fin m → unitInterval)
    (A : (Fin m → Bool) → Bool) :
    (Measure.pi fun i ↦ Ber(true, false, p i)).real {x | A x = true} =
      bernoulliPiProb (fun i ↦ (p i : ℝ)) A := by
  have hS : {x : Fin m → Bool | A x = true} =
      ⋃ x ∈ Finset.univ.filter (fun x ↦ A x = true), ({x} : Set (Fin m → Bool)) := by ext x; simp
  rw [hS, measureReal_biUnion_finset
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun x _ ↦ measurableSet_singleton x),
    bernoulliPiProb, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hx
  · rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hb : x i
    · exact bernoulliMeasure_real_apply_of_notMem_of_mem (p i) (measurableSet_singleton false)
        Bool.false_ne_true.symm rfl
    · exact bernoulliMeasure_real_apply_of_mem_of_notMem (p i) (measurableSet_singleton true)
        rfl Bool.false_ne_true
  · rfl
private def boolCons {m : ℕ} (b : Bool) (y : Fin m → Bool) : Fin (m + 1) → Bool :=
  Fin.cons (α := fun _ ↦ Bool) b y
private lemma bernoulliPiProb_succ {m : ℕ} (p : Fin (m + 1) → ℝ)
    (A : (Fin (m + 1) → Bool) → Bool) : bernoulliPiProb p A =
      p 0 * bernoulliPiProb (fun j ↦ p j.succ) (fun y ↦ A (boolCons true y)) +
        (1 - p 0) * bernoulliPiProb (fun j ↦ p j.succ) (fun y ↦ A (boolCons false y)) := by
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    ⟨fun ⟨b, y⟩ ↦ boolCons b y, fun x ↦ ⟨x 0, fun j ↦ x j.succ⟩,
      fun ⟨_, _⟩ ↦ rfl, fun x ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i⟩
  let g : Bool × (Fin m → Bool) → ℝ := fun ⟨b, y⟩ ↦ if A (boolCons b y) = true then
    (if b = true then p 0 else 1 - p 0) *
      ∏ j : Fin m, (if y j = true then p j.succ else 1 - p j.succ) else 0
  have hsum : bernoulliPiProb p A = ∑ z : Bool × (Fin m → Bool), g z := by
    rw [bernoulliPiProb]; refine (Fintype.sum_equiv e g _ fun ⟨b, y⟩ ↦ ?_).symm
    have hprod : (∏ i : Fin (m + 1), if boolCons b y i = true then p i else 1 - p i) =
        (if b = true then p 0 else 1 - p 0) *
          ∏ j : Fin m, (if y j = true then p j.succ else 1 - p j.succ) := by
      rw [Fin.prod_univ_succ]; simp only [boolCons, Fin.cons_zero, Fin.cons_succ]
    change g (b, y) = if A (boolCons b y) = true then
      ∏ i : Fin (m + 1), (if boolCons b y i = true then p i else 1 - p i) else 0
    dsimp only [g]; rw [hprod]
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool, bernoulliPiProb, bernoulliPiProb,
    Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun y _ ↦ ?_ <;> [dsimp only [g]; dsimp only [g]] <;>
    [cases A (boolCons true y); cases A (boolCons false y)] <;> simp
private lemma bernoulliPiProb_mono_pred {m : ℕ} (p : Fin m → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {A B : (Fin m → Bool) → Bool} (hAB : ∀ x, A x = true → B x = true) :
    bernoulliPiProb p A ≤ bernoulliPiProb p B := by
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hprod : 0 ≤ ∏ i : Fin m, (if x i = true then p i else 1 - p i) :=
    Finset.prod_nonneg fun i _ ↦ by cases x i <;> simp [hp0 i, sub_nonneg.mpr (hp1 i)]
  cases hA : A x <;> cases hB : B x <;>
    [exact le_rfl; simpa [hA, hB] using hprod;
     exact absurd (hAB x hA) (by simp [hB]); exact le_rfl]
private lemma bernoulliPiProb_mono_prob {m : ℕ} :
    ∀ {p q : Fin m → ℝ}, (∀ i, 0 ≤ p i) → (∀ i, q i ≤ 1) → (∀ i, p i ≤ q i) →
      ∀ {A : (Fin m → Bool) → Bool},
      (∀ x y : Fin m → Bool, (∀ i, x i ≤ y i) → A x = true → A y = true) →
      bernoulliPiProb p A ≤ bernoulliPiProb q A := by
  induction m with
  | zero => intro p q _ _ _ A _; simp [bernoulliPiProb]
  | succ m ih =>
    intro p q hp0 hq1 hpq A hA; rw [bernoulliPiProb_succ, bernoulliPiProb_succ]
    have hT := ih (fun j ↦ hp0 j.succ) (fun j ↦ hq1 j.succ) (fun j ↦ hpq j.succ)
      (fun y z hyz ↦ hA (boolCons true y) (boolCons true z) (Fin.cases le_rfl hyz))
    have hF := ih (fun j ↦ hp0 j.succ) (fun j ↦ hq1 j.succ) (fun j ↦ hpq j.succ)
      (fun y z hyz ↦ hA (boolCons false y) (boolCons false z) (Fin.cases le_rfl hyz))
    have hFT := bernoulliPiProb_mono_pred (fun j ↦ q j.succ)
      (fun j ↦ (hp0 j.succ).trans (hpq j.succ)) (fun j ↦ hq1 j.succ) fun y ↦
        hA (boolCons false y) (boolCons true y) (Fin.cases (Bool.false_le true) fun _ ↦ le_rfl)
    nlinarith [hp0 0, sub_nonneg.mpr ((hpq 0).trans (hq1 0)), hpq 0]
/-- Componentwise stochastic domination for product Bernoulli measures and monotone Boolean
events on `Fin m → Bool`. -/
theorem measureReal_pi_bernoulli_le_of_le {m : ℕ} {p q : Fin m → unitInterval}
    (hpq : ∀ i, (p i : ℝ) ≤ q i) {A : (Fin m → Bool) → Prop}
    (hA : ∀ x y : Fin m → Bool, (∀ i, x i ≤ y i) → A x → A y) :
    (Measure.pi fun i ↦ Ber(true, false, p i)).real {x | A x} ≤
      (Measure.pi fun i ↦ Ber(true, false, q i)).real {x | A x} := by
  classical
  let B : (Fin m → Bool) → Bool := fun x ↦ decide (A x)
  have hAB : ∀ x : Fin m → Bool, B x = true ↔ A x := fun x ↦ by simp [B]
  rw [show {x : Fin m → Bool | A x} = {x | B x = true} from by ext x; exact (hAB x).symm,
    bernoulliPiProb_eq_measureReal, bernoulliPiProb_eq_measureReal]
  exact bernoulliPiProb_mono_prob (fun i ↦ unitInterval.nonneg (p i))
    (fun i ↦ unitInterval.le_one (q i)) hpq fun x y hxy hx ↦
    (hAB y).2 (hA x y hxy ((hAB x).1 hx))
private lemma majorityGate_mono (n : ℕ) {x y : Fin (2 * n + 1) → Bool}
    (hxy : ∀ i, x i ≤ y i) : majorityGate n x = true → majorityGate n y = true := by
  rw [majorityGate_apply, majorityGate_apply, decide_eq_true_eq, decide_eq_true_eq]
  refine fun hx ↦ hx.trans (Finset.card_le_card fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi ⊢; refine ⟨hi.1, ?_⟩; have hle := hxy i; rw [hi.2] at hle
  cases hy : y i <;> [exact absurd (hy ▸ hle) (by decide); rfl]
/-- **Componentwise monotonicity for inputs (`L662`)**: inhomogeneous input failure rates
`pᵢ ≤ p` yield noiseless error probability at most `majorityInputErr n p`. -/
theorem majorityGate_inhomogeneous_input_err_le (n : ℕ) (pᵢ : Fin (2 * n + 1) → unitInterval)
    (p : unitInterval) (hp : ∀ i, (pᵢ i : ℝ) ≤ p) :
    (Measure.pi fun i ↦ Ber(true, false, pᵢ i)).real {x | majorityGate n x = true} ≤
      majorityInputErr n p :=
  (measureReal_pi_bernoulli_le_of_le hp (fun _ _ hxy ↦ majorityGate_mono n hxy)).trans_eq
    (by rw [← majorityInputMeasure_apply, majorityInputMeasure_real_wrong_eq])
/-- **Componentwise monotonicity for noisy majority gates (`L662`)**: if `pᵢ ≤ p ≤ 1 / 2` and
`ε' ≤ ε ≤ 1 / 2`, the inhomogeneous gate errs with probability `≤ majorityGateOutputErr n ε p`. -/
theorem majorityGate_inhomogeneous_output_err_le (n : ℕ) (pᵢ : Fin (2 * n + 1) → unitInterval)
    (p ε' ε : unitInterval) (hp : ∀ i, (pᵢ i : ℝ) ≤ p) (hp_half : (p : ℝ) ≤ 1 / 2)
    (hε : (ε' : ℝ) ≤ ε) (hε_half : (ε : ℝ) ≤ 1 / 2) (b : Bool) :
    ((Measure.pi fun i ↦ Ber(true, false, pᵢ i)).prod Ber(true, false, ε')).real
        {ω | xor (majorityGate n fun i ↦ xor (ω.1 i) b) ω.2 ≠ b} ≤
      majorityGateOutputErr n ε p := by
  have pin := majorityGate_inhomogeneous_input_err_le n pᵢ p hp
  have hmono_in : majorityInputErr n p ≤ 1 / 2 := by
    simpa only [majorityInputErr_half] using (strictMonoOn_majorityInputErr n).monotoneOn
      ⟨unitInterval.nonneg p, unitInterval.le_one p⟩ ⟨by norm_num, by norm_num⟩ hp_half
  rw [pi_bernoulli_measureReal_wrong_prod n (Measure.pi fun i ↦ Ber(true, false, pᵢ i)) ε' b,
    majorityGateOutputErr_apply]; nlinarith

/-! ### Critical Noise Threshold for `(2n + 1)`-Majority Gates -/
/-- Critical gate-noise threshold `(1 - 1 / C(n)) / 2` for `(2n + 1)`-majority gates. -/
def majorityNoiseThreshold (n : ℕ) : ℝ := (1 - 1 / majoritySlopeCoeff n) / 2
/-- Definitional unfolding of `majorityNoiseThreshold`. -/
theorem majorityNoiseThreshold_def :
    majorityNoiseThreshold = fun n : ℕ ↦ (1 - 1 / majoritySlopeCoeff n) / 2 := by rfl
/-- Simp-friendly evaluation of `majorityNoiseThreshold`. -/
@[simp] theorem majorityNoiseThreshold_apply (n : ℕ) :
    majorityNoiseThreshold n = (1 - 1 / majoritySlopeCoeff n) / 2 := by rfl
/-- Base threshold `majorityNoiseThreshold 0 = 0` for the single-wire gate. -/
theorem majorityNoiseThreshold_zero : majorityNoiseThreshold 0 = 0 := by
  rw [majorityNoiseThreshold_apply, majoritySlopeCoeff_zero]; norm_num
/-- Recovery of von Neumann's 3-majority threshold `majorityNoiseThreshold 1 = 1 / 6`. -/
theorem majorityNoiseThreshold_one : majorityNoiseThreshold 1 = 1 / 6 := by
  rw [majorityNoiseThreshold_apply, majoritySlopeCoeff_one]; norm_num
/-- `majorityNoiseThreshold` is strictly increasing in `n`. -/
theorem majorityNoiseThreshold_strictMono : StrictMono majorityNoiseThreshold := by
  intro m n hmn
  have hm : 0 < majoritySlopeCoeff m := lt_of_lt_of_le zero_lt_one (one_le_majoritySlopeCoeff m)
  rw [majorityNoiseThreshold_apply, majorityNoiseThreshold_apply]
  linarith [one_div_lt_one_div_of_lt hm (majoritySlopeCoeff_strictMono hmn)]
/-- Nonnegativity of `majorityNoiseThreshold n`. -/
theorem majorityNoiseThreshold_nonneg (n : ℕ) : 0 ≤ majorityNoiseThreshold n := by
  have hc : 0 < majoritySlopeCoeff n := lt_of_lt_of_le zero_lt_one (one_le_majoritySlopeCoeff n)
  rw [majorityNoiseThreshold_apply]
  linarith [div_le_one_of_le₀ (one_le_majoritySlopeCoeff n) hc.le]
/-- Strict positivity of `majorityNoiseThreshold n` for `1 ≤ n`. -/
theorem majorityNoiseThreshold_pos {n : ℕ} (hn : 1 ≤ n) : 0 < majorityNoiseThreshold n := by
  simpa [majorityNoiseThreshold_zero] using
    majorityNoiseThreshold_strictMono (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
/-- Strict upper bound `majorityNoiseThreshold n < 1 / 2`. -/
theorem majorityNoiseThreshold_lt_half (n : ℕ) : majorityNoiseThreshold n < 1 / 2 := by
  have hc : 0 < majoritySlopeCoeff n := lt_of_lt_of_le zero_lt_one (one_le_majoritySlopeCoeff n)
  rw [majorityNoiseThreshold_apply]; linarith [one_div_pos.mpr hc]
/-- **Generalized von Neumann threshold (`\label{thm: generalvN}`, upper bound)**: if
`majorityNoiseThreshold n ≤ ε`, no `p ∈ [0, 1 / 2)` gives `majorityGateOutputErr n ε p < p`. -/
theorem general_vonNeumann_no_reduction {n : ℕ} {ε p : ℝ} (hε : majorityNoiseThreshold n ≤ ε)
    (hp0 : 0 ≤ p) (hp : p < 1 / 2) : ¬ majorityGateOutputErr n ε p < p := by
  rcases eq_or_ne n 0 with rfl | hn_ne
  · rw [majorityNoiseThreshold_zero] at hε
    rw [majorityGateOutputErr_apply, majorityInputErr_zero]
    linarith [mul_nonneg hε (by linarith : 0 ≤ 1 - 2 * p)]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn_ne
    rcases le_or_gt (1 / 2) ε with hε_half | hε_lt
    · have hmono : majorityInputErr n p < 1 / 2 := by
        simpa only [majorityInputErr_half] using (strictMonoOn_majorityInputErr n)
          ⟨hp0, hp.le.trans (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ hp
      rw [majorityGateOutputErr_apply, show ε + (1 - 2 * ε) * majorityInputErr n p =
        1 / 2 + (ε - 1 / 2) * (1 - 2 * majorityInputErr n p) by ring]
      linarith [mul_nonneg (by linarith : 0 ≤ ε - 1 / 2)
        (by linarith : 0 ≤ 1 - 2 * majorityInputErr n p)]
    · have hslope := (strictConvexOn_majorityInputErr hn).slope_lt_of_hasDerivAt
        ⟨hp0, hp.le⟩ ⟨by norm_num, le_rfl⟩ hp (hasDerivAt_majorityInputErr_half n)
      rw [slope_def_field, majorityInputErr_half] at hslope
      have hc_pos : 0 < majoritySlopeCoeff n :=
        lt_of_lt_of_le zero_lt_one (one_le_majoritySlopeCoeff n)
      have hp_half : 0 < 1 / 2 - p := by linarith
      have hbound : 1 / 2 - majorityInputErr n p < majoritySlopeCoeff n * (1 / 2 - p) :=
        (div_lt_iff₀ hp_half).mp (by convert hslope using 1)
      rw [majorityNoiseThreshold_apply] at hε
      have hinv : (1 - 2 * ε) * majoritySlopeCoeff n ≤ 1 :=
        (mul_le_mul_of_nonneg_right (by linarith : 1 - 2 * ε ≤ 1 / majoritySlopeCoeff n)
          hc_pos.le).trans_eq (one_div_mul_cancel hc_pos.ne')
      have hmul : (1 - 2 * ε) * (1 / 2 - majorityInputErr n p) < 1 / 2 - p :=
        (mul_lt_mul_of_pos_left hbound (by linarith)).trans_le
          (by nlinarith [mul_le_mul_of_nonneg_right hinv hp_half.le])
      rw [majorityGateOutputErr_apply]; linarith
/-- Probabilistic version of `general_vonNeumann_no_reduction` on `majorityGateMeasure`. -/
theorem general_vonNeumann_no_reduction_prob {n : ℕ} {p ε : unitInterval} (b : Bool)
    (hε : majorityNoiseThreshold n ≤ (ε : ℝ)) (hp : (p : ℝ) < 1 / 2) :
    ¬ (majorityGateMeasure n p ε).real
        {ω | xor (majorityGate n fun i ↦ xor (ω.1 i) b) ω.2 ≠ b} < (p : ℝ) := by
  rw [majorityGateMeasure_real_wrong_eq]
  exact general_vonNeumann_no_reduction hε (unitInterval.nonneg p) hp
/-- **Generalized von Neumann threshold (`\label{thm: generalvN}`, achievability)**: whenever
`ε < majorityNoiseThreshold n`, some `p ∈ (0, 1 / 2)` achieves `majorityGateOutputErr n ε p < p`.
-/
theorem general_vonNeumann_reduction_exists {n : ℕ} {ε : ℝ}
    (hε : ε < majorityNoiseThreshold n) :
    ∃ p : ℝ, 0 < p ∧ p < 1 / 2 ∧ majorityGateOutputErr n ε p < p := by
  let g : ℝ → ℝ := fun p ↦ majorityGateOutputErr n ε p - p
  have hg_half : g (1 / 2) = 0 := by
    dsimp [g]; rw [majorityGateOutputErr_apply, majorityInputErr_half]; ring
  have hg_deriv : HasDerivAt g ((1 - 2 * ε) * majoritySlopeCoeff n - 1) (1 / 2 : ℝ) := by
    have h2 : HasDerivAt (fun p : ℝ ↦ majorityGateOutputErr n ε p)
        ((1 - 2 * ε) * majoritySlopeCoeff n) (1 / 2 : ℝ) := by
      simpa only [majorityGateOutputErr_def] using
        ((hasDerivAt_majorityInputErr_half n).const_mul (1 - 2 * ε)).const_add ε
    exact h2.sub (hasDerivAt_id (1 / 2 : ℝ))
  have hc_pos : 0 < majoritySlopeCoeff n :=
    lt_of_lt_of_le zero_lt_one (one_le_majoritySlopeCoeff n)
  have hg'_pos : 0 < (1 - 2 * ε) * majoritySlopeCoeff n - 1 := by
    rw [majorityNoiseThreshold_apply] at hε
    linarith [(div_lt_iff₀ hc_pos).1 (by linarith : 1 / majoritySlopeCoeff n < 1 - 2 * ε)]
  have htend := (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
    (nhdsWithin_mono (1 / 2 : ℝ) (s := Set.Iio (1 / 2)) fun _ hx ↦ ne_of_lt hx)
  have hev_pos : ∀ᶠ p : ℝ in 𝓝[<] (1 / 2 : ℝ), 0 < p :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
  have hev_lt : ∀ᶠ p : ℝ in 𝓝[<] (1 / 2 : ℝ), p < 1 / 2 :=
    eventually_nhdsWithin_of_forall fun _ h ↦ h
  obtain ⟨p, hp_pos, hp_lt, hslope⟩ :=
    (hev_pos.and (hev_lt.and (htend (Ioi_mem_nhds hg'_pos)))).exists
  rw [slope_def_field, hg_half, sub_zero] at hslope
  have hgp : g p < 0 := by
    by_contra ha; push Not at ha
    exact (div_nonpos_of_nonneg_of_nonpos ha (by linarith : p - 1 / 2 < 0).le).not_gt hslope
  exact ⟨p, hp_pos, hp_lt, by dsimp [g] at hgp; linarith⟩
/-- Probabilistic version of `general_vonNeumann_reduction_exists` on `majorityGateMeasure`. -/
theorem general_vonNeumann_reduction_exists_prob {n : ℕ} {ε : unitInterval} (b : Bool)
    (hε : (ε : ℝ) < majorityNoiseThreshold n) :
    ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 / 2 ∧
      (majorityGateMeasure n p ε).real
        {ω | xor (majorityGate n fun i ↦ xor (ω.1 i) b) ω.2 ≠ b} < (p : ℝ) := by
  obtain ⟨p, hp_pos, hp_lt, hout⟩ := general_vonNeumann_reduction_exists hε
  refine ⟨⟨p, hp_pos.le, hp_lt.le.trans (by norm_num)⟩, hp_pos, hp_lt, ?_⟩
  rwa [majorityGateMeasure_real_wrong_eq]
/-- Strict comparison with the Evans–Schulman threshold for `k = 2n + 1` (L752–759):
for every `n ≥ 1`, `majorityNoiseThreshold n < (1 - 1 / √(2n + 1)) / 2`. -/
theorem majorityNoiseThreshold_lt_es_threshold {n : ℕ} (hn : 1 ≤ n) :
    majorityNoiseThreshold n < (1 - 1 / Real.sqrt (2 * n + 1)) / 2 := by
  have hslope_lt : majoritySlopeCoeff n < Real.sqrt (2 * (n : ℝ) + 1) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [majoritySlopeCoeff_one]; norm_num; rw [Real.lt_sqrt (by norm_num)]; norm_num
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have h2n1_pos : (0 : ℝ) < 2 * n + 1 := by positivity
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hid : 2 / Real.sqrt Real.pi * Real.sqrt n + 1 / Real.sqrt (Real.pi * n) =
          (2 * (n : ℝ) + 1) / Real.sqrt (Real.pi * n) := by
        rw [Real.sqrt_mul hpi_pos.le n]
        field_simp [Real.sqrt_ne_zero'.2 hpi_pos, Real.sqrt_ne_zero'.2 hn_pos]
        linarith [Real.mul_self_sqrt hn_pos.le]
      have hn2r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 (Nat.succ_le_of_lt hn2)
      have h2n1_lt_pin : 2 * (n : ℝ) + 1 < Real.pi * n := by
        linarith [mul_lt_mul_of_pos_right Real.pi_gt_three hn_pos]
      calc majoritySlopeCoeff n < (2 * (n : ℝ) + 1) / Real.sqrt (Real.pi * n) := by
            linarith [(majoritySlopeCoeff_bounds hn).2]
        _ < (2 * (n : ℝ) + 1) / Real.sqrt (2 * (n : ℝ) + 1) := div_lt_div_of_pos_left h2n1_pos
            (Real.sqrt_pos.2 h2n1_pos) (Real.sqrt_lt_sqrt h2n1_pos.le h2n1_lt_pin)
        _ = Real.sqrt (2 * (n : ℝ) + 1) := by
            rw [div_eq_iff (Real.sqrt_ne_zero'.2 h2n1_pos), Real.mul_self_sqrt h2n1_pos.le]
  rw [majorityNoiseThreshold_apply]
  linarith [one_div_lt_one_div_of_lt
    (lt_of_lt_of_le zero_lt_one (one_le_majoritySlopeCoeff n)) hslope_lt]

/-! ### Upper Bound on `Θ_n(p)` -/
/-- **Exponential upper bound**: for `n ≥ 1` and `p ∈ [0, 1 / 2]`,
`majorityInputErr n p ≤ 2 ^ (2 * n) * (p * (1 - p)) ^ n`. -/
theorem majorityInputErr_le_four_pow_mul {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp0 : 0 ≤ p)
    (hp_half : p ≤ 1 / 2) : majorityInputErr n p ≤ 2 ^ (2 * n) * (p * (1 - p)) ^ n := by
  rcases eq_or_lt_of_le hp_half with rfl | hp_lt
  · rw [majorityInputErr_half, show (2 : ℝ) ^ (2 * n) * (1 / 2 * (1 - 1 / 2)) ^ n = 1 by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (2⁻¹ : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 n,
        ← mul_pow]; norm_num]; norm_num
  · have hch := binomial_chernoff_upper_nat (N := 2 * n + 1) (k := n + 1)
      (p := ⟨p, hp0, hp_half.trans (by norm_num)⟩) hp_lt (by omega) (by omega)
    rw [binomial_real_ge_eq_majorityInputErr] at hch
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hexp_l : ((2 * (n : ℝ) + 1) / n) ^ n ≤ 2 ^ n * Real.exp (1 / 2) := by
      rw [show (2 * (n : ℝ) + 1) / n = 2 * (1 + 1 / (2 * n)) by field_simp [hn_pos.ne'], mul_pow,
        show Real.exp (1 / 2) = (Real.exp (1 / (2 * n))) ^ n by
          rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by simpa [add_comm] using Real.add_one_le_exp (1 / (2 * (n : ℝ)))) n) (by positivity)
    have hexp_r :
        ((2 * (n : ℝ) + 1) / (n + 1)) ^ (n + 1) ≤ 2 ^ (n + 1) * Real.exp (-(1 / 2)) := by
      have h3 : 0 ≤ 1 - 1 / (2 * ((n : ℝ) + 1)) := by
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      rw [show (2 * (n : ℝ) + 1) / (n + 1) = 2 * (1 - 1 / (2 * (n + 1))) by
          field_simp [hn1_pos.ne']; ring, mul_pow,
        show Real.exp (-(1 / 2)) = (Real.exp (-(1 / (2 * (n + 1))))) ^ (n + 1) by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp [hn1_pos.ne']]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3
        (by linarith [Real.add_one_le_exp (-(1 / (2 * ((n : ℝ) + 1))))]) (n + 1)) (by positivity)
    have hcoeff : ((2 * (n : ℝ) + 1) / n) ^ n *
        ((2 * (n : ℝ) + 1) / (n + 1)) ^ (n + 1) ≤ 2 ^ (2 * n + 1) :=
      (mul_le_mul hexp_l hexp_r (by positivity) (by positivity)).trans_eq (by
        rw [mul_mul_mul_comm, ← pow_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
          show n + (n + 1) = 2 * n + 1 by omega])
    have hrhs_eq : ((2 * n + 1 : ℕ) : ℝ) ^ (2 * n + 1) * (p / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) *
        ((1 - p) / (((2 * n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ))) ^ (2 * n + 1 - (n + 1)) =
        (((2 * (n : ℝ) + 1) / n) ^ n * ((2 * (n : ℝ) + 1) / (n + 1)) ^ (n + 1)) *
          (p ^ (n + 1) * (1 - p) ^ n) := by
      rw [show 2 * n + 1 - (n + 1) = n by omega,
        show (((2 * n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) = n by push_cast; ring,
        div_pow, div_pow, div_pow, div_pow]; push_cast
      rw [show (2 * n + 1 : ℕ) = n + (n + 1) by omega, pow_add (2 * (n : ℝ) + 1) n (n + 1)]; ring
    have h1p : 0 ≤ 1 - p := by linarith
    have h21 : majorityInputErr n p ≤ 2 ^ (2 * n + 1) * (p ^ (n + 1) * (1 - p) ^ n) :=
      (hch.trans_eq hrhs_eq).trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
    have h22 : 2 ^ (2 * n + 1) * (p ^ (n + 1) * (1 - p) ^ n) =
        2 ^ (2 * n) * (2 * p) * (p * (1 - p)) ^ n := by rw [pow_succ, pow_succ, mul_pow]; ring
    nlinarith [show 0 ≤ (2 : ℝ) ^ (2 * n) * (p * (1 - p)) ^ n by positivity]

/-! ### Sufficient Majority Order (Unlabelled Theorem, L800–L814) -/
/-- Sufficient gate order `n(ε, δ, p) = log((1 - 2ε)/(δ - ε)) / log(1 / (4p(1 - p)))` for
`δ`-reliability of a `(2n + 1)`-majority gate. -/
def sufficientMajorityOrder (ε δ p : ℝ) : ℝ :=
  Real.log ((1 - 2 * ε) / (δ - ε)) / Real.log (1 / (4 * p * (1 - p)))
/-- Definitional unfolding of `sufficientMajorityOrder`. -/
theorem sufficientMajorityOrder_def : sufficientMajorityOrder = fun ε δ p : ℝ ↦
    Real.log ((1 - 2 * ε) / (δ - ε)) / Real.log (1 / (4 * p * (1 - p))) := by rfl
/-- Simp-friendly evaluation of `sufficientMajorityOrder`. -/
@[simp] theorem sufficientMajorityOrder_apply (ε δ p : ℝ) : sufficientMajorityOrder ε δ p =
    Real.log ((1 - 2 * ε) / (δ - ε)) / Real.log (1 / (4 * p * (1 - p))) := by rfl
/-- **Sufficient gate order (Unlabelled Theorem, L800–L814)**: for `0 ≤ ε < δ < p < 1 / 2`, any
`n ≥ sufficientMajorityOrder ε δ p` satisfies `1 ≤ n` and output error `≤ δ`. -/
theorem majorityGate_sufficient_order {ε δ p : ℝ} {n : ℕ} (hε0 : 0 ≤ ε) (hεδ : ε < δ)
    (hδp : δ < p) (hp : p < 1 / 2) (hn : sufficientMajorityOrder ε δ p ≤ n) :
    1 ≤ n ∧ majorityGateOutputErr n ε p ≤ δ ∧
      ∀ b : Bool, (majorityGateMeasure n ⟨p, by linarith, by linarith⟩ ⟨ε, hε0, by linarith⟩).real
          {ω | xor (majorityGate n fun i ↦ xor (ω.1 i) b) ω.2 ≠ b} ≤ δ := by
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hlog_den : 0 < Real.log (1 / (4 * p * (1 - p))) := Real.log_pos
    ((one_lt_div (by positivity : 0 < 4 * p * (1 - p))).2
      (by linarith [sq_pos_of_pos (by linarith : 0 < 1 - 2 * p)]))
  have hδε_pos : 0 < δ - ε := by linarith
  have h12ε_pos : 0 < 1 - 2 * ε := by linarith
  have hord_pos : 0 < sufficientMajorityOrder ε δ p := by
    rw [sufficientMajorityOrder_apply]
    exact div_pos (Real.log_pos ((one_lt_div hδε_pos).2 (by linarith))) hlog_den
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun hz ↦ by
    have : (0 : ℝ) < n := lt_of_lt_of_le hord_pos hn; simp [hz] at this
  have hexp_le : (1 - 2 * ε) / (δ - ε) ≤ (1 / (4 * p * (1 - p))) ^ n := by
    rw [← Real.log_le_log_iff (div_pos h12ε_pos hδε_pos) (by positivity), Real.log_pow]
    rw [sufficientMajorityOrder_apply] at hn; exact (div_le_iff₀ hlog_den).mp hn
  rw [div_pow, one_pow, show 4 * p * (1 - p) = (2 : ℝ) ^ 2 * (p * (1 - p)) by ring, mul_pow,
    ← pow_mul, div_le_div_iff₀ hδε_pos (by positivity)] at hexp_le
  have htheta := majorityInputErr_le_four_pow_mul hn1 hp_pos.le hp.le
  have hout : majorityGateOutputErr n ε p ≤ δ := by rw [majorityGateOutputErr_apply]; nlinarith
  exact ⟨hn1, hout, fun b ↦ (majorityGateMeasure_real_wrong_eq_of_mem_Icc n hp_pos.le
    (by linarith) hε0 (by linarith) b).le.trans hout⟩

/-! ### Non-Vacuity Witnesses -/
/-- Non-vacuity witness for Section 3.1: `(ε = 1 / 10, p = 1 / 4)` achieves noise reduction,
while `ε = 1 / 6` never reduces on `[0, 1 / 2)`. -/
theorem exists_majority3_witness :
    majority3OutputErr (1 / 10) (1 / 4) < 1 / 4 ∧
      (majorityGateMeasure 1 ⟨1 / 4, by norm_num, by norm_num⟩
          ⟨1 / 10, by norm_num, by norm_num⟩).real
          {ω | xor (majorityGate 1 fun i ↦ xor (ω.1 i) false) ω.2 ≠ false} < 1 / 4 ∧
      ∀ p : ℝ, 0 ≤ p → p < 1 / 2 → ¬ majority3OutputErr (1 / 6) p < p := by
  have hval : majority3OutputErr (1 / 10) (1 / 4) < 1 / 4 := by
    simp [majority3OutputErr_apply, majority3InputErr_apply]; norm_num
  refine ⟨hval, ?_, fun p hp0 hp ↦ vonNeumann_three_majority_no_reduction le_rfl hp0 hp⟩
  rwa [majorityGateMeasure_real_wrong_eq_of_mem_Icc 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) false, majorityGateOutputErr_one_eq_majority3OutputErr]
/-- Non-vacuity witness for sufficient order: `n = 18` at `ε = 1 / 10, δ = 1 / 5, p = 1 / 3`. -/
theorem exists_sufficientMajorityOrder_witness :
    sufficientMajorityOrder (1 / 10) (1 / 5) (1 / 3) ≤ (18 : ℕ) ∧
      1 ≤ (18 : ℕ) ∧ majorityGateOutputErr 18 (1 / 10) (1 / 3) ≤ 1 / 5 ∧
      (majorityGateMeasure 18 ⟨1 / 3, by norm_num, by norm_num⟩
          ⟨1 / 10, by norm_num, by norm_num⟩).real
          {ω | xor (majorityGate 18 fun i ↦ xor (ω.1 i) false) ω.2 ≠ false} ≤ 1 / 5 := by
  have hord : sufficientMajorityOrder (1 / 10) (1 / 5) (1 / 3) ≤ (18 : ℕ) := by
    rw [sufficientMajorityOrder_apply,
      show (1 - 2 * (1 / 10 : ℝ)) / (1 / 5 - 1 / 10) = 8 by norm_num,
      show 1 / (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 9 / 8 by norm_num,
      div_le_iff₀ (Real.log_pos (by norm_num)), ← Real.log_pow]
    exact Real.log_le_log (by norm_num) (by norm_num : (8 : ℝ) ≤ (9 / 8) ^ 18)
  obtain ⟨hn1, hout, hprob⟩ := majorityGate_sufficient_order (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hord
  exact ⟨hord, hn1, hout, hprob false⟩
end

end Papers.arxiv_2507_15108
