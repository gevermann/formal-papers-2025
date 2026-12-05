module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12631.StepErrorDecomposition
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Discrete Grid Filtration, Martingale-Difference Structure, and `E^b`/`E^c`/`E^d` Bounds

Establishes the discrete grid filtration `gridFiltration`, Gaussian increment moments, Doob
maximal $L^2$ bounds for `stepErrB`, `stepErrC`, and `stepErrD`, and strong measurability of all
four stepwise error terms under standard Lean axioms.

## Main declarations

* `gridFiltration`, `gridFiltration_def`, `gridFiltration_apply`: discrete time-grid filtration.
* `gaussian_gridSub_moments`, `integrable_partialSups_sq_of_bound`,
  `sq_sum_abs_le_card_mul_sum_sq`, `stronglyMeasurable_stepErr_ABCD`: shared moment,
  integrability, and measurability estimates.
* `isMartingaleDifference_stepErrB`, `integral_sq_stepErrB_le`,
  `integral_sq_partialSups_stepErrB_le`: martingale-difference property and `Δ_b ≤ O(δ)`.
* `isMartingaleDifference_stepErrC`, `integral_sq_partialSups_stepErrC_le`: martingale-difference
  property and `Δ_c ≤ O(δ)`.
* `integral_sq_partialSups_stepErrD_le`: higher-order `Δ_d ≤ O(δ²)` bound.

## Source correspondence

* Appendix C (`eq:c1`--`eq:c2`, `Δ_d`) of Wang and Solo (arXiv:2504.12631v1).

## Formalization Notes

* Repairs Appendix C (`eq:c2`, `main.tex:607,611`): replaces the unscaled `3` / `12 d C_2 C^2`
  factors and `E_k^δ` typo in `main.tex` with the exact `d⁴ (C₂ C²)² T δ` bound in
  `integral_sq_partialSups_stepErrC_le`, and uses `HasNormalCoercivity` in codimension `m ≥ 2`
  (see `README.md#formalization-notes`).
-/

public section
noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2504_12631

/-! ### 1. Discrete grid filtration and shared Gaussian / martingale helpers -/
section MartingaleBounds
variable {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
  {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}

/-- Discrete filtration `k ↦ ℱ (gridPt T M k)` induced by the uniform time grid. -/
def gridFiltration (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (M : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (gridPt T M k)
  mono' _ _ hle := ℱ.mono (gridPt_monotone T M hle)
  le' k := ℱ.le (gridPt T M k)

/-- Definitional unfolding of `gridFiltration`. -/
theorem gridFiltration_def (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (M : ℕ) :
    (gridFiltration ℱ T M : ℕ → MeasurableSpace Ω) = fun k ↦ ℱ (gridPt T M k) := by
  ext k; rfl
@[simp, grind =] theorem gridFiltration_apply (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (M k : ℕ) :
    gridFiltration ℱ T M k = ℱ (gridPt T M k) := by rfl

/-- Integrability and exact moments (order `1`, `2`, `4`, `6`) of the one-step Brownian increment
`W j (t_{k+1}) - W j (t_k)`. -/
theorem gaussian_gridSub_moments (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (M k : ℕ) (j : Fin d) :
    let Z := fun ω₀ ↦ W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀
    let v := gridStep T M
    MemLp Z 2 P ∧ MemLp (fun ω₀ ↦ (Z ω₀) ^ 2) 2 P ∧ Integrable (fun ω₀ ↦ (Z ω₀) ^ 6) P ∧
      Integrable Z P ∧ (∫ ω₀, Z ω₀ ∂P = 0) ∧ (∫ ω₀, (Z ω₀) ^ 2 ∂P = (v : ℝ)) ∧
      (∫ ω₀, ((Z ω₀) ^ 2 - (v : ℝ)) ^ 2 ∂P = 2 * (v : ℝ) ^ 2) ∧
      (∫ ω₀, (Z ω₀) ^ 6 ∂P = 15 * (v : ℝ) ^ 3) := by
  let Z := fun ω₀ ↦ W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀
  let δ := (gridStep T M : ℝ)
  have hlaw : HasLaw Z (gaussianReal 0 (gridStep T M)) P := by
    have h := (hW.2.1 j).hasLaw_sub_of_le (gridPt_monotone T M (Nat.le_succ k))
    rw [gridPt_add_one, add_tsub_cancel_left] at h
    simpa only [← gridPt_add_one, Pi.sub_def] using h
  have := hlaw.isProbabilityMeasure_iff.2 inferInstance
  have h2 := hlaw.memLp (memLp_id_gaussianReal' 2 (by simp))
  have hi : ∀ m' ≠ 0, Integrable (fun ω₀ ↦ (Z ω₀) ^ (2 * m')) P := fun m' hm' ↦ by
    simpa [Real.norm_eq_abs, pow_mul, sq_abs] using (hlaw.memLp (memLp_id_gaussianReal'
      ((2 * m' : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _))).integrable_norm_pow
      (Nat.mul_ne_zero (by decide) hm')
  have hev : ∀ {f : ℝ → ℝ}, Continuous f →
      ∫ ω₀, f (Z ω₀) ∂P = ∫ x, f x ∂(gaussianReal 0 (gridStep T M)) := fun hf ↦
    hlaw.integral_comp hf.aestronglyMeasurable
  have hm2 : ∫ ω₀, (Z ω₀) ^ 2 ∂P = δ := by
    simpa using (hev (continuous_pow 2)).trans (integral_sq_gaussianReal 0 (gridStep T M))
  have hm4 : ∫ ω₀, (Z ω₀) ^ 4 ∂P = 3 * δ ^ 2 := by
    simpa using (hev (by fun_prop : Continuous fun x : ℝ ↦ (x - 0) ^ 4)).trans
      (integral_sub_pow_four_gaussianReal 0 (gridStep T M))
  have h4i : Integrable (fun ω₀ ↦ (Z ω₀) ^ 4) P := by simpa [← pow_mul] using hi 2 (by decide)
  have hsq_sub : ∫ ω₀, ((Z ω₀) ^ 2 - δ) ^ 2 ∂P = 2 * δ ^ 2 := by
    rw [show (fun ω₀ ↦ ((Z ω₀) ^ 2 - δ) ^ 2) = fun ω₀ ↦ (Z ω₀) ^ 4 - 2 * δ * (Z ω₀) ^ 2 + δ ^ 2
        from funext fun _ ↦ by ring,
      integral_add (f := fun ω₀ ↦ Z ω₀ ^ 4 - 2 * δ * Z ω₀ ^ 2) (g := fun _ ↦ δ ^ 2)
        (h4i.sub (h2.integrable_sq.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω₀ ↦ Z ω₀ ^ 4) (g := fun ω₀ ↦ 2 * δ * Z ω₀ ^ 2)
        h4i (h2.integrable_sq.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul, hm4, hm2]; ring
  have hm6 : ∫ ω₀, (Z ω₀) ^ 6 ∂P = 15 * δ ^ 3 := by
    have hg := integral_sub_pow_two_mul_gaussianReal 0 (gridStep T M) 3
    rw [show (2 * 3 - 1 : ℕ).doubleFactorial = 15 from rfl, Nat.cast_ofNat] at hg
    simpa using (hev (by fun_prop : Continuous fun x : ℝ ↦ (x - 0) ^ (2 * 3))).trans
      (hg.trans (by ring))
  exact ⟨h2, (memLp_two_iff_integrable_sq (h2.aestronglyMeasurable.pow 2)).2
    (by simpa [← pow_mul] using h4i), hi 3 (by decide), h2.integrable one_le_two,
    (hev continuous_id).trans integral_id_gaussianReal, hm2, hsq_sub, hm6⟩

private lemma sm_ps_sum {E_seq : ℕ → Ω → EuclideanSpace ℝ (Fin (n + m))}
    (hsm : ∀ k, StronglyMeasurable (E_seq k))
    (r : ℕ) : StronglyMeasurable
      (fun ω₀ ↦ partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', E_seq k ω'‖) r ω₀) := by
  induction r with
  | zero =>
    simpa [partialSups_zero] using
      (stronglyMeasurable_const : StronglyMeasurable fun _ : Ω ↦ (0 : ℝ))
  | succ r ihr =>
    rw [show (fun ω₀ ↦ partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', E_seq k ω'‖) (r + 1) ω₀) =
      fun ω₀ ↦ max (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', E_seq k ω'‖) r ω₀)
        ‖∑ k ∈ Finset.range (r + 1), E_seq k ω₀‖ from
      funext fun ω₀ ↦ by rw [← Order.succ_eq_add_one, partialSups_succ]; rfl]
    exact ihr.sup (Finset.stronglyMeasurable_fun_sum (Finset.range (r + 1)) fun k _ ↦ hsm k).norm

/-- Integrability of `(partialSups_{m' ≤ M} ‖∑_{k < m'} E_k‖)²` from an integrable pointwise
majorant. -/
theorem integrable_partialSups_sq_of_bound {E_seq : ℕ → Ω → EuclideanSpace ℝ (Fin (n + m))}
    (hsm : ∀ k, StronglyMeasurable (E_seq k)) {M : ℕ} {maj : Ω → ℝ} (hmaj : Integrable maj P)
    (hpt : ∀ ω₀,
      (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', E_seq k ω'‖) M ω₀) ^ 2 ≤ maj ω₀) :
    Integrable (fun ω₀ ↦
      (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', E_seq k ω'‖) M ω₀) ^ 2) P :=
  hmaj.mono' ((sm_ps_sum hsm M).pow 2).aestronglyMeasurable
    (.of_forall fun ω₀ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω₀)

private lemma md_sum_smul {ι' : Type*} [Fintype ι'] (hW : IsFilteredIndepPreBrownian ℱ W P)
    (T : ℝ≥0) (M : ℕ) (ξ : ℕ → ι' → Ω → ℝ) (g : ℕ → ι' → Ω → EuclideanSpace ℝ (Fin (n + m)))
      (B : ℕ → ℝ)
    (hξ_m : ∀ k a, Measurable[MeasurableSpace.comap
      (fun ω₀ j ↦ W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) inferInstance] (ξ k a))
    (hξ_lp : ∀ k a, MemLp (ξ k a) 2 P) (hξ_zero : ∀ k a, ∫ ω₀, ξ k a ω₀ ∂P = 0)
    (hg_sm : ∀ k a, StronglyMeasurable[ℱ (gridPt T M k)] (g k a))
    (hg_bd : ∀ k a ω₀, ‖g k a ω₀‖ ≤ B k) :
    IsMartingaleDifference (fun k ω₀ ↦ ∑ a : ι', ξ k a ω₀ • g k a ω₀) (gridFiltration ℱ T M) P ∧
      ∀ k, MemLp (fun ω₀ ↦ ∑ a : ι', ξ k a ω₀ • g k a ω₀) 2 P := by
  have := hW.isProbabilityMeasure
  have hm_vec : ∀ k, Measurable[ℱ (gridPt T M (k + 1))]
      (fun ω₀ j ↦ W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) := fun k ↦ by
    let _ : MeasurableSpace Ω := ℱ (gridPt T M (k + 1))
    exact Measurable.of_eval fun j ↦ (hW.2.2.1 j _).sub
      ((hW.2.2.1 j _).mono (ℱ.mono (gridPt_monotone T M (Nat.le_succ k))) le_rfl)
  have hterm_lp : ∀ k a, MemLp (fun ω₀ ↦ ξ k a ω₀ • g k a ω₀) 2 P := fun k a ↦ by
    have hsm := (((((hξ_m k a).mono (hm_vec k).comap_le le_rfl).stronglyMeasurable).smul
      ((hg_sm k a).mono (ℱ.mono (gridPt_monotone T M (Nat.le_succ k))))).mono (ℱ.le _))
    refine ((hξ_lp k a).norm.const_mul (max (B k) 0)).mono' hsm.aestronglyMeasurable
      (.of_forall fun ω₀ ↦ ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hg_bd k a ω₀).trans (le_max_left _ _)) (norm_nonneg _)
  have hmd_single : ∀ a : ι', IsMartingaleDifference (fun k ω₀ ↦ ξ k a ω₀ • g k a ω₀)
      (gridFiltration ℱ T M) P := fun a ↦ by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ (((hξ_m k a).mono (hm_vec k).comap_le le_rfl).stronglyMeasurable).smul
        ((hg_sm k a).mono (ℱ.mono (gridPt_monotone T M (Nat.le_succ k)))),
      fun k ↦ (hterm_lp k a).integrable one_le_two, fun k ↦ ?_⟩
    have hcond_ξ : P[ξ k a | ℱ (gridPt T M k)] =ᵐ[P] 0 := by
      filter_upwards [condExp_indep_eq ((hm_vec k).mono (ℱ.le _) le_rfl).comap_le
        (ℱ.le (gridPt T M k)) (hξ_m k a).stronglyMeasurable
        (hW.2.2.2 (gridPt_monotone T M (Nat.le_succ k))).2] with ω₀ hω
      rw [Pi.zero_apply, hω, hξ_zero k a]
    filter_upwards [condExp_smul_of_aestronglyMeasurable_right ((hξ_lp k a).integrable one_le_two)
      ((hterm_lp k a).integrable one_le_two) (hg_sm k a).aestronglyMeasurable, hcond_ξ]
      with ω₀ hp hz
    change P[fun ω₀ ↦ ξ k a ω₀ • g k a ω₀ | ℱ (gridPt T M k)] ω₀ = 0
    have hp' : P[fun ω₀ ↦ ξ k a ω₀ • g k a ω₀ | ℱ (gridPt T M k)] ω₀ =
        P[ξ k a | ℱ (gridPt T M k)] ω₀ • g k a ω₀ := hp
    rw [hp', show P[ξ k a | ℱ (gridPt T M k)] ω₀ = 0 from hz, zero_smul]
  have hmd_finset : ∀ s : Finset ι',
      IsMartingaleDifference (fun k ω₀ ↦ ∑ a ∈ s, ξ k a ω₀ • g k a ω₀)
        (gridFiltration ℱ T M) P := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      have hz : (fun (_ : ℕ) (_ : Ω) ↦ (0 : EuclideanSpace ℝ (Fin (n + m)))) = 0 := rfl
      simpa only [Finset.sum_empty, hz] using
        isMartingaleDifference_zero (E := EuclideanSpace ℝ (Fin (n + m))) (gridFiltration ℱ T M) P
    | insert b s hb ih => simpa only [Finset.sum_insert hb] using (hmd_single b).add ih
  exact ⟨hmd_finset Finset.univ, fun k ↦ by
    simpa using memLp_finsetSum Finset.univ fun a _ ↦ hterm_lp k a⟩

private lemma doob_mul_gridStep {T : ℝ≥0} {M : ℕ} (hM : 0 < M) (B : ℝ)
    {d_seq : ℕ → Ω → EuclideanSpace ℝ (Fin (n + m))} [IsProbabilityMeasure P]
    (hd : IsMartingaleDifference d_seq (gridFiltration ℱ T M) P) (hd2 : ∀ k, MemLp (d_seq k) 2 P)
    (hstep : ∀ k, ∫ ω₀, ‖d_seq k ω₀‖ ^ 2 ∂P ≤ B * (gridStep T M : ℝ) ^ 2) :
    Integrable (fun ω₀ ↦
        (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', d_seq k ω'‖) M ω₀) ^ 2) P ∧
      ∫ ω₀, (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', d_seq k ω'‖) M ω₀) ^ 2 ∂P ≤
        4 * B * (T : ℝ) * (gridStep T M : ℝ) := by
  have hX_lp : ∀ m', MemLp (martingaleSum d_seq m') 2 P := fun m' ↦ by
    rw [show martingaleSum d_seq m' = fun ω₀ ↦ ∑ k ∈ Finset.range m', d_seq k ω₀ from
      funext (martingaleSum_def d_seq m')]
    simpa using memLp_finsetSum (Finset.range m') fun k _ ↦ hd2 k
  have hint := integrable_partialSups_sq_of_bound
    (fun k ↦ (hd.stronglyMeasurable_succ k).mono (ℱ.le _))
    (integrable_finsetSum (Finset.range (M + 1)) fun m' _ ↦ (hX_lp m').norm.integrable_sq)
    fun ω₀ ↦ by
      have hps_le : partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', d_seq k ω'‖) M ω₀ ≤
          Real.sqrt (∑ m' ∈ Finset.range (M + 1), ‖martingaleSum d_seq m' ω₀‖ ^ 2) := by
        rw [Pi.partialSups_apply]; refine partialSups_le _ M _ fun m' hm' ↦ ?_
        rw [← Real.sqrt_sq (norm_nonneg _), ← martingaleSum_def]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j ↦ ‖martingaleSum d_seq j ω₀‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hm')))
      have hps_nn := (norm_nonneg _).trans
        (le_partialSups_of_le (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', d_seq k ω'‖) (Nat.zero_le M) ω₀)
      simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using
        (sq_le_sq₀ hps_nn (Real.sqrt_nonneg _)).2 hps_le
  refine ⟨hint, ?_⟩
  have hdoob := hd.martingale_martingaleSum.integral_sq_partialSups_norm_le M (hX_lp M)
  have hiso := hd.integral_norm_martingaleSum_sq_eq hd2 M; simp_rw [martingaleSum_def] at hdoob hiso
  calc ∫ ω₀, (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', d_seq k ω'‖) M ω₀) ^ 2 ∂P
      ≤ 4 * ∑ k ∈ Finset.range M, ∫ ω₀, ‖d_seq k ω₀‖ ^ 2 ∂P := hdoob.trans_eq (by rw [hiso])
    _ ≤ 4 * ∑ _k ∈ Finset.range M, B * (gridStep T M : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hstep k) (by norm_num)
    _ = 4 * B * ((M : ℝ) * (gridStep T M : ℝ)) * (gridStep T M : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ = _ := by rw [mul_gridStep_eq T hM]

private lemma cont_sff_pair (hr : IsRegularZeroLocus h)
    {g₁ g₂ : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
      (hg₁ : ContinuousOn g₁ (zeroLocus h))
    (hg₂ : ContinuousOn g₂ (zeroLocus h)) :
    ContinuousOn (fun x ↦ secondFundamentalForm h x (g₁ x) (g₂ x)) (zeroLocus h) :=
  (((contDiffOn_secondFundamentalForm_bilin hr.contDiff).continuousOn.mono
    hr.zeroLocus_subset_fullRankLocus).clm_apply hg₁).clm_apply hg₂

private lemma norm_sff_bd {L₁ L₂ L₃ : ℝ} (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) {x u v : EuclideanSpace ℝ (Fin (n + m))}
      (hx : x ∈ zeroLocus h)
    {B₁ B₂ : ℝ} (hu : ‖u‖ ≤ B₁) (hv : ‖v‖ ≤ B₂) :
    ‖secondFundamentalForm h x u v‖ ≤ approxConstC2 m L₁ L₂ * B₁ * B₂ := by
  have hC2 := approxConstC2_nonneg m ((hasNormalCoercivity_iff h L₁).1 hc).1.le
    ((hasHigherDerivBounds_iff h L₂ L₃).1 hb).1.le
  exact (norm_secondFundamentalForm_le_of_normalCoercivity hc hb hx u v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hu hC2) hv (norm_nonneg _)
      (mul_nonneg hC2 ((norm_nonneg _).trans hu)))

/-- Cauchy--Schwarz inequality `(∑ j, |f j|)² ≤ d * ∑ j, (f j)²` for `f : Fin d → ℝ`. -/
theorem sq_sum_abs_le_card_mul_sum_sq (f : Fin d → ℝ) :
    (∑ j : Fin d, |f j|) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, (f j) ^ 2 := by
  simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using
    sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin d ↦ |f j|)

/-- Strong measurability of all four stepwise error terms `stepErrA`--`stepErrD` at step `k`. -/
theorem stronglyMeasurable_stepErr_ABCD (hr : IsRegularZeroLocus h) {L : ℝ}
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0) (M : ℕ)
    (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀) (k : ℕ) :
    StronglyMeasurable (stepErrA h αs α W T M x₀ k) ∧
      StronglyMeasurable (stepErrB h αs α W T M x₀ k) ∧
      StronglyMeasurable (stepErrC h αs α W T M x₀ k) ∧
      StronglyMeasurable (stepErrD h αs α W T M x₀ k) := by
  classical
  let δ := (gridStep T M : ℝ); let xH ω₀ := expEMIterate h αs α W T M x₀ k ω₀
  let ΔW ω₀ j := W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀
  have hx_m := ((expEMIterate_stronglyMeasurable_of_lipschitz hr hL T M hx₀_mem hx₀ hW.2.2.1
    k).mono (ℱ.le _)).measurable
  have hdw_m : ∀ j, Measurable (fun ω₀ ↦ ΔW ω₀ j) := fun j ↦
    ((hW.2.2.1 j _).mono (ℱ.le _) le_rfl).sub ((hW.2.2.1 j _).mono (ℱ.le _) le_rfl)
  have hc : ∀ {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}, ContinuousOn f
    (zeroLocus h) →
      StronglyMeasurable (fun ω₀ ↦ f (xH ω₀)) :=
    fun hf ↦ (stronglyMeasurable_comp_expEMIterate_on hr hL T M hx₀_mem hx₀ hW.2.2.1 hf k).mono
      (ℱ.le _)
  have heul : StronglyMeasurable (fun ω₀ ↦
      expEMEulerVec αs (stratToItoDrift α) α δ (ΔW ω₀) (xH ω₀)) := by
    rw [show (fun ω₀ ↦ expEMEulerVec αs (stratToItoDrift α) α δ (ΔW ω₀) (xH ω₀)) = fun ω₀ ↦
        δ • (αs (xH ω₀) + stratToItoDrift α (xH ω₀)) + ∑ j : Fin d, ΔW ω₀ j • α j (xH ω₀) from
      funext fun _ ↦ expEMEulerVec_apply ..]
    exact (((hc hL.continuousOn_αs).fun_add (hc hL.continuousOn_αd)).fun_const_smul δ).fun_add
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hdw_m j).stronglyMeasurable.fun_smul (hc (hL.continuousOn_α j)))
  have hv_m : Measurable (fun ω₀ ↦ expEMTanVec h αs (stratToItoDrift α) α δ (ΔW ω₀) (xH ω₀)) := by
    rw [show (fun ω₀ ↦ expEMTanVec h αs (stratToItoDrift α) α δ (ΔW ω₀) (xH ω₀)) = fun ω₀ ↦
        tangentProj h (xH ω₀) (expEMEulerVec αs (stratToItoDrift α) α δ (ΔW ω₀) (xH ω₀)) from
      funext fun ω₀ ↦ congrFun (expEMTanVec_def h αs (stratToItoDrift α) α δ _) _]
    exact hr.measurable_tangentProj.comp (hx_m.prodMk heul.measurable)
  let sffP := (zeroLocus h ×ˢ Set.univ).piecewise
    (fun p : EuclideanSpace ℝ (Fin (n + m)) × EuclideanSpace ℝ (Fin (n + m)) ↦
    secondFundamentalForm h p.1 p.2 p.2) 0
  have hsff_m : Measurable sffP := ContinuousOn.measurable_piecewise
    (hr.contDiffOn_secondFundamentalForm.continuousOn.mono
      (Set.prod_mono hr.zeroLocus_subset_fullRankLocus subset_rfl))
    continuous_const.continuousOn (hr.isClosed_zeroLocus.prod isClosed_univ).measurableSet
  have hA : StronglyMeasurable (stepErrA h αs α W T M x₀ k) := by
    rw [show stepErrA h αs α W T M x₀ k = fun ω₀ ↦
        let v := expEMTanVec h αs (stratToItoDrift α) α δ (ΔW ω₀) (xH ω₀)
        geoExp h (xH ω₀) v - xH ω₀ - v - (1 / 2 : ℝ) • sffP (xH ω₀, v) from funext fun ω₀ ↦ by
      rw [stepErrA_apply]; dsimp only [sffP, δ, xH, ΔW]; rw [Set.piecewise_eq_of_mem _ _ _
        (Set.mk_mem_prod (expEMIterate_mem_zeroLocus (αs := αs) (α := α) (W := W) T M
          (hx₀_mem ω₀) k) (Set.mem_univ _))]]
    exact ((((hr.measurable_geoExp.comp (hx_m.prodMk hv_m)).sub hx_m).sub hv_m).sub
      ((hsff_m.comp (hx_m.prodMk hv_m)).const_smul (1 / 2 : ℝ))).stronglyMeasurable
  have hB : StronglyMeasurable (stepErrB h αs α W T M x₀ k) := by
    rw [show stepErrB h αs α W T M x₀ k = fun ω₀ ↦ (1 / 2 : ℝ) • ∑ j : Fin d,
        (ΔW ω₀ j ^ 2 - δ) • secondFundamentalForm h (xH ω₀) (α j (xH ω₀)) (α j (xH ω₀)) from
      funext fun ω₀ ↦ stepErrB_apply ..]
    exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (((hdw_m j).pow_const 2).sub measurable_const).stronglyMeasurable.fun_smul
        (hc (cont_sff_pair hr (hL.continuousOn_α j) (hL.continuousOn_α j)))).fun_const_smul _
  have hC : StronglyMeasurable (stepErrC h αs α W T M x₀ k) := by
    rw [show stepErrC h αs α W T M x₀ k = fun ω₀ ↦ (1 / 2 : ℝ) • ∑ j : Fin d,
        ∑ j' ∈ Finset.univ.erase j, (ΔW ω₀ j * ΔW ω₀ j') •
          secondFundamentalForm h (xH ω₀) (α j (xH ω₀)) (α j' (xH ω₀)) from
      funext fun ω₀ ↦ stepErrC_apply ..]
    exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      Finset.stronglyMeasurable_fun_sum (Finset.univ.erase j) fun j' _ ↦
        ((hdw_m j).mul (hdw_m j')).stronglyMeasurable.fun_smul
          (hc (cont_sff_pair hr (hL.continuousOn_α j) (hL.continuousOn_α j')))).fun_const_smul _
  have hD : StronglyMeasurable (stepErrD h αs α W T M x₀ k) := by
    let ufn : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)) := fun x ↦
      αs x + stratToItoTanDrift h α x
    have huc : ContinuousOn ufn (zeroLocus h) := hL.continuousOn_αs.add (by
      rw [stratToItoTanDrift_def]; exact ((contDiffOn_tangentProj hr.contDiff).continuousOn.mono
        hr.zeroLocus_subset_fullRankLocus).clm_apply hL.continuousOn_αd)
    rw [show stepErrD h αs α W T M x₀ k = fun ω₀ ↦
        δ • ∑ j : Fin d, ΔW ω₀ j • secondFundamentalForm h (xH ω₀) (ufn (xH ω₀)) (α j (xH ω₀)) +
        ((1 / 2 : ℝ) * δ ^ 2) • secondFundamentalForm h (xH ω₀) (ufn (xH ω₀)) (ufn (xH ω₀)) from
      funext fun ω₀ ↦ stepErrD_apply ..]
    exact ((Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hdw_m j).stronglyMeasurable.fun_smul
        (hc (cont_sff_pair hr huc (hL.continuousOn_α j)))).fun_const_smul
      δ).fun_add ((hc (cont_sff_pair hr huc huc)).fun_const_smul ((1 / 2 : ℝ) * δ ^ 2))
  exact ⟨hA, hB, hC, hD⟩

/-! ### 2. Martingale-difference maximal bounds for `stepErrB`, `stepErrC`, and `stepErrD` -/

/-- `stepErrB` forms a martingale difference sequence with respect to `gridFiltration ℱ T M`. -/
theorem isMartingaleDifference_stepErrB (hr : IsRegularZeroLocus h) {L₁ L₂ L₃ L C : ℝ}
    (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (T : ℝ≥0) (M : ℕ) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀) :
    IsMartingaleDifference (stepErrB h αs α W T M x₀) (gridFiltration ℱ T M) P := by
  have := hW.isProbabilityMeasure; let δ := (gridStep T M : ℝ)
  let ξ k (j : Fin d) ω₀ := (W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) ^ 2 - δ
  let g k (j : Fin d) ω₀ := (1 / 2 : ℝ) • secondFundamentalForm h
    (expEMIterate h αs α W T M x₀ k ω₀) (α j (expEMIterate h αs α W T M x₀ k ω₀))
    (α j (expEMIterate h αs α W T M x₀ k ω₀))
  have hmd := (md_sum_smul hW T M ξ g (fun _ ↦ (1 / 2 : ℝ) * (approxConstC2 m L₁ L₂ * C * C))
    (fun k j ↦ (((measurable_pi_apply j).pow_const 2).sub measurable_const).comp
      (comap_measurable fun ω₀ l ↦ W l (gridPt T M (k + 1)) ω₀ - W l (gridPt T M k) ω₀))
    (fun k j ↦ (gaussian_gridSub_moments hW T M k j).2.1.sub (memLp_const δ))
    (fun k j ↦ by
      obtain ⟨h2, _, _, _, _, hm2, _, _⟩ := gaussian_gridSub_moments hW T M k j
      rw [integral_sub h2.integrable_sq (integrable_const δ), hm2, integral_const, probReal_univ,
        one_smul, sub_self])
    (fun k j ↦ (stronglyMeasurable_comp_expEMIterate_on hr hL T M hx₀_mem hx₀ hW.2.2.1
      (cont_sff_pair hr (hL.continuousOn_α j) (hL.continuousOn_α j)) k).const_smul (1 / 2 : ℝ))
    (fun k j ω₀ ↦ by
      have hx := expEMIterate_mem_zeroLocus (αs := αs) (α := α) (W := W) T M (hx₀_mem ω₀) k
      dsimp only [g]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left
        (norm_sff_bd hc hb hx (hC.norm_α_le hx j) (hC.norm_α_le hx j)) (by norm_num))).1
  rwa [show stepErrB h αs α W T M x₀ = fun k ω₀ ↦ ∑ j : Fin d, ξ k j ω₀ • g k j ω₀ from by
    funext k ω₀; rw [stepErrB_apply]; dsimp only [ξ, g]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm, ← smul_smul]]

private lemma isMartingaleDifference_ite_lt {T : ℝ≥0} (M : ℕ)
    {d_seq : ℕ → Ω → EuclideanSpace ℝ (Fin (n + m))}
      (hd : IsMartingaleDifference d_seq (gridFiltration ℱ T M) P) :
    IsMartingaleDifference (fun k ω₀ ↦ if k < M then d_seq k ω₀ else 0)
      (gridFiltration ℱ T M) P := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ by split_ifs; exacts [hd.stronglyMeasurable_succ k, stronglyMeasurable_const],
    fun k ↦ by split_ifs; exacts [hd.integrable k, integrable_zero _ _ _], fun k ↦ ?_⟩
  split_ifs; exacts [hd.condExp_ae_eq_zero k, by
    change P[(0 : Ω → EuclideanSpace ℝ (Fin (n + m))) | ℱ (gridPt T M k)] =ᵐ[P] 0; rw
      [condExp_zero]]

/-- Truncated (`k < M`) martingale-difference form of `stepErrB`. -/
theorem isMartingaleDifference_ite_stepErrB (hr : IsRegularZeroLocus h) {L₁ L₂ L₃ L C : ℝ}
    (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (T : ℝ≥0) (M : ℕ) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀) :
    IsMartingaleDifference (fun k ω₀ ↦ if k < M then stepErrB h αs α W T M x₀ k ω₀ else 0)
      (gridFiltration ℱ T M) P :=
  isMartingaleDifference_ite_lt M
    (isMartingaleDifference_stepErrB hr hc hb hL hC hW T M hx₀_mem hx₀)

/-- Stepwise $L^2$ expectation bound for `stepErrB`: `E[‖E^b_k‖²] ≤ (1/2) d (C₂ C²)² δ²`. -/
theorem integral_sq_stepErrB_le (hr : IsRegularZeroLocus h) {L₁ L₂ L₃ L C : ℝ}
    (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (T : ℝ≥0) (M : ℕ) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀)
    (k : ℕ) :
    MemLp (stepErrB h αs α W T M x₀ k) 2 P ∧
      ∫ ω₀, ‖stepErrB h αs α W T M x₀ k ω₀‖ ^ 2 ∂P ≤
        (1 / 2 : ℝ) * (d : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * (gridStep T M : ℝ) ^ 2 := by
  have := hW.isProbabilityMeasure; let δ := (gridStep T M : ℝ)
  have hd := isMartingaleDifference_stepErrB hr hc hb hL hC hW T M hx₀_mem hx₀
  have hC2_nn := approxConstC2_nonneg m ((hasNormalCoercivity_iff h L₁).1 hc).1.le
    ((hasHigherDerivBounds_iff h L₂ L₃).1 hb).1.le
  let ξ (j : Fin d) ω₀ := (W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) ^ 2 - δ
  let g (j : Fin d) ω₀ := (1 / 2 : ℝ) • secondFundamentalForm h
    (expEMIterate h αs α W T M x₀ k ω₀) (α j (expEMIterate h αs α W T M x₀ k ω₀))
    (α j (expEMIterate h αs α W T M x₀ k ω₀))
  have hst := gridPt_monotone T M (Nat.le_succ k)
  have hξ_lp : ∀ j, MemLp (ξ j) 2 P := fun j ↦
    (gaussian_gridSub_moments hW T M k j).2.1.sub (memLp_const δ)
  have hg_sm : ∀ j, StronglyMeasurable[ℱ (gridPt T M k)] (g j) := fun j ↦
    (stronglyMeasurable_comp_expEMIterate_on hr hL T M hx₀_mem hx₀ hW.2.2.1
      (cont_sff_pair hr (hL.continuousOn_α j) (hL.continuousOn_α j)) k).const_smul (1 / 2 : ℝ)
  have hg_bd : ∀ j ω₀, ‖g j ω₀‖ ≤ (1 / 2 : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) := fun j ω₀ ↦ by
    have hx := expEMIterate_mem_zeroLocus (αs := αs) (α := α) (W := W) T M (hx₀_mem ω₀) k
    dsimp only [g]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simpa [mul_assoc, sq] using mul_le_mul_of_nonneg_left
      (norm_sff_bd hc hb hx (hC.norm_α_le hx j) (hC.norm_α_le hx j)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hnorm_eq : (fun ω₀ ↦ ‖stepErrB h αs α W T M x₀ k ω₀‖ ^ 2) = fun ω₀ ↦
      ∑ j : Fin d, ∑ j' : Fin d, (ξ j ω₀ * ξ j' ω₀) * inner ℝ (g j ω₀) (g j' ω₀) := by
    ext ω₀
    rw [show stepErrB h αs α W T M x₀ k ω₀ = ∑ j : Fin d, ξ j ω₀ • g j ω₀ from by
        rw [stepErrB_apply]; dsimp only [ξ, g]; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm, ← smul_smul],
      ← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ (inner_sum ..).trans (Finset.sum_congr rfl fun j' _ ↦ by
      rw [real_inner_smul_left, real_inner_smul_right]; ring)
  have hterm_int : ∀ j j',
      Integrable (fun ω₀ ↦ (ξ j ω₀ * ξ j' ω₀) * inner ℝ (g j ω₀) (g j' ω₀)) P := fun j j' ↦ by
    have hξp := (hξ_lp j).integrable_mul (hξ_lp j')
    refine (hξp.norm.const_mul (((1 / 2 : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2)) ^ 2)).mono'
      (hξp.aestronglyMeasurable.mul
        (((hg_sm j).mono (ℱ.le _)).inner ((hg_sm j').mono (ℱ.le _))).aestronglyMeasurable)
      (.of_forall fun ω₀ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hin : |inner ℝ (g j ω₀) (g j' ω₀)| ≤
        ((1 / 2 : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2)) ^ 2 := (abs_real_inner_le_norm _ _).trans
      (by rw [sq]; exact mul_le_mul (hg_bd j ω₀) (hg_bd j' ω₀) (norm_nonneg _) (by positivity))
    exact mul_comm |ξ j ω₀ * ξ j' ω₀| _ ▸ mul_le_mul_of_nonneg_left hin (abs_nonneg _)
  have hlp : MemLp (stepErrB h αs α W T M x₀ k) 2 P := (memLp_two_iff_integrable_sq_norm
    ((hd.stronglyMeasurable_succ k).mono (ℱ.le _)).aestronglyMeasurable).2 (by
      rw [hnorm_eq]; exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun j' _ ↦
        hterm_int j j')
  refine ⟨hlp, ?_⟩
  have hterm_eval : ∀ j j', ∫ ω₀, (ξ j ω₀ * ξ j' ω₀) * inner ℝ (g j ω₀) (g j' ω₀) ∂P =
      (∫ ω₀, ξ j ω₀ * ξ j' ω₀ ∂P) * ∫ ω₀, inner ℝ (g j ω₀) (g j' ω₀) ∂P := fun j j' ↦ by
    let ΔWvec : Ω → Fin d → ℝ := fun ω₀ l ↦ W l (gridPt T M (k + 1)) ω₀ - W l (gridPt T M k) ω₀
    have hm1 : Measurable[MeasurableSpace.comap ΔWvec inferInstance] (fun ω₀ ↦ ξ j ω₀ * ξ j' ω₀) :=
      ((((measurable_pi_apply j).pow_const 2).sub measurable_const).comp
        (comap_measurable ΔWvec)).mul ((((measurable_pi_apply j').pow_const 2).sub
          measurable_const).comp (comap_measurable ΔWvec))
    exact ((IndepFun_iff_Indep _ _ P).2 (indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (hW.2.2.2 hst).2 hm1.comap_le)
      ((hg_sm j).inner (hg_sm j')).measurable.comap_le)).integral_fun_mul_eq_mul_integral
      ((hξ_lp j).integrable_mul (hξ_lp j')).1
      (((hg_sm j).mono (ℱ.le _)).inner ((hg_sm j').mono (ℱ.le _))).aestronglyMeasurable
  rw [hnorm_eq, integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum _ fun j' _ ↦
    hterm_int j j']
  have hrow : ∀ j : Fin d,
      (∫ ω₀, ∑ j' : Fin d, (ξ j ω₀ * ξ j' ω₀) * inner ℝ (g j ω₀) (g j' ω₀) ∂P) ≤
        (1 / 2 : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * δ ^ 2 := fun j ↦ by
    rw [integral_finsetSum _ fun j' _ ↦ hterm_int j j',
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hoff : ∑ j' ∈ Finset.univ.erase j,
        ∫ ω₀, (ξ j ω₀ * ξ j' ω₀) * inner ℝ (g j ω₀) (g j' ω₀) ∂P = 0 :=
      Finset.sum_eq_zero fun j' hj' ↦ by
        have hind := ((hW.2.2.2 hst).1.indepFun (Finset.ne_of_mem_erase hj').symm).comp
          (φ := fun x : ℝ ↦ x ^ 2 - δ) (ψ := fun x : ℝ ↦ x ^ 2 - δ)
          ((measurable_id.pow_const 2).sub measurable_const)
          ((measurable_id.pow_const 2).sub measurable_const)
        obtain ⟨h2, _, _, _, _, hm2, _, _⟩ := gaussian_gridSub_moments hW T M k j
        have hz : ∫ ω₀, ξ j ω₀ ∂P = 0 := by
          rw [integral_sub h2.integrable_sq (integrable_const δ), hm2, integral_const,
            probReal_univ, one_smul, sub_self]
        rw [hterm_eval j j', show (fun ω₀ ↦ ξ j ω₀ * ξ j' ω₀) = fun ω₀ ↦
            ((fun x : ℝ ↦ x ^ 2 - δ) ∘ fun ω ↦
              W j (gridPt T M (k + 1)) ω - W j (gridPt T M k) ω) ω₀ *
            ((fun x : ℝ ↦ x ^ 2 - δ) ∘ fun ω ↦
              W j' (gridPt T M (k + 1)) ω - W j' (gridPt T M k) ω) ω₀ from rfl,
          hind.integral_fun_mul_eq_mul_integral (hξ_lp j).aestronglyMeasurable
            (hξ_lp j').aestronglyMeasurable]
        change (∫ ω₀, ξ j ω₀ ∂P) * _ * _ = 0; rw [hz, zero_mul, zero_mul]
    rw [hoff, add_zero, hterm_eval j j, show ∫ ω₀, ξ j ω₀ * ξ j ω₀ ∂P = 2 * δ ^ 2 by
      simpa only [ξ, sq] using (gaussian_gridSub_moments hW T M k j).2.2.2.2.2.2.1]
    have hdiag_g : ∫ ω₀, inner ℝ (g j ω₀) (g j ω₀) ∂P ≤
        (1 / 4 : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 := by
      simp_rw [real_inner_self_eq_norm_sq]
      have hg_int : Integrable (fun ω₀ ↦ ‖g j ω₀‖ ^ 2) P := (integrable_const _).mono'
        (((hg_sm j).mono (ℱ.le _)).norm.pow 2).aestronglyMeasurable (.of_forall fun ω₀ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hg_bd j ω₀))
      exact (integral_mono hg_int (integrable_const _) fun ω₀ ↦
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hg_bd j ω₀)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul]; ring)
    exact (mul_le_mul_of_nonneg_left hdiag_g (by positivity)).trans_eq (by ring)
  calc ∑ j : Fin d, _ ≤ ∑ _j : Fin d, (1 / 2 : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * δ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hrow j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Maximal $L^2$ bound (`eq:c1`) for `stepErrB`: `Δ_b ≤ 2 d (C₂ C²)² T δ`. -/
theorem integral_sq_partialSups_stepErrB_le (hr : IsRegularZeroLocus h) {L₁ L₂ L₃ L C : ℝ}
    (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (T : ℝ≥0) {M : ℕ} (hM : 0 < M) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) :
    Integrable (fun ω₀ ↦
        (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrB h αs α W T M x₀ k ω'‖)
          M ω₀) ^ 2) P ∧
      ∫ ω₀, (partialSups (fun m' ω' ↦
          ‖∑ k ∈ Finset.range m', stepErrB h αs α W T M x₀ k ω'‖) M ω₀) ^ 2 ∂P ≤
        2 * (d : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * (T : ℝ) * (gridStep T M : ℝ) := by
  have := hW.isProbabilityMeasure
  have hstep := integral_sq_stepErrB_le hr hc hb hL hC hW T M hx₀_mem hx₀
  have h := doob_mul_gridStep hM ((1 / 2 : ℝ) * (d : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2)
    (isMartingaleDifference_stepErrB hr hc hb hL hC hW T M hx₀_mem hx₀)
    (fun k ↦ (hstep k).1) (fun k ↦ (hstep k).2)
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- `stepErrC` forms a martingale difference sequence with respect to `gridFiltration ℱ T M`. -/
theorem isMartingaleDifference_stepErrC (hr : IsRegularZeroLocus h) {L₁ L₂ L₃ L C : ℝ}
    (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (T : ℝ≥0) (M : ℕ) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀) :
    IsMartingaleDifference (stepErrC h αs α W T M x₀) (gridFiltration ℱ T M) P := by
  have := hW.isProbabilityMeasure
  let ξ k (p : Fin d × Fin d) ω₀ := if p.1 = p.2 then 0 else
    (W p.1 (gridPt T M (k + 1)) ω₀ - W p.1 (gridPt T M k) ω₀) *
      (W p.2 (gridPt T M (k + 1)) ω₀ - W p.2 (gridPt T M k) ω₀)
  let g k (p : Fin d × Fin d) ω₀ := (1 / 2 : ℝ) • secondFundamentalForm h
    (expEMIterate h αs α W T M x₀ k ω₀) (α p.1 (expEMIterate h αs α W T M x₀ k ω₀))
    (α p.2 (expEMIterate h αs α W T M x₀ k ω₀))
  have hmd := (md_sum_smul hW T M ξ g (fun _ ↦ (1 / 2 : ℝ) * (approxConstC2 m L₁ L₂ * C * C))
    (fun k p ↦ by
      dsimp only [ξ]; split_ifs
      · exact measurable_const
      · exact ((measurable_pi_apply p.1).mul (measurable_pi_apply p.2)).comp
          (comap_measurable fun ω₀ l ↦ W l (gridPt T M (k + 1)) ω₀ - W l (gridPt T M k) ω₀))
    (fun k p ↦ by
      dsimp only [ξ]; split_ifs
      · exact memLp_const 0
      · have h1 := gaussian_gridSub_moments hW T M k p.1
        have h2 := gaussian_gridSub_moments hW T M k p.2
        refine ((h1.2.1.add h2.2.1).const_mul (1 / 2 : ℝ)).mono'
          (h1.1.aestronglyMeasurable.mul h2.1.aestronglyMeasurable) (.of_forall fun ω₀ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have hq := two_mul_le_add_sq |W p.1 (gridPt T M (k + 1)) ω₀ - W p.1 (gridPt T M k) ω₀|
              |W p.2 (gridPt T M (k + 1)) ω₀ - W p.2 (gridPt T M k) ω₀|
            simp only [sq_abs] at hq; dsimp only [Pi.mul_apply, Pi.add_apply]; linarith))
    (fun k p ↦ by
      dsimp only [ξ]; split_ifs with hp
      · simp
      · have hind := (hW.2.2.2 (gridPt_monotone T M (Nat.le_succ k))).1.indepFun hp
        have h1 := gaussian_gridSub_moments hW T M k p.1
        have h2 := gaussian_gridSub_moments hW T M k p.2
        rw [hind.integral_fun_mul_eq_mul_integral h1.1.aestronglyMeasurable
          h2.1.aestronglyMeasurable, h1.2.2.2.2.1, zero_mul])
    (fun k p ↦ (stronglyMeasurable_comp_expEMIterate_on hr hL T M hx₀_mem hx₀ hW.2.2.1
      (cont_sff_pair hr (hL.continuousOn_α p.1) (hL.continuousOn_α p.2)) k).const_smul (1 / 2 : ℝ))
    (fun k p ω₀ ↦ by
      have hx := expEMIterate_mem_zeroLocus (αs := αs) (α := α) (W := W) T M (hx₀_mem ω₀) k
      dsimp only [g]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (norm_sff_bd hc hb hx
        (hC.norm_α_le hx p.1) (hC.norm_α_le hx p.2)) (by norm_num))).1
  rwa [show stepErrC h αs α W T M x₀ = fun k ω₀ ↦ ∑ p : Fin d × Fin d, ξ k p ω₀ • g k p ω₀ from by
    funext k ω₀; rw [stepErrC_apply]; dsimp only [ξ, g]; rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne rfl)), zero_smul, zero_add, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j' hj' ↦ by
      rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim ((Finset.ne_of_mem_erase hj').symm heq)),
        smul_smul, mul_comm, ← smul_smul]]

/-- Truncated (`k < M`) martingale-difference form of `stepErrC`. -/
theorem isMartingaleDifference_ite_stepErrC (hr : IsRegularZeroLocus h) {L₁ L₂ L₃ L C : ℝ}
    (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (T : ℝ≥0) (M : ℕ) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀) :
    IsMartingaleDifference (fun k ω₀ ↦ if k < M then stepErrC h αs α W T M x₀ k ω₀ else 0)
      (gridFiltration ℱ T M) P :=
  isMartingaleDifference_ite_lt M
    (isMartingaleDifference_stepErrC hr hc hb hL hC hW T M hx₀_mem hx₀)

/-- Maximal $L^2$ bound (`eq:c2`) for `stepErrC`: `Δ_c ≤ d⁴ (C₂ C²)² T δ`. -/
theorem integral_sq_partialSups_stepErrC_le (hr : IsRegularZeroLocus h) {L₁ L₂ L₃ L C : ℝ}
    (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (T : ℝ≥0) {M : ℕ} (hM : 0 < M) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) :
    Integrable (fun ω₀ ↦
        (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrC h αs α W T M x₀ k ω'‖)
          M ω₀) ^ 2) P ∧
      ∫ ω₀, (partialSups (fun m' ω' ↦
          ‖∑ k ∈ Finset.range m', stepErrC h αs α W T M x₀ k ω'‖) M ω₀) ^ 2 ∂P ≤
        (d : ℝ) ^ 4 * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * (T : ℝ) * (gridStep T M : ℝ) := by
  have := hW.isProbabilityMeasure
  have hd := isMartingaleDifference_stepErrC hr hc hb hL hC hW T M hx₀_mem hx₀
  have hC2_nn := approxConstC2_nonneg m ((hasNormalCoercivity_iff h L₁).1 hc).1.le
    ((hasHigherDerivBounds_iff h L₂ L₃).1 hb).1.le
  have hstep : ∀ k, MemLp (stepErrC h αs α W T M x₀ k) 2 P ∧
      ∫ ω₀, ‖stepErrC h αs α W T M x₀ k ω₀‖ ^ 2 ∂P ≤
        (1 / 4 : ℝ) * (d : ℝ) ^ 4 * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * (gridStep T M : ℝ) ^ 2 :=
      fun k ↦ by
    let ΔW (j : Fin d) ω₀ := W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀
    let maj ω₀ := (1 / 4 : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * (d : ℝ) ^ 2 *
      ∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j, (ΔW j ω₀) ^ 2 * (ΔW j' ω₀) ^ 2
    have hpair : ∀ j, ∀ j' ∈ Finset.univ.erase j,
        Integrable (fun ω₀ ↦ (ΔW j ω₀) ^ 2 * (ΔW j' ω₀) ^ 2) P ∧
          ∫ ω₀, (ΔW j ω₀) ^ 2 * (ΔW j' ω₀) ^ 2 ∂P = (gridStep T M : ℝ) ^ 2 := fun j j' hj' ↦ by
      have hind := ((hW.2.2.2 (gridPt_monotone T M (Nat.le_succ k))).1.indepFun
        (Finset.ne_of_mem_erase hj').symm).comp
        (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      have h1 := gaussian_gridSub_moments hW T M k j
      have h2 := gaussian_gridSub_moments hW T M k j'
      refine ⟨h1.2.1.integrable_mul h2.2.1, ?_⟩
      have heval := hind.integral_fun_mul_eq_mul_integral h1.2.1.aestronglyMeasurable
        h2.2.1.aestronglyMeasurable
      simp only [Function.comp_def, id_eq, Nat.succ_eq_add_one] at heval
      exact heval.trans (by rw [h1.2.2.2.2.2.1, h2.2.2.2.2.2.1, sq])
    have hmaj_int : Integrable maj P := (integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun j' hj' ↦ (hpair j j' hj').1).const_mul _
    have hpt : ∀ ω₀, ‖stepErrC h αs α W T M x₀ k ω₀‖ ^ 2 ≤ maj ω₀ := fun ω₀ ↦ by
      have hx := expEMIterate_mem_zeroLocus (αs := αs) (α := α) (W := W) T M (hx₀_mem ω₀) k
      rw [stepErrC_apply]; dsimp only
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      have hn_j : ∀ j : Fin d, ‖∑ j' ∈ Finset.univ.erase j, (ΔW j ω₀ * ΔW j' ω₀) •
          secondFundamentalForm h (expEMIterate h αs α W T M x₀ k ω₀)
            (α j (expEMIterate h αs α W T M x₀ k ω₀))
            (α j' (expEMIterate h αs α W T M x₀ k ω₀))‖ ≤
          ∑ j' ∈ Finset.univ.erase j, (approxConstC2 m L₁ L₂ * C ^ 2) * |ΔW j ω₀ * ΔW j' ω₀| :=
        fun j ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun j' _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          have hsff : ‖secondFundamentalForm h (expEMIterate h αs α W T M x₀ k ω₀)
                (α j (expEMIterate h αs α W T M x₀ k ω₀))
                (α j' (expEMIterate h αs α W T M x₀ k ω₀))‖ ≤
              approxConstC2 m L₁ L₂ * C ^ 2 := by
            simpa [mul_assoc, sq] using
              norm_sff_bd hc hb hx (hC.norm_α_le hx j) (hC.norm_α_le hx j')
          exact mul_le_mul_of_nonneg_right hsff (abs_nonneg _))
      have hn : ‖∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j, (ΔW j ω₀ * ΔW j' ω₀) •
          secondFundamentalForm h (expEMIterate h αs α W T M x₀ k ω₀)
            (α j (expEMIterate h αs α W T M x₀ k ω₀))
            (α j' (expEMIterate h αs α W T M x₀ k ω₀))‖ ≤
          (approxConstC2 m L₁ L₂ * C ^ 2) * ∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j,
            |ΔW j ω₀ * ΔW j' ω₀| := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hn_j j).trans_eq ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
      have hsq1 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).2 hn
      have hcs_out : (∑ j : Fin d, ∑ j' ∈ Finset.univ.erase j, |ΔW j ω₀ * ΔW j' ω₀|) ^ 2 ≤
          (d : ℝ) * ∑ j : Fin d, (∑ j' ∈ Finset.univ.erase j, |ΔW j ω₀ * ΔW j' ω₀|) ^ 2 := by
        simpa only [Finset.card_univ, Fintype.card_fin] using sq_sum_le_card_mul_sum_sq
          (s := Finset.univ)
          (f := fun j : Fin d ↦ ∑ j' ∈ Finset.univ.erase j, |ΔW j ω₀ * ΔW j' ω₀|)
      have hcs_in : ∀ j : Fin d, (∑ j' ∈ Finset.univ.erase j, |ΔW j ω₀ * ΔW j' ω₀|) ^ 2 ≤
          (d : ℝ) * ∑ j' ∈ Finset.univ.erase j, (ΔW j ω₀) ^ 2 * (ΔW j' ω₀) ^ 2 := fun j ↦ by
        have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase j)
          (f := fun j' ↦ |ΔW j ω₀ * ΔW j' ω₀|)
        simp only [sq_abs, mul_pow] at h1
        have hcard : ((Finset.univ.erase j : Finset (Fin d)).card : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast (Finset.card_erase_le : (Finset.univ.erase j).card ≤
            (Finset.univ : Finset (Fin d)).card).trans_eq (Fintype.card_fin d)
        exact h1.trans (mul_le_mul_of_nonneg_right hcard
          (Finset.sum_nonneg fun _ _ ↦ by positivity))
      have htot := hcs_out.trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ hcs_in j) (Nat.cast_nonneg d))
      rw [← Finset.mul_sum, ← mul_assoc, ← sq] at htot
      dsimp only [maj]
      nlinarith [mul_le_mul_of_nonneg_left htot
        (sq_nonneg (approxConstC2 m L₁ L₂ * C ^ 2))]
    have hsm_k := (hd.stronglyMeasurable_succ k).mono (ℱ.le _)
    have hlp : MemLp (stepErrC h αs α W T M x₀ k) 2 P :=
      (memLp_two_iff_integrable_sq_norm hsm_k.aestronglyMeasurable).2 (hmaj_int.mono'
        (hsm_k.norm.pow 2).aestronglyMeasurable
        (.of_forall fun ω₀ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω₀))
    refine ⟨hlp, (integral_mono hlp.norm.integrable_sq hmaj_int hpt).trans ?_⟩
    dsimp only [maj]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum _ fun j' hj' ↦ (hpair j j' hj').1]
    have hrow : ∀ j : Fin d,
        ∫ ω₀, ∑ j' ∈ Finset.univ.erase j, (ΔW j ω₀) ^ 2 * (ΔW j' ω₀) ^ 2 ∂P ≤
          (d : ℝ) * (gridStep T M : ℝ) ^ 2 := fun j ↦ by
      rw [integral_finsetSum _ fun j' hj' ↦ (hpair j j' hj').1]
      refine (Finset.sum_congr rfl fun j' hj' ↦ (hpair j j' hj').2).trans_le ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.erase j : Finset (Fin d)).card : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (Finset.card_erase_le : (Finset.univ.erase j).card ≤
          (Finset.univ : Finset (Fin d)).card).trans_eq (Fintype.card_fin d)
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have hinner : ∑ j : Fin d, ∫ ω₀, ∑ j' ∈ Finset.univ.erase j, (ΔW j ω₀) ^ 2 * (ΔW j' ω₀) ^ 2 ∂P ≤
        (d : ℝ) ^ 2 * (gridStep T M : ℝ) ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ hrow j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
  have h := doob_mul_gridStep hM ((1 / 4 : ℝ) * (d : ℝ) ^ 4 * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2)
    hd (fun k ↦ (hstep k).1) (fun k ↦ (hstep k).2)
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- Higher-order $O(δ²)$ bound for `stepErrD`: `Δ_d ≤ (32 d² T + 8 T²) (C₂ C²)² δ²`. -/
theorem integral_sq_partialSups_stepErrD_le (hr : IsRegularZeroLocus h) {L₁ L₂ L₃ L C : ℝ}
    (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (T : ℝ≥0) {M : ℕ} (hM : 0 < M) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) :
    Integrable (fun ω₀ ↦
        (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrD h αs α W T M x₀ k ω'‖)
          M ω₀) ^ 2) P ∧
      ∫ ω₀, (partialSups (fun m' ω' ↦
          ‖∑ k ∈ Finset.range m', stepErrD h αs α W T M x₀ k ω'‖) M ω₀) ^ 2 ∂P ≤
        (32 * (d : ℝ) ^ 2 * (T : ℝ) + 8 * (T : ℝ) ^ 2) * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 *
          (gridStep T M : ℝ) ^ 2 := by
  have := hW.isProbabilityMeasure; let δ := (gridStep T M : ℝ)
  have hC2_nn := approxConstC2_nonneg m ((hasNormalCoercivity_iff h L₁).1 hc).1.le
    ((hasHigherDerivBounds_iff h L₂ L₃).1 hb).1.le
  have hM_δ := mul_gridStep_eq T hM
  let ufn : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m)) := fun x ↦
    αs x + stratToItoTanDrift h α x
  have hufn_cont : ContinuousOn ufn (zeroLocus h) := hL.continuousOn_αs.add (by
    rw [stratToItoTanDrift_def]
    exact ((contDiffOn_tangentProj hr.contDiff).continuousOn.mono
      hr.zeroLocus_subset_fullRankLocus).clm_apply hL.continuousOn_αd)
  have hufn_bd : ∀ x ∈ zeroLocus h, ‖ufn x‖ ≤ 2 * C := fun x hx ↦ by
    dsimp only [ufn]; rw [stratToItoTanDrift_def]
    exact (norm_add_le _ _).trans (by
      linarith [hC.norm_αs_le hx, (norm_tangentProj_le h x _).trans (hC.norm_αd_le hx)])
  let d₁ k ω₀ := ∑ j : Fin d, (W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) •
    (δ • secondFundamentalForm h (expEMIterate h αs α W T M x₀ k ω₀)
      (ufn (expEMIterate h αs α W T M x₀ k ω₀)) (α j (expEMIterate h αs α W T M x₀ k ω₀)))
  let d₂ k ω₀ := ((1 / 2 : ℝ) * δ ^ 2) • secondFundamentalForm h
    (expEMIterate h αs α W T M x₀ k ω₀) (ufn (expEMIterate h αs α W T M x₀ k ω₀))
    (ufn (expEMIterate h αs α W T M x₀ k ω₀))
  obtain ⟨hd₁_md, hd₁_lp⟩ := md_sum_smul hW T M
    (fun k j ω₀ ↦ W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀)
    (fun k j ω₀ ↦ δ • secondFundamentalForm h (expEMIterate h αs α W T M x₀ k ω₀)
      (ufn (expEMIterate h αs α W T M x₀ k ω₀)) (α j (expEMIterate h αs α W T M x₀ k ω₀)))
    (fun _ ↦ 2 * approxConstC2 m L₁ L₂ * C ^ 2 * δ)
    (fun k j ↦ (measurable_pi_apply j).comp
      (comap_measurable fun ω₀ l ↦ W l (gridPt T M (k + 1)) ω₀ - W l (gridPt T M k) ω₀))
    (fun k j ↦ (gaussian_gridSub_moments hW T M k j).1)
    (fun k j ↦ (gaussian_gridSub_moments hW T M k j).2.2.2.2.1)
    (fun k j ↦ (stronglyMeasurable_comp_expEMIterate_on hr hL T M hx₀_mem hx₀ hW.2.2.1
      (cont_sff_pair hr hufn_cont (hL.continuousOn_α j)) k).const_smul δ)
    (fun k j ω₀ ↦ by
      have hx := expEMIterate_mem_zeroLocus (αs := αs) (α := α) (W := W) T M (hx₀_mem ω₀) k
      rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (norm_sff_bd hc hb hx (hufn_bd _ hx)
        (hC.norm_α_le hx j)) (NNReal.coe_nonneg _)).trans_eq (by ring))
  have hd₁_step : ∀ k, ∫ ω₀, ‖d₁ k ω₀‖ ^ 2 ∂P ≤
      (4 * (d : ℝ) ^ 2 * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * δ) * δ ^ 2 := fun k ↦ by
    let maj ω₀ := 4 * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * δ ^ 2 * (d : ℝ) *
      ∑ j : Fin d, (W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) ^ 2
    have hmaj_int : Integrable maj P := (integrable_finsetSum Finset.univ fun j _ ↦
      (gaussian_gridSub_moments hW T M k j).1.integrable_sq).const_mul _
    have hpt : ∀ ω₀, ‖d₁ k ω₀‖ ^ 2 ≤ maj ω₀ := fun ω₀ ↦ by
      have hx := expEMIterate_mem_zeroLocus (αs := αs) (α := α) (W := W) T M (hx₀_mem ω₀) k
      have hn : ‖d₁ k ω₀‖ ≤ (2 * approxConstC2 m L₁ L₂ * C ^ 2 * δ) *
          ∑ j : Fin d, |W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀| :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _),
            mul_comm]
          exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
            (norm_sff_bd hc hb hx (hufn_bd _ hx) (hC.norm_α_le hx j))
            (NNReal.coe_nonneg _)).trans_eq (by ring)) (abs_nonneg _)).trans_eq
          (Finset.mul_sum _ _ _).symm)
      have hsq1 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).2 hn
      have hcs := sq_sum_abs_le_card_mul_sum_sq
        (fun j : Fin d ↦ W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀)
      dsimp only [maj]
      nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg (2 * approxConstC2 m L₁ L₂ * C ^ 2 * δ))]
    refine (integral_mono (hd₁_lp k).norm.integrable_sq hmaj_int hpt).trans_eq ?_
    dsimp only [maj]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
        (gaussian_gridSub_moments hW T M k j).1.integrable_sq,
      (Finset.sum_congr rfl fun j _ ↦ (gaussian_gridSub_moments hW T M k j).2.2.2.2.2.1).trans
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])]; ring
  obtain ⟨hint₁, hdoob₁⟩ := doob_mul_gridStep hM
    (4 * (d : ℝ) ^ 2 * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * δ) hd₁_md hd₁_lp hd₁_step
  have hd₂_bd : ∀ k ω₀, ‖d₂ k ω₀‖ ≤ 2 * approxConstC2 m L₁ L₂ * C ^ 2 * δ ^ 2 := fun k ω₀ ↦ by
    have hx := expEMIterate_mem_zeroLocus (αs := αs) (α := α) (W := W) T M (hx₀_mem ω₀) k
    dsimp only [d₂]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_sff_bd hc hb hx (hufn_bd _ hx) (hufn_bd _ hx))
      (by positivity)).trans_eq (by ring)
  have hd_eq : ∀ k ω₀, stepErrD h αs α W T M x₀ k ω₀ = d₁ k ω₀ + d₂ k ω₀ := fun k ω₀ ↦ by
    rw [stepErrD_apply]; dsimp only [d₁, d₂, ufn]; rw [Finset.smul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_comm]
  have hpt : ∀ ω₀, (partialSups (fun m' ω' ↦
        ‖∑ k ∈ Finset.range m', stepErrD h αs α W T M x₀ k ω'‖) M ω₀) ^ 2 ≤
      2 * (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', d₁ k ω'‖) M ω₀) ^ 2 +
        8 * (T : ℝ) ^ 2 * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * δ ^ 2 := fun ω₀ ↦ by
    have hps_le : partialSups (fun m' ω' ↦
          ‖∑ k ∈ Finset.range m', stepErrD h αs α W T M x₀ k ω'‖) M ω₀ ≤
        partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', d₁ k ω'‖) M ω₀ +
          2 * (T : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) * δ := by
      rw [Pi.partialSups_apply]; refine partialSups_le _ M _ fun m' hm' ↦ ?_
      simp_rw [hd_eq]; rw [Finset.sum_add_distrib]
      have h2 : ‖∑ k ∈ Finset.range m', d₂ k ω₀‖ ≤
          2 * (T : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) * δ :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hd₂_bd k ω₀).trans
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm')
                (by positivity)).trans_eq (by rw [show (M : ℝ) *
                  (2 * approxConstC2 m L₁ L₂ * C ^ 2 * δ ^ 2) =
                  2 * ((M : ℝ) * δ) * (approxConstC2 m L₁ L₂ * C ^ 2) * δ by ring, hM_δ])))
      exact (norm_add_le _ _).trans (add_le_add
        (le_partialSups_of_le (fun m₁ ω' ↦ ‖∑ k ∈ Finset.range m₁, d₁ k ω'‖) hm' ω₀) h2)
    have hps_nn := (norm_nonneg _).trans (le_partialSups_of_le (fun m' ω' ↦
      ‖∑ k ∈ Finset.range m', stepErrD h αs α W T M x₀ k ω'‖) (Nat.zero_le M) ω₀)
    have hsq := (sq_le_sq₀ hps_nn (hps_nn.trans hps_le)).2 hps_le
    nlinarith [sq_nonneg (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', d₁ k ω'‖) M ω₀ -
      2 * (T : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) * δ)]
  have hint := integrable_partialSups_sq_of_bound
    (fun k ↦ (stronglyMeasurable_stepErr_ABCD hr hL hW T M hx₀_mem hx₀ k).2.2.2)
    ((hint₁.const_mul 2).add (integrable_const _)) hpt
  refine ⟨hint, (integral_mono hint ((hint₁.const_mul 2).add (integrable_const _)) hpt).trans ?_⟩
  rw [show (fun x ↦ 2 * (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', d₁ k ω'‖) M x) ^ 2) +
      (fun _ ↦ 8 * (T : ℝ) ^ 2 * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * δ ^ 2) = fun ω₀ ↦
      2 * (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', d₁ k ω'‖) M ω₀) ^ 2 +
        8 * (T : ℝ) ^ 2 * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * δ ^ 2 from rfl,
    integral_add (f := fun ω₀ ↦
        2 * (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', d₁ k ω'‖) M ω₀) ^ 2)
      (g := fun _ ↦ 8 * (T : ℝ) ^ 2 * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * δ ^ 2)
      (hint₁.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  nlinarith [hdoob₁]

end MartingaleBounds

end Papers.arxiv_2504_12631
