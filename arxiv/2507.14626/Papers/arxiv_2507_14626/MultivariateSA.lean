module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.StochasticApproxCore
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Multivariate Stochastic Approximation Engine (Duflo Theorem 2.2.12)

Formalizes the multivariate stochastic approximation prerequisites for Duflo's Theorem 2.2.12
(Theorem 2.2.12 of Duflo 1997, cited in Section 4.1 of Podder–Roy) in `EuclideanSpace ℝ (Fin d)`
for arbitrary `d : ℕ`, without assuming `L²` integrability of `A 1`, global integrability of
`B n`, positive semidefiniteness of `Γ xStar`, or global measurability of `Γ`:

1. Automatic integrability of `B (n + 1)`, `L²` integrability and martingale-difference property
   of the shifted noise `Z m := B (m + 2) - F (A (m + 1))`, and conditional covariance identities.
2. Almost-sure convergence `A n → xStar` via `𝒢 1`-adapted stopping localization and
   Robbins–Siegmund (`IsAlmostSupermartingale.ae_summable_and_exists_tendsto`).
3. Automatic positive semidefiniteness of the limiting covariance matrix `Γ xStar`.
4. Second-order Taylor remainder bound, stopped second-moment bound on good tail prefixes,
   iterated contraction-product decomposition, and subcritical almost-sure convergence rate
   `n^τ (A n - xStar) → W` when `0 < τ < 1 / 2`.

## Main declarations

* `Papers.arxiv_2507_14626.dufloShiftFiltration`,
  `Papers.arxiv_2507_14626.duflo_integrable_B_succ`,
  `Papers.arxiv_2507_14626.duflo_noise_memLp_two`,
  `Papers.arxiv_2507_14626.duflo_noise_isMartingaleDifference`,
  `Papers.arxiv_2507_14626.duflo_noise_condExp_inner_sq`,
  `Papers.arxiv_2507_14626.duflo_noise_condExp_sq_eq_trace`.
* `Papers.arxiv_2507_14626.duflo_sa_a_s_converges`,
  `Papers.arxiv_2507_14626.duflo_cov_posSemidef_of_tendsto`,
  `Papers.arxiv_2507_14626.duflo_cov_posSemidef`.
* `Papers.arxiv_2507_14626.duflo_taylor_quad_bound`,
  `Papers.arxiv_2507_14626.duflo_goodTailPrefix`,
  `Papers.arxiv_2507_14626.duflo_stoppedSqNormIntegral_closed_bound`,
  `Papers.arxiv_2507_14626.duflo_sa_iterated_eq`,
  `Papers.arxiv_2507_14626.duflo_sa_rate_ae_of_lt_half`.

## Source correspondence

* `Revision_first_draft.tex`:
  - Theorem 2.2.12 of Duflo (`\label{thm:gen_stoch_approx_dist}`, equations
    `\eqref{eq:gen_stoch_approx_dist}`, `\eqref{eq:main_2_1}`, hypotheses `(H1)`–`(H3)`):
    all declarations in this module, feeding the critical and supercritical CLTs.

## Formalization notes

None in this module; see `Papers/arxiv_2507_14626/README.md` for paper-level statement notes.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Filtration Shift, Integrability, Martingale Noise, and Covariance Identities -/

/-- One-step shifted filtration `(dufloShiftFiltration 𝒢) m = 𝒢 (m + 1)`. -/
def dufloShiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq m := 𝒢 (m + 1)
  mono' _ _ h := 𝒢.mono (Nat.add_le_add_right h 1)
  le' m := 𝒢.le (m + 1)

theorem dufloShiftFiltration_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ mΩ) (m : ℕ) :
    dufloShiftFiltration 𝒢 m = 𝒢 (m + 1) := by
  unfold dufloShiftFiltration; rfl

@[simp]
theorem dufloShiftFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ mΩ) (m : ℕ) :
    dufloShiftFiltration 𝒢 m = 𝒢 (m + 1) :=
  dufloShiftFiltration_def 𝒢 m

private lemma integrable_finset_sum_fun {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sum_fun {ι X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma ae_stronglyMeasurable_comp_F {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d : ℕ} {𝒢 : Filtration ℕ mΩ} {A : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA_adapt : StronglyAdapted 𝒢 A) (hF_cont : Continuous F) (n : ℕ) :
    StronglyMeasurable[𝒢 n] (fun ω ↦ F (A n ω)) :=
  hF_cont.comp_stronglyMeasurable (hA_adapt n)

private lemma duflo_noise_stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d : ℕ} {𝒢 : Filtration ℕ mΩ} {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hF_cont : Continuous F) (n : ℕ) :
    StronglyMeasurable[𝒢 (n + 1)] (fun ω ↦ B (n + 1) ω - F (A n ω)) :=
  (hB_adapt (n + 1)).sub
    ((ae_stronglyMeasurable_comp_F hA_adapt hF_cont n).mono (𝒢.mono (Nat.le_succ n)))

/-- Automatic `L²` integrability of the martingale noise `B (n + 1) - F (A n)` from `(H3)`. -/
theorem duflo_noise_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hF_cont : Continuous F) {a : ℝ} (ha : 0 < a)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P) :
    ∀ n ≥ 1, MemLp (fun ω ↦ B (n + 1) ω - F (A n ω)) 2 P := by
  intro n hn
  have hsm : AEStronglyMeasurable (fun ω ↦ B (n + 1) ω - F (A n ω)) P :=
    ((duflo_noise_stronglyMeasurable hA_adapt hB_adapt hF_cont n).mono
      (𝒢.le (n + 1))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hsm]
  refine ((integrable_const (1 : ℝ)).add (hZ_int n hn)).mono' (hsm.norm.pow 2)
    (ae_of_all _ fun ω ↦ ?_)
  have hnn : 0 ≤ ‖B (n + 1) ω - F (A n ω)‖ := norm_nonneg _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases h1 : ‖B (n + 1) ω - F (A n ω)‖ ≤ 1
  · exact (pow_le_one₀ hnn h1).trans (le_add_of_nonneg_right (Real.rpow_nonneg hnn _))
  · push Not at h1
    have hpow : ‖B (n + 1) ω - F (A n ω)‖ ^ 2 ≤
        ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a) := by
      rw [← Real.rpow_natCast _ 2]
      exact Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num; linarith)
    exact hpow.trans (le_add_of_nonneg_left zero_le_one)

private lemma duflo_integrable_B_succ_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hZ_L2 : ∀ n ≥ 1, MemLp (fun ω ↦ B (n + 1) ω - F (A n ω)) 2 P) :
    ∀ n ≥ 1, Integrable (B (n + 1)) P := by
  intro n hn
  by_contra hnot
  have hcond0 : P[B (n + 1) | 𝒢 n] = 0 := condExp_of_not_integrable hnot
  have hF0 : (fun ω ↦ F (A n ω)) =ᵐ[P] 0 := by
    filter_upwards [hcond_mean n hn] with ω hω; simpa [hcond0] using hω.symm
  have hZ_int := (hZ_L2 n hn).integrable one_le_two
  exact hnot (hZ_int.congr (hF0.mono fun ω hω ↦ by simp [hω]))

/-- Automatic integrability of `B (n + 1)` for all `n ≥ 1` without assuming `B (n + 1) ∈ L¹`. -/
theorem duflo_integrable_B_succ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hF_cont : Continuous F)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    {a : ℝ} (ha : 0 < a)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P) :
    ∀ n ≥ 1, Integrable (B (n + 1)) P :=
  duflo_integrable_B_succ_of_memLp hcond_mean
    (duflo_noise_memLp_two hA_adapt hB_adapt hF_cont ha hZ_int)

private lemma duflo_noise_isMartingaleDifference_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hF_cont : Continuous F)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hZ_L2 : ∀ n ≥ 1, MemLp (fun ω ↦ B (n + 1) ω - F (A n ω)) 2 P)
    (ℱ : Filtration ℕ mΩ) (hℱ : ∀ m, ℱ m = 𝒢 (m + 1)) :
    IsMartingaleDifference (fun m ω ↦ B (m + 2) ω - F (A (m + 1) ω)) ℱ P := by
  have hB_int := duflo_integrable_B_succ_of_memLp hcond_mean hZ_L2
  refine isMartingaleDifference_iff.mpr ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [hℱ (m + 1)]
    exact duflo_noise_stronglyMeasurable hA_adapt hB_adapt hF_cont (m + 1)
  · exact (hZ_L2 (m + 1) (by omega)).integrable one_le_two
  · rw [hℱ m]
    have hBm := hB_int (m + 1) (by omega)
    have hZm := (hZ_L2 (m + 1) (by omega)).integrable one_le_two
    have hFm_int : Integrable (fun ω ↦ F (A (m + 1) ω)) P :=
      (hBm.sub hZm).congr (ae_of_all _ fun ω ↦ sub_sub_cancel _ _)
    have hFm_cond := condExp_of_stronglyMeasurable (𝒢.le (m + 1))
      (ae_stronglyMeasurable_comp_F hA_adapt hF_cont (m + 1)) hFm_int
    change P[B (m + 2) - fun ω ↦ F (A (m + 1) ω) | 𝒢 (m + 1)] =ᵐ[P] 0
    filter_upwards [condExp_sub hBm hFm_int (𝒢 (m + 1)),
      hcond_mean (m + 1) (by omega)] with ω hsub hmean
    simp only [Pi.sub_apply, Pi.zero_apply] at hsub hmean ⊢
    rw [hsub, hmean, hFm_cond, sub_self]

/-- The shifted noise sequence `Z m ω := B (m + 2) ω - F (A (m + 1) ω)` is a martingale
difference with respect to `dufloShiftFiltration 𝒢`. -/
theorem duflo_noise_isMartingaleDifference {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hF_cont : Continuous F)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    {a : ℝ} (ha : 0 < a)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P) :
    IsMartingaleDifference (fun m ω ↦ B (m + 2) ω - F (A (m + 1) ω))
      (dufloShiftFiltration 𝒢) P :=
  duflo_noise_isMartingaleDifference_of_memLp hA_adapt hB_adapt hF_cont hcond_mean
    (duflo_noise_memLp_two hA_adapt hB_adapt hF_cont ha hZ_int)
    (dufloShiftFiltration 𝒢) (dufloShiftFiltration_apply 𝒢)

private lemma coord_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 2 P) (i : Fin d) :
    MemLp (fun ω ↦ f ω i) 2 P :=
  hf.of_le_mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
      rw [one_mul]; exact PiLp.norm_apply_le (f ω) i)

private lemma duflo_noise_condExp_inner_sq_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hZ_L2 : ∀ n ≥ 1, MemLp (fun ω ↦ B (n + 1) ω - F (A n ω)) 2 P)
    (v : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω' ↦ ⟪B (n + 1) ω' - F (A n ω'), v⟫ ^ 2 | 𝒢 n] =ᵐ[P]
      fun ω ↦ (WithLp.ofLp v) ⬝ᵥ (Γ (A n ω)).mulVec (WithLp.ofLp v) := by
  let z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ B (n + 1) ω - F (A n ω)
  have hcoord : ∀ i : Fin d, MemLp (fun ω ↦ z ω i) 2 P := coord_memLp_two (hZ_L2 n hn)
  have hterm_int : ∀ i j : Fin d, Integrable (fun ω ↦ (v i * v j) • (z ω i * z ω j)) P :=
    fun i j ↦ ((hcoord i).integrable_mul (hcoord j)).smul (v i * v j)
  have hexpand : (fun ω' ↦ ⟪z ω', v⟫ ^ 2) =
      ∑ i : Fin d, fun ω' ↦ ∑ j : Fin d, (v i * v j) • (z ω' i * z ω' j) := by
    ext ω'; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, Finset.sum_apply, smul_eq_mul, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [z, PiLp.sub_apply]; ring
  rw [hexpand]
  have hsum1 := condExp_finsetSum (μ := P) (s := Finset.univ)
    (f := fun i ω' ↦ ∑ j : Fin d, (v i * v j) • (z ω' i * z ω' j))
    (fun i _ ↦ integrable_finset_sum_fun Finset.univ fun j _ ↦ hterm_int i j) (𝒢 n)
  have hsum2 : ∀ i : Fin d,
      P[fun ω' ↦ ∑ j : Fin d, (v i * v j) • (z ω' i * z ω' j) | 𝒢 n] =ᵐ[P]
        ∑ j : Fin d, P[fun ω' ↦ (v i * v j) • (z ω' i * z ω' j) | 𝒢 n] := fun i ↦ by
    rw [show (fun ω' ↦ ∑ j : Fin d, (v i * v j) • (z ω' i * z ω' j)) =
      ∑ j : Fin d, fun ω' ↦ (v i * v j) • (z ω' i * z ω' j) by ext; simp]
    exact condExp_finsetSum (fun j _ ↦ hterm_int i j) (𝒢 n)
  have hall_sm : ∀ᵐ ω ∂P, ∀ i j : Fin d,
      P[fun ω' ↦ (v i * v j) • (z ω' i * z ω' j) | 𝒢 n] ω = (v i * v j) * Γ (A n ω) i j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      filter_upwards [condExp_smul (μ := P) (v i * v j) (fun ω' ↦ z ω' i * z ω' j) (𝒢 n),
        hcond_cov n hn i j] with ω h1 h2
      rw [show (fun ω' ↦ (v i * v j) • (z ω' i * z ω' j)) =
        (v i * v j) • fun ω' ↦ z ω' i * z ω' j from rfl, h1]
      exact congrArg ((v i * v j) * ·) h2
  filter_upwards [hsum1, ae_all_iff.mpr hsum2, hall_sm] with ω h1 h2 h3
  rw [h1]; simp only [Finset.sum_apply] at h2 ⊢
  calc ∑ i : Fin d, P[fun ω' ↦ ∑ j : Fin d, (v i * v j) • (z ω' i * z ω' j) | 𝒢 n] ω
      = ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * Γ (A n ω) i j :=
        Finset.sum_congr rfl fun i _ ↦ (h2 i).trans (Finset.sum_congr rfl fun j _ ↦ h3 i j)
    _ = (WithLp.ofLp v) ⬝ᵥ (Γ (A n ω)).mulVec (WithLp.ofLp v) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Directional conditional second moment identity for `B (n + 1) - F (A n)` in terms of `Γ`. -/
theorem duflo_noise_condExp_inner_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hF_cont : Continuous F)
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    {a : ℝ} (ha : 0 < a)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P)
    (v : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω' ↦ ⟪B (n + 1) ω' - F (A n ω'), v⟫ ^ 2 | 𝒢 n] =ᵐ[P]
      fun ω ↦ (WithLp.ofLp v) ⬝ᵥ (Γ (A n ω)).mulVec (WithLp.ofLp v) :=
  duflo_noise_condExp_inner_sq_of_memLp hcond_cov
    (duflo_noise_memLp_two hA_adapt hB_adapt hF_cont ha hZ_int) v hn

private lemma duflo_noise_condExp_sq_eq_trace_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hZ_L2 : ∀ n ≥ 1, MemLp (fun ω ↦ B (n + 1) ω - F (A n ω)) 2 P)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω' ↦ ‖B (n + 1) ω' - F (A n ω')‖ ^ 2 | 𝒢 n] =ᵐ[P]
      fun ω ↦ (Γ (A n ω)).trace := by
  let z : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ B (n + 1) ω - F (A n ω)
  have hcoord : ∀ i : Fin d, MemLp (fun ω ↦ z ω i) 2 P := coord_memLp_two (hZ_L2 n hn)
  have hsq_int : ∀ i : Fin d, Integrable (fun ω ↦ z ω i * z ω i) P := fun i ↦
    (hcoord i).integrable_mul (hcoord i)
  have hexpand : (fun ω' ↦ ‖z ω'‖ ^ 2) = ∑ i : Fin d, fun ω' ↦ z ω' i * z ω' i := by
    ext ω'
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial, Finset.sum_apply]
  rw [hexpand]
  have hsum := condExp_finsetSum (μ := P) (s := Finset.univ)
    (f := fun i ω' ↦ z ω' i * z ω' i) (fun i _ ↦ hsq_int i) (𝒢 n)
  have hdiag : ∀ᵐ ω ∂P, ∀ i : Fin d, P[fun ω' ↦ z ω' i * z ω' i | 𝒢 n] ω = Γ (A n ω) i i :=
    ae_all_iff.mpr fun i ↦ hcond_cov n hn i i
  filter_upwards [hsum, hdiag] with ω h1 h2
  rw [h1]
  simp only [Finset.sum_apply, Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_congr rfl fun i _ ↦ h2 i

/-- Conditional trace identity `P[‖B (n + 1) - F (A n)‖² | 𝒢 n] =ᵐ (Γ (A n)).trace`. -/
theorem duflo_noise_condExp_sq_eq_trace {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hF_cont : Continuous F)
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    {a : ℝ} (ha : 0 < a)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P)
    {n : ℕ} (hn : 1 ≤ n) :
    P[fun ω' ↦ ‖B (n + 1) ω' - F (A n ω')‖ ^ 2 | 𝒢 n] =ᵐ[P]
      fun ω ↦ (Γ (A n ω)).trace :=
  duflo_noise_condExp_sq_eq_trace_of_memLp hcond_cov
    (duflo_noise_memLp_two hA_adapt hB_adapt hF_cont ha hZ_int) hn

/-! ### Shared L² / Indicator Helpers -/

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  nlinarith [norm_nonneg (u + v), sq_nonneg (‖u‖ - ‖v‖)]

private lemma memLp_F_comp_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF_cont : Continuous F) {K_F : ℝ}
    (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_sm : StronglyMeasurable[m] X)
    (hX_L2 : MemLp X 2 P) :
    MemLp (fun ω ↦ F (X ω)) 2 P := by
  have hsm := (hF_cont.comp_stronglyMeasurable hX_sm).mono hm
  rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable]
  have hint_rhs : Integrable (fun ω ↦ K_F * (1 + ‖X ω‖ ^ 2)) P :=
    ((integrable_const 1).add (hX_L2.integrable_norm_pow two_ne_zero)).const_mul K_F
  refine hint_rhs.mono' (hsm.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hF_bdd (X ω)

private lemma memLp_indicator_sub_of_norm_le_one {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] [NormedAddCommGroup E] {ℱ : Filtration ℕ mΩ}
    {Y : ℕ → Ω → E} (hY : StronglyAdapted ℱ Y) (xStar : E) {S : Set Ω} {m : ℕ}
    (hS : MeasurableSet S) (hbnd : ∀ ω ∈ S, ‖Y m ω - xStar‖ ≤ 1) :
    MemLp (S.indicator (fun ω ↦ Y m ω - xStar)) 2 P := by
  refine MemLp.of_bound
    (((((hY m).sub stronglyMeasurable_const).mono (ℱ.le m)).indicator hS).aestronglyMeasurable)
    1 (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ S <;> simp [hω, hbnd]

private lemma integrable_indicator_sq_of_memLp {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] {S : Set Ω} {f : Ω → E}
    (hf : MemLp (S.indicator f) 2 P) :
    Integrable (S.indicator (fun ω ↦ ‖f ω‖ ^ 2)) P := by
  have heq : S.indicator (fun ω ↦ ‖f ω‖ ^ 2) = fun ω ↦ ‖S.indicator f ω‖ ^ 2 := by
    ext ω; by_cases hω : ω ∈ S <;> simp [hω]
  rw [heq]; exact hf.integrable_norm_pow two_ne_zero

/-! ### Step 1: Almost-Sure Convergence via Localization and Robbins–Siegmund -/

private lemma duflo_sa_a_s_converges_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {K_F K_Γ : ℝ}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hAB_rec : ∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hF_cont : Continuous F) (hF_zero : F xStar = 0)
    (hF_attr : ∀ x, x ≠ xStar → ⟪F x, x - xStar⟫ < 0)
    (hK_F : 0 < K_F) (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    (hK_Γ : 0 < K_Γ) (hΓ_bdd : ∀ x, (Γ x).trace ≤ K_Γ * (1 + ‖x‖ ^ 2))
    (hZ_L2 : ∀ n ≥ 1, MemLp (fun ω ↦ B (n + 1) ω - F (A n ω)) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 xStar) := by
  classical
  let ℱ := dufloShiftFiltration 𝒢
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦ B (m + 2) ω - F (A (m + 1) ω)
  have hZ_mda : IsMartingaleDifference Z ℱ P :=
    duflo_noise_isMartingaleDifference_of_memLp hA_adapt hB_adapt hF_cont hcond_mean hZ_L2 ℱ
      (dufloShiftFiltration_apply 𝒢)
  have hloc : ∀ R : ℕ, ∀ᵐ ω ∂P, ‖A 1 ω‖ ≤ (R : ℝ) →
      Tendsto (fun n ↦ A n ω) atTop (𝓝 xStar) := fun R ↦ by
    let C_R : Set Ω := {ω | ‖A 1 ω‖ ≤ (R : ℝ)}
    have hCR_1 : MeasurableSet[𝒢 1] C_R :=
      (hA_adapt 1).norm.measurableSet_le stronglyMeasurable_const
    have hCR_m : ∀ m, MeasurableSet[ℱ m] C_R := fun m ↦ by
      rw [dufloShiftFiltration_apply]; exact 𝒢.mono (by omega : 1 ≤ m + 1) _ hCR_1
    have hCR_mΩ : MeasurableSet C_R := 𝒢.le 1 _ hCR_1
    let A_R : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ if ω ∈ C_R then A n ω else xStar
    let B_R : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω ↦ if ω ∈ C_R then B n ω else 0
    have hAR_sm : ∀ n ≥ 1, StronglyMeasurable[𝒢 n] (A_R n) := fun n hn ↦
      StronglyMeasurable.ite (𝒢.mono hn _ hCR_1) (hA_adapt n) stronglyMeasurable_const
    have hAR_L2 : ∀ n ≥ 1, MemLp (A_R n) 2 P := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base =>
        refine MemLp.of_bound
          ((hAR_sm 1 le_rfl).mono (𝒢.le 1)).aestronglyMeasurable (max (R : ℝ) ‖xStar‖)
          (ae_of_all _ fun ω ↦ ?_)
        dsimp only [A_R]; split_ifs with hω
        · exact hω.trans (le_max_left _ _)
        · exact le_max_right _ _
      | succ k hk ih =>
        have hFk_L2 := memLp_F_comp_of_memLp (𝒢.le k) hF_cont hF_bdd (hAR_sm k hk) ih
        have hZk_ind : MemLp (C_R.indicator (fun ω ↦ B (k + 1) ω - F (A k ω))) 2 P :=
          (hZ_L2 k hk).indicator hCR_mΩ.nullMeasurableSet
        have hBR_eq : B_R (k + 1) =
            C_R.indicator (fun ω ↦ B (k + 1) ω - F (A k ω)) + fun ω ↦ F (A_R k ω) := by
          funext ω; simp only [B_R, A_R, Pi.add_apply, Set.indicator_apply]
          split_ifs <;> simp [hF_zero]
        have hBR_L2 : MemLp (B_R (k + 1)) 2 P := hBR_eq ▸ hZk_ind.add hFk_L2
        have hAR_eq : A_R (k + 1) = A_R k + (k : ℝ)⁻¹ • B_R (k + 1) := by
          funext ω; simp only [A_R, B_R, Pi.add_apply, Pi.smul_apply]
          split_ifs with hω
          · exact hAB_rec k hk ω
          · simp
        exact hAR_eq ▸ ih.add (hBR_L2.const_smul _)
    let Y_R : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦ A_R (m + 1) ω
    let Z_R : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦ C_R.indicator (Z m) ω
    have hY_sm : ∀ m, StronglyMeasurable[ℱ m] (Y_R m) := fun m ↦ by
      rw [dufloShiftFiltration_apply]; exact hAR_sm (m + 1) (by omega)
    have hY_L2 : ∀ m, MemLp (Y_R m) 2 P := fun m ↦ hAR_L2 (m + 1) (by omega)
    have hY_rec : ∀ m ω,
        Y_R (m + 1) ω = Y_R m ω + ((m : ℝ) + 1)⁻¹ • (F (Y_R m ω) + Z_R m ω) := fun m ω ↦ by
      dsimp only [Y_R, Z_R, A_R, Z]
      by_cases hω : ω ∈ C_R
      · simp only [hω, ↓reduceIte, Set.indicator_of_mem, add_sub_cancel,
          show m + 2 = m + 1 + 1 by omega]
        simpa [Nat.cast_add, Nat.cast_one] using hAB_rec (m + 1) (by omega) ω
      · simp only [hω, ↓reduceIte, Set.indicator_of_notMem, not_false_eq_true,
          add_zero, hF_zero, smul_zero]
    have hZR_L2 : ∀ m, MemLp (Z_R m) 2 P := fun m ↦
      (hZ_L2 (m + 1) (by omega)).indicator hCR_mΩ.nullMeasurableSet
    have hZR_mda : IsMartingaleDifference Z_R ℱ P := by
      refine isMartingaleDifference_iff.mpr ⟨fun m ↦
        (hZ_mda.stronglyMeasurable_succ m).indicator (ℱ.mono (Nat.le_succ m) _ (hCR_m m)),
        fun m ↦ (hZR_L2 m).integrable one_le_two, fun m ↦ ?_⟩
      refine (condExp_indicator (hZ_mda.integrable m) (hCR_m m)).trans ?_
      filter_upwards [hZ_mda.condExp_ae_eq_zero m] with ω hω; simp [hω]
    have hFY_L2 : ∀ m, MemLp (fun ω ↦ F (Y_R m ω)) 2 P := fun m ↦
      memLp_F_comp_of_memLp (ℱ.le m) hF_cont hF_bdd (hY_sm m) (hY_L2 m)
    let V : ℕ → Ω → ℝ := fun m ω ↦ ‖Y_R m ω - xStar‖ ^ 2
    let β : ℕ → Ω → ℝ := fun m _ ↦ 4 * (K_F + K_Γ) * ((m : ℝ) + 1)⁻¹ ^ 2
    let D : ℕ → Ω → ℝ := fun m ω ↦
      2 * ((m : ℝ) + 1)⁻¹ * (-⟪Y_R m ω - xStar, F (Y_R m ω)⟫)
    let ξ : ℕ → Ω → ℝ := fun m _ ↦
      2 * (K_F + K_Γ) * (2 + 2 * ‖xStar‖ ^ 2) * ((m : ℝ) + 1)⁻¹ ^ 2
    have hV_sm : ∀ m, StronglyMeasurable[ℱ m] (V m) := fun m ↦
      ((hY_sm m).sub stronglyMeasurable_const).norm.pow 2
    have hD_sm : ∀ m, StronglyMeasurable[ℱ m] (D m) := fun m ↦
      ((continuous_inner.comp_stronglyMeasurable
        (((hY_sm m).sub stronglyMeasurable_const).prodMk
          (hF_cont.comp_stronglyMeasurable (hY_sm m)))).neg).const_mul _
    have hV_int : ∀ m, Integrable (V m) P := fun m ↦
      ((hY_L2 m).sub (memLp_const xStar)).integrable_norm_pow two_ne_zero
    have hD_nn : ∀ m ω, 0 ≤ D m ω := fun m ω ↦ by
      refine mul_nonneg (by positivity) ?_; rw [neg_nonneg, real_inner_comm]
      by_cases h : Y_R m ω = xStar
      · simp [h]
      · exact (hF_attr (Y_R m ω) h).le
    have hRS : IsAlmostSupermartingale V β D ξ ℱ P := by
      refine isAlmostSupermartingale_iff.mpr
        ⟨hV_sm, fun _ ↦ stronglyMeasurable_const, hD_sm, fun _ ↦ stronglyMeasurable_const,
        hV_int, fun _ ↦ ae_of_all _ fun _ ↦ sq_nonneg _,
        fun _ ↦ ae_of_all _ fun _ ↦ by positivity,
        fun m ↦ ae_of_all _ (hD_nn m), fun _ ↦ ae_of_all _ fun _ ↦ by positivity, fun m ↦ ?_⟩
      let γ : ℝ := ((m : ℝ) + 1)⁻¹
      have hYsub_sm : StronglyMeasurable[ℱ m] (fun ω ↦ Y_R m ω - xStar) :=
        (hY_sm m).sub stronglyMeasurable_const
      have hYsub_L2 : MemLp (fun ω ↦ Y_R m ω - xStar) 2 P := (hY_L2 m).sub (memLp_const xStar)
      let f₁ : Ω → ℝ := fun ω ↦ V m ω - D m ω
      let f₂ : Ω → ℝ := fun ω ↦ 2 * γ * ⟪Y_R m ω - xStar, Z_R m ω⟫
      let f₃ : Ω → ℝ := fun ω ↦ 2 * γ ^ 2 * ‖F (Y_R m ω)‖ ^ 2
      let f₄ : Ω → ℝ := fun ω ↦ 2 * γ ^ 2 * ‖Z_R m ω‖ ^ 2
      have hf₁_sm : StronglyMeasurable[ℱ m] f₁ := (hV_sm m).sub (hD_sm m)
      have hD_int : Integrable (D m) P := by
        refine ((hYsub_L2.norm.integrable_mul (hFY_L2 m).norm).const_mul (2 * γ)).mono'
          ((hD_sm m).mono (ℱ.le m)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        dsimp only [D]
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * γ)]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      have hf₁_int : Integrable f₁ P := (hV_int m).sub hD_int
      have hf₂_int : Integrable f₂ P :=
        (hZR_mda.integrable_inner_left hYsub_L2 (hZR_L2 m)).const_mul (2 * γ)
      have hf₃_int : Integrable f₃ P :=
        ((hFY_L2 m).integrable_norm_pow two_ne_zero).const_mul (2 * γ ^ 2)
      have hf₄_int : Integrable f₄ P :=
        ((hZR_L2 m).integrable_norm_pow two_ne_zero).const_mul (2 * γ ^ 2)
      have hpt : ∀ ω, V (m + 1) ω ≤ f₁ ω + f₂ ω + f₃ ω + f₄ ω := fun ω ↦ by
        have hsplit : Y_R (m + 1) ω - xStar = (Y_R m ω - xStar) + γ • (F (Y_R m ω) + Z_R m ω) := by
          rw [hY_rec m ω]; abel
        have hsq : V (m + 1) ω = V m ω + 2 * γ * ⟪Y_R m ω - xStar, F (Y_R m ω) + Z_R m ω⟫ +
            γ ^ 2 * ‖F (Y_R m ω) + Z_R m ω‖ ^ 2 := by
          dsimp only [V]
          rw [hsplit, norm_add_sq_real, inner_smul_right, norm_smul,
            Real.norm_of_nonneg (by positivity : 0 ≤ γ), mul_pow]; ring
        have h1 : 2 * γ * ⟪Y_R m ω - xStar, F (Y_R m ω) + Z_R m ω⟫ = -D m ω + f₂ ω := by
          rw [inner_add_right]; dsimp only [D, f₂]; ring
        have hmul : γ ^ 2 * ‖F (Y_R m ω) + Z_R m ω‖ ^ 2 ≤ f₃ ω + f₄ ω := by
          refine (mul_le_mul_of_nonneg_left (norm_add_sq_le_two_mul _ _) (sq_nonneg γ)).trans_eq ?_
          dsimp only [f₃, f₄]; ring
        dsimp only [f₁]; linarith [hsq, h1, hmul]
      have hmono := condExp_mono (hV_int (m + 1)) (((hf₁_int.add hf₂_int).add hf₃_int).add hf₄_int)
        (ae_of_all _ hpt) (m := ℱ m)
      have hf₂_cond : P[f₂ | ℱ m] =ᵐ[P] 0 := by
        change P[(2 * γ) • fun ω ↦ ⟪Y_R m ω - xStar, Z_R m ω⟫ | ℱ m] =ᵐ[P] 0
        filter_upwards [condExp_smul (μ := P) (2 * γ)
            (fun ω ↦ ⟪Y_R m ω - xStar, Z_R m ω⟫) (ℱ m),
          hZR_mda.condExp_inner_left_ae_eq_zero hYsub_sm hYsub_L2 (hZR_L2 m)] with ω h1 h2
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
      have hf₃_cond : P[f₃ | ℱ m] = f₃ := condExp_of_stronglyMeasurable (ℱ.le m)
        (((hF_cont.comp_stronglyMeasurable (hY_sm m)).norm.pow 2).const_mul (2 * γ ^ 2)) hf₃_int
      have hf₄_cond : P[f₄ | ℱ m] =ᵐ[P] fun ω ↦ 2 * γ ^ 2 * C_R.indicator
          (fun ω' ↦ (Γ (A (m + 1) ω')).trace) ω := by
        have hZ_sq_int : Integrable (fun ω ↦ ‖Z m ω‖ ^ 2) P :=
          (hZ_L2 (m + 1) (by omega)).integrable_norm_pow two_ne_zero
        have hZ_ind_eq : (fun ω ↦ ‖Z_R m ω‖ ^ 2) = C_R.indicator (fun ω ↦ ‖Z m ω‖ ^ 2) := by
          ext ω; simp only [Z_R, Set.indicator_apply]; split_ifs <;> simp
        have htr := duflo_noise_condExp_sq_eq_trace_of_memLp hcond_cov hZ_L2 (n := m + 1) (by omega)
        rw [← dufloShiftFiltration_apply 𝒢 m] at htr
        change P[fun ω' ↦ ‖Z m ω'‖ ^ 2 | ℱ m] =ᵐ[P] fun ω ↦ (Γ (A (m + 1) ω)).trace at htr
        change P[(2 * γ ^ 2) • fun ω ↦ ‖Z_R m ω‖ ^ 2 | ℱ m] =ᵐ[P] _
        filter_upwards [condExp_smul (μ := P) (2 * γ ^ 2) (fun ω ↦ ‖Z_R m ω‖ ^ 2) (ℱ m),
          hZ_ind_eq ▸ condExp_indicator hZ_sq_int (hCR_m m), htr] with ω h1 h2 h3
        simp only [Pi.smul_apply, smul_eq_mul] at h1; rw [h1, h2]; congr 1
        by_cases hω : ω ∈ C_R <;> simp [hω, h3]
      filter_upwards [hmono, condExp_add ((hf₁_int.add hf₂_int).add hf₃_int) hf₄_int (ℱ m),
        condExp_add (hf₁_int.add hf₂_int) hf₃_int (ℱ m), condExp_add hf₁_int hf₂_int (ℱ m),
        hf₂_cond, hf₄_cond] with ω hm_le ha1 ha2 ha3 h2z h4tr
      simp only [Pi.add_apply, Pi.zero_apply] at hm_le ha1 ha2 ha3 h2z h4tr
      have hY_sq : 1 + ‖Y_R m ω‖ ^ 2 ≤ (2 + 2 * ‖xStar‖ ^ 2) + 2 * V m ω := by
        have hle := norm_add_sq_le_two_mul (Y_R m ω - xStar) xStar
        rw [sub_add_cancel] at hle; dsimp only [V]; linarith
      have hf₃_le : f₃ ω ≤ 2 * γ ^ 2 * (K_F * ((2 + 2 * ‖xStar‖ ^ 2) + 2 * V m ω)) :=
        mul_le_mul_of_nonneg_left ((hF_bdd (Y_R m ω)).trans
          (mul_le_mul_of_nonneg_left hY_sq hK_F.le)) (by positivity)
      have htr_le : C_R.indicator (fun ω' ↦ (Γ (A (m + 1) ω')).trace) ω ≤
          K_Γ * ((2 + 2 * ‖xStar‖ ^ 2) + 2 * V m ω) := by
        by_cases hω : ω ∈ C_R
        · rw [Set.indicator_of_mem hω, show A (m + 1) ω = Y_R m ω by simp [Y_R, A_R, hω]]
          exact (hΓ_bdd (Y_R m ω)).trans (mul_le_mul_of_nonneg_left hY_sq hK_Γ.le)
        · rw [Set.indicator_of_notMem hω]; have hV0 : 0 ≤ V m ω := sq_nonneg _; positivity
      have hf₄_le := mul_le_mul_of_nonneg_left htr_le (by positivity : 0 ≤ 2 * γ ^ 2)
      have hf₁_cond : P[f₁ | ℱ m] = f₁ := condExp_of_stronglyMeasurable (ℱ.le m) hf₁_sm hf₁_int
      calc P[V (m + 1) | ℱ m] ω
          ≤ P[f₁ + f₂ + f₃ + f₄ | ℱ m] ω := hm_le
        _ = f₁ ω + 0 + f₃ ω + 2 * γ ^ 2 * C_R.indicator
              (fun ω' ↦ (Γ (A (m + 1) ω')).trace) ω := by
            rw [ha1, ha2, ha3, hf₁_cond, h2z, hf₃_cond, h4tr]
        _ ≤ f₁ ω + 2 * γ ^ 2 * (K_F * ((2 + 2 * ‖xStar‖ ^ 2) + 2 * V m ω)) +
              2 * γ ^ 2 * (K_Γ * ((2 + 2 * ‖xStar‖ ^ 2) + 2 * V m ω)) := by linarith
        _ = (1 + β m ω) * V m ω - D m ω + ξ m ω := by dsimp only [f₁, β, ξ, γ]; ring
    have hsum_inv2 : Summable (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ ^ 2) :=
      (summable_one_add_rpow_of_lt_neg_one (by norm_num : (-2 : ℝ) < -1)).congr fun m ↦ by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast, inv_pow]
    obtain ⟨hD_sum, hV_conv⟩ := hRS.ae_summable_and_exists_tendsto
      (ae_of_all _ fun _ ↦ hsum_inv2.mul_left _) (ae_of_all _ fun _ ↦ hsum_inv2.mul_left _)
    filter_upwards [hD_sum, hV_conv] with ω hDω ⟨v, hv0, hv_lim⟩ hωCR
    have hnorm_lim : Tendsto (fun m ↦ ‖Y_R m ω - xStar‖) atTop (𝓝 (Real.sqrt v)) :=
      ((Real.continuous_sqrt.tendsto v).comp hv_lim).congr fun m ↦ Real.sqrt_sq (norm_nonneg _)
    have hv_zero : v = 0 := by
      by_contra hv_ne
      have hsq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr (lt_of_le_of_ne hv0 (Ne.symm hv_ne))
      let S : Set (EuclideanSpace ℝ (Fin d)) :=
        {x | Real.sqrt v / 2 ≤ ‖x - xStar‖ ∧ ‖x - xStar‖ ≤ Real.sqrt v + 1}
      have hS_compact : IsCompact S :=
        (isCompact_closedBall xStar (Real.sqrt v + 1)).of_isClosed_subset
          (isClosed_Icc.preimage (continuous_norm.comp (continuous_id.sub continuous_const)))
          fun x hx ↦ by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.2
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hnorm_lim.eventually
        (Icc_mem_nhds (by linarith : Real.sqrt v / 2 < Real.sqrt v)
          (by linarith : Real.sqrt v < Real.sqrt v + 1)))
      let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -⟪x - xStar, F x⟫
      have hg_cont : Continuous g :=
        (continuous_inner (𝕜 := ℝ)).comp
          ((continuous_id.sub continuous_const).prodMk hF_cont) |>.neg
      obtain ⟨x₀, hx₀S, hx₀_min⟩ := hS_compact.exists_isMinOn ⟨Y_R M₀ ω, hM₀ M₀ le_rfl⟩
        hg_cont.continuousOn
      have hx₀_ne : x₀ ≠ xStar := fun h ↦ by
        dsimp only [S] at hx₀S; rw [h] at hx₀S
        simp only [Set.mem_ofPred_eq, sub_self, norm_zero] at hx₀S; linarith [hx₀S.1]
      have hδ : 0 < g x₀ := by
        dsimp only [g]; rw [neg_pos, real_inner_comm]; exact hF_attr x₀ hx₀_ne
      have hinv_sum : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) := by
        rw [← summable_nat_add_iff M₀]
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
          (((summable_nat_add_iff M₀).mpr hDω).mul_left (2 * g x₀)⁻¹)
        have hgk := hx₀_min (hM₀ (k + M₀) (by omega))
        change g x₀ ≤ -⟪Y_R (k + M₀) ω - xStar, F (Y_R (k + M₀) ω)⟫ at hgk
        have hDk : (2 * g x₀) * (((k + M₀ : ℕ) : ℝ) + 1)⁻¹ ≤ D (k + M₀) ω := by
          dsimp only [D]; rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_left (by simpa using hgk) (by positivity)
        calc (((k + M₀ : ℕ) : ℝ) + 1)⁻¹
            = (2 * g x₀)⁻¹ * ((2 * g x₀) * (((k + M₀ : ℕ) : ℝ) + 1)⁻¹) := by
              field_simp [(by positivity : 0 < 2 * g x₀).ne']
          _ ≤ (2 * g x₀)⁻¹ * D (k + M₀) ω := mul_le_mul_of_nonneg_left hDk (by positivity)
      exact Real.not_summable_natCast_inv
        ((summable_nat_add_iff 1).mp (hinv_sum.congr fun k ↦ by push_cast; ring))
    rw [hv_zero, Real.sqrt_zero] at hnorm_lim
    have hA_succ_lim : Tendsto (fun m ↦ A (m + 1) ω) atTop (𝓝 xStar) :=
      (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim).congr fun m ↦ by
        simp [Y_R, A_R, C_R, hωCR]
    exact (hA_succ_lim.comp (tendsto_sub_atTop_nat 1)).congr' ((eventually_ge_atTop 1).mono
      fun n hn ↦ by simp only [Function.comp_def, Nat.sub_add_cancel hn])
  filter_upwards [ae_all_iff.mpr hloc] with ω hω
  obtain ⟨R, hR⟩ := exists_nat_ge ‖A 1 ω‖
  exact hω R hR

/-- **Step 1 (Almost-sure convergence)**: under `(H1)`–`(H3)`, `A n ω → xStar` `P`-almost surely.
Note that no `MemLp (A 1) 2 P` or global `Integrable (B n) P` hypothesis is assumed. -/
theorem duflo_sa_a_s_converges {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {K_F K_Γ a : ℝ}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hAB_rec : ∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hF_c2 : ContDiff ℝ 2 F) (hF_zero : F xStar = 0)
    (hF_attr : ∀ x, x ≠ xStar → ⟪F x, x - xStar⟫ < 0)
    (hK_F : 0 < K_F) (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    (hK_Γ : 0 < K_Γ) (hΓ_bdd : ∀ x, (Γ x).trace ≤ K_Γ * (1 + ‖x‖ ^ 2))
    (ha : 0 < a)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 xStar) :=
  duflo_sa_a_s_converges_of_memLp hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov
    hF_c2.continuous hF_zero hF_attr hK_F hF_bdd hK_Γ hΓ_bdd
    (duflo_noise_memLp_two hA_adapt hB_adapt hF_c2.continuous ha hZ_int)

/-! ### Positive Semidefiniteness of the Limiting Covariance Matrix -/

/-- Positive semidefiniteness of `Γ xStar` given almost-sure convergence `A n → xStar` and
continuity of `Γ` at `xStar`. -/
theorem duflo_cov_posSemidef_of_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hΓ_cont : ContinuousAt Γ xStar)
    (hZ_L2 : ∀ n ≥ 1, MemLp (fun ω ↦ B (n + 1) ω - F (A n ω)) 2 P)
    (hAS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 xStar)) :
    (Γ xStar).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hae_from : ∀ (p : ℕ → Ω → Prop), (∀ n ≥ 1, ∀ᵐ ω ∂P, p n ω) →
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ A n ω) atTop (𝓝 xStar) ∧ ∀ n ≥ 1, p n ω := fun p hp ↦
    hAS.and (ae_all_iff.mpr fun n ↦
      if hn : 1 ≤ n then (hp n hn).mono fun _ h _ ↦ h else ae_of_all _ fun _ h ↦ absurd h hn)
  constructor
  · have hsymm : ∀ i j : Fin d, Γ xStar j i = Γ xStar i j := fun i j ↦ by
      have hae_n : ∀ n ≥ 1, ∀ᵐ ω ∂P, Γ (A n ω) j i = Γ (A n ω) i j := fun n hn ↦ by
        have heq : (fun ω ↦ (B (n + 1) ω j - F (A n ω) j) * (B (n + 1) ω i - F (A n ω) i)) =
            fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) := by
          ext ω; ring
        filter_upwards [hcond_cov n hn j i, hcond_cov n hn i j] with ω h1 h2
        rw [heq] at h1; exact h1.symm.trans h2
      obtain ⟨ω, hω_lim, hω_eq⟩ := (hae_from _ hae_n).exists
      have hΓ_lim := hΓ_cont.tendsto.comp hω_lim
      exact tendsto_nhds_unique ((continuous_id.matrix_elem j i).continuousAt.tendsto.comp hΓ_lim)
        (((continuous_id.matrix_elem i j).continuousAt.tendsto.comp hΓ_lim).congr'
          ((eventually_ge_atTop 1).mono fun n hn ↦ (hω_eq n hn).symm))
    ext i j; simp [Matrix.conjTranspose_apply, hsymm i j]
  · intro x
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hv : WithLp.ofLp v = x := rfl
    have hnn_n : ∀ n ≥ 1, ∀ᵐ ω ∂P, 0 ≤ x ⬝ᵥ (Γ (A n ω)).mulVec x := fun n hn ↦ by
      have hcond_nn : 0 ≤ᵐ[P] P[fun ω' ↦ ⟪B (n + 1) ω' - F (A n ω'), v⟫ ^ 2 | 𝒢 n] :=
        condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      filter_upwards [hcond_nn,
        duflo_noise_condExp_inner_sq_of_memLp hcond_cov hZ_L2 v hn] with ω h1 h2
      have h0 : 0 ≤ P[fun ω' ↦ ⟪B (n + 1) ω' - F (A n ω'), v⟫ ^ 2 | 𝒢 n] ω := h1
      rw [← hv, ← h2]; exact h0
    obtain ⟨ω, hω_lim, hω_nn⟩ := (hae_from _ hnn_n).exists
    have hquad_cont : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ x ⬝ᵥ M.mulVec x) := by
      simp_rw [dotProduct, Matrix.mulVec, dotProduct]
      exact continuous_finset_sum_fun Finset.univ fun i _ ↦ continuous_const.mul
        (continuous_finset_sum_fun Finset.univ fun j _ ↦
          (continuous_id.matrix_elem i j).mul continuous_const)
    change 0 ≤ x ⬝ᵥ (Γ xStar).mulVec x
    exact ge_of_tendsto (hquad_cont.continuousAt.tendsto.comp (hΓ_cont.tendsto.comp hω_lim))
      ((eventually_ge_atTop 1).mono fun n hn ↦ hω_nn n hn)

/-- **Automatic positive semidefiniteness** of the limiting covariance matrix `Γ xStar` under the
standing Duflo Theorem 2.2.12 hypotheses. -/
theorem duflo_cov_posSemidef {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {K_F K_Γ a : ℝ}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hAB_rec : ∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hF_c2 : ContDiff ℝ 2 F) (hF_zero : F xStar = 0)
    (hF_attr : ∀ x, x ≠ xStar → ⟪F x, x - xStar⟫ < 0)
    (hK_F : 0 < K_F) (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    (hΓ_cont : ContinuousAt Γ xStar)
    (hK_Γ : 0 < K_Γ) (hΓ_bdd : ∀ x, (Γ x).trace ≤ K_Γ * (1 + ‖x‖ ^ 2))
    (ha : 0 < a)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P) :
    (Γ xStar).PosSemidef :=
  duflo_cov_posSemidef_of_tendsto hcond_cov hΓ_cont
    (duflo_noise_memLp_two hA_adapt hB_adapt hF_c2.continuous ha hZ_int)
    (duflo_sa_a_s_converges hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov hF_c2 hF_zero hF_attr
      hK_F hF_bdd hK_Γ hΓ_bdd ha hZ_int)

/-! ### Step 2: Quadratic Taylor Bound, Stopped Second-Moment Bound, and Iterated Expansion -/

/-- Second-order Taylor bound on the closed unit ball around `xStar`:
`‖F y + τ • (y - xStar)‖ ≤ M_F * ‖y - xStar‖²` for all `y ∈ closedBall xStar 1`. -/
theorem duflo_taylor_quad_bound {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hF_c2 : ContDiff ℝ 2 F) (hF_zero : F xStar = 0)
    (hF_fderiv : fderiv ℝ F xStar = (-τ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) :
    ∃ M_F : ℝ, 0 ≤ M_F ∧ ∀ y ∈ Metric.closedBall xStar 1,
      ‖F y + τ • (y - xStar)‖ ≤ M_F * ‖y - xStar‖ ^ 2 := by
  have hF_diff : Differentiable ℝ F := hF_c2.differentiable (by decide)
  have hdf_c1 : ContDiff ℝ 1 (fderiv ℝ F) := hF_c2.fderiv_right (by decide)
  have hdf_diff : Differentiable ℝ (fderiv ℝ F) := hdf_c1.differentiable (by decide)
  have hdf2_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hdf_c1.continuous_fderiv (by decide) : Continuous (fderiv ℝ (fderiv ℝ F)))
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar 1
  obtain ⟨z₀, _, hz₀_max⟩ := (isCompact_closedBall xStar 1).exists_isMaxOn
    ⟨xStar, Metric.mem_closedBall_self zero_le_one⟩ hdf2_cont.norm.continuousOn
  let M_F : ℝ := ‖fderiv ℝ (fderiv ℝ F) z₀‖
  refine ⟨M_F, norm_nonneg _, fun y hy ↦ ?_⟩
  let r : ℝ := ‖y - xStar‖
  let s : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall xStar r
  have hs_sub : s ⊆ K := Metric.closedBall_subset_closedBall (mem_closedBall_iff_norm.mp hy)
  have hdf_bnd : ∀ z ∈ s, ‖fderiv ℝ F z - fderiv ℝ F xStar‖ ≤ M_F * r := fun z hz ↦
    ((convex_closedBall xStar 1).norm_image_sub_le_of_norm_fderiv_le (fun w _ ↦ hdf_diff w)
      (fun w hw ↦ hz₀_max hw) (Metric.mem_closedBall_self zero_le_one) (hs_sub hz)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) (norm_nonneg _))
  have hmv_F := (convex_closedBall xStar r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ hF_diff z) hdf_bnd (Metric.mem_closedBall_self (norm_nonneg _))
    (mem_closedBall_iff_norm.mpr le_rfl)
  have hlin : F y - F xStar - (fderiv ℝ F xStar) (y - xStar) = F y + τ • (y - xStar) := by
    rw [hF_zero, sub_zero, hF_fderiv]; simp [sub_eq_add_neg, neg_smul]
  rw [hlin] at hmv_F
  exact hmv_F.trans_eq (by dsimp only [r]; ring)

/-- Good tail-prefix event `{ω | ∀ t ∈ [j, m], ‖Y t ω - xStar‖ ≤ ε}`. -/
def duflo_goodTailPrefix {Ω E : Type*} [NormedAddCommGroup E]
    (Y : ℕ → Ω → E) (xStar : E) (ε : ℝ) (j m : ℕ) : Set Ω :=
  {ω | ∀ t, j ≤ t → t ≤ m → ‖Y t ω - xStar‖ ≤ ε}

theorem duflo_goodTailPrefix_def {Ω E : Type*} [NormedAddCommGroup E]
    (Y : ℕ → Ω → E) (xStar : E) (ε : ℝ) (j m : ℕ) :
    duflo_goodTailPrefix Y xStar ε j m =
      {ω | ∀ t, j ≤ t → t ≤ m → ‖Y t ω - xStar‖ ≤ ε} := by
  unfold duflo_goodTailPrefix; rfl

@[simp]
theorem mem_duflo_goodTailPrefix_iff {Ω E : Type*} [NormedAddCommGroup E]
    (Y : ℕ → Ω → E) (xStar : E) (ε : ℝ) (j m : ℕ) (ω : Ω) :
    ω ∈ duflo_goodTailPrefix Y xStar ε j m ↔
      ∀ t, j ≤ t → t ≤ m → ‖Y t ω - xStar‖ ≤ ε := by
  rw [duflo_goodTailPrefix_def]; rfl

/-- Measurability of `duflo_goodTailPrefix Y xStar ε j m` in `ℱ m` when `Y` is `ℱ`-adapted. -/
theorem duflo_goodTailPrefix_measurable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → E}
    (hY_adapt : StronglyAdapted ℱ Y) (xStar : E) (ε : ℝ) (j m : ℕ) :
    MeasurableSet[ℱ m] (duflo_goodTailPrefix Y xStar ε j m) := by
  have heq : duflo_goodTailPrefix Y xStar ε j m =
      ⋂ t ∈ Finset.Icc j m, {ω | ‖Y t ω - xStar‖ ≤ ε} := by
    ext ω; simp [Finset.mem_Icc]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun t ht ↦
    (((hY_adapt t).sub stronglyMeasurable_const).norm.mono
      (ℱ.mono (Finset.mem_Icc.mp ht).2)).measurableSet_le stronglyMeasurable_const

private lemma duflo_stoppedSqNormIntegral_succ_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {K_F K_Γ τ M_F κ : ℝ} {j m : ℕ} (hjm : j ≤ m)
    (hAB_rec : ∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω)
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hF_cont : Continuous F) (hK_F : 0 < K_F) (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    (hK_Γ : 0 < K_Γ) (hΓ_bdd : ∀ x, (Γ x).trace ≤ K_Γ * (1 + ‖x‖ ^ 2))
    (hZ_L2 : ∀ n ≥ 1, MemLp (fun ω ↦ B (n + 1) ω - F (A n ω)) 2 P)
    (hM_F : 0 ≤ M_F) (hκτ : κ < τ)
    (hF_quad : ∀ y ∈ Metric.closedBall xStar 1, ‖F y + τ • (y - xStar)‖ ≤ M_F * ‖y - xStar‖ ^ 2) :
    let Y := fun k ω ↦ A (k + 1) ω
    let ε := min 1 ((τ - κ) / (M_F + 1))
    ∫ ω, (duflo_goodTailPrefix Y xStar ε j (m + 1)).indicator
        (fun ω' ↦ ‖Y (m + 1) ω' - xStar‖ ^ 2) ω ∂P ≤
      (1 - 2 * κ / ((m : ℝ) + 1)) *
        ∫ ω, (duflo_goodTailPrefix Y xStar ε j m).indicator
          (fun ω' ↦ ‖Y m ω' - xStar‖ ^ 2) ω ∂P +
      (2 * (K_F + K_Γ) * (1 + (1 + ‖xStar‖) ^ 2)) / ((m : ℝ) + 1) ^ 2 := by
  classical
  let ℱ := dufloShiftFiltration 𝒢
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ A (k + 1) ω
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ B (k + 2) ω - F (A (k + 1) ω)
  let ε : ℝ := min 1 ((τ - κ) / (M_F + 1))
  let E : Set Ω := duflo_goodTailPrefix Y xStar ε j m
  let E1 : Set Ω := duflo_goodTailPrefix Y xStar ε j (m + 1)
  have hY_adapt : StronglyAdapted ℱ Y := fun k ↦ by
    rw [dufloShiftFiltration_apply]; exact hA_adapt (k + 1)
  have hE_sm : MeasurableSet[ℱ m] E := duflo_goodTailPrefix_measurable hY_adapt xStar ε j m
  have hE_mΩ : MeasurableSet E := ℱ.le m _ hE_sm
  have hE1_mΩ : MeasurableSet E1 :=
    ℱ.le (m + 1) _ (duflo_goodTailPrefix_measurable hY_adapt xStar ε j (m + 1))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hZ_mda := duflo_noise_isMartingaleDifference_of_memLp hA_adapt hB_adapt hF_cont hcond_mean
    hZ_L2 ℱ (dufloShiftFiltration_apply 𝒢)
  have hZm_L2 : MemLp (Z m) 2 P := hZ_L2 (m + 1) (by omega)
  have hYm_sub_sm : StronglyMeasurable[ℱ m] (fun ω ↦ Y m ω - xStar) :=
    (hY_adapt m).sub stronglyMeasurable_const
  let W : Ω → EuclideanSpace ℝ (Fin d) := E.indicator (fun ω ↦ Y m ω - xStar)
  have hW_sm : StronglyMeasurable[ℱ m] W := hYm_sub_sm.indicator hE_sm
  have hW_L2 : MemLp W 2 P := memLp_indicator_sub_of_norm_le_one P hY_adapt xStar hE_mΩ
    fun ω hω ↦ (mem_duflo_goodTailPrefix_iff _ _ _ _ _ _ |>.mp hω m hjm le_rfl).trans hε1
  let C_bnd : ℝ := 1 + (1 + ‖xStar‖) ^ 2
  have hY_norm_le : ∀ ω ∈ E, ‖Y m ω‖ ≤ 1 + ‖xStar‖ := fun ω hω ↦ by
    have h1 : ‖Y m ω - xStar‖ ≤ 1 :=
      (mem_duflo_goodTailPrefix_iff _ _ _ _ _ _ |>.mp hω m hjm le_rfl).trans hε1
    linarith [norm_add_le (Y m ω - xStar) xStar, show ‖(Y m ω - xStar) + xStar‖ = ‖Y m ω‖ by
      rw [sub_add_cancel]]
  have hFY_ind_L2 : MemLp (E.indicator (fun ω ↦ F (Y m ω))) 2 P := by
    have hsm := ((hF_cont.comp_stronglyMeasurable (hY_adapt m)).indicator hE_sm).mono (ℱ.le m)
    refine MemLp.of_bound hsm.aestronglyMeasurable (Real.sqrt (K_F * C_bnd))
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact Real.le_sqrt_of_sq_le ((hF_bdd (Y m ω)).trans (mul_le_mul_of_nonneg_left
        (by linarith [pow_le_pow_left₀ (norm_nonneg _) (hY_norm_le ω hω) 2]) hK_F.le))
    · rw [Set.indicator_of_notMem hω, norm_zero]; exact Real.sqrt_nonneg _
  have hZ_ind_L2 : MemLp (E.indicator (Z m)) 2 P := hZm_L2.indicator hE_mΩ.nullMeasurableSet
  let γ : ℝ := ((m : ℝ) + 1)⁻¹
  have hY_rec : ∀ ω, Y (m + 1) ω - xStar = (Y m ω - xStar) + γ • (F (Y m ω) + Z m ω) :=
    fun ω ↦ by
      dsimp only [Y, Z, γ]
      rw [hAB_rec (m + 1) (by omega) ω]; simp [sub_add_eq_add_sub, add_assoc]
  have hE_sub_L2 : MemLp (E.indicator (fun ω ↦ Y (m + 1) ω - xStar)) 2 P := by
    have heq : E.indicator (fun ω ↦ Y (m + 1) ω - xStar) =
        W + γ • E.indicator (fun ω ↦ F (Y m ω)) + γ • E.indicator (Z m) := by
      ext ω; simp only [W, Pi.add_apply, Pi.smul_apply]
      by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω]; rw [hY_rec ω, smul_add, add_assoc]
      · simp [Set.indicator_of_notMem hω]
    rw [heq]; exact (hW_L2.add (hFY_ind_L2.const_smul γ)).add (hZ_ind_L2.const_smul γ)
  have hE1_sub : E1 ⊆ E := fun _ hω t hjt htm ↦
    (mem_duflo_goodTailPrefix_iff _ _ _ _ _ _ |>.mp hω t hjt (Nat.le_succ_of_le htm))
  have hE1_sub_L2 : MemLp (E1.indicator (fun ω ↦ Y (m + 1) ω - xStar)) 2 P := by
    rw [show E1.indicator (fun ω ↦ Y (m + 1) ω - xStar) =
        E1.indicator (E.indicator (fun ω ↦ Y (m + 1) ω - xStar)) by
      ext ω; by_cases h1 : ω ∈ E1 <;> simp [h1, fun h ↦ hE1_sub h]]
    exact hE_sub_L2.indicator hE1_mΩ.nullMeasurableSet
  have hint_m := integrable_indicator_sq_of_memLp hW_L2
  have hint_m1_E := integrable_indicator_sq_of_memLp hE_sub_L2
  have hle_ind := integral_mono (integrable_indicator_sq_of_memLp hE1_sub_L2) hint_m1_E
    (Set.indicator_le_indicator_of_subset hE1_sub fun _ ↦ sq_nonneg _)
  let f₁ : Ω → ℝ := fun ω ↦ (1 - 2 * κ * γ) * E.indicator (fun ω' ↦ ‖Y m ω' - xStar‖ ^ 2) ω
  let f₂ : Ω → ℝ := fun ω ↦ (2 * γ) * ⟪W ω, Z m ω⟫
  let f₃ : Ω → ℝ := fun ω ↦ 2 * γ ^ 2 * (K_F * C_bnd)
  let f₄ : Ω → ℝ := fun ω ↦ 2 * γ ^ 2 * E.indicator (fun ω' ↦ ‖Z m ω'‖ ^ 2) ω
  have hf₁_int : Integrable f₁ P := hint_m.const_mul _
  have hf₂_int : Integrable f₂ P := (hZ_mda.integrable_inner_left hW_L2 hZm_L2).const_mul (2 * γ)
  have hf₃_int : Integrable f₃ P := integrable_const _
  have hf₄_int : Integrable f₄ P :=
    (integrable_indicator_sq_of_memLp hZ_ind_L2).const_mul (2 * γ ^ 2)
  have hpt : ∀ ω, E.indicator (fun ω' ↦ ‖Y (m + 1) ω' - xStar‖ ^ 2) ω ≤
      f₁ ω + f₂ ω + f₃ ω + f₄ ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    · have hω' := mem_duflo_goodTailPrefix_iff _ _ _ _ _ _ |>.mp hω m hjm le_rfl
      have hquad := hF_quad (Y m ω)
        (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hω'.trans hε1)
      have hMeps : M_F * ‖Y m ω - xStar‖ ≤ τ - κ := by
        have hM1 : M_F / (M_F + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        calc M_F * ‖Y m ω - xStar‖ ≤ M_F * ((τ - κ) / (M_F + 1)) :=
              mul_le_mul_of_nonneg_left (hω'.trans (min_le_right _ _)) hM_F
          _ = (M_F / (M_F + 1)) * (τ - κ) := by ring
          _ ≤ 1 * (τ - κ) := mul_le_mul_of_nonneg_right hM1 (by linarith)
          _ = τ - κ := one_mul _
      have hdrift : ⟪Y m ω - xStar, F (Y m ω)⟫ ≤ -κ * ‖Y m ω - xStar‖ ^ 2 := by
        have h1 : ⟪Y m ω - xStar, F (Y m ω)⟫ =
            ⟪Y m ω - xStar, F (Y m ω) + τ • (Y m ω - xStar)⟫ - τ * ‖Y m ω - xStar‖ ^ 2 := by
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
        have h2 := (real_inner_le_norm (Y m ω - xStar) _).trans
          (mul_le_mul_of_nonneg_left hquad (norm_nonneg _))
        nlinarith [mul_le_mul_of_nonneg_right hMeps (sq_nonneg ‖Y m ω - xStar‖)]
      have hFY_bnd : ‖F (Y m ω)‖ ^ 2 ≤ K_F * C_bnd :=
        (hF_bdd (Y m ω)).trans (mul_le_mul_of_nonneg_left
          (by linarith [pow_le_pow_left₀ (norm_nonneg _) (hY_norm_le ω hω) 2]) hK_F.le)
      have hsq : ‖Y (m + 1) ω - xStar‖ ^ 2 = ‖Y m ω - xStar‖ ^ 2 +
          2 * γ * ⟪Y m ω - xStar, F (Y m ω)⟫ + 2 * γ * ⟪Y m ω - xStar, Z m ω⟫ +
          γ ^ 2 * ‖F (Y m ω) + Z m ω‖ ^ 2 := by
        rw [hY_rec ω, norm_add_sq_real, inner_smul_right, inner_add_right, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ γ), mul_pow]; ring
      dsimp only [f₁, f₂, f₃, f₄, W]
      simp only [Set.indicator_of_mem hω, hsq]
      nlinarith [mul_le_mul_of_nonneg_left hdrift (by positivity : 0 ≤ 2 * γ),
        mul_le_mul_of_nonneg_left (norm_add_sq_le_two_mul (F (Y m ω)) (Z m ω)) (sq_nonneg γ),
        mul_le_mul_of_nonneg_left hFY_bnd (by positivity : 0 ≤ 2 * γ ^ 2)]
    · dsimp only [f₁, f₂, f₃, f₄, W]
      simp only [Set.indicator_of_notMem hω, inner_zero_left, mul_zero, add_zero, zero_add]
      positivity
  have hmart : ∫ ω, f₂ ω ∂P = 0 := by
    dsimp only [f₂]
    rw [integral_const_mul, hZ_mda.integral_inner_left_eq_zero hW_sm hW_L2 hZm_L2, mul_zero]
  have hf₄_int_bnd : ∫ ω, f₄ ω ∂P ≤ 2 * γ ^ 2 * (K_Γ * C_bnd) := by
    dsimp only [f₄]; rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htr := duflo_noise_condExp_sq_eq_trace_of_memLp hcond_cov hZ_L2 (n := m + 1) (by omega)
    rw [← dufloShiftFiltration_apply 𝒢 m] at htr
    change P[fun ω' ↦ ‖Z m ω'‖ ^ 2 | ℱ m] =ᵐ[P] fun ω ↦ (Γ (Y m ω)).trace at htr
    have hcond_ind : P[E.indicator (fun ω' ↦ ‖Z m ω'‖ ^ 2) | ℱ m] =ᵐ[P]
        E.indicator (fun ω' ↦ (Γ (Y m ω')).trace) := by
      filter_upwards [condExp_indicator (hZm_L2.integrable_norm_pow two_ne_zero) hE_sm, htr]
        with ω h1 h2
      rw [h1]; by_cases hω : ω ∈ E <;> simp [hω, h2]
    have hint_Etr : Integrable (E.indicator (fun ω' ↦ (Γ (Y m ω')).trace)) P :=
      (integrable_condExp (m := ℱ m)).congr hcond_ind
    have hle_pt : ∀ ω, E.indicator (fun ω' ↦ (Γ (Y m ω')).trace) ω ≤ K_Γ * C_bnd := fun ω ↦ by
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        exact (hΓ_bdd (Y m ω)).trans (mul_le_mul_of_nonneg_left
          (by linarith [pow_le_pow_left₀ (norm_nonneg _) (hY_norm_le ω hω) 2]) hK_Γ.le)
      · rw [Set.indicator_of_notMem hω]; positivity
    calc ∫ ω, E.indicator (fun ω' ↦ ‖Z m ω'‖ ^ 2) ω ∂P
        = ∫ ω, P[E.indicator (fun ω' ↦ ‖Z m ω'‖ ^ 2) | ℱ m] ω ∂P :=
          (integral_condExp (ℱ.le m)).symm
      _ = ∫ ω, E.indicator (fun ω' ↦ (Γ (Y m ω')).trace) ω ∂P := integral_congr_ae hcond_ind
      _ ≤ ∫ _, K_Γ * C_bnd ∂P := integral_mono hint_Etr (integrable_const _) hle_pt
      _ = K_Γ * C_bnd := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hint12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := hf₁_int.add hf₂_int
  have hint123 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P := hint12.add hf₃_int
  have hint_le := integral_mono hint_m1_E (hint123.add hf₄_int) hpt
  simp only [Pi.add_apply] at hint_le
  rw [integral_add hint123 hf₄_int, integral_add hint12 hf₃_int,
    integral_add hf₁_int hf₂_int, hmart, add_zero] at hint_le
  have h1 : ∫ ω, f₁ ω ∂P = (1 - 2 * κ / ((m : ℝ) + 1)) *
      ∫ ω, E.indicator (fun ω' ↦ ‖Y m ω' - xStar‖ ^ 2) ω ∂P := by
    dsimp only [f₁, γ]; rw [integral_const_mul]; rfl
  have h34 : ∫ ω, f₃ ω ∂P + 2 * γ ^ 2 * (K_Γ * C_bnd) =
      2 * (K_F + K_Γ) * C_bnd / ((m : ℝ) + 1) ^ 2 := by
    dsimp only [f₃, γ]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, inv_pow, div_eq_mul_inv]; ring
  have hle_goal := hle_ind.trans hint_le
  dsimp only [E1, E, Y, ε, C_bnd] at hle_goal h1 h34
  linarith

/-- Closed stopped second-moment bound along good tail prefixes (`duflo_goodTailPrefix`), without
requiring `A 1 ∈ L²`. -/
theorem duflo_stoppedSqNormIntegral_closed_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {K_F K_Γ τ M_F κ : ℝ} {j : ℕ}
    (hAB_rec : ∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω)
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hF_cont : Continuous F) (hK_F : 0 < K_F) (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    (hK_Γ : 0 < K_Γ) (hΓ_bdd : ∀ x, (Γ x).trace ≤ K_Γ * (1 + ‖x‖ ^ 2))
    (hZ_L2 : ∀ n ≥ 1, MemLp (fun ω ↦ B (n + 1) ω - F (A n ω)) 2 P)
    (hM_F : 0 ≤ M_F) (hκ : 0 < κ) (hκτ : κ < τ) (h4κ : 4 * κ < (j : ℝ) + 1)
    (hF_quad : ∀ y ∈ Metric.closedBall xStar 1, ‖F y + τ • (y - xStar)‖ ≤ M_F * ‖y - xStar‖ ^ 2) :
    let Y := fun m ω ↦ A (m + 1) ω
    let ε := min 1 ((τ - κ) / (M_F + 1))
    ∃ C_u : ℝ, 0 ≤ C_u ∧ ∀ i ≥ j,
      ∫ ω, (duflo_goodTailPrefix Y xStar ε j i).indicator
          (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2) ω ∂P ≤
        C_u * ((i : ℝ) + 1) ^ (-2 * κ) +
        C_u * ((i : ℝ) + 1) ^ (-2 * κ) *
          ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) := by
  classical
  intro Y ε
  let u : ℕ → ℝ := fun i ↦
    ∫ ω, (duflo_goodTailPrefix Y xStar ε j i).indicator (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2) ω ∂P
  let C_step : ℝ := 2 * (K_F + K_Γ) * (1 + (1 + ‖xStar‖) ^ 2)
  let w : ℕ → ℝ := fun i ↦ ∏ t ∈ Finset.Ico j i, (1 - 2 * κ / ((t : ℝ) + 1))
  have hw_pos : ∀ i, 0 < w i := fun i ↦ Finset.prod_pos fun t ht ↦ by
    have htj : (j : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp ht).1
    rw [sub_pos, div_lt_one (by positivity : (0 : ℝ) < (t : ℝ) + 1)]; linarith
  have hw_eq_prod : ∀ t ≥ j, w (t + 1) = stepContractionProd j (2 * κ) t := fun t ht ↦ by
    dsimp only [w]; rw [stepContractionProd_def]
    exact Finset.prod_congr (by ext s; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl
  obtain ⟨c_lo, c_hi, hlo_pos, hlo_le_hi, hβ_bnd⟩ :=
    stepContractionProd_two_sided_bound (by linarith : 0 < 2 * κ)
      (by linarith : 2 * (2 * κ) < (j : ℝ) + 1)
  have hhi_pos : 0 < c_hi := hlo_pos.trans_le hlo_le_hi
  have hiter : ∀ i ≥ j, u i / w i ≤
      u j + ∑ t ∈ Finset.Ico j i, (C_step / ((t : ℝ) + 1) ^ 2) / w (t + 1) := fun i hi ↦ by
    induction i, hi using Nat.le_induction with
    | base => simp [w]
    | succ m hm ih =>
      have hrec := duflo_stoppedSqNormIntegral_succ_le hm hAB_rec hA_adapt hB_adapt hcond_mean
        hcond_cov hF_cont hK_F hF_bdd hK_Γ hΓ_bdd hZ_L2 hM_F hκτ hF_quad
      change u (m + 1) ≤ (1 - 2 * κ / ((m : ℝ) + 1)) * u m + C_step / ((m : ℝ) + 1) ^ 2 at hrec
      have hwm : w (m + 1) = w m * (1 - 2 * κ / ((m : ℝ) + 1)) := by
        dsimp only [w]; rw [Finset.prod_Ico_succ_top hm]
      have hdiv : u (m + 1) / w (m + 1) ≤
          u m / w m + (C_step / ((m : ℝ) + 1) ^ 2) / w (m + 1) := by
        rw [div_le_iff₀ (hw_pos (m + 1)), add_mul, hwm, ← mul_assoc, div_mul_cancel₀ _
          (hw_pos m).ne', mul_comm (u m) _, ← hwm, div_mul_cancel₀ _ (hw_pos (m + 1)).ne']
        exact hrec
      rw [Finset.sum_Ico_succ_top hm]; linarith
  have huj_le : u j ≤ 1 := by
    have hY_adapt : StronglyAdapted (dufloShiftFiltration 𝒢) Y := fun k ↦ by
      rw [dufloShiftFiltration_apply]; exact hA_adapt (k + 1)
    have hEj : MeasurableSet (duflo_goodTailPrefix Y xStar ε j j) :=
      (dufloShiftFiltration 𝒢).le j _ (duflo_goodTailPrefix_measurable hY_adapt xStar ε j j)
    have hint_j := integrable_indicator_sq_of_memLp
      (memLp_indicator_sub_of_norm_le_one P hY_adapt xStar hEj fun ω hω ↦
        (mem_duflo_goodTailPrefix_iff _ _ _ _ _ _ |>.mp hω j le_rfl le_rfl).trans (min_le_left _ _))
    exact (integral_mono hint_j (integrable_const (1 : ℝ)) fun ω ↦ by
      by_cases hω : ω ∈ duflo_goodTailPrefix Y xStar ε j j
      · rw [Set.indicator_of_mem hω]
        exact pow_le_one₀ (norm_nonneg _) ((mem_duflo_goodTailPrefix_iff _ _ _ _ _ _ |>.mp hω j
          le_rfl le_rfl).trans (min_le_left _ _))
      · rw [Set.indicator_of_notMem hω]; exact zero_le_one).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  let C₁ : ℝ := c_hi * (2 : ℝ) ^ (2 * κ)
  let C₂ : ℝ := C₁ * (C_step * c_lo⁻¹)
  let C_u : ℝ := max (((j : ℝ) + 1) ^ (2 * κ)) (max C₁ C₂)
  refine ⟨C_u, le_trans (by positivity) (le_max_left _ _), fun i hi ↦ ?_⟩
  rcases eq_or_lt_of_le hi with hij | hji
  · rw [← hij]
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hpow : (1 : ℝ) = ((j : ℝ) + 1) ^ (2 * κ) * ((j : ℝ) + 1) ^ (-2 * κ) := by
      rw [← Real.rpow_add hj1, show 2 * κ + -2 * κ = 0 by ring, Real.rpow_zero]
    have hnonneg : 0 ≤ C_u * ((j : ℝ) + 1) ^ (-2 * κ) *
        ∑ t ∈ Finset.Icc j (j - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) :=
      mul_nonneg (mul_nonneg (le_trans (by positivity) (le_max_left _ _))
          (Real.rpow_nonneg hj1.le _))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _)
    have hj_le := mul_le_mul_of_nonneg_right (le_max_left (((j : ℝ) + 1) ^ (2 * κ)) (max C₁ C₂))
      (Real.rpow_nonneg hj1.le (-2 * κ))
    linarith [huj_le.trans_eq hpow]
  · have hi1 : 1 ≤ i := by omega
    have hwi_bnd : w i ≤ C₁ * ((i : ℝ) + 1) ^ (-2 * κ) := by
      rw [show w i = stepContractionProd j (2 * κ) (i - 1) from by
        simpa [Nat.sub_add_cancel hi1] using hw_eq_prod (i - 1) (by omega)]
      have h1 := (hβ_bnd (i - 1)).2
      have hcast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi1
      rw [hcast, show -(2 * κ) = -2 * κ by ring] at h1
      have hpow := Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith [(by exact_mod_cast hi1 : (1 : ℝ) ≤ i)] : ((i : ℝ) + 1) / 2 ≤ (i : ℝ))
        (by linarith : -2 * κ ≤ 0)
      have hdiv2 : (((i : ℝ) + 1) / 2) ^ (-2 * κ) =
          (2 : ℝ) ^ (2 * κ) * ((i : ℝ) + 1) ^ (-2 * κ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
      exact h1.trans ((mul_le_mul_of_nonneg_left (hpow.trans_eq hdiv2) hhi_pos.le).trans_eq
        (by dsimp only [C₁]; ring))
    have hsum_bnd : ∑ t ∈ Finset.Ico j i, (C_step / ((t : ℝ) + 1) ^ 2) / w (t + 1) ≤
        (C_step * c_lo⁻¹) * ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) := by
      rw [show Finset.Ico j i = Finset.Icc j (i - 1) from by
        ext t; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega, Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hwt_inv : (w (t + 1))⁻¹ ≤ c_lo⁻¹ * ((t : ℝ) + 1) ^ (2 * κ) := by
        rw [hw_eq_prod t (Finset.mem_Icc.mp ht).1]
        exact ((inv_le_inv₀ (stepContractionProd_pos (by linarith : 2 * (2 * κ) < (j : ℝ) + 1) t)
          (mul_pos hlo_pos (Real.rpow_pos_of_pos ht1 _))).mpr (hβ_bnd t).1).trans_eq
          (by rw [mul_inv, ← Real.rpow_neg ht1.le, neg_neg])
      calc (C_step / ((t : ℝ) + 1) ^ 2) / w (t + 1)
          = (C_step / ((t : ℝ) + 1) ^ 2) * (w (t + 1))⁻¹ := div_eq_mul_inv _ _
        _ ≤ (C_step / ((t : ℝ) + 1) ^ 2) * (c_lo⁻¹ * ((t : ℝ) + 1) ^ (2 * κ)) :=
            mul_le_mul_of_nonneg_left hwt_inv (by positivity)
        _ = (C_step * c_lo⁻¹) * (((t : ℝ) + 1) ^ (2 * κ) * ((t : ℝ) + 1) ^ (-2 : ℝ)) := by
            rw [show ((t : ℝ) + 1) ^ (-2 : ℝ) = (((t : ℝ) + 1) ^ 2)⁻¹ by
              rw [← Real.rpow_natCast, ← Real.rpow_neg ht1.le]; norm_num]; ring
        _ = (C_step * c_lo⁻¹) * ((t : ℝ) + 1) ^ (2 * κ - 2) := by
            rw [← Real.rpow_add ht1, show 2 * κ + -2 = 2 * κ - 2 by ring]
    have hsum_nn : 0 ≤ u j + ∑ t ∈ Finset.Ico j i, (C_step / ((t : ℝ) + 1) ^ 2) / w (t + 1) :=
      add_nonneg (integral_nonneg fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun t _ ↦ div_nonneg (by positivity) (hw_pos (t + 1)).le)
    have hC1 : C₁ ≤ C_u := (le_max_left _ _).trans (le_max_right _ _)
    have hC2 : C₂ ≤ C_u := (le_max_right _ _).trans (le_max_right _ _)
    have hs_nn : 0 ≤ ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    calc u i
        ≤ w i * (u j + ∑ t ∈ Finset.Ico j i, (C_step / ((t : ℝ) + 1) ^ 2) / w (t + 1)) :=
          (div_le_iff₀ (hw_pos i)).mp (hiter i hi) |>.trans_eq (mul_comm _ _)
      _ ≤ (C₁ * ((i : ℝ) + 1) ^ (-2 * κ)) * (1 + (C_step * c_lo⁻¹) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2)) :=
          mul_le_mul hwi_bnd (add_le_add huj_le hsum_bnd) hsum_nn (by positivity)
      _ = C₁ * ((i : ℝ) + 1) ^ (-2 * κ) + C₂ * ((i : ℝ) + 1) ^ (-2 * κ) *
            ∑ t ∈ Finset.Icc j (i - 1), ((t : ℝ) + 1) ^ (2 * κ - 2) := by
          dsimp only [C₂]; ring
      _ ≤ _ := by gcongr

/-- Exact iterated contraction-product expansion of `A (n + 1) ω - xStar` for `n ≥ N₁ ≥ 1`. -/
theorem duflo_sa_iterated_eq {Ω : Type*} {d : ℕ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hAB_rec : ∀ m ≥ 1, ∀ ω, A (m + 1) ω = A m ω + (m : ℝ)⁻¹ • B (m + 1) ω)
    (xStar : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    {N₁ n : ℕ} (hN₁ : 1 ≤ N₁) (hN₁τ : 2 * τ < (N₁ : ℝ) + 1) (hN₁n : N₁ ≤ n) (ω : Ω) :
    A (n + 1) ω - xStar =
      stepContractionProd N₁ τ (n - 1) • (A (N₁ + 1) ω - xStar) +
      stepContractionProd N₁ τ (n - 1) • ∑ i ∈ Finset.Ico N₁ n,
        (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) •
          (F (A (i + 1) ω) + τ • (A (i + 1) ω - xStar)) +
      stepContractionProd N₁ τ (n - 1) • ∑ i ∈ Finset.Ico N₁ n,
        (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) •
          (B (i + 2) ω - F (A (i + 1) ω)) := by
  induction n, hN₁n using Nat.le_induction with
  | base => simp [stepContractionProd_def, Finset.Icc_eq_empty (by omega : ¬ N₁ ≤ N₁ - 1)]
  | succ k hk ih =>
    let γ : ℝ := ((k : ℝ) + 1)⁻¹
    let p : ℝ := stepContractionProd N₁ τ k
    have hrec : A (k + 2) ω = A (k + 1) ω + γ • B (k + 2) ω := by
      simpa [γ, Nat.cast_add, Nat.cast_one] using hAB_rec (k + 1) (by omega) ω
    have hstep : A (k + 2) ω - xStar = (1 - τ / ((k : ℝ) + 1)) • (A (k + 1) ω - xStar) +
        γ • (F (A (k + 1) ω) + τ • (A (k + 1) ω - xStar)) +
        γ • (B (k + 2) ω - F (A (k + 1) ω)) := by
      rw [hrec]
      simp only [sub_smul, one_smul, div_eq_mul_inv, smul_add, smul_sub, smul_smul]
      dsimp only [γ]; rw [mul_comm τ ((k : ℝ) + 1)⁻¹]; abel
    have hprod : (1 - τ / ((k : ℝ) + 1)) * stepContractionProd N₁ τ (k - 1) = p := by
      rw [mul_comm, ← stepContractionProd_pred_mul hk hN₁ τ]
    have h1 : (1 - τ / ((k : ℝ) + 1)) • (A (k + 1) ω - xStar) =
        p • (A (N₁ + 1) ω - xStar) +
        p • ∑ i ∈ Finset.Ico N₁ k, (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) •
            (F (A (i + 1) ω) + τ • (A (i + 1) ω - xStar)) +
        p • ∑ i ∈ Finset.Ico N₁ k, (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) •
            (B (i + 2) ω - F (A (i + 1) ω)) := by
      rw [ih]; simp only [smul_add, smul_smul, hprod]
    have hp_ne : p ≠ 0 := (stepContractionProd_pos hN₁τ k).ne'
    have hadd : ∀ s v : EuclideanSpace ℝ (Fin d), p • (s + (γ / p) • v) = p • s + γ • v :=
      fun s v ↦ by rw [smul_add, smul_smul, mul_div_cancel₀ _ hp_ne]
    rw [hstep, h1, show k + 1 - 1 = k by omega, Finset.sum_Ico_succ_top hk,
      Finset.sum_Ico_succ_top hk]
    dsimp only [γ, p] at hadd ⊢
    rw [hadd, hadd]; abel

/-! ### Step 3: Subcritical Almost-Sure Convergence Rate (`0 < τ < 1/2`) -/

private lemma duflo_sa_rate_ae_of_lt_half_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {K_F K_Γ τ : ℝ}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hAB_rec : ∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hF_c2 : ContDiff ℝ 2 F) (hF_zero : F xStar = 0)
    (hF_attr : ∀ x, x ≠ xStar → ⟪F x, x - xStar⟫ < 0)
    (hK_F : 0 < K_F) (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    (hK_Γ : 0 < K_Γ) (hΓ_bdd : ∀ x, (Γ x).trace ≤ K_Γ * (1 + ‖x‖ ^ 2))
    (hZ_L2 : ∀ n ≥ 1, MemLp (fun ω ↦ B (n + 1) ω - F (A n ω)) 2 P)
    (hτ : 0 < τ) (hF_fderiv : fderiv ℝ F xStar = (-τ) • ContinuousLinearMap.id ℝ _)
    (hτ_lt : τ < 1 / 2) :
    ∃ W : Ω → EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ • (A n ω - xStar)) atTop (𝓝 (W ω)) := by
  classical
  let ℱ := dufloShiftFiltration 𝒢
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦ A (m + 1) ω
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦ B (m + 2) ω - F (A (m + 1) ω)
  have hY_adapt : StronglyAdapted ℱ Y := fun m ↦ by
    rw [dufloShiftFiltration_apply]; exact hA_adapt (m + 1)
  have hAS_Y : ∀ᵐ ω ∂P, Tendsto (fun m ↦ Y m ω) atTop (𝓝 xStar) :=
    (duflo_sa_a_s_converges_of_memLp hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov
      hF_c2.continuous hF_zero hF_attr hK_F hF_bdd hK_Γ hΓ_bdd hZ_L2).mono fun _ hω ↦
      hω.comp (tendsto_add_atTop_nat 1)
  have hZ_mda := duflo_noise_isMartingaleDifference_of_memLp hA_adapt hB_adapt hF_c2.continuous
    hcond_mean hZ_L2 ℱ (dufloShiftFiltration_apply 𝒢)
  let κ : ℝ := 3 * τ / 4
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith
  have hκ_lt : κ < τ := by dsimp only [κ]; linarith
  let N₁ : ℕ := Nat.floor (2 * τ) + 1
  have hN₁ : 1 ≤ N₁ := Nat.le_add_left 1 _
  have hN₁τ : 2 * τ < (N₁ : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (2 * τ); dsimp only [N₁]; push_cast; linarith
  obtain ⟨c_lo, _, hlo_pos, _, hβ_bnd⟩ := stepContractionProd_two_sided_bound hτ hN₁τ
  obtain ⟨c, _, hc_lim⟩ := tendsto_stepContractionProd_mul_rpow hτ hN₁τ
  obtain ⟨M_F, hM_F, hF_quad⟩ := duflo_taylor_quad_bound hF_c2 hF_zero hF_fderiv
  let ε : ℝ := min 1 ((τ - κ) / (M_F + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have hε1 : ε ≤ 1 := min_le_left _ _
  let coeff : ℕ → ℝ := fun i ↦
    if i < N₁ then 0 else ((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i
  have hcoeff_bnd : ∀ i, |coeff i| ≤ c_lo⁻¹ * ((i : ℝ) + 1) ^ (τ - 1) := fun i ↦ by
    dsimp only [coeff]; split_ifs with hi
    · rw [abs_zero]; positivity
    · have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hβ_pos := stepContractionProd_pos hN₁τ i
      have hinv : (stepContractionProd N₁ τ i)⁻¹ ≤ c_lo⁻¹ * ((i : ℝ) + 1) ^ τ :=
        ((inv_le_inv₀ hβ_pos (mul_pos hlo_pos (Real.rpow_pos_of_pos hi1 _))).mpr
          (hβ_bnd i).1).trans_eq (by rw [mul_inv, ← Real.rpow_neg hi1.le, neg_neg])
      rw [abs_of_nonneg (div_nonneg (by positivity) hβ_pos.le), div_eq_mul_inv]
      refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq ?_
      rw [← Real.rpow_neg_one ((i : ℝ) + 1), mul_left_comm, ← Real.rpow_add hi1, add_comm (-1) τ,
        ← sub_eq_add_neg]
  have hmart_event := hZ_mda.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event
    (fun m ↦ hZ_L2 (m + 1) (by omega)) coeff
  have htrace_all : ∀ᵐ ω ∂P, ∀ m, P[fun ω' ↦ ‖Z m ω'‖ ^ 2 | ℱ m] ω = (Γ (Y m ω)).trace :=
    ae_all_iff.mpr fun m ↦ by
      have htr := duflo_noise_condExp_sq_eq_trace_of_memLp hcond_cov hZ_L2 (n := m + 1) (by omega)
      rwa [← dufloShiftFiltration_apply 𝒢 m] at htr
  have hcond_nn_all : ∀ᵐ ω ∂P, ∀ m, 0 ≤ P[fun ω' ↦ ‖Z m ω'‖ ^ 2 | ℱ m] ω :=
    ae_all_iff.mpr fun m ↦ condExp_nonneg (m := ℱ m) (ae_of_all _ fun _ ↦ sq_nonneg _)
  let J₀ : ℕ := max N₁ (Nat.floor (4 * κ) + 1)
  let T : ℕ → Set Ω := fun j ↦ {ω | ∀ t, j ≤ t → ‖Y t ω - xStar‖ ≤ ε}
  have hT_meas : ∀ j, MeasurableSet (T j) := fun j ↦ by
    rw [show T j = ⋂ t : {t : ℕ // j ≤ t}, {ω | ‖Y t.1 ω - xStar‖ ≤ ε} by ext; simp [T]]
    exact MeasurableSet.iInter fun t ↦
      (((hY_adapt t.1).sub stronglyMeasurable_const).norm.mono (ℱ.le t.1)).measurable
        measurableSet_Iic
  have hT_ae : ∀ᵐ ω ∂P, ∃ j ≥ J₀, ω ∈ T j := hAS_Y.mono fun ω hω ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hω.eventually (Metric.closedBall_mem_nhds xStar hε_pos))
    exact ⟨max J₀ K, le_max_left _ _, fun t ht ↦
      mem_closedBall_iff_norm.mp (hK t ((le_max_right J₀ K).trans ht))⟩
  have htail_sq_ae : ∀ j ≥ J₀, ∀ᵐ ω ∂P, ω ∈ T j →
      Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (τ - 1) * ‖Y i ω - xStar‖ ^ 2) := fun j hj ↦ by
    have h4κ : 4 * κ < (j : ℝ) + 1 := by
      have hjfl : ((Nat.floor (4 * κ) + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (le_max_right N₁ (Nat.floor (4 * κ) + 1)).trans hj
      push_cast at hjfl; linarith [Nat.lt_floor_add_one (4 * κ)]
    obtain ⟨C_u, hCu_nn, hu_bnd⟩ := duflo_stoppedSqNormIntegral_closed_bound hAB_rec hA_adapt
      hB_adapt hcond_mean hcond_cov hF_c2.continuous hK_F hF_bdd hK_Γ hΓ_bdd hZ_L2
      hM_F hκ_pos hκ_lt h4κ hF_quad
    let S₂ : ℝ := ∑' t : ℕ, ((t : ℝ) + 1) ^ (2 * κ - 2)
    have hS₂_sum := summable_one_add_rpow_of_lt_neg_one
      (by dsimp only [κ]; linarith : 2 * κ - 2 < -1)
    have hsum_u : Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (τ - 1) *
        ∫ ω, (duflo_goodTailPrefix Y xStar ε j i).indicator
          (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2) ω ∂P) := by
      rw [← summable_nat_add_iff j]
      refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (integral_nonneg fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _)) (fun m ↦ ?_)
        ((summable_nat_add_iff j).mpr (summable_one_add_rpow_of_lt_neg_one
          (by dsimp only [κ]; linarith : τ - 2 * κ - 1 < -1)) |>.mul_left (C_u * (1 + S₂)))
      have hi1 : (0 : ℝ) < ((m + j : ℕ) : ℝ) + 1 := by positivity
      have hS₂_le := hS₂_sum.sum_le_tsum (Finset.Icc j (m + j - 1))
        fun _ _ ↦ Real.rpow_nonneg (by positivity) _
      have h12 : ∫ ω, (duflo_goodTailPrefix Y xStar ε j (m + j)).indicator
            (fun ω' ↦ ‖Y (m + j) ω' - xStar‖ ^ 2) ω ∂P ≤
          C_u * (1 + S₂) * (((m + j : ℕ) : ℝ) + 1) ^ (-2 * κ) := by
        have h1 := hu_bnd (m + j) (Nat.le_add_left j m)
        have h2 := mul_le_mul_of_nonneg_left hS₂_le
          (mul_nonneg hCu_nn (Real.rpow_nonneg hi1.le (-2 * κ)))
        dsimp only [Y, ε, S₂] at h1 h2 ⊢
        exact (h1.trans (add_le_add le_rfl h2)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left h12 (Real.rpow_nonneg hi1.le _)).trans_eq
        (by rw [mul_left_comm, ← Real.rpow_add hi1, show τ - 1 + -2 * κ = τ - 2 * κ - 1 by ring])
    let g : ℕ → Ω → ℝ := fun i ω ↦ if i < j then 0 else
      ((i : ℝ) + 1) ^ (τ - 1) * (T j).indicator (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2) ω
    have hg_ind_int : ∀ i ≥ j, Integrable ((T j).indicator (fun ω' ↦ ‖Y i ω' - xStar‖ ^ 2)) P :=
      fun i hij ↦ integrable_indicator_sq_of_memLp
        (memLp_indicator_sub_of_norm_le_one P hY_adapt xStar (hT_meas j)
          fun _ hω ↦ (hω i hij).trans hε1)
    have hg_int : ∀ i, Integrable (g i) P := fun i ↦ by
      dsimp only [g]; split_ifs with hij
      · exact integrable_zero _ _ _
      · exact (hg_ind_int i (by omega)).const_mul _
    have hg_sum : Summable (fun i ↦ ∫ ω, g i ω ∂P) := by
      rw [← summable_nat_add_iff j]
      refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun ω ↦ by
        dsimp only [g]; simp only [show ¬(m + j < j) by omega, ↓reduceIte]
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _))
        (fun m ↦ ?_) ((summable_nat_add_iff j).mpr hsum_u)
      dsimp only [g]; simp only [show ¬(m + j < j) by omega, ↓reduceIte, integral_const_mul]
      have hEj_int := integrable_indicator_sq_of_memLp
        (memLp_indicator_sub_of_norm_le_one P hY_adapt xStar
          (ℱ.le (m + j) _ (duflo_goodTailPrefix_measurable hY_adapt xStar ε j (m + j)))
          fun _ hω ↦ (mem_duflo_goodTailPrefix_iff _ _ _ _ _ _ |>.mp hω
            (m + j) (Nat.le_add_left j m) le_rfl).trans hε1)
      exact mul_le_mul_of_nonneg_left (integral_mono (hg_ind_int (m + j) (by omega)) hEj_int
        (Set.indicator_le_indicator_of_subset (fun _ hω t hjt _ ↦ hω t hjt)
          fun _ ↦ sq_nonneg _)) (Real.rpow_nonneg (by positivity) _)
    refine (ae_summable_of_nonneg_of_summable_integral hg_int (fun i ↦ ae_of_all _ fun ω ↦ by
      dsimp only [g]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Set.indicator_apply_nonneg fun _ ↦ sq_nonneg _)) hg_sum).mono fun ω hω hωT ↦ ?_
    rw [← summable_nat_add_iff j]
    exact ((summable_nat_add_iff j).mpr hω).congr fun m ↦ by
      dsimp only [g]; simp only [show ¬(m + j < j) by omega, ↓reduceIte, Set.indicator_of_mem hωT]
  have htail_all : ∀ᵐ ω ∂P, ∀ j, J₀ ≤ j → ω ∈ T j →
      Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (τ - 1) * ‖Y i ω - xStar‖ ^ 2) :=
    ae_all_iff.mpr fun j ↦
      if hj : J₀ ≤ j then (htail_sq_ae j hj).mono fun _ h _ hT ↦ h hT
      else ae_of_all _ fun _ h _ ↦ absurd h hj
  have hae_conv : ∀ᵐ ω ∂P, ∃ L : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ • (A n ω - xStar)) atTop (𝓝 L) := by
    filter_upwards [hmart_event, htrace_all, hcond_nn_all, hAS_Y, hT_ae, htail_all]
      with ω hmart htr hcnn hYω ⟨j, hjJ, hωT⟩ hts
    have hvar_sum : Summable (fun m ↦ coeff m ^ 2 * P[fun ω' ↦ ‖Z m ω'‖ ^ 2 | ℱ m] ω) := by
      obtain ⟨M_ω, hM_ω⟩ := eventually_atTop.mp (hYω.norm.eventually
        (Iic_mem_nhds (by linarith : ‖xStar‖ < ‖xStar‖ + 1)))
      let C_var : ℝ := c_lo⁻¹ ^ 2 * (K_Γ * (1 + (‖xStar‖ + 1) ^ 2))
      rw [← summable_nat_add_iff M_ω]
      refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (sq_nonneg _) (hcnn (m + M_ω)))
        (fun m ↦ ?_) ((summable_nat_add_iff M_ω).mpr
          ((summable_one_add_rpow_of_lt_neg_one (by linarith : 2 * τ - 2 < -1)).mul_left C_var))
      have h1 : coeff (m + M_ω) ^ 2 ≤ c_lo⁻¹ ^ 2 * ((m + M_ω : ℕ) + 1 : ℝ) ^ (2 * τ - 2) := by
        have hc := pow_le_pow_left₀ (abs_nonneg _) (hcoeff_bnd (m + M_ω)) 2
        have hrpow : ((((m + M_ω : ℕ) : ℝ) + 1) ^ (τ - 1)) ^ (2 : ℕ) =
            (((m + M_ω : ℕ) : ℝ) + 1) ^ (2 * τ - 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
        rwa [sq_abs, mul_pow, hrpow] at hc
      have h2 : P[fun ω' ↦ ‖Z (m + M_ω) ω'‖ ^ 2 | ℱ (m + M_ω)] ω ≤
          K_Γ * (1 + (‖xStar‖ + 1) ^ 2) := by
        rw [htr (m + M_ω)]
        exact (hΓ_bdd _).trans (mul_le_mul_of_nonneg_left
          (by gcongr; exact hM_ω (m + M_ω) (by omega)) hK_Γ.le)
      exact (mul_le_mul h1 h2 (hcnn (m + M_ω)) (by positivity)).trans_eq
        (by dsimp only [C_var]; ring)
    obtain ⟨S_lim, hSω⟩ := hmart hvar_sum
    let rem : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ coeff i • (F (Y i ω) + τ • (Y i ω - xStar))
    have hrem_sum : Summable rem := by
      rw [← summable_nat_add_iff j]
      refine Summable.of_norm_bounded (((summable_nat_add_iff j).mpr (hts j hjJ hωT)).mul_left
          (c_lo⁻¹ * M_F)) fun m ↦ ?_
      have hq := hF_quad (Y (m + j) ω) (by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (hωT (m + j) (Nat.le_add_left j m)).trans hε1)
      dsimp only [rem]; rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hcoeff_bnd (m + j)) hq (norm_nonneg _) (by positivity)).trans_eq (by ring)
    let R_lim : EuclideanSpace ℝ (Fin d) := ∑' i, rem i
    have hRω : Tendsto (fun n ↦ ∑ i ∈ Finset.Ico N₁ n, rem i) atTop (𝓝 R_lim) :=
      hrem_sum.hasSum.tendsto_sum_nat.congr' ((eventually_ge_atTop N₁).mono fun n hn ↦ by
        dsimp only
        rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive rem (Nat.zero_le N₁) hn,
          Nat.Ico_zero_eq_range,
          Finset.sum_eq_zero fun i hi ↦ by simp [rem, coeff, Finset.mem_range.mp hi], zero_add])
    have hSω' : Tendsto (fun n ↦ ∑ i ∈ Finset.Ico N₁ n, coeff i • Z i ω) atTop (𝓝 S_lim) :=
      hSω.congr' ((eventually_ge_atTop N₁).mono fun n hn ↦ by
        simp only [weightedNoiseSum_def]
        rw [← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive (f := fun i ↦ coeff i • Z i ω) (Nat.zero_le N₁) hn,
          Nat.Ico_zero_eq_range,
          Finset.sum_eq_zero fun i hi ↦ by simp [coeff, Finset.mem_range.mp hi], zero_add])
    have hfac_lim : Tendsto (fun m : ℕ ↦ 1 - τ / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      simpa [sub_zero, div_eq_mul_inv, mul_zero] using tendsto_const_nhds.sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m ↦ one_div _).const_mul τ)
    have hβ_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ τ * stepContractionProd N₁ τ (m - 1))
        atTop (𝓝 c) := by
      have hβ_div : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) ^ τ * stepContractionProd N₁ τ m) /
          (1 - τ / ((m : ℝ) + 1))) atTop (𝓝 c) := by
        have h0 := hc_lim.div hfac_lim one_ne_zero; rwa [div_one] at h0
      refine hβ_div.congr' ((eventually_ge_atTop (N₁ + 1)).mono fun m hm ↦ ?_)
      have hne : 1 - τ / ((m : ℝ) + 1) ≠ 0 := by
        have hmN : (N₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : N₁ ≤ m)
        rw [one_sub_div (by positivity : (m : ℝ) + 1 ≠ 0)]
        exact div_ne_zero (by linarith) (by positivity)
      rw [stepContractionProd_pred_mul (by omega : N₁ ≤ m) hN₁ τ, ← mul_assoc,
        mul_div_cancel_right₀ _ hne]
    have hY_rate : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ τ • (Y m ω - xStar))
        atTop (𝓝 (c • ((Y N₁ ω - xStar) + R_lim + S_lim))) := by
      refine (hβ_lim.smul ((tendsto_const_nhds.add hRω).add hSω')).congr'
        ((eventually_ge_atTop N₁).mono fun m hm ↦ ?_)
      have hrew1 : ∑ i ∈ Finset.Ico N₁ m, coeff i • Z i ω =
          ∑ i ∈ Finset.Ico N₁ m, (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) • Z i ω :=
        Finset.sum_congr rfl fun i hi ↦ by simp [coeff, not_lt.mpr (Finset.mem_Ico.mp hi).1]
      have hrew2 : ∑ i ∈ Finset.Ico N₁ m, rem i =
          ∑ i ∈ Finset.Ico N₁ m, (((i : ℝ) + 1)⁻¹ / stepContractionProd N₁ τ i) •
            (F (Y i ω) + τ • (Y i ω - xStar)) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [rem, coeff, not_lt.mpr (Finset.mem_Ico.mp hi).1]
      dsimp only; rw [hrew1, hrew2]
      have hit := duflo_sa_iterated_eq (F := F) hAB_rec xStar τ hN₁ hN₁τ hm ω
      dsimp only [Y, Z] at hit ⊢
      simp only [hit, smul_add, smul_smul]
    refine ⟨c • ((Y N₁ ω - xStar) + R_lim + S_lim), ?_⟩
    exact (hY_rate.comp (tendsto_sub_atTop_nat 1)).congr'
      ((eventually_ge_atTop 1).mono fun n hn ↦ by
        simp only [Function.comp_def, Y]
        rw [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) from by exact_mod_cast Nat.sub_add_cancel hn,
          Nat.sub_add_cancel hn])
  refine ⟨fun ω ↦ if h : ∃ L : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ • (A n ω - xStar)) atTop (𝓝 L) then h.choose else 0,
    hae_conv.mono fun ω hω ↦ ?_⟩
  simp only [hω, ↓reduceDIte]; exact hω.choose_spec

/-- **Step 3 (Subcritical convergence rate)**: when `0 < τ < 1 / 2`, `(n : ℝ) ^ τ • (A n ω - xStar)`
converges `P`-almost surely to a finite `EuclideanSpace ℝ (Fin d)`-valued random variable `W`. -/
theorem duflo_sa_rate_ae_of_lt_half {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {𝒢 : Filtration ℕ mΩ}
    {A B : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Γ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {K_F K_Γ a τ : ℝ}
    (hA_adapt : StronglyAdapted 𝒢 A) (hB_adapt : StronglyAdapted 𝒢 B)
    (hAB_rec : ∀ n ≥ 1, ∀ ω, A (n + 1) ω = A n ω + (n : ℝ)⁻¹ • B (n + 1) ω)
    (hcond_mean : ∀ n ≥ 1, P[B (n + 1) | 𝒢 n] =ᵐ[P] fun ω ↦ F (A n ω))
    (hcond_cov : ∀ n ≥ 1, ∀ i j : Fin d,
      P[fun ω ↦ (B (n + 1) ω i - F (A n ω) i) * (B (n + 1) ω j - F (A n ω) j) | 𝒢 n] =ᵐ[P]
        fun ω ↦ Γ (A n ω) i j)
    (hF_c2 : ContDiff ℝ 2 F) (hF_zero : F xStar = 0)
    (hF_attr : ∀ x, x ≠ xStar → ⟪F x, x - xStar⟫ < 0)
    (hK_F : 0 < K_F) (hF_bdd : ∀ x, ‖F x‖ ^ 2 ≤ K_F * (1 + ‖x‖ ^ 2))
    (hK_Γ : 0 < K_Γ) (hΓ_bdd : ∀ x, (Γ x).trace ≤ K_Γ * (1 + ‖x‖ ^ 2))
    (ha : 0 < a)
    (hZ_int : ∀ n ≥ 1, Integrable (fun ω ↦ ‖B (n + 1) ω - F (A n ω)‖ ^ (2 + a)) P)
    (hτ : 0 < τ) (hF_fderiv : fderiv ℝ F xStar = (-τ) • ContinuousLinearMap.id ℝ _)
    (hτ_lt : τ < 1 / 2) :
    ∃ W : Ω → EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ τ • (A n ω - xStar)) atTop (𝓝 (W ω)) :=
  duflo_sa_rate_ae_of_lt_half_of_memLp hA_adapt hB_adapt hAB_rec hcond_mean hcond_cov
    hF_c2 hF_zero hF_attr hK_F hF_bdd hK_Γ hΓ_bdd
    (duflo_noise_memLp_two hA_adapt hB_adapt hF_c2.continuous ha hZ_int)
    hτ hF_fderiv hτ_lt

end

end Papers.arxiv_2507_14626
