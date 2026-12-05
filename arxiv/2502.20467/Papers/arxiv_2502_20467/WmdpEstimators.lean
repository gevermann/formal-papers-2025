module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María González-Calderón, María Jaenada,
   Leandro Pardo, "Robust statistical inference for accelerated life-tests with one-shot devices
   under log-logistic distributions", arXiv:2502.20467, https://arxiv.org/abs/2502.20467.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2502_20467.LogLogisticModel

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Block

/-!
# Weighted Minimum Density Power Divergence Estimators and Estimating Equations

This module formalizes Section 3 (first part) and Appendices A.1–A.3 of González-Calderón,
Jaenada, and Pardo (`arXiv:2502.20467`):

1. **Density power divergence (DPD) and weighted objective**: `dpdBernoulli`,
   `dpdBernoulliCore`, `weightedDPD`, `weightedDPDCore`, nonnegativity (`dpdBernoulli_nonneg`),
   the `γ = 1` squared Euclidean specialization, and the `γ → 0⁺` Kullback–Leibler limit
   (`tendsto_dpdBernoulli_nhdsWithin_zero`).
2. **WMDPDE estimating equations (Theorem 1)**: `logLogisticScoreVec`
   matching `\label{eq:ecuacionesloglin}` / `\label{eq:u}`, exact Fréchet derivatives of
   `weightedDPDCore` (`γ > 0`) and `weightedKL` (`γ = 0`), and the critical-point theorem for
   interior minimizers (both `γ > 0` WMDPDE and `γ = 0` MLE).
3. **Sandwich matrices `J_γ`, `K_γ`, and Fisher information**: general parametric definitions
   `dpdJMatrix` and `dpdKMatrix`, Appendix A.2 score-moment identities,
   explicit log-logistic forms `infoBlockMatrix`, `logLogisticJMatrix`, `logLogisticKMatrix`,
   positive semidefiniteness, and the `γ = 0` equality `J_0 = K_0 = I_F` using the per-observation
   normalization `K_i / K`.

## Main declarations

* `Papers.arxiv_2502_20467.dpdBernoulli`, `dpdBernoulliCore`, `weightedDPD`, `weightedDPDCore`.
* `Papers.arxiv_2502_20467.dpdBernoulli_nonneg`, `dpdBernoulli_eq_zero_iff`,
  `dpdBernoulli_one_eq_sq_dist`, `tendsto_dpdBernoulli_nhdsWithin_zero`.
* `Papers.arxiv_2502_20467.logLogisticScoreVec`, `hasFDerivAt_weightedDPDCore`,
  `hasFDerivAt_weightedKL`, `logLogisticScoreVec_eq_zero_of_isLocalMin_weightedDPDCore`,
  `logLogisticScoreVec_eq_zero_of_isLocalMin_weightedKL`.
* `Papers.arxiv_2502_20467.dpdJMatrix`, `dpdKMatrix`, `infoBlockMatrix`,
  `logLogisticJMatrix`, `logLogisticKMatrix`, `logLogisticFisherMatrix`,
  `logLogisticJMatrix_zero_eq_fisher`, `logLogisticKMatrix_zero_eq_fisher`.

## Source correspondence

* Section 3: `\label{eq:dpd_divergence}`,
  Theorem 1, Proposition 2 matrices,
  Theorem 3 matrices, and Corollary 4 Fisher identity.
* Appendix A.1, Appendix A.2, and
  Appendix A.3.

## Formalization Notes

* Corollary 4 omits `1 / K` in the definition of `I_F(θ)` while
  simultaneously asserting `J_0(θ) = K_0(θ) = I_F(θ)`. Here `logLogisticFisherMatrix` uses the
  consistent per-observation weights `K_i / K` (see `ErrataCounterexamples.lean` for the
  unnormalized refutation).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Real Set WithLp
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2502_20467

/-! ### 1. Bernoulli Density Power Divergence and Properties -/

section DPD

/-- Density power divergence `D_γ(p, q)` between `Bernoulli(p)`
and `Bernoulli(q)` for tuning parameter `γ > 0`. -/
def dpdBernoulli (γ p q : ℝ) : ℝ :=
  (q ^ (γ + 1) + (1 - q) ^ (γ + 1)) -
    ((γ + 1) / γ) * (p * q ^ γ + (1 - p) * (1 - q) ^ γ) +
    (1 / γ) * (p ^ (γ + 1) + (1 - p) ^ (γ + 1))

/-- Core divergence objective `D_γ^*(p, q)` omitting the `q`-independent
entropy term `(1 / γ) * (p ^ (γ + 1) + (1 - p) ^ (γ + 1))`. -/
def dpdBernoulliCore (γ p q : ℝ) : ℝ :=
  (q ^ (γ + 1) + (1 - q) ^ (γ + 1)) -
    ((γ + 1) / γ) * (p * q ^ γ + (1 - p) * (1 - q) ^ γ)

/-- Unfolding lemma for `dpdBernoulli`. -/
theorem dpdBernoulli_def (γ p q : ℝ) :
    dpdBernoulli γ p q =
      (q ^ (γ + 1) + (1 - q) ^ (γ + 1)) -
        ((γ + 1) / γ) * (p * q ^ γ + (1 - p) * (1 - q) ^ γ) +
        (1 / γ) * (p ^ (γ + 1) + (1 - p) ^ (γ + 1)) := rfl

/-- Unfolding lemma for `dpdBernoulliCore`. -/
theorem dpdBernoulliCore_def (γ p q : ℝ) :
    dpdBernoulliCore γ p q =
      (q ^ (γ + 1) + (1 - q) ^ (γ + 1)) -
        ((γ + 1) / γ) * (p * q ^ γ + (1 - p) * (1 - q) ^ γ) := rfl

/-- Decomposition of `dpdBernoulli` into `dpdBernoulliCore` plus the `q`-independent term. -/
theorem dpdBernoulli_eq_core_add (γ p q : ℝ) :
    dpdBernoulli γ p q =
      dpdBernoulliCore γ p q + (1 / γ) * (p ^ (γ + 1) + (1 - p) ^ (γ + 1)) := rfl

/-- At `γ = 1`, `dpdBernoulli 1 p q` reduces to the squared Euclidean distance
`(p - q) ^ 2 + ((1 - p) - (1 - q)) ^ 2`. -/
theorem dpdBernoulli_one_eq_sq_dist (p q : ℝ) :
    dpdBernoulli 1 p q = (p - q) ^ 2 + ((1 - p) - (1 - q)) ^ 2 := by
  rw [dpdBernoulli_def]
  norm_num
  ring

private lemma scalar_dpd_gt_zero_of_ne {γ x y : ℝ} (hγ : 0 < γ)
    (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    0 < y ^ (γ + 1) - ((γ + 1) / γ) * (x * y ^ γ) + (1 / γ) * x ^ (γ + 1) := by
  let g : ℝ → ℝ := fun t ↦ y ^ (γ + 1) - ((γ + 1) / γ) * (t * y ^ γ) + (1 / γ) * t ^ (γ + 1)
  have hcont : ContinuousOn g (Set.Ici 0) := by
    refine (continuous_const.sub (continuous_const.mul (continuous_id.mul continuous_const))).add
      (continuous_const.mul (continuous_id.rpow_const fun t ↦ Or.inr (by linarith))) |>.continuousOn
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (((γ + 1) / γ) * (t ^ γ - y ^ γ)) t := by
    intro t (ht : 0 < t)
    have h1 : HasDerivAt (fun s : ℝ ↦ y ^ (γ + 1) - ((γ + 1) / γ) * (s * y ^ γ))
        (-(((γ + 1) / γ) * y ^ γ)) t := by
      have hm : HasDerivAt (fun s : ℝ ↦ s * y ^ γ) (1 * y ^ γ) t :=
        (hasDerivAt_id t).mul_const (y ^ γ)
      simpa using (hm.const_mul ((γ + 1) / γ)).const_sub (y ^ (γ + 1))
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / γ) * s ^ (γ + 1))
        ((1 / γ) * ((γ + 1) * t ^ γ)) t :=
      ((Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl ht.ne')).const_mul (1 / γ)).congr_deriv
        (by simp)
    refine (h1.add h2).congr_deriv ?_
    field_simp [hγ.ne']
    ring
  have hgy : g y = 0 := by
    have hpow : y ^ (γ + 1) = y * y ^ γ := by
      rw [Real.rpow_add hy, Real.rpow_one, mul_comm]
    dsimp [g]; rw [hpow]; field_simp [hγ.ne']; ring
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn g (Set.Icc 0 y) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 y)
        (hcont.mono Set.Icc_subset_Ici_self) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hderiv t ht.1).deriv]
      have hsub : t ^ γ - y ^ γ < 0 := sub_neg.mpr (Real.rpow_lt_rpow ht.1.le ht.2 hγ)
      exact mul_neg_of_pos_of_neg (by positivity) hsub
    have := hanti ⟨hx, hlt.le⟩ ⟨hy.le, le_rfl⟩ hlt
    linarith
  · have hmono : StrictMonoOn g (Set.Ici y) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici y)
        (hcont.mono (Set.Ici_subset_Ici.mpr hy.le)) fun t ht ↦ ?_
      rw [interior_Ici] at ht
      rw [(hderiv t (hy.trans ht)).deriv]
      have hsub : 0 < t ^ γ - y ^ γ := sub_pos.mpr (Real.rpow_lt_rpow hy.le ht hγ)
      exact mul_pos (by positivity) hsub
    have := hmono le_rfl hgt.le hgt
    linarith

private lemma scalar_dpd_nonneg {γ x y : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ y ^ (γ + 1) - ((γ + 1) / γ) * (x * y ^ γ) + (1 / γ) * x ^ (γ + 1) := by
  by_cases hxy : x = y
  · subst hxy
    have hpow : x ^ (γ + 1) = x * x ^ γ := by
      rw [Real.rpow_add hy, Real.rpow_one, mul_comm]
    rw [hpow]; field_simp [hγ.ne']; ring_nf; exact le_rfl
  · exact (scalar_dpd_gt_zero_of_ne hγ hx hy hxy).le

private lemma scalar_dpd_eq_zero_iff {γ x y : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) (hy : 0 < y) :
    y ^ (γ + 1) - ((γ + 1) / γ) * (x * y ^ γ) + (1 / γ) * x ^ (γ + 1) = 0 ↔ x = y := by
  constructor
  · intro heq
    by_contra hne
    linarith [scalar_dpd_gt_zero_of_ne hγ hx hy hne]
  · rintro rfl
    have hpow : x ^ (γ + 1) = x * x ^ γ := by
      rw [Real.rpow_add hy, Real.rpow_one, mul_comm]
    rw [hpow]
    field_simp [hγ.ne']
    ring

/-- Nonnegativity of `dpdBernoulli γ p q` for `γ > 0`, `0 ≤ p ≤ 1`, and `0 < q < 1`. -/
theorem dpdBernoulli_nonneg {γ p q : ℝ} (hγ : 0 < γ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ dpdBernoulli γ p q := by
  have h1 := scalar_dpd_nonneg hγ hp0 hq0
  have h2 := scalar_dpd_nonneg hγ (sub_nonneg.mpr hp1) (sub_pos.mpr hq1)
  rw [dpdBernoulli_def]
  linarith

/-- Characterization of equality `dpdBernoulli γ p q = 0 ↔ p = q` for `γ > 0`. -/
theorem dpdBernoulli_eq_zero_iff {γ p q : ℝ} (hγ : 0 < γ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    dpdBernoulli γ p q = 0 ↔ p = q := by
  have h1 := scalar_dpd_nonneg hγ hp0 hq0
  have h2 := scalar_dpd_nonneg hγ (sub_nonneg.mpr hp1) (sub_pos.mpr hq1)
  have hsum : dpdBernoulli γ p q =
      (q ^ (γ + 1) - ((γ + 1) / γ) * (p * q ^ γ) + (1 / γ) * p ^ (γ + 1)) +
      ((1 - q) ^ (γ + 1) - ((γ + 1) / γ) * ((1 - p) * (1 - q) ^ γ) +
        (1 / γ) * (1 - p) ^ (γ + 1)) := by
    rw [dpdBernoulli_def]; ring
  rw [hsum, add_eq_zero_iff_of_nonneg h1 h2,
    scalar_dpd_eq_zero_iff hγ hp0 hq0,
    scalar_dpd_eq_zero_iff hγ (sub_nonneg.mpr hp1) (sub_pos.mpr hq1)]
  constructor
  · exact fun ⟨h, _⟩ ↦ h
  · intro h; subst h; exact ⟨rfl, rfl⟩

private lemma tendsto_rpow_sub_rpow_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Tendsto (fun γ : ℝ ↦ a * ((a ^ γ - b ^ γ) / γ)) (𝓝[>] 0) (𝓝 (a * Real.log (a / b))) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul]
    exact tendsto_const_nhds
  · have hda : HasDerivAt (fun γ : ℝ ↦ a ^ γ) (Real.log a) 0 := by
      have heq : (fun γ : ℝ ↦ a ^ γ) = fun γ ↦ Real.exp (γ * Real.log a) := by
        ext γ; rw [Real.rpow_def_of_pos ha_pos, mul_comm]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log a)).exp
    have hdb : HasDerivAt (fun γ : ℝ ↦ b ^ γ) (Real.log b) 0 := by
      have heq : (fun γ : ℝ ↦ b ^ γ) = fun γ ↦ Real.exp (γ * Real.log b) := by
        ext γ; rw [Real.rpow_def_of_pos hb, mul_comm]
      rw [heq]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log b)).exp
    have hsub := hda.sub hdb
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hsub).mono_left
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from
        fun _ (h : 0 < _) ↦ h.ne'))
    have hlim : Tendsto (fun γ : ℝ ↦ (a ^ γ - b ^ γ) / γ) (𝓝[>] 0)
        (𝓝 (Real.log a - Real.log b)) := by
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
      simp [div_eq_inv_mul, smul_eq_mul]
    rw [← Real.log_div ha_pos.ne' hb.ne'] at hlim
    exact tendsto_const_nhds.mul hlim

/-- As `γ → 0⁺`, `dpdBernoulli γ p q` converges to the Bernoulli Kullback–Leibler divergence
`bernoulliKL p q`. -/
theorem tendsto_dpdBernoulli_nhdsWithin_zero {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun γ : ℝ ↦ dpdBernoulli γ p q) (𝓝[>] 0) (𝓝 (bernoulliKL p q)) := by
  have heq : ∀ᶠ γ : ℝ in 𝓝[>] 0, dpdBernoulli γ p q =
      ((q ^ (γ + 1) + (1 - q) ^ (γ + 1)) - (p * q ^ γ + (1 - p) * (1 - q) ^ γ)) +
        (p * ((p ^ γ - q ^ γ) / γ) + (1 - p) * (((1 - p) ^ γ - (1 - q) ^ γ) / γ)) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    rw [dpdBernoulli_def]
    have hpg : p ^ (γ + 1) = p * p ^ γ := by
      rcases eq_or_lt_of_le hp0 with rfl | hp_pos
      · rw [Real.zero_rpow (by linarith), zero_mul]
      · rw [Real.rpow_add hp_pos, Real.rpow_one, mul_comm]
    have h1pg : (1 - p) ^ (γ + 1) = (1 - p) * (1 - p) ^ γ := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr hp1) with hp_eq | hp_pos
      · have : 1 - p = 0 := hp_eq.symm
        rw [this, Real.zero_rpow (by linarith), zero_mul]
      · rw [Real.rpow_add hp_pos, Real.rpow_one, mul_comm]
    rw [hpg, h1pg]
    field_simp [hγ.ne']
    ring
  have hcont1 : Tendsto (fun γ : ℝ ↦ (q ^ (γ + 1) + (1 - q) ^ (γ + 1)) -
      (p * q ^ γ + (1 - p) * (1 - q) ^ γ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun γ : ℝ ↦ (q ^ (γ + 1) + (1 - q) ^ (γ + 1)) -
        (p * q ^ γ + (1 - p) * (1 - q) ^ γ)) 0 := by
      refine ContinuousAt.sub (ContinuousAt.add ?_ ?_) (ContinuousAt.add ?_ ?_)
      · exact (continuousAt_const_rpow hq0.ne').comp (continuousAt_id.add continuousAt_const)
      · exact (continuousAt_const_rpow (sub_pos.mpr hq1).ne').comp
          (continuousAt_id.add continuousAt_const)
      · exact continuousAt_const.mul (continuousAt_const_rpow hq0.ne')
      · exact continuousAt_const.mul (continuousAt_const_rpow (sub_pos.mpr hq1).ne')
    have hval : (q ^ ((0 : ℝ) + 1) + (1 - q) ^ ((0 : ℝ) + 1)) -
        (p * q ^ (0 : ℝ) + (1 - p) * (1 - q) ^ (0 : ℝ)) = 0 := by
      simp
    conv_rhs => rw [← hval]
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := (tendsto_rpow_sub_rpow_div hp0 hq0).add
    (tendsto_rpow_sub_rpow_div (sub_nonneg.mpr hp1) (sub_pos.mpr hq1))
  have hsum := hcont1.add h2
  rw [zero_add, ← bernoulliKL_def] at hsum
  exact hsum.congr' (heq.mono fun _ h ↦ h.symm)

/-- Weighted density power divergence objective `WD_γ(θ)`. -/
def weightedDPD {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : ParamSpace J) : ℝ :=
  ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
    dpdBernoulli γ (empFailureProp K n i) (modelFailureProb x τ θ i)

/-- Reduced weighted density power divergence objective `WD_γ^*(θ)`. -/
def weightedDPDCore {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : ParamSpace J) : ℝ :=
  ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
    dpdBernoulliCore γ (empFailureProp K n i) (modelFailureProb x τ θ i)

/-- Unfolding lemma for `weightedDPD`. -/
theorem weightedDPD_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : ParamSpace J) :
    weightedDPD x τ K n γ θ =
      ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
        dpdBernoulli γ (empFailureProp K n i) (modelFailureProb x τ θ i) := rfl

/-- Unfolding lemma for `weightedDPDCore`. -/
theorem weightedDPDCore_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : ParamSpace J) :
    weightedDPDCore x τ K n γ θ =
      ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
        dpdBernoulliCore γ (empFailureProp K n i) (modelFailureProb x τ θ i) := rfl

/-- Minimizing `weightedDPD` over any set `S` is equivalent to minimizing `weightedDPDCore`. -/
theorem isMinOn_weightedDPD_iff_isMinOn_weightedDPDCore {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ) (γ : ℝ)
    (S : Set (ParamSpace J)) (θ₀ : ParamSpace J) :
    IsMinOn (weightedDPD x τ K n γ) S θ₀ ↔ IsMinOn (weightedDPDCore x τ K n γ) S θ₀ := by
  let C : ℝ := ∑ i : Fin I, ((K i : ℝ) / (totalDevices K : ℝ)) *
    ((1 / γ) * ((empFailureProp K n i) ^ (γ + 1) + (1 - empFailureProp K n i) ^ (γ + 1)))
  have heq (θ : ParamSpace J) : weightedDPD x τ K n γ θ = weightedDPDCore x τ K n γ θ + C := by
    rw [weightedDPD_def, weightedDPDCore_def]
    simp only [dpdBernoulli_eq_core_add, mul_add, Finset.sum_add_distrib, C]
  constructor <;> intro h θ hθ
  · have h1 : weightedDPD x τ K n γ θ₀ ≤ weightedDPD x τ K n γ θ := h hθ
    change weightedDPDCore x τ K n γ θ₀ ≤ weightedDPDCore x τ K n γ θ
    rw [heq θ₀, heq θ] at h1
    linarith
  · have h1 : weightedDPDCore x τ K n γ θ₀ ≤ weightedDPDCore x τ K n γ θ := h hθ
    change weightedDPD x τ K n γ θ₀ ≤ weightedDPD x τ K n γ θ
    rw [heq θ₀, heq θ]
    linarith

end DPD

/-! ### 2. Estimating Equations (`Theorem 1`) -/

section EstimatingEquations

/-- Score / estimating function `U_γ(θ)` (`\label{eq:u}` and `\label{eq:ecuacionesloglin}`)
for the log-logistic ALT model with tuning parameter `γ ≥ 0`. -/
def logLogisticScoreVec {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : ParamSpace J) : ParamSpace J :=
  ∑ i : Fin I,
    (((K i : ℝ) * ((τ i) ^ logLinearBeta (x i) θ /
        ((τ i) ^ logLinearBeta (x i) θ + (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ)) -
        (n i : ℝ)) *
      (((τ i) ^ (logLinearBeta (x i) θ * γ) * (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ +
        (logLinearAlpha (x i) θ) ^ (logLinearBeta (x i) θ * γ) * (τ i) ^ logLinearBeta (x i) θ) /
        ((τ i) ^ logLinearBeta (x i) θ + (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ) ^
          (γ + 1))) •
      mkParam (fun j ↦ -(logLinearBeta (x i) θ * x i j))
        (fun j ↦ Real.log (τ i / logLinearAlpha (x i) θ) * logLinearBeta (x i) θ * x i j)

/-- Unfolding lemma for `logLogisticScoreVec`. -/
theorem logLogisticScoreVec_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : ParamSpace J) :
    logLogisticScoreVec x τ K n γ θ =
      ∑ i : Fin I,
        (((K i : ℝ) * ((τ i) ^ logLinearBeta (x i) θ /
            ((τ i) ^ logLinearBeta (x i) θ +
              (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ)) - (n i : ℝ)) *
          (((τ i) ^ (logLinearBeta (x i) θ * γ) *
              (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ +
            (logLinearAlpha (x i) θ) ^ (logLinearBeta (x i) θ * γ) *
              (τ i) ^ logLinearBeta (x i) θ) /
            ((τ i) ^ logLinearBeta (x i) θ +
              (logLinearAlpha (x i) θ) ^ logLinearBeta (x i) θ) ^ (γ + 1))) •
          mkParam (fun j ↦ -(logLinearBeta (x i) θ * x i j))
            (fun j ↦ Real.log (τ i / logLinearAlpha (x i) θ) *
              logLinearBeta (x i) θ * x i j) := rfl

/-- Gradient-based representation of `logLogisticScoreVec`:
`∑ i, (K_i * F_i - n_i) * (F_i ^ (γ - 1) + R_i ^ (γ - 1)) • ∇ F_i`. -/
theorem logLogisticScoreVec_eq_sum_grad {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (γ : ℝ) (θ : ParamSpace J) (hτ : ∀ i, 0 < τ i) :
    logLogisticScoreVec x τ K n γ θ =
      ∑ i : Fin I,
        (((K i : ℝ) * modelFailureProb x τ θ i - (n i : ℝ)) *
          ((modelFailureProb x τ θ i) ^ (γ - 1) + (modelSurvivalProb x τ θ i) ^ (γ - 1))) •
          modelFailureGrad x τ θ i := by
  rw [logLogisticScoreVec_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hτi := hτ i
  set α := logLinearAlpha (x i) θ
  set β := logLinearBeta (x i) θ
  have hα : 0 < α := logLinearAlpha_pos _ _
  have htβ : 0 < (τ i) ^ β := Real.rpow_pos_of_pos hτi β
  have hαβ : 0 < α ^ β := Real.rpow_pos_of_pos hα β
  have hden : 0 < (τ i) ^ β + α ^ β := by positivity
  have hF := modelFailureProb_eq (x := x) (τ := τ) θ hτi
  have hR := modelSurvivalProb_eq (x := x) (τ := τ) θ hτi
  have hgrad : modelFailureGrad x τ θ i =
      (modelFailureProb x τ θ i * modelSurvivalProb x τ θ i) •
        mkParam (fun j ↦ -(β * x i j)) (fun j ↦ Real.log (τ i / α) * β * x i j) := by
    ext s
    rcases s with j | j <;> simp [modelFailureGrad_def, α, β] <;> ring
  rw [hgrad, smul_smul, ← hF]
  congr 1
  have hmul : ((modelFailureProb x τ θ i) ^ (γ - 1) + (modelSurvivalProb x τ θ i) ^ (γ - 1)) *
      (modelFailureProb x τ θ i * modelSurvivalProb x τ θ i) =
      ((τ i) ^ (β * γ) * α ^ β + α ^ (β * γ) * (τ i) ^ β) / ((τ i) ^ β + α ^ β) ^ (γ + 1) := by
    rw [hF, hR]
    rw [Real.div_rpow htβ.le hden.le (γ - 1), Real.div_rpow hαβ.le hden.le (γ - 1)]
    have hpow1 : ((τ i) ^ β) ^ (γ - 1) * (τ i) ^ β = (τ i) ^ (β * γ) := by
      rw [← Real.rpow_mul hτi.le, ← Real.rpow_add hτi]
      congr 1; ring
    have hpow2 : (α ^ β) ^ (γ - 1) * α ^ β = α ^ (β * γ) := by
      rw [← Real.rpow_mul hα.le, ← Real.rpow_add hα]
      congr 1; ring
    have hpowd : ((τ i) ^ β + α ^ β) ^ (γ - 1) * ((τ i) ^ β + α ^ β) ^ (2 : ℕ) =
        ((τ i) ^ β + α ^ β) ^ (γ + 1) := by
      rw [← Real.rpow_natCast ((τ i) ^ β + α ^ β) 2, ← Real.rpow_add hden]
      congr 1; ring
    have hden_g : 0 < ((τ i) ^ β + α ^ β) ^ (γ - 1) := Real.rpow_pos_of_pos hden _
    calc
      (((τ i) ^ β) ^ (γ - 1) / ((τ i) ^ β + α ^ β) ^ (γ - 1) +
          (α ^ β) ^ (γ - 1) / ((τ i) ^ β + α ^ β) ^ (γ - 1)) *
          ((τ i) ^ β / ((τ i) ^ β + α ^ β) * (α ^ β / ((τ i) ^ β + α ^ β)))
        = ((((τ i) ^ β) ^ (γ - 1) * (τ i) ^ β) * α ^ β +
            ((α ^ β) ^ (γ - 1) * α ^ β) * (τ i) ^ β) /
            (((τ i) ^ β + α ^ β) ^ (γ - 1) * ((τ i) ^ β + α ^ β) ^ 2) := by
          field_simp [hden.ne', hden_g.ne']
      _ = ((τ i) ^ (β * γ) * α ^ β + α ^ (β * γ) * (τ i) ^ β) /
            ((τ i) ^ β + α ^ β) ^ (γ + 1) := by
          rw [hpow1, hpow2, hpowd]
  rw [mul_assoc, hmul]

/-- Fréchet derivative of `weightedDPDCore x τ K n γ` at `θ` for `γ > 0`. -/
theorem hasFDerivAt_weightedDPDCore {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) {γ : ℝ} (hγ : 0 < γ) (hτ : ∀ i, 0 < τ i) (hK : ∀ i, 0 < K i)
    (hKtot : 0 < totalDevices K) (θ : ParamSpace J) :
    HasFDerivAt (weightedDPDCore x τ K n γ)
      (innerSL ℝ (((γ + 1) / (totalDevices K : ℝ)) • logLogisticScoreVec x τ K n γ θ)) θ := by
  have hKtot_pos : (0 : ℝ) < (totalDevices K : ℝ) := Nat.cast_pos.mpr hKtot
  have hterm (i : Fin I) :
      HasFDerivAt (fun θ' ↦ ((K i : ℝ) / (totalDevices K : ℝ)) *
          dpdBernoulliCore γ (empFailureProp K n i) (modelFailureProb x τ θ' i))
        (innerSL ℝ ((((γ + 1) / (totalDevices K : ℝ)) *
          (((K i : ℝ) * modelFailureProb x τ θ i - (n i : ℝ)) *
            ((modelFailureProb x τ θ i) ^ (γ - 1) +
              (modelSurvivalProb x τ θ i) ^ (γ - 1)))) • modelFailureGrad x τ θ i)) θ := by
    have hF := modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)
    have hR := modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)
    have hgrad := hasFDerivAt_modelFailureProb x τ (hτ i) θ
    have hq1 : HasDerivAt (fun q : ℝ ↦ q ^ (γ + 1)) ((γ + 1) * (modelFailureProb x τ θ i) ^ γ)
        (modelFailureProb x τ θ i) :=
      (Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl hF.ne')).congr_deriv (by simp)
    have hq2 : HasDerivAt (fun q : ℝ ↦ (1 - q) ^ (γ + 1))
        ((γ + 1) * (modelSurvivalProb x τ θ i) ^ γ * (-1)) (modelFailureProb x τ θ i) := by
      have hsub : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) (modelFailureProb x τ θ i) := by
        simpa using (hasDerivAt_id (modelFailureProb x τ θ i)).const_sub 1
      have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (γ + 1))
          ((γ + 1) * (1 - modelFailureProb x τ θ i) ^ γ) (1 - modelFailureProb x τ θ i) :=
        (Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl hR.ne')).congr_deriv
          (by rw [modelSurvivalProb_def]; simp)
      refine (hpow.comp (modelFailureProb x τ θ i) hsub).congr_deriv ?_
      rw [modelSurvivalProb_def]
    have hq3 : HasDerivAt (fun q : ℝ ↦ q ^ γ) (γ * (modelFailureProb x τ θ i) ^ (γ - 1))
        (modelFailureProb x τ θ i) :=
      Real.hasDerivAt_rpow_const (p := γ) (Or.inl hF.ne')
    have hq4 : HasDerivAt (fun q : ℝ ↦ (1 - q) ^ γ)
        (γ * (modelSurvivalProb x τ θ i) ^ (γ - 1) * (-1)) (modelFailureProb x τ θ i) := by
      have hsub : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) (modelFailureProb x τ θ i) := by
        simpa using (hasDerivAt_id (modelFailureProb x τ θ i)).const_sub 1
      have hpow : HasDerivAt (fun u : ℝ ↦ u ^ γ)
          (γ * (1 - modelFailureProb x τ θ i) ^ (γ - 1)) (1 - modelFailureProb x τ θ i) :=
        Real.hasDerivAt_rpow_const (p := γ) (Or.inl hR.ne')
      refine (hpow.comp (modelFailureProb x τ θ i) hsub).congr_deriv ?_
      rw [modelSurvivalProb_def]
    have hcore : HasDerivAt (dpdBernoulliCore γ (empFailureProp K n i))
        (((γ + 1) * (modelFailureProb x τ θ i) ^ γ +
            (γ + 1) * (modelSurvivalProb x τ θ i) ^ γ * (-1)) -
          ((γ + 1) / γ) * (empFailureProp K n i * (γ * (modelFailureProb x τ θ i) ^ (γ - 1)) +
            (1 - empFailureProp K n i) * (γ * (modelSurvivalProb x τ θ i) ^ (γ - 1) * (-1))))
        (modelFailureProb x τ θ i) := by
      unfold dpdBernoulliCore
      exact (hq1.add hq2).sub (((hq3.const_mul _).add (hq4.const_mul _)).const_mul ((γ + 1) / γ))
    have hcomp := (hcore.comp_hasFDerivAt θ hgrad).const_mul ((K i : ℝ) / (totalDevices K : ℝ))
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
      conj_trivial]
    have hFpow : (modelFailureProb x τ θ i) ^ γ =
        (modelFailureProb x τ θ i) ^ (γ - 1) * modelFailureProb x τ θ i := by
      conv_lhs => rw [← sub_add_cancel γ 1]
      rw [Real.rpow_add hF, Real.rpow_one]
    have hRpow : (modelSurvivalProb x τ θ i) ^ γ =
        (modelSurvivalProb x τ θ i) ^ (γ - 1) * modelSurvivalProb x τ θ i := by
      conv_lhs => rw [← sub_add_cancel γ 1]
      rw [Real.rpow_add hR, Real.rpow_one]
    have hKi_ne : (K i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hK i)).ne'
    rw [empFailureProp_def, hFpow, hRpow, show modelSurvivalProb x τ θ i =
      1 - modelFailureProb x τ θ i by rfl]
    field_simp [hγ.ne', hKi_ne, hKtot_pos.ne']
    ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  have heq_fun : weightedDPDCore x τ K n γ = ∑ i : Fin I, fun θ' ↦
      ((K i : ℝ) / (totalDevices K : ℝ)) *
        dpdBernoulliCore γ (empFailureProp K n i) (modelFailureProb x τ θ' i) := by
    ext θ'; simp [weightedDPDCore_def, Finset.sum_apply]
  rw [heq_fun]
  refine hsum.congr_fderiv ?_
  ext v
  rw [logLogisticScoreVec_eq_sum_grad x τ K n γ θ hτ, Finset.smul_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, sum_inner, smul_smul,
    inner_smul_left, conj_trivial]

/-- **Theorem 1 (`\label{th:ecuaciones}`, `γ > 0`)**: every local minimizer (in particular any
global minimizer / WMDPDE) of `weightedDPDCore x τ K n γ` satisfies the estimating equation
`logLogisticScoreVec x τ K n γ θ_hat = 0`. -/
theorem logLogisticScoreVec_eq_zero_of_isLocalMin_weightedDPDCore {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ)
    {γ : ℝ} (hγ : 0 < γ) (hτ : ∀ i, 0 < τ i) (hK : ∀ i, 0 < K i)
    (hKtot : 0 < totalDevices K) {θ_hat : ParamSpace J}
    (hmin : IsLocalMin (weightedDPDCore x τ K n γ) θ_hat) :
    logLogisticScoreVec x τ K n γ θ_hat = 0 := by
  have hf := hasFDerivAt_weightedDPDCore x τ K n hγ hτ hK hKtot θ_hat
  have h0 := hmin.hasFDerivAt_eq_zero hf
  let s := ((γ + 1) / (totalDevices K : ℝ)) • logLogisticScoreVec x τ K n γ θ_hat
  have hself : ⟪s, s⟫ = 0 := by
    change (innerSL ℝ s) s = 0
    rw [h0]
    rfl
  have hvec : s = 0 := inner_self_eq_zero.mp hself
  have hcoeff : (γ + 1) / (totalDevices K : ℝ) ≠ 0 := by
    have hKpos : (0 : ℝ) < (totalDevices K : ℝ) := Nat.cast_pos.mpr hKtot
    positivity
  exact (smul_eq_zero_iff_right hcoeff).mp hvec

/-- Fréchet derivative of `weightedKL x τ K n` at `θ` (`γ = 0`). -/
theorem hasFDerivAt_weightedKL {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (K n : Fin I → ℕ) (hτ : ∀ i, 0 < τ i) (hK : ∀ i, 0 < K i) (hKtot : 0 < totalDevices K)
    (θ : ParamSpace J) :
    HasFDerivAt (weightedKL x τ K n)
      (innerSL ℝ ((1 / (totalDevices K : ℝ)) • logLogisticScoreVec x τ K n 0 θ)) θ := by
  have hKtot_pos : (0 : ℝ) < (totalDevices K : ℝ) := Nat.cast_pos.mpr hKtot
  have hterm (i : Fin I) :
      HasFDerivAt (fun θ' ↦ ((K i : ℝ) / (totalDevices K : ℝ)) *
          bernoulliKL (empFailureProp K n i) (modelFailureProb x τ θ' i))
        (innerSL ℝ (((1 / (totalDevices K : ℝ)) *
          (((K i : ℝ) * modelFailureProb x τ θ i - (n i : ℝ)) *
            ((modelFailureProb x τ θ i) ^ ((0 : ℝ) - 1) +
              (modelSurvivalProb x τ θ i) ^ ((0 : ℝ) - 1)))) • modelFailureGrad x τ θ i)) θ := by
    have hF := modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)
    have hR := modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)
    have hgrad := hasFDerivAt_modelFailureProb x τ (hτ i) θ
    let p := empFailureProp K n i
    have hkl : HasDerivAt (bernoulliKL p) (-p / modelFailureProb x τ θ i +
        (1 - p) / modelSurvivalProb x τ θ i) (modelFailureProb x τ θ i) := by
      have h1 : HasDerivAt (fun q : ℝ ↦ p * Real.log (p / q)) (-p / modelFailureProb x τ θ i)
          (modelFailureProb x τ θ i) := by
        rcases eq_or_lt_of_le (by dsimp [p]; rw [empFailureProp_def]; positivity : 0 ≤ p) with
          hp0 | hp_pos
        · simp only [← hp0, zero_mul, neg_zero, zero_div]
          exact hasDerivAt_const _ _
        · have hlog : HasDerivAt (fun q : ℝ ↦ Real.log (p / q))
              (-(modelFailureProb x τ θ i)⁻¹) (modelFailureProb x τ θ i) := by
            have hdiv := (hasDerivAt_const (modelFailureProb x τ θ i) p).div
              (hasDerivAt_id _) hF.ne'
            have hd := (Real.hasDerivAt_log (div_pos hp_pos hF).ne').comp
              (modelFailureProb x τ θ i) hdiv
            refine hd.congr_deriv ?_
            simp only [id_eq, zero_mul, mul_one, zero_sub]
            field_simp [hp_pos.ne', hF.ne']
          simpa [div_eq_mul_inv, neg_mul] using hlog.const_mul p
      have h2 : HasDerivAt (fun q : ℝ ↦ (1 - p) * Real.log ((1 - p) / (1 - q)))
          ((1 - p) / modelSurvivalProb x τ θ i) (modelFailureProb x τ θ i) := by
        by_cases hp1 : 1 - p = 0
        · simp only [hp1, zero_mul, zero_div]
          exact hasDerivAt_const _ _
        · have hdiv : HasDerivAt (fun q : ℝ ↦ (1 - p) / (1 - q))
              ((1 - p) / (modelSurvivalProb x τ θ i) ^ 2) (modelFailureProb x τ θ i) := by
            have h := (hasDerivAt_const (modelFailureProb x τ θ i) (1 - p)).div
              ((hasDerivAt_id _).const_sub 1) hR.ne'
            refine h.congr_deriv ?_
            rw [modelSurvivalProb_def]
            simp
          have hne_val : (1 - p) / (1 - modelFailureProb x τ θ i) ≠ 0 :=
            div_ne_zero hp1 hR.ne'
          have hd := (Real.hasDerivAt_log hne_val).comp (modelFailureProb x τ θ i) hdiv
          have hmul := hd.const_mul (1 - p)
          refine hmul.congr_deriv ?_
          rw [modelSurvivalProb_def]
          field_simp [hp1, hR.ne']
      exact h1.add h2
    have hcomp := (hkl.comp_hasFDerivAt θ hgrad).const_mul ((K i : ℝ) / (totalDevices K : ℝ))
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
      conj_trivial]
    have hm1 : (modelFailureProb x τ θ i) ^ ((0 : ℝ) - 1) = (modelFailureProb x τ θ i)⁻¹ := by
      rw [zero_sub, Real.rpow_neg_one]
    have hm2 : (modelSurvivalProb x τ θ i) ^ ((0 : ℝ) - 1) = (modelSurvivalProb x τ θ i)⁻¹ := by
      rw [zero_sub, Real.rpow_neg_one]
    have hKi_ne : (K i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hK i)).ne'
    have hR_ne : 1 - modelFailureProb x τ θ i ≠ 0 := hR.ne'
    rw [hm1, hm2]
    dsimp [p]
    rw [empFailureProp_def, modelSurvivalProb_def]
    field_simp [hKi_ne, hKtot_pos.ne', hF.ne', hR_ne]
    ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  have heq_fun : weightedKL x τ K n = ∑ i : Fin I, fun θ' ↦
      ((K i : ℝ) / (totalDevices K : ℝ)) *
        bernoulliKL (empFailureProp K n i) (modelFailureProb x τ θ' i) := by
    ext θ'; simp [weightedKL_def, Finset.sum_apply]
  rw [heq_fun]
  refine hsum.congr_fderiv ?_
  ext v
  rw [logLogisticScoreVec_eq_sum_grad x τ K n 0 θ hτ, Finset.smul_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply, sum_inner, smul_smul,
    inner_smul_left, conj_trivial]

/-- **Theorem 1 (`\label{th:ecuaciones}`, `γ = 0` MLE)**: every local minimizer of `weightedKL`
(equivalently any local maximizer of `log L(θ)`) satisfies
`logLogisticScoreVec x τ K n 0 θ_hat = 0`. -/
theorem logLogisticScoreVec_eq_zero_of_isLocalMin_weightedKL {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (K n : Fin I → ℕ)
    (hτ : ∀ i, 0 < τ i) (hK : ∀ i, 0 < K i) (hKtot : 0 < totalDevices K)
    {θ_hat : ParamSpace J} (hmin : IsLocalMin (weightedKL x τ K n) θ_hat) :
    logLogisticScoreVec x τ K n 0 θ_hat = 0 := by
  have hf := hasFDerivAt_weightedKL x τ K n hτ hK hKtot θ_hat
  have h0 := hmin.hasFDerivAt_eq_zero hf
  let s := (1 / (totalDevices K : ℝ)) • logLogisticScoreVec x τ K n 0 θ_hat
  have hself : ⟪s, s⟫ = 0 := by
    change (innerSL ℝ s) s = 0
    rw [h0]
    rfl
  have hvec : s = 0 := inner_self_eq_zero.mp hself
  have hcoeff : (1 / (totalDevices K : ℝ)) ≠ 0 := by
    have hKpos : (0 : ℝ) < (totalDevices K : ℝ) := Nat.cast_pos.mpr hKtot
    positivity
  exact (smul_eq_zero_iff_right hcoeff).mp hvec

end EstimatingEquations

/-! ### 3. Sandwich Matrices `J_γ`, `K_γ`, Appendix A.2 Identities, and Fisher Information -/

section SandwichMatrices

/-- General parametric matrix `J_γ(θ)` from Proposition 2 for
stratum success probabilities `p_i(θ)` with gradients `∇ p_i(θ)` and stratum weights `w_i`:
`∑ i, w_i * (p_i^(γ - 1) + (1 - p_i)^(γ - 1)) • (∇ p_i ⊗ ∇ p_i)`. -/
def dpdJMatrix {I : ℕ} {κ : Type*} (w : Fin I → ℝ)
    (p : Fin I → ℝ) (grad : Fin I → EuclideanSpace ℝ κ) (γ : ℝ) : Matrix κ κ ℝ :=
  ∑ i : Fin I, (w i * ((p i) ^ (γ - 1) + (1 - p i) ^ (γ - 1))) •
    Matrix.vecMulVec (grad i).ofLp (grad i).ofLp

/-- General parametric matrix `K_γ(θ)` from Proposition 2:
`∑ i, w_i * p_i * (1 - p_i) * (p_i^(γ - 1) + (1 - p_i)^(γ - 1)) ^ 2 • (∇ p_i ⊗ ∇ p_i)`. -/
def dpdKMatrix {I : ℕ} {κ : Type*} (w : Fin I → ℝ)
    (p : Fin I → ℝ) (grad : Fin I → EuclideanSpace ℝ κ) (γ : ℝ) : Matrix κ κ ℝ :=
  ∑ i : Fin I, (w i * p i * (1 - p i) * ((p i) ^ (γ - 1) + (1 - p i) ^ (γ - 1)) ^ 2) •
    Matrix.vecMulVec (grad i).ofLp (grad i).ofLp

/-- Unfolding lemma for `dpdJMatrix`. -/
theorem dpdJMatrix_def {I : ℕ} {κ : Type*} (w : Fin I → ℝ)
    (p : Fin I → ℝ) (grad : Fin I → EuclideanSpace ℝ κ) (γ : ℝ) :
    dpdJMatrix w p grad γ =
      ∑ i : Fin I, (w i * ((p i) ^ (γ - 1) + (1 - p i) ^ (γ - 1))) •
        Matrix.vecMulVec (grad i).ofLp (grad i).ofLp := rfl

/-- Unfolding lemma for `dpdKMatrix`. -/
theorem dpdKMatrix_def {I : ℕ} {κ : Type*} (w : Fin I → ℝ)
    (p : Fin I → ℝ) (grad : Fin I → EuclideanSpace ℝ κ) (γ : ℝ) :
    dpdKMatrix w p grad γ =
      ∑ i : Fin I, (w i * p i * (1 - p i) * ((p i) ^ (γ - 1) + (1 - p i) ^ (γ - 1)) ^ 2) •
        Matrix.vecMulVec (grad i).ofLp (grad i).ofLp := rfl

/-- **Appendix A.2 algebraic identity for `J_γ`**: rewriting
`∑_{j=1}^2 u_{ij} u_{ij}^T π_{ij}^{γ+1}` with `u_{i1} = ∇p_i / p_i` and
`u_{i2} = -∇p_i / (1 - p_i)`. -/
theorem dpdJMatrix_eq_score_sum {I : ℕ} {κ : Type*} (w : Fin I → ℝ)
    {p : Fin I → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (grad : Fin I → EuclideanSpace ℝ κ) (γ : ℝ) :
    dpdJMatrix w p grad γ =
      ∑ i : Fin I, w i •
        ((p i) ^ (γ + 1) • Matrix.vecMulVec (((p i)⁻¹ • grad i).ofLp) (((p i)⁻¹ • grad i).ofLp) +
         (1 - p i) ^ (γ + 1) •
           Matrix.vecMulVec ((-(1 - p i)⁻¹ • grad i).ofLp) ((-(1 - p i)⁻¹ • grad i).ofLp)) := by
  rw [dpdJMatrix_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi := hp0 i
  have hqi : 0 < 1 - p i := sub_pos.mpr (hp1 i)
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    PiLp.smul_apply, neg_mul, mul_neg, neg_neg]
  have hp_pow : (p i) ^ (γ + 1) * ((p i)⁻¹ * (p i)⁻¹) = (p i) ^ (γ - 1) := by
    rw [show γ + 1 = (γ - 1) + 2 by ring, Real.rpow_add hpi, Real.rpow_two]
    field_simp [hpi.ne']
  have hq_pow : (1 - p i) ^ (γ + 1) * ((1 - p i)⁻¹ * (1 - p i)⁻¹) = (1 - p i) ^ (γ - 1) := by
    rw [show γ + 1 = (γ - 1) + 2 by ring, Real.rpow_add hqi, Real.rpow_two]
    field_simp [hqi.ne']
  linear_combination
    (w i * grad i a * grad i b) * (hp_pow.symm + hq_pow.symm)

/-- **Appendix A.2 algebraic identity for `K_γ`**: rewriting
`∑_i w_i * (∑_{j=1}^2 u_{ij} u_{ij}^T π_{ij}^{2γ+1} - ξ_{i,γ} ξ_{i,γ}^T)` with
`ξ_{i,γ} = (p_i^γ - (1 - p_i)^γ) • ∇p_i`. -/
theorem dpdKMatrix_eq_score_cov_sum {I : ℕ} {κ : Type*} (w : Fin I → ℝ)
    {p : Fin I → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (grad : Fin I → EuclideanSpace ℝ κ) (γ : ℝ) :
    dpdKMatrix w p grad γ =
      ∑ i : Fin I, w i •
        ((p i) ^ (2 * γ + 1) •
            Matrix.vecMulVec (((p i)⁻¹ • grad i).ofLp) (((p i)⁻¹ • grad i).ofLp) +
         (1 - p i) ^ (2 * γ + 1) •
            Matrix.vecMulVec ((-(1 - p i)⁻¹ • grad i).ofLp) ((-(1 - p i)⁻¹ • grad i).ofLp) -
         Matrix.vecMulVec ((((p i) ^ γ - (1 - p i) ^ γ) • grad i).ofLp)
            ((((p i) ^ γ - (1 - p i) ^ γ) • grad i).ofLp)) := by
  rw [dpdKMatrix_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi := hp0 i
  have hqi : 0 < 1 - p i := sub_pos.mpr (hp1 i)
  ext a b
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, PiLp.smul_apply, neg_mul, mul_neg, neg_neg]
  have hp_pow : (p i) ^ (2 * γ + 1) * ((p i)⁻¹ * (p i)⁻¹) = (p i) ^ (2 * γ - 1) := by
    rw [show 2 * γ + 1 = (2 * γ - 1) + 2 by ring, Real.rpow_add hpi, Real.rpow_two]
    field_simp [hpi.ne']
  have hq_pow : (1 - p i) ^ (2 * γ + 1) * ((1 - p i)⁻¹ * (1 - p i)⁻¹) =
      (1 - p i) ^ (2 * γ - 1) := by
    rw [show 2 * γ + 1 = (2 * γ - 1) + 2 by ring, Real.rpow_add hqi, Real.rpow_two]
    field_simp [hqi.ne']
  have hscalar : p i * (1 - p i) * ((p i) ^ (γ - 1) + (1 - p i) ^ (γ - 1)) ^ 2 =
      (p i) ^ (2 * γ - 1) + (1 - p i) ^ (2 * γ - 1) - ((p i) ^ γ - (1 - p i) ^ γ) ^ 2 := by
    have hp1' : (p i) ^ γ = (p i) ^ (γ - 1) * p i := by
      conv_lhs => rw [← sub_add_cancel γ 1]
      rw [Real.rpow_add hpi, Real.rpow_one]
    have hq1' : (1 - p i) ^ γ = (1 - p i) ^ (γ - 1) * (1 - p i) := by
      conv_lhs => rw [← sub_add_cancel γ 1]
      rw [Real.rpow_add hqi, Real.rpow_one]
    have hp2 : (p i) ^ (2 * γ - 1) = ((p i) ^ (γ - 1)) ^ 2 * p i := by
      rw [show 2 * γ - 1 = (γ - 1) * 2 + 1 by ring, Real.rpow_add hpi, Real.rpow_one,
        Real.rpow_mul hpi.le, Real.rpow_two]
    have hq2 : (1 - p i) ^ (2 * γ - 1) = ((1 - p i) ^ (γ - 1)) ^ 2 * (1 - p i) := by
      rw [show 2 * γ - 1 = (γ - 1) * 2 + 1 by ring, Real.rpow_add hqi, Real.rpow_one,
        Real.rpow_mul hqi.le, Real.rpow_two]
    rw [hp1', hq1', hp2, hq2]
    ring
  have hleft : p i * (1 - p i) * ((p i) ^ (γ - 1) + (1 - p i) ^ (γ - 1)) ^ 2 =
      (p i) ^ (2 * γ + 1) * ((p i)⁻¹ * (p i)⁻¹) +
        (1 - p i) ^ (2 * γ + 1) * ((1 - p i)⁻¹ * (1 - p i)⁻¹) -
        ((p i) ^ γ - (1 - p i) ^ γ) ^ 2 := by
    rw [hp_pow, hq_pow]; exact hscalar
  calc
    w i * p i * (1 - p i) * ((p i) ^ (γ - 1) + (1 - p i) ^ (γ - 1)) ^ 2 *
        (grad i a * grad i b)
      = w i * (p i * (1 - p i) * ((p i) ^ (γ - 1) + (1 - p i) ^ (γ - 1)) ^ 2) *
          (grad i a * grad i b) := by ring
    _ = w i * ((p i) ^ (2 * γ + 1) * ((p i)⁻¹ * (p i)⁻¹) +
          (1 - p i) ^ (2 * γ + 1) * ((1 - p i)⁻¹ * (1 - p i)⁻¹) -
          ((p i) ^ γ - (1 - p i) ^ γ) ^ 2) * (grad i a * grad i b) := by rw [hleft]
    _ = w i * ((p i) ^ (2 * γ + 1) * ((p i)⁻¹ * grad i a * ((p i)⁻¹ * grad i b)) +
          (1 - p i) ^ (2 * γ + 1) * ((1 - p i)⁻¹ * grad i a * ((1 - p i)⁻¹ * grad i b)) -
          ((p i) ^ γ - (1 - p i) ^ γ) * grad i a * (((p i) ^ γ - (1 - p i) ^ γ) * grad i b)) := by
        ring

/-- Unscaled log-logistic score direction vector
`(-β_i x_i, log(τ_i / α_i) β_i x_i)` for stratum `i`. -/
def logLogisticScoreUnit {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) : ParamSpace J :=
  mkParam
    (fun j ↦ -(logLinearBeta (x i) θ * x i j))
    (fun j ↦ Real.log (τ i / logLinearAlpha (x i) θ) * logLinearBeta (x i) θ * x i j)

/-- Unfolding lemma for `logLogisticScoreUnit`. -/
theorem logLogisticScoreUnit_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) :
    logLogisticScoreUnit x τ θ i =
      mkParam
        (fun j ↦ -(logLinearBeta (x i) θ * x i j))
        (fun j ↦ Real.log (τ i / logLinearAlpha (x i) θ) *
          logLinearBeta (x i) θ * x i j) := rfl

/-- Explicit log-logistic block matrix `M_i` from Theorem 3. -/
def infoBlockMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) :
    Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ :=
  Matrix.vecMulVec (logLogisticScoreUnit x τ θ i).ofLp (logLogisticScoreUnit x τ θ i).ofLp

/-- Unfolding lemma for `infoBlockMatrix`. -/
theorem infoBlockMatrix_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) :
    infoBlockMatrix x τ θ i =
      Matrix.vecMulVec (logLogisticScoreUnit x τ θ i).ofLp
        (logLogisticScoreUnit x τ θ i).ofLp := rfl

/-- Block-matrix formula matching the `2(J+1) × 2(J+1)` block matrix `M_i` of Theorem 3. -/
theorem infoBlockMatrix_eq_fromBlocks {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) :
    infoBlockMatrix x τ θ i =
      let β := logLinearBeta (x i) θ
      let L := Real.log (τ i / logLinearAlpha (x i) θ)
      let X := Matrix.vecMulVec (x i) (x i)
      Matrix.fromBlocks
        ((β ^ 2) • X)
        ((-L * β ^ 2) • X)
        ((-L * β ^ 2) • X)
        (((L * β) ^ 2) • X) := by
  ext s t
  rcases s with j | j <;> rcases t with k | k <;>
    simp [infoBlockMatrix, logLogisticScoreUnit, Matrix.vecMulVec_apply] <;> ring

/-- Rank-one factorization `∇ F_i ∇ F_i^T = (F_i * R_i)^2 • M_i` (Appendix A.3). -/
theorem vecMulVec_modelFailureGrad_eq_smul_infoBlockMatrix {I J : ℕ}
    (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ) (θ : ParamSpace J) (i : Fin I) :
    Matrix.vecMulVec (modelFailureGrad x τ θ i).ofLp (modelFailureGrad x τ θ i).ofLp =
      (modelFailureProb x τ θ i * modelSurvivalProb x τ θ i) ^ 2 • infoBlockMatrix x τ θ i := by
  have hgrad : modelFailureGrad x τ θ i =
      (modelFailureProb x τ θ i * modelSurvivalProb x τ θ i) • logLogisticScoreUnit x τ θ i := by
    ext s
    rcases s with j | j <;> simp [modelFailureGrad_def, logLogisticScoreUnit] <;> ring
  rw [hgrad]
  ext s t
  simp only [Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply,
    infoBlockMatrix]
  ring

/-- `infoBlockMatrix x τ θ i` is positive semidefinite. -/
theorem posSemidef_infoBlockMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (θ : ParamSpace J) (i : Fin I) :
    (infoBlockMatrix x τ θ i).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext s t
    simp [infoBlockMatrix, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have heq : star v ⬝ᵥ (infoBlockMatrix x τ θ i).mulVec v =
        (∑ s, (logLogisticScoreUnit x τ θ i).ofLp s * v s) ^ 2 := by
      simp only [infoBlockMatrix, star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply,
        Finset.mul_sum, Finset.sum_mul, sq]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    rw [heq]
    exact sq_nonneg _

/-- Explicit log-logistic matrix `J_γ(θ)` from Theorem 3. -/
def logLogisticJMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (w : Fin I → ℝ) (γ : ℝ) (θ : ParamSpace J) :
    Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ :=
  ∑ i : Fin I,
    (w i * (modelSurvivalProb x τ θ i * modelFailureProb x τ θ i) ^ 2 *
      ((modelFailureProb x τ θ i) ^ (γ - 1) + (modelSurvivalProb x τ θ i) ^ (γ - 1))) •
      infoBlockMatrix x τ θ i

/-- Unfolding lemma for `logLogisticJMatrix`. -/
theorem logLogisticJMatrix_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (w : Fin I → ℝ) (γ : ℝ) (θ : ParamSpace J) :
    logLogisticJMatrix x τ w γ θ =
      ∑ i : Fin I,
        (w i * (modelSurvivalProb x τ θ i * modelFailureProb x τ θ i) ^ 2 *
          ((modelFailureProb x τ θ i) ^ (γ - 1) + (modelSurvivalProb x τ θ i) ^ (γ - 1))) •
          infoBlockMatrix x τ θ i := rfl

/-- Explicit log-logistic matrix `K_γ(θ)` from Theorem 3. -/
def logLogisticKMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (w : Fin I → ℝ) (γ : ℝ) (θ : ParamSpace J) :
    Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ :=
  ∑ i : Fin I,
    (w i * ((modelFailureProb x τ θ i) ^ (γ - 1) + (modelSurvivalProb x τ θ i) ^ (γ - 1)) ^ 2 *
      (modelFailureProb x τ θ i) ^ 3 * (modelSurvivalProb x τ θ i) ^ 3) •
      infoBlockMatrix x τ θ i

/-- Unfolding lemma for `logLogisticKMatrix`. -/
theorem logLogisticKMatrix_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (w : Fin I → ℝ) (γ : ℝ) (θ : ParamSpace J) :
    logLogisticKMatrix x τ w γ θ =
      ∑ i : Fin I,
        (w i *
          ((modelFailureProb x τ θ i) ^ (γ - 1) + (modelSurvivalProb x τ θ i) ^ (γ - 1)) ^ 2 *
          (modelFailureProb x τ θ i) ^ 3 * (modelSurvivalProb x τ θ i) ^ 3) •
          infoBlockMatrix x τ θ i := rfl

/-- Repaired per-observation Fisher information matrix `I_F(θ)` from Corollary 4, using weights
`w_i = K_i / K`. -/
def logLogisticFisherMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (w : Fin I → ℝ) (θ : ParamSpace J) :
    Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ :=
  ∑ i : Fin I,
    (w i * (modelSurvivalProb x τ θ i * modelFailureProb x τ θ i) ^ 2 *
      ((modelFailureProb x τ θ i)⁻¹ + (modelSurvivalProb x τ θ i)⁻¹)) •
      infoBlockMatrix x τ θ i

/-- Unfolding lemma for `logLogisticFisherMatrix`. -/
theorem logLogisticFisherMatrix_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (w : Fin I → ℝ) (θ : ParamSpace J) :
    logLogisticFisherMatrix x τ w θ =
      ∑ i : Fin I,
        (w i * (modelSurvivalProb x τ θ i * modelFailureProb x τ θ i) ^ 2 *
          ((modelFailureProb x τ θ i)⁻¹ + (modelSurvivalProb x τ θ i)⁻¹)) •
          infoBlockMatrix x τ θ i := rfl

/-- Exact identification of `logLogisticJMatrix` with `dpdJMatrix` applied to the log-logistic
failure probabilities and gradients. -/
theorem logLogisticJMatrix_eq_dpdJMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (w : Fin I → ℝ) (γ : ℝ) (θ : ParamSpace J) :
    logLogisticJMatrix x τ w γ θ =
      dpdJMatrix w (modelFailureProb x τ θ) (modelFailureGrad x τ θ) γ := by
  rw [logLogisticJMatrix, dpdJMatrix_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_modelFailureGrad_eq_smul_infoBlockMatrix, smul_smul, ← modelSurvivalProb_def]
  congr 1; ring

/-- Exact identification of `logLogisticKMatrix` with `dpdKMatrix` applied to the log-logistic
failure probabilities and gradients. -/
theorem logLogisticKMatrix_eq_dpdKMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (w : Fin I → ℝ) (γ : ℝ) (θ : ParamSpace J) :
    logLogisticKMatrix x τ w γ θ =
      dpdKMatrix w (modelFailureProb x τ θ) (modelFailureGrad x τ θ) γ := by
  rw [logLogisticKMatrix, dpdKMatrix_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecMulVec_modelFailureGrad_eq_smul_infoBlockMatrix, smul_smul, ← modelSurvivalProb_def]
  congr 1; ring

private lemma posSemidef_sum_nonneg_smul_infoBlockMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (θ : ParamSpace J) {c : Fin I → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (∑ i : Fin I, c i • infoBlockMatrix x τ θ i).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · change (∑ i : Fin I, c i • infoBlockMatrix x τ θ i)ᴴ =
      ∑ i : Fin I, c i • infoBlockMatrix x τ θ i
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_smul, star_trivial,
      (posSemidef_infoBlockMatrix x τ θ i).isHermitian.eq]
  · simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (hc i) ((posSemidef_infoBlockMatrix x τ θ i).dotProduct_mulVec_nonneg v)

/-- `logLogisticJMatrix` is positive semidefinite for nonnegative weights `w_i ≥ 0` and `τ_i > 0`.
-/
theorem posSemidef_logLogisticJMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i) (hτ : ∀ i, 0 < τ i)
    (γ : ℝ) (θ : ParamSpace J) :
    (logLogisticJMatrix x τ w γ θ).PosSemidef := by
  refine posSemidef_sum_nonneg_smul_infoBlockMatrix x τ θ fun i ↦ ?_
  have hF := modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)
  have hR := modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)
  have h1 := Real.rpow_pos_of_pos hF (γ - 1)
  have h2 := Real.rpow_pos_of_pos hR (γ - 1)
  have hwi := hw i
  positivity

/-- `logLogisticKMatrix` is positive semidefinite for nonnegative weights `w_i ≥ 0` and `τ_i > 0`.
-/
theorem posSemidef_logLogisticKMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i) (hτ : ∀ i, 0 < τ i)
    (γ : ℝ) (θ : ParamSpace J) :
    (logLogisticKMatrix x τ w γ θ).PosSemidef := by
  refine posSemidef_sum_nonneg_smul_infoBlockMatrix x τ θ fun i ↦ ?_
  have hF := modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)
  have hR := modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)
  have h1 := Real.rpow_pos_of_pos hF (γ - 1)
  have h2 := Real.rpow_pos_of_pos hR (γ - 1)
  have hwi := hw i
  positivity

/-- **Corollary 4 identity**: at `γ = 0`, `J_0(θ) = I_F(θ)`. -/
theorem logLogisticJMatrix_zero_eq_fisher {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (w : Fin I → ℝ) (θ : ParamSpace J) :
    logLogisticJMatrix x τ w 0 θ = logLogisticFisherMatrix x τ w θ := by
  rw [logLogisticJMatrix, logLogisticFisherMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [zero_sub, Real.rpow_neg_one]

/-- **Corollary 4 identity**: at `γ = 0`, `K_0(θ) = I_F(θ)`. -/
theorem logLogisticKMatrix_zero_eq_fisher {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (w : Fin I → ℝ) (θ : ParamSpace J) (hτ : ∀ i, 0 < τ i) :
    logLogisticKMatrix x τ w 0 θ = logLogisticFisherMatrix x τ w θ := by
  rw [logLogisticKMatrix, logLogisticFisherMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hF := modelFailureProb_pos (x := x) (τ := τ) θ (hτ i)
  have hR := modelSurvivalProb_pos (x := x) (τ := τ) θ (hτ i)
  have hsum : modelFailureProb x τ θ i + modelSurvivalProb x τ θ i = 1 :=
    modelFailureProb_add_modelSurvivalProb x τ θ i
  simp only [zero_sub, Real.rpow_neg_one]
  have hadd : (modelFailureProb x τ θ i)⁻¹ + (modelSurvivalProb x τ θ i)⁻¹ =
      (modelFailureProb x τ θ i * modelSurvivalProb x τ θ i)⁻¹ := by
    field_simp [hF.ne', hR.ne']
    linarith
  rw [hadd]
  field_simp [hF.ne', hR.ne']

/-- Sandwich asymptotic covariance matrix `Σ_γ(θ) = J_γ(θ)⁻¹ * K_γ(θ) * J_γ(θ)⁻¹`. -/
def sandwichCovMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (w : Fin I → ℝ) (γ : ℝ) (θ : ParamSpace J) :
    Matrix (Fin (J + 1) ⊕ Fin (J + 1)) (Fin (J + 1) ⊕ Fin (J + 1)) ℝ :=
  (logLogisticJMatrix x τ w γ θ)⁻¹ * logLogisticKMatrix x τ w γ θ *
    (logLogisticJMatrix x τ w γ θ)⁻¹

/-- Unfolding lemma for `sandwichCovMatrix`. -/
theorem sandwichCovMatrix_def {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ) (τ : Fin I → ℝ)
    (w : Fin I → ℝ) (γ : ℝ) (θ : ParamSpace J) :
    sandwichCovMatrix x τ w γ θ =
      (logLogisticJMatrix x τ w γ θ)⁻¹ * logLogisticKMatrix x τ w γ θ *
        (logLogisticJMatrix x τ w γ θ)⁻¹ := rfl

/-- At `γ = 0`, when `I_F(θ)` is nonsingular (`IsUnit I_F.det`), the sandwich covariance reduces
to the inverse Fisher information `I_F(θ)⁻¹`. -/
theorem sandwichCovMatrix_zero_eq_inv_fisher {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) (w : Fin I → ℝ) (θ : ParamSpace J) (hτ : ∀ i, 0 < τ i)
    (hdet : IsUnit (logLogisticFisherMatrix x τ w θ).det) :
    sandwichCovMatrix x τ w 0 θ = (logLogisticFisherMatrix x τ w θ)⁻¹ := by
  rw [sandwichCovMatrix_def, logLogisticJMatrix_zero_eq_fisher,
    logLogisticKMatrix_zero_eq_fisher x τ w θ hτ]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Positive semidefiniteness of `sandwichCovMatrix` when `w_i ≥ 0` and `τ_i > 0`. -/
theorem posSemidef_sandwichCovMatrix {I J : ℕ} (x : Fin I → Fin (J + 1) → ℝ)
    (τ : Fin I → ℝ) {w : Fin I → ℝ} (hw : ∀ i, 0 ≤ w i) (hτ : ∀ i, 0 < τ i)
    (γ : ℝ) (θ : ParamSpace J) :
    (sandwichCovMatrix x τ w γ θ).PosSemidef := by
  have hJ := posSemidef_logLogisticJMatrix x τ hw hτ γ θ
  have hK := posSemidef_logLogisticKMatrix x τ hw hτ γ θ
  have hJinv_symm : (logLogisticJMatrix x τ w γ θ)⁻¹ᴴ = (logLogisticJMatrix x τ w γ θ)⁻¹ :=
    hJ.inv.isHermitian.eq
  have h := hK.mul_mul_conjTranspose_same (logLogisticJMatrix x τ w γ θ)⁻¹
  simpa only [sandwichCovMatrix_def, hJinv_symm] using h

end SandwichMatrices

end Papers.arxiv_2502_20467

end
