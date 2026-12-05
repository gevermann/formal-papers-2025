/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sarit Khirirat, Peter
   Richtárik, "Smoothed Normalization for Efficient Distributed Private Optimization",
   arXiv:2502.13482 (v1), https://arxiv.org/abs/2502.13482. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussian
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2502_13482.AlgorithmAndNonPrivate

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Private Convergence of `DP-α-NormEC` (Lemma 3 and Theorem 2)

Formalizes the canonical i.i.d. Gaussian noise probability space, the server-client estimator drift
bound (Lemma 3), and the expected gradient-norm
convergence rate of `DP-α-NormEC` (Theorem 2, Appendix G) from
`arXiv:2502.13482v1`, Section 5.

## Main declarations

* `Papers.arxiv_2502_13482.IsIidGaussianClientNoise`,
  `Papers.arxiv_2502_13482.canonicalDpNoiseMeasure`,
  `Papers.arxiv_2502_13482.canonicalDpNoise`,
  `Papers.arxiv_2502_13482.isIidGaussianClientNoise_canonical`: probability-space specification
  and canonical `Measure.infinitePi` realization for i.i.d. isotropic Gaussian client noise
  $z_i^k \sim \mathcal{N}(0, \sigma_{\mathrm{coord}}^2 I_d)$ (`main.tex:374`).
* `Papers.arxiv_2502_13482.dpNormEc_server_client_diff_eq`,
  `Papers.arxiv_2502_13482.integral_dpNormEc_server_client_diff_sq`,
  `Papers.arxiv_2502_13482.lemma_dpNormEc_server_client_diff`,
  `Papers.arxiv_2502_13482.not_lemma_dpNormEc_without_dim_factor`: Lemma 3
  (`\label{lemma:dp_norm21_weight_tricks}`, `main.tex:800-847`), proving both the exact second
  moment $\mathbb{E}[\|\hat{g}^{k+1} - g^{k+1}\|^2] =
  \frac{\beta^2 (k + 1) d\,\sigma_{\mathrm{coord}}^2}{n}$, the Jensen upper bound
  $\mathbb{E}[\|\hat{g}^{k+1} - g^{k+1}\|] \le
  \sqrt{\frac{\beta^2 (K + 1) d\,\sigma_{\mathrm{coord}}^2}{n}}$, and a $4$-dimensional
  counterexample showing the dimension factor $d$ cannot be omitted under per-coordinate variance
  $\sigma_{\mathrm{coord}}^2$.
* `Papers.arxiv_2502_13482.dpNormEc_pathwise_descent`,
  `Papers.arxiv_2502_13482.theorem_dpNormEc_sharp`,
  `Papers.arxiv_2502_13482.theorem_dpNormEc`: Theorem 2 (`\label{thm:dp_n_norm21}`,
  `main.tex:464-476`, Appendix G `main.tex:910`), establishing both the sharp $1/\sqrt{n}$-scaled
  rate from `main.tex:910` and the stated rate `main.tex:474`.

## Source correspondence

* Lemma 3 (`\label{lemma:dp_norm21_weight_tricks}`, `main.tex:800-847`):
  `dpNormEc_server_client_diff_eq`, `integral_dpNormEc_server_client_diff_sq`,
  `lemma_dpNormEc_server_client_diff`, `not_lemma_dpNormEc_without_dim_factor`.
* Theorem 2 (`\label{thm:dp_n_norm21}`, `main.tex:464-476`, Appendix G `main.tex:849-913`):
  `dpNormEc_pathwise_descent`, `theorem_dpNormEc_sharp` (retaining $1/\sqrt{n}$ from
  `main.tex:910`), `theorem_dpNormEc` (deducing `main.tex:474` via $n \ge 1$).

## Formalization Notes

* Lemma 3 (`main.tex:804`, `840`) and Theorem 2 (`main.tex:474`, `910`) write
  $\sigma_{\mathrm{DP}}^2$ without the dimension factor $d$, whereas Corollary 2
  (`main.tex:486`, `491`, `493`, `925`, `927`) calibrates $\sigma_{\mathrm{DP}}$ as per-coordinate
  Gaussian standard deviation and includes $d$; under per-coordinate variance
  $\sigma_{\mathrm{coord}}^2$, $\mathbb{E}[\|z_i^k\|^2] = d\,\sigma_{\mathrm{coord}}^2$
  (`not_lemma_dpNormEc_without_dim_factor` refutes the $d$-free bound for $d = 4$).
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2502_13482

/-! ### Probabilistic noise model and measurability of `DP-α-NormEC` -/

section NoiseModel

/-- **Independent isotropic Gaussian client noise** (`main.tex:374`, Line 8 of Algorithm 1):
the family $(z_i^k)_{k \in \mathbb{N}, i \in \mathrm{Fin}\,n}$ on a probability space $(\Omega, P)$
is mutually independent (`ProbabilityTheory.iIndepFun`) and each $z_i^k$ has law
$\mathcal{N}(0, \sigma_{\mathrm{coord}}^2 I_d)$. -/
def IsIidGaussianClientNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n d : ℕ} (σ_coord : ℝ) (z : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ (k : ℕ) (i : Fin n), Measurable (z k i)) ∧
    iIndepFun (Function.uncurry z) P ∧
    ∀ (k : ℕ) (i : Fin n),
      P.map (z k i) =
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

lemma isIidGaussianClientNoise_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n d : ℕ} (σ_coord : ℝ) (z : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)) :
    IsIidGaussianClientNoise P σ_coord z =
      ((∀ (k : ℕ) (i : Fin n), Measurable (z k i)) ∧
        iIndepFun (Function.uncurry z) P ∧
        ∀ (k : ℕ) (i : Fin n),
          P.map (z k i) =
            multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
              ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := rfl

@[simp, grind =]
lemma isIidGaussianClientNoise_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {σ_coord : ℝ} {z : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)} :
    IsIidGaussianClientNoise P σ_coord z ↔
      (∀ (k : ℕ) (i : Fin n), Measurable (z k i)) ∧
        iIndepFun (Function.uncurry z) P ∧
        ∀ (k : ℕ) (i : Fin n),
          P.map (z k i) =
            multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
              ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := Iff.rfl

/-- **Canonical countable-product Gaussian noise measure for `DP-α-NormEC`**:
endows $\Omega_{\mathrm{canon}} = (\mathbb{N} \times \mathrm{Fin}\,n) \to \mathbb{R}^d$ with the
infinite product measure (`Measure.infinitePi`) of isotropic Gaussians
$\mathcal{N}(0, \sigma_{\mathrm{coord}}^2 I_d)$. -/
noncomputable def canonicalDpNoiseMeasure (n d : ℕ) (σ_coord : ℝ) :
    Measure ((ℕ × Fin n) → EuclideanSpace ℝ (Fin d)) :=
  Measure.infinitePi fun _ : ℕ × Fin n ↦
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Unfolding formula for `canonicalDpNoiseMeasure`. -/
lemma canonicalDpNoiseMeasure_def (n d : ℕ) (σ_coord : ℝ) :
    canonicalDpNoiseMeasure n d σ_coord =
      Measure.infinitePi fun _ : ℕ × Fin n ↦
        multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- The canonical infinite-product Gaussian noise measure is a probability measure. -/
instance canonicalDpNoiseMeasure_isProbabilityMeasure (n d : ℕ) (σ_coord : ℝ) :
    IsProbabilityMeasure (canonicalDpNoiseMeasure n d σ_coord) := by
  dsimp [canonicalDpNoiseMeasure]
  infer_instance

/-- Coordinate noise process $z_i^k(\omega) = \omega(k, i)$ on the canonical infinite-product
Gaussian space. -/
def canonicalDpNoise (n d : ℕ) (k : ℕ) (i : Fin n)
    (ω : (ℕ × Fin n) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ω (k, i)

@[simp]
lemma canonicalDpNoise_apply (n d k : ℕ) (i : Fin n)
    (ω : (ℕ × Fin n) → EuclideanSpace ℝ (Fin d)) :
    canonicalDpNoise n d k i ω = ω (k, i) := rfl

/-- **Canonical inhabitation of `IsIidGaussianClientNoise`**: coordinate projections on
`canonicalDpNoiseMeasure n d σ_coord` form a mutually independent i.i.d. isotropic Gaussian
family for all $n, d \in \mathbb{N}$ and $\sigma_{\mathrm{coord}} \in \mathbb{R}$. -/
theorem isIidGaussianClientNoise_canonical (n d : ℕ) (σ_coord : ℝ) :
    IsIidGaussianClientNoise (canonicalDpNoiseMeasure n d σ_coord) σ_coord
      (canonicalDpNoise n d) := by
  refine ⟨fun k i ↦ measurable_pi_apply (k, i), ?_, fun k i ↦ ?_⟩
  · dsimp [canonicalDpNoiseMeasure]
    have hfun : Function.uncurry (canonicalDpNoise n d) =
        fun (p : ℕ × Fin n) (ω : (ℕ × Fin n) → EuclideanSpace ℝ (Fin d)) ↦ id (ω p) := by
      ext ⟨k, i⟩ ω
      rfl
    rw [hfun]
    exact iIndepFun_infinitePi fun _ ↦ measurable_id
  · dsimp [canonicalDpNoiseMeasure, canonicalDpNoise]
    exact Measure.infinitePi_map_eval _ (k, i)

private lemma measurable_smoothedNorm_euclid {d : ℕ} (α : ℝ) :
    Measurable (smoothedNorm α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  have hscalar : Measurable fun g : EuclideanSpace ℝ (Fin d) ↦ (α + ‖g‖)⁻¹ :=
    (measurable_const.add measurable_norm).inv
  exact hscalar.smul measurable_id

private lemma measurable_serverNormalize_euclid {d : ℕ} :
    Measurable (serverNormalize : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
  measurable_norm.inv.smul measurable_id

private lemma measurable_normEcIter {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {f_inf L : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (α β γ : ℝ) {z : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hz : ∀ (k : ℕ) (i : Fin n), Measurable (z k i))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Measurable (fun ω ↦ (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x) ∧
      (∀ i : Fin n,
        Measurable (fun ω ↦ (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).g_i i)) ∧
      Measurable (fun ω ↦ (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).gHat) := by
  have hgrad_cont : ∀ i : Fin n, Continuous (gradient (f_i i)) := fun i ↦
    (LipschitzWith.of_dist_le' fun x y ↦ by
      simpa [dist_eq_norm] using (hf.2.2.2 i).lipschitz x y).continuous
  induction k with
  | zero =>
    exact ⟨measurable_const, fun _ ↦ measurable_const, measurable_const⟩
  | succ k ih =>
    rcases ih with ⟨hx, hg_i, hgHat⟩
    have hΔ : ∀ i : Fin n,
        Measurable fun ω ↦
          smoothedNorm α
            (gradient (f_i i) (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ k).x -
              (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ k).g_i i) := fun i ↦
      (measurable_smoothedNorm_euclid α).comp
        (((hgrad_cont i).measurable.comp hx).sub (hg_i i))
    have hg_i' : ∀ i : Fin n,
        Measurable fun ω ↦ (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ (k + 1)).g_i i :=
      fun i ↦ (hg_i i).add ((hΔ i).const_smul β)
    have hsum : Measurable fun ω ↦
        ∑ i : Fin n,
          (smoothedNorm α
              (gradient (f_i i) (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ k).x -
                (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ k).g_i i) +
            z k i ω) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (hΔ i).add (hz k i)
    have hgHat' : Measurable fun ω ↦
        (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ (k + 1)).gHat :=
      hgHat.add (hsum.const_smul (β * (n : ℝ)⁻¹))
    have hx' : Measurable fun ω ↦
        (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ (k + 1)).x :=
      hx.sub ((measurable_serverNormalize_euclid.comp hgHat').const_smul γ)
    exact ⟨hx', hg_i', hgHat'⟩

private lemma integrable_of_measurable_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → ℝ}
    (hmeas : Measurable φ) (C : ℝ) (hbound : ∀ ω : Ω, |φ ω| ≤ C) :
    Integrable φ P :=
  Integrable.of_bound hmeas.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbound ω)

end NoiseModel

/-! ### Lemma 3: server-client drift bound -/

section Lemma3

/-- **Deterministic server-client drift recursion** (`main.tex:810-815`):
with $\hat{g}^0 = \frac{1}{n}\sum_{i=1}^n g_i^0$, the discrepancy
$e^k = \hat{g}^k - \frac{1}{n}\sum_{i=1}^n g_i^k$ satisfies
$e^k = (\beta / n) \sum_{p \in [0, k) \times [1, n]} z_{p.2}^{p.1}$ for every $k \in \mathbb{N}$. -/
theorem dpNormEc_server_client_diff_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ} (α β γ : ℝ)
    (f_i : Fin n → E → ℝ) (z : ℕ → Fin n → E) (x₀ : E) (g₀ : Fin n → E) (k : ℕ) :
    let st := normEcIter α β γ f_i z x₀ g₀ k
    st.gHat - (n : ℝ)⁻¹ • ∑ i : Fin n, st.g_i i =
      (β * (n : ℝ)⁻¹) • ∑ p ∈ Finset.range k ×ˢ (Finset.univ : Finset (Fin n)), z p.1 p.2 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    dsimp only at ih ⊢
    let stk := normEcIter α β γ f_i z x₀ g₀ k
    have hstep : (normEcIter α β γ f_i z x₀ g₀ (k + 1)).gHat -
        (n : ℝ)⁻¹ • ∑ i : Fin n, (normEcIter α β γ f_i z x₀ g₀ (k + 1)).g_i i =
        (stk.gHat - (n : ℝ)⁻¹ • ∑ i : Fin n, stk.g_i i) +
          (β * (n : ℝ)⁻¹) • ∑ i : Fin n, z k i := by
      simp only [normEcIter_succ, normEcStep_gHat, normEcStep_g_i, stk,
        Finset.sum_add_distrib, smul_add, mul_comm β, mul_smul, Finset.smul_sum]
      abel
    have hprod : Finset.range (k + 1) ×ˢ (Finset.univ : Finset (Fin n)) =
        Finset.range k ×ˢ Finset.univ ∪ (Finset.univ.image fun i : Fin n ↦ (k, i)) := by
      ext ⟨l, i⟩
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true,
        Finset.mem_union, Finset.mem_image, true_and, Prod.mk.injEq, exists_eq_right]
      omega
    rw [hstep, ih, hprod,
      Finset.sum_union (Finset.disjoint_left.2 fun p hp1 hp2 ↦ by
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hp1
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp2
        rcases hp2 with ⟨i, rfl⟩
        exact lt_irrefl k hp1),
      Finset.sum_image (fun i _ j _ h ↦ (Prod.mk.inj h).2), ← smul_add]

private lemma memLp_two_id_multivariateGaussian_zero {d : ℕ} (σ_coord : ℝ) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  let S : Matrix (Fin d) (Fin d) ℝ := (σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ_coord)
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  have hnorm : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖(id x)‖ ^ 2) =
      fun x ↦ ∑ j : Fin d, (x j) ^ 2 := funext fun x ↦ by
    rw [id_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin d))) hS (i := j)
  have hmem1 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (S j j).toNNReal) :=
    memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hint1 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 (S j j).toNNReal) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmem1.aestronglyMeasurable).1 hmem1
  exact hmp.integrable_comp_of_integrable hint1

private lemma integrable_coord_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {σ_coord : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_law : P.map X =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) (j : Fin d) :
    Integrable (fun ω : Ω ↦ X ω j) P := by
  have hcomp : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j := by fun_prop
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) (P.map X) := by
    rw [hX_law]
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp
      ((memLp_two_id_multivariateGaussian_zero σ_coord).integrable one_le_two)
  exact (integrable_map_measure hint.aestronglyMeasurable hX_meas.aemeasurable).1 hint

private lemma integral_coord_gaussian_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {σ_coord : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_law : P.map X =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) (j : Fin d) :
    ∫ ω : Ω, X ω j ∂P = 0 := by
  have hcomp : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j := by fun_prop
  rw [← integral_map hX_meas.aemeasurable hcomp.aestronglyMeasurable, hX_law,
    integral_eval_multivariateGaussian]
  simp

private lemma integrable_norm_sq_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {σ_coord : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_law : P.map X =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) :
    Integrable (fun ω : Ω ↦ ‖X ω‖ ^ 2) P := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (P.map X) := by
    rw [hX_law]
    exact (memLp_two_iff_integrable_sq_norm
      (memLp_two_id_multivariateGaussian_zero σ_coord).aestronglyMeasurable).1
      (memLp_two_id_multivariateGaussian_zero σ_coord)
  exact (integrable_map_measure hint.aestronglyMeasurable hX_meas.aemeasurable).1 hint

private lemma integral_norm_sq_gaussian_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {σ_coord : ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : Measurable X)
    (hX_law : P.map X =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) :
    ∫ ω : Ω, ‖X ω‖ ^ 2 ∂P = (d : ℝ) * σ_coord ^ 2 := by
  have hcomp : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 :=
    measurable_norm.pow_const 2
  rw [← integral_map hX_meas.aemeasurable hcomp.aestronglyMeasurable, hX_law,
    integral_norm_sq_multivariateGaussian_zero_smul_one']
  simp

private lemma integrable_inner_indep_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {σ_coord : ℝ}
    {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_law : P.map X =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (hY_law : P.map Y =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((σ_coord ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (hindep : IndepFun X Y P) :
    Integrable (fun ω : Ω ↦ ⟪X ω, Y ω⟫) P ∧ ∫ ω : Ω, ⟪X ω, Y ω⟫ ∂P = 0 := by
  have hinner_eq : ∀ ω : Ω, ⟪X ω, Y ω⟫ = ∑ j : Fin d, X ω j * Y ω j := fun ω ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have hcoord_indep : ∀ j : Fin d, IndepFun (fun ω ↦ X ω j) (fun ω ↦ Y ω j) P := fun j ↦
    hindep.comp (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j)
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x j)
  have hcoord_int : ∀ j : Fin d, Integrable (fun ω ↦ X ω j * Y ω j) P := fun j ↦
    (hcoord_indep j).integrable_mul
      (integrable_coord_gaussian hX_meas hX_law j)
      (integrable_coord_gaussian hY_meas hY_law j)
  have hcoord_zero : ∀ j : Fin d, ∫ ω, X ω j * Y ω j ∂P = 0 := fun j ↦ by
    rw [(hcoord_indep j).integral_fun_mul_eq_mul_integral
      (integrable_coord_gaussian hX_meas hX_law j).aestronglyMeasurable
      (integrable_coord_gaussian hY_meas hY_law j).aestronglyMeasurable,
      integral_coord_gaussian_eq_zero hX_meas hX_law j, zero_mul]
  refine ⟨?_, ?_⟩
  · simp_rw [hinner_eq]
    exact integrable_finsetSum Finset.univ fun j _ ↦ hcoord_int j
  · simp_rw [hinner_eq]
    rw [integral_finsetSum Finset.univ fun j _ ↦ hcoord_int j]
    exact Finset.sum_eq_zero fun j _ ↦ hcoord_zero j

private lemma norm_sq_finset_sum_eq {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (v : ι → E) :
    ‖∑ p ∈ s, v p‖ ^ 2 =
      ∑ p ∈ s, ‖v p‖ ^ 2 +
        ∑ p ∈ s, ∑ q ∈ s.erase p, ⟪v p, v q⟫ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, norm_add_sq_real, ih, Finset.sum_insert ha,
      Finset.sum_insert ha, Finset.erase_insert ha]
    have hinner1 : ⟪v a, ∑ p ∈ s, v p⟫ = ∑ p ∈ s, ⟪v a, v p⟫ := inner_sum _ _ _
    have hinner2 : ∑ p ∈ s, ∑ q ∈ (insert a s).erase p, ⟪v p, v q⟫ =
        ∑ p ∈ s, ⟪v p, v a⟫ + ∑ p ∈ s, ∑ q ∈ s.erase p, ⟪v p, v q⟫ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpa : a ≠ p := fun h ↦ ha (h ▸ hp)
      rw [Finset.erase_insert_of_ne hpa,
        Finset.sum_insert (fun hmem ↦ ha (Finset.mem_of_mem_erase hmem))]
    have hsym : ∑ p ∈ s, ⟪v p, v a⟫ = ∑ p ∈ s, ⟪v a, v p⟫ :=
      Finset.sum_congr rfl fun p _ ↦ real_inner_comm _ _
    rw [hinner1, hinner2, hsym]
    ring

/-- **Exact second moment of server-client estimator drift (`main.tex:838-844`)**:
for $n \ge 1$ and i.i.d. isotropic Gaussian noise
$z_i^k \sim \mathcal{N}(0, \sigma_{\mathrm{coord}}^2 I_d)$,
$\mathbb{E}\bigl[\|\hat{g}^{k+1} - \frac{1}{n}\sum_{i=1}^n g_i^{k+1}\|^2\bigr] =
\frac{\beta^2 (k + 1) d\,\sigma_{\mathrm{coord}}^2}{n}$. -/
theorem integral_dpNormEc_server_client_diff_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} (hn : 0 < n)
    {σ_coord : ℝ} {z : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsIidGaussianClientNoise P σ_coord z)
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (α β γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    ∫ ω : Ω,
        ‖(normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ (k + 1)).gHat -
          (n : ℝ)⁻¹ • ∑ i : Fin n,
            (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ (k + 1)).g_i i‖ ^ 2 ∂P =
      β ^ 2 * ((k : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 / (n : ℝ) := by
  let S : Finset (ℕ × Fin n) := Finset.range (k + 1) ×ˢ Finset.univ
  have hdiff : ∀ ω : Ω,
      ‖(normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ (k + 1)).gHat -
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ (k + 1)).g_i i‖ ^ 2 =
        (β * (n : ℝ)⁻¹) ^ 2 * ‖∑ p ∈ S, Function.uncurry z p ω‖ ^ 2 := fun ω ↦ by
    rw [dpNormEc_server_client_diff_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rfl
  simp_rw [hdiff, integral_const_mul, norm_sq_finset_sum_eq S]
  have hdiag_int : ∀ p ∈ S, Integrable (fun ω : Ω ↦ ‖Function.uncurry z p ω‖ ^ 2) P := fun p _ ↦
    integrable_norm_sq_gaussian (hz.1 p.1 p.2) (hz.2.2 p.1 p.2)
  have hoff_int : ∀ p ∈ S, ∀ q ∈ S.erase p,
      Integrable (fun ω : Ω ↦ ⟪Function.uncurry z p ω, Function.uncurry z q ω⟫) P :=
    fun p _ q hq ↦
      (integrable_inner_indep_gaussian (hz.1 p.1 p.2) (hz.1 q.1 q.2)
        (hz.2.2 p.1 p.2) (hz.2.2 q.1 q.2)
        (hz.2.1.indepFun (Finset.ne_of_mem_erase hq).symm)).1
  rw [integral_add
      (f := fun ω ↦ ∑ p ∈ S, ‖Function.uncurry z p ω‖ ^ 2)
      (g := fun ω ↦ ∑ p ∈ S, ∑ q ∈ S.erase p, ⟪Function.uncurry z p ω, Function.uncurry z q ω⟫)
      (integrable_finsetSum S hdiag_int)
      (integrable_finsetSum S fun p hp ↦ integrable_finsetSum (S.erase p) (hoff_int p hp)),
    integral_finsetSum S hdiag_int,
    integral_finsetSum S fun p hp ↦ integrable_finsetSum (S.erase p) (hoff_int p hp)]
  have hdiag_val : ∑ p ∈ S, ∫ ω : Ω, ‖Function.uncurry z p ω‖ ^ 2 ∂P =
      ((k : ℝ) + 1) * (n : ℝ) * ((d : ℝ) * σ_coord ^ 2) := by
    have hconst : ∀ p ∈ S, ∫ ω : Ω, ‖Function.uncurry z p ω‖ ^ 2 ∂P = (d : ℝ) * σ_coord ^ 2 :=
      fun p _ ↦ integral_norm_sq_gaussian_eq (hz.1 p.1 p.2) (hz.2.2 p.1 p.2)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_product,
      Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hoff_val :
      ∑ p ∈ S, ∫ ω : Ω, ∑ q ∈ S.erase p, ⟪Function.uncurry z p ω, Function.uncurry z q ω⟫ ∂P =
        0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [integral_finsetSum (S.erase p) (hoff_int p hp)]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    exact (integrable_inner_indep_gaussian (hz.1 p.1 p.2) (hz.1 q.1 q.2)
      (hz.2.2 p.1 p.2) (hz.2.2 q.1 q.2)
      (hz.2.1.indepFun (Finset.ne_of_mem_erase hq).symm)).2
  rw [hdiag_val, hoff_val, add_zero]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  field_simp [hn_pos.ne']

/-- **Lemma 3 (`\label{lemma:dp_norm21_weight_tricks}`, `main.tex:800-847`)**:
under Assumption 1, if $\hat{g}^0 = \frac{1}{n}\sum_{i=1}^n g_i^0$ and $k \le K$, then
$\mathbb{E}\bigl[\|\hat{g}^{k+1} - \frac{1}{n}\sum_{i=1}^n g_i^{k+1}\|\bigr] \le
\sqrt{\frac{\beta^2 (K + 1) d\,\sigma_{\mathrm{coord}}^2}{n}}$. -/
theorem lemma_dpNormEc_server_client_diff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ}
    {σ_coord : ℝ} {z : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsIidGaussianClientNoise P σ_coord z)
    {f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {f_inf L : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (α β γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    {k K : ℕ} (hkK : k ≤ K) :
    ∫ ω : Ω,
        ‖(normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ (k + 1)).gHat -
          (n : ℝ)⁻¹ • ∑ i : Fin n,
            (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ (k + 1)).g_i i‖ ∂P ≤
      Real.sqrt (β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 / (n : ℝ)) := by
  let Y : Ω → ℝ := fun ω ↦
    ‖(normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ (k + 1)).gHat -
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ (k + 1)).g_i i‖
  let S : Finset (ℕ × Fin n) := Finset.range (k + 1) ×ˢ Finset.univ
  have hY_eq : ∀ ω : Ω, Y ω = |β * (n : ℝ)⁻¹| * ‖∑ p ∈ S, Function.uncurry z p ω‖ := fun ω ↦ by
    dsimp only [Y]
    rw [dpNormEc_server_client_diff_eq, norm_smul, Real.norm_eq_abs]
    rfl
  have hsum_memLp : MemLp (fun ω : Ω ↦ ∑ p ∈ S, Function.uncurry z p ω) 2 P := by
    refine memLp_finsetSum S fun p _ ↦ ?_
    have hmem_id := memLp_two_id_multivariateGaussian_zero (d := d) σ_coord
    have hmem_map : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
        (P.map (Function.uncurry z p)) := by
      dsimp only [Function.uncurry]
      rw [hz.2.2 p.1 p.2]
      exact hmem_id
    exact (memLp_map_measure_iff hmem_map.aestronglyMeasurable
      (hz.1 p.1 p.2).aemeasurable).1 hmem_map
  have hY_memLp : MemLp Y 2 P := by
    have h1 : MemLp (fun ω : Ω ↦ |β * (n : ℝ)⁻¹| * ‖∑ p ∈ S, Function.uncurry z p ω‖) 2 P :=
      hsum_memLp.norm.const_mul _
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun ω ↦ (hY_eq ω).symm) h1
  have hY_int : Integrable Y P := hY_memLp.integrable one_le_two
  have hY2_int : Integrable (fun ω : Ω ↦ Y ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hY_memLp.aestronglyMeasurable).1 hY_memLp
  let m : ℝ := ∫ ω : Ω, Y ω ∂P
  have hvar_nonneg : 0 ≤ ∫ ω : Ω, (Y ω - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_eq : ∫ ω : Ω, (Y ω - m) ^ 2 ∂P = (∫ ω : Ω, Y ω ^ 2 ∂P) - m ^ 2 := by
    have hexp : ∀ ω : Ω, (Y ω - m) ^ 2 = Y ω ^ 2 - 2 * m * Y ω + m ^ 2 := fun ω ↦ by ring
    simp_rw [hexp]
    rw [integral_add (f := fun ω ↦ Y ω ^ 2 - 2 * m * Y ω) (g := fun _ ↦ m ^ 2)
        (hY2_int.sub (hY_int.const_mul (2 * m))) (integrable_const _),
      integral_sub (f := fun ω ↦ Y ω ^ 2) (g := fun ω ↦ 2 * m * Y ω)
        hY2_int (hY_int.const_mul (2 * m)),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    dsimp only [m]
    ring
  have hm_sq : m ^ 2 ≤ ∫ ω : Ω, Y ω ^ 2 ∂P := by linarith
  have hsq_val : ∫ ω : Ω, Y ω ^ 2 ∂P =
      β ^ 2 * ((k : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 / (n : ℝ) :=
    integral_dpNormEc_server_client_diff_sq hf.1 hz f_i α β γ x₀ g₀ k
  have hk_le : β ^ 2 * ((k : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 / (n : ℝ) ≤
      β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 / (n : ℝ) := by
    have hk_real : (k : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkK
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have h1 : β ^ 2 * ((k : ℝ) + 1) ≤ β ^ 2 * ((K : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hk_real (sq_nonneg β)
    have h2 : 0 ≤ (d : ℝ) * σ_coord ^ 2 := by positivity
    nlinarith
  exact Real.le_sqrt_of_sq_le (hm_sq.trans (hsq_val.le.trans hk_le))

/-- **Counterexample to omitting the dimension factor $d$ in Lemma 3 (`main.tex:804`, `840`)**:
on $n = 1, d = 4$ with smooth objective $f_0(x) = \frac{1}{2}\|x\|^2$ (`L = L_0 = 1`),
$\alpha = \beta = \gamma = 1$, $\sigma_{\mathrm{coord}} = 1$, $K = 0$, and canonical i.i.d.
Gaussian noise $z_0^0 \sim \mathcal{N}(0, I_4)$, every hypothesis of Lemma 3 holds with
$\hat{g}^0 = g_0^0 = 0$, yet $\mathbb{E}[\|\hat{g}^1 - g_0^1\|] \ge \frac{9}{8} > 1 =
\sqrt{\frac{\beta^2 (K + 1) \sigma_{\mathrm{coord}}^2}{n}}$. -/
theorem not_lemma_dpNormEc_without_dim_factor :
    let P := canonicalDpNoiseMeasure 1 4 1
    let z := canonicalDpNoise 1 4
    let f_i : Fin 1 → EuclideanSpace ℝ (Fin 4) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 4) := 0
    let g₀ : Fin 1 → EuclideanSpace ℝ (Fin 4) := fun _ ↦ 0
    IsIidGaussianClientNoise P 1 z ∧
      IsFiniteSumSmoothLowerBounded f_i 0 1 (fun _ ↦ 1) ∧
      Real.sqrt (1 ^ 2 * ((0 : ℝ) + 1) * 1 ^ 2 / (1 : ℝ)) <
        ∫ ω,
          ‖(normEcIter 1 1 1 f_i (fun l i ↦ z l i ω) x₀ g₀ 1).gHat -
            (1 : ℝ)⁻¹ • ∑ i : Fin 1,
              (normEcIter 1 1 1 f_i (fun l i ↦ z l i ω) x₀ g₀ 1).g_i i‖ ∂P := by
  intro P z f_i x₀ g₀
  have hz : IsIidGaussianClientNoise P 1 z := isIidGaussianClientNoise_canonical 1 4 1
  have hf_fderiv : ∀ x : EuclideanSpace ℝ (Fin 4),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
        (innerSL ℝ x) x := by
    intro x
    have hnorm2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ ‖y‖ ^ 2)
        (2 • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
    refine (hnorm2.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_id, smul_eq_mul]
    ring
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin 4),
      gradient (fun y : EuclideanSpace ℝ (Fin 4) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := fun x ↦
    (hasGradientAt_iff_hasFDerivAt.2 (hf_fderiv x)).gradient
  have hf_lip : TauCeti.HasLipschitzGrad 1
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (gradient fun y : EuclideanSpace ℝ (Fin 4) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · rw [hf_grad]; exact hf_fderiv x
    · rw [hf_grad, hf_grad, one_mul]
  have hf_assm : IsFiniteSumSmoothLowerBounded f_i 0 1 (fun _ ↦ 1) := by
    have hobj : finiteSumObj f_i = fun y : EuclideanSpace ℝ (Fin 4) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
      ext y; simp [finiteSumObj_def, f_i]
    refine ⟨Nat.zero_lt_one, fun y ↦ by rw [hobj]; positivity, ?_, fun _ ↦ hf_lip⟩
    rw [hobj]; exact hf_lip
  have hdiff_eq : ∀ ω,
      ‖(normEcIter 1 1 1 f_i (fun l i ↦ z l i ω) x₀ g₀ 1).gHat -
        (1 : ℝ)⁻¹ • ∑ i : Fin 1,
          (normEcIter 1 1 1 f_i (fun l i ↦ z l i ω) x₀ g₀ 1).g_i i‖ = ‖z 0 0 ω‖ := fun ω ↦ by
    have h := dpNormEc_server_client_diff_eq 1 1 1 f_i (fun l i ↦ z l i ω) x₀ g₀ 1
    dsimp only at h
    have h1 : (1 : ℝ)⁻¹ = ((1 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [h1, h]
    have hS : Finset.range 1 ×ˢ (Finset.univ : Finset (Fin 1)) = {(0, 0)} := by
      ext ⟨l, i⟩
      fin_cases i
      simp
    rw [hS, Finset.sum_singleton]
    simp
  simp_rw [hdiff_eq]
  let S_cov : Matrix (Fin 4) (Fin 4) ℝ := ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hS_psd : S_cov.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg 1)
  have hmap_int : ∫ ω, ‖z 0 0 ω‖ ∂P = ∫ x, ‖x‖ ∂multivariateGaussian 0 S_cov := by
    rw [← integral_map (hz.1 0 0).aemeasurable measurable_norm.aestronglyMeasurable, hz.2.2 0 0]
  rw [hmap_int]
  have hpoly_1d : ∀ t : ℝ, (3 / 4 : ℝ) * t ^ 2 - (1 / 16 : ℝ) * t ^ 4 ≤ |t| := fun t ↦ by
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    have h4 : |t| ^ 4 = t ^ 4 := by
      calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
        _ = (t ^ 2) ^ 2 := by rw [hsq]
        _ = t ^ 4 := by ring
    rw [← hsq, ← h4]
    have hfac : |t| - ((3 / 4 : ℝ) * |t| ^ 2 - (1 / 16 : ℝ) * |t| ^ 4) =
        (1 / 16 : ℝ) * |t| * (|t| - 2) ^ 2 * (|t| + 4) := by ring
    have hnn : 0 ≤ (1 / 16 : ℝ) * |t| * (|t| - 2) ^ 2 * (|t| + 4) := by
      positivity [abs_nonneg t, sq_nonneg (|t| - 2)]
    linarith
  have hint_abs_1d : (9 / 16 : ℝ) ≤ ∫ t : ℝ, |t| ∂gaussianReal 0 1 := by
    have hm2 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
      have hm := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
    have hm4 : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) := by
      have hm := memLp_id_gaussianReal' (μ := 0) (v := 1) (4 : ℝ≥0) ENNReal.coe_ne_top
      have h := hm.integrable_norm_rpow (by norm_num) ENNReal.coe_ne_top
      refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      have habs4 : |t| ^ 4 = t ^ 4 := by
        calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
          _ = (t ^ 2) ^ 2 := by rw [sq_abs]
          _ = t ^ 4 := by ring
      simpa [Real.norm_eq_abs] using habs4
    have hm1 : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable le_rfl).norm
    have hmon := integral_mono
      (f := fun t ↦ (3 / 4 : ℝ) * t ^ 2 - (1 / 16 : ℝ) * t ^ 4)
      ((hm2.const_mul (3 / 4 : ℝ)).sub (hm4.const_mul (1 / 16 : ℝ)))
      hm1 hpoly_1d
    rw [integral_sub (f := fun t ↦ (3 / 4 : ℝ) * t ^ 2) (g := fun t ↦ (1 / 16 : ℝ) * t ^ 4)
        (hm2.const_mul _) (hm4.const_mul _),
      integral_const_mul, integral_const_mul] at hmon
    have hv2 := integral_sub_pow_two_mul_gaussianReal 0 1 1
    simp only [sub_zero, mul_one, Nat.reduceSubDiff, pow_one] at hv2
    norm_num [Nat.doubleFactorial] at hv2
    have hv4 := integral_sub_pow_two_mul_gaussianReal 0 1 2
    simp only [sub_zero] at hv4
    norm_num [Nat.doubleFactorial] at hv4
    linarith
  have hvec_lb : ∀ x : EuclideanSpace ℝ (Fin 4),
      (1 / 2 : ℝ) * ∑ j : Fin 4, |x j| ≤ ‖x‖ := fun x ↦ by
    have hcs : (∑ j : Fin 4, |x j|) ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      have h01 := sq_nonneg (|x 0| - |x 1|)
      have h02 := sq_nonneg (|x 0| - |x 2|)
      have h03 := sq_nonneg (|x 0| - |x 3|)
      have h12 := sq_nonneg (|x 1| - |x 2|)
      have h13 := sq_nonneg (|x 1| - |x 3|)
      have h23 := sq_nonneg (|x 2| - |x 3|)
      have h0 := sq_abs (x 0)
      have h1 := sq_abs (x 1)
      have h2 := sq_abs (x 2)
      have h3 := sq_abs (x 3)
      nlinarith
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ j : Fin 4, |x j| :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    nlinarith [norm_nonneg x]
  have hint_norm : Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ ‖x‖)
      (multivariateGaussian 0 S_cov) :=
    ((memLp_two_id_multivariateGaussian_zero (d := 4) 1).integrable one_le_two).norm
  have hint_coord_abs : ∀ j : Fin 4,
      Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦ |x j|)
        (multivariateGaussian 0 S_cov) ∧
      (9 / 16 : ℝ) ≤ ∫ x, |x j| ∂multivariateGaussian 0 S_cov := fun j ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 4))) hS_psd (i := j)
    have hSjj : (S_cov j j).toNNReal = 1 := by simp [S_cov]
    have hm1 : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 (S_cov j j).toNNReal) := by
      rw [hSjj]
      exact ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1
        ENNReal.one_ne_top).integrable le_rfl).norm
    refine ⟨hmp.integrable_comp_of_integrable hm1, ?_⟩
    have hmp0 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j)
        (multivariateGaussian 0 S_cov) (gaussianReal 0 1) := by
      simpa [hSjj] using hmp
    have heq : ∫ x, |x j| ∂multivariateGaussian 0 S_cov =
        ∫ t : ℝ, |t| ∂gaussianReal 0 1 := by
      rw [← hmp0.map_eq, integral_map (by fun_prop) (by fun_prop)]
    linarith [hint_abs_1d]
  have hsum_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ (1 / 2 : ℝ) * ∑ j : Fin 4, |x j|)
      (multivariateGaussian 0 S_cov) :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hint_coord_abs j).1).const_mul _
  have hmon := integral_mono hsum_int hint_norm hvec_lb
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun j _ ↦ (hint_coord_abs j).1,
    Fin.sum_univ_four] at hmon
  have hsqrt1 : Real.sqrt (1 ^ 2 * ((0 : ℝ) + 1) * 1 ^ 2 / (1 : ℝ)) = 1 := by norm_num
  refine ⟨hz, hf_assm, ?_⟩
  rw [hsqrt1]
  linarith [(hint_coord_abs 0).2, (hint_coord_abs 1).2,
    (hint_coord_abs 2).2, (hint_coord_abs 3).2]

end Lemma3

/-! ### Theorem 2: private convergence of `DP-α-NormEC` -/

section PrivateConvergence

/-- **Pathwise Step 3 descent inequality for `DP-α-NormEC`** (`main.tex:866-873`):
for every sample path $\omega$ and $\gamma \ge 0$,
$f(x^{k+1}(\omega)) - f^{\inf} \le (f(x^k(\omega)) - f^{\inf}) -
\gamma \|\nabla f(x^k(\omega))\| +
\frac{2\gamma}{n}\sum_{i=1}^n \|\nabla f_i(x^k(\omega)) - g_i^{k+1}(\omega)\| +
2\gamma \|\hat{g}^{k+1}(\omega) - g^{k+1}(\omega)\| + \frac{L\gamma^2}{2}$. -/
theorem dpNormEc_pathwise_descent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}
    {f_i : Fin n → E → ℝ} {f_inf L α β γ : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (hγ0 : 0 ≤ γ) (z : ℕ → Fin n → E) (x₀ : E) (g₀ : Fin n → E) (k : ℕ) :
    let st := normEcIter α β γ f_i z x₀ g₀ k
    let stNext := normEcIter α β γ f_i z x₀ g₀ (k + 1)
    let gNext : E := (n : ℝ)⁻¹ • ∑ i : Fin n, stNext.g_i i
    finiteSumObj f_i stNext.x - f_inf ≤
      (finiteSumObj f_i st.x - f_inf) - γ * ‖gradient (finiteSumObj f_i) st.x‖ +
        2 * γ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) st.x - stNext.g_i i‖) +
        2 * γ * ‖stNext.gHat - gNext‖ + (L / 2) * γ ^ 2 := by
  intro st stNext gNext
  have hsmooth := hf.2.2.1.apply_le_add_inner_add_div_norm_sq st.x stNext.x
  have hdx : stNext.x - st.x = -(γ • serverNormalize stNext.gHat) := by
    simp only [stNext, normEcIter_succ, normEcStep_x, normEcStep_gHat, st]
    abel
  have hinner : ⟪gradient (finiteSumObj f_i) st.x, stNext.x - st.x⟫ ≤
      -(γ * (‖gradient (finiteSumObj f_i) st.x‖ -
        2 * ‖gradient (finiteSumObj f_i) st.x - stNext.gHat‖)) := by
    rw [hdx, inner_neg_right, inner_smul_right]
    have hlb := norm_sub_two_norm_sub_le_inner_serverNormalize
      (gradient (finiteSumObj f_i) st.x) stNext.gHat
    nlinarith [mul_le_mul_of_nonneg_left hlb hγ0]
  have hnorm_dx : ‖stNext.x - st.x‖ ^ 2 ≤ γ ^ 2 := by
    have h1 : ‖stNext.x - st.x‖ ≤ γ := norm_normEcStep_x_sub_le α β hγ0 f_i (z k) st
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hL_nonneg : 0 ≤ L := hf.2.2.1.nonneg
  have hquad : L / 2 * ‖stNext.x - st.x‖ ^ 2 ≤ (L / 2) * γ ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_dx (by positivity)
  have htri_gHat : ‖gradient (finiteSumObj f_i) st.x - stNext.gHat‖ ≤
      ‖gradient (finiteSumObj f_i) st.x - gNext‖ + ‖stNext.gHat - gNext‖ := by
    have hsplit : gradient (finiteSumObj f_i) st.x - stNext.gHat =
        (gradient (finiteSumObj f_i) st.x - gNext) - (stNext.gHat - gNext) := by abel
    rw [hsplit]
    exact norm_sub_le _ _
  have hgrad_diff : ‖gradient (finiteSumObj f_i) st.x - gNext‖ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) st.x - stNext.g_i i‖ := by
    dsimp only [gNext]
    rw [hf.gradient_finiteSumObj st.x, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)), ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg n))
  have h2γ : 2 * γ * ‖gradient (finiteSumObj f_i) st.x - stNext.gHat‖ ≤
      2 * γ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) st.x - stNext.g_i i‖) +
        2 * γ * ‖stNext.gHat - gNext‖ := by
    have h1 : ‖gradient (finiteSumObj f_i) st.x - stNext.gHat‖ ≤
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) st.x - stNext.g_i i‖ +
          ‖stNext.gHat - gNext‖ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * γ)]
  linarith

/-- **Sharp Theorem 2 (`\label{thm:dp_n_norm21}`, Appendix G `main.tex:910`)**:
under Assumption 1, with i.i.d. isotropic Gaussian noise
$z_i^k \sim \mathcal{N}(0, \sigma_{\mathrm{coord}}^2 I_d)$,
$\alpha, \beta, \gamma > 0$, $L_{\max} = \max_{i \in [1,n]} L_i > 0$,
$R = \max_{i \in [1,n]} \|\nabla f_i(x^0) - g_i^0\|$, $\frac{\beta}{\alpha + R} < 1$, and
$\gamma \le \frac{\beta R}{\alpha + R}\frac{1}{L_{\max}}$, the iterates $(x^k)$ of `DP-α-NormEC`
satisfy
$\min_{k \in [0,K]} \mathbb{E}[\|\nabla f(x^k)\|] \le
\frac{f(x^0) - f^{\inf}}{\gamma (K + 1)} + 2 R + \frac{L}{2}\gamma +
2\sqrt{\frac{\beta^2 (K + 1) d\,\sigma_{\mathrm{coord}}^2}{n}}$. -/
theorem theorem_dpNormEc_sharp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ}
    {σ_coord : ℝ} {z : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsIidGaussianClientNoise P σ_coord z)
    {f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {f_inf L α β γ : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (hα : 0 < α) (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hf.1)
    let L_max : ℝ := Finset.univ.sup' hne L_i
    let R : ℝ := Finset.univ.sup' hne fun i ↦ ‖gradient (f_i i) x₀ - g₀ i‖
    0 < L_max →
    β / (α + R) < 1 →
    γ ≤ (β * R / (α + R)) / L_max →
    (Finset.Iic K).inf' Finset.nonempty_Iic
        (fun k ↦ ∫ ω : Ω,
          ‖gradient (finiteSumObj f_i)
            (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖ ∂P) ≤
      (finiteSumObj f_i x₀ - f_inf) / (γ * ((K : ℝ) + 1)) + 2 * R + (L / 2) * γ +
        2 * Real.sqrt (β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 / (n : ℝ)) := by
  intro hne L_max R hL_max0 hβR hγ
  have hR_init : ∀ i : Fin n, ‖gradient (f_i i) x₀ - g₀ i‖ ≤ R := fun i ↦
    Finset.le_sup' (fun j ↦ ‖gradient (f_i j) x₀ - g₀ j‖) (Finset.mem_univ i)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR_init ⟨0, hf.1⟩)
  have hγ_mul : γ * L_max ≤ β * R / (α + R) := (le_div_iff₀ hL_max0).1 hγ
  have hinv : ∀ ω : Ω, ∀ k : ℕ, ∀ i : Fin n,
      ‖gradient (f_i i) (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ k).x -
          (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ (k + 1)).g_i i‖ ≤ R :=
    fun ω k ↦ (normEcIter_error_invariants hf hα hβ0 hR0 hβR hγ0.le
      (fun l j ↦ z l j ω) x₀ g₀ hR_init hγ_mul k).2
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦
    (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ k).x
  have hx_dist : ∀ (k : ℕ) (ω : Ω), ‖x k ω - x₀‖ ≤ (k : ℝ) * γ := by
    intro k ω
    induction k with
    | zero => simp [x]
    | succ k ih =>
      have hstep : ‖x (k + 1) ω - x k ω‖ ≤ γ :=
        norm_normEcStep_x_sub_le α β hγ0.le f_i (fun j ↦ z k j ω)
          (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ k)
      have htri : ‖x (k + 1) ω - x₀‖ ≤ ‖x (k + 1) ω - x k ω‖ + ‖x k ω - x₀‖ := by
        have hsplit : x (k + 1) ω - x₀ = (x (k + 1) ω - x k ω) + (x k ω - x₀) := by abel
        rw [hsplit]
        exact norm_add_le _ _
      push_cast
      linarith
  have hx_meas : ∀ k : ℕ, Measurable (x k) := fun k ↦
    (measurable_normEcIter hf α β γ hz.1 x₀ g₀ k).1
  have hgrad_cont : Continuous (gradient (finiteSumObj f_i)) :=
    (LipschitzWith.of_dist_le' fun x₁ x₂ ↦ by
      simpa [dist_eq_norm] using hf.2.2.1.lipschitz x₁ x₂).continuous
  have hf_cont : Continuous (finiteSumObj f_i) :=
    continuous_iff_continuousAt.2 fun x₁ ↦
      (PaperLib.Optimization.HasLipschitzGrad.differentiable hf.2.2.1 x₁).continuousAt
  have hgrad_int : ∀ k : ℕ, Integrable (fun ω : Ω ↦ ‖gradient (finiteSumObj f_i) (x k ω)‖) P := by
    intro k
    refine integrable_of_measurable_bound
      (measurable_norm.comp (hgrad_cont.measurable.comp (hx_meas k)))
      (‖gradient (finiteSumObj f_i) x₀‖ + L * ((k : ℝ) * γ)) fun ω ↦ ?_
    rw [abs_of_nonneg (norm_nonneg _)]
    have h1 := hf.2.2.1.lipschitz (x k ω) x₀
    have h2 : ‖gradient (finiteSumObj f_i) (x k ω)‖ ≤
        ‖gradient (finiteSumObj f_i) (x k ω) - gradient (finiteSumObj f_i) x₀‖ +
          ‖gradient (finiteSumObj f_i) x₀‖ := by
      simpa [add_comm] using
        norm_le_insert' (gradient (finiteSumObj f_i) (x k ω)) (gradient (finiteSumObj f_i) x₀)
    have h3 : L * ‖x k ω - x₀‖ ≤ L * ((k : ℝ) * γ) :=
      mul_le_mul_of_nonneg_left (hx_dist k ω) hf.2.2.1.nonneg
    linarith
  have hV_int : ∀ k : ℕ, Integrable (fun ω : Ω ↦ finiteSumObj f_i (x k ω) - f_inf) P := by
    intro k
    let Ck : ℝ := (finiteSumObj f_i x₀ - f_inf) +
      ‖gradient (finiteSumObj f_i) x₀‖ * ((k : ℝ) * γ) + (L / 2) * ((k : ℝ) * γ) ^ 2
    refine integrable_of_measurable_bound
      ((hf_cont.measurable.comp (hx_meas k)).sub measurable_const)
      Ck fun ω ↦ ?_
    have hlow : 0 ≤ finiteSumObj f_i (x k ω) - f_inf := sub_nonneg.2 (hf.2.1 (x k ω))
    rw [abs_of_nonneg hlow]
    have hq := hf.2.2.1.apply_le_add_inner_add_div_norm_sq x₀ (x k ω)
    have hcs : ⟪gradient (finiteSumObj f_i) x₀, x k ω - x₀⟫ ≤
        ‖gradient (finiteSumObj f_i) x₀‖ * ((k : ℝ) * γ) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hx_dist k ω) (norm_nonneg _))
    have hsq : L / 2 * ‖x k ω - x₀‖ ^ 2 ≤ (L / 2) * ((k : ℝ) * γ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx_dist k ω) 2)
        (by positivity [hf.2.2.1.nonneg])
    dsimp only [Ck]
    linarith
  let eNorm : ℕ → Ω → ℝ := fun k ω ↦
    ‖(normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ (k + 1)).gHat -
      (n : ℝ)⁻¹ • ∑ i : Fin n,
        (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ (k + 1)).g_i i‖
  have heNorm_int : ∀ k : ℕ, Integrable (eNorm k) P := by
    intro k
    let S : Finset (ℕ × Fin n) := Finset.range (k + 1) ×ˢ Finset.univ
    have hsum_memLp : MemLp (fun ω : Ω ↦ ∑ p ∈ S, Function.uncurry z p ω) 2 P := by
      refine memLp_finsetSum S fun p _ ↦ ?_
      have hmem_id := memLp_two_id_multivariateGaussian_zero (d := d) σ_coord
      have hmem_map : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
          (P.map (Function.uncurry z p)) := by
        dsimp only [Function.uncurry]
        rw [hz.2.2 p.1 p.2]
        exact hmem_id
      exact (memLp_map_measure_iff hmem_map.aestronglyMeasurable
        (hz.1 p.1 p.2).aemeasurable).1 hmem_map
    have heq : ∀ ω : Ω,
        eNorm k ω = |β * (n : ℝ)⁻¹| * ‖∑ p ∈ S, Function.uncurry z p ω‖ := fun ω ↦ by
      dsimp only [eNorm]
      rw [dpNormEc_server_client_diff_eq, norm_smul, Real.norm_eq_abs]
      rfl
    exact ((hsum_memLp.norm.const_mul _).integrable one_le_two).congr
      (Filter.Eventually.of_forall fun ω ↦ (heq ω).symm)
  let EV : ℕ → ℝ := fun k ↦ ∫ ω : Ω, (finiteSumObj f_i (x k ω) - f_inf) ∂P
  let EG : ℕ → ℝ := fun k ↦ ∫ ω : Ω, ‖gradient (finiteSumObj f_i) (x k ω)‖ ∂P
  let η_noise : ℝ := Real.sqrt (β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 / (n : ℝ))
  have hstep_exp : ∀ k ∈ Finset.range (K + 1),
      γ * EG k ≤ (EV k - EV (k + 1)) + (2 * γ * R + 2 * γ * η_noise + (L / 2) * γ ^ 2) := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hpath : ∀ ω : Ω,
        γ * ‖gradient (finiteSumObj f_i) (x k ω)‖ ≤
          ((finiteSumObj f_i (x k ω) - f_inf) - (finiteSumObj f_i (x (k + 1) ω) - f_inf)) +
            (2 * γ * R + 2 * γ * eNorm k ω + (L / 2) * γ ^ 2) := by
      intro ω
      have hdesc := dpNormEc_pathwise_descent (α := α) (β := β) hf hγ0.le
        (fun l j ↦ z l j ω) x₀ g₀ k
      have hsum_le : (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖gradient (f_i i) (x k ω) -
            (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ (k + 1)).g_i i‖ ≤ R := by
        have h1 : ∑ i : Fin n,
            ‖gradient (f_i i) (x k ω) -
              (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ (k + 1)).g_i i‖ ≤
            ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ ↦ hinv ω k i
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hf.1
        calc
          (n : ℝ)⁻¹ * ∑ i : Fin n,
              ‖gradient (f_i i) (x k ω) -
                (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ (k + 1)).g_i i‖
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * R) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn_pos.le)
          _ = R := inv_mul_cancel_left₀ hn_pos.ne' R
      have h2γR : 2 * γ * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖gradient (f_i i) (x k ω) -
            (normEcIter α β γ f_i (fun l j ↦ z l j ω) x₀ g₀ (k + 1)).g_i i‖) ≤ 2 * γ * R :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      dsimp only [x, eNorm] at hdesc ⊢
      linarith
    have hint_lhs : Integrable (fun ω : Ω ↦ γ * ‖gradient (finiteSumObj f_i) (x k ω)‖) P :=
      (hgrad_int k).const_mul γ
    have hint_rhs : Integrable (fun ω : Ω ↦
        ((finiteSumObj f_i (x k ω) - f_inf) - (finiteSumObj f_i (x (k + 1) ω) - f_inf)) +
          (2 * γ * R + 2 * γ * eNorm k ω + (L / 2) * γ ^ 2)) P :=
      ((hV_int k).sub (hV_int (k + 1))).add
        (((integrable_const (2 * γ * R)).add ((heNorm_int k).const_mul (2 * γ))).add
          (integrable_const ((L / 2) * γ ^ 2)))
    have hmon := integral_mono hint_lhs hint_rhs hpath
    rw [integral_const_mul,
      integral_add
        (f := fun ω ↦ (finiteSumObj f_i (x k ω) - f_inf) -
          (finiteSumObj f_i (x (k + 1) ω) - f_inf))
        (g := fun ω ↦ 2 * γ * R + 2 * γ * eNorm k ω + (L / 2) * γ ^ 2)
        ((hV_int k).sub (hV_int (k + 1)))
        (((integrable_const (2 * γ * R)).add ((heNorm_int k).const_mul (2 * γ))).add
          (integrable_const ((L / 2) * γ ^ 2))),
      integral_sub
        (f := fun ω ↦ finiteSumObj f_i (x k ω) - f_inf)
        (g := fun ω ↦ finiteSumObj f_i (x (k + 1) ω) - f_inf)
        (hV_int k) (hV_int (k + 1)),
      integral_add
        (f := fun ω ↦ 2 * γ * R + 2 * γ * eNorm k ω)
        (g := fun _ ↦ (L / 2) * γ ^ 2)
        ((integrable_const (2 * γ * R)).add ((heNorm_int k).const_mul (2 * γ)))
        (integrable_const ((L / 2) * γ ^ 2)),
      integral_add
        (f := fun _ ↦ 2 * γ * R)
        (g := fun ω ↦ 2 * γ * eNorm k ω)
        (integrable_const (2 * γ * R)) ((heNorm_int k).const_mul (2 * γ)),
      integral_const, integral_const] at hmon
    have heNorm_mul : ∫ a : Ω, 2 * γ * eNorm k a ∂P = 2 * γ * ∫ a : Ω, eNorm k a ∂P :=
      integral_const_mul (2 * γ) (eNorm k)
    rw [heNorm_mul] at hmon
    simp only [probReal_univ, one_smul] at hmon
    have hlem3 : ∫ ω : Ω, eNorm k ω ∂P ≤ η_noise :=
      lemma_dpNormEc_server_client_diff hz hf α β γ x₀ g₀ hkK
    have h2γ_noise : 2 * γ * ∫ ω : Ω, eNorm k ω ∂P ≤ 2 * γ * η_noise :=
      mul_le_mul_of_nonneg_left hlem3 (by positivity)
    dsimp only [EV, EG]
    linarith
  have hsum : ∑ k ∈ Finset.range (K + 1), γ * EG k ≤
      (EV 0 - EV (K + 1)) +
        ((K : ℝ) + 1) * (2 * γ * R + 2 * γ * η_noise + (L / 2) * γ ^ 2) := by
    have h1 := Finset.sum_le_sum hstep_exp
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' EV (K + 1), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hEVK1 : 0 ≤ EV (K + 1) := integral_nonneg fun ω ↦ sub_nonneg.2 (hf.2.1 (x (K + 1) ω))
  have hEV0 : EV 0 = finiteSumObj f_i x₀ - f_inf := by
    dsimp only [EV, x]
    simp only [normEcIter_zero, initNormEcState_x, integral_const, probReal_univ, one_smul]
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hγK1_pos : 0 < γ * ((K : ℝ) + 1) := mul_pos hγ0 hK1_pos
  have hsum_grad : γ * ∑ k ∈ Finset.range (K + 1), EG k ≤
      (finiteSumObj f_i x₀ - f_inf) +
        ((K : ℝ) + 1) * (2 * γ * R + 2 * γ * η_noise + (L / 2) * γ ^ 2) := by
    rw [Finset.mul_sum]
    linarith
  have hmin_le_avg : (Finset.Iic K).inf' Finset.nonempty_Iic EG * ((K : ℝ) + 1) ≤
      ∑ k ∈ Finset.range (K + 1), EG k := by
    have hcard : ((Finset.range (K + 1)).card : ℝ) = (K : ℝ) + 1 := by
      rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    rw [mul_comm, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff, ← Finset.mem_Iic] at hk
    exact Finset.inf'_le EG hk
  have hmul_le : (Finset.Iic K).inf' Finset.nonempty_Iic EG * (γ * ((K : ℝ) + 1)) ≤
      (finiteSumObj f_i x₀ - f_inf) +
        ((K : ℝ) + 1) * (2 * γ * R + 2 * γ * η_noise + (L / 2) * γ ^ 2) := by
    calc
      (Finset.Iic K).inf' Finset.nonempty_Iic EG * (γ * ((K : ℝ) + 1))
          = γ * ((Finset.Iic K).inf' Finset.nonempty_Iic EG * ((K : ℝ) + 1)) := by ring
      _ ≤ γ * ∑ k ∈ Finset.range (K + 1), EG k :=
          mul_le_mul_of_nonneg_left hmin_le_avg hγ0.le
      _ ≤ (finiteSumObj f_i x₀ - f_inf) +
            ((K : ℝ) + 1) * (2 * γ * R + 2 * γ * η_noise + (L / 2) * γ ^ 2) := hsum_grad
  have hdiv_le : (Finset.Iic K).inf' Finset.nonempty_Iic EG ≤
      ((finiteSumObj f_i x₀ - f_inf) +
        ((K : ℝ) + 1) * (2 * γ * R + 2 * γ * η_noise + (L / 2) * γ ^ 2)) /
        (γ * ((K : ℝ) + 1)) := (le_div_iff₀ hγK1_pos).2 hmul_le
  have hrhs : ((finiteSumObj f_i x₀ - f_inf) +
      ((K : ℝ) + 1) * (2 * γ * R + 2 * γ * η_noise + (L / 2) * γ ^ 2)) / (γ * ((K : ℝ) + 1)) =
      (finiteSumObj f_i x₀ - f_inf) / (γ * ((K : ℝ) + 1)) +
        2 * R + (L / 2) * γ + 2 * η_noise := by
    field_simp [hγ0.ne', hK1_pos.ne']
    ring
  dsimp only [EG, x, η_noise] at hdiv_le hrhs
  rwa [hrhs] at hdiv_le

/-- **Theorem 2 (`\label{thm:dp_n_norm21}`, `main.tex:464-476`)**:
looser display form of Theorem 2 obtained from `theorem_dpNormEc_sharp` via $n \ge 1$:
$\min_{k \in [0,K]} \mathbb{E}[\|\nabla f(x^k)\|] \le
\frac{f(x^0) - f^{\inf}}{\gamma (K + 1)} + 2 R + \frac{L}{2}\gamma +
2\sqrt{\beta^2 (K + 1) d\,\sigma_{\mathrm{coord}}^2}$. -/
theorem theorem_dpNormEc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ}
    {σ_coord : ℝ} {z : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hz : IsIidGaussianClientNoise P σ_coord z)
    {f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {f_inf L α β γ : ℝ} {L_i : Fin n → ℝ}
    (hf : IsFiniteSumSmoothLowerBounded f_i f_inf L L_i)
    (hα : 0 < α) (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hf.1)
    let L_max : ℝ := Finset.univ.sup' hne L_i
    let R : ℝ := Finset.univ.sup' hne fun i ↦ ‖gradient (f_i i) x₀ - g₀ i‖
    0 < L_max →
    β / (α + R) < 1 →
    γ ≤ (β * R / (α + R)) / L_max →
    (Finset.Iic K).inf' Finset.nonempty_Iic
        (fun k ↦ ∫ ω : Ω,
          ‖gradient (finiteSumObj f_i)
            (normEcIter α β γ f_i (fun l i ↦ z l i ω) x₀ g₀ k).x‖ ∂P) ≤
      (finiteSumObj f_i x₀ - f_inf) / (γ * ((K : ℝ) + 1)) + 2 * R + (L / 2) * γ +
        2 * Real.sqrt (β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2) := by
  intro hne L_max R hL_max0 hβR hγ
  have hsharp := theorem_dpNormEc_sharp hz hf hα hβ0 hγ0 x₀ g₀ K hL_max0 hβR hγ
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hf.1
  have hdiv_le : β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 / (n : ℝ) ≤
      β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 :=
    div_le_self (by positivity) hn_ge_one
  have hsqrt_le : Real.sqrt (β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2 / (n : ℝ)) ≤
      Real.sqrt (β ^ 2 * ((K : ℝ) + 1) * (d : ℝ) * σ_coord ^ 2) :=
    Real.sqrt_le_sqrt hdiv_le
  linarith

end PrivateConvergence

end Papers.arxiv_2502_13482
