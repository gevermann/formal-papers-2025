module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Mathlib.Probability.Moments.ComplexMGF
public import Papers.arxiv_2507_21887.AnalyticResolvent
public import Papers.arxiv_2507_21887.BranchingDefs
public import Papers.arxiv_2507_21887.ExpMatrix

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Analytic Laplace Theory, Remark 2.2, Many-to-One Identity, and Non-Explosion

This module formalizes Subsection 2.2, Remark 2.2, and Sections 2.3 and 4 of Kolesko, Meiners,
and Tomic (`arXiv:2507.21887v1`):

1. **Laplace transform domain, monotonicity, asymptotics, and supercriticality (Subsection 2.2)**:
   - Antitonicity of `laplaceIntensityENNReal`, `laplaceRealMatrix`, and `perronRoot`, upward
     closure and convexity of `laplaceDomain`, characterization of `interior (laplaceDomain P)`,
     dominated convergence `laplaceRealMatrix P θ → atomZeroMatrix P` as `θ → +∞`, eventual
     subcriticality under **(A1)**, and strict supercriticality under **(A1)**–**(A2)**.
2. **Holomorphicity of `laplaceMatrix` and isolated zeros of `det (1 - laplaceMatrix)`**:
   - Bridge between `laplaceMatrix` and `ProbabilityTheory.complexMGF`, entrywise analyticity and
     iterated derivatives on `interior (laplaceDomain P)`, and punctured-neighborhood
     non-vanishing of `det (1 - laplaceMatrix P z)` under **(A2)**.
3. **Intensity-measure integration and block-Laplace fixed-point formula**:
   - Transfer between `intensityMeasure` and `offspringPointProcess` for `lintegral` and Bochner
     integrals via `IsIIDBranchingLaw`, and the block-Toeplitz `blockLaplaceMatrix` identity.
4. **Remark 2.2: primitive Perron–Frobenius simple pole and rank-one projection**:
   - Simple zero of `det (1 - laplaceMatrix P z)` at `α`, `resolventPoleOrder = 1`, and rank-one
     projection formula `A_{α, 1} = a v w`.
5. **Many-to-one generation identity, non-explosion, and finite expected counts**:
   - Independence of `(birthTime u, nodeType u)` from `reproduction u`, generation-$n$
     many-to-one identity `tsum_genSet_exp_eq_pow`, finite expected births up to time $t$,
     almost-sure non-explosion `ae_finite_birthTime_le`, and `lintegral_typeCountProcess_lt_top`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace MultitypeBranchingProcess

variable {p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (B : MultitypeBranchingProcess p Ω)

/-! ### 1. Laplace domain, monotonicity, asymptotics, and supercriticality (Subsec. 2.2) -/

private lemma intensityMeasure_Ioi_eq_zero_of_setIntegral_eq_zero {P : Measure Ω}
    {i j : Fin p} {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_int : IntegrableOn f (Set.Ici (0 : ℝ)) (B.intensityMeasure P i j))
    (hf_nonneg : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f x)
    (hf_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f x)
    (hint0 : ∫ x in Set.Ici (0 : ℝ), f x ∂(B.intensityMeasure P i j) = 0) :
    B.intensityMeasure P i j (Set.Ioi (0 : ℝ)) = 0 := by
  have hnn : ∀ᵐ x ∂((B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ))), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    exact hf_nonneg x hx
  have hae0 : ∀ᵐ x ∂((B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ))), f x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hf_int).mp hint0
  have hnull : (B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ))
      {x : ℝ | f x ≠ 0} = 0 := ae_iff.mp hae0
  have hsub : Set.Ioi (0 : ℝ) ⊆ {x : ℝ | f x ≠ 0} ∩ Set.Ici (0 : ℝ) := fun x hx ↦
    ⟨(hf_pos x hx).ne', (Set.mem_Ioi.mp hx).le⟩
  have hm : MeasurableSet {x : ℝ | f x ≠ 0} := by
    change MeasurableSet {x : ℝ | f x = 0}ᶜ
    exact (measurableSet_eq_fun hf_meas measurable_const).compl
  rw [Measure.restrict_apply hm] at hnull
  exact le_antisymm ((measure_mono hsub).trans hnull.le) bot_le

/-- The extended-real Laplace transform $\mathcal{L}\mu^{i, j}(\theta)$ is antitone in $\theta$
on $\mathbb{R}$. -/
theorem laplaceIntensityENNReal_antitone (P : Measure Ω) (i j : Fin p) :
    Antitone (B.laplaceIntensityENNReal P i j) := by
  intro θ₁ θ₂ hθ
  rw [laplaceIntensityENNReal_def, laplaceIntensityENNReal_def]
  refine setLIntegral_mono_ae (by fun_prop) ?_
  filter_upwards with x hx
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hθ) (Set.mem_Ici.mp hx)))

/-- If $z \in \mathcal{D}(\mathcal{L}\boldsymbol{\mu})$ and $\mathrm{Re}(z) \le \mathrm{Re}(w)$,
then $w \in \mathcal{D}(\mathcal{L}\boldsymbol{\mu})$. -/
theorem laplaceDomain_upward {P : Measure Ω} {z w : ℂ}
    (hz : z ∈ B.laplaceDomain P) (hzw : z.re ≤ w.re) :
    w ∈ B.laplaceDomain P := by
  rw [B.mem_laplaceDomain_iff] at hz ⊢
  intro i j
  exact lt_of_le_of_lt (B.laplaceIntensityENNReal_antitone P i j hzw) (hz i j)

/-- On the domain where $(\theta_1 : \mathbb{C}) \in \mathcal{D}(\mathcal{L}\boldsymbol{\mu})$,
every entry $\mathcal{L}\mu^{i, j}(\theta)$ is antitone on $[\theta_1, \infty)$. -/
theorem laplaceRealMatrix_antitone {P : Measure Ω} {θ₁ θ₂ : ℝ}
    (h₁ : (θ₁ : ℂ) ∈ B.laplaceDomain P) (hθ : θ₁ ≤ θ₂) (i j : Fin p) :
    B.laplaceRealMatrix P θ₂ i j ≤ B.laplaceRealMatrix P θ₁ i j := by
  rw [laplaceRealMatrix_apply, laplaceRealMatrix_apply]
  have hlt : B.laplaceIntensityENNReal P i j θ₁ < ⊤ := by
    simpa using B.mem_laplaceDomain_iff.mp h₁ i j
  exact ENNReal.toReal_mono hlt.ne (B.laplaceIntensityENNReal_antitone P i j hθ)

/-- Antitonicity of the Perron root $\theta \mapsto \rho_{\mathcal{L}\boldsymbol{\mu}(\theta)}$
above any point in the Laplace domain. -/
theorem perronRoot_laplaceRealMatrix_antitone {P : Measure Ω} {θ₁ θ₂ : ℝ}
    (h₁ : (θ₁ : ℂ) ∈ B.laplaceDomain P) (hθ : θ₁ ≤ θ₂) :
    (B.laplaceRealMatrix P θ₂).perronRoot ≤ (B.laplaceRealMatrix P θ₁).perronRoot :=
  Matrix.perronRoot_le_of_entrywise_le
    (B.laplaceRealMatrix_nonneg P θ₂) (B.laplaceRealMatrix_antitone h₁ hθ)

/-- Membership in $\mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$ is equivalent to
strict domination $\mathrm{Re}(z) > \theta_0$ for some $\theta_0 \in
\mathcal{D}(\mathcal{L}\boldsymbol{\mu}) \cap \mathbb{R}$. -/
theorem mem_interior_laplaceDomain_iff {P : Measure Ω} {z : ℂ} :
    z ∈ interior (B.laplaceDomain P) ↔
      ∃ θ₀ : ℝ, θ₀ < z.re ∧ (θ₀ : ℂ) ∈ B.laplaceDomain P := by
  constructor
  · intro hz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hmem : z - ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    exact ⟨z.re - ε / 2, by linarith, B.laplaceDomain_upward (hball hmem) (by simp)⟩
  · rintro ⟨θ₀, hlt, hθ₀⟩
    refine mem_interior.mpr
      ⟨{w : ℂ | θ₀ < w.re}, ?_, isOpen_lt continuous_const Complex.continuous_re, hlt⟩
    intro w hw
    exact B.laplaceDomain_upward hθ₀ (by simpa using hw.le)

/-- The Laplace transform domain $\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$ is convex over
$\mathbb{R}$. -/
theorem convex_laplaceDomain (P : Measure Ω) : Convex ℝ (B.laplaceDomain P) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rcases le_total z₁.re z₂.re with hle | hle
  · refine B.laplaceDomain_upward hz₁ ?_
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have h1 : b * z₁.re ≤ b * z₂.re := mul_le_mul_of_nonneg_left hle hb
    calc z₁.re = (a + b) * z₁.re := by rw [hab, one_mul]
      _ ≤ a * z₁.re + b * z₂.re := by linarith
  · refine B.laplaceDomain_upward hz₂ ?_
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have h1 : a * z₂.re ≤ a * z₁.re := mul_le_mul_of_nonneg_left hle ha
    calc z₂.re = (a + b) * z₂.re := by rw [hab, one_mul]
      _ ≤ a * z₁.re + b * z₂.re := by linarith

/-- The interior $\mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$ is convex over
$\mathbb{R}$. -/
theorem convex_interior_laplaceDomain (P : Measure Ω) :
    Convex ℝ (interior (B.laplaceDomain P)) :=
  (B.convex_laplaceDomain P).interior

/-- The interior $\mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$ is preconnected. -/
theorem isPreconnected_interior_laplaceDomain (P : Measure Ω) :
    IsPreconnected (interior (B.laplaceDomain P)) :=
  (B.convex_interior_laplaceDomain P).isPreconnected

/-- Finiteness of $\mathcal{L}\mu^{i, j}(\theta)$ yields `IntegrableOn` and equality with the
Bochner integral on $[0, \infty)$. -/
theorem laplaceIntensityENNReal_eq_integral {P : Measure Ω} {i j : Fin p} {θ : ℝ}
    (hlt : B.laplaceIntensityENNReal P i j θ < ⊤) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-θ * x)) (Set.Ici (0 : ℝ))
        (B.intensityMeasure P i j) ∧
      (B.laplaceIntensityENNReal P i j θ).toReal =
        ∫ x in Set.Ici (0 : ℝ), Real.exp (-θ * x) ∂(B.intensityMeasure P i j) := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-θ * x))
      ((B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ))) := by fun_prop
  have hfin : HasFiniteIntegral (fun x : ℝ ↦ Real.exp (-θ * x))
      ((B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ))) := by
    rw [HasFiniteIntegral]
    have heq : (fun x : ℝ ↦ ‖Real.exp (-θ * x)‖ₑ) =
        fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-θ * x)) := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    rw [heq]
    simpa [laplaceIntensityENNReal_def] using hlt
  have heq_int : ∫ x in Set.Ici (0 : ℝ), Real.exp (-θ * x) ∂(B.intensityMeasure P i j) =
      (B.laplaceIntensityENNReal P i j θ).toReal := by
    rw [laplaceIntensityENNReal_def]
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ (Real.exp_pos _).le) hm
  exact ⟨⟨hm, hfin⟩, heq_int.symm⟩

/-- Every intensity measure assigns finite mass to $\{0\}$ whenever the Laplace domain is
nonempty. -/
theorem intensityMeasure_singleton_zero_lt_top {P : Measure Ω} {θ₀ : ℝ}
    (hθ₀ : (θ₀ : ℂ) ∈ B.laplaceDomain P) (i j : Fin p) :
    B.intensityMeasure P i j {(0 : ℝ)} < ⊤ := by
  have heq : B.intensityMeasure P i j {(0 : ℝ)} =
      ∫⁻ x in {(0 : ℝ)}, ENNReal.ofReal (Real.exp (-θ₀ * x)) ∂(B.intensityMeasure P i j) := by
    have hcon : Set.EqOn (fun _ : ℝ ↦ (1 : ℝ≥0∞))
        (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-θ₀ * x))) {(0 : ℝ)} := fun x hx ↦ by
      rw [mem_singleton_iff.mp hx]; simp
    rw [← setLIntegral_congr_fun (measurableSet_singleton (0 : ℝ)) hcon,
      setLIntegral_const, one_mul]
  have hle : ∫⁻ x in {(0 : ℝ)}, ENNReal.ofReal (Real.exp (-θ₀ * x)) ∂(B.intensityMeasure P i j) ≤
      B.laplaceIntensityENNReal P i j θ₀ := by
    rw [laplaceIntensityENNReal_def]; exact lintegral_mono_set (by simp)
  have hlt : B.laplaceIntensityENNReal P i j θ₀ < ⊤ := by
    simpa using B.mem_laplaceDomain_iff.mp hθ₀ i j
  exact lt_of_le_of_lt (heq ▸ hle) hlt

/-- Dominated convergence asymptotics as $\theta \to +\infty$:
$\mathcal{L}\boldsymbol{\mu}(\theta) \to \boldsymbol{\mu}(0)$ entrywise. -/
theorem tendsto_laplaceRealMatrix_atTop_atomZeroMatrix {P : Measure Ω} {θ₀ : ℝ}
    (hθ₀ : (θ₀ : ℂ) ∈ B.laplaceDomain P) (i j : Fin p) :
    Tendsto (fun θ : ℝ ↦ B.laplaceRealMatrix P θ i j) atTop
      (𝓝 (B.atomZeroMatrix P i j)) := by
  let μ := (B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ))
  have hlt₀ : B.laplaceIntensityENNReal P i j θ₀ < ⊤ := by
    simpa using B.mem_laplaceDomain_iff.mp hθ₀ i j
  have hbound_int : Integrable (fun x : ℝ ↦ Real.exp (-θ₀ * x)) μ :=
    (B.laplaceIntensityENNReal_eq_integral hlt₀).1
  let limFn : ℝ → ℝ := ({(0 : ℝ)} : Set ℝ).indicator (fun _ ↦ 1)
  have hlim_eq : ∫ x, limFn x ∂μ = B.atomZeroMatrix P i j := by
    rw [integral_indicator (measurableSet_singleton (0 : ℝ)), setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def, Measure.restrict_apply (measurableSet_singleton (0 : ℝ)),
      Set.singleton_inter_of_mem (Set.mem_Ici.mpr le_rfl), atomZeroMatrix_apply]
  have hdct : Tendsto (fun θ : ℝ ↦ ∫ x, Real.exp (-θ * x) ∂μ) atTop (𝓝 (∫ x, limFn x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ Real.exp (-θ₀ * x)) (Eventually.of_forall fun _ ↦ by fun_prop) ?_ hbound_int ?_
    · filter_upwards [eventually_ge_atTop θ₀] with θ hθ
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hθ) (Set.mem_Ici.mp hx))
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxpos
      · simp [limFn]
      · simp only [limFn, indicator_of_notMem (mem_singleton_iff.not.mpr hxpos.ne')]
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hxpos)
  rw [hlim_eq] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop θ₀] with θ hθ
  have hmem : (θ : ℂ) ∈ B.laplaceDomain P := B.laplaceDomain_upward hθ₀ (by simpa using hθ)
  have hltθ : B.laplaceIntensityENNReal P i j θ < ⊤ := by
    simpa using B.mem_laplaceDomain_iff.mp hmem i j
  rw [laplaceRealMatrix_apply, (B.laplaceIntensityENNReal_eq_integral hltθ).2]

private lemma tendsto_pow_apply_of_tendsto {n : ℕ} (F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hF : ∀ i j, Tendsto (fun θ ↦ F θ i j) atTop (𝓝 (A i j))) :
    ∀ k : ℕ, ∀ i j : Fin n, Tendsto (fun θ ↦ (F θ ^ k) i j) atTop (𝓝 ((A ^ k) i j))
  | 0, _, _ => by simp
  | k + 1, i, j => by
    simp_rw [pow_succ, Matrix.mul_apply]
    exact tendsto_finsetSum univ fun l _ ↦ (tendsto_pow_apply_of_tendsto F A hF k i l).mul (hF l j)

/-- Under **(A1)** and nonempty real Laplace domain, $\rho_{\mathcal{L}\boldsymbol{\mu}(\theta)}
< 1$ for all sufficiently large $\theta$. -/
theorem eventually_perronRoot_laplaceRealMatrix_lt_one {P : Measure Ω}
    (hA1 : B.HasSubcriticalInstantOffspring P)
    (hdom : ∃ θ₀ : ℝ, (θ₀ : ℂ) ∈ B.laplaceDomain P) :
    ∀ᶠ θ : ℝ in atTop, (B.laplaceRealMatrix P θ).perronRoot < 1 := by
  rcases isEmpty_or_nonempty (Fin p) with _ | _
  · exact Eventually.of_forall fun θ ↦ by
      rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact zero_lt_one
  · obtain ⟨θ₀, hθ₀⟩ := hdom
    have hρ : (B.atomZeroMatrix P).perronRoot < 1 := (B.hasSubcriticalInstantOffspring_def P).mp hA1
    obtain ⟨C, _, ρ, hρ_mem, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
    have htend : Tendsto (fun k : ℕ ↦ (p : ℝ) * C * ρ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).const_mul
        ((p : ℝ) * C)
    obtain ⟨k, hk_lt, hk_pos⟩ :=
      ((htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (eventually_gt_atTop 0)).exists
    have hpow_lim := tendsto_pow_apply_of_tendsto (B.laplaceRealMatrix P) (B.atomZeroMatrix P)
      (B.tendsto_laplaceRealMatrix_atTop_atomZeroMatrix hθ₀) k
    have hrow_ev : ∀ i : Fin p,
        ∀ᶠ θ : ℝ in atTop, ∑ j : Fin p, ((B.laplaceRealMatrix P θ) ^ k) i j < 1 := fun i ↦ by
      have hlim_sum : Tendsto (fun θ ↦ ∑ j : Fin p, ((B.laplaceRealMatrix P θ) ^ k) i j) atTop
          (𝓝 (∑ j : Fin p, ((B.atomZeroMatrix P) ^ k) i j)) :=
        tendsto_finsetSum univ fun j _ ↦ hpow_lim i j
      have hsum_lt : ∑ j : Fin p, ((B.atomZeroMatrix P) ^ k) i j < 1 := by
        calc ∑ j : Fin p, ((B.atomZeroMatrix P) ^ k) i j
            ≤ ∑ _ : Fin p, C * ρ ^ k :=
              Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hbound k i j)
          _ = (p : ℝ) * C * ρ ^ k := by simp [mul_assoc]
          _ < 1 / 2 := hk_lt
          _ < 1 := by norm_num
      exact hlim_sum.eventually (gt_mem_nhds hsum_lt)
    filter_upwards [eventually_all.mpr hrow_ev] with θ hrow
    have hpow_lt :=
      Matrix.perronRoot_lt_of_pow_rowSum_lt (B.laplaceRealMatrix_nonneg P θ) hk_pos hrow
    by_contra hnot
    have hpow_ge : 1 ≤ (B.laplaceRealMatrix P θ).perronRoot ^ k := by
      simpa using pow_le_pow_left₀ zero_le_one (not_lt.mp hnot) k
    linarith

/-- Under **(A1)** and **(A2)**, at least one intensity measure $\mu^{i, j}$ charges $(0, \infty)$
with strictly positive mass. -/
theorem exists_pos_intensityMeasure_Ioi_of_A1_A2 {P : Measure Ω} {α : ℝ}
    (hA1 : B.HasSubcriticalInstantOffspring P) (hA2 : B.IsMalthusianParameter P α) :
    ∃ i j : Fin p, 0 < B.intensityMeasure P i j (Set.Ioi (0 : ℝ)) := by
  by_contra hno
  push Not at hno
  have hzero : ∀ i j : Fin p, B.intensityMeasure P i j (Set.Ioi (0 : ℝ)) = 0 := fun i j ↦
    le_antisymm (hno i j) bot_le
  have hmat : B.laplaceRealMatrix P α = B.atomZeroMatrix P := by
    ext i j
    have hIci : Set.Ici (0 : ℝ) = {(0 : ℝ)} ∪ Set.Ioi (0 : ℝ) := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    have hdisj : Disjoint {(0 : ℝ)} (Set.Ioi (0 : ℝ)) := Set.disjoint_singleton_left.mpr (by simp)
    have hL : B.laplaceIntensityENNReal P i j α = B.intensityMeasure P i j {(0 : ℝ)} := by
      rw [laplaceIntensityENNReal_def, hIci, lintegral_union measurableSet_Ioi hdisj]
      have hIoi0 : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-α * x))
          ∂(B.intensityMeasure P i j) = 0 := by
        rw [Measure.restrict_eq_zero.mpr (hzero i j), lintegral_zero_measure]
      have hcon : Set.EqOn (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-α * x)))
          (fun _ : ℝ ↦ (1 : ℝ≥0∞)) {(0 : ℝ)} := fun x hx ↦ by
        rw [mem_singleton_iff.mp hx]; simp
      rw [setLIntegral_congr_fun (measurableSet_singleton (0 : ℝ)) hcon, setLIntegral_const,
        one_mul, hIoi0, add_zero]
    rw [laplaceRealMatrix_apply, atomZeroMatrix_apply, hL]
  obtain ⟨_, _, hρ1, _⟩ := (B.isMalthusianParameter_def P α).mp hA2
  have hρ0 : (B.atomZeroMatrix P).perronRoot < 1 := (B.hasSubcriticalInstantOffspring_def P).mp hA1
  rw [hmat] at hρ1
  linarith

/-- Supercriticality (Subsection 2.2, lines 508–514): under **(A1)**, **(A2)**,
$0 \in \mathcal{D}(\mathcal{L}\boldsymbol{\mu})$, and irreducibility of
$\mathcal{L}\boldsymbol{\mu}(0)$, we have $\rho_{\mathcal{L}\boldsymbol{\mu}(0)} > 1$. -/
theorem one_lt_perronRoot_laplaceRealMatrix_zero {P : Measure Ω} {α : ℝ}
    (hA1 : B.HasSubcriticalInstantOffspring P) (hA2 : B.IsMalthusianParameter P α)
    (h0 : (0 : ℂ) ∈ B.laplaceDomain P)
    (hIrr : (B.laplaceRealMatrix P 0).IsIrreducible) :
    1 < (B.laplaceRealMatrix P 0).perronRoot := by
  obtain ⟨hα_pos, hα_dom, hρ_α, _⟩ := (B.isMalthusianParameter_def P α).mp hA2
  have hle : ∀ i j : Fin p, B.laplaceRealMatrix P α i j ≤ B.laplaceRealMatrix P 0 i j :=
    B.laplaceRealMatrix_antitone h0 hα_pos.le
  obtain ⟨i₀, j₀, hi₀j₀⟩ := B.exists_pos_intensityMeasure_Ioi_of_A1_A2 hA1 hA2
  have hne : B.laplaceRealMatrix P α ≠ B.laplaceRealMatrix P 0 := by
    intro heq
    have hent := congrFun (congrFun heq i₀) j₀
    have hltα : B.laplaceIntensityENNReal P i₀ j₀ α < ⊤ := by
      simpa using B.mem_laplaceDomain_iff.mp hα_dom i₀ j₀
    have hlt0 : B.laplaceIntensityENNReal P i₀ j₀ 0 < ⊤ := by
      simpa using B.mem_laplaceDomain_iff.mp h0 i₀ j₀
    obtain ⟨hintα, heqα⟩ := B.laplaceIntensityENNReal_eq_integral hltα
    obtain ⟨hint0, heq0⟩ := B.laplaceIntensityENNReal_eq_integral hlt0
    rw [laplaceRealMatrix_apply, laplaceRealMatrix_apply, heqα, heq0] at hent
    have hdiff0 : ∫ x in Set.Ici (0 : ℝ), (Real.exp (-0 * x) - Real.exp (-α * x))
        ∂(B.intensityMeasure P i₀ j₀) = 0 := by
      rw [integral_sub hint0 hintα, ← hent, sub_self]
    exact hi₀j₀.ne' (B.intensityMeasure_Ioi_eq_zero_of_setIntegral_eq_zero (by fun_prop)
      (hint0.sub hintα)
      (fun x hx ↦ sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hα_pos.le) (Set.mem_Ici.mp hx))))
      (fun x hx ↦ sub_pos.mpr (Real.exp_lt_exp.mpr
        (mul_lt_mul_of_pos_right (neg_lt_neg hα_pos) (Set.mem_Ioi.mp hx)))) hdiff0)
  rw [← hρ_α]
  exact Matrix.perronRoot_lt_of_entrywise_le_of_isIrreducible
    (B.laplaceRealMatrix_nonneg P α) hle hne hIrr

/-! ### 2. Holomorphicity of `laplaceMatrix` and isolated zeros of `det (1 - laplaceMatrix)` -/

/-- Entrywise bridge between `B.laplaceMatrix P z i j` and Mathlib's `ProbabilityTheory.complexMGF`
on `(B.intensityMeasure P i j).restrict (Set.Ici 0)`. -/
theorem laplaceMatrix_apply_eq_complexMGF (P : Measure Ω) (z : ℂ) (i j : Fin p) :
    B.laplaceMatrix P z i j =
      ProbabilityTheory.complexMGF id ((B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ)))
        (-z) := by
  rw [laplaceMatrix_apply, ProbabilityTheory.complexMGF]; rfl

/-- If $z \in \mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$, then $-\mathrm{Re}(z)$ lies
in the interior of the `integrableExpSet` of each restricted intensity measure. -/
theorem neg_re_mem_interior_integrableExpSet {P : Measure Ω} {z : ℂ}
    (hz : z ∈ interior (B.laplaceDomain P)) (i j : Fin p) :
    (-z).re ∈ interior (ProbabilityTheory.integrableExpSet id
      ((B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ)))) := by
  obtain ⟨θ₀, hθ₀_lt, hθ₀_dom⟩ := B.mem_interior_laplaceDomain_iff.mp hz
  refine mem_interior.mpr ⟨Set.Iio (-θ₀), ?_, isOpen_Iio, by simpa using neg_lt_neg hθ₀_lt⟩
  intro t ht
  have hle : θ₀ ≤ -t := by linarith [mem_Iio.mp ht]
  have ht_dom : ((-t : ℝ) : ℂ) ∈ B.laplaceDomain P :=
    B.laplaceDomain_upward hθ₀_dom (by simpa using hle)
  have hlt : B.laplaceIntensityENNReal P i j (-t) < ⊤ := by
    simpa using B.mem_laplaceDomain_iff.mp ht_dom i j
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-(-t) * x))
      ((B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ))) :=
    (B.laplaceIntensityENNReal_eq_integral hlt).1
  simpa [ProbabilityTheory.integrableExpSet] using hint

/-- On $\mathcal{D}(\mathcal{L}\boldsymbol{\mu}) \cap \mathbb{R}$, the complex Laplace matrix
coincides with the embedded real Laplace matrix. -/
theorem laplaceMatrix_ofReal {P : Measure Ω} {θ : ℝ} (hθ : (θ : ℂ) ∈ B.laplaceDomain P) :
    B.laplaceMatrix P (θ : ℂ) = (B.laplaceRealMatrix P θ).map Complex.ofReal := by
  ext i j
  rw [laplaceMatrix_apply, Matrix.map_apply, laplaceRealMatrix_apply]
  have hlt : B.laplaceIntensityENNReal P i j θ < ⊤ := by
    simpa using B.mem_laplaceDomain_iff.mp hθ i j
  obtain ⟨hint, heq_int⟩ := B.laplaceIntensityENNReal_eq_integral hlt
  rw [heq_int]
  have heq : (fun x : ℝ ↦ Complex.exp (-(θ : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ Complex.ofRealCLM (Real.exp (-θ * x)) := by
    ext x; change _ = ((Real.exp (-θ * x) : ℝ) : ℂ)
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rw [heq]
  exact Complex.ofRealCLM.integral_comp_comm hint

/-- Every entry $w \mapsto \mathcal{L}\mu^{i, j}(w)$ is complex-analytic at any
$z \in \mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$. -/
theorem analyticAt_laplaceMatrix {P : Measure Ω} {z : ℂ}
    (hz : z ∈ interior (B.laplaceDomain P)) (i j : Fin p) :
    AnalyticAt ℂ (fun w ↦ B.laplaceMatrix P w i j) z := by
  have hfn : (fun w ↦ B.laplaceMatrix P w i j) =
      fun w ↦ ProbabilityTheory.complexMGF id
        ((B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ))) (-w) :=
    funext fun w ↦ B.laplaceMatrix_apply_eq_complexMGF P w i j
  rw [hfn]
  exact (ProbabilityTheory.analyticAt_complexMGF
    (B.neg_re_mem_interior_integrableExpSet hz i j)).comp analyticAt_id.neg

/-- Integrability of $(-s)^m e^{-z s}$ on $[0, \infty)$ against $\mu^{i, j}$ for
$z \in \mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$. -/
theorem integrableOn_neg_pow_mul_cexp_intensityMeasure {P : Measure Ω} {z : ℂ}
    (hz : z ∈ interior (B.laplaceDomain P)) (m : ℕ) (i j : Fin p) :
    IntegrableOn (fun s : ℝ ↦ (-s : ℂ) ^ m * Complex.exp (-z * (s : ℂ))) (Set.Ici (0 : ℝ))
      (B.intensityMeasure P i j) := by
  have hint := ProbabilityTheory.integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
    (B.neg_re_mem_interior_integrableExpSet hz i j) m
  refine (hint.const_mul ((-1 : ℂ) ^ m)).congr (Eventually.of_forall fun s ↦ ?_)
  dsimp only [id_eq]
  rw [← mul_assoc, ← mul_pow, neg_one_mul, ← Complex.ofReal_neg]

/-- Exact formula for the $m$-th complex derivative of $\mathcal{L}\mu^{i, j}$ on
$\mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$:
$\frac{\mathrm{d}^m}{\mathrm{d}w^m} \mathcal{L}\mu^{i, j}(z) =
\int_{[0, \infty)} (-s)^m e^{-z s}\,\mu^{i, j}(\mathrm{d}s)$. -/
theorem iteratedDeriv_laplaceMatrix_eq {P : Measure Ω} {z : ℂ}
    (hz : z ∈ interior (B.laplaceDomain P)) (m : ℕ) (i j : Fin p) :
    iteratedDeriv m (fun w ↦ B.laplaceMatrix P w i j) z =
      ∫ s in Set.Ici (0 : ℝ), (-s : ℂ) ^ m * Complex.exp (-z * (s : ℂ))
        ∂(B.intensityMeasure P i j) := by
  have hfn : (fun w ↦ B.laplaceMatrix P w i j) =
      fun w ↦ ProbabilityTheory.complexMGF id
        ((B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ))) (-w) :=
    funext fun w ↦ B.laplaceMatrix_apply_eq_complexMGF P w i j
  rw [hfn, iteratedDeriv_comp_neg, ProbabilityTheory.iteratedDeriv_complexMGF
    (B.neg_re_mem_interior_integrableExpSet hz i j)]
  simp only [id_eq, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← mul_pow, neg_one_mul, ← Complex.ofReal_neg]

/-- Under **(A2)**, $\det(\mathbf{I}_p - \mathcal{L}\boldsymbol{\mu}(z)) \ne 0$ on a punctured
neighborhood of every $\lambda \in \mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$
(Subsection 2.2, lines 531–536). -/
theorem eventually_det_one_sub_laplaceMatrix_ne_zero {P : Measure Ω} {α : ℝ}
    (hA2 : B.IsMalthusianParameter P α) {lam : ℂ}
    (hlam : lam ∈ interior (B.laplaceDomain P)) :
    ∀ᶠ z in 𝓝[≠] lam, (1 - B.laplaceMatrix P z).det ≠ 0 := by
  let f : ℂ → ℂ := fun z ↦ (1 - B.laplaceMatrix P z).det
  have hfan : AnalyticOnNhd ℂ f (interior (B.laplaceDomain P)) := fun w hw ↦
    analyticAt_matrix_det fun i j ↦ by
      have hfn : (fun z ↦ (1 - B.laplaceMatrix P z) i j) =
          fun z ↦ (1 : Matrix (Fin p) (Fin p) ℂ) i j - B.laplaceMatrix P z i j := by
        ext z; simp
      rw [hfn]; exact analyticAt_const.sub (B.analyticAt_laplaceMatrix hw i j)
  rcases (hfan lam hlam).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    obtain ⟨_, hα_dom, _, hρ_gt⟩ := (B.isMalthusianParameter_def P α).mp hA2
    let θ : ℝ := α + 1
    have hθ_int : (θ : ℂ) ∈ interior (B.laplaceDomain P) :=
      B.mem_interior_laplaceDomain_iff.mpr ⟨α, by simp [θ], hα_dom⟩
    have hdet_real : ((1 : Matrix (Fin p) (Fin p) ℝ) - B.laplaceRealMatrix P θ).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.isUnit_one_sub_of_perronRoot_lt_one (hρ_gt θ (by simp [θ])))).ne_zero
    have hdet_eq : f (θ : ℂ) =
        (((1 : Matrix (Fin p) (Fin p) ℝ) - B.laplaceRealMatrix P θ).det : ℂ) := by
      change (1 - B.laplaceMatrix P (θ : ℂ)).det = _
      rw [B.laplaceMatrix_ofReal (interior_subset hθ_int)]
      have hsub : (1 : Matrix (Fin p) (Fin p) ℂ) - (B.laplaceRealMatrix P θ).map Complex.ofReal =
          ((1 : Matrix (Fin p) (Fin p) ℝ) - B.laplaceRealMatrix P θ).map Complex.ofRealHom := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hsub, ← RingHom.mapMatrix_apply Complex.ofRealHom, ← RingHom.map_det Complex.ofRealHom]
      rfl
    have hf0 : f (θ : ℂ) = 0 := hfan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (B.isPreconnected_interior_laplaceDomain P) hlam hzero hθ_int
    rw [hdet_eq, Complex.ofReal_eq_zero] at hf0
    exact hdet_real hf0
  · exact hne

/-! ### 3. Intensity measure vs. offspring point process and block-Laplace identity -/

private lemma measurableSet_birthEvent (u : List ℕ) (i j : Fin p) (k : ℕ) :
    MeasurableSet {ω : Ω | B.birthDelay u i k ω < ⊤ ∧ B.childType u i k ω = j} :=
  ((B.measurable_birthDelay u i k) measurableSet_Iio).inter
    ((B.measurable_childType u i k) (measurableSet_singleton j))

private def pointProcessOfArray {p : ℕ} (arr : Fin p → ℕ → ℝ≥0∞ × Fin p) (i j : Fin p) :
    Measure ℝ :=
  Measure.sum fun k : ℕ ↦
    {k : ℕ | (arr i k).1 < ⊤ ∧ (arr i k).2 = j}.indicator
      (fun k ↦ Measure.dirac (arr i k).1.toReal) k

private lemma offspringPointProcess_eq_pointProcessOfArray (u : List ℕ) (i j : Fin p) (ω : Ω) :
    B.offspringPointProcess u i j ω = pointProcessOfArray (B.reproduction u ω) i j := by
  rw [offspringPointProcess_def, pointProcessOfArray]; simp only [reproduction_apply]

private lemma lintegral_pointProcessOfArray {p : ℕ} (arr : Fin p → ℕ → ℝ≥0∞ × Fin p)
    (i j : Fin p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, g s ∂(pointProcessOfArray arr i j) =
      ∑' k : ℕ, if (arr i k).1 < ⊤ ∧ (arr i k).2 = j then g (arr i k).1.toReal else 0 := by
  rw [pointProcessOfArray, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : (arr i k).1 < ⊤ ∧ (arr i k).2 = j
  · have hmem : k ∈ {k' : ℕ | (arr i k').1 < ⊤ ∧ (arr i k').2 = j} := hk
    rw [indicator_of_mem hmem, lintegral_dirac' _ hg]; simp only [hk, and_self, ↓reduceIte]
  · have hnot : k ∉ {k' : ℕ | (arr i k').1 < ⊤ ∧ (arr i k').2 = j} := hk
    rw [indicator_of_notMem hnot, lintegral_zero_measure]; simp only [hk, ↓reduceIte]

private lemma lintegral_offspringPointProcess_eq_tsum (u : List ℕ) (i j : Fin p) (ω : Ω)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, g s ∂(B.offspringPointProcess u i j ω) =
      ∑' k : ℕ, if B.birthDelay u i k ω < ⊤ ∧ B.childType u i k ω = j
        then g (B.birthDelay u i k ω).toReal else 0 := by
  rw [B.offspringPointProcess_eq_pointProcessOfArray, lintegral_pointProcessOfArray _ _ _ hg]
  simp only [reproduction_apply]

private lemma measurableSet_arrEvent {p : ℕ} (i j : Fin p) (k : ℕ) :
    MeasurableSet {arr : Fin p → ℕ → ℝ≥0∞ × Fin p | (arr i k).1 < ⊤ ∧ (arr i k).2 = j} := by
  have h1 : Measurable (fun arr : Fin p → ℕ → ℝ≥0∞ × Fin p ↦ (arr i k).1) :=
    measurable_fst.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))
  have h2 : Measurable (fun arr : Fin p → ℕ → ℝ≥0∞ × Fin p ↦ (arr i k).2) :=
    measurable_snd.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))
  exact (h1 measurableSet_Iio).inter (h2 (measurableSet_singleton j))

private lemma measurable_lintegral_pointProcessOfArray {p : ℕ} (i j : Fin p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun arr : Fin p → ℕ → ℝ≥0∞ × Fin p ↦
      ∫⁻ s, g s ∂(pointProcessOfArray arr i j)) := by
  have hfn : (fun arr : Fin p → ℕ → ℝ≥0∞ × Fin p ↦
      ∫⁻ s, g s ∂(pointProcessOfArray arr i j)) = fun arr ↦ ∑' k : ℕ,
        if (arr i k).1 < ⊤ ∧ (arr i k).2 = j then g (arr i k).1.toReal else 0 :=
    funext fun arr ↦ lintegral_pointProcessOfArray arr i j hg
  rw [hfn]
  refine Measurable.tsum fun k ↦ ?_
  have h1 : Measurable (fun arr : Fin p → ℕ → ℝ≥0∞ × Fin p ↦ (arr i k).1) :=
    measurable_fst.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))
  exact Measurable.ite (measurableSet_arrEvent i j k)
    (hg.comp (ENNReal.measurable_toReal.comp h1)) measurable_const

/-- Expectation identity for `lintegral` against $\mu^{i, j} = \mathbf{E}[\xi_\varnothing^{i, j}]$
without requiring i.i.d. across other nodes. -/
theorem lintegral_intensityMeasure_eq_nil (P : Measure Ω) (i j : Fin p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, g s ∂(B.intensityMeasure P i j) =
      ∫⁻ ω, (∫⁻ s, g s ∂(B.offspringPointProcess [] i j ω)) ∂P := by
  rw [intensityMeasure_def, lintegral_sum_measure]
  have hterm : ∀ k : ℕ,
      ∫⁻ s, g s ∂((P.restrict {ω : Ω | B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j}).map
        (fun ω ↦ (B.birthDelay [] i k ω).toReal)) =
      ∫⁻ ω, (if B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j
        then g (B.birthDelay [] i k ω).toReal else 0) ∂P := fun k ↦ by
    have hm : Measurable (fun ω ↦ (B.birthDelay [] i k ω).toReal) :=
      ENNReal.measurable_toReal.comp (B.measurable_birthDelay [] i k)
    rw [lintegral_map hg hm, ← lintegral_indicator (B.measurableSet_birthEvent [] i j k)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j
    · have hmem : ω ∈ {ω' : Ω | B.birthDelay [] i k ω' < ⊤ ∧ B.childType [] i k ω' = j} := hω
      rw [indicator_of_mem hmem]; simp only [hω, and_self, ↓reduceIte]
    · have hnot : ω ∉ {ω' : Ω | B.birthDelay [] i k ω' < ⊤ ∧ B.childType [] i k ω' = j} := hω
      rw [indicator_of_notMem hnot]; simp only [hω, ↓reduceIte]
  simp_rw [hterm]
  rw [← lintegral_tsum]
  · exact lintegral_congr fun ω ↦ (B.lintegral_offspringPointProcess_eq_tsum [] i j ω hg).symm
  · intro k
    have hm := ENNReal.measurable_toReal.comp (B.measurable_birthDelay [] i k)
    exact (Measurable.ite (B.measurableSet_birthEvent [] i j k)
      (hg.comp hm) measurable_const).aemeasurable

/-- Expectation identity for `lintegral`: for any node $u \in \mathcal{I}$ and any measurable
$g : \mathbb{R} \to [0, \infty]$,
$\int g\,\mathrm{d}\mu^{i, j} = \mathbf{E}[\int g\,\mathrm{d}\xi_u^{i, j}]$. -/
theorem lintegral_intensityMeasure_eq {P : Measure Ω} (hLaw : B.IsIIDBranchingLaw P)
    (u : List ℕ) (i j : Fin p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, g s ∂(B.intensityMeasure P i j) =
      ∫⁻ ω, (∫⁻ s, g s ∂(B.offspringPointProcess u i j ω)) ∂P := by
  rw [B.lintegral_intensityMeasure_eq_nil P i j hg]
  have hm := measurable_lintegral_pointProcessOfArray i j hg
  have hstep (v : List ℕ) :
      ∫⁻ ω, (∫⁻ s, g s ∂(B.offspringPointProcess v i j ω)) ∂P =
        ∫⁻ arr, (∫⁻ s, g s ∂(pointProcessOfArray arr i j))
          ∂(Measure.map (B.reproduction v) P) := by
    rw [lintegral_map hm (B.measurable_reproduction v)]
    exact lintegral_congr fun ω ↦ by rw [B.offspringPointProcess_eq_pointProcessOfArray]
  rw [hstep u, hstep [], hLaw.identDistrib u]

private lemma restrict_Ici_intensityMeasure (P : Measure Ω) (i j : Fin p) :
    (B.intensityMeasure P i j).restrict (Set.Ici (0 : ℝ)) = B.intensityMeasure P i j := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  simp only [ae_iff, Set.mem_Ici, not_le]
  exact B.intensityMeasure_Iio_zero P i j

private lemma restrict_Ici_offspringPointProcess (u : List ℕ) (i j : Fin p) (ω : Ω) :
    (B.offspringPointProcess u i j ω).restrict (Set.Ici (0 : ℝ)) =
      B.offspringPointProcess u i j ω := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  simp only [ae_iff, Set.mem_Ici, not_le]
  exact B.offspringPointProcess_Iio_zero u i j ω

/-- Bochner expectation identity (for any `StronglyMeasurable f`):
integrability on $\mu^{i, j}$ transfers to integrability of
$\omega \mapsto \int_{[0, \infty)} f\,\mathrm{d}\xi_u^{i, j}(\omega)$ with equal integrals. -/
theorem integral_intensityMeasure_eq_of_stronglyMeasurable {P : Measure Ω}
    (hLaw : B.IsIIDBranchingLaw P) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (u : List ℕ) (i j : Fin p) {f : ℝ → E} (hf : StronglyMeasurable f)
    (hfin : ∫⁻ s in Set.Ici (0 : ℝ), ‖f s‖₊ ∂(B.intensityMeasure P i j) < ⊤) :
    IntegrableOn f (Set.Ici (0 : ℝ)) (B.intensityMeasure P i j) ∧
      Integrable (fun ω ↦ ∫ s in Set.Ici (0 : ℝ), f s ∂(B.offspringPointProcess u i j ω)) P ∧
      ∫ s in Set.Ici (0 : ℝ), f s ∂(B.intensityMeasure P i j) =
        ∫ ω, (∫ s in Set.Ici (0 : ℝ), f s ∂(B.offspringPointProcess u i j ω)) ∂P := by
  have hμ_eq := B.restrict_Ici_intensityMeasure P i j
  have hfin' : ∫⁻ s, ‖f s‖ₑ ∂(B.intensityMeasure P i j) < ⊤ := by
    simpa [hμ_eq, eNorm_eq_nnNorm] using hfin
  have hint_μ : IntegrableOn f (Set.Ici (0 : ℝ)) (B.intensityMeasure P i j) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, hμ_eq] using hfin'
  let g_arr : ℕ → (Fin p → ℕ → ℝ≥0∞ × Fin p) → E := fun k arr ↦
    if (arr i k).1 < ⊤ ∧ (arr i k).2 = j then f (arr i k).1.toReal else 0
  have hg_arr_sm (k : ℕ) : StronglyMeasurable (g_arr k) := by
    have h1 : Measurable (fun arr : Fin p → ℕ → ℝ≥0∞ × Fin p ↦ (arr i k).1) :=
      measurable_fst.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))
    exact (hf.comp_measurable (ENNReal.measurable_toReal.comp h1)).ite
      (measurableSet_arrEvent i j k) stronglyMeasurable_const
  let g : List ℕ → ℕ → Ω → E := fun v k ω ↦ g_arr k (B.reproduction v ω)
  have hg_sm (v : List ℕ) (k : ℕ) : StronglyMeasurable (g v k) :=
    (hg_arr_sm k).comp_measurable (B.measurable_reproduction v)
  have henorm_f : Measurable (fun s : ℝ ↦ ‖f s‖ₑ) := hf.eNorm
  have hton_v (v : List ℕ) :
      (∑' k : ℕ, ∫⁻ ω, ‖g v k ω‖ₑ ∂P) = ∫⁻ s, ‖f s‖ₑ ∂(B.intensityMeasure P i j) := by
    rw [← lintegral_tsum (fun k ↦ (hg_sm v k).eNorm.aemeasurable)]
    have hcon : (fun ω ↦ ∑' k : ℕ, ‖g v k ω‖ₑ) =
        fun ω ↦ ∫⁻ s, ‖f s‖ₑ ∂(B.offspringPointProcess v i j ω) := by
      ext ω; rw [B.lintegral_offspringPointProcess_eq_tsum v i j ω henorm_f]
      refine tsum_congr fun k ↦ ?_
      dsimp only [g, g_arr]; simp only [reproduction_apply]; split_ifs <;> simp
    rw [hcon, ← B.lintegral_intensityMeasure_eq hLaw v i j henorm_f]
  have hω_lt_top : ∀ᵐ ω ∂P, ∫⁻ s, ‖f s‖ₑ ∂(B.offspringPointProcess u i j ω) < ⊤ := by
    refine ae_lt_top ?_ ?_
    · have hfn : (fun ω ↦ ∫⁻ s, ‖f s‖ₑ ∂(B.offspringPointProcess u i j ω)) =
          fun ω ↦ (∫⁻ s, ‖f s‖ₑ ∂(pointProcessOfArray (B.reproduction u ω) i j)) :=
        funext fun ω ↦ by rw [B.offspringPointProcess_eq_pointProcessOfArray]
      rw [hfn]
      exact (measurable_lintegral_pointProcessOfArray i j henorm_f).comp
        (B.measurable_reproduction u)
    · rw [← B.lintegral_intensityMeasure_eq hLaw u i j henorm_f]; exact hfin'.ne
  have hω_ae_eq : (fun ω ↦ ∫ s in Set.Ici (0 : ℝ), f s ∂(B.offspringPointProcess u i j ω)) =ᵐ[P]
      fun ω ↦ ∑' k : ℕ, g u k ω := by
    filter_upwards [hω_lt_top] with ω hω
    rw [B.restrict_Ici_offspringPointProcess, offspringPointProcess_def, integral_sum_measure]
    · refine tsum_congr fun k ↦ ?_
      by_cases hk : B.birthDelay u i k ω < ⊤ ∧ B.childType u i k ω = j
      · have hmem : k ∈ {k' : ℕ | B.birthDelay u i k' ω < ⊤ ∧ B.childType u i k' ω = j} := hk
        rw [indicator_of_mem hmem, integral_dirac' _ _ hf]
        simp only [g, g_arr, reproduction_apply, hk, and_self, ↓reduceIte]
      · have hnot : k ∉ {k' : ℕ | B.birthDelay u i k' ω < ⊤ ∧ B.childType u i k' ω = j} := hk
        rw [indicator_of_notMem hnot, integral_zero_measure]
        simp only [g, g_arr, reproduction_apply, hk, ↓reduceIte]
    · rw [← offspringPointProcess_def]; exact ⟨hf.aestronglyMeasurable, hω⟩
  have hω_sm : AEStronglyMeasurable
      (fun ω ↦ ∫ s in Set.Ici (0 : ℝ), f s ∂(B.offspringPointProcess u i j ω)) P :=
    (AEStronglyMeasurable.tsum fun k ↦ (hg_sm u k).aestronglyMeasurable).congr hω_ae_eq.symm
  have hint_P : Integrable
      (fun ω ↦ ∫ s in Set.Ici (0 : ℝ), f s ∂(B.offspringPointProcess u i j ω)) P := by
    refine ⟨hω_sm, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ ω, ‖∫ s in Set.Ici (0 : ℝ), f s ∂(B.offspringPointProcess u i j ω)‖ₑ ∂P
        ≤ ∫⁻ ω, ∫⁻ s, ‖f s‖ₑ ∂(B.offspringPointProcess u i j ω) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rw [B.restrict_Ici_offspringPointProcess]; exact eNorm_integral_le_lintegral_eNorm f
      _ = ∫⁻ s, ‖f s‖ₑ ∂(B.intensityMeasure P i j) :=
          (B.lintegral_intensityMeasure_eq hLaw u i j henorm_f).symm
      _ < ⊤ := hfin'
  have heq_int : ∫ s in Set.Ici (0 : ℝ), f s ∂(B.intensityMeasure P i j) =
      ∫ ω, (∫ s in Set.Ici (0 : ℝ), f s ∂(B.offspringPointProcess u i j ω)) ∂P := by
    have hint_full : Integrable f (B.intensityMeasure P i j) := by rw [← hμ_eq]; exact hint_μ
    rw [hμ_eq]
    have h1 : ∫ s, f s ∂(B.intensityMeasure P i j) = ∑' k : ℕ, ∫ ω, g [] k ω ∂P := by
      rw [intensityMeasure_def,
        integral_sum_measure (by rw [← intensityMeasure_def]; exact hint_full)]
      refine tsum_congr fun k ↦ ?_
      have hm : Measurable (fun ω ↦ (B.birthDelay [] i k ω).toReal) :=
        ENNReal.measurable_toReal.comp (B.measurable_birthDelay [] i k)
      rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,
        ← integral_indicator (B.measurableSet_birthEvent [] i j k)]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [g, g_arr, reproduction_apply]
      by_cases hk : B.birthDelay [] i k ω < ⊤ ∧ B.childType [] i k ω = j
      · have hmem : ω ∈ {ω' : Ω | B.birthDelay [] i k ω' < ⊤ ∧ B.childType [] i k ω' = j} := hk
        rw [indicator_of_mem hmem]; simp only [hk, and_self, ↓reduceIte]
      · have hnot : ω ∉ {ω' : Ω | B.birthDelay [] i k ω' < ⊤ ∧ B.childType [] i k ω' = j} := hk
        rw [indicator_of_notMem hnot]; simp only [hk, ↓reduceIte]
    have h2 : ∀ k : ℕ, ∫ ω, g [] k ω ∂P = ∫ ω, g u k ω ∂P := fun k ↦ by
      have h_nil : ∫ ω, g [] k ω ∂P = ∫ arr, g_arr k arr ∂(Measure.map (B.reproduction []) P) :=
        (integral_map (B.measurable_reproduction []).aemeasurable
          (hg_arr_sm k).aestronglyMeasurable).symm
      have h_u : ∫ ω, g u k ω ∂P = ∫ arr, g_arr k arr ∂(Measure.map (B.reproduction u) P) :=
        (integral_map (B.measurable_reproduction u).aemeasurable
          (hg_arr_sm k).aestronglyMeasurable).symm
      rw [h_nil, h_u, hLaw.identDistrib u]
    have h3 : ∑' k : ℕ, ∫ ω, g u k ω ∂P = ∫ ω, (∑' k : ℕ, g u k ω) ∂P := by
      refine (integral_tsum (fun k ↦ (hg_sm u k).aestronglyMeasurable) ?_).symm
      rw [hton_v u]; exact hfin'.ne
    rw [h1]; simp_rw [h2]; rw [h3]
    exact integral_congr_ae hω_ae_eq.symm
  exact ⟨hint_μ, hint_P, heq_int⟩

/-- Bochner expectation identity (Subsection 2.2): if $f : \mathbb{R} \to E$ is measurable and
$\int_{[0, \infty)} \|f(s)\|\,\mu^{i, j}(\mathrm{d}s) < \infty$, then $f$ is integrable on
$[0, \infty)$ under $\mu^{i, j}$, $\omega \mapsto \int_{[0, \infty)} f(s)\,
\xi_u^{i, j}(\omega, \mathrm{d}s)$ is $P$-integrable, and
$\int_{[0, \infty)} f\,\mathrm{d}\mu^{i, j} = \mathbf{E}[\int_{[0, \infty)} f\,
\mathrm{d}\xi_u^{i, j}]$. -/
theorem integral_intensityMeasure_eq {P : Measure Ω} (hLaw : B.IsIIDBranchingLaw P)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (u : List ℕ) (i j : Fin p) {f : ℝ → E} (hf : Measurable f)
    (hfin : ∫⁻ s in Set.Ici (0 : ℝ), ‖f s‖₊ ∂(B.intensityMeasure P i j) < ⊤) :
    IntegrableOn f (Set.Ici (0 : ℝ)) (B.intensityMeasure P i j) ∧
      Integrable (fun ω ↦ ∫ s in Set.Ici (0 : ℝ), f s ∂(B.offspringPointProcess u i j ω)) P ∧
      ∫ s in Set.Ici (0 : ℝ), f s ∂(B.intensityMeasure P i j) =
        ∫ ω, (∫ s in Set.Ici (0 : ℝ), f s ∂(B.offspringPointProcess u i j ω)) ∂P :=
  B.integral_intensityMeasure_eq_of_stronglyMeasurable hLaw u i j hf.stronglyMeasurable hfin

/-- Entrywise representation of the block-Toeplitz derivative matrix `blockLaplaceMatrix k D`
at $z \in \mathrm{int}\,\mathcal{D}(\mathcal{L}\boldsymbol{\mu})$ as
$\int_{[0, \infty)} \exp(z, -s)_{l, m}\,\mu^{i, j}(\mathrm{d}s)$ (Equation (2.8)). -/
theorem blockLaplaceMatrix_laplaceMatrix_apply {P : Measure Ω} (k : ℕ) {z : ℂ}
    (hz : z ∈ interior (B.laplaceDomain P)) (l m : Fin k) (i j : Fin p) :
    let D : ℕ → Matrix (Fin p) (Fin p) ℂ := fun r ↦
      (r.factorial : ℂ)⁻¹ • Matrix.of fun a b ↦ iteratedDeriv r (fun w ↦ B.laplaceMatrix P w a b) z
    blockLaplaceMatrix k D (l, i) (m, j) =
      ∫ s in Set.Ici (0 : ℝ), expMatrix k z (-s) l m ∂(B.intensityMeasure P i j) := by
  intro D
  rw [blockLaplaceMatrix_apply]
  by_cases hlm : (l : ℕ) ≤ (m : ℕ)
  · simp only [hlm, ↓reduceIte]
    let d : ℕ := (m : ℕ) - (l : ℕ)
    change (d.factorial : ℂ)⁻¹ * iteratedDeriv d (fun w ↦ B.laplaceMatrix P w i j) z = _
    rw [B.iteratedDeriv_laplaceMatrix_eq hz d i j, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [expMatrix_apply_of_le (k := k) z (-s) hlm]
    simp only [Complex.ofReal_neg, mul_neg, neg_mul, d]; ring
  · simp only [hlm, ↓reduceIte]
    have hgt : (m : ℕ) < (l : ℕ) := not_le.mp hlm
    have hzero : (fun s : ℝ ↦ expMatrix k z (-s) l m) = 0 :=
      funext fun s ↦ expMatrix_apply_of_gt z (-s) hgt
    rw [hzero]; simp

/-! ### 4. Remark 2.2: Primitive Perron–Frobenius simple pole and rank-one projection -/

/-- **Remark 2.2** (`arXiv:2507.21887v1`, lines 709–778):
under `[NeZero p]`, **(A1)**, **(A2)** with $\alpha \in \mathrm{int}\,\mathcal{D}(\mathcal{L}
\boldsymbol{\mu})$, and primitivity of $\mathcal{L}\boldsymbol{\mu}(\alpha)$, $\alpha$ is a
simple root of $\det(\mathbf{I}_p - \mathcal{L}\boldsymbol{\mu}(z)) = 0$ (pole order
$\mathtt{k}_\alpha = 1$), and $A_{\alpha, 1} = a\,\mathbf{v}\mathbf{w}$ for a scalar
$a \in \mathbb{R}$ and the normalized positive right/left Perron eigenvectors
$\mathbf{v}, \mathbf{w}$ of $\mathcal{L}\boldsymbol{\mu}(\alpha)$. -/
theorem remark_2_2_primitive_pole [NeZero p] {P : Measure Ω} {α : ℝ}
    (hA1 : B.HasSubcriticalInstantOffspring P) (hA2 : B.IsMalthusianParameter P α)
    (hdom : (α : ℂ) ∈ interior (B.laplaceDomain P))
    (hPrim : (B.laplaceRealMatrix P α).IsPrimitive) :
    (1 - B.laplaceMatrix P (α : ℂ)).det = 0 ∧
      deriv (fun z ↦ (1 - B.laplaceMatrix P z).det) (α : ℂ) ≠ 0 ∧
      resolventPoleOrder (B.laplaceMatrix P) (α : ℂ) = 1 ∧
      ∃ (v w : Fin p → ℝ) (a : ℝ),
        (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧ w ⬝ᵥ v = 1 ∧
        B.laplaceRealMatrix P α *ᵥ v = v ∧ w ᵥ* B.laplaceRealMatrix P α = w ∧
        ∀ hk : 0 < resolventPoleOrder (B.laplaceMatrix P) (α : ℂ),
          resolventPoleMatrices (B.laplaceMatrix P) (α : ℂ) ⟨0, hk⟩ =
            (a : ℂ) • (Matrix.vecMulVec v w).map Complex.ofReal := by
  let M : Matrix (Fin p) (Fin p) ℝ := B.laplaceRealMatrix P α
  let L : ℂ → Matrix (Fin p) (Fin p) ℂ := B.laplaceMatrix P
  obtain ⟨_, hα_dom, hρ, _⟩ := (B.isMalthusianParameter_def P α).mp hA2
  have hIrr : M.IsIrreducible :=
    (Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hPrim).1
  obtain ⟨v, w, _, hv_pos, hw_pos, _, hMv, hwM, _⟩ :=
    Matrix.exists_perronProjection_of_isPrimitive hPrim
  rw [hρ, one_smul] at hMv hwM
  have hMv1 : M *ᵥ v = (1 : ℝ) • v := by simpa using hMv
  have hv_ne : v ≠ 0 := fun hv0 ↦ (hv_pos 0).ne' (congrFun hv0 0)
  have hw_ne : w ≠ 0 := fun hw0 ↦ (hw_pos 0).ne' (congrFun hw0 0)
  let A : Matrix (Fin p) (Fin p) ℝ := (1 : Matrix (Fin p) (Fin p) ℝ) - M
  have hAv : A *ᵥ v = 0 := by rw [sub_mulVec, one_mulVec, hMv, sub_self]
  have hA_det0 : A.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hAv⟩
  have hL_map : L (α : ℂ) = M.map Complex.ofReal := B.laplaceMatrix_ofReal hα_dom
  have h1L_map : (1 : Matrix (Fin p) (Fin p) ℂ) - L (α : ℂ) = A.map Complex.ofRealHom := by
    rw [hL_map]; ext i j; by_cases hij : i = j <;> simp [A, hij]
  have hdet0 : (1 - L (α : ℂ)).det = 0 := by
    rw [h1L_map, ← RingHom.mapMatrix_apply Complex.ofRealHom,
      ← RingHom.map_det Complex.ofRealHom, hA_det0, map_zero]
  have hker_eq : LinearMap.ker A.mulVecLin = ℝ ∙ v := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at hx
      have hx1 : M *ᵥ x = (1 : ℝ) • x := by simpa using hx.symm
      obtain ⟨c, hc⟩ := hIrr.exists_eq_smul_of_mulVec_eq_smul hv_pos hMv1 hx1
      rw [hc]; exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
    · refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hAv
  have hbal := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hker_eq,
    finrank_span_singleton hv_ne] at hbal
  have hrank : A.rank + 1 = Fintype.card (Fin p) := by simpa using hbal
  obtain ⟨u₁, v₁, hu₁_ne, hv₁_ne, hAu₁, hATv₁, hadj⟩ :=
    Matrix.exists_adjugate_eq_vecMulVec_of_rank_add_one_eq_card hrank
  have hu₁_eig : M *ᵥ u₁ = (1 : ℝ) • u₁ := by
    rw [one_smul]; rw [sub_mulVec, one_mulVec, sub_eq_zero] at hAu₁; exact hAu₁.symm
  obtain ⟨c₁, hc₁⟩ := hIrr.exists_eq_smul_of_mulVec_eq_smul hv_pos hMv1 hu₁_eig
  have hc₁_ne : c₁ ≠ 0 := by rintro rfl; rw [zero_smul] at hc₁; exact hu₁_ne hc₁
  have hw_T : Mᵀ *ᵥ w = (1 : ℝ) • w := by rw [one_smul, mulVec_transpose]; exact hwM
  have hv₁_eig : Mᵀ *ᵥ v₁ = (1 : ℝ) • v₁ := by
    rw [one_smul]; rw [transpose_sub, transpose_one, sub_mulVec, one_mulVec, sub_eq_zero] at hATv₁
    exact hATv₁.symm
  obtain ⟨c₂, hc₂⟩ := hIrr.transpose.exists_eq_smul_of_mulVec_eq_smul hw_pos hw_T hv₁_eig
  have hc₂_ne : c₂ ≠ 0 := by rintro rfl; rw [zero_smul] at hc₂; exact hv₁_ne hc₂
  let c : ℝ := c₁ * c₂
  have hc_ne : c ≠ 0 := mul_ne_zero hc₁_ne hc₂_ne
  have hadj_vw : A.adjugate = c • Matrix.vecMulVec v w := by
    rw [hadj, hc₁, hc₂, smul_vecMulVec, vecMulVec_smul, smul_smul]
  have h1L_adj : (1 - L (α : ℂ)).adjugate =
      (c : ℂ) • (Matrix.vecMulVec v w).map Complex.ofReal := by
    rw [h1L_map, ← RingHom.mapMatrix_apply Complex.ofRealHom,
      ← RingHom.map_adjugate Complex.ofRealHom, RingHom.mapMatrix_apply, hadj_vw]
    ext i j; simp
  have hL_an : ∀ i j : Fin p, AnalyticAt ℂ (fun z ↦ L z i j) (α : ℂ) :=
    B.analyticAt_laplaceMatrix hdom
  have hderiv_eq : deriv (fun z ↦ (1 - L z).det) (α : ℂ) =
      -Matrix.trace ((1 - L (α : ℂ)).adjugate *
        Matrix.of fun i j ↦ deriv (fun z ↦ L z i j) (α : ℂ)) :=
    (deriv_det_one_sub_eq fun i j ↦ (hL_an i j).differentiableAt).deriv
  let d : Fin p → Fin p → ℝ := fun i j ↦
    ∫ s in Set.Ici (0 : ℝ), s * Real.exp (-α * s) ∂(B.intensityMeasure P i j)
  have hfun_d (s : ℝ) : (-s : ℂ) ^ 1 * Complex.exp (-(α : ℂ) * (s : ℂ)) =
      -((s * Real.exp (-α * s) : ℝ) : ℂ) := by
    rw [pow_one, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, neg_mul]
  have hint_r (i j : Fin p) : IntegrableOn (fun s : ℝ ↦ s * Real.exp (-α * s))
      (Set.Ici (0 : ℝ)) (B.intensityMeasure P i j) := by
    have hint_c := B.integrableOn_neg_pow_mul_cexp_intensityMeasure hdom 1 i j
    have hint_c' : IntegrableOn (fun s : ℝ ↦ -((s * Real.exp (-α * s) : ℝ) : ℂ))
        (Set.Ici (0 : ℝ)) (B.intensityMeasure P i j) :=
      hint_c.congr_fun (fun s _ ↦ by dsimp only; exact hfun_d s) measurableSet_Ici
    have hre : (fun s : ℝ ↦ s * Real.exp (-α * s)) =
        fun s ↦ -((-((s * Real.exp (-α * s) : ℝ) : ℂ)).re) := by
      ext s; simp only [Complex.neg_re, Complex.ofReal_re, neg_neg]
    rw [hre]; exact (Complex.reCLM.integrable_comp hint_c').neg
  have hd_eq (i j : Fin p) : deriv (fun z ↦ L z i j) (α : ℂ) = -((d i j : ℝ) : ℂ) := by
    rw [← iteratedDeriv_one, B.iteratedDeriv_laplaceMatrix_eq hdom 1 i j]
    have hcon : (fun s : ℝ ↦ (-s : ℂ) ^ 1 * Complex.exp (-(α : ℂ) * (s : ℂ))) =
        fun s : ℝ ↦ -Complex.ofRealCLM (s * Real.exp (-α * s)) := funext hfun_d
    rw [hcon, integral_neg, Complex.ofRealCLM.integral_comp_comm (hint_r i j)]; rfl
  have hd_nonneg (i j : Fin p) : 0 ≤ d i j := setIntegral_nonneg measurableSet_Ici fun s hs ↦
    mul_nonneg (Set.mem_Ici.mp hs) (Real.exp_pos _).le
  obtain ⟨i₀, j₀, hi₀j₀⟩ := B.exists_pos_intensityMeasure_Ioi_of_A1_A2 hA1 hA2
  have hd_pos : 0 < d i₀ j₀ := lt_of_le_of_ne (hd_nonneg i₀ j₀) fun h0 ↦ hi₀j₀.ne'
    (B.intensityMeasure_Ioi_eq_zero_of_setIntegral_eq_zero (by fun_prop) (hint_r i₀ j₀)
      (fun s hs ↦ mul_nonneg (Set.mem_Ici.mp hs) (Real.exp_pos _).le)
      (fun s hs ↦ mul_pos (Set.mem_Ioi.mp hs) (Real.exp_pos _)) h0.symm)
  have hderiv_ne : deriv (fun z ↦ (1 - L z).det) (α : ℂ) ≠ 0 := by
    rw [hderiv_eq, h1L_adj]
    have htrace :
        -Matrix.trace (((c : ℂ) • (Matrix.vecMulVec v w).map Complex.ofReal) *
          Matrix.of fun i j ↦ deriv (fun z ↦ L z i j) (α : ℂ)) =
        ((c * ∑ i : Fin p, ∑ j : Fin p, v i * w j * d j i : ℝ) : ℂ) := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply,
        vecMulVec_apply, hd_eq, mul_neg, sum_neg_distrib, neg_neg, Complex.ofReal_mul,
        Complex.ofReal_sum, Finset.mul_sum, mul_assoc]
    rw [htrace, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, not_or]
    refine ⟨hc_ne, ne_of_gt ?_⟩
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hv_pos i).le (hw_pos j).le) (hd_nonneg j i))
      ⟨j₀, Finset.mem_univ j₀, Finset.sum_pos' (fun j _ ↦
        mul_nonneg (mul_nonneg (hv_pos j₀).le (hw_pos j).le) (hd_nonneg j j₀))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (mul_pos (hv_pos j₀) (hw_pos i₀)) hd_pos⟩⟩
  obtain ⟨hdet_ne, hk1⟩ := resolventPoleOrder_eq_one_of_deriv_det_ne_zero hL_an hdet0 hderiv_ne
  obtain ⟨hk_pos, _, _, _, _, _, _, hstack, hright⟩ :=
    resolvent_pole_fixed_point_of_analytic hL_an hdet0 hdet_ne
  have hL_real : ∀ᶠ s : ℝ in 𝓝[≠] (α : ℂ).re, ∀ i j : Fin p, (L (s : ℂ) i j).im = 0 := by
    have hcont : ∀ᶠ s : ℝ in 𝓝 α, (s : ℂ) ∈ interior (B.laplaceDomain P) :=
      continuous_ofReal.continuousAt.tendsto.eventually (isOpen_interior.mem_nhds hdom)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (by simpa using hcont)] with s hs i j
    rw [show L (s : ℂ) = (B.laplaceRealMatrix P s).map Complex.ofReal from
      B.laplaceMatrix_ofReal (interior_subset hs)]
    simp
  let A₀ : Matrix (Fin p) (Fin p) ℂ := resolventPoleMatrices L (α : ℂ) ⟨0, hk_pos⟩
  have hD0 : (((0 : ℕ).factorial : ℂ)⁻¹) • Matrix.of
      (fun i j ↦ iteratedDeriv 0 (fun z ↦ L z i j) (α : ℂ)) = M.map Complex.ofReal := by
    ext i j; simp [hL_map]
  have hzero_m (m : Fin (resolventPoleOrder L (α : ℂ))) (hm : m ≠ ⟨0, hk_pos⟩) :
      ¬ ((⟨0, hk_pos⟩ : Fin (resolventPoleOrder L (α : ℂ))).val + (m : ℕ) <
          resolventPoleOrder L (α : ℂ)) := by
    have hm0 : (m : ℕ) ≠ 0 := fun h ↦ hm (Fin.ext h)
    dsimp; omega
  have hfixL : A₀ = M.map Complex.ofReal * A₀ := by
    refine ((stackPoleMatrices_fixed_point_iff _ (resolventPoleMatrices L (α : ℂ))).mp
      hstack ⟨0, hk_pos⟩).trans ?_
    rw [Finset.sum_eq_single (⟨0, hk_pos⟩ : Fin _)]
    · simp only [Nat.zero_add, hk_pos, ↓reduceDIte]; rw [hD0]
    · intro m _ hm; rw [dite_eq_right_iff.mpr fun h ↦ absurd h (hzero_m m hm)]
    · intro hm; exact (hm (mem_univ _)).elim
  have hfixR : A₀ = A₀ * M.map Complex.ofReal := by
    refine (hright ⟨0, hk_pos⟩).trans ?_
    rw [Finset.sum_eq_single (⟨0, hk_pos⟩ : Fin _)]
    · simp only [Nat.zero_add, hk_pos, ↓reduceDIte]; rw [hD0]
    · intro m _ hm; rw [dite_eq_right_iff.mpr fun h ↦ absurd h (hzero_m m hm)]
    · intro hm; exact (hm (mem_univ _)).elim
  obtain ⟨v', w', a', hv', hw', hwv', hMv', hwM', hA_eq⟩ :=
    perron_pole_eq_smul_vecMulVec_complex hPrim hρ A₀ hfixL hfixR
  have him0 := resolventPoleMatrices_im_eq_zero hL_an hdet0 hdet_ne (Complex.ofReal_im α) hL_real
    ⟨0, hk_pos⟩ 0 0
  have ha_im0 : a'.im = 0 := by
    have h00 := congrFun (congrFun hA_eq 0) 0
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, vecMulVec_apply] at h00
    have him := congrArg Complex.im h00
    rw [him0, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_right (mul_pos (hv' 0) (hw' 0)).ne'
  have ha_real : a' = ((a'.re : ℝ) : ℂ) := Complex.ext rfl ha_im0
  refine ⟨hdet0, hderiv_ne, hk1, v', w', a'.re, hv', hw', hwv', hMv', hwM', fun hk' ↦ ?_⟩
  rw [show (⟨0, hk'⟩ : Fin (resolventPoleOrder L (α : ℂ))) = ⟨0, hk_pos⟩ from Fin.ext rfl]
  change A₀ = ((a'.re : ℝ) : ℂ) • (Matrix.vecMulVec v' w').map Complex.ofReal
  rwa [← ha_real]

/-! ### 5. Many-to-one generation identity, non-explosion, and finite expected births -/

private lemma measurable_evalChild {p : ℕ} (k : ℕ) :
    Measurable (fun q : Fin p × (Fin p → ℕ → ℝ≥0∞ × Fin p) ↦ (q.2 q.1 k).2) :=
  measurable_from_prod_countable_right fun i ↦
    measurable_snd.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))

private lemma measurable_evalDelay {p : ℕ} (k : ℕ) :
    Measurable (fun q : Fin p × (Fin p → ℕ → ℝ≥0∞ × Fin p) ↦ (q.2 q.1 k).1) :=
  measurable_from_prod_countable_right fun i ↦
    measurable_fst.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))

private lemma measurable_reproduction_of_nodeFamily (M : Unit → MeasurableSpace Ω) (v : List ℕ)
    (hv : @Measurable Ω (Fin p ⊕ (Fin p → ℕ → ℝ≥0∞ × Fin p)) (M ()) inferInstance
      (B.nodeFamily (some v))) :
    @Measurable Ω (Fin p → ℕ → ℝ≥0∞ × Fin p) (M ()) inferInstance (B.reproduction v) := by
  let g : Fin p ⊕ (Fin p → ℕ → ℝ≥0∞ × Fin p) → (Fin p → ℕ → ℝ≥0∞ × Fin p) :=
    Sum.elim (fun _ i _ ↦ (0, i)) id
  have hg : Measurable g := measurable_const.sumElim measurable_id
  have hcomp : B.reproduction v = g ∘ B.nodeFamily (some v) := by
    funext ω i k; simp [g, nodeFamily_some]
  rw [hcomp]
  exact hg.comp hv

private lemma measurable_nodeType_birthTime_of_ancestors (M : Unit → MeasurableSpace Ω)
    (h0 : @Measurable Ω (Fin p ⊕ (Fin p → ℕ → ℝ≥0∞ × Fin p)) (M ()) inferInstance
      (B.nodeFamily none)) :
    ∀ w : List ℕ,
      (∀ v : List ℕ, v <+: w → v ≠ w →
        @Measurable Ω (Fin p ⊕ (Fin p → ℕ → ℝ≥0∞ × Fin p)) (M ()) inferInstance
          (B.nodeFamily (some v))) →
      @Measurable Ω (Fin p) (M ()) inferInstance (B.nodeType w) ∧
        @Measurable Ω ℝ≥0∞ (M ()) inferInstance (B.birthTime w) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _
    constructor
    · rw [show B.nodeType [] = B.ancestorType from funext B.nodeType_nil]
      rcases isEmpty_or_nonempty (Fin p) with _ | ⟨⟨i₀⟩⟩
      · intro s _; rw [Set.eq_empty_of_isEmpty s, Set.preimage_empty]
        exact @MeasurableSet.empty _ (M ())
      · let g₀ : Fin p ⊕ (Fin p → ℕ → ℝ≥0∞ × Fin p) → Fin p := Sum.elim id (fun _ ↦ i₀)
        have hg₀ : Measurable g₀ := measurable_id.sumElim measurable_const
        have hcomp : B.ancestorType = g₀ ∘ B.nodeFamily none := by
          ext ω; simp [g₀, nodeFamily_none]
        rw [hcomp]; exact hg₀.comp h0
    · rw [show B.birthTime [] = fun _ ↦ (0 : ℝ≥0∞) from funext B.birthTime_nil]
      exact @measurable_const _ _ _ (M ()) _
  | append_singleton v k ih =>
    intro hw
    have ihv := ih fun x hx1 hx2 ↦ hw x (hx1.trans (List.prefix_append v [k])) (fun hxe ↦ by
      have hlen := congrArg List.length hxe; have := hx1.length_le; simp at hlen; omega)
    have hrep := B.measurable_reproduction_of_nodeFamily M v
      (hw v (List.prefix_append v [k]) (fun h ↦ by simpa using congrArg List.length h))
    have hpair : @Measurable Ω (Fin p × (Fin p → ℕ → ℝ≥0∞ × Fin p)) (M ()) inferInstance
        (fun ω ↦ (B.nodeType v ω, B.reproduction v ω)) := ihv.1.prodMk hrep
    constructor
    · have hfn : B.nodeType (v ++ [k]) =
          (fun q : Fin p × (Fin p → ℕ → ℝ≥0∞ × Fin p) ↦ (q.2 q.1 k).2) ∘
            (fun ω ↦ (B.nodeType v ω, B.reproduction v ω)) := by ext ω; simp [nodeType_snoc]
      rw [hfn]; exact (measurable_evalChild k).comp hpair
    · have hfn : B.birthTime (v ++ [k]) = fun ω ↦ B.birthTime v ω +
          ((fun q : Fin p × (Fin p → ℕ → ℝ≥0∞ × Fin p) ↦ (q.2 q.1 k).1)
            (B.nodeType v ω, B.reproduction v ω)) := by
        ext ω; simp [birthTime_snoc, actualDelay_def]
      rw [hfn]; exact ihv.2.add ((measurable_evalDelay k).comp hpair)

/-- For every node $u \in \mathcal{I}$ under `IsIIDBranchingLaw`, the pair
$(S(u), \tau(u))$ is independent of the node's own reproduction array $\boldsymbol{\xi}_u$. -/
theorem indepFun_birthTime_nodeType_reproduction {P : Measure Ω}
    (hLaw : B.IsIIDBranchingLaw P) (u : List ℕ) :
    (fun ω ↦ (B.birthTime u ω, B.nodeType u ω)) ⟂ᵢ[P] B.reproduction u := by
  let m : Option (List ℕ) → MeasurableSpace Ω := fun o ↦
    MeasurableSpace.comap (B.nodeFamily o) inferInstance
  have hm_le : ∀ o : Option (List ℕ), m o ≤ inferInstanceAs (MeasurableSpace Ω) := fun o ↦
    measurable_iff_comap_le.mp (B.measurable_nodeFamily o)
  let S : Set (Option (List ℕ)) :=
    insert (none : Option (List ℕ)) (some '' {v : List ℕ | v <+: u ∧ v ≠ u})
  let T : Set (Option (List ℕ)) := {some u}
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_right]
    intro o ho hoS
    rw [Set.mem_singleton_iff.mp ho] at hoS
    rcases Set.mem_insert_iff.mp hoS with h | ⟨v, hv, hveq⟩
    · simp at h
    · exact hv.2 (Option.some.inj hveq)
  have hind : Indep (⨆ o ∈ S, m o) (⨆ o ∈ T, m o) P :=
    ProbabilityTheory.indep_iSup_of_disjoint hm_le hLaw.iIndepFun hdisj
  let M : Unit → MeasurableSpace Ω := fun _ ↦ ⨆ o ∈ S, m o
  have hnone : (none : Option (List ℕ)) ∈ S := Set.mem_insert _ _
  have h0 : @Measurable Ω (Fin p ⊕ (Fin p → ℕ → ℝ≥0∞ × Fin p)) (M ()) inferInstance
      (B.nodeFamily none) :=
    (measurable_iff_comap_le (m₁ := M ())).mpr
      (le_iSup_of_le (none : Option (List ℕ)) (le_iSup_of_le hnone le_rfl))
  have hw : ∀ v : List ℕ, v <+: u → v ≠ u →
      @Measurable Ω (Fin p ⊕ (Fin p → ℕ → ℝ≥0∞ × Fin p)) (M ()) inferInstance
        (B.nodeFamily (some v)) := fun v hv1 hv2 ↦
    (measurable_iff_comap_le (m₁ := M ())).mpr
      (le_iSup_of_le (some v)
        (le_iSup_of_le (Set.mem_insert_of_mem _ ⟨v, ⟨hv1, hv2⟩, rfl⟩) le_rfl))
  have hm_bt := B.measurable_nodeType_birthTime_of_ancestors M h0 u hw
  have hle_L : MeasurableSpace.comap (fun ω ↦ (B.birthTime u ω, B.nodeType u ω)) inferInstance ≤
      ⨆ o ∈ S, m o :=
    (measurable_iff_comap_le (m₁ := M ())).mp (hm_bt.2.prodMk hm_bt.1)
  have hle_R : MeasurableSpace.comap (B.reproduction u) inferInstance ≤ ⨆ o ∈ T, m o := by
    have h1 : @Measurable Ω (Fin p → ℕ → ℝ≥0∞ × Fin p) (m (some u)) inferInstance
        (B.reproduction u) :=
      B.measurable_reproduction_of_nodeFamily (fun _ ↦ m (some u)) u
        ((measurable_iff_comap_le (m₁ := m (some u))).mpr le_rfl)
    exact ((measurable_iff_comap_le (m₁ := m (some u))).mp h1).trans
      (le_iSup_of_le (some u) (le_iSup_of_le (Set.mem_singleton (some u)) le_rfl))
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hle_L) hle_R

private def genSuccEquiv (n : ℕ) :
    {w : List ℕ // w.length = n + 1} ≃ {u : List ℕ // u.length = n} × ℕ where
  toFun w := (⟨w.1.dropLast, by rw [List.length_dropLast, w.2]; rfl⟩,
    w.1.getLast (List.ne_nil_of_length_eq_add_one w.2))
  invFun q := ⟨q.1.1 ++ [q.2], by simp [q.1.2]⟩
  left_inv w := by ext1; exact List.dropLast_concat_getLast (List.ne_nil_of_length_eq_add_one w.2)
  right_inv q := by ext1 <;> simp

private lemma tsum_finset_sum_ennreal {α β : Type*} (s : Finset β) (f : α → β → ℝ≥0∞) :
    (∑' a : α, ∑ b ∈ s, f a b) = ∑ b ∈ s, ∑' a : α, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => simp_rw [Finset.sum_insert hb, tsum_add, ih]

private lemma measurableSet_nodeFamilyEvent (u : List ℕ) (i : Fin p) :
    MeasurableSet {ω' : Ω | u ∈ B.familyTree ω' ∧ B.nodeType u ω' = i} := by
  have hfa : {ω' : Ω | u ∈ B.familyTree ω' ∧ B.nodeType u ω' = i} =
      {ω' : Ω | B.birthTime u ω' < ⊤ ∧ B.nodeType u ω' = i} := by
    ext ω; simp [mem_familyTree_iff]
  rw [hfa]
  exact ((B.measurable_birthTime u) measurableSet_Iio).inter
    ((B.measurable_nodeType u) (measurableSet_singleton i))

private lemma measurableSet_birthLeEvent (u : List ℕ) (t : ℝ) :
    MeasurableSet {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t} := by
  have hfa : {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t} =
      {ω' : Ω | B.birthTime u ω' < ⊤ ∧ B.birthTime u ω' ≤ ENNReal.ofReal t} := by
    ext ω; simp [mem_familyTree_iff]
  rw [hfa]
  exact ((B.measurable_birthTime u) measurableSet_Iio).inter
    ((B.measurable_birthTime u) measurableSet_Iic)

private lemma measurable_expBirthDelay (u : List ℕ) (i j : Fin p) (k : ℕ) (θ : ℝ) :
    Measurable ({ω' : Ω | B.birthDelay u i k ω' < ⊤ ∧ B.childType u i k ω' = j}.indicator
      (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthDelay u i k ω').toReal)))) :=
  (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (ENNReal.measurable_toReal.comp
      (B.measurable_birthDelay u i k))))).indicator (B.measurableSet_birthEvent u i j k)

private lemma measurable_expBirthTime (u : List ℕ) (i : Fin p) (θ : ℝ) :
    Measurable ({ω' : Ω | u ∈ B.familyTree ω' ∧ B.nodeType u ω' = i}.indicator
      (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u ω').toReal)))) :=
  (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (ENNReal.measurable_toReal.comp
      (B.measurable_birthTime u))))).indicator (B.measurableSet_nodeFamilyEvent u i)

/-- **Many-to-one generation identity** (`arXiv:2507.21887v1`, Subsection 2.2, lines 498–500):
for every $n \in \mathbb{N}$, type $j \in [p]$, and $\theta \in \mathcal{D}(\mathcal{L}
\boldsymbol{\mu}) \cap \mathbb{R}$,
$\sum_{|u| = n} \mathbf{E}[\mathbf{1}_{\{u \in \mathcal{T},\, \tau(u) = j\}}
e^{-\theta S(u)}] = \sum_{i=1}^p P(\tau(\varnothing) = i)\,
(\mathcal{L}\boldsymbol{\mu}(\theta)^n)_{i, j}$. -/
theorem tsum_genSet_exp_eq_pow {P : Measure Ω} (hLaw : B.IsIIDBranchingLaw P) {θ : ℝ}
    (hθ : (θ : ℂ) ∈ B.laplaceDomain P) (n : ℕ) (j : Fin p) :
    ∑' (u : {u : List ℕ // u.length = n}),
        ∫⁻ ω, {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = j}.indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω ∂P =
      ∑ i : Fin p, P {ω | B.ancestorType ω = i} *
        ENNReal.ofReal (((B.laplaceRealMatrix P θ) ^ n) i j) := by
  induction n generalizing j with
  | zero =>
    let u0 : {u : List ℕ // u.length = 0} := ⟨[], rfl⟩
    have htsum : (∑' (u : {u : List ℕ // u.length = 0}),
        ∫⁻ ω, {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = j}.indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω ∂P) =
        ∫⁻ ω, {ω' | [] ∈ B.familyTree ω' ∧ B.nodeType [] ω' = j}.indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime [] ω').toReal))) ω ∂P :=
      tsum_eq_single u0 fun u hu ↦ absurd (Subtype.ext (List.length_eq_zero_iff.mp u.2)) hu
    have hL : (∫⁻ ω, {ω' | [] ∈ B.familyTree ω' ∧ B.nodeType [] ω' = j}.indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime [] ω').toReal))) ω ∂P) =
        P {ω | B.ancestorType ω = j} := by
      have hfn : {ω' | [] ∈ B.familyTree ω' ∧ B.nodeType [] ω' = j}.indicator
            (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime [] ω').toReal))) =
          (B.ancestorType ⁻¹' {j}).indicator 1 := by
        ext ω; simp [mem_familyTree_iff, ENNReal.zero_lt_top]; rfl
      rw [hfn, lintegral_indicator_one (B.measurable_ancestorType (measurableSet_singleton j))]
      rfl
    rw [htsum, hL, pow_zero]
    symm; rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact (hj (mem_univ j)).elim
  | succ n ih =>
    rw [← (genSuccEquiv n).symm.tsum_eq, tsum_prod']
    have hterm : ∀ (u : {u : List ℕ // u.length = n}) (k : ℕ),
        ∫⁻ ω, {ω' | ((genSuccEquiv n).symm (u, k)).1 ∈ B.familyTree ω' ∧
            B.nodeType ((genSuccEquiv n).symm (u, k)).1 ω' = j}.indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp
            (-θ * (B.birthTime ((genSuccEquiv n).symm (u, k)).1 ω').toReal))) ω ∂P =
        ∑ i : Fin p,
          (∫⁻ ω, {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = i}.indicator
            (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω ∂P) *
          (∫⁻ ω, {ω' | B.birthDelay u.1 i k ω' < ⊤ ∧ B.childType u.1 i k ω' = j}.indicator
            (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthDelay u.1 i k ω').toReal)))
            ω ∂P) := fun u k ↦ by
      have heq_sum :
          ({ω' | (u.1 ++ [k]) ∈ B.familyTree ω' ∧ B.nodeType (u.1 ++ [k]) ω' = j}.indicator
            (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime (u.1 ++ [k]) ω').toReal)))) =
          fun ω ↦ ∑ i : Fin p,
            ({ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = i}.indicator
              (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω) *
            ({ω' | B.birthDelay u.1 i k ω' < ⊤ ∧ B.childType u.1 i k ω' = j}.indicator
              (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthDelay u.1 i k ω').toReal))) ω) := by
        ext ω
        rw [Finset.sum_eq_single (B.nodeType u.1 ω)]
        · by_cases hmem : u.1 ∈ B.familyTree ω ∧
              B.birthDelay u.1 (B.nodeType u.1 ω) k ω < ⊤ ∧
              B.childType u.1 (B.nodeType u.1 ω) k ω = j
          · have hmemL : ω ∈ {ω' | (u.1 ++ [k]) ∈ B.familyTree ω' ∧
                B.nodeType (u.1 ++ [k]) ω' = j} := by
              refine ⟨?_, by rw [nodeType_snoc]; exact hmem.2.2⟩
              rw [mem_familyTree_iff, birthTime_snoc, actualDelay_def, ENNReal.add_lt_top]
              exact ⟨(mem_familyTree_iff B).mp hmem.1, hmem.2.1⟩
            have h1 : ω ∈ {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = B.nodeType u.1 ω} :=
              ⟨hmem.1, rfl⟩
            have h2 : ω ∈ {ω' | B.birthDelay u.1 (B.nodeType u.1 ω) k ω' < ⊤ ∧
                B.childType u.1 (B.nodeType u.1 ω) k ω' = j} := hmem.2
            rw [indicator_of_mem hmemL, indicator_of_mem h1, indicator_of_mem h2,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2
            rw [birthTime_snoc, actualDelay_def, ENNReal.toReal_add
              ((mem_familyTree_iff B).mp hmem.1).ne hmem.2.1.ne]
            ring
          · have hnotL : ω ∉ {ω' | (u.1 ++ [k]) ∈ B.familyTree ω' ∧
                B.nodeType (u.1 ++ [k]) ω' = j} := by
              rintro ⟨hfam, htyp⟩
              rw [mem_familyTree_iff, birthTime_snoc, actualDelay_def, ENNReal.add_lt_top] at hfam
              rw [nodeType_snoc] at htyp
              exact hmem ⟨(mem_familyTree_iff B).mpr hfam.1, hfam.2, htyp⟩
            rw [indicator_of_notMem hnotL]
            by_cases h1 : u.1 ∈ B.familyTree ω
            · have h2 : ω ∉ {ω' | B.birthDelay u.1 (B.nodeType u.1 ω) k ω' < ⊤ ∧
                  B.childType u.1 (B.nodeType u.1 ω) k ω' = j} := fun h ↦ hmem ⟨h1, h⟩
              rw [indicator_of_notMem h2, mul_zero]
            · have h1' : ω ∉ {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = B.nodeType u.1 ω} :=
                fun h ↦ h1 h.1
              rw [indicator_of_notMem h1', zero_mul]
        · intro i _ hi
          have h1 : ω ∉ {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = i} := fun h ↦ hi h.2.symm
          rw [indicator_of_notMem h1, zero_mul]
        · intro hmem; exact (hmem (mem_univ _)).elim
      change ∫⁻ ω, {ω' | (u.1 ++ [k]) ∈ B.familyTree ω' ∧
          B.nodeType (u.1 ++ [k]) ω' = j}.indicator
        (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime (u.1 ++ [k]) ω').toReal))) ω ∂P = _
      rw [heq_sum]
      dsimp only
      rw [lintegral_finsetSum]
      · refine sum_congr rfl fun i _ ↦ ?_
        let F1 : ℝ≥0∞ × Fin p → ℝ≥0∞ := fun q ↦
          if q.1 < ⊤ ∧ q.2 = i then ENNReal.ofReal (Real.exp (-θ * q.1.toReal)) else 0
        let F2 : (Fin p → ℕ → ℝ≥0∞ × Fin p) → ℝ≥0∞ := fun arr ↦
          if (arr i k).1 < ⊤ ∧ (arr i k).2 = j
          then ENNReal.ofReal (Real.exp (-θ * (arr i k).1.toReal)) else 0
        have hF1_meas : Measurable F1 := Measurable.ite
          ((measurable_fst measurableSet_Iio).inter (measurable_snd (measurableSet_singleton i)))
          (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
            (measurable_const.mul (ENNReal.measurable_toReal.comp measurable_fst))))
          measurable_const
        have hF2_meas : Measurable F2 := by
          have h1 : Measurable (fun arr : Fin p → ℕ → ℝ≥0∞ × Fin p ↦ (arr i k).1) :=
            measurable_fst.comp ((measurable_pi_apply k).comp (measurable_pi_apply i))
          exact Measurable.ite (measurableSet_arrEvent i j k)
            (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
              (measurable_const.mul (ENNReal.measurable_toReal.comp h1)))) measurable_const
        have hind := (B.indepFun_birthTime_nodeType_reproduction hLaw u.1).comp hF1_meas hF2_meas
        have hm1 : Measurable (fun ω ↦ F1 (B.birthTime u.1 ω, B.nodeType u.1 ω)) :=
          hF1_meas.comp ((B.measurable_birthTime u.1).prodMk (B.measurable_nodeType u.1))
        have hm2 : Measurable (fun ω ↦ F2 (B.reproduction u.1 ω)) :=
          hF2_meas.comp (B.measurable_reproduction u.1)
        have hL_eq : (fun ω ↦ F1 (B.birthTime u.1 ω, B.nodeType u.1 ω)) =
            {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = i}.indicator
              (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) := by
          ext ω; simp [F1, Set.indicator_apply, mem_familyTree_iff]
        have hR_eq : (fun ω ↦ F2 (B.reproduction u.1 ω)) =
            {ω' | B.birthDelay u.1 i k ω' < ⊤ ∧ B.childType u.1 i k ω' = j}.indicator
              (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthDelay u.1 i k ω').toReal))) := by
          ext ω; simp [F2, Set.indicator_apply]
        rw [← hL_eq, ← hR_eq]
        exact ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm1 hm2 hind
      · exact fun i _ ↦ (B.measurable_expBirthTime u.1 i θ).mul
          (B.measurable_expBirthDelay u.1 i j k θ)
    simp_rw [hterm]
    have hsum_k (u : {u : List ℕ // u.length = n}) :
        (∑' k : ℕ, ∑ i : Fin p,
          (∫⁻ ω, {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = i}.indicator
            (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω ∂P) *
          (∫⁻ ω, {ω' | B.birthDelay u.1 i k ω' < ⊤ ∧ B.childType u.1 i k ω' = j}.indicator
            (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthDelay u.1 i k ω').toReal))) ω ∂P)) =
        ∑ i : Fin p,
          (∫⁻ ω, {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = i}.indicator
            (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω ∂P) *
          ENNReal.ofReal (B.laplaceRealMatrix P θ i j) := by
      rw [tsum_finset_sum_ennreal]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [ENNReal.tsum_mul_left]; congr 1
      have hg_m : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-θ * s))) := by fun_prop
      rw [← lintegral_tsum fun k ↦ (B.measurable_expBirthDelay u.1 i j k θ).aemeasurable]
      have hcon : (fun ω ↦ ∑' k : ℕ,
          {ω' | B.birthDelay u.1 i k ω' < ⊤ ∧ B.childType u.1 i k ω' = j}.indicator
            (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthDelay u.1 i k ω').toReal))) ω) =
          fun ω ↦
            ∫⁻ s, ENNReal.ofReal (Real.exp (-θ * s)) ∂(B.offspringPointProcess u.1 i j ω) := by
        ext ω; rw [B.lintegral_offspringPointProcess_eq_tsum u.1 i j ω hg_m]
        refine tsum_congr fun k ↦ ?_
        by_cases hk : B.birthDelay u.1 i k ω < ⊤ ∧ B.childType u.1 i k ω = j
        · have hmem : ω ∈ {ω' | B.birthDelay u.1 i k ω' < ⊤ ∧ B.childType u.1 i k ω' = j} := hk
          rw [indicator_of_mem hmem]; simp only [hk, and_self, ↓reduceIte]
        · have hnot : ω ∉ {ω' | B.birthDelay u.1 i k ω' < ⊤ ∧ B.childType u.1 i k ω' = j} := hk
          rw [indicator_of_notMem hnot]; simp only [hk, ↓reduceIte]
      rw [hcon, ← B.lintegral_intensityMeasure_eq hLaw u.1 i j hg_m,
        ← B.restrict_Ici_intensityMeasure P i j]
      have hL_eq : ∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-θ * s))
          ∂(B.intensityMeasure P i j) = B.laplaceIntensityENNReal P i j θ := by
        rw [laplaceIntensityENNReal_def]
      have hlt : B.laplaceIntensityENNReal P i j θ < ⊤ := by
        simpa using B.mem_laplaceDomain_iff.mp hθ i j
      rw [hL_eq, laplaceRealMatrix_apply, ENNReal.ofReal_toReal hlt.ne]
    simp_rw [hsum_k]
    rw [tsum_finset_sum_ennreal]
    have hstep_i : (∑ i : Fin p, ∑' (u : {u : List ℕ // u.length = n}),
        (∫⁻ ω, {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = i}.indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω ∂P) *
        ENNReal.ofReal (B.laplaceRealMatrix P θ i j)) =
        ∑ i : Fin p,
          (∑ a : Fin p, P {ω | B.ancestorType ω = a} *
            ENNReal.ofReal (((B.laplaceRealMatrix P θ) ^ n) a i)) *
          ENNReal.ofReal (B.laplaceRealMatrix P θ i j) :=
      sum_congr rfl fun i _ ↦ by rw [ENNReal.tsum_mul_right, ih i]
    rw [hstep_i]; simp only [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [pow_succ, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg]
    · exact sum_congr rfl fun i _ ↦
        (ENNReal.ofReal_mul (pow_apply_nonneg (B.laplaceRealMatrix_nonneg P θ) n a i)).symm
    · exact fun i _ ↦ mul_nonneg (pow_apply_nonneg (B.laplaceRealMatrix_nonneg P θ) n a i)
        (B.laplaceRealMatrix_nonneg P θ i j)

/-- Summed many-to-one generation identity over all types $j \in [p]$. -/
theorem tsum_genSet_exp_le_sum {P : Measure Ω} (hLaw : B.IsIIDBranchingLaw P) {θ : ℝ}
    (hθ : (θ : ℂ) ∈ B.laplaceDomain P) (n : ℕ) :
    ∑' (u : {u : List ℕ // u.length = n}),
        ∫⁻ ω, {ω' | u.1 ∈ B.familyTree ω'}.indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω ∂P =
      ∑ i : Fin p, P {ω | B.ancestorType ω = i} *
        ∑ j : Fin p, ENNReal.ofReal (((B.laplaceRealMatrix P θ) ^ n) i j) := by
  have hsplit (u : {u : List ℕ // u.length = n}) :
      (∫⁻ ω, {ω' | u.1 ∈ B.familyTree ω'}.indicator
        (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω ∂P) =
      ∑ j : Fin p,
        ∫⁻ ω, {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = j}.indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω ∂P := by
    have hfun : {ω' | u.1 ∈ B.familyTree ω'}.indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) =
        fun ω ↦ ∑ j : Fin p,
          {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = j}.indicator
            (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω := by
      ext ω
      rw [Finset.sum_eq_single (B.nodeType u.1 ω)]
      · by_cases hmem : u.1 ∈ B.familyTree ω
        · have h1 : ω ∈ {ω' | u.1 ∈ B.familyTree ω'} := hmem
          have h2 : ω ∈ {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = B.nodeType u.1 ω} :=
            ⟨hmem, rfl⟩
          rw [indicator_of_mem h1, indicator_of_mem h2]
        · have h1 : ω ∉ {ω' | u.1 ∈ B.familyTree ω'} := hmem
          have h2 : ω ∉ {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = B.nodeType u.1 ω} :=
            fun h ↦ hmem h.1
          rw [indicator_of_notMem h1, indicator_of_notMem h2]
      · intro j _ hj
        have hnot : ω ∉ {ω' | u.1 ∈ B.familyTree ω' ∧ B.nodeType u.1 ω' = j} := fun h ↦ hj h.2.symm
        rw [indicator_of_notMem hnot]
      · intro hj; exact (hj (mem_univ _)).elim
    rw [hfun, lintegral_finsetSum _ fun j _ ↦ B.measurable_expBirthTime u.1 j θ]
  simp_rw [hsplit]
  rw [tsum_finset_sum_ennreal]
  simp_rw [B.tsum_genSet_exp_eq_pow hLaw hθ n, Finset.mul_sum]
  exact Finset.sum_comm

private def listLengthSigmaEquiv : List ℕ ≃ (n : ℕ) × {u : List ℕ // u.length = n} where
  toFun u := ⟨u.length, ⟨u, rfl⟩⟩
  invFun q := q.2.1
  left_inv _ := rfl
  right_inv q := by rcases q with ⟨n, ⟨u, rfl⟩⟩; rfl

/-- Under **(A2)**, the expected total number of individuals born by any time $t$ is finite
(Subsection 2.2, lines 498–500; Section 4, lines 956–960). -/
theorem lintegral_countBirths_le_lt_top {P : Measure Ω} (hLaw : B.IsIIDBranchingLaw P)
    {α : ℝ} (hA2 : B.IsMalthusianParameter P α) (t : ℝ) :
    ∫⁻ ω, ∑' u : List ℕ,
        {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator 1 ω ∂P <
      ⊤ := by
  have _ : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  obtain ⟨hα_pos, hα_dom, _, hρ_gt⟩ := (B.isMalthusianParameter_def P α).mp hA2
  let θ : ℝ := α + 1
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_dom : (θ : ℂ) ∈ B.laplaceDomain P := B.laplaceDomain_upward hα_dom (by simp [θ])
  have hρ_lt : (B.laplaceRealMatrix P θ).perronRoot < 1 := hρ_gt θ (by simp [θ])
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ * max t 0))
  have hC_lt : C < ⊤ := ENNReal.ofReal_lt_top
  have hle_ind : ∀ (u : List ℕ) (ω : Ω),
      {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator 1 ω ≤
        C * {ω' | u ∈ B.familyTree ω'}.indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u ω').toReal))) ω := by
    intro u ω
    by_cases hmem : u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t
    · have h1 : ω ∈ {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t} := hmem
      have h2 : ω ∈ {ω' | u ∈ B.familyTree ω'} := hmem.1
      rw [indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have htoReal : (B.birthTime u ω).toReal ≤ max t 0 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmem.2).trans ENNReal.toReal_ofReal'.le
      have hexp0 : (0 : ℝ) ≤ θ * max t 0 + -θ * (B.birthTime u ω).toReal := by nlinarith
      simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp hexp0)
    · have h1 : ω ∉ {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t} := hmem
      rw [indicator_of_notMem h1]; exact bot_le
  have hts : (∫⁻ ω, ∑' u : List ℕ,
      {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator 1 ω ∂P) =
      ∑' u : List ℕ, ∫⁻ ω,
        {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator 1 ω ∂P :=
    lintegral_tsum fun u ↦
      (measurable_const.indicator (B.measurableSet_birthLeEvent u t)).aemeasurable
  have hstep1 : (∫⁻ ω, ∑' u : List ℕ,
      {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator 1 ω ∂P) ≤
      C * ∑' n : ℕ, ∑' (u : {u : List ℕ // u.length = n}),
        ∫⁻ ω, {ω' | u.1 ∈ B.familyTree ω'}.indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω ∂P := by
    rw [hts]
    calc (∑' u : List ℕ, ∫⁻ ω,
          {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator 1 ω ∂P)
        ≤ ∑' u : List ℕ, ∫⁻ ω, C * {ω' | u ∈ B.familyTree ω'}.indicator
            (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u ω').toReal))) ω ∂P :=
          tsum_le_tsum fun u ↦ lintegral_mono (hle_ind u)
      _ = C * ∑' u : List ℕ, ∫⁻ ω, {ω' | u ∈ B.familyTree ω'}.indicator
            (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u ω').toReal))) ω ∂P := by
          simp_rw [lintegral_const_mul' _ _ hC_lt.ne]; rw [ENNReal.tsum_mul_left]
      _ = C * ∑' n : ℕ, ∑' (u : {u : List ℕ // u.length = n}),
            ∫⁻ ω, {ω' | u.1 ∈ B.familyTree ω'}.indicator
              (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω ∂P := by
          congr 1; rw [← listLengthSigmaEquiv.symm.tsum_eq, tsum_sigma']; rfl
  have hsum_mat : ∀ i j : Fin p,
      ∑' n : ℕ, ENNReal.ofReal (((B.laplaceRealMatrix P θ) ^ n) i j) < ⊤ := fun i j ↦ by
    let M := B.laplaceRealMatrix P θ
    have hHas := (Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ_lt).map
      (AddMonoidHom.mk' (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A i j) fun _ _ ↦ rfl)
      (Continuous.matrix_elem continuous_id i j)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ pow_apply_nonneg (B.laplaceRealMatrix_nonneg P θ) n i j) hHas.summable]
    exact ENNReal.ofReal_lt_top
  have hstep2 : (∑' n : ℕ, ∑' (u : {u : List ℕ // u.length = n}),
      ∫⁻ ω, {ω' | u.1 ∈ B.familyTree ω'}.indicator
        (fun ω' ↦ ENNReal.ofReal (Real.exp (-θ * (B.birthTime u.1 ω').toReal))) ω ∂P) < ⊤ := by
    simp_rw [B.tsum_genSet_exp_le_sum hLaw hθ_dom]
    rw [tsum_finset_sum_ennreal]
    refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
    simp_rw [ENNReal.tsum_mul_left, tsum_finset_sum_ennreal]
    exact ENNReal.mul_lt_top (measure_lt_top P _) (ENNReal.sum_lt_top.mpr fun j _ ↦ hsum_mat i j)
  exact lt_of_le_of_lt hstep1 (ENNReal.mul_lt_top hC_lt hstep2)

/-- **Non-explosion** (`arXiv:2507.21887v1`, Section 4, lines 956–960): under **(A2)**,
for every $t \in \mathbb{R}$, only finitely many individuals are born by time $t$ $P$-a.s. -/
theorem ae_finite_birthTime_le {P : Measure Ω} (hLaw : B.IsIIDBranchingLaw P)
    {α : ℝ} (hA2 : B.IsMalthusianParameter P α) (t : ℝ) :
    ∀ᵐ ω ∂P, Set.Finite {u : List ℕ | u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t} := by
  have hm : Measurable (fun ω ↦ ∑' u : List ℕ,
      {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
        (1 : Ω → ℝ≥0∞) ω) :=
    Measurable.tsum fun u ↦ measurable_const.indicator (B.measurableSet_birthLeEvent u t)
  have hae := ae_lt_top hm (B.lintegral_countBirths_le_lt_top hLaw hA2 t).ne
  filter_upwards [hae] with ω hω
  by_contra hinf
  have hinf' : {u : List ℕ | u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t}.Infinite :=
    hinf
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hω.ne
  obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq N
  have hle : (N : ℝ≥0∞) ≤ ∑' u : List ℕ,
      {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
        (1 : Ω → ℝ≥0∞) ω := by
    calc (N : ℝ≥0∞) = ∑ _u ∈ F, (1 : ℝ≥0∞) := by simp [hF_card]
      _ = ∑ u ∈ F, {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
            (1 : Ω → ℝ≥0∞) ω := by
          refine sum_congr rfl fun u hu ↦ ?_
          have hmem : ω ∈ {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t} :=
            hF_sub hu
          rw [indicator_of_mem hmem]; rfl
      _ ≤ ∑' u : List ℕ,
            {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
              (1 : Ω → ℝ≥0∞) ω := sum_le_tsum F
  exact not_lt_of_ge hle hN

/-- Under **(A2)**, every type-$j$ counting process $\mathcal{Z}_t^j$ has finite expectation. -/
theorem lintegral_typeCountProcess_lt_top {P : Measure Ω} (hLaw : B.IsIIDBranchingLaw P)
    {α : ℝ} (hA2 : B.IsMalthusianParameter P α) (t : ℝ) (j : Fin p) :
    ∫⁻ ω, B.typeCountProcess t j ω ∂P < ⊤ := by
  have hle : ∀ ω : Ω, B.typeCountProcess t j ω ≤ ∑' u : List ℕ,
      {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator 1 ω := by
    intro ω
    rw [typeCountProcess_def]
    refine tsum_le_tsum fun u ↦ ?_
    by_cases h : u ∈ B.familyTree ω ∧ B.nodeType u ω = j ∧ B.birthTime u ω ≤ ENNReal.ofReal t
    · have h1 : u ∈ {u' | u' ∈ B.familyTree ω ∧ B.nodeType u' ω = j ∧
          B.birthTime u' ω ≤ ENNReal.ofReal t} := h
      have h2 : ω ∈ {ω' | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t} :=
        ⟨h.1, h.2.2⟩
      rw [indicator_of_mem h1, indicator_of_mem h2]; exact le_rfl
    · have h1 : u ∉ {u' | u' ∈ B.familyTree ω ∧ B.nodeType u' ω = j ∧
          B.birthTime u' ω ≤ ENNReal.ofReal t} := h
      rw [indicator_of_notMem h1]; exact bot_le
  exact lt_of_le_of_lt (lintegral_mono hle)
    (B.lintegral_countBirths_le_lt_top hLaw hA2 t)

end MultitypeBranchingProcess

end Papers.arxiv_2507_21887
