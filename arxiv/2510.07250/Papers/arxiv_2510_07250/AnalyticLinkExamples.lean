module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.NonlinearMean

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Globally Analytic Nonlinear Link Examples (`arXiv:2510.07250`, Section 2.3)

Formalization of Corollary `example:analytical` (`cor_analytical`) and Example `examples`
(`ex_nonlinear_links`) for globally analytic nonlinear mean link functions $f \in \mathcal{F}(R)$
in Lou, Bresler, and Pananjady (`arXiv:2510.07250`, Section 2.3).

## Main declarations

- `globallyAnalyticClass_mono`: monotonicity of `globallyAnalyticClass R` for `0 < R₁ ≤ R₂`.
- `linkAssumptions_of_mem_globallyAnalyticClass`, `linkL_le_one_of_mem_globallyAnalyticClass`,
  `bddAbove_linkLTilde_of_mem_globallyAnalyticClass`,
  `linkLTilde_le_one_of_mem_globallyAnalyticClass`, and `cor_analytical`: verification of
  `LinkAssumptions f 0 (2 * R)`, uniform derivative bounds `linkL ≤ 1` and `linkLTilde ≤ 1`,
  and the $\varepsilon$-TV reduction guarantee via `thm_gaussian_mean_nonlinear_part2`.
- `cos_affine_mem_globallyAnalyticClass`, `sin_affine_mem_globallyAnalyticClass`,
  `sech_mem_globallyAnalyticClass`, `inv_one_add_sq_mem_globallyAnalyticClass`,
  `exp_neg_sq_mem_globallyAnalyticClass`, `sigmoid_mem_globallyAnalyticClass`, and
  `ex_nonlinear_links`: concrete globally analytic link examples.

## Source correspondence

- `concrete-reduction.tex`
- `proofs/proof-thm-2.tex` lines 459--536

## Source alignment notes

- In `concrete-reduction.tex:462` and `proof-thm-2.tex:491`, Corollary `example:analytical`
  states $\tau^2 \ge C R^2 \log^2(C / \varepsilon) + 4 \sup_{\theta \in \Theta} \theta^2$.
  In `thm_gaussian_mean_nonlinear_part2`, the hypothesis requires
  `constCThm2 * max ((2 * R ⊔ 1)^4 * N^2) (sSup ...)` with $N \asymp \log^2(C / \varepsilon)$,
  so `cor_analytical` states the sufficient threshold
  `C * (max R 1) ^ 4 * (Real.log (C / ε)) ^ 4 + constCThm2 * sSup ((fun θ ↦ θ ^ 2) '' Θ) ≤ τ ^ 2`
  for `0 < τ`.
- Runtime evaluation bounds (`T_eval`) are outside the measure-theoretic model.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

/-! ### Helper bounds for `globallyAnalyticClass` and complex Cauchy estimates -/

private lemma sum_Icc_iteratedDeriv_le_one {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : f ∈ globallyAnalyticClass R) (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f x| / (R ^ j * (j ! : ℝ)) ≤ 1 := by
  obtain ⟨hsumm, htsum⟩ := hf.2 x
  have hIcc : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
      Nat.succ_eq_add_one]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
  rw [hIcc, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
  exact (hsumm.sum_le_tsum (Finset.range n) (fun _ _ ↦ by positivity)).trans htsum

private lemma mem_globallyAnalyticClass_of_half_pow {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsmooth : ContDiff ℝ ⊤ f)
    (hterm : ∀ (x : ℝ) (k : ℕ),
      |iteratedDeriv (k + 1) f x| / (R ^ (k + 1) * ((k + 1)! : ℝ)) ≤ (1 / 2 : ℝ) ^ (k + 1)) :
    f ∈ globallyAnalyticClass R := by
  refine ⟨hsmooth, fun x ↦ ?_⟩
  have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) :=
    ((summable_geometric_two).comp_injective Nat.succ_injective).congr fun k ↦ by
      simp [Function.comp_apply]
  have hsumm : Summable fun k : ℕ ↦
      |iteratedDeriv (k + 1) f x| / (R ^ (k + 1) * ((k + 1)! : ℝ)) :=
    hgeom.of_nonneg_of_le (fun _ ↦ by positivity) (hterm x)
  refine ⟨hsumm, (hsumm.tsum_le_tsum (hterm x) hgeom).trans_eq ?_⟩
  have hsum_eq : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    simp_rw [pow_succ, tsum_mul_right, tsum_geometric_two]; norm_num
  exact hsum_eq

private lemma contDiff_of_complex_eq {U : Set ℂ} (hU : IsOpen U) (hR : ∀ x : ℝ, (x : ℂ) ∈ U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, (f x : ℂ) = F (x : ℂ)) :
    ContDiff ℝ ⊤ f :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    (funext fun y ↦ by rw [← hf y, Complex.ofReal_re] : (fun y : ℝ ↦ (F (y : ℂ)).re) = f) ▸
      ((hF.contDiffOn hU).contDiffAt (hU.mem_nhds (hR x))).real_of_complex

private lemma iteratedDeriv_ofReal_eq_complex {U : Set ℂ} (hU : IsOpen U)
    (hR : ∀ x : ℝ, (x : ℂ) ∈ U) : ∀ (n : ℕ) {F : ℂ → ℂ} {f : ℝ → ℝ},
    DifferentiableOn ℂ F U → (∀ x : ℝ, (f x : ℂ) = F (x : ℂ)) →
    ∀ x : ℝ, ((iteratedDeriv n f x : ℝ) : ℂ) = iteratedDeriv n F (x : ℂ)
  | 0, _, _, _, hf, x => by simp [hf x]
  | n + 1, F, f, hF, hf, x => by
    have hderiv_eq : ∀ y : ℝ, ((deriv f y : ℝ) : ℂ) = deriv F (y : ℂ) := fun y ↦ by
      have h1 := (((contDiff_of_complex_eq hU hR hF hf).differentiable
        (by simp) y).hasDerivAt).ofReal_comp
      rw [(funext hf : (fun z : ℝ ↦ (f z : ℂ)) = fun z : ℝ ↦ F (z : ℂ))] at h1
      exact h1.unique (((hF.differentiableAt (hU.mem_nhds (hR y))).hasDerivAt).comp_ofReal)
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact iteratedDeriv_ofReal_eq_complex hU hR n (hF.deriv hU) hderiv_eq x

/-- Monotonicity of `globallyAnalyticClass R` for `0 < R₁ ≤ R₂`. -/
theorem globallyAnalyticClass_mono {f : ℝ → ℝ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (hf : f ∈ globallyAnalyticClass R₁) : f ∈ globallyAnalyticClass R₂ := by
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR
  refine ⟨hf.1, fun x ↦ ?_⟩
  obtain ⟨hsumm, htsum⟩ := hf.2 x
  have hle : ∀ j : ℕ, |iteratedDeriv (j + 1) f x| / (R₂ ^ (j + 1) * ((j + 1)! : ℝ)) ≤
      |iteratedDeriv (j + 1) f x| / (R₁ ^ (j + 1) * ((j + 1)! : ℝ)) := fun j ↦ by
    gcongr
  have hsumm₂ := hsumm.of_nonneg_of_le (fun _ ↦ by positivity) hle
  exact ⟨hsumm₂, (hsumm₂.tsum_le_tsum hle hsumm).trans htsum⟩

/-! ### Corollary `example:analytical` -/

private lemma sum_Icc_iteratedDeriv_two_mul_le_one {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : f ∈ globallyAnalyticClass R) (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f x| / ((2 * R) ^ j * (j ! : ℝ)) ≤ 1 := by
  have hle : ∀ j ∈ Finset.Icc 1 n,
      |iteratedDeriv j f x| / ((2 * R) ^ j * (j ! : ℝ)) ≤
        |iteratedDeriv j f x| / (R ^ j * (j ! : ℝ)) := fun j _ ↦ by
    gcongr; linarith
  exact (Finset.sum_le_sum hle).trans (sum_Icc_iteratedDeriv_le_one hR.le hf n x)

/-- Verification of `LinkAssumptions f 0 (2 * R)` for `f ∈ globallyAnalyticClass R` (`0 < R`). -/
theorem linkAssumptions_of_mem_globallyAnalyticClass {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : f ∈ globallyAnalyticClass R) : LinkAssumptions f 0 (2 * R) := by
  have hsmooth := hf.1
  have hgauss_int : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))
      volume := by
    have hb : (0 : ℝ) < 1 / 2 := by norm_num
    simpa [div_eq_mul_inv, neg_div, mul_comm] using
      (integrable_exp_neg_mul_sq hb).div_const (Real.sqrt (2 * Real.pi))
  have hgauss_one : (∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) = 1 := by
    have h0 := integral_gaussian (1 / 2 : ℝ)
    have hfn : (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) =
        fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) := funext fun x ↦ by ring_nf
    have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [integral_div, hfn, h0, hpi, div_self (Real.sqrt_pos.mpr (by positivity)).ne']
  have hpt : ∀ (n : ℕ) (θ τ x : ℝ),
      (∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / ((2 * R) ^ j * (j ! : ℝ))) ^ n *
        (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) ≤
      Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := fun n θ τ x ↦
    mul_le_of_le_one_left (by positivity) (pow_le_one₀
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (sum_Icc_iteratedDeriv_two_mul_le_one hR hf n _))
  have hint_n : ∀ (n : ℕ) (θ τ : ℝ), 2 * Real.sqrt 2 * max 1 |θ| ≤ τ →
      Integrable (fun x : ℝ ↦
        (∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / ((2 * R) ^ j * (j ! : ℝ))) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi))) volume := by
    intro n θ τ _
    have harg : Continuous fun x : ℝ ↦ (θ + Real.sqrt 2 * x) / τ := by fun_prop
    have hd : ∀ j : ℕ, Continuous fun x : ℝ ↦
        |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / ((2 * R) ^ j * (j ! : ℝ)) :=
      fun j ↦ (((hsmooth.continuous_iteratedDeriv j (by simp)).comp harg).abs).div_const _
    have hcont : Continuous fun x : ℝ ↦
        (∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / ((2 * R) ^ j * (j ! : ℝ))) ^ n *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) := by fun_prop
    exact hgauss_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ by positivity) n) (by positivity))]
      exact hpt n θ τ x)
  refine ⟨by positivity, hsmooth, fun n θ τ _ hτ ↦ hint_n n θ τ hτ, fun n θ τ _ hτ ↦ ?_⟩
  simpa using (integral_mono (hint_n n θ τ hτ) hgauss_int (hpt n θ τ)).trans_eq hgauss_one

/-- Uniform local derivative supremum bound `linkL f (2 * R) n ≤ 1` for
`f ∈ globallyAnalyticClass R` (`0 < R`). -/
theorem linkL_le_one_of_mem_globallyAnalyticClass {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : f ∈ globallyAnalyticClass R) (n : ℕ) : linkL f (2 * R) n ≤ 1 := by
  rw [linkL_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨x, _, rfl⟩
  exact sum_Icc_iteratedDeriv_two_mul_le_one hR hf n x

/-- Boundedness from above of the defining image of `linkLTilde f (2 * R) n τ` for
`f ∈ globallyAnalyticClass R` (`0 < R`). -/
theorem bddAbove_linkLTilde_of_mem_globallyAnalyticClass {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : f ∈ globallyAnalyticClass R) (n : ℕ) (τ : ℝ) :
    BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
      |iteratedDeriv j f x| / ((2 * R) ^ j * (j ! : ℝ)) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|}) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  dsimp only
  rw [← Finset.sum_mul]
  calc (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f x| / ((2 * R) ^ j * (j ! : ℝ))) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))
      ≤ 1 * 1 := mul_le_mul (sum_Icc_iteratedDeriv_two_mul_le_one hR hf n x)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

/-- Uniform tail derivative supremum bound `linkLTilde f (2 * R) n τ ≤ 1` for
`f ∈ globallyAnalyticClass R` (`0 < R`). -/
theorem linkLTilde_le_one_of_mem_globallyAnalyticClass {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : f ∈ globallyAnalyticClass R) (n : ℕ) (τ : ℝ) : linkLTilde f (2 * R) n τ ≤ 1 := by
  rw [linkLTilde_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨x, _, rfl⟩
  dsimp only
  rw [← Finset.sum_mul]
  calc (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j f x| / ((2 * R) ^ j * (j ! : ℝ))) *
        Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))
      ≤ 1 * 1 := mul_le_mul (sum_Icc_iteratedDeriv_two_mul_le_one hR hf n x)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

/-- **Corollary `example:analytical`** (Globally analytic link functions):
For `R > 0` and `f ∈ globallyAnalyticClass R`:
(a) `LinkAssumptions f 0 (2 * R)` holds;
(b) `linkL f (2 * R) n ≤ 1`, the defining set of `linkLTilde f (2 * R) n τ` is `BddAbove`, and
    `linkLTilde f (2 * R) n τ ≤ 1` for all `n : ℕ` and `τ : ℝ`;
(c) there exists a universal constant `C > 0` such that for any `Θ : Set ℝ` with bounded
    `θ ↦ θ ^ 2`, `ε ∈ (0, 1)`, and `τ > 0` satisfying
    `C * (max R 1) ^ 4 * (Real.log (C / ε)) ^ 4 + constCThm2 * sSup ((fun θ ↦ θ ^ 2) '' Θ) ≤ τ ^ 2`,
    `nonlinearReductionKernel f τ N T` with
    `T = Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 / ε))` achieves uniform TV error
    at most `ε` over `Θ`. -/
theorem cor_analytical :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : ℝ → ℝ} {R : ℝ}, 0 < R → f ∈ globallyAnalyticClass R →
        LinkAssumptions f 0 (2 * R) ∧
        (∀ n : ℕ, linkL f (2 * R) n ≤ 1) ∧
        (∀ (n : ℕ) (τ : ℝ),
          BddAbove ((fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j f x| / ((2 * R) ^ j * (j ! : ℝ)) *
              Real.exp (-(τ ^ 2 * x ^ 2 / (8 * (n : ℝ))))) '' {x : ℝ | 1 ≤ |x|}) ∧
          linkLTilde f (2 * R) n τ ≤ 1) ∧
        ∀ {Θ : Set ℝ} {ε τ : ℝ}, BddAbove ((fun θ : ℝ ↦ θ ^ 2) '' Θ) →
          0 < ε → ε < 1 → 0 < τ →
          C * (max R 1) ^ 4 * (Real.log (C / ε)) ^ 4 +
            constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤ τ ^ 2 →
          ∃ N : ℕ, 1 ≤ N ∧
            let T : ℕ := Nat.ceil (4 * Real.sqrt (2 * Real.pi) * Real.log (4 / ε))
            sSup ((fun θ : ℝ ↦ probTvDist
              ((gaussianSourceMeasure 1 θ).bind (nonlinearReductionKernel f τ N T))
              (nonlinearTargetMeasure f τ θ)) '' Θ) ≤ ε := by
  let B₀ : ℝ := constCLinkB 0
  let k₀ : ℝ := 4 * (Real.exp 1) ^ 2 + 1
  let C₁ : ℝ := max (4 * B₀) (Real.exp B₀)
  let C : ℝ := max C₁ (constCThm2 * 16 * k₀ ^ 2)
  have hB₀_1000 : 1000 ≤ B₀ := constCLinkB_ge_thousand 0
  have hC₁_ge : 4000 ≤ C₁ := (by linarith : (4000 : ℝ) ≤ 4 * B₀).trans (le_max_left _ _)
  have hC_ge : 4000 ≤ C := hC₁_ge.trans (le_max_left _ _)
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun {f R} hR hf ↦ ⟨linkAssumptions_of_mem_globallyAnalyticClass hR hf,
    linkL_le_one_of_mem_globallyAnalyticClass hR hf,
    fun n τ ↦ ⟨bddAbove_linkLTilde_of_mem_globallyAnalyticClass hR hf n τ,
      linkLTilde_le_one_of_mem_globallyAnalyticClass hR hf n τ⟩,
    fun {Θ ε τ} hΘ_bdd hε0 hε1 hτ_pos hτ_ge ↦ ?_⟩⟩
  have hLink := linkAssumptions_of_mem_globallyAnalyticClass hR hf
  let L : ℝ := Real.log (C / ε)
  have hL_ge_B₀ : B₀ ≤ L := (Real.log_exp B₀).symm ▸ Real.log_le_log (Real.exp_pos _)
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_div_self hC_pos.le hε0 hε1.le))
  have hL_ge_1 : 1 ≤ L := by linarith
  let N : ℕ := Nat.ceil (4 * (Real.exp 1) ^ 2 * L ^ 2)
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hN_ge_real : 4 * (Real.exp 1) ^ 2 * L ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hN_ge_real : (0 : ℝ) < (N : ℝ)))
  have hN_ge : constCLinkB 0 ≤ 2 * (N : ℝ) + 1 := by
    have hB_sq : B₀ ≤ 4 * (Real.exp 1) ^ 2 * L ^ 2 :=
      (hL_ge_B₀.trans (le_self_pow₀ hL_ge_1 (by decide : 2 ≠ 0))).trans
        (le_mul_of_one_le_left (by positivity) (by nlinarith))
    change B₀ ≤ 2 * (N : ℝ) + 1
    linarith
  have hN_eps : (2 * Real.exp 1 * Real.log (4 * constCLinkB 0 / ε)) ^ (2 * (1 + 0)) ≤
      2 * (N : ℝ) + 1 := by
    have hlog_pos : 0 < Real.log (4 * B₀ / ε) :=
      Real.log_pos (by rw [one_lt_div hε0]; linarith)
    have hsq : (Real.log (4 * B₀ / ε)) ^ 2 ≤ L ^ 2 := by
      gcongr
      exact Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hε0.le)
    rw [show (2 * Real.exp 1 * Real.log (4 * constCLinkB 0 / ε)) ^ (2 * (1 + 0)) =
      4 * (Real.exp 1) ^ 2 * (Real.log (4 * B₀ / ε)) ^ 2 by ring]
    nlinarith [sq_nonneg (Real.exp 1)]
  have hsSup_nn : 0 ≤ sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by
    by_cases hne : Θ.Nonempty
    · obtain ⟨θ₀, hθ₀⟩ := hne
      exact (sq_nonneg θ₀).trans (le_csSup hΘ_bdd ⟨θ₀, hθ₀, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
  have hN_ub : (N : ℝ) ≤ k₀ * L ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * (Real.exp 1) ^ 2 * L ^ 2)
    dsimp [k₀]
    nlinarith [one_le_pow₀ hL_ge_1 (n := 2)]
  have hML : linkL f (2 * R) (2 * N) ⊔ linkLTilde f (2 * R) (2 * N) τ ⊔ 1 = 1 :=
    sup_eq_right.mpr (sup_le (linkL_le_one_of_mem_globallyAnalyticClass hR hf (2 * N))
      (linkLTilde_le_one_of_mem_globallyAnalyticClass hR hf (2 * N) τ))
  have h2R_le : (2 * R) ⊔ 1 ≤ 2 * max R 1 :=
    sup_le (mul_le_mul_of_nonneg_left (le_max_left R 1) zero_le_two)
      (by linarith [le_max_right R 1])
  have hmain_le : constCThm2 * ((2 * R ⊔ 1) ^ 4 *
      (linkL f (2 * R) (2 * N) ⊔ linkLTilde f (2 * R) (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ^ 2) ≤
      C * (max R 1) ^ 4 * L ^ 4 := by
    rw [hML, one_pow, mul_one]
    have hpow4 : (2 * R ⊔ 1) ^ 4 ≤ 16 * (max R 1) ^ 4 :=
      (pow_le_pow_left₀ (by positivity) h2R_le 4).trans_eq (by ring)
    have hN2 : (N : ℝ) ^ 2 ≤ k₀ ^ 2 * L ^ 4 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_ub 2).trans_eq (by ring)
    have hC_k : constCThm2 * 16 * k₀ ^ 2 ≤ C := le_max_right _ _
    calc constCThm2 * ((2 * R ⊔ 1) ^ 4 * (N : ℝ) ^ 2)
        ≤ constCThm2 * (16 * (max R 1) ^ 4 * (k₀ ^ 2 * L ^ 4)) := by
          gcongr; exact constCThm2_pos.le
      _ = (constCThm2 * 16 * k₀ ^ 2) * (max R 1) ^ 4 * L ^ 4 := by ring
      _ ≤ C * (max R 1) ^ 4 * L ^ 4 := by gcongr
  have hτ_thm : constCThm2 * max ((2 * R ⊔ 1) ^ 4 *
      (linkL f (2 * R) (2 * N) ⊔ linkLTilde f (2 * R) (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ^ 2)
      (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤ τ ^ 2 := by
    have hmax : max ((2 * R ⊔ 1) ^ 4 *
          (linkL f (2 * R) (2 * N) ⊔ linkLTilde f (2 * R) (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ^ 2)
          (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤
        (2 * R ⊔ 1) ^ 4 *
          (linkL f (2 * R) (2 * N) ⊔ linkLTilde f (2 * R) (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ^ 2 +
          sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) :=
      max_le (le_add_of_nonneg_right hsSup_nn) (le_add_of_nonneg_left (by positivity))
    calc constCThm2 * max ((2 * R ⊔ 1) ^ 4 *
            (linkL f (2 * R) (2 * N) ⊔ linkLTilde f (2 * R) (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ^ 2)
            (sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ))
        ≤ constCThm2 * ((2 * R ⊔ 1) ^ 4 *
            (linkL f (2 * R) (2 * N) ⊔ linkLTilde f (2 * R) (2 * N) τ ⊔ 1) ^ 2 * (N : ℝ) ^ 2) +
            constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left hmax constCThm2_pos.le
      _ ≤ C * (max R 1) ^ 4 * L ^ 4 + constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by gcongr
      _ ≤ τ ^ 2 := hτ_ge
  have hmaxR : 1 ≤ (max R 1) ^ 4 := one_le_pow₀ (le_max_right R 1)
  have hL_pow4 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL_ge_1 (by decide : 2 ≤ 4)
  have hL1_pow4 : L ≤ L ^ 4 := le_self_pow₀ hL_ge_1 (by decide : 4 ≠ 0)
  have hτ_eps : max (64 * (Real.log (96 / ε)) ^ 2)
      (8 * Real.log (120 / ε) + 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ)) ≤ τ ^ 2 := by
    have h96 : 0 < Real.log (96 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
    have h120 : 0 < Real.log (120 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
    have hlog96 : Real.log (96 / ε) ≤ L := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by linarith [hC_ge]) hε0.le)
    have hlog120 : Real.log (120 / ε) ≤ L := Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by linarith [hC_ge]) hε0.le)
    have h64 : 64 * (Real.log (96 / ε)) ^ 2 ≤ C * (max R 1) ^ 4 * L ^ 4 := by
      have hsq : (Real.log (96 / ε)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h96.le hlog96 2
      calc 64 * (Real.log (96 / ε)) ^ 2 ≤ C * 1 * L ^ 4 := by nlinarith [sq_nonneg L]
        _ ≤ C * (max R 1) ^ 4 * L ^ 4 := by gcongr
    have h8 : 8 * Real.log (120 / ε) ≤ C * (max R 1) ^ 4 * L ^ 4 := by
      have hL4_nn : 0 ≤ L ^ 4 := by positivity
      calc 8 * Real.log (120 / ε) ≤ C * 1 * L ^ 4 := by nlinarith
        _ ≤ C * (max R 1) ^ 4 * L ^ 4 := by gcongr
    have h4s : 4 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) ≤
        constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) := by
      rw [constCThm2_def]; nlinarith
    have hcs_nn : 0 ≤ constCThm2 * sSup ((fun θ : ℝ ↦ θ ^ 2) '' Θ) :=
      mul_nonneg constCThm2_pos.le hsSup_nn
    exact max_le (h64.trans (le_add_of_nonneg_right hcs_nn) |>.trans hτ_ge)
      ((add_le_add h8 h4s).trans hτ_ge)
  exact ⟨N, hN1, thm_gaussian_mean_nonlinear_part2 hLink hτ_pos hε0 hε1 hN_ge hN_eps hΘ_bdd
    (bddAbove_linkLTilde_of_mem_globallyAnalyticClass hR hf (2 * N) τ) hτ_thm hτ_eps⟩

/-! ### Example `examples`: Concrete globally analytic link functions -/

/-- Trigonometric affine link `θ ↦ cos (a * θ + b)` (`a ≠ 0`) belongs to
`globallyAnalyticClass (2 * |a|)`. -/
theorem cos_affine_mem_globallyAnalyticClass (a b : ℝ) (ha : a ≠ 0) :
    (fun θ : ℝ ↦ Real.cos (a * θ + b)) ∈ globallyAnalyticClass (2 * |a|) := by
  have hsmooth : ContDiff ℝ ⊤ fun θ : ℝ ↦ Real.cos (a * θ + b) :=
    Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  refine mem_globallyAnalyticClass_of_half_pow (by positivity) hsmooth fun x k ↦ ?_
  rw [iteratedDeriv_comp_affine Real.contDiff_cos (k + 1) a b x, abs_mul, abs_pow]
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hcos : |iteratedDeriv (k + 1) Real.cos (a * x + b)| ≤ 1 :=
    Real.abs_iteratedDeriv_cos_le_one (k + 1) (a * x + b)
  have hnum : |a| ^ (k + 1) * |iteratedDeriv (k + 1) Real.cos (a * x + b)| ≤
      |a| ^ (k + 1) := mul_le_of_le_one_right (by positivity) hcos
  have hden : (1 : ℝ) ≤ ((k + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  calc |a| ^ (k + 1) * |iteratedDeriv (k + 1) Real.cos (a * x + b)| /
        ((2 * |a|) ^ (k + 1) * ((k + 1)! : ℝ))
      ≤ |a| ^ (k + 1) / ((2 * |a|) ^ (k + 1) * 1) := by gcongr
    _ = (1 / 2 : ℝ) ^ (k + 1) := by
        rw [mul_one, mul_pow, div_mul_cancel_right₀ (pow_ne_zero _ ha_pos.ne'), one_div, inv_pow]

/-- Monotonicity form of `cos_affine_mem_globallyAnalyticClass` for any `R > 0` with
`2 * |a| ≤ R` (including `a = 0`). -/
theorem cos_affine_mem_globallyAnalyticClass_of_le {a : ℝ} (b : ℝ) {R : ℝ} (hR : 0 < R)
    (haR : 2 * |a| ≤ R) :
    (fun θ : ℝ ↦ Real.cos (a * θ + b)) ∈ globallyAnalyticClass R := by
  by_cases ha : a = 0
  · subst ha
    have hsmooth : ContDiff ℝ ⊤ fun _ : ℝ ↦ Real.cos (0 * 0 + b) := contDiff_const
    have hfun : (fun θ : ℝ ↦ Real.cos (0 * θ + b)) = fun _ : ℝ ↦ Real.cos (0 * 0 + b) := by
      ext θ; ring_nf
    rw [hfun]
    refine mem_globallyAnalyticClass_of_half_pow hR.le hsmooth fun x k ↦ ?_
    rw [iteratedDeriv_const]; simp
  · exact globallyAnalyticClass_mono (by positivity) haR
      (cos_affine_mem_globallyAnalyticClass a b ha)

/-- Trigonometric affine link `θ ↦ sin (a * θ + b)` (`a ≠ 0`) belongs to
`globallyAnalyticClass (2 * |a|)`. -/
theorem sin_affine_mem_globallyAnalyticClass (a b : ℝ) (ha : a ≠ 0) :
    (fun θ : ℝ ↦ Real.sin (a * θ + b)) ∈ globallyAnalyticClass (2 * |a|) := by
  have hsmooth : ContDiff ℝ ⊤ fun θ : ℝ ↦ Real.sin (a * θ + b) :=
    Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  refine mem_globallyAnalyticClass_of_half_pow (by positivity) hsmooth fun x k ↦ ?_
  rw [iteratedDeriv_comp_affine Real.contDiff_sin (k + 1) a b x, abs_mul, abs_pow]
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hsin : |iteratedDeriv (k + 1) Real.sin (a * x + b)| ≤ 1 :=
    Real.abs_iteratedDeriv_sin_le_one (k + 1) (a * x + b)
  have hnum : |a| ^ (k + 1) * |iteratedDeriv (k + 1) Real.sin (a * x + b)| ≤
      |a| ^ (k + 1) := mul_le_of_le_one_right (by positivity) hsin
  have hden : (1 : ℝ) ≤ ((k + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  calc |a| ^ (k + 1) * |iteratedDeriv (k + 1) Real.sin (a * x + b)| /
        ((2 * |a|) ^ (k + 1) * ((k + 1)! : ℝ))
      ≤ |a| ^ (k + 1) / ((2 * |a|) ^ (k + 1) * 1) := by gcongr
    _ = (1 / 2 : ℝ) ^ (k + 1) := by
        rw [mul_one, mul_pow, div_mul_cancel_right₀ (pow_ne_zero _ ha_pos.ne'), one_div, inv_pow]

/-- Monotonicity form of `sin_affine_mem_globallyAnalyticClass` for any `R > 0` with
`2 * |a| ≤ R` (including `a = 0`). -/
theorem sin_affine_mem_globallyAnalyticClass_of_le {a : ℝ} (b : ℝ) {R : ℝ} (hR : 0 < R)
    (haR : 2 * |a| ≤ R) :
    (fun θ : ℝ ↦ Real.sin (a * θ + b)) ∈ globallyAnalyticClass R := by
  by_cases ha : a = 0
  · subst ha
    have hsmooth : ContDiff ℝ ⊤ fun _ : ℝ ↦ Real.sin (0 * 0 + b) := contDiff_const
    have hfun : (fun θ : ℝ ↦ Real.sin (0 * θ + b)) = fun _ : ℝ ↦ Real.sin (0 * 0 + b) := by
      ext θ; ring_nf
    rw [hfun]
    refine mem_globallyAnalyticClass_of_half_pow hR.le hsmooth fun x k ↦ ?_
    rw [iteratedDeriv_const]; simp
  · exact globallyAnalyticClass_mono (by positivity) haR
      (sin_affine_mem_globallyAnalyticClass a b ha)

private lemma cauchy_mem_globallyAnalyticClass_eight_exp {f : ℝ → ℝ} {U : Set ℂ} {F : ℂ → ℂ}
    {r M : ℝ} (hU : IsOpen U) (hR : ∀ x : ℝ, (x : ℂ) ∈ U) (hF : DifferentiableOn ℂ F U)
    (hf_eq : ∀ x : ℝ, (f x : ℂ) = F (x : ℂ)) (hr : 0 < r)
    (hball : ∀ u : ℝ, Metric.closedBall (u : ℂ) r ⊆ U)
    (hsphere : ∀ (u : ℝ) (z : ℂ), z ∈ Metric.sphere (u : ℂ) r → ‖F z‖ ≤ M)
    (hcoef : ∀ k : ℕ, M / r ^ (k + 1) ≤ (4 * Real.exp 1) ^ (k + 1)) :
    f ∈ globallyAnalyticClass (8 * Real.exp 1) := by
  have hsmooth : ContDiff ℝ ⊤ f := contDiff_of_complex_eq hU hR hF hf_eq
  refine mem_globallyAnalyticClass_of_half_pow (by positivity) hsmooth fun u k ↦ ?_
  have hderiv_le : |iteratedDeriv (k + 1) f u| ≤
      (4 * Real.exp 1) ^ (k + 1) * ((k + 1)! : ℝ) := by
    calc |iteratedDeriv (k + 1) f u|
        = ‖iteratedDeriv (k + 1) F (u : ℂ)‖ := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real,
            iteratedDeriv_ofReal_eq_complex hU hR (k + 1) hF hf_eq u]
      _ ≤ ((k + 1)! : ℝ) * M / r ^ (k + 1) :=
          Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (k + 1) hr
            ⟨hF.mono (Metric.ball_subset_closedBall.trans (hball u)),
              hF.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans (hball u))⟩
            (hsphere u)
      _ = (M / r ^ (k + 1)) * ((k + 1)! : ℝ) := by ring
      _ ≤ (4 * Real.exp 1) ^ (k + 1) * ((k + 1)! : ℝ) := by gcongr; exact hcoef k
  have hfac_ne : ((k + 1)! : ℝ) ≠ 0 := by positivity
  calc |iteratedDeriv (k + 1) f u| / ((8 * Real.exp 1) ^ (k + 1) * ((k + 1)! : ℝ))
      ≤ ((4 * Real.exp 1) ^ (k + 1) * ((k + 1)! : ℝ)) /
          ((8 * Real.exp 1) ^ (k + 1) * ((k + 1)! : ℝ)) := by gcongr
    _ = (1 / 2 : ℝ) ^ (k + 1) := by
        rw [mul_div_mul_right _ _ hfac_ne, ← div_pow,
          show (4 * Real.exp 1) / (8 * Real.exp 1) = 1 / 2 by
            field_simp [(Real.exp_pos 1).ne']; norm_num]

/-- Hyperbolic secant link `θ ↦ 2 / (Real.exp θ + Real.exp (-θ))` belongs to
`globallyAnalyticClass (8 * Real.exp 1)`. -/
theorem sech_mem_globallyAnalyticClass :
    (fun θ : ℝ ↦ 2 / (Real.exp θ + Real.exp (-θ))) ∈ globallyAnalyticClass (8 * Real.exp 1) := by
  let U : Set ℂ := {z : ℂ | |z.im| < Real.pi / 2}
  let F : ℂ → ℂ := fun z ↦ 2 / (Complex.exp z + Complex.exp (-z))
  have hre_eq : ∀ z : ℂ,
      (Complex.exp z + Complex.exp (-z)).re =
        (Real.exp z.re + Real.exp (-z.re)) * Real.cos z.im := fun z ↦ by
    simp only [Complex.add_re, Complex.exp_re, Complex.neg_re, Complex.neg_im, Real.cos_neg]
    ring
  have hexp_ge2 : ∀ t : ℝ, 2 ≤ Real.exp t + Real.exp (-t) := fun t ↦ by
    have hsq : 0 ≤ (Real.exp t - 1) ^ 2 := sq_nonneg _
    have hp : 0 < Real.exp t := Real.exp_pos t
    rw [Real.exp_neg]
    calc (2 : ℝ) = (2 * Real.exp t) / Real.exp t := by field_simp [hp.ne']
      _ ≤ (Real.exp t ^ 2 + 1) / Real.exp t := by gcongr; nlinarith
      _ = Real.exp t + (Real.exp t)⁻¹ := by field_simp [hp.ne']
  have hne : ∀ z ∈ U, Complex.exp z + Complex.exp (-z) ≠ 0 := fun z hz h0 ↦ by
    have hre_pos : 0 < (Complex.exp z + Complex.exp (-z)).re := by
      rw [hre_eq]
      exact mul_pos (by linarith [hexp_ge2 z.re])
        (Real.cos_pos_of_mem_Ioo (abs_lt.mp (hz : |z.im| < Real.pi / 2)))
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have him_le : ∀ (u : ℝ) (z : ℂ), |z.im| ≤ ‖z - (u : ℂ)‖ := fun u z ↦ by
    simpa [Complex.sub_im, Complex.ofReal_im, sub_zero] using Complex.abs_im_le_norm (z - (u : ℂ))
  refine cauchy_mem_globallyAnalyticClass_eight_exp (r := Real.pi / 3) (M := 2)
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    (fun x ↦ by simp [Real.pi_pos])
    ((differentiableOn_const 2).div
      ((Complex.differentiable_exp.add (Complex.differentiable_exp.comp differentiable_neg))
        |>.differentiableOn) hne)
    (fun x ↦ by simp [Complex.ofReal_exp]) (by positivity)
    (fun u z hz ↦ show |z.im| < Real.pi / 2 by
      have hnorm : ‖z - (u : ℂ)‖ ≤ Real.pi / 3 := by
        rw [← Complex.dist_eq]; exact Metric.mem_closedBall.mp hz
      linarith [him_le u z, Real.pi_pos])
    (fun u z hz ↦ by
      have him : |z.im| ≤ Real.pi / 3 := by
        have hnorm : ‖z - (u : ℂ)‖ ≤ Real.pi / 3 := by
          rw [← Complex.dist_eq]
          exact Metric.mem_closedBall.mp (Metric.sphere_subset_closedBall hz)
        exact (him_le u z).trans hnorm
      have hcos : 1 / 2 ≤ Real.cos z.im := by
        rw [← Real.cos_pi_div_three, ← Real.cos_abs z.im]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) him
      have hre1 : 1 ≤ (Complex.exp z + Complex.exp (-z)).re := by
        rw [hre_eq]; nlinarith [hexp_ge2 z.re]
      simpa [F, norm_div] using
        div_le_div_of_nonneg_left zero_le_two one_pos (hre1.trans (Complex.re_le_norm _)))
    fun k ↦ by
      have hpi3 : (1 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc 2 / (Real.pi / 3) ^ (k + 1) ≤ 2 / 1 :=
            div_le_div_of_nonneg_left zero_le_two one_pos (one_le_pow₀ hpi3)
        _ ≤ 4 * Real.exp 1 := by linarith
        _ ≤ (4 * Real.exp 1) ^ (k + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero k)

/-- Rational link `θ ↦ (1 + θ ^ 2)⁻¹` belongs to `globallyAnalyticClass (8 * Real.exp 1)`. -/
theorem inv_one_add_sq_mem_globallyAnalyticClass :
    (fun θ : ℝ ↦ (1 + θ ^ 2)⁻¹) ∈ globallyAnalyticClass (8 * Real.exp 1) := by
  let U : Set ℂ := {z : ℂ | |z.im| < 1}
  let F : ℂ → ℂ := fun z ↦ (1 + z ^ 2)⁻¹
  have hfactor : ∀ z : ℂ, 1 + z ^ 2 = (z - Complex.I) * (z + Complex.I) := fun z ↦ by
    ring_nf; simp [Complex.I_sq]; ring
  have hne : ∀ z ∈ U, 1 + z ^ 2 ≠ 0 := fun z hz h0 ↦ by
    have him : |z.im| < 1 := hz
    have him_b : -1 < z.im ∧ z.im < 1 := abs_lt.mp him
    have h1 : 0 < ‖z - Complex.I‖ := by
      have hle := Complex.abs_im_le_norm (z - Complex.I)
      simp only [Complex.sub_im, Complex.I_im] at hle
      linarith [le_abs_self (1 - z.im), abs_sub_comm z.im 1]
    have h2 : 0 < ‖z + Complex.I‖ := by
      have hle := Complex.abs_im_le_norm (z + Complex.I)
      simp only [Complex.add_im, Complex.I_im] at hle
      linarith [le_abs_self (z.im + 1)]
    rw [hfactor] at h0
    rcases mul_eq_zero.mp h0 with hm | hm
    · exact h1.ne' (norm_eq_zero.mpr hm)
    · exact h2.ne' (norm_eq_zero.mpr hm)
  have him_le : ∀ (u : ℝ) (z : ℂ), |z.im| ≤ ‖z - (u : ℂ)‖ := fun u z ↦ by
    simpa [Complex.sub_im, Complex.ofReal_im, sub_zero] using Complex.abs_im_le_norm (z - (u : ℂ))
  refine cauchy_mem_globallyAnalyticClass_eight_exp (r := 1 / 2) (M := 4)
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    (fun x ↦ by simp) (((differentiableOn_const 1).add (differentiableOn_id.pow 2)).inv hne)
    (fun x ↦ by simp) (by norm_num)
    (fun u z hz ↦ show |z.im| < 1 by
      have hnorm : ‖z - (u : ℂ)‖ ≤ 1 / 2 := by
        rw [← Complex.dist_eq]; exact Metric.mem_closedBall.mp hz
      linarith [him_le u z])
    (fun u z hz ↦ by
      have him : |z.im| ≤ 1 / 2 := by
        have hnorm : ‖z - (u : ℂ)‖ ≤ 1 / 2 := by
          rw [← Complex.dist_eq]
          exact Metric.mem_closedBall.mp (Metric.sphere_subset_closedBall hz)
        exact (him_le u z).trans hnorm
      have h1 : 1 / 2 ≤ ‖z - Complex.I‖ := by
        have hle := Complex.abs_im_le_norm (z - Complex.I)
        simp only [Complex.sub_im, Complex.I_im] at hle
        linarith [le_abs_self (1 - z.im), abs_sub_comm z.im 1, abs_le.mp him]
      have h2 : 1 / 2 ≤ ‖z + Complex.I‖ := by
        have hle := Complex.abs_im_le_norm (z + Complex.I)
        simp only [Complex.add_im, Complex.I_im] at hle
        linarith [le_abs_self (z.im + 1), abs_le.mp him]
      have hprod : (1 / 4 : ℝ) ≤ ‖1 + z ^ 2‖ := by rw [hfactor, norm_mul]; nlinarith
      simpa [F, norm_inv] using inv_anti₀ (by norm_num) hprod)
    fun k ↦ by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4_le_pow : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) :=
        le_self_pow₀ (by norm_num) (Nat.succ_ne_zero k)
      have h8_le : (4 : ℝ) * 2 ≤ 4 * Real.exp 1 := by linarith
      calc 4 / (1 / 2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k + 1) := by
            rw [one_div, inv_pow, div_inv_eq_mul]
        _ ≤ (4 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by gcongr
        _ = (4 * 2 : ℝ) ^ (k + 1) := (mul_pow 4 2 (k + 1)).symm
        _ ≤ (4 * Real.exp 1) ^ (k + 1) := pow_le_pow_left₀ (by norm_num) h8_le (k + 1)

/-- Gaussian bump link `θ ↦ Real.exp (-θ ^ 2)` belongs to
`globallyAnalyticClass (8 * Real.exp 1)`. -/
theorem exp_neg_sq_mem_globallyAnalyticClass :
    (fun θ : ℝ ↦ Real.exp (-θ ^ 2)) ∈ globallyAnalyticClass (8 * Real.exp 1) := by
  let F : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ 2)
  have him_le : ∀ (u : ℝ) (z : ℂ), |z.im| ≤ ‖z - (u : ℂ)‖ := fun u z ↦ by
    simpa [Complex.sub_im, Complex.ofReal_im, sub_zero] using Complex.abs_im_le_norm (z - (u : ℂ))
  refine cauchy_mem_globallyAnalyticClass_eight_exp (r := 1) (M := Real.exp 1)
    isOpen_univ (fun _ ↦ Set.mem_univ _)
    (Complex.differentiable_exp.comp (differentiable_id.pow 2).neg).differentiableOn
    (fun x ↦ by simp [Complex.ofReal_exp]) one_pos
    (fun _ _ _ ↦ Set.mem_univ _)
    (fun u z hz ↦ by
      have him : |z.im| ≤ 1 := by
        have hnorm : ‖z - (u : ℂ)‖ ≤ 1 := by
          rw [← Complex.dist_eq]
          exact Metric.mem_closedBall.mp (Metric.sphere_subset_closedBall hz)
        exact (him_le u z).trans hnorm
      have hsq_im : z.im ^ 2 ≤ 1 := by
        have := sq_le_sq' (abs_le.mp him).1 (abs_le.mp him).2
        linarith
      have hre : (-z ^ 2).re ≤ 1 := by
        have h : (-z ^ 2).re = z.im ^ 2 - z.re ^ 2 := by
          rw [Complex.neg_re, sq, Complex.mul_re]; ring
        linarith [sq_nonneg z.re]
      simpa [F, Complex.norm_exp] using Real.exp_le_exp.mpr hre)
    fun k ↦ by
      have he1 : (1 : ℝ) ≤ 4 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [one_pow, div_one]
      exact (by linarith [Real.exp_pos 1] : Real.exp 1 ≤ 4 * Real.exp 1).trans
        (le_self_pow₀ he1 (Nat.succ_ne_zero k))

/-- Logistic sigmoid link `θ ↦ (1 + Real.exp (-θ))⁻¹` belongs to
`globallyAnalyticClass (8 * Real.exp 1)`. -/
theorem sigmoid_mem_globallyAnalyticClass :
    (fun θ : ℝ ↦ (1 + Real.exp (-θ))⁻¹) ∈ globallyAnalyticClass (8 * Real.exp 1) := by
  let U : Set ℂ := {z : ℂ | |z.im| < Real.pi}
  let S : ℂ → ℂ := fun z ↦ (1 + Complex.exp (-z))⁻¹
  have hne : ∀ z ∈ U, 1 + Complex.exp (-z) ≠ 0 := fun z hz h0 ↦ by
    have hexp : Complex.exp (-z) = -1 := eq_neg_of_add_eq_zero_right h0
    have him0 : Real.exp (-z.re) * Real.sin z.im = 0 := by
      have h := congrArg Complex.im hexp
      simp only [Complex.exp_im, Complex.neg_re, Complex.neg_im, Real.sin_neg,
        Complex.one_im, neg_zero] at h
      linarith
    have hsin_im : Real.sin z.im = 0 :=
      (mul_eq_zero.mp him0).resolve_left (Real.exp_ne_zero (-z.re))
    have hsin : Real.sin |z.im| = 0 := by
      rcases le_total 0 z.im with hm | hm
      · rw [abs_of_nonneg hm]; exact hsin_im
      · rw [abs_of_nonpos hm, Real.sin_neg, neg_eq_zero]; exact hsin_im
    have hz0 : z.im = 0 := by_contra fun hne0 ↦ by
      linarith [Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr hne0) (hz : |z.im| < Real.pi)]
    have hre : Real.exp (-z.re) * Real.cos 0 = -1 := by
      simpa [Complex.exp_re, hz0] using congrArg Complex.re hexp
    rw [Real.cos_zero, mul_one] at hre
    linarith [Real.exp_pos (-z.re)]
  have him_le : ∀ (u : ℝ) (z : ℂ), |z.im| ≤ ‖z - (u : ℂ)‖ := fun u z ↦ by
    simpa [Complex.sub_im, Complex.ofReal_im, sub_zero] using Complex.abs_im_le_norm (z - (u : ℂ))
  refine cauchy_mem_globallyAnalyticClass_eight_exp (r := Real.pi / 2) (M := 1)
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    (fun x ↦ by simp [Real.pi_pos])
    (((differentiableOn_const 1).add
      (Complex.differentiable_exp.comp differentiable_neg).differentiableOn).inv hne)
    (fun x ↦ by simp [Complex.ofReal_exp]) (by positivity)
    (fun u z hz ↦ show |z.im| < Real.pi by
      have hnorm : ‖z - (u : ℂ)‖ ≤ Real.pi / 2 := by
        rw [← Complex.dist_eq]; exact Metric.mem_closedBall.mp hz
      linarith [him_le u z, Real.pi_pos])
    (fun u z hz ↦ by
      have him : |z.im| ≤ Real.pi / 2 := by
        have hnorm : ‖z - (u : ℂ)‖ ≤ Real.pi / 2 := by
          rw [← Complex.dist_eq]
          exact Metric.mem_closedBall.mp (Metric.sphere_subset_closedBall hz)
        exact (him_le u z).trans hnorm
      have hre1 : 1 ≤ (1 + Complex.exp (-z)).re := by
        simpa [Complex.exp_re] using le_add_of_nonneg_right (a := (1 : ℝ))
          (mul_nonneg (Real.exp_pos _).le
            (Real.cos_nonneg_of_mem_Icc (abs_le.mp (by simpa [abs_neg] using him))))
      simpa [S, norm_inv] using inv_le_one_of_one_le₀ (hre1.trans (Complex.re_le_norm _)))
    fun k ↦ by
      have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
      have he1 : (1 : ℝ) ≤ 4 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc 1 / (Real.pi / 2) ^ (k + 1) ≤ 1 / 1 :=
            div_le_div_of_nonneg_left zero_le_one one_pos (one_le_pow₀ hpi2)
        _ ≤ (4 * Real.exp 1) ^ (k + 1) := by rw [div_one]; exact one_le_pow₀ he1

/-- **Example `examples`** (Concrete globally analytic link functions):
1. `cos (a * θ + b)` and `sin (a * θ + b)` belong to `globallyAnalyticClass (2 * |a|)` for `a ≠ 0`
   (and to `globallyAnalyticClass R` for all `a, b : ℝ` and `R > 0` with `2 * |a| ≤ R`);
2. `2 / (exp θ + exp (-θ))` belongs to `globallyAnalyticClass (8 * exp 1)`;
3. `(1 + θ ^ 2)⁻¹`, `exp (-θ ^ 2)`, and `(1 + exp (-θ))⁻¹` belong to
   `globallyAnalyticClass (8 * exp 1)`. -/
theorem ex_nonlinear_links :
    (∀ a b : ℝ,
      (a ≠ 0 →
        (fun θ : ℝ ↦ Real.cos (a * θ + b)) ∈ globallyAnalyticClass (2 * |a|) ∧
        (fun θ : ℝ ↦ Real.sin (a * θ + b)) ∈ globallyAnalyticClass (2 * |a|)) ∧
      ∀ {R : ℝ}, 0 < R → 2 * |a| ≤ R →
        (fun θ : ℝ ↦ Real.cos (a * θ + b)) ∈ globallyAnalyticClass R ∧
        (fun θ : ℝ ↦ Real.sin (a * θ + b)) ∈ globallyAnalyticClass R) ∧
    (fun θ : ℝ ↦ 2 / (Real.exp θ + Real.exp (-θ))) ∈
      globallyAnalyticClass (8 * Real.exp 1) ∧
    (fun θ : ℝ ↦ (1 + θ ^ 2)⁻¹) ∈ globallyAnalyticClass (8 * Real.exp 1) ∧
    (fun θ : ℝ ↦ Real.exp (-θ ^ 2)) ∈ globallyAnalyticClass (8 * Real.exp 1) ∧
    (fun θ : ℝ ↦ (1 + Real.exp (-θ))⁻¹) ∈ globallyAnalyticClass (8 * Real.exp 1) :=
  ⟨fun a b ↦ ⟨fun ha ↦ ⟨cos_affine_mem_globallyAnalyticClass a b ha,
        sin_affine_mem_globallyAnalyticClass a b ha⟩,
      fun hR haR ↦ ⟨cos_affine_mem_globallyAnalyticClass_of_le b hR haR,
        sin_affine_mem_globallyAnalyticClass_of_le b hR haR⟩⟩,
    sech_mem_globallyAnalyticClass,
    inv_one_add_sq_mem_globallyAnalyticClass,
    exp_neg_sq_mem_globallyAnalyticClass,
    sigmoid_mem_globallyAnalyticClass⟩

end Papers.arxiv_2510_07250
