module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinh Nguyen, Keith Promislow, Brian Wetton,
   "Quasisteady patterns in interfaces: Folding and Faceting", arXiv:2501.15342v1,
   https://arxiv.org/abs/2501.15342v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15342.LocalEnergyVariations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Second Variation of Local Intrinsic Energy and $L^2(\mathbb{S})$ Gradient Flows

Exact second variation of second-order local intrinsic energies, $L^2(\mathbb{S})$ gradient flows,
the reparameterization first-integral identity, and scaled arc-length tangential velocity formulas
for closed planar curves in `arXiv:2501.15342v1` (*Quasisteady patterns in interfaces: Folding and
Faceting* by Vinh Nguyen, Keith Promislow, and Brian Wetton), formalized under standard Lean axioms.

## Main declarations

- `localSecondVarQuad`, `paperLocalSecondVarQuad`, `hasDerivAt_deriv_localIntrinsicEnergy`,
  `localSecondVarQuad_eq_paper_of_const_ratio`: exact quadratic second variation of
  `localIntrinsicEnergy` and equivalence with the factored formula when $g_1 / g$ is constant.
- `ovalCurv`, `admissibleClosedPair_oval`, `localSecondVarQuad_ne_paperLocalSecondVarQuad_oval`:
  admissible smooth closed oval curve and counterexample when $g_1 / g$ is non-constant.
- `localExtrinsicGrad`, `localGradNormalVelocity`, `hasDerivAt_localIntrinsicEnergy_evolution`:
  extrinsic $L^2(\mathbb{S})$ variation $\nabla_{\mathrm{E}}\mathcal{E}$, gradient normal velocity
  $\mathbb{V}^n_{\mathcal{E}}$, and time-derivative identity along evolving curves.
- `surfaceGrad_mul_partial_g_eq`, `extrinsicGrad_snd_eq_zero`, `g_mul_partial_g_const_of_critical`:
  vanishing tangential extrinsic variation and arc-length-weighted first integral at critical
  points.
- `localGradFlow_eq`, `localGradFlow_energy_dissipation`, `scaledArcLength_deriv_length`,
  `scaledArcLength_surfaceGrad_tangential`, `scaledArcLength_tangential_sub_zero`: explicit
  gradient-flow system, $\mathbb{V}^\tau$-independent energy dissipation, and scaled arc-length
  gauge equations.

## Source correspondence

Section 3.3 (`IA.tex:602-620`: `\eqref{e:2var-1}`, `\eqref{e:2var-2}`), Section 3.4
(`IA.tex:629-690`: `\eqref{e:ED1}`, `\eqref{e:CVE}`, `\eqref{e:W-invar}`, `\eqref{e:L2grad}`,
`\eqref{e:LI-L2GF}`, `\eqref{e:SArc}`), and Appendix Section 6.2 (`IA.tex:1288-1307`, Lemma 5
`\ref{l:Wind}`).

## Formalization Notes

In `arXiv:2501.15342v1` (`IA.tex:611-615`, `\eqref{e:2var-2}`), factoring $\frac{g_1}{g}$ pointwise
into the integrated-by-parts first variation fails when $\frac{g_1}{g}$ is non-constant, proven on
`ovalCurv` in `localSecondVarQuad_ne_paperLocalSecondVarQuad_oval`.
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open EuclideanGeometry Filter Function MeasureTheory Set
open scoped ContDiff RealInnerProductSpace Topology

local notation "PairFn" => (ℝ → ℝ) × (ℝ → ℝ)

/-! ### Internal helpers and Helmholtz linearity -/

private lemma hasDerivAt_quadPoly (a b c t : ℝ) :
    HasDerivAt (fun τ ↦ a + τ * b + τ ^ 2 / 2 * c) (b + t * c) t :=
  (((hasDerivAt_const t a).add ((hasDerivAt_id' t).mul_const b)).add
    ((((hasDerivAt_id' t).pow 2).div_const 2).mul_const c)).congr_deriv (by ring)

private lemma hasDerivAt_lin (a b t : ℝ) : HasDerivAt (fun τ ↦ a + τ * b) b t :=
  ((hasDerivAt_const t a).add ((hasDerivAt_id' t).mul_const b)).congr_deriv (by ring)

private lemma continuous_sum_fin3 {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun s ↦ ∑ i : Fin 3, f i s) := by
  simp only [Fin.sum_univ_three]; exact ((hf 0).add (hf 1)).add (hf 2)

private lemma integral_sub_eq_zero' {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : (∫ s in (0 : ℝ)..1, (f₁ s - f₂ s)) = 0) :
    (∫ s in (0 : ℝ)..1, f₁ s) = ∫ s in (0 : ℝ)..1, f₂ s := by
  rwa [intervalIntegral.integral_sub (hf₁.intervalIntegrable 0 1) (hf₂.intervalIntegrable 0 1),
    sub_eq_zero] at h

/-- Negation linearity of the surface Helmholtz operator `surfaceHelmholtz`. -/
lemma surfaceHelmholtz_neg (κ g f : ℝ → ℝ) (s : ℝ) :
    surfaceHelmholtz κ g (fun x ↦ -f x) s = -surfaceHelmholtz κ g f s := by
  rw [surfaceHelmholtz_def, surfaceHelmholtz_def, surfaceLaplacian_def, surfaceLaplacian_def,
    funext (surfaceGrad_neg g f), surfaceGrad_neg]; ring

/-- Additive linearity of the surface Helmholtz operator `surfaceHelmholtz` on $C^2$ functions. -/
lemma surfaceHelmholtz_add {κ g f₁ f₂ : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_ne : ∀ s, g s ≠ 0) (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (s : ℝ) :
    surfaceHelmholtz κ g (fun x ↦ f₁ x + f₂ x) s =
      surfaceHelmholtz κ g f₁ s + surfaceHelmholtz κ g f₂ s := by
  have hd : surfaceGrad g (fun x ↦ f₁ x + f₂ x) = fun x ↦ surfaceGrad g f₁ x + surfaceGrad g f₂ x :=
    funext fun x ↦ surfaceGrad_add (hf₁.differentiable (by norm_num) x)
      (hf₂.differentiable (by norm_num) x) g
  have h1 := contDiff_surfaceGrad_of hg le_rfl hg_ne hf₁ (by norm_num)
  have h2 := contDiff_surfaceGrad_of hg le_rfl hg_ne hf₂ (by norm_num)
  rw [surfaceHelmholtz_def, surfaceHelmholtz_def, surfaceHelmholtz_def, surfaceLaplacian_def, hd,
    surfaceGrad_add (h1.differentiable one_ne_zero s) (h2.differentiable one_ne_zero s) g,
    ← surfaceLaplacian_def, ← surfaceLaplacian_def]; ring

private lemma continuous_curvGradVar {κ g : ℝ → ℝ} {U : PairFn} (hκ : ContDiff ℝ 2 κ)
    (hg : ContDiff ℝ 1 g) (hg_ne : ∀ s, g s ≠ 0) (hU1 : ContDiff ℝ 2 U.1) (hU2 : ContDiff ℝ 1 U.2)
    (i : Fin 3) : Continuous (curvGradVar₁ κ g U i) ∧ Continuous (curvGradVar₂ κ g U i) := by
  have hp : ContDiff ℝ 1 (surfaceGrad g κ) :=
    contDiff_surfaceGrad_of hg le_rfl hg_ne hκ (by norm_num)
  have hpU : ContDiff ℝ 1 (surfaceGrad g U.1) :=
    contDiff_surfaceGrad_of hg le_rfl hg_ne hU1 (by norm_num)
  have hq := (contDiff_surfaceLaplacian_of (n := 0) hg (by norm_num) hg_ne hκ
    (by norm_num)).continuous
  have hqU := (contDiff_surfaceLaplacian_of (n := 0) hg (by norm_num) hg_ne hU1
    (by norm_num)).continuous
  have hgc := hg.continuous; have hU2c := hU2.continuous
  have hpc := hp.continuous; have hpUc := hpU.continuous
  fin_cases i
  · change Continuous (curvGradVar₁ κ g U 0) ∧ Continuous (curvGradVar₂ κ g U 0)
    rw [funext (curvGradVar₁_zero_apply κ g U), funext (curvGradVar₂_zero_apply κ g U)]
    exact ⟨hU1.continuous, continuous_const⟩
  · change Continuous (curvGradVar₁ κ g U 1) ∧ Continuous (curvGradVar₂ κ g U 1)
    rw [funext (curvGradVar₁_one_apply κ g U), funext (curvGradVar₂_one_apply κ g U)]
    exact ⟨by fun_prop (disch := intro s; exact hg_ne s),
      by fun_prop (disch := intro s; first | exact hg_ne s | exact pow_ne_zero 2 (hg_ne s))⟩
  · change Continuous (curvGradVar₁ κ g U 2) ∧ Continuous (curvGradVar₂ κ g U 2)
    have hg1 := (contDiff_surfaceGrad_of (n := 0) hg (by norm_num) hg_ne
      ((hU2.div hg hg_ne).mul hp) (by norm_num)).continuous
    have hg2 := (contDiff_surfaceGrad_of (n := 0) hg (by norm_num) hg_ne
      ((hU2.div hg hg_ne).mul hpU) (by norm_num)).continuous
    have hg3 := (contDiff_surfaceGrad_of (n := 0) hg (by norm_num) hg_ne
      (((contDiff_const (c := (2 : ℝ)).mul (hU2.pow 2)).div (hg.pow 2)
        (fun s ↦ pow_ne_zero 2 (hg_ne s))).mul hp) (by norm_num)).continuous
    rw [funext (curvGradVar₁_two_apply κ g U), funext (curvGradVar₂_two_apply κ g U)]
    simp_rw [surfaceLaplacianVar₁_def, surfaceLaplacianVar₂_def]
    exact ⟨by fun_prop (disch := intro s; exact hg_ne s),
      by fun_prop (disch := intro s; first | exact hg_ne s | exact pow_ne_zero 2 (hg_ne s))⟩

/-! ### 1. Second variation of second-order local intrinsic energy -/

/-- Quadratic part $\langle [\nabla_{\mathrm{I}}^2 \mathcal{E}] U_1, U_1 \rangle_{L^2(\mathbb{S})}$
of the second variation of `localIntrinsicEnergy`. -/
noncomputable def localSecondVarQuad (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (U₁ : PairFn) : ℝ :=
  surfaceIntegral g (fun s ↦
    (∑ i : Fin 3, ∑ j : Fin 3,
      densityPartial₂ F i j (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₁ κ g U₁ i s * curvGradVar₁ κ g U₁ j s) +
    (∑ i : Fin 3,
      2 * densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₁ κ g U₁ i s * (U₁.2 s / g s)) +
    (∑ i : Fin 3,
      densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₂ κ g U₁ i s))
lemma localSecondVarQuad_def (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (U₁ : PairFn) :
    localSecondVarQuad F κ g U₁ = surfaceIntegral g (fun s ↦
      (∑ i : Fin 3, ∑ j : Fin 3,
        densityPartial₂ F i j (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
          curvGradVar₁ κ g U₁ i s * curvGradVar₁ κ g U₁ j s) +
      (∑ i : Fin 3,
        2 * densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
          curvGradVar₁ κ g U₁ i s * (U₁.2 s / g s)) +
      (∑ i : Fin 3,
        densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
          curvGradVar₂ κ g U₁ i s)) := rfl

/-- Unrepaired second-variation expression factoring $\frac{g_1}{g}$ pointwise into the
integrated-by-parts first variation. -/
noncomputable def paperLocalSecondVarQuad (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (U₁ : PairFn) : ℝ :=
  surfaceIntegral g (fun s ↦
    (∑ i : Fin 3, ∑ j : Fin 3,
      densityPartial₂ F i j (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₁ κ g U₁ i s * curvGradVar₁ κ g U₁ j s) +
    (∑ i : Fin 3,
      densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₂ κ g U₁ i s) +
    2 * ((localIntrinsicGrad F κ g).1 s * U₁.1 s + (localIntrinsicGrad F κ g).2 s * U₁.2 s -
      F (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) * (U₁.2 s / g s)) * (U₁.2 s / g s))
lemma paperLocalSecondVarQuad_def (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (U₁ : PairFn) :
    paperLocalSecondVarQuad F κ g U₁ = surfaceIntegral g (fun s ↦
      (∑ i : Fin 3, ∑ j : Fin 3,
        densityPartial₂ F i j (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
          curvGradVar₁ κ g U₁ i s * curvGradVar₁ κ g U₁ j s) +
      (∑ i : Fin 3,
        densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
          curvGradVar₂ κ g U₁ i s) +
      2 * ((localIntrinsicGrad F κ g).1 s * U₁.1 s + (localIntrinsicGrad F κ g).2 s * U₁.2 s -
        F (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) * (U₁.2 s / g s)) *
        (U₁.2 s / g s)) := rfl

/-- Exact second variation of `localIntrinsicEnergy` along
$U(\delta) = U + \delta U_1 + \frac{\delta^2}{2} U_2$ at $\delta = 0$. -/
theorem hasDerivAt_deriv_localIntrinsicEnergy {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ} {U₁ U₂ : PairFn}
    (hF : ContDiff ℝ 3 (densityUncurry3 F)) (hκ : ContDiff ℝ 4 κ) (hg : ContDiff ℝ 3 g)
    (hκ_per : Periodic κ 1) (hg_per : Periodic g 1) (hg_ne : ∀ s, g s ≠ 0)
    (hU₁κ : ContDiff ℝ 4 U₁.1) (hU₁g : ContDiff ℝ 3 U₁.2)
    (hU₂κ : ContDiff ℝ 4 U₂.1) (hU₂κ_per : Periodic U₂.1 1)
    (hU₂g : ContDiff ℝ 3 U₂.2) (hU₂g_per : Periodic U₂.2 1) :
    HasDerivAt (fun δ ↦ deriv (fun τ ↦ localIntrinsicEnergy F
        (fun s ↦ κ s + τ * U₁.1 s + τ ^ 2 / 2 * U₂.1 s)
        (fun s ↦ g s + τ * U₁.2 s + τ ^ 2 / 2 * U₂.2 s)) δ)
      (localSecondVarQuad F κ g U₁ + surfacePairInner g (localIntrinsicGrad F κ g) U₂) 0 := by
  let κf := fun s δ ↦ κ s + δ * U₁.1 s + δ ^ 2 / 2 * U₂.1 s
  let gf := fun s δ ↦ g s + δ * U₁.2 s + δ ^ 2 / 2 * U₂.2 s
  have hκf : ContDiff ℝ 4 (Function.uncurry κf) :=
    ((hκ.comp contDiff_fst).add (contDiff_snd.mul (hU₁κ.comp contDiff_fst))).add
      (((contDiff_snd.pow 2).div_const 2).mul (hU₂κ.comp contDiff_fst))
  have hgf : ContDiff ℝ 3 (Function.uncurry gf) :=
    ((hg.comp contDiff_fst).add (contDiff_snd.mul (hU₁g.comp contDiff_fst))).add
      (((contDiff_snd.pow 2).div_const 2).mul (hU₂g.comp contDiff_fst))
  have hg_sl (δ : ℝ) : ContDiff ℝ 3 (fun s ↦ gf s δ) := hgf.comp (contDiff_id.prodMk contDiff_const)
  have hκ_sl (δ : ℝ) : ContDiff ℝ 4 (fun s ↦ κf s δ) := hκf.comp (contDiff_id.prodMk contDiff_const)
  refine (hasDerivAt_deriv_localIntrinsicEnergy_family_integral (t₀ := 0)
    (hF.of_le (by norm_num)) hκf hgf (by simpa [gf] using hg_ne)).congr_deriv ?_
  rw [← localFirstVarRaw_eq_surfacePairInner hF hκ hg hκ_per hg_per hg_ne
    (hU₂κ.of_le (by norm_num)) hU₂κ_per (hU₂g.of_le (by norm_num)) hU₂g_per,
    localSecondVarQuad_def, surfaceIntegral_def, surfaceIntegral_def]
  have hg1 := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hκ2 := hκ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hC1 (i : Fin 3) := (continuous_curvGradVar hκ2 hg1 hg_ne (hU₁κ.of_le (by norm_num))
    (hU₁g.of_le (by norm_num)) i).1
  have hC2 (i : Fin 3) := (continuous_curvGradVar hκ2 hg1 hg_ne (hU₁κ.of_le (by norm_num))
    (hU₁g.of_le (by norm_num)) i).2
  have hCu2 (i : Fin 3) := (continuous_curvGradVar hκ2 hg1 hg_ne (hU₂κ.of_le (by norm_num))
    (hU₂g.of_le (by norm_num)) i).1
  have hX_c : Continuous (fun s ↦ (surfaceLaplacian g κ s, surfaceGrad g κ s, κ s)) :=
    ((contDiff_surfaceLaplacian_of (n := 0) hg1 (by norm_num) hg_ne hκ2
      (by norm_num)).continuous).prodMk
      (((contDiff_surfaceGrad_of (n := 0) hg1 (by norm_num) hg_ne hκ
        (by norm_num)).continuous).prodMk hκ.continuous)
  have hFi_c (i : Fin 3) : Continuous (fun s ↦
      densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s)) :=
    ((contDiff_densityPartial (n := 0) hF (by norm_num) i).continuous).comp hX_c
  have hFij_c (i j : Fin 3) : Continuous (fun s ↦
      densityPartial₂ F i j (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s)) :=
    ((contDiff_densityPartial (n := 0) (contDiff_densityPartial (n := 1) hF (by norm_num) i)
      (by norm_num) j).continuous).comp hX_c
  have hF_c := hF.continuous.comp hX_c
  have hi₁ : IntervalIntegrable (fun s ↦ g s • ((∑ i : Fin 3, ∑ j : Fin 3,
      densityPartial₂ F i j (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₁ κ g U₁ i s * curvGradVar₁ κ g U₁ j s) +
      (∑ i : Fin 3, 2 * densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₁ κ g U₁ i s * (U₁.2 s / g s)) +
      (∑ i : Fin 3, densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₂ κ g U₁ i s))) volume 0 1 :=
    (hg.continuous.smul (((continuous_sum_fin3 fun i ↦ continuous_sum_fin3 fun j ↦
      ((hFij_c i j).mul (hC1 i)).mul (hC1 j)).add
      (continuous_sum_fin3 fun i ↦ (((continuous_const.mul (hFi_c i)).mul (hC1 i)).mul
        (hU₁g.continuous.div hg.continuous hg_ne)))).add
      (continuous_sum_fin3 fun i ↦ (hFi_c i).mul (hC2 i)))).intervalIntegrable 0 1
  have hi₂ : IntervalIntegrable (fun s ↦ g s • ((∑ i : Fin 3,
      densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₁ κ g U₂ i s) +
      F (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) * (U₂.2 s / g s))) volume 0 1 :=
    (hg.continuous.smul ((continuous_sum_fin3 fun i ↦ (hFi_c i).mul (hCu2 i)).add
      (hF_c.mul (hU₂g.continuous.div hg.continuous hg_ne)))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add hi₁ hi₂]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  let c (k : Fin 3) (τ : ℝ) : ℝ := curvGradIter (fun u ↦ gf u τ) (fun u ↦ κf u τ) k s
  have hd_g (τ : ℝ) : HasDerivAt (fun r ↦ gf s r) (U₁.2 s + τ * U₂.2 s) τ :=
    hasDerivAt_quadPoly (g s) (U₁.2 s) (U₂.2 s) τ
  have hd_c_ev (k : Fin 3) : ∀ᶠ τ in 𝓝 (0 : ℝ), DifferentiableAt ℝ (c k) τ := by
    filter_upwards [(hd_g 0).continuousAt.eventually_ne (by simpa [gf] using hg_ne s)]
      with τ hneτ
    let κs := fun r ↦ deriv (fun u ↦ κf u r) s
    let κss := fun r ↦ deriv (fun u ↦ deriv (fun v ↦ κf v r) u) s
    let gs := fun r ↦ deriv (fun u ↦ gf u r) s
    have hcd1 : c k =ᶠ[𝓝 τ] fun r ↦ match k with
        | 0 => κf s r | 1 => κs r / gf s r | 2 => (κss r * gf s r - κs r * gs r) / gf s r ^ 3 := by
      filter_upwards [(hd_g τ).continuousAt.eventually_ne hneτ] with r hr
      fin_cases k
      · rfl
      · simp [c, κs, surfaceGrad_real_apply]
      · exact surfaceLaplacian_apply_deriv ((hg_sl r).differentiable (by norm_num) s) hr
          ((((hκ_sl r).of_le (by norm_num)).deriv' (n := 1)).differentiable one_ne_zero s)
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hcd1
    have hd_κs : DifferentiableAt ℝ κs τ := by
      have heq : κs = fun r ↦ deriv κ s + r * deriv U₁.1 s + r ^ 2 / 2 * deriv U₂.1 s :=
        funext fun r ↦ (((hκ.differentiable (by norm_num) s).hasDerivAt.add
          ((hU₁κ.differentiable (by norm_num) s).hasDerivAt.const_mul r)).add
            ((hU₂κ.differentiable (by norm_num) s).hasDerivAt.const_mul (r ^ 2 / 2))).deriv
      rw [heq]; exact (hasDerivAt_quadPoly _ _ _ τ).differentiableAt
    have hd_gs : DifferentiableAt ℝ gs τ := by
      have heq : gs = fun r ↦ deriv g s + r * deriv U₁.2 s + r ^ 2 / 2 * deriv U₂.2 s :=
        funext fun r ↦ (((hg.differentiable (by norm_num) s).hasDerivAt.add
          ((hU₁g.differentiable (by norm_num) s).hasDerivAt.const_mul r)).add
            ((hU₂g.differentiable (by norm_num) s).hasDerivAt.const_mul (r ^ 2 / 2))).deriv
      rw [heq]; exact (hasDerivAt_quadPoly _ _ _ τ).differentiableAt
    have hd_κss : DifferentiableAt ℝ κss τ := by
      have d2 (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) :=
        (((hf.of_le (by norm_num)).deriv' (n := 1)).differentiable one_ne_zero s).hasDerivAt
      have heq : κss = fun r ↦
          deriv (deriv κ) s + r * deriv (deriv U₁.1) s + r ^ 2 / 2 * deriv (deriv U₂.1) s :=
        funext fun r ↦ by
          have hd1 : deriv (fun v ↦ κf v r) =
              fun u ↦ deriv κ u + r * deriv U₁.1 u + r ^ 2 / 2 * deriv U₂.1 u :=
            funext fun u ↦ (((hκ.differentiable (by norm_num) u).hasDerivAt.add
              ((hU₁κ.differentiable (by norm_num) u).hasDerivAt.const_mul r)).add
                ((hU₂κ.differentiable (by norm_num) u).hasDerivAt.const_mul (r ^ 2 / 2))).deriv
          dsimp [κss]; rw [hd1]
          exact (((d2 κ hκ).add ((d2 U₁.1 hU₁κ).const_mul r)).add
            ((d2 U₂.1 hU₂κ).const_mul (r ^ 2 / 2))).deriv
      rw [heq]; exact (hasDerivAt_quadPoly _ _ _ τ).differentiableAt
    fin_cases k
    · exact (hasDerivAt_quadPoly (κ s) (U₁.1 s) (U₂.1 s) τ).differentiableAt
    · exact hd_κs.div (hd_g τ).differentiableAt hneτ
    · exact ((hd_κss.mul (hd_g τ).differentiableAt).sub (hd_κs.mul hd_gs)).div
        ((hd_g τ).differentiableAt.pow 3) (pow_ne_zero 3 hneτ)
  have hd1_ev : (fun τ ↦ deriv (fun r ↦ gf s r * F (c 2 r) (c 1 r) (c 0 r)) τ) =ᶠ[𝓝 0] fun τ ↦
      (U₁.2 s + τ * U₂.2 s) * F (c 2 τ) (c 1 τ) (c 0 τ) +
      gf s τ * (densityPartial F 2 (c 2 τ) (c 1 τ) (c 0 τ) * deriv (c 2) τ +
        densityPartial F 1 (c 2 τ) (c 1 τ) (c 0 τ) * deriv (c 1) τ +
        densityPartial F 0 (c 2 τ) (c 1 τ) (c 0 τ) * deriv (c 0) τ) := by
    filter_upwards [hd_c_ev 0, hd_c_ev 1, hd_c_ev 2] with τ h0 h1 h2
    exact ((hd_g τ).mul (hasDerivAt_comp3 (hF.differentiable (by norm_num))
      h2.hasDerivAt h1.hasDerivAt h0.hasDerivAt)).deriv
  have hd_c0 (k : Fin 3) := hasDerivAt_curvGradIter_quadPerturb (U₁ := U₁) (U₂ := U₂)
    (hg.differentiable (by norm_num) s) (hU₁g.differentiable (by norm_num) s)
    (hU₂g.differentiable (by norm_num) s) (hg_ne s) hκ2 (hU₁κ.of_le (by norm_num))
    (hU₂κ.of_le (by norm_num)) k
  have hd2_c0 (k : Fin 3) := hasDerivAt_deriv_curvGradIter_quadPerturb (U₁ := U₁) (U₂ := U₂)
    (hg.differentiable (by norm_num) s) (hU₁g.differentiable (by norm_num) s)
    (hU₂g.differentiable (by norm_num) s) (hg_ne s) hκ2 (hU₁κ.of_le (by norm_num))
    (hU₂κ.of_le (by norm_num)) k
  have hd_g' := hasDerivAt_lin (U₁.2 s) (U₂.2 s) 0
  have hd_F0 := hasDerivAt_comp3 (hF.differentiable (by norm_num)) (hd_c0 2) (hd_c0 1) (hd_c0 0)
  have hd_Fi (i : Fin 3) := hasDerivAt_comp3
    ((contDiff_densityPartial (n := 1) hF (by norm_num) i).differentiable one_ne_zero)
    (hd_c0 2) (hd_c0 1) (hd_c0 0)
  have hd_tot := ((hd_g'.mul hd_F0).add ((hd_g 0).mul
    ((((hd_Fi 2).mul (hd2_c0 2)).add ((hd_Fi 1).mul (hd2_c0 1))).add
      ((hd_Fi 0).mul (hd2_c0 0))))).congr_of_eventuallyEq hd1_ev
  rw [hd_tot.deriv]
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [(hd_c0 0).deriv, (hd_c0 1).deriv, (hd_c0 2).deriv]
  simp only [gf, zero_mul, add_zero, zero_pow two_ne_zero, zero_div, curvGradIter_zero_apply,
    curvGradIter_one_apply, curvGradIter_two_apply, Fin.sum_univ_three, smul_eq_mul,
    ← densityPartial₂_def]
  field_simp [hg_ne s]; ring

/-- When $g_1 / g$ is spatially constant, `paperLocalSecondVarQuad` agrees with
`localSecondVarQuad`. -/
theorem localSecondVarQuad_eq_paper_of_const_ratio {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ} {U₁ : PairFn}
    {c : ℝ} (hF : ContDiff ℝ 3 (densityUncurry3 F)) (hκ : ContDiff ℝ 4 κ) (hg : ContDiff ℝ 3 g)
    (hκ_per : Periodic κ 1) (hg_per : Periodic g 1) (hg_ne : ∀ s, g s ≠ 0)
    (hU₁κ : ContDiff ℝ 2 U₁.1) (hU₁κ_per : Periodic U₁.1 1) (hU₁g : ∀ s, U₁.2 s = c * g s) :
    localSecondVarQuad F κ g U₁ = paperLocalSecondVarQuad F κ g U₁ := by
  have hU₁g_cd : ContDiff ℝ 1 U₁.2 := by
    rw [funext hU₁g]; exact contDiff_const.mul (hg.of_le (by norm_num))
  have hU₁g_per : Periodic U₁.2 1 := fun s ↦ by rw [hU₁g, hU₁g, hg_per s]
  have hrat (s : ℝ) : U₁.2 s / g s = c := by rw [hU₁g s, mul_div_cancel_right₀ c (hg_ne s)]
  have hraw := localFirstVarRaw_eq_surfacePairInner hF hκ hg hκ_per hg_per hg_ne
    hU₁κ hU₁κ_per hU₁g_cd hU₁g_per
  have hg1 := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hκ2 := hκ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hX_c : Continuous (fun s ↦ (surfaceLaplacian g κ s, surfaceGrad g κ s, κ s)) :=
    ((contDiff_surfaceLaplacian_of (n := 0) hg1 (by norm_num) hg_ne hκ2
      (by norm_num)).continuous).prodMk
      (((contDiff_surfaceGrad_of (n := 0) hg1 (by norm_num) hg_ne hκ
        (by norm_num)).continuous).prodMk hκ.continuous)
  have hFi_c (i : Fin 3) : Continuous (fun s ↦
      densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s)) :=
    ((contDiff_densityPartial (n := 0) hF (by norm_num) i).continuous).comp hX_c
  have hFij_c (i j : Fin 3) : Continuous (fun s ↦
      densityPartial₂ F i j (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s)) :=
    ((contDiff_densityPartial (n := 0) (contDiff_densityPartial (n := 1) hF (by norm_num) i)
      (by norm_num) j).continuous).comp hX_c
  have hFc := hF.continuous.comp hX_c
  have hGc := contDiff_localIntrinsicGrad (n := 0) (by simpa using hF) (by simpa using hκ)
    (by simpa using hg) hg_ne
  have hC1 (i : Fin 3) := (continuous_curvGradVar hκ2 hg1 hg_ne hU₁κ hU₁g_cd i).1
  have hC2 (i : Fin 3) := (continuous_curvGradVar hκ2 hg1 hg_ne hU₁κ hU₁g_cd i).2
  simp only [localSecondVarQuad_def, paperLocalSecondVarQuad_def, surfaceIntegral_def,
    surfacePairInner_def, smul_eq_mul, hrat] at hraw ⊢
  refine integral_sub_eq_zero'
    (hg.continuous.mul (((continuous_sum_fin3 fun i ↦ continuous_sum_fin3 fun j ↦
      ((hFij_c i j).mul (hC1 i)).mul (hC1 j)).add
      (continuous_sum_fin3 fun i ↦ (((continuous_const.mul (hFi_c i)).mul (hC1 i)).mul
        continuous_const))).add (continuous_sum_fin3 fun i ↦ (hFi_c i).mul (hC2 i))))
    (hg.continuous.mul (((continuous_sum_fin3 fun i ↦ continuous_sum_fin3 fun j ↦
      ((hFij_c i j).mul (hC1 i)).mul (hC1 j)).add
      (continuous_sum_fin3 fun i ↦ (hFi_c i).mul (hC2 i))).add
      ((continuous_const.mul (((hGc.1.continuous.mul hU₁κ.continuous).add
        (hGc.2.continuous.mul hU₁g_cd.continuous)).sub (hFc.mul continuous_const))).mul
        continuous_const))) ?_
  have hdiff : (fun s ↦ g s * ((∑ i : Fin 3, ∑ j : Fin 3,
      densityPartial₂ F i j (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₁ κ g U₁ i s * curvGradVar₁ κ g U₁ j s) +
      (∑ i : Fin 3, 2 * densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₁ κ g U₁ i s * c) +
      (∑ i : Fin 3, densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₂ κ g U₁ i s)) -
      g s * ((∑ i : Fin 3, ∑ j : Fin 3,
        densityPartial₂ F i j (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
          curvGradVar₁ κ g U₁ i s * curvGradVar₁ κ g U₁ j s) +
      (∑ i : Fin 3, densityPartial F i (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) *
        curvGradVar₂ κ g U₁ i s) +
      2 * ((localIntrinsicGrad F κ g).1 s * U₁.1 s + (localIntrinsicGrad F κ g).2 s * U₁.2 s -
        F (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) * c) * c)) =
      fun s ↦ (2 * c) * (g s * ((∑ i : Fin 3, densityPartial F i (surfaceLaplacian g κ s)
          (surfaceGrad g κ s) (κ s) * curvGradVar₁ κ g U₁ i s) +
          F (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) * c) -
        ((localIntrinsicGrad F κ g).1 s * U₁.1 s + (localIntrinsicGrad F κ g).2 s * U₁.2 s) *
          g s) := by ext s; simp only [Fin.sum_univ_three]; ring
  have hia : IntervalIntegrable (fun s ↦ g s * ((∑ i : Fin 3, densityPartial F i
      (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) * curvGradVar₁ κ g U₁ i s) +
      F (surfaceLaplacian g κ s) (surfaceGrad g κ s) (κ s) * c)) volume 0 1 :=
    (hg.continuous.mul ((continuous_sum_fin3 fun i ↦ (hFi_c i).mul (hC1 i)).add
      (hFc.mul continuous_const))).intervalIntegrable 0 1
  have hib : IntervalIntegrable (fun s ↦ ((localIntrinsicGrad F κ g).1 s * U₁.1 s +
      (localIntrinsicGrad F κ g).2 s * U₁.2 s) * g s) volume 0 1 :=
    (((hGc.1.continuous.mul hU₁κ.continuous).add
      (hGc.2.continuous.mul hU₁g_cd.continuous)).mul hg.continuous).intervalIntegrable 0 1
  rw [hdiff, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hia hib,
    hraw, sub_self, mul_zero]

/-- Smooth closed oval curvature $\kappa_{\mathrm{oval}}(s) = 2\pi + \cos(4\pi s)$. -/
noncomputable def ovalCurv (s : ℝ) : ℝ := 2 * Real.pi + Real.cos (4 * Real.pi * s)
lemma ovalCurv_def (s : ℝ) : ovalCurv s = 2 * Real.pi + Real.cos (4 * Real.pi * s) := rfl

/-- The oval pair $(\kappa_{\mathrm{oval}}, 1)$ belongs to `AdmissibleClosedPair`. -/
theorem admissibleClosedPair_oval : AdmissibleClosedPair ovalCurv (fun _ ↦ 1) := by
  have hcd : ContDiff ℝ ⊤ ovalCurv :=
    contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hper : Periodic ovalCurv 1 := fun s ↦ by
    simp only [ovalCurv_def]
    rw [mul_add, mul_one, show 4 * Real.pi * s + 4 * Real.pi =
      (4 * Real.pi * s + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  refine ⟨MemCircleSobolevPos.of_contDiff_top hcd hper (by norm_num),
    MemCircleSobolevPos.const (by norm_num) 1, fun _ ↦ zero_lt_one, ?_⟩
  rw [closureConstraint_eq_zero_iff]
  have hdθ (u : ℝ) : HasDerivAt
      (fun x ↦ 2 * Real.pi * x + Real.sin (4 * Real.pi * x) / (4 * Real.pi))
      (ovalCurv u * 1) u := by
    have h1 : HasDerivAt (fun x ↦ 2 * Real.pi * x) (2 * Real.pi) u := by
      simpa using (hasDerivAt_id' u).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun x ↦ Real.sin (4 * Real.pi * x) / (4 * Real.pi))
        (Real.cos (4 * Real.pi * u)) u :=
      (((Real.hasDerivAt_sin (4 * Real.pi * u)).comp u
        ((hasDerivAt_id' u).const_mul (4 * Real.pi))).div_const (4 * Real.pi)).congr_deriv
        (by field_simp [Real.pi_pos.ne'])
    exact ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [ovalCurv_def]; ring)
  have hθ (s : ℝ) : reconstructedAngle ovalCurv (fun _ ↦ 1) s =
      2 * Real.pi * s + Real.sin (4 * Real.pi * s) / (4 * Real.pi) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun u _ ↦ hdθ u) ((hcd.continuous.mul continuous_const).intervalIntegrable 0 s)
    simpa [reconstructedAngle_def] using hftc
  have h2pi : surfaceIntegral (fun _ ↦ 1) ovalCurv = 2 * Real.pi := by
    rw [← periodJump_reconstructedAngle, periodJump_def, hθ 1, hθ 0]
    have hsin : Real.sin (4 * Real.pi) = 0 := by
      rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
        Real.sin_two_pi]
    simp [hsin]
  refine ⟨?_, h2pi⟩
  have hhalf (s : ℝ) : angleTangent (reconstructedAngle ovalCurv (fun _ ↦ 1) (s + 1 / 2)) =
      -angleTangent (reconstructedAngle ovalCurv (fun _ ↦ 1) s) := by
    have hθh : reconstructedAngle ovalCurv (fun _ ↦ 1) (s + 1 / 2) =
        reconstructedAngle ovalCurv (fun _ ↦ 1) s + Real.pi := by
      rw [hθ (s + 1 / 2), hθ s, show 4 * Real.pi * (s + 1 / 2) = 4 * Real.pi * s + 2 * Real.pi by
        ring, Real.sin_add_two_pi]; ring
    rw [hθh]; ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
  have hc : Continuous (fun s ↦ angleTangent (reconstructedAngle ovalCurv (fun _ ↦ 1) s)) :=
    (contDiff_angleTangent (n := 0)).continuous.comp (by rw [funext hθ]; fun_prop)
  rw [surfaceIntegral_def]; simp only [one_smul]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) 1)]
  have hshift :
      (∫ s in (1 / 2 : ℝ)..1, angleTangent (reconstructedAngle ovalCurv (fun _ ↦ 1) s)) =
      ∫ s in (0 : ℝ)..(1 / 2),
        angleTangent (reconstructedAngle ovalCurv (fun _ ↦ 1) (s + 1 / 2)) := by
    have h := (intervalIntegral.integral_comp_add_right
      (fun s ↦ angleTangent (reconstructedAngle ovalCurv (fun _ ↦ 1) s)) (1 / 2)
      (a := 0) (b := 1 / 2)).symm
    rwa [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
  rw [hshift, intervalIntegral.integral_congr (fun s _ ↦ hhalf s),
    intervalIntegral.integral_neg, add_neg_cancel]

/-- On `ovalCurv` with $F(q, p, \kappa) = \frac{1}{2} p^2$, `paperLocalSecondVarQuad` disagrees
with `localSecondVarQuad` along $U_1 = \mathcal{M}(0, \sin(4\pi s))$. -/
theorem localSecondVarQuad_ne_paperLocalSecondVarQuad_oval :
    let F : ℝ → ℝ → ℝ → ℝ := fun _ p _ ↦ p ^ 2 / 2
    let U₁ : PairFn :=
      extrinsicToIntrinsic ovalCurv (fun _ ↦ 1) (fun _ ↦ 0, fun s ↦ Real.sin (4 * Real.pi * s))
    localSecondVarQuad F ovalCurv (fun _ ↦ 1) U₁ ≠
      paperLocalSecondVarQuad F ovalCurv (fun _ ↦ 1) U₁ := by
  intro F U₁
  have hF0 (q p k : ℝ) : densityPartial F 0 q p k = 0 := by simp [F]
  have hF1 (q p k : ℝ) : densityPartial F 1 q p k = p :=
    (show HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) p p by
      convert ((hasDerivAt_id' p).pow 2).div_const 2 using 1; ring).deriv
  have hF2 (q p k : ℝ) : densityPartial F 2 q p k = 0 := by simp [F]
  have hFij (i j : Fin 3) (q p k : ℝ) :
      densityPartial₂ F i j q p k = if i = 1 ∧ j = 1 then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [densityPartial₂_def, F, hF1]
  have hdgκ (s : ℝ) : surfaceGrad (fun _ ↦ 1) ovalCurv s =
      -4 * Real.pi * Real.sin (4 * Real.pi * s) := by
    have hd : HasDerivAt ovalCurv (-4 * Real.pi * Real.sin (4 * Real.pi * s)) s :=
      ((hasDerivAt_const s (2 * Real.pi)).add ((Real.hasDerivAt_cos (4 * Real.pi * s)).comp
        s ((hasDerivAt_id' s).const_mul (4 * Real.pi)))).congr_deriv (by ring)
    simp [surfaceGrad_real_apply, hd.deriv]
  have hdlκ (s : ℝ) : surfaceLaplacian (fun _ ↦ 1) ovalCurv s =
      -16 * Real.pi ^ 2 * Real.cos (4 * Real.pi * s) := by
    have hd : HasDerivAt (fun u ↦ -4 * Real.pi * Real.sin (4 * Real.pi * u))
        (-16 * Real.pi ^ 2 * Real.cos (4 * Real.pi * s)) s :=
      (((Real.hasDerivAt_sin (4 * Real.pi * s)).comp s
        ((hasDerivAt_id' s).const_mul (4 * Real.pi))).const_mul (-4 * Real.pi)).congr_deriv
        (by ring)
    rw [surfaceLaplacian_def, surfaceGrad_real_apply, funext hdgκ, hd.deriv, div_one]
  have hU1_fst (s : ℝ) : U₁.1 s = -4 * Real.pi * Real.sin (4 * Real.pi * s) ^ 2 := by
    simp [U₁, surfaceHelmholtz_def, hdgκ s]; ring
  have hU1_snd (s : ℝ) : U₁.2 s = 4 * Real.pi * Real.cos (4 * Real.pi * s) := by
    have hd : HasDerivAt (fun u ↦ Real.sin (4 * Real.pi * u))
        (4 * Real.pi * Real.cos (4 * Real.pi * s)) s :=
      ((Real.hasDerivAt_sin (4 * Real.pi * s)).comp s
        ((hasDerivAt_id' s).const_mul (4 * Real.pi))).congr_deriv (by ring)
    simp [U₁, surfaceGrad_real_apply, hd.deriv]
  have hgrad1 (s : ℝ) : (localIntrinsicGrad F ovalCurv (fun _ ↦ 1)).1 s =
      -surfaceLaplacian (fun _ ↦ 1) ovalCurv s := by
    simp only [localIntrinsicGrad_fst_apply, hF0, hF1, hF2, add_zero, surfaceLaplacian_const,
      zero_sub]; rfl
  have hgrad2 (s : ℝ) : (localIntrinsicGrad F ovalCurv (fun _ ↦ 1)).2 s =
      -(surfaceGrad (fun _ ↦ 1) ovalCurv s) ^ 2 / 2 := by
    simp only [localIntrinsicGrad_snd_apply, hF1, hF2, F, surfaceGrad_const, zero_mul, neg_zero,
      zero_add, div_one]; ring
  have hU1_cd2 : ContDiff ℝ 2 U₁.1 := by
    rw [funext hU1_fst]
    exact contDiff_const.mul ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2)
  have hU2_cd : ContDiff ℝ 1 U₁.2 := by
    rw [funext hU1_snd]
    exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hp_cd : ContDiff ℝ 1 (surfaceGrad (fun _ ↦ 1) ovalCurv) := by
    rw [funext hdgκ]
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hper4 (f : ℝ → ℝ) (hf : Periodic f (2 * Real.pi)) :
      Periodic (fun s ↦ f (4 * Real.pi * s)) 1 := fun s ↦ by
    dsimp only; rw [mul_add, mul_one, show 4 * Real.pi * s + 4 * Real.pi =
      (4 * Real.pi * s + 2 * Real.pi) + 2 * Real.pi by ring, hf, hf]
  have hibp := surfaceInner_surfaceGrad_eq_neg (hp_cd.mul (hU1_cd2.of_le (by norm_num))) hU2_cd
    (fun s ↦ by simp only [hdgκ, hU1_fst, hper4 Real.sin Real.sin_add_two_pi s])
    (fun s ↦ by simp only [hU1_snd, hper4 Real.cos Real.cos_add_two_pi s]) (fun _ ↦ one_ne_zero)
  have hd_diff (s : ℝ) :
      surfaceGrad (fun _ ↦ 1) (fun u ↦ surfaceGrad (fun _ ↦ 1) ovalCurv u * U₁.1 u) s =
        surfaceLaplacian (fun _ ↦ 1) ovalCurv s * U₁.1 s +
          surfaceGrad (fun _ ↦ 1) ovalCurv s * surfaceGrad (fun _ ↦ 1) U₁.1 s :=
    surfaceGrad_mul (hp_cd.differentiable one_ne_zero s) (hU1_cd2.differentiable (by norm_num) s) _
  have hdg2 (s : ℝ) :
      surfaceGrad (fun _ ↦ 1) U₁.2 s = -16 * Real.pi ^ 2 * Real.sin (4 * Real.pi * s) := by
    have hd : HasDerivAt (fun u ↦ 4 * Real.pi * Real.cos (4 * Real.pi * u))
        (-16 * Real.pi ^ 2 * Real.sin (4 * Real.pi * s)) s :=
      (((Real.hasDerivAt_cos (4 * Real.pi * s)).comp s
        ((hasDerivAt_id' s).const_mul (4 * Real.pi))).const_mul (4 * Real.pi)).congr_deriv
        (by ring)
    rw [surfaceGrad_real_apply, funext hU1_snd, hd.deriv, div_one]
  intro heq
  have hsub : localSecondVarQuad F ovalCurv (fun _ ↦ 1) U₁ -
      paperLocalSecondVarQuad F ovalCurv (fun _ ↦ 1) U₁ = 0 := sub_eq_zero.mpr heq
  rw [localSecondVarQuad_def, paperLocalSecondVarQuad_def, surfaceIntegral_def,
    surfaceIntegral_def] at hsub
  simp only [one_smul, Fin.sum_univ_three, hF0, hF1, hF2, hFij,
    show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide,
    false_and, and_false, and_self, ↓reduceIte,
    curvGradVar₁_one_apply, curvGradVar₂_one_apply, hgrad1, hgrad2, F, div_one,
    zero_mul, add_zero, zero_add, mul_zero, one_mul, one_pow] at hsub
  have hcGU1 : Continuous (surfaceGrad (fun _ ↦ 1) U₁.1) :=
    (contDiff_surfaceGrad_of (n := 0) contDiff_const le_rfl (fun _ ↦ one_ne_zero)
      hU1_cd2 (by norm_num)).continuous
  rw [← intervalIntegral.integral_sub
    (by refine Continuous.intervalIntegrable ?_ 0 1; simp only [hdgκ, hU1_snd]; fun_prop)
    (by refine Continuous.intervalIntegrable ?_ 0 1
        simp only [hdgκ, hdlκ, hU1_fst, hU1_snd]; fun_prop)] at hsub
  have hcongr : (∫ s in (0 : ℝ)..1,
      2 * (surfaceGrad (fun _ ↦ 1) (fun u ↦ surfaceGrad (fun _ ↦ 1) ovalCurv u * U₁.1 u) s *
        U₁.2 s * 1)) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr fun s _ ↦ ?_) hsub
    rw [hd_diff s]; ring
  rw [intervalIntegral.integral_const_mul, ← surfaceInner_def, hibp, surfaceInner_def] at hcongr
  have hftc : (∫ s in (0 : ℝ)..1, 512 * Real.pi ^ 4 * Real.sin (4 * Real.pi * s) ^ 4) =
      192 * Real.pi ^ 4 := by
    let P := fun s : ℝ ↦ 192 * Real.pi ^ 4 * s -
      32 * Real.pi ^ 3 * Real.sin (8 * Real.pi * s) +
      4 * Real.pi ^ 3 * Real.sin (16 * Real.pi * s)
    have hP (s : ℝ) : HasDerivAt P (512 * Real.pi ^ 4 * Real.sin (4 * Real.pi * s) ^ 4) s := by
      have h1 : HasDerivAt (fun u ↦ 192 * Real.pi ^ 4 * u) (192 * Real.pi ^ 4) s := by
        simpa using (hasDerivAt_id' s).const_mul (192 * Real.pi ^ 4)
      have h2 := ((Real.hasDerivAt_sin (8 * Real.pi * s)).comp s
        ((hasDerivAt_id' s).const_mul (8 * Real.pi))).const_mul (32 * Real.pi ^ 3)
      have h3 := ((Real.hasDerivAt_sin (16 * Real.pi * s)).comp s
        ((hasDerivAt_id' s).const_mul (16 * Real.pi))).const_mul (4 * Real.pi ^ 3)
      refine ((h1.sub h2).add h3).congr_deriv ?_
      have hc1 : Real.cos (8 * Real.pi * s) = 1 - 2 * Real.sin (4 * Real.pi * s) ^ 2 := by
        rw [show 8 * Real.pi * s = 2 * (4 * Real.pi * s) by ring, Real.cos_two_mul', Real.cos_sq']
        ring
      have hc2 : Real.cos (16 * Real.pi * s) = 2 * Real.cos (8 * Real.pi * s) ^ 2 - 1 := by
        rw [show 16 * Real.pi * s = 2 * (8 * Real.pi * s) by ring, Real.cos_two_mul]
      rw [hc2, hc1]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hP s)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hs8 : Real.sin (8 * Real.pi) = 0 := by
      simpa [mul_comm] using Real.sin_nat_mul_pi 8
    have hs16 : Real.sin (16 * Real.pi) = 0 := by
      simpa [mul_comm] using Real.sin_nat_mul_pi 16
    simp [P, hs8, hs16]
  have hval : (∫ s in (0 : ℝ)..1, 512 * Real.pi ^ 4 * Real.sin (4 * Real.pi * s) ^ 4) = 0 := by
    have : 2 * -(∫ s in (0 : ℝ)..1,
        surfaceGrad (fun _ ↦ 1) ovalCurv s * U₁.1 s * surfaceGrad (fun _ ↦ 1) U₁.2 s * 1) =
        ∫ s in (0 : ℝ)..1, 512 * Real.pi ^ 4 * Real.sin (4 * Real.pi * s) ^ 4 := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_; simp only [hdgκ, hU1_fst, hdg2]; ring
    linarith
  have hpi4 : 0 < 192 * Real.pi ^ 4 := by positivity
  linarith

/-! ### 2. $L^2(\mathbb{S})$ gradient flows, reparameterization identity, and scaled arc length -/

/-- Extrinsic $L^2(\mathbb{S})$ variation $\nabla_{\mathrm{E}} \mathcal{E} =
\mathcal{M}^\dagger \nabla_{\mathrm{I}} \mathcal{E}$. -/
noncomputable def localExtrinsicGrad (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) : PairFn :=
  extrinsicToIntrinsicAdj κ g (localIntrinsicGrad F κ g)
lemma localExtrinsicGrad_def (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) :
    localExtrinsicGrad F κ g = extrinsicToIntrinsicAdj κ g (localIntrinsicGrad F κ g) := rfl

/-- $L^2(\mathbb{S})$ gradient normal velocity $\mathbb{V}^n_{\mathcal{E}} =
-[\nabla_{\mathrm{E}} \mathcal{E}]_1$. -/
noncomputable def localGradNormalVelocity (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(localExtrinsicGrad F κ g).1 s
lemma localGradNormalVelocity_def (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (s : ℝ) :
    localGradNormalVelocity F κ g s = -(localExtrinsicGrad F κ g).1 s := rfl
lemma localGradNormalVelocity_eq (F : ℝ → ℝ → ℝ → ℝ) (κ g : ℝ → ℝ) (s : ℝ) :
    localGradNormalVelocity F κ g s =
      -surfaceHelmholtz κ g (localIntrinsicGrad F κ g).1 s -
        g s * κ s * (localIntrinsicGrad F κ g).2 s := by
  simp only [localGradNormalVelocity_def, localExtrinsicGrad_def,
    extrinsicToIntrinsicAdj_fst_apply]
  ring

/-- Time derivative of `localIntrinsicEnergy` under an extrinsic velocity `V`. -/
theorem hasDerivAt_localIntrinsicEnergy_evolution {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ → ℝ}
    {V : PairFn} {t₀ : ℝ} (hF : ContDiff ℝ 5 (densityUncurry3 F))
    (hκ : ContDiff ℝ 3 (Function.uncurry κ)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hκ_sl : ContDiff ℝ 6 (fun s ↦ κ s t₀)) (hg_sl : ContDiff ℝ 5 (fun s ↦ g s t₀))
    (hκ_per : Periodic (fun s ↦ κ s t₀) 1) (hg_per : Periodic (fun s ↦ g s t₀) 1)
    (hg_ne : ∀ s, g s t₀ ≠ 0) (hV1 : ContDiff ℝ 2 V.1) (hV1_per : Periodic V.1 1)
    (hV2 : ContDiff ℝ 1 V.2) (hV2_per : Periodic V.2 1)
    (hevol : (fun s ↦ deriv (fun τ ↦ κ s τ) t₀, fun s ↦ deriv (fun τ ↦ g s τ) t₀) =
      extrinsicToIntrinsic (fun s ↦ κ s t₀) (fun s ↦ g s t₀) V) :
    HasDerivAt (fun t ↦ localIntrinsicEnergy F (fun s ↦ κ s t) (fun s ↦ g s t))
      (surfacePairInner (fun s ↦ g s t₀)
        (localExtrinsicGrad F (fun s ↦ κ s t₀) (fun s ↦ g s t₀)) V) t₀ := by
  have hraw := hasDerivAt_localIntrinsicEnergy_family_raw (hF.of_le (by norm_num)) hκ hg hg_ne
  dsimp only at hraw
  rw [hevol] at hraw
  have hU₁κ : ContDiff ℝ 2 (extrinsicToIntrinsic (fun s ↦ κ s t₀) (fun s ↦ g s t₀) V).1 := by
    have heq : (fun s ↦ deriv (fun τ ↦ κ s τ) t₀) =
        fun s ↦ (fderiv ℝ (Function.uncurry κ) (s, t₀)) (0, 1) := funext fun s ↦ by
      simpa [Function.comp_def] using ((hκ.differentiable (by norm_num) (s, t₀)).hasFDerivAt
        |>.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ s).prodMk (hasDerivAt_id' t₀))).deriv
    have h1 : ContDiff ℝ 2 (fun s ↦ deriv (fun τ ↦ κ s τ) t₀) := by
      rw [heq]
      exact ((hκ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).comp
        (contDiff_id.prodMk contDiff_const)
    exact congrArg Prod.fst hevol ▸ h1
  have hU₁g : ContDiff ℝ 1 (extrinsicToIntrinsic (fun s ↦ κ s t₀) (fun s ↦ g s t₀) V).2 := by
    have heq : (fun s ↦ deriv (fun τ ↦ g s τ) t₀) =
        fun s ↦ (fderiv ℝ (Function.uncurry g) (s, t₀)) (0, 1) := funext fun s ↦ by
      simpa [Function.comp_def] using ((hg.differentiable (by norm_num) (s, t₀)).hasFDerivAt
        |>.comp_hasDerivAt t₀ ((hasDerivAt_const t₀ s).prodMk (hasDerivAt_id' t₀))).deriv
    have h2 : ContDiff ℝ 1 (fun s ↦ deriv (fun τ ↦ g s τ) t₀) := by
      rw [heq]
      exact ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).comp
        (contDiff_id.prodMk contDiff_const)
    exact congrArg Prod.snd hevol ▸ h2
  have hU₁κ_per : Periodic (extrinsicToIntrinsic (fun s ↦ κ s t₀) (fun s ↦ g s t₀) V).1 1 :=
    fun s ↦ by
      simp only [extrinsicToIntrinsic_fst_apply, surfaceHelmholtz_def,
        periodic_surfaceLaplacian hg_per hV1_per s, hκ_per s, hV1_per s,
        periodic_surfaceGrad hg_per hκ_per s, hV2_per s]
  have hU₁g_per : Periodic (extrinsicToIntrinsic (fun s ↦ κ s t₀) (fun s ↦ g s t₀) V).2 1 :=
    fun s ↦ by
      simp only [extrinsicToIntrinsic_snd_apply, hg_per s, hκ_per s, hV1_per s,
        periodic_surfaceGrad hg_per hV2_per s]
  have hibp := localFirstVarRaw_eq_surfacePairInner (hF.of_le (by norm_num))
    (hκ_sl.of_le (by norm_num)) (hg_sl.of_le (by norm_num)) hκ_per hg_per hg_ne
    hU₁κ hU₁κ_per hU₁g hU₁g_per
  have hraw' : HasDerivAt (fun t ↦ localIntrinsicEnergy F (fun s ↦ κ s t) (fun s ↦ g s t))
      (surfacePairInner (fun s ↦ g s t₀)
        (localIntrinsicGrad F (fun s ↦ κ s t₀) (fun s ↦ g s t₀))
        (extrinsicToIntrinsic (fun s ↦ κ s t₀) (fun s ↦ g s t₀) V)) t₀ := by
    refine hraw.congr_deriv ?_
    have hg' (s : ℝ) : deriv (fun τ ↦ g s τ) t₀ =
        (extrinsicToIntrinsic (fun u ↦ κ u t₀) (fun u ↦ g u t₀) V).2 s :=
      congrFun (congrArg Prod.snd hevol) s
    simpa only [hg'] using hibp
  have hGcd := contDiff_localIntrinsicGrad (n := 2) (hF.of_le (by norm_num))
    (hκ_sl.of_le (by norm_num)) (hg_sl.of_le (by norm_num)) hg_ne
  have hGper := periodic_localIntrinsicGrad (F := F) hκ_per hg_per
  have hadj := surfacePairInner_extrinsicToIntrinsic_eq (hκ_sl.of_le (by norm_num))
    (hg_sl.of_le (by norm_num)) hg_per hg_ne hV1 hV1_per hV2 hV2_per hGcd.1 hGper.1
    (hGcd.2.of_le (by norm_num)) hGper.2
  rw [surfacePairInner_comm, hadj, surfacePairInner_comm] at hraw'
  exact hraw'

/-- First-integral identity for the arc-length-weighted metric variation:
$\nabla_s(g \partial_g \mathcal{E}) = \partial_\kappa \mathcal{E} \nabla_s \kappa$. -/
theorem surfaceGrad_mul_partial_g_eq {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ}
    (hF : ContDiff ℝ 3 (densityUncurry3 F)) (hκ : ContDiff ℝ 4 κ) (hg : ContDiff ℝ 3 g)
    (hg_ne : ∀ s, g s ≠ 0) (s : ℝ) :
    surfaceGrad g (fun u ↦ g u * (localIntrinsicGrad F κ g).2 u) s =
      (localIntrinsicGrad F κ g).1 s * surfaceGrad g κ s := by
  let q := surfaceLaplacian g κ; let p := surfaceGrad g κ
  have hq : ContDiff ℝ 2 q := contDiff_surfaceLaplacian_of hg (by norm_num) hg_ne hκ (by norm_num)
  have hp : ContDiff ℝ 2 p := contDiff_surfaceGrad_of hg (by norm_num) hg_ne hκ (by norm_num)
  have hX : ContDiff ℝ 2 (fun u ↦ (q u, p u, κ u)) :=
    hq.prodMk (hp.prodMk (hκ.of_le (by norm_num)))
  let f₂ := fun u ↦ densityPartial F 2 (q u) (p u) (κ u)
  let f₁ := fun u ↦ densityPartial F 1 (q u) (p u) (κ u)
  let f₀ := fun u ↦ densityPartial F 0 (q u) (p u) (κ u)
  have hf₂ : ContDiff ℝ 2 f₂ := (contDiff_densityPartial hF (by norm_num) 2).comp hX
  have hf₁ : ContDiff ℝ 2 f₁ := (contDiff_densityPartial hF (by norm_num) 1).comp hX
  have hgf₂ : ContDiff ℝ 1 (surfaceGrad g f₂) :=
    contDiff_surfaceGrad_of hg (by norm_num) hg_ne hf₂ (by norm_num)
  have hcancel : (fun u ↦ g u * (localIntrinsicGrad F κ g).2 u) =
      fun u ↦ -(f₂ u * q u) + surfaceGrad g f₂ u * p u - f₁ u * p u + F (q u) (p u) (κ u) :=
    funext fun u ↦ by
      simp only [localIntrinsicGrad_snd_apply, neg_mul]; exact mul_div_cancel₀ _ (hg_ne u)
  have hd_F : surfaceGrad g (fun u ↦ F (q u) (p u) (κ u)) s =
      f₂ s * surfaceGrad g q s + f₁ s * q s + f₀ s * p s := by
    have h := hasDerivAt_comp3 (hF.differentiable (by norm_num))
      (hq.differentiable (by norm_num) s).hasDerivAt
      (hp.differentiable (by norm_num) s).hasDerivAt
      (hκ.differentiable (by norm_num) s).hasDerivAt
    have hqs : q s = deriv p s / g s := by
      dsimp [q, p]; rw [surfaceLaplacian_def, surfaceGrad_real_apply]
    have hps : p s = deriv κ s / g s := surfaceGrad_real_apply g κ s
    rw [surfaceGrad_real_apply, h.deriv, surfaceGrad_real_apply]
    change (f₂ s * deriv q s + f₁ s * deriv p s + f₀ s * deriv κ s) / g s = _
    rw [hqs, hps]; field_simp [hg_ne s]
  have hd_q := hq.differentiable (by norm_num) s
  have hd_p := hp.differentiable (by norm_num) s
  have hd_f₂ := hf₂.differentiable (by norm_num) s
  have hd_f₁ := hf₁.differentiable (by norm_num) s
  have hd_gf₂ := hgf₂.differentiable one_ne_zero s
  have hd_F' : DifferentiableAt ℝ (fun u ↦ F (q u) (p u) (κ u)) s :=
    (hF.differentiable (by norm_num) _).comp s (hX.differentiable (by norm_num) s)
  have h1 : DifferentiableAt ℝ (fun u ↦ -(f₂ u * q u)) s := (hd_f₂.mul hd_q).neg
  have h2 : DifferentiableAt ℝ (fun u ↦ surfaceGrad g f₂ u * p u) s := hd_gf₂.mul hd_p
  have h3 : DifferentiableAt ℝ (fun u ↦ f₁ u * p u) s := hd_f₁.mul hd_p
  have h12 : DifferentiableAt ℝ (fun u ↦ -(f₂ u * q u) + surfaceGrad g f₂ u * p u) s := h1.add h2
  have h123 : DifferentiableAt ℝ
      (fun u ↦ -(f₂ u * q u) + surfaceGrad g f₂ u * p u - f₁ u * p u) s := h12.sub h3
  rw [hcancel, surfaceGrad_add h123 hd_F' g, surfaceGrad_sub h12 h3 g, surfaceGrad_add h1 h2 g,
    surfaceGrad_neg, surfaceGrad_mul hd_f₂ hd_q g, surfaceGrad_mul hd_gf₂ hd_p g,
    surfaceGrad_mul hd_f₁ hd_p g, hd_F]
  have hgp : surfaceGrad g p s = q s := rfl
  have hggf₂ : surfaceGrad g (surfaceGrad g f₂) s = surfaceLaplacian g f₂ s := rfl
  rw [hgp, hggf₂]; simp only [localIntrinsicGrad_fst_apply, p]; ring

/-- The tangential component of `localExtrinsicGrad` vanishes identically:
$\partial_\kappa \mathcal{E} \nabla_s \kappa - \nabla_s(g \partial_g \mathcal{E}) = 0$. -/
theorem extrinsicGrad_snd_eq_zero {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ}
    (hF : ContDiff ℝ 3 (densityUncurry3 F)) (hκ : ContDiff ℝ 4 κ) (hg : ContDiff ℝ 3 g)
    (hg_ne : ∀ s, g s ≠ 0) (s : ℝ) : (localExtrinsicGrad F κ g).2 s = 0 := by
  rw [localExtrinsicGrad_def, extrinsicToIntrinsicAdj_snd_apply,
    surfaceGrad_mul_partial_g_eq hF hκ hg hg_ne s]; ring

/-- Critical-point first integral: if $\partial_\kappa \mathcal{E} = 0$, then
$g \partial_g \mathcal{E}$ is spatially constant. -/
theorem g_mul_partial_g_const_of_critical {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ}
    (hF : ContDiff ℝ 3 (densityUncurry3 F)) (hκ : ContDiff ℝ 4 κ) (hg : ContDiff ℝ 3 g)
    (hg_ne : ∀ s, g s ≠ 0) (hcrit : ∀ s, (localIntrinsicGrad F κ g).1 s = 0) (s : ℝ) :
    g s * (localIntrinsicGrad F κ g).2 s = g 0 * (localIntrinsicGrad F κ g).2 0 := by
  have hG2 := (contDiff_localIntrinsicGrad (n := 0) (by simpa using hF) (by simpa using hκ)
    (by simpa using hg) hg_ne).2
  have hdiff : Differentiable ℝ (fun u ↦ g u * (localIntrinsicGrad F κ g).2 u) :=
    ((hg.of_le (by norm_num)).mul hG2).differentiable one_ne_zero
  refine is_const_of_deriv_eq_zero hdiff (fun u ↦ ?_) s 0
  have h0 := extrinsicGrad_snd_eq_zero hF hκ hg hg_ne u
  rw [localExtrinsicGrad_def, extrinsicToIntrinsicAdj_snd_apply, hcrit u, mul_zero, zero_sub,
    neg_eq_zero, surfaceGrad_real_apply, div_eq_zero_iff] at h0
  exact h0.resolve_right (hg_ne u)

/-- Explicit expanded components of the $L^2(\mathbb{S})$ gradient flow
$\mathcal{M}(\mathbb{V}^n_{\mathcal{E}}, \mathbb{V}^\tau)$. -/
theorem localGradFlow_eq {F : ℝ → ℝ → ℝ → ℝ} {κ g Vτ : ℝ → ℝ}
    (hF : ContDiff ℝ 7 (densityUncurry3 F)) (hκ : ContDiff ℝ 8 κ) (hg : ContDiff ℝ 7 g)
    (hg_ne : ∀ s, g s ≠ 0) :
    extrinsicToIntrinsic κ g (localGradNormalVelocity F κ g, Vτ) =
      (fun u ↦ -(surfaceHelmholtz κ g (surfaceHelmholtz κ g (localIntrinsicGrad F κ g).1) u +
          surfaceHelmholtz κ g (fun x ↦ g x * κ x * (localIntrinsicGrad F κ g).2 x) u) +
          Vτ u * surfaceGrad g κ u,
       fun u ↦ -(g u * κ u * surfaceHelmholtz κ g (localIntrinsicGrad F κ g).1 u +
          (g u * κ u) ^ 2 * (localIntrinsicGrad F κ g).2 u) + g u * surfaceGrad g Vτ u) := by
  have hG4 := contDiff_localIntrinsicGrad (n := 4) (hF.of_le (by norm_num))
    (hκ.of_le (by norm_num)) (hg.of_le (by norm_num)) hg_ne
  have h1 : ContDiff ℝ 2 (surfaceHelmholtz κ g (localIntrinsicGrad F κ g).1) :=
    (contDiff_surfaceLaplacian_of hg (by norm_num) hg_ne hG4.1 (by norm_num)).neg.sub
      (((hκ.of_le (by norm_num)).pow 2).mul (hG4.1.of_le (by norm_num)))
  have h2 : ContDiff ℝ 2 (fun x ↦ g x * κ x * (localIntrinsicGrad F κ g).2 x) :=
    ((hg.of_le (by norm_num)).mul (hκ.of_le (by norm_num))).mul (hG4.2.of_le (by norm_num))
  ext u
  · simp only [extrinsicToIntrinsic_fst_apply]
    have hvn : localGradNormalVelocity F κ g = fun x ↦
        -(surfaceHelmholtz κ g (localIntrinsicGrad F κ g).1 x +
          g x * κ x * (localIntrinsicGrad F κ g).2 x) :=
      funext fun x ↦ by simp [localGradNormalVelocity_def, localExtrinsicGrad_def]
    rw [hvn, surfaceHelmholtz_neg,
      surfaceHelmholtz_add (hg.of_le (by norm_num)) hg_ne h1 h2 u]; ring
  · simp only [extrinsicToIntrinsic_snd_apply, localGradNormalVelocity_eq]; ring

/-- Tangential-velocity-independent energy dissipation: along the $L^2(\mathbb{S})$ gradient flow
with any smooth $1$-periodic tangential velocity $\mathbb{V}^\tau$,
$\frac{\mathrm{d}}{\mathrm{d}t}\mathcal{E} =
-\|\mathbb{V}^n_{\mathcal{E}}\|_{L^2(\mathrm{d}\sigma)}^2 \le 0$. -/
theorem localGradFlow_energy_dissipation {F : ℝ → ℝ → ℝ → ℝ} {κ g : ℝ → ℝ → ℝ} {Vτ : ℝ → ℝ}
    {t₀ : ℝ} (hF : ContDiff ℝ 5 (densityUncurry3 F))
    (hκ : ContDiff ℝ 3 (Function.uncurry κ)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hκ_sl : ContDiff ℝ 6 (fun s ↦ κ s t₀)) (hg_sl : ContDiff ℝ 5 (fun s ↦ g s t₀))
    (hκ_per : Periodic (fun s ↦ κ s t₀) 1) (hg_per : Periodic (fun s ↦ g s t₀) 1)
    (hg_pos : ∀ s, 0 < g s t₀) (hVτ : ContDiff ℝ 1 Vτ) (hVτ_per : Periodic Vτ 1)
    (hVn : ContDiff ℝ 2 (localGradNormalVelocity F (fun s ↦ κ s t₀) (fun s ↦ g s t₀)))
    (hevol : (fun s ↦ deriv (fun τ ↦ κ s τ) t₀, fun s ↦ deriv (fun τ ↦ g s τ) t₀) =
      extrinsicToIntrinsic (fun s ↦ κ s t₀) (fun s ↦ g s t₀)
        (localGradNormalVelocity F (fun s ↦ κ s t₀) (fun s ↦ g s t₀), Vτ)) :
    deriv (fun t ↦ localIntrinsicEnergy F (fun s ↦ κ s t) (fun s ↦ g s t)) t₀ =
      -surfaceInner (fun s ↦ g s t₀)
        (localGradNormalVelocity F (fun s ↦ κ s t₀) (fun s ↦ g s t₀))
        (localGradNormalVelocity F (fun s ↦ κ s t₀) (fun s ↦ g s t₀)) ∧
      deriv (fun t ↦ localIntrinsicEnergy F (fun s ↦ κ s t) (fun s ↦ g s t)) t₀ ≤ 0 := by
  have hg_ne (s : ℝ) : g s t₀ ≠ 0 := (hg_pos s).ne'
  have hGper := periodic_localIntrinsicGrad (F := F) hκ_per hg_per
  have hVn_per : Periodic (localGradNormalVelocity F (fun s ↦ κ s t₀) (fun s ↦ g s t₀)) 1 :=
    fun s ↦ by
      simp only [localGradNormalVelocity_eq, surfaceHelmholtz_def,
        periodic_surfaceLaplacian hg_per hGper.1 s, hκ_per s, hGper.1 s, hg_per s, hGper.2 s]
  have hd := hasDerivAt_localIntrinsicEnergy_evolution hF hκ hg hκ_sl hg_sl hκ_per hg_per hg_ne
    hVn hVn_per hVτ hVτ_per hevol
  have h0 (s : ℝ) : (localExtrinsicGrad F (fun u ↦ κ u t₀) (fun u ↦ g u t₀)).2 s = 0 :=
    extrinsicGrad_snd_eq_zero (hF.of_le (by norm_num)) (hκ_sl.of_le (by norm_num))
      (hg_sl.of_le (by norm_num)) hg_ne s
  have heq : deriv (fun t ↦ localIntrinsicEnergy F (fun s ↦ κ s t) (fun s ↦ g s t)) t₀ =
      -surfaceInner (fun s ↦ g s t₀)
        (localGradNormalVelocity F (fun s ↦ κ s t₀) (fun s ↦ g s t₀))
        (localGradNormalVelocity F (fun s ↦ κ s t₀) (fun s ↦ g s t₀)) := by
    rw [hd.deriv, surfacePairInner_def, surfaceInner_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [h0 s, zero_mul, add_zero, localGradNormalVelocity_def]; ring
  refine ⟨heq, ?_⟩
  rw [heq, neg_nonpos, surfaceInner_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
    mul_nonneg (mul_self_nonneg _) (hg_pos s).le

/-- Length evolution under scaled arc-length parameterization:
$L'(t_0) = \int_{\mathbb{S}} \mathbb{V}^n \kappa\,\mathrm{d}\sigma$. -/
theorem scaledArcLength_deriv_length {L : ℝ → ℝ} {κ Vn Vτ : ℝ → ℝ} {t₀ : ℝ}
    (hL_pos : 0 < L t₀) (hVτ : ContDiff ℝ 1 Vτ) (hVτ_per : Periodic Vτ 1)
    (hκ : Continuous κ) (hVn : Continuous Vn)
    (hg_eq : ∀ s, deriv L t₀ = L t₀ * κ s * Vn s + L t₀ * surfaceGrad (fun _ ↦ L t₀) Vτ s) :
    deriv L t₀ = surfaceIntegral (fun _ ↦ L t₀) (fun s ↦ Vn s * κ s) := by
  have hzero := surfaceIntegral_surfaceGrad_eq_zero (g := fun _ ↦ L t₀) hVτ hVτ_per
    (fun _ ↦ hL_pos.ne')
  rw [surfaceIntegral_def] at hzero ⊢
  have h1 : deriv L t₀ = ∫ _ in (0 : ℝ)..1, deriv L t₀ := by simp
  rw [h1]
  have heq_fn : (fun _ : ℝ ↦ deriv L t₀) =
      fun s ↦ L t₀ * κ s * Vn s + L t₀ * surfaceGrad (fun _ ↦ L t₀) Vτ s := funext hg_eq
  have hi2 : IntervalIntegrable (fun s ↦ L t₀ * surfaceGrad (fun _ ↦ L t₀) Vτ s) volume 0 1 :=
    (continuous_const.mul ((contDiff_surfaceGrad_of (n := 0) contDiff_const le_rfl
      (fun _ ↦ hL_pos.ne') hVτ (by norm_num)).continuous)).intervalIntegrable 0 1
  rw [heq_fn, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1) hi2]
  simp only [smul_eq_mul] at hzero ⊢
  rw [hzero, add_zero]; refine intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Scaled arc-length tangential velocity equation:
$\nabla_s \mathbb{V}^\tau = -\kappa \mathbb{V}^n +
|\Gamma|^{-1} \int_{\mathbb{S}} \mathbb{V}^n \kappa\,\mathrm{d}\sigma$. -/
theorem scaledArcLength_surfaceGrad_tangential {L : ℝ → ℝ} {κ Vn Vτ : ℝ → ℝ} {t₀ : ℝ}
    (hL_pos : 0 < L t₀) (hVτ : ContDiff ℝ 1 Vτ) (hVτ_per : Periodic Vτ 1)
    (hκ : Continuous κ) (hVn : Continuous Vn)
    (hg_eq : ∀ s, deriv L t₀ = L t₀ * κ s * Vn s + L t₀ * surfaceGrad (fun _ ↦ L t₀) Vτ s)
    (s : ℝ) :
    surfaceGrad (fun _ ↦ L t₀) Vτ s =
      -κ s * Vn s + surfaceIntegral (fun _ ↦ L t₀) (fun u ↦ Vn u * κ u) /
        curveLength (fun _ ↦ L t₀) := by
  have hL' := scaledArcLength_deriv_length hL_pos hVτ hVτ_per hκ hVn hg_eq
  have hlen : curveLength (fun _ ↦ L t₀) = L t₀ := by simp [curveLength_def]
  have hs := hg_eq s; rw [hL'] at hs; rw [hlen]
  have hne := hL_pos.ne'; field_simp [hne]; linarith

/-- Integrated scaled arc-length tangential velocity formula:
$\mathbb{V}^\tau(s) - \mathbb{V}^\tau(0) = -\mathrm{D}(\mathbb{V}^n \kappa)(s) +
s \int_{\mathbb{S}} \mathbb{V}^n \kappa\,\mathrm{d}\sigma$. -/
theorem scaledArcLength_tangential_sub_zero {L : ℝ → ℝ} {κ Vn Vτ : ℝ → ℝ} {t₀ : ℝ}
    (hL_pos : 0 < L t₀) (hVτ : ContDiff ℝ 1 Vτ) (hVτ_per : Periodic Vτ 1)
    (hκ : Continuous κ) (hVn : Continuous Vn)
    (hg_eq : ∀ s, deriv L t₀ = L t₀ * κ s * Vn s + L t₀ * surfaceGrad (fun _ ↦ L t₀) Vτ s)
    (s : ℝ) :
    Vτ s - Vτ 0 = -surfaceAntideriv (fun _ ↦ L t₀) (fun u ↦ Vn u * κ u) s +
      s * surfaceIntegral (fun _ ↦ L t₀) (fun u ↦ Vn u * κ u) := by
  have hL' := scaledArcLength_deriv_length hL_pos hVτ hVτ_per hκ hVn hg_eq
  have hd (u : ℝ) : deriv Vτ u = deriv L t₀ - L t₀ * (Vn u * κ u) := by
    have hu := hg_eq u; rw [surfaceGrad_real_apply, mul_div_cancel₀ _ hL_pos.ne'] at hu; linarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun u _ ↦ (hVτ.differentiable one_ne_zero u).hasDerivAt)
    ((hVτ.continuous_deriv le_rfl).intervalIntegrable 0 s)
  have hint : IntervalIntegrable (fun u ↦ L t₀ * (Vn u * κ u)) volume 0 s :=
    (continuous_const.mul (hVn.mul hκ)).intervalIntegrable 0 s
  rw [← hftc, surfaceAntideriv_def, ← hL']
  simp_rw [hd]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

end Papers.arxiv_2501_15342
