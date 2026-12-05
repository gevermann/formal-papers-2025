module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Markowsky, Clayton McDonald, "Complex
   analytic proofs of two probabilistic theorems", arXiv:2511.03872,
   https://arxiv.org/abs/2511.03872. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DomainHardy.DomainNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import PaperLib.Analysis.Complex.DomainHardy.Maximal
import PaperLib.Analysis.Complex.DomainHardy.SubharmonicPullback
import PaperLib.Analysis.Complex.UnivalentDistortion.Prawitz
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Clopen
import Mathlib.Topology.Connected.Clopen
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RadialLimit
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
import TauCeti.Analysis.Complex.Conformal.SquareRoots

/-!
# The Phragmén–Lindelöf Principle via Conformal Hardy Norms

This module formalizes the core Phragmén–Lindelöf results of Sections 2–3 of Greg Markowsky and
Clayton McDonald, *Complex analytic proofs of two probabilistic theorems* (`arXiv:2511.03872v1`)
under standard Lean axioms.

We define the normalized conformal Hardy norm `conformalHardyNorm` and basepoint domain Hardy
norm `basedHardyNorm`, prove rotation and basepoint-finiteness invariance,
characterize the `EReal` boundary limsup condition (`limsup_norm_le_iff`), prove Lemma 1
(`subharmonic_le_of_inDomainHardySpace`) by pulling back a subharmonic function along a Riemann
map and passing to the radial limit via dominated convergence against the Hardy–Littlewood radial
maximal function, deduce Theorem 1 (`phragmenLindelof_of_inDomainHardySpace`) via `logPlus`, and
prove Corollary 1 (`phragmenLindelof_simplyConnected`) along with Koebe sharpness.

## Main declarations

- `Papers.arxiv_2511_03872.conformalHardyNorm`, `basedHardyNorm`,
  `basedHardyNorm_eq_conformalHardyNorm_of_riemannMap`,
  `basedHardyNorm_lt_top_iff_inDomainHardySpace`, `basedHardyNorm_lt_top_iff_of_mem`: normalized
  conformal and basepoint domain Hardy norms and invariance properties.
- `Papers.arxiv_2511_03872.limsup_norm_le_iff`: `EReal` boundary-limsup characterization.
- `Papers.arxiv_2511_03872.subharmonic_le_of_inDomainHardySpace`: Lemma 1 (`\label{calig}`,
  stated for arbitrary real `K`).
- `Papers.arxiv_2511_03872.logPlus` & API,
  `Papers.arxiv_2511_03872.phragmenLindelof_of_inDomainHardySpace`: `\label{17dd}` and
  Theorem 1.
- `Papers.arxiv_2511_03872.exists_bounded_of_limsup_of_growth_nonpos`,
  `Papers.arxiv_2511_03872.phragmenLindelof_simplyConnected`: nonpositive-exponent boundedness
  reduction and Corollary 1.
- `Papers.arxiv_2511_03872.koebeFun_inHardySpace_iff`, `koebeFun_image_sharp`,
  `koebeFun_image_ne_pos_quarter_slit`, `not_inDomainHardySpace_koebeFun_image_half`: Koebe
  sharpness for `p < 1 / 2` and the slit-plane sign correction.

## Source correspondence

- Equation `\label{h2def}` (`main.tex` lines 249–255): `conformalHardyNorm`, `basedHardyNorm`,
  `basedHardyNorm_eq_conformalHardyNorm_of_riemannMap`,
  `basedHardyNorm_lt_top_iff_inDomainHardySpace`, `basedHardyNorm_lt_top_iff_of_mem`.
- Lemma 1 (`\label{calig}`, `main.tex` lines 303–319): `subharmonic_le_of_inDomainHardySpace`.
- Equation `\label{17dd}` and Theorem 1 (`\label{phraglind1}`, `main.tex` lines 257–259,
  321–333): `logPlus`, `phragmenLindelof_of_inDomainHardySpace`.
- Corollary 1 and Koebe sharpness (`main.tex` lines 261–265):
  `phragmenLindelof_simplyConnected`, `koebeFun_inHardySpace_iff`, `koebeFun_image_sharp`,
  `koebeFun_image_ne_pos_quarter_slit`, `not_inDomainHardySpace_koebeFun_image_half`.

## Formalization Notes

- On `main.tex` line 261 (`arXiv:2511.03872v1`), the Koebe image is written as
  $\mathbb{C} \setminus (-\infty, 1/4]$ instead of $\mathbb{C} \setminus (-\infty, -1/4]$;
  `koebeFun_image_sharp` gives the exact image and `koebeFun_image_ne_pos_quarter_slit` gives the
  witness `0 = Complex.koebeFun 0`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2511_03872

/-! ### Conformal and Basepoint Domain Hardy Norms -/

/-- The normalized $H^p$ Hardy norm of a holomorphic map $\varphi : \mathbb{D} \to \mathbb{C}$,
$\|\varphi\|_{H^p} = \bigl(\sup_{0 < r < 1} \frac{1}{2\pi} \int_0^{2\pi}
|\varphi(r e^{i\theta})|^p \, d\theta\bigr)^{1/p}$. -/
noncomputable def conformalHardyNorm (p : ℝ) (φ : ℂ → ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal (2 * Real.pi)⁻¹ * Complex.hardyNormPow p φ) ^ (1 / p)

/-- Definitional expansion of `conformalHardyNorm`. -/
theorem conformalHardyNorm_def (p : ℝ) (φ : ℂ → ℂ) :
    conformalHardyNorm p φ =
      (ENNReal.ofReal (2 * Real.pi)⁻¹ * Complex.hardyNormPow p φ) ^ (1 / p) := by
  rfl

/-- The basepoint-dependent domain Hardy norm $\mathcal{H}_p^a(W)$ of a domain $W \subseteq
\mathbb{C}$ with basepoint $a \in W$ (`main.tex` line 255). -/
noncomputable def basedHardyNorm (p : ℝ) (W : Set ℂ) (a : ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal (2 * Real.pi)⁻¹ * Complex.basedDomainHardyNormPow p W a) ^ (1 / p)

/-- Definitional expansion of `basedHardyNorm`. -/
theorem basedHardyNorm_def (p : ℝ) (W : Set ℂ) (a : ℂ) :
    basedHardyNorm p W a =
      (ENNReal.ofReal (2 * Real.pi)⁻¹ * Complex.basedDomainHardyNormPow p W a) ^ (1 / p) := by
  rfl

private lemma rpow_inv_mul_lt_top_iff {p : ℝ} {x : ℝ≥0∞} (hp : 0 < p) :
    (ENNReal.ofReal (2 * Real.pi)⁻¹ * x) ^ (1 / p) < ⊤ ↔ x < ⊤ := by
  have hpi_ne : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
  rw [ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)]
  refine ⟨fun hmul ↦ ?_, fun hx ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx⟩
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hpi_ne] at hmul
  exact lt_irrefl ⊤ hmul

/-- **Rotation invariance of the basepoint Hardy norm** (`main.tex` line 255): for any Riemann map
`φ : Metric.ball 0 1 → W` with `φ 0 = a`, `basedHardyNorm p W a = conformalHardyNorm p φ`. -/
theorem basedHardyNorm_eq_conformalHardyNorm_of_riemannMap {p : ℝ} {W : Set ℂ} {a : ℂ}
    {φ : ℂ → ℂ} (hW_open : IsOpen W) (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hinj : Set.InjOn φ (Metric.ball 0 1)) (him : φ '' Metric.ball 0 1 = W) (hφ0 : φ 0 = a) :
    basedHardyNorm p W a = conformalHardyNorm p φ := by
  rw [basedHardyNorm_def, conformalHardyNorm_def,
    Complex.basedDomainHardyNormPow_eq_hardyNormPow_of_riemannMap hW_open hφ hinj him hφ0]

/-- **Equivalence with domain Hardy membership** (`main.tex` line 255): on an open simply connected
proper domain `W ⊂ ℂ` with `a ∈ W` and `0 < p`, `basedHardyNorm p W a < ⊤` if and only if
`Complex.InDomainHardySpace p W`. -/
theorem basedHardyNorm_lt_top_iff_inDomainHardySpace {p : ℝ} {W : Set ℂ} {a : ℂ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (ha : a ∈ W) (hp : 0 < p) :
    basedHardyNorm p W a < ⊤ ↔ Complex.InDomainHardySpace p W := by
  rw [basedHardyNorm_def, rpow_inv_mul_lt_top_iff hp,
    Complex.inDomainHardySpace_iff_basedDomainHardyNormPow_lt_top hW_open hW_sc hW_ne_univ ha]
  exact ⟨fun h ↦ ⟨hp, h⟩, fun h ↦ h.2⟩

/-- **Basepoint independence of finiteness** (`main.tex` line 255): for any two basepoints
`a, b ∈ W` in an open simply connected proper domain `W ⊂ ℂ` and `0 < p`,
`basedHardyNorm p W a < ⊤` if and only if `basedHardyNorm p W b < ⊤`. -/
theorem basedHardyNorm_lt_top_iff_of_mem {p : ℝ} {W : Set ℂ} {a b : ℂ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (ha : a ∈ W) (hb : b ∈ W) (hp : 0 < p) :
    basedHardyNorm p W a < ⊤ ↔ basedHardyNorm p W b < ⊤ :=
  (basedHardyNorm_lt_top_iff_inDomainHardySpace hW_open hW_sc hW_ne_univ ha hp).trans
    (basedHardyNorm_lt_top_iff_inDomainHardySpace hW_open hW_sc hW_ne_univ hb hp).symm

/-! ### Boundary Limsup Characterization -/

/-- Characterization of the `EReal` boundary limsup bound
$\limsup_{z \to \zeta,\, z \in W} \|f(z)\| \le K$ by $\varepsilon$-neighborhoods. -/
theorem limsup_norm_le_iff {W : Set ℂ} {f : ℂ → ℂ} {ζ : ℂ} {K : ℝ} :
    Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal) ↔
      ∀ ε > 0, ∀ᶠ z in 𝓝[W] ζ, ‖f z‖ ≤ K + ε := by
  rw [Filter.limsup_le_iff]
  constructor
  · intro h ε hε
    have hlt : (K : EReal) < ((K + ε : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    filter_upwards [h ((K + ε : ℝ) : EReal) hlt] with z hz
    exact EReal.coe_le_coe_iff.mp hz.le
  · intro h y hy
    cases y using EReal.rec with
    | bot => exact absurd hy (not_lt_of_ge bot_le)
    | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe r =>
      have hKr : K < r := EReal.coe_lt_coe_iff.mp hy
      filter_upwards [h ((r - K) / 2) (by linarith)] with z hz
      exact EReal.coe_lt_coe_iff.mpr (by linarith)

/-! ### Section 3: Lemma 1 (Subharmonic Maximum Principle in $H^p(W)$) -/

private lemma circleMap_mem_unitBall {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    circleMap (0 : ℂ) r θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]
  exact hr1

private lemma ae_radial_limit_circleMap {W : Set ℂ} {p : ℝ} {φ : ℂ → ℂ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hp : 0 < p) (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hinj : Set.InjOn φ (Metric.ball (0 : ℂ) 1)) (him : φ '' Metric.ball (0 : ℂ) 1 = W)
    (hφ_in : Complex.InHardySpace p φ) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))),
      ∃ L : ℂ, Tendsto (fun r : ℝ ↦ φ (circleMap 0 r θ)) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  obtain ⟨w₀, hw₀⟩ := Set.nonempty_compl.mpr hW_ne_univ
  have hzero : (0 : ℂ) ∉ (fun w : ℂ ↦ w - w₀) '' W := by
    rintro ⟨w, hwW, hw_eq⟩; exact hw₀ ((sub_eq_zero.mp hw_eq) ▸ hwW)
  obtain ⟨s, hs_diff, hs_sq⟩ :=
    (hW_sc.hasHolomorphicSquareRoots hW_open).exists_differentiableOn_sq_eq
      (differentiableOn_id.sub (differentiableOn_const w₀)) hzero
  let ψ : ℂ → ℂ := s ∘ φ
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) W := him ▸ mapsTo_image φ (ball 0 1)
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := hs_diff.comp hφ hφ_maps
  have hψ_sq : ∀ z ∈ ball (0 : ℂ) 1, ψ z ^ 2 = φ z - w₀ := fun z hz ↦ hs_sq (hφ_maps hz)
  have hψ_inj : InjOn ψ (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦
    hinj hz₁ hz₂ (sub_left_inj.mp (by rw [← hψ_sq z₁ hz₁, ← hψ_sq z₂ hz₂, heq]))
  have hψ_disj : ∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1, ψ z₁ ≠ -ψ z₂ := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz_eq : z₁ = z₂ := hinj hz₁ hz₂ (sub_left_inj.mp (by
      rw [← hψ_sq z₁ hz₁, ← hψ_sq z₂ hz₂, heq, neg_sq]))
    rw [hz_eq] at heq
    have hψ0 : ψ z₂ = 0 :=
      (mul_eq_zero.mp (show (2 : ℂ) * ψ z₂ = 0 by linear_combination heq)).resolve_left two_ne_zero
    have hfw : φ z₂ = w₀ := by
      have hsq := hψ_sq z₂ hz₂; rw [hψ0, zero_pow two_ne_zero] at hsq
      exact sub_eq_zero.mp hsq.symm
    exact hw₀ (hfw ▸ hφ_maps hz₂)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp
    (TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hψ_diff hψ_inj)
    (ψ 0) (mem_image_of_mem ψ (mem_ball_self zero_lt_one))
  let c : ℂ := -ψ 0
  have hdist_ge : ∀ z ∈ ball (0 : ℂ) 1, ρ ≤ ‖ψ z - c‖ := by
    intro z hz; by_contra hlt; push Not at hlt
    obtain ⟨z₂, hz₂, hz₂_eq⟩ := hρ_sub (show -ψ z ∈ ball (ψ 0) ρ by
      rw [mem_ball, dist_eq_norm, show -ψ z - ψ 0 = -(ψ z - c) by dsimp [c]; ring, norm_neg]
      exact hlt)
    exact hψ_disj z₂ hz₂ z hz hz₂_eq
  let B : ℂ → ℂ := fun z ↦ (ψ z - c)⁻¹
  have hψ_sub_ne : ∀ z ∈ ball (0 : ℂ) 1, ψ z - c ≠ 0 := fun z hz ↦
    norm_ne_zero_iff.mp (lt_of_lt_of_le hρ_pos (hdist_ge z hz)).ne'
  have hB_diff : DifferentiableOn ℂ B (ball (0 : ℂ) 1) :=
    (hψ_diff.sub (differentiableOn_const c)).inv hψ_sub_ne
  have hB_inj : InjOn B (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦
    hψ_inj hz₁ hz₂ (sub_left_inj.mp (inv_injective heq))
  have hB_vol : volume (B '' ball (0 : ℂ) 1) ≠ ⊤ := by
    refine ((measure_mono (t := ball (0 : ℂ) (ρ⁻¹ + 1)) ?_).trans_lt
      MeasureTheory.measure_ball_lt_top).ne
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff]
    have hinv : ‖B z‖ ≤ ρ⁻¹ := by dsimp [B]; rw [norm_inv]; exact inv_anti₀ hρ_pos (hdist_ge z hz)
    linarith
  have hB_ae := ae_restrict_of_ae (s := Set.Ioc (0 : ℝ) (2 * Real.pi))
    (TauCeti.ae_exists_tendsto_circleMap_of_injOn_of_volume_image_ne_top
      hB_diff zero_lt_one hB_inj hB_vol)
  filter_upwards [hB_ae, Complex.ae_diskRadialMax_lt_top hp hφ hφ_in] with θ ⟨LB, hLB⟩ hmax
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hLB_ne : LB ≠ 0 := by
    let M : ℝ := (Complex.diskRadialMax φ θ).toReal
    let R : ℝ := M + ‖w₀‖ + 1 + ‖c‖
    have hR_pos : 0 < R := by have : 0 ≤ M := ENNReal.toReal_nonneg; positivity
    have hnorm_ge : ∀ᶠ r in 𝓝[<] (1 : ℝ), R⁻¹ ≤ ‖B (circleMap 0 r θ)‖ := by
      filter_upwards [hIoo] with r hr
      have hz := circleMap_mem_unitBall hr.1 hr.2 (θ := θ)
      have hφ_le : ‖φ (circleMap 0 r θ)‖ ≤ M := by
        simpa [M] using ENNReal.toReal_mono hmax.ne (Complex.le_diskRadialMax hr.1 hr.2 θ)
      have hψ_sq_le : ‖ψ (circleMap 0 r θ)‖ ^ 2 ≤ M + ‖w₀‖ := by
        rw [← norm_pow, hψ_sq _ hz]; exact (norm_sub_le _ _).trans (by linarith)
      have hψ_le : ‖ψ (circleMap 0 r θ)‖ ≤ M + ‖w₀‖ + 1 := by
        nlinarith [norm_nonneg (ψ (circleMap 0 r θ))]
      dsimp [B]; rw [norm_inv]
      exact inv_anti₀ (norm_pos_iff.mpr (hψ_sub_ne _ hz))
        ((norm_sub_le _ _).trans (by dsimp [R]; linarith))
    exact norm_ne_zero_iff.mp
      (lt_of_lt_of_le (inv_pos.mpr hR_pos) (ge_of_tendsto hLB.norm hnorm_ge)).ne'
  refine ⟨(LB⁻¹ + c) ^ 2 + w₀, ?_⟩
  refine ((((hLB.inv₀ hLB_ne).add tendsto_const_nhds).pow 2).add tendsto_const_nhds).congr' ?_
  filter_upwards [hIoo] with r hr
  have hz := circleMap_mem_unitBall hr.1 hr.2 (θ := θ)
  have hBinv : (B (circleMap 0 r θ))⁻¹ = ψ (circleMap 0 r θ) - c := inv_inv _
  rw [hBinv, sub_add_cancel, hψ_sq _ hz, sub_add_cancel]

private lemma radial_limit_mem_frontier {W : Set ℂ} {f φ : ℂ → ℂ} {a L : ℂ} {θ : ℝ}
    (hW_open : IsOpen W) (hf : TauCeti.IsNormalizedRiemannMapOn f W a)
    (hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) W)
    (hright : Set.RightInvOn φ f (Metric.ball (0 : ℂ) 1))
    (hL : Tendsto (fun r : ℝ ↦ φ (circleMap 0 r θ)) (𝓝[<] (1 : ℝ)) (𝓝 L)) :
    L ∈ frontier W := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hL_clos : L ∈ closure W := mem_closure_of_tendsto hL <| by
    filter_upwards [hIoo] with r hr; exact hφ_maps (circleMap_mem_unitBall hr.1 hr.2)
  have hL_not_mem : L ∉ W := by
    intro hLW
    have h1 : Tendsto (fun r : ℝ ↦ f (φ (circleMap 0 r θ))) (𝓝[<] (1 : ℝ)) (𝓝 (f L)) :=
      (hf.differentiableOn.continuousOn.continuousAt (hW_open.mem_nhds hLW)).tendsto.comp hL
    have h2 : Tendsto (fun r : ℝ ↦ circleMap 0 r θ) (𝓝[<] (1 : ℝ)) (𝓝 (circleMap 0 1 θ)) :=
      (show Continuous (fun r : ℝ ↦ circleMap (0 : ℂ) r θ) by
        simp only [circleMap_zero]; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hfL_eq : f L = circleMap 0 1 θ := tendsto_nhds_unique (h1.congr' <| by
      filter_upwards [hIoo] with r hr; exact hright (circleMap_mem_unitBall hr.1 hr.2)) h2
    have hnorm_lt : ‖f L‖ < 1 := mem_ball_zero_iff.mp (hf.mapsTo hLW)
    rw [hfL_eq, norm_circleMap_zero, abs_one] at hnorm_lt
    exact lt_irrefl 1 hnorm_lt
  rw [frontier, hW_open.interior_eq]
  exact ⟨hL_clos, hL_not_mem⟩

/-- **Lemma 1** (`\label{calig}`, `main.tex` lines 303–319): if `W ⊂ ℂ` is an open simply connected
proper domain with `Complex.InDomainHardySpace p W` and `u : ℂ → ℝ` is continuous on `closure W`,
subharmonic on `W`, bounded above by `K` on `frontier W`, and satisfies
`u z ≤ C * ‖z‖ ^ p + C` on `W`, then `u z ≤ K` for all `z ∈ W`. -/
theorem subharmonic_le_of_inDomainHardySpace {W : Set ℂ} {p K C : ℝ} {u : ℂ → ℝ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hWp : Complex.InDomainHardySpace p W)
    (hu_cont : ContinuousOn u (closure W)) (hu_sub : TauCeti.SubharmonicOn u W)
    (hbdry : ∀ z ∈ frontier W, u z ≤ K)
    (hgrowth : ∀ z ∈ W, u z ≤ C * ‖z‖ ^ p + C) :
    ∀ z ∈ W, u z ≤ K := by
  intro a ha
  have hp : 0 < p := (Complex.inDomainHardySpace_iff.mp hWp).1
  obtain ⟨f, hf⟩ := TauCeti.exists_isNormalizedRiemannMapOn hW_open hW_sc hW_ne_univ ha
  let φ : ℂ → ℂ := Function.invFunOn f W
  have hφ_bij : BijOn φ (ball 0 1) W :=
    hf.bijOn.symm ⟨hf.surjOn.rightInvOn_invFunOn, hf.injOn.leftInvOn_invFunOn⟩
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := by
    have h := DifferentiableOn.invFunOn hf.differentiableOn hW_open hf.injOn
    rwa [hf.image_eq] at h
  have hφ_maps : MapsTo φ (ball 0 1) W := hφ_bij.mapsTo
  have hφ0 : φ 0 = a := by
    dsimp [φ]; rw [← hf.map_base]; exact hf.injOn.leftInvOn_invFunOn ha
  have hφ_in : Complex.InHardySpace p φ :=
    (Complex.inDomainHardySpace_iff_forall_riemannMap hp hW_open hW_sc hW_ne_univ).mp
      hWp hφ_diff hφ_bij.injOn hφ_bij.image_eq
  let v : ℂ → ℝ := fun z ↦ max (u z) K
  have hv_cont : ContinuousOn v (closure W) := hu_cont.sup continuousOn_const
  have hv_sub : TauCeti.SubharmonicOn v W :=
    hu_sub.sup (InnerProductSpace.harmonicOnNhd_const K).subharmonicOn hW_open
  have hv_bdry : ∀ z ∈ frontier W, v z ≤ K := fun z hz ↦ max_le (hbdry z hz) le_rfl
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hv_norm_bound : ∀ z ∈ W, ‖v z‖ ≤ |K| + C' * ‖z‖ ^ p + |C| := by
    intro z hz
    have hpow : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg z) p
    have hprod : 0 ≤ C' * ‖z‖ ^ p := mul_nonneg hC'_nonneg hpow
    have hC_mul : C * ‖z‖ ^ p ≤ C' * ‖z‖ ^ p :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) hpow
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨by linarith [neg_abs_le K, le_max_right (u z) K, abs_nonneg C], max_le ?_ ?_⟩
    · linarith [hgrowth z hz, hC_mul, le_abs_self C, abs_nonneg K]
    · linarith [le_abs_self K, abs_nonneg C]
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [r]; linarith
  have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    dsimp [r]; linarith
  have hr_tendsto : Tendsto r atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hr_lt)
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) = (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ (· + 1) := by
        ext n; simp [Nat.cast_add]; ring
      rw [heq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    simpa [r] using tendsto_const_nhds.sub h1
  have hvφ_sub : TauCeti.SubharmonicOn (v ∘ φ) (ball 0 1) :=
    Complex.subharmonicOn_comp_differentiableOn isOpen_ball hφ_diff hφ_maps hv_sub
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hvol_ne_top : volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hmean_le : ∀ n : ℕ,
      u a ≤ (2 * Real.pi)⁻¹ * ∫ θ, v (φ (circleMap 0 (r n) θ)) ∂μ := by
    intro n
    have hca := Complex.subharmonicOn_circleAverage_le hvφ_sub (hr_pos n).le
      (Metric.closedBall_subset_ball (hr_lt n))
    rw [Real.circleAverage_def, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le] at hca
    calc u a ≤ v a := le_max_left _ _
      _ = (v ∘ φ) 0 := by simp [hφ0]
      _ ≤ (2 * Real.pi)⁻¹ * ∫ θ, v (φ (circleMap 0 (r n) θ)) ∂μ := hca
  classical
  let F : ℝ → ℝ := fun θ ↦
    if h : ∃ L : ℂ, Tendsto (fun t : ℝ ↦ φ (circleMap 0 t θ)) (𝓝[<] (1 : ℝ)) (𝓝 L)
    then v h.choose else K
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (fun θ ↦ v (φ (circleMap 0 (r n) θ))) μ := fun n ↦
    ((hv_cont.mono subset_closure).comp_continuous
      (hφ_diff.continuousOn.comp_continuous (continuous_circleMap 0 (r n))
        (fun _ ↦ circleMap_mem_unitBall (hr_pos n) (hr_lt n)))
      (fun _ ↦ hφ_maps (circleMap_mem_unitBall (hr_pos n) (hr_lt n)))).aestronglyMeasurable
  let bound : ℝ → ℝ := fun θ ↦ |K| + C' * (Complex.diskRadialMax φ θ).toReal ^ p + |C|
  have hbound_int : Integrable bound μ :=
    ((integrableOn_const (hs := hvol_ne_top)).add
      ((Complex.integrableOn_diskRadialMax_rpow hp hφ_diff hφ_in).const_mul C')).add
      (integrableOn_const (hs := hvol_ne_top))
  have h_bound_all : ∀ᵐ θ ∂μ, ∀ n : ℕ, ‖v (φ (circleMap 0 (r n) θ))‖ ≤ bound θ := by
    filter_upwards [Complex.ae_diskRadialMax_lt_top hp hφ_diff hφ_in] with θ hlt n
    have h1 := hv_norm_bound (φ (circleMap 0 (r n) θ))
      (hφ_maps (circleMap_mem_unitBall (hr_pos n) (hr_lt n)))
    have hle_real : ‖φ (circleMap 0 (r n) θ)‖ ≤ (Complex.diskRadialMax φ θ).toReal := by
      simpa using ENNReal.toReal_mono hlt.ne (Complex.le_diskRadialMax (hr_pos n) (hr_lt n) θ)
    have hmul : C' * ‖φ (circleMap 0 (r n) θ)‖ ^ p ≤
        C' * (Complex.diskRadialMax φ θ).toReal ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hle_real hp.le) hC'_nonneg
    calc ‖v (φ (circleMap 0 (r n) θ))‖ ≤ |K| + C' * ‖φ (circleMap 0 (r n) θ)‖ ^ p + |C| := h1
      _ ≤ bound θ := by dsimp [bound]; linarith
  have hae_rad :=
    ae_radial_limit_circleMap hW_open hW_sc hW_ne_univ hp hφ_diff hφ_bij.injOn hφ_bij.image_eq hφ_in
  have h_lim : ∀ᵐ θ ∂μ, Tendsto (fun n : ℕ ↦ v (φ (circleMap 0 (r n) θ))) atTop (𝓝 (F θ)) := by
    filter_upwards [hae_rad] with θ hex
    have hfr := radial_limit_mem_frontier hW_open hf hφ_maps
      hf.surjOn.rightInvOn_invFunOn hex.choose_spec
    have hseq : Tendsto (fun n : ℕ ↦ φ (circleMap 0 (r n) θ)) atTop (𝓝[closure W] hex.choose) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hex.choose_spec.comp hr_tendsto)
        (Eventually.of_forall fun n ↦
          subset_closure (hφ_maps (circleMap_mem_unitBall (hr_pos n) (hr_lt n))))
    have hFθ : F θ = v hex.choose := dite_eq_left hex
    rw [hFθ]
    exact (hv_cont hex.choose hfr.1).tendsto.comp hseq
  have htendsto_int := MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas
    hbound_int (fun n ↦ h_bound_all.mono fun _ h ↦ h n) h_lim
  have hF_int : Integrable F μ :=
    hbound_int.mono' (aestronglyMeasurable_of_tendsto_ae atTop hF_meas h_lim) <| by
      filter_upwards [h_lim, h_bound_all] with θ hlim hseq
      exact le_of_tendsto hlim.norm (Eventually.of_forall hseq)
  have hF_le_K : ∀ᵐ θ ∂μ, F θ ≤ K := by
    filter_upwards [hae_rad] with θ hex
    have hfr := radial_limit_mem_frontier hW_open hf hφ_maps
      hf.surjOn.rightInvOn_invFunOn hex.choose_spec
    have hFθ : F θ = v hex.choose := dite_eq_left hex
    rw [hFθ]
    exact hv_bdry hex.choose hfr
  have hint_le : ∫ θ, F θ ∂μ ≤ ∫ _ : ℝ, K ∂μ :=
    integral_mono_ae hF_int (integrableOn_const (hs := hvol_ne_top)) hF_le_K
  have hint_K : ∫ _ : ℝ, K ∂μ = (2 * Real.pi) * K := by
    simp [μ, Measure.real, Real.volume_Ioc, Real.pi_pos.le]
  have hua_le : u a ≤ (2 * Real.pi)⁻¹ * ∫ θ, F θ ∂μ :=
    ge_of_tendsto (htendsto_int.const_mul (2 * Real.pi)⁻¹) (Eventually.of_forall hmean_le)
  calc u a ≤ (2 * Real.pi)⁻¹ * ∫ θ, F θ ∂μ := hua_le
    _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * K) := by
        rw [← hint_K]
        exact mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr Real.two_pi_pos).le
    _ = K := by field_simp [Real.two_pi_pos.ne']

/-! ### Positive Logarithm and Theorem 1 (General Phragmén–Lindelöf Principle) -/

/-- The positive part of the real logarithm, $\log^+ x = \max(\log x, 0)$. -/
noncomputable def logPlus (x : ℝ) : ℝ := max (Real.log x) 0

/-- Definitional expansion of `logPlus`. -/
theorem logPlus_def (x : ℝ) : logPlus x = max (Real.log x) 0 := by rfl

/-- Nonnegativity of `logPlus`. -/
theorem logPlus_nonneg (x : ℝ) : 0 ≤ logPlus x := le_max_right _ _

/-- For `0 ≤ x ≤ 1`, `logPlus x = 0`. -/
@[simp]
theorem logPlus_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : logPlus x = 0 := by
  rw [logPlus_def, max_eq_right_iff]; exact Real.log_nonpos hx0 hx1

/-- For `1 < x`, `logPlus x = Real.log x`. -/
theorem logPlus_of_one_lt {x : ℝ} (hx : 1 < x) : logPlus x = Real.log x := by
  rw [logPlus_def, max_eq_left_iff]; exact (Real.log_pos hx).le

private lemma le_one_of_logPlus_le_zero {x : ℝ} (h : logPlus x ≤ 0) : x ≤ 1 := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < Real.log x := Real.log_pos hlt
  rw [logPlus_of_one_lt hlt] at h; linarith

private lemma frontier_nonempty_of_isOpen {W : Set ℂ} (hW_open : IsOpen W)
    (hW_ne : W.Nonempty) (hW_ne_univ : W ≠ Set.univ) : (frontier W).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hemp) with rfl | rfl
  · exact hW_ne.ne_empty rfl
  · exact hW_ne_univ rfl

private lemma phragmenLindelof_of_inDomainHardySpace_one {W : Set ℂ} {p : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hWp : Complex.InDomainHardySpace p W) (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ ((1 : ℝ) : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ W, ‖f z‖ ≤ 1 := by
  classical
  let u : ℂ → ℝ := fun z ↦ if z ∈ W then logPlus ‖f z‖ else 0
  have hu_sub : TauCeti.SubharmonicOn u W :=
    (Complex.subharmonicOn_max_log_norm_zero hW_open hf).congr hW_open fun z hz ↦ by
      simp [u, logPlus_def, hz]
  have hu_nonneg : ∀ z : ℂ, 0 ≤ u z := fun z ↦ by
    dsimp [u]; split_ifs
    · exact logPlus_nonneg _
    · exact le_rfl
  have hu_bdry : ∀ z ∈ frontier W, u z ≤ 0 := fun z hz ↦ by
    have hzW : z ∉ W := by rw [frontier, hW_open.interior_eq] at hz; exact hz.2
    simp [u, hzW]
  have hu_cont : ContinuousOn u (closure W) := by
    intro z hz
    by_cases hzW : z ∈ W
    · exact (hu_sub.continuousOn.continuousAt (hW_open.mem_nhds hzW)).continuousWithinAt
    · have hz_fr : z ∈ frontier W := by rw [frontier, hW_open.interior_eq]; exact ⟨hz, hzW⟩
      have huz : u z = 0 := by simp [u, hzW]
      rw [ContinuousWithinAt, huz, Metric.tendsto_nhds]
      intro ε hε
      have hδ : 0 < Real.exp (ε / 2) - 1 := by
        linarith [Real.one_lt_exp_iff.mpr (show 0 < ε / 2 by linarith)]
      have hevW := (limsup_norm_le_iff.mp (hbdry z hz_fr)) (Real.exp (ε / 2) - 1) hδ
      rw [eventually_nhdsWithin_iff] at hevW
      filter_upwards [nhdsWithin_le_nhds hevW] with w hw
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nonneg w)]
      by_cases hwW : w ∈ W
      · have hnorm : ‖f w‖ ≤ Real.exp (ε / 2) := by linarith [hw hwW]
        have hle : u w ≤ ε / 2 := by
          simp only [u, hwW, ↓reduceIte, logPlus_def]
          refine max_le ?_ (by linarith)
          rcases eq_or_lt_of_le (norm_nonneg (f w)) with h0 | hpos
          · rw [← h0, Real.log_zero]; linarith
          · exact (Real.log_le_log hpos hnorm).trans (Real.log_exp _).le
        linarith
      · simp [u, hwW, hε]
  obtain ⟨C, hC, hfg⟩ := hgrowth
  let C' : ℝ := max C (logPlus C)
  have hu_growth : ∀ z ∈ W, u z ≤ C' * ‖z‖ ^ p + C' := by
    intro z hz
    have hpow : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg z) p
    have hC'_pos : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
    simp only [u, hz, ↓reduceIte, logPlus_def]
    refine max_le ?_ (by positivity)
    rcases eq_or_lt_of_le (norm_nonneg (f z)) with h0 | hpos
    · rw [← h0, Real.log_zero]; positivity
    · calc Real.log ‖f z‖
          ≤ Real.log (C * Real.exp (C * ‖z‖ ^ p)) := Real.log_le_log hpos (hfg z hz)
        _ = Real.log C + C * ‖z‖ ^ p := by
            rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ logPlus C + C * ‖z‖ ^ p := by rw [logPlus_def]; linarith [le_max_left (Real.log C) 0]
        _ ≤ C' + C' * ‖z‖ ^ p := by gcongr; exacts [le_max_right _ _, le_max_left _ _]
        _ = C' * ‖z‖ ^ p + C' := add_comm _ _
  have hle0 := subharmonic_le_of_inDomainHardySpace hW_open hW_sc hW_ne_univ hWp
    hu_cont hu_sub hu_bdry hu_growth
  exact fun z hz ↦ le_one_of_logPlus_le_zero (by simpa [u, hz] using hle0 z hz)

private lemma phragmenLindelof_of_inDomainHardySpace_pos {W : Set ℂ} {p K : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hWp : Complex.InDomainHardySpace p W) (hK : 0 < K) (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ W, ‖f z‖ ≤ K := by
  let g : ℂ → ℂ := fun z ↦ (K : ℂ)⁻¹ * f z
  have hgnorm : ∀ z : ℂ, ‖g z‖ = K⁻¹ * ‖f z‖ := fun z ↦ by
    dsimp [g]; rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hK.le]
  have hg_bdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖g z‖ : EReal)) (𝓝[W] ζ) ≤ ((1 : ℝ) : EReal) := by
    intro ζ hζ; rw [limsup_norm_le_iff]; intro ε hε
    filter_upwards [(limsup_norm_le_iff.mp (hbdry ζ hζ)) (K * ε) (mul_pos hK hε)] with z hz
    rw [hgnorm z]
    calc K⁻¹ * ‖f z‖ ≤ K⁻¹ * (K + K * ε) :=
          mul_le_mul_of_nonneg_left hz (inv_pos.mpr hK).le
      _ = 1 + ε := by field_simp [hK.ne']
  have hg_growth : ∃ C₁ > 0, ∀ z ∈ W, ‖g z‖ ≤ C₁ * Real.exp (C₁ * ‖z‖ ^ p) := by
    obtain ⟨C, hC, hfg⟩ := hgrowth
    refine ⟨max (K⁻¹ * C) C, lt_of_lt_of_le hC (le_max_right _ _), fun z hz ↦ ?_⟩
    rw [hgnorm z]
    have hpow : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg z) p
    calc K⁻¹ * ‖f z‖ ≤ (K⁻¹ * C) * Real.exp (C * ‖z‖ ^ p) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hfg z hz) (inv_pos.mpr hK).le
      _ ≤ max (K⁻¹ * C) C * Real.exp (max (K⁻¹ * C) C * ‖z‖ ^ p) := by
          gcongr; exacts [le_max_left _ _, le_max_right _ _]
  have hgle := phragmenLindelof_of_inDomainHardySpace_one hW_open hW_sc hW_ne_univ hWp
    (hf.const_mul _) hg_bdry hg_growth
  intro z hz
  have h1 := hgle z hz; rw [hgnorm z] at h1
  calc ‖f z‖ = K * (K⁻¹ * ‖f z‖) := by field_simp [hK.ne']
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left h1 hK.le
    _ = K := mul_one K

/-- **Theorem 1** (`\label{phraglind1}`, `main.tex` lines 257–259, 321–333): if `W ⊂ ℂ` is an open
simply connected proper domain with `Complex.InDomainHardySpace p W`, `f` is holomorphic on `W`,
$\limsup_{z \to \zeta,\, z \in W} \|f(z)\| \le K$ for every $\zeta \in \partial W$, and
$\|f(z)\| \le C \exp(C \|z\|^p)$ on `W` for some `C > 0`, then $\|f(z)\| \le K$ for all
`z ∈ W`. -/
theorem phragmenLindelof_of_inDomainHardySpace {W : Set ℂ} {p K : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hWp : Complex.InDomainHardySpace p W) (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ W, ‖f z‖ ≤ K := by
  rcases lt_or_ge 0 K with hK | hK
  · exact phragmenLindelof_of_inDomainHardySpace_pos hW_open hW_sc hW_ne_univ hWp hK hf hbdry
      hgrowth
  · intro z hz
    obtain ⟨ζ, hζ⟩ := frontier_nonempty_of_isOpen hW_open ⟨z, hz⟩ hW_ne_univ
    have hneBot : (𝓝[W] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hζ.1
    have hK_nonneg : 0 ≤ K := by
      by_contra hlt; push Not at hlt
      obtain ⟨w, hw⟩ := ((limsup_norm_le_iff.mp (hbdry ζ hζ)) (-K / 2) (by linarith)).exists
      linarith [norm_nonneg (f w)]
    rw [le_antisymm hK hK_nonneg]
    by_contra hpos; push Not at hpos
    have hbdry_ε : ∀ ξ ∈ frontier W,
        Filter.limsup (fun w ↦ (‖f w‖ : EReal)) (𝓝[W] ξ) ≤ ((‖f z‖ / 2 : ℝ) : EReal) :=
      fun ξ hξ ↦ (hbdry ξ hξ).trans (EReal.coe_le_coe_iff.mpr (by linarith))
    have hle := phragmenLindelof_of_inDomainHardySpace_pos hW_open hW_sc hW_ne_univ hWp
      (by linarith) hf hbdry_ε hgrowth z hz
    linarith

/-! ### Section 2: Corollary 1 and Koebe Sharpness -/

/-- **Nonpositive-exponent boundedness reduction**: if `f` is holomorphic on an open set `W ⊆ ℂ`
with finite boundary limsup on `frontier W` and growth `‖f z‖ ≤ C * exp (C * ‖z‖ ^ p)` for
`p ≤ 0`, then `f` is globally bounded on `W`. -/
theorem exists_bounded_of_limsup_of_growth_nonpos {W : Set ℂ} {p K C : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal))
    (hp : p ≤ 0) (hC : 0 < C)
    (hgrowth : ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∃ M > 0, ∀ z ∈ W, ‖f z‖ ≤ M := by
  have hlocal : ∃ δ > 0, ∃ B > 0, ∀ z ∈ W ∩ Metric.ball (0 : ℂ) δ, ‖f z‖ ≤ B := by
    by_cases h0W : (0 : ℂ) ∈ W
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
        (hf.continuousOn.continuousAt (hW_open.mem_nhds h0W)) 1 zero_lt_one
      refine ⟨δ, hδ, ‖f 0‖ + 1, by positivity, fun z hz ↦ ?_⟩
      have hdist : ‖f z - f 0‖ < 1 := by
        simpa [dist_eq_norm] using hball (by simpa [mem_ball] using hz.2)
      calc ‖f z‖ = ‖(f z - f 0) + f 0‖ := by ring_nf
        _ ≤ ‖f z - f 0‖ + ‖f 0‖ := norm_add_le _ _
        _ ≤ ‖f 0‖ + 1 := by linarith
    · by_cases h0c : (0 : ℂ) ∈ closure W
      · have h0fr : (0 : ℂ) ∈ frontier W := by rw [frontier, hW_open.interior_eq]; exact ⟨h0c, h0W⟩
        have hev := (limsup_norm_le_iff.mp (hbdry 0 h0fr)) 1 zero_lt_one
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        refine ⟨δ, hδ, max (K + 1) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
          fun z hz ↦ (hball (by simpa [mem_ball] using hz.2) hz.1).trans (le_max_left _ _)⟩
      · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 h0c
        exact ⟨δ, hδ, 1, zero_lt_one, fun z hz ↦ absurd (subset_closure hz.1) (hsub hz.2)⟩
  obtain ⟨δ, hδ, B, hB, hloc⟩ := hlocal
  refine ⟨max B (C * Real.exp (C * δ ^ p)), lt_of_lt_of_le hB (le_max_left _ _), fun z hz ↦ ?_⟩
  by_cases hlt : ‖z‖ < δ
  · exact (hloc z ⟨hz, mem_ball_zero_iff.mpr hlt⟩).trans (le_max_left _ _)
  · push Not at hlt
    have hpow : ‖z‖ ^ p ≤ δ ^ p := Real.rpow_le_rpow_of_nonpos hδ hlt hp
    have hexp : C * Real.exp (C * ‖z‖ ^ p) ≤ C * Real.exp (C * δ ^ p) := by gcongr
    exact ((hgrowth z hz).trans hexp).trans (le_max_right _ _)

/-- **Corollary 1** (`\label{simpcon}`, `main.tex` lines 263–265): on any open simply connected
proper domain `W ⊂ ℂ`, if `f` is holomorphic on `W`,
$\limsup_{z \to \zeta,\, z \in W} \|f(z)\| \le K$ for every $\zeta \in \partial W$, and
$\|f(z)\| \le C \exp(C \|z\|^p)$ on `W` for some `p < 1 / 2` and `C > 0`, then
$\|f(z)\| \le K$ for all `z ∈ W`. -/
theorem phragmenLindelof_simplyConnected {W : Set ℂ} {p K : ℝ} {f : ℂ → ℂ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hp : p < 1 / 2) (hf : DifferentiableOn ℂ f W)
    (hbdry : ∀ ζ ∈ frontier W,
      Filter.limsup (fun z ↦ (‖f z‖ : EReal)) (𝓝[W] ζ) ≤ (K : EReal))
    (hgrowth : ∃ C > 0, ∀ z ∈ W, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ ^ p)) :
    ∀ z ∈ W, ‖f z‖ ≤ K := by
  rcases lt_or_ge 0 p with hp0 | hp0
  · exact phragmenLindelof_of_inDomainHardySpace hW_open hW_sc hW_ne_univ
      (Complex.inDomainHardySpace_of_lt_half hp0 hp hW_open hW_sc hW_ne_univ) hf hbdry hgrowth
  · obtain ⟨C, hC, hfg⟩ := hgrowth
    obtain ⟨M, hM, hfbdd⟩ :=
      exists_bounded_of_limsup_of_growth_nonpos hW_open hf hbdry hp0 hC hfg
    refine phragmenLindelof_of_inDomainHardySpace hW_open hW_sc hW_ne_univ
      (Complex.inDomainHardySpace_of_lt_half (p := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        hW_open hW_sc hW_ne_univ)
      hf hbdry ⟨M, hM, fun z hz ↦ ?_⟩
    have hexp_ge : 1 ≤ Real.exp (M * ‖z‖ ^ (1 / 4 : ℝ)) :=
      Real.one_le_exp (mul_nonneg hM.le (Real.rpow_nonneg (norm_nonneg z) _))
    calc ‖f z‖ ≤ M := hfbdd z hz
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * Real.exp (M * ‖z‖ ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hexp_ge hM.le

/-- **Koebe Hardy-space threshold** (`main.tex` line 261): for `0 < p`, the Koebe function belongs
to `Complex.InHardySpace p` if and only if `p < 1 / 2`. -/
theorem koebeFun_inHardySpace_iff {p : ℝ} (hp : 0 < p) :
    Complex.InHardySpace p Complex.koebeFun ↔ p < 1 / 2 :=
  ⟨fun h ↦ by
      by_contra hge; push Not at hge
      exact Complex.not_inHardySpace_koebeFun_of_ge_half hge h,
    Complex.inHardySpace_koebeFun hp⟩

/-- **Exact image of the Koebe function** (`main.tex` line 261, sign-corrected): `Complex.koebeFun`
maps `Metric.ball (0 : ℂ) 1` onto the slit plane $\mathbb{C} \setminus (-\infty, -1/4]$. -/
theorem koebeFun_image_sharp :
    Complex.koebeFun '' Metric.ball (0 : ℂ) 1 =
      {w : ℂ | ¬ (w.im = 0 ∧ w.re ≤ -(1 / 4 : ℝ))} :=
  Complex.koebeFun_image_eq

/-- **Counterexample to the sign typo on `main.tex` line 261**: `0 = Complex.koebeFun 0` belongs to
`Complex.koebeFun '' Metric.ball (0 : ℂ) 1`, so this image is not equal to
$\mathbb{C} \setminus (-\infty, 1/4]$. -/
theorem koebeFun_image_ne_pos_quarter_slit :
    Complex.koebeFun '' Metric.ball (0 : ℂ) 1 ≠
      {w : ℂ | ¬ (w.im = 0 ∧ w.re ≤ (1 / 4 : ℝ))} := by
  intro heq
  have h0_mem : (0 : ℂ) ∈ Complex.koebeFun '' Metric.ball (0 : ℂ) 1 :=
    ⟨0, mem_ball_self zero_lt_one, by simp [Complex.koebeFun_def]⟩
  rw [heq] at h0_mem
  exact h0_mem ⟨by simp, by norm_num⟩

/-- **Sharpness at $p = 1/2$ on the Koebe domain**: the Koebe slit domain
`Complex.koebeFun '' Metric.ball (0 : ℂ) 1` does not belong to
`Complex.InDomainHardySpace (1 / 2)`. -/
theorem not_inDomainHardySpace_koebeFun_image_half :
    ¬ Complex.InDomainHardySpace (1 / 2) (Complex.koebeFun '' Metric.ball (0 : ℂ) 1) := by
  have heq : (· + (-(1 / 4 : ℂ))) '' Complex.slitPlane =
      Complex.koebeFun '' Metric.ball (0 : ℂ) 1 := by
    rw [Complex.koebeFun_image_eq]
    ext w
    simp only [mem_image, Complex.mem_slitPlane_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩ ⟨him, hre⟩
      have hzim : z.im = 0 := by simpa using him
      have hzre : z.re ≤ 0 := by
        have : (z + -(1 / 4 : ℂ)).re = z.re - 1 / 4 := by simp [sub_eq_add_neg]
        linarith
      rcases hz with hpos | hne
      · linarith
      · exact hne hzim
    · intro hw
      refine ⟨w + (1 / 4 : ℂ), ?_, by ring⟩
      by_contra hnot; push Not at hnot
      have hwim : w.im = 0 := by simpa using hnot.2
      have hwre : w.re ≤ -(1 / 4 : ℝ) := by
        have : (w + (1 / 4 : ℂ)).re = w.re + 1 / 4 := by simp
        linarith [hnot.1]
      exact hw ⟨hwim, hwre⟩
  rw [← heq, Complex.inDomainHardySpace_translate_iff]
  exact Complex.not_inDomainHardySpace_slitPlane_half

end Papers.arxiv_2511_03872
