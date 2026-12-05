module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11569.ShamlooMethod

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Shamloo et al. Decay Space, $\ell^2$-Frame Bound, and Kernel Product Regularity

This module formalizes the analytic decay space
$\mathbf{L}_\alpha(\psi^{\mathrm{SE}}(\mathscr{D}_d))$ (`IsMemLAlpha`), its strip decay and
endpoint vanishing properties, the uniform $\ell^2$-frame bound $\sum_j |S(j, h)(x)|^2 \le 5$
(`sum_sq_sinc_basis_le`), the complex basis `shamlooComplexBasis`, the
$\sqrt{7}\,\|\mathbf{d}\|_2$ approximation bound (`shamloo_norm_approx_le_sqrt7`), and the
kernel-product endpoint-$r$-power bound (`shamloo_kernel_mul_u_rpow`) supporting Theorem 3.1
(`thm:Shamloo`) in `ShamlooConvergence`.

## Main declarations

* `Papers.arxiv_2503_11569.IsMemLAlpha`, `Papers.arxiv_2503_11569.isMemLAlpha_def`,
  `Papers.arxiv_2503_11569.isMemLAlpha_iff`, `Papers.arxiv_2503_11569.IsMemLAlpha.mul`,
  `Papers.arxiv_2503_11569.IsMemLAlpha.strip_bound`,
  `Papers.arxiv_2503_11569.IsMemLAlpha.eq_zero_endpoints`,
  `Papers.arxiv_2503_11569.IsMemLAlpha.endpoint_rpow_bound`.
* `Papers.arxiv_2503_11569.sum_sq_sinc_basis_le`,
  `Papers.arxiv_2503_11569.shamlooComplexBasis`,
  `Papers.arxiv_2503_11569.shamloo_norm_approx_le_sqrt7`,
  `Papers.arxiv_2503_11569.shamloo_kernel_mul_u_rpow`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Section 3.1, Definition 3.1 (`\label{eq:LC}`, lines 710–722) and boundary vanishing discussion
  (lines 751–754): `IsMemLAlpha`, `IsMemLAlpha.strip_bound`, `IsMemLAlpha.eq_zero_endpoints`.
* Section 3.1, Theorem 3.1 (`\label{thm:Shamloo}`, lines 727–748) supporting estimates:
  `sum_sq_sinc_basis_le`, `shamlooComplexBasis`, `shamloo_norm_approx_le_sqrt7`,
  `shamloo_kernel_mul_u_rpow`.

## Formalization notes

In `VolterraFredholm.tex` (`arXiv:2503.11569v3`), Section 3.1, Definition 3.1 (line 721), the
domain on which the decay inequality holds is printed as $z \in \mathscr{D}$ instead of
$z \in \psi^{\mathrm{SE}}(\mathscr{D}_d)$; `IsMemLAlpha` quantifies over `Sinc.seDomain a b d`.
-/

public section

namespace Papers.arxiv_2503_11569

open Filter Set Topology

/-! ### 1. Function Space `IsMemLAlpha` and Core Analytic Properties -/

/-- Membership in the Shamloo et al. analytic decay space
$\mathbf{L}_\alpha(\psi^{\mathrm{SE}}(\mathscr{D}_d))$ with $0 < \alpha \le 1$ and
$0 < d \le \pi / 2$. -/
def IsMemLAlpha (a b α d : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 < d ∧ d ≤ Real.pi / 2 ∧
    DifferentiableOn ℂ f (Sinc.seDomain a b d) ∧
    ∃ L : ℝ, ∀ z ∈ Sinc.seDomain a b d,
      ‖f z‖ ≤ L * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
        (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)

/-- Definitional expansion of `IsMemLAlpha`. -/
theorem isMemLAlpha_def (a b α d : ℝ) (f : ℂ → ℂ) :
    IsMemLAlpha a b α d f =
      (0 < α ∧ α ≤ 1 ∧ 0 < d ∧ d ≤ Real.pi / 2 ∧
        DifferentiableOn ℂ f (Sinc.seDomain a b d) ∧
        ∃ L : ℝ, ∀ z ∈ Sinc.seDomain a b d,
          ‖f z‖ ≤ L * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
            (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α)) := by rfl

@[simp, grind =] theorem isMemLAlpha_iff {a b α d : ℝ} {f : ℂ → ℂ} :
    IsMemLAlpha a b α d f ↔
      0 < α ∧ α ≤ 1 ∧ 0 < d ∧ d ≤ Real.pi / 2 ∧
        DifferentiableOn ℂ f (Sinc.seDomain a b d) ∧
        ∃ L : ℝ, ∀ z ∈ Sinc.seDomain a b d,
          ‖f z‖ ≤ L * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
            (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α) := by rfl

/-- Nonnegative-constant upgrade for `IsMemLAlpha`. -/
theorem IsMemLAlpha.exists_nonneg_bound {a b α d : ℝ} {f : ℂ → ℂ}
    (hf : IsMemLAlpha a b α d f) :
    ∃ L ≥ 0, ∀ z ∈ Sinc.seDomain a b d,
      ‖f z‖ ≤ L * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
        (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α) := by
  obtain ⟨_, _, _, _, _, L, hL⟩ := hf
  refine ⟨max L 0, le_max_right L 0, fun z hz ↦ (hL z hz).trans ?_⟩
  have hden : 0 ≤ (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α) := Real.rpow_nonneg (by positivity) _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left L 0) (Real.rpow_nonneg (norm_nonneg _) _)) hden

private lemma seTransform_ratio {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi)
    {ζ : ℂ} (hζ : ζ ∈ Quadrature.openStrip d) :
    (Sinc.seTransform a b ζ - a) / ((b : ℂ) - Sinc.seTransform a b ζ) = Complex.exp ζ := by
  have hz : Sinc.seTransform a b ζ ∈ Sinc.seDomain a b d := by
    rw [Sinc.seDomain_def]; exact Set.mem_image_of_mem _ hζ
  have hmem := (Sinc.mem_seDomain_iff hab hd0 hdπ).mp hz
  have hinv := Sinc.seComplexInv_seTransform hab hd0 hdπ hζ
  rw [Sinc.seComplexInv_def] at hinv
  have hne : (Sinc.seTransform a b ζ - a) / ((b : ℂ) - Sinc.seTransform a b ζ) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hmem.1) (sub_ne_zero.mpr hmem.2.1.symm)
  calc (Sinc.seTransform a b ζ - a) / ((b : ℂ) - Sinc.seTransform a b ζ)
      = Complex.exp (Complex.log ((Sinc.seTransform a b ζ - a) /
          ((b : ℂ) - Sinc.seTransform a b ζ))) := (Complex.exp_log hne).symm
    _ = Complex.exp ζ := by rw [hinv]

/-- Exponential strip decay for any function satisfying an `IsMemLAlpha`-type bound. -/
theorem norm_seTransform_le_exp_of_lAlpha {a b α d L : ℝ} (hab : a < b) (hα : 0 < α)
    (hL : 0 ≤ L) (hd0 : 0 < d) (hdπ : d < Real.pi) {f : ℂ → ℂ}
    (hf : ∀ z ∈ Sinc.seDomain a b d,
      ‖f z‖ ≤ L * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
        (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α))
    {ζ : ℂ} (hζ : ζ ∈ Quadrature.openStrip d) :
    ‖f (Sinc.seTransform a b ζ)‖ ≤ L * Real.exp (-α * |ζ.re|) := by
  have hz : Sinc.seTransform a b ζ ∈ Sinc.seDomain a b d := by
    rw [Sinc.seDomain_def]; exact Set.mem_image_of_mem _ hζ
  have hrat := seTransform_ratio hab hd0 hdπ hζ
  have hbound := hf (Sinc.seTransform a b ζ) hz
  rw [hrat, Complex.norm_exp] at hbound
  refine hbound.trans ?_
  have hexp_pos : 0 < Real.exp ζ.re := Real.exp_pos ζ.re
  have hfrac : Real.exp ζ.re ^ α / (1 + Real.exp ζ.re) ^ (2 * α) ≤ Real.exp (-α * |ζ.re|) := by
    rw [← Real.exp_mul]
    rcases le_total ζ.re 0 with hre | hre
    · rw [abs_of_nonpos hre, show -α * -ζ.re = ζ.re * α by ring]
      have h1 : (1 : ℝ) ≤ (1 + Real.exp ζ.re) ^ (2 * α) :=
        Real.one_le_rpow (by linarith) (by positivity)
      exact div_le_self (Real.exp_pos _).le h1
    · rw [abs_of_nonneg hre]
      have h1 : Real.exp (2 * α * ζ.re) ≤ (1 + Real.exp ζ.re) ^ (2 * α) := by
        rw [show 2 * α * ζ.re = ζ.re * (2 * α) by ring, Real.exp_mul]
        exact Real.rpow_le_rpow hexp_pos.le (by linarith) (by positivity)
      refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) h1).trans_eq ?_
      rw [← Real.exp_sub]; congr 1; ring
  calc L * Real.exp ζ.re ^ α / (1 + Real.exp ζ.re) ^ (2 * α)
      = L * (Real.exp ζ.re ^ α / (1 + Real.exp ζ.re) ^ (2 * α)) := by ring
    _ ≤ L * Real.exp (-α * |ζ.re|) := mul_le_mul_of_nonneg_left hfrac hL

/-- Pullback of any `IsMemLAlpha` function to `Quadrature.openStrip d` has bilateral exponential
decay `L * exp (-α * |ζ.re|)`. -/
theorem IsMemLAlpha.strip_bound {a b α d : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsMemLAlpha a b α d f) :
    ∃ L ≥ 0, ∀ ζ ∈ Quadrature.openStrip d,
      ‖f (Sinc.seTransform a b ζ)‖ ≤ L * Real.exp (-α * |ζ.re|) := by
  obtain ⟨L, hL0, hL⟩ := hf.exists_nonneg_bound
  exact ⟨L, hL0, fun ζ hζ ↦ norm_seTransform_le_exp_of_lAlpha hab hf.1 hL0 hf.2.2.1
    (by linarith [hf.2.2.2.1, Real.pi_pos]) hL hζ⟩

/-- Every `IsMemLAlpha` function vanishes as `t → a⁺` along `(a, b)`. -/
theorem IsMemLAlpha.tendsto_nhdsGT {a b α d : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsMemLAlpha a b α d f) :
    Tendsto (fun t : ℝ ↦ f (t : ℂ)) (𝓝[>] a) (𝓝 0) := by
  obtain ⟨L, hL0, hstrip⟩ := hf.strip_bound hab
  have hlim : Tendsto (fun t : ℝ ↦ L * Real.exp (-α * |Sinc.seInv a b t|)) (𝓝[>] a) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -α * |Sinc.seInv a b t|) (𝓝[>] a) atBot := by
      have habs : Tendsto (fun t : ℝ ↦ |Sinc.seInv a b t|) (𝓝[>] a) atTop :=
        tendsto_abs_atBot_atTop.comp (Sinc.tendsto_seInv_nhdsGT hab)
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hf.1) habs
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul L
  refine squeeze_zero_norm' ?_ hlim
  have hIoo : Set.Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
  filter_upwards [hIoo] with t ht
  have hζ : (Sinc.seInv a b t : ℂ) ∈ Quadrature.openStrip d := by
    simp [Quadrature.mem_openStrip_iff, hf.2.2.1]
  have heq : Sinc.seTransform a b (Sinc.seInv a b t : ℂ) = (t : ℂ) := by
    rw [Sinc.seTransform_ofReal, Sinc.seReal_seInv hab ht]
  simpa [heq] using hstrip (Sinc.seInv a b t : ℂ) hζ

/-- Every `IsMemLAlpha` function vanishes as `t → b⁻` along `(a, b)`. -/
theorem IsMemLAlpha.tendsto_nhdsLT {a b α d : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsMemLAlpha a b α d f) :
    Tendsto (fun t : ℝ ↦ f (t : ℂ)) (𝓝[<] b) (𝓝 0) := by
  obtain ⟨L, hL0, hstrip⟩ := hf.strip_bound hab
  have hlim : Tendsto (fun t : ℝ ↦ L * Real.exp (-α * |Sinc.seInv a b t|)) (𝓝[<] b) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -α * |Sinc.seInv a b t|) (𝓝[<] b) atBot := by
      have habs : Tendsto (fun t : ℝ ↦ |Sinc.seInv a b t|) (𝓝[<] b) atTop :=
        tendsto_abs_atTop_atTop.comp (Sinc.tendsto_seInv_nhdsLT hab)
      exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hf.1) habs
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul L
  refine squeeze_zero_norm' ?_ hlim
  have hIoo : Set.Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
  filter_upwards [hIoo] with t ht
  have hζ : (Sinc.seInv a b t : ℂ) ∈ Quadrature.openStrip d := by
    simp [Quadrature.mem_openStrip_iff, hf.2.2.1]
  have heq : Sinc.seTransform a b (Sinc.seInv a b t : ℂ) = (t : ℂ) := by
    rw [Sinc.seTransform_ofReal, Sinc.seReal_seInv hab ht]
  simpa [heq] using hstrip (Sinc.seInv a b t : ℂ) hζ

/-- Any continuous function `u : C(Set.Icc a b, ℂ)` agreeing on `(a, b)` with an `IsMemLAlpha`
function vanishes at both endpoints `a` and `b`. -/
theorem IsMemLAlpha.eq_zero_endpoints {a b α d : ℝ} (hab : a < b) {f : ℂ → ℂ}
    (hf : IsMemLAlpha a b α d f) {u : C(Set.Icc a b, ℂ)}
    (hu : ∀ t (ht : t ∈ Set.Ioo a b), u ⟨t, ht.1.le, ht.2.le⟩ = f (t : ℂ)) :
    u ⟨a, le_rfl, hab.le⟩ = 0 ∧ u ⟨b, hab.le, le_rfl⟩ = 0 := by
  constructor
  · have hcont : Tendsto (fun t : ℝ ↦ u (Set.projIcc a b hab.le t)) (𝓝[>] a)
        (𝓝 (u ⟨a, le_rfl, hab.le⟩)) := by
      have h1 : Tendsto (fun t : ℝ ↦ u (Set.projIcc a b hab.le t)) (𝓝 a)
          (𝓝 (u (Set.projIcc a b hab.le a))) :=
        (u.continuous.comp continuous_projIcc).continuousAt.tendsto
      rw [Set.projIcc_left] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have heq : (fun t : ℝ ↦ u (Set.projIcc a b hab.le t)) =ᶠ[𝓝[>] a] fun t ↦ f (t : ℂ) := by
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      rw [Set.projIcc_of_mem hab.le ⟨ht.1.le, ht.2.le⟩, hu t ht]
    exact tendsto_nhds_unique (hcont.congr' heq) (hf.tendsto_nhdsGT hab)
  · have hcont : Tendsto (fun t : ℝ ↦ u (Set.projIcc a b hab.le t)) (𝓝[<] b)
        (𝓝 (u ⟨b, hab.le, le_rfl⟩)) := by
      have h1 : Tendsto (fun t : ℝ ↦ u (Set.projIcc a b hab.le t)) (𝓝 b)
          (𝓝 (u (Set.projIcc a b hab.le b))) :=
        (u.continuous.comp continuous_projIcc).continuousAt.tendsto
      rw [Set.projIcc_right] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have heq : (fun t : ℝ ↦ u (Set.projIcc a b hab.le t)) =ᶠ[𝓝[<] b] fun t ↦ f (t : ℂ) := by
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      rw [Set.projIcc_of_mem hab.le ⟨ht.1.le, ht.2.le⟩, hu t ht]
    exact tendsto_nhds_unique (hcont.congr' heq) (hf.tendsto_nhdsLT hab)

/-- Conversion from an `IsMemLAlpha` bound on `f` to an endpoint-rpow bound on
`z ↦ f z * ((b : ℂ) - a) / ((z - a) * ((b : ℂ) - z))` over `Sinc.seDomain a b d`. -/
theorem IsMemLAlpha.endpoint_rpow_bound {a b α d L : ℝ} (hab : a < b) (hα : 0 < α)
    (hL : 0 ≤ L) (hd0 : 0 < d) (hdπ : d < Real.pi) {f : ℂ → ℂ}
    (hf : ∀ z ∈ Sinc.seDomain a b d,
      ‖f z‖ ≤ L * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
        (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α))
    {z : ℂ} (hz : z ∈ Sinc.seDomain a b d) :
    ‖f z * ((b : ℂ) - a) / ((z - a) * ((b : ℂ) - z))‖ ≤
      L * (b - a) ^ (1 - 2 * α) * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1) := by
  have hmem := (Sinc.mem_seDomain_iff hab hd0 hdπ).mp hz
  have hba : 0 < b - a := sub_pos.mpr hab
  have hp : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hmem.1)
  have hq : 0 < ‖(b : ℂ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hmem.2.1.symm)
  have hpq : 0 < ‖z - a‖ + ‖(b : ℂ) - z‖ := by positivity
  have htri : b - a ≤ ‖z - a‖ + ‖(b : ℂ) - z‖ := by
    have heq : (b : ℂ) - a = (z - a) + ((b : ℂ) - z) := by ring
    calc b - a = ‖((b - a : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hba.le]
      _ = ‖(b : ℂ) - a‖ := by push_cast; rfl
      _ = ‖(z - a) + ((b : ℂ) - z)‖ := by rw [heq]
      _ ≤ ‖z - a‖ + ‖(b : ℂ) - z‖ := norm_add_le _ _
  have hfz := hf z hz
  have hratio : ‖(z - a) / ((b : ℂ) - z)‖ ^ α / (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α) =
      ‖z - a‖ ^ α * ‖(b : ℂ) - z‖ ^ α / (‖z - a‖ + ‖(b : ℂ) - z‖) ^ (2 * α) := by
    rw [norm_div, Real.div_rpow hp.le hq.le]
    have h1 : 1 + ‖z - a‖ / ‖(b : ℂ) - z‖ = (‖z - a‖ + ‖(b : ℂ) - z‖) / ‖(b : ℂ) - z‖ := by
      field_simp [hq.ne']; ring
    rw [h1, Real.div_rpow hpq.le hq.le,
      show 2 * α = α + α by ring, Real.rpow_add hq]
    field_simp [hpq.ne', hq.ne', (Real.rpow_pos_of_pos hq α).ne']
  rw [mul_div_assoc, hratio] at hfz
  have hnorm_ba : ‖(b : ℂ) - a‖ = b - a := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hba.le]
  rw [norm_div, norm_mul, norm_mul, hnorm_ba]
  have hstep1 : ‖f z‖ * (b - a) / (‖z - a‖ * ‖(b : ℂ) - z‖) ≤
      (L * (‖z - a‖ ^ α * ‖(b : ℂ) - z‖ ^ α / (‖z - a‖ + ‖(b : ℂ) - z‖) ^ (2 * α))) *
        (b - a) / (‖z - a‖ * ‖(b : ℂ) - z‖) := by gcongr
  refine hstep1.trans ?_
  have hpow_tri : (b - a) ^ (2 * α) ≤ (‖z - a‖ + ‖(b : ℂ) - z‖) ^ (2 * α) :=
    Real.rpow_le_rpow hba.le htri (by positivity)
  have hba_div : (b - a) / (‖z - a‖ + ‖(b : ℂ) - z‖) ^ (2 * α) ≤ (b - a) ^ (1 - 2 * α) := by
    calc (b - a) / (‖z - a‖ + ‖(b : ℂ) - z‖) ^ (2 * α)
        ≤ (b - a) / (b - a) ^ (2 * α) :=
          div_le_div_of_nonneg_left hba.le (Real.rpow_pos_of_pos hba _) hpow_tri
      _ = (b - a) ^ (1 - 2 * α) := by rw [Real.rpow_sub hba, Real.rpow_one]
  have hp_sub : ‖z - a‖ ^ α / ‖z - a‖ = ‖z - a‖ ^ (α - 1) := by
    rw [Real.rpow_sub hp, Real.rpow_one]
  have hq_sub : ‖(b : ℂ) - z‖ ^ α / ‖(b : ℂ) - z‖ = ‖(b : ℂ) - z‖ ^ (α - 1) := by
    rw [Real.rpow_sub hq, Real.rpow_one]
  calc L * (‖z - a‖ ^ α * ‖(b : ℂ) - z‖ ^ α / (‖z - a‖ + ‖(b : ℂ) - z‖) ^ (2 * α)) *
          (b - a) / (‖z - a‖ * ‖(b : ℂ) - z‖)
      = L * ((b - a) / (‖z - a‖ + ‖(b : ℂ) - z‖) ^ (2 * α)) *
          (‖z - a‖ ^ α / ‖z - a‖) * (‖(b : ℂ) - z‖ ^ α / ‖(b : ℂ) - z‖) := by ring
    _ ≤ L * (b - a) ^ (1 - 2 * α) * ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1) := by
        rw [hp_sub, hq_sub]
        have h1 : 0 ≤ ‖z - a‖ ^ (α - 1) := Real.rpow_nonneg hp.le _
        have h2 : 0 ≤ ‖(b : ℂ) - z‖ ^ (α - 1) := Real.rpow_nonneg hq.le _
        gcongr

/-- Pointwise product closure of `IsMemLAlpha` (using $r^\alpha / (1 + r)^{2\alpha} \le 1$
for $r \ge 0$). -/
theorem IsMemLAlpha.mul {a b α d : ℝ} {f g : ℂ → ℂ}
    (hf : IsMemLAlpha a b α d f) (hg : IsMemLAlpha a b α d g) :
    IsMemLAlpha a b α d (fun z ↦ f z * g z) := by
  obtain ⟨L₁, hL₁0, hL₁⟩ := hf.exists_nonneg_bound
  obtain ⟨L₂, hL₂0, hL₂⟩ := hg.exists_nonneg_bound
  refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1.mul hg.2.2.2.2.1, L₁ * L₂,
    fun z hz ↦ ?_⟩
  set r : ℝ := ‖(z - a) / ((b : ℂ) - z)‖
  have hr : 0 ≤ r := norm_nonneg _
  have hden : 0 < (1 + r) ^ (2 * α) := Real.rpow_pos_of_pos (by linarith) _
  have hfac : r ^ α / (1 + r) ^ (2 * α) ≤ 1 := by
    rw [div_le_one hden, Real.rpow_mul (by linarith), Real.rpow_two]
    exact Real.rpow_le_rpow hr (by nlinarith) hf.1.le
  rw [norm_mul]
  have hmul := mul_le_mul (hL₁ z hz) (hL₂ z hz) (norm_nonneg _)
    (div_nonneg (mul_nonneg hL₁0 (Real.rpow_nonneg hr _)) hden.le)
  refine hmul.trans ?_
  have h1 : 0 ≤ L₁ * L₂ * (r ^ α / (1 + r) ^ (2 * α)) :=
    mul_nonneg (mul_nonneg hL₁0 hL₂0) (div_nonneg (Real.rpow_nonneg hr _) hden.le)
  calc L₁ * r ^ α / (1 + r) ^ (2 * α) * (L₂ * r ^ α / (1 + r) ^ (2 * α))
      = (L₁ * L₂ * (r ^ α / (1 + r) ^ (2 * α))) * (r ^ α / (1 + r) ^ (2 * α)) := by ring
    _ ≤ (L₁ * L₂ * (r ^ α / (1 + r) ^ (2 * α))) * 1 := mul_le_mul_of_nonneg_left hfac h1
    _ = L₁ * L₂ * r ^ α / (1 + r) ^ (2 * α) := by ring

/-! ### 2. Sinc $\ell^2$-Frame Bound, Complex Basis, and Kernel Product Regularity -/

private lemma sum_inv_sq_le_two (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  suffices h : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · exact (h K hK).trans (sub_le_self 2 (by positivity))
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        rw [div_sub_div _ _ hm_pos.ne' hm1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith [ih hm]

private lemma sq_abs_basis_le_inv_four_sq {h x : ℝ} (hh : 0 < h) {j : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hdist : (k : ℝ) * h ≤ |x - (j : ℝ) * h|) :
    |Sinc.basis j h x| ^ 2 ≤ (1 / 4 : ℝ) * (1 / (k : ℝ) ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hu : Real.pi * (k : ℝ) ≤ |Real.pi * (x - (j : ℝ) * h) / h| := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hh, le_div_iff₀ hh]
    calc Real.pi * (k : ℝ) * h = Real.pi * ((k : ℝ) * h) := by ring
      _ ≤ Real.pi * |x - (j : ℝ) * h| := mul_le_mul_of_nonneg_left hdist Real.pi_pos.le
  have hpi2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hu_pos : 0 < |Real.pi * (x - (j : ℝ) * h) / h| := (mul_pos Real.pi_pos hk_pos).trans_le hu
  have hne : Real.pi * (x - (j : ℝ) * h) / h ≠ 0 := abs_pos.mp hu_pos
  have habs : |Sinc.basis j h x| ≤ 1 / (2 * (k : ℝ)) := by
    rw [Sinc.basis_def, Real.sinc_of_ne_zero hne, abs_div]
    calc |Real.sin (Real.pi * (x - (j : ℝ) * h) / h)| / |Real.pi * (x - (j : ℝ) * h) / h|
        ≤ 1 / |Real.pi * (x - (j : ℝ) * h) / h| :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hu_pos.le
      _ ≤ 1 / (Real.pi * (k : ℝ)) := div_le_div_of_nonneg_left zero_le_one (by positivity) hu
      _ ≤ 1 / (2 * (k : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  calc |Sinc.basis j h x| ^ 2 ≤ (1 / (2 * (k : ℝ))) ^ 2 := by
        nlinarith [abs_nonneg (Sinc.basis j h x)]
    _ = (1 / 4 : ℝ) * (1 / (k : ℝ) ^ 2) := by ring

/-- Uniform $\ell^2$-frame bound $\sum_{j \in S} |S(j, h)(x)|^2 \le 5$ for every finite index set
`S : Finset ℤ`, mesh size `h > 0`, and real point `x : ℝ`. -/
theorem sum_sq_sinc_basis_le {h : ℝ} (hh : 0 < h) (x : ℝ) (S : Finset ℤ) :
    ∑ j ∈ S, |Sinc.basis j h x| ^ 2 ≤ 5 := by
  set m : ℤ := ⌊x / h⌋
  set K : ℕ := S.sup (fun j ↦ (j - m).natAbs) + 2
  have hsub : S ⊆ Finset.Icc (m - K) (m + K + 1) := fun j hj ↦ by
    have hle : (j - m).natAbs ≤ S.sup (fun i ↦ (i - m).natAbs) :=
      Finset.le_sup (f := fun i ↦ (i - m).natAbs) hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS_le : ∑ j ∈ S, |Sinc.basis j h x| ^ 2 ≤
      ∑ j ∈ Finset.Icc (m - K) (m + K + 1), |Sinc.basis j h x| ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hpart : Finset.Icc (m - K) (m + K + 1) =
      Finset.Icc (m - K) (m - 1) ∪ (Finset.Icc m (m + 1) ∪ Finset.Icc (m + 2) (m + K + 1)) := by
    ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hd1 : Disjoint (Finset.Icc (m - K) (m - 1))
      (Finset.Icc m (m + 1) ∪ Finset.Icc (m + 2) (m + K + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_union, Finset.mem_Icc] at hj1 hj2; omega
  have hd2 : Disjoint (Finset.Icc m (m + 1)) (Finset.Icc (m + 2) (m + K + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
  have hleft : ∑ j ∈ Finset.Icc (m - K) (m - 1), |Sinc.basis j h x| ^ 2 ≤ 1 / 2 := by
    have hbij : ∑ j ∈ Finset.Icc (m - K) (m - 1), |Sinc.basis j h x| ^ 2 =
        ∑ k ∈ Finset.Icc 1 K, |Sinc.basis (m - k) h x| ^ 2 := by
      refine Finset.sum_bij (fun j _ ↦ (m - j).toNat) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        refine ⟨m - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj
        have : m - ((m - j).toNat : ℤ) = j := by omega
        rw [this]
    rw [hbij]
    calc ∑ k ∈ Finset.Icc 1 K, |Sinc.basis (m - k) h x| ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 K, (1 / 4 : ℝ) * (1 / (k : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          refine sq_abs_basis_le_inv_four_sq hh hk1 ?_
          have hm_le : (m : ℝ) ≤ x / h := Int.floor_le (x / h)
          have h1 : (k : ℝ) * h ≤ x - ((m - (k : ℤ) : ℤ) : ℝ) * h := by
            push_cast; have := (le_div_iff₀ hh).mp hm_le; nlinarith
          exact h1.trans (le_abs_self _)
      _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (1 / 4 : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two K) (by norm_num)
      _ = 1 / 2 := by norm_num
  have hmid : ∑ j ∈ Finset.Icc m (m + 1), |Sinc.basis j h x| ^ 2 ≤ 2 := by
    have h1 : ∑ j ∈ Finset.Icc m (m + 1), |Sinc.basis j h x| ^ 2 ≤
        ∑ _j ∈ Finset.Icc m (m + 1), (1 : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ pow_le_one₀ (abs_nonneg _) (Sinc.abs_basis_le_one j h x)
    have hcard : (Finset.Icc m (m + 1)).card = 2 := by rw [Int.card_Icc]; omega
    exact h1.trans (by simp [hcard])
  have hright : ∑ j ∈ Finset.Icc (m + 2) (m + K + 1), |Sinc.basis j h x| ^ 2 ≤ 1 / 2 := by
    have hbij : ∑ j ∈ Finset.Icc (m + 2) (m + K + 1), |Sinc.basis j h x| ^ 2 =
        ∑ k ∈ Finset.Icc 1 K, |Sinc.basis (m + 1 + k) h x| ^ 2 := by
      refine Finset.sum_bij (fun j _ ↦ (j - m - 1).toNat) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        refine ⟨m + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj
        have : m + 1 + ((j - m - 1).toNat : ℤ) = j := by omega
        rw [this]
    rw [hbij]
    calc ∑ k ∈ Finset.Icc 1 K, |Sinc.basis (m + 1 + k) h x| ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 K, (1 / 4 : ℝ) * (1 / (k : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          refine sq_abs_basis_le_inv_four_sq hh hk1 ?_
          have hm_lt : x / h < (m : ℝ) + 1 := Int.lt_floor_add_one (x / h)
          have h1 : (k : ℝ) * h ≤ ((m + 1 + (k : ℤ) : ℤ) : ℝ) * h - x := by
            push_cast; have := (div_lt_iff₀ hh).mp hm_lt; nlinarith
          exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (1 / 4 : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two K) (by norm_num)
      _ = 1 / 2 := by norm_num
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2] at hS_le
  linarith

/-- Complex analytic extension of the Shamloo et al. basis functions to `Sinc.seDomain a b d`. -/
noncomputable def shamlooComplexBasis (a b : ℝ) (N : ℕ) (h : ℝ)
    (j : Finset.Icc (-(N : ℤ)) N) (z : ℂ) : ℂ :=
  if (j : ℤ) = -(N : ℤ) then Sinc.complexEndptWeightLeft a b z
  else if (j : ℤ) = (N : ℤ) then Sinc.complexEndptWeightRight a b z
  else Sinc.complexBasis (j : ℤ) h (Sinc.seComplexInv a b z)

/-- Definitional expansion of `shamlooComplexBasis`. -/
theorem shamlooComplexBasis_def (a b : ℝ) (N : ℕ) (h : ℝ) (j : Finset.Icc (-(N : ℤ)) N) (z : ℂ) :
    shamlooComplexBasis a b N h j z =
      if (j : ℤ) = -(N : ℤ) then Sinc.complexEndptWeightLeft a b z
      else if (j : ℤ) = (N : ℤ) then Sinc.complexEndptWeightRight a b z
      else Sinc.complexBasis (j : ℤ) h (Sinc.seComplexInv a b z) := by rfl

/-- Pointwise $\ell^2$-bound $\|u_N^{\mathrm{SE}}(t)\| \le \sqrt{7}\,\|\mathbf{d}\|_2$ on
`[a, b]` for $N \ge 1$. -/
theorem shamloo_norm_approx_le_sqrt7 {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {h : ℝ} (hh : 0 < h) (d : Finset.Icc (-(N : ℤ)) N → ℂ) (t : Set.Icc a b) :
    ‖shamlooSEApprox hab N hh d t‖ ≤ Real.sqrt 7 * ‖WithLp.toLp 2 d‖ := by
  rw [shamlooSEApprox_apply]
  have hcs : ‖∑ j : Finset.Icc (-(N : ℤ)) N, d j * shamlooBasis hab N hh j t‖ ≤
      Real.sqrt (∑ j : Finset.Icc (-(N : ℤ)) N, ‖d j‖ ^ 2) *
        Real.sqrt (∑ j : Finset.Icc (-(N : ℤ)) N, ‖shamlooBasis hab N hh j t‖ ^ 2) := by
    calc ‖∑ j, d j * shamlooBasis hab N hh j t‖
        ≤ ∑ j, ‖d j‖ * ‖shamlooBasis hab N hh j t‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
      _ ≤ Real.sqrt (∑ j, ‖d j‖ ^ 2) * Real.sqrt (∑ j, ‖shamlooBasis hab N hh j t‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hnorm_d : Real.sqrt (∑ j : Finset.Icc (-(N : ℤ)) N, ‖d j‖ ^ 2) = ‖WithLp.toLp 2 d‖ := by
    rw [EuclideanSpace.norm_eq]
  have hbasis_sq : ∑ j : Finset.Icc (-(N : ℤ)) N, ‖shamlooBasis hab N hh j t‖ ^ 2 ≤ 7 := by
    rw [sum_Icc_split_endpoints hN]
    have hL : ‖shamlooBasis hab N hh ⟨-(N : ℤ), by simp⟩ t‖ ^ 2 ≤ 1 := by
      rw [shamlooBasis_def]; simp only [↓reduceIte, omegaLeftIcc_apply, Complex.norm_real,
        Real.norm_eq_abs]
      have hmem := Sinc.endptWeightLeft_mem_Icc hab t.2
      rw [Sinc.endptWeightLeft_def] at hmem
      rw [abs_of_nonneg hmem.1]; nlinarith [hmem.1, hmem.2]
    have hR : ‖shamlooBasis hab N hh ⟨(N : ℤ), by simp⟩ t‖ ^ 2 ≤ 1 := by
      have hne : (N : ℤ) ≠ -(N : ℤ) := by omega
      rw [shamlooBasis_def]; simp only [hne, ↓reduceIte, omegaRightIcc_apply, Complex.norm_real,
        Real.norm_eq_abs]
      have hmem := Sinc.endptWeightRight_mem_Icc hab t.2
      rw [Sinc.endptWeightRight_def] at hmem
      rw [abs_of_nonneg hmem.1]; nlinarith [hmem.1, hmem.2]
    have hmid : ∑ j ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).attach,
        ‖shamlooBasis hab N hh ⟨j.1, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
          by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩ t‖ ^ 2 ≤ 5 := by
      rcases eq_or_lt_of_le t.2.1 with hta | hta
      · have hsub : t = ⟨a, le_rfl, hab.le⟩ := Subtype.ext hta.symm
        rw [hsub]
        have h0 : ∀ j : {x // x ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)},
            ‖shamlooBasis hab N hh ⟨j.1, Finset.mem_Icc.mpr
              ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
                by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩ ⟨a, le_rfl, hab.le⟩‖ ^ 2 = 0 := by
          intro j; rw [shamlooBasis_apply_left]
          have hj := Finset.mem_Icc.mp j.2
          have hne : (j.1 : ℤ) ≠ -(N : ℤ) := by omega
          simp [hne]
        rw [Finset.sum_eq_zero fun j _ ↦ h0 j]; norm_num
      rcases eq_or_lt_of_le t.2.2 with htb | htb
      · have hsub : t = ⟨b, hab.le, le_rfl⟩ := Subtype.ext htb
        rw [hsub]
        have h0 : ∀ j : {x // x ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)},
            ‖shamlooBasis hab N hh ⟨j.1, Finset.mem_Icc.mpr
              ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
                by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩ ⟨b, hab.le, le_rfl⟩‖ ^ 2 = 0 := by
          intro j; rw [shamlooBasis_apply_right hab hN]
          have hj := Finset.mem_Icc.mp j.2
          have hne : (j.1 : ℤ) ≠ (N : ℤ) := by omega
          simp [hne]
        rw [Finset.sum_eq_zero fun j _ ↦ h0 j]; norm_num
      have hterm : ∑ j ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).attach,
          ‖shamlooBasis hab N hh ⟨j.1, Finset.mem_Icc.mpr
            ⟨by linarith [(Finset.mem_Icc.mp j.2).1],
              by linarith [(Finset.mem_Icc.mp j.2).2]⟩⟩ t‖ ^ 2 =
          ∑ j ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
            |Sinc.basis j h (Sinc.seInv a b t.1)| ^ 2 := by
        rw [← Finset.sum_attach (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hteq : t = ⟨t.1, hta.le, htb.le⟩ := Subtype.ext rfl
        rw [hteq, shamlooBasis_apply_Ioo hab N hh _ ⟨hta, htb⟩]
        have hj := Finset.mem_Icc.mp j.2
        have hneL : (j.1 : ℤ) ≠ -(N : ℤ) := by omega
        have hneR : (j.1 : ℤ) ≠ (N : ℤ) := by omega
        simp [hneL, hneR, Complex.norm_real]
      rw [hterm]; exact sum_sq_sinc_basis_le hh (Sinc.seInv a b t.1) _
    linarith
  rw [hnorm_d] at hcs
  calc ‖∑ j, d j * shamlooBasis hab N hh j t‖
      ≤ ‖WithLp.toLp 2 d‖ * Real.sqrt (∑ j, ‖shamlooBasis hab N hh j t‖ ^ 2) := hcs
    _ ≤ ‖WithLp.toLp 2 d‖ * Real.sqrt 7 :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbasis_sq) (norm_nonneg _)
    _ = Real.sqrt 7 * ‖WithLp.toLp 2 d‖ := mul_comm _ _

/-- Holomorphy and endpoint-$r$-power bound for `z ↦ k (t : ℂ) z * uℂ z` deduced from the Shamloo
et al. endpoint-weighted kernel assumptions and `uℂ ∈ IsMemLAlpha`. -/
theorem shamloo_kernel_mul_u_rpow {a b α d L₁ L_u : ℝ} (hab : a < b) (hα : 0 < α)
    (hd0 : 0 < d) (hdπ : d ≤ Real.pi / 2) (hL₁0 : 0 ≤ L₁) (hLu0 : 0 ≤ L_u)
    {k : ℂ → ℂ → ℂ} {uℂ : ℂ → ℂ} (hu_diff : DifferentiableOn ℂ uℂ (Sinc.seDomain a b d))
    (hu_bd : ∀ z ∈ Sinc.seDomain a b d,
      ‖uℂ z‖ ≤ L_u * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
        (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α))
    (hkL : ∀ t ∈ Set.Icc a b,
      DifferentiableOn ℂ (fun z ↦ k (t : ℂ) z * Sinc.complexEndptWeightLeft a b z *
        ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
      ∀ z ∈ Sinc.seDomain a b d,
        ‖k (t : ℂ) z * Sinc.complexEndptWeightLeft a b z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
        L₁ * ‖(z - a) / ((b : ℂ) - z)‖ ^ α / (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α))
    (hkR : ∀ t ∈ Set.Icc a b,
      DifferentiableOn ℂ (fun z ↦ k (t : ℂ) z * Sinc.complexEndptWeightRight a b z *
        ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))) (Sinc.seDomain a b d) ∧
      ∀ z ∈ Sinc.seDomain a b d,
        ‖k (t : ℂ) z * Sinc.complexEndptWeightRight a b z *
          ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))‖ ≤
        L₁ * ‖(z - a) / ((b : ℂ) - z)‖ ^ α / (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    DifferentiableOn ℂ (fun z ↦ k (t : ℂ) z * uℂ z) (Sinc.seDomain a b d) ∧
    ∀ z ∈ Sinc.seDomain a b d,
      ‖k (t : ℂ) z * uℂ z‖ ≤
        (2 * L₁ * L_u * (b - a) ^ (1 - 2 * α)) *
          ‖z - a‖ ^ (α - 1) * ‖(b : ℂ) - z‖ ^ (α - 1) := by
  have hdπ' : d < Real.pi := by linarith [Real.pi_pos]
  let f : ℂ → ℂ := fun z ↦ k (t : ℂ) z * ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a))
  have hf_eq : ∀ z : ℂ, f z =
      k (t : ℂ) z * Sinc.complexEndptWeightLeft a b z *
        ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a)) +
      k (t : ℂ) z * Sinc.complexEndptWeightRight a b z *
        ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a)) := fun z ↦ by
    have hsum := Sinc.complexEndptWeightLeft_add_right hab z
    dsimp [f]
    linear_combination -k (t : ℂ) z * ((z - a) * ((b : ℂ) - z) / ((b : ℂ) - a)) * hsum
  have hf_diff : DifferentiableOn ℂ f (Sinc.seDomain a b d) :=
    ((hkL t ht).1.add (hkR t ht).1).congr fun z _ ↦ hf_eq z
  have hf_bd : ∀ z ∈ Sinc.seDomain a b d,
      ‖f z‖ ≤ (2 * L₁) * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
        (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α) := fun z hz ↦ by
    rw [hf_eq z]
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add ((hkL t ht).2 z hz) ((hkR t ht).2 z hz)).trans_eq (by ring)
  have hfu_bd : ∀ z ∈ Sinc.seDomain a b d,
      ‖f z * uℂ z‖ ≤ (2 * L₁ * L_u) * ‖(z - a) / ((b : ℂ) - z)‖ ^ α /
        (1 + ‖(z - a) / ((b : ℂ) - z)‖) ^ (2 * α) := fun z hz ↦ by
    set r : ℝ := ‖(z - a) / ((b : ℂ) - z)‖
    have hr : 0 ≤ r := norm_nonneg _
    have hden : 0 < (1 + r) ^ (2 * α) := Real.rpow_pos_of_pos (by linarith) _
    have hfac : r ^ α / (1 + r) ^ (2 * α) ≤ 1 := by
      rw [div_le_one hden, Real.rpow_mul (by linarith), Real.rpow_two]
      exact Real.rpow_le_rpow hr (by nlinarith) hα.le
    rw [norm_mul]
    have hm := mul_le_mul (hf_bd z hz) (hu_bd z hz) (norm_nonneg _)
      (div_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr _)) hden.le)
    refine hm.trans ?_
    have hnn : 0 ≤ 2 * L₁ * L_u * (r ^ α / (1 + r) ^ (2 * α)) :=
      mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg hr _) hden.le)
    calc (2 * L₁) * r ^ α / (1 + r) ^ (2 * α) * (L_u * r ^ α / (1 + r) ^ (2 * α))
        = (2 * L₁ * L_u * (r ^ α / (1 + r) ^ (2 * α))) * (r ^ α / (1 + r) ^ (2 * α)) := by ring
      _ ≤ (2 * L₁ * L_u * (r ^ α / (1 + r) ^ (2 * α))) * 1 := mul_le_mul_of_nonneg_left hfac hnn
      _ = 2 * L₁ * L_u * r ^ α / (1 + r) ^ (2 * α) := by ring
  have hcancel : ∀ z ∈ Sinc.seDomain a b d,
      (f z * uℂ z) * ((b : ℂ) - a) / ((z - a) * ((b : ℂ) - z)) = k (t : ℂ) z * uℂ z :=
    fun z hz ↦ by
      have hmem := (Sinc.mem_seDomain_iff hab hd0 hdπ').mp hz
      have hba : ((b : ℂ) - a) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hab).ne'
      have hza : z - a ≠ 0 := sub_ne_zero.mpr hmem.1
      have hbz : (b : ℂ) - z ≠ 0 := sub_ne_zero.mpr hmem.2.1.symm
      dsimp [f]; field_simp [hba, hza, hbz]
  constructor
  · have hq_diff : DifferentiableOn ℂ
        (fun z ↦ (f z * uℂ z) * ((b : ℂ) - a) / ((z - a) * ((b : ℂ) - z)))
        (Sinc.seDomain a b d) := by
      refine ((hf_diff.mul hu_diff).mul (differentiableOn_const _)).div
        ((by fun_prop : Differentiable ℂ fun z : ℂ ↦ (z - a) * ((b : ℂ) - z)).differentiableOn)
        fun z hz ↦ ?_
      have hmem := (Sinc.mem_seDomain_iff hab hd0 hdπ').mp hz
      exact mul_ne_zero (sub_ne_zero.mpr hmem.1) (sub_ne_zero.mpr hmem.2.1.symm)
    exact hq_diff.congr fun z hz ↦ (hcancel z hz).symm
  · intro z hz
    rw [← hcancel z hz]
    exact IsMemLAlpha.endpoint_rpow_bound hab hα (by positivity) hd0 hdπ' hfu_bd hz

end Papers.arxiv_2503_11569
