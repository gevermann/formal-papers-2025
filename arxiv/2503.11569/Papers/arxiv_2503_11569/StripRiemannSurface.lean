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

public import PaperLib.NumericalAnalysis.Approximation.Sinc.DoubleExpTransform
public import Papers.arxiv_2503_11569.StripClosure

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Double-Exponential Riemann Surface Spaces, Projection, and Endpoint Regularity

This module equips `StripClosure d` with the DE projection `deProj a b d : StripClosure d → ℂ`,
the real-interval embedding `deRealEmbed a b d hab hd0 : Set.Icc a b → StripClosure d`, the
continuous linear restriction `restrictDEIccCLM` and its injectivity by the identity theorem,
and the Riemann-surface function spaces `IsMemDEMAlpha`, `IsUniformDEKernelHC`, and
`IsUniformLeftDEMAlpha`.

## Main definitions and results

* `Papers.arxiv_2503_11569.deProj`, `Papers.arxiv_2503_11569.continuous_deProj`,
  `Papers.arxiv_2503_11569.isMemStripHC_deProj`.
* `Papers.arxiv_2503_11569.deRealEmbed`, `Papers.arxiv_2503_11569.deRealProj`,
  `Papers.arxiv_2503_11569.restrictStripToIcc`,
  `Papers.arxiv_2503_11569.restrictDEIccCLM`,
  `Papers.arxiv_2503_11569.restrictDEIccCLM_injective`.
* `Papers.arxiv_2503_11569.IsMemDEMAlpha`, `Papers.arxiv_2503_11569.StripHCSpace.MemDEMAlpha`,
  `Papers.arxiv_2503_11569.IsUniformDEKernelHC`,
  `Papers.arxiv_2503_11569.IsUniformLeftDEMAlpha`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Section 2.1, Definition 2 (`\MC_\alpha(\domD)`, lines 417–444) for $\domD =
  \psi^{\mathrm{DE}}(\mathscr{D}_d)$.
* Section 4.2 (`\label{thm:DE-Sinc-collocation}`, lines 1079–1102) uniform kernel hypotheses.
-/

public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2503_11569

/-- Projection from the two-point strip compactification `StripClosure d` to `ℂ`: sends `left ↦ a`,
`right ↦ b`, and `pt ζ ↦ Sinc.deTransform a b ζ`. -/
noncomputable def deProj (a b d : ℝ) : StripClosure d → ℂ
  | .left => (a : ℂ)
  | .right => (b : ℂ)
  | .pt ζ => Sinc.deTransform a b ζ.1

@[simp] theorem deProj_left (a b d : ℝ) : deProj a b d .left = (a : ℂ) := by
  unfold deProj; rfl
@[simp] theorem deProj_right (a b d : ℝ) : deProj a b d .right = (b : ℂ) := by
  unfold deProj; rfl
@[simp] theorem deProj_pt (a b d : ℝ) (ζ : Quadrature.closedStrip d) :
    deProj a b d (.pt ζ) = Sinc.deTransform a b ζ.1 := by
  unfold deProj; rfl

private lemma abs_le_abs_sinh_proj (u : ℝ) : |u| ≤ |Real.sinh u| := by
  have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht ↦ by
    have hd : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ Real.sinh r - r) (Real.cosh x - 1) x := fun x ↦
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      fun x _ ↦ by rw [(hd x).deriv]; linarith [Real.one_le_cosh x]
    simpa using hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]; exact hpos u h
  · have := hpos (-u) (neg_nonneg.mpr h)
    rw [Real.sinh_neg] at this
    rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]; linarith

/-- Continuity of `deProj a b d : StripClosure d → ℂ` for `a < b` and `0 < d < π / 2`. -/
theorem continuous_deProj {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    Continuous (deProj a b d) := by
  rw [continuous_stripClosure_iff]
  obtain ⟨C_d, hCd, hdec⟩ := Sinc.exists_deTransform_strip_decay hd0 hdπ
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hc_pos : 0 < Real.pi * Real.cos d := mul_pos Real.pi_pos hcos_d
  refine ⟨?_, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · exact (Sinc.continuousOn_deTransform_closedStrip a b hd0 hdπ).comp_continuous
      continuous_subtype_val fun ζ ↦ ζ.2
  · let B : ℝ := C_d * (b - a)
    have hB : 0 < B := mul_pos hCd hba
    let R : ℝ := max 0 (-Real.log (ε / (2 * B)) / (Real.pi * Real.cos d))
    refine ⟨R, fun ζ hζ ↦ ?_⟩
    have hre0 : ζ.1.re ≤ 0 :=
      hζ.trans (by
        dsimp [R]; linarith [le_max_left 0 (-Real.log (ε / (2 * B)) / (Real.pi * Real.cos d))])
    have h1 := (hdec hab ζ.2).2.2.1 hre0
    have habs : -ζ.1.re ≤ |Real.sinh ζ.1.re| := by
      simpa [abs_of_nonpos hre0] using abs_le_abs_sinh_proj ζ.1.re
    have hlog : -Real.pi * Real.cos d * |Real.sinh ζ.1.re| ≤ Real.log (ε / (2 * B)) := by
      have hR := (le_max_right 0 (-Real.log (ε / (2 * B)) / (Real.pi * Real.cos d))).trans
        (by linarith [hζ] : max 0 (-Real.log (ε / (2 * B)) / (Real.pi * Real.cos d)) ≤ -ζ.1.re)
      have hmul : -Real.log (ε / (2 * B)) ≤ Real.pi * Real.cos d * (-ζ.1.re) :=
        (div_le_iff₀ hc_pos).mp hR |>.trans_eq (mul_comm _ _)
      nlinarith
    have hexp : Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.1.re|) ≤ ε / (2 * B) :=
      (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (div_pos hε (by positivity)))
    calc ‖Sinc.deTransform a b ζ.1 - a‖
        ≤ B * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.1.re|) := h1
      _ ≤ B * (ε / (2 * B)) := mul_le_mul_of_nonneg_left hexp hB.le
      _ = ε / 2 := by field_simp [hB.ne']
      _ < ε := half_lt_self hε
  · let B : ℝ := C_d * (b - a)
    have hB : 0 < B := mul_pos hCd hba
    let R : ℝ := max 0 (-Real.log (ε / (2 * B)) / (Real.pi * Real.cos d))
    refine ⟨R, fun ζ hζ ↦ ?_⟩
    have hre0 : 0 ≤ ζ.1.re :=
      (le_max_left 0 (-Real.log (ε / (2 * B)) / (Real.pi * Real.cos d))).trans hζ
    have h1 := (hdec hab ζ.2).2.2.2.1 hre0
    have habs : ζ.1.re ≤ |Real.sinh ζ.1.re| := by
      simpa [abs_of_nonneg hre0] using abs_le_abs_sinh_proj ζ.1.re
    have hlog : -Real.pi * Real.cos d * |Real.sinh ζ.1.re| ≤ Real.log (ε / (2 * B)) := by
      have hR := (le_max_right 0 (-Real.log (ε / (2 * B)) / (Real.pi * Real.cos d))).trans hζ
      have hmul : -Real.log (ε / (2 * B)) ≤ Real.pi * Real.cos d * ζ.1.re :=
        (div_le_iff₀ hc_pos).mp hR |>.trans_eq (mul_comm _ _)
      nlinarith
    have hexp : Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.1.re|) ≤ ε / (2 * B) :=
      (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (div_pos hε (by positivity)))
    rw [stripPt_eq, deProj_pt, deProj_right, norm_sub_rev]
    calc ‖(b : ℂ) - Sinc.deTransform a b ζ.1‖
        ≤ B * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.1.re|) := h1
      _ ≤ B * (ε / (2 * B)) := mul_le_mul_of_nonneg_left hexp hB.le
      _ = ε / 2 := by field_simp [hB.ne']
      _ < ε := half_lt_self hε

theorem isMemStripHC_deProj {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    IsMemStripHC d (deProj a b d) := by
  refine IsMemStripHC.mk ?_ (continuous_deProj hab hd0 hdπ)
  refine (Sinc.differentiableOn_deTransform a b hd0 hdπ).congr ?_
  intro ζ hζ
  exact stripEval_of_mem _ (Quadrature.openStrip_subset_closedStrip d hζ)

/-- Embedding of `Set.Icc a b` into `StripClosure d` (`a ↦ left`, `b ↦ right`, `t ∈ (a, b) ↦
pt (deInv a b t)`). -/
noncomputable def deRealEmbed (a b d : ℝ) (_hab : a < b) (hd0 : 0 ≤ d)
    (t : Set.Icc a b) : StripClosure d := by
  classical exact if (t : ℝ) = a then .left else if (t : ℝ) = b then .right else
    StripClosure.pt ⟨(Sinc.deInv a b (t : ℝ) : ℂ), by
      simpa [Quadrature.mem_closedStrip_iff] using hd0⟩

theorem deRealEmbed_left (a b d : ℝ) (hab : a < b) (hd0 : 0 ≤ d) :
    deRealEmbed a b d hab hd0 ⟨a, le_rfl, hab.le⟩ = .left := by
  unfold deRealEmbed; simp

theorem deRealEmbed_right (a b d : ℝ) (hab : a < b) (hd0 : 0 ≤ d) :
    deRealEmbed a b d hab hd0 ⟨b, hab.le, le_rfl⟩ = .right := by
  unfold deRealEmbed; simp [hab.ne']

theorem deRealEmbed_Ioo (a b d : ℝ) (hab : a < b) (hd0 : 0 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Ioo a b) :
    deRealEmbed a b d hab hd0 ⟨t, ht.1.le, ht.2.le⟩ =
      .pt ⟨(Sinc.deInv a b t : ℂ), by simpa [Quadrature.mem_closedStrip_iff] using hd0⟩ := by
  unfold deRealEmbed; simp [ht.1.ne', ht.2.ne]

@[simp] theorem deProj_deRealEmbed (a b d : ℝ) (hab : a < b) (hd0 : 0 ≤ d)
    (t : Set.Icc a b) : deProj a b d (deRealEmbed a b d hab hd0 t) = (t : ℂ) := by
  rcases eq_or_lt_of_le t.2.1 with hta | hta
  · have : t = ⟨a, le_rfl, hab.le⟩ := Subtype.ext hta.symm
    rw [this, deRealEmbed_left, deProj_left]
  · rcases eq_or_lt_of_le t.2.2 with htb | htb
    · have : t = ⟨b, hab.le, le_rfl⟩ := Subtype.ext htb
      rw [this, deRealEmbed_right, deProj_right]
    · have : t = ⟨t.1, hta.le, htb.le⟩ := Subtype.ext rfl
      rw [this, deRealEmbed_Ioo a b d hab hd0 ⟨hta, htb⟩, deProj_pt,
        Sinc.deTransform_ofReal, Sinc.deReal_deInv hab ⟨hta, htb⟩]

/-- Continuity of `deRealEmbed a b d hab hd0 : Set.Icc a b → StripClosure d`. -/
theorem continuous_deRealEmbed {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d) :
    Continuous (deRealEmbed a b d hab hd0) := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  let M : ℝ := 2 * (1 + |d|)
  have hM : 0 < M := by dsimp [M]; positivity
  rcases eq_or_lt_of_le t₀.2.1 with hta | hta
  · have ht0_eq : t₀ = ⟨a, le_rfl, hab.le⟩ := Subtype.ext hta.symm
    subst ht0_eq
    let R : ℝ := max 0 (-Real.log (ε / (2 * M)))
    have htend : ∀ᶠ t in 𝓝[>] a, Sinc.deInv a b t ≤ -R :=
      (Sinc.tendsto_deInv_nhdsGT hab).eventually (eventually_le_atBot (-R))
    rw [eventually_nhdsWithin_iff] at htend
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp htend
    refine ⟨min δ (b - a), lt_min hδ (sub_pos.mpr hab), fun t ht ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at ht
    rcases eq_or_lt_of_le t.2.1 with hta' | hta'
    · have : t = ⟨a, le_rfl, hab.le⟩ := Subtype.ext hta'.symm
      rw [this, deRealEmbed_left]; simpa using hε
    · have htb' : (t : ℝ) < b := by linarith [(abs_lt.mp (ht.trans_le (min_le_right _ _))).2]
      have hx : Sinc.deInv a b (t : ℝ) ≤ -R :=
        hball (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _)) hta'
      have hx0 : Sinc.deInv a b (t : ℝ) ≤ 0 :=
        hx.trans (by dsimp [R]; linarith [le_max_left 0 (-Real.log (ε / (2 * M)))])
      have hexp : Real.exp (Sinc.deInv a b (t : ℝ)) ≤ ε / (2 * M) := by
        have hlog : Sinc.deInv a b (t : ℝ) ≤ Real.log (ε / (2 * M)) := by
          have := le_max_right (0 : ℝ) (-Real.log (ε / (2 * M)))
          dsimp [R] at hx; linarith
        exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (div_pos hε (by positivity)))
      have heq : t = ⟨t.1, hta'.le, htb'.le⟩ := Subtype.ext rfl
      rw [heq, deRealEmbed_Ioo a b d hab hd0 ⟨hta', htb'⟩, deRealEmbed_left]
      change dist (stripPt d ⟨(Sinc.deInv a b (t : ℝ) : ℂ), _⟩) .left < ε
      refine (dist_stripPt_left_le (by simpa using hx0)).trans_lt ?_
      calc M * Real.exp (Sinc.deInv a b (t : ℝ)) ≤ M * (ε / (2 * M)) :=
            mul_le_mul_of_nonneg_left hexp hM.le
        _ = ε / 2 := by field_simp [hM.ne']
        _ < ε := half_lt_self hε
  · rcases eq_or_lt_of_le t₀.2.2 with htb | htb
    · have ht0_eq : t₀ = ⟨b, hab.le, le_rfl⟩ := Subtype.ext htb
      subst ht0_eq
      let R : ℝ := max 0 (-Real.log (ε / (2 * M)))
      have htend : ∀ᶠ t in 𝓝[<] b, R ≤ Sinc.deInv a b t :=
        (Sinc.tendsto_deInv_nhdsLT hab).eventually (eventually_ge_atTop R)
      rw [eventually_nhdsWithin_iff] at htend
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp htend
      refine ⟨min δ (b - a), lt_min hδ (sub_pos.mpr hab), fun t ht ↦ ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq] at ht
      rcases eq_or_lt_of_le t.2.2 with htb' | htb'
      · have : t = ⟨b, hab.le, le_rfl⟩ := Subtype.ext htb'
        rw [this, deRealEmbed_right]; simpa using hε
      · have hta' : a < (t : ℝ) := by linarith [(abs_lt.mp (ht.trans_le (min_le_right _ _))).1]
        have hx : R ≤ Sinc.deInv a b (t : ℝ) :=
          hball (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _)) htb'
        have hx0 : 0 ≤ Sinc.deInv a b (t : ℝ) :=
          (le_max_left 0 (-Real.log (ε / (2 * M)))).trans hx
        have hexp : Real.exp (-Sinc.deInv a b (t : ℝ)) ≤ ε / (2 * M) := by
          have hlog : -Sinc.deInv a b (t : ℝ) ≤ Real.log (ε / (2 * M)) := by
            have := le_max_right (0 : ℝ) (-Real.log (ε / (2 * M)))
            dsimp [R] at hx; linarith
          exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (div_pos hε (by positivity)))
        have heq : t = ⟨t.1, hta'.le, htb'.le⟩ := Subtype.ext rfl
        rw [heq, deRealEmbed_Ioo a b d hab hd0 ⟨hta', htb'⟩, deRealEmbed_right]
        change dist (stripPt d ⟨(Sinc.deInv a b (t : ℝ) : ℂ), _⟩) .right < ε
        refine (dist_stripPt_right_le (by simpa using hx0)).trans_lt ?_
        calc M * Real.exp (-Sinc.deInv a b (t : ℝ)) ≤ M * (ε / (2 * M)) :=
              mul_le_mul_of_nonneg_left hexp hM.le
          _ = ε / 2 := by field_simp [hM.ne']
          _ < ε := half_lt_self hε
    · have ht0_ioo : (t₀ : ℝ) ∈ Set.Ioo a b := ⟨hta, htb⟩
      have hcont_pt : ContinuousAt (fun x : ℝ ↦
          stripPt d ⟨(Sinc.deInv a b x : ℂ), by simpa [Quadrature.mem_closedStrip_iff] using hd0⟩)
          (t₀ : ℝ) := by
        have hinv : ContinuousAt (Sinc.deInv a b) (t₀ : ℝ) :=
          (Sinc.continuousOn_deInv a b).continuousAt (isOpen_Ioo.mem_nhds ht0_ioo)
        have hstrip : Continuous (fun x : ℝ ↦
            stripPt d ⟨(x : ℂ), by simpa [Quadrature.mem_closedStrip_iff] using hd0⟩) :=
          (continuous_stripPt d).comp (Continuous.subtype_mk Complex.continuous_ofReal _)
        exact hstrip.continuousAt.comp hinv
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont_pt ε hε
      let r : ℝ := min ((t₀ : ℝ) - a) (b - (t₀ : ℝ))
      have hr : 0 < r := lt_min (sub_pos.mpr hta) (sub_pos.mpr htb)
      refine ⟨min δ₁ r, lt_min hδ₁ hr, fun t ht ↦ ?_⟩
      rw [Subtype.dist_eq] at ht
      have ht_ioo : (t : ℝ) ∈ Set.Ioo a b := by
        rw [Real.dist_eq] at ht
        have := abs_lt.mp (ht.trans_le (min_le_right _ _))
        constructor <;> linarith [min_le_left ((t₀ : ℝ) - a) (b - (t₀ : ℝ)),
          min_le_right ((t₀ : ℝ) - a) (b - (t₀ : ℝ))]
      have ht_eq : t = ⟨t.1, ht_ioo.1.le, ht_ioo.2.le⟩ := Subtype.ext rfl
      have ht0_eq : t₀ = ⟨t₀.1, ht0_ioo.1.le, ht0_ioo.2.le⟩ := Subtype.ext rfl
      rw [ht_eq, ht0_eq, deRealEmbed_Ioo a b d hab hd0 ht_ioo,
        deRealEmbed_Ioo a b d hab hd0 ht0_ioo]
      exact hball (ht.trans_le (min_le_left _ _))

/-- Projection of any real `s : ℝ` onto `StripClosure d` via `Set.projIcc a b hab.le s`. -/
noncomputable def deRealProj (a b d : ℝ) (hab : a < b) (hd0 : 0 ≤ d) (s : ℝ) : StripClosure d :=
  deRealEmbed a b d hab hd0 (Set.projIcc a b hab.le s)

theorem continuous_deRealProj {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d) :
    Continuous (deRealProj a b d hab hd0) :=
  (continuous_deRealEmbed hab hd0).comp continuous_projIcc

theorem deRealProj_of_mem_Icc {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d) {s : ℝ}
    (hs : s ∈ Set.Icc a b) :
    deRealProj a b d hab hd0 s = deRealEmbed a b d hab hd0 ⟨s, hs⟩ := by
  unfold deRealProj; rw [Set.projIcc_of_mem hab.le hs]

/-- Continuous restriction of a continuous `F : StripClosure d → ℂ` to `C(Set.Icc a b, ℂ)`. -/
noncomputable def restrictStripToIcc {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d)
    {F : StripClosure d → ℂ} (hF : Continuous F) : C(Set.Icc a b, ℂ) :=
  ⟨fun t ↦ F (deRealEmbed a b d hab hd0 t), hF.comp (continuous_deRealEmbed hab hd0)⟩

@[simp] theorem restrictStripToIcc_apply {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d)
    {F : StripClosure d → ℂ} (hF : Continuous F) (t : Set.Icc a b) :
    restrictStripToIcc hab hd0 hF t = F (deRealEmbed a b d hab hd0 t) := by
  unfold restrictStripToIcc; rfl

/-- Continuous linear restriction `StripHCSpace d →L[ℂ] C(Set.Icc a b, ℂ)`. -/
noncomputable def restrictDEIccCLM {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d) :
    StripHCSpace d →L[ℂ] C(Set.Icc a b, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun t ↦ (u : StripClosure d →ᵇ ℂ) (deRealEmbed a b d hab hd0 t),
        (u : StripClosure d →ᵇ ℂ).continuous.comp (continuous_deRealEmbed hab hd0)⟩
      map_add' := fun _ _ ↦ by ext _; simp
      map_smul' := fun _ _ ↦ by ext _; simp }
    1
    fun u ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun t ↦ ?_
      exact (u : StripClosure d →ᵇ ℂ).norm_coe_le_norm _

@[simp] theorem restrictDEIccCLM_apply {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d)
    (u : StripHCSpace d) (t : Set.Icc a b) :
    restrictDEIccCLM hab hd0 u t = (u : StripClosure d →ᵇ ℂ) (deRealEmbed a b d hab hd0 t) := by
  unfold restrictDEIccCLM; rfl

/-- Convexity of `Quadrature.openStrip d`. -/
theorem isConvex_openStrip (d : ℝ) : Convex ℝ (Quadrature.openStrip d) := by
  intro z hz w hw a b ha hb hab
  rw [Quadrature.mem_openStrip_iff] at hz hw ⊢
  have him : (a • z + b • w).im = a * z.im + b * w.im := by simp [Complex.real_smul]
  rw [him]
  have habs : |a * z.im + b * w.im| ≤ a * |z.im| + b * |w.im| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have hlt : a * |z.im| + b * |w.im| < d := by
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_add] at hab; subst hab; simpa using hw
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      calc a * |z.im| + b * |w.im| < a * d + b * d :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz ha_pos)
              (mul_le_mul_of_nonneg_left hw.le hb)
        _ = d := by linear_combination d * hab
  exact habs.trans_lt hlt

/-- Injectivity of `restrictDEIccCLM hab hd0` (`0 < d`) by the identity theorem along `ℝ ⊆
openStrip d`. -/
theorem restrictDEIccCLM_injective {a b d : ℝ} (hab : a < b) (hd0 : 0 < d) :
    Function.Injective (restrictDEIccCLM hab hd0.le) := by
  intro u₁ u₂ huv
  rw [← sub_eq_zero]
  set u : StripHCSpace d := u₁ - u₂
  have hu : restrictDEIccCLM hab hd0.le u = 0 := by rw [map_sub, huv, sub_self]
  let f := stripEval (⇑(u : StripClosure d →ᵇ ℂ))
  have han : AnalyticOnNhd ℂ f (Quadrature.openStrip d) :=
    (isMemStripHC_coe u).differentiableOn.analyticOnNhd (Quadrature.isOpen_openStrip d)
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), f ζ = 0 := by
    rw [Filter.frequently_iff]
    intro V hV
    have htend : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ Complex.ofReal_ne_zero.mpr (by positivity)⟩
      have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
    obtain ⟨n, hn⟩ := (htend.eventually hV).exists
    set x : ℝ := 1 / ((n : ℝ) + 2)
    set t : ℝ := Sinc.deReal a b x
    have ht_ioo : t ∈ Set.Ioo a b := Sinc.deReal_mem_Ioo hab x
    have happ := congrArg (fun g : C(Set.Icc a b, ℂ) ↦ g ⟨t, ht_ioo.1.le, ht_ioo.2.le⟩) hu
    rw [restrictDEIccCLM_apply, ContinuousMap.zero_apply,
      deRealEmbed_Ioo a b d hab hd0.le ht_ioo, Sinc.deInv_deReal hab] at happ
    have hmem : (x : ℂ) ∈ Quadrature.closedStrip d := by
      simpa [Quadrature.mem_closedStrip_iff] using hd0.le
    refine ⟨(x : ℂ), hn, ?_⟩
    simpa [f, stripEval_of_mem _ hmem] using happ
  have hzero : (0 : ℂ) ∈ Quadrature.openStrip d := by simp [Quadrature.mem_openStrip_iff, hd0]
  have heq0 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (isConvex_openStrip d).isPreconnected hzero hfreq
  have hpt : ∀ ζ : Quadrature.closedStrip d, (u : StripClosure d →ᵇ ℂ) (.pt ζ) = 0 := fun ζ ↦ by
    by_cases hopen : ζ.1 ∈ Quadrature.openStrip d
    · simpa [f, stripEval_pt] using heq0 hopen
    · let seq : ℕ → Quadrature.closedStrip d := fun n ↦
        ⟨(ζ.1.re : ℂ) + (((1 - 1 / ((n : ℝ) + 2)) * ζ.1.im : ℝ) : ℂ) * Complex.I, by
          have him : |ζ.1.im| ≤ d := Quadrature.mem_closedStrip_iff.mp ζ.2
          have hf1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
            linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) (by positivity)]
          have hf2 : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := by
            linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
          rw [Quadrature.mem_closedStrip_iff]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, abs_mul, abs_of_nonneg hf1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hf2).trans him⟩
      have hseq_open : ∀ n : ℕ, (seq n).1 ∈ Quadrature.openStrip d := fun n ↦ by
        have him : |ζ.1.im| ≤ d := Quadrature.mem_closedStrip_iff.mp ζ.2
        have hlt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
        have hf1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
          linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) (by positivity)]
        rw [Quadrature.mem_openStrip_iff]
        simp only [seq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, abs_mul,
          abs_of_nonneg hf1]
        rcases eq_or_lt_of_le (abs_nonneg ζ.1.im) with h0 | hpos
        · rw [← h0, mul_zero]; exact hd0
        · exact (mul_lt_of_lt_one_left hpos hlt).trans_le him
      have hseq_lim : Tendsto seq atTop (𝓝 ζ) := by
        rw [tendsto_subtype_rng]
        have hlim_im : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * ζ.1.im) atTop (𝓝 ζ.1.im) := by
          have h0 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
            have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
          simpa using h0.mul tendsto_const_nhds
        have hlim_c : Tendsto (fun n : ℕ ↦ (seq n).1) atTop
            (𝓝 ((ζ.1.re : ℂ) + (ζ.1.im : ℂ) * Complex.I)) :=
          tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto ζ.1.im).comp hlim_im).mul
            tendsto_const_nhds)
        simpa [Complex.re_add_im] using hlim_c
      have hcont := ((u : StripClosure d →ᵇ ℂ).continuous.comp (continuous_stripPt d)).tendsto ζ
      have h0 : Tendsto (fun n : ℕ ↦ (u : StripClosure d →ᵇ ℂ) (.pt (seq n))) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun n ↦ by
          have := heq0 (hseq_open n)
          simp only [f, stripEval_pt] at this
          exact this.symm
      exact tendsto_nhds_unique (hcont.comp hseq_lim) h0
  apply Subtype.ext
  ext p
  cases p with
  | pt ζ => simp [hpt ζ]
  | left =>
    have hcont := (continuous_stripClosure_iff.mp (u : StripClosure d →ᵇ ℂ).continuous).2.1
    by_contra hne
    have hpos : 0 < ‖(u : StripClosure d →ᵇ ℂ) .left‖ := norm_pos_iff.mpr hne
    obtain ⟨R, hR⟩ := hcont _ hpos
    have hmem : ((-max R 0 : ℝ) : ℂ) ∈ Quadrature.closedStrip d := by
      simpa [Quadrature.mem_closedStrip_iff] using hd0.le
    have := hR ⟨(-max R 0 : ℝ), hmem⟩ (by simp)
    rw [stripPt_eq, hpt, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  | right =>
    have hcont := (continuous_stripClosure_iff.mp (u : StripClosure d →ᵇ ℂ).continuous).2.2
    by_contra hne
    have hpos : 0 < ‖(u : StripClosure d →ᵇ ℂ) .right‖ := norm_pos_iff.mpr hne
    obtain ⟨R, hR⟩ := hcont _ hpos
    have hmem : ((max R 0 : ℝ) : ℂ) ∈ Quadrature.closedStrip d := by
      simpa [Quadrature.mem_closedStrip_iff] using hd0.le
    have := hR ⟨(max R 0 : ℝ), hmem⟩ (by simp)
    rw [stripPt_eq, hpt, zero_sub, norm_neg] at this
    exact lt_irrefl _ this

/-- Riemann-surface endpoint-Hölder space $\mathbf{M}_\alpha(\psi^{\mathrm{DE}}(\mathscr{D}_d))$:
`F ∈ IsMemStripHC d` with uniform `‖F(pt ζ) - F left‖ ≤ C ‖deTransform a b ζ - a‖ ^ α` and
`‖F right - F(pt ζ)‖ ≤ C ‖b - deTransform a b ζ‖ ^ α` across `Quadrature.openStrip d`. -/
def IsMemDEMAlpha (a b α d : ℝ) (F : StripClosure d → ℂ) : Prop :=
  IsMemStripHC d F ∧ ∃ C : ℝ, ∀ ζ ∈ Quadrature.openStrip d,
    ‖stripEval F ζ - F .left‖ ≤ C * ‖Sinc.deTransform a b ζ - a‖ ^ α ∧
      ‖F .right - stripEval F ζ‖ ≤ C * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α

theorem IsMemDEMAlpha.isMemStripHC {a b α d : ℝ} {F : StripClosure d → ℂ}
    (hF : IsMemDEMAlpha a b α d F) : IsMemStripHC d F := hF.1

private lemma closure_le_closedStrip {d : ℝ} (hd0 : 0 < d) {φ ψ : ℂ → ℝ}
    (hφ : ContinuousOn φ (Quadrature.closedStrip d))
    (hψ : ContinuousOn ψ (Quadrature.closedStrip d))
    (hdom : ∀ ζ ∈ Quadrature.openStrip d, φ ζ ≤ ψ ζ) :
    ∀ ζ ∈ Quadrature.closedStrip d, φ ζ ≤ ψ ζ := by
  intro ζ hζ
  by_cases hopen : ζ ∈ Quadrature.openStrip d
  · exact hdom ζ hopen
  · let seq : ℕ → ℂ := fun n ↦
      (ζ.re : ℂ) + (((1 - 1 / ((n : ℝ) + 2)) * ζ.im : ℝ) : ℂ) * Complex.I
    have him : |ζ.im| ≤ d := Quadrature.mem_closedStrip_iff.mp hζ
    have hseq_open : ∀ n : ℕ, seq n ∈ Quadrature.openStrip d := fun n ↦ by
      have hlt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      have hf1 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
        linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) (by positivity)]
      rw [Quadrature.mem_openStrip_iff]
      simp only [seq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, abs_mul, abs_of_nonneg hf1]
      rcases eq_or_lt_of_le (abs_nonneg ζ.im) with h0 | hpos
      · rw [← h0, mul_zero]; exact hd0
      · exact (mul_lt_of_lt_one_left hpos hlt).trans_le him
    have hseq_lim : Tendsto seq atTop (𝓝 ζ) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      have hlim_im : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * ζ.im) atTop (𝓝 ζ.im) := by
        simpa using h0.mul tendsto_const_nhds
      have hlim_c : Tendsto seq atTop (𝓝 ((ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I)) :=
        tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto ζ.im).comp hlim_im).mul
          tendsto_const_nhds)
      simpa [Complex.re_add_im] using hlim_c
    have ht_within : Tendsto seq atTop (𝓝[Quadrature.closedStrip d] ζ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hseq_lim,
          Eventually.of_forall fun n ↦ Quadrature.openStrip_subset_closedStrip d (hseq_open n)⟩
    exact le_of_tendsto_of_tendsto ((hφ ζ hζ).tendsto.comp ht_within)
      ((hψ ζ hζ).tendsto.comp ht_within) (Eventually.of_forall fun n ↦ hdom (seq n) (hseq_open n))

private lemma continuousOn_stripEval_closedStrip {d : ℝ} {F : StripClosure d → ℂ}
    (hF : Continuous F) :
    ContinuousOn (stripEval F) (Quadrature.closedStrip d) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Quadrature.closedStrip d).domRestrict (stripEval F) = fun ζ ↦ F (.pt ζ) := by
    ext ζ; exact stripEval_pt F ζ
  rw [heq]
  exact hF.comp (continuous_stripPt d)

private lemma closedStrip_holder_of_open {a b α C d : ℝ} (hα : 0 ≤ α) (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {F : StripClosure d → ℂ} (hF : Continuous F)
    (hopen : ∀ ζ ∈ Quadrature.openStrip d,
      ‖stripEval F ζ - F .left‖ ≤ C * ‖Sinc.deTransform a b ζ - a‖ ^ α ∧
        ‖F .right - stripEval F ζ‖ ≤ C * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α) :
    ∀ ζ ∈ Quadrature.closedStrip d,
      ‖stripEval F ζ - F .left‖ ≤ max C 0 * ‖Sinc.deTransform a b ζ - a‖ ^ α ∧
        ‖F .right - stripEval F ζ‖ ≤ max C 0 * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by
  have hF_cs := continuousOn_stripEval_closedStrip hF
  have hde := Sinc.continuousOn_deTransform_closedStrip a b hd0 hdπ
  have hrpowL : ContinuousOn (fun ζ : ℂ ↦ max C 0 * ‖Sinc.deTransform a b ζ - a‖ ^ α)
      (Quadrature.closedStrip d) := by
    rcases eq_or_lt_of_le hα with rfl | hα0
    · simpa [Real.rpow_zero] using continuousOn_const
    · exact continuousOn_const.mul
        ((continuous_norm.comp_continuousOn (hde.sub continuousOn_const)).rpow_const
          fun _ _ ↦ Or.inr hα0.le)
  have hrpowR : ContinuousOn (fun ζ : ℂ ↦ max C 0 * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α)
      (Quadrature.closedStrip d) := by
    rcases eq_or_lt_of_le hα with rfl | hα0
    · simpa [Real.rpow_zero] using continuousOn_const
    · exact continuousOn_const.mul
        ((continuous_norm.comp_continuousOn (continuousOn_const.sub hde)).rpow_const
          fun _ _ ↦ Or.inr hα0.le)
  intro ζ hζ
  refine ⟨closure_le_closedStrip hd0
      (continuous_norm.comp_continuousOn (hF_cs.sub continuousOn_const)) hrpowL
      (fun w hw ↦ (hopen w hw).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (norm_nonneg _) α)))
      ζ hζ,
    closure_le_closedStrip hd0
      (continuous_norm.comp_continuousOn (continuousOn_const.sub hF_cs)) hrpowR
      (fun w hw ↦ (hopen w hw).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (norm_nonneg _) α)))
      ζ hζ⟩

/-- For `0 ≤ α` and `0 < d < π / 2`, an `IsMemDEMAlpha` bound on `Quadrature.openStrip d`
extends with a nonnegative constant to `Quadrature.closedStrip d`. -/
theorem IsMemDEMAlpha.exists_nonneg_closedStrip_bound {a b α d : ℝ} (hα : 0 ≤ α)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {F : StripClosure d → ℂ}
    (hF : IsMemDEMAlpha a b α d F) :
    ∃ C ≥ 0, ∀ ζ ∈ Quadrature.closedStrip d,
      ‖stripEval F ζ - F .left‖ ≤ C * ‖Sinc.deTransform a b ζ - a‖ ^ α ∧
        ‖F .right - stripEval F ζ‖ ≤ C * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by
  obtain ⟨hHC, C, hopen⟩ := hF
  exact ⟨max C 0, le_max_right C 0, closedStrip_holder_of_open hα hd0 hdπ hHC.continuous hopen⟩

theorem IsMemDEMAlpha.const (a b α d : ℝ) (c : ℂ) :
    IsMemDEMAlpha a b α d (fun _ ↦ c) := by
  refine ⟨IsMemStripHC.const d c, 0, fun ζ hζ ↦ ?_⟩
  rw [stripEval_of_mem _ (Quadrature.openStrip_subset_closedStrip d hζ)]
  simp

theorem IsMemDEMAlpha.add {a b α d : ℝ} {F G : StripClosure d → ℂ}
    (hF : IsMemDEMAlpha a b α d F) (hG : IsMemDEMAlpha a b α d G) :
    IsMemDEMAlpha a b α d (F + G) := by
  obtain ⟨hF_hc, C₁, hC₁⟩ := hF
  obtain ⟨hG_hc, C₂, hC₂⟩ := hG
  refine ⟨hF_hc.add hG_hc, C₁ + C₂, fun ζ hζ ↦ ?_⟩
  obtain ⟨hFL, hFR⟩ := hC₁ ζ hζ
  obtain ⟨hGL, hGR⟩ := hC₂ ζ hζ
  simp only [Pi.add_apply, stripEval_add]
  constructor
  · calc ‖stripEval F ζ + stripEval G ζ - (F .left + G .left)‖
        = ‖(stripEval F ζ - F .left) + (stripEval G ζ - G .left)‖ := by ring_nf
      _ ≤ ‖stripEval F ζ - F .left‖ + ‖stripEval G ζ - G .left‖ := norm_add_le _ _
      _ ≤ C₁ * ‖Sinc.deTransform a b ζ - a‖ ^ α + C₂ * ‖Sinc.deTransform a b ζ - a‖ ^ α :=
          add_le_add hFL hGL
      _ = (C₁ + C₂) * ‖Sinc.deTransform a b ζ - a‖ ^ α := by ring
  · calc ‖F .right + G .right - (stripEval F ζ + stripEval G ζ)‖
        = ‖(F .right - stripEval F ζ) + (G .right - stripEval G ζ)‖ := by ring_nf
      _ ≤ ‖F .right - stripEval F ζ‖ + ‖G .right - stripEval G ζ‖ := norm_add_le _ _
      _ ≤ C₁ * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α +
            C₂ * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := add_le_add hFR hGR
      _ = (C₁ + C₂) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by ring

theorem IsMemDEMAlpha.smul {a b α d : ℝ} (c : ℂ) {F : StripClosure d → ℂ}
    (hF : IsMemDEMAlpha a b α d F) : IsMemDEMAlpha a b α d (fun p ↦ c * F p) := by
  obtain ⟨hF_hc, C, hC⟩ := hF
  refine ⟨hF_hc.smul c, ‖c‖ * max C 0, fun ζ hζ ↦ ?_⟩
  obtain ⟨hFL, hFR⟩ := hC ζ hζ
  have hFL' : ‖stripEval F ζ - F .left‖ ≤ max C 0 * ‖Sinc.deTransform a b ζ - a‖ ^ α :=
    hFL.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (norm_nonneg _) α))
  have hFR' : ‖F .right - stripEval F ζ‖ ≤ max C 0 * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α :=
    hFR.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (norm_nonneg _) α))
  simp only [stripEval_smul]
  constructor
  · calc ‖c * stripEval F ζ - c * F .left‖ = ‖c‖ * ‖stripEval F ζ - F .left‖ := by
          rw [← mul_sub, norm_mul]
      _ ≤ ‖c‖ * (max C 0 * ‖Sinc.deTransform a b ζ - a‖ ^ α) :=
          mul_le_mul_of_nonneg_left hFL' (norm_nonneg c)
      _ = (‖c‖ * max C 0) * ‖Sinc.deTransform a b ζ - a‖ ^ α := by ring
  · calc ‖c * F .right - c * stripEval F ζ‖ = ‖c‖ * ‖F .right - stripEval F ζ‖ := by
          rw [← mul_sub, norm_mul]
      _ ≤ ‖c‖ * (max C 0 * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α) :=
          mul_le_mul_of_nonneg_left hFR' (norm_nonneg c)
      _ = (‖c‖ * max C 0) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by ring

theorem IsMemDEMAlpha.sub {a b α d : ℝ} {F G : StripClosure d → ℂ}
    (hF : IsMemDEMAlpha a b α d F) (hG : IsMemDEMAlpha a b α d G) :
    IsMemDEMAlpha a b α d (F - G) := by
  have hneg : IsMemDEMAlpha a b α d (-G) := by
    have h1 := hG.smul (-1)
    rwa [show (fun p ↦ (-1 : ℂ) * G p) = -G from funext fun p ↦ neg_one_mul _] at h1
  simpa only [sub_eq_add_neg] using hF.add hneg

theorem IsMemDEMAlpha.mul {a b α d : ℝ} (hd0 : 0 < d) {F G : StripClosure d → ℂ}
    (hF : IsMemDEMAlpha a b α d F) (hG : IsMemDEMAlpha a b α d G) :
    IsMemDEMAlpha a b α d (fun p ↦ F p * G p) := by
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  obtain ⟨M₁, hM₁⟩ :=
    isCompact_univ.exists_bound_of_continuousOn hF.isMemStripHC.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ :=
    isCompact_univ.exists_bound_of_continuousOn hG.isMemStripHC.continuous.continuousOn
  let B₁ : ℝ := max M₁ 0
  let B₂ : ℝ := max M₂ 0
  obtain ⟨hF_hc, C₁, hC₁⟩ := hF
  obtain ⟨hG_hc, C₂, hC₂⟩ := hG
  refine ⟨hF_hc.mul hG_hc, max C₁ 0 * B₂ + B₁ * max C₂ 0, fun ζ hζ ↦ ?_⟩
  have hζc := Quadrature.openStrip_subset_closedStrip d hζ
  obtain ⟨hFL, hFR⟩ := hC₁ ζ hζ
  obtain ⟨hGL, hGR⟩ := hC₂ ζ hζ
  have hFL' := hFL.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
    (Real.rpow_nonneg (norm_nonneg _) α))
  have hFR' := hFR.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
    (Real.rpow_nonneg (norm_nonneg _) α))
  have hGL' := hGL.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0)
    (Real.rpow_nonneg (norm_nonneg _) α))
  have hGR' := hGR.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0)
    (Real.rpow_nonneg (norm_nonneg _) α))
  have hF_bd : ‖F .left‖ ≤ B₁ ∧ ‖F .right‖ ≤ B₁ ∧ ‖stripEval F ζ‖ ≤ B₁ := by
    refine ⟨(hM₁ .left trivial).trans (le_max_left _ _),
      (hM₁ .right trivial).trans (le_max_left _ _), ?_⟩
    rw [stripEval_of_mem _ hζc]
    exact (hM₁ _ trivial).trans (le_max_left _ _)
  have hG_bd : ‖G .left‖ ≤ B₂ ∧ ‖G .right‖ ≤ B₂ ∧ ‖stripEval G ζ‖ ≤ B₂ := by
    refine ⟨(hM₂ .left trivial).trans (le_max_left _ _),
      (hM₂ .right trivial).trans (le_max_left _ _), ?_⟩
    rw [stripEval_of_mem _ hζc]
    exact (hM₂ _ trivial).trans (le_max_left _ _)
  rw [stripEval_of_mem _ hζc]
  have hrF : 0 ≤ ‖Sinc.deTransform a b ζ - a‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
  have hrG : 0 ≤ ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
  constructor
  · calc ‖F (.pt ⟨ζ, hζc⟩) * G (.pt ⟨ζ, hζc⟩) - F .left * G .left‖
        = ‖(stripEval F ζ - F .left) * stripEval G ζ + F .left * (stripEval G ζ - G .left)‖ := by
          rw [stripEval_of_mem F hζc, stripEval_of_mem G hζc]; ring_nf
      _ ≤ ‖stripEval F ζ - F .left‖ * ‖stripEval G ζ‖ + ‖F .left‖ * ‖stripEval G ζ - G .left‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ (max C₁ 0 * ‖Sinc.deTransform a b ζ - a‖ ^ α) * B₂ +
            B₁ * (max C₂ 0 * ‖Sinc.deTransform a b ζ - a‖ ^ α) :=
          add_le_add (mul_le_mul hFL' hG_bd.2.2 (norm_nonneg _) (by positivity))
            (mul_le_mul hF_bd.1 hGL' (norm_nonneg _) (by positivity))
      _ = (max C₁ 0 * B₂ + B₁ * max C₂ 0) * ‖Sinc.deTransform a b ζ - a‖ ^ α := by ring
  · calc ‖F .right * G .right - F (.pt ⟨ζ, hζc⟩) * G (.pt ⟨ζ, hζc⟩)‖
        = ‖(F .right - stripEval F ζ) * G .right + stripEval F ζ * (G .right - stripEval G ζ)‖ := by
          rw [stripEval_of_mem F hζc, stripEval_of_mem G hζc]; ring_nf
      _ ≤ ‖F .right - stripEval F ζ‖ * ‖G .right‖ + ‖stripEval F ζ‖ * ‖G .right - stripEval G ζ‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ (max C₁ 0 * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α) * B₂ +
            B₁ * (max C₂ 0 * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α) :=
          add_le_add (mul_le_mul hFR' hG_bd.2.1 (norm_nonneg _) (by positivity))
            (mul_le_mul hF_bd.2.2 hGR' (norm_nonneg _) (by positivity))
      _ = (max C₁ 0 * B₂ + B₁ * max C₂ 0) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by ring

/-- Endpoint-Hölder regularity `deProj a b d ∈ IsMemDEMAlpha a b α d` for `0 < α ≤ 1`. -/
theorem isMemDEMAlpha_deProj {a b α d : ℝ} (hab : a < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    IsMemDEMAlpha a b α d (deProj a b d) := by
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  have hcont := continuous_deProj hab hd0 hdπ
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  let D : ℝ := max (2 * M) 1
  have hD : 0 < D := by positivity
  refine ⟨isMemStripHC_deProj hab hd0 hdπ, D ^ (1 - α), fun ζ hζ ↦ ?_⟩
  have hζc := Quadrature.openStrip_subset_closedStrip d hζ
  rw [stripEval_of_mem _ hζc, deProj_pt, deProj_left, deProj_right]
  have h1 : ‖Sinc.deTransform a b ζ - a‖ ≤ D := by
    have ha := hM .left trivial
    have hz := hM (.pt ⟨ζ, hζc⟩) trivial
    rw [deProj_left] at ha; rw [deProj_pt] at hz
    exact ((norm_sub_le _ _).trans (by linarith)).trans (le_max_left _ _)
  have h2 : ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ≤ D := by
    have hb := hM .right trivial
    have hz := hM (.pt ⟨ζ, hζc⟩) trivial
    rw [deProj_right] at hb; rw [deProj_pt] at hz
    exact ((norm_sub_le _ _).trans (by linarith)).trans (le_max_left _ _)
  have hrpow : ∀ r : ℝ, 0 ≤ r → r ≤ D → r ≤ D ^ (1 - α) * r ^ α := fun r hr0 hrD ↦ by
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · rw [Real.zero_rpow hα0.ne', mul_zero]
    · have hpow_le : r ^ (1 - α) ≤ D ^ (1 - α) :=
        Real.rpow_le_rpow hr0 hrD (sub_nonneg.mpr hα1)
      have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hr0 α)
      have hadd : r ^ (1 - α) * r ^ α = r := by
        rw [← Real.rpow_add hrpos, sub_add_cancel, Real.rpow_one]
      rwa [hadd] at hmul
  exact ⟨hrpow _ (norm_nonneg _) h1, hrpow _ (norm_nonneg _) h2⟩

theorem IsMemDEMAlpha.mk {a b α d : ℝ} {F : StripClosure d → ℂ} (hHC : IsMemStripHC d F)
    (hbd : ∃ C : ℝ, ∀ ζ ∈ Quadrature.openStrip d,
      ‖stripEval F ζ - F .left‖ ≤ C * ‖Sinc.deTransform a b ζ - a‖ ^ α ∧
        ‖F .right - stripEval F ζ‖ ≤ C * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α) :
    IsMemDEMAlpha a b α d F :=
  ⟨hHC, hbd⟩

theorem isMemDEMAlpha_iff {a b α d : ℝ} {F : StripClosure d → ℂ} :
    IsMemDEMAlpha a b α d F ↔
      IsMemStripHC d F ∧ ∃ C : ℝ, ∀ ζ ∈ Quadrature.openStrip d,
        ‖stripEval F ζ - F .left‖ ≤ C * ‖Sinc.deTransform a b ζ - a‖ ^ α ∧
          ‖F .right - stripEval F ζ‖ ≤ C * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α :=
  Iff.rfl

/-- Endpoint-Hölder regularity predicate on `u : StripHCSpace d`. -/
def StripHCSpace.MemDEMAlpha (a b α : ℝ) {d : ℝ} (u : StripHCSpace d) : Prop :=
  ∃ C : ℝ, ∀ ζ ∈ Quadrature.openStrip d,
    ‖stripEval (⇑(u : StripClosure d →ᵇ ℂ)) ζ - (u : StripClosure d →ᵇ ℂ) .left‖ ≤
        C * ‖Sinc.deTransform a b ζ - a‖ ^ α ∧
      ‖(u : StripClosure d →ᵇ ℂ) .right - stripEval (⇑(u : StripClosure d →ᵇ ℂ)) ζ‖ ≤
        C * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α

theorem StripHCSpace.memDEMAlpha_iff {a b α : ℝ} {d : ℝ} {u : StripHCSpace d} :
    u.MemDEMAlpha a b α ↔ ∃ C : ℝ, ∀ ζ ∈ Quadrature.openStrip d,
      ‖stripEval (⇑(u : StripClosure d →ᵇ ℂ)) ζ - (u : StripClosure d →ᵇ ℂ) .left‖ ≤
          C * ‖Sinc.deTransform a b ζ - a‖ ^ α ∧
        ‖(u : StripClosure d →ᵇ ℂ) .right - stripEval (⇑(u : StripClosure d →ᵇ ℂ)) ζ‖ ≤
          C * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by rfl

theorem StripHCSpace.memDEMAlpha_iff_isMemDEMAlpha {a b α d : ℝ} (u : StripHCSpace d) :
    u.MemDEMAlpha a b α ↔ IsMemDEMAlpha a b α d (⇑(u : StripClosure d →ᵇ ℂ)) :=
  ⟨fun h ↦ ⟨isMemStripHC_coe u, h⟩, fun h ↦ h.2⟩

theorem mkStripHCSpace_memDEMAlpha_iff {a b α d : ℝ} (hd0 : 0 < d) {F : StripClosure d → ℂ}
    (hF : IsMemStripHC d F) :
    (mkStripHCSpace hd0 hF).MemDEMAlpha a b α ↔ IsMemDEMAlpha a b α d F := by
  rw [StripHCSpace.memDEMAlpha_iff, IsMemDEMAlpha]
  simp only [mkStripHCSpace_apply, stripEval_mkStripHCSpace]
  exact ⟨fun h ↦ ⟨hF, h⟩, fun h ↦ h.2⟩

/-- Uniform bivariate $\mathbf{HC}(\psi^{\mathrm{DE}}(\mathscr{D}_d))$ regularity on the
Riemann surface `StripClosure d`: joint continuity on `StripClosure d × StripClosure d` and
separate `IsMemStripHC d` regularity in both variables. -/
def IsUniformDEKernelHC (d : ℝ) (k : StripClosure d → StripClosure d → ℂ) : Prop :=
  Continuous (Function.uncurry k) ∧
    (∀ p : StripClosure d, IsMemStripHC d (fun q ↦ k p q)) ∧
    (∀ q : StripClosure d, IsMemStripHC d (fun p ↦ k p q))

theorem IsUniformDEKernelHC.mk {d : ℝ} {k : StripClosure d → StripClosure d → ℂ}
    (hc : Continuous (Function.uncurry k))
    (hr : ∀ p : StripClosure d, IsMemStripHC d (fun q ↦ k p q))
    (hl : ∀ q : StripClosure d, IsMemStripHC d (fun p ↦ k p q)) :
    IsUniformDEKernelHC d k :=
  ⟨hc, hr, hl⟩

theorem isUniformDEKernelHC_iff {d : ℝ} {k : StripClosure d → StripClosure d → ℂ} :
    IsUniformDEKernelHC d k ↔
      Continuous (Function.uncurry k) ∧
        (∀ p : StripClosure d, IsMemStripHC d (fun q ↦ k p q)) ∧
        (∀ q : StripClosure d, IsMemStripHC d (fun p ↦ k p q)) :=
  Iff.rfl

theorem IsUniformDEKernelHC.continuous_uncurry {d : ℝ}
    {k : StripClosure d → StripClosure d → ℂ} (hk : IsUniformDEKernelHC d k) :
    Continuous (Function.uncurry k) := hk.1

theorem IsUniformDEKernelHC.isMemStripHC_right {d : ℝ}
    {k : StripClosure d → StripClosure d → ℂ} (hk : IsUniformDEKernelHC d k) (p : StripClosure d) :
    IsMemStripHC d (fun q ↦ k p q) := hk.2.1 p

theorem IsUniformDEKernelHC.isMemStripHC_left {d : ℝ}
    {k : StripClosure d → StripClosure d → ℂ} (hk : IsUniformDEKernelHC d k) (q : StripClosure d) :
    IsMemStripHC d (fun p ↦ k p q) := hk.2.2 q

theorem IsUniformDEKernelHC.exists_norm_le {d : ℝ} (hd0 : 0 < d)
    {k : StripClosure d → StripClosure d → ℂ} (hk : IsUniformDEKernelHC d k) :
    ∃ K ≥ 0, ∀ p q : StripClosure d, ‖k p q‖ ≤ K := by
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.1.continuousOn
  exact ⟨max C 0, le_max_right C 0, fun p q ↦ (hC (p, q) trivial).trans (le_max_left C 0)⟩

/-- Restriction of a Riemann-surface kernel `k : StripClosure d → StripClosure d → ℂ` to `ℂ × ℂ`
along `[a, b]` via `deRealProj`. -/
noncomputable def restrictDEKernel (a b d : ℝ) (hab : a < b) (hd0 : 0 ≤ d)
    (k : StripClosure d → StripClosure d → ℂ) (z w : ℂ) : ℂ :=
  k (deRealProj a b d hab hd0 z.re) (deRealProj a b d hab hd0 w.re)

theorem restrictDEKernel_eq {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d)
    (k : StripClosure d → StripClosure d → ℂ) (t s : Set.Icc a b) :
    restrictDEKernel a b d hab hd0 k (t : ℝ) (s : ℝ) =
      k (deRealEmbed a b d hab hd0 t) (deRealEmbed a b d hab hd0 s) := by
  simp [restrictDEKernel, deRealProj_of_mem_Icc]

theorem continuousOn_Icc_prod_of_strip_eq {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d)
    {k : StripClosure d → StripClosure d → ℂ} (hk : Continuous (Function.uncurry k))
    {k_real : ℂ → ℂ → ℂ}
    (heq : ∀ t s : Set.Icc a b,
      k (deRealEmbed a b d hab hd0 t) (deRealEmbed a b d hab hd0 s) = k_real (t : ℝ) (s : ℝ)) :
    ContinuousOn (Function.uncurry k_real)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)) := by
  have hcont_proj : ContinuousOn (Function.uncurry (restrictDEKernel a b d hab hd0 k))
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)) := by
    refine Continuous.continuousOn ?_
    change Continuous (fun p : ℂ × ℂ ↦
      Function.uncurry k (deRealProj a b d hab hd0 p.1.re, deRealProj a b d hab hd0 p.2.re))
    exact hk.comp
      (((continuous_deRealProj hab hd0).comp (Complex.continuous_re.comp continuous_fst)).prodMk
        ((continuous_deRealProj hab hd0).comp (Complex.continuous_re.comp continuous_snd)))
  refine hcont_proj.congr ?_
  rintro ⟨_, _⟩ ⟨⟨t, ht, rfl⟩, ⟨s, hs, rfl⟩⟩
  simpa [Function.uncurry, restrictDEKernel, deRealProj_of_mem_Icc hab hd0 ht,
    deRealProj_of_mem_Icc hab hd0 hs] using (heq ⟨t, ht⟩ ⟨s, hs⟩).symm

theorem IsUniformDEKernelHC.continuousOn_Icc_prod_of_eq {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d)
    {k : StripClosure d → StripClosure d → ℂ} (hk : IsUniformDEKernelHC d k)
    {k_real : ℂ → ℂ → ℂ}
    (heq : ∀ t s : Set.Icc a b,
      k (deRealEmbed a b d hab hd0 t) (deRealEmbed a b d hab hd0 s) = k_real (t : ℝ) (s : ℝ)) :
    ContinuousOn (Function.uncurry k_real)
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)) :=
  continuousOn_Icc_prod_of_strip_eq hab hd0 hk.1 heq

theorem IsUniformDEKernelHC.continuousOn_restrictDEKernel {a b d : ℝ} (hab : a < b) (hd0 : 0 ≤ d)
    {k : StripClosure d → StripClosure d → ℂ} (hk : IsUniformDEKernelHC d k) :
    ContinuousOn (Function.uncurry (restrictDEKernel a b d hab hd0 k))
      ((((↑) : ℝ → ℂ) '' Set.Icc a b) ×ˢ (((↑) : ℝ → ℂ) '' Set.Icc a b)) :=
  hk.continuousOn_Icc_prod_of_eq hab hd0 fun t s ↦ (restrictDEKernel_eq hab hd0 k t s).symm

/-- Uniform left-variable $\mathbf{M}_\alpha(\psi^{\mathrm{DE}}(\mathscr{D}_d))$ regularity:
`k (·, q) ∈ StripHCSpace d` for every `q : StripClosure d` with a uniform endpoint-Hölder
constant across all `q : StripClosure d`. -/
def IsUniformLeftDEMAlpha (a b α d : ℝ) (k : StripClosure d → StripClosure d → ℂ) : Prop :=
  (∀ q : StripClosure d, IsMemStripHC d (fun p ↦ k p q)) ∧
    ∃ C : ℝ, ∀ q : StripClosure d, ∀ ζ ∈ Quadrature.openStrip d,
      ‖stripEval (fun p ↦ k p q) ζ - k .left q‖ ≤ C * ‖Sinc.deTransform a b ζ - a‖ ^ α ∧
        ‖k .right q - stripEval (fun p ↦ k p q) ζ‖ ≤
          C * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α

theorem IsUniformLeftDEMAlpha.mk {a b α d : ℝ} {k : StripClosure d → StripClosure d → ℂ}
    (hHC : ∀ q : StripClosure d, IsMemStripHC d (fun p ↦ k p q))
    (hbd : ∃ C : ℝ, ∀ q : StripClosure d, ∀ ζ ∈ Quadrature.openStrip d,
      ‖stripEval (fun p ↦ k p q) ζ - k .left q‖ ≤ C * ‖Sinc.deTransform a b ζ - a‖ ^ α ∧
        ‖k .right q - stripEval (fun p ↦ k p q) ζ‖ ≤
          C * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α) :
    IsUniformLeftDEMAlpha a b α d k :=
  ⟨hHC, hbd⟩

theorem isUniformLeftDEMAlpha_iff {a b α d : ℝ} {k : StripClosure d → StripClosure d → ℂ} :
    IsUniformLeftDEMAlpha a b α d k ↔
      (∀ q : StripClosure d, IsMemStripHC d (fun p ↦ k p q)) ∧
        ∃ C : ℝ, ∀ q : StripClosure d, ∀ ζ ∈ Quadrature.openStrip d,
          ‖stripEval (fun p ↦ k p q) ζ - k .left q‖ ≤ C * ‖Sinc.deTransform a b ζ - a‖ ^ α ∧
            ‖k .right q - stripEval (fun p ↦ k p q) ζ‖ ≤
              C * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α :=
  Iff.rfl

theorem IsUniformLeftDEMAlpha.isMemDEMAlpha {a b α d : ℝ}
    {k : StripClosure d → StripClosure d → ℂ} (hk : IsUniformLeftDEMAlpha a b α d k)
    (q : StripClosure d) : IsMemDEMAlpha a b α d (fun p ↦ k p q) :=
  ⟨hk.1 q, hk.2.choose, hk.2.choose_spec q⟩

theorem IsUniformLeftDEMAlpha.exists_nonneg_closedStrip_bound {a b α d : ℝ}
    (hα : 0 ≤ α) (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    {k : StripClosure d → StripClosure d → ℂ} (hk : IsUniformLeftDEMAlpha a b α d k) :
    ∃ C ≥ 0, ∀ q : StripClosure d, ∀ ζ ∈ Quadrature.closedStrip d,
      ‖stripEval (fun p ↦ k p q) ζ - k .left q‖ ≤ C * ‖Sinc.deTransform a b ζ - a‖ ^ α ∧
        ‖k .right q - stripEval (fun p ↦ k p q) ζ‖ ≤
          C * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by
  obtain ⟨hHC, C, hC⟩ := hk
  exact ⟨max C 0, le_max_right C 0,
    fun q ↦ closedStrip_holder_of_open hα hd0 hdπ (hHC q).continuous (hC q)⟩

theorem IsMemStripHC.comp_differentiable {d : ℝ} {F : StripClosure d → ℂ}
    (hF : IsMemStripHC d F) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    IsMemStripHC d (fun p ↦ g (F p)) := by
  refine IsMemStripHC.mk
    ((hg.comp_differentiableOn hF.differentiableOn).congr ?_)
    (hg.continuous.comp hF.continuous)
  intro ζ hζ
  simp only [Function.comp_apply, stripEval_of_mem _ (Quadrature.openStrip_subset_closedStrip d hζ)]

theorem IsMemDEMAlpha.of_le {a b α β d : ℝ} (hab : a < b) (hα0 : 0 < α) (hαβ : α ≤ β)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {F : StripClosure d → ℂ}
    (hF : IsMemDEMAlpha a b β d F) : IsMemDEMAlpha a b α d F := by
  obtain ⟨hHC, C, hC⟩ := hF
  obtain ⟨C_d, hCd, hdec⟩ := Sinc.exists_deTransform_strip_decay hd0 hdπ
  have hba : 0 < b - a := sub_pos.mpr hab
  let D : ℝ := max (C_d * (b - a)) 1
  have hD : 0 < D := by positivity
  have hrpow : ∀ r : ℝ, 0 ≤ r → r ≤ D → r ^ β ≤ D ^ (β - α) * r ^ α := fun r hr0 hrD ↦ by
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · rw [Real.zero_rpow (hα0.trans_le hαβ).ne', Real.zero_rpow hα0.ne', mul_zero]
    · have h1 : r ^ (β - α) ≤ D ^ (β - α) := Real.rpow_le_rpow hr0 hrD (sub_nonneg.mpr hαβ)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr0 α)
      have hadd : r ^ (β - α) * r ^ α = r ^ β := by
        rw [← Real.rpow_add hrpos, sub_add_cancel]
      rwa [hadd] at h2
  refine ⟨hHC, max C 0 * D ^ (β - α), fun ζ hζ ↦ ?_⟩
  have hζc := Quadrature.openStrip_subset_closedStrip d hζ
  obtain ⟨h1, h2, _⟩ := hdec hab hζc
  have hL := (hC ζ hζ).1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (Real.rpow_nonneg (norm_nonneg _) β))
  have hR := (hC ζ hζ).2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (Real.rpow_nonneg (norm_nonneg _) β))
  refine ⟨hL.trans ?_, hR.trans ?_⟩
  · calc max C 0 * ‖Sinc.deTransform a b ζ - a‖ ^ β
        ≤ max C 0 * (D ^ (β - α) * ‖Sinc.deTransform a b ζ - a‖ ^ α) :=
          mul_le_mul_of_nonneg_left (hrpow _ (norm_nonneg _) (h1.trans (le_max_left _ _)))
            (le_max_right C 0)
      _ = (max C 0 * D ^ (β - α)) * ‖Sinc.deTransform a b ζ - a‖ ^ α := by ring
  · calc max C 0 * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ β
        ≤ max C 0 * (D ^ (β - α) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α) :=
          mul_le_mul_of_nonneg_left (hrpow _ (norm_nonneg _) (h2.trans (le_max_left _ _)))
            (le_max_right C 0)
      _ = (max C 0 * D ^ (β - α)) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by ring

theorem IsUniformLeftDEMAlpha.of_le {a b α β d : ℝ} (hab : a < b) (hα0 : 0 < α) (hαβ : α ≤ β)
    (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {k : StripClosure d → StripClosure d → ℂ}
    (hk : IsUniformLeftDEMAlpha a b β d k) : IsUniformLeftDEMAlpha a b α d k := by
  obtain ⟨hHC, C, hC⟩ := hk
  obtain ⟨C_d, hCd, hdec⟩ := Sinc.exists_deTransform_strip_decay hd0 hdπ
  have hba : 0 < b - a := sub_pos.mpr hab
  let D : ℝ := max (C_d * (b - a)) 1
  have hrpow : ∀ r : ℝ, 0 ≤ r → r ≤ D → r ^ β ≤ D ^ (β - α) * r ^ α := fun r hr0 hrD ↦ by
    rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · rw [Real.zero_rpow (hα0.trans_le hαβ).ne', Real.zero_rpow hα0.ne', mul_zero]
    · have h1 : r ^ (β - α) ≤ D ^ (β - α) := Real.rpow_le_rpow hr0 hrD (sub_nonneg.mpr hαβ)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr0 α)
      have hadd : r ^ (β - α) * r ^ α = r ^ β := by
        rw [← Real.rpow_add hrpos, sub_add_cancel]
      rwa [hadd] at h2
  refine ⟨hHC, max C 0 * D ^ (β - α), fun q ζ hζ ↦ ?_⟩
  have hζc := Quadrature.openStrip_subset_closedStrip d hζ
  obtain ⟨h1, h2, _⟩ := hdec hab hζc
  have hL := (hC q ζ hζ).1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (Real.rpow_nonneg (norm_nonneg _) β))
  have hR := (hC q ζ hζ).2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (Real.rpow_nonneg (norm_nonneg _) β))
  refine ⟨hL.trans ?_, hR.trans ?_⟩
  · calc max C 0 * ‖Sinc.deTransform a b ζ - a‖ ^ β
        ≤ max C 0 * (D ^ (β - α) * ‖Sinc.deTransform a b ζ - a‖ ^ α) :=
          mul_le_mul_of_nonneg_left (hrpow _ (norm_nonneg _) (h1.trans (le_max_left _ _)))
            (le_max_right C 0)
      _ = (max C 0 * D ^ (β - α)) * ‖Sinc.deTransform a b ζ - a‖ ^ α := by ring
  · calc max C 0 * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ β
        ≤ max C 0 * (D ^ (β - α) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α) :=
          mul_le_mul_of_nonneg_left (hrpow _ (norm_nonneg _) (h2.trans (le_max_left _ _)))
            (le_max_right C 0)
      _ = (max C 0 * D ^ (β - α)) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by ring

end Papers.arxiv_2503_11569
