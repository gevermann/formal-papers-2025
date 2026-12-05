module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import Papers.arxiv_2507_22468.GraphCirculant
public import Papers.arxiv_2507_22468.PaleyWienerWSK

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Cardinality

/-!
# Conjugate Phase Retrieval in Complex Paley–Wiener Spaces

This module formalizes Lemma 3.1 and Theorems 3.2–3.4 of Section 3 of Cheng,
Wu, and Xian (`arXiv:2507.22468v1`) on conjugate phase retrieval in `PW²_B`
(`MeasureTheory.IsPaleyWiener B`).

## Main declarations

* `Papers.arxiv_2507_22468.paleyWiener_conjugatePhaseEquiv_of_real_line`: McDonald's real-line
  conjugate phase retrieval lemma.
* `Papers.arxiv_2507_22468.paleyWiener_conjugatePhaseEquiv_of_shifted_fourB_samples` and
  `Papers.arxiv_2507_22468.paleyWiener_conjugatePhaseEquiv_of_fourB_samples`: four-times-Nyquist
  conjugate phase retrieval.
* `Papers.arxiv_2507_22468.paleyWiener_conjugatePhaseEquiv_of_twoRef_samples`: three-times-Nyquist
  two-reference-point conjugate phase retrieval via `twoReferenceGraph`.
* `Papers.arxiv_2507_22468.paleyWiener_conjugatePhaseEquiv_of_adj_samples`: three-times-Nyquist
  adjacent-order conjugate phase retrieval via `circulant12Int`.

## Source correspondence

* Section 3: Lemma 3.1, Theorem 3.2,
  Theorem 3.3, and Theorem 3.4 in
  `arXiv:2507.22468v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2507_22468

/-! ### Entire-Function Zero-Set Helpers and Real-Line Phase Alignment -/

/-- Schwarz reflection `z ↦ star (F (star z))` of an entire function `F : ℂ → ℂ` is entire. -/
theorem differentiable_schwarzReflect {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (fun z : ℂ ↦ star (F (star z))) := by
  intro z₀
  have hderiv := (hF (star z₀)).hasDerivAt
  refine HasDerivAt.differentiableAt (f' := star (deriv F (star z₀))) ?_
  rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv ⊢
  have hcont_conj : Continuous (star : ℂ → ℂ) := Complex.conjCLE.continuous
  have ht_conj : Filter.Tendsto (star : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Filter.Tendsto (star : ℂ → ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        simpa [star_zero] using hcont_conj.continuousAt (x := (0 : ℂ)) |>.tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have hcomp := hcont_conj.continuousAt.tendsto.comp (hderiv.comp ht_conj)
  refine hcomp.congr fun t ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, star_mul', star_inv₀, star_sub, star_add,
    star_star, mul_comm]

private lemma entire_eq_zero_of_real_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hreal : ∀ x : ℝ, F (x : ℂ) = 0) : ∀ z : ℂ, F z = 0 := by
  have han : AnalyticOnNhd ℂ F Set.univ := (Complex.analyticOnNhd_univ_iff_differentiable).mpr hF
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = 0 := by
    rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
    intro U h0U hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
    refine ⟨((ε / 2 : ℝ) : ℂ), hball ?_, hreal (ε / 2), ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      linarith
  intro z
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0)
    hfreq (Set.mem_univ z)

/-- The real zero set `{x : ℝ | F x = 0}` of a nonzero entire function `F : ℂ → ℂ` is countable. -/
theorem countable_real_zeros_of_entire_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hFne : ∃ z : ℂ, F z ≠ 0) : Set.Countable {x : ℝ | F (x : ℂ) = 0} := by
  have han : AnalyticOnNhd ℂ F Set.univ := (Complex.analyticOnNhd_univ_iff_differentiable).mpr hF
  have hcod : ∀ᶠ z in Filter.codiscreteWithin (Set.univ : Set ℂ), F z ≠ 0 := by
    rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h0 | hne
    · exfalso
      obtain ⟨z, hz⟩ := hFne
      exact hz (h0 (Set.mem_univ z))
    · exact hne
  have hdisc_C : IsDiscrete {z : ℂ | F z = 0} := by
    rw [isDiscrete_iff_nhdsNE]
    intro z _
    have hm := mem_codiscreteWithin.mp hcod z (Set.mem_univ z)
    have hsub : {w : ℂ | F w = 0} ⊆ Set.univ \ {w : ℂ | F w ≠ 0} :=
      fun w hw ↦ ⟨trivial, by simpa using hw⟩
    exact disjoint_iff.mp (hm.mono_right (Filter.principal_mono.mpr hsub))
  have hdisc_R : IsDiscrete {x : ℝ | F (x : ℂ) = 0} := by
    have hpre : {x : ℝ | F (x : ℂ) = 0} = ((↑) : ℝ → ℂ) ⁻¹' {z : ℂ | F z = 0} := rfl
    rw [hpre]
    exact hdisc_C.preimage Complex.continuous_ofReal.continuousOn Complex.ofReal_injective
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc_R

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma complex_mul_star_add_star_mul (a b : ℂ) :
    a * star b + star a * b = (((‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 : ℝ) : ℂ)) := by
  rw [Complex.ofReal_sub, Complex.ofReal_add, ← complex_mul_star_self a, ← complex_mul_star_self b,
    ← complex_mul_star_self (a - b), star_sub]
  ring

private lemma mul_star_eq_or_eq_conj_of_norm_eq {a b c d : ℂ}
    (ha : ‖a‖ = ‖c‖) (hb : ‖b‖ = ‖d‖) (hab : ‖a - b‖ = ‖c - d‖) :
    a * star b = c * star d ∨ a * star b = star c * d := by
  have hsum : a * star b + star a * b = c * star d + star c * d := by
    rw [complex_mul_star_add_star_mul, complex_mul_star_add_star_mul, ha, hb, hab]
  have hprod : (a * star b) * (star a * b) = (c * star d) * (star c * d) := by
    calc (a * star b) * (star a * b) = (a * star a) * (b * star b) := by ring
      _ = ((‖a‖ ^ 2 : ℝ) : ℂ) * ((‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [complex_mul_star_self a, complex_mul_star_self b]
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖d‖ ^ 2 : ℝ) : ℂ) := by rw [ha, hb]
      _ = (c * star c) * (d * star d) := by
          rw [complex_mul_star_self c, complex_mul_star_self d]
      _ = (c * star d) * (star c * d) := by ring
  have hfac : (a * star b - c * star d) * (a * star b - star c * d) = 0 := by
    linear_combination (a * star b) * hsum - hprod
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (sub_eq_zero.mp h2)

private lemma exists_exp_I_mul_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ α : ℝ, Complex.exp (Complex.I * (α : ℂ)) = u := by
  obtain ⟨α, hα⟩ := (Complex.norm_eq_one_iff u).mp hu
  exact ⟨α, by simpa [mul_comm] using hα⟩

/-- Core phase-alignment step in `PW²_B`: if `0 < B`, `0 < c ≤ (2B)⁻¹`, and continuous
`f, g ∈ PW²_B` satisfy `‖f x‖ = ‖g x‖` and `f (x + c) * star (f x) = g (x + c) * star (g x)` for
all `x ∈ ℝ`, then `f = e^{iα} g` for some `α ∈ ℝ`. -/
theorem paleyWiener_phaseEquiv_of_mul_star_eq {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hcB : c ≤ 1 / (2 * B)) {f g : ℝ → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pw : IsPaleyWiener B f) (hg_pw : IsPaleyWiener B g)
    (hnorm : ∀ x : ℝ, ‖f x‖ = ‖g x‖)
    (hcross : ∀ x : ℝ, f (x + c) * star (f x) = g (x + c) * star (g x)) :
    ∃ α : ℝ, ∀ x : ℝ, f x = Complex.exp (Complex.I * (α : ℂ)) * g x := by
  by_cases hf0 : ∀ x : ℝ, f x = 0
  · refine ⟨0, fun x ↦ ?_⟩
    have hg0 : g x = 0 := norm_eq_zero.mp (by rw [← hnorm x, hf0 x, norm_zero])
    simp [hf0 x, hg0]
  · push Not at hf0
    obtain ⟨x_ne, hx_ne⟩ := hf0
    obtain ⟨F, hF_diff, hF_eq, -⟩ := hf_pw.exists_entire_extension hB.le hf_cont
    have hZ_cnt : Set.Countable {x : ℝ | f x = 0} := by
      have heq : {x : ℝ | f x = 0} = {x : ℝ | F (x : ℂ) = 0} := by ext x; simp [hF_eq]
      rw [heq]
      exact countable_real_zeros_of_entire_ne_zero hF_diff ⟨(x_ne : ℂ), by rwa [hF_eq]⟩
    have hratio : ∀ x : ℝ, f (x + c) * g x = g (x + c) * f x := by
      have hne_eq : ∀ x : ℝ, f x ≠ 0 → f (x + c) * g x = g (x + c) * f x := by
        intro x hfx
        have hmul : (f (x + c) * g x - g (x + c) * f x) * star (f x) = 0 := by
          have hfx_sq : f x * star (f x) = g x * star (g x) := by
            rw [complex_mul_star_self, complex_mul_star_self, hnorm x]
          calc (f (x + c) * g x - g (x + c) * f x) * star (f x)
              = (f (x + c) * star (f x)) * g x - g (x + c) * (f x * star (f x)) := by ring
            _ = (g (x + c) * star (g x)) * g x - g (x + c) * (g x * star (g x)) := by
                rw [hcross x, hfx_sq]
            _ = 0 := by ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by simpa using hfx))
      have hdense : Dense {x : ℝ | f x ≠ 0} := by
        intro x
        rw [Metric.mem_closure_iff]
        intro ε hε
        by_contra hnone
        push Not at hnone
        have hsub : Set.Ioo (x - ε) (x + ε) ⊆ {y : ℝ | f y = 0} := by
          intro y hy
          by_contra hyne
          have hlt := hnone y hyne
          rw [Real.dist_eq] at hlt
          have habs : |x - y| < ε := abs_lt.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
          linarith
        have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo (x - ε) (x + ε)) :=
          isOpen_Ioo.measure_pos volume ⟨x, by constructor <;> linarith⟩
        exact hpos.ne' ((hZ_cnt.mono hsub).measure_zero volume)
      exact congrFun (((hf_cont.comp (continuous_id.add continuous_const)).mul hg_cont).ext_on
        hdense ((hg_cont.comp (continuous_id.add continuous_const)).mul hf_cont)
        fun x hx ↦ hne_eq x hx)
    have hbad_cnt : (⋃ n : ℤ, {x : ℝ | f (x + (n : ℝ) * c) = 0}).Countable :=
      Set.countable_iUnion fun n ↦ hZ_cnt.preimage (add_left_injective ((n : ℝ) * c))
    have hex_x₀ : ∃ x₀ : ℝ, ∀ n : ℤ, f (x₀ + (n : ℝ) * c) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact Cardinal.not_countable_real (hbad_cnt.mono fun x _ ↦ Set.mem_iUnion.mpr (hall x))
    obtain ⟨x₀, hx₀⟩ := hex_x₀
    have hfx₀ : f x₀ ≠ 0 := by simpa using hx₀ 0
    set u : ℂ := g x₀ / f x₀
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_div, ← hnorm x₀, div_self (norm_ne_zero_iff.mpr hfx₀)]
    have hstep : ∀ n : ℤ, g (x₀ + (n : ℝ) * c) = u * f (x₀ + (n : ℝ) * c) ↔
        g (x₀ + ((n + 1 : ℤ) : ℝ) * c) = u * f (x₀ + ((n + 1 : ℤ) : ℝ) * c) := by
      intro n
      have hshift : x₀ + ((n + 1 : ℤ) : ℝ) * c = (x₀ + (n : ℝ) * c) + c := by push_cast; ring
      rw [hshift]
      have hr := hratio (x₀ + (n : ℝ) * c)
      have hfn : f (x₀ + (n : ℝ) * c) ≠ 0 := hx₀ n
      have hfn1 : f (x₀ + (n : ℝ) * c + c) ≠ 0 := by rw [← hshift]; exact hx₀ (n + 1)
      constructor
      · intro hn
        exact mul_right_cancel₀ hfn (by rw [← hr, hn]; ring)
      · intro hn1
        exact mul_left_cancel₀ hfn1 (by rw [hr, hn1]; ring)
    have hlattice : ∀ n : ℤ, g (x₀ + (n : ℝ) * c) = u * f (x₀ + (n : ℝ) * c) := fun n ↦
      Int.induction_on n (by simp [u, div_mul_cancel₀ _ hfx₀])
        (fun k hk ↦ (hstep k).mp hk)
        (fun k hk ↦ (hstep (-(k : ℤ) - 1)).mpr (by simpa [sub_add_cancel] using hk))
    set B' : ℝ := 1 / (2 * c)
    have hB' : 0 < B' := by positivity
    have hBB' : B ≤ B' := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * c)]
      have h := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp hcB
      linarith
    have hzero := paleyWiener_eq_zero_of_shifted_samples_eq_zero hB' x₀
      (hg_cont.sub (continuous_const.mul hf_cont))
      ((hg_pw.mono hBB').sub ((hf_pw.mono hBB').smul u)) fun n ↦ by
        change g (x₀ + (n : ℝ) / (2 * B')) - u * f (x₀ + (n : ℝ) / (2 * B')) = 0
        rw [show (n : ℝ) / (2 * B') = (n : ℝ) * c by simp only [B']; field_simp [hc.ne'],
          sub_eq_zero]
        exact hlattice n
    obtain ⟨α, hα⟩ := exists_exp_I_mul_of_norm_eq_one (by simp [hu_norm] : ‖u⁻¹‖ = 1)
    refine ⟨α, fun x ↦ ?_⟩
    have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    have hgx : g x = u * f x := sub_eq_zero.mp (hzero x)
    rw [hα, hgx, inv_mul_cancel_left₀ hu_ne]

/-! ### McDonald's Real-Line Uniqueness Lemma -/

/-- **McDonald's conjugate phase retrieval uniqueness lemma on `ℝ`**:
if `0 < B`, `0 < c ≤ (2B)⁻¹`, and continuous `f, g ∈ PW²_B` satisfy `‖f x‖ = ‖g x‖` and
`‖f (x + c) - f x‖ = ‖g (x + c) - g x‖` for all `x ∈ ℝ`, then `ConjugatePhaseEquiv f g`. -/
theorem paleyWiener_conjugatePhaseEquiv_of_real_line {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hcB : c ≤ 1 / (2 * B)) {f g : ℝ → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pw : IsPaleyWiener B f) (hg_pw : IsPaleyWiener B g)
    (hnorm : ∀ x : ℝ, ‖f x‖ = ‖g x‖)
    (hdiff : ∀ x : ℝ, ‖f (x + c) - f x‖ = ‖g (x + c) - g x‖) :
    ConjugatePhaseEquiv f g := by
  rw [conjugatePhaseEquiv_iff]
  obtain ⟨F, hF_diff, hF_eq, -⟩ := hf_pw.exists_entire_extension hB.le hf_cont
  obtain ⟨G, hG_diff, hG_eq, -⟩ := hg_pw.exists_entire_extension hB.le hg_cont
  let Fs : ℂ → ℂ := fun z ↦ star (F (star z))
  let Gs : ℂ → ℂ := fun z ↦ star (G (star z))
  have hshift : Differentiable ℂ (fun z : ℂ ↦ z + (c : ℂ)) :=
    differentiable_id.add (differentiable_const _)
  let Hf : ℂ → ℂ := fun z ↦ F (z + (c : ℂ)) * Fs z - Fs (z + (c : ℂ)) * F z
  let Hg : ℂ → ℂ := fun z ↦ G (z + (c : ℂ)) * Gs z - Gs (z + (c : ℂ)) * G z
  have hHf_diff : Differentiable ℂ Hf :=
    ((hF_diff.comp hshift).mul (differentiable_schwarzReflect hF_diff)).sub
      (((differentiable_schwarzReflect hF_diff).comp hshift).mul hF_diff)
  have hHg_diff : Differentiable ℂ Hg :=
    ((hG_diff.comp hshift).mul (differentiable_schwarzReflect hG_diff)).sub
      (((differentiable_schwarzReflect hG_diff).comp hshift).mul hG_diff)
  have hHf_real : ∀ x : ℝ, Hf (x : ℂ) = f (x + c) * star (f x) - star (f (x + c)) * f x :=
    fun x ↦ by
      simp only [Hf, Fs, ← Complex.ofReal_add, Complex.star_def, Complex.conj_ofReal, hF_eq]
  have hHg_real : ∀ x : ℝ, Hg (x : ℂ) = g (x + c) * star (g x) - star (g (x + c)) * g x :=
    fun x ↦ by
      simp only [Hg, Gs, ← Complex.ofReal_add, Complex.star_def, Complex.conj_ofReal, hG_eq]
  have hprod_real : ∀ x : ℝ, (Hf (x : ℂ) - Hg (x : ℂ)) * (Hf (x : ℂ) + Hg (x : ℂ)) = 0 := by
    intro x
    rw [hHf_real, hHg_real]
    rcases mul_star_eq_or_eq_conj_of_norm_eq (hnorm (x + c)) (hnorm x) (hdiff x) with h1 | h2
    · have h1s : star (f (x + c)) * f x = star (g (x + c)) * g x := by
        simpa [star_mul', mul_comm] using congrArg star h1
      rw [h1, h1s, sub_self, zero_mul]
    · have h2s : star (f (x + c)) * f x = g (x + c) * star (g x) := by
        simpa [star_mul', mul_comm] using congrArg star h2
      rw [h2, h2s]; ring
  have hprod_zero := entire_eq_zero_of_real_eq_zero
    ((hHf_diff.sub hHg_diff).mul (hHf_diff.add hHg_diff)) hprod_real
  have hpol : ∀ x : ℝ,
      f (x + c) * star (f x) + star (f (x + c)) * f x =
        g (x + c) * star (g x) + star (g (x + c)) * g x := fun x ↦ by
    rw [complex_mul_star_add_star_mul, complex_mul_star_add_star_mul,
      hnorm (x + c), hnorm x, hdiff x]
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero
      ((Complex.analyticOnNhd_univ_iff_differentiable).mpr (hHf_diff.sub hHg_diff))
      ((Complex.analyticOnNhd_univ_iff_differentiable).mpr (hHf_diff.add hHg_diff))
      (fun z _ ↦ hprod_zero z) isPreconnected_univ with hsub0 | hadd0
  · have hcross : ∀ x : ℝ, f (x + c) * star (f x) = g (x + c) * star (g x) := fun x ↦ by
      have h1 : Hf (x : ℂ) - Hg (x : ℂ) = 0 := hsub0 (x : ℂ) (Set.mem_univ _)
      rw [hHf_real, hHg_real] at h1
      linear_combination (h1 + hpol x) / 2
    obtain ⟨α, hα⟩ := paleyWiener_phaseEquiv_of_mul_star_eq hB hc hcB hf_cont hg_cont hf_pw hg_pw
      hnorm hcross
    exact ⟨α, Or.inl hα⟩
  · have hcross : ∀ x : ℝ,
        f (x + c) * star (f x) = star (g (x + c)) * star (star (g x)) := fun x ↦ by
      have h1 : Hf (x : ℂ) + Hg (x : ℂ) = 0 := hadd0 (x : ℂ) (Set.mem_univ _)
      rw [hHf_real, hHg_real] at h1
      rw [star_involutive]
      linear_combination (h1 + hpol x) / 2
    have hsg_cont : Continuous (fun x : ℝ ↦ star (g x)) :=
      Complex.conjCLE.continuous.comp hg_cont
    obtain ⟨α, hα⟩ := paleyWiener_phaseEquiv_of_mul_star_eq hB hc hcB hf_cont hsg_cont hf_pw
      hg_pw.conj (fun x ↦ by rw [norm_star]; exact hnorm x) hcross
    exact ⟨α, Or.inr hα⟩

/-! ### Four-Times-Nyquist Conjugate Phase Retrieval -/

/-- **Shifted four-times-Nyquist conjugate phase retrieval**:
if `0 < B`, `0 < c ≤ (2B)⁻¹`, `x₀ ∈ ℝ`, and continuous `f, g ∈ PW²_B` have equal absolute moduli
`‖f(x₀ + n/(4B))‖ = ‖g(x₀ + n/(4B))‖` and equal relative moduli
`‖f(x₀ + n/(4B) + c) - f(x₀ + n/(4B))‖ = ‖g(x₀ + n/(4B) + c) - g(x₀ + n/(4B))‖` for all `n ∈ ℤ`,
then `ConjugatePhaseEquiv f g`. -/
theorem paleyWiener_conjugatePhaseEquiv_of_shifted_fourB_samples {B c : ℝ} (hB : 0 < B)
    (hc : 0 < c) (hcB : c ≤ 1 / (2 * B)) (x₀ : ℝ) {f g : ℝ → ℂ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pw : IsPaleyWiener B f) (hg_pw : IsPaleyWiener B g)
    (hnorm : ∀ n : ℤ, ‖f (x₀ + (n : ℝ) / (4 * B))‖ = ‖g (x₀ + (n : ℝ) / (4 * B))‖)
    (hdiff : ∀ n : ℤ,
      ‖f (x₀ + (n : ℝ) / (4 * B) + c) - f (x₀ + (n : ℝ) / (4 * B))‖ =
        ‖g (x₀ + (n : ℝ) / (4 * B) + c) - g (x₀ + (n : ℝ) / (4 * B))‖) :
    ConjugatePhaseEquiv f g := by
  have hnorm_all : ∀ x : ℝ, ‖f x‖ = ‖g x‖ :=
    paleyWiener_norm_eq_of_shifted_samples_eq hB x₀ hf_cont hg_cont hf_pw hg_pw hnorm
  have hdiff_all : ∀ x : ℝ, ‖f (x + c) - f x‖ = ‖g (x + c) - g x‖ :=
    paleyWiener_norm_eq_of_shifted_samples_eq hB x₀
      ((hf_cont.comp (continuous_id.add continuous_const)).sub hf_cont)
      ((hg_cont.comp (continuous_id.add continuous_const)).sub hg_cont)
      ((isPaleyWiener_comp_add_right hf_pw c).sub hf_pw)
      ((isPaleyWiener_comp_add_right hg_pw c).sub hg_pw) hdiff
  exact paleyWiener_conjugatePhaseEquiv_of_real_line hB hc hcB hf_cont hg_cont hf_pw hg_pw
    hnorm_all hdiff_all

/-- **Four-times-Nyquist conjugate phase retrieval**:
unshifted (`x₀ = 0`) specialization of
`paleyWiener_conjugatePhaseEquiv_of_shifted_fourB_samples`. -/
theorem paleyWiener_conjugatePhaseEquiv_of_fourB_samples {B c : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hcB : c ≤ 1 / (2 * B)) {f g : ℝ → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pw : IsPaleyWiener B f) (hg_pw : IsPaleyWiener B g)
    (hnorm : ∀ n : ℤ, ‖f ((n : ℝ) / (4 * B))‖ = ‖g ((n : ℝ) / (4 * B))‖)
    (hdiff : ∀ n : ℤ,
      ‖f ((n : ℝ) / (4 * B) + c) - f ((n : ℝ) / (4 * B))‖ =
        ‖g ((n : ℝ) / (4 * B) + c) - g ((n : ℝ) / (4 * B))‖) :
    ConjugatePhaseEquiv f g :=
  paleyWiener_conjugatePhaseEquiv_of_shifted_fourB_samples hB hc hcB 0 hf_cont hg_cont hf_pw hg_pw
    (by simpa using hnorm) (by simpa using hdiff)

/-! ### Three-Times-Nyquist Conjugate Phase Retrieval -/

/-- **Two-reference-point conjugate phase retrieval in `PW²_B`**: let `0 < B`, `x₀ ∈ ℝ`, and
continuous `f, g ∈ PW²_B`. If there exist `k, l ∈ ℤ` such that `f(x₀ + k/(2B))` and
`f(x₀ + l/(2B))` are non-collinear (which automatically forces `k ≠ l`), and `f, g` have matching
absolute moduli on `x₀ + (2B)⁻¹ ℤ` together with matching relative moduli to both reference points
`k` and `l`, then `ConjugatePhaseEquiv f g`. -/
theorem paleyWiener_conjugatePhaseEquiv_of_twoRef_samples {B : ℝ} (hB : 0 < B) (x₀ : ℝ)
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pw : IsPaleyWiener B f) (hg_pw : IsPaleyWiener B g)
    {k l : ℤ}
    (hnc : NonCollinear (f (x₀ + (k : ℝ) / (2 * B))) (f (x₀ + (l : ℝ) / (2 * B))))
    (hnorm : ∀ n : ℤ, ‖f (x₀ + (n : ℝ) / (2 * B))‖ = ‖g (x₀ + (n : ℝ) / (2 * B))‖)
    (href_k : ∀ n : ℤ,
      ‖f (x₀ + (n : ℝ) / (2 * B)) - f (x₀ + (k : ℝ) / (2 * B))‖ =
        ‖g (x₀ + (n : ℝ) / (2 * B)) - g (x₀ + (k : ℝ) / (2 * B))‖)
    (href_l : ∀ n : ℤ,
      ‖f (x₀ + (n : ℝ) / (2 * B)) - f (x₀ + (l : ℝ) / (2 * B))‖ =
        ‖g (x₀ + (n : ℝ) / (2 * B)) - g (x₀ + (l : ℝ) / (2 * B))‖) :
    ConjugatePhaseEquiv f g := by
  let sf : ℤ → ℂ := fun n ↦ f (x₀ + (n : ℝ) / (2 * B))
  let sg : ℤ → ℂ := fun n ↦ g (x₀ + (n : ℝ) / (2 * B))
  have hkl : k ≠ l := by
    rintro rfl
    exact (nonCollinear_iff _ _).mp hnc rfl
  have hdiff_graph :
      ∀ {n m : ℤ}, (twoReferenceGraph k l).Adj n m → ‖sf n - sf m‖ = ‖sg n - sg m‖ := by
    intro n m hnm
    rw [twoReferenceGraph_adj_iff] at hnm
    rcases hnm.2 with rfl | rfl | rfl | rfl
    · rw [norm_sub_rev (sf n), norm_sub_rev (sg n)]
      exact href_k m
    · rw [norm_sub_rev (sf n), norm_sub_rev (sg n)]
      exact href_l m
    · exact href_k n
    · exact href_l n
  have hcpe := conjugatePhaseEquiv_of_twoReferenceGraph (f := sf) (g := sg) hkl hnc hnorm
    hdiff_graph
  rw [conjugatePhaseEquiv_iff] at hcpe ⊢
  obtain ⟨α, h | h⟩ := hcpe
  · refine ⟨α, Or.inl ?_⟩
    exact paleyWiener_eq_of_shifted_samples_eq hB x₀ hf_cont (continuous_const.mul hg_cont)
      hf_pw (hg_pw.smul _) h
  · refine ⟨α, Or.inr ?_⟩
    exact paleyWiener_eq_of_shifted_samples_eq hB x₀ hf_cont
      (continuous_const.mul (Complex.conjCLE.continuous.comp hg_cont))
      hf_pw (hg_pw.conj.smul _) h

/-- **Adjacent first- and second-order neighbor conjugate phase retrieval in `PW²_B`**: let `0 < B`,
`x₀ ∈ ℝ`, and continuous `f, g ∈ PW²_B`. If every consecutive sample pair `f(x₀ + (n+1)/(2B))` and
`f(x₀ + n/(2B))` is non-collinear and `f, g` have matching absolute moduli and step-1 and step-2
relative moduli on `x₀ + (2B)⁻¹ ℤ`, then `ConjugatePhaseEquiv f g`. -/
theorem paleyWiener_conjugatePhaseEquiv_of_adj_samples {B : ℝ} (hB : 0 < B) (x₀ : ℝ)
    {f g : ℝ → ℂ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pw : IsPaleyWiener B f) (hg_pw : IsPaleyWiener B g)
    (hnc : ∀ n : ℤ,
      NonCollinear (f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (f (x₀ + (n : ℝ) / (2 * B))))
    (hnorm : ∀ n : ℤ, ‖f (x₀ + (n : ℝ) / (2 * B))‖ = ‖g (x₀ + (n : ℝ) / (2 * B))‖)
    (hstep1 : ∀ n : ℤ,
      ‖f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) - f (x₀ + (n : ℝ) / (2 * B))‖ =
        ‖g (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) - g (x₀ + (n : ℝ) / (2 * B))‖)
    (hstep2 : ∀ n : ℤ,
      ‖f (x₀ + ((n + 2 : ℤ) : ℝ) / (2 * B)) - f (x₀ + (n : ℝ) / (2 * B))‖ =
        ‖g (x₀ + ((n + 2 : ℤ) : ℝ) / (2 * B)) - g (x₀ + (n : ℝ) / (2 * B))‖) :
    ConjugatePhaseEquiv f g := by
  let sf : ℤ → ℂ := fun n ↦ f (x₀ + (n : ℝ) / (2 * B))
  let sg : ℤ → ℂ := fun n ↦ g (x₀ + (n : ℝ) / (2 * B))
  have hdiff_graph : ∀ {n m : ℤ}, circulant12Int.Adj n m → ‖sf n - sf m‖ = ‖sg n - sg m‖ := by
    intro n m hnm
    rw [circulant12Int_adj_iff] at hnm
    rcases hnm.2 with h | h | h | h
    · have hm : m = n + 1 := by omega
      subst hm
      rw [norm_sub_rev (sf n), norm_sub_rev (sg n)]
      exact hstep1 n
    · have hn : n = m + 1 := by omega
      subst hn
      exact hstep1 m
    · have hm : m = n + 2 := by omega
      subst hm
      rw [norm_sub_rev (sf n), norm_sub_rev (sg n)]
      exact hstep2 n
    · have hn : n = m + 2 := by omega
      subst hn
      exact hstep2 m
  have hcpe := conjugatePhaseEquiv_of_circulant12Int (f := sf) (g := sg)
    (fun n ↦ (hnc n).symm) hnorm hdiff_graph
  rw [conjugatePhaseEquiv_iff] at hcpe ⊢
  obtain ⟨α, h | h⟩ := hcpe
  · refine ⟨α, Or.inl ?_⟩
    exact paleyWiener_eq_of_shifted_samples_eq hB x₀ hf_cont (continuous_const.mul hg_cont)
      hf_pw (hg_pw.smul _) h
  · refine ⟨α, Or.inr ?_⟩
    exact paleyWiener_eq_of_shifted_samples_eq hB x₀ hf_cont
      (continuous_const.mul (Complex.conjCLE.continuous.comp hg_cont))
      hf_pw (hg_pw.conj.smul _) h

end Papers.arxiv_2507_22468

end
