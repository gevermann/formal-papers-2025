module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import Papers.arxiv_2507_22468.PaleyWienerCpr

import Mathlib.Analysis.Real.Cardinality

/-!
# Generic Adjacent Non-Collinearity, Counterexample, and Real-Valued Sign Retrieval in `PW²_B`

This module formalizes Remark 3.5 and Proposition 3.7
of Section 3 of Cheng, Wu, and Xian (`arXiv:2507.22468v1`):

## Main declarations

* `Papers.arxiv_2507_22468.ae_nonCollinear_shifted_lattice_of_not_realUpToPhase`: repaired
  almost-everywhere adjacent non-collinearity on shifted Nyquist lattices `x₀ + (2B)⁻¹ ℤ` for
  continuous signals `f ∈ PW²_B` satisfying `¬ IsRealUpToPhase f`.
* `Papers.arxiv_2507_22468.erratum_remark35_real_sinc_counterexample`: real-valued sinc
  counterexample showing the necessity of `¬ IsRealUpToPhase f`.
* `Papers.arxiv_2507_22468.exists_paleyWiener_adj_witness`: joint intended-domain non-vacuity
  witness for two-reference and adjacent-order conjugate phase retrieval in `PW²_B`.
* `Papers.arxiv_2507_22468.paleyWiener_real_sign_of_adj_samples` and
  `Papers.arxiv_2507_22468.exists_paleyWiener_real_nonvanishing_witness`: sign retrieval at twice
  the Nyquist rate for real-valued signals in `PW²_B` and joint nonvanishing witness.

## Source correspondence

* Section 3: Remark 3.5 and Proposition 3.7 in `arXiv:2507.22468v1`.

## Formalization Notes

Remark 3.5 omits the hypothesis that `f` is not real-valued up to a unimodular constant; for
real-valued nonzero signals such as `f(x) = sinc(2Bx) ∈ PW²_B`,
`f(· + c) conj(f) - f conj(f(· + c))` vanishes identically. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal

namespace Papers.arxiv_2507_22468

/-! ### Repaired Almost-Everywhere Genericity, Counterexample, and Witness -/

/-- **Almost-everywhere adjacent non-collinearity on shifted Nyquist lattices**: if `0 < B` and a
continuous `f ∈ PW²_B` satisfies `¬ IsRealUpToPhase f`, then the set of shift offsets `x₀ ∈ ℝ`
where adjacent Nyquist samples `f(x₀ + (n+1)/(2B))` and `f(x₀ + n/(2B))` fail to be non-collinear
for some `n ∈ ℤ` is countable (and hence has Lebesgue measure zero). -/
theorem ae_nonCollinear_shifted_lattice_of_not_realUpToPhase {B : ℝ} (hB : 0 < B)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_pw : IsPaleyWiener B f)
    (hnot : ¬ IsRealUpToPhase f) :
    Set.Countable {x₀ : ℝ | ¬ ∀ n : ℤ,
      NonCollinear (f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (f (x₀ + (n : ℝ) / (2 * B)))} ∧
    ∀ᵐ x₀ ∂volume, ∀ n : ℤ,
      NonCollinear (f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (f (x₀ + (n : ℝ) / (2 * B))) := by
  set c : ℝ := 1 / (2 * B)
  have hc : 0 < c := by positivity
  obtain ⟨F, hF_diff, hF_eq, -⟩ := hf_pw.exists_entire_extension hB.le hf_cont
  let Fs : ℂ → ℂ := fun z ↦ star (F (star z))
  have hFs_diff : Differentiable ℂ Fs := differentiable_schwarzReflect hF_diff
  let H : ℂ → ℂ := fun z ↦ F (z + (c : ℂ)) * Fs z - F z * Fs (z + (c : ℂ))
  have hH_diff : Differentiable ℂ H := by
    have hshift : Differentiable ℂ (fun z : ℂ ↦ z + (c : ℂ)) :=
      differentiable_id.add (differentiable_const _)
    exact ((hF_diff.comp hshift).mul hFs_diff).sub (hF_diff.mul (hFs_diff.comp hshift))
  have hH_real : ∀ x : ℝ, H (x : ℂ) = f (x + c) * star (f x) - f x * star (f (x + c)) :=
    fun x ↦ by
      simp only [H, Fs, ← Complex.ofReal_add, Complex.star_def, Complex.conj_ofReal, hF_eq]
  have hH_ne : ∃ z : ℂ, H z ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcross : ∀ x : ℝ, f (x + c) * star (f x) = star (f (x + c)) * star (star (f x)) := by
      intro x
      have hx := hall (x : ℂ)
      rw [hH_real, sub_eq_zero, mul_comm (f x)] at hx
      simpa only [star_star] using hx
    obtain ⟨α, hα⟩ := paleyWiener_phaseEquiv_of_mul_star_eq hB hc le_rfl hf_cont
      (Complex.conjCLE.continuous.comp hf_cont) hf_pw hf_pw.conj
      (fun x ↦ (norm_star (f x)).symm) hcross
    apply hnot
    rw [isRealUpToPhase_iff]
    refine ⟨α / 2, fun x ↦ (Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ))) * f x).re,
      fun x ↦ ?_⟩
    set w : ℂ := Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ))) * f x
    have hw_real : star w = w := by
      have hconj_exp : star (Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ)))) =
          Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp [Complex.conj_ofReal, map_ofNat]
      have hexp_mul : Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * (α : ℂ))) =
          Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hsf : star (f x) = Complex.exp (-(Complex.I * (α : ℂ))) * f x := by
        have hx : f x = Complex.exp (Complex.I * (α : ℂ)) * star (f x) := hα x
        calc star (f x) = Complex.exp (-(Complex.I * (α : ℂ))) *
              (Complex.exp (Complex.I * (α : ℂ)) * star (f x)) := by
              rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
          _ = Complex.exp (-(Complex.I * (α : ℂ))) * f x := by rw [← hx]
      calc star w = star (Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ)))) * star (f x) := by
            simp only [w, star_mul', mul_comm]
        _ = Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
              (Complex.exp (-(Complex.I * (α : ℂ))) * f x) := by rw [hconj_exp, hsf]
        _ = (Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * (α : ℂ)))) * f x := by ring
        _ = w := by rw [hexp_mul]
    have hw_im : w.im = 0 := by
      have him := congrArg Complex.im hw_real
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hw_eq : (w.re : ℂ) = w := Complex.ext rfl (by simp [hw_im])
    rw [hw_eq]
    simp only [w, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hZ_cnt : Set.Countable {x : ℝ | H (x : ℂ) = 0} :=
    countable_real_zeros_of_entire_ne_zero hH_diff hH_ne
  have hbad_cnt : Set.Countable {x₀ : ℝ | ¬ ∀ n : ℤ,
      NonCollinear (f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (f (x₀ + (n : ℝ) / (2 * B)))} := by
    have hsub : {x₀ : ℝ | ¬ ∀ n : ℤ,
        NonCollinear (f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (f (x₀ + (n : ℝ) / (2 * B)))} ⊆
        ⋃ n : ℤ, (fun x₀ : ℝ ↦ x₀ + (n : ℝ) / (2 * B)) ⁻¹' {x : ℝ | H (x : ℂ) = 0} := by
      intro x₀ hx₀
      push Not at hx₀
      obtain ⟨n, hn⟩ := hx₀
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change H ((x₀ + (n : ℝ) / (2 * B) : ℝ) : ℂ) = 0
      rw [hH_real, sub_eq_zero,
        show x₀ + (n : ℝ) / (2 * B) + c = x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B) by
          simp only [c]; push_cast; ring]
      rwa [nonCollinear_iff, not_not] at hn
    exact (Set.countable_iUnion fun n : ℤ ↦ hZ_cnt.preimage (add_left_injective _)).mono hsub
  exact ⟨hbad_cnt, ae_iff.mpr (hbad_cnt.measure_zero volume)⟩

/-- **Real-valued sinc counterexample to unguarded non-collinearity**: for every `0 < B`, the
real-valued normalized sinc function `f x = (normalizedSinc (2 * B * x) : ℂ)` is continuous,
nonzero (`f 0 = 1`), and belongs to `PW²_B`, yet adjacent non-collinearity fails at every shift
`x₀ ∈ ℝ` and every index `n ∈ ℤ`. -/
theorem erratum_remark35_real_sinc_counterexample {B : ℝ} (hB : 0 < B) :
    let f : ℝ → ℂ := fun x ↦ (normalizedSinc (2 * B * x) : ℂ)
    Continuous f ∧ f 0 = 1 ∧ IsPaleyWiener B f ∧
      ∀ (x₀ : ℝ) (n : ℤ),
        ¬ NonCollinear (f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (f (x₀ + (n : ℝ) / (2 * B))) := by
  intro f
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp
      (continuous_normalizedSinc.comp (continuous_const.mul continuous_id))
  have hf_pw : IsPaleyWiener B f := by
    simpa only [f, sub_zero, Int.cast_zero] using isPaleyWiener_normalizedSinc_shift hB 0 0
  refine ⟨hf_cont, by simp [f], hf_pw, fun x₀ n hnc ↦ ?_⟩
  rw [nonCollinear_iff] at hnc
  apply hnc
  simp only [f, Complex.star_def, Complex.conj_ofReal]
  ring

/-- **Joint non-vacuity witness for two-reference and adjacent-sample retrieval**:
for every `0 < B`, there exist a continuous function `f ∈ PW²_B` and a shift `x₀ ∈ ℝ` such that
every consecutive sample pair `f(x₀ + (n+1)/(2B))` and `f(x₀ + n/(2B))` is non-collinear. -/
theorem exists_paleyWiener_adj_witness {B : ℝ} (hB : 0 < B) :
    ∃ (f : ℝ → ℂ) (x₀ : ℝ), Continuous f ∧ IsPaleyWiener B f ∧
      ∀ n : ℤ,
        NonCollinear (f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (f (x₀ + (n : ℝ) / (2 * B))) := by
  let f₁ : ℝ → ℂ := fun x ↦ (normalizedSinc (2 * B * (x - 0) - (0 : ℤ)) : ℂ)
  let f₂ : ℝ → ℂ := fun x ↦ (normalizedSinc (2 * B * (x - 0) - (1 : ℤ)) : ℂ)
  let f : ℝ → ℂ := fun x ↦ f₁ x + Complex.I * f₂ x
  have hf₁_cont : Continuous f₁ :=
    Complex.continuous_ofReal.comp
      (continuous_normalizedSinc.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const))
  have hf₂_cont : Continuous f₂ :=
    Complex.continuous_ofReal.comp
      (continuous_normalizedSinc.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const))
  have hf_cont : Continuous f := hf₁_cont.add (continuous_const.mul hf₂_cont)
  have hf_pw : IsPaleyWiener B f :=
    (isPaleyWiener_normalizedSinc_shift hB 0 0).add
      ((isPaleyWiener_normalizedSinc_shift hB 0 1).smul Complex.I)
  have hsn1 : normalizedSinc (-1 : ℝ) = 0 := by
    simpa using normalizedSinc_int_eq_zero (n := (-1 : ℤ)) (by decide)
  have hs1 : normalizedSinc (1 : ℝ) = 0 := by
    simpa using normalizedSinc_int_eq_zero (n := (1 : ℤ)) (by decide)
  have hf0 : f 0 = 1 := by
    have ha1 : 2 * B * ((0 : ℝ) - 0) - ((0 : ℤ) : ℝ) = 0 := by ring
    have ha2 : 2 * B * ((0 : ℝ) - 0) - ((1 : ℤ) : ℝ) = -1 := by ring
    change (normalizedSinc (2 * B * ((0 : ℝ) - 0) - ((0 : ℤ) : ℝ)) : ℂ) +
      Complex.I * (normalizedSinc (2 * B * ((0 : ℝ) - 0) - ((1 : ℤ) : ℝ)) : ℂ) = 1
    rw [ha1, ha2, normalizedSinc_zero, hsn1]
    simp
  have hf1 : f (1 / (2 * B)) = Complex.I := by
    have h2B : (2 * B : ℝ) ≠ 0 := by positivity
    have ha1 : 2 * B * (1 / (2 * B) - 0) - ((0 : ℤ) : ℝ) = 1 := by field_simp [h2B]; ring
    have ha2 : 2 * B * (1 / (2 * B) - 0) - ((1 : ℤ) : ℝ) = 0 := by field_simp [h2B]; ring
    change (normalizedSinc (2 * B * (1 / (2 * B) - 0) - ((0 : ℤ) : ℝ)) : ℂ) +
      Complex.I * (normalizedSinc (2 * B * (1 / (2 * B) - 0) - ((1 : ℤ) : ℝ)) : ℂ) = Complex.I
    rw [ha1, ha2, hs1, normalizedSinc_zero]
    simp
  have hnot : ¬ IsRealUpToPhase f := by
    rw [exists_nonCollinear_of_not_realUpToPhase]
    refine ⟨0, 1 / (2 * B), ?_⟩
    rw [hf0, hf1, nonCollinear_iff_re_mul_im_ne]
    norm_num
  obtain ⟨hbad_cnt, -⟩ := ae_nonCollinear_shifted_lattice_of_not_realUpToPhase hB hf_cont hf_pw hnot
  have hex : ∃ x₀ : ℝ, ∀ n : ℤ,
      NonCollinear (f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (f (x₀ + (n : ℝ) / (2 * B))) := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set ℝ) ⊆ {x₀ : ℝ | ¬ ∀ n : ℤ,
        NonCollinear (f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B))) (f (x₀ + (n : ℝ) / (2 * B)))} := by
      intro x₀ _
      push Not
      exact hall x₀
    exact Cardinal.not_countable_real (hbad_cnt.mono huniv)
  obtain ⟨x₀, hx₀⟩ := hex
  exact ⟨f, x₀, hf_cont, hf_pw, hx₀⟩

/-! ### Real-Valued Signals at Twice the Nyquist Rate -/

/-- **Real-valued Paley–Wiener phase retrieval at twice the Nyquist rate**: let `0 < B`,
`x₀ ∈ ℝ`, and continuous real-valued `f, g : ℝ → ℝ` whose complex embeddings lie in `PW²_B`. If `f`
is nonvanishing on `x₀ + (2B)⁻¹ ℤ`, `|f(x₀ + n/(2B))| = |g(x₀ + n/(2B))|`, and
`|f(x₀ + (n+1)/(2B)) - f(x₀ + n/(2B))| = |g(x₀ + (n+1)/(2B)) - g(x₀ + n/(2B))|` for all `n ∈ ℤ`,
then `f = g` or `f = -g`. -/
theorem paleyWiener_real_sign_of_adj_samples {B : ℝ} (hB : 0 < B) (x₀ : ℝ)
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_pw : IsPaleyWiener B (fun x ↦ (f x : ℂ)))
    (hg_pw : IsPaleyWiener B (fun x ↦ (g x : ℂ)))
    (hne : ∀ n : ℤ, f (x₀ + (n : ℝ) / (2 * B)) ≠ 0)
    (habs : ∀ n : ℤ, |f (x₀ + (n : ℝ) / (2 * B))| = |g (x₀ + (n : ℝ) / (2 * B))|)
    (hadj : ∀ n : ℤ,
      |f (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) - f (x₀ + (n : ℝ) / (2 * B))| =
        |g (x₀ + ((n + 1 : ℤ) : ℝ) / (2 * B)) - g (x₀ + (n : ℝ) / (2 * B))|) :
    (∀ x : ℝ, f x = g x) ∨ (∀ x : ℝ, f x = -g x) := by
  let a : ℤ → ℝ := fun n ↦ f (x₀ + (n : ℝ) / (2 * B))
  let b : ℤ → ℝ := fun n ↦ g (x₀ + (n : ℝ) / (2 * B))
  have hsq : ∀ n : ℤ, a n ^ 2 = b n ^ 2 := fun n ↦ by
    have h := congrArg (· ^ 2) (habs n)
    simpa only [sq_abs] using h
  have hprod : ∀ n : ℤ, a (n + 1) * a n = b (n + 1) * b n := fun n ↦ by
    have h3 : (a (n + 1) - a n) ^ 2 = (b (n + 1) - b n) ^ 2 := by
      have h := congrArg (· ^ 2) (hadj n)
      simpa only [sq_abs] using h
    linarith [hsq n, hsq (n + 1)]
  have hstep : ∀ (ε : ℝ) (n : ℤ), ε ^ 2 = 1 → (a n = ε * b n ↔ a (n + 1) = ε * b (n + 1)) := by
    intro ε n hε2
    have hε : ε ≠ 0 := fun h ↦ by simp [h] at hε2
    have hbn : b n ≠ 0 := abs_ne_zero.mp (habs n ▸ abs_ne_zero.mpr (hne n))
    have hbn1 : b (n + 1) ≠ 0 := abs_ne_zero.mp (habs (n + 1) ▸ abs_ne_zero.mpr (hne (n + 1)))
    constructor
    · intro hn
      have hmul : (a (n + 1) - ε * b (n + 1)) * (ε * b n) = 0 := by
        calc (a (n + 1) - ε * b (n + 1)) * (ε * b n)
            = a (n + 1) * (ε * b n) - ε ^ 2 * (b (n + 1) * b n) := by ring
          _ = a (n + 1) * a n - 1 * (b (n + 1) * b n) := by rw [← hn, hε2]
          _ = 0 := by rw [hprod n, one_mul, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hε hbn))
    · intro hn1
      have hmul : (a n - ε * b n) * (ε * b (n + 1)) = 0 := by
        calc (a n - ε * b n) * (ε * b (n + 1))
            = (ε * b (n + 1)) * a n - ε ^ 2 * (b (n + 1) * b n) := by ring
          _ = a (n + 1) * a n - 1 * (b (n + 1) * b n) := by rw [← hn1, hε2]
          _ = 0 := by rw [hprod n, one_mul, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hε hbn1))
  have hprop : ∀ (ε : ℝ), ε ^ 2 = 1 → a 0 = ε * b 0 → ∀ n : ℤ, a n = ε * b n := fun ε hε2 h0 n ↦
    Int.induction_on n h0 (fun k hk ↦ (hstep ε k hε2).mp hk)
      (fun k hk ↦ (hstep ε (-(k : ℤ) - 1) hε2).mpr (by simpa [sub_add_cancel] using hk))
  rcases abs_eq_abs.mp (habs 0) with hpos | hneg
  · left
    have hall : ∀ n : ℤ, (f (x₀ + (n : ℝ) / (2 * B)) : ℂ) = (g (x₀ + (n : ℝ) / (2 * B)) : ℂ) :=
      fun n ↦ congrArg Complex.ofReal
        (by simpa [a, b] using hprop 1 (by norm_num) (by simpa [a, b] using hpos) n)
    have hfc : Continuous (fun x : ℝ ↦ (f x : ℂ)) := Complex.continuous_ofReal.comp hf_cont
    have hgc : Continuous (fun x : ℝ ↦ (g x : ℂ)) := Complex.continuous_ofReal.comp hg_cont
    have heq := paleyWiener_eq_of_shifted_samples_eq hB x₀ hfc hgc hf_pw hg_pw hall
    intro x
    exact Complex.ofReal_injective (heq x)
  · right
    have hall : ∀ n : ℤ,
        (f (x₀ + (n : ℝ) / (2 * B)) : ℂ) = (-(fun x ↦ (g x : ℂ))) (x₀ + (n : ℝ) / (2 * B)) :=
      fun n ↦ by
        have hn : f (x₀ + (n : ℝ) / (2 * B)) = -g (x₀ + (n : ℝ) / (2 * B)) := by
          simpa [a, b] using hprop (-1) (by norm_num) (by simpa [a, b] using hneg) n
        simp only [Pi.neg_apply, ← Complex.ofReal_neg]
        exact congrArg Complex.ofReal hn
    have hfc : Continuous (fun x : ℝ ↦ (f x : ℂ)) := Complex.continuous_ofReal.comp hf_cont
    have hgc : Continuous (-(fun x ↦ (g x : ℂ))) :=
      (Complex.continuous_ofReal.comp hg_cont).neg
    have heq := paleyWiener_eq_of_shifted_samples_eq hB x₀ hfc hgc hf_pw hg_pw.neg hall
    intro x
    have hx : (f x : ℂ) = ((-g x : ℝ) : ℂ) := by
      simpa only [Pi.neg_apply, Complex.ofReal_neg] using heq x
    exact Complex.ofReal_injective hx

/-- Joint non-vacuity witness for real-valued Paley–Wiener sign retrieval: for every `0 < B`,
`f(x) = normalizedSinc (2 * B * x)` and `x₀ = 1 / (4 * B)` define a continuous real-valued signal
in `PW²_B` that is nonvanishing at every sample `x₀ + n / (2 * B)`. -/
theorem exists_paleyWiener_real_nonvanishing_witness {B : ℝ} (hB : 0 < B) :
    ∃ (f : ℝ → ℝ) (x₀ : ℝ),
      Continuous f ∧
      IsPaleyWiener B (fun x ↦ (f x : ℂ)) ∧
      ∀ n : ℤ, f (x₀ + (n : ℝ) / (2 * B)) ≠ 0 := by
  refine ⟨fun x ↦ normalizedSinc (2 * B * x), 1 / (4 * B),
    continuous_normalizedSinc.comp (continuous_const.mul continuous_id), ?_, fun n ↦ ?_⟩
  · simpa only [sub_zero, Int.cast_zero] using isPaleyWiener_normalizedSinc_shift hB 0 0
  · dsimp only
    have harg : 2 * B * (1 / (4 * B) + (n : ℝ) / (2 * B)) = (n : ℝ) + 1 / 2 := by
      field_simp [hB.ne']; ring
    rw [harg]
    have hne : (n : ℝ) + 1 / 2 ≠ 0 := by
      intro h0
      have h2 : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact absurd (Int.cast_eq_zero.mp h2) (by omega)
    rw [normalizedSinc_of_ne_zero hne]
    have hsin : Real.sin (Real.pi * ((n : ℝ) + 1 / 2)) = (-1 : ℝ) ^ n := by
      have hp : Real.pi * ((n : ℝ) + 1 / 2) = (n : ℝ) * Real.pi + Real.pi / 2 := by ring
      rw [hp, Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
    rw [hsin]
    exact div_ne_zero (zpow_ne_zero n (by norm_num)) (mul_ne_zero Real.pi_ne_zero hne)

end Papers.arxiv_2507_22468

end
