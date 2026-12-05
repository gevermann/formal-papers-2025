module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Márcio Matheus de Lima Barboza and
Francisco Márcio Barboza, "The Mean Value Theorem: Analytical Proof and Computational Approaches",
arXiv:2501.02449 (v1), https://arxiv.org/abs/2501.02449v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Analytical Proofs of Rolle's Theorem and the Mean Value Theorem

Lean 4 formalization of the analytical lemmas and theorems from Márcio Matheus de Lima Barboza
and Francisco Márcio Barboza, *The Mean Value Theorem: Analytical Proof and Computational
Approaches* (`arXiv:2501.02449v1`), proving local limit separation, local positivity from a
positive limit, Rolle's theorem via compactness and Fermat's extremum criterion, Lagrange's
Mean Value Theorem via the secant-residual construction, and the specialization of Rolle's
theorem from the Mean Value Theorem.

## Main declarations

- `Papers.arxiv_2501_02449.exists_delta_lt_of_tendsto_lt`: strict local comparison of two
  functions on a subset `X : Set ℝ` having separated limits `L < M` at `a`.
- `Papers.arxiv_2501_02449.exists_delta_lt_of_tendsto_nhdsWithin_lt`: `𝓝[X \ {a}] a` filter
  formulation of strict local comparison for functions `ℝ → ℝ`.
- `Papers.arxiv_2501_02449.exists_delta_pos_of_tendsto_pos`: local positivity of a function
  `X → ℝ` having a positive limit `0 < L` at `a`.
- `Papers.arxiv_2501_02449.exists_delta_pos_of_tendsto_nhdsWithin_pos`: `𝓝[X \ {a}] a` filter
  formulation of local positivity for a function `ℝ → ℝ`.
- `Papers.arxiv_2501_02449.exists_hasDerivAt_zero_Ioo`: Rolle's theorem (`HasDerivAt` version) on
  a closed interval `[a, b]` with `a < b`.
- `Papers.arxiv_2501_02449.exists_deriv_eq_zero_Ioo`: Rolle's theorem (`DifferentiableAt` and
  `deriv` version) on `[a, b]` with `a < b`.
- `Papers.arxiv_2501_02449.exists_hasDerivAt_eq_slope_Ioo`: Mean Value Theorem (`HasDerivAt`
  version) on `[a, b]` with `a < b`.
- `Papers.arxiv_2501_02449.exists_deriv_eq_slope_Ioo`: Mean Value Theorem (`deriv` version) on
  `[a, b]` with `a < b`.
- `Papers.arxiv_2501_02449.rolle_of_mean_value`: derivation of Rolle's theorem (`HasDerivAt`
  version) as a specialization of the Mean Value Theorem.

## Source correspondence

Formalized from `templateArxiv.tex` (`arXiv:2501.02449v1`):
- Section 2, Lemma 1:
  `Papers.arxiv_2501_02449.exists_delta_lt_of_tendsto_lt`,
  `Papers.arxiv_2501_02449.exists_delta_lt_of_tendsto_nhdsWithin_lt`.
- Section 2, Corollary 1:
  `Papers.arxiv_2501_02449.exists_delta_pos_of_tendsto_pos`,
  `Papers.arxiv_2501_02449.exists_delta_pos_of_tendsto_nhdsWithin_pos`.
- Section 3, Theorem 1 (Rolle):
  `Papers.arxiv_2501_02449.exists_hasDerivAt_zero_Ioo`,
  `Papers.arxiv_2501_02449.exists_deriv_eq_zero_Ioo`.
- Section 3 and Subsection 3.1 ("Relation Between the Theorems"):
  `Papers.arxiv_2501_02449.exists_hasDerivAt_eq_slope_Ioo`,
  `Papers.arxiv_2501_02449.exists_deriv_eq_slope_Ioo`,
  `Papers.arxiv_2501_02449.rolle_of_mean_value`.
-/

public section

namespace Papers.arxiv_2501_02449

open Set
open scoped Topology

private lemma exists_delta_abs_sub_lt_of_tendsto {X : Set ℝ} {a L : ℝ} {f : X → ℝ}
    (hf : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[≠] a)) (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : X, 0 < |(x : ℝ) - a| ∧ |(x : ℝ) - a| < δ → |f x - L| < ε := by
  obtain ⟨U, hU, hUf⟩ := Filter.mem_comap.mp (hf (Metric.ball_mem_nhds L hε))
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.mp hU
  refine ⟨δ, hδ, fun x ⟨hx_pos, hx_lt⟩ ↦ ?_⟩
  have hx_mem : (x : ℝ) ∈ Metric.ball a δ ∩ ({a}ᶜ : Set ℝ) :=
    ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hx_lt,
     fun hxa ↦ hx_pos.ne' (abs_eq_zero.mpr (sub_eq_zero.mpr hxa))⟩
  have hfx : f x ∈ Metric.ball L ε := hUf (hδU hx_mem)
  simpa [Metric.mem_ball, Real.dist_eq] using hfx

private lemma tendsto_subtype_val_comap_nhdsNE {X : Set ℝ} {a : ℝ} :
    Filter.Tendsto (Subtype.val : X → ℝ) (Filter.comap Subtype.val (𝓝[≠] a)) (𝓝[X \ {a}] a) :=
  tendsto_nhdsWithin_iff.2
    ⟨Filter.tendsto_comap.mono_left (Filter.comap_mono nhdsWithin_le_nhds),
     Filter.mem_comap.2 ⟨{a}ᶜ, self_mem_nhdsWithin, fun x hx ↦ ⟨x.2, hx⟩⟩⟩

/-- If `f, g : X → ℝ` tend to `L` and `M` respectively along the punctured neighborhood filter of
`a` restricted to `X`, with `L < M`, then there exists `δ > 0` such that `f x < g x` for all
`x : X` satisfying `0 < |(x : ℝ) - a| < δ`. -/
theorem exists_delta_lt_of_tendsto_lt {X : Set ℝ} {a L M : ℝ} {f g : X → ℝ}
    (hf : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[≠] a)) (𝓝 L))
    (hg : Filter.Tendsto g (Filter.comap Subtype.val (𝓝[≠] a)) (𝓝 M))
    (hLM : L < M) :
    ∃ δ > 0, ∀ x : X, 0 < |(x : ℝ) - a| ∧ |(x : ℝ) - a| < δ → f x < g x := by
  let ε : ℝ := (M - L) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hLM)
  obtain ⟨δ₁, hδ₁, hfδ⟩ := exists_delta_abs_sub_lt_of_tendsto hf hε
  obtain ⟨δ₂, hδ₂, hgδ⟩ := exists_delta_abs_sub_lt_of_tendsto hg hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x ⟨hx_pos, hx_lt⟩ ↦ ?_⟩
  have hfx : |f x - L| < ε := hfδ x ⟨hx_pos, lt_of_lt_of_le hx_lt (min_le_left δ₁ δ₂)⟩
  have hgx : |g x - M| < ε := hgδ x ⟨hx_pos, lt_of_lt_of_le hx_lt (min_le_right δ₁ δ₂)⟩
  have hfx_upper : f x < L + ε := by linarith [(abs_lt.mp hfx).2]
  have hgx_lower : M - ε < g x := by linarith [(abs_lt.mp hgx).1]
  have hsep : L + ε = M - ε := by dsimp only [ε]; ring
  linarith

/-- If `f, g : ℝ → ℝ` tend to `L` and `M` respectively along `𝓝[X \ {a}] a`, with `L < M`, then
there exists `δ > 0` such that `f x < g x` for all `x ∈ X` satisfying `0 < |x - a| < δ`. -/
theorem exists_delta_lt_of_tendsto_nhdsWithin_lt {X : Set ℝ} {a L M : ℝ} {f g : ℝ → ℝ}
    (hf : Filter.Tendsto f (𝓝[X \ {a}] a) (𝓝 L))
    (hg : Filter.Tendsto g (𝓝[X \ {a}] a) (𝓝 M))
    (hLM : L < M) :
    ∃ δ > 0, ∀ x ∈ X, 0 < |x - a| ∧ |x - a| < δ → f x < g x := by
  have hsub := tendsto_subtype_val_comap_nhdsNE (X := X) (a := a)
  obtain ⟨δ, hδ, hlt⟩ := exists_delta_lt_of_tendsto_lt (f := X.domRestrict f)
    (g := X.domRestrict g) (hf.comp hsub) (hg.comp hsub) hLM
  exact ⟨δ, hδ, fun x hx hxa ↦ hlt ⟨x, hx⟩ hxa⟩

/-- If `f : X → ℝ` tends to `L > 0` along the punctured neighborhood filter of `a` restricted to
`X`, then there exists `δ > 0` such that `0 < f x` for all `x : X` satisfying
`0 < |(x : ℝ) - a| < δ`. -/
theorem exists_delta_pos_of_tendsto_pos {X : Set ℝ} {a L : ℝ} {f : X → ℝ}
    (hf : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[≠] a)) (𝓝 L))
    (hL : 0 < L) :
    ∃ δ > 0, ∀ x : X, 0 < |(x : ℝ) - a| ∧ |(x : ℝ) - a| < δ → 0 < f x :=
  exists_delta_lt_of_tendsto_lt (f := fun _ : X ↦ (0 : ℝ)) (g := f) tendsto_const_nhds hf hL

/-- If `f : ℝ → ℝ` tends to `L > 0` along `𝓝[X \ {a}] a`, then there exists `δ > 0` such that
`0 < f x` for all `x ∈ X` satisfying `0 < |x - a| < δ`. -/
theorem exists_delta_pos_of_tendsto_nhdsWithin_pos {X : Set ℝ} {a L : ℝ} {f : ℝ → ℝ}
    (hf : Filter.Tendsto f (𝓝[X \ {a}] a) (𝓝 L))
    (hL : 0 < L) :
    ∃ δ > 0, ∀ x ∈ X, 0 < |x - a| ∧ |x - a| < δ → 0 < f x :=
  exists_delta_lt_of_tendsto_nhdsWithin_lt (f := fun _ : ℝ ↦ (0 : ℝ)) (g := f)
    tendsto_const_nhds hf hL

/-- Rolle's theorem (`HasDerivAt` form): if `a < b`, `f : ℝ → ℝ` is continuous on `Icc a b`,
differentiable on `Ioo a b`, and satisfies `f a = f b`, then there exists `c ∈ Ioo a b` such that
`HasDerivAt f 0 c`. -/
theorem exists_hasDerivAt_zero_Ioo {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfab : f a = f b)
    (hfd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, HasDerivAt f 0 c := by
  by_cases hconst : ∀ x ∈ Icc a b, f x = f a
  · have hc_mem : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    refine ⟨(a + b) / 2, hc_mem, ?_⟩
    have heq : f =ᶠ[𝓝 ((a + b) / 2)] fun _ ↦ f a :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hc_mem) fun x hx ↦
        hconst x (Ioo_subset_Icc_self hx)
    exact (hasDerivAt_const ((a + b) / 2) (f a)).congr_of_eventuallyEq heq
  · have h_extr : ∃ c ∈ Ioo a b, IsLocalExtr f c := by
      have hne : (Icc a b).Nonempty := nonempty_Icc.2 hab.le
      obtain ⟨cmin, hcmin_mem, hcmin⟩ := isCompact_Icc.exists_isMinOn hne hfc
      obtain ⟨cmax, hcmax_mem, hcmax⟩ := isCompact_Icc.exists_isMaxOn hne hfc
      by_cases hmin_eq : f cmin = f a
      · push Not at hconst
        obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hconst
        have hmax_ne : f cmax ≠ f a := fun hmax_eq ↦
          hx₀_ne (le_antisymm (hmax_eq ▸ hcmax hx₀_mem) (hmin_eq ▸ hcmin hx₀_mem))
        have hcmax_ioo : cmax ∈ Ioo a b :=
          ⟨lt_of_le_of_ne hcmax_mem.1 fun h ↦ hmax_ne (by rw [← h]),
           lt_of_le_of_ne hcmax_mem.2 fun h ↦ hmax_ne (by rw [h, hfab])⟩
        exact ⟨cmax, hcmax_ioo, Or.inr (hcmax.isLocalMax (Icc_mem_nhds hcmax_ioo.1 hcmax_ioo.2))⟩
      · have hcmin_ioo : cmin ∈ Ioo a b :=
          ⟨lt_of_le_of_ne hcmin_mem.1 fun h ↦ hmin_eq (by rw [← h]),
           lt_of_le_of_ne hcmin_mem.2 fun h ↦ hmin_eq (by rw [h, hfab])⟩
        exact ⟨cmin, hcmin_ioo, Or.inl (hcmin.isLocalMin (Icc_mem_nhds hcmin_ioo.1 hcmin_ioo.2))⟩
    obtain ⟨c, hc_mem, hc_extr⟩ := h_extr
    have hcdiff : DifferentiableAt ℝ f c :=
      (hfd c hc_mem).differentiableAt (isOpen_Ioo.mem_nhds hc_mem)
    have hcderiv : deriv f c = 0 := hc_extr.hasDerivAt_eq_zero hcdiff.hasDerivAt
    exact ⟨c, hc_mem, hcderiv ▸ hcdiff.hasDerivAt⟩

/-- Rolle's theorem (`deriv` form): if `a < b`, `f : ℝ → ℝ` is continuous on `Icc a b`,
differentiable on `Ioo a b`, and satisfies `f a = f b`, then there exists `c ∈ Ioo a b` where `f`
is differentiable and `deriv f c = 0`. -/
theorem exists_deriv_eq_zero_Ioo {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfab : f a = f b)
    (hfd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, DifferentiableAt ℝ f c ∧ deriv f c = 0 := by
  obtain ⟨c, hc_mem, hc_deriv⟩ := exists_hasDerivAt_zero_Ioo hab hfc hfab hfd
  exact ⟨c, hc_mem, hc_deriv.differentiableAt, hc_deriv.deriv⟩

/-- Mean Value Theorem (`HasDerivAt` form): if `a < b` and `f : ℝ → ℝ` is continuous on
`Icc a b` and differentiable on `Ioo a b`, then there exists `c ∈ Ioo a b` such that
`HasDerivAt f ((f b - f a) / (b - a)) c`. -/
theorem exists_hasDerivAt_eq_slope_Ioo {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, HasDerivAt f ((f b - f a) / (b - a)) c := by
  set m : ℝ := (f b - f a) / (b - a)
  let g : ℝ → ℝ := fun x ↦ f x - f a - m * (x - a)
  have hgc : ContinuousOn g (Icc a b) :=
    (hfc.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hgab : g a = g b := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    dsimp [g, m]
    simp only [sub_self, mul_zero]
    rw [div_mul_cancel₀ _ hba, sub_self]
  have hgd : DifferentiableOn ℝ g (Ioo a b) :=
    (hfd.sub (differentiableOn_const _)).sub
      ((differentiableOn_const _).mul (differentiableOn_id.sub (differentiableOn_const _)))
  obtain ⟨c, hc_mem, hc_g⟩ := exists_hasDerivAt_zero_Ioo hab hgc hgab hgd
  have haff := (((hasDerivAt_id' c).sub_const a).const_mul m).const_add (f a)
  rw [mul_one] at haff
  have hsum := hc_g.fun_add haff
  rw [zero_add] at hsum
  refine ⟨c, hc_mem, hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  dsimp [g]
  ring

/-- Mean Value Theorem (`deriv` form): if `a < b` and `f : ℝ → ℝ` is continuous on `Icc a b` and
differentiable on `Ioo a b`, then there exists `c ∈ Ioo a b` such that
`deriv f c = (f b - f a) / (b - a)`. -/
theorem exists_deriv_eq_slope_Ioo {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) := by
  obtain ⟨c, hc_mem, hc_deriv⟩ := exists_hasDerivAt_eq_slope_Ioo hab hfc hfd
  exact ⟨c, hc_mem, hc_deriv.deriv⟩

/-- Rolle's theorem (`HasDerivAt` form) derived as a special case of the Mean Value Theorem when
`f a = f b`. -/
theorem rolle_of_mean_value {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfab : f a = f b)
    (hfd : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, HasDerivAt f 0 c := by
  obtain ⟨c, hc_mem, hc_deriv⟩ := exists_hasDerivAt_eq_slope_Ioo hab hfc hfd
  rw [hfab, sub_self, zero_div] at hc_deriv
  exact ⟨c, hc_mem, hc_deriv⟩

end Papers.arxiv_2501_02449
