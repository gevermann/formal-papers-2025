module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Viscosity Super- and Sub-Differentials and Dini--Viscosity Duality

Formalization of Appendix A (`\label{app: nonsmooth}`, §§1--3, lines 2050--2098) of Yuyang Huang,
Dante Kalise, and Hicham Kouhkouh, *Non-Convex Global Optimization as an Optimal Stabilization
Problem: Convergence Rates* (`arXiv:2511.11122`), built over `Mathlib` and
`PaperLib.Optimization.VariationalAnalysis.HilbertClarke`:

1. **Viscosity super- and sub-differentials**: `superDiffOn` and `subDiffOn`, `EReal` quotient
   `limsup`/`liminf` characterizations, closedness, convexity, Fréchet gradient equivalence on
   neighborhoods of `x`, and uniqueness at interior differentiability points.
2. **Contingent (Hadamard) Dini derivatives**: `contingentLowerDeriv` /
   `contingentUpperDeriv`,
   the `sup`-`inf` representation, radial comparisons, and local Lipschitz equality.
3. **Dini--viscosity duality**: equivalence between membership in `subDiffOn` or `superDiffOn` on an
   open set in finite dimension and inner-product comparison against Dini derivatives.

## Source correspondence
- Super- and sub-differentials (`main.tex:2054-2063`)
- Contingent Dini derivatives (`\label{def app Dini}`, `main.tex:2065-2088`)
- Dini--viscosity duality (`\label{lem app D partial}`, `main.tex:2090-2098`)

## Formalization notes
None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2511_11122

/-! ### Helper Lemmas -/

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + (ε : EReal)) : a ≤ b := by
  cases b with
  | bot => simpa using h 1 zero_lt_one
  | top => exact le_top
  | coe rb =>
    cases a with
    | bot => exact bot_le
    | top =>
      have htop := h 1 zero_lt_one
      rw [← EReal.coe_add] at htop
      exact False.elim (EReal.coe_ne_top _ (top_le_iff.1 htop))
    | coe ra =>
      rw [EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦ by
        simpa [← EReal.coe_add, EReal.coe_le_coe_iff] using h ε hε

private lemma ereal_limsup_le_zero_iff {α : Type*} {l : Filter α} {f : α → EReal} :
    Filter.limsup f l ≤ 0 ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, f x ≤ (ε : EReal) := by
  rcases eq_or_neBot l with rfl | hl
  · simp
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ?_⟩
  · have hlt : Filter.limsup f l < (ε : EReal) := h.trans_lt (EReal.coe_pos.2 hε)
    exact (eventually_lt_of_limsup_lt hlt).mono fun _ hx ↦ hx.le
  · refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    simpa only [zero_add] using ereal_limsup_le_of_eventually_le (h ε hε)

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma le_liminf_comp_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.liminf g l' ≤ Filter.liminf (fun x ↦ g (Φ x)) l := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ hΦ.eventually ha

private lemma mem_nhdsGT_iff_exists_Ioc_subset {a : ℝ} {s : Set ℝ} :
    s ∈ 𝓝[>] a ↔ ∃ b > a, Set.Ioc a b ⊆ s := by
  rw [Metric.nhdsWithin_basis_ball.mem_iff]
  constructor
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨a + ε / 2, by linarith, fun x hx ↦ hsub ⟨?_, hx.1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
    linarith [hx.2]
  · rintro ⟨b, hab, hsub⟩
    refine ⟨b - a, sub_pos.2 hab, fun x hx ↦ hsub ⟨hx.2, ?_⟩⟩
    have h1 := hx.1
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hx.2)] at h1
    linarith

private lemma ereal_neg_le_neg_iff {a b : EReal} : -a ≤ -b ↔ b ≤ a := by
  cases a <;> cases b <;> simp [EReal.coe_le_coe_iff]

private lemma ereal_neg_le_iff {a b : EReal} : -a ≤ b ↔ -b ≤ a := by
  have h := ereal_neg_le_neg_iff (a := a) (b := -b)
  simpa only [neg_neg] using h

private lemma tendsto_add_comp_strictMono (N : ℕ) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Tendsto (fun k ↦ N + σ k) atTop atTop := by
  refine Filter.tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (Filter.tendsto_atTop.1 hσ.tendsto_atTop b)
  exact eventually_atTop.2 ⟨K₀, fun k hk ↦ (hK₀ k hk).trans (Nat.le_add_left _ _)⟩

/-! ### 1. Viscosity Super- and Sub-Differentials -/

section ViscosityDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The viscosity super-differential `D⁺u(x)` of `u : E → ℝ` on `Ω : Set E` at `x : E`,
consisting of all `p : E` with `x ∈ Ω` and `u y - u x - ⟪p, y - x⟫_ℝ ≤ ε * ‖y - x‖` eventually
along `𝓝[Ω] x` for every `ε > 0`. -/
def superDiffOn (Ω : Set E) (u : E → ℝ) (x : E) : Set E :=
  {p : E | x ∈ Ω ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[Ω] x, u y - u x - ⟪p, y - x⟫_ℝ ≤ ε * ‖y - x‖}

/-- Definitional unfolding of `Papers.arxiv_2511_11122.superDiffOn`. -/
theorem superDiffOn_def (Ω : Set E) (u : E → ℝ) (x : E) :
    superDiffOn Ω u x =
      {p : E | x ∈ Ω ∧
        ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[Ω] x, u y - u x - ⟪p, y - x⟫_ℝ ≤ ε * ‖y - x‖} := by rfl
/-- Membership characterization for `Papers.arxiv_2511_11122.superDiffOn`. -/
@[simp, grind =]
theorem mem_superDiffOn_iff {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ superDiffOn Ω u x ↔
      x ∈ Ω ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[Ω] x, u y - u x - ⟪p, y - x⟫_ℝ ≤ ε * ‖y - x‖ := by
  exact Iff.rfl

/-- The viscosity sub-differential `D⁻u(x)` of `u : E → ℝ` on `Ω : Set E` at `x : E`,
consisting of all `p : E` with `x ∈ Ω` and `-ε * ‖y - x‖ ≤ u y - u x - ⟪p, y - x⟫_ℝ` eventually
along `𝓝[Ω] x` for every `ε > 0`. -/
def subDiffOn (Ω : Set E) (u : E → ℝ) (x : E) : Set E :=
  {p : E | x ∈ Ω ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[Ω] x, -ε * ‖y - x‖ ≤ u y - u x - ⟪p, y - x⟫_ℝ}
/-- Definitional unfolding of `Papers.arxiv_2511_11122.subDiffOn`. -/
theorem subDiffOn_def (Ω : Set E) (u : E → ℝ) (x : E) :
    subDiffOn Ω u x =
      {p : E | x ∈ Ω ∧
        ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[Ω] x, -ε * ‖y - x‖ ≤ u y - u x - ⟪p, y - x⟫_ℝ} := by rfl
/-- Membership characterization for `Papers.arxiv_2511_11122.subDiffOn`. -/
@[simp, grind =]
theorem mem_subDiffOn_iff {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ subDiffOn Ω u x ↔
      x ∈ Ω ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[Ω] x, -ε * ‖y - x‖ ≤ u y - u x - ⟪p, y - x⟫_ℝ := by
  exact Iff.rfl

/-- Negation duality between viscosity super- and sub-differentials:
`p ∈ superDiffOn Ω (-u) x ↔ -p ∈ subDiffOn Ω u x`. -/
theorem mem_superDiffOn_neg_iff {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ superDiffOn Ω (-u) x ↔ -p ∈ subDiffOn Ω u x := by
  simp only [mem_superDiffOn_iff, mem_subDiffOn_iff, Pi.neg_apply, inner_neg_left]
  refine and_congr_right' (forall₂_congr fun ε _ ↦ ?_)
  exact eventually_congr (Eventually.of_forall fun y ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
/-- Negation duality between viscosity sub- and super-differentials:
`p ∈ subDiffOn Ω (-u) x ↔ -p ∈ superDiffOn Ω u x`. -/
theorem mem_subDiffOn_neg_iff {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ subDiffOn Ω (-u) x ↔ -p ∈ superDiffOn Ω u x := by
  have h := (mem_superDiffOn_neg_iff (Ω := Ω) (u := -u) (x := x) (p := -p)).symm
  simpa using h
/-- Set negation identity `superDiffOn Ω (-u) x = -subDiffOn Ω u x`. -/
theorem superDiffOn_neg_fun (Ω : Set E) (u : E → ℝ) (x : E) :
    superDiffOn Ω (-u) x = -subDiffOn Ω u x := by ext p; rw [Set.mem_neg, mem_superDiffOn_neg_iff]
/-- Set negation identity `subDiffOn Ω (-u) x = -superDiffOn Ω u x`. -/
theorem subDiffOn_neg_fun (Ω : Set E) (u : E → ℝ) (x : E) :
    subDiffOn Ω (-u) x = -superDiffOn Ω u x := by ext p; rw [Set.mem_neg, mem_subDiffOn_neg_iff]
/-- Outside `Ω`, `superDiffOn Ω u x` is empty. -/
theorem superDiffOn_of_notMem {Ω : Set E} {u : E → ℝ} {x : E} (hx : x ∉ Ω) :
    superDiffOn Ω u x = ∅ := Set.eq_empty_of_forall_notMem fun _ hp ↦ hx hp.1
/-- Outside `Ω`, `subDiffOn Ω u x` is empty. -/
theorem subDiffOn_of_notMem {Ω : Set E} {u : E → ℝ} {x : E} (hx : x ∉ Ω) :
    subDiffOn Ω u x = ∅ := Set.eq_empty_of_forall_notMem fun _ hp ↦ hx hp.1

/-- At every point `x : E`, `superDiffOn Ω u x` is convex. -/
theorem convex_superDiffOn (Ω : Set E) (u : E → ℝ) (x : E) : Convex ℝ (superDiffOn Ω u x) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  refine ⟨hp₁.1, fun ε hε ↦ ?_⟩
  filter_upwards [hp₁.2 ε hε, hp₂.2 ε hε] with y hy₁ hy₂
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hux : u y - u x = a * (u y - u x) + b * (u y - u x) := by
    rw [← add_mul, hab, one_mul]
  have heps : ε * ‖y - x‖ = a * (ε * ‖y - x‖) + b * (ε * ‖y - x‖) := by
    rw [← add_mul, hab, one_mul]
  have h1 := mul_le_mul_of_nonneg_left hy₁ ha
  have h2 := mul_le_mul_of_nonneg_left hy₂ hb
  linarith

/-- At every point `x : E`, `subDiffOn Ω u x` is convex. -/
theorem convex_subDiffOn (Ω : Set E) (u : E → ℝ) (x : E) : Convex ℝ (subDiffOn Ω u x) := by
  have h := (convex_superDiffOn Ω (-u) x).neg
  simpa only [superDiffOn_neg_fun, neg_neg] using h

/-- At every point `x : E`, `superDiffOn Ω u x` is norm-closed. -/
theorem isClosed_superDiffOn (Ω : Set E) (u : E → ℝ) (x : E) : IsClosed (superDiffOn Ω u x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p hseq hlim
  refine ⟨(hseq 0).1, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  have hnorm : ‖seq N - p‖ < ε / 2 := by simpa [dist_eq_norm] using hN N le_rfl
  filter_upwards [(hseq N).2 (ε / 2) (half_pos hε)] with y hy
  have hcs : ⟪seq N - p, y - x⟫_ℝ ≤ (ε / 2) * ‖y - x‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg _))
  rw [inner_sub_left] at hcs
  linarith

/-- At every point `x : E`, `subDiffOn Ω u x` is norm-closed. -/
theorem isClosed_subDiffOn (Ω : Set E) (u : E → ℝ) (x : E) : IsClosed (subDiffOn Ω u x) := by
  have h := (isClosed_superDiffOn Ω (-u) x).neg
  simpa only [superDiffOn_neg_fun, neg_neg] using h

/-- `EReal` upper-limit characterization of `superDiffOn` on `Ω \ {x}`:
`p ∈ superDiffOn Ω u x` iff `x ∈ Ω` and `limsup` of `(u y - u x - ⟪p, y - x⟫_ℝ) / ‖y - x‖`
along `𝓝[Ω \ {x}] x` is at most `0`. -/
theorem mem_superDiffOn_iff_limsup_le_zero {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ superDiffOn Ω u x ↔
      x ∈ Ω ∧
        Filter.limsup (fun y : E ↦ (((u y - u x - ⟪p, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal))
          (𝓝[Ω \ {x}] x) ≤ 0 := by
  rw [mem_superDiffOn_iff]
  refine and_congr_right fun hx ↦ ?_
  have hsplit : 𝓝[Ω] x = 𝓝[Ω \ {x}] x ⊔ pure x := by
    have hunion : Ω = (Ω \ {x}) ∪ {x} :=
      (Set.sdiff_union_of_subset (Set.singleton_subset_iff.2 hx)).symm
    conv_lhs => rw [hunion, nhdsWithin_union, nhdsWithin_singleton]
  have hfilt : (∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[Ω] x, u y - u x - ⟪p, y - x⟫_ℝ ≤ ε * ‖y - x‖) ↔
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ y in 𝓝[Ω \ {x}] x,
          (((u y - u x - ⟪p, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal) ≤ (ε : EReal) := by
    refine forall₂_congr fun ε hε ↦ ?_
    rw [hsplit, Filter.eventually_sup]
    have hpure : ∀ᶠ y in pure x, u y - u x - ⟪p, y - x⟫_ℝ ≤ ε * ‖y - x‖ := by simp
    rw [and_iff_left hpure]
    have hmem : ∀ᶠ y in 𝓝[Ω \ {x}] x, y ∈ Ω \ {x} := self_mem_nhdsWithin
    refine Filter.eventually_congr (hmem.mono fun y hy ↦ ?_)
    have hy_ne : y - x ≠ 0 := sub_ne_zero.2 hy.2
    have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.2 hy_ne
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hnorm_pos]
  exact hfilt.trans ereal_limsup_le_zero_iff.symm

/-- `EReal` lower-limit characterization of `subDiffOn` on `Ω \ {x}`:
`p ∈ subDiffOn Ω u x` iff `x ∈ Ω` and `0` is at most the `liminf` of
`(u y - u x - ⟪p, y - x⟫_ℝ) / ‖y - x‖` along `𝓝[Ω \ {x}] x`. -/
theorem mem_subDiffOn_iff_zero_le_liminf {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ subDiffOn Ω u x ↔
      x ∈ Ω ∧
        (0 : EReal) ≤
          Filter.liminf (fun y : E ↦ (((u y - u x - ⟪p, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal))
            (𝓝[Ω \ {x}] x) := by
  have hneg : p ∈ subDiffOn Ω u x ↔ -p ∈ superDiffOn Ω (-u) x := by
    simpa using (mem_superDiffOn_neg_iff (Ω := Ω) (u := u) (x := x) (p := -p)).symm
  rw [hneg, mem_superDiffOn_iff_limsup_le_zero]
  refine and_congr_right fun _ ↦ ?_
  have hfun :
      (fun y : E ↦ ((((-u) y - (-u) x - ⟪-p, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal)) =
        -(fun y : E ↦ (((u y - u x - ⟪p, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal)) := by
    ext y
    simp only [Pi.neg_apply, inner_neg_left, ← EReal.coe_neg]
    congr 1
    ring
  rw [hfun, EReal.limsup_neg, show (0 : EReal) = -0 by simp, ereal_neg_le_neg_iff, neg_zero]

/-- On any neighborhood `Ω ∈ 𝓝 x`, `HasFDerivAt u (innerSL ℝ p) x` is equivalent to simultaneous
membership `p ∈ superDiffOn Ω u x` and `p ∈ subDiffOn Ω u x`. -/
theorem hasFDerivAt_innerSL_iff_mem_superDiffOn_and_mem_subDiffOn {Ω : Set E} {u : E → ℝ}
    {x p : E} (hΩ : Ω ∈ 𝓝 x) :
    HasFDerivAt u (innerSL ℝ p) x ↔ p ∈ superDiffOn Ω u x ∧ p ∈ subDiffOn Ω u x := by
  have hx : x ∈ Ω := mem_of_mem_nhds hΩ
  have hnhds : 𝓝[Ω] x = 𝓝 x := nhdsWithin_eq_nhds.2 hΩ
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  simp only [mem_superDiffOn_iff, mem_subDiffOn_iff, hx, true_and, hnhds,
    innerSL_apply_apply, Real.norm_eq_abs]
  constructor
  · intro h
    refine ⟨fun ε hε ↦ (h hε).mono fun _ hy ↦ (abs_le.1 hy).2,
      fun ε hε ↦ (h hε).mono fun _ hy ↦ by linarith [(abs_le.1 hy).1]⟩
  · rintro ⟨hsup, hsub⟩ ε hε
    filter_upwards [hsup ε hε, hsub ε hε] with y hy₁ hy₂
    exact abs_le.2 ⟨by linarith, hy₁⟩

/-- On any neighborhood `Ω ∈ 𝓝 x` in a Hilbert space, `HasGradientAt u p x` is equivalent to
simultaneous membership `p ∈ superDiffOn Ω u x` and `p ∈ subDiffOn Ω u x`. -/
theorem hasGradientAt_iff_mem_superDiffOn_and_mem_subDiffOn [CompleteSpace E] {Ω : Set E}
    {u : E → ℝ} {x p : E} (hΩ : Ω ∈ 𝓝 x) :
    HasGradientAt u p x ↔ p ∈ superDiffOn Ω u x ∧ p ∈ subDiffOn Ω u x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show InnerProductSpace.toDual ℝ E p = innerSL ℝ p by ext v; rfl]
  exact hasFDerivAt_innerSL_iff_mem_superDiffOn_and_mem_subDiffOn hΩ

/-- If `Ω ∈ 𝓝 x` and both `p ∈ superDiffOn Ω u x` and `q ∈ subDiffOn Ω u x`, then `p = q`. -/
theorem eq_of_mem_superDiffOn_of_mem_subDiffOn {Ω : Set E} {u : E → ℝ} {x p q : E}
    (hΩ : Ω ∈ 𝓝 x) (hp : p ∈ superDiffOn Ω u x) (hq : q ∈ subDiffOn Ω u x) : p = q := by
  have hnhds : 𝓝[Ω] x = 𝓝 x := nhdsWithin_eq_nhds.2 hΩ
  have hle : ∀ ε : ℝ, 0 < ε → ‖q - p‖ ≤ ε := fun ε hε ↦ by
    have hsup := hp.2 (ε / 2) (half_pos hε)
    have hsub := hq.2 (ε / 2) (half_pos hε)
    rw [hnhds] at hsup hsub
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hsup.and hsub)
    let t : ℝ := r / (2 * (‖q - p‖ + 1))
    have ht_pos : 0 < t := div_pos hr (by positivity)
    have ht_ball : x + t • (q - p) ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      calc t * ‖q - p‖ ≤ t * (‖q - p‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
        _ = r / 2 := by dsimp [t]; field_simp
        _ < r := half_lt_self hr
    obtain ⟨h1, h2⟩ := hball ht_ball
    rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
    rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at h2
    have hdiff : t * ⟪q - p, q - p⟫_ℝ ≤ t * (ε * ‖q - p‖) := by
      rw [inner_sub_left]; linarith
    have hsq : ‖q - p‖ ^ 2 ≤ ε * ‖q - p‖ := by
      rw [← real_inner_self_eq_norm_sq]
      exact (mul_le_mul_iff_of_pos_left ht_pos).1 hdiff
    by_cases hqp : ‖q - p‖ = 0
    · linarith
    · have hpos : 0 < ‖q - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hqp)
      nlinarith
  have hnorm0 : ‖q - p‖ = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    simpa using hle ε hε) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)).symm

/-- If `Ω ∈ 𝓝 x`, `p ∈ superDiffOn Ω u x`, and `q ∈ subDiffOn Ω u x`, then `u` has Hilbert-space
gradient `p` at `x`. -/
theorem hasGradientAt_of_mem_superDiffOn_of_mem_subDiffOn [CompleteSpace E] {Ω : Set E} {u : E → ℝ}
    {x p q : E} (hΩ : Ω ∈ 𝓝 x) (hp : p ∈ superDiffOn Ω u x) (hq : q ∈ subDiffOn Ω u x) :
    HasGradientAt u p x := by
  obtain rfl := eq_of_mem_superDiffOn_of_mem_subDiffOn hΩ hp hq
  exact (hasGradientAt_iff_mem_superDiffOn_and_mem_subDiffOn hΩ).2 ⟨hp, hq⟩

/-- Uniqueness and differentiability at an interior point: if `x ∈ interior Ω`,
`p ∈ superDiffOn Ω u x`, and `q ∈ subDiffOn Ω u x`, then `p = gradient u x` and
`q = gradient u x`. -/
theorem eq_gradient_of_mem_superDiffOn_of_mem_subDiffOn [CompleteSpace E] {Ω : Set E} {u : E → ℝ}
    {x p q : E} (hx : x ∈ interior Ω) (hp : p ∈ superDiffOn Ω u x) (hq : q ∈ subDiffOn Ω u x) :
    p = gradient u x ∧ q = gradient u x := by
  have hΩ : Ω ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hx
  have hgrad : HasGradientAt u p x := hasGradientAt_of_mem_superDiffOn_of_mem_subDiffOn hΩ hp hq
  have hpq : p = q := eq_of_mem_superDiffOn_of_mem_subDiffOn hΩ hp hq
  exact ⟨hgrad.gradient.symm, hpq ▸ hgrad.gradient.symm⟩

/-- At an interior point where both `superDiffOn Ω u x` and `subDiffOn Ω u x` are nonempty, both
collapse to `{gradient u x}`. -/
theorem superDiffOn_eq_singleton_and_subDiffOn_eq_singleton [CompleteSpace E] {Ω : Set E}
    {u : E → ℝ} {x p q : E} (hx : x ∈ interior Ω) (hp : p ∈ superDiffOn Ω u x)
    (hq : q ∈ subDiffOn Ω u x) :
    superDiffOn Ω u x = {gradient u x} ∧ subDiffOn Ω u x = {gradient u x} := by
  obtain ⟨rfl, rfl⟩ := eq_gradient_of_mem_superDiffOn_of_mem_subDiffOn hx hp hq
  refine ⟨Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun r hr ↦ ?_⟩,
    Set.eq_singleton_iff_unique_mem.2 ⟨hq, fun r hr ↦ ?_⟩⟩
  · exact (eq_gradient_of_mem_superDiffOn_of_mem_subDiffOn hx hr hq).1
  · exact (eq_gradient_of_mem_superDiffOn_of_mem_subDiffOn hx hp hr).2

end ViscosityDiff

/-! ### 2. Contingent / Hadamard Directional Dini Derivatives -/

section ContingentDini

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The lower directional Dini derivative (upper contingent derivative) `∂⁻u(x; q) ∈ EReal` of
`u : E → ℝ` at `x : E` in direction `q : E`, defined as
`liminf_{(p, t) → (q, 0⁺)} (u (x + t • p) - u x) / t`. -/
noncomputable def contingentLowerDeriv (u : E → ℝ) (x q : E) : EReal :=
  Filter.liminf (fun p : E × ℝ ↦ (((u (x + p.2 • p.1) - u x) / p.2 : ℝ) : EReal))
    (𝓝 q ×ˢ 𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2511_11122.contingentLowerDeriv`. -/
theorem contingentLowerDeriv_def (u : E → ℝ) (x q : E) :
    contingentLowerDeriv u x q =
      Filter.liminf (fun p : E × ℝ ↦ (((u (x + p.2 • p.1) - u x) / p.2 : ℝ) : EReal))
        (𝓝 q ×ˢ 𝓝[>] (0 : ℝ)) := by rfl

/-- The upper directional Dini derivative (lower contingent derivative) `∂⁺u(x; q) ∈ EReal` of
`u : E → ℝ` at `x : E` in direction `q : E`, defined as
`limsup_{(p, t) → (q, 0⁺)} (u (x + t • p) - u x) / t`. -/
noncomputable def contingentUpperDeriv (u : E → ℝ) (x q : E) : EReal :=
  Filter.limsup (fun p : E × ℝ ↦ (((u (x + p.2 • p.1) - u x) / p.2 : ℝ) : EReal))
    (𝓝 q ×ˢ 𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2511_11122.contingentUpperDeriv`. -/
theorem contingentUpperDeriv_def (u : E → ℝ) (x q : E) :
    contingentUpperDeriv u x q =
      Filter.limsup (fun p : E × ℝ ↦ (((u (x + p.2 • p.1) - u x) / p.2 : ℝ) : EReal))
        (𝓝 q ×ˢ 𝓝[>] (0 : ℝ)) := by rfl

/-- Negation identity `contingentLowerDeriv (-u) x q = -contingentUpperDeriv u x q`. -/
theorem contingentLowerDeriv_neg_fun (u : E → ℝ) (x q : E) :
    contingentLowerDeriv (-u) x q = -contingentUpperDeriv u x q := by
  rw [contingentLowerDeriv_def, contingentUpperDeriv_def]
  have hfun :
      (fun p : E × ℝ ↦ ((((-u) (x + p.2 • p.1) - (-u) x) / p.2 : ℝ) : EReal)) =
        -(fun p : E × ℝ ↦ (((u (x + p.2 • p.1) - u x) / p.2 : ℝ) : EReal)) := by
    ext p
    simp only [Pi.neg_apply, ← EReal.coe_neg]
    congr 1
    ring
  rw [hfun, EReal.liminf_neg]

/-- Negation identity `contingentUpperDeriv (-u) x q = -contingentLowerDeriv u x q`. -/
theorem contingentUpperDeriv_neg_fun (u : E → ℝ) (x q : E) :
    contingentUpperDeriv (-u) x q = -contingentLowerDeriv u x q := by
  have h := contingentLowerDeriv_neg_fun (-u) x q
  rw [neg_neg] at h
  exact neg_eq_iff_eq_neg.1 h.symm

/-- Order relation `contingentLowerDeriv u x q ≤ contingentUpperDeriv u x q`. -/
theorem contingentLowerDeriv_le_contingentUpperDeriv (u : E → ℝ) (x q : E) :
    contingentLowerDeriv u x q ≤ contingentUpperDeriv u x q :=
  Filter.liminf_le_limsup

/-- `sup`-`inf` neighborhood formula for `contingentLowerDeriv`:
`∂⁻u(x; q) = sup_{δ > 0} inf { (u (x + t • q + t • z) - u x) / t : 0 < t ≤ δ, ‖z‖ ≤ δ }`. -/
theorem contingentLowerDeriv_eq_sSup_sInf (u : E → ℝ) (x q : E) :
    contingentLowerDeriv u x q =
      sSup {a : EReal | ∃ δ > (0 : ℝ),
        a = sInf ((fun p : ℝ × E ↦ (((u (x + p.1 • q + p.1 • p.2) - u x) / p.1 : ℝ) : EReal)) ''
          (Set.Ioc (0 : ℝ) δ ×ˢ Metric.closedBall (0 : E) δ))} := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt fun a ha ↦ ?_
    obtain ⟨b, hab, hbc⟩ := exists_between ha
    rw [contingentLowerDeriv_def] at hbc
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 (eventually_lt_of_lt_liminf hbc)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (show {r | P r} ∈ 𝓝 q from hP)
    obtain ⟨δ₂, hδ₂, hIoc⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (show {t | Q t} ∈ 𝓝[>] 0 from hQ)
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    refine lt_of_lt_of_le hab (le_trans ?_ (le_sSup ⟨δ, hδ, rfl⟩))
    refine le_sInf ?_
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    have hqz : P (q + z) := hball <| by
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        (Metric.mem_closedBall.1 hz).trans (min_le_left δ₁ δ₂)
    have htQ : Q t := hIoc ⟨ht.1, ht.2.trans (min_le_right δ₁ δ₂)⟩
    have hlt := hPQ hqz htQ
    rw [smul_add, ← add_assoc] at hlt
    exact hlt.le
  · refine sSup_le ?_
    rintro _ ⟨δ, hδ, rfl⟩
    rw [contingentLowerDeriv_def]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    have hmem : Metric.closedBall q δ ×ˢ Set.Ioc (0 : ℝ) δ ∈ 𝓝 q ×ˢ 𝓝[>] (0 : ℝ) :=
      prod_mem_prod (Metric.closedBall_mem_nhds q hδ)
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) Set.Ioo_subset_Ioc_self)
    refine Filter.Eventually.mono hmem fun p ⟨hp_ball, hp_Ioc⟩ ↦ ?_
    refine sInf_le ⟨(p.2, p.1 - q), ⟨hp_Ioc, ?_⟩, ?_⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.mem_closedBall.1 hp_ball
    · dsimp only
      rw [add_assoc, ← smul_add, add_sub_cancel]

/-- Upper comparison against the one-sided radial lower limit:
`contingentLowerDeriv u x q ≤ liminf_{t → 0⁺} (u (x + t • q) - u x) / t`. -/
theorem contingentLowerDeriv_le_liminf_radial (u : E → ℝ) (x q : E) :
    contingentLowerDeriv u x q ≤
      Filter.liminf (fun t : ℝ ↦ (((u (x + t • q) - u x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
  rw [contingentLowerDeriv_def]
  exact le_liminf_comp_of_tendsto (tendsto_const_nhds.prodMk tendsto_id)
    (fun p : E × ℝ ↦ (((u (x + p.2 • p.1) - u x) / p.2 : ℝ) : EReal))

/-- Lower comparison against the one-sided radial upper limit:
`limsup_{t → 0⁺} (u (x + t • q) - u x) / t ≤ contingentUpperDeriv u x q`. -/
theorem limsup_radial_le_contingentUpperDeriv (u : E → ℝ) (x q : E) :
    Filter.limsup (fun t : ℝ ↦ (((u (x + t • q) - u x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      contingentUpperDeriv u x q := by
  rw [contingentUpperDeriv_def]
  exact limsup_comp_le_of_tendsto (tendsto_const_nhds.prodMk tendsto_id)
    (fun p : E × ℝ ↦ (((u (x + p.2 • p.1) - u x) / p.2 : ℝ) : EReal))

/-- When `u` is locally Lipschitz at `x`, `contingentUpperDeriv u x q` equals the one-sided radial
upper directional derivative `limsup_{t → 0⁺} (u (x + t • q) - u x) / t`. -/
theorem contingentUpperDeriv_eq_limsup_radial_of_isLocallyLipschitzAt {u : E → ℝ} {x : E}
    (hu : VariationalAnalysis.IsLocallyLipschitzAt u x) (q : E) :
    contingentUpperDeriv u x q =
      Filter.limsup (fun t : ℝ ↦ (((u (x + t • q) - u x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
  refine le_antisymm ?_ (limsup_radial_le_contingentUpperDeriv u x q)
  obtain ⟨K, _, U, hU, hlip⟩ := hu
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hpath₁ : Tendsto (fun p : E × ℝ ↦ x + p.2 • p.1) (𝓝 q ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous (fun p : E × ℝ ↦ x + p.2 • p.1) :=
      continuous_const.add (continuous_snd.smul continuous_fst)
    have h0 : Tendsto (fun p : E × ℝ ↦ x + p.2 • p.1) (𝓝 (q, (0 : ℝ))) (𝓝 x) := by
      simpa using hcont.tendsto (q, (0 : ℝ))
    exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  have hpath₂ : Tendsto (fun p : E × ℝ ↦ x + p.2 • q) (𝓝 q ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous (fun p : E × ℝ ↦ x + p.2 • q) :=
      continuous_const.add (continuous_snd.smul continuous_const)
    have h0 : Tendsto (fun p : E × ℝ ↦ x + p.2 • q) (𝓝 (q, (0 : ℝ))) (𝓝 x) := by
      simpa using hcont.tendsto (q, (0 : ℝ))
    exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  have hball_q : ∀ᶠ p : E × ℝ in 𝓝 q ×ˢ 𝓝[>] (0 : ℝ), ‖p.1 - q‖ < ε / (K + 1) := by
    have hmem : Metric.ball q (ε / (K + 1)) ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 q ×ˢ 𝓝[>] (0 : ℝ) :=
      prod_mem_prod (Metric.ball_mem_nhds q (by positivity)) univ_mem
    refine Filter.Eventually.mono hmem fun p hp ↦ ?_
    simpa [Metric.mem_ball, dist_eq_norm] using hp.1
  have hev : ∀ᶠ p : E × ℝ in 𝓝 q ×ˢ 𝓝[>] (0 : ℝ),
      (((u (x + p.2 • p.1) - u x) / p.2 : ℝ) : EReal) ≤
        (((u (x + p.2 • q) - u x) / p.2 : ℝ) : EReal) + (ε : EReal) := by
    have hpos : ∀ᶠ p : E × ℝ in 𝓝 q ×ˢ 𝓝[>] (0 : ℝ), 0 < p.2 :=
      Filter.Eventually.mono (prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))
        fun _ hp ↦ hp.2
    filter_upwards [hpath₁.eventually hU, hpath₂.eventually hU, hball_q, hpos]
      with p hp₁ hp₂ hp_ball ht
    have hdiff : u (x + p.2 • p.1) - u (x + p.2 • q) ≤ K * (p.2 * ‖p.1 - q‖) := by
      have h1 := (le_abs_self _).trans (hlip _ hp₁ _ hp₂)
      rw [show (x + p.2 • p.1) - (x + p.2 • q) = p.2 • (p.1 - q) by
        rw [smul_sub]; abel, norm_smul, Real.norm_of_nonneg ht.le] at h1
      linarith
    have hK_bd : K * ‖p.1 - q‖ ≤ ε := by
      calc K * ‖p.1 - q‖ ≤ (K + 1) * ‖p.1 - q‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ (K + 1) * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hp_ball.le (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff,
      show (u (x + p.2 • q) - u x) / p.2 + ε = (u (x + p.2 • q) - u x + ε * p.2) / p.2 by
        field_simp [ht.ne'],
      div_le_div_iff_of_pos_right ht]
    nlinarith
  have hlim_le :
      contingentUpperDeriv u x q ≤
        Filter.limsup (fun p : E × ℝ ↦ (((u (x + p.2 • q) - u x) / p.2 : ℝ) : EReal) + (ε : EReal))
          (𝓝 q ×ˢ 𝓝[>] (0 : ℝ)) := by
    rw [contingentUpperDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun _ ha ↦ (hev.and ha).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  have hadd_le := hlim_le.trans (EReal.limsup_add_le
    (.inr (by simp)) (.inr (by simp)))
  rw [Filter.limsup_const] at hadd_le
  have hsnd := limsup_comp_le_of_tendsto
    (tendsto_snd : Tendsto Prod.snd (𝓝 q ×ˢ 𝓝[>] (0 : ℝ)) (𝓝[>] 0))
    (fun t : ℝ ↦ (((u (x + t • q) - u x) / t : ℝ) : EReal))
  exact hadd_le.trans (add_le_add hsnd le_rfl)

/-- When `u` is locally Lipschitz at `x`, `contingentLowerDeriv u x q` equals the one-sided radial
lower directional derivative `liminf_{t → 0⁺} (u (x + t • q) - u x) / t`. -/
theorem contingentLowerDeriv_eq_liminf_radial_of_isLocallyLipschitzAt {u : E → ℝ} {x : E}
    (hu : VariationalAnalysis.IsLocallyLipschitzAt u x) (q : E) :
    contingentLowerDeriv u x q =
      Filter.liminf (fun t : ℝ ↦ (((u (x + t • q) - u x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
  have h := contingentUpperDeriv_eq_limsup_radial_of_isLocallyLipschitzAt hu.neg q
  rw [contingentUpperDeriv_neg_fun] at h
  have hfun :
      (fun t : ℝ ↦ ((((-u) (x + t • q) - (-u) x) / t : ℝ) : EReal)) =
        -(fun t : ℝ ↦ (((u (x + t • q) - u x) / t : ℝ) : EReal)) := by
    ext t
    simp only [Pi.neg_apply, ← EReal.coe_neg]
    congr 1
    ring
  rw [hfun, EReal.limsup_neg] at h
  exact neg_injective h

end ContingentDini

/-! ### 3. Dini--Viscosity Duality -/

section DiniViscosityDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma forall_contingentUpperDeriv_le_of_mem_superDiffOn {Ω : Set E} {u : E → ℝ}
    {x p : E} (hΩ : Ω ∈ 𝓝 x) (hp : p ∈ superDiffOn Ω u x) (q : E) :
    contingentUpperDeriv u x q ≤ (⟪p, q⟫_ℝ : EReal) := by
  have hnhds : 𝓝[Ω] x = 𝓝 x := nhdsWithin_eq_nhds.2 hΩ
  refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [← EReal.coe_add, contingentUpperDeriv_def]
  let η : ℝ := ε / (2 * (‖q‖ + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hp_nhds := hp.2 η hη
  rw [hnhds] at hp_nhds
  have hpath : Tendsto (fun r : E × ℝ ↦ x + r.2 • r.1) (𝓝 q ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous (fun r : E × ℝ ↦ x + r.2 • r.1) :=
      continuous_const.add (continuous_snd.smul continuous_fst)
    have h0 : Tendsto (fun r : E × ℝ ↦ x + r.2 • r.1) (𝓝 (q, (0 : ℝ))) (𝓝 x) := by
      simpa using hcont.tendsto (q, (0 : ℝ))
    exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  let δ : ℝ := min 1 (ε / (2 * (‖p‖ + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hr_ball : ∀ᶠ r : E × ℝ in 𝓝 q ×ˢ 𝓝[>] (0 : ℝ), r.1 ∈ Metric.ball q δ :=
    Filter.Eventually.mono (prod_mem_prod (Metric.ball_mem_nhds q hδ) univ_mem) fun _ hr ↦ hr.1
  have ht_pos : ∀ᶠ r : E × ℝ in 𝓝 q ×ˢ 𝓝[>] (0 : ℝ), 0 < r.2 :=
    Filter.Eventually.mono (prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))
      fun _ ht ↦ ht.2
  refine ereal_limsup_le_of_eventually_le ?_
  filter_upwards [hpath.eventually hp_nhds, hr_ball, ht_pos] with r hr hball ht0
  rw [Metric.mem_ball, dist_eq_norm] at hball
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le] at hr
  have hr_norm : ‖r.1‖ ≤ ‖q‖ + 1 := by
    have h1 := norm_le_norm_add_norm_sub' r.1 q
    linarith [hball.le.trans (min_le_left 1 _)]
  have hinner_diff : ⟪p, r.1⟫_ℝ - ⟪p, q⟫_ℝ ≤ ε / 2 := by
    rw [← inner_sub_right]
    have hcs := (real_inner_le_norm p (r.1 - q)).trans
      (mul_le_mul_of_nonneg_left (hball.le.trans (min_le_right _ _)) (norm_nonneg p))
    calc ⟪p, r.1 - q⟫_ℝ ≤ ‖p‖ * (ε / (2 * (‖p‖ + 1))) := hcs
      _ ≤ (‖p‖ + 1) * (ε / (2 * (‖p‖ + 1))) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  have hη_bd : η * ‖r.1‖ ≤ ε / 2 := by
    calc η * ‖r.1‖ ≤ η * (‖q‖ + 1) := mul_le_mul_of_nonneg_left hr_norm hη.le
      _ = ε / 2 := by dsimp [η]; field_simp
  rw [EReal.coe_le_coe_iff, div_le_iff₀ ht0]
  nlinarith

private lemma mem_superDiffOn_of_forall_contingentUpperDeriv_le [FiniteDimensional ℝ E]
    {Ω : Set E} {u : E → ℝ} {x p : E} (hx : x ∈ Ω)
    (hq : ∀ q : E, contingentUpperDeriv u x q ≤ (⟪p, q⟫_ℝ : EReal)) :
    p ∈ superDiffOn Ω u x := by
  refine ⟨hx, fun ε hε ↦ ?_⟩
  have hcov : ∀ q : E, ∃ δ : ℝ, 0 < δ ∧
      (∀ r ∈ Metric.ball q δ, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        (u (x + t • r) - u x) / t < ⟪p, q⟫_ℝ + ε / 2) ∧
      δ * ‖p‖ < ε / 2 := by
    intro q
    have hlt : contingentUpperDeriv u x q < ((⟪p, q⟫_ℝ + ε / 2 : ℝ) : EReal) :=
      (hq q).trans_lt (by rw [EReal.coe_lt_coe_iff]; linarith)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1
      (eventually_lt_of_limsup_lt (by simpa [contingentUpperDeriv_def] using hlt))
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.1 (show {r | P r} ∈ 𝓝 q from hP)
    obtain ⟨δ₂, hδ₂, hIoc⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (show {t | Q t} ∈ 𝓝[>] 0 from hQ)
    let δ : ℝ := min (min δ₁ δ₂) (ε / (2 * (‖p‖ + 1)))
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (div_pos hε (by positivity))
    refine ⟨δ, hδ, fun r hr t ht ↦ ?_, ?_⟩
    · have hrP : P r := hball <|
        (Metric.mem_ball.1 hr).trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have htQ : Q t := hIoc
        ⟨ht.1, ht.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
      exact EReal.coe_lt_coe_iff.1 (hPQ hrP htQ)
    · calc δ * ‖p‖ ≤ (ε / (2 * (‖p‖ + 1))) * ‖p‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg p)
        _ < (ε / (2 * (‖p‖ + 1))) * (‖p‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one ‖p‖) (div_pos hε (by positivity))
        _ = ε / 2 := by field_simp
  choose δ hδ_pos hδ_spec hδ_norm using hcov
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun q ↦ Metric.ball q (δ q))
    (fun _ ↦ Metric.isOpen_ball)
    (fun q _ ↦ Set.mem_iUnion.2 ⟨q, Metric.mem_ball_self (hδ_pos q)⟩)
  have hδ₀ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q ∈ F, δ₀ ≤ δ q := by
    classical
    clear hF
    induction F using Finset.induction with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨δ₁, hδ₁, hs⟩ := ih
      exact ⟨min (δ a) δ₁, lt_min (hδ_pos a) hδ₁, fun q hq ↦ by
        rcases Finset.mem_insert.1 hq with rfl | hqs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hs q hqs)⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := hδ₀
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ₀_pos)] with y hy
  by_cases hyx : y = x
  · subst hyx; simp
  let t : ℝ := ‖y - x‖
  have ht_pos : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  have ht_lt : t < δ₀ := by simpa [t, Metric.mem_ball, dist_eq_norm] using hy
  let r : E := t⁻¹ • (y - x)
  have hr_norm : ‖r‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le), inv_mul_cancel₀ ht_pos.ne']
  have hr_sphere : r ∈ Metric.sphere (0 : E) 1 := by simpa [Metric.mem_sphere, dist_zero_right]
  obtain ⟨q, hqF, hqr⟩ := Set.mem_iUnion₂.1 (hF hr_sphere)
  have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) (δ q) := ⟨ht_pos, ht_lt.trans_le (hδ₀_le q hqF)⟩
  have hquot := hδ_spec q r hqr t ht_Ioo
  have htr : x + t • r = y := by
    dsimp [r]; rw [smul_inv_smul₀ ht_pos.ne', add_sub_cancel]
  rw [htr] at hquot
  have hinner_diff : ⟪p, q⟫_ℝ - ⟪p, r⟫_ℝ < ε / 2 := by
    rw [← inner_sub_right]
    have hqr' : ‖q - r‖ < δ q := by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hqr
    calc ⟪p, q - r⟫_ℝ ≤ ‖p‖ * ‖q - r‖ := real_inner_le_norm p (q - r)
      _ ≤ ‖p‖ * δ q := mul_le_mul_of_nonneg_left hqr'.le (norm_nonneg p)
      _ < ε / 2 := by rw [mul_comm]; exact hδ_norm q
  have hquot' : (u y - u x) / t < ⟪p, r⟫_ℝ + ε := by linarith
  have hmul := (mul_lt_mul_of_pos_right hquot' ht_pos)
  rw [div_mul_cancel₀ _ ht_pos.ne', add_mul, mul_comm ⟪p, r⟫_ℝ t, ← inner_smul_right] at hmul
  have hpr : t • r = y - x := by dsimp [r]; exact smul_inv_smul₀ ht_pos.ne' (y - x)
  rw [hpr] at hmul
  dsimp [t] at hmul
  linarith

/-- Characterization of `superDiffOn` on an open set in finite dimension via `contingentUpperDeriv`:
`p ∈ superDiffOn Ω u x ↔ ∀ q : E, contingentUpperDeriv u x q ≤ (⟪p, q⟫_ℝ : EReal)`. -/
theorem mem_superDiffOn_iff_forall_contingentUpperDeriv_le [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} {x p : E} (hx : x ∈ Ω) :
    p ∈ superDiffOn Ω u x ↔ ∀ q : E, contingentUpperDeriv u x q ≤ (⟪p, q⟫_ℝ : EReal) :=
  ⟨fun hp q ↦ forall_contingentUpperDeriv_le_of_mem_superDiffOn (hΩ.mem_nhds hx) hp q,
    mem_superDiffOn_of_forall_contingentUpperDeriv_le hx⟩

/-- Characterization of `subDiffOn` on an open set in finite dimension via `contingentLowerDeriv`:
`p ∈ subDiffOn Ω u x ↔ ∀ q : E, (⟪p, q⟫_ℝ : EReal) ≤ contingentLowerDeriv u x q`. -/
theorem mem_subDiffOn_iff_forall_le_contingentLowerDeriv [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} {x p : E} (hx : x ∈ Ω) :
    p ∈ subDiffOn Ω u x ↔ ∀ q : E, (⟪p, q⟫_ℝ : EReal) ≤ contingentLowerDeriv u x q := by
  have hneg : p ∈ subDiffOn Ω u x ↔ -p ∈ superDiffOn Ω (-u) x := by
    simpa using (mem_superDiffOn_neg_iff (Ω := Ω) (u := u) (x := x) (p := -p)).symm
  rw [hneg, mem_superDiffOn_iff_forall_contingentUpperDeriv_le hΩ hx]
  refine forall_congr' fun q ↦ ?_
  rw [contingentUpperDeriv_neg_fun, inner_neg_left, EReal.coe_neg, ereal_neg_le_neg_iff]

/-- Set-equality form of Dini--super-differential duality on an open set in finite dimension. -/
theorem superDiffOn_eq_setOf_contingentUpperDeriv_le [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ : IsOpen Ω) (u : E → ℝ) {x : E} (hx : x ∈ Ω) :
    superDiffOn Ω u x = {p : E | ∀ q : E, contingentUpperDeriv u x q ≤ (⟪p, q⟫_ℝ : EReal)} := by
  ext p
  exact mem_superDiffOn_iff_forall_contingentUpperDeriv_le hΩ hx

/-- Set-equality form of Dini--sub-differential duality on an open set in finite dimension. -/
theorem subDiffOn_eq_setOf_le_contingentLowerDeriv [FiniteDimensional ℝ E] {Ω : Set E}
    (hΩ : IsOpen Ω) (u : E → ℝ) {x : E} (hx : x ∈ Ω) :
    subDiffOn Ω u x = {p : E | ∀ q : E, (⟪p, q⟫_ℝ : EReal) ≤ contingentLowerDeriv u x q} := by
  ext p
  exact mem_subDiffOn_iff_forall_le_contingentLowerDeriv hΩ hx

end DiniViscosityDuality


end Papers.arxiv_2511_11122
