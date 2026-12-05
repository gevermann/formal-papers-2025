module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Shumo Cui, Kailiang Wu, Tao
   Xiong, Baoyue Yu, "Bound-Preserving WENO Schemes for Temple-class systems", arXiv:2510.04123,
   https://arxiv.org/abs/2510.04123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04123.FluxLimiter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parametrized BP Flux Limiter (Step 3 Geometry and Errata)

Formalizes Step 3 `(a)`–`(f)` (`\label{sec:1594}`, `paper.tex:914-945`, Figures
`\ref{fig:sub2}`–`\ref{fig:sub5}`, and the Remark at `paper.tex:991-993`) of `arXiv:2510.04123`,
constructs the repaired Step 3 rectangle `S₃ ⊆ S₂` guaranteeing `h(θ; vMax) ≤ 0` for concave
level-set functions, and proves four counterexamples to erroneous literal conditions in Step 3.

## Main declarations

* `Papers.arxiv_2510_04123.HasLineTangent`, `Papers.arxiv_2510_04123.concaveOn_le_tangent`,
  `Papers.arxiv_2510_04123.hasLineTangent_of_concaveOn_hasFDerivAt`,
  `Papers.arxiv_2510_04123.tangent_origin_strict`,
  `Papers.arxiv_2510_04123.step3_remark_slope_eq`: concave tangent-support calculus and the
  Slope Remark (`m(l₁) = m(Oa) ⟹ a ∈ Ω_max`).
* `Papers.arxiv_2510_04123.step3Intersect`, `Papers.arxiv_2510_04123.step3b_mem_omegaMax`,
  `Papers.arxiv_2510_04123.step3e_mem_omegaMax`,
  `Papers.arxiv_2510_04123.step3f_mem_omegaMax`,
  `Papers.arxiv_2510_04123.step3c_i_mem_omegaMax`,
  `Papers.arxiv_2510_04123.step3c_ii_bstar_mem_omegaMax`,
  `Papers.arxiv_2510_04123.step3c_ii_fallback_mem_omegaMax`,
  `Papers.arxiv_2510_04123.step3d_mem_omegaMax`,
  `Papers.arxiv_2510_04123.step3_of_pos_at_corner`,
  `Papers.arxiv_2510_04123.step3_exists_box`: repaired Step 3(a)–(f) geometry and constructive
  rectangle `S₃ ⊆ S₂`.
* `Papers.arxiv_2510_04123.not_step3_of_corner_alone`,
  `Papers.arxiv_2510_04123.not_step3c_of_swapped_slope`,
  `Papers.arxiv_2510_04123.step3c_i_counterexample_positive_m2`,
  `Papers.arxiv_2510_04123.step3c_ii_counterexample_negative_y_bstar`: counterexamples to
  corner-only checking (`paper.tex:915`), swapped `m(l₁)` range (`paper.tex:925, 933`),
  unguarded `m(l₂) > 0` in Step 3(c)(i) (`paper.tex:927`), and unguarded `y(b_*) < 0` in
  Step 3(c)(ii) (`paper.tex:929`).

## Source correspondence

* `paper.tex:914-945, 991-993` (Step 3 `(a)`–`(f)`, Figures `\ref{fig:sub2}`–`\ref{fig:sub5}`,
  Remark): all declarations above.

## Formalization Notes

* `paper.tex:915`: defines the active index set `I` solely by `h(a; vMax) > 0` at the top-right
  corner `a = (Λ_-^2, Λ_+^2)` of `S₂`; however `f(0, 0) ≤ 0` and `f(a) ≤ 0` do not prevent
  `f > 0` elsewhere on `S₂` (`not_step3_of_corner_alone`).
* `paper.tex:925, 933`: Step 3(c) and Step 3(d) swap `(0, m(Oa))` and `(m(Oa), +∞)`; Figures
  `\ref{fig:sub3}`–`\ref{fig:sub5}` and `not_step3c_of_swapped_slope` confirm Step 3(c) requires
  `m(l₁) > m(Oa)` and Step 3(d) requires `m(l₁) ∈ (0, m(Oa))`.
* `paper.tex:927`: in Step 3(c)(i) (`b₂ ∉ Ω_max`), choosing `b₄ = l₁ ∩ l₂` can violate
  `b₄.1 ∈ [0, b₁.1]` or `(b₄.1, 0) ∈ Ω_max` when `m(l₂) > 0`
  (`step3c_i_counterexample_positive_m2`); the sharp repair requires `m(l₂) ≤ 0` or vertical
  (falling back to `Ob₂ ∩ l₁`).
* `paper.tex:929`: in Step 3(c)(ii) (`b₂ ∈ Ω_max`), testing only `b_* ∈ Ω_max` and
  `θ(b_*).1 ≤ θ(b₁).1` permits `θ(b_*).2 < 0` (`step3c_ii_counterexample_negative_y_bstar`);
  the sharp repair checks `0 ≤ θ(b_*).2 ≤ θ(b₁).2`, `0 ≤ θ(b_*).1`, and `m(l₂) ≤ 0` before using
  `b_*`, falling back to `Ob₂ ∩ l₁`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04123

open Set

/-! ### 1. Supporting Tangent Lines for Concave Functions -/

/-- Outward tangent-support certificate for a curve `{θ ∈ D | f θ = 0}` at basepoint `b` with
outward normal `n`: `b ∈ D`, `f b = 0`, `n ≠ 0`, and `f θ ≤ n.1 * (θ.1 - b.1) + n.2 * (θ.2 - b.2)`
for all `θ ∈ D` (`paper.tex:921`). -/
structure HasLineTangent (D : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) (b n : ℝ × ℝ) : Prop where
  /-- Basepoint lies in the concave domain `D`. -/
  mem_dom : b ∈ D
  /-- Basepoint lies on the level curve `f b = 0`. -/
  zero_at : f b = 0
  /-- Outward normal is nonzero so the tangent line is well-defined. -/
  normal_ne : n ≠ 0
  /-- Concave upper bound by the tangent affine function on `D`. -/
  le_tangent : ∀ θ ∈ D, f θ ≤ n.1 * (θ.1 - b.1) + n.2 * (θ.2 - b.2)

/-- Supporting tangent-hyperplane inequality for a differentiable concave function on its convex
domain `D` (`paper.tex:921`). -/
theorem concaveOn_le_tangent {D : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ}
    (hf : ConcaveOn ℝ D f) {b : ℝ × ℝ} {df : (ℝ × ℝ) →L[ℝ] ℝ}
    (hb : b ∈ D) (hderiv : HasFDerivAt f df b) {θ : ℝ × ℝ} (hθ : θ ∈ D) :
    f θ ≤ f b + df (θ - b) := by
  let g : ℝ → ℝ × ℝ := fun t ↦ b + t • (θ - b)
  have hg : HasDerivAt g (θ - b) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • (θ - b)) ((1 : ℝ) • (θ - b)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (θ - b)
    simpa [g, one_smul] using h1.const_add b
  have hb0 : b = g 0 := by simp [g]
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (g t)) (df (θ - b)) 0 :=
    (hb0 ▸ hderiv).comp_hasDerivAt 0 hg
  have htend : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (f (g t) - f b))
      (nhdsWithin 0 (Ioi 0)) (nhds (df (θ - b))) := by
    have ht := hcomp.tendsto_slope_zero_right
    simpa [g, zero_smul, add_zero, slope_def_module, smul_eq_mul] using ht
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, f θ - f b ≤ t⁻¹ * (f (g t) - f b) := by
    intro t ht
    have hgt : g t = (1 - t) • b + t • θ := by
      ext <;> simp only [g, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> ring
    have hconc := hf.2 hb hθ (show (0 : ℝ) ≤ 1 - t by linarith [ht.2])
      (show (0 : ℝ) ≤ t from ht.1.le) (by ring)
    rw [← hgt] at hconc
    simp only [smul_eq_mul] at hconc
    have hmul : t * (f θ - f b) ≤ f (g t) - f b := by linarith
    have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ht.1.le)
    rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hinv
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), f θ - f b ≤ t⁻¹ * (f (g t) - f b) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hbound
  have hle : f θ - f b ≤ df (θ - b) := le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
  linarith

/-- Package `ConcaveOn` + `HasFDerivAt` + `0 < f a` into `HasLineTangent` with nonzero outward
normal `(df (1, 0), df (0, 1))`. -/
lemma hasLineTangent_of_concaveOn_hasFDerivAt {D : Set (ℝ × ℝ)}
    {f : (ℝ × ℝ) → ℝ} (hf : ConcaveOn ℝ D f) {b a : ℝ × ℝ} {df : (ℝ × ℝ) →L[ℝ] ℝ}
    (hb : b ∈ D) (ha : a ∈ D) (hfb : f b = 0) (hfa : 0 < f a)
    (hderiv : HasFDerivAt f df b) :
    HasLineTangent D f b (df (1, 0), df (0, 1)) := by
  have hle : ∀ θ ∈ D, f θ ≤ df (1, 0) * (θ.1 - b.1) + df (0, 1) * (θ.2 - b.2) := by
    intro θ hθ
    have htan := concaveOn_le_tangent hf hb hderiv hθ
    have hdecomp : θ - b = (θ.1 - b.1) • ((1, 0) : ℝ × ℝ) +
        (θ.2 - b.2) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    have hdf : df (θ - b) = df (1, 0) * (θ.1 - b.1) + df (0, 1) * (θ.2 - b.2) := by
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        mul_comm _ (df (1, 0)), mul_comm _ (df (0, 1))]
    linarith [htan, hfb, hdf]
  have hne : (df (1, 0), df (0, 1)) ≠ 0 := by
    intro hz
    have h1 : df (1, 0) = 0 := congrArg Prod.fst hz
    have h2 : df (0, 1) = 0 := congrArg Prod.snd hz
    have hle_a := hle a ha
    rw [h1, h2, zero_mul, zero_mul, add_zero] at hle_a
    linarith
  exact ⟨hb, hfb, hne, hle⟩

/-- Along the ray `Oa`, `0 < f a` at `a ∈ D` and `b₁ = t • a` with `t ∈ [0, 1)` force
`0 < n.1 * a.1 + n.2 * a.2` and `0 ≤ n.1 * b₁.1 + n.2 * b₁.2` (strictly positive if `0 < t`),
so the origin lies on the `Ω_max` side of `l₁` (`paper.tex:921`). -/
lemma tangent_origin_strict {D : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} {b₁ n a : ℝ × ℝ}
    (htan : HasLineTangent D f b₁ n) (ha : a ∈ D) (hfa : 0 < f a)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hb : b₁ = t • a) :
    0 < n.1 * a.1 + n.2 * a.2 ∧ 0 ≤ n.1 * b₁.1 + n.2 * b₁.2 ∧
      (0 < t → 0 < n.1 * b₁.1 + n.2 * b₁.2) := by
  have hle := htan.le_tangent a ha
  have hdiff : n.1 * (a.1 - b₁.1) + n.2 * (a.2 - b₁.2) =
      (1 - t) * (n.1 * a.1 + n.2 * a.2) := by
    rw [hb]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hpos_one_sub : 0 < 1 - t := sub_pos.mpr ht1
  have hpos_prod : 0 < (1 - t) * (n.1 * a.1 + n.2 * a.2) := by linarith [hfa, hle, hdiff]
  have hna : 0 < n.1 * a.1 + n.2 * a.2 :=
    pos_of_mul_pos_right hpos_prod hpos_one_sub.le
  have hnb : n.1 * b₁.1 + n.2 * b₁.2 = t * (n.1 * a.1 + n.2 * a.2) := by
    rw [hb]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  exact ⟨hna, hnb ▸ mul_nonneg ht0 hna.le, fun htpos ↦ hnb ▸ mul_pos htpos hna⟩

/-- Slope Remark (`paper.tex:991-993`): if the tangent line `l₁` at `b₁ = t • a` has slope
`m(l₁) = -n.1 / n.2` equal to `m(Oa) = a.2 / a.1`, then `a ∈ Ω_max` (`f a ≤ 0`). -/
theorem step3_remark_slope_eq {D : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} {b₁ n a : ℝ × ℝ}
    (htan : HasLineTangent D f b₁ n) (ha : a ∈ D) (ha1 : a.1 ≠ 0) (hn2 : n.2 ≠ 0)
    {t : ℝ} (hb : b₁ = t • a) (hslope : -n.1 / n.2 = a.2 / a.1) :
    f a ≤ 0 := by
  have hdot : n.1 * a.1 + n.2 * a.2 = 0 := by
    have hq : -n.1 * a.1 = a.2 * n.2 := (div_eq_div_iff hn2 ha1).mp hslope
    linarith
  have hle := htan.le_tangent a ha
  have hdiff : n.1 * (a.1 - b₁.1) + n.2 * (a.2 - b₁.2) =
      (1 - t) * (n.1 * a.1 + n.2 * a.2) := by
    rw [hb]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hdiff, hdot, mul_zero] at hle
  exact hle

/-! ### 2. Repaired Step 3 Geometry `(a)`–`(f)` -/

/-- Intersection point `b₄ = l₁ ∩ l₂` of tangent lines `n.1 (θ.1 - b₁.1) + n.2 (θ.2 - b₁.2) = 0`
and `n'.1 (θ.1 - b₃.1) + n'.2 (θ.2 - b₃.2) = 0` (`paper.tex:927-930`). -/
def step3Intersect (b₁ n b₃ n' : ℝ × ℝ) : ℝ × ℝ :=
  let c₁ := n.1 * b₁.1 + n.2 * b₁.2
  let c₂ := n'.1 * b₃.1 + n'.2 * b₃.2
  let det := n.1 * n'.2 - n.2 * n'.1
  ((c₁ * n'.2 - n.2 * c₂) / det, (n.1 * c₂ - c₁ * n'.1) / det)

/-- Definitional expansion of `step3Intersect`. -/
theorem step3Intersect_def (b₁ n b₃ n' : ℝ × ℝ) :
    step3Intersect b₁ n b₃ n' =
      let c₁ := n.1 * b₁.1 + n.2 * b₁.2
      let c₂ := n'.1 * b₃.1 + n'.2 * b₃.2
      let det := n.1 * n'.2 - n.2 * n'.1
      ((c₁ * n'.2 - n.2 * c₂) / det, (n.1 * c₂ - c₁ * n'.1) / det) := by rfl

private lemma step3Intersect_eq_lines {b₁ n b₃ n' : ℝ × ℝ}
    (hdet : n.1 * n'.2 - n.2 * n'.1 ≠ 0) :
    let p := step3Intersect b₁ n b₃ n'
    n.1 * p.1 + n.2 * p.2 = n.1 * b₁.1 + n.2 * b₁.2 ∧
      n'.1 * p.1 + n'.2 * p.2 = n'.1 * b₃.1 + n'.2 * b₃.2 := by
  intro p
  dsimp only [p, step3Intersect]
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring

/-- Step 3(b) (`paper.tex:923`, Figure `\ref{fig:sub2}`): when `m(l₁) < 0` (`0 < n.1` and
`0 < n.2`), the entire rectangle `rectBox b₁.1 b₁.2` lies in `Ω_max`. -/
theorem step3b_mem_omegaMax {D : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} {b₁ n : ℝ × ℝ}
    (htan : HasLineTangent D f b₁ n) (hn1 : 0 < n.1) (hn2 : 0 < n.2)
    (hsub : rectBox b₁.1 b₁.2 ⊆ D) :
    ∀ θ ∈ rectBox b₁.1 b₁.2, f θ ≤ 0 := by
  intro θ hθ
  have hθD := hsub hθ
  rw [mem_rectBox_iff] at hθ
  have h1 : n.1 * (θ.1 - b₁.1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn1.le (sub_nonpos.mpr hθ.1.2)
  have h2 : n.2 * (θ.2 - b₁.2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn2.le (sub_nonpos.mpr hθ.2.2)
  exact (htan.le_tangent θ hθD).trans (add_nonpos h1 h2)

/-- Step 3(e) (`paper.tex:935`, `m(l₁) = +∞`): when `0 < n.1` and `n.2 = 0`, the entire rectangle
`rectBox b₁.1 aP` lies in `Ω_max`. -/
theorem step3e_mem_omegaMax {D : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} {b₁ n : ℝ × ℝ} (aP : ℝ)
    (htan : HasLineTangent D f b₁ n) (hn1 : 0 < n.1) (hn2 : n.2 = 0)
    (hsub : rectBox b₁.1 aP ⊆ D) :
    ∀ θ ∈ rectBox b₁.1 aP, f θ ≤ 0 := by
  intro θ hθ
  have hθD := hsub hθ
  rw [mem_rectBox_iff] at hθ
  have h1 : n.1 * (θ.1 - b₁.1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn1.le (sub_nonpos.mpr hθ.1.2)
  have h2 : n.2 * (θ.2 - b₁.2) = 0 := by rw [hn2, zero_mul]
  exact (htan.le_tangent θ hθD).trans (by linarith)

/-- Step 3(f) (`paper.tex:937`, `m(l₁) = 0`): when `n.1 = 0` and `0 < n.2`, the entire rectangle
`rectBox aM b₁.2` lies in `Ω_max`. -/
theorem step3f_mem_omegaMax {D : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} {b₁ n : ℝ × ℝ} (aM : ℝ)
    (htan : HasLineTangent D f b₁ n) (hn1 : n.1 = 0) (hn2 : 0 < n.2)
    (hsub : rectBox aM b₁.2 ⊆ D) :
    ∀ θ ∈ rectBox aM b₁.2, f θ ≤ 0 := by
  intro θ hθ
  have hθD := hsub hθ
  rw [mem_rectBox_iff] at hθ
  have h1 : n.1 * (θ.1 - b₁.1) = 0 := by rw [hn1, zero_mul]
  have h2 : n.2 * (θ.2 - b₁.2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn2.le (sub_nonpos.mpr hθ.2.2)
  exact (htan.le_tangent θ hθD).trans (by linarith)

/-- Step 3(c) `Ob₂ ∩ l₁` fallback (`paper.tex:929-931`, Figure `\ref{fig:sub5}`): for `n.1 > 0`
and `n.2 < 0` with `0 ≤ n.1 * b₁.1 + n.2 * b₁.2` and `0 ≤ b₁.2`, the intercept
`xInt := (n.1 * b₁.1 + n.2 * b₁.2) / n.1` satisfies `0 ≤ xInt ≤ b₁.1` and `rectBox xInt aP ⊆ Ω_max`.
-/
theorem step3c_ii_fallback_mem_omegaMax {D : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} {b₁ n : ℝ × ℝ}
    (aP : ℝ) (htan : HasLineTangent D f b₁ n) (hn1 : 0 < n.1) (hn2 : n.2 < 0)
    (hb12 : 0 ≤ b₁.2) (hc1 : 0 ≤ n.1 * b₁.1 + n.2 * b₁.2) :
    let xInt := (n.1 * b₁.1 + n.2 * b₁.2) / n.1
    0 ≤ xInt ∧ xInt ≤ b₁.1 ∧ (rectBox xInt aP ⊆ D → ∀ θ ∈ rectBox xInt aP, f θ ≤ 0) := by
  intro xInt
  have hx0 : 0 ≤ xInt := div_nonneg hc1 hn1.le
  have hx_le : xInt ≤ b₁.1 := by
    rw [div_le_iff₀ hn1]
    nlinarith [hb12, hn2]
  refine ⟨hx0, hx_le, fun hsub θ hθ ↦ ?_⟩
  have hθD := hsub hθ
  rw [mem_rectBox_iff] at hθ
  have hx_mul : n.1 * θ.1 ≤ n.1 * b₁.1 + n.2 * b₁.2 := by
    have h := mul_le_mul_of_nonneg_left hθ.1.2 hn1.le
    rwa [mul_div_cancel₀ _ hn1.ne'] at h
  have hy_nonpos : n.2 * θ.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn2.le hθ.2.1
  have hle := htan.le_tangent θ hθD
  linarith

/-- Repaired Step 3(c)(i) (`paper.tex:927`, Figure `\ref{fig:sub3}`): when `0 < n.1`, `n.2 < 0`
(`m(l₁) > m(Oa)`), `b₃ = (x₃, 0)` with `0 ≤ x₃ ≤ b₁.1`, and `l₂` has `0 < n'.1` and `0 ≤ n'.2`
(`m(l₂) ≤ 0` or vertical), the intersection `b₄ = step3Intersect b₁ n b₃ n'` lies inside
`[0, x₃] × [0, b₁.2]` and guarantees `rectBox b₄.1 aP ⊆ Ω_max`. -/
theorem step3c_i_mem_omegaMax {D : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} {b₁ n b₃ n' : ℝ × ℝ}
    (aP : ℝ) (htan1 : HasLineTangent D f b₁ n) (htan2 : HasLineTangent D f b₃ n')
    (hn1 : 0 < n.1) (hn2 : n.2 < 0) (hc1 : 0 ≤ n.1 * b₁.1 + n.2 * b₁.2)
    (hb3_0 : 0 ≤ b₃.1) (hb3_snd : b₃.2 = 0)
    (hn'1 : 0 < n'.1) (hn'2 : 0 ≤ n'.2) :
    let b₄ := step3Intersect b₁ n b₃ n'
    0 ≤ b₄.1 ∧ b₄.1 ≤ b₃.1 ∧ 0 ≤ b₄.2 ∧ b₄.2 ≤ b₁.2 ∧
      (rectBox b₄.1 aP ⊆ D → ∀ θ ∈ rectBox b₄.1 aP, f θ ≤ 0) := by
  intro b₄
  have hdet_pos : 0 < n.1 * n'.2 - n.2 * n'.1 := by
    have h1 : 0 ≤ n.1 * n'.2 := mul_nonneg hn1.le hn'2
    have h2 : 0 < -n.2 * n'.1 := mul_pos (neg_pos.mpr hn2) hn'1
    linarith
  obtain ⟨hl1, hl2⟩ := step3Intersect_eq_lines (b₁ := b₁) (n := n) (b₃ := b₃) (n' := n')
    hdet_pos.ne'
  have hc2 : 0 ≤ n'.1 * b₃.1 + n'.2 * b₃.2 := by
    rw [hb3_snd, mul_zero, add_zero]; exact mul_nonneg hn'1.le hb3_0
  have hb4_fst : 0 ≤ b₄.1 := by
    dsimp only [b₄, step3Intersect]
    refine div_nonneg ?_ hdet_pos.le
    have h1 : 0 ≤ (n.1 * b₁.1 + n.2 * b₁.2) * n'.2 := mul_nonneg hc1 hn'2
    have h2 : 0 ≤ -n.2 * (n'.1 * b₃.1 + n'.2 * b₃.2) := mul_nonneg (neg_nonneg.mpr hn2.le) hc2
    linarith
  have htan1_at_b3 := htan1.le_tangent b₃ htan2.mem_dom
  rw [htan2.zero_at, hb3_snd] at htan1_at_b3
  have hc1_le_x3 : n.1 * b₁.1 + n.2 * b₁.2 ≤ n.1 * b₃.1 := by linarith
  have hb4_snd : 0 ≤ b₄.2 := by
    dsimp only [b₄, step3Intersect]
    refine div_nonneg ?_ hdet_pos.le
    rw [hb3_snd, mul_zero, add_zero]
    have hmul : n'.1 * (n.1 * b₁.1 + n.2 * b₁.2) ≤ n'.1 * (n.1 * b₃.1) :=
      mul_le_mul_of_nonneg_left hc1_le_x3 hn'1.le
    linarith
  have htan2_at_b1 := htan2.le_tangent b₁ htan1.mem_dom
  rw [htan1.zero_at, hb3_snd] at htan2_at_b1
  have hb4_snd_le : b₄.2 ≤ b₁.2 := by
    dsimp only [b₄, step3Intersect]
    rw [div_le_iff₀ hdet_pos, hb3_snd, mul_zero, add_zero]
    nlinarith [hn1]
  have hb4_fst_le : b₄.1 ≤ b₃.1 := by
    have hmul : n'.1 * (b₃.1 - b₄.1) = n'.2 * b₄.2 := by
      rw [hb3_snd, mul_zero, add_zero] at hl2
      linarith
    have hnn : 0 ≤ n'.1 * (b₃.1 - b₄.1) := hmul ▸ mul_nonneg hn'2 hb4_snd
    nlinarith [hn'1]
  refine ⟨hb4_fst, hb4_fst_le, hb4_snd, hb4_snd_le, fun hsub θ hθ ↦ ?_⟩
  have hθD := hsub hθ
  rw [mem_rectBox_iff] at hθ
  by_cases hy : b₄.2 ≤ θ.2
  · have h1 : n.1 * (θ.1 - b₁.1) + n.2 * (θ.2 - b₁.2) ≤
        n.1 * b₄.1 + n.2 * b₄.2 - (n.1 * b₁.1 + n.2 * b₁.2) := by
      have hdx : n.1 * θ.1 ≤ n.1 * b₄.1 := mul_le_mul_of_nonneg_left hθ.1.2 hn1.le
      have hdy : n.2 * θ.2 ≤ n.2 * b₄.2 := by nlinarith [hn2, hy]
      linarith
    rw [hl1, sub_self] at h1
    exact (htan1.le_tangent θ hθD).trans h1
  · have hy' : θ.2 ≤ b₄.2 := le_of_not_ge hy
    have h2 : n'.1 * (θ.1 - b₃.1) + n'.2 * (θ.2 - b₃.2) ≤
        n'.1 * b₄.1 + n'.2 * b₄.2 - (n'.1 * b₃.1 + n'.2 * b₃.2) := by
      have hdx : n'.1 * θ.1 ≤ n'.1 * b₄.1 := mul_le_mul_of_nonneg_left hθ.1.2 hn'1.le
      have hdy : n'.2 * θ.2 ≤ n'.2 * b₄.2 := mul_le_mul_of_nonneg_left hy' hn'2
      linarith
    rw [hl2, sub_self] at h2
    exact (htan2.le_tangent θ hθD).trans h2

/-- Repaired Step 3(c)(ii) (`paper.tex:929`, Figure `\ref{fig:sub4}`): when `0 < n.1`, `n.2 < 0`
(`m(l₁) > m(Oa)`), `b₃ = (b₁.1, y₃)` with `0 ≤ y₃ ≤ b₁.2`, and `l₂` has `0 < n'.1` and `0 ≤ n'.2`
(`m(l₂) ≤ 0` or vertical), `b_* = step3Intersect b₁ n b₃ n'` lies inside
`[0, b₁.1] × [y₃, b₁.2]` and guarantees `rectBox b_*.1 aP ⊆ Ω_max`. -/
theorem step3c_ii_bstar_mem_omegaMax {D : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} {b₁ n b₃ n' : ℝ × ℝ}
    (aP : ℝ) (htan1 : HasLineTangent D f b₁ n) (htan2 : HasLineTangent D f b₃ n')
    (hn1 : 0 < n.1) (hn2 : n.2 < 0) (hc1 : 0 ≤ n.1 * b₁.1 + n.2 * b₁.2)
    (hb3_fst : b₃.1 = b₁.1) (hb3_0 : 0 ≤ b₃.2) (hb3_le : b₃.2 ≤ b₁.2) (hb1_0 : 0 ≤ b₁.1)
    (hn'1 : 0 < n'.1) (hn'2 : 0 ≤ n'.2) :
    let bStar := step3Intersect b₁ n b₃ n'
    0 ≤ bStar.1 ∧ bStar.1 ≤ b₁.1 ∧ b₃.2 ≤ bStar.2 ∧ bStar.2 ≤ b₁.2 ∧
      (rectBox bStar.1 aP ⊆ D → ∀ θ ∈ rectBox bStar.1 aP, f θ ≤ 0) := by
  intro bStar
  have hdet_pos : 0 < n.1 * n'.2 - n.2 * n'.1 := by
    have h1 : 0 ≤ n.1 * n'.2 := mul_nonneg hn1.le hn'2
    have h2 : 0 < -n.2 * n'.1 := mul_pos (neg_pos.mpr hn2) hn'1
    linarith
  obtain ⟨hl1, hl2⟩ := step3Intersect_eq_lines (b₁ := b₁) (n := n) (b₃ := b₃) (n' := n')
    hdet_pos.ne'
  have hc2 : 0 ≤ n'.1 * b₃.1 + n'.2 * b₃.2 := by
    rw [hb3_fst]
    exact add_nonneg (mul_nonneg hn'1.le hb1_0) (mul_nonneg hn'2 hb3_0)
  have hb_fst : 0 ≤ bStar.1 := by
    dsimp only [bStar, step3Intersect]
    refine div_nonneg ?_ hdet_pos.le
    have h1 : 0 ≤ (n.1 * b₁.1 + n.2 * b₁.2) * n'.2 := mul_nonneg hc1 hn'2
    have h2 : 0 ≤ -n.2 * (n'.1 * b₃.1 + n'.2 * b₃.2) := mul_nonneg (neg_nonneg.mpr hn2.le) hc2
    linarith
  have hb_snd_ge : b₃.2 ≤ bStar.2 := by
    dsimp only [bStar, step3Intersect]
    rw [le_div_iff₀ hdet_pos, hb3_fst]
    have hdiff : n.1 * (n'.1 * b₁.1 + n'.2 * b₃.2) - (n.1 * b₁.1 + n.2 * b₁.2) * n'.1 -
        b₃.2 * (n.1 * n'.2 - n.2 * n'.1) = -n.2 * n'.1 * (b₁.2 - b₃.2) := by ring
    have hnn : 0 ≤ -n.2 * n'.1 * (b₁.2 - b₃.2) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr hn2.le) hn'1.le) (sub_nonneg.mpr hb3_le)
    linarith
  have hb_snd_le : bStar.2 ≤ b₁.2 := by
    dsimp only [bStar, step3Intersect]
    rw [div_le_iff₀ hdet_pos, hb3_fst]
    have hdiff : b₁.2 * (n.1 * n'.2 - n.2 * n'.1) -
        (n.1 * (n'.1 * b₁.1 + n'.2 * b₃.2) - (n.1 * b₁.1 + n.2 * b₁.2) * n'.1) =
        n.1 * n'.2 * (b₁.2 - b₃.2) := by ring
    have hnn : 0 ≤ n.1 * n'.2 * (b₁.2 - b₃.2) :=
      mul_nonneg (mul_nonneg hn1.le hn'2) (sub_nonneg.mpr hb3_le)
    linarith
  have hb_fst_le : bStar.1 ≤ b₁.1 := by
    have hmul : n.1 * (b₁.1 - bStar.1) = (-n.2) * (b₁.2 - bStar.2) := by linarith
    have hnn : 0 ≤ n.1 * (b₁.1 - bStar.1) :=
      hmul ▸ mul_nonneg (neg_nonneg.mpr hn2.le) (sub_nonneg.mpr hb_snd_le)
    nlinarith [hn1]
  refine ⟨hb_fst, hb_fst_le, hb_snd_ge, hb_snd_le, fun hsub θ hθ ↦ ?_⟩
  have hθD := hsub hθ
  rw [mem_rectBox_iff] at hθ
  by_cases hy : bStar.2 ≤ θ.2
  · have h1 : n.1 * (θ.1 - b₁.1) + n.2 * (θ.2 - b₁.2) ≤
        n.1 * bStar.1 + n.2 * bStar.2 - (n.1 * b₁.1 + n.2 * b₁.2) := by
      have hdx : n.1 * θ.1 ≤ n.1 * bStar.1 := mul_le_mul_of_nonneg_left hθ.1.2 hn1.le
      have hdy : n.2 * θ.2 ≤ n.2 * bStar.2 := by nlinarith [hn2, hy]
      linarith
    rw [hl1, sub_self] at h1
    exact (htan1.le_tangent θ hθD).trans h1
  · have hy' : θ.2 ≤ bStar.2 := le_of_not_ge hy
    have h2 : n'.1 * (θ.1 - b₃.1) + n'.2 * (θ.2 - b₃.2) ≤
        n'.1 * bStar.1 + n'.2 * bStar.2 - (n'.1 * b₃.1 + n'.2 * b₃.2) := by
      have hdx : n'.1 * θ.1 ≤ n'.1 * bStar.1 := mul_le_mul_of_nonneg_left hθ.1.2 hn'1.le
      have hdy : n'.2 * θ.2 ≤ n'.2 * bStar.2 := mul_le_mul_of_nonneg_left hy' hn'2
      linarith
    rw [hl2, sub_self] at h2
    exact (htan2.le_tangent θ hθD).trans h2

/-- Mirror Step 3(d) (`paper.tex:933`, `m(l₁) ∈ (0, m(Oa))`): when `n.1 < 0`, `0 < n.2`,
`0 ≤ n.1 * b₁.1 + n.2 * b₁.2`, and `0 ≤ b₁.1`, the mirror intercept
`yInt := (n.1 * b₁.1 + n.2 * b₁.2) / n.2` satisfies `0 ≤ yInt ≤ b₁.2` and `rectBox aM yInt ⊆ Ω_max`,
obtained by swapping coordinates from `step3c_ii_fallback_mem_omegaMax`. -/
theorem step3d_mem_omegaMax {D : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} {b₁ n : ℝ × ℝ}
    (aM : ℝ) (htan : HasLineTangent D f b₁ n) (hn1 : n.1 < 0) (hn2 : 0 < n.2)
    (hb11 : 0 ≤ b₁.1) (hc1 : 0 ≤ n.1 * b₁.1 + n.2 * b₁.2) :
    let yInt := (n.1 * b₁.1 + n.2 * b₁.2) / n.2
    0 ≤ yInt ∧ yInt ≤ b₁.2 ∧ (rectBox aM yInt ⊆ D → ∀ θ ∈ rectBox aM yInt, f θ ≤ 0) := by
  let sw : (ℝ × ℝ) → (ℝ × ℝ) := fun p ↦ (p.2, p.1)
  let D' : Set (ℝ × ℝ) := sw ⁻¹' D
  let f' : (ℝ × ℝ) → ℝ := f ∘ sw
  have htan' : HasLineTangent D' f' (sw b₁) (sw n) := by
    refine ⟨htan.mem_dom, htan.zero_at, fun hz ↦ htan.normal_ne ?_, fun θ hθ ↦ ?_⟩
    · ext
      · exact congrArg Prod.snd hz
      · exact congrArg Prod.fst hz
    · have hle := htan.le_tangent (sw θ) hθ
      simpa [sw, f'] using (by linarith : f (sw θ) ≤ n.2 * (θ.1 - b₁.2) + n.1 * (θ.2 - b₁.1))
  have hc1' : 0 ≤ (sw n).1 * (sw b₁).1 + (sw n).2 * (sw b₁).2 := by
    simp only [sw]; linarith
  have hres := step3c_ii_fallback_mem_omegaMax aM htan' hn2 hn1 hb11 hc1'
  have hcomm : (n.2 * b₁.2 + n.1 * b₁.1) / n.2 = (n.1 * b₁.1 + n.2 * b₁.2) / n.2 := by
    rw [add_comm]
  refine ⟨?_, ?_, fun hsub θ hθ ↦ ?_⟩
  · simpa [sw, hcomm] using hres.1
  · simpa [sw, hcomm] using hres.2.1
  · have hsub' : rectBox (((sw n).1 * (sw b₁).1 + (sw n).2 * (sw b₁).2) / (sw n).1) aM ⊆ D' := by
      intro p hp
      rw [mem_rectBox_iff] at hp
      have hp' : (p.2, p.1) ∈ rectBox aM ((n.1 * b₁.1 + n.2 * b₁.2) / n.2) := by
        rw [mem_rectBox_iff]
        refine ⟨hp.2, ?_⟩
        simpa [sw, hcomm] using hp.1
      exact hsub hp'
    have hθ' : sw θ ∈ rectBox (((sw n).1 * (sw b₁).1 + (sw n).2 * (sw b₁).2) / (sw n).1) aM := by
      rw [mem_rectBox_iff] at hθ ⊢
      refine ⟨?_, hθ.1⟩
      simpa [sw, hcomm] using hθ.2
    simpa [f', sw] using hres.2.2 hsub' (sw θ) hθ'

/-- Constructive Step 3 `(a)`–`(f)` rectangle selection when `0 < f (aM, aP)`
(`paper.tex:921-945`), returning `lM3 ∈ [0, aM]` and `lP3 ∈ [0, aP]` with `rectBox lM3 lP3 ⊆ Ω_max`
via the repaired tangent branches (`step3b`, `step3e`, `step3f`, `step3c`, `step3d`). -/
theorem step3_of_pos_at_corner {D : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ}
    (hf : ConcaveOn ℝ D f) (hderiv : ∀ b ∈ D, ∃ df : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt f df b)
    {aM aP : ℝ} (haM : 0 ≤ aM) (haP : 0 ≤ aP)
    (hsub : rectBox aM aP ⊆ D) (hcont : ContinuousOn f (rectBox aM aP))
    (hf0 : f (0, 0) ≤ 0) (hfa : 0 < f (aM, aP)) :
    ∃ lM3 ∈ Icc (0 : ℝ) aM, ∃ lP3 ∈ Icc (0 : ℝ) aP, ∀ θ ∈ rectBox lM3 lP3, f θ ≤ 0 := by
  let ray : ℝ → ℝ × ℝ := fun t ↦ t • (aM, aP)
  have hray_sub : ∀ t ∈ Icc (0 : ℝ) 1, ray t ∈ rectBox aM aP := fun t ht ↦ by
    rw [mem_rectBox_iff]
    exact ⟨⟨mul_nonneg ht.1 haM, mul_le_of_le_one_left haM ht.2⟩,
      ⟨mul_nonneg ht.1 haP, mul_le_of_le_one_left haP ht.2⟩⟩
  have hray_cont : ContinuousOn (fun t ↦ f (ray t)) (Icc 0 1) :=
    hcont.comp (continuous_id.smul continuous_const).continuousOn (fun t ht ↦ hray_sub t ht)
  have h0_mem : (0 : ℝ) ∈ Icc (f (ray 0)) (f (ray 1)) := by
    refine ⟨?_, ?_⟩
    · simpa [ray] using hf0
    · simpa [ray] using hfa.le
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hray_cont h0_mem
  let b₁ : ℝ × ℝ := ray t
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 ↦ by
    have hfa0 : f (aM, aP) = 0 := by simpa [ray, h1] using hft
    linarith
  have hb₁_rect : b₁ ∈ rectBox aM aP := hray_sub t ht
  have hb₁D : b₁ ∈ D := hsub hb₁_rect
  have haD : (aM, aP) ∈ D := hsub (by rw [mem_rectBox_iff]; exact ⟨⟨haM, le_rfl⟩, ⟨haP, le_rfl⟩⟩)
  obtain ⟨df, hdfb⟩ := hderiv b₁ hb₁D
  let n : ℝ × ℝ := (df (1, 0), df (0, 1))
  have htan := hasLineTangent_of_concaveOn_hasFDerivAt hf hb₁D haD hft hfa hdfb
  obtain ⟨hna, hnb, _⟩ := tangent_origin_strict htan haD hfa ht.1 ht1 rfl
  have hb1_1_pos : 0 ≤ b₁.1 := (mem_rectBox_iff _ _ _).mp hb₁_rect |>.1.1
  have hb1_1_le : b₁.1 ≤ aM := (mem_rectBox_iff _ _ _).mp hb₁_rect |>.1.2
  have hb1_2_pos : 0 ≤ b₁.2 := (mem_rectBox_iff _ _ _).mp hb₁_rect |>.2.1
  have hb1_2_le : b₁.2 ≤ aP := (mem_rectBox_iff _ _ _).mp hb₁_rect |>.2.2
  rcases lt_trichotomy n.1 0 with hn1_lt | hn1_eq | hn1_gt
  · have hn2_pos : 0 < n.2 := by nlinarith [haM, haP]
    obtain ⟨hy0, hyle, hfun⟩ := step3d_mem_omegaMax aM htan hn1_lt hn2_pos hb1_1_pos hnb
    have hyP : (n.1 * b₁.1 + n.2 * b₁.2) / n.2 ≤ aP := hyle.trans hb1_2_le
    refine ⟨aM, ⟨haM, le_rfl⟩, (n.1 * b₁.1 + n.2 * b₁.2) / n.2, ⟨hy0, hyP⟩, ?_⟩
    exact hfun ((rectBox_mono le_rfl hyP).trans hsub)
  · have hn2_pos : 0 < n.2 := by nlinarith [haM, haP]
    refine ⟨aM, ⟨haM, le_rfl⟩, b₁.2, ⟨hb1_2_pos, hb1_2_le⟩, ?_⟩
    exact step3f_mem_omegaMax aM htan hn1_eq hn2_pos ((rectBox_mono le_rfl hb1_2_le).trans hsub)
  · rcases lt_trichotomy n.2 0 with hn2_lt | hn2_eq | hn2_gt
    · obtain ⟨hx0, hxle, hfun⟩ :=
        step3c_ii_fallback_mem_omegaMax aP htan hn1_gt hn2_lt hb1_2_pos hnb
      have hxM : (n.1 * b₁.1 + n.2 * b₁.2) / n.1 ≤ aM := hxle.trans hb1_1_le
      refine ⟨(n.1 * b₁.1 + n.2 * b₁.2) / n.1, ⟨hx0, hxM⟩, aP, ⟨haP, le_rfl⟩, ?_⟩
      exact hfun ((rectBox_mono hxM le_rfl).trans hsub)
    · refine ⟨b₁.1, ⟨hb1_1_pos, hb1_1_le⟩, aP, ⟨haP, le_rfl⟩, ?_⟩
      exact step3e_mem_omegaMax aP htan hn1_gt hn2_eq ((rectBox_mono hb1_1_le le_rfl).trans hsub)
    · refine ⟨b₁.1, ⟨hb1_1_pos, hb1_1_le⟩, b₁.2, ⟨hb1_2_pos, hb1_2_le⟩, ?_⟩
      exact step3b_mem_omegaMax htan hn1_gt hn2_gt ((rectBox_mono hb1_1_le hb1_2_le).trans hsub)

/-- Unconditional constructive Step 3 box selection (`paper.tex:914-945`) over a concave domain
`D` containing `rectBox aM aP`: either `f ≤ 0` everywhere on `rectBox aM aP`, or `0 < f (aM, aP)`
uses `step3_of_pos_at_corner`, or interior/edge `0 < f p` falls back to continuity / tangent
support at `(0, 0)`. -/
theorem step3_exists_box {D : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ}
    (hf : ConcaveOn ℝ D f) (hderiv : ∀ b ∈ D, ∃ df : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt f df b)
    {aM aP : ℝ} (haM : 0 ≤ aM) (haP : 0 ≤ aP)
    (hsub : rectBox aM aP ⊆ D) (hcont : ContinuousOn f (rectBox aM aP))
    (hf0 : f (0, 0) ≤ 0) :
    ∃ lM3 ∈ Icc (0 : ℝ) aM, ∃ lP3 ∈ Icc (0 : ℝ) aP,
      (∀ θ ∈ rectBox lM3 lP3, f θ ≤ 0) ∧
        ((∀ θ ∈ rectBox aM aP, f θ ≤ 0) → lM3 = aM ∧ lP3 = aP) := by
  by_cases hall : ∀ θ ∈ rectBox aM aP, f θ ≤ 0
  · exact ⟨aM, ⟨haM, le_rfl⟩, aP, ⟨haP, le_rfl⟩, hall, fun _ ↦ ⟨rfl, rfl⟩⟩
  · have hpos_ex : ∃ p ∈ rectBox aM aP, 0 < f p := by
      push Not at hall
      exact hall
    rcases lt_or_ge 0 (f (aM, aP)) with hfa | _
    · obtain ⟨lM3, hlM, lP3, hlP, hbox⟩ :=
        step3_of_pos_at_corner hf hderiv haM haP hsub hcont hf0 hfa
      exact ⟨lM3, hlM, lP3, hlP, hbox, fun h ↦ absurd h hall⟩
    · rcases hf0.eq_or_lt with hf0_eq | hf0_neg
      · obtain ⟨p, hp, hfp⟩ := hpos_ex
        have h0D : (0 : ℝ × ℝ) ∈ D := hsub (zero_mem_rectBox haM haP)
        have hpD : p ∈ D := hsub hp
        obtain ⟨df, hdf0⟩ := hderiv (0, 0) h0D
        have htan := hasLineTangent_of_concaveOn_hasFDerivAt hf h0D hpD hf0_eq hfp hdf0
        let n : ℝ × ℝ := (df (1, 0), df (0, 1))
        have hle_p := htan.le_tangent p hpD
        simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hle_p
        rw [mem_rectBox_iff] at hp
        rcases le_or_gt n.1 0 with hn1 | hn1
        · have hn2 : 0 < n.2 := by nlinarith [hp.1.1, hp.2.1]
          refine ⟨aM, ⟨haM, le_rfl⟩, 0, ⟨le_rfl, haP⟩, fun θ hθ ↦ ?_, fun h ↦ absurd h hall⟩
          have hθD := hsub (rectBox_mono le_rfl haP hθ)
          rw [mem_rectBox_iff] at hθ
          have hθ2 : θ.2 = 0 := le_antisymm hθ.2.2 hθ.2.1
          have h1 := htan.le_tangent θ hθD
          simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, hθ2, mul_zero, add_zero] at h1
          exact h1.trans (mul_nonpos_of_nonpos_of_nonneg hn1 hθ.1.1)
        · rcases le_or_gt n.2 0 with hn2 | hn2
          · refine ⟨0, ⟨le_rfl, haM⟩, aP, ⟨haP, le_rfl⟩, fun θ hθ ↦ ?_,
              fun h ↦ absurd h hall⟩
            have hθD := hsub (rectBox_mono haM le_rfl hθ)
            rw [mem_rectBox_iff] at hθ
            have hθ1 : θ.1 = 0 := le_antisymm hθ.1.2 hθ.1.1
            have h1 := htan.le_tangent θ hθD
            simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, hθ1, mul_zero, zero_add] at h1
            exact h1.trans (mul_nonpos_of_nonpos_of_nonneg hn2 hθ.2.1)
          · refine ⟨0, ⟨le_rfl, haM⟩, 0, ⟨le_rfl, haP⟩, fun θ hθ ↦ ?_, fun h ↦ absurd h hall⟩
            rw [mem_rectBox_iff] at hθ
            have hθ1 : θ.1 = 0 := le_antisymm hθ.1.2 hθ.1.1
            have hθ2 : θ.2 = 0 := le_antisymm hθ.2.2 hθ.2.1
            have hθz : θ = (0, 0) := Prod.ext hθ1 hθ2
            rw [hθz, hf0_eq]
      · have hnhds : {θ : ℝ × ℝ | f θ < 0} ∈ nhdsWithin (0, 0) (rectBox aM aP) :=
          hcont.continuousWithinAt (zero_mem_rectBox haM haP) (Iio_mem_nhds hf0_neg)
        rw [Metric.mem_nhdsWithin_iff] at hnhds
        obtain ⟨δ, hδpos, hδball⟩ := hnhds
        let d : ℝ := min aM (min aP (δ / 2))
        have hd0 : 0 ≤ d := le_min haM (le_min haP (by positivity))
        have hdM : d ≤ aM := min_le_left _ _
        have hdP : d ≤ aP := (min_le_right _ _).trans (min_le_left _ _)
        refine ⟨d, ⟨hd0, hdM⟩, d, ⟨hd0, hdP⟩, fun θ hθ ↦ ?_, fun h ↦ absurd h hall⟩
        have hθS : θ ∈ rectBox aM aP := rectBox_mono hdM hdP hθ
        rw [mem_rectBox_iff] at hθ
        have hdist : dist θ (0, 0) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          have hd_half : d ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
          have h1 : dist θ.1 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1.1]; linarith [hθ.1.2]
          have h2 : dist θ.2 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.2.1]; linarith [hθ.2.2]
          exact ⟨h1, h2⟩
        exact le_of_lt (hδball ⟨hdist, hθS⟩)

/-! ### 3. Step 3 Source Discrepancy Counterexamples (`paper.tex:915, 925-933`) -/

/-- Counterexample refuting corner-only Step 3 triggering (`paper.tex:915`): for `arzPosLaw 1 1`
with `S₁ = S₂ = [0, 1] × [0, 1]`, both `(0, 0)` and the upper-right corner `a = (1, 1)` satisfy
`v ≤ vMax = 1/2`, yet `(1, 0) ∈ S₂` has `v = 9/10 > 1/2`. -/
theorem not_step3_of_corner_alone :
    let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
    let U : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1)
    let GhatM : ℝ × ℝ × ℝ := (0, 1 / 5, -1 / 2)
    let GhatP : ℝ × ℝ × ℝ := (-1 / 5, 0, -1 / 2)
    let vCurr := (1 / 2 : ℝ)
    let vNext := (1 / 2 : ℝ)
    let dτ := (1 : ℝ)
    let dξ := (1 : ℝ)
    let ε := (1 / 100 : ℝ)
    let kMin := (1 / 2 : ℝ)
    let kMax := (2 : ℝ)
    let vMin := (0 : ℝ)
    let vMax := (1 / 2 : ℝ)
    let b := lambdaStep1 dτ dξ ε kMin kMax (1e-13) U vCurr vNext GhatM GhatP
    U ∈ omega M ε kMin kMax vMin vMax ∧
      b = (1, 1) ∧
      (∀ θ ∈ rectBox 1 1, limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2 ∈
        omega1 ε kMin kMax ∩ omega2 M ε vMin) ∧
      curvV M (limitedStep dτ dξ U vCurr vNext GhatM GhatP 1 1) ≤ vMax ∧
      vMax < curvV M (limitedStep dτ dξ U vCurr vNext GhatM GhatP 1 0) := by
  intro M U GhatM GhatP vCurr vNext dτ dξ ε kMin kMax vMin vMax b
  have hU_mem : U ∈ omega M ε kMin kMax vMin vMax := by
    rw [mem_omega_iff]
    simp only [U, M, curvJ_mk, curvPhi_mk, curvK_mk, curvV_def, curvY_mk, arzPosLaw_vFn,
      div_one, Real.rpow_one]
    norm_num
  have hb_eq : b = (1, 1) := by
    dsimp only [b]
    simp only [lambdaStep1_def, lambdaStep1Comp_def, gammaStep1_def, gDagStep1_def,
      U, GhatM, GhatP, vCurr, vNext, dτ, dξ, ε, kMin, kMax, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    norm_num
  have hbox_mem : ∀ θ ∈ rectBox 1 1,
      limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2 ∈
        omega1 ε kMin kMax ∩ omega2 M ε vMin := by
    intro θ hθ
    rw [mem_rectBox_iff] at hθ
    have hL := limitedStep_eq_124 dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2
    rw [mem_inter_iff, mem_omega1_iff, mem_omega2_iff]
    dsimp only at hL
    have hL' : limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2 =
        (1 / 2 + 1 / 5 * θ.2, 1 / 2 + 1 / 5 * θ.1, 1) := by
      rw [hL]; ext <;> simp [U, GhatM, GhatP, vCurr, vNext, dτ, dξ] <;> ring
    rw [hL']
    have hφ0 : 0 < 1 / 2 + 1 / 5 * θ.2 := by linarith [hθ.2.1]
    have hφ1 : 1 / 2 + 1 / 5 * θ.2 < 1 := by linarith [hθ.2.2]
    have hk_lo : (1 / 2 : ℝ) * (1 / 2 + 1 / 5 * θ.2) ≤ 1 / 2 + 1 / 5 * θ.1 := by
      linarith [hθ.1.1, hθ.2.2]
    have hk_hi : 1 / 2 + 1 / 5 * θ.1 ≤ 2 * (1 / 2 + 1 / 5 * θ.2) := by
      linarith [hθ.1.2, hθ.2.1]
    have hv_lo : (0 : ℝ) ≤ (1 / 2 + 1 / 5 * θ.1) / (1 / 2 + 1 / 5 * θ.2) -
        (1 / 1) * (1 / 2 + 1 / 5 * θ.2) ^ (1 : ℝ) := by
      rw [div_one, Real.rpow_one, sub_nonneg, le_div_iff₀ hφ0]
      nlinarith [hθ.1.1, hθ.2.2]
    refine ⟨⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_, ?_⟩⟩
    · simp only [curvJ_mk]; norm_num [ε]
    · simp only [curvPhi_mk, div_one]; exact hφ0
    · simp only [curvPhi_mk, div_one]; exact hφ1
    · simp only [curvK_mk]; exact (le_div_iff₀ hφ0).mpr hk_lo
    · simp only [curvK_mk]; exact (div_le_iff₀ hφ0).mpr hk_hi
    · simp only [curvJ_mk]; norm_num [ε]
    · exact M.Ioo_subset_phiDomain (by simp only [curvPhi_mk, div_one]; exact ⟨hφ0, hφ1⟩)
    · simp only [curvV_def, M, curvPhi_mk, curvY_mk, div_one, arzPosLaw_vFn]
      simpa only [vMin, div_one] using hv_lo
  have hv11 : curvV M (limitedStep dτ dξ U vCurr vNext GhatM GhatP 1 1) ≤ vMax := by
    rw [limitedStep_eq_124]
    simp only [M, U, GhatM, GhatP, vCurr, vNext, dτ, dξ, vMax, curvV_def, curvPhi_mk, curvY_mk,
      arzPosLaw_vFn, Real.rpow_one]
    norm_num
  have hv10 : vMax < curvV M (limitedStep dτ dξ U vCurr vNext GhatM GhatP 1 0) := by
    rw [limitedStep_eq_124]
    simp only [M, U, GhatM, GhatP, vCurr, vNext, dτ, dξ, vMax, curvV_def, curvPhi_mk, curvY_mk,
      arzPosLaw_vFn, Real.rpow_one]
    norm_num
  exact ⟨hU_mem, hb_eq, hbox_mem, hv11, hv10⟩

/-- Counterexample to swapped `m(l₁)` range in Step 3(c) (`paper.tex:925, 933`): for
`f(θ) = 2 θ.2 - θ.1 - 1/2` on `S₂ = rectBox 1 1` (`a = (1, 1)`, `b₁ = (1/2, 1/2)`), we have
`m(l₁) = 1/2 ∈ (0, 1) = (0, m(Oa))`, yet no box `rectBox lM3 1` (`lM3 ≥ 0`) lies in `{f ≤ 0}`. -/
theorem not_step3c_of_swapped_slope :
    let f : (ℝ × ℝ) → ℝ := fun θ ↦ 2 * θ.2 - θ.1 - 1 / 2
    let a : ℝ × ℝ := (1, 1)
    let b₁ : ℝ × ℝ := (1 / 2, 1 / 2)
    let n : ℝ × ℝ := (-1, 2)
    HasLineTangent univ f b₁ n ∧
      f (0, 0) < 0 ∧ 0 < f a ∧
      0 < -n.1 / n.2 ∧ -n.1 / n.2 < a.2 / a.1 ∧
      ∀ lM3 : ℝ, 0 ≤ lM3 → ∃ θ ∈ rectBox lM3 a.2, 0 < f θ := by
  intro f a b₁ n
  refine ⟨⟨mem_univ _, by norm_num [f, b₁], by norm_num [n], fun θ _ ↦ ?_⟩,
    by norm_num [f], by norm_num [f, a], by norm_num [n], by norm_num [n, a], fun lM3 hlM ↦ ?_⟩
  · dsimp only [f, b₁, n]; linarith
  · refine ⟨(0, 1), ?_, by norm_num [f]⟩
    rw [mem_rectBox_iff]
    exact ⟨⟨le_rfl, hlM⟩, ⟨zero_le_one, le_rfl⟩⟩

/-- Counterexample to literal Step 3(c)(i) without `m(l₂) ≤ 0` (`paper.tex:927`): on the
strictly concave quadratic `f(θ) = 25/4 - (θ.1 - 9/4)^2 - (θ.2 + 3/2)^2`, at `a = (5/6, 5/9)`,
`b₁ = (3/4, 1/2)`, `b₂ = (3/4, 0)`, `b₃ = (1/4, 0)`, we have `m(l₁) > m(Oa)`, `f b₂ > 0`,
`m(l₂) = 4/3 > 0`, and `b₄ = l₁ ∩ l₂ = (13/28, 2/7) ∈ S₂`, yet `(b₄.1, 0) ∉ Ω_max`. -/
theorem step3c_i_counterexample_positive_m2 :
    let f : (ℝ × ℝ) → ℝ := fun θ ↦ 25 / 4 - (θ.1 - 9 / 4) ^ 2 - (θ.2 + 3 / 2) ^ 2
    let a : ℝ × ℝ := (5 / 6, 5 / 9)
    let b₁ : ℝ × ℝ := (3 / 4, 1 / 2)
    let n : ℝ × ℝ := (3, -4)
    let b₃ : ℝ × ℝ := (1 / 4, 0)
    let n' : ℝ × ℝ := (4, -3)
    let b₄ := step3Intersect b₁ n b₃ n'
    HasLineTangent univ f b₁ n ∧ HasLineTangent univ f b₃ n' ∧
      f (0, 0) < 0 ∧ 0 < f a ∧ 0 < f (b₁.1, 0) ∧
      a.2 / a.1 < -n.1 / n.2 ∧ 0 < -n'.1 / n'.2 ∧
      b₄ = (13 / 28, 2 / 7) ∧ 0 < f (b₄.1, 0) := by
  intro f a b₁ n b₃ n' b₄
  have htan1 : HasLineTangent univ f b₁ n := by
    refine ⟨mem_univ _, by norm_num [f, b₁], by norm_num [n], fun θ _ ↦ ?_⟩
    have hsq : 0 ≤ (θ.1 - 3 / 4) ^ 2 + (θ.2 - 1 / 2) ^ 2 := by positivity
    dsimp only [f, b₁, n] at *; linarith
  have htan2 : HasLineTangent univ f b₃ n' := by
    refine ⟨mem_univ _, by norm_num [f, b₃], by norm_num [n'], fun θ _ ↦ ?_⟩
    have hsq : 0 ≤ (θ.1 - 1 / 4) ^ 2 + (θ.2 - 0) ^ 2 := by positivity
    dsimp only [f, b₃, n'] at *; linarith
  have hb4_eq : b₄ = (13 / 28, 2 / 7) := by
    dsimp only [b₄, step3Intersect, b₁, n, b₃, n']
    ext <;> norm_num
  refine ⟨htan1, htan2, by norm_num [f], by norm_num [f, a], by norm_num [f, b₁],
    by norm_num [a, n], by norm_num [n'], hb4_eq, ?_⟩
  rw [hb4_eq]
  norm_num [f]

/-- Counterexample to literal Step 3(c)(ii) without checking `0 ≤ θ(b_*).2` (`paper.tex:929`):
on the strictly concave quadratic
`f(θ) = 1 - (θ.1 - 1/2)^2 - (10 (θ.1 - 1/2) - 8 (θ.2 - 3/8))^2 + 6 (θ.1 - 1/2)`, at
`a = (5/9, 5/9)`, `b₁ = (1/2, 1/2)`, `b₂ = (1/2, 0)`, `b₃ = (1/2, 1/4)`, we have `m(l₁) > m(Oa)`,
`f b₂ ≤ 0`, `b_* = l₁ ∩ l₂ = (1/6, -1/24)` with `b_*.1 ≤ b₁.1` and `f b_* ≤ 0`, yet
`b_*.2 = -1/24 < 0`. -/
theorem step3c_ii_counterexample_negative_y_bstar :
    let f : (ℝ × ℝ) → ℝ := fun θ ↦
      1 - (θ.1 - 1 / 2) ^ 2 - (10 * (θ.1 - 1 / 2) - 8 * (θ.2 - 3 / 8)) ^ 2 + 6 * (θ.1 - 1 / 2)
    let a : ℝ × ℝ := (5 / 9, 5 / 9)
    let b₁ : ℝ × ℝ := (1 / 2, 1 / 2)
    let n : ℝ × ℝ := (26, -16)
    let b₃ : ℝ × ℝ := (1 / 2, 1 / 4)
    let n' : ℝ × ℝ := (-14, 16)
    let bStar := step3Intersect b₁ n b₃ n'
    HasLineTangent univ f b₁ n ∧ HasLineTangent univ f b₃ n' ∧
      f (0, 0) < 0 ∧ 0 < f a ∧ f (b₁.1, 0) ≤ 0 ∧
      a.2 / a.1 < -n.1 / n.2 ∧ bStar = (1 / 6, -1 / 24) ∧
      f bStar ≤ 0 ∧ bStar.1 ≤ b₁.1 ∧ bStar.2 < 0 := by
  intro f a b₁ n b₃ n' bStar
  have htan1 : HasLineTangent univ f b₁ n := by
    refine ⟨mem_univ _, by norm_num [f, b₁], by norm_num [n], fun θ _ ↦ ?_⟩
    have hsq : 0 ≤ (θ.1 - 1 / 2) ^ 2 + (10 * (θ.1 - 1 / 2) - 8 * (θ.2 - 1 / 2)) ^ 2 := by
      positivity
    dsimp only [f, b₁, n] at *; linarith
  have htan2 : HasLineTangent univ f b₃ n' := by
    refine ⟨mem_univ _, by norm_num [f, b₃], by norm_num [n'], fun θ _ ↦ ?_⟩
    have hsq : 0 ≤ (θ.1 - 1 / 2) ^ 2 + (10 * (θ.1 - 1 / 2) - 8 * (θ.2 - 1 / 4)) ^ 2 := by
      positivity
    dsimp only [f, b₃, n'] at *; linarith
  have hb_eq : bStar = (1 / 6, -1 / 24) := by
    dsimp only [bStar, step3Intersect, b₁, n, b₃, n']
    ext <;> norm_num
  refine ⟨htan1, htan2, by norm_num [f], by norm_num [f, a], by norm_num [f, b₁],
    by norm_num [a, n], hb_eq, ?_, ?_, ?_⟩
  · rw [hb_eq]; norm_num [f]
  · rw [hb_eq]; norm_num [b₁]
  · rw [hb_eq]; norm_num

end Papers.arxiv_2510_04123
