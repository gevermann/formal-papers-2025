module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arsen Galstyan, Alexey Tuzhilin, "Curves in
   hyperspaces obtained by intersection of $r$-neighborhoods with a fixed subset",
   arXiv:2512.06327, https://arxiv.org/abs/2512.06327. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06327.NormedContinuity
public import Papers.arxiv_2512_06327.LowDimFiniteDist

/-!
# Continuity of $r$-Neighborhood Intersections in Normed Spaces of Dimension at Most Two

Formalization under standard Lean axioms of the `[FiniteDimensional]`-free `Module.rank ℝ X ≤ 2`
formulations of Theorem `\label{thm_lem_2}` (`sn-article.tex` lines 478–483) and Corollary
`\label{cor:without_fin_dist}` (`sn-article.tex` lines 585–590) from Galstyan and Tuzhilin,
*Curves in hyperspaces obtained by intersection of $r$-neighborhoods with a fixed subset*
(`arXiv:2512.06327`), together with the `Module.finrank ℝ X ≤ 2` formulations:

- Because `Module.rank ℝ X ≤ 2` implies `Module.rank ℝ X < ℵ₀`, any real normed space of cardinal
  dimension at most `2` is automatically finite-dimensional with `Module.finrank ℝ X ≤ 2`
  (`finiteDimensional_and_finrank_le_two_of_rank_le_two`).
- Consequently, all pairwise extended Hausdorff distances `Metric.hausdorffEDist
  (thickeningInter A B r) (thickeningInter A B s)` for `r, s > Metric.setDist A B` are finite
  assuming only `Module.rank ℝ X ≤ 2` (with no separate `[FiniteDimensional ℝ X]` typeclass
  binder), and `r ↦ thickeningInter A B r` is continuous on `Set.Ioi (Metric.setDist A B)` and
  locally Lipschitz on every compact subinterval `[q, t]`.
- We also instantiate these results on the unbounded disjoint convex planar witness
  `{p | p 1 ≤ 0}` and `{p | 0 ≤ p 0 ∧ 1 ≤ p 1}` in `EuclideanSpace ℝ (Fin 2)`
  (`continuous_halfPlane_quadrant_thickeningInter`).

## Main declarations

- `hausdorffEDist_thickeningInter_ne_top_of_rank_le_two`
- `hausdorffEDist_thickeningInter_lt_top_of_rank_le_two`
- `hyperspace_edist_thickeningInter_ne_top_of_rank_le_two`
- `continuous_thickeningInterHyperspace_of_rank_le_two`
- `continuousOn_thickeningInterHyperspace_Ioo_of_rank_le_two`
- `continuousOn_thickeningInterHyperspace_Ioi_of_rank_le_two`
- `lipschitz_thickeningInter_Icc_of_rank_le_two`
- `lipschitzOnWith_thickeningInterHyperspace_Icc_of_rank_le_two`
- `tendsto_hausdorffEDist_thickeningInter_of_rank_le_two`
- `tendsto_hausdorffDist_thickeningInter_of_rank_le_two`
- `continuous_thickeningInterHyperspace_of_finrank_le_two`
- `continuousOn_thickeningInterHyperspace_Ioo_of_finrank_le_two`
- `continuousOn_thickeningInterHyperspace_Ioi_of_finrank_le_two`
- `lipschitz_thickeningInter_Icc_of_finrank_le_two`
- `lipschitzOnWith_thickeningInterHyperspace_Icc_of_finrank_le_two`
- `tendsto_hausdorffEDist_thickeningInter_of_finrank_le_two`
- `tendsto_hausdorffDist_thickeningInter_of_finrank_le_two`
- `continuous_halfPlane_quadrant_thickeningInter`

## Source correspondence

In `sn-article.tex` (Section 2.2.3 `\label{sec:finite_dist}`,
lines 478–483 and 585–590):
- `\label{thm_lem_2}` (`Module.rank ℝ X ≤ 2` without `[FiniteDimensional]`):
  `hausdorffEDist_thickeningInter_ne_top_of_rank_le_two`,
  `hausdorffEDist_thickeningInter_lt_top_of_rank_le_two`,
  `hyperspace_edist_thickeningInter_ne_top_of_rank_le_two`.
- `\label{cor:without_fin_dist}` (`Module.rank ℝ X ≤ 2` without `[FiniteDimensional]`, and
  `Module.finrank ℝ X ≤ 2`):
  `continuous_thickeningInterHyperspace_of_rank_le_two`,
  `continuousOn_thickeningInterHyperspace_Ioo_of_rank_le_two`,
  `continuousOn_thickeningInterHyperspace_Ioi_of_rank_le_two`,
  `lipschitz_thickeningInter_Icc_of_rank_le_two`,
  `lipschitzOnWith_thickeningInterHyperspace_Icc_of_rank_le_two`,
  `tendsto_hausdorffEDist_thickeningInter_of_rank_le_two`,
  `tendsto_hausdorffDist_thickeningInter_of_rank_le_two`,
  `continuous_thickeningInterHyperspace_of_finrank_le_two`,
  `continuousOn_thickeningInterHyperspace_Ioo_of_finrank_le_two`,
  `continuousOn_thickeningInterHyperspace_Ioi_of_finrank_le_two`,
  `lipschitz_thickeningInter_Icc_of_finrank_le_two`,
  `lipschitzOnWith_thickeningInterHyperspace_Icc_of_finrank_le_two`,
  `tendsto_hausdorffEDist_thickeningInter_of_finrank_le_two`,
  `tendsto_hausdorffDist_thickeningInter_of_finrank_le_two`,
  `continuous_halfPlane_quadrant_thickeningInter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06327

open Filter Metric PaperLib Set TopologicalSpace
open scoped ENNReal NNReal Topology

section LowDimContinuityResults

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- In a finite-dimensional real normed space `X` with `Module.finrank ℝ X ≤ 2`, if `A` and `B`
are nonempty convex subsets, then `thickeningInterHyperspace hA_ne hB_ne` is continuous on the
entire domain `Set.Ioi (Metric.setDist A B)`. -/
theorem continuous_thickeningInterHyperspace_of_finrank_le_two
    (hdim : Module.finrank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B) :
    Continuous (thickeningInterHyperspace hA_ne hB_ne) :=
  continuous_thickeningInterHyperspace_of_ne_top hA_ne hB_ne hA_conv hB_conv
    fun _ hs₁ _ hs₂ ↦ hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two
      hdim hA_ne hA_conv hB_ne hB_conv hs₁ hs₂

/-- Continuity on an open interval `(Q, T) ⊆ Set.Ioi (Metric.setDist A B)` in dimension at most
`2`. -/
theorem continuousOn_thickeningInterHyperspace_Ioo_of_finrank_le_two
    (hdim : Module.finrank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {Q T : ℝ} (hQ : Metric.setDist A B ≤ Q) :
    ContinuousOn (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Ioo Q T) :=
  continuousOn_thickeningInterHyperspace_Ioo hA_ne hB_ne hA_conv hB_conv hQ
    fun _ hs₁ _ hs₂ ↦ hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two
      hdim hA_ne hA_conv hB_ne hB_conv (hQ.trans_lt hs₁.1) (hQ.trans_lt hs₂.1)

/-- Continuity on an unbounded interval `(Q, ∞) ⊆ Set.Ioi (Metric.setDist A B)` in dimension at
most `2`. -/
theorem continuousOn_thickeningInterHyperspace_Ioi_of_finrank_le_two
    (hdim : Module.finrank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {Q : ℝ} (hQ : Metric.setDist A B ≤ Q) :
    ContinuousOn (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Ioi Q) :=
  continuousOn_thickeningInterHyperspace_Ioi hA_ne hB_ne hA_conv hB_conv hQ
    fun _ hs₁ _ hs₂ ↦ hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two
      hdim hA_ne hA_conv hB_ne hB_conv (hQ.trans_lt hs₁) (hQ.trans_lt hs₂)

/-- Local Lipschitz property of `r ↦ thickeningInter A B r` on any compact subinterval
`[q, t] ⊂ Set.Ioi (Metric.setDist A B)` when `Module.finrank ℝ X ≤ 2`. -/
theorem lipschitz_thickeningInter_Icc_of_finrank_le_two
    (hdim : Module.finrank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {q t : ℝ} (hq : q ∈ Set.Ioi (Metric.setDist A B)) (ht : t ∈ Set.Ioi (Metric.setDist A B)) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Set.Icc q t, ∀ r' ∈ Set.Icc q t,
      Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B r') ≤
        ENNReal.ofReal (M * |r - r'|) ∧
      Metric.hausdorffDist (thickeningInter A B r) (thickeningInter A B r') ≤ M * |r - r'| :=
  lipschitz_thickeningInter_Icc_of_Ioi hA_ne hB_ne hA_conv hB_conv le_rfl
    (fun _ hs₁ _ hs₂ ↦ hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two
      hdim hA_ne hA_conv hB_ne hB_conv hs₁ hs₂) hq ht

/-- `LipschitzOnWith` formulation on `Subtype.val ⁻¹' Set.Icc q t` for
`q, t ∈ Set.Ioi (Metric.setDist A B)` when `Module.finrank ℝ X ≤ 2`. -/
theorem lipschitzOnWith_thickeningInterHyperspace_Icc_of_finrank_le_two
    (hdim : Module.finrank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {q t : ℝ} (hq : q ∈ Set.Ioi (Metric.setDist A B)) (ht : t ∈ Set.Ioi (Metric.setDist A B)) :
    ∃ M : ℝ≥0, 0 < M ∧
      LipschitzOnWith M (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Icc q t) :=
  lipschitzOnWith_thickeningInterHyperspace_Ioi hA_ne hB_ne hA_conv hB_conv le_rfl
    (fun _ hs₁ _ hs₂ ↦ hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two
      hdim hA_ne hA_conv hB_ne hB_conv hs₁ hs₂) hq ht

/-- Pointwise Hausdorff extended-distance continuity at every `r₀ > Metric.setDist A B` when
`Module.finrank ℝ X ≤ 2`. -/
theorem tendsto_hausdorffEDist_thickeningInter_of_finrank_le_two
    (hdim : Module.finrank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {r₀ : ℝ} (hr₀ : Metric.setDist A B < r₀) :
    Filter.Tendsto
      (fun r ↦ Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B r₀))
      (𝓝 r₀) (𝓝 0) := by
  have hcont :
      ContinuousAt (thickeningInterHyperspace hA_ne hB_ne) ⟨r₀, hr₀⟩ :=
    (continuous_thickeningInterHyperspace_of_finrank_le_two
      hdim hA_ne hA_conv hB_ne hB_conv).continuousAt
  have hlim :
      Filter.Tendsto
        (fun r : Set.Ioi (Metric.setDist A B) ↦
          Metric.hausdorffEDist (thickeningInter A B r.1) (thickeningInter A B r₀))
        (𝓝 ⟨r₀, hr₀⟩) (𝓝 0) := by
    simpa [Hyperspace.tendsto_nhds_iff, coe_thickeningInterHyperspace] using hcont.tendsto
  have hval :
      Filter.Tendsto
        (fun r : ℝ ↦
          (⟨max r ((Metric.setDist A B + r₀) / 2),
            lt_of_lt_of_le (by linarith) (le_max_right r ((Metric.setDist A B + r₀) / 2))⟩ :
            Set.Ioi (Metric.setDist A B)))
        (𝓝 r₀) (𝓝 ⟨r₀, hr₀⟩) := by
    refine tendsto_subtype_rng.mpr ?_
    have hc : Continuous (fun r : ℝ ↦ max r ((Metric.setDist A B + r₀) / 2)) :=
      continuous_id.max continuous_const
    have heq : max r₀ ((Metric.setDist A B + r₀) / 2) = r₀ :=
      max_eq_left (by linarith)
    simpa only [heq] using hc.tendsto r₀
  refine (hlim.comp hval).congr' ?_
  filter_upwards [Ioi_mem_nhds (by linarith : (Metric.setDist A B + r₀) / 2 < r₀)] with r hr
  simp [max_eq_left hr.le]

/-- Pointwise real Hausdorff-distance continuity at every `r₀ > Metric.setDist A B` when
`Module.finrank ℝ X ≤ 2`. -/
theorem tendsto_hausdorffDist_thickeningInter_of_finrank_le_two
    (hdim : Module.finrank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {r₀ : ℝ} (hr₀ : Metric.setDist A B < r₀) :
    Filter.Tendsto
      (fun r ↦ Metric.hausdorffDist (thickeningInter A B r) (thickeningInter A B r₀))
      (𝓝 r₀) (𝓝 0) := by
  change Filter.Tendsto
    (fun r ↦ (Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B r₀)).toReal)
    (𝓝 r₀) (𝓝 0)
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_hausdorffEDist_thickeningInter_of_finrank_le_two
        hdim hA_ne hA_conv hB_ne hB_conv hr₀)

end LowDimContinuityResults

section LowDimRankResults

private lemma finiteDimensional_and_finrank_le_two_of_rank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hdim : Module.rank ℝ X ≤ 2) :
    FiniteDimensional ℝ X ∧ Module.finrank ℝ X ≤ 2 := by
  have hfin : FiniteDimensional ℝ X :=
    Module.rank_lt_aleph0_iff.mp (hdim.trans_lt Cardinal.ofNat_lt_aleph0)
  have hle : (Module.finrank ℝ X : Cardinal) ≤ 2 := by
    rw [Module.finrank_eq_rank]
    exact hdim
  exact ⟨hfin, Nat.cast_le.mp hle⟩

/-- In any real normed space `X` with `Module.rank ℝ X ≤ 2` (without requiring a separate
`[FiniteDimensional ℝ X]` binder), if `A` and `B` are nonempty convex subsets, then for all
`r, s > Metric.setDist A B` the extended Hausdorff distance between `thickeningInter A B r` and
`thickeningInter A B s` is finite. -/
theorem hausdorffEDist_thickeningInter_ne_top_of_rank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : Module.rank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {r s : ℝ} (hr : Metric.setDist A B < r) (hs : Metric.setDist A B < s) :
    Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B s) ≠ ⊤ := by
  obtain ⟨_, hfin⟩ := finiteDimensional_and_finrank_le_two_of_rank_le_two hdim
  exact hausdorffEDist_thickeningInter_ne_top_of_finrank_le_two
    hfin hA_ne hA_conv hB_ne hB_conv hr hs

/-- Order-form restatement of `hausdorffEDist_thickeningInter_ne_top_of_rank_le_two`. -/
theorem hausdorffEDist_thickeningInter_lt_top_of_rank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : Module.rank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {r s : ℝ} (hr : Metric.setDist A B < r) (hs : Metric.setDist A B < s) :
    Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B s) < ⊤ :=
  lt_top_iff_ne_top.mpr
    (hausdorffEDist_thickeningInter_ne_top_of_rank_le_two hdim hA_ne hA_conv hB_ne hB_conv hr hs)

/-- Hyperspace distance finiteness in `Hyperspace X` when `Module.rank ℝ X ≤ 2`. -/
theorem hyperspace_edist_thickeningInter_ne_top_of_rank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : Module.rank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    (r s : Set.Ioi (Metric.setDist A B)) :
    edist (thickeningInterHyperspace hA_ne hB_ne r)
      (thickeningInterHyperspace hA_ne hB_ne s) ≠ ⊤ := by
  simpa using hausdorffEDist_thickeningInter_ne_top_of_rank_le_two
    hdim hA_ne hA_conv hB_ne hB_conv r.2 s.2

/-- In a real normed space `X` with `Module.rank ℝ X ≤ 2` (without requiring a separate
`[FiniteDimensional ℝ X]` binder), if `A` and `B` are nonempty convex subsets, then
`thickeningInterHyperspace hA_ne hB_ne` is continuous on `Set.Ioi (Metric.setDist A B)`. -/
theorem continuous_thickeningInterHyperspace_of_rank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : Module.rank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B) :
    Continuous (thickeningInterHyperspace hA_ne hB_ne) :=
  continuous_thickeningInterHyperspace_of_ne_top hA_ne hB_ne hA_conv hB_conv
    fun _ hs₁ _ hs₂ ↦ hausdorffEDist_thickeningInter_ne_top_of_rank_le_two
      hdim hA_ne hA_conv hB_ne hB_conv hs₁ hs₂

/-- Continuity on an open interval `(Q, T) ⊆ Set.Ioi (Metric.setDist A B)` when
`Module.rank ℝ X ≤ 2`. -/
theorem continuousOn_thickeningInterHyperspace_Ioo_of_rank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : Module.rank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {Q T : ℝ} (hQ : Metric.setDist A B ≤ Q) :
    ContinuousOn (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Ioo Q T) :=
  continuousOn_thickeningInterHyperspace_Ioo hA_ne hB_ne hA_conv hB_conv hQ
    fun _ hs₁ _ hs₂ ↦ hausdorffEDist_thickeningInter_ne_top_of_rank_le_two
      hdim hA_ne hA_conv hB_ne hB_conv (hQ.trans_lt hs₁.1) (hQ.trans_lt hs₂.1)

/-- Continuity on an unbounded interval `(Q, ∞) ⊆ Set.Ioi (Metric.setDist A B)` when
`Module.rank ℝ X ≤ 2`. -/
theorem continuousOn_thickeningInterHyperspace_Ioi_of_rank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : Module.rank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {Q : ℝ} (hQ : Metric.setDist A B ≤ Q) :
    ContinuousOn (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Ioi Q) :=
  continuousOn_thickeningInterHyperspace_Ioi hA_ne hB_ne hA_conv hB_conv hQ
    fun _ hs₁ _ hs₂ ↦ hausdorffEDist_thickeningInter_ne_top_of_rank_le_two
      hdim hA_ne hA_conv hB_ne hB_conv (hQ.trans_lt hs₁) (hQ.trans_lt hs₂)

/-- Local Lipschitz property of `r ↦ thickeningInter A B r` on any compact subinterval
`[q, t] ⊂ Set.Ioi (Metric.setDist A B)` when `Module.rank ℝ X ≤ 2`. -/
theorem lipschitz_thickeningInter_Icc_of_rank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : Module.rank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {q t : ℝ} (hq : q ∈ Set.Ioi (Metric.setDist A B)) (ht : t ∈ Set.Ioi (Metric.setDist A B)) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Set.Icc q t, ∀ r' ∈ Set.Icc q t,
      Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B r') ≤
        ENNReal.ofReal (M * |r - r'|) ∧
      Metric.hausdorffDist (thickeningInter A B r) (thickeningInter A B r') ≤ M * |r - r'| :=
  lipschitz_thickeningInter_Icc_of_Ioi hA_ne hB_ne hA_conv hB_conv le_rfl
    (fun _ hs₁ _ hs₂ ↦ hausdorffEDist_thickeningInter_ne_top_of_rank_le_two
      hdim hA_ne hA_conv hB_ne hB_conv hs₁ hs₂) hq ht

/-- `LipschitzOnWith` formulation on `Subtype.val ⁻¹' Set.Icc q t` for
`q, t ∈ Set.Ioi (Metric.setDist A B)` when `Module.rank ℝ X ≤ 2`. -/
theorem lipschitzOnWith_thickeningInterHyperspace_Icc_of_rank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : Module.rank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {q t : ℝ} (hq : q ∈ Set.Ioi (Metric.setDist A B)) (ht : t ∈ Set.Ioi (Metric.setDist A B)) :
    ∃ M : ℝ≥0, 0 < M ∧
      LipschitzOnWith M (thickeningInterHyperspace hA_ne hB_ne) (Subtype.val ⁻¹' Set.Icc q t) :=
  lipschitzOnWith_thickeningInterHyperspace_Ioi hA_ne hB_ne hA_conv hB_conv le_rfl
    (fun _ hs₁ _ hs₂ ↦ hausdorffEDist_thickeningInter_ne_top_of_rank_le_two
      hdim hA_ne hA_conv hB_ne hB_conv hs₁ hs₂) hq ht

/-- Pointwise Hausdorff extended-distance continuity at every `r₀ > Metric.setDist A B` when
`Module.rank ℝ X ≤ 2`. -/
theorem tendsto_hausdorffEDist_thickeningInter_of_rank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : Module.rank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {r₀ : ℝ} (hr₀ : Metric.setDist A B < r₀) :
    Filter.Tendsto
      (fun r ↦ Metric.hausdorffEDist (thickeningInter A B r) (thickeningInter A B r₀))
      (𝓝 r₀) (𝓝 0) := by
  obtain ⟨_, hfin⟩ := finiteDimensional_and_finrank_le_two_of_rank_le_two hdim
  exact tendsto_hausdorffEDist_thickeningInter_of_finrank_le_two
    hfin hA_ne hA_conv hB_ne hB_conv hr₀

/-- Pointwise real Hausdorff-distance continuity at every `r₀ > Metric.setDist A B` when
`Module.rank ℝ X ≤ 2`. -/
theorem tendsto_hausdorffDist_thickeningInter_of_rank_le_two
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hdim : Module.rank ℝ X ≤ 2) {A B : Set X}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B)
    {r₀ : ℝ} (hr₀ : Metric.setDist A B < r₀) :
    Filter.Tendsto
      (fun r ↦ Metric.hausdorffDist (thickeningInter A B r) (thickeningInter A B r₀))
      (𝓝 r₀) (𝓝 0) := by
  obtain ⟨_, hfin⟩ := finiteDimensional_and_finrank_le_two_of_rank_le_two hdim
  exact tendsto_hausdorffDist_thickeningInter_of_finrank_le_two
    hfin hA_ne hA_conv hB_ne hB_conv hr₀

end LowDimRankResults

section PlanarContinuityWitness

/-- Instantiation on the disjoint, unbounded convex planar sets `A = {p | p 1 ≤ 0}` and
`B = {p | 0 ≤ p 0 ∧ 1 ≤ p 1}` in `EuclideanSpace ℝ (Fin 2)`: `thickeningInterHyperspace` is
continuous on `(1, ∞)`, locally Lipschitz on every `[q, t] ⊂ (1, ∞)`, and continuous in
`Metric.hausdorffDist` at every `r₀ > 1`. -/
theorem continuous_halfPlane_quadrant_thickeningInter :
    let A : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≤ 0}
    let B : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ 1 ≤ p 1}
    ∃ (hA_ne : A.Nonempty) (hB_ne : B.Nonempty),
      Metric.setDist A B = 1 ∧
      Continuous (thickeningInterHyperspace hA_ne hB_ne) ∧
      (∀ {r₀ : ℝ}, 1 < r₀ →
        Filter.Tendsto
          (fun r ↦ Metric.hausdorffDist (thickeningInter A B r) (thickeningInter A B r₀))
          (𝓝 r₀) (𝓝 0)) ∧
      (∀ {q t : ℝ}, 1 < q → 1 < t →
        ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Set.Icc q t, ∀ r' ∈ Set.Icc q t,
          Metric.hausdorffDist (thickeningInter A B r) (thickeningInter A B r') ≤
            M * |r - r'|) := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 1 ≤ 0}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 0 ∧ 1 ≤ p 1}
  obtain ⟨hA_ne, hA_conv, hB_ne, hB_conv, _, hsetDist, _, _⟩ :=
    nonvacuity_halfPlane_quadrant_thickeningInter
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤ 2 := by
    rw [finrank_euclideanSpace_fin]
  refine ⟨hA_ne, hB_ne, hsetDist,
    continuous_thickeningInterHyperspace_of_finrank_le_two hdim hA_ne hA_conv hB_ne hB_conv,
    fun {r₀} hr₀ ↦ tendsto_hausdorffDist_thickeningInter_of_finrank_le_two
      hdim hA_ne hA_conv hB_ne hB_conv (by rw [hsetDist]; exact hr₀),
    fun {q t} hq ht ↦ ?_⟩
  obtain ⟨M, hM_pos, hM⟩ := lipschitz_thickeningInter_Icc_of_finrank_le_two
    hdim hA_ne hA_conv hB_ne hB_conv (by rw [hsetDist]; exact hq) (by rw [hsetDist]; exact ht)
  exact ⟨M, hM_pos, fun r hr r' hr' ↦ (hM r hr r' hr').2⟩

end PlanarContinuityWitness

end Papers.arxiv_2512_06327
