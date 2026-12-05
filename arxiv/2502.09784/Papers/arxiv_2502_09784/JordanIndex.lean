module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Topology.JordanCurve.Enclosure
public import Papers.arxiv_2502_09784.OpenConnectedness

/-!
# Jordan Curve Index, Inside/Outside Regions, and Constructive JCT (`arXiv:2502.09784v1`)

The Jordan curve index $\mathrm{ind}(\zeta; \gamma) \in \{0, 1\}$, inside and outside regions
$\mathrm{in}(\gamma)$ and $\mathrm{out}(\gamma)$, polygonal-path connectivity and the
constructive Jordan Curve Theorem, and the Section 3 separation, closure, compactness, and
distance properties of parameterized Jordan curves from Douglas S. Bridges, *On the Constructive
Theory of Jordan Curves* (`arXiv:2502.09784v1`), proved under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Index and regions**: `jordanCurveIndex`, `curveIn`, `curveOut`,
  `jordanCurveIndex_congr_carrier`, `AreEquivalentPaths.jordanCurveIndex_eq`,
  `curveIn_eq_jordanInside`, `curveOut_eq_jordanOutside`, `curveIn_union_curveOut`,
  `disjoint_curveIn_curveOut`.
- **Constructive JCT and closures**: `IsParamJordanCurve.isPathConnected_curveIn`,
  `IsParamJordanCurve.isPathConnected_curveOut`,
  `IsParamJordanCurve.exists_polygonalPath_or_dist_index_eq_one`,
  `IsParamJordanCurve.jordanCurveIndex_eq_iff_exists_polygonalPath`,
  `IsParamJordanCurve.exists_norm_gt_index_eq_zero`,
  `IsParamJordanCurve.exists_mem_curveIn_and_curveOut_near`,
  `IsParamJordanCurve.closure_curveIn_eq_filledHull`,
  `IsParamJordanCurve.closure_curveIn_eq_union`, `IsParamJordanCurve.closure_curveOut_eq_union`,
  `IsParamJordanCurve.dense_curveIn_union_curveOut`.
- **Section 3 propositions** (`IsParamJordanCurve.*`): `ball_subset_metricCompl_and_index_eq`,
  `isOpen_curveIn_and_curveOut`, `closure_curveIn_inter_curveOut`,
  `curveIn_inter_closure_curveOut`, `closure_curveIn_inter_closure_curveOut`,
  `exists_mem_inter_pathCarrier_of_joins`, `exists_mem_Icc_infDist_lt_of_joins`,
  `isCompact_closure_curveIn`, `isBishopLocallyCompact_closure_curveOut`,
  `infDist_curveIn_eq_infDist_pathCarrier`, `infDist_curveOut_eq_infDist_pathCarrier`,
  `curveIn_eq_metricCompl_closure_curveOut`, `curveOut_eq_metricCompl_closure_curveIn`,
  `closedBall_subset_closure_curveIn`, `closedBall_subset_closure_curveOut`,
  `exists_mem_closure_curveIn_norm_sub_eq_and_infDist_lt`.

## Source correspondence

- `main.tex` (`arXiv:2502.09784v1`), Sections 1 and 3:
  index, inside/outside, and JCT (lines 122–128, 1250–1301); `\label{oct15p1}`, `\label{dec02c1}`,
  `\label{dec02c2}`, `\label{mar7p1}`, `\label{mar6p2}`, `\label{aug02c1}`, `\label{oct29p1}`,
  `\label{mar6l3}` (lines 1302–1554).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Filter Metric Set Topology

/-! ### 1. Jordan curve index, inside/outside regions, and constructive JCT -/

section JordanIndex

/-- The **Jordan curve index** $\mathrm{ind}(\zeta; \gamma) \in \{0, 1\}$ of
$\zeta \in \mathbb{C}$ with respect to a curve $\gamma$ on $[a, b]$, equal to $1$ on
`TauCeti.jordanInside` of `pathCarrier γ a b` and $0$ otherwise. -/
def jordanCurveIndex (γ : ℝ → ℂ) (a b : ℝ) (ζ : ℂ) : ℕ :=
  @ite ℕ (ζ ∈ TauCeti.jordanInside (pathCarrier γ a b)) (Classical.propDecidable _) 1 0

theorem jordanCurveIndex_def (γ : ℝ → ℂ) (a b : ℝ) (ζ : ℂ) :
    jordanCurveIndex γ a b ζ =
      @ite ℕ (ζ ∈ TauCeti.jordanInside (pathCarrier γ a b)) (Classical.propDecidable _) 1 0 :=
  by rfl

/-- The **inside** $\mathrm{in}(\gamma) = \{z \in -\mathrm{car}(\gamma) :
\mathrm{ind}(z; \gamma) = 1\}$ of a curve $\gamma$ on $[a, b]$. -/
def curveIn (γ : ℝ → ℂ) (a b : ℝ) : Set ℂ :=
  {z ∈ metricCompl (pathCarrier γ a b) | jordanCurveIndex γ a b z = 1}

theorem curveIn_def (γ : ℝ → ℂ) (a b : ℝ) :
    curveIn γ a b =
      {z ∈ metricCompl (pathCarrier γ a b) | jordanCurveIndex γ a b z = 1} := by rfl

/-- The **outside** $\mathrm{out}(\gamma) = \{z \in -\mathrm{car}(\gamma) :
\mathrm{ind}(z; \gamma) = 0\}$ of a curve $\gamma$ on $[a, b]$. -/
def curveOut (γ : ℝ → ℂ) (a b : ℝ) : Set ℂ :=
  {z ∈ metricCompl (pathCarrier γ a b) | jordanCurveIndex γ a b z = 0}

theorem curveOut_def (γ : ℝ → ℂ) (a b : ℝ) :
    curveOut γ a b =
      {z ∈ metricCompl (pathCarrier γ a b) | jordanCurveIndex γ a b z = 0} := by rfl

@[simp, grind =]
theorem jordanCurveIndex_eq_one_iff {γ : ℝ → ℂ} {a b : ℝ} {ζ : ℂ} :
    jordanCurveIndex γ a b ζ = 1 ↔ ζ ∈ TauCeti.jordanInside (pathCarrier γ a b) := by
  classical rw [jordanCurveIndex_def]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem jordanCurveIndex_eq_zero_iff {γ : ℝ → ℂ} {a b : ℝ} {ζ : ℂ} :
    jordanCurveIndex γ a b ζ = 0 ↔ ζ ∉ TauCeti.jordanInside (pathCarrier γ a b) := by
  classical rw [jordanCurveIndex_def]; split_ifs with h <;> simp [h]

/-- The Jordan curve index takes values in `{0, 1}`. -/
theorem jordanCurveIndex_eq_zero_or_one (γ : ℝ → ℂ) (a b : ℝ) (ζ : ℂ) :
    jordanCurveIndex γ a b ζ = 0 ∨ jordanCurveIndex γ a b ζ = 1 := by
  classical rw [jordanCurveIndex_def]; split_ifs <;> simp

/-- The Jordan curve index is at most `1`. -/
theorem jordanCurveIndex_le_one (γ : ℝ → ℂ) (a b : ℝ) (ζ : ℂ) :
    jordanCurveIndex γ a b ζ ≤ 1 := by
  rcases jordanCurveIndex_eq_zero_or_one γ a b ζ with h | h <;> omega

/-- The Jordan curve index depends only on the carrier `pathCarrier γ a b`. -/
theorem jordanCurveIndex_congr_carrier {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (h : pathCarrier γ₁ a₁ b₁ = pathCarrier γ₂ a₂ b₂) (ζ : ℂ) :
    jordanCurveIndex γ₁ a₁ b₁ ζ = jordanCurveIndex γ₂ a₂ b₂ ζ := by
  classical rw [jordanCurveIndex_def, jordanCurveIndex_def]; simp only [h]

/-- Equivalent paths assign the same Jordan curve index to every point of `ℂ`. -/
theorem AreEquivalentPaths.jordanCurveIndex_eq {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) (ζ : ℂ) :
    jordanCurveIndex γ₁ a₁ b₁ ζ = jordanCurveIndex γ₂ a₂ b₂ ζ :=
  jordanCurveIndex_congr_carrier h.pathCarrier_eq ζ

/-- `curveIn γ a b` coincides with `TauCeti.jordanInside (pathCarrier γ a b)`. -/
@[simp]
theorem curveIn_eq_jordanInside (γ : ℝ → ℂ) (a b : ℝ) :
    curveIn γ a b = TauCeti.jordanInside (pathCarrier γ a b) := by
  ext z
  rw [curveIn_def, mem_sep_iff, mem_metricCompl_iff_notMem_closure,
    (isClosed_pathCarrier γ a b).closure_eq, jordanCurveIndex_eq_one_iff]
  exact ⟨And.right, fun hz ↦ ⟨(TauCeti.mem_jordanInside_iff.mp hz).2, hz⟩⟩

/-- `curveOut γ a b` coincides with `TauCeti.jordanOutside (pathCarrier γ a b)`. -/
@[simp]
theorem curveOut_eq_jordanOutside (γ : ℝ → ℂ) (a b : ℝ) :
    curveOut γ a b = TauCeti.jordanOutside (pathCarrier γ a b) := by
  ext z
  rw [curveOut_def, mem_sep_iff, mem_metricCompl_iff_notMem_closure,
    (isClosed_pathCarrier γ a b).closure_eq, jordanCurveIndex_eq_zero_iff,
    TauCeti.mem_jordanInside_iff, TauCeti.mem_jordanOutside_iff]
  exact ⟨fun ⟨hzC, hnot⟩ hzH ↦ hnot ⟨hzH, hzC⟩,
    fun hzH ↦ ⟨fun hzC ↦ hzH (TauCeti.subset_filledHull hzC), fun h ↦ hzH h.1⟩⟩

/-- `curveIn γ a b ∪ curveOut γ a b` equals the metric complement of `pathCarrier γ a b`. -/
theorem curveIn_union_curveOut (γ : ℝ → ℂ) (a b : ℝ) :
    curveIn γ a b ∪ curveOut γ a b = metricCompl (pathCarrier γ a b) := by
  rw [curveIn_eq_jordanInside, curveOut_eq_jordanOutside,
    TauCeti.jordanInside_union_jordanOutside, metricCompl_eq_compl_closure,
    (isClosed_pathCarrier γ a b).closure_eq]

/-- `curveIn γ a b` and `curveOut γ a b` are disjoint. -/
theorem disjoint_curveIn_curveOut (γ : ℝ → ℂ) (a b : ℝ) :
    Disjoint (curveIn γ a b) (curveOut γ a b) := by
  rw [curveIn_eq_jordanInside, curveOut_eq_jordanOutside]
  exact TauCeti.disjoint_jordanInside_jordanOutside (pathCarrier γ a b)

variable {γ : ℝ → ℂ} {a b : ℝ}

/-- The inside `curveIn γ a b` of a parameterized Jordan curve is path-connected. -/
theorem IsParamJordanCurve.isPathConnected_curveIn (hγ : IsParamJordanCurve γ a b) :
    IsPathConnected (curveIn γ a b) := by
  rw [curveIn_eq_jordanInside]; exact hγ.isJordanCurve_pathCarrier.isPathConnected_jordanInside

/-- The outside `curveOut γ a b` of a parameterized Jordan curve is path-connected. -/
theorem IsParamJordanCurve.isPathConnected_curveOut (hγ : IsParamJordanCurve γ a b) :
    IsPathConnected (curveOut γ a b) := by
  rw [curveOut_eq_jordanOutside]; exact hγ.isJordanCurve_pathCarrier.isPathConnected_jordanOutside

/-- The inside `curveIn γ a b` of a parameterized Jordan curve is nonempty. -/
theorem IsParamJordanCurve.nonempty_curveIn (hγ : IsParamJordanCurve γ a b) :
    (curveIn γ a b).Nonempty := by
  rw [curveIn_eq_jordanInside]; exact hγ.isJordanCurve_pathCarrier.jordanInside_nonempty

/-- The outside `curveOut γ a b` of a parameterized Jordan curve is nonempty. -/
theorem IsParamJordanCurve.nonempty_curveOut (hγ : IsParamJordanCurve γ a b) :
    (curveOut γ a b).Nonempty := by
  rw [curveOut_eq_jordanOutside]; exact hγ.isJordanCurve_pathCarrier.jordanOutside_nonempty

/-- **Constructive Jordan Curve Theorem (JCT)**: for any two points `z, z'` off a parameterized
Jordan curve `γ`, either `z` and `z'` are joined by a polygonal path bounded away from `γ`, or
their Jordan curve indices differ by `1`. -/
theorem IsParamJordanCurve.exists_polygonalPath_or_dist_index_eq_one
    (hγ : IsParamJordanCurve γ a b) {z z' : ℂ}
    (hz : z ∈ metricCompl (pathCarrier γ a b))
    (hz' : z' ∈ metricCompl (pathCarrier γ a b)) :
    (∃ μ : ℝ → ℂ, IsPolygonalPath μ 0 1 ∧ μ 0 = z ∧ μ 1 = z' ∧
        ∃ c > 0, BoundedAwayFrom (pathCarrier μ 0 1) γ a b c) ∨
      |(jordanCurveIndex γ a b z : ℤ) - (jordanCurveIndex γ a b z' : ℤ)| = 1 := by
  have hC := hγ.isJordanCurve_pathCarrier
  have hz_mem : z ∈ curveIn γ a b ∨ z ∈ curveOut γ a b := by
    rwa [← mem_union, curveIn_union_curveOut]
  have hz'_mem : z' ∈ curveIn γ a b ∨ z' ∈ curveOut γ a b := by
    rwa [← mem_union, curveIn_union_curveOut]
  rcases hz_mem with hzI | hzO <;> rcases hz'_mem with hz'I | hz'O
  · obtain ⟨μ, hμ, hμ₀, hμ₁, hμU⟩ := exists_polygonalPath_of_isOpen_isPreconnected
      (by rw [curveIn_eq_jordanInside]; exact hC.isOpen_jordanInside)
      (by rw [curveIn_eq_jordanInside]; exact hC.isConnected_jordanInside.isPreconnected)
      hzI hz'I
    have hμM : PathLiesInOpen μ 0 1 (metricCompl (pathCarrier γ a b)) :=
      pathLiesInOpen_iff_subset.mpr ⟨hμ.isParamPath, isOpen_metricCompl _,
        hμU.subset.trans (curveIn_union_curveOut γ a b ▸ subset_union_left)⟩
    exact Or.inl ⟨μ, hμ, hμ₀, hμ₁, hμM.exists_boundedAwayFrom hγ.isParamPath⟩
  · right
    rw [curveIn_def, mem_sep_iff] at hzI
    rw [curveOut_def, mem_sep_iff] at hz'O
    rw [hzI.2, hz'O.2]; norm_num
  · right
    rw [curveOut_def, mem_sep_iff] at hzO
    rw [curveIn_def, mem_sep_iff] at hz'I
    rw [hzO.2, hz'I.2]; norm_num
  · obtain ⟨μ, hμ, hμ₀, hμ₁, hμU⟩ := exists_polygonalPath_of_isOpen_isPreconnected
      (by rw [curveOut_eq_jordanOutside]; exact hC.isOpen_jordanOutside)
      (by rw [curveOut_eq_jordanOutside]; exact hC.isConnected_jordanOutside.isPreconnected)
      hzO hz'O
    have hμM : PathLiesInOpen μ 0 1 (metricCompl (pathCarrier γ a b)) :=
      pathLiesInOpen_iff_subset.mpr ⟨hμ.isParamPath, isOpen_metricCompl _,
        hμU.subset.trans (curveIn_union_curveOut γ a b ▸ subset_union_right)⟩
    exact Or.inl ⟨μ, hμ, hμ₀, hμ₁, hμM.exists_boundedAwayFrom hγ.isParamPath⟩

/-- Two points `z, z'` off a parameterized Jordan curve `γ` have the same Jordan curve index if
and only if they can be joined by a polygonal path whose carrier is bounded away from `γ`. -/
theorem IsParamJordanCurve.jordanCurveIndex_eq_iff_exists_polygonalPath
    (hγ : IsParamJordanCurve γ a b) {z z' : ℂ}
    (hz : z ∈ metricCompl (pathCarrier γ a b))
    (hz' : z' ∈ metricCompl (pathCarrier γ a b)) :
    jordanCurveIndex γ a b z = jordanCurveIndex γ a b z' ↔
      ∃ μ : ℝ → ℂ, IsPolygonalPath μ 0 1 ∧ μ 0 = z ∧ μ 1 = z' ∧
        ∃ c > 0, BoundedAwayFrom (pathCarrier μ 0 1) γ a b c := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rcases hγ.exists_polygonalPath_or_dist_index_eq_one hz hz' with hpath | hdiff
    · exact hpath
    · rw [heq, sub_self, abs_zero] at hdiff; norm_num at hdiff
  · rintro ⟨μ, hμ, hμ₀, hμ₁, c, -, hbd⟩
    have hpre : IsPreconnected (pathCarrier μ 0 1) :=
      hμ.isParamPath.pathCarrier_eq_image ▸ isPreconnected_Icc.image μ hμ.isParamPath.continuousOn
    have hdisj : Disjoint (pathCarrier μ 0 1) (pathCarrier γ a b) :=
      (disjoint_self_metricCompl (pathCarrier γ a b)).symm.mono_left hbd.subset_metricCompl
    have hz_car : z ∈ pathCarrier μ 0 1 := hμ₀ ▸ mem_pathCarrier_of_mem_Icc ⟨le_rfl, zero_le_one⟩
    have hz'_car : z' ∈ pathCarrier μ 0 1 :=
      hμ₁ ▸ mem_pathCarrier_of_mem_Icc ⟨zero_le_one, le_rfl⟩
    rcases hγ.isJordanCurve_pathCarrier.subset_jordanInside_or_jordanOutside hpre hdisj with
      hin | hout
    · rw [jordanCurveIndex_eq_one_iff.mpr (hin hz_car),
        jordanCurveIndex_eq_one_iff.mpr (hin hz'_car)]
    · have hdisjIO := TauCeti.disjoint_jordanInside_jordanOutside (pathCarrier γ a b)
      rw [jordanCurveIndex_eq_zero_iff.mpr (disjoint_right.mp hdisjIO (hout hz_car)),
        jordanCurveIndex_eq_zero_iff.mpr (disjoint_right.mp hdisjIO (hout hz'_car))]

/-- All points of sufficiently large norm have Jordan curve index `0`. -/
theorem IsParamJordanCurve.exists_norm_gt_index_eq_zero (hγ : IsParamJordanCurve γ a b) :
    ∃ R > 0, ∀ z : ℂ, R < ‖z‖ → jordanCurveIndex γ a b z = 0 := by
  obtain ⟨R, hR⟩ :=
    hγ.isJordanCurve_pathCarrier.isCompact_filledHull.isBounded.subset_closedBall 0
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun z hz ↦ ?_⟩
  rw [jordanCurveIndex_eq_zero_iff]
  intro hzI
  have hle : ‖z‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      hR (TauCeti.mem_jordanInside_iff.mp hzI).1
  linarith [le_max_left R 1]

/-- Near every point `z ∈ pathCarrier γ a b` of a parameterized Jordan curve `γ`, there are points
of both `curveIn γ a b` and `curveOut γ a b` within any distance `ε > 0`. -/
theorem IsParamJordanCurve.exists_mem_curveIn_and_curveOut_near
    (hγ : IsParamJordanCurve γ a b) {z : ℂ} (hz : z ∈ pathCarrier γ a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w₁ ∈ curveIn γ a b, ∃ w₂ ∈ curveOut γ a b, ‖w₁ - z‖ < ε ∧ ‖w₂ - z‖ < ε := by
  have hC := hγ.isJordanCurve_pathCarrier
  have hz_clI : z ∈ closure (curveIn γ a b) :=
    curveIn_eq_jordanInside γ a b ▸ frontier_subset_closure (hC.frontier_jordanInside.symm ▸ hz)
  have hz_clO : z ∈ closure (curveOut γ a b) :=
    curveOut_eq_jordanOutside γ a b ▸
      frontier_subset_closure (hC.frontier_jordanOutside.symm ▸ hz)
  obtain ⟨w₁, hw₁, hd₁⟩ := Metric.mem_closure_iff.mp hz_clI ε hε
  obtain ⟨w₂, hw₂, hd₂⟩ := Metric.mem_closure_iff.mp hz_clO ε hε
  rw [dist_comm, dist_eq_norm] at hd₁ hd₂
  exact ⟨w₁, hw₁, w₂, hw₂, hd₁, hd₂⟩

/-- For a parameterized Jordan curve `γ`, `closure (curveIn γ a b)` equals
`TauCeti.filledHull (pathCarrier γ a b)`. -/
theorem IsParamJordanCurve.closure_curveIn_eq_filledHull (hγ : IsParamJordanCurve γ a b) :
    closure (curveIn γ a b) = TauCeti.filledHull (pathCarrier γ a b) := by
  rw [curveIn_eq_jordanInside, hγ.isJordanCurve_pathCarrier.closure_jordanInside]

/-- For a parameterized Jordan curve `γ`, `closure (curveIn γ a b)` equals
`curveIn γ a b ∪ pathCarrier γ a b`. -/
theorem IsParamJordanCurve.closure_curveIn_eq_union (hγ : IsParamJordanCurve γ a b) :
    closure (curveIn γ a b) = curveIn γ a b ∪ pathCarrier γ a b := by
  rw [hγ.closure_curveIn_eq_filledHull, curveIn_eq_jordanInside, TauCeti.jordanInside_union_self]

/-- For a parameterized Jordan curve `γ`, `closure (curveOut γ a b)` equals
`curveOut γ a b ∪ pathCarrier γ a b`. -/
theorem IsParamJordanCurve.closure_curveOut_eq_union (hγ : IsParamJordanCurve γ a b) :
    closure (curveOut γ a b) = curveOut γ a b ∪ pathCarrier γ a b := by
  rw [curveOut_eq_jordanOutside, hγ.isJordanCurve_pathCarrier.closure_jordanOutside_eq_union,
    union_comm]

/-- For a parameterized Jordan curve `γ`, `curveIn γ a b ∪ curveOut γ a b` is dense in `ℂ`. -/
theorem IsParamJordanCurve.dense_curveIn_union_curveOut (hγ : IsParamJordanCurve γ a b) :
    Dense (curveIn γ a b ∪ curveOut γ a b) := by
  rw [dense_iff_closure_eq, closure_union, hγ.closure_curveIn_eq_union,
    hγ.closure_curveOut_eq_union, curveIn_eq_jordanInside, curveOut_eq_jordanOutside]
  have heq :
      (TauCeti.jordanInside (pathCarrier γ a b) ∪ pathCarrier γ a b) ∪
        (TauCeti.jordanOutside (pathCarrier γ a b) ∪ pathCarrier γ a b) =
      TauCeti.jordanInside (pathCarrier γ a b) ∪ pathCarrier γ a b ∪
        TauCeti.jordanOutside (pathCarrier γ a b) := by
    ext z; simp only [mem_union]; tauto
  rw [heq, TauCeti.jordanInside_union_self_union_jordanOutside]

/-- For a parameterized Jordan curve `γ`, `curveIn γ a b ∪ pathCarrier γ a b ∪ curveOut γ a b` is
dense in `ℂ`. -/
theorem IsParamJordanCurve.dense_curveIn_union_carrier_union_curveOut
    (hγ : IsParamJordanCurve γ a b) :
    Dense (curveIn γ a b ∪ pathCarrier γ a b ∪ curveOut γ a b) :=
  hγ.dense_curveIn_union_curveOut.mono fun _ h ↦ Or.elim h (fun hI ↦ Or.inl (Or.inl hI)) Or.inr

end JordanIndex

/-! ### 2. Separation, closure, compactness, and distance propositions -/

section SeparationAndDistance

variable {γ : ℝ → ℂ} {a b : ℝ}

/-- If `γ` is a parameterized Jordan curve and `ζ ∈ metricCompl (pathCarrier γ a b)`, then
`Metric.ball ζ (Metric.infDist ζ (pathCarrier γ a b))` lies in
`metricCompl (pathCarrier γ a b)` and `jordanCurveIndex γ a b` is constant on it. -/
theorem IsParamJordanCurve.ball_subset_metricCompl_and_index_eq
    (hγ : IsParamJordanCurve γ a b) {ζ : ℂ}
    (hζ : ζ ∈ metricCompl (pathCarrier γ a b)) :
    Metric.ball ζ (Metric.infDist ζ (pathCarrier γ a b)) ⊆
        metricCompl (pathCarrier γ a b) ∧
      ∀ z ∈ Metric.ball ζ (Metric.infDist ζ (pathCarrier γ a b)),
        jordanCurveIndex γ a b z = jordanCurveIndex γ a b ζ := by
  set r := Metric.infDist ζ (pathCarrier γ a b)
  have hseg_bd : ∀ z ∈ Metric.ball ζ r,
      ∃ s > 0, BoundedAwayFrom (pathCarrier (linPath ζ z) 0 1) γ a b s := by
    intro z hz
    have hs : 0 < r - ‖z - ζ‖ := by rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    refine ⟨r - ‖z - ζ‖, hs, boundedAwayFrom_iff.mpr ⟨hs, fun w hw ↦ ?_⟩⟩
    rw [pathCarrier_linPath, segment_eq_image_Icc] at hw
    obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := hw
    rw [Metric.le_infDist hγ.isParamPath.nonempty_pathCarrier]
    intro p hp
    have hw_sub : (1 - t) • ζ + t • z - ζ = t • (z - ζ) := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hw_norm : ‖((1 - t) • ζ + t • z) - ζ‖ ≤ ‖z - ζ‖ := by
      rw [hw_sub, norm_smul, Real.norm_of_nonneg ht₀]
      exact mul_le_of_le_one_left (norm_nonneg _) ht₁
    have hr_le : r ≤ ‖ζ - p‖ := by
      simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := ζ) hp
    have htri : ‖ζ - p‖ ≤ ‖((1 - t) • ζ + t • z) - ζ‖ + ‖((1 - t) • ζ + t • z) - p‖ := by
      calc
        ‖ζ - p‖ = ‖(ζ - ((1 - t) • ζ + t • z)) + (((1 - t) • ζ + t • z) - p)‖ := by abel_nf
        _ ≤ ‖ζ - ((1 - t) • ζ + t • z)‖ + ‖((1 - t) • ζ + t • z) - p‖ := norm_add_le _ _
        _ = ‖((1 - t) • ζ + t • z) - ζ‖ + ‖((1 - t) • ζ + t • z) - p‖ := by rw [norm_sub_rev]
    rw [dist_eq_norm]; linarith
  have hsub : Metric.ball ζ r ⊆ metricCompl (pathCarrier γ a b) := fun z hz ↦
    let ⟨_, _, hbd⟩ := hseg_bd z hz
    hbd.subset_metricCompl (pathCarrier_linPath ζ z ▸ right_mem_segment ℝ ζ z)
  exact ⟨hsub, fun z hz ↦ ((hγ.jordanCurveIndex_eq_iff_exists_polygonalPath hζ (hsub hz)).mpr
    ⟨linPath ζ z, isPolygonalPath_linPath ζ z, linPath_zero ζ z, linPath_one ζ z,
      hseg_bd z hz⟩).symm⟩

/-- Both `curveIn γ a b` and `curveOut γ a b` of a parameterized Jordan curve `γ` are open. -/
theorem IsParamJordanCurve.isOpen_curveIn_and_curveOut (hγ : IsParamJordanCurve γ a b) :
    IsOpen (curveIn γ a b) ∧ IsOpen (curveOut γ a b) := by
  rw [curveIn_eq_jordanInside, curveOut_eq_jordanOutside]
  exact ⟨hγ.isJordanCurve_pathCarrier.isOpen_jordanInside,
    hγ.isJordanCurve_pathCarrier.isOpen_jordanOutside⟩

/-- `closure (curveIn γ a b)` and `curveOut γ a b` are disjoint for a parameterized Jordan
curve. -/
theorem IsParamJordanCurve.closure_curveIn_inter_curveOut (hγ : IsParamJordanCurve γ a b) :
    closure (curveIn γ a b) ∩ curveOut γ a b = ∅ := by
  rw [hγ.closure_curveIn_eq_filledHull, curveOut_eq_jordanOutside, TauCeti.jordanOutside_def,
    inter_compl_self]

/-- `curveIn γ a b` and `closure (curveOut γ a b)` are disjoint for a parameterized Jordan
curve. -/
theorem IsParamJordanCurve.curveIn_inter_closure_curveOut (hγ : IsParamJordanCurve γ a b) :
    curveIn γ a b ∩ closure (curveOut γ a b) = ∅ := by
  rw [curveIn_eq_jordanInside, curveOut_eq_jordanOutside,
    hγ.isJordanCurve_pathCarrier.closure_jordanOutside, inter_compl_self]

/-- The intersection of `closure (curveIn γ a b)` and `closure (curveOut γ a b)` equals
`pathCarrier γ a b`. -/
theorem IsParamJordanCurve.closure_curveIn_inter_closure_curveOut
    (hγ : IsParamJordanCurve γ a b) :
    closure (curveIn γ a b) ∩ closure (curveOut γ a b) = pathCarrier γ a b := by
  rw [hγ.closure_curveIn_eq_filledHull, curveOut_eq_jordanOutside,
    hγ.isJordanCurve_pathCarrier.closure_jordanOutside]
  ext z
  simp only [mem_inter_iff, mem_compl_iff, TauCeti.mem_jordanInside_iff]
  exact ⟨fun ⟨hzH, hnot⟩ ↦ by_contra fun hzC ↦ hnot ⟨hzH, hzC⟩,
    fun hzC ↦ ⟨TauCeti.subset_filledHull hzC, fun h ↦ h.2 hzC⟩⟩

/-- Any parameterized path `μ` joining `ξ ∈ closure (curveIn γ a b)` to
`η ∈ closure (curveOut γ a b)` meets `pathCarrier γ a b`. -/
theorem IsParamJordanCurve.exists_mem_inter_pathCarrier_of_joins
    (hγ : IsParamJordanCurve γ a b) {ξ η : ℂ}
    (hξ : ξ ∈ closure (curveIn γ a b)) (hη : η ∈ closure (curveOut γ a b))
    {μ : ℝ → ℂ} {c d : ℝ} (hμ : IsParamPath μ c d) (hμ₀ : μ c = ξ) (hμ₁ : μ d = η) :
    ∃ z ∈ pathCarrier μ c d, z ∈ pathCarrier γ a b := by
  by_contra hnone
  push Not at hnone
  have hpre : IsPreconnected (pathCarrier μ c d) :=
    hμ.pathCarrier_eq_image ▸ isPreconnected_Icc.image μ hμ.continuousOn
  rcases hγ.isJordanCurve_pathCarrier.subset_jordanInside_or_jordanOutside hpre
      (disjoint_left.mpr hnone) with hin | hout
  · have hηI : η ∈ curveIn γ a b := curveIn_eq_jordanInside γ a b ▸
      hin (hμ₁ ▸ mem_pathCarrier_of_mem_Icc (right_mem_Icc.mpr hμ.lt.le))
    have hmem : η ∈ curveIn γ a b ∩ closure (curveOut γ a b) := ⟨hηI, hη⟩
    rwa [hγ.curveIn_inter_closure_curveOut] at hmem
  · have hξO : ξ ∈ curveOut γ a b := curveOut_eq_jordanOutside γ a b ▸
      hout (hμ₀ ▸ mem_pathCarrier_of_mem_Icc (left_mem_Icc.mpr hμ.lt.le))
    have hmem : ξ ∈ closure (curveIn γ a b) ∩ curveOut γ a b := ⟨hξ, hξO⟩
    rwa [hγ.closure_curveIn_inter_curveOut] at hmem

/-- Any parameterized path `μ` joining `ξ ∈ closure (curveIn γ a b)` to
`η ∈ closure (curveOut γ a b)` passes within every `ε > 0` of `γ t` for some `t ∈ [a, b]`. -/
theorem IsParamJordanCurve.exists_mem_Icc_infDist_lt_of_joins
    (hγ : IsParamJordanCurve γ a b) {ξ η : ℂ}
    (hξ : ξ ∈ closure (curveIn γ a b)) (hη : η ∈ closure (curveOut γ a b))
    {μ : ℝ → ℂ} {c d : ℝ} (hμ : IsParamPath μ c d) (hμ₀ : μ c = ξ) (hμ₁ : μ d = η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Icc a b, Metric.infDist (γ t) (pathCarrier μ c d) < ε := by
  obtain ⟨z, hzμ, hzγ⟩ := hγ.exists_mem_inter_pathCarrier_of_joins hξ hη hμ hμ₀ hμ₁
  obtain ⟨t, ht, rfl⟩ := hγ.isParamPath.pathCarrier_eq_image ▸ hzγ
  exact ⟨t, ht, by rwa [Metric.infDist_zero_of_mem hzμ]⟩

/-- `closure (curveIn γ a b)` is compact for every parameterized Jordan curve `γ`. -/
theorem IsParamJordanCurve.isCompact_closure_curveIn (hγ : IsParamJordanCurve γ a b) :
    IsCompact (closure (curveIn γ a b)) := by
  rw [hγ.closure_curveIn_eq_filledHull]; exact hγ.isJordanCurve_pathCarrier.isCompact_filledHull

/-- `closure (curveOut γ a b)` is Bishop-locally compact for every parameterized Jordan curve
`γ`. -/
theorem IsParamJordanCurve.isBishopLocallyCompact_closure_curveOut
    (hγ : IsParamJordanCurve γ a b) :
    IsBishopLocallyCompact (closure (curveOut γ a b)) := by
  rw [curveOut_eq_jordanOutside, hγ.isJordanCurve_pathCarrier.closure_jordanOutside]
  exact isBishopLocallyCompact_of_isClosed
    hγ.isJordanCurve_pathCarrier.isOpen_jordanInside.isClosed_compl

/-- For `z ∈ closure (curveOut γ a b)`, `Metric.infDist z (curveIn γ a b) = Metric.infDist z
(pathCarrier γ a b)`. -/
theorem IsParamJordanCurve.infDist_curveIn_eq_infDist_pathCarrier
    (hγ : IsParamJordanCurve γ a b) {z : ℂ} (hz : z ∈ closure (curveOut γ a b)) :
    Metric.infDist z (curveIn γ a b) = Metric.infDist z (pathCarrier γ a b) := by
  apply le_antisymm
  · rw [← Metric.infDist_closure]
    exact Metric.infDist_le_infDist_of_subset
      (hγ.closure_curveIn_eq_union ▸ subset_union_right) hγ.isParamPath.nonempty_pathCarrier
  · rw [Metric.le_infDist hγ.nonempty_curveIn]
    intro z' hz'
    obtain ⟨w, hw_seg, hwγ⟩ := hγ.exists_mem_inter_pathCarrier_of_joins (subset_closure hz') hz
      (isPolygonalPath_linPath z' z).isParamPath (linPath_zero z' z) (linPath_one z' z)
    obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := (pathCarrier_linPath z' z).trans (segment_eq_image_Icc z' z) ▸
      hw_seg
    refine (Metric.infDist_le_dist_of_mem hwγ).trans ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : z - ((1 - t) • z' + t • z) = (1 - t) • (z - z') := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₁)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- For `z ∈ closure (curveIn γ a b)`, `Metric.infDist z (curveOut γ a b) = Metric.infDist z
(pathCarrier γ a b)`. -/
theorem IsParamJordanCurve.infDist_curveOut_eq_infDist_pathCarrier
    (hγ : IsParamJordanCurve γ a b) {z : ℂ} (hz : z ∈ closure (curveIn γ a b)) :
    Metric.infDist z (curveOut γ a b) = Metric.infDist z (pathCarrier γ a b) := by
  apply le_antisymm
  · rw [← Metric.infDist_closure]
    exact Metric.infDist_le_infDist_of_subset
      (hγ.closure_curveOut_eq_union ▸ subset_union_right) hγ.isParamPath.nonempty_pathCarrier
  · rw [Metric.le_infDist hγ.nonempty_curveOut]
    intro z' hz'
    obtain ⟨w, hw_seg, hwγ⟩ := hγ.exists_mem_inter_pathCarrier_of_joins hz (subset_closure hz')
      (isPolygonalPath_linPath z z').isParamPath (linPath_zero z z') (linPath_one z z')
    obtain ⟨t, ⟨ht₀, ht₁⟩, rfl⟩ := (pathCarrier_linPath z z').trans (segment_eq_image_Icc z z') ▸
      hw_seg
    refine (Metric.infDist_le_dist_of_mem hwγ).trans ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : z - ((1 - t) • z + t • z') = t • (z - z') := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg ht₀]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₁

/-- `curveIn γ a b` equals the metric complement of `closure (curveOut γ a b)`. -/
theorem IsParamJordanCurve.curveIn_eq_metricCompl_closure_curveOut
    (hγ : IsParamJordanCurve γ a b) :
    curveIn γ a b = metricCompl (closure (curveOut γ a b)) := by
  rw [metricCompl_closure, metricCompl_eq_compl_closure, curveIn_eq_jordanInside,
    curveOut_eq_jordanOutside, hγ.isJordanCurve_pathCarrier.closure_jordanOutside, compl_compl]

/-- `curveOut γ a b` equals the metric complement of `closure (curveIn γ a b)`. -/
theorem IsParamJordanCurve.curveOut_eq_metricCompl_closure_curveIn
    (hγ : IsParamJordanCurve γ a b) :
    curveOut γ a b = metricCompl (closure (curveIn γ a b)) := by
  rw [metricCompl_closure, metricCompl_eq_compl_closure,
    hγ.closure_curveIn_eq_filledHull, curveOut_eq_jordanOutside, TauCeti.jordanOutside_def]

/-- For `ζ ∈ closure (curveIn γ a b)`, `Metric.closedBall ζ (Metric.infDist ζ (pathCarrier γ a
b))` is contained in `closure (curveIn γ a b)`. -/
theorem IsParamJordanCurve.closedBall_subset_closure_curveIn
    (hγ : IsParamJordanCurve γ a b) {ζ : ℂ} (hζ : ζ ∈ closure (curveIn γ a b)) :
    Metric.closedBall ζ (Metric.infDist ζ (pathCarrier γ a b)) ⊆ closure (curveIn γ a b) := by
  rcases (Metric.infDist_nonneg (x := ζ) (s := pathCarrier γ a b)).eq_or_lt with hzero | hr
  · rw [← hzero, Metric.closedBall_zero, singleton_subset_iff]; exact hζ
  · have hζM := (mem_metricCompl_iff_infDist_pos hγ.isParamPath.nonempty_pathCarrier).mpr hr
    have hζI : ζ ∈ curveIn γ a b := by
      refine ((mem_union _ _ _).mp (curveIn_union_curveOut γ a b ▸ hζM)).resolve_right
        fun hO ↦ ?_
      have hi : ζ ∈ closure (curveIn γ a b) ∩ curveOut γ a b := ⟨hζ, hO⟩
      rwa [hγ.closure_curveIn_inter_curveOut] at hi
    obtain ⟨hballM, hballInd⟩ := hγ.ball_subset_metricCompl_and_index_eq hζM
    rw [← closure_ball ζ hr.ne']
    exact closure_mono fun w hw ↦ ⟨hballM hw, (hballInd w hw).trans (curveIn_def γ a b ▸ hζI).2⟩

/-- For `ζ ∈ closure (curveOut γ a b)`, `Metric.closedBall ζ (Metric.infDist ζ (pathCarrier γ a
b))` is contained in `closure (curveOut γ a b)`. -/
theorem IsParamJordanCurve.closedBall_subset_closure_curveOut
    (hγ : IsParamJordanCurve γ a b) {ζ : ℂ} (hζ : ζ ∈ closure (curveOut γ a b)) :
    Metric.closedBall ζ (Metric.infDist ζ (pathCarrier γ a b)) ⊆ closure (curveOut γ a b) := by
  rcases (Metric.infDist_nonneg (x := ζ) (s := pathCarrier γ a b)).eq_or_lt with hzero | hr
  · rw [← hzero, Metric.closedBall_zero, singleton_subset_iff]; exact hζ
  · have hζM := (mem_metricCompl_iff_infDist_pos hγ.isParamPath.nonempty_pathCarrier).mpr hr
    have hζO : ζ ∈ curveOut γ a b := by
      refine ((mem_union _ _ _).mp (curveIn_union_curveOut γ a b ▸ hζM)).resolve_left
        fun hI ↦ ?_
      have hi : ζ ∈ curveIn γ a b ∩ closure (curveOut γ a b) := ⟨hI, hζ⟩
      rwa [hγ.curveIn_inter_closure_curveOut] at hi
    obtain ⟨hballM, hballInd⟩ := hγ.ball_subset_metricCompl_and_index_eq hζM
    rw [← closure_ball ζ hr.ne']
    exact closure_mono fun w hw ↦ ⟨hballM hw, (hballInd w hw).trans (curveOut_def γ a b ▸ hζO).2⟩

/-- If `γ` is a parameterized Jordan curve and `ζ ∈ curveIn γ a b` with
`r = Metric.infDist ζ (pathCarrier γ a b)`, then for each `ε > 0` there exists
`z ∈ closure (curveIn γ a b)` with `‖z - ζ‖ = r` and
`Metric.infDist z (pathCarrier γ a b) < ε`. -/
theorem IsParamJordanCurve.exists_mem_closure_curveIn_norm_sub_eq_and_infDist_lt
    (hγ : IsParamJordanCurve γ a b) {ζ : ℂ} (hζ : ζ ∈ curveIn γ a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ closure (curveIn γ a b),
      ‖z - ζ‖ = Metric.infDist ζ (pathCarrier γ a b) ∧
        Metric.infDist z (pathCarrier γ a b) < ε := by
  set r := Metric.infDist ζ (pathCarrier γ a b)
  have hr_pos : 0 < r :=
    (mem_metricCompl_iff_infDist_pos hγ.isParamPath.nonempty_pathCarrier).mp
      (curveIn_def γ a b ▸ hζ).1
  obtain ⟨w, hw_car, hw_lt⟩ :=
    (Metric.infDist_lt_iff hγ.isParamPath.nonempty_pathCarrier).mp (lt_add_of_pos_right r hε)
  have hr_le : r ≤ ‖w - ζ‖ := by
    have hd := Metric.infDist_le_dist_of_mem (x := ζ) hw_car
    rwa [dist_comm, dist_eq_norm] at hd
  have hw_pos : 0 < ‖w - ζ‖ := hr_pos.trans_le hr_le
  set α : ℝ := r / ‖w - ζ‖
  set z : ℂ := (1 - α) • ζ + α • w
  have hz_sub : z - ζ = α • (w - ζ) := by
    simp only [z, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hz_norm : ‖z - ζ‖ = r := by
    rw [hz_sub, norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hw_pos.le),
      div_mul_cancel₀ _ hw_pos.ne']
  have hz_cl : z ∈ closure (curveIn γ a b) :=
    hγ.closedBall_subset_closure_curveIn (subset_closure hζ)
      (by rw [Metric.mem_closedBall, dist_eq_norm, hz_norm])
  have hz_w : ‖z - w‖ = ‖w - ζ‖ - r := by
    have hzw_sub : z - w = (1 - α) • (ζ - w) := by
      simp only [z, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hzw_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hw_pos).mpr hr_le)),
      norm_sub_rev ζ w, sub_mul, one_mul, div_mul_cancel₀ _ hw_pos.ne']
  refine ⟨z, hz_cl, hz_norm, lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hw_car) ?_⟩
  rw [dist_eq_norm, hz_w]; rw [dist_comm, dist_eq_norm] at hw_lt; linarith

end SeparationAndDistance

end Papers.arxiv_2502_09784

end

end
