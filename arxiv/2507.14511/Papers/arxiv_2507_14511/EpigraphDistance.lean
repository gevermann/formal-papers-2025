module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
   formalization) from: Marijan Marković, "A condition equivalent to the Hölder
   continuity of harmonic functions on unbounded Lipschitz domains",
   arXiv:2507.14511 (v1, 2025-07-19), https://arxiv.org/abs/2507.14511v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2507_14511/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2507_14511.Epigraph

import PaperLib.Analysis.Harmonic.GradientDistance

/-!
# Epigraph Topology, Vertical Boundary-Distance Bound, and Segment Geometry

This module establishes the topological and boundary-distance geometry of strict epigraph domains
$E_\Psi = \{x = (x', x_N) \in \mathbb{R}^{n+1} : x' \in \mathbb{R}^n,\, x_N > \Psi(x')\}$ from
Markovi\'c (`arXiv:2507.14511v1`): openness, path connectedness, connectedness, closure and
frontier characterizations, Lemma 2.3's vertical shift boundary-distance lower bound, and the
Part III horizontal-segment boundary-distance geometry (including the $N = 3, L = 10$
counterexample and repaired shift threshold $(1 + 2L)\|x - y\| \le \min\{\lambda, \lambda'\}$).

## Main declarations

* `Papers.arxiv_2507_14511.isOpen_strictEpigraph`,
  `Papers.arxiv_2507_14511.isPathConnected_strictEpigraph`,
  `Papers.arxiv_2507_14511.isConnected_strictEpigraph`,
  `Papers.arxiv_2507_14511.isClosed_closedEpigraph`,
  `Papers.arxiv_2507_14511.closure_strictEpigraph_eq_closedEpigraph`,
  `Papers.arxiv_2507_14511.frontier_strictEpigraph_eq_epigraphGraph`,
  `Papers.arxiv_2507_14511.frontier_strictEpigraph_nonempty`,
  `Papers.arxiv_2507_14511.dense_strictEpigraph_in_closedEpigraph`,
  `Papers.arxiv_2507_14511.infDist_frontier_strictEpigraph_pos`,
  `Papers.arxiv_2507_14511.infDist_frontier_strictEpigraph_le_sub`,
  `Papers.arxiv_2507_14511.epigraphPoint_sub_ball_mem_strictEpigraph`: openness, path
  connectedness, connectedness, closure/frontier characterization, boundary distance bounds, and
  vertical ball containment for continuous $\Psi$.
* `Papers.arxiv_2507_14511.cos_arctan_mul_le_infDist_frontier_verticalShift`,
  `Papers.arxiv_2507_14511.tendsto_infDist_frontier_verticalShift_atTop`: quantitative lower
  bound $\mathrm{dist}(x_\lambda, \partial E_\Psi) \ge (\mathrm{dist}(x, \partial E_\Psi) +
  \lambda)\cos(\arctan L)$ and asymptotic divergence as $\lambda \to \infty$ for $L$-Lipschitz
  $\Psi$.
* `Papers.arxiv_2507_14511.segment_verticalShift_subset_strictEpigraph`,
  `Papers.arxiv_2507_14511.norm_sub_le_infDist_frontier_on_segment_of_two_mul`,
  `Papers.arxiv_2507_14511.exists_verticalShift_pair_for_segment`,
  `Papers.arxiv_2507_14511.exists_segment_verticalShift_infDist_frontier_lt_norm_sub`: repaired
  horizontal-segment containment and boundary-distance lower bounds, shift-pair construction, and
  $3$-dimensional counterexample for the un-repaired bound.

## Source correspondence

Corresponds to `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`):

* Section 2 preliminaries: `Papers.arxiv_2507_14511.isOpen_strictEpigraph`,
  `Papers.arxiv_2507_14511.isConnected_strictEpigraph`,
  `Papers.arxiv_2507_14511.closure_strictEpigraph_eq_closedEpigraph`,
  `Papers.arxiv_2507_14511.frontier_strictEpigraph_eq_epigraphGraph`, and vertical ball lemmas.
* Section 2, Lemma 2.3:
  `Papers.arxiv_2507_14511.cos_arctan_mul_le_infDist_frontier_verticalShift` and
  `Papers.arxiv_2507_14511.tendsto_infDist_frontier_verticalShift_atTop`.
* Section 2, Proof of Theorem 1.1, Part III (repaired segment geometry):
  `Papers.arxiv_2507_14511.segment_verticalShift_subset_strictEpigraph`,
  `Papers.arxiv_2507_14511.norm_sub_le_infDist_frontier_on_segment_of_two_mul`,
  `Papers.arxiv_2507_14511.exists_verticalShift_pair_for_segment`, and
  `Papers.arxiv_2507_14511.exists_segment_verticalShift_infDist_frontier_lt_norm_sub`.

## Formalization Notes

In `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`, Section 2, Proof of Theorem 1.1, Part III),
under $\min\{\lambda, \lambda'\} = (1 + L)|x - y|$ and $x_N + \lambda = y_N + \lambda'$, it is
claimed that $d(z, \partial E_\Psi) \ge |x - y|$ for every $z \in [x_\lambda, y_{\lambda'}]$.
This lower bound does not hold in general when $N \ge 3$ and $L$ is large (witnessed in
`Papers.arxiv_2507_14511.exists_segment_verticalShift_infDist_frontier_lt_norm_sub` for $N = 3$
and $L = 10$). Under the original hypothesis $(1 + L)\|x - y\| \le \min\{\lambda, \lambda'\}$,
the segment still lies in $E_\Psi$ with $\frac{1}{2}\|x - y\| \le d(z, \partial E_\Psi)$
(`Papers.arxiv_2507_14511.segment_verticalShift_subset_strictEpigraph`), while strengthening
the offset to $(1 + 2L)\|x - y\| \le \min\{\lambda, \lambda'\}$ recovers
$\|x - y\| \le d(z, \partial E_\Psi)$
(`Papers.arxiv_2507_14511.norm_sub_le_infDist_frontier_on_segment_of_two_mul`).
-/

public section

namespace Papers.arxiv_2507_14511

open Filter Metric Real Set TopologicalSpace InnerProductSpace
open scoped Convex NNReal RealInnerProductSpace Topology

/-! ### 1. Epigraph Topology and Boundary-Distance Balls -/

section EpigraphTopology

/-- The strict epigraph of a continuous function is open. -/
theorem isOpen_strictEpigraph {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ) :
    IsOpen (strictEpigraph Ψ) := by
  rw [strictEpigraph_def]
  exact isOpen_lt (hΨ.comp (epigraphProj n).continuous) (epigraphLast n).continuous

/-- The strict epigraph of a continuous function is path-connected. -/
theorem isPathConnected_strictEpigraph {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ : Continuous Ψ) : IsPathConnected (strictEpigraph Ψ) := by
  rw [isPathConnected_iff]
  refine ⟨strictEpigraph_nonempty Ψ, fun x hx y hy ↦ ?_⟩
  let x' := epigraphProj n x
  let y' := epigraphProj n y
  let dx := epigraphLast n x - Ψ x'
  let dy := epigraphLast n y - Ψ y'
  have hdx : 0 < dx := sub_pos.mpr ((mem_strictEpigraph_iff Ψ x).mp hx)
  have hdy : 0 < dy := sub_pos.mpr ((mem_strictEpigraph_iff Ψ y).mp hy)
  let γFun : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦
    epigraphPoint n ((1 - t) • x' + t • y')
      (Ψ ((1 - t) • x' + t • y') + (1 - t) * dx + t * dy)
  have hcont : Continuous γFun := by
    refine (continuous_epigraphPoint n).comp (Continuous.prodMk ?_ ?_)
    · exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    · refine ((hΨ.comp (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).add ?_).add ?_
      · exact (continuous_const.sub continuous_id).mul continuous_const
      · exact continuous_id.mul continuous_const
  refine ⟨⟨⟨fun t : unitInterval ↦ γFun t, hcont.comp continuous_subtype_val⟩, ?_, ?_⟩, ?_⟩
  · simp [γFun, dx, x']
  · simp [γFun, dy, y']
  · intro t
    simp only [Path.coe_mk_mk, γFun, mem_strictEpigraph_iff, epigraphProj_epigraphPoint,
      epigraphLast_epigraphPoint]
    rcases (t.2.1).eq_or_lt with ht0 | ht0
    · rw [← ht0]
      linarith
    · have h1 : 0 ≤ (1 - (t : ℝ)) * dx := mul_nonneg (sub_nonneg.mpr t.2.2) hdx.le
      have h2 : 0 < (t : ℝ) * dy := mul_pos ht0 hdy
      linarith

/-- The strict epigraph of a continuous function is connected. -/
theorem isConnected_strictEpigraph {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ : Continuous Ψ) : IsConnected (strictEpigraph Ψ) :=
  (isPathConnected_strictEpigraph hΨ).isConnected

/-- The closed epigraph of a continuous function is closed. -/
theorem isClosed_closedEpigraph {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ) :
    IsClosed (closedEpigraph Ψ) := by
  rw [closedEpigraph_def]
  exact isClosed_le (hΨ.comp (epigraphProj n).continuous) (epigraphLast n).continuous

/-- The closure of `strictEpigraph Ψ` equals `closedEpigraph Ψ` when `Ψ` is continuous. -/
theorem closure_strictEpigraph_eq_closedEpigraph {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ : Continuous Ψ) : closure (strictEpigraph Ψ) = closedEpigraph Ψ := by
  refine Subset.antisymm
    (closure_minimal (strictEpigraph_subset_closedEpigraph Ψ) (isClosed_closedEpigraph hΨ))
    fun x hx ↦ ?_
  have hlim : Tendsto (fun t : ℝ ↦ verticalShift n x t) (𝓝[>] 0) (𝓝 x) := by
    have hcont : Continuous (fun t : ℝ ↦ verticalShift n x t) :=
      (continuous_verticalShift n).comp (continuous_const.prodMk continuous_id)
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [verticalShift_zero] at h0
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [mem_strictEpigraph_iff, epigraphProj_verticalShift, epigraphLast_verticalShift]
  exact lt_add_of_le_of_pos ((mem_closedEpigraph_iff Ψ x).mp hx) ht

/-- The frontier of `strictEpigraph Ψ` equals `epigraphGraph Ψ` when `Ψ` is continuous. -/
theorem frontier_strictEpigraph_eq_epigraphGraph {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ : Continuous Ψ) : frontier (strictEpigraph Ψ) = epigraphGraph Ψ := by
  rw [(isOpen_strictEpigraph hΨ).frontier_eq, closure_strictEpigraph_eq_closedEpigraph hΨ]
  ext x
  simp only [Set.mem_sdiff, mem_closedEpigraph_iff, mem_strictEpigraph_iff, mem_epigraphGraph_iff,
    not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- The frontier of `strictEpigraph Ψ` is nonempty when `Ψ` is continuous. -/
theorem frontier_strictEpigraph_nonempty {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ : Continuous Ψ) : (frontier (strictEpigraph Ψ)).Nonempty := by
  rw [frontier_strictEpigraph_eq_epigraphGraph hΨ]
  exact epigraphGraph_nonempty Ψ

/-- `strictEpigraph Ψ` is dense in `closedEpigraph Ψ`: it is contained in `closedEpigraph Ψ`
and its closure equals `closedEpigraph Ψ`. -/
theorem dense_strictEpigraph_in_closedEpigraph {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ : Continuous Ψ) :
    strictEpigraph Ψ ⊆ closedEpigraph Ψ ∧ closedEpigraph Ψ = closure (strictEpigraph Ψ) :=
  ⟨strictEpigraph_subset_closedEpigraph Ψ, (closure_strictEpigraph_eq_closedEpigraph hΨ).symm⟩

/-- `strictEpigraph Ψ` is dense as a subset of the subspace `closedEpigraph Ψ`. -/
theorem dense_strictEpigraph_subtype_closedEpigraph {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ : Continuous Ψ) :
    Dense ((Subtype.val : closedEpigraph Ψ → EuclideanSpace ℝ (Fin (n + 1))) ⁻¹'
      strictEpigraph Ψ) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨⟨x, hx⟩, hxU⟩
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  have hxcl : x ∈ closure (strictEpigraph Ψ) :=
    (closure_strictEpigraph_eq_closedEpigraph hΨ).symm ▸ hx
  obtain ⟨y, hyV, hyE⟩ := mem_closure_iff.mp hxcl V hV hxU
  exact ⟨⟨y, strictEpigraph_subset_closedEpigraph Ψ hyE⟩, hyV, hyE⟩

/-- Distance to the frontier of `strictEpigraph Ψ` is strictly positive on `strictEpigraph Ψ`. -/
theorem infDist_frontier_strictEpigraph_pos {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ : Continuous Ψ) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    0 < Metric.infDist x (frontier (strictEpigraph Ψ)) :=
  Metric.infDist_frontier_pos_of_isOpen (isOpen_strictEpigraph hΨ)
    (frontier_strictEpigraph_nonempty hΨ) hx

/-- The open ball around `x ∈ strictEpigraph Ψ` of radius `Metric.infDist x (frontier ...)` is
contained in `strictEpigraph Ψ`. -/
theorem ball_infDist_frontier_strictEpigraph_subset {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ : Continuous Ψ) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    Metric.ball x (Metric.infDist x (frontier (strictEpigraph Ψ))) ⊆ strictEpigraph Ψ :=
  Metric.ball_infDist_frontier_subset_of_isOpen (isOpen_strictEpigraph hΨ) hx

/-- Distance from `x ∈ strictEpigraph Ψ` to `frontier (strictEpigraph Ψ)` is at most the
vertical gap `epigraphLast n x - Ψ (epigraphProj n x)`. -/
theorem infDist_frontier_strictEpigraph_le_sub {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ : Continuous Ψ) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    Metric.infDist x (frontier (strictEpigraph Ψ)) ≤
      epigraphLast n x - Ψ (epigraphProj n x) := by
  let p := epigraphPoint n (epigraphProj n x) (Ψ (epigraphProj n x))
  have hp : p ∈ frontier (strictEpigraph Ψ) := by
    rw [frontier_strictEpigraph_eq_epigraphGraph hΨ]
    simp [p]
  have hle : Metric.infDist x (frontier (strictEpigraph Ψ)) ≤ dist x p :=
    Metric.infDist_le_dist_of_mem hp
  have hdist : dist x p = epigraphLast n x - Ψ (epigraphProj n x) := by
    have hdiff : p = verticalShift n x (Ψ (epigraphProj n x) - epigraphLast n x) := by
      apply epigraph_ext <;> simp [p]
    rw [dist_comm, hdiff, dist_verticalShift_self, abs_sub_comm,
      abs_of_pos (sub_pos.mpr ((mem_strictEpigraph_iff Ψ x).mp hx))]
  exact hle.trans_eq hdist

/-- Vertical point `epigraphPoint n (epigraphProj n x) s` lies in `Metric.ball x R` whenever
`|s - epigraphLast n x| < R`. -/
theorem epigraphPoint_mem_ball_of_abs_sub_lt {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    {R s : ℝ} (hs : |s - epigraphLast n x| < R) :
    epigraphPoint n (epigraphProj n x) s ∈ Metric.ball x R := by
  have hdiff : epigraphPoint n (epigraphProj n x) s = verticalShift n x (s - epigraphLast n x) := by
    apply epigraph_ext <;> simp
  rwa [Metric.mem_ball, hdiff, dist_verticalShift_self]

/-- Vertical point `epigraphPoint n (epigraphProj n x) s` lies in `Metric.ball x R` whenever
`s ∈ Set.Ioo (epigraphLast n x - R) (epigraphLast n x + R)`. -/
theorem epigraphPoint_mem_ball_of_mem_Ioo {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    {R s : ℝ} (hs : s ∈ Set.Ioo (epigraphLast n x - R) (epigraphLast n x + R)) :
    epigraphPoint n (epigraphProj n x) s ∈ Metric.ball x R :=
  epigraphPoint_mem_ball_of_abs_sub_lt (abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)

/-- For `x ∈ strictEpigraph Ψ` and `R = Metric.infDist x (frontier (strictEpigraph Ψ))`, every
vertical point with height in `(epigraphLast n x - R, epigraphLast n x + R)` lies in the
boundary-distance ball around `x`, hence in `strictEpigraph Ψ`. -/
theorem epigraphPoint_sub_ball_mem_strictEpigraph {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΨ : Continuous Ψ) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ)
    {s : ℝ}
    (hs : s ∈ Set.Ioo
      (epigraphLast n x - Metric.infDist x (frontier (strictEpigraph Ψ)))
      (epigraphLast n x + Metric.infDist x (frontier (strictEpigraph Ψ)))) :
    epigraphPoint n (epigraphProj n x) s ∈ strictEpigraph Ψ :=
  ball_infDist_frontier_strictEpigraph_subset hΨ hx (epigraphPoint_mem_ball_of_mem_Ioo hs)

/-- For `x ∈ strictEpigraph Ψ`, every vertical point with `|s - epigraphLast n x|` less than
`Metric.infDist x (frontier (strictEpigraph Ψ))` lies in `strictEpigraph Ψ`. -/
theorem epigraphPoint_mem_strictEpigraph_of_abs_sub_lt {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) {s : ℝ}
    (hs : |s - epigraphLast n x| < Metric.infDist x (frontier (strictEpigraph Ψ))) :
    epigraphPoint n (epigraphProj n x) s ∈ strictEpigraph Ψ :=
  ball_infDist_frontier_strictEpigraph_subset hΨ hx (epigraphPoint_mem_ball_of_abs_sub_lt hs)

end EpigraphTopology

/-! ### 2. Vertical Boundary-Distance Lower Bound (Lemma 2.3) -/

section DistanceFromGraph

private theorem cos_arctan_mul_gap_add_le_infDist_frontier_verticalShift {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ closedEpigraph Ψ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (epigraphLast n x - Ψ (epigraphProj n x) + lam) * Real.cos (Real.arctan (L : ℝ)) ≤
      Metric.infDist (verticalShift n x lam) (frontier (strictEpigraph Ψ)) := by
  refine (Metric.le_infDist (frontier_strictEpigraph_nonempty hΨ.continuous)).2 fun P hP ↦ ?_
  rw [frontier_strictEpigraph_eq_epigraphGraph hΨ.continuous, mem_epigraphGraph_iff] at hP
  let s := epigraphLast n x - Ψ (epigraphProj n x)
  have hs0 : 0 ≤ s := sub_nonneg.mpr ((mem_closedEpigraph_iff Ψ x).mp hx)
  have hslam : 0 ≤ s + lam := add_nonneg hs0 hlam
  let r := dist (epigraphProj n x) (epigraphProj n P)
  have hr0 : 0 ≤ r := dist_nonneg
  have hlip : Ψ (epigraphProj n P) - Ψ (epigraphProj n x) ≤ (L : ℝ) * r := by
    have h1 := hΨ.dist_le_mul (epigraphProj n x) (epigraphProj n P)
    rw [Real.dist_eq, abs_sub_comm] at h1
    exact (le_abs_self _).trans h1
  have hvert :
      s + lam - (L : ℝ) * r ≤ epigraphLast n (verticalShift n x lam) - epigraphLast n P := by
    rw [epigraphLast_verticalShift, hP]
    dsimp [s]
    linarith
  have hdist_sq :
      dist (verticalShift n x lam) P ^ 2 =
        r ^ 2 + (epigraphLast n (verticalShift n x lam) - epigraphLast n P) ^ 2 := by
    rw [dist_sq_eq_dist_sq_epigraphProj_add_sq, epigraphProj_verticalShift]
  have hsq :
      (s + lam) ^ 2 ≤ (1 + (L : ℝ) ^ 2) * dist (verticalShift n x lam) P ^ 2 := by
    rw [hdist_sq]
    by_cases hpos : 0 ≤ s + lam - (L : ℝ) * r
    · have h1 : (s + lam - (L : ℝ) * r) ^ 2 ≤
          (epigraphLast n (verticalShift n x lam) - epigraphLast n P) ^ 2 :=
        sq_le_sq₀ hpos (hpos.trans hvert) |>.mpr hvert
      have hcs : (s + lam) ^ 2 ≤ (1 + (L : ℝ) ^ 2) * (r ^ 2 + (s + lam - (L : ℝ) * r) ^ 2) := by
        nlinarith [sq_nonneg ((1 + (L : ℝ) ^ 2) * r - (L : ℝ) * (s + lam))]
      exact hcs.trans (by gcongr)
    · have hlt : s + lam < (L : ℝ) * r := by linarith
      have h1 : (s + lam) ^ 2 ≤ ((L : ℝ) * r) ^ 2 := sq_le_sq₀ hslam (by positivity) |>.mpr hlt.le
      have h2 : ((L : ℝ) * r) ^ 2 ≤ (1 + (L : ℝ) ^ 2) * r ^ 2 := by
        nlinarith [sq_nonneg r]
      have h3 : r ^ 2 ≤ r ^ 2 + (epigraphLast n (verticalShift n x lam) - epigraphLast n P) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  have hsqrt_pos : 0 < √(1 + (L : ℝ) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : (s + lam) / √(1 + (L : ℝ) ^ 2) ≤ dist (verticalShift n x lam) P := by
    rw [div_le_iff₀ hsqrt_pos, ← sq_le_sq₀ hslam (mul_nonneg dist_nonneg hsqrt_pos.le), mul_pow,
      Real.sq_sqrt (by positivity), mul_comm]
    exact hsq
  simpa [s, Real.cos_arctan, div_eq_mul_inv] using hdiv

/-- **Vertical boundary-distance lower bound (Lemma 2.3)**: for an $L$-Lipschitz function $\Psi$,
$x \in E_\Psi$, and $\lambda \ge 0$, translating vertically to $x_\lambda = x + \lambda\mathbf{e}_N$
increases the boundary distance by at least
$$\mathrm{dist}(x_\lambda, \partial E_\Psi) \ge
  \mathrm{dist}(x, \partial E_\Psi) \cos(\arctan L) + \lambda \cos(\arctan L).$$ -/
theorem cos_arctan_mul_le_infDist_frontier_verticalShift {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Metric.infDist x (frontier (strictEpigraph Ψ)) * Real.cos (Real.arctan (L : ℝ)) +
        lam * Real.cos (Real.arctan (L : ℝ)) ≤
      Metric.infDist (verticalShift n x lam) (frontier (strictEpigraph Ψ)) := by
  have hgap := infDist_frontier_strictEpigraph_le_sub hΨ.continuous hx
  have hcos : 0 ≤ Real.cos (Real.arctan (L : ℝ)) := (Real.cos_arctan_pos _).le
  have h1 :
      Metric.infDist x (frontier (strictEpigraph Ψ)) * Real.cos (Real.arctan (L : ℝ)) +
          lam * Real.cos (Real.arctan (L : ℝ)) ≤
        (epigraphLast n x - Ψ (epigraphProj n x) + lam) * Real.cos (Real.arctan (L : ℝ)) := by
    rw [← add_mul]
    gcongr
  exact h1.trans (cos_arctan_mul_gap_add_le_infDist_frontier_verticalShift hΨ
    (strictEpigraph_subset_closedEpigraph Ψ hx) hlam)

/-- As $\lambda \to \infty$, the boundary distance of $x_\lambda = x + \lambda\mathbf{e}_N$
tends to $\infty$ for every $x \in E_\Psi$ when $\Psi$ is Lipschitz. -/
theorem tendsto_infDist_frontier_verticalShift_atTop {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) :
    Filter.Tendsto
      (fun lam : ℝ ↦ Metric.infDist (verticalShift n x lam) (frontier (strictEpigraph Ψ)))
      Filter.atTop Filter.atTop := by
  have hcos : 0 < Real.cos (Real.arctan (L : ℝ)) := Real.cos_arctan_pos _
  have hmul : Filter.Tendsto (fun lam : ℝ ↦ lam * Real.cos (Real.arctan (L : ℝ)))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_mul_const hcos
  refine Filter.tendsto_atTop_mono' _ ?_ hmul
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with lam hlam
  have hle := cos_arctan_mul_le_infDist_frontier_verticalShift hΨ hx hlam
  have hnonneg : 0 ≤ Metric.infDist x (frontier (strictEpigraph Ψ)) *
      Real.cos (Real.arctan (L : ℝ)) :=
    mul_nonneg Metric.infDist_nonneg hcos.le
  linarith

end DistanceFromGraph

/-! ### 3. Horizontal-Segment Boundary-Distance Geometry (Part III) -/

section SegmentGeometry

private theorem segment_verticalShift_mem_strictEpigraph_and_gap {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) (hy : y ∈ strictEpigraph Ψ)
    {lam lam' : ℝ} (heq : epigraphLast n x + lam = epigraphLast n y + lam')
    {c : ℝ} (hc : 0 ≤ c) (hoff : (c + (L : ℝ) / 2) * ‖x - y‖ ≤ min lam lam')
    {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ segment ℝ (verticalShift n x lam) (verticalShift n y lam')) :
    z ∈ strictEpigraph Ψ ∧ c * ‖x - y‖ ≤ epigraphLast n z - Ψ (epigraphProj n z) := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  have hlast : epigraphLast n (a • verticalShift n x lam + b • verticalShift n y lam') =
      epigraphLast n x + lam := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      epigraphLast_verticalShift, epigraphLast_verticalShift, ← heq]
    calc
      a * (epigraphLast n x + lam) + b * (epigraphLast n x + lam)
          = (a + b) * (epigraphLast n x + lam) := by ring
      _ = epigraphLast n x + lam := by rw [hab, one_mul]
  have hproj : epigraphProj n (a • verticalShift n x lam + b • verticalShift n y lam') =
      a • epigraphProj n x + b • epigraphProj n y := by
    simp [map_add, map_smul]
  have hab_le : a ≤ 1 / 2 ∨ b ≤ 1 / 2 := by
    by_contra h
    push Not at h
    linarith
  have hgap : c * ‖x - y‖ <
      epigraphLast n (a • verticalShift n x lam + b • verticalShift n y lam') -
        Ψ (epigraphProj n (a • verticalShift n x lam + b • verticalShift n y lam')) := by
    rw [hlast, hproj]
    rcases hab_le with ha_half | hb_half
    · have hdist_y : dist (epigraphProj n y) (a • epigraphProj n x + b • epigraphProj n y) ≤
          (1 / 2 : ℝ) * ‖x - y‖ := by
        have hdiff : epigraphProj n y - (a • epigraphProj n x + b • epigraphProj n y) =
            a • (epigraphProj n y - epigraphProj n x) := by
          have hb1 : b = 1 - a := by linarith
          rw [hb1]
          module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ha]
        calc
          a * ‖epigraphProj n y - epigraphProj n x‖
              ≤ (1 / 2 : ℝ) * ‖epigraphProj n y - epigraphProj n x‖ :=
            mul_le_mul_of_nonneg_right ha_half (norm_nonneg _)
          _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
            gcongr
            rw [← dist_eq_norm, dist_comm, ← dist_eq_norm]
            exact dist_epigraphProj_le n x y
      have hlip_y : Ψ (a • epigraphProj n x + b • epigraphProj n y) - Ψ (epigraphProj n y) ≤
          (L : ℝ) * ((1 / 2 : ℝ) * ‖x - y‖) := by
        have h1 := hΨ.dist_le_mul (a • epigraphProj n x + b • epigraphProj n y) (epigraphProj n y)
        rw [Real.dist_eq, dist_comm] at h1
        exact (le_abs_self _).trans
          (h1.trans (mul_le_mul_of_nonneg_left hdist_y L.coe_nonneg))
      have hlam' : (c + (L : ℝ) / 2) * ‖x - y‖ ≤ lam' := hoff.trans (min_le_right lam lam')
      have hy_gap : 0 < epigraphLast n y - Ψ (epigraphProj n y) :=
        sub_pos.mpr ((mem_strictEpigraph_iff Ψ y).mp hy)
      rw [heq]
      linarith
    · have hdist_x : dist (epigraphProj n x) (a • epigraphProj n x + b • epigraphProj n y) ≤
          (1 / 2 : ℝ) * ‖x - y‖ := by
        have hdiff : epigraphProj n x - (a • epigraphProj n x + b • epigraphProj n y) =
            b • (epigraphProj n x - epigraphProj n y) := by
          have ha1 : a = 1 - b := by linarith
          rw [ha1]
          module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hb]
        calc
          b * ‖epigraphProj n x - epigraphProj n y‖
              ≤ (1 / 2 : ℝ) * ‖epigraphProj n x - epigraphProj n y‖ :=
            mul_le_mul_of_nonneg_right hb_half (norm_nonneg _)
          _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
            gcongr
            rw [← dist_eq_norm, ← dist_eq_norm]
            exact dist_epigraphProj_le n x y
      have hlip_x : Ψ (a • epigraphProj n x + b • epigraphProj n y) - Ψ (epigraphProj n x) ≤
          (L : ℝ) * ((1 / 2 : ℝ) * ‖x - y‖) := by
        have h1 := hΨ.dist_le_mul (a • epigraphProj n x + b • epigraphProj n y) (epigraphProj n x)
        rw [Real.dist_eq, dist_comm] at h1
        exact (le_abs_self _).trans
          (h1.trans (mul_le_mul_of_nonneg_left hdist_x L.coe_nonneg))
      have hlam_le : (c + (L : ℝ) / 2) * ‖x - y‖ ≤ lam := hoff.trans (min_le_left lam lam')
      have hx_gap : 0 < epigraphLast n x - Ψ (epigraphProj n x) :=
        sub_pos.mpr ((mem_strictEpigraph_iff Ψ x).mp hx)
      linarith
  have hmem : a • verticalShift n x lam + b • verticalShift n y lam' ∈ strictEpigraph Ψ := by
    rw [mem_strictEpigraph_iff, ← sub_pos]
    exact lt_of_le_of_lt (mul_nonneg hc (norm_nonneg _)) hgap
  exact ⟨hmem, hgap.le⟩

/-- **Horizontal segment containment and lower bound (Part III, original shift threshold)**: if
$\Psi$ is $L$-Lipschitz, $x, y \in E_\Psi$, and $\lambda, \lambda'$ equalize the last coordinates
($x_N + \lambda = y_N + \lambda'$) with $(1 + L)\|x - y\| \le \min\{\lambda, \lambda'\}$, then
every $z \in [x_\lambda, y_{\lambda'}]$ lies in $E_\Psi$ and satisfies
$$\frac{1}{2}\|x - y\| \le \mathrm{dist}(z, \partial E_\Psi).$$ -/
theorem segment_verticalShift_subset_strictEpigraph {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ)
    (hy : y ∈ strictEpigraph Ψ) {lam lam' : ℝ}
    (heq : epigraphLast n x + lam = epigraphLast n y + lam')
    (hoff : (1 + (L : ℝ)) * ‖x - y‖ ≤ min lam lam')
    {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ segment ℝ (verticalShift n x lam) (verticalShift n y lam')) :
    z ∈ strictEpigraph Ψ ∧
      (1 / 2 : ℝ) * ‖x - y‖ ≤ Metric.infDist z (frontier (strictEpigraph Ψ)) := by
  have hoff' : ((1 + (L : ℝ) / 2) + (L : ℝ) / 2) * ‖x - y‖ ≤ min lam lam' := by
    simpa [add_assoc, add_halves] using hoff
  obtain ⟨hzE, hgap⟩ := segment_verticalShift_mem_strictEpigraph_and_gap hΨ hx hy heq
    (by positivity) hoff' hz
  have hdist0 := cos_arctan_mul_gap_add_le_infDist_frontier_verticalShift hΨ
    (strictEpigraph_subset_closedEpigraph Ψ hzE) le_rfl
  rw [add_zero, verticalShift_zero] at hdist0
  have hcos_pos : 0 < Real.cos (Real.arctan (L : ℝ)) := Real.cos_arctan_pos _
  have hhalf : (1 / 2 : ℝ) ≤ (1 + (L : ℝ) / 2) * Real.cos (Real.arctan (L : ℝ)) := by
    rw [Real.cos_arctan, mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsq : 1 + (L : ℝ) ^ 2 ≤ (2 + (L : ℝ)) ^ 2 := by
      nlinarith [L.coe_nonneg]
    calc
      (1 / 2 : ℝ) * √(1 + (L : ℝ) ^ 2)
          ≤ (1 / 2 : ℝ) * (2 + (L : ℝ)) := by
            gcongr
            exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      _ = 1 + (L : ℝ) / 2 := by ring
  refine ⟨hzE, ?_⟩
  calc
    (1 / 2 : ℝ) * ‖x - y‖
        ≤ ((1 + (L : ℝ) / 2) * Real.cos (Real.arctan (L : ℝ))) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
    _ = ((1 + (L : ℝ) / 2) * ‖x - y‖) * Real.cos (Real.arctan (L : ℝ)) := by ring
    _ ≤ (epigraphLast n z - Ψ (epigraphProj n z)) * Real.cos (Real.arctan (L : ℝ)) :=
          mul_le_mul_of_nonneg_right hgap hcos_pos.le
    _ ≤ Metric.infDist z (frontier (strictEpigraph Ψ)) := hdist0

/-- **Horizontal segment distance lower bound (Part III, repaired threshold)**: under the
strengthened displacement hypothesis $(1 + 2L)\|x - y\| \le \min\{\lambda, \lambda'\}$, every
point $z \in [x_\lambda, y_{\lambda'}]$ satisfies $z \in E_\Psi$ and
$$\|x - y\| \le \mathrm{dist}(z, \partial E_\Psi).$$ -/
theorem norm_sub_le_infDist_frontier_on_segment_of_two_mul {n : ℕ} {L : ℝ≥0}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : LipschitzWith L Ψ)
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ)
    (hy : y ∈ strictEpigraph Ψ) {lam lam' : ℝ}
    (heq : epigraphLast n x + lam = epigraphLast n y + lam')
    (hoff : (1 + 2 * (L : ℝ)) * ‖x - y‖ ≤ min lam lam')
    {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∈ segment ℝ (verticalShift n x lam) (verticalShift n y lam')) :
    z ∈ strictEpigraph Ψ ∧ ‖x - y‖ ≤ Metric.infDist z (frontier (strictEpigraph Ψ)) := by
  have hoff' : ((1 + (L : ℝ)) + (L : ℝ) / 2) * ‖x - y‖ ≤ min lam lam' := by
    have hle : (1 + (L : ℝ)) + (L : ℝ) / 2 ≤ 1 + 2 * (L : ℝ) := by linarith [L.coe_nonneg]
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans hoff
  obtain ⟨hzE, hgap⟩ := segment_verticalShift_mem_strictEpigraph_and_gap hΨ hx hy heq
    (by positivity) hoff' hz
  have hdist0 := cos_arctan_mul_gap_add_le_infDist_frontier_verticalShift hΨ
    (strictEpigraph_subset_closedEpigraph Ψ hzE) le_rfl
  rw [add_zero, verticalShift_zero] at hdist0
  have hcos_pos : 0 < Real.cos (Real.arctan (L : ℝ)) := Real.cos_arctan_pos _
  have hone : 1 ≤ (1 + (L : ℝ)) * Real.cos (Real.arctan (L : ℝ)) := by
    rw [Real.cos_arctan, mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul]
    have hsq : 1 + (L : ℝ) ^ 2 ≤ (1 + (L : ℝ)) ^ 2 := by
      nlinarith [L.coe_nonneg]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  refine ⟨hzE, ?_⟩
  calc
    ‖x - y‖ ≤ ((1 + (L : ℝ)) * Real.cos (Real.arctan (L : ℝ))) * ‖x - y‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hone
    _ = ((1 + (L : ℝ)) * ‖x - y‖) * Real.cos (Real.arctan (L : ℝ)) := by ring
    _ ≤ (epigraphLast n z - Ψ (epigraphProj n z)) * Real.cos (Real.arctan (L : ℝ)) :=
      mul_le_mul_of_nonneg_right hgap hcos_pos.le
    _ ≤ Metric.infDist z (frontier (strictEpigraph Ψ)) := hdist0

/-- Explicit construction of a height-equalizing pair of positive vertical shifts for distinct
points `x ≠ y` and `0 < c`, giving `min lam lam' = c * ‖x - y‖`,
`lam + lam' ≤ (2 * c + 1) * ‖x - y‖`, and the sharp Hölder estimate
`lam ^ α + lam' ^ α ≤ (2 * c ^ α + 1) * ‖x - y‖ ^ α` for `α ∈ (0, 1)`. -/
theorem exists_verticalShift_pair_for_segment_of_pos {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hxy : x ≠ y) {c : ℝ} (hc : 0 < c) :
    ∃ lam lam' : ℝ, 0 < lam ∧ 0 < lam' ∧
      epigraphLast n x + lam = epigraphLast n y + lam' ∧
      min lam lam' = c * ‖x - y‖ ∧
      lam + lam' ≤ (2 * c + 1) * ‖x - y‖ ∧
      ∀ {α : ℝ}, 0 < α → α < 1 →
        lam ^ α + lam' ^ α ≤ (2 * c ^ α + 1) * ‖x - y‖ ^ α := by
  let d := ‖x - y‖
  have hd : 0 < d := norm_sub_pos_iff.mpr hxy
  let M := max (epigraphLast n x) (epigraphLast n y)
  let lam := M + c * d - epigraphLast n x
  let lam' := M + c * d - epigraphLast n y
  have hcd : 0 < c * d := mul_pos hc hd
  have hlam : c * d ≤ lam := by
    have hxM : epigraphLast n x ≤ M := le_max_left _ _
    dsimp [lam]
    linarith
  have hlam' : c * d ≤ lam' := by
    have hyM : epigraphLast n y ≤ M := le_max_right _ _
    dsimp [lam']
    linarith
  have heq : epigraphLast n x + lam = epigraphLast n y + lam' := by
    dsimp [lam, lam']
    ring
  have hmin : min lam lam' = c * d := by
    rcases le_total (epigraphLast n x) (epigraphLast n y) with hle | hle
    · have hM : M = epigraphLast n y := max_eq_right hle
      have hlam'_eq : lam' = c * d := by dsimp [lam']; rw [hM]; ring
      rw [min_eq_right (hlam'_eq ▸ hlam), hlam'_eq]
    · have hM : M = epigraphLast n x := max_eq_left hle
      have hlam_eq : lam = c * d := by dsimp [lam]; rw [hM]; ring
      rw [min_eq_left (hlam_eq ▸ hlam'), hlam_eq]
  have hdiff : |epigraphLast n x - epigraphLast n y| ≤ d := by
    simpa [d, dist_eq_norm] using abs_epigraphLast_sub_le n x y
  have hmax_le : max lam lam' ≤ (c + 1) * d := by
    rcases le_total (epigraphLast n x) (epigraphLast n y) with hle | hle
    · have hM : M = epigraphLast n y := max_eq_right hle
      have hlam'_eq : lam' = c * d := by dsimp [lam']; rw [hM]; ring
      have hle_lam : lam' ≤ lam := hlam'_eq ▸ hlam
      rw [max_eq_left hle_lam]
      have hsub : epigraphLast n y - epigraphLast n x ≤ d :=
        (le_abs_self _).trans (abs_sub_comm (epigraphLast n y) (epigraphLast n x) ▸ hdiff)
      dsimp [lam]
      rw [hM]
      linarith
    · have hM : M = epigraphLast n x := max_eq_left hle
      have hlam_eq : lam = c * d := by dsimp [lam]; rw [hM]; ring
      have hle_lam' : lam ≤ lam' := hlam_eq ▸ hlam'
      rw [max_eq_right hle_lam']
      have hsub : epigraphLast n x - epigraphLast n y ≤ d := (le_abs_self _).trans hdiff
      dsimp [lam']
      rw [hM]
      linarith
  have hsum : lam + lam' ≤ (2 * c + 1) * d := by
    have hadd : lam + lam' = min lam lam' + max lam lam' := (min_add_max lam lam').symm
    rw [hadd, hmin]
    linarith
  refine ⟨lam, lam', hcd.trans_le hlam, hcd.trans_le hlam', heq, hmin, hsum, ?_⟩
  intro α hα0 hα1
  have hrpow_min : (min lam lam') ^ α = c ^ α * d ^ α := by
    rw [hmin, Real.mul_rpow hc.le hd.le]
  have hrpow_max : (max lam lam') ^ α ≤ (c ^ α + 1) * d ^ α := by
    calc
      (max lam lam') ^ α ≤ (c * d + d) ^ α := by
        refine Real.rpow_le_rpow ?_ (by linarith) hα0.le
        exact le_trans (hcd.le) (le_max_of_le_left hlam)
      _ ≤ (c * d) ^ α + d ^ α :=
        Real.rpow_add_le_add_rpow hcd.le hd.le hα0.le hα1.le
      _ = (c ^ α + 1) * d ^ α := by
        rw [Real.mul_rpow hc.le hd.le]
        ring
  have hsum_rpow : lam ^ α + lam' ^ α = (min lam lam') ^ α + (max lam lam') ^ α := by
    rcases le_total lam lam' with hle | hle <;> simp [hle, add_comm]
  rw [hsum_rpow, hrpow_min]
  linarith

/-- Explicit construction of a height-equalizing pair of positive vertical shifts for distinct
points `x ≠ y` and `1 ≤ c` (such as `c = 1 + L` or `c = 1 + 2 * L`), giving
`min lam lam' = c * ‖x - y‖`, `lam + lam' ≤ (2 * c + 1) * ‖x - y‖`, and
`lam ^ α + lam' ^ α ≤ (2 * c + 1) * ‖x - y‖ ^ α` for `α ∈ (0, 1)`. -/
theorem exists_verticalShift_pair_for_segment {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hxy : x ≠ y) {c : ℝ} (hc : 1 ≤ c) :
    ∃ lam lam' : ℝ, 0 < lam ∧ 0 < lam' ∧
      epigraphLast n x + lam = epigraphLast n y + lam' ∧
      min lam lam' = c * ‖x - y‖ ∧
      lam + lam' ≤ (2 * c + 1) * ‖x - y‖ ∧
      ∀ {α : ℝ}, 0 < α → α < 1 →
        lam ^ α + lam' ^ α ≤ (2 * c + 1) * ‖x - y‖ ^ α := by
  obtain ⟨lam, lam', hlam, hlam', heq, hmin, hsum, hrpow⟩ :=
    exists_verticalShift_pair_for_segment_of_pos hxy (zero_lt_one.trans_le hc)
  refine ⟨lam, lam', hlam, hlam', heq, hmin, hsum, fun {α} hα0 hα1 ↦ ?_⟩
  have hcr : c ^ α ≤ c := by
    simpa using Real.rpow_le_rpow_of_exponent_le hc hα1.le
  have hbound := hrpow hα0 hα1
  have hdn : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
  exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) hdn)

/-- Counterexample showing that under the un-repaired threshold `min lam lam' = (1 + L) * ‖x - y‖`
the lower bound `‖x - y‖ ≤ Metric.infDist z (frontier (strictEpigraph Ψ))` fails in dimension
$N = 3$ ($n = 2$) for $L = 10$. -/
theorem exists_segment_verticalShift_infDist_frontier_lt_norm_sub :
    ∃ (Ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (lam lam' : ℝ)
      (z : EuclideanSpace ℝ (Fin 3)),
      LipschitzWith 10 Ψ ∧ x ∈ strictEpigraph Ψ ∧ y ∈ strictEpigraph Ψ ∧
      0 < lam ∧ 0 < lam' ∧ epigraphLast 2 x + lam = epigraphLast 2 y + lam' ∧
      min lam lam' = (1 + (10 : ℝ)) * ‖x - y‖ ∧
      z ∈ segment ℝ (verticalShift 2 x lam) (verticalShift 2 y lam') ∧
      Metric.infDist z (frontier (strictEpigraph Ψ)) < ‖x - y‖ := by
  let x' : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  let y' : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (10 : ℝ) * min (dist u x') (dist u y')
  have hlip : LipschitzWith 10 Ψ := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    have h1 : LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ dist w x') :=
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        simpa [Real.dist_eq] using abs_dist_sub_le w₁ w₂ x'
    have h2 : LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ dist w y') :=
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        simpa [Real.dist_eq] using abs_dist_sub_le w₁ w₂ y'
    have hmin :
        LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ min (dist w x') (dist w y')) := by
      simpa using h1.min h2
    have hdist : dist (min (dist u x') (dist u y')) (min (dist v x') (dist v y')) ≤ dist u v := by
      simpa using hmin.dist_le_mul u v
    rw [Real.dist_eq]
    calc
      |Ψ u - Ψ v| = |(10 : ℝ) * (min (dist u x') (dist u y') - min (dist v x') (dist v y'))| := by
        simp [Ψ, mul_sub]
      _ = (10 : ℝ) * |min (dist u x') (dist u y') - min (dist v x') (dist v y')| := by
        rw [abs_mul, abs_of_pos (by norm_num)]
      _ ≤ (10 : ℝ) * dist u v := by
        rw [← Real.dist_eq]
        exact mul_le_mul_of_nonneg_left hdist (by norm_num)
  let x : EuclideanSpace ℝ (Fin 3) := epigraphPoint 2 x' (1 / 100)
  let y : EuclideanSpace ℝ (Fin 3) := epigraphPoint 2 y' (1 / 100)
  have hxy_norm : ‖x - y‖ = 2 := by
    have hsq : ‖x - y‖ ^ 2 = 4 := by
      rw [← dist_eq_norm, dist_sq_epigraphPoint, sub_self, zero_pow two_ne_zero, add_zero,
        EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [x', y', Real.dist_eq]
      norm_num
    nlinarith [norm_nonneg (x - y)]
  have hxΨ : Ψ x' = 0 := by simp [Ψ, dist_self]
  have hyΨ : Ψ y' = 0 := by simp [Ψ, dist_self]
  have hxE : x ∈ strictEpigraph Ψ := by simp [x, hxΨ]
  have hyE : y ∈ strictEpigraph Ψ := by simp [y, hyΨ]
  let z : EuclideanSpace ℝ (Fin 3) :=
    (1 / 2 : ℝ) • verticalShift 2 x 22 + (1 / 2 : ℝ) • verticalShift 2 y 22
  have hz_mem : z ∈ segment ℝ (verticalShift 2 x 22) (verticalShift 2 y 22) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hz_eq : z = epigraphPoint 2 0 (22 + 1 / 100) := by
    apply epigraph_ext
    · dsimp only [z]
      rw [map_add, map_smul, map_smul, epigraphProj_verticalShift, epigraphProj_verticalShift]
      dsimp only [x, y]
      rw [epigraphProj_epigraphPoint, epigraphProj_epigraphPoint]
      ext i
      fin_cases i <;> simp [x', y']
    · simp [z, x, y]
      norm_num
  let w' : EuclideanSpace ℝ (Fin 2) := !₂[0, 39 / 20]
  let w : EuclideanSpace ℝ (Fin 3) := epigraphPoint 2 w' (Ψ w')
  have hwF : w ∈ frontier (strictEpigraph Ψ) := by
    rw [frontier_strictEpigraph_eq_epigraphGraph hlip.continuous]
    simp [w]
  have hdw_sq : dist w' x' ^ 2 = 1921 / 400 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [w', x', Real.dist_eq]
    norm_num
  have hdw_eq : dist w' y' = dist w' x' := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hdw_sq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [w', y', Real.dist_eq]
    norm_num
  have hΨw_lo : 219 / 10 < Ψ w' := by
    have hlt : (438 / 200 : ℝ) < dist w' x' := by
      rw [← sq_lt_sq₀ (by norm_num) dist_nonneg, hdw_sq]
      norm_num
    have hΨw : Ψ w' = 10 * dist w' x' := by simp [Ψ, hdw_eq]
    linarith
  have hΨw_hi : Ψ w' < 439 / 20 := by
    have hlt : dist w' x' < (439 / 200 : ℝ) := by
      rw [← sq_lt_sq₀ dist_nonneg (by norm_num), hdw_sq]
      norm_num
    have hΨw : Ψ w' = 10 * dist w' x' := by simp [Ψ, hdw_eq]
    linarith
  have hdist_zw : dist z w < 2 := by
    have hsq : dist z w ^ 2 < 4 := by
      rw [hz_eq, dist_sq_epigraphPoint]
      have h0w : dist (0 : EuclideanSpace ℝ (Fin 2)) w' ^ 2 = (39 / 20 : ℝ) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp [w', Real.dist_eq]
      have hv : (22 + 1 / 100 - Ψ w') ^ 2 < (11 / 100 : ℝ) ^ 2 := by
        have habs : |22 + 1 / 100 - Ψ w'| < 11 / 100 := abs_lt.mpr ⟨by linarith, by linarith⟩
        nlinarith [sq_abs (22 + 1 / 100 - Ψ w')]
      rw [h0w]
      linarith
    nlinarith [dist_nonneg (x := z) (y := w)]
  refine ⟨Ψ, x, y, 22, 22, z, hlip, hxE, hyE, by norm_num, by norm_num, ?_, ?_, hz_mem, ?_⟩
  · simp [x, y]
  · rw [hxy_norm]
    norm_num
  · exact (Metric.infDist_le_dist_of_mem hwF).trans_lt (hdist_zw.trans_eq hxy_norm.symm)

end SegmentGeometry

end Papers.arxiv_2507_14511

end
