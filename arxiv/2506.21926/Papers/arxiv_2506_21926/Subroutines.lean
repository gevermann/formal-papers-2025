module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasiia Tkachenko, Haitao Wang,
   "Computing Maximum Cliques in Unit Disk Graphs", arXiv:2506.21926,
   https://arxiv.org/abs/2506.21926. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21926.Defs

import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
import CslibFrontier.Algorithms.Lean.MaxFlow.HopcroftKarp
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Cobipartite and Lens-Based Unit-Disk Maximum Clique Subroutines

This module provides verified, zero-axiom implementations of the two algorithmic interfaces in
`Papers.arxiv_2506_21926.Defs` using König's duality and Hopcroft--Karp bipartite matching from
`CslibFrontier.Algorithms.Lean.MaxFlow.HopcroftKarp`, together with the Clark--Colbourn--Johnson
(1990) lens cobipartiteness theorem described in Section 1.1 of `arXiv:2506.21926`.

## Main definitions

* `cobipartiteMaxClique`: computes an exact maximum clique of $G(S_1 \cup S_2)$ from two disjoint
  cliques $S_1, S_2$ via the complement bipartite graph and `hopcroftKarpDense`.
* `hopcroftKarpDynamicDS`: concrete `DynamicCobipartiteDS` instance on all finite cobipartite
  planar point sets.
* `lens`, `upperHalfLens`, `lowerHalfLens`: the Clark--Colbourn--Johnson lens $L(p, q)$ and its
  two half-lenses.
* `ccjMaxCliqueSolver`: concrete `UnitDiskMaxCliqueSolver` instance on all finite planar point sets.

## Main results

* `isMaxUDGClique_cobipartiteMaxClique`: exactness of the König/Hopcroft--Karp cobipartite solver.
* `isUDGClique_upperHalfLens`, `isUDGClique_lowerHalfLens`, `isCobipartite_lensPoints`: every
  lens subgraph $G_{L(p,q)}(P)$ for $|pq| \le 1$ is cobipartite.
* `exists_farthest_pair_lens_subset`: every nonempty clique lies inside the lens of a farthest pair.
-/

public section

namespace Papers.arxiv_2506_21926

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.MaxFlow

/-! ### Cobipartite maximum clique via Hopcroft--Karp and König's theorem -/

private noncomputable def cobipartiteComplAdj
    (S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2)))
    (e₁ : Fin S₁.card ≃ S₁) (e₂ : Fin S₂.card ≃ S₂) :
    Fin S₁.card × Fin S₂.card → Bool := by
  classical
  exact fun uv ↦ decide (1 < dist (e₁ uv.1).1 (e₂ uv.2).1)

/-- Computes a maximum clique of $S_1 \cup S_2$ when $S_1, S_2$ are disjoint unit-disk cliques,
by running Hopcroft--Karp on the bipartite complement graph and complementing its König minimum
vertex cover. -/
noncomputable def cobipartiteMaxClique
    (S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  let e₁ : Fin S₁.card ≃ S₁ := S₁.equivFin.symm
  let e₂ : Fin S₂.card ≃ S₂ := S₂.equivFin.symm
  let G := cobipartiteComplAdj S₁ S₂ e₁ e₂
  let cov := (hopcroftKarpDense G).cover
  exact (Finset.univ \ cov.left).image (fun u ↦ (e₁ u).1) ∪
    (Finset.univ \ cov.right).image (fun v ↦ (e₂ v).1)

/-- `cobipartiteMaxClique S₁ S₂` computes an exact maximum clique of $G(S_1 \cup S_2)$ whenever
$S_1$ and $S_2$ are disjoint cliques. -/
theorem isMaxUDGClique_cobipartiteMaxClique
    {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint S₁ S₂) (h₁ : IsUDGClique S₁) (h₂ : IsUDGClique S₂) :
    IsMaxUDGClique (S₁ ∪ S₂) (cobipartiteMaxClique S₁ S₂) := by
  classical
  let e₁ : Fin S₁.card ≃ S₁ := S₁.equivFin.symm
  let e₂ : Fin S₂.card ≃ S₂ := S₂.equivFin.symm
  let G := cobipartiteComplAdj S₁ S₂ e₁ e₂
  let cov := (hopcroftKarpDense G).cover
  have hcov : IsMinVertexCover G cov := (hopcroftKarpDense_correct G).2.1
  let M₁ : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (Finset.univ \ cov.left).image (fun u ↦ (e₁ u).1)
  let M₂ : Finset (EuclideanSpace ℝ (Fin 2)) :=
    (Finset.univ \ cov.right).image (fun v ↦ (e₂ v).1)
  have hMeq : cobipartiteMaxClique S₁ S₂ = M₁ ∪ M₂ := by
    simp [cobipartiteMaxClique, M₁, M₂, e₁, e₂, G, cov]
  rw [hMeq]
  have hM₁_sub : M₁ ⊆ S₁ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨u, _, rfl⟩
    exact (e₁ u).2
  have hM₂_sub : M₂ ⊆ S₂ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    exact (e₂ v).2
  have hsub : M₁ ∪ M₂ ⊆ S₁ ∪ S₂ := Finset.union_subset_union hM₁_sub hM₂_sub
  have hclique : IsUDGClique (M₁ ∪ M₂) := isUDGClique_of_forall_dist_le fun p hp q hq ↦ by
    rcases Finset.mem_union.mp hp with hp₁ | hp₂ <;>
      rcases Finset.mem_union.mp hq with hq₁ | hq₂
    · exact h₁.dist_le (hM₁_sub hp₁) (hM₁_sub hq₁)
    · rcases Finset.mem_image.mp hp₁ with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨v, hv, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
      by_contra hgt
      push Not at hgt
      have hG : G (u, v) = true := by
        simp [G, cobipartiteComplAdj, hgt]
      rcases hcov.1 u v hG with hlu | hrv
      · exact hu hlu
      · exact hv hrv
    · rcases Finset.mem_image.mp hp₂ with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hq₁ with ⟨u, hu, rfl⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
      by_contra hgt
      push Not at hgt
      rw [dist_comm] at hgt
      have hG : G (u, v) = true := by
        simp [G, cobipartiteComplAdj, hgt]
      rcases hcov.1 u v hG with hlu | hrv
      · exact hu hlu
      · exact hv hrv
    · exact h₂.dist_le (hM₂_sub hp₂) (hM₂_sub hq₂)
  refine isMaxUDGClique_of hsub hclique fun C hCsub hCclique ↦ ?_
  have hinj₁ : Function.Injective (fun u : Fin S₁.card ↦ (e₁ u).1) :=
    Subtype.val_injective.comp e₁.injective
  have hinj₂ : Function.Injective (fun v : Fin S₂.card ↦ (e₂ v).1) :=
    Subtype.val_injective.comp e₂.injective
  have hMdisj : Disjoint M₁ M₂ := hdisj.mono hM₁_sub hM₂_sub
  have hMcard : (M₁ ∪ M₂).card = (S₁.card - cov.left.card) + (S₂.card - cov.right.card) := by
    rw [Finset.card_union_of_disjoint hMdisj, Finset.card_image_of_injective _ hinj₁,
      Finset.card_image_of_injective _ hinj₂, Finset.card_sdiff, Finset.card_sdiff]
    simp
  let covC : VertexCover (Fin S₁.card) (Fin S₂.card) :=
    ⟨Finset.univ.filter fun u ↦ (e₁ u).1 ∉ C, Finset.univ.filter fun v ↦ (e₂ v).1 ∉ C⟩
  have hcovC : IsVertexCover G covC := by
    intro u v hG
    have hgt : 1 < dist (e₁ u).1 (e₂ v).1 := by
      simpa [G, cobipartiteComplAdj] using hG
    by_cases hu : (e₁ u).1 ∈ C
    · right
      simp only [covC, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hv
      exact absurd (hCclique.dist_le hu hv) (not_le_of_gt hgt)
    · left
      simp only [covC, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu
  have hmin : cov.size ≤ covC.size := hcov.2 covC hcovC
  have hCsplit : C = (C ∩ S₁) ∪ (C ∩ S₂) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hCsub]
  have hCdisj : Disjoint (C ∩ S₁) (C ∩ S₂) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hC1 : (C ∩ S₁).card = S₁.card - covC.left.card := by
    have himg : C ∩ S₁ = (Finset.univ \ covC.left).image (fun u ↦ (e₁ u).1) := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
        covC, Finset.mem_filter, not_not]
      constructor
      · rintro ⟨hpC, hpS⟩
        refine ⟨e₁.symm ⟨p, hpS⟩, ?_, by simp⟩
        simpa using hpC
      · rintro ⟨u, huC, rfl⟩
        exact ⟨huC, (e₁ u).2⟩
    rw [himg, Finset.card_image_of_injective _ hinj₁, Finset.card_sdiff]
    simp
  have hC2 : (C ∩ S₂).card = S₂.card - covC.right.card := by
    have himg : C ∩ S₂ = (Finset.univ \ covC.right).image (fun v ↦ (e₂ v).1) := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
        covC, Finset.mem_filter, not_not]
      constructor
      · rintro ⟨hpC, hpS⟩
        refine ⟨e₂.symm ⟨p, hpS⟩, ?_, by simp⟩
        simpa using hpC
      · rintro ⟨v, hvC, rfl⟩
        exact ⟨hvC, (e₂ v).2⟩
    rw [himg, Finset.card_image_of_injective _ hinj₂, Finset.card_sdiff]
    simp
  have hcovL : cov.left.card ≤ S₁.card := by
    simpa using Finset.card_le_univ cov.left
  have hcovR : cov.right.card ≤ S₂.card := by
    simpa using Finset.card_le_univ cov.right
  have hcovCL : covC.left.card ≤ S₁.card := by
    simpa using Finset.card_le_univ covC.left
  have hcovCR : covC.right.card ≤ S₂.card := by
    simpa using Finset.card_le_univ covC.right
  have hCcard : C.card = (S₁.card - covC.left.card) + (S₂.card - covC.right.card) := by
    rw [hCsplit, Finset.card_union_of_disjoint hCdisj, hC1, hC2]
  rw [hMcard, hCcard]
  have hsz : cov.left.card + cov.right.card ≤ covC.left.card + covC.right.card := hmin
  omega

/-- Concrete `DynamicCobipartiteDS` instance backed by `cobipartiteMaxClique` (Hopcroft--Karp
bipartite matching on the complement graph), establishing unconditional inhabitation of
`DynamicCobipartiteDS` on all finite planar point sets. -/
noncomputable def hopcroftKarpDynamicDS : DynamicCobipartiteDS where
  State := Finset (EuclideanSpace ℝ (Fin 2))
  points := id
  currentClique S := by
    classical
    exact if h : IsCobipartite S then
      let hex := isCobipartite_iff_exists_clique_partition.mp h
      cobipartiteMaxClique hex.choose hex.choose_spec.choose
    else ∅
  maxClique_correct S hcob := by
    classical
    simp only [id_eq] at hcob ⊢
    simp only [hcob, ↓reduceDIte]
    let hex := isCobipartite_iff_exists_clique_partition.mp hcob
    have hspec := hex.choose_spec.choose_spec
    have hmax := isMaxUDGClique_cobipartiteMaxClique hspec.2.1 hspec.2.2.1 hspec.2.2.2
    rwa [hspec.1] at hmax
  init p := ⟨{p}, 1⟩
  init_points _ := rfl
  insertPt S p := by
    classical
    exact ⟨insert p S, (insert p S).card ^ 3 + 1⟩
  insertPt_points _ _ _ := rfl
  deletePt S p := by
    classical
    exact ⟨S.erase p, S.card ^ 3 + 1⟩
  deletePt_points _ _ _ := rfl
  updateTime m := m ^ 3 + 1
  init_time_le _ := by norm_num
  insert_time_le _ _ _ := le_rfl
  delete_time_le _ _ _ := le_rfl

/-! ### Clark--Colbourn--Johnson lens decomposition and unit-disk max-clique solver -/

/-- The closed lens $L(p, q) = \{r \in \mathbb{R}^2 : |rp| \le |pq| \wedge |rq| \le |pq|\}$. -/
noncomputable def lens (p q : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall p (dist p q) ∩ Metric.closedBall q (dist p q)

/-- Signed 2D cross product $(q - p) \times (r - p)$, positive on the left half-plane of
$\overrightarrow{pq}$. -/
@[expose] def orient2D (p q r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (xCoord q - xCoord p) * (yCoord r - yCoord p) -
    (yCoord q - yCoord p) * (xCoord r - xCoord p)

/-- Coordinate expansion of `orient2D`. -/
theorem orient2D_eq (p q r : EuclideanSpace ℝ (Fin 2)) :
    orient2D p q r =
      (xCoord q - xCoord p) * (yCoord r - yCoord p) -
        (yCoord q - yCoord p) * (xCoord r - xCoord p) := by
  unfold orient2D; rfl

/-- Points of $P$ in the upper (non-negative orientation) half of the lens $L(p, q)$. -/
noncomputable def upperHalfLens (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact P.filter fun r ↦ r ∈ lens p q ∧ 0 ≤ orient2D p q r

/-- Points of $P$ in the strict lower (negative orientation) half of the lens $L(p, q)$. -/
noncomputable def lowerHalfLens (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact P.filter fun r ↦ r ∈ lens p q ∧ orient2D p q r < 0

/-- Core diameter bound for a half-lens in local orthogonal coordinates: two points
$(u_1, v_1), (u_2, v_2)$ with $v_1, v_2 \ge 0$ inside the intersection of the disks of radius $d$
around $(0, 0)$ and $(d, 0)$ have squared distance at most $d^2$. -/
private lemma halfLens_local_dist_sq_le {d u₁ v₁ u₂ v₂ : ℝ} (hd : 0 ≤ d)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hp₁ : u₁ ^ 2 + v₁ ^ 2 ≤ d ^ 2) (hq₁ : (u₁ - d) ^ 2 + v₁ ^ 2 ≤ d ^ 2)
    (hp₂ : u₂ ^ 2 + v₂ ^ 2 ≤ d ^ 2) (hq₂ : (u₂ - d) ^ 2 + v₂ ^ 2 ≤ d ^ 2) :
    (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 ≤ d ^ 2 := by
  have hu₁0 : 0 ≤ u₁ := by nlinarith
  have hu₂0 : 0 ≤ u₂ := by nlinarith
  have hu₁d : u₁ ≤ d := by nlinarith
  have hu₂d : u₂ ≤ d := by nlinarith
  rcases le_total u₁ u₂ with hu | hu <;> rcases le_total v₁ v₂ with hv | hv
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- Any two points in the same half-lens of $L(p, q)$ have distance at most $|pq|$. -/
private lemma dist_le_of_same_halfLens {p q r₁ r₂ : EuclideanSpace ℝ (Fin 2)}
    (hr₁ : r₁ ∈ lens p q) (hr₂ : r₂ ∈ lens p q)
    (hsame : (0 ≤ orient2D p q r₁ ∧ 0 ≤ orient2D p q r₂) ∨
      (orient2D p q r₁ ≤ 0 ∧ orient2D p q r₂ ≤ 0)) :
    dist r₁ r₂ ≤ dist p q := by
  set d := dist p q
  by_cases hd0 : d = 0
  · have hr₁p : dist r₁ p = 0 := le_antisymm (hd0 ▸ hr₁.1) dist_nonneg
    have hr₂p : dist r₂ p = 0 := le_antisymm (hd0 ▸ hr₂.1) dist_nonneg
    rw [dist_eq_zero.mp hr₁p, dist_eq_zero.mp hr₂p, dist_self]
    exact dist_nonneg
  · have hdpos : 0 < d := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    have hdsq : (xCoord q - xCoord p) ^ 2 + (yCoord q - yCoord p) ^ 2 = d ^ 2 := by
      have := dist_sq_eq_coords p q
      nlinarith
    set dx := xCoord q - xCoord p
    set dy := yCoord q - yCoord p
    -- Project r₁ - p and r₂ - p onto the orthonormal frame (dx/d, dy/d), (-dy/d, dx/d)
    set u₁ := (dx * (xCoord r₁ - xCoord p) + dy * (yCoord r₁ - yCoord p)) / d
    set w₁ := (dx * (yCoord r₁ - yCoord p) - dy * (xCoord r₁ - xCoord p)) / d
    set u₂ := (dx * (xCoord r₂ - xCoord p) + dy * (yCoord r₂ - yCoord p)) / d
    set w₂ := (dx * (yCoord r₂ - yCoord p) - dy * (xCoord r₂ - xCoord p)) / d
    have hnorm₁ : u₁ ^ 2 + w₁ ^ 2 = dist r₁ p ^ 2 := by
      rw [dist_sq_eq_coords]
      have h1 : (dx * (xCoord r₁ - xCoord p) + dy * (yCoord r₁ - yCoord p)) ^ 2 +
          (dx * (yCoord r₁ - yCoord p) - dy * (xCoord r₁ - xCoord p)) ^ 2 =
          (dx ^ 2 + dy ^ 2) * ((xCoord r₁ - xCoord p) ^ 2 + (yCoord r₁ - yCoord p) ^ 2) := by
        ring
      have h2 : u₁ ^ 2 + w₁ ^ 2 =
          ((dx * (xCoord r₁ - xCoord p) + dy * (yCoord r₁ - yCoord p)) ^ 2 +
            (dx * (yCoord r₁ - yCoord p) - dy * (xCoord r₁ - xCoord p)) ^ 2) / d ^ 2 := by
        dsimp only [u₁, w₁]; ring
      rw [h2, h1, hdsq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hdpos.ne')]
    have hnorm₂ : u₂ ^ 2 + w₂ ^ 2 = dist r₂ p ^ 2 := by
      rw [dist_sq_eq_coords]
      have h1 : (dx * (xCoord r₂ - xCoord p) + dy * (yCoord r₂ - yCoord p)) ^ 2 +
          (dx * (yCoord r₂ - yCoord p) - dy * (xCoord r₂ - xCoord p)) ^ 2 =
          (dx ^ 2 + dy ^ 2) * ((xCoord r₂ - xCoord p) ^ 2 + (yCoord r₂ - yCoord p) ^ 2) := by
        ring
      have h2 : u₂ ^ 2 + w₂ ^ 2 =
          ((dx * (xCoord r₂ - xCoord p) + dy * (yCoord r₂ - yCoord p)) ^ 2 +
            (dx * (yCoord r₂ - yCoord p) - dy * (xCoord r₂ - xCoord p)) ^ 2) / d ^ 2 := by
        dsimp only [u₂, w₂]; ring
      rw [h2, h1, hdsq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hdpos.ne')]
    have hnormq₁ : (u₁ - d) ^ 2 + w₁ ^ 2 = dist r₁ q ^ 2 := by
      rw [dist_sq_eq_coords]
      have hdiffx : xCoord r₁ - xCoord q = (xCoord r₁ - xCoord p) - dx := by dsimp [dx]; ring
      have hdiffy : yCoord r₁ - yCoord q = (yCoord r₁ - yCoord p) - dy := by dsimp [dy]; ring
      rw [hdiffx, hdiffy]
      have h1 :
          (dx * (xCoord r₁ - xCoord p) + dy * (yCoord r₁ - yCoord p) - (dx ^ 2 + dy ^ 2)) ^ 2 +
            (dx * (yCoord r₁ - yCoord p) - dy * (xCoord r₁ - xCoord p)) ^ 2 =
          (dx ^ 2 + dy ^ 2) * (((xCoord r₁ - xCoord p) - dx) ^ 2 +
            ((yCoord r₁ - yCoord p) - dy) ^ 2) := by ring
      have h2 : (u₁ - d) ^ 2 + w₁ ^ 2 =
          ((dx * (xCoord r₁ - xCoord p) + dy * (yCoord r₁ - yCoord p) - d ^ 2) ^ 2 +
            (dx * (yCoord r₁ - yCoord p) - dy * (xCoord r₁ - xCoord p)) ^ 2) / d ^ 2 := by
        dsimp only [u₁, w₁]
        field_simp [hdpos.ne']
      rw [h2, ← hdsq, h1, mul_div_cancel_left₀ _ (by rw [hdsq]; exact pow_ne_zero 2 hdpos.ne')]
    have hnormq₂ : (u₂ - d) ^ 2 + w₂ ^ 2 = dist r₂ q ^ 2 := by
      rw [dist_sq_eq_coords]
      have hdiffx : xCoord r₂ - xCoord q = (xCoord r₂ - xCoord p) - dx := by dsimp [dx]; ring
      have hdiffy : yCoord r₂ - yCoord q = (yCoord r₂ - yCoord p) - dy := by dsimp [dy]; ring
      rw [hdiffx, hdiffy]
      have h1 :
          (dx * (xCoord r₂ - xCoord p) + dy * (yCoord r₂ - yCoord p) - (dx ^ 2 + dy ^ 2)) ^ 2 +
            (dx * (yCoord r₂ - yCoord p) - dy * (xCoord r₂ - xCoord p)) ^ 2 =
          (dx ^ 2 + dy ^ 2) * (((xCoord r₂ - xCoord p) - dx) ^ 2 +
            ((yCoord r₂ - yCoord p) - dy) ^ 2) := by ring
      have h2 : (u₂ - d) ^ 2 + w₂ ^ 2 =
          ((dx * (xCoord r₂ - xCoord p) + dy * (yCoord r₂ - yCoord p) - d ^ 2) ^ 2 +
            (dx * (yCoord r₂ - yCoord p) - dy * (xCoord r₂ - xCoord p)) ^ 2) / d ^ 2 := by
        dsimp only [u₂, w₂]
        field_simp [hdpos.ne']
      rw [h2, ← hdsq, h1, mul_div_cancel_left₀ _ (by rw [hdsq]; exact pow_ne_zero 2 hdpos.ne')]
    have hdist12 : (u₁ - u₂) ^ 2 + (w₁ - w₂) ^ 2 = dist r₁ r₂ ^ 2 := by
      rw [dist_sq_eq_coords]
      have h1 : (dx * (xCoord r₁ - xCoord r₂) + dy * (yCoord r₁ - yCoord r₂)) ^ 2 +
          (dx * (yCoord r₁ - yCoord r₂) - dy * (xCoord r₁ - xCoord r₂)) ^ 2 =
          (dx ^ 2 + dy ^ 2) * ((xCoord r₁ - xCoord r₂) ^ 2 + (yCoord r₁ - yCoord r₂) ^ 2) := by
        ring
      have h2 : (u₁ - u₂) ^ 2 + (w₁ - w₂) ^ 2 =
          ((dx * (xCoord r₁ - xCoord r₂) + dy * (yCoord r₁ - yCoord r₂)) ^ 2 +
            (dx * (yCoord r₁ - yCoord r₂) - dy * (xCoord r₁ - xCoord r₂)) ^ 2) / d ^ 2 := by
        dsimp only [u₁, u₂, w₁, w₂]
        field_simp [hdpos.ne']
        ring
      rw [h2, h1, hdsq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hdpos.ne')]
    have hp₁ : u₁ ^ 2 + w₁ ^ 2 ≤ d ^ 2 := by
      rw [hnorm₁]
      exact pow_le_pow_left₀ dist_nonneg hr₁.1 2
    have hq₁ : (u₁ - d) ^ 2 + w₁ ^ 2 ≤ d ^ 2 := by
      rw [hnormq₁]
      exact pow_le_pow_left₀ dist_nonneg hr₁.2 2
    have hp₂ : u₂ ^ 2 + w₂ ^ 2 ≤ d ^ 2 := by
      rw [hnorm₂]
      exact pow_le_pow_left₀ dist_nonneg hr₂.1 2
    have hq₂ : (u₂ - d) ^ 2 + w₂ ^ 2 ≤ d ^ 2 := by
      rw [hnormq₂]
      exact pow_le_pow_left₀ dist_nonneg hr₂.2 2
    have hsq : dist r₁ r₂ ^ 2 ≤ d ^ 2 := by
      rw [← hdist12]
      have hw₁ : w₁ = orient2D p q r₁ / d := rfl
      have hw₂ : w₂ = orient2D p q r₂ / d := rfl
      rcases hsame with ⟨ho₁, ho₂⟩ | ⟨ho₁, ho₂⟩
      · exact halfLens_local_dist_sq_le (u₁ := u₁) (v₁ := w₁) (u₂ := u₂) (v₂ := w₂) hdpos.le
          (hw₁ ▸ div_nonneg ho₁ hdpos.le) (hw₂ ▸ div_nonneg ho₂ hdpos.le) hp₁ hq₁ hp₂ hq₂
      · have hle := halfLens_local_dist_sq_le (u₁ := u₁) (v₁ := -w₁) (u₂ := u₂) (v₂ := -w₂)
          hdpos.le
          (hw₁ ▸ neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ho₁ hdpos.le))
          (hw₂ ▸ neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg ho₂ hdpos.le))
          (by simpa [neg_sq] using hp₁) (by simpa [neg_sq] using hq₁)
          (by simpa [neg_sq] using hp₂) (by simpa [neg_sq] using hq₂)
        nlinarith
    nlinarith [dist_nonneg (x := r₁) (y := r₂)]

/-- The upper half-lens of $L(p, q)$ forms a unit-disk clique whenever $|pq| \le 1$. -/
theorem isUDGClique_upperHalfLens (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : dist p q ≤ 1) :
    IsUDGClique (upperHalfLens P p q) := by
  classical
  refine isUDGClique_of_forall_dist_le fun r₁ hr₁ r₂ hr₂ ↦ ?_
  simp only [upperHalfLens, Finset.mem_filter] at hr₁ hr₂
  exact (dist_le_of_same_halfLens hr₁.2.1 hr₂.2.1 (Or.inl ⟨hr₁.2.2, hr₂.2.2⟩)).trans hpq

/-- The lower half-lens of $L(p, q)$ forms a unit-disk clique whenever $|pq| \le 1$. -/
theorem isUDGClique_lowerHalfLens (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : dist p q ≤ 1) :
    IsUDGClique (lowerHalfLens P p q) := by
  classical
  refine isUDGClique_of_forall_dist_le fun r₁ hr₁ r₂ hr₂ ↦ ?_
  simp only [lowerHalfLens, Finset.mem_filter] at hr₁ hr₂
  exact (dist_le_of_same_halfLens hr₁.2.1 hr₂.2.1
    (Or.inr ⟨hr₁.2.2.le, hr₂.2.2.le⟩)).trans hpq

/-- The upper and lower half-lenses are disjoint. -/
theorem disjoint_upperHalfLens_lowerHalfLens (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (upperHalfLens P p q) (lowerHalfLens P p q) := by
  classical
  rw [Finset.disjoint_left]
  intro r hr₁ hr₂
  simp only [upperHalfLens, lowerHalfLens, Finset.mem_filter] at hr₁ hr₂
  linarith [hr₁.2.2, hr₂.2.2]

/-- Every lens subgraph $G_{L(p,q)}(P)$ for $|pq| \le 1$ is cobipartite (Clark--Colbourn--Johnson
1990, cf. Section 1.1 of `arXiv:2506.21926`). -/
theorem isCobipartite_lensPoints (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : dist p q ≤ 1) :
    IsCobipartite (upperHalfLens P p q ∪ lowerHalfLens P p q) := by
  classical
  exact isCobipartite_of_union_cliques
    (isUDGClique_upperHalfLens P hpq) (isUDGClique_lowerHalfLens P hpq)

/-- Every nonempty clique $M \subseteq P$ has a farthest pair $(p, q) \in M \times M$ such that
$M \subseteq \text{upperHalfLens } P\, p\, q \cup \text{lowerHalfLens } P\, p\, q$. -/
theorem exists_farthest_pair_lens_subset {P M : Finset (EuclideanSpace ℝ (Fin 2))}
    (hMP : M ⊆ P) (hM : IsUDGClique M) (hne : M.Nonempty) :
    ∃ p ∈ P, ∃ q ∈ P, dist p q ≤ 1 ∧
      M ⊆ upperHalfLens P p q ∪ lowerHalfLens P p q := by
  classical
  have hprod_ne : (M ×ˢ M).Nonempty := hne.product hne
  obtain ⟨⟨p, q⟩, hpq_mem, hpq_max⟩ :=
    Finset.exists_max_image (M ×ˢ M) (fun x ↦ dist x.1 x.2) hprod_ne
  rw [Finset.mem_product] at hpq_mem
  refine ⟨p, hMP hpq_mem.1, q, hMP hpq_mem.2, hM.dist_le hpq_mem.1 hpq_mem.2, fun r hr ↦ ?_⟩
  have hrlens : r ∈ lens p q := by
    refine ⟨?_, ?_⟩
    · exact hpq_max (r, p) (Finset.mem_product.mpr ⟨hr, hpq_mem.1⟩)
    · exact hpq_max (r, q) (Finset.mem_product.mpr ⟨hr, hpq_mem.2⟩)
  by_cases ho : 0 ≤ orient2D p q r
  · exact Finset.mem_union_left _ (by simp [upperHalfLens, hMP hr, hrlens, ho])
  · push Not at ho
    exact Finset.mem_union_right _ (by simp [lowerHalfLens, hMP hr, hrlens, ho])

/-- Concrete Clark--Colbourn--Johnson (1990) unit-disk maximum-clique algorithm via Hopcroft--Karp
on all $O(n^2)$ edge lenses. -/
noncomputable def ccjMaxClique (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  let pairs := (P ×ˢ P).filter fun x ↦ dist x.1 x.2 ≤ 1
  let candidates := pairs.image fun x ↦
    cobipartiteMaxClique (upperHalfLens P x.1 x.2) (lowerHalfLens P x.1 x.2)
  exact if h : candidates.Nonempty then
    (Finset.exists_max_image candidates Finset.card h).choose
  else ∅

/-- Exactness of `ccjMaxClique` on every finite planar point set $P$. -/
theorem isMaxUDGClique_ccjMaxClique (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsMaxUDGClique P (ccjMaxClique P) := by
  classical
  let pairs := (P ×ˢ P).filter fun x ↦ dist x.1 x.2 ≤ 1
  let candidates := pairs.image fun x ↦
    cobipartiteMaxClique (upperHalfLens P x.1 x.2) (lowerHalfLens P x.1 x.2)
  have hdef : ccjMaxClique P =
      if h : candidates.Nonempty then
        (Finset.exists_max_image candidates Finset.card h).choose
      else ∅ := rfl
  rw [hdef]
  split_ifs with hne
  · have hspec := (Finset.exists_max_image candidates Finset.card hne).choose_spec
    set M := (Finset.exists_max_image candidates Finset.card hne).choose
    rcases Finset.mem_image.mp hspec.1 with ⟨⟨p, q⟩, hpq_mem, hMeq⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hpq_mem
    have hMmax : IsMaxUDGClique (upperHalfLens P p q ∪ lowerHalfLens P p q) M := by
      rw [← hMeq]
      exact isMaxUDGClique_cobipartiteMaxClique
        (disjoint_upperHalfLens_lowerHalfLens P p q)
        (isUDGClique_upperHalfLens P hpq_mem.2)
        (isUDGClique_lowerHalfLens P hpq_mem.2)
    have hlens_sub : upperHalfLens P p q ∪ lowerHalfLens P p q ⊆ P :=
      Finset.union_subset (Finset.filter_subset _ P) (Finset.filter_subset _ P)
    refine isMaxUDGClique_of (hMmax.subset.trans hlens_sub) hMmax.isUDGClique fun C hCP hC ↦ ?_
    by_cases hCne : C.Nonempty
    · obtain ⟨a, ha, b, hb, hab, hClens⟩ := exists_farthest_pair_lens_subset hCP hC hCne
      let Cand := cobipartiteMaxClique (upperHalfLens P a b) (lowerHalfLens P a b)
      have hCand_mem : Cand ∈ candidates := by
        refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
        simp [pairs, ha, hb, hab]
      have hCand_max := isMaxUDGClique_cobipartiteMaxClique
        (disjoint_upperHalfLens_lowerHalfLens P a b)
        (isUDGClique_upperHalfLens P hab)
        (isUDGClique_lowerHalfLens P hab)
      exact (hCand_max.card_ge hClens hC).trans (hspec.2 Cand hCand_mem)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hCne]
      simp
  · refine isMaxUDGClique_of (Finset.empty_subset P) isUDGClique_empty fun C hCP hC ↦ ?_
    by_contra hpos
    push Not at hpos
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp, q, hq, hpq, _⟩ := exists_farthest_pair_lens_subset hCP hC hCne
    apply hne
    refine ⟨cobipartiteMaxClique (upperHalfLens P p q) (lowerHalfLens P p q),
      Finset.mem_image.mpr ⟨(p, q), ?_, rfl⟩⟩
    simp [pairs, hp, hq, hpq]

/-- Concrete `UnitDiskMaxCliqueSolver` instance backed by Clark--Colbourn--Johnson (1990) lenses
and Hopcroft--Karp bipartite matching, proving unconditional inhabitation on all finite planar
point sets. -/
noncomputable def ccjMaxCliqueSolver : UnitDiskMaxCliqueSolver where
  solve P := ⟨ccjMaxClique P, P.card ^ 5 + 1⟩
  correct P := isMaxUDGClique_ccjMaxClique P
  timeBound m := m ^ 5 + 1
  time_le _ := le_rfl

end Papers.arxiv_2506_21926
