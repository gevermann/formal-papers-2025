module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Proximity and radius in outerplanar graphs with bounded faces",
   arXiv:2508.10077, https://arxiv.org/abs/2508.10077, DOI:
   https://doi.org/10.1016/j.disc.2026.115250. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
public import PaperLib.Combinatorics.SimpleGraph.TreeCentroid.Defs
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Proximity, Remoteness, Weighted Distances, and Maximal Outerplanar Graphs

Defines the graph-metric parameters studied in Sections 1–3 of
`arXiv:2508.10077` ("Proximity and radius in outerplanar graphs with bounded faces" by
Peter Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu), built on the canonical `Mathlib` and
`PaperLib` carriers (`SimpleGraph`, `SimpleGraph.dist`, `SimpleGraph.distWeight`,
`SimpleGraph.graphWeight`, `SimpleGraph.weightCenterSet`, `SimpleGraph.IsOuterplanar`).

## Main declarations

- **Average distance, proximity, remoteness, medians**:
  `avgDist`, `maxDistWeight`, `proximity`, `remoteness`, `IsMedian`.
- **Maximal outerplanarity**:
  `IsMaximalOuterplanar`, `isMaximalOuterplanar_iff_forall_not_isOuterplanar_sup_edge`.
- **Vertex-weighted distances**:
  `weightedDist`, `weightedTotalDist`, `IsWeightedMedian`, `two_mul_weightedTotalDist_eq`.
- **Spanning-subgraph monotonicity**:
  `distWeight_le_of_le`, `graphWeight_le_of_le`, `maxDistWeight_le_of_le`,
  `proximity_le_of_le`, `remoteness_le_of_le`.
-/

public section

namespace SimpleGraph

export PaperLib.SimpleGraph (distWeight distWeight_def distWeight_top
  graphWeight graphWeight_def graphWeight_le_distWeight exists_distWeight_eq_graphWeight
  weightCenterSet weightCenterSet_def mem_weightCenterSet_iff)

namespace Iso

export PaperLib.SimpleGraph.Iso (distWeight_eq graphWeight_eq)

end Iso

end SimpleGraph

namespace Papers.arxiv_2508_10077

open SimpleGraph

section MetricParameters

variable {V : Type*} [Fintype V]

/-- Average distance $\overline{\sigma}(v, G) = \frac{1}{n - 1} \sum_{u \in V(G)} d_G(v, u)$ of a
vertex $v$ in a finite graph $G$ (`G.distWeight v / (Fintype.card V - 1)`). -/
@[expose] noncomputable def avgDist (G : SimpleGraph V) (v : V) : ℝ :=
  (G.distWeight v : ℝ) / ((Fintype.card V : ℝ) - 1)

lemma avgDist_def (G : SimpleGraph V) (v : V) :
    avgDist G v = (G.distWeight v : ℝ) / ((Fintype.card V : ℝ) - 1) := rfl

/-- Maximum vertex transmission $\max_{v \in V(G)} \sigma(v, G)$ of a finite graph $G$. -/
@[expose] noncomputable def maxDistWeight (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup G.distWeight

lemma maxDistWeight_def (G : SimpleGraph V) :
    maxDistWeight G = Finset.univ.sup G.distWeight := rfl

/-- Proximity $\pi(G) = \min_{v \in V(G)} \overline{\sigma}(v, G)$ of a finite graph $G$,
expressed via `SimpleGraph.graphWeight`. -/
@[expose] noncomputable def proximity (G : SimpleGraph V) : ℝ :=
  (G.graphWeight : ℝ) / ((Fintype.card V : ℝ) - 1)

lemma proximity_def (G : SimpleGraph V) :
    proximity G = (G.graphWeight : ℝ) / ((Fintype.card V : ℝ) - 1) := rfl

/-- Remoteness $\rho(G) = \max_{v \in V(G)} \overline{\sigma}(v, G)$ of a finite graph $G$. -/
@[expose] noncomputable def remoteness (G : SimpleGraph V) : ℝ :=
  (maxDistWeight G : ℝ) / ((Fintype.card V : ℝ) - 1)

lemma remoteness_def (G : SimpleGraph V) :
    remoteness G = (maxDistWeight G : ℝ) / ((Fintype.card V : ℝ) - 1) := rfl

/-- A vertex $v \in V(G)$ is a *median vertex* of $G$ if its transmission (equivalently average
distance) achieves the minimum over $V(G)$, i.e. $v \in G.\mathrm{weightCenterSet}$. -/
@[expose] def IsMedian (G : SimpleGraph V) (v : V) : Prop :=
  v ∈ G.weightCenterSet

lemma isMedian_def (G : SimpleGraph V) (v : V) :
    IsMedian G v = (v ∈ G.weightCenterSet) := rfl

@[simp]
lemma isMedian_iff (G : SimpleGraph V) (v : V) :
    IsMedian G v ↔ v ∈ G.weightCenterSet := Iff.rfl

lemma isMedian_iff_forall_le (G : SimpleGraph V) (v : V) :
    IsMedian G v ↔ ∀ u : V, G.distWeight v ≤ G.distWeight u := by
  rw [isMedian_iff, G.mem_weightCenterSet_iff]
  refine ⟨fun hv u ↦ hv ▸ G.graphWeight_le_distWeight u, fun h ↦ ?_⟩
  have hv_le : G.distWeight v ≤ G.graphWeight := by
    have : Nonempty V := ⟨v⟩
    obtain ⟨w, hw⟩ := G.exists_distWeight_eq_graphWeight
    exact hw ▸ h w
  exact le_antisymm hv_le (G.graphWeight_le_distWeight v)

lemma proximity_le_avgDist (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) (v : V) :
    proximity G ≤ avgDist G v := by
  rw [proximity_def, avgDist_def]
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (G.graphWeight_le_distWeight v)) hden.le

lemma exists_avgDist_eq_proximity [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, avgDist G v = proximity G := by
  obtain ⟨v, hv⟩ := G.exists_distWeight_eq_graphWeight
  exact ⟨v, by rw [avgDist_def, proximity_def, hv]⟩

lemma isMedian_iff_avgDist_eq_proximity (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) (v : V) :
    IsMedian G v ↔ avgDist G v = proximity G := by
  rw [isMedian_iff, G.mem_weightCenterSet_iff, avgDist_def, proximity_def]
  have hden : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  rw [div_left_inj₀ hden, Nat.cast_inj]

lemma distWeight_le_maxDistWeight (G : SimpleGraph V) (v : V) :
    G.distWeight v ≤ maxDistWeight G :=
  Finset.le_sup (Finset.mem_univ v)

lemma exists_distWeight_eq_maxDistWeight [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, G.distWeight v = maxDistWeight G := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty G.distWeight
  exact ⟨v, hv.symm⟩

lemma avgDist_le_remoteness (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) (v : V) :
    avgDist G v ≤ remoteness G := by
  rw [avgDist_def, remoteness_def]
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (distWeight_le_maxDistWeight G v)) hden.le

lemma exists_avgDist_eq_remoteness [Nonempty V] (G : SimpleGraph V) :
    ∃ v : V, avgDist G v = remoteness G := by
  obtain ⟨v, hv⟩ := exists_distWeight_eq_maxDistWeight G
  exact ⟨v, by rw [avgDist_def, remoteness_def, hv]⟩

lemma distWeight_congr {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.distWeight (e v) = G.distWeight v :=
  e.distWeight_eq v

lemma graphWeight_congr {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.graphWeight = G.graphWeight :=
  e.graphWeight_eq

lemma maxDistWeight_congr {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : maxDistWeight H = maxDistWeight G := by
  rw [maxDistWeight_def, maxDistWeight_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun w _ ↦ ?_
    simpa [← e.distWeight_eq (e.symm w)] using
      Finset.le_sup (f := G.distWeight) (Finset.mem_univ (e.symm w))
  · refine Finset.sup_le fun v _ ↦ ?_
    rw [← e.distWeight_eq v]
    exact Finset.le_sup (f := H.distWeight) (Finset.mem_univ (e v))

lemma proximity_congr {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : proximity H = proximity G := by
  rw [proximity_def, proximity_def, e.graphWeight_eq, Fintype.card_congr e.toEquiv]

lemma remoteness_congr {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : remoteness H = remoteness G := by
  rw [remoteness_def, remoteness_def, maxDistWeight_congr e, Fintype.card_congr e.toEquiv]

lemma distWeight_le_of_le {G H : SimpleGraph V} (hHG : H ≤ G) (hHconn : H.Connected) (v : V) :
    G.distWeight v ≤ H.distWeight v := by
  rw [G.distWeight_def, H.distWeight_def]
  exact Finset.sum_le_sum fun u _ ↦ (hHconn.preconnected v u).dist_anti hHG

lemma graphWeight_le_of_le {G H : SimpleGraph V} (hHG : H ≤ G) (hHconn : H.Connected) :
    G.graphWeight ≤ H.graphWeight := by
  have : Nonempty V := hHconn.nonempty
  obtain ⟨v, hv⟩ := H.exists_distWeight_eq_graphWeight
  exact (G.graphWeight_le_distWeight v).trans ((distWeight_le_of_le hHG hHconn v).trans_eq hv)

lemma maxDistWeight_le_of_le {G H : SimpleGraph V} (hHG : H ≤ G) (hHconn : H.Connected) :
    maxDistWeight G ≤ maxDistWeight H := by
  rw [maxDistWeight_def, maxDistWeight_def]
  exact Finset.sup_le fun v _ ↦
    (distWeight_le_of_le hHG hHconn v).trans (Finset.le_sup (Finset.mem_univ v))

lemma proximity_le_of_le {G H : SimpleGraph V} (hHG : H ≤ G) (hHconn : H.Connected)
    (hcard : 2 ≤ Fintype.card V) : proximity G ≤ proximity H := by
  rw [proximity_def, proximity_def]
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (graphWeight_le_of_le hHG hHconn)) hden.le

lemma remoteness_le_of_le {G H : SimpleGraph V} (hHG : H ≤ G) (hHconn : H.Connected)
    (hcard : 2 ≤ Fintype.card V) : remoteness G ≤ remoteness H := by
  rw [remoteness_def, remoteness_def]
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (maxDistWeight_le_of_le hHG hHconn)) hden.le

end MetricParameters

section MaximalOuterplanar

variable {V : Type*}

/-- A graph $G$ is *maximal outerplanar* if it is outerplanar and no edge can be added to $G$
while preserving outerplanarity (via `Maximal SimpleGraph.IsOuterplanar G`). -/
@[expose] def IsMaximalOuterplanar (G : SimpleGraph V) : Prop :=
  Maximal SimpleGraph.IsOuterplanar G

lemma isMaximalOuterplanar_def (G : SimpleGraph V) :
    IsMaximalOuterplanar G = Maximal SimpleGraph.IsOuterplanar G := rfl

@[simp]
lemma isMaximalOuterplanar_iff (G : SimpleGraph V) :
    IsMaximalOuterplanar G ↔ Maximal SimpleGraph.IsOuterplanar G := Iff.rfl

lemma IsMaximalOuterplanar.isOuterplanar {G : SimpleGraph V} (h : IsMaximalOuterplanar G) :
    G.IsOuterplanar := h.prop

lemma isMaximalOuterplanar_iff_forall_not_isOuterplanar_sup_edge (G : SimpleGraph V) :
    IsMaximalOuterplanar G ↔
      G.IsOuterplanar ∧ ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v →
        ¬ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsOuterplanar := by
  classical
  refine ⟨fun ⟨hO, hmax⟩ ↦ ⟨hO, fun u v huv hnad hsup ↦ ?_⟩,
    fun ⟨hO, hno⟩ ↦ ⟨hO, fun H hHO hGH ↦ ?_⟩⟩
  · have hle : G ≤ G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := le_sup_left
    have hback : G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} ≤ G := hmax hsup hle
    exact hnad (hback (Or.inr ⟨Set.mem_singleton _, huv⟩))
  · refine fun u v huv ↦ ?_
    by_contra hnot
    have hle : G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} ≤ H := by
      refine sup_le hGH ?_
      intro a b hab
      simp only [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    exact hno huv.ne hnot (hHO.mono hle)

lemma IsMaximalOuterplanar.congr {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : IsMaximalOuterplanar G) (e : G ≃g H) : IsMaximalOuterplanar H := by
  rw [isMaximalOuterplanar_iff_forall_not_isOuterplanar_sup_edge] at h ⊢
  refine ⟨e.isOuterplanar_iff.mp h.1, fun u v huv hnad hsup ↦ ?_⟩
  have hle : G ⊔ SimpleGraph.fromEdgeSet {s(e.symm u, e.symm v)} ≤
      (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).comap e.toEmbedding := by
    intro a b hab
    simp only [comap_adj, sup_adj, fromEdgeSet_adj,
      Set.mem_singleton_iff, Sym2.eq_iff] at hab ⊢
    rcases hab with hab | ⟨⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩⟩
    · exact Or.inl (e.map_rel_iff.mpr hab)
    · exact Or.inr ⟨Or.inl ⟨by simp, by simp⟩, fun h0 ↦ huv (by simpa using h0)⟩
    · exact Or.inr ⟨Or.inr ⟨by simp, by simp⟩, fun h0 ↦ huv (by simpa using h0.symm)⟩
  have hiso : (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).comap e.toEmbedding ≃g
      (H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) :=
    { toEquiv := e.toEquiv, map_rel_iff' := Iff.rfl }
  exact h.2 (e.symm.injective.ne huv) (fun hadj ↦ hnad (by simpa using (e.map_rel_iff).mpr hadj))
    ((hiso.isOuterplanar_iff.mpr hsup).mono hle)

end MaximalOuterplanar

section WeightedDistance

variable {V : Type*} [Fintype V]

/-- Vertex-weighted distance $\sigma_c(v, G) = \sum_{w \in V(G) \setminus \{v\}} c(w) d_G(v, w)$.
Since $d_G(v, v) = 0$, this equals $\sum_{w \in V(G)} c(w) d_G(v, w)$. -/
@[expose] noncomputable def weightedDist (G : SimpleGraph V) (c : V → ℝ) (v : V) : ℝ :=
  ∑ w : V, c w * (G.dist v w : ℝ)

lemma weightedDist_def (G : SimpleGraph V) (c : V → ℝ) (v : V) :
    weightedDist G c v = ∑ w : V, c w * (G.dist v w : ℝ) := rfl

lemma weightedDist_eq_sum_erase [DecidableEq V] (G : SimpleGraph V) (c : V → ℝ) (v : V) :
    weightedDist G c v = ∑ w ∈ Finset.univ.erase v, c w * (G.dist v w : ℝ) := by
  rw [weightedDist_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), G.dist_self]
  simp

/-- Weighted total distance $\sigma_c(G) = \sum_{\{x, y\} \subseteq V(G)} c(x) c(y) d_G(x, y)$
over unordered pairs of distinct vertices. -/
@[expose] noncomputable def weightedTotalDist (G : SimpleGraph V) (c : V → ℝ) : ℝ :=
  let _ := Classical.decEq V
  ∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s ↦ ¬ s.IsDiag),
    Sym2.lift ⟨fun x y ↦ c x * c y * (G.dist x y : ℝ), fun x y ↦ by
      dsimp only
      rw [G.dist_comm, mul_comm (c x) (c y)]⟩ s

lemma two_mul_weightedTotalDist_eq_double_sum (G : SimpleGraph V) (c : V → ℝ) :
    2 * weightedTotalDist G c = ∑ x : V, ∑ y : V, c x * c y * (G.dist x y : ℝ) := by
  classical
  let f : Sym2 V → ℝ := Sym2.lift ⟨fun x y ↦ c x * c y * (G.dist x y : ℝ), fun x y ↦ by
    dsimp only
    rw [G.dist_comm, mul_comm (c x) (c y)]⟩
  have hprod : ∑ x : V, ∑ y : V, c x * c y * (G.dist x y : ℝ) =
      ∑ p : V × V, f s(p.1, p.2) := by
    rw [← Fintype.sum_prod_type']
    rfl
  rw [hprod, weightedTotalDist]
  have hfib : (∑ p ∈ (Finset.univ : Finset (V × V)), f s(p.1, p.2)) =
      ∑ s ∈ (Finset.univ : Finset (Sym2 V)),
        ∑ p ∈ (Finset.univ : Finset (V × V)) with s(p.1, p.2) = s, f s := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (V × V)) (fun p : V × V ↦ s(p.1, p.2))
      (fun p ↦ f s(p.1, p.2))]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hfib, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  induction s using Sym2.ind with
  | _ x y =>
    by_cases hxy : x = y
    · subst hxy
      have hdiag : (s(x, x) : Sym2 V).IsDiag := by simp
      have hf0 : f s(x, x) = 0 := by simp [f]
      simp only [hdiag, not_true_eq_false, ↓reduceIte, mul_zero]
      exact (Finset.sum_eq_zero fun _ _ ↦ hf0).symm
    · have hndiag : ¬ (s(x, y) : Sym2 V).IsDiag := by simp [hxy]
      have hcard2 : ({p ∈ (Finset.univ : Finset (V × V)) | s(p.1, p.2) = s(x, y)} :
          Finset (V × V)).card = 2 := by
        have heq : {p ∈ (Finset.univ : Finset (V × V)) | s(p.1, p.2) = s(x, y)} =
            {(x, y), (y, x)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        rw [heq, Finset.card_pair]
        intro h
        exact hxy (congrArg Prod.fst h)
      simp only [hndiag, not_false_eq_true, ↓reduceIte, Finset.sum_const, hcard2,
        nsmul_eq_mul, Nat.cast_ofNat]
      rfl

lemma two_mul_weightedTotalDist_eq (G : SimpleGraph V) (c : V → ℝ) :
    2 * weightedTotalDist G c = ∑ x : V, c x * weightedDist G c x := by
  rw [two_mul_weightedTotalDist_eq_double_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [weightedDist_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- A vertex $v \in V(G)$ is a *$c$-median vertex* of $G$ if $\sigma_c(v, G) \le \sigma_c(w, G)$
for every $w \in V(G)$. -/
@[expose] def IsWeightedMedian (G : SimpleGraph V) (c : V → ℝ) (v : V) : Prop :=
  ∀ w : V, weightedDist G c v ≤ weightedDist G c w

lemma isWeightedMedian_def (G : SimpleGraph V) (c : V → ℝ) (v : V) :
    IsWeightedMedian G c v = ∀ w : V, weightedDist G c v ≤ weightedDist G c w := rfl

lemma exists_isWeightedMedian [Nonempty V] (G : SimpleGraph V) (c : V → ℝ) :
    ∃ v : V, IsWeightedMedian G c v := by
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image Finset.univ (weightedDist G c) Finset.univ_nonempty
  exact ⟨v, fun w ↦ hv w (Finset.mem_univ w)⟩

lemma weightedDist_ones (G : SimpleGraph V) (v : V) :
    weightedDist G (fun _ ↦ 1) v = (G.distWeight v : ℝ) := by
  simp [weightedDist_def, G.distWeight_def]

lemma isWeightedMedian_ones_iff (G : SimpleGraph V) (v : V) :
    IsWeightedMedian G (fun _ ↦ 1) v ↔ IsMedian G v := by
  simp only [isWeightedMedian_def, weightedDist_ones, Nat.cast_le, isMedian_iff_forall_le]

end WeightedDistance

end Papers.arxiv_2508_10077
