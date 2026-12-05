module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, Yonggang Jiang,
   Thatchaphol Saranurak, "Reducing Shortcut and Hopset Constructions to Shallow Graphs",
   arXiv:2508.20302v1, https://arxiv.org/abs/2508.20302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Lattice
public import «Papers».arxiv_2508_20302.Defs

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith

/-!
# Distances, Diameters, Clustered DAGs, Hopsets, and Shortcuts

Formalizes shortest-path distances, `h`-restricted distances, in/out balls, approximate
shortest-path hopbounds, weak/strong diameter, `d`-clustered DAGs (Definition 3.3),
topological block/SCC orderings, hopsets, shortcuts, and shallow-graph oracle interfaces from
Sections 2–3 of Haeupler–Jiang–Saranurak (`arXiv:2508.20302`).

## Main definitions

- `Papers.«arxiv-2508.20302».WeightedDigraph.dist`, `hopDist`, `outBall`, `inBall`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.HasApproxHopbound`, `HasReachabilityDiameter`,
  `HasWeakDiameter`, `HasStrongDiameter`, `IsClusteredDAG` (Definition 3.3).
- `Papers.«arxiv-2508.20302».WeightedDigraph.IsTopologicalBlockOrder`, `IsTopologicalSCCOrder`,
  `IsHopset`, `IsShortcut`, `HopsetOracle`, `ShortcutOracle`.
-/

public section

namespace Papers.arxiv_2508_20302

open scoped ENNReal

namespace WeightedDigraph

variable {V : Type*}

/-! ### Reachability, strong connectivity, distances, and balls -/

/-- Reachability `u ↝ v` in `G`. -/
def Reachable (G : WeightedDigraph V) (u v : V) : Prop :=
  Nonempty (Walk G u v)

/-- Mutual reachability (strong connectivity) between `u` and `v` in `G`. -/
def StronglyConnected (G : WeightedDigraph V) (u v : V) : Prop :=
  G.Reachable u v ∧ G.Reachable v u

/-- Characterization of `StronglyConnected`. -/
theorem stronglyConnected_iff (G : WeightedDigraph V) (u v : V) :
    G.StronglyConnected u v ↔ G.Reachable u v ∧ G.Reachable v u := by
  rfl

/-- Shortest-path distance `dist_G(u, v)` in `ℕ∞`. -/
noncomputable def dist (G : WeightedDigraph V) (u v : V) : ℕ∞ :=
  ⨅ (p : Walk G u v), (p.weight : ℕ∞)

/-- `h`-restricted shortest-path distance `dist_G^{(h)}(u, v)` in `ℕ∞`. -/
noncomputable def hopDist (G : WeightedDigraph V) (h : ℕ) (u v : V) : ℕ∞ :=
  ⨅ (p : Walk G u v) (_ : p.hopLength ≤ h), (p.weight : ℕ∞)

/-- Out-ball `Ball_G^{out}(v, r)` of vertices at distance `≤ r` from `v`. -/
noncomputable def outBall [Fintype V] (G : WeightedDigraph V) (v : V) (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun x ↦ G.dist v x ≤ r)

/-- In-ball `Ball_G^{in}(v, r)` of vertices that can reach `v` within distance `≤ r`. -/
noncomputable def inBall [Fintype V] (G : WeightedDigraph V) (v : V) (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun x ↦ G.dist x v ≤ r)

/-- `Reachable` matches `Relation.ReflTransGen G.Adj`. -/
theorem reachable_iff_reflTransGen (G : WeightedDigraph V) (u v : V) :
    G.Reachable u v ↔ Relation.ReflTransGen G.Adj u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons h _ ih => exact Relation.ReflTransGen.head h ih
  · intro h
    induction h with
    | refl => exact ⟨Walk.nil⟩
    | tail _ hab ih =>
      rcases ih with ⟨p⟩
      exact ⟨p.append (Walk.single hab)⟩

/-- Construct `Reachable` from an explicit walk. -/
theorem Reachable.of_walk {G : WeightedDigraph V} {u v : V} (p : Walk G u v) :
    G.Reachable u v :=
  ⟨p⟩

/-- Extract a walk in `Prop` from `Reachable`. -/
theorem Reachable.exists_walk {G : WeightedDigraph V} {u v : V} (h : G.Reachable u v) :
    Nonempty (Walk G u v) :=
  h

/-- Lower bound `d ≤ G.dist u v` by bounding every walk `p : Walk G u v`. -/
theorem le_dist_of_forall_walk {G : WeightedDigraph V} {u v : V} {d : ℕ∞}
    (h : ∀ p : Walk G u v, d ≤ p.weight) : d ≤ G.dist u v :=
  le_iInf h

/-- Lower bound `d ≤ G.hopDist h u v` by bounding every walk of hoplength `≤ h`. -/
theorem le_hopDist_of_forall_walk {G : WeightedDigraph V} {h : ℕ} {u v : V} {d : ℕ∞}
    (H : ∀ p : Walk G u v, p.hopLength ≤ h → d ≤ p.weight) : d ≤ G.hopDist h u v :=
  le_iInf fun p ↦ le_iInf fun hp ↦ H p hp

/-- Reflexivity of `Reachable`. -/
theorem reachable_refl (G : WeightedDigraph V) (u : V) : G.Reachable u u :=
  ⟨Walk.nil⟩

/-- Transitivity of `Reachable`. -/
theorem reachable_trans {G : WeightedDigraph V} {u v w : V}
    (h₁ : G.Reachable u v) (h₂ : G.Reachable v w) : G.Reachable u w :=
  let ⟨p⟩ := h₁; let ⟨q⟩ := h₂; ⟨p.append q⟩

/-- Distance from a vertex to itself is `0`. -/
@[simp]
theorem dist_self (G : WeightedDigraph V) (u : V) : G.dist u u = 0 :=
  le_antisymm (iInf_le_of_le Walk.nil (by simp)) bot_le

/-- `h`-restricted distance from a vertex to itself is `0`. -/
@[simp]
theorem hopDist_self (G : WeightedDigraph V) (h : ℕ) (u : V) : G.hopDist h u u = 0 :=
  le_antisymm (iInf_le_of_le Walk.nil (iInf_le_of_le (Nat.zero_le h) (by simp))) bot_le

/-- Every walk gives an upper bound on `dist`. -/
theorem dist_le_walk_weight {G : WeightedDigraph V} {u v : V} (p : Walk G u v) :
    G.dist u v ≤ p.weight :=
  iInf_le (fun q : Walk G u v ↦ (q.weight : ℕ∞)) p

/-- Every walk of hoplength `≤ h` gives an upper bound on `hopDist h`. -/
theorem hopDist_le_walk_weight {G : WeightedDigraph V} {h : ℕ} {u v : V}
    (p : Walk G u v) (hp : p.hopLength ≤ h) : G.hopDist h u v ≤ p.weight :=
  iInf_le_of_le p (iInf_le_of_le hp le_rfl)

/-- `dist G u v ≤ hopDist G h u v`. -/
theorem dist_le_hopDist (G : WeightedDigraph V) (h : ℕ) (u v : V) :
    G.dist u v ≤ G.hopDist h u v :=
  le_iInf fun p ↦ le_iInf fun _ ↦ dist_le_walk_weight p

/-- `hopDist` is antitone in the hop bound `h`. -/
theorem hopDist_le_hopDist_of_le (G : WeightedDigraph V) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (u v : V) :
    G.hopDist h₂ u v ≤ G.hopDist h₁ u v :=
  le_iInf fun p ↦ le_iInf fun hp ↦ hopDist_le_walk_weight p (le_trans hp hle)

/-- `dist G u v < ⊤` iff `G.Reachable u v`. -/
theorem dist_lt_top_iff (G : WeightedDigraph V) (u v : V) :
    G.dist u v < ⊤ ↔ G.Reachable u v := by
  constructor
  · intro hlt
    by_contra hnr
    have : IsEmpty (Walk G u v) := ⟨fun p ↦ hnr ⟨p⟩⟩
    simp [dist] at hlt
  · rintro ⟨p⟩
    exact lt_of_le_of_lt (dist_le_walk_weight p) (WithTop.coe_lt_top _)

/-- `dist G u v = ⊤` iff `¬ G.Reachable u v`. -/
theorem dist_eq_top_iff (G : WeightedDigraph V) (u v : V) :
    G.dist u v = ⊤ ↔ ¬G.Reachable u v := by
  rw [← not_iff_not, not_not, ← ne_eq, ← lt_top_iff_ne_top, dist_lt_top_iff]

/-- Whenever `G.Reachable u v`, `dist G u v` is attained by a vertex-simple walk. -/
theorem exists_walk_weight_eq_dist {G : WeightedDigraph V} {u v : V} (hr : G.Reachable u v) :
    ∃ p : Walk G u v, p.vertices.Nodup ∧ (p.weight : ℕ∞) = G.dist u v := by
  have : Nonempty (Walk G u v) := hr
  obtain ⟨p₀, hp₀⟩ := ENat.exists_eq_iInf (fun p : Walk G u v ↦ (p.weight : ℕ∞))
  obtain ⟨q, hnd, _, hqw⟩ := p₀.exists_nodup_le
  refine ⟨q, hnd, le_antisymm ?_ (dist_le_walk_weight q)⟩
  calc (q.weight : ℕ∞) ≤ (p₀.weight : ℕ∞) := Nat.cast_le.mpr hqw
    _ = G.dist u v := hp₀

/-- Whenever `G.hopDist h u v < ⊤`, `hopDist` is attained by a walk of hoplength `≤ h`. -/
theorem exists_walk_hopDist {G : WeightedDigraph V} {h : ℕ} {u v : V}
    (hlt : G.hopDist h u v < ⊤) :
    ∃ p : Walk G u v, p.hopLength ≤ h ∧ (p.weight : ℕ∞) = G.hopDist h u v := by
  have hne : Nonempty {p : Walk G u v // p.hopLength ≤ h} := by
    by_contra hempty
    have hall : ∀ p : Walk G u v, ¬(p.hopLength ≤ h) := fun p hp ↦ hempty ⟨⟨p, hp⟩⟩
    have htop : G.hopDist h u v = ⊤ := by
      simp only [hopDist, iInf_eq_top]
      intro p hp
      exact False.elim (hall p hp)
    exact (lt_irrefl ⊤) (htop ▸ hlt)
  obtain ⟨⟨p, hp⟩, hpmin⟩ :=
    ENat.exists_eq_iInf (fun x : {p : Walk G u v // p.hopLength ≤ h} ↦ (x.1.weight : ℕ∞))
  refine ⟨p, hp, ?_⟩
  have heq : (⨅ x : {p : Walk G u v // p.hopLength ≤ h}, (x.1.weight : ℕ∞)) =
      G.hopDist h u v := by
    apply le_antisymm
    · exact le_iInf fun q ↦ le_iInf fun hq ↦
        iInf_le (fun x : {p : Walk G u v // p.hopLength ≤ h} ↦ (x.1.weight : ℕ∞)) ⟨q, hq⟩
    · exact le_iInf fun x ↦ iInf_le_of_le x.1 (iInf_le_of_le x.2 le_rfl)
  exact hpmin.trans heq

/-- `hopDist G h u v ≤ d` iff there exists a walk of hoplength `≤ h` and weight `≤ d`. -/
theorem hopDist_le_coe_iff {G : WeightedDigraph V} {h : ℕ} {u v : V} {d : ℕ} :
    G.hopDist h u v ≤ d ↔ ∃ p : Walk G u v, p.hopLength ≤ h ∧ p.weight ≤ d := by
  constructor
  · intro hle
    have hlt : G.hopDist h u v < ⊤ := lt_of_le_of_lt hle (WithTop.coe_lt_top d)
    obtain ⟨p, hp, hpw⟩ := exists_walk_hopDist hlt
    exact ⟨p, hp, Nat.cast_le.mp (hpw.trans_le hle)⟩
  · rintro ⟨p, hp, hpw⟩
    exact le_trans (hopDist_le_walk_weight p hp) (Nat.cast_le.mpr hpw)

/-- `dist G u v ≤ d` iff there exists a walk of weight `≤ d`. -/
theorem dist_le_coe_iff {G : WeightedDigraph V} {u v : V} {d : ℕ} :
    G.dist u v ≤ d ↔ ∃ p : Walk G u v, p.weight ≤ d := by
  constructor
  · intro hle
    have hr : G.Reachable u v :=
      (dist_lt_top_iff G u v).mp (lt_of_le_of_lt hle (WithTop.coe_lt_top d))
    obtain ⟨p, _, hpw⟩ := exists_walk_weight_eq_dist hr
    exact ⟨p, Nat.cast_le.mp (hpw.trans_le hle)⟩
  · rintro ⟨p, hpw⟩
    exact le_trans (dist_le_walk_weight p) (Nat.cast_le.mpr hpw)

/-- Triangle inequality for `dist`. -/
theorem dist_triangle (G : WeightedDigraph V) (u v w : V) :
    G.dist u w ≤ G.dist u v + G.dist v w := by
  by_cases h₁ : G.Reachable u v
  · by_cases h₂ : G.Reachable v w
    · obtain ⟨p, _, hp⟩ := exists_walk_weight_eq_dist h₁
      obtain ⟨q, _, hq⟩ := exists_walk_weight_eq_dist h₂
      calc G.dist u w ≤ ((p.append q).weight : ℕ∞) := dist_le_walk_weight _
        _ = (p.weight : ℕ∞) + (q.weight : ℕ∞) := by simp [Walk.weight_append]
        _ = G.dist u v + G.dist v w := by rw [hp, hq]
    · simp [(dist_eq_top_iff G v w).mpr h₂]
  · simp [(dist_eq_top_iff G u v).mpr h₁]

/-- Triangle inequality for `hopDist`. -/
theorem hopDist_triangle (G : WeightedDigraph V) (h₁ h₂ : ℕ) (u v w : V) :
    G.hopDist (h₁ + h₂) u w ≤ G.hopDist h₁ u v + G.hopDist h₂ v w := by
  by_cases ha : G.hopDist h₁ u v < ⊤
  · by_cases hb : G.hopDist h₂ v w < ⊤
    · obtain ⟨p, hp, hpw⟩ := exists_walk_hopDist ha
      obtain ⟨q, hq, hqw⟩ := exists_walk_hopDist hb
      calc G.hopDist (h₁ + h₂) u w
          ≤ ((p.append q).weight : ℕ∞) :=
            hopDist_le_walk_weight (p.append q) (by simp; omega)
        _ = (p.weight : ℕ∞) + (q.weight : ℕ∞) := by simp [Walk.weight_append]
        _ = G.hopDist h₁ u v + G.hopDist h₂ v w := by rw [hpw, hqw]
    · have htop : G.hopDist h₂ v w = ⊤ := eq_top_iff.mpr (not_lt.mp hb)
      simp [htop]
  · have htop : G.hopDist h₁ u v = ⊤ := eq_top_iff.mpr (not_lt.mp ha)
    simp [htop]

/-- Single edge upper bound on `dist`. -/
theorem dist_le_edgeLen {G : WeightedDigraph V} {u v : V} (h : G.Adj u v) :
    G.dist u v ≤ (G.edgeLen h : ℕ) :=
  dist_le_walk_weight (Walk.single h)

/-- Distance in `G.reverse` swaps endpoints. -/
theorem dist_reverse (G : WeightedDigraph V) (u v : V) :
    G.reverse.dist u v = G.dist v u := by
  apply le_antisymm
  · exact le_iInf fun p ↦ by
      simpa [Walk.weight_reverse] using dist_le_walk_weight p.reverse
  · exact le_iInf fun p ↦ by
      simpa [Walk.weight_reverse] using dist_le_walk_weight p.reverse

/-- `inBall G v r = outBall G.reverse v r`. -/
theorem inBall_eq_outBall_reverse [Fintype V] (G : WeightedDigraph V) (v : V) (r : ℕ) :
    G.inBall v r = G.reverse.outBall v r := by
  classical
  ext x
  simp [inBall, outBall, dist_reverse]

/-- Membership in `outBall`. -/
theorem mem_outBall_iff [Fintype V] (G : WeightedDigraph V) (v x : V) (r : ℕ) :
    x ∈ G.outBall v r ↔ G.dist v x ≤ r := by
  classical
  simp [outBall]

/-- Membership in `inBall`. -/
theorem mem_inBall_iff [Fintype V] (G : WeightedDigraph V) (v x : V) (r : ℕ) :
    x ∈ G.inBall v r ↔ G.dist x v ≤ r := by
  classical
  simp [inBall]

/-- Every vertex lies in its own `outBall`. -/
theorem self_mem_outBall [Fintype V] (G : WeightedDigraph V) (v : V) (r : ℕ) :
    v ∈ G.outBall v r := by
  rw [mem_outBall_iff, dist_self]
  exact bot_le

/-- Every vertex lies in its own `inBall`. -/
theorem self_mem_inBall [Fintype V] (G : WeightedDigraph V) (v : V) (r : ℕ) :
    v ∈ G.inBall v r := by
  rw [mem_inBall_iff, dist_self]
  exact bot_le

/-- `outBall` is monotone in radius `r`. -/
theorem outBall_mono [Fintype V] (G : WeightedDigraph V) (v : V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    G.outBall v r₁ ⊆ G.outBall v r₂ := by
  intro x hx
  rw [mem_outBall_iff] at hx ⊢
  exact le_trans hx (Nat.cast_le.mpr h)

/-- Because every edge has weight `≥ 1`, if `dist G u v ≤ d` then `hopDist G d u v = dist G u v`. -/
theorem hopDist_eq_dist_of_dist_le {G : WeightedDigraph V} {u v : V} {d : ℕ}
    (h : G.dist u v ≤ d) : G.hopDist d u v = G.dist u v := by
  apply le_antisymm
  · have hr : G.Reachable u v :=
      (dist_lt_top_iff G u v).mp (lt_of_le_of_lt h (WithTop.coe_lt_top d))
    obtain ⟨p, _, hp⟩ := exists_walk_weight_eq_dist hr
    have hpw : p.weight ≤ d := Nat.cast_le.mp (hp.trans_le h)
    calc G.hopDist d u v ≤ (p.weight : ℕ∞) :=
          hopDist_le_walk_weight p (le_trans p.hopLength_le_weight hpw)
      _ = G.dist u v := hp
  · exact dist_le_hopDist G d u v

/-- In a finite graph, `hopDist G (Fintype.card V - 1) u v = dist G u v`. -/
theorem hopDist_card_sub_one [Fintype V] (G : WeightedDigraph V) (u v : V) :
    G.hopDist (Fintype.card V - 1) u v = G.dist u v := by
  apply le_antisymm
  · by_cases hr : G.Reachable u v
    · obtain ⟨p, hnd, hp⟩ := exists_walk_weight_eq_dist hr
      calc G.hopDist (Fintype.card V - 1) u v ≤ (p.weight : ℕ∞) :=
            hopDist_le_walk_weight p (p.hopLength_le_card_sub_one hnd)
        _ = G.dist u v := hp
    · simp [(dist_eq_top_iff G u v).mpr hr]
  · exact dist_le_hopDist G _ u v

/-- Monotonicity of `dist` under adjacency-preserving weight-nonincreasing maps. -/
theorem dist_le_of_map {G H : WeightedDigraph V}
    (hsub : ∀ {x y}, G.Adj x y → H.Adj x y)
    (hle : ∀ {x y} (h : G.Adj x y), (H.edgeLen (hsub h) : ℕ) ≤ (G.edgeLen h : ℕ))
    (u v : V) : H.dist u v ≤ G.dist u v :=
  le_iInf fun p ↦ le_trans (dist_le_walk_weight (p.map hsub))
    (Nat.cast_le.mpr (p.weight_map_le hsub hle))

/-- Monotonicity of `hopDist` under adjacency-preserving weight-nonincreasing maps. -/
theorem hopDist_le_of_map {G H : WeightedDigraph V}
    (hsub : ∀ {x y}, G.Adj x y → H.Adj x y)
    (hle : ∀ {x y} (h : G.Adj x y), (H.edgeLen (hsub h) : ℕ) ≤ (G.edgeLen h : ℕ))
    (h : ℕ) (u v : V) : H.hopDist h u v ≤ G.hopDist h u v :=
  le_iInf fun p ↦ le_iInf fun hp ↦
    le_trans (hopDist_le_walk_weight (p.map hsub) (by simpa using hp))
      (Nat.cast_le.mpr (p.weight_map_le hsub hle))

/-- Union cannot increase shortest-path distances (left). -/
theorem dist_union_le_left (G H : WeightedDigraph V) (u v : V) :
    (G.union H).dist u v ≤ G.dist u v :=
  dist_le_of_map (fun h ↦ adj_union_left h) (fun h ↦ edgeLen_union_le_left h) u v

/-- Union cannot increase shortest-path distances (right). -/
theorem dist_union_le_right (G H : WeightedDigraph V) (u v : V) :
    (G.union H).dist u v ≤ H.dist u v :=
  dist_le_of_map (fun h ↦ adj_union_right h) (fun h ↦ edgeLen_union_le_right h) u v

/-- Union cannot increase `h`-restricted distances (left). -/
theorem hopDist_union_le_left (G H : WeightedDigraph V) (h : ℕ) (u v : V) :
    (G.union H).hopDist h u v ≤ G.hopDist h u v :=
  hopDist_le_of_map (fun h ↦ adj_union_left h) (fun h ↦ edgeLen_union_le_left h) h u v

/-- Union cannot increase `h`-restricted distances (right). -/
theorem hopDist_union_le_right (G H : WeightedDigraph V) (h : ℕ) (u v : V) :
    (G.union H).hopDist h u v ≤ H.hopDist h u v :=
  hopDist_le_of_map (fun h ↦ adj_union_right h) (fun h ↦ edgeLen_union_le_right h) h u v

/-- Adding edges whose lengths are at least `dist_G` never decreases shortest-path distances. -/
theorem dist_le_dist_union_of_edgeLen {G H : WeightedDigraph V}
    (hH : ∀ {x y} (h : H.Adj x y), G.dist x y ≤ (H.edgeLen h : ℕ)) (u v : V) :
    G.dist u v ≤ (G.union H).dist u v := by
  refine le_iInf fun p ↦ ?_
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have hab : G.dist a b ≤ ((G.union H).edgeLen h : ℕ) := by
      rcases edgeLen_union_eq_left_or_right h with ⟨hG, heq⟩ | ⟨hH', heq⟩
      · rw [heq]; exact dist_le_edgeLen hG
      · rw [heq]; exact hH hH'
    calc G.dist a c ≤ G.dist a b + G.dist b c := dist_triangle G a b c
      _ ≤ ((G.union H).edgeLen h : ℕ∞) + (p.weight : ℕ∞) := add_le_add hab ih
      _ = ((Walk.cons h p).weight : ℕ∞) := by simp [Walk.weight_cons]

/-- Conversely, if `G.dist ≤ (G.union H).dist`, every edge of `H` has length `≥ G.dist`. -/
theorem dist_le_edgeLen_of_dist_le_union {G H : WeightedDigraph V}
    (hle : ∀ x y, G.dist x y ≤ (G.union H).dist x y) {u v : V} (h : H.Adj u v) :
    G.dist u v ≤ (H.edgeLen h : ℕ) :=
  le_trans (hle u v)
    (le_trans (dist_union_le_right G H u v) (dist_le_edgeLen h))

/-- Scaling down by `σ` then multiplying by `σ` never underestimates distances:
`dist_G(u, v) ≤ σ * dist_{scaleDown G σ}(u, v)`. -/
theorem dist_le_mul_dist_scaleDown (G : WeightedDigraph V) (σ : ℕ+) (u v : V) :
    G.dist u v ≤ (σ : ℕ∞) * (G.scaleDown σ).dist u v := by
  by_cases hr : (G.scaleDown σ).Reachable u v
  · obtain ⟨p, _, hp⟩ := exists_walk_weight_eq_dist hr
    rw [← hp]
    calc G.dist u v
        ≤ ((p.map (fun h ↦ (adj_scaleDown G σ _ _).mp h)).weight : ℕ∞) := dist_le_walk_weight _
      _ ≤ (((σ : ℕ) * p.weight : ℕ) : ℕ∞) := Nat.cast_le.mpr (Walk.weight_map_of_scaleDown_le σ p)
      _ = (σ : ℕ∞) * (p.weight : ℕ∞) := by simp
  · rw [(dist_eq_top_iff _ u v).mpr hr, ENat.mul_top (by exact_mod_cast σ.2.ne')]
    exact le_top

/-! ### Hopbounds, diameters, clustered DAGs, hopsets, and shortcuts -/

/-- `G` has `α`-approximate shortest path hopbound `h` (Section 2, `main.tex:365`):
for all `u, v ∈ V`, `dist_G^{(h)}(u, v) ≤ α · dist_G(u, v)`. -/
def HasApproxHopbound (G : WeightedDigraph V) (α : ℝ) (h : ℕ) : Prop :=
  ∀ u v : V, ((G.hopDist h u v) : ℝ≥0∞) ≤ ENNReal.ofReal α * ((G.dist u v) : ℝ≥0∞)

/-- Characterization of `HasApproxHopbound`. -/
theorem hasApproxHopbound_iff {G : WeightedDigraph V} {α : ℝ} {h : ℕ} :
    G.HasApproxHopbound α h ↔
      ∀ u v : V, ((G.hopDist h u v) : ℝ≥0∞) ≤ ENNReal.ofReal α * ((G.dist u v) : ℝ≥0∞) :=
  Iff.rfl

/-- Walk characterization of `HasApproxHopbound` for `0 < α`. -/
theorem hasApproxHopbound_iff_walks {G : WeightedDigraph V} {α : ℝ} (hα : 0 < α) {h : ℕ} :
    G.HasApproxHopbound α h ↔
      ∀ u v : V, G.Reachable u v →
        ∃ p : Walk G u v, p.hopLength ≤ h ∧ (p.weight : ℝ) ≤ α * ((G.dist u v).toNat : ℝ) := by
  constructor
  · intro H u v hr
    have hspec := H u v
    obtain ⟨q, _, hq⟩ := exists_walk_weight_eq_dist hr
    rw [← hq, ENat.toENNReal_coe] at hspec
    have hlt : G.hopDist h u v < ⊤ := by
      have hne : (G.hopDist h u v : ℝ≥0∞) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
          hspec
      exact lt_top_iff_ne_top.mpr fun htop ↦ hne (by simp [htop])
    obtain ⟨p, hp, hpw⟩ := exists_walk_hopDist hlt
    refine ⟨p, hp, ?_⟩
    rw [← hpw, ENat.toENNReal_coe] at hspec
    have htoNat : (G.dist u v).toNat = q.weight := by rw [← hq]; simp
    rw [htoNat]
    have hle : ENNReal.ofReal (p.weight : ℝ) ≤ ENNReal.ofReal (α * (q.weight : ℝ)) := by
      rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul hα.le, ENNReal.ofReal_natCast]
      exact hspec
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hα.le (Nat.cast_nonneg _))).mp hle
  · intro H u v
    by_cases hr : G.Reachable u v
    · obtain ⟨p, hp, hpw⟩ := H u v hr
      obtain ⟨q, _, hq⟩ := exists_walk_weight_eq_dist hr
      have htoNat : (G.dist u v).toNat = q.weight := by rw [← hq]; simp
      rw [htoNat] at hpw
      calc ((G.hopDist h u v) : ℝ≥0∞) ≤ ((p.weight : ℕ∞) : ℝ≥0∞) :=
            ENat.toENNReal_le.mpr (hopDist_le_walk_weight p hp)
        _ = ENNReal.ofReal (p.weight : ℝ) := by simp
        _ ≤ ENNReal.ofReal (α * (q.weight : ℝ)) := ENNReal.ofReal_le_ofReal hpw
        _ = ENNReal.ofReal α * ((q.weight : ℕ∞) : ℝ≥0∞) := by
            rw [ENNReal.ofReal_mul hα.le, ENNReal.ofReal_natCast, ENat.toENNReal_coe]
        _ = ENNReal.ofReal α * ((G.dist u v) : ℝ≥0∞) := by rw [hq]
    · rw [(dist_eq_top_iff G u v).mpr hr]
      have hα0 : ENNReal.ofReal α ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
        exact hα
      simp [ENNReal.mul_top hα0]

/-- Every finite graph has `1`-approximate shortest path hopbound `Fintype.card V - 1`. -/
theorem hasApproxHopbound_card_sub_one [Fintype V] (G : WeightedDigraph V) :
    G.HasApproxHopbound 1 (Fintype.card V - 1) := by
  intro u v
  rw [hopDist_card_sub_one, ENNReal.ofReal_one, one_mul]

/-- Monotonicity of `HasApproxHopbound` in `α` and `h`. -/
theorem HasApproxHopbound.mono {G : WeightedDigraph V} {α₁ α₂ : ℝ} {h₁ h₂ : ℕ}
    (H : G.HasApproxHopbound α₁ h₁) (hα : α₁ ≤ α₂) (hh : h₁ ≤ h₂) :
    G.HasApproxHopbound α₂ h₂ := by
  intro u v
  calc ((G.hopDist h₂ u v) : ℝ≥0∞)
      ≤ ((G.hopDist h₁ u v) : ℝ≥0∞) := ENat.toENNReal_le.mpr (hopDist_le_hopDist_of_le G hh u v)
    _ ≤ ENNReal.ofReal α₁ * ((G.dist u v) : ℝ≥0∞) := H u v
    _ ≤ ENNReal.ofReal α₂ * ((G.dist u v) : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hα) bot_le

/-- Weak diameter of vertex subset `S` in `G` is at most `d`:
for all `u, v ∈ S`, `dist_G(u, v) ≤ d`. -/
def HasWeakDiameter (G : WeightedDigraph V) (S : Finset V) (d : ℕ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.dist u v ≤ d

/-- Characterization of `HasWeakDiameter`. -/
theorem hasWeakDiameter_iff {G : WeightedDigraph V} {S : Finset V} {d : ℕ} :
    G.HasWeakDiameter S d ↔ ∀ u ∈ S, ∀ v ∈ S, G.dist u v ≤ d :=
  Iff.rfl

/-- Strong diameter of vertex subset `S` in `G` is at most `d`:
for all `u, v ∈ S`, `dist_{G[S]}(u, v) ≤ d`. -/
def HasStrongDiameter [DecidableEq V] (G : WeightedDigraph V) (S : Finset V) (d : ℕ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, (G.restrict S).dist u v ≤ d

/-- Characterization of `HasStrongDiameter`. -/
theorem hasStrongDiameter_iff [DecidableEq V] {G : WeightedDigraph V} {S : Finset V} {d : ℕ} :
    G.HasStrongDiameter S d ↔ ∀ u ∈ S, ∀ v ∈ S, (G.restrict S).dist u v ≤ d :=
  Iff.rfl

/-- Definition 3.3 (`main.tex:402-404`): a directed graph `G` with positive edge lengths is a
`d`-clustered DAG if every strongly connected component of `G` has strong diameter at most `d`. -/
def IsClusteredDAG [DecidableEq V] (G : WeightedDigraph V) (d : ℕ) : Prop :=
  ∀ C : Finset V, (∃ u ∈ C, ∀ v, v ∈ C ↔ G.StronglyConnected u v) → G.HasStrongDiameter C d

/-- Characterization of `IsClusteredDAG`. -/
theorem isClusteredDAG_iff [DecidableEq V] {G : WeightedDigraph V} {d : ℕ} :
    G.IsClusteredDAG d ↔
      ∀ C : Finset V, (∃ u ∈ C, ∀ v, v ∈ C ↔ G.StronglyConnected u v) → G.HasStrongDiameter C d :=
  Iff.rfl

/-- A list of nonempty disjoint blocks partitioning `V` in topological order of `G`:
every edge of `G` goes from a block `blocks[i]` to a block `blocks[j]` with `i ≤ j`. -/
structure IsTopologicalBlockOrder [Fintype V] (G : WeightedDigraph V)
    (blocks : List (Finset V)) : Prop where
  /-- Every block in the list is nonempty. -/
  nonempty : ∀ C ∈ blocks, C.Nonempty
  /-- Blocks are pairwise disjoint. -/
  pairwise_disjoint : blocks.Pairwise Disjoint
  /-- Every vertex belongs to some block. -/
  covers : ∀ v : V, ∃ C ∈ blocks, v ∈ C
  /-- Every edge in `G` points weakly forward in the block order. -/
  topo : ∀ (i j : Fin blocks.length) {u v : V},
    u ∈ blocks[i] → v ∈ blocks[j] → G.Adj u v → i.1 ≤ j.1

/-- A topological ordering of the strongly connected components of `G`. -/
structure IsTopologicalSCCOrder [Fintype V] (G : WeightedDigraph V)
    (comps : List (Finset V)) : Prop extends IsTopologicalBlockOrder G comps where
  /-- Every block is a strongly connected component of `G`. -/
  is_scc : ∀ C ∈ comps, ∀ u ∈ C, ∀ v, v ∈ C ↔ G.StronglyConnected u v

/-- A `WeightedDigraph` hopset `H` for `G` with length slackness `α` and hopbound `β`
(Section 2, `main.tex:371`): distances do not decrease and `β`-hop distances in `G ∪ H`
are within factor `α` of `dist_G`. -/
structure IsHopset (G H : WeightedDigraph V) (α : ℝ) (β : ℕ) : Prop where
  /-- Hopset edges never decrease shortest-path distances. -/
  dist_le : ∀ u v : V, G.dist u v ≤ (G.union H).dist u v
  /-- `β`-hop distances in `G ∪ H` are at most `α · dist_G`. -/
  hopDist_le : ∀ u v : V,
    (((G.union H).hopDist β u v) : ℝ≥0∞) ≤ ENNReal.ofReal α * ((G.dist u v) : ℝ≥0∞)

/-- Under `IsHopset G H α β`, `(G.union H).dist = G.dist`. -/
theorem IsHopset.dist_union_eq {G H : WeightedDigraph V} {α : ℝ} {β : ℕ}
    (h : IsHopset G H α β) (u v : V) : (G.union H).dist u v = G.dist u v :=
  le_antisymm (dist_union_le_left G H u v) (h.dist_le u v)

/-- `IsHopset G H α β` implies `(G.union H).HasApproxHopbound α β`. -/
theorem IsHopset.hasApproxHopbound {G H : WeightedDigraph V} {α : ℝ} {β : ℕ}
    (h : IsHopset G H α β) : (G.union H).HasApproxHopbound α β := by
  intro u v
  rw [h.dist_union_eq u v]
  exact h.hopDist_le u v

/-- Reachability diameter of an unweighted `Digraph V` is at most `d` (Section 2,
`main.tex:363`): every reachable pair `(u, v)` admits a directed walk of at most `d` edges. -/
def HasReachabilityDiameter (G : Digraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ u v : V, (ofDigraph G).Reachable u v → (ofDigraph G).dist u v ≤ d

/-- Characterization of `HasReachabilityDiameter`. -/
theorem hasReachabilityDiameter_iff {G : Digraph V} [DecidableRel G.Adj] {d : ℕ} :
    HasReachabilityDiameter G d ↔
      ∀ u v : V, (ofDigraph G).Reachable u v → (ofDigraph G).dist u v ≤ d :=
  Iff.rfl

/-- An `h`-shortcut `H` for an unweighted `Digraph V` (Section 2, `main.tex:369`):
every edge of `H` is a reachable pair in `G`, and `G ⊔ H` has reachability diameter `≤ h`. -/
structure IsShortcut (G H : Digraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (h : ℕ) :
    Prop where
  /-- Every shortcut edge lies in the transitive closure of `G`. -/
  sub_tc : ∀ u v : V, H.Adj u v → Relation.ReflTransGen G.Adj u v
  /-- The augmented graph `G ⊔ H` has reachability diameter at most `h`. -/
  diam_le : HasReachabilityDiameter (G ⊔ H) h

/-- Shallow-graph hopset oracle `A₀` (Theorem 3.1, `main.tex:378`): given `α₀ ≥ 1` and any
weighted digraph `G₀` on `V` with `α₀`-approximate shortest path hopbound `lam * h`,
returns an `(α₀ * (1 + eps), h)`-hopset of size at most `a * |E(G₀)| + b`. -/
structure HopsetOracle (V : Type*) [Fintype V] (lam h : ℕ) (eps a b : ℝ) where
  /-- The oracle algorithm mapping `(α₀, G₀)` to a hopset `E'`. -/
  run : ℝ → WeightedDigraph V → WeightedDigraph V
  /-- Soundness: whenever `1 ≤ α₀` and `G₀` has `α₀`-approx hopbound `lam * h`,
  `run α₀ G₀` is an `(α₀ * (1 + eps), h)`-hopset for `G₀`. -/
  is_hopset : ∀ (α₀ : ℝ) (G₀ : WeightedDigraph V),
    1 ≤ α₀ → G₀.HasApproxHopbound α₀ (lam * h) →
    IsHopset G₀ (run α₀ G₀) (α₀ * (1 + eps)) h
  /-- Size guarantee: `|E(run α₀ G₀)| ≤ a * |E(G₀)| + b`. -/
  size_le : ∀ (α₀ : ℝ) (G₀ : WeightedDigraph V),
    1 ≤ α₀ → G₀.HasApproxHopbound α₀ (lam * h) →
    ((run α₀ G₀).edgeCount : ℝ) ≤ a * (G₀.edgeCount : ℝ) + b

/-- Shallow-graph shortcut oracle `A₀` (Corollary 3.2, `main.tex:391`): given any unweighted
digraph `G₀` on `V` with reachability diameter at most `lam * h`, returns an `h`-shortcut
of size at most `a * |E(G₀)| + b`. -/
structure ShortcutOracle (V : Type*) [Fintype V] (lam h : ℕ) (a b : ℝ) where
  /-- The oracle algorithm mapping `G₀` (represented as a unit-weighted digraph) to a shortcut
  edge set (also represented as a unit-weighted digraph). -/
  run : WeightedDigraph V → WeightedDigraph V
  /-- Soundness on unit-weighted digraphs of reachability diameter `≤ lam * h`. -/
  is_shortcut : ∀ (G₀ : Digraph V) [DecidableRel G₀.Adj],
    HasReachabilityDiameter G₀ (lam * h) →
    ∃ (_ : DecidableRel (run (ofDigraph G₀)).toDigraph.Adj),
      IsShortcut G₀ (run (ofDigraph G₀)).toDigraph h
  /-- Size guarantee: `|E(run (ofDigraph G₀))| ≤ a * |E(G₀)| + b`. -/
  size_le : ∀ (G₀ : Digraph V) [DecidableRel G₀.Adj],
    HasReachabilityDiameter G₀ (lam * h) →
    ((run (ofDigraph G₀)).edgeCount : ℝ) ≤ a * (digraphEdgeCount G₀ : ℝ) + b

end WeightedDigraph

end Papers.arxiv_2508_20302
