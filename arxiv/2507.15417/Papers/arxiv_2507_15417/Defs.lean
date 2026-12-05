module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dahoon Lee, Chenglin Fan, Euiwoong Lee,
   "1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP",
   arXiv:2507.15417, https://arxiv.org/abs/2507.15417. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Chromatic Correlation Clustering

This module defines the combinatorial objects of Dahoon Lee, Chenglin Fan, and Euiwoong Lee,
*1.64-Approximation for Chromatic Correlation Clustering via Chromatic Cluster LP*
(`arXiv:2507.15417`, Sections 1 and 2.3):

- `CCCLabel L`: the codomain `L ∪ {0, γ}` with the flat partial order `0 < c < γ` (Figure 1,
  `fig:order`, `main.tex:378-419`).
- `CCCInstance V L`: a complete edge-colored graph `φ : V × V → L ∪ {0, γ}` with
  `φ(u, v) = 0 ↔ u = v` (`main.tex:93`).
- `ChromaticClustering V L`: chromatic clusterings as symmetric binary functions
  (`main.tex:362-369`), together with `ColoredPartition V L`, `NonSingletonColoredPartition V L`,
  and the exact bijection `nonSingletonColoredPartitionEquiv` (repaired Proposition at
  `main.tex:362-369`; see `README.md` `## Formalization Notes`).
- `d0`, `d0K`, `obj`, `opt`, `IsOptimal`: Hamming row distances, the CCC disagreement objective,
  and Propositions `prop:obj`, `prop:obj_diff`, `prop:d0diff` (`main.tex:423-450`).
-/

public section

namespace Papers.arxiv_2507_15417

/-! ### Edge and clustering labels `L ∪ {0, γ}` with the flat poset order -/

/-- The codomain `L ∪ {0, γ}` for Chromatic Correlation Clustering binary functions:
`diag` represents `0` (diagonal pairs), `color c` represents color `c ∈ L`, and `neg`
represents the dissimilarity label `γ` (Figure 1, `main.tex:364-419`). -/
inductive CCCLabel (L : Type*) where
  /-- Diagonal label `0` for `(u, u)`. -/
  | diag : CCCLabel L
  /-- Positive color label `c ∈ L`. -/
  | color (c : L) : CCCLabel L
  /-- Negative / dissimilarity label `γ`. -/
  | neg : CCCLabel L
  deriving DecidableEq, Repr

namespace CCCLabel

/-- Whether a label is a positive color `c ∈ L`. -/
@[expose]
def isColor {L : Type*} : CCCLabel L → Bool
  | .color _ => true
  | _ => false

/-- The partial order on `L ∪ {0, γ}` from Figure 1 (`fig:order`, `main.tex:378-419`):
`diag < color c < neg` for all `c : L`, with distinct colors incomparable. -/
@[expose]
def le {L : Type*} : CCCLabel L → CCCLabel L → Prop
  | .diag, _ => True
  | .color c₁, .color c₂ => c₁ = c₂
  | .color _, .neg => True
  | .neg, .neg => True
  | _, _ => False

instance instLE {L : Type*} : LE (CCCLabel L) := ⟨CCCLabel.le⟩

instance instDecidableLE {L : Type*} [DecidableEq L] :
    DecidableRel (· ≤ · : CCCLabel L → CCCLabel L → Prop) := fun a b ↦ by
  cases a <;> cases b <;> dsimp [LE.le, CCCLabel.le] <;> infer_instance

instance instPartialOrder {L : Type*} : PartialOrder (CCCLabel L) where
  le := CCCLabel.le
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [CCCLabel.le]
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [CCCLabel.le]

/-- `diag` is the minimum element of `CCCLabel L`. -/
@[simp]
theorem diag_le {L : Type*} (a : CCCLabel L) : CCCLabel.diag ≤ a := by
  cases a <;> trivial

/-- `neg` is the maximum element of `CCCLabel L`. -/
@[simp]
theorem le_neg {L : Type*} (a : CCCLabel L) : a ≤ CCCLabel.neg := by
  cases a <;> trivial

/-- Characterization of `a ≤ color c`. -/
theorem le_color_iff {L : Type*} (a : CCCLabel L) (c : L) :
    a ≤ CCCLabel.color c ↔ a = CCCLabel.diag ∨ a = CCCLabel.color c := by
  cases a <;> simp [LE.le, CCCLabel.le]

/-- Characterization of `a < neg`. -/
theorem lt_neg_iff {L : Type*} (a : CCCLabel L) :
    a < CCCLabel.neg ↔ a ≠ CCCLabel.neg :=
  ⟨ne_of_lt, fun h ↦ lt_of_le_of_ne (le_neg a) h⟩

end CCCLabel

/-! ### CCC instances and chromatic clusterings as binary functions -/

/-- A Chromatic Correlation Clustering instance on vertex set `V` and color set `L`:
a symmetric coloring `φ : V → V → CCCLabel L` with `φ(u, v) = 0 ↔ u = v` (`main.tex:93`). -/
@[ext]
structure CCCInstance (V L : Type*) where
  /-- Pairwise edge label (`diag` on the diagonal, `color c` or `neg` off the diagonal). -/
  edge : V → V → CCCLabel L
  /-- Symmetry of edge labels. -/
  symm : ∀ u v, edge u v = edge v u
  /-- Diagonal characterization `φ(u, v) = 0 ↔ u = v`. -/
  eq_diag_iff : ∀ u v, edge u v = CCCLabel.diag ↔ u = v

namespace CCCInstance

/-- Diagonal pairs always carry `CCCLabel.diag`. -/
@[simp]
theorem edge_self {V L : Type*} (φ : CCCInstance V L) (u : V) :
    φ.edge u u = CCCLabel.diag :=
  (φ.eq_diag_iff u u).2 rfl

/-- Distinct pairs never carry `CCCLabel.diag`. -/
theorem edge_ne_diag {V L : Type*} (φ : CCCInstance V L) {u v : V} (h : u ≠ v) :
    φ.edge u v ≠ CCCLabel.diag :=
  fun h' ↦ h ((φ.eq_diag_iff u v).1 h')

/-- Row function `φ_v := φ(v, ·)` (`main.tex:424`). -/
@[expose]
def row {V L : Type*} (φ : CCCInstance V L) (v : V) : V → CCCLabel L :=
  φ.edge v

/-- Evaluation of `φ.row v` at `u`. -/
theorem row_apply {V L : Type*} (φ : CCCInstance V L) (v u : V) :
    φ.row v u = φ.edge v u := rfl

end CCCInstance

/-- A chromatic clustering represented as a symmetric binary function `Φ : V × V → L ∪ {0, γ}`
satisfying the axioms of Section 2.3 (`main.tex:362-369`):
1. `Φ(u, v) = 0 ↔ u = v`,
2. `Φ(u, v) = color c → ∀ w, w ≠ u → w ≠ v →
   Φ(u, w) = Φ(v, w) ∧ (Φ(u, w) = color c ∨ Φ(u, w) = γ)`. -/
@[ext]
structure ChromaticClustering (V L : Type*) where
  /-- Pairwise clustering value. -/
  val : V → V → CCCLabel L
  /-- Symmetry of the binary function. -/
  symm : ∀ u v, val u v = val v u
  /-- Diagonal condition `Φ(u, v) = 0 ↔ u = v`. -/
  eq_diag_iff : ∀ u v, val u v = CCCLabel.diag ↔ u = v
  /-- Chromatic transitivity / homogeneity condition (`main.tex:367`). -/
  color_trans : ∀ u v c, val u v = CCCLabel.color c →
    ∀ w, w ≠ u → w ≠ v →
      val u w = val v w ∧ (val u w = CCCLabel.color c ∨ val u w = CCCLabel.neg)

namespace ChromaticClustering

/-- Pointwise order `Φ₁ ≤ Φ₂` induced by the flat order on `CCCLabel L` (`main.tex:696`). -/
instance instPartialOrder {V L : Type*} : PartialOrder (ChromaticClustering V L) :=
  PartialOrder.lift (fun Φ (p : V × V) ↦ Φ.val p.1 p.2) (fun _ _ h ↦ by
    ext u v
    exact congrFun h (u, v))

/-- Pointwise characterization of `Φ₁ ≤ Φ₂`. -/
theorem le_iff {V L : Type*} (Φ₁ Φ₂ : ChromaticClustering V L) :
    Φ₁ ≤ Φ₂ ↔ ∀ u v, Φ₁.val u v ≤ Φ₂.val u v :=
  ⟨fun h u v ↦ h (u, v), fun h p ↦ h p.1 p.2⟩

/-- Diagonal entries are `0`. -/
@[simp]
theorem val_self {V L : Type*} (Φ : ChromaticClustering V L) (u : V) :
    Φ.val u u = CCCLabel.diag :=
  (Φ.eq_diag_iff u u).2 rfl

/-- Off-diagonal entries are never `0`. -/
theorem val_ne_diag {V L : Type*} (Φ : ChromaticClustering V L) {u v : V} (h : u ≠ v) :
    Φ.val u v ≠ CCCLabel.diag :=
  fun h' ↦ h ((Φ.eq_diag_iff u v).1 h')

/-- Row function `Φ_v := Φ(v, ·)` (`main.tex:424`). -/
@[expose]
def row {V L : Type*} (Φ : ChromaticClustering V L) (v : V) : V → CCCLabel L :=
  Φ.val v

/-- Evaluation of `Φ.row v` at `u`. -/
theorem row_apply {V L : Type*} (Φ : ChromaticClustering V L) (v u : V) :
    Φ.row v u = Φ.val v u := rfl

/-- Co-cluster relation: `u` and `v` lie in the same cluster iff `Φ(u, v) ≠ γ`. -/
def sameCluster {V L : Type*} (Φ : ChromaticClustering V L) (u v : V) : Prop :=
  Φ.val u v ≠ CCCLabel.neg

/-- Characterization of `sameCluster`. -/
theorem sameCluster_iff {V L : Type*} (Φ : ChromaticClustering V L) (u v : V) :
    Φ.sameCluster u v ↔ Φ.val u v ≠ CCCLabel.neg := Iff.rfl

instance instDecidableSameCluster {V L : Type*} [DecidableEq L]
    (Φ : ChromaticClustering V L) : DecidableRel Φ.sameCluster :=
  fun u v ↦ inferInstanceAs (Decidable (Φ.val u v ≠ CCCLabel.neg))

/-- Reflexivity of `sameCluster`. -/
theorem sameCluster_refl {V L : Type*} (Φ : ChromaticClustering V L) (u : V) :
    Φ.sameCluster u u := by
  simp [sameCluster]

/-- Symmetry of `sameCluster`. -/
theorem sameCluster_symm {V L : Type*} (Φ : ChromaticClustering V L) {u v : V}
    (h : Φ.sameCluster u v) : Φ.sameCluster v u := by
  simpa [sameCluster, Φ.symm u v] using h

/-- Transitivity of `sameCluster`. -/
theorem sameCluster_trans {V L : Type*} (Φ : ChromaticClustering V L) {u v w : V}
    (huv : Φ.sameCluster u v) (hvw : Φ.sameCluster v w) : Φ.sameCluster u w := by
  by_cases h1 : u = v
  · subst h1; exact hvw
  by_cases h2 : v = w
  · subst h2; exact huv
  by_cases h3 : u = w
  · subst h3; exact Φ.sameCluster_refl u
  cases hval : Φ.val u v with
  | diag => exact absurd hval (Φ.val_ne_diag h1)
  | neg => exact absurd hval huv
  | color c =>
    have htr := Φ.color_trans u v c hval w (Ne.symm h3) (Ne.symm h2)
    unfold sameCluster
    rw [htr.1]
    exact hvw

/-- Equivalence relation of co-membership in a cluster of `Φ`. -/
def clusterSetoid {V L : Type*} (Φ : ChromaticClustering V L) : Setoid V where
  r := Φ.sameCluster
  iseqv := ⟨Φ.sameCluster_refl, fun h ↦ Φ.sameCluster_symm h,
    fun h1 h2 ↦ Φ.sameCluster_trans h1 h2⟩

/-- Any two distinct pairs in the same cluster carry the same positive color. -/
theorem val_eq_of_sameCluster {V L : Type*} (Φ : ChromaticClustering V L)
    {u v x y : V} (huv : u ≠ v) (hxy : x ≠ y)
    (h1 : Φ.sameCluster u v) (h2 : Φ.sameCluster u x) (h3 : Φ.sameCluster u y) :
    Φ.val u v = Φ.val x y := by
  have haux : ∀ {a b c : V}, a ≠ b → a ≠ c → Φ.sameCluster a b → Φ.sameCluster a c →
      Φ.val a b = Φ.val a c := by
    intro a b c hab hac h_ab h_ac
    by_cases hbc : b = c
    · subst hbc; rfl
    cases hv : Φ.val a b with
    | diag => exact absurd hv (Φ.val_ne_diag hab)
    | neg => exact absurd hv h_ab
    | color col =>
      have ht := Φ.color_trans a b col hv c (Ne.symm hac) (Ne.symm hbc)
      rcases ht.2 with hcol | hneg
      · exact hcol.symm
      · exact absurd hneg h_ac
  by_cases hux : u = x
  · subst hux
    exact haux huv hxy h1 h3
  · have h_xy : Φ.sameCluster x y := Φ.sameCluster_trans (Φ.sameCluster_symm h2) h3
    calc Φ.val u v = Φ.val u x := haux huv hux h1 h2
      _ = Φ.val x u := Φ.symm u x
      _ = Φ.val x y := haux (Ne.symm hux) hxy (Φ.sameCluster_symm h2) h_xy

/-- The cluster `C ∈ Φ` containing vertex `u` (`main.tex:445-447`). -/
def clusterOf {V L : Type*} [Fintype V] [DecidableEq L]
    (Φ : ChromaticClustering V L) (u : V) : Finset V :=
  Finset.univ.filter (fun v ↦ Φ.sameCluster u v)

/-- Membership characterization for `clusterOf`. -/
@[simp]
theorem mem_clusterOf {V L : Type*} [Fintype V] [DecidableEq L]
    (Φ : ChromaticClustering V L) (u v : V) :
    v ∈ Φ.clusterOf u ↔ Φ.sameCluster u v := by
  simp [clusterOf]

/-- Every vertex belongs to its own cluster. -/
theorem self_mem_clusterOf {V L : Type*} [Fintype V] [DecidableEq L]
    (Φ : ChromaticClustering V L) (u : V) : u ∈ Φ.clusterOf u := by
  simp [Φ.sameCluster_refl]

/-- Every vertex's cluster is nonempty. -/
theorem clusterOf_nonempty {V L : Type*} [Fintype V] [DecidableEq L]
    (Φ : ChromaticClustering V L) (u : V) : (Φ.clusterOf u).Nonempty :=
  ⟨u, Φ.self_mem_clusterOf u⟩

/-- Clusters of two co-clustered vertices coincide. -/
theorem clusterOf_eq_of_mem {V L : Type*} [Fintype V] [DecidableEq L]
    (Φ : ChromaticClustering V L) {u v : V} (hv : v ∈ Φ.clusterOf u) :
    Φ.clusterOf v = Φ.clusterOf u := by
  ext w
  simp only [mem_clusterOf] at hv ⊢
  exact ⟨fun h ↦ Φ.sameCluster_trans hv h, fun h ↦ Φ.sameCluster_trans (Φ.sameCluster_symm hv) h⟩

/-- Distinct clusters are disjoint. -/
theorem clusterOf_disjoint_or_eq {V L : Type*} [Fintype V] [DecidableEq L]
    (Φ : ChromaticClustering V L) (u v : V) :
    Φ.clusterOf u = Φ.clusterOf v ∨ Disjoint (Φ.clusterOf u) (Φ.clusterOf v) := by
  by_cases h : v ∈ Φ.clusterOf u
  · exact Or.inl (Φ.clusterOf_eq_of_mem h).symm
  · right
    rw [Finset.disjoint_left]
    intro w hwu hwv
    apply h
    rw [mem_clusterOf] at hwu hwv ⊢
    exact Φ.sameCluster_trans hwu (Φ.sameCluster_symm hwv)

/-- The finite set of all clusters of `Φ` (`C ∈ Φ`, `main.tex:446`). -/
def clusters {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (Φ : ChromaticClustering V L) : Finset (Finset V) :=
  Finset.univ.image Φ.clusterOf

/-- Characterization of membership in `Φ.clusters`. -/
theorem mem_clusters_iff {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (Φ : ChromaticClustering V L) (C : Finset V) :
    C ∈ Φ.clusters ↔ ∃ u : V, Φ.clusterOf u = C := by
  simp [clusters]

/-- Every cluster `C ∈ Φ.clusters` is nonempty. -/
theorem nonempty_of_mem_clusters {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (Φ : ChromaticClustering V L) {C : Finset V} (hC : C ∈ Φ.clusters) : C.Nonempty := by
  rcases (Φ.mem_clusters_iff C).1 hC with ⟨u, rfl⟩
  exact ⟨u, Φ.self_mem_clusterOf u⟩

/-- Every cluster `C ∈ Φ.clusters` is a maximal subset with `C × C ⊆ Φ⁻¹(L ∪ {0})`
(`main.tex:445-447`). -/
theorem mem_clusters_iff_maximal {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (Φ : ChromaticClustering V L) (C : Finset V) :
    C ∈ Φ.clusters ↔
      C.Nonempty ∧
      (∀ u ∈ C, ∀ v ∈ C, Φ.val u v ≠ CCCLabel.neg) ∧
      (∀ D : Finset V, C ⊆ D → (∀ u ∈ D, ∀ v ∈ D, Φ.val u v ≠ CCCLabel.neg) → D = C) := by
  constructor
  · intro hC
    rcases (Φ.mem_clusters_iff C).1 hC with ⟨u₀, rfl⟩
    refine ⟨⟨u₀, Φ.self_mem_clusterOf u₀⟩, ?_, ?_⟩
    · intro u hu v hv
      rw [mem_clusterOf] at hu hv
      exact Φ.sameCluster_trans (Φ.sameCluster_symm hu) hv
    · intro D hCD hD
      apply Finset.Subset.antisymm _ hCD
      intro v hv
      rw [mem_clusterOf]
      exact hD u₀ (hCD (Φ.self_mem_clusterOf u₀)) v hv
  · rintro ⟨⟨u₀, hu₀⟩, hC, hmax⟩
    rw [mem_clusters_iff]
    refine ⟨u₀, ?_⟩
    have hsub : C ⊆ Φ.clusterOf u₀ := by
      intro v hv
      rw [mem_clusterOf]
      exact hC u₀ hu₀ v hv
    exact hmax (Φ.clusterOf u₀) hsub (fun u hu v hv ↦ by
      rw [mem_clusterOf] at hu hv
      exact Φ.sameCluster_trans (Φ.sameCluster_symm hu) hv)

/-- The color `Φ(S) = max Φ(C²)` of a nonempty subset `S` contained in a cluster `C ∈ Φ`
(`main.tex:448-450`): equals `diag` (`0`) when `C` is a singleton, and `color c` when `C` is a
non-singleton cluster of color `c`. -/
noncomputable def clusterLabel {V L : Type*}
    (Φ : ChromaticClustering V L) (u : V) : CCCLabel L := by
  classical
  exact if h : ∃ v : V, v ≠ u ∧ Φ.sameCluster u v then Φ.val u h.choose else CCCLabel.diag

/-- If `u ≠ v` are in the same cluster, then `Φ.clusterLabel u = Φ.val u v`. -/
theorem clusterLabel_eq_val {V L : Type*}
    (Φ : ChromaticClustering V L) {u v : V} (huv : u ≠ v) (h : Φ.sameCluster u v) :
    Φ.clusterLabel u = Φ.val u v := by
  classical
  have hex : ∃ w : V, w ≠ u ∧ Φ.sameCluster u w := ⟨v, huv.symm, h⟩
  unfold clusterLabel
  rw [dite_eq_left hex]
  exact Φ.val_eq_of_sameCluster hex.choose_spec.1.symm huv hex.choose_spec.2
    (Φ.sameCluster_refl u) h

/-- For a singleton cluster `{u}`, `Φ.clusterLabel u = diag`. -/
theorem clusterLabel_eq_diag_of_card_eq_one {V L : Type*} [Fintype V] [DecidableEq L]
    (Φ : ChromaticClustering V L) {u : V} (hcard : (Φ.clusterOf u).card = 1) :
    Φ.clusterLabel u = CCCLabel.diag := by
  classical
  have hno : ¬ ∃ v : V, v ≠ u ∧ Φ.sameCluster u v := by
    rintro ⟨v, hvu, huv⟩
    have hsub : ({u, v} : Finset V) ⊆ Φ.clusterOf u := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Φ.self_mem_clusterOf x
      · exact (Φ.mem_clusterOf u x).2 huv
    have h2 : 2 ≤ (Φ.clusterOf u).card := by
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hvu.symm).symm
        _ ≤ (Φ.clusterOf u).card := Finset.card_le_card hsub
    omega
  simp [clusterLabel, hno]

/-- `Φ.clusterLabel u` is invariant across vertices in the same cluster. -/
theorem clusterLabel_eq_of_sameCluster {V L : Type*}
    (Φ : ChromaticClustering V L) {u v : V} (h : Φ.sameCluster u v) :
    Φ.clusterLabel u = Φ.clusterLabel v := by
  by_cases huv : u = v
  · subst huv; rfl
  · rw [Φ.clusterLabel_eq_val huv h, Φ.clusterLabel_eq_val (Ne.symm huv) (Φ.sameCluster_symm h),
      Φ.symm]

/-- For a non-singleton cluster, `Φ.clusterLabel u` is a positive color `color c`. -/
theorem exists_color_clusterLabel_of_two_le_card {V L : Type*} [Fintype V] [DecidableEq L]
    (Φ : ChromaticClustering V L) {u : V} (hcard : 2 ≤ (Φ.clusterOf u).card) :
    ∃ c : L, Φ.clusterLabel u = CCCLabel.color c := by
  classical
  have hne : ((Φ.clusterOf u).erase u).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h1 : (Φ.clusterOf u).card - 1 = 0 := by
      rw [← Finset.card_erase_of_mem (Φ.self_mem_clusterOf u), hemp, Finset.card_empty]
    omega
  rcases hne with ⟨v, hv⟩
  have hvu : v ≠ u := (Finset.mem_erase.1 hv).1
  have huv : Φ.sameCluster u v := (Φ.mem_clusterOf u v).1 (Finset.mem_erase.1 hv).2
  rw [Φ.clusterLabel_eq_val hvu.symm huv]
  cases hval : Φ.val u v with
  | diag => exact absurd hval (Φ.val_ne_diag hvu.symm)
  | neg => exact absurd hval huv
  | color c => exact ⟨c, rfl⟩

/-- `Φ.clusterLabel u` is the maximum of `Φ(x, y)` over `(x, y) ∈ (clusterOf u)²`
(`main.tex:449`). -/
theorem val_le_clusterLabel {V L : Type*} [Fintype V] [DecidableEq L]
    (Φ : ChromaticClustering V L) {u x y : V}
    (hx : x ∈ Φ.clusterOf u) (hy : y ∈ Φ.clusterOf u) :
    Φ.val x y ≤ Φ.clusterLabel u := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [mem_clusterOf] at hx hy
    have hxy_same : Φ.sameCluster x y := Φ.sameCluster_trans (Φ.sameCluster_symm hx) hy
    rw [Φ.clusterLabel_eq_of_sameCluster hx, Φ.clusterLabel_eq_val hxy hxy_same]

/-- Every vertex has `clusterLabel` strictly below `γ`. -/
theorem clusterLabel_ne_neg {V L : Type*}
    (Φ : ChromaticClustering V L) (u : V) :
    Φ.clusterLabel u ≠ CCCLabel.neg := by
  classical
  by_cases h : ∃ v : V, v ≠ u ∧ Φ.sameCluster u v
  · rcases h with ⟨v, hvu, huv⟩
    rw [Φ.clusterLabel_eq_val hvu.symm huv]
    exact huv
  · unfold clusterLabel
    rw [dite_eq_right h]
    simp

/-- The trivial all-singleton chromatic clustering (`Φ(u, v) = γ` for `u ≠ v`). -/
def allSingletons (V L : Type*) [DecidableEq V] : ChromaticClustering V L where
  val u v := if u = v then CCCLabel.diag else CCCLabel.neg
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  eq_diag_iff u v := by
    by_cases h : u = v <;> simp [h]
  color_trans u v c h := by
    by_cases huv : u = v <;> simp [huv] at h

/-- Evaluation of `allSingletons` on any pair `(u, v)`. -/
theorem allSingletons_val {V L : Type*} [DecidableEq V] (u v : V) :
    (allSingletons V L).val u v = if u = v then CCCLabel.diag else CCCLabel.neg := by
  unfold allSingletons; rfl

/-- Construct a `ChromaticClustering` from a partition and color assignment on all clusters. -/
def ofPartitionColor {V L : Type*} [DecidableEq V]
    (part : V → Finset V) (color : V → L)
    (hself : ∀ u, u ∈ part u)
    (heq : ∀ u v, v ∈ part u → part v = part u)
    (hcol : ∀ u v, v ∈ part u → color v = color u) : ChromaticClustering V L where
  val u v := if u = v then CCCLabel.diag else if v ∈ part u then CCCLabel.color (color u)
    else CCCLabel.neg
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, Ne.symm huv, ↓reduceIte]
      by_cases hvu : v ∈ part u
      · have huv' : u ∈ part v := by rw [heq u v hvu]; exact hself u
        simp [hvu, huv', hcol u v hvu]
      · have huv' : u ∉ part v := fun h ↦ by
          have h1 : part u = part v := heq v u h
          exact hvu (h1.symm ▸ hself v)
        simp [hvu, huv']
  eq_diag_iff u v := by
    by_cases huv : u = v
    · simp [huv]
    · by_cases hvu : v ∈ part u <;> simp [huv, hvu]
  color_trans u v c h w hwu hwv := by
    have huv : u ≠ v := by intro heq'; subst heq'; simp at h
    simp only [huv, ↓reduceIte] at h
    split_ifs at h with hvu
    · injection h with hcu
      subst hcu
      simp only [Ne.symm hwu, Ne.symm hwv, ↓reduceIte, heq u v hvu, hcol u v hvu]
      by_cases hwu' : w ∈ part u <;> simp [hwu']

/-- Construct a `ChromaticClustering` from a single monochromatic cluster of color `c` on `V`. -/
def singleCluster (V : Type*) {L : Type*} [DecidableEq V] (c : L) : ChromaticClustering V L where
  val u v := if u = v then CCCLabel.diag else CCCLabel.color c
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · simp [h, Ne.symm h]
  eq_diag_iff u v := by
    by_cases h : u = v <;> simp [h]
  color_trans u v c' h w hwu hwv := by
    by_cases huv : u = v
    · simp [huv] at h
    · simp only [huv, ↓reduceIte, CCCLabel.color.injEq] at h
      subst h
      simp [Ne.symm hwu, Ne.symm hwv]

/-- Construct a `ChromaticClustering` from pairwise-disjoint colored clusters covering a subset of
`V` (leaving uncovered vertices as singletons). -/
noncomputable def ofDisjointClusters {V L : Type*} [DecidableEq V]
    (cs : Finset (Finset V × L))
    (hdisj : ∀ p₁ ∈ cs, ∀ p₂ ∈ cs, p₁ ≠ p₂ → Disjoint p₁.1 p₂.1) :
    ChromaticClustering V L where
  val u v :=
    if u = v then CCCLabel.diag
    else if h : ∃ p ∈ cs, u ∈ p.1 ∧ v ∈ p.1 then CCCLabel.color (Classical.choose h).2
    else CCCLabel.neg
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, Ne.symm huv, ↓reduceIte]
      by_cases h : ∃ p ∈ cs, u ∈ p.1 ∧ v ∈ p.1
      · have h' : ∃ p ∈ cs, v ∈ p.1 ∧ u ∈ p.1 := by
          rcases h with ⟨p, hp, hu, hv⟩; exact ⟨p, hp, hv, hu⟩
        rw [dite_eq_left h, dite_eq_left h']
        congr 1
        have hp1 := Classical.choose_spec h
        have hp2 := Classical.choose_spec h'
        have heq : Classical.choose h = Classical.choose h' := by
          by_contra hne
          exact Finset.disjoint_left.1 (hdisj _ hp1.1 _ hp2.1 hne) hp1.2.1 hp2.2.2
        rw [heq]
      · have h' : ¬ ∃ p ∈ cs, v ∈ p.1 ∧ u ∈ p.1 := by
          rintro ⟨p, hp, hv, hu⟩; exact h ⟨p, hp, hu, hv⟩
        rw [dite_eq_right h, dite_eq_right h']
  eq_diag_iff u v := by
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      split_ifs <;> simp
  color_trans u v c h w hwu hwv := by
    have huv : u ≠ v := by intro heq; subst heq; simp at h
    simp only [huv, ↓reduceIte] at h
    split_ifs at h with huv_mem
    · injection h with hc
      subst hc
      have hp := Classical.choose_spec huv_mem
      set p := Classical.choose huv_mem
      simp only [Ne.symm hwu, Ne.symm hwv, ↓reduceIte]
      by_cases hwp : w ∈ p.1
      · have huw : ∃ q ∈ cs, u ∈ q.1 ∧ w ∈ q.1 := ⟨p, hp.1, hp.2.1, hwp⟩
        have hvw : ∃ q ∈ cs, v ∈ q.1 ∧ w ∈ q.1 := ⟨p, hp.1, hp.2.2, hwp⟩
        rw [dite_eq_left huw, dite_eq_left hvw]
        have hq1 := Classical.choose_spec huw
        have hq2 := Classical.choose_spec hvw
        have heq1 : Classical.choose huw = p := by
          by_contra hne
          exact Finset.disjoint_left.1 (hdisj _ hq1.1 _ hp.1 hne) hq1.2.1 hp.2.1
        have heq2 : Classical.choose hvw = p := by
          by_contra hne
          exact Finset.disjoint_left.1 (hdisj _ hq2.1 _ hp.1 hne) hq2.2.1 hp.2.2
        simp [heq1, heq2]
      · have huw : ¬ ∃ q ∈ cs, u ∈ q.1 ∧ w ∈ q.1 := by
          rintro ⟨q, hq, huq, hwq⟩
          have heq : q = p := by
            by_contra hne
            exact Finset.disjoint_left.1 (hdisj _ hq _ hp.1 hne) huq hp.2.1
          exact hwp (heq ▸ hwq)
        have hvw : ¬ ∃ q ∈ cs, v ∈ q.1 ∧ w ∈ q.1 := by
          rintro ⟨q, hq, hvq, hwq⟩
          have heq : q = p := by
            by_contra hne
            exact Finset.disjoint_left.1 (hdisj _ hq _ hp.1 hne) hvq hp.2.2
          exact hwp (heq ▸ hwq)
        rw [dite_eq_right huw, dite_eq_right hvw]
        simp

/-- Evaluation of `ofDisjointClusters` on distinct vertices in a cluster `(S, c) ∈ cs`. -/
theorem ofDisjointClusters_val_of_mem {V L : Type*} [DecidableEq V]
    (cs : Finset (Finset V × L))
    (hdisj : ∀ p₁ ∈ cs, ∀ p₂ ∈ cs, p₁ ≠ p₂ → Disjoint p₁.1 p₂.1)
    {S : Finset V} {c : L} (hSc : (S, c) ∈ cs) {u v : V} (huv : u ≠ v)
    (hu : u ∈ S) (hv : v ∈ S) :
    (ofDisjointClusters cs hdisj).val u v = CCCLabel.color c := by
  have hex : ∃ p ∈ cs, u ∈ p.1 ∧ v ∈ p.1 := ⟨(S, c), hSc, hu, hv⟩
  change (if u = v then _ else _) = _
  rw [ite_eq_right (fun h ↦ absurd h huv), dite_eq_left hex]
  congr 1
  have hp := Classical.choose_spec hex
  have heq : Classical.choose hex = (S, c) := by
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj _ hp.1 _ hSc hne) hp.2.1 hu
  rw [heq]

/-- Evaluation of `ofDisjointClusters` when no cluster contains both `u` and `v`. -/
theorem ofDisjointClusters_val_of_not_mem {V L : Type*} [DecidableEq V]
    (cs : Finset (Finset V × L))
    (hdisj : ∀ p₁ ∈ cs, ∀ p₂ ∈ cs, p₁ ≠ p₂ → Disjoint p₁.1 p₂.1)
    {u v : V} (huv : u ≠ v) (hno : ∀ p ∈ cs, ¬ (u ∈ p.1 ∧ v ∈ p.1)) :
    (ofDisjointClusters cs hdisj).val u v = CCCLabel.neg := by
  have hne : ¬ ∃ p ∈ cs, u ∈ p.1 ∧ v ∈ p.1 := by
    rintro ⟨p, hp, h⟩; exact hno p hp h
  change (if u = v then _ else _) = _
  rw [ite_eq_right (fun h ↦ absurd h huv), dite_eq_right hne]

end ChromaticClustering

/-! ### Partition representations and Proposition at `main.tex:362-369` -/

/-- A raw colored partition `(𝒞, Φ : 𝒞 → L)` where every cluster (including singletons) carries
a color in `L` (`main.tex:94`). -/
@[ext]
structure ColoredPartition (V L : Type*) [DecidableEq V] where
  /-- The partition `𝒞` of `V`. -/
  parts : Finset (Finset V)
  /-- Every cluster is nonempty. -/
  nonempty : ∀ C ∈ parts, C.Nonempty
  /-- Clusters cover `V`. -/
  cover : ∀ v : V, ∃ C ∈ parts, v ∈ C
  /-- Distinct clusters are disjoint. -/
  disjoint : ∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → Disjoint C₁ C₂
  /-- Color assigned to each cluster in `parts`. -/
  color : ∀ C : Finset V, C ∈ parts → L

/-- A non-singleton-colored partition of `V`: every cluster of cardinality `≥ 2` carries a color
in `L`, while singleton clusters are uncolored (matching `main.tex:449` and `main.tex:762`).
This is the exact domain of the bijection with `ChromaticClustering V L`. -/
@[ext]
structure NonSingletonColoredPartition (V L : Type*) [DecidableEq V] where
  /-- The partition `𝒞` of `V`. -/
  parts : Finset (Finset V)
  /-- Every cluster is nonempty. -/
  nonempty : ∀ C ∈ parts, C.Nonempty
  /-- Clusters cover `V`. -/
  cover : ∀ v : V, ∃ C ∈ parts, v ∈ C
  /-- Distinct clusters are disjoint. -/
  disjoint : ∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → Disjoint C₁ C₂
  /-- Color assigned to each non-singleton cluster (`2 ≤ C.card`). -/
  color : ∀ C : Finset V, C ∈ parts → 2 ≤ C.card → L

/-- Forgetful map from a raw `ColoredPartition` to `ChromaticClustering` (forgets singleton
colors). -/
noncomputable def ColoredPartition.toChromaticClustering {V L : Type*} [DecidableEq V]
    [DecidableEq L] (P : ColoredPartition V L) : ChromaticClustering V L :=
  ChromaticClustering.ofDisjointClusters
    (P.parts.attach.image fun C ↦ (C.1, P.color C.1 C.2))
    (by
      intro p₁ hp₁ p₂ hp₂ hne
      rcases Finset.mem_image.1 hp₁ with ⟨C₁, _, rfl⟩
      rcases Finset.mem_image.1 hp₂ with ⟨C₂, _, rfl⟩
      have hCne : C₁.1 ≠ C₂.1 := by
        intro heq; apply hne
        have hsub : C₁ = C₂ := Subtype.ext heq
        subst hsub; rfl
      exact P.disjoint C₁.1 C₁.2 C₂.1 C₂.2 hCne)

/-- Convert a `NonSingletonColoredPartition` to its binary-function `ChromaticClustering`. -/
noncomputable def NonSingletonColoredPartition.toChromaticClustering {V L : Type*} [DecidableEq V]
    [DecidableEq L] (P : NonSingletonColoredPartition V L) : ChromaticClustering V L :=
  ChromaticClustering.ofDisjointClusters
    ((P.parts.filter fun C ↦ 2 ≤ C.card).attach.image fun C ↦
      have hC := Finset.mem_filter.1 C.2
      (C.1, P.color C.1 hC.1 hC.2))
    (by
      intro p₁ hp₁ p₂ hp₂ hne
      rcases Finset.mem_image.1 hp₁ with ⟨C₁, _, rfl⟩
      rcases Finset.mem_image.1 hp₂ with ⟨C₂, _, rfl⟩
      have hCne : C₁.1 ≠ C₂.1 := by
        intro heq; apply hne
        have hsub : C₁ = C₂ := Subtype.ext heq
        subst hsub; rfl
      exact P.disjoint C₁.1 (Finset.mem_filter.1 C₁.2).1 C₂.1 (Finset.mem_filter.1 C₂.2).1 hCne)

/-- Evaluation of `P.toChromaticClustering` on distinct vertices in a cluster `C ∈ P.parts`. -/
theorem NonSingletonColoredPartition.toChromaticClustering_val_of_mem {V L : Type*}
    [DecidableEq V] [DecidableEq L] (P : NonSingletonColoredPartition V L)
    {C : Finset V} (hC : C ∈ P.parts) (hcard : 2 ≤ C.card)
    {u v : V} (huv : u ≠ v) (hu : u ∈ C) (hv : v ∈ C) :
    P.toChromaticClustering.val u v = CCCLabel.color (P.color C hC hcard) := by
  unfold toChromaticClustering
  refine ChromaticClustering.ofDisjointClusters_val_of_mem _ _ ?_ huv hu hv
  rw [Finset.mem_image]
  exact ⟨⟨C, Finset.mem_filter.2 ⟨hC, hcard⟩⟩, Finset.mem_attach _ _, rfl⟩

/-- Convert a binary-function `ChromaticClustering` to its `NonSingletonColoredPartition`. -/
noncomputable def ChromaticClustering.toNonSingletonColoredPartition {V L : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq L]
    (Φ : ChromaticClustering V L) : NonSingletonColoredPartition V L where
  parts := Φ.clusters
  nonempty _ hC := Φ.nonempty_of_mem_clusters hC
  cover v := ⟨Φ.clusterOf v, (Φ.mem_clusters_iff _).2 ⟨v, rfl⟩, Φ.self_mem_clusterOf v⟩
  disjoint C₁ h₁ C₂ h₂ hne := by
    rcases (Φ.mem_clusters_iff C₁).1 h₁ with ⟨u, rfl⟩
    rcases (Φ.mem_clusters_iff C₂).1 h₂ with ⟨v, rfl⟩
    rcases Φ.clusterOf_disjoint_or_eq u v with heq | hdisj
    · exact absurd heq hne
    · exact hdisj
  color C hC hcard :=
    have hne := Φ.nonempty_of_mem_clusters hC
    have hCeq : Φ.clusterOf hne.choose = C := by
      rcases (Φ.mem_clusters_iff C).1 hC with ⟨v, rfl⟩
      exact Φ.clusterOf_eq_of_mem hne.choose_spec
    have h2 : 2 ≤ (Φ.clusterOf hne.choose).card := hCeq.symm ▸ hcard
    Classical.choose (Φ.exists_color_clusterLabel_of_two_le_card h2)

/-- Exact one-to-one correspondence between `NonSingletonColoredPartition V L` and
`ChromaticClustering V L` (repaired Proposition "Chromatic Clustering as a Binary Function",
`main.tex:362-369`; see `README.md` `## Formalization Notes` for singleton clusters). -/
noncomputable def nonSingletonColoredPartitionEquiv {V L : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq L] :
    NonSingletonColoredPartition V L ≃ ChromaticClustering V L where
  toFun := NonSingletonColoredPartition.toChromaticClustering
  invFun := ChromaticClustering.toNonSingletonColoredPartition
  left_inv P := by
    set Φ := P.toChromaticClustering
    have hcluster : ∀ u : V, Φ.clusterOf u = Classical.choose (P.cover u) := by
      intro u
      have hu := Classical.choose_spec (P.cover u)
      ext v
      simp only [ChromaticClustering.mem_clusterOf, ChromaticClustering.sameCluster]
      by_cases huv : u = v
      · subst huv; simp [hu.2]
      · constructor
        · intro hne
          by_contra hvnot
          have hneg : Φ.val u v = CCCLabel.neg := by
            dsimp only [Φ, NonSingletonColoredPartition.toChromaticClustering]
            refine ChromaticClustering.ofDisjointClusters_val_of_not_mem _ _ huv ?_
            intro p hp ⟨hup, hvp⟩
            rcases Finset.mem_image.1 hp with ⟨C, _, rfl⟩
            have hCmem : C.1 ∈ P.parts := (Finset.mem_filter.1 C.2).1
            have hCeq : C.1 = Classical.choose (P.cover u) := by
              by_contra hCne
              exact Finset.disjoint_left.1 (P.disjoint _ hCmem _ hu.1 hCne) hup hu.2
            exact hvnot (hCeq ▸ hvp)
          exact hne hneg
        · intro hv
          have hcard : 2 ≤ (Classical.choose (P.cover u)).card := by
            calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
              _ ≤ (Classical.choose (P.cover u)).card := Finset.card_le_card (by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact hu.2
                · exact hv)
          rw [P.toChromaticClustering_val_of_mem hu.1 hcard huv hu.2 hv]
          simp
    have hEqParts : Φ.clusters = P.parts := by
      ext C
      rw [Φ.mem_clusters_iff]
      constructor
      · rintro ⟨u, rfl⟩
        rw [hcluster u]
        exact (Classical.choose_spec (P.cover u)).1
      · intro hC
        rcases P.nonempty C hC with ⟨u, huC⟩
        refine ⟨u, ?_⟩
        rw [hcluster u]
        have hu := Classical.choose_spec (P.cover u)
        by_contra hne
        exact Finset.disjoint_left.1 (P.disjoint _ hu.1 _ hC hne) hu.2 huC
    have hcolor_eq : ∀ (C : Finset V) (hC1 : C ∈ Φ.clusters) (hC2 : C ∈ P.parts)
        (hc : 2 ≤ C.card), Φ.toNonSingletonColoredPartition.color C hC1 hc = P.color C hC2 hc := by
      intro C hC1 hC2 hc
      dsimp only [ChromaticClustering.toNonSingletonColoredPartition]
      set hne := Φ.nonempty_of_mem_clusters hC1
      set u := hne.choose
      have huC : u ∈ C := hne.choose_spec
      have hCeq : Φ.clusterOf u = C := by
        rcases (Φ.mem_clusters_iff C).1 hC1 with ⟨w, rfl⟩
        exact Φ.clusterOf_eq_of_mem huC
      have h2 : 2 ≤ (Φ.clusterOf u).card := hCeq.symm ▸ hc
      have hspec := Classical.choose_spec (Φ.exists_color_clusterLabel_of_two_le_card h2)
      have hv_ex : (C.erase u).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have : C.card - 1 = 0 := by rw [← Finset.card_erase_of_mem huC, hemp, Finset.card_empty]
        omega
      rcases hv_ex with ⟨v, hv⟩
      have hvu : v ≠ u := (Finset.mem_erase.1 hv).1
      have hvC : v ∈ C := (Finset.mem_erase.1 hv).2
      have huv_same : Φ.sameCluster u v := by
        rw [← Φ.mem_clusterOf, hCeq]; exact hvC
      have hlbl := Φ.clusterLabel_eq_val hvu.symm huv_same
      have hval := P.toChromaticClustering_val_of_mem hC2 hc hvu.symm huC hvC
      exact CCCLabel.color.inj (hspec.symm.trans (hlbl.trans hval))
    cases P with
    | mk parts nonempty cover disjoint color =>
      have hsub : ∀ {P₁ P₂ : NonSingletonColoredPartition V L},
          P₁.parts = P₂.parts →
          (∀ C (h₁ : C ∈ P₁.parts) (h₂ : C ∈ P₂.parts) (hc : 2 ≤ C.card),
            P₁.color C h₁ hc = P₂.color C h₂ hc) → P₁ = P₂ := by
        rintro ⟨p₁, _, _, _, c₁⟩ ⟨p₂, _, _, _, c₂⟩ hp hc
        dsimp only at hp hc
        subst hp
        congr 1
        funext C h hcard
        exact hc C h h hcard
      exact hsub hEqParts hcolor_eq
  right_inv Φ := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hsame : Φ.sameCluster u v
      · have hC : Φ.clusterOf u ∈ Φ.toNonSingletonColoredPartition.parts :=
          (Φ.mem_clusters_iff _).2 ⟨u, rfl⟩
        have hcard : 2 ≤ (Φ.clusterOf u).card := by
          calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
            _ ≤ (Φ.clusterOf u).card := Finset.card_le_card (by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hxu | hxv
              · rw [hxu]; exact Φ.self_mem_clusterOf u
              · rw [hxv]; exact (Φ.mem_clusterOf u v).2 hsame)
        rw [Φ.toNonSingletonColoredPartition.toChromaticClustering_val_of_mem hC hcard huv
          (Φ.self_mem_clusterOf u) ((Φ.mem_clusterOf u v).2 hsame)]
        dsimp only [ChromaticClustering.toNonSingletonColoredPartition]
        set hne := Φ.nonempty_of_mem_clusters hC
        set u₀ := hne.choose
        have hu0C : u₀ ∈ Φ.clusterOf u := hne.choose_spec
        have hCeq0 : Φ.clusterOf u₀ = Φ.clusterOf u := Φ.clusterOf_eq_of_mem hu0C
        have h2 : 2 ≤ (Φ.clusterOf u₀).card := hCeq0.symm ▸ hcard
        have hcl := Classical.choose_spec (Φ.exists_color_clusterLabel_of_two_le_card h2)
        have hlbl : Φ.clusterLabel u₀ = Φ.val u v := by
          rw [Φ.clusterLabel_eq_of_sameCluster (Φ.sameCluster_symm ((Φ.mem_clusterOf _ _).1 hu0C))]
          exact Φ.clusterLabel_eq_val huv hsame
        exact hcl.symm.trans hlbl
      · dsimp only [NonSingletonColoredPartition.toChromaticClustering]
        refine (ChromaticClustering.ofDisjointClusters_val_of_not_mem _ _ huv ?_).trans ?_
        · intro p hp ⟨hup, hvp⟩
          rcases Finset.mem_image.1 hp with ⟨C, _, rfl⟩
          have hCmem : C.1 ∈ Φ.clusters := (Finset.mem_filter.1 C.2).1
          rcases (Φ.mem_clusters_iff C.1).1 hCmem with ⟨w, hw⟩
          have huw : u ∈ Φ.clusterOf w := hw.symm ▸ hup
          have hvw : v ∈ Φ.clusterOf w := hw.symm ▸ hvp
          rw [Φ.mem_clusterOf] at huw hvw
          exact hsame (Φ.sameCluster_trans (Φ.sameCluster_symm huw) hvw)
        · by_contra hne
          exact hsame (Ne.symm hne)

/-! ### Row Hamming distances `d₀`, `d₀^K` and objective identities (`main.tex:423-443`) -/

/-- Hamming distance `d₀(f, g) := |{v ∈ V | f(v) ≠ g(v)}|` (`main.tex:426-428`). -/
@[expose]
def d0 {V R : Type*} [Fintype V] [DecidableEq R] (f g : V → R) : ℕ :=
  (Finset.univ.filter (fun v ↦ f v ≠ g v)).card

/-- Filter-cardinality characterization of `d0`. -/
theorem d0_eq_card_filter {V R : Type*} [Fintype V] [DecidableEq R] (f g : V → R) :
    d0 f g = (Finset.univ.filter (fun v ↦ f v ≠ g v)).card := rfl

/-- Weighted Hamming distance `d₀^K(f, g) := d₀(f, g) + |{v ∈ V \ K | f(v) ≠ g(v)}|`
(`main.tex:426-428`). -/
def d0K {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
    (K : Finset V) (f g : V → R) : ℕ :=
  d0 f g + ((Finset.univ \ K).filter (fun v ↦ f v ≠ g v)).card

/-- Indicator-sum expansion of `d0` over `ℕ`. -/
theorem d0_eq_sum_ite_nat {V R : Type*} [Fintype V] [DecidableEq R] (f g : V → R) :
    d0 f g = ∑ v : V, if f v ≠ g v then 1 else 0 := by
  unfold d0
  rw [Finset.card_filter]

/-- Indicator-sum expansion of `d0` over `ℝ`. -/
theorem d0_eq_sum_ite {V R : Type*} [Fintype V] [DecidableEq R] (f g : V → R) :
    (d0 f g : ℝ) = ∑ v : V, if f v ≠ g v then (1 : ℝ) else 0 := by
  rw [d0_eq_sum_ite_nat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

/-- Symmetry of `d0`. -/
theorem d0_comm {V R : Type*} [Fintype V] [DecidableEq R] (f g : V → R) :
    d0 f g = d0 g f := by
  simp only [d0, ne_comm]

/-- Triangle inequality for `d0`. -/
theorem d0_triangle {V R : Type*} [Fintype V] [DecidableEq R] (f g h : V → R) :
    d0 f h ≤ d0 f g + d0 g h := by
  classical
  have hsub : Finset.univ.filter (fun v ↦ f v ≠ h v) ⊆
      Finset.univ.filter (fun v ↦ f v ≠ g v) ∪ Finset.univ.filter (fun v ↦ g v ≠ h v) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
    by_contra hnot
    push Not at hnot
    exact hv (hnot.1.trans hnot.2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Decomposition of `d0K` into interior `K` (weight 1) and exterior `V \ K` (weight 2). -/
theorem d0K_eq_add_two_mul {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
    (K : Finset V) (f g : V → R) :
    d0K K f g = (K.filter (fun v ↦ f v ≠ g v)).card +
      2 * ((Finset.univ \ K).filter (fun v ↦ f v ≠ g v)).card := by
  have hunion : Finset.univ.filter (fun v ↦ f v ≠ g v) =
      K.filter (fun v ↦ f v ≠ g v) ∪ (Finset.univ \ K).filter (fun v ↦ f v ≠ g v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
    by_cases hv : v ∈ K <;> simp [hv]
  have hdisj : Disjoint (K.filter (fun v ↦ f v ≠ g v))
      ((Finset.univ \ K).filter (fun v ↦ f v ≠ g v)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 h1).1
  unfold d0K d0
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  omega

/-- Upper bound `d0K K f g ≤ 2 * d0 f g`. -/
theorem d0K_le_two_mul_d0 {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
    (K : Finset V) (f g : V → R) : d0K K f g ≤ 2 * d0 f g := by
  unfold d0K d0
  have hsub : (Finset.univ \ K).filter (fun v ↦ f v ≠ g v) ⊆
      Finset.univ.filter (fun v ↦ f v ≠ g v) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.2
  have hle := Finset.card_le_card hsub
  omega

/-- Proposition `prop:d0diff` (`main.tex:440-443`):
`d₀(f, g) - d₀(f, h) = |{v | g(v) ≠ f(v) = h(v)}| - |{v | g(v) = f(v) ≠ h(v)}|`. -/
theorem d0_sub_d0 {V R : Type*} [Fintype V] [DecidableEq R] (f g h : V → R) :
    (d0 f g : ℤ) - (d0 f h : ℤ) =
      ((Finset.univ.filter (fun v ↦ g v ≠ f v ∧ f v = h v)).card : ℤ) -
      ((Finset.univ.filter (fun v ↦ g v = f v ∧ f v ≠ h v)).card : ℤ) := by
  classical
  have h1 : Finset.univ.filter (fun v ↦ f v ≠ g v) =
      Finset.univ.filter (fun v ↦ g v ≠ f v ∧ f v = h v) ∪
      Finset.univ.filter (fun v ↦ f v ≠ g v ∧ f v ≠ h v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hfh : f v = h v <;> simp [hfh, ne_comm]
  have h2 : Finset.univ.filter (fun v ↦ f v ≠ h v) =
      Finset.univ.filter (fun v ↦ g v = f v ∧ f v ≠ h v) ∪
      Finset.univ.filter (fun v ↦ f v ≠ g v ∧ f v ≠ h v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hfg : f v = g v <;> simp [hfg]
  have hd1 : Disjoint (Finset.univ.filter (fun v ↦ g v ≠ f v ∧ f v = h v))
      (Finset.univ.filter (fun v ↦ f v ≠ g v ∧ f v ≠ h v)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter] at hv1 hv2
    exact hv2.2.2 hv1.2.2
  have hd2 : Disjoint (Finset.univ.filter (fun v ↦ g v = f v ∧ f v ≠ h v))
      (Finset.univ.filter (fun v ↦ f v ≠ g v ∧ f v ≠ h v)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter] at hv1 hv2
    exact hv2.2.1 hv1.2.1.symm
  unfold d0
  rw [h1, Finset.card_union_of_disjoint hd1, h2, Finset.card_union_of_disjoint hd2]
  push_cast
  ring

/-- The ordered-pair disagreement count `∑ u, d0 (φ.row u) (Φ.row u)` is always even. -/
theorem even_sum_d0 {V L : Type*} [Fintype V] [DecidableEq L]
    (φ : CCCInstance V L) (Φ : ChromaticClustering V L) :
    Even (∑ u : V, d0 (φ.row u) (Φ.row u)) := by
  classical
  let S : Finset (V × V) := Finset.univ.filter (fun p ↦ φ.edge p.1 p.2 ≠ Φ.val p.1 p.2)
  have hsum : ∑ u : V, d0 (φ.row u) (Φ.row u) = S.card := by
    have h1 : S.card = ∑ p : V × V, if φ.edge p.1 p.2 ≠ Φ.val p.1 p.2 then 1 else 0 := by
      rw [Finset.card_filter]
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [d0_eq_sum_ite_nat]
    rfl
  rw [hsum]
  have hno_diag : ∀ p ∈ S, p.1 ≠ p.2 := by
    intro p hp heq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [heq, φ.edge_self, Φ.val_self] at hp
    exact hp rfl
  have hsymm : ∀ p ∈ S, p.swap ∈ S := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢
    rw [φ.symm, Φ.symm]
    exact hp
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let Slt := S.filter (fun p ↦ e p.1 < e p.2)
  let Sgt := S.filter (fun p ↦ e p.2 < e p.1)
  have hunion : S = Slt ∪ Sgt := by
    ext p
    simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases lt_or_gt_of_ne (fun h ↦ hno_diag p hp (e.injective h)) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hcard_eq : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [Slt, Sgt, Finset.mem_filter, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hsymm p hp.1, hp.2⟩
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro p hp
      simp only [Sgt, Finset.mem_filter] at hp
      exact ⟨p.swap, by simp [Slt, hsymm p hp.1, hp.2], Prod.swap_swap p⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
  exact ⟨Sgt.card, rfl⟩

/-- The CCC disagreement objective `obj(Φ)` (`eq:disagreement_CCC`, `main.tex:96-98` and
Proposition `prop:obj`, `main.tex:431-434`): the number of unordered pairs `{u, v}` on which
`φ(u, v) ≠ Φ(u, v)`, computed as `(∑ u, d₀(φ_u, Φ_u)) / 2`. -/
def obj {V L : Type*} [Fintype V] [DecidableEq L]
    (φ : CCCInstance V L) (Φ : ChromaticClustering V L) : ℕ :=
  (∑ u : V, d0 (φ.row u) (Φ.row u)) / 2

/-- Proposition `prop:obj` (`main.tex:431-434`): `obj(Φ) = (1 / 2) ∑_{u ∈ V} d₀(φ_u, Φ_u)`. -/
theorem obj_eq_half_sum_d0 {V L : Type*} [Fintype V] [DecidableEq L]
    (φ : CCCInstance V L) (Φ : ChromaticClustering V L) :
    (obj φ Φ : ℝ) = (1 / 2 : ℝ) * ∑ u : V, (d0 (φ.row u) (Φ.row u) : ℝ) := by
  rcases even_sum_d0 φ Φ with ⟨k, hk⟩
  have hobj : obj φ Φ = k := by
    unfold obj
    rw [hk]
    omega
  rw [hobj, ← Nat.cast_sum, hk]
  push_cast
  ring

/-- `2 * obj(Φ) = ∑ u, d0(φ_u, Φ_u)` as natural numbers. -/
theorem two_mul_obj {V L : Type*} [Fintype V] [DecidableEq L]
    (φ : CCCInstance V L) (Φ : ChromaticClustering V L) :
    2 * obj φ Φ = ∑ u : V, d0 (φ.row u) (Φ.row u) := by
  rcases even_sum_d0 φ Φ with ⟨k, hk⟩
  unfold obj
  rw [hk]
  omega

/-- Equivalent ordered-pair formula for `2 * obj(Φ)`. -/
theorem two_mul_obj_eq_sum_ite {V L : Type*} [Fintype V] [DecidableEq L]
    (φ : CCCInstance V L) (Φ : ChromaticClustering V L) :
    (2 * obj φ Φ : ℝ) =
      ∑ u : V, ∑ v : V, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0 := by
  rw [← Nat.cast_ofNat, ← Nat.cast_mul, two_mul_obj, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [d0_eq_sum_ite]
  rfl

/-- Proposition `prop:obj_diff` (`main.tex:435-439`): if `Φ¹` and `Φ²` agree on all pairs
`(u, v)` with `u ∉ K ∧ v ∉ K`, then
`obj(Φ¹) - obj(Φ²) = (1 / 2) ∑_{u ∈ K} (d₀^K(φ_u, Φ¹_u) - d₀^K(φ_u, Φ²_u))`. -/
theorem obj_sub_obj_of_diff_subset {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (φ : CCCInstance V L) (Φ₁ Φ₂ : ChromaticClustering V L) (K : Finset V)
    (hdiff : ∀ u v, Φ₁.val u v ≠ Φ₂.val u v → u ∈ K ∨ v ∈ K) :
    (obj φ Φ₁ : ℝ) - (obj φ Φ₂ : ℝ) =
      (1 / 2 : ℝ) * ∑ u ∈ K, ((d0K K (φ.row u) (Φ₁.row u) : ℝ) -
        (d0K K (φ.row u) (Φ₂.row u) : ℝ)) := by
  have hpair : ∀ (Φ : ChromaticClustering V L),
      (∑ u : V, (d0 (φ.row u) (Φ.row u) : ℝ)) =
        (∑ u ∈ K, (d0K K (φ.row u) (Φ.row u) : ℝ)) +
        ∑ u ∈ Finset.univ \ K, ∑ v ∈ Finset.univ \ K,
          if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0 := by
    intro Φ
    have hsplit : ∀ u : V, (d0 (φ.row u) (Φ.row u) : ℝ) =
        (∑ v ∈ K, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) +
        (∑ v ∈ Finset.univ \ K, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) := by
      intro u
      rw [d0_eq_sum_ite]
      change (∑ v : V, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) = _
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ K)]
    have hsum_split : ∑ u : V, (d0 (φ.row u) (Φ.row u) : ℝ) =
        (∑ u ∈ K, (d0 (φ.row u) (Φ.row u) : ℝ)) +
        (∑ u ∈ Finset.univ \ K, (d0 (φ.row u) (Φ.row u) : ℝ)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ K)]
    have hsym : ∑ u ∈ Finset.univ \ K, ∑ v ∈ K, (if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) =
        ∑ u ∈ K, ∑ v ∈ Finset.univ \ K, (if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [φ.symm u v, Φ.symm u v]
    have hd0K : ∀ u ∈ K, (d0K K (φ.row u) (Φ.row u) : ℝ) =
        (d0 (φ.row u) (Φ.row u) : ℝ) +
        ∑ v ∈ Finset.univ \ K, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0 := by
      intro u _
      unfold d0K
      rw [Nat.cast_add, Finset.card_filter, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      change ((if φ.edge u v ≠ Φ.val u v then 1 else 0 : ℕ) : ℝ) = _
      split_ifs <;> simp
    have houter : ∑ u ∈ Finset.univ \ K, (d0 (φ.row u) (Φ.row u) : ℝ) =
        (∑ u ∈ K, ∑ v ∈ Finset.univ \ K, if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0) +
        ∑ u ∈ Finset.univ \ K, ∑ v ∈ Finset.univ \ K,
          if φ.edge u v ≠ Φ.val u v then (1 : ℝ) else 0 := by
      rw [Finset.sum_congr rfl (fun u _ ↦ hsplit u), Finset.sum_add_distrib, hsym]
    rw [hsum_split, houter, Finset.sum_congr rfl hd0K, Finset.sum_add_distrib]
    ring
  have hout : ∑ u ∈ Finset.univ \ K, ∑ v ∈ Finset.univ \ K,
      (if φ.edge u v ≠ Φ₁.val u v then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.univ \ K, ∑ v ∈ Finset.univ \ K,
      (if φ.edge u v ≠ Φ₂.val u v then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have heq : Φ₁.val u v = Φ₂.val u v := by
      by_contra hne
      rcases hdiff u v hne with h | h
      · exact (Finset.mem_sdiff.1 hu).2 h
      · exact (Finset.mem_sdiff.1 hv).2 h
    rw [heq]
  rw [obj_eq_half_sum_d0, obj_eq_half_sum_d0, hpair Φ₁, hpair Φ₂, hout, Finset.sum_sub_distrib]
  ring

/-- The optimal CCC objective value `opt(φ)` over all chromatic clusterings (`main.tex:94-99`). -/
noncomputable def opt {V L : Type*} [Fintype V] [DecidableEq L] (φ : CCCInstance V L) : ℕ :=
  sInf (Set.range (obj φ))

/-- Every chromatic clustering has objective at least `opt φ`. -/
theorem opt_le_obj {V L : Type*} [Fintype V] [DecidableEq L]
    (φ : CCCInstance V L) (Φ : ChromaticClustering V L) :
    opt φ ≤ obj φ Φ :=
  Nat.sInf_le ⟨Φ, rfl⟩

/-- A chromatic clustering `Φ*` is optimal for `φ` if `obj φ Φ* ≤ obj φ Φ'` for all `Φ'`. -/
@[expose]
def IsOptimal {V L : Type*} [Fintype V] [DecidableEq L]
    (φ : CCCInstance V L) (Φ : ChromaticClustering V L) : Prop :=
  ∀ Φ' : ChromaticClustering V L, obj φ Φ ≤ obj φ Φ'

/-- An optimal clustering achieves `obj φ Φ = opt φ`. -/
theorem IsOptimal.obj_eq_opt {V L : Type*} [Fintype V] [DecidableEq L]
    {φ : CCCInstance V L} {Φ : ChromaticClustering V L} (h : IsOptimal φ Φ) :
    obj φ Φ = opt φ := by
  apply le_antisymm _ (opt_le_obj φ Φ)
  exact le_csInf ⟨obj φ Φ, Φ, rfl⟩ (by rintro _ ⟨Φ', rfl⟩; exact h Φ')

/-- Every finite CCC instance admits an optimal chromatic clustering. -/
theorem exists_isOptimal {V L : Type*} [Fintype V] [DecidableEq L]
    (φ : CCCInstance V L) : ∃ Φ : ChromaticClustering V L, IsOptimal φ Φ := by
  classical
  have hne : (Set.range (obj φ)).Nonempty :=
    ⟨obj φ (ChromaticClustering.allSingletons V L), _, rfl⟩
  have hmem : opt φ ∈ Set.range (obj φ) := Nat.sInf_mem hne
  rcases hmem with ⟨Φ, hΦ⟩
  exact ⟨Φ, fun Φ' ↦ hΦ.symm ▸ opt_le_obj φ Φ'⟩

end Papers.arxiv_2507_15417
