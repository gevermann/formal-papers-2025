module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Ben-Ameur, Harmender Gahlawat,
   Alessandro Maddaloni, "Hunting a rabbit: complexity, approximability and some
   characterizations", arXiv:2502.15982, https://arxiv.org/abs/2502.15982, DOI:
   https://doi.org/10.1016/j.tcs.2026.115946. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15982.GraphOperations
public import Papers.arxiv_2502_15982.OneHunterSimple

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Characterization of 1-Hunterwin Graphs with Loops (`arXiv:2502.15982`, Section 6)

Formalizes the forbidden-subgraph characterization of `1`-hunterwin finite symmetric graphs with
optional self-loops via the bipartite double lift `bipartiteLift` and the simple-graph
characterization in `OneHunterSimple`:
- `HasForbiddenOneHunterSubgraph D hD`: `looplessSimpleGraph D hD` has a cycle, or `D` has two
  connected loops (`HasTwoConnectedLoops D`), or `D` contains one of `forbidH1`, `forbidH2`,
  `forbidH3`, `forbidH4`;
- `huntingNumber_le_one_iff_not_hasForbidden` and `huntingNumber_eq_one_iff_not_hasForbidden`,
  together with exact hunting numbers for `forbidH1`..`forbidH4` (`= 2`) and a `1`-hunterwin
  looped witness `loopedPathThree`.
-/

public section

namespace Papers.arxiv_2502_15982

/-! ### Section 1: Underlying Simple Graph, Loops, and Subdigraph Containment -/

/-- The underlying loopless simple graph of a symmetric digraph `D`. -/
def looplessSimpleGraph {V : Type*} (D : Digraph V) (hD : D.IsSymmetric) : SimpleGraph V where
  Adj u v := u ≠ v ∧ D.Adj u v
  symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, hD hadj⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma looplessSimpleGraph_def {V : Type*} (D : Digraph V) (hD : D.IsSymmetric) :
    looplessSimpleGraph D hD =
      { Adj := fun u v ↦ u ≠ v ∧ D.Adj u v
        symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, hD hadj⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  rfl

@[simp]
lemma looplessSimpleGraph_adj {V : Type*} (D : Digraph V) (hD : D.IsSymmetric) (u v : V) :
    (looplessSimpleGraph D hD).Adj u v ↔ u ≠ v ∧ D.Adj u v := by
  rfl

lemma looplessSimpleGraph_toDigraph_le {V : Type*} (D : Digraph V) (hD : D.IsSymmetric) :
    (looplessSimpleGraph D hD).toDigraph ≤ D := fun _ _ h ↦
  ((looplessSimpleGraph_adj D hD _ _).mp ((SimpleGraph.toDigraph_adj _ _ _).mp h)).2

/-- Predicate that vertex `v` has a self-loop in `D`. -/
def HasLoop {V : Type*} (D : Digraph V) (v : V) : Prop := D.Adj v v

lemma hasLoop_def {V : Type*} (D : Digraph V) (v : V) : HasLoop D v = D.Adj v v := by
  rfl

@[simp]
lemma hasLoop_iff {V : Type*} (D : Digraph V) (v : V) : HasLoop D v ↔ D.Adj v v := by
  rfl

/-- Predicate that `D` contains two distinct vertices with self-loops connected by a walk. -/
def HasTwoConnectedLoops {V : Type*} (D : Digraph V) : Prop :=
  ∃ a b : V, a ≠ b ∧ D.Adj a a ∧ D.Adj b b ∧ ∃ _ : TauCeti.ArrowWalk D.AdjHom a b, True

lemma hasTwoConnectedLoops_def {V : Type*} (D : Digraph V) :
    HasTwoConnectedLoops D =
      ∃ a b : V, a ≠ b ∧ D.Adj a a ∧ D.Adj b b ∧
        ∃ _ : TauCeti.ArrowWalk D.AdjHom a b, True := by
  rfl

lemma hasTwoConnectedLoops_iff {V : Type*} (D : Digraph V) :
    HasTwoConnectedLoops D ↔
      ∃ a b : V, a ≠ b ∧ D.Adj a a ∧ D.Adj b b ∧
        ∃ _ : TauCeti.ArrowWalk D.AdjHom a b, True := by
  rfl

private lemma reachable_loopless_of_reflTransGen {V : Type*} {D : Digraph V}
    (hD : D.IsSymmetric) {a b : V} (h : Relation.ReflTransGen D.Adj a b) :
    (looplessSimpleGraph D hD).Reachable a b := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl a
  | @tail c d _ hcd ih =>
    by_cases heq : c = d
    · rwa [← heq]
    · exact ih.trans
        (SimpleGraph.Adj.reachable ((looplessSimpleGraph_adj D hD c d).mpr ⟨heq, hcd⟩))

private lemma reflTransGen_of_walk_loopless {V : Type*} {D : Digraph V} (hD : D.IsSymmetric)
    {a b : V} (w : (looplessSimpleGraph D hD).Walk a b) : Relation.ReflTransGen D.Adj a b := by
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons hadj _ ih =>
    exact Relation.ReflTransGen.head ((looplessSimpleGraph_adj D hD _ _).mp hadj).2 ih

/-- For symmetric `D`, `HasTwoConnectedLoops D` is equivalent to having two distinct looped
vertices in the same connected component of `looplessSimpleGraph D hD`. -/
theorem hasTwoConnectedLoops_iff_reachable {V : Type*} {D : Digraph V} (hD : D.IsSymmetric) :
    HasTwoConnectedLoops D ↔
      ∃ a b : V, a ≠ b ∧ D.Adj a a ∧ D.Adj b b ∧ (looplessSimpleGraph D hD).Reachable a b := by
  constructor
  · rintro ⟨a, b, hab, ha, hb, p, _⟩
    have hrt : Relation.ReflTransGen D.Adj a b :=
      (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := D)).mp ⟨p⟩
    exact ⟨a, b, hab, ha, hb, reachable_loopless_of_reflTransGen hD hrt⟩
  · rintro ⟨a, b, hab, ha, hb, ⟨w⟩⟩
    have hrt : Relation.ReflTransGen D.Adj a b := reflTransGen_of_walk_loopless hD w
    obtain ⟨p⟩ := (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := D)).mpr hrt
    exact ⟨a, b, hab, ha, hb, p, trivial⟩

/-- Predicate that `H` embeds as a subdigraph of `D` via an injective arc-preserving map. -/
def IsSubdigraphCopy {U V : Type*} (H : Digraph U) (D : Digraph V) : Prop :=
  ∃ f : U → V, Function.Injective f ∧ ∀ u v, H.Adj u v → D.Adj (f u) (f v)

lemma isSubdigraphCopy_def {U V : Type*} (H : Digraph U) (D : Digraph V) :
    IsSubdigraphCopy H D =
      ∃ f : U → V, Function.Injective f ∧ ∀ u v, H.Adj u v → D.Adj (f u) (f v) := by
  rfl

@[simp]
lemma isSubdigraphCopy_iff {U V : Type*} (H : Digraph U) (D : Digraph V) :
    IsSubdigraphCopy H D ↔
      ∃ f : U → V, Function.Injective f ∧ ∀ u v, H.Adj u v → D.Adj (f u) (f v) := by
  rfl

/-- A loopless simple graph `H` has a subdigraph copy in symmetric `D` if and only if
`looplessSimpleGraph D hD` is not `H`-free. -/
theorem isSubdigraphCopy_toDigraph_iff {U V : Type*} {H : SimpleGraph U} {D : Digraph V}
    (hD : D.IsSymmetric) :
    IsSubdigraphCopy H.toDigraph D ↔ ¬ H.Free (looplessSimpleGraph D hD) := by
  rw [isSubdigraphCopy_iff, SimpleGraph.not_free]
  constructor
  · rintro ⟨f, hinj, hmap⟩
    refine ⟨⟨⟨f, fun hadj ↦ (looplessSimpleGraph_adj D hD _ _).mpr ⟨fun heq ↦
      H.ne_of_adj hadj (hinj heq), hmap _ _ ((SimpleGraph.toDigraph_adj _ _ _).mpr hadj)⟩⟩,
      hinj⟩⟩
  · rintro ⟨φ⟩
    exact ⟨φ, φ.injective, fun u v huv ↦
      ((looplessSimpleGraph_adj D hD _ _).mp
        (φ.toHom.map_adj ((SimpleGraph.toDigraph_adj _ _ _).mp huv))).2⟩

/-! ### Section 2: Forbidden Subgraphs `H₁, H₂, H₃, H₄` -/

/-- Forbidden graph `H₁`: the loopless `3`-spider (`10` vertices). -/
def forbidH1 : Digraph (Option (Σ _ : Fin 3, Fin 3)) := spiderThree.toDigraph

lemma forbidH1_def : forbidH1 = spiderThree.toDigraph := by
  rfl

@[simp]
lemma forbidH1_adj (u v : Option (Σ _ : Fin 3, Fin 3)) :
    forbidH1.Adj u v ↔ spiderThree.Adj u v := by
  rfl

lemma forbidH1_isSymmetric : forbidH1.IsSymmetric := spiderThree.isSymmetric_toDigraph

/-- Forbidden graph `H₂`: center `0`, legs `0-1-2-3`, `0-4-5-6`, `0-7-8`, and loop `8-8`. -/
def forbidH2 : Digraph (Fin 9) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨
    s(u, v) = s(0, 7) ∨ s(u, v) = s(7, 8) ∨ s(u, v) = s(8, 8)

lemma forbidH2_def :
    forbidH2 =
      ⟨fun u v ↦
        s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
        s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨
        s(u, v) = s(0, 7) ∨ s(u, v) = s(7, 8) ∨ s(u, v) = s(8, 8)⟩ := by
  rfl

@[simp]
lemma forbidH2_adj (u v : Fin 9) :
    forbidH2.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨
      s(u, v) = s(0, 7) ∨ s(u, v) = s(7, 8) ∨ s(u, v) = s(8, 8) := by
  rfl

lemma forbidH2_isSymmetric : forbidH2.IsSymmetric := fun u v h ↦ by
  simpa [Sym2.eq_swap] using h

/-- Forbidden graph `H₃`: center `0`, legs `0-1-2-3`, `0-4-5-6`, `0-7`, and loop `7-7`. -/
def forbidH3 : Digraph (Fin 8) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨
    s(u, v) = s(0, 7) ∨ s(u, v) = s(7, 7)

lemma forbidH3_def :
    forbidH3 =
      ⟨fun u v ↦
        s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
        s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨
        s(u, v) = s(0, 7) ∨ s(u, v) = s(7, 7)⟩ := by
  rfl

@[simp]
lemma forbidH3_adj (u v : Fin 8) :
    forbidH3.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨
      s(u, v) = s(0, 7) ∨ s(u, v) = s(7, 7) := by
  rfl

lemma forbidH3_isSymmetric : forbidH3.IsSymmetric := fun u v h ↦ by
  simpa [Sym2.eq_swap] using h

/-- Forbidden graph `H₄`: center `0`, legs `0-1-2-3`, `0-4-5-6`, and loop `0-0`. -/
def forbidH4 : Digraph (Fin 7) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨
    s(u, v) = s(0, 0)

lemma forbidH4_def :
    forbidH4 =
      ⟨fun u v ↦
        s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
        s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨
        s(u, v) = s(0, 0)⟩ := by
  rfl

@[simp]
lemma forbidH4_adj (u v : Fin 7) :
    forbidH4.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨
      s(u, v) = s(0, 0) := by
  rfl

lemma forbidH4_isSymmetric : forbidH4.IsSymmetric := fun u v h ↦ by
  simpa [Sym2.eq_swap] using h

/-- Forbidden-subgraph condition for `1`-hunterwin symmetric graphs with optional loops. -/
def HasForbiddenOneHunterSubgraph {V : Type*} (D : Digraph V) (hD : D.IsSymmetric) : Prop :=
  ¬ (looplessSimpleGraph D hD).IsAcyclic ∨
    HasTwoConnectedLoops D ∨
    IsSubdigraphCopy forbidH1 D ∨
    IsSubdigraphCopy forbidH2 D ∨
    IsSubdigraphCopy forbidH3 D ∨
    IsSubdigraphCopy forbidH4 D

lemma hasForbiddenOneHunterSubgraph_def {V : Type*} (D : Digraph V) (hD : D.IsSymmetric) :
    HasForbiddenOneHunterSubgraph D hD =
      (¬ (looplessSimpleGraph D hD).IsAcyclic ∨
        HasTwoConnectedLoops D ∨
        IsSubdigraphCopy forbidH1 D ∨
        IsSubdigraphCopy forbidH2 D ∨
        IsSubdigraphCopy forbidH3 D ∨
        IsSubdigraphCopy forbidH4 D) := by
  rfl

lemma hasForbiddenOneHunterSubgraph_iff {V : Type*} (D : Digraph V) (hD : D.IsSymmetric) :
    HasForbiddenOneHunterSubgraph D hD ↔
      ¬ (looplessSimpleGraph D hD).IsAcyclic ∨
        HasTwoConnectedLoops D ∨
        IsSubdigraphCopy forbidH1 D ∨
        IsSubdigraphCopy forbidH2 D ∨
        IsSubdigraphCopy forbidH3 D ∨
        IsSubdigraphCopy forbidH4 D := by
  rfl

/-! ### Section 3: Forward Direction (`HasForbiddenOneHunterSubgraph → B_D` Obstruction) -/

private def walkPrefix {X : Type*} (H : SimpleGraph X) (g : ℕ → X) :
    ∀ k : ℕ, (∀ j < k, H.Adj (g j) (g (j + 1))) → H.Walk (g 0) (g k)
  | 0, _ => SimpleGraph.Walk.nil
  | k + 1, hadj =>
    (walkPrefix H g k fun j hj ↦ hadj j (by omega)).concat (hadj k (lt_add_one k))

private lemma length_walkPrefix {X : Type*} (H : SimpleGraph X) (g : ℕ → X) (k : ℕ)
    (hadj : ∀ j < k, H.Adj (g j) (g (j + 1))) :
    (walkPrefix H g k hadj).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [walkPrefix, ih]

private lemma getVert_concat {X : Type*} {H : SimpleGraph X} :
    ∀ {u v w : X} (p : H.Walk u v) (h : H.Adj v w) (i : ℕ), i ≤ p.length + 1 →
      (p.concat h).getVert i = if i ≤ p.length then p.getVert i else w
  | _, _, _, SimpleGraph.Walk.nil, h, i, hi => by
    cases i with
    | zero => rfl
    | succ i =>
      have : i = 0 := by simp at hi; omega
      subst this; rfl
  | _, _, _, SimpleGraph.Walk.cons _ p', h, i, hi => by
    cases i with
    | zero => rfl
    | succ i =>
      simp only [SimpleGraph.Walk.concat_cons, SimpleGraph.Walk.getVert_cons_succ,
        SimpleGraph.Walk.length_cons, Nat.succ_le_succ_iff] at hi ⊢
      exact getVert_concat p' h i hi

private lemma getVert_walkPrefix {X : Type*} (H : SimpleGraph X) (g : ℕ → X) (k : ℕ)
    (hadj : ∀ j < k, H.Adj (g j) (g (j + 1))) (i : ℕ) (hi : i ≤ k) :
    (walkPrefix H g k hadj).getVert i = g i := by
  induction k generalizing i with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rfl
  | succ k ih =>
    simp only [walkPrefix]
    rw [getVert_concat _ _ i (by rw [length_walkPrefix]; exact hi), length_walkPrefix]
    by_cases hik : i ≤ k
    · simp [hik, ih _ i hik]
    · obtain rfl : i = k + 1 := by omega
      simp [hik]

private lemma exists_isCycle_of_seq {X : Type*} (H : SimpleGraph X) {n : ℕ} (hn : 3 ≤ n)
    (g : ℕ → X) (hg0 : g n = g 0) (hginj : Set.InjOn g {i | i < n})
    (hgadj : ∀ i < n, H.Adj (g i) (g (i + 1))) :
    ¬ H.IsAcyclic := by
  let p : H.Walk (g 0) (g n) := walkPrefix H g n hgadj
  let c : H.Walk (g 0) (g 0) := p.copy rfl hg0
  have hc_len : c.length = n := by
    simp [c, p, length_walkPrefix]
  have hc_tail_len : c.tail.length = n - 1 := by
    rw [SimpleGraph.Walk.length_tail, hc_len]
  have hc_tail_inj : Set.InjOn c.tail.getVert {i | i ≤ c.tail.length} := by
    intro i hi j hj hij
    change i ≤ c.tail.length at hi
    change j ≤ c.tail.length at hj
    rw [hc_tail_len] at hi hj
    rw [SimpleGraph.Walk.getVert_tail, SimpleGraph.Walk.getVert_tail] at hij
    simp only [c, SimpleGraph.Walk.getVert_copy] at hij
    have hi1 : i + 1 ≤ n := by omega
    have hj1 : j + 1 ≤ n := by omega
    rw [getVert_walkPrefix H g n hgadj (i + 1) hi1,
      getVert_walkPrefix H g n hgadj (j + 1) hj1] at hij
    have key : ∀ a ≤ n - 1, g (a + 1) = g (if a + 1 < n then a + 1 else 0) := fun a ha ↦ by
      split_ifs with hlt
      · rfl
      · obtain rfl : a + 1 = n := by omega
        exact hg0
    rw [key i hi, key j hj] at hij
    have hidx := hginj (by dsimp; split_ifs <;> omega) (by dsimp; split_ifs <;> omega) hij
    split_ifs at hidx with h1 h2 <;> omega
  have hpath : c.tail.IsPath := (SimpleGraph.Walk.IsPath.getVert_injOn_iff c.tail).mp hc_tail_inj
  have hcyc : c.IsCycle :=
    SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hpath, by rw [hc_len]; exact hn⟩
  exact SimpleGraph.not_isAcyclic_iff_exists_isCycle.mpr ⟨g 0, c, hcyc⟩

private def sumSide {V : Type*} (b : Bool) (v : V) : V ⊕ V :=
  if b then Sum.inr v else Sum.inl v

private lemma sumSide_inj {V : Type*} {b₁ b₂ : Bool} {v₁ v₂ : V}
    (h : sumSide b₁ v₁ = sumSide b₂ v₂) : b₁ = b₂ ∧ v₁ = v₂ := by
  cases b₁ <;> cases b₂ <;> simp only [sumSide, Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨rfl, Sum.inl.inj h⟩
  · cases h
  · cases h
  · exact ⟨rfl, Sum.inr.inj h⟩

private lemma bipartiteLift_adj_sumSide_flip {V : Type*} {D : Digraph V} (hD : D.IsSymmetric)
    (b : Bool) (u v : V) :
    (bipartiteLift D).Adj (sumSide b u) (sumSide (!b) v) ↔ D.Adj u v := by
  cases b
  · simp [sumSide]
  · simp only [sumSide, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bipartiteLift_adj_inr_inl]
    exact ⟨fun h ↦ hD h, fun h ↦ hD h⟩

private lemma decide_succ_mod_two (i : ℕ) :
    decide ((i + 1) % 2 = 1) = !decide (i % 2 = 1) := by
  by_cases h : i % 2 = 0
  · simp [h, show (i + 1) % 2 = 1 by omega]
  · simp [show i % 2 = 1 by omega, show (i + 1) % 2 = 0 by omega]

private lemma not_isAcyclic_bipartiteLift_of_not_isAcyclic {V : Type*} {D : Digraph V}
    (hD : D.IsSymmetric) (h : ¬ (looplessSimpleGraph D hD).IsAcyclic) :
    ¬ (bipartiteLift D).IsAcyclic := by
  obtain ⟨v₀, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp h
  set k := c.length
  have hk3 : 3 ≤ k := hc.three_le_length
  have hadj_mod : ∀ i : ℕ, D.Adj (c.getVert (i % k)) (c.getVert ((i + 1) % k)) := fun i ↦ by
    have hi : i % k < k := Nat.mod_lt i (by omega)
    have hstep := c.adj_getVert_succ hi
    have hD_step : D.Adj (c.getVert (i % k)) (c.getVert (i % k + 1)) :=
      ((looplessSimpleGraph_adj D hD _ _).mp hstep).2
    have hadd : (i + 1) % k = (i % k + 1) % k := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]
    by_cases hwrap : i % k + 1 < k
    · rwa [hadd, Nat.mod_eq_of_lt hwrap]
    · have heq : i % k + 1 = k := by omega
      have h0 : (i + 1) % k = 0 := by rw [hadd, heq, Nat.mod_self]
      have hlen : c.getVert k = c.getVert 0 := c.getVert_length.trans c.getVert_zero.symm
      have hk_step : c.getVert (i % k + 1) = c.getVert k := congrArg c.getVert heq
      rw [h0, ← hlen, ← hk_step]
      exact hD_step
  by_cases heven : k % 2 = 0
  · refine exists_isCycle_of_seq (bipartiteLift D) hk3
      (fun i ↦ sumSide (decide (i % 2 = 1)) (c.getVert (i % k))) ?_ ?_ ?_
    · simp [heven, Nat.mod_self]
    · intro i hi j hj hij
      obtain ⟨_, hv⟩ := sumSide_inj hij
      change i < k at hi
      change j < k at hj
      rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
      exact hc.getVert_injOn' (by dsimp; omega) (by dsimp; omega) hv
    · intro i _
      rw [decide_succ_mod_two, bipartiteLift_adj_sumSide_flip hD]
      exact hadj_mod i
  · have hk2 : 3 ≤ 2 * k := by omega
    refine exists_isCycle_of_seq (bipartiteLift D) hk2
      (fun i ↦ sumSide (decide (i % 2 = 1)) (c.getVert (i % k))) ?_ ?_ ?_
    · simp [Nat.mul_mod_right, Nat.mul_mod_left]
    · intro i hi j hj hij
      obtain ⟨hb, hv⟩ := sumSide_inj hij
      change i < 2 * k at hi
      change j < 2 * k at hj
      have hmodk : i % k = j % k := hc.getVert_injOn'
        (by dsimp; have := Nat.mod_lt i (by omega : 0 < k); omega)
        (by dsimp; have := Nat.mod_lt j (by omega : 0 < k); omega) hv
      have hmod2 : i % 2 = j % 2 := by
        by_cases h1 : i % 2 = 1 <;> by_cases h2 : j % 2 = 1
        · omega
        · simp [h1, h2] at hb
        · simp [h1, h2] at hb
        · omega
      by_cases hik : i < k <;> by_cases hjk : j < k
      · rw [Nat.mod_eq_of_lt hik, Nat.mod_eq_of_lt hjk] at hmodk; exact hmodk
      · have hjmod : j % k = j - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [Nat.mod_eq_of_lt hik, hjmod] at hmodk
        omega
      · have himod : i % k = i - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [himod, Nat.mod_eq_of_lt hjk] at hmodk
        omega
      · have himod : i % k = i - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hjmod : j % k = j - k := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [himod, hjmod] at hmodk
        omega
    · intro i _
      rw [decide_succ_mod_two, bipartiteLift_adj_sumSide_flip hD]
      exact hadj_mod i

private lemma not_isAcyclic_bipartiteLift_of_hasTwoConnectedLoops {V : Type*} {D : Digraph V}
    (hD : D.IsSymmetric) (h : HasTwoConnectedLoops D) :
    ¬ (bipartiteLift D).IsAcyclic := by
  obtain ⟨a, b, hab, ha, hb, hreach⟩ := (hasTwoConnectedLoops_iff_reachable hD).mp h
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  set L := p.length
  have hL1 : 1 ≤ L := by
    have := hreach.pos_dist_of_ne hab
    have hle := SimpleGraph.dist_le p
    omega
  let idx : ℕ → ℕ := fun i ↦ if i ≤ L then i else if i ≤ 2 * L + 1 then 2 * L + 1 - i else 0
  have hidx_le : ∀ i, idx i ≤ L := fun i ↦ by
    dsimp [idx]; split_ifs <;> omega
  refine exists_isCycle_of_seq (bipartiteLift D) (n := 2 * L + 2) (by omega)
    (fun i ↦ sumSide (decide (i % 2 = 1)) (p.getVert (idx i))) ?_ ?_ ?_
  · simp [idx, show (2 * L + 2) % 2 = 0 by omega, show ¬ 2 * L + 2 ≤ L by omega,
      show ¬ 2 * L + 2 ≤ 2 * L + 1 by omega]
  · intro i hi j hj hij
    obtain ⟨hb_eq, hv⟩ := sumSide_inj hij
    change i < 2 * L + 2 at hi
    change j < 2 * L + 2 at hj
    have hidx_eq : idx i = idx j := hp.getVert_injOn (hidx_le i) (hidx_le j) hv
    have hmod2 : i % 2 = j % 2 := by
      by_cases h1 : i % 2 = 1 <;> by_cases h2 : j % 2 = 1
      · omega
      · simp [h1, h2] at hb_eq
      · simp [h1, h2] at hb_eq
      · omega
    dsimp [idx] at hidx_eq
    split_ifs at hidx_eq <;> omega
  · intro i hi
    change i < 2 * L + 2 at hi
    rw [decide_succ_mod_two, bipartiteLift_adj_sumSide_flip hD]
    by_cases hi1 : i < L
    · have hiL : idx i = i := by dsimp [idx]; split_ifs <;> omega
      have hi1L : idx (i + 1) = i + 1 := by dsimp [idx]; split_ifs <;> omega
      rw [hiL, hi1L]
      exact ((looplessSimpleGraph_adj D hD _ _).mp (p.adj_getVert_succ hi1)).2
    · by_cases hi2 : i = L
      · subst hi2
        have hiL : idx L = L := by dsimp [idx]; split_ifs <;> omega
        have hi1L : idx (L + 1) = L := by dsimp [idx]; split_ifs <;> omega
        rw [hiL, hi1L, show L = p.length from rfl, p.getVert_length]
        exact hb
      · by_cases hi3 : i < 2 * L + 1
        · have hiL : idx i = 2 * L + 1 - i := by dsimp [idx]; split_ifs <;> omega
          have hi1L : idx (i + 1) = 2 * L + 1 - (i + 1) := by dsimp [idx]; split_ifs <;> omega
          rw [hiL, hi1L]
          have hstep :=
            p.adj_getVert_succ (show 2 * L + 1 - (i + 1) < p.length by change _ < L; omega)
          rw [show 2 * L + 1 - (i + 1) + 1 = 2 * L + 1 - i by omega] at hstep
          exact hD ((looplessSimpleGraph_adj D hD _ _).mp hstep).2
        · obtain rfl : i = 2 * L + 1 := by omega
          have hiL : idx (2 * L + 1) = 0 := by dsimp [idx]; split_ifs <;> omega
          have hi1L : idx (2 * L + 1 + 1) = 0 := by dsimp [idx]; split_ifs <;> omega
          rw [hiL, hi1L, p.getVert_zero]
          exact ha

private def spiderLiftSide : Option (Σ _ : Fin 3, Fin 3) → Bool
  | none => false
  | some ⟨_, 1⟩ => false
  | _ => true

private lemma not_free_spiderThree_bipartiteLift_of_idx {V U : Type*} {D : Digraph V}
    (hD : D.IsSymmetric) {H : Digraph U} (hHD : IsSubdigraphCopy H D)
    (idx : Option (Σ _ : Fin 3, Fin 3) → U)
    (hinj_idx : ∀ u v, spiderLiftSide u = spiderLiftSide v → idx u = idx v → u = v)
    (h0 : ∀ i : Fin 3, H.Adj (idx none) (idx (some ⟨i, 0⟩)))
    (h1 : ∀ i : Fin 3, H.Adj (idx (some ⟨i, 0⟩)) (idx (some ⟨i, 1⟩)))
    (h2 : ∀ i : Fin 3, H.Adj (idx (some ⟨i, 1⟩)) (idx (some ⟨i, 2⟩))) :
    ¬ spiderThree.Free (bipartiteLift D) := by
  obtain ⟨f, hf_inj, hf_map⟩ := hHD
  let g : Option (Σ _ : Fin 3, Fin 3) → V ⊕ V := fun u ↦ sumSide (spiderLiftSide u) (f (idx u))
  have hg_inj : Function.Injective g := fun u v huv ↦ by
    obtain ⟨hs, hv⟩ := sumSide_inj huv
    exact hinj_idx u v hs (hf_inj hv)
  rw [SimpleGraph.not_free]
  refine ⟨⟨⟨g, fun {u v} hadj ↦ ?_⟩, hg_inj⟩⟩
  have hleg0 : ∀ i : Fin 3, (bipartiteLift D).Adj (g none) (g (some ⟨i, 0⟩)) := fun i ↦
    (bipartiteLift_adj_inl_inr D _ _).mpr (hf_map _ _ (h0 i))
  have hleg1 : ∀ i : Fin 3,
      (bipartiteLift D).Adj (g (some ⟨i, 0⟩)) (g (some ⟨i, 1⟩)) := fun i ↦
    (bipartiteLift_adj_inr_inl D _ _).mpr (hD (hf_map _ _ (h1 i)))
  have hleg2 : ∀ i : Fin 3,
      (bipartiteLift D).Adj (g (some ⟨i, 1⟩)) (g (some ⟨i, 2⟩)) := fun i ↦
    (bipartiteLift_adj_inl_inr D _ _).mpr (hf_map _ _ (h2 i))
  rcases u with _ | ⟨iu, ku⟩ <;> rcases v with _ | ⟨iv, kv⟩
  · simp at hadj
  · rw [spiderThree_adj_none_some] at hadj
    obtain rfl : kv = 0 := Fin.ext hadj
    exact hleg0 iv
  · rw [spiderThree_adj_some_none] at hadj
    obtain rfl : ku = 0 := Fin.ext hadj
    exact (hleg0 iu).symm
  · rw [spiderThree_adj_some_some] at hadj
    rcases hadj with ⟨rfl, hk | hk⟩
    · fin_cases ku <;> fin_cases kv <;> simp at hk
      · exact hleg1 iu
      · exact hleg2 iu
    · fin_cases ku <;> fin_cases kv <;> simp at hk
      · exact (hleg1 iu).symm
      · exact (hleg2 iu).symm

private lemma not_isAcyclic_or_not_free_of_hasForbidden {V : Type*} {D : Digraph V}
    (hD : D.IsSymmetric) (h : HasForbiddenOneHunterSubgraph D hD) :
    ¬ (bipartiteLift D).IsAcyclic ∨ ¬ spiderThree.Free (bipartiteLift D) := by
  rcases h with hcyc | hloops | h1 | h2 | h3 | h4
  · exact Or.inl (not_isAcyclic_bipartiteLift_of_not_isAcyclic hD hcyc)
  · exact Or.inl (not_isAcyclic_bipartiteLift_of_hasTwoConnectedLoops hD hloops)
  · exact Or.inr (not_free_spiderThree_bipartiteLift_of_idx hD h1 id (fun _ _ _ h ↦ h)
      (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))
  · let idx2 : Option (Σ _ : Fin 3, Fin 3) → Fin 9
      | none => 0
      | some ⟨0, 0⟩ => 1 | some ⟨0, 1⟩ => 2 | some ⟨0, 2⟩ => 3
      | some ⟨1, 0⟩ => 4 | some ⟨1, 1⟩ => 5 | some ⟨1, 2⟩ => 6
      | some ⟨2, 0⟩ => 7 | some ⟨2, 1⟩ => 8 | some ⟨2, 2⟩ => 8
    exact Or.inr (not_free_spiderThree_bipartiteLift_of_idx hD h2 idx2 (by decide)
      (fun i ↦ by fin_cases i <;> simp [idx2])
      (fun i ↦ by fin_cases i <;> simp [idx2])
      (fun i ↦ by fin_cases i <;> simp [idx2]))
  · let idx3 : Option (Σ _ : Fin 3, Fin 3) → Fin 8
      | none => 0
      | some ⟨0, 0⟩ => 1 | some ⟨0, 1⟩ => 2 | some ⟨0, 2⟩ => 3
      | some ⟨1, 0⟩ => 4 | some ⟨1, 1⟩ => 5 | some ⟨1, 2⟩ => 6
      | some ⟨2, 0⟩ => 7 | some ⟨2, 1⟩ => 7 | some ⟨2, 2⟩ => 0
    exact Or.inr (not_free_spiderThree_bipartiteLift_of_idx hD h3 idx3 (by decide)
      (fun i ↦ by fin_cases i <;> simp [idx3])
      (fun i ↦ by fin_cases i <;> simp [idx3])
      (fun i ↦ by fin_cases i <;> simp [idx3]))
  · let idx4 : Option (Σ _ : Fin 3, Fin 3) → Fin 7
      | none => 0
      | some ⟨0, 0⟩ => 1 | some ⟨0, 1⟩ => 2 | some ⟨0, 2⟩ => 3
      | some ⟨1, 0⟩ => 4 | some ⟨1, 1⟩ => 5 | some ⟨1, 2⟩ => 6
      | some ⟨2, 0⟩ => 0 | some ⟨2, 1⟩ => 1 | some ⟨2, 2⟩ => 2
    exact Or.inr (not_free_spiderThree_bipartiteLift_of_idx hD h4 idx4 (by decide)
      (fun i ↦ by fin_cases i <;> simp [idx4])
      (fun i ↦ by fin_cases i <;> simp [idx4])
      (fun i ↦ by fin_cases i <;> simp [idx4]))

/-! ### Section 4: Backward Direction (`B_D` Obstruction → `HasForbiddenOneHunterSubgraph`) -/

private def projV {V : Type*} : V ⊕ V → V := Sum.elim id id

private lemma bipartiteLift_adj_projV {V : Type*} {D : Digraph V} (hD : D.IsSymmetric)
    {x y : V ⊕ V} (h : (bipartiteLift D).Adj x y) :
    D.Adj (projV x) (projV y) ∧ y.isLeft = !x.isLeft := by
  cases x <;> cases y
  · exact False.elim (bipartiteLift_adj_inl_inl D _ _ h)
  · exact ⟨(bipartiteLift_adj_inl_inr D _ _).mp h, rfl⟩
  · exact ⟨hD ((bipartiteLift_adj_inr_inl D _ _).mp h), rfl⟩
  · exact False.elim (bipartiteLift_adj_inr_inr D _ _ h)

private lemma isLeft_getVert_of_copy {V W : Type*} {D : Digraph V} {H : SimpleGraph W}
    (hD : D.IsSymmetric) (φ : H.Copy (bipartiteLift D)) {a b : W} (p : H.Walk a b)
    (i : ℕ) (hi : i ≤ p.length) :
    (φ (p.getVert i)).isLeft =
      if i % 2 = 0 then (φ a).isLeft else !(φ a).isLeft := by
  induction i with
  | zero => simp [p.getVert_zero]
  | succ i ih =>
    have hadj : (bipartiteLift D).Adj (φ (p.getVert i)) (φ (p.getVert (i + 1))) :=
      φ.toHom.map_adj (p.adj_getVert_succ (by omega))
    have hflip := (bipartiteLift_adj_projV hD hadj).2
    rw [hflip, ih (by omega)]
    by_cases hp : i % 2 = 0 <;> simp [hp, show (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 by omega]

private lemma isLeft_ne_of_projV_eq {V W : Type*} {H : SimpleGraph W} {D : Digraph V}
    (φ : H.Copy (bipartiteLift D)) {a b : W} (hab : a ≠ b)
    (hproj : projV (φ a) = projV (φ b)) :
    (φ a).isLeft ≠ (φ b).isLeft := by
  intro his
  apply hab
  apply φ.injective
  cases ha : φ a <;> cases hb : φ b <;>
    simp only [ha, hb, projV, Sum.elim_inl, Sum.elim_inr, Sum.isLeft_inl, Sum.isLeft_inr,
      Bool.false_eq_true, Bool.true_eq_false] at his hproj
  · exact congrArg Sum.inl hproj
  · exact congrArg Sum.inr hproj

private lemma reflTransGen_of_copy_walk {V W : Type*} {D : Digraph V} (hD : D.IsSymmetric)
    {H : SimpleGraph W} (φ : H.Copy (bipartiteLift D)) {u v : W} (w : H.Walk u v) :
    Relation.ReflTransGen D.Adj (projV (φ u)) (projV (φ v)) := by
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons hadj _ ih =>
    exact Relation.ReflTransGen.head (bipartiteLift_adj_projV hD (φ.toHom.map_adj hadj)).1 ih

private lemma two_twinEdges_imp_hasTwoConnectedLoops {V W : Type*} {D : Digraph V}
    (hD : D.IsSymmetric) {H : SimpleGraph W} (hH : H.Connected)
    (φ : H.Copy (bipartiteLift D))
    {a₁ b₁ a₂ b₂ : W} (h1 : H.Adj a₁ b₁) (hp1 : projV (φ a₁) = projV (φ b₁))
    (h2 : H.Adj a₂ b₂) (hp2 : projV (φ a₂) = projV (φ b₂))
    (hne : s(a₁, b₁) ≠ s(a₂, b₂)) :
    HasTwoConnectedLoops D := by
  have ha1 := (bipartiteLift_adj_projV hD (φ.toHom.map_adj h1)).1
  simp only [SimpleGraph.Copy.coe_toHom] at ha1
  rw [← hp1] at ha1
  have ha2 := (bipartiteLift_adj_projV hD (φ.toHom.map_adj h2)).1
  simp only [SimpleGraph.Copy.coe_toHom] at ha2
  rw [← hp2] at ha2
  have hv_ne : projV (φ a₁) ≠ projV (φ a₂) := by
    intro heq
    have hfa1 : φ a₁ ≠ φ b₁ := φ.injective.ne (H.ne_of_adj h1)
    have hfa2 : φ a₂ ≠ φ b₂ := φ.injective.ne (H.ne_of_adj h2)
    have hpb1 : projV (φ b₁) = projV (φ a₁) := hp1.symm
    have hpb2 : projV (φ b₂) = projV (φ a₁) := hp2.symm.trans heq.symm
    have hpa2 : projV (φ a₂) = projV (φ a₁) := heq.symm
    cases ha1' : φ a₁ <;> cases hb1' : φ b₁ <;> cases ha2' : φ a₂ <;> cases hb2' : φ b₂
    all_goals simp only [ha1', hb1', ha2', hb2', projV, Sum.elim_inl,
      Sum.elim_inr, id_eq] at hfa1 hfa2 hpb1 hpb2 hpa2
    all_goals first
      | exact absurd (congrArg _ hpb1.symm) hfa1
      | exact absurd (congrArg _ (hpa2.trans hpb2.symm)) hfa2
      | (subst hpb1 hpb2 hpa2
         exact hne (Sym2.eq_iff.mpr
           (Or.inl ⟨φ.injective (ha1'.trans ha2'.symm), φ.injective (hb1'.trans hb2'.symm)⟩)))
      | (subst hpb1 hpb2 hpa2
         exact hne (Sym2.eq_iff.mpr
           (Or.inr ⟨φ.injective (ha1'.trans hb2'.symm), φ.injective (hb1'.trans ha2'.symm)⟩)))
  obtain ⟨w⟩ := hH a₁ a₂
  obtain ⟨p⟩ :=
    (Digraph.nonempty_arrowWalk_iff_reflTransGen (D := D)).mpr (reflTransGen_of_copy_walk hD φ w)
  exact ⟨projV (φ a₁), projV (φ a₂), hv_ne, ha1, ha2, p, trivial⟩

private lemma dist_getVert_le {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    {u v : W} (p : H.Walk u v) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ p.length) :
    H.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : H.dist (p.getVert (i + d)) (p.getVert (i + d + 1)) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
    have htri := hH.dist_triangle (u := p.getVert i) (v := p.getVert (i + d))
      (w := p.getVert (i + d + 1))
    have ih' := ih (by omega) (by omega)
    rw [show i + (d + 1) = i + d + 1 by omega] at ⊢
    omega

private lemma cycle_of_exists_twin_of_no_twinEdge {V W : Type*} [Finite W] {D : Digraph V}
    (hD : D.IsSymmetric) {H : SimpleGraph W} (hH : H.Connected)
    (φ : H.Copy (bipartiteLift D))
    (hno : ∀ a b : W, H.Adj a b → projV (φ a) ≠ projV (φ b))
    (htwin : ∃ a b : W, a ≠ b ∧ projV (φ a) = projV (φ b)) :
    ¬ (looplessSimpleGraph D hD).IsAcyclic := by
  classical
  let _ := Fintype.ofFinite W
  let S : Finset (W × W) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ projV (φ p.1) = projV (φ p.2)
  have hSne : S.Nonempty := by
    obtain ⟨a, b, hab, hproj⟩ := htwin
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hproj⟩⟩
  obtain ⟨⟨a₀, b₀⟩, hmin_mem, hmin⟩ := Finset.exists_min_image S (fun p ↦ H.dist p.1 p.2) hSne
  obtain ⟨ha₀b₀, hproj₀⟩ := (Finset.mem_filter.mp hmin_mem).2
  obtain ⟨P, hP, hPlen⟩ := hH.exists_path_of_dist a₀ b₀
  have hpos : 0 < H.dist a₀ b₀ := hH.pos_dist_of_ne ha₀b₀
  have hne1 : H.dist a₀ b₀ ≠ 1 := fun h1 ↦
    hno a₀ b₀ (SimpleGraph.dist_eq_one_iff_adj.mp h1) hproj₀
  have hpar : P.length % 2 = 1 := by
    have hleft := isLeft_getVert_of_copy hD φ P P.length le_rfl
    rw [P.getVert_length] at hleft
    have hne := isLeft_ne_of_projV_eq φ ha₀b₀ hproj₀
    by_cases hp : P.length % 2 = 0
    · simp only [hp, ↓reduceIte] at hleft
      exact absurd hleft.symm hne
    · omega
  have hP3 : 3 ≤ P.length := by omega
  refine exists_isCycle_of_seq (looplessSimpleGraph D hD) hP3
    (fun i ↦ projV (φ (P.getVert i))) ?_ ?_ ?_
  · rw [P.getVert_length, P.getVert_zero, hproj₀]
  · intro i hi j hj hij
    change i < P.length at hi
    change j < P.length at hj
    by_contra hne
    have hpair : ∀ {x y : ℕ}, x < y → y < P.length →
        projV (φ (P.getVert x)) = projV (φ (P.getVert y)) → False := fun {x y} hxy hy hpxy ↦ by
      have hne_v : P.getVert x ≠ P.getVert y := fun heq ↦
        absurd (hP.getVert_injOn (by dsimp; omega) (by dsimp; omega) heq) (by omega)
      have hmem : (P.getVert x, P.getVert y) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_v, hpxy⟩
      have hle := hmin _ hmem
      dsimp only at hle
      have hdist := dist_getVert_le hH P (by omega : x ≤ y) (by omega : y ≤ P.length)
      omega
    rcases lt_or_gt_of_ne hne with hij' | hji'
    · exact hpair hij' hj hij
    · exact hpair hji' hi hij.symm
  · intro i hi
    change i < P.length at hi
    have hadj := P.adj_getVert_succ hi
    exact (looplessSimpleGraph_adj D hD _ _).mpr
      ⟨hno _ _ hadj, (bipartiteLift_adj_projV hD (φ.toHom.map_adj hadj)).1⟩

private lemma hasForbidden_of_not_isAcyclic_bipartiteLift {V : Type*} {D : Digraph V}
    (hD : D.IsSymmetric) (h : ¬ (bipartiteLift D).IsAcyclic) :
    HasForbiddenOneHunterSubgraph D hD := by
  obtain ⟨v₀, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp h
  set n := c.length
  have hn3 : 3 ≤ n := hc.three_le_length
  obtain ⟨φ⟩ := (SimpleGraph.cycleGraph_isContained_iff (V := V ⊕ V) (G := bipartiteLift D)
    (by omega)).mpr ⟨v₀, c, hc, rfl⟩
  have hconn : (SimpleGraph.cycleGraph n).Connected := by
    rw [show n = (n - 1) + 1 by omega]
    exact SimpleGraph.connected_cycleGraph_add_one
  by_cases htwo : ∃ a₁ b₁ a₂ b₂ : Fin n,
      (SimpleGraph.cycleGraph n).Adj a₁ b₁ ∧ projV (φ a₁) = projV (φ b₁) ∧
      (SimpleGraph.cycleGraph n).Adj a₂ b₂ ∧ projV (φ a₂) = projV (φ b₂) ∧
      s(a₁, b₁) ≠ s(a₂, b₂)
  · rcases htwo with ⟨a₁, b₁, a₂, b₂, h1, hp1, h2, hp2, hne⟩
    exact Or.inr (Or.inl (two_twinEdges_imp_hasTwoConnectedLoops hD hconn φ h1 hp1 h2 hp2 hne))
  · by_cases hzero : ∀ a b : Fin n,
        (SimpleGraph.cycleGraph n).Adj a b → projV (φ a) ≠ projV (φ b)
    · by_cases htwin : ∃ a b : Fin n, a ≠ b ∧ projV (φ a) = projV (φ b)
      · exact Or.inl (cycle_of_exists_twin_of_no_twinEdge hD hconn φ hzero htwin)
      · push Not at htwin
        have hinj : Function.Injective (projV ∘ φ) := fun a b heq ↦ by
          by_contra hne
          exact htwin a b hne heq
        have hcont : SimpleGraph.IsContained (SimpleGraph.cycleGraph n)
            (looplessSimpleGraph D hD) :=
          ⟨⟨⟨projV ∘ φ, fun hadj ↦ (looplessSimpleGraph_adj D hD _ _).mpr
            ⟨hzero _ _ hadj, (bipartiteLift_adj_projV hD (φ.toHom.map_adj hadj)).1⟩⟩, hinj⟩⟩
        obtain ⟨u₀, c', hc', _⟩ :=
          (SimpleGraph.cycleGraph_isContained_iff (by omega)).mp hcont
        exact Or.inl (SimpleGraph.not_isAcyclic_iff_exists_isCycle.mpr ⟨u₀, c', hc'⟩)
    · push Not at hzero
      obtain ⟨a', b', hadj', hp'⟩ := hzero
      have : NeZero n := ⟨by omega⟩
      have hcyc_adj : (a' - b').1 = 1 ∨ (b' - a').1 = 1 := SimpleGraph.cycleGraph_adj'.mp hadj'
      have hone_val : (1 : Fin n).1 = 1 := by
        simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      obtain ⟨a, b, hba, hadj, hp⟩ : ∃ a b : Fin n,
          b = a + 1 ∧ (SimpleGraph.cycleGraph n).Adj a b ∧ projV (φ a) = projV (φ b) := by
        rcases hcyc_adj with h1 | h1
        · exact ⟨b', a',
            (eq_add_of_sub_eq (Fin.ext (h1.trans hone_val.symm))).trans (add_comm 1 b'),
            hadj'.symm, hp'.symm⟩
        · exact ⟨a', b',
            (eq_add_of_sub_eq (Fin.ext (h1.trans hone_val.symm))).trans (add_comm 1 a'),
            hadj', hp'⟩
      let σ : SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n :=
        { toEquiv := Equiv.addRight b
          map_rel_iff' := by
            intro x y
            simp [SimpleGraph.cycleGraph_adj'] }
      let ψ : (SimpleGraph.pathGraph n).Copy (bipartiteLift D) :=
        (φ.comp σ.toCopy).comp (SimpleGraph.Copy.ofLE _ _ SimpleGraph.pathGraph_le_cycleGraph)
      have hp_conn : (SimpleGraph.pathGraph n).Connected :=
        SimpleGraph.connected_pathGraph.mpr (by omega)
      have hn1_lt : n - 1 < n := by omega
      let last : Fin n := ⟨n - 1, hn1_lt⟩
      have hlast_one : last + 1 = 0 := Fin.ext (by
        change (last.1 + (1 : Fin n).1) % n = (0 : Fin n).1
        rw [hone_val, Fin.val_zero]
        change (n - 1 + 1) % n = 0
        rw [show n - 1 + 1 = n by omega, Nat.mod_self])
      have hσ_last : σ last = a := by
        change last + b = a
        rw [hba, add_comm a 1, ← add_assoc, hlast_one, zero_add]
      have hσ_zero : σ 0 = b := by
        change 0 + b = b
        exact zero_add b
      have hno_path : ∀ x y : Fin n,
          (SimpleGraph.pathGraph n).Adj x y → projV (ψ x) ≠ projV (ψ y) := fun x y hxy hpxy ↦ by
        have hcyc_xy : (SimpleGraph.cycleGraph n).Adj (σ x) (σ y) :=
          σ.map_rel_iff.mpr (SimpleGraph.pathGraph_le_cycleGraph hxy)
        have hed : s(σ x, σ y) = s(a, b) := by
          by_contra hne
          exact htwo ⟨σ x, σ y, a, b, hcyc_xy, hpxy, hadj, hp, hne⟩
        rw [← hσ_last, ← hσ_zero] at hed
        have hed' : s(x, y) = s(last, 0) := by
          rcases Sym2.eq_iff.mp hed with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [σ.injective h1, σ.injective h2]
          · rw [σ.injective h1, σ.injective h2, Sym2.eq_swap]
        have hpadj : (SimpleGraph.pathGraph n).Adj last 0 := by
          rcases Sym2.eq_iff.mp hed' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy
          · exact hxy.symm
        rw [SimpleGraph.pathGraph_adj] at hpadj
        simp only [last, Fin.val_zero] at hpadj
        omega
      have htwin_path : ∃ x y : Fin n, x ≠ y ∧ projV (ψ x) = projV (ψ y) := by
        refine ⟨last, 0, fun h0 ↦ ?_, ?_⟩
        · have := congrArg Fin.val h0
          rw [Fin.val_zero] at this
          dsimp [last] at this
          omega
        · change projV (φ (σ last)) = projV (φ (σ 0))
          rw [hσ_last, hσ_zero, hp]
      exact Or.inl (cycle_of_exists_twin_of_no_twinEdge hD hp_conn ψ hno_path htwin_path)

private lemma spiderThree_connected : spiderThree.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨none, fun u ↦ ?_⟩
  rcases u with _ | ⟨i, k⟩
  · exact SimpleGraph.Reachable.refl none
  · have h0 : spiderThree.Adj none (some ⟨i, 0⟩) := by simp
    have h1 : spiderThree.Adj (some ⟨i, 0⟩) (some ⟨i, 1⟩) := by simp
    have h2 : spiderThree.Adj (some ⟨i, 1⟩) (some ⟨i, 2⟩) := by simp
    fin_cases k
    · exact h0.reachable
    · exact h0.reachable.trans h1.reachable
    · exact (h0.reachable.trans h1.reachable).trans h2.reachable

private def spiderAnchor (i₀ d : Fin 3) : Option (Σ _ : Fin 3, Fin 3) :=
  match d with
  | 0 => none
  | 1 => some ⟨i₀, 0⟩
  | 2 => some ⟨i₀, 1⟩

private def spiderPrunedSet (i₀ d : Fin 3) : Set (Option (Σ _ : Fin 3, Fin 3)) :=
  {x | match x with | none => True | some p => p.1 ≠ i₀ ∨ p.2.1 < d.1}

private lemma spiderThree_edge_cases {u v : Option (Σ _ : Fin 3, Fin 3)}
    (hadj : spiderThree.Adj u v) :
    ∃ i₀ d : Fin 3, s(u, v) = s(spiderAnchor i₀ d, some ⟨i₀, d⟩) := by
  rcases u with _ | ⟨iu, ku⟩ <;> rcases v with _ | ⟨iv, kv⟩
  · simp at hadj
  · rw [spiderThree_adj_none_some] at hadj
    obtain rfl : kv = 0 := Fin.ext hadj
    exact ⟨iv, 0, rfl⟩
  · rw [spiderThree_adj_some_none] at hadj
    obtain rfl : ku = 0 := Fin.ext hadj
    exact ⟨iu, 0, Sym2.eq_swap⟩
  · rw [spiderThree_adj_some_some] at hadj
    rcases hadj with ⟨rfl, hk | hk⟩
    · fin_cases ku <;> fin_cases kv <;> simp at hk
      · exact ⟨iu, 1, rfl⟩
      · exact ⟨iu, 2, rfl⟩
    · fin_cases ku <;> fin_cases kv <;> simp at hk
      · exact ⟨iu, 1, Sym2.eq_swap⟩
      · exact ⟨iu, 2, Sym2.eq_swap⟩

private lemma outer_notMem_pruned (i₀ d : Fin 3) :
    some ⟨i₀, d⟩ ∉ spiderPrunedSet i₀ d := by
  simp [spiderPrunedSet]

private lemma spiderPruned_connected (i₀ d : Fin 3) :
    (spiderThree.induce (spiderPrunedSet i₀ d)).Connected := by
  let root : spiderPrunedSet i₀ d := ⟨none, trivial⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨root, fun ⟨u, hu⟩ ↦ ?_⟩
  rcases u with _ | ⟨i, k⟩
  · exact SimpleGraph.Reachable.refl root
  · have h0m : some ⟨i, 0⟩ ∈ spiderPrunedSet i₀ d := by
      simp only [spiderPrunedSet, Set.mem_ofPred_eq] at hu ⊢
      rcases hu with hne | hlt
      · exact Or.inl hne
      · right; omega
    have h0 : (spiderThree.induce (spiderPrunedSet i₀ d)).Adj root ⟨some ⟨i, 0⟩, h0m⟩ := by
      simp [root]
    fin_cases k
    · exact h0.reachable
    · have h1 : (spiderThree.induce (spiderPrunedSet i₀ d)).Adj
          ⟨some ⟨i, 0⟩, h0m⟩ ⟨some ⟨i, 1⟩, hu⟩ := by simp
      exact h0.reachable.trans h1.reachable
    · have h1m : some ⟨i, 1⟩ ∈ spiderPrunedSet i₀ d := by
        simp only [spiderPrunedSet, Set.mem_ofPred_eq] at hu ⊢
        rcases hu with hne | hlt
        · exact Or.inl hne
        · exfalso; have := d.2; change 2 < d.1 at hlt; omega
      have h1 : (spiderThree.induce (spiderPrunedSet i₀ d)).Adj
          ⟨some ⟨i, 0⟩, h0m⟩ ⟨some ⟨i, 1⟩, h1m⟩ := by simp
      have h2 : (spiderThree.induce (spiderPrunedSet i₀ d)).Adj
          ⟨some ⟨i, 1⟩, h1m⟩ ⟨some ⟨i, 2⟩, hu⟩ := by simp
      exact (h0.reachable.trans h1.reachable).trans h2.reachable

private def spiderVert (i₀ : Fin 3) : Fin 9 → Option (Σ _ : Fin 3, Fin 3)
  | 0 => none
  | 1 => some ⟨i₀ + 1, 0⟩ | 2 => some ⟨i₀ + 1, 1⟩ | 3 => some ⟨i₀ + 1, 2⟩
  | 4 => some ⟨i₀ + 2, 0⟩ | 5 => some ⟨i₀ + 2, 1⟩ | 6 => some ⟨i₀ + 2, 2⟩
  | 7 => some ⟨i₀, 0⟩ | 8 => some ⟨i₀, 1⟩

private lemma spiderVert_injective (i₀ : Fin 3) : Function.Injective (spiderVert i₀) := by
  intro x y h
  fin_cases i₀ <;> fin_cases x <;> fin_cases y <;> revert h <;> decide

private lemma spiderVert_mem_pruned (i₀ d : Fin 3) (k : Fin 9) (hk : k.1 < 7 + d.1) :
    spiderVert i₀ k ∈ spiderPrunedSet i₀ d := by
  have hj1 : i₀ + 1 ≠ i₀ := by fin_cases i₀ <;> decide
  have hj2 : i₀ + 2 ≠ i₀ := by fin_cases i₀ <;> decide
  fin_cases k <;> simp only [spiderVert, spiderPrunedSet, Set.mem_ofPred_eq]
  · exact Or.inl hj1
  · exact Or.inl hj1
  · exact Or.inl hj1
  · exact Or.inl hj2
  · exact Or.inl hj2
  · exact Or.inl hj2
  · exact Or.inr (by dsimp at hk ⊢; omega)
  · exact Or.inr (by dsimp at hk ⊢; omega)

private lemma spiderVert_adj (i₀ : Fin 3) {a b : Fin 9}
    (h : s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) ∨
      s(a, b) = s(0, 4) ∨ s(a, b) = s(4, 5) ∨ s(a, b) = s(5, 6) ∨
      s(a, b) = s(0, 7) ∨ s(a, b) = s(7, 8)) :
    spiderThree.Adj (spiderVert i₀ a) (spiderVert i₀ b) := by
  rcases h with h | h | h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [spiderVert]

private lemma adj_of_sym2_eq {V U : Type*} {D : Digraph V} (hD : D.IsSymmetric)
    (f : U → V) {u v a b : U} (h : s(u, v) = s(a, b)) (hab : D.Adj (f a) (f b)) :
    D.Adj (f u) (f v) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact hD hab

private lemma hasForbidden_of_not_free_spiderThree_bipartiteLift {V : Type*} {D : Digraph V}
    (hD : D.IsSymmetric) (h : ¬ spiderThree.Free (bipartiteLift D)) :
    HasForbiddenOneHunterSubgraph D hD := by
  obtain ⟨φ⟩ := SimpleGraph.not_free.mp h
  by_cases htwo : ∃ a₁ b₁ a₂ b₂ : Option (Σ _ : Fin 3, Fin 3),
      spiderThree.Adj a₁ b₁ ∧ projV (φ a₁) = projV (φ b₁) ∧
      spiderThree.Adj a₂ b₂ ∧ projV (φ a₂) = projV (φ b₂) ∧
      s(a₁, b₁) ≠ s(a₂, b₂)
  · rcases htwo with ⟨a₁, b₁, a₂, b₂, h1, hp1, h2, hp2, hne⟩
    exact Or.inr (Or.inl
      (two_twinEdges_imp_hasTwoConnectedLoops hD spiderThree_connected φ h1 hp1 h2 hp2 hne))
  · by_cases hzero : ∀ a b : Option (Σ _ : Fin 3, Fin 3),
        spiderThree.Adj a b → projV (φ a) ≠ projV (φ b)
    · by_cases htwin : ∃ a b : Option (Σ _ : Fin 3, Fin 3),
          a ≠ b ∧ projV (φ a) = projV (φ b)
      · exact Or.inl (cycle_of_exists_twin_of_no_twinEdge hD spiderThree_connected φ hzero htwin)
      · push Not at htwin
        have hinj : Function.Injective (projV ∘ φ) := fun a b heq ↦ by
          by_contra hne; exact htwin a b hne heq
        refine Or.inr (Or.inr (Or.inl ⟨projV ∘ φ, hinj, fun u v huv ↦ ?_⟩))
        exact (bipartiteLift_adj_projV hD (φ.toHom.map_adj ((forbidH1_adj u v).mp huv))).1
    · push Not at hzero
      obtain ⟨u₀, v₀, hadj₀, hp₀⟩ := hzero
      obtain ⟨i₀, d, hed⟩ := spiderThree_edge_cases hadj₀
      have hp_anc : projV (φ (spiderAnchor i₀ d)) = projV (φ (some ⟨i₀, d⟩)) := by
        rcases Sym2.eq_iff.mp hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hp₀
        · exact hp₀.symm
      have hadj_anc : spiderThree.Adj (spiderAnchor i₀ d) (some ⟨i₀, d⟩) := by
        fin_cases d <;> simp [spiderAnchor]
      have hloop_anc : D.Adj (projV (φ (spiderAnchor i₀ d))) (projV (φ (spiderAnchor i₀ d))) := by
        have hstep : D.Adj (projV (φ.toHom (spiderAnchor i₀ d)))
            (projV (φ.toHom (some ⟨i₀, d⟩))) :=
          (bipartiteLift_adj_projV hD (φ.toHom.map_adj hadj_anc)).1
        rw [SimpleGraph.Copy.coe_toHom] at hstep
        rwa [← hp_anc] at hstep
      let W := spiderPrunedSet i₀ d
      let ψ : (spiderThree.induce W).Copy (bipartiteLift D) :=
        φ.comp (SimpleGraph.Copy.induce spiderThree W)
      have hno_W : ∀ a b : W, (spiderThree.induce W).Adj a b → projV (ψ a) ≠ projV (ψ b) :=
        fun a b hab hpab ↦ by
          have hadj_ab : spiderThree.Adj a.1 b.1 := hab
          have hs_eq : s(a.1, b.1) = s(u₀, v₀) := by
            by_contra hne
            exact htwo ⟨a.1, b.1, u₀, v₀, hadj_ab, hpab, hadj₀, hp₀, hne⟩
          have hmem_s : some ⟨i₀, d⟩ ∈ s(a.1, b.1) := hs_eq ▸ hed ▸ Sym2.mem_mk_right _ _
          rcases (Sym2.mem_iff.mp hmem_s).imp Eq.symm Eq.symm with hA | hB
          · exact outer_notMem_pruned i₀ d (hA ▸ a.2)
          · exact outer_notMem_pruned i₀ d (hB ▸ b.2)
      by_cases htwin_W : ∃ a b : W, a ≠ b ∧ projV (ψ a) = projV (ψ b)
      · exact Or.inl
          (cycle_of_exists_twin_of_no_twinEdge hD (spiderPruned_connected i₀ d) ψ hno_W htwin_W)
      · push Not at htwin_W
        have hinj_W : Function.Injective (projV ∘ ψ) := fun a b heq ↦ by
          by_contra hne; exact htwin_W a b hne heq
        have hadj_D : ∀ {a b : Fin 9},
            (s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) ∨
              s(a, b) = s(0, 4) ∨ s(a, b) = s(4, 5) ∨ s(a, b) = s(5, 6) ∨
              s(a, b) = s(0, 7) ∨ s(a, b) = s(7, 8)) →
            D.Adj (projV (φ (spiderVert i₀ a))) (projV (φ (spiderVert i₀ b))) := fun hab ↦
          (bipartiteLift_adj_projV hD (φ.toHom.map_adj (spiderVert_adj i₀ hab))).1
        have hψ_val : ∀ x : W, projV (ψ x) = projV (φ x.1) := fun _ ↦ rfl
        fin_cases d
        · let idx7 : Fin 7 → W := fun k ↦
            ⟨spiderVert i₀ ⟨k.1, by omega⟩, spiderVert_mem_pruned i₀ 0 _ (by dsimp; omega)⟩
          have hidx7_inj : Function.Injective idx7 := fun x y hxy ↦ Fin.ext (by
            have h := Fin.mk.inj (spiderVert_injective i₀ (congrArg Subtype.val hxy))
            exact h)
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨projV ∘ ψ ∘ idx7, hinj_W.comp hidx7_inj, fun u v huv ↦ ?_⟩))))
          rcases (forbidH4_adj u v).mp huv with h | h | h | h | h | h | h
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inl rfl))
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inr (Or.inl rfl)))
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inr (Or.inr (Or.inl rfl))))
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          · exact adj_of_sym2_eq hD _ h
              (hadj_D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          · exact adj_of_sym2_eq hD _ h hloop_anc
        · let idx8 : Fin 8 → W := fun k ↦
            ⟨spiderVert i₀ ⟨k.1, by omega⟩, spiderVert_mem_pruned i₀ 1 _ (by dsimp; omega)⟩
          have hidx8_inj : Function.Injective idx8 := fun x y hxy ↦ Fin.ext (by
            have h := Fin.mk.inj (spiderVert_injective i₀ (congrArg Subtype.val hxy))
            exact h)
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨projV ∘ ψ ∘ idx8, hinj_W.comp hidx8_inj, fun u v huv ↦ ?_⟩))))
          rcases (forbidH3_adj u v).mp huv with h | h | h | h | h | h | h | h
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inl rfl))
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inr (Or.inl rfl)))
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inr (Or.inr (Or.inl rfl))))
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          · exact adj_of_sym2_eq hD _ h
              (hadj_D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          · exact adj_of_sym2_eq hD _ h
              (hadj_D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
          · exact adj_of_sym2_eq hD _ h hloop_anc
        · let idx9 : Fin 9 → W := fun k ↦
            ⟨spiderVert i₀ k, spiderVert_mem_pruned i₀ 2 k (by dsimp; omega)⟩
          have hidx9_inj : Function.Injective idx9 := fun x y hxy ↦
            spiderVert_injective i₀ (congrArg Subtype.val hxy)
          refine Or.inr (Or.inr (Or.inr (Or.inl
            ⟨projV ∘ ψ ∘ idx9, hinj_W.comp hidx9_inj, fun u v huv ↦ ?_⟩)))
          rcases (forbidH2_adj u v).mp huv with h | h | h | h | h | h | h | h | h
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inl rfl))
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inr (Or.inl rfl)))
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inr (Or.inr (Or.inl rfl))))
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact adj_of_sym2_eq hD _ h (hadj_D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
          · exact adj_of_sym2_eq hD _ h
              (hadj_D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          · exact adj_of_sym2_eq hD _ h
              (hadj_D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
          · exact adj_of_sym2_eq hD _ h
              (hadj_D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
          · exact adj_of_sym2_eq hD _ h hloop_anc

/-- Equivalence between forbidden obstructions in `D` and cycle/`spiderThree` obstructions in its
bipartite double lift `bipartiteLift D`. -/
theorem not_isAcyclic_or_not_free_bipartiteLift_iff {V : Type*} {D : Digraph V}
    (hD : D.IsSymmetric) :
    (¬ (bipartiteLift D).IsAcyclic ∨ ¬ spiderThree.Free (bipartiteLift D)) ↔
      HasForbiddenOneHunterSubgraph D hD := by
  constructor
  · rintro (hcyc | hsp)
    · exact hasForbidden_of_not_isAcyclic_bipartiteLift hD hcyc
    · exact hasForbidden_of_not_free_spiderThree_bipartiteLift hD hsp
  · exact not_isAcyclic_or_not_free_of_hasForbidden hD

/-! ### Section 5: Main Characterization and Sanity Witnesses -/

/-- **Forbidden-subgraph characterization of `1`-hunterwin symmetric graphs with optional loops**:
a finite symmetric digraph `D` satisfies `huntingNumber D ≤ 1` if and only if it avoids cycles,
two connected loops, and `forbidH1`..`forbidH4`. -/
theorem huntingNumber_le_one_iff_not_hasForbidden {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsSymmetric) :
    huntingNumber D ≤ 1 ↔ ¬ HasForbiddenOneHunterSubgraph D hD := by
  rw [← huntingNumber_bipartiteLift hD, huntingNumber_toDigraph_le_one_iff]
  have h := not_isAcyclic_or_not_free_bipartiteLift_iff hD
  tauto

/-- A finite symmetric digraph `D` has hunting number `0` if and only if it has no arcs. -/
theorem huntingNumber_eq_zero_iff_of_isSymmetric {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsSymmetric) :
    huntingNumber D = 0 ↔ D = ⊥ := by
  rw [← huntingNumber_bipartiteLift hD, huntingNumber_toDigraph_eq_zero_iff]
  constructor <;> intro h
  · ext u v
    have hadj : ¬ (bipartiteLift D).Adj (.inl u) (.inr v) := by rw [h]; exact id
    simp only [bipartiteLift_adj_inl_inr] at hadj
    exact iff_of_false hadj id
  · subst h
    ext x y
    cases x <;> cases y <;> simp

/-- Every nonempty-arc finite symmetric digraph requires at least `1` hunter. -/
theorem one_le_huntingNumber_of_ne_bot {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsSymmetric) (hne : D ≠ ⊥) :
    1 ≤ huntingNumber D := by
  by_contra hlt
  push Not at hlt
  exact hne ((huntingNumber_eq_zero_iff_of_isSymmetric hD).mp (by omega))

/-- For any finite symmetric digraph `D ≠ ⊥`, `huntingNumber D = 1` if and only if `D` avoids all
forbidden subgraphs in `HasForbiddenOneHunterSubgraph D hD`. -/
theorem huntingNumber_eq_one_iff_not_hasForbidden {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsSymmetric) (hne : D ≠ ⊥) :
    huntingNumber D = 1 ↔ ¬ HasForbiddenOneHunterSubgraph D hD := by
  have hge := one_le_huntingNumber_of_ne_bot hD hne
  rw [← huntingNumber_le_one_iff_not_hasForbidden hD]
  omega

private lemma pair_ncard_le_two {V : Type*} (a b : V) : ({a, b} : Set V).ncard ≤ 2 :=
  (Set.ncard_insert_le a {b}).trans (by simp)

private lemma exists_finiteEscapeWalk_of_ne_empty {V : Type*} (D : Digraph V) (S : Set V)
    (W : ℕ → Set V) (T : ℕ) (h : rabbitTerritory D S W T ≠ ∅) :
    ∃ v : ℕ → V, v 0 ∈ S ∧ (∀ t ≤ T, v t ∉ W t) ∧ (∀ t < T, D.Adj (v t) (v (t + 1))) := by
  obtain ⟨v, hv⟩ := (rabbitTerritory_nonempty_iff_exists_finiteEscapeWalk D S W T).mp
    (Set.nonempty_iff_ne_empty.mpr h)
  exact ⟨v, isFiniteEscapeWalk_iff.mp hv⟩

/-- Exact hunting number of the forbidden graph `forbidH1`. -/
theorem huntingNumber_forbidH1 : huntingNumber forbidH1 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [huntingNumber_le_iff]
    let W : ℕ → Set (Option (Σ _ : Fin 3, Fin 3))
      | 0 => {none, some ⟨0, 1⟩}
      | 1 => {none, some ⟨0, 1⟩}
      | 2 => {none, some ⟨1, 1⟩}
      | 3 => {none, some ⟨1, 1⟩}
      | _ => {none, some ⟨2, 1⟩}
    refine ⟨W, strategyUses_iff.mpr fun t ↦ ⟨Set.toFinite _, by
        rcases t with _ | _ | _ | _ | _ <;> exact pair_ncard_le_two _ _⟩,
      isWinningStrategy_iff.mpr ⟨5, ?_⟩⟩
    by_contra hemp
    obtain ⟨v, _, hvW, hvA⟩ := exists_finiteEscapeWalk_of_ne_empty _ _ _ _ hemp
    have hv_ne : ∀ t ≤ 5, v t ≠ none := fun t ht heq ↦ by
      have h := hvW t ht
      rw [heq] at h
      rcases t with _ | _ | _ | _ | _ | _ <;> simp [W] at h
    have hv_mid : ∀ (t : ℕ) (i : Fin 3), (t = 2 * i.1 ∨ t = 2 * i.1 + 1) →
        v t ≠ some ⟨i, 1⟩ := fun t i hti heq ↦ by
      have h := hvW t (by have := i.2; omega)
      fin_cases i <;> rcases hti with rfl | rfl <;> (rw [heq] at h; simp [W] at h)
    have step_leg : ∀ t < 5, v t ≠ none → ∀ i k : Fin 3, v t = some ⟨i, k⟩ →
        ∃ k' : Fin 3, v (t + 1) = some ⟨i, k'⟩ := fun t ht _ i k hvt ↦ by
      have hadj := (forbidH1_adj _ _).mp (hvA t ht)
      rw [hvt] at hadj
      rcases hnext : v (t + 1) with _ | ⟨i', k'⟩
      · exact absurd hnext (hv_ne (t + 1) (by omega))
      · rw [hnext, spiderThree_adj_some_some] at hadj
        have hi : i = i' := hadj.1
        exact ⟨k', by rw [← hi]⟩
    rcases hv0 : v 0 with _ | ⟨i0, k0⟩
    · exact absurd hv0 (hv_ne 0 (by omega))
    · obtain ⟨k1, hv1⟩ := step_leg 0 (by omega) (hv_ne 0 (by omega)) i0 k0 hv0
      obtain ⟨k2, hv2⟩ := step_leg 1 (by omega) (hv_ne 1 (by omega)) i0 k1 hv1
      obtain ⟨k3, hv3⟩ := step_leg 2 (by omega) (hv_ne 2 (by omega)) i0 k2 hv2
      obtain ⟨k4, hv4⟩ := step_leg 3 (by omega) (hv_ne 3 (by omega)) i0 k3 hv3
      obtain ⟨k5, hv5⟩ := step_leg 4 (by omega) (hv_ne 4 (by omega)) i0 k4 hv4
      have hkill : ∀ (t : ℕ) (ht : t < 5) (k k' : Fin 3),
          v t = some ⟨i0, k⟩ → v (t + 1) = some ⟨i0, k'⟩ →
          v t ≠ some ⟨i0, 1⟩ → v (t + 1) ≠ some ⟨i0, 1⟩ → False :=
        fun t ht k k' hkt hkt' hnt hnt' ↦ by
          have hadj := (forbidH1_adj _ _).mp (hvA t ht)
          rw [hkt, hkt', spiderThree_adj_some_some] at hadj
          fin_cases k <;> fin_cases k' <;> simp at hadj
          · exact hnt' hkt'
          · exact hnt hkt
          · exact hnt hkt
          · exact hnt' hkt'
      fin_cases i0
      · exact hkill 0 (by omega) k0 k1 hv0 hv1
          (hv_mid 0 0 (Or.inl rfl)) (hv_mid 1 0 (Or.inr rfl))
      · exact hkill 2 (by omega) k2 k3 hv2 hv3
          (hv_mid 2 1 (Or.inl rfl)) (hv_mid 3 1 (Or.inr rfl))
      · exact hkill 4 (by omega) k4 k5 hv4 hv5
          (hv_mid 4 2 (Or.inl rfl)) (hv_mid 5 2 (Or.inr rfl))
  · exact two_le_huntingNumber_of_not_free_spiderThree
      (SimpleGraph.not_free.mpr ⟨SimpleGraph.Copy.id spiderThree⟩)

private lemma forbidH2_adj_step {u v : Fin 9} (hadj : forbidH2.Adj u v)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ((u = 1 ∨ u = 2 ∨ u = 3) ∧ (v = 1 ∨ v = 2 ∨ v = 3) ∧ (u = 2 ∨ v = 2)) ∨
    ((u = 4 ∨ u = 5 ∨ u = 6) ∧ (v = 4 ∨ v = 5 ∨ v = 6) ∧ (u = 5 ∨ v = 5)) ∨
    ((u = 7 ∧ v = 8) ∨ (u = 8 ∧ (v = 7 ∨ v = 8))) := by
  rcases (forbidH2_adj u v).mp hadj with h | h | h | h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hu0 | exact absurd rfl hv0 | simp

/-- Exact hunting number of the forbidden graph `forbidH2`. -/
theorem huntingNumber_forbidH2 : huntingNumber forbidH2 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [huntingNumber_le_iff]
    let W : ℕ → Set (Fin 9)
      | 0 => {0, 2}
      | 1 => {0, 2}
      | 2 => {0, 5}
      | 3 => {0, 5}
      | 4 => {0, 7}
      | _ => {0, 8}
    refine ⟨W, strategyUses_iff.mpr fun t ↦ ⟨Set.toFinite _, by
        rcases t with _ | _ | _ | _ | _ | _ <;> exact pair_ncard_le_two _ _⟩,
      isWinningStrategy_iff.mpr ⟨6, ?_⟩⟩
    by_contra hemp
    obtain ⟨v, _, hvW, hvA⟩ := exists_finiteEscapeWalk_of_ne_empty _ _ _ _ hemp
    have hnot0 : ∀ t ≤ 6, v t ≠ 0 := fun t ht heq ↦ by
      have h := hvW t ht; rcases t with _ | _ | _ | _ | _ | _ | _ <;> simp [W, heq] at h
    have hv02 : v 0 ≠ 2 := fun h ↦ hvW 0 (by omega) (by simp [W, h])
    have hv12 : v 1 ≠ 2 := fun h ↦ hvW 1 (by omega) (by simp [W, h])
    have hv25 : v 2 ≠ 5 := fun h ↦ hvW 2 (by omega) (by simp [W, h])
    have hv35 : v 3 ≠ 5 := fun h ↦ hvW 3 (by omega) (by simp [W, h])
    have hv47 : v 4 ≠ 7 := fun h ↦ hvW 4 (by omega) (by simp [W, h])
    have hv58 : v 5 ≠ 8 := fun h ↦ hvW 5 (by omega) (by simp [W, h])
    have hv68 : v 6 ≠ 8 := fun h ↦ hvW 6 (by omega) (by simp [W, h])
    have hs0 := forbidH2_adj_step (hvA 0 (by omega)) (hnot0 0 (by omega)) (hnot0 1 (by omega))
    have hs1 := forbidH2_adj_step (hvA 1 (by omega)) (hnot0 1 (by omega)) (hnot0 2 (by omega))
    have hs2 := forbidH2_adj_step (hvA 2 (by omega)) (hnot0 2 (by omega)) (hnot0 3 (by omega))
    have hs3 := forbidH2_adj_step (hvA 3 (by omega)) (hnot0 3 (by omega)) (hnot0 4 (by omega))
    have hs4 := forbidH2_adj_step (hvA 4 (by omega)) (hnot0 4 (by omega)) (hnot0 5 (by omega))
    have hs5 := forbidH2_adj_step (hvA 5 (by omega)) (hnot0 5 (by omega)) (hnot0 6 (by omega))
    have hv1_not_123 : ¬ (v 1 = 1 ∨ v 1 = 2 ∨ v 1 = 3) := by
      intro hv1
      rcases hs0 with ⟨_, _, h2 | h2⟩ | ⟨_, h1, _⟩ | (⟨_, h1⟩ | ⟨_, h1 | h1⟩)
      · exact hv02 h2
      · exact hv12 h2
      · rcases h1 with h1 | h1 | h1 <;> rw [h1] at hv1 <;> exact absurd hv1 (by decide)
      · rw [h1] at hv1; exact absurd hv1 (by decide)
      · rw [h1] at hv1; exact absurd hv1 (by decide)
      · rw [h1] at hv1; exact absurd hv1 (by decide)
    have hv2_not_123 : ¬ (v 2 = 1 ∨ v 2 = 2 ∨ v 2 = 3) := by
      intro hv2
      rcases hs1 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | (⟨_, h2⟩ | ⟨_, h2 | h2⟩)
      · exact hv1_not_123 h1
      · rcases h2 with h2 | h2 | h2 <;> rw [h2] at hv2 <;> exact absurd hv2 (by decide)
      · rw [h2] at hv2; exact absurd hv2 (by decide)
      · rw [h2] at hv2; exact absurd hv2 (by decide)
      · rw [h2] at hv2; exact absurd hv2 (by decide)
    have hv3_78 : v 3 = 7 ∨ v 3 = 8 := by
      rcases hs2 with ⟨h2, _, _⟩ | ⟨_, _, h5 | h5⟩ | (⟨_, h3⟩ | ⟨_, h3 | h3⟩)
      · exact absurd h2 hv2_not_123
      · exact absurd h5 hv25
      · exact absurd h5 hv35
      · exact Or.inr h3
      · exact Or.inl h3
      · exact Or.inr h3
    have hv4_eq8 : v 4 = 8 := by
      rcases hs3 with ⟨h3, _, _⟩ | ⟨h3, _, _⟩ | (⟨_, h4⟩ | ⟨_, h4 | h4⟩)
      · rcases hv3_78 with h | h <;> rw [h] at h3 <;> exact absurd h3 (by decide)
      · rcases hv3_78 with h | h <;> rw [h] at h3 <;> exact absurd h3 (by decide)
      · exact h4
      · exact absurd h4 hv47
      · exact h4
    have hv5_eq7 : v 5 = 7 := by
      rcases hs4 with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | (⟨h4, _⟩ | ⟨_, h5 | h5⟩)
      · rw [hv4_eq8] at h4; exact absurd h4 (by decide)
      · rw [hv4_eq8] at h4; exact absurd h4 (by decide)
      · exact absurd (hv4_eq8.symm.trans h4) (by decide)
      · exact h5
      · exact absurd h5 hv58
    rcases hs5 with ⟨h5, _, _⟩ | ⟨h5, _, _⟩ | (⟨_, h6⟩ | ⟨h5, _⟩)
    · rw [hv5_eq7] at h5; exact absurd h5 (by decide)
    · rw [hv5_eq7] at h5; exact absurd h5 (by decide)
    · exact hv68 h6
    · exact absurd (hv5_eq7.symm.trans h5) (by decide)
  · by_contra hlt; push Not at hlt
    exact (huntingNumber_le_one_iff_not_hasForbidden forbidH2_isSymmetric).mp (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨id, Function.injective_id, fun _ _ h ↦ h⟩))))

private lemma forbidH3_adj_step {u v : Fin 8} (hadj : forbidH3.Adj u v)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ((u = 1 ∨ u = 2 ∨ u = 3) ∧ (v = 1 ∨ v = 2 ∨ v = 3) ∧ (u = 2 ∨ v = 2)) ∨
    ((u = 4 ∨ u = 5 ∨ u = 6) ∧ (v = 4 ∨ v = 5 ∨ v = 6) ∧ (u = 5 ∨ v = 5)) ∨
    (u = 7 ∧ v = 7) := by
  rcases (forbidH3_adj u v).mp hadj with h | h | h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hu0 | exact absurd rfl hv0 | simp

/-- Exact hunting number of the forbidden graph `forbidH3`. -/
theorem huntingNumber_forbidH3 : huntingNumber forbidH3 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [huntingNumber_le_iff]
    let W : ℕ → Set (Fin 8)
      | 0 => {0, 2}
      | 1 => {0, 2}
      | 2 => {0, 5}
      | 3 => {0, 5}
      | _ => {0, 7}
    refine ⟨W, strategyUses_iff.mpr fun t ↦ ⟨Set.toFinite _, by
        rcases t with _ | _ | _ | _ | _ <;> exact pair_ncard_le_two _ _⟩,
      isWinningStrategy_iff.mpr ⟨4, ?_⟩⟩
    by_contra hemp
    obtain ⟨v, _, hvW, hvA⟩ := exists_finiteEscapeWalk_of_ne_empty _ _ _ _ hemp
    have hnot0 : ∀ t ≤ 4, v t ≠ 0 := fun t ht heq ↦ by
      have h := hvW t ht; rcases t with _ | _ | _ | _ | _ <;> simp [W, heq] at h
    have hv02 : v 0 ≠ 2 := fun h ↦ hvW 0 (by omega) (by simp [W, h])
    have hv12 : v 1 ≠ 2 := fun h ↦ hvW 1 (by omega) (by simp [W, h])
    have hv25 : v 2 ≠ 5 := fun h ↦ hvW 2 (by omega) (by simp [W, h])
    have hv35 : v 3 ≠ 5 := fun h ↦ hvW 3 (by omega) (by simp [W, h])
    have hv47 : v 4 ≠ 7 := fun h ↦ hvW 4 (by omega) (by simp [W, h])
    have hs0 := forbidH3_adj_step (hvA 0 (by omega)) (hnot0 0 (by omega)) (hnot0 1 (by omega))
    have hs1 := forbidH3_adj_step (hvA 1 (by omega)) (hnot0 1 (by omega)) (hnot0 2 (by omega))
    have hs2 := forbidH3_adj_step (hvA 2 (by omega)) (hnot0 2 (by omega)) (hnot0 3 (by omega))
    have hs3 := forbidH3_adj_step (hvA 3 (by omega)) (hnot0 3 (by omega)) (hnot0 4 (by omega))
    have hv1_not_123 : ¬ (v 1 = 1 ∨ v 1 = 2 ∨ v 1 = 3) := by
      intro hv1
      rcases hs0 with ⟨_, _, h2 | h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1⟩
      · exact hv02 h2
      · exact hv12 h2
      · rcases h1 with h1 | h1 | h1 <;> rw [h1] at hv1 <;> exact absurd hv1 (by decide)
      · rw [h1] at hv1; exact absurd hv1 (by decide)
    have hv2_not_123 : ¬ (v 2 = 1 ∨ v 2 = 2 ∨ v 2 = 3) := by
      intro hv2
      rcases hs1 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2⟩
      · exact hv1_not_123 h1
      · rcases h2 with h2 | h2 | h2 <;> rw [h2] at hv2 <;> exact absurd hv2 (by decide)
      · rw [h2] at hv2; exact absurd hv2 (by decide)
    have hv3_eq7 : v 3 = 7 := by
      rcases hs2 with ⟨h2, _, _⟩ | ⟨_, _, h5 | h5⟩ | ⟨_, h3⟩
      · exact absurd h2 hv2_not_123
      · exact absurd h5 hv25
      · exact absurd h5 hv35
      · exact h3
    rcases hs3 with ⟨h3, _, _⟩ | ⟨h3, _, _⟩ | ⟨_, h4⟩
    · rw [hv3_eq7] at h3; exact absurd h3 (by decide)
    · rw [hv3_eq7] at h3; exact absurd h3 (by decide)
    · exact hv47 h4
  · by_contra hlt; push Not at hlt
    exact (huntingNumber_le_one_iff_not_hasForbidden forbidH3_isSymmetric).mp (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨id, Function.injective_id, fun _ _ h ↦ h⟩)))))

private lemma forbidH4_adj_step {u v : Fin 7} (hadj : forbidH4.Adj u v)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ((u = 1 ∨ u = 2 ∨ u = 3) ∧ (v = 1 ∨ v = 2 ∨ v = 3) ∧ (u = 2 ∨ v = 2)) ∨
    ((u = 4 ∨ u = 5 ∨ u = 6) ∧ (v = 4 ∨ v = 5 ∨ v = 6) ∧ (u = 5 ∨ v = 5)) := by
  rcases (forbidH4_adj u v).mp hadj with h | h | h | h | h | h | h <;>
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hu0 | exact absurd rfl hv0 | simp

/-- Exact hunting number of the forbidden graph `forbidH4`. -/
theorem huntingNumber_forbidH4 : huntingNumber forbidH4 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [huntingNumber_le_iff]
    let W : ℕ → Set (Fin 7)
      | 0 => {0, 2}
      | 1 => {0, 2}
      | _ => {0, 5}
    refine ⟨W, strategyUses_iff.mpr fun t ↦ ⟨Set.toFinite _, by
        rcases t with _ | _ | _ <;> exact pair_ncard_le_two _ _⟩,
      isWinningStrategy_iff.mpr ⟨3, ?_⟩⟩
    by_contra hemp
    obtain ⟨v, _, hvW, hvA⟩ := exists_finiteEscapeWalk_of_ne_empty _ _ _ _ hemp
    have hnot0 : ∀ t ≤ 3, v t ≠ 0 := fun t ht heq ↦ by
      have h := hvW t ht; rcases t with _ | _ | _ | _ <;> simp [W, heq] at h
    have hv02 : v 0 ≠ 2 := fun h ↦ hvW 0 (by omega) (by simp [W, h])
    have hv12 : v 1 ≠ 2 := fun h ↦ hvW 1 (by omega) (by simp [W, h])
    have hv25 : v 2 ≠ 5 := fun h ↦ hvW 2 (by omega) (by simp [W, h])
    have hv35 : v 3 ≠ 5 := fun h ↦ hvW 3 (by omega) (by simp [W, h])
    have hs0 := forbidH4_adj_step (hvA 0 (by omega)) (hnot0 0 (by omega)) (hnot0 1 (by omega))
    have hs1 := forbidH4_adj_step (hvA 1 (by omega)) (hnot0 1 (by omega)) (hnot0 2 (by omega))
    have hs2 := forbidH4_adj_step (hvA 2 (by omega)) (hnot0 2 (by omega)) (hnot0 3 (by omega))
    have hv1_not_123 : ¬ (v 1 = 1 ∨ v 1 = 2 ∨ v 1 = 3) := by
      intro hv1
      rcases hs0 with ⟨_, _, h2 | h2⟩ | ⟨_, h1, _⟩
      · exact hv02 h2
      · exact hv12 h2
      · rcases h1 with h1 | h1 | h1 <;> rw [h1] at hv1 <;> exact absurd hv1 (by decide)
    have hv2_not_123 : ¬ (v 2 = 1 ∨ v 2 = 2 ∨ v 2 = 3) := by
      intro hv2
      rcases hs1 with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
      · exact hv1_not_123 h1
      · rcases h2 with h2 | h2 | h2 <;> rw [h2] at hv2 <;> exact absurd hv2 (by decide)
    rcases hs2 with ⟨h2, _, _⟩ | ⟨_, _, h5 | h5⟩
    · exact hv2_not_123 h2
    · exact hv25 h5
    · exact hv35 h5
  · by_contra hlt; push Not at hlt
    exact (huntingNumber_le_one_iff_not_hasForbidden forbidH4_isSymmetric).mp (by omega)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨id, Function.injective_id, fun _ _ h ↦ h⟩)))))

/-- The `3`-vertex path `0 - 1 - 2` with a self-loop at the middle vertex `1`. -/
def loopedPathThree : Digraph (Fin 3) where
  Adj u v := s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 1)

lemma loopedPathThree_def :
    loopedPathThree =
      ⟨fun u v ↦ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 1)⟩ := by
  rfl

@[simp]
lemma loopedPathThree_adj (u v : Fin 3) :
    loopedPathThree.Adj u v ↔ s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(1, 1) := by
  rfl

lemma loopedPathThree_isSymmetric : loopedPathThree.IsSymmetric := fun u v h ↦ by
  simpa [Sym2.eq_swap] using h

private lemma loopedPathThree_acyclic_aux :
    ∀ v u w : Fin 3,
      (v ≠ u ∧ (s(v, u) = s(0, 1) ∨ s(v, u) = s(1, 2) ∨ s(v, u) = s(1, 1))) →
      (v ≠ w ∧ (s(v, w) = s(0, 1) ∨ s(v, w) = s(1, 2) ∨ s(v, w) = s(1, 1))) →
      u.1 ≤ v.1 → w.1 ≤ v.1 → u = w := by
  decide

/-- Non-vacuity witness: `loopedPathThree` is a looped graph with hunting number `1`. -/
theorem huntingNumber_loopedPathThree : huntingNumber loopedPathThree = 1 := by
  have hne : loopedPathThree ≠ ⊥ := fun h ↦ by
    have hadj : loopedPathThree.Adj 0 1 := by simp
    rw [h] at hadj; exact hadj
  refine (huntingNumber_eq_one_iff_not_hasForbidden loopedPathThree_isSymmetric hne).mpr ?_
  rintro (hcyc | hloops | h1 | h2 | h3 | h4)
  · apply hcyc
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun i : Fin 3 ↦ i.1)
      fun v u w hvu hvw hu hw ↦ ?_
    rw [looplessSimpleGraph_adj, loopedPathThree_adj] at hvu hvw
    exact loopedPathThree_acyclic_aux v u w hvu hvw hu hw
  · obtain ⟨a, b, hab, ha, hb, _⟩ := hloops
    have hloop_eq : ∀ x : Fin 3, loopedPathThree.Adj x x → x = 1 := fun x hx ↦ by
      fin_cases x <;> simp at hx ⊢
    exact hab ((hloop_eq a ha).trans (hloop_eq b hb).symm)
  · obtain ⟨_, hinj, _⟩ := h1
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  · obtain ⟨_, hinj, _⟩ := h2
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  · obtain ⟨_, hinj, _⟩ := h3
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  · obtain ⟨_, hinj, _⟩ := h4
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard

end Papers.arxiv_2502_15982
