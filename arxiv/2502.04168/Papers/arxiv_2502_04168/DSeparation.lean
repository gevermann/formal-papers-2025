module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carla Ferradini, Victor Gitton, V.
   Vilasini, "Cyclic quantum causal modelling with a graph separation theorem", arXiv:2502.04168
   (v1), https://arxiv.org/abs/2502.04168. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2502_04168.AcyclicProb
public import PaperLib.Statistics.Causal.DSeparation
public import PaperLib.Probability.GraphicalModel.DSeparation
public import PaperLib.Probability.GraphicalModel.Graphoid
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# Elementary Motifs, Blocked Paths, and Quantum $d$-Separation Soundness

Formalizes Section 5.1 of `arXiv:2502.04168v1` under standard
Lean axioms: elementary 3- and 4-vertex DAG motifs, blocked paths and $d$-separation, discrete
conditional independence bridges, and Soundness of Theorem 12. Source discrepancies: none.
-/
@[expose] public section
namespace Papers.arxiv_2502_04168
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder
open ProbabilityTheory QuantumInformation Relation
/-! ### 1. Elementary 3- and 4-vertex DAG motifs (`gencyclic.tex:1084-1103`) -/
section ElementaryMotifs
private lemma isAcyclic_of_nat_rank {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hf : ∀ {a b : V}, D.Adj a b → f a < f b) : D.IsAcyclic := by
  have hlt : ∀ {a b : V}, TransGen D.Adj a b → f a < f b := by
    intro a b hab; induction hab with
    | single h => exact hf h
    | tail _ h ih => exact ih.trans (hf h)
  exact fun v hv ↦ Nat.lt_irrefl (f v) (hlt hv)
/-- Three-vertex chain digraph $A \to C \to B$ (`0 → 1 → 2` on `Fin 3`). -/
def chainDigraph : Digraph (Fin 3) where Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
lemma chainDigraph_def : chainDigraph = ⟨fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩ := rfl
@[simp, grind =] theorem chainDigraph_adj (u v : Fin 3) :
    chainDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := .rfl
theorem chainDigraph_isAcyclic : chainDigraph.IsAcyclic :=
  isAcyclic_of_nat_rank Fin.val (by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
theorem not_isDSeparated_chainDigraph_empty : ¬ chainDigraph.IsDSeparated {0} {2} ∅ := fun h ↦ by
  have h01 : chainDigraph.Adj 0 1 := .inl ⟨rfl, rfl⟩
  have h12 : chainDigraph.Adj 1 2 := .inr ⟨rfl, rfl⟩
  exact h ⟨0, rfl, 2, rfl, .consFwd h01 (.consFwd h12 .nil), by simp⟩
theorem isDSeparated_chainDigraph_singleton : chainDigraph.IsDSeparated {0} {2} {1} := by
  rw [Digraph.isDSeparated_iff_isMoralSeparated]; rintro _ rfl _ rfl hxA hyA p
  cases p with
  | @cons _ w _ hadj rest =>
    refine ⟨w, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest), ?_⟩
    rcases hadj with ⟨hne, h | h | ⟨_, hc1, hc2⟩⟩
    · rcases Digraph.induce_adj.mp h with ⟨_, hw⟩ | ⟨h0, _⟩; exacts [hw, by simp at h0]
    · have h' := Digraph.induce_adj.mp h; simp at h'
    · rcases Digraph.induce_adj.mp hc1 with ⟨_, hc⟩ | ⟨h0, _⟩; swap; · simp at h0
      have h2 := Digraph.induce_adj.mp hc2; rw [hc] at h2; rcases h2 with ⟨hw, _⟩ | ⟨_, h12⟩
      exacts [(hne (Subtype.ext hw.symm)).elim, by simp at h12]
/-- Three-vertex fork digraph $A \leftarrow C \to B$ (`0 ← 1 → 2`). -/
def forkDigraph : Digraph (Fin 3) where Adj u v := (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)
lemma forkDigraph_def : forkDigraph = ⟨fun u v : Fin 3 ↦ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2)⟩ := rfl
@[simp, grind =] theorem forkDigraph_adj (u v : Fin 3) :
    forkDigraph.Adj u v ↔ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) := .rfl
theorem forkDigraph_isAcyclic : forkDigraph.IsAcyclic :=
  isAcyclic_of_nat_rank (fun | 1 => 0 | 0 => 1 | 2 => 2)
    (by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
theorem not_isDSeparated_forkDigraph_empty : ¬ forkDigraph.IsDSeparated {0} {2} ∅ := fun h ↦ by
  have h10 : forkDigraph.Adj 1 0 := .inl ⟨rfl, rfl⟩
  have h12 : forkDigraph.Adj 1 2 := .inr ⟨rfl, rfl⟩
  exact h ⟨0, rfl, 2, rfl, .consBwd h10 (.consFwd h12 .nil), by simp⟩
theorem isDSeparated_forkDigraph_singleton : forkDigraph.IsDSeparated {0} {2} {1} := by
  rw [Digraph.isDSeparated_iff_isMoralSeparated]; rintro _ rfl _ rfl hxA hyA p
  cases p with
  | @cons _ w _ hadj rest =>
    refine ⟨w, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support rest), ?_⟩
    rcases hadj with ⟨_, h | h | ⟨_, hc1, _⟩⟩
    · have h' := Digraph.induce_adj.mp h; simp at h'
    · rcases Digraph.induce_adj.mp h with ⟨hw, _⟩ | ⟨hw, _⟩ <;> exact hw
    · have h1 := Digraph.induce_adj.mp hc1; simp at h1
/-- Three-vertex collider digraph $A \to C \leftarrow B$ (`0 → 1 ← 2`). -/
abbrev colliderDigraph3 : Digraph (Fin 3) := Digraph.colliderDigraphFinThree
theorem colliderDigraph3_isAcyclic : colliderDigraph3.IsAcyclic :=
  Digraph.isAcyclic_colliderDigraphFinThree
theorem isDSeparated_colliderDigraph3_empty : colliderDigraph3.IsDSeparated {0} {2} ∅ :=
  Digraph.isDSeparated_colliderDigraphFinThree_empty
theorem not_isDSeparated_colliderDigraph3_singleton : ¬ colliderDigraph3.IsDSeparated {0} {2} {1} :=
  Digraph.not_isDSeparated_colliderDigraphFinThree_singleton
/-- Four-vertex collider-with-descendant digraph $A \to C \leftarrow B$, $C \to D$
(`0 → 1 ← 2`, `1 → 3` on `Fin 4`). -/
def colliderDescDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3)
lemma colliderDescDigraph_def : colliderDescDigraph =
    ⟨fun u v : Fin 4 ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3)⟩ := rfl
@[simp, grind =] theorem colliderDescDigraph_adj (u v : Fin 4) :
    colliderDescDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) := .rfl
theorem colliderDescDigraph_isAcyclic : colliderDescDigraph.IsAcyclic :=
  isAcyclic_of_nat_rank (fun | 0 => 0 | 2 => 1 | 1 => 2 | 3 => 3)
    (by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
theorem isDSeparated_colliderDescDigraph_empty : colliderDescDigraph.IsDSeparated {0} {2} ∅ := by
  have hanc : colliderDescDigraph.IsAncestralSet ({0, 2} : Set (Fin 4)) := by
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hv <;> simp at hv
  have hmem (u : colliderDescDigraph.ancestorSet ({0} ∪ {2} ∪ ∅)) : u.1 = 0 ∨ u.1 = 2 := by
    obtain ⟨z, hz, huz⟩ := u.2; simp only [Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff] at hz; simpa using hanc.mem_of_reflTransGen huz (by simp [hz])
  rw [Digraph.isDSeparated_iff_isMoralSeparated]; rintro _ rfl _ rfl hxA hyA p; exfalso
  cases p with
  | @cons _ w _ hadj _ =>
    rcases hadj.2 with h | h | ⟨c, hc1, _⟩
    · have h' := Digraph.induce_adj.mp h; rcases hmem w with hw | hw <;> simp [hw] at h'
    · have h' := Digraph.induce_adj.mp h; simp at h'
    · have h' := Digraph.induce_adj.mp hc1; rcases hmem c with hc | hc <;> simp [hc] at h'
theorem not_isDSeparated_colliderDescDigraph_one :
    ¬ colliderDescDigraph.IsDSeparated {0} {2} {1} := fun h ↦ by
  have h01 : colliderDescDigraph.Adj 0 1 := .inl ⟨rfl, rfl⟩
  have h21 : colliderDescDigraph.Adj 2 1 := .inr (.inl ⟨rfl, rfl⟩)
  exact h ⟨0, rfl, 2, rfl, .consFwd h01 (.consBwd h21 .nil),
    by simp, colliderDescDigraph.subset_ancestorSet {1} rfl, by simp⟩
theorem not_isDSeparated_colliderDescDigraph_three :
    ¬ colliderDescDigraph.IsDSeparated {0} {2} {3} := fun h ↦ by
  have h01 : colliderDescDigraph.Adj 0 1 := .inl ⟨rfl, rfl⟩
  have h21 : colliderDescDigraph.Adj 2 1 := .inr (.inl ⟨rfl, rfl⟩)
  have h13 : colliderDescDigraph.Adj 1 3 := .inr (.inr ⟨rfl, rfl⟩)
  exact h ⟨0, rfl, 2, rfl, .consFwd h01 (.consBwd h21 .nil),
    by simp, ⟨3, rfl, .single h13⟩, by simp⟩
end ElementaryMotifs
/-! ### 2. Blocked paths, $d$-separation, and conditional independence bridges -/
section Bridges
variable {V : Type*}
namespace SignedWalk
variable {G : Digraph V}
/-- Blocked signed walk predicate: interior chain/fork in `Z` or collider
with `G.descendantSet {w} ∩ Z = ∅`. -/
def IsBlockedBy (Z : Set V) : ∀ {u v : V}, Digraph.SignedWalk G u v → Prop
  | _, _, .nil | _, _, .consFwd _ .nil | _, _, .consBwd _ .nil => False
  | _, _, @Digraph.SignedWalk.consFwd _ _ _ m _ _ (.consFwd h₂ r) =>
      m ∈ Z ∨ IsBlockedBy Z (.consFwd h₂ r)
  | _, _, @Digraph.SignedWalk.consFwd _ _ _ m _ _ (.consBwd h₂ r) =>
      G.descendantSet {m} ∩ Z = ∅ ∨ IsBlockedBy Z (.consBwd h₂ r)
  | _, _, @Digraph.SignedWalk.consBwd _ _ _ m _ _ (.consFwd h₂ r) =>
      m ∈ Z ∨ IsBlockedBy Z (.consFwd h₂ r)
  | _, _, @Digraph.SignedWalk.consBwd _ _ _ m _ _ (.consBwd h₂ r) =>
      m ∈ Z ∨ IsBlockedBy Z (.consBwd h₂ r)
@[simp] theorem isBlockedBy_nil {Z : Set V} {u : V} :
    IsBlockedBy Z (.nil : Digraph.SignedWalk G u u) ↔ False := .rfl
@[simp] theorem isBlockedBy_consFwd_nil {Z : Set V} {u v : V} (h : G.Adj u v) :
    IsBlockedBy Z (.consFwd h .nil) ↔ False := .rfl
@[simp] theorem isBlockedBy_consBwd_nil {Z : Set V} {u v : V} (h : G.Adj v u) :
    IsBlockedBy Z (.consBwd h .nil) ↔ False := .rfl
private lemma descendantSet_singleton_inter_eq_empty_iff {m : V} {Z : Set V} :
    G.descendantSet {m} ∩ Z = ∅ ↔ m ∉ G.ancestorSet Z := by
  rw [Set.eq_empty_iff_forall_notMem, Digraph.mem_ancestorSet_iff]; push Not
  exact ⟨fun h z hz hmz ↦ h z ⟨⟨m, rfl, hmz⟩, hz⟩,
    fun h z ⟨⟨w, hw, hwz⟩, hz⟩ ↦ h z hz (Set.mem_singleton_iff.mp hw ▸ hwz)⟩
/-- Duality between Pearl's `IsActive` and absence of `IsBlockedBy` plus endpoint avoidance. -/
theorem isActive_iff_not_isBlockedBy {Z : Set V} : ∀ {u v : V} (w : Digraph.SignedWalk G u v),
    w.IsActive Z ↔ u ∉ Z ∧ v ∉ Z ∧ ¬ IsBlockedBy Z w
  | _, _, .nil | _, _, .consFwd _ .nil | _, _, .consBwd _ .nil => by simp
  | u, v, .consFwd _ (.consFwd h₂ r) => by
    rw [Digraph.SignedWalk.isActive_consFwd_consFwd, isActive_iff_not_isBlockedBy (.consFwd h₂ r)]
    change _ ↔ u ∉ Z ∧ v ∉ Z ∧ ¬ (_ ∈ Z ∨ IsBlockedBy Z (.consFwd h₂ r)); tauto
  | u, v, @Digraph.SignedWalk.consFwd _ _ _ m _ _ (.consBwd _ r) => by
    rw [Digraph.SignedWalk.isActive_consFwd_consBwd, isActive_iff_not_isBlockedBy r]
    cases r with
    | nil =>
      change _ ↔ u ∉ Z ∧ v ∉ Z ∧ ¬ (G.descendantSet {m} ∩ Z = ∅ ∨ False)
      rw [descendantSet_singleton_inter_eq_empty_iff]; tauto
    | consFwd _ _ | consBwd _ _ =>
      change _ ↔ u ∉ Z ∧ v ∉ Z ∧ ¬ (G.descendantSet {m} ∩ Z = ∅ ∨ (_ ∈ Z ∨ IsBlockedBy Z _))
      rw [descendantSet_singleton_inter_eq_empty_iff]; tauto
  | u, v, .consBwd _ (.consFwd h₂ r) => by
    rw [Digraph.SignedWalk.isActive_consBwd, isActive_iff_not_isBlockedBy (.consFwd h₂ r)]
    change _ ↔ u ∉ Z ∧ v ∉ Z ∧ ¬ (_ ∈ Z ∨ IsBlockedBy Z (.consFwd h₂ r)); tauto
  | u, v, .consBwd _ (.consBwd h₂ r) => by
    rw [Digraph.SignedWalk.isActive_consBwd, isActive_iff_not_isBlockedBy (.consBwd h₂ r)]
    change _ ↔ u ∉ Z ∧ v ∉ Z ∧ ¬ (_ ∈ Z ∨ IsBlockedBy Z (.consBwd h₂ r)); tauto
end SignedWalk
/-- Blocked undirected skeleton walk predicate matching Definition 10. -/
def WalkIsBlockedBy (G : Digraph V) (Z : Set V) {u v : V}
    (p : G.toSimpleGraphInclusive.Walk u v) : Prop :=
  ∃ k : ℕ, k + 1 < p.length ∧
    ((G.Adj (p.getVert k) (p.getVert (k + 1)) ∧ G.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) ∧
        G.descendantSet {p.getVert (k + 1)} ∩ Z = ∅) ∨
      (¬ (G.Adj (p.getVert k) (p.getVert (k + 1)) ∧
          G.Adj (p.getVert (k + 2)) (p.getVert (k + 1))) ∧ p.getVert (k + 1) ∈ Z))
lemma walkIsBlockedBy_def (G : Digraph V) (Z : Set V) {u v : V}
    (p : G.toSimpleGraphInclusive.Walk u v) : WalkIsBlockedBy G Z p =
    (∃ k : ℕ, k + 1 < p.length ∧
      ((G.Adj (p.getVert k) (p.getVert (k + 1)) ∧ G.Adj (p.getVert (k + 2)) (p.getVert (k + 1)) ∧
          G.descendantSet {p.getVert (k + 1)} ∩ Z = ∅) ∨
        (¬ (G.Adj (p.getVert k) (p.getVert (k + 1)) ∧
            G.Adj (p.getVert (k + 2)) (p.getVert (k + 1))) ∧ p.getVert (k + 1) ∈ Z))) := rfl
theorem isActiveWalk_iff_not_walkIsBlockedBy {G : Digraph V} {Z : Set V} {u v : V}
    (p : G.toSimpleGraphInclusive.Walk u v) :
    G.IsActiveWalk Z p ↔ u ∉ Z ∧ v ∉ Z ∧ ¬ WalkIsBlockedBy G Z p := by
  rw [Digraph.isActiveWalk_iff, walkIsBlockedBy_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_; push Not
  refine forall₂_congr fun k _ ↦ ?_
  have hanc : (G.descendantSet {p.getVert (k + 1)} ∩ Z).Nonempty ↔
      p.getVert (k + 1) ∈ G.ancestralClosure Z := by
    rw [Set.nonempty_iff_ne_empty, ne_eq, SignedWalk.descendantSet_singleton_inter_eq_empty_iff,
      not_not]; rfl
  rw [hanc]; tauto
/-- Equivalence of `G.IsDSeparated V₁ V₂ V₃` with every signed walk being blocked by `V₃`. -/
theorem isDSeparated_iff_forall_isBlockedBy {G : Digraph V} {V₁ V₂ V₃ : Set V}
    (h13 : Disjoint V₁ V₃) (h23 : Disjoint V₂ V₃) : G.IsDSeparated V₁ V₂ V₃ ↔
      ∀ u ∈ V₁, ∀ v ∈ V₂, ∀ w : Digraph.SignedWalk G u v, SignedWalk.IsBlockedBy V₃ w := by
  rw [Digraph.isDSeparated_iff]; push Not
  refine forall₂_congr fun u hu ↦ forall₂_congr fun v hv ↦ forall_congr' fun w ↦ ?_
  rw [SignedWalk.isActive_iff_not_isBlockedBy]
  have := Set.disjoint_left.mp h13 hu; have := Set.disjoint_left.mp h23 hv; tauto
/-- Equivalence of `Digraph.IsDSeparated` and `Digraph.DSeparated` on any acyclic digraph. -/
theorem isDSeparated_iff_dSeparated {G : Digraph V} (hG : G.IsAcyclic) (V₁ V₂ V₃ : Set V) :
    G.IsDSeparated V₁ V₂ V₃ ↔ G.DSeparated V₁ V₂ V₃ := by
  rw [Digraph.isDSeparated_iff_isMoralSeparated,
    hG.dSeparated_iff_separates_moralGraph_induce_ancestralClosure,
    Digraph.isMoralSeparated_iff, SimpleGraph.separates_def]
  exact ⟨fun h a ha b hb p ↦ h ha hb a.2 b.2 p, fun h _ hx _ hy _ _ p ↦ h hx hy p⟩
/-- On a DAG, `G.IsDSeparated V₁ V₂ V₃` holds iff every simple path (`IsPath`) is blocked by `V₃`
(`Digraph.IsAcyclic.exists_isActiveWalk_iff_exists_isActiveTrail`). -/
theorem isDSeparated_iff_forall_isPath_walkIsBlockedBy {G : Digraph V} (hG : G.IsAcyclic)
    {V₁ V₂ V₃ : Set V} (h13 : Disjoint V₁ V₃) (h23 : Disjoint V₂ V₃) :
    G.IsDSeparated V₁ V₂ V₃ ↔ ∀ u ∈ V₁, ∀ v ∈ V₂, ∀ p : G.toSimpleGraphInclusive.Walk u v,
      p.IsPath → WalkIsBlockedBy G V₃ p := by
  rw [isDSeparated_iff_dSeparated hG, show G.DSeparated V₁ V₂ V₃ ↔ ¬ ∃ a ∈ V₁, ∃ b ∈ V₂,
      ∃ p : G.toSimpleGraphInclusive.Walk a b, G.IsActiveTrail V₃ p by
    rw [Digraph.dSeparated_iff]; push Not; rfl]; push Not
  refine forall₂_congr fun u hu ↦ forall₂_congr fun v hv ↦ forall_congr' fun p ↦ ?_
  rw [Digraph.isActiveTrail_iff, isActiveWalk_iff_not_walkIsBlockedBy]
  have := Set.disjoint_left.mp h13 hu; have := Set.disjoint_left.mp h23 hv; tauto
/-- Pullback of a vertex subset `S : Set V` to the observed subtype `CG.observed`. -/
def obsSubset (CG : CausalGraph V) (S : Set V) : Set CG.observed := Subtype.val ⁻¹' S
lemma obsSubset_def (CG : CausalGraph V) (S : Set V) : obsSubset CG S = Subtype.val ⁻¹' S := rfl
@[simp, grind =] theorem mem_obsSubset_iff {CG : CausalGraph V} {S : Set V} {v : CG.observed} :
    v ∈ obsSubset CG S ↔ v.1 ∈ S := .rfl
@[simp] theorem obsSubset_empty (CG : CausalGraph V) : obsSubset CG ∅ = ∅ := rfl
@[simp] theorem obsSubset_union (CG : CausalGraph V) (S T : Set V) :
    obsSubset CG (S ∪ T) = obsSubset CG S ∪ obsSubset CG T := rfl
theorem disjoint_obsSubset {CG : CausalGraph V} {S T : Set V} (h : Disjoint S T) :
    Disjoint (obsSubset CG S) (obsSubset CG T) := h.preimage Subtype.val
section ObsCondIndep
variable [Fintype V] {CG : CausalGraph V} (hG : CG.graph.IsAcyclic) [Fintype CG.observed]
  (CM : CausalModel CG)
/-- Marginal conditional probability $\mathcal{P}(A \mid C)(x) =
\mathcal{P}(A \cup C)(x) / \mathcal{P}(C)(x)$. -/
noncomputable def obsCondProb (A C : Set V) (x : CM.JointOutcome) : ℝ :=
  cylinderMarginal (CM.acyclicProb hG) (obsSubset CG (A ∪ C)) x /
    cylinderMarginal (CM.acyclicProb hG) (obsSubset CG C) x
lemma obsCondProb_def (A C : Set V) (x : CM.JointOutcome) : obsCondProb hG CM A C x =
    cylinderMarginal (CM.acyclicProb hG) (obsSubset CG (A ∪ C)) x /
      cylinderMarginal (CM.acyclicProb hG) (obsSubset CG C) x := rfl
/-- Multiplicative cylinder-marginal form of `configCondIndep` on observed subsets. -/
theorem acyclicProb_configCondIndep_iff_cylinderMarginal [DecidableEq CG.observed]
    {V₁ V₂ : Set V} (h12 : Disjoint V₁ V₂) (V₃ : Set V) :
    configCondIndep (CM.isProbDist_acyclicProb hG)
        (obsSubset CG V₁) (obsSubset CG V₂) (obsSubset CG V₃) ↔
      ∀ x : CM.JointOutcome,
        cylinderMarginal (CM.acyclicProb hG) (obsSubset CG (V₁ ∪ V₂ ∪ V₃)) x *
          cylinderMarginal (CM.acyclicProb hG) (obsSubset CG V₃) x =
        cylinderMarginal (CM.acyclicProb hG) (obsSubset CG (V₁ ∪ V₃)) x *
          cylinderMarginal (CM.acyclicProb hG) (obsSubset CG (V₂ ∪ V₃)) x :=
  configCondIndep_iff_cylinderMarginal_of_disjoint
    (CM.isProbDist_acyclicProb hG) (disjoint_obsSubset h12)
/-- Conditional-probability form $\mathcal{P}(x_1, x_2 \mid x_3) =
\mathcal{P}(x_1 \mid x_3)\mathcal{P}(x_2 \mid x_3)$. -/
theorem acyclicProb_configCondIndep_iff_obsCondProb [DecidableEq CG.observed]
    {V₁ V₂ : Set V} (h12 : Disjoint V₁ V₂) (V₃ : Set V) :
    configCondIndep (CM.isProbDist_acyclicProb hG)
        (obsSubset CG V₁) (obsSubset CG V₂) (obsSubset CG V₃) ↔
      ∀ x : CM.JointOutcome, 0 < cylinderMarginal (CM.acyclicProb hG) (obsSubset CG V₃) x →
        obsCondProb hG CM (V₁ ∪ V₂) V₃ x =
          obsCondProb hG CM V₁ V₃ x * obsCondProb hG CM V₂ V₃ x := by
  rw [acyclicProb_configCondIndep_iff_cylinderMarginal hG CM h12 V₃]
  refine forall_congr' fun x ↦ ⟨fun heq hpos ↦ ?_, fun hcond ↦ ?_⟩
  · have hne := hpos.ne'; dsimp only [obsCondProb]
    rw [div_mul_div_comm, div_eq_div_iff hne (mul_ne_zero hne hne), mul_assoc, mul_left_comm, heq]
    ring
  · rcases eq_or_lt_of_le (cylinderMarginal_nonneg (CM.acyclicProb_nonneg hG)
        (obsSubset CG V₃) x) with hp3_zero | hpos
    · have h0 : cylinderMarginal (CM.acyclicProb hG) (obsSubset CG (V₁ ∪ V₃)) x = 0 :=
        le_antisymm ((cylinderMarginal_mono_subset (CM.acyclicProb_nonneg hG)
          (fun _ hv ↦ Or.inr hv) x).trans_eq hp3_zero.symm)
          (cylinderMarginal_nonneg (CM.acyclicProb_nonneg hG) _ x)
      rw [← hp3_zero, h0, mul_zero, zero_mul]
    · have hne := hpos.ne'; have h := hcond hpos; dsimp only [obsCondProb] at h
      rw [div_mul_div_comm, div_eq_div_iff hne (mul_ne_zero hne hne)] at h
      exact mul_right_cancel₀ hne (by linarith)
end ObsCondIndep
end Bridges
/-! ### 3. Theorem 12: Quantum $d$-separation Soundness & Completeness -/
section Soundness
private lemma sum_equiv_two {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → α → ℂ) :
    (∑ a, ∑ a', f a a') = ∑ b, ∑ b', f (e.symm b) (e.symm b') := by
  rw [Fintype.sum_equiv e _ (fun b ↦ ∑ a', f (e.symm b) a') (fun _ ↦ by rw [e.symm_apply_apply])]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_equiv e _ _ (fun _ ↦ by rw [e.symm_apply_apply])
private lemma trace_stdBasis_eq {I : Type*} [Fintype I] [DecidableEq I] (a a' : I) :
    CStarMatrix.trace (CStarMatrix.stdBasis a a' : CStarMatrix I I ℂ) =
      if a = a' then 1 else 0 := by
  have h := CStarMatrix.trace_mul_stdBasis (1 : CStarMatrix I I ℂ) a a'
  rw [one_mul, CStarMatrix.one_apply] at h; by_cases ha : a = a' <;> simp [h, ha, eq_comm]
private structure OutCfg {V : Type*} (D : Digraph V) (EB : D.arcSet → Type*) (S : Set V) where
  val : ∀ v : S, EdgeConfig EB (outEdges D v.1)
private lemma OutCfg.ext {V : Type*} {D : Digraph V} {EB : D.arcSet → Type*} {S : Set V}
    {g₁ g₂ : OutCfg D EB S} (h : ∀ v, g₁.val v = g₂.val v) : g₁ = g₂ := by
  cases g₁; cases g₂; congr; exact funext h
private noncomputable instance instFintypeOutCfg {V : Type*} [Finite V] {D : Digraph V}
    {EB : D.arcSet → Type*} [∀ e, Finite (EB e)] {S : Set V} : Fintype (OutCfg D EB S) :=
  have : Finite (OutCfg D EB S) :=
    Finite.of_equiv _ ⟨OutCfg.mk, OutCfg.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  Fintype.ofFinite _
section SoundnessHelpers
variable {V : Type*} {D : Digraph V} {EB : D.arcSet → Type*}
private def inCfg (g : ∀ v : V, EdgeConfig EB (outEdges D v)) (v : V) :
    EdgeConfig EB (inEdges D v) := ⟨fun e ↦ (g e.1.1.1).coord ⟨e.1, rfl⟩⟩
private noncomputable def liftCfg (b₀ : ∀ v, EdgeConfig EB (outEdges D v)) {W : Set V}
    (g : OutCfg D EB W) (v : V) : EdgeConfig EB (outEdges D v) :=
  @dite _ (v ∈ W) (Classical.propDecidable _) (fun hv ↦ g.val ⟨v, hv⟩) (fun _ ↦ b₀ v)
private lemma liftCfg_of_mem (b₀ : ∀ v, EdgeConfig EB (outEdges D v)) {W : Set V}
    (g : OutCfg D EB W) {v : V} (hv : v ∈ W) : liftCfg b₀ g v = g.val ⟨v, hv⟩ := dite_eq_left hv
private def bdEq {W : Set V} (g g' : OutCfg D EB W) : Prop :=
  ∀ (v : W) (e : outEdges D v.1), e.1.1.2 ∉ W → (g.val v).coord e = (g'.val v).coord e
private noncomputable def vertW [Fintype V] [∀ e, Fintype (EB e)]
    (b₀ : ∀ v, EdgeConfig EB (outEdges D v)) {W : Set V}
    (T : ∀ v : V, EdgeOp EB (inEdges D v) →CP EdgeOp EB (outEdges D v))
    (g g' : OutCfg D EB W) (v : V) : ℂ :=
  @dite _ (v ∈ W) (Classical.propDecidable _)
    (fun hv ↦ T v (CStarMatrix.stdBasis (inCfg (liftCfg b₀ g) v) (inCfg (liftCfg b₀ g') v))
      (g.val ⟨v, hv⟩) (g'.val ⟨v, hv⟩)) (fun _ ↦ 1)
private noncomputable def ancestralWeight [Fintype V] [∀ e, Fintype (EB e)]
    (b₀ : ∀ v, EdgeConfig EB (outEdges D v)) (W : Set V)
    (T : ∀ v : V, EdgeOp EB (inEdges D v) →CP EdgeOp EB (outEdges D v)) : ℂ :=
  ∑ g : OutCfg D EB W, ∑ g' : OutCfg D EB W,
    @ite _ (bdEq g g') (Classical.propDecidable _) (∏ v : V, vertW b₀ T g g' v) 0
end SoundnessHelpers
section MargHelpers
variable {V : Type*} [Fintype V] {CG : CausalGraph V} (CM : CausalModel CG)
private noncomputable def margVertexCP {S : Set V} (hS : S ⊆ CG.observed) (x : CM.JointOutcome)
    (v : V) : EdgeOp CM.EdgeBasis (inEdges CG.graph v) →CP
      EdgeOp CM.EdgeBasis (outEdges CG.graph v) :=
  @dite _ (v ∈ S) (Classical.propDecidable _)
    (fun hv ↦ CM.obsCPMap ⟨v, hS hv⟩ (x ⟨v, hS hv⟩)) (fun _ ↦ (CM.totalVertexChannel v).toCP)
private lemma margVertexCP_of_mem {S : Set V} (hS : S ⊆ CG.observed) (x : CM.JointOutcome) {v : V}
    (hv : v ∈ S) : margVertexCP CM hS x v = CM.obsCPMap ⟨v, hS hv⟩ (x ⟨v, hS hv⟩) := dite_eq_left hv
private lemma margVertexCP_of_notMem {S : Set V} (hS : S ⊆ CG.observed) (x : CM.JointOutcome)
    {v : V} (hv : v ∉ S) : margVertexCP CM hS x v = (CM.totalVertexChannel v).toCP :=
  dite_eq_right hv
private lemma cylMarginal_eq_ancestralWeight (hG : CG.graph.IsAcyclic) [Fintype CG.observed]
    (b₀ : ∀ v, EdgeConfig CM.EdgeBasis (outEdges CG.graph v)) {S : Set V} (hS : S ⊆ CG.observed)
    (x : CM.JointOutcome) : (cylinderMarginal (CM.acyclicProb hG) (obsSubset CG S) x : ℂ) =
      ancestralWeight b₀ Set.univ (margVertexCP CM hS x) := by
  classical
  rw [cylinderMarginal_eq_sum, Complex.ofReal_sum]
  have hterm_y (y : CM.JointOutcome) :
      ((if ∀ v ∈ obsSubset CG S, y v = x v then CM.acyclicProb hG y else 0 : ℝ) : ℂ) =
        if ∀ v ∈ obsSubset CG S, y v = x v then CM.acyclicProbC hG y else 0 := by
    by_cases hy : ∀ v ∈ obsSubset CG S, y v = x v <;>
      [rw [ite_eq_left hy, ite_eq_left hy, CM.acyclicProbC_eq_ofReal_acyclicProb];
       rw [ite_eq_right hy, ite_eq_right hy, Complex.ofReal_zero]]
  simp_rw [hterm_y, CM.acyclicProbC_eq_sum_prod hG]
  have hpull (c : Prop) [Decidable c]
      (f : EdgeConfig CM.EdgeBasis Set.univ → EdgeConfig CM.EdgeBasis Set.univ → ℂ) :
      (if c then ∑ b, ∑ b', f b b' else 0) = ∑ b, ∑ b', if c then f b b' else 0 := by
    split_ifs <;> simp
  simp_rw [hpull]
  let eOut : EdgeConfig CM.EdgeBasis Set.univ ≃ OutCfg CG.graph CM.EdgeBasis Set.univ :=
    (edgeConfigUnivOutEquiv CG.graph CM.EdgeBasis).trans
      ⟨fun g ↦ ⟨fun v ↦ g v.1⟩, fun g v ↦ g.val ⟨v, Set.mem_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Finset.sum_comm, show (∑ b, ∑ y, ∑ b', _) = ∑ b, ∑ b', ∑ y, _ from
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, sum_equiv_two eOut]
  dsimp only [ancestralWeight, bdEq, vertW]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g' _ ↦ ?_
  let gv (v : V) := g.val ⟨v, Set.mem_univ v⟩; let g'v (v : V) := g'.val ⟨v, Set.mem_univ v⟩
  have hlg (f : OutCfg CG.graph CM.EdgeBasis Set.univ) :
      liftCfg b₀ f = fun v ↦ f.val ⟨v, Set.mem_univ v⟩ :=
    funext fun v ↦ liftCfg_of_mem b₀ f (Set.mem_univ v)
  let stdIn (v : V) := CStarMatrix.stdBasis (inCfg gv v) (inCfg g'v v)
  have hrhs : (@ite _ (∀ (v : (Set.univ : Set V)) (e : outEdges CG.graph v.1),
        e.1.1.2 ∉ Set.univ → (g.val v).coord e = (g'.val v).coord e) (Classical.propDecidable _)
      (∏ v : V, @dite _ (v ∈ Set.univ) (Classical.propDecidable _)
        (fun hv ↦ margVertexCP CM hS x v
          (CStarMatrix.stdBasis (inCfg (liftCfg b₀ g) v) (inCfg (liftCfg b₀ g') v))
          (g.val ⟨v, hv⟩) (g'.val ⟨v, hv⟩)) (fun _ ↦ 1)) 0) =
      ∏ v : V, margVertexCP CM hS x v (stdIn v) (gv v) (g'v v) := by
    rw [ite_eq_left fun _ _ h ↦ (h (Set.mem_univ _)).elim, hlg g, hlg g']
    exact Finset.prod_congr rfl fun v _ ↦ dite_eq_left (Set.mem_univ v)
  refine Eq.trans ?_ hrhs.symm; let b := eOut.symm g; let b' := eOut.symm g'
  have hout (v : V) : b.restrict (Set.subset_univ _ : outEdges CG.graph v ⊆ Set.univ) = gv v ∧
      b'.restrict (Set.subset_univ _ : outEdges CG.graph v ⊆ Set.univ) = g'v v :=
    ⟨congrFun ((edgeConfigUnivOutEquiv CG.graph CM.EdgeBasis).apply_symm_apply gv) v,
      congrFun ((edgeConfigUnivOutEquiv CG.graph CM.EdgeBasis).apply_symm_apply g'v) v⟩
  have hsplit (f : V → ℂ) (fo : CG.observed → ℂ) (fu : CG.unobserved → ℂ)
      (hfo : ∀ v : CG.observed, f v.1 = fo v) (hfu : ∀ v : CG.unobserved, f v.1 = fu v) :
      ∏ v : V, f v = (∏ v : CG.observed, fo v) * (∏ v : CG.unobserved, fu v) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ CG.observed)]; congr 1
    · rw [Finset.prod_subtype _ (p := (· ∈ CG.observed)) (fun _ ↦ by simp)]
      exact Finset.prod_congr rfl fun v _ ↦ hfo v
    · rw [Finset.prod_subtype _ (p := (· ∈ CG.unobserved))
        (fun _ ↦ by simp [CG.mem_unobserved_iff])]
      exact Finset.prod_congr rfl fun v _ ↦ hfu v
  let F (v : CG.observed) (yv : CM.ObsOutcome v) : ℂ :=
    if v ∈ obsSubset CG S → yv = x v then CM.obsCPMap v yv (stdIn v.1) (gv v.1) (g'v v.1) else 0
  let Gu (v : CG.unobserved) : ℂ := (CM.unobsChannel v).toCP (stdIn v.1) (gv v.1) (g'v v.1)
  have hy_eq (y : CM.JointOutcome) :
      (if ∀ v ∈ obsSubset CG S, y v = x v then
        ∏ v : V, CM.vertexCPMap y v
          (CStarMatrix.stdBasis (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _)))
          (b.restrict (Set.subset_univ _)) (b'.restrict (Set.subset_univ _))
      else 0) = (∏ v : CG.observed, F v (y v)) * (∏ v : CG.unobserved, Gu v) := by
    refine Eq.trans (congrArg (if ∀ v ∈ obsSubset CG S, y v = x v then · else 0)
      (hsplit _ (fun v ↦ CM.obsCPMap v (y v) (stdIn v.1) (gv v.1) (g'v v.1)) Gu
        (fun v ↦ by rw [CM.vertexCPMap_of_mem_observed y v.2, (hout v.1).1, (hout v.1).2]; rfl)
        (fun v ↦ by
          rw [CM.vertexCPMap_of_mem_unobserved y v.2, (hout v.1).1, (hout v.1).2]; rfl))) ?_
    by_cases hy : ∀ v ∈ obsSubset CG S, y v = x v
    · rw [ite_eq_left hy]; congr 1; exact Finset.prod_congr rfl fun v _ ↦ (ite_eq_left (hy v)).symm
    · rw [ite_eq_right hy]; push Not at hy; obtain ⟨v₀, hv₀S, hv₀ne⟩ := hy
      exact (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ v₀)
        (ite_eq_right fun h ↦ hv₀ne (h hv₀S))) _).symm
  refine (Finset.sum_congr rfl fun y _ ↦ hy_eq y).trans ?_
  rw [← Finset.sum_mul,
    show (∑ y : CM.JointOutcome, ∏ v : CG.observed, F v (y v)) =
      ∏ v : CG.observed, ∑ yv : CM.ObsOutcome v, F v yv from (Fintype.prod_sum F).symm]
  symm; refine hsplit _ (fun v ↦ ∑ yv, F v yv) Gu (fun v ↦ ?_) (fun v ↦ ?_)
  · by_cases hvS : v.1 ∈ S
    · rw [margVertexCP_of_mem CM hS x hvS, Fintype.sum_eq_single (x v)
        fun _ hyv ↦ ite_eq_right fun h ↦ hyv (h hvS), ite_eq_left fun _ ↦ rfl]
    · rw [margVertexCP_of_notMem CM hS x hvS, CM.totalVertexChannel_of_mem_observed v.2]
      change (CM.obsTotalChannel v _) _ _ = _
      rw [CM.obsTotalChannel_apply, CStarMatrix.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ (ite_eq_left fun h ↦ (hvS h).elim).symm
  · have hvS : v.1 ∉ S := fun h ↦ CG.mem_unobserved_iff.mp v.2 (hS h)
    rw [margVertexCP_of_notMem CM hS x hvS, CM.totalVertexChannel_of_mem_unobserved v.2]
end MargHelpers
private lemma ancestralWeight_eq_of_isAncestralSet {V : Type*} [Fintype V] {D : Digraph V}
    (hG : D.IsAcyclic) {EB : D.arcSet → Type*} [∀ e, Fintype (EB e)]
    (b₀ : ∀ v, EdgeConfig EB (outEdges D v)) {U : Set V} (hU : D.IsAncestralSet U)
    (T : ∀ v : V, EdgeOp EB (inEdges D v) →CP EdgeOp EB (outEdges D v))
    (hT : ∀ v ∉ U, IsTracePreserving (T v).toLinearMap) :
    ancestralWeight b₀ Set.univ T = ancestralWeight b₀ U T := by
  classical
  suffices ∀ (n : ℕ) (W : Set V) (S : Finset V), D.IsAncestralSet W → U ⊆ W →
      (∀ v, v ∈ S ↔ v ∈ W \ U) → S.card = n → ancestralWeight b₀ W T = ancestralWeight b₀ U T from
    this _ Set.univ (Finset.univ.filter (· ∈ Set.univ \ U)) D.isAncestralSet_univ
      (Set.subset_univ _) (fun _ ↦ by simp) rfl
  intro n; induction n with
  | zero =>
    intro W S _ hUW hS hcard
    obtain rfl : W = U := Set.Subset.antisymm (fun v hvW ↦ by_contra fun hvU ↦
      Finset.card_ne_zero_of_mem ((hS v).mpr ⟨hvW, hvU⟩) hcard) hUW
    rfl
  | succ n ih =>
    intro W S hW hUW hS hcard
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have : Nonempty ↥(W \ U) := ⟨⟨v₀, (hS v₀).mp hv₀⟩⟩
    obtain ⟨⟨s, hsW, hsU⟩, hsink_sub⟩ := (hG.induce (W \ U)).exists_isSink
    have hsink : ∀ w ∈ W, ¬ D.Adj s w := fun w hwW hsw ↦
      if hwU : w ∈ U then hsU (hU hsw hwU) else hsink_sub ⟨w, hwW, hwU⟩ (Digraph.induce_adj.mpr hsw)
    let W' : Set V := {v | v ∈ W ∧ v ≠ s}
    have hW' : D.IsAncestralSet W' := fun u v huv ⟨hvW, _⟩ ↦
      ⟨hW huv hvW, fun hus ↦ hsink v hvW (hus ▸ huv)⟩
    have hUW' : U ⊆ W' := fun u huU ↦ ⟨hUW huU, fun hus ↦ hsU (hus ▸ huU)⟩
    have hS' (v : V) : v ∈ S.erase s ↔ v ∈ W' \ U := by
      dsimp only [W']; simp only [Finset.mem_erase, hS, Set.mem_sdiff]; exact
        ⟨fun ⟨hne, hvW, hvU⟩ ↦ ⟨⟨hvW, hne⟩, hvU⟩, fun ⟨⟨hvW, hne⟩, hvU⟩ ↦ ⟨hne, hvW, hvU⟩⟩
    have hcard' : (S.erase s).card = n := by
      rw [Finset.card_erase_of_mem ((hS s).mpr ⟨hsW, hsU⟩)]; omega
    suffices hstep : ancestralWeight b₀ W T = ancestralWeight b₀ W' T from
      hstep.trans (ih W' (S.erase s) hW' hUW' hS' hcard')
    let sVal (bs : EdgeConfig EB (outEdges D s)) (gw : OutCfg D EB W') (v : W) :
        EdgeConfig EB (outEdges D v.1) :=
      if hvs : v.1 = s then hvs ▸ bs else gw.val ⟨v.1, v.2, hvs⟩
    let eS : OutCfg D EB W ≃ EdgeConfig EB (outEdges D s) × OutCfg D EB W' :=
      { toFun := fun g ↦ (g.val ⟨s, hsW⟩, ⟨fun v ↦ g.val ⟨v.1, v.2.1⟩⟩)
        invFun := fun ⟨bs, gw⟩ ↦ ⟨sVal bs gw⟩
        left_inv := fun g ↦ OutCfg.ext fun ⟨v, _⟩ ↦ by
          dsimp only [sVal]; split_ifs with hvs; · subst hvs; rfl
          · rfl
        right_inv := fun ⟨bs, gw⟩ ↦ Prod.ext (dite_eq_left rfl)
          (OutCfg.ext fun v ↦ dite_eq_right v.2.2) }
    have heS_symm (bs gw v) : (eS.symm (bs, gw)).val v = sVal bs gw v := rfl
    dsimp only [ancestralWeight]; rw [sum_equiv_two eS, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [show (∑ bs, ∑ gw, ∑ bs', ∑ gw', _) = ∑ gw, ∑ gw', ∑ bs, ∑ bs', _ from
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm)]
    refine Finset.sum_congr rfl fun gw _ ↦ Finset.sum_congr rfl fun gw' _ ↦ ?_
    have hin_eq (bs) (f : OutCfg D EB W') {v : V} (hvW : v ∈ W) :
        inCfg (liftCfg b₀ (eS.symm (bs, f))) v = inCfg (liftCfg b₀ f) v := by
      ext ⟨⟨⟨u, w⟩, huw⟩, hew⟩; dsimp only [inCfg, mem_inEdges_iff] at hew ⊢
      change w = v at hew; subst w; have hpW : u ∈ W := hW huw hvW
      have hps : u ≠ s := fun hps ↦ by
        rw [hps] at huw
        exact if hvs : v = s then hG.isLoopless.not_adj_self _ (hvs ▸ huw) else hsink v hvW huw
      have hpW' : u ∈ W' := ⟨hpW, hps⟩
      have hs_eq : (eS.symm (bs, f)).val ⟨u, hpW⟩ = f.val ⟨u, hpW'⟩ := dite_eq_right hps
      rw [liftCfg_of_mem b₀ _ hpW, liftCfg_of_mem b₀ _ hpW', hs_eq]
    have hcond (bs bs') : bdEq (eS.symm (bs, gw)) (eS.symm (bs', gw')) ↔
        bs = bs' ∧ ∀ (v : W') (e : outEdges D v.1), e.1.1.2 ∉ W →
          (gw.val v).coord e = (gw'.val v).coord e := by
      dsimp only [bdEq]; constructor
      · intro hall
        have hbs : bs = bs' := by
          ext ⟨⟨⟨u, w⟩, huw⟩, heu⟩; have h1 := hall ⟨s, hsW⟩ ⟨⟨(u, w), huw⟩, heu⟩
            (by change u = s at heu; rw [heu] at huw; exact fun hw ↦ hsink w hw huw)
          rwa [heS_symm, heS_symm, show sVal bs gw ⟨s, hsW⟩ = bs from dite_eq_left rfl,
            show sVal bs' gw' ⟨s, hsW⟩ = bs' from dite_eq_left rfl] at h1
        refine ⟨hbs, fun v e hnw ↦ ?_⟩; have h2 := hall ⟨v.1, v.2.1⟩ e hnw
        rwa [heS_symm, heS_symm, show sVal bs gw ⟨v.1, v.2.1⟩ = gw.val v from dite_eq_right v.2.2,
          show sVal bs' gw' ⟨v.1, v.2.1⟩ = gw'.val v from dite_eq_right v.2.2] at h2
      · rintro ⟨rfl, hgw⟩ ⟨v, hvW⟩ e hnw; by_cases hvs : v = s
        · subst v; have h1 : (eS.symm (bs, gw)).val ⟨s, hvW⟩ = bs := dite_eq_left rfl
          have h2 : (eS.symm (bs, gw')).val ⟨s, hvW⟩ = bs := dite_eq_left rfl; rw [h1, h2]
        · have hvW' : v ∈ W' := ⟨hvW, hvs⟩
          have h1 : (eS.symm (bs, gw)).val ⟨v, hvW⟩ = gw.val ⟨v, hvW'⟩ := dite_eq_right hvs
          have h2 : (eS.symm (bs, gw')).val ⟨v, hvW⟩ = gw'.val ⟨v, hvW'⟩ := dite_eq_right hvs
          rw [h1, h2]; exact hgw ⟨v, hvW'⟩ e hnw
    let stdS := CStarMatrix.stdBasis (inCfg (liftCfg b₀ gw) s) (inCfg (liftCfg b₀ gw') s)
    have hprod (bs bs') : (∏ v : V, vertW b₀ T (eS.symm (bs, gw)) (eS.symm (bs', gw')) v) =
        T s stdS bs bs' * ∏ v : V, vertW b₀ T gw gw' v := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
        ← Finset.mul_prod_erase Finset.univ (vertW b₀ T gw gw') (Finset.mem_univ s),
        show vertW b₀ T gw gw' s = 1 from dite_eq_right fun h ↦ h.2 rfl, one_mul]
      congr 1
      · dsimp only [vertW, stdS]
        rw [dite_eq_left hsW, hin_eq bs gw hsW, hin_eq bs' gw' hsW, heS_symm, heS_symm]
        dsimp only [sVal]; rw [dite_eq_left rfl, dite_eq_left rfl]
      · refine Finset.prod_congr rfl fun v hv_er ↦ ?_
        have hvs : v ≠ s := Finset.ne_of_mem_erase hv_er; dsimp only [vertW]
        by_cases hvW : v ∈ W
        · have hvW' : v ∈ W' := ⟨hvW, hvs⟩
          refine (dite_eq_left hvW).trans (Eq.trans ?_ (dite_eq_left hvW').symm)
          have hs1 : (eS.symm (bs, gw)).val ⟨v, hvW⟩ = gw.val ⟨v, hvW'⟩ := dite_eq_right hvs
          have hs2 : (eS.symm (bs', gw')).val ⟨v, hvW⟩ = gw'.val ⟨v, hvW'⟩ := dite_eq_right hvs
          rw [hin_eq bs gw hvW, hin_eq bs' gw' hvW, hs1, hs2]
        · rw [dite_eq_right hvW, dite_eq_right fun h ↦ hvW h.1]
    simp_rw [propext (hcond _ _), hprod]
    by_cases hgw : ∀ (v : W') (e : outEdges D v.1), e.1.1.2 ∉ W →
        (gw.val v).coord e = (gw'.val v).coord e
    · trans (∑ bs, T s stdS bs bs) * ∏ v : V, vertW b₀ T gw gw' v
      · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun bs _ ↦
          (Fintype.sum_eq_single bs fun bs' hbs' ↦ ite_eq_right fun h ↦ hbs' h.1.symm).trans
            (ite_eq_left ⟨rfl, hgw⟩)
      · have htr : (∑ bs, T s stdS bs bs) = CStarMatrix.trace stdS := by
          have h1 := hT s hsU stdS; change CStarMatrix.trace (T s _) = CStarMatrix.trace _ at h1
          simpa only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
            CStarMatrix.ofMatrix_symm_apply] using h1
        rw [htr, trace_stdBasis_eq]
        have hcomb : inCfg (liftCfg b₀ gw) s = inCfg (liftCfg b₀ gw') s ↔ bdEq gw gw' := by
          dsimp only [bdEq]; constructor
          · rintro hin ⟨v, hvW'⟩ ⟨⟨⟨u, w⟩, huw⟩, heu⟩ hnw'
            by_cases hes : w = s
            · subst w; change u = v at heu; subst u
              have hc := congrArg (fun c ↦ c.coord ⟨⟨(v, s), huw⟩, rfl⟩) hin
              dsimp only [inCfg] at hc
              rwa [liftCfg_of_mem b₀ _ hvW', liftCfg_of_mem b₀ _ hvW'] at hc
            · exact hgw ⟨v, hvW'⟩ ⟨⟨(u, w), huw⟩, heu⟩ fun hw ↦ hnw' ⟨hw, hes⟩
          · intro hall; ext ⟨⟨⟨u, w⟩, huw⟩, hew⟩; dsimp only [inCfg, mem_inEdges_iff] at hew ⊢
            change w = s at hew; subst w
            have hpW' : u ∈ W' := ⟨hW huw hsW, fun hps ↦ hG.isLoopless.not_adj_self _ (hps ▸ huw)⟩
            rw [liftCfg_of_mem b₀ _ hpW', liftCfg_of_mem b₀ _ hpW']
            exact hall ⟨u, hpW'⟩ ⟨⟨(u, s), huw⟩, rfl⟩ fun hw' ↦ hw'.2 rfl
        by_cases hinEq : inCfg (liftCfg b₀ gw) s = inCfg (liftCfg b₀ gw') s <;>
          [rw [ite_eq_left hinEq, one_mul, ite_eq_left (hcomb.mp hinEq)];
           rw [ite_eq_right hinEq, zero_mul, ite_eq_right (mt hcomb.mpr hinEq)]]
    · rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hgw h.2]
      exact (ite_eq_right fun (h : bdEq gw gw') ↦
        hgw fun v e hnw ↦ h v e fun hw' ↦ hnw hw'.1).symm
/-- **Theorem 12 (Soundness)**: on any finite acyclic causal
graph `CG` and any quantum causal model `CM : CausalModel CG`, $d$-separation of pairwise disjoint
observed vertex sets `V₁, V₂, V₃` implies conditional independence of their observed outcomes under
`CM.acyclicProb hG`. -/
theorem acyclicProb_configCondIndep_of_isDSeparated {V : Type*} [Fintype V]
    {CG : CausalGraph V} (hG : CG.graph.IsAcyclic) [Fintype CG.observed] [DecidableEq CG.observed]
    (CM : CausalModel CG) {V₁ V₂ V₃ : Set V}
    (h12 : Disjoint V₁ V₂) (h13 : Disjoint V₁ V₃) (h23 : Disjoint V₂ V₃)
    (hV₁ : V₁ ⊆ CG.observed) (hV₂ : V₂ ⊆ CG.observed) (hV₃ : V₃ ⊆ CG.observed)
    (hsep : CG.graph.IsDSeparated V₁ V₂ V₃) :
    configCondIndep (CM.isProbDist_acyclicProb hG)
      (obsSubset CG V₁) (obsSubset CG V₂) (obsSubset CG V₃) := by
  classical
  rw [acyclicProb_configCondIndep_iff_cylinderMarginal hG CM h12 V₃]; intro x
  let U := CG.graph.ancestorSet (V₁ ∪ V₂ ∪ V₃)
  have hU : CG.graph.IsAncestralSet U := CG.graph.isAncestralSet_ancestorSet _
  have hmoral := (Digraph.isDSeparated_iff_isMoralSeparated CG.graph V₁ V₂ V₃).mp hsep
  let Gm := (CG.graph.induce U).moralGraph; let UnonZ : Set U := {u : U | u.1 ∉ V₃}
  let W₁ : Set V := {v : V | ∃ (hvU : v ∈ U) (hv3 : v ∉ V₃) (a : V) (ha1 : a ∈ V₁)
    (haU : a ∈ U) (ha3 : a ∉ V₃), (Gm.induce UnonZ).Reachable ⟨⟨a, haU⟩, ha3⟩ ⟨⟨v, hvU⟩, hv3⟩}
  let W₂ : Set V := (U \ V₃) \ W₁
  have hW1_sub : W₁ ⊆ U \ V₃ := fun _ ⟨hvU, hv3, _⟩ ↦ ⟨hvU, hv3⟩
  have hW12_disj : Disjoint W₁ W₂ := Set.disjoint_sdiff_right
  have hV1_W1 : V₁ ⊆ W₁ := fun a ha1 ↦
    ⟨CG.graph.subset_ancestorSet _ (.inl (.inl ha1)), Set.disjoint_left.mp h13 ha1, a, ha1,
      CG.graph.subset_ancestorSet _ (.inl (.inl ha1)), Set.disjoint_left.mp h13 ha1, .refl _⟩
  have hV2_W2 : V₂ ⊆ W₂ := fun b hb2 ↦ ⟨⟨CG.graph.subset_ancestorSet _ (.inl (.inr hb2)),
    Set.disjoint_left.mp h23 hb2⟩, fun ⟨_, _, a, ha1, haU, _, ⟨wInd⟩⟩ ↦ by
      obtain ⟨u, hu_supp, huZ⟩ := hmoral ha1 hb2 haU
        (CG.graph.subset_ancestorSet _ (.inl (.inr hb2)))
        (wInd.map (SimpleGraph.Embedding.induce UnonZ).toHom)
      have hu_mem : u ∈ (wInd.map (SimpleGraph.Embedding.induce UnonZ).toHom).support := hu_supp
      rw [SimpleGraph.Walk.support_map] at hu_mem
      obtain ⟨⟨_, hu'nonZ⟩, _, rfl⟩ := List.mem_map.mp hu_mem; exact hu'nonZ huZ⟩
  have hno_moral {u₁ u₂ : V} (hu₁ : u₁ ∈ W₁) (hu₂ : u₂ ∈ W₂) (hu₁U : u₁ ∈ U) (hu₂U : u₂ ∈ U) :
      ¬ Gm.Adj ⟨u₁, hu₁U⟩ ⟨u₂, hu₂U⟩ := fun hadj ↦
    let ⟨_, _, a, ha1, haU, ha3, hr⟩ := hu₁
    hu₂.2 ⟨hu₂U, hu₂.1.2, a, ha1, haU, ha3,
      hr.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hadj))⟩
  let Z₀ : Set V := {v | v ∈ U ∧ v ∈ V₃}
  let U₁ : Set V := W₁ ∪ {z ∈ Z₀ | ∀ p ∈ W₂, ¬ CG.graph.Adj p z}
  let U₂ : Set V := W₂ ∪ {z ∈ Z₀ | ∃ p ∈ W₂, CG.graph.Adj p z}
  have hU12_disj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]; rintro v (hvW1 | ⟨⟨_, hv3⟩, hvZ1⟩) (hvW2 | ⟨⟨_, hv3'⟩, p, hpW2, hpz⟩)
    exacts [Set.disjoint_left.mp hW12_disj hvW1 hvW2, (hW1_sub hvW1).2 hv3', hvW2.1.2 hv3,
      hvZ1 p hpW2 hpz]
  have hU12_union : U₁ ∪ U₂ = U := by
    ext v; refine ⟨by rintro ((hv | ⟨⟨hv, _⟩, _⟩) | (hv | ⟨⟨hv, _⟩, _⟩)); exacts
      [(hW1_sub hv).1, hv, hv.1.1, hv], fun hvU ↦ ?_⟩
    by_cases hv3 : v ∈ V₃
    · by_cases hex : ∃ p ∈ W₂, CG.graph.Adj p v
      · exact .inr (.inr ⟨⟨hvU, hv3⟩, hex⟩)
      · exact .inl (.inr ⟨⟨hvU, hv3⟩, by push Not at hex; exact hex⟩)
    · by_cases hv1 : v ∈ W₁; exacts [.inl (.inl hv1), .inr (.inl ⟨⟨hvU, hv3⟩, hv1⟩)]
  have hno_W2_U1 {v p : V} (hv : v ∈ U₁) (hpW2 : p ∈ W₂) : ¬ CG.graph.Adj p v := by
    rcases hv with hvW1 | ⟨_, hvZ1⟩
    · exact fun hpv ↦ hno_moral hvW1 hpW2 (hW1_sub hvW1).1 hpW2.1.1
        ⟨fun h ↦ Set.disjoint_left.mp hW12_disj hvW1 (Subtype.mk.inj h ▸ hpW2),
          .inr (.inl (Digraph.induce_adj.mpr hpv))⟩
    · exact hvZ1 p hpW2
  have hno_W1_U2 {v p : V} (hv : v ∈ U₂) (hpW1 : p ∈ W₁) : ¬ CG.graph.Adj p v := by
    rcases hv with hvW2 | ⟨⟨hvU, _⟩, p₂, hp₂W2, hp₂v⟩
    · exact fun hpv ↦ hno_moral hpW1 hvW2 (hW1_sub hpW1).1 hvW2.1.1
        ⟨fun h ↦ Set.disjoint_left.mp hW12_disj hpW1 (Subtype.mk.inj h.symm ▸ hvW2),
          .inl (Digraph.induce_adj.mpr hpv)⟩
    · exact fun hpv ↦ hno_moral hpW1 hp₂W2 (hW1_sub hpW1).1 hp₂W2.1.1
        ⟨fun h ↦ Set.disjoint_left.mp hW12_disj hpW1 (Subtype.mk.inj h ▸ hp₂W2),
          .inr (.inr ⟨⟨v, hvU⟩, Digraph.induce_adj.mpr hpv, Digraph.induce_adj.mpr hp₂v⟩)⟩
  let b₀ : ∀ v, EdgeConfig CM.EdgeBasis (outEdges CG.graph v) := fun _ ↦ Classical.arbitrary _
  let g₁₀ : OutCfg CG.graph CM.EdgeBasis W₁ := ⟨fun _ ↦ Classical.arbitrary _⟩
  let g₂₀ : OutCfg CG.graph CM.EdgeBasis W₂ := ⟨fun _ ↦ Classical.arbitrary _⟩
  let gzStar : OutCfg CG.graph CM.EdgeBasis Z₀ :=
    ⟨fun v ↦ CM.broadcastConfig ⟨v.1, hV₃ v.2.2⟩ (x ⟨v.1, hV₃ v.2.2⟩)⟩
  let partVal (gz : OutCfg CG.graph CM.EdgeBasis Z₀) (g₁ : OutCfg CG.graph CM.EdgeBasis W₁)
      (g₂ : OutCfg CG.graph CM.EdgeBasis W₂) (v : U) :
      EdgeConfig CM.EdgeBasis (outEdges CG.graph v.1) :=
    if hv3 : v.1 ∈ V₃ then gz.val ⟨v.1, v.2, hv3⟩
    else if hv1 : v.1 ∈ W₁ then g₁.val ⟨v.1, hv1⟩ else g₂.val ⟨v.1, ⟨v.2, hv3⟩, hv1⟩
  let ePart : OutCfg CG.graph CM.EdgeBasis U ≃ OutCfg CG.graph CM.EdgeBasis Z₀ ×
      OutCfg CG.graph CM.EdgeBasis W₁ × OutCfg CG.graph CM.EdgeBasis W₂ :=
    { toFun := fun g ↦ (⟨fun v ↦ g.val ⟨v.1, v.2.1⟩⟩, ⟨fun v ↦ g.val ⟨v.1, (hW1_sub v.2).1⟩⟩,
        ⟨fun v ↦ g.val ⟨v.1, v.2.1.1⟩⟩)
      invFun := fun ⟨gz, g₁, g₂⟩ ↦ ⟨partVal gz g₁ g₂⟩
      left_inv := fun g ↦ OutCfg.ext fun ⟨_, _⟩ ↦ by dsimp only [partVal]; split_ifs <;> rfl
      right_inv := fun ⟨gz, g₁, g₂⟩ ↦ Prod.ext (OutCfg.ext fun v ↦ dite_eq_left v.2.2) (Prod.ext
        (OutCfg.ext fun v ↦ (dite_eq_right (hW1_sub v.2).2).trans (dite_eq_left v.2))
        (OutCfg.ext fun v ↦ (dite_eq_right v.2.1.2).trans (dite_eq_right v.2.2))) }
  have hePart_symm (gz g₁ g₂ v) : (ePart.symm (gz, g₁, g₂)).val v = partVal gz g₁ g₂ v := rfl
  let mkG (g₁ : OutCfg CG.graph CM.EdgeBasis W₁) (g₂ : OutCfg CG.graph CM.EdgeBasis W₂) :
      ∀ v, EdgeConfig CM.EdgeBasis (outEdges CG.graph v) := liftCfg b₀ (ePart.symm (gzStar, g₁, g₂))
  let bdEqU {W : Set V} (g g' : OutCfg CG.graph CM.EdgeBasis W) : Prop :=
    ∀ (v : W) (e : outEdges CG.graph v.1), e.1.1.2 ∉ U → (g.val v).coord e = (g'.val v).coord e
  let S_of (b₁ b₂ : Bool) : Set V := (if b₁ then V₁ else ∅) ∪ (if b₂ then V₂ else ∅) ∪ V₃
  have hSo (b₁ b₂ : Bool) : S_of b₁ b₂ ⊆ CG.observed := by
    cases b₁ <;> cases b₂ <;> simp [S_of, Set.union_subset_iff, hV₁, hV₂, hV₃]
  let F₁ (b₁ : Bool) : ℂ :=
    ∑ g₁, ∑ g₁', if bdEqU g₁ g₁' then ∏ v : V, if v ∈ U₁ then margVertexCP CM (hSo b₁ false) x v
      (CStarMatrix.stdBasis (inCfg (mkG g₁ g₂₀) v) (inCfg (mkG g₁' g₂₀) v))
      (mkG g₁ g₂₀ v) (mkG g₁' g₂₀ v) else 1 else 0
  let F₂ (b₂ : Bool) : ℂ :=
    ∑ g₂, ∑ g₂', if bdEqU g₂ g₂' then ∏ v : V, if v ∈ U₂ then margVertexCP CM (hSo false b₂) x v
      (CStarMatrix.stdBasis (inCfg (mkG g₁₀ g₂) v) (inCfg (mkG g₁₀ g₂') v))
      (mkG g₁₀ g₂ v) (mkG g₁₀ g₂' v) else 1 else 0
  have hno2 : ∀ v ∈ U₁, v ∉ V₂ := fun _ hv h2 ↦ Set.disjoint_left.mp hU12_disj hv (.inl (hV2_W2 h2))
  have hno1 : ∀ v ∈ U₂, v ∉ V₁ :=
    fun _ hv h1 ↦ Set.disjoint_right.mp hU12_disj hv (.inl (hV1_W1 h1))
  have hfactor (b₁ b₂ : Bool) :
      (cylinderMarginal (CM.acyclicProb hG) (obsSubset CG (S_of b₁ b₂)) x : ℂ) = F₁ b₁ * F₂ b₂ := by
    have hSU : S_of b₁ b₂ ⊆ V₁ ∪ V₂ ∪ V₃ := fun v hv ↦ by
      cases b₁ <;> cases b₂ <;> simp [S_of] at hv ⊢ <;> tauto
    rw [cylMarginal_eq_ancestralWeight CM hG b₀ (hSo b₁ b₂) x,
      ancestralWeight_eq_of_isAncestralSet hG b₀ hU _ fun v hvU ↦ by
        rw [margVertexCP_of_notMem CM (hSo b₁ b₂) x fun hs ↦
          hvU (CG.graph.subset_ancestorSet _ (hSU hs))]
        exact (CM.totalVertexChannel v).isTracePreserving]
    dsimp only [ancestralWeight]; rw [sum_equiv_two ePart, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hzero_gz (gz gz') (g₁ g₁') (g₂ g₂') (hne : ¬ (gz = gzStar ∧ gz' = gzStar)) :
        (@ite _ (bdEq (ePart.symm (gz, g₁, g₂)) (ePart.symm (gz', g₁', g₂')))
          (Classical.propDecidable _)
          (∏ v : V, vertW b₀ (margVertexCP CM (hSo b₁ b₂) x)
            (ePart.symm (gz, g₁, g₂)) (ePart.symm (gz', g₁', g₂')) v) 0) = 0 := by
      split_ifs; swap; · rfl
      have hex : (∃ v, gz.val v ≠ gzStar.val v) ∨ (∃ v, gz'.val v ≠ gzStar.val v) := by
        by_contra! h; exact hne ⟨OutCfg.ext h.1, OutCfg.ext h.2⟩
      rcases hex with ⟨v, hv⟩ | ⟨v, hv⟩ <;>
        refine Finset.prod_eq_zero (Finset.mem_univ v.1) ?_ <;> dsimp only [vertW] <;>
        rw [dite_eq_left v.2.1, margVertexCP_of_mem CM (hSo b₁ b₂) x (Set.subset_union_right v.2.2),
          CausalModel.obsCPMap_apply, CStarMatrix.smul_apply, smul_eq_mul,
          CStarMatrix.stdBasis_apply] <;>
        refine mul_eq_zero_of_right _ (ite_eq_right fun ⟨hl, hr⟩ ↦ ?_)
      exacts [hv (by rw [hePart_symm] at hl; simpa [partVal, v.2.2] using hl.symm),
        hv (by rw [hePart_symm] at hr; simpa [partVal, v.2.2] using hr.symm)]
    rw [Fintype.sum_eq_single gzStar fun gz hgz ↦ Finset.sum_eq_zero fun g₁ _ ↦
      Finset.sum_eq_zero fun g₂ _ ↦ Finset.sum_eq_zero fun gz' _ ↦ Finset.sum_eq_zero fun g₁' _ ↦
        Finset.sum_eq_zero fun g₂' _ ↦ hzero_gz gz gz' g₁ g₁' g₂ g₂' fun h ↦ hgz h.1]
    refine (Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦
      Fintype.sum_eq_single gzStar fun gz' hgz' ↦ Finset.sum_eq_zero fun g₁' _ ↦
        Finset.sum_eq_zero fun g₂' _ ↦ hzero_gz gzStar gz' g₁ g₁' g₂ g₂' fun h ↦ hgz' h.2).trans
      ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_)
    dsimp only [F₁, F₂]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₁' _ ↦
      Finset.sum_congr rfl fun g₂ _ ↦ Finset.sum_congr rfl fun g₂' _ ↦ ?_
    have hdiag : bdEq (ePart.symm (gzStar, g₁, g₂)) (ePart.symm (gzStar, g₁', g₂')) ↔
        bdEqU g₁ g₁' ∧ bdEqU g₂ g₂' :=
      ⟨fun h ↦ ⟨fun v e hnu ↦ by
          have h' := h ⟨v.1, (hW1_sub v.2).1⟩ e hnu; rw [hePart_symm, hePart_symm] at h'
          simpa [partVal, (hW1_sub v.2).2, v.2] using h',
        fun v e hnu ↦ by
          have h' := h ⟨v.1, v.2.1.1⟩ e hnu; rw [hePart_symm, hePart_symm] at h'
          simpa [partVal, v.2.1.2, v.2.2] using h'⟩,
       fun ⟨hd1, hd2⟩ ⟨v, hvU⟩ e hnu ↦ by
        rw [hePart_symm, hePart_symm]; dsimp only [partVal]; split_ifs with hv3 hv1
        exacts [rfl, hd1 ⟨v, hv1⟩ e hnu, hd2 ⟨v, ⟨hvU, hv3⟩, hv1⟩ e hnu]⟩
    have hm_eq {v : V} (hvU : v ∈ U) {S' : Set V} (hS' : S' ⊆ CG.observed)
        (hiff : v ∈ S_of b₁ b₂ ↔ v ∈ S')
        (f₁ : OutCfg CG.graph CM.EdgeBasis W₁ → OutCfg CG.graph CM.EdgeBasis W₁)
        (f₂ : OutCfg CG.graph CM.EdgeBasis W₂ → OutCfg CG.graph CM.EdgeBasis W₂)
        (hm : ∀ u, (CG.graph.Adj u v ∨ u = v) → ∀ c₁ c₂, mkG c₁ c₂ u = mkG (f₁ c₁) (f₂ c₂) u) :
        margVertexCP CM (hSo b₁ b₂) x v
          (CStarMatrix.stdBasis (inCfg (liftCfg b₀ (ePart.symm (gzStar, g₁, g₂))) v)
            (inCfg (liftCfg b₀ (ePart.symm (gzStar, g₁', g₂'))) v))
          ((ePart.symm (gzStar, g₁, g₂)).val ⟨v, hvU⟩)
          ((ePart.symm (gzStar, g₁', g₂')).val ⟨v, hvU⟩) =
        margVertexCP CM hS' x v
          (CStarMatrix.stdBasis (inCfg (mkG (f₁ g₁) (f₂ g₂)) v) (inCfg (mkG (f₁ g₁') (f₂ g₂')) v))
          (mkG (f₁ g₁) (f₂ g₂) v) (mkG (f₁ g₁') (f₂ g₂') v) := by
      have hcp : margVertexCP CM (hSo b₁ b₂) x v = margVertexCP CM hS' x v := by
        by_cases hvS : v ∈ S_of b₁ b₂
        · rw [margVertexCP_of_mem CM _ x hvS, margVertexCP_of_mem CM hS' x (hiff.mp hvS)]
        · rw [margVertexCP_of_notMem CM _ x hvS, margVertexCP_of_notMem CM hS' x (mt hiff.mpr hvS)]
      have hi (c₁ c₂) : inCfg (mkG c₁ c₂) v = inCfg (mkG (f₁ c₁) (f₂ c₂)) v := by
        ext ⟨⟨⟨u, w⟩, huw⟩, hew⟩; dsimp only [inCfg, mem_inEdges_iff] at hew ⊢
        change w = v at hew; subst w
        exact congrArg (fun c ↦ c.coord ⟨⟨(u, v), huw⟩, rfl⟩) (hm u (.inl huw) c₁ c₂)
      have ho (c₁ c₂) : (ePart.symm (gzStar, c₁, c₂)).val ⟨v, hvU⟩ = mkG (f₁ c₁) (f₂ c₂) v :=
        (liftCfg_of_mem b₀ _ hvU).symm.trans (hm v (.inr rfl) c₁ c₂)
      change margVertexCP CM (hSo b₁ b₂) x v
        (CStarMatrix.stdBasis (inCfg (mkG g₁ g₂) v) (inCfg (mkG g₁' g₂') v)) _ _ = _
      rw [hcp, hi g₁ g₂, hi g₁' g₂', ho g₁ g₂, ho g₁' g₂']
    by_cases hd1 : bdEqU g₁ g₁'; swap
    · rw [ite_eq_right fun h ↦ hd1 (hdiag.mp h).1, ite_eq_right hd1, zero_mul]
    by_cases hd2 : bdEqU g₂ g₂'; swap
    · rw [ite_eq_right fun h ↦ hd2 (hdiag.mp h).2, ite_eq_right hd2, mul_zero]
    rw [ite_eq_left (hdiag.mpr ⟨hd1, hd2⟩), ite_eq_left hd1, ite_eq_left hd2,
      ← Finset.prod_mul_distrib]
    have hmk_noW2 {u : V} (huU : u ∈ U) (huW2 : u ∉ W₂) (c₁ c₂) : mkG c₁ c₂ u = mkG c₁ g₂₀ u := by
      dsimp only [mkG]; rw [liftCfg_of_mem b₀ _ huU, liftCfg_of_mem b₀ _ huU,
        hePart_symm, hePart_symm]; dsimp only [partVal]; split_ifs with hu3 hu1
      exacts [rfl, rfl, (huW2 ⟨⟨huU, hu3⟩, hu1⟩).elim]
    have hmk_noW1 {u : V} (huU : u ∈ U) (huW1 : u ∉ W₁) (c₁ c₂) : mkG c₁ c₂ u = mkG g₁₀ c₂ u := by
      dsimp only [mkG]; rw [liftCfg_of_mem b₀ _ huU, liftCfg_of_mem b₀ _ huU,
        hePart_symm, hePart_symm]; by_cases hu3 : u ∈ V₃ <;> simp [partVal, hu3, huW1]
    refine Finset.prod_congr rfl fun v _ ↦ ?_; dsimp only [vertW]; by_cases hvU : v ∈ U
    · rw [dite_eq_left hvU]; rcases (hU12_union.symm ▸ hvU) with hv1 | hv2
      · rw [ite_eq_left hv1, ite_eq_right (Set.disjoint_left.mp hU12_disj hv1), mul_one]
        exact hm_eq hvU (hSo b₁ false) (by cases b₂ <;> simp [S_of, hno2 v hv1]) id (fun _ ↦ g₂₀)
          fun u hu ↦ hmk_noW2 (hu.elim (fun ha ↦ hU ha hvU) fun he ↦ he ▸ hvU)
            (hu.elim (fun ha h2 ↦ hno_W2_U1 hv1 h2 ha) fun he h2 ↦
              Set.disjoint_left.mp hU12_disj hv1 (he ▸ .inl h2))
      · rw [ite_eq_right (Set.disjoint_right.mp hU12_disj hv2), ite_eq_left hv2, one_mul]
        exact hm_eq hvU (hSo false b₂) (by cases b₁ <;> simp [S_of, hno1 v hv2]) (fun _ ↦ g₁₀) id
          fun u hu ↦ hmk_noW1 (hu.elim (fun ha ↦ hU ha hvU) fun he ↦ he ▸ hvU)
            (hu.elim (fun ha h1 ↦ hno_W1_U2 hv2 h1 ha) fun he h1 ↦
              Set.disjoint_right.mp hU12_disj hv2 (he ▸ .inl h1))
    · rw [dite_eq_right hvU, ite_eq_right fun h ↦ hvU (hU12_union ▸ .inl h),
        ite_eq_right fun h ↦ hvU (hU12_union ▸ .inr h), mul_one]
  have heq123 : V₁ ∪ V₂ ∪ V₃ = S_of true true := by simp [S_of]
  have heq13 : V₁ ∪ V₃ = S_of true false := by simp [S_of]
  have heq23 : V₂ ∪ V₃ = S_of false true := by simp [S_of]
  have heq3 : V₃ = S_of false false := by simp [S_of]
  apply Complex.ofReal_injective; push_cast
  rw [heq123, heq13, heq23, heq3, hfactor true true, hfactor false false,
    hfactor true false, hfactor false true]; ring
end Soundness
end Papers.arxiv_2502_04168
