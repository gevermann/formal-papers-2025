module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveed Ahmed Azam, Seemab Hayat,
   "Enumeration of Tree-like Multigraphs with a Given Number of Vertices, Self-loops and
   Multiple Edges", arXiv:2510.22302 (v1), https://arxiv.org/abs/2510.22302. Original paper
   copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22302.CanonicalOrder
public import Papers.arxiv_2510_22302.Subproblems

/-!
# Section 3.3 Root-Child Conditions (C1)–(C5), Figure 1, and Lemma 1

Formalizes Section 3.3 (Conditions (C1)–(C5), Figure 1, residual multigraph $F$, and Lemma 1
`\label{lem_1}`, lines 242–302) of Azam and Hayat (`arXiv:2510.22302v1`) in
`namespace Papers.arxiv_2510_22302`.
-/

public section

namespace Papers.arxiv_2510_22302
open SimpleGraph
namespace RootedTreeMultigraph

private lemma mem_subproblemEqEqEqEq_toIsoClass {V : Type*} (P : RootedTreeMultigraph V)
    [Fintype V] {n s m f g h k : ℕ} (hP : P.toIsoClass ∈ subproblemEqEqEqEq n s m f g h k) :
    P.vertexCount = n ∧ P.totalSelfLoops = s ∧ P.totalMultEdges = m ∧ P.maxVertices = f ∧
      P.maxSelfLoops = g ∧ P.maxMultEdges = h ∧ P.maxRootMultEdges = k := by
  simp only [mem_subproblemEqEqEqEq_iff, mem_isoClassFinset_iff, IsoClass.vertexCount_toIsoClass,
    IsoClass.totalSelfLoops_toIsoClass, IsoClass.totalMultEdges_toIsoClass,
    IsoClass.maxVertices_toIsoClass, IsoClass.maxSelfLoops_toIsoClass,
    IsoClass.maxMultEdges_toIsoClass, IsoClass.maxRootMultEdges_toIsoClass] at hP
  exact ⟨hP.1.1, hP.1.2.1, hP.1.2.2, hP.2⟩

/-! ### 1. Section 3.3 Root-Child Conditions (C1)–(C5) (Lines 245–260) -/

section ConditionsC1ToC5
variable {V : Type*}
section
variable (P : RootedTreeMultigraph V) [Fintype V]
/-- **Condition (C1)** (`\label{con:condit11}`, line 250): $v=f, s=g, e=h, e(r_P v)=k$. -/
def SatisfiesC1 (f g h k : ℕ) (v : V) : Prop := P.descendantVertexCount v = f ∧
  P.descendantSelfLoops v = g ∧ P.descendantMultEdges v = h ∧ P.rootEdgeMult v = k
theorem satisfiesC1_def (f g h k : ℕ) (v : V) : P.SatisfiesC1 f g h k v ↔
    P.descendantVertexCount v = f ∧ P.descendantSelfLoops v = g ∧
      P.descendantMultEdges v = h ∧ P.rootEdgeMult v = k := Iff.rfl
/-- **Condition (C2)** (`\label{con:condit12}`, line 252): $v=f, s=g, e=h, e(r_P v)<k$. -/
def SatisfiesC2 (f g h k : ℕ) (v : V) : Prop := P.descendantVertexCount v = f ∧
  P.descendantSelfLoops v = g ∧ P.descendantMultEdges v = h ∧ P.rootEdgeMult v < k
theorem satisfiesC2_def (f g h k : ℕ) (v : V) : P.SatisfiesC2 f g h k v ↔
    P.descendantVertexCount v = f ∧ P.descendantSelfLoops v = g ∧
      P.descendantMultEdges v = h ∧ P.rootEdgeMult v < k := Iff.rfl
/-- **Condition (C3)** (`\label{con:condit13}`, line 254): $v=f, s=g, e<h, e(r_P v)\le m$. -/
def SatisfiesC3 (f g h m : ℕ) (v : V) : Prop := P.descendantVertexCount v = f ∧
  P.descendantSelfLoops v = g ∧ P.descendantMultEdges v < h ∧ P.rootEdgeMult v ≤ m
theorem satisfiesC3_def (f g h m : ℕ) (v : V) : P.SatisfiesC3 f g h m v ↔
    P.descendantVertexCount v = f ∧ P.descendantSelfLoops v = g ∧
      P.descendantMultEdges v < h ∧ P.rootEdgeMult v ≤ m := Iff.rfl
/-- **Condition (C4)** (`\label{con:condit14}`, line 256): $v=f, s<g, e\le m, e(r_P v)\le m$. -/
def SatisfiesC4 (f g m : ℕ) (v : V) : Prop := P.descendantVertexCount v = f ∧
  P.descendantSelfLoops v < g ∧ P.descendantMultEdges v ≤ m ∧ P.rootEdgeMult v ≤ m
theorem satisfiesC4_def (f g m : ℕ) (v : V) : P.SatisfiesC4 f g m v ↔
    P.descendantVertexCount v = f ∧ P.descendantSelfLoops v < g ∧
      P.descendantMultEdges v ≤ m ∧ P.rootEdgeMult v ≤ m := Iff.rfl
/-- **Condition (C5)** (`\label{con:condit15}`, line 258): $v<f, s\le s, e\le m, e(r_P v)\le m$. -/
def SatisfiesC5 (f s m : ℕ) (v : V) : Prop := P.descendantVertexCount v < f ∧
  P.descendantSelfLoops v ≤ s ∧ P.descendantMultEdges v ≤ m ∧ P.rootEdgeMult v ≤ m
theorem satisfiesC5_def (f s m : ℕ) (v : V) : P.SatisfiesC5 f s m v ↔
    P.descendantVertexCount v < f ∧ P.descendantSelfLoops v ≤ s ∧
      P.descendantMultEdges v ≤ m ∧ P.rootEdgeMult v ≤ m := Iff.rfl
end

section
variable {P : RootedTreeMultigraph V} [Fintype V] {f g h k s m : ℕ} {v : V}
theorem not_satisfiesC2_of_satisfiesC1 (h1 : P.SatisfiesC1 f g h k v) :
    ¬P.SatisfiesC2 f g h k v := by rw [satisfiesC1_def] at h1; rw [satisfiesC2_def]; omega
theorem not_satisfiesC3_of_satisfiesC1 (h1 : P.SatisfiesC1 f g h k v) :
    ¬P.SatisfiesC3 f g h m v := by rw [satisfiesC1_def] at h1; rw [satisfiesC3_def]; omega
theorem not_satisfiesC4_of_satisfiesC1 (h1 : P.SatisfiesC1 f g h k v) :
    ¬P.SatisfiesC4 f g m v := by rw [satisfiesC1_def] at h1; rw [satisfiesC4_def]; omega
theorem not_satisfiesC5_of_satisfiesC1 (h1 : P.SatisfiesC1 f g h k v) :
    ¬P.SatisfiesC5 f s m v := by rw [satisfiesC1_def] at h1; rw [satisfiesC5_def]; omega
theorem not_satisfiesC3_of_satisfiesC2 (h2 : P.SatisfiesC2 f g h k v) :
    ¬P.SatisfiesC3 f g h m v := by rw [satisfiesC2_def] at h2; rw [satisfiesC3_def]; omega
theorem not_satisfiesC4_of_satisfiesC2 (h2 : P.SatisfiesC2 f g h k v) :
    ¬P.SatisfiesC4 f g m v := by rw [satisfiesC2_def] at h2; rw [satisfiesC4_def]; omega
theorem not_satisfiesC5_of_satisfiesC2 (h2 : P.SatisfiesC2 f g h k v) :
    ¬P.SatisfiesC5 f s m v := by rw [satisfiesC2_def] at h2; rw [satisfiesC5_def]; omega
theorem not_satisfiesC4_of_satisfiesC3 (h3 : P.SatisfiesC3 f g h m v) :
    ¬P.SatisfiesC4 f g m v := by rw [satisfiesC3_def] at h3; rw [satisfiesC4_def]; omega
theorem not_satisfiesC5_of_satisfiesC3 (h3 : P.SatisfiesC3 f g h m v) :
    ¬P.SatisfiesC5 f s m v := by rw [satisfiesC3_def] at h3; rw [satisfiesC5_def]; omega
theorem not_satisfiesC5_of_satisfiesC4 (h4 : P.SatisfiesC4 f g m v) :
    ¬P.SatisfiesC5 f s m v := by rw [satisfiesC4_def] at h4; rw [satisfiesC5_def]; omega
end

/-- **Collective exhaustiveness of Conditions (C1)–(C5)** (Section 3.3, lines 245–260). -/
theorem satisfiesC1_or_C2_or_C3_or_C4_or_C5 (P : RootedTreeMultigraph V) [Fintype V]
    {n s m f g h k : ℕ} (hP : P.toIsoClass ∈ subproblemEqEqEqEq n s m f g h k)
    {v : V} (hv : P.graph.Adj P.root v) :
    P.SatisfiesC1 f g h k v ∨ P.SatisfiesC2 f g h k v ∨ P.SatisfiesC3 f g h m v ∨
      P.SatisfiesC4 f g m v ∨ P.SatisfiesC5 f s m v := by
  obtain ⟨_, hs, hm, hf, hg, hh, hk⟩ := mem_subproblemEqEqEqEq_toIsoClass P hP
  have hvs := hs ▸ P.descendantSelfLoops_le v
  have hvm := hm ▸ P.descendantMultEdges_add_rootEdgeMult_le hv
  rcases lt_or_eq_of_le (hf ▸ P.le_maxVertices_of_adj hv) with h1 | h1
  · exact .inr (.inr (.inr (.inr ⟨h1, hvs, by omega, by omega⟩)))
  rcases lt_or_eq_of_le (hg ▸ P.le_maxSelfLoops_of_adj hv (h1.trans hf.symm)) with h2 | h2
  · exact .inr (.inr (.inr (.inl ⟨h1, h2, by omega, by omega⟩)))
  rcases lt_or_eq_of_le
      (hh ▸ P.le_maxMultEdges_of_adj hv (h1.trans hf.symm) (h2.trans hg.symm)) with h3 | h3
  · exact .inr (.inr (.inl ⟨h1, h2, h3, by omega⟩))
  rcases lt_or_eq_of_le (hk ▸ P.le_maxRootMultEdges_of_adj hv
      (h1.trans hf.symm) (h2.trans hg.symm) (h3.trans hh.symm)) with h4 | h4
  · exact .inr (.inl ⟨h1, h2, h3, h4⟩)
  · exact .inl ⟨h1, h2, h3, h4⟩
end ConditionsC1ToC5

/-! ### 2. Residual Subgraph and Lemma 1 (`\label{lem_1}`, Items (i) and (ii), Lines 269–302) -/

section ResidualAndLemma1
section
variable {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]

/-- The finite set of root neighbors $v \in N(r_P)$ of `P` satisfying Condition (C1). -/
noncomputable def c1Neighbors (f g h k : ℕ) : Finset V :=
  by classical exact P.rootNeighbors.filter (fun v ↦ P.SatisfiesC1 f g h k v)
@[simp, grind =] theorem mem_c1Neighbors_iff {f g h k : ℕ} {v : V} :
    v ∈ P.c1Neighbors f g h k ↔ P.graph.Adj P.root v ∧ P.SatisfiesC1 f g h k v := by
  classical unfold c1Neighbors; rw [Finset.mem_filter, P.mem_rootNeighbors_iff]
theorem coe_c1Neighbors_subset_neighborSet (f g h k : ℕ) :
    (P.c1Neighbors f g h k : Set V) ⊆ P.graph.neighborSet P.root := fun _ hv ↦
  (P.mem_c1Neighbors_iff.mp (Finset.mem_coe.mp hv)).1
/-- The number $y = |\{v \in N(r_P) \mid \text{Condition (C1) holds at } v\}|$ (line 282). -/
noncomputable def c1Count (f g h k : ℕ) : ℕ := (P.c1Neighbors f g h k).card
theorem c1Count_def (f g h k : ℕ) : P.c1Count f g h k = (P.c1Neighbors f g h k).card := by
  unfold c1Count; rfl
/-- The residual rooted tree-like multigraph $F$ of `P` after removing all C1 root branches. -/
noncomputable def c1Residual (f g h k : ℕ) :
    RootedTreeMultigraph (P.residualVerts (P.c1Neighbors f g h k)) :=
  P.residualSubgraph (P.c1Neighbors f g h k) (P.coe_c1Neighbors_subset_neighborSet f g h k)
/-- The isomorphism class of `P.c1Residual f g h k` without exposing a `Fintype` instance. -/
noncomputable def c1ResidualClass (f g h k : ℕ) : IsoClass := by
  classical exact (P.c1Residual f g h k).toIsoClass

private lemma c1Neighbors_sum_const {f g h k c : ℕ} (fn : V → ℕ)
    (hfn : ∀ v ∈ P.c1Neighbors f g h k, fn v = c) :
    ∑ v ∈ P.c1Neighbors f g h k, fn v = P.c1Count f g h k * c := by
  rw [c1Count_def, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_congr rfl hfn

section
variable (f g h k : ℕ) [Fintype (P.residualVerts (P.c1Neighbors f g h k : Set V))]
theorem c1ResidualClass_eq_toIsoClass :
    P.c1ResidualClass f g h k = (P.c1Residual f g h k).toIsoClass := by
  unfold c1ResidualClass; congr!
theorem c1Residual_vertexCount_add :
    (P.c1Residual f g h k).vertexCount + P.c1Count f g h k * f = P.vertexCount := by
  rw [← P.c1Neighbors_sum_const _ fun v hv ↦ (P.mem_c1Neighbors_iff.mp hv).2.1]
  exact P.residualSubgraph_vertexCount_add_sum _ (P.coe_c1Neighbors_subset_neighborSet f g h k)
theorem c1Residual_totalSelfLoops_add :
    (P.c1Residual f g h k).totalSelfLoops + P.c1Count f g h k * g = P.totalSelfLoops := by
  rw [← P.c1Neighbors_sum_const _ fun v hv ↦ (P.mem_c1Neighbors_iff.mp hv).2.2.1]
  exact P.residualSubgraph_totalSelfLoops_add_sum _ (P.coe_c1Neighbors_subset_neighborSet f g h k)
theorem c1Residual_totalMultEdges_add :
    (P.c1Residual f g h k).totalMultEdges + P.c1Count f g h k * (h + k) = P.totalMultEdges := by
  rw [← P.c1Neighbors_sum_const (fun v ↦ P.descendantMultEdges v + P.rootEdgeMult v) fun v hv ↦ by
    have hc := (P.mem_c1Neighbors_iff.mp hv).2; exact congrArg₂ (· + ·) hc.2.2.1 hc.2.2.2]
  exact P.residualSubgraph_totalMultEdges_add_sum _ (P.coe_c1Neighbors_subset_neighborSet f g h k)
@[simp] theorem c1Residual_vertexCount :
    (P.c1Residual f g h k).vertexCount = P.vertexCount - P.c1Count f g h k * f :=
  Nat.eq_sub_of_add_eq (P.c1Residual_vertexCount_add f g h k)
@[simp] theorem c1Residual_totalSelfLoops :
    (P.c1Residual f g h k).totalSelfLoops = P.totalSelfLoops - P.c1Count f g h k * g :=
  Nat.eq_sub_of_add_eq (P.c1Residual_totalSelfLoops_add f g h k)
@[simp] theorem c1Residual_totalMultEdges :
    (P.c1Residual f g h k).totalMultEdges = P.totalMultEdges - P.c1Count f g h k * (h + k) :=
  Nat.eq_sub_of_add_eq (P.c1Residual_totalMultEdges_add f g h k)
end

/-- **Lemma 1(i), positivity (`\label{L_1_i}`, line 286)**: $y \ge 1$ when $f \ge 1$. -/
theorem c1Count_pos {n s m f g h k : ℕ}
    (hP : P.toIsoClass ∈ subproblemEqEqEqEq n s m f g h k) (hf : 1 ≤ f) :
    1 ≤ P.c1Count f g h k := by
  obtain ⟨_, _, _, hfv, hgv, hhv, hkv⟩ := mem_subproblemEqEqEqEq_toIsoClass P hP
  have hne1 : P.vertexCount ≠ 1 := mt P.maxVertices_eq_zero_iff.mpr (by omega)
  have := P.vertexCount_pos
  obtain ⟨v, hv_adj, h1, h2, h3, h4⟩ := P.exists_adj_root_eq_max_of_two_le_vertexCount (by omega)
  rw [c1Count_def]; exact Finset.card_pos.mpr
    ⟨v, P.mem_c1Neighbors_iff.mpr ⟨hv_adj, h1.trans hfv, h2.trans hgv, h3.trans hhv, h4.trans hkv⟩⟩
private lemma c1Residual_bounds {n s m f g h k : ℕ}
    (hP : P.toIsoClass ∈ subproblemEqEqEqEq n s m f g h k) :
    P.c1Count f g h k * f ≤ n - 1 ∧ P.c1Count f g h k * g ≤ s ∧
      P.c1Count f g h k * (h + k) ≤ m := by
  classical
  let _ := Fintype.ofFinite (P.residualVerts (P.c1Neighbors f g h k : Set V))
  obtain ⟨hn, hs, hm, -⟩ := mem_subproblemEqEqEqEq_toIsoClass P hP
  have := P.c1Residual_vertexCount_add f g h k; have := (P.c1Residual f g h k).vertexCount_pos
  have := P.c1Residual_totalSelfLoops_add f g h k; have := P.c1Residual_totalMultEdges_add f g h k
  exact ⟨by omega, by omega, by omega⟩
theorem c1Count_mul_le_vertexCount_sub_one {n s m f g h k : ℕ}
    (hP : P.toIsoClass ∈ subproblemEqEqEqEq n s m f g h k) : P.c1Count f g h k * f ≤ n - 1 :=
  (P.c1Residual_bounds hP).1
theorem c1Count_le_div_vertexCount {n s m f g h k : ℕ}
    (hP : P.toIsoClass ∈ subproblemEqEqEqEq n s m f g h k) (hf : 1 ≤ f) :
    P.c1Count f g h k ≤ (n - 1) / f :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (P.c1Count_mul_le_vertexCount_sub_one hP)
theorem c1Count_mul_le_totalSelfLoops {n s m f g h k : ℕ}
    (hP : P.toIsoClass ∈ subproblemEqEqEqEq n s m f g h k) : P.c1Count f g h k * g ≤ s :=
  (P.c1Residual_bounds hP).2.1
theorem c1Count_le_div_selfLoops {n s m f g h k : ℕ}
    (hP : P.toIsoClass ∈ subproblemEqEqEqEq n s m f g h k) (hg : 1 ≤ g) :
    P.c1Count f g h k ≤ s / g :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (P.c1Count_mul_le_totalSelfLoops hP)
theorem c1Count_mul_le_totalMultEdges {n s m f g h k : ℕ}
    (hP : P.toIsoClass ∈ subproblemEqEqEqEq n s m f g h k) : P.c1Count f g h k * (h + k) ≤ m :=
  (P.c1Residual_bounds hP).2.2
theorem c1Count_le_div_multEdges {n s m f g h k : ℕ}
    (hP : P.toIsoClass ∈ subproblemEqEqEqEq n s m f g h k) (hhk : 1 ≤ h + k) :
    P.c1Count f g h k ≤ m / (h + k) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (P.c1Count_mul_le_totalMultEdges hP)
/-- **Lemma 1(i)** (`\label{L_1_i}`, Section 3.3, line 286): complete range bounds on $y$. -/
theorem lemma1_i {n s m f g h k : ℕ}
    (hP : P.toIsoClass ∈ subproblemEqEqEqEq n s m f g h k) (hf : 1 ≤ f) :
    1 ≤ P.c1Count f g h k ∧ P.c1Count f g h k ≤ (n - 1) / f ∧
      (1 ≤ g → P.c1Count f g h k ≤ s / g) ∧ (1 ≤ h + k → P.c1Count f g h k ≤ m / (h + k)) :=
  ⟨P.c1Count_pos hP hf, P.c1Count_le_div_vertexCount hP hf,
    P.c1Count_le_div_selfLoops hP, P.c1Count_le_div_multEdges hP⟩
end

/-- First residual subproblem family in **Lemma 1(ii)** (`\label{L_1_ii}`, line 288). -/
noncomputable def residualFamily1 (n s m f g h k y : ℕ) : Finset IsoClass :=
  subproblemEqEqEqLe (n - y * f) (s - y * g) (m - y * (h + k)) f g h (min (m - y * (h + k)) (k - 1))
/-- Second residual subproblem family in **Lemma 1(ii)** (`\label{L_1_ii}`, line 289). -/
noncomputable def residualFamily2 (n s m f g h k y : ℕ) : Finset IsoClass :=
  subproblemEqEqLeLe (n - y * f) (s - y * g) (m - y * (h + k)) f g
    (min (m - y * (h + k)) (h - 1)) (m - y * (h + k))
/-- Third residual subproblem family in **Lemma 1(ii)** (`\label{L_1_ii}`, line 290). -/
noncomputable def residualFamily3 (n s m f g h k y : ℕ) : Finset IsoClass :=
  subproblemEqLeLeLe (n - y * f) (s - y * g) (m - y * (h + k)) f
    (min (s - y * g) (g - 1)) (m - y * (h + k)) (m - y * (h + k))
/-- Fourth residual subproblem family in **Lemma 1(ii)** (`\label{L_1_ii}`, line 291). -/
noncomputable def residualFamily4 (n s m f g h k y : ℕ) : Finset IsoClass :=
  subproblemLeLeLeLe (n - y * f) (s - y * g) (m - y * (h + k))
    (min (n - y * f - 1) (f - 1)) (s - y * g) (m - y * (h + k)) (m - y * (h + k))

theorem residualFamily1_def (n s m f g h k y : ℕ) :
    residualFamily1 n s m f g h k y =
      subproblemEqEqEqLe (n - y * f) (s - y * g) (m - y * (h + k)) f g h
        (min (m - y * (h + k)) (k - 1)) := by
  unfold residualFamily1; rfl
theorem residualFamily2_def (n s m f g h k y : ℕ) :
    residualFamily2 n s m f g h k y =
      subproblemEqEqLeLe (n - y * f) (s - y * g) (m - y * (h + k)) f g
        (min (m - y * (h + k)) (h - 1)) (m - y * (h + k)) := by
  unfold residualFamily2; rfl
theorem residualFamily3_def (n s m f g h k y : ℕ) :
    residualFamily3 n s m f g h k y =
      subproblemEqLeLeLe (n - y * f) (s - y * g) (m - y * (h + k)) f
        (min (s - y * g) (g - 1)) (m - y * (h + k)) (m - y * (h + k)) := by
  unfold residualFamily3; rfl
theorem residualFamily4_def (n s m f g h k y : ℕ) :
    residualFamily4 n s m f g h k y =
      subproblemLeLeLeLe (n - y * f) (s - y * g) (m - y * (h + k))
        (min (n - y * f - 1) (f - 1)) (s - y * g) (m - y * (h + k)) (m - y * (h + k)) := by
  unfold residualFamily4; rfl

section
variable {n s m f g h k y : ℕ}
theorem disjoint_residualFamily1_residualFamily2 (hh : 1 ≤ h) :
    Disjoint (residualFamily1 n s m f g h k y) (residualFamily2 n s m f g h k y) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp [residualFamily1, residualFamily2] at h1 h2; omega
theorem disjoint_residualFamily1_residualFamily3 (hg : 1 ≤ g) :
    Disjoint (residualFamily1 n s m f g h k y) (residualFamily3 n s m f g h k y) :=
  Finset.disjoint_left.mpr fun _ h1 h3 ↦ by simp [residualFamily1, residualFamily3] at h1 h3; omega
theorem disjoint_residualFamily1_residualFamily4 (hf : 1 ≤ f) :
    Disjoint (residualFamily1 n s m f g h k y) (residualFamily4 n s m f g h k y) :=
  Finset.disjoint_left.mpr fun _ h1 h4 ↦ by simp [residualFamily1, residualFamily4] at h1 h4; omega
theorem disjoint_residualFamily2_residualFamily3 (hg : 1 ≤ g) :
    Disjoint (residualFamily2 n s m f g h k y) (residualFamily3 n s m f g h k y) :=
  Finset.disjoint_left.mpr fun _ h2 h3 ↦ by simp [residualFamily2, residualFamily3] at h2 h3; omega
theorem disjoint_residualFamily2_residualFamily4 (hf : 1 ≤ f) :
    Disjoint (residualFamily2 n s m f g h k y) (residualFamily4 n s m f g h k y) :=
  Finset.disjoint_left.mpr fun _ h2 h4 ↦ by simp [residualFamily2, residualFamily4] at h2 h4; omega
theorem disjoint_residualFamily3_residualFamily4 (hf : 1 ≤ f) :
    Disjoint (residualFamily3 n s m f g h k y) (residualFamily4 n s m f g h k y) :=
  Finset.disjoint_left.mpr fun _ h3 h4 ↦ by simp [residualFamily3, residualFamily4] at h3 h4; omega
end

private lemma c1Residual_child_props {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    {f g h k : ℕ} [Fintype (P.residualVerts (P.c1Neighbors f g h k : Set V))]
    (w : P.residualVerts (P.c1Neighbors f g h k : Set V))
    (hw : (P.c1Residual f g h k).graph.Adj (P.c1Residual f g h k).root w) :
    P.graph.Adj P.root w.1 ∧ ¬P.SatisfiesC1 f g h k w.1 ∧
      (P.c1Residual f g h k).descendantVertexCount w = P.descendantVertexCount w.1 ∧
      (P.c1Residual f g h k).descendantSelfLoops w = P.descendantSelfLoops w.1 ∧
      (P.c1Residual f g h k).descendantMultEdges w = P.descendantMultEdges w.1 := by
  have hS := P.coe_c1Neighbors_subset_neighborSet f g h k
  obtain ⟨hadj, hnot⟩ := P.adj_root_and_notMem_of_residualSubgraph_adj_root hS hw
  exact ⟨hadj, fun hc1 ↦ hnot (Finset.mem_coe.mpr (P.mem_c1Neighbors_iff.mpr ⟨hadj, hc1⟩)),
    P.residualSubgraph_descendantVertexCount_eq hS hadj hnot,
    P.residualSubgraph_descendantSelfLoops_eq hS hadj hnot,
    P.residualSubgraph_descendantMultEdges_eq hS hadj hnot⟩

/-- **Lemma 1(ii)** (`\label{L_1_ii}`, Section 3.3, lines 287–292): residual subproblem
membership of `P.c1ResidualClass f g h k`. -/
theorem lemma1_ii {V : Type*} (P : RootedTreeMultigraph V) [Fintype V] {n s m f g h k : ℕ}
    (hP : P.toIsoClass ∈ subproblemEqEqEqEq n s m f g h k) (hf : 1 ≤ f) :
    let y := P.c1Count f g h k; let cF := P.c1ResidualClass f g h k
    (1 ≤ k ∧ cF ∈ residualFamily1 n s m f g h k y) ∨
      (1 ≤ h ∧ cF ∈ residualFamily2 n s m f g h k y) ∨
      (1 ≤ g ∧ cF ∈ residualFamily3 n s m f g h k y) ∨
      cF ∈ residualFamily4 n s m f g h k y := by
  classical
  let _ := Fintype.ofFinite (P.residualVerts (P.c1Neighbors f g h k : Set V))
  dsimp only; rw [P.c1ResidualClass_eq_toIsoClass f g h k]
  set y := P.c1Count f g h k; set F := P.c1Residual f g h k
  obtain ⟨hn, hs, hm, hfv, hgv, hhv, hkv⟩ := mem_subproblemEqEqEqEq_toIsoClass P hP
  have hF_v : F.vertexCount = n - y * f := hn ▸ P.c1Residual_vertexCount f g h k
  have hF_s : F.totalSelfLoops = s - y * g := hs ▸ P.c1Residual_totalSelfLoops f g h k
  have hF_m : F.totalMultEdges = m - y * (h + k) := hm ▸ P.c1Residual_totalMultEdges f g h k
  have hB := And.intro (hF_v ▸ F.maxVertices_le_vertexCount_sub_one) <| And.intro
    (hF_s ▸ F.maxSelfLoops_le_totalSelfLoops) <| And.intro
    (hF_m ▸ F.maxMultEdges_le_totalMultEdges) (hF_m ▸ F.maxRootMultEdges_le_totalMultEdges)
  have hF_mv_le : F.maxVertices ≤ f := by
    rw [F.maxVertices_def]; refine Finset.sup_le fun w hw ↦ ?_
    obtain ⟨hadj, -, hvw, -, -⟩ := c1Residual_child_props P w (F.mem_rootNeighbors_iff.mp hw)
    exact hvw ▸ (P.le_maxVertices_of_adj hadj).trans_eq hfv
  rcases lt_or_eq_of_le hF_mv_le with hmv_lt | hmv_eq
  · exact .inr (.inr (.inr (by simp [residualFamily4, hF_v, hF_s, hF_m, hB.1, hB.2.1, hB.2.2.1,
      hB.2.2.2, show F.maxVertices ≤ f - 1 by omega])))
  have hF_ms_le : F.maxSelfLoops ≤ g := by
    rw [F.maxSelfLoops_def]; refine Finset.sup_le fun w hw ↦ ?_
    rw [Finset.mem_filter, F.mem_rootNeighbors_iff] at hw
    obtain ⟨hadj, -, hvw, hsw, -⟩ := c1Residual_child_props P w hw.1
    exact hsw ▸ (P.le_maxSelfLoops_of_adj hadj (by rw [← hvw, hw.2, hmv_eq, hfv])).trans_eq hgv
  rcases lt_or_eq_of_le hF_ms_le with hms_lt | hms_eq
  · exact .inr (.inr (.inl ⟨by omega, by simp [residualFamily3, hF_v, hF_s, hF_m, hmv_eq,
      hB.2.1, hB.2.2.1, hB.2.2.2, show F.maxSelfLoops ≤ g - 1 by omega]⟩))
  have hF_mm_le : F.maxMultEdges ≤ h := by
    rw [F.maxMultEdges_def]; refine Finset.sup_le fun w hw ↦ ?_
    rw [Finset.mem_filter, F.mem_rootNeighbors_iff] at hw
    obtain ⟨hadj, -, hvw, hsw, hmw⟩ := c1Residual_child_props P w hw.1
    exact hmw ▸ (P.le_maxMultEdges_of_adj hadj (by rw [← hvw, hw.2.1, hmv_eq, hfv])
      (by rw [← hsw, hw.2.2, hms_eq, hgv])).trans_eq hhv
  rcases lt_or_eq_of_le hF_mm_le with hmm_lt | hmm_eq
  · exact .inr (.inl ⟨by omega, by simp [residualFamily2, hF_v, hF_s, hF_m, hmv_eq, hms_eq,
      hB.2.2.1, hB.2.2.2, show F.maxMultEdges ≤ h - 1 by omega]⟩)
  have hF_two : 2 ≤ F.vertexCount := by
    have : F.vertexCount ≠ 1 := mt F.maxVertices_eq_zero_iff.mpr (by omega)
    have := F.vertexCount_pos; omega
  obtain ⟨w, hw_adj, hw1, hw2, hw3, hw4⟩ := F.exists_adj_root_eq_max_of_two_le_vertexCount hF_two
  obtain ⟨hadj, hnotC1, hvw, hsw, hmw⟩ := c1Residual_child_props P w hw_adj
  have hpw_r_le := (P.le_maxRootMultEdges_of_adj hadj (by rw [← hvw, hw1, hmv_eq, hfv])
    (by rw [← hsw, hw2, hms_eq, hgv]) (by rw [← hmw, hw3, hmm_eq, hhv])).trans_eq hkv
  have hml_lt : F.maxRootMultEdges < k := hw4 ▸ lt_of_le_of_ne hpw_r_le fun hr ↦ hnotC1
    ⟨by rw [← hvw, hw1, hmv_eq], by rw [← hsw, hw2, hms_eq], by rw [← hmw, hw3, hmm_eq], hr⟩
  exact .inl ⟨by omega, by simp [residualFamily1, hF_v, hF_s, hF_m, hmv_eq, hms_eq, hmm_eq,
    hB.2.2.2, show F.maxRootMultEdges ≤ k - 1 by omega]⟩

/-- **Lemma 1(ii), uniqueness (`\label{L_1_ii}`, line 287)**: an isomorphism class `c` belongs
to at most one of the four active residual subproblem families when $1 \le f$. -/
theorem lemma1_ii_unique {n s m f g h k y : ℕ} (hf : 1 ≤ f) (c : IsoClass) :
    (1 ≤ k ∧ c ∈ residualFamily1 n s m f g h k y →
      ¬(1 ≤ h ∧ c ∈ residualFamily2 n s m f g h k y) ∧
        ¬(1 ≤ g ∧ c ∈ residualFamily3 n s m f g h k y) ∧
        c ∉ residualFamily4 n s m f g h k y) ∧
    (1 ≤ h ∧ c ∈ residualFamily2 n s m f g h k y →
      ¬(1 ≤ g ∧ c ∈ residualFamily3 n s m f g h k y) ∧
        c ∉ residualFamily4 n s m f g h k y) ∧
    (1 ≤ g ∧ c ∈ residualFamily3 n s m f g h k y → c ∉ residualFamily4 n s m f g h k y) := by
  let d {A B : Finset IsoClass} (h : Disjoint A B) (ha : c ∈ A) (hb : c ∈ B) : False :=
    Finset.disjoint_left.mp h ha hb
  exact ⟨fun ⟨_, h1⟩ ↦ ⟨fun ⟨hh, h2⟩ ↦ d (disjoint_residualFamily1_residualFamily2 hh) h1 h2,
      fun ⟨hg, h3⟩ ↦ d (disjoint_residualFamily1_residualFamily3 hg) h1 h3,
      fun h4 ↦ d (disjoint_residualFamily1_residualFamily4 hf) h1 h4⟩,
    fun ⟨_, h2⟩ ↦ ⟨fun ⟨hg, h3⟩ ↦ d (disjoint_residualFamily2_residualFamily3 hg) h2 h3,
      fun h4 ↦ d (disjoint_residualFamily2_residualFamily4 hf) h2 h4⟩,
    fun ⟨_, h3⟩ h4 ↦ d (disjoint_residualFamily3_residualFamily4 hf) h3 h4⟩
end ResidualAndLemma1

/-! ### 3. Figure 1 (`relation.eps.png`) Rooted Tree-like Multigraph on `Fin 35` -/

section Figure1

private def fig1Parent (v : Fin 35) : Fin 35 := match v.val with
  | 0|1|8|15|22|29 => 0 | 2|3 => 1 | 4|5 => 2 | 6|7 => 3 | 9|10 => 8 | 11|12 => 9 | 13|14 => 10
  | 16|17 => 15 | 18|19 => 16 | 20|21 => 17 | 23|24|25 => 22 | 26|27|28 => 24 | 30|31|32 => 29
  | 33|34 => 32 | _ => 0
private lemma fig1Parent_lt {v : Fin 35} (hv : v ≠ 0) : fig1Parent v < v := by
  fin_cases v <;> first | exact absurd rfl hv | decide
private lemma fig1Parent_iter3 (v : Fin 35) : fig1Parent^[3] v = 0 := by fin_cases v <;> decide
private def fig1SelfLoops (v : Fin 35) : ℕ :=
  match v.val with | 2|3|9|10|16|17|24|32 => 1 | _ => 0
private def fig1ParentMult (v : Fin 35) : ℕ := match v.val with
  | 1|2|3|4|5|6|7|9|10|11|12|13|14|18|19|20|21|23|25|26|28|30|31|33|34 => 1 | _ => 0
private def fig1Graph : SimpleGraph (Fin 35) where
  Adj u v := u ≠ v ∧ (fig1Parent u = v ∨ fig1Parent v = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩
private instance : DecidableRel fig1Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (fig1Parent u = v ∨ fig1Parent v = u)))
private lemma fig1Graph_adj_parent {v : Fin 35} (hv : v ≠ 0) :
    fig1Graph.Adj (fig1Parent v) v := ⟨Fin.ne_of_lt (fig1Parent_lt hv), Or.inr rfl⟩
private lemma fig1_pair_inj : Function.Injective (fun w : Fin 35 ↦ s(w, fig1Parent w)) := by
  intro u v huv; rcases Sym2.eq_iff.mp huv with ⟨rfl, _⟩ | ⟨hu, hv⟩; · rfl
  by_cases hu0 : u = 0; · exact hu0 ▸ hv
  have hv0 : v ≠ 0 := by rintro rfl; exact hu0 hu
  exact absurd (lt_trans (hu ▸ fig1Parent_lt hv0) (hv ▸ fig1Parent_lt hu0)) (lt_irrefl _)
private lemma fig1_path_exists (v : Fin 35) :
    ∃ p : fig1Graph.Walk 0 v, p.IsPath ∧ ∀ w ∈ p.support, w ≤ v := by
  induction hv : v.val using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    by_cases hv0 : v = 0
    · subst hv0; exact ⟨.nil, .nil, fun w hw ↦ by simpa using hw⟩
    · obtain ⟨p, hp, hle⟩ := ih (fig1Parent v).val (hv ▸ fig1Parent_lt hv0) _ rfl
      refine ⟨p.concat (fig1Graph_adj_parent hv0), hp.concat (fun hm ↦
        absurd (hle v hm) (not_le_of_gt (fig1Parent_lt hv0))) _, fun w hw ↦ ?_⟩
      rcases List.mem_append.mp (Walk.support_concat .. ▸ hw) with hw | hw
      · exact (hle w hw).trans (fig1Parent_lt hv0).le
      · rw [List.mem_singleton.mp hw]
private lemma isTree_fig1Graph : fig1Graph.IsTree := by
  have hE : fig1Graph.edgeSet =
      ↑((Finset.univ.erase (0 : Fin 35)).image fun v ↦ s(v, fig1Parent v)) := by
    ext e; induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        ne_eq, and_true]
      refine ⟨?_, fun ⟨w, hw0, hw⟩ ↦ ?_⟩
      · rintro ⟨hne, hpu | hpv⟩
        · exact ⟨u, by rintro rfl; exact hne hpu, by rw [hpu]⟩
        · exact ⟨v, by rintro rfl; exact hne.symm hpv, by rw [hpv, Sym2.eq_swap]⟩
      · have hadj := (fig1Graph_adj_parent hw0).symm; rwa [← mem_edgeSet, hw, mem_edgeSet] at hadj
  refine isTree_iff_connected_and_card.mpr ⟨{ preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }, ?_⟩
  · obtain ⟨pu, -, -⟩ := fig1_path_exists u; obtain ⟨pv, -, -⟩ := fig1_path_exists v
    exact ⟨pu.reverse.append pv⟩
  · rw [hE, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ fig1_pair_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]

private def fig1EdgeMultAux (u v : Fin 35) : ℕ :=
  if fig1Parent u = v ∧ u ≠ 0 then fig1ParentMult u
  else if fig1Parent v = u ∧ v ≠ 0 then fig1ParentMult v else 0
private lemma fig1EdgeMultAux_symm (u v : Fin 35) : fig1EdgeMultAux u v = fig1EdgeMultAux v u := by
  unfold fig1EdgeMultAux; by_cases hu : fig1Parent u = v ∧ u ≠ 0
  · have hv : ¬(fig1Parent v = u ∧ v ≠ 0) := fun ⟨hvu, hv0⟩ ↦
      lt_asymm (hu.1 ▸ fig1Parent_lt hu.2) (hvu ▸ fig1Parent_lt hv0)
    simp [hu, hv]
  · simp [hu]
/-- Concrete 35-vertex rooted tree-like multigraph on `Fin 35` realizing Figure 1
(`relation.eps.png`) with root `0 = r` and five root branches `1..7`, `8..14`, `15..21`, `22..28`,
and `29..34`. -/
def fig1Multigraph : RootedTreeMultigraph (Fin 35) where
  graph := fig1Graph; isTree := isTree_fig1Graph; root := 0; selfLoops := fig1SelfLoops
  edgeMult := Sym2.lift ⟨fig1EdgeMultAux, fig1EdgeMultAux_symm⟩
  edgeMult_eq_zero_of_not_adj u v h := by
    change fig1EdgeMultAux u v = 0; unfold fig1EdgeMultAux; split_ifs with h1 h2
    · exact absurd ⟨Fin.ne_of_gt (h1.1 ▸ fig1Parent_lt h1.2), Or.inl h1.1⟩ h
    · exact absurd ⟨Fin.ne_of_lt (h2.1 ▸ fig1Parent_lt h2.2), Or.inr h2.1⟩ h
    · rfl

private lemma fig1Graph_treeParent {v : Fin 35} (hv : v ≠ 0) :
    isTree_fig1Graph.treeParent 0 v = fig1Parent v := by
  rw [isTree_fig1Graph.treeParent_eq_iff hv, isTree_fig1Graph.isChild_def,
    isTree_fig1Graph.isAncestor_def]
  obtain ⟨p, hp, hle⟩ := fig1_path_exists (fig1Parent v)
  have hp' : (p.concat (fig1Graph_adj_parent hv)).IsPath :=
    hp.concat (fun hm ↦ absurd (hle v hm) (not_le_of_gt (fig1Parent_lt hv))) _
  refine ⟨fig1Graph_adj_parent hv, ?_⟩
  rw [← isTree_fig1Graph.uniquePath_eq_of_isPath hp', Walk.support_concat, List.mem_append]
  exact Or.inl p.end_mem_support
private def fig1AncAux : ℕ → Fin 35 → Fin 35 → Bool
  | 0, u, v => u == v
  | fuel + 1, u, v => (u == v) || (v != 0 && fig1AncAux fuel u (fig1Parent v))
private def fig1IsAnc (u v : Fin 35) : Bool := fig1AncAux 3 u v
private lemma fig1AncAux_iff (n : ℕ) (u v : Fin 35) (hv : fig1Parent^[n] v = 0) :
    fig1AncAux n u v = true ↔ isTree_fig1Graph.IsAncestor 0 u v := by
  induction n generalizing v with
  | zero => obtain rfl : v = 0 := hv; simp [fig1AncAux, isTree_fig1Graph.isAncestor_root_iff]
  | succ n ih =>
    by_cases hv0 : v = 0
    · subst hv0; simp [fig1AncAux, isTree_fig1Graph.isAncestor_root_iff]
    · have hv' : fig1Parent^[n] (fig1Parent v) = 0 := by
        simpa [Function.iterate_succ_apply] using hv
      simp only [fig1AncAux, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, hv0,
        ne_eq, not_false_eq_true, true_and, ih (fig1Parent v) hv']
      rw [isTree_fig1Graph.isAncestor_iff_eq_or_isAncestor_treeParent hv0, fig1Graph_treeParent hv0]
private lemma fig1IsAnc_iff (u v : Fin 35) :
    fig1IsAnc u v = true ↔ isTree_fig1Graph.IsAncestor 0 u v :=
  fig1AncAux_iff 3 u v (fig1Parent_iter3 v)

private lemma fig1_sum_sector (f : Fin 35 → ℕ) (v : Fin 35)
    [Fintype (fig1Multigraph.isTree.sector fig1Multigraph.root v)] :
    (∑ x : fig1Multigraph.isTree.sector fig1Multigraph.root v, f x.1) =
      ∑ w : Fin 35, if fig1IsAnc v w then f w else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ ↦ x.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fig1IsAnc_iff v x.1).mpr x.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (fig1IsAnc_iff v w).mp (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)
private lemma fig1_sum_edgeMult (p : Sym2 (Fin 35) → Prop) [DecidablePred p] :
    (∑ e : Sym2 (Fin 35), if p e then fig1Multigraph.edgeMult e else 0) =
      ∑ w : Fin 35, if p s(w, fig1Parent w) then fig1ParentMult w else 0 := by
  have hp (w : Fin 35) : fig1Multigraph.edgeMult s(w, fig1Parent w) = fig1ParentMult w := by
    change fig1EdgeMultAux w (fig1Parent w) = fig1ParentMult w; unfold fig1EdgeMultAux
    by_cases hw : w = 0
    · subst hw; rfl
    · simp [hw]
  have hz {e : Sym2 (Fin 35)}
      (he : e ∉ Finset.univ.image fun w : Fin 35 ↦ s(w, fig1Parent w)) :
      fig1Multigraph.edgeMult e = 0 := by
    induction e using Sym2.ind with
    | _ x y =>
      change fig1EdgeMultAux x y = 0; unfold fig1EdgeMultAux; split_ifs with h1 h2
      · exact (he (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, h1.1 ▸ rfl⟩)).elim
      · exact (he (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, by rw [Sym2.eq_swap, h2.1]⟩)).elim
      · rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun w ↦ s(w, fig1Parent w)))
    (fun e _ he ↦ by simp [hz he]), Finset.sum_image (fun _ _ _ _ h ↦ fig1_pair_inj h)]
  exact Finset.sum_congr rfl fun w _ ↦ by simp [hp w]
private lemma fig1_descendantMultEdges_eq (v : Fin 35) :
    fig1Multigraph.descendantMultEdges v =
      ∑ w : Fin 35, if fig1IsAnc v w && fig1IsAnc v (fig1Parent w)
        then fig1ParentMult w else 0 := by
  classical
  rw [← fig1Multigraph.descendantSubgraph_totalMultEdges v, totalMultEdges_def]
  let S := (Finset.univ : Finset (Sym2 (fig1Multigraph.isTree.sector fig1Multigraph.root v))).image
    (Sym2.map Subtype.val)
  have h1 : (∑ e : Sym2 (fig1Multigraph.isTree.sector fig1Multigraph.root v),
      (fig1Multigraph.descendantSubgraph v).edgeMult e) = ∑ e ∈ S, fig1Multigraph.edgeMult e := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)]; rfl
  have hS : S = Finset.univ.filter fun e : Sym2 (Fin 35) ↦ ∀ u ∈ e, fig1IsAnc v u = true := by
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Sym2.mem_iff,
        forall_eq_or_imp, forall_eq, fig1IsAnc_iff]
      refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨s(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩
      have hm (u : Fin 35) (hu : u ∈ s(x, y)) : isTree_fig1Graph.IsAncestor 0 v u := by
        rcases Sym2.mem_map.mp (hc ▸ hu) with ⟨a, -, rfl⟩; exact a.2
      exact ⟨hm x (Sym2.mem_mk_left _ _), hm y (Sym2.mem_mk_right _ _)⟩
  rw [h1, hS, Finset.sum_filter]
  simpa only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Bool.and_eq_true] using
    fig1_sum_edgeMult fun e ↦ ∀ u ∈ e, fig1IsAnc v u = true

theorem fig1Multigraph_vertexCount : fig1Multigraph.vertexCount = 35 := rfl
theorem fig1Multigraph_totalSelfLoops : fig1Multigraph.totalSelfLoops = 8 := by
  rw [totalSelfLoops_def]; change ∑ v : Fin 35, fig1SelfLoops v = 8; decide
theorem fig1Multigraph_totalMultEdges : fig1Multigraph.totalMultEdges = 25 := by
  rw [totalMultEdges_def]; have h := fig1_sum_edgeMult (fun _ ↦ True)
  simp only [ite_true] at h; rw [h]; decide
private lemma fig1Multigraph_rootNeighbors : fig1Multigraph.rootNeighbors = {1, 8, 15, 22, 29} := by
  ext v; rw [mem_rootNeighbors_iff]; change fig1Graph.Adj 0 v ↔ _; fin_cases v <;> decide

/-- First root-child signature in Figure 1 (`relation.eps.png`, lines 261–267): Condition (C1). -/
def fig1Sig1 : ChildSignature := ChildSignature.mk 7 2 6 1 0
/-- Second root-child signature in Figure 1 (`relation.eps.png`, lines 261–267): Condition (C2). -/
def fig1Sig2 : ChildSignature := ChildSignature.mk 7 2 6 0 0
/-- Third root-child signature in Figure 1 (`relation.eps.png`, lines 261–267): Condition (C3). -/
def fig1Sig3 : ChildSignature := ChildSignature.mk 7 2 4 0 0
/-- Fourth root-child signature in Figure 1 (`relation.eps.png`, lines 261–267): Condition (C4). -/
def fig1Sig4 : ChildSignature := ChildSignature.mk 7 1 4 0 0
/-- Fifth root-child signature in Figure 1 (`relation.eps.png`, lines 261–267): Condition (C5). -/
def fig1Sig5 : ChildSignature := ChildSignature.mk 6 1 4 0 0

private lemma fig1_cs_eq {v : Fin 35} {a b c d e : ℕ}
    (ha : (∑ w : Fin 35, if fig1IsAnc v w then 1 else 0) = a)
    (hb : (∑ w : Fin 35, if fig1IsAnc v w then fig1SelfLoops w else 0) = b)
    (hc : (∑ w : Fin 35, if fig1IsAnc v w && fig1IsAnc v (fig1Parent w)
      then fig1ParentMult w else 0) = c)
    (hd : fig1EdgeMultAux 0 v = d) (he : fig1SelfLoops v = e) :
    fig1Multigraph.childSignature 0 v = ChildSignature.mk a b c d e := by
  classical
  refine ChildSignature.ext ?_ ?_ ?_ ?_ ?_
  · rw [childSignature_vertices, ← fig1Multigraph.descendantSubgraph_vertexCount v,
      vertexCount_def, Fintype.card_eq_sum_ones]; exact (fig1_sum_sector (fun _ ↦ 1) v).trans ha
  · rw [childSignature_selfLoops, ← fig1Multigraph.descendantSubgraph_totalSelfLoops v,
      totalSelfLoops_def]; exact (fig1_sum_sector fig1SelfLoops v).trans hb
  · rw [childSignature_multEdges, fig1_descendantMultEdges_eq, hc]
  · rw [childSignature_parentEdgeMult]; exact hd
  · rw [childSignature_childSelfLoops]; exact he
theorem fig1Multigraph_childSignature_1 : fig1Multigraph.childSignature 0 1 = fig1Sig1 :=
  fig1_cs_eq (by decide) (by decide) (by decide) (by decide) rfl
theorem fig1Multigraph_childSignature_8 : fig1Multigraph.childSignature 0 8 = fig1Sig2 :=
  fig1_cs_eq (by decide) (by decide) (by decide) (by decide) rfl
theorem fig1Multigraph_childSignature_15 : fig1Multigraph.childSignature 0 15 = fig1Sig3 :=
  fig1_cs_eq (by decide) (by decide) (by decide) (by decide) rfl
theorem fig1Multigraph_childSignature_22 : fig1Multigraph.childSignature 0 22 = fig1Sig4 :=
  fig1_cs_eq (by decide) (by decide) (by decide) (by decide) rfl
theorem fig1Multigraph_childSignature_29 : fig1Multigraph.childSignature 0 29 = fig1Sig5 :=
  fig1_cs_eq (by decide) (by decide) (by decide) (by decide) rfl

private lemma fig1_branch_cs {v : Fin 35} {a b c d e : ℕ}
    (h : fig1Multigraph.childSignature 0 v = ChildSignature.mk a b c d e) :
    fig1Multigraph.descendantVertexCount v = a ∧ fig1Multigraph.descendantSelfLoops v = b ∧
      fig1Multigraph.descendantMultEdges v = c ∧ fig1Multigraph.rootEdgeMult v = d := by
  rw [← fig1Multigraph.childSignature_vertices 0 v, ← fig1Multigraph.childSignature_selfLoops 0 v,
    ← fig1Multigraph.childSignature_multEdges 0 v,
    ← fig1Multigraph.childSignature_root_parentEdgeMult v, show fig1Multigraph.root = 0 from rfl, h]
  exact ⟨rfl, rfl, rfl, rfl⟩
private lemma fig1_branch_bounds {v : Fin 35} (hv : v ∈ fig1Multigraph.rootNeighbors) :
    fig1Multigraph.descendantVertexCount v ≤ 7 ∧ fig1Multigraph.descendantSelfLoops v ≤ 2 ∧
      fig1Multigraph.descendantMultEdges v ≤ 6 ∧ fig1Multigraph.rootEdgeMult v ≤ 1 := by
  rw [fig1Multigraph_rootNeighbors] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · have := fig1_branch_cs fig1Multigraph_childSignature_1; omega
  · have := fig1_branch_cs fig1Multigraph_childSignature_8; omega
  · have := fig1_branch_cs fig1Multigraph_childSignature_15; omega
  · have := fig1_branch_cs fig1Multigraph_childSignature_22; omega
  · have := fig1_branch_cs fig1Multigraph_childSignature_29; omega
private lemma fig1_adj1 : fig1Multigraph.graph.Adj fig1Multigraph.root 1 :=
  fig1Graph_adj_parent (v := 1) (by decide)
private lemma fig1_b1 :
    fig1Multigraph.descendantVertexCount 1 = 7 ∧ fig1Multigraph.descendantSelfLoops 1 = 2 ∧
      fig1Multigraph.descendantMultEdges 1 = 6 ∧ fig1Multigraph.rootEdgeMult 1 = 1 :=
  fig1_branch_cs fig1Multigraph_childSignature_1

theorem fig1Multigraph_maxVertices : fig1Multigraph.maxVertices = 7 := le_antisymm
  (fig1Multigraph.maxVertices_def.symm ▸ Finset.sup_le fun _ h ↦ (fig1_branch_bounds h).1)
  (fig1_b1.1 ▸ fig1Multigraph.le_maxVertices_of_adj fig1_adj1)
theorem fig1Multigraph_maxSelfLoops : fig1Multigraph.maxSelfLoops = 2 := le_antisymm
  (fig1Multigraph.maxSelfLoops_def.symm ▸
    Finset.sup_le fun _ h ↦ (fig1_branch_bounds (Finset.mem_filter.mp h).1).2.1)
  (fig1_b1.2.1 ▸ fig1Multigraph.le_maxSelfLoops_of_adj fig1_adj1
    (fig1_b1.1.trans fig1Multigraph_maxVertices.symm))
theorem fig1Multigraph_maxMultEdges : fig1Multigraph.maxMultEdges = 6 := le_antisymm
  (fig1Multigraph.maxMultEdges_def.symm ▸
    Finset.sup_le fun _ h ↦ (fig1_branch_bounds (Finset.mem_filter.mp h).1).2.2.1)
  (fig1_b1.2.2.1 ▸ fig1Multigraph.le_maxMultEdges_of_adj fig1_adj1
    (fig1_b1.1.trans fig1Multigraph_maxVertices.symm)
    (fig1_b1.2.1.trans fig1Multigraph_maxSelfLoops.symm))
theorem fig1Multigraph_maxRootMultEdges : fig1Multigraph.maxRootMultEdges = 1 := le_antisymm
  (fig1Multigraph.maxRootMultEdges_def.symm ▸
    Finset.sup_le fun _ h ↦ (fig1_branch_bounds (Finset.mem_filter.mp h).1).2.2.2)
  (fig1_b1.2.2.2 ▸ fig1Multigraph.le_maxRootMultEdges_of_adj fig1_adj1
    (fig1_b1.1.trans fig1Multigraph_maxVertices.symm)
    (fig1_b1.2.1.trans fig1Multigraph_maxSelfLoops.symm)
    (fig1_b1.2.2.1.trans fig1Multigraph_maxMultEdges.symm))
theorem fig1Multigraph_mem_subproblem :
    fig1Multigraph.toIsoClass ∈ subproblemEqEqEqEq 35 8 25 7 2 6 1 := by
  simp [fig1Multigraph_vertexCount, fig1Multigraph_totalSelfLoops, fig1Multigraph_totalMultEdges,
    fig1Multigraph_maxVertices, fig1Multigraph_maxSelfLoops, fig1Multigraph_maxMultEdges,
    fig1Multigraph_maxRootMultEdges]

theorem fig1Multigraph_satisfiesC1 : fig1Multigraph.SatisfiesC1 7 2 6 1 1 := fig1_b1
theorem fig1Multigraph_satisfiesC2 : fig1Multigraph.SatisfiesC2 7 2 6 1 8 := by
  rw [satisfiesC2_def]; have := fig1_branch_cs fig1Multigraph_childSignature_8; omega
theorem fig1Multigraph_satisfiesC3 : fig1Multigraph.SatisfiesC3 7 2 6 25 15 := by
  rw [satisfiesC3_def]; have := fig1_branch_cs fig1Multigraph_childSignature_15; omega
theorem fig1Multigraph_satisfiesC4 : fig1Multigraph.SatisfiesC4 7 2 25 22 := by
  rw [satisfiesC4_def]; have := fig1_branch_cs fig1Multigraph_childSignature_22; omega
theorem fig1Multigraph_satisfiesC5 : fig1Multigraph.SatisfiesC5 7 8 25 29 := by
  rw [satisfiesC5_def]; have := fig1_branch_cs fig1Multigraph_childSignature_29; omega

theorem fig1Multigraph_c1Count : fig1Multigraph.c1Count 7 2 6 1 = 1 := by
  have h1 : fig1Multigraph.c1Neighbors 7 2 6 1 = {1} := by
    ext v; rw [fig1Multigraph.mem_c1Neighbors_iff, ← fig1Multigraph.mem_rootNeighbors_iff,
      fig1Multigraph_rootNeighbors, Finset.mem_singleton]
    refine ⟨fun ⟨hv, h⟩ ↦ ?_, by rintro rfl; exact ⟨by decide, fig1Multigraph_satisfiesC1⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd fig1Multigraph_satisfiesC2 (not_satisfiesC2_of_satisfiesC1 h)
    · exact absurd fig1Multigraph_satisfiesC3 (not_satisfiesC3_of_satisfiesC1 h)
    · exact absurd fig1Multigraph_satisfiesC4 (not_satisfiesC4_of_satisfiesC1 h)
    · exact absurd fig1Multigraph_satisfiesC5 (not_satisfiesC5_of_satisfiesC1 h)
  rw [c1Count_def, h1, Finset.card_singleton]
/-- Figure 1 (`relation.eps.png`, lines 261–267) strict decreasing canonical ordering cascade. -/
theorem fig1Sig_strict_chain :
    fig1Sig5 < fig1Sig4 ∧ fig1Sig4 < fig1Sig3 ∧ fig1Sig3 < fig1Sig2 ∧ fig1Sig2 < fig1Sig1 := by
  unfold fig1Sig1 fig1Sig2 fig1Sig3 fig1Sig4 fig1Sig5; simp only [ChildSignature.lt_iff]; decide
end Figure1

/-! ### 4. Section 3.3 Counterexample to Unedited Residual Filter in Lemma 1 -/

section CounterexampleLemma1
open scoped IsoClass

/-- Isomorphism class of `P.descendantSubgraph v` without exposing a `Fintype` instance on
`P.isTree.sector P.root v`. -/
noncomputable def descendantIsoClass {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    (v : V) : IsoClass := by classical exact (P.descendantSubgraph v).toIsoClass
theorem descendantIsoClass_eq_toIsoClass {V : Type*} (P : RootedTreeMultigraph V) [Fintype V]
    (v : V) [Fintype (P.isTree.sector P.root v)] :
    P.descendantIsoClass v = (P.descendantSubgraph v).toIsoClass := by
  unfold descendantIsoClass; congr!

/-- Concrete 3-vertex rooted tree-like multigraph on `Fin 3` ($n = 3, s = 0, m = 1, f = 1, g = 0,
h = 0, k = 1$): root `0` adjacent to leaves `1` and `2`, zero self-loops, `edgeMult s(0, 1) = 1`,
and `edgeMult s(0, 2) = 0`. -/
def counterexampleLemma1Multigraph : RootedTreeMultigraph (Fin 3) where
  graph := starGraph (0 : Fin 3); isTree := isTree_starGraph (0 : Fin 3); root := 0
  selfLoops _ := 0; edgeMult e := if e = s((0 : Fin 3), 1) then 1 else 0
  edgeMult_eq_zero_of_not_adj u v h := by
    split_ifs with heq
    · exfalso; apply h; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rfl

private lemma counterexampleLemma1Multigraph_rootNeighbors :
    counterexampleLemma1Multigraph.rootNeighbors = {1, 2} := by
  ext v; rw [mem_rootNeighbors_iff]
  change (starGraph (0 : Fin 3)).Adj 0 v ↔ v ∈ ({1, 2} : Finset (Fin 3)); fin_cases v <;> decide

/-- **Refutation of the unedited residual filter in Section 3.3 (lines 270–271 and Lemma 1,
lines 282–283)**: at $(n, s, m, f, g, h, k) = (3, 0, 1, 1, 0, 0, 1)$,
`counterexampleLemma1Multigraph` belongs to $\mathcal{P}(3, 0, 1, 1_{=}, 0_{=}, 0_{=}, 1_{=})$ with
C1 count `c1Count = 1 ≤ 1 / (0 + 1)`, whereas the unedited filter omitting $e(r_P v) = k$ has
cardinality $2 > 1 = \lfloor m / (h + k) \rfloor$, violating Lemma 1(i). -/
theorem counterexample_lemma1_without_rootEdgeMult_eq :
    counterexampleLemma1Multigraph.toIsoClass ∈ subproblemEqEqEqEq 3 0 1 1 0 0 1 ∧
      counterexampleLemma1Multigraph.c1Count 1 0 0 1 = 1 ∧
      (counterexampleLemma1Multigraph.rootNeighbors.filter fun v ↦
        counterexampleLemma1Multigraph.descendantIsoClass v ∈
          subproblemLeLeLeLe 1 0 0 0 0 0 0).card = 2 := by
  set P := counterexampleLemma1Multigraph
  have hv : P.vertexCount = 3 := rfl
  have hs : P.totalSelfLoops = 0 := by rw [totalSelfLoops_def]; exact Finset.sum_const_zero
  have hm : P.totalMultEdges = 1 := by
    rw [totalMultEdges_def]; exact Finset.sum_ite_eq' Finset.univ s((0 : Fin 3), 1) (fun _ ↦ 1)
  have hr1 : P.rootEdgeMult 1 = 1 := rfl
  have hr2 : P.rootEdgeMult 2 = 0 := by
    rw [rootEdgeMult_def]
    change (if s((0 : Fin 3), 2) = s((0 : Fin 3), 1) then 1 else 0) = 0
    decide
  have hvs := P.vertexCount_eq_one_add_sum_rootNeighbors
  have hms := P.totalMultEdges_eq_sum_rootNeighbors
  rw [counterexampleLemma1Multigraph_rootNeighbors,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hvs hms
  have hv12 : P.descendantVertexCount 1 = 1 ∧ P.descendantVertexCount 2 = 1 := by
    have := P.descendantVertexCount_pos 1; have := P.descendantVertexCount_pos 2; omega
  have hm12 : P.descendantMultEdges 1 = 0 ∧ P.descendantMultEdges 2 = 0 := by omega
  have hs_all (v : Fin 3) : P.descendantSelfLoops v = 0 :=
    Nat.eq_zero_of_le_zero (hs ▸ P.descendantSelfLoops_le v)
  have hmv : P.maxVertices = 1 := by
    rw [P.maxVertices_def, counterexampleLemma1Multigraph_rootNeighbors, Finset.sup_insert,
      Finset.sup_singleton, hv12.1, hv12.2]; rfl
  have hms_eq : P.maxSelfLoops = 0 := Nat.eq_zero_of_le_zero (hs ▸ P.maxSelfLoops_le_totalSelfLoops)
  have hmm : P.maxMultEdges = 0 := by
    rw [P.maxMultEdges_def]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun v hv_m ↦ ?_)
    rw [Finset.mem_filter, counterexampleLemma1Multigraph_rootNeighbors, Finset.mem_insert,
      Finset.mem_singleton] at hv_m
    rcases hv_m.1 with rfl | rfl <;> first | exact hm12.1.le | exact hm12.2.le
  have hmk : P.maxRootMultEdges = 1 := by
    have := P.maxRootMultEdges_le_totalMultEdges
    have := P.le_maxRootMultEdges_of_adj (by change (starGraph (0 : Fin 3)).Adj 0 1; decide)
      (hv12.1.trans hmv.symm) ((hs_all 1).trans hms_eq.symm) (hm12.1.trans hmm.symm)
    omega
  have hc1 : P.c1Neighbors 1 0 0 1 = {1} := by
    ext v; rw [P.mem_c1Neighbors_iff, ← P.mem_rootNeighbors_iff,
      counterexampleLemma1Multigraph_rootNeighbors, Finset.mem_singleton, satisfiesC1_def]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ h.elim id fun h2 ↦ by subst h2; omega,
      by rintro rfl; exact ⟨.inl rfl, hv12.1, hs_all 1, hm12.1, hr1⟩⟩
  have hfilter : (P.rootNeighbors.filter fun v ↦
      P.descendantIsoClass v ∈ subproblemLeLeLeLe 1 0 0 0 0 0 0) = P.rootNeighbors := by
    rw [Finset.filter_eq_self]; intro v hv_m; classical
    let _ : Fintype (P.isTree.sector P.root v) := Fintype.ofFinite _
    rw [counterexampleLemma1Multigraph_rootNeighbors, Finset.mem_insert,
      Finset.mem_singleton] at hv_m
    rw [descendantIsoClass_eq_toIsoClass, mem_subproblemLeLeLeLe_iff, mem_isoClassFinset_iff]
    let D := P.descendantSubgraph v
    have hdv : D.vertexCount = 1 :=
      (P.descendantSubgraph_vertexCount v).trans (by rcases hv_m with rfl | rfl <;> simp [hv12])
    have hdm : D.totalMultEdges = 0 :=
      (P.descendantSubgraph_totalMultEdges v).trans (by rcases hv_m with rfl | rfl <;> simp [hm12])
    simp [D, hdv, (P.descendantSubgraph_totalSelfLoops v).trans (hs_all v), hdm,
      D.maxVertices_eq_zero_of_vertexCount_eq_one hdv,
      D.maxSelfLoops_eq_zero_of_vertexCount_eq_one hdv,
      D.maxMultEdges_eq_zero_of_vertexCount_eq_one hdv,
      D.maxRootMultEdges_eq_zero_of_vertexCount_eq_one hdv]
  refine ⟨by simp [P, hv, hs, hm, hmv, hms_eq, hmm, hmk], ?_, ?_⟩
  · rw [c1Count_def, hc1, Finset.card_singleton]
  · rw [hfilter, counterexampleLemma1Multigraph_rootNeighbors]; decide
end CounterexampleLemma1
end RootedTreeMultigraph
end Papers.arxiv_2510_22302
