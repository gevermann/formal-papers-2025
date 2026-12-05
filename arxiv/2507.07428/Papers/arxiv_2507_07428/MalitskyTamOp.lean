module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Heinz H. Bauschke, Minh N.
   Dao, Matthew K. Tam, "Relocated Fixed-Point Iterations with Applications to Variable Stepsize
   Resolvent Splitting", arXiv:2507.07428v3, https://arxiv.org/abs/2507.07428v3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07428.Preliminaries
public import Papers.arxiv_2507_07428.RelocatedIteration
public import Papers.arxiv_2507_07428.GraphDROperator

/-!
# Malitsky--Tam Graph Incidence Matrix and Splitting Operator

First half of Section 5.2 of Atenas, Bauschke, Dao, and Tam (`arXiv:2507.07428v3`):

## Source correspondence

- Malitsky--Tam graph setting and path incidence matrix: `mtSubEdges`, `mtEdges`,
  `mtGraphDRSetting`, `mtIncidenceMatrix`, `isLaplacianFactor_mtIncidenceMatrix`.
- Malitsky--Tam resolvent tuple `mtZ` and operator `mtOp`.
- Correspondence with `graphDR_z` and `graphDR_op` (separating `N = 2` from `N ≥ 3`; see
  `README.md`), fixed-point characterization `mem_fixedPoints_mtOp_iff_const`, nonemptiness
  `nonempty_fixedPoints_mtOp`, averagedness `isAveraged_mtOp`, and joint continuity
  `isJointlyContinuousOn_mtOp`.
-/

@[expose] public section

namespace Papers.arxiv_2507_07428

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace Matrix NNReal

section MalitskyTamGraph

/-- Path spanning tree `E' = {(i, i + 1) : i = 0, ..., N - 2}` of the Malitsky--Tam graph. -/
def mtSubEdges (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun e ↦ e.1.1 + 1 = e.2.1

/-- Edge set `E = {(0, N - 1)} ∪ E'` of the Malitsky--Tam graph (`N ≥ 2`). -/
def mtEdges (N : ℕ) : Finset (Fin N × Fin N) :=
  if h : 2 ≤ N then insert (⟨0, by omega⟩, ⟨N - 1, by omega⟩) (mtSubEdges N) else mtSubEdges N

theorem mem_mtSubEdges_iff {N : ℕ} {e : Fin N × Fin N} :
    e ∈ mtSubEdges N ↔ e.1.1 + 1 = e.2.1 := by
  simp [mtSubEdges]

theorem mem_mtEdges_iff {N : ℕ} (hN : 2 ≤ N) {e : Fin N × Fin N} :
    e ∈ mtEdges N ↔ (e.1.1 = 0 ∧ e.2.1 = N - 1) ∨ e.1.1 + 1 = e.2.1 := by
  simp only [mtEdges, hN, ↓reduceDIte, Finset.mem_insert, mem_mtSubEdges_iff, Prod.ext_iff,
    Fin.ext_iff]

theorem mtSubEdges_acyclic {N : ℕ} :
    ∀ e ∈ mtSubEdges N, e.1.1 < e.2.1 := fun _ he ↦ by
  rw [mem_mtSubEdges_iff] at he; omega

/-- Connectivity of the underlying undirected spanning path `dagSimpleGraph (mtSubEdges N)`. -/
theorem mtSubEdges_connected {N : ℕ} (hN : 2 ≤ N) :
    (dagSimpleGraph (mtSubEdges N)).Connected := by
  let v₀ : Fin N := ⟨0, by omega⟩
  have hreach : ∀ k (hk : k < N), (dagSimpleGraph (mtSubEdges N)).Reachable v₀ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl v₀
    | succ k ih =>
      intro hk
      have hadj : (dagSimpleGraph (mtSubEdges N)).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        refine ⟨by simp [Fin.ext_iff], Or.inl ?_⟩
        exact mem_mtSubEdges_iff.mpr rfl
      exact (ih (by omega)).trans hadj.reachable
  have : Nonempty (Fin N) := ⟨v₀⟩
  exact ⟨fun u v ↦ (hreach u.1 u.isLt).symm.trans (hreach v.1 v.isLt)⟩

/-- `GraphDRSetting` instance for the Malitsky--Tam splitting graph (`N ≥ 2`). -/
def mtGraphDRSetting {N : ℕ} (hN : 2 ≤ N) : GraphDRSetting N where
  two_le := hN
  E := mtEdges N
  acyclic := fun e he ↦ by
    rw [mem_mtEdges_iff hN] at he
    rcases he with ⟨h0, hl⟩ | hsucc
    · change e.1.1 < e.2.1; omega
    · change e.1.1 < e.2.1; omega
  E' := mtSubEdges N
  sub := fun e he ↦ by rw [mem_mtEdges_iff hN]; exact Or.inr (mem_mtSubEdges_iff.mp he)
  connectedSub := mtSubEdges_connected hN

@[simp] theorem mtGraphDRSetting_E {N : ℕ} (hN : 2 ≤ N) :
    (mtGraphDRSetting hN).E = mtEdges N := rfl

@[simp] theorem mtGraphDRSetting_E' {N : ℕ} (hN : 2 ≤ N) :
    (mtGraphDRSetting hN).E' = mtSubEdges N := rfl

/-- For `N = 2`, every vertex of the Malitsky--Tam graph has degree `1`. -/
theorem mtGraphDRSetting_two_deg (hN : 2 ≤ 2) (i : Fin 2) :
    (mtGraphDRSetting hN).deg i = 1 := by
  rw [GraphDRSetting.deg_def, GraphDRSetting.inDeg_def, GraphDRSetting.outDeg_def,
    mtGraphDRSetting_E]
  clear hN; revert i; decide

/-- In-degree formula for vertices of the Malitsky--Tam graph when `N ≥ 3`. -/
theorem mtGraphDRSetting_three_le_inDeg {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    (mtGraphDRSetting (by omega : 2 ≤ N)).inDeg i =
      if i.1 = 0 then 0 else if i.1 < N - 1 then 1 else 2 := by
  have hN2 : 2 ≤ N := by omega
  rw [GraphDRSetting.inDeg_def, mtGraphDRSetting_E]
  split_ifs with h0 hlt
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he h2; rw [mem_mtEdges_iff hN2] at he
    have hv : e.2.1 = 0 := (congrArg Fin.val h2).trans h0
    rcases he with ⟨_, hl⟩ | hs <;> omega
  · have hset : (mtEdges N).filter (fun e ↦ e.2 = i) =
        {((⟨i.1 - 1, by omega⟩ : Fin N), i)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton, mem_mtEdges_iff hN2,
        Prod.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨⟨_, hl⟩ | hs, h2⟩
        · omega
        · exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr (by omega), h2⟩
    rw [hset, Finset.card_singleton]
  · have hlast : i.1 = N - 1 := by omega
    have hne : ((⟨0, by omega⟩ : Fin N), i) ≠ ((⟨N - 2, by omega⟩ : Fin N), i) := by
      intro h; have := congrArg (fun p : Fin N × Fin N ↦ p.1.1) h; dsimp at this; omega
    have hset : (mtEdges N).filter (fun e ↦ e.2 = i) =
        {((⟨0, by omega⟩ : Fin N), i), ((⟨N - 2, by omega⟩ : Fin N), i)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        mem_mtEdges_iff hN2, Prod.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨⟨h0', hl⟩ | hs, h2⟩
        · exact Or.inl ⟨h0', h2⟩
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inl ⟨h1, h2.trans hlast⟩, h2⟩
        · exact ⟨Or.inr (by omega), h2⟩
    rw [hset, Finset.card_pair hne]

/-- Out-degree formula for vertices of the Malitsky--Tam graph when `N ≥ 3`. -/
theorem mtGraphDRSetting_three_le_outDeg {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    (mtGraphDRSetting (by omega : 2 ≤ N)).outDeg i =
      if i.1 = 0 then 2 else if i.1 < N - 1 then 1 else 0 := by
  have hN2 : 2 ≤ N := by omega
  rw [GraphDRSetting.outDeg_def, mtGraphDRSetting_E]
  split_ifs with h0 hlt
  · have hne : (i, (⟨1, by omega⟩ : Fin N)) ≠ (i, (⟨N - 1, by omega⟩ : Fin N)) := by
      intro h; have := congrArg (fun p : Fin N × Fin N ↦ p.2.1) h; dsimp at this; omega
    have hset : (mtEdges N).filter (fun e ↦ e.1 = i) =
        {(i, (⟨1, by omega⟩ : Fin N)), (i, (⟨N - 1, by omega⟩ : Fin N))} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        mem_mtEdges_iff hN2, Prod.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨⟨_, hl⟩ | hs, h1⟩
        · exact Or.inr ⟨h1, hl⟩
        · exact Or.inl ⟨h1, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inr (by omega), h1⟩
        · exact ⟨Or.inl ⟨by omega, h2⟩, h1⟩
    rw [hset, Finset.card_pair hne]
  · have hset : (mtEdges N).filter (fun e ↦ e.1 = i) =
        {(i, (⟨i.1 + 1, by omega⟩ : Fin N))} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton, mem_mtEdges_iff hN2,
        Prod.ext_iff, Fin.ext_iff]
      constructor
      · rintro ⟨⟨h0', _⟩ | hs, h1⟩
        · omega
        · exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr (by omega), h1⟩
    rw [hset, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he h1; rw [mem_mtEdges_iff hN2] at he
    have hv : e.1.1 = i.1 := congrArg Fin.val h1
    rcases he with ⟨_, hl⟩ | hs
    · omega
    · have := e.2.isLt; omega

/-- Every vertex of the Malitsky--Tam graph has degree `2` when `N ≥ 3`. -/
theorem mtGraphDRSetting_three_le_deg {N : ℕ} (hN : 3 ≤ N) (i : Fin N) :
    (mtGraphDRSetting (by omega : 2 ≤ N)).deg i = 2 := by
  rw [GraphDRSetting.deg_def, mtGraphDRSetting_three_le_inDeg hN,
    mtGraphDRSetting_three_le_outDeg hN]
  split_ifs <;> omega

/-- Path incidence matrix `Z ∈ ℝ^{N × (N - 1)}` for the Malitsky--Tam spanning tree. -/
def mtIncidenceMatrix (N : ℕ) : Matrix (Fin N) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else if i.1 = j.1 + 1 then -1 else 0

theorem mtIncidenceMatrix_apply (N : ℕ) (i : Fin N) (j : Fin (N - 1)) :
    mtIncidenceMatrix N i j = if i.1 = j.1 then 1 else if i.1 = j.1 + 1 then -1 else 0 := rfl

private lemma mtIncidenceMatrix_mul_transpose_diag {N : ℕ} (i : Fin N) :
    (mtIncidenceMatrix N * (mtIncidenceMatrix N)ᵀ) i i =
      (if i.1 < N - 1 then (1 : ℝ) else 0) + (if 0 < i.1 then 1 else 0) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ j : Fin (N - 1),
      mtIncidenceMatrix N i j * (mtIncidenceMatrix N)ᵀ j i =
        (if i.1 = j.1 then (1 : ℝ) else 0) + (if i.1 = j.1 + 1 then 1 else 0) := fun j ↦ by
    rw [Matrix.transpose_apply, mtIncidenceMatrix_apply]
    by_cases h1 : i.1 = j.1
    · have h2 : i.1 ≠ j.1 + 1 := by omega
      simp [h1]
    · by_cases h2 : i.1 = j.1 + 1 <;> simp [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin (N - 1), if i.1 = j.1 then (1 : ℝ) else 0) =
      if i.1 < N - 1 then 1 else 0 := by
    by_cases hlt : i.1 < N - 1
    · rw [ite_eq_left hlt, Finset.sum_eq_single ⟨i.1, hlt⟩]
      · simp
      · intro j _ hj; exact ite_eq_right fun h ↦ hj (Fin.ext h.symm)
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right hlt]; refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  have hs2 : (∑ j : Fin (N - 1), if i.1 = j.1 + 1 then (1 : ℝ) else 0) =
      if 0 < i.1 then 1 else 0 := by
    by_cases hpos : 0 < i.1
    · rw [ite_eq_left hpos]
      calc (∑ j : Fin (N - 1), if i.1 = j.1 + 1 then (1 : ℝ) else 0)
          = if i.1 = (⟨i.1 - 1, by have := i.isLt; omega⟩ : Fin (N - 1)).1 + 1 then
              (1 : ℝ) else 0 := by
            refine Finset.sum_eq_single (⟨i.1 - 1, by have := i.isLt; omega⟩ : Fin (N - 1))
              ?_ ?_
            · intro j _ hj; exact ite_eq_right fun h ↦ hj (Fin.ext (by dsimp; omega))
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        _ = 1 := ite_eq_left (by dsimp; omega)
    · rw [ite_eq_right hpos]; refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  rw [hs1, hs2]

private lemma mtIncidenceMatrix_mul_transpose_off {N : ℕ} {i k : Fin N} (hik : i ≠ k) :
    (mtIncidenceMatrix N * (mtIncidenceMatrix N)ᵀ) i k =
      if i.1 + 1 = k.1 ∨ k.1 + 1 = i.1 then -1 else 0 := by
  rw [Matrix.mul_apply]
  have hne_val : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
  by_cases hadj1 : i.1 + 1 = k.1
  · rw [ite_eq_left (Or.inl hadj1)]
    refine Finset.sum_eq_single ⟨i.1, by have := k.isLt; omega⟩ ?_ ?_ |>.trans ?_
    · intro j _ hj; rw [Matrix.transpose_apply, mtIncidenceMatrix_apply, mtIncidenceMatrix_apply]
      have hj0 : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      by_cases hi1 : i.1 = j.1 + 1
      · have hj1 : k.1 ≠ j.1 := by omega
        have hk1 : k.1 ≠ j.1 + 1 := by omega
        simp [hi1, hj1, hk1]
      · simp [hj0, hi1]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [Matrix.transpose_apply, mtIncidenceMatrix_apply, mtIncidenceMatrix_apply]
      simp [hadj1, show k.1 ≠ i.1 from hne_val.symm]
  · by_cases hadj2 : k.1 + 1 = i.1
    · rw [ite_eq_left (Or.inr hadj2)]
      refine Finset.sum_eq_single ⟨k.1, by have := i.isLt; omega⟩ ?_ ?_ |>.trans ?_
      · intro j _ hj; rw [Matrix.transpose_apply, mtIncidenceMatrix_apply, mtIncidenceMatrix_apply]
        have hk0 : k.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        by_cases hk1 : k.1 = j.1 + 1
        · have hi0 : i.1 ≠ j.1 := by omega
          have hi1 : i.1 ≠ j.1 + 1 := by omega
          simp [hi0, hk1, hi1]
        · simp [hk0, hk1]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [Matrix.transpose_apply, mtIncidenceMatrix_apply, mtIncidenceMatrix_apply]
        simp [hadj2, hne_val]
    · rw [ite_eq_right (by rintro (h | h) <;> contradiction)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.transpose_apply, mtIncidenceMatrix_apply, mtIncidenceMatrix_apply]
      by_cases hi0 : i.1 = j.1 <;> by_cases hi1 : i.1 = j.1 + 1 <;>
        by_cases hk0 : k.1 = j.1 <;> by_cases hk1 : k.1 = j.1 + 1 <;>
        simp [hi0, hi1, hk0, hk1] <;> omega

private lemma dagSimpleGraph_mtSubEdges_degree {N : ℕ} (i : Fin N) :
    ((dagSimpleGraph (mtSubEdges N)).degree i : ℝ) =
      (if i.1 < N - 1 then (1 : ℝ) else 0) + (if 0 < i.1 then 1 else 0) := by
  have hnb : (dagSimpleGraph (mtSubEdges N)).neighborFinset i =
      (if h : i.1 < N - 1 then {⟨i.1 + 1, by omega⟩} else ∅) ∪
        (if h : 0 < i.1 then {⟨i.1 - 1, by have := i.isLt; omega⟩} else ∅) := by
    ext k
    rw [SimpleGraph.mem_neighborFinset, dagSimpleGraph_adj_iff mtSubEdges_acyclic,
      mem_mtSubEdges_iff, mem_mtSubEdges_iff, Finset.mem_union]
    constructor
    · rintro (h | h)
      · change i.1 + 1 = k.1 at h
        refine Or.inl ?_
        rw [dite_eq_left (by have := k.isLt; omega), Finset.mem_singleton]
        exact Fin.ext (by dsimp; omega)
      · change k.1 + 1 = i.1 at h
        refine Or.inr ?_
        rw [dite_eq_left (by omega), Finset.mem_singleton]
        exact Fin.ext (by dsimp; omega)
    · rintro (h | h)
      · split_ifs at h with hlt
        · rw [Finset.mem_singleton] at h; subst h; exact Or.inl rfl
        · simp at h
      · split_ifs at h with hpos
        · rw [Finset.mem_singleton] at h; subst h; exact Or.inr (by dsimp; omega)
        · simp at h
  have hdisj :
      Disjoint (if h : i.1 < N - 1 then ({⟨i.1 + 1, by omega⟩} : Finset (Fin N)) else ∅)
        (if h : 0 < i.1 then {⟨i.1 - 1, by have := i.isLt; omega⟩} else ∅) := by
    rw [Finset.disjoint_left]; intro k hk₁ hk₂
    split_ifs at hk₁ hk₂ with h1 h2 <;> simp_all [Fin.ext_iff]; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj,
    Nat.cast_add]
  congr 1 <;> split_ifs <;> simp

/-- `mtIncidenceMatrix N` is an injective Laplacian factor of `dagSimpleGraph (mtSubEdges N)`. -/
theorem isLaplacianFactor_mtIncidenceMatrix {N : ℕ} (hN : 2 ≤ N) :
    Matrix.IsLaplacianFactor (dagSimpleGraph (mtSubEdges N)) (mtIncidenceMatrix N) := by
  rw [Matrix.isLaplacianFactor_iff]; refine ⟨?_, ?_⟩
  · ext i k
    rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply]
    by_cases hik : i = k
    · subst hik; simp [mtIncidenceMatrix_mul_transpose_diag, dagSimpleGraph_mtSubEdges_degree]
    · simp only [hik, ↓reduceIte, zero_sub, mtIncidenceMatrix_mul_transpose_off hik,
        dagSimpleGraph_adj_iff mtSubEdges_acyclic, mem_mtSubEdges_iff]
      split_ifs <;> norm_num
  · intro w₁ w₂ h
    have hdiff : mtIncidenceMatrix N *ᵥ (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have hrow : ∀ k (hk : k < N - 1), (w₁ - w₂) ⟨k, hk⟩ = 0 := by
      intro k; induction k with
      | zero =>
        intro hk
        have hz := congrFun hdiff ⟨0, by omega⟩
        simp only [Matrix.mulVec, dotProduct, mtIncidenceMatrix_apply, Pi.zero_apply] at hz
        have hs : (∑ j : Fin (N - 1),
            (if (0 : ℕ) = j.1 then (1 : ℝ) else if (0 : ℕ) = j.1 + 1 then -1 else 0) *
              (w₁ - w₂) j) = (w₁ - w₂) ⟨0, hk⟩ := by
          refine Finset.sum_eq_single ⟨0, hk⟩ ?_ ?_ |>.trans (by simp)
          · intro j _ hj; simp [show (0 : ℕ) ≠ j.1 from fun he ↦ hj (Fin.ext he.symm)]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        rw [hs] at hz; exact hz
      | succ k ih =>
        intro hk
        have hz := congrFun hdiff ⟨k + 1, by omega⟩
        simp only [Matrix.mulVec, dotProduct, mtIncidenceMatrix_apply, Pi.zero_apply] at hz
        have hs : (∑ j : Fin (N - 1),
            (if k + 1 = j.1 then (1 : ℝ) else if k + 1 = j.1 + 1 then -1 else 0) *
              (w₁ - w₂) j) = (w₁ - w₂) ⟨k + 1, hk⟩ - (w₁ - w₂) ⟨k, by omega⟩ := by
          let s : Finset (Fin (N - 1)) := {⟨k, by omega⟩, ⟨k + 1, hk⟩}
          have hpair : (⟨k, by omega⟩ : Fin (N - 1)) ≠ ⟨k + 1, hk⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hsub : (∑ j : Fin (N - 1),
              (if k + 1 = j.1 then (1 : ℝ) else if k + 1 = j.1 + 1 then -1 else 0) *
                (w₁ - w₂) j) = ∑ j ∈ s,
              (if k + 1 = j.1 then (1 : ℝ) else if k + 1 = j.1 + 1 then -1 else 0) *
                (w₁ - w₂) j := by
            refine (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ ?_).symm
            have hne1 : k + 1 ≠ j.1 := fun he ↦
              hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext he.symm))))
            have hne2 : k ≠ j.1 := fun he ↦
              hj (Finset.mem_insert.mpr (Or.inl (Fin.ext he.symm)))
            simp [hne1, hne2]
          rw [hsub, Finset.sum_pair hpair]
          simp; ring
        rw [hs, ih (by omega), sub_zero] at hz; exact hz
    exact sub_eq_zero.mp (funext fun j ↦ hrow j.1 j.isLt)

theorem kronIdCLM_mtIncidenceMatrix_apply {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {N : ℕ} (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) (i : Fin N) :
    Matrix.kronIdCLM (mtIncidenceMatrix N) x i =
      (if h : i.1 < N - 1 then x ⟨i.1, h⟩ else 0) -
        (if h : 0 < i.1 then x ⟨i.1 - 1, by have := i.isLt; omega⟩ else 0) := by
  rw [Matrix.kronIdCLM_apply, Matrix.kronIdMap_apply]
  have hterm : ∀ j : Fin (N - 1),
      mtIncidenceMatrix N i j • x j =
        (if i.1 = j.1 then x j else 0) - (if i.1 = j.1 + 1 then x j else 0) := fun j ↦ by
    rw [mtIncidenceMatrix_apply]
    by_cases h1 : i.1 = j.1
    · have h2 : i.1 ≠ j.1 + 1 := by omega
      simp [h1]
    · by_cases h2 : i.1 = j.1 + 1 <;> simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hs1 : (∑ j : Fin (N - 1), if i.1 = j.1 then x j else 0) =
      if h : i.1 < N - 1 then x ⟨i.1, h⟩ else 0 := by
    split_ifs with hlt
    · calc (∑ j : Fin (N - 1), if i.1 = j.1 then x j else 0)
          = if i.1 = (⟨i.1, hlt⟩ : Fin (N - 1)).1 then x ⟨i.1, hlt⟩ else 0 := by
            refine Finset.sum_eq_single (⟨i.1, hlt⟩ : Fin (N - 1)) ?_ ?_
            · intro j _ hj; exact ite_eq_right fun h ↦ hj (Fin.ext h.symm)
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        _ = x ⟨i.1, hlt⟩ := ite_eq_left rfl
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  have hs2 : (∑ j : Fin (N - 1), if i.1 = j.1 + 1 then x j else 0) =
      if h : 0 < i.1 then x ⟨i.1 - 1, by have := i.isLt; omega⟩ else 0 := by
    split_ifs with hpos
    · calc (∑ j : Fin (N - 1), if i.1 = j.1 + 1 then x j else 0)
          = if i.1 = (⟨i.1 - 1, by have := i.isLt; omega⟩ : Fin (N - 1)).1 + 1 then
              x ⟨i.1 - 1, by have := i.isLt; omega⟩ else 0 := by
            refine Finset.sum_eq_single (⟨i.1 - 1, by have := i.isLt; omega⟩ : Fin (N - 1))
              ?_ ?_
            · intro j _ hj; exact ite_eq_right fun h ↦ hj (Fin.ext (by dsimp; omega))
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        _ = x ⟨i.1 - 1, by have := i.isLt; omega⟩ := ite_eq_left (by dsimp; omega)
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  rw [hs1, hs2]

theorem kronIdCLM_transpose_mtIncidenceMatrix_apply {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {N : ℕ} (z : PiLp 2 fun _ : Fin N ↦ X) (j : Fin (N - 1)) :
    Matrix.kronIdCLM (mtIncidenceMatrix N)ᵀ z j =
      z ⟨j.1, by have := j.isLt; omega⟩ - z ⟨j.1 + 1, by have := j.isLt; omega⟩ := by
  rw [Matrix.kronIdCLM_apply, Matrix.kronIdMap_apply]
  let s : Finset (Fin N) :=
    {⟨j.1, by have := j.isLt; omega⟩, ⟨j.1 + 1, by have := j.isLt; omega⟩}
  have hpair : (⟨j.1, by have := j.isLt; omega⟩ : Fin N) ≠
      ⟨j.1 + 1, by have := j.isLt; omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hsub : (∑ i : Fin N, (mtIncidenceMatrix N)ᵀ j i • z i) =
      ∑ i ∈ s, (mtIncidenceMatrix N)ᵀ j i • z i := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_).symm
    have h1 : i.1 ≠ j.1 := fun he ↦
      hi (Finset.mem_insert.mpr (Or.inl (Fin.ext he)))
    have h2 : i.1 ≠ j.1 + 1 := fun he ↦
      hi (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext he))))
    rw [Matrix.transpose_apply, mtIncidenceMatrix_apply, ite_eq_right h1, ite_eq_right h2,
      zero_smul]
  rw [hsub, Finset.sum_pair hpair, Matrix.transpose_apply, Matrix.transpose_apply,
    mtIncidenceMatrix_apply, mtIncidenceMatrix_apply]
  simp [sub_eq_add_neg]

end MalitskyTamGraph

section MalitskyTamOp

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Strong-recursion helper computing the Malitsky--Tam forward-substitution tuple `mtZ`. -/
noncomputable def mtZNat (N : ℕ) (A : Fin N → X → Set X) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) (k : ℕ) : X :=
  if hk : k < N then
    if hk0 : k = 0 then
      if hN1 : 0 < N - 1 then resolvent (A ⟨0, by omega⟩) γ (x ⟨0, hN1⟩) else 0
    else if hk_last : k + 1 < N then
      resolvent (A ⟨k, hk⟩) γ
        (mtZNat N A γ x (k - 1) + x ⟨k, by omega⟩ - x ⟨k - 1, by omega⟩)
    else
      if hN2 : 2 ≤ N then
        resolvent (A ⟨k, hk⟩) γ
          (mtZNat N A γ x 0 + mtZNat N A γ x (k - 1) - x ⟨k - 1, by omega⟩)
      else 0
  else 0
termination_by k

/-- Malitsky--Tam forward-substitution resolvent tuple `z(x) = (z_0, ..., z_{N-1})`. -/
noncomputable def mtZ {N : ℕ} (A : Fin N → X → Set X) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) : Fin N → X :=
  fun i ↦ mtZNat N A γ x i.1

theorem mtZ_apply_zero {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    mtZ A γ x ⟨0, by omega⟩ = resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩) := by
  rw [mtZ, mtZNat.eq_def]
  simp [show (0 : ℕ) < N by omega, show (0 : ℕ) < N - 1 by omega]

theorem mtZ_apply_mid {N : ℕ} (A : Fin N → X → Set X) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) {i : Fin N} (hi0 : 0 < i.1) (hi_last : i.1 + 1 < N) :
    mtZ A γ x i = resolvent (A i) γ (mtZ A γ x ⟨i.1 - 1, by omega⟩ +
      x ⟨i.1, by omega⟩ - x ⟨i.1 - 1, by omega⟩) := by
  rw [mtZ, mtZNat.eq_def]
  simp only [i.isLt, ↓reduceDIte, hi0.ne', hi_last, mtZ]

theorem mtZ_apply_last {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    mtZ A γ x ⟨N - 1, by omega⟩ = resolvent (A ⟨N - 1, by omega⟩) γ
      (mtZ A γ x ⟨0, by omega⟩ + mtZ A γ x ⟨N - 2, by omega⟩ - x ⟨N - 2, by omega⟩) := by
  rw [mtZ, mtZNat.eq_def]
  have h0 : N - 1 ≠ 0 := by omega
  have hnl : ¬ (N - 1 + 1 < N) := by omega
  simp only [show N - 1 < N by omega, ↓reduceDIte, h0, hnl, hN, mtZ]
  rfl

/-- Any vector `z : Fin N → X` satisfying the Malitsky--Tam forward-substitution equations
coincides with `mtZ A γ x`. -/
theorem eq_mtZ_of_forall {N : ℕ} (hN : 2 ≤ N) {A : Fin N → X → Set X} {γ : ℝ}
    {x : PiLp 2 fun _ : Fin (N - 1) ↦ X} {z : Fin N → X}
    (hz0 : z ⟨0, by omega⟩ = resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩))
    (hz_mid : ∀ i : Fin N, ∀ hi0 : 0 < i.1, ∀ hilt : i.1 + 1 < N,
      z i = resolvent (A i) γ (z ⟨i.1 - 1, by omega⟩ +
        x ⟨i.1, by omega⟩ - x ⟨i.1 - 1, by omega⟩))
    (hz_last : z ⟨N - 1, by omega⟩ = resolvent (A ⟨N - 1, by omega⟩) γ
      (z ⟨0, by omega⟩ + z ⟨N - 2, by omega⟩ - x ⟨N - 2, by omega⟩)) :
    z = mtZ A γ x := by
  have hnat : ∀ k (hk : k < N), z ⟨k, hk⟩ = mtZ A γ x ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hz0.trans (mtZ_apply_zero hN A γ x).symm
      · by_cases hlt : k + 1 < N
        · rw [hz_mid ⟨k, hk⟩ (Nat.pos_of_ne_zero hk0) hlt,
            mtZ_apply_mid A γ x (Nat.pos_of_ne_zero hk0) hlt,
            ih (k - 1) (by omega) (by omega)]
        · have heq : k = N - 1 := by omega
          subst heq
          rw [hz_last, mtZ_apply_last hN A γ x, ih 0 (by omega) (by omega),
            ih (N - 2) (by omega) (by omega)]
  ext i; exact hnat i.1 i.isLt

/-- Malitsky--Tam splitting operator `T_{θ,γ} x`. -/
noncomputable def mtOp {N : ℕ} (A : Fin N → X → Set X) (θ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) : PiLp 2 fun _ : Fin (N - 1) ↦ X :=
  WithLp.toLp 2 fun j : Fin (N - 1) ↦
    x j + θ • (mtZ A γ x ⟨j.1 + 1, by have := j.isLt; omega⟩ -
      mtZ A γ x ⟨j.1, by have := j.isLt; omega⟩)

theorem mtOp_def {N : ℕ} (A : Fin N → X → Set X) (θ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    mtOp A θ γ x = WithLp.toLp 2 fun j : Fin (N - 1) ↦
      x j + θ • (mtZ A γ x ⟨j.1 + 1, by have := j.isLt; omega⟩ -
        mtZ A γ x ⟨j.1, by have := j.isLt; omega⟩) := rfl

@[simp] theorem mtOp_apply {N : ℕ} (A : Fin N → X → Set X) (θ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) (j : Fin (N - 1)) :
    mtOp A θ γ x j = x j + θ • (mtZ A γ x ⟨j.1 + 1, by have := j.isLt; omega⟩ -
      mtZ A γ x ⟨j.1, by have := j.isLt; omega⟩) :=
  rfl

end MalitskyTamOp

section GraphDRCorrespondence

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Kronecker incidence-matrix representation `T_{θ,γ} x = x - θ (Zᵀ ⊗ Id) z_γ(x)`. -/
theorem mtOp_eq_sub_kronIdCLM {N : ℕ} (A : Fin N → X → Set X) (θ γ : ℝ)
    (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    mtOp A θ γ x = x - θ • Matrix.kronIdCLM (mtIncidenceMatrix N)ᵀ
      (WithLp.toLp 2 (mtZ A γ x)) := by
  ext j
  rw [mtOp_apply, PiLp.sub_apply, PiLp.smul_apply, kronIdCLM_transpose_mtIncidenceMatrix_apply]
  change x j + θ • (mtZ A γ x ⟨j.1 + 1, _⟩ - mtZ A γ x ⟨j.1, _⟩) =
    x j - θ • (mtZ A γ x ⟨j.1, _⟩ - mtZ A γ x ⟨j.1 + 1, _⟩)
  module

/-- For `N = 2`, the graph-DR resolvent tuple on `mtGraphDRSetting` equals `mtZ` without scaling.
-/
theorem graphDR_z_mtGraphDRSetting_eq_of_two (hN : 2 ≤ 2) (A : Fin 2 → X → Set X) (γ : ℝ)
    (x : PiLp 2 fun _ : Fin 1 ↦ X) :
    graphDR_z (mtGraphDRSetting hN) (mtIncidenceMatrix 2) A γ x = mtZ A γ x := by
  have hno0 : ∀ h : Fin 2, (h, (0 : Fin 2)) ∉ mtEdges 2 := by decide
  have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ mtEdges 2 := by decide
  have h11 : ((1 : Fin 2), (1 : Fin 2)) ∉ mtEdges 2 := by decide
  have hz0 : graphDR_z (mtGraphDRSetting hN) (mtIncidenceMatrix 2) A γ x 0 =
      mtZ A γ x 0 := by
    rw [graphDR_z_apply, mtGraphDRSetting_two_deg hN 0, mtGraphDRSetting_E]
    have hkx : Matrix.kronIdCLM (mtIncidenceMatrix 2) x 0 = x 0 := by
      rw [kronIdCLM_mtIncidenceMatrix_apply]; simp
    simp only [hno0, ↓reduceIte, Finset.sum_const_zero, smul_zero, zero_add, hkx, Nat.cast_one,
      div_one, one_smul]
    simpa [Fin.zero_eta] using (mtZ_apply_zero hN A γ x).symm
  refine eq_mtZ_of_forall hN ?_ (fun i hi hlt ↦ by omega) ?_
  · rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hz0]
    simpa [Fin.zero_eta] using mtZ_apply_zero hN A γ x
  · rw [show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl, graphDR_z_apply,
      mtGraphDRSetting_two_deg hN 1, mtGraphDRSetting_E]
    have hed : (∑ h : Fin 2, if (h, (1 : Fin 2)) ∈ mtEdges 2 then
        graphDR_z (mtGraphDRSetting hN) (mtIncidenceMatrix 2) A γ x h else 0) =
        graphDR_z (mtGraphDRSetting hN) (mtIncidenceMatrix 2) A γ x 0 := by
      rw [Fin.sum_univ_two]; simp [h01, h11]
    have hkx1 : Matrix.kronIdCLM (mtIncidenceMatrix 2) x 1 = -x 0 := by
      rw [kronIdCLM_mtIncidenceMatrix_apply]; simp
    have h0' : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    have h22_1 : (⟨2 - 2, by omega⟩ : Fin (2 - 1)) = 0 := rfl
    rw [hed, hkx1, h0', h22_1, hz0]
    congr 1
    · norm_num
    · simp only [Nat.cast_one, div_one]; module

/-- For `N = 2`, the graph-DR operator on `mtGraphDRSetting` equals `mtOp` without scaling. -/
theorem graphDR_op_mtGraphDRSetting_eq_of_two (hN : 2 ≤ 2) (A : Fin 2 → X → Set X) (θ γ : ℝ)
    (x : PiLp 2 fun _ : Fin 1 ↦ X) :
    graphDR_op (mtGraphDRSetting hN) (mtIncidenceMatrix 2) A θ γ x = mtOp A θ γ x := by
  rw [graphDR_op_def, graphDR_z_mtGraphDRSetting_eq_of_two hN, mtOp_eq_sub_kronIdCLM]

private lemma graphDR_z_mtGraphDRSetting_eq_of_three_le_lt {N : ℕ} (hN : 3 ≤ N)
    (A : Fin N → X → Set X) (γ : ℝ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    ∀ k (hk : k < N), k < N - 1 →
      graphDR_z (mtGraphDRSetting (by omega : 2 ≤ N)) (mtIncidenceMatrix N) A (2 * γ)
        ((2 : ℝ) • x) ⟨k, hk⟩ = mtZ A γ x ⟨k, hk⟩ := by
  let G := mtGraphDRSetting (by omega : 2 ≤ N)
  let Z := mtIncidenceMatrix N
  intro k; induction k with
  | zero =>
    intro hk _
    rw [graphDR_z_apply, mtGraphDRSetting_three_le_deg hN]
    have hno : ∀ h : Fin N, (h, ⟨0, hk⟩) ∉ G.E := fun h he ↦ by
      rw [mtGraphDRSetting_E, mem_mtEdges_iff (by omega)] at he
      rcases he with ⟨_, hl⟩ | hs
      · dsimp at hl; omega
      · dsimp at hs; omega
    have hsum0 : (∑ h : Fin N, if (h, (⟨0, hk⟩ : Fin N)) ∈ G.E then
        graphDR_z G Z A (2 * γ) ((2 : ℝ) • x) h else 0) = 0 :=
      Finset.sum_eq_zero fun h _ ↦ ite_eq_right (hno h)
    have hZx : Matrix.kronIdCLM Z ((2 : ℝ) • x) ⟨0, hk⟩ = (2 : ℝ) • x ⟨0, by omega⟩ := by
      rw [kronIdCLM_mtIncidenceMatrix_apply]; simp [show (0 : ℕ) < N - 1 by omega]
    rw [hsum0, smul_zero, zero_add, hZx, mtZ_apply_zero (by omega : 2 ≤ N)]
    simp only [Nat.cast_ofNat, mul_div_cancel_left₀ γ two_ne_zero, smul_smul]
    norm_num
  | succ k ihk =>
    intro hk hlt'
    rw [graphDR_z_apply, mtGraphDRSetting_three_le_deg hN,
      mtZ_apply_mid A γ x (i := ⟨k + 1, hk⟩) (by dsimp; omega) (by dsimp; omega)]
    have hed : (∑ h : Fin N, if (h, (⟨k + 1, hk⟩ : Fin N)) ∈ G.E then
        graphDR_z G Z A (2 * γ) ((2 : ℝ) • x) h else 0) =
        graphDR_z G Z A (2 * γ) ((2 : ℝ) • x) ⟨k, by omega⟩ := by
      refine Finset.sum_eq_single ⟨k, by omega⟩ ?_ ?_ |>.trans ?_
      · intro h _ hj; rw [ite_eq_right]; intro he
        rw [mtGraphDRSetting_E, mem_mtEdges_iff (by omega)] at he
        rcases he with ⟨_, hl⟩ | hs
        · dsimp at hl; omega
        · exact hj (Fin.ext (by dsimp at hs ⊢; omega))
      · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [ite_eq_left]; rw [mtGraphDRSetting_E, mem_mtEdges_iff (by omega)]; exact Or.inr rfl
    have hZx : Matrix.kronIdCLM Z ((2 : ℝ) • x) ⟨k + 1, hk⟩ =
        (2 : ℝ) • x ⟨k + 1, hlt'⟩ - (2 : ℝ) • x ⟨k, by omega⟩ := by
      rw [kronIdCLM_mtIncidenceMatrix_apply]; simp [hlt', show 0 < k + 1 by omega]
    rw [hed, hZx, ihk (by omega) (by omega)]
    simp only [Nat.cast_ofNat, mul_div_cancel_left₀ γ two_ne_zero]
    congr 1
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, one_smul, Nat.add_sub_cancel]
    module

/-- For `N ≥ 3`, evaluating `graphDR_z` on `mtGraphDRSetting` at stepsize `2 * γ` and vector
`2 • x` equals `mtZ A γ x`. -/
theorem graphDR_z_mtGraphDRSetting_eq_of_three_le {N : ℕ} (hN : 3 ≤ N) (A : Fin N → X → Set X)
    (γ : ℝ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    graphDR_z (mtGraphDRSetting (by omega : 2 ≤ N)) (mtIncidenceMatrix N) A (2 * γ)
        ((2 : ℝ) • x) = mtZ A γ x := by
  let G := mtGraphDRSetting (by omega : 2 ≤ N)
  let Z := mtIncidenceMatrix N
  refine eq_mtZ_of_forall (by omega : 2 ≤ N)
    ((graphDR_z_mtGraphDRSetting_eq_of_three_le_lt hN A γ x 0 (by omega) (by omega)).trans
      (mtZ_apply_zero (by omega : 2 ≤ N) A γ x))
    (fun i hi hilt ↦ by
      have hi_eq : (⟨i.1, i.isLt⟩ : Fin N) = i := Fin.eta i i.isLt
      have hmid := graphDR_z_mtGraphDRSetting_eq_of_three_le_lt hN A γ x i.1 i.isLt (by omega)
      have hprev := graphDR_z_mtGraphDRSetting_eq_of_three_le_lt hN A γ x (i.1 - 1) (by omega)
        (by omega)
      rw [hi_eq] at hmid
      rw [hmid, mtZ_apply_mid A γ x hi hilt, hprev]) ?_
  rw [graphDR_z_apply, mtGraphDRSetting_three_le_deg hN]
  have hed : (∑ h : Fin N, if (h, (⟨N - 1, by omega⟩ : Fin N)) ∈ G.E then
      graphDR_z G Z A (2 * γ) ((2 : ℝ) • x) h else 0) =
      graphDR_z G Z A (2 * γ) ((2 : ℝ) • x) ⟨0, by omega⟩ +
        graphDR_z G Z A (2 * γ) ((2 : ℝ) • x) ⟨N - 2, by omega⟩ := by
    let s : Finset (Fin N) := {⟨0, by omega⟩, ⟨N - 2, by omega⟩}
    have hpair : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsub : (∑ h : Fin N, if (h, (⟨N - 1, by omega⟩ : Fin N)) ∈ G.E then
        graphDR_z G Z A (2 * γ) ((2 : ℝ) • x) h else 0) =
        ∑ h ∈ s, if (h, (⟨N - 1, by omega⟩ : Fin N)) ∈ G.E then
          graphDR_z G Z A (2 * γ) ((2 : ℝ) • x) h else 0 := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun h _ hh ↦ ?_).symm
      rw [ite_eq_right]; intro he
      rw [mtGraphDRSetting_E, mem_mtEdges_iff (by omega)] at he
      rcases he with ⟨h0, _⟩ | hs
      · exact hh (Finset.mem_insert.mpr (Or.inl (Fin.ext h0)))
      · exact hh (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_singleton.mpr (Fin.ext (by dsimp at hs ⊢; omega)))))
    rw [hsub, Finset.sum_pair hpair]
    have h1 : (⟨0, by omega⟩, ⟨N - 1, by omega⟩) ∈ G.E := by
      rw [mtGraphDRSetting_E, mem_mtEdges_iff (by omega)]; exact Or.inl ⟨rfl, rfl⟩
    have h2 : (⟨N - 2, by omega⟩, ⟨N - 1, by omega⟩) ∈ G.E := by
      rw [mtGraphDRSetting_E, mem_mtEdges_iff (by omega)]; exact Or.inr (by dsimp; omega)
    simp [h1, h2]
  have hZx : Matrix.kronIdCLM Z ((2 : ℝ) • x) ⟨N - 1, by omega⟩ =
      -((2 : ℝ) • x ⟨N - 2, by omega⟩) := by
    rw [kronIdCLM_mtIncidenceMatrix_apply]
    have hp : 0 < N - 1 := by omega
    simp [hp, show (⟨N - 1 - 1, by omega⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ from
      Fin.ext (by dsimp; omega)]
  rw [hed, hZx, graphDR_z_mtGraphDRSetting_eq_of_three_le_lt hN A γ x 0 (by omega) (by omega),
    graphDR_z_mtGraphDRSetting_eq_of_three_le_lt hN A γ x (N - 2) (by omega) (by omega)]
  simp only [Nat.cast_ofNat, mul_div_cancel_left₀ γ two_ne_zero]
  congr 1; simp only [show (2 : ℝ) / 2 = 1 by norm_num, one_smul]; module

/-- For `N ≥ 3`, the graph-DR operator on `mtGraphDRSetting` at `(2 * θ, 2 * γ, 2 • x)` equals
`2 • mtOp A θ γ x`. -/
theorem graphDR_op_mtGraphDRSetting_eq_of_three_le {N : ℕ} (hN : 3 ≤ N) (A : Fin N → X → Set X)
    (θ γ : ℝ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    graphDR_op (mtGraphDRSetting (by omega : 2 ≤ N)) (mtIncidenceMatrix N) A (2 * θ) (2 * γ)
        ((2 : ℝ) • x) = (2 : ℝ) • mtOp A θ γ x := by
  rw [graphDR_op_def, graphDR_z_mtGraphDRSetting_eq_of_three_le hN, mtOp_eq_sub_kronIdCLM,
    smul_sub, smul_smul]

/-- For `θ ≠ 0`, `x` is a fixed point of `mtOp A θ γ` if and only if all components of `mtZ A γ x`
coincide. -/
theorem mem_fixedPoints_mtOp_iff_const {N : ℕ} (hN : 2 ≤ N) (A : Fin N → X → Set X)
    {θ : ℝ} (hθ : θ ≠ 0) (γ : ℝ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    x ∈ Function.fixedPoints (mtOp A θ γ) ↔ ∃ ζ : X, ∀ i : Fin N, mtZ A γ x i = ζ := by
  rw [Function.mem_fixedPoints_iff]; change mtOp A θ γ x = x ↔ _
  constructor
  · intro hx
    refine ⟨mtZ A γ x ⟨0, by omega⟩, fun i ↦ ?_⟩
    have hnat : ∀ k (hk : k < N), mtZ A γ x ⟨k, hk⟩ = mtZ A γ x ⟨0, by omega⟩ := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hj := congrArg (fun v : PiLp 2 fun _ : Fin (N - 1) ↦ X ↦ v ⟨k, by omega⟩) hx
        rw [mtOp_apply, add_eq_left, smul_eq_zero, or_iff_right hθ, sub_eq_zero] at hj
        exact hj.trans (ih (by omega))
    exact hnat i.1 i.isLt
  · rintro ⟨ζ, hζ⟩; ext j; simp [mtOp_apply, hζ]

/-- For `N ≥ 3`, `x ∈ Fix(mtOp A θ γ)` if and only if `(2 : ℝ) • x` is a fixed point of the
scaled `graphDR_op` operator. -/
theorem mem_fixedPoints_mtOp_iff_graphDR_of_three_le {N : ℕ} (hN : 3 ≤ N)
    (A : Fin N → X → Set X) (θ γ : ℝ) (x : PiLp 2 fun _ : Fin (N - 1) ↦ X) :
    x ∈ Function.fixedPoints (mtOp A θ γ) ↔
      (2 : ℝ) • x ∈ Function.fixedPoints
        (graphDR_op (mtGraphDRSetting (by omega : 2 ≤ N)) (mtIncidenceMatrix N) A
          (2 * θ) (2 * γ)) := by
  simp only [Function.mem_fixedPoints_iff, graphDR_op_mtGraphDRSetting_eq_of_three_le hN]
  exact ⟨fun h ↦ by rw [h], fun h ↦ smul_right_injective _ two_ne_zero h⟩

/-- When `∑ A_i` has a zero, `θ ≠ 0`, and `γ > 0`, `mtOp A θ γ` has at least one fixed point. -/
theorem nonempty_fixedPoints_mtOp [CompleteSpace X] {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {θ γ : ℝ} (hθ : θ ≠ 0) (hγ : 0 < γ)
    (hzer : (zeroSet (opSum Finset.univ A)).Nonempty) :
    (Function.fixedPoints (mtOp A θ γ)).Nonempty := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · let G := mtGraphDRSetting hN
    have hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') (mtIncidenceMatrix 2) :=
      isLaplacianFactor_mtIncidenceMatrix hN
    obtain ⟨x, hx⟩ := nonempty_fixedPoints_graphDR_op (G := G) hZ hA hθ hγ hzer
    refine ⟨x, ?_⟩
    simpa only [Function.mem_fixedPoints_iff, Function.IsFixedPt, G,
      graphDR_op_mtGraphDRSetting_eq_of_two] using hx
  · let G := mtGraphDRSetting (by omega : 2 ≤ N)
    have hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') (mtIncidenceMatrix N) :=
      isLaplacianFactor_mtIncidenceMatrix (by omega : 2 ≤ N)
    obtain ⟨y, hy⟩ := nonempty_fixedPoints_graphDR_op (G := G) hZ hA
      (mul_ne_zero two_ne_zero hθ) (mul_pos zero_lt_two hγ) hzer
    refine ⟨(2⁻¹ : ℝ) • y, (mem_fixedPoints_mtOp_iff_graphDR_of_three_le hN3 A θ γ _).mpr ?_⟩
    rw [smul_smul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul]
    exact hy

/-- For `N ≥ 2`, `θ ∈ (0, 1)`, and `γ > 0`, the Malitsky--Tam operator `mtOp A θ γ` is
`θ`-averaged. -/
theorem isAveraged_mtOp [CompleteSpace X] {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i))
    {θ γ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hγ : 0 < γ) :
    IsAveraged θ (mtOp A θ γ) := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · let G := mtGraphDRSetting hN
    have hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') (mtIncidenceMatrix 2) :=
      isLaplacianFactor_mtIncidenceMatrix hN
    have havg := isAveraged_graphDR_op (G := G) hZ hA ⟨hθ.1, hθ.2.trans one_lt_two⟩ hγ
    rw [show graphDR_op G (mtIncidenceMatrix 2) A θ γ = mtOp A θ γ from
      funext (graphDR_op_mtGraphDRSetting_eq_of_two hN A θ γ)] at havg
    exact IsAveraged.mono havg (by linarith [hθ.1]) hθ.2
  · let G := mtGraphDRSetting (by omega : 2 ≤ N)
    have hZ : Matrix.IsLaplacianFactor (dagSimpleGraph G.E') (mtIncidenceMatrix N) :=
      isLaplacianFactor_mtIncidenceMatrix (by omega : 2 ≤ N)
    have hθ2 : 2 * θ ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have havg := isAveraged_graphDR_op (G := G) hZ hA hθ2 (mul_pos zero_lt_two hγ)
    rw [isAveraged_iff_contraction] at havg ⊢
    refine ⟨hθ, fun u v ↦ ?_⟩
    have hineq := havg.2 ((2 : ℝ) • u) ((2 : ℝ) • v)
    rw [show (2 * θ) / 2 = θ by ring] at hineq
    dsimp only [G] at hineq
    rw [graphDR_op_mtGraphDRSetting_eq_of_three_le hN3,
      graphDR_op_mtGraphDRSetting_eq_of_three_le hN3] at hineq
    have h1 : (2 : ℝ) • mtOp A θ γ u - (2 : ℝ) • mtOp A θ γ v =
        (2 : ℝ) • (mtOp A θ γ u - mtOp A θ γ v) := (smul_sub _ _ _).symm
    have h2 : ((2 : ℝ) • u - (2 : ℝ) • mtOp A θ γ u) -
        ((2 : ℝ) • v - (2 : ℝ) • mtOp A θ γ v) =
        (2 : ℝ) • ((u - mtOp A θ γ u) - (v - mtOp A θ γ v)) := by module
    have h3 : (2 : ℝ) • u - (2 : ℝ) • v = (2 : ℝ) • (u - v) := (smul_sub _ _ _).symm
    rw [h1, h2, h3, norm_smul, norm_smul, norm_smul, Real.norm_ofNat, mul_pow, mul_pow, mul_pow]
      at hineq
    nlinarith

/-- Joint continuity of `(x, γ) ↦ mtZ A γ x` on `X^{N-1} × (0, ∞)`. -/
theorem continuousOn_mtZ [CompleteSpace X] {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i)) :
    ContinuousOn (fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦ mtZ A p.2 p.1)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  rcases eq_or_lt_of_le hN with rfl | hN3
  · exact (continuousOn_graphDR_z (mtGraphDRSetting hN) (mtIncidenceMatrix 2) hA).congr
      fun p _ ↦ (graphDR_z_mtGraphDRSetting_eq_of_two hN A p.2 p.1).symm
  · have hmap : Continuous (fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦
        ((2 : ℝ) • p.1, 2 * p.2)) :=
      (continuous_const_smul (2 : ℝ) |>.comp continuous_fst).prodMk
        (continuous_const.mul continuous_snd)
    refine ((continuousOn_graphDR_z (mtGraphDRSetting hN) (mtIncidenceMatrix N) hA).comp
      hmap.continuousOn fun (p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ)
        (hp : p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) ↦
        ⟨Set.mem_univ _, mul_pos zero_lt_two hp.2⟩).congr
      fun p _ ↦ ?_
    exact (graphDR_z_mtGraphDRSetting_eq_of_three_le hN3 A p.2 p.1).symm

/-- Joint continuity of `(x, γ) ↦ mtOp A θ γ x` on `X^{N-1} × (0, ∞)`. -/
theorem isJointlyContinuousOn_mtOp [CompleteSpace X] {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → X → Set X} (hA : ∀ i, IsMaximalMonotone (A i)) (θ : ℝ) :
    IsJointlyContinuousOn (Set.Ioi (0 : ℝ)) (mtOp A θ) := by
  rw [isJointlyContinuousOn_iff]
  have hz := continuousOn_mtZ hN hA
  have hZ : ContinuousOn (fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦
      Matrix.kronIdCLM (mtIncidenceMatrix N)ᵀ (WithLp.toLp 2 (mtZ A p.2 p.1)))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    ((Matrix.kronIdCLM (mtIncidenceMatrix N)ᵀ).continuous.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ X)).symm.continuous).comp_continuousOn hz
  rw [show (fun p : (PiLp 2 fun _ : Fin (N - 1) ↦ X) × ℝ ↦ mtOp A θ p.2 p.1) =
      fun p ↦ p.1 - θ • Matrix.kronIdCLM (mtIncidenceMatrix N)ᵀ (WithLp.toLp 2 (mtZ A p.2 p.1))
      from funext fun p ↦ mtOp_eq_sub_kronIdCLM A θ p.2 p.1]
  exact continuous_fst.continuousOn.sub
    ((continuousOn_const : ContinuousOn (fun _ ↦ θ) _).smul hZ)

end GraphDRCorrespondence

end Papers.arxiv_2507_07428
