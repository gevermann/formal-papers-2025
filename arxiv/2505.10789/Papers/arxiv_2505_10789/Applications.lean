module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich, Songyu
   Liu, "Bandwidth vs BFS Width in Matrix Reordering, Graph Reconstruction, and Graph Drawing",
   arXiv:2505.10789, https://arxiv.org/abs/2505.10789. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2505_10789.LowerBoundMin
public import Papers.arxiv_2505_10789.Preliminaries
public import Papers.arxiv_2505_10789.UpperBound

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Order.Interval.Finset.Fin

/-!
# Section 5: Applications (Matrix Reordering, Graph Reconstruction, and Arc Diagrams)

This module formalizes all three application subsections of Section 5 of `arXiv:2505.10789`
(`main.tex:817-930`), together with concrete non-degenerate joint non-vacuity witnesses:

## 5.1 Numerical Linear Algebra (`main.tex:820-865`)
* `matrixBandwidth`, `nonzeroGraph`, `matrixBandwidth_permMatrix_conj`: exact equality between
  the bandwidth of $PAP^T$ and the layout bandwidth of the graph of nonzeros of $A$.
* `cuthillMcKee_bandwidth_bounds` (`thm:cm-bfsw`, `main.tex:831-841`): every Cuthill–McKee or
  reverse Cuthill–McKee ordering (forward or reverse BFS-layering layout) rooted at `v` satisfies
  $\mathbf{bfsw}(G, v) \le \mathbf{bw}(PAP^T) \le 2\mathbf{bfsw}(G, v) - 1$.
* `cuthillMcKee_bandwidth_polylog` (`thm:cut1`, `main.tex:845-848`): if $A$ can be reordered to
  bandwidth at most $k \ge 1$, then CM and RCM achieve bandwidth $O(\log^{k-1} n)$.
* `exists_matrix_bounded_bandwidth_cuthillMcKee_polylog` (`thm:cut2`, `main.tex:857-860`): for
  every $k$, there exist arbitrarily large symmetric matrices of bounded bandwidth on which every
  CM and RCM ordering from every starting vertex produces bandwidth $\Omega(\log^k n)$.

## 5.2 Graph Reconstruction (`main.tex:866-907`)
* `graphDistOracle`, `reconstructPhase1Queries`, `reconstructCandidatePairs`,
  `reconstructQueries`, `reconstructGraphFromOracle` (Algorithm 1, `main.tex:871-885`).
* `reconstructGraphFromOracle_congr`: oracle-locality confirming Algorithm 1 depends only on the
  queried pairs in `reconstructQueries`.
* `reconstructGraphFromOracle_eq_self` and `reconstructQueries_card_le` (`thm:reconstruct`,
  `main.tex:890-898`): exact deterministic reconstruction using at most
  $(n - 1) + (n - 1)(3\mathbf{bfsw}(G) - 1)/2 \le 2 n \mathbf{bfsw}(G)$ distance queries.
* `reconstructQueries_card_le_of_bandwidth_le` (Corollary, `main.tex:900-906`): deterministic
  $\tilde{O}(n) = O(n \log^{b - 1} n)$ query reconstruction for graphs of bandwidth at most $b$.

## 5.3 Graph Drawing — Arc Diagrams (`main.tex:908-929`)
* `arcDiagramHeight`, `HasArcDiagramOfHeightLe`.
* `arcDiagramHeight_bfsLayering_polylog` (Theorem, `main.tex:927-929`): if an $n$-vertex
  connected graph admits an arc diagram of height at most $h$, then any BFS-layering arc diagram
  has height $O(\log^{\lfloor 2h \rfloor - 1} n)$.
-/

public section

namespace Papers.arxiv_2505_10789

open SimpleGraph Matrix

section NumericalLinearAlgebra

/-- The bandwidth of an `n × n` matrix `A` is the maximum of `|i - j|` over all nonzero entries
`A i j ≠ 0` (`main.tex:125-128`). -/
noncomputable def matrixBandwidth {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin n ↦
    @ite _ (A p.1 p.2 ≠ 0) (Classical.propDecidable _)
      (Int.natAbs ((p.1.val : ℤ) - (p.2.val : ℤ))) 0

/-- Characterization of upper bounds on `matrixBandwidth A`. -/
theorem matrixBandwidth_le_iff {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} {k : ℕ} :
    matrixBandwidth A ≤ k ↔
      ∀ i j : Fin n, A i j ≠ 0 → Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k := by
  classical
  simp only [matrixBandwidth, Finset.sup_le_iff, Finset.mem_univ, true_implies, Prod.forall]
  constructor
  · intro h i j hij
    have h1 := h i j
    simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte] at h1
    exact h1
  · intro h i j
    split_ifs with hij
    · exact h i j hij
    · exact Nat.zero_le _

/-- The graph of off-diagonal nonzeros of a symmetric matrix `A` (`main.tex:824`). -/
def nonzeroGraph {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (hA : A.IsSymm) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ A i j ≠ 0
  symm := ⟨fun _ _ ⟨hne, hnz⟩ ↦ ⟨hne.symm, by rw [← hA.apply]; exact hnz⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Entrywise formula for permutation conjugation `P * A * Pᵀ` where `P = σ.permMatrix R`. -/
theorem permMatrix_mul_mul_transpose_apply {n : ℕ} {R : Type*} [Semiring R]
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (σ.permMatrix R * A * (σ.permMatrix R)ᵀ) i j = A (σ i) (σ j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  have hinner : ∀ l : Fin n,
      (∑ k : Fin n, (if σ i = k then (1 : R) else 0) * A k l) = A (σ i) l := by
    intro l
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro k _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro l _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Matrix-to-graph bandwidth correspondence (`main.tex:824`)**: For any symmetric matrix `A`
and vertex layout `π : Equiv.Perm (Fin n)`, setting `P = π⁻¹.permMatrix R` yields
`matrixBandwidth (P * A * Pᵀ) = layoutBandwidth (nonzeroGraph A hA) π`. -/
theorem matrixBandwidth_permMatrix_conj {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : A.IsSymm) (π : Equiv.Perm (Fin n)) :
    matrixBandwidth (π⁻¹.permMatrix R * A * (π⁻¹.permMatrix R)ᵀ) =
      layoutBandwidth (nonzeroGraph A hA) π := by
  apply le_antisymm
  · rw [matrixBandwidth_le_iff]
    intro i j hij
    rw [permMatrix_mul_mul_transpose_apply] at hij
    by_cases heq : i = j
    · subst heq; simp
    · have hadj : (nonzeroGraph A hA).Adj (π⁻¹ i) (π⁻¹ j) :=
        ⟨fun h ↦ heq (π⁻¹.injective h), hij⟩
      have hle := natAbs_sub_le_layoutBandwidth π hadj
      simpa using hle
  · rw [layoutBandwidth_le_iff]
    intro u v hadj
    have hnz : (π⁻¹.permMatrix R * A * (π⁻¹.permMatrix R)ᵀ) (π u) (π v) ≠ 0 := by
      rw [permMatrix_mul_mul_transpose_apply]
      simpa using hadj.2
    exact matrixBandwidth_le_iff.mp le_rfl (π u) (π v) hnz

/-- The minimum reordered bandwidth of a symmetric matrix `A` equals
`bandwidth (nonzeroGraph A hA)`. -/
theorem bandwidth_nonzeroGraph_le_iff {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : A.IsSymm) {k : ℕ} :
    bandwidth (nonzeroGraph A hA) ≤ k ↔
      ∃ σ : Equiv.Perm (Fin n), matrixBandwidth (σ.permMatrix R * A * (σ.permMatrix R)ᵀ) ≤ k := by
  rw [bandwidth_le_iff, hasBandwidthLe_iff_exists_layoutBandwidth_le]
  constructor
  · rintro ⟨π, hπ⟩
    let π' : Equiv.Perm (Fin n) := π.trans (finCongr (Fintype.card_fin n))
    have hπ'_eq : layoutBandwidth (nonzeroGraph A hA) π' =
        layoutBandwidth (nonzeroGraph A hA) π := by
      apply le_antisymm
      · rw [layoutBandwidth_le_iff]
        intro u v hadj
        simpa [π'] using natAbs_sub_le_layoutBandwidth π hadj
      · rw [layoutBandwidth_le_iff]
        intro u v hadj
        simpa [π'] using natAbs_sub_le_layoutBandwidth π' hadj
    exact ⟨π'⁻¹, by rw [matrixBandwidth_permMatrix_conj A hA π', hπ'_eq]; exact hπ⟩
  · rintro ⟨σ, hσ⟩
    have hle : layoutBandwidth (nonzeroGraph A hA) σ⁻¹ ≤ k := by
      have hconj := matrixBandwidth_permMatrix_conj (R := R) A hA σ⁻¹
      rw [inv_inv] at hconj
      exact hconj ▸ hσ
    refine ⟨σ⁻¹.trans (finCongr (Fintype.card_fin n).symm), ?_⟩
    rw [layoutBandwidth_le_iff]
    intro u v hadj
    simpa using (natAbs_sub_le_layoutBandwidth σ⁻¹ hadj).trans hle

/-- **Lower bound half of Theorem `thm:cm-bfsw` (`main.tex:838-840`)**: On a connected graph on
`n ≥ 2` vertices, every forward BFS-layering layout from root `v` has bandwidth at least
`bfsWidthFrom G v`. -/
theorem bfsWidthFrom_le_layoutBandwidth_of_bfsLayering {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V)
    {n : ℕ} (π : V ≃ Fin n) (hπ : IsBfsLayeringLayout G v π) :
    bfsWidthFrom G v ≤ layoutBandwidth G π := by
  classical
  obtain ⟨i, hi_pos, hi_eq⟩ := exists_pos_ncard_bfsLayer_eq_bfsWidthFrom hG hcard v
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hw_pos : 1 ≤ bfsWidthFrom G v := one_le_bfsWidthFrom G v
  let LiF : Finset V := (Set.toFinite (bfsLayer G v (k + 1))).toFinset
  have hLi_ne : LiF.Nonempty := by
    rw [← Finset.card_pos]
    have hc : LiF.card = (bfsLayer G v (k + 1)).ncard :=
      (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
    omega
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image LiF (fun w ↦ (π w).val) hLi_ne
  have hu_ed : G.edist v u = (k : ℕ∞) + 1 := by
    have h1 := mem_bfsLayer_iff.mp ((Set.Finite.mem_toFinset _).mp hu_mem)
    simpa using h1
  obtain ⟨p, hp_adj, hp_ed⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hu_ed
  have hmaps : Set.MapsTo (fun w : V ↦ π w) (bfsLayer G v (k + 1))
      (Finset.Ioc (π p) (π u) : Set (Fin n)) := by
    intro w hw
    have hw_ed : G.edist v w = (k : ℕ∞) + 1 := by simpa using mem_bfsLayer_iff.mp hw
    have hlt_ed : G.edist v p < G.edist v w := by
      rw [hp_ed, hw_ed]
      exact_mod_cast Nat.lt_succ_self k
    have hlt_π : π p < π w := hπ.lt_of_edist_lt hlt_ed
    have hle_π : π w ≤ π u := hu_max w ((Set.Finite.mem_toFinset _).mpr hw)
    simp only [Finset.mem_coe, Finset.mem_Ioc]
    exact ⟨hlt_π, hle_π⟩
  have hcard_le : (bfsLayer G v (k + 1)).ncard ≤ (Finset.Ioc (π p) (π u)).card := by
    have h1 := Set.ncard_le_ncard_of_injOn _ hmaps π.injective.injOn (Set.toFinite _)
    rwa [Set.ncard_coe_finset] at h1
  have hpu_lt : (π p).val < (π u).val := by
    have hlt_ed : G.edist v p < G.edist v u := by
      rw [hp_ed, hu_ed]; exact_mod_cast Nat.lt_succ_self k
    exact hπ.lt_of_edist_lt hlt_ed
  have hbw_step := natAbs_sub_le_layoutBandwidth π hp_adj
  rw [Fin.card_Ioc] at hcard_le
  omega

/-- Lower bound for reverse BFS-layering layouts (reverse Cuthill–McKee). -/
theorem bfsWidthFrom_le_layoutBandwidth_of_revBfsLayering {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V)
    {n : ℕ} (π : V ≃ Fin n) (hπ : IsReverseBfsLayeringLayout G v π) :
    bfsWidthFrom G v ≤ layoutBandwidth G π := by
  rw [← layoutBandwidth_rev G π]
  exact bfsWidthFrom_le_layoutBandwidth_of_bfsLayering hG hcard v (π.trans Fin.revPerm) hπ.rev

/-- **Theorem `thm:cm-bfsw` (`main.tex:831-841`)**: Let `G = nonzeroGraph A hA` be the connected
graph of nonzeros of an `n × n` symmetric matrix `A` (`2 ≤ n`), and let `v` be any starting
vertex. Then any Cuthill–McKee (`IsBfsLayeringLayout`) or reverse Cuthill–McKee
(`IsReverseBfsLayeringLayout`) permutation `π` produces a reordered matrix `P * A * Pᵀ`
(where `P = π⁻¹.permMatrix R`) whose bandwidth satisfies
`bfsWidthFrom G v ≤ matrixBandwidth (P * A * Pᵀ) ≤ 2 * bfsWidthFrom G v - 1`. -/
theorem cuthillMcKee_bandwidth_bounds {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : A.IsSymm) (hn : 2 ≤ n)
    (hG : (nonzeroGraph A hA).Connected) (v : Fin n) (π : Equiv.Perm (Fin n))
    (hπ : IsBfsLayeringLayout (nonzeroGraph A hA) v π ∨
      IsReverseBfsLayeringLayout (nonzeroGraph A hA) v π) :
    bfsWidthFrom (nonzeroGraph A hA) v ≤
        matrixBandwidth (π⁻¹.permMatrix R * A * (π⁻¹.permMatrix R)ᵀ) ∧
      matrixBandwidth (π⁻¹.permMatrix R * A * (π⁻¹.permMatrix R)ᵀ) ≤
        2 * bfsWidthFrom (nonzeroGraph A hA) v - 1 := by
  rw [matrixBandwidth_permMatrix_conj A hA π]
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  rcases hπ with hfwd | hrev
  · exact ⟨bfsWidthFrom_le_layoutBandwidth_of_bfsLayering hG hcard v π hfwd,
      layoutBandwidth_le_two_mul_bfsWidthFrom_sub_one hG v hfwd⟩
  · exact ⟨bfsWidthFrom_le_layoutBandwidth_of_revBfsLayering hG hcard v π hrev,
      layoutBandwidth_le_two_mul_bfsWidthFrom_sub_one_of_rev hG v hrev⟩

/-- **Theorem `thm:cut1` (`main.tex:845-848`)**: For every constant `k ≥ 1`, there exists `C > 0`
such that for every `n ≥ 2` and every `n × n` symmetric matrix `A` (with connected nonzero graph)
that can be reordered to bandwidth at most `k`, every Cuthill–McKee and reverse Cuthill–McKee
reordering `P * A * Pᵀ` from any starting vertex `v` has bandwidth at most
`C * (Real.log n) ^ (k - 1)`. -/
theorem cuthillMcKee_bandwidth_polylog (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin n) R) (hA : A.IsSymm),
        2 ≤ n → (nonzeroGraph A hA).Connected →
        (∃ σ : Equiv.Perm (Fin n),
          matrixBandwidth (σ.permMatrix R * A * (σ.permMatrix R)ᵀ) ≤ k) →
        ∀ (v : Fin n) (π : Equiv.Perm (Fin n)),
          (IsBfsLayeringLayout (nonzeroGraph A hA) v π ∨
            IsReverseBfsLayeringLayout (nonzeroGraph A hA) v π) →
          (matrixBandwidth (π⁻¹.permMatrix R * A * (π⁻¹.permMatrix R)ᵀ) : ℝ) ≤
            C * (Real.log (n : ℝ)) ^ (k - 1) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := bfsWidth_le_polylog_real k hk
  refine ⟨2 * C0, by positivity, fun {n} {R} _ A hA hn hconn hopt v π hπ ↦ ?_⟩
  have hbw : bandwidth (nonzeroGraph A hA) ≤ k :=
    (bandwidth_nonzeroGraph_le_iff A hA).mpr hopt
  have hcm := (cuthillMcKee_bandwidth_bounds A hA hn hconn v π hπ).2
  have hle_bfsw : matrixBandwidth (π⁻¹.permMatrix R * A * (π⁻¹.permMatrix R)ᵀ) ≤
      2 * bfsWidth (nonzeroGraph A hA) := by
    have h1 := bfsWidthFrom_le_bfsWidth (nonzeroGraph A hA) v
    omega
  have hup := hC0 (nonzeroGraph A hA) (by simpa using hn) hbw
  simp only [Fintype.card_fin] at hup
  calc (matrixBandwidth (π⁻¹.permMatrix R * A * (π⁻¹.permMatrix R)ᵀ) : ℝ)
      ≤ (2 * bfsWidth (nonzeroGraph A hA) : ℕ) := by exact_mod_cast hle_bfsw
    _ = 2 * (bfsWidth (nonzeroGraph A hA) : ℝ) := by push_cast; ring
    _ ≤ 2 * (C0 * (Real.log (n : ℝ)) ^ (k - 1)) := by linarith
    _ = (2 * C0) * (Real.log (n : ℝ)) ^ (k - 1) := by ring

/-- **Theorem `thm:cut2` (`main.tex:857-860`)**: For every `k : ℕ`, there exist constants `B : ℕ`
and `c > 0` such that for arbitrarily large `n`, there exists an `n × n` symmetric real matrix `A`
(with connected nonzero graph) that can be reordered to bandwidth at most `B`, yet every
Cuthill–McKee and reverse Cuthill–McKee ordering from every starting vertex `v` yields
`c * (Real.log n) ^ k ≤ matrixBandwidth (P * A * Pᵀ)`. -/
theorem exists_matrix_bounded_bandwidth_cuthillMcKee_polylog (k : ℕ) :
    ∃ (B : ℕ) (c : ℝ), 0 < c ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm),
        (nonzeroGraph A hA).Connected ∧
        (∃ σ : Equiv.Perm (Fin n),
          matrixBandwidth (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ) ≤ B) ∧
        ∀ (v : Fin n) (π : Equiv.Perm (Fin n)),
          (IsBfsLayeringLayout (nonzeroGraph A hA) v π ∨
            IsReverseBfsLayeringLayout (nonzeroGraph A hA) v π) →
          c * (Real.log (n : ℝ)) ^ k ≤
            (matrixBandwidth (π⁻¹.permMatrix ℝ * A * (π⁻¹.permMatrix ℝ)ᵀ) : ℝ) := by
  classical
  obtain ⟨B, c, hc_pos, htree⟩ := exists_tree_bounded_bandwidth_polylog_minBfsWidth k
  refine ⟨B, c, hc_pos, fun N ↦ ?_⟩
  obtain ⟨n, hn_ge, T, hT_tree, hT_bw, hT_min⟩ := htree (max N 2)
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn_ge
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ if T.Adj i j then 1 else 0
  have hA_symm : A.IsSymm := by
    ext i j
    change A j i = A i j
    dsimp only [A]
    by_cases h : T.Adj j i
    · simp only [h, h.symm, ↓reduceIte]
    · have h' : ¬ T.Adj i j := fun h1 ↦ h h1.symm
      simp only [h, h', ↓reduceIte]
  have hnz_eq : nonzeroGraph A hA_symm = T := by
    ext i j
    simp only [nonzeroGraph, A]
    constructor
    · rintro ⟨_, hnz⟩
      by_contra hna
      simp [hna] at hnz
    · intro hadj
      exact ⟨hadj.ne, by simp [hadj]⟩
  have hconn : (nonzeroGraph A hA_symm).Connected := hnz_eq ▸ hT_tree.1
  have hopt : ∃ σ : Equiv.Perm (Fin n),
      matrixBandwidth (σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ) ≤ B :=
    (bandwidth_nonzeroGraph_le_iff A hA_symm).mp (hnz_eq ▸ hT_bw)
  refine ⟨n, hnN, A, hA_symm, hconn, hopt, fun v π hπ ↦ ?_⟩
  have hcm := (cuthillMcKee_bandwidth_bounds A hA_symm hn2 hconn v π hπ).1
  have hmin_le : minBfsWidth T ≤ bfsWidthFrom (nonzeroGraph A hA_symm) v := by
    rw [hnz_eq]; exact minBfsWidth_le_bfsWidthFrom T v
  have hle_nat : minBfsWidth T ≤
      matrixBandwidth (π⁻¹.permMatrix ℝ * A * (π⁻¹.permMatrix ℝ)ᵀ) :=
    hmin_le.trans hcm
  exact hT_min.trans (by exact_mod_cast hle_nat)

end NumericalLinearAlgebra

section GraphReconstruction

variable {V : Type*}

/-- The distance oracle of a graph `G`, queried on unordered vertex pairs `s(a, b) : Sym2 V`
(`main.tex:871-885`). -/
noncomputable def graphDistOracle (G : SimpleGraph V) : Sym2 V → ℕ :=
  Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩

/-- Evaluating `graphDistOracle G` on `s(a, b)` returns `G.dist a b`. -/
@[simp]
theorem graphDistOracle_mk (G : SimpleGraph V) (a b : V) :
    graphDistOracle G s(a, b) = G.dist a b := by
  simp [graphDistOracle]

/-- Phase 1 of Algorithm 1 (`main.tex:876-878`): distance queries from the chosen root `v` to
every other vertex `u ∈ V \ {v}`. -/
def reconstructPhase1Queries (V : Type*) [Fintype V] [DecidableEq V] (v : V) :
    Finset (Sym2 V) :=
  (Finset.univ.erase v).image (fun u ↦ s(v, u))

/-- Phase 2 candidate edge set $\hat{E}$ of Algorithm 1 (`main.tex:879-882`): all unordered pairs
`{a, b} ⊆ V \ {v}` whose distances from `v` differ by at most `1`. -/
def reconstructCandidatePairs [Fintype V] [DecidableEq V] (d : Sym2 V → ℕ) (v : V) :
    Finset (Sym2 V) :=
  ((Finset.univ.erase v).offDiag.filter fun p ↦
    Int.natAbs ((d s(v, p.1) : ℤ) - (d s(v, p.2) : ℤ)) ≤ 1).image (fun p ↦ s(p.1, p.2))

/-- The complete set of unordered pairs queried by Algorithm 1 (`main.tex:876-882`). -/
def reconstructQueries [Fintype V] [DecidableEq V] (d : Sym2 V → ℕ) (v : V) :
    Finset (Sym2 V) :=
  reconstructPhase1Queries V v ∪ reconstructCandidatePairs d v

/-- The graph reconstructed by Algorithm 1 from distance oracle `d` and starting vertex `v`
(`main.tex:883`): two distinct vertices are adjacent iff their pair was queried and has oracle
distance `1`. -/
def reconstructGraphFromOracle [Fintype V] [DecidableEq V] (d : Sym2 V → ℕ) (v : V) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ s(x, y) ∈ reconstructQueries d v ∧ d s(x, y) = 1
  symm := ⟨fun _ _ ⟨hne, hq, hd⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

/-- **Oracle locality of Algorithm 1**: If two distance oracles `d₁` and `d₂` agree on every pair
queried by Algorithm 1 on `d₁`, then Algorithm 1 makes the exact same queries and outputs the exact
same graph on `d₂`. -/
theorem reconstructGraphFromOracle_congr [Fintype V] [DecidableEq V]
    {d₁ d₂ : Sym2 V → ℕ} (v : V)
    (hagree : ∀ q ∈ reconstructQueries d₁ v, d₁ q = d₂ q) :
    reconstructQueries d₁ v = reconstructQueries d₂ v ∧
      reconstructGraphFromOracle d₁ v = reconstructGraphFromOracle d₂ v := by
  have hphase1 : ∀ u ∈ Finset.univ.erase v, d₁ s(v, u) = d₂ s(v, u) := fun u hu ↦
    hagree s(v, u) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
  have hcand : reconstructCandidatePairs d₁ v = reconstructCandidatePairs d₂ v := by
    simp only [reconstructCandidatePairs]
    congr 1
    refine Finset.filter_congr fun p hp ↦ ?_
    have hp1 : p.1 ∈ Finset.univ.erase v := (Finset.mem_offDiag.mp hp).1
    have hp2 : p.2 ∈ Finset.univ.erase v := (Finset.mem_offDiag.mp hp).2.1
    rw [hphase1 p.1 hp1, hphase1 p.2 hp2]
  have hq : reconstructQueries d₁ v = reconstructQueries d₂ v := by
    simp only [reconstructQueries, hcand]
  refine ⟨hq, ?_⟩
  ext x y
  simp only [reconstructGraphFromOracle]
  constructor
  · rintro ⟨hne, hmem, hd1⟩
    exact ⟨hne, hq ▸ hmem, hagree _ hmem ▸ hd1⟩
  · rintro ⟨hne, hmem, hd2⟩
    have hmem1 : s(x, y) ∈ reconstructQueries d₁ v := hq.symm ▸ hmem
    exact ⟨hne, hmem1, (hagree _ hmem1).trans hd2⟩

/-- **Correctness of Algorithm 1 (`main.tex:887-893`)**: On any finite connected graph `G` and any
starting vertex `v`, Algorithm 1 reconstructs `G` exactly. -/
theorem reconstructGraphFromOracle_eq_self [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    reconstructGraphFromOracle (graphDistOracle G) v = G := by
  ext x y
  simp only [reconstructGraphFromOracle, graphDistOracle_mk]
  constructor
  · rintro ⟨_, _, hd1⟩
    have hne_top : G.edist x y ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hG x y)
    have hed1 : G.edist x y = 1 := by
      rw [← ENat.natCast_toNat hne_top]; change (G.dist x y : ℕ∞) = 1; rw [hd1]; rfl
    exact edist_eq_one_iff_adj.mp hed1
  · intro hadj
    have hd1 : G.dist x y = 1 := by
      rw [SimpleGraph.dist, edist_eq_one_iff_adj.mpr hadj]; rfl
    refine ⟨hadj.ne, ?_, hd1⟩
    by_cases hxv : x = v
    · subst hxv
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨y, Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ _⟩, rfl⟩)
    · by_cases hyv : y = v
      · subst hyv
        refine Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨x, Finset.mem_erase.mpr ⟨hadj.ne, Finset.mem_univ _⟩, Sym2.eq_swap⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), ?_, rfl⟩)
        rw [Finset.mem_filter, Finset.mem_offDiag]
        refine ⟨⟨Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩,
          Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ _⟩, hadj.ne⟩, ?_⟩
        simp only [graphDistOracle_mk]
        have hc_x : G.edist v x = G.edist x v := G.edist_comm
        have hc_y : G.edist v y = G.edist y v := G.edist_comm
        have h1 : G.edist v x ≤ G.edist v y + 1 := by
          rw [hc_x, hc_y]
          exact hadj.edist_le_edist_add_one v
        have h2 : G.edist v y ≤ G.edist v x + 1 := by
          rw [hc_y, hc_x]
          exact hadj.symm.edist_le_edist_add_one v
        have hne_x : G.edist v x ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hG v x)
        have hne_y : G.edist v y ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hG v y)
        rw [← ENat.natCast_toNat hne_x, ← ENat.natCast_toNat hne_y] at h1 h2
        have h1' : G.dist v x ≤ G.dist v y + 1 :=
          Nat.cast_le.mp (by simpa [SimpleGraph.dist] using h1)
        have h2' : G.dist v y ≤ G.dist v x + 1 :=
          Nat.cast_le.mp (by simpa [SimpleGraph.dist] using h2)
        omega

/-- **Theorem `thm:reconstruct` (`main.tex:890-898`)**: On any `n`-vertex connected graph `G` and
any root `v`, Algorithm 1 makes at most
`(n - 1) + (n - 1) * (3 * bfsWidthFrom G v - 1) / 2 ≤ 2 * n * bfsWidth G` distance queries. -/
theorem reconstructQueries_card_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    (reconstructQueries (graphDistOracle G) v).card ≤
        (Fintype.card V - 1) + (Fintype.card V - 1) * (3 * bfsWidthFrom G v - 1) / 2 ∧
      (reconstructQueries (graphDistOracle G) v).card ≤
        2 * Fintype.card V * bfsWidth G := by
  classical
  set n := Fintype.card V
  set B := bfsWidthFrom G v
  have hB_pos : 1 ≤ B := one_le_bfsWidthFrom G v
  have hphase1 : (reconstructPhase1Queries V v).card ≤ n - 1 := by
    calc (reconstructPhase1Queries V v).card
        ≤ (Finset.univ.erase v).card := Finset.card_image_le
      _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  let P : Finset (V × V) := (Finset.univ.erase v).offDiag.filter fun p ↦
    Int.natAbs ((G.dist v p.1 : ℤ) - (G.dist v p.2 : ℤ)) ≤ 1
  -- Every unordered candidate edge `{a, b}` has two ordered preimages `(a, b)` and `(b, a)` in `P`.
  have hdouble : 2 * (reconstructCandidatePairs (graphDistOracle G) v).card ≤ P.card := by
    let Q := reconstructCandidatePairs (graphDistOracle G) v
    have hP_card : ∑ e ∈ Q, (P.filter fun p ↦ s(p.1, p.2) = e).card ≤ P.card := by
      have hsub : Q.biUnion (fun e ↦ P.filter fun p ↦ s(p.1, p.2) = e) ⊆ P := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨_, _, hp'⟩
        exact (Finset.mem_filter.mp hp').1
      have hdisj : (Q : Set (Sym2 V)).PairwiseDisjoint
          (fun e ↦ P.filter fun p ↦ s(p.1, p.2) = e) := by
        intro e1 _ e2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hge2 : ∀ e ∈ Q, 2 ≤ (P.filter fun p ↦ s(p.1, p.2) = e).card := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
      have habP : (a, b) ∈ P := hab
      have hbaP : (b, a) ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_offDiag] at habP ⊢
        refine ⟨⟨habP.1.2.1, habP.1.1, habP.1.2.2.symm⟩, ?_⟩
        omega
      have hne_pair : (a, b) ≠ (b, a) := by
        intro h
        have h1 : a = b := congrArg Prod.fst h
        exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp habP).1).2.2 h1
      have hsub2 : ({(a, b), (b, a)} : Finset (V × V)) ⊆
          P.filter (fun p ↦ s(p.1, p.2) = s(a, b)) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rw [Finset.mem_filter]
        rcases hp with rfl | rfl
        · exact ⟨habP, rfl⟩
        · exact ⟨hbaP, Sym2.eq_swap⟩
      calc 2 = ({(a, b), (b, a)} : Finset (V × V)).card := (Finset.card_pair hne_pair).symm
        _ ≤ (P.filter fun p ↦ s(p.1, p.2) = s(a, b)).card := Finset.card_le_card hsub2
    calc 2 * Q.card = ∑ _e ∈ Q, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ e ∈ Q, (P.filter fun p ↦ s(p.1, p.2) = e).card := Finset.sum_le_sum hge2
      _ ≤ P.card := hP_card
  -- For each `a ∈ V \ {v}`, at most `3 * B - 1` vertices `b ≠ a` satisfy `|d(v,a) - d(v,b)| ≤ 1`.
  have hP_le : P.card ≤ (n - 1) * (3 * B - 1) := by
    let S (a : V) : Finset (V × V) := P.filter (fun p ↦ p.1 = a)
    have hP_eq : P = (Finset.univ.erase v).biUnion S := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro h
        exact ⟨a, (Finset.mem_offDiag.mp (Finset.mem_filter.mp h).1).1, h, rfl⟩
      · rintro ⟨_, _, h, _⟩; exact h
    have hS_card : ∀ a ∈ Finset.univ.erase v, (S a).card ≤ 3 * B - 1 := by
      intro a _
      let k := G.dist v a
      have ha_ed : G.edist v a = (k : ℕ∞) :=
        (ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr (hG v a))).symm
      let Tset : Set V :=
        (bfsLayer G v (k - 1) ∪ bfsLayer G v k ∪ bfsLayer G v (k + 1)) \ {a}
      have ha_in_union : a ∈ bfsLayer G v (k - 1) ∪ bfsLayer G v k ∪ bfsLayer G v (k + 1) :=
        Or.inl (Or.inr (mem_bfsLayer_iff.mpr ha_ed))
      have hmaps : Set.MapsTo Prod.snd (S a : Set (V × V)) Tset := by
        rintro ⟨a', b⟩ hmem
        simp only [Finset.mem_coe, S, P, Finset.mem_filter, Finset.mem_offDiag] at hmem
        rcases hmem with ⟨⟨⟨_, _, hne_ab⟩, hdiff⟩, rfl⟩
        have hb_ed : G.edist v b = (G.dist v b : ℕ∞) :=
          (ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr (hG v b))).symm
        refine ⟨?_, fun hb_eq ↦ hne_ab hb_eq.symm⟩
        have hcases : G.dist v b = k - 1 ∨ G.dist v b = k ∨ G.dist v b = k + 1 := by omega
        rcases hcases with h1 | h2 | h3
        · exact Or.inl (Or.inl (mem_bfsLayer_iff.mpr (h1 ▸ hb_ed)))
        · exact Or.inl (Or.inr (mem_bfsLayer_iff.mpr (h2 ▸ hb_ed)))
        · exact Or.inr (mem_bfsLayer_iff.mpr (h3 ▸ hb_ed))
      have hinj : Set.InjOn Prod.snd (S a : Set (V × V)) := by
        rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        have ha1 : a1 = a := (Finset.mem_filter.mp h1).2
        have ha2 : a2 = a := (Finset.mem_filter.mp h2).2
        exact Prod.ext (ha1.trans ha2.symm) heq
      have hcard_S : (S a).card ≤ Tset.ncard := by
        have h1 := Set.ncard_le_ncard_of_injOn Prod.snd hmaps hinj (Set.toFinite _)
        rwa [Set.ncard_coe_finset] at h1
      have hT_card : Tset.ncard ≤ 3 * B - 1 := by
        have hsing : ({a} : Set V) ⊆ bfsLayer G v (k - 1) ∪ bfsLayer G v k ∪ bfsLayer G v (k + 1) :=
          Set.singleton_subset_iff.mpr ha_in_union
        have hdiff_card := Set.ncard_sdiff hsing (Set.toFinite _)
        rw [Set.ncard_singleton] at hdiff_card
        have hunion : (bfsLayer G v (k - 1) ∪ bfsLayer G v k ∪ bfsLayer G v (k + 1)).ncard ≤
            3 * B := by
          calc (bfsLayer G v (k - 1) ∪ bfsLayer G v k ∪ bfsLayer G v (k + 1)).ncard
              ≤ (bfsLayer G v (k - 1) ∪ bfsLayer G v k).ncard + (bfsLayer G v (k + 1)).ncard :=
                Set.ncard_union_le _ _
            _ ≤ (bfsLayer G v (k - 1)).ncard + (bfsLayer G v k).ncard +
                (bfsLayer G v (k + 1)).ncard :=
                Nat.add_le_add_right (Set.ncard_union_le _ _) _
            _ ≤ B + B + B :=
                Nat.add_le_add (Nat.add_le_add (ncard_bfsLayer_le_bfsWidthFrom G v _)
                  (ncard_bfsLayer_le_bfsWidthFrom G v _)) (ncard_bfsLayer_le_bfsWidthFrom G v _)
            _ = 3 * B := by ring
        dsimp only [Tset]
        omega
      exact hcard_S.trans hT_card
    calc P.card = ((Finset.univ.erase v).biUnion S).card := by rw [hP_eq]
      _ ≤ ∑ a ∈ Finset.univ.erase v, (S a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ Finset.univ.erase v, (3 * B - 1) := Finset.sum_le_sum hS_card
      _ = (n - 1) * (3 * B - 1) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ]
  have hcand_le : (reconstructCandidatePairs (graphDistOracle G) v).card ≤
      (n - 1) * (3 * B - 1) / 2 := by
    have := hdouble.trans hP_le
    omega
  have hfirst : (reconstructQueries (graphDistOracle G) v).card ≤
      (n - 1) + (n - 1) * (3 * B - 1) / 2 := by
    calc (reconstructQueries (graphDistOracle G) v).card
        ≤ (reconstructPhase1Queries V v).card +
            (reconstructCandidatePairs (graphDistOracle G) v).card := Finset.card_union_le _ _
      _ ≤ (n - 1) + (n - 1) * (3 * B - 1) / 2 := Nat.add_le_add hphase1 hcand_le
  refine ⟨hfirst, ?_⟩
  have hB_le : B ≤ bfsWidth G := bfsWidthFrom_le_bfsWidth G v
  have h2 : (n - 1) + (n - 1) * (3 * B - 1) / 2 ≤ 2 * n * B := by
    have hstep1 : 2 * ((n - 1) * (3 * B - 1) / 2) ≤ (n - 1) * (3 * B - 1) := Nat.mul_div_le _ 2
    have hcomb : 2 * ((n - 1) + (n - 1) * (3 * B - 1) / 2) ≤ 4 * n * B := by
      have : (n - 1) * (3 * B + 1) ≤ n * (4 * B) := by
        apply Nat.mul_le_mul (Nat.sub_le n 1)
        omega
      have hexp : 2 * (n - 1) + (n - 1) * (3 * B - 1) = (n - 1) * (3 * B + 1) := by
        zify [show 1 ≤ 3 * B by omega]; ring
      have h4 : n * (4 * B) = 4 * n * B := by ring
      omega
    have h4eq : 4 * n * B = 2 * (2 * n * B) := by ring
    omega
  exact hfirst.trans (h2.trans (Nat.mul_le_mul_left (2 * n) hB_le))

/-- **Corollary to Theorem `thm:reconstruct` (`main.tex:900-906`)**: For every constant `b ≥ 1`,
there exists `C > 0` such that on every connected `n`-vertex graph `G` (`n ≥ 2`) with
`bandwidth G ≤ b` and any starting vertex `v`, Algorithm 1 reconstructs `G` using at most
`C * n * (Real.log n) ^ (b - 1)` distance queries. -/
theorem reconstructQueries_card_le_of_bandwidth_le (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (v : W),
        2 ≤ Fintype.card W → G.Connected → bandwidth G ≤ b →
        reconstructGraphFromOracle (graphDistOracle G) v = G ∧
          ((reconstructQueries (graphDistOracle G) v).card : ℝ) ≤
            C * (Fintype.card W : ℝ) * (Real.log (Fintype.card W : ℝ)) ^ (b - 1) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := bfsWidth_le_polylog_real b hb
  refine ⟨2 * C0, by positivity, fun {W} _ _ G v hcard hconn hbw ↦ ?_⟩
  refine ⟨reconstructGraphFromOracle_eq_self hconn v, ?_⟩
  have hq := (reconstructQueries_card_le hconn v).2
  have hup := hC0 G hcard hbw
  have hq_r : ((reconstructQueries (graphDistOracle G) v).card : ℝ) ≤
      2 * (Fintype.card W : ℝ) * (bfsWidth G : ℝ) := by exact_mod_cast hq
  calc ((reconstructQueries (graphDistOracle G) v).card : ℝ)
      ≤ 2 * (Fintype.card W : ℝ) * (bfsWidth G : ℝ) := hq_r
    _ ≤ 2 * (Fintype.card W : ℝ) * (C0 * (Real.log (Fintype.card W : ℝ)) ^ (b - 1)) :=
        mul_le_mul_of_nonneg_left hup (by positivity)
    _ = (2 * C0) * (Fintype.card W : ℝ) * (Real.log (Fintype.card W : ℝ)) ^ (b - 1) := by ring

end GraphReconstruction

section GraphDrawingArcDiagrams

variable {V : Type*}

/-- The height of the integer-coordinate semicircular arc diagram induced by linear layout `π`:
`layoutBandwidth G π / 2` (`main.tex:921-924`). -/
noncomputable def arcDiagramHeight [Fintype V] (G : SimpleGraph V) {n : ℕ} (π : V ≃ Fin n) : ℝ :=
  (layoutBandwidth G π : ℝ) / 2

/-- A finite graph `G` admits an arc diagram of height at most `h` if some linear layout has
semicircular arc height at most `h` (`main.tex:923-929`). -/
def HasArcDiagramOfHeightLe [Fintype V] (G : SimpleGraph V) (h : ℝ) : Prop :=
  ∃ π : V ≃ Fin (Fintype.card V), arcDiagramHeight G π ≤ h

/-- **Graph Drawing Theorem (`main.tex:927-929`)**: For every constant height bound `h : ℝ`, there
exists `C > 0` such that for every connected `n`-vertex graph `G` (`n ≥ 2`) admitting an arc
diagram of height at most `h`, any arc diagram constructed by ordering vertices by BFS layer from
an arbitrary root `v` has height at most `C * (Real.log n) ^ (⌊2 * h⌋₊ - 1)`. -/
theorem arcDiagramHeight_bfsLayering_polylog (h : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {W : Type*} [Fintype W] (G : SimpleGraph W) (v : W)
        (π : W ≃ Fin (Fintype.card W)),
        2 ≤ Fintype.card W → G.Connected → HasArcDiagramOfHeightLe G h →
        IsBfsLayeringLayout G v π →
        arcDiagramHeight G π ≤
          C * (Real.log (Fintype.card W : ℝ)) ^ (Nat.floor (2 * h) - 1) := by
  let b := max 1 (Nat.floor (2 * h))
  have hb : 1 ≤ b := le_max_left 1 _
  have hb_exp : b - 1 = Nat.floor (2 * h) - 1 := by omega
  obtain ⟨C0, hC0_pos, hC0⟩ := bfsWidth_le_polylog_real b hb
  refine ⟨C0, hC0_pos, fun {W} _ G v π hcard hconn harc hbfs ↦ ?_⟩
  obtain ⟨π₀, hπ₀⟩ := harc
  have hbw_le_floor : bandwidth G ≤ Nat.floor (2 * h) := by
    have h1 : (layoutBandwidth G π₀ : ℝ) ≤ 2 * h := by
      unfold arcDiagramHeight at hπ₀; linarith
    have h2 : layoutBandwidth G π₀ ≤ Nat.floor (2 * h) :=
      Nat.le_floor h1
    exact (bandwidth_le_layoutBandwidth G π₀).trans h2
  have hbw_le_b : bandwidth G ≤ b := hbw_le_floor.trans (le_max_right _ _)
  have hlay := layoutBandwidth_le_two_mul_bfsWidthFrom_sub_one hconn v hbfs
  have hlay_le : layoutBandwidth G π ≤ 2 * bfsWidth G := by
    have h1 := bfsWidthFrom_le_bfsWidth G v
    omega
  have hup := hC0 G hcard hbw_le_b
  rw [hb_exp] at hup
  have hlay_r : (layoutBandwidth G π : ℝ) ≤ 2 * (bfsWidth G : ℝ) := by exact_mod_cast hlay_le
  unfold arcDiagramHeight
  linarith

end GraphDrawingArcDiagrams

section NonVacuityWitnesses

/-- Concrete non-degenerate joint witness on `pathGraph 4` (`n = 4 ≥ 2`): `pathGraph 4` is
connected, is a tree and a caterpillar tree, has bandwidth `1`, admits a height-`1/2` arc diagram,
has an explicit forward BFS-layering layout (`Equiv.refl (Fin 4)`) and reverse BFS-layering layout
(`Fin.revPerm`), and corresponds to a symmetric `4 × 4` tridiagonal matrix `A` whose nonzero graph
is `pathGraph 4`. -/
theorem witness_pathGraph_four_applications :
    let G := SimpleGraph.pathGraph 4
    let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j ↦ if G.Adj i j then 1 else 0
    ∃ (hA : A.IsSymm),
      nonzeroGraph A hA = G ∧
      G.IsTree ∧
      G.Connected ∧
      IsCaterpillarTree G ∧
      bandwidth G ≤ 1 ∧
      HasArcDiagramOfHeightLe G (1 / 2) ∧
      IsBfsLayeringLayout G 0 (Equiv.refl (Fin 4)) ∧
      IsReverseBfsLayeringLayout G 0 Fin.revPerm := by
  intro G A
  have hA : A.IsSymm := by
    ext i j
    change A j i = A i j
    dsimp only [A]
    by_cases h : G.Adj j i
    · simp only [h, h.symm, ↓reduceIte]
    · have h' : ¬ G.Adj i j := fun h1 ↦ h h1.symm
      simp only [h, h', ↓reduceIte]
  have hnz : nonzeroGraph A hA = G := by
    ext i j
    simp only [nonzeroGraph, A]
    constructor
    · rintro ⟨_, hnz⟩; by_contra hna; simp [hna] at hnz
    · intro hadj; exact ⟨hadj.ne, by simp [hadj]⟩
  have htree : G.IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have hconn : G.Connected := htree.1
  have hlay1 : layoutBandwidth G (Equiv.refl (Fin 4)) ≤ 1 := by
    rw [layoutBandwidth_le_iff]
    intro u v hadj
    rw [pathGraph_adj] at hadj
    simp only [Equiv.refl_apply]
    omega
  have hbw1 : bandwidth G ≤ 1 := (bandwidth_le_layoutBandwidth G (Equiv.refl _)).trans hlay1
  have harc : HasArcDiagramOfHeightLe G (1 / 2) := by
    refine ⟨Equiv.refl (Fin 4), ?_⟩
    unfold arcDiagramHeight
    change (layoutBandwidth G (Equiv.refl (Fin 4)) : ℝ) / 2 ≤ 1 / 2
    have h1r : (layoutBandwidth G (Equiv.refl (Fin 4)) : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hlay1
    linarith
  have hed : ∀ u : Fin 4, G.edist 0 u = (u.val : ℕ∞) := by
    intro u
    obtain ⟨p, hp_path, hp_len, _⟩ := pathGraph_walk_of_le 4 (a := 0) (b := u) (Nat.zero_le _)
    have h1 := edist_eq_length_of_isPath_of_isTree htree hp_path
    rw [hp_len] at h1
    simpa using h1
  have hfwd : IsBfsLayeringLayout G 0 (Equiv.refl (Fin 4)) := by
    rw [isBfsLayeringLayout_iff]
    intro a b hab
    rw [hed a, hed b] at hab
    exact Nat.cast_lt.mp hab
  have hrev : IsReverseBfsLayeringLayout G 0 Fin.revPerm := by
    rw [isReverseBfsLayeringLayout_iff]
    intro a b hab
    rw [hed a, hed b] at hab
    have hlt : a.val < b.val := Nat.cast_lt.mp hab
    change (Fin.rev b).val < (Fin.rev a).val
    simp only [Fin.val_rev]
    omega
  have hcat : IsCaterpillarTree G := by
    rw [isCaterpillarTree_iff]
    have h01 : G.Adj (0 : Fin 4) 1 := pathGraph_adj.mpr (Or.inl rfl)
    have h12 : G.Adj (1 : Fin 4) 2 := pathGraph_adj.mpr (Or.inl rfl)
    have h23 : G.Adj (2 : Fin 4) 3 := pathGraph_adj.mpr (Or.inl rfl)
    let p : G.Walk (0 : Fin 4) 3 := Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))
    have hp_path : p.IsPath := by
      refine Walk.IsPath.cons ?_ (by simp)
      refine Walk.IsPath.cons ?_ (by simp)
      exact Walk.IsPath.cons Walk.IsPath.nil (by simp)
    refine ⟨htree, 0, 3, p, hp_path, fun v ↦ Or.inl ?_⟩
    fin_cases v <;> simp [p]
  exact ⟨hA, hnz, htree, hconn, hcat, hbw1, harc, hfwd, hrev⟩

end NonVacuityWitnesses

end Papers.arxiv_2505_10789
