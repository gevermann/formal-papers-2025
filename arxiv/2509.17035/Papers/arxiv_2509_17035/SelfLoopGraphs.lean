/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Lim, "Closed Walks Of Low Dimension
   And Twisted Moments On Self-Loop Graphs", arXiv:2509.17035, https://arxiv.org/abs/2509.17035.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Multi-Digraph Walks, Self-Loop Graphs, and Adjacency Spectra

Formalization of Section 1, Theorem 2.1, and Section 2.1 (Proposition 2.2) of `arXiv:2509.17035`
(`v9-FINAL_21Sept_.tex`, dated `2025-09-21`, *Closed Walks Of Low Dimension And Twisted Moments On
Self-Loop Graphs* by Johnny Lim): the multi-digraph matrix-power walk-counting theorem, self-loop
digraphs $G_S$, adjacency matrices $A(G_S)$, real Hermitian ordered eigenvalues $\lambda_i(G_S)$,
closed walk counts $w_k^{cl}(G_S)$, spectral moments $\mathsf{M}_k(G_S)$, closed $0, 1, 2$-walk
formulas, isomorphism invariance, and loopless/full-loop spectral specializations.

## Main declarations

- **Multi-digraph adjacency matrix and walk counting**: `multiAdjMatrix`, `multiAdjMatrix_def`,
  `multiAdjMatrix_apply`, `finite_arrowWalk_length`, `natCard_arrowWalk_eq_multiAdjMatrix_pow`,
  `multiAdjMatrix_pow_apply_eq_natCard_arrowWalk`, `arrowWalkLengthEquiv`,
  `arrowWalkLengthEquiv_apply_coe`, `vertices_arrowWalkLengthEquiv_symm_apply`,
  `natCard_isChain_list_eq_multiAdjMatrix_pow`, `multiAdjMatrix_pow_apply_eq_natCard_isChain_list`.
- **Scalar identity shift of Hermitian eigenvalues**: `isHermitian_charpoly_add_scalar`,
  `isHermitian_eigenvalues₀_add_scalar`.
- **Self-loop digraph, adjacency matrix, walks, and spectrum**: `selfLoopDigraph`,
  `selfLoopDigraph_def`, `selfLoopDigraph_adj`, `selfLoopDigraph_adj_self`,
  `selfLoopDigraph_adj_of_ne`, `instDecidableRelSelfLoopDigraphAdj`, `selfLoopAdjMatrix`,
  `selfLoopAdjMatrix_def`, `selfLoopAdjMatrix_apply`, `selfLoopAdjMatrix_apply_self`,
  `selfLoopAdjMatrix_apply_of_ne`, `transpose_selfLoopAdjMatrix`,
  `selfLoopAdjMatrix_eq_adjMatrix_add_diagonal`, `selfLoopAdjMatrix_eq_multiAdjMatrix`,
  `selfLoopAdjMatrix_empty`, `selfLoopAdjMatrix_univ`, `selfLoopAdjMatrix_bot`,
  `trace_selfLoopAdjMatrix`, `selfLoopClosedWalkCount`, `selfLoopClosedWalkCount_def`,
  `trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount`, `isHermitian_selfLoopAdjMatrix_real`,
  `selfLoopAdjEigenvalues`, `selfLoopAdjEigenvalues_def`, `selfLoopAdjEigenvalues_antitone`,
  `sum_selfLoopAdjEigenvalues_eq_card`, `roots_charpoly_selfLoopAdjMatrix_real`,
  `charpoly_selfLoopAdjMatrix_real_eq_prod`, `selfLoopSpectralMoment`,
  `selfLoopSpectralMoment_def`, `selfLoopSpectralMoment_eq_trace`,
  `selfLoopSpectralMoment_eq_selfLoopClosedWalkCount`.
- **Closed $0, 1, 2$-walks and spectral moments**: `selfLoopClosedWalkCount_zero`,
  `selfLoopClosedWalkCount_one`, `selfLoopSpectralMoment_zero`, `selfLoopSpectralMoment_one`,
  `selfLoopClosedWalkCount_two`, `selfLoopSpectralMoment_two`.
- **Isomorphism invariance and boundary loop sets**: `selfLoopAdjMatrix_reindex_iso`,
  `charpoly_selfLoopAdjMatrix_iso_eq`, `selfLoopClosedWalkCount_iso_eq`,
  `selfLoopAdjEigenvalues_iso_eq`, `selfLoopAdjEigenvalues_empty`, `selfLoopAdjEigenvalues_univ`.
- **Concrete `[Nontrivial]` sanity checks**: witnesses on $K_2$ (`Fin 2`) with one loop and all
  loops.

## Source correspondence

Corresponds to `v9-FINAL_21Sept_.tex` (`arXiv:2509.17035`,
`v9-FINAL_21Sept_.tex`, dated `2025-09-21`):
- `\label{sect1}` (lines 293–301, $G_S$, $A(G_S)$, spectral moment trace): `selfLoopDigraph`,
  `selfLoopAdjMatrix`, `selfLoopAdjEigenvalues`, `sum_selfLoopAdjEigenvalues_eq_card`,
  `selfLoopAdjEigenvalues_empty`, `selfLoopAdjEigenvalues_univ`.
- `\label{digraphwalk}` (Theorem 2.1, multi-digraph walk count and spectral moments):
  `multiAdjMatrix`, `natCard_arrowWalk_eq_multiAdjMatrix_pow`,
  `multiAdjMatrix_pow_apply_eq_natCard_arrowWalk`, `arrowWalkLengthEquiv`,
  `trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount`, `selfLoopSpectralMoment_eq_trace`,
  `selfLoopSpectralMoment_eq_selfLoopClosedWalkCount`.
- `\label{eq:closed2}` (Proposition 2.2, closed $1$- and $2$-walks, generalized without
  connectedness or $n \ge 2$): `selfLoopClosedWalkCount_one`, `selfLoopSpectralMoment_one`,
  `selfLoopClosedWalkCount_two`, `selfLoopSpectralMoment_two`.
-/

public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2509_17035

open SimpleGraph Matrix

/-! ### 1. Multi-Digraph Adjacency Matrix and Walk Counting -/

section MultiAdjMatrix

/-- The adjacency matrix of a finite arrow family (multi-digraph) `Q : V → V → Type*` over `R`,
whose `(u, v)`-entry counts the arrows from `u` to `v` cast into `R`. -/
def multiAdjMatrix {V : Type*} (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (R : Type*) [NatCast R] : Matrix V V R :=
  Matrix.of fun u v ↦ (Fintype.card (Q u v) : R)

/-- Definitional expansion of `multiAdjMatrix`. -/
theorem multiAdjMatrix_def {V : Type*} (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (R : Type*) [NatCast R] :
    multiAdjMatrix Q R = Matrix.of fun u v ↦ (Fintype.card (Q u v) : R) := by
  rfl

/-- Entrywise formula for `multiAdjMatrix`. -/
@[simp, grind =]
theorem multiAdjMatrix_apply {V : Type*} (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (R : Type*) [NatCast R] (u v : V) :
    multiAdjMatrix Q R u v = (Fintype.card (Q u v) : R) := by
  rfl

end MultiAdjMatrix

section ArrowWalkCounting

private def arrowWalkZeroEquiv {V : Type*} (Q : V → V → Type*) (u v : V) :
    {p : TauCeti.ArrowWalk Q u v // p.length = 0} ≃ PLift (u = v) where
  toFun p := ⟨@Quiver.Path.eq_of_length_zero V ⟨Q⟩ u v p.1 p.2⟩
  invFun h := by
    rcases h with ⟨rfl⟩
    exact ⟨TauCeti.ArrowWalk.nil u, rfl⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  right_inv h := by rcases h with ⟨rfl⟩; rfl

private def arrowWalkSuccEquiv {V : Type*} (Q : V → V → Type*) (u v : V) (k : ℕ) :
    {p : TauCeti.ArrowWalk Q u v // p.length = k + 1} ≃
      Σ w : V, {q : TauCeti.ArrowWalk Q u w // q.length = k} × Q w v where
  toFun p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | nil => exact False.elim (by simp at hp)
    | cons q e => exact ⟨_, ⟨q, by simpa using hp⟩, e⟩
  invFun x := ⟨x.2.1.1.cons x.2.2, by simp [x.2.1.2]⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons _ _ => rfl
  right_inv x := by
    rcases x with ⟨w, ⟨q, hq⟩, e⟩
    rfl

/-- For any finite vertex type and finite arrow spaces, there are finitely many directed walks of
fixed length `k` from `u` to `v`. -/
theorem finite_arrowWalk_length {V : Type*} (Q : V → V → Type*) [Finite V]
    [∀ u v, Finite (Q u v)] (u v : V) (k : ℕ) :
    Finite {p : TauCeti.ArrowWalk Q u v // p.length = k} := by
  induction k generalizing u v with
  | zero => exact Finite.of_equiv _ (arrowWalkZeroEquiv Q u v).symm
  | succ k ih =>
    have hfin : ∀ w : V, Finite ({q : TauCeti.ArrowWalk Q u w // q.length = k} × Q w v) :=
      fun w ↦ by
        have := ih u w
        infer_instance
    exact Finite.of_equiv _ (arrowWalkSuccEquiv Q u v k).symm

/-- The number of directed walks of length `k` from `u` to `v` in a finite multi-digraph `Q`
equals the `(u, v)`-entry of `(multiAdjMatrix Q ℕ) ^ k`. -/
theorem natCard_arrowWalk_eq_multiAdjMatrix_pow {V : Type*} (Q : V → V → Type*)
    [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)] (u v : V) (k : ℕ) :
    Nat.card {p : TauCeti.ArrowWalk Q u v // p.length = k} =
      (multiAdjMatrix Q ℕ ^ k) u v := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.card_congr (arrowWalkZeroEquiv Q u v)]
    by_cases huv : u = v
    · subst huv
      simp [Nat.card_eq_fintype_card]
    · have : IsEmpty (PLift (u = v)) := ⟨fun h ↦ huv h.down⟩
      simp [huv]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Nat.card_congr (arrowWalkSuccEquiv Q u v k)]
    have hfin : ∀ w : V, Finite ({q : TauCeti.ArrowWalk Q u w // q.length = k} × Q w v) :=
      fun w ↦ by
        have := finite_arrowWalk_length Q u w k
        infer_instance
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Q w v), ih w, multiAdjMatrix_apply]
    simp

/-- Over any semiring `R`, the `(u, v)`-entry of `(multiAdjMatrix Q R) ^ k` equals the number of
directed walks of length `k` from `u` to `v` cast into `R`. -/
theorem multiAdjMatrix_pow_apply_eq_natCard_arrowWalk {V : Type*} (Q : V → V → Type*)
    [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)] (R : Type*) [Semiring R]
    (u v : V) (k : ℕ) :
    (multiAdjMatrix Q R ^ k) u v =
      (Nat.card {p : TauCeti.ArrowWalk Q u v // p.length = k} : R) := by
  have hmap : (multiAdjMatrix Q ℕ).map (Nat.castRingHom R) = multiAdjMatrix Q R := by
    ext i j
    simp
  have hpow : multiAdjMatrix Q R ^ k =
      (multiAdjMatrix Q ℕ ^ k).map (Nat.castRingHom R) := by
    rw [← hmap, ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
  rw [hpow, Matrix.map_apply, eq_natCast, natCard_arrowWalk_eq_multiAdjMatrix_pow]

end ArrowWalkCounting

section ArrowWalkList

/-- Equivalence between length-`k` directed walks in a digraph `D` from `u` to `v` and
`(k + 1)`-element vertex lists from `u` to `v` whose consecutive vertices are adjacent in `D`. -/
noncomputable def arrowWalkLengthEquiv {V : Type*} (D : Digraph V) (u v : V) (k : ℕ) :
    {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} ≃
      {l : List V // l.IsChain D.Adj ∧ l.head? = some u ∧ l.getLast? = some v ∧
        l.length = k + 1} where
  toFun p :=
    ⟨(D.arrowWalkEquiv u v p.1).1, (D.arrowWalkEquiv u v p.1).2.1,
      (D.arrowWalkEquiv u v p.1).2.2.1, (D.arrowWalkEquiv u v p.1).2.2.2, by
      rw [Digraph.arrowWalkEquiv_apply_coe]
      exact (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p.1).trans (congrArg (· + 1) p.2)⟩
  invFun l :=
    ⟨(D.arrowWalkEquiv u v).symm ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1⟩, by
      have hlen :
          ((D.arrowWalkEquiv u v).symm ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1⟩).vertices.length =
            ((D.arrowWalkEquiv u v).symm ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1⟩).length + 1 :=
        @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v _
      have hlen2 : l.1.length = k + 1 := l.2.2.2.2
      rw [Digraph.vertices_arrowWalkEquiv_symm_apply] at hlen
      dsimp only at hlen
      omega⟩
  left_inv p := by
    apply Subtype.ext
    exact (D.arrowWalkEquiv u v).left_inv p.1
  right_inv l := by
    have h := congrArg Subtype.val ((D.arrowWalkEquiv u v).apply_symm_apply
      ⟨l.1, l.2.1, l.2.2.1, l.2.2.2.1⟩)
    exact Subtype.ext h

/-- Coercing `arrowWalkLengthEquiv D u v k p` to `List V` yields `p.1.vertices`. -/
@[simp, grind =]
theorem arrowWalkLengthEquiv_apply_coe {V : Type*} (D : Digraph V) (u v : V) (k : ℕ)
    (p : {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k}) :
    (arrowWalkLengthEquiv D u v k p : List V) = p.1.vertices := by
  dsimp [arrowWalkLengthEquiv]
  exact Digraph.arrowWalkEquiv_apply_coe p.1

/-- The vertex list of `(arrowWalkLengthEquiv D u v k).symm l` is `l`. -/
@[simp, grind =]
theorem vertices_arrowWalkLengthEquiv_symm_apply {V : Type*} (D : Digraph V) (u v : V) (k : ℕ)
    (l : {l : List V // l.IsChain D.Adj ∧ l.head? = some u ∧ l.getLast? = some v ∧
      l.length = k + 1}) :
    ((arrowWalkLengthEquiv D u v k).symm l).1.vertices = l := by
  rw [← arrowWalkLengthEquiv_apply_coe, Equiv.apply_symm_apply]

/-- For a finite digraph `D` with decidable adjacency, the number of `D.Adj`-chain vertex lists of
length `k + 1` from `u` to `v` equals `(multiAdjMatrix D.AdjHom ℕ ^ k) u v`. -/
theorem natCard_isChain_list_eq_multiAdjMatrix_pow {V : Type*} (D : Digraph V)
    [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (u v : V) (k : ℕ) :
    Nat.card {l : List V // l.IsChain D.Adj ∧ l.head? = some u ∧ l.getLast? = some v ∧
        l.length = k + 1} =
      (multiAdjMatrix D.AdjHom ℕ ^ k) u v := by
  rw [← Nat.card_congr (arrowWalkLengthEquiv D u v k)]
  exact natCard_arrowWalk_eq_multiAdjMatrix_pow D.AdjHom u v k

/-- Over any semiring `R`, `(multiAdjMatrix D.AdjHom R ^ k) u v` equals the number of
`D.Adj`-chain vertex lists of length `k + 1` from `u` to `v` cast into `R`. -/
theorem multiAdjMatrix_pow_apply_eq_natCard_isChain_list {V : Type*} (D : Digraph V)
    [Fintype V] [DecidableEq V] [DecidableRel D.Adj] (R : Type*) [Semiring R]
    (u v : V) (k : ℕ) :
    (multiAdjMatrix D.AdjHom R ^ k) u v =
      (Nat.card {l : List V // l.IsChain D.Adj ∧ l.head? = some u ∧ l.getLast? = some v ∧
        l.length = k + 1} : R) := by
  rw [← Nat.card_congr (arrowWalkLengthEquiv D u v k)]
  exact multiAdjMatrix_pow_apply_eq_natCard_arrowWalk D.AdjHom R u v k

end ArrowWalkList

/-! ### 2. Shifting Sorted Hermitian Eigenvalues by a Scalar Multiple of the Identity -/

section ScalarShift

/-- Adding `c • 1` to a Hermitian matrix `A` shifts its characteristic polynomial roots by `+c`. -/
theorem isHermitian_charpoly_add_scalar {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ) :
    (A + c • (1 : Matrix n n 𝕜)).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C ((hA.eigenvalues i + c : ℝ) : 𝕜)) := by
  have hsmul : c • (1 : Matrix n n 𝕜) = (c : 𝕜) • (1 : Matrix n n 𝕜) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.smul_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    · simp [hij]
  have hdiag : A + c • (1 : Matrix n n 𝕜) =
      Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
        (diagonal fun i ↦ ((hA.eigenvalues i + c : ℝ) : 𝕜)) := by
    have h1 : (diagonal fun i ↦ ((hA.eigenvalues i + c : ℝ) : 𝕜)) =
        diagonal (RCLike.ofReal ∘ hA.eigenvalues) + (c : 𝕜) • (1 : Matrix n n 𝕜) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Function.comp_apply,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, RCLike.ofReal_add]
      · simp [hij]
    rw [hsmul, h1, map_add, map_smul, map_one, ← hA.spectral_theorem]
  conv_lhs => rw [hdiag, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]
  simp [charpoly_diagonal]

/-- Adding `c • 1` to a Hermitian matrix `A` shifts every sorted eigenvalue `hA.eigenvalues₀ i` by
`+c`. -/
theorem isHermitian_eigenvalues₀_add_scalar {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (c : ℝ)
    (hAc : (A + c • (1 : Matrix n n 𝕜)).IsHermitian :=
      hA.add (isHermitian_one.smul (IsSelfAdjoint.all c))) :
    hAc.eigenvalues₀ = fun i ↦ hA.eigenvalues₀ i + c := by
  have hcp : (A + c • (1 : Matrix n n 𝕜)).charpoly =
      ∏ i : Fin (Fintype.card n),
        (Polynomial.X - Polynomial.C ((hA.eigenvalues₀ i + c : ℝ) : 𝕜)) := by
    rw [isHermitian_charpoly_add_scalar hA c]
    refine (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
      (fun i : Fin (Fintype.card n) ↦
        Polynomial.X - Polynomial.C ((hA.eigenvalues₀ i + c : ℝ) : 𝕜))
      (fun v : n ↦ Polynomial.X - Polynomial.C ((hA.eigenvalues v + c : ℝ) : 𝕜))
      fun i ↦ ?_).symm
    simp [Matrix.IsHermitian.eigenvalues]
  have hprod_ne :
      (∏ i : Fin (Fintype.card n),
        (Polynomial.X - Polynomial.C ((hA.eigenvalues₀ i + c : ℝ) : 𝕜))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _).ne_zero
  have hroots :
      ((A + c • (1 : Matrix n n 𝕜)).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn (fun i ↦ hA.eigenvalues₀ i + c) := by
    rw [hcp, Polynomial.roots_prod _ _ hprod_ne]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Function.comp_def,
      RCLike.ofReal_re, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact (hA.eigenvalues₀_antitone.add_const c).sortedGE_ofFn
  have hlist : List.ofFn hAc.eigenvalues₀ = List.ofFn (fun i ↦ hA.eigenvalues₀ i + c) := by
    rw [← hAc.sort_roots_charpoly_eq_eigenvalues₀, hroots]
  exact List.ofFn_inj.mp hlist

end ScalarShift

/-! ### 3. Self-Loop Graphs $G_S$, Adjacency Matrix, Spectrum, and Closed Walks -/

section SelfLoopDigraphAndMatrix

/-- The digraph `selfLoopDigraph G S` obtained from a simple graph `G` by replacing each edge
with a symmetric pair of arcs and attaching one directed self-loop at each vertex in `S`. -/
def selfLoopDigraph {V : Type*} (G : SimpleGraph V) (S : Finset V) : Digraph V where
  Adj u v := G.Adj u v ∨ (u = v ∧ u ∈ S)

/-- Definitional expansion of `selfLoopDigraph`. -/
theorem selfLoopDigraph_def {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    selfLoopDigraph G S = ⟨fun u v ↦ G.Adj u v ∨ (u = v ∧ u ∈ S)⟩ := by
  rfl

/-- Adjacency characterization for `selfLoopDigraph`. -/
@[simp, grind =]
theorem selfLoopDigraph_adj {V : Type*} (G : SimpleGraph V) (S : Finset V) (u v : V) :
    (selfLoopDigraph G S).Adj u v ↔ G.Adj u v ∨ (u = v ∧ u ∈ S) := by
  rw [selfLoopDigraph_def]

/-- A vertex `v` has a self-loop in `selfLoopDigraph G S` if and only if `v ∈ S`. -/
theorem selfLoopDigraph_adj_self {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    (selfLoopDigraph G S).Adj v v ↔ v ∈ S := by
  simp

/-- Between distinct vertices `u ≠ v`, adjacency in `selfLoopDigraph G S` agrees with `G.Adj`. -/
theorem selfLoopDigraph_adj_of_ne {V : Type*} (G : SimpleGraph V) (S : Finset V) {u v : V}
    (huv : u ≠ v) :
    (selfLoopDigraph G S).Adj u v ↔ G.Adj u v := by
  simp [huv]

/-- Decidability of adjacency in `selfLoopDigraph G S`. -/
instance instDecidableRelSelfLoopDigraphAdj {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] [DecidableEq V] : DecidableRel (selfLoopDigraph G S).Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u v ∨ (u = v ∧ u ∈ S)) (selfLoopDigraph_adj G S u v).symm

/-- The adjacency matrix `A(G_S)` of a self-loop graph `G_S` over `R`, with `(u, v)`-entry `1`
when `G.Adj u v` or `u = v ∈ S`, and `0` otherwise. -/
def selfLoopAdjMatrix {V : Type*} (G : SimpleGraph V) (S : Finset V) (R : Type*)
    [Zero R] [One R] [DecidableRel G.Adj] [DecidableEq V] : Matrix V V R :=
  Matrix.of fun u v ↦ if G.Adj u v ∨ (u = v ∧ u ∈ S) then 1 else 0

/-- Definitional expansion of `selfLoopAdjMatrix`. -/
theorem selfLoopAdjMatrix_def {V : Type*} (G : SimpleGraph V) (S : Finset V) (R : Type*)
    [Zero R] [One R] [DecidableRel G.Adj] [DecidableEq V] :
    selfLoopAdjMatrix G S R =
      Matrix.of fun u v ↦ if G.Adj u v ∨ (u = v ∧ u ∈ S) then 1 else 0 := by
  rfl

/-- Entrywise formula for `selfLoopAdjMatrix`. -/
@[simp, grind =]
theorem selfLoopAdjMatrix_apply {V : Type*} (G : SimpleGraph V) (S : Finset V) (R : Type*)
    [Zero R] [One R] [DecidableRel G.Adj] [DecidableEq V] (u v : V) :
    selfLoopAdjMatrix G S R u v = if G.Adj u v ∨ (u = v ∧ u ∈ S) then 1 else 0 := by
  rfl

/-- Diagonal entry of `selfLoopAdjMatrix`. -/
theorem selfLoopAdjMatrix_apply_self {V : Type*} (G : SimpleGraph V) (S : Finset V) (R : Type*)
    [Zero R] [One R] [DecidableRel G.Adj] [DecidableEq V] (v : V) :
    selfLoopAdjMatrix G S R v v = if v ∈ S then 1 else 0 := by
  simp

/-- Off-diagonal entry of `selfLoopAdjMatrix`. -/
theorem selfLoopAdjMatrix_apply_of_ne {V : Type*} (G : SimpleGraph V) (S : Finset V) (R : Type*)
    [Zero R] [One R] [DecidableRel G.Adj] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    selfLoopAdjMatrix G S R u v = if G.Adj u v then 1 else 0 := by
  simp [huv]

/-- The adjacency matrix of any self-loop graph `G_S` is symmetric. -/
@[simp]
theorem transpose_selfLoopAdjMatrix {V : Type*} (G : SimpleGraph V) (S : Finset V) (R : Type*)
    [Zero R] [One R] [DecidableRel G.Adj] [DecidableEq V] :
    (selfLoopAdjMatrix G S R)ᵀ = selfLoopAdjMatrix G S R := by
  ext u v
  simp only [Matrix.transpose_apply, selfLoopAdjMatrix_apply, G.adj_comm v u]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

/-- Over any semiring `R`, `selfLoopAdjMatrix G S R` decomposes as
`G.adjMatrix R + Matrix.diagonal (fun v ↦ if v ∈ S then 1 else 0)`. -/
theorem selfLoopAdjMatrix_eq_adjMatrix_add_diagonal {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (R : Type*) [Semiring R] [DecidableRel G.Adj] [DecidableEq V] :
    selfLoopAdjMatrix G S R =
      G.adjMatrix R + Matrix.diagonal (fun v ↦ if v ∈ S then 1 else 0) := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [adjMatrix_apply]
  · simp [huv, adjMatrix_apply]

/-- Over any semiring `R`, `selfLoopAdjMatrix G S R` agrees with the quiver multi-adjacency matrix
of `(selfLoopDigraph G S).AdjHom`. -/
theorem selfLoopAdjMatrix_eq_multiAdjMatrix {V : Type*} (G : SimpleGraph V)
    (S : Finset V) (R : Type*) [Semiring R] [DecidableRel G.Adj] [DecidableEq V] :
    selfLoopAdjMatrix G S R = multiAdjMatrix (selfLoopDigraph G S).AdjHom R := by
  ext u v
  rw [selfLoopAdjMatrix_apply, multiAdjMatrix_apply]
  change (if (selfLoopDigraph G S).Adj u v then (1 : R) else 0) =
    (Fintype.card (PLift ((selfLoopDigraph G S).Adj u v)) : R)
  by_cases hadj : (selfLoopDigraph G S).Adj u v
  · rw [Fintype.card_eq_one_iff.mpr ⟨⟨hadj⟩, fun _ ↦ rfl⟩]
    rw [selfLoopDigraph_adj] at hadj
    simp [hadj]
  · rw [Fintype.card_eq_zero_iff.mpr ⟨fun h ↦ hadj h.down⟩]
    rw [selfLoopDigraph_adj] at hadj
    simp [hadj]

/-- With no loops (`S = ∅`), `selfLoopAdjMatrix G ∅ R` equals `G.adjMatrix R`. -/
@[simp]
theorem selfLoopAdjMatrix_empty {V : Type*} (G : SimpleGraph V) (R : Type*) [Zero R] [One R]
    [DecidableRel G.Adj] [DecidableEq V] :
    selfLoopAdjMatrix G ∅ R = G.adjMatrix R := by
  ext u v
  simp [adjMatrix_apply]

/-- With loops at every vertex (`S = Finset.univ`), `selfLoopAdjMatrix G Finset.univ R` equals
`G.adjMatrix R + 1` over any semiring `R`. -/
theorem selfLoopAdjMatrix_univ {V : Type*} [Fintype V] (G : SimpleGraph V) (R : Type*)
    [Semiring R] [DecidableRel G.Adj] [DecidableEq V] :
    selfLoopAdjMatrix G Finset.univ R = G.adjMatrix R + 1 := by
  rw [selfLoopAdjMatrix_eq_adjMatrix_add_diagonal]
  simp [Matrix.diagonal_one]

/-- On the edgeless graph `⊥`, `selfLoopAdjMatrix (⊥ : SimpleGraph V) S R` equals the diagonal
indicator matrix `Matrix.diagonal (fun v ↦ if v ∈ S then 1 else 0)`. -/
@[simp]
theorem selfLoopAdjMatrix_bot {V : Type*} (S : Finset V) (R : Type*) [Semiring R] [DecidableEq V] :
    selfLoopAdjMatrix (⊥ : SimpleGraph V) S R =
      Matrix.diagonal (fun v ↦ if v ∈ S then 1 else 0) := by
  rw [selfLoopAdjMatrix_eq_adjMatrix_add_diagonal, adjMatrix_bot, zero_add]

/-- Over any additive commutative monoid `R` with `1`, the trace of `selfLoopAdjMatrix G S R`
equals `(S.card : R)`. -/
@[simp]
theorem trace_selfLoopAdjMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (R : Type*) [AddCommMonoidWithOne R] [DecidableRel G.Adj] [DecidableEq V] :
    (selfLoopAdjMatrix G S R).trace = (S.card : R) := by
  simp [Matrix.trace]

end SelfLoopDigraphAndMatrix

section SelfLoopWalksAndSpectrum

/-- The total number `w_k^{cl}(G_S)` of closed walks of length `k` on a self-loop graph `G_S`. -/
noncomputable def selfLoopClosedWalkCount {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [Fintype V] (k : ℕ) : ℕ :=
  ∑ v : V, Nat.card {p : TauCeti.ArrowWalk (selfLoopDigraph G S).AdjHom v v // p.length = k}

/-- Definitional expansion of `selfLoopClosedWalkCount`. -/
theorem selfLoopClosedWalkCount_def {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [Fintype V] (k : ℕ) :
    selfLoopClosedWalkCount G S k = ∑ v : V,
      Nat.card {p : TauCeti.ArrowWalk (selfLoopDigraph G S).AdjHom v v // p.length = k} := by
  rfl

/-- Over any semiring `R`, the trace of `(selfLoopAdjMatrix G S R) ^ k` equals
`(selfLoopClosedWalkCount G S k : R)`. -/
theorem trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] (k : ℕ) :
    ((selfLoopAdjMatrix G S R) ^ k).trace = (selfLoopClosedWalkCount G S k : R) := by
  rw [selfLoopClosedWalkCount_def, Matrix.trace, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.diag_apply, selfLoopAdjMatrix_eq_multiAdjMatrix]
  exact multiAdjMatrix_pow_apply_eq_natCard_arrowWalk _ R v v k

/-- The real adjacency matrix `selfLoopAdjMatrix G S ℝ` of any self-loop graph is Hermitian. -/
theorem isHermitian_selfLoopAdjMatrix_real {V : Type*} (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] [DecidableEq V] :
    (selfLoopAdjMatrix G S ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_selfLoopAdjMatrix]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real adjacency eigenvalues of a self-loop graph `G_S`, indexed in nonincreasing order by
`Fin (Fintype.card V)` via `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def selfLoopAdjEigenvalues (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] : Fin (Fintype.card V) → ℝ :=
  (isHermitian_selfLoopAdjMatrix_real G S).eigenvalues₀

/-- Definitional expansion of `selfLoopAdjEigenvalues`. -/
theorem selfLoopAdjEigenvalues_def (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    selfLoopAdjEigenvalues G S = (isHermitian_selfLoopAdjMatrix_real G S).eigenvalues₀ := by
  rfl

/-- The ordered real eigenvalue tuple `selfLoopAdjEigenvalues G S` is antitone (nonincreasing). -/
theorem selfLoopAdjEigenvalues_antitone (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    Antitone (selfLoopAdjEigenvalues G S) :=
  (isHermitian_selfLoopAdjMatrix_real G S).eigenvalues₀_antitone

/-- The sum of the real adjacency eigenvalues of `G_S` equals `S.card`. -/
theorem sum_selfLoopAdjEigenvalues_eq_card (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), selfLoopAdjEigenvalues G S i = (S.card : ℝ) := by
  have hsum : ∑ i : Fin (Fintype.card V), selfLoopAdjEigenvalues G S i =
      ∑ v : V, (isHermitian_selfLoopAdjMatrix_real G S).eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  rw [hsum]
  simpa [trace_selfLoopAdjMatrix G S ℝ] using
    (isHermitian_selfLoopAdjMatrix_real G S).trace_eq_sum_eigenvalues.symm

/-- The multiset of real roots of `(selfLoopAdjMatrix G S ℝ).charpoly` coincides with the multiset
of entries of `selfLoopAdjEigenvalues G S`. -/
theorem roots_charpoly_selfLoopAdjMatrix_real (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    ((selfLoopAdjMatrix G S ℝ).charpoly).roots =
      Multiset.map (selfLoopAdjEigenvalues G S) Finset.univ.val := by
  simpa [selfLoopAdjEigenvalues_def] using
    (isHermitian_selfLoopAdjMatrix_real G S).roots_charpoly_eq_eigenvalues₀

/-- Linear factorization of `(selfLoopAdjMatrix G S ℝ).charpoly` over `ℝ` into its real
self-loop eigenvalues. -/
theorem charpoly_selfLoopAdjMatrix_real_eq_prod (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    (selfLoopAdjMatrix G S ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (selfLoopAdjEigenvalues G S i)) := by
  rw [(isHermitian_selfLoopAdjMatrix_real G S).charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- The `k`-th spectral moment `M_k(G_S) = ∑ i, λ_i(G_S) ^ k` of a finite self-loop graph `G_S`.
-/
noncomputable def selfLoopSpectralMoment (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card V), selfLoopAdjEigenvalues G S i ^ k

/-- Definitional expansion of `selfLoopSpectralMoment`. -/
theorem selfLoopSpectralMoment_def (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (k : ℕ) :
    selfLoopSpectralMoment G S k =
      ∑ i : Fin (Fintype.card V), selfLoopAdjEigenvalues G S i ^ k := by
  rfl

/-- The `k`-th spectral moment of `G_S` equals `Tr((selfLoopAdjMatrix G S ℝ) ^ k)`. -/
theorem selfLoopSpectralMoment_eq_trace (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    (k : ℕ) :
    selfLoopSpectralMoment G S k = ((selfLoopAdjMatrix G S ℝ) ^ k).trace := by
  rw [selfLoopSpectralMoment_def,
    (isHermitian_selfLoopAdjMatrix_real G S).trace_pow_eq_sum_eigenvalues_pow k]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.IsHermitian.eigenvalues]
  exact (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl).symm

/-- The `k`-th spectral moment of `G_S` equals the total number of closed `k`-walks
`selfLoopClosedWalkCount G S k`. -/
theorem selfLoopSpectralMoment_eq_selfLoopClosedWalkCount (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] (k : ℕ) :
    selfLoopSpectralMoment G S k = (selfLoopClosedWalkCount G S k : ℝ) := by
  rw [selfLoopSpectralMoment_eq_trace, trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount]

end SelfLoopWalksAndSpectrum

section SmallClosedWalks

/-- The number of closed `0`-walks on any finite self-loop graph `G_S` equals `Fintype.card V`. -/
@[simp]
theorem selfLoopClosedWalkCount_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    selfLoopClosedWalkCount G S 0 = Fintype.card V := by
  classical
  have htr := trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount G S ℕ 0
  rw [pow_zero, Matrix.trace_one] at htr
  exact htr.symm

/-- The number of closed `1`-walks on any finite self-loop graph `G_S` equals `S.card`. -/
@[simp]
theorem selfLoopClosedWalkCount_one {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    selfLoopClosedWalkCount G S 1 = S.card := by
  classical
  have htr := trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount G S ℕ 1
  rw [pow_one, trace_selfLoopAdjMatrix G S ℕ] at htr
  exact htr.symm

/-- The `0`-th spectral moment of `G_S` equals `Fintype.card V`. -/
@[simp]
theorem selfLoopSpectralMoment_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) [DecidableRel G.Adj] :
    selfLoopSpectralMoment G S 0 = (Fintype.card V : ℝ) := by
  rw [selfLoopSpectralMoment_eq_selfLoopClosedWalkCount, selfLoopClosedWalkCount_zero]

/-- The first spectral moment of `G_S` equals `S.card`. -/
@[simp]
theorem selfLoopSpectralMoment_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) [DecidableRel G.Adj] :
    selfLoopSpectralMoment G S 1 = (S.card : ℝ) := by
  rw [selfLoopSpectralMoment_eq_selfLoopClosedWalkCount, selfLoopClosedWalkCount_one]

/-- The number of closed `2`-walks on any finite self-loop graph `G_S` equals
`2 * #G.edgeFinset + S.card`. -/
theorem selfLoopClosedWalkCount_two {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    [DecidableRel G.Adj] :
    selfLoopClosedWalkCount G S 2 = 2 * #G.edgeFinset + S.card := by
  classical
  have htr := trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount G S ℕ 2
  set A : Matrix V V ℕ := G.adjMatrix ℕ
  set D : Matrix V V ℕ := Matrix.diagonal fun v ↦ if v ∈ S then 1 else 0
  have hAD : selfLoopAdjMatrix G S ℕ = A + D :=
    selfLoopAdjMatrix_eq_adjMatrix_add_diagonal G S ℕ
  have hsq : (A + D) ^ 2 = A ^ 2 + A * D + D * A + D ^ 2 := by
    rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq]
    abel
  have htrAD : (A * D).trace = 0 := by
    simp [Matrix.trace, A, D, Matrix.mul_diagonal, adjMatrix_apply]
  have htrDA : (D * A).trace = 0 := by
    rw [Matrix.trace_mul_comm, htrAD]
  have htrD2 : (D ^ 2).trace = S.card := by
    rw [sq]
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    simp [Matrix.trace]
  have htrA2 : (A ^ 2).trace = 2 * #G.edgeFinset :=
    G.trace_adjMatrix_sq_eq_two_mul_card_edgeFinset ℕ
  have hcalc : (selfLoopAdjMatrix G S ℕ ^ 2).trace = 2 * #G.edgeFinset + S.card := by
    calc
      (selfLoopAdjMatrix G S ℕ ^ 2).trace
          = (A ^ 2 + A * D + D * A + D ^ 2).trace := by rw [hAD, hsq]
      _ = (A ^ 2).trace + (A * D).trace + (D * A).trace + (D ^ 2).trace := by
            simp only [Matrix.trace_add]
      _ = 2 * #G.edgeFinset + S.card := by rw [htrA2, htrAD, htrDA, htrD2]; omega
  rw [hcalc] at htr
  simpa using htr.symm

/-- The second spectral moment of `G_S` equals `2 * #G.edgeFinset + S.card`. -/
theorem selfLoopSpectralMoment_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) [DecidableRel G.Adj] :
    selfLoopSpectralMoment G S 2 = 2 * (#G.edgeFinset : ℝ) + (S.card : ℝ) := by
  rw [selfLoopSpectralMoment_eq_selfLoopClosedWalkCount, selfLoopClosedWalkCount_two]
  push_cast
  ring

end SmallClosedWalks

section SelfLoopIsoAndSpecialSets

/-- Reindexing `selfLoopAdjMatrix G S R` along a graph isomorphism `e : G ≃g H` yields
`selfLoopAdjMatrix H (S.map e.toEquiv.toEmbedding) R`. -/
theorem selfLoopAdjMatrix_reindex_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (S : Finset V) (R : Type*) [Zero R] [One R] :
    Matrix.reindex e.toEquiv e.toEquiv (selfLoopAdjMatrix G S R) =
      selfLoopAdjMatrix H (S.map e.toEquiv.toEmbedding) R := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, selfLoopAdjMatrix_apply]
  have hadj : G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ H.Adj u v := e.symm.map_adj_iff
  have heq : e.toEquiv.symm u = e.toEquiv.symm v ↔ u = v := e.toEquiv.symm.injective.eq_iff
  have hmem : e.toEquiv.symm u ∈ S ↔ u ∈ S.map e.toEquiv.toEmbedding := by simp
  simp only [hadj, heq, hmem]

/-- Isomorphic self-loop graphs have equal adjacency characteristic polynomials over any
commutative ring `R`. -/
theorem charpoly_selfLoopAdjMatrix_iso_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (S : Finset V) (R : Type*) [CommRing R] :
    (selfLoopAdjMatrix G S R).charpoly =
      (selfLoopAdjMatrix H (S.map e.toEquiv.toEmbedding) R).charpoly := by
  rw [← selfLoopAdjMatrix_reindex_iso e S R, Matrix.charpoly_reindex]

/-- Graph isomorphisms preserve closed walk counts on self-loop graphs. -/
theorem selfLoopClosedWalkCount_iso_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) (k : ℕ) :
    selfLoopClosedWalkCount G S k =
      selfLoopClosedWalkCount H (S.map e.toEquiv.toEmbedding) k := by
  classical
  have hG := trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount G S ℕ k
  have hH := trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount H
    (S.map e.toEquiv.toEmbedding) ℕ k
  have hre : Matrix.reindex e.toEquiv e.toEquiv (selfLoopAdjMatrix G S ℕ) =
      selfLoopAdjMatrix H (S.map e.toEquiv.toEmbedding) ℕ :=
    selfLoopAdjMatrix_reindex_iso e S ℕ
  have hpow : (Matrix.reindex e.toEquiv e.toEquiv (selfLoopAdjMatrix G S ℕ)) ^ k =
      Matrix.reindex e.toEquiv e.toEquiv ((selfLoopAdjMatrix G S ℕ) ^ k) :=
    (map_pow (Matrix.reindexRingEquiv ℕ e.toEquiv) (selfLoopAdjMatrix G S ℕ) k).symm
  have htr :
      (Matrix.reindex e.toEquiv e.toEquiv ((selfLoopAdjMatrix G S ℕ) ^ k)).trace =
        ((selfLoopAdjMatrix G S ℕ) ^ k).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.toEquiv.symm _ _ fun _ ↦ rfl
  rw [← hre, hpow, htr, hG] at hH
  exact hH

/-- Isomorphic self-loop graphs have equal ordered real adjacency eigenvalue tuples up to
`finCongr` along the cardinality equivalence. -/
theorem selfLoopAdjEigenvalues_iso_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (S : Finset V) :
    selfLoopAdjEigenvalues G S =
      selfLoopAdjEigenvalues H (S.map e.toEquiv.toEmbedding) ∘
        finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist :
      List.ofFn (selfLoopAdjEigenvalues G S) =
        List.ofFn (selfLoopAdjEigenvalues H (S.map e.toEquiv.toEmbedding)) := by
    rw [selfLoopAdjEigenvalues_def, selfLoopAdjEigenvalues_def,
      ← (isHermitian_selfLoopAdjMatrix_real G S).sort_roots_charpoly_eq_eigenvalues₀,
      ← (isHermitian_selfLoopAdjMatrix_real H
          (S.map e.toEquiv.toEmbedding)).sort_roots_charpoly_eq_eigenvalues₀,
      charpoly_selfLoopAdjMatrix_iso_eq e S ℝ]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans
    (congrArg (selfLoopAdjEigenvalues H (S.map e.toEquiv.toEmbedding)) (Fin.ext rfl))

private lemma isHermitian_eigenvalues₀_congr {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h
  rfl

/-- For an empty loop set `S = ∅`, `selfLoopAdjEigenvalues G ∅` equals `G.adjEigenvalues`. -/
@[simp]
theorem selfLoopAdjEigenvalues_empty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    selfLoopAdjEigenvalues G ∅ = G.adjEigenvalues := by
  rw [selfLoopAdjEigenvalues_def, adjEigenvalues_def]
  exact isHermitian_eigenvalues₀_congr _ _ (selfLoopAdjMatrix_empty G ℝ)

/-- For the full loop set `S = Finset.univ`, `selfLoopAdjEigenvalues G Finset.univ` equals
`fun i ↦ G.adjEigenvalues i + 1`. -/
@[simp]
theorem selfLoopAdjEigenvalues_univ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    selfLoopAdjEigenvalues G Finset.univ = fun i ↦ G.adjEigenvalues i + 1 := by
  rw [selfLoopAdjEigenvalues_def, adjEigenvalues_def]
  have hcongr := isHermitian_eigenvalues₀_congr
    (isHermitian_selfLoopAdjMatrix_real G Finset.univ)
    (G.isHermitian_adjMatrix_real.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (1 : ℝ))))
    (by rw [selfLoopAdjMatrix_univ G ℝ, one_smul])
  exact hcongr.trans (isHermitian_eigenvalues₀_add_scalar G.isHermitian_adjMatrix_real 1)

end SelfLoopIsoAndSpecialSets

/-! ### 4. Concrete `[Nontrivial]` Sanity Checks -/

section Witnesses

/-- On `K₂ = (⊤ : SimpleGraph (Fin 2))` with one loop at `0`, `w₂^{cl} = 3`. -/
theorem selfLoopClosedWalkCount_top_fin_two_singleton_two :
    selfLoopClosedWalkCount (⊤ : SimpleGraph (Fin 2)) {0} 2 = 3 := by
  rw [selfLoopClosedWalkCount_two]
  have he : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
  rw [he, Finset.card_singleton]

/-- On `K₂ = (⊤ : SimpleGraph (Fin 2))` with one loop at `0`, `w₃^{cl} = 4`. -/
theorem selfLoopClosedWalkCount_top_fin_two_singleton_three :
    selfLoopClosedWalkCount (⊤ : SimpleGraph (Fin 2)) {0} 3 = 4 := by
  have htr := trace_selfLoopAdjMatrix_pow_eq_selfLoopClosedWalkCount
    (⊤ : SimpleGraph (Fin 2)) {0} ℕ 3
  have hval : ((selfLoopAdjMatrix (⊤ : SimpleGraph (Fin 2)) {0} ℕ) ^ 3).trace = 4 := by
    simp only [selfLoopAdjMatrix_def]
    decide
  rw [hval] at htr
  simpa using htr.symm

/-- On `K₂ = (⊤ : SimpleGraph (Fin 2))` with full loops `Finset.univ`, the ordered eigenvalues are
`2` and `0`. -/
theorem selfLoopAdjEigenvalues_top_fin_two_univ :
    selfLoopAdjEigenvalues (⊤ : SimpleGraph (Fin 2)) Finset.univ 0 = 2 ∧
      selfLoopAdjEigenvalues (⊤ : SimpleGraph (Fin 2)) Finset.univ 1 = 0 := by
  have huniv :
      (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {0, 1} := by decide
  have hsum : (⊤ : SimpleGraph (Fin 2)).adjEigenvalues 0 +
      (⊤ : SimpleGraph (Fin 2)).adjEigenvalues 1 = 0 := by
    have h := (⊤ : SimpleGraph (Fin 2)).sum_adjEigenvalues_eq_zero
    rw [huniv, Finset.sum_pair (by decide)] at h
    exact h
  have hsq : (⊤ : SimpleGraph (Fin 2)).adjEigenvalues 0 ^ 2 +
      (⊤ : SimpleGraph (Fin 2)).adjEigenvalues 1 ^ 2 = 2 := by
    have htr := (⊤ : SimpleGraph (Fin 2)).sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
    have he : #(⊤ : SimpleGraph (Fin 2)).edgeFinset = 1 := by decide
    rw [huniv, Finset.sum_pair (by decide), he] at htr
    simpa using htr
  have hanti : (⊤ : SimpleGraph (Fin 2)).adjEigenvalues 1 ≤
      (⊤ : SimpleGraph (Fin 2)).adjEigenvalues 0 :=
    (⊤ : SimpleGraph (Fin 2)).adjEigenvalues_antitone (by decide : (0 : Fin 2) ≤ 1)
  have h0 : (⊤ : SimpleGraph (Fin 2)).adjEigenvalues 0 = 1 := by nlinarith
  have h1 : (⊤ : SimpleGraph (Fin 2)).adjEigenvalues 1 = -1 := by linarith
  simp only [selfLoopAdjEigenvalues_univ, h0, h1]
  norm_num

end Witnesses

end Papers.arxiv_2509_17035
