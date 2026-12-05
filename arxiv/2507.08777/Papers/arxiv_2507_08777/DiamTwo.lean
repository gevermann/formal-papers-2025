module
/- Source paper attribution (adapted work):
   Adapted from: Ha Thi Thu Hien and Thanh Vu,
   "Associated primes of the second power of closed neighborhood ideals of graphs",
   arXiv:2507.08777 (v1), https://arxiv.org/abs/2507.08777v1
   (DOI: 10.1142/S0219498827501878, J. Algebra Appl.).
   Copyright (c) 2025 Ha Thi Thu Hien and Thanh Vu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original authors or licensors is implied. -/

public import PaperLib.Combinatorics.SimpleGraph.VertexDiamCritical
public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
public import PaperLib.RingTheory.StanleyReisner.ClosedNeighborhood

/-!
# Associated Primes of Squared Closed Neighborhood Ideals for Graphs of Diameter at Most Two

Let $G$ be a finite simple graph on a vertex type `V` and `k` be a field, with closed neighborhood
ideal `G.closedNeighborhoodIdeal k` inside the multivariate polynomial ring `MvPolynomial V k` and
maximal homogeneous ideal `MvPolynomial.idealOfVars V k`.

We first recall the general coordinate-degree monomial colon criterion for associated primes of
monomial ideals and powers of squarefree monomial ideals (using `MvPolynomial.iDegree`), and
specialize it to `G.closedNeighborhoodIdeal k`, characterizing membership of coordinate prime
ideals `MvPolynomial.coordVarIdeal k T` in the associated primes of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t` and of `MvPolynomial.idealOfVars V k` in the
associated primes of `MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2` via squarefree monomial
colons.

Whenever `G` has extended diameter at most `2`, any squarefree monomial colon of
`G.closedNeighborhoodIdeal R ^ 2` attaining `MvPolynomial.idealOfVars V R` over a nontrivial
commutative semiring `R` necessarily has full variable support `U = Finset.univ`. Combining this
full-support rigidity with the closed-neighborhood intersection criterion for vertex
diameter-`2`-criticality proves that on a finite nontrivial vertex type (`|V| ≥ 2`), for any graph
`G` with `G.ediam ≤ 2` (or equivalently `G.Connected` and `G.diam ≤ 2`), the maximal homogeneous
ideal `MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2` if and only if `G.IsVertexDiamCritical 2`.
We instantiate both directions on `cycleGraph 5` (positive) and `cycleGraph 4` (negative).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2507_08777`:

- **General monomial-ideal and squarefree-power colon criteria**:
  - `isAssociatedPrime_coordVarIdeal_iff`
  - `mem_associatedPrimes_coordVarIdeal_iff`
  - `isAssociatedPrime_coordVarIdeal_pow_iff`
  - `mem_associatedPrimes_coordVarIdeal_pow_iff`
- **Closed-neighborhood specializations of the monomial colon criterion**:
  - `isAssociatedPrime_coordVarIdeal_closedNeighborhoodIdeal_pow_iff`
  - `mem_associatedPrimes_coordVarIdeal_closedNeighborhoodIdeal_pow_iff`
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff`
  - `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_iff`
- **Full-support colon rigidity under extended diameter at most `2`**:
  - `eq_univ_of_ediam_le_two_of_colon_closedNeighborhoodIdeal_sq`
- **Characterization of maximal associated primes at diameter at most `2`**:
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two`
  - `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two`
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_diam_le_two`
  - `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_diam_le_two`
- **Concrete cycle benchmarks**:
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_five`
  - `not_isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_four`

## Source correspondence

Corresponds to `associatedPrimes_closedNeighborhood.tex`
(`arXiv:2507.08777v1`), with all paper declarations below in `namespace Papers.arxiv_2507_08777`:
- `\label{lem_quotient}` (general monomial-ideal and squarefree-power forms from
  `MvPolynomial.IsMonomialIdeal.isAssociatedPrime_coordVarIdeal_iff` and
  `MvPolynomial.IsSquarefreeMonomialIdeal.isAssociatedPrime_coordVarIdeal_pow_iff`, together with
  closed-neighborhood ideal specializations):
  - `isAssociatedPrime_coordVarIdeal_iff`
  - `mem_associatedPrimes_coordVarIdeal_iff`
  - `isAssociatedPrime_coordVarIdeal_pow_iff`
  - `mem_associatedPrimes_coordVarIdeal_pow_iff`
  - `isAssociatedPrime_coordVarIdeal_closedNeighborhoodIdeal_pow_iff`
  - `mem_associatedPrimes_coordVarIdeal_closedNeighborhoodIdeal_pow_iff`
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff`
  - `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_iff`
- `\label{thm_diam_2}` (including the full-support colon step in its proof):
  - `eq_univ_of_ediam_le_two_of_colon_closedNeighborhoodIdeal_sq`
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two`
  - `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two`
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_diam_le_two`
  - `mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_diam_le_two`
  - `isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_five`
  - `not_isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_four`

## Formalization Notes

In `arXiv:2507.08777v1`, `\label{thm_diam_2}` states without a vertex-count bound that for a simple
graph $G$ of diameter at most $2$, $\mathfrak{m}$ is an associated prime of $S / NI(G)^2$ if and
only if $G$ is vertex diameter-$2$-critical. On a single vertex ($|V| = 1$, $G = K_1$), one has
$\mathrm{diam}(K_1) = 0 \le 2$, $NI(K_1) = (x_1)$, and $(NI(K_1)^2 : x_1) = (x_1^2 : x_1) = (x_1)
= \mathfrak{m}$, so $\mathfrak{m} \in \mathrm{Ass}(S / NI(K_1)^2)$, whereas $K_1$ has diameter $0$
and empty vertex-deleted subgraphs and is therefore not vertex diameter-$2$-critical. Requiring
`[Nontrivial V]` ($|V| \ge 2$) supplies the exact sharp hypothesis for `\label{thm_diam_2}`.
-/

public section

namespace Papers.arxiv_2507_08777

open SimpleGraph

/-! ### 1. Monomial Colon Criteria for Monomial Ideals and `closedNeighborhoodIdeal` -/

section ColonCriteria

variable {V k : Type*} [Field k] [Finite V]

/-- Over a field `k` and a finite variable type `V`, for any monomial ideal
`I : Ideal (MvPolynomial V k)` and `T : Set V`, the coordinate prime ideal
`MvPolynomial.coordVarIdeal k T` is an associated prime of `MvPolynomial V k ⧸ I` if and only if
there exists a monomial exponent `α : V →₀ ℕ` with `α v < MvPolynomial.iDegree I v` for all
`v ∈ T` whose colon against `I` equals `MvPolynomial.coordVarIdeal k T`. -/
theorem isAssociatedPrime_coordVarIdeal_iff
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) (T : Set V) :
    MvPolynomial.coordVarIdeal k T ∈
        associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) ↔
      ∃ α : V →₀ ℕ, (∀ v ∈ T, α v < MvPolynomial.iDegree I v) ∧
        I.colon ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) =
          MvPolynomial.coordVarIdeal k T :=
  hI.isAssociatedPrime_coordVarIdeal_iff T

/-- Ideal-level form of `Papers.arxiv_2507_08777.isAssociatedPrime_coordVarIdeal_iff` for
`I.associatedPrimes`. -/
theorem mem_associatedPrimes_coordVarIdeal_iff
    {I : Ideal (MvPolynomial V k)} (hI : MvPolynomial.IsMonomialIdeal I) (T : Set V) :
    MvPolynomial.coordVarIdeal k T ∈ I.associatedPrimes ↔
      ∃ α : V →₀ ℕ, (∀ v ∈ T, α v < MvPolynomial.iDegree I v) ∧
        I.colon ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) =
          MvPolynomial.coordVarIdeal k T :=
  hI.mem_associatedPrimes_coordVarIdeal_iff T

/-- Over a field `k` and a finite variable type `V`, for any squarefree monomial ideal
`J : Ideal (MvPolynomial V k)`, `t : ℕ`, and `T : Set V`, the coordinate prime ideal
`MvPolynomial.coordVarIdeal k T` is an associated prime of `MvPolynomial V k ⧸ J ^ t` if and only
if there exists a monomial exponent `α : V →₀ ℕ` with `α v < t` for all `v ∈ T` whose colon against
`J ^ t` equals `MvPolynomial.coordVarIdeal k T`. -/
theorem isAssociatedPrime_coordVarIdeal_pow_iff
    {J : Ideal (MvPolynomial V k)} (hJ : MvPolynomial.IsSquarefreeMonomialIdeal J)
    (t : ℕ) (T : Set V) :
    MvPolynomial.coordVarIdeal k T ∈
        associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ t) ↔
      ∃ α : V →₀ ℕ, (∀ v ∈ T, α v < t) ∧
        (J ^ t).colon ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) =
          MvPolynomial.coordVarIdeal k T :=
  hJ.isAssociatedPrime_coordVarIdeal_pow_iff t T

/-- Ideal-level form of `Papers.arxiv_2507_08777.isAssociatedPrime_coordVarIdeal_pow_iff` for
`(J ^ t).associatedPrimes`. -/
theorem mem_associatedPrimes_coordVarIdeal_pow_iff
    {J : Ideal (MvPolynomial V k)} (hJ : MvPolynomial.IsSquarefreeMonomialIdeal J)
    (t : ℕ) (T : Set V) :
    MvPolynomial.coordVarIdeal k T ∈ (J ^ t).associatedPrimes ↔
      ∃ α : V →₀ ℕ, (∀ v ∈ T, α v < t) ∧
        (J ^ t).colon ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) =
          MvPolynomial.coordVarIdeal k T :=
  hJ.mem_associatedPrimes_coordVarIdeal_pow_iff t T

/-- Over a field `k` and a finite vertex type `V`, for any `G : SimpleGraph V`, `t : ℕ`, and
`T : Set V`, the coordinate prime ideal `MvPolynomial.coordVarIdeal k T` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t` if and only if there exists a monomial
exponent `α : V →₀ ℕ` with `α v < t` for all `v ∈ T` whose colon against
`G.closedNeighborhoodIdeal k ^ t` equals `MvPolynomial.coordVarIdeal k T`. -/
theorem isAssociatedPrime_coordVarIdeal_closedNeighborhoodIdeal_pow_iff
    (G : SimpleGraph V) (t : ℕ) (T : Set V) :
    MvPolynomial.coordVarIdeal k T ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ t) ↔
      ∃ α : V →₀ ℕ, (∀ v ∈ T, α v < t) ∧
        (G.closedNeighborhoodIdeal k ^ t).colon
          ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) =
            MvPolynomial.coordVarIdeal k T :=
  (G.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal k).isAssociatedPrime_coordVarIdeal_pow_iff
    t T

/-- Ideal-level form of
`Papers.arxiv_2507_08777.isAssociatedPrime_coordVarIdeal_closedNeighborhoodIdeal_pow_iff` for
`(G.closedNeighborhoodIdeal k ^ t).associatedPrimes`. -/
theorem mem_associatedPrimes_coordVarIdeal_closedNeighborhoodIdeal_pow_iff
    (G : SimpleGraph V) (t : ℕ) (T : Set V) :
    MvPolynomial.coordVarIdeal k T ∈ (G.closedNeighborhoodIdeal k ^ t).associatedPrimes ↔
      ∃ α : V →₀ ℕ, (∀ v ∈ T, α v < t) ∧
        (G.closedNeighborhoodIdeal k ^ t).colon
          ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) =
            MvPolynomial.coordVarIdeal k T :=
  (G.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal k).mem_associatedPrimes_coordVarIdeal_pow_iff
    t T

/-- Over a field `k` and a finite vertex type `V`, the maximal homogeneous ideal
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2` if and only if there exists a finite vertex
subset `U : Finset V` such that
`(G.closedNeighborhoodIdeal k ^ 2).colon {MvPolynomial.squarefreeMonomial k U} =
  MvPolynomial.idealOfVars V k`. -/
theorem isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff (G : SimpleGraph V) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2) ↔
      ∃ U : Finset V,
        (G.closedNeighborhoodIdeal k ^ 2).colon
          ({MvPolynomial.squarefreeMonomial k U} : Set (MvPolynomial V k)) =
            MvPolynomial.idealOfVars V k :=
  (G.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal k).isAssociatedPrime_idealOfVars_sq_iff

/-- Ideal-level form of
`Papers.arxiv_2507_08777.isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff` for
`(G.closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_iff (G : SimpleGraph V) :
    MvPolynomial.idealOfVars V k ∈ (G.closedNeighborhoodIdeal k ^ 2).associatedPrimes ↔
      ∃ U : Finset V,
        (G.closedNeighborhoodIdeal k ^ 2).colon
          ({MvPolynomial.squarefreeMonomial k U} : Set (MvPolynomial V k)) =
            MvPolynomial.idealOfVars V k :=
  (G.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal k).mem_associatedPrimes_idealOfVars_sq_iff

end ColonCriteria

/-! ### 2. Full-Support Colon Rigidity at Extended Diameter at Most `2` -/

section FullSupportColon

variable {V R : Type*} [CommSemiring R] [Nontrivial R] [Fintype V]

/-- Over a nontrivial commutative semiring `R` and `[Fintype V]`, if `G : SimpleGraph V` satisfies
`G.ediam ≤ 2` and `(G.closedNeighborhoodIdeal R ^ 2).colon {MvPolynomial.squarefreeMonomial R U} =
MvPolynomial.idealOfVars V R`, then `U = Finset.univ`. -/
theorem eq_univ_of_ediam_le_two_of_colon_closedNeighborhoodIdeal_sq
    {G : SimpleGraph V} (hd : G.ediam ≤ 2) {U : Finset V}
    (hcol : (G.closedNeighborhoodIdeal R ^ 2).colon
      ({MvPolynomial.squarefreeMonomial R U} : Set (MvPolynomial V R)) =
        MvPolynomial.idealOfVars V R) :
    U = Finset.univ := by
  obtain ⟨_, _, hnotMem⟩ := colon_singleton_squarefreeMonomial_eq_idealOfVars_iff.mp hcol
  rw [Finset.eq_univ_iff_forall]
  intro j
  by_contra hj
  obtain ⟨u, v, hdisj, _⟩ := hnotMem j hj
  obtain ⟨w, hw⟩ := ediam_le_two_iff_not_disjoint_closedNeighborSet.mp hd u v
  exact Set.disjoint_left.mp hdisj hw.1 hw.2

end FullSupportColon

/-! ### 3. Diameter-at-Most-`2` Characterization via Vertex-Diameter-`2`-Criticality -/

section DiamTwoCharacterization

private lemma ne_of_ediam_le_two_of_inter_closedNeighborSet_eq_singleton
    {V : Type*} [Nontrivial V] {G : SimpleGraph V} (hd : G.ediam ≤ 2) {u v i : V}
    (hint : G.closedNeighborSet u ∩ G.closedNeighborSet v = {i}) :
    u ≠ i ∧ v ≠ i := by
  have hi_mem : i ∈ G.closedNeighborSet u ∩ G.closedNeighborSet v :=
    hint ▸ Set.mem_singleton i
  by_cases hui : u = i
  · subst hui
    by_cases hvi : v = u
    · subst hvi
      have hnbhd : G.closedNeighborSet v = {v} := by
        simpa only [Set.inter_self] using hint
      obtain ⟨y, hyv⟩ := exists_ne v
      obtain ⟨w, hwv, hwy⟩ := ediam_le_two_iff_not_disjoint_closedNeighborSet.mp hd v y
      have hwv_eq : w = v := Set.mem_singleton_iff.mp (hnbhd ▸ hwv)
      subst hwv_eq
      have hadj : G.Adj y w := ((G.mem_closedNeighborSet y w).mp hwy).resolve_left (Ne.symm hyv)
      have hy_mem : y ∈ G.closedNeighborSet w := Or.inr hadj.symm
      exact False.elim (hyv (Set.mem_singleton_iff.mp (hnbhd ▸ hy_mem)))
    · have hadj : G.Adj v u :=
        ((G.mem_closedNeighborSet v u).mp hi_mem.2).resolve_left (Ne.symm hvi)
      have hv_mem : v ∈ G.closedNeighborSet u ∩ G.closedNeighborSet v :=
        ⟨Or.inr hadj.symm, G.self_mem_closedNeighborSet v⟩
      exact False.elim (hvi (Set.mem_singleton_iff.mp (hint ▸ hv_mem)))
  · refine ⟨hui, fun hvi ↦ ?_⟩
    subst hvi
    have hadj : G.Adj u v :=
      ((G.mem_closedNeighborSet u v).mp hi_mem.1).resolve_left (Ne.symm hui)
    have hu_mem : u ∈ G.closedNeighborSet u ∩ G.closedNeighborSet v :=
      ⟨G.self_mem_closedNeighborSet u, Or.inr hadj.symm⟩
    exact hui (Set.mem_singleton_iff.mp (hint ▸ hu_mem))

section FieldFiniteNontrivial

variable {V k : Type*} [Field k] [Finite V] [Nontrivial V]

/-- For a simple graph `G` on a finite nontrivial vertex type `V` with `G.ediam ≤ 2` and any field
`k`, the maximal homogeneous ideal `MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2` if and only if `G` is vertex
diameter-`2`-critical (`G.IsVertexDiamCritical 2`). -/
theorem isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two
    {G : SimpleGraph V} (hd : G.ediam ≤ 2) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2) ↔
      G.IsVertexDiamCritical 2 := by
  cases nonempty_fintype V
  rw [isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff G,
    isVertexDiamCritical_two_iff_closedNeighborSet]
  constructor
  · rintro ⟨U, hcol⟩
    have hU : U = Finset.univ := eq_univ_of_ediam_le_two_of_colon_closedNeighborhoodIdeal_sq hd hcol
    subst hU
    obtain ⟨_, hmem, _⟩ := colon_singleton_squarefreeMonomial_eq_idealOfVars_iff.mp hcol
    refine ⟨hd, fun x ↦ ?_⟩
    obtain ⟨u, v, hint, _⟩ := hmem x (Finset.mem_univ x)
    obtain ⟨hux, hvx⟩ := ne_of_ediam_le_two_of_inter_closedNeighborSet_eq_singleton hd hint
    exact ⟨u, v, hux, hvx, hint⟩
  · rintro ⟨_, hwit⟩
    refine ⟨Finset.univ, colon_singleton_squarefreeMonomial_eq_idealOfVars_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro u v hdisj _
      obtain ⟨w, hw⟩ := ediam_le_two_iff_not_disjoint_closedNeighborSet.mp hd u v
      exact Set.disjoint_left.mp hdisj hw.1 hw.2
    · intro i _
      obtain ⟨u, v, _, _, hint⟩ := hwit i
      exact ⟨u, v, hint, fun w _ ↦ Finset.mem_coe.mpr (Finset.mem_univ w)⟩
    · intro j hj
      exact False.elim (hj (Finset.mem_univ j))

/-- Ideal-level form of
`isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two` for
`(G.closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two
    {G : SimpleGraph V} (hd : G.ediam ≤ 2) :
    MvPolynomial.idealOfVars V k ∈ (G.closedNeighborhoodIdeal k ^ 2).associatedPrimes ↔
      G.IsVertexDiamCritical 2 := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two hd

/-- Connected integer-diameter form of
`isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two`: for a connected
simple graph `G` on a finite nontrivial vertex type `V` with `G.diam ≤ 2` and any field `k`,
`MvPolynomial.idealOfVars V k` is an associated prime of
`MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2` if and only if `G.IsVertexDiamCritical 2`. -/
theorem isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_diam_le_two
    {G : SimpleGraph V} (hconn : G.Connected) (hd : G.diam ≤ 2) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k)
          (MvPolynomial V k ⧸ G.closedNeighborhoodIdeal k ^ 2) ↔
      G.IsVertexDiamCritical 2 := by
  have hne_top : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  have hediam : G.ediam ≤ 2 := by
    rw [← G.natCast_diam_eq_ediam_iff.mpr hne_top]
    exact Nat.cast_le.mpr hd
  exact isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two hediam

/-- Ideal-level connected integer-diameter form of
`isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_diam_le_two` for
`(G.closedNeighborhoodIdeal k ^ 2).associatedPrimes`. -/
theorem mem_associatedPrimes_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_diam_le_two
    {G : SimpleGraph V} (hconn : G.Connected) (hd : G.diam ≤ 2) :
    MvPolynomial.idealOfVars V k ∈ (G.closedNeighborhoodIdeal k ^ 2).associatedPrimes ↔
      G.IsVertexDiamCritical 2 := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient]
  exact isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_diam_le_two hconn hd

end FieldFiniteNontrivial

end DiamTwoCharacterization

/-! ### 4. Concrete Cycle Benchmarks (`cycleGraph 5` and `cycleGraph 4`) -/

section CycleBenchmarks

private lemma ediam_cycleGraph_four_le_two : (cycleGraph 4).ediam ≤ 2 := by
  rw [ediam_le_two_iff_not_disjoint_closedNeighborSet]
  intro u v
  have hex : ∃ w : Fin 4, (w = u ∨ (cycleGraph 4).Adj u w) ∧
      (w = v ∨ (cycleGraph 4).Adj v w) := by
    revert u v; decide
  obtain ⟨w, hwu, hwv⟩ := hex
  exact ⟨w, hwu, hwv⟩

/-- Over any field `k`, the maximal homogeneous ideal `MvPolynomial.idealOfVars (Fin 5) k` is an
associated prime of `MvPolynomial (Fin 5) k ⧸ (cycleGraph 5).closedNeighborhoodIdeal k ^ 2`. -/
theorem isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_five
    (k : Type*) [Field k] :
    MvPolynomial.idealOfVars (Fin 5) k ∈
      associatedPrimes (MvPolynomial (Fin 5) k)
        (MvPolynomial (Fin 5) k ⧸ (cycleGraph 5).closedNeighborhoodIdeal k ^ 2) :=
  (isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two
    isVertexDiamCritical_two_cycleGraph_five.ediam_eq.le).mpr
      isVertexDiamCritical_two_cycleGraph_five

/-- Over any field `k`, the maximal homogeneous ideal `MvPolynomial.idealOfVars (Fin 4) k` is not
an associated prime of `MvPolynomial (Fin 4) k ⧸ (cycleGraph 4).closedNeighborhoodIdeal k ^ 2`. -/
theorem not_isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_cycleGraph_four
    (k : Type*) [Field k] :
    MvPolynomial.idealOfVars (Fin 4) k ∉
      associatedPrimes (MvPolynomial (Fin 4) k)
        (MvPolynomial (Fin 4) k ⧸ (cycleGraph 4).closedNeighborhoodIdeal k ^ 2) := by
  rw [isAssociatedPrime_idealOfVars_closedNeighborhoodIdeal_sq_iff_of_ediam_le_two
    ediam_cycleGraph_four_le_two]
  exact not_isVertexDiamCritical_two_cycleGraph_four

end CycleBenchmarks

end Papers.arxiv_2507_08777
