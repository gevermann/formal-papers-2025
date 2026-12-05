module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton Sawczuk, Edinah Gnang, "Two Proofs
   of the Hamiltonian Cycle Identity", arXiv:2510.02473 (v1), https://arxiv.org/abs/2510.02473v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import PaperLib.LinearAlgebra.Matrix.CyclicPermanent
public import PaperLib.LinearAlgebra.Permanent.Glynn
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.LinearAlgebra.Matrix.Minor

/-!
# Definitions and Functional Graph Constructions

Core definitions and combinatorial characterizations from Sawczuk and Gnang, *Two Proofs of the
Hamiltonian Cycle Identity* (`arXiv:2510.02473v1`): generic matrix entries, edge monomials,
functional directed graphs and out-degree / in-degree characterizations, symbolic listings, the
Hamiltonian cycle set and polynomial (`Matrix.cyclicSum`), rooted functional trees (`treePoly`),
functional Hamiltonian paths (`hamPathPoly`), and rectangular permanents (`rectPermanent`).

In `main.tex:619–624`, the Hamiltonian path polynomial $P_{HP_n}(A)$ is used without a separate
numbered `Definition` block; it is defined here as `hamPathPoly`, matching the symbolic listing of
functional $(i, j)$-paths described in `main.tex:635–638`. In `main.tex:153`, functions
$[n] \to [n]$, functional graphs on $[n]$, and degree-$n$ edge monomials are placed in explicit
set-level bijection via `functionalDigraphEquiv` and `edgeMonomialEquiv`.

## Main declarations

- `Papers.arxiv_2510_02473.genericMatrix`, `Papers.arxiv_2510_02473.edgeWeight`,
  `Papers.arxiv_2510_02473.edgeMonomial`, `Papers.arxiv_2510_02473.edgeMonomial_injective`,
  `Papers.arxiv_2510_02473.edgeMonomialEquiv`
- `Papers.arxiv_2510_02473.functionalDigraph`, `Papers.arxiv_2510_02473.IsFunctionalGraph`,
  `Papers.arxiv_2510_02473.functionalDigraphEquiv`,
  `Papers.arxiv_2510_02473.bijective_iff_inDegree_eq_one`
- `Papers.arxiv_2510_02473.symbolicListing`, `Papers.arxiv_2510_02473.symbolicListingPoly`,
  `Papers.arxiv_2510_02473.hamCycleSet`,
  `Papers.arxiv_2510_02473.isSpanningCycle_iff_orbitCount_eq_one`,
  `Papers.arxiv_2510_02473.cyclicSum_eq_symbolicListing`,
  `Papers.arxiv_2510_02473.permanent_eq_symbolicListing`
- `Papers.arxiv_2510_02473.IsFunctionalTreeRootedAt`,
  `Papers.arxiv_2510_02473.IsFunctionalTree`,
  `Papers.arxiv_2510_02473.functionalTreeRootedSet`,
  `Papers.arxiv_2510_02473.functionalTreeSet`, `Papers.arxiv_2510_02473.treePoly`,
  `Papers.arxiv_2510_02473.IsFunctionalPathFromTo`,
  `Papers.arxiv_2510_02473.IsFunctionalPath`,
  `Papers.arxiv_2510_02473.functionalPathFromToSet`,
  `Papers.arxiv_2510_02473.functionalPathSet`, `Papers.arxiv_2510_02473.hamPathPoly`,
  `Papers.arxiv_2510_02473.rectPermanent`

## Source correspondence

Corresponds to `main.tex` (lines 43–206, 274–279, and 619–638):
- Definition (`main.tex:43–49`): `hamCycleSet`, `isSpanningCycle_iff_orbitCount_eq_one`,
  `cyclicSum_eq_symbolicListing`
- Definition (`main.tex:103–113`) and Example (`main.tex:164–206`): `permanent_eq_symbolicListing`,
  `bijective_iff_inDegree_eq_one`
- Definition (`main.tex:144–146`): `functionalDigraph`, `IsFunctionalGraph`,
  `isFunctionalGraph_iff_exists_functionalDigraph`, `functionalDigraphEquiv`
- Definition (`main.tex:148–154`): `edgeWeight`, `edgeMonomial`, `edgeMonomial_injective`
- Definition (`main.tex:156–162`): `symbolicListing`, `symbolicListingPoly`,
  `eval_symbolicListingPoly`
- Section 2–3 graph families and rectangular permanents (`main.tex:274–279`, `619–638`, `661–669`):
  `IsFunctionalTreeRootedAt`, `IsFunctionalTree`, `functionalTreeRootedSet`, `functionalTreeSet`,
  `treePoly`, `IsFunctionalPathFromTo`, `IsFunctionalPath`, `functionalPathFromToSet`,
  `functionalPathSet`, `hamPathPoly`, `rectPermanent`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_02473

open Finset Function
open scoped Matrix

/-! ### Generic Matrix, Edge Weights, and Edge Monomials -/

section GenericAndMonomials

variable {ι R : Type*}

/-- Generic `ι × ι` matrix whose `(i, j)` entry is the indeterminate `MvPolynomial.X (i, j)`. -/
noncomputable def genericMatrix (ι R : Type*) [CommSemiring R] :
    Matrix ι ι (MvPolynomial (ι × ι) R) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

/-- Definitional expansion of `genericMatrix`. -/
theorem genericMatrix_def (ι R : Type*) [CommSemiring R] :
    genericMatrix ι R = Matrix.of fun i j ↦ MvPolynomial.X (i, j) := by rfl

@[simp, grind =]
theorem genericMatrix_apply (ι R : Type*) [CommSemiring R] (i j : ι) :
    genericMatrix ι R i j = MvPolynomial.X (i, j) := by rfl

/-- Evaluating `genericMatrix ι R` at the entries of `A : Matrix ι ι R` recovers `A`. -/
@[simp]
theorem map_eval_genericMatrix [CommSemiring R] (A : Matrix ι ι R) :
    (genericMatrix ι R).map (MvPolynomial.eval fun p : ι × ι ↦ A p.1 p.2) = A := by
  ext i j
  simp

/-- The matrix-entry weight `∏ i, A i (f i)` of a function `f : ι → ι` with respect to `A`. -/
def edgeWeight [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) (f : ι → ι) : R :=
  ∏ i : ι, A i (f i)

/-- Definitional expansion of `edgeWeight`. -/
theorem edgeWeight_def [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) (f : ι → ι) :
    edgeWeight A f = ∏ i : ι, A i (f i) := by rfl

/-- Ring homomorphisms commute with `edgeWeight`. -/
theorem map_edgeWeight [Fintype ι] [CommSemiring R] {S : Type*} [CommSemiring S]
    (φ : R →+* S) (A : Matrix ι ι R) (f : ι → ι) :
    φ (edgeWeight A f) = edgeWeight (A.map φ) f := by
  simp [edgeWeight_def, map_prod]

/-- The edge monomial `M_{G_f} = ∏ i, X (i, f i)` in `MvPolynomial (ι × ι) R`. -/
noncomputable def edgeMonomial (R : Type*) [Fintype ι] [CommSemiring R] (f : ι → ι) :
    MvPolynomial (ι × ι) R :=
  ∏ i : ι, MvPolynomial.X (i, f i)

/-- Definitional expansion of `edgeMonomial`. -/
theorem edgeMonomial_def (R : Type*) [Fintype ι] [CommSemiring R] (f : ι → ι) :
    edgeMonomial R f = ∏ i : ι, MvPolynomial.X (i, f i) := by rfl

/-- `edgeMonomial R f` coincides with `edgeWeight (genericMatrix ι R) f`. -/
theorem edgeMonomial_eq_edgeWeight (R : Type*) [Fintype ι] [CommSemiring R] (f : ι → ι) :
    edgeMonomial R f = edgeWeight (genericMatrix ι R) f := by rfl

/-- Evaluating `edgeMonomial R f` at the entries of `A` yields `edgeWeight A f`. -/
@[simp]
theorem eval_edgeMonomial [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) (f : ι → ι) :
    MvPolynomial.eval (fun p : ι × ι ↦ A p.1 p.2) (edgeMonomial R f) = edgeWeight A f := by
  simp [edgeMonomial_def, edgeWeight_def]

/-- Multi-index exponent vector of the edge monomial `edgeMonomial R f`. -/
noncomputable def edgeExponent [Fintype ι] (f : ι → ι) : ι × ι →₀ ℕ :=
  ∑ i : ι, Finsupp.single (i, f i) 1

/-- Definitional expansion of `edgeExponent`. -/
theorem edgeExponent_def [Fintype ι] (f : ι → ι) :
    edgeExponent f = ∑ i : ι, Finsupp.single (i, f i) 1 := by rfl

@[simp, grind =]
theorem edgeExponent_apply [Fintype ι] [DecidableEq ι] (f : ι → ι) (i j : ι) :
    edgeExponent f (i, j) = if f i = j then 1 else 0 := by
  rw [edgeExponent_def]
  change (Finsupp.applyAddHom (i, j)) (∑ k : ι, Finsupp.single (k, f k) 1) = _
  rw [map_sum]
  by_cases h : f i = j
  · subst h
    rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · simp
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki
      simp [Ne.symm h]
    · simp [hki]

/-- `edgeExponent` is injective on functions `ι → ι`. -/
theorem edgeExponent_injective [Fintype ι] :
    Function.Injective (edgeExponent (ι := ι)) := by
  classical
  intro f g hfg
  funext i
  have hi := congrArg (fun e : ι × ι →₀ ℕ ↦ e (i, f i)) hfg
  simp only [edgeExponent_apply, ↓reduceIte] at hi
  by_contra hne
  have h0 : (if g i = f i then (1 : ℕ) else 0) = 0 :=
    ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne)
  rw [h0] at hi
  exact one_ne_zero hi

/-- `edgeMonomial R f` is a single monomial at `edgeExponent f` with coefficient `1`. -/
theorem edgeMonomial_eq_monomial (R : Type*) [Fintype ι] [CommSemiring R]
    (f : ι → ι) :
    edgeMonomial R f = MvPolynomial.monomial (edgeExponent f) (1 : R) := by
  classical
  rw [edgeMonomial_def, edgeExponent_def]
  have hprod : ∀ s : Finset ι,
      (∏ i ∈ s, (MvPolynomial.X (i, f i) : MvPolynomial (ι × ι) R)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (i, f i) 1) (1 : R) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact hprod Finset.univ

/-- Over any commutative semiring, the coefficient of `edgeExponent g` in `edgeMonomial R f` is
`1` if `f = g` and `0` otherwise. -/
theorem coeff_edgeMonomial_eq_ite (R : Type*) [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (f g : ι → ι) :
    (edgeMonomial R f).coeff (edgeExponent g) = if f = g then 1 else 0 := by
  rw [edgeMonomial_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hfg : f = g
  · subst hfg; simp
  · have hne : edgeExponent f ≠ edgeExponent g := fun h ↦ hfg (edgeExponent_injective h)
    simp [hfg, hne]

/-- Over a nontrivial commutative semiring, `edgeMonomial R` is injective. -/
theorem edgeMonomial_injective (R : Type*) [Fintype ι] [CommSemiring R] [Nontrivial R] :
    Function.Injective (edgeMonomial R : (ι → ι) → MvPolynomial (ι × ι) R) := by
  classical
  intro f g hfg
  have hc := congrArg (fun p : MvPolynomial (ι × ι) R ↦ p.coeff (edgeExponent f)) hfg
  simp only [coeff_edgeMonomial_eq_ite, ↓reduceIte] at hc
  by_contra hne
  have h0 : (if g = f then (1 : R) else 0) = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne)
  rw [h0] at hc
  exact one_ne_zero hc

/-- Explicit equivalence between functions `ι → ι` and the range of `edgeMonomial R` over any
nontrivial commutative semiring (`main.tex:153`). -/
noncomputable def edgeMonomialEquiv (ι R : Type*) [Fintype ι] [CommSemiring R] [Nontrivial R] :
    (ι → ι) ≃ Set.range (edgeMonomial R : (ι → ι) → MvPolynomial (ι × ι) R) :=
  Equiv.ofInjective (edgeMonomial R) (edgeMonomial_injective R)

@[simp]
theorem edgeMonomialEquiv_apply [Fintype ι] [CommSemiring R] [Nontrivial R] (f : ι → ι) :
    (edgeMonomialEquiv ι R f).1 = edgeMonomial R f := by
  exact congrArg Subtype.val (Equiv.ofInjective_apply (edgeMonomial R) (edgeMonomial_injective R) f)

end GenericAndMonomials

/-! ### Functional Directed Graphs and Degree Characterizations -/

section FunctionalGraphs

variable {ι : Type*}

/-- The directed graph `G_f` of a function `f : ι → ι`, having arcs `(i, f i)`. -/
def functionalDigraph (f : ι → ι) : Digraph ι where
  Adj u v := f u = v

/-- Definitional expansion of `functionalDigraph`. -/
theorem functionalDigraph_def (f : ι → ι) :
    functionalDigraph f = ⟨fun u v ↦ f u = v⟩ := by rfl

@[simp, grind =]
theorem functionalDigraph_adj (f : ι → ι) (u v : ι) :
    (functionalDigraph f).Adj u v ↔ f u = v := by rfl

/-- `functionalDigraph` is injective on `ι → ι`. -/
theorem functionalDigraph_injective : Function.Injective (functionalDigraph (ι := ι)) := by
  intro f g hfg
  funext u
  have hu := congrFun₂ (congrArg Digraph.Adj hfg) u (f u)
  simp only [functionalDigraph_adj] at hu
  exact (hu.mp trivial).symm

/-- A directed graph on a finite vertex type `ι` is **functional** if every vertex has out-degree
`1`. -/
def IsFunctionalGraph [Fintype ι] (D : Digraph ι) : Prop :=
  ∀ u : ι, D.outDegree u = 1

/-- Definitional expansion of `IsFunctionalGraph`. -/
theorem isFunctionalGraph_def [Fintype ι] (D : Digraph ι) :
    IsFunctionalGraph D ↔ ∀ u : ι, D.outDegree u = 1 := by rfl

@[simp, grind =]
theorem isFunctionalGraph_iff [Fintype ι] {D : Digraph ι} :
    IsFunctionalGraph D ↔ ∀ u : ι, D.outDegree u = 1 := by rfl

/-- Every `functionalDigraph f` is a functional directed graph. -/
theorem isFunctionalGraph_functionalDigraph [Fintype ι] (f : ι → ι) :
    IsFunctionalGraph (functionalDigraph f) := by
  classical
  intro u
  rw [Digraph.outDegree_eq_card_filter]
  have hfilt : (Finset.univ.filter fun v : ι ↦ (functionalDigraph f).Adj u v) = {f u} := by
    ext v; simp [eq_comm]
  rw [hfilt, Finset.card_singleton]

/-- A finite directed graph is functional if and only if it equals `functionalDigraph f` for some
function `f : ι → ι`. -/
theorem isFunctionalGraph_iff_exists_functionalDigraph [Fintype ι] {D : Digraph ι} :
    IsFunctionalGraph D ↔ ∃ f : ι → ι, D = functionalDigraph f := by
  classical
  constructor
  · intro hD
    have hex : ∀ u : ι, ∃ v : ι, D.Adj u v ∧ ∀ w : ι, D.Adj u w → w = v := by
      intro u
      have hu := hD u
      rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one] at hu
      obtain ⟨v, hv⟩ := hu
      refine ⟨v, ?_, fun w hw ↦ ?_⟩
      · have : v ∈ Finset.univ.filter fun w ↦ D.Adj u w := hv ▸ Finset.mem_singleton_self v
        exact (Finset.mem_filter.mp this).2
      · have hw' : w ∈ ({v} : Finset ι) := hv ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
        exact Finset.mem_singleton.mp hw'
    refine ⟨fun u ↦ Classical.choose (hex u), ?_⟩
    ext u v
    have hu := Classical.choose_spec (hex u)
    rw [functionalDigraph_adj]
    exact ⟨fun huv ↦ (hu.2 v huv).symm, fun hfv ↦ hfv ▸ hu.1⟩
  · rintro ⟨f, rfl⟩
    exact isFunctionalGraph_functionalDigraph f

/-- Explicit equivalence between functions `ι → ι` and functional directed graphs on `ι`. -/
noncomputable def functionalDigraphEquiv (ι : Type*) [Fintype ι] :
    (ι → ι) ≃ {D : Digraph ι // IsFunctionalGraph D} where
  toFun f := ⟨functionalDigraph f, isFunctionalGraph_functionalDigraph f⟩
  invFun D := Classical.choose (isFunctionalGraph_iff_exists_functionalDigraph.mp D.2)
  left_inv f := functionalDigraph_injective <| by
    symm
    exact Classical.choose_spec
      (isFunctionalGraph_iff_exists_functionalDigraph.mp
        (isFunctionalGraph_functionalDigraph f))
  right_inv D := Subtype.ext <| by
    symm
    exact Classical.choose_spec (isFunctionalGraph_iff_exists_functionalDigraph.mp D.2)

@[simp]
theorem functionalDigraphEquiv_apply [Fintype ι] (f : ι → ι) :
    (functionalDigraphEquiv ι f).1 = functionalDigraph f := by rfl

/-- Applying `functionalDigraph` to `(functionalDigraphEquiv ι).symm D` recovers `D.1`. -/
@[simp]
theorem functionalDigraph_symm_apply [Fintype ι]
    (D : {D : Digraph ι // IsFunctionalGraph D}) :
    functionalDigraph ((functionalDigraphEquiv ι).symm D) = D.1 :=
  congrArg Subtype.val ((functionalDigraphEquiv ι).apply_symm_apply D)

/-- A function `f : ι → ι` on a finite type is bijective if and only if every vertex of
`functionalDigraph f` has in-degree `1`. -/
theorem bijective_iff_inDegree_eq_one [Fintype ι] (f : ι → ι) :
    Function.Bijective f ↔ ∀ v : ι, (functionalDigraph f).inDegree v = 1 := by
  classical
  have hin :
      ∀ v : ι, (functionalDigraph f).inDegree v = #(Finset.univ.filter fun u : ι ↦ f u = v) :=
    fun v ↦ by rw [Digraph.inDegree_eq_card_filter]; rfl
  simp_rw [hin]
  constructor
  · intro hf v
    obtain ⟨u, hu⟩ := hf.2 v
    refine Finset.card_eq_one.mpr ⟨u, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    · intro w hw
      exact hf.1 ((Finset.mem_filter.mp hw).2.trans hu.symm)
  · intro hdeg
    have hsurj : Function.Surjective f := fun v ↦ by
      have hv := hdeg v
      rw [Finset.card_eq_one] at hv
      obtain ⟨u, hu⟩ := hv
      have humem : u ∈ Finset.univ.filter fun w : ι ↦ f w = v :=
        hu ▸ Finset.mem_singleton_self u
      exact ⟨u, (Finset.mem_filter.mp humem).2⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

end FunctionalGraphs

/-! ### Symbolic Listings and Hamiltonian Cycle Set -/

section SymbolicListings

variable {ι R : Type*}

/-- Symbolic listing of a family `F : Finset (ι → ι)` evaluated at a matrix `A`. -/
def symbolicListing [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) (F : Finset (ι → ι)) : R :=
  ∑ f ∈ F, edgeWeight A f

/-- Definitional expansion of `symbolicListing`. -/
theorem symbolicListing_def [Fintype ι] [CommSemiring R] (A : Matrix ι ι R)
    (F : Finset (ι → ι)) :
    symbolicListing A F = ∑ f ∈ F, edgeWeight A f := by rfl

/-- Generic polynomial symbolic listing of `F : Finset (ι → ι)` in `MvPolynomial (ι × ι) R`. -/
noncomputable def symbolicListingPoly (R : Type*) [Fintype ι] [CommSemiring R]
    (F : Finset (ι → ι)) : MvPolynomial (ι × ι) R :=
  ∑ f ∈ F, edgeMonomial R f

/-- Definitional expansion of `symbolicListingPoly`. -/
theorem symbolicListingPoly_def (R : Type*) [Fintype ι] [CommSemiring R]
    (F : Finset (ι → ι)) :
    symbolicListingPoly R F = ∑ f ∈ F, edgeMonomial R f := by rfl

/-- Evaluating `symbolicListingPoly R F` at the entries of `A` yields `symbolicListing A F`. -/
@[simp]
theorem eval_symbolicListingPoly [Fintype ι] [CommSemiring R] (A : Matrix ι ι R)
    (F : Finset (ι → ι)) :
    MvPolynomial.eval (fun p : ι × ι ↦ A p.1 p.2) (symbolicListingPoly R F) =
      symbolicListing A F := by
  simp [symbolicListingPoly_def, symbolicListing_def, map_sum]

/-- The set `HC_n` of spanning-cycle permutations on `ι`. -/
def hamCycleSet (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Equiv.Perm ι) :=
  Finset.univ.filter Equiv.Perm.IsSpanningCycle

/-- Definitional expansion of `hamCycleSet`. -/
theorem hamCycleSet_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    hamCycleSet ι = Finset.univ.filter Equiv.Perm.IsSpanningCycle := by rfl

@[simp, grind =]
theorem mem_hamCycleSet_iff [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι} :
    σ ∈ hamCycleSet ι ↔ σ.IsSpanningCycle := by
  simp [hamCycleSet_def]

/-- On a finite type, `σ` is a spanning cycle if and only if `TauCeti.orbitCount σ = 1`. -/
theorem isSpanningCycle_iff_orbitCount_eq_one [Finite ι] (σ : Equiv.Perm ι) :
    σ.IsSpanningCycle ↔ TauCeti.orbitCount σ = 1 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Equiv.Perm.isSpanningCycle_iff_card_orbitQuotient_eq_one, TauCeti.orbitCount_def]
  have hfin : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι) :=
    Finite.of_surjective _ Quotient.mk_surjective
  have hcard :
      Fintype.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) ι) =
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Quotient.congr (Equiv.refl ι) fun x y ↦ ?_)
    exact Equiv.Perm.orbitRel_zpowers_iff σ x y
  rw [hcard]

/-- `A.cyclicSum` is the symbolic listing of `hamCycleSet ι`. -/
theorem cyclicSum_eq_symbolicListing [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Matrix ι ι R) :
    A.cyclicSum =
      symbolicListing A ((hamCycleSet ι).image (fun σ : Equiv.Perm ι ↦ (σ : ι → ι))) := by
  rw [Matrix.cyclicSum_def, symbolicListing_def, Finset.sum_image]
  · simp [hamCycleSet_def, edgeWeight_def]
  · intro σ₁ _ σ₂ _ h
    exact Equiv.coe_fn_injective h

/-- `A.permanent` is the symbolic listing of all bijections on `ι`. -/
theorem permanent_eq_symbolicListing [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Matrix ι ι R) :
    A.permanent =
      symbolicListing A (Finset.univ.filter (fun f : ι → ι ↦ Function.Bijective f)) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent, symbolicListing_def]
  refine Finset.sum_bij (fun σ _ ↦ (σ : ι → ι))
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
    (fun _ _ _ _ h ↦ Equiv.coe_fn_injective h)
    (fun f hf ↦ ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2, Finset.mem_univ _, rfl⟩)
    (fun σ _ ↦ by simp [edgeWeight_def])

end SymbolicListings

/-! ### Rooted Functional Trees, Functional Paths, and Rectangular Permanents -/

section TreesPathsAndRectPerm

variable {ι R : Type*}

/-- A function `f : ι → ι` is a **functional tree rooted at `r`** if `f r = r` and every vertex
reaches `r` under forward iteration of `f`. -/
def IsFunctionalTreeRootedAt (r : ι) (f : ι → ι) : Prop :=
  f r = r ∧ ∀ v : ι, ∃ k : ℕ, (f^[k]) v = r

/-- Definitional expansion of `IsFunctionalTreeRootedAt`. -/
theorem isFunctionalTreeRootedAt_def (r : ι) (f : ι → ι) :
    IsFunctionalTreeRootedAt r f ↔ f r = r ∧ ∀ v : ι, ∃ k : ℕ, (f^[k]) v = r := by rfl

@[simp, grind =]
theorem isFunctionalTreeRootedAt_iff (r : ι) (f : ι → ι) :
    IsFunctionalTreeRootedAt r f ↔ f r = r ∧ ∀ v : ι, ∃ k : ℕ, (f^[k]) v = r := by rfl

/-- A function `f : ι → ι` is a **rooted functional tree** if it is a functional tree rooted at
some vertex `r`. -/
def IsFunctionalTree (f : ι → ι) : Prop :=
  ∃ r : ι, IsFunctionalTreeRootedAt r f

/-- Definitional expansion of `IsFunctionalTree`. -/
theorem isFunctionalTree_def (f : ι → ι) :
    IsFunctionalTree f ↔ ∃ r : ι, IsFunctionalTreeRootedAt r f := by rfl

@[simp, grind =]
theorem isFunctionalTree_iff (f : ι → ι) :
    IsFunctionalTree f ↔ ∃ r : ι, IsFunctionalTreeRootedAt r f := by rfl

private lemma iterate_fixed {f : ι → ι} {r : ι} (hr : f r = r) (k : ℕ) :
    (f^[k]) r = r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hr]

/-- The root of a functional tree is unique. -/
theorem IsFunctionalTreeRootedAt.root_unique {f : ι → ι} {r₁ r₂ : ι}
    (h₁ : IsFunctionalTreeRootedAt r₁ f) (h₂ : IsFunctionalTreeRootedAt r₂ f) :
    r₁ = r₂ := by
  obtain ⟨k, hk⟩ := h₂.2 r₁
  rw [iterate_fixed h₁.1 k] at hk
  exact hk

/-- The finite set of functional trees `f : ι → ι` rooted at `r`. -/
noncomputable def functionalTreeRootedSet [Fintype ι] (r : ι) : Finset (ι → ι) :=
  let _ : DecidableEq ι := Classical.decEq ι
  @Finset.filter (ι → ι) (IsFunctionalTreeRootedAt r) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `functionalTreeRootedSet`. -/
theorem functionalTreeRootedSet_def [Fintype ι] (r : ι) :
    functionalTreeRootedSet r =
      let _ : DecidableEq ι := Classical.decEq ι
      @Finset.filter (ι → ι) (IsFunctionalTreeRootedAt r) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_functionalTreeRootedSet_iff [Fintype ι] {r : ι} {f : ι → ι} :
    f ∈ functionalTreeRootedSet r ↔ IsFunctionalTreeRootedAt r f := by
  rw [functionalTreeRootedSet_def]
  dsimp only
  exact ⟨fun h ↦ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).2,
    fun h ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨@Finset.mem_univ _ (let _ := Classical.decEq ι; Pi.instFintype) f, h⟩⟩

/-- The finite set of all rooted functional trees `f : ι → ι`. -/
noncomputable def functionalTreeSet (ι : Type*) [Fintype ι] : Finset (ι → ι) :=
  let _ : DecidableEq ι := Classical.decEq ι
  @Finset.filter (ι → ι) IsFunctionalTree (Classical.decPred _) Finset.univ

/-- Definitional expansion of `functionalTreeSet`. -/
theorem functionalTreeSet_def (ι : Type*) [Fintype ι] :
    functionalTreeSet ι =
      let _ : DecidableEq ι := Classical.decEq ι
      @Finset.filter (ι → ι) IsFunctionalTree (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_functionalTreeSet_iff [Fintype ι] {f : ι → ι} :
    f ∈ functionalTreeSet ι ↔ IsFunctionalTree f := by
  rw [functionalTreeSet_def]
  dsimp only
  exact ⟨fun h ↦ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).2,
    fun h ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨@Finset.mem_univ _ (let _ := Classical.decEq ι; Pi.instFintype) f, h⟩⟩

/-- The rooted-tree generating polynomial `P_{T_n}(A)` as the symbolic listing of
`functionalTreeSet ι`. -/
noncomputable def treePoly [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) : R :=
  symbolicListing A (functionalTreeSet ι)

/-- Definitional expansion of `treePoly`. -/
theorem treePoly_def [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    treePoly A = symbolicListing A (functionalTreeSet ι) := by rfl

/-- Sum expansion of `treePoly A` over `functionalTreeSet ι`. -/
theorem treePoly_eq_sum [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    treePoly A = ∑ f ∈ functionalTreeSet ι, edgeWeight A f := by rfl

/-- Decomposing `treePoly A` by the unique root `r : ι`. -/
theorem treePoly_eq_sum_roots [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    treePoly A = ∑ r : ι, ∑ f ∈ functionalTreeRootedSet r, edgeWeight A f := by
  classical
  rw [treePoly_eq_sum, ← Finset.sum_biUnion]
  · congr 1
    ext f
    simp [IsFunctionalTree]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
    exact (mem_functionalTreeRootedSet_iff.mp hf₁).root_unique
      (mem_functionalTreeRootedSet_iff.mp hf₂)

/-- A function `f : ι → ι` is a **functional `(i, j)`-path** if `f j = j` (self-loop at the
terminal vertex `j`) and every vertex appears along the forward orbit starting at `i`. -/
def IsFunctionalPathFromTo (i j : ι) (f : ι → ι) : Prop :=
  f j = j ∧ ∀ v : ι, ∃ k : ℕ, (f^[k]) i = v

/-- Definitional expansion of `IsFunctionalPathFromTo`. -/
theorem isFunctionalPathFromTo_def (i j : ι) (f : ι → ι) :
    IsFunctionalPathFromTo i j f ↔ f j = j ∧ ∀ v : ι, ∃ k : ℕ, (f^[k]) i = v := by rfl

@[simp, grind =]
theorem isFunctionalPathFromTo_iff (i j : ι) (f : ι → ι) :
    IsFunctionalPathFromTo i j f ↔ f j = j ∧ ∀ v : ι, ∃ k : ℕ, (f^[k]) i = v := by rfl

/-- Every functional `(i, j)`-path is a functional tree rooted at `j`. -/
theorem IsFunctionalPathFromTo.isFunctionalTreeRootedAt {i j : ι} {f : ι → ι}
    (hf : IsFunctionalPathFromTo i j f) : IsFunctionalTreeRootedAt j f := by
  refine ⟨hf.1, fun v ↦ ?_⟩
  obtain ⟨kv, hkv⟩ := hf.2 v
  obtain ⟨kj, hkj⟩ := hf.2 j
  by_cases hle : kv ≤ kj
  · refine ⟨kj - kv, ?_⟩
    rw [← hkv, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hkj]
  · have hge : kj ≤ kv := by omega
    rw [← hkv, ← Nat.sub_add_cancel hge, Function.iterate_add_apply, hkj,
      iterate_fixed hf.1 (kv - kj)]
    exact ⟨0, rfl⟩

/-- If `ι` is nontrivial and `f` is a functional `(i, j)`-path, then `i` has no preimage
under `f` (in particular, `i ≠ j`). -/
theorem IsFunctionalPathFromTo.not_exists_apply_eq [Nontrivial ι]
    {i j : ι} {f : ι → ι} (hf : IsFunctionalPathFromTo i j f) :
    ∀ u : ι, f u ≠ i := by
  intro u hu
  obtain ⟨k, hk⟩ := hf.2 u
  have hper : (f^[k + 1]) i = i := by
    rw [Function.iterate_succ_apply', hk, hu]
  have hmul : ∀ m : ℕ, (f^[m * (k + 1)]) i = i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
  obtain ⟨kj, hkj⟩ := hf.2 j
  have hji : j = i := by
    have hfix : (f^[kj * (k + 1)]) i = i := hmul kj
    have hge : kj ≤ kj * (k + 1) := Nat.le_mul_of_pos_right kj (Nat.succ_pos k)
    rw [← Nat.sub_add_cancel hge, Function.iterate_add_apply, hkj,
      iterate_fixed hf.1 _] at hfix
    exact hfix
  have hconst : ∀ v : ι, v = j := fun v ↦ by
    obtain ⟨kv, hkv⟩ := hf.2 v
    rw [← hkv, ← hji, iterate_fixed hf.1 kv]
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  exact hab ((hconst a).trans (hconst b).symm)

/-- Both endpoints `(i, j)` of a functional `(i, j)`-path are uniquely determined by `f`. -/
theorem IsFunctionalPathFromTo.eq_of_eq {i₁ j₁ i₂ j₂ : ι} {f : ι → ι}
    (h₁ : IsFunctionalPathFromTo i₁ j₁ f) (h₂ : IsFunctionalPathFromTo i₂ j₂ f) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ :=
    h₁.isFunctionalTreeRootedAt.root_unique h₂.isFunctionalTreeRootedAt
  refine ⟨?_, hj⟩
  rcases subsingleton_or_nontrivial ι with _ | _
  · exact Subsingleton.elim i₁ i₂
  · obtain ⟨k, hk⟩ := h₁.2 i₂
    cases k with
    | zero => exact hk
    | succ k' =>
      rw [Function.iterate_succ_apply'] at hk
      exact False.elim (h₂.not_exists_apply_eq ((f^[k']) i₁) hk)

/-- A function `f : ι → ι` is a **functional Hamiltonian path** if it is a functional
`(i, j)`-path for some pair of vertices `(i, j)`. -/
def IsFunctionalPath (f : ι → ι) : Prop :=
  ∃ i j : ι, IsFunctionalPathFromTo i j f

/-- Definitional expansion of `IsFunctionalPath`. -/
theorem isFunctionalPath_def (f : ι → ι) :
    IsFunctionalPath f ↔ ∃ i j : ι, IsFunctionalPathFromTo i j f := by rfl

@[simp, grind =]
theorem isFunctionalPath_iff (f : ι → ι) :
    IsFunctionalPath f ↔ ∃ i j : ι, IsFunctionalPathFromTo i j f := by rfl

/-- The finite set of functional `(i, j)`-paths `f : ι → ι`. -/
noncomputable def functionalPathFromToSet [Fintype ι] (i j : ι) : Finset (ι → ι) :=
  let _ : DecidableEq ι := Classical.decEq ι
  @Finset.filter (ι → ι) (IsFunctionalPathFromTo i j) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `functionalPathFromToSet`. -/
theorem functionalPathFromToSet_def [Fintype ι] (i j : ι) :
    functionalPathFromToSet i j =
      let _ : DecidableEq ι := Classical.decEq ι
      @Finset.filter (ι → ι) (IsFunctionalPathFromTo i j) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_functionalPathFromToSet_iff [Fintype ι] {i j : ι} {f : ι → ι} :
    f ∈ functionalPathFromToSet i j ↔ IsFunctionalPathFromTo i j f := by
  rw [functionalPathFromToSet_def]
  dsimp only
  exact ⟨fun h ↦ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).2,
    fun h ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨@Finset.mem_univ _ (let _ := Classical.decEq ι; Pi.instFintype) f, h⟩⟩

/-- The finite set of all functional Hamiltonian paths `f : ι → ι`. -/
noncomputable def functionalPathSet (ι : Type*) [Fintype ι] : Finset (ι → ι) :=
  let _ : DecidableEq ι := Classical.decEq ι
  @Finset.filter (ι → ι) IsFunctionalPath (Classical.decPred _) Finset.univ

/-- Definitional expansion of `functionalPathSet`. -/
theorem functionalPathSet_def (ι : Type*) [Fintype ι] :
    functionalPathSet ι =
      let _ : DecidableEq ι := Classical.decEq ι
      @Finset.filter (ι → ι) IsFunctionalPath (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_functionalPathSet_iff [Fintype ι] {f : ι → ι} :
    f ∈ functionalPathSet ι ↔ IsFunctionalPath f := by
  rw [functionalPathSet_def]
  dsimp only
  exact ⟨fun h ↦ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).2,
    fun h ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨@Finset.mem_univ _ (let _ := Classical.decEq ι; Pi.instFintype) f, h⟩⟩

/-- The Hamiltonian path polynomial `P_{HP_n}(A)` as the symbolic listing of
`functionalPathSet ι`. -/
noncomputable def hamPathPoly [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) : R :=
  symbolicListing A (functionalPathSet ι)

/-- Definitional expansion of `hamPathPoly`. -/
theorem hamPathPoly_def [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    hamPathPoly A = symbolicListing A (functionalPathSet ι) := by rfl

/-- Sum expansion of `hamPathPoly A` over `functionalPathSet ι`. -/
theorem hamPathPoly_eq_sum [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    hamPathPoly A = ∑ f ∈ functionalPathSet ι, edgeWeight A f := by rfl

/-- Decomposing `hamPathPoly A` as a sum over all ordered endpoint pairs `(i, j)`. -/
theorem hamPathPoly_eq_sum_pairs [Fintype ι] [CommSemiring R] (A : Matrix ι ι R) :
    hamPathPoly A =
      ∑ i : ι, ∑ j : ι, ∑ f ∈ functionalPathFromToSet i j, edgeWeight A f := by
  classical
  rw [hamPathPoly_eq_sum, ← Fintype.sum_prod_type', ← Finset.sum_biUnion]
  · congr 1
    ext f
    simp [IsFunctionalPath]
  · intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ hne ?_
    obtain ⟨hi, hj⟩ :=
      (mem_functionalPathFromToSet_iff.mp hf₁).eq_of_eq (mem_functionalPathFromToSet_iff.mp hf₂)
    exact Prod.ext hi hj

/-- Rectangular permanent `\per(A)_{R, C} = ∑_{b : R ≃ C} ∏_{r ∈ R} A_{r, b(r)}`. Notice this
automatically vanishes when `#R ≠ #C` and equals `(A.submatrix Subtype.val Subtype.val).permanent`
when `R = C`. -/
def rectPermanent [DecidableEq ι] [CommSemiring R] (A : Matrix ι ι R)
    (rowSet colSet : Finset ι) : R :=
  ∑ b : ↥rowSet ≃ ↥colSet, ∏ r : ↥rowSet, A r.1 (b r).1

/-- Definitional expansion of `rectPermanent`. -/
theorem rectPermanent_def [DecidableEq ι] [CommSemiring R] (A : Matrix ι ι R)
    (rowSet colSet : Finset ι) :
    rectPermanent A rowSet colSet =
      ∑ b : ↥rowSet ≃ ↥colSet, ∏ r : ↥rowSet, A r.1 (b r).1 := by rfl

/-- When `rowSet = colSet`, `rectPermanent A S S` coincides with the square submatrix permanent
`(A.submatrix Subtype.val Subtype.val).permanent`. -/
@[simp]
theorem rectPermanent_self [DecidableEq ι] [CommSemiring R] (A : Matrix ι ι R) (S : Finset ι) :
    rectPermanent A S S = (A.submatrix (Subtype.val : ↥S → ι) Subtype.val).permanent := by
  rw [rectPermanent_def, ← Matrix.permanent_transpose, Matrix.permanent]
  rfl

/-- Relating `rectPermanent` to `Matrix.permanent` of a reindexed square submatrix along
equivalences `eR : κ ≃ rowSet` and `eC : κ ≃ colSet`. -/
theorem rectPermanent_eq_submatrix_permanent {κ : Type*} [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] [CommSemiring R] (A : Matrix ι ι R) (rowSet colSet : Finset ι)
    (eR : κ ≃ ↥rowSet) (eC : κ ≃ ↥colSet) :
    rectPermanent A rowSet colSet =
      (A.submatrix (fun k ↦ (eR k).1) (fun k ↦ (eC k).1)).permanent := by
  rw [rectPermanent_def, ← Matrix.permanent_transpose, Matrix.permanent]
  refine (Equiv.sum_comp
    { toFun := fun σ : Equiv.Perm κ ↦ eR.symm.trans (σ.trans eC)
      invFun := fun b : ↥rowSet ≃ ↥colSet ↦ eR.trans (b.trans eC.symm)
      left_inv := fun σ ↦ by ext k; simp
      right_inv := fun b ↦ by ext r; simp }
    (fun b : ↥rowSet ≃ ↥colSet ↦ ∏ r : ↥rowSet, A r.1 (b r).1)).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact (Fintype.prod_equiv eR _ _ fun k ↦ by simp [Matrix.transpose_apply]).symm

/-- `rectPermanent A rowSet colSet` vanishes whenever `#rowSet ≠ #colSet`. -/
theorem rectPermanent_eq_zero_of_card_ne [DecidableEq ι] [CommSemiring R] (A : Matrix ι ι R)
    {rowSet colSet : Finset ι} (h : #rowSet ≠ #colSet) :
    rectPermanent A rowSet colSet = 0 := by
  rw [rectPermanent_def]
  have hempty : IsEmpty (↥rowSet ≃ ↥colSet) :=
    ⟨fun e ↦ h (by simpa using Fintype.card_congr e)⟩
  simp

end TreesPathsAndRectPerm

end Papers.arxiv_2510_02473
