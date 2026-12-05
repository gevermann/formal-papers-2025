module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Clarke, Alexander Milner, "Computing
   all minimal Markov bases in Macaulay2", arXiv:2502.19031, https://arxiv.org/abs/2502.19031v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19031.FiberGraph
public import Papers.arxiv_2502_19031.Prufer

/-!
# Charalambous--Katsabekis--Thoma Structure Theorems for Minimal Markov Bases

This module formalizes the Charalambous--Katsabekis--Thoma structural theory of fiber-graph
connected components, Markov bases, minimal Markov bases, generating fibers, and $A$-degree
multiplicities for a configuration matrix $A \in \mathbb{Z}^{\kappa \times \iota}$ under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2502_19031.componentFinset`, `Papers.arxiv_2502_19031.FiberComp`,
  `Papers.arxiv_2502_19031.componentVertFinset`, `Papers.arxiv_2502_19031.FiberCompVert`:
  finite component and vertex-fiber carriers for each fiber graph $G_t$.
* `Papers.arxiv_2502_19031.pairCompGraph`,
  `Papers.arxiv_2502_19031.isMarkovBasis_iff_forall_pairCompGraph_connected`,
  `Papers.arxiv_2502_19031.isMinimalMarkovBasis_iff_fiber_trees`:
  the component-graph characterization of Markov bases and minimal Markov bases, yielding ring
  independence across all nontrivial commutative rings (`isMarkovBasis_ring_independent`,
  `isMinimalMarkovBasis_ring_independent`, `generatingFibers_ring_independent`,
  `indispensableSet_ring_independent`, `universalMarkovBasis_ring_independent`).
* `Papers.arxiv_2502_19031.mem_generatingFibers_iff_not_connected`,
  `Papers.arxiv_2502_19031.IsConfigMatrix.finite_generatingFibers`,
  `Papers.arxiv_2502_19031.generatingFiberFinset`,
  `Papers.arxiv_2502_19031.generatingFiberFinset_subset_of_isMarkovBasis`,
  `Papers.arxiv_2502_19031.generatingFiberFinset_subset_image_moveDeg`:
  disconnectedness characterization, finiteness, and Markov-basis upper bounds for generating
  fibers.
* `Papers.arxiv_2502_19031.ncard_minimalMarkovBasis_degSlice`,
  `Papers.arxiv_2502_19031.ncard_degSlice_eq_of_isMinimalMarkovBasis`,
  `Papers.arxiv_2502_19031.multiset_deg_eq_of_isMinimalMarkovBasis`:
  invariance of degree-slice cardinalities and of the multiset of $A$-degrees across all minimal
  Markov bases.

## Source correspondence

* `main.tex` (`arXiv:2502.19031v1`), Section 2 and Section 2.1
  (lines 231, 257), citing Charalambous--Katsabekis--Thoma [CKT07, Theorems 2.6 and 2.7]:
  component-tree characterization of minimal Markov bases, ring independence, characterization of
  generating fibers, and invariance of $A$-degree multiplicities and multisets.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_19031

variable {κ ι : Type*} [Fintype ι]

/-! ### 1. Finite Component and Generating-Fiber Carriers -/

section ComponentCarriers

/-- The set of connected components of `fiberGraph A t` is finite. -/
theorem finite_fiberGraph_connectedComponent {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (t : κ → ℤ) : Finite (fiberGraph A t).ConnectedComponent := by
  have _ : Finite (fiberSet A t) := (hA.finite_fiberSet t).to_subtype
  exact Finite.of_surjective (fiberGraph A t).connectedComponentMk Quot.mk_surjective

/-- The finite set of all connected components of the $t$-fiber graph `fiberGraph A t`. -/
@[expose] noncomputable def componentFinset {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (t : κ → ℤ) : Finset (fiberGraph A t).ConnectedComponent :=
  have _ : Finite (fiberGraph A t).ConnectedComponent :=
    finite_fiberGraph_connectedComponent hA t
  (Set.finite_univ : (Set.univ : Set (fiberGraph A t).ConnectedComponent).Finite).toFinset

/-- Definitional unfolding of `componentFinset`. -/
theorem componentFinset_def {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (t : κ → ℤ) :
    componentFinset hA t =
      (have _ : Finite (fiberGraph A t).ConnectedComponent :=
        finite_fiberGraph_connectedComponent hA t
      (Set.finite_univ : (Set.univ : Set (fiberGraph A t).ConnectedComponent).Finite).toFinset) :=
  rfl

/-- Every connected component of `fiberGraph A t` belongs to `componentFinset hA t`. -/
@[simp]
theorem mem_componentFinset {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (t : κ → ℤ)
    (C : (fiberGraph A t).ConnectedComponent) : C ∈ componentFinset hA t := by
  let _ : Finite (fiberGraph A t).ConnectedComponent := finite_fiberGraph_connectedComponent hA t
  rw [componentFinset_def]
  exact (Set.finite_univ : (Set.univ : Set _).Finite).mem_toFinset.mpr (Set.mem_univ C)

/-- The finite carrier type of connected components of the $t$-fiber graph `fiberGraph A t`. -/
abbrev FiberComp {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (t : κ → ℤ) : Type _ :=
  ↥(componentFinset hA t)

/-- The finite set of exponent vectors `u ∈ fiberFinset hA t` lying in a connected component `C`
of `fiberGraph A t`. -/
@[expose] noncomputable def componentVertFinset {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (t : κ → ℤ) (C : (fiberGraph A t).ConnectedComponent) : Finset (ι →₀ ℕ) := by
  classical
  exact (fiberFinset hA t).filter
    (fun u ↦ ∃ hu : u ∈ fiberSet A t, (fiberGraph A t).connectedComponentMk ⟨u, hu⟩ = C)

/-- Definitional unfolding of `componentVertFinset`. -/
theorem componentVertFinset_def {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (t : κ → ℤ)
    (C : (fiberGraph A t).ConnectedComponent) :
    componentVertFinset hA t C = (by
      classical
      exact (fiberFinset hA t).filter
        (fun u ↦ ∃ hu : u ∈ fiberSet A t,
          (fiberGraph A t).connectedComponentMk ⟨u, hu⟩ = C)) :=
  rfl

/-- Membership in `componentVertFinset hA t C` holds iff `u ∈ fiberSet A t` and its component
equals `C`. -/
@[simp, grind =]
theorem mem_componentVertFinset_iff {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (t : κ → ℤ)
    (C : (fiberGraph A t).ConnectedComponent) (u : ι →₀ ℕ) :
    u ∈ componentVertFinset hA t C ↔
      ∃ hu : u ∈ fiberSet A t, (fiberGraph A t).connectedComponentMk ⟨u, hu⟩ = C := by
  classical
  rw [componentVertFinset_def, Finset.mem_filter, mem_fiberFinset_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hu, hC⟩ ↦ ⟨mem_fiberSet_iff.mp hu, hu, hC⟩⟩

/-- Every connected component `C` of `fiberGraph A t` has a nonempty vertex finset. -/
theorem nonempty_componentVertFinset {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (t : κ → ℤ)
    (C : (fiberGraph A t).ConnectedComponent) : (componentVertFinset hA t C).Nonempty := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.mk_surjective C
  exact ⟨u, (mem_componentVertFinset_iff hA t _ u).mpr ⟨hu, rfl⟩⟩

/-- Distinct connected components of `fiberGraph A t` have disjoint vertex finsets. -/
theorem disjoint_componentVertFinset {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (t : κ → ℤ)
    {C₁ C₂ : (fiberGraph A t).ConnectedComponent} (h : C₁ ≠ C₂) :
    Disjoint (componentVertFinset hA t C₁) (componentVertFinset hA t C₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  obtain ⟨_, hc₁⟩ := (mem_componentVertFinset_iff hA t C₁ u).mp hu₁
  obtain ⟨_, hc₂⟩ := (mem_componentVertFinset_iff hA t C₂ u).mp hu₂
  exact h (hc₁.symm.trans hc₂)

/-- The disjoint union of `componentVertFinset hA t C` over `C ∈ componentFinset hA t` equals
`fiberFinset hA t`. -/
theorem biUnion_componentVertFinset_eq_fiberFinset {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (t : κ → ℤ) :
    (componentFinset hA t).biUnion (componentVertFinset hA t) = fiberFinset hA t := by
  ext u
  rw [Finset.mem_biUnion, mem_fiberFinset_iff]
  constructor
  · rintro ⟨C, _, huC⟩
    obtain ⟨hu, _⟩ := (mem_componentVertFinset_iff hA t C u).mp huC
    exact mem_fiberSet_iff.mp hu
  · intro hu
    have hmem : u ∈ fiberSet A t := mem_fiberSet_iff.mpr hu
    refine ⟨(fiberGraph A t).connectedComponentMk ⟨u, hmem⟩, mem_componentFinset hA t _, ?_⟩
    exact (mem_componentVertFinset_iff hA t _ u).mpr ⟨hmem, rfl⟩

/-- The cardinality of `fiberFinset hA t` is the sum of the component cardinalities. -/
theorem sum_card_componentVertFinset_eq_card_fiberFinset {A : Matrix κ ι ℤ}
    (hA : IsConfigMatrix A) (t : κ → ℤ) :
    ∑ C ∈ componentFinset hA t, (componentVertFinset hA t C).card = (fiberFinset hA t).card := by
  rw [← biUnion_componentVertFinset_eq_fiberFinset hA t, Finset.card_biUnion]
  intro C₁ _ C₂ _ hne
  exact disjoint_componentVertFinset hA t hne

/-- The finite type of exponent vectors belonging to a connected component `c : FiberComp hA t`. -/
abbrev FiberCompVert {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (t : κ → ℤ)
    (c : FiberComp hA t) : Type _ :=
  ↥(componentVertFinset hA t c.1)

/-- Every fiber component vertex type `FiberCompVert hA t c` is nonempty. -/
instance instNonemptyFiberCompVert {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (t : κ → ℤ)
    (c : FiberComp hA t) : Nonempty (FiberCompVert hA t c) :=
  (nonempty_componentVertFinset hA t c.1).to_subtype

/-- Vertices lying in distinct `FiberComp hA t` components have disjoint supports. -/
theorem disjoint_support_of_mem_componentVertFinset_ne {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {t : κ → ℤ} {c₁ c₂ : FiberComp hA t} (hne : c₁ ≠ c₂) {u v : ι →₀ ℕ}
    (hu : u ∈ componentVertFinset hA t c₁.1) (hv : v ∈ componentVertFinset hA t c₂.1) :
    Disjoint u.support v.support := by
  obtain ⟨hu', hc₁⟩ := (mem_componentVertFinset_iff hA t c₁.1 u).mp hu
  obtain ⟨hv', hc₂⟩ := (mem_componentVertFinset_iff hA t c₂.1 v).mp hv
  exact disjoint_support_of_connectedComponent_ne (u := ⟨u, hu'⟩) (v := ⟨v, hv'⟩)
    fun heq ↦ hne (Subtype.ext (hc₁.symm.trans (heq.trans hc₂)))

end ComponentCarriers

/-! ### 2. Charalambous--Katsabekis--Thoma Structure Theorems -/

section CKTTheory

/-- The component graph `pairCompGraph hA B t` on `FiberComp hA t`, joining two distinct connected
components `c₁ ≠ c₂` of `fiberGraph A t` whenever `B` contains a pair `s(u, v)` with
`u ∈ componentVertFinset hA t c₁.1` and `v ∈ componentVertFinset hA t c₂.1`. -/
@[expose] noncomputable def pairCompGraph {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (B : Set (Sym2 (ι →₀ ℕ))) (t : κ → ℤ) : SimpleGraph (FiberComp hA t) where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ∃ u ∈ componentVertFinset hA t c₁.1,
    ∃ v ∈ componentVertFinset hA t c₂.1, s(u, v) ∈ B
  symm := by
    refine ⟨fun c₁ c₂ ⟨hne, u, hu, v, hv, huv⟩ ↦ ⟨hne.symm, v, hv, u, hu, ?_⟩⟩
    rwa [Sym2.eq_swap]
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `pairCompGraph` adjacency. -/
@[simp, grind =]
theorem pairCompGraph_adj {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {B : Set (Sym2 (ι →₀ ℕ))}
    {t : κ → ℤ} {c₁ c₂ : FiberComp hA t} :
    (pairCompGraph hA B t).Adj c₁ c₂ ↔ c₁ ≠ c₂ ∧ ∃ u ∈ componentVertFinset hA t c₁.1,
      ∃ v ∈ componentVertFinset hA t c₂.1, s(u, v) ∈ B :=
  Iff.rfl

/-- `pairCompGraph hA · t` is monotone in `B`. -/
theorem pairCompGraph_mono {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {B₁ B₂ : Set (Sym2 (ι →₀ ℕ))} (hB : B₁ ⊆ B₂) (t : κ → ℤ) :
    pairCompGraph hA B₁ t ≤ pairCompGraph hA B₂ t := by
  intro c₁ c₂ ⟨hne, u, hu, v, hv, huv⟩
  exact ⟨hne, u, hu, v, hv, hB huv⟩

/-- Every pair `s(u, v)` connecting distinct `fiberGraph A t` components has disjoint supports
and `HasPairDeg A s(u, v) t`. -/
theorem disjoint_support_of_pairCompGraph_witness {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {t : κ → ℤ} {c₁ c₂ : FiberComp hA t} (hne : c₁ ≠ c₂) {u v : ι →₀ ℕ}
    (hu : u ∈ componentVertFinset hA t c₁.1) (hv : v ∈ componentVertFinset hA t c₂.1) :
    u ≠ v ∧ Disjoint u.support v.support ∧ HasPairDeg A s(u, v) t := by
  have hu' := ((mem_componentVertFinset_iff hA t c₁.1 u).mp hu).1
  have hv' := ((mem_componentVertFinset_iff hA t c₂.1 v).mp hv).1
  have hne_uv : u ≠ v := by
    intro heq
    subst heq
    exact Finset.disjoint_left.mp (disjoint_componentVertFinset hA t (fun h ↦ hne (Subtype.ext h)))
      hu hv
  exact ⟨hne_uv, disjoint_support_of_mem_componentVertFinset_ne hA hne hu hv,
    hasPairDeg_mk_iff.mpr ⟨mem_fiberSet_iff.mp hu', mem_fiberSet_iff.mp hv'⟩⟩

omit [Fintype ι] in
private noncomputable def monomialLiftComp (k : Type*) [CommSemiring k] {N : Type*}
    [AddCommMonoid N] [Module k N] (φ : (ι →₀ ℕ) → k →ₗ[k] N) : MvPolynomial ι k →ₗ[k] N where
  toFun p := Finsupp.lsum k φ p.coeff
  map_add' p q := map_add (Finsupp.lsum k φ) p.coeff q.coeff
  map_smul' r p := map_smul (Finsupp.lsum k φ) r p.coeff

omit [Fintype ι] in
@[simp]
private theorem monomialLiftComp_monomial (k : Type*) [CommSemiring k] {N : Type*}
    [AddCommMonoid N] [Module k N] (φ : (ι →₀ ℕ) → k →ₗ[k] N) (u : ι →₀ ℕ) (c : k) :
    monomialLiftComp k φ (MvPolynomial.monomial u c) = φ u c := by
  change Finsupp.lsum k φ (Finsupp.single u c) = φ u c
  simp

/-- Necessity half of the component-graph bridge lemma: if `binomialSpan k B = matrixToricIdeal k A`
over a nontrivial commutative ring `k` with `B ⊆ toricPairs A`, then `pairCompGraph hA B t` is
connected for every `t ∈ affineSemigroup A`. -/
theorem pairCompGraph_connected_of_binomialSpan_eq {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {B : Set (Sym2 (ι →₀ ℕ))} (hB : B ⊆ toricPairs A)
    (hspan : binomialSpan k B = matrixToricIdeal k A) {t : κ → ℤ}
    (ht : t ∈ affineSemigroup A) : (pairCompGraph hA B t).Connected := by
  classical
  let G := pairCompGraph hA B t
  let π : MvPolynomial ι k →ₗ[k] G.ConnectedComponent →₀ k :=
    monomialLiftComp k fun u ↦
      if h : u ∈ fiberSet A t then
        Finsupp.lsingle (G.connectedComponentMk
          ⟨(fiberGraph A t).connectedComponentMk ⟨u, h⟩, mem_componentFinset hA t _⟩)
      else 0
  have hπ_mon : ∀ (u : ι →₀ ℕ) (r : k), π (MvPolynomial.monomial u r) =
      if h : u ∈ fiberSet A t then
        Finsupp.single (G.connectedComponentMk
          ⟨(fiberGraph A t).connectedComponentMk ⟨u, h⟩, mem_componentFinset hA t _⟩) r
      else 0 := fun u r ↦ by
    change monomialLiftComp k _ (MvPolynomial.monomial u r) = _
    rw [monomialLiftComp_monomial]
    split_ifs <;> rfl
  have hπ_gen : ∀ a b : ι →₀ ℕ, s(a, b) ∈ B → ∀ g : MvPolynomial ι k,
      π (g * (MvPolynomial.monomial a 1 - MvPolynomial.monomial b 1)) = 0 := by
    intro a b hab g
    have hdeg : configMul A a = configMul A b := (mem_toricPairs_mk_iff.mp (hB hab)).2
    induction g using MvPolynomial.induction_on' with
    | monomial w r =>
      rw [mul_sub, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        mul_one, map_sub, hπ_mon, hπ_mon]
      have hiff : w + a ∈ fiberSet A t ↔ w + b ∈ fiberSet A t := by
        simp only [mem_fiberSet_iff, configMul_add, hdeg]
      by_cases hwa : w + a ∈ fiberSet A t
      · have hwb : w + b ∈ fiberSet A t := hiff.mp hwa
        simp only [hwa, hwb, ↓reduceDIte]
        by_cases hw0 : w = 0
        · subst hw0
          simp only [zero_add] at hwa hwb ⊢
          set c₁ : FiberComp hA t :=
            ⟨(fiberGraph A t).connectedComponentMk ⟨a, hwa⟩, mem_componentFinset hA t _⟩
          set c₂ : FiberComp hA t :=
            ⟨(fiberGraph A t).connectedComponentMk ⟨b, hwb⟩, mem_componentFinset hA t _⟩
          have hcc : G.connectedComponentMk c₁ = G.connectedComponentMk c₂ := by
            by_cases hc : c₁ = c₂
            · rw [hc]
            · apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
              refine ⟨hc, a, ?_, b, ?_, hab⟩
              · exact (mem_componentVertFinset_iff hA t c₁.1 a).mpr ⟨hwa, rfl⟩
              · exact (mem_componentVertFinset_iff hA t c₂.1 b).mpr ⟨hwb, rfl⟩
          rw [hcc, sub_self]
        · have hex : ∃ j : ι, 0 < w j := by
            by_contra h
            push Not at h
            apply hw0
            ext j
            exact Nat.eq_zero_of_le_zero (h j)
          obtain ⟨j, hj⟩ := hex
          have hcc_fg : (fiberGraph A t).connectedComponentMk ⟨w + a, hwa⟩ =
              (fiberGraph A t).connectedComponentMk ⟨w + b, hwb⟩ := by
            by_cases heq : (⟨w + a, hwa⟩ : fiberSet A t) = ⟨w + b, hwb⟩
            · rw [heq]
            · apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
              rw [fiberGraph_adj]
              refine ⟨heq, j, ?_, ?_⟩
              · rw [Finsupp.coe_add, Pi.add_apply]
                exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
              · rw [Finsupp.coe_add, Pi.add_apply]
                exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
          have hc_eq : (⟨(fiberGraph A t).connectedComponentMk ⟨w + a, hwa⟩,
              mem_componentFinset hA t _⟩ : FiberComp hA t) =
              ⟨(fiberGraph A t).connectedComponentMk ⟨w + b, hwb⟩,
                mem_componentFinset hA t _⟩ := Subtype.ext hcc_fg
          rw [hc_eq, sub_self]
      · simp [hwa, mt hiff.mpr hwa]
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
  have hπ_span : ∀ p ∈ binomialSpan k B, ∀ g : MvPolynomial ι k, π (g * p) = 0 := fun p hp ↦ by
    rw [binomialSpan_def] at hp
    refine Submodule.span_induction
      (by rintro _ ⟨a, b, hab, rfl⟩ g; exact hπ_gen a b hab g)
      (fun g ↦ by rw [mul_zero, map_zero])
      (fun x y _ _ hx hy g ↦ by rw [mul_add, map_add, hx g, hy g, add_zero])
      (fun r x _ hx g ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hx (g * r)) hp
  have hne : Nonempty (FiberComp hA t) := by
    obtain ⟨u, hu⟩ := nonempty_fiberSet_iff.mpr ht
    exact ⟨⟨(fiberGraph A t).connectedComponentMk ⟨u, hu⟩, mem_componentFinset hA t _⟩⟩
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  obtain ⟨u, hu⟩ := nonempty_componentVertFinset hA t c₁.1
  obtain ⟨v, hv⟩ := nonempty_componentVertFinset hA t c₂.1
  obtain ⟨hu', hc₁⟩ := (mem_componentVertFinset_iff hA t c₁.1 u).mp hu
  obtain ⟨hv', hc₂⟩ := (mem_componentVertFinset_iff hA t c₂.1 v).mp hv
  have hmem : MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial v 1 ∈ binomialSpan k B := by
    rw [hspan]
    exact monomial_sub_monomial_mem_matrixToricIdeal
      ((mem_fiberSet_iff.mp hu').trans (mem_fiberSet_iff.mp hv').symm)
  have hzero := hπ_span _ hmem 1
  rw [one_mul, map_sub, hπ_mon, hπ_mon] at hzero
  simp only [hu', hv', ↓reduceDIte, sub_eq_zero] at hzero
  have hreach := SimpleGraph.ConnectedComponent.exact
    (Finsupp.single_left_injective one_ne_zero hzero)
  have heq₁ : (⟨(fiberGraph A t).connectedComponentMk ⟨u, hu'⟩,
      mem_componentFinset hA t _⟩ : FiberComp hA t) = c₁ := Subtype.ext hc₁
  have heq₂ : (⟨(fiberGraph A t).connectedComponentMk ⟨v, hv'⟩,
      mem_componentFinset hA t _⟩ : FiberComp hA t) = c₂ := Subtype.ext hc₂
  rwa [heq₁, heq₂] at hreach

/-- Sufficiency half of the component-graph bridge lemma: if `B ⊆ toricPairs A` connects
`pairCompGraph hA B t` for every `t ∈ affineSemigroup A`, then `IsMarkovBasis k A B`. -/
theorem isMarkovBasis_of_forall_pairCompGraph_connected (k : Type*) [CommRing k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {B : Set (Sym2 (ι →₀ ℕ))} (hB : B ⊆ toricPairs A)
    (hconn : ∀ t ∈ affineSemigroup A, (pairCompGraph hA B t).Connected) :
    IsMarkovBasis k A B := by
  rw [isMarkovBasis_def]
  refine ⟨hB, le_antisymm ?_ ?_⟩
  · rw [binomialSpan_def, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    exact monomial_sub_monomial_mem_matrixToricIdeal (mem_toricPairs_mk_iff.mp (hB huv)).2
  · have hstep : ∀ n : ℕ, ∀ t ∈ affineSemigroup A, fiberMaxNorm hA t ≤ n →
        ∀ u v : fiberSet A t,
          MvPolynomial.monomial u.1 (1 : k) - MvPolynomial.monomial v.1 1 ∈ binomialSpan k B := by
      intro n
      induction n with
      | zero =>
        intro t ht hle u v
        have hsum_zero : ∑ j : ι, u.1 j = 0 :=
          Nat.le_zero.mp ((hA.sum_le_fiberMaxNorm u.2).trans hle)
        have hsum_zero' : ∑ j : ι, v.1 j = 0 :=
          Nat.le_zero.mp ((hA.sum_le_fiberMaxNorm v.2).trans hle)
        have hu0 : u.1 = 0 := by
          ext j
          exact Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
              hsum_zero.le)
        have hv0 : v.1 = 0 := by
          ext j
          exact Nat.eq_zero_of_le_zero
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
              hsum_zero'.le)
        rw [hu0, hv0, sub_self]
        exact Submodule.zero_mem _
      | succ n ih =>
        intro t ht hle u v
        have hsame : ∀ a b : fiberSet A t,
            (fiberGraph A t).connectedComponentMk a = (fiberGraph A t).connectedComponentMk b →
            MvPolynomial.monomial a.1 (1 : k) - MvPolynomial.monomial b.1 1 ∈ binomialSpan k B := by
          intro a b hab
          obtain ⟨W⟩ := SimpleGraph.ConnectedComponent.exact hab
          induction W with
          | nil => rw [sub_self]; exact Submodule.zero_mem _
          | @cons x y z hadj Wrest ihW =>
            have hxy : MvPolynomial.monomial x.1 (1 : k) - MvPolynomial.monomial y.1 1 ∈
                binomialSpan k B := by
              rw [fiberGraph_adj] at hadj
              obtain ⟨_, j, hxj, hyj⟩ := hadj
              let e : ι →₀ ℕ := Finsupp.single j 1
              have hlex : e ≤ x.1 := Finsupp.single_le_iff.mpr hxj
              have hley : e ≤ y.1 := Finsupp.single_le_iff.mpr hyj
              let x' : ι →₀ ℕ := x.1 - e
              let y' : ι →₀ ℕ := y.1 - e
              let s : κ → ℤ := t - configCols A j
              have hs_eq : t = s + configMul A e := by
                rw [configMul_single, one_smul, sub_add_cancel]
              have hx'_mem : x' ∈ fiberSet A s := by
                rw [mem_fiberSet_iff, eq_sub_iff_add_eq, ← one_smul ℕ (configCols A j),
                  ← configMul_single, ← configMul_add, tsub_add_cancel_of_le hlex]
                exact mem_fiberSet_iff.mp x.2
              have hy'_mem : y' ∈ fiberSet A s := by
                rw [mem_fiberSet_iff, eq_sub_iff_add_eq, ← one_smul ℕ (configCols A j),
                  ← configMul_single, ← configMul_add, tsub_add_cancel_of_le hley]
                exact mem_fiberSet_iff.mp y.2
              have hs_mem : s ∈ affineSemigroup A :=
                mem_affineSemigroup_iff.mpr ⟨x', mem_fiberSet_iff.mp hx'_mem⟩
              have he_ne : e ≠ 0 := Finsupp.single_ne_zero.mpr Nat.one_ne_zero
              have hnorm_lt : fiberMaxNorm hA s < fiberMaxNorm hA t :=
                hA.fiberMaxNorm_lt_of_add hs_mem he_ne hs_eq
              have hlower : MvPolynomial.monomial x' (1 : k) - MvPolynomial.monomial y' 1 ∈
                  binomialSpan k B :=
                ih s hs_mem (by omega) ⟨x', hx'_mem⟩ ⟨y', hy'_mem⟩
              have hmul : MvPolynomial.monomial x.1 (1 : k) - MvPolynomial.monomial y.1 1 =
                  MvPolynomial.monomial e 1 *
                    (MvPolynomial.monomial x' 1 - MvPolynomial.monomial y' 1) := by
                rw [mul_sub, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
                  mul_one, add_comm e x', add_comm e y', tsub_add_cancel_of_le hlex,
                  tsub_add_cancel_of_le hley]
              rw [hmul]
              exact Ideal.mul_mem_left _ _ hlower
            have htel : MvPolynomial.monomial x.1 (1 : k) - MvPolynomial.monomial z.1 1 =
                (MvPolynomial.monomial x.1 1 - MvPolynomial.monomial y.1 1) +
                  (MvPolynomial.monomial y.1 1 - MvPolynomial.monomial z.1 1) := by ring
            rw [htel]
            exact Submodule.add_mem _ hxy
              (ihW (SimpleGraph.ConnectedComponent.sound Wrest.reachable))
        let cu : FiberComp hA t :=
          ⟨(fiberGraph A t).connectedComponentMk u, mem_componentFinset hA t _⟩
        let cv : FiberComp hA t :=
          ⟨(fiberGraph A t).connectedComponentMk v, mem_componentFinset hA t _⟩
        obtain ⟨W⟩ := hconn t ht cu cv
        suffices ∀ (c₁ c₂ : FiberComp hA t) (_ : (pairCompGraph hA B t).Walk c₁ c₂),
            ∀ p ∈ componentVertFinset hA t c₁.1, ∀ q ∈ componentVertFinset hA t c₂.1,
              MvPolynomial.monomial p (1 : k) - MvPolynomial.monomial q 1 ∈ binomialSpan k B by
          exact this cu cv W u.1
            ((mem_componentVertFinset_iff hA t cu.1 u.1).mpr ⟨u.2, rfl⟩)
            v.1 ((mem_componentVertFinset_iff hA t cv.1 v.1).mpr ⟨v.2, rfl⟩)
        intro c₁ c₂ W'
        induction W' with
        | nil =>
          intro p hp q hq
          obtain ⟨hp', hcp⟩ := (mem_componentVertFinset_iff hA t _ p).mp hp
          obtain ⟨hq', hcq⟩ := (mem_componentVertFinset_iff hA t _ q).mp hq
          exact hsame ⟨p, hp'⟩ ⟨q, hq'⟩ (hcp.trans hcq.symm)
        | @cons c₁ c₂ c₃ hadj _ ihW =>
          intro p hp q hq
          obtain ⟨_, a, ha, b, hb, hab⟩ := hadj
          have hpa : MvPolynomial.monomial p (1 : k) - MvPolynomial.monomial a 1 ∈
              binomialSpan k B := by
            obtain ⟨hp', hcp⟩ := (mem_componentVertFinset_iff hA t c₁.1 p).mp hp
            obtain ⟨ha', hca⟩ := (mem_componentVertFinset_iff hA t c₁.1 a).mp ha
            exact hsame ⟨p, hp'⟩ ⟨a, ha'⟩ (hcp.trans hca.symm)
          have hab_mem : MvPolynomial.monomial a (1 : k) - MvPolynomial.monomial b 1 ∈
              binomialSpan k B :=
            monomial_sub_monomial_mem_binomialSpan hab
          have hbq : MvPolynomial.monomial b (1 : k) - MvPolynomial.monomial q 1 ∈
              binomialSpan k B := ihW b hb q hq
          have htel : MvPolynomial.monomial p (1 : k) - MvPolynomial.monomial q 1 =
              (MvPolynomial.monomial p 1 - MvPolynomial.monomial a 1) +
                ((MvPolynomial.monomial a 1 - MvPolynomial.monomial b 1) +
                  (MvPolynomial.monomial b 1 - MvPolynomial.monomial q 1)) := by ring
          rw [htel]
          exact Submodule.add_mem _ hpa (Submodule.add_mem _ hab_mem hbq)
    rw [matrixToricIdeal_eq_span_intKer, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    have htu : configMul A u ∈ affineSemigroup A := mem_affineSemigroup_iff.mpr ⟨u, rfl⟩
    have htv : v ∈ fiberSet A (configMul A u) :=
      mem_fiberSet_iff.mpr (vecDiff_mem_intKer_iff.mp huv).symm
    exact hstep (fiberMaxNorm hA (configMul A u)) (configMul A u) htu le_rfl
      ⟨u, mem_fiberSet_iff.mpr rfl⟩ ⟨v, htv⟩

/-- **Component-graph characterization of Markov bases**: over any nontrivial commutative ring
`k`, a subset `B ⊆ toricPairs A` is a Markov basis of `A` iff `pairCompGraph hA B t` is connected
for every `t ∈ affineSemigroup A`. -/
theorem isMarkovBasis_iff_forall_pairCompGraph_connected {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {B : Set (Sym2 (ι →₀ ℕ))} (hB : B ⊆ toricPairs A) :
    IsMarkovBasis k A B ↔ ∀ t ∈ affineSemigroup A, (pairCompGraph hA B t).Connected :=
  ⟨fun hMB _ ht ↦
      pairCompGraph_connected_of_binomialSpan_eq hA hB (isMarkovBasis_def k A B |>.mp hMB).2 ht,
   fun hconn ↦ isMarkovBasis_of_forall_pairCompGraph_connected k hA hB hconn⟩

/-- Ring independence of `IsMarkovBasis`: for any two nontrivial commutative rings `k₁` and `k₂`,
`B` is a Markov basis of `A` over `k₁` iff it is one over `k₂`. -/
theorem isMarkovBasis_ring_independent {k₁ k₂ : Type*} [CommRing k₁] [Nontrivial k₁]
    [CommRing k₂] [Nontrivial k₂] {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (B : Set (Sym2 (ι →₀ ℕ))) : IsMarkovBasis k₁ A B ↔ IsMarkovBasis k₂ A B := by
  constructor
  · intro hB
    have hsub := (isMarkovBasis_def k₁ A B).mp hB |>.1
    exact (isMarkovBasis_iff_forall_pairCompGraph_connected hA hsub).mpr
      ((isMarkovBasis_iff_forall_pairCompGraph_connected hA hsub).mp hB)
  · intro hB
    have hsub := (isMarkovBasis_def k₂ A B).mp hB |>.1
    exact (isMarkovBasis_iff_forall_pairCompGraph_connected hA hsub).mpr
      ((isMarkovBasis_iff_forall_pairCompGraph_connected hA hsub).mp hB)

/-- Ring independence of `IsMinimalMarkovBasis`. -/
theorem isMinimalMarkovBasis_ring_independent {k₁ k₂ : Type*} [CommRing k₁] [Nontrivial k₁]
    [CommRing k₂] [Nontrivial k₂] {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (B : Set (Sym2 (ι →₀ ℕ))) : IsMinimalMarkovBasis k₁ A B ↔ IsMinimalMarkovBasis k₂ A B := by
  rw [isMinimalMarkovBasis_iff, isMinimalMarkovBasis_iff]
  simp_rw [isMarkovBasis_ring_independent (k₁ := k₁) (k₂ := k₂) hA]

/-- Ring independence of `generatingFibers`. -/
theorem generatingFibers_ring_independent {k₁ k₂ : Type*} [CommRing k₁] [Nontrivial k₁]
    [CommRing k₂] [Nontrivial k₂] {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    generatingFibers k₁ A = generatingFibers k₂ A := by
  ext t
  rw [mem_generatingFibers_iff, mem_generatingFibers_iff]
  simp_rw [isMinimalMarkovBasis_ring_independent (k₁ := k₁) (k₂ := k₂) hA]

/-- Ring independence of `indispensableSet`. -/
theorem indispensableSet_ring_independent {k₁ k₂ : Type*} [CommRing k₁] [Nontrivial k₁]
    [CommRing k₂] [Nontrivial k₂] {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    indispensableSet k₁ A = indispensableSet k₂ A := by
  ext b
  rw [mem_indispensableSet_iff, mem_indispensableSet_iff]
  simp_rw [isMinimalMarkovBasis_ring_independent (k₁ := k₁) (k₂ := k₂) hA]

/-- Ring independence of `universalMarkovBasis`. -/
theorem universalMarkovBasis_ring_independent {k₁ k₂ : Type*} [CommRing k₁] [Nontrivial k₁]
    [CommRing k₂] [Nontrivial k₂] {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    universalMarkovBasis k₁ A = universalMarkovBasis k₂ A := by
  ext b
  rw [mem_universalMarkovBasis_iff, mem_universalMarkovBasis_iff]
  simp_rw [isMinimalMarkovBasis_ring_independent (k₁ := k₁) (k₂ := k₂) hA]

/-- Predicate asserting that `b : Sym2 (ι →₀ ℕ)` is a cross-component pair of `fiberGraph A t`,
i.e., `b = s(u, v)` for `u` and `v` in distinct `fiberGraph A t` components. -/
def IsCrossCompPair {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (b : Sym2 (ι →₀ ℕ))
    (t : κ → ℤ) : Prop :=
  ∃ c₁ c₂ : FiberComp hA t, c₁ ≠ c₂ ∧ ∃ u ∈ componentVertFinset hA t c₁.1,
    ∃ v ∈ componentVertFinset hA t c₂.1, b = s(u, v)

/-- Explicit unfolding of `IsCrossCompPair`. -/
theorem isCrossCompPair_def {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (b : Sym2 (ι →₀ ℕ))
    (t : κ → ℤ) :
    IsCrossCompPair hA b t ↔ ∃ c₁ c₂ : FiberComp hA t, c₁ ≠ c₂ ∧
      ∃ u ∈ componentVertFinset hA t c₁.1, ∃ v ∈ componentVertFinset hA t c₂.1, b = s(u, v) :=
  Iff.rfl

/-- Every `IsCrossCompPair hA b t` belongs to `toricPairs A`, has `HasPairDeg A b t`, and induces
a unique non-diagonal component edge `s(c₁, c₂) : Sym2 (FiberComp hA t)`. -/
theorem isCrossCompPair_spec {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {b : Sym2 (ι →₀ ℕ)}
    {t : κ → ℤ} (hb : IsCrossCompPair hA b t) :
    b ∈ toricPairs A ∧ HasPairDeg A b t ∧
      ∀ u₁ u₂ v₁ v₂ : ι →₀ ℕ, b = s(u₁, v₁) → b = s(u₂, v₂) →
        Disjoint u₁.support v₁.support := by
  obtain ⟨c₁, c₂, hne, u, hu, v, hv, rfl⟩ := hb
  obtain ⟨hne_uv, hdisj, hdeg⟩ := disjoint_support_of_pairCompGraph_witness hA hne hu hv
  refine ⟨mem_toricPairs_mk_iff.mpr ⟨hne_uv, ?_⟩, hdeg, fun u₁ u₂ v₁ v₂ h₁ h₂ ↦ ?_⟩
  · exact (hasPairDeg_mk_iff.mp hdeg).1.trans (hasPairDeg_mk_iff.mp hdeg).2.symm
  · rcases Sym2.eq_iff.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisj
    · exact hdisj.symm

/-- If `s(u, v) ∈ B` witnesses adjacency `(pairCompGraph hA B t).Adj c₁ c₂` and also
`IsCrossCompPair hA s(u, v) t'`, then `t' = t` and its component edge is `s(c₁, c₂)`. -/
theorem pairCompGraph_edge_unique {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {t : κ → ℤ}
    {c₁ c₂ c₁' c₂' : FiberComp hA t} {u u' v v' : ι →₀ ℕ}
    (hu : u ∈ componentVertFinset hA t c₁.1) (hv : v ∈ componentVertFinset hA t c₂.1)
    (hu' : u' ∈ componentVertFinset hA t c₁'.1) (hv' : v' ∈ componentVertFinset hA t c₂'.1)
    (heq : s(u, v) = s(u', v')) : s(c₁, c₂) = s(c₁', c₂') := by
  have hcomp_eq : ∀ {x : ι →₀ ℕ} {a b : FiberComp hA t},
      x ∈ componentVertFinset hA t a.1 → x ∈ componentVertFinset hA t b.1 → a = b := by
    intro x a b hxa hxb
    by_contra hne
    exact Finset.disjoint_left.mp
      (disjoint_componentVertFinset hA t (fun h ↦ hne (Subtype.ext h))) hxa hxb
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hcomp_eq hu hu', hcomp_eq hv hv']
  · rw [hcomp_eq hu hv', hcomp_eq hv hu', Sym2.eq_swap]

/-- Removing pairs not bridging distinct `fiberGraph A s` components leaves `pairCompGraph hA B s`
unchanged for every `s : κ → ℤ`. -/
theorem pairCompGraph_erase_of_not_crossComp {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {B : Set (Sym2 (ι →₀ ℕ))} {b : Sym2 (ι →₀ ℕ)}
    (hnot : ∀ s : κ → ℤ, ¬ IsCrossCompPair hA b s) (s : κ → ℤ) :
    pairCompGraph hA (B \ {b}) s = pairCompGraph hA B s := by
  ext c₁ c₂
  simp only [pairCompGraph_adj, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, u, hu, v, hv, huv, _⟩
    exact ⟨hne, u, hu, v, hv, huv⟩
  · rintro ⟨hne, u, hu, v, hv, huv⟩
    refine ⟨hne, u, hu, v, hv, huv, fun heq ↦ hnot s ⟨c₁, c₂, hne, u, hu, v, hv, heq.symm⟩⟩

private lemma exists_adj_of_walk_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (W : G.Walk u v) (hne : u ≠ v) : ∃ w, G.Adj u w := by
  cases W with
  | nil => exact (hne rfl).elim
  | @cons _ w _ hadj _ => exact ⟨w, hadj⟩

/-- **Characterization of minimal Markov bases via fiber component trees**
([CKT07, Theorems 2.6 and 2.7]): over any nontrivial commutative ring `k`, `B` is a minimal Markov
basis of `A` iff:
1. Every `b ∈ B` connects two distinct `fiberGraph A t` components for some `t ∈ affineSemigroup A`;
2. For every `t ∈ affineSemigroup A`, `(pairCompGraph hA B t).IsTree`;
3. For every `t ∈ affineSemigroup A` and every edge `e ∈ (pairCompGraph hA B t).edgeSet`, there is
   a unique `b ∈ B` connecting the endpoints of `e` (i.e. projecting to `e` at degree `t`). -/
theorem isMinimalMarkovBasis_iff_fiber_trees {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {B : Set (Sym2 (ι →₀ ℕ))} :
    IsMinimalMarkovBasis k A B ↔
      (∀ b ∈ B, ∃ t ∈ affineSemigroup A, IsCrossCompPair hA b t) ∧
      (∀ t ∈ affineSemigroup A, (pairCompGraph hA B t).IsTree) ∧
      (∀ t ∈ affineSemigroup A, ∀ c₁ c₂ : FiberComp hA t,
        (pairCompGraph hA B t).Adj c₁ c₂ →
          ∃! b ∈ B, ∃ u ∈ componentVertFinset hA t c₁.1,
            ∃ v ∈ componentVertFinset hA t c₂.1, b = s(u, v)) := by
  have hsub_of_cross : ∀ S : Set (Sym2 (ι →₀ ℕ)),
      (∀ b ∈ S, ∃ t ∈ affineSemigroup A, IsCrossCompPair hA b t) → S ⊆ toricPairs A := by
    intro S hS b hb
    obtain ⟨_, _, hcross⟩ := hS b hb
    exact (isCrossCompPair_spec hA hcross).1
  constructor
  · intro hmin
    obtain ⟨hMB, hminimal⟩ := isMinimalMarkovBasis_iff.mp hmin
    have hBsub : B ⊆ toricPairs A := (isMarkovBasis_def k A B).mp hMB |>.1
    have hconn_all : ∀ t ∈ affineSemigroup A, (pairCompGraph hA B t).Connected :=
      (isMarkovBasis_iff_forall_pairCompGraph_connected hA hBsub).mp hMB
    have hcross : ∀ b ∈ B, ∃ t ∈ affineSemigroup A, IsCrossCompPair hA b t := by
      intro b hb
      by_contra hnot
      push Not at hnot
      have hnot' : ∀ s : κ → ℤ, ¬ IsCrossCompPair hA b s := fun s hs ↦
        hnot s ((isCrossCompPair_spec hA hs).2.1.mem_affineSemigroup) hs
      have hMB' : IsMarkovBasis k A (B \ {b}) := by
        refine (isMarkovBasis_iff_forall_pairCompGraph_connected hA
          (Set.sdiff_subset.trans hBsub)).mpr fun s hs ↦ ?_
        rw [pairCompGraph_erase_of_not_crossComp hA hnot' s]
        exact hconn_all s hs
      have heq := hminimal hMB' Set.sdiff_subset
      have : b ∈ B \ {b} := heq ▸ hb
      exact this.2 rfl
    have huniq : ∀ t ∈ affineSemigroup A, ∀ c₁ c₂ : FiberComp hA t,
        (pairCompGraph hA B t).Adj c₁ c₂ →
          ∃! b ∈ B, ∃ u ∈ componentVertFinset hA t c₁.1,
            ∃ v ∈ componentVertFinset hA t c₂.1, b = s(u, v) := by
      intro t ht c₁ c₂ ⟨hne, u, hu, v, hv, huv⟩
      refine ⟨s(u, v), ⟨huv, u, hu, v, hv, rfl⟩, ?_⟩
      rintro b ⟨hbB, u', hu', v', hv', rfl⟩
      by_contra hne_b
      have hgraph_eq : ∀ s : κ → ℤ, pairCompGraph hA (B \ {s(u', v')}) s =
          pairCompGraph hA B s := by
        intro s
        ext a₁ a₂
        simp only [pairCompGraph_adj, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hne_a, x, hx, y, hy, hxy, _⟩
          exact ⟨hne_a, x, hx, y, hy, hxy⟩
        · rintro ⟨hne_a, x, hx, y, hy, hxy⟩
          by_cases heq_xy : s(x, y) = s(u', v')
          · have hdeg1 : HasPairDeg A s(x, y) s :=
              (isCrossCompPair_spec hA ⟨a₁, a₂, hne_a, x, hx, y, hy, rfl⟩).2.1
            have hdeg2 : HasPairDeg A s(u', v') t :=
              (isCrossCompPair_spec hA ⟨c₁, c₂, hne, u', hu', v', hv', rfl⟩).2.1
            have hst : s = t := hdeg1.unique (heq_xy ▸ hdeg2)
            subst hst
            have he_eq : s(a₁, a₂) = s(c₁, c₂) :=
              pairCompGraph_edge_unique hA hx hy hu' hv' heq_xy
            rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨hne_a, u, hu, v, hv, huv, fun hsuv ↦ hne_b hsuv.symm⟩
            · refine ⟨hne_a, v, hv, u, hu, ?_, fun hsuv ↦ hne_b (Sym2.eq_swap.trans hsuv).symm⟩
              rwa [Sym2.eq_swap]
          · exact ⟨hne_a, x, hx, y, hy, hxy, heq_xy⟩
      have hMB' : IsMarkovBasis k A (B \ {s(u', v')}) := by
        refine (isMarkovBasis_iff_forall_pairCompGraph_connected hA
          (Set.sdiff_subset.trans hBsub)).mpr fun s hs ↦ ?_
        rw [hgraph_eq s]
        exact hconn_all s hs
      have heqB := hminimal hMB' Set.sdiff_subset
      have : s(u', v') ∈ B \ {s(u', v')} := heqB ▸ hbB
      exact this.2 rfl
    have htree : ∀ t ∈ affineSemigroup A, (pairCompGraph hA B t).IsTree := by
      intro t ht
      rw [← minimal_connected_iff_isTree]
      refine ⟨hconn_all t ht, fun G' hG' hle c₁ c₂ hadj ↦ ?_⟩
      by_contra hnadj
      obtain ⟨hne, u, hu, v, hv, huv⟩ := hadj
      let B' : Set (Sym2 (ι →₀ ℕ)) :=
        {b ∈ B | ∀ a₁ a₂ : FiberComp hA t,
          IsCrossCompPair hA b t →
          ∀ x ∈ componentVertFinset hA t a₁.1, ∀ y ∈ componentVertFinset hA t a₂.1,
            b = s(x, y) → s(a₁, a₂) ≠ s(c₁, c₂)}
      have hB'sub : B' ⊆ B := fun _ hb ↦ hb.1
      have hconn_s : ∀ s ∈ affineSemigroup A, (pairCompGraph hA B' s).Connected := by
        intro s hs
        by_cases hst : s = t
        · subst hst
          refine hG'.mono fun a₁ a₂ hadj' ↦ ?_
          obtain ⟨hne_a, x, hx, y, hy, hxy⟩ := hle hadj'
          refine ⟨hne_a, x, hx, y, hy, hxy, fun b₁ b₂ _ p hp q hq hbpq heq_edge ↦ ?_⟩
          have he_ab := pairCompGraph_edge_unique hA hx hy hp hq hbpq
          rw [← he_ab] at heq_edge
          rcases Sym2.eq_iff.mp heq_edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnadj hadj'
          · exact hnadj hadj'.symm
        · refine (hconn_all s hs).mono fun a₁ a₂ hadj_s ↦ ?_
          obtain ⟨hne_a, x, hx, y, hy, hxy⟩ := hadj_s
          refine ⟨hne_a, x, hx, y, hy, hxy, fun _ _ hcross _ _ _ _ _ ↦ ?_⟩
          have hs_eq : s = t :=
            (isCrossCompPair_spec hA ⟨a₁, a₂, hne_a, x, hx, y, hy, rfl⟩).2.1.unique
              (isCrossCompPair_spec hA hcross).2.1
          exact (hst hs_eq).elim
      have hMB' : IsMarkovBasis k A B' :=
        (isMarkovBasis_iff_forall_pairCompGraph_connected hA (hB'sub.trans hBsub)).mpr hconn_s
      have heqB := hminimal hMB' hB'sub
      have huv' : s(u, v) ∈ B' := heqB ▸ huv
      exact huv'.2 c₁ c₂ ⟨c₁, c₂, hne, u, hu, v, hv, rfl⟩ u hu v hv rfl rfl
    exact ⟨hcross, htree, huniq⟩
  · rintro ⟨hcross, htree, huniq⟩
    have hBsub : B ⊆ toricPairs A := hsub_of_cross B hcross
    have hMB : IsMarkovBasis k A B :=
      (isMarkovBasis_iff_forall_pairCompGraph_connected hA hBsub).mpr
        fun t ht ↦ (htree t ht).connected
    refine isMinimalMarkovBasis_iff.mpr ⟨hMB, fun B' hMB' hB'B ↦ ?_⟩
    apply Set.Subset.antisymm _ hB'B
    intro b hb
    obtain ⟨t, ht, c₁, c₂, hne, u, hu, v, hv, rfl⟩ := hcross b hb
    have hle : pairCompGraph hA B' t ≤ pairCompGraph hA B t := pairCompGraph_mono hA hB'B t
    have hconn' : (pairCompGraph hA B' t).Connected :=
      (isMarkovBasis_iff_forall_pairCompGraph_connected hA
        ((isMarkovBasis_def k A B').mp hMB').1).mp hMB' t ht
    have hmin_t : Minimal SimpleGraph.Connected (pairCompGraph hA B t) :=
      minimal_connected_iff_isTree.mpr (htree t ht)
    have hge : pairCompGraph hA B t ≤ pairCompGraph hA B' t := hmin_t.le_of_le hconn' hle
    have hadj' : (pairCompGraph hA B' t).Adj c₁ c₂ :=
      hge ⟨hne, u, hu, v, hv, hb⟩
    obtain ⟨_, u', hu', v', hv', hu'v'⟩ := hadj'
    have huniq_b := huniq t ht c₁ c₂ ⟨hne, u, hu, v, hv, hb⟩
    have h1 : s(u, v) = huniq_b.choose :=
      huniq_b.choose_spec.2 s(u, v) ⟨hb, u, hu, v, hv, rfl⟩
    have h2 : s(u', v') = huniq_b.choose :=
      huniq_b.choose_spec.2 s(u', v') ⟨hB'B hu'v', u', hu', v', hv', rfl⟩
    rw [h1, ← h2]
    exact hu'v'

/-- Characterization of generating fibers ([CKT07, Theorem 2.7]):
`t ∈ generatingFibers k A` holds iff `t ∈ affineSemigroup A` and `¬ (fiberGraph A t).Connected`. -/
theorem mem_generatingFibers_iff_not_connected {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {t : κ → ℤ} :
    t ∈ generatingFibers k A ↔ t ∈ affineSemigroup A ∧ ¬ (fiberGraph A t).Connected := by
  rw [mem_generatingFibers_iff]
  constructor
  · rintro ⟨ht, B, hmin, b, hbB, hdeg⟩
    obtain ⟨hcross, _, _⟩ := (isMinimalMarkovBasis_iff_fiber_trees hA).mp hmin
    obtain ⟨t', ht', c₁, c₂, hne, u, hu, v, hv, rfl⟩ := hcross b hbB
    have htt' : t = t' :=
      hdeg.unique (isCrossCompPair_spec hA ⟨c₁, c₂, hne, u, hu, v, hv, rfl⟩).2.1
    subst htt'
    refine ⟨ht, fun hconn ↦ hne ?_⟩
    obtain ⟨hu', hc₁⟩ := (mem_componentVertFinset_iff hA t c₁.1 u).mp hu
    obtain ⟨hv', hc₂⟩ := (mem_componentVertFinset_iff hA t c₂.1 v).mp hv
    exact Subtype.ext (hc₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
      (hconn ⟨u, hu'⟩ ⟨v, hv'⟩)).trans hc₂))
  · rintro ⟨ht, hnconn⟩
    obtain ⟨B, hmin⟩ := exists_isMinimalMarkovBasis k A
    obtain ⟨_, htree, _⟩ := (isMinimalMarkovBasis_iff_fiber_trees hA).mp hmin
    have hnot_sub : ¬ Subsingleton (FiberComp hA t) := by
      intro hsub
      apply hnconn
      have hne : Nonempty (fiberSet A t) := (nonempty_fiberSet_iff.mpr ht).to_subtype
      refine ⟨fun u v ↦ ?_⟩
      let cu : FiberComp hA t :=
        ⟨(fiberGraph A t).connectedComponentMk u, mem_componentFinset hA t _⟩
      let cv : FiberComp hA t :=
        ⟨(fiberGraph A t).connectedComponentMk v, mem_componentFinset hA t _⟩
      have heq : cu = cv := Subsingleton.elim cu cv
      exact SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val heq)
    have hnt : Nontrivial (FiberComp hA t) := not_subsingleton_iff_nontrivial.mp hnot_sub
    obtain ⟨c₁, c₂, hne⟩ := exists_pair_ne (FiberComp hA t)
    obtain ⟨W⟩ := (htree t ht).connected c₁ c₂
    obtain ⟨c₃, hadj⟩ := exists_adj_of_walk_ne W hne
    obtain ⟨hne', u, hu, v, hv, huv⟩ := hadj
    refine ⟨ht, B, hmin, s(u, v), huv,
      (isCrossCompPair_spec hA ⟨c₁, c₃, hne', u, hu, v, hv, rfl⟩).2.1⟩

/-- Equivalent characterization of `generatingFibers k A` by having at least two `fiberGraph A t`
components. -/
theorem mem_generatingFibers_iff_two_le_card_fiberComp {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {t : κ → ℤ} :
    t ∈ generatingFibers k A ↔ t ∈ affineSemigroup A ∧ 2 ≤ Fintype.card (FiberComp hA t) := by
  rw [mem_generatingFibers_iff_not_connected hA]
  refine and_congr_right fun ht ↦ ?_
  have hne : Nonempty (FiberComp hA t) := by
    obtain ⟨u, hu⟩ := nonempty_fiberSet_iff.mpr ht
    exact ⟨⟨(fiberGraph A t).connectedComponentMk ⟨u, hu⟩, mem_componentFinset hA t _⟩⟩
  rw [← not_iff_not, not_not, not_le]
  constructor
  · intro hconn
    have hsub : Subsingleton (FiberComp hA t) := ⟨fun c₁ c₂ ↦ by
      obtain ⟨u, hu⟩ := nonempty_componentVertFinset hA t c₁.1
      obtain ⟨v, hv⟩ := nonempty_componentVertFinset hA t c₂.1
      obtain ⟨hu', hc₁⟩ := (mem_componentVertFinset_iff hA t c₁.1 u).mp hu
      obtain ⟨hv', hc₂⟩ := (mem_componentVertFinset_iff hA t c₂.1 v).mp hv
      exact Subtype.ext (hc₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
        (hconn ⟨u, hu'⟩ ⟨v, hv'⟩)).trans hc₂))⟩
    have hle1 : Fintype.card (FiberComp hA t) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  · intro hlt
    have hcard : Fintype.card (FiberComp hA t) ≤ 1 := Nat.lt_succ_iff.mp hlt
    have hsub : Subsingleton (FiberComp hA t) := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hne_f : Nonempty (fiberSet A t) := (nonempty_fiberSet_iff.mpr ht).to_subtype
    refine ⟨fun u v ↦ ?_⟩
    let cu : FiberComp hA t :=
      ⟨(fiberGraph A t).connectedComponentMk u, mem_componentFinset hA t _⟩
    let cv : FiberComp hA t :=
      ⟨(fiberGraph A t).connectedComponentMk v, mem_componentFinset hA t _⟩
    exact SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val (Subsingleton.elim cu cv))

/-- Every configuration matrix has finitely many generating fibers. -/
theorem IsConfigMatrix.finite_generatingFibers {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) : (generatingFibers k A).Finite := by
  classical
  obtain ⟨B, hmin⟩ := exists_isMinimalMarkovBasis k A
  let f : B → κ → ℤ := fun b ↦
    if h : ∃ t, HasPairDeg A b.1 t then h.choose else 0
  have _ : Finite B := hmin.finite.to_subtype
  refine (Set.finite_range f).subset fun t ht ↦ ?_
  obtain ⟨hcross, htree, _⟩ := (isMinimalMarkovBasis_iff_fiber_trees hA).mp hmin
  obtain ⟨ht_semi, h2⟩ := (mem_generatingFibers_iff_two_le_card_fiberComp hA).mp ht
  have hnt : Nontrivial (FiberComp hA t) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c₁, c₂, hne⟩ := exists_pair_ne (FiberComp hA t)
  obtain ⟨W⟩ := (htree t ht_semi).connected c₁ c₂
  obtain ⟨c₃, hadj⟩ := exists_adj_of_walk_ne W hne
  obtain ⟨hne', u, hu, v, hv, huv⟩ := hadj
  refine ⟨⟨s(u, v), huv⟩, ?_⟩
  have hdeg : HasPairDeg A s(u, v) t :=
    (isCrossCompPair_spec hA ⟨c₁, c₃, hne', u, hu, v, hv, rfl⟩).2.1
  have hex : ∃ s, HasPairDeg A s(u, v) s := ⟨t, hdeg⟩
  change (if h : ∃ s, HasPairDeg A s(u, v) s then h.choose else 0) = t
  split_ifs
  · exact hex.choose_spec.unique hdeg

/-- The finite set of generating fibers of a configuration matrix `A`. -/
@[expose] noncomputable def generatingFiberFinset {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    Finset (κ → ℤ) :=
  (hA.finite_generatingFibers (k := ℤ)).toFinset

/-- Explicit unfolding of `generatingFiberFinset`. -/
theorem generatingFiberFinset_def {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    generatingFiberFinset hA = (hA.finite_generatingFibers (k := ℤ)).toFinset :=
  rfl

/-- Coercion of `generatingFiberFinset hA` equals `generatingFibers k A` for any nontrivial
commutative ring `k`. -/
theorem coe_generatingFiberFinset_eq_generatingFibers {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    (generatingFiberFinset hA : Set (κ → ℤ)) = generatingFibers k A := by
  rw [generatingFiberFinset_def, Set.Finite.coe_toFinset]
  exact generatingFibers_ring_independent hA

/-- Membership characterization for `generatingFiberFinset hA`. -/
@[simp]
theorem mem_generatingFiberFinset_iff {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {t : κ → ℤ} :
    t ∈ generatingFiberFinset hA ↔ t ∈ affineSemigroup A ∧ ¬ (fiberGraph A t).Connected := by
  rw [← Finset.mem_coe, coe_generatingFiberFinset_eq_generatingFibers (k := ℤ) hA,
    mem_generatingFibers_iff_not_connected hA]

/-- Every generating fiber of `A` has at least two connected components in `fiberGraph A t`. -/
theorem two_le_card_fiberComp_of_mem_generatingFiberFinset {A : Matrix κ ι ℤ}
    (hA : IsConfigMatrix A) {t : κ → ℤ} (ht : t ∈ generatingFiberFinset hA) :
    2 ≤ Fintype.card (FiberComp hA t) := by
  have ht' : t ∈ generatingFibers ℤ A := by
    rwa [← coe_generatingFiberFinset_eq_generatingFibers (k := ℤ) hA]
  exact ((mem_generatingFibers_iff_two_le_card_fiberComp hA).mp ht').2

/-- Every Markov basis of `A` contains at least one pair of each generating fiber degree. -/
theorem generatingFiberFinset_subset_of_isMarkovBasis {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {B : Set (Sym2 (ι →₀ ℕ))}
    (hB : IsMarkovBasis k A B) {t : κ → ℤ} (ht : t ∈ generatingFiberFinset hA) :
    ∃ b ∈ B, HasPairDeg A b t := by
  have ht_semi : t ∈ affineSemigroup A := (mem_generatingFiberFinset_iff hA).mp ht |>.1
  have h2 := two_le_card_fiberComp_of_mem_generatingFiberFinset hA ht
  have hnt : Nontrivial (FiberComp hA t) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c₁, c₂, hne⟩ := exists_pair_ne (FiberComp hA t)
  have hconn := (isMarkovBasis_iff_forall_pairCompGraph_connected hA
    ((isMarkovBasis_def k A B).mp hB).1).mp hB t ht_semi
  obtain ⟨W⟩ := hconn c₁ c₂
  obtain ⟨c₃, hadj⟩ := exists_adj_of_walk_ne W hne
  obtain ⟨hne', u, hu, v, hv, huv⟩ := hadj
  exact ⟨s(u, v), huv, (isCrossCompPair_spec hA ⟨c₁, c₃, hne', u, hu, v, hv, rfl⟩).2.1⟩

/-- Every finite move set `M ⊆ intKer A` connecting all fibers covers `generatingFiberFinset hA`
by its $A$-degrees `M.image (moveDeg A)`. -/
theorem generatingFiberFinset_subset_image_moveDeg {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {M : Finset (ι → ℤ)} [DecidableEq (κ → ℤ)]
    (hconn : ∀ t ∈ affineSemigroup A, (moveGraph A (M : Set (ι → ℤ)) t).Connected) :
    generatingFiberFinset hA ⊆ M.image (moveDeg A) := by
  intro t ht
  obtain ⟨ht_semi, hnconn⟩ := (mem_generatingFiberFinset_iff hA).mp ht
  have h2 := two_le_card_fiberComp_of_mem_generatingFiberFinset hA ht
  have hnt : Nontrivial (FiberComp hA t) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c₁, c₂, hne⟩ := exists_pair_ne (FiberComp hA t)
  obtain ⟨u, hu⟩ := nonempty_componentVertFinset hA t c₁.1
  obtain ⟨v, hv⟩ := nonempty_componentVertFinset hA t c₂.1
  obtain ⟨hu', hc₁⟩ := (mem_componentVertFinset_iff hA t c₁.1 u).mp hu
  obtain ⟨hv', hc₂⟩ := (mem_componentVertFinset_iff hA t c₂.1 v).mp hv
  obtain ⟨W⟩ := hconn t ht_semi ⟨u, hu'⟩ ⟨v, hv'⟩
  have hdiff_c : ∃ x y : fiberSet A t, (moveGraph A (M : Set (ι → ℤ)) t).Adj x y ∧
      (fiberGraph A t).connectedComponentMk x ≠ (fiberGraph A t).connectedComponentMk y := by
    suffices ∀ (a b : fiberSet A t) (W' : (moveGraph A (M : Set (ι → ℤ)) t).Walk a b),
        (fiberGraph A t).connectedComponentMk a ≠ (fiberGraph A t).connectedComponentMk b →
        ∃ x y : fiberSet A t, (moveGraph A (M : Set (ι → ℤ)) t).Adj x y ∧
          (fiberGraph A t).connectedComponentMk x ≠ (fiberGraph A t).connectedComponentMk y by
      exact this ⟨u, hu'⟩ ⟨v, hv'⟩ W fun heq ↦ hne (Subtype.ext (hc₁.symm.trans (heq.trans hc₂)))
    intro a b W' hne_ab
    induction W' with
    | nil => exact (hne_ab rfl).elim
    | @cons x y z hadj _ ih =>
      by_cases hxy :
          (fiberGraph A t).connectedComponentMk x = (fiberGraph A t).connectedComponentMk y
      · exact ih fun hyz ↦ hne_ab (hxy.trans hyz)
      · exact ⟨x, y, hadj, hxy⟩
  obtain ⟨x, y, hadj_xy, hne_cc⟩ := hdiff_c
  rw [moveGraph_adj] at hadj_xy
  obtain ⟨_, hxy | hyx⟩ := hadj_xy
  · have hdisj := disjoint_support_of_connectedComponent_ne hne_cc
    have hmem_deg : moveDeg A (vecDiff x.1 y.1) = t := by
      rw [moveDeg_def, posPart_vecDiff_of_disjoint hdisj]
      exact mem_fiberSet_iff.mp x.2
    exact Finset.mem_image.mpr ⟨vecDiff x.1 y.1, Finset.mem_coe.mp hxy, hmem_deg⟩
  · have hdisj := disjoint_support_of_connectedComponent_ne hne_cc.symm
    have hmem_deg : moveDeg A (vecDiff y.1 x.1) = t := by
      rw [moveDeg_def, posPart_vecDiff_of_disjoint hdisj]
      exact mem_fiberSet_iff.mp y.2
    exact Finset.mem_image.mpr ⟨vecDiff y.1 x.1, Finset.mem_coe.mp hyx, hmem_deg⟩

/-- **Degree-slice cardinality formula for minimal Markov bases** ([CKT07, Theorem 2.6]):
in any minimal Markov basis `B`, the number of pairs of $A$-degree `t` equals
`Fintype.card (FiberComp hA t) - 1` when `t ∈ affineSemigroup A` (and `0` otherwise). -/
theorem ncard_minimalMarkovBasis_degSlice {k : Type*} [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) {B : Set (Sym2 (ι →₀ ℕ))}
    (hmin : IsMinimalMarkovBasis k A B) (t : κ → ℤ)
    [Decidable (t ∈ affineSemigroup A)] :
    {b ∈ B | HasPairDeg A b t}.ncard =
      if t ∈ affineSemigroup A then Fintype.card (FiberComp hA t) - 1 else 0 := by
  classical
  obtain ⟨hcross, htree, huniq⟩ := (isMinimalMarkovBasis_iff_fiber_trees hA).mp hmin
  split_ifs with ht
  · let G := pairCompGraph hA B t
    have hGtree : G.IsTree := htree t ht
    have hcard_edge : G.edgeSet.ncard = Fintype.card (FiberComp hA t) - 1 := by
      have h1 := hGtree.ncard_edgeSet_add_one
      rw [Nat.card_eq_fintype_card] at h1
      omega
    rw [← hcard_edge]
    let φ : {b : Sym2 (ι →₀ ℕ) // b ∈ {b ∈ B | HasPairDeg A b t}} →
        (G.edgeSet : Type _) := fun ⟨b, hbB, hdeg⟩ ↦ by
      have hex : ∃ c₁ c₂ : FiberComp hA t, c₁ ≠ c₂ ∧ ∃ u ∈ componentVertFinset hA t c₁.1,
          ∃ v ∈ componentVertFinset hA t c₂.1, b = s(u, v) := by
        obtain ⟨t', _, hc⟩ := hcross b hbB
        have htt' : t = t' := hdeg.unique (isCrossCompPair_spec hA hc).2.1
        subst htt'
        exact hc
      let c₁ := hex.choose
      let c₂ := hex.choose_spec.choose
      have hc12 : G.Adj c₁ c₂ := by
        obtain ⟨hne, u, hu, v, hv, hb_eq⟩ := hex.choose_spec.choose_spec
        exact ⟨hne, u, hu, v, hv, hb_eq ▸ hbB⟩
      exact ⟨s(c₁, c₂), G.mem_edgeSet.mpr hc12⟩
    have _ : Finite {b : Sym2 (ι →₀ ℕ) // b ∈ {b ∈ B | HasPairDeg A b t}} :=
      (hmin.finite.subset (fun b (hmem : b ∈ {b ∈ B | HasPairDeg A b t}) ↦ hmem.1)).to_subtype
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)
    · rintro ⟨b₁, hb₁B, hdeg₁⟩ ⟨b₂, hb₂B, hdeg₂⟩ heq
      dsimp only [φ] at heq
      have hsub_eq := Subtype.ext_iff.mp heq
      set P₁ : ∃ c₁ c₂ : FiberComp hA t, c₁ ≠ c₂ ∧ ∃ u ∈ componentVertFinset hA t c₁.1,
          ∃ v ∈ componentVertFinset hA t c₂.1, b₁ = s(u, v) := by
        obtain ⟨t', _, hc⟩ := hcross b₁ hb₁B
        have htt' : t = t' := hdeg₁.unique (isCrossCompPair_spec hA hc).2.1
        subst htt'
        exact hc
      set P₂ : ∃ c₁ c₂ : FiberComp hA t, c₁ ≠ c₂ ∧ ∃ u ∈ componentVertFinset hA t c₁.1,
          ∃ v ∈ componentVertFinset hA t c₂.1, b₂ = s(u, v) := by
        obtain ⟨t', _, hc⟩ := hcross b₂ hb₂B
        have htt' : t = t' := hdeg₂.unique (isCrossCompPair_spec hA hc).2.1
        subst htt'
        exact hc
      let c₁ := P₁.choose
      let c₂ := P₁.choose_spec.choose
      obtain ⟨hne₁, u₁, hu₁, v₁, hv₁, hb₁_eq⟩ := P₁.choose_spec.choose_spec
      let d₁ := P₂.choose
      let d₂ := P₂.choose_spec.choose
      obtain ⟨hne₂, u₂, hu₂, v₂, hv₂, hb₂_eq⟩ := P₂.choose_spec.choose_spec
      have hadj₁ : G.Adj c₁ c₂ := ⟨hne₁, u₁, hu₁, v₁, hv₁, hb₁_eq ▸ hb₁B⟩
      have huq := huniq t ht c₁ c₂ hadj₁
      have hb₁_uniq : b₁ = huq.choose :=
        huq.choose_spec.2 b₁ ⟨hb₁B, u₁, hu₁, v₁, hv₁, hb₁_eq⟩
      have hb₂_uniq : b₂ = huq.choose := by
        change s(c₁, c₂) = s(d₁, d₂) at hsub_eq
        rcases Sym2.eq_iff.mp hsub_eq with ⟨hc1d1, hc2d2⟩ | ⟨hc1d2, hc2d1⟩
        · have hu₂' : u₂ ∈ componentVertFinset hA t c₁.1 := hc1d1.symm ▸ hu₂
          have hv₂' : v₂ ∈ componentVertFinset hA t c₂.1 := hc2d2.symm ▸ hv₂
          exact huq.choose_spec.2 b₂ ⟨hb₂B, u₂, hu₂', v₂, hv₂', hb₂_eq⟩
        · have hv₂' : v₂ ∈ componentVertFinset hA t c₁.1 := hc1d2.symm ▸ hv₂
          have hu₂' : u₂ ∈ componentVertFinset hA t c₂.1 := hc2d1.symm ▸ hu₂
          exact huq.choose_spec.2 b₂ ⟨hb₂B, v₂, hv₂', u₂, hu₂', hb₂_eq.trans Sym2.eq_swap⟩
      exact Subtype.ext (hb₁_uniq.trans hb₂_uniq.symm)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ c₁ c₂ =>
        rw [SimpleGraph.mem_edgeSet] at he
        obtain ⟨hne, u, hu, v, hv, huv⟩ := he
        have hdeg : HasPairDeg A s(u, v) t :=
          (isCrossCompPair_spec hA ⟨c₁, c₂, hne, u, hu, v, hv, rfl⟩).2.1
        refine ⟨⟨s(u, v), huv, hdeg⟩, Subtype.ext ?_⟩
        dsimp only [φ]
        set P : ∃ a₁ a₂ : FiberComp hA t, a₁ ≠ a₂ ∧ ∃ x ∈ componentVertFinset hA t a₁.1,
            ∃ y ∈ componentVertFinset hA t a₂.1, s(u, v) = s(x, y) :=
          ⟨c₁, c₂, hne, u, hu, v, hv, rfl⟩
        obtain ⟨_, x, hx, y, hy, heq_xy⟩ := P.choose_spec.choose_spec
        exact pairCompGraph_edge_unique hA hx hy hu hv heq_xy.symm
  · have hfin_empty : ({b ∈ B | HasPairDeg A b t} : Set (Sym2 (ι →₀ ℕ))) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro b ⟨_, hdeg⟩
      exact ht hdeg.mem_affineSemigroup
    rw [hfin_empty, Set.ncard_empty]

/-- **Invariance of degree-slice cardinalities** ([CKT07, Theorem 2.6]): any two minimal Markov
bases `B₁` and `B₂` of `A` have the same number of pairs of $A$-degree `t` for every `t`. -/
theorem ncard_degSlice_eq_of_isMinimalMarkovBasis {k₁ k₂ : Type*} [CommRing k₁] [Nontrivial k₁]
    [CommRing k₂] [Nontrivial k₂] {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {B₁ B₂ : Set (Sym2 (ι →₀ ℕ))} (h₁ : IsMinimalMarkovBasis k₁ A B₁)
    (h₂ : IsMinimalMarkovBasis k₂ A B₂) (t : κ → ℤ) :
    {b ∈ B₁ | HasPairDeg A b t}.ncard = {b ∈ B₂ | HasPairDeg A b t}.ncard := by
  classical
  rw [ncard_minimalMarkovBasis_degSlice hA h₁ t, ncard_minimalMarkovBasis_degSlice hA h₂ t]

private lemma card_filter_degSlice_eq_ncard {k : Type*} [CommRing k]
    {A : Matrix κ ι ℤ} {B : Set (Sym2 (ι →₀ ℕ))} (hmin : IsMinimalMarkovBasis k A B)
    (deg : Sym2 (ι →₀ ℕ) → κ → ℤ)
    (hdeg_eq : ∀ b ∈ toricPairs A, ∀ t, deg b = t ↔ HasPairDeg A b t) (t : κ → ℤ) :
    let _ := Classical.propDecidable
    (Multiset.filter (fun a ↦ t = deg a) hmin.finite.toFinset.val).card =
      {b ∈ B | HasPairDeg A b t}.ncard := by
  classical
  have hsub := ((isMarkovBasis_def k A B).mp (isMinimalMarkovBasis_iff.mp hmin).1).1
  have hfin : ({b ∈ B | HasPairDeg A b t} : Set (Sym2 (ι →₀ ℕ))).Finite :=
    hmin.finite.subset fun _ hmem ↦ hmem.1
  have hfinset : hmin.finite.toFinset.filter (fun a ↦ t = deg a) = hfin.toFinset := by
    ext b
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_sep_iff]
    constructor
    · rintro ⟨hbB, hteq⟩
      exact ⟨hbB, (hdeg_eq b (hsub hbB) t).mp hteq.symm⟩
    · rintro ⟨hbB, hdeg⟩
      exact ⟨hbB, ((hdeg_eq b (hsub hbB) t).mpr hdeg).symm⟩
  change (hmin.finite.toFinset.filter (fun a ↦ t = deg a)).card = _
  rw [hfinset, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- **Invariance of the multiset of $A$-degrees** ([CKT07, Theorem 2.6]): any two minimal Markov
bases `B₁` and `B₂` of `A` have the same multiset of $A$-degrees. -/
theorem multiset_deg_eq_of_isMinimalMarkovBasis {k₁ k₂ : Type*} [CommRing k₁] [Nontrivial k₁]
    [CommRing k₂] [Nontrivial k₂] {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    {B₁ B₂ : Set (Sym2 (ι →₀ ℕ))} (h₁ : IsMinimalMarkovBasis k₁ A B₁)
    (h₂ : IsMinimalMarkovBasis k₂ A B₂) :
    let deg : Sym2 (ι →₀ ℕ) → κ → ℤ :=
      fun b ↦ by classical exact if h : ∃ t, HasPairDeg A b t then h.choose else 0
    h₁.finite.toFinset.val.map deg = h₂.finite.toFinset.val.map deg := by
  classical
  intro deg
  have hdeg_eq : ∀ b ∈ toricPairs A, ∀ t, deg b = t ↔ HasPairDeg A b t := by
    intro b hb t
    obtain ⟨t₀, ht₀⟩ := exists_hasPairDeg_of_mem_toricPairs hb
    have hval : deg b = t₀ := by
      change (if h : ∃ s, HasPairDeg A b s then h.choose else 0) = t₀
      split_ifs with h
      · exact h.choose_spec.unique ht₀
      · exact (h ⟨t₀, ht₀⟩).elim
    rw [hval]
    exact ⟨fun h ↦ h ▸ ht₀, fun ht ↦ ht₀.unique ht⟩
  ext t
  rw [Multiset.count_map, Multiset.count_map]
  rw [card_filter_degSlice_eq_ncard h₁ deg hdeg_eq t,
    card_filter_degSlice_eq_ncard h₂ deg hdeg_eq t,
    ncard_degSlice_eq_of_isMinimalMarkovBasis hA h₁ h₂ t]

end CKTTheory

end Papers.arxiv_2502_19031

end
