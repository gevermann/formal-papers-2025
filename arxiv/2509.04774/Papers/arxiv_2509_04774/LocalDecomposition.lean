module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Li, Tran Nam Trung, Guangjun Zhu,
   "Associated primes of powers of edge ideals of edge-weighted trees", arXiv:2509.04774v1,
   https://arxiv.org/abs/2509.04774v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04774.RootedAssociatedPrimes

/-!
# Variable-Set Localization Decomposition of Edge Ideals of Increasing Weighted Trees

This module proves the rename-equiv associated-prime transport lemma for injective variable maps
and the component localization decomposition of `varLocalizedIdeal` for edge
ideals of increasing weighted trees in `arXiv:2509.04774v1`:

`varLocalizedIdeal (weightedGraphEdgeIdeal K G ω) S = ⨆ c, componentIdeal K G ω S c`.

## Main declarations

- `Papers.arxiv_2509_04774.coordVarIdeal_mem_associatedPrimes_map_rename_iff_idealOfVars`:
  associated-prime pullback along `MvPolynomial.rename f` for any injective variable map `f`.
- `Papers.arxiv_2509_04774.componentIdeal`,
  `Papers.arxiv_2509_04774.componentIdeal_def`,
  `Papers.arxiv_2509_04774.componentIdeal_eq_rooted_of_mem_setNeighbor`,
  `Papers.arxiv_2509_04774.componentIdeal_eq_unrooted_of_disjoint`,
  `Papers.arxiv_2509_04774.isMonomialIdeal_componentIdeal`,
  `Papers.arxiv_2509_04774.monomialIdealSupport_componentIdeal_subset`:
  component-wise ideals attached to connected components of `G_S = graphS G ω S`.
- `Papers.arxiv_2509_04774.varLocalizedIdeal_weightedGraphEdgeIdeal_eq_sup`:
  localization decomposition `\label{LocalS}` (`main.tex:605–618`).

## Source correspondence

- Section 2 (`\label{LocalS}`, `main.tex`, lines 605–618):
  `componentIdeal`, `varLocalizedIdeal_weightedGraphEdgeIdeal_eq_sup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_04774

section RenameEquivTransport

private lemma mem_map_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) {I : Ideal R} {x : R} :
    e x ∈ I.map (e : R →+* S) ↔ x ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ e.injective heq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma mem_associatedPrimes_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I P : Ideal R} :
    P.map (e : R →+* S) ∈ (I.map (e : R →+* S)).associatedPrimes ↔ P ∈ I.associatedPrimes := by
  rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_def,
    Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_def]
  have hprime_iff : (P.map (e : R →+* S)).IsPrime ↔ P.IsPrime := by
    constructor
    · intro h
      have hcom := h.comap (e : R →+* S)
      rwa [Ideal.comap_map_of_bijective (e : R →+* S) e.bijective] at hcom
    · intro h
      have hcom := h.comap (e.symm : S →+* R)
      have heq : P.comap (e.symm : S →+* R) = P.map (e : R →+* S) := by
        ext s
        obtain ⟨r, rfl⟩ := e.surjective s
        simp only [Ideal.mem_comap, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
        exact (mem_map_ringEquiv e).symm
      rwa [← heq]
  refine and_congr hprime_iff ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, ?_⟩
    have hrad : (I.colon ({e.symm y} : Set R)).radical =
        ((I.map (e : R →+* S)).colon ({y} : Set S)).radical.comap (e : R →+* S) := by
      ext r
      simp only [Ideal.mem_comap, RingEquiv.coe_toRingHom, Ideal.mem_radical_iff,
        Submodule.mem_colon_singleton, smul_eq_mul]
      refine exists_congr fun n ↦ ?_
      have heq : e (r ^ n * e.symm y) = e r ^ n * y := by simp
      rw [← mem_map_ringEquiv e, heq]
    rw [hrad, ← hy, Ideal.comap_map_of_bijective (e : R →+* S) e.bijective]
  · rintro ⟨x, hx⟩
    refine ⟨e x, ?_⟩
    have hrad : ((I.map (e : R →+* S)).colon ({e x} : Set S)).radical =
        (I.colon ({x} : Set R)).radical.map (e : R →+* S) := by
      ext s
      obtain ⟨r, rfl⟩ := e.surjective s
      rw [mem_map_ringEquiv e]
      simp only [Ideal.mem_radical_iff, Submodule.mem_colon_singleton, smul_eq_mul]
      refine exists_congr fun n ↦ ?_
      have heq : e (r ^ n * x) = e r ^ n * e x := by simp
      rw [← mem_map_ringEquiv e, heq]
    rw [hrad, ← hx]

/-- Associated-prime transport along `MvPolynomial.rename f` for any injective variable map
`f : U → V`: `coordVarIdeal K (Set.range f) ∈ (I.map (rename f)).associatedPrimes ↔
idealOfVars U K ∈ I.associatedPrimes`. -/
theorem coordVarIdeal_mem_associatedPrimes_map_rename_iff_idealOfVars
    {U V K : Type*} [Field K] [Finite V] {f : U → V} (hf : Function.Injective f)
    {I : Ideal (MvPolynomial U K)} (hI : MvPolynomial.IsMonomialIdeal I) :
    MvPolynomial.coordVarIdeal K (Set.range f) ∈
        (I.map (MvPolynomial.rename f)).associatedPrimes ↔
      MvPolynomial.idealOfVars U K ∈ I.associatedPrimes := by
  let e : U ≃ Set.range f := Equiv.ofInjective f hf
  let eAlg : MvPolynomial U K ≃ₐ[K] MvPolynomial (Set.range f) K := MvPolynomial.renameEquiv K e
  let eRing : MvPolynomial U K ≃+* MvPolynomial (Set.range f) K := eAlg.toRingEquiv
  have hcomp : ((MvPolynomial.rename (Subtype.val : Set.range f → V)).toRingHom).comp
      (eRing : MvPolynomial U K →+* MvPolynomial (Set.range f) K) =
      (MvPolynomial.rename f).toRingHom := by
    have hAlg : (MvPolynomial.rename (Subtype.val : Set.range f → V)).comp eAlg.toAlgHom =
        MvPolynomial.rename f := by
      ext u
      simp [eAlg, e]
    exact congr_arg AlgHom.toRingHom hAlg
  have hmap : I.map (MvPolynomial.rename f) =
      (I.map (eRing : MvPolynomial U K →+* MvPolynomial (Set.range f) K)).map
        (MvPolynomial.rename (Subtype.val : Set.range f → V)) := by
    have h1 : I.map (MvPolynomial.rename f) =
        I.map (MvPolynomial.rename f).toRingHom := rfl
    have h2 : (I.map (eRing : MvPolynomial U K →+* MvPolynomial (Set.range f) K)).map
          (MvPolynomial.rename (Subtype.val : Set.range f → V)) =
        (I.map (eRing : MvPolynomial U K →+* MvPolynomial (Set.range f) K)).map
          (MvPolynomial.rename (Subtype.val : Set.range f → V)).toRingHom := rfl
    rw [h1, h2, Ideal.map_map, hcomp]
  have hI_eq : MvPolynomial.IsMonomialIdeal
      (I.map (eRing : MvPolynomial U K →+* MvPolynomial (Set.range f) K)) := by
    rw [MvPolynomial.isMonomialIdeal_iff_exists_span] at hI ⊢
    obtain ⟨S, rfl⟩ := hI
    refine ⟨Finsupp.mapDomain e '' S, ?_⟩
    rw [Ideal.map_span]
    congr 1; ext p
    simp only [Set.mem_image, exists_exists_and_eq_and, RingEquiv.coe_toRingHom, eRing, eAlg,
      AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_monomial]
  have hideal : (MvPolynomial.idealOfVars U K).map
      (eRing : MvPolynomial U K →+* MvPolynomial (Set.range f) K) =
      MvPolynomial.idealOfVars (Set.range f) K := by
    rw [← MvPolynomial.coordVarIdeal_univ, ← MvPolynomial.coordVarIdeal_univ,
      MvPolynomial.coordVarIdeal_def, MvPolynomial.coordVarIdeal_def, Ideal.map_span]
    congr 1; ext p
    simp only [Set.mem_image, Set.mem_univ, true_and, RingEquiv.coe_toRingHom, eRing, eAlg,
      AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨e u, (MvPolynomial.rename_X e u).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨MvPolynomial.X (e.symm y), ⟨e.symm y, rfl⟩, by simp⟩
  rw [hmap, coordVarIdeal_mem_associatedPrimes_map_rename_val_iff_idealOfVars hI_eq, ← hideal]
  exact mem_associatedPrimes_map_ringEquiv eRing

end RenameEquivTransport

section LocalSDecomposition

variable {V : Type*} (K : Type*)

/-- Component ideal `I_c` in `MvPolynomial V K` attached to a connected component
`c : (graphS G ω S).ConnectedComponent`: equals `(r_c^{\nu_S(r_c)}, I(T^c_\omega))` extended to
`MvPolynomial V K` when `c` meets `N_G(S)` at `r_c`, and `I(T^c_\omega)` extended to
`MvPolynomial V K` otherwise. -/
noncomputable def componentIdeal [CommSemiring K] (G : SimpleGraph V) (ω : Sym2 V → ℕ)
    (S : Set V) (c : (graphS G ω S).ConnectedComponent) : Ideal (MvPolynomial V K) :=
  (Ideal.span {p : MvPolynomial V K |
      ∃ (r : ↑Sᶜ), r ∈ c.supp ∧ r.1 ∈ setNeighbor G S ∧
        p = (MvPolynomial.X r.1 : MvPolynomial V K) ^ nuS G ω S r.1}) ⊔
    (weightedGraphEdgeIdeal K c.toSimpleGraph
      (restrictWeight (fun x : c.supp ↦ x.1.1) ω)).map
      (MvPolynomial.rename (fun x : c.supp ↦ x.1.1))

/-- Definitional unfolding of `componentIdeal`. -/
theorem componentIdeal_def [CommSemiring K] (G : SimpleGraph V) (ω : Sym2 V → ℕ) (S : Set V)
    (c : (graphS G ω S).ConnectedComponent) :
    componentIdeal K G ω S c =
      (Ideal.span {p : MvPolynomial V K |
          ∃ (r : ↑Sᶜ), r ∈ c.supp ∧ r.1 ∈ setNeighbor G S ∧
            p = (MvPolynomial.X r.1 : MvPolynomial V K) ^ nuS G ω S r.1}) ⊔
        (weightedGraphEdgeIdeal K c.toSimpleGraph
          (restrictWeight (fun x : c.supp ↦ x.1.1) ω)).map
          (MvPolynomial.rename (fun x : c.supp ↦ x.1.1)) := by
  rfl

/-- When component `c` meets `setNeighbor G S` at `r`, `componentIdeal K G ω S c` is the extension
of `rootedWeightedEdgeIdeal K c.toSimpleGraph _ ⟨r, hrK⟩ (nuS G ω S r.1)`. -/
theorem componentIdeal_eq_rooted_of_mem_setNeighbor [CommSemiring K] [Finite V]
    {G : SimpleGraph V} {ω : Sym2 V → ℕ} (hG : IsIncreasingWeightedTree G ω) {S : Set V}
    {c : (graphS G ω S).ConnectedComponent} {r : ↑Sᶜ} (hrK : r ∈ c.supp)
    (hrN : r.1 ∈ setNeighbor G S) :
    componentIdeal K G ω S c =
      (rootedWeightedEdgeIdeal K c.toSimpleGraph
        (restrictWeight (fun x : c.supp ↦ x.1.1) ω) ⟨r, hrK⟩ (nuS G ω S r.1)).map
        (MvPolynomial.rename (fun x : c.supp ↦ x.1.1)) := by
  classical
  have huniq : ∀ r' : ↑Sᶜ, r' ∈ c.supp → r'.1 ∈ setNeighbor G S → r' = r := by
    intro r' hr'K hr'N
    have hle := ncard_supp_inter_setNeighbor_le_one hG S c
    rw [Set.ncard_le_one (Set.toFinite _)] at hle
    exact hle r' ⟨hr'K, hr'N⟩ r ⟨hrK, hrN⟩
  rw [componentIdeal_def, rootedWeightedEdgeIdeal_def, Ideal.map_sup, Ideal.map_span,
    Set.image_singleton, map_pow, MvPolynomial.rename_X]
  congr 1; congr 1; ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨r', hr'K, hr'N, rfl⟩
    rw [huniq r' hr'K hr'N]
  · rintro rfl
    exact ⟨r, hrK, hrN, rfl⟩

/-- When component `c` is disjoint from `setNeighbor G S`, `componentIdeal K G ω S c` is the
extension of `weightedGraphEdgeIdeal K c.toSimpleGraph _`. -/
theorem componentIdeal_eq_unrooted_of_disjoint [CommSemiring K] {G : SimpleGraph V}
    {ω : Sym2 V → ℕ} {S : Set V} {c : (graphS G ω S).ConnectedComponent}
    (hdisj : ∀ r : ↑Sᶜ, r ∈ c.supp → r.1 ∉ setNeighbor G S) :
    componentIdeal K G ω S c =
      (weightedGraphEdgeIdeal K c.toSimpleGraph
        (restrictWeight (fun x : c.supp ↦ x.1.1) ω)).map
        (MvPolynomial.rename (fun x : c.supp ↦ x.1.1)) := by
  have hemp : {p : MvPolynomial V K |
      ∃ (r : ↑Sᶜ), r ∈ c.supp ∧ r.1 ∈ setNeighbor G S ∧
        p = (MvPolynomial.X r.1 : MvPolynomial V K) ^ nuS G ω S r.1} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨r, hrK, hrN, -⟩
    exact hdisj r hrK hrN
  rw [componentIdeal_def, hemp, Ideal.span_empty, bot_sup_eq]

private lemma componentIdeal_left_eq_span_monomial [CommSemiring K] (G : SimpleGraph V)
    (ω : Sym2 V → ℕ) (S : Set V) (c : (graphS G ω S).ConnectedComponent) :
    Ideal.span {p : MvPolynomial V K |
        ∃ (r : ↑Sᶜ), r ∈ c.supp ∧ r.1 ∈ setNeighbor G S ∧
          p = (MvPolynomial.X r.1 : MvPolynomial V K) ^ nuS G ω S r.1} =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        {α : V →₀ ℕ | ∃ (r : ↑Sᶜ), r ∈ c.supp ∧ r.1 ∈ setNeighbor G S ∧
          α = Finsupp.single r.1 (nuS G ω S r.1)}) := by
  congr 1; ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, MvPolynomial.X_pow_eq_monomial]
  constructor
  · rintro ⟨r, hrK, hrN, rfl⟩
    exact ⟨Finsupp.single r.1 (nuS G ω S r.1), ⟨r, hrK, hrN, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, hrK, hrN, rfl⟩, rfl⟩
    exact ⟨r, hrK, hrN, rfl⟩

private lemma componentIdeal_right_eq_span_monomial [CommSemiring K] (G : SimpleGraph V)
    (ω : Sym2 V → ℕ) (S : Set V) (c : (graphS G ω S).ConnectedComponent) :
    (weightedGraphEdgeIdeal K c.toSimpleGraph
        (restrictWeight (fun x : c.supp ↦ x.1.1) ω)).map
        (MvPolynomial.rename (fun x : c.supp ↦ x.1.1)) =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
        {α : V →₀ ℕ | ∃ u v : c.supp, c.toSimpleGraph.Adj u v ∧
          α = weightedSymEdgeExponent ω u.1.1 v.1.1}) := by
  rw [weightedGraphEdgeIdeal_def, Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
    refine ⟨weightedSymEdgeExponent ω u.1.1 v.1.1, ⟨u, v, huv, rfl⟩, ?_⟩
    rw [map_pow, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, restrictWeight_mk,
      weightedSymEdgeMonomial_eq_monomial]
  · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
    refine ⟨(MvPolynomial.X u * MvPolynomial.X v) ^
        restrictWeight (fun x : c.supp ↦ x.1.1) ω s(u, v), ⟨u, v, huv, rfl⟩, ?_⟩
    rw [map_pow, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, restrictWeight_mk,
      weightedSymEdgeMonomial_eq_monomial]

/-- `componentIdeal K G ω S c` is a monomial ideal. -/
theorem isMonomialIdeal_componentIdeal [CommSemiring K] (G : SimpleGraph V) (ω : Sym2 V → ℕ)
    (S : Set V) (c : (graphS G ω S).ConnectedComponent) :
    MvPolynomial.IsMonomialIdeal (componentIdeal K G ω S c) := by
  rw [componentIdeal_def, componentIdeal_left_eq_span_monomial,
    componentIdeal_right_eq_span_monomial]
  exact (MvPolynomial.isMonomialIdeal_span_monomial_image _).sup
    (MvPolynomial.isMonomialIdeal_span_monomial_image _)

/-- Variable support of `componentIdeal K G ω S c` is contained in the vertex set of `c`. -/
theorem monomialIdealSupport_componentIdeal_subset [CommSemiring K] [Nontrivial K]
    (G : SimpleGraph V) (ω : Sym2 V → ℕ) (S : Set V) (c : (graphS G ω S).ConnectedComponent) :
    monomialIdealSupport (componentIdeal K G ω S c) ⊆
      {v : V | ∃ hx : v ∉ S, (⟨v, hx⟩ : ↑Sᶜ) ∈ c.supp} := by
  have h1 : monomialIdealSupport
      (Ideal.span {p : MvPolynomial V K |
        ∃ (r : ↑Sᶜ), r ∈ c.supp ∧ r.1 ∈ setNeighbor G S ∧
          p = (MvPolynomial.X r.1 : MvPolynomial V K) ^ nuS G ω S r.1}) ⊆
      {v : V | ∃ hx : v ∉ S, (⟨v, hx⟩ : ↑Sᶜ) ∈ c.supp} := by
    intro v hv
    obtain ⟨α, hα, hαv⟩ := mem_monomialIdealSupport_iff.mp hv
    obtain ⟨r, hrK, -, rfl⟩ :=
      MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
        (componentIdeal_left_eq_span_monomial K G ω S c) hα
    by_cases hvr : v = r.1
    · exact hvr ▸ ⟨r.2, hrK⟩
    · exact False.elim (hαv (Finsupp.single_eq_of_ne hvr))
  have h2 : monomialIdealSupport
      ((weightedGraphEdgeIdeal K c.toSimpleGraph
        (restrictWeight (fun x : c.supp ↦ x.1.1) ω)).map
        (MvPolynomial.rename (fun x : c.supp ↦ x.1.1))) ⊆
      {v : V | ∃ hx : v ∉ S, (⟨v, hx⟩ : ↑Sᶜ) ∈ c.supp} := by
    intro x hx
    obtain ⟨α, hα, hαx⟩ := mem_monomialIdealSupport_iff.mp hx
    obtain ⟨u, v, -, rfl⟩ :=
      MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
        (componentIdeal_right_eq_span_monomial K G ω S c) hα
    by_cases hxu : x = u.1.1
    · exact hxu ▸ ⟨u.1.2, u.2⟩
    · by_cases hxv : x = v.1.1
      · exact hxv ▸ ⟨v.1.2, v.2⟩
      · exact False.elim (hαx (weightedSymEdgeExponent_apply_of_ne ω hxu hxv))
  have hm1 : MvPolynomial.IsMonomialIdeal
      (Ideal.span {p : MvPolynomial V K |
        ∃ (r : ↑Sᶜ), r ∈ c.supp ∧ r.1 ∈ setNeighbor G S ∧
          p = (MvPolynomial.X r.1 : MvPolynomial V K) ^ nuS G ω S r.1}) := by
    rw [componentIdeal_left_eq_span_monomial]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hm2 : MvPolynomial.IsMonomialIdeal
      ((weightedGraphEdgeIdeal K c.toSimpleGraph
        (restrictWeight (fun x : c.supp ↦ x.1.1) ω)).map
        (MvPolynomial.rename (fun x : c.supp ↦ x.1.1))) := by
    rw [componentIdeal_right_eq_span_monomial]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image _
  rw [componentIdeal_def]
  exact (monomialIdealSupport_sup_subset hm1 hm2).trans (Set.union_subset h1 h2)

private lemma varLocalizedIdeal_weightedGraphEdgeIdeal_eq [CommSemiring K] [Nontrivial K]
    {G : SimpleGraph V} {ω : Sym2 V → ℕ} {S : Set V}
    (hS : G.IsIndepSet S) :
    varLocalizedIdeal (weightedGraphEdgeIdeal K G ω) S =
      Ideal.span {p : MvPolynomial V K |
          ∃ x ∈ setNeighbor G S, p = (MvPolynomial.X x : MvPolynomial V K) ^ nuS G ω S x} ⊔
        (weightedGraphEdgeIdeal K (G.induce Sᶜ) (restrictWeight Subtype.val ω)).map
          (MvPolynomial.rename (Subtype.val : ↑Sᶜ → V)) := by
  classical
  let I := weightedGraphEdgeIdeal K G ω
  have hI := isMonomialIdeal_weightedGraphEdgeIdeal K G ω
  have hL : MvPolynomial.IsMonomialIdeal (varLocalizedIdeal I S) :=
    isMonomialIdeal_varLocalizedIdeal hI S
  have hR1_eq :
      Ideal.span {p : MvPolynomial V K |
          ∃ x ∈ setNeighbor G S, p = (MvPolynomial.X x : MvPolynomial V K) ^ nuS G ω S x} =
        Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) ''
          {α : V →₀ ℕ | ∃ x ∈ setNeighbor G S, α = Finsupp.single x (nuS G ω S x)}) := by
    congr 1; ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, MvPolynomial.X_pow_eq_monomial]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  have hR1 : MvPolynomial.IsMonomialIdeal
      (Ideal.span {p : MvPolynomial V K |
        ∃ x ∈ setNeighbor G S, p = (MvPolynomial.X x : MvPolynomial V K) ^ nuS G ω S x}) := by
    rw [hR1_eq]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image _
  have hR2 : MvPolynomial.IsMonomialIdeal
      ((weightedGraphEdgeIdeal K (G.induce Sᶜ) (restrictWeight Subtype.val ω)).map
        (MvPolynomial.rename (Subtype.val : ↑Sᶜ → V))) :=
    isMonomialIdeal_map_rename_val (isMonomialIdeal_weightedGraphEdgeIdeal K _ _)
  refine (hL.ext_iff (hR1.sup hR2)).mpr fun α ↦ ?_
  rw [hR1.monomial_mem_sup_iff hR2]
  constructor
  · intro hsat
    rw [varLocalizedIdeal_eq_saturationBy, Submodule.mem_saturationBy_iff] at hsat
    obtain ⟨s, hs, hsmem⟩ := hsat
    have hvar : ∃ γ ∈ MvPolynomial.monomialUpperSet I, ∀ v ∉ S, γ v ≤ α v := by
      have hsub : ∃ ε : V →₀ ℕ, (ε.support : Set V) ⊆ S ∧ s = MvPolynomial.monomial ε (1 : K) := by
        clear hsmem
        rw [varSubmonoid_def] at hs
        induction hs using Submonoid.closure_induction with
        | mem x hx =>
          obtain ⟨v, hv, rfl⟩ := hx
          exact ⟨Finsupp.single v 1, by simp [hv], rfl⟩
        | one => exact ⟨0, by simp, by rw [MvPolynomial.monomial_zero', MvPolynomial.C_1]⟩
        | mul a b _ _ ha hb =>
          obtain ⟨ε₁, h₁, rfl⟩ := ha
          obtain ⟨ε₂, h₂, rfl⟩ := hb
          exact ⟨ε₁ + ε₂, (Finset.coe_subset.mpr Finsupp.support_add).trans
            ((Finset.coe_union ε₁.support ε₂.support).symm ▸ Set.union_subset h₁ h₂),
            by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
      obtain ⟨ε, hεS, rfl⟩ := hsub
      rw [smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul] at hsmem
      refine ⟨ε + α, MvPolynomial.mem_monomialUpperSet_iff.mpr hsmem, fun v hv ↦ ?_⟩
      have hε0 : ε v = 0 := by
        by_contra hne
        exact hv (hεS (Finsupp.mem_support_iff.mpr hne))
      rw [Finsupp.add_apply, hε0, zero_add]
    obtain ⟨γ, hγI, hγα⟩ := hvar
    dsimp only [I] at hγI
    rw [MvPolynomial.mem_monomialUpperSet_iff, weightedGraphEdgeIdeal_eq_span_monomial,
      MvPolynomial.mem_ideal_span_monomial_image] at hγI
    have hsupp : γ ∈ (MvPolynomial.monomial γ (1 : K)).support := by
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton]
    obtain ⟨δ, ⟨u, v, huv, rfl⟩, hδγ⟩ := hγI γ hsupp
    by_cases huS : u ∈ S
    · have hvS : v ∉ S := fun hvS ↦ hS huS hvS huv.ne huv
      have hvN : v ∈ setNeighbor G S := mem_setNeighbor_iff.mpr ⟨hvS, u, huS, huv.symm⟩
      have hle_v : nuS G ω S v ≤ α v := by
        have h1 : nuS G ω S v ≤ ω s(v, u) := nuS_le huS huv.symm
        have h2 : weightedSymEdgeExponent ω u v v ≤ γ v := hδγ v
        rw [weightedSymEdgeExponent_apply_right huv.ne] at h2
        rw [Sym2.eq_swap] at h1
        exact h1.trans (h2.trans (hγα v hvS))
      refine Or.inl ?_
      have hsingle : Finsupp.single v (nuS G ω S v) ≤ α := fun w ↦ by
        by_cases hwv : w = v
        · subst hwv; rw [Finsupp.single_eq_same]; exact hle_v
        · rw [Finsupp.single_eq_of_ne hwv]; exact Nat.zero_le _
      refine MvPolynomial.monomial_one_mem_of_le hsingle ?_
      rw [← MvPolynomial.X_pow_eq_monomial]
      exact Ideal.subset_span ⟨v, hvN, rfl⟩
    · by_cases hvS : v ∈ S
      · have huN : u ∈ setNeighbor G S := mem_setNeighbor_iff.mpr ⟨huS, v, hvS, huv⟩
        have hle_u : nuS G ω S u ≤ α u := by
          have h1 : nuS G ω S u ≤ ω s(u, v) := nuS_le hvS huv
          have h2 : weightedSymEdgeExponent ω u v u ≤ γ u := hδγ u
          rw [weightedSymEdgeExponent_apply_left huv.ne] at h2
          exact h1.trans (h2.trans (hγα u huS))
        refine Or.inl ?_
        have hsingle : Finsupp.single u (nuS G ω S u) ≤ α := fun w ↦ by
          by_cases hwu : w = u
          · subst hwu; rw [Finsupp.single_eq_same]; exact hle_u
          · rw [Finsupp.single_eq_of_ne hwu]; exact Nat.zero_le _
        refine MvPolynomial.monomial_one_mem_of_le hsingle ?_
        rw [← MvPolynomial.X_pow_eq_monomial]
        exact Ideal.subset_span ⟨u, huN, rfl⟩
      · refine Or.inr ?_
        have hle_edge : weightedSymEdgeExponent ω u v ≤ α := fun w ↦ by
          by_cases hwu : w = u
          · subst hwu; exact (hδγ w).trans (hγα w huS)
          · by_cases hwv : w = v
            · subst hwv; exact (hδγ w).trans (hγα w hvS)
            · rw [weightedSymEdgeExponent_apply_of_ne ω hwu hwv]; exact Nat.zero_le _
        refine MvPolynomial.monomial_one_mem_of_le hle_edge ?_
        rw [weightedGraphEdgeIdeal_induce_map, ← weightedSymEdgeMonomial_eq_monomial]
        exact Ideal.subset_span ⟨u, huS, v, hvS, huv, rfl⟩
  · rintro (h1 | h2)
    · rw [hR1_eq, MvPolynomial.mem_ideal_span_monomial_image] at h1
      have hsupp : α ∈ (MvPolynomial.monomial α (1 : K)).support := by
        rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton]
      obtain ⟨β, ⟨x, hxN, rfl⟩, hβα⟩ := h1 α hsupp
      obtain ⟨z, ⟨hzS, hxz⟩, hzx_eq⟩ := exists_mem_nuS_eq (ω := ω) hxN
      have hxz_mem : MvPolynomial.monomial (Finsupp.single z (ω s(x, z)) + α) (1 : K) ∈ I := by
        refine MvPolynomial.monomial_one_mem_of_le (fun w ↦ ?_)
          (by rw [← weightedSymEdgeMonomial_eq_monomial]; exact weightedSymEdgeMonomial_mem K hxz)
        by_cases hwx : w = x
        · subst hwx
          have h1' := hβα w
          rw [Finsupp.single_eq_same] at h1'
          rw [weightedSymEdgeExponent_apply_left hxz.ne, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hxz.ne, zero_add, ← hzx_eq]
          exact h1'
        · by_cases hwz : w = z
          · subst hwz
            rw [weightedSymEdgeExponent_apply_right hxz.ne, Finsupp.add_apply,
              Finsupp.single_eq_same]
            omega
          · rw [weightedSymEdgeExponent_apply_of_ne ω hwx hwz]; exact Nat.zero_le _
      rw [varLocalizedIdeal_eq_saturationBy, Submodule.mem_saturationBy_iff]
      refine ⟨(MvPolynomial.X z : MvPolynomial V K) ^ ω s(x, z),
        (varSubmonoid K S).pow_mem
          ((varSubmonoid_def K S).symm ▸ Submonoid.subset_closure ⟨z, hzS, rfl⟩) _, ?_⟩
      rwa [smul_eq_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
        one_mul]
    · have hmap_le :
          (weightedGraphEdgeIdeal K (G.induce Sᶜ) (restrictWeight Subtype.val ω)).map
            (MvPolynomial.rename (Subtype.val : ↑Sᶜ → V)) ≤ I := by
        rw [weightedGraphEdgeIdeal_induce_map, Ideal.span_le]
        rintro m ⟨u, _, v, _, huv, rfl⟩
        exact weightedSymEdgeMonomial_mem K huv
      rw [varLocalizedIdeal_eq_saturationBy, Submodule.mem_saturationBy_iff]
      exact ⟨1, (varSubmonoid K S).one_mem, by simpa using hmap_le h2⟩

/-- Component localization decomposition: for any weighted graph `(G, ω)` and
any independent set `S`,
`varLocalizedIdeal (weightedGraphEdgeIdeal K G ω) S = ⨆ c, componentIdeal K G ω S c`. -/
theorem varLocalizedIdeal_weightedGraphEdgeIdeal_eq_sup [CommSemiring K] [Nontrivial K]
    {G : SimpleGraph V} {ω : Sym2 V → ℕ} {S : Set V}
    (hS : G.IsIndepSet S) :
    varLocalizedIdeal (weightedGraphEdgeIdeal K G ω) S =
      ⨆ c : (graphS G ω S).ConnectedComponent, componentIdeal K G ω S c := by
  classical
  rw [varLocalizedIdeal_weightedGraphEdgeIdeal_eq K hS]
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun c ↦ ?_)
  · rw [Ideal.span_le]
    rintro _ ⟨x, hxN, rfl⟩
    have hxCc : x ∈ Sᶜ := (mem_setNeighbor_iff.mp hxN).1
    let c := (graphS G ω S).connectedComponentMk ⟨x, hxCc⟩
    refine le_iSup (componentIdeal K G ω S) c ?_
    rw [componentIdeal_def]
    exact Ideal.mem_sup_left (Ideal.subset_span
      ⟨⟨x, hxCc⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hxN, rfl⟩)
  · rw [weightedGraphEdgeIdeal_induce_map, Ideal.span_le]
    rintro _ ⟨u, huS, v, hvS, huv, rfl⟩
    by_cases hGS : (graphS G ω S).Adj ⟨u, huS⟩ ⟨v, hvS⟩
    · let c := (graphS G ω S).connectedComponentMk ⟨u, huS⟩
      have hu_c : (⟨u, huS⟩ : ↑Sᶜ) ∈ c.supp :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
      have hv_c : (⟨v, hvS⟩ : ↑Sᶜ) ∈ c.supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact SimpleGraph.ConnectedComponent.sound hGS.symm.reachable
      refine le_iSup (componentIdeal K G ω S) c ?_
      rw [componentIdeal_def]
      refine Ideal.mem_sup_right ?_
      have hgen : ((MvPolynomial.X (⟨⟨u, huS⟩, hu_c⟩ : c.supp) *
          MvPolynomial.X ⟨⟨v, hvS⟩, hv_c⟩ : MvPolynomial c.supp K) ^
          restrictWeight (fun x : c.supp ↦ x.1.1) ω s(⟨⟨u, huS⟩, hu_c⟩, ⟨⟨v, hvS⟩, hv_c⟩)) ∈
          weightedGraphEdgeIdeal K c.toSimpleGraph
            (restrictWeight (fun x : c.supp ↦ x.1.1) ω) :=
        weightedSymEdgeMonomial_mem K (show c.toSimpleGraph.Adj _ _ from hGS)
      have hmem := Ideal.mem_map_of_mem (MvPolynomial.rename (fun x : c.supp ↦ x.1.1)) hgen
      simpa [restrictWeight_mk] using hmem
    · rw [graphS_adj] at hGS
      have hle_or : (u ∈ setNeighbor G S ∧ nuS G ω S u ≤ ω s(u, v)) ∨
          (v ∈ setNeighbor G S ∧ nuS G ω S v ≤ ω s(u, v)) := by
        by_contra! hnot
        exact hGS ⟨huv, fun huN ↦ hnot.1 huN, fun hvN ↦ hnot.2 hvN⟩
      rcases hle_or with ⟨huN, hle⟩ | ⟨hvN, hle⟩
      · let c := (graphS G ω S).connectedComponentMk ⟨u, huS⟩
        refine le_iSup (componentIdeal K G ω S) c ?_
        rw [componentIdeal_def]
        refine Ideal.mem_sup_left ?_
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
        rw [hk, mul_pow, show ((MvPolynomial.X u : MvPolynomial V K) ^ (nuS G ω S u + k) *
            MvPolynomial.X v ^ (nuS G ω S u + k)) =
            (MvPolynomial.X u ^ k * MvPolynomial.X v ^ (nuS G ω S u + k)) *
              MvPolynomial.X u ^ nuS G ω S u by rw [pow_add]; ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span
          ⟨⟨u, huS⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, huN, rfl⟩)
      · let c := (graphS G ω S).connectedComponentMk ⟨v, hvS⟩
        refine le_iSup (componentIdeal K G ω S) c ?_
        rw [componentIdeal_def]
        refine Ideal.mem_sup_left ?_
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
        rw [hk, mul_pow, show ((MvPolynomial.X u : MvPolynomial V K) ^ (nuS G ω S v + k) *
            MvPolynomial.X v ^ (nuS G ω S v + k)) =
            (MvPolynomial.X u ^ (nuS G ω S v + k) * MvPolynomial.X v ^ k) *
              MvPolynomial.X v ^ nuS G ω S v by rw [pow_add]; ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span
          ⟨⟨v, hvS⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hvN, rfl⟩)
  · rw [componentIdeal_def]
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨r, _, hrN, rfl⟩
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨r.1, hrN, rfl⟩)
    · rw [Ideal.map_le_iff_le_comap, weightedGraphEdgeIdeal_def, Ideal.span_le]
      rintro _ ⟨a, b, hab, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, map_pow, map_mul, MvPolynomial.rename_X,
        MvPolynomial.rename_X, restrictWeight_mk]
      refine Ideal.mem_sup_right ?_
      rw [weightedGraphEdgeIdeal_induce_map]
      exact Ideal.subset_span ⟨a.1.1, a.1.2, b.1.1, b.1.2, (graphS_adj.mp hab).1, rfl⟩

end LocalSDecomposition

end Papers.arxiv_2509_04774

end
