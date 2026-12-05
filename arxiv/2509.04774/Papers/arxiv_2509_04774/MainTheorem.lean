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

public import Papers.arxiv_2509_04774.LocalDecomposition

/-!
# Associated Primes of Powers of Edge Ideals of Increasing Weighted Trees

This module proves the main results of Jiaxin Li, Tran Nam Trung, and Guangjun Zhu,
*Associated primes of powers of edge ideals of edge-weighted trees* (`arXiv:2509.04774v1`):

1. **Main characterization**: for an increasing weighted tree `(G, ω)`, vertex
   cover `C`, and `1 ≤ t`, `coordVarIdeal K C ∈ (I(G_ω) ^ t).associatedPrimes` iff `C` is a
   strong vertex cover of `(G, ω)` and `s(C) + 1 ≤ t`.
2. **Stable set and stability index**:
   `assInfty I(G_ω) = {(C) | IsStrongVertexCover G ω C}` and
   `astab I(G_ω) = max {s(C) + 1 | IsStrongVertexCover G ω C}`.

(The component localization decomposition `\label{LocalS}` is in
`Papers.arxiv_2509_04774.LocalDecomposition`, and the weighted path example is in
`Papers.arxiv_2509_04774.WeightedPathExample`.)

## Main declarations

- `Papers.arxiv_2509_04774.coordVarIdeal_mem_associatedPrimes_weightedGraphEdgeIdeal_pow_iff`:
  main characterization `\label{main}`.
- `Papers.arxiv_2509_04774.assInfty_weightedGraphEdgeIdeal`,
  `Papers.arxiv_2509_04774.astab_weightedGraphEdgeIdeal`:
  stable associated primes and asymptotic stability index.

## Source correspondence

- `\label{main}` (`main.tex`, lines 598–640):
  `coordVarIdeal_mem_associatedPrimes_weightedGraphEdgeIdeal_pow_iff`.
- `\label{Infinity}` and `\label{main-corr}` (`main.tex`,
  lines 644–651): `assInfty_weightedGraphEdgeIdeal`, `astab_weightedGraphEdgeIdeal`.

## Formalization Notes

None (the trivial-tree boundary `|V(G)| = 1` and singleton non-`N_G(S)` components of `G_S` are
both handled faithfully by filtering nonzero component ideals in `coordVarIdeal_mem...`).
-/

public section

namespace Papers.arxiv_2509_04774

section MainCharacterization

variable {V : Type*} (K : Type*)

private lemma isMonomialIdeal_finsetSup {ι W R : Type*} [CommSemiring R] (s : Finset ι)
    (J : ι → Ideal (MvPolynomial W R)) (hJ : ∀ a ∈ s, MvPolynomial.IsMonomialIdeal (J a)) :
    MvPolynomial.IsMonomialIdeal (s.sup J) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s' _ ih =>
    rw [Finset.sup_insert]
    exact (hJ a (Finset.mem_insert_self a s')).sup
      (ih fun b hb ↦ hJ b (Finset.mem_insert_of_mem hb))

private lemma monomialIdealSupport_finsetSup_subset {ι W R : Type*} [CommSemiring R] [Nontrivial R]
    {s : Finset ι} (hs : s.Nonempty) {U : ι → Set W} {J : ι → Ideal (MvPolynomial W R)}
    (hJ_mon : ∀ a ∈ s, MvPolynomial.IsMonomialIdeal (J a))
    (hJ_supp : ∀ a ∈ s, monomialIdealSupport (J a) ⊆ U a) :
    monomialIdealSupport (s.sup J) ⊆ ⋃ a ∈ s, U a := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hJ_supp a (Finset.mem_singleton_self a)
  | cons a s' has' hs' ih =>
    have hJ_mon' : ∀ b ∈ s', MvPolynomial.IsMonomialIdeal (J b) :=
      fun b hb ↦ hJ_mon b (Finset.mem_cons_of_mem hb)
    have hsub : monomialIdealSupport (s'.sup J) ⊆ ⋃ b ∈ s', U b :=
      ih hJ_mon' fun b hb ↦ hJ_supp b (Finset.mem_cons_of_mem hb)
    rw [Finset.sup_cons]
    refine (monomialIdealSupport_sup_subset (hJ_mon a (Finset.mem_cons_self a s'))
      (isMonomialIdeal_finsetSup s' J hJ_mon')).trans ?_
    intro v hv
    simp only [Finset.mem_cons, Set.mem_iUnion, exists_prop]
    rcases hv with hv₁ | hv₂
    · exact ⟨a, Or.inl rfl, hJ_supp a (Finset.mem_cons_self a s') hv₁⟩
    · obtain ⟨b, hb, hbv⟩ := Set.mem_iUnion₂.mp (hsub hv₂)
      exact ⟨b, Or.inr hb, hbv⟩

private lemma muWeight_connectedComponent_lt_nuS [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hpos : IsPosEdgeWeight G ω) {S : Set V} {c : (graphS G ω S).ConnectedComponent}
    {r : ↑Sᶜ} (hrK : r ∈ c.supp) (hrN : r.1 ∈ setNeighbor G S) :
    muWeight c.toSimpleGraph (restrictWeight (fun x : c.supp ↦ x.1.1) ω) ⟨r, hrK⟩ <
      nuS G ω S r.1 := by
  classical
  have hF := Fintype.ofFinite V
  let ωc := restrictWeight (fun x : c.supp ↦ x.1.1) ω
  let r₀ : c.supp := ⟨r, hrK⟩
  by_cases hne : (c.toSimpleGraph.neighborSet r₀).Nonempty
  · obtain ⟨y, hy_adj, hy_eq⟩ :=
      Nat.sSup_mem (hne.image (fun y ↦ ωc s(r₀, y))) (Set.toFinite _).bddAbove
    dsimp only [ωc, r₀] at hy_eq
    erw [muWeight_def, ← hy_eq]
    have hadj : (graphS G ω S).Adj r y.1 := hy_adj
    simpa [restrictWeight_mk] using (graphS_adj.mp hadj).2.1 hrN
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [muWeight_def, hne, Set.image_empty, csSup_empty, bot_eq_zero']
    exact nuS_pos hpos hrN

private lemma exists_setNeighbor_of_isVertexCover [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Nat.card V) {C : Set V} (hC : G.IsVertexCover C)
    (hCne : C ≠ Set.univ) : (setNeighbor G Cᶜ).Nonempty := by
  have hF := Fintype.ofFinite V
  have hSne : Cᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
    hCne (by rw [← compl_compl C, hemp, Set.compl_empty])
  have hCne' : C.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : 1 < Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card h1
    obtain ⟨p⟩ := hconn a b
    cases p with
    | nil => exact absurd rfl hab
    | cons hadj _ => rcases hC hadj with h | h <;> rw [hemp] at h <;> exact h
  obtain ⟨s, hs⟩ := hSne
  obtain ⟨c, hc⟩ := hCne'
  obtain ⟨p⟩ := hconn s c
  have hex : ∀ {u v : V} (q : G.Walk u v), u ∈ Cᶜ → v ∈ C → (setNeighbor G Cᶜ).Nonempty := by
    intro u v q hu hv
    induction q with
    | nil => exact False.elim (hu hv)
    | @cons a b d hadj q ih =>
      by_cases hb : b ∈ C
      · exact ⟨b, mem_setNeighbor_iff.mpr ⟨not_not.mpr hb, a, hu, hadj.symm⟩⟩
      · exact ih hb hv
  exact hex p hs hc

/-- **Main Theorem:** Let `(G, ω)` be an increasing weighted tree, `C` a vertex
cover of `G`, and `1 ≤ t`. Then
`coordVarIdeal K C ∈ (weightedGraphEdgeIdeal K G ω ^ t).associatedPrimes`
if and only if `IsStrongVertexCover G ω C` and `sCover G ω C + 1 ≤ t`. -/
theorem coordVarIdeal_mem_associatedPrimes_weightedGraphEdgeIdeal_pow_iff {V : Type*}
    (K : Type*) [Field K] [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hG : IsIncreasingWeightedTree G ω) {C : Set V} (hC : G.IsVertexCover C)
    {t : ℕ} (ht : 1 ≤ t) :
    MvPolynomial.coordVarIdeal K C ∈ (weightedGraphEdgeIdeal K G ω ^ t).associatedPrimes ↔
      IsStrongVertexCover G ω C ∧ sCover G ω C + 1 ≤ t := by
  classical
  have hF := Fintype.ofFinite V
  by_cases hC_univ : C = Set.univ
  · subst hC_univ
    rw [MvPolynomial.coordVarIdeal_univ]
    constructor
    · intro hmem
      exact False.elim (idealOfVars_notMem_associatedPrimes_weightedGraphEdgeIdeal_pow K hG ht hmem)
    · rintro ⟨hsvc, -⟩
      exact False.elim ((isStrongVertexCover_iff.mp hsvc).2.1 rfl)
  by_cases hcard : 2 ≤ Nat.card V
  swap
  · have hsub : Subsingleton V :=
      (Fintype.card_le_one_iff_subsingleton).mp (by rw [← Nat.card_eq_fintype_card]; omega)
    have hC_empty : C = ∅ := by
      by_contra hne
      obtain ⟨v₀, hv₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
      apply hC_univ
      ext w
      simpa only [Set.mem_univ, iff_true, Subsingleton.elim w v₀] using hv₀
    subst hC_empty
    have hG_bot : G = ⊥ := by ext a b; simp [Subsingleton.elim a b]
    have hpow_bot : (weightedGraphEdgeIdeal K G ω) ^ t = ⊥ := by
      rw [hG_bot, weightedGraphEdgeIdeal_bot]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rw [pow_succ, Ideal.mul_bot]
    have hmem_bot : MvPolynomial.coordVarIdeal K (∅ : Set V) ∈
        (weightedGraphEdgeIdeal K G ω ^ t).associatedPrimes := by
      rw [hpow_bot, MvPolynomial.coordVarIdeal_empty]
      rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_def]
      have hbot_prime : (⊥ : Ideal (MvPolynomial V K)).IsPrime :=
        Ideal.isPrime_iff.mpr ⟨bot_ne_top, fun {a b} hab ↦ by
          rw [Ideal.mem_bot, mul_eq_zero] at hab; simpa [Ideal.mem_bot] using hab⟩
      refine ⟨hbot_prime, 1, ?_⟩
      have hcol : (⊥ : Ideal (MvPolynomial V K)).colon {1} = ⊥ := by
        ext r; simp [Submodule.mem_colon_singleton]
      rw [hcol, hbot_prime.radical]
    have hmin_empty : G.IsMinimalVertexCover ∅ :=
      SimpleGraph.isMinimalVertexCover_iff.mpr ⟨hC, fun D _ _ ↦ Set.empty_subset D⟩
    have hsvc_empty : IsStrongVertexCover G ω ∅ :=
      isStrongVertexCover_iff.mpr ⟨hC, hC_univ, Or.inl hmin_empty⟩
    have hs_empty : sCover G ω ∅ = 0 := by
      rw [sCover_def, Set.ncard_eq_zero (Set.toFinite _)]
      ext u
      simp only [Set.mem_ofPred_eq, isSpecialVertexOfCover_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, ⟨hw, -⟩, -⟩
      exact hw
    rw [hs_empty, zero_add]
    exact iff_of_true hmem_bot ⟨hsvc_empty, ht⟩
  have hI_mon := isMonomialIdeal_weightedGraphEdgeIdeal K G ω
  let S : Set V := Cᶜ
  have hS_indep : G.IsIndepSet S := fun u hu v hv _ huv ↦ by
    rcases hC huv with huC | hvC
    · exact hu huC
    · exact hv hvC
  have hdisj_CS : Disjoint C S := disjoint_compl_right
  have hloc_iff :
      MvPolynomial.coordVarIdeal K C ∈ (weightedGraphEdgeIdeal K G ω ^ t).associatedPrimes ↔
        MvPolynomial.coordVarIdeal K C ∈
          (varLocalizedIdeal (weightedGraphEdgeIdeal K G ω) S ^ t).associatedPrimes := by
    rw [← varLocalizedIdeal_pow hI_mon S t,
      coordVarIdeal_mem_associatedPrimes_varLocalizedIdeal_iff]
    exact ⟨fun h ↦ ⟨h, hdisj_CS⟩, And.left⟩
  rw [hloc_iff, varLocalizedIdeal_weightedGraphEdgeIdeal_eq_sup K hS_indep]
  have hsup_fin : (⨆ c : (graphS G ω S).ConnectedComponent, componentIdeal K G ω S c) =
      Finset.univ.sup (componentIdeal K G ω S) :=
    (Finset.sup_univ_eq_iSup (componentIdeal K G ω S)).symm
  rw [hsup_fin]
  let J := componentIdeal K G ω S
  let U : (graphS G ω S).ConnectedComponent → Set V :=
    fun c ↦ {v : V | ∃ hx : v ∉ S, (⟨v, hx⟩ : ↑Sᶜ) ∈ c.supp}
  have hU_range (c : (graphS G ω S).ConnectedComponent) :
      Set.range (fun x : c.supp ↦ x.1.1) = U c := by
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq, U]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1.2, x.2⟩
    · rintro ⟨hx, hxK⟩; exact ⟨⟨⟨v, hx⟩, hxK⟩, rfl⟩
  have hU_disj : (Set.univ : Set ((graphS G ω S).ConnectedComponent)).PairwiseDisjoint U := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro v ⟨hv1, h1⟩ ⟨hv2, h2⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at h1 h2
    exact hne (h1.symm.trans h2)
  have hJ_mon : ∀ c ∈ (Finset.univ : Finset ((graphS G ω S).ConnectedComponent)),
      MvPolynomial.IsMonomialIdeal (J c) := fun c _ ↦ isMonomialIdeal_componentIdeal K G ω S c
  have hJ_supp : ∀ c ∈ (Finset.univ : Finset ((graphS G ω S).ConnectedComponent)),
      monomialIdealSupport (J c) ⊆ U c := fun c _ ↦
    monomialIdealSupport_componentIdeal_subset K G ω S c
  have hN_ne : (setNeighbor G S).Nonempty :=
    exists_setNeighbor_of_isVertexCover hG.isTree.connected hcard hC hC_univ
  let s : Finset ((graphS G ω S).ConnectedComponent) := Finset.univ.filter fun c ↦ J c ≠ ⊥
  have hs_ne : s.Nonempty := by
    obtain ⟨r₀, hr₀N⟩ := hN_ne
    have hr₀S : r₀ ∈ Sᶜ := (mem_setNeighbor_iff.mp hr₀N).1
    let c₀ := (graphS G ω S).connectedComponentMk ⟨r₀, hr₀S⟩
    refine ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hbot ↦ ?_⟩⟩
    have hmem : (MvPolynomial.X r₀ : MvPolynomial V K) ^ nuS G ω S r₀ ∈ J c₀ := by
      dsimp only [J]
      rw [componentIdeal_def]
      exact Ideal.mem_sup_left (Ideal.subset_span
        ⟨⟨r₀, hr₀S⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hr₀N, rfl⟩)
    rw [hbot, Ideal.mem_bot] at hmem
    have hdeg0 : MvPolynomial.X r₀ ^ nuS G ω S r₀ ≠ (0 : MvPolynomial V K) := by
      rw [MvPolynomial.X_pow_eq_monomial]
      intro hz
      exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp hz)
    exact hdeg0 hmem
  have hsup_eq_s : Finset.univ.sup J = s.sup J := by
    refine le_antisymm ?_ (Finset.sup_mono (Finset.filter_subset _ _))
    refine Finset.sup_le fun c _ ↦ ?_
    by_cases hbot : J c = ⊥
    · rw [hbot]; exact bot_le
    · exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hbot⟩)
  rw [hsup_eq_s]
  have hs_mon : ∀ c ∈ s, MvPolynomial.IsMonomialIdeal (J c) := fun c hc ↦
    hJ_mon c (Finset.filter_subset _ _ hc)
  have hs_ne_bot : ∀ c ∈ s, J c ≠ ⊥ := fun c hc ↦ (Finset.mem_filter.mp hc).2
  have hs_supp : ∀ c ∈ s, monomialIdealSupport (J c) ⊆ U c := fun c hc ↦
    hJ_supp c (Finset.filter_subset _ _ hc)
  have hs_disj : (s : Set ((graphS G ω S).ConnectedComponent)).PairwiseDisjoint U :=
    hU_disj.subset (Set.subset_univ _)
  constructor
  · intro hmem
    have hsupp_sup : monomialIdealSupport (s.sup J) ⊆ ⋃ c ∈ s, U c :=
      monomialIdealSupport_finsetSup_subset hs_ne hs_mon hs_supp
    have hC_sub : C ⊆ ⋃ c ∈ s, U c := by
      have hsub := varSet_subset_monomialIdealSupport_of_mem_associatedPrimes
        ((isMonomialIdeal_finsetSup s J hs_mon).pow t) hmem
      have hsupp_pow := monomialIdealSupport_pow_subset (isMonomialIdeal_finsetSup s J hs_mon)
        (t := t)
      have hC_var : C ⊆ {v : V | MvPolynomial.X v ∈ MvPolynomial.coordVarIdeal K C} := by
        intro v hv
        rw [Set.mem_ofPred_eq, MvPolynomial.coordVarIdeal_def]
        exact Ideal.subset_span ⟨v, hv, rfl⟩
      exact hC_var.trans (hsub.trans (hsupp_pow.trans hsupp_sup))
    have hall_in_s : ∀ c : (graphS G ω S).ConnectedComponent, c ∈ s := by
      intro c
      by_contra hcs
      obtain ⟨⟨v, hvS⟩, hvc⟩ := c.nonempty_supp
      have hvC : v ∈ C := not_not.mp hvS
      obtain ⟨c', hc's, hvc'⟩ := Set.mem_iUnion₂.mp (hC_sub hvC)
      have hc'eq : c = c' := by
        have hvc1 : (⟨v, hvS⟩ : ↑Sᶜ) ∈ c.supp := hvc
        have hvc2 : (⟨v, hvc'.1⟩ : ↑Sᶜ) ∈ c'.supp := hvc'.2
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hvc1 hvc2
        exact hvc1.symm.trans hvc2
      exact hcs (hc'eq ▸ hc's)
    have hC_eq_union : C = ⋃ c ∈ s, U c := by
      ext v
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, U, S]
      exact ⟨fun hv ↦ ⟨(graphS G ω Cᶜ).connectedComponentMk ⟨v, not_not.mpr hv⟩,
          hall_in_s _, not_not.mpr hv, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩,
        fun ⟨_, _, hv, _⟩ ↦ not_not.mp hv⟩
    rw [hC_eq_union] at hmem
    obtain ⟨f, hf_mem, hf_sum⟩ :=
      (coordVarIdeal_mem_associatedPrimes_finsetSup_pow_iff hs_ne hs_disj hs_mon hs_ne_bot hs_supp
        (fun _ _ ↦ Set.Subset.rfl) ht).mp hmem
    have hhas_r : ∀ c : (graphS G ω S).ConnectedComponent,
        ∃ r : ↑Sᶜ, r ∈ c.supp ∧ r.1 ∈ setNeighbor G S := by
      intro c
      by_contra! hno
      have hfc := hf_mem c (hall_in_s c)
      have hJ_unr : J c = (weightedGraphEdgeIdeal K c.toSimpleGraph
          (restrictWeight (fun x : c.supp ↦ x.1.1) ω)).map
          (MvPolynomial.rename (fun x : c.supp ↦ x.1.1)) :=
        componentIdeal_eq_unrooted_of_disjoint K hno
      have hJc_pow : J c ^ f c = ((weightedGraphEdgeIdeal K c.toSimpleGraph
          (restrictWeight (fun x : c.supp ↦ x.1.1) ω)) ^ f c).map
          (MvPolynomial.rename (fun x : c.supp ↦ x.1.1)) := by
        rw [hJ_unr, Ideal.map_pow]
      have hinj : Function.Injective (fun x : c.supp ↦ x.1.1) := fun _ _ h ↦
        Subtype.ext (Subtype.ext h)
      have hideal := hfc.2
      rw [← hU_range c, hJc_pow,
        coordVarIdeal_mem_associatedPrimes_map_rename_iff_idealOfVars hinj
          ((isMonomialIdeal_weightedGraphEdgeIdeal K _ _).pow (f c))] at hideal
      exact idealOfVars_notMem_associatedPrimes_weightedGraphEdgeIdeal_pow K
        (isIncreasingWeightedTree_connectedComponent_graphS hG S c) hfc.1 hideal
    choose r_of hrK_of hrN_of using hhas_r
    have hsurj : Function.Surjective (compOfSetNeighbor G ω C) := fun c ↦ by
      refine ⟨⟨(r_of c).1, hrN_of c⟩, ?_⟩
      rw [compOfSetNeighbor_def]
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hrK_of c)
    have hsvc : IsStrongVertexCover G ω C :=
      (isStrongVertexCover_iff_surjective_compOfSetNeighbor hG).mpr ⟨hC, hC_univ, hsurj⟩
    refine ⟨hsvc, ?_⟩
    have hroot_le (c : (graphS G ω S).ConnectedComponent) :
        sRoot c.toSimpleGraph (restrictWeight (fun x : c.supp ↦ x.1.1) ω)
          ⟨r_of c, hrK_of c⟩ + 1 ≤ f c := by
      have hfc := hf_mem c (hall_in_s c)
      have hJ_root : J c = (rootedWeightedEdgeIdeal K c.toSimpleGraph
          (restrictWeight (fun x : c.supp ↦ x.1.1) ω) ⟨r_of c, hrK_of c⟩
          (nuS G ω S (r_of c).1)).map (MvPolynomial.rename (fun x : c.supp ↦ x.1.1)) :=
        componentIdeal_eq_rooted_of_mem_setNeighbor K hG (hrK_of c) (hrN_of c)
      have hJc_pow : J c ^ f c = ((rootedWeightedEdgeIdeal K c.toSimpleGraph
          (restrictWeight (fun x : c.supp ↦ x.1.1) ω) ⟨r_of c, hrK_of c⟩
          (nuS G ω S (r_of c).1)) ^ f c).map (MvPolynomial.rename (fun x : c.supp ↦ x.1.1)) := by
        rw [hJ_root, Ideal.map_pow]
      have hinj : Function.Injective (fun x : c.supp ↦ x.1.1) := fun _ _ h ↦
        Subtype.ext (Subtype.ext h)
      have hideal := hfc.2
      rw [← hU_range c, hJc_pow,
        coordVarIdeal_mem_associatedPrimes_map_rename_iff_idealOfVars hinj
          ((isMonomialIdeal_rootedWeightedEdgeIdeal K _ _ _ _).pow (f c))] at hideal
      have hTree_r := (isRootedIncreasingWeightedTree_connectedComponent_graphS hG S c).1
        (r_of c) (hrK_of c) (hrN_of c)
      have hmu_lt := muWeight_connectedComponent_lt_nuS hG.isPosEdgeWeight (hrK_of c) (hrN_of c)
      exact (idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_pow_iff K hTree_r hmu_lt
        hfc.1).mp hideal
    have he_bij : Function.Bijective (compOfSetNeighbor G ω C) :=
      ⟨injective_compOfSetNeighbor hG C, hsurj⟩
    let e := Equiv.ofBijective (compOfSetNeighbor G ω C) he_bij
    have hs_cov : sCover G ω C =
        ∑ c : (graphS G ω S).ConnectedComponent,
          sRoot c.toSimpleGraph (restrictWeight (fun x : c.supp ↦ x.1.1) ω)
            ⟨r_of c, hrK_of c⟩ := by
      rw [sCover_eq_sum_sRoot hG C, finsum_eq_sum_of_fintype]
      refine Finset.sum_equiv e (fun _ ↦ by simp) fun x _ ↦ ?_
      have hx_mem : (⟨x.1, (mem_setNeighbor_iff.mp x.2).1⟩ : ↑Sᶜ) ∈ (e x).supp :=
        mem_supp_compOfSetNeighbor G ω C x
      have hr_eq : r_of (e x) = ⟨x.1, (mem_setNeighbor_iff.mp x.2).1⟩ := by
        have hle := ncard_supp_inter_setNeighbor_le_one hG S (e x)
        rw [Set.ncard_le_one (Set.toFinite _)] at hle
        exact hle (r_of (e x)) ⟨hrK_of (e x), hrN_of (e x)⟩
          ⟨x.1, (mem_setNeighbor_iff.mp x.2).1⟩ ⟨hx_mem, x.2⟩
      congr 2
      exact hr_eq.symm
    have hs_sum : ∑ c : (graphS G ω S).ConnectedComponent,
        sRoot c.toSimpleGraph (restrictWeight (fun x : c.supp ↦ x.1.1) ω)
          ⟨r_of c, hrK_of c⟩ ≤ ∑ c ∈ s, (f c - 1) := by
      rw [show (Finset.univ : Finset ((graphS G ω S).ConnectedComponent)) = s from
        (Finset.eq_univ_iff_forall.mpr hall_in_s).symm]
      exact Finset.sum_le_sum fun c _ ↦ by have := hroot_le c; omega
    omega
  · rintro ⟨hsvc, hst⟩
    have hsurj : Function.Surjective (compOfSetNeighbor G ω C) :=
      ((isStrongVertexCover_iff_surjective_compOfSetNeighbor hG).mp hsvc).2.2
    have he_bij : Function.Bijective (compOfSetNeighbor G ω C) :=
      ⟨injective_compOfSetNeighbor hG C, hsurj⟩
    let e := Equiv.ofBijective (compOfSetNeighbor G ω C) he_bij
    have hall_in_s : ∀ c : (graphS G ω S).ConnectedComponent, c ∈ s := by
      intro c
      obtain ⟨x, hx⟩ := hsurj c
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hbot ↦ ?_⟩
      have hx_supp : (⟨x.1, (mem_setNeighbor_iff.mp x.2).1⟩ : ↑Sᶜ) ∈ c.supp := by
        rw [← hx]
        exact mem_supp_compOfSetNeighbor G ω C x
      have hmem : (MvPolynomial.X x.1 : MvPolynomial V K) ^ nuS G ω S x.1 ∈ J c := by
        dsimp only [J]
        rw [componentIdeal_def]
        exact Ideal.mem_sup_left
          (Ideal.subset_span ⟨⟨x.1, (mem_setNeighbor_iff.mp x.2).1⟩, hx_supp, x.2, rfl⟩)
      rw [hbot, Ideal.mem_bot] at hmem
      have hdeg0 : MvPolynomial.X x.1 ^ nuS G ω S x.1 ≠ (0 : MvPolynomial V K) := by
        rw [MvPolynomial.X_pow_eq_monomial]
        intro hz
        exact one_ne_zero (MvPolynomial.monomial_eq_zero.mp hz)
      exact hdeg0 hmem
    have hs_univ : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hall_in_s
    have hC_eq_union : C = ⋃ c ∈ s, U c := by
      ext v
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, U, S]
      exact ⟨fun hv ↦ ⟨(graphS G ω Cᶜ).connectedComponentMk ⟨v, not_not.mpr hv⟩,
          hall_in_s _, not_not.mpr hv, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩,
        fun ⟨_, _, hv, _⟩ ↦ not_not.mp hv⟩
    rw [hC_eq_union]
    refine (coordVarIdeal_mem_associatedPrimes_finsetSup_pow_iff hs_ne hs_disj hs_mon hs_ne_bot
      hs_supp (fun _ _ ↦ Set.Subset.rfl) ht).mpr ?_
    obtain ⟨x₀, hx₀N⟩ := hN_ne
    let c₀ := e ⟨x₀, hx₀N⟩
    have he_supp (c : (graphS G ω S).ConnectedComponent) :
        (⟨(e.symm c).1, (mem_setNeighbor_iff.mp (e.symm c).2).1⟩ : ↑Sᶜ) ∈ c.supp := by
      have hmem := mem_supp_compOfSetNeighbor G ω C (e.symm c)
      change _ ∈ (e (e.symm c)).supp at hmem
      rwa [e.apply_symm_apply] at hmem
    let sroot_c (c : (graphS G ω S).ConnectedComponent) : ℕ :=
      sRoot c.toSimpleGraph (restrictWeight (fun z : c.supp ↦ z.1.1) ω)
        ⟨⟨(e.symm c).1, (mem_setNeighbor_iff.mp (e.symm c).2).1⟩, he_supp c⟩
    have hs_cov : sCover G ω C = ∑ c ∈ s, sroot_c c := by
      rw [sCover_eq_sum_sRoot hG C, finsum_eq_sum_of_fintype, hs_univ]
      refine Finset.sum_equiv e (fun _ ↦ by simp) fun x _ ↦ ?_
      simp only [sroot_c, Equiv.symm_apply_apply]
      congr 2
    let f : (graphS G ω S).ConnectedComponent → ℕ := fun c ↦
      if c = c₀ then t - ∑ c' ∈ s.erase c₀, sroot_c c' else sroot_c c + 1
    have hc₀s : c₀ ∈ s := hall_in_s c₀
    have hsum_split : ∑ c ∈ s, sroot_c c = sroot_c c₀ + ∑ c' ∈ s.erase c₀, sroot_c c' :=
      (Finset.add_sum_erase s sroot_c hc₀s).symm
    have hfc₀_ge : sroot_c c₀ + 1 ≤ f c₀ := by
      simp only [f, ↓reduceIte]
      omega
    have hfc_ge (c : (graphS G ω S).ConnectedComponent) : sroot_c c + 1 ≤ f c := by
      by_cases hcc₀ : c = c₀
      · subst hcc₀; exact hfc₀_ge
      · simp [f, hcc₀]
    refine ⟨f, fun c _ ↦ ⟨by have := hfc_ge c; omega, ?_⟩, ?_⟩
    · have hx_supp := he_supp c
      have hJ_root : J c = (rootedWeightedEdgeIdeal K c.toSimpleGraph
          (restrictWeight (fun z : c.supp ↦ z.1.1) ω)
          ⟨⟨(e.symm c).1, (mem_setNeighbor_iff.mp (e.symm c).2).1⟩, hx_supp⟩
          (nuS G ω S (e.symm c).1)).map (MvPolynomial.rename (fun z : c.supp ↦ z.1.1)) :=
        componentIdeal_eq_rooted_of_mem_setNeighbor K hG hx_supp (e.symm c).2
      have hJc_pow : J c ^ f c = ((rootedWeightedEdgeIdeal K c.toSimpleGraph
          (restrictWeight (fun z : c.supp ↦ z.1.1) ω)
          ⟨⟨(e.symm c).1, (mem_setNeighbor_iff.mp (e.symm c).2).1⟩, hx_supp⟩
          (nuS G ω S (e.symm c).1)) ^ f c).map
          (MvPolynomial.rename (fun z : c.supp ↦ z.1.1)) := by
        rw [hJ_root, Ideal.map_pow]
      have hinj : Function.Injective (fun z : c.supp ↦ z.1.1) := fun _ _ h ↦
        Subtype.ext (Subtype.ext h)
      rw [← hU_range c, hJc_pow,
        coordVarIdeal_mem_associatedPrimes_map_rename_iff_idealOfVars hinj
          ((isMonomialIdeal_rootedWeightedEdgeIdeal K _ _ _ _).pow (f c))]
      have hTree_r := (isRootedIncreasingWeightedTree_connectedComponent_graphS hG S c).1
        ⟨(e.symm c).1, (mem_setNeighbor_iff.mp (e.symm c).2).1⟩ hx_supp (e.symm c).2
      have hmu_lt := muWeight_connectedComponent_lt_nuS hG.isPosEdgeWeight hx_supp (e.symm c).2
      exact idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_pow_of_le K hTree_r hmu_lt
        (hfc_ge c)
    · have h1 : (∑ c ∈ s, (f c - 1)) =
          (f c₀ - 1) + ∑ c ∈ s.erase c₀, (f c - 1) :=
        (Finset.add_sum_erase s (fun c ↦ f c - 1) hc₀s).symm
      have h2 : ∑ c ∈ s.erase c₀, (f c - 1) = ∑ c ∈ s.erase c₀, sroot_c c :=
        Finset.sum_congr rfl fun c hc ↦ by
          have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
          simp [f, hne]
      rw [h1, h2]
      have hfc₀_val : f c₀ = t - ∑ c' ∈ s.erase c₀, sroot_c c' := by simp [f]
      rw [hfc₀_val]
      omega

end MainCharacterization

section StabilityCorollaries

variable {V : Type*} (K : Type*)

private lemma exists_isStrongVertexCover [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    (hG : IsIncreasingWeightedTree G ω) :
    ∃ C : Set V, IsStrongVertexCover G ω C := by
  classical
  have hF := Fintype.ofFinite V
  obtain ⟨v₀, _⟩ := isIncreasingWeightedTree_iff.mp hG
  let vcs : Finset (Finset V) := Finset.univ.filter fun C : Finset V ↦ G.IsVertexCover (C : Set V)
  have hne : vcs.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun {a _} _ ↦ Or.inl (Finset.mem_univ a)⟩⟩
  obtain ⟨C₀, hC₀_mem, hC₀_min⟩ := vcs.exists_min_image Finset.card hne
  have hC₀_vc : G.IsVertexCover (C₀ : Set V) := (Finset.mem_filter.mp hC₀_mem).2
  have hC₀_ne : (C₀ : Set V) ≠ Set.univ := by
    intro huniv
    let D : Finset V := Finset.univ.erase v₀
    have hD_vc : G.IsVertexCover (D : Set V) := fun {a b} hab ↦ by
      by_cases ha : a = v₀
      · subst ha; exact Or.inr (by simp [D, hab.ne.symm])
      · exact Or.inl (by simp [D, ha])
    have hD_mem : D ∈ vcs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD_vc⟩
    have hle := hC₀_min D hD_mem
    have hcard_D : D.card = Fintype.card V - 1 := Finset.card_erase_of_mem (Finset.mem_univ v₀)
    have hcard_C₀ : C₀.card = Fintype.card V := by
      have : C₀ = Finset.univ := Finset.coe_eq_univ.mp huniv
      rw [this, Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  have hC₀_minvc : G.IsMinimalVertexCover (C₀ : Set V) := by
    rw [SimpleGraph.isMinimalVertexCover_iff]
    refine ⟨hC₀_vc, fun D hD hDC ↦ ?_⟩
    let Df : Finset V := Set.toFinset D
    have hDf_vc : G.IsVertexCover (Df : Set V) := by simpa [Df] using hD
    have hDf_mem : Df ∈ vcs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDf_vc⟩
    have hsub : Df ⊆ C₀ := fun x hx ↦ hDC ((Set.mem_toFinset).mp hx)
    have hcard_le := hC₀_min Df hDf_mem
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_le
    intro x hxC₀
    rw [← heq] at hxC₀
    simpa [Df] using hxC₀
  exact ⟨(C₀ : Set V), isStrongVertexCover_iff.mpr ⟨hC₀_vc, hC₀_ne, Or.inl hC₀_minvc⟩⟩

/-- **Corollary:** For any increasing weighted tree `(G, ω)`,
`assInfty (weightedGraphEdgeIdeal K G ω) = {coordVarIdeal K C | IsStrongVertexCover G ω C}`. -/
theorem assInfty_weightedGraphEdgeIdeal [Field K] [Finite V] {G : SimpleGraph V}
    {ω : Sym2 V → ℕ} (hG : IsIncreasingWeightedTree G ω) :
    assInfty (weightedGraphEdgeIdeal K G ω) =
      MvPolynomial.coordVarIdeal K '' {C : Set V | IsStrongVertexCover G ω C} := by
  classical
  let S_sc : Set ℕ :=
    (fun C : Set V ↦ sCover G ω C + 1) '' {C : Set V | IsStrongVertexCover G ω C}
  have hS_fin : S_sc.Finite := (Set.toFinite _).image _
  obtain ⟨C₀, hC₀⟩ := exists_isStrongVertexCover hG
  have hS_ne : S_sc.Nonempty := ⟨sCover G ω C₀ + 1, C₀, hC₀, rfl⟩
  let M : ℕ := sSup S_sc
  have hM1 : 1 ≤ M := (Nat.le_add_left 1 _).trans (le_csSup hS_fin.bddAbove ⟨C₀, hC₀, rfl⟩)
  have hmem_ge (t : ℕ) (ht : M ≤ t) :
      (weightedGraphEdgeIdeal K G ω ^ t).associatedPrimes =
        MvPolynomial.coordVarIdeal K '' {C : Set V | IsStrongVertexCover G ω C} := by
    ext P
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hP
      obtain ⟨C, hC_vc, rfl⟩ :=
        exists_isVertexCover_eq_coordVarIdeal_of_mem_associatedPrimes K hG.isPosEdgeWeight
          (hM1.trans ht) hP
      exact ⟨C, ((coordVarIdeal_mem_associatedPrimes_weightedGraphEdgeIdeal_pow_iff K hG hC_vc
        (hM1.trans ht)).mp hP).1, rfl⟩
    · rintro ⟨C, hC_svc, rfl⟩
      have hC_le : sCover G ω C + 1 ≤ t :=
        (le_csSup hS_fin.bddAbove ⟨C, hC_svc, rfl⟩).trans ht
      exact (coordVarIdeal_mem_associatedPrimes_weightedGraphEdgeIdeal_pow_iff K hG
        (isStrongVertexCover_iff.mp hC_svc).1 (hM1.trans ht)).mpr ⟨hC_svc, hC_le⟩
  have hstab_ne :
      {t₀ : ℕ | 1 ≤ t₀ ∧ ∀ t ≥ t₀, (weightedGraphEdgeIdeal K G ω ^ t).associatedPrimes =
        (weightedGraphEdgeIdeal K G ω ^ t₀).associatedPrimes}.Nonempty :=
    ⟨M, hM1, fun t ht ↦ (hmem_ge t ht).trans (hmem_ge M le_rfl).symm⟩
  have hle_M : astab (weightedGraphEdgeIdeal K G ω) ≤ M :=
    astab_le hM1 fun t ht ↦ (hmem_ge t ht).trans (hmem_ge M le_rfl).symm
  rw [← associatedPrimes_pow_eq_assInfty_of_ge hstab_ne hle_M]
  exact hmem_ge M le_rfl

/-- **Corollary:** For any increasing weighted tree `(G, ω)`,
`astab (weightedGraphEdgeIdeal K G ω) = max {sCover G ω C + 1 | IsStrongVertexCover G ω C}`. -/
theorem astab_weightedGraphEdgeIdeal [Field K] [Finite V] {G : SimpleGraph V}
    {ω : Sym2 V → ℕ} (hG : IsIncreasingWeightedTree G ω) :
    astab (weightedGraphEdgeIdeal K G ω) =
      sSup ((fun C : Set V ↦ sCover G ω C + 1) '' {C : Set V | IsStrongVertexCover G ω C}) := by
  classical
  let S_sc : Set ℕ :=
    (fun C : Set V ↦ sCover G ω C + 1) '' {C : Set V | IsStrongVertexCover G ω C}
  have hS_fin : S_sc.Finite := (Set.toFinite _).image _
  obtain ⟨C₀, hC₀⟩ := exists_isStrongVertexCover hG
  have hS_ne : S_sc.Nonempty := ⟨sCover G ω C₀ + 1, C₀, hC₀, rfl⟩
  let M : ℕ := sSup S_sc
  have hM1 : 1 ≤ M := (Nat.le_add_left 1 _).trans (le_csSup hS_fin.bddAbove ⟨C₀, hC₀, rfl⟩)
  have hmem_ge (t : ℕ) (ht : M ≤ t) (C : Set V) (hC_svc : IsStrongVertexCover G ω C) :
      MvPolynomial.coordVarIdeal K C ∈ (weightedGraphEdgeIdeal K G ω ^ t).associatedPrimes :=
    (coordVarIdeal_mem_associatedPrimes_weightedGraphEdgeIdeal_pow_iff K hG
      (isStrongVertexCover_iff.mp hC_svc).1 (hM1.trans ht)).mpr
      ⟨hC_svc, (le_csSup hS_fin.bddAbove ⟨C, hC_svc, rfl⟩).trans ht⟩
  have hstab_M : ∀ t ≥ M, (weightedGraphEdgeIdeal K G ω ^ t).associatedPrimes =
      (weightedGraphEdgeIdeal K G ω ^ M).associatedPrimes := by
    intro t ht
    ext P
    constructor
    · intro hP
      obtain ⟨C, hC_vc, rfl⟩ :=
        exists_isVertexCover_eq_coordVarIdeal_of_mem_associatedPrimes K hG.isPosEdgeWeight
          (hM1.trans ht) hP
      have hsvc := ((coordVarIdeal_mem_associatedPrimes_weightedGraphEdgeIdeal_pow_iff K hG hC_vc
        (hM1.trans ht)).mp hP).1
      exact hmem_ge M le_rfl C hsvc
    · intro hP
      obtain ⟨C, hC_vc, rfl⟩ :=
        exists_isVertexCover_eq_coordVarIdeal_of_mem_associatedPrimes K hG.isPosEdgeWeight hM1 hP
      have hsvc := ((coordVarIdeal_mem_associatedPrimes_weightedGraphEdgeIdeal_pow_iff K hG hC_vc
        hM1).mp hP).1
      exact hmem_ge t ht C hsvc
  have hstab_ne :
      {t₀ : ℕ | 1 ≤ t₀ ∧ ∀ t ≥ t₀, (weightedGraphEdgeIdeal K G ω ^ t).associatedPrimes =
        (weightedGraphEdgeIdeal K G ω ^ t₀).associatedPrimes}.Nonempty :=
    ⟨M, hM1, hstab_M⟩
  refine le_antisymm (astab_le hM1 hstab_M) ?_
  obtain ⟨ht₀, hstab⟩ := astab_spec hstab_ne
  refine csSup_le hS_ne ?_
  rintro _ ⟨C, hC_svc, rfl⟩
  let t := max (astab (weightedGraphEdgeIdeal K G ω)) (sCover G ω C + 1)
  have hmem_t : MvPolynomial.coordVarIdeal K C ∈
      (weightedGraphEdgeIdeal K G ω ^ t).associatedPrimes :=
    (coordVarIdeal_mem_associatedPrimes_weightedGraphEdgeIdeal_pow_iff K hG
      (isStrongVertexCover_iff.mp hC_svc).1 (by omega)).mpr ⟨hC_svc, le_max_right _ _⟩
  rw [hstab t (le_max_left _ _)] at hmem_t
  exact ((coordVarIdeal_mem_associatedPrimes_weightedGraphEdgeIdeal_pow_iff K hG
    (isStrongVertexCover_iff.mp hC_svc).1 ht₀).mp hmem_t).2

end StabilityCorollaries

end Papers.arxiv_2509_04774

end
