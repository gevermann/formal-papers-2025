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

public import Papers.arxiv_2509_04774.RootedEdgeIdeal

/-!
# Sufficiency for Associated Primes of Rooted Weighted Edge Ideals

This module proves the sufficiency direction for the homogeneous maximal ideal
`MvPolynomial.idealOfVars` to be an associated prime of `(rootedWeightedEdgeIdeal K G ω v m) ^ t`
when `(G, ω, v)` is an increasing weighted tree and `m > muWeight G ω v`, together with the colon
power reduction and path-lifting helpers reused for necessity in `RootedAssociatedPrimes`.

## Main declarations

- `Papers.arxiv_2509_04774.colon_pow_rootedWeightedEdgeIdeal_leaf_eq`:
  colon reduction `((v^m, I(G_ω)) ^ t : (x y)^{ω(xy)}) = (v^m, I(G_ω)) ^ (t - 1)` at a leaf `y`
  whose incident edge weight is minimal around its unique neighbor `x`.
- `Papers.arxiv_2509_04774.idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_pow_of_le`:
  sufficiency: for `(G_ω, v)` an increasing weighted tree and `m > μ(v)`,
  `s(v, G_ω) + 1 ≤ t` implies `idealOfVars V K ∈ Ass((v^m, I(G_ω))^t)`.

## Source correspondence

- Section 2 (`\label{sG1}`, `main.tex`, lines 399–483):
  `idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_pow_of_le`.

## Formalization Notes

None (the proof of `\label{sG1}` in `main.tex:443` handles the case where the root `v` is itself
a leaf on a longest path of length `2` cleanly by replacing `L_G(v_{s-1}) \ {v_s}` with
`L_G(v_{s-1}) \ {v_s, v}`; the theorem statement holds verbatim).
-/

public section

namespace Papers.arxiv_2509_04774

section RootedHelpers

variable {V : Type*} (K : Type*)

/-- Every graph on at most `2` vertices is a star centered at any vertex `v`. -/
theorem isStarAt_of_card_le_two [Finite V] {G : SimpleGraph V} (hcard : Nat.card V ≤ 2)
    (v : V) : IsStarAt G v := by
  classical
  have := Fintype.ofFinite V
  refine isStarAt_iff.mpr fun a b hab ↦ ?_
  by_contra! hnot
  have hsub : ({a, b, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem (by simp [hab.ne, hnot.1]),
    Finset.card_insert_of_notMem (by simp [hnot.2]), Finset.card_singleton] at hsub
  rw [Nat.card_eq_fintype_card] at hcard
  omega

/-- Colon power reduction at a leaf `y ≠ v` with unique neighbor `x` whose incident edge weight
is minimal among edges at `x`, for `rootedWeightedEdgeIdeal K G ω v m` with `m > μ(v)`. -/
theorem colon_pow_rootedWeightedEdgeIdeal_leaf_eq [CommSemiring K] [Nontrivial K] [Finite V]
    {G : SimpleGraph V} {ω : Sym2 V → ℕ} (hpos : IsPosEdgeWeight G ω) {v y x : V}
    (hy : G.IsLeaf y) (hyx : G.Adj y x) (hyv : y ≠ v) {m : ℕ} (hm : muWeight G ω v < m)
    (hmin_x : ∀ z : V, G.Adj x z → ω s(y, x) ≤ ω s(x, z)) {t : ℕ} (ht : 2 ≤ t) :
    (rootedWeightedEdgeIdeal K G ω v m ^ t).colon
        ({MvPolynomial.X x ^ ω s(y, x) * MvPolynomial.X y ^ ω s(y, x)} :
          Set (MvPolynomial V K)) =
      rootedWeightedEdgeIdeal K G ω v m ^ (t - 1) := by
  have hJ := isMonomialIdeal_rootedWeightedEdgeIdeal K G ω v m
  have hmin := minimalMonomialExponents_rootedWeightedEdgeIdeal_of_lt K hpos hm
  refine colon_pow_monomial_pair_eq_pow_sub_one hJ ?_ ?_ ?_ ht
  · rw [hmin]
    exact Or.inr ⟨x, y, hyx.symm, by rw [weightedSymEdgeExponent_def, Sym2.eq_swap]⟩
  · intro α hα hne
    rw [hmin] at hα
    rcases hα with rfl | ⟨a, b, hab, rfl⟩
    · exact Finsupp.single_eq_of_ne hyv
    · by_contra hαy
      have hy_in : y = a ∨ y = b := by
        by_contra! hnot
        exact hαy (weightedSymEdgeExponent_apply_of_ne ω hnot.1 hnot.2)
      rcases hy_in with rfl | rfl
      · have hbx : b = x := hy.eq_of_adj hab hyx
        subst hbx
        exact hne (by simp only [weightedSymEdgeExponent_def, add_comm])
      · have hax : a = x := hy.eq_of_adj hab.symm hyx
        subst hax
        exact hne (by simp only [weightedSymEdgeExponent_def, Sym2.eq_swap])
  · intro α hα hαx
    rw [hmin] at hα
    rcases hα with rfl | ⟨a, b, hab, rfl⟩
    · by_cases hxv : x = v
      · subst hxv
        rw [Finsupp.single_eq_same]
        rw [Sym2.eq_swap]
        exact ((le_muWeight_of_adj hyx.symm).trans_lt hm).le
      · exact False.elim (hαx (Finsupp.single_eq_of_ne hxv))
    · have hx_in : x = a ∨ x = b := by
        by_contra! hnot
        exact hαx (weightedSymEdgeExponent_apply_of_ne ω hnot.1 hnot.2)
      rcases hx_in with rfl | rfl
      · rw [weightedSymEdgeExponent_apply_left hab.ne]
        exact hmin_x b hab
      · rw [weightedSymEdgeExponent_apply_right hab.ne]
        simpa only [Sym2.eq_swap] using hmin_x a hab.symm

/-- When a monomial `β` has `β y < ω s(y, x)` at a non-root leaf `y ≠ v` with unique neighbor `x`,
membership in `(rootedWeightedEdgeIdeal K G ω v m) ^ t` drops the `y`-coordinate and restricts to
`G.induce {y}ᶜ`. -/
theorem filter_mem_rootedWeightedEdgeIdeal_pow_of_lt (K : Type*) [CommSemiring K]
    [Nontrivial K] [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ} (hpos : IsPosEdgeWeight G ω)
    {v y x : V} (hy : G.IsLeaf y) (hyx : G.Adj y x) (hyv : y ≠ v) {m : ℕ}
    (hm : muWeight G ω v < m) {β : V →₀ ℕ} (hβy : β y < ω s(y, x)) {t : ℕ}
    (hmem : MvPolynomial.monomial β (1 : K) ∈ rootedWeightedEdgeIdeal K G ω v m ^ t) :
    MvPolynomial.monomial (β.subtypeDomain (· ∈ ({y}ᶜ : Set V))) (1 : K) ∈
      rootedWeightedEdgeIdeal K (G.induce {y}ᶜ) (restrictWeight Subtype.val ω)
        ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩ m ^ t := by
  classical
  set J := rootedWeightedEdgeIdeal K G ω v m
  have hJ := isMonomialIdeal_rootedWeightedEdgeIdeal K G ω v m
  have hmin := minimalMonomialExponents_rootedWeightedEdgeIdeal_of_lt K hpos hm
  let α : V →₀ ℕ := β.filter (· ∈ ({y}ᶜ : Set V))
  have hαy : α y = 0 := Finsupp.filter_apply_neg (· ∈ ({y}ᶜ : Set V)) β (by simp)
  have hsub_eq : α.subtypeDomain (· ∈ ({y}ᶜ : Set V)) =
      β.subtypeDomain (· ∈ ({y}ᶜ : Set V)) := by
    ext ⟨w, hw⟩
    exact Finsupp.filter_apply_pos (· ∈ ({y}ᶜ : Set V)) β hw
  suffices hα_mem : MvPolynomial.monomial α (1 : K) ∈ J ^ t by
    rw [← hsub_eq]
    exact (mem_rootedWeightedEdgeIdeal_pow_compl_singleton_iff K hpos hyv m hαy t).mp hα_mem
  obtain ⟨f, hf, hfle⟩ :=
    hJ.mem_monomialUpperSet_pow_iff.mp (MvPolynomial.mem_monomialUpperSet_iff.mpr hmem)
  have hsub : ∀ j : Fin t,
      ∃ γ_j ∈ MvPolynomial.monomialUpperSet J, γ_j ≤ f j ∧ γ_j y = 0 := by
    intro j
    obtain ⟨δ, hδmin, hδle⟩ := MvPolynomial.exists_minimalMonomialExponents_le (hf j)
    have hδy : δ y = 0 := by
      rw [hmin] at hδmin
      rcases hδmin with rfl | ⟨a, b, hab, rfl⟩
      · exact Finsupp.single_eq_of_ne hyv
      · by_contra hy_ne
        have hy_in : y = a ∨ y = b := by
          by_contra! hnot
          exact hy_ne (weightedSymEdgeExponent_apply_of_ne ω hnot.1 hnot.2)
        have hδy_eq : weightedSymEdgeExponent ω a b y = ω s(y, x) := by
          rcases hy_in with rfl | rfl
          · have hbx : b = x := hy.eq_of_adj hab hyx
            subst hbx
            exact weightedSymEdgeExponent_apply_left hab.ne
          · have hax : a = x := hy.eq_of_adj hab.symm hyx
            subst hax
            rw [weightedSymEdgeExponent_apply_right hab.ne, Sym2.eq_swap]
        have h1 : f j y ≤ (∑ k : Fin t, f k) y := by
          rw [Finset.sum_apply']
          exact Finset.single_le_sum (fun k _ ↦ Nat.zero_le (f k y)) (Finset.mem_univ j)
        have h2 := (hδle y).trans (h1.trans (hfle y))
        omega
    exact ⟨δ, hδmin.prop, hδle, hδy⟩
  choose g hg_mem hg_le hgy using hsub
  have hsum_le : ∑ j : Fin t, g j ≤ α := fun z ↦ by
    by_cases hzy : z = y
    · subst hzy
      have h0 : (∑ j : Fin t, g j) z = 0 := by
        rw [Finset.sum_apply']
        exact Finset.sum_eq_zero fun j _ ↦ hgy j
      rw [h0]
      exact Nat.zero_le _
    · have h1 : (∑ j : Fin t, g j) z ≤ (∑ j : Fin t, f j) z := by
        rw [Finset.sum_apply', Finset.sum_apply']
        exact Finset.sum_le_sum fun j _ ↦ hg_le j z
      have h2 := hfle z
      have hαz : α z = β z := Finsupp.filter_apply_pos (· ∈ ({y}ᶜ : Set V)) β hzy
      rw [hαz]
      exact h1.trans h2
  rw [← MvPolynomial.mem_monomialUpperSet_iff, hJ.mem_monomialUpperSet_pow_iff]
  exact ⟨g, hg_mem, hsum_le⟩

/-- Constructing the unique simple path `q : G.Walk (p.getVert (p.length - 1)) v` from a longest
path `p : G.Walk v u` of length `≥ 2`. -/
theorem exists_path_penultimate_to_root {G : SimpleGraph V} {v u : V}
    (p : G.Walk v u) (hp : p.IsPath) (hlen : 2 ≤ p.length) :
    ∃ q : G.Walk (p.getVert (p.length - 1)) v,
      q.IsPath ∧ 1 ≤ q.length ∧ q.snd = p.getVert (p.length - 2) := by
  let d : G.Walk v (p.getVert (p.length - 1)) := p.take (p.length - 1)
  have hd_path : d.IsPath := hp.take (p.length - 1)
  have hd_len : d.length = p.length - 1 := by
    change (p.take (p.length - 1)).length = p.length - 1
    rw [SimpleGraph.Walk.take_length]
    exact inf_of_le_left (by omega)
  let q : G.Walk (p.getVert (p.length - 1)) v := d.reverse
  refine ⟨q, hd_path.reverse, ?_, ?_⟩
  · change d.reverse.length ≥ 1
    rw [SimpleGraph.Walk.length_reverse, hd_len]
    omega
  · change q.getVert 1 = p.getVert (p.length - 2)
    rw [show q = d.reverse from rfl, SimpleGraph.Walk.getVert_reverse, hd_len]
    change (p.take (p.length - 1)).getVert (p.length - 1 - 1) = p.getVert (p.length - 2)
    rw [SimpleGraph.Walk.take_getVert, inf_of_le_right (by omega), Nat.sub_sub]

/-- Constructing the simple path `q₂ : G.Walk (p.getVert (p.length - 2)) v` from a path
`p : G.Walk v u` of length `≥ 3`, whose `snd` vertex satisfies `ω(v_{s-1}, v_{s-2}) ≤ ω(v_{s-2},
q₂.snd)`. -/
theorem exists_path_pred2_to_root [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    {v u : V} (hG : IsRootedIncreasingWeightedTree G ω v) (p : G.Walk v u) (hp : p.IsPath)
    (hlen : 3 ≤ p.length) :
    ∃ q : G.Walk (p.getVert (p.length - 2)) v,
      q.IsPath ∧ 1 ≤ q.length ∧
        ω s(p.getVert (p.length - 1), p.getVert (p.length - 2)) ≤
          ω s(p.getVert (p.length - 2), q.snd) := by
  let d : G.Walk v (p.getVert (p.length - 2)) := p.take (p.length - 2)
  have hd_path : d.IsPath := hp.take (p.length - 2)
  have hd_len : d.length = p.length - 2 := by
    change (p.take (p.length - 2)).length = p.length - 2
    rw [SimpleGraph.Walk.take_length]
    exact inf_of_le_left (by omega)
  let q : G.Walk (p.getVert (p.length - 2)) v := d.reverse
  refine ⟨q, hd_path.reverse, ?_, ?_⟩
  · change d.reverse.length ≥ 1
    rw [SimpleGraph.Walk.length_reverse, hd_len]
    omega
  · have hinc := isIncreasingWalk_iff_getVert.mp
      (isIncreasingWalk_of_isPath_to_root hG p.reverse hp.reverse) 1
      (by simp only [SimpleGraph.Walk.length_reverse]; omega)
    have hrev1 : p.reverse.getVert 1 = p.getVert (p.length - 1) := by
      rw [SimpleGraph.Walk.getVert_reverse]
    have hrev2 : p.reverse.getVert (1 + 1) = p.getVert (p.length - 2) := by
      rw [SimpleGraph.Walk.getVert_reverse]
    have hrev3 : p.reverse.getVert (1 + 2) = p.getVert (p.length - 3) := by
      rw [SimpleGraph.Walk.getVert_reverse]
    have hqsnd : q.snd = p.getVert (p.length - 3) := by
      change d.reverse.getVert 1 = p.getVert (p.length - 3)
      rw [SimpleGraph.Walk.getVert_reverse, hd_len]
      change (p.take (p.length - 2)).getVert (p.length - 2 - 1) = p.getVert (p.length - 3)
      rw [SimpleGraph.Walk.take_getVert, inf_of_le_right (by omega), Nat.sub_sub]
    rw [hrev1, hrev2, hrev3] at hinc
    rw [hqsnd]
    exact hinc

/-- Case 1 induction step for `\label{sG1}`: lifting `idealOfVars` as an associated prime from
`G.induce {y}ᶜ` to `G` along a pendant `x y` satisfying Case 1 conditions (1)–(4). -/
private lemma sG1_case1_lift [Field K] [Finite V] {G : SimpleGraph V} {ω : Sym2 V → ℕ}
    {v y x : V} (hpos : IsPosEdgeWeight G ω) (hy : G.IsLeaf y) (hyx : G.Adj y x) (hyv : y ≠ v)
    {m : ℕ} (hm : muWeight G ω v < m)
    (hmin_x : ∀ z : V, G.Adj x z → ω s(y, x) ≤ ω s(x, z))
    (hcond4 : (∃ r ∈ G.leafNeighbors x, r ≠ y ∧ r ≠ v) ∨
      ∀ z : V, G.Adj x z → z ≠ y → ω s(y, x) < ω s(x, z))
    {t : ℕ} (ht : 1 ≤ t)
    (hind : MvPolynomial.idealOfVars ({y}ᶜ : Set V) K ∈
      (rootedWeightedEdgeIdeal K (G.induce {y}ᶜ) (restrictWeight Subtype.val ω)
        ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩ m ^ t).associatedPrimes) :
    MvPolynomial.idealOfVars V K ∈ (rootedWeightedEdgeIdeal K G ω v m ^ t).associatedPrimes := by
  classical
  let U : Set V := {y}ᶜ
  let v' : U := ⟨v, Set.mem_compl_singleton_iff.mpr hyv.symm⟩
  let x' : U := ⟨x, hyx.ne.symm⟩
  let G' := G.induce U
  let ω' := restrictWeight (Subtype.val : U → V) ω
  let J := rootedWeightedEdgeIdeal K G ω v m
  let J' := rootedWeightedEdgeIdeal K G' ω' v' m
  have hJ : MvPolynomial.IsMonomialIdeal J := isMonomialIdeal_rootedWeightedEdgeIdeal K G ω v m
  have hJ' : MvPolynomial.IsMonomialIdeal J' :=
    isMonomialIdeal_rootedWeightedEdgeIdeal K G' ω' v' m
  rw [← MvPolynomial.coordVarIdeal_univ] at hind ⊢
  obtain ⟨α', hcol'⟩ :=
    ((hJ'.pow t).mem_associatedPrimes_iff_exists_monomial_colon Set.univ).mp hind
  rw [MvPolynomial.coordVarIdeal_univ] at hcol'
  have hα'_not : MvPolynomial.monomial α' (1 : K) ∉ J' ^ t := by
    intro hmem
    apply (MvPolynomial.isPrime_idealOfVars U K).ne_top
    rw [← hcol']
    exact eq_top_iff.mpr fun q _ ↦
      Submodule.mem_colon_singleton.mpr ((J' ^ t).mul_mem_left q hmem)
  let α : V →₀ ℕ := Finsupp.mapDomain Subtype.val α'
  have hα_y : α y = 0 := by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨⟨u, hu⟩, heq⟩
    exact hu heq
  have hα_sub : α.subtypeDomain (· ∈ U) = α' := by
    ext u
    exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective α' u
  have hα_val (u : U) : α u.1 = α' u :=
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective α' u
  let β : V →₀ ℕ := α + Finsupp.single y (ω s(y, x) - 1)
  have hβ_y : β y = ω s(y, x) - 1 := by
    simp only [β, Finsupp.add_apply, hα_y, Finsupp.single_eq_same, zero_add]
  have hβ_not : MvPolynomial.monomial β (1 : K) ∉ J ^ t := by
    intro hmem
    have hsub_β : β.subtypeDomain (· ∈ U) = α' := by
      ext ⟨w, hw⟩
      have hwy : w ≠ y := hw
      simp only [β, Finsupp.subtypeDomain_apply, Finsupp.add_apply, hα_val ⟨w, hw⟩,
        Finsupp.single_eq_of_ne hwy, add_zero]
    have hmem' := filter_mem_rootedWeightedEdgeIdeal_pow_of_lt K hpos hy hyx hyv hm
      (by rw [hβ_y]; have := hpos.pos hyx; omega) hmem
    rw [hsub_β] at hmem'
    exact hα'_not hmem'
  have hα_col_z (z : U) : MvPolynomial.monomial (Finsupp.single z 1 + α') (1 : K) ∈ J' ^ t := by
    have hz_mem : MvPolynomial.X z ∈ (J' ^ t).colon
        ({MvPolynomial.monomial α' (1 : K)} : Set (MvPolynomial U K)) := by
      rw [hcol', ← MvPolynomial.coordVarIdeal_univ, MvPolynomial.coordVarIdeal_def]
      exact Ideal.subset_span ⟨z, Set.mem_univ _, rfl⟩
    rwa [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul] at hz_mem
  have hcol_ne_y {z : V} (hzy : z ≠ y) :
      MvPolynomial.monomial (Finsupp.single z 1 + β) (1 : K) ∈ J ^ t := by
    let z' : U := ⟨z, hzy⟩
    have h1 : MvPolynomial.monomial ((Finsupp.single z 1 + α).subtypeDomain (· ∈ U)) (1 : K) ∈
        J' ^ t := by
      have heq : (Finsupp.single z 1 + α).subtypeDomain (· ∈ U) = Finsupp.single z' 1 + α' := by
        ext ⟨w, hw⟩
        simp only [Finsupp.subtypeDomain_apply, Finsupp.add_apply, hα_val ⟨w, hw⟩]
        by_cases hwz : w = z
        · subst hwz
          have hz_eq : (⟨w, hw⟩ : U) = z' := rfl
          rw [hz_eq, Finsupp.single_eq_same, Finsupp.single_eq_same]
        · have hz_ne : (⟨w, hw⟩ : U) ≠ z' := fun h ↦ hwz (congr_arg Subtype.val h)
          rw [Finsupp.single_eq_of_ne hwz, Finsupp.single_eq_of_ne hz_ne]
      rw [heq]
      exact hα_col_z z'
    have h2 : MvPolynomial.monomial (Finsupp.single z 1 + α) (1 : K) ∈ J ^ t :=
      (mem_rootedWeightedEdgeIdeal_pow_compl_singleton_iff K hpos hyv m
        (by simp [hα_y, hzy.symm]) t).mpr h1
    exact MvPolynomial.monomial_one_mem_of_le (fun w ↦ by
      simp only [β, Finsupp.add_apply]
      omega) h2
  have hex_x_decomp : α' - Finsupp.single x' (ω s(y, x)) ∈ MvPolynomial.monomialUpperSet
      (J' ^ (t - 1)) ∧ ω s(y, x) ≤ α' x' := by
    have hm_pos : muWeight G' ω' v' < m :=
      (muWeight_induce_compl_singleton_le (Set.mem_compl_singleton_iff.mpr hyv.symm)).trans_lt hm
    have hpos' : IsPosEdgeWeight G' ω' := isPosEdgeWeight_iff.mpr fun _ _ h ↦ by
      dsimp only [ω']; rw [restrictWeight_mk]; exact hpos.pos h
    have hmin' := minimalMonomialExponents_rootedWeightedEdgeIdeal_of_lt K hpos' hm_pos
    rcases hcond4 with ⟨r, ⟨hrx, hr_leaf⟩, hry, hrv⟩ | hlt_all
    · let r' : U := ⟨r, hry⟩
      have hr'_mem : MvPolynomial.monomial (Finsupp.single r' 1 + α') (1 : K) ∈ J' ^ t :=
        hα_col_z r'
      obtain ⟨g, hg, hgle⟩ := hJ'.mem_monomialUpperSet_pow_iff.mp
        (MvPolynomial.mem_monomialUpperSet_iff.mpr hr'_mem)
      have hmin_ex (j : Fin t) : ∃ δ ∈ MvPolynomial.minimalMonomialExponents J', δ ≤ g j :=
        MvPolynomial.exists_minimalMonomialExponents_le (hg j)
      choose f hf_min hf_le using hmin_ex
      have hfle : ∑ j : Fin t, f j ≤ Finsupp.single r' 1 + α' :=
        (Finset.sum_le_sum fun j _ ↦ hf_le j).trans hgle
      have hex_r : ∃ j₀ : Fin t, f j₀ r' ≠ 0 := by
        by_contra! hno
        have hsum_le : ∑ j : Fin t, f j ≤ α' := fun w ↦ by
          by_cases hwr : w = r'
          · subst hwr
            have h0 : (∑ j : Fin t, f j) r' = 0 := by
              rw [Finset.sum_apply']
              exact Finset.sum_eq_zero fun j _ ↦ hno j
            rw [h0]; exact Nat.zero_le _
          · have hw := hfle w
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hwr, zero_add] at hw
            exact hw
        have hmem_bad : MvPolynomial.monomial α' (1 : K) ∈ J' ^ t := by
          rw [← MvPolynomial.mem_monomialUpperSet_iff, hJ'.mem_monomialUpperSet_pow_iff]
          exact ⟨f, fun j ↦ (hf_min j).prop, hsum_le⟩
        exact hα'_not hmem_bad
      obtain ⟨j₀, hj₀⟩ := hex_r
      have hf_eq : f j₀ = weightedSymEdgeExponent ω' x' r' := by
        have hmin0 := hf_min j₀
        rw [hmin'] at hmin0
        rcases hmin0 with h_v | ⟨a, b, hab, hf_v⟩
        · have hr'v' : r' ≠ v' := fun h ↦ hrv (congr_arg Subtype.val h)
          exact False.elim (hj₀ (by rw [h_v]; exact Finsupp.single_eq_of_ne hr'v'))
        · rw [hf_v] at hj₀ ⊢
          have hr_in : r' = a ∨ r' = b := by
            by_contra! hnot
            exact hj₀ (weightedSymEdgeExponent_apply_of_ne ω' hnot.1 hnot.2)
          rcases hr_in with rfl | rfl
          · have hbx : b = x' := Subtype.ext (hr_leaf.eq_of_adj hab hrx.symm)
            subst hbx
            rw [weightedSymEdgeExponent_symm]
          · have hax : a = x' := Subtype.ext (hr_leaf.eq_of_adj hab.symm hrx.symm)
            subst hax
            rfl
      have hxr_ge : ω s(y, x) ≤ ω s(x, r) := hmin_x r hrx
      have hfx' : ω s(x, r) ≤ f j₀ x' := by
        rw [hf_eq, weightedSymEdgeExponent_apply_left ((fun h ↦ hrx.ne (congr_arg Subtype.val h)))]
        dsimp only [ω']
        rw [restrictWeight_mk]
      have hfr' : ω s(x, r) ≤ f j₀ r' := by
        rw [hf_eq, weightedSymEdgeExponent_apply_right (fun h ↦ hrx.ne (congr_arg Subtype.val h))]
        dsimp only [ω']
        rw [restrictWeight_mk]
      have hpos_xr : 1 ≤ ω s(x, r) := hpos.pos hrx
      have hα_x' : ω s(y, x) ≤ α' x' := by
        have hx1 := hfle x'
        have hx2 : f j₀ x' ≤ (∑ j : Fin t, f j) x' := by
          rw [Finset.sum_apply']
          exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (f j x')) (Finset.mem_univ j₀)
        have hne_xr : x' ≠ r' := fun h ↦ hrx.ne (congr_arg Subtype.val h)
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne_xr, zero_add] at hx1
        omega
      refine ⟨?_, hα_x'⟩
      obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      subst hk
      rw [Nat.add_sub_cancel, hJ'.mem_monomialUpperSet_pow_iff]
      let f' : Fin k → U →₀ ℕ := fun i ↦ f (j₀.succAbove i)
      refine ⟨f', fun i ↦ (hf_min _).prop, fun w ↦ ?_⟩
      have hw := hfle w
      have hsum_w : (∑ j : Fin (k + 1), f j) w = f j₀ w + (∑ i : Fin k, f' i) w := by
        rw [Finset.sum_apply', Finset.sum_apply', Fin.sum_univ_succAbove _ j₀]
      rw [hsum_w] at hw
      rw [Finsupp.tsub_apply]
      by_cases hwx : w = x'
      · subst hwx
        have hne_xr : x' ≠ r' := (fun h ↦ hrx.ne (congr_arg Subtype.val h))
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne_xr, zero_add] at hw
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hwx, Nat.sub_zero]
        by_cases hwr : w = r'
        · subst hwr
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at hw
          omega
        · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hwr, zero_add] at hw
          omega
    · have hx'_mem : MvPolynomial.monomial (Finsupp.single x' 1 + α') (1 : K) ∈ J' ^ t :=
        hα_col_z x'
      obtain ⟨g, hg, hgle⟩ := hJ'.mem_monomialUpperSet_pow_iff.mp
        (MvPolynomial.mem_monomialUpperSet_iff.mpr hx'_mem)
      have hmin_ex (j : Fin t) : ∃ δ ∈ MvPolynomial.minimalMonomialExponents J', δ ≤ g j :=
        MvPolynomial.exists_minimalMonomialExponents_le (hg j)
      choose f hf_min hf_le using hmin_ex
      have hfle : ∑ j : Fin t, f j ≤ Finsupp.single x' 1 + α' :=
        (Finset.sum_le_sum fun j _ ↦ hf_le j).trans hgle
      have hex_x : ∃ j₀ : Fin t, f j₀ x' ≠ 0 := by
        by_contra! hno
        have hsum_le : ∑ j : Fin t, f j ≤ α' := fun w ↦ by
          by_cases hwx : w = x'
          · subst hwx
            have h0 : (∑ j : Fin t, f j) x' = 0 := by
              rw [Finset.sum_apply']
              exact Finset.sum_eq_zero fun j _ ↦ hno j
            rw [h0]; exact Nat.zero_le _
          · have hw := hfle w
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hwx, zero_add] at hw
            exact hw
        have hmem_bad : MvPolynomial.monomial α' (1 : K) ∈ J' ^ t := by
          rw [← MvPolynomial.mem_monomialUpperSet_iff, hJ'.mem_monomialUpperSet_pow_iff]
          exact ⟨f, fun j ↦ (hf_min j).prop, hsum_le⟩
        exact hα'_not hmem_bad
      obtain ⟨j₀, hj₀⟩ := hex_x
      have hfx_ge : ω s(y, x) + 1 ≤ f j₀ x' := by
        have hmin0 := hf_min j₀
        rw [hmin'] at hmin0
        rcases hmin0 with hf_v | ⟨a, b, hab, hf_v⟩
        · rw [hf_v] at hj₀ ⊢
          have hxv : x' = v' := by
            by_contra hne
            exact hj₀ (Finsupp.single_eq_of_ne hne)
          have hxv' : x = v := congr_arg Subtype.val hxv
          have hxv'' : x' = v' := Subtype.ext hxv'
          rw [hxv'', Finsupp.single_eq_same]
          have hlt := (le_muWeight_of_adj (ω := ω) (hxv' ▸ hyx.symm)).trans_lt hm
          rw [Sym2.eq_swap, ← hxv'] at hlt
          exact hlt
        · rw [hf_v] at hj₀ ⊢
          have hx_in : x' = a ∨ x' = b := by
            by_contra! hnot
            exact hj₀ (weightedSymEdgeExponent_apply_of_ne ω' hnot.1 hnot.2)
          rcases hx_in with rfl | rfl
          · rw [weightedSymEdgeExponent_apply_left hab.ne]
            dsimp only [ω']; rw [restrictWeight_mk]
            exact hlt_all b.1 hab b.2
          · rw [weightedSymEdgeExponent_apply_right hab.ne, Sym2.eq_swap (a := a)]
            dsimp only [ω']; rw [restrictWeight_mk]
            exact hlt_all a.1 hab.symm a.2
      have hα_x' : ω s(y, x) ≤ α' x' := by
        have hx1 := hfle x'
        have hx2 : f j₀ x' ≤ (∑ j : Fin t, f j) x' := by
          rw [Finset.sum_apply']
          exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (f j x')) (Finset.mem_univ j₀)
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at hx1
        omega
      refine ⟨?_, hα_x'⟩
      obtain ⟨k, hk⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      subst hk
      rw [Nat.add_sub_cancel, hJ'.mem_monomialUpperSet_pow_iff]
      let f' : Fin k → U →₀ ℕ := fun i ↦ f (j₀.succAbove i)
      refine ⟨f', fun i ↦ (hf_min _).prop, fun w ↦ ?_⟩
      have hw := hfle w
      have hsum_w : (∑ j : Fin (k + 1), f j) w = f j₀ w + (∑ i : Fin k, f' i) w := by
        rw [Finset.sum_apply', Finset.sum_apply', Fin.sum_univ_succAbove _ j₀]
      rw [hsum_w] at hw
      rw [Finsupp.tsub_apply]
      by_cases hwx : w = x'
      · subst hwx
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at hw
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hwx, Nat.sub_zero]
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hwx, zero_add] at hw
        omega
  have hcol_y : MvPolynomial.monomial (Finsupp.single y 1 + β) (1 : K) ∈ J ^ t := by
    let δ' : U →₀ ℕ := α' - Finsupp.single x' (ω s(y, x))
    let δ : V →₀ ℕ := Finsupp.mapDomain Subtype.val δ'
    have hδ_y : δ y = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨⟨u, hu⟩, heq⟩
      exact hu heq
    have hδ_sub : δ.subtypeDomain (· ∈ U) = δ' := by
      ext u
      exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective δ' u
    have hδ_mem : MvPolynomial.monomial δ (1 : K) ∈ J ^ (t - 1) := by
      rw [mem_rootedWeightedEdgeIdeal_pow_compl_singleton_iff K hpos hyv m hδ_y (t - 1), hδ_sub]
      exact MvPolynomial.mem_monomialUpperSet_iff.mp hex_x_decomp.1
    have h_edge_mem : MvPolynomial.monomial (weightedSymEdgeExponent ω x y) (1 : K) ∈ J := by
      dsimp only [J]
      rw [rootedWeightedEdgeIdeal_def, ← weightedSymEdgeMonomial_eq_monomial]
      exact Ideal.mem_sup_right (weightedSymEdgeMonomial_mem K (ω := ω) hyx.symm)
    have hsum_le : δ + weightedSymEdgeExponent ω x y ≤ Finsupp.single y 1 + β := fun w ↦ by
      simp only [β, Finsupp.add_apply]
      by_cases hwy : w = y
      · subst hwy
        rw [hδ_y, weightedSymEdgeExponent_apply_right hyx.ne.symm, Finsupp.single_eq_same,
          hα_y, Finsupp.single_eq_same, zero_add, zero_add]
        have := hpos.pos hyx
        rw [Sym2.eq_swap]
        omega
      · have hwU : w ∈ U := hwy
        have hδw : δ w = δ' ⟨w, hwU⟩ :=
          Finsupp.mapDomain_apply_of_injective Subtype.val_injective δ' ⟨w, hwU⟩
        have hαw : α w = α' ⟨w, hwU⟩ := hα_val ⟨w, hwU⟩
        rw [hδw, hαw, Finsupp.single_eq_of_ne hwy,
          Finsupp.single_eq_of_ne hwy, zero_add, add_zero]
        by_cases hwx : w = x
        · subst hwx
          have h1 : (⟨w, hwU⟩ : U) = x' := rfl
          rw [weightedSymEdgeExponent_apply_left hyx.ne.symm, Sym2.eq_swap, Finsupp.tsub_apply,
            h1, Finsupp.single_eq_same]
          have := hex_x_decomp.2
          omega
        · rw [weightedSymEdgeExponent_apply_of_ne ω hwx hwy, Finsupp.tsub_apply,
            Finsupp.single_eq_of_ne (fun h ↦ hwx (congr_arg Subtype.val h)), Nat.sub_zero,
            add_zero]
    have hmul_mem : MvPolynomial.monomial (δ + weightedSymEdgeExponent ω x y) (1 : K) ∈ J ^ t := by
      have hpow : J ^ t = J ^ (t - 1) * J := by
        conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
      rw [hpow, ← one_mul (1 : K), ← MvPolynomial.monomial_mul_monomial]
      exact Ideal.mul_mem_mul hδ_mem h_edge_mem
    exact MvPolynomial.monomial_one_mem_of_le hsum_le hmul_mem
  refine ((hJ.pow t).mem_associatedPrimes_iff_exists_monomial_colon Set.univ).mpr ⟨β, ?_⟩
  have hL := (hJ.pow t).isMonomialIdeal_colon_singleton_monomial β
  have hR := MvPolynomial.isMonomialIdeal_coordVarIdeal K (Set.univ : Set V)
  refine (hL.ext_iff hR).mpr fun γ ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul,
    ← MvPolynomial.mem_monomialUpperSet_iff]
  simp only [MvPolynomial.mem_coordVarIdeal_iff, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero, Finset.mem_singleton, forall_eq, Set.mem_univ, true_and, ne_eq]
  constructor
  · intro hmem
    by_contra! hγ_zero
    have hγ0 : γ = 0 := Finsupp.ext hγ_zero
    rw [hγ0, zero_add] at hmem
    exact hβ_not hmem
  · rintro ⟨z, hz_ne⟩
    have hz1 : 1 ≤ γ z := Nat.one_le_iff_ne_zero.mpr hz_ne
    have hle_γβ : Finsupp.single z 1 + β ≤ γ + β := by
      refine add_le_add (fun w ↦ ?_) le_rfl
      by_cases hwz : w = z
      · subst hwz; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hwz]; omega
    rw [MvPolynomial.mem_monomialUpperSet_iff]
    refine MvPolynomial.monomial_one_mem_of_le hle_γβ ?_
    by_cases hzy : z = y
    · subst hzy; exact hcol_y
    · exact hcol_ne_y hzy

/-- Sufficiency for rooted increasing weighted trees: if `(G, ω, v)` is a rooted
increasing weighted tree and `m > μ(v)`, then `idealOfVars V K ∈ Ass((v^m, I(G_ω))^t)` for all
`t ≥ s(v, G_ω) + 1`. -/
theorem idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_pow_of_le [Field K] [Finite V]
    {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v : V} (hG : IsRootedIncreasingWeightedTree G ω v)
    {m : ℕ} (hm : muWeight G ω v < m) {t : ℕ} (ht : sRoot G ω v + 1 ≤ t) :
    MvPolynomial.idealOfVars V K ∈
      (rootedWeightedEdgeIdeal K G ω v m ^ t).associatedPrimes := by
  classical
  suffices hmain : ∀ (n : ℕ) {W : Type _} [Finite W] {H : SimpleGraph W} {ωH : Sym2 W → ℕ}
      {r : W}, IsRootedIncreasingWeightedTree H ωH r → Nat.card W = n →
      ∀ {mH : ℕ}, muWeight H ωH r < mH →
      MvPolynomial.idealOfVars W K ∈
        (rootedWeightedEdgeIdeal K H ωH r mH ^ (sRoot H ωH r + 1)).associatedPrimes by
    have hbase := hmain (Nat.card V) hG rfl hm
    exact associatedPrimes_rootedWeightedEdgeIdeal_pow_le K hG hm.le (by omega) ht hbase
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H ωH r hHr hnW mH hmH
    subst hnW
    have hFW := Fintype.ofFinite W
    by_cases hstar : IsStarAt H r
    · have hs0 : sRoot H ωH r = 0 := sRoot_eq_zero_of_isStarAt hstar
      rw [hs0, zero_add, pow_one]
      exact idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_of_isStarAt K
        hHr.isTree hHr.isPosEdgeWeight hstar hmH
    · have hcard2 : 2 ≤ Nat.card W := by
        by_contra hlt
        exact hstar (isStarAt_of_card_le_two (by omega) r)
      have hcard_U (y : W) : Nat.card ({y}ᶜ : Set W) = Nat.card W - 1 := by
        have h1 : Nat.card ({y}ᶜ : Set W) = Fintype.card (({y} : Set W)ᶜ : Set W) :=
          Nat.card_eq_fintype_card
        have h2 : Fintype.card ({y} : Set W) = 1 := by simp
        rw [h1, Fintype.card_compl_set, h2, Nat.card_eq_fintype_card]
      by_cases hcase1 : ∃ (y x : W) (hyr : y ≠ r),
          H.IsLeaf y ∧ H.Adj y x ∧
            (∀ z : W, H.Adj x z → ωH s(y, x) ≤ ωH s(x, z)) ∧
            sRoot H ωH r = sRoot (H.induce {y}ᶜ) (restrictWeight Subtype.val ωH)
              ⟨r, Set.mem_compl_singleton_iff.mpr hyr.symm⟩ ∧
            ((∃ z ∈ H.leafNeighbors x, z ≠ y ∧ z ≠ r) ∨
              ∀ z : W, H.Adj x z → z ≠ y → ωH s(y, x) < ωH s(x, z))
      · obtain ⟨y, x, hyr, hy, hyx, hmin_x, hs_eq, hcond4⟩ := hcase1
        have hHr' := isRootedIncreasingWeightedTree_induce_compl_singleton hHr hy hyr
        have hmH' : muWeight (H.induce {y}ᶜ) (restrictWeight Subtype.val ωH)
            ⟨r, Set.mem_compl_singleton_iff.mpr hyr.symm⟩ < mH :=
          (muWeight_induce_compl_singleton_le _).trans_lt hmH
        have hind := ih (Nat.card W - 1) (by omega) hHr' (hcard_U y) hmH'
        rw [← hs_eq] at hind
        exact sG1_case1_lift K hHr.isPosEdgeWeight hy hyx hyr hmH hmin_x hcond4 (by omega) hind
      · obtain ⟨v_s, p, hp_path, hp_len, hv_s_leaf, hmax, h3, h2, h4, h5⟩ :=
          exists_longest_path_from_root hHr hstar
        let v_sm1 := p.getVert (p.length - 1)
        let v_sm2 := p.getVert (p.length - 2)
        have hadj_last : H.Adj v_s v_sm1 := by
          have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
          rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at h
          exact h.symm
        have hv_s_ne_r : v_s ≠ r := by
          intro hvsr
          have h0 : p.getVert 0 = p.getVert p.length :=
            p.getVert_zero.trans (hvsr.symm.trans p.getVert_length.symm)
          have hinj := hp_path.getVert_injOn (by simp) (by simp) h0
          omega
        have hv_sm1_ne_r : v_sm1 ≠ r := by
          intro heq
          have h1 : p.getVert (p.length - 1) = p.getVert 0 := heq.trans p.getVert_zero.symm
          have hinj := hp_path.getVert_injOn (by simp) (by simp) h1
          omega
        obtain ⟨q_sm1, hq_sm1_path, hq_sm1_len, hq_sm1_snd⟩ :=
          exists_path_penultimate_to_root p hp_path hp_len
        have hnot_cond4 : ¬ ((∃ z ∈ H.leafNeighbors v_sm1, z ≠ v_s ∧ z ≠ r) ∨
            ∀ z : W, H.Adj v_sm1 z → z ≠ v_s → ωH s(v_s, v_sm1) < ωH s(v_sm1, z)) := by
          intro h4_holds
          apply hcase1
          refine ⟨v_s, v_sm1, hv_s_ne_r, hv_s_leaf, hadj_last, ?_, ?_, h4_holds⟩
          · intro z hz
            rw [Sym2.eq_swap (a := v_s)]
            exact h5 z hz
          · rcases h4_holds with ⟨z, ⟨hz_adj, hz_leaf⟩, hz_vs, hz_r⟩ | hlt_all
            · have hz_ne_sm2 : z ≠ v_sm2 := by
                intro hzeq
                subst hzeq
                by_cases hlen3 : 3 ≤ p.length
                · have hstep0 := p.adj_getVert_succ (i := p.length - 3) (by omega)
                  have hstep1 := p.adj_getVert_succ (i := p.length - 2) (by omega)
                  rw [show p.length - 3 + 1 = p.length - 2 by omega] at hstep0
                  rw [show p.length - 2 + 1 = p.length - 1 by omega] at hstep1
                  have heq := hz_leaf.eq_of_adj hstep0.symm hstep1
                  have hinj := hp_path.getVert_injOn (by simp) (by simp) heq
                  omega
                · have hp2 : p.length = 2 := by omega
                  have h_eq_r : v_sm2 = r := by
                    change p.getVert (p.length - 2) = r
                    rw [hp2, Nat.sub_self, p.getVert_zero]
                  exact hz_r h_eq_r
              have hw1 : ωH s(v_sm1, v_s) ≤ ωH s(v_sm1, z) := h5 z hz_adj
              have hw2 : ωH s(v_sm1, z) ≤ ωH s(v_sm1, v_sm2) := h4 z hz_adj
              by_cases hlt : ωH s(v_s, v_sm1) < ωH s(v_sm1, v_sm2)
              · dsimp only [v_sm2] at hlt
                rw [← hq_sm1_snd] at hlt
                exact sRoot_induce_compl_singleton_eq_of_lt hHr.isTree.isAcyclic hv_s_leaf
                  hadj_last hv_s_ne_r hq_sm1_path hlt
              · have heq_w : ωH s(z, v_sm1) = ωH s(v_sm1, q_sm1.snd) := by
                  dsimp only [v_sm1, v_sm2] at hw1 hw2 hlt ⊢
                  rw [hq_sm1_snd, Sym2.eq_swap (a := z), Sym2.eq_swap (a := v_s)] at *
                  omega
                exact sRoot_induce_compl_singleton_eq_of_other_adj hHr.isTree.isAcyclic hv_s_leaf
                  hadj_last hv_s_ne_r hv_sm1_ne_r hz_adj.symm hz_vs hq_sm1_path
                  (hq_sm1_snd ▸ hz_ne_sm2) heq_w
            · have hadj_pred : H.Adj v_sm1 v_sm2 := by
                have h := p.adj_getVert_succ (i := p.length - 2) (by omega)
                rw [show p.length - 2 + 1 = p.length - 1 by omega] at h
                exact h.symm
              have hne_pred : v_sm2 ≠ v_s := by
                intro heq
                have hinj := hp_path.getVert_injOn (by simp) (by simp)
                  (heq.trans p.getVert_length.symm)
                omega
              have hlt : ωH s(v_s, v_sm1) < ωH s(v_sm1, q_sm1.snd) := by
                have h1 := hlt_all v_sm2 hadj_pred hne_pred
                dsimp only [v_sm2] at h1
                rwa [hq_sm1_snd]
              exact sRoot_induce_compl_singleton_eq_of_lt hHr.isTree.isAcyclic hv_s_leaf
                hadj_last hv_s_ne_r hq_sm1_path hlt
        push Not at hnot_cond4
        rcases hnot_cond4 with ⟨hno_other_leaf, ⟨z₀, hz₀_adj, hz₀_vs, hz₀_le⟩⟩
        have hnb_sm1 : ∀ z : W, H.Adj v_sm1 z → z = q_sm1.snd ∨ z = v_s := by
          intro z hz
          rw [hq_sm1_snd]
          by_contra! hnot
          have hleaf_z := h3 z hz hnot.1
          exact hleaf_z.2 (hno_other_leaf z ⟨hz, hleaf_z.1⟩ hnot.2)
        have hz₀_eq_sm2 : z₀ = v_sm2 := by
          rw [hq_sm1_snd] at hnb_sm1
          exact (hnb_sm1 z₀ hz₀_adj).resolve_right hz₀_vs
        subst hz₀_eq_sm2
        have hwt_eq : ωH s(v_s, v_sm1) = ωH s(v_sm1, q_sm1.snd) := by
          rw [hq_sm1_snd, Sym2.eq_swap (a := v_s)]
          have hle1 : ωH s(v_sm1, v_s) ≤ ωH s(v_sm1, v_sm2) := h5 v_sm2 hz₀_adj
          have hle2 : ωH s(v_sm1, v_sm2) ≤ ωH s(v_sm1, v_s) := by
            rw [Sym2.eq_swap (a := v_s)] at hz₀_le
            exact hz₀_le
          dsimp only [v_sm2] at hle1 hle2
          omega
        have hmin_sm2 : ∀ z : W, H.Adj v_sm2 z → ωH s(v_sm1, v_sm2) ≤ ωH s(v_sm2, z) := by
          intro z hz
          by_cases hleaf_z : H.IsLeaf z
          · by_contra! hlt_z
            let Lset : Set ℕ := {k : ℕ | ∃ u ∈ H.leafNeighbors v_sm2, ωH s(v_sm2, u) = k}
            have hLne : Lset.Nonempty := ⟨_, z, ⟨hz, hleaf_z⟩, rfl⟩
            obtain ⟨α, ⟨hα_adj, hα_leaf⟩, hα_min_eq⟩ := Nat.sInf_mem hLne
            have hα_min : ∀ u ∈ H.leafNeighbors v_sm2, ωH s(v_sm2, α) ≤ ωH s(v_sm2, u) :=
              fun u hu ↦ hα_min_eq ▸ Nat.sInf_le ⟨u, hu, rfl⟩
            have hα_lt : ωH s(v_sm2, α) < ωH s(v_sm2, v_sm1) := by
              have hle := hα_min z ⟨hz, hleaf_z⟩
              rw [Sym2.eq_swap (a := v_sm1)] at hlt_z
              omega
            have hα_ne_r : α ≠ r := by
              intro hαr
              subst hαr
              by_cases hlen3 : 3 ≤ p.length
              · obtain ⟨q₂, hq₂_path, _, hq₂_le⟩ := exists_path_pred2_to_root hHr p hp_path hlen3
                have heq_r : q₂.snd = α := by
                  let h_edge : H.Walk v_sm2 α := SimpleGraph.Walk.cons hα_adj .nil
                  have h_edge_p : h_edge.IsPath :=
                    SimpleGraph.Walk.IsPath.cons .nil (by simp [hα_adj.ne])
                  have hq_eq : q₂ = h_edge := Subtype.mk.inj <|
                    hHr.isTree.isAcyclic.subsingleton_path v_sm2 α |>.elim
                      ⟨q₂, hq₂_path⟩ ⟨h_edge, h_edge_p⟩
                  rw [hq_eq]; rfl
                change ωH s(v_sm1, v_sm2) ≤ ωH s(v_sm2, q₂.snd) at hq₂_le
                rw [heq_r, Sym2.eq_swap (a := v_sm1)] at hq₂_le
                omega
              · have hp2 : p.length = 2 := by omega
                have hr_sm2 : v_sm2 = α := by
                  change p.getVert (p.length - 2) = α
                  rw [hp2, Nat.sub_self, p.getVert_zero]
                exact hα_adj.ne hr_sm2
            have hs_inv_α : sRoot H ωH r =
                sRoot (H.induce {α}ᶜ) (restrictWeight Subtype.val ωH)
                  ⟨r, Set.mem_compl_singleton_iff.mpr hα_ne_r.symm⟩ := by
              by_cases hsm2_r : v_sm2 = r
              · have hr_adj : H.Adj α r := hsm2_r ▸ hα_adj.symm
                exact sRoot_induce_compl_singleton_eq_of_eq_root hα_leaf hr_adj
              · have hlen3 : 3 ≤ p.length := by
                  by_contra hlt2
                  have hp2 : p.length = 2 := by omega
                  apply hsm2_r
                  change p.getVert (p.length - 2) = r
                  rw [hp2, Nat.sub_self, p.getVert_zero]
                obtain ⟨q₂, hq₂_path, _, hq₂_le⟩ := exists_path_pred2_to_root hHr p hp_path hlen3
                have hlt_q2 : ωH s(α, v_sm2) < ωH s(v_sm2, q₂.snd) := by
                  rw [Sym2.eq_swap (a := α)]
                  exact hα_lt.trans_le (by rw [Sym2.eq_swap (a := v_sm2)]; exact hq₂_le)
                exact sRoot_induce_compl_singleton_eq_of_lt hHr.isTree.isAcyclic hα_leaf
                  hα_adj.symm hα_ne_r hq₂_path hlt_q2
            have hcond4_α : (∃ w ∈ H.leafNeighbors v_sm2, w ≠ α ∧ w ≠ r) ∨
                ∀ w : W, H.Adj v_sm2 w → w ≠ α → ωH s(v_sm2, α) < ωH s(v_sm2, w) := by
              by_cases hex_tie : ∃ w ∈ H.leafNeighbors v_sm2,
                  w ≠ α ∧ ωH s(v_sm2, w) = ωH s(v_sm2, α)
              · obtain ⟨w, hw, hwα, hweq⟩ := hex_tie
                by_cases hwr : w = r
                · subst hwr
                  by_cases hlen3 : 3 ≤ p.length
                  · obtain ⟨q₂, hq₂_path, _, hq₂_le⟩ :=
                      exists_path_pred2_to_root hHr p hp_path hlen3
                    have hq₂_eq : q₂.snd = w := by
                      let h_edge : H.Walk v_sm2 w := SimpleGraph.Walk.cons hw.1 .nil
                      have h_edge_p : h_edge.IsPath :=
                        SimpleGraph.Walk.IsPath.cons .nil (by simp [hw.1.ne])
                      have hq_eq : q₂ = h_edge := Subtype.mk.inj <|
                        hHr.isTree.isAcyclic.subsingleton_path v_sm2 w |>.elim
                          ⟨q₂, hq₂_path⟩ ⟨h_edge, h_edge_p⟩
                      rw [hq_eq]; rfl
                    change ωH s(v_sm1, v_sm2) ≤ ωH s(v_sm2, q₂.snd) at hq₂_le
                    rw [hq₂_eq, Sym2.eq_swap (a := v_sm1)] at hq₂_le
                    omega
                  · have hp2 : p.length = 2 := by omega
                    have hr_sm2 : v_sm2 = w := by
                      change p.getVert (p.length - 2) = w
                      rw [hp2, Nat.sub_self, p.getVert_zero]
                    exact False.elim (hw.1.ne hr_sm2)
                · exact Or.inl ⟨w, hw, hwα, hwr⟩
              · push Not at hex_tie
                refine Or.inr fun w hw_adj hwα ↦ ?_
                by_cases hleaf_w : H.IsLeaf w
                · have hle := hα_min w ⟨hw_adj, hleaf_w⟩
                  have hne := hex_tie w ⟨hw_adj, hleaf_w⟩ hwα
                  omega
                · exact hα_lt.trans_le (by dsimp only [v_sm1, v_sm2]; exact h2 w hw_adj hleaf_w)
            apply hcase1
            refine ⟨α, v_sm2, hα_ne_r, hα_leaf, hα_adj.symm, fun w hw ↦ ?_, hs_inv_α, ?_⟩
            · rw [Sym2.eq_swap (a := α)]
              by_cases hleaf_w : H.IsLeaf w
              · exact hα_min w ⟨hw, hleaf_w⟩
              · refine (hα_lt.trans_le ?_).le
                dsimp only [v_sm1, v_sm2]
                exact h2 w hw hleaf_w
            · rcases hcond4_α with h1 | h2'
              · exact Or.inl h1
              · refine Or.inr fun w hw hwα ↦ ?_
                rw [Sym2.eq_swap (a := α)]
                exact h2' w hw hwα
          · rw [Sym2.eq_swap (a := v_sm1)]
            exact h2 z hz hleaf_z
        have hs_add := sRoot_induce_compl_singleton_add_one hHr.isTree.isAcyclic hv_s_leaf
          hadj_last hv_s_ne_r hv_sm1_ne_r hq_sm1_path hnb_sm1 hwt_eq
        have hHr' := isRootedIncreasingWeightedTree_induce_compl_singleton hHr hv_s_leaf hv_s_ne_r
        have hmH' : muWeight (H.induce {v_s}ᶜ) (restrictWeight Subtype.val ωH)
            ⟨r, Set.mem_compl_singleton_iff.mpr hv_s_ne_r.symm⟩ < mH :=
          (muWeight_induce_compl_singleton_le _).trans_lt hmH
        have hind := ih (Nat.card W - 1) (by omega) hHr' (hcard_U v_s) hmH'
        let U : Set W := {v_s}ᶜ
        let r' : U := ⟨r, Set.mem_compl_singleton_iff.mpr hv_s_ne_r.symm⟩
        let v_sm1' : U := ⟨v_sm1, hadj_last.ne.symm⟩
        have hv_sm2_ne_vs : v_sm2 ≠ v_s := by
          intro heq
          have hinj := hp_path.getVert_injOn (by simp) (by simp)
            (heq.trans p.getVert_length.symm)
          omega
        let v_sm2' : U := ⟨v_sm2, hv_sm2_ne_vs⟩
        let H' := H.induce U
        let ω' := restrictWeight (Subtype.val : U → W) ωH
        let J := rootedWeightedEdgeIdeal K H ωH r mH
        let J' := rootedWeightedEdgeIdeal K H' ω' r' mH
        let t₀ := sRoot H ωH r + 1
        have ht₀_sub : t₀ - 1 = sRoot H' ω' r' + 1 := by
          dsimp only [t₀, H', ω', r', U]; rw [hs_add, Nat.add_sub_cancel]
        have hJ : MvPolynomial.IsMonomialIdeal J :=
          isMonomialIdeal_rootedWeightedEdgeIdeal K H ωH r mH
        have hJ' : MvPolynomial.IsMonomialIdeal J' :=
          isMonomialIdeal_rootedWeightedEdgeIdeal K H' ω' r' mH
        rw [← MvPolynomial.coordVarIdeal_univ] at hind
        obtain ⟨α', hcol'⟩ :=
          ((hJ'.pow (sRoot H' ω' r' + 1)).mem_associatedPrimes_iff_exists_monomial_colon
            Set.univ).mp hind
        rw [MvPolynomial.coordVarIdeal_univ] at hcol'
        rw [← ht₀_sub] at hcol'
        have hα'_not : MvPolynomial.monomial α' (1 : K) ∉ J' ^ (t₀ - 1) := by
          intro hmem
          apply (MvPolynomial.isPrime_idealOfVars U K).ne_top
          rw [← hcol']
          exact eq_top_iff.mpr fun q _ ↦
            Submodule.mem_colon_singleton.mpr ((J' ^ (t₀ - 1)).mul_mem_left q hmem)
        let α : W →₀ ℕ := Finsupp.mapDomain Subtype.val α'
        have hα_vs : α v_s = 0 := by
          apply Finsupp.mapDomain_of_notMem_range
          rintro ⟨⟨u, hu⟩, heq⟩
          exact hu heq
        have hα_sub : α.subtypeDomain (· ∈ U) = α' := by
          ext u
          exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective α' u
        let β : W →₀ ℕ := α + weightedSymEdgeExponent ωH v_sm2 v_sm1 +
          Finsupp.single v_s (ωH s(v_sm1, v_s) - 1)
        have hβ_vs : β v_s = ωH s(v_sm1, v_s) - 1 := by
          simp only [β, Finsupp.add_apply, hα_vs, zero_add,
            weightedSymEdgeExponent_apply_of_ne ωH hv_sm2_ne_vs.symm hadj_last.ne,
            Finsupp.single_eq_same]
        have hv_sm1'_leaf : H'.IsLeaf v_sm1' := by
          refine ⟨v_sm2', hz₀_adj, fun z hz ↦ Subtype.ext ?_⟩
          have hz_eq := (hnb_sm1 z.1 hz).resolve_right z.2
          exact hz_eq.trans hq_sm1_snd
        have hβ_not : MvPolynomial.monomial β (1 : K) ∉ J ^ t₀ := by
          intro hmem
          have hmem' := filter_mem_rootedWeightedEdgeIdeal_pow_of_lt K hHr.isPosEdgeWeight
            hv_s_leaf hadj_last hv_s_ne_r hmH
            (by
              rw [hβ_vs, Sym2.eq_swap]
              have := hHr.isPosEdgeWeight.pos hadj_last
              omega) hmem
          have hfilt_sub : β.subtypeDomain (· ∈ U) =
              (α + weightedSymEdgeExponent ωH v_sm2 v_sm1).subtypeDomain (· ∈ U) := by
            ext ⟨w, hw⟩
            have hwvs : w ≠ v_s := hw
            simp only [β, Finsupp.subtypeDomain_apply, Finsupp.add_apply,
              Finsupp.single_eq_of_ne hwvs, add_zero]
          rw [hfilt_sub] at hmem'
          have hsub_eq : ((α + weightedSymEdgeExponent ωH v_sm2 v_sm1).subtypeDomain (· ∈ U)) =
              α' + weightedSymEdgeExponent ω' v_sm2' v_sm1' := by
            ext ⟨w, hw⟩
            simp only [Finsupp.subtypeDomain_add, hα_sub, Finsupp.add_apply,
              weightedSymEdgeExponent_def]
            have h1 : (Finsupp.single v_sm2 (ωH s(v_sm2, v_sm1)) : W →₀ ℕ).subtypeDomain
                (· ∈ U) ⟨w, hw⟩ = Finsupp.single v_sm2' (ωH s(v_sm2, v_sm1)) ⟨w, hw⟩ := by
              rw [Finsupp.subtypeDomain_apply]
              by_cases h1w : (⟨w, hw⟩ : U) = v_sm2'
              · have h1v : v_sm2 = w := (congr_arg Subtype.val h1w).symm
                simp [h1v, h1w]
              · have h1v : w ≠ v_sm2 := fun h ↦ h1w (Subtype.ext h)
                rw [Finsupp.single_eq_of_ne h1v, Finsupp.single_eq_of_ne h1w]
            have h2 : (Finsupp.single v_sm1 (ωH s(v_sm2, v_sm1)) : W →₀ ℕ).subtypeDomain
                (· ∈ U) ⟨w, hw⟩ = Finsupp.single v_sm1' (ωH s(v_sm2, v_sm1)) ⟨w, hw⟩ := by
              rw [Finsupp.subtypeDomain_apply]
              by_cases h2w : (⟨w, hw⟩ : U) = v_sm1'
              · have h2v : v_sm1 = w := (congr_arg Subtype.val h2w).symm
                simp [h2v, h2w]
              · have h2v : w ≠ v_sm1 := fun h ↦ h2w (Subtype.ext h)
                rw [Finsupp.single_eq_of_ne h2v, Finsupp.single_eq_of_ne h2w]
            have hωeq : ω' s(v_sm2', v_sm1') = ωH s(v_sm2, v_sm1) :=
              restrictWeight_mk _ _ v_sm2' v_sm1'
            rw [h1, h2, hωeq]
          rw [hsub_eq] at hmem'
          have hmem'' : MvPolynomial.monomial α' (1 : K) ∈ (J' ^ t₀).colon
              ({MvPolynomial.X v_sm2' ^ ω' s(v_sm1', v_sm2') *
                MvPolynomial.X v_sm1' ^ ω' s(v_sm1', v_sm2')} : Set (MvPolynomial U K)) := by
            rw [Submodule.mem_colon_singleton, smul_eq_mul, ← mul_pow, Sym2.eq_swap (a := v_sm1'),
              weightedSymEdgeMonomial_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
            dsimp only [J', H', r', U]
            exact hmem'
          have hcol_red := colon_pow_rootedWeightedEdgeIdeal_leaf_eq K hHr'.isPosEdgeWeight
            hv_sm1'_leaf (show H'.Adj v_sm1' v_sm2' from hz₀_adj)
            (fun h ↦ hv_sm1_ne_r (congr_arg Subtype.val h)) hmH'
            (fun z (hz : H'.Adj v_sm2' z) ↦ by
              rw [restrictWeight_mk, restrictWeight_mk]
              exact hmin_sm2 z.1 hz) (by omega : 2 ≤ t₀)
          rw [hcol_red] at hmem''
          exact hα'_not hmem''
        have hcol_z (z : W) (hz_vs : z ≠ v_s) :
            MvPolynomial.monomial (Finsupp.single z 1 + α) (1 : K) ∈ J ^ (t₀ - 1) := by
          let z' : U := ⟨z, hz_vs⟩
          have hz_mem : MvPolynomial.X z' ∈ (J' ^ (t₀ - 1)).colon
              ({MvPolynomial.monomial α' (1 : K)} : Set (MvPolynomial U K)) := by
            rw [hcol', ← MvPolynomial.coordVarIdeal_univ, MvPolynomial.coordVarIdeal_def]
            exact Ideal.subset_span ⟨z', Set.mem_univ _, rfl⟩
          rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul] at hz_mem
          have hα_val (u : U) : α u.1 = α' u :=
            Finsupp.mapDomain_apply_of_injective Subtype.val_injective α' u
          have heq :
              (Finsupp.single z 1 + α).subtypeDomain (· ∈ U) = Finsupp.single z' 1 + α' := by
            ext ⟨w, hw⟩
            simp only [Finsupp.subtypeDomain_apply, Finsupp.add_apply, hα_val ⟨w, hw⟩]
            by_cases hwz : w = z
            · subst hwz
              have h1 : (⟨w, hw⟩ : U) = z' := rfl
              rw [h1, Finsupp.single_eq_same, Finsupp.single_eq_same]
            · have hne : (⟨w, hw⟩ : U) ≠ z' := fun h ↦ hwz (congr_arg Subtype.val h)
              rw [Finsupp.single_eq_of_ne hwz, Finsupp.single_eq_of_ne hne]
          rw [mem_rootedWeightedEdgeIdeal_pow_compl_singleton_iff K hHr.isPosEdgeWeight hv_s_ne_r
            mH (by simp [hα_vs, hz_vs.symm]) (t₀ - 1), heq]
          exact hz_mem
        have hcol_ne_vs {z : W} (hz_vs : z ≠ v_s) :
            MvPolynomial.monomial (Finsupp.single z 1 + β) (1 : K) ∈ J ^ t₀ := by
          have h1 := hcol_z z hz_vs
          have h2 : MvPolynomial.monomial (weightedSymEdgeExponent ωH v_sm2 v_sm1) (1 : K) ∈ J := by
            dsimp only [J]
            rw [rootedWeightedEdgeIdeal_def, ← weightedSymEdgeMonomial_eq_monomial]
            exact Ideal.mem_sup_right (weightedSymEdgeMonomial_mem K (ω := ωH) hz₀_adj.symm)
          have hpow : J ^ t₀ = J ^ (t₀ - 1) * J := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t₀), pow_succ]
          have hmul := Ideal.mul_mem_mul h1 h2
          rw [← hpow, MvPolynomial.monomial_mul_monomial, one_mul] at hmul
          refine MvPolynomial.monomial_one_mem_of_le (fun w ↦ ?_) hmul
          simp only [β, Finsupp.add_apply]
          omega
        have hcol_vs : MvPolynomial.monomial (Finsupp.single v_s 1 + β) (1 : K) ∈ J ^ t₀ := by
          have h1 := hcol_z v_sm2 hv_sm2_ne_vs
          have h2 : MvPolynomial.monomial (weightedSymEdgeExponent ωH v_sm1 v_s) (1 : K) ∈ J := by
            dsimp only [J]
            rw [rootedWeightedEdgeIdeal_def, ← weightedSymEdgeMonomial_eq_monomial]
            exact Ideal.mem_sup_right (weightedSymEdgeMonomial_mem K (ω := ωH) hadj_last.symm)
          have hpow : J ^ t₀ = J ^ (t₀ - 1) * J := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t₀), pow_succ]
          have hmul := Ideal.mul_mem_mul h1 h2
          rw [← hpow, MvPolynomial.monomial_mul_monomial, one_mul] at hmul
          refine MvPolynomial.monomial_one_mem_of_le (fun w ↦ ?_) hmul
          simp only [β, Finsupp.add_apply]
          by_cases hwvs : w = v_s
          · subst hwvs
            rw [Finsupp.single_eq_of_ne hv_sm2_ne_vs.symm, hα_vs, zero_add,
              weightedSymEdgeExponent_apply_right hadj_last.ne.symm,
              weightedSymEdgeExponent_apply_of_ne ωH hv_sm2_ne_vs.symm hadj_last.ne,
              Finsupp.single_eq_same, Finsupp.single_eq_same]
            have := hHr.isPosEdgeWeight.pos hadj_last
            rw [Sym2.eq_swap]
            omega
          · by_cases hwsm1 : w = v_sm1
            · subst hwsm1
              simp only [Finsupp.single_eq_of_ne hz₀_adj.ne,
                Finsupp.single_eq_of_ne hadj_last.ne.symm, zero_add, add_zero,
                weightedSymEdgeExponent_apply_left hadj_last.ne.symm,
                weightedSymEdgeExponent_apply_right hz₀_adj.ne.symm]
              have hwt_eq' : ωH s(v_sm1, v_s) = ωH s(v_sm2, v_sm1) := by
                dsimp only [v_sm2]
                rw [Sym2.eq_swap (a := v_sm1), Sym2.eq_swap (a := p.getVert (p.length - 2)),
                  ← hq_sm1_snd]
                exact hwt_eq
              omega
            · by_cases hwsm2 : w = v_sm2
              · subst hwsm2
                rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hv_sm2_ne_vs,
                  weightedSymEdgeExponent_apply_of_ne ωH hwsm1 hv_sm2_ne_vs,
                  weightedSymEdgeExponent_apply_left hz₀_adj.ne.symm]
                have := hHr.isPosEdgeWeight.pos hz₀_adj.symm
                omega
              · rw [Finsupp.single_eq_of_ne hwsm2, Finsupp.single_eq_of_ne hwvs,
                  weightedSymEdgeExponent_apply_of_ne ωH hwsm1 hwvs,
                  weightedSymEdgeExponent_apply_of_ne ωH hwsm2 hwsm1]
                omega
        rw [← MvPolynomial.coordVarIdeal_univ]
        refine ((hJ.pow t₀).mem_associatedPrimes_iff_exists_monomial_colon Set.univ).mpr ⟨β, ?_⟩
        have hL := (hJ.pow t₀).isMonomialIdeal_colon_singleton_monomial β
        have hR := MvPolynomial.isMonomialIdeal_coordVarIdeal K (Set.univ : Set W)
        refine (hL.ext_iff hR).mpr fun γ ↦ ?_
        rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul,
          ← MvPolynomial.mem_monomialUpperSet_iff]
        simp only [MvPolynomial.mem_coordVarIdeal_iff, MvPolynomial.support_monomial,
          ite_eq_right one_ne_zero, Finset.mem_singleton, forall_eq, Set.mem_univ, true_and, ne_eq]
        constructor
        · intro hmem
          by_contra! hγ_zero
          have hγ0 : γ = 0 := Finsupp.ext hγ_zero
          rw [hγ0, zero_add] at hmem
          exact hβ_not hmem
        · rintro ⟨z, hz_ne⟩
          have hz1 : 1 ≤ γ z := Nat.one_le_iff_ne_zero.mpr hz_ne
          have hle_γβ : Finsupp.single z 1 + β ≤ γ + β := by
            refine add_le_add (fun w ↦ ?_) le_rfl
            by_cases hwz : w = z
            · subst hwz; rw [Finsupp.single_eq_same]; omega
            · rw [Finsupp.single_eq_of_ne hwz]; omega
          rw [MvPolynomial.mem_monomialUpperSet_iff]
          refine MvPolynomial.monomial_one_mem_of_le hle_γβ ?_
          by_cases hzv : z = v_s
          · subst hzv; exact hcol_vs
          · exact hcol_ne_vs hzv

end RootedHelpers

end Papers.arxiv_2509_04774

end
