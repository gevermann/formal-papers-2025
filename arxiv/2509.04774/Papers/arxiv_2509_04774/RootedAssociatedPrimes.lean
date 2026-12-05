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

public import Papers.arxiv_2509_04774.RootedSufficiency

/-!
# Characterization of Associated Primes of Rooted Weighted Edge Ideals

This module proves the full characterization for the homogeneous maximal ideal
`MvPolynomial.idealOfVars` to be an associated prime of `(rootedWeightedEdgeIdeal K G ω v m) ^ t`
when `(G, ω, v)` is an increasing weighted tree and `m > muWeight G ω v`.

## Main declarations

- `Papers.arxiv_2509_04774.idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_pow_iff`:
  complete characterization: for `(G_ω, v)` an increasing weighted tree,
  `m > μ(v)`, and `t ≥ 1`, `idealOfVars V K ∈ Ass((v^m, I(G_ω))^t) ↔ s(v, G_ω) + 1 ≤ t`.

## Source correspondence

- Section 2 (`\label{sG2}`, `main.tex`, lines 486–575):
  `idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_pow_iff`.

## Formalization Notes

None (the proof of `\label{sG2}` in `main.tex:539, 547` handles the case where the root `v` is
itself a leaf on a longest path of length `2` cleanly by replacing `L_G(v_{s-1}) \ {v_s}` with
`L_G(v_{s-1}) \ {v_s, v}`; the theorem statement holds verbatim).
-/

public section

namespace Papers.arxiv_2509_04774


section RootedCharacterization

variable {V : Type*} (K : Type*)

/-- Necessity + sufficiency for rooted increasing weighted trees: if `(G, ω, v)`
is a rooted increasing weighted tree, `m > μ(v)`, and `t ≥ 1`, then
`idealOfVars V K ∈ Ass((v^m, I(G_ω))^t) ↔ s(v, G_ω) + 1 ≤ t`. -/
theorem idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_pow_iff [Field K] [Finite V]
    {G : SimpleGraph V} {ω : Sym2 V → ℕ} {v : V} (hG : IsRootedIncreasingWeightedTree G ω v)
    {m : ℕ} (hm : muWeight G ω v < m) {t : ℕ} (ht : 1 ≤ t) :
    MvPolynomial.idealOfVars V K ∈ (rootedWeightedEdgeIdeal K G ω v m ^ t).associatedPrimes ↔
      sRoot G ω v + 1 ≤ t := by
  classical
  refine ⟨?_, idealOfVars_mem_associatedPrimes_rootedWeightedEdgeIdeal_pow_of_le K hG hm⟩
  intro ht_mem
  suffices hmain : ∀ (n : ℕ) {W : Type _} [Finite W] {H : SimpleGraph W} {ωH : Sym2 W → ℕ}
      {r : W}, IsRootedIncreasingWeightedTree H ωH r → Nat.card W = n →
      ∀ {mH tH : ℕ}, muWeight H ωH r < mH → 1 ≤ tH →
        MvPolynomial.idealOfVars W K ∈
          (rootedWeightedEdgeIdeal K H ωH r mH ^ tH).associatedPrimes →
        sRoot H ωH r + 1 ≤ tH from
    hmain (Nat.card V) hG rfl hm ht ht_mem
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H ωH r hHr hnW mH tH hmH htH htH_mem
    subst hnW
    have hFW := Fintype.ofFinite W
    by_cases hstar : IsStarAt H r
    · rw [sRoot_eq_zero_of_isStarAt hstar, zero_add]
      exact htH
    · have hcard2 : 2 ≤ Nat.card W := by
        by_contra hlt
        exact hstar (isStarAt_of_card_le_two (by omega) r)
      have hcard_U (y : W) : Nat.card ({y}ᶜ : Set W) = Nat.card W - 1 := by
        have h1 : Nat.card ({y}ᶜ : Set W) = Fintype.card (({y} : Set W)ᶜ : Set W) :=
          Nat.card_eq_fintype_card
        have h2 : Fintype.card ({y} : Set W) = 1 := by simp
        rw [h1, Fintype.card_compl_set, h2, Nat.card_eq_fintype_card]
      let J := rootedWeightedEdgeIdeal K H ωH r mH
      have hJ : MvPolynomial.IsMonomialIdeal J :=
        isMonomialIdeal_rootedWeightedEdgeIdeal K H ωH r mH
      let Tset : Set ℕ := {ℓ : ℕ | 1 ≤ ℓ ∧ MvPolynomial.idealOfVars W K ∈ (J ^ ℓ).associatedPrimes}
      have hTne : Tset.Nonempty := ⟨tH, htH, htH_mem⟩
      let k := sInf Tset
      obtain ⟨hk1, hk_mem⟩ := Nat.sInf_mem hTne
      have hk_le : k ≤ tH := Nat.sInf_le ⟨htH, htH_mem⟩
      have hk_min : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < k →
          MvPolynomial.idealOfVars W K ∉ (J ^ ℓ).associatedPrimes :=
        fun ℓ h1 hlt hℓ ↦ Nat.not_lt.mpr (Nat.sInf_le (s := Tset) ⟨h1, hℓ⟩) hlt
      suffices hs_le_k : sRoot H ωH r + 1 ≤ k from hs_le_k.trans hk_le
      rw [← MvPolynomial.coordVarIdeal_univ] at hk_mem
      obtain ⟨α, hcol⟩ :=
        ((hJ.pow k).mem_associatedPrimes_iff_exists_monomial_colon Set.univ).mp hk_mem
      rw [MvPolynomial.coordVarIdeal_univ] at hcol
      have hα_not : MvPolynomial.monomial α (1 : K) ∉ J ^ k := by
        intro hmem
        apply (MvPolynomial.isPrime_idealOfVars W K).ne_top
        rw [← hcol]
        exact eq_top_iff.mpr fun q _ ↦
          Submodule.mem_colon_singleton.mpr ((J ^ k).mul_mem_left q hmem)
      obtain ⟨v_s, p, hp_path, hp_len, hv_s_leaf, hmax, h3, h2, h4, h5⟩ :=
        exists_longest_path_from_root hHr hstar
      let v_sm1 := p.getVert (p.length - 1)
      let v_sm2 := p.getVert (p.length - 2)
      have hadj_last : H.Adj v_s v_sm1 := by
        have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
        rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length] at h
        exact h.symm
      have hadj_pred : H.Adj v_sm1 v_sm2 := by
        have h := p.adj_getVert_succ (i := p.length - 2) (by omega)
        rw [show p.length - 2 + 1 = p.length - 1 by omega] at h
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
      have hv_sm2_ne_vs : v_sm2 ≠ v_s := by
        intro heq
        have hinj := hp_path.getVert_injOn (by simp) (by simp)
          (heq.trans p.getVert_length.symm)
        omega
      obtain ⟨q_sm1, hq_sm1_path, hq_sm1_len, hq_sm1_snd⟩ :=
        exists_path_penultimate_to_root p hp_path hp_len
      have hmin_J :=
        minimalMonomialExponents_rootedWeightedEdgeIdeal_of_lt K hHr.isPosEdgeWeight hmH
      have claim_pair {y x : W} (hy : H.IsLeaf y) (hyx : H.Adj y x) (hyr : y ≠ r)
          (hmin_x : ∀ z : W, H.Adj x z → ωH s(y, x) ≤ ωH s(x, z)) :
          α y = ωH s(y, x) - 1 ∧ ωH s(y, x) ≤ α x := by
        have hy_col : MvPolynomial.monomial (Finsupp.single y 1 + α) (1 : K) ∈ J ^ k := by
          have hz_mem : MvPolynomial.X y ∈ (J ^ k).colon
              ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial W K)) := by
            rw [hcol, ← MvPolynomial.coordVarIdeal_univ, MvPolynomial.coordVarIdeal_def]
            exact Ideal.subset_span ⟨y, Set.mem_univ _, rfl⟩
          rwa [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul] at hz_mem
        obtain ⟨f, hf, hfle⟩ := hJ.mem_monomialUpperSet_pow_iff.mp
          (MvPolynomial.mem_monomialUpperSet_iff.mpr hy_col)
        have hmin_ex (j : Fin k) : ∃ δ ∈ MvPolynomial.minimalMonomialExponents J, δ ≤ f j :=
          MvPolynomial.exists_minimalMonomialExponents_le (hf j)
        choose g hg_min hg_le using hmin_ex
        have hgle : ∑ j : Fin k, g j ≤ Finsupp.single y 1 + α :=
          (Finset.sum_le_sum fun j _ ↦ hg_le j).trans hfle
        have hex_y : ∃ j₀ : Fin k, weightedSymEdgeExponent ωH x y ≤ g j₀ := by
          by_contra! hno
          have hsub_y : ∀ j : Fin k, g j y = 0 := by
            intro j
            have hgj := hg_min j
            rw [hmin_J] at hgj
            rcases hgj with hg_v | ⟨a, b, hab, hg_v⟩
            · rw [hg_v]
              exact Finsupp.single_eq_of_ne hyr
            · rw [hg_v]
              by_contra hy_ne
              have hy_in : y = a ∨ y = b := by
                by_contra! hnot
                exact hy_ne (weightedSymEdgeExponent_apply_of_ne ωH hnot.1 hnot.2)
              rcases hy_in with rfl | rfl
              · have hbx : b = x := hy.eq_of_adj hab hyx
                subst hbx
                exact hno j (by rw [hg_v, weightedSymEdgeExponent_symm])
              · have hax : a = x := hy.eq_of_adj hab.symm hyx
                subst hax
                exact hno j (by rw [hg_v])
          have hsum_le : ∑ j : Fin k, g j ≤ α := fun w ↦ by
            by_cases hwy : w = y
            · have h0 : (∑ j : Fin k, g j) y = 0 := by
                rw [Finset.sum_apply']
                exact Finset.sum_eq_zero fun j _ ↦ hsub_y j
              rw [hwy, h0]; exact Nat.zero_le _
            · have hw := hgle w
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hwy, zero_add] at hw
              exact hw
          have hmem_bad : MvPolynomial.monomial α (1 : K) ∈ J ^ k := by
            rw [← MvPolynomial.mem_monomialUpperSet_iff, hJ.mem_monomialUpperSet_pow_iff]
            exact ⟨g, fun j ↦ (hg_min j).prop, hsum_le⟩
          exact hα_not hmem_bad
        obtain ⟨j₀, hj₀⟩ := hex_y
        have hxy_le : weightedSymEdgeExponent ωH x y ≤ Finsupp.single y 1 + α := fun w ↦ by
          have h1 : g j₀ w ≤ (∑ j : Fin k, g j) w := by
            rw [Finset.sum_apply']
            exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (g j w)) (Finset.mem_univ j₀)
          exact (hj₀ w).trans (h1.trans (hgle w))
        have hαy_ge : ωH s(y, x) - 1 ≤ α y := by
          have h := hxy_le y
          rw [weightedSymEdgeExponent_apply_right hyx.ne.symm, Sym2.eq_swap, Finsupp.add_apply,
            Finsupp.single_eq_same] at h
          omega
        have hαx_ge : ωH s(y, x) ≤ α x := by
          have h := hxy_le x
          rw [weightedSymEdgeExponent_apply_left hyx.ne.symm, Sym2.eq_swap, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hyx.ne.symm, zero_add] at h
          exact h
        have hαy_lt : α y < ωH s(y, x) := by
          by_contra! hbig
          have hle_α : weightedSymEdgeExponent ωH x y ≤ α := fun w ↦ by
            by_cases hwy : w = y
            · subst hwy
              rw [weightedSymEdgeExponent_apply_right hyx.ne.symm, Sym2.eq_swap]
              exact hbig
            · by_cases hwx : w = x
              · subst hwx
                rw [weightedSymEdgeExponent_apply_left hyx.ne.symm, Sym2.eq_swap]
                exact hαx_ge
              · rw [weightedSymEdgeExponent_apply_of_ne ωH hwx hwy]
                exact Nat.zero_le _
          have hk2 : 2 ≤ k := by
            by_contra hk_lt
            have hk_eq : k = 1 := by omega
            rw [hk_eq, pow_one] at hα_not
            apply hα_not
            refine MvPolynomial.monomial_one_mem_of_le hle_α ?_
            dsimp only [J]
            rw [rootedWeightedEdgeIdeal_def, ← weightedSymEdgeMonomial_eq_monomial]
            exact Ideal.mem_sup_right (weightedSymEdgeMonomial_mem K (ω := ωH) hyx.symm)
          let γ : W →₀ ℕ := α - weightedSymEdgeExponent ωH x y
          have hα_split : α = weightedSymEdgeExponent ωH x y + γ := by
            ext w
            rw [Finsupp.add_apply, Finsupp.tsub_apply]
            have := hle_α w
            omega
          have hcol_sub : (J ^ (k - 1)).colon
              ({MvPolynomial.monomial γ (1 : K)} : Set (MvPolynomial W K)) =
                MvPolynomial.idealOfVars W K := by
            have hred := colon_pow_rootedWeightedEdgeIdeal_leaf_eq K hHr.isPosEdgeWeight hy hyx hyr
              hmH hmin_x hk2
            rw [← hcol, hα_split, show MvPolynomial.monomial
                (weightedSymEdgeExponent ωH x y + γ) (1 : K) =
                (MvPolynomial.X x ^ ωH s(y, x) * MvPolynomial.X y ^ ωH s(y, x)) *
                  MvPolynomial.monomial γ 1 from by
              rw [← mul_pow, Sym2.eq_swap (a := y),
                weightedSymEdgeMonomial_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]]
            ext q
            simp only [Submodule.mem_colon_singleton, smul_eq_mul]
            constructor
            · intro hq
              rw [← hred, Submodule.mem_colon_singleton, smul_eq_mul] at hq
              have heq : q * (MvPolynomial.X x ^ ωH s(y, x) * MvPolynomial.X y ^ ωH s(y, x) *
                  MvPolynomial.monomial γ 1) =
                  q * MvPolynomial.monomial γ 1 *
                    (MvPolynomial.X x ^ ωH s(y, x) * MvPolynomial.X y ^ ωH s(y, x)) := by
                ring
              rwa [heq]
            · intro hq
              rw [← hred, Submodule.mem_colon_singleton, smul_eq_mul]
              have heq : q * (MvPolynomial.X x ^ ωH s(y, x) * MvPolynomial.X y ^ ωH s(y, x) *
                  MvPolynomial.monomial γ 1) =
                  q * MvPolynomial.monomial γ 1 *
                    (MvPolynomial.X x ^ ωH s(y, x) * MvPolynomial.X y ^ ωH s(y, x)) := by
                ring
              rwa [← heq]
          have hprev_mem : MvPolynomial.idealOfVars W K ∈ (J ^ (k - 1)).associatedPrimes := by
            rw [← MvPolynomial.coordVarIdeal_univ]
            exact ((hJ.pow (k - 1)).mem_associatedPrimes_iff_exists_monomial_colon _).mpr
              ⟨γ, by rwa [← MvPolynomial.coordVarIdeal_univ] at hcol_sub⟩
          exact hk_min (k - 1) (by omega) (by omega) hprev_mem
        exact ⟨by omega, hαx_ge⟩
      have claim_ind {y x : W} (hy : H.IsLeaf y) (hyx : H.Adj y x) (hyr : y ≠ r)
          (hmin_x : ∀ z : W, H.Adj x z → ωH s(y, x) ≤ ωH s(x, z))
          (hs_eq : sRoot (H.induce {y}ᶜ) (restrictWeight Subtype.val ωH)
            ⟨r, Set.mem_compl_singleton_iff.mpr hyr.symm⟩ = sRoot H ωH r) :
          sRoot H ωH r + 1 ≤ k := by
        obtain ⟨hαy_eq, -⟩ := claim_pair hy hyx hyr hmin_x
        let U : Set W := {y}ᶜ
        let r' : U := ⟨r, Set.mem_compl_singleton_iff.mpr hyr.symm⟩
        let β : W →₀ ℕ := α.filter (· ∈ U)
        have hβy : β y = 0 := Finsupp.filter_apply_neg (· ∈ U) α (by simp [U])
        have hβ_sub : ∀ z ∈ U, β z = α z := fun z hz ↦ Finsupp.filter_apply_pos (· ∈ U) α hz
        have hβ_le_α : β ≤ α := fun w ↦ by by_cases hw : w ∈ U <;> simp [β, hw]
        have hβ_not : MvPolynomial.monomial β (1 : K) ∉ J ^ k :=
          fun hmem_β ↦ hα_not (MvPolynomial.monomial_one_mem_of_le hβ_le_α hmem_β)
        let H' := H.induce U
        let ω' := restrictWeight (Subtype.val : U → W) ωH
        let J' := rootedWeightedEdgeIdeal K H' ω' r' mH
        let β' : U →₀ ℕ := β.subtypeDomain (· ∈ U)
        have hJ' : MvPolynomial.IsMonomialIdeal J' :=
          isMonomialIdeal_rootedWeightedEdgeIdeal K H' ω' r' mH
        have hβ'_not : MvPolynomial.monomial β' (1 : K) ∉ J' ^ k := fun hmem' ↦
          hβ_not ((mem_rootedWeightedEdgeIdeal_pow_compl_singleton_iff K hHr.isPosEdgeWeight hyr
            mH hβy k).mpr hmem')
        have hβ'_col (z : U) :
            MvPolynomial.monomial (Finsupp.single z 1 + β') (1 : K) ∈ J' ^ k := by
          have hz_mem : MvPolynomial.X z.1 ∈ (J ^ k).colon
              ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial W K)) := by
            rw [hcol, ← MvPolynomial.coordVarIdeal_univ, MvPolynomial.coordVarIdeal_def]
            exact Ideal.subset_span ⟨z.1, Set.mem_univ _, rfl⟩
          rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul] at hz_mem
          have hzy : z.1 ≠ y := z.2
          have hlt_y : (Finsupp.single z.1 (1 : ℕ) + α) y < ωH s(y, x) := by
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hzy.symm, zero_add, hαy_eq]
            have := hHr.isPosEdgeWeight.pos hyx
            omega
          have hmem' :=
            filter_mem_rootedWeightedEdgeIdeal_pow_of_lt K hHr.isPosEdgeWeight hy hyx hyr
            hmH hlt_y hz_mem
          have heq :
              (Finsupp.single z.1 1 + α).subtypeDomain (· ∈ U) = Finsupp.single z 1 + β' := by
            ext ⟨w, hw⟩
            simp only [Finsupp.subtypeDomain_apply, Finsupp.add_apply, β', hβ_sub w hw]
            by_cases hwz : w = z.1
            · have hz_eq : (⟨w, hw⟩ : U) = z := Subtype.ext hwz
              rw [hz_eq, hwz, Finsupp.single_eq_same, Finsupp.single_eq_same]
            · have hne : (⟨w, hw⟩ : U) ≠ z := fun h ↦ hwz (congr_arg Subtype.val h)
              rw [Finsupp.single_eq_of_ne hwz, Finsupp.single_eq_of_ne hne]
          rwa [heq] at hmem'
        have hcol' : (J' ^ k).colon ({MvPolynomial.monomial β' (1 : K)} : Set (MvPolynomial U K)) =
            MvPolynomial.idealOfVars U K := by
          rw [← MvPolynomial.coordVarIdeal_univ]
          have hL := (hJ'.pow k).isMonomialIdeal_colon_singleton_monomial β'
          have hR := MvPolynomial.isMonomialIdeal_coordVarIdeal K (Set.univ : Set U)
          refine (hL.ext_iff hR).mpr fun δ ↦ ?_
          rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial,
            one_mul, ← MvPolynomial.mem_monomialUpperSet_iff]
          simp only [MvPolynomial.mem_coordVarIdeal_iff, MvPolynomial.support_monomial,
            ite_eq_right one_ne_zero, Finset.mem_singleton, forall_eq, Set.mem_univ, true_and,
            ne_eq]
          constructor
          · intro hmem
            by_contra! hδ_zero
            have hδ0 : δ = 0 := Finsupp.ext hδ_zero
            rw [hδ0, zero_add] at hmem
            exact hβ'_not hmem
          · rintro ⟨z, hz_ne⟩
            have hz1 : 1 ≤ δ z := Nat.one_le_iff_ne_zero.mpr hz_ne
            have hle : Finsupp.single z 1 + β' ≤ δ + β' := by
              refine add_le_add (fun w ↦ ?_) le_rfl
              by_cases hwz : w = z
              · subst hwz; rw [Finsupp.single_eq_same]; omega
              · rw [Finsupp.single_eq_of_ne hwz]; omega
            rw [MvPolynomial.mem_monomialUpperSet_iff]
            exact MvPolynomial.monomial_one_mem_of_le hle (hβ'_col z)
        have hmem_ind : MvPolynomial.idealOfVars U K ∈ (J' ^ k).associatedPrimes := by
          rw [← MvPolynomial.coordVarIdeal_univ]
          exact ((hJ'.pow k).mem_associatedPrimes_iff_exists_monomial_colon _).mpr
            ⟨β', by rwa [← MvPolynomial.coordVarIdeal_univ] at hcol'⟩
        have hHr' := isRootedIncreasingWeightedTree_induce_compl_singleton hHr hy hyr
        have hmH' : muWeight H' ω' r' < mH := (muWeight_induce_compl_singleton_le _).trans_lt hmH
        rw [← hs_eq]
        exact ih (Nat.card W - 1) (by omega) hHr' (hcard_U y) hmH' hk1 hmem_ind
      have hmin_sm1 : ∀ z : W, H.Adj v_sm1 z → ωH s(v_s, v_sm1) ≤ ωH s(v_sm1, z) := fun z hz ↦ by
        rw [Sym2.eq_swap (a := v_s)]
        exact h5 z hz
      by_cases hlt_sm : ωH s(v_s, v_sm1) < ωH s(v_sm1, v_sm2)
      · have hs_eq : sRoot (H.induce {v_s}ᶜ) (restrictWeight Subtype.val ωH)
            ⟨r, Set.mem_compl_singleton_iff.mpr hv_s_ne_r.symm⟩ = sRoot H ωH r := by
          dsimp only [v_sm2] at hlt_sm
          rw [← hq_sm1_snd] at hlt_sm
          exact (sRoot_induce_compl_singleton_eq_of_lt hHr.isTree.isAcyclic hv_s_leaf hadj_last
            hv_s_ne_r hq_sm1_path hlt_sm).symm
        exact claim_ind hv_s_leaf hadj_last hv_s_ne_r hmin_sm1 hs_eq
      · have heq_sm : ωH s(v_s, v_sm1) = ωH s(v_sm1, v_sm2) := by
          have hle1 : ωH s(v_sm1, v_s) ≤ ωH s(v_sm1, v_sm2) := h5 v_sm2 hadj_pred
          rw [Sym2.eq_swap (a := v_s)] at hlt_sm ⊢
          omega
        by_cases hex_other_leaf : ∃ z ∈ H.leafNeighbors v_sm1, z ≠ v_s ∧ z ≠ r
        · obtain ⟨z, ⟨hz_adj, hz_leaf⟩, hz_vs, hz_r⟩ := hex_other_leaf
          have hz_ne_sm2 : z ≠ v_sm2 := by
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
          have heq_w : ωH s(z, v_sm1) = ωH s(v_sm1, q_sm1.snd) := by
            have hw1 : ωH s(v_sm1, v_s) ≤ ωH s(v_sm1, z) := h5 z hz_adj
            have hw2 : ωH s(v_sm1, z) ≤ ωH s(v_sm1, v_sm2) := h4 z hz_adj
            dsimp only [v_sm2] at heq_sm hw2
            rw [hq_sm1_snd, Sym2.eq_swap (a := z)]
            rw [Sym2.eq_swap (a := v_s)] at heq_sm
            omega
          have hs_eq : sRoot (H.induce {v_s}ᶜ) (restrictWeight Subtype.val ωH)
              ⟨r, Set.mem_compl_singleton_iff.mpr hv_s_ne_r.symm⟩ = sRoot H ωH r :=
            (sRoot_induce_compl_singleton_eq_of_other_adj hHr.isTree.isAcyclic hv_s_leaf hadj_last
              hv_s_ne_r hv_sm1_ne_r hz_adj.symm hz_vs hq_sm1_path (hq_sm1_snd ▸ hz_ne_sm2)
              heq_w).symm
          exact claim_ind hv_s_leaf hadj_last hv_s_ne_r hmin_sm1 hs_eq
        · push Not at hex_other_leaf
          have hnb_sm1 : ∀ z : W, H.Adj v_sm1 z → z = q_sm1.snd ∨ z = v_s := by
            intro z hz
            rw [hq_sm1_snd]
            by_contra! hnot
            have hleaf_z := h3 z hz hnot.1
            exact hleaf_z.2 (hex_other_leaf z ⟨hz, hleaf_z.1⟩ hnot.2)
          by_cases hex_iv : ∃ z ∈ H.leafNeighbors v_sm2, ωH s(v_sm2, z) < ωH s(v_sm2, v_sm1)
          · obtain ⟨z, hz, hlt_z⟩ := hex_iv
            let Lset : Set ℕ := {k : ℕ | ∃ u ∈ H.leafNeighbors v_sm2, ωH s(v_sm2, u) = k}
            have hLne : Lset.Nonempty := ⟨_, z, hz, rfl⟩
            obtain ⟨u, ⟨hu_adj, hu_leaf⟩, hu_min_eq⟩ := Nat.sInf_mem hLne
            have hu_min : ∀ w ∈ H.leafNeighbors v_sm2, ωH s(v_sm2, u) ≤ ωH s(v_sm2, w) :=
              fun w hw ↦ hu_min_eq ▸ Nat.sInf_le ⟨w, hw, rfl⟩
            have hu_lt : ωH s(v_sm2, u) < ωH s(v_sm2, v_sm1) :=
              (hu_min z hz).trans_lt hlt_z
            have hu_ne_r : u ≠ r := by
              intro hur
              subst hur
              by_cases hlen3 : 3 ≤ p.length
              · obtain ⟨q₂, hq₂_path, _, hq₂_le⟩ := exists_path_pred2_to_root hHr p hp_path hlen3
                have heq_r : q₂.snd = u := by
                  let h_edge : H.Walk v_sm2 u := SimpleGraph.Walk.cons hu_adj .nil
                  have h_edge_p : h_edge.IsPath :=
                    SimpleGraph.Walk.IsPath.cons .nil (by simp [hu_adj.ne])
                  have hq_eq : q₂ = h_edge := Subtype.mk.inj <|
                    hHr.isTree.isAcyclic.subsingleton_path v_sm2 u |>.elim
                      ⟨q₂, hq₂_path⟩ ⟨h_edge, h_edge_p⟩
                  rw [hq_eq]; rfl
                change ωH s(v_sm1, v_sm2) ≤ ωH s(v_sm2, q₂.snd) at hq₂_le
                rw [heq_r, Sym2.eq_swap (a := v_sm1)] at hq₂_le
                omega
              · have hp2 : p.length = 2 := by omega
                have hr_sm2 : v_sm2 = u := by
                  change p.getVert (p.length - 2) = u
                  rw [hp2, Nat.sub_self, p.getVert_zero]
                exact hu_adj.ne hr_sm2
            have hs_eq : sRoot (H.induce {u}ᶜ) (restrictWeight Subtype.val ωH)
                ⟨r, Set.mem_compl_singleton_iff.mpr hu_ne_r.symm⟩ = sRoot H ωH r := by
              by_cases hsm2_r : v_sm2 = r
              · have hr_adj : H.Adj u r := hsm2_r ▸ hu_adj.symm
                exact (sRoot_induce_compl_singleton_eq_of_eq_root hu_leaf hr_adj).symm
              · have hlen3 : 3 ≤ p.length := by
                  by_contra hlt2
                  have hp2 : p.length = 2 := by omega
                  apply hsm2_r
                  change p.getVert (p.length - 2) = r
                  rw [hp2, Nat.sub_self, p.getVert_zero]
                obtain ⟨q₂, hq₂_path, _, hq₂_le⟩ := exists_path_pred2_to_root hHr p hp_path hlen3
                have hlt_q2 : ωH s(u, v_sm2) < ωH s(v_sm2, q₂.snd) := by
                  rw [Sym2.eq_swap (a := u)]
                  exact hu_lt.trans_le (by rw [Sym2.eq_swap (a := v_sm2)]; exact hq₂_le)
                exact (sRoot_induce_compl_singleton_eq_of_lt hHr.isTree.isAcyclic hu_leaf
                  hu_adj.symm hu_ne_r hq₂_path hlt_q2).symm
            have hmin_u : ∀ w : W, H.Adj v_sm2 w → ωH s(u, v_sm2) ≤ ωH s(v_sm2, w) := by
              intro w hw
              rw [Sym2.eq_swap (a := u)]
              by_cases hleaf_w : H.IsLeaf w
              · exact hu_min w ⟨hw, hleaf_w⟩
              · refine (hu_lt.trans_le ?_).le
                dsimp only [v_sm1, v_sm2]
                exact h2 w hw hleaf_w
            exact claim_ind hu_leaf hu_adj.symm hu_ne_r hmin_u hs_eq
          · push Not at hex_iv
            have hmin_sm2 : ∀ z : W, H.Adj v_sm2 z → ωH s(v_sm1, v_sm2) ≤ ωH s(v_sm2, z) := by
              intro z hz
              rw [Sym2.eq_swap (a := v_sm1)]
              by_cases hleaf_z : H.IsLeaf z
              · exact hex_iv z ⟨hz, hleaf_z⟩
              · dsimp only [v_sm1, v_sm2]; exact h2 z hz hleaf_z
            have hwt_eq : ωH s(v_s, v_sm1) = ωH s(v_sm1, q_sm1.snd) := by
              rw [hq_sm1_snd]; exact heq_sm
            have hs_add := sRoot_induce_compl_singleton_add_one hHr.isTree.isAcyclic hv_s_leaf
              hadj_last hv_s_ne_r hv_sm1_ne_r hq_sm1_path hnb_sm1 hwt_eq
            obtain ⟨hαvs_eq, hαsm1_ge⟩ := claim_pair hv_s_leaf hadj_last hv_s_ne_r hmin_sm1
            let U : Set W := {v_s}ᶜ
            let r' : U := ⟨r, Set.mem_compl_singleton_iff.mpr hv_s_ne_r.symm⟩
            let v_sm1' : U := ⟨v_sm1, hadj_last.ne.symm⟩
            let v_sm2' : U := ⟨v_sm2, hv_sm2_ne_vs⟩
            let H' := H.induce U
            let ω' := restrictWeight (Subtype.val : U → W) ωH
            let J' := rootedWeightedEdgeIdeal K H' ω' r' mH
            have hJ' : MvPolynomial.IsMonomialIdeal J' :=
              isMonomialIdeal_rootedWeightedEdgeIdeal K H' ω' r' mH
            have hα_filt_not : MvPolynomial.monomial (α.filter (· ∈ U)) (1 : K) ∉ J ^ k :=
              fun hmem ↦ hα_not (MvPolynomial.monomial_one_mem_of_le
                (fun w ↦ by by_cases hw : w ∈ U <;> simp [hw]) hmem)
            have hcol_filt_z (z : U) :
                MvPolynomial.monomial (Finsupp.single z.1 1 + α.filter (· ∈ U)) (1 : K) ∈
                  J ^ k := by
              have hz_mem : MvPolynomial.X z.1 ∈ (J ^ k).colon
                  ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial W K)) := by
                rw [hcol, ← MvPolynomial.coordVarIdeal_univ, MvPolynomial.coordVarIdeal_def]
                exact Ideal.subset_span ⟨z.1, Set.mem_univ _, rfl⟩
              rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
                MvPolynomial.monomial_mul_monomial, one_mul] at hz_mem
              have hzy : z.1 ≠ v_s := z.2
              have hlt_vs : (Finsupp.single z.1 (1 : ℕ) + α) v_s < ωH s(v_s, v_sm1) := by
                rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hzy.symm, zero_add, hαvs_eq]
                have := hHr.isPosEdgeWeight.pos hadj_last
                omega
              have hmem' := filter_mem_rootedWeightedEdgeIdeal_pow_of_lt K hHr.isPosEdgeWeight
                hv_s_leaf hadj_last hv_s_ne_r hmH hlt_vs hz_mem
              have heq : (Finsupp.single z.1 1 + α).subtypeDomain (· ∈ U) =
                  (Finsupp.single z.1 1 + α.filter (· ∈ U)).subtypeDomain (· ∈ U) := by
                ext ⟨w, hw⟩
                simp only [Finsupp.subtypeDomain_apply, Finsupp.add_apply,
                  Finsupp.filter_apply_pos _ _ hw]
              rw [heq] at hmem'
              exact (mem_rootedWeightedEdgeIdeal_pow_compl_singleton_iff K hHr.isPosEdgeWeight
                hv_s_ne_r mH (by simp [U, hzy.symm]) k).mpr hmem'
            have hcol_filt_z' (z : U) :
                MvPolynomial.monomial
                  (Finsupp.single z 1 + (α.filter (· ∈ U)).subtypeDomain (· ∈ U)) (1 : K) ∈
                  J' ^ k := by
              have hmem := hcol_filt_z z
              have hzy : z.1 ≠ v_s := z.2
              rw [mem_rootedWeightedEdgeIdeal_pow_compl_singleton_iff K hHr.isPosEdgeWeight
                hv_s_ne_r mH (by simp [U, hzy.symm]) k] at hmem
              have heq : (Finsupp.single z.1 1 + α.filter (· ∈ U)).subtypeDomain (· ∈ U) =
                  Finsupp.single z 1 + (α.filter (· ∈ U)).subtypeDomain (· ∈ U) := by
                ext ⟨w, hw⟩
                simp only [Finsupp.subtypeDomain_apply, Finsupp.add_apply]
                by_cases hwz : w = z.1
                · have hz_eq : (⟨w, hw⟩ : U) = z := Subtype.ext hwz
                  rw [hz_eq, hwz, Finsupp.single_eq_same, Finsupp.single_eq_same]
                · have hne : (⟨w, hw⟩ : U) ≠ z := fun h ↦ hwz (congr_arg Subtype.val h)
                  rw [Finsupp.single_eq_of_ne hwz, Finsupp.single_eq_of_ne hne]
              rwa [heq] at hmem
            have hsm2_ge : ωH s(v_sm2, v_sm1) ≤ α v_sm2 := by
              have hmem := hcol_filt_z v_sm1'
              obtain ⟨f, hf, hfle⟩ := hJ.mem_monomialUpperSet_pow_iff.mp
                (MvPolynomial.mem_monomialUpperSet_iff.mpr hmem)
              have hmin_ex (j : Fin k) :
                  ∃ δ ∈ MvPolynomial.minimalMonomialExponents J, δ ≤ f j :=
                MvPolynomial.exists_minimalMonomialExponents_le (hf j)
              choose g hg_min hg_le using hmin_ex
              have hgle : ∑ j : Fin k, g j ≤ Finsupp.single v_sm1 1 + α.filter (· ∈ U) :=
                (Finset.sum_le_sum fun j _ ↦ hg_le j).trans hfle
              have hex_sm1 : ∃ j₀ : Fin k, g j₀ v_sm1 ≠ 0 := by
                by_contra! hno
                have hsum_le : ∑ j : Fin k, g j ≤ α.filter (· ∈ U) := fun w ↦ by
                  by_cases hw1 : w = v_sm1
                  · subst hw1
                    have h0 : (∑ j : Fin k, g j) v_sm1 = 0 := by
                      rw [Finset.sum_apply']
                      exact Finset.sum_eq_zero fun j _ ↦ hno j
                    rw [h0]; exact Nat.zero_le _
                  · have hw := hgle w
                    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hw1, zero_add] at hw
                    exact hw
                have hmem_bad : MvPolynomial.monomial (α.filter (· ∈ U)) (1 : K) ∈ J ^ k := by
                  rw [← MvPolynomial.mem_monomialUpperSet_iff, hJ.mem_monomialUpperSet_pow_iff]
                  exact ⟨g, fun j ↦ (hg_min j).prop, hsum_le⟩
                exact hα_filt_not hmem_bad
              obtain ⟨j₀, hj₀⟩ := hex_sm1
              have hgj₀_eq : g j₀ = weightedSymEdgeExponent ωH v_sm2 v_sm1 := by
                have hmin0 := hg_min j₀
                rw [hmin_J] at hmin0
                rcases hmin0 with hg_v | ⟨a, b, hab, hg_v⟩
                · exact False.elim (hj₀ (by rw [hg_v]; exact Finsupp.single_eq_of_ne hv_sm1_ne_r))
                · rw [hg_v] at hj₀ ⊢
                  have h_or : v_sm1 = a ∨ v_sm1 = b := by
                    by_contra! hnot
                    exact hj₀ (weightedSymEdgeExponent_apply_of_ne ωH hnot.1 hnot.2)
                  have hno_vs : ∀ w : W,
                      g j₀ w ≤ (Finsupp.single v_sm1 (1 : ℕ) + α.filter (· ∈ U)) w :=
                    fun w ↦ by
                      have h1 : g j₀ w ≤ (∑ j : Fin k, g j) w := by
                        rw [Finset.sum_apply']
                        exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (g j w))
                          (Finset.mem_univ j₀)
                      exact h1.trans (hgle w)
                  have ha_ne_vs : a ≠ v_s := by
                    intro havs
                    have hvs0 := hno_vs v_s
                    rw [havs] at hab
                    rw [hg_v, havs, Finsupp.add_apply, Finsupp.single_eq_of_ne hadj_last.ne,
                      Finsupp.filter_apply_neg (· ∈ U) α (by simp [U]), zero_add,
                      weightedSymEdgeExponent_apply_left hab.ne] at hvs0
                    have := hHr.isPosEdgeWeight.pos hab
                    omega
                  have hb_ne_vs : b ≠ v_s := by
                    intro hbvs
                    have hvs0 := hno_vs v_s
                    rw [hbvs] at hab
                    rw [hg_v, hbvs, Finsupp.add_apply, Finsupp.single_eq_of_ne hadj_last.ne,
                      Finsupp.filter_apply_neg (· ∈ U) α (by simp [U]), zero_add,
                      weightedSymEdgeExponent_apply_right hab.ne] at hvs0
                    have := hHr.isPosEdgeWeight.pos hab
                    omega
                  rcases h_or with rfl | rfl
                  · have hbeq : b = v_sm2 := by
                      have hb := (hnb_sm1 b hab).resolve_right hb_ne_vs
                      exact hb.trans hq_sm1_snd
                    rw [hbeq, weightedSymEdgeExponent_symm]
                  · have haeq : a = v_sm2 := by
                      have ha := (hnb_sm1 a hab.symm).resolve_right ha_ne_vs
                      exact ha.trans hq_sm1_snd
                    rw [haeq]
              have h2_le := hgle v_sm2
              have h1_le : g j₀ v_sm2 ≤ (∑ j : Fin k, g j) v_sm2 := by
                rw [Finset.sum_apply']
                exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (g j v_sm2))
                  (Finset.mem_univ j₀)
              have hne21 : v_sm2 ≠ v_sm1 := hadj_pred.ne.symm
              rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne21, zero_add] at h2_le
              rw [Finsupp.filter_apply_pos _ _ (Set.mem_compl_singleton_iff.mpr hv_sm2_ne_vs)]
                at h2_le
              rw [hgj₀_eq, weightedSymEdgeExponent_apply_left hne21] at h1_le
              exact h1_le.trans h2_le
            let β₀ : U →₀ ℕ := (α.filter (· ∈ U)).subtypeDomain (· ∈ U)
            have hle_edge_β₀ : weightedSymEdgeExponent ω' v_sm2' v_sm1' ≤ β₀ := fun ⟨w, hw⟩ ↦ by
              have hv21' : v_sm2' ≠ v_sm1' := fun h ↦ hadj_pred.ne.symm (congr_arg Subtype.val h)
              simp only [β₀, Finsupp.subtypeDomain_apply, weightedSymEdgeExponent_def,
                Finsupp.add_apply, ω', restrictWeight_mk, Finsupp.filter_apply_pos _ _ hw]
              by_cases hw2 : (⟨w, hw⟩ : U) = v_sm2'
              · have hweq : w = v_sm2 := congr_arg Subtype.val hw2
                rw [hw2, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hv21', add_zero, hweq]
                dsimp only [v_sm2', v_sm1']
                exact hsm2_ge
              · by_cases hw1 : (⟨w, hw⟩ : U) = v_sm1'
                · have hweq : w = v_sm1 := congr_arg Subtype.val hw1
                  have hsw : ωH s(v_s, v_sm1) = ωH s(v_sm1, v_sm2) := by
                    dsimp only [v_sm2]
                    rw [← hq_sm1_snd]
                    exact hwt_eq
                  rw [Finsupp.single_eq_of_ne hw2, hw1, Finsupp.single_eq_same, zero_add, hweq]
                  dsimp only [v_sm2', v_sm1']
                  rw [Sym2.eq_swap (a := v_sm2)]
                  omega
                · rw [Finsupp.single_eq_of_ne hw2, Finsupp.single_eq_of_ne hw1]
                  exact Nat.zero_le _
            have hk2 : 2 ≤ k := by
              by_contra hk_lt
              have hk_eq : k = 1 := by omega
              apply hα_filt_not
              dsimp only [J]
              rw [hk_eq, mem_rootedWeightedEdgeIdeal_pow_compl_singleton_iff K hHr.isPosEdgeWeight
                hv_s_ne_r mH (Finsupp.filter_apply_neg (· ∈ U) α (by simp [U])) 1, pow_one]
              refine MvPolynomial.monomial_one_mem_of_le hle_edge_β₀ ?_
              rw [rootedWeightedEdgeIdeal_def, ← weightedSymEdgeMonomial_eq_monomial]
              exact Ideal.mem_sup_right
                (weightedSymEdgeMonomial_mem K (ω := ω') (show H'.Adj v_sm2' v_sm1' from
                  hadj_pred.symm))
            let γ : U →₀ ℕ := β₀ - weightedSymEdgeExponent ω' v_sm2' v_sm1'
            have hβ₀_split : β₀ = weightedSymEdgeExponent ω' v_sm2' v_sm1' + γ := by
              ext u
              rw [Finsupp.add_apply, Finsupp.tsub_apply]
              have := hle_edge_β₀ u
              omega
            have hv_sm1'_leaf : H'.IsLeaf v_sm1' := by
              refine ⟨v_sm2', hadj_pred, fun z hz ↦ Subtype.ext ?_⟩
              exact ((hnb_sm1 z.1 hz).resolve_right z.2).trans hq_sm1_snd
            have hHr' := isRootedIncreasingWeightedTree_induce_compl_singleton hHr hv_s_leaf
              hv_s_ne_r
            have hmH' : muWeight H' ω' r' < mH :=
              (muWeight_induce_compl_singleton_le _).trans_lt hmH
            have hred := colon_pow_rootedWeightedEdgeIdeal_leaf_eq K hHr'.isPosEdgeWeight
              hv_sm1'_leaf (show H'.Adj v_sm1' v_sm2' from hadj_pred)
              (fun h ↦ hv_sm1_ne_r (congr_arg Subtype.val h)) hmH'
              (fun z (hz : H'.Adj v_sm2' z) ↦ by
                rw [restrictWeight_mk, restrictWeight_mk]
                exact hmin_sm2 z.1 hz) hk2
            have hcol_sub : (J' ^ (k - 1)).colon
                ({MvPolynomial.monomial γ (1 : K)} : Set (MvPolynomial U K)) =
                  MvPolynomial.idealOfVars U K := by
              have hcol_β₀ : (J' ^ k).colon
                  ({MvPolynomial.monomial β₀ (1 : K)} : Set (MvPolynomial U K)) =
                    MvPolynomial.idealOfVars U K := by
                rw [← MvPolynomial.coordVarIdeal_univ]
                have hL := (hJ'.pow k).isMonomialIdeal_colon_singleton_monomial β₀
                have hR := MvPolynomial.isMonomialIdeal_coordVarIdeal K (Set.univ : Set U)
                refine (hL.ext_iff hR).mpr fun δ ↦ ?_
                rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial,
                  one_mul, ← MvPolynomial.mem_monomialUpperSet_iff]
                simp only [MvPolynomial.mem_coordVarIdeal_iff, MvPolynomial.support_monomial,
                  ite_eq_right one_ne_zero, Finset.mem_singleton, forall_eq, Set.mem_univ,
                  true_and, ne_eq]
                constructor
                · intro hmem
                  by_contra! hδ_zero
                  have hδ0 : δ = 0 := Finsupp.ext hδ_zero
                  rw [hδ0, zero_add] at hmem
                  apply hα_filt_not
                  rw [mem_rootedWeightedEdgeIdeal_pow_compl_singleton_iff K hHr.isPosEdgeWeight
                    hv_s_ne_r mH (Finsupp.filter_apply_neg _ _ (by simp [U])) k]
                  exact hmem
                · rintro ⟨z, hz_ne⟩
                  have hz1 : 1 ≤ δ z := Nat.one_le_iff_ne_zero.mpr hz_ne
                  have hle : Finsupp.single z 1 + β₀ ≤ δ + β₀ := by
                    refine add_le_add (fun w ↦ ?_) le_rfl
                    by_cases hwz : w = z
                    · subst hwz; rw [Finsupp.single_eq_same]; omega
                    · rw [Finsupp.single_eq_of_ne hwz]; omega
                  rw [MvPolynomial.mem_monomialUpperSet_iff]
                  exact MvPolynomial.monomial_one_mem_of_le hle (hcol_filt_z' z)
              rw [← hcol_β₀, hβ₀_split, show MvPolynomial.monomial
                  (weightedSymEdgeExponent ω' v_sm2' v_sm1' + γ) (1 : K) =
                  (MvPolynomial.X v_sm2' ^ ω' s(v_sm1', v_sm2') *
                    MvPolynomial.X v_sm1' ^ ω' s(v_sm1', v_sm2')) *
                    MvPolynomial.monomial γ 1 from by
                rw [← mul_pow, Sym2.eq_swap (a := v_sm1'),
                  weightedSymEdgeMonomial_eq_monomial, MvPolynomial.monomial_mul_monomial,
                  one_mul]]
              ext q
              simp only [Submodule.mem_colon_singleton, smul_eq_mul]
              constructor
              · intro hq
                rw [← hred, Submodule.mem_colon_singleton, smul_eq_mul] at hq
                have heq : q * (MvPolynomial.X v_sm2' ^ ω' s(v_sm1', v_sm2') *
                    MvPolynomial.X v_sm1' ^ ω' s(v_sm1', v_sm2') *
                    MvPolynomial.monomial γ 1) =
                    q * MvPolynomial.monomial γ 1 *
                      (MvPolynomial.X v_sm2' ^ ω' s(v_sm1', v_sm2') *
                        MvPolynomial.X v_sm1' ^ ω' s(v_sm1', v_sm2')) := by
                  ring
                rwa [heq]
              · intro hq
                rw [← hred, Submodule.mem_colon_singleton, smul_eq_mul]
                have heq : q * (MvPolynomial.X v_sm2' ^ ω' s(v_sm1', v_sm2') *
                    MvPolynomial.X v_sm1' ^ ω' s(v_sm1', v_sm2') *
                    MvPolynomial.monomial γ 1) =
                    q * MvPolynomial.monomial γ 1 *
                      (MvPolynomial.X v_sm2' ^ ω' s(v_sm1', v_sm2') *
                        MvPolynomial.X v_sm1' ^ ω' s(v_sm1', v_sm2')) := by
                  ring
                rwa [← heq]
            have hprev_mem : MvPolynomial.idealOfVars U K ∈ (J' ^ (k - 1)).associatedPrimes := by
              rw [← MvPolynomial.coordVarIdeal_univ]
              exact ((hJ'.pow (k - 1)).mem_associatedPrimes_iff_exists_monomial_colon _).mpr
                ⟨γ, by rwa [← MvPolynomial.coordVarIdeal_univ] at hcol_sub⟩
            have hind_k := ih (Nat.card W - 1) (by omega) hHr' (hcard_U v_s) hmH'
              (by omega : 1 ≤ k - 1) hprev_mem
            omega

end RootedCharacterization

end Papers.arxiv_2509_04774

end
