module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06896.Defs
import Papers.arxiv_2507_06896.BalanceExample

/-!
# Balance of Non-Uniform Cellular Automata

This module formalizes Theorems 3 and 4 from Section 4 (Balance) of
`samplepaper.tex` (`arXiv:2507.06896`, lines 465–508) strictly under
standard Lean axioms; Example 2 and Lemma `ineq2` live in
`Papers.arxiv_2507_06896.BalanceExample`.

## Main declarations

* `Papers.arxiv_2507_06896.balanced_of_recurrent_of_surjective`: every surjective 1D NUCA with a
  spatially recurrent rule distribution is balanced.
* `Papers.arxiv_2507_06896.bij_bal`: every bijective 1D NUCA over a finite rule set is balanced.

## Source correspondence

Corresponds to `samplepaper.tex` (`arXiv:2507.06896`, Section 4).
-/

public section

namespace Papers.arxiv_2507_06896

private lemma balanced_empty {S : Type*} [Fintype S] (θ : ℤ → GradedLocalRule S)
    (p : (∅ : Finset ℤ) → S) :
    Nat.card {q : domainNeighborhood θ ∅ → S // localTransition θ ∅ q = p} =
      Fintype.card S ^ ((domainNeighborhood θ ∅).card - (∅ : Finset ℤ).card) := by
  have hND : domainNeighborhood θ ∅ = ∅ := by
    ext y
    simp [mem_domainNeighborhood_iff]
  have hnot : ∀ y : ℤ, y ∉ domainNeighborhood θ ∅ := by
    rw [hND]
    exact Finset.notMem_empty
  have hcard0 : (domainNeighborhood θ ∅).card - (∅ : Finset ℤ).card = 0 := by
    rw [hND]
    simp
  rw [hcard0, pow_zero]
  have huniq : Unique {q : domainNeighborhood θ ∅ → S // localTransition θ ∅ q = p} :=
    { default := ⟨fun x ↦ False.elim (hnot x.1 x.2),
        funext fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)⟩
      uniq := fun q ↦ Subtype.ext (funext fun x ↦ False.elim (hnot x.1 x.2)) }
  exact Nat.card_unique

/-! ### Theorem 3: Surjective spatially recurrent NUCA are balanced -/

section RecurrentSurjectiveBalanced

private def localTransitionOn {S : Type*} (θ : ℤ → GradedLocalRule S)
    (D E : Finset ℤ) (s₀ : S) (q : E → S) (x : D) : S :=
  globalTransition θ (fun y ↦ if hy : y ∈ E then q ⟨y, hy⟩ else s₀) x.1

private lemma localTransitionOn_eq_localTransition {S : Type*} (θ : ℤ → GradedLocalRule S)
    {D E : Finset ℤ} (hsub : domainNeighborhood θ D ⊆ E) (s₀ : S) (q : E → S) :
    localTransitionOn θ D E s₀ q = localTransition θ D (fun y ↦ q ⟨y.1, hsub y.2⟩) := by
  funext x
  rw [localTransitionOn]
  exact (localTransition_apply_eq θ D (fun y ↦ q ⟨y.1, hsub y.2⟩)
    (fun y ↦ if hy : y ∈ E then q ⟨y, hy⟩ else s₀)
    (fun y ↦ dite_eq_left (hsub y.2)) x).symm

private lemma localTransitionOn_restrict {S : Type*} (θ : ℤ → GradedLocalRule S)
    {D E : Finset ℤ} (hsub : domainNeighborhood θ D ⊆ E) (s₀ : S) (c : ℤ → S) :
    localTransitionOn θ D E s₀ (fun y ↦ c y.1) = fun x : D ↦ globalTransition θ c x.1 := by
  funext x
  simp only [localTransitionOn]
  apply globalTransition_apply_congr
  intro y hy
  have hyE : y ∈ E := hsub ((mem_domainNeighborhood_iff θ D y).2 ⟨x.1, x.2, hy⟩)
  exact dite_eq_left hyE

private def splitPiSubset {S : Type*} {A B : Finset ℤ} (hAB : A ⊆ B) :
    (B → S) ≃ (A → S) × ((B \ A : Finset ℤ) → S) where
  toFun q := (fun a ↦ q ⟨a.1, hAB a.2⟩, fun b ↦ q ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩)
  invFun pq b :=
    if hb : b.1 ∈ A then pq.1 ⟨b.1, hb⟩
    else pq.2 ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩
  left_inv q := by
    funext b
    by_cases hb : b.1 ∈ A
    · exact dite_eq_left hb
    · exact dite_eq_right hb
  right_inv pq := by
    ext a
    · exact dite_eq_left a.2
    · have ha : a.1 ∉ A := (Finset.mem_sdiff.mp a.2).2
      exact dite_eq_right ha

private lemma card_fiber_restrict {S : Type*} [Fintype S] {A B : Finset ℤ} (hAB : A ⊆ B)
    (u : A → S) :
    Nat.card {q : B → S // (fun a : A ↦ q ⟨a.1, hAB a.2⟩) = u} =
      Fintype.card S ^ (B.card - A.card) := by
  let e : {q : B → S // (fun a : A ↦ q ⟨a.1, hAB a.2⟩) = u} ≃
      ((B \ A : Finset ℤ) → S) :=
    { toFun := fun q ↦ (splitPiSubset hAB q.1).2
      invFun := fun r ↦ ⟨(splitPiSubset hAB).symm (u, r), by
        funext a
        exact dite_eq_left a.2⟩
      left_inv := fun q ↦ by
        ext b
        dsimp [splitPiSubset]
        by_cases hb : b.1 ∈ A
        · rw [dite_eq_left hb]
          exact (congrFun q.2 ⟨b.1, hb⟩).symm
        · exact dite_eq_right hb
      right_inv := fun r ↦ by
        funext b
        have hb : b.1 ∉ A := (Finset.mem_sdiff.mp b.2).2
        exact dite_eq_right hb }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe,
    Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]

private lemma card_fiber_superdomain {S : Type*} [Fintype S] (θ : ℤ → GradedLocalRule S)
    {D E : Finset ℤ} (hsub : domainNeighborhood θ D ⊆ E) (s₀ : S) (p : D → S) :
    Nat.card {q : E → S // localTransitionOn θ D E s₀ q = p} =
      Nat.card {q₀ : domainNeighborhood θ D → S // localTransition θ D q₀ = p} *
        Fintype.card S ^ (E.card - (domainNeighborhood θ D).card) := by
  let e : {q : E → S // localTransitionOn θ D E s₀ q = p} ≃
      {q₀ : domainNeighborhood θ D → S // localTransition θ D q₀ = p} ×
        ((E \ domainNeighborhood θ D : Finset ℤ) → S) :=
    { toFun := fun q ↦
        (⟨(splitPiSubset hsub q.1).1, by
          dsimp [splitPiSubset]
          rw [← localTransitionOn_eq_localTransition θ hsub s₀ q.1]
          exact q.2⟩,
         (splitPiSubset hsub q.1).2)
      invFun := fun pair ↦
        ⟨(splitPiSubset hsub).symm (pair.1.1, pair.2), by
          rw [localTransitionOn_eq_localTransition θ hsub s₀]
          have hres : (fun y : domainNeighborhood θ D ↦
              ((splitPiSubset hsub).symm (pair.1.1, pair.2)) ⟨y.1, hsub y.2⟩) = pair.1.1 := by
            funext y
            exact dite_eq_left y.2
          rw [hres]
          exact pair.1.2⟩
      left_inv := fun q ↦ Subtype.ext ((splitPiSubset hsub).left_inv q.1)
      right_inv := fun pair ↦ by
        ext
        · exact congrFun (congrArg Prod.fst ((splitPiSubset hsub).right_inv (pair.1.1, pair.2))) _
        · exact congrFun
            (congrArg Prod.snd ((splitPiSubset hsub).right_inv (pair.1.1, pair.2))) _ }
  have hcard_tail :
      Nat.card ((E \ domainNeighborhood θ D : Finset ℤ) → S) =
        Fintype.card S ^ (E.card - (domainNeighborhood θ D).card) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hsub]
  rw [Nat.card_congr e, Nat.card_prod, hcard_tail]

private lemma card_Icc_eq (a b : ℤ) (hab : a ≤ b) :
    (Finset.Icc a b).card = (b - a).toNat + 1 := by
  rw [Int.card_Icc]
  omega

private lemma domainNeighborhood_Icc_subset {S : Type*} (θ : ℤ → GradedLocalRule S) {r : ℕ}
    (hr : ∀ x : ℤ, (θ x).radius ≤ r) (a b : ℤ) :
    domainNeighborhood θ (Finset.Icc a b) ⊆ Finset.Icc (a - (r : ℤ)) (b + (r : ℤ)) := by
  intro y hy
  obtain ⟨x, hxI, hyx⟩ := (mem_domainNeighborhood_iff θ (Finset.Icc a b) y).1 hy
  rw [Finset.mem_Icc] at hxI ⊢
  rw [mem_cellNeighborhood_iff] at hyx
  have hrx : ((θ x).radius : ℤ) ≤ (r : ℤ) := Nat.cast_le.mpr (hr x)
  omega

private lemma isBalanced_of_intervals {S : Type*} [Fintype S] (θ : ℤ → GradedLocalRule S)
    (s₀ : S) {r : ℕ} (hr : ∀ x : ℤ, (θ x).radius ≤ r)
    (hIcc : ∀ (a b : ℤ), a ≤ b → ∀ (p₁ : Finset.Icc a b → S),
      Nat.card {q : Finset.Icc (a - (r : ℤ)) (b + (r : ℤ)) → S //
        localTransitionOn θ (Finset.Icc a b) (Finset.Icc (a - (r : ℤ)) (b + (r : ℤ))) s₀ q = p₁} =
        Fintype.card S ^ (2 * r)) :
    IsBalanced θ := by
  have hs_pos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨s₀⟩
  intro D p
  rcases D.eq_empty_or_nonempty with rfl | hD
  · exact balanced_empty θ p
  · let a : ℤ := D.min' hD
    let b : ℤ := D.max' hD
    let I : Finset ℤ := Finset.Icc a b
    let E : Finset ℤ := Finset.Icc (a - (r : ℤ)) (b + (r : ℤ))
    have hab : a ≤ b := Finset.min'_le D b (Finset.max'_mem D hD)
    have hDI : D ⊆ I := fun x hx ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le D x hx, Finset.le_max' D x hx⟩
    have hIE : domainNeighborhood θ I ⊆ E := domainNeighborhood_Icc_subset θ hr a b
    have hDE : domainNeighborhood θ D ⊆ E := by
      intro y hy
      obtain ⟨x, hxD, hyx⟩ := (mem_domainNeighborhood_iff θ D y).1 hy
      exact hIE ((mem_domainNeighborhood_iff θ I y).2 ⟨x, hDI hxD, hyx⟩)
    have hcardI : I.card = (b - a).toNat + 1 := card_Icc_eq a b hab
    have hcardE : E.card = I.card + 2 * r := by
      rw [card_Icc_eq (a - (r : ℤ)) (b + (r : ℤ)) (by omega), hcardI]
      omega
    have hfib_decomp :
        Nat.card {q : E → S // localTransitionOn θ D E s₀ q = p} =
          Fintype.card S ^ (E.card - D.card) := by
      classical
      let T := {p₁ : I → S // (fun x : D ↦ p₁ ⟨x.1, hDI x.2⟩) = p}
      let eFib : {q : E → S // localTransitionOn θ D E s₀ q = p} ≃
          Σ (p₁ : T), {q : E → S // localTransitionOn θ I E s₀ q = p₁.1} :=
        { toFun := fun q ↦ ⟨⟨localTransitionOn θ I E s₀ q.1, q.2⟩, ⟨q.1, rfl⟩⟩
          invFun := fun s ↦ ⟨s.2.1, by
            have h := s.2.2
            calc localTransitionOn θ D E s₀ s.2.1
                = fun x : D ↦ localTransitionOn θ I E s₀ s.2.1 ⟨x.1, hDI x.2⟩ := rfl
              _ = fun x : D ↦ s.1.1 ⟨x.1, hDI x.2⟩ := by rw [h]
              _ = p := s.1.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun s ↦ by
            rcases s with ⟨⟨p₁, hp₁⟩, ⟨q, hq⟩⟩
            have hq' : localTransitionOn θ I E s₀ q = p₁ := hq
            subst hq'
            rfl }
      rw [Nat.card_congr eFib, Nat.card_sigma]
      have hsum_eq : (∑ p₁ : T, Nat.card {q : E → S // localTransitionOn θ I E s₀ q = p₁.1}) =
          Fintype.card S ^ (I.card - D.card) * Fintype.card S ^ (2 * r) := by
        calc (∑ p₁ : T, Nat.card {q : E → S // localTransitionOn θ I E s₀ q = p₁.1})
            = ∑ _p₁ : T, Fintype.card S ^ (2 * r) :=
              Finset.sum_congr rfl fun p₁ _ ↦ hIcc a b hab p₁.1
          _ = Fintype.card T * Fintype.card S ^ (2 * r) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ = Nat.card T * Fintype.card S ^ (2 * r) := by rw [Nat.card_eq_fintype_card]
          _ = Fintype.card S ^ (I.card - D.card) * Fintype.card S ^ (2 * r) := by
              rw [card_fiber_restrict hDI p]
      rw [hsum_eq, ← pow_add]
      congr 1
      have hDI_card : D.card ≤ I.card := Finset.card_le_card hDI
      omega
    rw [card_fiber_superdomain θ hDE s₀ p] at hfib_decomp
    have h1 : D.card ≤ (domainNeighborhood θ D).card :=
      Finset.card_le_card (subset_domainNeighborhood θ D)
    have h2 : (domainNeighborhood θ D).card ≤ E.card := Finset.card_le_card hDE
    have hsplit : E.card - D.card =
        ((domainNeighborhood θ D).card - D.card) + (E.card - (domainNeighborhood θ D).card) := by
      omega
    rw [hsplit, pow_add] at hfib_decomp
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hs_pos _) hfib_decomp

private lemma exists_disjoint_copy {α : Type*} {θ : ℤ → α} (hrec : IsSpatiallyRecurrent θ)
    (I F : Finset ℤ) :
    ∃ d : ℤ, (∀ x ∈ I, θ (x + d) = θ x) ∧ Disjoint (I.map (addRightEmbedding d)) F := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hI
  · exact ⟨0, by simp, by simp⟩
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨0, by simp, by simp⟩
  by_contra! hall
  let A : ℤ := min 0 (F.min' hF - I.max' hI)
  let B : ℤ := max 0 (F.max' hF - I.min' hI)
  have hA0 : A ≤ 0 := min_le_left _ _
  have h0B : 0 ≤ B := le_max_left _ _
  let validShifts : Finset ℤ :=
    (Finset.Icc A B).filter (fun d ↦ ∀ x ∈ I, θ (x + d) = θ x)
  have hmem_valid : ∀ d : ℤ, (∀ x ∈ I, θ (x + d) = θ x) → d ∈ validShifts := by
    intro d hd
    have hndisj := hall d hd
    rw [Finset.not_disjoint_iff] at hndisj
    obtain ⟨z, hzI, hzF⟩ := hndisj
    obtain ⟨x, hxI, rfl⟩ := Finset.mem_map.mp hzI
    have hx_min : I.min' hI ≤ x := Finset.min'_le I x hxI
    have hx_max : x ≤ I.max' hI := Finset.le_max' I x hxI
    have hz_min : F.min' hF ≤ x + d := Finset.min'_le F _ hzF
    have hz_max : x + d ≤ F.max' hF := Finset.le_max' F _ hzF
    have hAd : A ≤ d := le_trans (min_le_right _ _) (by omega)
    have hdB : d ≤ B := le_trans (by omega) (le_max_right _ _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hAd, hdB⟩, hd⟩
  have h0_mem : 0 ∈ validShifts := hmem_valid 0 (fun x _ ↦ by simp)
  have hvalid_ne : validShifts.Nonempty := ⟨0, h0_mem⟩
  let J : Finset ℤ := Finset.Icc (I.min' hI + A) (I.max' hI + B)
  have hsubJ : ∀ d ∈ validShifts, ∀ x ∈ I, x + d ∈ J := by
    intro d hd x hxI
    dsimp [validShifts] at hd
    have hd_bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hx_min : I.min' hI ≤ x := Finset.min'_le I x hxI
    have hx_max : x ≤ I.max' hI := Finset.le_max' I x hxI
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨δ, hδ0, hJ⟩ := hrec J
  rcases lt_trichotomy δ 0 with hδ_neg | rfl | hδ_pos
  · let dStar : ℤ := validShifts.min' hvalid_ne
    have hdStar_mem : dStar ∈ validShifts := Finset.min'_mem validShifts hvalid_ne
    have hdStar_copy : ∀ x ∈ I, θ (x + dStar) = θ x := by
      dsimp [validShifts] at hdStar_mem
      exact (Finset.mem_filter.mp hdStar_mem).2
    have hshift_mem : dStar + δ ∈ validShifts := by
      refine hmem_valid (dStar + δ) fun x hxI ↦ ?_
      have h1 : θ (x + dStar + δ) = θ (x + dStar) :=
        (hJ (x + dStar) (hsubJ dStar hdStar_mem x hxI)).symm
      have hidx : x + (dStar + δ) = x + dStar + δ := by ring
      rw [hidx, h1, hdStar_copy x hxI]
    have hle := Finset.min'_le validShifts (dStar + δ) hshift_mem
    omega
  · exact hδ0 rfl
  · let dStar : ℤ := validShifts.max' hvalid_ne
    have hdStar_mem : dStar ∈ validShifts := Finset.max'_mem validShifts hvalid_ne
    have hdStar_copy : ∀ x ∈ I, θ (x + dStar) = θ x := by
      dsimp [validShifts] at hdStar_mem
      exact (Finset.mem_filter.mp hdStar_mem).2
    have hshift_mem : dStar + δ ∈ validShifts := by
      refine hmem_valid (dStar + δ) fun x hxI ↦ ?_
      have h1 : θ (x + dStar + δ) = θ (x + dStar) :=
        (hJ (x + dStar) (hsubJ dStar hdStar_mem x hxI)).symm
      have hidx : x + (dStar + δ) = x + dStar + δ := by ring
      rw [hidx, h1, hdStar_copy x hxI]
    have hle := Finset.le_max' validShifts (dStar + δ) hshift_mem
    omega

private lemma exists_m_disjoint_copies {α : Type*} {θ : ℤ → α} (hrec : IsSpatiallyRecurrent θ)
    (E : Finset ℤ) (m : ℕ) :
    ∃ sh : Fin m → ℤ,
      (∀ (i : Fin m) (x : ℤ), x ∈ E → θ (x + sh i) = θ x) ∧
      Pairwise (fun i j : Fin m ↦
        Disjoint (E.map (addRightEmbedding (sh i))) (E.map (addRightEmbedding (sh j)))) := by
  induction m with
  | zero =>
    exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨sh₀, hcopy₀, hdisj₀⟩ := ih
    let F : Finset ℤ := Finset.univ.biUnion fun i : Fin m ↦ E.map (addRightEmbedding (sh₀ i))
    obtain ⟨d, hd_copy, hd_disj⟩ := exists_disjoint_copy hrec E F
    let sh : Fin (m + 1) → ℤ := Fin.snoc sh₀ d
    refine ⟨sh, ?_, ?_⟩
    · intro i x hxE
      refine Fin.lastCases ?_ ?_ i
      · simp only [sh, Fin.snoc_last]
        exact hd_copy x hxE
      · intro j
        simp only [sh, Fin.snoc_castSucc]
        exact hcopy₀ j x hxE
    · intro i j hij
      revert j hij
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_
        · intro hij
          exact absurd rfl hij
        · intro j' _
          simp only [sh, Fin.snoc_last, Fin.snoc_castSucc]
          exact hd_disj.mono_right
            (Finset.subset_biUnion_of_mem (fun k : Fin m ↦ E.map (addRightEmbedding (sh₀ k)))
              (Finset.mem_univ j'))
      · intro i'
        refine Fin.lastCases ?_ ?_
        · intro _
          simp only [sh, Fin.snoc_last, Fin.snoc_castSucc]
          exact (hd_disj.mono_right
            (Finset.subset_biUnion_of_mem (fun k : Fin m ↦ E.map (addRightEmbedding (sh₀ k)))
              (Finset.mem_univ i'))).symm
        · intro j' hij'
          have hne : i' ≠ j' := fun h ↦ hij' (congrArg Fin.castSucc h)
          simp only [sh, Fin.snoc_castSucc]
          exact hdisj₀ hne

private lemma map_Icc_addRight (u v d : ℤ) :
    (Finset.Icc u v).map (addRightEmbedding d) = Finset.Icc (u + d) (v + d) := by
  ext z
  simp only [Finset.mem_map, Finset.mem_Icc, addRightEmbedding_apply]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨z - d, ⟨by omega, by omega⟩, by omega⟩

private lemma localTransitionOn_shift {S : Type*} (θ : ℤ → GradedLocalRule S)
    {I E I' E' : Finset ℤ} (hIE : domainNeighborhood θ I ⊆ E) (s₀ : S) (d : ℤ)
    (hcopy : ∀ z ∈ E, θ (z + d) = θ z)
    (hId : ∀ x ∈ I, x + d ∈ I')
    (hEd : ∀ y ∈ E, y + d ∈ E')
    (q' : E' → S) (x : I) :
    localTransitionOn θ I' E' s₀ q' ⟨x.1 + d, hId x.1 x.2⟩ =
      localTransitionOn θ I E s₀ (fun y : E ↦ q' ⟨y.1 + d, hEd y.1 y.2⟩) x := by
  have hxE : x.1 ∈ E := hIE (subset_domainNeighborhood θ I x.2)
  simp only [localTransitionOn, globalTransition_apply]
  rw [hcopy x.1 hxE]
  congr 1
  funext k
  simp only [Dynamics.twoSidedWindow_apply]
  have hy_mem : x.1 - ((θ x.1).radius : ℤ) + (k.1 : ℤ) ∈ E := by
    apply hIE
    refine (mem_domainNeighborhood_iff θ I _).2 ⟨x.1, x.2, ?_⟩
    rw [mem_cellNeighborhood_iff]
    omega
  have hy_shift : x.1 + d - ((θ x.1).radius : ℤ) + (k.1 : ℤ) =
      (x.1 - ((θ x.1).radius : ℤ) + (k.1 : ℤ)) + d := by ring
  rw [hy_shift, dite_eq_left (hEd _ hy_mem), dite_eq_left hy_mem]

/-- Every surjective 1D NUCA over a finite alphabet with a spatially recurrent rule distribution
taking values in a finite rule set `ℛ` is balanced. -/
theorem balanced_of_recurrent_of_surjective {S : Type*} [Fintype S] (ℛ : RuleSet S)
    (θ : ℤ → GradedLocalRule S) (hθ : ∀ x : ℤ, θ x ∈ ℛ)
    (hrec : IsSpatiallyRecurrent θ) (hsurj : Function.Surjective (globalTransition θ)) :
    IsBalanced θ := by
  classical
  rcases isEmpty_or_nonempty S with hEmpty | hNonempty
  · intro D p
    rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact balanced_empty θ p
    · exact False.elim (hEmpty.false (p ⟨x₀, hx₀⟩))
  obtain ⟨s₀⟩ := hNonempty
  let r : ℕ := maxRadius ℛ
  have hr_bound : ∀ x : ℤ, (θ x).radius ≤ r := fun x ↦ radius_le_maxRadius (hθ x)
  refine isBalanced_of_intervals θ s₀ hr_bound fun a b hab p₀ ↦ ?_
  let s : ℕ := Fintype.card S
  have hs_pos : 0 < s := Fintype.card_pos_iff.mpr ⟨s₀⟩
  let I : Finset ℤ := Finset.Icc a b
  let E : Finset ℤ := Finset.Icc (a - (r : ℤ)) (b + (r : ℤ))
  have hIE : domainNeighborhood θ I ⊆ E := domainNeighborhood_Icc_subset θ hr_bound a b
  have hIE_base : I ⊆ E := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx ⊢
    omega
  have hcardI : I.card = (b - a).toNat + 1 := card_Icc_eq a b hab
  have hcardE : E.card = I.card + 2 * r := by
    rw [card_Icc_eq (a - (r : ℤ)) (b + (r : ℤ)) (by omega), hcardI]
    omega
  let n : ℕ := E.card
  let count : (I → S) → ℕ := fun p ↦
    Nat.card {q : E → S // localTransitionOn θ I E s₀ q = p}
  have hsum_count : ∑ p : I → S, count p = s ^ n := by
    have hfib := Nat.card_congr (Equiv.sigmaFiberEquiv (localTransitionOn θ I E s₀))
    rw [Nat.card_sigma] at hfib
    change ∑ p : I → S, count p = Nat.card (E → S) at hfib
    rw [hfib, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]
  by_contra hne
  have hex_lt : ∃ p : I → S, count p < s ^ (2 * r) := by
    by_contra! hall_ge
    have hgt : s ^ (2 * r) < count p₀ := lt_of_le_of_ne (hall_ge p₀) (Ne.symm hne)
    have hsum_lt : ∑ p : I → S, s ^ (2 * r) < ∑ p : I → S, count p :=
      Finset.sum_lt_sum (fun p _ ↦ hall_ge p) ⟨p₀, Finset.mem_univ p₀, hgt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      smul_eq_mul, ← pow_add, ← hcardE, hsum_count] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨p, hp_lt⟩ := hex_lt
  let t : ℕ := count p
  have ht_le : t ≤ s ^ (2 * r) - 1 := Nat.le_sub_one_of_lt hp_lt
  obtain ⟨M, hM⟩ := ineq2_nat (n := n) (r := r) hs_pos
  let m : ℕ := max M 1
  have hm_ge : M ≤ m := le_max_left M 1
  have hm_pos : 0 < m := by omega
  obtain ⟨sh, hsh_copy, hsh_disj⟩ := exists_m_disjoint_copies hrec E m
  let I_i : Fin m → Finset ℤ := fun i ↦ I.map (addRightEmbedding (sh i))
  let E_i : Fin m → Finset ℤ := fun i ↦ E.map (addRightEmbedding (sh i))
  have hE_i_eq : ∀ i : Fin m, E_i i = Finset.Icc (a + sh i - (r : ℤ)) (b + sh i + (r : ℤ)) := by
    intro i
    dsimp [E_i, E]
    rw [map_Icc_addRight]
    congr 1 <;> ring
  have hI_i_eq : ∀ i : Fin m, I_i i = Finset.Icc (a + sh i) (b + sh i) := fun i ↦
    map_Icc_addRight a b (sh i)
  have hI_i_sub_E_i : ∀ i : Fin m, I_i i ⊆ E_i i := fun i ↦
    Finset.map_subset_map.mpr hIE_base
  have hI_i_disj : Pairwise (fun i j : Fin m ↦ Disjoint (I_i i) (I_i j)) :=
    fun i j hij ↦ (hsh_disj hij).mono (hI_i_sub_E_i i) (hI_i_sub_E_i j)
  let a' : ℤ := min a (Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun i : Fin m ↦ a + sh i)
  let b' : ℤ := max b (Finset.univ.sup' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ fun i : Fin m ↦ b + sh i)
  have ha'b' : a' ≤ b' := by
    have ha'_le : a' ≤ a := min_le_left _ _
    have hb_le : b ≤ b' := le_max_left _ _
    omega
  let D' : Finset ℤ := Finset.Icc a' b'
  let E' : Finset ℤ := Finset.Icc (a' - (r : ℤ)) (b' + (r : ℤ))
  have ha' : ∀ i : Fin m, a' ≤ a + sh i := fun i ↦
    le_trans (min_le_right _ _) (Finset.inf'_le (fun j : Fin m ↦ a + sh j) (Finset.mem_univ i))
  have hb' : ∀ i : Fin m, b + sh i ≤ b' := fun i ↦
    le_trans (Finset.le_sup' (fun j : Fin m ↦ b + sh j) (Finset.mem_univ i)) (le_max_right _ _)
  have hI_i_sub_D' : ∀ i : Fin m, I_i i ⊆ D' := fun i z hz ↦ by
    rw [hI_i_eq, Finset.mem_Icc] at hz
    exact Finset.mem_Icc.mpr ⟨le_trans (ha' i) hz.1, le_trans hz.2 (hb' i)⟩
  have hE_i_sub_E' : ∀ i : Fin m, E_i i ⊆ E' := fun i z hz ↦ by
    rw [hE_i_eq, Finset.mem_Icc] at hz
    exact Finset.mem_Icc.mpr ⟨by have := ha' i; omega, by have := hb' i; omega⟩
  have hDE' : domainNeighborhood θ D' ⊆ E' := domainNeighborhood_Icc_subset θ hr_bound a' b'
  let U_I : Finset ℤ := Finset.univ.biUnion I_i
  let U_E : Finset ℤ := Finset.univ.biUnion E_i
  have hUI_sub : U_I ⊆ D' := Finset.biUnion_subset.mpr fun i _ ↦ hI_i_sub_D' i
  have hUE_sub : U_E ⊆ E' := Finset.biUnion_subset.mpr fun i _ ↦ hE_i_sub_E' i
  have hUI_card : U_I.card = m * I.card := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hI_i_disj hij)]
    simp [I_i]
  have hUE_card : U_E.card = n * m := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hsh_disj hij)]
    simp [n, Nat.mul_comm]
  let k : ℕ := E'.card
  have hcardD' : D'.card = (b' - a').toNat + 1 := card_Icc_eq a' b' ha'b'
  have hk_eq : k = D'.card + 2 * r := by
    dsimp [k, E']
    rw [card_Icc_eq (a' - (r : ℤ)) (b' + (r : ℤ)) (by omega), hcardD']
    omega
  have hk_sub_2r : k - 2 * r = D'.card := by omega
  have h2r_le_k : 2 * r ≤ k := by omega
  have hnm_le_k : n * m ≤ k := by
    rw [← hUE_card]
    exact Finset.card_le_card hUE_sub
  have hm_n2r_le : m * (n - 2 * r) ≤ k - 2 * r := by
    have hn2r : n - 2 * r = I.card := by omega
    rw [hk_sub_2r, hn2r, ← hUI_card]
    exact Finset.card_le_card hUI_sub
  have hsub_I : ∀ {z : ℤ} {i : Fin m}, z ∈ I_i i → z - sh i ∈ I := by
    intro z i hz
    obtain ⟨x, hxI, hxz⟩ := Finset.mem_map.mp hz
    simp only [addRightEmbedding_apply] at hxz
    rwa [← hxz, add_sub_cancel_right]
  have hsub_E : ∀ {z : ℤ} {i : Fin m}, z ∈ E_i i → z - sh i ∈ E := by
    intro z i hz
    obtain ⟨y, hyE, hyz⟩ := Finset.mem_map.mp hz
    simp only [addRightEmbedding_apply] at hyz
    rwa [← hyz, add_sub_cancel_right]
  let ℬ : Set (D' → S) :=
    {p' : D' → S |
      ∀ (i : Fin m) (x : I),
        p' ⟨x.1 + sh i, hI_i_sub_D' i (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩ = p x}
  have hcardB : Nat.card ℬ = s ^ (k - 2 * r - m * (n - 2 * r)) := by
    let eB : ℬ ≃ ((D' \ U_I : Finset ℤ) → S) :=
      { toFun := fun p' w ↦ p'.1 ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩
        invFun := fun r' ↦
          ⟨fun z : D' ↦
            if hz : ∃ i : Fin m, z.1 ∈ I_i i then
              p ⟨z.1 - sh (Classical.choose hz), hsub_I (Classical.choose_spec hz)⟩
            else
              r' ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, fun hzU ↦
                let ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hzU; hz ⟨i, hzi⟩⟩⟩,
           fun i x ↦ by
             have hmem_i : x.1 + sh i ∈ I_i i := Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩
             have hex : ∃ j : Fin m, x.1 + sh i ∈ I_i j := ⟨i, hmem_i⟩
             dsimp only
             rw [dite_eq_left hex]
             have hij : Classical.choose hex = i := by
               by_contra hne_ij
               exact Finset.disjoint_left.mp (hI_i_disj hne_ij)
                 (Classical.choose_spec hex) hmem_i
             congr 1; ext; dsimp; rw [hij]; ring⟩
        left_inv := fun p' ↦ by
          ext z; dsimp
          by_cases hz : ∃ i : Fin m, z.1 ∈ I_i i
          · rw [dite_eq_left hz]
            let i := Classical.choose hz
            obtain ⟨x, hxI, hxz⟩ := Finset.mem_map.mp (Classical.choose_spec hz)
            simp only [addRightEmbedding_apply] at hxz
            have hz_sub : z.1 - sh i = x := by rw [← hxz]; ring
            have hsub_eq : (⟨z.1 - sh i, hsub_I (Classical.choose_spec hz)⟩ : I) = ⟨x, hxI⟩ :=
              Subtype.ext hz_sub
            have hz_eq :
                (⟨x + sh i, hI_i_sub_D' i (Finset.mem_map.mpr ⟨x, hxI, rfl⟩)⟩ : D') = z :=
              Subtype.ext hxz
            rw [hsub_eq, ← p'.2 i ⟨x, hxI⟩, hz_eq]
          · exact dite_eq_right hz
        right_inv := fun r' ↦ by
          funext w
          have hnex : ¬ ∃ i : Fin m, w.1 ∈ I_i i := fun ⟨i, hi⟩ ↦
            (Finset.mem_sdiff.mp w.2).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
          exact dite_eq_right hnex }
    have hn2r : n - 2 * r = I.card := by omega
    rw [Nat.card_congr eB, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_coe, Finset.card_sdiff, Finset.inter_eq_left.mpr hUI_sub, hUI_card, hk_sub_2r,
      hn2r]
  let 𝒜 : Set (E' → S) := {q' : E' → S | localTransitionOn θ D' E' s₀ q' ∈ ℬ}
  have hmemA_iff : ∀ q' : E' → S,
      q' ∈ 𝒜 ↔
        ∀ i : Fin m,
          localTransitionOn θ I E s₀
            (fun y : E ↦
              q' ⟨y.1 + sh i, hE_i_sub_E' i (Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩)⟩) = p := by
    intro q'
    constructor
    · intro h i
      funext x
      have hshift := localTransitionOn_shift θ hIE s₀ (sh i) (hsh_copy i)
        (fun z hz ↦ hI_i_sub_D' i (Finset.mem_map.mpr ⟨z, hz, rfl⟩))
        (fun y hy ↦ hE_i_sub_E' i (Finset.mem_map.mpr ⟨y, hy, rfl⟩)) q' x
      rw [← hshift]
      exact h i x
    · intro h i x
      have hshift := localTransitionOn_shift θ hIE s₀ (sh i) (hsh_copy i)
        (fun z hz ↦ hI_i_sub_D' i (Finset.mem_map.mpr ⟨z, hz, rfl⟩))
        (fun y hy ↦ hE_i_sub_E' i (Finset.mem_map.mpr ⟨y, hy, rfl⟩)) q' x
      rw [hshift]
      exact congrFun (h i) x
  have hchoose_E : ∀ (y : E) (i : Fin m) (hex : ∃ j : Fin m, y.1 + sh i ∈ E_i j),
      Classical.choose hex = i := by
    intro y i hex
    by_contra hne_ij
    exact Finset.disjoint_left.mp (hsh_disj hne_ij) (Classical.choose_spec hex)
      (Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩)
  have hcardA : Nat.card 𝒜 = t ^ m * s ^ (k - n * m) := by
    let eA : 𝒜 ≃
        (Fin m → {q : E → S // localTransitionOn θ I E s₀ q = p}) ×
          ((E' \ U_E : Finset ℤ) → S) :=
      { toFun := fun q' ↦
          (fun i ↦
            ⟨fun y : E ↦ q'.1 ⟨y.1 + sh i, hE_i_sub_E' i (Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩)⟩,
             (hmemA_iff q'.1).mp q'.2 i⟩,
           fun w ↦ q'.1 ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩)
        invFun := fun pair ↦
          ⟨fun z : E' ↦
            if hz : ∃ i : Fin m, z.1 ∈ E_i i then
              (pair.1 (Classical.choose hz)).1
                ⟨z.1 - sh (Classical.choose hz), hsub_E (Classical.choose_spec hz)⟩
            else
              pair.2 ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, fun hzU ↦
                let ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hzU; hz ⟨i, hzi⟩⟩⟩,
           by
             rw [hmemA_iff]
             intro i
             have hpair : ∀ (y : E) (j : Fin m) (hj : y.1 + sh i - sh j ∈ E), j = i →
                 (pair.1 j).1 ⟨y.1 + sh i - sh j, hj⟩ = (pair.1 i).1 y := by
               rintro y j hj rfl
               exact congrArg (pair.1 j).1 (Subtype.ext (by dsimp; ring))
             have hblock :
                 (fun y : E ↦
                   (if hz : ∃ j : Fin m, y.1 + sh i ∈ E_i j then
                     (pair.1 (Classical.choose hz)).1
                       ⟨y.1 + sh i - sh (Classical.choose hz), hsub_E (Classical.choose_spec hz)⟩
                   else
                     pair.2 ⟨y.1 + sh i, Finset.mem_sdiff.mpr
                       ⟨hE_i_sub_E' i (Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩), fun hzU ↦
                         let ⟨j, _, hzj⟩ := Finset.mem_biUnion.mp hzU; hz ⟨j, hzj⟩⟩⟩)) =
                 (pair.1 i).1 := by
               funext y
               have hex : ∃ j : Fin m, y.1 + sh i ∈ E_i j :=
                 ⟨i, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
               rw [dite_eq_left hex]
               exact hpair y (Classical.choose hex) _ (hchoose_E y i hex)
             rw [hblock]
             exact (pair.1 i).2⟩
        left_inv := fun q' ↦ by
          ext z; dsimp
          by_cases hz : ∃ i : Fin m, z.1 ∈ E_i i
          · rw [dite_eq_left hz]
            exact congrArg q'.1 (Subtype.ext (by dsimp; ring))
          · exact dite_eq_right hz
        right_inv := fun pair ↦ by
          ext i y
          · have hex : ∃ j : Fin m, y.1 + sh i ∈ E_i j :=
              ⟨i, Finset.mem_map.mpr ⟨y.1, y.2, rfl⟩⟩
            dsimp
            rw [dite_eq_left hex]
            have hpair : ∀ (j : Fin m) (hj : y.1 + sh i - sh j ∈ E), j = i →
                (pair.1 j).1 ⟨y.1 + sh i - sh j, hj⟩ = (pair.1 i).1 y := by
              rintro j hj rfl
              exact congrArg (pair.1 j).1 (Subtype.ext (by dsimp; ring))
            exact hpair (Classical.choose hex) _ (hchoose_E y i hex)
          · have hnex : ¬ ∃ j : Fin m, i.1 ∈ E_i j := fun ⟨j, hj⟩ ↦
              (Finset.mem_sdiff.mp i.2).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
            exact dite_eq_right hnex }
    have hcard_left :
        Nat.card (Fin m → {q : E → S // localTransitionOn θ I E s₀ q = p}) = t ^ m := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
        ← Nat.card_eq_fintype_card]
    have hcard_right : Nat.card ((E' \ U_E : Finset ℤ) → S) = s ^ (k - n * m) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hUE_sub, hUE_card]
    rw [Nat.card_congr eA, Nat.card_prod, hcard_left, hcard_right]
  have hlt_AB : Nat.card 𝒜 < Nat.card ℬ := by
    have hmul_eq : Nat.card ℬ * s ^ (m * (n - 2 * r)) = s ^ (k - 2 * r) := by
      rw [hcardB, ← pow_add, Nat.sub_add_cancel hm_n2r_le]
    have h1 : (1 : ℕ) ≤ s ^ (2 * r) := Nat.one_le_pow (2 * r) s hs_pos
    have h2 : (1 : ℕ) ≤ s ^ (n - 2 * r) := Nat.one_le_pow (n - 2 * r) s hs_pos
    have hpow_step : ((s ^ (2 * r) - 1) * s ^ (n - 2 * r)) ^ m ≤ (s ^ n - 1) ^ m := by
      refine Nat.pow_le_pow_left ?_ m
      rw [Nat.sub_mul, one_mul, ← pow_add, show 2 * r + (n - 2 * r) = n by omega]
      exact Nat.sub_le_sub_left h2 (s ^ n)
    have hlt_mul : Nat.card 𝒜 * s ^ (m * (n - 2 * r)) < Nat.card ℬ * s ^ (m * (n - 2 * r)) := by
      rw [hcardA, hmul_eq]
      calc t ^ m * s ^ (k - n * m) * s ^ (m * (n - 2 * r))
          ≤ (s ^ (2 * r) - 1) ^ m * s ^ (k - n * m) * s ^ (m * (n - 2 * r)) := by
            gcongr
        _ = ((s ^ (2 * r) - 1) * s ^ (n - 2 * r)) ^ m * s ^ (k - n * m) := by
            rw [mul_pow, pow_mul]
            ring
        _ ≤ (s ^ n - 1) ^ m * s ^ (k - n * m) := by
            gcongr
        _ < s ^ (k - 2 * r) := hM m hm_ge k hnm_le_k h2r_le_k
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hlift : ∀ p' : ℬ, ∃ q' : 𝒜, localTransitionOn θ D' E' s₀ q'.1 = p'.1 := by
    intro p'
    let c : ℤ → S := fun z ↦ if hz : z ∈ D' then p'.1 ⟨z, hz⟩ else s₀
    obtain ⟨e, he⟩ := hsurj c
    let q' : E' → S := fun y ↦ e y.1
    have htrans_q' : localTransitionOn θ D' E' s₀ q' = p'.1 := by
      rw [localTransitionOn_restrict θ hDE' s₀ e]
      funext x
      have hx := congrFun he x.1
      dsimp [q'] at hx ⊢
      rw [hx]
      exact dite_eq_left x.2
    refine ⟨⟨q', ?_⟩, htrans_q'⟩
    change localTransitionOn θ D' E' s₀ q' ∈ ℬ
    rw [htrans_q']
    exact p'.2
  let lift : ℬ → 𝒜 := fun p' ↦ Classical.choose (hlift p')
  have hlift_inj : Function.Injective lift := by
    intro p₁ p₂ heq
    apply Subtype.ext
    rw [← Classical.choose_spec (hlift p₁), ← Classical.choose_spec (hlift p₂),
      congrArg Subtype.val heq]
  have hle_BA : Nat.card ℬ ≤ Nat.card 𝒜 :=
    Nat.card_le_card_of_injective lift hlift_inj
  exact not_lt_of_ge hle_BA hlt_AB

end RecurrentSurjectiveBalanced

/-! ### Theorem 4: Bijective NUCA are balanced -/

section BijectiveBalanced

private def transOnOutside {S : Type*} (θ : ℤ → GradedLocalRule S)
    (E NE : Finset ℤ) (s₀ : S) (q' : ((E : Set ℤ)ᶜ : Set ℤ) → S)
    (y : ((NE : Set ℤ)ᶜ : Set ℤ)) : S :=
  globalTransition θ (fun z ↦ if hz : z ∈ (E : Set ℤ)ᶜ then q' ⟨z, hz⟩ else s₀) y.1

private lemma transOnOutside_restrict {S : Type*} (θ : ℤ → GradedLocalRule S)
    (E NE : Finset ℤ) (houtside : ∀ y : ℤ, y ∉ NE → ∀ z ∈ cellNeighborhood θ y, z ∉ E)
    (s₀ : S) (c : ℤ → S) :
    transOnOutside θ E NE s₀ (fun z : ((E : Set ℤ)ᶜ : Set ℤ) ↦ c z.1) =
      fun y : ((NE : Set ℤ)ᶜ : Set ℤ) ↦ globalTransition θ c y.1 := by
  funext y
  simp only [transOnOutside]
  apply globalTransition_apply_congr
  intro z hz
  have hzE' : z ∈ (E : Set ℤ)ᶜ := houtside y.1 y.2 z hz
  exact dite_eq_left hzE'

/-- Every bijective 1D NUCA over a finite alphabet and finite rule set is balanced. -/
theorem bij_bal {S : Type*} [Fintype S] (ℛ : RuleSet S)
    (θ : ℤ → GradedLocalRule S) (hθ : ∀ x : ℤ, θ x ∈ ℛ)
    (hbij : Function.Bijective (globalTransition θ)) : IsBalanced θ := by
  rcases isEmpty_or_nonempty S with hEmpty | hNonempty
  · intro D p
    rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact balanced_empty θ p
    · exact False.elim (hEmpty.false (p ⟨x₀, hx₀⟩))
  obtain ⟨s₀⟩ := hNonempty
  intro D p
  let r : ℕ := maxRadius ℛ
  let E : Finset ℤ := domainNeighborhood θ D
  let NE : Finset ℤ := E.biUnion (fun z ↦ Finset.Icc (z - (r : ℤ)) (z + (r : ℤ)))
  let C : Finset ℤ := NE \ D
  let D' : Set ℤ := (NE : Set ℤ)ᶜ
  let E' : Set ℤ := (E : Set ℤ)ᶜ
  let p' : D' → S := fun _ ↦ s₀
  let 𝒜 : (D → S) → Set (E → S) := fun u ↦ {q : E → S | localTransition θ D q = u}
  let ℬ : Set (E' → S) := {q' : E' → S | transOnOutside θ E NE s₀ q' = p'}
  let 𝒞 : (D → S) → Set (ℤ → S) := fun u ↦
    {c : ℤ → S | (∀ x : D, c x.1 = u x) ∧ (∀ y : D', c y.1 = p' y)}
  let 𝒞' : (D → S) → Set (ℤ → S) := fun u ↦ (globalTransition θ) ⁻¹' (𝒞 u)
  have hDE : D ⊆ E := subset_domainNeighborhood θ D
  have hENE : E ⊆ NE := fun z hz ↦
    Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hDNE : D ⊆ NE := hDE.trans hENE
  have houtside : ∀ y : ℤ, y ∉ NE → ∀ z ∈ cellNeighborhood θ y, z ∉ E := by
    intro y hy z hz hzE
    apply hy
    rw [mem_cellNeighborhood_iff] at hz
    have hrad : ((θ y).radius : ℤ) ≤ (r : ℤ) :=
      Nat.cast_le.mpr (radius_le_maxRadius (hθ y))
    exact Finset.mem_biUnion.mpr ⟨z, hzE, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hcard_C : ∀ u : D → S, Nat.card (𝒞 u) = Fintype.card S ^ C.card := by
    intro u
    let eC : 𝒞 u ≃ (C → S) :=
      { toFun := fun c w ↦ c.1 w.1
        invFun := fun r ↦
          ⟨fun z : ℤ ↦
            if hzD : z ∈ D then u ⟨z, hzD⟩
            else if hzNE : z ∈ NE then r ⟨z, Finset.mem_sdiff.mpr ⟨hzNE, hzD⟩⟩
            else p' ⟨z, hzNE⟩,
           ⟨fun x ↦ dite_eq_left x.2,
            fun y ↦ by
              have hyD : y.1 ∉ D := fun hyD ↦ y.2 (hDNE hyD)
              have hyNE : y.1 ∉ NE := y.2
              dsimp only
              rw [dite_eq_right hyD, dite_eq_right hyNE]⟩⟩
        left_inv := fun c ↦ by
          ext z
          dsimp
          by_cases hzD : z ∈ D
          · rw [dite_eq_left hzD]
            exact (c.2.1 ⟨z, hzD⟩).symm
          · rw [dite_eq_right hzD]
            by_cases hzNE : z ∈ NE
            · exact dite_eq_left hzNE
            · rw [dite_eq_right hzNE]
              exact (c.2.2 ⟨z, hzNE⟩).symm
        right_inv := fun r ↦ by
          funext w
          have hwNE : w.1 ∈ NE := (Finset.mem_sdiff.mp w.2).1
          have hwD : w.1 ∉ D := (Finset.mem_sdiff.mp w.2).2
          dsimp
          rw [dite_eq_right hwD, dite_eq_left hwNE] }
    rw [Nat.card_congr eC, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]
  have hcard_C' : ∀ u : D → S, Nat.card (𝒞' u) = Nat.card (𝒜 u) * Nat.card ℬ := by
    intro u
    let eC' : 𝒞' u ≃ 𝒜 u × ℬ :=
      { toFun := fun c' ↦
          (⟨fun z : E ↦ c'.1 z.1, by
            change localTransition θ D (fun z : E ↦ c'.1 z.1) = u
            rw [localTransition_restrict θ D c'.1]
            funext x
            exact c'.2.1 x⟩,
           ⟨fun z : E' ↦ c'.1 z.1, by
            change transOnOutside θ E NE s₀ (fun z : E' ↦ c'.1 z.1) = p'
            rw [transOnOutside_restrict θ E NE houtside s₀ c'.1]
            funext y
            exact c'.2.2 y⟩)
        invFun := fun pair ↦
          ⟨fun z : ℤ ↦ if hz : z ∈ E then pair.1.1 ⟨z, hz⟩ else pair.2.1 ⟨z, hz⟩,
           ⟨fun x ↦ by
              have hres : (fun z : E ↦
                  (if hz : z.1 ∈ E then pair.1.1 ⟨z.1, hz⟩ else pair.2.1 ⟨z.1, hz⟩)) =
                  pair.1.1 := by
                funext z
                exact dite_eq_left z.2
              have h1 := localTransition_restrict θ D
                (fun z : ℤ ↦ if hz : z ∈ E then pair.1.1 ⟨z, hz⟩ else pair.2.1 ⟨z, hz⟩)
              rw [hres, pair.1.2] at h1
              exact (congrFun h1 x).symm,
            fun y ↦ by
              have hres : (fun z : E' ↦
                  (if hz : z.1 ∈ E then pair.1.1 ⟨z.1, hz⟩ else pair.2.1 ⟨z.1, hz⟩)) =
                  pair.2.1 := by
                funext z
                exact dite_eq_right z.2
              have h2 := transOnOutside_restrict θ E NE houtside s₀
                (fun z : ℤ ↦ if hz : z ∈ E then pair.1.1 ⟨z, hz⟩ else pair.2.1 ⟨z, hz⟩)
              rw [hres, pair.2.2] at h2
              exact (congrFun h2 y).symm⟩⟩
        left_inv := fun c' ↦ by
          ext z
          dsimp
          by_cases hz : z ∈ E
          · exact dite_eq_left hz
          · exact dite_eq_right hz
        right_inv := fun pair ↦ by
          ext z
          · exact dite_eq_left z.2
          · exact dite_eq_right z.2 }
    rw [Nat.card_congr eC', Nat.card_prod]
  let eH : (ℤ → S) ≃ (ℤ → S) := Equiv.ofBijective (globalTransition θ) hbij
  have hprod_eq : ∀ u : D → S, Nat.card (𝒜 u) * Nat.card ℬ = Fintype.card S ^ C.card := by
    intro u
    let ePre : 𝒞' u ≃ 𝒞 u :=
      { toFun := fun c' ↦ ⟨globalTransition θ c'.1, c'.2⟩
        invFun := fun c ↦ ⟨eH.symm c.1, by
          change globalTransition θ (eH.symm c.1) ∈ 𝒞 u
          have happ : globalTransition θ (eH.symm c.1) = eH (eH.symm c.1) := rfl
          rw [happ, eH.apply_symm_apply]
          exact c.2⟩
        left_inv := fun c' ↦ Subtype.ext (eH.symm_apply_apply c'.1)
        right_inv := fun c ↦ Subtype.ext (eH.apply_symm_apply c.1) }
    rw [← hcard_C' u, ← hcard_C u]
    exact Nat.card_congr ePre
  have hs_pos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨s₀⟩
  have hB_pos : 0 < Nat.card ℬ := by
    have h0 := hprod_eq p
    have hpos : 0 < Fintype.card S ^ C.card := pow_pos hs_pos _
    rw [← h0] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hconst_A : ∀ u : D → S, Nat.card (𝒜 u) = Nat.card (𝒜 p) := by
    intro u
    apply Nat.eq_of_mul_eq_mul_right hB_pos
    rw [hprod_eq u, hprod_eq p]
  have hsum_A : ∑ u : D → S, Nat.card (𝒜 u) = Fintype.card S ^ E.card := by
    have hfib := Nat.card_congr (Equiv.sigmaFiberEquiv (localTransition θ D))
    rw [Nat.card_sigma] at hfib
    change ∑ u : D → S, Nat.card (𝒜 u) = Nat.card (domainNeighborhood θ D → S) at hfib
    rw [hfib, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]
  simp_rw [hconst_A] at hsum_A
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
    smul_eq_mul] at hsum_A
  have hDE_card : D.card ≤ E.card := Finset.card_le_card hDE
  have hsplit_pow : Fintype.card S ^ E.card =
      Fintype.card S ^ D.card * Fintype.card S ^ (E.card - D.card) := by
    rw [← pow_add, Nat.add_sub_of_le hDE_card]
  rw [hsplit_pow] at hsum_A
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hs_pos _) hsum_A

end BijectiveBalanced

end Papers.arxiv_2507_06896
