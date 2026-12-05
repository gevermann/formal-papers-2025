module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, Eitan
   Yaakobi, "Function-Correcting Codes for b-Symbol Read Channels", arXiv:2503.12894 (v1),
   https://arxiv.org/abs/2503.12894. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12894.CyclicRuns

/-!
# Three-Symbol Sphere & Ball Enumeration (`arXiv:2503.12894v1`, Proposition 2.3)

This module formalizes Proposition 2.3 from Anamika Singh, Abhay Kumar Singh, and Eitan Yaakobi,
*"Function-Correcting Codes for $b$-Symbol Read Channels"* (`arXiv:2503.12894v1`), inside
`namespace Papers.«arxiv-2503.12894»`, giving closed-form expressions for the `3`-symbol sphere
and ball sizes over an arbitrary `q`-ary alphabet.

## Main declarations

* `prop_2_3_sphere`: closed-form enumeration of `(TauCeti.bSymbolSphere 3 x i).card` for
  `0 < i < k`.
* `prop_2_3_ball`: closed-form enumeration of `(TauCeti.bSymbolBall 3 x t).card` for `t < k`.
-/

public section

namespace Papers.arxiv_2503_12894

open Finset

section ThreeSymbolBall

/-- **Proposition 2.3 (Part 1, Sphere Volume for `b = 3`)**: For any `q`-ary alphabet `α`, any
vector `x : Fin k → α`, and `0 < i < k`, the size of the `3`-symbol sphere of radius `i` around
`x` is
`∑ j ∈ Finset.Icc 0 (k / 2), ∑ l ∈ (Finset.Icc ((i + j + 2) / 3) (i - 1)).filter`
`(fun l ↦ 2 ∣ i - l + j), threeSymbolRunCount k l ((i - l + j) / 2) j * (q - 1) ^ l`. -/
theorem prop_2_3_sphere {q k i : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = q) (x : Fin k → α) (hi0 : 0 < i) (hik : i < k) :
    (TauCeti.bSymbolSphere 3 x i).card =
      ∑ j ∈ Finset.Icc 0 (k / 2),
        ∑ l ∈ (Finset.Icc ((i + j + 2) / 3) (i - 1)).filter (fun l ↦ 2 ∣ i - l + j),
          threeSymbolRunCount k l ((i - l + j) / 2) j * (q - 1) ^ l := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hne_pos : NeZero k := ⟨hk0⟩
  let supp : (Fin k → α) → Finset (Fin k) := fun y ↦
    Finset.univ.filter fun p : Fin k ↦ x p ≠ y p
  have hdist_ind (y : Fin k → α) :
      TauCeti.bSymbolDist 3 x y = TauCeti.bSymbolDist 3 (indVec (supp y)) (fun _ ↦ false) := by
    rw [TauCeti.bSymbolDist_def, TauCeti.bSymbolDist_def, hammingDist, hammingDist]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    constructor
    · intro hne heq
      apply hne
      ext r
      have hr := congrFun heq r
      rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply] at hr ⊢
      simp only [indVec_apply, supp, Finset.mem_filter, Finset.mem_univ,
        true_and, decide_eq_false_iff_not, not_not] at hr
      exact hr
    · intro hne heq
      apply hne
      ext r
      have hr := congrFun heq r
      rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply] at hr
      rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply]
      simp only [indVec_apply, supp, Finset.mem_filter, Finset.mem_univ,
        true_and, decide_eq_false_iff_not, not_not]
      exact hr
  have hfiber_card (S : Finset (Fin k)) :
      ((Finset.univ : Finset (Fin k → α)).filter fun y ↦ supp y = S).card =
        (q - 1) ^ S.card := by
    let ψ : ((p : S) → {a : α // a ≠ x p.1}) → (Fin k → α) := fun f p ↦
      if hp : p ∈ S then (f ⟨p, hp⟩).1 else x p
    have hbij_f : ((Finset.univ : Finset (Fin k → α)).filter fun y ↦ supp y = S).card =
        (Finset.univ : Finset ((p : S) → {a : α // a ≠ x p.1})).card := by
      symm
      refine Finset.card_bij (fun f _ ↦ ψ f) ?_ ?_ ?_
      · intro f _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext p
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hp : p ∈ S
        · simp [ψ, hp, (f ⟨p, hp⟩).2.symm]
        · simp [ψ, hp]
      · intro f₁ _ f₂ _ h
        ext ⟨p, hp⟩
        have hp_eq := congrFun h p
        simp only [ψ, hp, ↓reduceDIte] at hp_eq
        exact hp_eq
      · intro y hy
        have hsupp : supp y = S := (Finset.mem_filter.mp hy).2
        let f : (p : S) → {a : α // a ≠ x p.1} := fun ⟨p, hp⟩ ↦
          ⟨y p, by
            have hp' : p ∈ supp y := hsupp ▸ hp
            exact ((Finset.mem_filter.mp hp').2).symm⟩
        refine ⟨f, Finset.mem_univ _, ?_⟩
        ext p
        by_cases hp : p ∈ S
        · simp [ψ, hp, f]
        · simp only [ψ, hp, ↓reduceDIte]
          have hp' : p ∉ supp y := hsupp ▸ hp
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp'
          exact hp'
    rw [hbij_f, Finset.card_univ, Fintype.card_pi]
    have hsub_card : ∀ p : S, Fintype.card {a : α // a ≠ x p.1} = q - 1 := fun p ↦ by
      rw [Fintype.card_of_subtype (Finset.univ.erase (x p.1)) (fun a ↦ by simp),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq]
    simp_rw [hsub_card, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  let validTriples : Finset (ℕ × ℕ) :=
    (Finset.Icc 0 (k / 2)).biUnion fun j ↦
      ((Finset.Icc ((i + j + 2) / 3) (i - 1)).filter (fun l ↦ 2 ∣ i - l + j)).image fun l ↦
        (j, l)
  have hclassify (S : Finset (Fin k)) :
      TauCeti.bSymbolDist 3 (indVec S) (fun _ ↦ false) = i ↔
        ∃ p ∈ validTriples, S ∈ runSubsets k p.2 ((i - p.2 + p.1) / 2) p.1 := by
    have hhamm : hammingDist (indVec S) (fun _ ↦ false) = S.card := by
      simp only [hammingDist, indVec_apply, ne_eq, decide_eq_false_iff_not, not_not]
      congr 1; ext p; simp
    constructor
    · intro hdist
      have hS_ne : indVec S ≠ fun _ ↦ false := by
        intro heq
        rw [heq, TauCeti.bSymbolDist_self] at hdist
        omega
      have hl_pos : 0 < S.card := by
        rw [← hhamm]; exact hammingDist_pos.mpr hS_ne
      have hl_lt_sub : S.card < k - 1 := by
        by_contra hge
        push Not at hge
        have hfull : TauCeti.bSymbolDist 3 (indVec S) (fun _ ↦ false) = k := by
          have huniv_eq : (Finset.univ.filter fun p : Fin k ↦
              TauCeti.bSymbolRead 3 k (indVec S) p ≠
                TauCeti.bSymbolRead 3 k (fun _ ↦ false) p) = Finset.univ := by
            refine Finset.eq_univ_iff_forall.mpr fun p ↦ ?_
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq0 ↦ ?_⟩
            have h0 := congrFun heq0 ⟨0, by omega⟩
            have h1 := congrFun heq0 ⟨1, by omega⟩
            rw [TauCeti.bSymbolRead_apply, TauCeti.bSymbolRead_apply, indVec_apply] at h0 h1
            simp only [pow_zero, Equiv.Perm.coe_one, id_eq, decide_eq_false_iff_not,
              pow_one] at h0 h1
            have hne_p : p ≠ TauCeti.cyclicShiftPerm k p := by
              intro hp_eq
              have hv := congrArg Fin.val hp_eq
              rw [TauCeti.cyclicShiftPerm_apply_val] at hv
              by_cases hpk : p.1 + 1 = k
              · rw [hpk, Nat.mod_self] at hv
                omega
              · have := p.2
                rw [Nat.mod_eq_of_lt (by omega : p.1 + 1 < k)] at hv
                omega
            have hsub2 : ({p, TauCeti.cyclicShiftPerm k p} : Finset (Fin k)) ⊆ Finset.univ \ S := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0⟩
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩
            have hcard2 : 2 ≤ (Finset.univ \ S).card := by
              calc 2 = ({p, TauCeti.cyclicShiftPerm k p} : Finset (Fin k)).card :=
                    (Finset.card_pair hne_p).symm
                _ ≤ (Finset.univ \ S).card := Finset.card_le_card hsub2
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
              Finset.card_univ, Fintype.card_fin] at hcard2
            omega
          rw [TauCeti.bSymbolDist_def, hammingDist, huniv_eq, Finset.card_univ, Fintype.card_fin]
        omega
      have hp22 := prop_2_2 (by omega : 1 ≤ 3) (by omega : 3 ≤ k)
        (indVec S) (fun _ ↦ false) (by omega)
      dsimp only at hp22
      rw [hhamm, hdist] at hp22
      let E := cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)
      let A := E.filter fun r ↦ 2 ≤ cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r
      let j := (E.filter fun r ↦ cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1).card
      have hsum_len : ∑ r ∈ E, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = k - S.card := by
        simpa [E, hhamm] using sum_cyclicZeroRunLengths_eq_card_sub_hammingDist hS_ne
      have hE_split : E.card = A.card + j := by
        have hpart : E = A ∪ (E.filter fun r ↦
            cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1) := by
          ext r
          simp only [A, Finset.mem_union, Finset.mem_filter]
          refine ⟨fun hr ↦ ?_, ?_⟩
          · have hpos := cyclicZeroRunLengths_pos hS_ne hr
            rcases eq_or_lt_of_le hpos with h1 | hgt
            · exact Or.inr ⟨hr, h1.symm⟩
            · exact Or.inl ⟨hr, hgt⟩
          · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
        have hdisj : Disjoint A (E.filter fun r ↦
            cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1) := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          have := (Finset.mem_filter.mp hr1).2
          have := (Finset.mem_filter.mp hr2).2
          omega
        rw [hpart, Finset.card_union_of_disjoint hdisj]
      have hrem_sum : ∑ r ∈ E \ A, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = j := by
        have hrem_eq : E \ A = E.filter fun r ↦
            cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1 := by
          ext r
          simp only [A, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
          refine ⟨fun ⟨hr, hlt⟩ ↦ ⟨hr, by
              have := cyclicZeroRunLengths_pos hS_ne hr; have := hlt hr; omega⟩,
            fun ⟨hr, h1⟩ ↦ ⟨hr, fun _ ↦ by omega⟩⟩
        rw [hrem_eq]
        calc ∑ r ∈ E.filter (fun r ↦ cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1),
              cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r
            = ∑ _r ∈ E.filter (fun r ↦ cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1), 1 :=
              Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp hr).2
          _ = j := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hi_eq : i = S.card + 2 * A.card + j := by
        have hp22' : i = S.card + 2 * A.card +
            ∑ r ∈ E \ A, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r := hp22
        rw [hrem_sum] at hp22'
        exact hp22'
      have hdiv2 : 2 ∣ i - S.card + j := ⟨E.card, by omega⟩
      have hL_eq : (i - S.card + j) / 2 = E.card := by omega
      have hA_pos : 1 ≤ A.card := by
        by_contra h0
        have hAz : A.card = 0 := by omega
        have hAz_eq : A = ∅ := Finset.card_eq_zero.mp hAz
        have hsum_eq : ∑ r ∈ E, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = j := by
          rw [← hrem_sum, hAz_eq, Finset.sdiff_empty]
        omega
      have hE_le_l : E.card ≤ S.card := by
        refine Finset.card_le_card_of_injOn (fun r ↦ TauCeti.cyclicShiftPerm k r)
          (fun r hr ↦ by
            have hne := ((mem_cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false) r).mp hr).2
            simp only [indVec_apply, ne_eq, decide_eq_false_iff_not, not_not] at hne
            exact hne)
          (fun _ _ _ _ h ↦ (TauCeti.cyclicShiftPerm k).injective h)
      have h2E_le : 2 * E.card ≤ k := by omega
      have hj_le : j ≤ k / 2 := by omega
      have hl_lo : (i + j + 2) / 3 ≤ S.card := by omega
      have hl_hi : S.card ≤ i - 1 := by omega
      refine ⟨(j, S.card), ?_, (mem_runSubsets S).mpr ⟨rfl, hL_eq.symm, rfl⟩⟩
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj_le⟩,
        Finset.mem_image.mpr ⟨S.card, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl_lo, hl_hi⟩,
          hdiv2⟩, rfl⟩⟩
    · rintro ⟨⟨j, l⟩, hp, hS_run⟩
      rcases Finset.mem_biUnion.mp hp with ⟨j', hj', hl_img⟩
      rcases Finset.mem_image.mp hl_img with ⟨l', hl'_filt, heq_pair⟩
      cases heq_pair
      rcases Finset.mem_filter.mp hl'_filt with ⟨hl'_icc, hdiv2⟩
      rcases (mem_runSubsets S).mp hS_run with ⟨hScard, hEcard, hcnt1⟩
      dsimp only at hScard hEcard hcnt1
      let E := cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)
      let A := E.filter fun r ↦ 2 ≤ cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r
      have hS_ne : indVec S ≠ fun _ ↦ false := by
        intro heq
        have h0 : S.card = 0 := by
          rw [← hhamm, heq, hammingDist_self]
        have := (Finset.mem_Icc.mp hl'_icc).1
        omega
      have hsum_len : ∑ r ∈ E, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = k - l := by
        simpa [E, hhamm, hScard] using sum_cyclicZeroRunLengths_eq_card_sub_hammingDist hS_ne
      have hE_split : E.card = A.card + j := by
        have hpart : E = A ∪ (E.filter fun r ↦
            cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1) := by
          ext r
          simp only [A, Finset.mem_union, Finset.mem_filter]
          refine ⟨fun hr ↦ ?_, ?_⟩
          · have hpos := cyclicZeroRunLengths_pos hS_ne hr
            rcases eq_or_lt_of_le hpos with h1 | hgt
            · exact Or.inr ⟨hr, h1.symm⟩
            · exact Or.inl ⟨hr, hgt⟩
          · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
        have hdisj : Disjoint A (E.filter fun r ↦
            cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1) := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          have := (Finset.mem_filter.mp hr1).2
          have := (Finset.mem_filter.mp hr2).2
          omega
        rw [hpart, Finset.card_union_of_disjoint hdisj, hcnt1]
      have hrem_sum : ∑ r ∈ E \ A, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = j := by
        have hrem_eq : E \ A = E.filter fun r ↦
            cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1 := by
          ext r
          simp only [A, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
          refine ⟨fun ⟨hr, hlt⟩ ↦ ⟨hr, by
              have := cyclicZeroRunLengths_pos hS_ne hr; have := hlt hr; omega⟩,
            fun ⟨hr, h1⟩ ↦ ⟨hr, fun _ ↦ by omega⟩⟩
        rw [hrem_eq]
        calc ∑ r ∈ E.filter (fun r ↦ cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1),
              cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r
            = ∑ _r ∈ E.filter (fun r ↦ cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1), 1 :=
              Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp hr).2
          _ = j := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcnt1]
      have hl_le : l ≤ i - 1 := (Finset.mem_Icc.mp hl'_icc).2
      have hl_ge : (i + j + 2) / 3 ≤ l := (Finset.mem_Icc.mp hl'_icc).1
      have hl_lt_sub : l < k - 1 := by omega
      have hk3 : 3 ≤ k := by omega
      have h2E : 2 * E.card = i - l + j := by
        have hEc : E.card = (i - l + j) / 2 := hEcard
        rw [hEc]
        exact Nat.mul_div_cancel' hdiv2
      have hp22 := prop_2_2 (b := 3) (by omega) hk3
        (indVec S) (fun _ ↦ false) (by rw [hhamm, hScard]; omega)
      dsimp only at hp22
      change TauCeti.bSymbolDist 3 (indVec S) (fun _ ↦ false) =
        hammingDist (indVec S) (fun _ ↦ false) + (3 - 1) * A.card +
          ∑ r ∈ E \ A, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r at hp22
      rw [hhamm, hScard, hrem_sum] at hp22
      omega
  have hvalid_disj : ∀ j₁ ∈ Finset.Icc 0 (k / 2), ∀ j₂ ∈ Finset.Icc 0 (k / 2), j₁ ≠ j₂ →
      Disjoint (((Finset.Icc ((i + j₁ + 2) / 3) (i - 1)).filter (fun l ↦ 2 ∣ i - l + j₁)).image
        fun l ↦ (j₁, l))
        (((Finset.Icc ((i + j₂ + 2) / 3) (i - 1)).filter (fun l ↦ 2 ∣ i - l + j₂)).image
          fun l ↦ (j₂, l)) := by
    intro j₁ _ j₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, -, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, -, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hruns_disj : ∀ p₁ ∈ validTriples, ∀ p₂ ∈ validTriples, p₁ ≠ p₂ →
      Disjoint (runSubsets k p₁.2 ((i - p₁.2 + p₁.1) / 2) p₁.1)
        (runSubsets k p₂.2 ((i - p₂.2 + p₂.1) / 2) p₂.1) := by
    intro p₁ _ p₂ _ hne
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    have h1 := (mem_runSubsets S).mp hS1
    have h2 := (mem_runSubsets S).mp hS2
    apply hne
    ext
    · exact h1.2.2.symm.trans h2.2.2
    · exact h1.1.symm.trans h2.1
  have hsphere_part : TauCeti.bSymbolSphere 3 x i =
      validTriples.biUnion fun p ↦
        (runSubsets k p.2 ((i - p.2 + p.1) / 2) p.1).biUnion fun S ↦
          (Finset.univ : Finset (Fin k → α)).filter fun y ↦ supp y = S := by
    ext y
    simp only [TauCeti.mem_bSymbolSphere, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, hdist_ind, hclassify]
    constructor
    · rintro ⟨p, hp, hS⟩
      exact ⟨p, hp, supp y, hS, rfl⟩
    · rintro ⟨p, hp, S, hS, rfl⟩
      exact ⟨p, hp, hS⟩
  rw [hsphere_part, Finset.card_biUnion]
  · calc ∑ p ∈ validTriples,
          ((runSubsets k p.2 ((i - p.2 + p.1) / 2) p.1).biUnion fun S ↦
            (Finset.univ : Finset (Fin k → α)).filter fun y ↦ supp y = S).card
        = ∑ p ∈ validTriples, ∑ S ∈ runSubsets k p.2 ((i - p.2 + p.1) / 2) p.1,
            ((Finset.univ : Finset (Fin k → α)).filter fun y ↦ supp y = S).card :=
          Finset.sum_congr rfl fun p _ ↦ Finset.card_biUnion fun S₁ _ S₂ _ hne ↦ by
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            exact hne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
      _ = ∑ p ∈ validTriples, ∑ S ∈ runSubsets k p.2 ((i - p.2 + p.1) / 2) p.1,
            (q - 1) ^ p.2 :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun S hS ↦ by
            rw [hfiber_card, ((mem_runSubsets S).mp hS).1]
      _ = ∑ p ∈ validTriples,
            (runSubsets k p.2 ((i - p.2 + p.1) / 2) p.1).card * (q - 1) ^ p.2 :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ p ∈ validTriples,
            threeSymbolRunCount k p.2 ((i - p.2 + p.1) / 2) p.1 * (q - 1) ^ p.2 :=
          Finset.sum_congr rfl fun p hp ↦ by
            rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hl_img⟩
            rcases Finset.mem_image.mp hl_img with ⟨l, hl_filt, rfl⟩
            rcases Finset.mem_filter.mp hl_filt with ⟨hl_icc, hdiv2⟩
            have hj_le := (Finset.mem_Icc.mp hj).2
            have hl_lo := (Finset.mem_Icc.mp hl_icc).1
            have hl_hi := (Finset.mem_Icc.mp hl_icc).2
            let L := (i - l + j) / 2
            have h2L : 2 * L = i - l + j := Nat.mul_div_cancel' hdiv2
            by_cases hvalid : 1 ≤ L ∧ L ≤ l ∧ j < L ∧ l + L < k
            · rcases hvalid with ⟨hL1, hLl, hjL, hkl⟩
              rw [card_subsets_with_runs hL1 hLl hjL hkl]
            · have hzero_rhs : threeSymbolRunCount k l L j = 0 := by
                rw [threeSymbolRunCount_def, ite_eq_left_iff.mpr]
                intro hneg
                exfalso
                apply hvalid
                refine ⟨by omega, ?_, by omega, by omega⟩
                have : 3 * l ≥ i + j := by omega
                omega
              have hzero_lhs : (runSubsets k l L j).card = 0 := by
                rw [Finset.card_eq_zero]
                refine Finset.eq_empty_of_forall_notMem fun S hS ↦ ?_
                rcases (mem_runSubsets S).mp hS with ⟨hScard, hEcard, hcnt1⟩
                have hS_ne : indVec S ≠ fun _ ↦ false := by
                  intro heq
                  have h0 : S.card = 0 := by
                    have hhamm : hammingDist (indVec S) (fun _ ↦ false) = S.card := by
                      simp only [hammingDist, indVec_apply, ne_eq, decide_eq_false_iff_not, not_not]
                      congr 1; ext q; simp
                    rw [← hhamm, heq, hammingDist_self]
                  omega
                let E := cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false)
                have hE_pos : 1 ≤ E.card := by
                  have hsum_len : ∑ r ∈ E, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r =
                      k - l := by
                    have hhamm : hammingDist (indVec S) (fun _ ↦ false) = S.card := by
                      simp only [hammingDist, indVec_apply, ne_eq, decide_eq_false_iff_not, not_not]
                      congr 1; ext q; simp
                    simpa [E, hhamm, hScard] using
                      sum_cyclicZeroRunLengths_eq_card_sub_hammingDist hS_ne
                  by_contra h0
                  have hEz : E = ∅ := Finset.card_eq_zero.mp (by omega)
                  rw [hEz, Finset.sum_empty] at hsum_len
                  omega
                have hE_le_l : E.card ≤ l := by
                  rw [← hScard]
                  refine Finset.card_le_card_of_injOn (fun r ↦ TauCeti.cyclicShiftPerm k r)
                    (fun r hr ↦ by
                      have hne :=
                        ((mem_cyclicZeroRunEndpoints (indVec S) (fun _ ↦ false) r).mp hr).2
                      simp only [indVec_apply, ne_eq, decide_eq_false_iff_not, not_not] at hne
                      exact hne)
                    (fun _ _ _ _ h ↦ (TauCeti.cyclicShiftPerm k).injective h)
                have hj_lt_E : j < E.card := by
                  have hsum_len : ∑ r ∈ E, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r =
                      k - l := by
                    have hhamm : hammingDist (indVec S) (fun _ ↦ false) = S.card := by
                      simp only [hammingDist, indVec_apply, ne_eq, decide_eq_false_iff_not, not_not]
                      congr 1; ext q; simp
                    simpa [E, hhamm, hScard] using
                      sum_cyclicZeroRunLengths_eq_card_sub_hammingDist hS_ne
                  by_contra hge
                  have hsub_eq : E.filter (fun r ↦
                      cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1) = E :=
                    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                      (by
                        have hcnt1' : (E.filter fun r ↦
                            cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1).card = j := hcnt1
                        omega)
                  have hall1 : ∀ r ∈ E, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1 := by
                    intro r hr
                    rw [← hsub_eq] at hr
                    exact (Finset.mem_filter.mp hr).2
                  have hsum_e : ∑ r ∈ E, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r =
                      E.card := by
                    calc ∑ r ∈ E, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r
                        = ∑ _r ∈ E, 1 := Finset.sum_congr rfl hall1
                      _ = E.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
                  have hEc_j : E.card = j := by
                    calc E.card = (E.filter fun r ↦
                          cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1).card :=
                        congrArg Finset.card hsub_eq.symm
                      _ = j := hcnt1
                  have hkl_eq : k - l = E.card := hsum_len.symm.trans hsum_e
                  have h2E : 2 * E.card = i - l + j := by
                    have hEc : E.card = (i - l + j) / 2 := hEcard
                    rw [hEc]
                    exact Nat.mul_div_cancel' hdiv2
                  omega
                have hkl_lt : l + E.card < k := by
                  have hsum_len : ∑ r ∈ E, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r =
                      k - l := by
                    have hhamm : hammingDist (indVec S) (fun _ ↦ false) = S.card := by
                      simp only [hammingDist, indVec_apply, ne_eq, decide_eq_false_iff_not, not_not]
                      congr 1; ext q; simp
                    simpa [E, hhamm, hScard] using
                      sum_cyclicZeroRunLengths_eq_card_sub_hammingDist hS_ne
                  have hgt1 :
                      E.card < ∑ r ∈ E, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r := by
                    have hne_sub : ∃ r₀ ∈ E,
                        1 < cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r₀ := by
                      by_contra hall
                      push Not at hall
                      have hsub_eq : E.filter (fun r ↦
                          cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1) = E :=
                        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                          (by
                            have hle : E.card ≤ (E.filter (fun r ↦
                                cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1)).card := by
                              have : E ⊆ E.filter (fun r ↦
                                  cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1) := by
                                intro r hr
                                exact Finset.mem_filter.mpr ⟨hr,
                                  le_antisymm (hall r hr) (cyclicZeroRunLengths_pos hS_ne hr)⟩
                              exact Finset.card_le_card this
                            exact hle)
                      have hcnt1' : (E.filter fun r ↦
                          cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r = 1).card = j := hcnt1
                      have hc_eq : j = E.card := by rw [← hcnt1', hsub_eq]
                      omega
                    obtain ⟨r₀, hr₀, hgt⟩ := hne_sub
                    calc E.card = (E.erase r₀).card + 1 :=
                          (Finset.card_erase_add_one hr₀).symm
                      _ < (∑ r ∈ E.erase r₀, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r) +
                            cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r₀ := by
                          have h1 : (E.erase r₀).card ≤ ∑ r ∈ E.erase r₀,
                              cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r := by
                            calc (E.erase r₀).card = ∑ _r ∈ E.erase r₀, 1 := by
                                  rw [Finset.sum_const, smul_eq_mul, mul_one]
                              _ ≤ ∑ r ∈ E.erase r₀,
                                    cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r :=
                                  Finset.sum_le_sum fun r hr ↦
                                    cyclicZeroRunLengths_pos hS_ne (Finset.mem_of_mem_erase hr)
                          omega
                      _ = ∑ r ∈ E, cyclicZeroRunLengths (indVec S) (fun _ ↦ false) r :=
                          Finset.sum_erase_add _ _ hr₀
                  omega
                apply hvalid
                rw [← hEcard]
                exact ⟨hE_pos, hE_le_l, hj_lt_E, hkl_lt⟩
              rw [hzero_lhs, hzero_rhs, zero_mul]
      _ = ∑ j ∈ Finset.Icc 0 (k / 2),
            ∑ l ∈ (Finset.Icc ((i + j + 2) / 3) (i - 1)).filter (fun l ↦ 2 ∣ i - l + j),
              threeSymbolRunCount k l ((i - l + j) / 2) j * (q - 1) ^ l := by
          rw [Finset.sum_biUnion hvalid_disj]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_image]
          intro l₁ _ l₂ _ h
          exact (Prod.mk.inj h).2
  · intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_biUnion.mp hy1 with ⟨S₁, hS1, hyS1⟩
    rcases Finset.mem_biUnion.mp hy2 with ⟨S₂, hS2, hyS2⟩
    have hS_eq : S₁ = S₂ := (Finset.mem_filter.mp hyS1).2.symm.trans (Finset.mem_filter.mp hyS2).2
    subst hS_eq
    exact Finset.disjoint_left.mp (hruns_disj p₁ hp₁ p₂ hp₂ hne) hS1 hS2

/-- **Proposition 2.3 (Part 2, Ball Volume for `b = 3`)**: For any `q`-ary alphabet `α`, any
vector `x : Fin k → α`, and `t < k`, the size of the `3`-symbol ball of radius `t` around `x` is
`1 + ∑ i ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Icc 0 (k / 2), ...`. -/
theorem prop_2_3_ball {q k t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = q) (x : Fin k → α) (htk : t < k) :
    (TauCeti.bSymbolBall 3 x t).card =
      1 + ∑ i ∈ Finset.Icc 1 t,
        ∑ j ∈ Finset.Icc 0 (k / 2),
          ∑ l ∈ (Finset.Icc ((i + j + 2) / 3) (i - 1)).filter (fun l ↦ 2 ∣ i - l + j),
            threeSymbolRunCount k l ((i - l + j) / 2) j * (q - 1) ^ l := by
  have hq_pos : 1 ≤ q := by
    rw [← hq, Nat.succ_le_iff, Fintype.card_pos_iff]
    exact ⟨x ⟨0, by omega⟩⟩
  rw [TauCeti.card_bSymbolBall_eq 3 q hq x t,
    TauCeti.bSymbolBallVolume_eq_sum_bSymbolSphereVolume, Finset.sum_range_succ']
  rw [TauCeti.bSymbolSphereVolume_zero_right (by omega) hq_pos, add_comm]
  congr 1
  rw [show Finset.Icc 1 t = (Finset.range t).image (· + 1) by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, Nat.sub_add_cancel h1⟩,
      fun ⟨a, ha, h_eq⟩ ↦ ⟨by omega, by omega⟩⟩]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < t := Finset.mem_range.mp hm
  rw [← TauCeti.card_bSymbolSphere_eq 3 q hq x (m + 1)]
  exact prop_2_3_sphere hq x (by omega) (by omega)

end ThreeSymbolBall

end Papers.arxiv_2503_12894
