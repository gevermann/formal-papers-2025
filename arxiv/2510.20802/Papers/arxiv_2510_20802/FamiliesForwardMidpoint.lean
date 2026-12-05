module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.FamiliesForwardBase

/-!
# Universal Forward Symmetry Cascade (`q - ℓ' → q → p → Discrete`)

This module proves the universal midpoint-to-completion Colour Refinement cascade theorems
`LRTemplate.isLongRefinement_of_midpoint_t0` and `LRTemplate.isLongRefinement_of_midpoint_t1`
under standard Lean axioms. Once a family's early refinement rounds reach round `q - ℓ'` (where
`C_{q - ℓ' - 1} = c6 d c ℓ'` has just split into `P_{d - 1 - ℓ'}` and `c4 (ℓ - ℓ')`), all remaining
`ℓ' + t + 1 + ℓ + n_P` rounds execute uniformly across all `13` infinite families (`E2..E6`,
`O2..O5`, and Tables 1–3).
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

/-! ### Pair-balance helpers wrt `pSet` -/

theorem LRTemplate.isBalancedWrt_pSet_of_pos (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    {j k : ℕ} (hj1 : 1 ≤ j) (hj : j < T.nP) (hk : k < T.nP) :
    IsBalancedWrt T.toGraph (T.pSet j) (T.pSet k) := by
  refine isBalancedWrt_iff.2 ⟨T.pSet_nonempty hj,
    degInto T.toGraph (T.pSet k) (.inl (⟨j, hj⟩, false)), fun x hx ↦ ?_⟩
  obtain ⟨β, rfl⟩ := (T.mem_pSet_iff hj).1 hx
  simp only [LRTemplate.pSet_eq_dite, hk, ↓reduceDIte]
  rw [T.degInto_pair_pair ha hab, T.degInto_pair_pair ha hab]
  have hj0 : (⟨j, hj⟩ : Fin T.nP).1 ≠ 0 := by simp; omega
  simp [hj0]

theorem LRTemplate.isBalancedWrt_pSet_zero_of_ne_ab (T : LRTemplate) (ha : 2 ≤ T.a)
    (hab : T.a < T.b) (_hb : T.b < T.nP) {k : ℕ} (hk : k < T.nP) (hka : k ≠ T.a)
    (hkb : k ≠ T.b) :
    IsBalancedWrt T.toGraph (T.pSet 0) (T.pSet k) := by
  have h0 : 0 < T.nP := by omega
  refine isBalancedWrt_iff.2 ⟨T.pSet_nonempty h0,
    degInto T.toGraph (T.pSet k) (.inl (⟨0, h0⟩, false)), fun x hx ↦ ?_⟩
  obtain ⟨β, rfl⟩ := (T.mem_pSet_iff h0).1 hx
  simp only [LRTemplate.pSet_eq_dite, hk, ↓reduceDIte]
  rw [T.degInto_pair_pair ha hab, T.degInto_pair_pair ha hab]
  simp [hka, hkb]

theorem isBalancedWrt_of_classDeg_some {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {C D : Finset V} {d : ℕ} (h : classDeg G C D = some d) :
    IsBalancedWrt G C D := by
  obtain ⟨hne, f⟩ := classDeg_eq_some_iff.1 h
  exact isBalancedWrt_iff.2 ⟨hne, d, f⟩

/-! ### Stage 3: `p - ℓ → p → Discrete` (`c4` forward cascade) -/

/-- Partition at round `p - ℓ + m` (`0 ≤ m ≤ ℓ`). -/
@[expose] def LRTemplate.c4FwdPart (T : LRTemplate) (m : ℕ) :
    Finset (Finset (LRVertex T)) :=
  univ.image T.singSet ∪
    ((range T.nP).filter (fun i ↦
      i ≤ T.a - T.ell + m ∨ (T.a < i ∧ i < T.b) ∨ T.b + T.ell - m ≤ i)).image T.pSet ∪
    (range (T.ell - m)).image T.c4

/-- Forward first-symmetry cascade (`p - ℓ → p`) followed by `isLongRefinement_of_step_at_p`. -/
theorem LRTemplate.isLongRefinement_of_step_at_c4_start (T : LRTemplate)
    (ha : 2 ≤ T.a) (hab : T.a < T.b) (hb : T.b < T.nP)
    (hc1 : 1 ≤ T.a - T.ell)
    (hk22_ge_c : ∀ i j, T.a - T.ell ≤ i → i < T.nP → T.a - T.ell ≤ j → j < T.nP →
      T.k22 i j = false)
    (hstep0 : CRStepState T.toGraph (T.nP + T.nS - 1 - T.ell)
      (T.pSet (T.a - T.ell)) (T.pSet (T.b + T.ell)))
    (hpart0 : colorPartition T.toGraph (T.nP + T.nS - 1 - T.ell) = T.c4FwdPart 0) :
    IsLongRefinement T.toGraph := by
  let p := T.nP + T.nS - 1
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hell_lt : T.ell < T.a := by omega
  have hp_ge : T.ell + 3 ≤ p := by simp only [p, LRTemplate.ell_eq_sub]; omega
  have hc4_card : ∀ i ≤ T.ell, (T.c4 i).card = 4 := fun i hi ↦ by
    simp only [LRTemplate.c4_eq_union]
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)]
  have hc4_step_eq : ∀ m < T.ell,
      insert (T.pSet (T.a - (T.ell - 1 - m)))
        (insert (T.pSet (T.b + (T.ell - 1 - m)))
          ((T.c4FwdPart m).erase (T.c4 (T.ell - 1 - m)))) = T.c4FwdPart (m + 1) := by
    intro m hm
    let idx := T.ell - 1 - m
    ext X
    simp only [LRTemplate.c4FwdPart, mem_insert, mem_erase, mem_union, mem_image, mem_univ,
      true_and, mem_filter, mem_range]
    constructor
    · rintro (rfl | rfl | ⟨hXne, (⟨s, rfl⟩ | ⟨i, ⟨hi, hcond⟩, rfl⟩) | ⟨k, hk, rfl⟩⟩)
      · exact Or.inl (Or.inr ⟨T.a - idx, ⟨by omega, Or.inl (by omega)⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨T.b + idx, ⟨by omega, Or.inr (Or.inr (by omega))⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨s, rfl⟩)
      · exact Or.inl (Or.inr ⟨i, ⟨hi, by omega⟩, rfl⟩)
      · have hki : k ≠ idx := fun e ↦ hXne (e ▸ rfl)
        exact Or.inr ⟨k, by omega, rfl⟩
    · rintro ((⟨s, rfl⟩ | ⟨i, ⟨hi, hcond⟩, rfl⟩) | ⟨k, hk, rfl⟩)
      · right; right; refine ⟨fun e ↦ ?_, Or.inl (Or.inl ⟨s, rfl⟩)⟩
        have hc := congrArg Finset.card e
        rw [T.card_singSet, hc4_card idx (by omega)] at hc; omega
      · by_cases hia : i = T.a - idx
        · exact Or.inl (hia ▸ rfl)
        · by_cases hib : i = T.b + idx
          · exact Or.inr (Or.inl (hib ▸ rfl))
          · right; right; refine ⟨fun e ↦ ?_, Or.inl (Or.inr ⟨i, ⟨hi, by omega⟩, rfl⟩)⟩
            have hc := congrArg Finset.card e
            rw [T.card_pSet hi, hc4_card idx (by omega)] at hc; omega
      · right; right; refine ⟨fun e ↦ ?_, Or.inr ⟨k, by omega, rfl⟩⟩
        obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a - k) (by omega)
        have hx' : x ∈ T.c4 idx := e ▸ mem_union_left (T.pSet (T.b + k)) hx
        rcases mem_union.1 hx' with hA | hB
        · exact disjoint_left.1 (T.pSet_disjoint (i := T.a - k) (j := T.a - idx) (by omega)) hx hA
        · exact disjoint_left.1 (T.pSet_disjoint (i := T.a - k) (j := T.b + idx) (by omega)) hx hB
  have hind : ∀ m ≤ T.ell,
      CRStepState T.toGraph (p - T.ell + m)
        (T.pSet (T.a - T.ell + m)) (T.pSet (T.b + T.ell - m)) ∧
      colorPartition T.toGraph (p - T.ell + m) = T.c4FwdPart m := by
    intro m; induction m with
    | zero => intro _; simpa using ⟨hstep0, hpart0⟩
    | succ m' ih =>
      intro hm
      obtain ⟨hsm, hπm⟩ := ih (by omega)
      let idx := T.ell - 1 - m'
      let piv := T.a - T.ell + m'
      have hpiv_pos : 1 ≤ piv := by omega
      have hpiv_lt : piv < T.a := by omega
      have hC_mem : T.c4 idx ∈ colorPartition T.toGraph (p - T.ell + m') := by
        rw [hπm]; exact mem_union_right _ (mem_image.2 ⟨idx, mem_range.2 (by omega), rfl⟩)
      have hdA : classDeg T.toGraph (T.pSet (T.a - idx)) (T.pSet piv) = some 1 :=
        T.classDeg_pSet_consec ha hab (by omega) (by omega) (Or.inr (by omega))
      have hdB : classDeg T.toGraph (T.pSet (T.b + idx)) (T.pSet piv) = some 0 := by
        have hk := hk22_ge_c (T.b + idx) piv (by omega) (by omega) (by omega) (by omega)
        have h := T.classDeg_pSet_k22 ha hab (i := T.b + idx) (j := piv)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rwa [hk, Bool.toNat_false, mul_zero] at h
      obtain ⟨hsn, hπn⟩ := hsm.next hC_mem rfl (T.pSet_disjoint (by omega)) hdA hdB
        (by decide) (fun X hX hXne ↦ by
          rw [hπm] at hX
          simp only [LRTemplate.c4FwdPart, mem_union, mem_image, mem_univ, true_and, mem_filter,
            mem_range] at hX
          rcases hX with (⟨s, rfl⟩ | ⟨j, ⟨hj, _⟩, rfl⟩) | ⟨k, hk, rfl⟩
          · exact isBalancedWrt_of_classDeg_some (classDeg_singleton_left _ _)
          · by_cases hj0 : j = 0
            · subst hj0
              exact T.isBalancedWrt_pSet_zero_of_ne_ab ha hab hb (by omega) (by omega) (by omega)
            · exact T.isBalancedWrt_pSet_of_pos ha hab (by omega) hj (by omega)
          · have hk_lt : k < idx := by
              have hne : k ≠ idx := fun e ↦ hXne (e ▸ rfl)
              omega
            have d1 : classDeg T.toGraph (T.pSet (T.a - k)) (T.pSet piv) = some 0 := by
              have hk0 := hk22_ge_c (T.a - k) piv (by omega) (by omega) (by omega) (by omega)
              have h := T.classDeg_pSet_k22 ha hab (i := T.a - k) (j := piv)
                (by omega) (by omega) (by omega) (by omega) (by omega)
              rwa [hk0, Bool.toNat_false, mul_zero] at h
            have d2 : classDeg T.toGraph (T.pSet (T.b + k)) (T.pSet piv) = some 0 := by
              have hk0 := hk22_ge_c (T.b + k) piv (by omega) (by omega) (by omega) (by omega)
              have h := T.classDeg_pSet_k22 ha hab (i := T.b + k) (j := piv)
                (by omega) (by omega) (by omega) (by omega) (by omega)
              rwa [hk0, Bool.toNat_false, mul_zero] at h
            exact isBalancedWrt_of_classDeg_some (classDeg_union_left d1 d2))
      rw [hπm, hc4_step_eq m' hm] at hπn
      have e1 : p - T.ell + m' + 1 = p - T.ell + (m' + 1) := by omega
      have e2 : T.a - idx = T.a - T.ell + (m' + 1) := by dsimp [idx]; omega
      have e3 : T.b + idx = T.b + T.ell - (m' + 1) := by dsimp [idx]; omega
      rw [e1, e2, e3] at hsn
      rw [e1] at hπn
      exact ⟨hsn, hπn⟩
  obtain ⟨hs_end, hπ_end⟩ := hind T.ell le_rfl
  have hp_sub : p - T.ell + T.ell = p := by omega
  have ha_sub : T.a - T.ell + T.ell = T.a := by omega
  have hb_sub : T.b + T.ell - T.ell = T.b := by omega
  rw [hp_sub, ha_sub, hb_sub] at hs_end
  rw [hp_sub] at hπ_end
  refine T.isLongRefinement_of_step_at_p ha hab hb hs_end ?_
  rw [hπ_end]
  simp only [LRTemplate.c4FwdPart, ha_sub, hb_sub, Nat.sub_self, range_zero, image_empty,
    union_empty]
  congr 2; ext i; simp only [mem_filter, mem_range, and_iff_left_iff_imp]; omega

/-! ### Stage 1 + 2: `q - ℓ' → q → p - ℓ` (`c6` chain + end split for `t = 0` and `t = 1`) -/

/-- Partition at round `q - lp + m` (`0 ≤ m ≤ lp`), parameterized uniformly by `t ∈ {0, 1}`. -/
@[expose] def LRTemplate.c6FwdPart (T : LRTemplate) (t : ℕ) (m : ℕ) :
    Finset (Finset (LRVertex T)) :=
  let c := T.a - T.ell
  let d := c - t
  let lp := min T.ell (d - 1)
  (if t = 0 then univ.image T.singSet else ∅) ∪
    ((range T.nP).filter (fun i ↦ i < d - lp + m ∨ (T.a < i ∧ i < T.b))).image T.pSet ∪
    (Icc (lp - m) T.ell).image (fun i ↦ T.c4 (T.ell - i)) ∪
    (range (lp - m)).image (T.c6 d c) ∪
    (if ht1 : t = 1 ∧ 0 < T.nS then {T.pSet (c - 1) ∪ T.singSet ⟨0, ht1.2⟩} else ∅)

theorem LRTemplate.c6FwdPart_eq_union (T : LRTemplate) (t m : ℕ) :
    T.c6FwdPart t m =
      let c := T.a - T.ell
      let d := c - t
      let lp := min T.ell (d - 1)
      (if t = 0 then univ.image T.singSet else ∅) ∪
        ((range T.nP).filter (fun i ↦ i < d - lp + m ∨ (T.a < i ∧ i < T.b))).image T.pSet ∪
        (Icc (lp - m) T.ell).image (fun i ↦ T.c4 (T.ell - i)) ∪
        (range (lp - m)).image (T.c6 d c) ∪
        (if ht1 : t = 1 ∧ 0 < T.nS then {T.pSet (c - 1) ∪ T.singSet ⟨0, ht1.2⟩} else ∅) := rfl

private lemma c6FwdPart_step_eq (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) (t : ℕ) (_ht : t = 0 ∨ t = 1) (hc : 1 + t ≤ T.a - T.ell) :
    let c := T.a - T.ell
    let d := c - t
    let lp := min T.ell (d - 1)
    ∀ m < lp,
      insert (T.pSet (d - 1 - (lp - 1 - m)))
        (insert (T.c4 (T.ell - (lp - 1 - m)))
          ((T.c6FwdPart t m).erase (T.c6 d c (lp - 1 - m)))) =
      T.c6FwdPart t (m + 1) := by
  intro c d lp m hm
  let h := lp - 1 - m
  have hlp : lp ≤ T.ell ∧ lp ≤ d - 1 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hc4_card : ∀ i ≤ T.ell, (T.c4 (T.ell - i)).card = 4 := fun i hi ↦ by
    simp only [LRTemplate.c4_eq_union]
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)]
  have hc6_card : ∀ k ≤ lp, (T.c6 d c k).card = 6 := fun k hk ↦ by
    simp only [LRTemplate.c6_eq_union]
    rw [card_union_of_disjoint (disjoint_union_right.2
        ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
      card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega), T.card_pSet (by omega)]
  ext X
  simp only [LRTemplate.c6FwdPart, mem_insert, mem_erase, mem_union, mem_image, mem_filter,
    mem_range, mem_Icc]
  constructor
  · rintro (rfl | rfl | ⟨hXne, (((hS | ⟨i, ⟨hi, hcond⟩, rfl⟩) | ⟨i, hi, rfl⟩) |
        ⟨k, hk, rfl⟩) | hM⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨d - 1 - h, ⟨by omega, Or.inl (by omega)⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨h, ⟨by omega, by omega⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inl hS)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, ⟨hi, by omega⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨i, ⟨by omega, hi.2⟩, rfl⟩))
    · have hkh : k ≠ h := fun e ↦ hXne (e ▸ rfl)
      exact Or.inl (Or.inr ⟨k, by omega, rfl⟩)
    · exact Or.inr hM
  · rintro ((((hS | ⟨i, ⟨hi, hcond⟩, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨k, hk, rfl⟩) | hM)
    · right; right; refine ⟨fun e ↦ ?_, Or.inl (Or.inl (Or.inl (Or.inl hS)))⟩
      by_cases ht0 : t = 0
      · simp only [ht0, ↓reduceIte, mem_image, mem_univ, true_and] at hS
        obtain ⟨s, rfl⟩ := hS
        have hc' := congrArg Finset.card e
        rw [T.card_singSet, hc6_card h (by omega)] at hc'; omega
      · simp [ht0] at hS
    · by_cases hid : i = d - 1 - h
      · exact Or.inl (hid ▸ rfl)
      · right; right; refine ⟨fun e ↦ ?_, Or.inl (Or.inl (Or.inl (Or.inr
          ⟨i, ⟨hi, by omega⟩, rfl⟩)))⟩
        have hc' := congrArg Finset.card e
        rw [T.card_pSet hi, hc6_card h (by omega)] at hc'; omega
    · by_cases hih : i = h
      · exact Or.inr (Or.inl (hih ▸ rfl))
      · right; right; refine ⟨fun e ↦ ?_, Or.inl (Or.inl (Or.inr ⟨i, ⟨by omega, hi.2⟩, rfl⟩))⟩
        have hc' := congrArg Finset.card e
        rw [hc4_card i hi.2, hc6_card h (by omega)] at hc'; omega
    · right; right; refine ⟨fun e ↦ ?_, Or.inl (Or.inr ⟨k, by omega, rfl⟩)⟩
      obtain ⟨x, hx⟩ := T.pSet_nonempty (m := d - 1 - k) (by omega)
      have hx' : x ∈ T.c6 d c h :=
        e ▸ mem_union_left (T.pSet (c + k) ∪ T.pSet (T.nP - 1 - k)) hx
      rcases mem_union.1 hx' with h1 | h2
      · exact disjoint_left.1 (T.pSet_disjoint (i := d - 1 - k) (j := d - 1 - h) (by omega)) hx h1
      · rcases mem_union.1 h2 with h2a | h2b
        · exact disjoint_left.1 (T.pSet_disjoint (i := d - 1 - k) (j := c + h) (by omega)) hx h2a
        · exact disjoint_left.1
            (T.pSet_disjoint (i := d - 1 - k) (j := T.nP - 1 - h) (by omega)) hx h2b
    · right; right; refine ⟨fun e ↦ ?_, Or.inr hM⟩
      by_cases ht1 : t = 1 ∧ 0 < T.nS
      · simp only [ht1, and_self, ↓reduceDIte, mem_singleton] at hM
        have hc' := congrArg Finset.card (hM.symm.trans e)
        rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
          T.card_pSet (by omega), T.card_singSet, hc6_card h (by omega)] at hc'; omega
      · simp [ht1] at hM

private lemma c6FwdPart_bal_step (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) (t c d lp m' : ℕ)
    (hc_eq : c = T.a - T.ell) (hd_eq : d = c - t) (hlp_eq : lp = min T.ell (d - 1))
    (hc : 1 + t ≤ c) (hm : m' + 1 ≤ lp)
    (hk22_low : ∀ i j, i < d → j < T.nP → T.k22 i j = false)
    (hsp_low : t = 1 → ∀ (s : Fin T.nS) (i : ℕ), i + 1 < d → T.sp s i = false)
    {X : Finset (LRVertex T)} (hX : X ∈ T.c6FwdPart t m')
    (hXne : X ≠ T.c6 d c (lp - 1 - m')) :
    IsBalancedWrt T.toGraph X (T.pSet (d - 1 - lp + m')) := by
  have hlp : lp ≤ T.ell ∧ lp ≤ d - 1 := hlp_eq ▸ ⟨min_le_left _ _, min_le_right _ _⟩
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  set h := lp - 1 - m'
  set piv := d - 1 - lp + m'
  have hc4_eq_cn : ∀ i ≤ T.ell, T.c4 (T.ell - i) = T.pSet (c + i) ∪ T.pSet (T.nP - 1 - i) := by
    intro i hi; simp only [LRTemplate.c4_eq_union]
    rw [show T.a - (T.ell - i) = c + i by omega, show T.b + (T.ell - i) = T.nP - 1 - i by omega]
  simp only [LRTemplate.c6FwdPart, ← hc_eq, ← hd_eq, ← hlp_eq, mem_union, mem_image, mem_filter,
    mem_range, mem_Icc] at hX
  rcases hX with (((hS | ⟨j, ⟨hj, _⟩, rfl⟩) | ⟨i, ⟨hi1, hi2⟩, rfl⟩) | ⟨k, hk, rfl⟩) | hM
  · by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte, mem_image, mem_univ, true_and] at hS
      obtain ⟨s, rfl⟩ := hS
      exact isBalancedWrt_of_classDeg_some (classDeg_singleton_left _ _)
    · simp [ht0] at hS
  · by_cases hj0 : j = 0
    · subst hj0
      exact T.isBalancedWrt_pSet_zero_of_ne_ab ha hab hb (by omega) (by omega) (by omega)
    · exact T.isBalancedWrt_pSet_of_pos ha hab (by omega) hj (by omega)
  · by_cases hp0 : piv = 0 ∧ i = T.ell
    · rw [hp0.1, hp0.2, Nat.sub_self]
      exact isBalancedWrt_of_classDeg_some (T.classDeg_P0_c4_zero ha hab hb).2
    · rw [hc4_eq_cn i hi2]
      have k1 := hk22_low piv (c + i) (by omega) (by omega)
      have k2 := hk22_low piv (T.nP - 1 - i) (by omega) (by omega)
      have g1 := T.classDeg_pSet_k22 ha hab (i := c + i) (j := piv)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have g2 := T.classDeg_pSet_k22 ha hab (i := T.nP - 1 - i) (j := piv)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [T.k22_symm, k1, Bool.toNat_false, mul_zero] at g1
      rw [T.k22_symm, k2, Bool.toNat_false, mul_zero] at g2
      exact isBalancedWrt_of_classDeg_some (classDeg_union_left g1 g2)
  · have hk_lt : k < h := by
      have hne : k ≠ h := fun e ↦ hXne (e ▸ rfl)
      omega
    simp only [LRTemplate.c6_eq_union]
    have k0 := hk22_low piv (d - 1 - k) (by omega) (by omega)
    have k1 := hk22_low piv (c + k) (by omega) (by omega)
    have k2 := hk22_low piv (T.nP - 1 - k) (by omega) (by omega)
    have g0 := T.classDeg_pSet_k22 ha hab (i := d - 1 - k) (j := piv)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have g1 := T.classDeg_pSet_k22 ha hab (i := c + k) (j := piv)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have g2 := T.classDeg_pSet_k22 ha hab (i := T.nP - 1 - k) (j := piv)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [T.k22_symm, k0, Bool.toNat_false, mul_zero] at g0
    rw [T.k22_symm, k1, Bool.toNat_false, mul_zero] at g1
    rw [T.k22_symm, k2, Bool.toNat_false, mul_zero] at g2
    exact isBalancedWrt_of_classDeg_some (classDeg_union_left g0 (classDeg_union_left g1 g2))
  · by_cases ht1 : t = 1 ∧ 0 < T.nS
    · simp only [ht1, and_self, ↓reduceDIte, mem_singleton] at hM
      subst hM
      let s0 : Fin T.nS := ⟨0, ht1.2⟩
      have k0 := hk22_low piv (c - 1) (by omega) (by omega)
      have g1 := T.classDeg_pSet_k22 ha hab (i := c - 1) (j := piv)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [T.k22_symm, k0, Bool.toNat_false, mul_zero] at g1
      have g2 := (T.classDeg_pSet_singSet ha hab (i := piv) (by omega) s0).2
      rw [hsp_low ht1.1 s0 piv (by omega), Bool.toNat_false, mul_zero] at g2
      exact isBalancedWrt_of_classDeg_some (classDeg_union_left g1 g2)
    · simp [ht1] at hM

private lemma c6FwdPart_advance_to_q (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) (_hell1 : 1 ≤ T.ell) (t c d lp q : ℕ) (ht : t = 0 ∨ t = 1)
    (hc_eq : c = T.a - T.ell) (hd_eq : d = c - t) (hlp_eq : lp = min T.ell (d - 1))
    (hq_eq : q = T.nP + T.nS - 1 - T.ell - 1 - t) (hc : 1 + t ≤ c)
    (htS : t ≤ T.nS)
    (hk22_low : ∀ i j, i < d → j < T.nP → T.k22 i j = false)
    (hsp_low : t = 1 → ∀ (s : Fin T.nS) (i : ℕ), i + 1 < d → T.sp s i = false)
    (hstep0 : CRStepState T.toGraph (q - lp) (T.pSet (d - 1 - lp)) (T.c4 (T.ell - lp)))
    (hpart0 : colorPartition T.toGraph (q - lp) = T.c6FwdPart t 0) :
    CRStepState T.toGraph q (T.pSet (d - 1)) (T.c4 T.ell) ∧
      colorPartition T.toGraph q = T.c6FwdPart t lp := by
  have hlp : lp ≤ T.ell ∧ lp ≤ d - 1 := hlp_eq ▸ ⟨min_le_left _ _, min_le_right _ _⟩
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hq_ge : lp + 1 ≤ q := by omega
  have hc4_eq_cn : ∀ i ≤ T.ell, T.c4 (T.ell - i) = T.pSet (c + i) ∪ T.pSet (T.nP - 1 - i) := by
    intro i hi; simp only [LRTemplate.c4_eq_union]
    rw [show T.a - (T.ell - i) = c + i by omega, show T.b + (T.ell - i) = T.nP - 1 - i by omega]
  have hc6_split : ∀ h ≤ lp, T.c6 d c h = T.pSet (d - 1 - h) ∪ T.c4 (T.ell - h) ∧
      Disjoint (T.pSet (d - 1 - h)) (T.c4 (T.ell - h)) := by
    intro h hh
    rw [hc4_eq_cn h (by omega)]
    exact ⟨rfl, disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩
  have hc6_part_eq : ∀ m, T.c6FwdPart t m =
      (if t = 0 then univ.image T.singSet else ∅) ∪
        ((range T.nP).filter (fun i ↦ i < d - lp + m ∨ (T.a < i ∧ i < T.b))).image T.pSet ∪
        (Icc (lp - m) T.ell).image (fun i ↦ T.c4 (T.ell - i)) ∪
        (range (lp - m)).image (T.c6 d c) ∪
        (if ht1 : t = 1 ∧ 0 < T.nS then {T.pSet (c - 1) ∪ T.singSet ⟨0, ht1.2⟩} else ∅) := by
    intro m; simp only [LRTemplate.c6FwdPart, ← hc_eq, ← hd_eq, ← hlp_eq]
  have hind : ∀ m ≤ lp,
      CRStepState T.toGraph (q - lp + m)
        (T.pSet (d - 1 - lp + m)) (T.c4 (T.ell - lp + m)) ∧
      colorPartition T.toGraph (q - lp + m) = T.c6FwdPart t m := by
    intro m; induction m with
    | zero => intro _; simpa using ⟨hstep0, hpart0⟩
    | succ m' ih =>
      intro hm
      obtain ⟨hsm, hπm⟩ := ih (by omega)
      set h := lp - 1 - m'
      set piv := d - 1 - lp + m'
      have hC_mem : T.c6 d c h ∈ colorPartition T.toGraph (q - lp + m') := by
        rw [hπm, hc6_part_eq m']
        exact mem_union_left _ <| mem_union_right _ <|
          mem_image.2 ⟨h, mem_range.2 (by omega), rfl⟩
      have hdA : classDeg T.toGraph (T.pSet (d - 1 - h)) (T.pSet piv) = some 1 :=
        T.classDeg_pSet_consec ha hab (by omega) (by omega) (Or.inr (by omega))
      have hdB : classDeg T.toGraph (T.c4 (T.ell - h)) (T.pSet piv) = some 0 := by
        rw [hc4_eq_cn h (by omega)]
        have k1 := hk22_low piv (c + h) (by omega) (by omega)
        have k2 := hk22_low piv (T.nP - 1 - h) (by omega) (by omega)
        have g1 := T.classDeg_pSet_k22 ha hab (i := c + h) (j := piv)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have g2 := T.classDeg_pSet_k22 ha hab (i := T.nP - 1 - h) (j := piv)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [T.k22_symm, k1, Bool.toNat_false, mul_zero] at g1
        rw [T.k22_symm, k2, Bool.toNat_false, mul_zero] at g2
        exact classDeg_union_left g1 g2
      obtain ⟨hsn, hπn⟩ := hsm.next hC_mem (hc6_split h (by omega)).1
        (hc6_split h (by omega)).2 hdA hdB (by decide)
        (fun X hX hXne ↦ c6FwdPart_bal_step T ha hab hb t c d lp m' hc_eq hd_eq hlp_eq hc hm
          hk22_low hsp_low (hπm ▸ hX) hXne)
      have hstep_c6 :
          insert (T.pSet (d - 1 - h))
            (insert (T.c4 (T.ell - h))
              ((T.c6FwdPart t m').erase (T.c6 d c h))) =
          T.c6FwdPart t (m' + 1) := by
        simpa only [← hc_eq, ← hd_eq, ← hlp_eq] using
          c6FwdPart_step_eq T ha hab hb t ht (by omega) m' (by omega)
      rw [hπm, hstep_c6] at hπn
      have e1 : q - lp + m' + 1 = q - lp + (m' + 1) := by omega
      have e2 : d - 1 - h = d - 1 - lp + (m' + 1) := by omega
      have e3 : T.ell - h = T.ell - lp + (m' + 1) := by omega
      rw [e1, e2, e3] at hsn
      rw [e1] at hπn
      exact ⟨hsn, hπn⟩
  obtain ⟨hs_q, hπ_q⟩ := hind lp le_rfl
  have hq_sub : q - lp + lp = q := by omega
  have hd_sub : d - 1 - lp + lp = d - 1 := by omega
  have hl_sub : T.ell - lp + lp = T.ell := by omega
  rw [hq_sub, hd_sub, hl_sub] at hs_q
  rw [hq_sub] at hπ_q
  exact ⟨hs_q, hπ_q⟩

/-- **Universal Midpoint Cascade (`t = 0`)**: covers `E2`, `E3`, `E4`, `E5`, `E6`, `O5`! -/
theorem LRTemplate.isLongRefinement_of_midpoint_t0 (T : LRTemplate)
    (ha : 2 ≤ T.a) (hab : T.a < T.b) (hb : T.b < T.nP)
    (hell1 : 1 ≤ T.ell) (hc1 : 1 ≤ T.a - T.ell)
    (hk22_zero : ∀ i < T.nP, ∀ j < T.nP, T.k22 i j = false) :
    let c := T.a - T.ell
    let lp := min T.ell (c - 1)
    let p := T.nP + T.nS - 1
    let q := p - T.ell - 1
    CRStepState T.toGraph (q - lp) (T.pSet (c - 1 - lp)) (T.c4 (T.ell - lp)) →
    colorPartition T.toGraph (q - lp) = T.c6FwdPart 0 0 →
    IsLongRefinement T.toGraph := by
  intro c lp p q hstep0 hpart0
  obtain ⟨hs_q, hπ_q⟩ := c6FwdPart_advance_to_q T ha hab hb hell1 0 c c lp q
    (Or.inl rfl) rfl rfl rfl rfl (by omega) (Nat.zero_le _)
    (fun i j hi hj ↦ hk22_zero i (by omega) j hj) (by simp)
    hstep0 hpart0
  -- One step `q = p - ell - 1 → p - ell`: `c4 ell` splits into `pSet c` and `pSet (b + ell)`!
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hp_ge : T.ell + 3 ≤ p := by simp only [p, LRTemplate.ell_eq_sub]; omega
  have hC_mem : T.c4 T.ell ∈ colorPartition T.toGraph q := by
    rw [hπ_q]
    refine mem_union_left _ <| mem_union_left _ <| mem_union_right _ ?_
    exact mem_image.2 ⟨0, mem_Icc.2 ⟨by omega, by omega⟩, by simp⟩
  have hdA : classDeg T.toGraph (T.pSet c) (T.pSet (c - 1)) = some 1 :=
    T.classDeg_pSet_consec ha hab (by omega) (by omega) (Or.inr (by omega))
  have hdB : classDeg T.toGraph (T.pSet (T.b + T.ell)) (T.pSet (c - 1)) = some 0 := by
    have hk := hk22_zero (T.b + T.ell) (by omega) (c - 1) (by omega)
    have h := T.classDeg_pSet_k22 ha hab (i := T.b + T.ell) (j := c - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [hk, Bool.toNat_false, mul_zero] at h
  obtain ⟨hsn, hπn⟩ := hs_q.next hC_mem rfl (T.pSet_disjoint (by omega)) hdA hdB (by decide)
    (fun X hX hXne ↦ by
      rw [hπ_q] at hX
      simp only [LRTemplate.c6FwdPart, show T.a - T.ell = c from rfl, Nat.sub_zero,
        show min T.ell (c - 1) = lp from rfl, Nat.sub_self, ↓reduceIte, range_zero, image_empty,
        union_empty, reduceCtorEq, false_and, ↓reduceDIte, mem_union, mem_image, mem_univ,
        true_and, mem_filter, mem_range, mem_Icc, zero_le] at hX
      rcases hX with (⟨s, rfl⟩ | ⟨j, ⟨hj, _⟩, rfl⟩) | ⟨i, hi, rfl⟩
      · exact isBalancedWrt_of_classDeg_some (classDeg_singleton_left _ _)
      · by_cases hj0 : j = 0
        · subst hj0
          exact T.isBalancedWrt_pSet_zero_of_ne_ab ha hab hb (by omega) (by omega) (by omega)
        · exact T.isBalancedWrt_pSet_of_pos ha hab (by omega) hj (by omega)
      · have hi_pos : 1 ≤ i := by
          by_contra h0; have : i = 0 := by omega
          exact hXne (by simp [this])
        by_cases hp0 : c - 1 = 0 ∧ i = T.ell
        · change IsBalancedWrt T.toGraph (T.c4 (T.ell - i)) (T.pSet (c - 1))
          rw [hp0.1, hp0.2, Nat.sub_self]
          exact isBalancedWrt_of_classDeg_some (T.classDeg_P0_c4_zero ha hab hb).2
        · have g1 := T.classDeg_pSet_k22 ha hab (i := T.a - (T.ell - i)) (j := c - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          have g2 := T.classDeg_pSet_k22 ha hab (i := T.b + (T.ell - i)) (j := c - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [hk22_zero _ (by omega) _ (by omega), Bool.toNat_false, mul_zero] at g1
          rw [hk22_zero _ (by omega) _ (by omega), Bool.toNat_false, mul_zero] at g2
          exact isBalancedWrt_of_classDeg_some (classDeg_union_left g1 g2))
  have hq1 : q + 1 = p - T.ell := by dsimp [q]; omega
  rw [hq1] at hsn hπn
  refine T.isLongRefinement_of_step_at_c4_start ha hab hb hc1
    (fun i j _ hi _ hj ↦ hk22_zero i hi j hj) hsn ?_
  rw [hπn, hπ_q]
  have hc4_card : ∀ k ≤ T.ell, (T.c4 k).card = 4 := fun k hk ↦ by
    simp only [LRTemplate.c4_eq_union]
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)]
  ext X
  simp only [LRTemplate.c6FwdPart, LRTemplate.c4FwdPart, show T.a - T.ell = c from rfl,
    Nat.sub_zero, show min T.ell (c - 1) = lp from rfl, Nat.sub_self, ↓reduceIte, range_zero,
    image_empty, union_empty, reduceCtorEq, false_and, ↓reduceDIte, Nat.add_zero, mem_insert,
    mem_erase, mem_union, mem_image, mem_univ, true_and, mem_filter, mem_range, mem_Icc, zero_le]
  constructor
  · rintro (rfl | rfl | ⟨hXne, (⟨s, rfl⟩ | ⟨j, ⟨hj, hcond⟩, rfl⟩) | ⟨i, hi, rfl⟩⟩)
    · exact Or.inl (Or.inr ⟨c, ⟨by omega, Or.inl le_rfl⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨T.b + T.ell, ⟨by omega, Or.inr (Or.inr le_rfl)⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨s, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩)
    · have hi_pos : 1 ≤ i := by
        by_contra h0; have : i = 0 := by omega
        exact hXne (by simp [this])
      exact Or.inr ⟨T.ell - i, by omega, rfl⟩
  · rintro ((⟨s, rfl⟩ | ⟨j, ⟨hj, hcond⟩, rfl⟩) | ⟨k, hk, rfl⟩)
    · right; right; refine ⟨fun e ↦ ?_, Or.inl (Or.inl ⟨s, rfl⟩)⟩
      have hc' := congrArg Finset.card e; rw [T.card_singSet, hc4_card T.ell le_rfl] at hc'; omega
    · by_cases hjc : j = c
      · exact Or.inl (hjc ▸ rfl)
      · by_cases hjb : j = T.b + T.ell
        · exact Or.inr (Or.inl (hjb ▸ rfl))
        · right; right; refine ⟨fun e ↦ ?_, Or.inl (Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩)⟩
          have hc' := congrArg Finset.card e
          rw [T.card_pSet hj, hc4_card T.ell le_rfl] at hc'; omega
    · right; right; refine ⟨fun e ↦ ?_, Or.inr ⟨T.ell - k, by omega,
        by rw [Nat.sub_sub_self (by omega)]⟩⟩
      obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a - k) (by omega)
      have hx' : x ∈ T.c4 T.ell := e ▸ mem_union_left (T.pSet (T.b + k)) hx
      rcases mem_union.1 hx' with hA | hB
      · exact disjoint_left.1 (T.pSet_disjoint (i := T.a - k) (j := c) (by omega)) hx hA
      · exact disjoint_left.1 (T.pSet_disjoint (i := T.a - k) (j := T.b + T.ell) (by omega)) hx hB

/-- **Universal Midpoint Cascade (`t = 1`)**: covers `O2`, `O3`, `O4`, and all `6` infinite
`{3, 4}` families of Tables 1–3! -/
theorem LRTemplate.isLongRefinement_of_midpoint_t1 (T : LRTemplate)
    (ha : 2 ≤ T.a) (hab : T.a < T.b) (hb : T.b < T.nP)
    (hell1 : 1 ≤ T.ell) (hc2 : 2 ≤ T.a - T.ell) (hs1 : T.nS = 1) :
    let c := T.a - T.ell
    let d := c - 1
    let lp := min T.ell (d - 1)
    let p := T.nP + T.nS - 1
    let q := p - T.ell - 2
    let s0 : Fin T.nS := ⟨0, by omega⟩
    T.intr c = T.intr (T.nP - 1) →
    T.sp s0 (T.nP - 1) = !T.sp s0 c →
    T.k22 (c - 1) (T.nP - 1) = T.sp s0 c →
    (∀ i < T.nP, ∀ j < T.nP,
      ¬ ((i = c - 1 ∧ j = T.nP - 1) ∨ (i = T.nP - 1 ∧ j = c - 1)) → T.k22 i j = false) →
    (∀ i < T.nP, i ≠ d - 1 → i ≠ c - 1 → i ≠ c → i ≠ T.nP - 1 → T.sp s0 i = false) →
    CRStepState T.toGraph (q - lp) (T.pSet (d - 1 - lp)) (T.c4 (T.ell - lp)) →
    colorPartition T.toGraph (q - lp) = T.c6FwdPart 1 0 →
    IsLongRefinement T.toGraph := by
  intro c d lp p q s0 hintr_end hsp_end hk22_end hk22_other hsp_other hstep0 hpart0
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hp_ge : T.ell + 4 ≤ p := by simp only [p, LRTemplate.ell_eq_sub]; omega
  obtain ⟨hs_q, hπ_q⟩ := c6FwdPart_advance_to_q T ha hab hb hell1 1 c d lp q
    (Or.inr rfl) rfl rfl rfl (by dsimp [q, p]; omega) (by omega) (by omega)
    (fun i j hi hj ↦ hk22_other i (by omega) j hj (by omega))
    (fun _ s i hi ↦ by
      have hs_eq : s = s0 := Fin.ext (by have := s.2; dsimp [s0]; omega)
      rw [hs_eq]; exact hsp_other i (by omega) (by omega) (by omega) (by omega) (by omega))
    hstep0 hpart0
  -- Step A (`q = p - ell - 2 → p - ell - 1`): use `hs_q.symm` (`A₀ = c4 ell`), splitting
  -- `M_1 = pSet (c - 1) ∪ singSet s0` into `singSet s0` (`deg = 2`) and `pSet (c - 1)` (`deg 1|3`).
  have hc4_ell : T.c4 T.ell = T.pSet c ∪ T.pSet (T.nP - 1) := by
    simp only [LRTemplate.c4_eq_union, c]; rw [hbl]
  have ht1_cond : (1 : ℕ) = 1 ∧ 0 < T.nS := ⟨rfl, by omega⟩
  have hM_mem : T.pSet (c - 1) ∪ T.singSet s0 ∈ colorPartition T.toGraph q := by
    rw [hπ_q]
    apply mem_union_right
    simp [ht1_cond, s0, c]
  have hdisj_c4 : Disjoint (T.pSet c) (T.pSet (T.nP - 1)) := T.pSet_disjoint (by omega)
  have hd_s0 : classDeg T.toGraph (T.singSet s0) (T.c4 T.ell) = some 2 := by
    rw [hc4_ell]
    have g1 := (T.classDeg_pSet_singSet ha hab (i := c) (by omega) s0).2
    have g2 := (T.classDeg_pSet_singSet ha hab (i := T.nP - 1) (by omega) s0).2
    rw [hsp_end] at g2
    have hsum : 2 * (T.sp s0 c).toNat + 2 * (!T.sp s0 c).toNat = 2 := by
      cases T.sp s0 c <;> rfl
    rw [← hsum]
    exact classDeg_union_right hdisj_c4 g1 g2
  have hd_cm1 : classDeg T.toGraph (T.pSet (c - 1)) (T.c4 T.ell) =
      some (1 + 2 * (T.sp s0 c).toNat) := by
    rw [hc4_ell]
    have g1 : classDeg T.toGraph (T.pSet (c - 1)) (T.pSet c) = some 1 :=
      T.classDeg_pSet_consec ha hab (by omega) (by omega) (Or.inl (by omega))
    have g2 : classDeg T.toGraph (T.pSet (c - 1)) (T.pSet (T.nP - 1)) =
        some (2 * (T.sp s0 c).toNat) := by
      have h := T.classDeg_pSet_k22 ha hab (i := c - 1) (j := T.nP - 1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rwa [hk22_end] at h
    exact classDeg_union_right hdisj_c4 g1 g2
  have hne_2 : (2 : ℕ) ≠ 1 + 2 * (T.sp s0 c).toNat := by cases T.sp s0 c <;> decide
  obtain ⟨hs_mid, hπ_mid⟩ := hs_q.symm.next hM_mem (union_comm _ _)
    (T.pSet_disjoint_singSet _ _).symm hd_s0 hd_cm1 hne_2 (fun X hX hXne ↦ by
      rw [hπ_q] at hX
      simp only [LRTemplate.c6FwdPart, show T.a - T.ell = c from rfl, show c - 1 = d from rfl,
        show min T.ell (d - 1) = lp from rfl, reduceCtorEq, ↓reduceIte, empty_union, Nat.sub_self,
        range_zero, image_empty, union_empty, ht1_cond, and_self, ↓reduceDIte, mem_union,
        mem_image, mem_filter, mem_range, mem_Icc, zero_le, mem_singleton] at hX
      rcases hX with (⟨j, ⟨hj, hcond⟩, rfl⟩ | ⟨i, hi, rfl⟩) | hMeq
      · rw [hc4_ell]
        have k1 := hk22_other j hj c (by omega) (by omega)
        have k2 := hk22_other j hj (T.nP - 1) (by omega) (by omega)
        have g1 := T.classDeg_pSet_k22 ha hab (i := j) (j := c)
          hj (by omega) (by omega) (by omega) (by omega)
        have g2 := T.classDeg_pSet_k22 ha hab (i := j) (j := T.nP - 1)
          hj (by omega) (by omega) (by omega) (by omega)
        rw [k1, Bool.toNat_false, mul_zero] at g1
        rw [k2, Bool.toNat_false, mul_zero] at g2
        exact isBalancedWrt_of_classDeg_some (classDeg_union_right hdisj_c4 g1 g2)
      · by_cases hi0 : i = 0
        · subst hi0; simp only [Nat.sub_zero]; rw [hc4_ell]
          have kcb : T.k22 c (T.nP - 1) = false :=
            hk22_other c (by omega) (T.nP - 1) (by omega) (by omega)
          have g1 : classDeg T.toGraph (T.pSet c) (T.pSet c ∪ T.pSet (T.nP - 1)) =
              some ((T.intr c).toNat + 0) :=
            classDeg_union_right hdisj_c4 (T.classDeg_pSet_self ha hab (i := c) (by omega))
              (by
                have h := T.classDeg_pSet_k22 ha hab (i := c) (j := T.nP - 1)
                  (by omega) (by omega) (by omega) (by omega) (by omega)
                rwa [kcb, Bool.toNat_false, mul_zero] at h)
          have g2 : classDeg T.toGraph (T.pSet (T.nP - 1)) (T.pSet c ∪ T.pSet (T.nP - 1)) =
              some ((T.intr c).toNat + 0) := by
            rw [hintr_end, add_comm _ 0]
            refine classDeg_union_right hdisj_c4 ?_
              (T.classDeg_pSet_self ha hab (i := T.nP - 1) (by omega))
            have h := T.classDeg_pSet_k22 ha hab (i := T.nP - 1) (j := c)
              (by omega) (by omega) (by omega) (by omega) (by omega)
            rwa [T.k22_symm, kcb, Bool.toNat_false, mul_zero] at h
          exact isBalancedWrt_of_classDeg_some (classDeg_union_left g1 g2)
        · rw [hc4_ell]
          by_cases hi1 : i = 1
          · subst hi1
            have g1 : classDeg T.toGraph (T.pSet (T.a - (T.ell - 1)))
                (T.pSet c ∪ T.pSet (T.nP - 1)) = some (1 + 0) :=
              classDeg_union_right hdisj_c4
                (T.classDeg_pSet_consec ha hab (by omega) (by omega) (Or.inr (by omega)))
                (by
                  have h := T.classDeg_pSet_k22 ha hab (i := T.a - (T.ell - 1))
                    (j := T.nP - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
                  rwa [hk22_other _ (by omega) _ (by omega) (by omega),
                    Bool.toNat_false, mul_zero] at h)
            have g2 : classDeg T.toGraph (T.pSet (T.b + (T.ell - 1)))
                (T.pSet c ∪ T.pSet (T.nP - 1)) = some (0 + 1) :=
              classDeg_union_right hdisj_c4
                (by
                  have h := T.classDeg_pSet_k22 ha hab (i := T.b + (T.ell - 1)) (j := c)
                    (by omega) (by omega) (by omega) (by omega) (by omega)
                  rwa [hk22_other _ (by omega) _ (by omega) (by omega),
                    Bool.toNat_false, mul_zero] at h)
                (T.classDeg_pSet_consec ha hab (by omega) (by omega) (Or.inl (by omega)))
            exact isBalancedWrt_of_classDeg_some (classDeg_union_left g1 g2)
          · have g1 : classDeg T.toGraph (T.pSet (T.a - (T.ell - i)))
                (T.pSet c ∪ T.pSet (T.nP - 1)) = some (0 + 0) :=
              classDeg_union_right hdisj_c4
                (by
                  have h := T.classDeg_pSet_k22 ha hab (i := T.a - (T.ell - i)) (j := c)
                    (by omega) (by omega) (by omega) (by omega) (by omega)
                  rwa [hk22_other _ (by omega) _ (by omega) (by omega),
                    Bool.toNat_false, mul_zero] at h)
                (by
                  have h := T.classDeg_pSet_k22 ha hab (i := T.a - (T.ell - i))
                    (j := T.nP - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
                  rwa [hk22_other _ (by omega) _ (by omega) (by omega),
                    Bool.toNat_false, mul_zero] at h)
            have g2 : classDeg T.toGraph (T.pSet (T.b + (T.ell - i)))
                (T.pSet c ∪ T.pSet (T.nP - 1)) = some (0 + 0) :=
              classDeg_union_right hdisj_c4
                (by
                  have h := T.classDeg_pSet_k22 ha hab (i := T.b + (T.ell - i)) (j := c)
                    (by omega) (by omega) (by omega) (by omega) (by omega)
                  rwa [hk22_other _ (by omega) _ (by omega) (by omega),
                    Bool.toNat_false, mul_zero] at h)
                (by
                  have h := T.classDeg_pSet_k22 ha hab (i := T.b + (T.ell - i))
                    (j := T.nP - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
                  rwa [hk22_other _ (by omega) _ (by omega) (by omega),
                    Bool.toNat_false, mul_zero] at h)
            exact isBalancedWrt_of_classDeg_some (classDeg_union_left g1 g2)
      · exact absurd hMeq hXne)
  -- Step B (`q + 1 = p - ell - 1 → p - ell`): pivot `A₀ = singSet s0`, splitting `c4 ell` into
  -- `pSet c` and `pSet (b + ell)`.
  have hc4_not_M : T.c4 T.ell ≠ T.pSet (c - 1) ∪ T.singSet s0 := fun e ↦ by
    have hc' := congrArg Finset.card e
    rw [hc4_ell, card_union_of_disjoint hdisj_c4, T.card_pSet (by omega), T.card_pSet (by omega),
      card_union_of_disjoint (T.pSet_disjoint_singSet _ _), T.card_pSet (by omega),
      T.card_singSet] at hc'; omega
  have hc4_mem : T.c4 T.ell ∈ colorPartition T.toGraph (q + 1) := by
    rw [hπ_mid]; refine mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨hc4_not_M, ?_⟩))
    rw [hπ_q]; refine mem_union_left _ <| mem_union_left _ <| mem_union_right _ ?_
    exact mem_image.2 ⟨0, mem_Icc.2 ⟨by omega, by omega⟩, by simp⟩
  have hd_c : classDeg T.toGraph (T.pSet c) (T.singSet s0) = some (T.sp s0 c).toNat :=
    (T.classDeg_pSet_singSet ha hab (i := c) (by omega) s0).1
  have hd_b : classDeg T.toGraph (T.pSet (T.b + T.ell)) (T.singSet s0) =
      some (!T.sp s0 c).toNat := by
    rw [hbl, ← hsp_end]
    exact (T.classDeg_pSet_singSet ha hab (i := T.nP - 1) (by omega) s0).1
  have hne_sp : (T.sp s0 c).toNat ≠ (!T.sp s0 c).toNat := by cases T.sp s0 c <;> decide
  have hdisj_c4' : Disjoint (T.pSet c) (T.pSet (T.b + T.ell)) := T.pSet_disjoint (by omega)
  obtain ⟨hs_c4, hπ_c4⟩ := hs_mid.next hc4_mem rfl hdisj_c4' hd_c hd_b hne_sp (fun X hX hXne ↦ by
      rw [hπ_mid] at hX
      simp only [mem_insert, mem_erase] at hX
      rcases hX with rfl | rfl | ⟨hX_not_M, hXq⟩
      · exact isBalancedWrt_of_classDeg_some (classDeg_singleton_left _ _)
      · exact isBalancedWrt_of_classDeg_some
          (T.classDeg_pSet_singSet ha hab (i := c - 1) (by omega) s0).1
      · rw [hπ_q] at hXq
        simp only [LRTemplate.c6FwdPart, show T.a - T.ell = c from rfl, show c - 1 = d from rfl,
          show min T.ell (d - 1) = lp from rfl, reduceCtorEq, ↓reduceIte, empty_union,
          Nat.sub_self, range_zero, image_empty, union_empty, ht1_cond, and_self, ↓reduceDIte,
          mem_union, mem_image, mem_filter, mem_range, mem_Icc, zero_le, mem_singleton] at hXq
        rcases hXq with (⟨j, ⟨hj, _⟩, rfl⟩ | ⟨i, hi, rfl⟩) | hMeq
        · exact isBalancedWrt_of_classDeg_some (T.classDeg_pSet_singSet ha hab hj s0).1
        · have hi_pos : 1 ≤ i := by
            by_contra h0; have : i = 0 := by omega
            exact hXne (by simp [this])
          have g1 := (T.classDeg_pSet_singSet ha hab (i := T.a - (T.ell - i)) (by omega) s0).1
          have g2 := (T.classDeg_pSet_singSet ha hab (i := T.b + (T.ell - i)) (by omega) s0).1
          rw [hsp_other _ (by omega) (by omega) (by omega) (by omega) (by omega)] at g1
          rw [hsp_other _ (by omega) (by omega) (by omega) (by omega) (by omega)] at g2
          exact isBalancedWrt_of_classDeg_some (classDeg_union_left g1 g2)
        · exact absurd hMeq hX_not_M)
  have hq2 : q + 1 + 1 = p - T.ell := by dsimp [q]; omega
  rw [hq2] at hs_c4 hπ_c4
  refine T.isLongRefinement_of_step_at_c4_start ha hab hb (by omega)
    (fun i j hi1 hi2 hj1 hj2 ↦ hk22_other i hi2 j hj2 (by omega)) hs_c4 ?_
  rw [hπ_c4, hπ_mid, hπ_q]
  have hc4_card : ∀ k ≤ T.ell, (T.c4 k).card = 4 := fun k hk ↦ by
    simp only [LRTemplate.c4_eq_union]
    rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)]
  have hunivS : (univ : Finset (Fin T.nS)).image T.singSet = {T.singSet s0} := by
    ext S; simp only [mem_image, mem_univ, true_and, mem_singleton]
    refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ ⟨s0, h.symm⟩⟩
    rw [← hs]; congr 1; exact Fin.ext (by have := s.2; dsimp [s0]; omega)
  ext X
  simp only [LRTemplate.c6FwdPart, LRTemplate.c4FwdPart, show T.a - T.ell = c from rfl,
    show c - 1 = d from rfl, show min T.ell (d - 1) = lp from rfl, hunivS, reduceCtorEq,
    ↓reduceIte, empty_union, Nat.sub_self, Nat.sub_zero, range_zero, image_empty, union_empty,
    ht1_cond, and_self, ↓reduceDIte, Nat.add_zero, mem_insert, mem_erase, mem_union,
    mem_singleton, mem_image, mem_filter, mem_range, mem_Icc, zero_le, true_and]
  constructor
  · rintro (rfl | rfl | ⟨hX_nc4, rfl | rfl | ⟨hX_nM, (⟨j, ⟨hj, hcond⟩, rfl⟩ |
        ⟨i, hi, rfl⟩) | hMeq⟩⟩)
    · exact Or.inl (Or.inr ⟨c, ⟨by omega, Or.inl le_rfl⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨T.b + T.ell, ⟨by omega, Or.inr (Or.inr le_rfl)⟩, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨c - 1, ⟨by omega, Or.inl (by omega)⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩)
    · have hi_pos : 1 ≤ i := by
        by_contra h0; have : i = 0 := by omega
        exact hX_nc4 (by simp [this])
      exact Or.inr ⟨T.ell - i, by omega, rfl⟩
    · exact absurd hMeq hX_nM
  · rintro ((rfl | ⟨j, ⟨hj, hcond⟩, rfl⟩) | ⟨k, hk, rfl⟩)
    · right; right; refine ⟨fun e ↦ ?_, Or.inl rfl⟩
      have hc' := congrArg Finset.card e; rw [T.card_singSet, hc4_card T.ell le_rfl] at hc'; omega
    · by_cases hjc : j = c
      · exact Or.inl (hjc ▸ rfl)
      · by_cases hjb : j = T.b + T.ell
        · exact Or.inr (Or.inl (hjb ▸ rfl))
        · by_cases hjcm1 : j = c - 1
          · right; right; refine ⟨fun e ↦ ?_, Or.inr (Or.inl (hjcm1 ▸ rfl))⟩
            have hc' := congrArg Finset.card e
            rw [T.card_pSet hj, hc4_card T.ell le_rfl] at hc'; omega
          · right; right; refine ⟨fun e ↦ ?_, Or.inr (Or.inr ⟨fun e ↦ ?_, Or.inl (Or.inl
              ⟨j, ⟨hj, by omega⟩, rfl⟩)⟩)⟩
            · have hc' := congrArg Finset.card e
              rw [T.card_pSet hj, hc4_card T.ell le_rfl] at hc'; omega
            · have hc' := congrArg Finset.card e
              rw [T.card_pSet hj, card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
                T.card_pSet (by omega), T.card_singSet] at hc'; omega
    · right; right; refine ⟨fun e ↦ ?_, Or.inr (Or.inr ⟨fun e ↦ ?_, Or.inl (Or.inr
        ⟨T.ell - k, by omega, by rw [Nat.sub_sub_self (by omega)]⟩)⟩)⟩
      · obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a - k) (by omega)
        have hx' : x ∈ T.c4 T.ell := e ▸ mem_union_left (T.pSet (T.b + k)) hx
        rcases mem_union.1 hx' with hA | hB
        · exact disjoint_left.1 (T.pSet_disjoint (i := T.a - k) (j := c) (by omega)) hx hA
        · exact disjoint_left.1
            (T.pSet_disjoint (i := T.a - k) (j := T.b + T.ell) (by omega)) hx hB
      · have hc' := congrArg Finset.card e
        rw [hc4_card k (by omega), card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
          T.card_pSet (by omega), T.card_singSet] at hc'; omega

end Papers.arxiv_2510_20802
