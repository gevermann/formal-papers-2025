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


public import Papers.arxiv_2510_20802.ReverseSymmetryEnd
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Interval

/-!
# Reverse-Engineering Long-Refinement Graphs: Second Symmetry and Degree-1 Bound

This module completes Section 4 (`sec:rev-eng`, `main.tex:767-885`) of Sandra Kiefer and T. Devini
de Mel, *A Classification of Long-Refinement Graphs for Colour Refinement* (`arXiv:2510.20802`),
formalizing **Lemma 4.11** (`lem_second_symmetry`), **Corollary 4.12**
(`cor_second_symmetry_neighbours`), **Lemma 4.13** (`lem_value_of_d`), the general-graph transport
of Lemmas 4.7–4.13, and the universal degree-`1` bound `card_degree_one_le_one` under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset PaperLib

/-- The second-symmetry length `ℓ' := min ℓ (d - 1)` (`main.tex:767`). -/
@[expose] def StandardEndData.lp {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) : ℕ :=
  min T.ell (E.d - 1)

theorem StandardEndData.lp_eq_min {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) : E.lp = min T.ell (E.d - 1) := rfl

/-- The optional `3`-vertex class set `M_t` (`∅` for `t = 0`, `{P_{c-1} ∪ S_{s_q}}` for `t = 1`). -/
@[expose] def StandardEndData.mt {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) : Finset (Finset (LRVertex T)) :=
  match E.singQ with
  | none => ∅
  | some s => {T.pSet (E.c - 1) ∪ T.singSet s}

theorem StandardEndData.mt_eq_cases {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) :
    E.mt = match E.singQ with | none => ∅ | some s => {T.pSet (E.c - 1) ∪ T.singSet s} := rfl

/-- Singletons `π^{q(t)}_S` at round `q(t)`. -/
@[expose] def StandardEndData.singAtQ {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) : Finset (Finset (LRVertex T)) :=
  (univ.filter (fun s : Fin T.nS ↦ E.singQ ≠ some s)).image T.singSet

theorem StandardEndData.singAtQ_eq_image {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) :
    E.singAtQ = (univ.filter (fun s : Fin T.nS ↦ E.singQ ≠ some s)).image T.singSet := rfl

/-- **Lemma 4.11** (`lem:second-symmetry`, `main.tex:811-817`) in canonical `LRTemplate`
coordinates, including the split pairs `{P_{d-1-h}, P_{c+h} ∪ P_{nP-1-h}}` and exact cross-`K_{2,2}`
identity. -/
theorem StandardEndData.second_symmetry {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) :
    (∀ h ≤ E.lp,
      1 ≤ E.q - h - 1 ∧
      IsSplitPair T.toGraph (E.q - h) (T.pSet (E.d - 1 - h)) (T.c4 (T.ell - h)) ∧
      (∃ hlt : (E.q - h - 1) + 1 < Fintype.card (LRVertex T),
        splitClass hT.isLR (E.q - h - 1) hlt = T.c6 E.d E.c h) ∧
      colorPartition T.toGraph (E.q - h - 1) =
        E.singAtQ ∪ ((Ioc h T.ell).image (fun i ↦ T.c4 (T.ell - i))) ∪
        ((Iic h).image (T.c6 E.d E.c)) ∪
        (((range T.nP).filter (fun i ↦ i + h + 1 < E.d ∨ (T.a < i ∧ i < T.b))).image T.pSet) ∪
        E.mt) ∧
    (∀ h < E.lp,
      T.k22 (E.d - 1 - h) (E.c + h + 1) = T.k22 (E.c + h) (T.nP - 2 - h) ∧
      T.k22 (E.d - 2 - h) (E.c + h) = T.k22 (E.c + h) (T.nP - 2 - h)) := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hlp : E.lp ≤ T.ell ∧ E.lp ≤ E.d - 1 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hca : E.c + T.ell = T.a := by
    have := E.hc_eq; have := E.hd_eq; have := E.hd_pos; have := hT.first_symmetry_end.1; omega
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hd_pos := E.hd_pos
  have hdc : E.d + E.t = E.c := by have := E.hd_eq; have := E.ht; omega
  have hl42 : T.l42 = T.ell := hT.first_symmetry_end.2.1
  obtain ⟨hfn1, _⟩ := hT.first_symmetry_neighbours
  have hq_bound : ∀ h ≤ E.lp, 1 ≤ E.q - h - 1 := fun h hh ↦ by
    have hq := E.hq_eq; have hp := hT.pairRound_eq; have ht := E.ht; have hq2 := E.hq_ge2
    have hnS_t : E.t ≤ T.nS := by
      rcases ht with h0 | h1
      · omega
      · obtain ⟨s, _⟩ := E.hsingQ.2 h1; have := Fin.pos s; omega
    simp only [LRTemplate.ell_eq_sub] at *; omega
  have hlt_card : ∀ h ≤ E.lp, (E.q - h - 1) + 1 < Fintype.card (LRVertex T) := fun h hh ↦ by
    have hq := E.hq_eq; have hp := hT.pairRound_eq; rw [T.card_vertex]; omega
  have hc4_eq_cn : ∀ i ≤ T.ell, T.c4 (T.ell - i) = T.pSet (E.c + i) ∪ T.pSet (T.nP - 1 - i) := by
    intro i hi; simp only [LRTemplate.c4_eq_union]
    rw [show T.a - (T.ell - i) = E.c + i by omega, show T.b + (T.ell - i) = T.nP - 1 - i by omega]
  have hcard_c4 : ∀ i ≤ T.ell, (T.c4 (T.ell - i)).card = 4 := fun i hi ↦ by
    rw [hc4_eq_cn i hi, card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega)]
  have hcard_c6 : ∀ i ≤ E.lp, (T.c6 E.d E.c i).card = 6 := fun i hi ↦ by
    have hil : i ≤ T.ell ∧ i ≤ E.d - 1 :=
      ⟨hi.trans (min_le_left _ _), hi.trans (min_le_right _ _)⟩
    have hdp := E.hd_pos
    simp only [LRTemplate.c6_eq_union]
    rw [card_union_of_disjoint (disjoint_union_right.2
        ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
      card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega), T.card_pSet (by omega)]
  have hcard_mt : ∀ M ∈ E.mt, M.card = 3 := by
    intro M hM; dsimp [StandardEndData.mt] at hM
    cases hs : E.singQ <;> simp only [hs, notMem_empty, mem_singleton] at hM
    subst hM; have ht1 := (E.ht1_spec _ hs).1
    rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
      T.card_pSet (by omega), T.card_singSet]
  have hc4_inj : ∀ i j, i ≤ T.ell → j ≤ T.ell → T.c4 (T.ell - i) = T.c4 (T.ell - j) → i = j := by
    intro i j hi hj he; by_contra hne
    rw [hc4_eq_cn i hi, hc4_eq_cn j hj] at he
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := E.c + i) (by omega)
    rcases mem_union.1 (he ▸ mem_union_left _ hx) with h1 | h2
    · exact disjoint_left.1 (T.pSet_disjoint (i := E.c + i) (j := E.c + j) (by omega)) hx h1
    · exact disjoint_left.1 (T.pSet_disjoint (i := E.c + i) (j := T.nP - 1 - j) (by omega)) hx h2
  have hmain : ∀ (h : ℕ) (hh : h ≤ E.lp),
      IsSplitPair T.toGraph (E.q - h) (T.pSet (E.d - 1 - h)) (T.c4 (T.ell - h)) ∧
      splitClass hT.isLR (E.q - h - 1) (hlt_card h hh) = T.c6 E.d E.c h ∧
      colorPartition T.toGraph (E.q - h - 1) =
        E.singAtQ ∪ ((Ioc h T.ell).image (fun i ↦ T.c4 (T.ell - i))) ∪
        ((Iic h).image (T.c6 E.d E.c)) ∪
        (((range T.nP).filter (fun i ↦ i + h + 1 < E.d ∨ (T.a < i ∧ i < T.b))).image T.pSet) ∪
        E.mt ∧
      (0 < h →
        T.k22 (E.d - h) (E.c + h) = T.k22 (E.c + (h - 1)) (T.nP - 1 - h) ∧
        T.k22 (E.d - 1 - h) (E.c + (h - 1)) = T.k22 (E.c + (h - 1)) (T.nP - 1 - h)) := by
    intro h; induction h with
    | zero =>
      intro hh
      have hsp0 : IsSplitPair T.toGraph (E.q - 0) (T.pSet (E.d - 1 - 0)) (T.c4 (T.ell - 0)) := by
        simpa using E.split_q
      obtain ⟨_, _, _, hC0, _⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
        (by have := hlt_card 0 hh; omega) hsp0
      have hc6_0 : T.pSet (E.d - 1 - 0) ∪ T.c4 (T.ell - 0) = T.c6 E.d E.c 0 := by
        simpa only [Nat.sub_zero, LRTemplate.c6_eq_union, Nat.add_zero] using
          congrArg (T.pSet (E.d - 1) ∪ ·) (hc4_eq_cn 0 (Nat.zero_le _))
      refine ⟨hsp0, hC0.trans hc6_0, ?_, fun h0 ↦ by omega⟩
      simp only [Nat.sub_zero, Nat.add_zero, Iic_zero, image_singleton, E.partition_q_pred,
        StandardEndData.singAtQ]
      congr 1
      · congr 3; ext X; simp only [mem_image, mem_range, mem_Ioc]
        refine ⟨fun ⟨j, hj, hX⟩ ↦ ⟨T.ell - j, ⟨by omega, by omega⟩,
            by rwa [Nat.sub_sub_self (by omega)]⟩,
          fun ⟨i, ⟨hi1, hi2⟩, hX⟩ ↦ ⟨T.ell - i, by omega, hX⟩⟩
      · dsimp [StandardEndData.mt]
        rcases E with ⟨_, _, _, _, _, _, _, _, _, _, sq, _, _, _, _, _⟩
        cases sq <;> rfl
    | succ h' ih =>
      intro hh
      obtain ⟨hsp_prev, hC_prev, hπ_prev, _⟩ := ih (by omega)
      have hr_eq : E.q - h' - 1 = E.q - (h' + 1) := by have := hq_bound h' (by omega); omega
      have hpos : 0 < E.q - (h' + 1) := by have := hq_bound (h' + 1) hh; omega
      have hr_lt : (E.q - (h' + 1)) + 1 < Fintype.card (LRVertex T) :=
        hr_eq ▸ hlt_card h' (by omega)
      have hCr : splitClass hT.isLR (E.q - (h' + 1)) hr_lt = T.c6 E.d E.c h' := by
        convert hC_prev using 2
      have hπr := hr_eq ▸ hπ_prev
      let ip := E.d - 1 - (h' + 1); let jp := E.d - 1 - h'
      have hA_mem : T.pSet ip ∈ colorPartition T.toGraph (E.q - (h' + 1)) := by
        rw [hπr]; exact mem_union_left _ <| mem_union_right _ <|
          mem_image.2 ⟨ip, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
      have hB_mem : T.c4 (T.ell - (h' + 1)) ∈ colorPartition T.toGraph (E.q - (h' + 1)) := by
        rw [hπr]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_union_right _ <| mem_image.2 ⟨h' + 1, mem_Ioc.2 ⟨by omega, by omega⟩, rfl⟩
      -- Degrees of `P jp` and `c4 (ell - h')` into `P ip` and `c4 (ell - (h'+1))`.
      have hkp_A : T.k22 ip (E.c + h') = T.k22 ip (T.nP - 1 - h') := by
        have hps := (hfn1 (T.ell - (h' + 1)) (by omega))
        -- `c4 (ell - h')` at index `m = ell - h'`: if `m < ell` use `hfn1`; if `m = ell` (`h' =
        -- 0`),
        -- use direct balance of `c4 ell ∈ π^{q}` wrt `P ip ∈ π^{q - 1}`!
        have hbal : IsBalancedWrt T.toGraph (T.c4 (T.ell - h')) (T.pSet ip) := by
          have hc4_m : T.c4 (T.ell - h') ∈ colorPartition T.toGraph (E.q - h') :=
            (splitClass_eq_union_of_isSplitPair hT.isLR
              (by simpa [show (E.q - (h' + 1)) + 1 = E.q - h' by omega] using hr_lt)
              (by simpa [show (E.q - (h' + 1)) + 1 = E.q - h' by omega] using hsp_prev)).2.1
          exact isBalancedWrt_of_mem_succ
            (by simpa [show (E.q - (h' + 1)) + 1 = E.q - h' by omega] using hc4_m) hA_mem
        rw [hc4_eq_cn h' (by omega)] at hbal
        have g1 := T.classDeg_pSet_k22 ha2 hab (i := E.c + h') (j := ip)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have g2 := T.classDeg_pSet_k22 ha2 hab (i := T.nP - 1 - h') (j := ip)
          (by omega) (by omega) (by omega) (by omega) (by omega)
        have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right g1 g2
        rw [T.k22_symm ip, T.k22_symm ip]
        cases b1 : T.k22 (E.c + h') ip <;> cases b2 : T.k22 (T.nP - 1 - h') ip <;>
          simp [b1, b2] at he ⊢
      have hkp_B : T.k22 jp (E.c + (h' + 1)) = T.k22 jp (T.nP - 1 - (h' + 1)) := by
        have hps := (hfn1 (T.ell - (h' + 1)) (by omega)).2.2.2.2.2.2.1 jp
          (by omega) (by omega) (by omega) (by omega)
        simpa [show T.a - (T.ell - (h' + 1)) = E.c + (h' + 1) by omega,
          show T.b + (T.ell - (h' + 1)) = T.nP - 1 - (h' + 1) by omega] using hps
      have d1A : classDeg T.toGraph (T.pSet jp) (T.pSet ip) = some 1 :=
        T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega))
      have d2A : classDeg T.toGraph (T.c4 (T.ell - h')) (T.pSet ip) =
          some (2 * (T.k22 ip (E.c + h')).toNat) := by
        rw [hc4_eq_cn h' (by omega)]
        apply classDeg_union_left
        · rw [T.k22_symm ip]
          exact T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [hkp_A, T.k22_symm ip]
          exact T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega)
      have d1B : classDeg T.toGraph (T.pSet jp) (T.c4 (T.ell - (h' + 1))) =
          some (4 * (T.k22 jp (E.c + (h' + 1))).toNat) := by
        rw [hc4_eq_cn (h' + 1) (by omega),
          show 4 * (T.k22 jp (E.c + (h' + 1))).toNat =
            2 * (T.k22 jp (E.c + (h' + 1))).toNat +
            2 * (T.k22 jp (T.nP - 1 - (h' + 1))).toNat by rw [hkp_B]; omega]
        exact classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
      have d2B : classDeg T.toGraph (T.c4 (T.ell - h')) (T.c4 (T.ell - (h' + 1))) =
          some (1 + 2 * (T.k22 (E.c + h') (T.nP - 1 - (h' + 1))).toNat) := by
        have hf := (hfn1 (T.ell - (h' + 1)) (by omega)).2.2.1
        have hcross_eq := hT.first_symmetry.2 (T.ell - (h' + 1)) (by omega)
        rw [show T.ell - (h' + 1) + 1 = T.ell - h' by omega] at hf
        rw [hcross_eq] at hf
        simpa [show T.a - (T.ell - (h' + 1)) - 1 = E.c + h' by omega,
          show T.b + (T.ell - (h' + 1)) = T.nP - 1 - (h' + 1) by omega] using hf
      have hsub_c6 : T.pSet jp ⊆ splitClass hT.isLR (E.q - (h' + 1)) hr_lt ∧
          T.c4 (T.ell - h') ⊆ splitClass hT.isLR (E.q - (h' + 1)) hr_lt := by
        rw [hCr, hc4_eq_cn h' (by omega)]; exact ⟨subset_union_left, subset_union_right⟩
      have huA := isUnbalancedWrt_of_subsets hsub_c6.1 hsub_c6.2 d1A d2A (by omega)
      have huB := isUnbalancedWrt_of_subsets hsub_c6.1 hsub_c6.2 d1B d2B (by omega)
      have hneAB : T.pSet ip ≠ T.c4 (T.ell - (h' + 1)) := fun e ↦ by
        have hc := congrArg Finset.card e
        rw [T.card_pSet (by omega), hcard_c4 (h' + 1) (by omega)] at hc; omega
      have hsp := (isSplitPair_of_two_unbalanced hT.isLR hpos hr_lt hA_mem hB_mem hneAB huA huB).1
      have heod := (equal_opposite_deg_diff hT.isLR hpos hr_lt hsp
        (by simpa [show (E.q - (h' + 1)) + 1 = E.q - h' by omega] using hsp_prev) d1A d1B d2A d2B).1
      have hkeq : T.k22 jp (E.c + (h' + 1)) = T.k22 (E.c + h') (T.nP - 1 - (h' + 1)) ∧
          T.k22 ip (E.c + h') = T.k22 (E.c + h') (T.nP - 1 - (h' + 1)) := by
        cases b1 : T.k22 jp (E.c + (h' + 1)) <;> cases b2 : T.k22 ip (E.c + h') <;>
          cases b3 : T.k22 (E.c + h') (T.nP - 1 - (h' + 1)) <;> simp [b1, b2, b3] at heod ⊢
      obtain ⟨_, _, _, hCn, hπn⟩ :=
        splitClass_eq_union_of_isSplitPair hT.isLR (by have := hlt_card (h' + 1) hh; omega) hsp
      have hc6_new : T.pSet ip ∪ T.c4 (T.ell - (h' + 1)) = T.c6 E.d E.c (h' + 1) := by
        rw [hc4_eq_cn (h' + 1) (by omega)]; rfl
      refine ⟨hsp, hCn.trans hc6_new, ?_, fun _ ↦ by
        simpa [jp, ip, show E.d - (h' + 1) = E.d - 1 - h' by omega] using hkeq⟩
      rw [hπn, hπr, hc6_new]
      ext X; simp only [mem_insert, mem_erase, mem_union, mem_image, mem_Ioc, mem_Iic,
        mem_filter, mem_range]
      constructor
      · rintro (rfl | ⟨hnc4, hnp, ((((hS | ⟨i, ⟨hi1, hi2⟩, rfl⟩) | ⟨i, hi, rfl⟩) |
            ⟨j, ⟨hj, hcond⟩, rfl⟩) | hM)⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨h' + 1, le_rfl, rfl⟩))
        · exact Or.inl (Or.inl (Or.inl (Or.inl hS)))
        · have : i ≠ h' + 1 := fun e ↦ hnc4 (e ▸ rfl)
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, ⟨by omega, hi2⟩, rfl⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩))
        · have : j ≠ ip := fun e ↦ hnp (e ▸ rfl)
          exact Or.inl (Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩)
        · exact Or.inr hM
      · rintro (((((hS | ⟨i, ⟨hi1, hi2⟩, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨j, ⟨hj, hcond⟩, rfl⟩) | hM))
        · obtain ⟨s, _, rfl⟩ := mem_image.1 hS
          right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inl (Or.inl (Or.inl (Or.inl hS)))⟩
          · have hc := congrArg Finset.card e
            rw [T.card_singSet, hcard_c4 (h' + 1) (by omega)] at hc; omega
          · have hc := congrArg Finset.card e
            rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
        · right; refine ⟨fun e ↦ by have := hc4_inj i (h' + 1) hi2 (by omega) e; omega,
            fun e ↦ by
              have hc := congrArg Finset.card e
              rw [hcard_c4 i hi2, T.card_pSet (by omega)] at hc; omega,
            Or.inl (Or.inl (Or.inl (Or.inr ⟨i, ⟨by omega, hi2⟩, rfl⟩)))⟩
        · by_cases hie : i = h' + 1
          · exact Or.inl (hie ▸ rfl)
          · right; refine ⟨fun e ↦ ?_, fun e ↦ ?_,
              Or.inl (Or.inl (Or.inr ⟨i, by omega, rfl⟩))⟩
            · have hc := congrArg Finset.card e
              rw [hcard_c6 i (by omega), hcard_c4 (h' + 1) (by omega)] at hc; omega
            · have hc := congrArg Finset.card e
              rw [hcard_c6 i (by omega), T.card_pSet (by omega)] at hc; omega
        · right; refine ⟨fun e ↦ by
              have hc := congrArg Finset.card e
              rw [T.card_pSet hj, hcard_c4 (h' + 1) (by omega)] at hc; omega,
            fun e ↦ by have := T.pSet_inj hj (by omega) e; omega,
            Or.inl (Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩)⟩
        · have hc3 := hcard_mt X hM
          right; refine ⟨fun e ↦ ?_, fun e ↦ ?_, Or.inr hM⟩
          · have hc := congrArg Finset.card e
            rw [hc3, hcard_c4 (h' + 1) (by omega)] at hc; omega
          · have hc := congrArg Finset.card e
            rw [hc3, T.card_pSet (by omega)] at hc; omega
  refine ⟨fun h hh ↦ ⟨hq_bound h hh, (hmain h hh).1, ⟨hlt_card h hh, (hmain h hh).2.1⟩,
      (hmain h hh).2.2.1⟩, fun h hh ↦ ?_⟩
  have hk := (hmain (h + 1) hh).2.2.2 (Nat.succ_pos h)
  simpa [show E.d - (h + 1) = E.d - 1 - h by omega,
    show E.d - 1 - (h + 1) = E.d - 2 - h by omega,
    show T.nP - 1 - (h + 1) = T.nP - 2 - h by omega, Nat.add_assoc] using hk

private lemma classDeg_pair_c4_far {T : LRTemplate} (ha : 2 ≤ T.a) (hab : T.a < T.b)
    {u c1 c2 : ℕ} (hu : u < T.nP) (hc1 : c1 < T.nP) (hc2 : c2 < T.nP) (hne : c1 ≠ c2)
    (nc1 : ¬ (u ≤ c1 + 1 ∧ c1 ≤ u + 1)) (n01 : ¬ (u = 0 ∧ (c1 = T.a ∨ c1 = T.b)))
    (n11 : ¬ (c1 = 0 ∧ (u = T.a ∨ u = T.b)))
    (nc2 : ¬ (u ≤ c2 + 1 ∧ c2 ≤ u + 1)) (n02 : ¬ (u = 0 ∧ (c2 = T.a ∨ c2 = T.b)))
    (n12 : ¬ (c2 = 0 ∧ (u = T.a ∨ u = T.b)))
    (hk : T.k22 u c1 = T.k22 u c2) :
    classDeg T.toGraph (T.pSet u) (T.pSet c1 ∪ T.pSet c2) = some (4 * (T.k22 u c1).toNat) ∧
    classDeg T.toGraph (T.pSet c1 ∪ T.pSet c2) (T.pSet u) = some (2 * (T.k22 u c1).toNat) := by
  refine ⟨?_, ?_⟩
  · rw [show 4 * (T.k22 u c1).toNat = 2 * (T.k22 u c1).toNat + 2 * (T.k22 u c2).toNat by
      rw [hk]; omega]
    exact classDeg_union_right (T.pSet_disjoint hne)
      (T.classDeg_pSet_k22 ha hab hu hc1 nc1 n01 n11)
      (T.classDeg_pSet_k22 ha hab hu hc2 nc2 n02 n12)
  · apply classDeg_union_left
    · rw [T.k22_symm u]
      exact T.classDeg_pSet_k22 ha hab hc1 hu (by omega) n11 n01
    · rw [hk, T.k22_symm u]
      exact T.classDeg_pSet_k22 ha hab hc2 hu (by omega) n12 n02

private lemma second_symmetry_pair_c4 {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) (i k : ℕ) (hk : k ≤ T.ell) (hi : i < T.nP)
    (hcond : i + 1 < E.c + k ∨ (T.a < i ∧ i < T.b))
    (hn0 : ¬ (k = T.ell ∧ i = 0)) (hnmid : ¬ (k = T.ell ∧ T.b = T.a + 2 ∧ i = T.a + 1)) :
    T.k22 i (E.c + k) = T.k22 i (T.nP - 1 - k) := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hca : E.c + T.ell = T.a := by have := E.hc_eq; have := hT.first_symmetry_end.1; omega
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hd_pos := E.hd_pos
  have hdc : E.d + E.t = E.c := by have := E.hd_eq; have := E.ht; omega
  have hl42 : T.l42 = T.ell := hT.first_symmetry_end.2.1
  by_cases hk0 : k = 0
  · subst hk0
    have hbal : IsBalancedWrt T.toGraph (T.c4 T.ell) (T.pSet i) := by
      rcases E.ht with ht0 | ht1
      · have hq1 := (E.second_symmetry.1 0 (Nat.zero_le _)).2.2.1.choose
        have hc4_m := (splitClass_eq_union_of_isSplitPair hT.isLR (by omega)
          (by simpa [show E.q - 1 + 1 = E.q by have := E.hq_ge2; omega] using E.split_q)).2.1
        have hip_m : T.pSet i ∈ colorPartition T.toGraph (E.q - 1) := by
          rw [E.partition_q_pred]; exact mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 hi, by omega⟩, rfl⟩
        exact isBalancedWrt_of_mem_succ
          (by simpa [show E.q - 1 + 1 = E.q by have := E.hq_ge2; omega] using hc4_m) hip_m
      · obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
        have hπq := (E.ht1_spec sq hsq).2.2.2.1
        have hip_m : T.pSet i ∈ colorPartition T.toGraph E.q := by
          rw [hπq]; exact mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 hi, by omega⟩, rfl⟩
        have hc4_m : T.c4 T.ell ∈ colorPartition T.toGraph (E.q + 1) := by
          have hidx : E.q + 1 = pairRound hT.isLR - T.ell - 1 := by
            have := E.hq_eq; have := E.hq_ge2; omega
          rw [hidx, (hT.first_symmetry.1 T.ell (hl42 ▸ le_rfl)).2.2.2]
          exact mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨T.ell, mem_Iic.2 le_rfl, rfl⟩
        exact isBalancedWrt_of_mem_succ hc4_m hip_m
    have hc4_0 : T.c4 T.ell = T.pSet E.c ∪ T.pSet (T.nP - 1) := by
      simp only [LRTemplate.c4_eq_union]; rw [show T.a - T.ell = E.c by omega, hbl]
    rw [hc4_0] at hbal
    have hbd := hT.hb_dist
    have g1 := T.classDeg_pSet_k22 ha2 hab (i := E.c) (j := i)
      (by omega) hi (by omega) (by omega) (by omega)
    have g2 := T.classDeg_pSet_k22 ha2 hab (i := T.nP - 1) (j := i)
      (by omega) hi (by omega) (by omega) (by omega)
    have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right g1 g2
    rw [T.k22_symm i, T.k22_symm i]
    cases b1 : T.k22 E.c i <;> cases b2 : T.k22 (T.nP - 1) i <;> simp [b1, b2] at he ⊢
  · have hps := (hT.first_symmetry_neighbours.1 (T.ell - k) (by rw [hl42]; omega)).2.2.2.2.2.2.1
      i hi (by omega) (by omega) (by omega)
    simpa [show T.a - (T.ell - k) = E.c + k by omega,
      show T.b + (T.ell - k) = T.nP - 1 - k by omega] using hps

private lemma StandardEndData.c4_rev_decomp {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) :
    (2 ≤ T.a ∧ T.a < T.b ∧ T.b < T.nP ∧ E.lp ≤ T.ell ∧ E.lp ≤ E.d - 1 ∧
      E.c + T.ell = T.a ∧ T.b + T.ell = T.nP - 1 ∧ E.d + E.t = E.c) ∧
    (∀ i ≤ T.ell, T.c4 (T.ell - i) = T.pSet (E.c + i) ∪ T.pSet (T.nP - 1 - i)) ∧
    (∀ i ≤ E.lp, T.c6 E.d E.c i = T.pSet (E.d - 1 - i) ∪ T.c4 (T.ell - i)) ∧
    (∀ i ≤ E.lp, Disjoint (T.pSet (E.d - 1 - i)) (T.c4 (T.ell - i))) := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hlp : E.lp ≤ T.ell ∧ E.lp ≤ E.d - 1 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hca : E.c + T.ell = T.a := by have := E.hc_eq; have := hT.first_symmetry_end.1; omega
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hd_pos := E.hd_pos
  have hdc : E.d + E.t = E.c := by have := E.hd_eq; have := E.ht; omega
  have hc4_eq : ∀ i ≤ T.ell, T.c4 (T.ell - i) = T.pSet (E.c + i) ∪ T.pSet (T.nP - 1 - i) := by
    intro i hi; simp only [LRTemplate.c4_eq_union]
    rw [show T.a - (T.ell - i) = E.c + i by omega, show T.b + (T.ell - i) = T.nP - 1 - i by omega]
  exact ⟨⟨ha2, hab, hb, hlp.1, hlp.2, hca, hbl, hdc⟩, hc4_eq,
    fun i hi ↦ by rw [hc4_eq i (by omega)]; rfl, fun i hi ↦ by
      rw [hc4_eq i (by omega)]
      exact disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩⟩

private lemma second_symmetry_consec {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) (h : ℕ) (hh : h < E.lp) :
    let m := 1 + 4 * (T.k22 (E.c + h) (T.nP - 2 - h)).toNat
    (m = 1 ∨ m = 5) ∧
    classDeg T.toGraph (T.c6 E.d E.c h) (T.c6 E.d E.c (h + 1)) = some m ∧
    classDeg T.toGraph (T.c6 E.d E.c (h + 1)) (T.c6 E.d E.c h) = some m := by
  obtain ⟨⟨ha2, hab, hb, hlp1, hlp2, hca, hbl, hdc⟩, hc4_eq, hc6_as, hdisj_c6⟩ := E.c4_rev_decomp
  have hl42 : T.l42 = T.ell := hT.first_symmetry_end.2.1
  obtain ⟨hk1, hk2⟩ := E.second_symmetry.2 h hh
  have hfn1 := hT.first_symmetry_neighbours.1
  let bv := T.k22 (E.c + h) (T.nP - 2 - h)
  have hm15 : 1 + 4 * bv.toNat = 1 ∨ 1 + 4 * bv.toNat = 5 := by cases bv <;> simp
  have hkb1 := second_symmetry_pair_c4 E (E.d - 1 - h) (h + 1) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hkb2 := second_symmetry_pair_c4 E (E.d - 2 - h) h (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have hcross_f := hT.first_symmetry.2 (T.ell - (h + 1)) (by rw [hl42]; omega)
  have hfd1 := classDeg_pair_c4_far ha2 hab (u := E.d - 1 - h) (c1 := E.c + (h + 1))
    (c2 := T.nP - 1 - (h + 1)) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hkb1
  have hfd2 := classDeg_pair_c4_far ha2 hab (u := E.d - 2 - h) (c1 := E.c + h)
    (c2 := T.nP - 1 - h) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hkb2
  have hb1 : T.k22 (E.d - 1 - h) (E.c + (h + 1)) = bv := by
    rw [show E.c + (h + 1) = E.c + h + 1 by omega]; exact hk1
  have hb2 : T.k22 (E.d - 2 - h) (E.c + h) = bv := hk2
  refine ⟨hm15, ?_, ?_⟩
  · rw [hc6_as h (by omega), hc6_as (h + 1) hh]
    apply classDeg_union_left
    · rw [show 1 + 4 * bv.toNat = 1 + 4 * (T.k22 (E.d - 1 - h) (E.c + (h + 1))).toNat by rw [hb1]]
      exact classDeg_union_right (hdisj_c6 (h + 1) hh)
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
        ((hc4_eq (h + 1) (by omega)).symm ▸ hfd1.1)
    · rw [show 1 + 4 * bv.toNat = 2 * bv.toNat + (1 + 2 * bv.toNat) by omega]
      refine classDeg_union_right (hdisj_c6 (h + 1) hh)
        (by rw [hc4_eq h (by omega), show E.d - 1 - (h + 1) = E.d - 2 - h by omega, ← hb2]
            exact hfd2.2) ?_
      have hf := (hfn1 (T.ell - (h + 1)) (by rw [hl42]; omega)).2.2.1
      rw [show T.ell - (h + 1) + 1 = T.ell - h by omega, hcross_f] at hf
      simpa [bv, show T.a - (T.ell - (h + 1)) - 1 = E.c + h by omega,
        show T.b + (T.ell - (h + 1)) = T.nP - 2 - h by omega] using hf
  · rw [hc6_as (h + 1) hh, hc6_as h (by omega)]
    apply classDeg_union_left
    · rw [show E.d - 1 - (h + 1) = E.d - 2 - h by omega, ← hk2]
      exact classDeg_union_right (hdisj_c6 h (by omega))
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
        ((hc4_eq h (by omega)).symm ▸ hfd2.1)
    · rw [show 1 + 4 * bv.toNat = 2 * bv.toNat + (1 + 2 * bv.toNat) by omega]
      refine classDeg_union_right (hdisj_c6 h (by omega))
        (by rw [hc4_eq (h + 1) (by omega), ← hb1]; exact hfd1.2) ?_
      have hf := (hfn1 (T.ell - (h + 1)) (by rw [hl42]; omega)).2.1
      rw [show T.ell - (h + 1) + 1 = T.ell - h by omega, hcross_f] at hf
      simpa [bv, show T.a - (T.ell - (h + 1)) - 1 = E.c + h by omega,
        show T.b + (T.ell - (h + 1)) = T.nP - 2 - h by omega] using hf

private lemma second_symmetry_selfdeg {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) (h : ℕ) (hh : h < E.lp) :
    ∃ s ∈ ({0, 1, 4, 5} : Finset ℕ),
      classDeg T.toGraph (T.c6 E.d E.c h) (T.c6 E.d E.c h) = some s := by
  obtain ⟨⟨ha2, hab, hb, hlp1, hlp2, hca, hbl, hdc⟩, hc4_eq, hc6_as, hdisj_c6⟩ := E.c4_rev_decomp
  have hss := E.second_symmetry.1
  have hidx_s : E.q - h - 2 = E.q - (h + 1) - 1 := by omega
  have hself_m : T.c6 E.d E.c h ∈ colorPartition T.toGraph (E.q - h - 2) := by
    rw [hidx_s, (hss (h + 1) hh).2.2.2]
    exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
      mem_image.2 ⟨h, mem_Iic.2 (by omega), rfl⟩
  have hbal_self : IsBalancedWrt T.toGraph (T.c6 E.d E.c h) (T.c6 E.d E.c h) := by
    have h1 := (hss (h + 1) hh).1
    have hsub : (E.q - h - 2) + 1 = E.q - h - 1 := by omega
    have hm : T.c6 E.d E.c h ∈ colorPartition T.toGraph (E.q - h - 1) := by
      rw [(hss h (by omega)).2.2.2]
      exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨h, mem_Iic.2 le_rfl, rfl⟩
    exact isBalancedWrt_of_mem_succ (hsub ▸ hm) hself_m
  obtain ⟨_, s, hs⟩ := isBalancedWrt_iff.1 hbal_self
  refine ⟨s, ?_, classDeg_eq_some_iff.2 ⟨(T.pSet_nonempty (by omega)).mono subset_union_left, hs⟩⟩
  by_cases h00 : h = 0 ∧ E.t = 0
  · rcases h00 with ⟨rfl, ht0⟩
    obtain ⟨_, hk_c, hi_c⟩ := E.ht0_spec ht0
    have hd_eq_c : E.d = E.c := by omega
    have hd0 : Disjoint (T.pSet (E.c - 1)) (T.pSet E.c ∪ T.pSet (T.nP - 1)) :=
      disjoint_union_right.2 ⟨T.pSet_disjoint (by have := E.hd_pos; omega),
        T.pSet_disjoint (by have := E.hd_pos; omega)⟩
    have g_d : classDeg T.toGraph (T.pSet (E.d - 1 - 0)) (T.c6 E.d E.c 0) =
        some ((T.intr (E.c - 1)).toNat + 1 + 2 * (T.intr E.c).toNat) := by
      rw [hc6_as 0 (by omega), hc4_eq 0 (Nat.zero_le _)]; simp only [Nat.sub_zero, Nat.add_zero]
      rw [hd_eq_c, add_assoc, ← hk_c]
      exact classDeg_union_right hd0 (T.classDeg_pSet_self ha2 hab (by omega))
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega)))
    have g_c : classDeg T.toGraph (T.pSet (E.c + 0)) (T.c6 E.d E.c 0) =
        some (1 + (T.intr E.c).toNat + 2 * (T.k22 E.c (T.nP - 1)).toNat) := by
      rw [hc6_as 0 (by omega), hc4_eq 0 (Nat.zero_le _)]; simp only [Nat.sub_zero, Nat.add_zero]
      rw [hd_eq_c, add_assoc]
      exact classDeg_union_right hd0
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_self ha2 hab (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega)))
    have g_n : classDeg T.toGraph (T.pSet (T.nP - 1 - 0)) (T.c6 E.d E.c 0) =
        some (2 * (T.intr E.c).toNat + 2 * (T.k22 E.c (T.nP - 1)).toNat +
          (!T.intr E.c).toNat) := by
      rw [hc6_as 0 (by omega), hc4_eq 0 (Nat.zero_le _)]; simp only [Nat.sub_zero, Nat.add_zero]
      rw [hd_eq_c, add_assoc, ← hi_c, ← hk_c, T.k22_symm (E.c - 1), T.k22_symm E.c]
      exact classDeg_union_right hd0
        (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_self ha2 hab (by omega)))
    obtain ⟨⟨x1, hx1⟩, f1⟩ := classDeg_eq_some_iff.1 g_d
    obtain ⟨⟨x2, hx2⟩, f2⟩ := classDeg_eq_some_iff.1 g_c
    obtain ⟨⟨x3, hx3⟩, f3⟩ := classDeg_eq_some_iff.1 g_n
    have e1 := (hs x1 (mem_union_left _ hx1)).symm.trans (f1 x1 hx1)
    have e2 := (hs x2 (mem_union_right _ (mem_union_left _ hx2))).symm.trans (f2 x2 hx2)
    have e3 := (hs x3 (mem_union_right _ (mem_union_right _ hx3))).symm.trans (f3 x3 hx3)
    cases b1 : T.intr E.c <;> cases b2 : T.intr (E.c - 1) <;> cases b3 : T.k22 E.c (T.nP - 1) <;>
      simp [b1, b2, b3] at e1 e2 e3 ⊢ <;> omega
  · have hkb := second_symmetry_pair_c4 E (E.d - 1 - h) h (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have hfd := classDeg_pair_c4_far ha2 hab (u := E.d - 1 - h) (c1 := E.c + h)
      (c2 := T.nP - 1 - h) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hkb
    have g_d : classDeg T.toGraph (T.pSet (E.d - 1 - h)) (T.c6 E.d E.c h) =
        some ((T.intr (E.d - 1 - h)).toNat + 4 * (T.k22 (E.d - 1 - h) (E.c + h)).toNat) := by
      rw [hc6_as h (by omega)]
      exact classDeg_union_right (hdisj_c6 h (by omega))
        (T.classDeg_pSet_self ha2 hab (by omega)) ((hc4_eq h (by omega)).symm ▸ hfd.1)
    obtain ⟨⟨x, hx⟩, fx⟩ := classDeg_eq_some_iff.1 g_d
    have es := (hs x (mem_union_left _ hx)).symm.trans (fx x hx)
    cases b1 : T.intr (E.d - 1 - h) <;> cases b2 : T.k22 (E.d - 1 - h) (E.c + h) <;>
      simp [b1, b2] at es ⊢ <;> omega

/-- **Corollary 4.12** (`cor:second-symmetry-neighbours`, `main.tex:824-835`) in canonical
`LRTemplate` coordinates. -/
theorem StandardEndData.second_symmetry_neighbours {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) (h : ℕ) (hh : h < E.lp) :
    (let m := 1 + 4 * (T.k22 (E.c + h) (T.nP - 2 - h)).toNat
     (m = 1 ∨ m = 5) ∧
     classDeg T.toGraph (T.c6 E.d E.c h) (T.c6 E.d E.c (h + 1)) = some m ∧
     classDeg T.toGraph (T.c6 E.d E.c (h + 1)) (T.c6 E.d E.c h) = some m) ∧
    (∃ s ∈ ({0, 1, 4, 5} : Finset ℕ),
      classDeg T.toGraph (T.c6 E.d E.c h) (T.c6 E.d E.c h) = some s) ∧
    (∀ C ∈ colorPartition T.toGraph (E.q - h - 2),
      C ≠ T.c6 E.d E.c (h + 1) → C ≠ T.c6 E.d E.c h →
      (h = 0 → E.t = 1 → ∀ sq, E.singQ = some sq → C ≠ T.pSet (E.c - 1) ∪ T.singSet sq) →
      (0 < h → C ≠ T.c6 E.d E.c (h - 1)) →
      (classDeg T.toGraph (T.c6 E.d E.c h) C = some 0 ∧
        classDeg T.toGraph C (T.c6 E.d E.c h) = some 0) ∨
      (classDeg T.toGraph (T.c6 E.d E.c h) C = some C.card ∧
        classDeg T.toGraph C (T.c6 E.d E.c h) = some 6)) := by
  obtain ⟨⟨ha2, hab, hb, hlp1, hlp2, hca, hbl, hdc⟩, hc4_eq, hc6_as, hdisj_c6⟩ := E.c4_rev_decomp
  have hl42 : T.l42 = T.ell := hT.first_symmetry_end.2.1
  obtain ⟨hss, hsk⟩ := E.second_symmetry
  obtain ⟨hfn1, _⟩ := hT.first_symmetry_neighbours
  have hbal_c6 : ∀ D ∈ colorPartition T.toGraph (E.q - h - 2),
      IsBalancedWrt T.toGraph (T.c6 E.d E.c h) D := fun D hD ↦ by
    have h1 := (hss (h + 1) hh).1
    have hidx : (E.q - h - 2) + 1 = E.q - h - 1 := by omega
    have hm : T.c6 E.d E.c h ∈ colorPartition T.toGraph (E.q - h - 1) := by
      rw [(hss h (by omega)).2.2.2]
      exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨h, mem_Iic.2 le_rfl, rfl⟩
    exact isBalancedWrt_of_mem_succ (hidx ▸ hm) hD
  have hπ2 : colorPartition T.toGraph (E.q - h - 2) =
      E.singAtQ ∪ ((Ioc (h + 1) T.ell).image (fun i ↦ T.c4 (T.ell - i))) ∪
      ((Iic (h + 1)).image (T.c6 E.d E.c)) ∪
      (((range T.nP).filter (fun i ↦ i + (h + 1) + 1 < E.d ∨ (T.a < i ∧ i < T.b))).image T.pSet) ∪
      E.mt := by
    simpa only [Nat.sub_sub] using (hss (h + 1) hh).2.2.2
  have hpair_c4 := second_symmetry_pair_c4 E
  refine ⟨second_symmetry_consec E h hh, second_symmetry_selfdeg E h hh, ?_⟩
  -- Part 3: Eq (eq:deg_sixes), trivial `{0, |C|}` / `{0, 6}` attachment to all other classes.
  · intro C hCm hn_next hn_cur hn_mt hn_prev
    have hbal := hbal_c6 C hCm
    have htriv_of_p : ∀ {m : ℕ} (hm : m ≤ 1),
        classDeg T.toGraph (T.pSet (E.d - 1 - h)) C = some (m * C.card) →
        classDeg T.toGraph C (T.pSet (E.d - 1 - h)) = some (2 * m) →
        (∃ m2, classDeg T.toGraph C (T.c4 (T.ell - h)) = some (4 * m2) ∧
          classDeg T.toGraph (T.c4 (T.ell - h)) C = some (m2 * C.card)) →
        (classDeg T.toGraph (T.c6 E.d E.c h) C = some 0 ∧
          classDeg T.toGraph C (T.c6 E.d E.c h) = some 0) ∨
        (classDeg T.toGraph (T.c6 E.d E.c h) C = some C.card ∧
          classDeg T.toGraph C (T.c6 E.d E.c h) = some 6) := by
      intro m hm g1 r1 ⟨m2, r2, g2⟩
      have hCpos : 0 < C.card := card_pos.2 (nonempty_of_mem_colorPartition hCm)
      rw [hc6_as h (by omega)] at hbal ⊢
      have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right g1 g2
      have hme : m = m2 := Nat.eq_of_mul_eq_mul_right hCpos he
      subst hme
      have gc := classDeg_union_left g1 g2
      have rc := classDeg_union_right (hdisj_c6 h (by omega)) r1 r2
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp [gc, rc]
    have hC4_sing : ∀ s : Fin T.nS, E.singQ ≠ some s →
        T.sp s (E.c + h) = T.sp s (T.nP - 1 - h) := fun s hns ↦ by
      by_cases hh0 : h = 0
      · subst hh0
        have hsm : T.singSet s ∈ colorPartition T.toGraph (E.q - 1) := by
          rw [E.partition_q_pred]; exact mem_union_left _ <| mem_union_left _ <|
            mem_union_left _ <| mem_union_left _ <| mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hns⟩,
              rfl⟩
        have hbc : IsBalancedWrt T.toGraph (T.c4 T.ell) (T.singSet s) := by
          have hc4_m := (splitClass_eq_union_of_isSplitPair hT.isLR
            (by have := (hss 0 (by omega)).2.2.1.choose; omega)
            (by simpa [show E.q - 1 + 1 = E.q by have := E.hq_ge2; omega] using E.split_q)).2.1
          exact isBalancedWrt_of_mem_succ
            (by simpa [show E.q - 1 + 1 = E.q by have := E.hq_ge2; omega] using hc4_m) hsm
        have hc4_0 : T.c4 T.ell = T.pSet E.c ∪ T.pSet (T.nP - 1) := by
          simpa using hc4_eq 0 (Nat.zero_le _)
        rw [hc4_0] at hbc
        have he := eq_of_isBalancedWrt_of_subsets hbc subset_union_left subset_union_right
          (T.classDeg_pSet_singSet ha2 hab (by omega) s).1
          (T.classDeg_pSet_singSet ha2 hab (by omega) s).1
        cases b1 : T.sp s E.c <;> cases b2 : T.sp s (T.nP - 1) <;> simp [b1, b2] at he ⊢
      · simpa [show T.a - (T.ell - h) = E.c + h by omega,
          show T.b + (T.ell - h) = T.nP - 1 - h by omega] using
          (hfn1 (T.ell - h) (by rw [hl42]; omega)).2.2.2.2.2.1 s
    have hCm' := hCm; rw [hπ2] at hCm'
    simp only [mem_union, mem_image, mem_Ioc, mem_Iic, mem_filter, mem_range,
      StandardEndData.singAtQ, mem_univ, true_and] at hCm'
    rcases hCm' with ((((⟨s, hns, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl⟩) | ⟨i, hi, rfl⟩) |
        ⟨j, ⟨hj, hcond⟩, rfl⟩) | hM)
    · apply htriv_of_p (m := (T.sp s (E.d - 1 - h)).toNat) (Bool.toNat_le _)
      · rw [T.card_singSet, mul_one]; exact (T.classDeg_pSet_singSet ha2 hab (by omega) s).1
      · exact (T.classDeg_pSet_singSet ha2 hab (by omega) s).2
      · have hs_eq := hC4_sing s hns
        refine ⟨(T.sp s (E.c + h)).toNat, ?_, ?_⟩
        · rw [hc4_eq h (by omega), show 4 * (T.sp s (E.c + h)).toNat =
            2 * (T.sp s (E.c + h)).toNat + 2 * (T.sp s (T.nP - 1 - h)).toNat by rw [hs_eq]; omega]
          exact classDeg_union_right (T.pSet_disjoint (by omega))
            (T.classDeg_pSet_singSet ha2 hab (by omega) s).2
            (T.classDeg_pSet_singSet ha2 hab (by omega) s).2
        · rw [T.card_singSet, mul_one, hc4_eq h (by omega)]
          exact classDeg_union_left (T.classDeg_pSet_singSet ha2 hab (by omega) s).1
            (hs_eq ▸ (T.classDeg_pSet_singSet ha2 hab (by omega) s).1)
    · have hkd := hpair_c4 (E.d - 1 - h) i hi2 (by omega) (by omega) (by omega) (by omega)
      have hkc := hpair_c4 (E.c + h) i hi2 (by omega) (by omega) (by omega) (by omega)
      have hkn := (hfn1 (T.ell - i) (by rw [hl42]; omega)).2.2.2.2.2.2.1 (T.nP - 1 - h)
        (by omega) (by omega) (by omega) (by omega)
      rw [show T.a - (T.ell - i) = E.c + i by omega,
        show T.b + (T.ell - i) = T.nP - 1 - i by omega] at hkn
      have hfd := classDeg_pair_c4_far ha2 hab (u := E.d - 1 - h) (c1 := E.c + i)
        (c2 := T.nP - 1 - i) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hkd
      have hfc := classDeg_pair_c4_far ha2 hab (u := E.c + h) (c1 := E.c + i)
        (c2 := T.nP - 1 - i) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hkc
      have hfn := classDeg_pair_c4_far ha2 hab (u := T.nP - 1 - h) (c1 := E.c + i)
        (c2 := T.nP - 1 - i) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hkn
      have hgc : classDeg T.toGraph (T.pSet (E.c + h)) (T.c4 (T.ell - i)) = _ :=
        (hc4_eq i hi2).symm ▸ hfc.1
      have hgn : classDeg T.toGraph (T.pSet (T.nP - 1 - h)) (T.c4 (T.ell - i)) = _ :=
        (hc4_eq i hi2).symm ▸ hfn.1
      have hcn_eq : T.k22 (E.c + h) (E.c + i) = T.k22 (T.nP - 1 - h) (E.c + i) := by
        have hsub1 : T.pSet (E.c + h) ⊆ T.c6 E.d E.c h := by
          rw [hc6_as h (by omega), hc4_eq h (by omega)]
          exact subset_union_left.trans subset_union_right
        have hsub2 : T.pSet (T.nP - 1 - h) ⊆ T.c6 E.d E.c h := by
          rw [hc6_as h (by omega), hc4_eq h (by omega)]
          exact subset_union_right.trans subset_union_right
        have he := eq_of_isBalancedWrt_of_subsets hbal hsub1 hsub2 hgc hgn
        cases b1 : T.k22 (E.c + h) (E.c + i) <;> cases b2 : T.k22 (T.nP - 1 - h) (E.c + i) <;>
          simp [b1, b2] at he ⊢
      have r2 : classDeg T.toGraph (T.c4 (T.ell - i)) (T.c4 (T.ell - h)) =
          some (4 * (T.k22 (E.c + h) (E.c + i)).toNat) := by
        rw [hc4_eq i hi2, hc4_eq h (by omega), show 4 * (T.k22 (E.c + h) (E.c + i)).toNat =
          2 * (T.k22 (E.c + h) (E.c + i)).toNat + 2 * (T.k22 (T.nP - 1 - h) (E.c + i)).toNat by
          rw [← hcn_eq]; omega]
        exact classDeg_union_right (T.pSet_disjoint (by omega)) hfc.2 hfn.2
      have g2 : classDeg T.toGraph (T.c4 (T.ell - h)) (T.c4 (T.ell - i)) =
          some ((T.k22 (E.c + h) (E.c + i)).toNat * 4) := by
        rw [Nat.mul_comm, hc4_eq h (by omega)]; exact classDeg_union_left hgc (hcn_eq ▸ hgn)
      have hcard4 : (T.c4 (T.ell - i)).card = 4 := by
        rw [hc4_eq i hi2, card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega)]
      refine htriv_of_p (m := (T.k22 (E.d - 1 - h) (E.c + i)).toNat) (Bool.toNat_le _)
        (by rw [hcard4, Nat.mul_comm, hc4_eq i hi2]; exact hfd.1)
        (by rw [hc4_eq i hi2]; exact hfd.2)
        ⟨(T.k22 (E.c + h) (E.c + i)).toNat, r2, by rwa [hcard4]⟩
    · -- `C = c6 i` with `i + 2 ≤ h`: by strong induction / symmetry at `i < h`!
      have hi2 : i + 2 ≤ h := by
        by_contra hlt
        rcases (by omega : i = h + 1 ∨ i = h ∨ (0 < h ∧ i = h - 1)) with rfl | rfl | ⟨hp, rfl⟩
        · exact hn_next rfl
        · exact hn_cur rfl
        · exact hn_prev hp rfl
      have hcard6 : (T.c6 E.d E.c i).card = 6 := by
        simp only [LRTemplate.c6_eq_union]
        rw [card_union_of_disjoint (disjoint_union_right.2
            ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
          card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega), T.card_pSet (by omega)]
      -- At round `q - i - 2`, both `P (d - 1 - h)` and `c4 (ell - h)` are in `π^{q - i - 2}`,
      -- so `c6 i` is balanced wrt each of them!
      have hbal_i : ∀ D ∈ colorPartition T.toGraph (E.q - i - 2),
          IsBalancedWrt T.toGraph (T.c6 E.d E.c i) D := fun D hD ↦ by
        have h1 := (hss (i + 1) (by omega)).1
        have hm : T.c6 E.d E.c i ∈ colorPartition T.toGraph (E.q - i - 1) := by
          rw [(hss i (by omega)).2.2.2]
          exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨i, mem_Iic.2 le_rfl, rfl⟩
        have hsub_i : E.q - i - 2 + 1 = E.q - i - 1 := by omega
        exact isBalancedWrt_of_mem_succ (hsub_i.symm ▸ hm) hD
      have hidx_i : E.q - i - 2 = E.q - (i + 1) - 1 := by omega
      have hpm_i : T.pSet (E.d - 1 - h) ∈ colorPartition T.toGraph (E.q - i - 2) := by
        rw [hidx_i, (hss (i + 1) (by omega)).2.2.2]
        exact mem_union_left _ <| mem_union_right _ <|
          mem_image.2 ⟨E.d - 1 - h, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
      have hc4m_i : T.c4 (T.ell - h) ∈ colorPartition T.toGraph (E.q - i - 2) := by
        rw [hidx_i, (hss (i + 1) (by omega)).2.2.2]
        exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_union_right _ <| mem_image.2 ⟨h, mem_Ioc.2 ⟨by omega, by omega⟩, rfl⟩
      have hkp_i := hpair_c4 (E.d - 1 - h) i (by omega) (by omega) (by omega) (by omega) (by omega)
      have rp1 := T.classDeg_pSet_k22 ha2 hab (i := E.d - 1 - i) (j := E.d - 1 - h)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      have rp2 : classDeg T.toGraph (T.c4 (T.ell - i)) (T.pSet (E.d - 1 - h)) =
          some (2 * (T.k22 (E.d - 1 - h) (E.c + i)).toNat) := by
        rw [hc4_eq i (by omega)]
        apply classDeg_union_left
        · rw [T.k22_symm (E.d - 1 - h)]
          exact T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [hkp_i, T.k22_symm (E.d - 1 - h)]
          exact T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega)
      have hbi_p := hbal_i _ hpm_i; rw [hc6_as i (by omega)] at hbi_p
      have hep := eq_of_isBalancedWrt_of_subsets hbi_p subset_union_left subset_union_right rp1 rp2
      have hkd_eq : T.k22 (E.d - 1 - h) (E.d - 1 - i) = T.k22 (E.d - 1 - h) (E.c + i) := by
        rw [T.k22_symm (E.d - 1 - h)]
        cases b1 : T.k22 (E.d - 1 - i) (E.d - 1 - h) <;>
          cases b2 : T.k22 (E.d - 1 - h) (E.c + i) <;> simp [b1, b2] at hep ⊢
      have hfd_i := classDeg_pair_c4_far ha2 hab (u := E.d - 1 - h) (c1 := E.c + i)
        (c2 := T.nP - 1 - i) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hkp_i
      have hkc_i := hpair_c4 (E.d - 1 - i) h (by omega) (by omega) (by omega) (by omega) (by omega)
      have hfc_i := classDeg_pair_c4_far ha2 hab (u := E.d - 1 - i) (c1 := E.c + h)
        (c2 := T.nP - 1 - h) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hkc_i
      have hkcc := hpair_c4 (E.c + i) h (by omega) (by omega) (by omega) (by omega) (by omega)
      have hknc := (hfn1 (T.ell - h) (by rw [hl42]; omega)).2.2.2.2.2.2.1 (T.nP - 1 - i)
        (by omega) (by omega) (by omega) (by omega)
      rw [show T.a - (T.ell - h) = E.c + h by omega,
        show T.b + (T.ell - h) = T.nP - 1 - h by omega] at hknc
      have hfcc := classDeg_pair_c4_far ha2 hab (u := E.c + i) (c1 := E.c + h)
        (c2 := T.nP - 1 - h) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hkcc
      have hfnc := classDeg_pair_c4_far ha2 hab (u := T.nP - 1 - i) (c1 := E.c + h)
        (c2 := T.nP - 1 - h) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hknc
      have hbi_c := hbal_i _ hc4m_i
      rw [hc6_as i (by omega), hc4_eq i (by omega), hc4_eq h (by omega)] at hbi_c
      have e_dc := eq_of_isBalancedWrt_of_subsets hbi_c subset_union_left
        (subset_union_left.trans subset_union_right) hfc_i.1 hfcc.1
      have e_dn := eq_of_isBalancedWrt_of_subsets hbi_c subset_union_left
        (subset_union_right.trans subset_union_right) hfc_i.1 hfnc.1
      let m2 := (T.k22 (E.d - 1 - i) (E.c + h)).toNat
      have hm2_c : (T.k22 (E.c + i) (E.c + h)).toNat = m2 := by dsimp [m2]; omega
      have hm2_n : (T.k22 (T.nP - 1 - i) (E.c + h)).toNat = m2 := by dsimp [m2]; omega
      have f1 : classDeg T.toGraph (T.c4 (T.ell - i)) (T.c4 (T.ell - h)) = some (4 * m2) := by
        rw [hc4_eq i (by omega), hc4_eq h (by omega)]
        exact classDeg_union_left (hm2_c ▸ hfcc.1) (hm2_n ▸ hfnc.1)
      have f2 : classDeg T.toGraph (T.c4 (T.ell - h)) (T.c4 (T.ell - i)) = some (4 * m2) := by
        rw [hc4_eq h (by omega), hc4_eq i (by omega), show 4 * m2 = 2 * m2 + 2 * m2 by omega]
        exact classDeg_union_right (T.pSet_disjoint (by omega)) (hm2_c ▸ hfcc.2) (hm2_n ▸ hfnc.2)
      refine htriv_of_p (m := (T.k22 (E.d - 1 - h) (E.c + i)).toNat) (Bool.toNat_le _) ?_ ?_
        ⟨m2, ?_, ?_⟩
      · rw [hcard6, hc6_as i (by omega), show (T.k22 (E.d - 1 - h) (E.c + i)).toNat * 6 =
          2 * (T.k22 (E.d - 1 - h) (E.d - 1 - i)).toNat +
          4 * (T.k22 (E.d - 1 - h) (E.c + i)).toNat by rw [hkd_eq]; omega]
        exact classDeg_union_right (hdisj_c6 i (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          ((hc4_eq i (by omega)).symm ▸ hfd_i.1)
      · rw [hc6_as i (by omega)]
        exact classDeg_union_left (by rw [← hkd_eq, T.k22_symm (E.d - 1 - h)]; exact rp1) rp2
      · rw [hc6_as i (by omega)]
        exact classDeg_union_left ((hc4_eq h (by omega)).symm ▸ hfc_i.1) f1
      · rw [hcard6, hc6_as i (by omega), show m2 * 6 = 2 * m2 + 4 * m2 by omega]
        exact classDeg_union_right (hdisj_c6 i (by omega))
          ((hc4_eq h (by omega)).symm ▸ hfc_i.2) f2
    · have hkj := hpair_c4 j h (by omega) hj (by omega) (by omega) (by omega)
      have hfj := classDeg_pair_c4_far ha2 hab (u := j) (c1 := E.c + h) (c2 := T.nP - 1 - h)
        hj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hkj
      refine htriv_of_p (m := (T.k22 (E.d - 1 - h) j).toNat) (Bool.toNat_le _)
        (by rw [T.card_pSet hj, Nat.mul_comm]
            exact T.classDeg_pSet_k22 ha2 hab (by omega) hj (by omega) (by omega) (by omega))
        (by rw [T.k22_symm (E.d - 1 - h)]
            exact T.classDeg_pSet_k22 ha2 hab hj (by omega) (by omega) (by omega) (by omega))
        ⟨(T.k22 j (E.c + h)).toNat, (hc4_eq h (by omega)).symm ▸ hfj.1,
          by rw [T.card_pSet hj, Nat.mul_comm, hc4_eq h (by omega)]; exact hfj.2⟩
    · dsimp [StandardEndData.mt] at hM
      cases hsq : E.singQ with
      | none => simp only [hsq, notMem_empty] at hM
      | some sq =>
      simp only [hsq, mem_singleton] at hM; subst hM
      have hspec1 := E.ht1_spec sq hsq
      have hh_pos : 0 < h := by
        by_contra h0; exact hn_mt (by omega) hspec1.1 sq hsq rfl
      have hp_in : T.pSet (E.d - 1 - h) ∈ colorPartition T.toGraph (E.q - 1) := by
        rw [E.partition_q_pred]; exact mem_union_left _ <| mem_union_right _ <|
          mem_image.2 ⟨E.d - 1 - h, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
      have hc4_in : T.c4 (T.ell - h) ∈ colorPartition T.toGraph (E.q - 1) := by
        rw [E.partition_q_pred]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_union_right _ <| mem_image.2 ⟨T.ell - h, mem_range.2 (by omega), rfl⟩
      have hcardM : (T.pSet (E.c - 1) ∪ T.singSet sq).card = 3 := by
        rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
          T.card_pSet (by omega), T.card_singSet]
      have hcardP : (T.pSet (E.d - 1 - h)).card = 2 := T.card_pSet (by omega)
      have hcard4 : (T.c4 (T.ell - h)).card = 4 := by
        rw [hc4_eq h (by omega), card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega)]
      have hcard6_0 : (T.c6 E.d E.c 0).card = 6 := by
        simp only [LRTemplate.c6_eq_union]
        have := E.hd_pos
        rw [card_union_of_disjoint (disjoint_union_right.2
            ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
          card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega), T.card_pSet (by omega)]
      have hp_triv := hspec1.2.2.2.2.2.2.2.2.2.2 _ hp_in
        (fun e ↦ by have hc := congrArg Finset.card e; omega)
        (fun e ↦ by have hc := congrArg Finset.card e; omega)
      have hc4_triv := hspec1.2.2.2.2.2.2.2.2.2.2 _ hc4_in
        (fun e ↦ by have hc := congrArg Finset.card e; omega)
        (fun e ↦ by have hc := congrArg Finset.card e; omega)
      obtain ⟨m1, hm1, r1, g1⟩ : ∃ m1 ≤ 1,
          classDeg T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (T.pSet (E.d - 1 - h)) =
            some (2 * m1) ∧
          classDeg T.toGraph (T.pSet (E.d - 1 - h)) (T.pSet (E.c - 1) ∪ T.singSet sq) =
            some (m1 * 3) := by
        rcases hp_triv with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨0, by decide, a, b⟩
        · exact ⟨1, le_rfl, by simpa [hcardP] using a, by simpa using b⟩
      obtain ⟨m2, r2, g2⟩ : ∃ m2,
          classDeg T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (T.c4 (T.ell - h)) =
            some (4 * m2) ∧
          classDeg T.toGraph (T.c4 (T.ell - h)) (T.pSet (E.c - 1) ∪ T.singSet sq) =
            some (m2 * 3) := by
        rcases hc4_triv with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨0, a, b⟩
        · exact ⟨1, by simpa [hcard4] using a, by simpa using b⟩
      exact htriv_of_p hm1 (by simpa [hcardM] using g1) r1 ⟨m2, r2, by simpa [hcardM] using g2⟩

/-- **Lemma 4.13** (`lem:value-of-d`, `main.tex:847-849`) in canonical `LRTemplate` coordinates:
`d ∈ [ℓ, ℓ + 4]` when `b = a + 1`, and `d ∈ [ℓ, ℓ + 2]` when `b = a + 2`. -/
theorem StandardEndData.value_of_d {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) :
    T.ell ≤ E.d ∧ (T.b = T.a + 1 → E.d ≤ T.ell + 4) ∧ (T.b = T.a + 2 → E.d ≤ T.ell + 2) := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hca : E.c + T.ell = T.a := by have := E.hc_eq; have := hT.first_symmetry_end.1; omega
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hd_pos := E.hd_pos
  have hdc : E.d + E.t = E.c := by have := E.hd_eq; have := E.ht; omega
  have hl42 : T.l42 = T.ell := hT.first_symmetry_end.2.1
  obtain ⟨hss, _⟩ := E.second_symmetry
  obtain ⟨hfn1, _⟩ := hT.first_symmetry_neighbours
  have hc4_eq : ∀ i ≤ T.ell, T.c4 (T.ell - i) = T.pSet (E.c + i) ∪ T.pSet (T.nP - 1 - i) := by
    intro i hi; simp only [LRTemplate.c4_eq_union]
    rw [show T.a - (T.ell - i) = E.c + i by omega, show T.b + (T.ell - i) = T.nP - 1 - i by omega]
  have hc6_as : ∀ i ≤ E.lp, T.c6 E.d E.c i = T.pSet (E.d - 1 - i) ∪ T.c4 (T.ell - i) := by
    intro i hi; rw [hc4_eq i (by have : E.lp ≤ T.ell := min_le_left _ _; omega)]; rfl
  -- Part 1: `T.ell ≤ E.d`.
  have hge_l : T.ell ≤ E.d := by
    by_contra hlt
    have hd_pos := E.hd_pos
    have hlp_eq : E.lp = E.d - 1 := min_eq_right (by omega)
    let h := E.d - 1
    have hle : h ≤ E.lp := by omega
    obtain ⟨h1, hsp_next, ⟨hr_lt, hCr⟩, hπr⟩ := hss h hle
    have hr_pos : 0 < E.q - h - 1 := by omega
    have hsub : T.pSet 0 ⊆ splitClass hT.isLR _ hr_lt ∧
        T.c4 (T.ell - h) ⊆ splitClass hT.isLR _ hr_lt := by
      rw [hCr, hc6_as h hle, show E.d - 1 - h = 0 by omega]
      exact ⟨subset_union_left, subset_union_right⟩
    have hc40_m : T.c4 0 ∈ colorPartition T.toGraph (E.q - h - 1) := by
      rw [hπr]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_union_right _ <| mem_image.2 ⟨T.ell, mem_Ioc.2 ⟨by omega, le_rfl⟩, by simp⟩
    have hc4n_m : T.c4 (T.ell - (h + 1)) ∈ colorPartition T.toGraph (E.q - h - 1) := by
      rw [hπr]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_union_right _ <| mem_image.2 ⟨h + 1, mem_Ioc.2 ⟨by omega, by omega⟩, rfl⟩
    have d1A : classDeg T.toGraph (T.pSet 0) (T.c4 0) = some 2 :=
      (T.classDeg_P0_c4_zero ha2 hab hb).1
    have d2A : ∃ b0 : Bool, classDeg T.toGraph (T.c4 (T.ell - h)) (T.c4 0) =
        some (4 * b0.toNat) := by
      have ps0 := (hfn1 0 (by rw [hl42]; omega)).2.2.2.2.2.2.1
      have kc0 := ps0 (E.c + h) (by omega) (by omega) (by omega) (by omega)
      have kn0 := ps0 (T.nP - 1 - h) (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.sub_zero, Nat.add_zero] at kc0 kn0
      have d0 : Disjoint (T.pSet T.a) (T.pSet T.b) := T.pSet_disjoint (by omega)
      have gc : classDeg T.toGraph (T.pSet (E.c + h)) (T.c4 0) =
          some (4 * (T.k22 (E.c + h) T.a).toNat) := by
        simp only [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
        rw [show 4 * (T.k22 (E.c + h) T.a).toNat =
          2 * (T.k22 (E.c + h) T.a).toNat + 2 * (T.k22 (E.c + h) T.b).toNat by rw [kc0]; omega]
        exact classDeg_union_right d0
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
      have gn : classDeg T.toGraph (T.pSet (T.nP - 1 - h)) (T.c4 0) =
          some (4 * (T.k22 (T.nP - 1 - h) T.a).toNat) := by
        simp only [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
        rw [show 4 * (T.k22 (T.nP - 1 - h) T.a).toNat =
          2 * (T.k22 (T.nP - 1 - h) T.a).toNat + 2 * (T.k22 (T.nP - 1 - h) T.b).toNat by
          rw [kn0]; omega]
        exact classDeg_union_right d0
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
      have hcm : T.c4 (T.ell - h) ∈ colorPartition T.toGraph ((E.q - h - 1) + 1) :=
        (splitClass_eq_union_of_isSplitPair hT.isLR hr_lt
          (by convert hsp_next using 2; omega)).2.1
      have hbal := isBalancedWrt_of_mem_succ hcm hc40_m
      rw [hc4_eq h (by omega)] at hbal ⊢
      have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right gc gn
      exact ⟨T.k22 (E.c + h) T.a, classDeg_union_left gc (he.symm ▸ gn)⟩
    obtain ⟨b0, d2A⟩ := d2A
    have hkp := (hfn1 (T.ell - (h + 1)) (by rw [hl42]; omega)).2.2.2.2.2.2.1 0
      (by omega) (by have := E.hd_pos; omega) (by have := E.hd_pos; omega)
      (by have := E.hd_pos; omega)
    have d1B : classDeg T.toGraph (T.pSet 0) (T.c4 (T.ell - (h + 1))) =
        some (4 * (T.k22 0 (T.a - (T.ell - (h + 1)))).toNat) := by
      simp only [LRTemplate.c4_eq_union]
      rw [show 4 * (T.k22 0 (T.a - (T.ell - (h + 1)))).toNat =
        2 * (T.k22 0 (T.a - (T.ell - (h + 1)))).toNat +
        2 * (T.k22 0 (T.b + (T.ell - (h + 1)))).toNat by rw [hkp]; omega]
      exact classDeg_union_right (T.pSet_disjoint (by omega))
        (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
        (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
    have d2B := (hfn1 (T.ell - (h + 1)) (by rw [hl42]; omega)).2.2.1
    rw [show T.ell - (h + 1) + 1 = T.ell - h by omega] at d2B
    have huA := isUnbalancedWrt_of_subsets hsub.1 hsub.2 d1A d2A (by omega)
    have huB := isUnbalancedWrt_of_subsets hsub.1 hsub.2 d1B d2B (by omega)
    have hne : T.c4 0 ≠ T.c4 (T.ell - (h + 1)) := fun e ↦ by
      obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a) (by omega)
      have hx' : x ∈ T.c4 (T.ell - (h + 1)) := by rw [← e]; exact mem_union_left _ hx
      rcases mem_union.1 hx' with h1' | h2'
      · exact disjoint_left.1 (T.pSet_disjoint (i := T.a) (j := T.a - (T.ell - (h + 1)))
          (by omega)) hx h1'
      · exact disjoint_left.1 (T.pSet_disjoint (i := T.a) (j := T.b + (T.ell - (h + 1)))
          (by omega)) hx h2'
    have hsp := (isSplitPair_of_two_unbalanced hT.isLR hr_pos hr_lt hc40_m hc4n_m hne huA huB).1
    have hsp_n : IsSplitPair T.toGraph ((E.q - h - 1) + 1) (T.pSet 0) (T.c4 (T.ell - h)) := by
      convert hsp_next using 2 <;> omega
    have heod := (equal_opposite_deg_diff hT.isLR hr_pos hr_lt hsp hsp_n d1A d1B d2A d2B).1
    omega
  -- Common setup for `E.d ≥ T.ell + 3`: `E.lp = T.ell`, `C_{q - ell - 1} = P_{d - 1 - ell} ∪ c4 0`.
  have hhigh : E.d ≥ T.ell + 3 →
      let k := E.d - 1 - T.ell
      ∃ (hr_lt : (E.q - T.ell - 1) + 1 < Fintype.card (LRVertex T)),
        0 < E.q - T.ell - 1 ∧
        T.pSet 0 ∈ colorPartition T.toGraph (E.q - T.ell - 1) ∧
        T.pSet (k - 1) ∈ colorPartition T.toGraph (E.q - T.ell - 1) ∧
        IsUnbalancedWrt T.toGraph (splitClass hT.isLR (E.q - T.ell - 1) hr_lt) (T.pSet 0) ∧
        IsUnbalancedWrt T.toGraph (splitClass hT.isLR (E.q - T.ell - 1) hr_lt) (T.pSet (k - 1)) ∧
        splitClass hT.isLR (E.q - T.ell - 1) hr_lt = T.pSet k ∪ T.c4 0 := by
    intro hd3 k
    have hlp_l : T.ell ≤ E.lp := le_min le_rfl (by omega)
    obtain ⟨h1, _, ⟨hr_lt, hCr⟩, hπr⟩ := hss T.ell hlp_l
    have hc_eq : splitClass hT.isLR (E.q - T.ell - 1) hr_lt = T.pSet k ∪ T.c4 0 := by
      rw [hCr, hc6_as T.ell hlp_l, Nat.sub_self]
    have hp0_m : T.pSet 0 ∈ colorPartition T.toGraph (E.q - T.ell - 1) := by
      rw [hπr]; exact mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
    have hpk_m : T.pSet (k - 1) ∈ colorPartition T.toGraph (E.q - T.ell - 1) := by
      rw [hπr]; exact mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨k - 1, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
    have hsub : T.pSet k ⊆ splitClass hT.isLR _ hr_lt ∧ T.c4 0 ⊆ splitClass hT.isLR _ hr_lt := by
      rw [hc_eq]; exact ⟨subset_union_left, subset_union_right⟩
    have hu0 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR _ hr_lt) (T.pSet 0) :=
      isUnbalancedWrt_of_subsets hsub.1 hsub.2
        (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
        (T.classDeg_P0_c4_zero ha2 hab hb).2 (by omega)
    have hbal_c40 : IsBalancedWrt T.toGraph (T.c4 0) (T.pSet (k - 1)) := by
      have hc40_m : T.c4 0 ∈ colorPartition T.toGraph (E.q - T.ell) := by
        have hsp_l := (hss T.ell hlp_l).2.1; rw [Nat.sub_self] at hsp_l
        exact (splitClass_eq_union_of_isSplitPair hT.isLR
          (by simpa [show (E.q - T.ell - 1) + 1 = E.q - T.ell by omega] using hr_lt)
          (by simpa [show (E.q - T.ell - 1) + 1 = E.q - T.ell by omega] using hsp_l)).2.1
      exact isBalancedWrt_of_mem_succ
        (by simpa [show (E.q - T.ell - 1) + 1 = E.q - T.ell by omega] using hc40_m) hpk_m
    have ga := T.classDeg_pSet_k22 ha2 hab (i := T.a) (j := k - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have gb := T.classDeg_pSet_k22 ha2 hab (i := T.b) (j := k - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have he := eq_of_isBalancedWrt_of_subsets hbal_c40
      (by simp only [LRTemplate.c4_eq_union]; simp)
        (by simp only [LRTemplate.c4_eq_union]; simp) ga gb
    have dc4_k : classDeg T.toGraph (T.c4 0) (T.pSet (k - 1)) =
        some (2 * (T.k22 T.a (k - 1)).toNat) := by
      simp only [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
      exact classDeg_union_left ga (he ▸ gb)
    have huk := isUnbalancedWrt_of_subsets hsub.1 hsub.2
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega))) dc4_k (by omega)
    exact ⟨hr_lt, by omega, hp0_m, hpk_m, hu0, huk, hc_eq⟩
  refine ⟨hge_l, fun hb1 ↦ ?_, fun hb2 ↦ ?_⟩
  -- Part 2: `b = a + 1 → d ≤ ell + 4`.
  · by_contra hgt
    obtain ⟨hr_lt, hr_pos, hp0_m, hpk_m, hu0, huk, hc_eq⟩ := hhigh (by omega)
    let k := E.d - 1 - T.ell
    have hk4 : 4 ≤ k := by omega
    have hlp_l : T.ell ≤ E.lp := le_min le_rfl (by omega)
    have hπr := (hss T.ell hlp_l).2.2.2
    have hsp := (isSplitPair_of_two_unbalanced hT.isLR hr_pos hr_lt hp0_m hpk_m
      (fun e ↦ by have := T.pSet_inj (by omega) (by omega) e; omega) hu0 huk).1
    let r2 := E.q - T.ell - 2
    have hr2_add : r2 + 1 = E.q - T.ell - 1 := by omega
    have hr2_lt : r2 + 1 < Fintype.card (LRVertex T) := by omega
    obtain ⟨_, _, _, hCr2, hπr2⟩ :=
      splitClass_eq_union_of_isSplitPair hT.isLR hr2_lt (hr2_add.symm ▸ hsp)
    rw [Nat.add_sub_cancel, hr2_add] at hπr2
    have hp_in_r2 : ∀ j, 1 ≤ j → j < k - 1 → T.pSet j ∈ colorPartition T.toGraph r2 := by
      intro j hj1 hj2; rw [hπr2]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
          have := T.pSet_inj (by omega) (by omega) e; omega,
        mem_erase.2 ⟨fun e ↦ by have := T.pSet_inj (by omega) (by omega) e; omega, ?_⟩⟩)
      rw [hπr]; exact mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨j, mem_filter.2 ⟨mem_range.2 (by omega), Or.inl (by omega)⟩, rfl⟩
    have hm1 : T.pSet 1 ∈ colorPartition T.toGraph r2 := hp_in_r2 1 le_rfl (by omega)
    have hm2 : T.pSet (k - 2) ∈ colorPartition T.toGraph r2 :=
      hp_in_r2 (k - 2) (by omega) (by omega)
    have hm3 : T.pSet k ∪ T.c4 0 ∈ colorPartition T.toGraph r2 := by
      rw [hπr2]
      have hcard6 : (T.pSet k ∪ T.c4 0).card = 6 := by
        simp only [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
        rw [card_union_of_disjoint (disjoint_union_right.2
            ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
          card_union_of_disjoint (T.pSet_disjoint (by omega)),
          T.card_pSet (by omega), T.card_pSet (by omega), T.card_pSet (by omega)]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; rw [hcard6, T.card_pSet (by omega)] at hc; omega,
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e; rw [hcard6, T.card_pSet (by omega)] at hc; omega,
        hc_eq ▸ (splitClass_spec hT.isLR hr_lt).1⟩⟩)
    have hr2_pos : 0 < r2 := by
      by_contra h0
      have hr20 : r2 = 0 := by omega
      have hcc := card_colorPartition_eq hT.isLR (i := r2) (by omega)
      have h12 : T.pSet 1 ≠ T.pSet (k - 2) := fun e ↦ by
        have := T.pSet_inj (by omega) (by omega) e; omega
      have hle2 : 2 ≤ (colorPartition T.toGraph r2).card := by
        rw [← card_pair h12]
        exact card_le_card fun X hX ↦ by
          simp only [mem_insert, mem_singleton] at hX; rcases hX with rfl | rfl <;> assumption
      omega
    have hsub2 : T.pSet 0 ⊆ splitClass hT.isLR r2 hr2_lt ∧
        T.pSet (k - 1) ⊆ splitClass hT.isLR r2 hr2_lt := by
      have hCr2' : splitClass hT.isLR r2 hr2_lt = T.pSet 0 ∪ T.pSet (k - 1) := by
        convert hCr2 using 2; omega
      rw [hCr2']; exact ⟨subset_union_left, subset_union_right⟩
    have hk_lt : k < T.nP := by omega
    have u1 := isUnbalancedWrt_of_subsets hsub2.1 hsub2.2
      (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
      (T.classDeg_pSet_k22 ha2 hab (i := k - 1) (j := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (by omega)
    have u2 := isUnbalancedWrt_of_subsets hsub2.1 hsub2.2
      (T.classDeg_pSet_k22 ha2 hab (i := 0) (j := k - 2)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (T.classDeg_pSet_consec ha2 hab (i := k - 1) (j := k - 2)
        (by omega) (by omega) (Or.inr (by omega))) (by omega)
    have hdisj_kc4 : Disjoint (T.pSet k) (T.c4 0) := by
      simp only [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
      exact disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
    have g3_0 := classDeg_union_right hdisj_kc4
      (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
      (T.classDeg_P0_c4_zero ha2 hab hb).1
    have g3_k : ∃ m, classDeg T.toGraph (T.pSet (k - 1)) (T.pSet k ∪ T.c4 0) =
        some (1 + 2 * m) := by
      simp only [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
      refine ⟨(T.k22 (k - 1) T.a).toNat + (T.k22 (k - 1) T.b).toNat, ?_⟩
      rw [show 1 + 2 * ((T.k22 (k - 1) T.a).toNat + (T.k22 (k - 1) T.b).toNat) =
        1 + (2 * (T.k22 (k - 1) T.a).toNat + 2 * (T.k22 (k - 1) T.b).toNat) by omega]
      exact classDeg_union_right (by simpa [LRTemplate.c4_eq_union] using hdisj_kc4)
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl (by omega)))
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
          (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega)))
    obtain ⟨m, gm⟩ := g3_k
    have u3 := isUnbalancedWrt_of_subsets hsub2.1 hsub2.2 g3_0 gm (by omega)
    have hcard6 : (T.pSet k ∪ T.c4 0).card = 6 := by
      rw [card_union_of_disjoint hdisj_kc4, T.card_pSet (by omega)]
      simp only [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
      rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
        T.card_pSet (by omega), T.card_pSet (by omega)]
    exact not_three_unbalanced hT.isLR hr2_pos hr2_lt hm1 hm2 hm3
      (fun e ↦ by have := T.pSet_inj (by omega) (by omega) e; omega)
      (fun e ↦ by
        have hc := congrArg Finset.card e
        rw [T.card_pSet (by omega), hcard6] at hc; omega)
      (fun e ↦ by
        have hc := congrArg Finset.card e
        rw [T.card_pSet (by dsimp [k]; omega), hcard6] at hc; omega)
      u1 u2 u3
  -- Part 3: `b = a + 2 → d ≤ ell + 2`.
  · by_contra hgt
    obtain ⟨hr_lt, hr_pos, hp0_m, hpk_m, hu0, huk, hc_eq⟩ := hhigh (by omega)
    let k := E.d - 1 - T.ell
    have hlp_l : T.ell ≤ E.lp := le_min le_rfl (by omega)
    have hmid_m : T.pSet (T.a + 1) ∈ colorPartition T.toGraph (E.q - T.ell - 1) := by
      rw [(hss T.ell hlp_l).2.2.2]; exact mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨T.a +
          1, mem_filter.2 ⟨mem_range.2 (by omega), Or.inr ⟨by omega, by omega⟩⟩, rfl⟩
    have dmid_c4 : classDeg T.toGraph (T.c4 0) (T.pSet (T.a + 1)) = some 1 := by
      simp only [LRTemplate.c4_eq_union, Nat.sub_zero, Nat.add_zero]
      exact classDeg_union_left
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
    have humid : IsUnbalancedWrt T.toGraph (splitClass hT.isLR _ hr_lt) (T.pSet (T.a + 1)) :=
      isUnbalancedWrt_of_subsets (hc_eq ▸ subset_union_left) (hc_eq ▸ subset_union_right)
        (T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega))
        dmid_c4 (by omega)
    exact not_three_unbalanced hT.isLR hr_pos hr_lt hp0_m hpk_m hmid_m
      (fun e ↦ by have := T.pSet_inj (by omega) (by omega) e; omega)
      (fun e ↦ by have := T.pSet_inj (by omega) (by omega) e; omega)
      (fun e ↦ by have := T.pSet_inj (by omega) (by omega) e; omega)
      hu0 huk humid

/-! ### Universal degree-`1` bound and general Section 4.2 theorems on arbitrary `G` -/

/-- In every `ValidLRTemplate`, every pair vertex `(.inl (i, β))` has degree at least `2`. -/
theorem ValidLRTemplate.degree_pair_ge_two {T : LRTemplate} (hT : ValidLRTemplate T)
    (i : Fin T.nP) (β : Bool) :
    2 ≤ T.toGraph.degree (.inl (i, β)) := by
  have hd := T.degree_pair hT.ha2 hT.hab hT.hb_lt i β
  by_cases hi0 : i.1 = 0
  · have := hT.hnP4; split_ifs at hd <;> omega
  · by_cases hil : i.1 + 1 < T.nP
    · split_ifs at hd <;> omega
    · have hie : i.1 = T.nP - 1 := by have := i.2; omega
      by_cases hib : i.1 = T.b
      · split_ifs at hd <;> omega
      · -- `i.1 = nP - 1 > b`, so `T.ell ≥ 1`, and `c4 ell ∈ π^{p - ell - 1}` (`p - ell - 1 ≥ 2`).
        have ⟨hle, hl42, _⟩ := hT.first_symmetry_end
        obtain ⟨hge2, _, _, hπ⟩ := hT.first_symmetry.1 T.l42 le_rfl
        rw [hl42] at hge2 hπ
        have hc4_m : T.c4 T.ell ∈ colorPartition T.toGraph (pairRound hT.isLR - T.ell - 1) := by
          rw [hπ]; exact mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨T.ell, mem_Iic.2 le_rfl, rfl⟩
        let j : Fin T.nP := ⟨T.a - T.ell, by have := hT.ha_lt; omega⟩
        have hjm : (.inl (j, false) : LRVertex T) ∈ T.c4 T.ell :=
          mem_union_left _ (by
            have hjlt' : T.a - T.ell < T.nP := j.2
            simp [LRTemplate.pSet_eq_dite, hjlt', j, LRTemplate.pairSet_eq_pair])
        have him : (.inl (i, β) : LRVertex T) ∈ T.c4 T.ell := by
          have hbl : T.b + T.ell = i.1 := by
            have := hT.hb_lt; simp only [LRTemplate.ell_eq_sub]; omega
          simp only [LRTemplate.c4_eq_union, hbl]; apply mem_union_right
          simp only [LRTemplate.pSet_eq_dite, i.2, ↓reduceDIte, LRTemplate.pairSet_eq_pair]
          cases β <;> simp
        have hdeq := degree_eq_of_mem_colorPartition (by omega) hc4_m him hjm
        have hdj := T.degree_pair hT.ha2 hT.hab hT.hb_lt j false
        have hjlt : j.1 + 1 < T.nP := by have := hT.hab; have := hT.hb_lt; dsimp [j]; omega
        rw [hdeq]; split_ifs at hdj <;> omega

/-! ### Public Section 4.2 theorem statements on general graphs `G : SimpleGraph V` -/

section GeneralSymmetryStatements

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Helper retrieving `tailPair hG ⟨i, hi⟩` for `i < numPairs hG` and `∅` otherwise. -/
@[expose] noncomputable def tailPairAt (hG : IsLongRefinement G) (i : ℕ) : Finset V :=
  if hi : i < numPairs hG then tailPair hG ⟨i, hi⟩ else ∅

private lemma map_pSet_eq_tailPairAt {T : LRTemplate} {e : T.toGraph ≃g G}
    (hG : IsLongRefinement G)
    (hmap : ∀ i : ℕ, (T.pSet i).map e.toEquiv.toEmbedding =
      if hi : i < numPairs hG then tailPair hG ⟨i, hi⟩ else ∅) (i : ℕ) :
    (T.pSet i).map e.toEquiv.toEmbedding = tailPairAt hG i := hmap i

private lemma colorPartition_eq_map_image {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [H.LocallyFinite] (e : H ≃g G) (r : ℕ) :
    colorPartition G r = (colorPartition H r).image (fun C ↦ C.map e.toEquiv.toEmbedding) := by
  have hcancel : ∀ D : Finset V,
      (D.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = D := fun D ↦ by
    ext x; simp only [mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, ⟨z, hz, h1⟩, h2⟩ ↦ by
        have : z = x := by rw [← h2, ← h1]; exact (e.apply_symm_apply z).symm
        exact this ▸ hz,
      fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
  ext D; simp only [mem_image]
  refine ⟨fun hD ↦ ⟨D.map e.symm.toEquiv.toEmbedding,
    (mem_colorPartition_map_iso e r _).1 ((hcancel D).symm ▸ hD), hcancel D⟩, ?_⟩
  rintro ⟨C, hC, rfl⟩
  exact (mem_colorPartition_map_iso e r C).2 hC

private lemma singletonClasses_eq_image {T : LRTemplate} {e : T.toGraph ≃g G}
    (hG : IsLongRefinement G)
    (hmapS : ∀ s : Fin T.nS, (T.singSet s).map e.toEquiv.toEmbedding ∈ singletonClasses hG)
    (hsurjS : ∀ S ∈ singletonClasses hG, ∃ s : Fin T.nS,
      (T.singSet s).map e.toEquiv.toEmbedding = S) :
    (univ.image T.singSet).image (fun C ↦ C.map e.toEquiv.toEmbedding) = singletonClasses hG := by
  ext S; simp only [mem_image, mem_univ, true_and]
  refine ⟨?_, fun hS ↦ by obtain ⟨s, hs⟩ := hsurjS S hS; exact ⟨T.singSet s, ⟨s, rfl⟩, hs⟩⟩
  rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact hmapS s

private lemma splitPair_ab_unique (hG : IsLongRefinement G) {a b a' b' : Fin (numPairs hG)}
    (hab : a.1 < b.1) (hab' : a'.1 < b'.1)
    (h1 : IsSplitPair G (pairRound hG) (tailPair hG a) (tailPair hG b))
    (h2 : IsSplitPair G (pairRound hG) (tailPair hG a') (tailPair hG b')) :
    a.1 = a'.1 ∧ b.1 = b'.1 := by
  have hinj := (tailPair_partition_spec hG).2.2.2.1
  have hp : ({tailPair hG a, tailPair hG b} : Finset _) = {tailPair hG a', tailPair hG b'} :=
    h1.2.2.symm.trans h2.2.2
  have m1 : tailPair hG a = tailPair hG a' ∨ tailPair hG a = tailPair hG b' := by
    have : tailPair hG a ∈ ({tailPair hG a', tailPair hG b'} : Finset _) := by rw [← hp]; simp
    simpa using this
  have m2 : tailPair hG b = tailPair hG a' ∨ tailPair hG b = tailPair hG b' := by
    have : tailPair hG b ∈ ({tailPair hG a', tailPair hG b'} : Finset _) := by rw [← hp]; simp
    simpa using this
  rcases m1.imp (fun h ↦ hinj h) (fun h ↦ hinj h) with rfl | rfl <;>
    rcases m2.imp (fun h ↦ hinj h) (fun h ↦ hinj h) with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | omega

private lemma splitPair_ab_eq_template (hG : IsLongRefinement G)
    {T : LRTemplate} (hT : ValidLRTemplate T) (e : T.toGraph ≃g G)
    (hpT : pairRound hT.isLR = pairRound hG) (hnp_eq : T.nP = numPairs hG)
    (hmapP : ∀ i : ℕ, (T.pSet i).map e.toEquiv.toEmbedding =
      if hi : i < numPairs hG then tailPair hG ⟨i, hi⟩ else ∅)
    {a b : Fin (numPairs hG)} (hab : a.1 < b.1)
    (hsp : IsSplitPair G (pairRound hG) (tailPair hG a) (tailPair hG b)) :
    a.1 = T.a ∧ b.1 = T.b := by
  have hspT_G : IsSplitPair G (pairRound hG)
      (tailPair hG ⟨T.a, hnp_eq ▸ hT.ha_lt⟩) (tailPair hG ⟨T.b, hnp_eq ▸ hT.hb_lt⟩) := by
    refine ⟨hpT ▸ hT.split_p.1, fun he ↦ by
      have h1 := congrArg Fin.val ((tailPair_partition_spec hG).2.2.2.1 he)
      have := hT.hab; simp only at h1; omega, ?_⟩
    ext D; simp only [mem_sdiff, mem_insert, mem_singleton]
    rw [colorPartition_eq_map_image e (pairRound hG),
      colorPartition_eq_map_image e (pairRound hG - 1), ← hpT]
    simp only [mem_image]
    have hma : (T.pSet T.a).map e.toEquiv.toEmbedding = tailPair hG ⟨T.a, hnp_eq ▸ hT.ha_lt⟩ := by
      simpa [hnp_eq ▸ hT.ha_lt] using hmapP T.a
    have hmb : (T.pSet T.b).map e.toEquiv.toEmbedding = tailPair hG ⟨T.b, hnp_eq ▸ hT.hb_lt⟩ := by
      simpa [hnp_eq ▸ hT.hb_lt] using hmapP T.b
    rw [← hma, ← hmb]; constructor
    · rintro ⟨⟨C, hC1, rfl⟩, hC2⟩
      have hsd : C ∈ colorPartition T.toGraph (pairRound hT.isLR) \
          colorPartition T.toGraph (pairRound hT.isLR - 1) :=
        mem_sdiff.2 ⟨hC1, fun hm ↦ hC2 ⟨C, hm, rfl⟩⟩
      rw [hT.split_p.2.2, mem_insert, mem_singleton] at hsd
      exact hsd.imp (congrArg _) (congrArg _)
    · have hsd := hT.split_p.2.2
      rintro (rfl | rfl)
      · have hm : T.pSet T.a ∈ colorPartition T.toGraph (pairRound hT.isLR) \
            colorPartition T.toGraph (pairRound hT.isLR - 1) := by rw [hsd]; simp
        exact ⟨⟨_, (mem_sdiff.1 hm).1, rfl⟩, fun ⟨C, hC, he⟩ ↦
          (mem_sdiff.1 hm).2 (Finset.map_injective _ he ▸ hC)⟩
      · have hm : T.pSet T.b ∈ colorPartition T.toGraph (pairRound hT.isLR) \
            colorPartition T.toGraph (pairRound hT.isLR - 1) := by rw [hsd]; simp
        exact ⟨⟨_, (mem_sdiff.1 hm).1, rfl⟩, fun ⟨C, hC, he⟩ ↦
          (mem_sdiff.1 hm).2 (Finset.map_injective _ he ▸ hC)⟩
  exact splitPair_ab_unique hG hab hT.hab hsp hspT_G

/-- **Lemma 4.7** (`lem:first-symmetry`, `main.tex:642-651`): For every `h ∈ [0, ℓ_{4 → 2}]` where
`ℓ_{4 → 2} = min (n_P - 1 - b) a` (0-indexed), `π^{p - h - 1}` is the exact union of `π^p_S`,
`{P_{a - i} ∪ P_{b + i} | i ∈ [0, h]}`, and `{P_i | i < a - h ∨ a < i < b ∨ b + h < i}`. -/
theorem lem_first_symmetry (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V)
    {a b : Fin (numPairs hG)} (hab : a.1 < b.1)
    (hsp : IsSplitPair G (pairRound hG) (tailPair hG a) (tailPair hG b))
    (h : ℕ) (hh : h ≤ min (numPairs hG - 1 - b.1) a.1) :
    colorPartition G (pairRound hG - h - 1) =
      singletonClasses hG ∪
      (Iic h).image (fun i ↦ tailPairAt hG (a.1 - i) ∪ tailPairAt hG (b.1 + i)) ∪
      ((range (numPairs hG)).filter
        (fun i ↦ i + h < a.1 ∨ (a.1 < i ∧ i < b.1) ∨ b.1 + h < i)).image (tailPairAt hG) := by
  obtain ⟨T, hT, e, hpT, hnpT, hmapP, hmapS, hsurjS⟩ := exists_validLRTemplate hG hcard
  have hnp_eq : T.nP = numPairs hG := hT.numPairs_eq.symm.trans hnpT
  obtain ⟨ha_eq, hb_eq⟩ := splitPair_ab_eq_template hG hT e hpT hnp_eq hmapP hab hsp
  have hh1 : h ≤ numPairs hG - 1 - b.1 := hh.trans (min_le_left _ _)
  have hh2 : h ≤ a.1 := hh.trans (min_le_right _ _)
  have hhT : h ≤ T.l42 := le_min (by omega) (by omega)
  rw [colorPartition_eq_map_image e, ← hpT, (hT.first_symmetry.1 h hhT).2.2.2,
    image_union, image_union, singletonClasses_eq_image hG hmapS hsurjS]
  congr 1
  · congr 1; simp only [image_image, Function.comp_def, LRTemplate.c4_eq_union, map_union,
      map_pSet_eq_tailPairAt hG hmapP, ha_eq, hb_eq]
  · simp only [image_image, Function.comp_def, map_pSet_eq_tailPairAt hG hmapP, ha_eq, hb_eq,
    hnp_eq]

/-- **Lemma 4.8** (`lem:first-symmetry-neighbours`, `main.tex:707-714`): Consecutive `4`-vertex
classes have mutual degree in `{1, 3}`, and each `P_{a-h} ∪ P_{b+h}` (`h < ℓ_{4→2}`) is trivially
attached to every `C ∈ π^{p-h-2} \ {C_{p-h}, C_{p-h-1}, C_{p-h-2}}` (other than `P_{a+1}` when
`h = 0` and `b = a + 2`, where `deg_{P_{a+1}}(P_a ∪ P_b) = 1`). -/
theorem lem_first_symmetry_neighbours (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V)
    {a b : Fin (numPairs hG)} (hab : a.1 < b.1)
    (hsp : IsSplitPair G (pairRound hG) (tailPair hG a) (tailPair hG b))
    (h : ℕ) (hh : h < min (numPairs hG - 1 - b.1) a.1) :
    let C0 := tailPairAt hG (a.1 - h) ∪ tailPairAt hG (b.1 + h)
    let C1 := tailPairAt hG (a.1 - (h + 1)) ∪ tailPairAt hG (b.1 + (h + 1))
    (∃ d ∈ ({1, 3} : Finset ℕ), classDeg G C0 C1 = some d ∧ classDeg G C1 C0 = some d) ∧
    (∀ C ∈ colorPartition G (pairRound hG - h - 2),
      C ≠ (if h = 0 then tailPairAt hG 0
           else tailPairAt hG (a.1 - (h - 1)) ∪ tailPairAt hG (b.1 + (h - 1))) →
      C ≠ C0 → C ≠ C1 → ¬ (h = 0 ∧ b.1 = a.1 + 2 ∧ C = tailPairAt hG (a.1 + 1)) →
      (classDeg G C0 C = some 0 ∧ classDeg G C C0 = some 0) ∨
      (classDeg G C0 C = some C.card ∧ classDeg G C C0 = some 4)) := by
  intro C0 C1
  obtain ⟨T, hT, e, hpT, hnpT, hmapP, _, _⟩ := exists_validLRTemplate hG hcard
  have hnp_eq : T.nP = numPairs hG := hT.numPairs_eq.symm.trans hnpT
  have hma_b : a.1 = T.a ∧ b.1 = T.b :=
    splitPair_ab_eq_template hG hT e hpT hnp_eq hmapP hab hsp
  have hh1 : h < numPairs hG - 1 - b.1 := lt_of_lt_of_le hh (min_le_left _ _)
  have hh2 : h < a.1 := lt_of_lt_of_le hh (min_le_right _ _)
  have hhT : h < T.l42 := lt_min (by omega) (by omega)
  obtain ⟨hfn1, hfn2⟩ := hT.first_symmetry_neighbours
  have hmc4 : ∀ k, (T.c4 k).map e.toEquiv.toEmbedding =
      tailPairAt hG (a.1 - k) ∪ tailPairAt hG (b.1 + k) := fun k ↦ by
    simp [LRTemplate.c4_eq_union, map_union, map_pSet_eq_tailPairAt hG hmapP, hma_b.1, hma_b.2]
  refine ⟨?_, fun C hC hn0 hn1 hn2 hnmid ↦ ?_⟩
  · obtain ⟨hd13, g1, g2, _⟩ := hfn1 h hhT
    refine ⟨1 + 2 * (T.k22 (T.a - h) (T.b + h + 1)).toNat,
      by rcases hd13 with h1 | h3; (· simp [h1]); (· simp [h3]), ?_, ?_⟩
    · rw [show C0 = (T.c4 h).map _ from (hmc4 h).symm,
        show C1 = (T.c4 (h + 1)).map _ from (hmc4 (h + 1)).symm, classDeg_map_iso]; exact g1
    · rw [show C0 = (T.c4 h).map _ from (hmc4 h).symm,
        show C1 = (T.c4 (h + 1)).map _ from (hmc4 (h + 1)).symm, classDeg_map_iso]; exact g2
  · rw [colorPartition_eq_map_image e, ← hpT] at hC
    obtain ⟨D, hDm, rfl⟩ := mem_image.1 hC
    have hr := hfn2 h hhT D hDm
      (fun he ↦ hn0 (by subst he; split_ifs <;> simp [hmc4, map_pSet_eq_tailPairAt hG hmapP]))
      (fun he ↦ hn1 (he ▸ hmc4 h))
      (fun he ↦ hn2 (he ▸ hmc4 (h + 1)))
      (fun ⟨e1, e2, e3⟩ ↦ hnmid ⟨e1, by omega,
        e3 ▸ hma_b.1 ▸ map_pSet_eq_tailPairAt hG hmapP (T.a + 1)⟩)
    rw [show C0 = (T.c4 h).map _ from (hmc4 h).symm, classDeg_map_iso, classDeg_map_iso, card_map]
    exact hr

omit [DecidableEq V] in
/-- **Lemmas 4.9–4.13** (`lem:first-symmetry-end`, `lem:end-neighbours`, `lem:second-symmetry`,
`cor:second-symmetry-neighbours`, `lem:value-of-d`, `main.tex:727-849`) transported to any finite
long-refinement graph `G` with `|V| > 1`: there exists a canonical `ValidLRTemplate T` and an
isomorphism `e : T.toGraph ≃g G` such that `T.ell ≤ T.a`, and either:
* (`StandardEndData T hT`, `t ∈ {0, 1}`, holding automatically whenever `T.ell < T.a` or
  `T.b = T.a + 1`) Lemmas 4.9, 4.10, 4.11, Corollary 4.12, and Lemma 4.13 (`d ∈ [ℓ, ℓ + 4]` for
  `b = a + 1`, `d ∈ [ℓ, ℓ + 2]` for `b = a + 2`) all hold simultaneously, or
* (`ExceptionalEndData T hT`) `T.ell = T.a ≥ 2`, `T.b = T.a + 2`, `T.nP = 2 * T.a + 3`, and
  `C_{p - ℓ - 2} = P_a ∪ P_{a + 1} ∪ P_b`. -/
theorem lem_symmetries_summary (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V) :
    ∃ (T : LRTemplate) (hT : ValidLRTemplate T) (_ : T.toGraph ≃g G),
      T.ell ≤ T.a ∧ T.l42 = T.ell ∧
      ((∃ E : StandardEndData T hT,
          T.ell ≤ E.d ∧ (T.b = T.a + 1 → E.d ≤ T.ell + 4) ∧ (T.b = T.a + 2 → E.d ≤ T.ell + 2)) ∨
        ExceptionalEndData T hT) := by
  classical
  obtain ⟨T, hT, e, _⟩ := exists_validLRTemplate hG hcard
  obtain ⟨hle, hl42, hcases⟩ := hT.first_symmetry_end
  refine ⟨T, hT, e, hle, hl42, ?_⟩
  rcases hcases with hE | hexc
  · obtain ⟨E⟩ := hE; exact Or.inl ⟨E, E.value_of_d⟩
  · exact Or.inr hexc

/-- **Lemma 4.9** (`lem:first-symmetry-end`, `main.tex:727-736`): Sharp trichotomy for `π^{q(t)-1}`
(standard `t = 0`, standard `t = 1`, or exceptional `c = 0, b = a + 2, n_P = 2a + 3`). -/
theorem lem_first_symmetry_end (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V) :
    ∃ (T : LRTemplate) (hT : ValidLRTemplate T) (e : T.toGraph ≃g G),
      pairRound hT.isLR = pairRound hG ∧
      T.ell ≤ T.a ∧
      (Nonempty (StandardEndData T hT) ∨ ExceptionalEndData T hT) ∧
      (∀ i, (T.pSet i).map e.toEquiv.toEmbedding = tailPairAt hG i) := by
  obtain ⟨T, hT, e, hp, _, hmapP, _, _⟩ := exists_validLRTemplate hG hcard
  exact ⟨T, hT, e, hp, hT.first_symmetry_end.1, hT.first_symmetry_end.2.2, hmapP⟩

/-- **Lemma 4.10** (`lem:end-neighbours`, `main.tex:750-758`): For `t = 1` (`singQ = some sq`),
`deg_{C_q}(C_{q-1}) ∈ {1, 2}`, `deg_{C_{q-1}}(C_q) = 2 · deg_{C_q}(C_{q-1}) ∈ {2, 4}`, and `C_q` is
trivially attached to every `C ∈ π^{q-1} \ {C_q, C_{q-1}}`. -/
theorem lem_end_neighbours {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
    (sq : Fin T.nS) (hsq : E.singQ = some sq) :
    let Cq := T.pSet (E.c - 1) ∪ T.singSet sq
    let Cqm1 := T.c6 E.d E.c 0
    (∃ k ∈ ({1, 2} : Finset ℕ),
      classDeg T.toGraph Cqm1 Cq = some k ∧ classDeg T.toGraph Cq Cqm1 = some (2 * k)) ∧
    (∀ C ∈ colorPartition T.toGraph (E.q - 1), C ≠ Cq → C ≠ Cqm1 →
      (classDeg T.toGraph Cq C = some 0 ∧ classDeg T.toGraph C Cq = some 0) ∨
      (classDeg T.toGraph Cq C = some C.card ∧ classDeg T.toGraph C Cq = some 3)) := by
  have hs := E.ht1_spec sq hsq
  refine ⟨⟨1 + (T.sp sq E.c).toNat, by cases T.sp sq E.c <;> decide,
    hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1⟩, hs.2.2.2.2.2.2.2.2.2.2⟩

/-- **Lemma 4.11** (`lem:second-symmetry`, `main.tex:811-817`): Exact formula for
`π^{q(t) - h - 1}` for all `h ∈ [0, ℓ']`. -/
theorem lem_second_symmetry {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
    (h : ℕ) (hh : h ≤ E.lp) :
    colorPartition T.toGraph (E.q - h - 1) =
      E.singAtQ ∪ ((Ioc h T.ell).image (fun i ↦ T.c4 (T.ell - i))) ∪
      ((Iic h).image (T.c6 E.d E.c)) ∪
      (((range T.nP).filter (fun i ↦ i + h + 1 < E.d ∨ (T.a < i ∧ i < T.b))).image T.pSet) ∪
      E.mt :=
  (E.second_symmetry.1 h hh).2.2.2

/-- **Corollary 4.12** (`cor:second-symmetry-neighbours`, `main.tex:824-835`): Degrees between and
within the `6`-vertex classes `C_{q(t) - h - 1}` for `h ∈ [0, ℓ' - 1]`. -/
theorem cor_second_symmetry_neighbours {T : LRTemplate} {hT : ValidLRTemplate T}
    (E : StandardEndData T hT) (h : ℕ) (hh : h < E.lp) :
    (∃ m ∈ ({1, 5} : Finset ℕ),
      classDeg T.toGraph (T.c6 E.d E.c h) (T.c6 E.d E.c (h + 1)) = some m ∧
      classDeg T.toGraph (T.c6 E.d E.c (h + 1)) (T.c6 E.d E.c h) = some m) ∧
    (∃ s ∈ ({0, 1, 4, 5} : Finset ℕ),
      classDeg T.toGraph (T.c6 E.d E.c h) (T.c6 E.d E.c h) = some s) ∧
    (∀ C ∈ colorPartition T.toGraph (E.q - h - 2),
      C ≠ T.c6 E.d E.c (h + 1) → C ≠ T.c6 E.d E.c h →
      (h = 0 → E.t = 1 → ∀ sq, E.singQ = some sq → C ≠ T.pSet (E.c - 1) ∪ T.singSet sq) →
      (0 < h → C ≠ T.c6 E.d E.c (h - 1)) →
      (classDeg T.toGraph (T.c6 E.d E.c h) C = some 0 ∧
        classDeg T.toGraph C (T.c6 E.d E.c h) = some 0) ∨
      (classDeg T.toGraph (T.c6 E.d E.c h) C = some C.card ∧
        classDeg T.toGraph C (T.c6 E.d E.c h) = some 6)) := by
  obtain ⟨⟨hm, g1, g2⟩, hs, htriv⟩ := E.second_symmetry_neighbours h hh
  exact ⟨⟨_, by rcases hm with h1 | h5; (· simp [h1]); (· simp [h5]), g1, g2⟩, hs, htriv⟩

/-- **Lemma 4.13** (`lem:value-of-d`, `main.tex:847-849`): `d ∈ [ℓ, ℓ + 4]` when `b = a + 1`, and
`d ∈ [ℓ, ℓ + 2]` when `b = a + 2`. -/
theorem lem_value_of_d {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT) :
    (T.b = T.a + 1 → T.ell ≤ E.d ∧ E.d ≤ T.ell + 4) ∧
    (T.b = T.a + 2 → T.ell ≤ E.d ∧ E.d ≤ T.ell + 2) :=
  ⟨fun h ↦ ⟨E.value_of_d.1, E.value_of_d.2.1 h⟩,
   fun h ↦ ⟨E.value_of_d.1, E.value_of_d.2.2 h⟩⟩

end GeneralSymmetryStatements

end Papers.arxiv_2510_20802
