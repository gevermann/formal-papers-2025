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


public import Papers.arxiv_2510_20802.MaxDegreeFourDGT14B

/-!
# Section 5 Case `d = ℓ + 1`, Lemma 5.14 Singleton-Partner `ℓ = 0` Refutation

Refutes `E.lp = 0, E.t = 1` in the `d = ℓ + 1, B_{j₀ - 1} = {s}` branch of **Lemma 5.14**
(`main.tex:1408-1480`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT14C1

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

lemma not_mem_pSet_inr_14c (T : LRTemplate) (s : Fin T.nS) (k : ℕ) :
    (.inr s : LRVertex T) ∉ T.pSet k := fun h ↦ by
  simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at h
  split_ifs at h <;> simp at h

/-- Explicit equivalence `Fin n ≃ Fin 2` for a two-element `Fin n` covered by `{a, b}`. -/
def equivFin2 {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (hcov : ∀ x : Fin n, x = a ∨ x = b) : Fin n ≃ Fin 2 where
  toFun x := if x = a then 0 else 1
  invFun i := match i.1 with | 0 => a | _ => b
  left_inv x := by rcases hcov x with rfl | rfl <;> simp [hab.symm]
  right_inv i := by fin_cases i <;> simp [hab.symm]

private lemma l12_triple_Pa1_d1_sing_lp0_no_cross (hd1 : E.d = T.ell + 1)
    (hlp0 : E.lp = 0) (ha_2 : T.a = 2) (hb_4 : T.b = 4) (hnP5 : T.nP = 5) (hc2 : E.c = 2)
    (hj0_ge3 : 3 ≤ E.q - T.ell - 1) (hj0_lt : E.q - T.ell - 1 + 1 < Fintype.card (LRVertex T))
    {s sq : Fin T.nS} (hsq : E.singQ = some sq) (hs_ne_sq : s ≠ sq)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (E.chainClass 0) (T.pSet (T.a + 1)))
    (hch0_eq : E.chainClass 0 = T.pSet 0 ∪ T.c4 0)
    (hsp_other_U : ∀ s' : Fin T.nS, s' ≠ s → E.singQ ≠ some s' →
      T.sp s' 0 = false ∧ T.sp s' T.a = false ∧ T.sp s' T.b = false ∧ T.sp s' (T.a + 1) = false)
    (hM1_bal : ∀ u : Fin T.nS, u ≠ sq →
      T.sp u 1 = T.singEdge sq u ∧
      degInto T.toGraph (T.pSet 1 ∪ T.singSet sq) (.inr u) = 3 * (T.sp u 1).toNat)
    (hπ_j0 : colorPartition T.toGraph (E.q - T.ell - 1) =
      ((E.singAtQ ∪ (Iic E.lp).image E.chainClass) ∪
        ((range T.nP).filter
          (fun i ↦ i + T.ell + 1 < E.d ∨ (T.a < i ∧ i < T.b))).image T.pSet) ∪
        E.mt)
    (hπ_j1 : colorPartition T.toGraph (E.q - T.ell - 1 - 1) =
      insert (E.chainClass 0 ∪ T.pSet (T.a + 1))
        (((colorPartition T.toGraph (E.q - T.ell - 1)).erase (E.chainClass 0)).erase
          (T.pSet (T.a + 1))))
    (hπ_j2 : colorPartition T.toGraph (E.q - T.ell - 1 - 2) =
      insert ((T.pSet 1 ∪ T.singSet sq) ∪ T.singSet s)
        (((colorPartition T.toGraph (E.q - T.ell - 1 - 1)).erase
          (T.pSet 1 ∪ T.singSet sq)).erase (T.singSet s)))
    (hM1s_j2 : (T.pSet 1 ∪ T.singSet sq) ∪ T.singSet s ∈
      colorPartition T.toGraph (E.q - T.ell - 1 - 2))
    {u₁ u₂ : Fin T.nS} (h1s : u₁ ≠ s) (h1q : u₁ ≠ sq) (h2s : u₂ ≠ s) (h2q : u₂ ≠ sq)
    (h12 : u₁ ≠ u₂)
    (hq1 : T.singEdge sq u₁ = true) (hs1 : T.singEdge s u₁ = false)
    (hq2 : T.singEdge sq u₂ = false) (hs2 : T.singEdge s u₂ = true)
    (hsp_j2 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 2) (T.singSet u₁) (T.singSet u₂)) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab
  let j₀ := E.q - T.ell - 1
  let U := E.chainClass 0 ∪ T.pSet (T.a + 1)
  let M1 := T.pSet 1 ∪ T.singSet sq
  have hu12_ne_univ : T.singSet u₁ ∪ T.singSet u₂ ≠ univ := fun e ↦ by
    rcases mem_union.1 (e ▸ mem_univ (.inr s : LRVertex T)) with h1 | h2
    · exact h1s (Sum.inr.inj (mem_singleton.1 h1)).symm
    · exact h2s (Sum.inr.inj (mem_singleton.1 h2)).symm
  have hj0_ge4 : 4 ≤ j₀ := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) (by omega) hsp_j2 with
      ⟨_, hu, _⟩ | ⟨h2, _, _⟩
    · exact absurd hu hu12_ne_univ
    · dsimp [j₀]; omega
  have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j3, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj3_lt (by simpa [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] using hsp_j2)
  rw [Nat.add_sub_cancel, show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hπ_j3
  have hCr_j3' : splitClass hT.isLR (j₀ - 3) hj3_lt = T.singSet u₁ ∪ T.singSet u₂ := by
    convert hCr_j3 using 2; omega
  have hM1s_j3 : M1 ∪ T.singSet s ∈ colorPartition T.toGraph (j₀ - 3) := by
    rw [hπ_j3]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ by
      have hc := congrArg Finset.card e
      have h3 : 3 ≤ (M1 ∪ T.singSet s).card :=
        (show 3 ≤ M1.card by
          rw [card_union_of_disjoint (T.pSet_disjoint_singSet 1 sq), T.card_pSet (by omega),
            T.card_singSet]).trans (card_le_card subset_union_left)
      rw [T.card_singSet] at hc; omega,
      mem_erase.2 ⟨fun e ↦ by
        have hc := congrArg Finset.card e
        have h3 : 3 ≤ (M1 ∪ T.singSet s).card :=
          (show 3 ≤ M1.card by
            rw [card_union_of_disjoint (T.pSet_disjoint_singSet 1 sq), T.card_pSet (by omega),
              T.card_singSet]).trans (card_le_card subset_union_left)
        rw [T.card_singSet] at hc; omega, hM1s_j2⟩⟩)
  have gu1_M1s : classDeg T.toGraph (T.singSet u₁) (M1 ∪ T.singSet s) = some 3 := by
    rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
    have hdisj : Disjoint M1 (T.singSet s) := disjoint_singleton_right.2 fun hm ↦ by
      rcases mem_union.1 hm with hp | hsq'
      · exact not_mem_pSet_inr_14c T s 1 hp
      · exact hs_ne_sq (Sum.inr.inj (mem_singleton.1 hsq'))
    obtain ⟨hbe, hd3⟩ := hM1_bal u₁ h1q
    rw [degInto_union hdisj, hd3, hbe, hq1,
      (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u₁ s)).2
        (.inr u₁) (mem_singleton_self _), (T.singEdge_symm u₁ s).trans hs1]; rfl
  have gu2_M1s : classDeg T.toGraph (T.singSet u₂) (M1 ∪ T.singSet s) = some 1 := by
    rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
    have hdisj : Disjoint M1 (T.singSet s) := disjoint_singleton_right.2 fun hm ↦ by
      rcases mem_union.1 hm with hp | hsq'
      · exact not_mem_pSet_inr_14c T s 1 hp
      · exact hs_ne_sq (Sum.inr.inj (mem_singleton.1 hsq'))
    obtain ⟨hbe, hd3⟩ := hM1_bal u₂ h2q
    rw [degInto_union hdisj, hd3, hbe, hq2,
      (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u₂ s)).2
        (.inr u₂) (mem_singleton_self _), (T.singEdge_symm u₂ s).trans hs2]; rfl
  have hu_M1s : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 3) hj3_lt)
      (M1 ∪ T.singSet s) := by
    rw [hCr_j3']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gu1_M1s gu2_M1s
      (by decide)
  obtain ⟨_, _, A₃, B₃, hsp_j3_raw, hA3m, hB3m, hdisj_3, _, _, _⟩ :=
    splitClass_spec hT.isLR (i := j₀ - 4) (by dsimp [j₀]; omega)
  rw [show (j₀ - 4) + 1 = j₀ - 3 by dsimp [j₀]; omega] at hsp_j3_raw hA3m hB3m
  have hunb3 := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj3_lt).2
    (by dsimp [j₀]; omega) hsp_j3_raw).1
  have hM_in : M1 ∪ T.singSet s = A₃ ∨ M1 ∪ T.singSet s = B₃ := (hunb3 _ hM1s_j3).1 hu_M1s
  obtain ⟨B', hB'm, hsp_j3, hne_B'⟩ :
      ∃ B', B' ∈ colorPartition T.toGraph (j₀ - 3) ∧
        IsSplitPair T.toGraph (j₀ - 3) (M1 ∪ T.singSet s) B' ∧ M1 ∪ T.singSet s ≠ B' := by
    rcases hM_in with rfl | rfl
    · exact ⟨B₃, hB3m, hsp_j3_raw, fun e ↦ Finset.disjoint_left.1 hdisj_3
        (nonempty_of_mem_colorPartition hA3m).choose_spec
        (e ▸ (nonempty_of_mem_colorPartition hA3m).choose_spec)⟩
    · exact ⟨A₃, hA3m, hsp_j3_raw.symm, fun e ↦ Finset.disjoint_left.1 hdisj_3
        (nonempty_of_mem_colorPartition hA3m).choose_spec
        (e.symm ▸ (nonempty_of_mem_colorPartition hA3m).choose_spec)⟩
  have gu1_B' : classDeg T.toGraph (T.singSet u₁) B' = some (degInto T.toGraph B' (.inr u₁)) := by
    rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]
  have gu2_B' : classDeg T.toGraph (T.singSet u₂) B' = some (degInto T.toGraph B' (.inr u₂)) := by
    rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]
  have heq := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj3_lt hsp_j3
    (by simpa [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] using hsp_j2)
    gu1_M1s gu1_B' gu2_M1s gu2_B').1
  rw [hπ_j3] at hB'm
  rcases mem_insert.1 hB'm with rfl | hBe3
  · have hd12 : Disjoint (T.singSet u₁) (T.singSet u₂) :=
      disjoint_singleton.2 (fun e ↦ h12 (Sum.inr.inj e))
    have h1 : degInto T.toGraph (T.singSet u₁ ∪ T.singSet u₂) (.inr u₁) =
        (T.singEdge u₁ u₂).toNat := by
      rw [degInto_union hd12,
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u₁ u₁)).2
          (.inr u₁) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u₁ u₂)).2
          (.inr u₁) (mem_singleton_self _), T.singEdge_irrefl]; simp
    have h2 : degInto T.toGraph (T.singSet u₁ ∪ T.singSet u₂) (.inr u₂) =
        (T.singEdge u₁ u₂).toNat := by
      rw [degInto_union hd12,
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u₂ u₁)).2
          (.inr u₂) (mem_singleton_self _),
        (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u₂ u₂)).2
          (.inr u₂) (mem_singleton_self _), T.singEdge_irrefl, T.singEdge_symm u₂ u₁]; simp
    omega
  · have hB2 := (mem_erase.1 (mem_erase.1 hBe3).2).2
    rw [hπ_j2] at hB2
    rcases mem_insert.1 hB2 with rfl | hBe2
    · exact hne_B' rfl
    · have hB1 := (mem_erase.1 (mem_erase.1 hBe2).2).2
      rw [hπ_j1] at hB1
      rcases mem_insert.1 hB1 with rfl | hBe1
      · have hu2_U : degInto T.toGraph U (.inr u₂) = 0 := by
          have ho := hsp_other_U u₂ h2s (fun e ↦ h2q (Option.some.inj (hsq.symm.trans e)).symm)
          have hdisj : Disjoint (E.chainClass 0) (T.pSet (T.a + 1)) :=
            disjoint_of_mem_colorPartition hsp_j0.mem_left hsp_j0.mem_right hsp_j0.2.1
          rw [degInto_union hdisj, hch0_eq]
          have g1 : degInto T.toGraph (T.pSet 0 ∪ T.c4 0) (.inr u₂) = 0 := by
            simp only [LRTemplate.c4_eq_union]
            simpa [ho.1, ho.2.1, ho.2.2.1] using (classDeg_eq_some_iff.1 (classDeg_union_right
              (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩)
              (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) u₂).2
              (classDeg_union_right (T.pSet_disjoint (by omega))
                (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) u₂).2
                (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) u₂).2))).2
              (.inr u₂) (mem_singleton_self _)
          have g2 : degInto T.toGraph (T.pSet (T.a + 1)) (.inr u₂) = 0 := by
            simpa [ho.2.2.2] using (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) u₂).2).2
              (.inr u₂) (mem_singleton_self _)
          omega
        dsimp [U] at hu2_U; omega
      · have hB0 := (mem_erase.1 (mem_erase.1 hBe1).2).2
        rw [hπ_j0] at hB0
        simp only [hlp0, Iic_zero, image_singleton, StandardEndData.mt_eq_cases, hsq,
          show E.c - 1 = 1 by omega, mem_union] at hB0
        rcases hB0 with ((hSing | hCh0) | hP) | hMt
        · obtain ⟨t, _, rfl⟩ := mem_image.1 hSing
          have := degInto_le_card (G := T.toGraph) (T.singSet t) (.inr u₂)
          rw [T.card_singSet] at this; omega
        · exact (mem_erase.1 (mem_erase.1 hBe1).2).1 (mem_singleton.1 hCh0)
        · obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP
          obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_f; rw [mem_range] at hi_lt
          have hi3 : i = T.a + 1 := by omega
          exact (mem_erase.1 hBe1).1 (hi3 ▸ rfl)
        · exact (mem_erase.1 (mem_erase.1 hBe2).2).1 (mem_singleton.1 hMt)

include hmax in
/-- Refutation of `E.lp = 0, E.t = 1` in the `d = ℓ + 1, B_{j₀ - 1} = {s}` branch of Lemma 5.14. -/
theorem StandardEndData.l12_triple_Pa1_d1_sing_lp0 (hd1 : E.d = T.ell + 1) (hb2 : T.b = T.a + 2)
    (hlp0 : E.lp = 0) (ht1 : E.t = 1) (hstep0 : E.chainStepDeg 0 = 1)
    {s : Fin T.nS} (hs_nq : E.singQ ≠ some s)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (E.chainClass 0) (T.pSet (T.a + 1)))
    (hsp_j1 : IsSplitPair T.toGraph (E.q - T.ell - 1 - 1) (E.chainClass 1) (T.singSet s))
    (hsp_s : T.sp s (T.a + 1) = true ∧ T.sp s 0 = false ∧ T.sp s T.a = false ∧ T.sp s T.b = false)
    (hsp_other_U : ∀ s' : Fin T.nS, s' ≠ s → E.singQ ≠ some s' →
      T.sp s' 0 = false ∧ T.sp s' T.a = false ∧ T.sp s' T.b = false ∧ T.sp s' (T.a + 1) = false) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, _, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have ha_2 : T.a = 2 := by omega
  have hb_4 : T.b = 4 := by omega
  have hnP5 : T.nP = 5 := by omega
  have hc2 : E.c = 2 := by omega
  let j₀ := E.q - T.ell - 1
  let U := E.chainClass 0 ∪ T.pSet (T.a + 1)
  have hch0_eq : E.chainClass 0 = T.pSet 0 ∪ T.c4 0 := by
    simpa [show E.d - 1 - T.ell = 0 by omega] using hchain0
  have hU_no_sing : ∀ u : Fin T.nS, (.inr u : LRVertex T) ∉ U := fun u hm ↦ by
    simp only [U, hch0_eq, LRTemplate.c4_eq_union, mem_union, not_mem_pSet_inr_14c, or_self] at hm
  obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
  have hspec := E.ht1_spec sq hsq
  have hs_ne_sq : s ≠ sq := fun e ↦ hs_nq (e ▸ hsq)
  have hsp_sq2 : T.sp sq 2 = false := by
    cases b : T.sp sq 2
    · rfl
    · simp [StandardEndData.chainStepDeg_eq_ite, hlp0, hsq, hc2, b] at hstep0
  have hsp_sq4 : T.sp sq 4 = true := by
    have := hspec.2.2.2.2.2.1; rw [show T.nP - 1 = 4 by omega, hc2, hsp_sq2] at this; exact this
  have hsp_sq0 : T.sp sq 0 = false := by
    have := hspec.2.2.2.2.2.2.1; rw [show E.d - 1 = 0 by omega, hc2, hsp_sq2] at this; exact this
  have hk14 : T.k22 1 4 = false := by
    have := hspec.2.2.2.2.1
    simpa [show E.c - 1 = 1 by omega, show T.nP - 1 = 4 by omega, hc2, hsp_sq2] using this
  let M1 := T.pSet 1 ∪ T.singSet sq
  have hch1_eq : E.chainClass 1 = M1 := by
    simp [StandardEndData.chainClass_eq_ite, hlp0, show E.c - 1 = 1 by omega, hsq, M1]
  have hM1_bal : ∀ u : Fin T.nS, u ≠ sq →
      T.sp u 1 = T.singEdge sq u ∧
      degInto T.toGraph M1 (.inr u) = 3 * (T.sp u 1).toNat := fun u hne ↦ by
    have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
      rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [M1, show E.c - 1 = 1 by omega])
    have hu_q1 : T.singSet u ∈ colorPartition T.toGraph (E.q - 1) := by
      rw [E.partition_q_pred]
      exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ u,
          fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
    have he := eq_of_isBalancedWrt_of_subsets (isBalancedWrt_of_mem_succ
      (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
        rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hu_q1)
      subset_union_left subset_union_right
      (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) u).1
      (T.classDeg_singSet_singSet ha2 hab sq u)
    have hbe : T.sp u 1 = T.singEdge sq u := by
      cases b1 : T.sp u 1 <;> cases b2 : T.singEdge sq u <;> simp [b1, b2] at he ⊢
    refine ⟨hbe, ?_⟩
    rw [degInto_union (T.pSet_disjoint_singSet 1 sq),
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) u).2).2
        (.inr u) (mem_singleton_self _),
      (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab u sq)).2
        (.inr u) (mem_singleton_self _), T.singEdge_symm u sq, ← hbe]
    cases T.sp u 1 <;> rfl
  -- `sp s 1 = false` and `singEdge sq s = false` (else `deg(s) ≥ 5`!):
  have hsp_s3 : T.sp s 3 = true := by simpa [ha_2] using hsp_s.1
  have hsp_s2 : T.sp s 2 = false := by simpa [ha_2] using hsp_s.2.2.1
  have hsp_s4 : T.sp s 4 = false := by simpa [hb_4] using hsp_s.2.2.2
  have hs_no_M1 : T.sp s 1 = false ∧ T.singEdge sq s = false := by
    obtain ⟨hbe, _⟩ := hM1_bal s hs_ne_sq
    cases b : T.sp s 1
    · exact ⟨rfl, hbe.symm.trans b⟩
    · exfalso
      have hpc : 2 ≤ T.singPairCount s := by
        have hsub : ({1, 3} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s i) := by
          intro i hi; rcases mem_insert.1 hi with rfl | hi'
          · exact mem_filter.2 ⟨mem_range.2 (by omega), b⟩
          · rw [mem_singleton.1 hi']; exact mem_filter.2 ⟨mem_range.2 (by omega), hsp_s3⟩
        have := card_le_card hsub; rw [card_pair (by decide)] at this; exact this
      have hss : 1 ≤ T.singSingCount s :=
        card_pos.2 ⟨sq, mem_filter.2 ⟨mem_univ _, (T.singEdge_symm s sq).trans (hbe.symm.trans b)⟩⟩
      have := T.degree_sing_eq ha2 hab s; have := hmax (.inr s); omega
  have hspc_s1 : T.singPairCount s = 1 := by
    have f : (range T.nP).filter (fun i ↦ T.sp s i) = {3} := by
      ext i; simp only [mem_filter, mem_range, mem_singleton]
      refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_s3⟩⟩
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
      · rw [hsp_s.2.1] at hs; cases hs
      · rw [hs_no_M1.1] at hs; cases hs
      · rw [hsp_s2] at hs; cases hs
      · rfl
      · rw [hsp_s4] at hs; cases hs
    simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
  have hM1s_ne_univ : M1 ∪ T.singSet s ≠ univ := fun e ↦ by
    obtain ⟨x0, hx0⟩ := T.pSet_nonempty (m := 0) (by omega)
    rcases mem_union.1 (e ▸ mem_univ x0) with hM | hs'
    · rcases mem_union.1 hM with hp | hsq'
      · exact Finset.disjoint_left.1 (T.pSet_disjoint (by decide : 0 ≠ 1)) hx0 hp
      · exact not_mem_pSet_inr_14c T sq 0 (mem_singleton.1 hsq' ▸ hx0)
    · exact not_mem_pSet_inr_14c T s 0 (mem_singleton.1 hs' ▸ hx0)
  have hj0_ge2 : 2 ≤ j₀ := by have := hsp_j1.1; dsimp [j₀] at *; omega
  obtain ⟨hj0_ge3, _, hsame_M1s⟩ : 3 ≤ j₀ ∧ M1 ∪ T.singSet s ≠ univ ∧
      ∀ x ∈ M1 ∪ T.singSet s, ∀ y ∈ M1 ∪ T.singSet s, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega)
        (by dsimp [j₀]; omega : j₀ - 1 < Fintype.card (LRVertex T)) (hch1_eq ▸ hsp_j1) with
      ⟨_, hu, _⟩ | ⟨h2, hne, hsame⟩
    · exact absurd hu hM1s_ne_univ
    · exact ⟨by omega, hne, hsame⟩
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, _, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj2_lt (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega, hch1_eq] using hsp_j1)
  rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
  have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = M1 ∪ T.singSet s := by
    convert hCr_j2 using 2; omega
  have hM1s_j2 : M1 ∪ T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) := by
    rw [hπ_j2]; exact mem_insert_self _ _
  have hsing_j2 : ∀ u : Fin T.nS, u ≠ s → u ≠ sq →
      T.singSet u ∈ colorPartition T.toGraph (j₀ - 2) := fun u hns hnq ↦ by
    have hu0 : T.singSet u ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
        mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ u,
          fun e ↦ hnq (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
    have hu1 : T.singSet u ∈ colorPartition T.toGraph (j₀ - 1) := by
      rw [hπ_j1]
      exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ not_mem_pSet_inr_14c T u _
          (by rw [← e]; exact mem_singleton_self _),
        mem_erase.2 ⟨fun e ↦ by
          have hc := congrArg Finset.card e
          have := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
          rw [T.card_singSet] at hc; omega, hu0⟩⟩)
    rw [hπ_j2]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hns (T.singSet_inj e),
      mem_erase.2 ⟨fun e ↦ by
        have := congrArg Finset.card e
        rw [card_union_of_disjoint (T.pSet_disjoint_singSet 1 sq), T.card_pSet (by omega),
          T.card_singSet, T.card_singSet] at this; omega, hu1⟩⟩)
  -- `M1 ∪ {s}` is balanced wrt `U` (`classDeg M1 U = some 2`, `classDeg {s} U = some 2`):
  have gM1_U : classDeg T.toGraph M1 U = some 2 := by
    have hdisj : Disjoint (E.chainClass 0) (T.pSet (T.a + 1)) :=
      disjoint_of_mem_colorPartition hsp_j0.mem_left hsp_j0.mem_right hsp_j0.2.1
    have g1 : classDeg T.toGraph M1 (E.chainClass 0) = some 2 := by
      have hc60 : T.c6 E.d E.c 0 = E.chainClass 0 := by
        simp [StandardEndData.chainClass_eq_ite, hlp0]
      have g := hspec.2.2.2.2.2.2.2.2.2.1
      rw [hc60] at g
      simpa [M1, show E.c - 1 = 1 by omega, hc2, hsp_sq2] using g
    have g2 : classDeg T.toGraph M1 (T.pSet (T.a + 1)) = some 0 := by
      have hPa1_q1 : T.pSet (T.a + 1) ∈ colorPartition T.toGraph (E.q - 1) := by
        rw [E.partition_q_pred]
        exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨T.a + 1,
          mem_filter.2 ⟨mem_range.2 (by omega), Or.inr (by omega)⟩, rfl⟩
      have hch_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := fun k hk ↦ by
        rw [hπ_j0]
        by_cases hkl : k ≤ E.lp
        · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
            mem_image.2 ⟨k, mem_Iic.2 hkl, rfl⟩
        · have hk1 : k = 1 := by omega
          subst hk1; exact mem_union_right _ (by
            simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases, hlp0, hsq])
      have gz := (E.chainClass_end_non_singleton_zero hmax (j := j₀) (by dsimp [j₀]; omega) ht1
        hch_j0 hsp_j0.mem_right
        (fun y hy ↦ by rw [eq_colorClass_of_mem hPa1_q1 hy, T.card_pSet (by omega)])
        (fun e ↦ by
          have hc := congrArg Finset.card e
          have hge := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
          rw [hlp0, T.card_pSet (by omega)] at hc; omega)
        (fun e ↦ by
          have hc := congrArg Finset.card e
          have hge := E.card_chainClass_ge_three (m := 1) (by omega)
          rw [hlp0, T.card_pSet (by omega)] at hc; simp only [zero_add] at hc; omega)).1
      simpa [hlp0, hch1_eq] using gz
    exact classDeg_union_right hdisj g1 g2
  have gs_U : classDeg T.toGraph (T.singSet s) U = some 2 := by
    have hdisj : Disjoint (E.chainClass 0) (T.pSet (T.a + 1)) :=
      disjoint_of_mem_colorPartition hsp_j0.mem_left hsp_j0.mem_right hsp_j0.2.1
    have g1 : classDeg T.toGraph (T.singSet s) (E.chainClass 0) = some 0 := by
      rw [hch0_eq]; simp only [LRTemplate.c4_eq_union]
      simpa [hsp_s.2.1, hsp_s.2.2.1, hsp_s.2.2.2] using classDeg_union_right
        (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩)
        (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s).2
        (classDeg_union_right (T.pSet_disjoint (by omega))
          (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).2
          (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).2)
    have g2 : classDeg T.toGraph (T.singSet s) (T.pSet (T.a + 1)) = some 2 := by
      simpa [hsp_s.1] using (T.classDeg_pSet_singSet ha2 hab (i := T.a + 1) (by omega) s).2
    exact classDeg_union_right hdisj g1 g2
  have hbal_U : IsBalancedWrt T.toGraph (M1 ∪ T.singSet s) U :=
    isBalancedWrt_of_classDeg_some (classDeg_union_left gM1_U gs_U)
  -- Check `M1` internal degree and singleton neighbors: `sp sq 3 = false` (from `gM1_U`)!
  have hsp_sq3 : T.sp sq 3 = false := by
    obtain ⟨x3, hx3⟩ := T.pSet_nonempty (m := 3) (by omega)
    have h0 := (classDeg_eq_some_iff.1 gM1_U).2 (.inr sq) (mem_union_right _ (mem_singleton_self _))
    -- Wait: `gM1_U` is `2`, whereas `degInto P_4 sq = 2`, so `degInto P_3 sq = 0`!
    have h2 : degInto T.toGraph (T.pSet 4) (.inr sq) = 2 := by
      simpa [hsp_sq4] using (classDeg_eq_some_iff.1
        (T.classDeg_pSet_singSet ha2 hab (i := 4) (by omega) sq).2).2
        (.inr sq) (mem_singleton_self _)
    have hdisj34 : Disjoint (T.pSet 4) (T.pSet 3) := T.pSet_disjoint (by decide)
    have hsub4 : T.pSet 4 ⊆ U := by
      rw [show (4 : ℕ) = T.b by omega]
      exact ((show T.pSet T.b ⊆ T.c4 0 from subset_union_right).trans
        (by rw [hch0_eq]; exact subset_union_right)).trans subset_union_left
    have hsub3 : T.pSet 3 ⊆ U := by
      rw [show (3 : ℕ) = T.a + 1 by omega]; exact subset_union_right
    have hsub34 : T.pSet 4 ∪ T.pSet 3 ⊆ U := union_subset hsub4 hsub3
    have hle := degInto_mono (G := T.toGraph) hsub34 (.inr sq)
    rw [degInto_union hdisj34, h2, h0,
      (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 3) (by omega) sq).2).2
        (.inr sq) (mem_singleton_self _)] at hle
    cases b : T.sp sq 3 <;> simp [b] at hle ⊢
  -- Helper: any singleton `u` with `singEdge sq u = true` has `u ≠ sq, u ≠ s`!
  have hsq_edge_ne : ∀ u : Fin T.nS, T.singEdge sq u = true → u ≠ s ∧ u ≠ sq := fun u hse ↦
    ⟨fun e ↦ (by rw [e, hs_no_M1.2] at hse; cases hse),
     fun e ↦ by rw [e, T.singEdge_irrefl] at hse; cases hse⟩
  have hs_edge_ne : ∀ u : Fin T.nS, T.singEdge s u = true → u ≠ s ∧ u ≠ sq := fun u hse ↦
    ⟨fun e ↦ (by rw [e, T.singEdge_irrefl] at hse; cases hse),
     fun e ↦ by rw [e, T.singEdge_symm, hs_no_M1.2] at hse; cases hse⟩
  -- Helper: `classDeg M1 {u} = some (singEdge sq u).toNat` for `u ≠ sq`:
  have gM1_u : ∀ u : Fin T.nS, u ≠ sq →
      classDeg T.toGraph M1 (T.singSet u) = some (T.singEdge sq u).toNat := fun u hne ↦ by
    obtain ⟨hbe, _⟩ := hM1_bal u hne
    exact classDeg_union_left
      (by simpa [hbe] using (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) u).1)
      (T.classDeg_singSet_singSet ha2 hab sq u)
  -- Helper: no `{u₁} ∪ {u₂}` can be a split pair at `j₀ - 2` if `singEdge sq u₁ = true`,
  -- `singEdge s u₁ = false`, `singEdge sq u₂ = false`, `singEdge s u₂ = true`:
  have hno_cross : ∀ u₁ u₂ : Fin T.nS, u₁ ≠ s → u₁ ≠ sq → u₂ ≠ s → u₂ ≠ sq → u₁ ≠ u₂ →
      T.singEdge sq u₁ = true → T.singEdge s u₁ = false →
      T.singEdge sq u₂ = false → T.singEdge s u₂ = true →
      IsSplitPair T.toGraph (j₀ - 2) (T.singSet u₁) (T.singSet u₂) → False :=
    fun _ _ h1s h1q h2s h2q h12 hq1 hs1 hq2 hs2 hsp_j2 ↦
      l12_triple_Pa1_d1_sing_lp0_no_cross E hd1 hlp0 ha_2 hb_4 hnP5 hc2 hj0_ge3 hj0_lt hsq
        hs_ne_sq hsp_j0 hch0_eq hsp_other_U hM1_bal hπ_j0 hπ_j1 hπ_j2 hM1s_j2
        h1s h1q h2s h2q h12 hq1 hs1 hq2 hs2 hsp_j2
  -- Now split on `T.toGraph.degree (.inr s) ∈ {2, 3, 4}`!
  have hd_s_eq : T.toGraph.degree (.inr s) = 2 + T.singSingCount s := by
    have := T.degree_sing_eq ha2 hab s; omega
  have hd_sq_eq : T.toGraph.degree (.inr sq) = T.toGraph.degree (.inr s) :=
    hsame_M1s (.inr sq) (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
      (.inr s) (mem_union_right _ (mem_singleton_self _))
  have hd_s_le4 : T.toGraph.degree (.inr s) ≤ 4 := hmax (.inr s)
  -- Helper: if `M1 ∪ {s}` is balanced wrt every class in `colorPartition (j₀ - 2)`, contradiction!
  have hnot_all_bal : (∀ C ∈ colorPartition T.toGraph (j₀ - 2),
      IsBalancedWrt T.toGraph (M1 ∪ T.singSet s) C) → False := fun hall ↦ by
    obtain ⟨_, _, A₂, B₂, hsp_j2, hA2m, _, _, _, _, _⟩ :=
      splitClass_spec hT.isLR (i := j₀ - 3) (by dsimp [j₀]; omega)
    rw [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hsp_j2 hA2m
    have hu := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj2_lt).2
      (by dsimp [j₀]; omega) hsp_j2).1 A₂ hA2m).2 (Or.inl rfl)
    rw [hCr_j2'] at hu
    exact not_isBalancedWrt_of_isUnbalancedWrt hu (hall A₂ hA2m)
  -- Split on `T.singSingCount s ∈ {0, 1, 2}`!
  have hss_cases : T.singSingCount s = 0 ∨ T.singSingCount s = 1 ∨ T.singSingCount s = 2 := by omega
  rcases hss_cases with hss0 | hss1 | hss2
  · -- **`singSingCount s = 0` (`deg(s) = deg(M1) = 2`)**: `M1 ∪ {s}` balanced wrt everything!
    have hM1_2 : ∀ y ∈ M1, T.toGraph.degree y = 2 := fun y hy ↦ by
      have := hsame_M1s y (mem_union_left _ hy) (.inr s) (mem_union_right _ (mem_singleton_self _))
      omega
    have hM1s_cl_U : ∀ y ∈ M1 ∪ T.singSet s, degInto T.toGraph U y = T.toGraph.degree y :=
      fun y hy ↦ by
      rcases mem_union.1 hy with hM | hs'
      · rw [(classDeg_eq_some_iff.1 gM1_U).2 y hM, hM1_2 y hM]
      · rw [(classDeg_eq_some_iff.1 gs_U).2 y hs', mem_singleton.1 hs']; omega
    refine hnot_all_bal fun C hC ↦ ?_
    by_cases hCU : C = U
    · exact hCU ▸ hbal_U
    · have hU_j2 : U ∈ colorPartition T.toGraph (j₀ - 2) := by
        rw [hπ_j2]
        exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hU_no_sing s (e ▸ mem_singleton_self _),
          mem_erase.2 ⟨fun e ↦ hU_no_sing sq (e ▸ mem_union_right _ (mem_singleton_self _)),
            by rw [hπ_j1]; exact mem_insert_self _ _⟩⟩)
      exact isBalancedWrt_iff.2 ⟨⟨.inr s, mem_union_right _ (mem_singleton_self _)⟩, 0, fun y hy ↦
        (adj_mem_and_degInto_zero_of_degInto_eq_degree (hM1s_cl_U y hy)).2 C
          (disjoint_of_mem_colorPartition hU_j2 hC (Ne.symm hCU))⟩
  · -- **`singSingCount s = 1` (`deg(s) = deg(M1) = 3`)**: unique `u₁ ~ sq`, unique `u₂ ~ s`!
    have hsp_sq1 : T.sp sq 1 = false := by
      cases b : T.sp sq 1
      · rfl
      · exfalso
        have hd4 := (hT.sing_full_of_two_pairs hmax (by decide : (1 : ℕ) ≠ 4) b hsp_sq4).1; omega
    have hspc_sq1 : T.singPairCount sq = 1 := by
      have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {4} := by
        ext i; simp only [mem_filter, mem_range, mem_singleton]
        refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq4⟩⟩
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
        · rw [hsp_sq0] at hs; cases hs
        · rw [hsp_sq1] at hs; cases hs
        · rw [hsp_sq2] at hs; cases hs
        · rw [hsp_sq3] at hs; cases hs
        · rfl
      simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
    have hss_sq1 : T.singSingCount sq = 1 := by have := T.degree_sing_eq ha2 hab sq; omega
    obtain ⟨u₁, hu1_uniq⟩ :=
      card_eq_one.1 (by simp only [LRTemplate.singSingCount_eq_card] at hss_sq1; exact hss_sq1)
    obtain ⟨u₂, hu2_uniq⟩ :=
      card_eq_one.1 (by simp only [LRTemplate.singSingCount_eq_card] at hss1; exact hss1)
    have hm1 : u₁ ∈ univ.filter (fun t : Fin T.nS ↦ T.singEdge sq t) := by
      rw [hu1_uniq]; exact mem_singleton_self u₁
    have hm2 : u₂ ∈ univ.filter (fun t : Fin T.nS ↦ T.singEdge s t) := by
      rw [hu2_uniq]; exact mem_singleton_self u₂
    have hq1 : T.singEdge sq u₁ = true := (mem_filter.1 hm1).2
    have hs2 : T.singEdge s u₂ = true := (mem_filter.1 hm2).2
    have hq_o : ∀ u, u ≠ u₁ → T.singEdge sq u = false := fun u hne ↦ by
      cases b : T.singEdge sq u
      · rfl
      · exact absurd (mem_singleton.1 (hu1_uniq ▸ mem_filter.2 ⟨mem_univ _, b⟩)) hne
    have hs_o : ∀ u, u ≠ u₂ → T.singEdge s u = false := fun u hne ↦ by
      cases b : T.singEdge s u
      · rfl
      · exact absurd (mem_singleton.1 (hu2_uniq ▸ mem_filter.2 ⟨mem_univ _, b⟩)) hne
    by_cases h12 : u₁ = u₂
    · -- `u₁ = u₂`: `M1 ∪ {s}` balanced wrt EVERYTHING!
      subst h12
      refine hnot_all_bal fun C hC ↦ ?_
      rw [hπ_j2] at hC
      rcases mem_insert.1 hC with rfl | hCe2
      · -- `C = M1 ∪ {s}`: both `M1` and `{s}` have `degInto (M1 ∪ {s}) = 0`!
        have gM1_self : classDeg T.toGraph M1 (M1 ∪ T.singSet s) = some 0 := by
          have hdisj : Disjoint M1 (T.singSet s) := disjoint_singleton_right.2 fun hm ↦ by
            rcases mem_union.1 hm with hp | hsq'
            · exact not_mem_pSet_inr_14c T s 1 hp
            · exact hs_ne_sq (Sum.inr.inj (mem_singleton.1 hsq'))
          have hdisj_U : Disjoint U (M1 ∪ T.singSet s) :=
            disjoint_of_mem_colorPartition (by
              rw [hπ_j2]; exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hU_no_sing s
                (e ▸ mem_singleton_self _), mem_erase.2 ⟨fun e ↦ hU_no_sing sq
                  (e ▸ mem_union_right _ (mem_singleton_self _)),
                  by rw [hπ_j1]; exact mem_insert_self _ _⟩⟩)) hM1s_j2
              (fun e ↦ hU_no_sing s (e ▸ mem_union_right _ (mem_singleton_self _)))
          have hdisj_u1 : Disjoint (T.singSet u₁) (M1 ∪ T.singSet s) :=
            disjoint_of_mem_colorPartition
              (hsing_j2 u₁ (hsq_edge_ne u₁ hq1).1 (hsq_edge_ne u₁ hq1).2)
              hM1s_j2 (fun e ↦ by
                have := congrArg Finset.card e; rw [T.card_singSet] at this
                have h3 : 3 ≤ (M1 ∪ T.singSet s).card :=
                  (show 3 ≤ M1.card by
                    rw [card_union_of_disjoint (T.pSet_disjoint_singSet 1 sq),
                      T.card_pSet (by omega),
                        T.card_singSet]).trans (card_le_card subset_union_left)
                omega)
          have hdisj_Uu1 : Disjoint U (T.singSet u₁) :=
            disjoint_singleton_right.2 (hU_no_sing u₁)
          refine classDeg_eq_some_iff.2 ⟨⟨.inr sq, mem_union_right _ (mem_singleton_self _)⟩,
            fun y hy ↦ ?_⟩
          have hd3 : T.toGraph.degree y = 3 := by
            have := hsame_M1s y (mem_union_left _ hy) (.inr s)
              (mem_union_right _ (mem_singleton_self _)); omega
          have hcl : degInto T.toGraph (U ∪ T.singSet u₁) y = T.toGraph.degree y := by
            rw [degInto_union hdisj_Uu1, (classDeg_eq_some_iff.1 gM1_U).2 y hy,
              (classDeg_eq_some_iff.1 (gM1_u u₁ (hsq_edge_ne u₁ hq1).2)).2 y hy, hq1, hd3]; rfl
          exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hcl).2 _
            (disjoint_union_left.2 ⟨hdisj_U, hdisj_u1⟩)
        have gs_self : classDeg T.toGraph (T.singSet s) (M1 ∪ T.singSet s) = some 0 := by
          have hdisj : Disjoint M1 (T.singSet s) := disjoint_singleton_right.2 fun hm ↦ by
            rcases mem_union.1 hm with hp | hsq'
            · exact not_mem_pSet_inr_14c T s 1 hp
            · exact hs_ne_sq (Sum.inr.inj (mem_singleton.1 hsq'))
          rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]; congr 1
          have hdisj' : Disjoint M1 {(.inr s : LRVertex T)} := hdisj
          rw [degInto_union hdisj', (hM1_bal s hs_ne_sq).2, hs_no_M1.1, degInto_singleton]; simp
        exact isBalancedWrt_of_classDeg_some (classDeg_union_left gM1_self gs_self)
      · have hC1 := (mem_erase.1 (mem_erase.1 hCe2).2).2
        rw [hπ_j1] at hC1
        rcases mem_insert.1 hC1 with rfl | hCe1
        · exact hbal_U
        · have hC0 := (mem_erase.1 (mem_erase.1 hCe1).2).2
          rw [hπ_j0] at hC0
          simp only [hlp0, Iic_zero, image_singleton, StandardEndData.mt_eq_cases, hsq,
            show E.c - 1 = 1 by omega, mem_union] at hC0
          rcases hC0 with ((hSing | hCh0) | hP) | hMt
          · obtain ⟨u, hu_f, rfl⟩ := mem_image.1 hSing
            have hu_nq : u ≠ sq := fun e ↦ (mem_filter.1 hu_f).2 (e ▸ hsq)
            by_cases hu1 : u = u₁
            · subst hu1
              exact isBalancedWrt_of_classDeg_some (classDeg_union_left
                (by simpa [hq1] using gM1_u u (hsq_edge_ne u hq1).2)
                (by simpa [hs2] using T.classDeg_singSet_singSet ha2 hab s u))
            · exact isBalancedWrt_of_classDeg_some (classDeg_union_left
                (by simpa [hq_o u hu1] using gM1_u u hu_nq)
                (by simpa [hs_o u hu1] using T.classDeg_singSet_singSet ha2 hab s u))
          · exact absurd (mem_singleton.1 hCh0) (mem_erase.1 (mem_erase.1 hCe1).2).1
          · obtain ⟨i, hi_f, rfl⟩ := mem_image.1 hP
            obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_f; rw [mem_range] at hi_lt
            have : i = T.a + 1 := by omega
            exact absurd (this ▸ rfl) (mem_erase.1 hCe1).1
          · exact absurd (mem_singleton.1 hMt) (mem_erase.1 (mem_erase.1 hCe2).2).1
    · -- `u₁ ≠ u₂`: `IsSplitPair (j₀ - 2) {u₁} {u₂}` → `hno_cross`!
      have hu1_unb : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt)
          (T.singSet u₁) := by
        rw [hCr_j2']
        exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
          (by simpa [hq1] using gM1_u u₁ (hsq_edge_ne u₁ hq1).2)
          (by simpa [hs_o u₁ h12] using T.classDeg_singSet_singSet ha2 hab s u₁) (by decide)
      have hu2_unb : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt)
          (T.singSet u₂) := by
        rw [hCr_j2']
        exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
          (by simpa [hq_o u₂ (Ne.symm h12)] using gM1_u u₂ (hs_edge_ne u₂ hs2).2)
          (by simpa [hs2] using T.classDeg_singSet_singSet ha2 hab s u₂) (by decide)
      obtain ⟨hsp_j2, _, _⟩ := isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt
        (hsing_j2 u₁ (hsq_edge_ne u₁ hq1).1 (hsq_edge_ne u₁ hq1).2)
        (hsing_j2 u₂ (hs_edge_ne u₂ hs2).1 (hs_edge_ne u₂ hs2).2)
        (fun e ↦ h12 (T.singSet_inj e)) hu1_unb hu2_unb
      exact hno_cross u₁ u₂ (hsq_edge_ne u₁ hq1).1 (hsq_edge_ne u₁ hq1).2
        (hs_edge_ne u₂ hs2).1 (hs_edge_ne u₂ hs2).2 h12 hq1 (hs_o u₁ h12)
        (hq_o u₂ (Ne.symm h12)) hs2 hsp_j2
  · -- **`singSingCount s = 2` (`deg(s) = deg(M1) = 4`)**: `s` has `t₁ ≠ t₂`!
    obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
      simp only [LRTemplate.singSingCount_eq_card] at hss2; omega :
      1 < (univ.filter (fun u : Fin T.nS ↦ T.singEdge s u)).card)
    have hst1 : T.singEdge s t₁ = true := (mem_filter.1 ht₁).2
    have hst2 : T.singEdge s t₂ = true := (mem_filter.1 ht₂).2
    have hs_only : ∀ u, T.singEdge s u = true → u = t₁ ∨ u = t₂ := fun u hu ↦ by
      have heq : univ.filter (fun w : Fin T.nS ↦ T.singEdge s w) = {t₁, t₂} :=
        (eq_of_subset_of_card_le (by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by assumption⟩)
          (by rw [card_pair ht12]; exact hss2.le)).symm
      simpa using (heq ▸ mem_filter.2 ⟨mem_univ u, hu⟩ : u ∈ ({t₁, t₂} : Finset _))
    cases hsp_sq1 : T.sp sq 1
    · -- `sp sq 1 = false`: `singPairCount sq = 1, singSingCount sq = 2` (`u₁ ≠ u₂`)!
      have hspc_sq1 : T.singPairCount sq = 1 := by
        have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {4} := by
          ext i; simp only [mem_filter, mem_range, mem_singleton]
          refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sq4⟩⟩
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
          · rw [hsp_sq0] at hs; cases hs
          · rw [hsp_sq1] at hs; cases hs
          · rw [hsp_sq2] at hs; cases hs
          · rw [hsp_sq3] at hs; cases hs
          · rfl
        simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
      have hss_sq2 : T.singSingCount sq = 2 := by have := T.degree_sing_eq ha2 hab sq; omega
      obtain ⟨u₁, u₂, hu₁, hu₂, hu12⟩ := one_lt_card_iff.1 (by
        simp only [LRTemplate.singSingCount_eq_card] at hss_sq2; omega :
        1 < (univ.filter (fun u : Fin T.nS ↦ T.singEdge sq u)).card)
      have hqu1 : T.singEdge sq u₁ = true := (mem_filter.1 hu₁).2
      have hqu2 : T.singEdge sq u₂ = true := (mem_filter.1 hu₂).2
      have hq_only : ∀ u, T.singEdge sq u = true → u = u₁ ∨ u = u₂ := fun u hu ↦ by
        have heq : univ.filter (fun w : Fin T.nS ↦ T.singEdge sq w) = {u₁, u₂} :=
          (eq_of_subset_of_card_le (by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl <;> exact mem_filter.2 ⟨mem_univ _, by assumption⟩)
            (by rw [card_pair hu12]; exact hss_sq2.le)).symm
        simpa using (heq ▸ mem_filter.2 ⟨mem_univ u, hu⟩ : u ∈ ({u₁, u₂} : Finset _))
      have hunb_u : ∀ u : Fin T.nS, u ≠ s → u ≠ sq → T.singEdge sq u ≠ T.singEdge s u →
          IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) (T.singSet u) :=
        fun u _ hnq hne ↦ by
          rw [hCr_j2']
          exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
            (gM1_u u hnq) (T.classDeg_singSet_singSet ha2 hab s u)
            (by cases b1 : T.singEdge sq u <;> cases b2 : T.singEdge s u <;> simp [b1, b2] at hne ⊢)
      -- Compare `{u₁, u₂}` and `{t₁, t₂}`!
      by_cases h1 : T.singEdge s u₁ = true
      · by_cases h2 : T.singEdge s u₂ = true
        · -- `{u₁, u₂} = {t₁, t₂}`: `M1 ∪ {s}` balanced wrt everything!
          have hM1_cl : ∀ y ∈ M1, degInto T.toGraph (U ∪ T.singSet u₁ ∪ T.singSet u₂) y = 4 := by
            intro y hy
            have d1 : Disjoint U (T.singSet u₁) := disjoint_singleton_right.2 (hU_no_sing u₁)
            have d2 : Disjoint (U ∪ T.singSet u₁) (T.singSet u₂) :=
              disjoint_union_left.2 ⟨disjoint_singleton_right.2 (hU_no_sing u₂),
                disjoint_singleton.2 (fun e ↦ hu12 (Sum.inr.inj e))⟩
            rw [degInto_union d2, degInto_union d1, (classDeg_eq_some_iff.1 gM1_U).2 y hy,
              (classDeg_eq_some_iff.1 (gM1_u u₁ (hsq_edge_ne u₁ hqu1).2)).2 y hy, hqu1,
              (classDeg_eq_some_iff.1 (gM1_u u₂ (hsq_edge_ne u₂ hqu2).2)).2 y hy, hqu2]; rfl
          have hs_cl : degInto T.toGraph (U ∪ T.singSet u₁ ∪ T.singSet u₂) (.inr s) = 4 := by
            have d1 : Disjoint U (T.singSet u₁) := disjoint_singleton_right.2 (hU_no_sing u₁)
            have d2 : Disjoint (U ∪ T.singSet u₁) (T.singSet u₂) :=
              disjoint_union_left.2 ⟨disjoint_singleton_right.2 (hU_no_sing u₂),
                disjoint_singleton.2 (fun e ↦ hu12 (Sum.inr.inj e))⟩
            rw [degInto_union d2, degInto_union d1,
              (classDeg_eq_some_iff.1 gs_U).2 (.inr s) (mem_singleton_self _),
              (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s u₁)).2
                (.inr s) (mem_singleton_self _), h1,
              (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s u₂)).2
                (.inr s) (mem_singleton_self _), h2]; rfl
          refine hnot_all_bal fun C hC ↦ ?_
          by_cases hCU : C = U
          · exact hCU ▸ hbal_U
          · by_cases hC1 : C = T.singSet u₁
            · subst hC1
              exact isBalancedWrt_of_classDeg_some (classDeg_union_left
                (by simpa [hqu1] using gM1_u u₁ (hsq_edge_ne u₁ hqu1).2)
                (by simpa [h1] using T.classDeg_singSet_singSet ha2 hab s u₁))
            · by_cases hC2 : C = T.singSet u₂
              · subst hC2
                exact isBalancedWrt_of_classDeg_some (classDeg_union_left
                  (by simpa [hqu2] using gM1_u u₂ (hsq_edge_ne u₂ hqu2).2)
                  (by simpa [h2] using T.classDeg_singSet_singSet ha2 hab s u₂))
              · have hU_j2 : U ∈ colorPartition T.toGraph (j₀ - 2) := by
                  rw [hπ_j2]
                  exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hU_no_sing s
                    (e ▸ mem_singleton_self _), mem_erase.2 ⟨fun e ↦ hU_no_sing sq
                      (e ▸ mem_union_right _ (mem_singleton_self _)),
                      by rw [hπ_j1]; exact mem_insert_self _ _⟩⟩)
                have hdisj : Disjoint (U ∪ T.singSet u₁ ∪ T.singSet u₂) C :=
                  disjoint_union_left.2 ⟨disjoint_union_left.2
                    ⟨disjoint_of_mem_colorPartition hU_j2 hC (Ne.symm hCU),
                     disjoint_of_mem_colorPartition
                       (hsing_j2 u₁ (hsq_edge_ne u₁ hqu1).1 (hsq_edge_ne u₁ hqu1).2) hC
                       (Ne.symm hC1)⟩,
                    disjoint_of_mem_colorPartition
                      (hsing_j2 u₂ (hsq_edge_ne u₂ hqu2).1 (hsq_edge_ne u₂ hqu2).2) hC
                      (Ne.symm hC2)⟩
                exact isBalancedWrt_iff.2 ⟨⟨.inr s, mem_union_right _ (mem_singleton_self _)⟩, 0,
                  fun y hy ↦ by
                    rcases mem_union.1 hy with hM | hs'
                    · have h4 : T.toGraph.degree y = 4 := by
                        have := hsame_M1s y (mem_union_left _ hM) (.inr s)
                          (mem_union_right _ (mem_singleton_self _)); omega
                      exact (adj_mem_and_degInto_zero_of_degInto_eq_degree
                        ((hM1_cl y hM).trans h4.symm)).2 C hdisj
                    · rw [mem_singleton.1 hs']
                      exact (adj_mem_and_degInto_zero_of_degInto_eq_degree
                        (hs_cl.trans (by omega))).2 C hdisj⟩
        · -- `s ~ u₁`, `s ≁ u₂`: unique `t ∈ {t₁, t₂} \ {u₁}` has `sq ≁ t, s ~ t` (`hno_cross`)!
          have hs_u2_f : T.singEdge s u₂ = false := by
            cases b : T.singEdge s u₂
            · rfl
            · exact absurd b h2
          obtain ⟨t, htu1, hst, hqt⟩ : ∃ t, t ≠ u₁ ∧ T.singEdge s t = true ∧
              T.singEdge sq t = false := by
            rcases hs_only u₁ h1 with rfl | rfl
            · refine ⟨t₂, ht12.symm, hst2, ?_⟩
              cases b : T.singEdge sq t₂
              · rfl
              · rcases hq_only t₂ b with h | h
                · exact absurd h ht12.symm
                · rw [← h] at hs_u2_f; rw [hs_u2_f] at hst2; cases hst2
            · refine ⟨t₁, ht12, hst1, ?_⟩
              cases b : T.singEdge sq t₁
              · rfl
              · rcases hq_only t₁ b with h | h
                · exact absurd h ht12
                · rw [← h] at hs_u2_f; rw [hs_u2_f] at hst1; cases hst1
          have hu2_ne_t : u₂ ≠ t := fun e ↦ by rw [e, hqt] at hqu2; cases hqu2
          obtain ⟨hsp_j2, _, _⟩ :=
            isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt
            (hsing_j2 u₂ (hsq_edge_ne u₂ hqu2).1 (hsq_edge_ne u₂ hqu2).2)
            (hsing_j2 t (hs_edge_ne t hst).1 (hs_edge_ne t hst).2)
            (fun e ↦ hu2_ne_t (T.singSet_inj e))
            (hunb_u u₂ (hsq_edge_ne u₂ hqu2).1 (hsq_edge_ne u₂ hqu2).2
              (by rw [hqu2, hs_u2_f]; decide))
            (hunb_u t (hs_edge_ne t hst).1 (hs_edge_ne t hst).2 (by rw [hqt, hst]; decide))
          exact hno_cross u₂ t (hsq_edge_ne u₂ hqu2).1 (hsq_edge_ne u₂ hqu2).2
            (hs_edge_ne t hst).1 (hs_edge_ne t hst).2 hu2_ne_t hqu2 hs_u2_f hqt hst hsp_j2
      · -- `s ≁ u₁`!
        have hs_u1_f : T.singEdge s u₁ = false := by
          cases b : T.singEdge s u₁
          · rfl
          · exact absurd b h1
        by_cases h2 : T.singEdge s u₂ = true
        · obtain ⟨t, htu2, hst, hqt⟩ : ∃ t, t ≠ u₂ ∧ T.singEdge s t = true ∧
              T.singEdge sq t = false := by
            rcases hs_only u₂ h2 with rfl | rfl
            · refine ⟨t₂, ht12.symm, hst2, ?_⟩
              cases b : T.singEdge sq t₂
              · rfl
              · rcases hq_only t₂ b with h | h
                · rw [← h] at hs_u1_f; rw [hs_u1_f] at hst2; cases hst2
                · exact absurd h ht12.symm
            · refine ⟨t₁, ht12, hst1, ?_⟩
              cases b : T.singEdge sq t₁
              · rfl
              · rcases hq_only t₁ b with h | h
                · rw [← h] at hs_u1_f; rw [hs_u1_f] at hst1; cases hst1
                · exact absurd h ht12
          have hu1_ne_t : u₁ ≠ t := fun e ↦ by rw [e, hqt] at hqu1; cases hqu1
          obtain ⟨hsp_j2, _, _⟩ :=
            isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt
            (hsing_j2 u₁ (hsq_edge_ne u₁ hqu1).1 (hsq_edge_ne u₁ hqu1).2)
            (hsing_j2 t (hs_edge_ne t hst).1 (hs_edge_ne t hst).2)
            (fun e ↦ hu1_ne_t (T.singSet_inj e))
            (hunb_u u₁ (hsq_edge_ne u₁ hqu1).1 (hsq_edge_ne u₁ hqu1).2
              (by rw [hqu1, hs_u1_f]; decide))
            (hunb_u t (hs_edge_ne t hst).1 (hs_edge_ne t hst).2 (by rw [hqt, hst]; decide))
          exact hno_cross u₁ t (hsq_edge_ne u₁ hqu1).1 (hsq_edge_ne u₁ hqu1).2
            (hs_edge_ne t hst).1 (hs_edge_ne t hst).2 hu1_ne_t hqu1 hs_u1_f hqt hst hsp_j2
        · -- `s ≁ u₁` AND `s ≁ u₂` → `{u₁}, {t₁}, {t₂}` are 3 distinct unbalanced classes!
          have hs_u2_f : T.singEdge s u₂ = false := by
            cases b : T.singEdge s u₂
            · rfl
            · exact absurd b h2
          have hqt1 : T.singEdge sq t₁ = false := by
            cases b : T.singEdge sq t₁
            · rfl
            · rcases hq_only t₁ b with h | h
              · rw [h, hs_u1_f] at hst1; cases hst1
              · rw [h, hs_u2_f] at hst1; cases hst1
          have hqt2 : T.singEdge sq t₂ = false := by
            cases b : T.singEdge sq t₂
            · rfl
            · rcases hq_only t₂ b with h | h
              · rw [h, hs_u1_f] at hst2; cases hst2
              · rw [h, hs_u2_f] at hst2; cases hst2
          exact not_three_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt
            (hsing_j2 u₁ (hsq_edge_ne u₁ hqu1).1 (hsq_edge_ne u₁ hqu1).2)
            (hsing_j2 t₁ (hs_edge_ne t₁ hst1).1 (hs_edge_ne t₁ hst1).2)
            (hsing_j2 t₂ (hs_edge_ne t₂ hst2).1 (hs_edge_ne t₂ hst2).2)
            (fun e ↦ by have := T.singSet_inj e; rw [this, hst1] at hs_u1_f; cases hs_u1_f)
            (fun e ↦ by have := T.singSet_inj e; rw [this, hst2] at hs_u1_f; cases hs_u1_f)
            (fun e ↦ ht12 (T.singSet_inj e))
            (hunb_u u₁ (hsq_edge_ne u₁ hqu1).1 (hsq_edge_ne u₁ hqu1).2
              (by rw [hqu1, hs_u1_f]; decide))
            (hunb_u t₁ (hs_edge_ne t₁ hst1).1 (hs_edge_ne t₁ hst1).2 (by rw [hqt1, hst1]; decide))
            (hunb_u t₂ (hs_edge_ne t₂ hst2).1 (hs_edge_ne t₂ hst2).2 (by rw [hqt2, hst2]; decide))
    · -- `sp sq 1 = true`: `M1` has `degInto (M1 ∪ {s}) = 2`, `{s}` has `0`, `{t₁}, {t₂}`
      -- are unbalanced!
      obtain ⟨_, _, hse_sq0⟩ :=
        hT.sing_full_of_two_pairs hmax (by decide : (1 : ℕ) ≠ 4) hsp_sq1 hsp_sq4
      have hdisj : Disjoint M1 (T.singSet s) := disjoint_singleton_right.2 fun hm ↦ by
        rcases mem_union.1 hm with hp | hsq'
        · exact not_mem_pSet_inr_14c T s 1 hp
        · exact hs_ne_sq (Sum.inr.inj (mem_singleton.1 hsq'))
      have hu_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt)
          (M1 ∪ T.singSet s) := by
        rw [hCr_j2', isUnbalancedWrt_iff]
        refine ⟨.inr sq, mem_union_left _ (mem_union_right _ (mem_singleton_self _)),
          .inr s, mem_union_right _ (mem_singleton_self _), ?_⟩
        have h2 : degInto T.toGraph (M1 ∪ T.singSet s) (.inr sq) = 2 := by
          rw [degInto_union hdisj, degInto_union (T.pSet_disjoint_singSet 1 sq),
            (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) sq).2).2
              (.inr sq) (mem_singleton_self _), hsp_sq1,
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq sq)).2
              (.inr sq) (mem_singleton_self _), T.singEdge_irrefl,
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq s)).2
              (.inr sq) (mem_singleton_self _), hs_no_M1.2]; rfl
        have h0 : degInto T.toGraph (M1 ∪ T.singSet s) (.inr s) = 0 := by
          rw [degInto_union hdisj, (hM1_bal s hs_ne_sq).2, hs_no_M1.1,
            (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s s)).2
              (.inr s) (mem_singleton_self _), T.singEdge_irrefl]; rfl
        omega
      have hu_t : ∀ t, T.singEdge s t = true →
          IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) (T.singSet t) :=
        fun t hst ↦ by
          rw [hCr_j2']
          exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right
            (by simpa [hse_sq0 t] using gM1_u t (hs_edge_ne t hst).2)
            (by simpa [hst] using T.classDeg_singSet_singSet ha2 hab s t) (by decide)
      exact not_three_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt
        hM1s_j2 (hsing_j2 t₁ (hs_edge_ne t₁ hst1).1 (hs_edge_ne t₁ hst1).2)
        (hsing_j2 t₂ (hs_edge_ne t₂ hst2).1 (hs_edge_ne t₂ hst2).2)
        (fun e ↦ by
          have := congrArg Finset.card e; rw [T.card_singSet] at this
          have h3 : 3 ≤ (M1 ∪ T.singSet s).card :=
            (show 3 ≤ M1.card by
              rw [card_union_of_disjoint (T.pSet_disjoint_singSet 1 sq), T.card_pSet (by omega),
                T.card_singSet]).trans (card_le_card subset_union_left)
          omega)
        (fun e ↦ by
          have := congrArg Finset.card e; rw [T.card_singSet] at this
          have h3 : 3 ≤ (M1 ∪ T.singSet s).card :=
            (show 3 ≤ M1.card by
              rw [card_union_of_disjoint (T.pSet_disjoint_singSet 1 sq), T.card_pSet (by omega),
                T.card_singSet]).trans (card_le_card subset_union_left)
          omega)
        (fun e ↦ ht12 (T.singSet_inj e)) hu_self (hu_t t₁ hst1) (hu_t t₂ hst2)

end DGT14C1

end Papers.arxiv_2510_20802
