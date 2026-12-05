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

public import Papers.arxiv_2510_20802.MaxDegreeFourDL1

/-!
# Section 5 Case `d ∈ {ℓ + 1, ℓ + 2}`: Lemmas 5.9, 5.10, 5.12, 5.13 (`MaxDegreeFourDGT1`)

This module formalizes the setup (`d_gt_ell_setup`) and four of the five lemmas in the
`d ∈ {ℓ + 1, ℓ + 2}` branch (`main.tex:1266-1404`) under standard Lean axioms:
* **Lemma 5.9** (`lem_l12_AB`): `{A_{j₀}, B_{j₀}} ⊆ {E.chainClass 0, P_{a+1}} ∪ E.singAtQ`, and
  whenever `T.b = T.a + 2`, `P_{a+1} ∈ {A_{j₀}, B_{j₀}}`.
* **Lemma 5.10** (`lem_l12_two_singletons`): no long-refinement graph has both
  `A_{j₀}, B_{j₀} ∈ E.singAtQ`.
* **Lemma 5.12** (`lem_l12_singleton_adj_XX`): `A_{j₀} = E.chainClass 0`,
  `B_{j₀} = {s₀} ∈ E.singAtQ` with `s₀` adjacent to `P_a ∪ P_b` yields exclusively
  `sporadicDeg24 8` and `sporadicDeg24 9`.
* **Lemma 5.13** (`lem_l12_singleton_adj_Pdl`): `A_{j₀} = E.chainClass 0`,
  `B_{j₀} = {s₀} ∈ E.singAtQ` with `s₀` adjacent to `P_{d - 1 - ℓ}` yields no long-refinement
  graphs.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

section DGT1

/-- `degInto G S v = 0` iff `v` has no neighbor in `S`. -/
theorem degInto_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {v : V} :
    degInto G S v = 0 ↔ ∀ w ∈ S, ¬ G.Adj v w := by
  simp [degInto_eq_card_inter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    SimpleGraph.mem_neighborFinset, and_comm]

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

/-- Index and partition equations at `j₀ = E.q - T.ell - 1` whenever `T.ell + 1 ≤ E.d`. -/
theorem StandardEndData.d_gt_ell_setup (hd_ge : T.ell + 1 ≤ E.d) :
    E.lp = T.ell ∧
    E.c = E.d + E.t ∧
    T.a = E.d + T.ell + E.t ∧
    1 ≤ E.q - T.ell - 1 ∧
    E.q - T.ell - 1 + 1 < Fintype.card (LRVertex T) ∧
    E.chainClass 0 = T.pSet (E.d - 1 - T.ell) ∪ T.c4 0 ∧
    IsSplitPair T.toGraph (E.q - T.ell) (T.pSet (E.d - 1 - T.ell)) (T.c4 0) ∧
    (∀ hlt, splitClass hT.isLR (E.q - T.ell - 1) hlt = E.chainClass 0) ∧
    colorPartition T.toGraph (E.q - T.ell - 1) =
      E.singAtQ ∪ ((Iic E.lp).image E.chainClass) ∪
        (((range T.nP).filter (fun i ↦ i + T.ell + 1 < E.d ∨ (T.a < i ∧ i < T.b))).image T.pSet) ∪
        E.mt := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hlp_eq : E.lp = T.ell := min_eq_left (by omega)
  have hdc : E.d + E.t = E.c := by have := E.hd_eq; have := E.hd_pos; have := E.ht; omega
  have ha_eq : T.a = E.d + T.ell + E.t := by
    have := E.hc_eq; have := hT.first_symmetry_end.1; omega
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hj0_ge1, hsp_raw, ⟨hlt_raw, hCr_raw⟩, hπ_raw⟩ :=
    E.second_symmetry.1 T.ell (hlp_eq ▸ le_rfl)
  have hchain0 : E.chainClass 0 = T.pSet (E.d - 1 - T.ell) ∪ T.c4 0 := by
    simp only [StandardEndData.chainClass_eq_ite, Nat.zero_le, ↓reduceIte, Nat.sub_zero, hlp_eq,
      LRTemplate.c6_eq_union, LRTemplate.c4_eq_union]
    rw [show E.c + T.ell = T.a by omega, show T.nP - 1 - T.ell = T.b by omega, Nat.add_zero]
  have hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell) (T.pSet (E.d - 1 - T.ell)) (T.c4 0) := by
    simpa [Nat.sub_self] using hsp_raw
  have hCr_eq : ∀ hlt, splitClass hT.isLR (E.q - T.ell - 1) hlt = E.chainClass 0 := fun _ ↦ by
    have h1 : T.c6 E.d E.c T.ell = E.chainClass 0 := by
      simp [StandardEndData.chainClass_eq_ite, hlp_eq]
    exact hCr_raw.trans h1
  refine ⟨hlp_eq, hdc.symm, ha_eq, hj0_ge1, hlt_raw, hchain0, hsp_j0, hCr_eq, ?_⟩
  rw [hπ_raw]
  have hIoc : Ioc T.ell T.ell = ∅ := Ioc_eq_empty (lt_irrefl _)
  simp only [hIoc, image_empty, union_empty, hlp_eq]
  congr 1; congr 1; congr 1
  ext X; simp only [mem_image, mem_Iic]
  refine ⟨fun ⟨i, hi, hX⟩ ↦ ⟨T.ell - i, by omega, ?_⟩,
    fun ⟨k, hk, hX⟩ ↦ ⟨T.ell - k, by omega, ?_⟩⟩
  · simpa [StandardEndData.chainClass_eq_ite, hlp_eq, show T.ell - i ≤ T.ell by omega,
      show T.ell - (T.ell - i) = i by omega] using hX
  · simpa [StandardEndData.chainClass_eq_ite, hlp_eq, hk] using hX

/-- Every chain class `E.chainClass m` (`m ≤ E.lp + E.t`) has cardinality at least `3`. -/
theorem StandardEndData.card_chainClass_ge_three {m : ℕ} (hm : m ≤ E.lp + E.t) :
    3 ≤ (E.chainClass m).card := by
  rw [E.chainClass_card hm]; split_ifs <;> omega

include hmax in
/-- In `t = 1, 0 < E.lp`, every singleton `s ≠ sq` has `sp s = false` on the bottom `c6 0`
triple `{E.d - 1, E.c, T.nP - 1}`. -/
theorem StandardEndData.sp_bottom6_t1_eq_false_of_ne_sq (hlp0 : 0 < E.lp) {sq : Fin T.nS}
    (hsq : E.singQ = some sq) (s : Fin T.nS) (hne : s ≠ sq) :
    T.sp s (E.d - 1) = false ∧ T.sp s E.c = false ∧ T.sp s (T.nP - 1) = false := by
  obtain ⟨_, _, _, _, _, _, _, _, s1, s2, s3, _⟩ := E.obs_degree_bottom6_t1 hmax hlp0 hsq
  have hspec := E.ht1_spec sq hsq
  have huniq : ∀ i, T.spCount i = 1 → T.sp sq i = true → T.sp s i = false := fun i hc hsqi ↦ by
    cases b : T.sp s i
    · rfl
    · exfalso
      have hsub : ({s, sq} : Finset (Fin T.nS)) ⊆ univ.filter (fun u ↦ T.sp u i) := by
        intro u hu; rcases mem_insert.1 hu with rfl | hu'
        · exact mem_filter.2 ⟨mem_univ _, b⟩
        · rw [mem_singleton.1 hu']; exact mem_filter.2 ⟨mem_univ _, hsqi⟩
      have hle := card_le_card hsub; rw [card_pair hne] at hle
      simp only [LRTemplate.spCount_eq_card] at hc; omega
  cases hsc : T.sp sq E.c
  · rw [hsc] at s1 s2 s3
    have hspn : T.sp sq (T.nP - 1) = true := by rw [hspec.2.2.2.2.2.1, hsc]; rfl
    exact ⟨(T.spCount_eq_zero_iff _).1 s1 s, (T.spCount_eq_zero_iff _).1 s2 s, huniq _ s3 hspn⟩
  · rw [hsc] at s1 s2 s3
    have hspd : T.sp sq (E.d - 1) = true := hspec.2.2.2.2.2.2.1.trans hsc
    exact ⟨huniq _ s1 hspd, huniq _ s2 hsc, (T.spCount_eq_zero_iff _).1 s3 s⟩

include hmax in
/-- For every `h < E.lp` and every singleton `s` with `E.singQ ≠ some s`, `T.sp s` vanishes on
all three pairs of `T.c6 E.d E.c h`. -/
theorem StandardEndData.sp_c6_eq_false {h : ℕ} (hh : h < E.lp) (s : Fin T.nS)
    (hnq : E.singQ ≠ some s) :
    T.sp s (E.d - 1 - h) = false ∧ T.sp s (E.c + h) = false ∧ T.sp s (T.nP - 1 - h) = false := by
  by_cases hh0 : h = 0
  · subst hh0; simp only [Nat.sub_zero, Nat.add_zero]
    rcases E.ht with ht0 | ht1
    · obtain ⟨_, _, _, _, _, _, _, _, s1, s2, s3⟩ :=
        E.obs_degree_bottom6_t0 hmax (by omega) ht0
      have hdc : E.d - 1 = E.c - 1 := by have := E.hd_eq; have := E.hd_pos; omega
      exact ⟨hdc ▸ (T.spCount_eq_zero_iff _).1 s1 s, (T.spCount_eq_zero_iff _).1 s2 s,
        (T.spCount_eq_zero_iff _).1 s3 s⟩
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      exact E.sp_bottom6_t1_eq_false_of_ne_sq hmax (by omega) hsq s (fun e ↦ hnq (e ▸ hsq))
  · obtain ⟨_, _, _, _, _, _, _, s1, s2, s3⟩ := E.obs_degree_middle6 hmax (by omega) hh
    exact ⟨(T.spCount_eq_zero_iff _).1 s1 s, (T.spCount_eq_zero_iff _).1 s2 s,
      (T.spCount_eq_zero_iff _).1 s3 s⟩

include hmax in
/-- For every `h < E.lp` and every pair index `j ≠ E.c - 1`, `T.k22` vanishes between each pair
of `T.c6 E.d E.c h` and `j`. -/
theorem StandardEndData.k22_c6_eq_false {h : ℕ} (hh : h < E.lp) {j : ℕ} (hj : j ≠ E.c - 1) :
    T.k22 (E.d - 1 - h) j = false ∧ T.k22 (E.c + h) j = false ∧
    T.k22 (T.nP - 1 - h) j = false := by
  by_cases hh0 : h = 0
  · subst hh0; simp only [Nat.sub_zero, Nat.add_zero]
    rcases E.ht with ht0 | ht1
    · obtain ⟨_, _, _, _, _, k1, k2, k3, _, _, _⟩ :=
        E.obs_degree_bottom6_t0 hmax (by omega) ht0
      have hdc : E.d - 1 = E.c - 1 := by have := E.hd_eq; have := E.hd_pos; omega
      exact ⟨hdc ▸ (T.k22Count_eq_zero_iff _).1 k1 j, (T.k22Count_eq_zero_iff _).1 k2 j,
        (T.k22Count_eq_zero_iff _).1 k3 j⟩
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      obtain ⟨_, _, _, _, _, k1, k2, k3, _, _, _, _⟩ :=
        E.obs_degree_bottom6_t1 hmax (by omega) hsq
      refine ⟨(T.k22Count_eq_zero_iff _).1 k1 j, (T.k22Count_eq_zero_iff _).1 k2 j, ?_⟩
      cases hsc : T.sp sq E.c
      · rw [hsc] at k3; exact (T.k22Count_eq_zero_iff _).1 k3 j
      · rw [hsc] at k3
        have hk_t : T.k22 (T.nP - 1) (E.c - 1) = true :=
          (T.k22_symm _ _).trans ((E.ht1_spec sq hsq).2.2.2.2.1.trans hsc)
        cases b : T.k22 (T.nP - 1) j
        · rfl
        · exfalso
          have hj_lt : j < T.nP := by
            by_contra hge; simp [LRTemplate.k22_eq_dite, hge] at b
          have hc_lt : E.c - 1 < T.nP := by
            have := E.hc_eq; have := hT.ha_lt; have := E.hd_eq; have := E.hd_pos; omega
          have hsub : ({j, E.c - 1} : Finset ℕ) ⊆
              (range T.nP).filter (fun m ↦ T.k22 (T.nP - 1) m) := by
            intro m hm; rcases mem_insert.1 hm with rfl | hm'
            · exact mem_filter.2 ⟨mem_range.2 hj_lt, b⟩
            · rw [mem_singleton.1 hm']; exact mem_filter.2 ⟨mem_range.2 hc_lt, hk_t⟩
          have hle := card_le_card hsub; rw [card_pair hj] at hle
          simp only [LRTemplate.k22Count_eq_card, Bool.toNat_true] at k3; omega
  · obtain ⟨_, _, _, _, k1, k2, k3, _, _, _⟩ := E.obs_degree_middle6 hmax (by omega) hh
    exact ⟨(T.k22Count_eq_zero_iff _).1 k1 j, (T.k22Count_eq_zero_iff _).1 k2 j,
      (T.k22Count_eq_zero_iff _).1 k3 j⟩

include hmax in
/-- Helper: in `d ∈ {ℓ + 1, ℓ + 2}`, when `0 < E.lp + E.t` and `deg(E.chainClass 1) = 4`
with `E.chainStepDeg 0 = 1`, `E.chainClass 1` is either `M_1` (`E.lp = 0, E.t = 1`) or `c6 0`
in Layout 1B (`E.lp = 1, E.t = 1, sp sq c = true`). -/
theorem StandardEndData.chainClass1_deg4_cases (hK : 0 < E.lp + E.t)
    (hdeg4 : ∀ x ∈ E.chainClass 1, T.toGraph.degree x = 4) :
    (E.lp = 0 ∧ E.t = 1) ∨
    (E.lp = 1 ∧ E.t = 1 ∧ ∃ sq : Fin T.nS, E.singQ = some sq ∧ T.sp sq E.c = true ∧
      T.intr (E.d - 1) = true ∧ T.intr E.c = true ∧ T.intr (T.nP - 1) = true ∧
      ∀ y ∈ T.pSet (E.c - 1) ∪ T.singSet sq, T.toGraph.degree y = 4) := by
  by_cases hlp0 : E.lp = 0
  · exact Or.inl ⟨hlp0, by have := E.ht; omega⟩
  · by_cases hlp1 : E.lp = 1
    · rcases E.ht with ht0 | ht1
      · exfalso
        obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 1) hK
        have hy6 : y ∈ T.c6 E.d E.c 0 := by simpa [StandardEndData.chainClass_eq_ite, hlp1] using hy
        have := (E.obs_degree_bottom6_t0 hmax (by omega) ht0).2.1 y hy6
        have := hdeg4 y hy; omega
      · right
        obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
        obtain ⟨_, _, hdeg_b, hi_d, hi_n, _, _, _, _, _, _, h1B⟩ :=
          E.obs_degree_bottom6_t1 hmax (by omega) hsq
        obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 1) hK
        have hy6 : y ∈ T.c6 E.d E.c 0 := by simpa [StandardEndData.chainClass_eq_ite, hlp1] using hy
        have h4 := (hdeg4 y hy).symm.trans (hdeg_b y hy6)
        have hsp_t : T.sp sq E.c = true := by
          cases b1 : T.sp sq E.c <;> cases b2 : T.intr E.c <;> simp [b1, b2] at h4 ⊢
        have hic_t : T.intr E.c = true := by
          cases b2 : T.intr E.c <;> simp [hsp_t, b2] at h4 ⊢
        obtain ⟨hdeg_M1, _, _, _, _, _⟩ := h1B hsp_t
        exact ⟨hlp1, ht1, sq, hsq, hsp_t, hi_d.trans hic_t, hic_t, hi_n.trans hic_t, hdeg_M1⟩
    · exfalso
      obtain ⟨y, hy⟩ := E.chainClass_nonempty (m := 1) hK
      have hy6 : y ∈ T.c6 E.d E.c (E.lp - 1) := by
        simpa [StandardEndData.chainClass_eq_ite, show 1 ≤ E.lp by omega] using hy
      have hle := (E.obs_degree_middle6 hmax (h := E.lp - 1) (by omega) (by omega)).2.1 y hy6
      have := hdeg4 y hy
      cases b : T.intr (E.c + (E.lp - 1)) <;> simp [b] at hle <;> omega

include hmax in
/-- **Lemma 5.9** (`lem:l+1l+2AB`, `main.tex:1276-1283`): When `d ∈ {ℓ + 1, ℓ + 2}`, at
`j₀ = E.q - T.ell - 1` the split pair `{A, B}` satisfies
`A, B ∈ {E.chainClass 0, P_{a+1}} ∪ E.singAtQ` (with `P_{a+1}` present iff `T.b = T.a + 2`),
and whenever `T.b = T.a + 2`, `P_{a+1}` is necessarily unbalanced wrt `E.chainClass 0` and hence
belongs to `{A, B}`. -/
theorem StandardEndData.lem_l12_AB (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2) :
    let j₀ := E.q - T.ell - 1
    ∃ A B : Finset (LRVertex T),
      IsSplitPair T.toGraph j₀ A B ∧
      A ∈ colorPartition T.toGraph j₀ ∧
      B ∈ colorPartition T.toGraph j₀ ∧
      A ≠ B ∧
      (∀ C ∈ colorPartition T.toGraph j₀,
        IsUnbalancedWrt T.toGraph (E.chainClass 0) C ↔ C = A ∨ C = B) ∧
      (A = E.chainClass 0 ∨ (T.b = T.a + 2 ∧ A = T.pSet (T.a + 1)) ∨ A ∈ E.singAtQ) ∧
      (B = E.chainClass 0 ∨ (T.b = T.a + 2 ∧ B = T.pSet (T.a + 1)) ∨ B ∈ E.singAtQ) ∧
      (T.b = T.a + 2 → A = T.pSet (T.a + 1) ∨ B = T.pSet (T.a + 1)) := by
  dsimp only []
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt; have hbd := hT.hb_dist
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, _, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  let j₀ := E.q - T.ell - 1
  obtain ⟨_, _, A, B, hsp_j0, hAm, hBm, hdisj_AB, _, _, _⟩ :=
    splitClass_spec hT.isLR (i := j₀ - 1) (by dsimp [j₀]; omega)
  have hj0_sub_add : (j₀ - 1) + 1 = j₀ := by dsimp [j₀]; omega
  rw [hj0_sub_add] at hsp_j0 hAm hBm
  have hne_AB : A ≠ B := fun e ↦
    Finset.disjoint_left.1 hdisj_AB (nonempty_of_mem_colorPartition hAm).choose_spec
      (e ▸ (nonempty_of_mem_colorPartition hAm).choose_spec)
  have hunb_iff : ∀ C ∈ colorPartition T.toGraph j₀,
      IsUnbalancedWrt T.toGraph (E.chainClass 0) C ↔ C = A ∨ C = B := by
    intro C hC
    have h := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2 hj0_ge1 hsp_j0).1 C hC
    rwa [hCr_eq hj0_lt] at h
  have hch_all : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := by
    intro k hk; rw [hπ_j0]
    by_cases hkl : k ≤ E.lp
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨k, mem_Iic.2 hkl, rfl⟩
    · have ht1 : E.t = 1 := by have := E.ht; omega
      obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
      have hk_eq : k = E.lp + 1 := by omega
      subst hk_eq
      exact mem_union_right _ (by
        simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
          show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
  have hcls : ∀ C ∈ colorPartition T.toGraph j₀,
      IsUnbalancedWrt T.toGraph (E.chainClass 0) C →
      C = E.chainClass 0 ∨ (T.b = T.a + 2 ∧ C = T.pSet (T.a + 1)) ∨ C ∈ E.singAtQ := by
    intro C hC hu
    have hC' := hC; rw [hπ_j0] at hC'
    simp only [mem_union] at hC'
    rcases hC' with ((hSing | hCh) | hP) | hMt
    · exact Or.inr (Or.inr hSing)
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hCh; rw [mem_Iic] at hk
      by_cases hk0 : k = 0
      · exact Or.inl (hk0 ▸ rfl)
      · exfalso
        by_cases hk1 : k = 1
        · subst hk1
          exact not_isBalancedWrt_of_isUnbalancedWrt hu
            (isBalancedWrt_of_classDeg_some (E.chainClass_consec hmax (m := 0) (by omega)).1)
        · have g0 := (E.chainClass_other_zero hmax (j := j₀) (by dsimp [j₀]; omega) hch_all
            (by omega : 1 ≤ k) hk (hch_all 0 (Nat.zero_le _))
            (fun e ↦ by have := E.chainClass_inj (Nat.zero_le _) (by omega) e; omega)
            (fun e ↦ by have := E.chainClass_inj (Nat.zero_le _) (by omega) e; omega)
            (fun hlt e ↦ by have := E.chainClass_inj (Nat.zero_le _) hlt e; omega)).2
          exact not_isBalancedWrt_of_isUnbalancedWrt hu (isBalancedWrt_of_classDeg_some g0)
    · obtain ⟨i, hi_flt, rfl⟩ := mem_image.1 hP
      obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_flt; rw [mem_range] at hi_lt
      rcases hcond with hi_low | ⟨hia, hib⟩
      · exfalso
        have hd2 : E.d = T.ell + 2 := by omega
        have hi0 : i = 0 := by omega
        subst hi0
        have hp_eq : E.d - 1 - T.ell = 1 := by omega
        have g_bal : classDeg T.toGraph (E.chainClass 0) (T.pSet 0) = some 1 := by
          rw [hchain0, hp_eq]
          exact classDeg_union_left
            (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr rfl))
            (T.classDeg_P0_c4_zero ha2 hab hb).2
        exact not_isBalancedWrt_of_isUnbalancedWrt hu (isBalancedWrt_of_classDeg_some g_bal)
      · have hb2 : T.b = T.a + 2 := by omega
        have hi_eq : i = T.a + 1 := by omega
        exact Or.inr (Or.inl ⟨hb2, hi_eq ▸ rfl⟩)
    · exfalso
      simp only [StandardEndData.mt_eq_cases] at hMt
      cases hsq : E.singQ with
      | none => simp [hsq] at hMt
      | some sq =>
        simp only [hsq, mem_singleton] at hMt; subst hMt
        have ht1 : E.t = 1 := (E.ht1_spec sq hsq).1
        by_cases hlp0 : E.lp = 0
        · have hc60 : T.c6 E.d E.c 0 = E.chainClass 0 := by
            simp [StandardEndData.chainClass_eq_ite, hlp0]
          exact not_isBalancedWrt_of_isUnbalancedWrt hu (isBalancedWrt_of_classDeg_some
            (hc60 ▸ (E.ht1_spec sq hsq).2.2.2.2.2.2.2.2.1))
        · have hend : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
            simp [StandardEndData.chainClass_eq_ite, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
          rw [← hend] at hu
          have g0 := (E.chainClass_end_non_singleton_zero hmax (j := j₀) (by dsimp [j₀]; omega)
            ht1 hch_all (hch_all 0 (Nat.zero_le _))
            (fun y hy ↦ by
              have hy' : y ∈ T.pSet (E.d - 1 - T.ell) ∪ T.c4 0 := hchain0 ▸ hy
              have hp_q1 : T.pSet (E.d - 1 - T.ell) ∈ colorPartition T.toGraph (E.q - 1) := by
                rw [E.partition_q_pred]
                exact mem_union_left _ <| mem_union_right _ <|
                  mem_image.2 ⟨E.d - 1 - T.ell, mem_filter.2 ⟨mem_range.2 (by omega),
                    Or.inl (by omega)⟩, rfl⟩
              have hc40_q1 : T.c4 0 ∈ colorPartition T.toGraph (E.q - 1) := by
                rw [E.partition_q_pred]
                exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
                  mem_union_right _ <| mem_image.2 ⟨0, mem_range.2 (by omega), rfl⟩
              rcases mem_union.1 hy' with hyp | hyc
              · rw [eq_colorClass_of_mem hp_q1 hyp, T.card_pSet (by omega)]
              · rw [eq_colorClass_of_mem hc40_q1 hyc]; simp only [LRTemplate.c4_eq_union]
                rw [card_union_of_disjoint (T.pSet_disjoint (by omega)),
                  T.card_pSet (by omega), T.card_pSet (by omega)]; decide)
            (fun e ↦ by have := E.chainClass_inj (Nat.zero_le _) (by omega) e; omega)
            (fun e ↦ by have := E.chainClass_inj (Nat.zero_le _) (by omega) e; omega)).2
          exact not_isBalancedWrt_of_isUnbalancedWrt hu (isBalancedWrt_of_classDeg_some g0)
  have hPa1_in : T.b = T.a + 2 → A = T.pSet (T.a + 1) ∨ B = T.pSet (T.a + 1) := fun hb2 ↦ by
    have hM_j0 : T.pSet (T.a + 1) ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]
      exact mem_union_left _ <| mem_union_right _ <| mem_image.2 ⟨T.a + 1,
        mem_filter.2 ⟨mem_range.2 (by omega), Or.inr ⟨by omega, by omega⟩⟩, rfl⟩
    have gp_M : classDeg T.toGraph (T.pSet (E.d - 1 - T.ell)) (T.pSet (T.a + 1)) =
        some (2 * (T.k22 (E.d - 1 - T.ell) (T.a + 1)).toNat) :=
      T.classDeg_pSet_k22 ha2 hab (by omega) (by omega) (by omega) (by omega) (by omega)
    have gc4_M : classDeg T.toGraph (T.c4 0) (T.pSet (T.a + 1)) = some 1 := by
      simp only [LRTemplate.c4_eq_union]
      exact classDeg_union_left
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
        (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inr (by omega)))
    have hu_M : IsUnbalancedWrt T.toGraph (E.chainClass 0) (T.pSet (T.a + 1)) :=
      isUnbalancedWrt_of_subsets (hchain0 ▸ subset_union_left) (hchain0 ▸ subset_union_right)
        gp_M gc4_M (by cases T.k22 (E.d - 1 - T.ell) (T.a + 1) <;> decide)
    exact ((hunb_iff _ hM_j0).1 hu_M).imp Eq.symm Eq.symm
  exact ⟨A, B, hsp_j0, hAm, hBm, hne_AB, hunb_iff,
    hcls A hAm ((hunb_iff A hAm).2 (Or.inl rfl)),
    hcls B hBm ((hunb_iff B hBm).2 (Or.inr rfl)), hPa1_in⟩

include hmax in
/-- Helper used in Lemmas 5.10–5.13: when `U` has uniform degree `4`, `T.b = T.a + 1`,
`0 < E.lp + E.t`, `E.chainStepDeg 0 = 1`, `W` is an optional `4`-regular-into-`U ∪ W` partner set
disjoint from `U ∪ E.chainClass 1` (`W = ∅` in Lemmas 5.12–5.13, `W = {s₁, s₂}` in Lemma 5.10),
`U` has all neighbors in `U ∪ W ∪ E.chainClass 1` with `≥ 3` into `U ∪ E.chainClass 1`, and
`IsSplitPair (r + 1) U (E.chainClass 1)` has `U ∪ E.chainClass 1 ≠ univ`, we reach a contradiction
(`4`-regular closed set or `3` unbalanced classes). -/
theorem StandardEndData.not_deg4_split_chainClass1 (hd_ge : T.ell + 1 ≤ E.d) (hb1 : T.b = T.a + 1)
    (hK : 0 < E.lp + E.t) (hstep1 : E.chainStepDeg 0 = 1)
    {r : ℕ} (hr1 : 1 ≤ r) (hr_lt : r + 1 < Fintype.card (LRVertex T))
    {U W : Finset (LRVertex T)} (hsp : IsSplitPair T.toGraph (r + 1) U (E.chainClass 1))
    (hch0_sub : E.chainClass 0 ⊆ U) (hU_deg4 : ∀ x ∈ U, T.toGraph.degree x = 4)
    (hU_cl : ∀ x ∈ U, degInto T.toGraph (U ∪ W ∪ E.chainClass 1) x = 4)
    (hU_in_U1 : ∀ x ∈ U, 3 ≤ degInto T.toGraph (U ∪ E.chainClass 1) x)
    (hW_cl : ∀ w ∈ W, degInto T.toGraph (U ∪ W) w = 4 ∧ T.toGraph.degree w = 4)
    (hU_ne_univ : U ∪ E.chainClass 1 ≠ univ)
    (hsing_mem : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ U ∪ W → E.singQ ≠ some s →
      T.singSet s ∈ colorPartition T.toGraph r)
    (_hUW_no_sq : ∀ sq : Fin T.nS, E.singQ = some sq → (.inr sq : LRVertex T) ∉ U ∪ W)
    (hUW_sing_no_sq : ∀ sq : Fin T.nS, E.singQ = some sq → ∀ s : Fin T.nS,
      (.inr s : LRVertex T) ∈ U ∪ W → T.singEdge sq s = false)
    (hpairs_in : ∀ i < T.nP, i < E.d - 1 - T.ell ∨ i = E.d - 1 - T.ell ∨ i = T.a ∨ i = T.b →
      T.pSet i ⊆ U) :
    False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, _, _, hchain0, _, _, _⟩ := E.d_gt_ell_setup hd_ge
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  obtain ⟨hUm, hch1m, hdisj_U1, hCr, hπr⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hr_lt hsp
  have hCr_mem : U ∪ E.chainClass 1 ∈ colorPartition T.toGraph r :=
    hCr ▸ (splitClass_spec hT.isLR hr_lt).1
  have hdeg_ch1 : ∀ y ∈ E.chainClass 1, T.toGraph.degree y = 4 := by
    rcases isSplitPair_dichotomy hT.isLR (by omega) hr_lt hsp with ⟨_, huniv, _⟩ | ⟨_, _, hsame⟩
    · exact absurd huniv hU_ne_univ
    · obtain ⟨u₀, hu₀⟩ := nonempty_of_mem_colorPartition hUm
      exact fun y hy ↦ (hsame y (mem_union_right _ hy) u₀ (mem_union_left _ hu₀)).trans
        (hU_deg4 u₀ hu₀)
  rcases E.chainClass1_deg4_cases hmax hK hdeg_ch1 with
    ⟨hlp0, ht1⟩ | ⟨hlp1, ht1, sq, hsq, hsp_sqc, hi_d1, hi_c, hi_n, hdeg_M1⟩
  · -- **`E.lp = 0, E.t = 1`**: `E.chainClass 1 = M_1 = P_{c-1} ∪ {sq}` (`deg = 4`, step `1`).
    obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
    have hspec := E.ht1_spec sq hsq
    have hsp_sqc : T.sp sq E.c = false := by
      simp only [StandardEndData.chainStepDeg_eq_ite] at hstep1
      simp only [hlp0, lt_irrefl, ↓reduceIte, hsq] at hstep1
      cases b : T.sp sq E.c <;> simp [b] at hstep1 ⊢
    have hsp_sqn : T.sp sq (T.nP - 1) = true := by
      have := hspec.2.2.2.2.2.1; rw [hsp_sqc] at this; exact this
    let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
    have hch1_eq : E.chainClass 1 = M1 := by
      simp [StandardEndData.chainClass_eq_ite, hlp0, hsq, M1]
    have hCr' : splitClass hT.isLR r hr_lt = U ∪ M1 := by
      rw [← hch1_eq]; exact hCr
    rw [hch1_eq] at hCr_mem hdeg_ch1 hU_cl hU_in_U1
    have hU_M1_pairs : ∀ i < T.nP, T.pSet i ⊆ U ∪ W ∪ M1 := fun i hi ↦ by
      by_cases hc1 : i = E.c - 1
      · exact hc1 ▸ subset_union_left.trans subset_union_right
      · exact ((hpairs_in i hi (by omega)).trans subset_union_left).trans subset_union_left
    have hsp_sq_other : ∀ i < T.nP, i ≠ E.c - 1 → i ≠ T.nP - 1 → T.sp sq i = false :=
      fun i hi hn1 hnn ↦ by
      by_cases hi_a : i = T.a
      · exact hi_a ▸ (show E.c = T.a by omega) ▸ hsp_sqc
      · by_cases hi_b : i = T.b
        · exact absurd (by omega) hnn
        · by_cases hi_d1 : i = E.d - 1
          · exact hi_d1 ▸ (hspec.2.2.2.2.2.2.1.trans hsp_sqc)
          · cases b : T.sp sq i
            · rfl
            · exfalso
              have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
                rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [M1])
              have hPi_q1 : T.pSet i ∈ colorPartition T.toGraph (E.q - 1) := by
                rw [E.partition_q_pred]
                exact mem_union_left _ <| mem_union_right _ <|
                  mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 hi, Or.inl (by omega)⟩, rfl⟩
              have hbal := isBalancedWrt_of_mem_succ
                (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
                  rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hPi_q1
              have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
                (T.classDeg_pSet_k22 ha2 hab (i := E.c - 1) (j := i)
                  (by omega) (by omega) (by omega) (by omega) (by omega))
                (T.classDeg_pSet_singSet ha2 hab (i := i) hi sq).2
              rw [b] at he
              have hk_t : T.k22 (E.c - 1) i = true := by
                cases c : T.k22 (E.c - 1) i <;> simp [c] at he ⊢
              rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | hi1
              · rw [(hT.k22_zero_at_zero hmax (E.c - 1)).2] at hk_t; cases hk_t
              · have := (hT.interior_of_k22_eq_true hmax (by omega) (by omega)
                  ((T.k22_symm i (E.c - 1)).trans hk_t)).2.1 sq
                rw [b] at this; cases this
    have hM1_bal_sing : ∀ s : Fin T.nS, s ≠ sq → T.sp s (E.c - 1) = T.singEdge sq s :=
      fun s hne ↦ by
      have hM1_q : M1 ∈ colorPartition T.toGraph E.q := by
        rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp [M1])
      have hs_q1 : T.singSet s ∈ colorPartition T.toGraph (E.q - 1) := by
        rw [E.partition_q_pred]
        exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s,
            fun e ↦ hne (Option.some.inj (hsq.symm.trans e)).symm⟩, rfl⟩
      have hbal := isBalancedWrt_of_mem_succ
        (show M1 ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
          rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs_q1
      have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
        (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s).1
        (T.classDeg_singSet_singSet ha2 hab sq s)
      cases b1 : T.sp s (E.c - 1) <;> cases b2 : T.singEdge sq s <;> simp [b1, b2] at he ⊢
    cases hsp1 : T.sp sq (E.c - 1)
    · -- `sp sq (c - 1) = false`: `singSingCount sq = 2` → 3 unbalanced (`U ∪ M1, {t₁}, {t₂}`).
      have hspc_sq1 : T.singPairCount sq = 1 := by
        have f : (range T.nP).filter (fun i ↦ T.sp sq i) = {T.nP - 1} := by
          ext i; simp only [mem_filter, mem_range, mem_singleton]
          refine ⟨fun ⟨hi, hs⟩ ↦ ?_, fun h ↦ ⟨by omega, h ▸ hsp_sqn⟩⟩
          by_contra hnn; by_cases h1 : i = E.c - 1
          · rw [h1, hsp1] at hs; cases hs
          · rw [hsp_sq_other i hi h1 hnn] at hs; cases hs
        simp only [LRTemplate.singPairCount_eq_card]; rw [f, card_singleton]
      have hss_sq2 : T.singSingCount sq = 2 := by
        have := T.degree_sing_eq ha2 hab sq
        have := hdeg_ch1 (.inr sq) (mem_union_right _ (mem_singleton_self _)); omega
      obtain ⟨t₁, t₂, ht₁, ht₂, ht12⟩ := one_lt_card_iff.1 (by
        simp only [LRTemplate.singSingCount_eq_card] at hss_sq2; omega :
        1 < (univ.filter (fun s : Fin T.nS ↦ T.singEdge sq s)).card)
      have hse1 : T.singEdge sq t₁ = true := (mem_filter.1 ht₁).2
      have hse2 : T.singEdge sq t₂ = true := (mem_filter.1 ht₂).2
      have ht_ok : ∀ t, T.singEdge sq t = true → t ≠ sq ∧ (.inr t : LRVertex T) ∉ U ∪ W :=
        fun t hse ↦
        ⟨fun e ↦ (by rw [e, T.singEdge_irrefl] at hse; cases hse),
         fun hm ↦ (by rw [hUW_sing_no_sq sq hsq t hm] at hse; cases hse)⟩
      obtain ⟨ht1_ne_sq, ht1_not_UW⟩ := ht_ok t₁ hse1
      obtain ⟨ht2_ne_sq, ht2_not_UW⟩ := ht_ok t₂ hse2
      have ht1_mem : T.singSet t₁ ∈ colorPartition T.toGraph r :=
        hsing_mem t₁ ht1_not_UW (fun e ↦ ht1_ne_sq (Option.some.inj (hsq.symm.trans e)).symm)
      have ht2_mem : T.singSet t₂ ∈ colorPartition T.toGraph r :=
        hsing_mem t₂ ht2_not_UW (fun e ↦ ht2_ne_sq (Option.some.inj (hsq.symm.trans e)).symm)
      obtain ⟨u₀, hu₀⟩ := nonempty_of_mem_colorPartition hUm
      have hsq_M1 : (.inr sq : LRVertex T) ∈ M1 := mem_union_right _ (mem_singleton_self _)
      have ht_not_Cr : ∀ t, T.singEdge sq t = true → (.inr t : LRVertex T) ∉ U ∪ M1 :=
        fun t hse hm ↦ by
        rcases mem_union.1 hm with hU | hM
        · exact (ht_ok t hse).2 (mem_union_left _ hU)
        · rcases mem_union.1 hM with hp | hs
          · simp [LRTemplate.pSet_eq_dite,
            LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
          · exact (ht_ok t hse).1 (Sum.inr.inj (mem_singleton.1 hs))
      have hne_Cr_t1 : U ∪ M1 ≠ T.singSet t₁ := fun e ↦
        ht_not_Cr t₁ hse1 (e ▸ mem_singleton_self _)
      have hne_Cr_t2 : U ∪ M1 ≠ T.singSet t₂ := fun e ↦
        ht_not_Cr t₂ hse2 (e ▸ mem_singleton_self _)
      have hne_t1_t2 : T.singSet t₁ ≠ T.singSet t₂ := fun e ↦ ht12 (T.singSet_inj e)
      have hu_t : ∀ t, T.singEdge sq t = true →
          IsUnbalancedWrt T.toGraph (splitClass hT.isLR r hr_lt) (T.singSet t) := fun t hse ↦ by
        rw [hCr', isUnbalancedWrt_iff]
        refine ⟨u₀, mem_union_left _ hu₀, .inr sq, mem_union_right _ hsq_M1, ?_⟩
        have hu0_0 : degInto T.toGraph (T.singSet t) u₀ = 0 := by
          have hd := (hU_cl u₀ hu₀).trans (hU_deg4 u₀ hu₀).symm
          exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hd).2 (T.singSet t)
            (disjoint_singleton_right.2 fun hm ↦ by
              rcases mem_union.1 hm with hUW | hM
              · exact (ht_ok t hse).2 hUW
              · exact ht_not_Cr t hse (mem_union_right _ hM))
        have hsq_1 : degInto T.toGraph (T.singSet t) (.inr sq) = 1 := by
          have g := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq t)).2
            (.inr sq) (mem_singleton_self _)
          simpa [hse] using g
        omega
      have hu_self : IsUnbalancedWrt T.toGraph (splitClass hT.isLR r hr_lt) (U ∪ M1) := by
        rw [hCr', isUnbalancedWrt_iff]
        refine ⟨u₀, mem_union_left _ hu₀, .inr sq, mem_union_right _ hsq_M1, ?_⟩
        have hu0_ge3 := hU_in_U1 u₀ hu₀
        have hsq_le2 : degInto T.toGraph (U ∪ M1) (.inr sq) ≤ 2 := by
          have hdisj_t : Disjoint (U ∪ M1) ({.inr t₁, .inr t₂} : Finset (LRVertex T)) :=
            disjoint_iff_ne.2 fun a ha b hb ↦ by
              simp only [mem_insert, mem_singleton] at hb
              rcases hb with rfl | rfl <;> exact fun e ↦ ht_not_Cr _ (by assumption) (e ▸ ha)
          have hd_t : degInto T.toGraph ({.inr t₁, .inr t₂} : Finset (LRVertex T)) (.inr sq) =
            2 := by
            rw [show ({.inr t₁, .inr t₂} : Finset (LRVertex T)) = T.singSet t₁ ∪ T.singSet t₂ by
                ext x; simp [LRTemplate.singSet_eq_singleton],
              degInto_union (T.singSet_disjoint ht12)]
            have g1 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq t₁)).2
              (.inr sq) (mem_singleton_self _)
            have g2 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab sq t₂)).2
              (.inr sq) (mem_singleton_self _)
            simp only [hse1, hse2, Bool.toNat_true] at g1 g2; omega
          have hsum := degInto_le_degree (G := T.toGraph)
            ((U ∪ M1) ∪ {.inr t₁, .inr t₂}) (.inr sq)
          rw [degInto_union hdisj_t, hd_t, hdeg_ch1 (.inr sq) hsq_M1] at hsum; omega
        omega
      exact not_three_unbalanced hT.isLR (by omega) hr_lt hCr_mem ht1_mem ht2_mem
        hne_Cr_t1 hne_Cr_t2 hne_t1_t2 hu_self (hu_t t₁ hse1) (hu_t t₂ hse2)
    · -- `sp sq (c - 1) = true`: `U ∪ W ∪ M1` is `4`-regular closed → contradiction.
      obtain ⟨_, _, hse_sq0⟩ := hT.sing_full_of_two_pairs hmax (by omega : E.c - 1 ≠ T.nP - 1)
        hsp1 hsp_sqn
      have hspc_c1_1 : T.spCount (E.c - 1) = 1 := by
        have f : univ.filter (fun s : Fin T.nS ↦ T.sp s (E.c - 1)) = {sq} :=
          eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hsp1⟩, fun s hs ↦ by
            by_contra hne; have := (hM1_bal_sing s hne).trans (hse_sq0 s)
            rw [(mem_filter.1 hs).2] at this; cases this⟩
        simp only [LRTemplate.spCount_eq_card]; rw [f, card_singleton]
      have hM1_cl : ∀ y ∈ M1, degInto T.toGraph (U ∪ W ∪ M1) y = 4 := fun y hy ↦ by
        refine (degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans (hdeg_ch1 y hy)
        rcases w with ⟨j, β⟩ | s'
        · exact hU_M1_pairs j.1 j.2 (by cases β <;> simp [LRTemplate.pSet_eq_dite, j.2,
          LRTemplate.pairSet_eq_pair])
        · rcases mem_union.1 hy with hp | hs
          · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 hp
            rw [T.toGraph_adj_iff ha2 hab] at hadj; simp only [LRTemplate.adjBool_eq_match] at hadj
            have hsp' : T.sp s' (E.c - 1) = true := by
              simpa [LRTemplate.sp_eq_dite, show E.c - 1 < T.nP by omega] using hadj
            have hs_eq : s' = sq := T.eq_of_spCount_eq_one hspc_c1_1 hsp' hsp1
            exact mem_union_right _ (mem_union_right _ (hs_eq ▸ mem_singleton_self _))
          · rw [mem_singleton.1 hs, T.toGraph_adj_iff ha2 hab] at hadj
            simp only [LRTemplate.adjBool_eq_match] at hadj
            rw [hse_sq0 s'] at hadj; cases hadj
      exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
        ⟨.inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩
        (S := U ∪ W ∪ M1) (d := 4) fun v hv ↦ by
          rcases mem_union.1 hv with hUW | hM
          · rcases mem_union.1 hUW with hU | hW
            · exact ⟨hU_cl v hU, hU_deg4 v hU⟩
            · refine ⟨le_antisymm ((degInto_le_degree _ _).trans (hW_cl v hW).2.le) ?_,
                (hW_cl v hW).2⟩
              exact (hW_cl v hW).1.ge.trans (degInto_mono (G := T.toGraph) subset_union_left v)
          · exact ⟨hM1_cl v hM, hdeg_ch1 v hM⟩
  · -- **`E.lp = 1, E.t = 1, Layout 1B`**: `U ∪ W ∪ E.chainClass 1 ∪ M1` is `4`-regular closed.
    let M1 := T.pSet (E.c - 1) ∪ T.singSet sq
    let S := U ∪ W ∪ E.chainClass 1 ∪ M1
    have hch1_eq : E.chainClass 1 = T.c6 E.d E.c 0 := by
      simp [StandardEndData.chainClass_eq_ite, hlp1]
    have hch2_eq : E.chainClass 2 = M1 := by
      simp [StandardEndData.chainClass_eq_ite, hlp1, hsq, M1]
    have gM1_ch1 : classDeg T.toGraph M1 (E.chainClass 1) = some 4 := by
      rw [hch1_eq]
      simpa [M1, hsp_sqc] using (E.ht1_spec sq hsq).2.2.2.2.2.2.2.2.2.1
    exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
      ⟨.inr sq, mem_union_right _ (mem_union_right _ (mem_singleton_self _))⟩
      (S := S) (d := 4) fun v hv ↦ by
        rcases mem_union.1 hv with hUW1 | hM
        · rcases mem_union.1 hUW1 with hUW | h1
          · rcases mem_union.1 hUW with hU | hW
            · refine ⟨le_antisymm ((degInto_le_degree _ _).trans (hU_deg4 v hU).le) ?_,
                hU_deg4 v hU⟩
              exact (hU_cl v hU).ge.trans (degInto_mono (G := T.toGraph) subset_union_left v)
            · refine ⟨le_antisymm ((degInto_le_degree _ _).trans (hW_cl v hW).2.le) ?_,
                (hW_cl v hW).2⟩
              exact (hW_cl v hW).1.ge.trans
                (degInto_mono (G := T.toGraph) (subset_union_left.trans subset_union_left) v)
          · refine ⟨(degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans (hdeg_ch1 v h1),
              hdeg_ch1 v h1⟩
            have hmem := E.adj_mem_chainClass_neighbors hmax (k := 1) le_rfl (by omega) h1 hadj
            simp only [show 1 < E.lp + E.t by omega, ↓reduceIte] at hmem
            rcases mem_union.1 hmem with h01 | h2
            · rcases mem_union.1 h01 with h0 | h1'
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (hch0_sub h0)))
              · exact mem_union_left _ (mem_union_right _ h1')
            · exact mem_union_right _ (hch2_eq ▸ h2)
        · refine ⟨le_antisymm ((degInto_le_degree _ _).trans (hdeg_M1 v hM).le) ?_, hdeg_M1 v hM⟩
          have hd4 := (classDeg_eq_some_iff.1 gM1_ch1).2 v hM
          exact hd4.ge.trans
            (degInto_mono (G := T.toGraph) (subset_union_right.trans subset_union_left) v)

include hmax in
private lemma lem_l12_two_singletons_wlog (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    (hb1 : T.b = T.a + 1) {s₁ s₂ : Fin T.nS}
    (hs₁_q : T.singSet s₁ ∈ E.singAtQ) (hs₂_q : T.singSet s₂ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.singSet s₁) (T.singSet s₂))
    (hs1_p : T.sp s₁ (E.d - 1 - T.ell) = true) (hs1_a : T.sp s₁ T.a = false)
    (hs1_b : T.sp s₁ T.b = false)
    (hs2_p : T.sp s₂ (E.d - 1 - T.ell) = false) (hs2_a : T.sp s₂ T.a = true)
    (hs2_b : T.sp s₂ T.b = true) : False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, hsp_j0_succ, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  have hs12 : s₁ ≠ s₂ := fun e ↦ by rw [e, hs2_p] at hs1_p; cases hs1_p
  have hs_neq : ∀ s : Fin T.nS, T.singSet s ∈ E.singAtQ → E.singQ ≠ some s := fun s hs e ↦ by
    simp only [StandardEndData.singAtQ_eq_image, mem_image, mem_filter, mem_univ, true_and] at hs
    obtain ⟨s', hs', he⟩ := hs
    exact hs' ((T.singSet_inj he) ▸ e)
  obtain ⟨hdeg_s2, hsp_s2_o, hse_s2⟩ :=
    hT.sing_full_of_two_pairs hmax (by omega : T.a ≠ T.b) hs2_a hs2_b
  have hdisj_p_c4 : Disjoint (T.pSet p) (T.c4 0) :=
    disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
  have gs1_ch0 : classDeg T.toGraph (T.singSet s₁) (E.chainClass 0) = some 2 := by
    rw [hchain0]
    simpa [p, hs1_p, hs1_a, hs1_b] using classDeg_union_right hdisj_p_c4
      (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) s₁).2
      (classDeg_union_right (T.pSet_disjoint (by omega))
        (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₁).2
        (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₁).2)
  have gs2_ch0 : classDeg T.toGraph (T.singSet s₂) (E.chainClass 0) = some 4 := by
    rw [hchain0]
    simpa [p, hs2_p, hs2_a, hs2_b] using classDeg_union_right hdisj_p_c4
      (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) s₂).2
      (classDeg_union_right (T.pSet_disjoint (by omega))
        (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₂).2
        (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₂).2)
  have hW_ne_univ : T.singSet s₁ ∪ T.singSet s₂ ≠ univ := fun e ↦ by
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := T.a) (by omega)
    have hm : x ∈ T.singSet s₁ ∪ T.singSet s₂ := e ▸ mem_univ x
    obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 hx
    simp [LRTemplate.singSet_eq_singleton] at hm
  obtain ⟨hj0_ge2, _, hsame_W⟩ : 2 ≤ j₀ ∧ T.singSet s₁ ∪ T.singSet s₂ ≠ univ ∧
      ∀ u ∈ T.singSet s₁ ∪ T.singSet s₂, ∀ v ∈ T.singSet s₁ ∪ T.singSet s₂,
        T.toGraph.degree u = T.toGraph.degree v := by
    rcases isSplitPair_dichotomy hT.isLR hj0_ge1 (by omega) hsp_j0 with
      ⟨_, hu, _⟩ | h
    · exact absurd hu hW_ne_univ
    · exact h
  have hdeg_s1 : T.toGraph.degree (.inr s₁) = 4 :=
    (hsame_W (.inr s₁) (mem_union_left _ (mem_singleton_self _))
      (.inr s₂) (mem_union_right _ (mem_singleton_self _))).trans hdeg_s2
  let W := T.singSet s₁ ∪ T.singSet s₂
  have hj1_lt : (j₀ - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
  obtain ⟨_, _, _, hCr_j1, hπ_j1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
    hj1_lt (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
  rw [Nat.add_sub_cancel, show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] at hπ_j1
  have hCr_j1' : splitClass hT.isLR (j₀ - 1) hj1_lt = W := by convert hCr_j1 using 2; omega
  have hW_mem_j1 : W ∈ colorPartition T.toGraph (j₀ - 1) := by rw [hπ_j1]; exact mem_insert_self _ _
  have hch_mem_j0 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j₀ := fun k hk ↦ by
    rw [hπ_j0]
    by_cases hkl : k ≤ E.lp
    · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ <|
        mem_image.2 ⟨k, mem_Iic.2 hkl, rfl⟩
    · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
      have hk_eq : k = E.lp + 1 := by have := E.ht; omega
      subst hk_eq
      exact mem_union_right _ (by
        simp [StandardEndData.chainClass_eq_ite, StandardEndData.mt_eq_cases,
          show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq])
  have hch_mem_j1 : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph (j₀ - 1) :=
    fun k hk ↦ by
      rw [hπ_j1]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hch_mem_j0 k hk⟩⟩)
      · have hc := congrArg Finset.card e
        have h3 := E.card_chainClass_ge_three (m := k) hk
        rw [T.card_singSet] at hc; omega
      · have hc := congrArg Finset.card e
        have h3 := E.card_chainClass_ge_three (m := k) hk
        rw [T.card_singSet] at hc; omega
  have hch0_mem_j1 := hch_mem_j1 0 (Nat.zero_le _)
  have hu_ch0 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 1) hj1_lt)
      (E.chainClass 0) := by
    rw [hCr_j1']
    exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gs1_ch0 gs2_ch0
      (by decide)
  obtain ⟨_, _, A₁, B₁, hsp_j1_raw, hA1m, hB1m, hdisj_A1B1, _, _, _⟩ :=
    splitClass_spec hT.isLR (i := j₀ - 2) (by dsimp [j₀]; omega)
  have hsub21 : (j₀ - 2) + 1 = j₀ - 1 := by dsimp [j₀]; omega
  rw [hsub21] at hsp_j1_raw hA1m hB1m
  have hunb_j1 := ((lem_work_backwards hT.isLR hT.hcard_gt1 hj1_lt).2 (by dsimp [j₀]; omega)
    hsp_j1_raw).1
  have hch0_in : E.chainClass 0 = A₁ ∨ E.chainClass 0 = B₁ :=
    (hunb_j1 _ hch0_mem_j1).1 hu_ch0
  obtain ⟨B', hB'm, hsp_j1, hne_ch0_B'⟩ :
      ∃ B', B' ∈ colorPartition T.toGraph (j₀ - 1) ∧
        IsSplitPair T.toGraph (j₀ - 1) (E.chainClass 0) B' ∧ E.chainClass 0 ≠ B' := by
    rcases hch0_in with rfl | rfl
    · exact ⟨B₁, hB1m, hsp_j1_raw, fun e ↦ Finset.disjoint_left.1 hdisj_A1B1
        (nonempty_of_mem_colorPartition hA1m).choose_spec
        (e ▸ (nonempty_of_mem_colorPartition hA1m).choose_spec)⟩
    · exact ⟨A₁, hA1m, hsp_j1_raw.symm, fun e ↦ Finset.disjoint_left.1 hdisj_A1B1
        (nonempty_of_mem_colorPartition hA1m).choose_spec
        (e.symm ▸ (nonempty_of_mem_colorPartition hA1m).choose_spec)⟩
  have hdisj_ch0_B' : Disjoint (E.chainClass 0) B' :=
    disjoint_of_mem_colorPartition hch0_mem_j1 hB'm hne_ch0_B'
  have gs2_B' : classDeg T.toGraph (T.singSet s₂) B' = some 0 := by
    rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]
    congr 1
    have hd4 : degInto T.toGraph (E.chainClass 0) (.inr s₂) = T.toGraph.degree (.inr s₂) :=
      ((classDeg_eq_some_iff.1 gs2_ch0).2 (.inr s₂) (mem_singleton_self _)).trans hdeg_s2.symm
    exact (adj_mem_and_degInto_zero_of_degInto_eq_degree hd4).2 B' hdisj_ch0_B'
  have gs1_B' : classDeg T.toGraph (T.singSet s₁) B' = some 2 := by
    have g1 : classDeg T.toGraph (T.singSet s₁) B' = some (degInto T.toGraph B' (.inr s₁)) := by
      rw [LRTemplate.singSet_eq_singleton, classDeg_singleton_left]
    have heq := (equal_opposite_deg_diff hT.isLR (by dsimp [j₀]; omega) hj1_lt hsp_j1
      (by simpa [show (j₀ - 1) + 1 = j₀ by dsimp [j₀]; omega] using hsp_j0)
      gs1_ch0 g1 gs2_ch0 gs2_B').1
    rw [show degInto T.toGraph B' (.inr s₁) = 2 by omega] at g1; exact g1
  have hdeg_s1_B' : degInto T.toGraph B' (.inr s₁) = 2 :=
    (classDeg_eq_some_iff.1 gs1_B').2 (.inr s₁) (mem_singleton_self _)
  -- Classify `B' ∈ colorPartition (j₀ - 1)`: must be `T.pSet 0` with `E.d = T.ell + 2`!
  have hB'_eq_P0 : E.d = T.ell + 2 ∧ B' = T.pSet 0 ∧ T.sp s₁ 0 = true := by
    have hB'm' := hB'm; rw [hπ_j1] at hB'm'
    rcases mem_insert.1 hB'm' with rfl | hBe
    · exfalso
      have h0 : degInto T.toGraph W (.inr s₁) = 0 := by
        dsimp [W]
        rw [degInto_union (by simp [LRTemplate.singSet_eq_singleton, hs12])]
        have g1 : degInto T.toGraph (T.singSet s₁) (.inr s₁) = 0 := by
          rw [LRTemplate.singSet_eq_singleton, degInto_singleton]; simp
        have g2 : degInto T.toGraph (T.singSet s₂) (.inr s₁) = 0 := by
          have := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₁ s₂)).2
            (.inr s₁) (mem_singleton_self _)
          simpa [(T.singEdge_symm s₁ s₂).trans (hse_s2 s₁)] using this
        omega
      dsimp [W] at h0; omega
    · have hB0 := (mem_erase.1 (mem_erase.1 hBe).2).2
      rw [hπ_j0] at hB0
      simp only [mem_union] at hB0
      rcases hB0 with ((hSing | hCh) | hP) | hMt
      · exfalso
        obtain ⟨s', _, rfl⟩ := mem_image.1 hSing
        have := degInto_le_card (G := T.toGraph) (T.singSet s') (.inr s₁)
        rw [T.card_singSet] at this; omega
      · exfalso
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hCh; rw [mem_Iic] at hk
        by_cases hk0 : k = 0
        · exact hne_ch0_B' (hk0 ▸ rfl)
        · have hsp_c6 : ∀ i ∈ ({E.d - 1 - (E.lp - k), E.c + (E.lp - k),
              T.nP - 1 - (E.lp - k)} : Finset ℕ), T.sp s₁ i = false := fun i hi ↦ by
            have hh_lt : E.lp - k < E.lp := by omega
            by_cases hh0 : E.lp - k = 0
            · rcases E.ht with ht0 | ht1
              · obtain ⟨_, _, _, _, _, _, _, _, s1, s2, s3⟩ :=
                  E.obs_degree_bottom6_t0 hmax (by omega) ht0
                simp only [mem_insert, mem_singleton, hh0, Nat.sub_zero, Nat.add_zero] at hi
                rcases hi with rfl | rfl | rfl
                · rw [show E.d - 1 = E.c - 1 by omega]; exact (T.spCount_eq_zero_iff _).1 s1 s₁
                · exact (T.spCount_eq_zero_iff _).1 s2 s₁
                · exact (T.spCount_eq_zero_iff _).1 s3 s₁
              · obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
                have hs1_nq : s₁ ≠ sq := fun e ↦ hs_neq s₁ hs₁_q (e ▸ hsq)
                obtain ⟨f1, f2, f3⟩ :=
                  E.sp_bottom6_t1_eq_false_of_ne_sq hmax (by omega) hsq s₁ hs1_nq
                simp only [mem_insert, mem_singleton, hh0, Nat.sub_zero, Nat.add_zero] at hi
                rcases hi with rfl | rfl | rfl
                · exact f1
                · exact f2
                · exact f3
            · obtain ⟨_, _, _, _, _, _, _, s1, s2, s3⟩ :=
                E.obs_degree_middle6 hmax (by omega : 1 ≤ E.lp - k) hh_lt
              simp only [mem_insert, mem_singleton] at hi
              rcases hi with rfl | rfl | rfl
              · exact (T.spCount_eq_zero_iff _).1 s1 s₁
              · exact (T.spCount_eq_zero_iff _).1 s2 s₁
              · exact (T.spCount_eq_zero_iff _).1 s3 s₁
          have hch_k : E.chainClass k = T.c6 E.d E.c (E.lp - k) := by
            simp [StandardEndData.chainClass_eq_ite, hk]
          rw [hch_k] at hdeg_s1_B'
          have hd0 : degInto T.toGraph (T.c6 E.d E.c (E.lp - k)) (.inr s₁) = 0 := by
            simp only [LRTemplate.c6_eq_union]
            have d1 : Disjoint (T.pSet (E.d - 1 - (E.lp - k)))
                (T.pSet (E.c + (E.lp - k)) ∪ T.pSet (T.nP - 1 - (E.lp - k))) :=
              disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩
            have g := classDeg_union_right d1
              (T.classDeg_pSet_singSet ha2 hab (i := E.d - 1 - (E.lp - k)) (by omega) s₁).2
              (classDeg_union_right (T.pSet_disjoint (by omega))
                (T.classDeg_pSet_singSet ha2 hab (i := E.c + (E.lp - k)) (by omega) s₁).2
                (T.classDeg_pSet_singSet ha2 hab (i := T.nP - 1 - (E.lp - k)) (by omega) s₁).2)
            have f1 := hsp_c6 (E.d - 1 - (E.lp - k)) (by simp)
            have f2 := hsp_c6 (E.c + (E.lp - k)) (by simp)
            have f3 := hsp_c6 (T.nP - 1 - (E.lp - k)) (by simp)
            simpa [f1, f2, f3] using (classDeg_eq_some_iff.1 g).2 (.inr s₁) (mem_singleton_self _)
          omega
      · obtain ⟨i, hi_flt, rfl⟩ := mem_image.1 hP
        obtain ⟨hi_lt, hcond⟩ := mem_filter.1 hi_flt; rw [mem_range] at hi_lt
        have hd2 : E.d = T.ell + 2 := by omega
        have hi0 : i = 0 := by omega
        subst hi0
        have g0 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := 0) hi_lt s₁).2).2
          (.inr s₁) (mem_singleton_self _)
        rw [hdeg_s1_B'] at g0
        have hs1_0 : T.sp s₁ 0 = true := by cases b : T.sp s₁ 0 <;> simp [b] at g0 ⊢
        exact ⟨hd2, rfl, hs1_0⟩
      · exfalso
        simp only [StandardEndData.mt_eq_cases] at hMt
        cases hsq : E.singQ with
        | none => simp [hsq] at hMt
        | some sq =>
          simp only [hsq, mem_singleton] at hMt; subst hMt
          have hspec := E.ht1_spec sq hsq
          have hs1_nq : s₁ ≠ sq := fun e ↦ hs_neq s₁ hs₁_q (e ▸ hsq)
          have hM1_q : T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph E.q := by
            rw [hspec.2.2.2.1]; exact mem_union_right _ (by simp)
          have hs1_q1 : T.singSet s₁ ∈ colorPartition T.toGraph (E.q - 1) := by
            rw [E.partition_q_pred]
            exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
              mem_image.2 ⟨s₁, mem_filter.2 ⟨mem_univ s₁, hs_neq s₁ hs₁_q⟩, rfl⟩
          have hbal := isBalancedWrt_of_mem_succ
            (show T.pSet (E.c - 1) ∪ T.singSet sq ∈ colorPartition T.toGraph ((E.q - 1) + 1) by
              rw [show (E.q - 1) + 1 = E.q by have := E.hq_ge2; omega]; exact hM1_q) hs1_q1
          have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
            (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s₁).1
            (T.classDeg_singSet_singSet ha2 hab sq s₁)
          have hd_eq : degInto T.toGraph (T.pSet (E.c - 1) ∪ T.singSet sq) (.inr s₁) =
              2 * (T.sp s₁ (E.c - 1)).toNat + (T.singEdge sq s₁).toNat := by
            rw [degInto_union (T.pSet_disjoint_singSet _ _)]
            have g1 := (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := E.c - 1) (by omega) s₁).2).2
              (.inr s₁) (mem_singleton_self _)
            have g2 := (classDeg_eq_some_iff.1 (T.classDeg_singSet_singSet ha2 hab s₁ sq)).2
              (.inr s₁) (mem_singleton_self _)
            rw [T.singEdge_symm s₁ sq] at g2; omega
          cases b1 : T.sp s₁ (E.c - 1) <;> cases b2 : T.singEdge sq s₁ <;>
            simp [b1, b2] at he hd_eq <;> omega
  obtain ⟨hd2, rfl, hs1_0⟩ := hB'_eq_P0
  have hp1 : E.d - 1 - T.ell = 1 := by omega
  rw [hp1] at hs1_p hs2_p hchain0
  obtain ⟨_, hsp_s1_o, hse_s1⟩ :=
    hT.sing_full_of_two_pairs hmax (by decide : (0 : ℕ) ≠ 1) hs1_0 hs1_p
  -- `P_0` has `deg = 4` (`P_1, P_a, P_b, s₁`), so `E.chainClass 0` has `deg = 4` too!
  let U := E.chainClass 0 ∪ T.pSet 0
  have hU_ne_univ : U ≠ univ := fun e ↦ by
    have hm : (.inr s₁ : LRVertex T) ∈ U := e ▸ mem_univ _
    rcases mem_union.1 hm with hc | hp0
    · rw [hchain0] at hc
      simp only [LRTemplate.c4_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
        mem_union] at hc
      rcases hc with h | h | h <;> (split_ifs at h <;> simp at h)
    · simp [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hp0
      split_ifs at hp0 <;> simp at hp0
  have hj0_ge3 : 3 ≤ j₀ := by
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_j1 with
      ⟨_, hu, _⟩ | ⟨h2, _, _⟩
    · exact absurd hu hU_ne_univ
    · omega
  have hsame_U : ∀ x ∈ U, ∀ y ∈ U, T.toGraph.degree x = T.toGraph.degree y := by
    rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_j1 with
      ⟨_, hu, _⟩ | ⟨_, _, hs⟩
    · exact absurd hu hU_ne_univ
    · exact hs
  have hdeg_P0_4 : ∀ x ∈ T.pSet 0, T.toGraph.degree x = 4 := fun x hx ↦ by
    have hd_ge : 4 ≤ T.toGraph.degree x := by
      have hsub : T.pSet 1 ∪ T.pSet T.a ∪ T.pSet T.b ∪ T.singSet s₁ ⊆ univ := subset_univ _
      have h4 : degInto T.toGraph (E.chainClass 0 ∪ T.singSet s₁) x = 4 := by
        rw [degInto_union (by
          rw [hchain0]; refine disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _,
            disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩⟩)]
        have gch : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 3 := by
          rw [hchain0]
          exact classDeg_union_right
            (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩)
            (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
            (T.classDeg_P0_c4_zero ha2 hab hb).1
        have gs := (classDeg_eq_some_iff.1
          (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₁).1).2 x hx
        rw [(classDeg_eq_some_iff.1 gch).2 x hx, gs, hs1_0]; rfl
      exact h4 ▸ degInto_le_degree _ x
    have := hmax x; omega
  have hdeg_U4 : ∀ x ∈ U, T.toGraph.degree x = 4 := fun x hx ↦ by
    obtain ⟨x₀, hx₀⟩ := T.pSet_nonempty (m := 0) (by omega)
    exact (hsame_U x hx x₀ (mem_union_right _ hx₀)).trans (hdeg_P0_4 x₀ hx₀)
  have hU_no_sing : ∀ s : Fin T.nS, (.inr s : LRVertex T) ∉ U := fun s hm ↦ by
    rcases mem_union.1 hm with hc | hp0
    · rw [hchain0] at hc
      simp only [LRTemplate.c4_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
        mem_union] at hc
      rcases hc with h | h | h <;> (split_ifs at h <;> simp at h)
    · simp [LRTemplate.pSet_eq_dite,
      LRTemplate.pairSet_eq_pair] at hp0; split_ifs at hp0 <;> simp at hp0
  have hW_cl : ∀ w ∈ W, degInto T.toGraph (U ∪ W) w = 4 ∧ T.toGraph.degree w = 4 := fun w hw ↦ by
    rcases mem_union.1 hw with hw1 | hw2
    · rw [mem_singleton.1 hw1]
      have hd : degInto T.toGraph (T.pSet 0 ∪ T.pSet 1) (.inr s₁) = 4 := by
        rw [degInto_union (T.pSet_disjoint (by omega))]
        have g0 := (classDeg_eq_some_iff.1
          (T.classDeg_pSet_singSet ha2 hab (i :=
            0) (by omega) s₁).2).2 (.inr s₁) (mem_singleton_self _)
        have g1 := (classDeg_eq_some_iff.1
          (T.classDeg_pSet_singSet ha2 hab (i :=
            1) (by omega) s₁).2).2 (.inr s₁) (mem_singleton_self _)
        simp [hs1_0, hs1_p] at g0 g1; omega
      have hsub : T.pSet 0 ∪ T.pSet 1 ⊆ U ∪ W := union_subset
        (subset_union_right.trans subset_union_left)
        ((hchain0 ▸ subset_union_left).trans (subset_union_left.trans subset_union_left))
      exact ⟨le_antisymm ((degInto_le_degree _ _).trans hdeg_s1.le)
        (hd.ge.trans (degInto_mono (G := T.toGraph) hsub (.inr s₁))),
        hdeg_s1⟩
    · rw [mem_singleton.1 hw2]
      have hsub : E.chainClass 0 ⊆ U ∪ W := subset_union_left.trans subset_union_left
      have hd := (classDeg_eq_some_iff.1 gs2_ch0).2 (.inr s₂) (mem_singleton_self _)
      exact ⟨le_antisymm ((degInto_le_degree _ _).trans hdeg_s2.le)
        (hd.ge.trans (degInto_mono (G := T.toGraph) hsub (.inr s₂))),
        hdeg_s2⟩
  by_cases hK : E.lp + E.t = 0
  · -- `E.lp = 0, E.t = 0`: `T.a = 2, T.b = 3, T.nP = 4`, `U ∪ W` is `4`-regular closed!
    have ha_eq2 : T.a = 2 := by omega
    have hb_eq3 : T.b = 3 := by omega
    have hnP4 : T.nP = 4 := by omega
    have hP0_cl : ∀ x ∈ T.pSet 0, degInto T.toGraph (U ∪ W) x = 4 := fun x hx ↦ by
      have hd4 : degInto T.toGraph (E.chainClass 0 ∪ T.singSet s₁) x = 4 := by
        rw [degInto_union (by
          rw [hchain0]; refine disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _,
            disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩⟩)]
        have gch : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 3 := by
          rw [hchain0]
          exact classDeg_union_right
            (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩)
            (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
            (T.classDeg_P0_c4_zero ha2 hab hb).1
        have gs := (classDeg_eq_some_iff.1
          (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₁).1).2 x hx
        rw [(classDeg_eq_some_iff.1 gch).2 x hx, gs, hs1_0]; rfl
      have hsub : E.chainClass 0 ∪ T.singSet s₁ ⊆ U ∪ W :=
        union_subset (subset_union_left.trans subset_union_left)
          (subset_union_left.trans subset_union_right)
      exact le_antisymm ((degInto_le_degree _ _).trans (hdeg_P0_4 x hx).le)
        (hd4.ge.trans (degInto_mono (G := T.toGraph) hsub x))
    -- Every other singleton `s ∉ {s₁, s₂}` has `sp s 1 = sp s 2 = sp s 3 = false` (else `deg(s) ≥
    -- 6`)!
    have hsp_other_ch0 : ∀ s : Fin T.nS, s ≠ s₁ → s ≠ s₂ →
        T.sp s 1 = false ∧ T.sp s 2 = false ∧ T.sp s 3 = false := fun s h1 h2 ↦ by
      have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
        rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
          mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, fun e ↦ by
            have := (E.ht1_spec s e).1; omega⟩, rfl⟩
      have hbal : IsBalancedWrt T.toGraph (E.chainClass 0) (T.singSet s) := by
        by_contra hnb
        have hu : IsUnbalancedWrt T.toGraph (E.chainClass 0) (T.singSet s) :=
          (isBalancedWrt_or_isUnbalancedWrt
            (E.chainClass_nonempty (Nat.zero_le _)) _).resolve_left hnb
        have hmem := (((lem_work_backwards hT.isLR hT.hcard_gt1 hj0_lt).2
          hj0_ge1 hsp_j0).1 _ hs_j0).1
          (by rwa [hCr_eq hj0_lt])
        rcases hmem with e | e
        · exact h1 (T.singSet_inj e)
        · exact h2 (T.singSet_inj e)
      have e12 := eq_of_isBalancedWrt_of_subsets hbal (hchain0 ▸ subset_union_left)
        (hchain0 ▸ (subset_union_left.trans subset_union_right))
        (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s).1
        (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
      have e23 := eq_of_isBalancedWrt_of_subsets hbal
        (hchain0 ▸ (subset_union_left.trans subset_union_right))
        (hchain0 ▸ (subset_union_right.trans subset_union_right))
        (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
        (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).1
      rw [ha_eq2] at e12; rw [ha_eq2, hb_eq3] at e23
      cases b1 : T.sp s 1 <;> cases b2 : T.sp s 2 <;> cases b3 : T.sp s 3 <;>
        simp only [b1, b2, b3, Bool.toNat_false, Bool.toNat_true] at e12 e23
      · exact ⟨rfl, rfl, rfl⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hd := T.degree_sing_eq ha2 hab s
        have h3 : 3 ≤ T.singPairCount s := by
          have hsub : ({1, 2, 3} : Finset ℕ) ⊆ (range T.nP).filter (fun i ↦ T.sp s i) := by
            intro i hi; simp only [mem_insert, mem_singleton] at hi
            rcases hi with rfl | rfl | rfl <;> exact mem_filter.2 ⟨mem_range.2 (by omega),
              by assumption⟩
          have hle := card_le_card hsub
          rw [card_insert_of_notMem (by decide), card_pair (by decide)] at hle; exact hle
        have := hmax (.inr s); omega
    have hch0_cl : ∀ x ∈ E.chainClass 0, degInto T.toGraph (U ∪ W) x = 4 := fun x hx ↦ by
      refine (degInto_eq_degree_of_adj_mem fun w hadj ↦ ?_).trans
        (hdeg_U4 x (mem_union_left _ hx))
      rcases w with ⟨j, β⟩ | s'
      · have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = T.a ∨ j.1 = T.b := by have := j.2; omega
        have hmj : (.inl (j, β) : LRVertex T) ∈ T.pSet j.1 := by
          cases β <;> simp [LRTemplate.pSet_eq_dite, j.2, LRTemplate.pairSet_eq_pair]
        rcases hj with h0 | h1 | ha' | hb'
        · exact mem_union_left _ (mem_union_right _ (h0 ▸ hmj))
        · exact mem_union_left _ (mem_union_left _ (hchain0 ▸ mem_union_left _ (h1 ▸ hmj)))
        · exact mem_union_left _ (mem_union_left _
            (hchain0 ▸ mem_union_right _ (mem_union_left _ (ha' ▸ hmj))))
        · exact mem_union_left _ (mem_union_left _
            (hchain0 ▸ mem_union_right _ (mem_union_right _ (hb' ▸ hmj))))
      · by_cases hs1' : s' = s₁
        · exact mem_union_right _ (mem_union_left _ (hs1' ▸ mem_singleton_self _))
        · by_cases hs2' : s' = s₂
          · exact mem_union_right _ (mem_union_right _ (hs2' ▸ mem_singleton_self _))
          · exfalso
            obtain ⟨f1, f2, f3⟩ := hsp_other_ch0 s' hs1' hs2'
            rw [hchain0] at hx
            rcases mem_union.1 hx with h1 | hc4
            · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 h1
              rw [T.toGraph_adj_iff ha2 hab] at hadj
              simp only [LRTemplate.adjBool_eq_match] at hadj
              have : T.sp s' 1 = true := by
                simpa [LRTemplate.sp_eq_dite, show 1 < T.nP by omega] using hadj
              rw [f1] at this; cases this
            · rcases mem_union.1 hc4 with ha' | hb'
              · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 ha'
                rw [T.toGraph_adj_iff ha2 hab] at hadj
                simp only [LRTemplate.adjBool_eq_match] at hadj
                have : T.sp s' T.a = true := by
                  simpa [LRTemplate.sp_eq_dite, show T.a < T.nP by omega] using hadj
                rw [ha_eq2, f2] at this; cases this
              · obtain ⟨β, rfl⟩ := (T.mem_pSet_iff (by omega)).1 hb'
                rw [T.toGraph_adj_iff ha2 hab] at hadj
                simp only [LRTemplate.adjBool_eq_match] at hadj
                have : T.sp s' T.b = true := by
                  simpa [LRTemplate.sp_eq_dite, show T.b < T.nP by omega] using hadj
                rw [hb_eq3, f3] at this; cases this
    exact not_degInto_eq_const_of_isLongRefinement hT.isLR hT.hcard_gt1
      ⟨.inr s₁, mem_union_right _ (mem_union_left _ (mem_singleton_self _))⟩
      (S := U ∪ W) (d := 4) fun v hv ↦ by
        rcases mem_union.1 hv with hU | hW
        · rcases mem_union.1 hU with hc | hp0
          · exact ⟨hch0_cl v hc, hdeg_U4 v (mem_union_left _ hc)⟩
          · exact ⟨hP0_cl v hp0, hdeg_P0_4 v hp0⟩
        · exact hW_cl v hW
  · -- **`0 < E.lp + E.t`**: `IsSplitPair (j₀ - 2) U (chainClass 1)` → `not_deg4_split_chainClass1`.
    have hK_pos : 0 < E.lp + E.t := by omega
    have hj2_lt : (j₀ - 2) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    obtain ⟨_, _, hdisj_ch0_P0, hCr_j2, hπ_j2⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj2_lt (by simpa [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] using hsp_j1)
    rw [Nat.add_sub_cancel, show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega] at hπ_j2
    have hCr_j2' : splitClass hT.isLR (j₀ - 2) hj2_lt = U := by convert hCr_j2 using 2; omega
    have hU_mem_j2 : U ∈ colorPartition T.toGraph (j₀ - 2) := by
      rw [hπ_j2]; exact mem_insert_self _ _
    have hch1_mem_j2 : E.chainClass 1 ∈ colorPartition T.toGraph (j₀ - 2) := by
      rw [hπ_j2]
      refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_,
        hch_mem_j1 1 hK_pos⟩⟩)
      · have hc := congrArg Finset.card e
        have h3 := E.card_chainClass_ge_three (m := 1) hK_pos
        rw [T.card_pSet (by omega)] at hc; omega
      · have := E.chainClass_inj hK_pos (Nat.zero_le _) e; omega
    have hstep1 : E.chainStepDeg 0 = 1 := by
      by_cases hlp0 : E.lp = 0
      · obtain ⟨sq, hsq⟩ := E.hsingQ.2 (by have := E.ht; omega)
        have hsp_sqc : T.sp sq E.c = false := by
          cases b : T.sp sq E.c
          · rfl
          · exfalso
            have hc_eq_a : E.c = T.a := by omega
            have hsq_ne_s2 : sq ≠ s₂ := fun e ↦ hs_neq s₂ hs₂_q (e ▸ hsq)
            obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
            have hdisj1 : Disjoint (T.pSet 0 ∪ T.pSet (T.a - 1) ∪ T.pSet T.b)
                (T.singSet s₂ ∪ T.singSet sq) := by
              refine disjoint_union_right.2 ⟨disjoint_union_left.2 ⟨disjoint_union_left.2
                ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩,
                T.pSet_disjoint_singSet _ _⟩, disjoint_union_left.2 ⟨disjoint_union_left.2
                ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩,
                T.pSet_disjoint_singSet _ _⟩⟩
            have h5 : degInto T.toGraph
                ((T.pSet 0 ∪ T.pSet (T.a - 1) ∪ T.pSet T.b) ∪ (T.singSet s₂ ∪ T.singSet sq)) xa =
                5 := by
              rw [degInto_union hdisj1,
                degInto_union (disjoint_union_left.2
                  ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
                degInto_union (T.pSet_disjoint (by omega)),
                degInto_union (by simp [LRTemplate.singSet_eq_singleton, hsq_ne_s2.symm])]
              have g0 := (classDeg_eq_some_iff.1 (T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl))).2
                xa hxa
              have gm := (classDeg_eq_some_iff.1
                (T.classDeg_pSet_consec ha2 hab (i := T.a) (j := T.a - 1)
                  (by omega) (by omega) (Or.inr (by omega)))).2
                xa hxa
              have gb := (classDeg_eq_some_iff.1
                (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl hb1.symm))).2
                xa hxa
              have gs2 := (classDeg_eq_some_iff.1
                (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₂).1).2 xa hxa
              have gsq := (classDeg_eq_some_iff.1
                (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) sq).1).2 xa hxa
              rw [g0, gm, gb, gs2, gsq, hs2_a, ← hc_eq_a, b]; rfl
            have := degInto_le_degree (G := T.toGraph)
              ((T.pSet 0 ∪ T.pSet (T.a - 1) ∪ T.pSet T.b) ∪ (T.singSet s₂ ∪ T.singSet sq)) xa
            have := hmax xa; omega
        simp [StandardEndData.chainStepDeg_eq_ite, hlp0, hsq, hsp_sqc]
      · simp [StandardEndData.chainStepDeg_eq_ite, show 0 < E.lp by omega]
    have hP0_cl_base : ∀ x ∈ T.pSet 0,
        degInto T.toGraph (E.chainClass 0 ∪ T.singSet s₁) x = T.toGraph.degree x := fun x hx ↦ by
      rw [hdeg_P0_4 x hx, degInto_union (by
        rw [hchain0]; refine disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _,
          disjoint_union_left.2 ⟨T.pSet_disjoint_singSet _ _, T.pSet_disjoint_singSet _ _⟩⟩)]
      have gch : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 3 := by
        rw [hchain0]
        exact classDeg_union_right
          (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩)
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
          (T.classDeg_P0_c4_zero ha2 hab hb).1
      have gs := (classDeg_eq_some_iff.1
        (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₁).1).2 x hx
      rw [(classDeg_eq_some_iff.1 gch).2 x hx, gs, hs1_0]; rfl
    have gP0_U : classDeg T.toGraph (T.pSet 0) U = some 3 := by
      refine classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fun x hx ↦ ?_⟩
      rw [degInto_union hdisj_ch0_P0]
      have gch : classDeg T.toGraph (T.pSet 0) (E.chainClass 0) = some 3 := by
        rw [hchain0]
        exact classDeg_union_right
          (disjoint_union_right.2 ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩)
          (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl rfl))
          (T.classDeg_P0_c4_zero ha2 hab hb).1
      have h0 : degInto T.toGraph (T.pSet 0) x = 0 :=
        (adj_mem_and_degInto_zero_of_degInto_eq_degree (hP0_cl_base x hx)).2 (T.pSet 0)
          (disjoint_union_left.2 ⟨hdisj_ch0_P0, T.pSet_disjoint_singSet _ _ |>.symm⟩)
      rw [(classDeg_eq_some_iff.1 gch).2 x hx, h0]
    have gP0_ch1 : classDeg T.toGraph (T.pSet 0) (E.chainClass 1) = some 0 := by
      refine classDeg_eq_some_iff.2 ⟨T.pSet_nonempty (by omega), fun x hx ↦ ?_⟩
      have hdisj1 : Disjoint (E.chainClass 0 ∪ T.singSet s₁) (E.chainClass 1) := by
        refine disjoint_union_left.2
          ⟨disjoint_of_mem_colorPartition hch0_mem_j1 (hch_mem_j1 1 hK_pos)
            (fun e ↦ by have := E.chainClass_inj (Nat.zero_le _) hK_pos e; omega),
           disjoint_singleton_left.2 fun hm ↦ ?_⟩
        simp only [StandardEndData.chainClass_eq_ite] at hm
        split_ifs at hm with h1l
        · simp only [LRTemplate.c6_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
          mem_union] at hm
          rcases hm with h | h | h <;> (split_ifs at h <;> simp at h)
        · cases hsq : E.singQ with
          | none => simp [hsq] at hm
          | some sq =>
            simp only [hsq, mem_union] at hm
            rcases hm with hp | hs
            · simp [LRTemplate.pSet_eq_dite,
              LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
            · exact hs_neq s₁ hs₁_q ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
      exact (adj_mem_and_degInto_zero_of_degInto_eq_degree (hP0_cl_base x hx)).2 _ hdisj1
    have gch0_ch1 : classDeg T.toGraph (E.chainClass 0) (E.chainClass 1) = some 1 := by
      simpa [hstep1] using (E.chainClass_consec hmax (m := 0) hK_pos).1
    have gch0_U : classDeg T.toGraph (E.chainClass 0) U = some 2 := by
      have hbal : IsBalancedWrt T.toGraph (E.chainClass 0) U :=
        isBalancedWrt_of_mem_succ (by
          rw [show (j₀ - 2) + 1 = j₀ - 1 by dsimp [j₀]; omega]; exact hch0_mem_j1) hU_mem_j2
      obtain ⟨_, dU, fdU⟩ := isBalancedWrt_iff.1 hbal
      obtain ⟨xa, hxa⟩ := T.pSet_nonempty (m := T.a) (by omega)
      have hxa_ch0 : xa ∈ E.chainClass 0 := hchain0 ▸ mem_union_right _ (mem_union_left _ hxa)
      have hxa_U : degInto T.toGraph U xa = 2 := by
        have h2_le : 2 ≤ degInto T.toGraph U xa := by
          have hsub : T.pSet 0 ∪ T.pSet T.b ⊆ U := union_subset subset_union_right
            ((hchain0 ▸ (subset_union_right.trans subset_union_right)).trans subset_union_left)
          have h2 : degInto T.toGraph (T.pSet 0 ∪ T.pSet T.b) xa = 2 := by
            rw [degInto_union (T.pSet_disjoint (by omega)),
              (classDeg_eq_some_iff.1 (T.classDeg_pSet_P0 ha2 hab hb (Or.inl rfl))).2 xa hxa,
              (classDeg_eq_some_iff.1
                (T.classDeg_pSet_consec ha2 hab (by omega) (by omega) (Or.inl hb1.symm))).2 xa hxa]
          exact h2 ▸ degInto_mono (G := T.toGraph) hsub xa
        have hdisj_U_s2 : Disjoint U (T.singSet s₂) :=
          disjoint_singleton_right.2 (hU_no_sing s₂)
        have hdisj_U1_s2 : Disjoint (U ∪ E.chainClass 1) (T.singSet s₂) :=
          disjoint_union_left.2 ⟨hdisj_U_s2, disjoint_singleton_right.2 fun hm ↦ by
            simp only [StandardEndData.chainClass_eq_ite] at hm
            split_ifs at hm with h1l
            · simp only [LRTemplate.c6_eq_union, LRTemplate.pSet_eq_dite,
              LRTemplate.pairSet_eq_pair, mem_union] at hm
              rcases hm with h | h | h <;> (split_ifs at h <;> simp at h)
            · cases hsq : E.singQ with
              | none => simp [hsq] at hm
              | some sq =>
                simp only [hsq, mem_union] at hm
                rcases hm with hp | hs
                · simp [LRTemplate.pSet_eq_dite,
                  LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
                · exact hs_neq s₂ hs₂_q ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)⟩
        have hdisj_U_ch1 : Disjoint U (E.chainClass 1) :=
          disjoint_of_mem_colorPartition hU_mem_j2 hch1_mem_j2 (fun e ↦ by
            have := congrArg Finset.card e
            have h8 : U.card = 8 := by
              rw [card_union_of_disjoint hdisj_ch0_P0, T.card_pSet (by omega)]
              have hc6 : (E.chainClass 0).card = 6 := by
                rw [hchain0]; simp only [LRTemplate.c4_eq_union]
                rw [card_union_of_disjoint (disjoint_union_right.2
                  ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
                  T.card_pSet (by omega), card_union_of_disjoint (T.pSet_disjoint (by omega)),
                  T.card_pSet (by omega), T.card_pSet (by omega)]
              omega
            have hle6 : (E.chainClass 1).card ≤ 6 := by
              simp only [StandardEndData.chainClass_eq_ite]; split_ifs with h1l
              · simp only [LRTemplate.c6_eq_union]
                have hle1 := card_union_le (T.pSet (E.d - 1 - (E.lp - 1)))
                  (T.pSet (E.c + (E.lp - 1)) ∪ T.pSet (T.nP - 1 - (E.lp - 1)))
                have hle2 := card_union_le (T.pSet (E.c + (E.lp - 1)))
                  (T.pSet (T.nP - 1 - (E.lp - 1)))
                rw [T.card_pSet (by omega)] at hle1
                rw [T.card_pSet (by omega), T.card_pSet (by omega)] at hle2
                omega
              · cases hsq : E.singQ with
                | none => simp
                | some sq =>
                  dsimp only
                  have hle := card_union_le (T.pSet (E.c - 1)) (T.singSet sq)
                  rw [T.card_pSet (by omega), T.card_singSet] at hle; omega
            omega)
        have hsum := degInto_le_degree (G := T.toGraph) ((U ∪ E.chainClass 1) ∪ T.singSet s₂) xa
        rw [degInto_union hdisj_U1_s2, degInto_union hdisj_U_ch1,
          (classDeg_eq_some_iff.1 gch0_ch1).2 xa hxa_ch0,
          (classDeg_eq_some_iff.1 (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₂).1).2
            xa hxa, hs2_a, Bool.toNat_true, hdeg_U4 xa (mem_union_left _ hxa_ch0)] at hsum
        omega
      have hd2_eq : dU = 2 := (fdU xa hxa_ch0).symm.trans hxa_U
      exact classDeg_eq_some_iff.2 ⟨⟨xa, hxa_ch0⟩, fun x hx ↦ (fdU x hx).trans hd2_eq⟩
    have hU_ne_ch1 : U ≠ E.chainClass 1 := fun e ↦ by
      have hm : (.inl (⟨0, by omega⟩, false) : LRVertex T) ∈ E.chainClass 1 :=
        e ▸ mem_union_right _ (by simp [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
          show 0 < T.nP by omega])
      simp only [StandardEndData.chainClass_eq_ite] at hm
      split_ifs at hm with h1l
      · simp only [LRTemplate.c6_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
        mem_union] at hm
        rcases hm with h | h | h <;> (split_ifs at h <;> simp at h; omega)
      · cases hsq : E.singQ with
        | none => simp [hsq] at hm
        | some sq =>
          simp only [hsq, mem_union] at hm
          rcases hm with hp | hs
          · simp only [LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair] at hp
            split_ifs at hp <;> simp at hp; omega
          · simp [LRTemplate.singSet_eq_singleton] at hs
    have hu_U : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt) U := by
      rw [hCr_j2']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_U gP0_U (by decide)
    have hu_ch1 : IsUnbalancedWrt T.toGraph (splitClass hT.isLR (j₀ - 2) hj2_lt)
        (E.chainClass 1) := by
      rw [hCr_j2']
      exact isUnbalancedWrt_of_subsets subset_union_left subset_union_right gch0_ch1 gP0_ch1
        (by decide)
    have hsp_j2 : IsSplitPair T.toGraph (j₀ - 2) U (E.chainClass 1) :=
      (isSplitPair_of_two_unbalanced hT.isLR (by dsimp [j₀]; omega) hj2_lt
        hU_mem_j2 hch1_mem_j2 hU_ne_ch1 hu_U hu_ch1).1
    have hU1_ne_univ : U ∪ E.chainClass 1 ≠ univ := fun e ↦ by
      have hm : (.inr s₁ : LRVertex T) ∈ U ∪ E.chainClass 1 := e ▸ mem_univ _
      rcases mem_union.1 hm with hU | h1
      · exact hU_no_sing s₁ hU
      · simp only [StandardEndData.chainClass_eq_ite] at h1
        split_ifs at h1 with h1l
        · simp only [LRTemplate.c6_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
          mem_union] at h1
          rcases h1 with h | h | h <;> (split_ifs at h <;> simp at h)
        · cases hsq : E.singQ with
          | none => simp [hsq] at h1
          | some sq =>
            simp only [hsq, mem_union] at h1
            rcases h1 with hp | hs
            · simp [LRTemplate.pSet_eq_dite,
              LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
            · exact hs_neq s₁ hs₁_q ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)
    have hj0_ge4 : 4 ≤ j₀ := by
      rcases isSplitPair_dichotomy hT.isLR (by dsimp [j₀]; omega) (by dsimp [j₀]; omega) hsp_j2 with
        ⟨_, hu, _⟩ | ⟨h2, _, _⟩
      · exact absurd hu hU1_ne_univ
      · omega
    have hdisj_UW : Disjoint U W := disjoint_union_right.2
      ⟨disjoint_singleton_right.2 (hU_no_sing s₁), disjoint_singleton_right.2 (hU_no_sing s₂)⟩
    have hdisj_U_ch1 : Disjoint U (E.chainClass 1) :=
      disjoint_of_mem_colorPartition hU_mem_j2 hch1_mem_j2 hU_ne_ch1
    have hdisj_UW_ch1 : Disjoint (U ∪ W) (E.chainClass 1) :=
      disjoint_union_left.2 ⟨hdisj_U_ch1, disjoint_union_left.2
        ⟨disjoint_singleton_left.2 fun hm ↦ by
          simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with h1l
          · simp only [LRTemplate.c6_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
            mem_union] at hm
            rcases hm with h | h | h <;> (split_ifs at h <;> simp at h)
          · cases hsq : E.singQ with
            | none => simp [hsq] at hm
            | some sq =>
              simp only [hsq, mem_union] at hm
              rcases hm with hp | hs
              · simp [LRTemplate.pSet_eq_dite,
                LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
              · exact hs_neq s₁ hs₁_q ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq),
         disjoint_singleton_left.2 fun hm ↦ by
          simp only [StandardEndData.chainClass_eq_ite] at hm; split_ifs at hm with h1l
          · simp only [LRTemplate.c6_eq_union, LRTemplate.pSet_eq_dite, LRTemplate.pairSet_eq_pair,
            mem_union] at hm
            rcases hm with h | h | h <;> (split_ifs at h <;> simp at h)
          · cases hsq : E.singQ with
            | none => simp [hsq] at hm
            | some sq =>
              simp only [hsq, mem_union] at hm
              rcases hm with hp | hs
              · simp [LRTemplate.pSet_eq_dite,
                LRTemplate.pairSet_eq_pair] at hp; split_ifs at hp <;> simp at hp
              · exact hs_neq s₂ hs₂_q ((Sum.inr.inj (mem_singleton.1 hs)) ▸ hsq)⟩⟩
    have hU_cl : ∀ x ∈ U, degInto T.toGraph (U ∪ W ∪ E.chainClass 1) x = 4 := fun x hx ↦ by
      rw [degInto_union hdisj_UW_ch1, degInto_union hdisj_UW]
      rcases mem_union.1 hx with hc | hp0
      · have d1 := (classDeg_eq_some_iff.1 gch0_U).2 x hc
        have d3 := (classDeg_eq_some_iff.1 gch0_ch1).2 x hc
        have d2 : degInto T.toGraph W x = 1 := by
          dsimp [W]
          rw [degInto_union (by simp [LRTemplate.singSet_eq_singleton, hs12])]
          rw [hchain0] at hc
          rcases mem_union.1 hc with h1 | hc4
          · rw [(classDeg_eq_some_iff.1
                (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s₁).1).2 x h1,
              (classDeg_eq_some_iff.1
                (T.classDeg_pSet_singSet ha2 hab (i := 1) (by omega) s₂).1).2 x h1,
              hs1_p, hs2_p]; rfl
          · rcases mem_union.1 hc4 with ha' | hb'
            · rw [(classDeg_eq_some_iff.1
                  (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₁).1).2 x ha',
                (classDeg_eq_some_iff.1
                  (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₂).1).2 x ha',
                hs1_a, hs2_a]; rfl
            · rw [(classDeg_eq_some_iff.1
                  (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₁).1).2 x hb',
                (classDeg_eq_some_iff.1
                  (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₂).1).2 x hb',
                hs1_b, hs2_b]; rfl
        omega
      · have d1 := (classDeg_eq_some_iff.1 gP0_U).2 x hp0
        have d3 := (classDeg_eq_some_iff.1 gP0_ch1).2 x hp0
        have d2 : degInto T.toGraph W x = 1 := by
          dsimp [W]
          rw [degInto_union (by simp [LRTemplate.singSet_eq_singleton, hs12]),
            (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₁).1).2 x hp0,
            (classDeg_eq_some_iff.1
              (T.classDeg_pSet_singSet ha2 hab (i := 0) (by omega) s₂).1).2 x hp0,
            hs1_0, hsp_s2_o 0 (by omega) (by omega)]; rfl
        omega
    have hU_in_U1 : ∀ x ∈ U, 3 ≤ degInto T.toGraph (U ∪ E.chainClass 1) x := fun x hx ↦ by
      rw [degInto_union hdisj_U_ch1]
      rcases mem_union.1 hx with hc | hp0
      · rw [(classDeg_eq_some_iff.1 gch0_U).2 x hc, (classDeg_eq_some_iff.1 gch0_ch1).2 x hc]
      · rw [(classDeg_eq_some_iff.1 gP0_U).2 x hp0, (classDeg_eq_some_iff.1 gP0_ch1).2 x hp0]
    have hj3_lt : (j₀ - 3) + 1 < Fintype.card (LRVertex T) := by dsimp [j₀]; omega
    obtain ⟨_, _, _, _, hπ_j3⟩ := splitClass_eq_union_of_isSplitPair hT.isLR
      hj3_lt (by simpa [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] using hsp_j2)
    rw [Nat.add_sub_cancel, show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] at hπ_j3
    exact E.not_deg4_split_chainClass1 hmax (by omega) hb1 hK_pos hstep1 (r := j₀ - 3)
      (by dsimp [j₀]; omega) hj3_lt
      (by simpa [show (j₀ - 3) + 1 = j₀ - 2 by dsimp [j₀]; omega] using hsp_j2)
      subset_union_left hdeg_U4 hU_cl hU_in_U1 hW_cl hU1_ne_univ
      (fun s hs_out hsnq ↦ by
        have hns1 : s ≠ s₁ :=
          fun e ↦ hs_out (mem_union_right _ (mem_union_left _ (e ▸ mem_singleton_self _)))
        have hns2 : s ≠ s₂ :=
          fun e ↦ hs_out (mem_union_right _ (mem_union_right _ (e ▸ mem_singleton_self _)))
        have hs_j0 : T.singSet s ∈ colorPartition T.toGraph j₀ := by
          rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <|
            mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ s, hsnq⟩, rfl⟩
        have hs_j1 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 1) := by
          rw [hπ_j1]
          exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hns2 (T.singSet_inj e),
            mem_erase.2 ⟨fun e ↦ hns1 (T.singSet_inj e), hs_j0⟩⟩)
        have hs_j2 : T.singSet s ∈ colorPartition T.toGraph (j₀ - 2) := by
          rw [hπ_j2]
          refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hs_j1⟩⟩)
          · have hc := congrArg Finset.card e; rw [T.card_singSet,
            T.card_pSet (by omega)] at hc; omega
          · have hc := congrArg Finset.card e
            have h3 := E.card_chainClass_ge_three (m := 0) (Nat.zero_le _)
            rw [T.card_singSet] at hc; omega
        rw [hπ_j3]
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hs_j2⟩⟩)
        · have hc := congrArg Finset.card e
          have h3 := E.card_chainClass_ge_three (m := 1) hK_pos
          rw [T.card_singSet] at hc; omega
        · exact hU_no_sing s (e ▸ mem_singleton_self _))
      (fun sq hsq hm ↦ by
        rcases mem_union.1 hm with hU | hW
        · exact hU_no_sing sq hU
        · rcases mem_union.1 hW with h1 | h2
          · exact hs_neq s₁ hs₁_q ((Sum.inr.inj (mem_singleton.1 h1)) ▸ hsq)
          · exact hs_neq s₂ hs₂_q ((Sum.inr.inj (mem_singleton.1 h2)) ▸ hsq))
      (fun sq _ s hm ↦ by
        rcases mem_union.1 hm with hU | hW
        · exact absurd hU (hU_no_sing s)
        · rcases mem_union.1 hW with h1 | h2
          · rw [Sum.inr.inj (mem_singleton.1 h1), T.singEdge_symm]; exact hse_s1 sq
          · rw [Sum.inr.inj (mem_singleton.1 h2), T.singEdge_symm]; exact hse_s2 sq)
      (fun i hi hcond ↦ by
        rcases hcond with h0 | h1 | ha' | hb'
        · exact (show i = 0 by omega) ▸ subset_union_right
        · exact (show i = 1 by omega) ▸ ((hchain0 ▸ subset_union_left).trans subset_union_left)
        · exact ha' ▸
            ((hchain0 ▸ (subset_union_left.trans subset_union_right)).trans subset_union_left)
        · exact hb' ▸
            ((hchain0 ▸ (subset_union_right.trans subset_union_right)).trans subset_union_left))

include hmax in
/-- **Lemma 5.10** (`lem:l+1l+2ABsingletons`, `main.tex:1287-1311`): When `d ∈ {ℓ + 1, ℓ + 2}`,
there is no long-refinement graph with both `A_{q(t) - ℓ - 1}` and `B_{q(t) - ℓ - 1}` in
`E.singAtQ`. -/
theorem StandardEndData.lem_l12_two_singletons (hd12 : E.d = T.ell + 1 ∨ E.d = T.ell + 2)
    {s₁ s₂ : Fin T.nS} (hs₁_q : T.singSet s₁ ∈ E.singAtQ) (hs₂_q : T.singSet s₂ ∈ E.singAtQ)
    (hsp_j0 : IsSplitPair T.toGraph (E.q - T.ell - 1) (T.singSet s₁) (T.singSet s₂)) : False := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt; have hbd := hT.hb_dist
  obtain ⟨hlp_eq, hc_eq, ha_eq, hj0_ge1, hj0_lt, hchain0, hsp_j0_succ, hCr_eq, hπ_j0⟩ :=
    E.d_gt_ell_setup (by omega)
  let j₀ := E.q - T.ell - 1
  let p := E.d - 1 - T.ell
  have hb1 : T.b = T.a + 1 := by
    by_contra hne
    have hb2 : T.b = T.a + 2 := by omega
    obtain ⟨A, B, hsp_AB, _, _, _, _, _, _, hPa1⟩ := E.lem_l12_AB hmax hd12
    have hpair := IsSplitPair.unique hsp_AB hsp_j0
    rcases hPa1 hb2 with hA | hB
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hc := congrArg Finset.card hA; rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
      · have hc := congrArg Finset.card hA; rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hc := congrArg Finset.card hB; rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
      · have hc := congrArg Finset.card hB; rw [T.card_singSet, T.card_pSet (by omega)] at hc; omega
  have hsp_ab_eq : ∀ s : Fin T.nS,
      T.singSet s ∈ E.singAtQ → T.sp s T.a = T.sp s T.b := fun s hs ↦ by
    have hc4_m : T.c4 0 ∈ colorPartition T.toGraph (j₀ + 1) := by
      have := hsp_j0_succ.mem_right; rwa [show j₀ + 1 = E.q - T.ell by dsimp [j₀]; omega]
    have hs_m : T.singSet s ∈ colorPartition T.toGraph j₀ := by
      rw [hπ_j0]; exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ <| hs
    have hbal := isBalancedWrt_of_mem_succ hc4_m hs_m
    have he := eq_of_isBalancedWrt_of_subsets hbal subset_union_left subset_union_right
      (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s).1
      (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s).1
    cases b1 : T.sp s T.a <;> cases b2 : T.sp s T.b <;> simp [b1, b2] at he ⊢
  have hs1_ab := hsp_ab_eq s₁ hs₁_q
  have hs2_ab := hsp_ab_eq s₂ hs₂_q
  have gc4_s1 : classDeg T.toGraph (T.c4 0) (T.singSet s₁) = some (T.sp s₁ T.a).toNat := by
    simp only [LRTemplate.c4_eq_union]
    exact classDeg_union_left (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₁).1
      (by simpa [hs1_ab] using (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₁).1)
  have gc4_s2 : classDeg T.toGraph (T.c4 0) (T.singSet s₂) = some (T.sp s₂ T.a).toNat := by
    simp only [LRTemplate.c4_eq_union]
    exact classDeg_union_left (T.classDeg_pSet_singSet ha2 hab (i := T.a) (by omega) s₂).1
      (by simpa [hs2_ab] using (T.classDeg_pSet_singSet ha2 hab (i := T.b) (by omega) s₂).1)
  have hj0_succ_eq : j₀ + 1 = E.q - T.ell := by dsimp [j₀]; omega
  have heq := equal_opposite_deg_diff hT.isLR hj0_ge1 hj0_lt hsp_j0
    (hj0_succ_eq.symm ▸ hsp_j0_succ)
    (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) s₁).1
    (T.classDeg_pSet_singSet ha2 hab (i := p) (by omega) s₂).1 gc4_s1 gc4_s2
  cases b1p : T.sp s₁ p <;> cases b1a : T.sp s₁ T.a <;>
    cases b2p : T.sp s₂ p <;> cases b2a : T.sp s₂ T.a <;>
    simp [b1p, b1a, b2p, b2a] at heq
  · exact lem_l12_two_singletons_wlog E hmax hd12 hb1 hs₂_q hs₁_q (hsp_j0.symm)
      b2p b2a (hs2_ab.symm.trans b2a) b1p b1a (hs1_ab.symm.trans b1a)
  · exact lem_l12_two_singletons_wlog E hmax hd12 hb1 hs₁_q hs₂_q hsp_j0
      b1p b1a (hs1_ab.symm.trans b1a) b2p b2a (hs2_ab.symm.trans b2a)

end DGT1

end Papers.arxiv_2510_20802
