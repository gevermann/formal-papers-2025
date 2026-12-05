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

public import Papers.arxiv_2510_20802.MaxDegreeFourBase

/-!
# Section 5 Backward Chain Lemmas: Lemmas 5.4 and 5.5 (`MaxDegreeFourGrow`)

This module formalizes **Lemma 5.4** (`lem:1classgettingbigger`, `main.tex:955-961`) and
**Lemma 5.5** (`lem:2classgettingbigger`, `main.tex:963-1021`) of Sandra Kiefer and T. Devini de
Mel, *A Classification of Long-Refinement Graphs for Colour Refinement* (`arXiv:2510.20802`), under
standard Lean axioms:

* `StandardEndData.chainClass m` (`0 ≤ m ≤ E.lp + E.t`): the reversed `6`-class / `M_1` chain
  `c6 (E.lp - m)` (`m ≤ E.lp`) followed by `M_1 = P_{c - 1} ∪ {sq}` (`m = E.lp + 1`, `t = 1`).
* `StandardEndData.lem_one_class_getting_bigger` (**Lemma 5.4**): single growing class absorbing
  `chainClass m₀, ..., chainClass (E.lp + E.t)` step-by-step backwards from round `j`.
* `StandardEndData.lem_two_classes_getting_bigger` (**Lemma 5.5**): coupled pair of growing classes
  `(D_{j'}, E_{j'})` absorbing `chainClass 0, ..., chainClass (E.lp + E.t)` with period `3`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset SimpleGraph PaperLib

/-- Symmetry of zero attachment between nonempty vertex subsets in a simple graph. -/
theorem classDeg_symm_zero {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {A B : Finset V} (hA : A.Nonempty) (h : classDeg G B A = some 0) :
    classDeg G A B = some 0 := by
  obtain ⟨_, fB⟩ := classDeg_eq_some_iff.1 h
  refine classDeg_eq_some_iff.2 ⟨hA, fun x hx ↦ ?_⟩
  by_contra hne
  obtain ⟨y, hy⟩ := card_pos.1 (Nat.pos_of_ne_zero hne)
  have hy_adj : G.Adj x y := (G.mem_neighborFinset x y).1 (mem_inter.1 hy).1
  have hyB : y ∈ B := (mem_inter.1 hy).2
  have hx_in : x ∈ G.neighborFinset y ∩ A :=
    mem_inter.2 ⟨(G.mem_neighborFinset y x).2 hy_adj.symm, hx⟩
  have := card_pos.2 ⟨x, hx_in⟩
  have := fB y hyB
  rw [degInto_eq_card_inter] at *
  omega

section StandardGrow

variable {T : LRTemplate} {hT : ValidLRTemplate T} (E : StandardEndData T hT)
  (hmax : ∀ v, T.toGraph.degree v ≤ 4)

/-- Reversed chain of `6`-classes and optional `3`-class `M_1`: for `m ≤ E.lp`,
`E.chainClass m = T.c6 E.d E.c (E.lp - m)`; for `m = E.lp + 1` (`E.t = 1`, `E.singQ = some sq`),
`E.chainClass m = T.pSet (E.c - 1) ∪ T.singSet sq`. -/
@[expose] def StandardEndData.chainClass (m : ℕ) : Finset (LRVertex T) :=
  if m ≤ E.lp then T.c6 E.d E.c (E.lp - m)
  else match E.singQ with
    | none => ∅
    | some sq => T.pSet (E.c - 1) ∪ T.singSet sq

theorem StandardEndData.chainClass_eq_ite (m : ℕ) :
    E.chainClass m =
      if m ≤ E.lp then T.c6 E.d E.c (E.lp - m)
      else match E.singQ with | none => ∅ | some sq => T.pSet (E.c - 1) ∪ T.singSet sq := rfl

theorem StandardEndData.chainClass_card {m : ℕ} (hm : m ≤ E.lp + E.t) :
    (E.chainClass m).card = if m ≤ E.lp then 6 else 3 := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hlp : E.lp ≤ T.ell ∧ E.lp ≤ E.d - 1 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hca : E.c + T.ell = T.a := by have := E.hc_eq; have := hT.first_symmetry_end.1; omega
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hdp := E.hd_pos; have ht := E.ht
  have hdc : E.d + E.t = E.c := by have := E.hd_eq; omega
  by_cases hle : m ≤ E.lp
  · simp only [StandardEndData.chainClass, hle, ↓reduceIte]
    simp only [LRTemplate.c6_eq_union]
    rw [card_union_of_disjoint (disjoint_union_right.2
        ⟨T.pSet_disjoint (by omega), T.pSet_disjoint (by omega)⟩),
      card_union_of_disjoint (T.pSet_disjoint (by omega)),
      T.card_pSet (by omega), T.card_pSet (by omega), T.card_pSet (by omega)]
  · have ht1 : E.t = 1 := by omega
    obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
    simp only [StandardEndData.chainClass, hle, ↓reduceIte, hsq]
    rw [card_union_of_disjoint (T.pSet_disjoint_singSet _ _),
      T.card_pSet (by omega), T.card_singSet]

theorem StandardEndData.chainClass_nonempty {m : ℕ} (hm : m ≤ E.lp + E.t) :
    (E.chainClass m).Nonempty := by
  rw [← card_pos, E.chainClass_card hm]; split_ifs <;> decide

theorem StandardEndData.chainClass_inj {m₁ m₂ : ℕ} (h1 : m₁ ≤ E.lp + E.t)
    (h2 : m₂ ≤ E.lp + E.t) (heq : E.chainClass m₁ = E.chainClass m₂) : m₁ = m₂ := by
  have ha2 := hT.ha2; have hab := hT.hab; have hb := hT.hb_lt
  have hlp : E.lp ≤ T.ell ∧ E.lp ≤ E.d - 1 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hca : E.c + T.ell = T.a := by have := E.hc_eq; have := hT.first_symmetry_end.1; omega
  have hbl : T.b + T.ell = T.nP - 1 := by simp only [LRTemplate.ell_eq_sub]; omega
  have hdp := E.hd_pos; have ht := E.ht
  have hdc : E.d + E.t = E.c := by have := E.hd_eq; omega
  by_cases c1 : m₁ ≤ E.lp <;> by_cases c2 : m₂ ≤ E.lp
  · by_contra hne
    simp only [StandardEndData.chainClass, c1, c2, ↓reduceIte] at heq
    obtain ⟨x, hx⟩ := T.pSet_nonempty (m := E.c + (E.lp - m₁)) (by omega)
    have hx' : x ∈ T.c6 E.d E.c (E.lp - m₂) :=
      heq ▸ mem_union_right _ (mem_union_left _ hx)
    rcases mem_union.1 hx' with g1 | g2
    · exact Finset.disjoint_left.1
        (T.pSet_disjoint (i := E.c + (E.lp - m₁)) (j := E.d - 1 - (E.lp - m₂)) (by omega)) hx g1
    · rcases mem_union.1 g2 with g2a | g2b
      · exact Finset.disjoint_left.1
          (T.pSet_disjoint (i := E.c + (E.lp - m₁)) (j := E.c + (E.lp - m₂)) (by omega)) hx g2a
      · exact Finset.disjoint_left.1
          (T.pSet_disjoint (i := E.c + (E.lp - m₁)) (j := T.nP - 1 - (E.lp - m₂)) (by omega)) hx g2b
  · have hc := congrArg Finset.card heq
    rw [E.chainClass_card h1, E.chainClass_card h2] at hc; simp [c1, c2] at hc
  · have hc := congrArg Finset.card heq
    rw [E.chainClass_card h1, E.chainClass_card h2] at hc; simp [c1, c2] at hc
  · omega

/-- Degree from `chainClass m` into `chainClass (m + 1)` (`1` for `m < E.lp`, and
`1 + (sp sq c).toNat` for `m = E.lp, t = 1`). -/
@[expose] def StandardEndData.chainStepDeg (m : ℕ) : ℕ :=
  if m < E.lp then 1
  else match E.singQ with
    | none => 1
    | some sq => 1 + (T.sp sq E.c).toNat

theorem StandardEndData.chainStepDeg_eq_ite (m : ℕ) :
    E.chainStepDeg m =
      if m < E.lp then 1
      else match E.singQ with | none => 1 | some sq => 1 + (T.sp sq E.c).toNat := rfl

theorem StandardEndData.chainStepDeg_pos (m : ℕ) : 1 ≤ E.chainStepDeg m := by
  dsimp [StandardEndData.chainStepDeg]
  split_ifs
  · omega
  · cases E.singQ <;> simp

include hmax in
theorem StandardEndData.chainClass_consec {m : ℕ} (hm : m < E.lp + E.t) :
    classDeg T.toGraph (E.chainClass m) (E.chainClass (m + 1)) = some (E.chainStepDeg m) ∧
    classDeg T.toGraph (E.chainClass (m + 1)) (E.chainClass m) =
      some (if m < E.lp then 1 else 2 * E.chainStepDeg m) := by
  by_cases hlt : m < E.lp
  · have hle1 : m ≤ E.lp := Nat.le_of_lt hlt
    have hle2 : m + 1 ≤ E.lp := hlt
    simp only [StandardEndData.chainClass, StandardEndData.chainStepDeg, hle1, hle2, hlt,
      ↓reduceIte]
    obtain ⟨_, g1, g2, _⟩ := E.c6_consec_max4 hmax (h := E.lp - (m + 1)) (by omega)
    rw [show E.lp - (m + 1) + 1 = E.lp - m by omega] at g1 g2
    exact ⟨g2, g1⟩
  · have ht := E.ht
    have hm_eq : m = E.lp := by omega
    subst hm_eq
    have ht1 : E.t = 1 := by omega
    obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
    simp only [StandardEndData.chainClass, StandardEndData.chainStepDeg, le_rfl,
      show ¬ (E.lp + 1 ≤ E.lp) by omega, lt_irrefl, ↓reduceIte, Nat.sub_self, hsq]
    have hspec := E.ht1_spec sq hsq
    exact ⟨hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.1⟩

include hmax in
/-- For `1 ≤ m ≤ E.lp`, `chainClass m` has `(some 0, some 0)` attachment with *every* class
`C ∈ colorPartition T.toGraph j` (`j ≤ E.q - E.lp - 1`) outside `{chainClass (m - 1),
chainClass m, chainClass (m + 1)}`. -/
theorem StandardEndData.chainClass_other_zero {j : ℕ} (hj_le : j ≤ E.q - E.lp - 1)
    (hchain_mem : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_lp : m ≤ E.lp)
    {C : Finset (LRVertex T)} (hC : C ∈ colorPartition T.toGraph j)
    (hn_prev : C ≠ E.chainClass (m - 1)) (hn_cur : C ≠ E.chainClass m)
    (hn_next : m < E.lp + E.t → C ≠ E.chainClass (m + 1)) :
    classDeg T.toGraph (E.chainClass m) C = some 0 ∧
    classDeg T.toGraph C (E.chainClass m) = some 0 := by
  let h := E.lp - m
  have hh : h < E.lp := by omega
  let r := E.q - h - 2
  have hjr : j ≤ r := by dsimp [r, h]; omega
  have htriv := (E.c6_consec_max4 hmax hh).2.2.2
  have hcm_eq : E.chainClass m = T.c6 E.d E.c h := by simp [StandardEndData.chainClass, hm_lp, h]
  have hC_zero : classDeg T.toGraph C (E.chainClass m) = some 0 := by
    refine classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hC, fun y hy ↦ ?_⟩
    let D := colorClass T.toGraph r y
    have hDm : D ∈ colorPartition T.toGraph r := colorClass_mem_colorPartition r y
    have hyD : y ∈ D := self_mem_colorClass r y
    have hne_of_mem : ∀ X ∈ colorPartition T.toGraph j, X ≠ C → D ≠ X := fun X hX hXC e ↦
      Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hC hX hXC.symm) hy (e ▸ hyD)
    have dn1 : D ≠ T.c6 E.d E.c (h + 1) := by
      have eq1 : E.chainClass (m - 1) = T.c6 E.d E.c (h + 1) := by
        simp [StandardEndData.chainClass, show m - 1 ≤ E.lp by omega, h]
        congr 1; omega
      exact eq1 ▸ hne_of_mem _ (hchain_mem (m - 1) (by omega)) hn_prev.symm
    have dn2 : D ≠ T.c6 E.d E.c h :=
      hcm_eq ▸ hne_of_mem _ (hchain_mem m (by omega)) hn_cur.symm
    have dnM : h = 0 → E.t = 1 → ∀ sq, E.singQ = some sq →
        D ≠ T.pSet (E.c - 1) ∪ T.singSet sq := by
      intro hh0 ht1 sq hsq
      have hm_eq : m = E.lp := by omega
      have eqM : E.chainClass (m + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
        simp [StandardEndData.chainClass, hm_eq, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
      exact eqM ▸ hne_of_mem _ (hchain_mem (m + 1) (by omega)) (hn_next (by omega)).symm
    have dnp : 0 < h → D ≠ T.c6 E.d E.c (h - 1) := fun _ ↦ by
      have eq3 : E.chainClass (m + 1) = T.c6 E.d E.c (h - 1) := by
        simp [StandardEndData.chainClass, show m + 1 ≤ E.lp by omega, h, Nat.sub_add_eq]
      exact eq3 ▸ hne_of_mem _ (hchain_mem (m + 1) (by omega)) (hn_next (by omega)).symm
    have g0 := (htriv D hDm dn1 dn2 dnM dnp).2
    rw [hcm_eq]
    exact (classDeg_eq_some_iff.1 g0).2 y hyD
  exact ⟨classDeg_symm_zero (E.chainClass_nonempty (by omega)) hC_zero, hC_zero⟩

include hmax in
/-- When `E.t = 1`, `E.chainClass (E.lp + 1) = P_{c - 1} ∪ {sq}` has `(some 0, some 0)` attachment
with every class `C ∈ colorPartition T.toGraph j` (`j ≤ E.q - 1`) outside
`{chainClass E.lp, chainClass (E.lp + 1)}` whose vertices lie in non-singleton classes of
`π^{q - 1}`. -/
theorem StandardEndData.chainClass_end_non_singleton_zero {j : ℕ} (_hj_le : j ≤ E.q - 1)
    (ht1 : E.t = 1) (hchain_mem : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j)
    {C : Finset (LRVertex T)} (hC : C ∈ colorPartition T.toGraph j)
    (hnon_sing : ∀ y ∈ C, 2 ≤ (colorClass T.toGraph (E.q - 1) y).card)
    (hn_prev : C ≠ E.chainClass E.lp) (hn_end : C ≠ E.chainClass (E.lp + 1)) :
    classDeg T.toGraph (E.chainClass (E.lp + 1)) C = some 0 ∧
    classDeg T.toGraph C (E.chainClass (E.lp + 1)) = some 0 := by
  obtain ⟨sq, hsq⟩ := E.hsingQ.2 ht1
  have hend_eq : E.chainClass (E.lp + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
    simp [StandardEndData.chainClass, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
  have hC_zero : classDeg T.toGraph C (E.chainClass (E.lp + 1)) = some 0 := by
    refine classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hC, fun y hy ↦ ?_⟩
    let D := colorClass T.toGraph (E.q - 1) y
    have hDm : D ∈ colorPartition T.toGraph (E.q - 1) := colorClass_mem_colorPartition (E.q - 1) y
    have hyD : y ∈ D := self_mem_colorClass (E.q - 1) y
    have dnM : D ≠ T.pSet (E.c - 1) ∪ T.singSet sq := fun e ↦ by
      have hm_end := hchain_mem (E.lp + 1) (by omega)
      exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hC hm_end hn_end) hy
        (hend_eq ▸ e ▸ hyD)
    have dnc6 : D ≠ T.c6 E.d E.c 0 := fun e ↦ by
      have hc6_eq : E.chainClass E.lp = T.c6 E.d E.c 0 := by simp [StandardEndData.chainClass]
      have hm_lp := hchain_mem E.lp (by omega)
      exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hC hm_lp hn_prev) hy
        (hc6_eq ▸ e ▸ hyD)
    have g0 := (E.mt_non_singleton_zero hmax hsq hDm (hnon_sing y hy) dnM dnc6).2
    rw [hend_eq]
    exact (classDeg_eq_some_iff.1 g0).2 y hyD
  exact ⟨classDeg_symm_zero (E.chainClass_nonempty (by omega)) hC_zero, hC_zero⟩

/-! ### Lemma 5.4 (`lem:1classgettingbigger`, `main.tex:955-961`) -/

/-- Growing class `G_m = A_j ∪ ⋃_{k ∈ [m₀, m]} chainClass k` in Lemma 5.4. -/
@[expose] def StandardEndData.oneChainSet (A_j : Finset (LRVertex T)) (m₀ m : ℕ) :
    Finset (LRVertex T) :=
  A_j ∪ (Icc m₀ m).biUnion E.chainClass

theorem StandardEndData.oneChainSet_eq_union (A_j : Finset (LRVertex T)) (m₀ m : ℕ) :
    E.oneChainSet A_j m₀ m = A_j ∪ (Icc m₀ m).biUnion E.chainClass := rfl

include hmax in
/-- **Lemma 5.4** (`lem:1classgettingbigger`, `main.tex:955-961`), generalized to start at index
`m₀ ≤ E.lp + E.t` (`m₀ = 0` in Lemmas 5.8 & 5.15, `m₀ = 1` in Lemma 5.14): if `A_j` and
`E.chainClass m₀` form the split pair at round `j ≤ E.q - E.lp - 1` and all neighbors of `A_j` lie
in `A_j ∪ E.chainClass m₀` (and when `m₀ < E.lp + E.t`, all neighbors of `E.chainClass m₀` lie in
`A_j ∪ E.chainClass m₀ ∪ E.chainClass (m₀ + 1)`), then for every `m ∈ [m₀, E.lp + E.t]`, setting
`r_m = j - (m - m₀)`, we have `1 ≤ r_m`, `IsSplitPair r_m ...`,
`splitClass (r_m - 1) =
  A_j ∪ ⋃_{k ∈ [m₀, m]} chainClass k`, and exact `colorPartition (r_m - 1)`. -/
theorem StandardEndData.lem_one_class_getting_bigger {j m₀ : ℕ}
    (hj_lt : j < Fintype.card (LRVertex T)) (hj_le : j ≤ E.q - E.lp - 1)
    (hm₀ : m₀ ≤ E.lp + E.t)
    {A_j : Finset (LRVertex T)} (hAj_mem : A_j ∈ colorPartition T.toGraph j)
    (hchain_mem : ∀ k, m₀ ≤ k → k ≤ E.lp + E.t → E.chainClass k ∈ colorPartition T.toGraph j)
    (hAj_ne : ∀ k, m₀ ≤ k → k ≤ E.lp + E.t → A_j ≠ E.chainClass k)
    (hsp0 : IsSplitPair T.toGraph j A_j (E.chainClass m₀))
    (hAj_zero : ∀ C ∈ colorPartition T.toGraph j,
      C ≠ A_j → C ≠ E.chainClass m₀ → classDeg T.toGraph A_j C = some 0)
    (hBm₀_zero : m₀ < E.lp + E.t → ∀ C ∈ colorPartition T.toGraph j,
      C ≠ A_j → C ≠ E.chainClass m₀ → C ≠ E.chainClass (m₀ + 1) →
      classDeg T.toGraph (E.chainClass m₀) C = some 0) :
    (E.lp + E.t - m₀ + 1 ≤ j) ∧
    ∀ m, m₀ ≤ m → m ≤ E.lp + E.t →
      let r := j - (m - m₀)
      1 ≤ r ∧
      (∀ (hr : (r - 1) + 1 < Fintype.card (LRVertex T)),
        splitClass hT.isLR (r - 1) hr = E.oneChainSet A_j m₀ m) ∧
      IsSplitPair T.toGraph r
        (if m = m₀ then A_j else E.oneChainSet A_j m₀ (m - 1)) (E.chainClass m) ∧
      colorPartition T.toGraph (r - 1) =
        insert (E.oneChainSet A_j m₀ m)
          ((colorPartition T.toGraph j).filter
            (fun C ↦ C ≠ A_j ∧ ∀ k, m₀ ≤ k → k ≤ m → C ≠ E.chainClass k)) := by
  have hsub_part : insert A_j ((Icc m₀ (E.lp + E.t)).image E.chainClass) ⊆
      colorPartition T.toGraph j := by
    intro X hX; simp only [mem_insert, mem_image, mem_Icc] at hX
    rcases hX with rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩
    · exact hAj_mem
    · exact hchain_mem k hk1 hk2
  have hAj_not_img : A_j ∉ (Icc m₀ (E.lp + E.t)).image E.chainClass := by
    simp only [mem_image, mem_Icc, not_exists, not_and]
    exact fun k ⟨hk1, hk2⟩ e ↦ hAj_ne k hk1 hk2 e.symm
  have hcard_img : ((Icc m₀ (E.lp + E.t)).image E.chainClass).card = E.lp + E.t + 1 - m₀ := by
    rw [card_image_of_injOn (fun k₁ hk₁ k₂ hk₂ e ↦
        E.chainClass_inj (mem_Icc.1 hk₁).2 (mem_Icc.1 hk₂).2 e),
      Nat.card_Icc]
  have hj_bound : E.lp + E.t - m₀ + 1 ≤ j := by
    have hle := card_le_card hsub_part
    rw [card_insert_of_notMem hAj_not_img, hcard_img,
      card_colorPartition_eq hT.isLR (by omega)] at hle
    omega
  have hck_zero : ∀ k, m₀ < k → k ≤ E.lp → ∀ C ∈ colorPartition T.toGraph j,
      C ≠ E.chainClass (k - 1) → C ≠ E.chainClass k →
      (k < E.lp + E.t → C ≠ E.chainClass (k + 1)) →
      classDeg T.toGraph (E.chainClass k) C = some 0 := by
    intro k hk_gt hk_lp C hC hn_prev hn_cur hn_next
    let h := E.lp - k
    have hh : h < E.lp := by omega
    let r0 := E.q - h - 2
    have hjr0 : j ≤ r0 := by dsimp [r0, h]; omega
    have htriv := (E.c6_consec_max4 hmax hh).2.2.2
    have hck_eq : E.chainClass k = T.c6 E.d E.c h := by
      simp [StandardEndData.chainClass, hk_lp, h]
    have hC_z : classDeg T.toGraph C (E.chainClass k) = some 0 := by
      refine classDeg_eq_some_iff.2 ⟨nonempty_of_mem_colorPartition hC, fun y hy ↦ ?_⟩
      let D := colorClass T.toGraph r0 y
      have hDm : D ∈ colorPartition T.toGraph r0 := colorClass_mem_colorPartition r0 y
      have hyD : y ∈ D := self_mem_colorClass r0 y
      have hne_of_mem' : ∀ X ∈ colorPartition T.toGraph j, X ≠ C → D ≠ X := fun X hX hXC e ↦ by
        have hyX : y ∈ X := e ▸ hyD
        exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hC hX hXC.symm) hy hyX
      have dn1 : D ≠ T.c6 E.d E.c (h + 1) := by
        have eq1 : E.chainClass (k - 1) = T.c6 E.d E.c (h + 1) := by
          simp [StandardEndData.chainClass, show k - 1 ≤ E.lp by omega, h]
          congr 1; omega
        exact eq1 ▸ hne_of_mem' _ (hchain_mem (k - 1) (by omega) (by omega)) hn_prev.symm
      have dn2 : D ≠ T.c6 E.d E.c h :=
        hck_eq ▸ hne_of_mem' _ (hchain_mem k (by omega) (by omega)) hn_cur.symm
      have dnM : h = 0 → E.t = 1 → ∀ sq, E.singQ = some sq →
          D ≠ T.pSet (E.c - 1) ∪ T.singSet sq := by
        intro hh0 ht1 sq hsq
        have hk_eq : k = E.lp := by omega
        have eqM : E.chainClass (k + 1) = T.pSet (E.c - 1) ∪ T.singSet sq := by
          simp [StandardEndData.chainClass, hk_eq, show ¬ (E.lp + 1 ≤ E.lp) by omega, hsq]
        exact eqM ▸ hne_of_mem' _ (hchain_mem (k + 1) (by omega) (by omega))
          (hn_next (by omega)).symm
      have dnp : 0 < h → D ≠ T.c6 E.d E.c (h - 1) := fun _ ↦ by
        have eq3 : E.chainClass (k + 1) = T.c6 E.d E.c (h - 1) := by
          simp [StandardEndData.chainClass, show k + 1 ≤ E.lp by omega, h, Nat.sub_add_eq]
        exact eq3 ▸ hne_of_mem' _ (hchain_mem (k + 1) (by omega) (by omega))
          (hn_next (by omega)).symm
      rw [hck_eq]
      exact (classDeg_eq_some_iff.1 (htriv D hDm dn1 dn2 dnM dnp).2).2 y hyD
    exact classDeg_symm_zero (E.chainClass_nonempty (by omega)) hC_z
  have hone_ne : ∀ m, (E.oneChainSet A_j m₀ m).Nonempty := fun _ ↦
    (nonempty_of_mem_colorPartition hAj_mem).mono subset_union_left
  have hone_not_rem : ∀ m ≤ E.lp + E.t, ∀ C ∈ colorPartition T.toGraph j,
      C ≠ A_j → E.oneChainSet A_j m₀ m ≠ C := fun m _ C hC hnA e ↦ by
    obtain ⟨u, hu⟩ := nonempty_of_mem_colorPartition hAj_mem
    exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hAj_mem hC hnA.symm) hu
      (e ▸ mem_union_left _ hu)
  refine ⟨hj_bound, fun m hm_lo hm_hi ↦ ?_⟩
  induction m, hm_lo using Nat.le_induction with
  | base =>
    dsimp only []
    rw [Nat.sub_self, Nat.sub_zero]
    have hr1 : 1 ≤ j := by omega
    have hr_lt : (j - 1) + 1 < Fintype.card (LRVertex T) := by omega
    have hsp0' : IsSplitPair T.toGraph ((j - 1) + 1) A_j (E.chainClass m₀) := by
      rwa [show (j - 1) + 1 = j by omega]
    obtain ⟨_, _, _, hCr, hπr⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hr_lt hsp0'
    rw [Nat.add_sub_cancel] at hπr
    have hone0 : E.oneChainSet A_j m₀ m₀ = A_j ∪ E.chainClass m₀ := by
      simp [StandardEndData.oneChainSet]
    refine ⟨hr1, fun hr ↦ (by convert hCr using 2; omega :
        splitClass hT.isLR (j - 1) hr = A_j ∪ E.chainClass m₀).trans hone0.symm,
      by simpa using hsp0, ?_⟩
    rw [hπr, hone0, show (j - 1) + 1 = j by omega]
    congr 1; ext C
    simp only [mem_erase, mem_filter]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h2, fun k hk1 hk2 ↦ by
        have : k = m₀ := by omega
        subst this; exact h1⟩,
      fun ⟨h3, h2, hf⟩ ↦ ⟨hf m₀ le_rfl le_rfl, h2, h3⟩⟩
  | succ m hm_lo ih =>
    obtain ⟨hr_prev, hCr_prev, _, hπ_prev⟩ := ih (by omega)
    dsimp only []
    let r_old := j - (m - m₀)
    let r_new := j - (m + 1 - m₀)
    have hr_new_eq : r_new = r_old - 1 := by dsimp [r_new, r_old]; omega
    have hr_new1 : 1 ≤ r_new := by dsimp [r_new]; omega
    have hr_new_lt : r_new < Fintype.card (LRVertex T) := by dsimp [r_new]; omega
    have hr_old_lt : (r_old - 1) + 1 < Fintype.card (LRVertex T) := by dsimp [r_old]; omega
    have hGm_mem : E.oneChainSet A_j m₀ m ∈ colorPartition T.toGraph r_new := by
      rw [hr_new_eq, hπ_prev]; exact mem_insert_self _ _
    have hNext_mem : E.chainClass (m + 1) ∈ colorPartition T.toGraph r_new := by
      rw [hr_new_eq, hπ_prev]
      exact mem_insert_of_mem (mem_filter.2 ⟨hchain_mem (m + 1) (by omega) hm_hi,
        (hAj_ne (m + 1) (by omega) hm_hi).symm,
        fun k _ hk2 e ↦ by have := E.chainClass_inj hm_hi (by omega) e; omega⟩)
    have hCr_eq : splitClass hT.isLR r_new (by omega) = E.oneChainSet A_j m₀ m := by
      convert hCr_prev hr_old_lt using 2
    let Prev_m := if m = m₀ then A_j else E.oneChainSet A_j m₀ (m - 1)
    have hGm_split : E.oneChainSet A_j m₀ m = Prev_m ∪ E.chainClass m := by
      by_cases hmm : m = m₀
      · subst hmm; simp [Prev_m, StandardEndData.oneChainSet]
      · simp only [Prev_m, hmm, ↓reduceIte, StandardEndData.oneChainSet]
        have hI : Icc m₀ m = Icc m₀ (m - 1) ∪ {m} := by
          ext k; simp only [mem_Icc, mem_union, mem_singleton]; omega
        rw [hI, union_biUnion, singleton_biUnion, union_assoc]
    have hsub_split : Prev_m ⊆ splitClass hT.isLR r_new (by omega) ∧
        E.chainClass m ⊆ splitClass hT.isLR r_new (by omega) := by
      rw [hCr_eq, hGm_split]; exact ⟨subset_union_left, subset_union_right⟩
    have hPrev_ne : Prev_m.Nonempty := by
      by_cases hmm : m = m₀
      · simp [Prev_m, hmm, nonempty_of_mem_colorPartition hAj_mem]
      · simp [Prev_m, hmm, hone_ne (m - 1)]
    have hPrev_zero_outside : ∀ C ∈ colorPartition T.toGraph j,
        C ≠ A_j → (∀ k, m₀ ≤ k → k ≤ m → C ≠ E.chainClass k) →
        classDeg T.toGraph Prev_m C = some 0 := by
      intro C hC hnA hnk
      have hz_k : ∀ k, m₀ ≤ k → k < m → classDeg T.toGraph (E.chainClass k) C = some 0 := by
        intro k hk1 hk2
        by_cases hkm0 : k = m₀
        · subst hkm0
          exact hBm₀_zero (by omega) C hC hnA (hnk k le_rfl (by omega))
            (hnk (k + 1) (by omega) (by omega))
        · exact hck_zero k (by omega) (by have := E.ht; omega) C hC
            (hnk (k - 1) (by omega) (by omega)) (hnk k hk1 (by omega))
            (fun _ ↦ hnk (k + 1) (by omega) (by omega))
      by_cases hmm : m = m₀
      · subst hmm; simp only [Prev_m, ↓reduceIte]
        exact hAj_zero C hC hnA (hnk m le_rfl le_rfl)
      · simp only [Prev_m, hmm, ↓reduceIte, StandardEndData.oneChainSet]
        refine classDeg_union_left (hAj_zero C hC hnA (hnk m₀ le_rfl (by omega))) ?_
        exact classDeg_biUnion_left (nonempty_Icc.2 (by omega)) fun k hk ↦
          hz_k k (mem_Icc.1 hk).1 (by have := (mem_Icc.1 hk).2; omega)
    have gPrev_next : classDeg T.toGraph Prev_m (E.chainClass (m + 1)) = some 0 :=
      hPrev_zero_outside (E.chainClass (m + 1)) (hchain_mem (m + 1) (by omega) hm_hi)
        (hAj_ne (m + 1) (by omega) hm_hi).symm
        (fun k _ hk2 e ↦ by have := E.chainClass_inj hm_hi (by omega) e; omega)
    have gm_next : classDeg T.toGraph (E.chainClass m) (E.chainClass (m + 1)) =
        some (E.chainStepDeg m) := (E.chainClass_consec hmax (by omega)).1
    have hd_pos := E.chainStepDeg_pos m
    have hu_next := isUnbalancedWrt_of_subsets hsub_split.1 hsub_split.2 gPrev_next gm_next
      (by omega)
    obtain ⟨u₀, hu₀⟩ := hPrev_ne
    have hu₀G : u₀ ∈ E.oneChainSet A_j m₀ m := hGm_split ▸ mem_union_left _ hu₀
    let d_tot := T.toGraph.degree u₀
    have hdeg_Gm : ∀ x ∈ E.oneChainSet A_j m₀ m, T.toGraph.degree x = d_tot :=
      fun x hx ↦ degree_eq_of_mem_colorPartition hr_new1 hGm_mem hx hu₀G
    have hne_Gm_next : E.oneChainSet A_j m₀ m ≠ E.chainClass (m + 1) :=
      hone_not_rem m (by omega) _ (hchain_mem (m + 1) (by omega) hm_hi)
        (hAj_ne (m + 1) (by omega) hm_hi).symm
    have gPrev_Gm : classDeg T.toGraph Prev_m (E.oneChainSet A_j m₀ m) = some d_tot := by
      refine classDeg_eq_some_iff.2 ⟨⟨u₀, hu₀⟩, fun x hx ↦ ?_⟩
      have hdx := hdeg_Gm x (hGm_split ▸ mem_union_left _ hx)
      let S1 : Finset (Finset (LRVertex T)) := {E.oneChainSet A_j m₀ m}
      have hS1 : S1 ⊆ colorPartition T.toGraph r_new := singleton_subset_iff.2 hGm_mem
      rw [degree_eq_sum_of_colorPartition_subset hS1 (fun C hC hnS ↦ by
        rw [mem_singleton] at hnS
        rw [hr_new_eq, hπ_prev, mem_insert] at hC
        rcases hC with rfl | hCf
        · exact absurd rfl hnS
        · obtain ⟨hCj, hnA, hnk⟩ := mem_filter.1 hCf
          exact (classDeg_eq_some_iff.1 (hPrev_zero_outside C hCj hnA hnk)).2 x hx)] at hdx
      simpa [S1] using hdx
    have gm_zero_outside : ∀ C ∈ colorPartition T.toGraph j,
        C ≠ A_j → (∀ k, m₀ ≤ k → k ≤ m + 1 → C ≠ E.chainClass k) →
        classDeg T.toGraph (E.chainClass m) C = some 0 := by
      intro C hC hnA hnk
      by_cases hmm : m = m₀
      · subst hmm
        exact hBm₀_zero (by omega) C hC hnA (hnk m le_rfl (by omega))
          (hnk (m + 1) (by omega) le_rfl)
      · exact hck_zero m (by omega) (by have := E.ht; omega) C hC
          (hnk (m - 1) (by omega) (by omega)) (hnk m hm_lo (by omega))
          (fun _ ↦ hnk (m + 1) (by omega) le_rfl)
    have gm_Gm : classDeg T.toGraph (E.chainClass m) (E.oneChainSet A_j m₀ m) =
        some (d_tot - E.chainStepDeg m) ∧ E.chainStepDeg m ≤ d_tot := by
      obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := m) (by omega)
      let S2 : Finset (Finset (LRVertex T)) :=
        {E.oneChainSet A_j m₀ m, E.chainClass (m + 1)}
      have hS2 : S2 ⊆ colorPartition T.toGraph r_new := by
        intro C hC; simp only [S2, mem_insert, mem_singleton] at hC
        rcases hC with rfl | rfl; exacts [hGm_mem, hNext_mem]
      have hsum_y : ∀ y ∈ E.chainClass m,
          degInto T.toGraph (E.oneChainSet A_j m₀ m) y + E.chainStepDeg m = d_tot := by
        intro y hy
        have hdy := hdeg_Gm y (hGm_split ▸ mem_union_right _ hy)
        rw [degree_eq_sum_of_colorPartition_subset hS2 (fun C hC hnS ↦ by
          simp only [S2, mem_insert, mem_singleton, not_or] at hnS
          rw [hr_new_eq, hπ_prev, mem_insert] at hC
          rcases hC with rfl | hCf
          · exact absurd rfl hnS.1
          · obtain ⟨hCj, hnA, hnk⟩ := mem_filter.1 hCf
            have hnk' : ∀ k, m₀ ≤ k → k ≤ m + 1 → C ≠ E.chainClass k := fun k hk1 hk2 ↦ by
              by_cases hkm1 : k = m + 1
              · exact hkm1 ▸ hnS.2
              · exact hnk k hk1 (by omega)
            exact (classDeg_eq_some_iff.1 (gm_zero_outside C hCj hnA hnk')).2 y hy)] at hdy
        dsimp [S2] at hdy
        rw [sum_pair hne_Gm_next, (classDeg_eq_some_iff.1 gm_next).2 y hy] at hdy
        omega
      have hle_d : E.chainStepDeg m ≤ d_tot := by have := hsum_y y₀ hy₀; omega
      exact ⟨classDeg_eq_some_iff.2 ⟨⟨y₀, hy₀⟩, fun y hy ↦ by have := hsum_y y hy; omega⟩, hle_d⟩
    have hu_Gm := isUnbalancedWrt_of_subsets hsub_split.1 hsub_split.2 gPrev_Gm gm_Gm.1
      (by have := gm_Gm.2; omega)
    obtain ⟨hsp_new, hCr_new, hπ_new⟩ := isSplitPair_of_two_unbalanced hT.isLR
      (by omega : 0 < r_new) (by dsimp [r_new]; omega) hGm_mem hNext_mem hne_Gm_next hu_Gm hu_next
    have hone_succ : E.oneChainSet A_j m₀ (m + 1) =
        E.oneChainSet A_j m₀ m ∪ E.chainClass (m + 1) := by
      dsimp [StandardEndData.oneChainSet]
      have hI : Icc m₀ (m + 1) = Icc m₀ m ∪ {m + 1} := by
        ext k; simp only [mem_Icc, mem_union, mem_singleton]; omega
      rw [hI, union_biUnion, singleton_biUnion, union_assoc]
    have hm_ne_m0 : m + 1 ≠ m₀ := by omega
    refine ⟨hr_new1, fun hr ↦ hCr_new.trans hone_succ.symm, ?_, ?_⟩
    · simp only [hm_ne_m0, ↓reduceIte, Nat.add_sub_cancel]; exact hsp_new
    · rw [hπ_new, hone_succ, hr_new_eq, hπ_prev]
      ext C; simp only [mem_insert, mem_erase, mem_filter]
      constructor
      · rintro (rfl | ⟨hn_m1, hn_Gm, rfl | ⟨hCj, hnA, hnk⟩⟩)
        · exact Or.inl rfl
        · exact absurd rfl hn_Gm
        · refine Or.inr ⟨hCj, hnA, fun k hk1 hk2 ↦ ?_⟩
          by_cases hkm1 : k = m + 1
          · exact hkm1 ▸ hn_m1
          · exact hnk k hk1 (by omega)
      · rintro (rfl | ⟨hCj, hnA, hnk⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hnk (m + 1) (by omega) le_rfl,
            (hone_not_rem m (by omega) C hCj hnA).symm,
            Or.inr ⟨hCj, hnA, fun k hk1 hk2 ↦ hnk k hk1 (by omega)⟩⟩

/-! ### Lemma 5.5 (`lem:2classgettingbigger`, `main.tex:963-1021`) -/

/-- First growing class `D_{j'} = M ∪ ⋃_{i ≤ j', i % 3 = 0} chainClass (i + 1)` in Lemma 5.5. -/
@[expose] def StandardEndData.twoD (M : Finset (LRVertex T)) (j' : ℕ) : Finset (LRVertex T) :=
  M ∪ ((Iic j').filter (fun i ↦ i % 3 = 0)).biUnion (fun i ↦ E.chainClass (i + 1))

theorem StandardEndData.twoD_eq_union (M : Finset (LRVertex T)) (j' : ℕ) :
    E.twoD M j' =
      M ∪ ((Iic j').filter (fun i ↦ i % 3 = 0)).biUnion (fun i ↦ E.chainClass (i + 1)) := rfl

/-- Second growing class `E_{j'} = A_j ∪ chainClass 0 ∪ ⋃_{i ≤ j', i % 3 ≠ 0} chainClass (i + 1)`
in Lemma 5.5. -/
@[expose] def StandardEndData.twoE (A_j : Finset (LRVertex T)) (j' : ℕ) : Finset (LRVertex T) :=
  (A_j ∪ E.chainClass 0) ∪
    ((Iic j').filter (fun i ↦ i % 3 ≠ 0)).biUnion (fun i ↦ E.chainClass (i + 1))

theorem StandardEndData.twoE_eq_union (A_j : Finset (LRVertex T)) (j' : ℕ) :
    E.twoE A_j j' =
      (A_j ∪ E.chainClass 0) ∪
        ((Iic j').filter (fun i ↦ i % 3 ≠ 0)).biUnion (fun i ↦ E.chainClass (i + 1)) := rfl

include hmax in
/-- **Lemma 5.5** (`lem:2classgettingbigger`, `main.tex:963-1021`): at iteration
`j ≤ E.q - E.lp - 1` with `0 < E.lp + E.t`, if `IsSplitPair j A_j (chainClass 0)`,
`classDeg A_j M = some 1`, `classDeg M A_j = some 2`, and `A_j, M, chainClass 0` have `0` edges
then for every `j' < E.lp + E.t`:
* `E.lp + E.t + 2 ≤ j` (`1 ≤ j - 2 - j'`),
* `colorPartition (j - 2 - j')` replaces `{A_j, M, chainClass 0, ..., chainClass (j' + 1)}` by
  `{E.twoD M j', E.twoE A_j j'}`,
* `splitClass (j - 2 - j')` is `E.twoD M j'` when `j' % 3 = 0` and `E.twoE A_j j'` when
  `j' % 3 ≠ 0`,
* if `j' + 1 = E.lp + E.t`, `E.t = 1`, and `E.lp % 3 ≠ 2`, then `T.sp sq E.c = false` (Layout 1A),
* plus the exact cross-degrees between `twoD M j'` and `twoE A_j j'` in all `3` residue classes. -/
theorem StandardEndData.lem_two_classes_getting_bigger {j : ℕ}
    (hj_lt : j < Fintype.card (LRVertex T)) (hj_le : j ≤ E.q - E.lp - 1)
    (hK : 0 < E.lp + E.t)
    {A_j M : Finset (LRVertex T)}
    (hAj_mem : A_j ∈ colorPartition T.toGraph j)
    (hM_mem : M ∈ colorPartition T.toGraph j) (hAM_ne : A_j ≠ M)
    (hchain_mem : ∀ k ≤ E.lp + E.t, E.chainClass k ∈ colorPartition T.toGraph j)
    (hAj_ne : ∀ k ≤ E.lp + E.t, A_j ≠ E.chainClass k)
    (hM_ne : ∀ k ≤ E.lp + E.t, M ≠ E.chainClass k)
    (hsp0 : IsSplitPair T.toGraph j A_j (E.chainClass 0))
    (gAj_M : classDeg T.toGraph A_j M = some 1)
    (gM_Aj : classDeg T.toGraph M A_j = some 2)
    (hAj_zero : ∀ C ∈ colorPartition T.toGraph j,
      C ≠ A_j → C ≠ M → C ≠ E.chainClass 0 → classDeg T.toGraph A_j C = some 0)
    (hM_zero : ∀ C ∈ colorPartition T.toGraph j,
      C ≠ A_j → C ≠ M → classDeg T.toGraph M C = some 0)
    (hB0_zero : ∀ C ∈ colorPartition T.toGraph j,
      C ≠ A_j → C ≠ E.chainClass 0 → C ≠ E.chainClass 1 →
      classDeg T.toGraph (E.chainClass 0) C = some 0) :
    (E.lp + E.t + 2 ≤ j) ∧
    ∀ j', j' < E.lp + E.t →
      let r := j - 2 - j'
      1 ≤ r ∧
      E.twoD M j' ≠ E.twoE A_j j' ∧
      (∀ (hr : r + 1 < Fintype.card (LRVertex T)),
        splitClass hT.isLR r hr =
          if j' % 3 = 0 then E.twoD M j' else E.twoE A_j j') ∧
      IsSplitPair T.toGraph (r + 1)
        (if j' = 0 then M
         else if j' % 3 = 0 then E.twoD M (j' - 1)
         else E.twoE A_j (j' - 1))
        (E.chainClass (j' + 1)) ∧
      colorPartition T.toGraph r =
        insert (E.twoD M j') (insert (E.twoE A_j j')
          ((colorPartition T.toGraph j).filter
            (fun C ↦ C ≠ A_j ∧ C ≠ M ∧ ∀ k ≤ j' + 1, C ≠ E.chainClass k))) ∧
      (j' + 1 = E.lp + E.t → E.t = 1 → E.lp % 3 ≠ 2 →
        ∀ sq, E.singQ = some sq → T.sp sq E.c = false) ∧
      (j' % 3 = 0 →
        classDeg T.toGraph (if j' = 0 then M else E.twoD M (j' - 1)) (E.twoE A_j j') = some 2 ∧
        classDeg T.toGraph (E.chainClass (j' + 1)) (E.twoE A_j j') =
          some (if j' < E.lp then 1 else 2 * E.chainStepDeg j') ∧
        classDeg T.toGraph (E.twoE A_j j') (E.twoD M j') = some 1) ∧
      (j' % 3 = 1 →
        classDeg T.toGraph (E.twoD M j') (E.twoE A_j j') = some 2 ∧
        classDeg T.toGraph (E.twoE A_j (j' - 1)) (E.twoD M j') = some 1 ∧
        classDeg T.toGraph (E.chainClass (j' + 1)) (E.twoD M j') =
          some (if j' < E.lp then 1 else 2 * E.chainStepDeg j')) ∧
      (j' % 3 = 2 →
        classDeg T.toGraph (E.twoD M j') (E.twoE A_j j') = some 2 ∧
        classDeg T.toGraph (E.twoE A_j (j' - 1)) (E.twoD M j') = some 1 ∧
        classDeg T.toGraph (E.chainClass (j' + 1)) (E.twoD M j') = some 0) := by
  have hsub_part : insert A_j (insert M ((Iic (E.lp + E.t)).image E.chainClass)) ⊆
      colorPartition T.toGraph j := by
    intro X hX; simp only [mem_insert, mem_image, mem_Iic] at hX
    rcases hX with rfl | rfl | ⟨k, hk, rfl⟩
    · exact hAj_mem
    · exact hM_mem
    · exact hchain_mem k hk
  have hM_not_img : M ∉ (Iic (E.lp + E.t)).image E.chainClass := by
    simp only [mem_image, mem_Iic, not_exists, not_and]
    exact fun k hk e ↦ hM_ne k hk e.symm
  have hAj_not_ins : A_j ∉ insert M ((Iic (E.lp + E.t)).image E.chainClass) := by
    simp only [mem_insert, mem_image, mem_Iic, not_or, not_exists, not_and]
    exact ⟨hAM_ne, fun k hk e ↦ hAj_ne k hk e.symm⟩
  have hcard_img : ((Iic (E.lp + E.t)).image E.chainClass).card = E.lp + E.t + 1 := by
    rw [card_image_of_injOn (fun k₁ hk₁ k₂ hk₂ e ↦
        E.chainClass_inj (mem_Iic.1 hk₁) (mem_Iic.1 hk₂) e),
      Nat.card_Iic]
  have hj_bound : E.lp + E.t + 2 ≤ j := by
    have hle := card_le_card hsub_part
    rw [card_insert_of_notMem hAj_not_ins, card_insert_of_notMem hM_not_img, hcard_img,
      card_colorPartition_eq hT.isLR (by omega)] at hle
    omega
  have hD_ne : ∀ j', (E.twoD M j').Nonempty := fun _ ↦
    (nonempty_of_mem_colorPartition hM_mem).mono subset_union_left
  have hE_ne : ∀ j', (E.twoE A_j j').Nonempty := fun _ ↦
    (nonempty_of_mem_colorPartition hAj_mem).mono (subset_union_left.trans subset_union_left)
  have hDE_disj_base : ∀ j' < E.lp + E.t, Disjoint (E.twoD M j') (E.twoE A_j j') := by
    intro j' hj'
    have hdisj_j : ∀ X Y, X ∈ colorPartition T.toGraph j → Y ∈ colorPartition T.toGraph j →
        X ≠ Y → Disjoint X Y := fun _ _ h1 h2 hne ↦ disjoint_of_mem_colorPartition h1 h2 hne
    dsimp [StandardEndData.twoD, StandardEndData.twoE]
    refine disjoint_union_left.2 ⟨disjoint_union_right.2
      ⟨disjoint_union_right.2 ⟨hdisj_j _ _ hM_mem hAj_mem hAM_ne.symm,
        hdisj_j _ _ hM_mem (hchain_mem 0 (by omega)) (hM_ne 0 (by omega))⟩,
       (disjoint_biUnion_right _ _ _).2 fun i hi ↦
         hdisj_j _ _ hM_mem (hchain_mem (i + 1) (by rw [mem_filter, mem_Iic] at hi; omega))
           (hM_ne (i + 1) (by rw [mem_filter, mem_Iic] at hi; omega))⟩,
      (disjoint_biUnion_left _ _ _).2 fun i₁ hi₁ ↦ ?_⟩
    obtain ⟨hi₁_le, hi₁_m⟩ := mem_filter.1 hi₁; rw [mem_Iic] at hi₁_le
    refine disjoint_union_right.2 ⟨disjoint_union_right.2
      ⟨hdisj_j _ _ (hchain_mem (i₁ + 1) (by omega)) hAj_mem (hAj_ne (i₁ + 1) (by omega)).symm,
       hdisj_j _ _ (hchain_mem (i₁ + 1) (by omega)) (hchain_mem 0 (by omega))
         (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)⟩,
      (disjoint_biUnion_right _ _ _).2 fun i₂ hi₂ ↦ ?_⟩
    obtain ⟨hi₂_le, hi₂_m⟩ := mem_filter.1 hi₂; rw [mem_Iic] at hi₂_le
    exact hdisj_j _ _ (hchain_mem (i₁ + 1) (by omega)) (hchain_mem (i₂ + 1) (by omega))
      (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)
  have hDE_ne : ∀ j' < E.lp + E.t, E.twoD M j' ≠ E.twoE A_j j' := fun j' hj' e ↦ by
    obtain ⟨x, hx⟩ := hD_ne j'
    exact Finset.disjoint_left.1 (hDE_disj_base j' hj') hx (e ▸ hx)
  have hD_not_rem : ∀ j', ∀ C ∈ colorPartition T.toGraph j, C ≠ M → E.twoD M j' ≠ C :=
    fun _ C hC hnM e ↦ by
      obtain ⟨u, hu⟩ := nonempty_of_mem_colorPartition hM_mem
      exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hM_mem hC hnM.symm) hu
        (e ▸ mem_union_left _ hu)
  have hE_not_rem : ∀ j', ∀ C ∈ colorPartition T.toGraph j, C ≠ A_j → E.twoE A_j j' ≠ C :=
    fun _ C hC hnA e ↦ by
      obtain ⟨u, hu⟩ := nonempty_of_mem_colorPartition hAj_mem
      exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition hAj_mem hC hnA.symm) hu
        (e ▸ mem_union_left _ (mem_union_left _ hu))
  have gchain_Aj_0 : ∀ k, 1 ≤ k → k ≤ E.lp + E.t →
      classDeg T.toGraph (E.chainClass k) A_j = some 0 := fun k hk1 hk2 ↦
    classDeg_symm_zero (E.chainClass_nonempty hk2)
      (hAj_zero _ (hchain_mem k hk2) (hAj_ne k hk2).symm (hM_ne k hk2).symm
        (fun e ↦ by have := E.chainClass_inj hk2 (by omega) e; omega))
  have gchain_M_0 : ∀ k ≤ E.lp + E.t,
      classDeg T.toGraph (E.chainClass k) M = some 0 := fun k hk ↦
    classDeg_symm_zero (E.chainClass_nonempty hk)
      (hM_zero _ (hchain_mem k hk) (hAj_ne k hk).symm (hM_ne k hk).symm)
  have gchain_far : ∀ k₁ k₂, k₁ ≤ E.lp + E.t → k₂ ≤ E.lp + E.t →
      k₁ + 2 ≤ k₂ ∨ k₂ + 2 ≤ k₁ →
      classDeg T.toGraph (E.chainClass k₁) (E.chainClass k₂) = some 0 := by
    intro k₁ k₂ hk1 hk2 hfar
    rcases hfar with hf1 | hf2
    · by_cases hk1_0 : k₁ = 0
      · subst hk1_0
        exact hB0_zero _ (hchain_mem k₂ hk2) (hAj_ne k₂ hk2).symm
          (fun e ↦ by have := E.chainClass_inj hk2 (by omega) e; omega)
          (fun e ↦ by have := E.chainClass_inj hk2 (by omega) e; omega)
      · exact (E.chainClass_other_zero hmax hj_le hchain_mem (by omega)
          (by have := E.ht; omega) (hchain_mem k₂ hk2)
          (fun e ↦ by have := E.chainClass_inj hk2 (by omega) e; omega)
          (fun e ↦ by have := E.chainClass_inj hk2 hk1 e; omega)
          (fun _ e ↦ by have := E.chainClass_inj hk2 (by omega) e; omega)).1
    · by_cases hk2_0 : k₂ = 0
      · subst hk2_0
        exact classDeg_symm_zero (E.chainClass_nonempty hk1)
          (hB0_zero _ (hchain_mem k₁ hk1) (hAj_ne k₁ hk1).symm
            (fun e ↦ by have := E.chainClass_inj hk1 (by omega) e; omega)
            (fun e ↦ by have := E.chainClass_inj hk1 (by omega) e; omega))
      · exact (E.chainClass_other_zero hmax hj_le hchain_mem (by omega)
          (by have := E.ht; omega) (hchain_mem k₁ hk1)
          (fun e ↦ by have := E.chainClass_inj hk1 (by omega) e; omega)
          (fun e ↦ by have := E.chainClass_inj hk1 hk2 e; omega)
          (fun _ e ↦ by have := E.chainClass_inj hk1 (by omega) e; omega)).2
  have htwoD_succ : ∀ j', E.twoD M (j' + 1) =
      if (j' + 1) % 3 = 0 then E.twoD M j' ∪ E.chainClass (j' + 2) else E.twoD M j' := by
    intro j'; dsimp [StandardEndData.twoD]
    have hI : Iic (j' + 1) = insert (j' + 1) (Iic j') := by
      ext i; simp only [mem_Iic, mem_insert]; omega
    rw [hI, filter_insert]; split_ifs with hm
    · rw [biUnion_insert, union_comm (E.chainClass (j' + 2)), union_assoc]
    · rfl
  have htwoE_succ : ∀ j', E.twoE A_j (j' + 1) =
      if (j' + 1) % 3 = 0 then E.twoE A_j j'
      else E.twoE A_j j' ∪ E.chainClass (j' + 2) := by
    intro j'; dsimp [StandardEndData.twoE]
    have hI : Iic (j' + 1) = insert (j' + 1) (Iic j') := by
      ext i; simp only [mem_Iic, mem_insert]; omega
    rw [hI, filter_insert]; split_ifs with hm
    · rfl
    · rw [biUnion_insert]; ac_rfl
  have hD_disj_k : ∀ j' k, j' + 2 ≤ k → k ≤ E.lp + E.t →
      Disjoint (E.twoD M j') (E.chainClass k) := by
    intro j' k hjk hk
    dsimp [StandardEndData.twoD]
    refine disjoint_union_left.2
      ⟨disjoint_of_mem_colorPartition hM_mem (hchain_mem k hk) (hM_ne k hk),
       (disjoint_biUnion_left _ _ _).2 fun i hi ↦ ?_⟩
    have hi_le : i ≤ j' := mem_Iic.1 (mem_filter.1 hi).1
    exact disjoint_of_mem_colorPartition (hchain_mem (i + 1) (by omega)) (hchain_mem k hk)
      (fun e ↦ by have := E.chainClass_inj (by omega) hk e; omega)
  have hE_disj_k : ∀ j' k, j' + 2 ≤ k → k ≤ E.lp + E.t →
      Disjoint (E.twoE A_j j') (E.chainClass k) := by
    intro j' k hjk hk
    dsimp [StandardEndData.twoE]
    refine disjoint_union_left.2 ⟨disjoint_union_left.2
      ⟨disjoint_of_mem_colorPartition hAj_mem (hchain_mem k hk) (hAj_ne k hk),
       disjoint_of_mem_colorPartition (hchain_mem 0 (by omega)) (hchain_mem k hk)
         (fun e ↦ by have := E.chainClass_inj (by omega) hk e; omega)⟩,
      (disjoint_biUnion_left _ _ _).2 fun i hi ↦ ?_⟩
    have hi_le : i ≤ j' := mem_Iic.1 (mem_filter.1 hi).1
    exact disjoint_of_mem_colorPartition (hchain_mem (i + 1) (by omega)) (hchain_mem k hk)
      (fun e ↦ by have := E.chainClass_inj (by omega) hk e; omega)
  have gD_zero_far : ∀ j' k, j' + 3 ≤ k → k ≤ E.lp + E.t →
      classDeg T.toGraph (E.twoD M j') (E.chainClass k) = some 0 := by
    intro j' k hjk hk
    dsimp [StandardEndData.twoD]
    have gM0 := hM_zero _ (hchain_mem k hk) (hAj_ne k hk).symm (hM_ne k hk).symm
    by_cases hne : ((Iic j').filter (fun i ↦ i % 3 = 0)).Nonempty
    · exact classDeg_union_left gM0 (classDeg_biUnion_left hne fun i hi ↦
        gchain_far (i + 1) k (by have := mem_Iic.1 (mem_filter.1 hi).1; omega) hk
          (Or.inl (by have := mem_Iic.1 (mem_filter.1 hi).1; omega)))
    · rw [not_nonempty_iff_eq_empty.1 hne, biUnion_empty, union_empty]; exact gM0
  have gE_zero_far : ∀ j' k, j' + 3 ≤ k → k ≤ E.lp + E.t →
      classDeg T.toGraph (E.twoE A_j j') (E.chainClass k) = some 0 := by
    intro j' k hjk hk
    dsimp [StandardEndData.twoE]
    have gA0 := hAj_zero _ (hchain_mem k hk) (hAj_ne k hk).symm (hM_ne k hk).symm
      (fun e ↦ by have := E.chainClass_inj hk (by omega) e; omega)
    have g00 := gchain_far 0 k (by omega) hk (Or.inl (by omega))
    have gbase := classDeg_union_left gA0 g00
    by_cases hne : ((Iic j').filter (fun i ↦ i % 3 ≠ 0)).Nonempty
    · exact classDeg_union_left gbase (classDeg_biUnion_left hne fun i hi ↦
        gchain_far (i + 1) k (by have := mem_Iic.1 (mem_filter.1 hi).1; omega) hk
          (Or.inl (by have := mem_Iic.1 (mem_filter.1 hi).1; omega)))
    · rw [not_nonempty_iff_eq_empty.1 hne, biUnion_empty, union_empty]; exact gbase
  have gE_zero_ext : ∀ j', j' + 1 < E.lp + E.t → ∀ C ∈ colorPartition T.toGraph j,
      C ≠ A_j → C ≠ M → (∀ k ≤ j' + 2, C ≠ E.chainClass k) →
      classDeg T.toGraph (E.twoE A_j j') C = some 0 := by
    intro j' hj' C hC hnA hnM hnk
    dsimp [StandardEndData.twoE]
    have gA := hAj_zero C hC hnA hnM (hnk 0 (by omega))
    have g0 := hB0_zero C hC hnA (hnk 0 (by omega)) (hnk 1 (by omega))
    have gb := classDeg_union_left gA g0
    by_cases hne : ((Iic j').filter (fun i ↦ i % 3 ≠ 0)).Nonempty
    · refine classDeg_union_left gb (classDeg_biUnion_left hne fun i hi ↦ ?_)
      have hi_le : i ≤ j' := mem_Iic.1 (mem_filter.1 hi).1
      exact (E.chainClass_other_zero hmax hj_le hchain_mem (m := i + 1) (by omega)
        (by have := E.ht; omega) hC (hnk i (by omega)) (hnk (i + 1) (by omega))
        (fun _ ↦ hnk (i + 2) (by omega))).1
    · rw [not_nonempty_iff_eq_empty.1 hne, biUnion_empty, union_empty]; exact gb
  refine ⟨hj_bound, fun j' hj' ↦ ?_⟩
  induction j' with
  | zero =>
    dsimp only []
    rw [Nat.sub_zero]
    have hr1 : 1 ≤ j - 2 := by omega
    have hr0_lt : (j - 1) + 1 < Fintype.card (LRVertex T) := by omega
    have hsp0' : IsSplitPair T.toGraph ((j - 1) + 1) A_j (E.chainClass 0) := by
      rwa [show (j - 1) + 1 = j by omega]
    obtain ⟨_, _, _, hCj1, hπj1⟩ := splitClass_eq_union_of_isSplitPair hT.isLR hr0_lt hsp0'
    rw [Nat.add_sub_cancel, show (j - 1) + 1 = j by omega] at hπj1
    have hCj1' : splitClass hT.isLR (j - 1) (by omega) = A_j ∪ E.chainClass 0 := by
      convert hCj1 using 2; omega
    have htwoE0 : E.twoE A_j 0 = A_j ∪ E.chainClass 0 := by
      have hemp : (Iic 0).filter (fun i ↦ i % 3 ≠ 0) = ∅ := by decide
      simp [StandardEndData.twoE, hemp]
    have htwoD0 : E.twoD M 0 = M ∪ E.chainClass 1 := by
      have h0 : (Iic 0).filter (fun i ↦ i % 3 = 0) = {0} := by decide
      simp only [StandardEndData.twoD, h0, singleton_biUnion]
    have hsub0 : A_j ⊆ splitClass hT.isLR (j - 1) (by omega) ∧
        E.chainClass 0 ⊆ splitClass hT.isLR (j - 1) (by omega) := by
      rw [hCj1']; exact ⟨subset_union_left, subset_union_right⟩
    have g0_M : classDeg T.toGraph (E.chainClass 0) M = some 0 := gchain_M_0 0 (by omega)
    have gAj_1 : classDeg T.toGraph A_j (E.chainClass 1) = some 0 :=
      hAj_zero _ (hchain_mem 1 (by omega)) (hAj_ne 1 (by omega)).symm (hM_ne 1 (by omega)).symm
        (fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega)
    have g0_1 : classDeg T.toGraph (E.chainClass 0) (E.chainClass 1) =
        some (E.chainStepDeg 0) := (E.chainClass_consec hmax (by omega)).1
    have hu_M := isUnbalancedWrt_of_subsets hsub0.1 hsub0.2 gAj_M g0_M (by decide)
    have hu_1 := isUnbalancedWrt_of_subsets hsub0.1 hsub0.2 gAj_1 g0_1
      (by have := E.chainStepDeg_pos 0; omega)
    have hM_mem1 : M ∈ colorPartition T.toGraph (j - 1) := by
      rw [hπj1]
      exact mem_insert_of_mem (mem_erase.2 ⟨hM_ne 0 (by omega),
        mem_erase.2 ⟨hAM_ne.symm, hM_mem⟩⟩)
    have h1_mem1 : E.chainClass 1 ∈ colorPartition T.toGraph (j - 1) := by
      rw [hπj1]
      exact mem_insert_of_mem (mem_erase.2
        ⟨fun e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega,
         mem_erase.2 ⟨(hAj_ne 1 (by omega)).symm, hchain_mem 1 (by omega)⟩⟩)
    obtain ⟨hsp_1, hCj2, hπj2⟩ := isSplitPair_of_two_unbalanced hT.isLR
      (by omega : 0 < j - 1) (by omega) hM_mem1 h1_mem1 (hM_ne 1 (by omega)) hu_M hu_1
    have hj1_sub : j - 1 - 1 = j - 2 := rfl
    rw [hj1_sub] at hπj2
    have hCj2' : ∀ hr, splitClass hT.isLR (j - 2) hr = M ∪ E.chainClass 1 := fun _ ↦ by
      convert hCj2 using 2
    have heod := (equal_opposite_deg_diff hT.isLR (by omega : 0 < j - 1) (by omega)
      hsp_1 hsp0' gAj_M gAj_1 g0_M g0_1).1
    have hd0_eq1 : E.chainStepDeg 0 = 1 := by omega
    have hsp_false0 : 0 + 1 = E.lp + E.t → E.t = 1 → E.lp % 3 ≠ 2 →
        ∀ sq, E.singQ = some sq → T.sp sq E.c = false := by
      intro h1 ht1 _ sq hsq
      have hlp0 : E.lp = 0 := by omega
      dsimp [StandardEndData.chainStepDeg] at hd0_eq1
      simp only [hlp0, lt_irrefl, ↓reduceIte, hsq] at hd0_eq1
      cases b : T.sp sq E.c <;> simp [b] at hd0_eq1 ⊢
    have hdisj_A0 : Disjoint A_j (E.chainClass 0) :=
      disjoint_of_mem_colorPartition hAj_mem (hchain_mem 0 (by omega)) (hAj_ne 0 (by omega))
    have hdisj_M1 : Disjoint M (E.chainClass 1) :=
      disjoint_of_mem_colorPartition hM_mem (hchain_mem 1 (by omega)) (hM_ne 1 (by omega))
    have gM_E0 : classDeg T.toGraph M (E.twoE A_j 0) = some 2 := by
      rw [htwoE0]
      have gM_0 : classDeg T.toGraph M (E.chainClass 0) = some 0 :=
        hM_zero _ (hchain_mem 0 (by omega)) (hAj_ne 0 (by omega)).symm
          (hM_ne 0 (by omega)).symm
      simpa using classDeg_union_right hdisj_A0 gM_Aj gM_0
    have g1_E0 : classDeg T.toGraph (E.chainClass 1) (E.twoE A_j 0) =
        some (if 0 < E.lp then 1 else 2 * E.chainStepDeg 0) := by
      rw [htwoE0]
      simpa using classDeg_union_right hdisj_A0 (gchain_Aj_0 1 le_rfl (by omega))
        (E.chainClass_consec hmax (m := 0) (by omega)).2
    have gE0_D0 : classDeg T.toGraph (E.twoE A_j 0) (E.twoD M 0) = some 1 := by
      rw [htwoE0, htwoD0]
      have gA_D : classDeg T.toGraph A_j (M ∪ E.chainClass 1) = some 1 := by
        simpa using classDeg_union_right hdisj_M1 gAj_M gAj_1
      have g0_D : classDeg T.toGraph (E.chainClass 0) (M ∪ E.chainClass 1) = some 1 := by
        simpa [hd0_eq1] using classDeg_union_right hdisj_M1 g0_M g0_1
      exact classDeg_union_left gA_D g0_D
    refine ⟨hr1, hDE_ne 0 hj', fun hr ↦ by simpa [htwoD0] using hCj2' hr,
      by simpa [show j - 2 + 1 = j - 1 by omega] using hsp_1, ?_,
      hsp_false0, fun _ ↦ ⟨gM_E0, g1_E0, gE0_D0⟩,
      fun h ↦ by simp at h, fun h ↦ by simp at h⟩
    rw [hπj2, hπj1, htwoD0, htwoE0]
    ext C; simp only [mem_insert, mem_erase, mem_filter]
    constructor
    · rintro (rfl | ⟨hn1, hnM, rfl | ⟨hn0, hnA, hCj⟩⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨hCj, hnA, hnM, fun k hk ↦ ?_⟩)
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl; exacts [hn0, hn1]
    · rintro (rfl | rfl | ⟨hCj, hnA, hnM, hnk⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨fun e ↦ hE_not_rem 0 _ (hchain_mem 1 (by omega))
            (hAj_ne 1 (by omega)).symm (htwoE0.trans e),
          fun e ↦ hE_not_rem 0 M hM_mem hAM_ne.symm (htwoE0.trans e), Or.inl rfl⟩
      · exact Or.inr ⟨hnk 1 le_rfl, hnM, Or.inr ⟨hnk 0 (by omega), hnA, hCj⟩⟩
  | succ j' ih =>
    have hj'_lt_lp : j' < E.lp := by have := E.ht; omega
    obtain ⟨hr_prev, hDE_prev, hCr_prev, _, hπ_prev, _, hm0_ih, hm1_ih, hm2_ih⟩ :=
      ih (by omega)
    dsimp only []
    let r_old := j - 2 - j'
    let r_new := j - 2 - (j' + 1)
    have hr_old_eq : r_old = r_new + 1 := by dsimp [r_old, r_new]; omega
    have hr_new1 : 1 ≤ r_new := by dsimp [r_new]; omega
    have hr_old_lt : r_old < Fintype.card (LRVertex T) := by dsimp [r_old]; omega
    have hD_mem_old : E.twoD M j' ∈ colorPartition T.toGraph r_old := by
      rw [hπ_prev]; exact mem_insert_self _ _
    have hE_mem_old : E.twoE A_j j' ∈ colorPartition T.toGraph r_old := by
      rw [hπ_prev]; exact mem_insert_of_mem (mem_insert_self _ _)
    have hNext_mem_old : E.chainClass (j' + 2) ∈ colorPartition T.toGraph r_old := by
      rw [hπ_prev]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.2
        ⟨hchain_mem (j' + 2) (by omega), (hAj_ne (j' + 2) (by omega)).symm,
         (hM_ne (j' + 2) (by omega)).symm,
         fun k hk e ↦ by have := E.chainClass_inj (by omega) (by omega) e; omega⟩))
    have hmod_cases : j' % 3 = 0 ∨ j' % 3 = 1 ∨ j' % 3 = 2 := by omega
    rcases hmod_cases with hmod0 | hmod1 | hmod2
    · -- Case `j' % 3 = 0` (`(j' + 1) % 3 = 1`): `splitClass r_old = twoD M j'`
      have hmod_n : (j' + 1) % 3 = 1 := by omega
      obtain ⟨gPrev_E, g1_E_raw, gE_D⟩ := hm0_ih hmod0
      simp only [hj'_lt_lp, ↓reduceIte] at g1_E_raw
      let PrevD := if j' = 0 then M else E.twoD M (j' - 1)
      have hD_split : E.twoD M j' = PrevD ∪ E.chainClass (j' + 1) := by
        by_cases hj0 : j' = 0
        · subst hj0
          have h0 : (Iic 0).filter (fun i ↦ i % 3 = 0) = {0} := by decide
          simp only [PrevD, ↓reduceIte, StandardEndData.twoD, h0, singleton_biUnion]
        · obtain ⟨k, rfl⟩ : ∃ k, j' = k + 1 := ⟨j' - 1, by omega⟩
          simp only [PrevD, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          simpa [hmod0] using htwoD_succ k
      have hCr_old : splitClass hT.isLR r_old (by omega) = E.twoD M j' := by
        simpa [hmod0] using hCr_prev (by omega)
      have hsub_D : PrevD ⊆ splitClass hT.isLR r_old (by omega) ∧
          E.chainClass (j' + 1) ⊆ splitClass hT.isLR r_old (by omega) := by
        rw [hCr_old, hD_split]; exact ⟨subset_union_left, subset_union_right⟩
      have gPrev_next : classDeg T.toGraph PrevD (E.chainClass (j' + 2)) = some 0 := by
        by_cases hj0 : j' = 0
        · subst hj0; simp only [PrevD, ↓reduceIte]
          exact hM_zero _ (hchain_mem 2 (by omega)) (hAj_ne 2 (by omega)).symm
            (hM_ne 2 (by omega)).symm
        · simp only [PrevD, hj0, ↓reduceIte]
          exact gD_zero_far (j' - 1) (j' + 2) (by omega) (by omega)
      have g1_next : classDeg T.toGraph (E.chainClass (j' + 1)) (E.chainClass (j' + 2)) =
          some (E.chainStepDeg (j' + 1)) := (E.chainClass_consec hmax (by omega)).1
      have hu_E := isUnbalancedWrt_of_subsets hsub_D.1 hsub_D.2 gPrev_E g1_E_raw (by decide)
      have hu_next := isUnbalancedWrt_of_subsets hsub_D.1 hsub_D.2 gPrev_next g1_next
        (by have := E.chainStepDeg_pos (j' + 1); omega)
      have hne_Enext : E.twoE A_j j' ≠ E.chainClass (j' + 2) :=
        hE_not_rem j' _ (hchain_mem (j' + 2) (by omega)) (hAj_ne (j' + 2) (by omega)).symm
      obtain ⟨hsp_new, hCr_new, hπ_new⟩ := isSplitPair_of_two_unbalanced hT.isLR
        (by omega : 0 < r_old) (by dsimp [r_old]; omega) hE_mem_old hNext_mem_old hne_Enext
        hu_E hu_next
      -- `equal_opposite_deg_diff` at `r_old`:
      have hsp_prev' : IsSplitPair T.toGraph (r_old + 1) PrevD (E.chainClass (j' + 1)) := by
        simpa [hmod0] using (ih (by omega)).2.2.2.1
      have heod := (equal_opposite_deg_diff hT.isLR (by omega : 0 < r_old) (by omega)
        hsp_new hsp_prev' gPrev_E gPrev_next g1_E_raw g1_next).1
      have hd_eq1 : E.chainStepDeg (j' + 1) = 1 := by omega
      have hsp_false : (j' + 1) + 1 = E.lp + E.t → E.t = 1 → E.lp % 3 ≠ 2 →
          ∀ sq, E.singQ = some sq → T.sp sq E.c = false := by
        intro h_end ht1 _ sq hsq
        have hlp_eq : j' + 1 = E.lp := by omega
        dsimp [StandardEndData.chainStepDeg] at hd_eq1
        simp only [hlp_eq, lt_irrefl, ↓reduceIte, hsq] at hd_eq1
        cases b : T.sp sq E.c <;> simp [b] at hd_eq1 ⊢
      have hD_eq : E.twoD M (j' + 1) = E.twoD M j' := by simp [htwoD_succ, hmod_n]
      have hE_eq : E.twoE A_j (j' + 1) = E.twoE A_j j' ∪ E.chainClass (j' + 2) := by
        simp [htwoE_succ, hmod_n]
      have hdisj_En : Disjoint (E.twoE A_j j') (E.chainClass (j' + 2)) :=
        hE_disj_k j' (j' + 2) le_rfl (by omega)
      have gD_Enew : classDeg T.toGraph (E.twoD M (j' + 1)) (E.twoE A_j (j' + 1)) = some 2 := by
        rw [hD_eq, hD_split, hE_eq]
        have gp : classDeg T.toGraph PrevD (E.twoE A_j j' ∪ E.chainClass (j' + 2)) = some 2 := by
          simpa using classDeg_union_right hdisj_En gPrev_E gPrev_next
        have g1 : classDeg T.toGraph (E.chainClass (j' + 1))
            (E.twoE A_j j' ∪ E.chainClass (j' + 2)) = some 2 := by
          simpa [hd_eq1] using classDeg_union_right hdisj_En g1_E_raw g1_next
        exact classDeg_union_left gp g1
      have g2_Dnew : classDeg T.toGraph (E.chainClass (j' + 2)) (E.twoD M (j' + 1)) =
          some (if j' + 1 < E.lp then 1 else 2 * E.chainStepDeg (j' + 1)) := by
        rw [hD_eq, hD_split]
        have hdisj_P1 : Disjoint PrevD (E.chainClass (j' + 1)) := by
          by_cases hj0 : j' = 0
          · subst hj0; simp only [PrevD, ↓reduceIte]
            exact disjoint_of_mem_colorPartition hM_mem (hchain_mem 1 (by omega))
              (hM_ne 1 (by omega))
          · simp only [PrevD, hj0, ↓reduceIte]
            exact hD_disj_k (j' - 1) (j' + 1) (by omega) (by omega)
        have g2_P : classDeg T.toGraph (E.chainClass (j' + 2)) PrevD = some 0 :=
          classDeg_symm_zero (E.chainClass_nonempty (by omega)) gPrev_next
        simpa using classDeg_union_right hdisj_P1 g2_P
          (E.chainClass_consec hmax (m := j' + 1) (by omega)).2
      have hr_sub : r_old - 1 = r_new := by dsimp [r_old, r_new]; omega
      rw [hr_sub] at hπ_new
      have hCr_new' : ∀ hr, splitClass hT.isLR r_new hr =
          E.twoE A_j j' ∪ E.chainClass (j' + 2) := fun _ ↦ by
        convert hCr_new using 2
      refine ⟨hr_new1, hDE_ne (j' + 1) hj',
        fun hr ↦ by simpa [hmod_n, hE_eq] using hCr_new' hr,
        by simpa [hmod_n, hr_old_eq] using hsp_new, ?_,
        hsp_false, fun h ↦ by omega,
        fun _ ↦ ⟨gD_Enew, by simpa [hD_eq] using gE_D, g2_Dnew⟩,
        fun h ↦ by omega⟩
      rw [hπ_new, hπ_prev, hD_eq, hE_eq]
      ext C; simp only [mem_insert, mem_erase, mem_filter]
      constructor
      · rintro (rfl | ⟨hn2, hnE, rfl | rfl | ⟨hCj, hnA, hnM, hnk⟩⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact absurd rfl hnE
        · refine Or.inr (Or.inr ⟨hCj, hnA, hnM, fun k hk ↦ ?_⟩)
          by_cases hk2 : k = j' + 2
          · exact hk2 ▸ hn2
          · exact hnk k (by omega)
      · rintro (rfl | rfl | ⟨hCj, hnA, hnM, hnk⟩)
        · exact Or.inr ⟨(hD_not_rem j' _ (hchain_mem (j' + 2) (by omega))
              (hM_ne (j' + 2) (by omega)).symm), hDE_prev, Or.inl rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hnk (j' + 2) le_rfl, (hE_not_rem j' C hCj hnA).symm,
            Or.inr (Or.inr ⟨hCj, hnA, hnM, fun k hk ↦ hnk k (by omega)⟩)⟩
    · -- Case `j' % 3 = 1` (`(j' + 1) % 3 = 2`): `splitClass r_old = twoE A_j j'`
      have hmod_n : (j' + 1) % 3 = 2 := by omega
      have hj_pos : 1 ≤ j' := by omega
      obtain ⟨gD_E, gPrevE_D, g1_D_raw⟩ := hm1_ih hmod1
      simp only [hj'_lt_lp, ↓reduceIte] at g1_D_raw
      have hE_split : E.twoE A_j j' = E.twoE A_j (j' - 1) ∪ E.chainClass (j' + 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, j' = k + 1 := ⟨j' - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        simpa [hmod1] using htwoE_succ k
      have gE_D : classDeg T.toGraph (E.twoE A_j j') (E.twoD M j') = some 1 := by
        rw [hE_split]; exact classDeg_union_left gPrevE_D g1_D_raw
      have hCr_old : splitClass hT.isLR r_old (by omega) = E.twoE A_j j' := by
        simpa [hmod1] using hCr_prev (by omega)
      have hsub_E : E.twoE A_j (j' - 1) ⊆ splitClass hT.isLR r_old (by omega) ∧
          E.chainClass (j' + 1) ⊆ splitClass hT.isLR r_old (by omega) := by
        rw [hCr_old, hE_split]; exact ⟨subset_union_left, subset_union_right⟩
      have gPrevE_next : classDeg T.toGraph (E.twoE A_j (j' - 1)) (E.chainClass (j' + 2)) =
          some 0 := gE_zero_far (j' - 1) (j' + 2) (by omega) (by omega)
      have g1_next : classDeg T.toGraph (E.chainClass (j' + 1)) (E.chainClass (j' + 2)) =
          some (E.chainStepDeg (j' + 1)) := (E.chainClass_consec hmax (by omega)).1
      have hd_pos := E.chainStepDeg_pos (j' + 1)
      have hu_next := isUnbalancedWrt_of_subsets hsub_E.1 hsub_E.2 gPrevE_next g1_next (by omega)
      -- Uniform degree `d_E` on `twoE A_j j' ∈ colorPartition r_old`:
      obtain ⟨u₀, hu₀⟩ := hE_ne (j' - 1)
      have hu₀E : u₀ ∈ E.twoE A_j j' := hE_split ▸ mem_union_left _ hu₀
      let d_E := T.toGraph.degree u₀
      have hdeg_Ej : ∀ x ∈ E.twoE A_j j', T.toGraph.degree x = d_E :=
        fun x hx ↦ degree_eq_of_mem_colorPartition hr_prev hE_mem_old hx hu₀E
      have hne_ED : E.twoE A_j j' ≠ E.twoD M j' := hDE_prev.symm
      have hne_Enext : E.twoE A_j j' ≠ E.chainClass (j' + 2) :=
        hE_not_rem j' _ (hchain_mem (j' + 2) (by omega)) (hAj_ne (j' + 2) (by omega)).symm
      have hne_Dnext : E.twoD M j' ≠ E.chainClass (j' + 2) :=
        hD_not_rem j' _ (hchain_mem (j' + 2) (by omega)) (hM_ne (j' + 2) (by omega)).symm
      have gPrevE_Ej : classDeg T.toGraph (E.twoE A_j (j' - 1)) (E.twoE A_j j') =
          some (d_E - 1) ∧ 1 ≤ d_E := by
        let S2 : Finset (Finset (LRVertex T)) := {E.twoE A_j j', E.twoD M j'}
        have hS2 : S2 ⊆ colorPartition T.toGraph r_old := by
          intro C hC; simp only [S2, mem_insert, mem_singleton] at hC
          rcases hC with rfl | rfl; exacts [hE_mem_old, hD_mem_old]
        have hsum_x : ∀ x ∈ E.twoE A_j (j' - 1),
            degInto T.toGraph (E.twoE A_j j') x + 1 = d_E := by
          intro x hx
          have hdx := hdeg_Ej x (hE_split ▸ mem_union_left _ hx)
          rw [degree_eq_sum_of_colorPartition_subset hS2 (fun C hC hnS ↦ by
            simp only [S2, mem_insert, mem_singleton, not_or] at hnS
            rw [hπ_prev, mem_insert, mem_insert] at hC
            rcases hC with rfl | rfl | hCf
            · exact absurd rfl hnS.2
            · exact absurd rfl hnS.1
            · obtain ⟨hCj, hnA, hnM, hnk⟩ := mem_filter.1 hCf
              have g0 := gE_zero_ext (j' - 1) (by omega) C hCj hnA hnM
                (fun k hk ↦ hnk k (by omega))
              exact (classDeg_eq_some_iff.1 g0).2 x hx)] at hdx
          dsimp [S2] at hdx
          rw [sum_pair hne_ED, (classDeg_eq_some_iff.1 gPrevE_D).2 x hx] at hdx
          omega
        exact ⟨classDeg_eq_some_iff.2 ⟨⟨u₀, hu₀⟩, fun x hx ↦ by have := hsum_x x hx; omega⟩,
          by have := hsum_x u₀ hu₀; omega⟩
      have g1_Ej : classDeg T.toGraph (E.chainClass (j' + 1)) (E.twoE A_j j') =
          some (d_E - 1 - E.chainStepDeg (j' + 1)) ∧ 1 + E.chainStepDeg (j' + 1) ≤ d_E := by
        obtain ⟨y₀, hy₀⟩ := E.chainClass_nonempty (m := j' + 1) (by omega)
        let S3 : Finset (Finset (LRVertex T)) :=
          {E.twoE A_j j', E.twoD M j', E.chainClass (j' + 2)}
        have hS3 : S3 ⊆ colorPartition T.toGraph r_old := by
          intro C hC; simp only [S3, mem_insert, mem_singleton] at hC
          rcases hC with rfl | rfl | rfl; exacts [hE_mem_old, hD_mem_old, hNext_mem_old]
        have hsum_y : ∀ y ∈ E.chainClass (j' + 1),
            degInto T.toGraph (E.twoE A_j j') y + 1 + E.chainStepDeg (j' + 1) = d_E := by
          intro y hy
          have hdy := hdeg_Ej y (hE_split ▸ mem_union_right _ hy)
          rw [degree_eq_sum_of_colorPartition_subset hS3 (fun C hC hnS ↦ by
            simp only [S3, mem_insert, mem_singleton, not_or] at hnS
            rw [hπ_prev, mem_insert, mem_insert] at hC
            rcases hC with rfl | rfl | hCf
            · exact absurd rfl hnS.2.1
            · exact absurd rfl hnS.1
            · obtain ⟨hCj, _, _, hnk⟩ := mem_filter.1 hCf
              have g0 := (E.chainClass_other_zero hmax hj_le hchain_mem (m := j' + 1)
                (by omega) (by omega) hCj (hnk j' (by omega)) (hnk (j' + 1) le_rfl)
                (fun _ ↦ hnS.2.2)).1
              exact (classDeg_eq_some_iff.1 g0).2 y hy)] at hdy
          dsimp [S3] at hdy
          rw [sum_insert (by simp [hne_ED, hne_Enext]), sum_pair hne_Dnext,
            (classDeg_eq_some_iff.1 g1_D_raw).2 y hy,
            (classDeg_eq_some_iff.1 g1_next).2 y hy] at hdy
          omega
        exact ⟨classDeg_eq_some_iff.2 ⟨⟨y₀, hy₀⟩, fun y hy ↦ by have := hsum_y y hy; omega⟩,
          by have := hsum_y y₀ hy₀; omega⟩
      have hu_Ej := isUnbalancedWrt_of_subsets hsub_E.1 hsub_E.2 gPrevE_Ej.1 g1_Ej.1
        (by have := g1_Ej.2; omega)
      obtain ⟨hsp_new, hCr_new, hπ_new⟩ := isSplitPair_of_two_unbalanced hT.isLR
        (by omega : 0 < r_old) (by dsimp [r_old]; omega) hE_mem_old hNext_mem_old hne_Enext
        hu_Ej hu_next
      have hD_eq : E.twoD M (j' + 1) = E.twoD M j' := by simp [htwoD_succ, hmod_n]
      have hE_eq : E.twoE A_j (j' + 1) = E.twoE A_j j' ∪ E.chainClass (j' + 2) := by
        simp [htwoE_succ, hmod_n]
      have hD_eq_prev : E.twoD M j' = E.twoD M (j' - 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, j' = k + 1 := ⟨j' - 1, by omega⟩
        simp [htwoD_succ, hmod1]
      have gD_next0 : classDeg T.toGraph (E.twoD M j') (E.chainClass (j' + 2)) = some 0 := by
        rw [hD_eq_prev]; exact gD_zero_far (j' - 1) (j' + 2) (by omega) (by omega)
      have gD_Enew : classDeg T.toGraph (E.twoD M (j' + 1)) (E.twoE A_j (j' + 1)) = some 2 := by
        rw [hD_eq, hE_eq]
        simpa using classDeg_union_right (hE_disj_k j' (j' + 2) le_rfl (by omega)) gD_E gD_next0
      have g2_Dnew : classDeg T.toGraph (E.chainClass (j' + 2)) (E.twoD M (j' + 1)) = some 0 := by
        rw [hD_eq]
        exact classDeg_symm_zero (E.chainClass_nonempty (by omega)) gD_next0
      have hr_sub : r_old - 1 = r_new := by dsimp [r_old, r_new]; omega
      rw [hr_sub] at hπ_new
      have hCr_new' : ∀ hr, splitClass hT.isLR r_new hr =
          E.twoE A_j j' ∪ E.chainClass (j' + 2) := fun _ ↦ by
        convert hCr_new using 2
      refine ⟨hr_new1, hDE_ne (j' + 1) hj',
        fun hr ↦ by simpa [hmod_n, hE_eq] using hCr_new' hr,
        by simpa [hmod_n, hr_old_eq] using hsp_new, ?_,
        fun h_end ht1 hmod_bad ↦ by exfalso; omega,
        fun h ↦ by omega, fun h ↦ by omega,
        fun _ ↦ ⟨gD_Enew, by simpa [hD_eq] using gE_D, g2_Dnew⟩⟩
      rw [hπ_new, hπ_prev, hD_eq, hE_eq]
      ext C; simp only [mem_insert, mem_erase, mem_filter]
      constructor
      · rintro (rfl | ⟨hn2, hnE, rfl | rfl | ⟨hCj, hnA, hnM, hnk⟩⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact absurd rfl hnE
        · refine Or.inr (Or.inr ⟨hCj, hnA, hnM, fun k hk ↦ ?_⟩)
          by_cases hk2 : k = j' + 2
          · exact hk2 ▸ hn2
          · exact hnk k (by omega)
      · rintro (rfl | rfl | ⟨hCj, hnA, hnM, hnk⟩)
        · exact Or.inr ⟨(hD_not_rem j' _ (hchain_mem (j' + 2) (by omega))
              (hM_ne (j' + 2) (by omega)).symm), hDE_prev, Or.inl rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hnk (j' + 2) le_rfl, (hE_not_rem j' C hCj hnA).symm,
            Or.inr (Or.inr ⟨hCj, hnA, hnM, fun k hk ↦ hnk k (by omega)⟩)⟩
    · -- Case `j' % 3 = 2` (`(j' + 1) % 3 = 0`): `splitClass r_old = twoE A_j j'`
      have hmod_n : (j' + 1) % 3 = 0 := by omega
      have hj_pos : 1 ≤ j' := by omega
      obtain ⟨gD_E, gPrevE_D, g1_D0⟩ := hm2_ih hmod2
      have hE_split : E.twoE A_j j' = E.twoE A_j (j' - 1) ∪ E.chainClass (j' + 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, j' = k + 1 := ⟨j' - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        simpa [hmod2] using htwoE_succ k
      have hCr_old : splitClass hT.isLR r_old (by omega) = E.twoE A_j j' := by
        simpa [hmod2] using hCr_prev (by omega)
      have hsub_E : E.twoE A_j (j' - 1) ⊆ splitClass hT.isLR r_old (by omega) ∧
          E.chainClass (j' + 1) ⊆ splitClass hT.isLR r_old (by omega) := by
        rw [hCr_old, hE_split]; exact ⟨subset_union_left, subset_union_right⟩
      have gPrevE_next : classDeg T.toGraph (E.twoE A_j (j' - 1)) (E.chainClass (j' + 2)) =
          some 0 := gE_zero_far (j' - 1) (j' + 2) (by omega) (by omega)
      have g1_next : classDeg T.toGraph (E.chainClass (j' + 1)) (E.chainClass (j' + 2)) =
          some (E.chainStepDeg (j' + 1)) := (E.chainClass_consec hmax (by omega)).1
      have hu_D := isUnbalancedWrt_of_subsets hsub_E.1 hsub_E.2 gPrevE_D g1_D0 (by decide)
      have hu_next := isUnbalancedWrt_of_subsets hsub_E.1 hsub_E.2 gPrevE_next g1_next
        (by have := E.chainStepDeg_pos (j' + 1); omega)
      have hne_Dnext : E.twoD M j' ≠ E.chainClass (j' + 2) :=
        hD_not_rem j' _ (hchain_mem (j' + 2) (by omega)) (hM_ne (j' + 2) (by omega)).symm
      obtain ⟨hsp_new, hCr_new, hπ_new⟩ := isSplitPair_of_two_unbalanced hT.isLR
        (by omega : 0 < r_old) (by dsimp [r_old]; omega) hD_mem_old hNext_mem_old hne_Dnext
        hu_D hu_next
      have hsp_prev' : IsSplitPair T.toGraph (r_old + 1)
          (E.twoE A_j (j' - 1)) (E.chainClass (j' + 1)) := by
        simpa [hmod2, show j' ≠ 0 by omega] using (ih (by omega)).2.2.2.1
      have heod := (equal_opposite_deg_diff hT.isLR (by omega : 0 < r_old) (by omega)
        hsp_new hsp_prev' gPrevE_D gPrevE_next g1_D0 g1_next).1
      have hd_eq1 : E.chainStepDeg (j' + 1) = 1 := by omega
      have hsp_false : (j' + 1) + 1 = E.lp + E.t → E.t = 1 → E.lp % 3 ≠ 2 →
          ∀ sq, E.singQ = some sq → T.sp sq E.c = false := by
        intro h_end ht1 _ sq hsq
        have hlp_eq : j' + 1 = E.lp := by omega
        dsimp [StandardEndData.chainStepDeg] at hd_eq1
        simp only [hlp_eq, lt_irrefl, ↓reduceIte, hsq] at hd_eq1
        cases b : T.sp sq E.c <;> simp [b] at hd_eq1 ⊢
      have hD_eq : E.twoD M (j' + 1) = E.twoD M j' ∪ E.chainClass (j' + 2) := by
        simp [htwoD_succ, hmod_n]
      have hE_eq : E.twoE A_j (j' + 1) = E.twoE A_j j' := by simp [htwoE_succ, hmod_n]
      have hdisj_Dn : Disjoint (E.twoD M j') (E.chainClass (j' + 2)) :=
        hD_disj_k j' (j' + 2) le_rfl (by omega)
      have hdisj_E1 : Disjoint (E.twoE A_j (j' - 1)) (E.chainClass (j' + 1)) :=
        hE_disj_k (j' - 1) (j' + 1) (by omega) (by omega)
      have g2_Enew : classDeg T.toGraph (E.chainClass (j' + 2)) (E.twoE A_j (j' + 1)) =
          some (if j' + 1 < E.lp then 1 else 2 * E.chainStepDeg (j' + 1)) := by
        rw [hE_eq, hE_split]
        have g2_P : classDeg T.toGraph (E.chainClass (j' + 2)) (E.twoE A_j (j' - 1)) = some 0 :=
          classDeg_symm_zero (E.chainClass_nonempty (by omega)) gPrevE_next
        simpa using classDeg_union_right hdisj_E1 g2_P
          (E.chainClass_consec hmax (m := j' + 1) (by omega)).2
      have gEnew_Dnew : classDeg T.toGraph (E.twoE A_j (j' + 1)) (E.twoD M (j' + 1)) = some 1 := by
        rw [hE_eq, hE_split, hD_eq]
        have gp : classDeg T.toGraph (E.twoE A_j (j' - 1))
            (E.twoD M j' ∪ E.chainClass (j' + 2)) = some 1 := by
          simpa using classDeg_union_right hdisj_Dn gPrevE_D gPrevE_next
        have g1 : classDeg T.toGraph (E.chainClass (j' + 1))
            (E.twoD M j' ∪ E.chainClass (j' + 2)) = some 1 := by
          simpa [hd_eq1] using classDeg_union_right hdisj_Dn g1_D0 g1_next
        exact classDeg_union_left gp g1
      have hr_sub : r_old - 1 = r_new := by dsimp [r_old, r_new]; omega
      rw [hr_sub] at hπ_new
      have hCr_new' : ∀ hr, splitClass hT.isLR r_new hr =
          E.twoD M j' ∪ E.chainClass (j' + 2) := fun _ ↦ by
        convert hCr_new using 2
      refine ⟨hr_new1, hDE_ne (j' + 1) hj',
        fun hr ↦ by simpa [hmod_n, hD_eq] using hCr_new' hr,
        by simpa [hmod_n, hr_old_eq] using hsp_new, ?_,
        hsp_false,
        fun _ ↦ ⟨by simpa [hE_eq] using gD_E, g2_Enew, gEnew_Dnew⟩,
        fun h ↦ by omega, fun h ↦ by omega⟩
      rw [hπ_new, hπ_prev, hD_eq, hE_eq]
      ext C; simp only [mem_insert, mem_erase, mem_filter]
      constructor
      · rintro (rfl | ⟨hn2, hnD, rfl | rfl | ⟨hCj, hnA, hnM, hnk⟩⟩)
        · exact Or.inl rfl
        · exact absurd rfl hnD
        · exact Or.inr (Or.inl rfl)
        · refine Or.inr (Or.inr ⟨hCj, hnA, hnM, fun k hk ↦ ?_⟩)
          by_cases hk2 : k = j' + 2
          · exact hk2 ▸ hn2
          · exact hnk k (by omega)
      · rintro (rfl | rfl | ⟨hCj, hnA, hnM, hnk⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨(hE_not_rem j' _ (hchain_mem (j' + 2) (by omega))
              (hAj_ne (j' + 2) (by omega)).symm), hDE_prev.symm, Or.inr (Or.inl rfl)⟩
        · exact Or.inr ⟨hnk (j' + 2) le_rfl, (hD_not_rem j' C hCj hnM).symm,
            Or.inr (Or.inr ⟨hCj, hnA, hnM, fun k hk ↦ hnk k (by omega)⟩)⟩

end StandardGrow

end Papers.arxiv_2510_20802
