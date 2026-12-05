module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Nils van de Berg, Robin
   Simoens, "Counting cospectral graphs obtained via switching", arXiv:2503.08627,
   https://arxiv.org/abs/2503.08627, DOI: https://doi.org/10.1016/j.disc.2025.114775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08627.RegularGraphCounts
import Mathlib.Tactic.FinCases

/-!
# Order-8 `3`-Regular Graph Count and Exact Switching-Graph Counts

This module completes the regular-graph enumeration needed for Section 4.3 (`sec:consequences`)
of Abiad, van de Berg, and Simoens, *Counting cospectral graphs obtained via switching*
(`arXiv:2503.08627`), under standard Lean axioms only:

1. `card_regular_three_eight`: `|{Γ on Fin 8 : 3-regular}| = 19355`.
2. Exact switching-graph cardinalities:
   - `card_switchingGraphs_qGM_two`: `|ℬ_{GM_4}| = 8`.
   - `card_switchingGraphs_qGM_three` & `card_switchingGraphs_qWQH_three`:
     `|ℬ_{GM_6}| = |ℬ_{WQH_6}| = 172`.
   - `card_switchingGraphs_qGM_four` & `card_switchingGraphs_qWQH_four`:
     `|ℬ_{GM_8}| = |ℬ_{WQH_8}| = 45936`.

## Source correspondence

Corresponds to `paper_enumeration.tex` (`arXiv:2503.08627`),
Section 4.2–4.3 (`sec:consequences`, Table `tab:appliedformula` and counts of `GM_{2k}`- and
`WQH_{2k}`-switching graphs for `k = 2, 3, 4`).

## Formalization notes

None in the counts formalized here.
-/

public section

namespace Papers.arxiv_2503_08627

/-! ### 1. Neighborhood-Fixing Reduction Helper -/

private def splitZero {n : ℕ} (S : Finset (Fin (n + 1))) (h0 : (0 : Fin (n + 1)) ∉ S) :
    Option ({x : Fin (n + 1) // x ∈ S} ⊕ {x : Fin (n + 1) // x ≠ 0 ∧ x ∉ S}) ≃
      Fin (n + 1) where
  toFun
    | none => 0
    | some (Sum.inl x) => x.1
    | some (Sum.inr x) => x.1
  invFun x :=
    if hx0 : x = 0 then none
    else if hxS : x ∈ S then some (Sum.inl ⟨x, hxS⟩)
    else some (Sum.inr ⟨x, hx0, hxS⟩)
  left_inv x := by
    rcases x with _ | ⟨⟨x, hx⟩ | ⟨x, hx0, hxS⟩⟩
    · simp
    · have hne : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
      simp [hne, hx]
    · simp [hx0, hxS]
  right_inv x := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · by_cases hxS : x ∈ S <;> simp [hx0, hxS]

private lemma card_sub_mem {n : ℕ} (S₁ S₂ : Finset (Fin (n + 1))) (hcard : S₁.card = S₂.card) :
    Fintype.card {x : Fin (n + 1) // x ∈ S₁} = Fintype.card {x : Fin (n + 1) // x ∈ S₂} := by
  simpa [Fintype.card_coe] using hcard

private lemma card_sub_compl {n : ℕ} (S₁ S₂ : Finset (Fin (n + 1)))
    (h0₁ : (0 : Fin (n + 1)) ∉ S₁) (h0₂ : (0 : Fin (n + 1)) ∉ S₂)
    (hcard : S₁.card = S₂.card) :
    Fintype.card {x : Fin (n + 1) // x ≠ 0 ∧ x ∉ S₁} =
      Fintype.card {x : Fin (n + 1) // x ≠ 0 ∧ x ∉ S₂} := by
  have h1 := Fintype.card_congr (splitZero S₁ h0₁)
  have h2 := Fintype.card_congr (splitZero S₂ h0₂)
  simp only [Fintype.card_option, Fintype.card_sum] at h1 h2
  have hc1 := card_sub_mem S₁ S₂ hcard
  omega

private noncomputable def permOfSubset {n : ℕ} (S₁ S₂ : Finset (Fin (n + 1)))
    (h0₁ : (0 : Fin (n + 1)) ∉ S₁) (h0₂ : (0 : Fin (n + 1)) ∉ S₂)
    (hcard : S₁.card = S₂.card) : Equiv.Perm (Fin (n + 1)) :=
  (splitZero S₁ h0₁).symm.trans
    ((Equiv.optionCongr (Equiv.sumCongr
      (Fintype.equivOfCardEq (card_sub_mem S₁ S₂ hcard))
      (Fintype.equivOfCardEq (card_sub_compl S₁ S₂ h0₁ h0₂ hcard)))).trans
      (splitZero S₂ h0₂))

private lemma permOfSubset_zero {n : ℕ} (S₁ S₂ : Finset (Fin (n + 1)))
    (h0₁ : (0 : Fin (n + 1)) ∉ S₁) (h0₂ : (0 : Fin (n + 1)) ∉ S₂)
    (hcard : S₁.card = S₂.card) :
    permOfSubset S₁ S₂ h0₁ h0₂ hcard 0 = 0 := by
  simp [permOfSubset, splitZero]

private lemma permOfSubset_mem_iff {n : ℕ} (S₁ S₂ : Finset (Fin (n + 1)))
    (h0₁ : (0 : Fin (n + 1)) ∉ S₁) (h0₂ : (0 : Fin (n + 1)) ∉ S₂)
    (hcard : S₁.card = S₂.card) (x : Fin (n + 1)) :
    permOfSubset S₁ S₂ h0₁ h0₂ hcard x ∈ S₂ ↔ x ∈ S₁ := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [permOfSubset_zero]
    exact ⟨fun h ↦ False.elim (h0₂ h), fun h ↦ False.elim (h0₁ h)⟩
  · by_cases hxS : x ∈ S₁
    · have hsp : (splitZero S₁ h0₁).symm x = some (Sum.inl ⟨x, hxS⟩) :=
        (splitZero S₁ h0₁).symm_apply_eq.mpr rfl
      dsimp [permOfSubset]
      rw [hsp]
      exact iff_of_true (Fintype.equivOfCardEq (card_sub_mem S₁ S₂ hcard) ⟨x, hxS⟩).2 hxS
    · have hsp : (splitZero S₁ h0₁).symm x = some (Sum.inr ⟨x, hx0, hxS⟩) :=
        (splitZero S₁ h0₁).symm_apply_eq.mpr rfl
      dsimp [permOfSubset]
      rw [hsp]
      have hnot : (Fintype.equivOfCardEq
          (card_sub_compl S₁ S₂ h0₁ h0₂ hcard) ⟨x, hx0, hxS⟩).1 ∉ S₂ :=
        (Fintype.equivOfCardEq (card_sub_compl S₁ S₂ h0₁ h0₂ hcard) ⟨x, hx0, hxS⟩).2.2
      exact ⟨fun h ↦ False.elim (hnot h), fun h ↦ False.elim (hxS h)⟩

private lemma isRegularOfDegree_comap_iff {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (G : SimpleGraph β) (d : ℕ)
    [DecidableRel G.Adj] [DecidableRel (G.comap e.toEmbedding).Adj] :
    (G.comap e.toEmbedding).IsRegularOfDegree d ↔ G.IsRegularOfDegree d := by
  let iso : G.comap e.toEmbedding ≃g G := { toEquiv := e, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · have heq := iso.degree_eq (e.symm y)
    have hid : iso (e.symm y) = y := e.apply_symm_apply y
    rw [hid] at heq
    exact heq.trans (h.degree_eq (e.symm y))
  · exact (iso.degree_eq x).symm.trans (h.degree_eq (e x))

private lemma isRegularGraph_comap_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (Γ : SimpleGraph (Fin n)) :
    IsRegularGraph d (Γ.comap π.toEmbedding) ↔ IsRegularGraph d Γ := by
  classical
  rw [isRegularGraph_iff, isRegularGraph_iff]
  exact isRegularOfDegree_comap_iff π Γ d

private lemma card_regular_eq_choose_mul {n d : ℕ} (S₀ : Finset (Fin (n + 1)))
    (hS₀ : S₀ ∈ (Finset.univ.erase (0 : Fin (n + 1))).powersetCard d) :
    Nat.card {Γ : SimpleGraph (Fin (n + 1)) // IsRegularGraph d Γ} =
      n.choose d *
        Nat.card {Γ : SimpleGraph (Fin (n + 1)) //
          IsRegularGraph d Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ S₀} := by
  classical
  let T := (Finset.univ.erase (0 : Fin (n + 1))).powersetCard d
  have hS₀_props : (0 : Fin (n + 1)) ∉ S₀ ∧ S₀.card = d := by
    rcases Finset.mem_powersetCard.mp hS₀ with ⟨hsub, hcard⟩
    exact ⟨fun h0 ↦ (Finset.mem_erase.mp (hsub h0)).1 rfl, hcard⟩
  have hT_props : ∀ S : T, (0 : Fin (n + 1)) ∉ S.1 ∧ S.1.card = d := fun ⟨S, hS⟩ ↦ by
    rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
    exact ⟨fun h0 ↦ (Finset.mem_erase.mp (hsub h0)).1 rfl, hcard⟩
  let eSigma : {Γ : SimpleGraph (Fin (n + 1)) // IsRegularGraph d Γ} ≃
      Σ S : T, {Γ : SimpleGraph (Fin (n + 1)) //
        IsRegularGraph d Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ S.1} :=
    { toFun := fun ⟨Γ, hΓ⟩ ↦
        have hmem : Γ.neighborFinset 0 ∈ T := by
          refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
          · rw [SimpleGraph.mem_neighborFinset] at hx
            exact Finset.mem_erase.mpr ⟨(Γ.ne_of_adj hx).symm, Finset.mem_univ _⟩
          · rw [SimpleGraph.card_neighborFinset_eq_degree, (isRegularGraph_iff.mp hΓ).degree_eq 0]
        ⟨⟨Γ.neighborFinset 0, hmem⟩, ⟨Γ, hΓ, fun x ↦ (Γ.mem_neighborFinset 0 x).symm⟩⟩
      invFun := fun ⟨_, ⟨Γ, hΓ, _⟩⟩ ↦ ⟨Γ, hΓ⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨S, hS⟩, ⟨Γ, hΓ, hAdj⟩⟩ ↦ by
        have hSeq : Γ.neighborFinset 0 = S := by
          ext x; rw [SimpleGraph.mem_neighborFinset]; exact hAdj x
        refine Sigma.ext (Subtype.ext hSeq) ?_
        dsimp only
        exact Subtype.heq_iff_coe_eq (fun G ↦ by simp [hSeq]) |>.mpr rfl }
  have hfiber : ∀ S : T,
      Nat.card {Γ : SimpleGraph (Fin (n + 1)) // IsRegularGraph d Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ S.1} =
        Nat.card {Γ : SimpleGraph (Fin (n + 1)) //
          IsRegularGraph d Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ S₀} := fun S ↦ by
    let π := permOfSubset S₀ S.1 hS₀_props.1 (hT_props S).1
      (hS₀_props.2.trans (hT_props S).2.symm)
    refine Nat.card_congr
      { toFun := fun ⟨Γ, hΓ, hAdj⟩ ↦
          ⟨Γ.comap π.toEmbedding, (isRegularGraph_comap_iff π d Γ).mpr hΓ, fun x ↦ by
            change Γ.Adj (π 0) (π x) ↔ x ∈ S₀
            rw [permOfSubset_zero, hAdj, permOfSubset_mem_iff]⟩
        invFun := fun ⟨Γ, hΓ, hAdj⟩ ↦
          ⟨Γ.comap π.symm.toEmbedding, (isRegularGraph_comap_iff π.symm d Γ).mpr hΓ, fun x ↦ by
            change Γ.Adj (π.symm 0) (π.symm x) ↔ x ∈ S.1
            have h0 : π.symm 0 = 0 := π.symm_apply_eq.mpr (permOfSubset_zero _ _ _ _ _).symm
            rw [h0, hAdj, ← permOfSubset_mem_iff S₀ S.1 hS₀_props.1 (hT_props S).1
              (hS₀_props.2.trans (hT_props S).2.symm), π.apply_symm_apply]⟩
        left_inv := fun ⟨Γ, _⟩ ↦ Subtype.ext (by ext u v; simp)
        right_inv := fun ⟨Γ, _⟩ ↦ Subtype.ext (by ext u v; simp) }
  have hcardT : Fintype.card T = n.choose d := by
    rw [Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp
  rw [Nat.card_congr eSigma, Nat.card_sigma]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardT]

/-! ### 2. Bipartite Block Decomposition for `3`-Regular Graphs on `Fin 8` -/

private def embA : Fin 3 ↪ Fin 8 where
  toFun i := ⟨i.1 + 1, by omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private def embB : Fin 4 ↪ Fin 8 where
  toFun j := ⟨j.1 + 4, by omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private lemma embA_apply (i : Fin 3) : (embA i).1 = i.1 + 1 := rfl
private lemma embB_apply (j : Fin 4) : (embB j).1 = j.1 + 4 := rfl

private def pairIdx3 (a b : Fin 3) : ℕ :=
  if min a.1 b.1 = 0 then max a.1 b.1 - 1 else 2

private lemma pairIdx3_comm (a b : Fin 3) : pairIdx3 a b = pairIdx3 b a := by
  simp only [pairIdx3, min_comm, max_comm]

private def pairIdx4 (a b : Fin 4) : ℕ :=
  (7 - min a.1 b.1) * min a.1 b.1 / 2 + (max a.1 b.1 - min a.1 b.1 - 1)

private lemma pairIdx4_comm (a b : Fin 4) : pairIdx4 a b = pairIdx4 b a := by
  simp only [pairIdx4, min_comm, max_comm]

private lemma ite_nat_le (P : Prop) [Decidable P] (a : ℕ) : (if P then a else 0) ≤ a := by
  split_ifs <;> omega

private def maskOfGraph3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] : Fin 8 :=
  ⟨(if G.Adj 0 1 then 1 else 0) + (if G.Adj 0 2 then 2 else 0) +
    (if G.Adj 1 2 then 4 else 0), by
      have := ite_nat_le (G.Adj 0 1) 1
      have := ite_nat_le (G.Adj 0 2) 2
      have := ite_nat_le (G.Adj 1 2) 4
      omega⟩

private def maskOfRow (f : Fin 4 → Bool) : Fin 16 :=
  ⟨(if f 0 then 1 else 0) + (if f 1 then 2 else 0) +
    (if f 2 then 4 else 0) + (if f 3 then 8 else 0), by
      have := ite_nat_le (f 0 = true) 1
      have := ite_nat_le (f 1 = true) 2
      have := ite_nat_le (f 2 = true) 4
      have := ite_nat_le (f 3 = true) 8
      omega⟩

private def maskOfGraph4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] : Fin 64 :=
  ⟨(if G.Adj 0 1 then 1 else 0) + (if G.Adj 0 2 then 2 else 0) +
    (if G.Adj 0 3 then 4 else 0) + (if G.Adj 1 2 then 8 else 0) +
    (if G.Adj 1 3 then 16 else 0) + (if G.Adj 2 3 then 32 else 0), by
      have := ite_nat_le (G.Adj 0 1) 1
      have := ite_nat_le (G.Adj 0 2) 2
      have := ite_nat_le (G.Adj 0 3) 4
      have := ite_nat_le (G.Adj 1 2) 8
      have := ite_nat_le (G.Adj 1 3) 16
      have := ite_nat_le (G.Adj 2 3) 32
      omega⟩

private lemma testBit_mask3 (b0 b1 b2 : Bool) :
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)
    m.testBit 0 = b0 ∧ m.testBit 1 = b1 ∧ m.testBit 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma testBit_mask4 (b0 b1 b2 b3 : Bool) :
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0)
    m.testBit 0 = b0 ∧ m.testBit 1 = b1 ∧ m.testBit 2 = b2 ∧ m.testBit 3 = b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma testBit_mask6 (b0 b1 b2 b3 b4 b5 : Bool) :
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0) +
      (if b4 then 16 else 0) + (if b5 then 32 else 0)
    m.testBit 0 = b0 ∧ m.testBit 1 = b1 ∧ m.testBit 2 = b2 ∧
      m.testBit 3 = b3 ∧ m.testBit 4 = b4 ∧ m.testBit 5 = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private lemma ne_and_decide_iff {α : Type*} {a b : α} (hab : a ≠ b)
    {P Q : Prop} [Decidable P] (h : P ↔ Q) :
    (a ≠ b ∧ decide P = true) ↔ Q :=
  ⟨fun ⟨_, hp⟩ ↦ h.mp (of_decide_eq_true hp), fun hq ↦ ⟨hab, decide_eq_true (h.mpr hq)⟩⟩

private lemma testBit_maskOfGraph3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (a b : Fin 3) :
    (a ≠ b ∧ (maskOfGraph3 G).1.testBit (pairIdx3 a b) = true) ↔ G.Adj a b := by
  have h := testBit_mask3 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 1 2))
  dsimp only at h
  have hm : (maskOfGraph3 G).1 =
      (if decide (G.Adj 0 1) then 1 else 0) + (if decide (G.Adj 0 2) then 2 else 0) +
        (if decide (G.Adj 1 2) then 4 else 0) := by
    simp only [maskOfGraph3, decide_eq_true_eq]
  rw [hm]
  fin_cases a <;> fin_cases b
  all_goals first
    | (simp; done)
    | (rw [show pairIdx3 _ _ = 0 from rfl, h.1]; exact ne_and_decide_iff (by decide)
        (by first | exact Iff.rfl | exact G.adj_comm _ _))
    | (rw [show pairIdx3 _ _ = 1 from rfl, h.2.1]; exact ne_and_decide_iff (by decide)
        (by first | exact Iff.rfl | exact G.adj_comm _ _))
    | (rw [show pairIdx3 _ _ = 2 from rfl, h.2.2]; exact ne_and_decide_iff (by decide)
        (by first | exact Iff.rfl | exact G.adj_comm _ _))

private lemma testBit_maskOfRow (f : Fin 4 → Bool) (j : Fin 4) :
    (maskOfRow f).1.testBit j.1 = f j := by
  have h := testBit_mask4 (f 0) (f 1) (f 2) (f 3)
  dsimp only [maskOfRow] at h ⊢
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private lemma testBit_maskOfGraph4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (a b : Fin 4) :
    (a ≠ b ∧ (maskOfGraph4 G).1.testBit (pairIdx4 a b) = true) ↔ G.Adj a b := by
  have h := testBit_mask6 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3))
    (decide (G.Adj 1 2)) (decide (G.Adj 1 3)) (decide (G.Adj 2 3))
  dsimp only at h
  have hm : (maskOfGraph4 G).1 =
      (if decide (G.Adj 0 1) then 1 else 0) + (if decide (G.Adj 0 2) then 2 else 0) +
        (if decide (G.Adj 0 3) then 4 else 0) + (if decide (G.Adj 1 2) then 8 else 0) +
        (if decide (G.Adj 1 3) then 16 else 0) + (if decide (G.Adj 2 3) then 32 else 0) := by
    simp only [maskOfGraph4, decide_eq_true_eq]
  rw [hm]
  fin_cases a <;> fin_cases b
  all_goals first
    | (simp; done)
    | (rw [show pairIdx4 _ _ = 0 from rfl, h.1]; exact ne_and_decide_iff (by decide)
        (by first | exact Iff.rfl | exact G.adj_comm _ _))
    | (rw [show pairIdx4 _ _ = 1 from rfl, h.2.1]; exact ne_and_decide_iff (by decide)
        (by first | exact Iff.rfl | exact G.adj_comm _ _))
    | (rw [show pairIdx4 _ _ = 2 from rfl, h.2.2.1]; exact ne_and_decide_iff (by decide)
        (by first | exact Iff.rfl | exact G.adj_comm _ _))
    | (rw [show pairIdx4 _ _ = 3 from rfl, h.2.2.2.1]; exact ne_and_decide_iff (by decide)
        (by first | exact Iff.rfl | exact G.adj_comm _ _))
    | (rw [show pairIdx4 _ _ = 4 from rfl, h.2.2.2.2.1]; exact ne_and_decide_iff (by decide)
        (by first | exact Iff.rfl | exact G.adj_comm _ _))
    | (rw [show pairIdx4 _ _ = 5 from rfl, h.2.2.2.2.2]; exact ne_and_decide_iff (by decide)
        (by first | exact Iff.rfl | exact G.adj_comm _ _))

private lemma maskOfGraph3_roundtrip :
    ∀ m : Fin 8,
      ((if m.1.testBit 0 then 1 else 0) + (if m.1.testBit 1 then 2 else 0) +
        (if m.1.testBit 2 then 4 else 0)) = m.1 := by decide

private lemma maskOfRow_roundtrip :
    ∀ r : Fin 16,
      ((if r.1.testBit 0 then 1 else 0) + (if r.1.testBit 1 then 2 else 0) +
        (if r.1.testBit 2 then 4 else 0) + (if r.1.testBit 3 then 8 else 0)) = r.1 := by decide

private lemma maskOfGraph4_roundtrip :
    ∀ m : Fin 64,
      ((if m.1.testBit 0 then 1 else 0) + (if m.1.testBit 1 then 2 else 0) +
        (if m.1.testBit 2 then 4 else 0) + (if m.1.testBit 3 then 8 else 0) +
        (if m.1.testBit 4 then 16 else 0) + (if m.1.testBit 5 then 32 else 0)) = m.1 := by
  decide

private def rowAt (r0 r1 r2 : Fin 16) (i : Fin 3) (j : Fin 4) : Bool :=
  match i with
  | 0 => r0.1.testBit j.1
  | 1 => r1.1.testBit j.1
  | 2 => r2.1.testBit j.1

private def mk8From34 (mA : Fin 8) (r0 r1 r2 : Fin 16) (mB : Fin 64) : SimpleGraph (Fin 8) where
  Adj u v :=
    if u.1 = 0 then 1 ≤ v.1 ∧ v.1 ≤ 3
    else if v.1 = 0 then 1 ≤ u.1 ∧ u.1 ≤ 3
    else if hu : u.1 ≤ 3 then
      if hv : v.1 ≤ 3 then
        u ≠ v ∧ mA.1.testBit (pairIdx3 ⟨u.1 - 1, by omega⟩ ⟨v.1 - 1, by omega⟩) = true
      else rowAt r0 r1 r2 ⟨u.1 - 1, by omega⟩ ⟨v.1 - 4, by omega⟩ = true
    else if hv : v.1 ≤ 3 then
      rowAt r0 r1 r2 ⟨v.1 - 1, by omega⟩ ⟨u.1 - 4, by omega⟩ = true
    else u ≠ v ∧ mB.1.testBit (pairIdx4 ⟨u.1 - 4, by omega⟩ ⟨v.1 - 4, by omega⟩) = true
  symm := ⟨fun u v h ↦ by
    by_cases hu0 : u.1 = 0 <;> by_cases hv0 : v.1 = 0
    · simp [hu0, hv0] at h
    · simp only [hu0, hv0, ↓reduceIte] at h ⊢; exact h
    · simp only [hu0, hv0, ↓reduceIte] at h ⊢; exact h
    · by_cases hu : u.1 ≤ 3 <;> by_cases hv : v.1 ≤ 3 <;>
        simp only [hu0, hv0, hu, hv, ↓reduceDIte, ↓reduceIte] at h ⊢
      · exact ⟨h.1.symm, by rw [pairIdx3_comm]; exact h.2⟩
      · exact h
      · exact h
      · exact ⟨h.1.symm, by rw [pairIdx4_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h ↦ by
    by_cases hu0 : u.1 = 0
    · simp [hu0] at h
    · by_cases hu : u.1 ≤ 3 <;> simp only [hu0, hu, ↓reduceDIte, ↓reduceIte] at h
      · exact h.1 rfl
      · exact h.1 rfl⟩

private instance instDecidableRelMk8From34 (mA : Fin 8) (r0 r1 r2 : Fin 16) (mB : Fin 64) :
    DecidableRel (mk8From34 mA r0 r1 r2 mB).Adj := fun u v ↦ by
  dsimp only [mk8From34]
  infer_instance

private lemma mk8From34_adj_zero (mA : Fin 8) (r0 r1 r2 : Fin 16) (mB : Fin 64) (x : Fin 8) :
    (mk8From34 mA r0 r1 r2 mB).Adj 0 x ↔ x ∈ ({1, 2, 3} : Finset (Fin 8)) := by
  fin_cases x <;> simp [mk8From34]

private lemma mk8From34_adj_A_A (mA : Fin 8) (r0 r1 r2 : Fin 16) (mB : Fin 64) (i j : Fin 3) :
    (mk8From34 mA r0 r1 r2 mB).Adj (embA i) (embA j) ↔
      i ≠ j ∧ mA.1.testBit (pairIdx3 i j) = true := by
  have h1 : (embA i).1 ≠ 0 := by simp [embA_apply]
  have h2 : (embA j).1 ≠ 0 := by simp [embA_apply]
  have h3 : (embA i).1 ≤ 3 := by simp [embA_apply]
  have h4 : (embA j).1 ≤ 3 := by simp [embA_apply]
  simp only [mk8From34, eq_false h1, eq_false h2, eq_true h3, eq_true h4, ↓reduceDIte, ↓reduceIte]
  have heq : (embA i ≠ embA j) ↔ i ≠ j := embA.injective.ne_iff
  have hi : (⟨(embA i).1 - 1, by omega⟩ : Fin 3) = i := Fin.ext (by simp [embA_apply])
  have hj : (⟨(embA j).1 - 1, by omega⟩ : Fin 3) = j := Fin.ext (by simp [embA_apply])
  rw [heq, hi, hj]

private lemma mk8From34_adj_A_B (mA : Fin 8) (r0 r1 r2 : Fin 16) (mB : Fin 64)
    (i : Fin 3) (j : Fin 4) :
    (mk8From34 mA r0 r1 r2 mB).Adj (embA i) (embB j) ↔ rowAt r0 r1 r2 i j = true := by
  have h1 : (embA i).1 ≠ 0 := by simp [embA_apply]
  have h2 : (embB j).1 ≠ 0 := by simp [embB_apply]
  have h3 : (embA i).1 ≤ 3 := by simp [embA_apply]
  have h4 : ¬ (embB j).1 ≤ 3 := by simp [embB_apply]
  simp only [mk8From34, eq_false h1, eq_false h2, eq_true h3, eq_false h4, ↓reduceDIte, ↓reduceIte]
  have hi : (⟨(embA i).1 - 1, by omega⟩ : Fin 3) = i := Fin.ext (by simp [embA_apply])
  have hj : (⟨(embB j).1 - 4, by omega⟩ : Fin 4) = j := Fin.ext (by simp [embB_apply])
  rw [hi, hj]

private lemma mk8From34_adj_B_B (mA : Fin 8) (r0 r1 r2 : Fin 16) (mB : Fin 64) (i j : Fin 4) :
    (mk8From34 mA r0 r1 r2 mB).Adj (embB i) (embB j) ↔
      i ≠ j ∧ mB.1.testBit (pairIdx4 i j) = true := by
  have h1 : (embB i).1 ≠ 0 := by simp [embB_apply]
  have h2 : (embB j).1 ≠ 0 := by simp [embB_apply]
  have h3 : ¬ (embB i).1 ≤ 3 := by simp [embB_apply]
  have h4 : ¬ (embB j).1 ≤ 3 := by simp [embB_apply]
  simp only [mk8From34, eq_false h1, eq_false h2, eq_false h3, eq_false h4, ↓reduceDIte, ↓reduceIte]
  have heq : (embB i ≠ embB j) ↔ i ≠ j := embB.injective.ne_iff
  have hi : (⟨(embB i).1 - 4, by omega⟩ : Fin 4) = i := Fin.ext (by simp [embB_apply])
  have hj : (⟨(embB j).1 - 4, by omega⟩ : Fin 4) = j := Fin.ext (by simp [embB_apply])
  rw [heq, hi, hj]

private def deg3 (mA : Fin 8) (i : Fin 3) : ℕ :=
  (List.finRange 3).countP fun k ↦ decide (i ≠ k ∧ mA.1.testBit (pairIdx3 i k) = true)

private def deg4 (mB : Fin 64) (i : Fin 4) : ℕ :=
  (List.finRange 4).countP fun k ↦ decide (i ≠ k ∧ mB.1.testBit (pairIdx4 i k) = true)

private def pop4 (r : Fin 16) : ℕ :=
  (List.finRange 4).countP fun j ↦ r.1.testBit j.1

private def colDeg (r0 r1 r2 : Fin 16) (j : Fin 4) : ℕ :=
  (if r0.1.testBit j.1 then 1 else 0) + (if r1.1.testBit j.1 then 1 else 0) +
    (if r2.1.testBit j.1 then 1 else 0)

private lemma deg3_eq_sum : ∀ (mA : Fin 8) (i : Fin 3),
    (∑ k : Fin 3, if (i ≠ k ∧ mA.1.testBit (pairIdx3 i k) = true) then 1 else 0) =
      deg3 mA i := by
  intro mA i; fin_cases mA <;> fin_cases i <;> decide

private lemma deg3_le_two : ∀ (mA : Fin 8) (i : Fin 3), deg3 mA i ≤ 2 := by
  intro mA i; fin_cases mA <;> fin_cases i <;> decide

private lemma deg4_eq_sum : ∀ (mB : Fin 64) (i : Fin 4),
    (∑ k : Fin 4, if (i ≠ k ∧ mB.1.testBit (pairIdx4 i k) = true) then 1 else 0) =
      deg4 mB i := by
  intro mB i; fin_cases mB <;> fin_cases i <;> decide

private lemma deg4_le_three : ∀ (mB : Fin 64) (i : Fin 4), deg4 mB i ≤ 3 := by
  intro mB i; fin_cases mB <;> fin_cases i <;> decide

private lemma pop4_eq_sum : ∀ (r : Fin 16),
    (∑ j : Fin 4, if r.1.testBit j.1 = true then 1 else 0) = pop4 r := by
  intro r; fin_cases r <;> decide

private lemma pop4_le_four : ∀ (r : Fin 16), pop4 r ≤ 4 := by
  intro r; fin_cases r <;> decide

private lemma colDeg_le_three (r0 r1 r2 : Fin 16) (j : Fin 4) :
    colDeg r0 r1 r2 j ≤ 3 := by
  dsimp [colDeg]; split_ifs <;> omega

private lemma degree_fin8_sum_split (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (u : Fin 8) :
    G.degree u = (if G.Adj u 0 then 1 else 0) +
      (∑ i : Fin 3, if G.Adj u (embA i) then 1 else 0) +
      (∑ j : Fin 4, if G.Adj u (embB j) then 1 else 0) := by
  rw [SimpleGraph.degree, show G.neighborFinset u = Finset.univ.filter (G.Adj u) by
    ext w; simp [SimpleGraph.mem_neighborFinset], Finset.card_filter,
    Fin.sum_univ_eight, Fin.sum_univ_three, Fin.sum_univ_four]
  have h1 : embA 0 = 1 := rfl
  have h2 : embA 1 = 2 := rfl
  have h3 : embA 2 = 3 := rfl
  have h4 : embB 0 = 4 := rfl
  have h5 : embB 1 = 5 := rfl
  have h6 : embB 2 = 6 := rfl
  have h7 : embB 3 = 7 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7]; ring

private lemma mk8From34_isRegular_iff (mA : Fin 8) (r0 r1 r2 : Fin 16) (mB : Fin 64) :
    IsRegularGraph 3 (mk8From34 mA r0 r1 r2 mB) ↔
      (deg3 mA 0 + pop4 r0 = 2 ∧ deg3 mA 1 + pop4 r1 = 2 ∧ deg3 mA 2 + pop4 r2 = 2) ∧
      (∀ j : Fin 4, deg4 mB j = 3 - colDeg r0 r1 r2 j) := by
  classical
  set M := mk8From34 mA r0 r1 r2 mB
  have h0 : M.degree 0 = 3 := by
    rw [degree_fin8_sum_split M 0]
    simp only [M.loopless.irrefl 0, ↓reduceIte, zero_add]
    have hA : ∀ i : Fin 3, M.Adj 0 (embA i) := fun i ↦
      (mk8From34_adj_zero mA r0 r1 r2 mB (embA i)).mpr (by fin_cases i <;> decide)
    have hB : ∀ j : Fin 4, ¬ M.Adj 0 (embB j) := fun j h ↦ by
      have hm := (mk8From34_adj_zero mA r0 r1 r2 mB (embB j)).mp h
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, embB_apply] at hm
      omega
    simp [hA, hB]
  have hA : ∀ i : Fin 3,
      M.degree (embA i) = 1 + deg3 mA i + pop4 (![r0, r1, r2] i) := fun i ↦ by
    rw [degree_fin8_sum_split M (embA i)]
    have h0i : M.Adj (embA i) 0 :=
      (M.adj_comm _ _).mpr ((mk8From34_adj_zero mA r0 r1 r2 mB (embA i)).mpr
        (by fin_cases i <;> decide))
    have hsumA : (∑ k : Fin 3, if M.Adj (embA i) (embA k) then 1 else 0) = deg3 mA i := by
      dsimp only [M]; simp_rw [mk8From34_adj_A_A]; exact deg3_eq_sum mA i
    have hsumB : (∑ j : Fin 4, if M.Adj (embA i) (embB j) then 1 else 0) =
        pop4 (![r0, r1, r2] i) := by
      dsimp only [M]; simp_rw [mk8From34_adj_A_B]
      fin_cases i <;> exact pop4_eq_sum _
    simp only [h0i, ↓reduceIte, hsumA, hsumB]
  have hB : ∀ j : Fin 4, M.degree (embB j) = colDeg r0 r1 r2 j + deg4 mB j := fun j ↦ by
    rw [degree_fin8_sum_split M (embB j)]
    have hn0 : ¬ M.Adj (embB j) 0 := fun h ↦ by
      have hm := (mk8From34_adj_zero mA r0 r1 r2 mB (embB j)).mp h.symm
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, embB_apply] at hm
      omega
    have hsumA : (∑ i : Fin 3, if M.Adj (embB j) (embA i) then 1 else 0) =
        colDeg r0 r1 r2 j := by
      dsimp only [M]; simp_rw [SimpleGraph.adj_comm _ (embB j) (embA _), mk8From34_adj_A_B,
        Fin.sum_univ_three]; rfl
    have hsumB : (∑ k : Fin 4, if M.Adj (embB j) (embB k) then 1 else 0) = deg4 mB j := by
      dsimp only [M]; simp_rw [mk8From34_adj_B_B]; exact deg4_eq_sum mB j
    simp only [hn0, ↓reduceIte, zero_add, hsumA, hsumB]
  rw [isRegularGraph_iff]
  constructor
  · intro hreg
    have hcA := fun i : Fin 3 ↦ (hA i).symm.trans (hreg.degree_eq (embA i))
    have hcB := fun j : Fin 4 ↦ (hB j).symm.trans (hreg.degree_eq (embB j))
    refine ⟨⟨?_, ?_, ?_⟩, fun j ↦ ?_⟩
    · have := hcA 0; rw [show ![r0, r1, r2] 0 = r0 from rfl] at this; omega
    · have := hcA 1; rw [show ![r0, r1, r2] 1 = r1 from rfl] at this; omega
    · have := hcA 2; rw [show ![r0, r1, r2] 2 = r2 from rfl] at this; omega
    · have := hcB j; have hcj := colDeg_le_three r0 r1 r2 j; omega
  · rintro ⟨⟨h0', h1', h2'⟩, hcB⟩ u
    fin_cases u
    · exact h0
    · change M.degree (embA 0) = 3
      rw [hA 0, show ![r0, r1, r2] 0 = r0 from rfl]; omega
    · change M.degree (embA 1) = 3
      rw [hA 1, show ![r0, r1, r2] 1 = r1 from rfl]; omega
    · change M.degree (embA 2) = 3
      rw [hA 2, show ![r0, r1, r2] 2 = r2 from rfl]; omega
    · change M.degree (embB 0) = 3; rw [hB 0, hcB 0]; have := colDeg_le_three r0 r1 r2 0; omega
    · change M.degree (embB 1) = 3; rw [hB 1, hcB 1]; have := colDeg_le_three r0 r1 r2 1; omega
    · change M.degree (embB 2) = 3; rw [hB 2, hcB 2]; have := colDeg_le_three r0 r1 r2 2; omega
    · change M.degree (embB 3) = 3; rw [hB 3, hcB 3]; have := colDeg_le_three r0 r1 r2 3; omega

private def degIdx4 (mB : Fin 64) : ℕ :=
  deg4 mB 0 * 64 + deg4 mB 1 * 16 + deg4 mB 2 * 4 + deg4 mB 3

private def needIdx (r0 r1 r2 : Fin 16) : ℕ :=
  (3 - colDeg r0 r1 r2 0) * 64 + (3 - colDeg r0 r1 r2 1) * 16 +
    (3 - colDeg r0 r1 r2 2) * 4 + (3 - colDeg r0 r1 r2 3)

private lemma degIdx4_eq_needIdx_iff (mB : Fin 64) (r0 r1 r2 : Fin 16) :
    degIdx4 mB = needIdx r0 r1 r2 ↔ ∀ j : Fin 4, deg4 mB j = 3 - colDeg r0 r1 r2 j := by
  have hd := fun j : Fin 4 ↦ deg4_le_three mB j
  have hc := fun j : Fin 4 ↦ colDeg_le_three r0 r1 r2 j
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2; have hd3 := hd 3
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3
  dsimp [degIdx4, needIdx]
  constructor
  · intro heq
    have h0 : deg4 mB 0 = 3 - colDeg r0 r1 r2 0 := by omega
    have h1 : deg4 mB 1 = 3 - colDeg r0 r1 r2 1 := by omega
    have h2 : deg4 mB 2 = 3 - colDeg r0 r1 r2 2 := by omega
    have h3 : deg4 mB 3 = 3 - colDeg r0 r1 r2 3 := by omega
    intro j; fin_cases j <;> assumption
  · intro hall
    rw [hall 0, hall 1, hall 2, hall 3]

private abbrev BaseTuple := Fin 8 × Fin 16 × Fin 16 × Fin 16

private abbrev ValidBase (t : BaseTuple) : Prop :=
  deg3 t.1 0 + pop4 t.2.1 = 2 ∧
  deg3 t.1 1 + pop4 t.2.2.1 = 2 ∧
  deg3 t.1 2 + pop4 t.2.2.2 = 2

private def rowsOfPop (p : ℕ) : List (Fin 16) :=
  match p with
  | 0 => [0]
  | 1 => [1, 2, 4, 8]
  | 2 => [3, 5, 6, 9, 10, 12]
  | _ => []

private lemma mem_rowsOfPop_iff (r : Fin 16) {p : ℕ} (hp : p ≤ 2) :
    r ∈ rowsOfPop p ↔ pop4 r = p := by
  interval_cases p <;> fin_cases r <;> decide

private lemma mem_rowsOfPop_sub (mA : Fin 8) (i : Fin 3) (r : Fin 16) :
    r ∈ rowsOfPop (2 - deg3 mA i) ↔ deg3 mA i + pop4 r = 2 := by
  have h := deg3_le_two mA i
  rw [mem_rowsOfPop_iff r (by omega)]
  omega

private lemma nodup_rowsOfPop (p : ℕ) : (rowsOfPop p).Nodup := by
  rcases p with _ | _ | _ | p
  · decide
  · decide
  · decide
  · exact List.nodup_nil

private def baseList : List BaseTuple :=
  (List.finRange 8).flatMap fun mA ↦
    (rowsOfPop (2 - deg3 mA 0)).flatMap fun r0 ↦
      (rowsOfPop (2 - deg3 mA 1)).flatMap fun r1 ↦
        (rowsOfPop (2 - deg3 mA 2)).map fun r2 ↦
          (mA, r0, r1, r2)

private lemma mem_baseList_iff (t : BaseTuple) : t ∈ baseList ↔ ValidBase t := by
  rcases t with ⟨mA, r0, r1, r2⟩
  simp only [baseList, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and, ValidBase,
    mem_rowsOfPop_sub]
  constructor
  · rintro ⟨mA', r0', hr0, r1', hr1, r2', hr2, hEq⟩
    cases hEq; exact ⟨hr0, hr1, hr2⟩
  · rintro ⟨hr0, hr1, hr2⟩
    exact ⟨mA, r0, hr0, r1, hr1, r2, hr2, rfl⟩

private lemma nodup_flatMap_of_proj {α β : Type*} (l : List α) (f : α → List β) (π : β → α)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) (hπ : ∀ a b, b ∈ f a → π b = a) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, hl.imp fun {a₁ a₂} hne b hb₁ hb₂ ↦ hne ?_⟩
  rw [← hπ a₁ b hb₁, ← hπ a₂ b hb₂]

private lemma nodup_baseList : baseList.Nodup := by
  refine nodup_flatMap_of_proj _ _ Prod.fst (List.nodup_finRange 8) (fun mA _ ↦ ?_) ?_
  · refine nodup_flatMap_of_proj _ _ (fun t ↦ t.2.1) (nodup_rowsOfPop _) (fun r0 _ ↦ ?_) ?_
    · refine nodup_flatMap_of_proj _ _ (fun t ↦ t.2.2.1) (nodup_rowsOfPop _) (fun r1 _ ↦ ?_) ?_
      · exact (nodup_rowsOfPop _).map (fun _ _ h ↦ by cases h; rfl)
      · intro r1 t ht; simp only [List.mem_map] at ht; rcases ht with ⟨_, _, rfl⟩; rfl
    · intro r0 t ht; simp only [List.mem_flatMap, List.mem_map] at ht
      rcases ht with ⟨_, _, _, _, rfl⟩; rfl
  · intro mA t ht; simp only [List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨_, _, _, _, _, _, rfl⟩; rfl

private def allDegs4 : List ℕ := (List.finRange 64).map degIdx4

private lemma allDegs4_count_eq_card (k : ℕ) :
    allDegs4.count k = Nat.card {mB : Fin 64 // degIdx4 mB = k} := by
  classical
  have hbeq : (fun x : ℕ ↦ x == k) = (fun x ↦ decide (x = k)) :=
    funext fun x ↦ Bool.eq_iff_iff.mpr (by simp)
  rw [allDegs4, List.count_eq_length_filter, hbeq, List.filter_map]
  have hnd : ((List.finRange 64).filter ((fun x ↦ decide (x = k)) ∘ degIdx4)).Nodup :=
    (List.nodup_finRange 64).filter _
  have hlen : (((List.finRange 64).filter ((fun x ↦ decide (x = k)) ∘ degIdx4)).map
      degIdx4).length =
      (Finset.univ.filter fun mB : Fin 64 ↦ degIdx4 mB = k).card := by
    rw [List.length_map, ← List.toFinset_card_of_nodup hnd]
    congr 1; ext m; simp
  rw [hlen, Nat.card_eq_fintype_card, Fintype.card_subtype]

private def degIdx4Literal : List ℕ :=
  [0, 80, 68, 148, 65, 145, 133, 213, 20, 100, 88, 168, 85, 165, 153, 233,
   17, 97, 85, 165, 82, 162, 150, 230, 37, 117, 105, 185, 102, 182, 170, 250,
   5, 85, 73, 153, 70, 150, 138, 218, 25, 105, 93, 173, 90, 170, 158, 238,
   22, 102, 90, 170, 87, 167, 155, 235, 42, 122, 110, 190, 107, 187, 175, 255]

private lemma allDegs4_eq_degIdx4Literal : allDegs4 = degIdx4Literal := by decide

private def hist4Match (k : ℕ) : ℕ :=
  match k with
  | 0 => 1 | 5 => 1 | 17 => 1 | 20 => 1 | 22 => 1 | 25 => 1 | 37 => 1 | 42 => 1
  | 65 => 1 | 68 => 1 | 70 => 1 | 73 => 1 | 80 => 1 | 82 => 1 | 85 => 3 | 87 => 1
  | 88 => 1 | 90 => 2 | 93 => 1 | 97 => 1 | 100 => 1 | 102 => 2 | 105 => 2 | 107 => 1
  | 110 => 1 | 117 => 1 | 122 => 1 | 133 => 1 | 138 => 1 | 145 => 1 | 148 => 1 | 150 => 2
  | 153 => 2 | 155 => 1 | 158 => 1 | 162 => 1 | 165 => 2 | 167 => 1 | 168 => 1 | 170 => 3
  | 173 => 1 | 175 => 1 | 182 => 1 | 185 => 1 | 187 => 1 | 190 => 1 | 213 => 1 | 218 => 1
  | 230 => 1 | 233 => 1 | 235 => 1 | 238 => 1 | 250 => 1 | 255 => 1 | _ => 0

private lemma allDegs4_count_eq_hist4 {k : ℕ} (hk : k < 256) :
    allDegs4.count k = hist4Match k := by
  have hq : k / 16 < 16 := by omega
  have hr : k % 16 < 16 := Nat.mod_lt _ (by decide)
  have hde : (k / 16) * 16 + k % 16 = k := Nat.div_add_mod' k 16
  have h16 : ∀ q : Fin 16, (List.finRange 16).all (fun r ↦
      decide (degIdx4Literal.count (q.1 * 16 + r.1) = hist4Match (q.1 * 16 + r.1))) = true := by
    intro q; fin_cases q <;> decide
  have hrow := of_decide_eq_true (List.all_eq_true.mp (h16 ⟨k / 16, hq⟩)
    ⟨k % 16, hr⟩ (List.mem_finRange _))
  rw [show (⟨k / 16, hq⟩ : Fin 16).1 * 16 + (⟨k % 16, hr⟩ : Fin 16).1 = k from hde] at hrow
  rw [allDegs4_eq_degIdx4Literal, hrow]

private lemma needIdx_lt (r0 r1 r2 : Fin 16) : needIdx r0 r1 r2 < 256 := by
  have hc := fun j : Fin 4 ↦ colDeg_le_three r0 r1 r2 j
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3
  dsimp [needIdx]
  omega

private def rowCode (r : Fin 16) : ℕ :=
  (if r.1.testBit 0 then 64 else 0) + (if r.1.testBit 1 then 16 else 0) +
    (if r.1.testBit 2 then 4 else 0) + (if r.1.testBit 3 then 1 else 0)

private lemma needIdx_eq_rowCode (r0 r1 r2 : Fin 16) :
    needIdx r0 r1 r2 = 255 - rowCode r0 - rowCode r1 - rowCode r2 := by
  have b_le : ∀ (r : Fin 16) (j : ℕ), (if r.1.testBit j then 1 else 0) ≤ 1 := fun r j ↦
    ite_nat_le _ 1
  have hmul (b : Bool) (c : ℕ) :
      (if b = true then c else 0) = c * (if b = true then 1 else 0) := by
    cases b <;> simp
  have h00 := b_le r0 0; have h01 := b_le r0 1; have h02 := b_le r0 2; have h03 := b_le r0 3
  have h10 := b_le r1 0; have h11 := b_le r1 1; have h12 := b_le r1 2; have h13 := b_le r1 3
  have h20 := b_le r2 0; have h21 := b_le r2 1; have h22 := b_le r2 2; have h23 := b_le r2 3
  dsimp [needIdx, rowCode, colDeg]
  simp only [hmul _ 64, hmul _ 16, hmul _ 4]
  omega

private def rowsCodeOfPop (p : ℕ) : List ℕ :=
  match p with
  | 0 => [0]
  | 1 => [64, 16, 4, 1]
  | 2 => [80, 68, 20, 65, 17, 5]
  | _ => []

private lemma rowsOfPop_map_rowCode {p : ℕ} (hp : p ≤ 2) :
    (rowsOfPop p).map rowCode = rowsCodeOfPop p := by
  interval_cases p <;> decide

private def sumForPop (p0 p1 p2 : ℕ) : ℕ :=
  ((rowsCodeOfPop p0).map fun c0 ↦
    ((rowsCodeOfPop p1).map fun c1 ↦
      ((rowsCodeOfPop p2).map fun c2 ↦ hist4Match (255 - c0 - c1 - c2)).sum).sum).sum

private lemma sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma sum_baseList_eq :
    (baseList.map fun t ↦ hist4Match (needIdx t.2.1 t.2.2.1 t.2.2.2)).sum = 553 := by
  have hrew : (baseList.map fun t ↦ hist4Match (needIdx t.2.1 t.2.2.1 t.2.2.2)).sum =
      ((List.finRange 8).map fun mA ↦
        sumForPop (2 - deg3 mA 0) (2 - deg3 mA 1) (2 - deg3 mA 2)).sum := by
    dsimp only [baseList]
    simp_rw [sum_map_flatMap, List.map_map, Function.comp_def, needIdx_eq_rowCode]
    congr 1
  rw [hrew]
  have hs : ((List.finRange 8).map fun mA ↦
      sumForPop (2 - deg3 mA 0) (2 - deg3 mA 1) (2 - deg3 mA 2)).sum = 553 := by decide
  exact hs

private lemma maskOfGraph3_mk8 (mA : Fin 8) (r0 r1 r2 : Fin 16) (mB : Fin 64) :
    maskOfGraph3 ((mk8From34 mA r0 r1 r2 mB).comap embA) = mA := by
  apply Fin.ext
  dsimp only [maskOfGraph3]
  simp only [SimpleGraph.comap_adj, mk8From34_adj_A_A]
  have ha01 : ((0 : Fin 3) ≠ 1 ∧ mA.1.testBit (pairIdx3 0 1) = true) ↔
      mA.1.testBit 0 = true := by simp [pairIdx3]
  have ha02 : ((0 : Fin 3) ≠ 2 ∧ mA.1.testBit (pairIdx3 0 2) = true) ↔
      mA.1.testBit 1 = true := by simp [pairIdx3]
  have ha12 : ((1 : Fin 3) ≠ 2 ∧ mA.1.testBit (pairIdx3 1 2) = true) ↔
      mA.1.testBit 2 = true := by simp [pairIdx3]
  simp only [ha01, ha02, ha12]
  exact maskOfGraph3_roundtrip mA

private lemma maskOfRow_mk8 (mA : Fin 8) (r0 r1 r2 : Fin 16) (mB : Fin 64) (i : Fin 3) :
    maskOfRow (fun j ↦ decide ((mk8From34 mA r0 r1 r2 mB).Adj (embA i) (embB j))) =
      match i with | 0 => r0 | 1 => r1 | 2 => r2 := by
  apply Fin.ext
  dsimp only [maskOfRow]
  simp only [mk8From34_adj_A_B, decide_eq_true_eq]
  fin_cases i
  · exact maskOfRow_roundtrip r0
  · exact maskOfRow_roundtrip r1
  · exact maskOfRow_roundtrip r2

private lemma maskOfGraph4_mk8 (mA : Fin 8) (r0 r1 r2 : Fin 16) (mB : Fin 64) :
    maskOfGraph4 ((mk8From34 mA r0 r1 r2 mB).comap embB) = mB := by
  apply Fin.ext
  dsimp only [maskOfGraph4]
  simp only [SimpleGraph.comap_adj, mk8From34_adj_B_B]
  have hb01 : ((0 : Fin 4) ≠ 1 ∧ mB.1.testBit (pairIdx4 0 1) = true) ↔
      mB.1.testBit 0 = true := by simp [pairIdx4]
  have hb02 : ((0 : Fin 4) ≠ 2 ∧ mB.1.testBit (pairIdx4 0 2) = true) ↔
      mB.1.testBit 1 = true := by simp [pairIdx4]
  have hb03 : ((0 : Fin 4) ≠ 3 ∧ mB.1.testBit (pairIdx4 0 3) = true) ↔
      mB.1.testBit 2 = true := by simp [pairIdx4]
  have hb12 : ((1 : Fin 4) ≠ 2 ∧ mB.1.testBit (pairIdx4 1 2) = true) ↔
      mB.1.testBit 3 = true := by simp [pairIdx4]
  have hb13 : ((1 : Fin 4) ≠ 3 ∧ mB.1.testBit (pairIdx4 1 3) = true) ↔
      mB.1.testBit 4 = true := by simp [pairIdx4]
  have hb23 : ((2 : Fin 4) ≠ 3 ∧ mB.1.testBit (pairIdx4 2 3) = true) ↔
      mB.1.testBit 5 = true := by simp [pairIdx4]
  simp only [hb01, hb02, hb03, hb12, hb13, hb23]
  exact maskOfGraph4_roundtrip mB

private lemma mk8From34_roundtrip (Γ : SimpleGraph (Fin 8)) [DecidableRel Γ.Adj]
    (h0 : ∀ x, Γ.Adj 0 x ↔ x ∈ ({1, 2, 3} : Finset (Fin 8))) :
    mk8From34 (maskOfGraph3 (Γ.comap embA))
      (maskOfRow fun j ↦ decide (Γ.Adj (embA 0) (embB j)))
      (maskOfRow fun j ↦ decide (Γ.Adj (embA 1) (embB j)))
      (maskOfRow fun j ↦ decide (Γ.Adj (embA 2) (embB j)))
      (maskOfGraph4 (Γ.comap embB)) = Γ := by
  ext u v
  by_cases hu0 : u.1 = 0
  · have hu : u = 0 := Fin.ext hu0; subst hu; rw [mk8From34_adj_zero, h0]
  · by_cases hv0 : v.1 = 0
    · have hv : v = 0 := Fin.ext hv0; subst hv
      rw [SimpleGraph.adj_comm _ u 0, Γ.adj_comm u 0, mk8From34_adj_zero, h0]
    · by_cases huA : u.1 ≤ 3 <;> by_cases hvA : v.1 ≤ 3
      · let i : Fin 3 := ⟨u.1 - 1, by omega⟩
        let j : Fin 3 := ⟨v.1 - 1, by omega⟩
        have hui : u = embA i := Fin.ext (by simp [embA_apply, i]; omega)
        have hvj : v = embA j := Fin.ext (by simp [embA_apply, j]; omega)
        rw [hui, hvj, mk8From34_adj_A_A, testBit_maskOfGraph3]; rfl
      · obtain ⟨i, hui⟩ : ∃ i : Fin 3, u = embA i :=
          ⟨⟨u.1 - 1, by omega⟩, Fin.ext (by simp [embA_apply]; omega)⟩
        let j : Fin 4 := ⟨v.1 - 4, by omega⟩
        have hvj : v = embB j := Fin.ext (by simp [embB_apply, j]; omega)
        rw [hui, hvj, mk8From34_adj_A_B]
        fin_cases i <;> simp [rowAt, testBit_maskOfRow]
      · obtain ⟨i, hvj⟩ : ∃ i : Fin 3, v = embA i :=
          ⟨⟨v.1 - 1, by omega⟩, Fin.ext (by simp [embA_apply]; omega)⟩
        let j : Fin 4 := ⟨u.1 - 4, by omega⟩
        have hui : u = embB j := Fin.ext (by simp [embB_apply, j]; omega)
        rw [hui, hvj, SimpleGraph.adj_comm _ (embB j) (embA i), Γ.adj_comm (embB j) (embA i),
          mk8From34_adj_A_B]
        fin_cases i <;> simp [rowAt, testBit_maskOfRow]
      · let i : Fin 4 := ⟨u.1 - 4, by omega⟩
        let j : Fin 4 := ⟨v.1 - 4, by omega⟩
        have hui : u = embB i := Fin.ext (by simp [embB_apply, i]; omega)
        have hvj : v = embB j := Fin.ext (by simp [embB_apply, j]; omega)
        rw [hui, hvj, mk8From34_adj_B_B, testBit_maskOfGraph4]; rfl

private lemma card_regular_three_eight_fiber :
    Nat.card {Γ : SimpleGraph (Fin 8) //
      IsRegularGraph 3 Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ ({1, 2, 3} : Finset (Fin 8))} = 553 := by
  classical
  let T := {t : BaseTuple // ValidBase t}
  let e : {Γ : SimpleGraph (Fin 8) //
      IsRegularGraph 3 Γ ∧ ∀ x, Γ.Adj 0 x ↔ x ∈ ({1, 2, 3} : Finset (Fin 8))} ≃
      Σ t : T, {mB : Fin 64 // degIdx4 mB = needIdx t.1.2.1 t.1.2.2.1 t.1.2.2.2} :=
    { toFun := fun ⟨Γ, hΓ, h0⟩ ↦
        let mA := maskOfGraph3 (Γ.comap embA)
        let r0 := maskOfRow fun j ↦ decide (Γ.Adj (embA 0) (embB j))
        let r1 := maskOfRow fun j ↦ decide (Γ.Adj (embA 1) (embB j))
        let r2 := maskOfRow fun j ↦ decide (Γ.Adj (embA 2) (embB j))
        let mB := maskOfGraph4 (Γ.comap embB)
        have hΓ_eq := mk8From34_roundtrip Γ h0
        have hreg := (mk8From34_isRegular_iff mA r0 r1 r2 mB).mp (hΓ_eq ▸ hΓ)
        ⟨⟨(mA, r0, r1, r2), hreg.1⟩,
          ⟨mB, (degIdx4_eq_needIdx_iff mB r0 r1 r2).mpr hreg.2⟩⟩
      invFun := fun ⟨⟨⟨mA, r0, r1, r2⟩, hbase⟩, ⟨mB, hdeg⟩⟩ ↦
        ⟨mk8From34 mA r0 r1 r2 mB,
          (mk8From34_isRegular_iff mA r0 r1 r2 mB).mpr
            ⟨hbase, (degIdx4_eq_needIdx_iff mB r0 r1 r2).mp hdeg⟩,
          mk8From34_adj_zero mA r0 r1 r2 mB⟩
      left_inv := fun ⟨Γ, _, h0⟩ ↦ Subtype.ext (mk8From34_roundtrip Γ h0)
      right_inv := fun ⟨⟨⟨mA, r0, r1, r2⟩, hbase⟩, ⟨mB, hdeg⟩⟩ ↦ by
        refine Sigma.ext (Subtype.ext ?_) ?_
        · dsimp only
          simp only [Prod.mk.injEq]
          exact ⟨by convert maskOfGraph3_mk8 mA r0 r1 r2 mB,
            by convert maskOfRow_mk8 mA r0 r1 r2 mB 0,
            by convert maskOfRow_mk8 mA r0 r1 r2 mB 1,
            by convert maskOfRow_mk8 mA r0 r1 r2 mB 2⟩
        · refine (Subtype.heq_iff_coe_eq fun x ↦ ?_).mpr ?_
          · dsimp only
            have h_iff {a₁ a₂ b₁ b₂ c₁ c₂ : Fin 16} (ha : a₁ = a₂) (hb : b₁ = b₂)
                (hc : c₁ = c₂) :
                degIdx4 x = needIdx a₁ b₁ c₁ ↔ degIdx4 x = needIdx a₂ b₂ c₂ := by
              subst ha hb hc; rfl
            refine h_iff ?_ ?_ ?_
            · convert maskOfRow_mk8 mA r0 r1 r2 mB 0
            · convert maskOfRow_mk8 mA r0 r1 r2 mB 1
            · convert maskOfRow_mk8 mA r0 r1 r2 mB 2
          · dsimp only; convert maskOfGraph4_mk8 mA r0 r1 r2 mB }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hbase_fin : (Finset.univ : Finset T).map
      ⟨Subtype.val, Subtype.coe_injective⟩ = baseList.toFinset := by
    ext t; simp [mem_baseList_iff]
  have hsum :
      (∑ t : T, Nat.card {mB : Fin 64 // degIdx4 mB = needIdx t.1.2.1 t.1.2.2.1 t.1.2.2.2}) =
      (baseList.map fun t ↦ hist4Match (needIdx t.2.1 t.2.2.1 t.2.2.2)).sum := by
    have h1 : ∀ t : T,
        Nat.card {mB : Fin 64 // degIdx4 mB = needIdx t.1.2.1 t.1.2.2.1 t.1.2.2.2} =
          hist4Match (needIdx t.1.2.1 t.1.2.2.1 t.1.2.2.2) := fun t ↦
      (allDegs4_count_eq_card _).symm.trans (allDegs4_count_eq_hist4 (needIdx_lt _ _ _))
    simp_rw [h1]
    have hmap : (∑ t : T, hist4Match (needIdx t.1.2.1 t.1.2.2.1 t.1.2.2.2)) =
        ∑ t ∈ (Finset.univ : Finset T).map ⟨Subtype.val, Subtype.coe_injective⟩,
          hist4Match (needIdx t.2.1 t.2.2.1 t.2.2.2) :=
      (Finset.sum_map (Finset.univ : Finset T) ⟨Subtype.val, Subtype.coe_injective⟩
        (fun t : BaseTuple ↦ hist4Match (needIdx t.2.1 t.2.2.1 t.2.2.2))).symm
    rw [hmap, hbase_fin]
    clear h1 hmap hbase_fin e
    suffices h : ∀ l : List BaseTuple, l.Nodup →
        (∑ t ∈ l.toFinset, hist4Match (needIdx t.2.1 t.2.2.1 t.2.2.2)) =
          (l.map fun t ↦ hist4Match (needIdx t.2.1 t.2.2.1 t.2.2.2)).sum from
      h baseList nodup_baseList
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons,
        Finset.sum_insert (mt List.mem_toFinset.mp hl.1), ih hl.2]
  rw [hsum, sum_baseList_eq]

/-- Exact number of `3`-regular simple graphs on `Fin 8` is `19355`. -/
theorem card_regular_three_eight :
    Nat.card {Γ : SimpleGraph (Fin 8) // IsRegularGraph 3 Γ} = 19355 := by
  have hS₀ : ({1, 2, 3} : Finset (Fin 8)) ∈ (Finset.univ.erase (0 : Fin 8)).powersetCard 3 := by
    decide
  rw [card_regular_eq_choose_mul ({1, 2, 3} : Finset (Fin 8)) hS₀,
    card_regular_three_eight_fiber]
  decide

/-! ### 3. Exact Switching-Graph Counts (`GM_4`, `GM_6`, `WQH_6`, `GM_8`, `WQH_8`) -/

/-- Exact number of `GM_4`-switching graphs on `Fin 4` is `8`. -/
theorem card_switchingGraphs_qGM_two :
    Nat.card (switchingGraphs (qGM 2)) = 8 := by
  rw [card_switchingGraphs_qGM_eq_sum 2 (by decide), Finset.sum_range_succ,
    Finset.sum_range_one, card_regular_zero,
    show Nat.card {Γ : SimpleGraph (Fin (2 * 2)) // IsRegularGraph 1 Γ} = 3 by
      simpa [Finset.prod_range_succ] using card_regular_one_even 2]
  decide

/-- Exact number of `WQH_4`-switching graphs on `Fin 4` is `8`. -/
theorem card_switchingGraphs_qWQH_two :
    Nat.card (switchingGraphs (qWQH 2)) = 8 :=
  (card_switchingGraphs_qWQH_eq_qGM (by decide)).trans card_switchingGraphs_qGM_two

/-- Exact number of `GM_6`-switching graphs on `Fin 6` is `172`. -/
theorem card_switchingGraphs_qGM_three :
    Nat.card (switchingGraphs (qGM 3)) = 172 := by
  rw [card_switchingGraphs_qGM_eq_sum 3 (by decide), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, card_regular_zero,
    show Nat.card {Γ : SimpleGraph (Fin (2 * 3)) // IsRegularGraph 1 Γ} = 15 by
      simpa [Finset.prod_range_succ] using card_regular_one_even 3,
    show Nat.card {Γ : SimpleGraph (Fin (2 * 3)) // IsRegularGraph 2 Γ} = 70 from
      card_regular_two_six]
  decide

/-- Exact number of `WQH_6`-switching graphs on `Fin 6` is `172`. -/
theorem card_switchingGraphs_qWQH_three :
    Nat.card (switchingGraphs (qWQH 3)) = 172 :=
  (card_switchingGraphs_qWQH_eq_qGM (by decide)).trans card_switchingGraphs_qGM_three

/-- Exact number of `GM_8`-switching graphs on `Fin 8` is `45936`. -/
theorem card_switchingGraphs_qGM_four :
    Nat.card (switchingGraphs (qGM 4)) = 45936 := by
  rw [card_switchingGraphs_qGM_eq_sum 4 (by decide), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, card_regular_zero,
    show Nat.card {Γ : SimpleGraph (Fin (2 * 4)) // IsRegularGraph 1 Γ} = 105 by
      simpa [Finset.prod_range_succ] using card_regular_one_even 4,
    show Nat.card {Γ : SimpleGraph (Fin (2 * 4)) // IsRegularGraph 2 Γ} = 3507 from
      card_regular_two_eight,
    show Nat.card {Γ : SimpleGraph (Fin (2 * 4)) // IsRegularGraph 3 Γ} = 19355 from
      card_regular_three_eight]
  decide

/-- Exact number of `WQH_8`-switching graphs on `Fin 8` is `45936`. -/
theorem card_switchingGraphs_qWQH_four :
    Nat.card (switchingGraphs (qWQH 4)) = 45936 :=
  (card_switchingGraphs_qWQH_eq_qGM (by decide)).trans card_switchingGraphs_qGM_four

end Papers.arxiv_2503_08627
