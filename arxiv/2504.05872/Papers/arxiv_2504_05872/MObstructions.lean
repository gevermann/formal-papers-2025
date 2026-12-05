module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Janasz, Izabela Leśniak, "On free
   line arrangements with double, triple and quadruple points", arXiv:2504.05872,
   https://arxiv.org/abs/2504.05872. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05872.MDeletionBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Geometric Obstructions for `(11; 10, 3, 6)` and `(13; 15, 1, 10)` in `arxiv-2504.05872`

Unconditional real non-realizability proofs for the `(11; 10, 3, 6)` and `(13; 15, 1, 10)` cases
of Theorem `\label{classy}` (`source.tex:346-352`) under standard
Lean axioms.

## Main declarations

* `not_realizable_11_10_3_6`: non-realizability of `(11, 10, 3, 6)`.
* `not_realizable_13_15_1_10`: non-realizability of `(13, 15, 1, 10)`.
-/

public section

namespace Papers.arxiv_2504_05872

open scoped LinearAlgebra.Projectivization
open Projectivization (IsProjectiveLineArrangement pointMultiplicity singularPoints
  concurrencyCount)

/-! ### 1. Real projective obstruction for `(11; 10, 3, 6)` -/

section Case11_10_3_6

private def isEvenTriple (a b c : Fin 3) : Bool :=
  (a == 0 && b == 1 && c == 2) || (a == 1 && b == 2 && c == 0) || (a == 2 && b == 0 && c == 1)

private lemma exists_perm_conj_cycle_of_same_parity (σ₁ σ₂ : Fin 3 → Fin 3)
    (h1 : Function.Injective σ₁) (h2 : Function.Injective σ₂) (hne : σ₁ ≠ σ₂)
    (hpar : isEvenTriple (σ₁ 0) (σ₁ 1) (σ₁ 2) = isEvenTriple (σ₂ 0) (σ₂ 1) (σ₂ 2)) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i : Fin 3, σ₂ (π i) = σ₁ (π (i + 1)) := by
  have hmain : ∀ a₀ a₁ a₂ b₀ b₁ b₂ : Fin 3, a₀ ≠ a₁ → a₀ ≠ a₂ → a₁ ≠ a₂ →
      b₀ ≠ b₁ → b₀ ≠ b₂ → b₁ ≠ b₂ → (a₀, a₁, a₂) ≠ (b₀, b₁, b₂) →
      isEvenTriple a₀ a₁ a₂ = isEvenTriple b₀ b₁ b₂ →
      (b₀ = a₁ ∧ b₁ = a₂ ∧ b₂ = a₀) ∨ (b₀ = a₂ ∧ b₂ = a₁ ∧ b₁ = a₀) := by decide
  have hne' : (σ₁ 0, σ₁ 1, σ₁ 2) ≠ (σ₂ 0, σ₂ 1, σ₂ 2) := fun h ↦ hne <| funext fun
    | 0 => congrArg Prod.fst h | 1 => congrArg (·.2.1) h | 2 => congrArg (·.2.2) h
  rcases hmain _ _ _ _ _ _ (h1.ne (by decide)) (h1.ne (by decide)) (h1.ne (by decide))
      (h2.ne (by decide)) (h2.ne (by decide)) (h2.ne (by decide)) hne' hpar with
      ⟨h0, h1'', h2''⟩ | ⟨h0, h2'', h1''⟩
  · exact ⟨1, fun i ↦ by fin_cases i <;> assumption⟩
  · exact ⟨Equiv.swap 1 2, fun i ↦ by fin_cases i <;> simpa using ‹_›⟩

/-- No real projective line arrangement with at most quadruple points has weak combinatorics
`(11; 10, 3, 6)`. -/
theorem not_realizable_11_10_3_6
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    (hw : weakCombinatorics 𝒜 = (11, 10, 3, 6)) : False := by
  classical
  have h𝒜_raw := (Projectivization.isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  rw [weakCombinatorics_def] at hw
  have hd : 𝒜.card = 11 := congrArg Prod.fst hw
  have hn3 : concurrencyCount 𝒜 3 = 3 := congrArg (fun x ↦ x.2.2.1) hw
  have hn4 : concurrencyCount 𝒜 4 = 6 := congrArg (fun x ↦ x.2.2.2) hw
  have hsum4 : ∑ L ∈ 𝒜, linePointCount 𝒜 L 4 = 24 := by rw [sum_linePointCount_eq, hn4]
  have hch_le : ∑ L ∈ 𝒜, (linePointCount 𝒜 L 4).choose 2 ≤ 15 := by
    have h := sum_choose_two_linePointCount_four_le h𝒜; rw [hn4] at h; exact h
  have hterm_le : ∀ L ∈ 𝒜, 4 * linePointCount 𝒜 L 4 ≤ 2 * (linePointCount 𝒜 L 4).choose 2 + 6 :=
    fun _ _ ↦ four_mul_le_two_mul_choose_two_add_six _
  have hsum_lhs : ∑ L ∈ 𝒜, 4 * linePointCount 𝒜 L 4 = 96 := by rw [← Finset.mul_sum, hsum4]; rfl
  have hsum_rhs : ∑ L ∈ 𝒜, (2 * (linePointCount 𝒜 L 4).choose 2 + 6) =
      2 * (∑ L ∈ 𝒜, (linePointCount 𝒜 L 4).choose 2) + 66 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hd]; norm_num
  have hsum_le := Finset.sum_le_sum hterm_le
  have hch_eq : ∑ L ∈ 𝒜, (linePointCount 𝒜 L 4).choose 2 = (concurrencyCount 𝒜 4).choose 2 := by
    rw [hn4]; change _ = 15; omega
  have hall_eq : ∀ L ∈ 𝒜, linePointCount 𝒜 L 4 = 2 ∨ linePointCount 𝒜 L 4 = 3 := fun L hL ↦
    (four_mul_eq_two_mul_choose_two_add_six_iff _).mp <| by
      by_contra hne
      have := Finset.sum_lt_sum hterm_le ⟨L, hL, lt_of_le_of_ne (hterm_le L hL) hne⟩; omega
  let S₃ := 𝒜.filter fun L ↦ linePointCount 𝒜 L 4 = 3
  have hS₃_card : S₃.card = 2 := by
    have : ∑ L ∈ 𝒜, linePointCount 𝒜 L 4 = 22 + S₃.card := by
      rw [Finset.sum_congr rfl fun L hL ↦ show linePointCount 𝒜 L 4 = 2 +
        if linePointCount 𝒜 L 4 = 3 then 1 else 0 by rcases hall_eq L hL with h | h <;> simp [h],
        Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hd, Finset.sum_boole, Nat.cast_id]
    omega
  rcases Finset.card_eq_two.mp hS₃_card with ⟨L₀, L₁, h01, hS₃_eq⟩
  obtain ⟨hL₀, hr4_L₀⟩ := Finset.mem_filter.mp (hS₃_eq ▸ Finset.mem_insert_self L₀ {L₁})
  obtain ⟨hL₁, hr4_L₁⟩ := Finset.mem_filter.mp
    (hS₃_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self L₁))
  have hr3_L₀ : linePointCount 𝒜 L₀ 3 = 0 := by have := line_incident_sum_quadruple h𝒜 h4 hL₀; omega
  have hr3_L₁ : linePointCount 𝒜 L₁ 3 = 0 := by have := line_incident_sum_quadruple h𝒜 h4 hL₁; omega
  have hS₂_r4 : ∀ L ∈ 𝒜, L ≠ L₀ → L ≠ L₁ → linePointCount 𝒜 L 4 = 2 := fun L hL h0 h1 ↦
    (hall_eq L hL).resolve_right fun h3 ↦ by
      have : L ∈ S₃ := Finset.mem_filter.mpr ⟨hL, h3⟩; rw [hS₃_eq] at this; simp [h0, h1] at this
  let Q := (singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = 4
  have hQ_card : Q.card = 6 := by rwa [← Projectivization.concurrencyCount_def]
  have hQL (L) : (Q.filter (· ∈ L)).card = linePointCount 𝒜 L 4 := by
    rw [linePointCount_def]; congr 1; ext p; simp only [Q, Finset.mem_filter]; tauto
  have hQ_disj : ∀ q, pointMultiplicity 𝒜 q = 4 → q ∈ L₀ → q ∉ L₁ := by
    intro q hq_mult hqL₀ hqL₁
    have hqQ : q ∈ Q :=
      Finset.mem_filter.mpr ⟨(Projectivization.mem_singularPoints_iff h𝒜 q).mpr (by omega), hq_mult⟩
    have hQ01_card : (Q.filter (· ∈ L₀) ∪ Q.filter (· ∈ L₁)).card = 5 := by
      have hi : Q.filter (· ∈ L₀) ∩ Q.filter (· ∈ L₁) = {q} := by
        ext p; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨⟨_, h0⟩, ⟨_, h1⟩⟩ ↦ (existsUnique_inter_of_ne (h𝒜_raw L₀ hL₀) (h𝒜_raw L₁ hL₁)
          h01).unique ⟨h0, h1⟩ ⟨hqL₀, hqL₁⟩, fun h ↦ h ▸ ⟨⟨hqQ, hqL₀⟩, ⟨hqQ, hqL₁⟩⟩⟩
      have := Finset.card_union_add_card_inter (Q.filter (· ∈ L₀)) (Q.filter (· ∈ L₁))
      rw [hQL L₀, hQL L₁, hr4_L₀, hr4_L₁, hi, Finset.card_singleton] at this; omega
    rcases Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hQ_card, hQ01_card] :
      (Q \ (Q.filter (· ∈ L₀) ∪ Q.filter (· ∈ L₁))).card = 1) with ⟨q', hq'eq⟩
    have hqq' : q ≠ q' := fun h ↦ (Finset.mem_sdiff.mp (hq'eq ▸ Finset.mem_singleton_self q')).2
      (h ▸ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqQ, hqL₀⟩))
    rcases Finset.card_eq_two.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_filter.mpr
        ⟨hL₁, hqL₁⟩⟩), Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hL₀, hqL₀⟩),
        ← Projectivization.pointMultiplicity_def, hq_mult] :
      (((𝒜.filter fun M ↦ q ∈ M).erase L₀).erase L₁).card = 2) with ⟨M₁, M₂, hM12, hMeq⟩
    have hM_hit : ∀ M ∈ ((𝒜.filter fun M ↦ q ∈ M).erase L₀).erase L₁,
        M ∈ 𝒜 ∧ q ∈ M ∧ q' ∈ M := by
      intro M hM; simp only [Finset.mem_erase, Finset.mem_filter] at hM
      obtain ⟨hM1, hM0, hM𝒜, hqM⟩ := hM
      have hr4M : 2 ≤ (Q.filter (· ∈ M)).card := by
        rw [hQL]; rcases hall_eq M hM𝒜 with h | h <;> omega
      have her : ((Q.filter (· ∈ M)).erase q).card = (Q.filter (· ∈ M)).card - 1 :=
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hqQ, hqM⟩)
      rcases Finset.card_pos.mp (by omega : 0 < ((Q.filter (· ∈ M)).erase q).card) with ⟨p, hp⟩
      simp only [Finset.mem_erase, Finset.mem_filter] at hp; obtain ⟨hpq, hpQ, hpM⟩ := hp
      have hnotL (L) (hL : L ∈ 𝒜) (hML : M ≠ L) (hqL : q ∈ L) : p ∉ Q.filter (· ∈ L) := fun h ↦
        hML (eq_of_mem_of_mem_of_ne (h𝒜_raw M hM𝒜) (h𝒜_raw L hL) hpq hpM hqM
          (Finset.mem_filter.mp h).2 hqL)
      exact ⟨hM𝒜, hqM, (Finset.mem_singleton.mp (hq'eq ▸ Finset.mem_sdiff.mpr
        ⟨hpQ, by simp [hnotL L₀ hL₀ hM0 hqL₀, hnotL L₁ hL₁ hM1 hqL₁]⟩)) ▸ hpM⟩
    obtain ⟨h1𝒜, hq1', hq'1⟩ := hM_hit M₁ (by rw [hMeq]; simp)
    obtain ⟨h2𝒜, hq2', hq'2⟩ := hM_hit M₂ (by rw [hMeq]; simp)
    exact hM12 (eq_of_mem_of_mem_of_ne (h𝒜_raw M₁ h1𝒜) (h𝒜_raw M₂ h2𝒜) hqq' hq1' hq'1 hq2' hq'2)
  obtain ⟨pInf, ⟨hp0, hp1⟩, _⟩ := existsUnique_inter_of_ne (h𝒜_raw L₀ hL₀) (h𝒜_raw L₁ hL₁) h01
  have e₀ := (Q.filter (· ∈ L₀)).equivFinOfCardEq (by rw [hQL, hr4_L₀])
  have e₁ := (Q.filter (· ∈ L₁)).equivFinOfCardEq (by rw [hQL, hr4_L₁])
  let R (i : Fin 3) := (e₀.symm i).1; let C (j : Fin 3) := (e₁.symm j).1
  have hR_Q (i) : R i ∈ Q := (Finset.mem_filter.mp (e₀.symm i).2).1
  have hC_Q (j) : C j ∈ Q := (Finset.mem_filter.mp (e₁.symm j).2).1
  have hR_m4 (i) : pointMultiplicity 𝒜 (R i) = 4 := (Finset.mem_filter.mp (hR_Q i)).2
  have hC_m4 (j) : pointMultiplicity 𝒜 (C j) = 4 := (Finset.mem_filter.mp (hC_Q j)).2
  have hR_L₀ (i) : R i ∈ L₀ := (Finset.mem_filter.mp (e₀.symm i).2).2
  have hC_L₁ (j) : C j ∈ L₁ := (Finset.mem_filter.mp (e₁.symm j).2).2
  have hR_inj : Function.Injective R := fun _ _ h ↦ e₀.symm.injective (Subtype.ext h)
  have hC_inj : Function.Injective C := fun _ _ h ↦ e₁.symm.injective (Subtype.ext h)
  have hRC_ne (i j) : R i ≠ C j := fun h ↦ hQ_disj (R i) (hR_m4 i) (hR_L₀ i) (h ▸ hC_L₁ j)
  choose E hE_mem hE_R hE_C using fun i j ↦
    exists_line_mem_both_of_sum_choose_two_eq h𝒜 hch_eq (hRC_ne i j) (hR_m4 i) (hC_m4 j)
  have hE_ne0 (i j) : E i j ≠ L₀ := fun h ↦ hQ_disj (C j) (hC_m4 j) (h ▸ hE_C i j) (hC_L₁ j)
  have hE_ne1 (i j) : E i j ≠ L₁ := fun h ↦ hQ_disj (R i) (hR_m4 i) (hR_L₀ i) (h ▸ hE_R i j)
  have hE_inj : ∀ i₁ j₁ i₂ j₂, E i₁ j₁ = E i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := fun i₁ j₁ i₂ j₂ heq ↦ by
    have hpair : Q.filter (· ∈ E i₁ j₁) = {R i₁, C j₁} := (Finset.eq_of_subset_of_card_le
      (fun p hp ↦ (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ Finset.mem_filter.mpr
        ⟨hR_Q i₁, hE_R i₁ j₁⟩) (fun h ↦ Finset.mem_singleton.mp h ▸ Finset.mem_filter.mpr
        ⟨hC_Q j₁, hE_C i₁ j₁⟩))
      (by rw [Finset.card_pair (hRC_ne i₁ j₁), hQL,
        hS₂_r4 _ (hE_mem i₁ j₁) (hE_ne0 i₁ j₁) (hE_ne1 i₁ j₁)])).symm
    have hRi₂ := hpair ▸ Finset.mem_filter.mpr ⟨hR_Q i₂, heq ▸ hE_R i₂ j₂⟩
    have hCj₂ := hpair ▸ Finset.mem_filter.mpr ⟨hC_Q j₂, heq ▸ hE_C i₂ j₂⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hRi₂ hCj₂
    exact ⟨hR_inj (hRi₂.resolve_right (hRC_ne i₂ j₁)).symm,
      hC_inj (hCj₂.resolve_left (hRC_ne i₁ j₂).symm).symm⟩
  have hEp_inj : Function.Injective (fun p : Fin 3 × Fin 3 ↦ E p.1 p.2) := fun p₁ p₂ h ↦
    Prod.ext (hE_inj p₁.1 p₁.2 p₂.1 p₂.2 h).1 (hE_inj p₁.1 p₁.2 p₂.1 p₂.2 h).2
  have hE_surj : ∀ M ∈ 𝒜, M ≠ L₀ → M ≠ L₁ → ∃ i j : Fin 3, E i j = M := by
    have himg : (Finset.univ : Finset (Fin 3 × Fin 3)).image (fun p ↦ E p.1 p.2) =
        (𝒜.erase L₀).erase L₁ := Finset.eq_of_subset_of_card_le
      (fun M hM ↦ by
        rcases Finset.mem_image.mp hM with ⟨⟨i, j⟩, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hE_ne1 i j, Finset.mem_erase.mpr ⟨hE_ne0 i j, hE_mem i j⟩⟩)
      (by rw [Finset.card_image_of_injective _ hEp_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, hL₁⟩),
        Finset.card_erase_of_mem hL₀, hd])
    intro M hM h0 h1
    rcases Finset.mem_image.mp (himg.symm ▸ Finset.mem_erase.mpr
      ⟨h1, Finset.mem_erase.mpr ⟨h0, hM⟩⟩) with ⟨⟨i, j⟩, _, rfl⟩; exact ⟨i, j, rfl⟩
  let T := (singularPoints 𝒜).filter fun t ↦ pointMultiplicity 𝒜 t = 3
  have hT_card : T.card = 3 := by rwa [← Projectivization.concurrencyCount_def]
  have hT_perm : ∀ t ∈ T, ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ ∀ i, t ∈ E i (σ i) := by
    intro t ht; have ht3 : pointMultiplicity 𝒜 t = 3 := (Finset.mem_filter.mp ht).2
    have hidx : ∀ i₁ j₁ i₂ j₂, t ∈ E i₁ j₁ → t ∈ E i₂ j₂ → E i₁ j₁ ≠ E i₂ j₂ →
        i₁ ≠ i₂ ∧ j₁ ≠ j₂ := fun i₁ j₁ i₂ j₂ h1 h2 hne ↦ ⟨fun hi ↦ by
      subst hi; exact hne (eq_of_mem_of_mem_of_ne (h𝒜_raw _ (hE_mem i₁ j₁))
        (h𝒜_raw _ (hE_mem i₁ j₂)) (fun h ↦ by have := hR_m4 i₁; rw [← h, ht3] at this; omega)
        h1 (hE_R i₁ j₁) h2 (hE_R i₁ j₂)), fun hj ↦ by
      subst hj; exact hne (eq_of_mem_of_mem_of_ne (h𝒜_raw _ (hE_mem i₁ j₁))
        (h𝒜_raw _ (hE_mem i₂ j₁)) (fun h ↦ by have := hC_m4 j₁; rw [← h, ht3] at this; omega)
        h1 (hE_C i₁ j₁) h2 (hE_C i₂ j₁))⟩
    let Pt := (Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p ↦ t ∈ E p.1 p.2
    have hPt_card : Pt.card = 3 := by
      have himg : Pt.image (fun p ↦ E p.1 p.2) = 𝒜.filter fun M ↦ t ∈ M := by
        ext M; simp only [Pt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨⟨i, j⟩, htE, hEq⟩ ↦ hEq ▸ ⟨hE_mem i j, htE⟩, fun ⟨hM𝒜, htM⟩ ↦ ?_⟩
        have hnot (L) (h0 : linePointCount 𝒜 L 3 = 0) : M ≠ L := fun h ↦ by
          have : 0 < linePointCount 𝒜 L 3 := by
            rw [linePointCount_def, Finset.card_pos]
            exact ⟨t, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, h ▸ htM, ht3⟩⟩
          omega
        rcases hE_surj M hM𝒜 (hnot L₀ hr3_L₀) (hnot L₁ hr3_L₁) with ⟨i, j, rfl⟩
        exact ⟨(i, j), htM, rfl⟩
      rw [← Finset.card_image_of_injective Pt hEp_inj, himg,
        ← Projectivization.pointMultiplicity_def, ht3]
    have hfst_img : Pt.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn (fun ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq ↦ by
        dsimp only at heq; subst heq; by_contra hne
        exact (hidx i₁ j₁ i₁ j₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          (fun h ↦ hne (Prod.ext rfl (hE_inj _ _ _ _ h).2))).1 rfl), hPt_card, Fintype.card_fin])
    choose σ hσ using fun i : Fin 3 ↦ show ∃ j : Fin 3, t ∈ E i j by
      rcases Finset.mem_image.mp (hfst_img.symm ▸ Finset.mem_univ i) with ⟨⟨i', j⟩, hp, hi'⟩
      dsimp only at hi'; subst hi'; exact ⟨j, (Finset.mem_filter.mp hp).2⟩
    refine ⟨σ, fun i₁ i₂ heq ↦ ?_, hσ⟩; by_contra hne
    exact (hidx i₁ (σ i₁) i₂ (σ i₂) (hσ i₁) (hσ i₂) (fun h ↦ hne (hE_inj _ _ _ _ h).1)).2 heq
  choose σ hσ_inj hσ_mem using fun (t : T) ↦ hT_perm t.1 t.2
  have hσ_ne : ∀ t₁ t₂ : T, t₁ ≠ t₂ → σ t₁ ≠ σ t₂ := fun t₁ t₂ hne hEq ↦ hne <| Subtype.ext <|
    (existsUnique_inter_of_ne (h𝒜_raw _ (hE_mem 0 (σ t₁ 0))) (h𝒜_raw _ (hE_mem 1 (σ t₁ 1)))
      (fun h ↦ absurd (hE_inj _ _ _ _ h).1 (by decide))).unique
      ⟨hσ_mem t₁ 0, hσ_mem t₁ 1⟩ ⟨hEq ▸ hσ_mem t₂ 0, hEq ▸ hσ_mem t₂ 1⟩
  obtain ⟨t₁, t₂, ht12, hpar⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : T ↦ isEvenTriple (σ t 0) (σ t 1) (σ t 2))
    (by rw [Fintype.card_bool, Fintype.card_coe, hT_card]; omega)
  obtain ⟨π, hπ⟩ := exists_perm_conj_cycle_of_same_parity (σ t₁) (σ t₂)
    (hσ_inj t₁) (hσ_inj t₂) (hσ_ne t₁ t₂ ht12) hpar
  exact real_grid_two_concurrencies_false (h𝒜_raw L₀ hL₀) (h𝒜_raw L₁ hL₁) h01 hp0 hp1
    (R := fun i ↦ R (π i)) (C := fun j ↦ C (σ t₁ (π j))) (E := fun i j ↦ E (π i) (σ t₁ (π j)))
    (fun i ↦ hR_L₀ (π i)) (fun i h ↦ hQ_disj _ (hR_m4 _) (hR_L₀ _) (h ▸ hp1))
    (hR_inj.ne (π.injective.ne (by decide))) (fun j ↦ hC_L₁ _)
    (fun j h ↦ hQ_disj _ (hC_m4 _) (h ▸ hp0) (hC_L₁ _))
    (hC_inj.ne ((hσ_inj t₁).ne (π.injective.ne (by decide))))
    (fun i j ↦ h𝒜_raw _ (hE_mem _ _)) (fun i j ↦ hE_R _ _) (fun i j ↦ hE_C _ _)
    (t₁ := t₁.1) (t₂ := t₂.1) (fun i ↦ hσ_mem t₁ (π i)) (fun i ↦ by rw [← hπ i]; exact hσ_mem t₂ _)

end Case11_10_3_6

/-! ### 2. Finite Fano-triple existence and 7-line obstruction for `(13; 15, 1, 10)` -/

section Case13_15_1_10

private abbrev Tri := Fin 3 × Fin 3 × Fin 3
private def triCoord (t : Tri) : Fin 3 → Fin 3 | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
private def triToNat (t : Tri) : ℕ := 9 * t.1.1 + 3 * t.2.1.1 + t.2.2.1
private def validTri (t : Tri) : Bool :=
  (t.1 != 0 || t.2.1 != 0) && (t.1 != 0 || t.2.2 != 0) && (t.2.1 != 0 || t.2.2 != 0)
private def compatPair (u v : Tri) : Bool := u.1 != v.1 && u.2.1 != v.2.1 && u.2.2 != v.2.2
private def agreeLe1 (u v : Tri) : Bool :=
  !(u.1 == v.1 && u.2.1 == v.2.1) && !(u.1 == v.1 && u.2.2 == v.2.2) &&
  !(u.2.1 == v.2.1 && u.2.2 == v.2.2)
private def countCoord (ts : List Tri) (k x : Fin 3) : ℕ := (ts.filter (triCoord · k == x)).length
private def validConfig (u₀ v₀ : Tri) (p₁ p₂ : Tri × Tri) : Bool :=
  let ts := [u₀, v₀, p₁.1, p₁.2, p₂.1, p₂.2]
  agreeLe1 p₁.1 p₂.1 && agreeLe1 p₁.1 p₂.2 && agreeLe1 p₁.2 p₂.1 && agreeLe1 p₁.2 p₂.2 &&
  (List.finRange 3).all fun k ↦
    decide (1 ≤ countCoord ts k 0 ∧ 2 ≤ countCoord ts k 1 ∧ 2 ≤ countCoord ts k 2)
private def hasFano (ts : List Tri) : Bool :=
  ([1, 2] : List (Fin 3)).any fun a₁ ↦ ([1, 2] : List (Fin 3)).any fun a₂ ↦
    ([1, 2] : List (Fin 3)).any fun a₃ ↦
      ts.any (· == (a₁, a₂, 0)) && ts.any (· == (0, a₂, a₃)) && ts.any (· == (a₁, 0, a₃))
private def allTris : List Tri := (List.finRange 3).flatMap fun a ↦
  (List.finRange 3).flatMap fun b ↦ (List.finRange 3).map (a, b, ·)
private def compatTris (v₀ : Tri) : List Tri :=
  allTris.filter fun t ↦ validTri t && agreeLe1 t (0, 1, 1) && agreeLe1 t v₀
private def compatPairs (v₀ : Tri) : List (Tri × Tri) :=
  (compatTris v₀).flatMap fun t₁ ↦ ((compatTris v₀).filter fun t₂ ↦
    compatPair t₁ t₂ && decide (triToNat t₁ < triToNat t₂)).map (t₁, ·)

private lemma mem_allTris : ∀ t : Tri, t ∈ allTris := by decide
private lemma agreeLe1_symm : ∀ u v : Tri, agreeLe1 u v = true → agreeLe1 v u = true := by decide
private lemma compatPair_symm : ∀ u v, compatPair u v = true → compatPair v u = true := by decide
private lemma triToNat_ne : ∀ u v, compatPair u v = true → triToNat u ≠ triToNat v := by decide
private lemma fano_of_compatPairs : ∀ v₀ ∈ ([(1, 0, 2), (1, 2, 0), (1, 2, 2)] : List Tri),
    ∀ p₁ ∈ compatPairs v₀, ∀ p₂ ∈ compatPairs v₀, validConfig (0, 1, 1) v₀ p₁ p₂ = true →
    hasFano [(0, 1, 1), v₀, p₁.1, p₁.2, p₂.1, p₂.2] = true := by decide
private def flip12 (c : Bool) (x : Fin 3) : Fin 3 :=
  if c then (if x = 1 then 2 else if x = 2 then 1 else 0) else x
private def sortPair (p : Tri × Tri) := if triToNat p.1 < triToNat p.2 then p else (p.2, p.1)
private def listFano (ts : List Tri) : Prop :=
  ∃ a₁ a₂ a₃ : Fin 3, a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧
    (a₁, a₂, 0) ∈ ts ∧ (0, a₂, a₃) ∈ ts ∧ (a₁, 0, a₃) ∈ ts
private def IsThreePairs (p₀ p₁ p₂ : Tri × Tri) : Prop :=
  let ts := [p₀.1, p₀.2, p₁.1, p₁.2, p₂.1, p₂.2]
  compatPair p₀.1 p₀.2 = true ∧ compatPair p₁.1 p₁.2 = true ∧ compatPair p₂.1 p₂.2 = true ∧
  ts.Pairwise (fun u v ↦ agreeLe1 u v = true) ∧ (∀ t ∈ ts, validTri t = true) ∧
  (∀ k : Fin 3, 1 ≤ countCoord ts k 0 ∧ 2 ≤ countCoord ts k 1 ∧ 2 ≤ countCoord ts k 2)

private lemma isThreePairs_of_perm {p₀ p₁ p₂ q₀ q₁ q₂ : Tri × Tri} (hp : IsThreePairs p₀ p₁ p₂)
    (hc : compatPair q₀.1 q₀.2 = true ∧ compatPair q₁.1 q₁.2 = true ∧ compatPair q₂.1 q₂.2 = true)
    (hperm : [q₀.1, q₀.2, q₁.1, q₁.2, q₂.1, q₂.2].Perm [p₀.1, p₀.2, p₁.1, p₁.2, p₂.1, p₂.2]) :
    IsThreePairs q₀ q₁ q₂ := by
  rcases hp with ⟨_, _, _, hpw, hval, hcnt⟩
  refine ⟨hc.1, hc.2.1, hc.2.2, (hperm.pairwise_iff fun {_ _} h ↦ agreeLe1_symm _ _ h).mpr hpw,
    fun t ht ↦ hval t (hperm.mem_iff.mp ht), fun k ↦ ?_⟩
  simpa only [countCoord, (hperm.filter _).length_eq] using hcnt k

private lemma listFano_of_perm {l₁ l₂ : List Tri} (h : l₁.Perm l₂) (hf : listFano l₁) :
    listFano l₂ :=
  let ⟨a₁, a₂, a₃, h1, h2, h3, hA, hB, hC⟩ := hf
  ⟨a₁, a₂, a₃, h1, h2, h3, h.mem_iff.mp hA, h.mem_iff.mp hB, h.mem_iff.mp hC⟩

private lemma listFano_of_normalized {v₀ : Tri} {p₁ p₂ : Tri × Tri}
    (hv₀ : v₀ ∈ ([(1, 0, 2), (1, 2, 0), (1, 2, 2)] : List Tri))
    (hp : IsThreePairs ((0, 1, 1), v₀) p₁ p₂) :
    listFano [(0, 1, 1), v₀, p₁.1, p₁.2, p₂.1, p₂.2] := by
  have hsp (p : Tri × Tri) (hc : compatPair p.1 p.2 = true) :
      [(sortPair p).1, (sortPair p).2].Perm [p.1, p.2] ∧
      compatPair (sortPair p).1 (sortPair p).2 = true ∧
      triToNat (sortPair p).1 < triToNat (sortPair p).2 := by
    unfold sortPair; split_ifs with hlt
    · exact ⟨List.Perm.refl _, hc, hlt⟩
    · exact ⟨List.Perm.swap p.1 p.2 [], compatPair_symm _ _ hc,
        lt_of_le_of_ne (Nat.le_of_not_lt hlt) (triToNat_ne _ _ hc).symm⟩
  obtain ⟨hpm1, hc1, hlt1⟩ := hsp p₁ hp.2.1; obtain ⟨hpm2, hc2, hlt2⟩ := hsp p₂ hp.2.2.1
  have hperm : [(0, 1, 1), v₀, (sortPair p₁).1, (sortPair p₁).2, (sortPair p₂).1,
      (sortPair p₂).2].Perm [(0, 1, 1), v₀, p₁.1, p₁.2, p₂.1, p₂.2] :=
    List.Perm.cons _ (List.Perm.cons _ (by simpa using hpm1.append hpm2))
  rcases isThreePairs_of_perm hp ⟨hp.1, hc1, hc2⟩ hperm with ⟨_, _, _, hpw, hval, hcnt⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hpw
  rcases hpw with ⟨⟨_, h0u1, h0v1, h0u2, h0v2⟩, ⟨hvu1, hvv1, hvu2, hvv2⟩,
    ⟨_, hu1u2, hu1v2⟩, ⟨hv1u2, hv1v2⟩, _, _⟩
  have hmemP {t₁ t₂ : Tri} (hv1 : validTri t₁ = true) (hv2 : validTri t₂ = true)
      (ha1 : agreeLe1 (0, 1, 1) t₁ = true) (hb1 : agreeLe1 v₀ t₁ = true)
      (ha2 : agreeLe1 (0, 1, 1) t₂ = true) (hb2 : agreeLe1 v₀ t₂ = true)
      (hc : compatPair t₁ t₂ = true) (hl : triToNat t₁ < triToNat t₂) :
      (t₁, t₂) ∈ compatPairs v₀ := by
    simp only [compatPairs, compatTris, List.mem_flatMap, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨_, ⟨mem_allTris _, ⟨hv1, agreeLe1_symm _ _ ha1⟩, agreeLe1_symm _ _ hb1⟩, _,
      ⟨⟨mem_allTris _, ⟨hv2, agreeLe1_symm _ _ ha2⟩, agreeLe1_symm _ _ hb2⟩, hc, hl⟩, rfl⟩
  have hfn := fano_of_compatPairs v₀ hv₀ _
    (hmemP (hval _ (by simp)) (hval _ (by simp)) h0u1 hvu1 h0v1 hvv1 hc1 hlt1) _
    (hmemP (hval _ (by simp)) (hval _ (by simp)) h0u2 hvu2 h0v2 hvv2 hc2 hlt2) (by
      simp only [validConfig, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hu1u2, hu1v2⟩, hv1u2⟩, hv1v2⟩, fun k _ ↦ hcnt k⟩)
  simp only [hasFano, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hfn
  rcases hfn with ⟨a₁, ha1, a₂, ha2, a₃, ha3, ⟨⟨_, hA, rfl⟩, ⟨_, hB, rfl⟩⟩, ⟨_, hC, rfl⟩⟩
  have hne0 (x : Fin 3) (hx : x ∈ ([1, 2] : List (Fin 3))) : x ≠ 0 := by
    rcases List.mem_cons.mp hx with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]; decide
  exact listFano_of_perm hperm ⟨a₁, a₂, a₃, hne0 _ ha1, hne0 _ ha2, hne0 _ ha3, hA, hB, hC⟩

private lemma listFano_of_zero0 {q₀ q₁ q₂ : Tri × Tri} (hq0 : q₀.1.1 = 0)
    (hq : IsThreePairs q₀ q₁ q₂) : listFano [q₀.1, q₀.2, q₁.1, q₁.2, q₂.1, q₂.2] := by
  let c₀ := decide (q₀.2.1 = 2); let c₁ := decide (q₀.1.2.1 = 2); let c₂ := decide (q₀.1.2.2 = 2)
  let F (t : Tri) : Tri := (flip12 c₀ t.1, flip12 c₁ t.2.1, flip12 c₂ t.2.2)
  have hfl : (∀ c x, flip12 c (flip12 c x) = x) ∧ (∀ c x, flip12 c x = 0 ↔ x = 0) ∧
      (∀ c x y, (flip12 c x != flip12 c y) = (x != y)) ∧
      (∀ c x y, (flip12 c x == flip12 c y) = (x == y)) ∧
      (∀ c x, (flip12 c x != 0) = (x != 0)) ∧
      (∀ c x y, (flip12 c x == y) = (x == flip12 c y)) := by decide
  have hF12 : ∀ u v : Tri, u.1 = 0 → validTri u = true → validTri v = true →
      compatPair u v = true →
      let G (t : Tri) := (flip12 (decide (v.1 = 2)) t.1, flip12 (decide (u.2.1 = 2)) t.2.1,
        flip12 (decide (u.2.2 = 2)) t.2.2)
      G u = (0, 1, 1) ∧ G v ∈ ([(1, 0, 2), (1, 2, 0), (1, 2, 2)] : List Tri) := by decide
  have hFq : IsThreePairs (F q₀.1, F q₀.2) (F q₁.1, F q₁.2) (F q₂.1, F q₂.2) := by
    rcases hq with ⟨hc0, hc1, hc2, hpw, hval, hcnt⟩
    have hmap : [F q₀.1, F q₀.2, F q₁.1, F q₁.2, F q₂.1, F q₂.2] =
        [q₀.1, q₀.2, q₁.1, q₁.2, q₂.1, q₂.2].map F := rfl
    refine ⟨by simpa [compatPair, F, hfl.2.2.1] using hc0,
      by simpa [compatPair, F, hfl.2.2.1] using hc1, by simpa [compatPair, F, hfl.2.2.1] using hc2,
      hmap ▸ List.pairwise_map.mpr (hpw.imp fun h ↦ by simpa [agreeLe1, F, hfl.2.2.2.1] using h),
      fun t ht ↦ by
        rcases List.mem_map.mp (hmap ▸ ht) with ⟨s, hs, rfl⟩
        simpa [validTri, F, hfl.2.2.2.2.1] using hval s hs, fun k ↦ ?_⟩
    let ck := match k with | 0 => c₀ | 1 => c₁ | 2 => c₂
    have hcnt' (x) : countCoord [F q₀.1, F q₀.2, F q₁.1, F q₁.2, F q₂.1, F q₂.2] k x =
        countCoord [q₀.1, q₀.2, q₁.1, q₁.2, q₂.1, q₂.2] k (flip12 ck x) := by
      rw [hmap, countCoord, countCoord, List.filter_map, List.length_map]; congr 2; funext t
      have htc : triCoord (F t) k = flip12 ck (triCoord t k) := by fin_cases k <;> rfl
      rw [Function.comp_apply, htc, hfl.2.2.2.2.2]
    rcases hcnt k with ⟨h0, h1, h2⟩; cases hck : ck
    · simpa only [hcnt', hck, flip12, Bool.false_eq_true, ↓reduceIte] using ⟨h0, h1, h2⟩
    · simpa only [hcnt', hck, flip12, ↓reduceIte] using ⟨h0, h2, h1⟩
  obtain ⟨hF1, hF2⟩ : F q₀.1 = (0, 1, 1) ∧
      F q₀.2 ∈ ([(1, 0, 2), (1, 2, 0), (1, 2, 2)] : List Tri) :=
    hF12 q₀.1 q₀.2 hq0 (hq.2.2.2.2.1 _ (by simp)) (hq.2.2.2.2.1 _ (by simp)) hq.1
  rw [hF1] at hFq
  rcases listFano_of_normalized hF2 hFq with ⟨a₁, a₂, a₃, h1, h2, h3, hA, hB, hC⟩
  have hm : ∀ t ∈ [(0, 1, 1), F q₀.2, F q₁.1, F q₁.2, F q₂.1, F q₂.2],
      F t ∈ [q₀.1, q₀.2, q₁.1, q₁.2, q₂.1, q₂.2] := fun t ht ↦ by
    rcases List.mem_map.mp (by simpa [hF1] using ht :
      t ∈ [q₀.1, q₀.2, q₁.1, q₁.2, q₂.1, q₂.2].map F) with ⟨s, hs, rfl⟩
    have hFF : F (F s) = s := Prod.ext (hfl.1 _ _) (Prod.ext (hfl.1 _ _) (hfl.1 _ _)); rwa [hFF]
  exact ⟨flip12 c₀ a₁, flip12 c₁ a₂, flip12 c₂ a₃, mt (hfl.2.1 c₀ _).mp h1,
    mt (hfl.2.1 c₁ _).mp h2, mt (hfl.2.1 c₂ _).mp h3, by simpa [F, flip12] using hm _ hA,
    by simpa [F, flip12] using hm _ hB, by simpa [F, flip12] using hm _ hC⟩

private lemma exists_fano_of_three_pairs {p₀ p₁ p₂ : Tri × Tri} (hp : IsThreePairs p₀ p₁ p₂) :
    listFano [p₀.1, p₀.2, p₁.1, p₁.2, p₂.1, p₂.2] := by
  rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (hp.2.2.2.2.2 0).1)) with ⟨t, ht⟩
  rw [List.mem_filter, beq_iff_eq] at ht; have ht0 : t.1 = 0 := ht.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  have hsw (r₀ r₁ r₂ : Tri × Tri) (hr : IsThreePairs r₀ r₁ r₂) (h0 : r₀.2.1 = 0) :=
    listFano_of_perm (List.Perm.swap r₀.1 r₀.2 _) (listFano_of_zero0 (q₀ := (r₀.2, r₀.1)) h0
      (isThreePairs_of_perm hr ⟨compatPair_symm _ _ hr.1, hr.2.1, hr.2.2.1⟩ (List.Perm.swap _ _ _)))
  have hrot (r₀ r₁ r₂ : Tri × Tri) (hr : IsThreePairs r₀ r₁ r₂) : IsThreePairs r₁ r₂ r₀ ∧
      [r₁.1, r₁.2, r₂.1, r₂.2, r₀.1, r₀.2].Perm [r₀.1, r₀.2, r₁.1, r₁.2, r₂.1, r₂.2] := by
    have hm : [r₁.1, r₁.2, r₂.1, r₂.2, r₀.1, r₀.2].Perm [r₀.1, r₀.2, r₁.1, r₁.2, r₂.1, r₂.2] := by
      simpa using List.perm_append_comm (l₁ := [r₁.1, r₁.2, r₂.1, r₂.2]) (l₂ := [r₀.1, r₀.2])
    exact ⟨isThreePairs_of_perm hr ⟨hr.2.1, hr.2.2.1, hr.1⟩ hm, hm⟩
  obtain ⟨hr1, hm1⟩ := hrot p₀ p₁ p₂ hp; obtain ⟨hr2, hm2⟩ := hrot p₁ p₂ p₀ hr1
  rcases ht.1 with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [listFano_of_zero0 ht0 hp, hsw p₀ p₁ p₂ hp ht0,
    listFano_of_perm hm1 (listFano_of_zero0 ht0 hr1), listFano_of_perm hm1 (hsw p₁ p₂ p₀ hr1 ht0),
    listFano_of_perm (hm2.trans hm1) (listFano_of_zero0 ht0 hr2),
    listFano_of_perm (hm2.trans hm1) (hsw p₂ p₀ p₁ hr2 ht0)]

private def fanoInc : Fin 7 → Fin 7 → Bool
  | 0, i => i == 0 || i == 1 || i == 2 | 1, i => i == 0 || i == 3 || i == 4
  | 2, i => i == 0 || i == 5 || i == 6 | 3, i => i == 1 || i == 3 || i == 5
  | 4, i => i == 2 || i == 4 || i == 5 | 5, i => i == 1 || i == 4 || i == 6
  | 6, i => i == 2 || i == 3 || i == 6
private def fanoPair (a₁ a₂ a₃ : Fin 3) : Fin 7 → Option (Fin 3 × Fin 3)
  | 0 => none | 1 => some (0, 0) | 2 => some (0, a₁) | 3 => some (1, 0) | 4 => some (1, a₂)
  | 5 => some (2, 0) | 6 => some (2, a₃)
private lemma fanoInc_exists_third : ∀ i₁ i₂ : Fin 7, i₁ ≠ i₂ →
    ∃ j i₃ : Fin 7, i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧
      fanoInc j i₁ = true ∧ fanoInc j i₂ = true ∧ fanoInc j i₃ = true := by decide
private lemma fanoPair_inj : ∀ a₁ a₂ a₃ : Fin 3, a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 →
    ∀ i j : Fin 7, fanoPair a₁ a₂ a₃ i = fanoPair a₁ a₂ a₃ j → i = j := by decide

private lemma fano_lines_false
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    {L₀ : Projectivization.Subspace ℝ (Fin 3 → ℝ)} (hL₀ : L₀ ∈ 𝒜)
    {g : Fin 3 → Fin 3 → Projectivization.Subspace ℝ (Fin 3 → ℝ)}
    (hg𝒜 : ∀ k x, g k x ∈ 𝒜) (hgL₀ : ∀ k x, g k x ≠ L₀)
    (hg_disj : ∀ k₁ k₂ x₁ x₂, g k₁ x₁ = g k₂ x₂ → k₁ = k₂ ∧ x₁ = x₂)
    {a₁ a₂ a₃ : Fin 3} (ha1 : a₁ ≠ 0) (ha2 : a₂ ≠ 0) (ha3 : a₃ ≠ 0)
    {P : Fin 3 → ℙ ℝ (Fin 3 → ℝ)} {Tp q₁ q₂ q₃ : ℙ ℝ (Fin 3 → ℝ)}
    (hPL₀ : ∀ k, P k ∈ L₀) (hgP : ∀ k x, P k ∈ g k x) (hTp : ∀ k, Tp ∈ g k 0)
    (hq1 : q₁ ∈ g 0 a₁ ∧ q₁ ∈ g 1 a₂ ∧ q₁ ∈ g 2 0)
    (hq2 : q₂ ∈ g 0 0 ∧ q₂ ∈ g 1 a₂ ∧ q₂ ∈ g 2 a₃)
    (hq3 : q₃ ∈ g 0 a₁ ∧ q₃ ∈ g 1 0 ∧ q₃ ∈ g 2 a₃) : False := by
  let f (i : Fin 7) := match fanoPair a₁ a₂ a₃ i with | none => L₀ | some p => g p.1 p.2
  let pt : Fin 7 → ℙ ℝ (Fin 3 → ℝ)
    | 0 => P 0 | 1 => P 1 | 2 => P 2 | 3 => Tp | 4 => q₁ | 5 => q₂ | 6 => q₃
  have hf_inj : Function.Injective f := fun i j hij ↦ fanoPair_inj a₁ a₂ a₃ ha1 ha2 ha3 i j <| by
    dsimp only [f] at hij
    cases h1 : fanoPair a₁ a₂ a₃ i <;> cases h2 : fanoPair a₁ a₂ a₃ j <;>
      rw [h1, h2] at hij <;> dsimp only at hij
    exacts [absurd hij.symm (hgL₀ _ _), absurd hij (hgL₀ _ _),
      have h := hg_disj _ _ _ _ hij; congrArg some (Prod.ext h.1 h.2)]
  have hf_mem (i) : f i ∈ 𝒜 := by dsimp only [f]; cases fanoPair a₁ a₂ a₃ i; exacts [hL₀, hg𝒜 _ _]
  have hinc : ∀ j i : Fin 7, fanoInc j i = true → pt j ∈ f i := fun j i hij ↦ by
    fin_cases j <;> simp only [fanoInc, Bool.or_eq_true, beq_iff_eq] at hij
    · rcases hij with (rfl | rfl) | rfl; exacts [hPL₀ 0, hgP 0 0, hgP 0 a₁]
    · rcases hij with (rfl | rfl) | rfl; exacts [hPL₀ 1, hgP 1 0, hgP 1 a₂]
    · rcases hij with (rfl | rfl) | rfl; exacts [hPL₀ 2, hgP 2 0, hgP 2 a₃]
    · rcases hij with (rfl | rfl) | rfl; exacts [hTp 0, hTp 1, hTp 2]
    · rcases hij with (rfl | rfl) | rfl; exacts [hq1.1, hq1.2.1, hq1.2.2]
    · rcases hij with (rfl | rfl) | rfl; exacts [hq2.1, hq2.2.1, hq2.2.2]
    · rcases hij with (rfl | rfl) | rfl; exacts [hq3.1, hq3.2.1, hq3.2.2]
  exact not_realizable_triple_covered_subarrangement h𝒜 h4 (by omega) f hf_mem hf_inj
    fun i₁ i₂ hne ↦ let ⟨j, i₃, h1, h2, hj1, hj2, hj3⟩ := fanoInc_exists_third i₁ i₂ hne
      ⟨pt j, i₃, h1, h2, hinc j i₁ hj1, hinc j i₂ hj2, hinc j i₃ hj3⟩

private lemma exists_quad_line_13_15_1_10
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    (hw : weakCombinatorics 𝒜 = (13, 15, 1, 10)) :
    ∃ Tp : ℙ ℝ (Fin 3 → ℝ), pointMultiplicity 𝒜 Tp = 3 ∧
      (∀ L ∈ 𝒜, Tp ∈ L → 2 ≤ linePointCount 𝒜 L 4) ∧
      (∀ L ∈ 𝒜, Tp ∉ L → 3 ≤ linePointCount 𝒜 L 4) ∧
      ∃ L₀ ∈ 𝒜, Tp ∉ L₀ ∧ linePointCount 𝒜 L₀ 4 = 4 := by
  classical
  rw [weakCombinatorics_def] at hw
  have hd : 𝒜.card = 13 := congrArg Prod.fst hw
  have hn2 : concurrencyCount 𝒜 2 = 15 := congrArg (fun x ↦ x.2.1) hw
  have hn3 : concurrencyCount 𝒜 3 = 1 := congrArg (fun x ↦ x.2.2.1) hw
  have hn4 : concurrencyCount 𝒜 4 = 10 := congrArg (fun x ↦ x.2.2.2) hw
  obtain ⟨Tp, hTp_mult, -, hTp_in, hTp_out⟩ := exists_unique_triple_point h𝒜 hn3
  have hdel (L) (hL : L ∈ 𝒜) : 10 ≤ 4 * linePointCount 𝒜 L 4 + 3 * linePointCount 𝒜 L 3 := by
    have := one_line_deletion_melchior_quadruple h𝒜 h4 (by omega) hL; omega
  let Tl := 𝒜.filter fun L ↦ Tp ∈ L; have hTl_card : Tl.card = 3 := by
    rwa [← Projectivization.pointMultiplicity_def]
  have hr4_in (L) (hL : L ∈ 𝒜) (h : Tp ∈ L) :
      2 ≤ linePointCount 𝒜 L 4 ∧ linePointCount 𝒜 L 4 ≤ 3 := by
    have := hTp_in L hL h; have := hdel L hL; have := line_incident_sum_quadruple h𝒜 h4 hL; omega
  have hr4_out (L) (hL : L ∈ 𝒜) (h : Tp ∉ L) :
      3 ≤ linePointCount 𝒜 L 4 ∧ linePointCount 𝒜 L 4 ≤ 4 := by
    have := hTp_out L hL h; have := hdel L hL; have := line_incident_sum_quadruple h𝒜 h4 hL; omega
  refine ⟨Tp, hTp_mult, fun L hL h ↦ (hr4_in L hL h).1, fun L hL h ↦ (hr4_out L hL h).1, ?_⟩
  by_contra hall; push Not at hall; have hsub : Tl ⊆ 𝒜 := Finset.filter_subset _ _
  have hsplit : ∑ L ∈ 𝒜 \ Tl, linePointCount 𝒜 L 4 + ∑ L ∈ Tl, linePointCount 𝒜 L 4 = 40 := by
    rw [Finset.sum_sdiff hsub, sum_linePointCount_eq, hn4]
  have hle1 : ∑ L ∈ Tl, linePointCount 𝒜 L 4 ≤ 9 := (Finset.sum_le_sum (g := fun _ ↦ 3) fun L hL ↦
    (hr4_in L (Finset.mem_filter.mp hL).1 (Finset.mem_filter.mp hL).2).2).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, hTl_card])
  have hle2 : ∑ L ∈ 𝒜 \ Tl, linePointCount 𝒜 L 4 ≤ 30 := (Finset.sum_le_sum (g := fun _ ↦ 3)
    fun L hL ↦ by
      have hL𝒜 := (Finset.mem_sdiff.mp hL).1
      have hTp : Tp ∉ L := fun h ↦ (Finset.mem_sdiff.mp hL).2 (Finset.mem_filter.mpr ⟨hL𝒜, h⟩)
      have := hr4_out L hL𝒜 hTp; have := hall L hL𝒜 hTp; omega).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hsub, hd, hTl_card])
  omega

/-- No real projective line arrangement with at most quadruple points has weak combinatorics
`(13; 15, 1, 10)`. -/
theorem not_realizable_13_15_1_10
    {𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ))}
    (h𝒜 : IsProjectiveLineArrangement 𝒜) (h4 : HasAtMostQuadruplePoints 𝒜)
    (hw : weakCombinatorics 𝒜 = (13, 15, 1, 10)) : False := by
  classical
  have h𝒜_raw := (Projectivization.isProjectiveLineArrangement_iff 𝒜).mp h𝒜
  obtain ⟨Tp, hTp_mult, hr4_in, hr4_out, L₀, hL₀, hTp_not_L₀, hr4_L₀⟩ :=
    exists_quad_line_13_15_1_10 h𝒜 h4 hw
  rw [weakCombinatorics_def] at hw
  have hd : 𝒜.card = 13 := congrArg Prod.fst hw
  have hn4 : concurrencyCount 𝒜 4 = 10 := congrArg (fun x ↦ x.2.2.2) hw
  let Tl := 𝒜.filter fun L ↦ Tp ∈ L
  have hTl_card : Tl.card = 3 := by rwa [← Projectivization.pointMultiplicity_def]
  let Q := (singularPoints 𝒜).filter fun p ↦ pointMultiplicity 𝒜 p = 4
  have hQ_card : Q.card = 10 := by rwa [← Projectivization.concurrencyCount_def]
  let P₀ := Q.filter (· ∈ L₀)
  have hQL (M) : (Q.filter (· ∈ M)).card = linePointCount 𝒜 M 4 := by
    rw [linePointCount_def]; congr 1; ext q; simp only [Q, Finset.mem_filter]; tauto
  have hP₀_card : P₀.card = 4 := by rw [hQL L₀, hr4_L₀]
  let G (p : ℙ ℝ (Fin 3 → ℝ)) := (𝒜.erase L₀).filter fun M ↦ p ∈ M
  have hG_card : ∀ p ∈ P₀, (G p).card = 3 := fun p hp ↦ by
    rw [← Projectivization.pointMultiplicity_def, pointMultiplicity_erase_of_mem hL₀
      (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2]
  have hG_disj : Set.PairwiseDisjoint (P₀ : Set (ℙ ℝ (Fin 3 → ℝ))) G := fun p₁ hp₁ p₂ hp₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro M h1 h2
    simp only [G, Finset.mem_filter, Finset.mem_erase] at h1 h2
    exact h1.1.1 (eq_of_mem_of_mem_of_ne (h𝒜_raw M h1.1.2) (h𝒜_raw L₀ hL₀) hne h1.2 h2.2
      (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2)
  have hG_union : P₀.biUnion G = 𝒜.erase L₀ := Finset.eq_of_subset_of_card_le
    (fun M hM ↦ let ⟨_, _, h⟩ := Finset.mem_biUnion.mp hM; (Finset.mem_filter.mp h).1)
    (by rw [Finset.card_biUnion hG_disj, Finset.sum_congr rfl hG_card, Finset.sum_const,
      smul_eq_mul, hP₀_card, Finset.card_erase_of_mem hL₀, hd])
  choose locP hlocP_mem hlocP_G using fun (M : Tl) ↦ Finset.mem_biUnion.mp (hG_union.symm ▸
    Finset.mem_erase.mpr ⟨fun (h : M.1 = L₀) ↦ hTp_not_L₀ (h ▸ (Finset.mem_filter.mp M.2).2),
      (Finset.mem_filter.mp M.2).1⟩)
  have hlocP_inj : Function.Injective locP := fun M₁ M₂ hEq ↦ by_contra fun hne ↦ hne <|
    Subtype.ext <| eq_of_mem_of_mem_of_ne (h𝒜_raw _ (Finset.mem_filter.mp M₁.2).1)
      (h𝒜_raw _ (Finset.mem_filter.mp M₂.2).1)
      (fun (h : locP M₁ = Tp) ↦ hTp_not_L₀ (h ▸ (Finset.mem_filter.mp (hlocP_mem M₁)).2))
      (Finset.mem_filter.mp (hlocP_G M₁)).2 (Finset.mem_filter.mp M₁.2).2
      (hEq ▸ (Finset.mem_filter.mp (hlocP_G M₂)).2) (Finset.mem_filter.mp M₂.2).2
  let PTl := Finset.univ.image locP
  rcases Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset (fun p hp ↦
    let ⟨M, _, hM⟩ := Finset.mem_image.mp hp; hM ▸ hlocP_mem M), hP₀_card,
    Finset.card_image_of_injective _ hlocP_inj, Finset.card_univ, Fintype.card_coe, hTl_card] :
    (P₀ \ PTl).card = 1) with ⟨p₀, hp0_eq⟩
  obtain ⟨hp₀_P₀, hp₀_not⟩ := Finset.mem_sdiff.mp (hp0_eq ▸ Finset.mem_singleton_self p₀)
  have eTl : Tl ≃ Fin 3 := Tl.equivFinOfCardEq hTl_card
  let tL (k : Fin 3) := (eTl.symm k).1; let P (k : Fin 3) := locP (eTl.symm k)
  have hP_P₀ (k) : P k ∈ P₀ := hlocP_mem (eTl.symm k)
  have hP_inj : Function.Injective P := fun _ _ h ↦ eTl.symm.injective (hlocP_inj h)
  have hP_ne_p₀ (k) : P k ≠ p₀ := fun h ↦
    hp₀_not (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  choose ga gb hgab hGeq using fun k ↦ Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem
    (hlocP_G (eTl.symm k)), hG_card _ (hP_P₀ k)] : ((G (P k)).erase (tL k)).card = 2)
  let g : Fin 3 → Fin 3 → Projectivization.Subspace ℝ (Fin 3 → ℝ)
    | k, 0 => tL k | k, 1 => ga k | k, 2 => gb k
  have hg_mem (k x) : g k x ∈ G (P k) := by
    fin_cases x; exacts [hlocP_G (eTl.symm k),
      (Finset.mem_erase.mp (by dsimp only [g]; rw [hGeq k]; simp)).2,
      (Finset.mem_erase.mp (by dsimp only [g]; rw [hGeq k]; simp)).2]
  have hg_inj (k) : Function.Injective (g k) := fun x₁ x₂ hx ↦ by
    have ha0 : ga k ≠ tL k := (Finset.mem_erase.mp (by rw [hGeq k]; simp)).1
    have hb0 : gb k ≠ tL k := (Finset.mem_erase.mp (by rw [hGeq k]; simp)).1
    fin_cases x₁ <;> fin_cases x₂ <;> simp_all [g, ha0.symm, hb0.symm, (hgab k).symm]
  have hg_surj : ∀ k M, M ∈ G (P k) → ∃ x, g k x = M := fun k M hM ↦
    if hMt : M = tL k then ⟨0, hMt.symm⟩ else (Finset.mem_insert.mp (hGeq k ▸
      Finset.mem_erase.mpr ⟨hMt, hM⟩)).elim (fun h ↦ ⟨1, h.symm⟩)
      (fun h ↦ ⟨2, (Finset.mem_singleton.mp h).symm⟩)
  have hg𝒜 (k x) : g k x ∈ 𝒜 := (Finset.mem_erase.mp (Finset.mem_filter.mp (hg_mem k x)).1).2
  have hgL₀ (k x) : g k x ≠ L₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hg_mem k x)).1).1
  have hgP (k x) : P k ∈ g k x := (Finset.mem_filter.mp (hg_mem k x)).2
  have hg_disj : ∀ k₁ k₂ x₁ x₂, g k₁ x₁ = g k₂ x₂ → k₁ = k₂ ∧ x₁ = x₂ := fun k₁ k₂ x₁ x₂ heq ↦ by
    have hk : k₁ = k₂ := by_contra fun hne ↦ Finset.disjoint_left.mp
      (hG_disj (hP_P₀ k₁) (hP_P₀ k₂) (hP_inj.ne hne)) (hg_mem k₁ x₁) (heq ▸ hg_mem k₂ x₂)
    subst hk; exact ⟨rfl, hg_inj k₁ heq⟩
  have eg0 : G p₀ ≃ Fin 3 := (G p₀).equivFinOfCardEq (hG_card p₀ hp₀_P₀)
  let g₀ (i : Fin 3) := (eg0.symm i).1; have hg₀G (i) : g₀ i ∈ G p₀ := (eg0.symm i).2
  have hg₀𝒜 (i) : g₀ i ∈ 𝒜 := (Finset.mem_erase.mp (Finset.mem_filter.mp (hg₀G i)).1).2
  let Qoff := Q.filter fun q ↦ q ∉ L₀
  have hQoff_card : Qoff.card = 6 := by
    have hdisj : Disjoint P₀ Qoff := Finset.disjoint_filter_filter_not Q Q (· ∈ L₀)
    have hu : P₀ ∪ Qoff = Q := Finset.filter_union_filter_not_eq (· ∈ L₀) Q
    rw [← hu, Finset.card_union_of_disjoint hdisj, hP₀_card] at hQ_card; omega
  have hQoff_hit : ∀ q ∈ Qoff, ∀ p ∈ P₀, ∃! M ∈ G p, q ∈ M := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqQ, hq_not_L₀⟩
    have hle1 : ∀ p ∈ P₀, ((G p).filter fun M ↦ q ∈ M).card ≤ 1 := fun p hp ↦
      Finset.card_le_one.mpr fun M₁ h1 M₂ h2 ↦ by
        simp only [G, Finset.mem_filter, Finset.mem_erase] at h1 h2
        exact eq_of_mem_of_mem_of_ne (h𝒜_raw M₁ h1.1.1.2) (h𝒜_raw M₂ h2.1.1.2)
          (fun (h : q = p) ↦ hq_not_L₀ (h ▸ (Finset.mem_filter.mp hp).2))
          h1.2 h1.1.2 h2.2 h2.1.2
    have hsum_q : ∑ p ∈ P₀, ((G p).filter fun M ↦ q ∈ M).card = 4 := by
      have hfilt : P₀.biUnion (fun p ↦ (G p).filter fun M ↦ q ∈ M) = 𝒜.filter fun M ↦ q ∈ M := by
        ext M; simp only [Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun ⟨_, _, hMG, hqM⟩ ↦ ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hMG).1).2, hqM⟩,
          fun ⟨hM𝒜, hqM⟩ ↦ ?_⟩
        rcases Finset.mem_biUnion.mp (hG_union.symm ▸ Finset.mem_erase.mpr
          ⟨fun (h : M = L₀) ↦ hq_not_L₀ (h ▸ hqM), hM𝒜⟩) with ⟨p, hp, hMG⟩
        exact ⟨p, hp, hMG, hqM⟩
      rw [← Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne ↦
        (hG_disj hp₁ hp₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        hfilt, ← Projectivization.pointMultiplicity_def, (Finset.mem_filter.mp hqQ).2]
    intro p hp
    rcases Finset.card_eq_one.mp (by_contra fun hne ↦ by
      have := Finset.sum_lt_sum hle1 ⟨p, hp, lt_of_le_of_ne (hle1 p hp) hne⟩
      rw [hsum_q, Finset.sum_const, smul_eq_mul, hP₀_card] at this; omega :
      ((G p).filter fun M ↦ q ∈ M).card = 1) with ⟨M, hMeq⟩
    exact ⟨M, Finset.mem_filter.mp (hMeq ▸ Finset.mem_singleton_self M),
      fun M' hM' ↦ Finset.mem_singleton.mp (hMeq ▸ Finset.mem_filter.mpr hM')⟩
  have hQoff_cnt : ∀ p ∈ P₀, ∀ M ∈ G p, (Qoff.filter fun q ↦ q ∈ M).card + 1 =
      linePointCount 𝒜 M 4 := fun p hp M hMG ↦ by
    have hfilt_eq : Q.filter (· ∈ M) = insert p (Qoff.filter fun q ↦ q ∈ M) := by
      ext q; simp only [Qoff, Finset.mem_insert, Finset.mem_filter]
      refine ⟨fun ⟨hqQ, hqM⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ ⟨(Finset.mem_filter.mp hp).1,
        (Finset.mem_filter.mp hMG).2⟩) fun h ↦ ⟨h.1.1, h.2⟩⟩
      by_cases hqL₀ : q ∈ L₀
      · simp only [G, Finset.mem_filter, Finset.mem_erase] at hMG
        exact Or.inl ((existsUnique_inter_of_ne (h𝒜_raw M hMG.1.2) (h𝒜_raw L₀ hL₀) hMG.1.1).unique
          ⟨hqM, hqL₀⟩ ⟨hMG.2, (Finset.mem_filter.mp hp).2⟩)
      · exact Or.inr ⟨⟨hqQ, hqL₀⟩, hqM⟩
    have hpnot : p ∉ Qoff.filter fun q ↦ q ∈ M :=
      fun h ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2 (Finset.mem_filter.mp hp).2
    rw [← hQL M, hfilt_eq, Finset.card_insert_of_notMem hpnot]
  have hQoff_g0_card : ∀ i : Fin 3, (Qoff.filter fun q ↦ q ∈ g₀ i).card = 2 := by
    have hge2 (i : Fin 3) : 2 ≤ (Qoff.filter fun q ↦ q ∈ g₀ i).card := by
      have hnotTl : Tp ∉ g₀ i := fun hTp ↦
        Finset.disjoint_left.mp (hG_disj (hlocP_mem ⟨g₀ i, Finset.mem_filter.mpr ⟨hg₀𝒜 i, hTp⟩⟩)
          hp₀_P₀ (fun h ↦ hp₀_not (h ▸ Finset.mem_image_of_mem locP (Finset.mem_univ _))))
          (hlocP_G ⟨g₀ i, Finset.mem_filter.mpr ⟨hg₀𝒜 i, hTp⟩⟩) (hg₀G i)
      have := hr4_out (g₀ i) (hg₀𝒜 i) hnotTl; have := hQoff_cnt p₀ hp₀_P₀ (g₀ i) (hg₀G i); omega
    have hsum6 : ∑ i : Fin 3, (Qoff.filter fun q ↦ q ∈ g₀ i).card = 6 := by
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
          (fun i ↦ Qoff.filter fun q ↦ q ∈ g₀ i) := fun i₁ _ i₂ _ hne ↦ by
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro q h1 h2
        rcases hQoff_hit q (Finset.mem_filter.mp h1).1 p₀ hp₀_P₀ with ⟨_, _, hu⟩
        exact hne (eg0.symm.injective (Subtype.ext ((hu _ ⟨hg₀G i₁,
          (Finset.mem_filter.mp h1).2⟩).trans (hu _ ⟨hg₀G i₂, (Finset.mem_filter.mp h2).2⟩).symm)))
      have hu : (Finset.univ : Finset (Fin 3)).biUnion (fun i ↦ Qoff.filter fun q ↦ q ∈ g₀ i) =
          Qoff := by
        ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hq, _⟩ ↦ hq, fun hq ↦ let ⟨M, ⟨hMG, hqM⟩, _⟩ := hQoff_hit q hq p₀ hp₀_P₀
          ⟨eg0 ⟨M, hMG⟩, hq, by simpa [g₀] using hqM⟩⟩
      rw [← Finset.card_biUnion hdisj, hu, hQoff_card]
    intro i; have := hge2 0; have := hge2 1; have := hge2 2; rw [Fin.sum_univ_three] at hsum6
    match i with | 0 => omega | 1 => omega | 2 => omega
  choose qf qt hqft_ne hqft_eq using fun i ↦ Finset.card_eq_two.mp (hQoff_g0_card i)
  let qFun (x : Fin 3 × Bool) := if x.2 then qf x.1 else qt x.1
  have hqFun_mem : ∀ x : Fin 3 × Bool, qFun x ∈ Qoff ∧ qFun x ∈ g₀ x.1 := fun ⟨i, b⟩ ↦ by
    cases b <;> exact Finset.mem_filter.mp (by rw [hqft_eq i]; simp [qFun])
  have hqFun_inj : Function.Injective qFun := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hEq ↦ by
    have hi : i₁ = i₂ := by
      rcases hQoff_hit (qFun (i₁, b₁)) (hqFun_mem (i₁, b₁)).1 p₀ hp₀_P₀ with ⟨_, _, hu⟩
      exact eg0.symm.injective (Subtype.ext ((hu _ ⟨hg₀G i₁, (hqFun_mem (i₁, b₁)).2⟩).trans
        (hu _ ⟨hg₀G i₂, hEq ▸ (hqFun_mem (i₂, b₂)).2⟩).symm))
    subst hi; cases b₁ <;> cases b₂
    exacts [rfl, absurd hEq.symm (hqft_ne i₁), absurd hEq (hqft_ne i₁), rfl]
  let qs := ([(0, true), (0, false), (1, true), (1, false), (2, true), (2, false)] :
    List (Fin 3 × Bool)).map qFun
  have hqs_nodup : qs.Nodup := List.Nodup.map hqFun_inj (by decide)
  have hqs_Qoff : ∀ q ∈ qs, q ∈ Qoff := fun q hq ↦
    let ⟨x, _, hx⟩ := List.mem_map.mp hq; hx ▸ (hqFun_mem x).1
  have hqs_toFinset : qs.toFinset = Qoff := Finset.eq_of_subset_of_card_le
    (fun q hq ↦ hqs_Qoff q (List.mem_toFinset.mp hq))
    (by rw [List.toFinset_card_of_nodup hqs_nodup, hQoff_card]; rfl)
  choose φ hφ using fun (q : ℙ ℝ (Fin 3 → ℝ)) (k : Fin 3) ↦ show ∃ x : Fin 3, q ∈ Qoff → q ∈ g k x
    by by_cases hq : q ∈ Qoff
       · rcases hQoff_hit q hq (P k) (hP_P₀ k) with ⟨M, ⟨hMG, hqM⟩, _⟩
         rcases hg_surj k M hMG with ⟨x, rfl⟩; exact ⟨x, fun _ ↦ hqM⟩
       · exact ⟨0, fun h ↦ (hq h).elim⟩
  let tri (q : ℙ ℝ (Fin 3 → ℝ)) : Tri := (φ q 0, φ q 1, φ q 2)
  have hφ_iff : ∀ q ∈ Qoff, ∀ k x, q ∈ g k x ↔ φ q k = x := fun q hq k x ↦ ⟨fun hx ↦ by
    rcases hQoff_hit q hq (P k) (hP_P₀ k) with ⟨_, _, hu⟩
    exact hg_inj k ((hu _ ⟨hg_mem k _, hφ q k hq⟩).trans (hu _ ⟨hg_mem k x, hx⟩).symm),
    fun hx ↦ hx ▸ hφ q k hq⟩
  have hT_cfg : IsThreePairs (tri (qf 0), tri (qt 0)) (tri (qf 1), tri (qt 1))
      (tri (qf 2), tri (qt 2)) := by
    have hcomp (i) : compatPair (tri (qf i)) (tri (qt i)) = true := by
      have hneq (k) : φ (qf i) k ≠ φ (qt i) k := fun heq ↦ hqft_ne i <|
        (existsUnique_inter_of_ne (h𝒜_raw _ (hg₀𝒜 i)) (h𝒜_raw _ (hg𝒜 k _)) (fun h ↦
          Finset.disjoint_left.mp (hG_disj hp₀_P₀ (hP_P₀ k) (hP_ne_p₀ k).symm)
            (hg₀G i) (h ▸ hg_mem k _))).unique
          ⟨(hqFun_mem (i, true)).2, hφ _ k (hqFun_mem (i, true)).1⟩
          ⟨(hqFun_mem (i, false)).2, heq ▸ hφ _ k (hqFun_mem (i, false)).1⟩
      simp only [compatPair, tri, Bool.and_eq_true, bne_iff_ne]; exact ⟨⟨hneq 0, hneq 1⟩, hneq 2⟩
    have hmap : [tri (qf 0), tri (qt 0), tri (qf 1), tri (qt 1), tri (qf 2), tri (qt 2)] =
        qs.map tri := rfl
    refine ⟨hcomp 0, hcomp 1, hcomp 2, hmap ▸ List.pairwise_map.mpr ?_, fun t ht ↦ ?_, fun k ↦ ?_⟩
    · refine hqs_nodup.imp_of_mem fun {q₁ q₂} hq1 hq2 hne ↦ ?_
      have hag (k₁ k₂) (hk12 : k₁ ≠ k₂) (h1 : φ q₁ k₁ = φ q₂ k₁) : φ q₁ k₂ ≠ φ q₂ k₂ := fun h2 ↦
        hne ((existsUnique_inter_of_ne (h𝒜_raw _ (hg𝒜 k₁ _)) (h𝒜_raw _ (hg𝒜 k₂ _))
          (fun h ↦ hk12 (hg_disj _ _ _ _ h).1)).unique
          ⟨hφ _ k₁ (hqs_Qoff _ hq1), hφ _ k₂ (hqs_Qoff _ hq1)⟩
          ⟨h1 ▸ hφ _ k₁ (hqs_Qoff _ hq2), h2 ▸ hφ _ k₂ (hqs_Qoff _ hq2)⟩)
      simp only [agreeLe1, tri, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne]
      exact ⟨⟨if h : φ q₁ 0 = φ q₂ 0 then Or.inr (hag 0 1 (by decide) h) else Or.inl h,
        if h : φ q₁ 0 = φ q₂ 0 then Or.inr (hag 0 2 (by decide) h) else Or.inl h⟩,
        if h : φ q₁ 1 = φ q₂ 1 then Or.inr (hag 1 2 (by decide) h) else Or.inl h⟩
    · rcases List.mem_map.mp (hmap ▸ ht) with ⟨q, hq, rfl⟩
      have hz (k₁ k₂) (hk12 : k₁ ≠ k₂) (h01 : φ q k₁ = 0) : φ q k₂ ≠ 0 := fun h02 ↦ by
        have hpeq : q = Tp := (existsUnique_inter_of_ne (h𝒜_raw _ (Finset.mem_filter.mp
          (eTl.symm k₁).2).1) (h𝒜_raw _ (Finset.mem_filter.mp (eTl.symm k₂).2).1)
          (fun h ↦ hk12 (eTl.symm.injective (Subtype.ext h)))).unique
          ⟨(hφ_iff q (hqs_Qoff q hq) k₁ 0).mpr h01, (hφ_iff q (hqs_Qoff q hq) k₂ 0).mpr h02⟩
          ⟨(Finset.mem_filter.mp (eTl.symm k₁).2).2, (Finset.mem_filter.mp (eTl.symm k₂).2).2⟩
        have hq4 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hqs_Qoff q hq)).1).2
        rw [hpeq, hTp_mult] at hq4; omega
      simp only [validTri, tri, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
      exact ⟨⟨if h : φ q 0 = 0 then Or.inr (hz 0 1 (by decide) h) else Or.inl h,
        if h : φ q 0 = 0 then Or.inr (hz 0 2 (by decide) h) else Or.inl h⟩,
        if h : φ q 1 = 0 then Or.inr (hz 1 2 (by decide) h) else Or.inl h⟩
    · have hcnt (x : Fin 3) : countCoord (qs.map tri) k x + 1 = linePointCount 𝒜 (g k x) 4 := by
        rw [← hQoff_cnt (P k) (hP_P₀ k) (g k x) (hg_mem k x), countCoord, List.filter_map,
          List.length_map, ← List.toFinset_card_of_nodup (hqs_nodup.filter _)]
        congr 2; ext q; simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter,
          beq_iff_eq, Function.comp_apply]
        have htc : triCoord (tri q) k = φ q k := by fin_cases k <;> rfl
        rw [htc, ← hqs_toFinset, List.mem_toFinset]
        exact ⟨fun ⟨hq, hφx⟩ ↦ ⟨hq, (hφ_iff q (hqs_Qoff q hq) k x).mpr hφx⟩,
          fun ⟨hq, hqg⟩ ↦ ⟨hq, (hφ_iff q (hqs_Qoff q hq) k x).mp hqg⟩⟩
      have h0 := hr4_in (g k 0) (hg𝒜 k 0) (Finset.mem_filter.mp (eTl.symm k).2).2
      have hnot (x : Fin 3) (hx : x ≠ 0) : Tp ∉ g k x := fun hTp ↦ hx <| hg_inj k <|
        eq_of_mem_of_mem_of_ne (h𝒜_raw _ (hg𝒜 k x)) (h𝒜_raw _ (hg𝒜 k 0))
          (fun (h : P k = Tp) ↦ hTp_not_L₀ (h ▸ (Finset.mem_filter.mp (hP_P₀ k)).2))
          (hgP k x) hTp (hgP k 0) (Finset.mem_filter.mp (eTl.symm k).2).2
      have h1 := hr4_out (g k 1) (hg𝒜 k 1) (hnot 1 (by decide))
      have h2 := hr4_out (g k 2) (hg𝒜 k 2) (hnot 2 (by decide))
      have hc0 := hcnt 0; have hc1 := hcnt 1; have hc2 := hcnt 2; rw [hmap]; omega
  obtain ⟨a₁, a₂, a₃, ha1, ha2, ha3, hA, hB, hC⟩ := exists_fano_of_three_pairs hT_cfg
  have hmem (t) (ht : t ∈ qs.map tri) : ∃ q ∈ Qoff, tri q = t :=
    let ⟨q, hq, hEq⟩ := List.mem_map.mp ht; ⟨q, hqs_Qoff q hq, hEq⟩
  obtain ⟨q₁, hq1, hA'⟩ := hmem _ hA; obtain ⟨q₂, hq2, hB'⟩ := hmem _ hB
  obtain ⟨q₃, hq3, hC'⟩ := hmem _ hC; simp only [tri, Prod.mk.injEq] at hA' hB' hC'
  exact fano_lines_false h𝒜 h4 hL₀ hg𝒜 hgL₀ hg_disj ha1 ha2 ha3
    (fun k ↦ (Finset.mem_filter.mp (hP_P₀ k)).2) hgP
    (fun k ↦ (Finset.mem_filter.mp (eTl.symm k).2).2)
    ⟨hA'.1 ▸ hφ q₁ 0 hq1, hA'.2.1 ▸ hφ q₁ 1 hq1, hA'.2.2 ▸ hφ q₁ 2 hq1⟩
    ⟨hB'.1 ▸ hφ q₂ 0 hq2, hB'.2.1 ▸ hφ q₂ 1 hq2, hB'.2.2 ▸ hφ q₂ 2 hq2⟩
    ⟨hC'.1 ▸ hφ q₃ 0 hq3, hC'.2.1 ▸ hφ q₃ 1 hq3, hC'.2.2 ▸ hφ q₃ 2 hq3⟩

end Case13_15_1_10

end Papers.arxiv_2504_05872
