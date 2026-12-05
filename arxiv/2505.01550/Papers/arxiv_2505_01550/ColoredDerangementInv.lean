module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moussa Ahmia, José L. Ramírez, Diego
   Villamizar, "Inversions in Colored Permutations, Derangements, and Involutions",
   arXiv:2505.01550, https://arxiv.org/abs/2505.01550, DOI:
   https://doi.org/10.1016/j.aam.2025.102999. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01550.DerangementStats
public import Papers.arxiv_2505_01550.ColoredLehmer

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Total Inversions in Colored Derangements and Table 2 Witnesses

This module formalizes the second half of Section 4 of Ahmia, Ramírez, and Villamizar
(`arXiv:2505.01550`, lines 568–662): the stars-and-bars inclusion–exclusion formula for bounded
weak compositions (`card_boundedCompositions_eq_altSum`), the four-term explicit formula for the
total inversion count $t_n^{(c)}$ across all colored derangements $\mathcal{D}_n^{(c)}$
(`totalDerangementInv_eq`), the concrete example in $\mathcal{D}_6^{(3)}$ (`derangementEx63`), and
verified Table 2 values, all proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_01550

open Equiv (Perm)
open ColoredPerm

section BoundedCompositionsPIE

private def weakCompositions (r m : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.range (m + 1)).filter fun x ↦ ∑ i : Fin r, x i = m

private lemma mem_weakCompositions_iff {r m : ℕ} {x : Fin r → ℕ} :
    x ∈ weakCompositions r m ↔ ∑ i : Fin r, x i = m := by
  simp only [weakCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro h i
  have hle : x i ≤ ∑ j : Fin r, x j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma sum_range_choose_add (s k : ℕ) :
    ∑ a ∈ Finset.range (s + 1), (a + k).choose k = (s + k + 1).choose (k + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, show s + 1 + k = s + k + 1 by omega,
      add_comm ((s + k + 1).choose (k + 1)), ← Nat.choose_succ_succ]

private lemma card_weakCompositions {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    (weakCompositions r m).card = (m + r - 1).choose (r - 1) := by
  cases r with
  | zero => omega
  | succ r =>
    simp only [Nat.add_sub_cancel]
    induction r generalizing m with
    | zero =>
      have huniq : weakCompositions 1 m = {fun _ ↦ m} := by
        ext x; rw [mem_weakCompositions_iff, Finset.mem_singleton, Fin.sum_univ_one]
        exact ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by simp [h]⟩
      rw [huniq, Finset.card_singleton, Nat.choose_zero_right]
    | succ r ih =>
      have hmaps : ∀ x ∈ weakCompositions (r + 2) m, x 0 ∈ Finset.range (m + 1) := fun x hx ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          have h := mem_weakCompositions_iff.mp hx
          have hle : x 0 ≤ ∑ j : Fin (r + 2), x j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
          omega))
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib : ∀ a ∈ Finset.range (m + 1),
          ((weakCompositions (r + 2) m).filter fun x ↦ x 0 = a).card =
            ((m - a) + r).choose r := fun a ha ↦ by
        have ham : a ≤ m := Finset.mem_range_succ_iff.mp ha
        have hih := ih (m - a) (Nat.succ_pos r)
        rw [show m - a + (r + 1) - 1 = m - a + r by omega] at hih
        rw [← hih]
        refine Finset.card_bij (fun x _ ↦ Fin.tail x)
          (fun x hx ↦ by
            rcases Finset.mem_filter.mp hx with ⟨hxw, hx0⟩
            rw [mem_weakCompositions_iff] at hxw ⊢
            rw [Fin.sum_univ_succ, hx0] at hxw
            change ∑ i : Fin (r + 1), x i.succ = m - a; omega)
          (fun x₁ h1 x₂ h2 heq ↦ by
            have h01 := (Finset.mem_filter.mp h1).2; have h02 := (Finset.mem_filter.mp h2).2
            funext i; refine Fin.cases (by rw [h01, h02]) (fun j ↦ congrFun heq j) i)
          (fun y hy ↦ ⟨Fin.cons a y, Finset.mem_filter.mpr ⟨mem_weakCompositions_iff.mpr (by
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            have := mem_weakCompositions_iff.mp hy
            simp only [Fin.cons_succ]; omega), by simp⟩, by simp⟩)
      rw [Finset.sum_congr rfl hfib]
      have hrev : ∑ a ∈ Finset.range (m + 1), (m - a + r).choose r =
          ∑ b ∈ Finset.range (m + 1), (b + r).choose r :=
        Finset.sum_bij (fun a _ ↦ m - a)
          (fun a ha ↦ Finset.mem_range.mpr (by have := Finset.mem_range_succ_iff.mp ha; omega))
          (fun a₁ h1 a₂ h2 heq ↦ by
            have := Finset.mem_range_succ_iff.mp h1; have := Finset.mem_range_succ_iff.mp h2
            omega)
          (fun b hb ↦ ⟨m - b, Finset.mem_range.mpr (by
            have := Finset.mem_range_succ_iff.mp hb; omega), by
            have := Finset.mem_range_succ_iff.mp hb; omega⟩) fun _ _ ↦ rfl
      rw [hrev, sum_range_choose_add, show m + (r + 1 + 1) - 1 = m + r + 1 by omega]

/-- **Stars-and-bars inclusion–exclusion formula** for
$\mathcal{C}_{m, r, <c} = \mathrm{boundedCompositions}\ c\ r\ m$ (`1 ≤ r`). -/
theorem card_boundedCompositions_eq_altSum {c r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    ((boundedCompositions c r m).card : ℤ) =
      ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ c * j ≤ m),
        (-1 : ℤ) ^ j * (r.choose j : ℤ) * ((m - c * j + r - 1).choose (r - 1) : ℤ) := by
  let exceed (x : Fin r → ℕ) : Finset (Fin r) := Finset.univ.filter fun i ↦ c ≤ x i
  have hpie : ((boundedCompositions c r m).card : ℤ) =
      ∑ S : Finset (Fin r), (-1 : ℤ) ^ S.card *
        (((weakCompositions r m).filter fun x ↦ ∀ i ∈ S, c ≤ x i).card : ℤ) := by
    have hsub : boundedCompositions c r m =
        (weakCompositions r m).filter fun x ↦ exceed x = ∅ := by
      ext x; rw [mem_boundedCompositions_iff, Finset.mem_filter, mem_weakCompositions_iff,
        Finset.eq_empty_iff_forall_notMem]
      constructor
      · rintro ⟨hlt, hsum⟩
        exact ⟨hsum, fun i hi ↦ (not_le_of_gt (hlt i)) (Finset.mem_filter.mp hi).2⟩
      · rintro ⟨hsum, hemp⟩
        exact ⟨fun i ↦ lt_of_not_ge fun hge ↦
          hemp i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩), hsum⟩
    rw [hsub, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    simp only [Nat.cast_one]
    have hind : ∀ x ∈ weakCompositions r m,
        (if exceed x = ∅ then (1 : ℤ) else 0) =
          ∑ S : Finset (Fin r), if S ⊆ exceed x then (-1 : ℤ) ^ S.card else 0 := fun x _ ↦ by
      have hp : (∑ S ∈ (exceed x).powerset, ∏ _i ∈ S, (-1 : ℤ)) =
          ∏ _i ∈ exceed x, (1 + (-1 : ℤ)) := (Finset.prod_one_add _).symm
      simp_rw [Finset.prod_const] at hp
      have hpow : (∑ S ∈ (exceed x).powerset, (-1 : ℤ) ^ S.card) =
          if exceed x = ∅ then 1 else 0 := by
        by_cases hemp : exceed x = ∅
        · simp [hemp]
        · simp [hp, hemp, Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)]
      rw [← hpow, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext S; simp) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hind, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hmem : ∀ x : Fin r → ℕ, S ⊆ exceed x ↔ ∀ i ∈ S, c ≤ x i := fun x ↦ by
      simp [exceed, Finset.subset_iff]
    simp_rw [hmem]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hshift : ∀ S : Finset (Fin r),
      ((weakCompositions r m).filter fun x ↦ ∀ i ∈ S, c ≤ x i).card =
        if c * S.card ≤ m then (m - c * S.card + r - 1).choose (r - 1) else 0 := fun S ↦ by
    split_ifs with hle
    · rw [← card_weakCompositions hr (m - c * S.card)]
      refine Finset.card_bij (fun x _ i ↦ if i ∈ S then x i - c else x i)
        (fun x hx ↦ by
          rcases Finset.mem_filter.mp hx with ⟨hxw, hge⟩
          rw [mem_weakCompositions_iff] at hxw ⊢
          have hsc : c * S.card = ∑ i : Fin r, if i ∈ S then c else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, smul_eq_mul, mul_comm]
          have hadd : (∑ i : Fin r, if i ∈ S then x i - c else x i) + c * S.card =
              ∑ i : Fin r, x i := by
            rw [hsc, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs with hi
            · exact Nat.sub_add_cancel (hge i hi)
            · simp
          omega)
        (fun x₁ h1 x₂ h2 heq ↦ funext fun i ↦ by
          have h := congrFun heq i
          by_cases hi : i ∈ S
          · simp only [hi, ite_true] at h
            have g1 := (Finset.mem_filter.mp h1).2 i hi
            have g2 := (Finset.mem_filter.mp h2).2 i hi; omega
          · simpa [hi] using h)
        (fun y hy ↦ ⟨fun i ↦ if i ∈ S then y i + c else y i, Finset.mem_filter.mpr
          ⟨mem_weakCompositions_iff.mpr (by
            have hsum_y := mem_weakCompositions_iff.mp hy
            have hsc : c * S.card = ∑ i : Fin r, if i ∈ S then c else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, smul_eq_mul, mul_comm]
            have hsplit : (∑ i : Fin r, if i ∈ S then y i + c else y i) =
                (∑ i : Fin r, y i) + c * S.card := by
              rw [hsc, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
            omega), fun i hi ↦ by simp [hi]⟩,
          funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]⟩)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hxw hge
      have hsum_le : c * S.card ≤ ∑ i : Fin r, x i :=
        calc c * S.card = ∑ _i ∈ S, c := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ S, x i := Finset.sum_le_sum hge
          _ ≤ ∑ i : Fin r, x i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      rw [mem_weakCompositions_iff.mp hxw] at hsum_le; exact hle hsum_le
  rw [hpie, ← Finset.sum_fiberwise_of_maps_to
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (Finset.univ : Finset (Finset (Fin r))).filter (·.card = j) =
    Finset.powersetCard j Finset.univ from by ext S; simp]
  have hS : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin r)),
      (-1 : ℤ) ^ S.card * (((weakCompositions r m).filter fun x ↦ ∀ i ∈ S, c ≤ x i).card : ℤ) =
        if c * j ≤ m then (-1 : ℤ) ^ j * ((m - c * j + r - 1).choose (r - 1) : ℤ) else 0 := by
    intro S hS; rw [hshift S, (Finset.mem_powersetCard.mp hS).2]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hS, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> ring

end BoundedCompositionsPIE

section TotalDerangementInv

private lemma six_mul_sum_range_sq (m : ℕ) :
    6 * ∑ j ∈ Finset.range (m + 1), j ^ 2 = m * (m + 1) * (2 * m + 1) := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

private lemma card_fin_ne_zero {c : ℕ} (hc : 1 ≤ c) :
    (Finset.univ.filter fun a : Fin c ↦ a.val ≠ 0).card = c - 1 := by
  have h : (Finset.univ.filter fun a : Fin c ↦ a.val ≠ 0) = Finset.univ.erase ⟨0, hc⟩ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h heq ↦ h (congrArg Fin.val heq), fun h hval ↦ h (Fin.ext hval)⟩
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private lemma card_col_at_ne_zero {c r : ℕ} (hc : 1 ≤ c) (j : Fin r) :
    (Finset.univ.filter fun f : Fin r → Fin c ↦ (f j).val ≠ 0).card =
      (c - 1) * c ^ (r - 1) := by
  let e : (Fin r → Fin c) ≃ Fin c × ({i : Fin r // i ≠ j} → Fin c) :=
    { toFun := fun f ↦ (f j, fun i ↦ f i.1)
      invFun := fun p i ↦ if hi : i = j then p.1 else p.2 ⟨i, hi⟩
      left_inv := fun f ↦ funext fun i ↦ by dsimp only; split_ifs with hi <;> simp [hi]
      right_inv := fun ⟨a, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by simp [hi]) }
  have hbij : (Finset.univ.filter fun f : Fin r → Fin c ↦ (f j).val ≠ 0).card =
      ((Finset.univ.filter fun a : Fin c ↦ a.val ≠ 0) ×ˢ
        (Finset.univ : Finset ({i : Fin r // i ≠ j} → Fin c))).card :=
    Finset.card_bij (fun f _ ↦ e f)
      (fun f hf ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun p hp ↦ ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        simpa [e] using hp1⟩, e.apply_symm_apply p⟩)
  rw [hbij, Finset.card_product, card_fin_ne_zero hc, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_of_subtype (({j} : Finset (Fin r))ᶜ) (fun _ ↦ by simp),
    Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

private lemma sum_coloredPerm_pair_term (c m : ℕ) (hc : 1 ≤ c) :
    (2 : ℚ) * ∑ τ : ColoredPerm c m,
        ((c * (Finset.univ.filter fun p : Fin m × Fin m ↦
          p.1 < p.2 ∧ τ.perm p.1 < τ.perm p.2 ∧ (τ.col p.2).val ≠ 0).card : ℕ) : ℚ) =
      (c : ℚ) ^ m * (m.factorial : ℚ) * (c - 1 : ℚ) * (m.choose 2 : ℚ) := by
  have hsum_nat :
      (∑ τ : ColoredPerm c m, (Finset.univ.filter fun p : Fin m × Fin m ↦
        p.1 < p.2 ∧ τ.perm p.1 < τ.perm p.2 ∧ (τ.col p.2).val ≠ 0).card) =
      (∑ π : Perm (Fin m), (Finset.univ.filter fun p : Fin m × Fin m ↦
        p.1 < p.2 ∧ π p.1 < π p.2).card) * ((c - 1) * c ^ (m - 1)) := by
    rw [Fintype.sum_equiv (ColoredPerm.equivProd c m)
      (fun τ ↦ (Finset.univ.filter fun q : Fin m × Fin m ↦
        q.1 < q.2 ∧ τ.perm q.1 < τ.perm q.2 ∧ (τ.col q.2).val ≠ 0).card)
      (fun p ↦ (Finset.univ.filter fun q : Fin m × Fin m ↦
        q.1 < q.2 ∧ p.1 q.1 < p.1 q.2 ∧ (p.2 q.2).val ≠ 0).card)
      (fun _ ↦ by simp [equivProd_apply]),
      Fintype.sum_prod_type]
    have hinner : ∀ π : Perm (Fin m),
        (∑ f : Fin m → Fin c, (Finset.univ.filter fun q : Fin m × Fin m ↦
          q.1 < q.2 ∧ π q.1 < π q.2 ∧ (f q.2).val ≠ 0).card) =
          (Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 < q.2 ∧ π q.1 < π q.2).card *
            ((c - 1) * c ^ (m - 1)) := fun π ↦ by
      let P := Finset.univ.filter fun q : Fin m × Fin m ↦ q.1 < q.2 ∧ π q.1 < π q.2
      have hcard : ∀ f : Fin m → Fin c,
          (Finset.univ.filter fun q : Fin m × Fin m ↦
            q.1 < q.2 ∧ π q.1 < π q.2 ∧ (f q.2).val ≠ 0).card =
            ∑ q ∈ P, if (f q.2).val ≠ 0 then 1 else 0 := fun f ↦ by
        rw [← Finset.card_filter]; congr 1; ext q; simp [P, and_assoc]
      simp_rw [hcard]; rw [Finset.sum_comm]
      have hq : ∀ q ∈ P, (∑ f : Fin m → Fin c, if (f q.2).val ≠ 0 then 1 else 0) =
          (c - 1) * c ^ (m - 1) := fun q _ ↦ by
        rw [← Finset.card_filter, card_col_at_ne_zero hc q.2]
      rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl fun π _ ↦ hinner π, ← Finset.sum_mul]
  have hasc : 2 * ∑ π : Perm (Fin m),
      (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 ∧ π p.1 < π p.2).card =
      m.factorial * m.choose 2 := by
    have hbij : (∑ π : Perm (Fin m), (Finset.univ.filter fun p : Fin m × Fin m ↦
        p.1 < p.2 ∧ π p.1 < π p.2).card) = ∑ π : Perm (Fin m), invCount π := by
      rw [← Fintype.sum_bijective (Fin.revPerm * ·) (Equiv.mulLeft Fin.revPerm).bijective
        (fun π ↦ invCount (Fin.revPerm * π)) (fun π ↦ invCount π) fun _ ↦ rfl]
      exact Finset.sum_congr rfl fun π _ ↦ by
        simp only [invCount_def, Equiv.Perm.coe_mul, Function.comp_apply,
          Fin.revPerm_apply, Fin.rev_lt_rev]
    rw [hbij, two_mul_sum_invCount_perm]
  have hmul : 2 * ∑ τ : ColoredPerm c m,
      c * (Finset.univ.filter fun p : Fin m × Fin m ↦
        p.1 < p.2 ∧ τ.perm p.1 < τ.perm p.2 ∧ (τ.col p.2).val ≠ 0).card =
      c ^ m * m.factorial * (c - 1) * m.choose 2 := by
    rw [← Finset.mul_sum, hsum_nat]
    cases m with
    | zero => simp
    | succ m =>
      rw [show 2 * (c * ((∑ π : Perm (Fin (m + 1)), (Finset.univ.filter fun p : Fin (m + 1) ×
            Fin (m + 1) ↦ p.1 < p.2 ∧ π p.1 < π p.2).card) * ((c - 1) * c ^ (m + 1 - 1)))) =
          (c * c ^ m) * (c - 1) * (2 * ∑ π : Perm (Fin (m + 1)),
            (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
              p.1 < p.2 ∧ π p.1 < π p.2).card) by simp only [Nat.add_sub_cancel]; ring,
        hasc, ← pow_succ']
      ring
  have hq : ((2 * ∑ τ : ColoredPerm c m, c * (Finset.univ.filter fun p : Fin m × Fin m ↦
      p.1 < p.2 ∧ τ.perm p.1 < τ.perm p.2 ∧ (τ.col p.2).val ≠ 0).card : ℕ) : ℚ) =
      ((c ^ m * m.factorial * (c - 1) * m.choose 2 : ℕ) : ℚ) := by exact_mod_cast hmul
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hq
  push_cast [Nat.cast_sub hc] at hq
  simpa only [Nat.cast_mul] using hq

private def coloredFixedOnProdEquiv {c n : ℕ} (hc : 1 ≤ c) (S : Finset (Fin n)) :
    {σ : ColoredPerm c n // σ ∈ coloredFixedOn c n S} ≃
      {π : Perm (Fin n) // π ∈ permFixedOn n S} × (Fin (n - S.card) → Fin c) where
  toFun σ := (⟨σ.1.perm, (mem_permFixedOn_iff n S σ.1.perm).mpr fun i hi ↦
      ((mem_coloredFixedOn_iff c n S σ.1).mp σ.2 i hi).1⟩,
      fun x ↦ σ.1.col (complOrderIso S x).1)
  invFun p := ⟨⟨p.1.1, fun i ↦ if hi : i ∈ S then ⟨0, hc⟩
      else p.2 ((complOrderIso S).symm ⟨i, Finset.mem_compl.mpr hi⟩)⟩,
      (mem_coloredFixedOn_iff c n S _).mpr fun i hi ↦
        ⟨(mem_permFixedOn_iff n S p.1.1).mp p.1.2 i hi, by simp [hi]⟩⟩
  left_inv σ := Subtype.ext (ColoredPerm.ext rfl (funext fun i ↦ by
    dsimp only; split_ifs with hi
    · exact Fin.ext (((mem_coloredFixedOn_iff c n S σ.1).mp σ.2 i hi).2).symm
    · simp))
  right_inv p := Prod.ext (Subtype.ext rfl) (funext fun x ↦ by
    have hx : (complOrderIso S x).1 ∉ S := Finset.mem_compl.mp (complOrderIso S x).2
    dsimp only; simp [hx])

private lemma sum_coloredFixedOn_invCount {c n : ℕ} (hc : 1 ≤ c) (S : Finset (Fin n)) :
    (∑ σ ∈ coloredFixedOn c n S, invCount σ.perm) =
      c ^ (n - S.card) * ∑ π ∈ permFixedOn n S, invCount π := by
  rw [← Finset.sum_coe_sort (coloredFixedOn c n S),
    Fintype.sum_equiv (coloredFixedOnProdEquiv hc S) (fun σ ↦ invCount σ.1.perm)
      (fun p ↦ invCount p.1.1) fun _ ↦ rfl,
    Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul],
    ← Finset.mul_sum, Finset.sum_coe_sort (permFixedOn n S)]

private lemma sum_coloredFixedOn_colorSum {c n : ℕ} (hc : 1 ≤ c) (S : Finset (Fin n)) :
    (∑ σ ∈ coloredFixedOn c n S, σ.colorSum) =
      (n - S.card).factorial *
        ∑ i ∈ Finset.range ((n - S.card) * (c - 1) + 1),
          i * (boundedCompositions c (n - S.card) i).card := by
  have hcol_eq : ∀ τ : ColoredPerm c (n - S.card),
      ((coloredFixedOnEquiv c n hc S).symm τ).1.colorSum = τ.colorSum := fun τ ↦ by
    rw [colorSum_def, colorSum_def, ← Finset.sum_add_sum_compl S]
    have hS0 : ∑ i ∈ S, (((coloredFixedOnEquiv c n hc S).symm τ).1.col i).val = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        ((mem_coloredFixedOn_iff c n S _).mp ((coloredFixedOnEquiv c n hc S).symm τ).2 i hi).2
    rw [hS0, zero_add]
    refine Finset.sum_bij (fun i hi ↦ (complOrderIso S).symm ⟨i, hi⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ by simpa using congrArg (fun a ↦ (complOrderIso S a).1) heq)
      (fun x _ ↦ ⟨(complOrderIso S x).1, (complOrderIso S x).2, by simp⟩)
      (fun i hi ↦ by
        have h1 : i = (complOrderIso S ((complOrderIso S).symm ⟨i, hi⟩)).1 :=
          (congrArg Subtype.val ((complOrderIso S).apply_symm_apply ⟨i, hi⟩)).symm
        conv_lhs => rw [h1, coloredFixedOnEquiv_symm_col_compl])
  rw [← Finset.sum_coe_sort (coloredFixedOn c n S),
    ← Fintype.sum_equiv (coloredFixedOnEquiv c n hc S).symm (fun τ ↦ τ.colorSum) _
      (fun τ ↦ (hcol_eq τ).symm)]
  let m := n - S.card
  rw [Fintype.sum_equiv (ColoredPerm.equivProd c m) (fun τ ↦ τ.colorSum)
      (fun p ↦ ∑ j : Fin m, (p.2 j).val) (fun _ ↦ by simp [colorSum_def, equivProd_apply]),
    Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  congr 1
  have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin m → Fin c)),
      (∑ j : Fin m, (f j).val) ∈ Finset.range (m * (c - 1) + 1) := fun f _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      have h := ColoredPerm.colorSum_le (⟨1, f⟩ : ColoredPerm c m)
      rw [colorSum_def, mul_comm] at h; exact h))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfib : (∑ f ∈ Finset.univ.filter fun f : Fin m → Fin c ↦ (∑ j : Fin m, (f j).val) = i,
      ∑ j : Fin m, (f j).val) =
      (Finset.univ.filter fun f : Fin m → Fin c ↦ (∑ j : Fin m, (f j).val) = i).card * i := by
    rw [Finset.sum_congr rfl fun _ hf ↦ (Finset.mem_filter.mp hf).2, Finset.sum_const,
      smul_eq_mul]
  rw [hfib, mul_comm]
  congr 1
  refine Finset.card_bij (fun f _ j ↦ (f j).val)
    (fun f hf ↦ (mem_boundedCompositions_iff c m i _).mpr
      ⟨fun j ↦ (f j).isLt, (Finset.mem_filter.mp hf).2⟩)
    (fun _ _ _ _ heq ↦ funext fun j ↦ Fin.ext (congrFun heq j))
    (fun x hx ↦ ⟨fun j ↦ ⟨x j, ((mem_boundedCompositions_iff c m i x).mp hx).1 j⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_boundedCompositions_iff c m i x).mp hx).2⟩,
      funext fun _ ↦ rfl⟩)

private lemma sum_coloredFixedOn_pair_split {c n : ℕ} (hc : 1 ≤ c) (S : Finset (Fin n)) :
    (∑ σ ∈ coloredFixedOn c n S,
        c * (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card) =
      (∑ τ : ColoredPerm c (n - S.card),
        c * (Finset.univ.filter fun p : Fin (n - S.card) × Fin (n - S.card) ↦
          p.1 < p.2 ∧ τ.perm p.1 < τ.perm p.2 ∧ (τ.col p.2).val ≠ 0).card) +
      (c - 1) * c ^ (n - S.card) * (n - S.card - 1).factorial *
        ∑ x ∈ S, (Sᶜ.filter (x < ·)).card ^ 2 := by
  have hper_σ : ∀ σ : {σ : ColoredPerm c n // σ ∈ coloredFixedOn c n S},
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ σ.1.perm p.1 < σ.1.perm p.2 ∧ (σ.1.col p.2).val ≠ 0).card =
      (Finset.univ.filter fun p : Fin (n - S.card) × Fin (n - S.card) ↦
        p.1 < p.2 ∧ (coloredFixedOnEquiv c n hc S σ).perm p.1 <
          (coloredFixedOnEquiv c n hc S σ).perm p.2 ∧
          ((coloredFixedOnEquiv c n hc S σ).col p.2).val ≠ 0).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 ∈ S ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ p.1 < σ.1.perm p.2 ∧ (σ.1.col p.2).val ≠ 0).card := by
    rintro ⟨σ, hσ⟩
    let P1 := Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 ∉ S ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0
    let P2 := Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 ∈ S ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0
    have hunion : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0) = P1 ∪ P2 := by
      ext ⟨i, j⟩
      simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hij, hp, hc2⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hj : j ∉ S := fun hjS ↦ hc2 ((mem_coloredFixedOn_iff c n S σ).mp hσ j hjS).2
        by_cases hi : i ∈ S
        · rw [((mem_coloredFixedOn_iff c n S σ).mp hσ i hi).1] at hp
          exact Or.inr ⟨hi, hj, hij, hp, hc2⟩
        · exact Or.inl ⟨hi, hj, hij, hp, hc2⟩
      · rcases h with ⟨_, _, hij, hp, hc2⟩ | ⟨hi, _, hij, hp, hc2⟩
        · exact ⟨hij, hp, hc2⟩
        · rw [((mem_coloredFixedOn_iff c n S σ).mp hσ i hi).1]; exact ⟨hij, hp, hc2⟩
    have hdisj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hP1 : P1.card = (Finset.univ.filter fun p : Fin (n - S.card) × Fin (n - S.card) ↦
        p.1 < p.2 ∧ (coloredFixedOnEquiv c n hc S ⟨σ, hσ⟩).perm p.1 <
          (coloredFixedOnEquiv c n hc S ⟨σ, hσ⟩).perm p.2 ∧
          ((coloredFixedOnEquiv c n hc S ⟨σ, hσ⟩).col p.2).val ≠ 0).card := by
      let τ := coloredFixedOnEquiv c n hc S ⟨σ, hσ⟩
      have hσ_eq : σ = ((coloredFixedOnEquiv c n hc S).symm τ).1 :=
        (congrArg Subtype.val ((coloredFixedOnEquiv c n hc S).symm_apply_apply ⟨σ, hσ⟩)).symm
      symm
      refine Finset.card_bij (fun q _ ↦ ((complOrderIso S q.1).1, (complOrderIso S q.2).1))
        (fun q hq ↦ by
          rcases Finset.mem_filter.mp hq with ⟨-, hab, hτp, hτc⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_compl.mp (complOrderIso S q.1).2,
            Finset.mem_compl.mp (complOrderIso S q.2).2,
            (complOrderIso_apply_lt_iff S q.1 q.2).mpr hab, ?_, ?_⟩
          · rw [hσ_eq, coloredFixedOnEquiv_symm_perm_compl, coloredFixedOnEquiv_symm_perm_compl]
            exact (complOrderIso_apply_lt_iff S _ _).mpr hτp
          · rw [hσ_eq, coloredFixedOnEquiv_symm_col_compl]; exact hτc)
        (fun _ _ _ _ heq ↦ Prod.ext
          ((complOrderIso S).injective (Subtype.ext (congrArg Prod.fst heq)))
          ((complOrderIso S).injective (Subtype.ext (congrArg Prod.snd heq))))
        (fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨-, hi, hj, hij, hp, hc2⟩
          let a := (complOrderIso S).symm ⟨p.1, Finset.mem_compl.mpr hi⟩
          let b := (complOrderIso S).symm ⟨p.2, Finset.mem_compl.mpr hj⟩
          have ha : (complOrderIso S a).1 = p.1 :=
            congrArg Subtype.val ((complOrderIso S).apply_symm_apply _)
          have hb : (complOrderIso S b).1 = p.2 :=
            congrArg Subtype.val ((complOrderIso S).apply_symm_apply _)
          refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (complOrderIso_apply_lt_iff S a b).mp (by rwa [ha, hb]),
            (complOrderIso_apply_lt_iff S _ _).mp (by
              rw [← coloredFixedOnEquiv_symm_perm_compl hc S τ a,
                ← coloredFixedOnEquiv_symm_perm_compl hc S τ b, ← hσ_eq, ha, hb]; exact hp),
            by rw [← coloredFixedOnEquiv_symm_col_compl hc S τ b, ← hσ_eq, hb]; exact hc2⟩,
            Prod.ext ha hb⟩)
    rw [hunion, Finset.card_union_of_disjoint hdisj, hP1]
  have hsum_split : (∑ σ ∈ coloredFixedOn c n S,
      c * (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card) =
      (∑ τ : ColoredPerm c (n - S.card),
        c * (Finset.univ.filter fun p : Fin (n - S.card) × Fin (n - S.card) ↦
          p.1 < p.2 ∧ τ.perm p.1 < τ.perm p.2 ∧ (τ.col p.2).val ≠ 0).card) +
      ∑ σ ∈ coloredFixedOn c n S,
        c * (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 ∈ S ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card := by
    rw [← Finset.sum_coe_sort (coloredFixedOn c n S),
      ← Finset.sum_coe_sort (coloredFixedOn c n S) (fun σ ↦ c * (Finset.univ.filter fun p :
        Fin n × Fin n ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ p.1 < p.2 ∧ p.1 < σ.perm p.2 ∧
          (σ.col p.2).val ≠ 0).card),
      ← Fintype.sum_equiv (coloredFixedOnEquiv c n hc S) _ (fun τ ↦ c * (Finset.univ.filter
        fun p : Fin (n - S.card) × Fin (n - S.card) ↦
          p.1 < p.2 ∧ τ.perm p.1 < τ.perm p.2 ∧ (τ.col p.2).val ≠ 0).card) fun _ ↦ rfl,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [hper_σ σ, mul_add]
  rw [hsum_split]; congr 1
  rw [← Finset.mul_sum, ← Finset.sum_coe_sort (coloredFixedOn c n S),
    Fintype.sum_equiv (coloredFixedOnProdEquiv hc S)
      (fun σ ↦ (Finset.univ.filter fun q : Fin n × Fin n ↦
        q.1 ∈ S ∧ q.2 ∉ S ∧ q.1 < q.2 ∧ q.1 < σ.1.perm q.2 ∧ (σ.1.col q.2).val ≠ 0).card)
      (fun p ↦ (Finset.univ.filter fun q : Fin n × Fin n ↦
        q.1 ∈ S ∧ q.2 ∉ S ∧ q.1 < q.2 ∧ q.1 < p.1.1 q.2 ∧
          (((coloredFixedOnProdEquiv hc S).symm p).1.col q.2).val ≠ 0).card)
      (fun σ ↦ by
        simp only [(coloredFixedOnProdEquiv hc S).symm_apply_apply]; rfl),
    Fintype.sum_prod_type]
  have hinner : ∀ π : {π : Perm (Fin n) // π ∈ permFixedOn n S},
      (∑ f : Fin (n - S.card) → Fin c, (Finset.univ.filter fun q : Fin n × Fin n ↦
        q.1 ∈ S ∧ q.2 ∉ S ∧ q.1 < q.2 ∧ q.1 < π.1 q.2 ∧
          (((coloredFixedOnProdEquiv hc S).symm (π, f)).1.col q.2).val ≠ 0).card) =
        (Finset.univ.filter fun q : Fin n × Fin n ↦
          q.1 ∈ S ∧ q.2 ∉ S ∧ q.1 < q.2 ∧ q.1 < π.1 q.2).card *
            ((c - 1) * c ^ (n - S.card - 1)) := fun π ↦ by
    let P := Finset.univ.filter fun q : Fin n × Fin n ↦
      q.1 ∈ S ∧ q.2 ∉ S ∧ q.1 < q.2 ∧ q.1 < π.1 q.2
    have hcard : ∀ f : Fin (n - S.card) → Fin c,
        (Finset.univ.filter fun q : Fin n × Fin n ↦
          q.1 ∈ S ∧ q.2 ∉ S ∧ q.1 < q.2 ∧ q.1 < π.1 q.2 ∧
            (((coloredFixedOnProdEquiv hc S).symm (π, f)).1.col q.2).val ≠ 0).card =
          ∑ q ∈ P, if (((coloredFixedOnProdEquiv hc S).symm (π, f)).1.col q.2).val ≠ 0
            then 1 else 0 := fun f ↦ by
      rw [← Finset.card_filter]; congr 1; ext q; simp [P, and_assoc]
    simp_rw [hcard]; rw [Finset.sum_comm]
    have hq : ∀ q ∈ P, (∑ f : Fin (n - S.card) → Fin c,
        if (((coloredFixedOnProdEquiv hc S).symm (π, f)).1.col q.2).val ≠ 0 then 1 else 0) =
        (c - 1) * c ^ (n - S.card - 1) := fun q hqP ↦ by
      have hq2 : q.2 ∉ S := (Finset.mem_filter.mp hqP).2.2.1
      let j := (complOrderIso S).symm ⟨q.2, Finset.mem_compl.mpr hq2⟩
      have hcol : ∀ f : Fin (n - S.card) → Fin c,
          ((coloredFixedOnProdEquiv hc S).symm (π, f)).1.col q.2 = f j := fun f ↦ by
        change (if hi : q.2 ∈ S then ⟨0, hc⟩
          else f ((complOrderIso S).symm ⟨q.2, Finset.mem_compl.mpr hi⟩)) = f j
        simp [hq2, j]
      simp_rw [hcol, ← Finset.card_filter, card_col_at_ne_zero hc j]
    rw [Finset.sum_congr rfl hq, Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl fun π _ ↦ hinner π, ← Finset.sum_mul,
    Finset.sum_coe_sort (permFixedOn n S) (fun π ↦ (Finset.univ.filter fun q : Fin n × Fin n ↦
      q.1 ∈ S ∧ q.2 ∉ S ∧ q.1 < q.2 ∧ q.1 < π q.2).card),
    sum_permFixedOn_pair_rel S (· < ·) (· < ·),
    Finset.sum_congr rfl fun _ _ ↦ (sq _).symm]
  cases hm : n - S.card with
  | zero =>
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by
      have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
      rw [Fintype.card_fin]; omega)
    subst hS_univ; simp
  | succ m =>
    have hpow : c * c ^ m = c ^ (m + 1) := (pow_succ' c m).symm
    simp only [Nat.add_sub_cancel]
    calc c * (m.factorial * (∑ x ∈ S, (Sᶜ.filter (x < ·)).card ^ 2) * ((c - 1) * c ^ m))
        = (c - 1) * (c * c ^ m) * m.factorial * ∑ x ∈ S, (Sᶜ.filter (x < ·)).card ^ 2 := by ring
      _ = (c - 1) * c ^ (m + 1) * m.factorial * ∑ x ∈ S, (Sᶜ.filter (x < ·)).card ^ 2 := by
          rw [hpow]

/-- **Main Theorem (Section 4, line 568)**: explicit four-term formula for the total number of
colored inversions $t_n^{(c)}$ in all colored derangements of size `n` with `c` colors (`1 ≤ c`).
-/
theorem totalDerangementInv_eq (c n : ℕ) (hc : 1 ≤ c) :
    (totalDerangementInv c n : ℚ) =
      (n.factorial : ℚ) / 12 *
        ∑ k ∈ Finset.range n,
          (-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) * ((n - k - 1 : ℚ) * (3 * n + k : ℚ)) /
            (k.factorial : ℚ) +
      (n.factorial : ℚ) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k / (k.factorial : ℚ) *
            ∑ i ∈ Finset.range ((n - k) * (c - 1) + 1),
              (i : ℚ) *
                ∑ j ∈ (Finset.range (n - k + 1)).filter (fun j ↦ c * j ≤ i),
                  (-1 : ℚ) ^ j * ((n - k).choose j : ℚ) *
                    ((i - c * j + (n - k) - 1).choose (n - k - 1) : ℚ) +
      ((n.factorial : ℚ) * (c - 1 : ℚ)) / 2 *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) / (k.factorial : ℚ) * ((n - k).choose 2 : ℚ) +
      ((n.factorial : ℚ) * (c - 1 : ℚ)) / 6 *
        ∑ k ∈ Finset.Ico 1 n,
          (-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) * (2 * (n - k : ℚ) + 1) /
            ((k - 1).factorial : ℚ) := by
  have hdecomp : (totalDerangementInv c n : ℚ) =
      (∑ σ ∈ coloredDerangements c n, (invCount σ.perm : ℚ)) +
      (∑ σ ∈ coloredDerangements c n, (σ.colorSum : ℚ)) +
      (∑ σ ∈ coloredDerangements c n,
        ((c * (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card : ℕ) : ℚ)) := by
    rw [totalDerangementInv_def, Nat.cast_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [coloredInv_def]; push_cast; ring
  have hA : (∑ σ ∈ coloredDerangements c n, (invCount σ.perm : ℚ)) =
      (n.factorial : ℚ) / 12 *
        ∑ k ∈ Finset.range n,
          (-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) * ((n - k - 1 : ℚ) * (3 * n + k : ℚ)) /
            (k.factorial : ℚ) := by
    rw [sum_coloredDerangements_pie_powersetCard (R := ℚ) c n (fun σ ↦ (invCount σ.perm : ℚ)),
      Finset.sum_range_succ]
    have hS : ∀ k : ℕ, ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (∑ σ ∈ coloredFixedOn c n S, (invCount σ.perm : ℚ)) =
          (c : ℚ) ^ (n - k) * ∑ π ∈ permFixedOn n S, (invCount π : ℚ) := fun k S hS ↦ by
      have hnat := sum_coloredFixedOn_invCount hc S
      rw [(Finset.mem_powersetCard.mp hS).2] at hnat
      exact_mod_cast hnat
    have hlast : (-1 : ℚ) ^ n *
        ∑ S ∈ Finset.powersetCard n (Finset.univ : Finset (Fin n)),
          ∑ σ ∈ coloredFixedOn c n S, (invCount σ.perm : ℚ) = 0 := by
      have huniv : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
        ext S; rw [Finset.mem_powersetCard, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ Finset.eq_univ_of_card S (by simpa using h),
          fun h ↦ ⟨fun _ _ ↦ Finset.mem_univ _, h ▸ Finset.card_fin n⟩⟩
      have hperm1 : permFixedOn n Finset.univ = {1} := by
        ext π; rw [mem_permFixedOn_iff, Finset.mem_singleton, Equiv.Perm.ext_iff]; simp
      rw [Finset.sum_congr rfl (hS n), huniv, Finset.sum_singleton, hperm1, Finset.sum_singleton,
        invCount_perm_one, Nat.cast_zero, mul_zero, mul_zero]
    rw [hlast, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.sum_congr rfl (hS k), ← Finset.mul_sum,
      sum_invCount_permFixedOn_rat (Finset.mem_range.mp hk)]
    ring
  have hB : (∑ σ ∈ coloredDerangements c n, (σ.colorSum : ℚ)) =
      (n.factorial : ℚ) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k / (k.factorial : ℚ) *
            ∑ i ∈ Finset.range ((n - k) * (c - 1) + 1),
              (i : ℚ) *
                ∑ j ∈ (Finset.range (n - k + 1)).filter (fun j ↦ c * j ≤ i),
                  (-1 : ℚ) ^ j * ((n - k).choose j : ℚ) *
                    ((i - c * j + (n - k) - 1).choose (n - k - 1) : ℚ) := by
    rw [sum_coloredDerangements_pie_powersetCard (R := ℚ) c n (fun σ ↦ (σ.colorSum : ℚ)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hS : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (∑ σ ∈ coloredFixedOn c n S, (σ.colorSum : ℚ)) =
          ((n - k).factorial : ℚ) *
            ∑ i ∈ Finset.range ((n - k) * (c - 1) + 1),
              (i : ℚ) * ((boundedCompositions c (n - k) i).card : ℚ) := fun S hS ↦ by
      have hnat := sum_coloredFixedOn_colorSum hc S
      rw [(Finset.mem_powersetCard.mp hS).2] at hnat
      exact_mod_cast hnat
    rw [Finset.sum_congr rfl hS, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hchoose : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hinner :
        (∑ i ∈ Finset.range ((n - k) * (c - 1) + 1),
          (i : ℚ) * ((boundedCompositions c (n - k) i).card : ℚ)) =
        ∑ i ∈ Finset.range ((n - k) * (c - 1) + 1),
          (i : ℚ) *
            ∑ j ∈ (Finset.range (n - k + 1)).filter (fun j ↦ c * j ≤ i),
              (-1 : ℚ) ^ j * ((n - k).choose j : ℚ) *
                ((i - c * j + (n - k) - 1).choose (n - k - 1) : ℚ) := by
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · simp
      · refine Finset.sum_congr rfl fun i _ ↦ congrArg ((i : ℚ) * ·) ?_
        have hint := card_boundedCompositions_eq_altSum (c := c) (by omega : 1 ≤ n - k) i
        have hq : (((boundedCompositions c (n - k) i).card : ℤ) : ℚ) =
            ((∑ j ∈ (Finset.range (n - k + 1)).filter (fun j ↦ c * j ≤ i),
              (-1 : ℤ) ^ j * ((n - k).choose j : ℤ) *
                ((i - c * j + (n - k) - 1).choose (n - k - 1) : ℤ)) : ℚ) := by
          exact_mod_cast hint
        simpa using hq
    rw [hinner]; field_simp [hk0]; rw [← hchoose]; ring
  have hC : (∑ σ ∈ coloredDerangements c n,
        ((c * (Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card : ℕ) : ℚ)) =
      ((n.factorial : ℚ) * (c - 1 : ℚ)) / 2 *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) / (k.factorial : ℚ) * ((n - k).choose 2 : ℚ) +
      ((n.factorial : ℚ) * (c - 1 : ℚ)) / 6 *
        ∑ k ∈ Finset.Ico 1 n,
          (-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) * (2 * (n - k : ℚ) + 1) /
            ((k - 1).factorial : ℚ) := by
    rw [sum_coloredDerangements_pie_powersetCard (R := ℚ) c n (fun σ ↦
      ((c * (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card : ℕ) : ℚ))]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k *
          ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            ∑ σ ∈ coloredFixedOn c n S,
              ((c * (Finset.univ.filter fun p : Fin n × Fin n ↦
                p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card : ℕ) : ℚ) =
        ((n.factorial : ℚ) * (c - 1 : ℚ)) / 2 *
          ((-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) / (k.factorial : ℚ) * ((n - k).choose 2 : ℚ)) +
        (-1 : ℚ) ^ k * (c - 1 : ℚ) * (c : ℚ) ^ (n - k) * ((n - k - 1).factorial : ℚ) *
          ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            ∑ x ∈ S, ((Sᶜ.filter (x < ·)).card : ℚ) ^ 2 := fun k hk ↦ by
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      have hS : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          (∑ σ ∈ coloredFixedOn c n S,
            ((c * (Finset.univ.filter fun p : Fin n × Fin n ↦
              p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card : ℕ) : ℚ)) =
          (c : ℚ) ^ (n - k) * ((n - k).factorial : ℚ) * (c - 1 : ℚ) * ((n - k).choose 2 : ℚ) / 2 +
          (c - 1 : ℚ) * (c : ℚ) ^ (n - k) * ((n - k - 1).factorial : ℚ) *
            ∑ x ∈ S, ((Sᶜ.filter (x < ·)).card : ℚ) ^ 2 := fun S hS ↦ by
        have hnat := sum_coloredFixedOn_pair_split hc S
        rw [(Finset.mem_powersetCard.mp hS).2] at hnat
        have hq : (∑ σ ∈ coloredFixedOn c n S,
              ((c * (Finset.univ.filter fun p : Fin n × Fin n ↦
                p.1 < p.2 ∧ σ.perm p.1 < σ.perm p.2 ∧ (σ.col p.2).val ≠ 0).card : ℕ) : ℚ)) =
            (∑ τ : ColoredPerm c (n - k),
              ((c * (Finset.univ.filter fun p : Fin (n - k) × Fin (n - k) ↦
                p.1 < p.2 ∧ τ.perm p.1 < τ.perm p.2 ∧ (τ.col p.2).val ≠ 0).card : ℕ) : ℚ)) +
            (c - 1 : ℚ) * (c : ℚ) ^ (n - k) * ((n - k - 1).factorial : ℚ) *
              ∑ x ∈ S, ((Sᶜ.filter (x < ·)).card : ℚ) ^ 2 := by
          have hc' := congrArg (Nat.cast (R := ℚ)) hnat
          push_cast [Nat.cast_sub hc] at hc'
          simpa only [Nat.cast_mul] using hc'
        have h1 := sum_coloredPerm_pair_term c (n - k) hc
        rw [hq]; linarith
      rw [Finset.sum_congr rfl hS, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, mul_add]
      have hchoose : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      congr 1
      · field_simp [hk0]; rw [← hchoose]; ring
      · ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have hC2_term : ∀ k ∈ Finset.Ico 1 n,
        (-1 : ℚ) ^ k * (c - 1 : ℚ) * (c : ℚ) ^ (n - k) * ((n - k - 1).factorial : ℚ) *
          (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            ∑ x ∈ S, ((Sᶜ.filter (x < ·)).card : ℚ) ^ 2) =
        ((n.factorial : ℚ) * (c - 1 : ℚ)) / 6 *
          ((-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) * (2 * (n - k : ℚ) + 1) /
            ((k - 1).factorial : ℚ)) := fun k hk ↦ by
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
      have hrew : (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            ∑ x ∈ S, ((Sᶜ.filter (x < ·)).card : ℚ) ^ 2) =
          ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            ∑ p ∈ S, (((n - k - (Finset.univ.filter fun q : Fin n ↦ q < p ∧ q ∉ S).card : ℕ) :
              ℚ) ^ 2) :=
        Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun p hp ↦ by
          rw [card_compl_gt_eq S hp, (Finset.mem_powersetCard.mp hS).2]
      rw [hrew, sum_powersetCard_sum_mem hk1 hkn.le (fun j ↦ (((n - k - j : ℕ) : ℚ) ^ 2))]
      have hrev : (∑ j ∈ Finset.range (n - k + 1), (((n - k - j : ℕ) : ℚ) ^ 2)) =
          ∑ j ∈ Finset.range (n - k + 1), (j : ℚ) ^ 2 :=
        Finset.sum_bij (fun j _ ↦ n - k - j)
          (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range_succ_iff.mp hj; omega))
          (fun j₁ h1 j₂ h2 h ↦ by
            have := Finset.mem_range_succ_iff.mp h1; have := Finset.mem_range_succ_iff.mp h2
            omega)
          (fun j hj ↦ ⟨n - k - j, Finset.mem_range.mpr (by
            have := Finset.mem_range_succ_iff.mp hj; omega), by
            have := Finset.mem_range_succ_iff.mp hj; omega⟩) fun _ _ ↦ rfl
      have hsq : (6 : ℚ) * ∑ j ∈ Finset.range (n - k + 1), (j : ℚ) ^ 2 =
          (n - k : ℚ) * (n - k + 1 : ℚ) * (2 * (n - k : ℚ) + 1) := by
        have hnat : ((6 * ∑ j ∈ Finset.range (n - k + 1), j ^ 2 : ℕ) : ℚ) =
            (((n - k) * ((n - k) + 1) * (2 * (n - k) + 1) : ℕ) : ℚ) := by
          exact_mod_cast six_mul_sum_range_sq (n - k)
        push_cast [Nat.cast_sub hkn.le] at hnat; exact hnat
      have hfact_nk : ((n - k - 1).factorial : ℚ) * (n - k : ℚ) * (n - k + 1 : ℚ) =
          ((n - (k - 1)).factorial : ℚ) := by
        have hnat : (n - k - 1).factorial * (n - k) * (n - k + 1) = (n - (k - 1)).factorial := by
          cases hm : n - k with
          | zero => omega
          | succ m => rw [show n - (k - 1) = m + 2 by omega]; simp [Nat.factorial_succ]; ring
        have hq : ((n - k - 1).factorial : ℚ) * ((n - k : ℕ) : ℚ) * ((n - k + 1 : ℕ) : ℚ) =
            ((n - (k - 1)).factorial : ℚ) := by exact_mod_cast hnat
        rwa [Nat.cast_add, Nat.cast_sub hkn.le, Nat.cast_one] at hq
      have hchoose_fac : (n.choose (k - 1) : ℚ) * ((k - 1).factorial : ℚ) *
          ((n - (k - 1)).factorial : ℚ) = (n.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ n)
      have hk10 : ((k - 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
      rw [hrev, show (∑ j ∈ Finset.range (n - k + 1), (j : ℚ) ^ 2) =
        (n - k : ℚ) * (n - k + 1 : ℚ) * (2 * (n - k : ℚ) + 1) / 6 by linarith]
      have hkey : ((n - k - 1).factorial : ℚ) * (n.choose (k - 1) : ℚ) *
          ((n - k : ℚ) * (n - k + 1 : ℚ)) * ((k - 1).factorial : ℚ) = (n.factorial : ℚ) := by
        calc ((n - k - 1).factorial : ℚ) * (n.choose (k - 1) : ℚ) *
              ((n - k : ℚ) * (n - k + 1 : ℚ)) * ((k - 1).factorial : ℚ)
            = (n.choose (k - 1) : ℚ) * ((k - 1).factorial : ℚ) *
              (((n - k - 1).factorial : ℚ) * (n - k : ℚ) * (n - k + 1 : ℚ)) := by ring
          _ = (n.factorial : ℚ) := by rw [hfact_nk, hchoose_fac]
      field_simp [hk10]
      rw [← hkey]; ring
    rw [Finset.mul_sum, Finset.sum_range_succ]
    have hkn_zero :
        (-1 : ℚ) ^ n * (c - 1 : ℚ) * (c : ℚ) ^ (n - n) * ((n - n - 1).factorial : ℚ) *
          ∑ S ∈ Finset.powersetCard n (Finset.univ : Finset (Fin n)),
            ∑ x ∈ S, ((Sᶜ.filter (x < ·)).card : ℚ) ^ 2 = 0 := by
      have huniv : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
        ext S; rw [Finset.mem_powersetCard, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ Finset.eq_univ_of_card S (by simpa using h),
          fun h ↦ ⟨fun _ _ ↦ Finset.mem_univ _, h ▸ Finset.card_fin n⟩⟩
      rw [huniv, Finset.sum_singleton]; simp
    rw [hkn_zero, add_zero]
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ', show Finset.Ico 1 (m + 1) = (Finset.range m).map
        ⟨Nat.succ, Nat.succ_injective⟩ from by
          ext k; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, by rintro ⟨a, ha, rfl⟩; omega⟩,
        Finset.sum_map]
      simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.sum_empty, mul_zero,
        add_zero, Function.Embedding.coeFn_mk]
      exact Finset.sum_congr rfl fun j hj ↦ hC2_term (j + 1)
        (Finset.mem_Ico.mpr ⟨Nat.succ_pos _, Nat.succ_lt_succ (Finset.mem_range.mp hj)⟩)
  rw [hdecomp, hA, hB, hC]; ring

end TotalDerangementInv

section ExamplesAndTable2

/-- Concrete colored derangement $5\,\overline{6}\,\overline{\overline{3}}\,2\,\overline{4}\,
\overline{1} \in \mathcal{D}_6^{(3)}$: permutation `(0 4 3 1 5)(2)` (`0↦4, 1↦5, 2↦2, 3↦1, 4↦3,
5↦0`) with color vector `(0, 1, 2, 0, 1, 1)`. -/
@[expose] def derangementEx63 : ColoredPerm 3 6 where
  perm := Equiv.swap 0 4 * Equiv.swap 4 3 * Equiv.swap 3 1 * Equiv.swap 1 5
  col := ![0, 1, 2, 0, 1, 1]

theorem derangementEx63_perm_vals :
    derangementEx63.perm 0 = 4 ∧ derangementEx63.perm 1 = 5 ∧ derangementEx63.perm 2 = 2 ∧
    derangementEx63.perm 3 = 1 ∧ derangementEx63.perm 4 = 3 ∧ derangementEx63.perm 5 = 0 := by
  decide

theorem isColoredDerangement_derangementEx63 : IsColoredDerangement derangementEx63 := by
  decide

private lemma sum_filter_range_eq_sum_ite {R : Type*} [AddCommMonoid R] (m : ℕ) (p : ℕ → Prop)
    [DecidablePred p] (f : ℕ → R) :
    (∑ j ∈ (Finset.range m).filter p, f j) = ∑ j ∈ Finset.range m, if p j then f j else 0 :=
  Finset.sum_filter _ _

private lemma eval_totalDerangementInv {c n val : ℕ} (hc : 1 ≤ c)
    (h : ((n.factorial : ℚ) / 12 *
        ∑ k ∈ Finset.range n,
          (-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) * ((n - k - 1 : ℚ) * (3 * n + k : ℚ)) /
            (k.factorial : ℚ)) +
      ((n.factorial : ℚ) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k / (k.factorial : ℚ) *
            ∑ i ∈ Finset.range ((n - k) * (c - 1) + 1),
              (i : ℚ) *
                (∑ j ∈ Finset.range (n - k + 1),
                  if c * j ≤ i then
                    (-1 : ℚ) ^ j * ((n - k).choose j : ℚ) *
                      ((i - c * j + (n - k) - 1).choose (n - k - 1) : ℚ)
                  else 0)) +
      (((n.factorial : ℚ) * (c - 1 : ℚ)) / 2 *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) / (k.factorial : ℚ) * ((n - k).choose 2 : ℚ)) +
      (((n.factorial : ℚ) * (c - 1 : ℚ)) / 6 *
        ∑ k ∈ Finset.Ico 1 n,
          (-1 : ℚ) ^ k * (c : ℚ) ^ (n - k) * (2 * (n - k : ℚ) + 1) /
            ((k - 1).factorial : ℚ)) = (val : ℚ)) :
    totalDerangementInv c n = val := by
  have hmain := totalDerangementInv_eq c n hc
  simp_rw [sum_filter_range_eq_sum_ite] at hmain
  exact_mod_cast hmain.trans h

/-- Concrete evaluation $t_1^{(1)} = 0$. -/
theorem totalDerangementInv_one_one : totalDerangementInv 1 1 = 0 := by
  have h := totalDerangementInv_one 1
  norm_num [Finset.sum_range_succ] at h; exact_mod_cast h

/-- Concrete evaluation $t_2^{(1)} = 1$. -/
theorem totalDerangementInv_one_two : totalDerangementInv 1 2 = 1 := by
  have h := totalDerangementInv_one 2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact_mod_cast h

/-- Concrete evaluation $t_1^{(2)} = 1$. -/
theorem totalDerangementInv_two_one : totalDerangementInv 2 1 = 1 :=
  eval_totalDerangementInv (by decide) (by
    norm_num [Finset.sum_range_succ, Finset.sum_Ico_succ_top, Nat.factorial, Nat.choose])

/-- Concrete evaluation $t_2^{(2)} = 12$. -/
theorem totalDerangementInv_two_two : totalDerangementInv 2 2 = 12 :=
  eval_totalDerangementInv (by decide) (by
    norm_num [Finset.sum_range_succ, Finset.sum_Ico_succ_top, Nat.factorial, Nat.choose])

/-- Concrete evaluation $t_1^{(3)} = 3$. -/
theorem totalDerangementInv_three_one : totalDerangementInv 3 1 = 3 :=
  eval_totalDerangementInv (by decide) (by
    norm_num [Finset.sum_range_succ, Finset.sum_Ico_succ_top, Nat.factorial, Nat.choose])

/-- Concrete evaluation $t_4^{(2)} = 2048$. -/
theorem totalDerangementInv_two_four : totalDerangementInv 2 4 = 2048 :=
  eval_totalDerangementInv (by decide) (by
    norm_num [Finset.sum_range_succ, Finset.sum_Ico_succ_top, Nat.factorial, Nat.choose])

/-- Concrete evaluation $t_4^{(3)} = 19230$. -/
theorem totalDerangementInv_three_four : totalDerangementInv 3 4 = 19230 :=
  eval_totalDerangementInv (by decide) (by
    norm_num [Finset.sum_range_succ, Finset.sum_Ico_succ_top, Nat.factorial, Nat.choose])

/-- Concrete evaluation $t_5^{(2)} = 31345$. -/
theorem totalDerangementInv_two_five : totalDerangementInv 2 5 = 31345 :=
  eval_totalDerangementInv (by decide) (by
    norm_num [Finset.sum_range_succ, Finset.sum_Ico_succ_top, Nat.factorial, Nat.choose])

end ExamplesAndTable2

end Papers.arxiv_2505_01550
