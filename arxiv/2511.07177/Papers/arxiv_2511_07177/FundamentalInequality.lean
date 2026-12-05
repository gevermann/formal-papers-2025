module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Aïd, "A Choice-free look at
   algebraic extensions of valuations", arXiv:2511.07177, https://arxiv.org/abs/2511.07177.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.DivisibleHull
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Papers.arxiv_2511_07177.ValueGroup
public import TauCeti.RingTheory.Valuation.ToAdditive

import PaperLib.Algebra.Order.OrderedGroup
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The Fundamental Inequality for Valuation Extensions

This module formalizes the second half of Section 5 of Cédric Aïd's *"A Choice-free look at
algebraic extensions of valuations"* (`arXiv:2511.07177`), proving the strict valuation
approximation lemma for distinct extensions of a valuation `v` to a finite field extension `L / K`,
establishing the minimum-valuation identity and `K`-linear independence for the triple family
`{a_{i,j} * b_{i,k}}`, and deducing the fundamental inequality
`∑ i, e(w_i | v) * f(w_i | v) ≤ [L : K]`.

## Main declarations

* `Papers.arxiv_2511_07177.exists_valuation_eq_and_gt_of_distinct`: for distinct extensions
  `w_1, ..., w_n` of `v`, any value `γ ∈ Γ_{w_{i₀}}` is realized by an element `x ∈ L` with
  `w_i(x) > γ` for all `i ≠ i₀`.
* `Papers.arxiv_2511_07177.inf_valuation_triple_sum_eq` and
  `Papers.arxiv_2511_07177.linearIndependent_triple_mul`: minimum-valuation identity and
  `K`-linear independence across `n` distinct extensions of `v`.
* `Papers.arxiv_2511_07177.fundamental_inequality`: the fundamental inequality
  `∑ i, e(w_i | v) * f(w_i | v) ≤ [L : K]`.
* `Papers.arxiv_2511_07177.fundamental_inequality_witness`: explicit intended-domain witness on
  `ℚ(i) / ℚ` with the `5`-adic valuation `Rat.padicValuation 5`, where `e_i = 1`, `f_i = 1`, and
  `e_1 * f_1 + e_2 * f_2 = 2 = [ℚ(i) : ℚ]`.

## Source correspondence

Corresponds to the second half of Section 5 (`The fundamental inequality`) of
`valuation_extensions.tex` (`arXiv:2511.07177`):
* Lemma `\label{approx}`: `exists_valuation_eq_and_gt_of_distinct`.
* Theorem `\label{fe}`: `inf_valuation_triple_sum_eq`, `linearIndependent_triple_mul`.
* Corollary `\label{fun}`: `fundamental_inequality`.

## Formalization Notes

None.
-/

@[expose] public section

open IsLocalRing Valuation
open scoped WithZero

namespace Papers.arxiv_2511_07177

section ApproximationAndFundamentalInequality

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]

private lemma withTop_map_zero {M N : Type*} [AddMonoid M] [Preorder M] [AddMonoid N] [Preorder N]
    (f : M →+o N) : WithTop.map f (0 : WithTop M) = (0 : WithTop N) := by
  change WithTop.map f (0 : M) = (0 : N)
  rw [WithTop.map_coe, map_zero]

/-- Strict valuation approximation for distinct extensions of `v` to a finite extension `L / K`
(Lemma `\label{approx}`): given distinct extensions `w_1, ..., w_n` of `v`, an index `i₀`, and
`γ ∈ Γ_{w_{i₀}}`, there exists `x ∈ L` with `w_{i₀}(x) = γ` and `w_i(x) > γ` for all `i ≠ i₀`
(compared in `WithTop (DivisibleHull (Additive (ValueGroup v)))`). -/
theorem exists_valuation_eq_and_gt_of_distinct (v : Valuation K Γ₀) [Module.Finite K L]
    {n : ℕ} {Γ : Fin n → Type*} [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    (w : ∀ i, Valuation L (Γ i)) [∀ i, v.HasExtension (w i)]
    (hne : Pairwise fun i j ↦ ¬ (w i).IsEquiv (w j))
    (i₀ : Fin n) (γ : Additive (ValueGroup (w i₀))) :
    ∃ (x : L) (hx : x ≠ 0),
      addValFinite (w i₀) hx = γ ∧
      ∀ i : Fin n, i ≠ i₀ →
        addValDivisibleHull v (w i₀) x < addValDivisibleHull v (w i) x := by
  classical
  obtain ⟨x₀, hx₀, hx₀γ⟩ := surjective_addValFinite (w i₀) γ
  by_cases hsub : ∀ i : Fin n, i = i₀
  · exact ⟨x₀, hx₀, hx₀γ, fun i hi ↦ absurd (hsub i) hi⟩
  push Not at hsub
  obtain ⟨i₁, hi₁⟩ := hsub
  let γDiv : DivisibleHull (Additive (ValueGroup v)) := toDivisibleHull v (w i₀) γ
  have hx₀_div : addValDivisibleHull v (w i₀) x₀ = (γDiv : WithTop _) := by
    rw [addValDivisibleHull_apply, ← coe_addValFinite (w i₀) hx₀, hx₀γ, WithTop.map_coe]
  let targetA : ∀ i : Fin n, IsLocalRing.ResidueField (w i).valuationSubring := fun i ↦
    if i = i₀ then 1
    else if addValDivisibleHull v (w i) x₀ < (γDiv : WithTop _) then 1 else 0
  obtain ⟨a, _, ha_mem, ha_res⟩ :=
    exists_isIntegral_residue_eq_valuation v w hne targetA
  have ha_i₀ : (w i₀).addValValueGroup a = 0 := by
    rw [addValValueGroup_eq_zero_iff_val_eq_one]
    apply le_antisymm ((Valuation.mem_valuationSubring_iff (w i₀) a).mp (ha_mem i₀))
    rw [← not_lt, ← residue_valuationSubring_eq_zero_iff (w i₀) ⟨a, ha_mem i₀⟩, ha_res i₀]
    simp [targetA]
  have ha0 : a ≠ 0 := fun ha ↦ by
    rw [ha, AddValuation.map_zero] at ha_i₀
    exact WithTop.top_ne_zero ha_i₀
  have ha_lt_val : ∀ i : Fin n, i ≠ i₀ →
      addValDivisibleHull v (w i) x₀ < (γDiv : WithTop _) →
      (w i).addValValueGroup a = 0 := by
    intro i hi hlt
    rw [addValValueGroup_eq_zero_iff_val_eq_one]
    apply le_antisymm ((Valuation.mem_valuationSubring_iff (w i) a).mp (ha_mem i))
    rw [← not_lt, ← residue_valuationSubring_eq_zero_iff (w i) ⟨a, ha_mem i⟩, ha_res i]
    have htar : targetA i = 1 := by
      dsimp only [targetA]
      split_ifs <;> rfl
    rw [htar]
    exact one_ne_zero
  have ha_ge_val : ∀ i : Fin n, i ≠ i₀ →
      (γDiv : WithTop _) ≤ addValDivisibleHull v (w i) x₀ →
      0 < (w i).addValValueGroup a := by
    intro i hi hge
    rw [addValValueGroup_pos_iff_val_lt_one,
      ← residue_valuationSubring_eq_zero_iff (w i) ⟨a, ha_mem i⟩, ha_res i]
    have htar : targetA i = 0 := by
      dsimp only [targetA]
      split_ifs
      · exact absurd ‹_› hi
      · exact absurd ‹_› (not_lt.mpr hge)
      · rfl
    rw [htar]
  let targetB : ∀ i : Fin n, IsLocalRing.ResidueField (w i).valuationSubring := fun i ↦
    if i = i₀ then 0 else 1
  obtain ⟨b, _, hb_mem, hb_res⟩ :=
    exists_isIntegral_residue_eq_valuation v w hne targetB
  have hb_i₁ : (w i₁).addValValueGroup b = 0 := by
    rw [addValValueGroup_eq_zero_iff_val_eq_one]
    apply le_antisymm ((Valuation.mem_valuationSubring_iff (w i₁) b).mp (hb_mem i₁))
    rw [← not_lt, ← residue_valuationSubring_eq_zero_iff (w i₁) ⟨b, hb_mem i₁⟩, hb_res i₁]
    simp [targetB, hi₁]
  have hb0 : b ≠ 0 := fun hb ↦ by
    rw [hb, AddValuation.map_zero] at hb_i₁
    exact WithTop.top_ne_zero hb_i₁
  have hb_i₀ : 0 < (w i₀).addValValueGroup b := by
    rw [addValValueGroup_pos_iff_val_lt_one,
      ← residue_valuationSubring_eq_zero_iff (w i₀) ⟨b, hb_mem i₀⟩, hb_res i₀]
    simp [targetB]
  have hb_ne : ∀ i : Fin n, i ≠ i₀ → (w i).addValValueGroup b = 0 := by
    intro i hi
    rw [addValValueGroup_eq_zero_iff_val_eq_one]
    apply le_antisymm ((Valuation.mem_valuationSubring_iff (w i) b).mp (hb_mem i))
    rw [← not_lt, ← residue_valuationSubring_eq_zero_iff (w i) ⟨b, hb_mem i⟩, hb_res i]
    simp [targetB, hi]
  obtain ⟨e, hepos, he0⟩ :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mp
      (isTorsion_valueGroup_quotient v (w i₀) (QuotientAddGroup.mk γ))
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at he0
  obtain ⟨α, hα⟩ := he0
  obtain ⟨c, hc0, hc_val⟩ := surjective_addValFinite v ((2 : ℕ) • α)
  have hc_div : ∀ i : Fin n,
      addValDivisibleHull v (w i) (algebraMap K L c) =
        (((2 * (e : ℤ)) • γDiv : DivisibleHull (Additive (ValueGroup v))) : WithTop _) := by
    intro i
    rw [addValDivisibleHull_algebraMap, ← coe_addValFinite v hc0, hc_val, WithTop.map_coe,
      WithTop.coe_eq_coe]
    have h1 : (DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup v))) ((2 : ℕ) • α) =
        (2 : ℕ) • (α : DivisibleHull (Additive (ValueGroup v))) :=
      map_nsmul _ 2 α
    have h2 : (α : DivisibleHull (Additive (ValueGroup v))) = (e : ℕ) • γDiv := by
      change addValueGroupOrderHom v (w i₀) α = e • γ at hα
      have h3 : toDivisibleHull v (w i₀) (addValueGroupOrderHom v (w i₀) α) =
          toDivisibleHull v (w i₀) (e • γ) := by
        rw [hα]
      rw [toDivisibleHull_addValueGroupOrderHom, map_nsmul] at h3
      exact h3
    change (DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup v))) ((2 : ℕ) • α) = _
    rw [h1, h2, ← mul_nsmul, ← natCast_zsmul]
    simp [mul_comm]
  let k : ℤ := 1 - 2 * (e : ℤ)
  have hk_neg : k < 0 := by omega
  have h2ek : (2 * (e : ℤ)) • γDiv + k • γDiv = γDiv := by
    rw [← add_zsmul]
    have hsum1 : (2 * (e : ℤ) + k) = 1 := by omega
    rw [hsum1, one_zsmul]
  let y : L := x₀ + b * algebraMap K L c * (a * x₀) ^ k
  have hax0 : a * x₀ ≠ 0 := mul_ne_zero ha0 hx₀
  have hterm_div : ∀ i : Fin n,
      addValDivisibleHull v (w i) (b * algebraMap K L c * (a * x₀) ^ k) =
        (((toDivisibleHull v (w i) (addValFinite (w i) hb0) +
          (2 * (e : ℤ)) • γDiv +
          k • (toDivisibleHull v (w i) (addValFinite (w i) ha0) +
            toDivisibleHull v (w i) (addValFinite (w i) hx₀)) :
          DivisibleHull (Additive (ValueGroup v))) : WithTop _)) := by
    intro i
    rw [AddValuation.map_mul, AddValuation.map_mul, hc_div i,
      addValDivisibleHull_apply, ← coe_addValFinite (w i) hb0, WithTop.map_coe,
      addValDivisibleHull_apply, ← coe_addValFinite (w i) (zpow_ne_zero k hax0),
      addValFinite_zpow (w i) hax0 k, addValFinite_mul (w i) ha0 hx₀, WithTop.map_coe,
      map_zsmul, map_add]
    simp [add_assoc]
  have hy_i₀ : addValDivisibleHull v (w i₀) y = (γDiv : WithTop _) := by
    have hlt : addValDivisibleHull v (w i₀) x₀ <
        addValDivisibleHull v (w i₀) (b * algebraMap K L c * (a * x₀) ^ k) := by
      rw [hx₀_div, hterm_div i₀, WithTop.coe_lt_coe]
      have hva0 : toDivisibleHull v (w i₀) (addValFinite (w i₀) ha0) = 0 := by
        apply (WithTop.coe_injective (α := DivisibleHull (Additive (ValueGroup v))))
        rw [WithTop.coe_zero, ← WithTop.map_coe, coe_addValFinite, ha_i₀, withTop_map_zero]
      have hvx0 : toDivisibleHull v (w i₀) (addValFinite (w i₀) hx₀) = γDiv := by
        apply (WithTop.coe_injective (α := DivisibleHull (Additive (ValueGroup v))))
        refine Eq.trans ?_ hx₀_div
        rw [addValDivisibleHull_apply, ← coe_addValFinite (w i₀) hx₀, WithTop.map_coe]
      have hvb_pos : 0 < toDivisibleHull v (w i₀) (addValFinite (w i₀) hb0) := by
        rw [← WithTop.coe_lt_coe (α := DivisibleHull (Additive (ValueGroup v))), WithTop.coe_zero,
          ← WithTop.map_coe, coe_addValFinite, ← withTop_map_zero (toDivisibleHull v (w i₀))]
        exact withTop_map_strictMono (toDivisibleHull_strictMono v (w i₀)) hb_i₀
      rw [hva0, hvx0, zero_add, add_assoc, h2ek]
      exact lt_add_of_pos_left γDiv hvb_pos
    rw [AddValuation.map_add_eq_of_lt_left _ hlt, hx₀_div]
  have hy0 : y ≠ 0 := fun hy ↦ by
    rw [hy, AddValuation.map_zero] at hy_i₀
    exact WithTop.coe_ne_top hy_i₀.symm
  have hy_lt : ∀ i : Fin n, i ≠ i₀ →
      addValDivisibleHull v (w i) y < (γDiv : WithTop _) := by
    intro i hi
    have hvb0 : toDivisibleHull v (w i) (addValFinite (w i) hb0) = 0 := by
      apply (WithTop.coe_injective (α := DivisibleHull (Additive (ValueGroup v))))
      rw [WithTop.coe_zero, ← WithTop.map_coe, coe_addValFinite, hb_ne i hi, withTop_map_zero]
    by_cases hcase : addValDivisibleHull v (w i) x₀ < (γDiv : WithTop _)
    · have hva0 : toDivisibleHull v (w i) (addValFinite (w i) ha0) = 0 := by
        apply (WithTop.coe_injective (α := DivisibleHull (Additive (ValueGroup v))))
        rw [WithTop.coe_zero, ← WithTop.map_coe, coe_addValFinite, ha_lt_val i hi hcase,
          withTop_map_zero]
      have hlt_x₀ : addValDivisibleHull v (w i) x₀ <
          addValDivisibleHull v (w i) (b * algebraMap K L c * (a * x₀) ^ k) := by
        rw [hterm_div i, hvb0, hva0, zero_add, zero_add]
        have hx₀_lt : toDivisibleHull v (w i) (addValFinite (w i) hx₀) < γDiv := by
          rw [← WithTop.coe_lt_coe (α := DivisibleHull (Additive (ValueGroup v)))]
          refine lt_of_eq_of_lt ?_ hcase
          rw [addValDivisibleHull_apply, ← coe_addValFinite (w i) hx₀, WithTop.map_coe]
        have hk_lt : k • γDiv < k • toDivisibleHull v (w i) (addValFinite (w i) hx₀) :=
          zsmul_right_strictAnti_of_neg hk_neg hx₀_lt
        refine hcase.trans (WithTop.coe_lt_coe.mpr ?_)
        calc
          γDiv = (2 * (e : ℤ)) • γDiv + k • γDiv := h2ek.symm
          _ < (2 * (e : ℤ)) • γDiv +
              k • toDivisibleHull v (w i) (addValFinite (w i) hx₀) :=
            add_lt_add_right hk_lt _
      rw [AddValuation.map_add_eq_of_lt_left _ hlt_x₀]
      exact hcase
    · have hge : (γDiv : WithTop _) ≤ addValDivisibleHull v (w i) x₀ := not_lt.mp hcase
      have hva_pos : 0 < toDivisibleHull v (w i) (addValFinite (w i) ha0) := by
        rw [← WithTop.coe_lt_coe (α := DivisibleHull (Additive (ValueGroup v))), WithTop.coe_zero,
          ← WithTop.map_coe, coe_addValFinite, ← withTop_map_zero (toDivisibleHull v (w i))]
        exact withTop_map_strictMono (toDivisibleHull_strictMono v (w i)) (ha_ge_val i hi hge)
      have hvx_ge : γDiv ≤ toDivisibleHull v (w i) (addValFinite (w i) hx₀) := by
        rw [← WithTop.coe_le_coe (α := DivisibleHull (Additive (ValueGroup v)))]
        refine hge.trans_eq ?_
        rw [addValDivisibleHull_apply, ← coe_addValFinite (w i) hx₀, WithTop.map_coe]
      have hsum_gt : γDiv <
          toDivisibleHull v (w i) (addValFinite (w i) ha0) +
            toDivisibleHull v (w i) (addValFinite (w i) hx₀) :=
        calc
          γDiv = 0 + γDiv := (zero_add γDiv).symm
          _ < toDivisibleHull v (w i) (addValFinite (w i) ha0) +
              toDivisibleHull v (w i) (addValFinite (w i) hx₀) :=
            add_lt_add_of_lt_of_le hva_pos hvx_ge
      have hk_lt : k • (toDivisibleHull v (w i) (addValFinite (w i) ha0) +
          toDivisibleHull v (w i) (addValFinite (w i) hx₀)) < k • γDiv :=
        zsmul_right_strictAnti_of_neg hk_neg hsum_gt
      have hterm_lt_γ :
          addValDivisibleHull v (w i) (b * algebraMap K L c * (a * x₀) ^ k) <
            (γDiv : WithTop _) := by
        rw [hterm_div i, hvb0, zero_add, WithTop.coe_lt_coe]
        calc
          (2 * (e : ℤ)) • γDiv +
              k • (toDivisibleHull v (w i) (addValFinite (w i) ha0) +
                toDivisibleHull v (w i) (addValFinite (w i) hx₀))
            < (2 * (e : ℤ)) • γDiv + k • γDiv := add_lt_add_right hk_lt _
          _ = γDiv := h2ek
      have hterm_lt_x₀ :
          addValDivisibleHull v (w i) (b * algebraMap K L c * (a * x₀) ^ k) <
            addValDivisibleHull v (w i) x₀ :=
        hterm_lt_γ.trans_le hge
      rw [AddValuation.map_add_eq_of_lt_right _ hterm_lt_x₀]
      exact hterm_lt_γ
  let x : L := algebraMap K L c * y ^ k
  have hx : x ≠ 0 :=
    mul_ne_zero ((map_ne_zero (algebraMap K L)).mpr hc0) (zpow_ne_zero k hy0)
  have hxi₀ : addValDivisibleHull v (w i₀) x = (γDiv : WithTop _) := by
    have hy_fin : addValFinite (w i₀) hy0 = γ := by
      apply toDivisibleHull_injective v (w i₀)
      apply (WithTop.coe_injective (α := DivisibleHull (Additive (ValueGroup v))))
      refine Eq.trans ?_ hy_i₀
      rw [addValDivisibleHull_apply, ← coe_addValFinite (w i₀) hy0, WithTop.map_coe]
    rw [AddValuation.map_mul, hc_div i₀, addValDivisibleHull_apply,
      ← coe_addValFinite (w i₀) (zpow_ne_zero k hy0), addValFinite_zpow (w i₀) hy0 k, hy_fin,
      WithTop.map_coe, map_zsmul, ← WithTop.coe_add, h2ek]
  refine ⟨x, hx, ?_, ?_⟩
  · apply toDivisibleHull_injective v (w i₀)
    apply (WithTop.coe_injective (α := DivisibleHull (Additive (ValueGroup v))))
    refine Eq.trans ?_ hxi₀
    rw [addValDivisibleHull_apply, ← coe_addValFinite (w i₀) hx, WithTop.map_coe]
  · intro i hi
    rw [hxi₀]
    have hyi : toDivisibleHull v (w i) (addValFinite (w i) hy0) < γDiv := by
      rw [← WithTop.coe_lt_coe (α := DivisibleHull (Additive (ValueGroup v)))]
      refine lt_of_eq_of_lt ?_ (hy_lt i hi)
      rw [addValDivisibleHull_apply, ← coe_addValFinite (w i) hy0, WithTop.map_coe]
    have hk_lt : k • γDiv < k • toDivisibleHull v (w i) (addValFinite (w i) hy0) :=
      zsmul_right_strictAnti_of_neg hk_neg hyi
    rw [AddValuation.map_mul, hc_div i, addValDivisibleHull_apply,
      ← coe_addValFinite (w i) (zpow_ne_zero k hy0), addValFinite_zpow (w i) hy0 k,
      WithTop.map_coe, map_zsmul, ← WithTop.coe_add, WithTop.coe_lt_coe]
    calc
      γDiv = (2 * (e : ℤ)) • γDiv + k • γDiv := h2ek.symm
      _ < (2 * (e : ℤ)) • γDiv + k • toDivisibleHull v (w i) (addValFinite (w i) hy0) :=
        add_lt_add_right hk_lt _

/-- Minimum valuation identity across `n` distinct extensions of `v` (Theorem `\label{fe}`,
first part). -/
theorem inf_valuation_triple_sum_eq (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    {n : ℕ} {Γ : Fin n → Type*} [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    (w : ∀ i, Valuation L (Γ i)) [∀ i, v.HasExtension (w i)]
    (f e : Fin n → ℕ)
    (a : ∀ i, Fin (f i) → L)
    (ha0 : ∀ i j, (w i).addValValueGroup (a i j) = 0)
    (ha_gt : ∀ i i', i' ≠ i → ∀ j, 0 < (w i').addValValueGroup (a i j))
    (ha_li : ∀ i, LinearIndependent (IsLocalRing.ResidueField v.valuationSubring)
      (fun j ↦ IsLocalRing.residue (w i).valuationSubring
        ⟨a i j, (Valuation.mem_valuationSubring_iff (w i) _).mpr
          ((addValValueGroup_nonneg_iff_val_le_one (w i)).mp (ha0 i j).ge)⟩))
    (b : ∀ i, Fin (e i) → L)
    (hb0 : ∀ i k, b i k ≠ 0)
    (hb_coset : ∀ i, Pairwise fun k₁ k₂ ↦
      (QuotientAddGroup.mk (addValFinite (w i) (hb0 i k₁)) :
        Additive (ValueGroup (w i)) ⧸ (addValueGroupOrderHom v (w i)).toAddMonoidHom.range) ≠
      QuotientAddGroup.mk (addValFinite (w i) (hb0 i k₂)))
    (hb_le : ∀ i i', i' ≠ i → ∀ k,
      addValDivisibleHull v (w i) (b i k) ≤ addValDivisibleHull v (w i') (b i k))
    (c : ∀ i, Fin (f i) → Fin (e i) → K) :
    (Finset.univ.inf fun l : Fin n ↦
      addValDivisibleHull v (w l)
        (∑ i : Fin n, ∑ j : Fin (f i), ∑ k : Fin (e i),
          algebraMap K L (c i j k) * a i j * b i k)) =
      Finset.univ.inf fun p : Σ i : Fin n, Fin (f i) × Fin (e i) ↦
        WithTop.map (DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup v)))
          (v.addValValueGroup (c p.1 p.2.1 p.2.2)) +
          addValDivisibleHull v (w p.1) (b p.1 p.2.2) := by
  classical
  let S : Fin n → L := fun i ↦
    ∑ j : Fin (f i), ∑ k : Fin (e i), algebraMap K L (c i j k) * a i j * b i k
  let δ : Fin n → WithTop (DivisibleHull (Additive (ValueGroup v))) := fun i ↦
    Finset.univ.inf fun q : Fin (f i) × Fin (e i) ↦
      WithTop.map (DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup v)))
        (v.addValValueGroup (c i q.1 q.2)) +
        addValDivisibleHull v (w i) (b i q.2)
  have hS_diag : ∀ i : Fin n, addValDivisibleHull v (w i) (S i) = δ i := by
    intro i
    rw [addValDivisibleHull_apply,
      valuation_sum_mul_eq v (w i) (a i) (ha0 i) (ha_li i) (b i) (hb0 i) (hb_coset i) (c i)]
    have hmap_inf : WithTop.map (toDivisibleHull v (w i))
        (Finset.univ.inf fun q : Fin (f i) × Fin (e i) ↦
          (w i).addValValueGroup (algebraMap K L (c i q.1 q.2) * a i q.1 * b i q.2)) =
        Finset.univ.inf fun q : Fin (f i) × Fin (e i) ↦
          WithTop.map (toDivisibleHull v (w i))
            ((w i).addValValueGroup (algebraMap K L (c i q.1 q.2) * a i q.1 * b i q.2)) :=
      Finset.apply_inf_eq_inf_comp (WithTop.map (toDivisibleHull v (w i)))
        (fun _ _ ↦ (withTop_map_mono (toDivisibleHull_strictMono v (w i)).monotone).map_min) rfl
    rw [hmap_inf]
    refine Finset.inf_congr rfl fun q _ ↦ ?_
    rw [AddValuation.map_mul, AddValuation.map_mul, ha0 i q.1, add_zero, WithTop.map_add,
      ← addValDivisibleHull_apply (v := v) (w := w i),
      ← addValDivisibleHull_apply (v := v) (w := w i),
      addValDivisibleHull_algebraMap v (w i)]
  have hS_off : ∀ i i' : Fin n, i' ≠ i → δ i < ⊤ →
      δ i < addValDivisibleHull v (w i') (S i) := by
    intro i i' hii' hδlt
    refine AddValuation.map_lt_sum' _ hδlt fun j _ ↦ ?_
    refine AddValuation.map_lt_sum' _ hδlt fun k _ ↦ ?_
    by_cases hcijk : c i j k = 0
    · simp [hcijk, hδlt]
    · have hle_jk : δ i ≤
          WithTop.map (DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup v)))
            (v.addValValueGroup (c i j k)) +
            addValDivisibleHull v (w i) (b i k) :=
        Finset.inf_le (Finset.mem_univ (j, k))
      refine lt_of_le_of_lt hle_jk ?_
      have ha0_ne : a i j ≠ 0 := fun h0 ↦ by
        have htop := ha0 i j
        rw [h0, AddValuation.map_zero] at htop
        exact WithTop.top_ne_zero htop
      have ha_pos : (0 : WithTop (DivisibleHull (Additive (ValueGroup v)))) <
          addValDivisibleHull v (w i') (a i j) := by
        rw [addValDivisibleHull_apply, ← withTop_map_zero (toDivisibleHull v (w i'))]
        exact withTop_map_strictMono (toDivisibleHull_strictMono v (w i')) (ha_gt i i' hii' j)
      have hvc_lt :
          WithTop.map (DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup v)))
            (v.addValValueGroup (c i j k)) < ⊤ := by
        rw [← coe_addValFinite v hcijk, WithTop.map_coe]
        exact WithTop.coe_lt_top _
      have hvb_lt : addValDivisibleHull v (w i) (b i k) < ⊤ := by
        rw [addValDivisibleHull_apply, ← coe_addValFinite (w i) (hb0 i k), WithTop.map_coe]
        exact WithTop.coe_lt_top _
      have hvb_le : addValDivisibleHull v (w i) (b i k) ≤ addValDivisibleHull v (w i') (b i k) :=
        hb_le i i' hii' k
      rw [AddValuation.map_mul, AddValuation.map_mul, addValDivisibleHull_algebraMap v (w i')]
      have ha_ne_top : addValDivisibleHull v (w i') (a i j) ≠ ⊤ := by
        intro htop
        rw [addValDivisibleHull_apply, WithTop.map_eq_top_iff] at htop
        exact (w i').addValValueGroup_eq_top.not.mpr ((w i').ne_zero_iff.mpr ha0_ne) htop
      obtain ⟨vc, hvc⟩ := WithTop.ne_top_iff_exists.mp hvc_lt.ne
      obtain ⟨va, hva⟩ := WithTop.ne_top_iff_exists.mp ha_ne_top
      obtain ⟨vb, hvb⟩ := WithTop.ne_top_iff_exists.mp hvb_lt.ne
      have hvb'_ne : addValDivisibleHull v (w i') (b i k) ≠ ⊤ := by
        intro htop
        rw [addValDivisibleHull_apply, WithTop.map_eq_top_iff] at htop
        exact (w i').addValValueGroup_eq_top.not.mpr ((w i').ne_zero_iff.mpr (hb0 i k)) htop
      obtain ⟨vb', hvb'⟩ := WithTop.ne_top_iff_exists.mp hvb'_ne
      rw [← hvc, ← hva, ← hvb, ← hvb']
      simp only [← WithTop.coe_add, WithTop.coe_lt_coe]
      have hva_pos' : 0 < va := by
        rw [← WithTop.coe_lt_coe, WithTop.coe_zero, hva]
        exact ha_pos
      have hvb_le' : vb ≤ vb' := by
        rw [← WithTop.coe_le_coe, hvb, hvb']
        exact hvb_le
      calc
        vc + vb = vc + 0 + vb := by rw [add_zero]
        _ < vc + va + vb' := add_lt_add_of_lt_of_le (add_lt_add_right hva_pos' vc) hvb_le'
  have hS_zero_of_δ_top : ∀ i : Fin n, δ i = ⊤ → S i = 0 := by
    intro i hδtop
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    have hjk_top :
        WithTop.map (DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup v)))
          (v.addValValueGroup (c i j k)) +
          addValDivisibleHull v (w i) (b i k) = ⊤ :=
      le_antisymm le_top (hδtop ▸ Finset.inf_le (Finset.mem_univ (j, k)))
    rw [WithTop.add_eq_top] at hjk_top
    rcases hjk_top with hc_top | hb_top
    · rw [WithTop.map_eq_top_iff, Valuation.addValValueGroup_eq_top, v.zero_iff] at hc_top
      simp [hc_top]
    · rw [addValDivisibleHull_apply, WithTop.map_eq_top_iff] at hb_top
      exact absurd ((w i).zero_iff.mp ((w i).addValValueGroup_eq_top.mp hb_top)) (hb0 i k)
  have hinf_δ :
      (Finset.univ.inf fun l : Fin n ↦
        addValDivisibleHull v (w l) (∑ i : Fin n, S i)) =
      Finset.univ.inf δ := by
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · obtain ⟨l, _, hlmin⟩ :=
        Finset.exists_min_image Finset.univ δ ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩
      have hδmin : Finset.univ.inf δ = δ l :=
        le_antisymm (Finset.inf_le (Finset.mem_univ l))
          (Finset.le_inf fun i _ ↦ hlmin i (Finset.mem_univ i))
      rw [hδmin]
      by_cases hδl : δ l = ⊤
      · have hSall : ∀ i : Fin n, S i = 0 := fun i ↦
          hS_zero_of_δ_top i (top_le_iff.mp (hδl ▸ hlmin i (Finset.mem_univ i)))
        have hsum0 : (∑ i : Fin n, S i) = 0 := Finset.sum_eq_zero fun i _ ↦ hSall i
        rw [hsum0, hδl, Finset.inf_eq_top_iff]
        intro m _
        exact AddValuation.map_zero _
      · have hδl_lt : δ l < ⊤ := lt_top_iff_ne_top.mpr hδl
        have hwl : addValDivisibleHull v (w l) (∑ i : Fin n, S i) = δ l := by
          rw [← hS_diag l]
          refine addValuation_map_sum_eq_of_lt (addValDivisibleHull v (w l))
            (Finset.mem_univ l) fun i hi ↦ ?_
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
          rw [hS_diag l]
          by_cases hδi : δ i = ⊤
          · rw [hS_zero_of_δ_top i hδi, AddValuation.map_zero]
            exact hδl_lt
          · exact lt_of_le_of_lt (hlmin i (Finset.mem_univ i))
              (hS_off i l (Ne.symm hi.2) (lt_top_iff_ne_top.mpr hδi))
        refine le_antisymm (hwl ▸ Finset.inf_le (Finset.mem_univ l)) (Finset.le_inf fun m _ ↦ ?_)
        refine AddValuation.map_le_sum (addValDivisibleHull v (w m)) fun i _ ↦ ?_
        by_cases him : m = i
        · subst him
          rw [hS_diag m]
          exact hlmin m (Finset.mem_univ m)
        · by_cases hδi : δ i = ⊤
          · rw [hS_zero_of_δ_top i hδi, AddValuation.map_zero]
            exact le_top
          · exact (hlmin i (Finset.mem_univ i)).trans
              (hS_off i m him (lt_top_iff_ne_top.mpr hδi)).le
  rw [hinf_δ]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf fun p _ ↦ ?_
    exact (Finset.inf_le (Finset.mem_univ p.1)).trans
      (Finset.inf_le (Finset.mem_univ p.2))
  · refine Finset.le_inf fun i _ ↦ Finset.le_inf fun q _ ↦ ?_
    exact Finset.inf_le (Finset.mem_univ (⟨i, q⟩ : Σ i : Fin n, Fin (f i) × Fin (e i)))

/-- Linear independence over `K` of the triple family `{a_{i,j} * b_{i,k}}` across `n` distinct
extensions of `v` (Theorem `\label{fe}`, second part). -/
theorem linearIndependent_triple_mul (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    {n : ℕ} {Γ : Fin n → Type*} [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    (w : ∀ i, Valuation L (Γ i)) [∀ i, v.HasExtension (w i)]
    (f e : Fin n → ℕ)
    (a : ∀ i, Fin (f i) → L)
    (ha0 : ∀ i j, (w i).addValValueGroup (a i j) = 0)
    (ha_gt : ∀ i i', i' ≠ i → ∀ j, 0 < (w i').addValValueGroup (a i j))
    (ha_li : ∀ i, LinearIndependent (IsLocalRing.ResidueField v.valuationSubring)
      (fun j ↦ IsLocalRing.residue (w i).valuationSubring
        ⟨a i j, (Valuation.mem_valuationSubring_iff (w i) _).mpr
          ((addValValueGroup_nonneg_iff_val_le_one (w i)).mp (ha0 i j).ge)⟩))
    (b : ∀ i, Fin (e i) → L)
    (hb0 : ∀ i k, b i k ≠ 0)
    (hb_coset : ∀ i, Pairwise fun k₁ k₂ ↦
      (QuotientAddGroup.mk (addValFinite (w i) (hb0 i k₁)) :
        Additive (ValueGroup (w i)) ⧸ (addValueGroupOrderHom v (w i)).toAddMonoidHom.range) ≠
      QuotientAddGroup.mk (addValFinite (w i) (hb0 i k₂)))
    (hb_le : ∀ i i', i' ≠ i → ∀ k,
      addValDivisibleHull v (w i) (b i k) ≤ addValDivisibleHull v (w i') (b i k)) :
    LinearIndependent K
      (fun p : Σ i : Fin n, Fin (f i) × Fin (e i) ↦ a p.1 p.2.1 * b p.1 p.2.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum p
  by_contra hcp
  have hsum' :
      (∑ i : Fin n, ∑ j : Fin (f i), ∑ k : Fin (e i),
        algebraMap K L (c ⟨i, (j, k)⟩) * a i j * b i k) = 0 := by
    trans ∑ p : Σ i : Fin n, Fin (f i) × Fin (e i),
        c p • (a p.1 p.2.1 * b p.1 p.2.2)
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Algebra.smul_def, mul_assoc]
    · exact hsum
  have hval := inf_valuation_triple_sum_eq v w f e a ha0 ha_gt ha_li b hb0 hb_coset hb_le
    (fun i j k ↦ c ⟨i, (j, k)⟩)
  rw [hsum'] at hval
  have htop_lhs :
      (Finset.univ.inf fun l : Fin n ↦ addValDivisibleHull v (w l) (0 : L)) = ⊤ := by
    rw [Finset.inf_eq_top_iff]
    intro l _
    exact AddValuation.map_zero _
  rw [htop_lhs] at hval
  have hp_top :
      WithTop.map (DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup v)))
        (v.addValValueGroup (c p)) +
        addValDivisibleHull v (w p.1) (b p.1 p.2.2) = ⊤ :=
    le_antisymm le_top (hval ▸ Finset.inf_le (Finset.mem_univ p))
  rw [WithTop.add_eq_top] at hp_top
  rcases hp_top with hc_top | hb_top
  · rw [WithTop.map_eq_top_iff, Valuation.addValValueGroup_eq_top, v.zero_iff] at hc_top
    exact hcp hc_top
  · rw [addValDivisibleHull_apply, WithTop.map_eq_top_iff] at hb_top
    exact hb0 p.1 p.2.2 ((w p.1).zero_iff.mp ((w p.1).addValValueGroup_eq_top.mp hb_top))

/-- **The Fundamental Inequality** (Corollary `\label{fun}`): for a finite field extension `L / K`,
a valuation `v` on `K`, and finitely many pairwise distinct extensions `w_1, ..., w_n` of `v`
to `L`, `∑ i, e(w_i | v) * f(w_i | v) ≤ [L : K]`. -/
theorem fundamental_inequality (v : Valuation K Γ₀) [Module.Finite K L]
    {n : ℕ} {Γ : Fin n → Type*} [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    (w : ∀ i, Valuation L (Γ i)) [∀ i, v.HasExtension (w i)]
    (hne : Pairwise fun i j ↦ ¬ (w i).IsEquiv (w j)) :
    ∑ i : Fin n, ramificationIndex v (w i) * residueDegree v (w i) ≤
      Module.finrank K L := by
  classical
  let f : Fin n → ℕ := fun i ↦ residueDegree v (w i)
  let e : Fin n → ℕ := fun i ↦ ramificationIndex v (w i)
  have hfin_res : ∀ i : Fin n,
      Module.Finite (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField (w i).valuationSubring) :=
    fun i ↦ finite_residueField_of_hasExtension v (w i)
  have hfin_idx : ∀ i : Fin n, (valueGroupOrderHom v (w i)).toMonoidHom.range.FiniteIndex :=
    fun i ↦ finiteIndex_valueGroupRange v (w i)
  let bas : ∀ i : Fin n,
      Module.Basis (Fin (f i)) (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField (w i).valuationSubring) :=
    fun i ↦ Module.finBasis (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField (w i).valuationSubring)
  have ha_ex : ∀ (i : Fin n) (j : Fin (f i)),
      ∃ x : L, (w i).addValValueGroup x = 0 ∧
        (∀ i', i' ≠ i → 0 < (w i').addValValueGroup x) ∧
        (∃ hx : x ∈ (w i).valuationSubring,
          IsLocalRing.residue (w i).valuationSubring ⟨x, hx⟩ = bas i j) := by
    intro i j
    let target : ∀ i' : Fin n, IsLocalRing.ResidueField (w i').valuationSubring :=
      fun i' ↦ if h : i' = i then h ▸ bas i j else 0
    obtain ⟨x, _, hx_mem, hx_res⟩ :=
      exists_isIntegral_residue_eq_valuation v w hne target
    refine ⟨x, ?_, ?_, hx_mem i, ?_⟩
    · rw [addValValueGroup_eq_zero_iff_val_eq_one]
      apply le_antisymm ((Valuation.mem_valuationSubring_iff (w i) x).mp (hx_mem i))
      rw [← not_lt, ← residue_valuationSubring_eq_zero_iff (w i) ⟨x, hx_mem i⟩, hx_res i]
      simp only [target, ↓reduceDIte]
      exact (bas i).ne_zero j
    · intro i' hii'
      rw [addValValueGroup_pos_iff_val_lt_one,
        ← residue_valuationSubring_eq_zero_iff (w i') ⟨x, hx_mem i'⟩, hx_res i']
      simp [target, hii']
    · simpa [target] using hx_res i
  choose a ha0 ha_gt ha_mem ha_res using ha_ex
  have ha_li : ∀ i : Fin n, LinearIndependent (IsLocalRing.ResidueField v.valuationSubring)
      (fun j ↦ IsLocalRing.residue (w i).valuationSubring
        ⟨a i j, (Valuation.mem_valuationSubring_iff (w i) _).mpr
          ((addValValueGroup_nonneg_iff_val_le_one (w i)).mp (ha0 i j).ge)⟩) := by
    intro i
    have hfun :
        (fun j : Fin (f i) ↦ IsLocalRing.residue (w i).valuationSubring
          ⟨a i j, (Valuation.mem_valuationSubring_iff (w i) _).mpr
            ((addValValueGroup_nonneg_iff_val_le_one (w i)).mp (ha0 i j).ge)⟩) = bas i :=
      funext (ha_res i)
    rw [hfun]
    exact (bas i).linearIndependent
  have hb_ex : ∀ (i : Fin n),
      ∃ (γ : Fin (e i) → Additive (ValueGroup (w i))),
        Pairwise fun k₁ k₂ ↦
          (QuotientAddGroup.mk (γ k₁) :
            Additive (ValueGroup (w i)) ⧸
              (addValueGroupOrderHom v (w i)).toAddMonoidHom.range) ≠
          QuotientAddGroup.mk (γ k₂) := by
    intro i
    let Q := Additive (ValueGroup (w i)) ⧸
      (addValueGroupOrderHom v (w i)).toAddMonoidHom.range
    let eQ : Q ≃ ValueGroup (w i) ⧸ (valueGroupOrderHom v (w i)).toMonoidHom.range :=
      { toFun := Quotient.map' Additive.toMul fun x y h ↦ by obtain ⟨α, hα⟩ := h; exact ⟨α, hα⟩
        invFun := Quotient.map' Additive.ofMul fun x y h ↦ by obtain ⟨α, hα⟩ := h; exact ⟨α, hα⟩
        left_inv := fun q ↦ by induction q using Quotient.inductionOn'; rfl
        right_inv := fun q ↦ by induction q using Quotient.inductionOn'; rfl }
    have hfinQ : Finite Q :=
      Finite.of_equiv _ eQ.symm
    let _ : Fintype Q := Fintype.ofFinite Q
    have hcardQ : Fintype.card Q = e i := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eQ]
      rfl
    let qEquiv : Fin (e i) ≃ Q :=
      ((Fintype.equivFin Q).trans (Fin.castOrderIso hcardQ).toEquiv).symm
    refine ⟨fun k ↦ Quotient.out (qEquiv k), fun k₁ k₂ hk heq ↦ hk ?_⟩
    dsimp only at heq
    rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at heq
    exact qEquiv.injective heq
  choose γ hγ_coset using hb_ex
  have hb_approx : ∀ (i : Fin n) (k : Fin (e i)),
      ∃ (x : L) (hx : x ≠ 0),
        addValFinite (w i) hx = γ i k ∧
        ∀ i' : Fin n, i' ≠ i →
          addValDivisibleHull v (w i) x < addValDivisibleHull v (w i') x :=
    fun i k ↦ exists_valuation_eq_and_gt_of_distinct v w hne i (γ i k)
  choose b hb0 hb_val hb_gt using hb_approx
  have hb_coset : ∀ i : Fin n, Pairwise fun k₁ k₂ ↦
      (QuotientAddGroup.mk (addValFinite (w i) (hb0 i k₁)) :
        Additive (ValueGroup (w i)) ⧸ (addValueGroupOrderHom v (w i)).toAddMonoidHom.range) ≠
      QuotientAddGroup.mk (addValFinite (w i) (hb0 i k₂)) := by
    intro i k₁ k₂ hk heq
    rw [hb_val i k₁, hb_val i k₂] at heq
    exact hγ_coset i hk heq
  have hb_le : ∀ i i' : Fin n, i' ≠ i → ∀ k : Fin (e i),
      addValDivisibleHull v (w i) (b i k) ≤ addValDivisibleHull v (w i') (b i k) :=
    fun i i' hii' k ↦ (hb_gt i k i' hii').le
  have hli := linearIndependent_triple_mul v w f e a ha0
    (fun i i' hii' j ↦ ha_gt i j i' hii') ha_li b hb0 hb_coset hb_le
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_sigma] at hcard
  refine le_trans ?_ hcard
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Concrete intended-domain non-vacuity witness for `fundamental_inequality`:
over `K = ℚ` with the `5`-adic valuation `v = Rat.padicValuation 5`, the quadratic extension
`L = QuadraticAlgebra ℚ (-1) 0` (`ℚ(i)`, `[L : K] = 2`) admits two distinct extensions `w 0`
and `w 1` (swapped by conjugation `star`), both unramified and inertial (`e_i = 1`, `f_i = 1`),
achieving equality `∑ i : Fin 2, e(w_i | v) * f(w_i | v) = 2 = [L : K]`. -/
theorem fundamental_inequality_witness :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : Module.Finite ℚ L)
      (v : Valuation ℚ ℤᵐ⁰) (Γw : Type) (_ : LinearOrderedCommGroupWithZero Γw)
      (w : Fin 2 → Valuation L Γw) (_ : ∀ i, v.HasExtension (w i)),
      Pairwise (fun i j ↦ ¬ (w i).IsEquiv (w j)) ∧
      (∀ i, ramificationIndex v (w i) = 1 ∧ residueDegree v (w i) = 1) ∧
      ∑ i : Fin 2, ramificationIndex v (w i) * residueDegree v (w i) =
        Module.finrank ℚ L := by
  have hnsq : ¬ IsSquare (-1 : ℚ) := fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨hnsq⟩
  let L := QuadraticAlgebra ℚ (-1) 0
  have _ : Module.Finite ℚ L := Module.Finite.of_basis (QuadraticAlgebra.basis (-1 : ℚ) 0)
  have hfinrank : Module.finrank ℚ L = 2 := by
    rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (-1 : ℚ) 0), Fintype.card_fin]
  have hp5 : Nat.Prime 5 := by decide
  let _ : Fact (Nat.Prime 5) := ⟨hp5⟩
  let v : Valuation ℚ ℤᵐ⁰ := Rat.padicValuation 5
  obtain ⟨Γw, _, w₀, hw₀⟩ := exists_valuation_hasExtension (L := L) v
  let σ : L ≃ₐ[ℚ] L := QuadraticAlgebra.starAlgEquiv
  let w₁ : Valuation L Γw := w₀.comap σ.toRingHom
  have hw₁ : v.HasExtension w₁ := by
    refine ⟨Valuation.isEquiv_of_val_le_one fun q ↦ ?_⟩
    change v q ≤ 1 ↔ w₀ (σ (algebraMap ℚ L q)) ≤ 1
    rw [σ.commutes q, Valuation.HasExtension.val_map_le_one_iff v w₀ q]
  let w : Fin 2 → Valuation L Γw := Fin.cases w₀ (fun _ ↦ w₁)
  have hw : ∀ i : Fin 2, v.HasExtension (w i) := fun i ↦ by
    fin_cases i
    · exact hw₀
    · exact hw₁
  let z : L := ⟨2, 1⟩
  have hz0 : z ≠ 0 := fun h ↦ by
    have hre := congrArg QuadraticAlgebra.re h
    norm_num [z] at hre
  have hmul5 : z * σ z = algebraMap ℚ L 5 := by
    dsimp only [z, σ]
    rw [QuadraticAlgebra.starAlgEquiv_apply, QuadraticAlgebra.mul_star]
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← _root_.map_sub]
    congr 1
    norm_num
  have hadd4 : z + σ z = algebraMap ℚ L 4 := by
    dsimp only [z, σ]
    rw [QuadraticAlgebra.starAlgEquiv_apply, QuadraticAlgebra.star_mk]
    change (⟨2 + (2 + 0 * 1), 1 + -1⟩ : L) = algebraMap ℚ L 4
    rw [QuadraticAlgebra.mk_eq_add_smul_omega]
    have him0 : (1 + (-1 : ℚ)) = 0 := by norm_num
    have hre4 : (2 + (2 + 0 * 1 : ℚ)) = 4 := by norm_num
    rw [him0, hre4, zero_smul, add_zero]
  have hv5 : v 5 < 1 := by
    have hv5_eq : v 5 = WithZero.exp (-1 : ℤ) := by
      dsimp only [v]
      rw [← Padic.comap_mulValuation_eq_padicValuation (p := 5), Valuation.comap_apply]
      simp [Padic.mulValuation_toFun]
    rw [hv5_eq]
    exact WithZero.exp_lt_exp.mpr (by decide)
  have hv4 : v 4 = 1 := by
    have hm54 : multiplicity 5 4 = 0 := multiplicity_eq_zero_of_not_dvd (by decide)
    dsimp only [v]
    rw [← Padic.comap_mulValuation_eq_padicValuation (p := 5), Valuation.comap_apply]
    simp [Padic.mulValuation_toFun, hm54]
  have hw5 : w₀ (algebraMap ℚ L 5) < 1 :=
    (Valuation.HasExtension.val_map_lt_one_iff v w₀ 5).mpr hv5
  have hw4 : w₀ (algebraMap ℚ L 4) = 1 :=
    (Valuation.HasExtension.val_map_eq_one_iff v w₀ 4).mpr hv4
  have hnot_equiv : ¬ w₀.IsEquiv w₁ := by
    intro heq
    have hle_iff : w₀ z ≤ 1 ↔ w₀ (σ z) ≤ 1 := by
      simpa [w₁] using heq z 1
    have hlt_iff : w₀ z < 1 ↔ w₀ (σ z) < 1 := by
      simpa [w₁] using heq.lt_one_iff_lt_one (x := z)
    have hmul_lt : w₀ z * w₀ (σ z) < 1 := by
      rw [← map_mul, hmul5]
      exact hw5
    rcases lt_trichotomy (w₀ z) 1 with hz_lt | hz_eq | hz_gt
    · have hsz_lt : w₀ (σ z) < 1 := hlt_iff.mp hz_lt
      have hmax : w₀ (z + σ z) ≤ max (w₀ z) (w₀ (σ z)) := w₀.map_add z (σ z)
      rw [hadd4, hw4] at hmax
      exact (max_lt hz_lt hsz_lt).not_ge hmax
    · have hsz_le : w₀ (σ z) ≤ 1 := hle_iff.mp hz_eq.le
      have hsz_ge : 1 ≤ w₀ (σ z) := not_lt.mp (hlt_iff.not.mp hz_eq.not_lt)
      have hsz_eq : w₀ (σ z) = 1 := le_antisymm hsz_le hsz_ge
      rw [hz_eq, hsz_eq, mul_one] at hmul_lt
      exact lt_irrefl 1 hmul_lt
    · have hsz_gt : 1 < w₀ (σ z) := not_le.mp (hle_iff.not.mp hz_gt.not_ge)
      have h1lt : (1 : Γw) < w₀ z * w₀ (σ z) :=
        calc
          (1 : Γw) = 1 * 1 := (one_mul 1).symm
          _ < w₀ z * 1 := mul_lt_mul_of_pos_right hz_gt zero_lt_one
          _ < w₀ z * w₀ (σ z) := mul_lt_mul_of_pos_left hsz_gt (zero_lt_one.trans hz_gt)
      exact lt_irrefl 1 (h1lt.trans hmul_lt)
  have hne : Pairwise fun i j ↦ ¬ (w i).IsEquiv (w j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hnot_equiv
    · exact fun h ↦ hnot_equiv h.symm
    · exact absurd rfl hij
  have hineq := fundamental_inequality v w hne
  rw [Fin.sum_univ_two, hfinrank] at hineq
  have he0 : 1 ≤ ramificationIndex v (w 0) := ramificationIndex_pos v (w 0)
  have hf0 : 1 ≤ residueDegree v (w 0) := residueDegree_pos v (w 0)
  have he1 : 1 ≤ ramificationIndex v (w 1) := ramificationIndex_pos v (w 1)
  have hf1 : 1 ≤ residueDegree v (w 1) := residueDegree_pos v (w 1)
  have hp0 : 1 ≤ ramificationIndex v (w 0) * residueDegree v (w 0) := Nat.mul_pos he0 hf0
  have hp1 : 1 ≤ ramificationIndex v (w 1) * residueDegree v (w 1) := Nat.mul_pos he1 hf1
  have hprod0 : ramificationIndex v (w 0) * residueDegree v (w 0) = 1 := by omega
  have hprod1 : ramificationIndex v (w 1) * residueDegree v (w 1) = 1 := by omega
  have he0_eq : ramificationIndex v (w 0) = 1 := (mul_eq_one.mp hprod0).1
  have hf0_eq : residueDegree v (w 0) = 1 := (mul_eq_one.mp hprod0).2
  have he1_eq : ramificationIndex v (w 1) = 1 := (mul_eq_one.mp hprod1).1
  have hf1_eq : residueDegree v (w 1) = 1 := (mul_eq_one.mp hprod1).2
  refine ⟨L, inferInstance, inferInstance, inferInstance, v, Γw, inferInstance, w, hw, hne,
    fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact ⟨he0_eq, hf0_eq⟩
    · exact ⟨he1_eq, hf1_eq⟩
  · rw [Fin.sum_univ_two, hfinrank, hprod0, hprod1]

end ApproximationAndFundamentalInequality

end Papers.arxiv_2511_07177
