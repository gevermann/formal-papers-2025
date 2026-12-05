/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithra P, Shushma Rani, R. Venkatesh,
   "Marked multi-colorings and marked chromatic polynomials of hypergraphs and subspace
   arrangements", arXiv:2507.20847 (v2), https://arxiv.org/abs/2507.20847. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2507_20847.ArrangementColoring
public import Papers.arxiv_2507_20847.ArrangementExamples
public import Papers.arxiv_2507_20847.DefsArrangement
public import Papers.arxiv_2507_20847.DefsSeries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parameter-Dependence Examples for Subspace-Arrangement Independence Series (`arXiv:2507.20847v2`)

Formal witnesses illustrating the explicit `q`-dependence of the arrangement independence series
`I_q(𝒜, x)` in Section 6 of `arXiv:2507.20847v2`:

- `zeroHyperplaneMat` (`x₀ = 0` in `ℝ¹`): proves `markedArrIndepSeriesAt` genuinely depends on
  the evaluation parameter `q` (`0 ≠ -1/8` at `t = 1` vs `t = 2`), confirming the remark at
  `main-myversionupdatedoct26.tex:1463`.
- `add3Mat` (`x₀ + x₁ = x₂` in `ℝ³`): proves the `x₀ x₁ x₂`-coefficient of `I_t(𝒜, -x)⁻¹`
  equals `1 - t`, which is `-1 < 0` at `t = 2`, illustrating why Corollary 2 in `v2`
  (`main-myversionupdatedoct26.tex:1694–1704`) requires matching parameter `-q` in
  `I_{-q}(𝒜, -x)^{-q} ≥ 0`.

## Source correspondence

- `main-myversionupdatedoct26.tex` (`arXiv:2507.20847v2`):
  Section 6 (lines 1460–1468 and Corollary 2 lines 1694–1704).
-/

public section

namespace Papers.arxiv_2507_20847

open scoped Finset Polynomial Pointwise
open HyperplaneArrangement MvPowerSeries

/-! ### Parameter-Dependence Witnesses (`t`-Dependence and Mismatched-Exponent Sign Failure) -/

section ParameterDependenceWitnesses

/-- Single hyperplane `x₀ = 0` in `ℝ¹`. -/
def zeroHyperplaneMat : Fin 1 → Σ r : ℕ, Matrix (Fin r) (Fin 1) ℤ :=
  fun _ ↦ ⟨1, Matrix.of fun _ _ ↦ 1⟩

lemma zeroHyperplaneMat_def :
    zeroHyperplaneMat = fun _ ↦ ⟨1, Matrix.of fun _ _ ↦ 1⟩ := by
  rfl

private lemma zeroHyperplaneMat_ne_zero (s : Fin 1) : (zeroHyperplaneMat s).2 ≠ 0 := by
  rw [zeroHyperplaneMat_def]
  intro h0
  have hval := congrFun (congrFun h0 0) 0
  simp at hval

private lemma mem_intMatrixSubspace_zeroHyperplaneMat_iff (K : Type*) [CommRing K]
    (v : Fin 1 → K) :
    v ∈ intMatrixSubspace K (zeroHyperplaneMat 0).2 ↔ v 0 = 0 := by
  rw [zeroHyperplaneMat_def, mem_intMatrixSubspace_iff_forall]
  dsimp only
  simp

private lemma subspaceSupp_zeroHyperplaneMat :
    subspaceSupp (intMatrixSubspace ℝ (zeroHyperplaneMat 0).2) = {0} := by
  rw [zeroHyperplaneMat_def]
  ext j
  rw [Fin.eq_zero j]
  simp only [mem_subspaceSupp_intMatrixSubspace_iff, Finset.mem_singleton, iff_true]
  exact ⟨0, by simp⟩

private lemma markedArrColoringCount_zeroHyperplane_zero (q : ℕ) :
    markedArrColoringCount (ZMod q) zeroHyperplaneMat ∅ ![0] = 1 := by
  rw [markedArrColoringCount_def]
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ↦ Subtype.ext <| funext fun i ↦ by
    rw [Fin.eq_zero i]
    exact (Multiset.card_eq_zero.mp ((isMarkedArrColoring_iff.mp hC₁).2.1 0)).trans
      (Multiset.card_eq_zero.mp ((isMarkedArrColoring_iff.mp hC₂).2.1 0)).symm⟩,
    ⟨⟨fun _ ↦ 0, isMarkedArrColoring_iff.mpr
      ⟨fun _ _ ↦ Multiset.nodup_zero, fun i ↦ by rw [Fin.eq_zero i]; rfl,
        fun s hs ↦ by
          rw [Fin.eq_zero s, subspaceSupp_zeroHyperplaneMat] at hs
          have h0 : (0 : Fin 1) ∈ supp (![0] : Fin 1 → ℕ) := hs (Finset.mem_singleton_self 0)
          simp at h0⟩⟩⟩⟩

private lemma markedArrColoringCount_zeroHyperplane_pos {q k : ℕ} [NeZero q] (hk : 1 ≤ k) :
    markedArrColoringCount (ZMod q) zeroHyperplaneMat ∅ ![k] = (q - 1).choose k := by
  classical
  have hsupp : supp (![k] : Fin 1 → ℕ) = {0} := by ext i; rw [Fin.eq_zero i]; simp; omega
  let e : {C : Fin 1 → Multiset (ZMod q) //
        IsMarkedArrColoring (ZMod q) zeroHyperplaneMat ∅ ![k] C} ≃
      ↥(((Finset.univ : Finset (ZMod q)).erase 0).powersetCard k) :=
    { toFun := fun ⟨C, hC⟩ ↦
        have hC' := isMarkedArrColoring_iff.mp hC
        ⟨⟨C 0, hC'.1 0 (Finset.notMem_empty 0)⟩, Finset.mem_powersetCard.mpr
          ⟨fun a ha ↦ Finset.mem_erase.mpr ⟨fun ha0 ↦ by
              subst ha0
              exact hC'.2.2 0 (by rw [subspaceSupp_zeroHyperplaneMat, hsupp])
                ⟨fun _ ↦ 0, fun j _ ↦ by rw [Fin.eq_zero j]; exact ha,
                  (mem_intMatrixSubspace_zeroHyperplaneMat_iff (ZMod q) _).mpr rfl⟩,
            Finset.mem_univ a⟩, hC'.2.1 0⟩⟩
      invFun := fun ⟨A, hA⟩ ↦
        have hA' := Finset.mem_powersetCard.mp hA
        ⟨fun _ ↦ A.val, isMarkedArrColoring_iff.mpr
          ⟨fun _ _ ↦ A.nodup, fun i ↦ by rw [Fin.eq_zero i]; exact hA'.2,
            fun s _ ⟨x, hx, hxsub⟩ ↦ by
              rw [Fin.eq_zero s, mem_intMatrixSubspace_zeroHyperplaneMat_iff] at hxsub
              have h0mem : (0 : ZMod q) ∈ A := hxsub ▸ hx 0 (by rw [hsupp]; simp)
              exact (Finset.mem_erase.mp (hA'.1 h0mem)).1 rfl⟩⟩
      left_inv := fun ⟨C, _⟩ ↦ Subtype.ext <| funext fun i ↦ by rw [Fin.eq_zero i]
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [markedArrColoringCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card]

theorem markedArrChromaticPoly_zeroHyperplane_zero :
    markedArrChromaticPoly zeroHyperplaneMat ∅ ![0] = 1 := by
  refine markedArrChromaticPoly_eq_of_forall_prime_eval_eq zeroHyperplaneMat_ne_zero ∅ ![0]
    (N₀ := 2) fun q _ _ ↦ ?_
  rw [markedArrColoringCount_zeroHyperplane_zero]; simp

theorem markedArrChromaticPoly_zeroHyperplane_one :
    markedArrChromaticPoly zeroHyperplaneMat ∅ ![1] = Polynomial.X - 1 := by
  refine markedArrChromaticPoly_eq_of_forall_prime_eval_eq zeroHyperplaneMat_ne_zero ∅ ![1]
    (N₀ := 2) fun q _ hq2 ↦ ?_
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [markedArrColoringCount_zeroHyperplane_pos (by decide : 1 ≤ 1), Nat.choose_one_right]
  simp [Nat.cast_sub (by omega : 1 ≤ q)]

theorem markedArrChromaticPoly_zeroHyperplane_two :
    markedArrChromaticPoly zeroHyperplaneMat ∅ ![2] =
      Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 1) * (Polynomial.X - 2) := by
  refine markedArrChromaticPoly_eq_of_forall_prime_eval_eq zeroHyperplaneMat_ne_zero ∅ ![2]
    (N₀ := 3) fun q _ hq3 ↦ ?_
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [markedArrColoringCount_zeroHyperplane_pos (by decide : 1 ≤ 2), Nat.choose_two_right,
    Nat.cast_div (Nat.even_mul_pred_self (q - 1)).two_dvd (by norm_num),
    show q - 1 - 1 = q - 2 by omega]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q)]
  ring

private lemma ring_choose_two_rat (r : ℚ) : Ring.choose r 2 = r * (r - 1) / 2 := by
  rw [Ring.choose_eq_smul, descPochhammer_succ_right, descPochhammer_one,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
  simp [Nat.factorial_two]; ring

private lemma ring_choose_three_rat (r : ℚ) :
    Ring.choose r 3 = r * (r - 1) * (r - 2) / 6 := by
  rw [Ring.choose_eq_smul, descPochhammer_succ_right, descPochhammer_succ_right,
    descPochhammer_one, Polynomial.smeval_mul, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
    Polynomial.smeval_natCast]
  simp only [Nat.factorial, Nat.mul_one, smul_eq_mul]
  norm_num; ring

private lemma coeff_zero_markedArrGenSeries_sub_one_eq_zero {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)}
    (h0 : markedArrChromaticPoly M S 0 = 1) (t : ℚ) :
    MvPowerSeries.constantCoeff (markedArrGenSeries M S t - 1) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, map_sub, coeff_markedArrGenSeries,
    MvPowerSeries.coeff_zero_one]
  change (markedArrChromaticPoly M S 0).eval t - 1 = 0
  rw [h0]; simp

private lemma coeff_sq_monomDeg_two (f : MvPowerSeries (Fin 1) ℚ)
    (hf0 : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.coeff (monomDeg ![2]) (f ^ 2) =
      (MvPowerSeries.coeff (monomDeg ![1]) f) ^ 2 := by
  classical
  rw [sq, sq, MvPowerSeries.coeff_mul]
  let d1 : Fin 1 →₀ ℕ := monomDeg ![1]
  have hmem : (d1, d1) ∈ Finset.antidiagonal (monomDeg ![2]) := by
    rw [Finset.mem_antidiagonal]
    refine Finsupp.ext fun i ↦ ?_
    rw [Fin.eq_zero i]; simp [d1]
  rw [Finset.sum_eq_single (d1, d1)]
  · rintro ⟨a, b⟩ hab hne
    have hsum := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hab) 0
    simp only [Finsupp.coe_add, Pi.add_apply, monomDeg_apply, Matrix.cons_val_zero] at hsum
    have h0 : a = 0 ∨ b = 0 := by
      by_cases ha : a 0 = 0
      · exact Or.inl (Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; exact ha)
      · by_cases hb : b 0 = 0
        · exact Or.inr (Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; exact hb)
        · exfalso; apply hne
          refine Prod.ext (Finsupp.ext fun i ↦ ?_) (Finsupp.ext fun i ↦ ?_) <;>
            (rw [Fin.eq_zero i]; simp only [d1, monomDeg_apply, Matrix.cons_val_zero]; omega)
    rcases h0 with rfl | rfl
    · rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hf0, zero_mul]
    · rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hf0, mul_zero]
  · intro hnot; exact (hnot hmem).elim

/-- The `x₀²`-coefficient of `markedArrIndepSeriesAt zeroHyperplaneMat ∅ t` is
`-(t - 1) / (2 * t ^ 2)`, showing explicit dependence on `t`. -/
theorem coeff_two_markedArrIndepSeriesAt_zeroHyperplane (t : ℚ) (ht : t ≠ 0) :
    MvPowerSeries.coeff (monomDeg ![2]) (markedArrIndepSeriesAt zeroHyperplaneMat ∅ t) =
      -(t - 1) / (2 * t ^ 2) := by
  have h0_eq : (0 : Fin 1 → ℕ) = ![0] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
  have hf0 : MvPowerSeries.constantCoeff (markedArrGenSeries zeroHyperplaneMat ∅ t - 1) = 0 :=
    coeff_zero_markedArrGenSeries_sub_one_eq_zero
      (by rw [h0_eq, markedArrChromaticPoly_zeroHyperplane_zero]) t
  rw [markedArrIndepSeriesAt_def, ← MvPowerSeries.binomialPow_eq_formalBinom_self _ hf0,
    MvPowerSeries.coeff_binomialPow_eq_sum_range hf0, degree_monomDeg,
    show weight ![2] = 2 by simp [weight_def],
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  set f := markedArrGenSeries zeroHyperplaneMat ∅ t - 1
  have hne1 : monomDeg ![1] ≠ 0 := fun h ↦ by have := DFunLike.congr_fun h 0; simp at this
  have hne2 : monomDeg ![2] ≠ 0 := fun h ↦ by have := DFunLike.congr_fun h 0; simp at this
  have hc0 : MvPowerSeries.coeff (monomDeg ![2]) (f ^ 0) = 0 := by
    rw [pow_zero, MvPowerSeries.coeff_one]; simp [hne2]
  have hf1 : MvPowerSeries.coeff (monomDeg ![1]) f = t - 1 := by
    dsimp only [f]
    rw [map_sub, coeff_markedArrGenSeries, MvPowerSeries.coeff_one,
      show (fun i : Fin 1 ↦ monomDeg ![1] i) = ![1] from funext fun i ↦ by rw [Fin.eq_zero i]; simp,
      markedArrChromaticPoly_zeroHyperplane_one]
    simp [hne1]
  have hf2 : MvPowerSeries.coeff (monomDeg ![2]) f = (1 / 2 : ℚ) * (t - 1) * (t - 2) := by
    dsimp only [f]
    rw [map_sub, coeff_markedArrGenSeries, MvPowerSeries.coeff_one,
      show (fun i : Fin 1 ↦ monomDeg ![2] i) = ![2] from funext fun i ↦ by rw [Fin.eq_zero i]; simp,
      markedArrChromaticPoly_zeroHyperplane_two]
    simp [hne2]
  rw [hc0, smul_zero, zero_add, pow_one, smul_eq_mul, smul_eq_mul,
    coeff_sq_monomDeg_two f hf0, hf1, hf2, Ring.choose_one_right, ring_choose_two_rat]
  field_simp [ht]
  ring

/-- `markedArrIndepSeriesAt` is not independent of the evaluation parameter `t`:
at `zeroHyperplaneMat`, `t = 1` gives `x₀²`-coefficient `0` while `t = 2` gives `-1 / 8`. -/
theorem markedArrIndepSeriesAt_zeroHyperplane_one_ne_two :
    markedArrIndepSeriesAt zeroHyperplaneMat ∅ 1 ≠
      markedArrIndepSeriesAt zeroHyperplaneMat ∅ 2 := by
  intro heq
  have hc := congrArg (MvPowerSeries.coeff (monomDeg ![2])) heq
  rw [coeff_two_markedArrIndepSeriesAt_zeroHyperplane 1 (by norm_num),
    coeff_two_markedArrIndepSeriesAt_zeroHyperplane 2 (by norm_num)] at hc
  norm_num at hc

private lemma markedArrColoringCount_add3_of_le_one_of_ne_ones {q : ℕ} [NeZero q]
    {m : Fin 3 → ℕ} (hle : ∀ i, m i ≤ 1) (hne : m ≠ ![1, 1, 1]) :
    markedArrColoringCount (ZMod q) (sumHyperplaneMat 2) ∅ m = q ^ weight m := by
  classical
  have hex0 : ∃ j : Fin 3, m j = 0 := by
    by_contra hall; push Not at hall; apply hne
    funext i; have := hle i; have := hall i
    have hi : m i = 1 := by omega
    fin_cases i <;> exact hi
  obtain ⟨j₀, hj₀⟩ := hex0
  have hnsub : ¬ subspaceSupp (intMatrixSubspace ℝ (sumHyperplaneMat 2 0).2) ⊆ supp m := by
    rw [subspaceSupp_sumHyperplaneMat]
    intro hsub; exact (mem_supp_iff.mp (hsub (Finset.mem_univ j₀))) hj₀
  have hiff : ∀ C : Fin 3 → Multiset (ZMod q),
      IsMarkedArrColoring (ZMod q) (sumHyperplaneMat 2) ∅ m C ↔ ∀ i, (C i).card = m i := by
    intro C
    rw [isMarkedArrColoring_iff]
    refine ⟨fun h ↦ h.2.1, fun hcard ↦ ⟨fun i _ ↦ ?_, hcard, fun s hs ↦ ?_⟩⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((hcard i).symm ▸ hle i) with h0 | h1
      · rw [Multiset.card_eq_zero.mp h0]; exact Multiset.nodup_zero
      · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1; rw [ha]; exact Multiset.nodup_singleton a
    · rw [Fin.eq_zero s] at hs; exact (hnsub hs).elim
  let e : {C : Fin 3 → Multiset (ZMod q) //
        IsMarkedArrColoring (ZMod q) (sumHyperplaneMat 2) ∅ m C} ≃
      ∀ i : Fin 3, {s : Multiset (ZMod q) // s.card = m i} :=
    { toFun := fun ⟨C, hC⟩ i ↦ ⟨C i, (hiff C).mp hC i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, (hiff _).mpr fun i ↦ (f i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [markedArrColoringCount_def, Nat.card_congr e, Nat.card_pi]
  have hcard_i : ∀ i : Fin 3, Nat.card {s : Multiset (ZMod q) // s.card = m i} = q ^ m i := by
    intro i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle i) with h0 | h1
    · rw [h0, pow_zero]
      exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦
        Subtype.ext ((Multiset.card_eq_zero.mp ha).trans (Multiset.card_eq_zero.mp hb).symm)⟩,
        ⟨⟨0, rfl⟩⟩⟩
    · rw [h1, pow_one]
      let e1 : ZMod q ≃ {s : Multiset (ZMod q) // s.card = 1} :=
        { toFun := fun a ↦ ⟨{a}, Multiset.card_singleton a⟩
          invFun := fun ⟨s, hs⟩ ↦ Classical.choose (Multiset.card_eq_one.mp hs)
          left_inv := fun a ↦ Multiset.singleton_inj.mp
            (Classical.choose_spec (Multiset.card_eq_one.mp (Multiset.card_singleton a))).symm
          right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext
            (Classical.choose_spec (Multiset.card_eq_one.mp hs)).symm }
      rw [← Nat.card_congr e1, Nat.card_eq_fintype_card, ZMod.card]
  simp_rw [hcard_i, Finset.prod_pow_eq_pow_sum, weight_def]

private lemma markedArrColoringCount_add3_111 (q : ℕ) [NeZero q] :
    markedArrColoringCount (ZMod q) (sumHyperplaneMat 2) ∅ ![1, 1, 1] = q ^ 2 * (q - 1) := by
  classical
  rw [markedArrColoringCount_sumHyperplane_eq_card_disjoint (n := 2) q
    (m := ![1, 1, 1]) (fun i ↦ by fin_cases i <;> decide)]
  let e : {A : Fin 3 → Finset (ZMod q) //
        (∀ i, (A i).card = (![1, 1, 1] : Fin 3 → ℕ) i) ∧
          Disjoint (∑ i : Fin 2, A i.castSucc) (A (Fin.last 2))} ≃
      {p : (ZMod q × ZMod q) × ZMod q // p.2 ≠ p.1.1 + p.1.2} :=
    { toFun := fun ⟨A, hcard, hdisj⟩ ↦
        let a := Classical.choose (Finset.card_eq_one.mp (hcard 0))
        let b := Classical.choose (Finset.card_eq_one.mp (hcard 1))
        let c := Classical.choose (Finset.card_eq_one.mp (hcard 2))
        have ha : A 0 = {a} := Classical.choose_spec (Finset.card_eq_one.mp (hcard 0))
        have hb : A 1 = {b} := Classical.choose_spec (Finset.card_eq_one.mp (hcard 1))
        have hc : A 2 = {c} := Classical.choose_spec (Finset.card_eq_one.mp (hcard 2))
        have hsum : ∑ i : Fin 2, A i.castSucc = {a + b} := by
          rw [Fin.sum_univ_two]; change A 0 + A 1 = {a + b}
          rw [ha, hb, Finset.singleton_add_singleton]
        ⟨((a, b), c), fun hceq ↦ by
          rw [hsum, show A (Fin.last 2) = {c} from hc] at hdisj
          exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self _)
            (hceq ▸ Finset.mem_singleton_self _)⟩
      invFun := fun ⟨⟨⟨a, b⟩, c⟩, hne⟩ ↦
        ⟨![{a}, {b}, {c}], fun i ↦ by fin_cases i <;> simp, by
          rw [Fin.sum_univ_two]; change Disjoint ({a} + {b} : Finset (ZMod q)) {c}
          rw [Finset.singleton_add_singleton, Finset.disjoint_singleton]; exact hne.symm⟩
      left_inv := fun ⟨A, hcard, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
        have h0 := (Classical.choose_spec (Finset.card_eq_one.mp (hcard 0))).symm
        have h1 := (Classical.choose_spec (Finset.card_eq_one.mp (hcard 1))).symm
        have h2 := (Classical.choose_spec (Finset.card_eq_one.mp (hcard 2))).symm
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      right_inv := fun ⟨⟨⟨a, b⟩, c⟩, _⟩ ↦ Subtype.ext <| Prod.ext
        (Prod.ext
          (Finset.singleton_injective
            (Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton a))).symm)
          (Finset.singleton_injective
            (Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton b))).symm))
        (Finset.singleton_injective
          (Classical.choose_spec (Finset.card_eq_one.mp (Finset.card_singleton c))).symm) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have hcompl : Fintype.card {p : (ZMod q × ZMod q) × ZMod q // p.2 ≠ p.1.1 + p.1.2} =
      Fintype.card ((ZMod q × ZMod q) × ZMod q) -
        Fintype.card {p : (ZMod q × ZMod q) × ZMod q // p.2 = p.1.1 + p.1.2} :=
    Fintype.card_subtype_compl _
  have heq_card : Fintype.card {p : (ZMod q × ZMod q) × ZMod q // p.2 = p.1.1 + p.1.2} =
      q ^ 2 := by
    let e' : (ZMod q × ZMod q) ≃ {p : (ZMod q × ZMod q) × ZMod q // p.2 = p.1.1 + p.1.2} :=
      ⟨fun x ↦ ⟨(x, x.1 + x.2), rfl⟩, fun p ↦ p.1.1, fun _ ↦ rfl,
        fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h.symm)⟩
    rw [← Fintype.card_congr e', Fintype.card_prod, ZMod.card, sq]
  rw [hcompl, heq_card, Fintype.card_prod, Fintype.card_prod, ZMod.card, ← sq, Nat.mul_sub,
    mul_one]

/-- Marked chromatic polynomial of `x₀ + x₁ = x₂` for `m ∈ {0, 1}³ \ {(1, 1, 1)}` is `X ^ |m|`. -/
theorem markedArrChromaticPoly_add3_of_le_one_of_ne_ones {m : Fin 3 → ℕ}
    (hle : ∀ i, m i ≤ 1) (hne : m ≠ ![1, 1, 1]) :
    markedArrChromaticPoly (sumHyperplaneMat 2) ∅ m = Polynomial.X ^ weight m := by
  refine markedArrChromaticPoly_eq_of_forall_prime_eval_eq (sumHyperplaneMat_ne_zero 2) ∅ m
    (N₀ := 2) fun q _ _ ↦ ?_
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [markedArrColoringCount_add3_of_le_one_of_ne_ones hle hne]; simp

/-- Marked chromatic polynomial of `x₀ + x₁ = x₂` at `m = (1, 1, 1)` is `X³ - X²`. -/
theorem markedArrChromaticPoly_add3_111 :
    markedArrChromaticPoly (sumHyperplaneMat 2) ∅ ![1, 1, 1] =
      Polynomial.X ^ 3 - Polynomial.X ^ 2 := by
  refine markedArrChromaticPoly_eq_of_forall_prime_eval_eq (sumHyperplaneMat_ne_zero 2) ∅
    ![1, 1, 1] (N₀ := 2) fun q _ hq2 ↦ ?_
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [markedArrColoringCount_add3_111 q]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
  ring

private lemma negInv_markedArrIndepSeriesAt_eq {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} {S : Finset (Fin n)}
    (h0 : markedArrChromaticPoly M S 0 = 1) (t : ℚ) :
    MvPowerSeries.binomialPow (-1 : ℤ) (markedArrIndepSeriesAt M S t - 1) =
      MvPowerSeries.binomialPow (-t⁻¹) (markedArrGenSeries M S t - 1) := by
  have hf0 : MvPowerSeries.constantCoeff (markedArrGenSeries M S t - 1) = 0 :=
    coeff_zero_markedArrGenSeries_sub_one_eq_zero h0 t
  have hind : markedArrIndepSeriesAt M S t =
      MvPowerSeries.binomialPow t⁻¹ (markedArrGenSeries M S t - 1) := by
    rw [markedArrIndepSeriesAt_def, ← MvPowerSeries.binomialPow_eq_formalBinom_self _ hf0]
  have hh0 : MvPowerSeries.constantCoeff (markedArrIndepSeriesAt M S t - 1) = 0 := by
    rw [hind, map_sub, MvPowerSeries.constantCoeff_binomialPow hf0, map_one, sub_self]
  have hmul1 : MvPowerSeries.binomialPow (-1 : ℤ) (markedArrIndepSeriesAt M S t - 1) *
      markedArrIndepSeriesAt M S t = 1 := by
    have hpos : MvPowerSeries.binomialPow (1 : ℤ) (markedArrIndepSeriesAt M S t - 1) =
        markedArrIndepSeriesAt M S t := by
      rw [MvPowerSeries.binomialPow_one_left hh0]; ring
    conv_lhs => rhs; rw [← hpos]
    exact MvPowerSeries.binomialPow_neg_mul_self (1 : ℤ) hh0
  have hmul2 : markedArrIndepSeriesAt M S t *
      MvPowerSeries.binomialPow (-t⁻¹) (markedArrGenSeries M S t - 1) = 1 := by
    rw [hind]; exact MvPowerSeries.binomialPow_mul_neg_self t⁻¹ hf0
  calc
    MvPowerSeries.binomialPow (-1 : ℤ) (markedArrIndepSeriesAt M S t - 1)
      = MvPowerSeries.binomialPow (-1 : ℤ) (markedArrIndepSeriesAt M S t - 1) * 1 :=
          (mul_one _).symm
    _ = MvPowerSeries.binomialPow (-1 : ℤ) (markedArrIndepSeriesAt M S t - 1) *
          (markedArrIndepSeriesAt M S t *
            MvPowerSeries.binomialPow (-t⁻¹) (markedArrGenSeries M S t - 1)) := by rw [hmul2]
    _ = (MvPowerSeries.binomialPow (-1 : ℤ) (markedArrIndepSeriesAt M S t - 1) *
          markedArrIndepSeriesAt M S t) *
          MvPowerSeries.binomialPow (-t⁻¹) (markedArrGenSeries M S t - 1) := by rw [mul_assoc]
    _ = MvPowerSeries.binomialPow (-t⁻¹) (markedArrGenSeries M S t - 1) := by rw [hmul1, one_mul]

private noncomputable def indDeg (A : Finset (Fin 3)) : Fin 3 →₀ ℕ :=
  monomDeg fun i ↦ if i ∈ A then 1 else 0

private lemma indDeg_univ : indDeg Finset.univ = monomDeg ![1, 1, 1] := by
  ext i; simp only [indDeg, monomDeg_apply, Finset.mem_univ, ↓reduceIte]
  fin_cases i <;> rfl

private lemma coeff_indDeg_add3 (t : ℚ) {A : Finset (Fin 3)} (hAu : A ≠ Finset.univ) :
    MvPowerSeries.coeff (indDeg A) (markedArrGenSeries (sumHyperplaneMat 2) ∅ t - 1) =
      if A = ∅ then 0 else t ^ A.card := by
  by_cases hA0 : A = ∅
  · subst hA0
    have h0 : indDeg ∅ = 0 := by ext i; simp [indDeg]
    rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_markedArrGenSeries_sub_one_eq_zero _ t]
    · simp
    · simpa using markedArrChromaticPoly_add3_of_le_one_of_ne_ones (m := 0)
        (fun _ ↦ Nat.zero_le 1) (fun h ↦ by have := congrFun h 0; simp at this)
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hA0 h).elim), map_sub, coeff_markedArrGenSeries,
      MvPowerSeries.coeff_one]
    have hd0 : indDeg A ≠ 0 := fun h ↦ hA0 (Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      have := DFunLike.congr_fun h i; simp [indDeg, hi] at this)
    rw [ite_eq_right_iff.mpr (fun h ↦ (hd0 h).elim), sub_zero]
    have hle : ∀ i : Fin 3, indDeg A i ≤ 1 := fun i ↦ by
      simp only [indDeg, monomDeg_apply]; split_ifs <;> decide
    have hne : (fun i : Fin 3 ↦ indDeg A i) ≠ ![1, 1, 1] := fun h ↦ hAu
      (Finset.eq_univ_iff_forall.mpr fun i ↦ by
        by_contra hi; have hfi := congrFun h i
        simp [indDeg, hi] at hfi; fin_cases i <;> simp at hfi)
    rw [markedArrChromaticPoly_add3_of_le_one_of_ne_ones hle hne, Polynomial.eval_pow,
      Polynomial.eval_X]
    congr 1
    simp [weight_def, indDeg]

private lemma coeff_mul_indDeg (g h : MvPowerSeries (Fin 3) ℚ) (S : Finset (Fin 3)) :
    MvPowerSeries.coeff (indDeg S) (g * h) =
      ∑ A ∈ S.powerset,
        MvPowerSeries.coeff (indDeg A) g * MvPowerSeries.coeff (indDeg (S \ A)) h := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine (Finset.sum_bij (fun A _ ↦ (indDeg A, indDeg (S \ A))) (fun A hA ↦ ?_)
    (fun A₁ _ A₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [Finset.mem_antidiagonal]
    ext i
    simp only [Finsupp.coe_add, Pi.add_apply, indDeg, monomDeg_apply, Finset.mem_sdiff]
    have hsub := Finset.mem_powerset.mp hA
    by_cases hiA : i ∈ A
    · simp [hiA, hsub hiA]
    · by_cases hiS : i ∈ S <;> simp [hiA, hiS]
  · have h1 := (Prod.mk.inj heq).1
    ext i
    have hi := DFunLike.congr_fun h1 i
    simp only [indDeg, monomDeg_apply] at hi
    by_cases h1i : i ∈ A₁ <;> by_cases h2i : i ∈ A₂ <;> simp_all
  · obtain ⟨a, b⟩ := p
    have hsum := Finset.mem_antidiagonal.mp hp
    refine ⟨a.support, Finset.mem_powerset.mpr fun i hi ↦ ?_, Prod.ext ?_ ?_⟩
    · by_contra hiS
      have hsi := DFunLike.congr_fun hsum i
      simp only [Finsupp.coe_add, Pi.add_apply, indDeg, monomDeg_apply, hiS, ↓reduceIte] at hsi
      have ha0 : a i ≠ 0 := Finsupp.mem_support_iff.mp hi
      omega
    · ext i
      have hsi := DFunLike.congr_fun hsum i
      simp only [Finsupp.coe_add, Pi.add_apply, indDeg, monomDeg_apply] at hsi
      simp only [indDeg, monomDeg_apply, Finsupp.mem_support_iff]
      by_cases hiS : i ∈ S <;> simp only [hiS, ↓reduceIte] at hsi
      · split_ifs with ha <;> omega
      · split_ifs with ha <;> omega
    · ext i
      have hsi := DFunLike.congr_fun hsum i
      simp only [Finsupp.coe_add, Pi.add_apply, indDeg, monomDeg_apply] at hsi
      simp only [indDeg, monomDeg_apply, Finset.mem_sdiff, Finsupp.mem_support_iff]
      by_cases hiS : i ∈ S <;> by_cases ha : a i = 0 <;> simp [hiS, ha] at hsi ⊢ <;> omega

private lemma coeff_sq_indDeg_add3 (t : ℚ) (S : Finset (Fin 3)) :
    MvPowerSeries.coeff (indDeg S)
        ((markedArrGenSeries (sumHyperplaneMat 2) ∅ t - 1) ^ 2) =
      if S.card ≤ 1 then 0 else ((2 ^ S.card - 2 : ℕ) : ℚ) * t ^ S.card := by
  rw [sq, coeff_mul_indDeg]
  have h0u : (∅ : Finset (Fin 3)) ≠ Finset.univ := by decide
  have hterm : ∀ A ∈ S.powerset,
      MvPowerSeries.coeff (indDeg A) (markedArrGenSeries (sumHyperplaneMat 2) ∅ t - 1) *
        MvPowerSeries.coeff (indDeg (S \ A)) (markedArrGenSeries (sumHyperplaneMat 2) ∅ t - 1) =
      if A ≠ ∅ ∧ A ≠ S then t ^ S.card else 0 := fun A hA ↦ by
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    by_cases hA0 : A = ∅
    · subst hA0; rw [coeff_indDeg_add3 t h0u]; simp
    · by_cases hASeq : A = S
      · subst hASeq; rw [Finset.sdiff_self, coeff_indDeg_add3 t h0u]; simp
      · have hAu : A ≠ Finset.univ := fun hu ↦
          hASeq (Finset.Subset.antisymm hAS (hu ▸ Finset.subset_univ _))
        have hSAu : S \ A ≠ Finset.univ := fun hu ↦
          hA0 (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
            (Finset.mem_sdiff.mp (hu ▸ Finset.mem_univ x)).2 hx)
        have hSA0 : S \ A ≠ ∅ := fun h ↦
          hASeq (Finset.Subset.antisymm hAS (Finset.sdiff_eq_empty_iff_subset.mp h))
        rw [coeff_indDeg_add3 t hAu, coeff_indDeg_add3 t hSAu,
          ite_eq_right_iff.mpr (fun h ↦ (hA0 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hSA0 h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h ⟨hA0, hASeq⟩).elim), ← pow_add,
          add_comm, Finset.card_sdiff_add_card_eq_card hAS]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  by_cases hS1 : S.card ≤ 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hS1).elim)]
    have hempty : (S.powerset.filter fun A ↦ A ≠ ∅ ∧ A ≠ S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A hA ⟨hA0, hAS⟩
      have hsub := Finset.mem_powerset.mp hA
      have hpos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA0)
      have hlt : A.card < S.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hAS⟩)
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hS1 h).elim)]
    have hSne : S ≠ ∅ := fun h ↦ hS1 (by rw [h]; simp)
    have hfilt : S.powerset.filter (fun A ↦ A ≠ ∅ ∧ A ≠ S) = (S.powerset.erase ∅).erase S := by
      ext A; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hSne, Finset.mem_powerset_self S⟩),
      Finset.card_erase_of_mem (Finset.empty_mem_powerset S), Finset.card_powerset]
    rfl

private lemma coeff_cube_111_add3 (t : ℚ) :
    MvPowerSeries.coeff (monomDeg ![1, 1, 1])
        ((markedArrGenSeries (sumHyperplaneMat 2) ∅ t - 1) ^ 3) =
      6 * t ^ 3 := by
  rw [← indDeg_univ, pow_succ, coeff_mul_indDeg]
  have h0u : (∅ : Finset (Fin 3)) ≠ Finset.univ := by decide
  have hterm : ∀ A ∈ (Finset.univ : Finset (Fin 3)).powerset,
      MvPowerSeries.coeff (indDeg A) ((markedArrGenSeries (sumHyperplaneMat 2) ∅ t - 1) ^ 2) *
        MvPowerSeries.coeff (indDeg (Finset.univ \ A))
          (markedArrGenSeries (sumHyperplaneMat 2) ∅ t - 1) =
      if A.card = 2 then 2 * t ^ 3 else 0 := fun A _ ↦ by
    rw [coeff_sq_indDeg_add3 t A]
    by_cases hA2 : A.card = 2
    · have hA1 : ¬ A.card ≤ 1 := by omega
      have hAc_card : (Finset.univ \ A).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
          Fintype.card_fin, hA2]
      have hAc0 : Finset.univ \ A ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
      have hAcu : Finset.univ \ A ≠ Finset.univ := fun h ↦ by
        have := congrArg Finset.card h; simp [hAc_card] at this
      rw [ite_eq_right_iff.mpr (fun h ↦ (hA1 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hA2).elim),
        coeff_indDeg_add3 t hAcu, ite_eq_right_iff.mpr (fun h ↦ (hAc0 h).elim),
        hA2, hAc_card]
      norm_num; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hA2 h).elim)]
      have hle3 : A.card ≤ 3 := le_trans (Finset.card_le_univ A) (by simp)
      rcases (by omega : A.card ≤ 1 ∨ A.card = 3) with h1 | h3
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), zero_mul]
      · have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by simp [h3])
        rw [hAu, Finset.sdiff_self, coeff_indDeg_add3 t h0u]
        simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset (Fin 3)).powerset.filter fun A ↦ A.card = 2).card = 3 := by
    decide
  rw [hcard]; norm_num; ring

/-- For every nonzero `t : ℚ`, the `x₀ x₁ x₂`-coefficient of `I(𝒜, -x; t)⁻¹` for the hyperplane
`x₀ + x₁ = x₂` equals `1 - t`. -/
theorem coeff_111_negInv_markedArrIndepSeriesAt_add3 (t : ℚ) (ht : t ≠ 0) :
    MvPowerSeries.coeff (monomDeg ![1, 1, 1])
        (evalNegX (MvPowerSeries.binomialPow (-1 : ℤ)
          (markedArrIndepSeriesAt (sumHyperplaneMat 2) ∅ t - 1))) =
      1 - t := by
  have hpoly0 : markedArrChromaticPoly (sumHyperplaneMat 2) ∅ 0 = 1 := by
    simpa using markedArrChromaticPoly_add3_of_le_one_of_ne_ones (m := 0)
      (fun _ ↦ Nat.zero_le 1) (fun h ↦ by have := congrFun h 0; simp at this)
  have hf0 : MvPowerSeries.constantCoeff
      (markedArrGenSeries (sumHyperplaneMat 2) ∅ t - 1) = 0 :=
    coeff_zero_markedArrGenSeries_sub_one_eq_zero hpoly0 t
  rw [coeff_evalNegX, negInv_markedArrIndepSeriesAt_eq hpoly0 t,
    MvPowerSeries.coeff_binomialPow_eq_sum_range hf0, degree_monomDeg,
    show weight ![1, 1, 1] = 3 by simp [weight_def, Fin.sum_univ_three],
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  set f := markedArrGenSeries (sumHyperplaneMat 2) ∅ t - 1
  have hne : monomDeg ![1, 1, 1] ≠ 0 := fun h ↦ by have := DFunLike.congr_fun h 0; simp at this
  have hc0 : MvPowerSeries.coeff (monomDeg ![1, 1, 1]) (f ^ 0) = 0 := by
    rw [pow_zero, MvPowerSeries.coeff_one]; simp [hne]
  have hc1 : MvPowerSeries.coeff (monomDeg ![1, 1, 1]) (f ^ 1) = t ^ 3 - t ^ 2 := by
    rw [pow_one]
    dsimp only [f]
    rw [map_sub, coeff_markedArrGenSeries, MvPowerSeries.coeff_one,
      show (fun i : Fin 3 ↦ monomDeg ![1, 1, 1] i) = ![1, 1, 1] from funext fun _ ↦ by simp,
      markedArrChromaticPoly_add3_111]
    simp [hne]
  have hc2 : MvPowerSeries.coeff (monomDeg ![1, 1, 1]) (f ^ 2) = 6 * t ^ 3 := by
    rw [← indDeg_univ, coeff_sq_indDeg_add3 t Finset.univ]
    norm_num
  rw [hc0, smul_zero, zero_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hc1, hc2, coeff_cube_111_add3 t, Ring.choose_one_right, ring_choose_two_rat,
    ring_choose_three_rat]
  field_simp [ht]
  ring

/-- Mismatched-parameter nonnegativity failure (`I₂(𝒜, -x)⁻¹` vs `v2` Corollary 2
`I_{-q}(𝒜, -x)^{-q} ≥ 0`): for the hyperplane `x₀ + x₁ = x₂` at `t = 2`, the
`x₀ x₁ x₂`-coefficient of `I₂(𝒜, -x)⁻¹` is `-1 < 0`. -/
theorem not_seriesNonneg_negInv_markedArrIndepSeriesAt_add3_two :
    ¬ SeriesNonneg (evalNegX (MvPowerSeries.binomialPow (-1 : ℤ)
      (markedArrIndepSeriesAt (sumHyperplaneMat 2) ∅ 2 - 1))) := by
  intro hnn
  have h0 := (seriesNonneg_iff.mp hnn) (monomDeg ![1, 1, 1])
  rw [coeff_111_negInv_markedArrIndepSeriesAt_add3 2 (by norm_num)] at h0
  norm_num at h0

end ParameterDependenceWitnesses

end Papers.arxiv_2507_20847
