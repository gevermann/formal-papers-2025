module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Greenfeld, Terence Tao, "Some
   variants of the periodic tiling conjecture", arXiv:2505.06757,
   https://arxiv.org/abs/2505.06757. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.Polynomial
public import Papers.arxiv_2505_06757.CleaningRange

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Asymptotic Moments on Equidistributed Cosets (`arXiv:2505.06757v1`)

This module formalizes Lemma 8.5 (`\label{first-second}`, `ptc_variants.tex:923-944`) of Rachel
Greenfeld and Terence Tao, *Some variants of the periodic tiling conjecture* (`arXiv:2505.06757v1`):

* `tendsto_first_moment_equidistributed`: asymptotic first moment $1/2$.
* `tendsto_second_moment_equidistributed`: asymptotic second moment $1/3$.
* `tendsto_cross_moment_equidistributed`: asymptotic cross moment $1/4$ for distinct directions.

All declarations in this module hold under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06757

open Filter Topology
open scoped Polynomial

/-! ### 1. Uniform 1D Polynomial Equidistribution and 2D Box Averages -/

private lemma exists_bound_of_continuous_periodic_one {ψ : ℝ → ℝ}
    (hcont : Continuous ψ) (hper : Function.Periodic ψ 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, |ψ x| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun x ↦ ?_⟩
  have hmem : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hEq : ψ x = ψ (Int.fract x) := by
    have h := (hper.int_mul (-⌊x⌋) x).symm
    simpa [Int.fract, sub_eq_add_neg, Int.cast_neg] using h
  rw [hEq]
  exact (Real.norm_eq_abs _ ▸ hC (Int.fract x) hmem).trans (le_max_left _ _)

lemma poly_comp_linear_props (P : ℝ[X]) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (P.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).natDegree = P.natDegree ∧
    (P.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).leadingCoeff =
      P.leadingCoeff * a ^ P.natDegree := by
  set L : ℝ[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  have h1deg : (Polynomial.C a * Polynomial.X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X]
  have hLdeg : L.natDegree = 1 := by
    dsimp only [L]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [h1deg, Polynomial.natDegree_C]; omega), h1deg]
  have hLlc : L.leadingCoeff = a := by
    rw [Polynomial.leadingCoeff, hLdeg, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (by omega), add_zero]
  refine ⟨by rw [Polynomial.natDegree_comp, hLdeg, mul_one], ?_⟩
  rw [Polynomial.leadingCoeff_comp (by rw [hLdeg]; norm_num), hLlc]

private lemma tendsto_uniform_poly_pos_avg (Q : ℝ[X]) (hQdeg : 1 ≤ Q.natDegree)
    (hQirr : Irrational Q.leadingCoeff) {A : ℕ} (hA : 0 < A)
    {ψ : ℝ → ℝ} (hcont : Continuous ψ) (hper : Function.Periodic ψ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ c : ℤ,
      |(L : ℝ)⁻¹ * (∑ t ∈ Finset.range L, ψ (Q.eval ((((A : ℤ) * (t : ℤ) + c : ℤ) : ℝ)))) -
        ∫ x in (0 : ℝ)..1, ψ x| < ε := by
  obtain ⟨M, hM1, hM⟩ := exists_bound_of_continuous_periodic_one hcont hper
  set I : ℝ := ∫ x in (0 : ℝ)..1, ψ x
  have hI_le : |I| ≤ M := by
    have h1 : ‖∫ x in (0 : ℝ)..1, ψ x‖ ≤ M * |(1 : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ by
        rw [Real.norm_eq_abs]; exact hM x
    simpa [I, Real.norm_eq_abs] using h1
  have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hA_neg_ne : (-(A : ℝ)) ≠ 0 := neg_ne_zero.mpr hA_ne
  let Qpos : Fin A → ℝ[X] := fun r ↦
    Q.comp (Polynomial.C (A : ℝ) * Polynomial.X + Polynomial.C (r.1 : ℝ))
  let Qneg : Fin A → ℝ[X] := fun r ↦
    Q.comp (Polynomial.C (-(A : ℝ)) * Polynomial.X + Polynomial.C (r.1 : ℝ))
  have hwd_pos : ∀ r : Fin A, Real.IsWellDistributedModOne (fun n : ℕ ↦ (Qpos r).eval (n : ℝ)) :=
    fun r ↦ (Real.isWellDistributedModOne_polynomial_eval_iff (Qpos r)).mpr <| by
      have hp := poly_comp_linear_props Q hA_ne (r.1 : ℝ)
      refine ⟨(Qpos r).natDegree, hp.1 ▸ hQdeg, ?_⟩
      rw [← Polynomial.leadingCoeff, hp.2, ← Nat.cast_pow]
      exact hQirr.mul_natCast (pow_ne_zero Q.natDegree hA.ne')
  have hwd_neg : ∀ r : Fin A, Real.IsWellDistributedModOne (fun n : ℕ ↦ (Qneg r).eval (n : ℝ)) :=
    fun r ↦ (Real.isWellDistributedModOne_polynomial_eval_iff (Qneg r)).mpr <| by
      have hp := poly_comp_linear_props Q hA_neg_ne (r.1 : ℝ)
      refine ⟨(Qneg r).natDegree, hp.1 ▸ hQdeg, ?_⟩
      rw [← Polynomial.leadingCoeff, hp.2,
        show (-(A : ℝ)) ^ Q.natDegree = (((-(A : ℤ)) ^ Q.natDegree : ℤ) : ℝ) by push_cast; rfl]
      exact hQirr.mul_intCast
        (pow_ne_zero Q.natDegree (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hA.ne')))
  have hbound_seq : ∀ (s : ℕ → ℝ), Real.IsWellDistributedModOne s →
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ L ≥ N₀, ∀ m : ℕ,
        |(L : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 L, ψ (s (n + m))) - I| < ε / 4 := by
    intro s hs
    have ht := (Real.isWellDistributedModOne_iff_forall_periodic s).mp hs ψ hcont hper
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht) (ε / 4) (by linarith)
    refine ⟨max N₁ 1, lt_of_lt_of_le Nat.one_pos (le_max_right _ _), fun L hL m ↦ ?_⟩
    have hL1 := hN₁ L ((le_max_left N₁ 1).trans hL)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hL1
    have hbdd : BddAbove (Set.range fun k : ℕ ↦
        |(L : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 L, ψ (s (n + k))) - I|) := by
      refine ⟨M + |I|, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hsum : |(L : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 L, ψ (s (n + k))| ≤ M := by
        rw [abs_mul, abs_inv, Nat.abs_cast]
        have hLpos : (0 : ℝ) < L :=
          Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos ((le_max_right _ _).trans hL))
        calc (L : ℝ)⁻¹ * |∑ n ∈ Finset.Icc 1 L, ψ (s (n + k))|
            ≤ (L : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 L, M :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ hM _)) (by positivity)
          _ = M := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
                inv_mul_cancel_left₀ hLpos.ne']
      exact (abs_sub _ _).trans (add_le_add hsum le_rfl)
    exact lt_of_le_of_lt (le_ciSup hbdd m) hL1
  choose Npos hNpos_pos hNpos using fun r : Fin A ↦ hbound_seq _ (hwd_pos r)
  choose Nneg hNneg_pos hNneg using fun r : Fin A ↦ hbound_seq _ (hwd_neg r)
  let L₁ : ℕ := max 1 (Finset.univ.sup fun r : Fin A ↦ max (Npos r) (Nneg r))
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hL₁_pos_r : ∀ r : Fin A, Npos r ≤ L₁ := fun r ↦
    (le_max_left _ _).trans ((Finset.le_sup (f := fun r : Fin A ↦ max (Npos r) (Nneg r))
      (Finset.mem_univ r)).trans (le_max_right _ _))
  have hL₁_neg_r : ∀ r : Fin A, Nneg r ≤ L₁ := fun r ↦
    (le_max_right _ _).trans ((Finset.le_sup (f := fun r : Fin A ↦ max (Npos r) (Nneg r))
      (Finset.mem_univ r)).trans (le_max_right _ _))
  let L₀ : ℕ := max L₁ (Nat.ceil ((8 * ((L₁ : ℝ) + 1) * (2 * M)) / ε) + 1)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le hL₁_pos (le_max_left _ _)
  have hblock (f : ℕ → ℝ) (hf : ∀ L ≥ L₁, ∀ m : ℕ,
      |(L : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 L, ψ (f (n + m))) - I| < ε / 4) (K m : ℕ) :
      |∑ n ∈ Finset.Icc 1 K, (ψ (f (n + m)) - I)| ≤
        (K : ℝ) * (ε / 4) + (L₁ : ℝ) * (2 * M) := by
    by_cases hK : L₁ ≤ K
    · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_lt_of_le hL₁_pos hK)
      have hb := hf K hK m
      have hrew : ∑ n ∈ Finset.Icc 1 K, (ψ (f (n + m)) - I) =
          (K : ℝ) * ((K : ℝ)⁻¹ * (∑ n ∈ Finset.Icc 1 K, ψ (f (n + m))) - I) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, mul_sub, mul_inv_cancel_left₀ hKpos.ne']
      rw [hrew, abs_mul, abs_of_pos hKpos]
      exact (mul_le_mul_of_nonneg_left hb.le hKpos.le).trans
        (le_add_of_nonneg_right (by positivity))
    · push Not at hK
      have h1 : |∑ n ∈ Finset.Icc 1 K, (ψ (f (n + m)) - I)| ≤ (K : ℝ) * (2 * M) := by
        calc |∑ n ∈ Finset.Icc 1 K, (ψ (f (n + m)) - I)|
            ≤ ∑ _n ∈ Finset.Icc 1 K, (2 * M) := (Finset.abs_sum_le_sum_abs _ _).trans <|
              Finset.sum_le_sum fun n _ ↦
                (abs_sub _ _).trans (by linarith [hM (f (n + m)), hI_le])
          _ = (K : ℝ) * (2 * M) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have h2 : (K : ℝ) * (2 * M) ≤ (L₁ : ℝ) * (2 * M) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hK.le) (by positivity)
      exact (h1.trans h2).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨L₀, hL₀_pos, fun L hL c ↦ ?_⟩
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (lt_of_lt_of_le hL₀_pos hL)
  set q : ℤ := c / (A : ℤ)
  set rInt : ℤ := c % (A : ℤ)
  have hr_nonneg : 0 ≤ rInt := Int.emod_nonneg c (Int.natCast_ne_zero.mpr hA.ne')
  have hr_lt : rInt < A := Int.emod_lt_of_pos c (Int.natCast_pos.mpr hA)
  let r : Fin A := ⟨rInt.toNat, by omega⟩
  have hr_cast : (r.1 : ℤ) = rInt := Int.toNat_of_nonneg hr_nonneg
  have hc_eq : c = (A : ℤ) * q + (r.1 : ℤ) := by
    rw [hr_cast]; exact (Int.mul_ediv_add_emod c (A : ℤ)).symm
  have hpos_blk := hblock (fun n ↦ (Qpos r).eval (n : ℝ))
    (fun K hK m ↦ hNpos r K ((hL₁_pos_r r).trans hK) m)
  have hneg_blk := hblock (fun n ↦ (Qneg r).eval (n : ℝ))
    (fun K hK m ↦ hNneg r K ((hL₁_neg_r r).trans hK) m)
  let term : ℕ → ℝ := fun t ↦ ψ (Q.eval ((((A : ℤ) * (t : ℤ) + c : ℤ) : ℝ))) - I
  have hterm_le (t : ℕ) : |term t| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith [hM (Q.eval ((((A : ℤ) * (t : ℤ) + c : ℤ) : ℝ))), hI_le])
  have htot_eq :
      (L : ℝ)⁻¹ * (∑ t ∈ Finset.range L, ψ (Q.eval ((((A : ℤ) * (t : ℤ) + c : ℤ) : ℝ)))) - I =
        (L : ℝ)⁻¹ * ∑ t ∈ Finset.range L, term t := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hL_pos.ne']
  have hsum_bound : |∑ t ∈ Finset.range L, term t| ≤
      (L : ℝ) * (ε / 4) + (2 * (L₁ : ℝ) + 1) * (2 * M) := by
    by_cases hq1 : 1 ≤ q
    · have heq : ∑ t ∈ Finset.range L, term t =
          ∑ n ∈ Finset.Icc 1 L, (ψ ((Qpos r).eval ((n + (q - 1).toNat : ℕ) : ℝ)) - I) := by
        refine Finset.sum_bij (fun t _ ↦ t + 1)
          (fun t ht ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun n hn ↦ ⟨n - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
            by have := Finset.mem_Icc.mp hn; omega⟩)
          (fun t _ ↦ ?_)
        dsimp only [term, Qpos]; rw [Polynomial.eval_comp, hc_eq]
        congr 3; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]; push_cast
        have hq' : ((q - 1).toNat : ℝ) = (q : ℝ) - 1 := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hq']; ring
      rw [heq]; exact (hpos_blk L (q - 1).toNat).trans (by nlinarith)
    · by_cases hq2 : q + (L : ℤ) ≤ 0
      · have heq : ∑ t ∈ Finset.range L, term t =
            ∑ n ∈ Finset.Icc 1 L, (ψ ((Qneg r).eval ((n + (-(q + L)).toNat : ℕ) : ℝ)) - I) := by
          refine Finset.sum_bij (fun t _ ↦ L - t)
            (fun t ht ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp ht; omega, by omega⟩)
            (fun t₁ ht₁ t₂ ht₂ h ↦ by
              have := Finset.mem_range.mp ht₁; have := Finset.mem_range.mp ht₂; omega)
            (fun n hn ↦ ⟨L - n, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
              by have := Finset.mem_Icc.mp hn; omega⟩)
            (fun t ht ↦ ?_)
          have htL : t < L := Finset.mem_range.mp ht
          dsimp only [term, Qneg]; rw [Polynomial.eval_comp, hc_eq]
          congr 3; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]; push_cast; rw [Nat.cast_sub htL.le]
          have hq' : ((-(q + (L : ℤ))).toNat : ℝ) = -(q : ℝ) - (L : ℝ) := by
            have := Int.toNat_of_nonneg (by omega : 0 ≤ -(q + (L : ℤ)))
            have h1 : ((-(q + (L : ℤ))).toNat : ℤ) = -q - (L : ℤ) := by omega
            exact_mod_cast h1
          rw [hq']; ring
        rw [heq]; exact (hneg_blk L (-(q + L)).toNat).trans (by nlinarith)
      · let t₀ : ℕ := (-q).toNat
        have ht₀_eq : (t₀ : ℤ) = -q := Int.toNat_of_nonneg (by omega)
        have ht₀_lt : t₀ < L := by omega
        let Kpos : ℕ := L - t₀ - 1
        have hsplit : ∑ t ∈ Finset.range L, term t =
            (∑ t ∈ Finset.range t₀, term t) + term t₀ +
              ∑ k ∈ Finset.range Kpos, term (t₀ + 1 + k) := by
          have hL_eq : L = (t₀ + 1) + Kpos := by omega
          rw [hL_eq, Finset.sum_range_add, Finset.sum_range_succ]
        have hneg_part : ∑ t ∈ Finset.range t₀, term t =
            ∑ n ∈ Finset.Icc 1 t₀, (ψ ((Qneg r).eval ((n + 0 : ℕ) : ℝ)) - I) := by
          refine Finset.sum_bij (fun t _ ↦ t₀ - t)
            (fun t ht ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp ht; omega, by omega⟩)
            (fun t₁ ht₁ t₂ ht₂ h ↦ by
              have := Finset.mem_range.mp ht₁; have := Finset.mem_range.mp ht₂; omega)
            (fun n hn ↦ ⟨t₀ - n, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
              by have := Finset.mem_Icc.mp hn; omega⟩)
            (fun t ht ↦ ?_)
          have ht' : t < t₀ := Finset.mem_range.mp ht
          dsimp only [term, Qneg]; rw [Polynomial.eval_comp, hc_eq]
          congr 3; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]; push_cast; rw [Nat.cast_sub ht'.le]
          have hqR : (q : ℝ) = -(t₀ : ℝ) := by exact_mod_cast (by omega : q = -(t₀ : ℤ))
          rw [hqR]; ring
        have hpos_part : ∑ k ∈ Finset.range Kpos, term (t₀ + 1 + k) =
            ∑ n ∈ Finset.Icc 1 Kpos, (ψ ((Qpos r).eval ((n + 0 : ℕ) : ℝ)) - I) := by
          refine Finset.sum_bij (fun k _ ↦ k + 1)
            (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun n hn ↦ ⟨n - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
              by have := Finset.mem_Icc.mp hn; omega⟩)
            (fun k _ ↦ ?_)
          dsimp only [term, Qpos]; rw [Polynomial.eval_comp, hc_eq]
          congr 3; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]; push_cast
          have hqR : (q : ℝ) = -(t₀ : ℝ) := by exact_mod_cast (by omega : q = -(t₀ : ℤ))
          rw [hqR]; ring
        rw [hsplit, hneg_part, hpos_part]
        have hb1 := hneg_blk t₀ 0
        have hb2 := hterm_le t₀
        have hb3 := hpos_blk Kpos 0
        have hcard : (t₀ : ℝ) + (Kpos : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast (by omega : t₀ + Kpos ≤ L)
        have hmul_le : ((t₀ : ℝ) + (Kpos : ℝ)) * (ε / 4) ≤ (L : ℝ) * (ε / 4) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        have htri : |(∑ n ∈ Finset.Icc 1 t₀, (ψ ((Qneg r).eval ((n + 0 : ℕ) : ℝ)) - I)) +
            term t₀ + ∑ n ∈ Finset.Icc 1 Kpos, (ψ ((Qpos r).eval ((n + 0 : ℕ) : ℝ)) - I)| ≤
            |∑ n ∈ Finset.Icc 1 t₀, (ψ ((Qneg r).eval ((n + 0 : ℕ) : ℝ)) - I)| + |term t₀| +
              |∑ n ∈ Finset.Icc 1 Kpos, (ψ ((Qpos r).eval ((n + 0 : ℕ) : ℝ)) - I)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        linarith
  rw [htot_eq, abs_mul, abs_inv, Nat.abs_cast]
  have hL_big : (8 * ((L₁ : ℝ) + 1) * (2 * M)) / ε < (L : ℝ) := by
    have h1 : Nat.ceil ((8 * ((L₁ : ℝ) + 1) * (2 * M)) / ε) + 1 ≤ L :=
      (le_max_right _ _).trans hL
    have h2 : (8 * ((L₁ : ℝ) + 1) * (2 * M)) / ε ≤
        (Nat.ceil ((8 * ((L₁ : ℝ) + 1) * (2 * M)) / ε) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((8 * ((L₁ : ℝ) + 1) * (2 * M)) / ε) : ℝ) + 1 ≤ (L : ℝ) := by
      exact_mod_cast h1
    linarith
  have htail : (L : ℝ)⁻¹ * ((2 * (L₁ : ℝ) + 1) * (2 * M)) < ε / 2 := by
    rw [inv_mul_lt_iff₀ hL_pos]
    have h4 : 8 * ((L₁ : ℝ) + 1) * (2 * M) < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_big
    nlinarith
  calc (L : ℝ)⁻¹ * |∑ t ∈ Finset.range L, term t|
      ≤ (L : ℝ)⁻¹ * ((L : ℝ) * (ε / 4) + (2 * (L₁ : ℝ) + 1) * (2 * M)) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = ε / 4 + (L : ℝ)⁻¹ * ((2 * (L₁ : ℝ) + 1) * (2 * M)) := by
        rw [mul_add, inv_mul_cancel_left₀ hL_pos.ne']
    _ < ε := by linarith

private lemma tendsto_uniform_poly_int_avg (P : ℝ[X]) (hdeg : 1 ≤ P.natDegree)
    (hirr : Irrational P.leadingCoeff) {a : ℤ} (ha : a ≠ 0)
    {ψ : ℝ → ℝ} (hcont : Continuous ψ) (hper : Function.Periodic ψ 1) :
    ∀ ε > 0, ∃ L₀ : ℕ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ c : ℤ,
      |(L : ℝ)⁻¹ * (∑ t ∈ Finset.range L, ψ (P.eval (((a * (t : ℤ) + c : ℤ) : ℝ)))) -
        ∫ x in (0 : ℝ)..1, ψ x| < ε := by
  intro ε hε
  rcases Int.natAbs_eq a with ha_pos | ha_neg
  · obtain ⟨L₀, hL₀, hspec⟩ :=
      tendsto_uniform_poly_pos_avg P hdeg hirr (Int.natAbs_pos.mpr ha) hcont hper hε
    refine ⟨L₀, hL₀, fun L hL c ↦ ?_⟩
    have := hspec L hL c
    rwa [← ha_pos] at this
  · let Q : ℝ[X] := P.comp (Polynomial.C (-1 : ℝ) * Polynomial.X + Polynomial.C 0)
    have hQ := poly_comp_linear_props P (by norm_num : (-1 : ℝ) ≠ 0) 0
    have hQirr : Irrational Q.leadingCoeff := by
      rw [hQ.2, show (-1 : ℝ) ^ P.natDegree = ((((-1 : ℤ) ^ P.natDegree) : ℤ) : ℝ) by
        push_cast; rfl]
      exact hirr.mul_intCast (pow_ne_zero P.natDegree (by decide))
    obtain ⟨L₀, hL₀, hspec⟩ :=
      tendsto_uniform_poly_pos_avg Q (hQ.1 ▸ hdeg) hQirr (Int.natAbs_pos.mpr ha) hcont hper hε
    refine ⟨L₀, hL₀, fun L hL c ↦ ?_⟩
    have hspec' := hspec L hL (-c)
    have hsum_eq : ∑ t ∈ Finset.range L, ψ (P.eval (((a * (t : ℤ) + c : ℤ) : ℝ))) =
        ∑ t ∈ Finset.range L, ψ (Q.eval ((((a.natAbs : ℤ) * (t : ℤ) + -c : ℤ) : ℝ))) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [Q]; rw [Polynomial.eval_comp]
      congr 2; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, add_zero]
      nth_rw 1 [ha_neg]; push_cast; ring
    rwa [hsum_eq]

/-- Shifting a bounded function on `{1..N} × {1..N}` by `s ∈ ℤ × ℤ` changes the box sum by at
most `2 * M * (|s.1| + |s.2|) * N`. -/
private lemma abs_boxSum_shift_sub_le (F : ℤ × ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ z, |F z| ≤ M) (s : ℤ × ℤ) (N : ℕ) :
    |∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N, F ((h₁ : ℤ) + s.1, (h₂ : ℤ) + s.2) -
      ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N, F (h₁, h₂)| ≤
      2 * M * ((s.1.natAbs : ℝ) + (s.2.natAbs : ℝ)) * (N : ℝ) := by
  let B : Finset (ℤ × ℤ) := (Finset.Icc (1 : ℤ) N) ×ˢ (Finset.Icc (1 : ℤ) N)
  let B' : Finset (ℤ × ℤ) := B.image (fun z ↦ z + s)
  have hsum_box (G : ℤ × ℤ → ℝ) :
      ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N, G (h₁, h₂) = ∑ z ∈ B, G z := by
    rw [Finset.sum_product]
    refine Finset.sum_bij (fun h₁ _ ↦ (h₁ : ℤ))
      (fun h₁ hh ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hh; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun z hz ↦ ⟨z.toNat, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hz; omega),
        by have := Finset.mem_Icc.mp hz; omega⟩)
      (fun h₁ _ ↦ Finset.sum_bij (fun h₂ _ ↦ (h₂ : ℤ))
        (fun h₂ hh ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hh; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun z hz ↦ ⟨z.toNat, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hz; omega),
          by have := Finset.mem_Icc.mp hz; omega⟩)
        (fun _ _ ↦ rfl))
  have hsum2 : ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N, F ((h₁ : ℤ) + s.1, (h₂ : ℤ) + s.2) =
      ∑ z ∈ B', F z := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    exact hsum_box (fun z ↦ F (z + s))
  rw [hsum_box F, hsum2]
  have hdiff : ∑ z ∈ B', F z - ∑ z ∈ B, F z =
      ∑ z ∈ B' \ B, F z - ∑ z ∈ B \ B', F z := by
    have h1 := Finset.sum_sdiff (s₁ := B' ∩ B) (s₂ := B') Finset.inter_subset_left (f := F)
    have h2 := Finset.sum_sdiff (s₁ := B' ∩ B) (s₂ := B) Finset.inter_subset_right (f := F)
    rw [Finset.sdiff_inter_self_left] at h1
    rw [Finset.sdiff_inter_self_right] at h2
    linarith
  have hcard_sdiff : ∀ (u : ℤ × ℤ),
      (B.filter fun z ↦ z + u ∉ B).card ≤ (u.1.natAbs + u.2.natAbs) * N := by
    intro u
    let S₁ : Finset (ℤ × ℤ) :=
      ((Finset.Icc (1 : ℤ) N).filter fun a ↦ a + u.1 ∉ Finset.Icc (1 : ℤ) N) ×ˢ
        Finset.Icc (1 : ℤ) N
    let S₂ : Finset (ℤ × ℤ) :=
      Finset.Icc (1 : ℤ) N ×ˢ
        ((Finset.Icc (1 : ℤ) N).filter fun b ↦ b + u.2 ∉ Finset.Icc (1 : ℤ) N)
    have hsub : B.filter (fun z ↦ z + u ∉ B) ⊆ S₁ ∪ S₂ := by
      intro z hz
      rw [Finset.mem_filter] at hz
      have hmem := Finset.mem_product.mp hz.1
      by_cases h1 : z.1 + u.1 ∈ Finset.Icc (1 : ℤ) N
      · by_cases h2 : z.2 + u.2 ∈ Finset.Icc (1 : ℤ) N
        · exact absurd (Finset.mem_product.mpr ⟨h1, h2⟩) hz.2
        · exact Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨hmem.1, Finset.mem_filter.mpr ⟨hmem.2, h2⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hmem.1, h1⟩, hmem.2⟩)
    have h1d : ∀ k : ℤ,
        ((Finset.Icc (1 : ℤ) N).filter fun a ↦ a + k ∉ Finset.Icc (1 : ℤ) N).card ≤ k.natAbs := by
      intro k
      by_cases hk : 0 ≤ k
      · have hsub1 : (Finset.Icc (1 : ℤ) N).filter (fun a ↦ a + k ∉ Finset.Icc (1 : ℤ) N) ⊆
            Finset.Icc ((N : ℤ) + 1 - k) N := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢; omega
        refine (Finset.card_le_card hsub1).trans ?_
        rw [Int.card_Icc]; omega
      · have hsub1 : (Finset.Icc (1 : ℤ) N).filter (fun a ↦ a + k ∉ Finset.Icc (1 : ℤ) N) ⊆
            Finset.Icc (1 : ℤ) (-k) := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢; omega
        refine (Finset.card_le_card hsub1).trans ?_
        rw [Int.card_Icc]; omega
    have hIccN : (Finset.Icc (1 : ℤ) N).card = N := by rw [Int.card_Icc]; omega
    calc (B.filter fun z ↦ z + u ∉ B).card
        ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
      _ = ((Finset.Icc (1 : ℤ) N).filter fun a ↦ a + u.1 ∉ Finset.Icc (1 : ℤ) N).card * N +
          N * ((Finset.Icc (1 : ℤ) N).filter fun b ↦ b + u.2 ∉ Finset.Icc (1 : ℤ) N).card := by
            simp [S₁, S₂, Finset.card_product, hIccN]
      _ ≤ u.1.natAbs * N + N * u.2.natAbs :=
            add_le_add (Nat.mul_le_mul_right N (h1d u.1)) (Nat.mul_le_mul_left N (h1d u.2))
      _ = (u.1.natAbs + u.2.natAbs) * N := by ring
  have hc1 : (B' \ B).card ≤ (s.1.natAbs + s.2.natAbs) * N := by
    have hsub : B' \ B ⊆ (B.filter fun z ↦ z + s ∉ B).image (fun z ↦ z + s) := by
      intro w hw
      rw [Finset.mem_sdiff, Finset.mem_image] at hw
      rcases hw.1 with ⟨z, hz, rfl⟩
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hw.2⟩, rfl⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hcard_sdiff s)
  have hc2 : (B \ B').card ≤ (s.1.natAbs + s.2.natAbs) * N := by
    have hsub : B \ B' ⊆ B.filter fun z ↦ z + (-s) ∉ B := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      refine Finset.mem_filter.mpr ⟨hz.1, fun hmem ↦ hz.2 ?_⟩
      exact Finset.mem_image.mpr ⟨z + (-s), hmem, by abel⟩
    have h1 := (Finset.card_le_card hsub).trans (hcard_sdiff (-s))
    simpa [Int.natAbs_neg] using h1
  rw [hdiff]
  calc |∑ z ∈ B' \ B, F z - ∑ z ∈ B \ B', F z|
      ≤ |∑ z ∈ B' \ B, F z| + |∑ z ∈ B \ B', F z| := abs_sub _ _
    _ ≤ ((B' \ B).card : ℝ) * M + ((B \ B').card : ℝ) * M := by
        have hb (S : Finset (ℤ × ℤ)) : |∑ z ∈ S, F z| ≤ (S.card : ℝ) * M :=
          (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum fun z _ ↦ hF z).trans (by simp)
        exact add_le_add (hb _) (hb _)
    _ ≤ (((s.1.natAbs + s.2.natAbs) * N : ℕ) : ℝ) * M +
        (((s.1.natAbs + s.2.natAbs) * N : ℕ) : ℝ) * M :=
        add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) hM)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hc2) hM)
    _ = 2 * M * ((s.1.natAbs : ℝ) + (s.2.natAbs : ℝ)) * (N : ℝ) := by push_cast; ring

/-- Key 2D averaging lemma: if `g₁ : ℤ × ℤ → ℝ` is bounded, `v`-invariant, and has box average
`L₁`, while `w₀ ∧ v ≠ 0` and `P₀` has degree `≥ 1` with irrational leading coefficient, then the
2D box average of `ψ₀(P₀(w₀ ∧ (m h + k))) * g₁(h)` converges to `(∫_0^1 ψ₀) * L₁`. -/
private lemma tendsto_box_avg_prod_periodic {w₀ v : ℤ × ℤ} (hwv : wedge w₀ v ≠ 0)
    (P₀ : ℝ[X]) (hdeg : 1 ≤ P₀.natDegree) (hirr : Irrational P₀.leadingCoeff)
    {m : ℕ} (hm : 0 < m) (k : ℤ × ℤ)
    {ψ₀ : ℝ → ℝ} (hcont : Continuous ψ₀) (hper : Function.Periodic ψ₀ 1)
    {g₁ : ℤ × ℤ → ℝ} {M₁ : ℝ} (hM₁ : 0 < M₁) (hg₁_bd : ∀ h, |g₁ h| ≤ M₁)
    (hg₁_inv : ∀ h : ℤ × ℤ, g₁ (h + v) = g₁ h) {L₁ : ℝ}
    (hg₁_lim : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N, g₁ ((h₁ : ℤ), (h₂ : ℤ)))
      Filter.atTop (nhds L₁)) :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
        ψ₀ (P₀.eval ((wedge w₀ ((m : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)) + k) : ℤ) : ℝ)) *
          g₁ ((h₁ : ℤ), (h₂ : ℤ)))
      Filter.atTop (nhds ((∫ x in (0 : ℝ)..1, ψ₀ x) * L₁)) := by
  obtain ⟨M₀, hM₀1, hM₀⟩ := exists_bound_of_continuous_periodic_one hcont hper
  set I₀ : ℝ := ∫ x in (0 : ℝ)..1, ψ₀ x
  have hg₁_tinv : ∀ (t : ℕ) (h : ℤ × ℤ), g₁ (h + (t : ℤ) • v) = g₁ h := fun t h ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show h + ((t + 1 : ℕ) : ℤ) • v = (h + (t : ℤ) • v) + v by
        push_cast; rw [add_smul, one_smul]; abel, hg₁_inv, ih]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ha_ne : (m : ℤ) * wedge w₀ v ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr hm.ne') hwv
  obtain ⟨L, hL_pos, hL_spec⟩ :=
    tendsto_uniform_poly_int_avg P₀ hdeg hirr ha_ne hcont hper (ε / (3 * M₁)) (by positivity)
  have hL_use := hL_spec L le_rfl
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hg₁_lim.const_mul I₀)) (ε / 3) (by linarith)
  let C : ℝ := 2 * (M₀ * M₁) * (L : ℝ) * ((v.1.natAbs : ℝ) + (v.2.natAbs : ℝ))
  let N₂ : ℕ := max 1 (Nat.ceil (3 * C / ε) + 1)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
    ((le_max_right N₁ N₂).trans hN)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN2R : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  let F : ℤ × ℤ → ℝ := fun h ↦ ψ₀ (P₀.eval ((wedge w₀ ((m : ℤ) • h + k) : ℤ) : ℝ)) * g₁ h
  have hF_bd (h : ℤ × ℤ) : |F h| ≤ M₀ * M₁ := by
    dsimp only [F]; rw [abs_mul]
    exact mul_le_mul (hM₀ _) (hg₁_bd h) (abs_nonneg _) (by positivity)
  let A_N : ℝ := ((N : ℝ) ^ 2)⁻¹ *
    ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N, F ((h₁ : ℤ), (h₂ : ℤ))
  let B_N : ℝ := (L : ℝ)⁻¹ * ∑ t ∈ Finset.range L, ((N : ℝ) ^ 2)⁻¹ *
    ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N, F (((h₁ : ℤ), (h₂ : ℤ)) + (t : ℤ) • v)
  have hAB : |A_N - B_N| ≤ C / (N : ℝ) := by
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    have hdiff : B_N - A_N = (L : ℝ)⁻¹ * ∑ t ∈ Finset.range L, ((N : ℝ) ^ 2)⁻¹ *
        (∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
          F ((h₁ : ℤ) + ((t : ℤ) • v).1, (h₂ : ℤ) + ((t : ℤ) • v).2) -
          ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N, F ((h₁ : ℤ), (h₂ : ℤ))) := by
      simp only [B_N, A_N, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, inv_mul_cancel_left₀ hL_ne]
      rfl
    rw [abs_sub_comm, hdiff, abs_mul, abs_inv, Nat.abs_cast]
    calc (L : ℝ)⁻¹ * |∑ t ∈ Finset.range L, ((N : ℝ) ^ 2)⁻¹ *
          (∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
            F ((h₁ : ℤ) + ((t : ℤ) • v).1, (h₂ : ℤ) + ((t : ℤ) • v).2) -
            ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N, F ((h₁ : ℤ), (h₂ : ℤ)))|
        ≤ (L : ℝ)⁻¹ * ∑ t ∈ Finset.range L, C / (N : ℝ) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun t ht ↦ ?_) (by positivity)
          rw [abs_mul, abs_inv, abs_of_pos hN2R]
          have hs := abs_boxSum_shift_sub_le F (by positivity) hF_bd ((t : ℤ) • v) N
          have htL : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_range.mp ht).le
          have hna1 : (((t : ℤ) • v).1.natAbs : ℝ) = (t : ℝ) * (v.1.natAbs : ℝ) := by
            simp [Int.natAbs_mul]
          have hna2 : (((t : ℤ) • v).2.natAbs : ℝ) = (t : ℝ) * (v.2.natAbs : ℝ) := by
            simp [Int.natAbs_mul]
          calc ((N : ℝ) ^ 2)⁻¹ * |∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
                F ((h₁ : ℤ) + ((t : ℤ) • v).1, (h₂ : ℤ) + ((t : ℤ) • v).2) -
                ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N, F ((h₁ : ℤ), (h₂ : ℤ))|
              ≤ ((N : ℝ) ^ 2)⁻¹ * (2 * (M₀ * M₁) *
                  (((t : ℤ) • v).1.natAbs + ((t : ℤ) • v).2.natAbs) * (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hs (by positivity)
            _ ≤ ((N : ℝ) ^ 2)⁻¹ * (C * (N : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [hna1, hna2]; dsimp only [C]
                have htv : (t : ℝ) * ((v.1.natAbs : ℝ) + (v.2.natAbs : ℝ)) ≤
                    (L : ℝ) * ((v.1.natAbs : ℝ) + (v.2.natAbs : ℝ)) :=
                  mul_le_mul_of_nonneg_right htL (by positivity)
                have h1 :
                    2 * (M₀ * M₁) * ((t : ℝ) * (v.1.natAbs : ℝ) + (t : ℝ) * (v.2.natAbs : ℝ)) ≤
                    2 * (M₀ * M₁) * (L : ℝ) * ((v.1.natAbs : ℝ) + (v.2.natAbs : ℝ)) := by
                  have hM01 : 0 ≤ 2 * (M₀ * M₁) := by positivity
                  calc 2 * (M₀ * M₁) *
                        ((t : ℝ) * (v.1.natAbs : ℝ) + (t : ℝ) * (v.2.natAbs : ℝ))
                      = 2 * (M₀ * M₁) *
                          ((t : ℝ) * ((v.1.natAbs : ℝ) + (v.2.natAbs : ℝ))) := by ring
                    _ ≤ 2 * (M₀ * M₁) *
                          ((L : ℝ) * ((v.1.natAbs : ℝ) + (v.2.natAbs : ℝ))) :=
                        mul_le_mul_of_nonneg_left htv hM01
                    _ = 2 * (M₀ * M₁) * (L : ℝ) * ((v.1.natAbs : ℝ) + (v.2.natAbs : ℝ)) := by ring
                exact mul_le_mul_of_nonneg_right h1 hNR.le
            _ = C / (N : ℝ) := by field_simp [hNR.ne']
      _ = C / (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hL_ne]
  have hAB_lt : |A_N - B_N| < ε / 3 := by
    have hN_big : 3 * C / ε < (N : ℝ) := by
      have h1 : Nat.ceil (3 * C / ε) + 1 ≤ N :=
        (le_max_right _ _).trans ((le_max_right N₁ N₂).trans hN)
      have h2 : 3 * C / ε ≤ (Nat.ceil (3 * C / ε) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (3 * C / ε) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
      linarith
    have hCN : C / (N : ℝ) < ε / 3 := by
      rw [div_lt_iff₀ hNR]; have := (div_lt_iff₀ hε).mp hN_big; linarith
    exact lt_of_le_of_lt hAB hCN
  let C_N : ℝ := I₀ * (((N : ℝ) ^ 2)⁻¹ *
    ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N, g₁ ((h₁ : ℤ), (h₂ : ℤ)))
  have hBC : |B_N - C_N| ≤ ε / 3 := by
    have hB_swap : B_N - C_N = ((N : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
        ((L : ℝ)⁻¹ * (∑ t ∈ Finset.range L,
          ψ₀ (P₀.eval ((((m : ℤ) * wedge w₀ v * (t : ℤ) +
            wedge w₀ ((m : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)) + k) : ℤ) : ℝ)))) - I₀) *
          g₁ ((h₁ : ℤ), (h₂ : ℤ)) := by
      have hB_eq : B_N = ((N : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
          ((L : ℝ)⁻¹ * (∑ t ∈ Finset.range L,
            ψ₀ (P₀.eval ((((m : ℤ) * wedge w₀ v * (t : ℤ) +
              wedge w₀ ((m : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)) + k) : ℤ) : ℝ))))) *
            g₁ ((h₁ : ℤ), (h₂ : ℤ)) := by
        dsimp only [B_N]
        rw [← Finset.mul_sum, mul_left_comm]
        congr 1
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
        rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [F]; rw [hg₁_tinv t ((h₁ : ℤ), (h₂ : ℤ))]
        congr 2; congr 1
        have hw_eq : wedge w₀ ((m : ℤ) • (((h₁ : ℤ), (h₂ : ℤ)) + (t : ℤ) • v) + k) =
            (m : ℤ) * wedge w₀ v * (t : ℤ) + wedge w₀ ((m : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)) + k) := by
          simp only [wedge_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul]; ring
        rw [hw_eq]
      rw [hB_eq]; dsimp only [C_N]
      rw [← mul_assoc, mul_comm I₀ (((N : ℝ) ^ 2)⁻¹), mul_assoc, ← mul_sub]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h₂ _ ↦ by ring
    rw [hB_swap, abs_mul, abs_inv, abs_of_pos hN2R]
    calc ((N : ℝ) ^ 2)⁻¹ * |∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
          ((L : ℝ)⁻¹ * (∑ t ∈ Finset.range L,
            ψ₀ (P₀.eval ((((m : ℤ) * wedge w₀ v * (t : ℤ) +
              wedge w₀ ((m : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)) + k) : ℤ) : ℝ)))) - I₀) *
            g₁ ((h₁ : ℤ), (h₂ : ℤ))|
        ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _h₁ ∈ Finset.Icc 1 N, ∑ _h₂ ∈ Finset.Icc 1 N, (ε / 3) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun h₁ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
              Finset.sum_le_sum fun h₂ _ ↦ ?_) (by positivity)
          rw [abs_mul]
          calc |(L : ℝ)⁻¹ * _ - I₀| * |g₁ ((h₁ : ℤ), (h₂ : ℤ))|
              ≤ (ε / (3 * M₁)) * M₁ := mul_le_mul (hL_use _).le (hg₁_bd _) (abs_nonneg _)
                (by positivity)
            _ = ε / 3 := by field_simp [hM₁.ne']
      _ = ε / 3 := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp [hNR.ne']
  have hCL : |C_N - I₀ * L₁| < ε / 3 := by
    have := hN₁ N ((le_max_left N₁ N₂).trans hN)
    simpa [C_N, Real.dist_eq] using this
  rw [Real.dist_eq]
  change |A_N - I₀ * L₁| < ε
  calc |A_N - I₀ * L₁|
      ≤ |A_N - B_N| + |B_N - C_N| + |C_N - I₀ * L₁| := by
        have h1 := abs_sub_le A_N B_N (I₀ * L₁)
        have h2 := abs_sub_le B_N C_N (I₀ * L₁)
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### 2. Continuous `1`-Periodic Trapezoid Sandwiches for `Int.fract` -/

private noncomputable def trapLo (δ : ℝ) (x : ℝ) : ℝ :=
  min (Int.fract x) ((1 - Int.fract x) / δ)

private noncomputable def trapHi (δ : ℝ) (x : ℝ) : ℝ :=
  max (Int.fract x) (1 - Int.fract x / δ)

private lemma trapLo_periodic (δ : ℝ) : Function.Periodic (trapLo δ) 1 := fun x ↦ by
  simp [trapLo, Int.fract_add_one]

private lemma trapHi_periodic (δ : ℝ) : Function.Periodic (trapHi δ) 1 := fun x ↦ by
  simp [trapHi, Int.fract_add_one]

private lemma trapLo_bounds {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ trapLo δ x ∧ trapLo δ x ≤ Int.fract x ∧ trapLo δ x ≤ 1 := by
  have h0 := Int.fract_nonneg x; have h1 := Int.fract_lt_one x
  exact ⟨le_min h0 (div_nonneg (by linarith) hδ.le), min_le_left _ _,
    (min_le_left _ _).trans h1.le⟩

private lemma trapHi_bounds {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ trapHi δ x ∧ Int.fract x ≤ trapHi δ x ∧ trapHi δ x ≤ 1 := by
  have h0 := Int.fract_nonneg x; have h1 := Int.fract_lt_one x
  exact ⟨h0.trans (le_max_left _ _), le_max_left _ _,
    max_le h1.le (by have : 0 ≤ Int.fract x / δ := div_nonneg h0 hδ.le; linarith)⟩

private lemma continuous_of_periodic_one_Icc {f : ℝ → ℝ} (hper : Function.Periodic f 1)
    (hIcc : ContinuousOn f (Set.Icc 0 1)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hshift : ∀ y : ℝ, f y = f (y - ⌊x⌋) := fun y ↦ by
    have := hper.int_mul (-⌊x⌋) y; simpa [sub_eq_add_neg] using this.symm
  have hmem : x - ⌊x⌋ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  by_cases h0 : x - ⌊x⌋ = 0
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, ?_⟩
    · have hleft : ContinuousWithinAt (fun y : ℝ ↦ f (y - ((⌊x⌋ : ℝ) - 1))) (Set.Iic x) x := by
        let g : ℝ → ℝ := fun y ↦ y - ((⌊x⌋ : ℝ) - 1)
        have hgx : g x = 1 := by dsimp only [g]; linarith
        have hcomp : ContinuousWithinAt f (Set.Icc 0 1) (g x) :=
          hgx.symm ▸ hIcc 1 ⟨by norm_num, le_rfl⟩
        have hmaps : Set.MapsTo g (Set.Icc (x - 1) x) (Set.Icc 0 1) := by
          intro y hy; dsimp only [g]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have h1 : ContinuousWithinAt (f ∘ g) (Set.Icc (x - 1) x) x :=
          hcomp.comp (continuous_id.sub continuous_const).continuousWithinAt hmaps
        exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith))
      exact hleft.congr (fun y _ ↦ by
        have := hper.int_mul (-(⌊x⌋ - 1)) y; simpa [sub_eq_add_neg] using this.symm)
        (by have := hper.int_mul (-(⌊x⌋ - 1)) x; simpa [sub_eq_add_neg] using this.symm)
    · have hright : ContinuousWithinAt (fun y : ℝ ↦ f (y - ⌊x⌋)) (Set.Ici x) x := by
        let g : ℝ → ℝ := fun y ↦ y - (⌊x⌋ : ℝ)
        have hgx : g x = 0 := h0
        have hcomp : ContinuousWithinAt f (Set.Icc 0 1) (g x) :=
          hgx.symm ▸ hIcc 0 ⟨le_rfl, by norm_num⟩
        have hmaps : Set.MapsTo g (Set.Icc x (x + 1)) (Set.Icc 0 1) := by
          intro y hy; dsimp only [g]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have h1 : ContinuousWithinAt (f ∘ g) (Set.Icc x (x + 1)) x :=
          hcomp.comp (continuous_id.sub continuous_const).continuousWithinAt hmaps
        exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith))
      exact hright.congr (fun y _ ↦ hshift y) (hshift x)
  · have hopen : x - ⌊x⌋ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), hmem.2⟩
    let g : ℝ → ℝ := fun y ↦ y - (⌊x⌋ : ℝ)
    have hcont_at : ContinuousAt f (g x) := hIcc.continuousAt (Icc_mem_nhds hopen.1 hopen.2)
    have h1 : ContinuousAt (f ∘ g) x :=
      hcont_at.comp (continuous_id.sub continuous_const).continuousAt
    exact h1.congr (Filter.Eventually.of_forall fun y ↦ (hshift y).symm)

private lemma continuous_trapLo {δ : ℝ} (hδ : 0 < δ) : Continuous (trapLo δ) := by
  refine continuous_of_periodic_one_Icc (trapLo_periodic δ) ?_
  have hbase : ContinuousOn (fun t : ℝ ↦ min t ((1 - t) / δ)) (Set.Icc 0 1) :=
    (continuous_id.min ((continuous_const.sub continuous_id).div_const δ)).continuousOn
  refine hbase.congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp [trapLo, hδ.le]
  · rw [trapLo, Int.fract_eq_self.mpr ⟨ht.1, hlt⟩]

private lemma continuous_trapHi {δ : ℝ} (hδ : 0 < δ) : Continuous (trapHi δ) := by
  refine continuous_of_periodic_one_Icc (trapHi_periodic δ) ?_
  have hbase : ContinuousOn (fun t : ℝ ↦ max t (1 - t / δ)) (Set.Icc 0 1) :=
    (continuous_id.max (continuous_const.sub (continuous_id.div_const δ))).continuousOn
  refine hbase.congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp [trapHi, hδ.le]
  · rw [trapHi, Int.fract_eq_self.mpr ⟨ht.1, hlt⟩]

private lemma trapLo_le_unit_of_addCircle_eq {δ u x : ℝ} (hδ : 0 < δ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (heq : (u : UnitAddCircle) = (x : UnitAddCircle)) :
    trapLo δ x ≤ u ∧ u ≤ trapHi δ x := by
  have hfr : u = Int.fract x ∨ (Int.fract x = 0 ∧ u = 1) := by
    have hsub : x - u ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      (QuotientAddGroup.eq_iff_sub_mem.mp heq.symm)
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hsub
    have hxu : u = x + (-z : ℤ) := by
      rw [zsmul_eq_mul, mul_one] at hz; push_cast; linarith
    have hf : Int.fract u = Int.fract x := by rw [hxu, Int.fract_add_intCast]
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · right; rw [Int.fract_one] at hf; exact ⟨hf.symm, rfl⟩
    · left; rwa [Int.fract_eq_self.mpr ⟨hu.1, hlt⟩] at hf
  rcases hfr with rfl | ⟨h0, rfl⟩
  · exact ⟨(trapLo_bounds hδ x).2.1, (trapHi_bounds hδ x).2.1⟩
  · exact ⟨by simp [trapLo, h0, hδ.le], by simp [trapHi, h0]⟩

private lemma integral_trapLo_ge {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ^ 2 / 2 ≤ ∫ x in (0 : ℝ)..1, trapLo δ x := by
  have h1 : ∫ x in (0 : ℝ)..1, trapLo δ x =
      (∫ x in (0 : ℝ)..(1 - δ), trapLo δ x) + ∫ x in (1 - δ)..1, trapLo δ x :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_trapLo hδ).intervalIntegrable 0 (1 - δ))
      ((continuous_trapLo hδ).intervalIntegrable (1 - δ) 1)).symm
  have h2 : 0 ≤ ∫ x in (1 - δ)..1, trapLo δ x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ (trapLo_bounds hδ x).1
  have h3 : ∫ x in (0 : ℝ)..(1 - δ), trapLo δ x = (1 - δ) ^ 2 / 2 := by
    have hcongr : Set.EqOn (trapLo δ) (fun x ↦ x) (Set.uIcc 0 (1 - δ)) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 1 - δ)] at hx
      have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1, by linarith [hx.2]⟩
      rw [trapLo, hfr, min_eq_left]
      have : 1 ≤ (1 - x) / δ := (one_le_div hδ).mpr (by linarith [hx.2])
      linarith [hx.2]
    rw [intervalIntegral.integral_congr hcongr]
    rw [integral_id]; ring
  linarith

private lemma integral_trapHi_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∫ x in (0 : ℝ)..1, trapHi δ x ≤ 1 / 2 + δ := by
  have h1 : ∫ x in (0 : ℝ)..1, trapHi δ x =
      (∫ x in (0 : ℝ)..δ, trapHi δ x) + ∫ x in δ..1, trapHi δ x :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_trapHi hδ).intervalIntegrable 0 δ)
      ((continuous_trapHi hδ).intervalIntegrable δ 1)).symm
  have h2 : ∫ x in (0 : ℝ)..δ, trapHi δ x ≤ δ := by
    have h : ∫ x in (0 : ℝ)..δ, trapHi δ x ≤ ∫ _ in (0 : ℝ)..δ, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hδ.le
        ((continuous_trapHi hδ).intervalIntegrable 0 δ)
        (continuous_const.intervalIntegrable 0 δ)
        (fun x _ ↦ (trapHi_bounds hδ x).2.2)
    simpa using h
  have h3 : ∫ x in δ..1, trapHi δ x ≤ (1 - δ ^ 2) / 2 := by
    have h : ∫ x in δ..1, trapHi δ x ≤ ∫ x in δ..1, x :=
      intervalIntegral.integral_mono_on hδ1.le
        ((continuous_trapHi hδ).intervalIntegrable δ 1)
        (continuous_id.intervalIntegrable δ 1) fun x hx ↦ by
          rcases eq_or_lt_of_le hx.2 with rfl | hlt
          · simp [trapHi]
          · rw [trapHi, Int.fract_eq_self.mpr ⟨by linarith [hx.1], hlt⟩, max_eq_left]
            have : 1 ≤ x / δ := (one_le_div hδ).mpr hx.1
            linarith [hx.1]
    have hid : ∫ x in δ..1, x = (1 - δ ^ 2) / 2 := by
      simp [integral_id]
    linarith
  nlinarith

private lemma integral_trapLo_sq_ge {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ^ 3 / 3 ≤ ∫ x in (0 : ℝ)..1, (trapLo δ x) ^ 2 := by
  have hc : Continuous (fun x ↦ (trapLo δ x) ^ 2) := (continuous_trapLo hδ).pow 2
  have h1 : ∫ x in (0 : ℝ)..1, (trapLo δ x) ^ 2 =
      (∫ x in (0 : ℝ)..(1 - δ), (trapLo δ x) ^ 2) + ∫ x in (1 - δ)..1, (trapLo δ x) ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 - δ))
      (hc.intervalIntegrable (1 - δ) 1)).symm
  have h2 : 0 ≤ ∫ x in (1 - δ)..1, (trapLo δ x) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ sq_nonneg _
  have h3 : ∫ x in (0 : ℝ)..(1 - δ), (trapLo δ x) ^ 2 = (1 - δ) ^ 3 / 3 := by
    have hcongr : Set.EqOn (fun x ↦ (trapLo δ x) ^ 2) (fun x ↦ x ^ 2) (Set.uIcc 0 (1 - δ)) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 1 - δ)] at hx
      have hfr : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1, by linarith [hx.2]⟩
      dsimp only; rw [trapLo, hfr, min_eq_left]
      have : 1 ≤ (1 - x) / δ := (one_le_div hδ).mpr (by linarith [hx.2])
      linarith [hx.2]
    rw [intervalIntegral.integral_congr hcongr]
    rw [integral_pow]; ring
  linarith

private lemma integral_trapHi_sq_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∫ x in (0 : ℝ)..1, (trapHi δ x) ^ 2 ≤ 1 / 3 + δ := by
  have hc : Continuous (fun x ↦ (trapHi δ x) ^ 2) := (continuous_trapHi hδ).pow 2
  have h1 : ∫ x in (0 : ℝ)..1, (trapHi δ x) ^ 2 =
      (∫ x in (0 : ℝ)..δ, (trapHi δ x) ^ 2) + ∫ x in δ..1, (trapHi δ x) ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 δ)
      (hc.intervalIntegrable δ 1)).symm
  have h2 : ∫ x in (0 : ℝ)..δ, (trapHi δ x) ^ 2 ≤ δ := by
    have h : ∫ x in (0 : ℝ)..δ, (trapHi δ x) ^ 2 ≤ ∫ _ in (0 : ℝ)..δ, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hδ.le (hc.intervalIntegrable 0 δ)
        (continuous_const.intervalIntegrable 0 δ)
        fun x _ ↦ by nlinarith [(trapHi_bounds hδ x).1, (trapHi_bounds hδ x).2.2]
    simpa using h
  have h3 : ∫ x in δ..1, (trapHi δ x) ^ 2 ≤ (1 - δ ^ 3) / 3 := by
    have h : ∫ x in δ..1, (trapHi δ x) ^ 2 ≤ ∫ x in δ..1, x ^ 2 :=
      intervalIntegral.integral_mono_on hδ1.le (hc.intervalIntegrable δ 1)
        ((continuous_pow 2).intervalIntegrable δ 1) fun x hx ↦ by
          have hle : trapHi δ x ≤ x := by
            rcases eq_or_lt_of_le hx.2 with rfl | hlt
            · simp [trapHi]
            · rw [trapHi, Int.fract_eq_self.mpr ⟨by linarith [hx.1], hlt⟩, max_eq_left]
              have : 1 ≤ x / δ := (one_le_div hδ).mpr hx.1
              linarith [hx.1]
          nlinarith [(trapHi_bounds hδ x).1, hx.1]
    have hsq : ∫ x in δ..1, x ^ 2 = (1 - δ ^ 3) / 3 := by rw [integral_pow]; ring
    linarith
  have : 0 ≤ δ ^ 3 := by positivity
  linarith

private lemma tendsto_of_sandwich {u : ℕ → ℝ} {L : ℝ}
    (hsand : ∀ ε > 0, ∃ (lo hi : ℕ → ℝ) (Llo Lhi : ℝ),
      L - ε ≤ Llo ∧ Lhi ≤ L + ε ∧
      (∀ N, lo N ≤ u N ∧ u N ≤ hi N) ∧
      Filter.Tendsto lo Filter.atTop (nhds Llo) ∧
      Filter.Tendsto hi Filter.atTop (nhds Lhi)) :
    Filter.Tendsto u Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨lo, hi, Llo, Lhi, hLlo, hLhi, hle, tlo, thi⟩ := hsand (ε / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp tlo) (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp thi) (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := hN₁ N ((le_max_left _ _).trans hN)
  have h2 := hN₂ N ((le_max_right _ _).trans hN)
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [abs_lt] at h1 h2 ⊢
  exact ⟨by linarith [(hle N).1], by linarith [(hle N).2]⟩

/-! ### 3. Lemma 8.5: First, Second, and Cross Moments -/

private lemma tendsto_box_avg_one :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ _h₁ ∈ Finset.Icc 1 N, ∑ _h₂ ∈ Finset.Icc 1 N, (1 : ℝ)) Filter.atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  field_simp [hN0]

lemma coset_eval_eq_wedge {q : ℕ} {w₀ x₀ x'₀ : ℤ × ℤ} (hw₀ : IsPrimitivePlanar w₀)
    {φw : BoundedFun (ℤ × ℤ) ℝ} {P : ℝ[X]}
    (heval : ∀ n m : ℤ, ((φw (x₀ + n • ((q : ℤ) • w₀) + m • ((q : ℤ) • dualVec w₀)) : ℝ) :
      UnitAddCircle) = ((P.eval (m : ℝ) : ℝ) : UnitAddCircle))
    (k : ℤ × ℤ) (hx'₀ : x'₀ = x₀ + (q : ℤ) • k) (m : ℕ) (h : ℤ × ℤ) :
    ((φw (x'₀ + ((m * q : ℕ) : ℤ) • h) : ℝ) : UnitAddCircle) =
      ((P.eval ((wedge w₀ ((m : ℤ) • h + k) : ℤ) : ℝ) : ℝ) : UnitAddCircle) := by
  set y : ℤ × ℤ := (m : ℤ) • h + k
  have hy_decomp := planar_cramer hw₀ y
  have hpt : x'₀ + ((m * q : ℕ) : ℤ) • h =
      x₀ + (-wedge (dualVec w₀) y) • ((q : ℤ) • w₀) + (wedge w₀ y) • ((q : ℤ) • dualVec w₀) := by
    rw [hx'₀]
    have h1 : x₀ + (q : ℤ) • k + ((m * q : ℕ) : ℤ) • h = x₀ + (q : ℤ) • y := by
      dsimp only [y]; push_cast; ext <;> simp <;> ring
    rw [h1]; nth_rw 1 [hy_decomp]; ext <;> simp <;> ring
  rw [hpt, heval (-wedge (dualVec w₀) y) (wedge w₀ y)]

/-- Lemma 8.5, first moment (`\label{first-second}`, `ptc_variants.tex:927-929`): for an
equidistributed pair $(w_0, x_0) \in \Gamma_{q,(\mathrm{e})}$, any $x'_0 \in x_0 + q\mathbb{Z}^2$,
and any positive integer $m$, the 2D Cesàro average of $\varphi'_{w_0}(x'_0 + m q h)$ converges
to $1/2$. -/
theorem tendsto_first_moment_equidistributed
    {q : ℕ} {w₀ x₀ x'₀ : ℤ × ℤ} (hw₀ : IsPrimitivePlanar w₀)
    {φw : BoundedFun (ℤ × ℤ) ℝ} (hunit : ∀ x, φw x ∈ Set.Icc (0 : ℝ) 1)
    (heq : IsUnitCosetEquidistributed q w₀ φw x₀)
    (hx'₀ : x'₀ ∈ planarCoset q x₀) {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
        φw (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))))
      Filter.atTop (nhds (1 / 2)) := by
  obtain ⟨P, hdeg, hirr, heval⟩ := isUnitCosetEquidistributed_iff.mp heq
  obtain ⟨k, hk⟩ := mem_planarCoset_iff.mp hx'₀
  refine tendsto_of_sandwich fun ε hε ↦ ?_
  let δ : ℝ := min (1 / 4) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hwv : wedge w₀ (dualVec w₀) ≠ 0 := by rw [wedge_dualVec hw₀]; norm_num
  have tlo := tendsto_box_avg_prod_periodic hwv P hdeg hirr hm k (continuous_trapLo hδ)
    (trapLo_periodic δ) (g₁ := fun _ ↦ (1 : ℝ)) (M₁ := 1) zero_lt_one (fun _ ↦ by norm_num)
    (fun _ ↦ rfl) tendsto_box_avg_one
  have thi := tendsto_box_avg_prod_periodic hwv P hdeg hirr hm k (continuous_trapHi hδ)
    (trapHi_periodic δ) (g₁ := fun _ ↦ (1 : ℝ)) (M₁ := 1) zero_lt_one (fun _ ↦ by norm_num)
    (fun _ ↦ rfl) tendsto_box_avg_one
  simp only [mul_one] at tlo thi
  refine ⟨_, _, ∫ x in (0 : ℝ)..1, trapLo δ x, ∫ x in (0 : ℝ)..1, trapHi δ x, ?_, ?_, fun N ↦ ?_,
    tlo, thi⟩
  · have := integral_trapLo_ge hδ hδ1
    have hδ_le : δ ≤ ε / 2 := min_le_right _ _
    nlinarith
  · have := integral_trapHi_le hδ hδ1
    have hδ_le : δ ≤ ε / 2 := min_le_right _ _
    linarith
  · constructor
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₁ _ ↦
        Finset.sum_le_sum fun h₂ _ ↦ ?_) (by positivity)
      exact (trapLo_le_unit_of_addCircle_eq hδ (hunit _)
        (coset_eval_eq_wedge hw₀ heval k hk m ((h₁ : ℤ), (h₂ : ℤ)))).1
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₁ _ ↦
        Finset.sum_le_sum fun h₂ _ ↦ ?_) (by positivity)
      exact (trapLo_le_unit_of_addCircle_eq hδ (hunit _)
        (coset_eval_eq_wedge hw₀ heval k hk m ((h₁ : ℤ), (h₂ : ℤ)))).2

/-- Lemma 8.5, second moment (`\label{first-second}`, `ptc_variants.tex:929-930`): for an
equidistributed pair $(w_0, x_0) \in \Gamma_{q,(\mathrm{e})}$, any $x'_0 \in x_0 + q\mathbb{Z}^2$,
and any positive integer $m$, the 2D Cesàro average of $\varphi'_{w_0}(x'_0 + m q h)^2$ converges
to $1/3$. -/
theorem tendsto_second_moment_equidistributed
    {q : ℕ} {w₀ x₀ x'₀ : ℤ × ℤ} (hw₀ : IsPrimitivePlanar w₀)
    {φw : BoundedFun (ℤ × ℤ) ℝ} (hunit : ∀ x, φw x ∈ Set.Icc (0 : ℝ) 1)
    (heq : IsUnitCosetEquidistributed q w₀ φw x₀)
    (hx'₀ : x'₀ ∈ planarCoset q x₀) {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
        (φw (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)))) ^ 2)
      Filter.atTop (nhds (1 / 3)) := by
  obtain ⟨P, hdeg, hirr, heval⟩ := isUnitCosetEquidistributed_iff.mp heq
  obtain ⟨k, hk⟩ := mem_planarCoset_iff.mp hx'₀
  refine tendsto_of_sandwich fun ε hε ↦ ?_
  let δ : ℝ := min (1 / 4) (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hwv : wedge w₀ (dualVec w₀) ≠ 0 := by rw [wedge_dualVec hw₀]; norm_num
  have tlo := tendsto_box_avg_prod_periodic hwv P hdeg hirr hm k
    (ψ₀ := fun x ↦ (trapLo δ x) ^ 2) ((continuous_trapLo hδ).pow 2)
    (fun x ↦ by simp [trapLo_periodic δ x]) (g₁ := fun _ ↦ (1 : ℝ)) (M₁ := 1) zero_lt_one
    (fun _ ↦ by norm_num) (fun _ ↦ rfl) tendsto_box_avg_one
  have thi := tendsto_box_avg_prod_periodic hwv P hdeg hirr hm k
    (ψ₀ := fun x ↦ (trapHi δ x) ^ 2) ((continuous_trapHi hδ).pow 2)
    (fun x ↦ by simp [trapHi_periodic δ x]) (g₁ := fun _ ↦ (1 : ℝ)) (M₁ := 1) zero_lt_one
    (fun _ ↦ by norm_num) (fun _ ↦ rfl) tendsto_box_avg_one
  simp only [mul_one] at tlo thi
  refine ⟨_, _, ∫ x in (0 : ℝ)..1, (trapLo δ x) ^ 2, ∫ x in (0 : ℝ)..1, (trapHi δ x) ^ 2, ?_, ?_,
    fun N ↦ ?_, tlo, thi⟩
  · have := integral_trapLo_sq_ge hδ hδ1
    have hδ_le : δ ≤ ε / 2 := min_le_right _ _
    have h1 : (1 - δ) ^ 3 = 1 - 3 * δ + 3 * δ ^ 2 - δ ^ 3 := by ring
    have h2 : 0 ≤ 3 * δ ^ 2 - δ ^ 3 := by nlinarith
    nlinarith
  · have := integral_trapHi_sq_le hδ hδ1
    have hδ_le : δ ≤ ε / 2 := min_le_right _ _
    linarith
  · constructor
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₁ _ ↦
        Finset.sum_le_sum fun h₂ _ ↦ ?_) (by positivity)
      have hb := (trapLo_le_unit_of_addCircle_eq hδ (hunit _)
        (coset_eval_eq_wedge hw₀ heval k hk m ((h₁ : ℤ), (h₂ : ℤ)))).1
      have h0 := (trapLo_bounds hδ
        (P.eval ((wedge w₀ ((m : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)) + k) : ℤ) : ℝ))).1
      nlinarith
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₁ _ ↦
        Finset.sum_le_sum fun h₂ _ ↦ ?_) (by positivity)
      have hb := (trapLo_le_unit_of_addCircle_eq hδ (hunit _)
        (coset_eval_eq_wedge hw₀ heval k hk m ((h₁ : ℤ), (h₂ : ℤ)))).2
      have h0 := (hunit (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ)))).1
      nlinarith

/-- Lemma 8.5, cross moment (`\label{first-second}`, `ptc_variants.tex:931-932`): for distinct
linearly independent equidistributed directions $w_0, w_1$, any $x'_0 \in x_0 + q\mathbb{Z}^2$,
and any positive integer $m$, the 2D Cesàro average of
$\varphi'_{w_0}(x'_0 + m q h)\varphi'_{w_1}(x'_0 + m q h)$ converges to $1/4$. -/
theorem tendsto_cross_moment_equidistributed
    {q : ℕ} {w₀ w₁ x₀ x'₀ : ℤ × ℤ} (hw₀ : IsPrimitivePlanar w₀) (hw₁ : IsPrimitivePlanar w₁)
    (hind : wedge w₀ w₁ ≠ 0)
    {φ₀ φ₁ : BoundedFun (ℤ × ℤ) ℝ}
    (hunit₀ : ∀ x, φ₀ x ∈ Set.Icc (0 : ℝ) 1) (hunit₁ : ∀ x, φ₁ x ∈ Set.Icc (0 : ℝ) 1)
    (heq₀ : IsUnitCosetEquidistributed q w₀ φ₀ x₀) (heq₁ : IsUnitCosetEquidistributed q w₁ φ₁ x₀)
    (hx'₀ : x'₀ ∈ planarCoset q x₀) {m : ℕ} (hm : 0 < m) :
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
      ∑ h₁ ∈ Finset.Icc 1 N, ∑ h₂ ∈ Finset.Icc 1 N,
        φ₀ (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))) *
          φ₁ (x'₀ + ((m * q : ℕ) : ℤ) • ((h₁ : ℤ), (h₂ : ℤ))))
      Filter.atTop (nhds (1 / 4)) := by
  obtain ⟨P₀, hdeg₀, hirr₀, heval₀⟩ := isUnitCosetEquidistributed_iff.mp heq₀
  obtain ⟨P₁, hdeg₁, hirr₁, heval₁⟩ := isUnitCosetEquidistributed_iff.mp heq₁
  obtain ⟨k, hk⟩ := mem_planarCoset_iff.mp hx'₀
  refine tendsto_of_sandwich fun ε hε ↦ ?_
  let δ : ℝ := min (1 / 4) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hwv₁ : wedge w₁ (dualVec w₁) ≠ 0 := by rw [wedge_dualVec hw₁]; norm_num
  have tlo₁ := tendsto_box_avg_prod_periodic hwv₁ P₁ hdeg₁ hirr₁ hm k (continuous_trapLo hδ)
    (trapLo_periodic δ) (g₁ := fun _ ↦ (1 : ℝ)) (M₁ := 1) zero_lt_one (fun _ ↦ by norm_num)
    (fun _ ↦ rfl) tendsto_box_avg_one
  have thi₁ := tendsto_box_avg_prod_periodic hwv₁ P₁ hdeg₁ hirr₁ hm k (continuous_trapHi hδ)
    (trapHi_periodic δ) (g₁ := fun _ ↦ (1 : ℝ)) (M₁ := 1) zero_lt_one (fun _ ↦ by norm_num)
    (fun _ ↦ rfl) tendsto_box_avg_one
  simp only [mul_one] at tlo₁ thi₁
  have hw₁_inv : ∀ (ψ : ℝ → ℝ) (h : ℤ × ℤ),
      ψ (P₁.eval ((wedge w₁ ((m : ℤ) • (h + w₁) + k) : ℤ) : ℝ)) =
        ψ (P₁.eval ((wedge w₁ ((m : ℤ) • h + k) : ℤ) : ℝ)) := fun ψ h ↦ by
    congr 3; simp only [wedge_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  have tlo := tendsto_box_avg_prod_periodic hind P₀ hdeg₀ hirr₀ hm k (continuous_trapLo hδ)
    (trapLo_periodic δ)
    (g₁ := fun h ↦ trapLo δ (P₁.eval ((wedge w₁ ((m : ℤ) • h + k) : ℤ) : ℝ)))
    (M₁ := 1) zero_lt_one
    (fun h ↦ abs_le.mpr
      ⟨by linarith [(trapLo_bounds hδ
          (P₁.eval ((wedge w₁ ((m : ℤ) • h + k) : ℤ) : ℝ))).1],
       (trapLo_bounds hδ _).2.2⟩)
    (hw₁_inv (trapLo δ)) tlo₁
  have thi := tendsto_box_avg_prod_periodic hind P₀ hdeg₀ hirr₀ hm k (continuous_trapHi hδ)
    (trapHi_periodic δ)
    (g₁ := fun h ↦ trapHi δ (P₁.eval ((wedge w₁ ((m : ℤ) • h + k) : ℤ) : ℝ)))
    (M₁ := 1) zero_lt_one
    (fun h ↦ abs_le.mpr
      ⟨by linarith [(trapHi_bounds hδ
          (P₁.eval ((wedge w₁ ((m : ℤ) • h + k) : ℤ) : ℝ))).1],
       (trapHi_bounds hδ _).2.2⟩)
    (hw₁_inv (trapHi δ)) thi₁
  set Ilo : ℝ := ∫ x in (0 : ℝ)..1, trapLo δ x
  set Ihi : ℝ := ∫ x in (0 : ℝ)..1, trapHi δ x
  have hIlo_ge : (1 - δ) ^ 2 / 2 ≤ Ilo := integral_trapLo_ge hδ hδ1
  have hIhi_le : Ihi ≤ 1 / 2 + δ := integral_trapHi_le hδ hδ1
  have hIhi_nonneg : 0 ≤ Ihi :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ (trapHi_bounds hδ x).1
  refine ⟨_, _, Ilo * Ilo, Ihi * Ihi, ?_, ?_, fun N ↦ ?_, tlo, thi⟩
  · have hδ_le : δ ≤ ε / 4 := min_le_right _ _
    have hsq : ((1 - δ) ^ 2 / 2) ^ 2 ≤ Ilo * Ilo := by nlinarith
    have h4 : 1 / 4 - ε ≤ ((1 - δ) ^ 2 / 2) ^ 2 := by
      have : ((1 - δ) ^ 2 / 2) ^ 2 = 1 / 4 - δ + 3 / 2 * δ ^ 2 - δ ^ 3 + 1 / 4 * δ ^ 4 := by ring
      nlinarith
    linarith
  · have hδ_le : δ ≤ ε / 4 := min_le_right _ _
    have hsq : Ihi * Ihi ≤ (1 / 2 + δ) ^ 2 := by nlinarith
    nlinarith
  · constructor
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₁ _ ↦
        Finset.sum_le_sum fun h₂ _ ↦ ?_) (by positivity)
      have hb₀ := (trapLo_le_unit_of_addCircle_eq hδ (hunit₀ _)
        (coset_eval_eq_wedge hw₀ heval₀ k hk m ((h₁ : ℤ), (h₂ : ℤ)))).1
      have hb₁ := (trapLo_le_unit_of_addCircle_eq hδ (hunit₁ _)
        (coset_eval_eq_wedge hw₁ heval₁ k hk m ((h₁ : ℤ), (h₂ : ℤ)))).1
      exact mul_le_mul hb₀ hb₁ (trapLo_bounds hδ _).1 (hunit₀ _).1
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₁ _ ↦
        Finset.sum_le_sum fun h₂ _ ↦ ?_) (by positivity)
      have hb₀ := (trapLo_le_unit_of_addCircle_eq hδ (hunit₀ _)
        (coset_eval_eq_wedge hw₀ heval₀ k hk m ((h₁ : ℤ), (h₂ : ℤ)))).2
      have hb₁ := (trapLo_le_unit_of_addCircle_eq hδ (hunit₁ _)
        (coset_eval_eq_wedge hw₁ heval₁ k hk m ((h₁ : ℤ), (h₂ : ℤ)))).2
      exact mul_le_mul hb₀ hb₁ (hunit₁ _).1 (trapHi_bounds hδ _).1

end Papers.arxiv_2505_06757
