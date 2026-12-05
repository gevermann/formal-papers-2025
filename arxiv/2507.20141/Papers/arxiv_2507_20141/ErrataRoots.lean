module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup B. Dixit, Sushant Kala, "A p-adic
   criterion for Lehmer's conjecture", arXiv:2507.20141, https://arxiv.org/abs/2507.20141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2507_20141.Defs
public import Papers.arxiv_2507_20141.ErrataPoly

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Papers.arxiv_2507_20141.Errata
import Papers.arxiv_2507_20141.PadicValuation

/-!
# $5$-adic Root Classification for the Corollary 1 Counterexample

This module applies Henselian lifting in $\mathbb{Q}_5$ and ramified cyclotomic-Eisenstein
extensions $\mathbb{Q}_5(5^{1/n})$ ($n \in \mathrm{corOneNset}$) to classify all $71519$
$5$-adic conjugates of a root $\alpha$ of `corOnePolyPert`, proving that:

* `60000` conjugates lie in $\mathbb{Q}_5 = \bot$, hence in every $K \in \mathcal{Q}_{5,\alpha}$,
* the remaining `11519` conjugates generate `95` pairwise distinct totally ramified fields
  $\mathbb{Q}_5(5^{1/n})$ (with $n$ distinct conjugates per $n$) satisfying $q_K = 5$ and
  $\sum_{K \in T} 1 / e_K = 95$.

## Main declarations

* `Papers.arxiv_2507_20141.fiveAdic_root_structure`: structural lower bound
  $|\mathcal{S}_K(\alpha)| \ge 60000$ and $q_K = 5$ for all $K \in \mathcal{Q}_{5,\alpha}$,
  together with a subset $T \subseteq \mathcal{Q}_{5,\alpha}$ satisfying
  $\sum_{K \in T} 1 / e_K = 95$.

## Source correspondence

* Section 1 (`p-adic.tex`, lines 232–237) and Section 3 (lines
  450–452, 502): $5$-adic root structure for the counterexample to literal Corollary
  `\ref{corollary 1}`.

## Formalization Notes

See `README.md#formalization-notes` (§§3–4): `fiveAdic_root_structure` classifies the
$5$-adic roots of `corOnePolyPert` for the counterexamples in `ErrataCorollaryOne.lean`.
-/

public section
noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2507_20141

local instance instFactPrimeFiveRoots : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

section FiveAdicBotRoots

private lemma padicValInt_five_pow_roots (k : ℕ) : padicValInt 5 ((5 : ℤ) ^ k) = k := by
  rw [padicValInt, Int.natAbs_pow, show (5 : ℤ).natAbs = 5 by rfl, Nat.multiplicity_prime_pow]

private lemma aeval_intCast_eq_eval {R : Type*} [CommRing R] [Algebra ℤ R] (q : ℤ[X]) (j : ℤ) :
    Polynomial.aeval ((j : ℤ) : R) q = ((q.eval j : ℤ) : R) := by
  rw [Polynomial.aeval_def, RingHom.ext_int (algebraMap ℤ R) (Int.castRingHom R)]
  simp

private lemma exists_distinct_fiveAdic_bot_roots :
    ∃ z : ℕ → AlgebraicClosure ℚ_[5],
      (∀ j ∈ Finset.Icc 1 corOneBaseCount,
        z j ∈ (⊥ : IntermediateField ℚ_[5] (AlgebraicClosure ℚ_[5])) ∧
        Polynomial.aeval (z j) corOnePolyPert = 0) ∧
      Set.InjOn z (Finset.Icc 1 corOneBaseCount) := by
  let R := AlgebraicClosure ℚ_[5]
  let B : IntermediateField ℚ_[5] R := ⊥
  have hlift : ∀ j ∈ Finset.Icc 1 corOneBaseCount, ∃ β : B,
      Polynomial.aeval (β : R) corOnePolyPert = 0 ∧
      (padicValInt 5 (corOnePolyProd.derivative.eval (j : ℤ)) : ℝ) + 1 ≤
        padicValAlgCl 5 ((β : R) - (j : R)) := by
    intro j hj
    let a : B := (j : ℤ)
    have ha_coe : (a : R) = ((j : ℤ) : R) := rfl
    have hj_ne0 : (j : ℤ) ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    have ha_int : 0 ≤ padicValAlgCl 5 (a : R) := by
      rw [ha_coe, padicValAlgCl_intCast 5 hj_ne0]
      exact Nat.cast_nonneg _
    have hp_eval :
        corOnePolyPert.eval (j : ℤ) = (5 : ℤ) ^ corOneShiftExp * ((j : ℤ) ^ corOneDegree + 2) := by
      have hf0 : corOnePolyProd.eval (j : ℤ) = 0 := by
        rw [corOnePolyProd_def, Polynomial.eval_mul,
          corOnePolyBot_eval_int j (Finset.mem_image_of_mem _ hj), zero_mul]
      rw [corOnePolyPert_def]
      simp [hf0]
    have hp_eval_ne : corOnePolyPert.eval (j : ℤ) ≠ 0 := by
      rw [hp_eval]
      have hpos : (0 : ℤ) < (j : ℤ) ^ corOneDegree + 2 := by
        have := (Finset.mem_Icc.mp hj).1
        have : (0 : ℤ) < (j : ℤ) ^ corOneDegree := pow_pos (by omega) _
        omega
      exact mul_ne_zero (pow_ne_zero _ (by decide)) hpos.ne'
    have hPa_ne : Polynomial.aeval (a : R) corOnePolyPert ≠ 0 := by
      rw [ha_coe, aeval_intCast_eq_eval]
      exact Int.cast_ne_zero.mpr hp_eval_ne
    have hPa_val :
        (corOneShiftExp : ℝ) ≤ padicValAlgCl 5 (Polynomial.aeval (a : R) corOnePolyPert) := by
      rw [ha_coe, aeval_intCast_eq_eval, padicValAlgCl_intCast 5 hp_eval_ne]
      have hle := padicValInt_le_of_dvd 5 ⟨(j : ℤ) ^ corOneDegree + 2, hp_eval⟩ hp_eval_ne
      rw [padicValInt_five_pow_roots] at hle
      exact Nat.cast_le.mpr hle
    obtain ⟨hf0'_ne, hf0'_val⟩ := corOnePolyProd_deriv_eval_bound hj
    let A : ℤ := corOnePolyProd.derivative.eval (j : ℤ)
    let Cterm : ℤ :=
      (5 : ℤ) ^ corOneShiftExp *
        (Polynomial.X ^ corOneDegree + Polynomial.C 2 - corOnePolyProd).derivative.eval (j : ℤ)
    have hP'_eq : corOnePolyPert.derivative.eval (j : ℤ) = A + Cterm := by
      rw [corOnePolyPert_def]
      simp only [A, Cterm, Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have hA_val : padicValAlgCl 5 (A : R) = (padicValInt 5 A : ℝ) :=
      padicValAlgCl_intCast 5 hf0'_ne
    have hC_lt : (Cterm : R) = 0 ∨ padicValAlgCl 5 (A : R) < padicValAlgCl 5 (Cterm : R) := by
      by_cases hC0 : Cterm = 0
      · exact Or.inl (by simp [hC0])
      · refine Or.inr ?_
        rw [hA_val, padicValAlgCl_intCast 5 hC0]
        have hle := padicValInt_le_of_dvd 5 ⟨_, rfl⟩ hC0
        rw [padicValInt_five_pow_roots] at hle
        exact Nat.cast_lt.mpr
          (lt_of_lt_of_le (lt_of_le_of_lt hf0'_val (by rw [corOneShiftExp_eq]; decide)) hle)
    have hP'_add := padicValAlgCl_add_eq_left_of_lt 5 (Int.cast_ne_zero.mpr hf0'_ne) hC_lt
    have hP'_coe : Polynomial.aeval (a : R) corOnePolyPert.derivative = (A : R) + (Cterm : R) := by
      rw [ha_coe, aeval_intCast_eq_eval, hP'_eq, Int.cast_add]
    have hP'_val : padicValAlgCl 5 (Polynomial.aeval (a : R) corOnePolyPert.derivative) =
        (padicValInt 5 A : ℝ) := by
      rw [hP'_coe, hP'_add.2, hA_val]
    have hbound : 2 * padicValAlgCl 5 (Polynomial.aeval (a : R) corOnePolyPert.derivative) +
        1 / (localRamificationIndex 5 B : ℝ) ≤
          padicValAlgCl 5 (Polynomial.aeval (a : R) corOnePolyPert) := by
      rw [hP'_val, localRamificationIndex_bot_eq_one 5, Nat.cast_one, div_one]
      have h1 : (padicValInt 5 A : ℝ) ≤ 15095 := by exact_mod_cast hf0'_val
      have h2 : (corOneShiftExp : ℝ) = 30200 := by rw [corOneShiftExp_eq]; norm_num
      linarith
    obtain ⟨β, -, hβ_root, hβ_diff⟩ :=
      hensel_lift_integerRing 5 B corOnePolyPert a ha_int hPa_ne (hP'_coe ▸ hP'_add.1) hbound
    rw [hP'_val, localRamificationIndex_bot_eq_one 5, Nat.cast_one, div_one] at hβ_diff
    exact ⟨β, hβ_root, by simpa [a, ha_coe] using hβ_diff⟩
  choose β hβ_root hβ_diff using fun j (hj : j ∈ Finset.Icc 1 corOneBaseCount) ↦ hlift j hj
  let z : ℕ → R := fun j ↦ if hj : j ∈ Finset.Icc 1 corOneBaseCount then (β j hj : R) else 0
  refine ⟨z, fun j hj ↦ ?_, ?_⟩
  · simp only [z, hj, ↓reduceDIte]
    exact ⟨(β j hj).2, hβ_root j hj⟩
  · intro j hj k hk hjk
    by_contra hne
    have hj' : j ∈ Finset.Icc 1 corOneBaseCount := hj
    have hk' : k ∈ Finset.Icc 1 corOneBaseCount := hk
    have hzeq : (β j hj : R) = (β k hk : R) := by
      simp only [z, hj', hk', ↓reduceDIte] at hjk
      exact hjk
    have hval_diff : ∀ {u v : ℕ} (hu : u ∈ Finset.Icc 1 corOneBaseCount)
        (hv : v ∈ Finset.Icc 1 corOneBaseCount), u ≠ v →
        (padicValInt 5 ((u : ℤ) - (v : ℤ)) : ℝ) + 1 ≤
          padicValAlgCl 5 ((β u hu : R) - (u : R)) := fun {u v} hu hv huv ↦ by
      have hdvd : ((u : ℤ) - (v : ℤ)) ∣ corOnePolyProd.derivative.eval (u : ℤ) := by
        rw [corOnePolyProd_def, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_mul, corOnePolyBot_eval_int u (Finset.mem_image_of_mem _ hu), zero_mul,
          add_zero, corOnePolyBot_deriv_eval_eq_prod hu]
        exact dvd_mul_of_dvd_left
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨huv.symm, hv⟩)) _
      have hle : (padicValInt 5 ((u : ℤ) - (v : ℤ)) : ℝ) ≤
          (padicValInt 5 (corOnePolyProd.derivative.eval (u : ℤ)) : ℝ) :=
        Nat.cast_le.mpr (padicValInt_le_of_dvd 5 hdvd (corOnePolyProd_deriv_eval_bound hu).1)
      linarith [hβ_diff u hu]
    have hval_j := hval_diff hj hk hne
    have hval_k := hval_diff hk hj (Ne.symm hne)
    have hneg : padicValInt 5 ((k : ℤ) - (j : ℤ)) = padicValInt 5 ((j : ℤ) - (k : ℤ)) := by
      rw [padicValInt, padicValInt, show ((k : ℤ) - (j : ℤ)).natAbs =
        ((j : ℤ) - (k : ℤ)).natAbs by rw [← Int.natAbs_neg]; ring_nf]
    rw [hneg] at hval_k
    have hjk_ne : ((j : ℤ) - (k : ℤ)) ≠ 0 := by omega
    have hdiff_ne : ((β k hk : R) - (k : R)) ≠ ((β j hj : R) - (j : R)) := fun heq ↦ by
      rw [hzeq] at heq
      exact hjk_ne (Int.cast_eq_zero.mp (by push_cast; linear_combination heq :
        (((j : ℤ) - (k : ℤ) : ℤ) : R) = 0))
    have hmin := min_padicValAlgCl_le_sub 5 hdiff_ne
    rw [show ((β k hk : R) - (k : R)) - ((β j hj : R) - (j : R)) =
        (((j : ℤ) - (k : ℤ) : ℤ) : R) by rw [hzeq]; push_cast; ring,
      padicValAlgCl_intCast 5 hjk_ne] at hmin
    linarith [le_min hval_k hval_j]

end FiveAdicBotRoots

section FiveAdicRamifiedRoots

private lemma padicValAlgCl_natCast_eq_zero_of_not_dvd {m : ℕ} (hm0 : m ≠ 0) (hm5 : ¬ 5 ∣ m) :
    padicValAlgCl 5 (m : AlgebraicClosure ℚ_[5]) = 0 := by
  change padicValAlgCl 5 ((m : ℤ) : AlgebraicClosure ℚ_[5]) = 0
  rw [padicValAlgCl_intCast 5 (Int.natCast_ne_zero.mpr hm0),
    padicValInt.eq_zero_of_not_dvd (Int.natCast_dvd_natCast.not.mpr hm5), Nat.cast_zero]

private lemma padicValAlgCl_five_eq_one : padicValAlgCl 5 (5 : AlgebraicClosure ℚ_[5]) = 1 := by
  change padicValAlgCl 5 ((5 : ℤ) : AlgebraicClosure ℚ_[5]) = 1
  rw [padicValAlgCl_intCast 5 (by decide)]
  simpa using congrArg (Nat.cast (R := ℝ)) (padicValInt_five_pow_roots 1)

private lemma count_five_dvd_Icc :
    ((Finset.Icc 1 corOneBaseCount).filter fun j ↦ 5 ∣ j).card = 12000 := by
  refine Finset.card_eq_of_bijective (fun k _ ↦ 5 * (k + 1)) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨m, hm⟩ := hj.2
    have hle : m ≤ 12000 := by rw [corOneBaseCount_eq] at hj; omega
    exact ⟨m - 1, by omega, by omega⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by rw [corOneBaseCount_eq]; omega⟩, ⟨k + 1, rfl⟩⟩
  · intro _ _ _ _ h
    omega

private lemma padicValAlgCl_corOnePolyBot_aeval_gamma {n : ℕ} (hn : n ∈ corOneNset)
    {γ : AlgebraicClosure ℚ_[5]} (hγ : γ ^ n = (5 : AlgebraicClosure ℚ_[5])) :
    Polynomial.aeval γ corOnePolyBot ≠ 0 ∧
      1 / (n : ℝ) ≤ padicValAlgCl 5 (Polynomial.aeval γ corOnePolyBot) ∧
      padicValAlgCl 5 (Polynomial.aeval γ corOnePolyBot) ≤ 4000 := by
  have hn3 : 3 ≤ n := (mem_corOneNset_props hn).1
  have hn_pos : 0 < n := by omega
  have hγ_val : padicValAlgCl 5 γ = 1 / (n : ℝ) :=
    (eisenstein_X_pow_sub_natCast_invariants hn_pos hγ).2.2.2.2.2
  have hγ_ne : γ ≠ 0 := by rintro rfl; rw [zero_pow hn_pos.ne'] at hγ; norm_num at hγ
  have hterm : ∀ j ∈ Finset.Icc 1 corOneBaseCount,
      γ - (j : AlgebraicClosure ℚ_[5]) ≠ 0 ∧
      padicValAlgCl 5 (γ - (j : AlgebraicClosure ℚ_[5])) = if 5 ∣ j then 1 / (n : ℝ) else 0 := by
    intro j hj
    have hj_ne0 : (j : ℤ) ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
    have hj_alg_ne : (j : AlgebraicClosure ℚ_[5]) ≠ 0 := Int.cast_ne_zero.mpr hj_ne0
    have hj_val : padicValAlgCl 5 (j : AlgebraicClosure ℚ_[5]) =
        (padicValInt 5 (j : ℤ) : ℝ) := by
      change padicValAlgCl 5 ((j : ℤ) : AlgebraicClosure ℚ_[5]) = _
      exact padicValAlgCl_intCast 5 hj_ne0
    by_cases h5 : 5 ∣ j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h5 h]
      have h1 : 1 ≤ padicValInt 5 (j : ℤ) := by
        have hle := padicValInt_le_of_dvd 5 (Int.natCast_dvd.mpr h5) hj_ne0
        have h51 : padicValInt 5 ((5 : ℕ) : ℤ) = 1 := by
          simpa using padicValInt_five_pow_roots 1
        omega
      have hlt : padicValAlgCl 5 γ < padicValAlgCl 5 (j : AlgebraicClosure ℚ_[5]) := by
        rw [hj_val, hγ_val]
        have : (1 : ℝ) ≤ (padicValInt 5 (j : ℤ) : ℝ) := Nat.one_le_cast.mpr h1
        have h1n : 1 / (n : ℝ) < 1 :=
          (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < n))
        linarith
      have hsub := padicValAlgCl_sub_eq_of_lt 5 hγ_ne
        (y := (j : AlgebraicClosure ℚ_[5])) (Or.inr hlt)
      exact ⟨hsub.1, hsub.2.trans hγ_val⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h5]
      have hj_val0 := padicValAlgCl_natCast_eq_zero_of_not_dvd (by omega) h5
      have hsub := padicValAlgCl_sub_eq_of_lt 5 hj_alg_ne (y := γ)
        (Or.inr (by rw [hj_val0, hγ_val]; positivity))
      exact ⟨fun h0' ↦ hsub.1 (by linear_combination -h0'), by
        rw [show γ - (j : AlgebraicClosure ℚ_[5]) = -((j : AlgebraicClosure ℚ_[5]) - γ) by ring,
          padicValAlgCl_neg, hsub.2, hj_val0]⟩
  rw [show Polynomial.aeval γ corOnePolyBot =
    ∏ j ∈ Finset.Icc 1 corOneBaseCount, (γ - (j : AlgebraicClosure ℚ_[5]))
    by simp [corOnePolyBot_def, map_prod]]
  have hval_sum :
      padicValAlgCl 5 (∏ j ∈ Finset.Icc 1 corOneBaseCount, (γ - (j : AlgebraicClosure ℚ_[5]))) =
        12000 * (1 / (n : ℝ)) := by
    rw [padicValAlgCl_prod 5 _ _ fun j hj ↦ (hterm j hj).1,
      Finset.sum_congr rfl fun j hj ↦ (hterm j hj).2, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, count_five_dvd_Icc]
    norm_num
  refine ⟨Finset.prod_ne_zero_iff.mpr fun j hj ↦ (hterm j hj).1, ?_, ?_⟩
  · rw [hval_sum]
    calc 1 / (n : ℝ) = 1 * (1 / (n : ℝ)) := (one_mul _).symm
      _ ≤ (12000 : ℝ) * (1 / (n : ℝ)) := by gcongr; norm_num
  · rw [hval_sum, mul_one_div, div_le_iff₀ (by positivity)]
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith

private lemma padicValAlgCl_corOnePolyRam_deriv_aeval_gamma {n : ℕ} (hn : n ∈ corOneNset)
    {γ : AlgebraicClosure ℚ_[5]} (hγ : γ ^ n = (5 : AlgebraicClosure ℚ_[5])) :
    Polynomial.aeval γ
        (∏ m ∈ corOneNset.erase n, (Polynomial.X ^ m - Polynomial.C (5 : ℤ))) ≠ 0 ∧
      0 ≤ padicValAlgCl 5 (Polynomial.aeval γ
        (∏ m ∈ corOneNset.erase n, (Polynomial.X ^ m - Polynomial.C (5 : ℤ)))) ∧
      padicValAlgCl 5 (Polynomial.aeval γ
        (∏ m ∈ corOneNset.erase n, (Polynomial.X ^ m - Polynomial.C (5 : ℤ)))) ≤ 94 := by
  have hn3 : 3 ≤ n := (mem_corOneNset_props hn).1
  have hn_pos : 0 < n := by omega
  have hγ_val : padicValAlgCl 5 γ = 1 / (n : ℝ) :=
    (eisenstein_X_pow_sub_natCast_invariants hn_pos hγ).2.2.2.2.2
  have hγ_ne : γ ≠ 0 := by rintro rfl; rw [zero_pow hn_pos.ne'] at hγ; norm_num at hγ
  have hterm : ∀ m ∈ corOneNset.erase n, γ ^ m - (5 : AlgebraicClosure ℚ_[5]) ≠ 0 ∧
      0 ≤ padicValAlgCl 5 (γ ^ m - (5 : AlgebraicClosure ℚ_[5])) ∧
      padicValAlgCl 5 (γ ^ m - (5 : AlgebraicClosure ℚ_[5])) ≤ 1 := by
    intro m hm
    have hpow_val : padicValAlgCl 5 (γ ^ m) = (m : ℝ) / (n : ℝ) := by
      rw [padicValAlgCl_pow 5 hγ_ne m, hγ_val]; ring
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hm).1 with hlt | hlt
    · have hsub := padicValAlgCl_sub_eq_of_lt 5 (pow_ne_zero m hγ_ne)
        (y := (5 : AlgebraicClosure ℚ_[5])) (Or.inr (by
          rw [hpow_val, padicValAlgCl_five_eq_one, div_lt_one (by positivity)]
          exact_mod_cast hlt))
      exact ⟨hsub.1, by rw [hsub.2, hpow_val]; positivity,
        by rw [hsub.2, hpow_val, div_le_one (by positivity)]; exact_mod_cast hlt.le⟩
    · have hsub := padicValAlgCl_sub_eq_of_lt 5 (by norm_num : (5 : AlgebraicClosure ℚ_[5]) ≠ 0)
        (y := γ ^ m) (Or.inr (by
          rw [hpow_val, padicValAlgCl_five_eq_one, one_lt_div (by positivity)]
          exact_mod_cast hlt))
      have heq : padicValAlgCl 5 (γ ^ m - (5 : AlgebraicClosure ℚ_[5])) = 1 := by
        rw [show γ ^ m - (5 : AlgebraicClosure ℚ_[5]) = -((5 : AlgebraicClosure ℚ_[5]) - γ ^ m)
          by ring, padicValAlgCl_neg, hsub.2, padicValAlgCl_five_eq_one]
      exact ⟨fun h0 ↦ hsub.1 (by linear_combination -h0), by rw [heq]; norm_num, by rw [heq]⟩
  rw [map_prod]
  simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
  refine ⟨Finset.prod_ne_zero_iff.mpr fun m hm ↦ (hterm m hm).1, ?_, ?_⟩
  · rw [padicValAlgCl_prod 5 _ _ fun m hm ↦ (hterm m hm).1]
    exact Finset.sum_nonneg fun m hm ↦ (hterm m hm).2.1
  · rw [padicValAlgCl_prod 5 _ _ fun m hm ↦ (hterm m hm).1]
    calc ∑ m ∈ corOneNset.erase n, padicValAlgCl 5 (γ ^ m - (5 : AlgebraicClosure ℚ_[5]))
        ≤ ∑ _m ∈ corOneNset.erase n, (1 : ℝ) := Finset.sum_le_sum fun m hm ↦ (hterm m hm).2.2
      _ = 94 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hn, corOneNset_card]
          norm_num

private lemma exists_ramified_root_of_gamma {n : ℕ} (hn : n ∈ corOneNset)
    {γ : AlgebraicClosure ℚ_[5]} (hγ : γ ^ n = (5 : AlgebraicClosure ℚ_[5])) :
    let K := IntermediateField.adjoin ℚ_[5] ({γ} : Set (AlgebraicClosure ℚ_[5]))
    ∃ β : AlgebraicClosure ℚ_[5], Polynomial.aeval β corOnePolyPert = 0 ∧
      IntermediateField.adjoin ℚ_[5] ({β} : Set (AlgebraicClosure ℚ_[5])) = K := by
  intro K
  let R := AlgebraicClosure ℚ_[5]
  obtain ⟨hn3, hn5, _⟩ := mem_corOneNset_props hn
  have hn_pos : 0 < n := by omega
  obtain ⟨hfin, hdeg_K, he_K, _, _, hγ_val⟩ := eisenstein_X_pow_sub_natCast_invariants hn_pos hγ
  let _ := hfin
  have hγ_ne : γ ≠ 0 := by rintro rfl; rw [zero_pow hn_pos.ne'] at hγ; norm_num at hγ
  have hγ_nonneg : 0 ≤ padicValAlgCl 5 γ := by rw [hγ_val]; positivity
  have hg2_aeval : Polynomial.aeval γ corOnePolyRam = 0 := by
    simp only [corOnePolyRam_def, map_prod, map_sub, map_pow, Polynomial.aeval_X, map_ofNat]
    exact Finset.prod_eq_zero hn (by simp [hγ])
  have hf0_aeval : Polynomial.aeval γ corOnePolyProd = 0 := by
    rw [corOnePolyProd_def, map_mul, hg2_aeval, mul_zero]
  have hP_aeval_eq :
      Polynomial.aeval γ corOnePolyPert = (5 : R) ^ corOneShiftExp * (γ ^ corOneDegree + 2) := by
    rw [corOnePolyPert_def]
    simp only [map_add, map_mul, map_sub, map_pow, Polynomial.aeval_X, map_ofNat, hf0_aeval]
    ring
  have h2_val : padicValAlgCl 5 (2 : R) = 0 :=
    padicValAlgCl_natCast_eq_zero_of_not_dvd (m := 2) (by decide) (by decide)
  have hγd2' : γ ^ corOneDegree + 2 ≠ 0 ∧ padicValAlgCl 5 (γ ^ corOneDegree + 2) = 0 := by
    simpa [add_comm, h2_val] using padicValAlgCl_add_eq_left_of_lt 5 (by norm_num : (2 : R) ≠ 0)
      (y := γ ^ corOneDegree) (Or.inr (by
        rw [h2_val, padicValAlgCl_pow 5 hγ_ne corOneDegree, hγ_val, corOneDegree_eq]
        positivity))
  have h5M_ne : (5 : R) ^ corOneShiftExp ≠ 0 := by norm_num
  have hP_ne : Polynomial.aeval γ corOnePolyPert ≠ 0 := hP_aeval_eq ▸ mul_ne_zero h5M_ne hγd2'.1
  have h5M_val : padicValAlgCl 5 ((5 : R) ^ corOneShiftExp) = (corOneShiftExp : ℝ) := by
    rw [padicValAlgCl_pow 5 (by norm_num) corOneShiftExp, padicValAlgCl_five_eq_one, mul_one]
  have hP_val : padicValAlgCl 5 (Polynomial.aeval γ corOnePolyPert) = (corOneShiftExp : ℝ) := by
    rw [hP_aeval_eq, padicValAlgCl_mul 5 h5M_ne hγd2'.1, h5M_val, hγd2'.2, add_zero]
  let restPoly : ℤ[X] := ∏ m ∈ corOneNset.erase n, (Polynomial.X ^ m - Polynomial.C (5 : ℤ))
  have hg2'_aeval : Polynomial.aeval γ corOnePolyRam.derivative =
      (n : R) * γ ^ (n - 1) * Polynomial.aeval γ restPoly := by
    have hxn : Polynomial.aeval γ (Polynomial.X ^ n - Polynomial.C (5 : ℤ)) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast]
      norm_num [hγ]
    have hxn' : Polynomial.aeval γ (Polynomial.X ^ n - Polynomial.C (5 : ℤ)).derivative =
        (n : R) * γ ^ (n - 1) := by
      simp [Polynomial.derivative_X_pow]
    rw [corOnePolyRam_def,
      (Finset.mul_prod_erase corOneNset (fun m ↦ Polynomial.X ^ m - Polynomial.C (5 : ℤ)) hn).symm,
      Polynomial.derivative_mul, map_add, map_mul, map_mul, hxn, zero_mul, add_zero, hxn']
  have hf0'_aeval : Polynomial.aeval γ corOnePolyProd.derivative =
      Polynomial.aeval γ corOnePolyBot * ((n : R) * γ ^ (n - 1) * Polynomial.aeval γ restPoly) := by
    rw [corOnePolyProd_def, Polynomial.derivative_mul, map_add, map_mul, map_mul,
      hg2_aeval, mul_zero, zero_add, hg2'_aeval]
  obtain ⟨hg1_ne, hg1_low, hg1_high⟩ := padicValAlgCl_corOnePolyBot_aeval_gamma hn hγ
  obtain ⟨hrest_ne, hrest_low, hrest_high⟩ :=
    padicValAlgCl_corOnePolyRam_deriv_aeval_gamma hn hγ
  have hn_ne : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hγpow_ne : γ ^ (n - 1) ≠ 0 := pow_ne_zero _ hγ_ne
  have hγpow_val : padicValAlgCl 5 (γ ^ (n - 1)) = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [padicValAlgCl_pow 5 hγ_ne (n - 1), hγ_val]; ring
  have hγpow_ge : 0 ≤ padicValAlgCl 5 (γ ^ (n - 1)) := by rw [hγpow_val]; positivity
  have hγpow_le : padicValAlgCl 5 (γ ^ (n - 1)) ≤ 1 := by
    rw [hγpow_val, div_le_one (by positivity)]; exact_mod_cast Nat.sub_le n 1
  have hf0'_ne : Polynomial.aeval γ corOnePolyProd.derivative ≠ 0 :=
    hf0'_aeval ▸ mul_ne_zero hg1_ne (mul_ne_zero (mul_ne_zero hn_ne hγpow_ne) hrest_ne)
  have hf0'_val : padicValAlgCl 5 (Polynomial.aeval γ corOnePolyProd.derivative) =
      padicValAlgCl 5 (Polynomial.aeval γ corOnePolyBot) +
        padicValAlgCl 5 (γ ^ (n - 1)) + padicValAlgCl 5 (Polynomial.aeval γ restPoly) := by
    rw [hf0'_aeval,
      padicValAlgCl_mul 5 hg1_ne (mul_ne_zero (mul_ne_zero hn_ne hγpow_ne) hrest_ne),
      padicValAlgCl_mul 5 (mul_ne_zero hn_ne hγpow_ne) hrest_ne,
      padicValAlgCl_mul 5 hn_ne hγpow_ne, padicValAlgCl_natCast_eq_zero_of_not_dvd hn_pos.ne' hn5,
      zero_add]
    ring
  have hf0'_low : 1 / (n : ℝ) ≤ padicValAlgCl 5 (Polynomial.aeval γ corOnePolyProd.derivative) := by
    linarith
  have hf0'_high : padicValAlgCl 5 (Polynomial.aeval γ corOnePolyProd.derivative) ≤ 4095 := by
    linarith
  let corr := Polynomial.aeval γ
    (Polynomial.X ^ corOneDegree + Polynomial.C (2 : ℤ) - corOnePolyProd).derivative
  have hcorr_nonneg : 0 ≤ padicValAlgCl 5 corr := padicValAlgCl_aeval_int_nonneg 5 hγ_nonneg _
  have hC_lt : (5 : R) ^ corOneShiftExp * corr = 0 ∨
      padicValAlgCl 5 (Polynomial.aeval γ corOnePolyProd.derivative) <
        padicValAlgCl 5 ((5 : R) ^ corOneShiftExp * corr) := by
    by_cases h0 : corr = 0
    · exact Or.inl (by simp [h0])
    · refine Or.inr ?_
      rw [padicValAlgCl_mul 5 h5M_ne h0, h5M_val]
      have hM : (corOneShiftExp : ℝ) = 30200 := by rw [corOneShiftExp_eq]; norm_num
      linarith
  have hP'_eq : Polynomial.aeval γ corOnePolyPert.derivative =
      Polynomial.aeval γ corOnePolyProd.derivative + (5 : R) ^ corOneShiftExp * corr := by
    rw [corOnePolyPert_def, Polynomial.derivative_add, Polynomial.derivative_C_mul, map_add,
      map_mul, Polynomial.aeval_C, eq_intCast, Int.cast_pow, Int.cast_ofNat]
  have hP'_add := padicValAlgCl_add_eq_left_of_lt 5 hf0'_ne hC_lt
  have hP'_val : padicValAlgCl 5 (Polynomial.aeval γ corOnePolyPert.derivative) =
      padicValAlgCl 5 (Polynomial.aeval γ corOnePolyProd.derivative) := hP'_eq ▸ hP'_add.2
  let a : K := ⟨γ, IntermediateField.mem_adjoin_simple_self ℚ_[5] γ⟩
  have hbound : 2 * padicValAlgCl 5 (Polynomial.aeval (a : R) corOnePolyPert.derivative) +
      1 / (localRamificationIndex 5 K : ℝ) ≤
        padicValAlgCl 5 (Polynomial.aeval (a : R) corOnePolyPert) := by
    change 2 * padicValAlgCl 5 (Polynomial.aeval γ corOnePolyPert.derivative) +
        1 / (localRamificationIndex 5 K : ℝ) ≤ padicValAlgCl 5 (Polynomial.aeval γ corOnePolyPert)
    rw [hP'_val, hP_val, he_K]
    have h1 : 1 / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hn_pos)
    have h2 : (corOneShiftExp : ℝ) = 30200 := by rw [corOneShiftExp_eq]; norm_num
    linarith
  obtain ⟨β, -, hβ_root, hβ_diff⟩ :=
    hensel_lift_integerRing 5 K corOnePolyPert a hγ_nonneg hP_ne (hP'_eq ▸ hP'_add.1) hbound
  have hβ_diff' : 1 / (n : ℝ) < padicValAlgCl 5 ((β : R) - γ) := by
    change padicValAlgCl 5 (Polynomial.aeval γ corOnePolyPert.derivative) +
        1 / (localRamificationIndex 5 K : ℝ) ≤ padicValAlgCl 5 ((β : R) - γ) at hβ_diff
    rw [hP'_val, he_K] at hβ_diff
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have hβ_val : (β : R) ≠ 0 ∧ padicValAlgCl 5 (β : R) = 1 / (n : ℝ) := by
    simpa [add_sub_cancel, hγ_val] using
      padicValAlgCl_add_eq_left_of_lt 5 hγ_ne (y := (β : R) - γ) (Or.inr (hγ_val.symm ▸ hβ_diff'))
  refine ⟨(β : R), hβ_root, ?_⟩
  let L := IntermediateField.adjoin ℚ_[5] ({(β : R)} : Set R)
  have hLK : L ≤ K := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr β.2)
  have hβL_ne : (⟨(β : R), IntermediateField.mem_adjoin_simple_self ℚ_[5] (β : R)⟩ : L) ≠ 0 :=
    fun h0 ↦ hβ_val.1 (congrArg Subtype.val h0)
  have hval_L := padicValAlgCl_coe_intermediateField 5 (K := L) hβL_ne
  change padicValAlgCl 5 (β : R) = _ at hval_L
  rw [hβ_val.2] at hval_L
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[5] L
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[5] L
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[5] L
  let v : ℤ := (TauCeti.normalizedValuation L (Units.mk0
    (⟨(β : R), IntermediateField.mem_adjoin_simple_self ℚ_[5] (β : R)⟩ : L) hβL_ne)).toAdd
  have heL_pos : 0 < localRamificationIndex 5 L := localRamificationIndex_pos 5 L
  have hv_pos_R : (0 : ℝ) < (v : ℝ) := by
    change 1 / (n : ℝ) = (v : ℝ) / (localRamificationIndex 5 L : ℝ) at hval_L
    have h1 : (0 : ℝ) < (v : ℝ) / (localRamificationIndex 5 L : ℝ) := by rw [← hval_L]; positivity
    exact (div_pos_iff.mp h1).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (Nat.cast_nonneg _).not_gt)
  have hv_ge_one : (1 : ℝ) ≤ (v : ℝ) := by
    have hv_pos_Z : (0 : ℤ) < v := by exact_mod_cast hv_pos_R
    exact_mod_cast (by omega : (1 : ℤ) ≤ v)
  have hn_le_eL : n ≤ localRamificationIndex 5 L := by
    change 1 / (n : ℝ) = (v : ℝ) / (localRamificationIndex 5 L : ℝ) at hval_L
    have hle : (1 : ℝ) / (localRamificationIndex 5 L : ℝ) ≤ 1 / (n : ℝ) := by
      rw [hval_L]; exact div_le_div_of_nonneg_right hv_ge_one (Nat.cast_nonneg _)
    have hnat : 1 * n ≤ 1 * localRamificationIndex 5 L := by
      exact_mod_cast (div_le_div_iff₀ (Nat.cast_pos.mpr heL_pos) (Nat.cast_pos.mpr hn_pos)).mp hle
    omega
  have hfin_ge : Module.finrank ℚ_[5] K ≤ Module.finrank ℚ_[5] L :=
    calc Module.finrank ℚ_[5] K = localDegree 5 K := (localDegree_def 5 K).symm
      _ = n := hdeg_K
      _ ≤ localRamificationIndex 5 L := hn_le_eL
      _ ≤ localRamificationIndex 5 L * localInertiaDegree 5 L :=
          Nat.le_mul_of_pos_right _ (localInertiaDegree_pos 5 L)
      _ = Module.finrank ℚ_[5] L := by
          rw [localRamificationIndex_mul_localInertiaDegree, localDegree_def]
  exact IntermediateField.eq_of_le_of_finrank_eq hLK
    (le_antisymm (Submodule.finrank_mono (show (L.toSubalgebra.toSubmodule : Submodule ℚ_[5] R) ≤
      K.toSubalgebra.toSubmodule from hLK)) hfin_ge)

end FiveAdicRamifiedRoots

section LocalFieldsClassification

private lemma card_aroots_X_pow_sub_five {n : ℕ} (hn : n ∈ corOneNset) :
    (@Multiset.toFinset _ (Classical.decEq _)
      ((Polynomial.X ^ n - Polynomial.C (5 : ℤ)).aroots (AlgebraicClosure ℚ_[5]))).card = n := by
  classical
  let R := AlgebraicClosure ℚ_[5]
  have hn3 : 3 ≤ n := (mem_corOneNset_props hn).1
  have hsep : ((Polynomial.X ^ n - Polynomial.C (5 : ℤ)).map (algebraMap ℤ R)).Separable := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    exact Polynomial.separable_X_pow_sub_C (5 : R) (by exact_mod_cast (by omega : n ≠ 0))
      (by norm_num)
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _),
    Polynomial.natDegree_X_pow_sub_C]

/-- Classification of `5`-adic fields generated by the conjugates of any root `α` of
`corOnePolyPert`: every `K ∈ Q_{5, α}` contains at least `60000` conjugates and has residue field
cardinality `5`, and a subset `T ⊆ Q_{5, α}` satisfies `∑ K ∈ T, 1 / e_K = 95`. -/
theorem fiveAdic_root_structure (ip : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[5])
    {α : AlgebraicClosure ℚ} (hα : Polynomial.aeval α corOnePolyPert = 0) :
    (∀ K ∈ generatedLocalFields 5 ip α, corOneBaseCount ≤ (inLocalFieldSet 5 ip K α).card ∧
      ∃ _ : FiniteDimensional ℚ_[5] K, localResidueCard 5 K = 5) ∧
    ∃ T : Finset (IntermediateField ℚ_[5] (AlgebraicClosure ℚ_[5])),
      ∃ hT : T ⊆ generatedLocalFields 5 ip α, (∑ K ∈ T.attach,
        (let _ := finiteDimensional_of_mem_generatedLocalFields 5 ip K.1 (hT K.2)
         (1 : ℝ) / (localRamificationIndex 5 K.1 : ℝ))) = 95 := by
  classical
  let R := AlgebraicClosure ℚ_[5]
  obtain ⟨-, hα_alg, -, -, hminQ, -, hdeg⟩ := corOnePolyPert_root_properties α hα
  obtain ⟨z, hz_mem, hz_inj⟩ := exists_distinct_fiveAdic_bot_roots
  let rootsOf : ℕ → Finset R := fun n ↦
    @Multiset.toFinset _ (Classical.decEq _) ((Polynomial.X ^ n - Polynomial.C (5 : ℤ)).aroots R)
  let S_ram : Finset (Σ n : ℕ, R) := corOneNset.sigma rootsOf
  have hS_pow : ∀ s ∈ S_ram, s.1 ∈ corOneNset ∧ s.2 ^ s.1 = (5 : R) := fun s hs ↦ by
    rw [Finset.mem_sigma] at hs
    have h2 := (Polynomial.mem_aroots.mp (Multiset.mem_toFinset.mp hs.2)).2
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast,
      Int.cast_ofNat, sub_eq_zero] at h2
    exact ⟨hs.1, h2⟩
  let K_of : (Σ n : ℕ, R) → IntermediateField ℚ_[5] R := fun s ↦
    IntermediateField.adjoin ℚ_[5] ({s.2} : Set R)
  have hK_inv : ∀ s ∈ S_ram, FiniteDimensional ℚ_[5] (K_of s) ∧ localDegree 5 (K_of s) = s.1 ∧
      localRamificationIndex 5 (K_of s) = s.1 ∧ localResidueCard 5 (K_of s) = 5 := by
    intro s hs
    obtain ⟨hn, hpow⟩ := hS_pow s hs
    obtain ⟨hfin, hd, he, _, hq, -⟩ :=
      eisenstein_X_pow_sub_natCast_invariants (by have := (mem_corOneNset_props hn).1; omega) hpow
    exact ⟨hfin, hd, he, hq⟩
  have hK_inj : Set.InjOn K_of S_ram := fun s₁ hs₁ s₂ hs₂ hKeq ↦ by
    obtain ⟨hn₁, hpow₁⟩ := hS_pow s₁ hs₁
    obtain ⟨-, hpow₂⟩ := hS_pow s₂ hs₂
    have hn_eq : s₁.1 = s₂.1 := by rw [← (hK_inv s₁ hs₁).2.1, hKeq, (hK_inv s₂ hs₂).2.1]
    obtain ⟨hn3, hn5, hcop⟩ := mem_corOneNset_props hn₁
    have hγ_eq := eq_of_root_X_pow_sub_natCast_adjoin_eq (p := 5) (n := s₁.1)
      (by omega) hn5 hcop hpow₁ (hn_eq ▸ hpow₂) hKeq
    rcases s₁ with ⟨n₁, γ₁⟩
    rcases s₂ with ⟨n₂, γ₂⟩
    dsimp only at hn_eq hγ_eq
    subst hn_eq
    subst hγ_eq
    rfl
  let β_of : (Σ n : ℕ, R) → R := fun s ↦ if hs : s ∈ S_ram then
    Classical.choose (exists_ramified_root_of_gamma (hS_pow s hs).1 (hS_pow s hs).2) else 0
  have hβ_spec : ∀ s ∈ S_ram, Polynomial.aeval (β_of s) corOnePolyPert = 0 ∧
      IntermediateField.adjoin ℚ_[5] ({β_of s} : Set R) = K_of s := fun s hs ↦ by
    simpa [β_of, hs] using
      Classical.choose_spec (exists_ramified_root_of_gamma (hS_pow s hs).1 (hS_pow s hs).2)
  have hβ_inj : Set.InjOn β_of S_ram := fun s₁ hs₁ s₂ hs₂ hβeq ↦
    hK_inj hs₁ hs₂ (by rw [← (hβ_spec s₁ hs₁).2, hβeq, (hβ_spec s₂ hs₂).2])
  let W_bot : Finset R := (Finset.Icc 1 corOneBaseCount).image z
  let W_ram : Finset R := S_ram.image β_of
  have hdisj : Disjoint W_bot W_ram := Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨s, hs, hβeq⟩ := Finset.mem_image.mp hw₂
    have hK_bot : K_of s = ⊥ := (hβeq.symm ▸ (hβ_spec s hs).2).symm.trans (le_antisymm
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (hz_mem j hj).1)) bot_le)
    have hdeg_s := (hK_inv s hs).2.1
    rw [hK_bot, localDegree_bot_eq_one] at hdeg_s
    have hn3 : 3 ≤ s.1 := (mem_corOneNset_props (hS_pow s hs).1).1
    omega
  let W : Finset R := W_bot ∪ W_ram
  have hW_sub : W ⊆ (conjugateSet α).image ip := fun w hw ↦ by
    have hroot : Polynomial.aeval w corOnePolyPert = 0 := by
      rcases Finset.mem_union.mp hw with hw₁ | hw₂
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw₁; exact (hz_mem j hj).2
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw₂; exact (hβ_spec s hs).1
    obtain ⟨c, hc, hce⟩ := exists_conjugate_map_eq_of_aeval_zero ip hα_alg hminQ hroot
    exact Finset.mem_image.mpr ⟨c, hc, hce⟩
  have himg_eq : (conjugateSet α).image ip = W := by
    refine (Finset.eq_of_subset_of_card_le hW_sub ?_).symm
    rw [Finset.card_image_of_injective (f := (ip : AlgebraicClosure ℚ → R)) _ ip.injective,
      card_conjugateSet_eq_natDegree α, hdeg, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hz_inj, Finset.card_image_of_injOn hβ_inj, Nat.card_Icc,
      Finset.card_sigma, Finset.sum_congr rfl fun n hn ↦ card_aroots_X_pow_sub_five hn,
      show corOneBaseCount + 1 - 1 = corOneBaseCount by omega, corOneDegree_def]
  have hbot_in : corOneBaseCount ≤ (inLocalFieldSet 5 ip ⊥ α).card := by
    have hsub : W_bot ⊆ (inLocalFieldSet 5 ip ⊥ α).image ip := fun w hw ↦ by
      have hw' : w ∈ W := Finset.mem_union_left W_ram hw
      rw [← himg_eq] at hw'
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hw'
      obtain ⟨j, hj, hzj⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image.mpr
        ⟨c, (mem_inLocalFieldSet_iff 5 ip ⊥ α c).mpr ⟨hc, hce.symm ▸ hzj ▸ (hz_mem j hj).1⟩, hce⟩
    calc corOneBaseCount = W_bot.card := by
          rw [Finset.card_image_of_injOn hz_inj, Nat.card_Icc]; omega
      _ ≤ ((inLocalFieldSet 5 ip ⊥ α).image ip).card := Finset.card_le_card hsub
      _ = (inLocalFieldSet 5 ip ⊥ α).card :=
          Finset.card_image_of_injective (f := (ip : AlgebraicClosure ℚ → R)) _ ip.injective
  have hT_sub : S_ram.image K_of ⊆ generatedLocalFields 5 ip α := fun K hK ↦ by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hK
    have hw' : β_of s ∈ W := Finset.mem_union_right W_bot (Finset.mem_image_of_mem _ hs)
    rw [← himg_eq] at hw'
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hw'
    exact (mem_generatedLocalFields_iff 5 ip (K_of s) α).mpr
      ⟨c, hc, by rw [hce, (hβ_spec s hs).2]⟩
  refine ⟨fun K hK ↦ ⟨hbot_in.trans (Finset.card_le_card (inLocalFieldSet_mono 5 ip bot_le α)),
      finiteDimensional_of_mem_generatedLocalFields 5 ip K hK, ?_⟩, S_ram.image K_of, hT_sub, ?_⟩
  · obtain ⟨c, hc, hKc⟩ := (mem_generatedLocalFields_iff 5 ip K α).mp hK
    rcases Finset.mem_union.mp (himg_eq ▸ Finset.mem_image_of_mem ip hc) with hw₁ | hw₂
    · obtain ⟨j, hj, hzj⟩ := Finset.mem_image.mp hw₁
      have hbot_eq : K = ⊥ := hKc ▸ le_antisymm (IntermediateField.adjoin_le_iff.mpr
        (Set.singleton_subset_iff.mpr (hzj ▸ (hz_mem j hj).1))) bot_le
      subst hbot_eq
      exact localResidueCard_bot_eq 5
    · obtain ⟨s, hs, hβeq⟩ := Finset.mem_image.mp hw₂
      have hKs : K = K_of s := hKc ▸ hβeq ▸ (hβ_spec s hs).2
      subst hKs
      exact (hK_inv s hs).2.2.2
  · let invE : IntermediateField ℚ_[5] R → ℝ := fun K ↦
      if hK : K ∈ S_ram.image K_of then
        let _ := finiteDimensional_of_mem_generatedLocalFields 5 ip K (hT_sub hK)
        (1 : ℝ) / (localRamificationIndex 5 K : ℝ)
      else 0
    calc (∑ K ∈ (S_ram.image K_of).attach,
          let _ := finiteDimensional_of_mem_generatedLocalFields 5 ip K.1 (hT_sub K.2)
          (1 : ℝ) / (localRamificationIndex 5 K.1 : ℝ))
        = ∑ K ∈ (S_ram.image K_of).attach, invE K.1 :=
          Finset.sum_congr rfl fun K _ ↦ by dsimp only [invE]; rw [dite_eq_left K.2]
      _ = ∑ K ∈ S_ram.image K_of, invE K := Finset.sum_attach _ invE
      _ = ∑ s ∈ S_ram, invE (K_of s) := Finset.sum_image hK_inj
      _ = ∑ s ∈ S_ram, (1 : ℝ) / (s.1 : ℝ) := Finset.sum_congr rfl fun s hs ↦ by
          dsimp only [invE]; rw [dite_eq_left (Finset.mem_image_of_mem _ hs), (hK_inv s hs).2.2.1]
      _ = ∑ n ∈ corOneNset, ∑ _γ ∈ rootsOf n, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_sigma (s := corOneNset) (t := rootsOf)
            (f := fun s : Σ n : ℕ, R ↦ (1 : ℝ) / (s.1 : ℝ))
      _ = 95 := by
          have hinner : ∀ n ∈ corOneNset, (∑ _γ ∈ rootsOf n, (1 : ℝ) / (n : ℝ)) = 1 :=
            fun n hn ↦ by
              have hn3 : 3 ≤ n := (mem_corOneNset_props hn).1
              rw [Finset.sum_const, nsmul_eq_mul, card_aroots_X_pow_sub_five hn, mul_one_div,
                div_self (Nat.cast_ne_zero.mpr (by omega))]
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one, corOneNset_card]
          norm_num

end LocalFieldsClassification

end Papers.arxiv_2507_20141
