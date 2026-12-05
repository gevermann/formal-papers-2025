module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Reis, "Iterating additive polynomials
   over finite fields", arXiv:2502.19141, https://arxiv.org/abs/2502.19141, DOI:
   https://doi.org/10.1017/S0013091525000173. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2502_19141.Basic
public import Papers.arxiv_2502_19141.RemarkLinearLower

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Main Theorem: Splitting Degree Bounds, Limit Constants, and Cluster Points

This module formalizes items (i)–(v) of Theorem 1.2 (`\label{thm:main}`) and Eq. (`\label{eq:exp}`)
of Reis (arXiv:2502.19141) under standard Lean axioms, together with the additive evaluation
endomorphism on `extField K M`:
* `splittingDegIter_mul_char`, `splittingDegIter_char_pow_le`,
  `exists_splittingDegIter_eq_mul_char_pow`: item (i) and Eq. (`eq:exp`).
* `splittingDegIter_add_C_mem`: item (ii) for affine shifts $A + C\,b$.
* `splittingRatio`, `plateauMax`, `limitConstant`: the ratio $\gamma_A(n) = s_A(n)/n$, plateau
  maxima $s_i$, and limiting constant $c_A > 0$.
* `bddAbove_splittingRatio_additive`, `clusterPts_splittingRatio_eq_Icc`,
  `bddAbove_splittingRatio_affine`, `clusterPts_splittingRatio_affine_subset_Icc`,
  `limitConstant_polyIterate`: items (iii)–(v).
* `additiveEvalAddEnd`: the additive evaluation endomorphism induced by $A$ on `extField K M`.
-/

@[expose] public section

namespace Papers.arxiv_2502_19141

open Polynomial

/-! ### 1. Multiplicative $p$-Step Property and $p$-Power Decomposition (`eq:exp`) -/

section ItemOne

private lemma polyIterate_ne_zero_of_natDegree_pos {K : Type*} [Field K] {F : K[X]}
    (hF : 1 ≤ F.natDegree) (m : ℕ) : F.polyIterate m ≠ 0 := fun h0 ↦ by
  have hd := natDegree_polyIterate F m; rw [h0, natDegree_zero] at hd
  exact (Nat.one_le_pow m _ hF).not_gt (by omega)

private lemma comp_eq_aeval {K : Type*} [Field K] (P Q : K[X]) : P.comp Q = aeval Q P := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, map_add, hf, hg]
  | monomial n a => rw [monomial_comp, aeval_monomial, Polynomial.algebraMap_eq]

private lemma comp_comm_polyIterate_left {K : Type*} [CommSemiring K] {P Q : K[X]}
    (hPQ : P.comp Q = Q.comp P) (k : ℕ) :
    (P.polyIterate k).comp Q = Q.comp (P.polyIterate k) := by
  induction k with
  | zero => simp only [polyIterate_zero, X_comp, comp_X]
  | succ k ih => rw [polyIterate_succ, comp_assoc, ih, ← comp_assoc, hPQ, comp_assoc]

private lemma polyIterate_comp_of_comm {K : Type*} [CommSemiring K] {P Q : K[X]}
    (hPQ : P.comp Q = Q.comp P) (k : ℕ) :
    (P.comp Q).polyIterate k = (P.polyIterate k).comp (Q.polyIterate k) := by
  induction k with
  | zero => simp only [polyIterate_zero, X_comp]
  | succ k ih =>
    rw [polyIterate_succ, ih, comp_assoc, ← comp_assoc Q, ← comp_comm_polyIterate_left hPQ k,
      comp_assoc, ← polyIterate_succ, ← comp_assoc, ← polyIterate_succ]

/-- For nonzero additive $A \in K[X]$ and $n \ge 1$,
$s_A(n \cdot \mathrm{ringChar}(K)) \in \{s_A(n), \mathrm{ringChar}(K) \cdot s_A(n)\}$. -/
theorem splittingDegIter_mul_char {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    splittingDegIter K A (n * ringChar K) = splittingDegIter K A n ∨
      splittingDegIter K A (n * ringChar K) = ringChar K * splittingDegIter K A n := by
  have hp := CharP.prime_ringChar K; set p := ringChar K; set s := splittingDegIter K A n
  have hs := splittingDeg_pos K (A.polyIterate n); have hAdeg := hA.natDegree_pos hA0
  have hAn0 := polyIterate_ne_zero_of_natDegree_pos hAdeg n
  have hAnp0 := polyIterate_ne_zero_of_natDegree_pos hAdeg (n * p)
  obtain ⟨r, B, hB, hcomp⟩ := ((splits_extField_tfae_frobeniusDiffPoly (hA.polyIterate n)
    hAn0 hs).out 1 3).mp (splits_extField_splittingDeg K (A.polyIterate n))
  have hAB := iterate_comp_comm_of_qLinearized_primeField hA hn rfl hAn0
    (isQLinearized_frobeniusDiffPoly s r) (coeff_frobeniusDiffPoly_mem_primeField s r) hcomp.symm
  have hcomp_p : (B.polyIterate p).comp (A.polyIterate (n * p)) =
      frobeniusDiffPoly K (s * p) (r * p) := by
    rw [polyIterate_mul, ← polyIterate_comp_of_comm
      (comp_comm_polyIterate_left hAB n).symm p, hcomp]
    simpa only [pow_one] using polyIterate_frobeniusDiffPoly_pow_char s r 1
  have hwit : ∃ (r' : ℕ) (B' : K[X]), IsAdditivePoly K B' ∧
      B'.comp (A.polyIterate (n * p)) = frobeniusDiffPoly K (s * p) r' :=
    ⟨r * p, B.polyIterate p, hB.polyIterate p, hcomp_p⟩
  have hdvd_mul : splittingDegIter K A (n * p) ∣ s * p := by
    rw [splittingDegIter_def, splittingDeg_dvd_iff (Nat.mul_pos hs hp.pos)]
    exact ((splits_extField_tfae_frobeniusDiffPoly (hA.polyIterate (n * p)) hAnp0
      (Nat.mul_pos hs hp.pos)).out 3 1).mp hwit
  obtain ⟨d, hd⟩ := splittingDegIter_dvd_of_le hA.eval_zero hn (Nat.le_mul_of_pos_right n hp.pos)
  rw [hd] at hdvd_mul ⊢
  exact (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mul_dvd_mul_left hs hdvd_mul)).imp
    (fun h ↦ by rw [h, mul_one]) (fun h ↦ by rw [h, mul_comm])

private lemma exists_splittingDegIter_char_pow_eq {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) (j : ℕ) : ∃ k ≤ j,
    splittingDegIter K A (ringChar K ^ j) = splittingDegIter K A 1 * ringChar K ^ k := by
  induction j with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ j ih =>
    obtain ⟨k, hkj, hk⟩ := ih
    rcases splittingDegIter_mul_char hA hA0
        (Nat.one_le_pow j _ (CharP.prime_ringChar K).pos) with h | h
    · exact ⟨k, Nat.le_succ_of_le hkj, by rw [pow_succ, h, hk]⟩
    · exact ⟨k + 1, Nat.succ_le_succ hkj, by rw [pow_succ, h, hk, pow_succ]; ring⟩

/-- For nonzero additive $A \in K[X]$ and $j \ge 0$,
$s_A(\mathrm{ringChar}(K)^j) \le s_A(1) \cdot \mathrm{ringChar}(K)^j$. -/
theorem splittingDegIter_char_pow_le {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) (j : ℕ) :
    splittingDegIter K A (ringChar K ^ j) ≤ splittingDegIter K A 1 * ringChar K ^ j := by
  obtain ⟨k, hkj, hk⟩ := exists_splittingDegIter_char_pow_eq hA hA0 j
  exact hk ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (CharP.prime_ringChar K).pos hkj)

/-- For nonzero additive $A \in K[X]$ and $n \ge 1$, there exists $i < \log_p n + 1$ such that
$s_A(n) = s_A(1) \cdot p^i$, where $p = \mathrm{ringChar}(K)$. -/
theorem exists_splittingDegIter_eq_mul_char_pow {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃ i : ℕ, (i : ℝ) < Real.logb (ringChar K) n + 1 ∧
      splittingDegIter K A n = splittingDegIter K A 1 * ringChar K ^ i := by
  have hp := CharP.prime_ringChar K; set p := ringChar K
  have hp_real : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  let j : ℕ := Nat.ceil (Real.logb p n)
  have hj_lt := Nat.ceil_lt_add_one (Real.logb_nonneg hp_real (Nat.one_le_cast.mpr hn))
  have h1 := (Real.logb_le_iff_le_rpow hp_real (Nat.cast_pos.mpr hn)).mp (Nat.le_ceil _)
  have hle_pow : n ≤ p ^ j := by exact_mod_cast
    (by simpa only [Real.rpow_natCast, Nat.cast_pow] using h1 : (n : ℝ) ≤ ((p ^ j : ℕ) : ℝ))
  obtain ⟨k, hkj, hpow_eq⟩ := exists_splittingDegIter_char_pow_eq hA hA0 j
  obtain ⟨d, hd⟩ := splittingDegIter_dvd_of_le hA.eval_zero le_rfl hn
  have hdvd2 := splittingDegIter_dvd_of_le hA.eval_zero hn hle_pow
  rw [hpow_eq, hd] at hdvd2
  obtain ⟨i, hik, hi_eq⟩ := (Nat.dvd_prime_pow hp).mp
    (Nat.dvd_of_mul_dvd_mul_left (splittingDeg_pos K _) hdvd2)
  exact ⟨i, lt_of_le_of_lt (Nat.cast_le.mpr (hik.trans hkj)) hj_lt, by rw [hd, hi_eq]⟩

end ItemOne

/-! ### 2. Affine Splitting Degrees -/

section ItemTwo

private lemma eval_frobeniusDiffPoly_eq_zero_of_finite {K : Type*} [Field K] [Finite K]
    (T r : ℕ) (c : K) : (frobeniusDiffPoly K T r).eval c = 0 := by
  let _ := Fintype.ofFinite K
  have hcard : ∀ m : ℕ, c ^ Nat.card K ^ m = c := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, ih, Nat.card_eq_fintype_card, FiniteField.pow_card]
  rw [frobeniusDiffPoly_eq_pow, eval_pow, frobeniusDiffPoly_def, add_zero, pow_zero, pow_one,
    eval_sub, eval_pow, eval_X, hcard T, sub_self, zero_pow (pow_ne_zero r Finite.card_pos.ne')]

private lemma splits_extField_frobeniusDiffPoly {K : Type*} [Field K] [Finite K]
    {M : ℕ} (hM : 1 ≤ M) (R : ℕ) :
    ((frobeniusDiffPoly K M R).map (algebraMap K (extField K M))).Splits := by
  have hmem : ∃ r : ℕ, frobeniusDiffPoly K M R ∣ frobeniusDiffPoly K M r := ⟨R, dvd_refl _⟩
  exact ((splits_extField_tfae_frobeniusDiffPoly (isAdditivePoly_frobeniusDiffPoly M R)
    (frobeniusDiffPoly_ne_zero hM R) hM).out 2 1).mp hmem

private lemma polyIterate_dvd_of_coeff_zero {K : Type*} [CommRing K] {F : K[X]}
    (h0 : F.coeff 0 = 0) {j n : ℕ} (hjn : j ≤ n) : F.polyIterate j ∣ F.polyIterate n := by
  obtain ⟨Q, hQ⟩ : X ∣ F := X_dvd_iff.mpr h0
  induction hjn with
  | refl => exact dvd_refl _
  | @step m _ ih =>
    exact dvd_trans ih ⟨Q.comp (F.polyIterate m), by rw [polyIterate_succ]; nth_rw 1 [hQ]; simp⟩

/-- For nonzero additive $A \in K[X]$, $b \in K$, and $n \ge 1$,
$s_{A + C\,b}(n) \in \{s_A(n), \mathrm{ringChar}(K) \cdot s_A(n)\}$. -/
theorem splittingDegIter_add_C_mem {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) (b : K) {n : ℕ} (hn : 1 ≤ n) :
    splittingDegIter K (A + C b) n = splittingDegIter K A n ∨
      splittingDegIter K (A + C b) n = ringChar K * splittingDegIter K A n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hp := CharP.prime_ringChar K; set p := ringChar K
  set T := splittingDegIter K A (m + 1); set S := splittingDegIter K (A + C b) (m + 1)
  have hT := splittingDeg_pos K (A.polyIterate (m + 1))
  have hS := splittingDeg_pos K ((A + C b).polyIterate (m + 1))
  have hAb_deg : 1 ≤ (A + C b).natDegree := by rw [natDegree_add_C]; exact hA.natDegree_pos hA0
  have hAbn0 := polyIterate_ne_zero_of_natDegree_pos hAb_deg (m + 1)
  have hAn0 := polyIterate_ne_zero_of_natDegree_pos (hA.natDegree_pos hA0) (m + 1)
  obtain ⟨β, hβ⟩ := exists_polyIterate_eq_add_C hA b; have hβn := hβ (m + 1)
  have hdvd_TS : T ∣ S := by
    have hsp_S := splits_extField_splittingDeg K ((A + C b).polyIterate (m + 1))
    obtain ⟨z₀, hz₀⟩ := hsp_S.exists_eval_eq_zero (natDegree_pos_iff_degree_pos.mp (by
      rw [natDegree_map_eq_of_injective (algebraMap K (extField K S)).injective,
        natDegree_polyIterate]; exact Nat.one_le_pow (m + 1) _ hAb_deg)).ne'
    let z : AlgebraicClosure K := z₀
    have hz_add : aeval z (A.polyIterate (m + 1)) +
        algebraMap K (AlgebraicClosure K) (β (m + 1)) = 0 := by
      have hz_eval : aeval z ((A + C b).polyIterate (m + 1)) = 0 := by
        change aeval (algebraMap (extField K S) (AlgebraicClosure K) z₀) _ = 0
        rw [aeval_algebraMap_apply, aeval_def, eval₂_eq_eval_map, hz₀, map_zero]
      simpa only [hβn, map_add, aeval_C] using hz_eval
    dsimp only [T]; rw [splittingDegIter_def, splittingDeg_dvd_iff hS]
    refine IntermediateField.splits_of_splits (IsAlgClosed.splits _) fun w hw ↦ ?_
    exact (show w = (z + w) - z by ring) ▸ (extField K S).sub_mem
      ((IntermediateField.splits_iff_mem (IsAlgClosed.splits _)).mp hsp_S _ (mem_rootSet.mpr
        ⟨hAbn0, by rw [hβn, map_add, (hA.polyIterate (m + 1)).aeval_add, aeval_C,
          (mem_rootSet.mp hw).2, add_zero, hz_add]⟩)) z₀.2
  have hdvd_SpT : S ∣ p * T := by
    obtain ⟨r, B, hB, hcomp⟩ := ((splits_extField_tfae_frobeniusDiffPoly (hA.polyIterate (m + 1))
      hAn0 hT).out 1 3).mp (splits_extField_splittingDeg K (A.polyIterate (m + 1)))
    set Fₙ := (A + C b).polyIterate (m + 1); set S_Tr := frobeniusDiffPoly K T r
    have hS_add := isAdditivePoly_frobeniusDiffPoly (K := K) T r
    have hS_comp_B : (S_Tr.comp B).comp Fₙ = S_Tr.polyIterate 2 := by
      have hB_F : B.comp Fₙ = S_Tr + C (B.eval (β (m + 1))) := by
        dsimp only [S_Tr]
        rw [hβn, comp_eq_aeval, hB.aeval_add, ← comp_eq_aeval, ← comp_eq_aeval, comp_C, hcomp]
      rw [comp_assoc, hB_F, comp_eq_aeval, hS_add.aeval_add, ← comp_eq_aeval, ← comp_eq_aeval,
        comp_C, eval_frobeniusDiffPoly_eq_zero_of_finite, C_0, add_zero, polyIterate_two]
    obtain ⟨Q, hQ⟩ : X ∣ S_Tr.comp B := X_dvd_iff.mpr (hS_add.comp hB).coeff_zero_eq_zero
    have hFn_dvd : Fₙ ∣ frobeniusDiffPoly K (T * p) (r * p) :=
      (by simpa only [pow_one] using polyIterate_frobeniusDiffPoly_pow_char T r 1 :
        S_Tr.polyIterate p = _) ▸ dvd_trans (hS_comp_B ▸ ⟨Q.comp Fₙ, by rw [hQ, mul_comp, X_comp]⟩)
        (polyIterate_dvd_of_coeff_zero hS_add.coeff_zero_eq_zero hp.two_le)
    have hTp := Nat.mul_pos hT hp.pos
    dsimp only [S, Fₙ]; rw [splittingDegIter_def, mul_comm p T, splittingDeg_dvd_iff hTp]
    exact (splits_extField_frobeniusDiffPoly hTp (r * p)).of_dvd
      (map_ne_zero (frobeniusDiffPoly_ne_zero hTp (r * p))) (Polynomial.map_dvd _ hFn_dvd)
  obtain ⟨d, hd⟩ := hdvd_TS; rw [hd] at hdvd_SpT ⊢; rw [mul_comm p T] at hdvd_SpT
  exact (hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mul_dvd_mul_left hT hdvd_SpT)).imp
    (fun h ↦ by rw [h, mul_one]) (fun h ↦ by rw [h, mul_comm])

end ItemTwo

/-! ### 3. Plateau Sequence $s_i$, Splitting Ratio $\gamma_A$, and Limit Constant $c_A$ -/

section PlateauAndConstant

/-- If $A \in K[X]$ is not of the form $C\,a \cdot X^{\mathrm{ringChar}(K)^h}$, then $A \ne 0$. -/
theorem ne_zero_of_not_exceptionalAdditive {K : Type*} [Field K] {A : K[X]}
    (hne : ¬ IsExceptionalAdditive K A) : A ≠ 0 := fun h0 ↦ hne ⟨0, 0, by simp [h0]⟩

/-- A non-exceptional additive polynomial over a finite field $K$ has positive degree. -/
theorem one_le_natDegree_of_not_exceptionalAdditive {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) : 1 ≤ A.natDegree :=
  hA.natDegree_pos (ne_zero_of_not_exceptionalAdditive hne)

/-- A non-exceptional additive polynomial over a finite field $K$ is not exceptional for
iteration. -/
theorem not_isExceptionalIterPoly_of_not_exceptionalAdditive {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) :
    ¬ IsExceptionalIterPoly K A := by
  simpa only [C_0, add_zero] using not_isExceptionalIterPoly_of_affine hA hne 0

variable (K : Type*) [Field K] [Finite K]

/-- The splitting ratio $\gamma_F(n) = s_F(n) / n$. -/
noncomputable def splittingRatio (F : K[X]) (n : ℕ) : ℝ := (splittingDegIter K F n : ℝ) / n

/-- Definitional unfolding of `splittingRatio`. -/
theorem splittingRatio_def (F : K[X]) (n : ℕ) :
    splittingRatio K F n = (splittingDegIter K F n : ℝ) / n := rfl

/-- The splitting ratio `splittingRatio K F n` is always nonnegative. -/
theorem splittingRatio_nonneg (F : K[X]) (n : ℕ) : 0 ≤ splittingRatio K F n := by
  rw [splittingRatio_def]; positivity

/-- The $i$-th plateau maximum
$s_i = \max \{j > 0 : s_A(j) = s_A(1) \cdot \mathrm{ringChar}(K)^i\}$. -/
noncomputable def plateauMax (A : K[X]) (i : ℕ) : ℕ :=
  sSup {j : ℕ | 0 < j ∧ splittingDegIter K A j = splittingDegIter K A 1 * ringChar K ^ i}

/-- Definitional unfolding of `plateauMax`. -/
theorem plateauMax_def (A : K[X]) (i : ℕ) : plateauMax K A i =
    sSup {j : ℕ | 0 < j ∧ splittingDegIter K A j = splittingDegIter K A 1 * ringChar K ^ i} := rfl

variable {K}

private lemma plateauSet_bddAbove {A : K[X]} (hA : IsAdditivePoly K A)
    (hne : ¬ IsExceptionalAdditive K A) (i : ℕ) :
    BddAbove {j : ℕ | 0 < j ∧ splittingDegIter K A j =
      splittingDegIter K A 1 * ringChar K ^ i} := by
  obtain ⟨c, hc_pos, hlow⟩ := exists_splittingDegIter_div_ge_of_not_exceptional
    (one_le_natDegree_of_not_exceptionalAdditive hA hne)
    (not_isExceptionalIterPoly_of_not_exceptionalAdditive hA hne)
  refine ⟨Nat.ceil (((splittingDegIter K A 1 * ringChar K ^ i : ℕ) : ℝ) / c), ?_⟩
  rintro j ⟨hj_pos, hj_eq⟩
  have hmul := (le_div_iff₀ (by exact_mod_cast hj_pos : (0 : ℝ) < j)).mp (hlow j hj_pos)
  rw [hj_eq] at hmul
  exact Nat.cast_le.mp (((le_div_iff₀ hc_pos).mpr (by linarith)).trans (Nat.le_ceil _))

private lemma plateau_mul_char_mem {A : K[X]} (hA : IsAdditivePoly K A)
    (hne : ¬ IsExceptionalAdditive K A) (i : ℕ)
    (hne_i : ({j : ℕ | 0 < j ∧ splittingDegIter K A j =
      splittingDegIter K A 1 * ringChar K ^ i}).Nonempty) :
    ringChar K * plateauMax K A i ∈ {j : ℕ | 0 < j ∧ splittingDegIter K A j =
      splittingDegIter K A 1 * ringChar K ^ (i + 1)} := by
  have hp := CharP.prime_ringChar K
  have hs_mem := Nat.sSup_mem hne_i (plateauSet_bddAbove hA hne i)
  rw [← plateauMax_def] at hs_mem
  have hs_pos : 1 ≤ plateauMax K A i := hs_mem.1
  have hlt := lt_mul_of_one_lt_right hs_pos hp.one_lt
  rcases splittingDegIter_mul_char hA (ne_zero_of_not_exceptionalAdditive hne) hs_pos with
      hsame | hmul
  · exact absurd (le_csSup (plateauSet_bddAbove hA hne i)
      ⟨Nat.mul_pos hs_pos hp.pos, hsame.trans hs_mem.2⟩) (by rw [← plateauMax_def]; omega)
  · exact ⟨Nat.mul_pos hp.pos hs_pos, by rw [mul_comm, hmul, hs_mem.2, pow_succ]; ring⟩

private lemma plateauSet_nonempty {A : K[X]} (hA : IsAdditivePoly K A)
    (hne : ¬ IsExceptionalAdditive K A) (i : ℕ) :
    ({j : ℕ | 0 < j ∧ splittingDegIter K A j =
      splittingDegIter K A 1 * ringChar K ^ i}).Nonempty := by
  induction i with
  | zero => exact ⟨1, Nat.zero_lt_one, by simp⟩
  | succ i ih => exact ⟨_, plateau_mul_char_mem hA hne i ih⟩

/-- Every plateau maximum `plateauMax K A i` is at least $1$. -/
theorem plateauMax_pos {A : K[X]} (hA : IsAdditivePoly K A)
    (hne : ¬ IsExceptionalAdditive K A) (i : ℕ) : 1 ≤ plateauMax K A i :=
  (Nat.sSup_mem (plateauSet_nonempty hA hne i) (plateauSet_bddAbove hA hne i)).1

/-- At the $i$-th plateau maximum $s_i$, $s_A(s_i) = s_A(1) \cdot \mathrm{ringChar}(K)^i$. -/
theorem splittingDegIter_plateauMax {A : K[X]} (hA : IsAdditivePoly K A)
    (hne : ¬ IsExceptionalAdditive K A) (i : ℕ) :
    splittingDegIter K A (plateauMax K A i) = splittingDegIter K A 1 * ringChar K ^ i :=
  (Nat.sSup_mem (plateauSet_nonempty hA hne i) (plateauSet_bddAbove hA hne i)).2

/-- Successive plateau maxima satisfy $\mathrm{ringChar}(K) \cdot s_i \le s_{i+1}$. -/
theorem plateauMax_succ_ge_char_mul {A : K[X]} (hA : IsAdditivePoly K A)
    (hne : ¬ IsExceptionalAdditive K A) (i : ℕ) :
    ringChar K * plateauMax K A i ≤ plateauMax K A (i + 1) :=
  le_csSup (plateauSet_bddAbove hA hne (i + 1))
    (plateau_mul_char_mem hA hne i (plateauSet_nonempty hA hne i))

/-- The sequence `i ↦ plateauMax K A i` is strictly increasing. -/
theorem plateauMax_strictMono {A : K[X]} (hA : IsAdditivePoly K A)
    (hne : ¬ IsExceptionalAdditive K A) : StrictMono (plateauMax K A) :=
  strictMono_nat_of_lt_succ fun i ↦ lt_of_lt_of_le
    (lt_mul_of_one_lt_left (plateauMax_pos hA hne i) (CharP.prime_ringChar K).one_lt)
    (plateauMax_succ_ge_char_mul hA hne i)

/-- For $s_i < n \le s_{i+1}$, $s_A(n) = s_A(1) \cdot \mathrm{ringChar}(K)^{i+1}$. -/
theorem splittingDegIter_eq_of_lt_le_plateauMax {A : K[X]} (hA : IsAdditivePoly K A)
    (hne : ¬ IsExceptionalAdditive K A) {i n : ℕ}
    (hlo : plateauMax K A i < n) (hhi : n ≤ plateauMax K A (i + 1)) :
    splittingDegIter K A n = splittingDegIter K A 1 * ringChar K ^ (i + 1) := by
  have hp := CharP.prime_ringChar K; have hn_pos : 1 ≤ n := by omega
  obtain ⟨j, _, hj⟩ := exists_splittingDegIter_eq_mul_char_pow hA
    (ne_zero_of_not_exceptionalAdditive hne) hn_pos
  have hdvd_lo := splittingDegIter_dvd_of_le hA.eval_zero (plateauMax_pos hA hne i) hlo.le
  have hdvd_hi := splittingDegIter_dvd_of_le hA.eval_zero hn_pos hhi
  rw [splittingDegIter_plateauMax hA hne i, hj] at hdvd_lo
  rw [hj, splittingDegIter_plateauMax hA hne (i + 1)] at hdvd_hi
  have hM := splittingDeg_pos K (A.polyIterate 1)
  have hij := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (Nat.dvd_of_mul_dvd_mul_left hM hdvd_lo)
  have hji1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (Nat.dvd_of_mul_dvd_mul_left hM hdvd_hi)
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact absurd (le_csSup (plateauSet_bddAbove hA hne i) ⟨hn_pos, hj⟩)
      (by rw [← plateauMax_def]; omega)
  · rw [hj, show j = i + 1 by omega]

/-- The sequence `i ↦ splittingRatio K A (plateauMax K A i)` is antitone. -/
theorem splittingRatio_plateauMax_antitone {A : K[X]} (hA : IsAdditivePoly K A)
    (hne : ¬ IsExceptionalAdditive K A) :
    Antitone (fun i ↦ splittingRatio K A (plateauMax K A i)) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rw [splittingRatio_def, splittingRatio_def,
    splittingDegIter_plateauMax hA hne (i + 1), splittingDegIter_plateauMax hA hne i]
  have hp_pos : (0 : ℝ) < ringChar K := Nat.cast_pos.mpr (CharP.prime_ringChar K).pos
  have hs_pos : (0 : ℝ) < plateauMax K A i := Nat.cast_pos.mpr (plateauMax_pos hA hne i)
  have hmul_le : (ringChar K : ℝ) * plateauMax K A i ≤ plateauMax K A (i + 1) := by
    exact_mod_cast plateauMax_succ_ge_char_mul hA hne i
  push_cast
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hmul_le).trans_eq
    (by rw [pow_succ']; field_simp)

variable (K) in
/-- The limiting ratio $c_A = \inf_i \gamma_A(s_i)$. -/
noncomputable def limitConstant (A : K[X]) : ℝ := ⨅ i : ℕ, splittingRatio K A (plateauMax K A i)

variable (K) in
/-- Definitional unfolding of `limitConstant`. -/
theorem limitConstant_def (A : K[X]) :
    limitConstant K A = ⨅ i : ℕ, splittingRatio K A (plateauMax K A i) := rfl

/-- The limiting ratio `limitConstant K A` is strictly positive for non-exceptional additive $A$. -/
theorem limitConstant_pos {A : K[X]} (hA : IsAdditivePoly K A)
    (hne : ¬ IsExceptionalAdditive K A) : 0 < limitConstant K A := by
  obtain ⟨c, hc_pos, hlow⟩ := exists_splittingDegIter_div_ge_of_not_exceptional
    (one_le_natDegree_of_not_exceptionalAdditive hA hne)
    (not_isExceptionalIterPoly_of_not_exceptionalAdditive hA hne)
  rw [limitConstant_def]
  exact lt_of_lt_of_le hc_pos
    (le_ciInf fun i ↦ by rw [splittingRatio_def]; exact hlow _ (plateauMax_pos hA hne i))

variable (K) in
/-- Every plateau ratio `splittingRatio K A (plateauMax K A i)` dominates `limitConstant K A`. -/
theorem limitConstant_le_splittingRatio_plateauMax (A : K[X]) (i : ℕ) :
    limitConstant K A ≤ splittingRatio K A (plateauMax K A i) :=
  ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact splittingRatio_nonneg K A _⟩ i

/-- The plateau subsequence `splittingRatio K A (plateauMax K A i)` converges to
`limitConstant K A`. -/
theorem tendsto_splittingRatio_plateauMax {A : K[X]} (hA : IsAdditivePoly K A)
    (hne : ¬ IsExceptionalAdditive K A) :
    Filter.Tendsto (fun i ↦ splittingRatio K A (plateauMax K A i))
      Filter.atTop (nhds (limitConstant K A)) :=
  tendsto_atTop_ciInf (splittingRatio_plateauMax_antitone hA hne)
    ⟨0, by rintro _ ⟨i, rfl⟩; exact splittingRatio_nonneg K A _⟩

end PlateauAndConstant

/-! ### 4. Boundedness, Cluster Points, and Iteration Scaling (Items (iii)–(v)) -/

section ItemsThreeToFive

open Filter
open scoped Topology

private lemma splittingRatio_add_C_bounds {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) (b : K) {n : ℕ} (hn : 1 ≤ n) :
    splittingRatio K A n ≤ splittingRatio K (A + C b) n ∧
      splittingRatio K (A + C b) n ≤ (ringChar K : ℝ) * splittingRatio K A n := by
  have hp1 : (1 : ℝ) ≤ ringChar K := Nat.one_le_cast.mpr (CharP.prime_ringChar K).one_lt.le
  set rA := splittingRatio K A n; set rB := splittingRatio K (A + C b) n
  rcases splittingDegIter_add_C_mem hA hA0 b hn with h | h
  · have heq : rB = rA := by simp [rA, rB, splittingRatio_def, h]
    exact ⟨heq.ge, heq.le.trans (le_mul_of_one_le_left (splittingRatio_nonneg K A n) hp1)⟩
  · have heq : rB = (ringChar K : ℝ) * rA := by
      simp [rA, rB, splittingRatio_def, h, mul_div_assoc]
    exact ⟨(le_mul_of_one_le_left (splittingRatio_nonneg K A n) hp1).trans_eq heq.symm, heq.le⟩

/-- For nonzero additive $A \in K[X]$, `splittingRatio K A n ≤ splittingDegIter K A 1 * ringChar K`
for all $n$. -/
theorem splittingRatio_le_mul_char {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) (n : ℕ) :
    splittingRatio K A n ≤ (splittingDegIter K A 1 : ℝ) * (ringChar K : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [splittingRatio_def, Nat.cast_zero, div_zero]; positivity
  · obtain ⟨i, hi_lt, hi_eq⟩ := exists_splittingDegIter_eq_mul_char_pow hA hA0 hn
    have hp1 : (1 : ℝ) < ringChar K := by exact_mod_cast (CharP.prime_ringChar K).one_lt
    have hp_pos := zero_lt_one.trans hp1; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow := (Real.rpow_lt_rpow_of_exponent_lt hp1 hi_lt).le
    rw [Real.rpow_add hp_pos, Real.rpow_one, Real.rpow_logb hp_pos hp1.ne' hn_pos,
      Real.rpow_natCast] at hpow
    rw [splittingRatio_def, div_le_iff₀ hn_pos, hi_eq, Nat.cast_mul, Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans_eq (by ring)

/-- For nonzero additive $A \in K[X]$, the sequence `splittingRatio K A` is bounded above. -/
theorem bddAbove_splittingRatio_additive {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) : BddAbove (Set.range (splittingRatio K A)) :=
  ⟨_, by rintro _ ⟨n, rfl⟩; exact splittingRatio_le_mul_char hA hA0 n⟩

private lemma splittingRatio_bounds_above_plateau {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (i₀ : ℕ) {n : ℕ}
    (hn : plateauMax K A i₀ < n) :
    limitConstant K A ≤ splittingRatio K A n ∧
      splittingRatio K A n ≤ (ringChar K : ℝ) * splittingRatio K A (plateauMax K A i₀) := by
  classical
  set s := plateauMax K A; have hmono := plateauMax_strictMono hA hne
  have hex : ∃ j : ℕ, n ≤ s j := ⟨n, hmono.id_le n⟩
  have hj_le := Nat.find_spec hex
  have hi₀_lt_j : i₀ < Nat.find hex :=
    not_le.mp fun hle ↦ not_le.mpr hn (hj_le.trans (hmono.monotone hle))
  cases hj_eq : Nat.find hex with
  | zero => omega
  | succ i =>
    rw [hj_eq] at hj_le hi₀_lt_j
    have hi_lt_n : s i < n :=
      not_le.mp fun hle ↦ Nat.find_min hex (hj_eq ▸ Nat.lt_succ_self i) hle
    have hsn := splittingDegIter_eq_of_lt_le_plateauMax hA hne hi_lt_n hj_le
    refine ⟨(limitConstant_le_splittingRatio_plateauMax K A (i + 1)).trans ?_, ?_⟩
    · rw [splittingRatio_def, splittingRatio_def, splittingDegIter_plateauMax hA hne (i + 1), hsn]
      exact div_le_div_of_nonneg_left (by positivity)
        (Nat.cast_pos.mpr (lt_trans (plateauMax_pos hA hne i) hi_lt_n)) (by exact_mod_cast hj_le)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (splittingRatio_plateauMax_antitone hA hne
        (Nat.lt_succ_iff.mp hi₀_lt_j)) (Nat.cast_nonneg _))
      dsimp only
      rw [splittingRatio_def, splittingRatio_def, hsn, splittingDegIter_plateauMax hA hne i]
      push_cast
      exact (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (plateauMax_pos hA hne i))
        (by exact_mod_cast hi_lt_n.le)).trans_eq (by rw [pow_succ']; ring)

private lemma mapClusterPt_of_tendsto_atTop {f : ℕ → ℝ} {φ : ℕ → ℕ} {L : ℝ}
    (hφ : Tendsto φ atTop atTop) (hf : Tendsto (fun i ↦ f (φ i)) atTop (nhds L)) :
    MapClusterPt L atTop f := by
  rw [mapClusterPt_def]; exact ClusterPt.mono hf.mapClusterPt (Filter.map_mono (m := f) hφ)

private lemma mem_clusterPts_splittingRatio_of_Ioo {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) {α : ℝ}
    (hα1 : 1 < α) (hαp : α < (ringChar K : ℝ)) :
    MapClusterPt (α * limitConstant K A) Filter.atTop (splittingRatio K A) := by
  let s := plateauMax K A; let p : ℝ := ringChar K
  let t : ℕ → ℕ := fun i ↦ Nat.ceil (p * (s i : ℝ) / α)
  have hp_pos : 0 < p := Nat.cast_pos.mpr (CharP.prime_ringChar K).pos
  have hα_pos : 0 < α := zero_lt_one.trans hα1
  have hs_pos : ∀ i, (0 : ℝ) < s i := fun i ↦ Nat.cast_pos.mpr (plateauMax_pos hA hne i)
  have hs_atTop := (plateauMax_strictMono hA hne).tendsto_atTop
  have ht_bounds : ∀ i, s i < t i ∧ t i ≤ s (i + 1) := fun i ↦
    ⟨Nat.cast_lt.mp (lt_of_lt_of_le ((lt_div_iff₀ hα_pos).mpr
        (mul_comm (s i : ℝ) α ▸ mul_lt_mul_of_pos_right hαp (hs_pos i))) (Nat.le_ceil _)),
      (Nat.ceil_le.mpr (by rw [Nat.cast_mul]; exact div_le_self (by positivity) hα1.le)).trans
        (plateauMax_succ_ge_char_mul hA hne i)⟩
  have ht_pos : ∀ i, (0 : ℝ) < t i :=
    fun i ↦ Nat.cast_pos.mpr (Nat.zero_lt_of_lt (ht_bounds i).1)
  have ht_ratio_eq : ∀ i, splittingRatio K A (t i) =
      (p * (s i : ℝ) / (t i : ℝ)) * splittingRatio K A (s i) := fun i ↦ by
    have hsn := splittingDegIter_eq_of_lt_le_plateauMax hA hne (ht_bounds i).1 (ht_bounds i).2
    rw [splittingRatio_def, splittingRatio_def, hsn, splittingDegIter_plateauMax hA hne i]
    dsimp only [p]; push_cast; rw [pow_succ']; field_simp [(hs_pos i).ne']
  have hlo : ∀ i, α / (1 + α / (p * s i)) ≤ p * (s i : ℝ) / (t i : ℝ) := fun i ↦ by
    have hdiv := div_le_div_of_nonneg_left (mul_nonneg hp_pos.le (hs_pos i).le) (ht_pos i)
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hp_pos.le (hs_pos i).le) hα_pos.le)).le
    rwa [show p * (s i : ℝ) / (p * (s i : ℝ) / α + 1) = α / (1 + α / (p * s i)) by
      field_simp [hp_pos.ne', (hs_pos i).ne', hα_pos.ne']] at hdiv
  have hhi : ∀ i, p * (s i : ℝ) / (t i : ℝ) ≤ α := fun i ↦ by
    rw [div_le_iff₀ (ht_pos i)]
    calc p * (s i : ℝ) = α * (p * (s i : ℝ) / α) := by field_simp [hα_pos.ne']
      _ ≤ α * (t i : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hα_pos.le
  have h_low : Tendsto (fun i ↦ α / (1 + α / (p * s i))) atTop (nhds α) := by
    have h_inv : Tendsto (fun i ↦ α / (p * s i)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hs_atTop).const_mul_atTop hp_pos)
    have h1 : Tendsto (fun i ↦ α / (1 + α / (p * s i))) atTop (nhds (α / (1 + 0))) :=
      Filter.Tendsto.div tendsto_const_nhds (tendsto_const_nhds.add h_inv) (by norm_num)
    simpa only [add_zero, div_one] using h1
  exact mapClusterPt_of_tendsto_atTop (tendsto_atTop_mono (fun i ↦ (ht_bounds i).1.le) hs_atTop)
    (((tendsto_of_tendsto_of_tendsto_of_le_of_le h_low tendsto_const_nhds hlo hhi).mul
      (tendsto_splittingRatio_plateauMax hA hne)).congr fun i ↦ (ht_ratio_eq i).symm)

/-- For non-exceptional additive $A \in K[X]$, the set of cluster points of `splittingRatio K A`
equals $[c_A, p \cdot c_A]$. -/
theorem clusterPts_splittingRatio_eq_Icc {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) :
    {L : ℝ | MapClusterPt L Filter.atTop (splittingRatio K A)} =
      Set.Icc (limitConstant K A) ((ringChar K : ℝ) * limitConstant K A) := by
  set s := plateauMax K A; have hp := CharP.prime_ringChar K
  have hc_pos := limitConstant_pos hA hne
  have hs_atTop := (plateauMax_strictMono hA hne).tendsto_atTop
  have h_tend := tendsto_splittingRatio_plateauMax hA hne
  ext L; constructor
  · exact fun hL ↦ ⟨isClosed_Ici.mem_of_mapClusterPt hL (eventually_atTop.mpr ⟨s 0 + 1, fun n hn ↦
        (splittingRatio_bounds_above_plateau hA hne 0 (Nat.lt_of_succ_le hn)).1⟩),
      ge_of_tendsto (h_tend.const_mul (ringChar K : ℝ)) (Eventually.of_forall fun i₀ ↦
        isClosed_Iic.mem_of_mapClusterPt hL (eventually_atTop.mpr ⟨s i₀ + 1, fun n hn ↦
          (splittingRatio_bounds_above_plateau hA hne i₀ (Nat.lt_of_succ_le hn)).2⟩))⟩
  · rintro ⟨hL_lo, hL_hi⟩
    set α := L / limitConstant K A
    have hL_eq : L = α * limitConstant K A := (div_mul_cancel₀ L hc_pos.ne').symm
    have hα_lo : 1 ≤ α := (one_le_div hc_pos).mpr hL_lo
    have hα_hi : α ≤ (ringChar K : ℝ) := (div_le_iff₀ hc_pos).mpr (by linarith)
    rw [hL_eq]
    rcases eq_or_lt_of_le hα_lo with hα1 | hα1
    · rw [← hα1, one_mul]; exact mapClusterPt_of_tendsto_atTop hs_atTop h_tend
    · rcases eq_or_lt_of_le hα_hi with hαp | hαp
      · rw [hαp]
        have h_eq : ∀ i, splittingRatio K A (s i + 1) = (ringChar K : ℝ) *
            splittingRatio K A (s i) * ((s i : ℝ) / (s i + 1)) := fun i ↦ by
          have hs_ne : (s i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (plateauMax_pos hA hne i)).ne'
          have hhi : s i + 1 ≤ s (i + 1) :=
            ((Nat.add_le_add_left (plateauMax_pos hA hne i) _).trans_eq (two_mul _).symm).trans
              ((Nat.mul_le_mul_right _ hp.two_le).trans (plateauMax_succ_ge_char_mul hA hne i))
          have hsn := splittingDegIter_eq_of_lt_le_plateauMax hA hne (Nat.lt_succ_self _) hhi
          rw [splittingRatio_def, splittingRatio_def, hsn, splittingDegIter_plateauMax hA hne i]
          push_cast; rw [pow_succ']; field_simp [hs_ne]
        have h_one : Tendsto (fun i ↦ (s i : ℝ) / (s i + 1)) atTop (nhds 1) := by
          have h_inv : Tendsto (fun i ↦ (1 : ℝ) / (s i + 1)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop.comp hs_atTop).atTop_add tendsto_const_nhds)
          simpa only [sub_zero] using (tendsto_const_nhds.sub h_inv).congr fun i ↦ by
            have := (by positivity : (0 : ℝ) < s i + 1); field_simp; ring
        exact mapClusterPt_of_tendsto_atTop (tendsto_atTop_mono (fun i ↦ Nat.le_succ _) hs_atTop)
          (by simpa only [mul_one] using
            ((h_tend.const_mul (ringChar K : ℝ)).mul h_one).congr fun i ↦ (h_eq i).symm)
      · exact mem_clusterPts_splittingRatio_of_Ioo hA hne hα1 hαp

/-- For nonzero additive $A \in K[X]$ and $b \in K$,
`splittingRatio K (A + C b) n ≤ splittingDegIter K A 1 * (ringChar K) ^ 2` for all $n$. -/
theorem splittingRatio_add_C_le_mul_char_sq {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) (b : K) (n : ℕ) :
    splittingRatio K (A + C b) n ≤ (splittingDegIter K A 1 : ℝ) * (ringChar K : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [splittingRatio_def, Nat.cast_zero, div_zero]; positivity
  · exact ((splittingRatio_add_C_bounds hA hA0 b hn).2.trans
      (mul_le_mul_of_nonneg_left (splittingRatio_le_mul_char hA hA0 n)
        (Nat.cast_nonneg _))).trans_eq (by ring)

/-- For nonzero additive $A \in K[X]$ and $b \in K$, the sequence `splittingRatio K (A + C b)` is
bounded above. -/
theorem bddAbove_splittingRatio_affine {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) (b : K) :
    BddAbove (Set.range (splittingRatio K (A + C b))) :=
  ⟨_, by rintro _ ⟨n, rfl⟩; exact splittingRatio_add_C_le_mul_char_sq hA hA0 b n⟩

/-- For non-exceptional additive $A \in K[X]$ and $b \in K$, all cluster points of
`splittingRatio K (A + C b)` lie in $[c_A, p^2 \cdot c_A]$. -/
theorem clusterPts_splittingRatio_affine_subset_Icc {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (b : K) :
    {L : ℝ | MapClusterPt L Filter.atTop (splittingRatio K (A + C b))} ⊆
      Set.Icc (limitConstant K A) ((ringChar K : ℝ) ^ 2 * limitConstant K A) := by
  set s := plateauMax K A; have hA0 := ne_zero_of_not_exceptionalAdditive hne; intro L hL
  refine ⟨isClosed_Ici.mem_of_mapClusterPt hL (eventually_atTop.mpr ⟨s 0 + 1, fun n hn ↦
      (splittingRatio_bounds_above_plateau hA hne 0 (Nat.lt_of_succ_le hn)).1.trans
        (splittingRatio_add_C_bounds hA hA0 b
          ((plateauMax_pos hA hne 0).trans (Nat.le_of_succ_le hn))).1⟩),
    ge_of_tendsto ((tendsto_splittingRatio_plateauMax hA hne).const_mul ((ringChar K : ℝ) ^ 2))
      (Eventually.of_forall fun i₀ ↦ isClosed_Iic.mem_of_mapClusterPt hL
        (eventually_atTop.mpr ⟨s i₀ + 1, fun n hn ↦ by
          simpa only [Set.mem_Iic, sq, mul_assoc] using
            (splittingRatio_add_C_bounds hA hA0 b
              ((plateauMax_pos hA hne i₀).trans (Nat.le_of_succ_le hn))).2.trans
              (mul_le_mul_of_nonneg_left (splittingRatio_bounds_above_plateau hA hne i₀
                (Nat.lt_of_succ_le hn)).2 (Nat.cast_nonneg _))⟩))⟩

/-- For non-exceptional additive $A \in K[X]$ and $k \ge 1$, the iterate $A^{(k)}$ is also
non-exceptional additive. -/
theorem not_isExceptionalAdditive_polyIterate {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsExceptionalAdditive K (A.polyIterate k) := by
  intro ⟨a, h, hAk⟩
  have hdeg : 1 ≤ (A.polyIterate k).natDegree := natDegree_polyIterate A k ▸
    Nat.one_le_pow k _ (one_le_natDegree_of_not_exceptionalAdditive hA hne)
  have ha0 : a ≠ 0 := fun ha ↦ by
    rw [show A.polyIterate k = 0 by simp [hAk, ha], natDegree_zero] at hdeg; omega
  have hExc : IsExceptionalIterPoly K (A.polyIterate k) :=
    ⟨a, ha0, ringChar K ^ h, 0, by simp [hAk], Or.inl rfl⟩
  obtain ⟨c, hc_pos, hlow⟩ := exists_splittingDegIter_ge_of_not_exceptional
    (one_le_natDegree_of_not_exceptionalAdditive hA hne)
    (not_isExceptionalIterPoly_of_not_exceptionalAdditive hA hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (c * k))
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hn; exact absurd hn (not_lt_of_ge (by positivity))
  have h1 : 1 < c * ((k * n : ℕ) : ℝ) := by
    rw [Nat.cast_mul, ← mul_assoc]; have hinv : (1 : ℝ) = c * k * (1 / (c * k)) := by field_simp
    linarith [mul_lt_mul_of_pos_left hn (by positivity : 0 < c * k)]
  have hlow_kn := hlow (k * n) (Nat.mul_pos hk hn1)
  rw [← splittingDegIter_polyIterate, splittingDegIter_eq_one_of_isExceptionalIterPoly K hExc hn1,
    Nat.cast_one] at hlow_kn
  linarith

private lemma mapClusterPt_of_rescaled {f : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k) {L : ℝ}
    (hL : MapClusterPt L Filter.atTop (fun n ↦ (k : ℝ) * f (k * n))) :
    MapClusterPt (L / k) Filter.atTop f := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [mapClusterPt_iff_frequently] at hL ⊢; intro s hs
  have hfreq := hL _ (((continuous_id.div_const (k : ℝ)).continuousAt).preimage_mem_nhds hs)
  rw [frequently_atTop] at hfreq ⊢; intro N; obtain ⟨n, hnN, hn_mem⟩ := hfreq N
  refine ⟨k * n, hnN.trans (Nat.le_mul_of_pos_left n hk), ?_⟩
  change (k : ℝ) * f (k * n) / k ∈ s at hn_mem
  rwa [mul_div_cancel_left₀ _ hk_pos.ne'] at hn_mem

/-- For non-exceptional additive $A \in K[X]$ and $k \ge 1$, $c_{A^{(k)}} = k \cdot c_A$. -/
theorem limitConstant_polyIterate {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) {k : ℕ} (hk : 1 ≤ k) :
    limitConstant K (A.polyIterate k) = (k : ℝ) * limitConstant K A := by
  have hB := hA.polyIterate k; have hBne := not_isExceptionalAdditive_polyIterate hA hne hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hp1 : (1 : ℝ) ≤ ringChar K := Nat.one_le_cast.mpr (CharP.prime_ringChar K).one_lt.le
  have h_eq : splittingRatio K (A.polyIterate k) =
      fun n ↦ (k : ℝ) * splittingRatio K A (k * n) := funext fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [splittingRatio_def]
    · simp only [splittingRatio_def, splittingDegIter_polyIterate, Nat.cast_mul]
      field_simp [hk_pos.ne']
  have hmem : ∀ L ∈ Set.Icc (limitConstant K (A.polyIterate k))
      ((ringChar K : ℝ) * limitConstant K (A.polyIterate k)),
      L / k ∈ Set.Icc (limitConstant K A) ((ringChar K : ℝ) * limitConstant K A) := fun L hL ↦ by
    rw [← clusterPts_splittingRatio_eq_Icc hA hne]
    refine mapClusterPt_of_rescaled hk ?_
    rw [← h_eq, ← Set.mem_ofPred_eq (p := fun x ↦ MapClusterPt x _ _),
      clusterPts_splittingRatio_eq_Icc hB hBne]; exact hL
  have hcB0 := (limitConstant_pos hB hBne).le
  have h1 := (le_div_iff₀ hk_pos).mp (hmem _ ⟨le_rfl, le_mul_of_one_le_left hcB0 hp1⟩).1
  have h2 := (div_le_iff₀ hk_pos).mp (hmem _ ⟨le_mul_of_one_le_left hcB0 hp1, le_rfl⟩).2
  exact le_antisymm (le_of_mul_le_mul_left (by linarith)
    (Nat.cast_pos.mpr (CharP.prime_ringChar K).pos)) (by linarith)

end ItemsThreeToFive

/-! ### 5. Additive Evaluation Endomorphism on `extField K M` -/

section AdditiveEvalEndomorphism

/-- Evaluating a polynomial $P \in K[X]$ at an element of `extField K M` stays in `extField K M`. -/
theorem aeval_mem_extField {K : Type*} [Field K] [Finite K] {M : ℕ}
    (x : extField K M) (P : K[X]) : aeval (x : AlgebraicClosure K) P ∈ extField K M := by
  change aeval (algebraMap (extField K M) (AlgebraicClosure K) x) P ∈ extField K M
  rw [Polynomial.aeval_algebraMap_apply]; exact SetLike.coe_mem (aeval x P)

variable (K : Type*) [Field K] [Finite K]

/-- The additive group endomorphism of `extField K M` induced by $x \mapsto A(x)$. -/
noncomputable def additiveEvalAddEnd {A : K[X]} (hA : IsAdditivePoly K A) (M : ℕ) :
    AddMonoid.End (extField K M) where
  toFun x := ⟨aeval (x : AlgebraicClosure K) A, aeval_mem_extField x A⟩
  map_zero' := Subtype.ext (by simp only [IntermediateField.coe_zero, aeval_def,
    eval₂_at_zero, hA.coeff_zero_eq_zero, map_zero])
  map_add' x y := Subtype.ext (by
    simpa only [IntermediateField.coe_add] using hA.aeval_add (x : AlgebraicClosure K) y)

/-- Explicit definition of `additiveEvalAddEnd`. -/
theorem additiveEvalAddEnd_def {A : K[X]} (hA : IsAdditivePoly K A) (M : ℕ) (x : extField K M) :
    additiveEvalAddEnd K hA M x = ⟨aeval (x : AlgebraicClosure K) A, aeval_mem_extField x A⟩ := rfl

/-- Application formula for `additiveEvalAddEnd`. -/
theorem additiveEvalAddEnd_apply {A : K[X]} (hA : IsAdditivePoly K A) (M : ℕ) (x : extField K M) :
    additiveEvalAddEnd K hA M x = ⟨aeval (x : AlgebraicClosure K) A, aeval_mem_extField x A⟩ := rfl

/-- Coercion of `additiveEvalAddEnd K hA M x` to `AlgebraicClosure K`. -/
@[simp] theorem coe_additiveEvalAddEnd_apply {A : K[X]} (hA : IsAdditivePoly K A) (M : ℕ)
    (x : extField K M) :
    (additiveEvalAddEnd K hA M x : AlgebraicClosure K) = aeval (x : AlgebraicClosure K) A := rfl

/-- Iterating `additiveEvalAddEnd K hA M` $k$ times corresponds to `A.polyIterate k`. -/
theorem additiveEvalAddEnd_pow {A : K[X]} (hA : IsAdditivePoly K A) (M k : ℕ) :
    additiveEvalAddEnd K hA M ^ k = additiveEvalAddEnd K (hA.polyIterate k) M := by
  ext x; induction k with
  | zero => simp [AddMonoid.End.one_apply, polyIterate_zero]
  | succ k ih =>
    rw [pow_succ']
    change (additiveEvalAddEnd K hA M ((additiveEvalAddEnd K hA M ^ k) x) : AlgebraicClosure K) = _
    simp only [coe_additiveEvalAddEnd_apply, ih, polyIterate_succ, aeval_comp]

/-- Application of `(additiveEvalAddEnd K hA M ^ k) x`. -/
theorem additiveEvalAddEnd_pow_apply {A : K[X]} (hA : IsAdditivePoly K A) (M k : ℕ)
    (x : extField K M) : (additiveEvalAddEnd K hA M ^ k) x =
      ⟨aeval (x : AlgebraicClosure K) (A.polyIterate k),
        aeval_mem_extField x (A.polyIterate k)⟩ := by rw [additiveEvalAddEnd_pow]; rfl

/-- Coercion of `(additiveEvalAddEnd K hA M ^ k) x` to `AlgebraicClosure K`. -/
theorem coe_additiveEvalAddEnd_pow_apply {A : K[X]} (hA : IsAdditivePoly K A) (M k : ℕ)
    (x : extField K M) : ((additiveEvalAddEnd K hA M ^ k) x : AlgebraicClosure K) =
      aeval (x : AlgebraicClosure K) (A.polyIterate k) := by rw [additiveEvalAddEnd_pow]; rfl

end AdditiveEvalEndomorphism

end Papers.arxiv_2502_19141
