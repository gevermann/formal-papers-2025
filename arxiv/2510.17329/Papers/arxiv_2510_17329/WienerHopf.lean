module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
public import Papers.arxiv_2510_17329.Factorization
public import Papers.arxiv_2510_17329.Enhancement
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Homogeneous Wiener--Hopf Generating Function and Asymptotics

Formalizes Section 2.3 and Appendix `\ref{app1}` of `paper.tex`
(`arXiv:2510.17329v1`): product generating function `Ĝ(z)` (`\ref{ggprod}`), linear upper
bound, disk summability, and exponential linear asymptotics `G_k = (k + ℓ) / (ℰ √D) +
O(c^k)` (`\ref{glin}`) for `homWienerHopfSeq`.

## Main declarations

* `Papers.«arxiv-2510.17329».homWienerHopfGenFun_eq`: product generating series for `G_k`
  (`\ref{ggprod}`).
* `Papers.«arxiv-2510.17329».homWienerHopfSeq_le_linear`,
  `Papers.«arxiv-2510.17329».summable_homWienerHopfSeq_mul_pow`: linear growth bound and open
  unit-disk summability for `homWienerHopfSeq`.
* `Papers.«arxiv-2510.17329».homWienerHopfSeq_asymptotic`: exponential convergence
  `G_k = (k + ℓ) / (ℰ √D) + O(c^k)` (`\ref{glin}`).

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{key}`,
  Subsection 2.3 (`\ref{homo}`--`\ref{ellsum}`), and Appendix `\ref{app1}`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Section 2.3 & Appendix A.1: Power Series & Homogeneous Wiener--Hopf Solution -/

private lemma list_prod_map_inv (l : List ℂ) : (l.map Inv.inv).prod = l.prod⁻¹ := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, mul_comm]

private lemma powerSeries_coeff_eq_zero_of_vanish {f : ℕ → ℂ}
    (hsum : Summable (fun n : ℕ ↦ ‖f n‖ * (1 / 2 : ℝ) ^ n))
    (hzero : ∀ z : ℂ, ‖z‖ < 1 → (∑' n : ℕ, f n * z ^ n) = 0) :
    ∀ n : ℕ, f n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_contra hne
    have hpos : 0 < ‖f n‖ := norm_pos_iff.mpr hne
    let tail : ℕ → ℝ := fun j ↦ ‖f (j + (n + 1))‖ * (1 / 2 : ℝ) ^ (j + (n + 1))
    have htail_sum : Summable tail := (summable_nat_add_iff (n + 1)).mpr hsum
    let M : ℝ := (2 : ℝ) ^ (n + 1) * ∑' j : ℕ, tail j
    have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (tsum_nonneg fun j ↦ by
      dsimp [tail]; positivity)
    obtain ⟨t, ht_pos, ht_half, ht_lt⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t * M < ‖f n‖ := by
      refine ⟨min (1 / 2) (‖f n‖ / (2 * (M + 1))), ?_, min_le_left _ _, ?_⟩
      · positivity
      · calc
          min (1 / 2) (‖f n‖ / (2 * (M + 1))) * M
              ≤ (‖f n‖ / (2 * (M + 1))) * M :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hM_nn
          _ < ‖f n‖ := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
                nlinarith
    let z : ℂ := (t : ℂ)
    have hznorm : ‖z‖ = t := by
      simp [z, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hz_lt1 : ‖z‖ < 1 := by linarith
    have hz_sum : Summable (fun k : ℕ ↦ f k * z ^ k) := by
      refine Summable.of_norm_bounded (g := fun k ↦ ‖f k‖ * (1 / 2 : ℝ) ^ k) hsum fun k ↦ ?_
      rw [norm_mul, norm_pow, hznorm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le ht_half k) (norm_nonneg _)
    have hsplit := (hz_sum.sum_add_tsum_nat_add (n + 1)).trans (hzero z hz_lt1)
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun m hm ↦ by
      rw [ih m (Finset.mem_range.mp hm), zero_mul]), zero_add] at hsplit
    have hshift : (∑' j : ℕ, f (j + (n + 1)) * z ^ (j + (n + 1))) =
        z ^ (n + 1) * ∑' j : ℕ, f (j + (n + 1)) * z ^ j := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [pow_add]; ring
    rw [hshift] at hsplit
    have hzn_ne : z ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pos))
    have hfn_eq : z ^ n * (f n + z * ∑' j : ℕ, f (j + (n + 1)) * z ^ j) = 0 := by
      calc
        z ^ n * (f n + z * ∑' j : ℕ, f (j + (n + 1)) * z ^ j)
            = f n * z ^ n + z ^ (n + 1) * ∑' j : ℕ, f (j + (n + 1)) * z ^ j := by
              rw [pow_succ']; ring
        _ = 0 := hsplit
    have hlin := (mul_eq_zero.mp hfn_eq).resolve_left hzn_ne
    have hfn_val : f n = -(z * ∑' j : ℕ, f (j + (n + 1)) * z ^ j) := eq_neg_of_add_eq_zero_left hlin
    have hterm_le : ∀ j : ℕ, ‖f (j + (n + 1)) * z ^ j‖ ≤ (2 : ℝ) ^ (n + 1) * tail j := fun j ↦ by
      rw [norm_mul, norm_pow, hznorm]
      dsimp [tail]
      have hpow_le : t ^ j ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ ht_pos.le ht_half j
      have hpow_id : (2 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) ^ (j + (n + 1))) = (1 / 2 : ℝ) ^ j := by
        rw [pow_add (1 / 2 : ℝ) j (n + 1), ← mul_assoc, mul_comm ((2 : ℝ) ^ (n + 1)), mul_assoc,
          ← mul_pow, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_pow, mul_one]
      calc
        ‖f (j + (n + 1))‖ * t ^ j ≤ ‖f (j + (n + 1))‖ * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
        _ = (2 : ℝ) ^ (n + 1) * (‖f (j + (n + 1))‖ * (1 / 2 : ℝ) ^ (j + (n + 1))) := by
          rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (n + 1)), mul_assoc, hpow_id]
    have htail_z_sum : Summable (fun j : ℕ ↦ f (j + (n + 1)) * z ^ j) :=
      Summable.of_norm_bounded (g := fun j ↦ (2 : ℝ) ^ (n + 1) * tail j)
        (htail_sum.mul_left _) hterm_le
    have hnorm_le : ‖f n‖ ≤ t * M := by
      rw [hfn_val, norm_neg, norm_mul, hznorm]
      refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
      calc
        ‖∑' j : ℕ, f (j + (n + 1)) * z ^ j‖
            ≤ ∑' j : ℕ, ‖f (j + (n + 1)) * z ^ j‖ := norm_tsum_le_tsum_norm htail_z_sum.norm
        _ ≤ ∑' j : ℕ, (2 : ℝ) ^ (n + 1) * tail j :=
              Summable.tsum_le_tsum hterm_le htail_z_sum.norm (htail_sum.mul_left _)
        _ = M := tsum_mul_left
    linarith

private lemma prod_one_add_X_coeff {ι : Type*} (s : Finset ι) (f : ι → ℂ) (m : ℕ) :
    (∏ a ∈ s, (1 + Polynomial.C (f a) * Polynomial.X)).coeff m =
      ∑ I ∈ s.powersetCard m, ∏ a ∈ I, f a := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty]
    cases m with
    | zero => simp
    | succ m =>
      rw [Polynomial.coeff_one, ite_eq_right_iff.mpr (by omega)]
      symm
      refine Finset.sum_eq_zero fun I hI ↦ ?_
      have hcard := (Finset.mem_powersetCard.mp hI).2
      have hsub := Finset.card_le_card (Finset.mem_powersetCard.mp hI).1
      rw [Finset.card_empty] at hsub
      omega
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, add_mul, one_mul, Polynomial.coeff_add]
    cases m with
    | zero =>
      simp [ih 0]
    | succ m =>
      have hmul : (Polynomial.C (f a) * Polynomial.X *
          ∏ b ∈ s, (1 + Polynomial.C (f b) * Polynomial.X)).coeff (m + 1) =
          f a * ∑ I ∈ s.powersetCard m, ∏ b ∈ I, f b := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih m]
      symm
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image,
        ih (m + 1), hmul]
      · congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        have haI : a ∉ I := fun hmem ↦ ha ((Finset.mem_powersetCard.mp hI).1 hmem)
        rw [Finset.prod_insert haI]
      · intro I₁ hI₁ I₂ hI₂ heq
        have ha₁ : a ∉ I₁ := fun hmem ↦ ha ((Finset.mem_powersetCard.mp hI₁).1 hmem)
        have ha₂ : a ∉ I₂ := fun hmem ↦ ha ((Finset.mem_powersetCard.mp hI₂).1 hmem)
        rw [← Finset.erase_insert ha₁, heq, Finset.erase_insert ha₂]
      · rw [Finset.disjoint_left]
        intro I hI₁ hI₂
        rcases Finset.mem_image.mp hI₂ with ⟨J, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp hI₁).1 (Finset.mem_insert_self a J))

private noncomputable def wienerHopfDenomPoly {K : ℕ} {ρ : ℤ → ℝ}
    (rf : RootFactorization K ρ) : Polynomial ℂ :=
  (1 - Polynomial.X) ^ 2 * ∏ a : Fin (K - 1), (1 + Polynomial.C (rf.roots a) * Polynomial.X)

private lemma wienerHopfDenomPoly_coeff {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (m : ℕ) :
    (wienerHopfDenomPoly rf).coeff m = (wienerHopfDenomCoeff rf m : ℂ) := by
  let S : Polynomial ℂ := ∏ a : Fin (K - 1), (1 + Polynomial.C (rf.roots a) * Polynomial.X)
  have hS_star : S.map (starRingEnd ℂ) = S := by
    dsimp [S]
    rw [Polynomial.map_prod]
    simp_rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Finset.prod_eq_multiset_prod]
    have hm1 : (Finset.univ.val.map fun x ↦
        1 + Polynomial.C ((starRingEnd ℂ) (rf.roots x)) * Polynomial.X) =
        ((Finset.univ.val.map rf.roots).map star).map
          (fun z : ℂ ↦ 1 + Polynomial.C z * Polynomial.X) := by
      rw [Multiset.map_map, Multiset.map_map]; rfl
    have hm2 : (Finset.univ.val.map fun a ↦ 1 + Polynomial.C (rf.roots a) * Polynomial.X) =
        (Finset.univ.val.map rf.roots).map (fun z : ℂ ↦ 1 + Polynomial.C z * Polynomial.X) := by
      rw [Multiset.map_map]; rfl
    rw [hm1, hm2, rootFactorization_conj_symm hρ rf]
  have hS_coeff : ∀ j : ℕ, S.coeff j = (elemSymmZero rf j : ℂ) := fun j ↦ by
    have him : (S.coeff j).im = 0 := by
      rw [← Complex.conj_eq_iff_im, starRingEnd_apply]
      have h := congrArg (fun P : Polynomial ℂ ↦ P.coeff j) hS_star
      simpa [Polynomial.coeff_map] using h
    have hre : (S.coeff j).re = elemSymmZero rf j := by
      dsimp [S]
      rw [prod_one_add_X_coeff, elemSymmZero_def]
    exact Complex.ext hre him
  have hpoly : wienerHopfDenomPoly rf =
      S - 2 * (Polynomial.X * S) + Polynomial.X ^ 2 * S := by
    rw [wienerHopfDenomPoly]
    change (1 - Polynomial.X : Polynomial ℂ) ^ 2 * S = _
    ring
  rw [hpoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
    wienerHopfDenomCoeff_def, Complex.ofReal_add, Complex.ofReal_sub, hS_coeff m]
  congr 1
  · congr 1
    cases m with
    | zero => simp
    | succ m => simp [hS_coeff m]
  · rcases m with _ | _ | m
    · simp
    · rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]; simp
    · simp [hS_coeff m]

private noncomputable def prodRecipCoeff {K : ℕ} {ρ : ℤ → ℝ}
    (rf : RootFactorization K ρ) : List (Fin (K - 1)) → ℕ → ℂ
  | [], n => if n = 0 then 1 else 0
  | a :: l, n => ∑ j ∈ Finset.range (n + 1), (-rf.roots a) ^ j * prodRecipCoeff rf l (n - j)

private lemma exists_radius_gt_one {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ a : Fin (K - 1), ‖rf.roots a‖ < r := by
  by_cases hK : K ≤ 1
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun a ↦ ?_⟩
    exact Fin.elim0 (a.cast (by omega))
  · have hne : (Finset.univ : Finset (Fin (K - 1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let M₀ : ℝ := Finset.univ.sup' hne (fun a ↦ ‖rf.roots a‖)
    have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun a ↦ ‖rf.roots a‖) (Finset.mem_univ ⟨0, by omega⟩))
    have hM₀_lt1 : M₀ < 1 :=
      (Finset.sup'_lt_iff hne).mpr fun a _ ↦ rf.norm_lt_one a
    refine ⟨(1 + M₀) / 2, ⟨by linarith, by linarith⟩, fun a ↦ ?_⟩
    have hle : ‖rf.roots a‖ ≤ M₀ :=
      Finset.le_sup' (fun b ↦ ‖rf.roots b‖) (Finset.mem_univ a)
    linarith

private lemma prodRecipCoeff_hasSum {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ)
    {r : ℝ} (hr0 : 0 < r) (hr : ∀ a : Fin (K - 1), ‖rf.roots a‖ < r)
    (l : List (Fin (K - 1))) {z : ℂ} (hz : ‖z‖ ≤ r⁻¹) :
    HasSum (fun n : ℕ ↦ prodRecipCoeff rf l n * z ^ n)
        ((l.map fun a ↦ (1 + z * rf.roots a)⁻¹).prod) ∧
      Summable (fun n : ℕ ↦ ‖prodRecipCoeff rf l n‖ * ‖z‖ ^ n) := by
  induction l with
  | nil =>
    refine ⟨?_, ?_⟩
    · have hsingle := hasSum_single (0 : ℕ)
        (f := fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 0) * z ^ n)
        (fun n hn ↦ by simp [hn])
      simpa [prodRecipCoeff] using hsingle
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [prodRecipCoeff, hn0]
  | cons a l ih =>
    simp only [prodRecipCoeff, List.map_cons, List.prod_cons]
    let w : ℂ := -(rf.roots a * z)
    have hw_lt : ‖w‖ < 1 := by
      dsimp [w]
      rw [norm_neg, norm_mul]
      calc
        ‖rf.roots a‖ * ‖z‖ ≤ ‖rf.roots a‖ * r⁻¹ :=
          mul_le_mul_of_nonneg_left hz (norm_nonneg _)
        _ < r * r⁻¹ := mul_lt_mul_of_pos_right (hr a) (inv_pos.mpr hr0)
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hr0)
    have hterm_eq : ∀ j : ℕ, (-rf.roots a) ^ j * z ^ j = w ^ j := fun j ↦ by
      dsimp [w]
      rw [← mul_pow]
      congr 1
      ring
    have hgeom_sum : HasSum (fun j : ℕ ↦ (-rf.roots a) ^ j * z ^ j)
        ((1 + z * rf.roots a)⁻¹) := by
      have h := hasSum_geometric_of_norm_lt_one hw_lt
      have h1 : (1 - w)⁻¹ = (1 + z * rf.roots a)⁻¹ := by
        dsimp [w]; ring_nf
      rw [h1] at h
      exact h.congr_fun fun j ↦ hterm_eq j
    have hgeom_norm : Summable (fun j : ℕ ↦ ‖(-rf.roots a) ^ j * z ^ j‖) := by
      refine (summable_geometric_of_lt_one (norm_nonneg w) hw_lt).congr fun j ↦ ?_
      dsimp [w]
      rw [norm_neg, norm_mul, mul_pow, norm_mul, norm_pow, norm_pow, norm_neg]
    have hih_norm : Summable (fun j : ℕ ↦ ‖prodRecipCoeff rf l j * z ^ j‖) :=
      ih.2.congr fun j ↦ by rw [norm_mul, norm_pow]
    have hprod := hasSum_sum_range_mul_of_summable_norm hgeom_norm hih_norm
    rw [hgeom_sum.tsum_eq, ih.1.tsum_eq] at hprod
    have hconv : (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
        ((-rf.roots a) ^ j * z ^ j) * (prodRecipCoeff rf l (n - j) * z ^ (n - j))) =
        fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), (-rf.roots a) ^ j * prodRecipCoeff rf l (n - j)) *
          z ^ n := by
      ext n
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : z ^ j * z ^ (n - j) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hjle]
      calc
        ((-rf.roots a) ^ j * z ^ j) * (prodRecipCoeff rf l (n - j) * z ^ (n - j))
            = (-rf.roots a) ^ j * prodRecipCoeff rf l (n - j) * (z ^ j * z ^ (n - j)) := by ring
        _ = (-rf.roots a) ^ j * prodRecipCoeff rf l (n - j) * z ^ n := by rw [hpow]
    rw [hconv] at hprod
    refine ⟨hprod, ?_⟩
    have hnorm_prod := (hasSum_sum_range_mul_of_summable_norm
      (f := fun j : ℕ ↦ ‖(-rf.roots a) ^ j * z ^ j‖)
      (g := fun j : ℕ ↦ ‖prodRecipCoeff rf l j * z ^ j‖)
      (hgeom_norm.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
      (hih_norm.congr fun _ ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)).summable
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hnorm_prod
    calc
      ‖∑ j ∈ Finset.range (n + 1), (-rf.roots a) ^ j * prodRecipCoeff rf l (n - j)‖ * ‖z‖ ^ n
          ≤ (∑ j ∈ Finset.range (n + 1), ‖(-rf.roots a) ^ j * prodRecipCoeff rf l (n - j)‖) *
              ‖z‖ ^ n := mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = ∑ j ∈ Finset.range (n + 1),
            ‖(-rf.roots a) ^ j * z ^ j‖ * ‖prodRecipCoeff rf l (n - j) * z ^ (n - j)‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hpow : ‖z‖ ^ j * ‖z‖ ^ (n - j) = ‖z‖ ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hjle]
            rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
            calc
              ‖-rf.roots a‖ ^ j * ‖prodRecipCoeff rf l (n - j)‖ * ‖z‖ ^ n
                  = ‖-rf.roots a‖ ^ j * ‖prodRecipCoeff rf l (n - j)‖ *
                      (‖z‖ ^ j * ‖z‖ ^ (n - j)) := by rw [hpow]
              _ = ‖-rf.roots a‖ ^ j * ‖z‖ ^ j *
                    (‖prodRecipCoeff rf l (n - j)‖ * ‖z‖ ^ (n - j)) := by ring

private lemma geom_sq_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * z ^ m) ((1 - z)⁻¹ ^ 2) ∧
      Summable (fun m : ℕ ↦ ‖((m + 1 : ℕ) : ℂ)‖ * ‖z‖ ^ m) := by
  have h1 := hasSum_geometric_of_norm_lt_one hz
  have hn1 : Summable (fun m : ℕ ↦ ‖z ^ m‖) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).congr fun m ↦ (norm_pow z m).symm
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (f := fun m : ℕ ↦ z ^ m) (g := fun m : ℕ ↦ z ^ m) hn1 hn1
  rw [h1.tsum_eq, ← sq] at hprod
  have hconv : (fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), z ^ j * z ^ (m - j)) =
      fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * z ^ m := by
    ext m
    have hterm : ∀ j ∈ Finset.range (m + 1), z ^ j * z ^ (m - j) = z ^ m := fun j hj ↦ by
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← pow_add, Nat.add_sub_of_le hjle]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hconv] at hprod
  refine ⟨hprod, ?_⟩
  have hnorm_prod := (hasSum_sum_range_mul_of_summable_norm
    (f := fun j : ℕ ↦ ‖z‖ ^ j) (g := fun j : ℕ ↦ ‖z‖ ^ j)
    (summable_geometric_of_lt_one (norm_nonneg z) hz |>.congr fun _ ↦
      (Real.norm_of_nonneg (by positivity)).symm)
    (summable_geometric_of_lt_one (norm_nonneg z) hz |>.congr fun _ ↦
      (Real.norm_of_nonneg (by positivity)).symm)).summable
  refine hnorm_prod.congr fun m ↦ ?_
  have hterm : ∀ j ∈ Finset.range (m + 1), ‖z‖ ^ j * ‖z‖ ^ (m - j) = ‖z‖ ^ m := fun j hj ↦ by
    have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← pow_add, Nat.add_sub_of_le hjle]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Complex.norm_natCast]

private lemma homWienerHopfSeq_eq_cauchy {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    let b : ℕ → ℂ := prodRecipCoeff rf (List.finRange (K - 1))
    ∀ k : ℕ, (homWienerHopfSeq rf k : ℂ) =
      ∑ j ∈ Finset.range (k + 1), ((k - j + 1 : ℕ) : ℂ) * b j := by
  dsimp only
  let b : ℕ → ℂ := prodRecipCoeff rf (List.finRange (K - 1))
  let c : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.range (k + 1), ((k - j + 1 : ℕ) : ℂ) * b j
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_radius_gt_one rf
  have h1_le_rinv : (1 : ℝ) ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1.le
  have hb_at_one := prodRecipCoeff_hasSum rf hr0 hr (List.finRange (K - 1))
    (z := 1) (by simpa using h1_le_rinv)
  have hb_norm_sum : Summable (fun j : ℕ ↦ ‖b j‖) := by
    simpa [b] using hb_at_one.2
  have hc_hasSum : ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun k : ℕ ↦ c k * z ^ k)
        (1 / ((1 - z) ^ 2 * ∏ a : Fin (K - 1), (1 + z * rf.roots a))) := fun z hz ↦ by
    have hz_rinv : ‖z‖ ≤ r⁻¹ := le_trans hz.le h1_le_rinv
    have hb_z := prodRecipCoeff_hasSum rf hr0 hr (List.finRange (K - 1)) hz_rinv
    have hg_z := geom_sq_hasSum hz
    have hprod := hasSum_sum_range_mul_of_summable_norm
      (hg_z.2.congr fun m ↦ by rw [← norm_pow, ← norm_mul])
      (hb_z.2.congr fun j ↦ by rw [← norm_pow, ← norm_mul])
    rw [hg_z.1.tsum_eq, hb_z.1.tsum_eq] at hprod
    have hconv : (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        (((k - j + 1 : ℕ) : ℂ) * z ^ (k - j)) * (b j * z ^ j)) =
        fun k : ℕ ↦ c k * z ^ k := by
      ext k
      dsimp [c]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : z ^ (k - j) * z ^ j = z ^ k := by rw [← pow_add, Nat.sub_add_cancel hjle]
      calc
        (((k - j + 1 : ℕ) : ℂ) * z ^ (k - j)) * (b j * z ^ j)
            = ((k - j + 1 : ℕ) : ℂ) * b j * (z ^ (k - j) * z ^ j) := by ring
        _ = ((k - j + 1 : ℕ) : ℂ) * b j * z ^ k := by rw [hpow]
    have hsum_swap : (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        (((j + 1 : ℕ) : ℂ) * z ^ j) * (b (k - j) * z ^ (k - j))) =
        fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
          (((k - j + 1 : ℕ) : ℂ) * z ^ (k - j)) * (b j * z ^ j) := by
      ext k
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Nat.add_sub_cancel]
      have hksub : k - (k - j) = j := Nat.sub_sub_self hjle
      rw [hksub]
    rw [hsum_swap, hconv] at hprod
    have hinv_prod : ((List.finRange (K - 1)).map fun a ↦ (1 + z * rf.roots a)⁻¹).prod =
        ((List.finRange (K - 1)).map fun a ↦ 1 + z * rf.roots a).prod⁻¹ := by
      rw [← list_prod_map_inv, List.map_map]
      rfl
    have hrhs : (1 - z)⁻¹ ^ 2 * ((List.finRange (K - 1)).map fun a ↦ (1 + z * rf.roots a)⁻¹).prod =
        1 / ((1 - z) ^ 2 * ∏ a : Fin (K - 1), (1 + z * rf.roots a)) := by
      rw [hinv_prod, Fin.prod_univ_def]
      field_simp
    rwa [hrhs] at hprod
  let q : ℕ → ℂ := fun m ↦ (wienerHopfDenomCoeff rf m : ℂ)
  let d : ℕ → ℂ := fun n ↦
    (∑ m ∈ Finset.range (min (n + 1) (K + 2)), q m * c (n - m)) - if n = 0 then 1 else 0
  have hq_zero : ∀ m : ℕ, K + 2 ≤ m → q m = 0 := fun m hm ↦ by
    dsimp [q]
    rw [Complex.ofReal_eq_zero, wienerHopfDenomCoeff_def,
      elemSymmZero_of_range_le rf hρ.one_le_range (by omega),
      ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    have h1 : elemSymmZero rf (m - 1) = 0 :=
      elemSymmZero_of_range_le rf hρ.one_le_range (by omega)
    have h2 : elemSymmZero rf (m - 2) = 0 :=
      elemSymmZero_of_range_le rf hρ.one_le_range (by omega)
    linarith
  have hd_zero : ∀ n : ℕ, d n = 0 := by
    refine powerSeries_coeff_eq_zero_of_vanish ?_ ?_
    · have hc_bound : ∀ k : ℕ, ‖c k‖ ≤ ((k + 1 : ℕ) : ℝ) * ∑' j : ℕ, ‖b j‖ := fun k ↦ by
        dsimp [c]
        calc
          ‖∑ j ∈ Finset.range (k + 1), ((k - j + 1 : ℕ) : ℂ) * b j‖
              ≤ ∑ j ∈ Finset.range (k + 1), ‖((k - j + 1 : ℕ) : ℂ) * b j‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (k + 1), ((k + 1 : ℕ) : ℝ) * ‖b j‖ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [norm_mul, Complex.norm_natCast]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k - j + 1 ≤ k + 1))
                  (norm_nonneg _)
          _ = ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), ‖b j‖ := by rw [← Finset.mul_sum]
          _ ≤ ((k + 1 : ℕ) : ℝ) * ∑' j : ℕ, ‖b j‖ :=
                mul_le_mul_of_nonneg_left (hb_norm_sum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
                  (by positivity)
      let B : ℝ := ∑' j : ℕ, ‖b j‖
      let Qmax : ℝ := ∑ m ∈ Finset.range (K + 2), ‖q m‖
      have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ norm_nonneg _
      have hQ_nn : 0 ≤ Qmax := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hlin_half : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) := by
        have h := (geom_sq_hasSum (z := (1 / 2 : ℂ)) (by norm_num)).2
        simp only [Complex.norm_natCast, norm_div, norm_one, Complex.norm_ofNat] at h
        exact h
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((hlin_half.mul_left (Qmax * B)).add
          (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0)
            fun n hn ↦ by simp [show n ≠ 0 by simpa using hn]))
      dsimp [d]
      have htri := norm_sub_le (∑ m ∈ Finset.range (min (n + 1) (K + 2)), q m * c (n - m))
        (if n = 0 then (1 : ℂ) else 0)
      have hsum_le : ‖∑ m ∈ Finset.range (min (n + 1) (K + 2)), q m * c (n - m)‖ ≤
          Qmax * B * ((n + 1 : ℕ) : ℝ) := by
        calc
          ‖∑ m ∈ Finset.range (min (n + 1) (K + 2)), q m * c (n - m)‖
              ≤ ∑ m ∈ Finset.range (min (n + 1) (K + 2)), ‖q m * c (n - m)‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range (min (n + 1) (K + 2)), ‖q m‖ * (B * ((n + 1 : ℕ) : ℝ)) := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                rw [norm_mul]
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                calc
                  ‖c (n - m)‖ ≤ ((n - m + 1 : ℕ) : ℝ) * B := hc_bound (n - m)
                  _ ≤ ((n + 1 : ℕ) : ℝ) * B :=
                        mul_le_mul_of_nonneg_right
                          (by exact_mod_cast (by omega : n - m + 1 ≤ n + 1)) hB_nn
                  _ = B * ((n + 1 : ℕ) : ℝ) := mul_comm _ _
          _ ≤ ∑ m ∈ Finset.range (K + 2), ‖q m‖ * (B * ((n + 1 : ℕ) : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (min_le_right _ _)) (fun _ _ _ ↦ by positivity)
          _ = Qmax * B * ((n + 1 : ℕ) : ℝ) := by rw [← Finset.sum_mul]; ring
      have hif_le : ‖if n = 0 then (1 : ℂ) else 0‖ * (1 / 2 : ℝ) ^ n ≤
          if n = 0 then (1 : ℝ) else 0 := by
        split_ifs with hn0
        · subst hn0; simp
        · simp
      calc
        ‖(∑ m ∈ Finset.range (min (n + 1) (K + 2)), q m * c (n - m)) -
            if n = 0 then 1 else 0‖ * (1 / 2 : ℝ) ^ n
            ≤ (Qmax * B * ((n + 1 : ℕ) : ℝ) + ‖if n = 0 then (1 : ℂ) else 0‖) *
                (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ Qmax * B * (((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n) +
              if n = 0 then (1 : ℝ) else 0 := by linarith
    · intro z hz
      have hcz := hc_hasSum z hz
      have hQeval : (wienerHopfDenomPoly rf).eval z =
          ∑ m ∈ Finset.range (K + 2), q m * z ^ m := by
        have hdeg1 : ((1 - Polynomial.X : Polynomial ℂ) ^ 2).natDegree ≤ 2 := by
          have h1 : (1 - Polynomial.X : Polynomial ℂ).natDegree ≤ 1 :=
            le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
          have h2 : ((1 - Polynomial.X : Polynomial ℂ) ^ 2).natDegree ≤
              2 * (1 - Polynomial.X : Polynomial ℂ).natDegree := Polynomial.natDegree_pow_le
          omega
        have hdeg2 : (∏ a : Fin (K - 1),
            (1 + Polynomial.C (rf.roots a) * Polynomial.X)).natDegree ≤ K - 1 := by
          refine le_trans (Polynomial.natDegree_prod_le Finset.univ
            (fun a : Fin (K - 1) ↦ 1 + Polynomial.C (rf.roots a) * Polynomial.X)) ?_
          have hterm : ∀ a : Fin (K - 1),
              (1 + Polynomial.C (rf.roots a) * Polynomial.X).natDegree ≤ 1 := fun a ↦ by
            refine le_trans (Polynomial.natDegree_add_le _ _) ?_
            have hcmul : (Polynomial.C (rf.roots a) * Polynomial.X).natDegree ≤ 1 :=
              le_trans Polynomial.natDegree_mul_le
                (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
            simp [hcmul]
          simpa using (Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ hterm a)
        have hK : 2 + (K - 1) < K + 2 := by have := hρ.one_le_range; omega
        have hdeg : (wienerHopfDenomPoly rf).natDegree < K + 2 := by
          rw [wienerHopfDenomPoly]
          exact lt_of_le_of_lt
            (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hdeg1 hdeg2)) hK
        rw [Polynomial.eval_eq_sum_range' hdeg]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [wienerHopfDenomPoly_coeff hρ rf m]
      have hQ_prod_one : (wienerHopfDenomPoly rf).eval z *
          (1 / ((1 - z) ^ 2 * ∏ a : Fin (K - 1), (1 + z * rf.roots a))) = 1 := by
        rw [wienerHopfDenomPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_prod]
        simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        have h1z0 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hz; simp at hz
        have hpz : (∏ a : Fin (K - 1), (1 + z * rf.roots a)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun a _ h0 ↦ by
            have h1 : z * rf.roots a = -1 := eq_neg_of_add_eq_zero_right h0
            have hn := congrArg norm h1
            rw [norm_mul, norm_neg, norm_one] at hn
            have hlt : ‖z‖ * ‖rf.roots a‖ < 1 * 1 :=
              mul_lt_mul'' hz (rf.norm_lt_one a) (norm_nonneg _) (norm_nonneg _)
            linarith
        field_simp [h1z0, hpz]
      have hterm_hasSum : ∀ m : ℕ,
          HasSum (fun n : ℕ ↦ (if m ≤ n then q m * c (n - m) else 0) * z ^ n)
            ((q m * z ^ m) * (1 / ((1 - z) ^ 2 * ∏ a : Fin (K - 1), (1 + z * rf.roots a)))) :=
        fun m ↦ by
          have hinit : ∑ i ∈ Finset.range m, (if m ≤ i then q m * c (i - m) else 0) * z ^ i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hilt : ¬ m ≤ i := not_le.mpr (Finset.mem_range.mp hi)
              simp [hilt]
          have hshift := (hasSum_nat_add_iff m
            (f := fun n : ℕ ↦ (if m ≤ n then q m * c (n - m) else 0) * z ^ n)).mp (by
              convert (hcz.mul_left (q m * z ^ m)) using 1
              ext k
              simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, add_tsub_cancel_right]
              rw [pow_add]; ring)
          rwa [hinit, add_zero] at hshift
      have hsum_all := hasSum_sum fun m (_ : m ∈ Finset.range (K + 2)) ↦ hterm_hasSum m
      rw [← Finset.sum_mul, ← hQeval, hQ_prod_one] at hsum_all
      have h1_hasSum : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 0) * z ^ n) 1 := by
        simpa using hasSum_single (0 : ℕ)
          (f := fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 0) * z ^ n)
          (fun n hn ↦ by simp [hn])
      have hdiff := hsum_all.sub h1_hasSum
      rw [sub_self] at hdiff
      have heq_fn : (fun n : ℕ ↦
          (∑ m ∈ Finset.range (K + 2), (if m ≤ n then q m * c (n - m) else 0) * z ^ n) -
            (if n = 0 then (1 : ℂ) else 0) * z ^ n) =
          fun n : ℕ ↦ d n * z ^ n := by
        ext n
        dsimp [d]
        rw [sub_mul, ← Finset.sum_mul]
        have hfilt : ∑ m ∈ Finset.range (K + 2), (if m ≤ n then q m * c (n - m) else 0) =
            ∑ m ∈ Finset.range (min (n + 1) (K + 2)), q m * c (n - m) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext m
          simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
          omega
        rw [hfilt]
      rw [heq_fn] at hdiff
      exact hdiff.tsum_eq
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      have h0 := hd_zero 0
      dsimp [d, q] at h0
      simp only [min_eq_left (by omega : 1 ≤ K + 2), Finset.range_one,
        Finset.sum_singleton, wienerHopfDenomCoeff_zero, Complex.ofReal_one, tsub_zero,
        one_mul, sub_eq_zero] at h0
      rw [homWienerHopfSeq_zero, Complex.ofReal_one]
      exact h0.symm
    | succ k =>
      have hsucc := hd_zero (k + 1)
      dsimp [d, q] at hsucc
      simp only [sub_zero] at hsucc
      have hsum_full : (∑ m ∈ Finset.range (k + 2),
          (wienerHopfDenomCoeff rf m : ℂ) * c (k + 1 - m)) = 0 := by
        by_cases hlt : k + 2 ≤ K + 2
        · rwa [min_eq_left hlt] at hsucc
        · rw [min_eq_right (by omega)] at hsucc
          rw [← hsucc]
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
          rw [Finset.mem_range, not_lt] at hm
          have hqm : (wienerHopfDenomCoeff rf m : ℂ) = 0 := hq_zero m hm
          rw [hqm, zero_mul]
      rw [Finset.sum_range_succ', wienerHopfDenomCoeff_zero, Complex.ofReal_one, tsub_zero,
        one_mul, add_eq_zero_iff_eq_neg] at hsum_full
      have hneg_sum : -∑ m ∈ Finset.range (k + 1),
          (wienerHopfDenomCoeff rf (m + 1) : ℂ) * c (k - m) = c (k + 1) := by
        have h := congrArg Neg.neg hsum_full
        simpa [Nat.add_sub_add_right] using h
      rw [homWienerHopfSeq_succ, Complex.ofReal_neg, Complex.ofReal_sum]
      simp_rw [Complex.ofReal_mul]
      change -∑ m ∈ Finset.range (k + 1),
        (wienerHopfDenomCoeff rf (m + 1) : ℂ) * (homWienerHopfSeq rf (k - m) : ℂ) = c (k + 1)
      rw [← hneg_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmlt : m < k + 1 := Finset.mem_range.mp hm
      rw [ih (k - m) (by omega)]

/-- Rational product formula for the generating series of `homWienerHopfSeq` on the open unit
disk `‖z‖ < 1`. -/
theorem homWienerHopfGenFun_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    homWienerHopfGenFun (homWienerHopfSeq rf) z =
      1 / ((1 - z) ^ 2 * ∏ a : Fin (K - 1), (1 + z * rf.roots a)) := by
  let b : ℕ → ℂ := prodRecipCoeff rf (List.finRange (K - 1))
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_radius_gt_one rf
  have h1_le_rinv : (1 : ℝ) ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1.le
  have hz_rinv : ‖z‖ ≤ r⁻¹ := le_trans hz.le h1_le_rinv
  have hb_z := prodRecipCoeff_hasSum rf hr0 hr (List.finRange (K - 1)) hz_rinv
  have hg_z := geom_sq_hasSum hz
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (hg_z.2.congr fun m ↦ by rw [← norm_pow, ← norm_mul])
    (hb_z.2.congr fun j ↦ by rw [← norm_pow, ← norm_mul])
  rw [hg_z.1.tsum_eq, hb_z.1.tsum_eq] at hprod
  have hconv : (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      (((j + 1 : ℕ) : ℂ) * z ^ j) * (b (k - j) * z ^ (k - j))) =
      fun k : ℕ ↦ (homWienerHopfSeq rf k : ℂ) * z ^ k := by
    ext k
    symm
    rw [homWienerHopfSeq_eq_cauchy hρ rf k, Finset.sum_mul, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.add_sub_cancel]
    have hksub : k - (k - j) = j := Nat.sub_sub_self hjle
    rw [hksub]
    have hpow : z ^ j * z ^ (k - j) = z ^ k := by rw [← pow_add, Nat.add_sub_of_le hjle]
    calc
      ((j + 1 : ℕ) : ℂ) * b (k - j) * z ^ k
          = ((j + 1 : ℕ) : ℂ) * b (k - j) * (z ^ j * z ^ (k - j)) := by rw [hpow]
      _ = (((j + 1 : ℕ) : ℂ) * z ^ j) * (b (k - j) * z ^ (k - j)) := by ring
  rw [hconv] at hprod
  have hinv_prod : ((List.finRange (K - 1)).map fun a ↦ (1 + z * rf.roots a)⁻¹).prod =
      ((List.finRange (K - 1)).map fun a ↦ 1 + z * rf.roots a).prod⁻¹ := by
    rw [← list_prod_map_inv, List.map_map]
    rfl
  rw [homWienerHopfGenFun_def, hprod.tsum_eq, hinv_prod, Fin.prod_univ_def]
  field_simp

/-- Linear upper bound `|G_k| ≤ C (k + 1)` on `homWienerHopfSeq`. -/
theorem homWienerHopfSeq_le_linear {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ∃ C > 0, ∀ k : ℕ, |homWienerHopfSeq rf k| ≤ C * ((k + 1 : ℕ) : ℝ) := by
  let b : ℕ → ℂ := prodRecipCoeff rf (List.finRange (K - 1))
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_radius_gt_one rf
  have h1_le_rinv : (1 : ℝ) ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1.le
  have hb_at_one := prodRecipCoeff_hasSum rf hr0 hr (List.finRange (K - 1))
    (z := 1) (by simpa using h1_le_rinv)
  have hb_norm_sum : Summable (fun j : ℕ ↦ ‖b j‖) := by
    simpa [b] using hb_at_one.2
  let B : ℝ := ∑' j : ℕ, ‖b j‖
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ norm_nonneg _
  refine ⟨B + 1, by linarith, fun k ↦ ?_⟩
  have hcast : |homWienerHopfSeq rf k| = ‖(homWienerHopfSeq rf k : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hcast, homWienerHopfSeq_eq_cauchy hρ rf k]
  calc
    ‖∑ j ∈ Finset.range (k + 1), ((k - j + 1 : ℕ) : ℂ) * b j‖
        ≤ ∑ j ∈ Finset.range (k + 1), ‖((k - j + 1 : ℕ) : ℂ) * b j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1), ((k + 1 : ℕ) : ℝ) * ‖b j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k - j + 1 ≤ k + 1))
            (norm_nonneg _)
    _ = ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), ‖b j‖ := by rw [← Finset.mul_sum]
    _ ≤ ((k + 1 : ℕ) : ℝ) * B :=
          mul_le_mul_of_nonneg_left (hb_norm_sum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
            (by positivity)
    _ ≤ (B + 1) * ((k + 1 : ℕ) : ℝ) := by nlinarith

/-- Absolute summability of `∑_{k ≥ 0} G_k z^k` on the open unit disk `‖z‖ < 1`. -/
theorem summable_homWienerHopfSeq_mul_pow {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ (homWienerHopfSeq rf k : ℂ) * z ^ k) := by
  obtain ⟨C, hC_pos, hbound⟩ := homWienerHopfSeq_le_linear hρ rf
  have hgeom : Summable (fun k : ℕ ↦ C * (((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k)) := by
    have h := (geom_sq_hasSum (z := (‖z‖ : ℂ)) (by simpa using hz)).2.mul_left C
    simp only [Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg z)] at h
    exact h
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc
    |homWienerHopfSeq rf k| * ‖z‖ ^ k
        ≤ (C * ((k + 1 : ℕ) : ℝ)) * ‖z‖ ^ k :=
          mul_le_mul_of_nonneg_right (hbound k) (by positivity)
    _ = C * (((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k) := by ring

private lemma cauchy_weighted_tsum {u v : ℕ → ℂ}
    (hu : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * ‖u j‖))
    (hv : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * ‖v j‖)) :
    (∑' n : ℕ, (n : ℂ) * ∑ j ∈ Finset.range (n + 1), u j * v (n - j)) =
      (∑' j : ℕ, (j : ℂ) * u j) * (∑' m : ℕ, v m) +
        (∑' j : ℕ, u j) * (∑' m : ℕ, (m : ℂ) * v m) := by
  have hu0 : Summable (fun j : ℕ ↦ ‖u j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
      nlinarith [norm_nonneg (u j)]) hu
  have hv0 : Summable (fun j : ℕ ↦ ‖v j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
      nlinarith [norm_nonneg (v j)]) hv
  have hu1 : Summable (fun j : ℕ ↦ ‖(j : ℂ) * u j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
      rw [norm_mul, Complex.norm_natCast]
      have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ j + 1)
      nlinarith [norm_nonneg (u j)]) hu
  have hv1 : Summable (fun j : ℕ ↦ ‖(j : ℂ) * v j‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
      rw [norm_mul, Complex.norm_natCast]
      have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ j + 1)
      nlinarith [norm_nonneg (v j)]) hv
  have hp1 := hasSum_sum_range_mul_of_summable_norm hu1 hv0
  have hp2 := hasSum_sum_range_mul_of_summable_norm hu0 hv1
  have hsum := hp1.add hp2
  have hconv : (fun n : ℕ ↦
      (∑ j ∈ Finset.range (n + 1), ((j : ℂ) * u j) * v (n - j)) +
        ∑ j ∈ Finset.range (n + 1), u j * (((n - j : ℕ) : ℂ) * v (n - j))) =
      fun n : ℕ ↦ (n : ℂ) * ∑ j ∈ Finset.range (n + 1), u j * v (n - j) := by
    ext n
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : ((n - j : ℕ) : ℂ) = (n : ℂ) - (j : ℂ) := Nat.cast_sub hjle
    rw [hcast]; ring
  rw [hconv] at hsum
  exact hsum.tsum_eq

private lemma prodRecipCoeff_tsum_one {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ)
    (l : List (Fin (K - 1))) :
    (∑' j : ℕ, prodRecipCoeff rf l j) = (l.map fun a ↦ (1 + rf.roots a)⁻¹).prod := by
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_radius_gt_one rf
  have h1_le_rinv : (1 : ℝ) ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1.le
  have h := (prodRecipCoeff_hasSum rf hr0 hr l (z := 1) (by simpa using h1_le_rinv)).1
  simpa using h.tsum_eq

private lemma prodRecipCoeff_weighted_tsum {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ)
    (l : List (Fin (K - 1))) :
    Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * ‖prodRecipCoeff rf l j‖) ∧
      (∑' j : ℕ, (j : ℂ) * prodRecipCoeff rf l j) =
        -((l.map fun a ↦ (1 + rf.roots a)⁻¹).prod *
          (l.map fun a ↦ rf.roots a / (1 + rf.roots a)).sum) := by
  induction l with
  | nil =>
    refine ⟨?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [prodRecipCoeff, hn0]
    · simp [prodRecipCoeff]
  | cons a l ih =>
    have ha_lt : ‖-rf.roots a‖ < 1 := by rw [norm_neg]; exact rf.norm_lt_one a
    have hgeom_lin : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * ‖(-rf.roots a) ^ j‖) := by
      have h := (geom_sq_hasSum (z := (-rf.roots a)) ha_lt).2
      simp only [Complex.norm_natCast] at h
      exact h.congr fun j ↦ by rw [norm_pow]
    have hcons_sum :
        Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * ‖prodRecipCoeff rf (a :: l) j‖) := by
      have h1 := (hasSum_sum_range_mul_of_summable_norm
        (f := fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * ‖(-rf.roots a) ^ j‖)
        (g := fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * ‖prodRecipCoeff rf l j‖)
        (hgeom_lin.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)
        (ih.1.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)).summable
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h1
      simp only [prodRecipCoeff]
      calc
        ((n + 1 : ℕ) : ℝ) *
            ‖∑ j ∈ Finset.range (n + 1), (-rf.roots a) ^ j * prodRecipCoeff rf l (n - j)‖
            ≤ ((n + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (n + 1),
                ‖(-rf.roots a) ^ j * prodRecipCoeff rf l (n - j)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ ∑ j ∈ Finset.range (n + 1),
              (((j + 1 : ℕ) : ℝ) * ‖(-rf.roots a) ^ j‖) *
                (((n - j + 1 : ℕ) : ℝ) * ‖prodRecipCoeff rf l (n - j)‖) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [norm_mul]
              have hidx : ((n + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((n - j + 1 : ℕ) : ℝ) := by
                have hnat : n + 1 ≤ (j + 1) * (n - j + 1) := by
                  calc
                    n + 1 = (j + 1) + (n - j) := by omega
                    _ ≤ (j + 1) * 1 + (j + 1) * (n - j) := by nlinarith
                    _ = (j + 1) * (n - j + 1) := by ring
                exact_mod_cast hnat
              calc
                ((n + 1 : ℕ) : ℝ) * (‖(-rf.roots a) ^ j‖ * ‖prodRecipCoeff rf l (n - j)‖)
                    ≤ (((j + 1 : ℕ) : ℝ) * ((n - j + 1 : ℕ) : ℝ)) *
                        (‖(-rf.roots a) ^ j‖ * ‖prodRecipCoeff rf l (n - j)‖) :=
                      mul_le_mul_of_nonneg_right hidx (by positivity)
                _ = (((j + 1 : ℕ) : ℝ) * ‖(-rf.roots a) ^ j‖) *
                      (((n - j + 1 : ℕ) : ℝ) * ‖prodRecipCoeff rf l (n - j)‖) := by ring
    refine ⟨hcons_sum, ?_⟩
    simp only [prodRecipCoeff, List.map_cons, List.prod_cons, List.sum_cons]
    rw [cauchy_weighted_tsum hgeom_lin ih.1]
    set w : ℂ := -rf.roots a
    have hw_lt : ‖w‖ < 1 := ha_lt
    have h1w_eq : 1 - w = 1 + rf.roots a := by dsimp [w]; ring
    have ha1 : 1 - w ≠ 0 := by rw [h1w_eq]; exact rf.one_add_ne_zero a
    have hgeom0 : (∑' j : ℕ, w ^ j) = (1 + rf.roots a)⁻¹ := by
      rw [← h1w_eq]
      exact (hasSum_geometric_of_norm_lt_one hw_lt).tsum_eq
    have hgeom1 : (∑' j : ℕ, (j : ℂ) * w ^ j) =
        -(rf.roots a / (1 + rf.roots a)) * (1 + rf.roots a)⁻¹ := by
      have hs0 : Summable (fun j : ℕ ↦ (j : ℂ) * w ^ j) :=
        Summable.of_norm_bounded hgeom_lin fun j ↦ by
          rw [norm_mul, Complex.norm_natCast]
          have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ j + 1)
          nlinarith [norm_nonneg (w ^ j)]
      have hs1 : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℂ) * w ^ (j + 1)) :=
        (summable_nat_add_iff 1).mpr hs0
      have htail : HasSum (fun j : ℕ ↦ w ^ (j + 1)) (w * (1 - w)⁻¹) := by
        refine (hasSum_nat_add_iff 1 (f := fun j : ℕ ↦ w ^ j)).mpr ?_
        have hg := hasSum_geometric_of_norm_lt_one hw_lt
        have heq : w * (1 - w)⁻¹ + ∑ i ∈ Finset.range 1, w ^ i = (1 - w)⁻¹ := by
          rw [Finset.sum_range_one, pow_zero]
          field_simp [ha1]; ring
        rwa [heq]
      have hdiff : (∑' j : ℕ, (j : ℂ) * w ^ j) -
          ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * w ^ (j + 1) = 0 := by
        have hsum0 : HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : ℂ) * w ^ (j + 1))
            (∑' j : ℕ, (j : ℂ) * w ^ j) :=
          (hasSum_nat_add_iff 1 (f := fun j : ℕ ↦ (j : ℂ) * w ^ j)).mpr
            (by simpa [Finset.sum_range_one] using hs0.hasSum)
        rw [hsum0.tsum_eq, sub_self]
      have hmul_eq : (1 - w) * ∑' j : ℕ, (j : ℂ) * w ^ j =
          ((∑' j : ℕ, (j : ℂ) * w ^ j) - ∑' j : ℕ, ((j + 1 : ℕ) : ℂ) * w ^ (j + 1)) +
            ∑' j : ℕ, w ^ (j + 1) := by
        rw [← tsum_mul_left, ← hs0.tsum_sub hs1, ← (hs0.sub hs1).tsum_add htail.summable]
        refine tsum_congr fun j ↦ ?_
        rw [Nat.cast_succ, pow_succ]; ring
      rw [hdiff, zero_add, htail.tsum_eq] at hmul_eq
      have hsol : ∑' j : ℕ, (j : ℂ) * w ^ j = w * (1 - w)⁻¹ / (1 - w) := by
        rw [← hmul_eq, mul_div_cancel_left₀ _ ha1]
      rw [hsol, h1w_eq]
      dsimp [w]
      field_simp [rf.one_add_ne_zero a]
    rw [hgeom1, prodRecipCoeff_tsum_one rf l, hgeom0, ih.2]
    ring

private lemma cauchy_linear_tail_bound {b : ℕ → ℂ} {r B : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hB0 : 0 ≤ B)
    (hb_le : ∀ j : ℕ, ‖b j‖ ≤ B * r ^ j) (k : ℕ) :
    ‖(∑ j ∈ Finset.range (k + 1), ((k - j + 1 : ℕ) : ℂ) * b j) -
      (((k + 1 : ℕ) : ℂ) * (∑' j : ℕ, b j) - ∑' j : ℕ, (j : ℂ) * b j)‖ ≤
      (2 * B * (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * r ^ j) *
        (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (Real.sqrt r) ^ j) * r) * (Real.sqrt r) ^ k := by
  have hgeom_lin : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * r ^ j) := by
    have h := (geom_sq_hasSum (z := (r : ℂ)) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)).2
    refine h.congr fun j ↦ ?_
    rw [Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hs1 : Real.sqrt r < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hr0.le hr1
  have hgeom_lin_s : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * (Real.sqrt r) ^ j) := by
    have h := (geom_sq_hasSum (z := ((Real.sqrt r : ℝ) : ℂ)) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; exact hs1)).2
    refine h.congr fun j ↦ ?_
    rw [Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have hb0 : Summable b :=
    Summable.of_norm_bounded (hgeom_lin.mul_left B) fun j ↦ by
      have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
      calc
        ‖b j‖ ≤ B * r ^ j := hb_le j
        _ = B * (1 * r ^ j) := by ring
        _ ≤ B * (((j + 1 : ℕ) : ℝ) * r ^ j) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0.le j)) hB0
  have hb1 : Summable (fun j : ℕ ↦ (j : ℂ) * b j) :=
    Summable.of_norm_bounded (hgeom_lin.mul_left B) fun j ↦ by
      rw [norm_mul, Complex.norm_natCast]
      have hj : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ j + 1)
      calc
        (j : ℝ) * ‖b j‖ ≤ ((j + 1 : ℕ) : ℝ) * (B * r ^ j) :=
          mul_le_mul hj (hb_le j) (norm_nonneg _) (by positivity)
        _ = B * (((j + 1 : ℕ) : ℝ) * r ^ j) := by ring
  have htail_eq : (∑ j ∈ Finset.range (k + 1), ((k - j + 1 : ℕ) : ℂ) * b j) -
      (((k + 1 : ℕ) : ℂ) * (∑' j : ℕ, b j) - ∑' j : ℕ, (j : ℂ) * b j) =
      (∑' m : ℕ, ((m + k + 1 : ℕ) : ℂ) * b (m + k + 1)) -
        ((k + 1 : ℕ) : ℂ) * ∑' m : ℕ, b (m + k + 1) := by
    have hfin : (∑ j ∈ Finset.range (k + 1), ((k - j + 1 : ℕ) : ℂ) * b j) =
        ((k + 1 : ℕ) : ℂ) * (∑ j ∈ Finset.range (k + 1), b j) -
          ∑ j ∈ Finset.range (k + 1), (j : ℂ) * b j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcast : ((k - j + 1 : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) - (j : ℂ) := by
        have : k - j + 1 + j = k + 1 := by omega
        have hc : ((k - j + 1 + j : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) := congrArg Nat.cast this
        rw [Nat.cast_add] at hc
        exact eq_sub_of_add_eq hc
      rw [hcast]; ring
    rw [hfin, ← hb0.sum_add_tsum_nat_add (k + 1), ← hb1.sum_add_tsum_nat_add (k + 1)]
    simp only [Nat.add_assoc]
    ring
  set M : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * r ^ j
  set Ms : ℝ := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (Real.sqrt r) ^ j
  have hM0 : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
  have hMs0 : 0 ≤ Ms := tsum_nonneg fun _ ↦ by positivity
  have hs_tail0 : Summable (fun m : ℕ ↦ b (m + k + 1)) := (summable_nat_add_iff (k + 1)).mpr hb0
  have hs_tail1 : Summable (fun m : ℕ ↦ ((m + k + 1 : ℕ) : ℂ) * b (m + k + 1)) :=
    (summable_nat_add_iff (k + 1)).mpr hb1
  have hnorm_tail0 : ‖∑' m : ℕ, b (m + k + 1)‖ ≤ B * M * r ^ (k + 1) := by
    have hdom : Summable (fun m : ℕ ↦ B * ((m + 1 : ℕ) : ℝ) * r ^ (m + k + 1)) := by
      refine ((hgeom_lin.mul_left B).mul_right (r ^ (k + 1))).congr fun m ↦ ?_
      rw [pow_add]; ring
    calc
      ‖∑' m : ℕ, b (m + k + 1)‖ ≤ ∑' m : ℕ, ‖b (m + k + 1)‖ := norm_tsum_le_tsum_norm hs_tail0.norm
      _ ≤ ∑' m : ℕ, B * ((m + 1 : ℕ) : ℝ) * r ^ (m + k + 1) := by
            refine Summable.tsum_le_tsum (fun m ↦ ?_) hs_tail0.norm hdom
            have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
            calc
              ‖b (m + k + 1)‖ ≤ B * r ^ (m + k + 1) := hb_le (m + k + 1)
              _ = B * 1 * r ^ (m + k + 1) := by ring
              _ ≤ B * ((m + 1 : ℕ) : ℝ) * r ^ (m + k + 1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1 hB0) (pow_nonneg hr0.le (m + k + 1))
      _ = B * M * r ^ (k + 1) := by
            have hpull : (fun m : ℕ ↦ B * ((m + 1 : ℕ) : ℝ) * r ^ (m + k + 1)) =
                fun m : ℕ ↦ (B * r ^ (k + 1)) * (((m + 1 : ℕ) : ℝ) * r ^ m) := by
              ext m; rw [pow_add]; ring
            rw [hpull, tsum_mul_left]; dsimp [M]; ring
  have hnorm_tail1 : ‖∑' m : ℕ, ((m + k + 1 : ℕ) : ℂ) * b (m + k + 1)‖ ≤
      B * ((k + 1 : ℕ) : ℝ) * M * r ^ (k + 1) := by
    have hdom : Summable (fun m : ℕ ↦
        B * ((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ (m + k + 1)) := by
      refine ((hgeom_lin.mul_left (B * ((k + 1 : ℕ) : ℝ))).mul_right (r ^ (k + 1))).congr
        fun m ↦ ?_
      rw [pow_add]; ring
    calc
      ‖∑' m : ℕ, ((m + k + 1 : ℕ) : ℂ) * b (m + k + 1)‖
          ≤ ∑' m : ℕ, ‖((m + k + 1 : ℕ) : ℂ) * b (m + k + 1)‖ :=
            norm_tsum_le_tsum_norm hs_tail1.norm
      _ ≤ ∑' m : ℕ, B * ((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ (m + k + 1) := by
            refine Summable.tsum_le_tsum (fun m ↦ ?_) hs_tail1.norm hdom
            rw [norm_mul, Complex.norm_natCast]
            have hnat : m + k + 1 ≤ (k + 1) * (m + 1) := by
              calc
                m + k + 1 = (k + 1) + m := by omega
                _ ≤ (k + 1) * 1 + (k + 1) * m := by nlinarith
                _ = (k + 1) * (m + 1) := by ring
            have hidx : ((m + k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
              exact_mod_cast hnat
            calc
              ((m + k + 1 : ℕ) : ℝ) * ‖b (m + k + 1)‖
                  ≤ (((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * (B * r ^ (m + k + 1)) :=
                    mul_le_mul hidx (hb_le (m + k + 1)) (norm_nonneg _) (by positivity)
              _ = B * ((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ (m + k + 1) := by ring
      _ = B * ((k + 1 : ℕ) : ℝ) * M * r ^ (k + 1) := by
            have hpull : (fun m : ℕ ↦
                B * ((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * r ^ (m + k + 1)) =
                fun m : ℕ ↦ (B * ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) *
                  (((m + 1 : ℕ) : ℝ) * r ^ m) := by
              ext m; rw [pow_add]; ring
            rw [hpull, tsum_mul_left]; dsimp [M]; ring
  have hk_sqrt : ((k + 1 : ℕ) : ℝ) * r ^ k ≤ Ms * (Real.sqrt r) ^ k := by
    have hle : ((k + 1 : ℕ) : ℝ) * (Real.sqrt r) ^ k ≤ Ms :=
      hgeom_lin_s.le_tsum k fun _ _ ↦ by positivity
    have hr_sq : r ^ k = (Real.sqrt r) ^ k * (Real.sqrt r) ^ k := by
      rw [← mul_pow, Real.mul_self_sqrt hr0.le]
    calc
      ((k + 1 : ℕ) : ℝ) * r ^ k = (((k + 1 : ℕ) : ℝ) * (Real.sqrt r) ^ k) * (Real.sqrt r) ^ k := by
        rw [hr_sq]; ring
      _ ≤ Ms * (Real.sqrt r) ^ k := mul_le_mul_of_nonneg_right hle (pow_nonneg hs0.le k)
  calc
    ‖(∑ j ∈ Finset.range (k + 1), ((k - j + 1 : ℕ) : ℂ) * b j) -
        (((k + 1 : ℕ) : ℂ) * (∑' j : ℕ, b j) - ∑' j : ℕ, (j : ℂ) * b j)‖
        ≤ ‖∑' m : ℕ, ((m + k + 1 : ℕ) : ℂ) * b (m + k + 1)‖ +
            ‖((k + 1 : ℕ) : ℂ) * ∑' m : ℕ, b (m + k + 1)‖ := by
          rw [htail_eq]; exact norm_sub_le _ _
    _ ≤ B * ((k + 1 : ℕ) : ℝ) * M * r ^ (k + 1) +
          ((k + 1 : ℕ) : ℝ) * (B * M * r ^ (k + 1)) := by
        rw [norm_mul, Complex.norm_natCast]
        gcongr
    _ = (2 * B * M * r) * (((k + 1 : ℕ) : ℝ) * r ^ k) := by rw [pow_succ]; ring
    _ ≤ (2 * B * M * r) * (Ms * (Real.sqrt r) ^ k) :=
        mul_le_mul_of_nonneg_left hk_sqrt (by positivity)
    _ = (2 * B * M * Ms * r) * (Real.sqrt r) ^ k := by ring

/-- Exponential convergence of `G_k` to the linear asymptotic `(k + ℓ) / (ℰ √D)` with geometric
rate `0 < c < 1`. -/
theorem homWienerHopfSeq_asymptotic {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    (∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 0 ≤ C ∧ ∀ k : ℕ,
      |homWienerHopfSeq rf k -
        ((k : ℝ) + extrapolationLength rf) /
          (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ))| ≤ C * c ^ k) ∧
    Filter.Tendsto (fun k : ℕ ↦ homWienerHopfSeq rf k -
        ((k : ℝ) + extrapolationLength rf) /
          (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ)))
      Filter.atTop (nhds 0) := by
  set b : ℕ → ℂ := prodRecipCoeff rf (List.finRange (K - 1)) with hb_def
  have hw := prodRecipCoeff_weighted_tsum rf (List.finRange (K - 1))
  have hinv_prod : (List.map (fun a ↦ (1 + rf.roots a)⁻¹) (List.finRange (K - 1))).prod =
      (∏ a : Fin (K - 1), (1 + rf.roots a))⁻¹ := by
    simpa [Fin.prod_univ_def, Function.comp_def] using
      list_prod_map_inv ((List.finRange (K - 1)).map fun a ↦ 1 + rf.roots a)
  have hS₀_eq : (∑' j : ℕ, b j) = (∏ a : Fin (K - 1), (1 + rf.roots a))⁻¹ := by
    rw [hb_def, prodRecipCoeff_tsum_one, hinv_prod]
  have hS₁_eq : (∑' j : ℕ, (j : ℂ) * b j) = -((∏ a : Fin (K - 1), (1 + rf.roots a))⁻¹ *
      ∑ a : Fin (K - 1), rf.roots a / (1 + rf.roots a)) := by
    rw [hb_def, hw.2, hinv_prod, Fin.sum_univ_def]
  have hprod_real : (∏ a : Fin (K - 1), (1 + rf.roots a)) =
      ((enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) : ℝ) : ℂ) := by
    have him := (rootFactorization_im_eq_zero hρ rf).2.1
    have hre := enhancementFactor_mul_sqrt_diffusionCoeff hρ rf
    exact Complex.ext (by simpa using hre.symm) him
  have hell_real : (1 + ∑ a : Fin (K - 1), rf.roots a / (1 + rf.roots a)) =
      (extrapolationLength rf : ℂ) := by
    have him := (rootFactorization_im_eq_zero hρ rf).2.2
    rw [extrapolationLength_def]
    exact Complex.ext (by simp) (by simpa using him)
  have hasym_re : ∀ k : ℕ,
      (((k + 1 : ℕ) : ℂ) * (∑' j : ℕ, b j) - ∑' j : ℕ, (j : ℂ) * b j).re =
      ((k : ℝ) + extrapolationLength rf) /
        (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ)) := fun k ↦ by
    have hid : ((k + 1 : ℕ) : ℂ) * (∑' j : ℕ, b j) - (∑' j : ℕ, (j : ℂ) * b j) =
        ((((k : ℝ) + extrapolationLength rf) /
          (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ)) : ℝ) : ℂ) := by
      rw [hS₀_eq, hS₁_eq, hprod_real]
      have hell' : (1 + ∑ a : Fin (K - 1), rf.roots a / (1 + rf.roots a)) =
          (extrapolationLength rf : ℂ) := hell_real
      calc
        ((k + 1 : ℕ) : ℂ) * ((enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) : ℝ) : ℂ)⁻¹ -
            -(((enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) : ℝ) : ℂ)⁻¹ *
              ∑ a : Fin (K - 1), rf.roots a / (1 + rf.roots a))
            = ((enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) : ℝ) : ℂ)⁻¹ *
                ((k : ℂ) + (1 + ∑ a : Fin (K - 1), rf.roots a / (1 + rf.roots a))) := by
              rw [Nat.cast_succ]; ring
        _ = ((enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) : ℝ) : ℂ)⁻¹ *
              ((k : ℂ) + (extrapolationLength rf : ℂ)) := by rw [hell']
        _ = ((((k : ℝ) + extrapolationLength rf) /
              (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ)) : ℝ) : ℂ) := by
            push_cast; ring
    rw [hid, Complex.ofReal_re]
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_radius_gt_one rf
  have hrinv0 : 0 < r⁻¹ := inv_pos.mpr hr0
  have hr_hasSum := prodRecipCoeff_hasSum rf hr0 hr (List.finRange (K - 1))
    (z := ((r⁻¹ : ℝ) : ℂ)) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrinv0])
  set B : ℝ := ∑' j : ℕ, ‖b j‖ * (r⁻¹) ^ j
  have hB0 : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
  have hb_le : ∀ j : ℕ, ‖b j‖ ≤ B * r ^ j := fun j ↦ by
    have hsum_r : Summable (fun n : ℕ ↦ ‖b n‖ * (r⁻¹) ^ n) := by
      refine hr_hasSum.2.congr fun n ↦ ?_
      rw [hb_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrinv0]
    have hle := hsum_r.le_tsum j fun _ _ ↦ by positivity
    calc
      ‖b j‖ = (‖b j‖ * (r⁻¹) ^ j) * r ^ j := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hr0), one_pow, mul_one]
      _ ≤ B * r ^ j := mul_le_mul_of_nonneg_right hle (pow_nonneg hr0.le j)
  set C : ℝ := 2 * B * (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * r ^ j) *
    (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (Real.sqrt r) ^ j) * r
  have hC0 : 0 ≤ C := by
    have hM0 : 0 ≤ ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * r ^ j := tsum_nonneg fun _ ↦ by positivity
    have hMs0 : 0 ≤ ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (Real.sqrt r) ^ j :=
      tsum_nonneg fun _ ↦ by positivity
    positivity
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hs1 : Real.sqrt r < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hr0.le hr1
  have hexp_bound : ∀ k : ℕ, |homWienerHopfSeq rf k -
      ((k : ℝ) + extrapolationLength rf) /
        (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ))| ≤
      C * (Real.sqrt r) ^ k := fun k ↦ by
    let target : ℝ := ((k : ℝ) + extrapolationLength rf) /
      (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ))
    have hre_eq : (homWienerHopfSeq rf k - target) =
        (((homWienerHopfSeq rf k : ℂ) -
          (((k + 1 : ℕ) : ℂ) * (∑' j : ℕ, b j) - ∑' j : ℕ, (j : ℂ) * b j))).re := by
      simp only [Complex.sub_re, Complex.ofReal_re, hasym_re k, target]
    calc
      |homWienerHopfSeq rf k - target|
          ≤ ‖(homWienerHopfSeq rf k : ℂ) -
              (((k + 1 : ℕ) : ℂ) * (∑' j : ℕ, b j) - ∑' j : ℕ, (j : ℂ) * b j)‖ := by
            rw [hre_eq]; exact Complex.abs_re_le_norm _
      _ = ‖(∑ j ∈ Finset.range (k + 1), ((k - j + 1 : ℕ) : ℂ) * b j) -
            (((k + 1 : ℕ) : ℂ) * (∑' j : ℕ, b j) - ∑' j : ℕ, (j : ℂ) * b j)‖ := by
            rw [homWienerHopfSeq_eq_cauchy hρ rf k, hb_def]
      _ ≤ C * (Real.sqrt r) ^ k := cauchy_linear_tail_bound hr0 hr1 hB0 hb_le k
  refine ⟨⟨Real.sqrt r, C, hs0, hs1, hC0, hexp_bound⟩, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Filter.Tendsto (fun k : ℕ ↦ C * (Real.sqrt r) ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1).const_mul C
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  exact hexp_bound k


end

end Papers.arxiv_2510_17329
