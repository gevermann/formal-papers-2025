/-
Copyright (c) 2025 Jacob Kewarth (source paper, CC BY 4.0).
Adapted from "On the Rigidity of the Roots of Power Series with Constrained Coefficients"
(https://arxiv.org/abs/2505.18317), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/).
Modifications: Formalized in Lean 4; provided without warranties of any kind;
no endorsement by the original author is implied.
-/

module

public import Papers.arxiv_2505_18317.Recursion

/-!
# Rigidity of Constrained Power Series Root Sets

Formalization of Section 6 (Rigidity) and Section 6.1 (Geometric Interpretation for Early
Rigidity) of `Sigma_Sets.tex` (`arXiv:2505.18317v1`) under
standard Lean axioms:

1. Proposition 6.1 (`maxAbsCoeff_eq_of_sigmaSet_eq`, `sSup_eq_of_sigmaSet_eq`): equality of
   `sigmaSet` for normalized symmetric real coefficient sets forces equality of maximum absolute
   values and suprema, with `counterexample_prop61_asymmetric` showing symmetry is necessary.
2. Theorem 6.2 (`\label{weakrigidity}`, `early_rigidity`): for symmetric normalized integer
   coefficient sets with identical `sigmaSet`, all integer elements `k` with
   `1 < k < 2 * Real.sqrt (sSup S) + 1` agree (`k ∈ S ↔ k ∈ T`), via the quadratic root
   criterion `early_rigidity_mem_iff`.
3. Theorem 6.3 (`\label{quasirigidity}`, `quasi_rigidity`): for symmetric normalized integer
   coefficient sets with identical `sigmaSet`, `(k : ℝ) ∈ S` implies at least one of
   `k - 1`, `k`, or `k + 1` belongs to `T`, with `counterexample_thm63_asymmetric` showing
   symmetry is necessary.
4. Corollary 6.4 (`isolated_gap_rigidity`): isolated elements bounding a gap of width greater than
   `3` in `S` persist in `T` together with the empty open gap `(a, b)`.
5. Section 6.1 (`nthSpike`, `nthSpikeBox`, `cos_angle_bounds_of_tsum_unit_eq_zero`,
   `coeff_one_bounds_of_tsum_unit_eq_zero`): spike components, coordinate boxes, and 2-step
   angle/coefficient bounds.

## Main declarations

* `Papers.«arxiv-2505.18317».maxAbsCoeff_eq_of_sigmaSet_eq`,
  `Papers.«arxiv-2505.18317».sSup_eq_of_sigmaSet_eq`,
  `Papers.«arxiv-2505.18317».counterexample_prop61_asymmetric`.
* `Papers.«arxiv-2505.18317».earlyQuadRoot`, `Papers.«arxiv-2505.18317».earlyQuadRoot_def`,
  `Papers.«arxiv-2505.18317».early_rigidity_mem_iff`,
  `Papers.«arxiv-2505.18317».early_rigidity`.
* `Papers.«arxiv-2505.18317».sigmaQuasiParam`, `Papers.«arxiv-2505.18317».sigmaQuasiParam_def`,
  `Papers.«arxiv-2505.18317».inv_add_sigmaQuasiParam_mem_sigmaSet_iff`,
  `Papers.«arxiv-2505.18317».quasi_rigidity`,
  `Papers.«arxiv-2505.18317».counterexample_thm63_asymmetric`,
  `Papers.«arxiv-2505.18317».isolated_gap_rigidity`.
* `Papers.«arxiv-2505.18317».nthSpike`, `Papers.«arxiv-2505.18317».nthSpike_def`,
  `Papers.«arxiv-2505.18317».nthSpikeBox`, `Papers.«arxiv-2505.18317».nthSpikeBox_def`,
  `Papers.«arxiv-2505.18317».mem_nthSpikeBox`,
  `Papers.«arxiv-2505.18317».cos_angle_bounds_of_tsum_unit_eq_zero`,
  `Papers.«arxiv-2505.18317».coeff_one_bounds_of_tsum_unit_eq_zero`.

For statement notes and counterexamples, see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_18317

open Complex Filter Metric Set Topology ConstrainedPowerSeries

section Prop61

/-- **Rigidity of the maximum absolute coefficient.** If `S` and `T` are symmetric normalized real
coefficient sets with `sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T)`, then
`maxAbsCoeff S = maxAbsCoeff T`. -/
theorem maxAbsCoeff_eq_of_sigmaSet_eq {S T : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsymS : IsSymmetricCoeffSet S)
    (hT : IsNormalizedCoeffSet T) (hsymT : IsSymmetricCoeffSet T)
    (heq : sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T)) :
    maxAbsCoeff S = maxAbsCoeff T := by
  have hM1S : 1 ≤ maxAbsCoeff S := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  have hM1T : 1 ≤ maxAbsCoeff T := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hT
  have hrad : angleRadius S 0 = angleRadius T 0 := by rw [angleRadius_def, angleRadius_def, heq]
  rw [angleRadius_zero_eq_inv_maxAbsCoeff_add_one hS hsymS,
    angleRadius_zero_eq_inv_maxAbsCoeff_add_one hT hsymT] at hrad
  linarith [inv_inj.mp hrad]

/-- **Rigidity of the supremum.** If `S` and `T` are symmetric normalized real coefficient sets
with `sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T)`, then `sSup S = sSup T`. -/
theorem sSup_eq_of_sigmaSet_eq {S T : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsymS : IsSymmetricCoeffSet S)
    (hT : IsNormalizedCoeffSet T) (hsymT : IsSymmetricCoeffSet T)
    (heq : sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T)) :
    sSup S = sSup T := by
  rw [sSup_eq_maxAbsCoeff_of_isSymmetric_finite hS.finite hS.nonempty hsymS,
    sSup_eq_maxAbsCoeff_of_isSymmetric_finite hT.finite hT.nonempty hsymT,
    maxAbsCoeff_eq_of_sigmaSet_eq hS hsymS hT hsymT heq]

private lemma neg_image_eq_of_triple {a b c a' b' c' : ℝ}
    (h : ({(-1 : ℝ) * a, (-1 : ℝ) * b, (-1 : ℝ) * c} : Set ℝ) = {a', b', c'}) :
    ((-1 : ℝ) * ·) '' ({a, b, c} : Set ℝ) = {a', b', c'} := by
  rw [← h]; ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨by rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> simp, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨a, Or.inl rfl, rfl⟩
  · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩

/-- **Counterexample showing supremum rigidity requires symmetry:** `S = {-2, -1, 1}` and
`T = {-1, 1, 2}` are both normalized and share the same `sigmaSet`, yet
`sSup S = 1 ≠ 2 = sSup T`. -/
theorem counterexample_prop61_asymmetric :
    let S : Set ℝ := {-2, -1, 1}
    let T : Set ℝ := {-1, 1, 2}
    IsNormalizedCoeffSet S ∧ IsNormalizedCoeffSet T ∧
      sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T) ∧
      sSup S = 1 ∧ sSup T = 2 ∧ sSup S ≠ sSup T := by
  let S : Set ℝ := {-2, -1, 1}
  let T : Set ℝ := {-1, 1, 2}
  have hS : IsNormalizedCoeffSet S := by
    refine ⟨((Set.finite_singleton (1 : ℝ)).insert (-1)).insert (-2), ⟨1, by simp [S]⟩,
      by simp [S], fun s hs hs0 ↦ ?_⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num
  have hT : IsNormalizedCoeffSet T := by
    refine ⟨((Set.finite_singleton (2 : ℝ)).insert 1).insert (-1), ⟨1, by simp [T]⟩,
      by simp [T], fun s hs hs0 ↦ ?_⟩
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num
  have hST : ((-1 : ℝ) * ·) '' S = T := by
    refine neg_image_eq_of_triple ?_
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num
    tauto
  have hsig : sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T) := by
    rw [← hST]
    exact (sigmaSet_image_ofReal_image_mul_eq S (by norm_num : (-1 : ℝ) ≠ 0)).symm
  have hsSupS : sSup S = 1 := by
    apply le_antisymm
    · refine csSup_le hS.nonempty fun s hs ↦ ?_
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl <;> norm_num
    · exact le_csSup hS.finite.bddAbove (by simp [S])
  have hsSupT : sSup T = 2 := by
    apply le_antisymm
    · refine csSup_le hT.nonempty fun s hs ↦ ?_
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl <;> norm_num
    · exact le_csSup hT.finite.bddAbove (by simp [T])
  refine ⟨hS, hT, hsig, hsSupS, hsSupT, ?_⟩
  linarith

end Prop61

section EarlyRigidity

/-- The first-quadrant root of `1 - (k + 1) * z + (M + k) * z ^ 2 = 0`, used to characterize
membership of `k` in symmetric integer coefficient sets. -/
@[expose] noncomputable def earlyQuadRoot (M : ℝ) (k : ℤ) : ℂ :=
  ((((k : ℝ) + 1 : ℝ) : ℂ) +
    Complex.I * (Real.sqrt (4 * (M + (k : ℝ)) - ((k : ℝ) + 1) ^ 2) : ℂ)) /
    ((2 * (M + (k : ℝ)) : ℝ) : ℂ)

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».earlyQuadRoot`. -/
theorem earlyQuadRoot_def (M : ℝ) (k : ℤ) :
    earlyQuadRoot M k =
      ((((k : ℝ) + 1 : ℝ) : ℂ) +
        Complex.I * (Real.sqrt (4 * (M + (k : ℝ)) - ((k : ℝ) + 1) ^ 2) : ℂ)) /
        ((2 * (M + (k : ℝ)) : ℝ) : ℂ) :=
  rfl

private lemma earlyQuadRoot_re (M : ℝ) (k : ℤ) :
    (earlyQuadRoot M k).re = ((k : ℝ) + 1) / (2 * (M + (k : ℝ))) := by
  rw [earlyQuadRoot_def, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero]
  ring

private lemma earlyQuadRoot_im (M : ℝ) (k : ℤ) :
    (earlyQuadRoot M k).im =
      Real.sqrt (4 * (M + (k : ℝ)) - ((k : ℝ) + 1) ^ 2) / (2 * (M + (k : ℝ))) := by
  rw [earlyQuadRoot_def, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, one_mul, zero_add, mul_zero, Complex.add_re,
    Complex.mul_re, sub_zero, div_eq_mul_inv]

private lemma earlyQuadRoot_disc_pos {M : ℝ} {k : ℤ} (hk1 : 1 < k) (hM1 : 1 ≤ M)
    (hk2 : (k : ℝ) < 2 * Real.sqrt M + 1) :
    0 < 4 * (M + (k : ℝ)) - ((k : ℝ) + 1) ^ 2 := by
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hsqrt : (k : ℝ) - 1 < 2 * Real.sqrt M := by linarith
  have hsq : ((k : ℝ) - 1) ^ 2 < (2 * Real.sqrt M) ^ 2 :=
    sq_lt_sq' (by linarith) hsqrt
  rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
  linarith

private lemma earlyQuadRoot_im_pos {M : ℝ} {k : ℤ} (hk1 : 1 < k) (hM1 : 1 ≤ M)
    (hk2 : (k : ℝ) < 2 * Real.sqrt M + 1) :
    0 < (earlyQuadRoot M k).im := by
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hdisc := earlyQuadRoot_disc_pos hk1 hM1 hk2
  rw [earlyQuadRoot_im]
  exact div_pos (Real.sqrt_pos.mpr hdisc) (by linarith)

private lemma earlyQuadRoot_normSq {M : ℝ} {k : ℤ} (hk1 : 1 < k) (hM1 : 1 ≤ M)
    (hk2 : (k : ℝ) < 2 * Real.sqrt M + 1) :
    Complex.normSq (earlyQuadRoot M k) = (M + (k : ℝ))⁻¹ := by
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hdisc := earlyQuadRoot_disc_pos hk1 hM1 hk2
  have hden : (2 * (M + (k : ℝ))) ≠ 0 := by linarith
  have hMk : M + (k : ℝ) ≠ 0 := by linarith
  rw [Complex.normSq_apply, earlyQuadRoot_re, earlyQuadRoot_im]
  rw [← sq, ← sq, div_pow, div_pow, Real.sq_sqrt hdisc.le]
  field_simp [hden, hMk]
  ring

private lemma earlyQuadRoot_norm {M : ℝ} {k : ℤ} (hk1 : 1 < k) (hM1 : 1 ≤ M)
    (hk2 : (k : ℝ) < 2 * Real.sqrt M + 1) :
    ‖earlyQuadRoot M k‖ = (Real.sqrt (M + (k : ℝ)))⁻¹ := by
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hMk_pos : 0 < M + (k : ℝ) := by linarith
  have hsq : ‖earlyQuadRoot M k‖ ^ 2 = ((Real.sqrt (M + (k : ℝ)))⁻¹) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, earlyQuadRoot_normSq hk1 hM1 hk2, inv_pow,
      Real.sq_sqrt hMk_pos.le]
  exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp hsq

private lemma earlyQuadRoot_norm_lt_one {M : ℝ} {k : ℤ} (hk1 : 1 < k) (hM1 : 1 ≤ M)
    (hk2 : (k : ℝ) < 2 * Real.sqrt M + 1) :
    ‖earlyQuadRoot M k‖ < 1 := by
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  rw [earlyQuadRoot_norm hk1 hM1 hk2]
  have h1 : 1 < Real.sqrt (M + (k : ℝ)) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  exact inv_lt_one_of_one_lt₀ h1

private lemma earlyQuadRoot_two_mul_inv_re {M : ℝ} {k : ℤ} (hk1 : 1 < k) (hM1 : 1 ≤ M)
    (hk2 : (k : ℝ) < 2 * Real.sqrt M + 1) :
    2 * ((earlyQuadRoot M k)⁻¹).re = (k : ℝ) + 1 := by
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hMk : M + (k : ℝ) ≠ 0 := by linarith
  rw [Complex.inv_re, earlyQuadRoot_normSq hk1 hM1 hk2, earlyQuadRoot_re]
  field_simp [hMk]

private lemma earlyQuadRoot_norm_inv_sq {M : ℝ} {k : ℤ} (hk1 : 1 < k) (hM1 : 1 ≤ M)
    (hk2 : (k : ℝ) < 2 * Real.sqrt M + 1) :
    ‖earlyQuadRoot M k‖⁻¹ ^ 2 = M + (k : ℝ) := by
  rw [earlyQuadRoot_norm hk1 hM1 hk2, inv_inv, Real.sq_sqrt]
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  linarith

/-- `earlyQuadRoot M k` satisfies `1 - (k + 1) * z + (M + k) * z ^ 2 = 0`. -/
theorem earlyQuadRoot_quad_eq_zero {M : ℝ} {k : ℤ} (hk1 : 1 < k) (hM1 : 1 ≤ M)
    (hk2 : (k : ℝ) < 2 * Real.sqrt M + 1) :
    1 - (((k : ℝ) + 1 : ℝ) : ℂ) * earlyQuadRoot M k +
      ((M + (k : ℝ) : ℝ) : ℂ) * (earlyQuadRoot M k) ^ 2 = 0 := by
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hMk : M + (k : ℝ) ≠ 0 := by linarith
  have hdisc := earlyQuadRoot_disc_pos hk1 hM1 hk2
  set lam := earlyQuadRoot M k
  set s := Real.sqrt (4 * (M + (k : ℝ)) - ((k : ℝ) + 1) ^ 2)
  have hre : lam.re = ((k : ℝ) + 1) / (2 * (M + (k : ℝ))) := earlyQuadRoot_re M k
  have him : lam.im = s / (2 * (M + (k : ℝ))) := earlyQuadRoot_im M k
  have hsq : s ^ 2 = 4 * (M + (k : ℝ)) - ((k : ℝ) + 1) ^ 2 := Real.sq_sqrt hdisc.le
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re,
      pow_two, hre, him]
    field_simp [hMk]
    nlinarith [hsq]
  · simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im,
      pow_two, hre, him]
    field_simp [hMk]
    ring

private lemma int_twoStepSeq_step_eq_max {p : ℕ → ℤ} {MZ k A : ℤ}
    (hk : 2 ≤ k) (hMZ : 2 ≤ MZ) (hA : 1 ≤ A)
    (hp_le : ∀ j, |p j| ≤ MZ) (hq_le : ∀ j, |twoStepSeq p (k + 1) (MZ + k) j| ≤ A)
    {j : ℕ} (hj : twoStepSeq p (k + 1) (MZ + k) j = A) :
    twoStepSeq p (k + 1) (MZ + k) (j + 1) = A := by
  set q := twoStepSeq p (k + 1) (MZ + k)
  by_contra hne
  have hq1_le : q (j + 1) ≤ A - 1 := by
    have hle : q (j + 1) ≤ A := (abs_le.mp (hq_le (j + 1))).2
    omega
  have hq2_ge : -A ≤ q (j + 2) := (abs_le.mp (hq_le (j + 2))).1
  have hp2_le : p (j + 2) ≤ MZ := (abs_le.mp (hp_le (j + 2))).2
  have hrec : p (j + 2) = q (j + 2) - (k + 1) * q (j + 1) + (MZ + k) * A := by
    have h := twoStepSeq_succ_succ p (k + 1) (MZ + k) j
    change q (j + 2) = p (j + 2) + (k + 1) * q (j + 1) - (MZ + k) * q j at h
    rw [hj] at h
    linarith
  have hprod1 : (k + 1) * q (j + 1) ≤ (k + 1) * (A - 1) :=
    mul_le_mul_of_nonneg_left hq1_le (by omega)
  have hprod2 : 0 ≤ (MZ - 2) * (A - 1) := mul_nonneg (by omega) (by omega)
  nlinarith

private lemma early_rigidity_int_forcing {U : Set ℝ}
    (hsymU : IsSymmetricCoeffSet U) (hIntU : IsIntCoeffSet U)
    {M : ℝ} (hM_int : ∃ MZ : ℤ, (MZ : ℝ) = M) (hU_le : ∀ s ∈ U, |s| ≤ M)
    {k : ℤ} (hk1 : 1 < k) (hkM : (k : ℝ) ≤ M)
    {p : ℕ → ℝ} (hpU : ∀ j, p j ∈ U) (hp0 : p 0 ≠ 0)
    (hq_bdd : Bornology.IsBounded (Set.range (twoStepSeq p ((k : ℝ) + 1) (M + (k : ℝ))))) :
    (k : ℝ) ∈ U := by
  classical
  rcases hM_int with ⟨MZ, rfl⟩
  have hk_ge : 2 ≤ k := by omega
  have hMZ_le_k : k ≤ MZ := by exact_mod_cast hkM
  have hMZ_ge : 2 ≤ MZ := by omega
  have hpZ_ex : ∀ j, ∃ z : ℤ, (z : ℝ) = p j := fun j ↦ hIntU (p j) (hpU j)
  choose pZ hpZ using hpZ_ex
  have hp_eq : p = fun j ↦ ((Int.castRingHom ℝ) (pZ j)) := funext fun j ↦ (hpZ j).symm
  have hq_cast : ∀ j, twoStepSeq p ((k : ℝ) + 1) ((MZ : ℝ) + (k : ℝ)) j =
      ((twoStepSeq pZ (k + 1) (MZ + k) j : ℤ) : ℝ) := by
    intro j
    rw [hp_eq]
    have h1 : ((k : ℝ) + 1) = (Int.castRingHom ℝ) (k + 1) := by simp
    have h2 : ((MZ : ℝ) + (k : ℝ)) = (Int.castRingHom ℝ) (MZ + k) := by simp
    rw [h1, h2, twoStepSeq_map]
    rfl
  obtain ⟨B, hB⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hq_bdd
  let C : ℕ := Nat.ceil (max B 0)
  have hqZ_le_C : ∀ j, (twoStepSeq pZ (k + 1) (MZ + k) j).natAbs ≤ C := by
    intro j
    have hj_mem : twoStepSeq p ((k : ℝ) + 1) ((MZ : ℝ) + (k : ℝ)) j ∈ Metric.closedBall (0 : ℝ) B :=
      hB ⟨j, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, hq_cast j] at hj_mem
    have hle_max : |((twoStepSeq pZ (k + 1) (MZ + k) j : ℤ) : ℝ)| ≤ (C : ℝ) :=
      hj_mem.trans ((le_max_left B 0).trans (Nat.le_ceil (max B 0)))
    have hle_int : |twoStepSeq pZ (k + 1) (MZ + k) j| ≤ (C : ℤ) := by exact_mod_cast hle_max
    exact Int.ofNat_le.mp ((Int.natCast_natAbs _).symm ▸ hle_int)
  let Nset : Finset ℕ := (Finset.range (C + 1)).filter
    fun n ↦ ∃ j, (twoStepSeq pZ (k + 1) (MZ + k) j).natAbs = n
  have h0_mem : (twoStepSeq pZ (k + 1) (MZ + k) 0).natAbs ∈ Nset :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hqZ_le_C 0)), 0, rfl⟩
  let A_nat : ℕ := Nset.max' ⟨_, h0_mem⟩
  have hA_mem : A_nat ∈ Nset := Finset.max'_mem Nset ⟨_, h0_mem⟩
  obtain ⟨J, hJ⟩ := (Finset.mem_filter.mp hA_mem).2
  have hpZ0_ne : pZ 0 ≠ 0 := fun h0 ↦ hp0 (by rw [← hpZ 0, h0, Int.cast_zero])
  have hA_pos : 1 ≤ A_nat := by
    have h0_le : (twoStepSeq pZ (k + 1) (MZ + k) 0).natAbs ≤ A_nat :=
      Finset.le_max' Nset _ h0_mem
    have h0_pos : 1 ≤ (twoStepSeq pZ (k + 1) (MZ + k) 0).natAbs := by
      rw [twoStepSeq_zero]
      exact Int.natAbs_pos.mpr hpZ0_ne
    omega
  let A : ℤ := (A_nat : ℤ)
  have hA1 : 1 ≤ A := by omega
  have hqZ_abs : ∀ j, |twoStepSeq pZ (k + 1) (MZ + k) j| ≤ A := fun j ↦ by
    have hm : (twoStepSeq pZ (k + 1) (MZ + k) j).natAbs ∈ Nset :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hqZ_le_C j)), j, rfl⟩
    have hle := Finset.le_max' Nset _ hm
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hle
  have hJ_abs : |twoStepSeq pZ (k + 1) (MZ + k) J| = A := by
    rw [← Int.natCast_natAbs, hJ]
  let sgn₁ : ℤ := if 0 ≤ twoStepSeq pZ (k + 1) (MZ + k) J then 1 else -1
  let p₁ : ℕ → ℤ := fun j ↦ sgn₁ * pZ j
  let q₁ : ℕ → ℤ := twoStepSeq p₁ (k + 1) (MZ + k)
  have hp₁U : ∀ j, (p₁ j : ℝ) ∈ U := fun j ↦ by
    dsimp only [p₁, sgn₁]
    split_ifs
    · simpa [hpZ j] using hpU j
    · simpa [hpZ j] using neg_mem_of_isSymmetricCoeffSet hsymU (hpU j)
  have hp₁_le : ∀ j, |p₁ j| ≤ MZ := fun j ↦ by
    exact_mod_cast hU_le (p₁ j : ℝ) (hp₁U j)
  have hq₁_eq : ∀ j, q₁ j = sgn₁ * twoStepSeq pZ (k + 1) (MZ + k) j :=
    fun j ↦ twoStepSeq_const_mul sgn₁ pZ (k + 1) (MZ + k) j
  have hq₁_le : ∀ j, |q₁ j| ≤ A := fun j ↦ by
    rw [hq₁_eq j]
    dsimp only [sgn₁]
    split_ifs <;> simpa using hqZ_abs j
  have hq₁J : q₁ J = A := by
    rw [hq₁_eq J]
    dsimp only [sgn₁]
    split_ifs with hnonneg
    · linarith [abs_of_nonneg hnonneg, hJ_abs]
    · have hneg : twoStepSeq pZ (k + 1) (MZ + k) J < 0 := lt_of_not_ge hnonneg
      linarith [abs_of_neg hneg, hJ_abs]
  have hq₁_tail : ∀ d : ℕ, q₁ (J + d) = A := by
    intro d
    induction d with
    | zero => simpa using hq₁J
    | succ d ih =>
        rw [← Nat.add_assoc]
        exact int_twoStepSeq_step_eq_max hk_ge hMZ_ge hA1 hp₁_le hq₁_le ih
  have hp₁_J2 : p₁ (J + 2) = MZ * A := by
    have hrec := twoStepSeq_succ_succ p₁ (k + 1) (MZ + k) J
    change q₁ (J + 2) = p₁ (J + 2) + (k + 1) * q₁ (J + 1) - (MZ + k) * q₁ J at hrec
    rw [hq₁_tail 2, hq₁_tail 1, hq₁J] at hrec
    linarith
  have hA_eq_one : A = 1 := by
    have hle : MZ * A ≤ MZ := by
      rw [← hp₁_J2]
      exact (abs_le.mp (hp₁_le (J + 2))).2
    nlinarith
  have hq₁_one : ∀ j, |q₁ j| ≤ 1 := fun j ↦ hA_eq_one ▸ hq₁_le j
  have hp₁0_ne : p₁ 0 ≠ 0 := by
    dsimp only [p₁, sgn₁]
    split_ifs <;> simp [hpZ0_ne]
  have hp₁0_pm : p₁ 0 = 1 ∨ p₁ 0 = -1 := by
    have h0_le : |p₁ 0| ≤ 1 := by
      simpa only [q₁, twoStepSeq_zero] using hq₁_one 0
    rcases abs_le.mp h0_le with ⟨hlo, hhi⟩
    omega
  let sgn₂ : ℤ := if p₁ 0 = 1 then 1 else -1
  let p₂ : ℕ → ℤ := fun j ↦ sgn₂ * p₁ j
  let q₂ : ℕ → ℤ := twoStepSeq p₂ (k + 1) (MZ + k)
  have hp₂U : ∀ j, (p₂ j : ℝ) ∈ U := fun j ↦ by
    dsimp only [p₂, sgn₂]
    split_ifs
    · simpa using hp₁U j
    · simpa using neg_mem_of_isSymmetricCoeffSet hsymU (hp₁U j)
  have hp₂_le : ∀ j, |p₂ j| ≤ MZ := fun j ↦ by
    exact_mod_cast hU_le (p₂ j : ℝ) (hp₂U j)
  have hq₂_eq : ∀ j, q₂ j = sgn₂ * q₁ j :=
    fun j ↦ twoStepSeq_const_mul sgn₂ p₁ (k + 1) (MZ + k) j
  have hq₂_le : ∀ j, |q₂ j| ≤ 1 := fun j ↦ by
    rw [hq₂_eq j]
    dsimp only [sgn₂]
    split_ifs <;> simpa using hq₁_one j
  have hp₂0 : p₂ 0 = 1 := by
    dsimp only [p₂, sgn₂]
    rcases hp₁0_pm with h | h <;> simp [h]
  have hq₂0 : q₂ 0 = 1 := by simpa [q₂] using hp₂0
  have hq₂1 : q₂ 1 = 1 :=
    int_twoStepSeq_step_eq_max hk_ge hMZ_ge le_rfl hp₂_le hq₂_le hq₂0
  have hp₂1 : p₂ 1 = -k := by
    have hrec : q₂ 1 = p₂ 1 + (k + 1) * q₂ 0 := twoStepSeq_one p₂ (k + 1) (MZ + k)
    rw [hq₂1, hq₂0] at hrec
    linarith
  have hnegk : (-(k : ℝ)) ∈ U := by
    have h := hp₂U 1
    rw [hp₂1] at h
    simpa using h
  simpa using neg_mem_of_isSymmetricCoeffSet hsymU hnegk

/-- **Early quadratic root membership characterization.** For a symmetric normalized integer
coefficient set `S` and an integer `k` with `1 < k`, `k ≤ maxAbsCoeff S`, and
`k < 2 * Real.sqrt (maxAbsCoeff S) + 1`, the root `earlyQuadRoot (maxAbsCoeff S) k` lies in
`sigmaSet (Complex.ofReal '' S)` if and only if `(k : ℝ) ∈ S`. -/
theorem early_rigidity_mem_iff {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsymS : IsSymmetricCoeffSet S) (hIntS : IsIntCoeffSet S)
    {k : ℤ} (hk1 : 1 < k) (hkM : (k : ℝ) ≤ maxAbsCoeff S)
    (hk2 : (k : ℝ) < 2 * Real.sqrt (maxAbsCoeff S) + 1) :
    earlyQuadRoot (maxAbsCoeff S) k ∈ sigmaSet (Complex.ofReal '' S) ↔ (k : ℝ) ∈ S := by
  set M : ℝ := maxAbsCoeff S
  have hM1 : 1 ≤ M := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  set lam : ℂ := earlyQuadRoot M k
  have hlam_ball : lam ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (earlyQuadRoot_norm_lt_one hk1 hM1 hk2)
  have him : lam.im ≠ 0 := (earlyQuadRoot_im_pos hk1 hM1 hk2).ne'
  have hre : 2 * (lam⁻¹).re = (k : ℝ) + 1 := earlyQuadRoot_two_mul_inv_re hk1 hM1 hk2
  have hsq : ‖lam‖⁻¹ ^ 2 = M + (k : ℝ) := earlyQuadRoot_norm_inv_sq hk1 hM1 hk2
  rw [mem_sigmaSet_ofReal_iff_exists_isBounded_twoStepSeq hS.finite.isBounded hlam_ball him,
    hre, hsq]
  constructor
  · rintro ⟨p, hpS, hp0, hq_bdd⟩
    have hM_mem : M ∈ S := maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsymS
    have hM_int : ∃ MZ : ℤ, (MZ : ℝ) = M := hIntS M hM_mem
    have hS_le : ∀ s ∈ S, |s| ≤ M := fun s hs ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite hs
    exact early_rigidity_int_forcing hsymS hIntS hM_int hS_le hk1 hkM hpS hp0 hq_bdd
  · intro hkS
    have hnegk : -(k : ℝ) ∈ S := neg_mem_of_isSymmetricCoeffSet hsymS hkS
    have hM_mem : M ∈ S := maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsymS
    let p : ℕ → ℝ
      | 0 => 1
      | 1 => -(k : ℝ)
      | _ + 2 => M
    have hpS : ∀ j, p j ∈ S := fun j ↦ by
      rcases j with _ | _ | j
      · exact hS.one_mem
      · exact hnegk
      · exact hM_mem
    have hq1 : ∀ j, twoStepSeq p ((k : ℝ) + 1) (M + (k : ℝ)) j = 1 := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
          match j with
          | 0 => rfl
          | 1 => rw [twoStepSeq_one]; change -(k : ℝ) + ((k : ℝ) + 1) * 1 = 1; ring
          | m + 2 =>
              rw [twoStepSeq_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
              change M + ((k : ℝ) + 1) * 1 - (M + (k : ℝ)) * 1 = 1; ring
    have hq_bdd : Bornology.IsBounded
        (Set.range (twoStepSeq p ((k : ℝ) + 1) (M + (k : ℝ)))) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
      refine ⟨1, ?_⟩; rintro _ ⟨j, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, hq1 j]; norm_num
    exact ⟨p, hpS, one_ne_zero, hq_bdd⟩

/-- **Early coefficient rigidity.** If `S` and `T` are symmetric normalized integer coefficient
sets with `sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T)`, then every integer `k`
with `1 < k < 2 * Real.sqrt (sSup S) + 1` satisfies `(k : ℝ) ∈ S ↔ (k : ℝ) ∈ T`. -/
theorem early_rigidity {S T : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsymS : IsSymmetricCoeffSet S) (hIntS : IsIntCoeffSet S)
    (hT : IsNormalizedCoeffSet T) (hsymT : IsSymmetricCoeffSet T) (hIntT : IsIntCoeffSet T)
    (heq : sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T))
    {k : ℤ} (hk1 : 1 < k) (hk2 : (k : ℝ) < 2 * Real.sqrt (sSup S) + 1) :
    (k : ℝ) ∈ S ↔ (k : ℝ) ∈ T := by
  have hsS : sSup S = maxAbsCoeff S :=
    sSup_eq_maxAbsCoeff_of_isSymmetric_finite hS.finite hS.nonempty hsymS
  have hM_eq : maxAbsCoeff S = maxAbsCoeff T :=
    maxAbsCoeff_eq_of_sigmaSet_eq hS hsymS hT hsymT heq
  rw [hsS] at hk2
  by_cases hkM : (k : ℝ) ≤ maxAbsCoeff S
  · have hkM_T : (k : ℝ) ≤ maxAbsCoeff T := hM_eq ▸ hkM
    have hk2_T : (k : ℝ) < 2 * Real.sqrt (maxAbsCoeff T) + 1 := hM_eq ▸ hk2
    rw [← early_rigidity_mem_iff hS hsymS hIntS hk1 hkM hk2,
      ← early_rigidity_mem_iff hT hsymT hIntT hk1 hkM_T hk2_T, heq, hM_eq]
  · have hltS : maxAbsCoeff S < (k : ℝ) := lt_of_not_ge hkM
    have hltT : maxAbsCoeff T < (k : ℝ) := hM_eq ▸ hltS
    have hnotS : (k : ℝ) ∉ S := fun hkS ↦ by
      have hle : |(k : ℝ)| ≤ maxAbsCoeff S := by
        simpa only [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite hkS
      linarith [le_abs_self (k : ℝ)]
    have hnotT : (k : ℝ) ∉ T := fun hkT ↦ by
      have hle : |(k : ℝ)| ≤ maxAbsCoeff T := by
        simpa only [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hT.finite hkT
      linarith [le_abs_self (k : ℝ)]
    exact iff_of_false hnotS hnotT

end EarlyRigidity

section QuasiRigidity

/-- The auxiliary parameter `σ_k = (-M + √(M^2 + 4 k)) / 2` satisfying `(M + σ_k) * σ_k = k`,
used in `quasi_rigidity` and `isolated_gap_rigidity`. -/
@[expose] noncomputable def sigmaQuasiParam (M : ℝ) (k : ℤ) : ℝ :=
  (-M + Real.sqrt (M ^ 2 + 4 * (k : ℝ))) / 2

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».sigmaQuasiParam`. -/
theorem sigmaQuasiParam_def (M : ℝ) (k : ℤ) :
    sigmaQuasiParam M k = (-M + Real.sqrt (M ^ 2 + 4 * (k : ℝ))) / 2 :=
  rfl

private lemma sigmaQuasiParam_pos {M : ℝ} {k : ℤ} (hM : 0 ≤ M) (hk : 1 ≤ k) :
    0 < sigmaQuasiParam M k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < k)
  have hlt : M < Real.sqrt (M ^ 2 + 4 * (k : ℝ)) := by
    calc
      M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM).symm
      _ < Real.sqrt (M ^ 2 + 4 * (k : ℝ)) := Real.sqrt_lt_sqrt (sq_nonneg M) (by linarith)
  rw [sigmaQuasiParam_def]
  linarith

private lemma sigmaQuasiParam_lt_one {M : ℝ} {k : ℤ} (hM : 0 ≤ M) (hk : 0 ≤ k)
    (hkM : (k : ℝ) ≤ M) :
    sigmaQuasiParam M k < 1 := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlt : Real.sqrt (M ^ 2 + 4 * (k : ℝ)) < M + 2 := by
    calc
      Real.sqrt (M ^ 2 + 4 * (k : ℝ)) < Real.sqrt ((M + 2) ^ 2) :=
        Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
      _ = M + 2 := Real.sqrt_sq (by linarith)
  rw [sigmaQuasiParam_def]
  linarith

private lemma sigmaQuasiParam_mul_eq {M : ℝ} {k : ℤ} (hk : 0 ≤ k) :
    (M + sigmaQuasiParam M k) * sigmaQuasiParam M k = (k : ℝ) := by
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set s := Real.sqrt (M ^ 2 + 4 * (k : ℝ))
  have hsq : s ^ 2 = M ^ 2 + 4 * (k : ℝ) := Real.sq_sqrt (by nlinarith)
  rw [sigmaQuasiParam_def]
  change (M + (-M + s) / 2) * ((-M + s) / 2) = (k : ℝ)
  nlinarith [hsq]

private lemma sigmaQuasiParam_threshold_lt {M : ℝ} {k : ℤ}
    (hk3 : 3 ≤ k) (hkM : (k : ℝ) ≤ M - 2) :
    M / (M + sigmaQuasiParam M k - 1) < 5 / 4 := by
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hM5 : 5 ≤ M := by linarith
  have hsig_pos : 0 < sigmaQuasiParam M k := sigmaQuasiParam_pos (by linarith) (by omega)
  have hsig_lt : sigmaQuasiParam M k < 1 :=
    sigmaQuasiParam_lt_one (by linarith) (by omega) (by linarith)
  have hden_pos : 0 < M + sigmaQuasiParam M k - 1 := by linarith
  rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

private lemma isBounded_oneStepSeq_ofReal_of_abs_le_one (p : ℕ → ℝ) (z : ℝ)
    (h : ∀ j : ℕ, |oneStepSeq p z j| ≤ 1) :
    Bornology.IsBounded (Set.range (oneStepSeq (fun j ↦ (p j : ℂ)) (z : ℂ))) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  refine ⟨1, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hmap : oneStepSeq (fun m ↦ (p m : ℂ)) (z : ℂ) j = ((oneStepSeq p z j : ℝ) : ℂ) :=
    oneStepSeq_map Complex.ofRealHom p z j
  rw [mem_closedBall_zero_iff, hmap, Complex.norm_real, Real.norm_eq_abs]
  exact h j

/-- **Quasi-rigidity root membership criterion.** For a symmetric normalized integer coefficient
set `U` with `M = maxAbsCoeff U` and an integer `k` satisfying `3 ≤ k` and `k ≤ M - 2`,
`((M + sigmaQuasiParam M k)⁻¹ : ℂ)` belongs to `sigmaSet (Complex.ofReal '' U)` if and only if
at least one of `k - 1`, `k`, or `k + 1` belongs to `U`. -/
theorem inv_add_sigmaQuasiParam_mem_sigmaSet_iff {U : Set ℝ}
    (hU : IsNormalizedCoeffSet U) (hsymU : IsSymmetricCoeffSet U) (hIntU : IsIntCoeffSet U)
    {k : ℤ} (hk3 : 3 ≤ k) (hkM : (k : ℝ) ≤ maxAbsCoeff U - 2) :
    (((maxAbsCoeff U + sigmaQuasiParam (maxAbsCoeff U) k)⁻¹ : ℝ) : ℂ) ∈
        sigmaSet (Complex.ofReal '' U) ↔
      ((k - 1 : ℤ) : ℝ) ∈ U ∨ (k : ℝ) ∈ U ∨ ((k + 1 : ℤ) : ℝ) ∈ U := by
  set M : ℝ := maxAbsCoeff U
  set σ : ℝ := sigmaQuasiParam M k
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hM5 : 5 ≤ M := by linarith
  have hsig_pos : 0 < σ := sigmaQuasiParam_pos (by linarith) (by omega)
  have hsig_lt : σ < 1 := sigmaQuasiParam_lt_one (by linarith) (by omega) (by linarith)
  have hsig_eq : (M + σ) * σ = (k : ℝ) := sigmaQuasiParam_mul_eq (by omega)
  have hr_gt : 1 < M + σ := by linarith
  have hr_pos : 0 < M + σ := by linarith
  have hbdd_img : Bornology.IsBounded (Complex.ofReal '' U) :=
    (hU.finite.image Complex.ofReal).isBounded
  have hnorm_r : 1 < ‖((M + σ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact hr_gt
  have hinv_eq : (((M + σ)⁻¹ : ℝ) : ℂ) = 1 / ((M + σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, one_div]
  rw [hinv_eq, one_div_mem_sigmaSet_iff_exists_isBounded_oneStepSeq hbdd_img hnorm_r]
  have hM_mem : M ∈ U := maxAbsCoeff_mem_of_isSymmetric_finite hU.finite hU.nonempty hsymU
  have hnegM_mem : -M ∈ U := neg_mem_of_isSymmetricCoeffSet hsymU hM_mem
  constructor
  · rintro ⟨pC, hpC, hpC0, hqC_bdd⟩
    choose p hpU hp_eq using hpC
    have hpC_eq : pC = fun j ↦ (p j : ℂ) := funext fun j ↦ (hp_eq j).symm
    subst hpC_eq
    have hp0_ne : p 0 ≠ 0 := fun h0 ↦ hpC0 (by simp [h0])
    have hnorm_inv : ‖(1 / ((M + σ : ℝ) : ℂ))‖ < 1 := by
      rw [one_div, norm_inv]
      exact inv_lt_one_of_one_lt₀ hnorm_r
    have hroot : ∑' j, (p j : ℂ) * (1 / ((M + σ : ℝ) : ℂ)) ^ j = 0 :=
      (tsum_inv_eq_zero_iff_isBounded_oneStepSeq
        (hbdd_img.subset (Set.range_subset_iff.mpr fun j ↦ ⟨p j, hpU j, rfl⟩))
        hnorm_r).mpr hqC_bdd
    have hlam0 : (1 / ((M + σ : ℝ) : ℂ)) ≠ 0 :=
      one_div_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hthresh : ∀ j, |oneStepSeq p (M + σ) j| ≤ M / (M + σ - 1) := by
      intro j
      have h1 := norm_oneStepSeq_le_oneStepThreshold_of_tsum_eq_zero hbdd_img
        (fun m ↦ ⟨p m, hpU m, rfl⟩) hlam0 hnorm_inv hroot j
      have hmap : oneStepSeq (fun m ↦ (p m : ℂ)) ((1 / ((M + σ : ℝ) : ℂ))⁻¹) j =
          ((oneStepSeq p (M + σ) j : ℝ) : ℂ) := by
        rw [one_div, inv_inv]
        exact oneStepSeq_map Complex.ofRealHom p (M + σ) j
      rw [hmap, Complex.norm_real, Real.norm_eq_abs, oneStepThreshold_one_div,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le, maxAbsCoeff_image_ofReal] at h1
      exact h1
    have hE1 : M / (M + σ - 1) < 5 / 4 := sigmaQuasiParam_threshold_lt hk3 hkM
    have hp0_abs_lt : |p 0| < 2 := by
      have h0 := hthresh 0
      rw [oneStepSeq_zero] at h0
      linarith
    have hp0_pm : p 0 = 1 ∨ p 0 = -1 :=
      hU.eq_one_or_neg_one_of_abs_lt_two hIntU (hpU 0) hp0_ne hp0_abs_lt
    let sgn : ℝ := if p 0 = 1 then 1 else -1
    let p' : ℕ → ℝ := fun j ↦ sgn * p j
    have hp'U : ∀ j, p' j ∈ U := fun j ↦ by
      dsimp only [p', sgn]
      split_ifs
      · simpa using hpU j
      · simpa using neg_mem_of_isSymmetricCoeffSet hsymU (hpU j)
    have hp'0 : p' 0 = 1 := by
      dsimp only [p', sgn]
      rcases hp0_pm with h | h
      · simp [h]
      · simp [h]
        norm_num
    have hq'_le : ∀ j, |oneStepSeq p' (M + σ) j| ≤ M / (M + σ - 1) := fun j ↦ by
      rw [oneStepSeq_const_mul]
      dsimp only [p', sgn]
      split_ifs <;> simpa using hthresh j
    have hp'1_eq : p' 1 = -M := by
      by_contra hne
      have hp'1_abs : |p' 1| ≤ M := by
        simpa only [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hU.finite (hp'U 1)
      rcases hIntU (p' 1) (hp'U 1) with ⟨z1, hz1⟩
      rcases hIntU M hM_mem with ⟨MZ, hMZ⟩
      have hz1_le : z1 ≤ MZ := by
        have hreal : (z1 : ℝ) ≤ (MZ : ℝ) := by
          rw [hz1, hMZ]
          exact (abs_le.mp hp'1_abs).2
        exact_mod_cast hreal
      have hz1_ge : -MZ ≤ z1 := by
        have hreal : ((-MZ : ℤ) : ℝ) ≤ (z1 : ℝ) := by
          rw [Int.cast_neg, hz1, hMZ]
          exact (abs_le.mp hp'1_abs).1
        exact_mod_cast hreal
      have hz1_ne_neg : z1 ≠ -MZ := fun h0 ↦ hne (by rw [← hz1, h0, Int.cast_neg, hMZ])
      have hp'1_ge : -M + 1 ≤ p' 1 := by
        have hstep : (-MZ + 1 : ℤ) ≤ z1 := by omega
        have hcast : (((-MZ + 1 : ℤ) : ℝ)) ≤ (z1 : ℝ) := by exact_mod_cast hstep
        push_cast at hcast
        linarith
      have hq'1_ge : 1 + σ ≤ oneStepSeq p' (M + σ) 1 := by
        rw [oneStepSeq_succ, oneStepSeq_zero, hp'0]
        linarith
      have h1_le : |oneStepSeq p' (M + σ) 1| ≤ M / (M + σ - 1) := hq'_le 1
      have h1_lt : M / (M + σ - 1) < 1 + σ := by
        rw [div_lt_iff₀ (by linarith : 0 < M + σ - 1)]
        nlinarith [hsig_eq]
      linarith [le_abs_self (oneStepSeq p' (M + σ) 1)]
    have hq'2_eq : oneStepSeq p' (M + σ) 2 = p' 2 + (k : ℝ) := by
      rw [oneStepSeq_succ, oneStepSeq_succ, oneStepSeq_zero, hp'0, hp'1_eq]
      linarith [hsig_eq]
    have hp'2_add_abs : |p' 2 + (k : ℝ)| < 2 := by
      have h2 := hq'_le 2
      rw [hq'2_eq] at h2
      linarith
    rcases hIntU (p' 2) (hp'U 2) with ⟨z2, hz2⟩
    have hz2_range : z2 = -(k - 1) ∨ z2 = -k ∨ z2 = -(k + 1) := by
      have hreal : |(z2 : ℝ) + (k : ℝ)| < 2 := hz2.symm ▸ hp'2_add_abs
      have hint : |z2 + k| < (2 : ℤ) := by
        have hcast : |((z2 + k : ℤ) : ℝ)| < ((2 : ℤ) : ℝ) := by
          push_cast
          exact hreal
        exact_mod_cast hcast
      rcases abs_lt.mp hint with ⟨hlo, hhi⟩
      omega
    rcases hz2_range with h1 | h2 | h3
    · left
      have hmem := neg_mem_of_isSymmetricCoeffSet hsymU (hp'U 2)
      rw [← hz2, h1] at hmem
      simpa using hmem
    · right; left
      have hmem := neg_mem_of_isSymmetricCoeffSet hsymU (hp'U 2)
      rw [← hz2, h2] at hmem
      simpa using hmem
    · right; right
      have hmem := neg_mem_of_isSymmetricCoeffSet hsymU (hp'U 2)
      rw [← hz2, h3] at hmem
      simpa using hmem
  · rintro (hk_sub | hk_eq | hk_add)
    · have hneg : -((k - 1 : ℤ) : ℝ) ∈ U := neg_mem_of_isSymmetricCoeffSet hsymU hk_sub
      let p : ℕ → ℝ
        | 0 => 1
        | j + 1 => if j % 2 = 0 then -M else -((k - 1 : ℤ) : ℝ)
      have hpU : ∀ j, p j ∈ U := by
        intro j
        rcases j with _ | j
        · exact hU.one_mem
        · dsimp only [p]
          split_ifs
          · exact hnegM_mem
          · exact hneg
      have hq_even_odd : ∀ m : ℕ,
          oneStepSeq p (M + σ) (2 * m) = 1 ∧ oneStepSeq p (M + σ) (2 * m + 1) = σ := by
        intro m
        induction m with
        | zero =>
            refine ⟨rfl, ?_⟩
            rw [Nat.zero_add, oneStepSeq_succ, oneStepSeq_zero]
            change -M + (M + σ) * 1 = σ
            ring
        | succ m ih =>
            have h2m2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            have h2m3 : 2 * (m + 1) + 1 = (2 * (m + 1)) + 1 := by omega
            have hev : oneStepSeq p (M + σ) (2 * (m + 1)) = 1 := by
              rw [h2m2, oneStepSeq_succ, ih.2]
              have hp_val : p ((2 * m + 1) + 1) = -((k - 1 : ℤ) : ℝ) := by
                dsimp only [p]
                split_ifs with hmod
                · omega
                · rfl
              rw [hp_val]
              push_cast
              linarith [hsig_eq]
            refine ⟨hev, ?_⟩
            rw [h2m3, oneStepSeq_succ, hev]
            have hp_val : p (2 * (m + 1) + 1) = -M := by
              dsimp only [p]
              split_ifs with hmod
              · rfl
              · omega
            rw [hp_val]
            ring
      refine ⟨fun j ↦ (p j : ℂ), fun j ↦ ⟨p j, hpU j, rfl⟩, by simp [p],
        isBounded_oneStepSeq_ofReal_of_abs_le_one p (M + σ) fun j ↦ ?_⟩
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, (hq_even_odd m).1]
        norm_num
      · rw [(hq_even_odd m).2, abs_of_pos hsig_pos]
        exact hsig_lt.le
    · have hneg : -(k : ℝ) ∈ U := neg_mem_of_isSymmetricCoeffSet hsymU hk_eq
      let p : ℕ → ℝ := fun j ↦
        if j % 3 = 0 then 1 else if j % 3 = 1 then -M else -(k : ℝ)
      have hpU : ∀ j, p j ∈ U := fun j ↦ by
        dsimp only [p]
        split_ifs
        · exact hU.one_mem
        · exact hnegM_mem
        · exact hneg
      have hq_mod3 : ∀ m : ℕ,
          oneStepSeq p (M + σ) (3 * m) = 1 ∧
          oneStepSeq p (M + σ) (3 * m + 1) = σ ∧
          oneStepSeq p (M + σ) (3 * m + 2) = 0 := by
        intro m
        induction m with
        | zero =>
            have h0 : oneStepSeq p (M + σ) 0 = 1 := by simp [oneStepSeq_zero, p]
            have h1 : oneStepSeq p (M + σ) 1 = σ := by
              rw [oneStepSeq_succ, h0]
              have hp1 : p 1 = -M := by simp [p]
              rw [hp1]; ring
            have h2 : oneStepSeq p (M + σ) 2 = 0 := by
              rw [oneStepSeq_succ, h1]
              have hp2 : p 2 = -(k : ℝ) := by simp [p]
              rw [hp2]; linarith [hsig_eq]
            exact ⟨h0, h1, h2⟩
        | succ m ih =>
            have h30 : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
            have h32 : 3 * (m + 1) + 2 = (3 * (m + 1) + 1) + 1 := by omega
            have h0 : oneStepSeq p (M + σ) (3 * (m + 1)) = 1 := by
              rw [h30, oneStepSeq_succ, ih.2.2]
              have hp0 : p ((3 * m + 2) + 1) = 1 := by
                dsimp only [p]
                exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : ((3 * m + 2) + 1) % 3 = 0) h
              rw [hp0]; ring
            have h1 : oneStepSeq p (M + σ) (3 * (m + 1) + 1) = σ := by
              rw [oneStepSeq_succ, h0]
              have hp1 : p (3 * (m + 1) + 1) = -M := by
                dsimp only [p]
                rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
              rw [hp1]; ring
            have h2 : oneStepSeq p (M + σ) (3 * (m + 1) + 2) = 0 := by
              rw [h32, oneStepSeq_succ, h1]
              have hp2 : p ((3 * (m + 1) + 1) + 1) = -(k : ℝ) := by
                dsimp only [p]
                rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
              rw [hp2]; linarith [hsig_eq]
            exact ⟨h0, h1, h2⟩
      refine ⟨fun j ↦ (p j : ℂ), fun j ↦ ⟨p j, hpU j, rfl⟩, by simp [p],
        isBounded_oneStepSeq_ofReal_of_abs_le_one p (M + σ) fun j ↦ ?_⟩
      have hdiv := Nat.div_add_mod j 3
      have hmod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hmod with hm | hm | hm
      · have hj_eq : j = 3 * (j / 3) := by omega
        rw [hj_eq, (hq_mod3 (j / 3)).1]; norm_num
      · have hj_eq : j = 3 * (j / 3) + 1 := by omega
        rw [hj_eq, (hq_mod3 (j / 3)).2.1, abs_of_pos hsig_pos]; exact hsig_lt.le
      · have hj_eq : j = 3 * (j / 3) + 2 := by omega
        rw [hj_eq, (hq_mod3 (j / 3)).2.2]; norm_num
    · have hneg : -((k + 1 : ℤ) : ℝ) ∈ U := neg_mem_of_isSymmetricCoeffSet hsymU hk_add
      let p : ℕ → ℝ
        | 0 => 1
        | j + 1 =>
            if j % 4 = 0 then -M
            else if j % 4 = 1 then -((k + 1 : ℤ) : ℝ)
            else if j % 4 = 2 then M
            else ((k + 1 : ℤ) : ℝ)
      have hpU : ∀ j, p j ∈ U := by
        intro j
        rcases j with _ | j
        · exact hU.one_mem
        · dsimp only [p]
          split_ifs
          · exact hnegM_mem
          · exact hneg
          · exact hM_mem
          · exact hk_add
      have hq_mod4 : ∀ m : ℕ,
          oneStepSeq p (M + σ) (4 * m) = 1 ∧
          oneStepSeq p (M + σ) (4 * m + 1) = σ ∧
          oneStepSeq p (M + σ) (4 * m + 2) = -1 ∧
          oneStepSeq p (M + σ) (4 * m + 3) = -σ := by
        intro m
        induction m with
        | zero =>
            have h0 : oneStepSeq p (M + σ) 0 = 1 := rfl
            have h1 : oneStepSeq p (M + σ) 1 = σ := by
              rw [oneStepSeq_succ, h0]; change -M + (M + σ) * 1 = σ; ring
            have h2 : oneStepSeq p (M + σ) 2 = -1 := by
              rw [oneStepSeq_succ, h1]
              change -((k + 1 : ℤ) : ℝ) + (M + σ) * σ = -1
              push_cast; linarith [hsig_eq]
            have h3 : oneStepSeq p (M + σ) 3 = -σ := by
              rw [oneStepSeq_succ, h2]; change M + (M + σ) * (-1) = -σ; ring
            exact ⟨h0, h1, h2, h3⟩
        | succ m ih =>
            have h40 : 4 * (m + 1) = (4 * m + 3) + 1 := by omega
            have h42 : 4 * (m + 1) + 2 = (4 * (m + 1) + 1) + 1 := by omega
            have h43 : 4 * (m + 1) + 3 = (4 * (m + 1) + 2) + 1 := by omega
            have h0 : oneStepSeq p (M + σ) (4 * (m + 1)) = 1 := by
              rw [h40, oneStepSeq_succ, ih.2.2.2]
              have hp0 : p ((4 * m + 3) + 1) = ((k + 1 : ℤ) : ℝ) := by
                dsimp only [p]
                rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                  ite_eq_right_iff.mpr (by omega)]
              rw [hp0]; push_cast; linarith [hsig_eq]
            have h1 : oneStepSeq p (M + σ) (4 * (m + 1) + 1) = σ := by
              rw [oneStepSeq_succ, h0]
              have hp1 : p (4 * (m + 1) + 1) = -M := by
                dsimp only [p]
                exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (4 * (m + 1)) % 4 = 0) h
              rw [hp1]; ring
            have h2 : oneStepSeq p (M + σ) (4 * (m + 1) + 2) = -1 := by
              rw [h42, oneStepSeq_succ, h1]
              have hp2 : p ((4 * (m + 1) + 1) + 1) = -((k + 1 : ℤ) : ℝ) := by
                dsimp only [p]
                rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
              rw [hp2]; push_cast; linarith [hsig_eq]
            have h3 : oneStepSeq p (M + σ) (4 * (m + 1) + 3) = -σ := by
              rw [h43, oneStepSeq_succ, h2]
              have hp3 : p ((4 * (m + 1) + 2) + 1) = M := by
                dsimp only [p]
                rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                  ite_eq_left_iff.mpr (by omega)]
              rw [hp3]; ring
            exact ⟨h0, h1, h2, h3⟩
      refine ⟨fun j ↦ (p j : ℂ), fun j ↦ ⟨p j, hpU j, rfl⟩, by simp [p],
        isBounded_oneStepSeq_ofReal_of_abs_le_one p (M + σ) fun j ↦ ?_⟩
      have hdiv := Nat.div_add_mod j 4
      have hmod : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · have hj_eq : j = 4 * (j / 4) := by omega
        rw [hj_eq, (hq_mod4 (j / 4)).1]; norm_num
      · have hj_eq : j = 4 * (j / 4) + 1 := by omega
        rw [hj_eq, (hq_mod4 (j / 4)).2.1, abs_of_pos hsig_pos]; exact hsig_lt.le
      · have hj_eq : j = 4 * (j / 4) + 2 := by omega
        rw [hj_eq, (hq_mod4 (j / 4)).2.2.1]; norm_num
      · have hj_eq : j = 4 * (j / 4) + 3 := by omega
        rw [hj_eq, (hq_mod4 (j / 4)).2.2.2, abs_neg, abs_of_pos hsig_pos]; exact hsig_lt.le

private lemma quasi_rigidity_nonneg {S T : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsymS : IsSymmetricCoeffSet S) (hIntS : IsIntCoeffSet S)
    (hT : IsNormalizedCoeffSet T) (hsymT : IsSymmetricCoeffSet T) (hIntT : IsIntCoeffSet T)
    (heq : sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T))
    {k : ℤ} (hk0 : 0 ≤ k) (hk : (k : ℝ) ∈ S) :
    ((k - 1 : ℤ) : ℝ) ∈ T ∨ (k : ℝ) ∈ T ∨ ((k + 1 : ℤ) : ℝ) ∈ T := by
  set M : ℝ := maxAbsCoeff S
  have hM_eq : maxAbsCoeff S = maxAbsCoeff T :=
    maxAbsCoeff_eq_of_sigmaSet_eq hS hsymS hT hsymT heq
  have hMS_mem : M ∈ S := maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsymS
  have hMT_mem : M ∈ T := by
    rw [show M = maxAbsCoeff T from hM_eq]
    exact maxAbsCoeff_mem_of_isSymmetric_finite hT.finite hT.nonempty hsymT
  rcases hIntS M hMS_mem with ⟨MZ, hMZ⟩
  have hk_le_M : (k : ℝ) ≤ M := by
    have habs : |(k : ℝ)| ≤ M := by
      simpa only [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite hk
    exact (le_abs_self (k : ℝ)).trans habs
  have hk_le_MZ : k ≤ MZ := by
    have hreal : (k : ℝ) ≤ (MZ : ℝ) := hMZ ▸ hk_le_M
    exact_mod_cast hreal
  by_cases h0 : k = 0
  · right; right
    subst h0
    simpa using hT.one_mem
  · by_cases h1 : k = 1
    · right; left
      subst h1
      simpa using hT.one_mem
    · by_cases h2 : k = 2
      · left
        subst h2
        simpa using hT.one_mem
      · by_cases htop : k = MZ
        · right; left
          subst htop
          rw [hMZ]
          exact hMT_mem
        · by_cases hsub1 : k = MZ - 1
          · right; right
            subst hsub1
            have hcast : (((MZ - 1 + 1 : ℤ) : ℝ)) = M := by
              push_cast
              linarith [hMZ]
            rw [hcast]
            exact hMT_mem
          · have hk3 : 3 ≤ k := by omega
            have hk_le_sub2 : k ≤ MZ - 2 := by omega
            have hkM_S : (k : ℝ) ≤ maxAbsCoeff S - 2 := by
              have hcast : (k : ℝ) ≤ ((MZ - 2 : ℤ) : ℝ) := by exact_mod_cast hk_le_sub2
              push_cast at hcast
              change (k : ℝ) ≤ M - 2
              linarith [hMZ]
            have hkM_T : (k : ℝ) ≤ maxAbsCoeff T - 2 := hM_eq ▸ hkM_S
            rw [← inv_add_sigmaQuasiParam_mem_sigmaSet_iff hT hsymT hIntT hk3 hkM_T,
              ← hM_eq, ← heq,
              inv_add_sigmaQuasiParam_mem_sigmaSet_iff hS hsymS hIntS hk3 hkM_S]
            exact Or.inr (Or.inl hk)

/-- **Quasi-rigidity within unit integer distance.** If `S` and `T` are symmetric normalized
integer coefficient sets with `sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T)` and
`(k : ℝ) ∈ S`, then at least one of `k - 1`, `k`, or `k + 1` belongs to `T`. -/
theorem quasi_rigidity {S T : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsymS : IsSymmetricCoeffSet S) (hIntS : IsIntCoeffSet S)
    (hT : IsNormalizedCoeffSet T) (hsymT : IsSymmetricCoeffSet T) (hIntT : IsIntCoeffSet T)
    (heq : sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T))
    {k : ℤ} (hk : (k : ℝ) ∈ S) :
    ((k - 1 : ℤ) : ℝ) ∈ T ∨ (k : ℝ) ∈ T ∨ ((k + 1 : ℤ) : ℝ) ∈ T := by
  rcases le_or_gt 0 k with hk0 | hk_neg
  · exact quasi_rigidity_nonneg hS hsymS hIntS hT hsymT hIntT heq hk0 hk
  · have hnk_nonneg : 0 ≤ -k := by omega
    have hnk_mem : ((-k : ℤ) : ℝ) ∈ S := by
      push_cast; exact neg_mem_of_isSymmetricCoeffSet hsymS hk
    rcases quasi_rigidity_nonneg hS hsymS hIntS hT hsymT hIntT heq hnk_nonneg hnk_mem with
      h1 | h2 | h3
    · right; right
      have hmem := neg_mem_of_isSymmetricCoeffSet hsymT h1
      rwa [show -(((-k - 1 : ℤ) : ℝ)) = ((k + 1 : ℤ) : ℝ) by push_cast; ring] at hmem
    · right; left
      have hmem := neg_mem_of_isSymmetricCoeffSet hsymT h2
      rwa [show -(((-k : ℤ) : ℝ)) = (k : ℝ) by push_cast; ring] at hmem
    · left
      have hmem := neg_mem_of_isSymmetricCoeffSet hsymT h3
      rwa [show -(((-k + 1 : ℤ) : ℝ)) = ((k - 1 : ℤ) : ℝ) by push_cast; ring] at hmem

/-- **Counterexample showing quasi-rigidity requires symmetry:** `S = {-5, -1, 1}` and
`T = {-1, 1, 5}` are both normalized integer coefficient sets with identical `sigmaSet`,
yet `(-5 : ℝ) ∈ S` while none of `-6`, `-5`, or `-4` belongs to `T`. -/
theorem counterexample_thm63_asymmetric :
    let S : Set ℝ := {-5, -1, 1}
    let T : Set ℝ := {-1, 1, 5}
    IsNormalizedCoeffSet S ∧ IsNormalizedCoeffSet T ∧
      sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T) ∧
      ((-5 : ℤ) : ℝ) ∈ S ∧
      (((-5 - 1 : ℤ) : ℝ) ∉ T ∧ ((-5 : ℤ) : ℝ) ∉ T ∧ ((-5 + 1 : ℤ) : ℝ) ∉ T) := by
  let S : Set ℝ := {-5, -1, 1}
  let T : Set ℝ := {-1, 1, 5}
  have hS : IsNormalizedCoeffSet S := by
    refine ⟨((Set.finite_singleton (1 : ℝ)).insert (-1)).insert (-5), ⟨1, by simp [S]⟩,
      by simp [S], fun s hs hs0 ↦ ?_⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num
  have hT : IsNormalizedCoeffSet T := by
    refine ⟨((Set.finite_singleton (5 : ℝ)).insert 1).insert (-1), ⟨1, by simp [T]⟩,
      by simp [T], fun s hs hs0 ↦ ?_⟩
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;> norm_num
  have hST : ((-1 : ℝ) * ·) '' S = T := by
    refine neg_image_eq_of_triple ?_
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    norm_num
    tauto
  have hsig : sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T) := by
    rw [← hST]
    exact (sigmaSet_image_ofReal_image_mul_eq S (by norm_num : (-1 : ℝ) ≠ 0)).symm
  refine ⟨hS, hT, hsig, by simp, ?_, ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; norm_num

private lemma isolated_gap_forbid_triple {S T : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsymS : IsSymmetricCoeffSet S) (hIntS : IsIntCoeffSet S)
    (hT : IsNormalizedCoeffSet T) (hsymT : IsSymmetricCoeffSet T) (hIntT : IsIntCoeffSet T)
    (heq : sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T))
    {a b c : ℤ} (hk3 : 3 ≤ c) (hcM : (c : ℝ) ≤ maxAbsCoeff T - 2)
    (hno : ∀ k : ℤ, a < k → k < b → (k : ℝ) ∉ S)
    (ha1 : a < c - 1) (hb1 : c + 1 < b)
    (hcT : ((c - 1 : ℤ) : ℝ) ∈ T ∨ (c : ℝ) ∈ T ∨ ((c + 1 : ℤ) : ℝ) ∈ T) :
    False := by
  have hM_eq := maxAbsCoeff_eq_of_sigmaSet_eq hS hsymS hT hsymT heq
  have hmem : (((maxAbsCoeff S + sigmaQuasiParam (maxAbsCoeff S) c)⁻¹ : ℝ) : ℂ) ∈
      sigmaSet (Complex.ofReal '' S) := by
    rw [hM_eq, heq, inv_add_sigmaQuasiParam_mem_sigmaSet_iff hT hsymT hIntT hk3 hcM]
    exact hcT
  rw [inv_add_sigmaQuasiParam_mem_sigmaSet_iff hS hsymS hIntS hk3 (hM_eq ▸ hcM)] at hmem
  rcases hmem with h1 | h2 | h3
  · exact hno (c - 1) ha1 (by omega) h1
  · exact hno c (by omega) (by omega) h2
  · exact hno (c + 1) (by omega) hb1 h3

private lemma isolated_gap_rigidity_of_one_le {S T : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsymS : IsSymmetricCoeffSet S) (hIntS : IsIntCoeffSet S)
    (hT : IsNormalizedCoeffSet T) (hsymT : IsSymmetricCoeffSet T) (hIntT : IsIntCoeffSet T)
    (heq : sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T))
    {a b : ℤ} (ha1 : 1 ≤ a) (ha : (a : ℝ) ∈ S) (hb : (b : ℝ) ∈ S) (hab : a + 3 < b)
    (hno : ∀ k : ℤ, a < k → k < b → (k : ℝ) ∉ S) :
    (a : ℝ) ∈ T ∧ (b : ℝ) ∈ T ∧ ∀ k : ℤ, a < k → k < b → (k : ℝ) ∉ T := by
  set M : ℝ := maxAbsCoeff S
  have hM_eq : maxAbsCoeff S = maxAbsCoeff T :=
    maxAbsCoeff_eq_of_sigmaSet_eq hS hsymS hT hsymT heq
  have hMS_mem : M ∈ S := maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsymS
  have hMT_mem : M ∈ T := by
    rw [show M = maxAbsCoeff T from hM_eq]
    exact maxAbsCoeff_mem_of_isSymmetric_finite hT.finite hT.nonempty hsymT
  rcases hIntS M hMS_mem with ⟨MZ, hMZ⟩
  have hb_le_MZ : b ≤ MZ := by
    have habs : |(b : ℝ)| ≤ M := by
      simpa only [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite hb
    have hreal : (b : ℝ) ≤ (MZ : ℝ) := hMZ ▸ ((le_abs_self (b : ℝ)).trans habs)
    exact_mod_cast hreal
  have hMZ_ge5 : 5 ≤ MZ := by omega
  have hbound_T : ∀ z : ℤ, z ≤ MZ - 2 → (z : ℝ) ≤ maxAbsCoeff T - 2 := by
    intro z hz
    have hcast : (z : ℝ) ≤ ((MZ - 2 : ℤ) : ℝ) := by exact_mod_cast hz
    push_cast at hcast
    rw [← hM_eq]
    change (z : ℝ) ≤ M - 2
    linarith [hMZ]
  have haT : (a : ℝ) ∈ T := by
    by_cases ha_eq1 : a = 1
    · subst ha_eq1
      simpa using hT.one_mem
    · have ha_sub : (((a + 1) - 1 : ℤ) : ℝ) ∈ S := by
        have : ((a + 1) - 1 : ℤ) = a := by omega
        rwa [this]
      have hmem1 : (((maxAbsCoeff T + sigmaQuasiParam (maxAbsCoeff T) (a + 1))⁻¹ : ℝ) : ℂ) ∈
          sigmaSet (Complex.ofReal '' T) := by
        rw [← hM_eq, ← heq, inv_add_sigmaQuasiParam_mem_sigmaSet_iff hS hsymS hIntS
          (by omega) (hM_eq ▸ hbound_T (a + 1) (by omega))]
        exact Or.inl ha_sub
      rw [inv_add_sigmaQuasiParam_mem_sigmaSet_iff hT hsymT hIntT
        (by omega) (hbound_T (a + 1) (by omega))] at hmem1
      have ha1_eq : (((a + 1) - 1 : ℤ) : ℝ) = (a : ℝ) := by congr 1; omega
      rw [ha1_eq] at hmem1
      rcases hmem1 with h | h1 | h2
      · exact h
      · exfalso
        have h1' : (((a + 2) - 1 : ℤ) : ℝ) ∈ T := by
          have heq' : ((a + 2) - 1 : ℤ) = a + 1 := by omega
          rwa [heq']
        exact isolated_gap_forbid_triple hS hsymS hIntS hT hsymT hIntT heq
          (c := a + 2) (by omega) (hbound_T (a + 2) (by omega)) hno (by omega) (by omega)
          (Or.inl h1')
      · exfalso
        have h2' : ((a + 2 : ℤ) : ℝ) ∈ T := by
          have heq' : (a + 1 + 1 : ℤ) = a + 2 := by omega
          rwa [heq'] at h2
        exact isolated_gap_forbid_triple hS hsymS hIntS hT hsymT hIntT heq
          (c := a + 2) (by omega) (hbound_T (a + 2) (by omega)) hno (by omega) (by omega)
          (Or.inr (Or.inl h2'))
  have hbT : (b : ℝ) ∈ T := by
    by_cases hb_top : b = MZ
    · subst hb_top
      rw [hMZ]
      exact hMT_mem
    · have hb_add : (((b - 1) + 1 : ℤ) : ℝ) ∈ S := by
        have : ((b - 1) + 1 : ℤ) = b := by omega
        rwa [this]
      have hmem1 : (((maxAbsCoeff T + sigmaQuasiParam (maxAbsCoeff T) (b - 1))⁻¹ : ℝ) : ℂ) ∈
          sigmaSet (Complex.ofReal '' T) := by
        rw [← hM_eq, ← heq, inv_add_sigmaQuasiParam_mem_sigmaSet_iff hS hsymS hIntS
          (by omega) (hM_eq ▸ hbound_T (b - 1) (by omega))]
        exact Or.inr (Or.inr hb_add)
      rw [inv_add_sigmaQuasiParam_mem_sigmaSet_iff hT hsymT hIntT
        (by omega) (hbound_T (b - 1) (by omega))] at hmem1
      have hb1_eq : (((b - 1) + 1 : ℤ) : ℝ) = (b : ℝ) := by congr 1; omega
      rw [hb1_eq] at hmem1
      rcases hmem1 with h1 | h2 | h
      · exfalso
        have h1' : ((b - 2 : ℤ) : ℝ) ∈ T := by
          have heq' : ((b - 1) - 1 : ℤ) = b - 2 := by omega
          rwa [heq'] at h1
        exact isolated_gap_forbid_triple hS hsymS hIntS hT hsymT hIntT heq
          (c := b - 2) (by omega) (hbound_T (b - 2) (by omega)) hno (by omega) (by omega)
          (Or.inr (Or.inl h1'))
      · exfalso
        have h2' : (((b - 2) + 1 : ℤ) : ℝ) ∈ T := by
          have heq' : b - 1 = (b - 2) + 1 := by omega
          rwa [heq'] at h2
        exact isolated_gap_forbid_triple hS hsymS hIntS hT hsymT hIntT heq
          (c := b - 2) (by omega) (hbound_T (b - 2) (by omega)) hno (by omega) (by omega)
          (Or.inr (Or.inr h2'))
      · exact h
  refine ⟨haT, hbT, fun k hak hkb hkT ↦ ?_⟩
  by_cases hka1 : k = a + 1
  · subst hka1
    have hkT' : (((a + 2) - 1 : ℤ) : ℝ) ∈ T := by
      have heq' : ((a + 2) - 1 : ℤ) = a + 1 := by omega
      rwa [heq']
    exact isolated_gap_forbid_triple hS hsymS hIntS hT hsymT hIntT heq
      (c := a + 2) (by omega) (hbound_T (a + 2) (by omega)) hno (by omega) (by omega)
      (Or.inl hkT')
  · by_cases hkb1 : k = b - 1
    · subst hkb1
      have hkT' : (((b - 2) + 1 : ℤ) : ℝ) ∈ T := by
        have heq' : ((b - 2) + 1 : ℤ) = b - 1 := by omega
        rwa [heq']
      exact isolated_gap_forbid_triple hS hsymS hIntS hT hsymT hIntT heq
        (c := b - 2) (by omega) (hbound_T (b - 2) (by omega)) hno (by omega) (by omega)
        (Or.inr (Or.inr hkT'))
    · rcases quasi_rigidity hT hsymT hIntT hS hsymS hIntS heq.symm hkT with h1 | h2 | h3
      · exact hno (k - 1) (by omega) (by omega) h1
      · exact hno k hak hkb h2
      · exact hno (k + 1) (by omega) (by omega) h3

/-- **Isolated gap rigidity.** If `S` and `T` are symmetric normalized integer coefficient sets
with `sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T)`, `(a : ℝ) ∈ S`,
`(b : ℝ) ∈ S`, `a + 3 < b`, and `S` contains no integer strictly between `a` and `b`, then
`(a : ℝ) ∈ T`, `(b : ℝ) ∈ T`, and `T` contains no integer strictly between `a` and `b`. -/
theorem isolated_gap_rigidity {S T : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsymS : IsSymmetricCoeffSet S) (hIntS : IsIntCoeffSet S)
    (hT : IsNormalizedCoeffSet T) (hsymT : IsSymmetricCoeffSet T) (hIntT : IsIntCoeffSet T)
    (heq : sigmaSet (Complex.ofReal '' S) = sigmaSet (Complex.ofReal '' T))
    {a b : ℤ} (ha : (a : ℝ) ∈ S) (hb : (b : ℝ) ∈ S) (hab : a + 3 < b)
    (hno : ∀ k : ℤ, a < k → k < b → (k : ℝ) ∉ S) :
    (a : ℝ) ∈ T ∧ (b : ℝ) ∈ T ∧ ∀ k : ℤ, a < k → k < b → (k : ℝ) ∉ T := by
  rcases le_or_gt 1 a with ha1 | ha0
  · exact isolated_gap_rigidity_of_one_le hS hsymS hIntS hT hsymT hIntT heq ha1 ha hb hab hno
  · have h1_not_between : ¬ (a < 1 ∧ 1 < b) := fun h ↦
      hno 1 h.1 h.2 (by simpa using hS.one_mem)
    have hm1_not_between : ¬ (a < -1 ∧ -1 < b) := fun h ↦
      hno (-1) h.1 h.2 (by simpa using hS.neg_one_mem hsymS)
    have hb_le_m1 : b ≤ -1 := by omega
    have hnb1 : 1 ≤ -b := by omega
    have hnb_mem : ((-b : ℤ) : ℝ) ∈ S := by push_cast; exact neg_mem_of_isSymmetricCoeffSet hsymS hb
    have hna_mem : ((-a : ℤ) : ℝ) ∈ S := by push_cast; exact neg_mem_of_isSymmetricCoeffSet hsymS ha
    have hno_neg : ∀ k : ℤ, -b < k → k < -a → (k : ℝ) ∉ S := fun k h1 h2 hkS ↦
      hno (-k) (by omega) (by omega) (by push_cast; exact neg_mem_of_isSymmetricCoeffSet hsymS hkS)
    obtain ⟨hnbT, hnaT, hnoT_neg⟩ := isolated_gap_rigidity_of_one_le
      hS hsymS hIntS hT hsymT hIntT heq hnb1 hnb_mem hna_mem (by omega) hno_neg
    refine ⟨?_, ?_, fun k h1 h2 hkT ↦ ?_⟩
    · have hmem := neg_mem_of_isSymmetricCoeffSet hsymT hnaT; push_cast at hmem; simpa using hmem
    · have hmem := neg_mem_of_isSymmetricCoeffSet hsymT hnbT; push_cast at hmem; simpa using hmem
    · exact hnoT_neg (-k) (by omega) (by omega)
        (by push_cast; exact neg_mem_of_isSymmetricCoeffSet hsymT hkT)

end QuasiRigidity

section Spikes

/-- The `k`-th spike component of `sigmaSet (Complex.ofReal '' S)`, defined as the connected
component of `earlyQuadRoot (maxAbsCoeff S) k` in
`sigmaSet (Complex.ofReal '' S) \ sigmaSet (Complex.ofReal '' (S \ {-(k : ℝ), (k : ℝ)}))`. -/
@[expose] noncomputable def nthSpike (S : Set ℝ) (k : ℤ) : Set ℂ :=
  connectedComponentIn
    (sigmaSet (Complex.ofReal '' S) \
      sigmaSet (Complex.ofReal '' (S \ {-(k : ℝ), (k : ℝ)})))
    (earlyQuadRoot (maxAbsCoeff S) k)

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».nthSpike`. -/
theorem nthSpike_def (S : Set ℝ) (k : ℤ) :
    nthSpike S k =
      connectedComponentIn
        (sigmaSet (Complex.ofReal '' S) \
          sigmaSet (Complex.ofReal '' (S \ {-(k : ℝ), (k : ℝ)})))
        (earlyQuadRoot (maxAbsCoeff S) k) :=
  rfl

/-- `nthSpike S k` is contained in
`sigmaSet (Complex.ofReal '' S) \ sigmaSet (Complex.ofReal '' (S \ {-(k : ℝ), (k : ℝ)}))`. -/
theorem nthSpike_subset (S : Set ℝ) (k : ℤ) :
    nthSpike S k ⊆
      sigmaSet (Complex.ofReal '' S) \
        sigmaSet (Complex.ofReal '' (S \ {-(k : ℝ), (k : ℝ)})) :=
  connectedComponentIn_subset _ _

/-- For a symmetric normalized integer coefficient set `S` containing `(k : ℝ)` with
`1 < k`, `(k : ℝ) ≤ maxAbsCoeff S`, and `(k : ℝ) < 2 * Real.sqrt (maxAbsCoeff S) + 1`,
`earlyQuadRoot (maxAbsCoeff S) k` belongs to `nthSpike S k`. -/
theorem earlyQuadRoot_mem_nthSpike {S : Set ℝ}
    (hS : IsNormalizedCoeffSet S) (hsymS : IsSymmetricCoeffSet S) (hIntS : IsIntCoeffSet S)
    {k : ℤ} (hk1 : 1 < k) (hkM : (k : ℝ) ≤ maxAbsCoeff S)
    (hk2 : (k : ℝ) < 2 * Real.sqrt (maxAbsCoeff S) + 1) (hkS : (k : ℝ) ∈ S) :
    earlyQuadRoot (maxAbsCoeff S) k ∈ nthSpike S k := by
  rw [nthSpike_def]
  apply mem_connectedComponentIn
  refine ⟨(early_rigidity_mem_iff hS hsymS hIntS hk1 hkM hk2).mpr hkS, ?_⟩
  set M : ℝ := maxAbsCoeff S
  set S' : Set ℝ := S \ {-(k : ℝ), (k : ℝ)}
  have hM1 : 1 ≤ M := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  set lam : ℂ := earlyQuadRoot M k
  have hlam_ball : lam ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (earlyQuadRoot_norm_lt_one hk1 hM1 hk2)
  have him : lam.im ≠ 0 := (earlyQuadRoot_im_pos hk1 hM1 hk2).ne'
  have hre : 2 * (lam⁻¹).re = (k : ℝ) + 1 := earlyQuadRoot_two_mul_inv_re hk1 hM1 hk2
  have hsq : ‖lam‖⁻¹ ^ 2 = M + (k : ℝ) := earlyQuadRoot_norm_inv_sq hk1 hM1 hk2
  intro hmem'
  rw [mem_sigmaSet_ofReal_iff_exists_isBounded_twoStepSeq
    ((hS.finite.subset Set.sdiff_subset).isBounded) hlam_ball him, hre, hsq] at hmem'
  rcases hmem' with ⟨p, hpS', hp0, hq_bdd⟩
  have hsymS' : IsSymmetricCoeffSet S' := by
    rw [isSymmetricCoeffSet_iff]; intro x
    simp only [S', Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxS, hxne⟩; refine ⟨neg_mem_of_isSymmetricCoeffSet hsymS hxS, ?_⟩
      rintro (h1 | h2) <;> [exact hxne (Or.inr (by linarith)); exact hxne (Or.inl (by linarith))]
    · rintro ⟨hnxS, hnxne⟩; refine ⟨by simpa using neg_mem_of_isSymmetricCoeffSet hsymS hnxS, ?_⟩
      rintro (h1 | h2) <;> [exact hnxne (Or.inr (by linarith)); exact hnxne (Or.inl (by linarith))]
  have hIntS' : IsIntCoeffSet S' := fun s hs ↦ hIntS s hs.1
  have hM_mem : M ∈ S := maxAbsCoeff_mem_of_isSymmetric_finite hS.finite hS.nonempty hsymS
  have hM_int : ∃ MZ : ℤ, (MZ : ℝ) = M := hIntS M hM_mem
  have hS'_le : ∀ s ∈ S', |s| ≤ M := fun s hs ↦ by
    simpa only [Real.norm_eq_abs] using norm_le_maxAbsCoeff_of_finite hS.finite hs.1
  have hkS' : (k : ℝ) ∈ S' :=
    early_rigidity_int_forcing hsymS' hIntS' hM_int hS'_le hk1 hkM hpS' hp0 hq_bdd
  exact hkS'.2 (Or.inr rfl)

/-- Coordinate bounding box for the `k`-th spike:
`lam ∈ Metric.ball (0 : ℂ) 1` with `Real.sqrt M ≤ ‖lam‖⁻¹ ≤ Real.sqrt M + 1` and
`(-k - E₂(S, lam)) / (2 * ‖lam‖⁻¹) ≤ (lam⁻¹).re / ‖lam‖⁻¹ ≤ (-k + E₂(S, lam)) / (2 * ‖lam‖⁻¹)`. -/
@[expose] noncomputable def nthSpikeBox (S : Set ℝ) (k : ℤ) : Set ℂ :=
  {lam ∈ Metric.ball (0 : ℂ) 1 |
    Real.sqrt (maxAbsCoeff S) ≤ ‖lam‖⁻¹ ∧
    ‖lam‖⁻¹ ≤ Real.sqrt (maxAbsCoeff S) + 1 ∧
    (-(k : ℝ) - twoStepThreshold S lam) / (2 * ‖lam‖⁻¹) ≤ (lam⁻¹).re / ‖lam‖⁻¹ ∧
    (lam⁻¹).re / ‖lam‖⁻¹ ≤ (-(k : ℝ) + twoStepThreshold S lam) / (2 * ‖lam‖⁻¹)}

/-- Definitional unfolding of `Papers.«arxiv-2505.18317».nthSpikeBox`. -/
theorem nthSpikeBox_def (S : Set ℝ) (k : ℤ) :
    nthSpikeBox S k =
      {lam ∈ Metric.ball (0 : ℂ) 1 |
        Real.sqrt (maxAbsCoeff S) ≤ ‖lam‖⁻¹ ∧
        ‖lam‖⁻¹ ≤ Real.sqrt (maxAbsCoeff S) + 1 ∧
        (-(k : ℝ) - twoStepThreshold S lam) / (2 * ‖lam‖⁻¹) ≤ (lam⁻¹).re / ‖lam‖⁻¹ ∧
        (lam⁻¹).re / ‖lam‖⁻¹ ≤ (-(k : ℝ) + twoStepThreshold S lam) / (2 * ‖lam‖⁻¹)} :=
  rfl

/-- Membership characterization for `nthSpikeBox`. -/
@[simp]
theorem mem_nthSpikeBox {S : Set ℝ} {k : ℤ} {lam : ℂ} :
    lam ∈ nthSpikeBox S k ↔
      lam ∈ Metric.ball (0 : ℂ) 1 ∧
      Real.sqrt (maxAbsCoeff S) ≤ ‖lam‖⁻¹ ∧
      ‖lam‖⁻¹ ≤ Real.sqrt (maxAbsCoeff S) + 1 ∧
      (-(k : ℝ) - twoStepThreshold S lam) / (2 * ‖lam‖⁻¹) ≤ (lam⁻¹).re / ‖lam‖⁻¹ ∧
      (lam⁻¹).re / ‖lam‖⁻¹ ≤ (-(k : ℝ) + twoStepThreshold S lam) / (2 * ‖lam‖⁻¹) :=
  Iff.rfl

private lemma polar_inv_re_eq (r θ : ℝ) :
    (((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹).re = r * Real.cos θ := by
  have hinv : ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      (r : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_inv, one_div, inv_inv, ← Complex.exp_neg]; congr 2; push_cast; ring
  rw [hinv, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma polar_norm_inv_eq {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖(1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹ = r := by
  rw [norm_mul, one_div, norm_inv, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    inv_inv, Real.norm_of_nonneg hr.le]

/-- **Polar angle bound for unit-leading roots.** If `S : Set ℝ` is bounded, `p : ℕ → ℝ` takes
values in `S` with `p 0 = 1`, `1 < r`, `Real.sin θ ≠ 0`, and `lam = (1 / r) * exp (i * θ)` is a
root of `∑' j, (p j : ℂ) * z ^ j = 0`, then `cos θ` lies in
`[(-p 1 - E₂) / (2 r), (-p 1 + E₂) / (2 r)]` where `E₂ = maxAbsCoeff S / (r - 1) ^ 2`. -/
theorem cos_angle_bounds_of_tsum_unit_eq_zero {S : Set ℝ} (hS : Bornology.IsBounded S)
    {p : ℕ → ℝ} (hpS : ∀ j, p j ∈ S) (hp0 : p 0 = 1) {r θ : ℝ} (hr : 1 < r)
    (hsin : Real.sin θ ≠ 0)
    (hroot : ∑' j : ℕ, (p j : ℂ) * ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j = 0) :
    (-p 1 - maxAbsCoeff S / (r - 1) ^ 2) / (2 * r) ≤ Real.cos θ ∧
      Real.cos θ ≤ (-p 1 + maxAbsCoeff S / (r - 1) ^ 2) / (2 * r) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  let lam : ℂ := (1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm_inv : ‖lam‖⁻¹ = r := polar_norm_inv_eq hr_pos θ
  have hnorm_lt : ‖lam‖ < 1 := by
    rw [show ‖lam‖ = r⁻¹ by rw [← inv_inv ‖lam‖, hnorm_inv]]
    exact inv_lt_one_of_one_lt₀ hr
  have him : lam.im ≠ 0 := by
    dsimp only [lam]
    rw [Complex.mul_im, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    exact mul_ne_zero (inv_ne_zero hr_pos.ne') hsin
  have hq1_le := abs_twoStepSeq_le_twoStepThreshold_of_tsum_eq_zero hS hpS
    (mem_ball_zero_iff.mpr hnorm_lt) him hroot 1
  rw [twoStepSeq_one, hp0, mul_one, polar_inv_re_eq, twoStepThreshold_def, hnorm_inv] at hq1_le
  rcases abs_le.mp hq1_le with ⟨hlo, hhi⟩
  have h2r_pos : 0 < 2 * r := by linarith
  refine ⟨(div_le_iff₀ h2r_pos).mpr ?_, (le_div_iff₀ h2r_pos).mpr ?_⟩ <;> linarith

/-- **Linear-coefficient bound for unit-leading roots.** Under the hypotheses of
`cos_angle_bounds_of_tsum_unit_eq_zero`, `p 1` satisfies
`-2 * r * Real.cos θ - E₂ ≤ p 1 ≤ -2 * r * Real.cos θ + E₂` where
`E₂ = maxAbsCoeff S / (r - 1) ^ 2`. -/
theorem coeff_one_bounds_of_tsum_unit_eq_zero {S : Set ℝ} (hS : Bornology.IsBounded S)
    {p : ℕ → ℝ} (hpS : ∀ j, p j ∈ S) (hp0 : p 0 = 1) {r θ : ℝ} (hr : 1 < r)
    (hsin : Real.sin θ ≠ 0)
    (hroot : ∑' j : ℕ, (p j : ℂ) * ((1 / (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) ^ j = 0) :
    -2 * r * Real.cos θ - maxAbsCoeff S / (r - 1) ^ 2 ≤ p 1 ∧
      p 1 ≤ -2 * r * Real.cos θ + maxAbsCoeff S / (r - 1) ^ 2 := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  obtain ⟨hlo, hhi⟩ := cos_angle_bounds_of_tsum_unit_eq_zero hS hpS hp0 hr hsin hroot
  have h2r_pos : 0 < 2 * r := by linarith
  have hlo' := (div_le_iff₀ h2r_pos).mp hlo
  have hhi' := (le_div_iff₀ h2r_pos).mp hhi
  constructor <;> linarith

/-- The negated early quadratic root `-earlyQuadRoot (maxAbsCoeff S) k` lies in `nthSpikeBox S k`
for any normalized real coefficient set `S` and `1 < k < 2 * Real.sqrt (maxAbsCoeff S) + 1`. -/
theorem neg_earlyQuadRoot_mem_nthSpikeBox {S : Set ℝ} (hS : IsNormalizedCoeffSet S)
    {k : ℤ} (hk1 : 1 < k) (hk2 : (k : ℝ) < 2 * Real.sqrt (maxAbsCoeff S) + 1) :
    -earlyQuadRoot (maxAbsCoeff S) k ∈ nthSpikeBox S k := by
  set M : ℝ := maxAbsCoeff S
  have hM1 : 1 ≤ M := one_le_maxAbsCoeff_of_isNormalizedCoeffSet hS
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  set lam : ℂ := earlyQuadRoot M k
  have hnorm : ‖-lam‖ = (Real.sqrt (M + (k : ℝ)))⁻¹ := by
    rw [norm_neg]; exact earlyQuadRoot_norm hk1 hM1 hk2
  have hnorm_lt : ‖-lam‖ < 1 := by
    rw [norm_neg]; exact earlyQuadRoot_norm_lt_one hk1 hM1 hk2
  have hnorm_inv : ‖-lam‖⁻¹ = Real.sqrt (M + (k : ℝ)) := by rw [hnorm, inv_inv]
  have hsqrt_M_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lo : Real.sqrt M ≤ Real.sqrt (M + (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_hi : Real.sqrt (M + (k : ℝ)) ≤ Real.sqrt M + 1 := by
    have hsq : Real.sqrt (M + (k : ℝ)) ^ 2 ≤ (Real.sqrt M + 1) ^ 2 := by
      rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt (by linarith)]; linarith
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
  have hE2_ge_one : 1 ≤ twoStepThreshold S (-lam) := by
    rw [twoStepThreshold_def, hnorm_inv]
    change 1 ≤ M / (Real.sqrt (M + (k : ℝ)) - 1) ^ 2
    have hden_pos : 0 < Real.sqrt (M + (k : ℝ)) - 1 := by
      linarith [show 1 < Real.sqrt (M + (k : ℝ)) from
        Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith)]
    rw [one_le_div (sq_pos_of_pos hden_pos)]
    calc (Real.sqrt (M + (k : ℝ)) - 1) ^ 2 ≤ (Real.sqrt M) ^ 2 :=
          sq_le_sq' (by linarith) (by linarith)
      _ = M := Real.sq_sqrt (by linarith)
  have hre : 2 * ((-lam)⁻¹).re = -((k : ℝ) + 1) := by
    rw [inv_neg, Complex.neg_re]; linarith [earlyQuadRoot_two_mul_inv_re hk1 hM1 hk2]
  have hr_pos : 0 < ‖-lam‖⁻¹ := by rw [hnorm_inv]; exact Real.sqrt_pos.mpr (by linarith)
  have h2r_pos : 0 < 2 * ‖-lam‖⁻¹ := mul_pos zero_lt_two hr_pos
  rw [mem_nthSpikeBox]
  refine ⟨mem_ball_zero_iff.mpr hnorm_lt, hnorm_inv.symm ▸ hsqrt_lo, hnorm_inv.symm ▸ hsqrt_hi,
    ?_, ?_⟩
  · rw [div_le_div_iff₀ h2r_pos hr_pos]; nlinarith [hre, hE2_ge_one, hr_pos]
  · rw [div_le_div_iff₀ hr_pos h2r_pos]; nlinarith [hre, hE2_ge_one, hr_pos]

end Spikes

end Papers.arxiv_2505_18317
