module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dyachenko, Dmitry E. Pelinovsky,
   "Bifurcations of unstable eigenvalues for Stokes waves derived from conserved energy",
   arXiv:2503.15713 (v1), https://arxiv.org/abs/2503.15713. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15713.InstabilityCriterion

/-!
# Parity Subspaces and Bounded Fourier Parity Projections

This module constructs the closed even and odd periodic Sobolev submodules of
$H^m_{\mathrm{per}}(\mathbb{T})$, establishes their completeness and orthogonal Fourier projections,
and exports public parity-preservation theorems for $K^{-1}_0$ and $\mathcal{L}^{-1}_0$.

## Main declarations

* `Papers.arxiv_2503_15713.evenSubmodule`, `Papers.arxiv_2503_15713.oddSubmodule`: closed
  submodules of even and odd $2\pi$-periodic functions in `Hper m`.
* `Papers.arxiv_2503_15713.evenProj`, `Papers.arxiv_2503_15713.oddProj`: norm-`≤ 1` orthogonal
  Fourier parity projections.
* `Papers.arxiv_2503_15713.evenProj_add_oddProj`,
  `Papers.arxiv_2503_15713.evenSubmodule_add_oddSubmodule_eq_zero_iff`: direct-sum parity
  decomposition in `Hper m`.
* `Papers.arxiv_2503_15713.isEvenPeriodic_kInv0_pub`,
  `Papers.arxiv_2503_15713.isOddPeriodic_kInv0_pub`,
  `Papers.arxiv_2503_15713.isEvenPeriodic_lInv0_pub`,
  `Papers.arxiv_2503_15713.isOddPeriodic_lInv0_pub`: public parity preservation for $K^{-1}_0$
  and $\mathcal{L}^{-1}_0$.

## Source correspondence

* `main.tex`:
  * Line 424 and Theorem 2 (`\label{theorem-bif}`, lines 631–713): even/odd parity splitting of
    $H^m_{\mathrm{per}}(\mathbb{T})$ and parity preservation of $\mathcal{L}^{-1}$ and $K^{-1}_0$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped InnerProductSpace

namespace Papers.arxiv_2503_15713

/-- Closed submodule of even $2\pi$-periodic functions in `Hper m`. -/
def evenSubmodule (m : ℕ) : Submodule ℝ (Hper m) where
  carrier := {u : Hper m | IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) u)}
  zero_mem' := by
    change IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) 0)
    rw [map_zero]
    exact isEvenPeriodic_zero
  add_mem' {u v} hu hv := by
    change IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) (u + v))
    rw [map_add]
    exact hu.add hv
  smul_mem' r {u} hu := by
    change IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) (r • u))
    rw [map_smul]
    exact hu.smul r

/-- Membership characterization for `evenSubmodule m`. -/
@[simp]
theorem mem_evenSubmodule_iff (m : ℕ) (u : Hper m) :
    u ∈ evenSubmodule m ↔ IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) u) := by
  unfold evenSubmodule
  rfl

/-- Closed submodule of odd $2\pi$-periodic functions in `Hper m`. -/
def oddSubmodule (m : ℕ) : Submodule ℝ (Hper m) where
  carrier := {u : Hper m | IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) u)}
  zero_mem' := by
    change IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) 0)
    rw [map_zero]
    exact isOddPeriodic_zero
  add_mem' {u v} hu hv := by
    change IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) (u + v))
    rw [map_add]
    exact hu.add hv
  smul_mem' r {u} hu := by
    change IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) (r • u))
    rw [map_smul]
    exact hu.smul r

/-- Membership characterization for `oddSubmodule m`. -/
@[simp]
theorem mem_oddSubmodule_iff (m : ℕ) (u : Hper m) :
    u ∈ oddSubmodule m ↔ IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) u) := by
  unfold oddSubmodule
  rfl

/-- `evenSubmodule m` is closed in `Hper m` as an intersection of kernels of sine coefficient
functionals. -/
theorem isClosed_evenSubmodule (m : ℕ) : IsClosed (evenSubmodule m : Set (Hper m)) := by
  have hset : (evenSubmodule m : Set (Hper m)) =
      ⋂ k : Fin 1 → ℤ,
        (fun u : Hper m ↦ PeriodicSobolev.sinCoeffCLM (d := 1) (L := 2 * Real.pi) k u) ⁻¹'
          {0} := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      PeriodicSobolev.sinCoeffCLM_apply, mem_evenSubmodule_iff, isEvenPeriodic_def,
      PeriodicSobolev.val_toLower]
  rw [hset]
  exact isClosed_iInter fun k ↦
    isClosed_singleton.preimage
      (PeriodicSobolev.sinCoeffCLM (d := 1) (L := 2 * Real.pi) (m := m) k).continuous

/-- `oddSubmodule m` is closed in `Hper m` as an intersection of kernels of cosine coefficient
functionals. -/
theorem isClosed_oddSubmodule (m : ℕ) : IsClosed (oddSubmodule m : Set (Hper m)) := by
  have hset : (oddSubmodule m : Set (Hper m)) =
      ⋂ k : Fin 1 → ℤ,
        (fun u : Hper m ↦ PeriodicSobolev.cosCoeffCLM (d := 1) (L := 2 * Real.pi) k u) ⁻¹'
          {0} := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      PeriodicSobolev.cosCoeffCLM_apply, mem_oddSubmodule_iff, isOddPeriodic_def,
      PeriodicSobolev.val_toLower]
  rw [hset]
  exact isClosed_iInter fun k ↦
    isClosed_singleton.preimage
      (PeriodicSobolev.cosCoeffCLM (d := 1) (L := 2 * Real.pi) (m := m) k).continuous

/-- Completeness of `evenSubmodule m`. -/
scoped instance instCompleteSpaceEvenSubmodule (m : ℕ) : CompleteSpace (evenSubmodule m) :=
  (isClosed_evenSubmodule m).completeSpace_coe

/-- Completeness of `oddSubmodule m`. -/
scoped instance instCompleteSpaceOddSubmodule (m : ℕ) : CompleteSpace (oddSubmodule m) :=
  (isClosed_oddSubmodule m).completeSpace_coe

private def evenFourierProj (m : ℕ) : Hper m →L[ℝ] Hper m :=
  mkFourierOp
    (fun u k ↦ torusCosCoeff u.val k)
    (fun _ _ ↦ 0)
    (fun u k ↦ torusCosCoeff_neg u.val k)
    (fun _ _ ↦ by simp)
    (fun u v k ↦ by rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos])
    (fun _ _ _ ↦ by ring)
    (fun r u k ↦ by rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic Real.two_pi_pos])
    (fun _ _ _ ↦ by ring)
    zero_le_one fun u k ↦ by
      rw [one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (torusSinCoeff u.val k)])
        (one_add_periodicFreqSq_pow_pos (2 * Real.pi) m k).le

private def oddFourierProj (m : ℕ) : Hper m →L[ℝ] Hper m :=
  mkFourierOp
    (fun _ _ ↦ 0)
    (fun u k ↦ torusSinCoeff u.val k)
    (fun _ _ ↦ by simp)
    (fun u k ↦ torusSinCoeff_neg u.val k)
    (fun _ _ _ ↦ by ring)
    (fun u v k ↦ by rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos])
    (fun _ _ _ ↦ by ring)
    (fun r u k ↦ by rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic Real.two_pi_pos])
    zero_le_one fun u k ↦ by
      rw [one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (torusCosCoeff u.val k)])
        (one_add_periodicFreqSq_pow_pos (2 * Real.pi) m k).le

/-- Bounded orthogonal projection `Hper m →L[ℝ] evenSubmodule m` retaining cosine Fourier modes.
-/
def evenProj (m : ℕ) : Hper m →L[ℝ] evenSubmodule m :=
  (evenFourierProj m).codRestrict (evenSubmodule m) fun u k ↦ by
    simp only [PeriodicSobolev.val_toLower]
    exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Bounded orthogonal projection `Hper m →L[ℝ] oddSubmodule m` retaining sine Fourier modes. -/
def oddProj (m : ℕ) : Hper m →L[ℝ] oddSubmodule m :=
  (oddFourierProj m).codRestrict (oddSubmodule m) fun u k ↦ by
    simp only [PeriodicSobolev.val_toLower]
    exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Cosine Fourier coefficients of `evenProj m u`. -/
theorem torusCosCoeff_evenProj (m : ℕ) (u : Hper m) (k : Fin 1 → ℤ) :
    torusCosCoeff (evenProj m u : Hper m).val k = torusCosCoeff u.val k := by
  change torusCosCoeff (evenFourierProj m u).val k = torusCosCoeff u.val k
  unfold evenFourierProj
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `evenProj m u` vanish. -/
theorem torusSinCoeff_evenProj (m : ℕ) (u : Hper m) (k : Fin 1 → ℤ) :
    torusSinCoeff (evenProj m u : Hper m).val k = 0 := by
  change torusSinCoeff (evenFourierProj m u).val k = 0
  unfold evenFourierProj
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Cosine Fourier coefficients of `oddProj m u` vanish. -/
theorem torusCosCoeff_oddProj (m : ℕ) (u : Hper m) (k : Fin 1 → ℤ) :
    torusCosCoeff (oddProj m u : Hper m).val k = 0 := by
  change torusCosCoeff (oddFourierProj m u).val k = 0
  unfold oddFourierProj
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- Sine Fourier coefficients of `oddProj m u`. -/
theorem torusSinCoeff_oddProj (m : ℕ) (u : Hper m) (k : Fin 1 → ℤ) :
    torusSinCoeff (oddProj m u : Hper m).val k = torusSinCoeff u.val k := by
  change torusSinCoeff (oddFourierProj m u).val k = torusSinCoeff u.val k
  unfold oddFourierProj
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- `evenProj m` is a contraction: `‖evenProj m u‖ ≤ ‖u‖`. -/
theorem norm_evenProj_le (m : ℕ) (u : Hper m) : ‖evenProj m u‖ ≤ ‖u‖ := by
  have hsq : ‖(evenProj m u : Hper m)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq _)
      (PeriodicSobolev.hasSum_norm_sq u)
    rw [torusCosCoeff_evenProj, torusSinCoeff_evenProj]
    have hw : 0 ≤ (2 * Real.pi) ^ (1 : ℕ) * (1 + periodicFreqSq (2 * Real.pi) k) ^ m :=
      mul_nonneg (pow_nonneg Real.two_pi_pos.le 1)
        (one_add_periodicFreqSq_pow_pos (2 * Real.pi) m k).le
    nlinarith [sq_nonneg (torusSinCoeff u.val k)]
  change ‖(evenProj m u : Hper m)‖ ≤ ‖u‖
  nlinarith [norm_nonneg (evenProj m u : Hper m), norm_nonneg u]

/-- `oddProj m` is a contraction: `‖oddProj m u‖ ≤ ‖u‖`. -/
theorem norm_oddProj_le (m : ℕ) (u : Hper m) : ‖oddProj m u‖ ≤ ‖u‖ := by
  have hsq : ‖(oddProj m u : Hper m)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq _)
      (PeriodicSobolev.hasSum_norm_sq u)
    rw [torusCosCoeff_oddProj, torusSinCoeff_oddProj]
    have hw : 0 ≤ (2 * Real.pi) ^ (1 : ℕ) * (1 + periodicFreqSq (2 * Real.pi) k) ^ m :=
      mul_nonneg (pow_nonneg Real.two_pi_pos.le 1)
        (one_add_periodicFreqSq_pow_pos (2 * Real.pi) m k).le
    nlinarith [sq_nonneg (torusCosCoeff u.val k)]
  change ‖(oddProj m u : Hper m)‖ ≤ ‖u‖
  nlinarith [norm_nonneg (oddProj m u : Hper m), norm_nonneg u]

/-- Operator norm bound `‖evenProj m‖ ≤ 1`. -/
theorem opNorm_evenProj_le (m : ℕ) : ‖evenProj m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_evenProj_le m u

/-- Operator norm bound `‖oddProj m‖ ≤ 1`. -/
theorem opNorm_oddProj_le (m : ℕ) : ‖oddProj m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul] using norm_oddProj_le m u

/-- `evenProj m` acts as the identity on even elements of `Hper m`. -/
@[simp]
theorem evenProj_eq_self {m : ℕ} {u : Hper m}
    (hu : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) u)) :
    (evenProj m u : Hper m) = u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · exact torusCosCoeff_evenProj m u k
  · rw [torusSinCoeff_evenProj]
    have hk := hu k
    rw [PeriodicSobolev.val_toLower] at hk
    exact hk.symm

/-- `oddProj m` acts as the identity on odd elements of `Hper m`. -/
@[simp]
theorem oddProj_eq_self {m : ℕ} {u : Hper m}
    (hu : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) u)) :
    (oddProj m u : Hper m) = u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_oddProj]
    have hk := hu k
    rw [PeriodicSobolev.val_toLower] at hk
    exact hk.symm
  · exact torusSinCoeff_oddProj m u k

/-- `evenProj m` restricts to the identity on `evenSubmodule m`. -/
@[simp]
theorem evenProj_coe (m : ℕ) (u : evenSubmodule m) : evenProj m (u : Hper m) = u :=
  Subtype.ext (evenProj_eq_self u.2)

/-- `oddProj m` restricts to the identity on `oddSubmodule m`. -/
@[simp]
theorem oddProj_coe (m : ℕ) (u : oddSubmodule m) : oddProj m (u : Hper m) = u :=
  Subtype.ext (oddProj_eq_self u.2)

/-- Fourier parity decomposition `evenProj m u + oddProj m u = u` in `Hper m`. -/
@[simp]
theorem evenProj_add_oddProj (m : ℕ) (u : Hper m) :
    (evenProj m u : Hper m) + (oddProj m u : Hper m) = u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos,
      torusCosCoeff_evenProj, torusCosCoeff_oddProj, add_zero]
  · rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos,
      torusSinCoeff_evenProj, torusSinCoeff_oddProj, zero_add]

/-- `evenProj m` annihilates odd elements of `Hper m`. -/
@[simp]
theorem evenProj_of_odd {m : ℕ} {u : Hper m}
    (hu : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) u)) :
    evenProj m u = 0 := by
  apply Subtype.ext
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [ZeroMemClass.coe_zero, PeriodicSobolev.val_zero,
      torusCosCoeff_zero_periodic Real.two_pi_pos, torusCosCoeff_evenProj]
    have hk := hu k
    rwa [PeriodicSobolev.val_toLower] at hk
  · rw [ZeroMemClass.coe_zero, PeriodicSobolev.val_zero,
      torusSinCoeff_zero_periodic Real.two_pi_pos, torusSinCoeff_evenProj]

/-- `oddProj m` annihilates even elements of `Hper m`. -/
@[simp]
theorem oddProj_of_even {m : ℕ} {u : Hper m}
    (hu : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le m) u)) :
    oddProj m u = 0 := by
  apply Subtype.ext
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [ZeroMemClass.coe_zero, PeriodicSobolev.val_zero,
      torusCosCoeff_zero_periodic Real.two_pi_pos, torusCosCoeff_oddProj]
  · rw [ZeroMemClass.coe_zero, PeriodicSobolev.val_zero,
      torusSinCoeff_zero_periodic Real.two_pi_pos, torusSinCoeff_oddProj]
    have hk := hu k
    rwa [PeriodicSobolev.val_toLower] at hk

/-- Direct-sum vanishing characterization: `(u : Hper m) + (v : Hper m) = 0` iff both parity
components vanish. -/
theorem evenSubmodule_add_oddSubmodule_eq_zero_iff {m : ℕ} (u : evenSubmodule m)
    (v : oddSubmodule m) : (u : Hper m) + (v : Hper m) = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro huv
    have he := congrArg (evenProj m) huv
    rw [map_add, evenProj_coe, evenProj_of_odd v.2, add_zero, map_zero] at he
    have ho := congrArg (oddProj m) huv
    rw [map_add, oddProj_of_even u.2, oddProj_coe, zero_add, map_zero] at ho
    exact ⟨he, ho⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- `toLower (Nat.zero_le 0)` on `Hper 0` is the identity. -/
theorem toLower_self_zero_pub (u : Hper 0) :
    PeriodicSobolev.toLower (Nat.zero_le 0) u = u :=
  PeriodicSobolev.ext (by simp)

/-- `evenProj 0` acts as the identity on even elements of `Hper 0`. -/
theorem evenProj0_eq_self {u : Hper 0} (hu : IsEvenPeriodic u) :
    (evenProj 0 u : Hper 0) = u :=
  evenProj_eq_self (by rwa [toLower_self_zero_pub])

/-- `oddProj 0` acts as the identity on odd elements of `Hper 0`. -/
theorem oddProj0_eq_self {u : Hper 0} (hu : IsOddPeriodic u) :
    (oddProj 0 u : Hper 0) = u :=
  oddProj_eq_self (by rwa [toLower_self_zero_pub])

/-- `evenProj 0` annihilates odd elements of `Hper 0`. -/
theorem evenProj0_of_odd {u : Hper 0} (hu : IsOddPeriodic u) : evenProj 0 u = 0 :=
  evenProj_of_odd (by rwa [toLower_self_zero_pub])

/-- `oddProj 0` annihilates even elements of `Hper 0`. -/
theorem oddProj0_of_even {u : Hper 0} (hu : IsEvenPeriodic u) : oddProj 0 u = 0 :=
  oddProj_of_even (by rwa [toLower_self_zero_pub])

private lemma inner0_zero_right_parity (f : Hper 0) : inner0 f 0 = 0 := by
  rw [inner0_def, inner_zero_right, mul_zero]

private lemma lOp_lInv0_proj_parity {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η) (g : Hper 0) :
    let dη0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
    lOp c η (lInv0 hη hns hd hker g) = g - (inner0 dη0 g / inner0 dη0 dη0) • dη0 := by
  intro dη0
  have hd0 : dη0 ≠ 0 := fun h ↦
    hd (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))
  have hinner_d : inner0 dη0 dη0 ≠ 0 := by
    rw [inner0_def, real_inner_self_eq_norm_sq]
    exact mul_ne_zero (inv_pos.2 Real.two_pi_pos).ne'
      (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hd0)).ne'
  let a : ℝ := inner0 dη0 g / inner0 dη0 dη0
  have hg_orth : inner0 dη0 (g - a • dη0) = 0 := by
    rw [inner0_sub_right, inner0_smul_right]
    dsimp only [a]
    rw [div_mul_cancel₀ _ hinner_d, sub_self]
  let u := lInv0 hη hns hd hker (g - a • dη0)
  have hu_eq : lOp c η u = g - a • dη0 := lOp_lInv0 hη hns hd hker hg_orth
  have hu_inv : lInv0 hη hns hd hker (lOp c η u) = u :=
    lInv0_lOp hη hns hd hker (inner0_derivOp_lInv0 hη hns hd hker _)
  rw [hu_eq, map_sub, map_smul] at hu_inv
  have hlin : lOp c η (lInv0 hη hns hd hker g - a • lInv0 hη hns hd hker dη0) = g - a • dη0 := by
    rw [hu_inv]; exact hu_eq
  rwa [map_sub, map_smul, lInv0_derivOp, map_zero, smul_zero, sub_zero] at hlin

/-- Public parity preservation: `kInv0 0` preserves even periodicity. -/
theorem isEvenPeriodic_kInv0_pub {f : Hper 0} (hf : IsEvenPeriodic f) :
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) (kInv0 0 f)) :=
  IsEvenPeriodic.kInv0 (by rwa [toLower_self_zero_pub])

/-- Public parity preservation: `kInv0 0` preserves odd periodicity. -/
theorem isOddPeriodic_kInv0_pub {f : Hper 0} (hf : IsOddPeriodic f) :
    IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) (kInv0 0 f)) :=
  IsOddPeriodic.kInv0 (by rwa [toLower_self_zero_pub])

/-- Public parity preservation: `lInv0` preserves even periodicity when `η` is even. -/
theorem isEvenPeriodic_lInv0_pub {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η)
    (heven : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    {g : Hper 0} (hg : IsEvenPeriodic g) :
    IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) (lInv0 hη hns hd hker g)) := by
  let v := lInv0 hη hns hd hker g
  have horth_g : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) g = 0 := by
    rw [inner0_comm]; exact inner0_eq_zero_of_even_odd hg heven.derivOp
  have hlv : lOp c η v = g := lOp_lInv0 hη hns hd hker horth_g
  have hproj : oddProj 0 (lOp c η (evenProj 1 v : Hper 1) + lOp c η (oddProj 1 v : Hper 1)) =
      oddProj 0 g := by
    rw [← map_add, evenProj_add_oddProj, hlv]
  rw [map_add, oddProj0_of_even (heven.lOp_even c (evenProj 1 v).2),
    oddProj0_of_even hg, zero_add] at hproj
  have hlo : lOp c η (oddProj 1 v : Hper 1) = 0 := by
    rw [← oddProj0_eq_self (heven.lOp_odd c (oddProj 1 v).2), hproj, ZeroMemClass.coe_zero]
  obtain ⟨a, ha⟩ := (isSimpleTranslationalKernel_iff c η).1 hker _ hlo
  have hvo_orth : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 1) (oddProj 1 v : Hper 1)) = 0 := by
    have hv_orth := inner0_derivOp_lInv0 hη hns hd hker g
    have hve_orth : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) (evenProj 1 v : Hper 1)) = 0 := by
      rw [inner0_comm]; exact inner0_eq_zero_of_even_odd (evenProj 1 v).2 heven.derivOp
    have hv2 := congrArg (fun x ↦ inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 1) x)) (evenProj_add_oddProj 1 v)
    rwa [map_add, inner0_add_right, hve_orth, zero_add, hv_orth] at hv2
  rw [ha, map_smul, PeriodicSobolev.toLower_toLower, inner0_smul_right] at hvo_orth
  have hd0 : PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) ≠ 0 := fun h ↦
    hd (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))
  have ha0 : a = 0 := (mul_eq_zero.1 hvo_orth).resolve_right (by simpa [inner0_self_eq_zero])
  have hv_eq : v = (evenProj 1 v : Hper 1) := by
    have := evenProj_add_oddProj 1 v
    rw [ha, ha0, zero_smul, add_zero] at this
    exact this.symm
  change IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) v)
  rw [hv_eq]
  exact (evenProj 1 v).2

/-- Public parity preservation: `lInv0` preserves odd periodicity when `η` is even. -/
theorem isOddPeriodic_lInv0_pub {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (hns : NonStagnation c η)
    (hd : derivOp 2 η ≠ 0) (hker : IsSimpleTranslationalKernel c η)
    (heven : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    {g : Hper 0} (hg : IsOddPeriodic g) :
    IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) (lInv0 hη hns hd hker g)) := by
  let v := lInv0 hη hns hd hker g
  let dη0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
  have hlv : lOp c η v = g - (inner0 dη0 g / inner0 dη0 dη0) • dη0 :=
    lOp_lInv0_proj_parity hη hns hd hker g
  have hodd_rhs : IsOddPeriodic (g - (inner0 dη0 g / inner0 dη0 dη0) • dη0) :=
    hg.sub (IsOddPeriodic.smul _ heven.derivOp)
  have hproj : evenProj 0 (lOp c η (evenProj 1 v : Hper 1) + lOp c η (oddProj 1 v : Hper 1)) =
      evenProj 0 (g - (inner0 dη0 g / inner0 dη0 dη0) • dη0) := by
    rw [← map_add, evenProj_add_oddProj, hlv]
  rw [map_add, evenProj0_of_odd (heven.lOp_odd c (oddProj 1 v).2),
    evenProj0_of_odd hodd_rhs, add_zero] at hproj
  have hle : lOp c η (evenProj 1 v : Hper 1) = 0 := by
    rw [← evenProj0_eq_self (heven.lOp_even c (evenProj 1 v).2), hproj, ZeroMemClass.coe_zero]
  obtain ⟨a, ha⟩ := (isSimpleTranslationalKernel_iff c η).1 hker _ hle
  have hve_odd : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) (evenProj 1 v : Hper 1)) :=
    by rw [ha, map_smul, PeriodicSobolev.toLower_toLower]; exact IsOddPeriodic.smul a heven.derivOp
  have hve0 : (evenProj 1 v : Hper 1) = 0 :=
    PeriodicSobolev.toLower_injective (Nat.zero_le 1)
      ((inner0_self_eq_zero.1 (inner0_eq_zero_of_even_odd (evenProj 1 v).2 hve_odd)).trans
        (map_zero _).symm)
  have hv_eq : v = (oddProj 1 v : Hper 1) := by
    have := evenProj_add_oddProj 1 v
    rw [hve0, zero_add] at this
    exact this.symm
  change IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) v)
  rw [hv_eq]
  exact (oddProj 1 v).2

end Papers.arxiv_2503_15713
