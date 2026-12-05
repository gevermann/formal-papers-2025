module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, Ronojoy Adhikari,
   "Elastohydrodynamic instabilities of a soft robotic arm in a viscous fluid", arXiv:2510.18125
   (v2), https://arxiv.org/abs/2510.18125, DOI: https://doi.org/10.1103/c914-x8r2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SpecialEuclidean2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_18125.Kinematics

import all PaperLib.Geometry.Euclidean.SpecialEuclidean2
import all Papers.arxiv_2510_18125.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearization and Non-Hermitian Spectral Properties of a Follower-Force Cosserat Rod

Formalization of Section V, Section VI, and Appendix B of Mohamed Warda and Ronojoy Adhikari,
*Elastohydrodynamic instabilities of a soft robotic arm in a viscous fluid*, `arXiv:2510.18125v2`
(`DOI: 10.1103/c914-x8r2`).

## Main declarations

* Static equilibrium (Eqs. (18)--(19)): `compressionRatio`, `eqDeformation`, `eqStress`,
  `eqCenterline`, `stressLaw_eqDeformation`, `static_equilibrium_solves_nonlinear`.
* Real linearized operators & energy (Eqs. (20)--(25), (28)): `linStrain`, `linOpM`,
  `linOpM_eq_matrix_form`, `linOpL`, `SatisfiesPrimalBC`, `timoshenkoEnergy`, `circulatoryForce`,
  `linOpM_circulatory_decomp`, `timoshenkoEnergy_rate_linearized`,
  `timoshenkoEnergy_rate_zero_force`, `timoshenkoEnergy_rate_zero_force_le`.
* Complex $\Gamma$-inner product, formal adjoint & spectral properties (Eqs. (28)--(29),
  (55)--(62)):
  `stiffOpC`, `fricOpC`, `invFricOpC`, `gammaInnerC`, `gammaInnerC_conj_symm`,
  `gammaInnerC_self_nonneg`, `gammaInnerC_eq_zero_iff`, `linStrainC`, `linOpMC`,
  `linOpMC_eq_matrix_form`, `linOpLC`, `SatisfiesPrimalBCC`, `SatisfiesAdjointBCC`,
  `linOpLC_adjoint_identity`, `linOpLC_adjoint_vanish_under_BCs`,
  `primal_iff_adjoint_zero_force`, `linOpLC_hermitian_zero_force`,
  `linOpLC_neg_semidef_zero_force`, `linOpLC_neg_def_zero_force`,
  `linOpLC_eigenvalue_real_neg_zero_force`, `linOpLC_nonhermitian_mismatch_eq`,
  `linOpLC_nonhermitian_nonzero_force`.

## Source correspondence

* `manuscript.tex` (`arXiv:2510.18125v2`): Section V (Eqs. (18)--(25)), Section VI
  (Eqs. (26)--(29)), and Appendix B (Eqs. (55)--(62)).
-/

public section

namespace Papers.arxiv_2510_18125

open PaperLib.SpecialEuclidean2

/-! ### Private Upstream Definition Bridges and Calculus Helpers -/

private theorem covDeriv_def (E X dX : Fin 3 → ℝ) : covDeriv E X dX = dX + ad E X := by rfl
private theorem coadDeriv_def (E σ dσ : Fin 3 → ℝ) : coadDeriv E σ dσ = dσ + coad E σ := by rfl
private theorem pairingC_def (σ X : Fin 3 → ℂ) :
    pairingC σ X = star (σ 0) * X 0 + star (σ 1) * X 1 + star (σ 2) * X 2 := by rfl
private theorem adC_zero (E X : Fin 3 → ℂ) : adC E X 0 = -E 2 * X 1 + E 1 * X 2 := by rfl
private theorem adC_one (E X : Fin 3 → ℂ) : adC E X 1 = E 2 * X 0 - E 0 * X 2 := by rfl
private theorem adC_two (E X : Fin 3 → ℂ) : adC E X 2 = 0 := by rfl
private theorem coadC_zero (E σ : Fin 3 → ℂ) : coadC E σ 0 = -E 2 * σ 1 := by rfl
private theorem coadC_one (E σ : Fin 3 → ℂ) : coadC E σ 1 = E 2 * σ 0 := by rfl
private theorem coadC_two (E σ : Fin 3 → ℂ) : coadC E σ 2 = -E 1 * σ 0 + E 0 * σ 1 := by rfl
private theorem gammaInner_def (P : RodConstitutiveParams) (X Y : Fin 3 → ℝ) :
    gammaInner P X Y = pairing (fricOp P X) Y := by rfl
private lemma cons3_zero (a b c : ℂ) : ![a, b, c] 0 = a := by rfl
private lemma cons3_one (a b c : ℂ) : ![a, b, c] 1 = b := by rfl
private lemma cons3_two (a b c : ℂ) : ![a, b, c] 2 = c := by rfl
private lemma star_ofReal_C (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
private lemma star_mul_self_C (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  simpa [Complex.star_def, Complex.normSq_eq_norm_sq] using Complex.conj_mul' z

private lemma hasDerivAt_star_of_hasDerivAt {f : ℝ → ℂ} {df : ℂ} {u : ℝ}
    (hf : HasDerivAt f df u) : HasDerivAt (fun s ↦ star (f s)) (star df) u := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  refine hf.congr' (Filter.Eventually.of_forall fun s ↦ ?_); dsimp only
  have hreal : star (s - u) = s - u := star_trivial _
  rw [← norm_star (f s - f u - (s - u) • df), star_sub, star_sub, star_smul, hreal]

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {df u : ℝ} (hf : HasDerivAt f df u) :
    HasDerivAt (fun s ↦ (f s : ℂ)) (df : ℂ) u := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  refine hf.congr' (Filter.Eventually.of_forall fun s ↦ ?_); dsimp only
  have h : (f s : ℂ) - (f u : ℂ) - (s - u) • (df : ℂ) =
      ((f s - f u - (s - u) * df : ℝ) : ℂ) := by rw [Complex.real_smul]; push_cast; ring
  rw [h, Complex.norm_real]; simp only [smul_eq_mul]

private lemma continuousOn_pi_of_hasDerivAt {f df : ℝ → Fin 3 → ℂ} {a b : ℝ}
    (hf : ∀ u ∈ Set.Icc a b, ∀ i, HasDerivAt (fun s ↦ f s i) (df u i) u) :
    ContinuousOn f (Set.Icc a b) :=
  continuousOn_pi.mpr fun i u hu ↦ (hf u hu i).continuousAt.continuousWithinAt

private lemma continuousOn_eq_zero_of_intervalIntegral_eq_zero {g : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hcont : ContinuousOn g (Set.Icc 0 L))
    (hnn : ∀ u ∈ Set.Icc 0 L, 0 ≤ g u) (hint : ∫ u in 0..L, g u = 0) :
    ∀ u ∈ Set.Icc 0 L, g u = 0 := by
  intro u hu; by_contra hne
  have hpos : 0 < g u := lt_of_le_of_ne (hnn u hu) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont u hu (g u / 2) (half_pos hpos)
  have hsub : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ L ∧ ∀ x ∈ Set.Icc a b, g u / 2 ≤ g x := by
    by_cases huL : u < L
    · refine ⟨u, min L (u + δ / 2), hu.1, lt_min huL (by linarith), min_le_left _ _, fun x hx ↦ ?_⟩
      have hxI : x ∈ Set.Icc 0 L := ⟨le_trans hu.1 hx.1, le_trans hx.2 (min_le_left _ _)⟩
      have hd : dist x u < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        linarith [le_trans hx.2 (min_le_right _ _)]
      linarith [(abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hball x hxI hd)).2]
    · have hu_eq : u = L := le_antisymm hu.2 (not_lt.mp huL)
      refine ⟨max 0 (L - δ / 2), L, le_max_left _ _, max_lt hL (by linarith), le_rfl, fun x hx ↦ ?_⟩
      have hxI : x ∈ Set.Icc 0 L := ⟨le_trans (le_max_left _ _) hx.1, hx.2⟩
      have hd : dist x u < δ := by
        rw [hu_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
        linarith [le_trans (le_max_right _ _) hx.1]
      linarith [(abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hball x hxI hd)).2]
  obtain ⟨a, b, ha0, hab, hbL, hlow⟩ := hsub
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 L :=
    hcont.intervalIntegrable_of_Icc (le_of_lt hL)
  have haI : a ∈ Set.uIcc 0 L := Set.mem_uIcc_of_le ha0 (le_trans (le_of_lt hab) hbL)
  have hbI : b ∈ Set.uIcc 0 L := Set.mem_uIcc_of_le (le_trans ha0 (le_of_lt hab)) hbL
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hg_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc haI))
    (hg_int.mono_set (Set.uIcc_subset_uIcc haI Set.right_mem_uIcc))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hg_int.mono_set (Set.uIcc_subset_uIcc haI hbI))
    (hg_int.mono_set (Set.uIcc_subset_uIcc hbI Set.right_mem_uIcc))).symm
  have h0a_nn : 0 ≤ ∫ x in 0..a, g x := intervalIntegral.integral_nonneg ha0
    fun x hx ↦ hnn x ⟨hx.1, le_trans hx.2 (le_trans (le_of_lt hab) hbL)⟩
  have hbL_nn : 0 ≤ ∫ x in b..L, g x := intervalIntegral.integral_nonneg hbL
    fun x hx ↦ hnn x ⟨le_trans ha0 (le_trans (le_of_lt hab) hx.1), hx.2⟩
  have hab_pos : 0 < ∫ x in a..b, g x := by
    have hconst := intervalIntegral.integral_mono_on (le_of_lt hab) intervalIntegrable_const
      (hg_int.mono_set (Set.uIcc_subset_uIcc haI hbI)) hlow
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hconst
    linarith [mul_pos (sub_pos.mpr hab) (half_pos hpos)]
  linarith

private lemma continuousOn_normSq_sum {a b c : ℝ} {f : ℝ → Fin 3 → ℂ} {L : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) :
    ContinuousOn (fun u ↦ a * Complex.normSq (f u 0) + b * Complex.normSq (f u 1) +
      c * Complex.normSq (f u 2)) (Set.Icc 0 L) :=
  ((continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn
    ((continuous_apply 0).comp_continuousOn hf))).add
    (continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn
      ((continuous_apply 1).comp_continuousOn hf)))).add
    (continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn
      ((continuous_apply 2).comp_continuousOn hf)))

private lemma forall_eq_zero_of_integral_diag_normSq_eq_zero {a b c L : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) {f : ℝ → Fin 3 → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 L))
    (hint : (∫ u in 0..L, (a * Complex.normSq (f u 0) + b * Complex.normSq (f u 1) +
      c * Complex.normSq (f u 2) : ℝ)) = 0) :
    ∀ u ∈ Set.Icc 0 L, f u = 0 := by
  have hnn : ∀ s ∈ Set.Icc 0 L, 0 ≤ a * Complex.normSq (f s 0) +
      b * Complex.normSq (f s 1) + c * Complex.normSq (f s 2) := fun s _ ↦
    add_nonneg (add_nonneg (mul_nonneg (le_of_lt ha) (Complex.normSq_nonneg _))
      (mul_nonneg (le_of_lt hb) (Complex.normSq_nonneg _)))
      (mul_nonneg (le_of_lt hc) (Complex.normSq_nonneg _))
  have hz := continuousOn_eq_zero_of_intervalIntegral_eq_zero hL
    (continuousOn_normSq_sum hf) hnn hint
  intro u hu; have hgu := hz u hu
  have h0 : 0 ≤ a * Complex.normSq (f u 0) := mul_nonneg (le_of_lt ha) (Complex.normSq_nonneg _)
  have h1 : 0 ≤ b * Complex.normSq (f u 1) := mul_nonneg (le_of_lt hb) (Complex.normSq_nonneg _)
  have h2 : 0 ≤ c * Complex.normSq (f u 2) := mul_nonneg (le_of_lt hc) (Complex.normSq_nonneg _)
  ext i; fin_cases i <;> dsimp
  · exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt ha))
  · exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hb))
  · exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hc))

/-! ### Section 1: Static Compressed Equilibrium -/

/-- Compression ratio $\nu = 1 - \mathcal{F}/k_1$ of the uniformly compressed equilibrium
(Section V, Eq. (18)). -/
@[expose] noncomputable def compressionRatio (P : RodConstitutiveParams) (F : ℝ) : ℝ := 1 - F / P.k₁

theorem compressionRatio_def : compressionRatio = fun P F ↦ 1 - F / P.k₁ := by rfl
theorem compressionRatio_apply (P : RodConstitutiveParams) (F : ℝ) :
    compressionRatio P F = 1 - F / P.k₁ := by rfl

/-- Positivity of the equilibrium compression ratio $\nu > 0$ when $\mathcal{F} < k_1$. -/
theorem compressionRatio_pos {P : RodConstitutiveParams} {F : ℝ} (hF : F < P.k₁) :
    0 < compressionRatio P F := by rw [compressionRatio_apply, sub_pos, div_lt_one P.hk₁]; exact hF

/-- Compression bound $\nu \leq 1$ when $0 \leq \mathcal{F}$. -/
theorem compressionRatio_le_one {P : RodConstitutiveParams} {F : ℝ} (hF : 0 ≤ F) :
    compressionRatio P F ≤ 1 := by
  rw [compressionRatio_apply, sub_le_self_iff]; exact div_nonneg hF (le_of_lt P.hk₁)

/-- Static equilibrium deformation vector $E^{(0)} = (\nu, 0, 0)$ (Eq. (18)). -/
@[expose] noncomputable def eqDeformation (P : RodConstitutiveParams) (F : ℝ) : Fin 3 → ℝ :=
  ![compressionRatio P F, 0, 0]

theorem eqDeformation_zero (P : RodConstitutiveParams) (F : ℝ) :
    eqDeformation P F 0 = compressionRatio P F := by rfl
@[simp] theorem eqDeformation_one (P : RodConstitutiveParams) (F : ℝ) :
    eqDeformation P F 1 = 0 := by rfl
@[simp] theorem eqDeformation_two (P : RodConstitutiveParams) (F : ℝ) :
    eqDeformation P F 2 = 0 := by rfl

/-- Static equilibrium generalized stress $\Sigma^{(0)} = (-\mathcal{F}, 0, 0)$ (Eq. (18)). -/
@[expose] def eqStress (F : ℝ) : Fin 3 → ℝ := ![-F, 0, 0]

@[simp] theorem eqStress_zero (F : ℝ) : eqStress F 0 = -F := by rfl
@[simp] theorem eqStress_one (F : ℝ) : eqStress F 1 = 0 := by rfl
@[simp] theorem eqStress_two (F : ℝ) : eqStress F 2 = 0 := by rfl

theorem eqStress_eq_followerStress (F : ℝ) : eqStress F = followerStress F := by
  ext i; fin_cases i <;> simp

/-- Equilibrium axial centerline coordinate $x^{(0)}(u) = \nu u$ (Eq. (19)). -/
@[expose] noncomputable def eqCenterline (P : RodConstitutiveParams) (F u : ℝ) : ℝ :=
  compressionRatio P F * u

theorem eqCenterline_apply (P : RodConstitutiveParams) (F u : ℝ) :
    eqCenterline P F u = compressionRatio P F * u := by rfl

/-- Constitutive stress evaluation $\Sigma(E^{(0)}) = \Sigma^{(0)} = (-\mathcal{F}, 0, 0)$
(Eq. (18)). -/
theorem stressLaw_eqDeformation (P : RodConstitutiveParams) (F : ℝ) :
    stressLaw P (eqDeformation P F) = eqStress F := by
  ext i; fin_cases i <;> dsimp
  · rw [stressLaw_zero, eqDeformation_zero, eqStress_zero, compressionRatio_apply]
    field_simp [ne_of_gt P.hk₁]; ring
  · simp
  · simp

/-- Vanishing of the equilibrium coadjoint term $\mathrm{ad}^*_{E^{(0)}} \Sigma^{(0)} = 0$. -/
theorem coad_eqDeformation_eqStress (P : RodConstitutiveParams) (F : ℝ) :
    coad (eqDeformation P F) (eqStress F) = 0 := by ext i; fin_cases i <;> simp

/-- The static compressed configuration $E^{(0)} = (\nu, 0, 0)$, $V^{(0)} = 0$,
$x^{(0)}(u) = \nu u$, $y^{(0)} = 0$, $\theta^{(0)} = 0$ solves the nonlinear overdamped balance
equation, satisfies the follower-force tip boundary condition and clamped configuration at $u = 0$,
and integrates the $SE(2)$ frame ODE $\partial_u \varphi = \varphi \widehat{E^{(0)}}$
(Section V, Eqs. (18)--(19)). -/
theorem static_equilibrium_solves_nonlinear (P : RodConstitutiveParams) (F : ℝ) :
    IsOverdampedBalance P (eqDeformation P F) 0 0 ∧
      stressLaw P (eqDeformation P F) = followerStress F ∧
      se2Frame (eqCenterline P F) (fun _ ↦ 0) (fun _ ↦ 0) 0 = 1 ∧
      (∀ u i j, HasDerivAt
        (fun s ↦ se2Frame (eqCenterline P F) (fun _ ↦ 0) (fun _ ↦ 0) s i j)
        ((se2Frame (eqCenterline P F) (fun _ ↦ 0) (fun _ ↦ 0) u *
          hat (eqDeformation P F)) i j) u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isOverdampedBalance_iff, coadDeriv_def, stressLaw_eqDeformation,
      coad_eqDeformation_eqStress]
    ext i; fin_cases i <;> simp
  · rw [stressLaw_eqDeformation, eqStress_eq_followerStress]
  · change (⟨compressionRatio P F * 0, 0, 0⟩ : SE2Elem).toMatrix = 1
    rw [mul_zero]; exact SE2Elem.toMatrix_one
  · intro u i j
    have hx : HasDerivAt (eqCenterline P F)
        (compressionRatio P F * Real.cos 0 - 0 * Real.sin 0) u :=
      ((hasDerivAt_id u).const_mul (compressionRatio P F)).congr_deriv
        (by simp [Real.cos_zero, Real.sin_zero])
    have hy : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
        (compressionRatio P F * Real.sin 0 + 0 * Real.cos 0) u := by
      simpa [Real.sin_zero, Real.cos_zero] using hasDerivAt_const u (0 : ℝ)
    have hframe := hasDerivAt_se2Frame (x := eqCenterline P F)
      (y := fun _ ↦ 0) (θ := fun _ ↦ 0) hx hy (hasDerivAt_const u 0) i j
    have hvec : ![compressionRatio P F, 0, 0] = eqDeformation P F := rfl
    rwa [hvec] at hframe

/-! ### Section 2: Linearized Operators and Primal Boundary Conditions -/

/-- First-order linearized strain $\mathcal{D}_{E^{(0)}} \xi = \xi' + \mathrm{ad}_{E^{(0)}} \xi$
with components $(x'^{(1)}, y'^{(1)} - \nu\theta^{(1)}, \theta'^{(1)})$ (Eq. (22)). -/
@[expose] noncomputable def linStrain (P : RodConstitutiveParams) (F : ℝ)
    (ξ dξ : Fin 3 → ℝ) : Fin 3 → ℝ := covDeriv (eqDeformation P F) ξ dξ

theorem linStrain_def (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : Fin 3 → ℝ) :
    linStrain P F ξ dξ = covDeriv (eqDeformation P F) ξ dξ := by rfl
@[simp] theorem linStrain_zero (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : Fin 3 → ℝ) :
    linStrain P F ξ dξ 0 = dξ 0 := by rw [linStrain_def, covDeriv_def]; simp
@[simp] theorem linStrain_one (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : Fin 3 → ℝ) :
    linStrain P F ξ dξ 1 = dξ 1 - compressionRatio P F * ξ 2 := by
  rw [linStrain_def, covDeriv_def]; simp [eqDeformation_zero, sub_eq_add_neg]
@[simp] theorem linStrain_two (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : Fin 3 → ℝ) :
    linStrain P F ξ dξ 2 = dξ 2 := by rw [linStrain_def, covDeriv_def]; simp

/-- Pointwise linearized covariant operator $\mathcal{M}\xi = \mathcal{D}^*(K\mathcal{D}\xi) +
\mathrm{ad}^*_{\mathcal{D}\xi}\Sigma^{(0)}$ (Section V, Eq. (20)). -/
noncomputable def linOpM (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  coadDeriv (eqDeformation P F) (stiffOp P (covDeriv (eqDeformation P F) ξ dξ))
    (stiffOp P (covDeriv (eqDeformation P F) dξ d2ξ)) +
    coad (covDeriv (eqDeformation P F) ξ dξ) (eqStress F)

@[simp] theorem linOpM_zero (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℝ) :
    linOpM P F ξ dξ d2ξ 0 = P.k₁ * d2ξ 0 := by
  rw [linOpM, coadDeriv_def, covDeriv_def, covDeriv_def]; simp
@[simp] theorem linOpM_one (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℝ) :
    linOpM P F ξ dξ d2ξ 1 = P.k₂ * d2ξ 1 - (P.k₂ * compressionRatio P F + F) * dξ 2 := by
  rw [linOpM, coadDeriv_def, covDeriv_def, covDeriv_def]; simp [eqDeformation_zero]; ring
@[simp] theorem linOpM_two (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℝ) :
    linOpM P F ξ dξ d2ξ 2 = (P.k₂ * compressionRatio P F + F) * dξ 1 + P.k₃ * d2ξ 2 -
      compressionRatio P F * (P.k₂ * compressionRatio P F + F) * ξ 2 := by
  rw [linOpM, coadDeriv_def, covDeriv_def, covDeriv_def]; simp [eqDeformation_zero]; ring

/-- Explicit $3 \times 3$ matrix differential representation of $\mathcal{M}\xi$ (Eq. (21)). -/
theorem linOpM_eq_matrix_form (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℝ) :
    linOpM P F ξ dξ d2ξ =
      ![P.k₁ * d2ξ 0, P.k₂ * d2ξ 1 - (P.k₂ * compressionRatio P F + F) * dξ 2,
        (P.k₂ * compressionRatio P F + F) * dξ 1 + P.k₃ * d2ξ 2 -
          compressionRatio P F * (P.k₂ * compressionRatio P F + F) * ξ 2] := by
  ext i; fin_cases i <;> dsimp <;> simp

/-- Generator of the linearized dynamics $\mathcal{L}\xi = \Gamma^{-1}\mathcal{M}\xi$
(Section VI, Eq. (28)). -/
noncomputable def linOpL (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℝ) :
    Fin 3 → ℝ := invFricOp P (linOpM P F ξ dξ d2ξ)

@[simp] theorem linOpL_zero (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℝ) :
    linOpL P F ξ dξ d2ξ 0 = (P.k₁ * d2ξ 0) / P.γ₁ := by rw [linOpL, invFricOp_zero, linOpM_zero]
@[simp] theorem linOpL_one (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℝ) :
    linOpL P F ξ dξ d2ξ 1 =
      (P.k₂ * d2ξ 1 - (P.k₂ * compressionRatio P F + F) * dξ 2) / P.γ₂ := by
  rw [linOpL, invFricOp_one, linOpM_one]
@[simp] theorem linOpL_two (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℝ) :
    linOpL P F ξ dξ d2ξ 2 = ((P.k₂ * compressionRatio P F + F) * dξ 1 + P.k₃ * d2ξ 2 -
      compressionRatio P F * (P.k₂ * compressionRatio P F + F) * ξ 2) / P.γ₃ := by
  rw [linOpL, invFricOp_two, linOpM_two]
@[simp] theorem fricOp_linOpL (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℝ) :
    fricOp P (linOpL P F ξ dξ d2ξ) = linOpM P F ξ dξ d2ξ := fricOp_invFricOp P _

/-- Mixed clamped-free linearized boundary conditions $\xi(0) = 0$ and
$\mathcal{D}_{E^{(0)}} \xi(L) = 0$ (Eq. (23)). -/
def SatisfiesPrimalBC (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : ℝ → Fin 3 → ℝ) : Prop :=
  ξ 0 = 0 ∧ linStrain P F (ξ P.L) (dξ P.L) = 0

@[simp] theorem satisfiesPrimalBC_iff (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : ℝ → Fin 3 → ℝ) :
    SatisfiesPrimalBC P F ξ dξ ↔ ξ 0 = 0 ∧ linStrain P F (ξ P.L) (dξ P.L) = 0 := by rfl

theorem satisfiesPrimalBC_iff_components (P : RodConstitutiveParams) (F : ℝ)
    (ξ dξ : ℝ → Fin 3 → ℝ) :
    SatisfiesPrimalBC P F ξ dξ ↔ ξ 0 = 0 ∧ dξ P.L 0 = 0 ∧
      dξ P.L 1 - compressionRatio P F * ξ P.L 2 = 0 ∧ dξ P.L 2 = 0 := by
  rw [satisfiesPrimalBC_iff]
  refine ⟨fun ⟨h0, hL⟩ ↦ ⟨h0, by simpa using congrFun hL 0, by simpa using congrFun hL 1,
    by simpa using congrFun hL 2⟩, fun ⟨h0, hL0, hL1, hL2⟩ ↦ ⟨h0, ?_⟩⟩
  ext i; fin_cases i <;> dsimp
  · simpa only [linStrain_zero] using hL0
  · simpa only [linStrain_one] using hL1
  · simpa only [linStrain_two] using hL2

/-! ### Section 3: Quadratic Timoshenko Energy and Circulatory Decomposition -/

/-- Excess quadratic Timoshenko energy functional $\mathcal{U}_{\mathrm{lin}} =
\frac{1}{2}\int_0^L \langle K\mathcal{D}\xi, \mathcal{D}\xi \rangle\,du$ (Eq. (24)). -/
noncomputable def timoshenkoEnergy (P : RodConstitutiveParams) (F : ℝ)
    (ξ dξ : ℝ → Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in 0..P.L, pairing (stiffOp P (linStrain P F (ξ u) (dξ u)))
    (linStrain P F (ξ u) (dξ u))

/-- Explicit component formula for the quadratic Timoshenko energy (Eq. (24)). -/
theorem timoshenkoEnergy_eq (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : ℝ → Fin 3 → ℝ) :
    timoshenkoEnergy P F ξ dξ = (1 / 2 : ℝ) * ∫ u in 0..P.L,
      (P.k₁ * (dξ u 0) ^ 2 + P.k₂ * (dξ u 1 - compressionRatio P F * ξ u 2) ^ 2 +
        P.k₃ * (dξ u 2) ^ 2) := by
  simp only [timoshenkoEnergy, pairing_def, stiffOp_zero, stiffOp_one, stiffOp_two,
    linStrain_zero, linStrain_one, linStrain_two]; congr 2; ext u; ring

/-- Nonnegativity $\mathcal{U}_{\mathrm{lin}}[\xi] \geq 0$ of the Timoshenko energy. -/
theorem timoshenkoEnergy_nonneg (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : ℝ → Fin 3 → ℝ) :
    0 ≤ timoshenkoEnergy P F ξ dξ := by
  rw [timoshenkoEnergy_eq]
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (le_of_lt P.hL) fun u _ ↦
    by positivity [le_of_lt P.hk₁, le_of_lt P.hk₂, le_of_lt P.hk₃])

/-- Non-variational circulatory force density $f_\alpha = \mathcal{F}(0, -\Pi^{(1)}, h_2^{(1)})$
induced by the terminal follower force (Eq. (25)). -/
@[expose] noncomputable def circulatoryForce (P : RodConstitutiveParams) (F : ℝ)
    (ξ dξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, -F * linStrain P F ξ dξ 2, F * linStrain P F ξ dξ 1]

@[simp] theorem circulatoryForce_zero (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : Fin 3 → ℝ) :
    circulatoryForce P F ξ dξ 0 = 0 := by rfl
theorem circulatoryForce_one (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : Fin 3 → ℝ) :
    circulatoryForce P F ξ dξ 1 = -F * linStrain P F ξ dξ 2 := by rfl
theorem circulatoryForce_two (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : Fin 3 → ℝ) :
    circulatoryForce P F ξ dξ 2 = F * linStrain P F ξ dξ 1 := by rfl
@[simp] theorem circulatoryForce_at_zero_force (P : RodConstitutiveParams) (ξ dξ : Fin 3 → ℝ) :
    circulatoryForce P 0 ξ dξ = 0 := by ext i; fin_cases i <;> simp [circulatoryForce]

/-- Circulatory decomposition $\mathcal{M}\xi = -\delta\mathcal{U}_{\mathrm{lin}}/\delta\xi + f$
(Eq. (25)). -/
theorem linOpM_circulatory_decomp (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℝ) :
    linOpM P F ξ dξ d2ξ = coadDeriv (eqDeformation P F) (stiffOp P (linStrain P F ξ dξ))
      (stiffOp P (covDeriv (eqDeformation P F) dξ d2ξ)) + circulatoryForce P F ξ dξ := by
  rw [linOpM, linStrain_def]; congr 1; ext i; fin_cases i <;> dsimp
  · simp [coad_apply_zero, eqStress_one]
  · rw [coad_apply_one, eqStress_zero, circulatoryForce_one, linStrain_def]; ring
  · rw [coad_apply_two, eqStress_zero, eqStress_one, circulatoryForce_two, linStrain_def]; ring

private lemma hasDerivAt_stiffOp_linStrain {P : RodConstitutiveParams} {F u : ℝ}
    {ξ dξ d2ξ : ℝ → Fin 3 → ℝ} (hξ : ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u)
    (hdξ : ∀ i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u) (i : Fin 3) :
    HasDerivAt (fun s ↦ stiffOp P (linStrain P F (ξ s) (dξ s)) i)
      (stiffOp P (covDeriv (eqDeformation P F) (dξ u) (d2ξ u)) i) u := by
  fin_cases i <;> dsimp
  · simpa [stiffOp_zero, linStrain_zero, covDeriv_def] using (hdξ 0).const_mul P.k₁
  · simpa [stiffOp_one, linStrain_one, covDeriv_def, eqDeformation_zero, sub_eq_add_neg] using
      ((hdξ 1).sub ((hξ 2).const_mul (compressionRatio P F))).const_mul P.k₂
  · simpa [stiffOp_two, linStrain_two, covDeriv_def] using (hdξ 2).const_mul P.k₃

/-- Linearized Timoshenko energy rate identity under $\Gamma\partial_t\xi = \mathcal{M}\xi$
and primal boundary conditions (Section V). -/
theorem timoshenkoEnergy_rate_linearized (P : RodConstitutiveParams) (F : ℝ)
    {ξ dξ d2ξ dtξ dtdξ : ℝ → Fin 3 → ℝ}
    (hξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u)
    (hdξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u)
    (hdtξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dtξ s i) (dtdξ u i) u)
    (hpde : ∀ u ∈ Set.Icc 0 P.L, fricOp P (dtξ u) = linOpM P F (ξ u) (dξ u) (d2ξ u))
    (hbc : SatisfiesPrimalBC P F ξ dξ) (hdt0 : dtξ 0 = 0)
    (hint_diss : IntervalIntegrable (fun u ↦ gammaInner P (dtξ u) (dtξ u))
      MeasureTheory.volume 0 P.L)
    (hint_circ : IntervalIntegrable (fun u ↦ pairing (circulatoryForce P F (ξ u) (dξ u))
      (dtξ u)) MeasureTheory.volume 0 P.L)
    (hint_rate : IntervalIntegrable (fun u ↦ pairing (stiffOp P (linStrain P F (ξ u) (dξ u)))
      (linStrain P F (dtξ u) (dtdξ u))) MeasureTheory.volume 0 P.L) :
    (∫ u in 0..P.L, pairing (stiffOp P (linStrain P F (ξ u) (dξ u)))
      (linStrain P F (dtξ u) (dtdξ u))) =
      -(∫ u in 0..P.L, gammaInner P (dtξ u) (dtξ u)) +
        ∫ u in 0..P.L, pairing (circulatoryForce P F (ξ u) (dξ u)) (dtξ u) := by
  let σ : ℝ → Fin 3 → ℝ := fun u ↦ stiffOp P (linStrain P F (ξ u) (dξ u))
  let dσ : ℝ → Fin 3 → ℝ := fun u ↦ stiffOp P (covDeriv (eqDeformation P F) (dξ u) (d2ξ u))
  have hσ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ σ s i) (dσ u i) u :=
    fun u hu i ↦ hasDerivAt_stiffOp_linStrain (hξ u hu) (hdξ u hu) i
  have hpoint : ∀ u ∈ Set.uIcc 0 P.L,
      pairing (coadDeriv (eqDeformation P F) (σ u) (dσ u)) (dtξ u) +
        pairing (σ u) (covDeriv (eqDeformation P F) (dtξ u) (dtdξ u)) =
      (gammaInner P (dtξ u) (dtξ u) - pairing (circulatoryForce P F (ξ u) (dξ u)) (dtξ u)) +
        pairing (σ u) (linStrain P F (dtξ u) (dtdξ u)) := fun u hu ↦ by
    rw [Set.uIcc_of_le (le_of_lt P.hL)] at hu
    have hcoad : coadDeriv (eqDeformation P F) (σ u) (dσ u) =
        fricOp P (dtξ u) - circulatoryForce P F (ξ u) (dξ u) := by
      rw [hpde u hu, linOpM_circulatory_decomp]; exact (add_sub_cancel_right _ _).symm
    rw [hcoad, ← linStrain_def, gammaInner_def]; simp only [pairing_def, Pi.sub_apply]; ring
  have hint_ibp := (intervalIntegrable_congr (fun u hu ↦
    (hpoint u (Set.uIoc_subset_uIcc hu)).symm)).mp ((hint_diss.sub hint_circ).add hint_rate)
  have hibp := integral_pairing_coadDeriv_add_covDeriv (le_of_lt P.hL) hσ hdtξ hint_ibp
  rw [intervalIntegral.integral_congr hpoint,
    intervalIntegral.integral_add (hint_diss.sub hint_circ) hint_rate,
    intervalIntegral.integral_sub hint_diss hint_circ] at hibp
  have hbdry : pairing (σ P.L) (dtξ P.L) - pairing (σ 0) (dtξ 0) = 0 := by
    have hL0 : linStrain P F (ξ P.L) (dξ P.L) = 0 := (satisfiesPrimalBC_iff P F ξ dξ).mp hbc |>.2
    have hσL : σ P.L = 0 := by dsimp [σ]; rw [hL0]; ext i; fin_cases i <;> simp
    rw [hσL, hdt0]; simp [pairing_def]
  linarith

/-- At zero follower force ($\mathcal{F} = 0$), the linearized dynamics is a pure gradient flow
for the quadratic Timoshenko energy. -/
theorem timoshenkoEnergy_rate_zero_force (P : RodConstitutiveParams)
    {ξ dξ d2ξ dtξ dtdξ : ℝ → Fin 3 → ℝ}
    (hξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u)
    (hdξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u)
    (hdtξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dtξ s i) (dtdξ u i) u)
    (hpde : ∀ u ∈ Set.Icc 0 P.L, fricOp P (dtξ u) = linOpM P 0 (ξ u) (dξ u) (d2ξ u))
    (hbc : SatisfiesPrimalBC P 0 ξ dξ) (hdt0 : dtξ 0 = 0)
    (hint_diss : IntervalIntegrable (fun u ↦ gammaInner P (dtξ u) (dtξ u))
      MeasureTheory.volume 0 P.L)
    (hint_rate : IntervalIntegrable (fun u ↦ pairing (stiffOp P (linStrain P 0 (ξ u) (dξ u)))
      (linStrain P 0 (dtξ u) (dtdξ u))) MeasureTheory.volume 0 P.L) :
    (∫ u in 0..P.L, pairing (stiffOp P (linStrain P 0 (ξ u) (dξ u)))
      (linStrain P 0 (dtξ u) (dtdξ u))) =
      -(∫ u in 0..P.L, gammaInner P (dtξ u) (dtξ u)) := by
  have hcirc_fn : (fun u ↦ pairing (circulatoryForce P 0 (ξ u) (dξ u)) (dtξ u)) = fun _ ↦ 0 :=
    funext fun u ↦ by simp [pairing_def]
  have hint_circ : IntervalIntegrable (fun u ↦ pairing (circulatoryForce P 0 (ξ u) (dξ u))
      (dtξ u)) MeasureTheory.volume 0 P.L := by rw [hcirc_fn]; exact intervalIntegrable_const
  have h := timoshenkoEnergy_rate_linearized P 0 hξ hdξ hdtξ hpde hbc hdt0
    hint_diss hint_circ hint_rate
  rw [hcirc_fn, intervalIntegral.integral_zero] at h; linarith

/-- Nonpositive energy dissipation bound at $\mathcal{F} = 0$ (Lyapunov property). -/
theorem timoshenkoEnergy_rate_zero_force_le (P : RodConstitutiveParams)
    {ξ dξ d2ξ dtξ dtdξ : ℝ → Fin 3 → ℝ}
    (hξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u)
    (hdξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u)
    (hdtξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dtξ s i) (dtdξ u i) u)
    (hpde : ∀ u ∈ Set.Icc 0 P.L, fricOp P (dtξ u) = linOpM P 0 (ξ u) (dξ u) (d2ξ u))
    (hbc : SatisfiesPrimalBC P 0 ξ dξ) (hdt0 : dtξ 0 = 0)
    (hint_diss : IntervalIntegrable (fun u ↦ gammaInner P (dtξ u) (dtξ u))
      MeasureTheory.volume 0 P.L)
    (hint_rate : IntervalIntegrable (fun u ↦ pairing (stiffOp P (linStrain P 0 (ξ u) (dξ u)))
      (linStrain P 0 (dtξ u) (dtdξ u))) MeasureTheory.volume 0 P.L) :
    (∫ u in 0..P.L, pairing (stiffOp P (linStrain P 0 (ξ u) (dξ u)))
      (linStrain P 0 (dtξ u) (dtdξ u))) ≤ 0 := by
  rw [timoshenkoEnergy_rate_zero_force P hξ hdξ hdtξ hpde hbc hdt0 hint_diss hint_rate]
  have hnn : 0 ≤ ∫ u in 0..P.L, gammaInner P (dtξ u) (dtξ u) :=
    intervalIntegral.integral_nonneg (le_of_lt P.hL) fun u _ ↦ gammaInner_nonneg P (dtξ u)
  linarith

/-! ### Section 4: Complex $\Gamma$-Inner Product, Formal Adjoint, and Spectral Properties -/

/-- Complexified stiffness tensor $K = \mathrm{diag}(k_1, k_2, k_3)$ on
$\mathfrak{se}(2)_{\mathbb{C}}$. -/
@[expose] noncomputable def stiffOpC (P : RodConstitutiveParams) (E : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(P.k₁ : ℂ) * E 0, (P.k₂ : ℂ) * E 1, (P.k₃ : ℂ) * E 2]

@[simp] theorem stiffOpC_zero (P : RodConstitutiveParams) (E : Fin 3 → ℂ) :
    stiffOpC P E 0 = (P.k₁ : ℂ) * E 0 := by rfl
@[simp] theorem stiffOpC_one (P : RodConstitutiveParams) (E : Fin 3 → ℂ) :
    stiffOpC P E 1 = (P.k₂ : ℂ) * E 1 := by rfl
@[simp] theorem stiffOpC_two (P : RodConstitutiveParams) (E : Fin 3 → ℂ) :
    stiffOpC P E 2 = (P.k₃ : ℂ) * E 2 := by rfl

/-- Complexified viscous friction tensor $\Gamma = \mathrm{diag}(\gamma_1, \gamma_2, \gamma_3)$ on
$\mathfrak{se}(2)_{\mathbb{C}}$. -/
@[expose] noncomputable def fricOpC (P : RodConstitutiveParams) (V : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(P.γ₁ : ℂ) * V 0, (P.γ₂ : ℂ) * V 1, (P.γ₃ : ℂ) * V 2]

@[simp] theorem fricOpC_zero (P : RodConstitutiveParams) (V : Fin 3 → ℂ) :
    fricOpC P V 0 = (P.γ₁ : ℂ) * V 0 := by rfl
@[simp] theorem fricOpC_one (P : RodConstitutiveParams) (V : Fin 3 → ℂ) :
    fricOpC P V 1 = (P.γ₂ : ℂ) * V 1 := by rfl
@[simp] theorem fricOpC_two (P : RodConstitutiveParams) (V : Fin 3 → ℂ) :
    fricOpC P V 2 = (P.γ₃ : ℂ) * V 2 := by rfl

/-- Complexified inverse friction tensor $\Gamma^{-1} =
\mathrm{diag}(\gamma_1^{-1}, \gamma_2^{-1}, \gamma_3^{-1})$. -/
@[expose] noncomputable def invFricOpC (P : RodConstitutiveParams) (j : Fin 3 → ℂ) :
    Fin 3 → ℂ :=
  ![j 0 / (P.γ₁ : ℂ), j 1 / (P.γ₂ : ℂ), j 2 / (P.γ₃ : ℂ)]

@[simp] theorem invFricOpC_zero (P : RodConstitutiveParams) (j : Fin 3 → ℂ) :
    invFricOpC P j 0 = j 0 / (P.γ₁ : ℂ) := by rfl
@[simp] theorem invFricOpC_one (P : RodConstitutiveParams) (j : Fin 3 → ℂ) :
    invFricOpC P j 1 = j 1 / (P.γ₂ : ℂ) := by rfl
@[simp] theorem invFricOpC_two (P : RodConstitutiveParams) (j : Fin 3 → ℂ) :
    invFricOpC P j 2 = j 2 / (P.γ₃ : ℂ) := by rfl

@[simp] theorem fricOpC_invFricOpC (P : RodConstitutiveParams) (j : Fin 3 → ℂ) :
    fricOpC P (invFricOpC P j) = j := by
  ext i; fin_cases i <;> dsimp
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt P.hγ₁))
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt P.hγ₂))
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt P.hγ₃))

@[simp] theorem invFricOpC_fricOpC (P : RodConstitutiveParams) (V : Fin 3 → ℂ) :
    invFricOpC P (fricOpC P V) = V := by
  ext i; fin_cases i <;> dsimp
  · exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt P.hγ₁))
  · exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt P.hγ₂))
  · exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt P.hγ₃))

/-- Hermitian symmetry $\langle K\psi, \xi \rangle_{\mathbb{C}} =
\langle K\xi, \psi \rangle_{\mathbb{C}}^*$ (Appendix B). -/
theorem pairingC_stiffOpC_symm (P : RodConstitutiveParams) (X Y : Fin 3 → ℂ) :
    pairingC (stiffOpC P X) Y = star (pairingC (stiffOpC P Y) X) := by
  simp only [pairingC_def, stiffOpC_zero, stiffOpC_one, stiffOpC_two, star_add, star_mul,
    star_star, star_ofReal_C]; ring

/-- Hermitian symmetry $\langle \Gamma\psi, \xi \rangle_{\mathbb{C}} =
\langle \Gamma\xi, \psi \rangle_{\mathbb{C}}^*$ (Appendix B). -/
theorem pairingC_fricOpC_symm (P : RodConstitutiveParams) (X Y : Fin 3 → ℂ) :
    pairingC (fricOpC P X) Y = star (pairingC (fricOpC P Y) X) := by
  simp only [pairingC_def, fricOpC_zero, fricOpC_one, fricOpC_two, star_add, star_mul,
    star_star, star_ofReal_C]; ring

private lemma pairingC_diag_self_eq (a b c : ℝ) (X : Fin 3 → ℂ) :
    pairingC ![(a : ℂ) * X 0, (b : ℂ) * X 1, (c : ℂ) * X 2] X =
      ((a * Complex.normSq (X 0) + b * Complex.normSq (X 1) +
        c * Complex.normSq (X 2) : ℝ) : ℂ) := by
  rw [pairingC_def]; simp only [cons3_zero, cons3_one, cons3_two, star_mul, star_ofReal_C]
  have h0 : star (X 0) * (a : ℂ) * X 0 = (a : ℂ) * (Complex.normSq (X 0) : ℂ) := by
    rw [← star_mul_self_C]; ring
  have h1 : star (X 1) * (b : ℂ) * X 1 = (b : ℂ) * (Complex.normSq (X 1) : ℂ) := by
    rw [← star_mul_self_C]; ring
  have h2 : star (X 2) * (c : ℂ) * X 2 = (c : ℂ) * (Complex.normSq (X 2) : ℂ) := by
    rw [← star_mul_self_C]; ring
  rw [h0, h1, h2]; push_cast; ring

private lemma pairingC_fricOpC_self_eq (P : RodConstitutiveParams) (X : Fin 3 → ℂ) :
    pairingC (fricOpC P X) X =
      ((P.γ₁ * Complex.normSq (X 0) + P.γ₂ * Complex.normSq (X 1) +
        P.γ₃ * Complex.normSq (X 2) : ℝ) : ℂ) :=
  pairingC_diag_self_eq P.γ₁ P.γ₂ P.γ₃ X

private lemma pairingC_stiffOpC_self_eq (P : RodConstitutiveParams) (X : Fin 3 → ℂ) :
    pairingC (stiffOpC P X) X =
      ((P.k₁ * Complex.normSq (X 0) + P.k₂ * Complex.normSq (X 1) +
        P.k₃ * Complex.normSq (X 2) : ℝ) : ℂ) :=
  pairingC_diag_self_eq P.k₁ P.k₂ P.k₃ X

/-- Complex $\Gamma$-inner product $(\psi, \xi)_\Gamma =
\int_0^L \langle \Gamma\psi, \xi \rangle_{\mathbb{C}}\,du$ (Eqs. (29) and (55)). -/
noncomputable def gammaInnerC (P : RodConstitutiveParams) (ψ ξ : ℝ → Fin 3 → ℂ) : ℂ :=
  ∫ u in 0..P.L, pairingC (fricOpC P (ψ u)) (ξ u)

/-- Conjugate symmetry $(\psi, \xi)_\Gamma = (\xi, \psi)_\Gamma^*$ (Appendix B). -/
theorem gammaInnerC_conj_symm (P : RodConstitutiveParams) (ψ ξ : ℝ → Fin 3 → ℂ) :
    gammaInnerC P ψ ξ = star (gammaInnerC P ξ ψ) := by
  simp only [gammaInnerC]
  have hpt : (fun u ↦ pairingC (fricOpC P (ψ u)) (ξ u)) =
      fun u ↦ starRingEnd ℂ (pairingC (fricOpC P (ξ u)) (ψ u)) :=
    funext fun u ↦ pairingC_fricOpC_symm P (ψ u) (ξ u)
  rw [hpt, intervalIntegral.intervalIntegral_conj]; rfl

/-- Right $\mathbb{C}$-linearity of the $\Gamma$-inner product. -/
theorem gammaInnerC_smul_right (P : RodConstitutiveParams) (c : ℂ) (ψ ξ : ℝ → Fin 3 → ℂ) :
    gammaInnerC P ψ (fun u ↦ c • ξ u) = c * gammaInnerC P ψ ξ := by
  simp only [gammaInnerC]
  have hpt : (fun u ↦ pairingC (fricOpC P (ψ u)) (c • ξ u)) =
      fun u ↦ c * pairingC (fricOpC P (ψ u)) (ξ u) := by
    ext u; simp only [pairingC_def, Pi.smul_apply, smul_eq_mul]; ring
  rw [hpt, intervalIntegral.integral_const_mul]

/-- Positivity $(\xi, \xi)_\Gamma \in [0, \infty)$ (Section VI & Appendix B). -/
theorem gammaInnerC_self_nonneg (P : RodConstitutiveParams) (ξ : ℝ → Fin 3 → ℂ) :
    0 ≤ (gammaInnerC P ξ ξ).re ∧ (gammaInnerC P ξ ξ).im = 0 := by
  let g : ℝ → ℝ := fun u ↦ P.γ₁ * Complex.normSq (ξ u 0) +
    P.γ₂ * Complex.normSq (ξ u 1) + P.γ₃ * Complex.normSq (ξ u 2)
  have hpt : (fun u ↦ pairingC (fricOpC P (ξ u)) (ξ u)) = fun u ↦ (g u : ℂ) :=
    funext fun u ↦ pairingC_fricOpC_self_eq P (ξ u)
  rw [gammaInnerC, hpt]
  by_cases hint : IntervalIntegrable (fun u ↦ (g u : ℂ)) MeasureTheory.volume 0 P.L
  · have hre := intervalIntegral.intervalIntegral_re hint
    have him := intervalIntegral.intervalIntegral_im hint
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re,
      Complex.ofReal_im, intervalIntegral.integral_zero] at hre him
    refine ⟨?_, him.symm⟩
    rw [← hre]
    exact intervalIntegral.integral_nonneg (le_of_lt P.hL) fun u _ ↦ by
      positivity [le_of_lt P.hγ₁, le_of_lt P.hγ₂, le_of_lt P.hγ₃,
        Complex.normSq_nonneg (ξ u 0), Complex.normSq_nonneg (ξ u 1),
        Complex.normSq_nonneg (ξ u 2)]
  · rw [intervalIntegral.integral_undef hint]; simp

/-- Definiteness of `gammaInnerC` on continuous functions on $[0, L]$. -/
theorem gammaInnerC_eq_zero_iff (P : RodConstitutiveParams) {ξ : ℝ → Fin 3 → ℂ}
    (hcont : ContinuousOn ξ (Set.Icc 0 P.L)) :
    gammaInnerC P ξ ξ = 0 ↔ ∀ u ∈ Set.Icc 0 P.L, ξ u = 0 := by
  let g : ℝ → ℝ := fun u ↦ P.γ₁ * Complex.normSq (ξ u 0) +
    P.γ₂ * Complex.normSq (ξ u 1) + P.γ₃ * Complex.normSq (ξ u 2)
  have hpt : (fun u ↦ pairingC (fricOpC P (ξ u)) (ξ u)) = fun u ↦ (g u : ℂ) :=
    funext fun u ↦ pairingC_fricOpC_self_eq P (ξ u)
  constructor
  · intro h0
    have hintC : IntervalIntegrable (fun s ↦ (g s : ℂ)) MeasureTheory.volume 0 P.L :=
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_normSq_sum hcont)).intervalIntegrable_of_Icc (le_of_lt P.hL)
    rw [gammaInnerC, hpt] at h0
    have hre := intervalIntegral.intervalIntegral_re hintC
    simp only [RCLike.re_to_complex, Complex.ofReal_re, h0, Complex.zero_re] at hre
    exact forall_eq_zero_of_integral_diag_normSq_eq_zero P.hγ₁ P.hγ₂ P.hγ₃ P.hL hcont hre
  · intro hz
    rw [gammaInnerC, hpt]
    have hcongr : ∀ s ∈ Set.uIcc 0 P.L, (g s : ℂ) = 0 := fun s hs ↦ by
      rw [Set.uIcc_of_le (le_of_lt P.hL)] at hs; simp [g, hz s hs]
    rw [intervalIntegral.integral_congr hcongr]; simp

/-- Complexified linearized covariant derivative $\mathcal{D}_{E^{(0)}} \xi$ on
$\mathfrak{se}(2)_{\mathbb{C}}$. -/
@[expose] noncomputable def linStrainC (P : RodConstitutiveParams) (F : ℝ)
    (ξ dξ : Fin 3 → ℂ) : Fin 3 → ℂ :=
  dξ + adC (fun i ↦ (eqDeformation P F i : ℂ)) ξ

@[simp] theorem linStrainC_zero (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : Fin 3 → ℂ) :
    linStrainC P F ξ dξ 0 = dξ 0 := by rw [linStrainC]; simp [adC_zero]
@[simp] theorem linStrainC_one (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : Fin 3 → ℂ) :
    linStrainC P F ξ dξ 1 = dξ 1 - (compressionRatio P F : ℂ) * ξ 2 := by
  rw [linStrainC]; simp [adC_one, eqDeformation_zero, sub_eq_add_neg]
@[simp] theorem linStrainC_two (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : Fin 3 → ℂ) :
    linStrainC P F ξ dξ 2 = dξ 2 := by rw [linStrainC]; simp [adC_two]

/-- Complexified covariant operator $\mathcal{M}\xi = \mathcal{D}^*(K\mathcal{D}\xi) +
\mathrm{ad}^*_{\mathcal{D}\xi}\Sigma^{(0)}$ on $\mathfrak{se}(2)_{\mathbb{C}}$
(Appendix B, Eq. (56)). -/
noncomputable def linOpMC (P : RodConstitutiveParams) (F : ℝ)
    (ξ dξ d2ξ : Fin 3 → ℂ) : Fin 3 → ℂ :=
  (stiffOpC P (linStrainC P F dξ d2ξ) +
    coadC (fun i ↦ (eqDeformation P F i : ℂ)) (stiffOpC P (linStrainC P F ξ dξ))) +
    coadC (linStrainC P F ξ dξ) (fun i ↦ (eqStress F i : ℂ))

@[simp] theorem linOpMC_zero (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℂ) :
    linOpMC P F ξ dξ d2ξ 0 = (P.k₁ : ℂ) * d2ξ 0 := by rw [linOpMC]; simp [coadC_zero]

@[simp] theorem linOpMC_one (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℂ) :
    linOpMC P F ξ dξ d2ξ 1 =
      (P.k₂ : ℂ) * d2ξ 1 - ((P.k₂ * compressionRatio P F + F : ℝ) : ℂ) * dξ 2 := by
  rw [linOpMC]
  simp only [Pi.add_apply, stiffOpC_one, linStrainC_one, linStrainC_two, coadC_one,
    eqDeformation_two, eqStress_zero, Complex.ofReal_zero, zero_mul, add_zero]
  push_cast; ring

@[simp] theorem linOpMC_two (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℂ) :
    linOpMC P F ξ dξ d2ξ 2 =
      ((P.k₂ * compressionRatio P F + F : ℝ) : ℂ) * dξ 1 + (P.k₃ : ℂ) * d2ξ 2 -
        ((compressionRatio P F * (P.k₂ * compressionRatio P F + F) : ℝ) : ℂ) * ξ 2 := by
  rw [linOpMC]
  simp only [Pi.add_apply, stiffOpC_two, stiffOpC_one, linStrainC_two, linStrainC_one,
    linStrainC_zero, coadC_two, eqDeformation_one, eqDeformation_zero, eqStress_zero,
    eqStress_one, Complex.ofReal_zero, zero_mul, neg_zero, mul_zero, add_zero]
  push_cast; ring

/-- Explicit $3 \times 3$ matrix differential representation of complexified $\mathcal{M}\xi$. -/
theorem linOpMC_eq_matrix_form (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℂ) :
    linOpMC P F ξ dξ d2ξ =
      ![(P.k₁ : ℂ) * d2ξ 0,
        (P.k₂ : ℂ) * d2ξ 1 - ((P.k₂ * compressionRatio P F + F : ℝ) : ℂ) * dξ 2,
        ((P.k₂ * compressionRatio P F + F : ℝ) : ℂ) * dξ 1 + (P.k₃ : ℂ) * d2ξ 2 -
          ((compressionRatio P F * (P.k₂ * compressionRatio P F + F) : ℝ) : ℂ) * ξ 2] := by
  ext i; fin_cases i <;> dsimp <;> simp

/-- Complexified dynamical generator $\mathcal{L} = \Gamma^{-1}\mathcal{M}$
(Eqs. (28) and (56)). -/
noncomputable def linOpLC (P : RodConstitutiveParams) (F : ℝ)
    (ξ dξ d2ξ : Fin 3 → ℂ) : Fin 3 → ℂ :=
  invFricOpC P (linOpMC P F ξ dξ d2ξ)

@[simp] theorem linOpLC_zero (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℂ) :
    linOpLC P F ξ dξ d2ξ 0 = ((P.k₁ : ℂ) * d2ξ 0) / (P.γ₁ : ℂ) := by
  rw [linOpLC, invFricOpC_zero, linOpMC_zero]
@[simp] theorem linOpLC_one (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℂ) :
    linOpLC P F ξ dξ d2ξ 1 =
      ((P.k₂ : ℂ) * d2ξ 1 - ((P.k₂ * compressionRatio P F + F : ℝ) : ℂ) * dξ 2) /
        (P.γ₂ : ℂ) := by rw [linOpLC, invFricOpC_one, linOpMC_one]
@[simp] theorem linOpLC_two (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℂ) :
    linOpLC P F ξ dξ d2ξ 2 =
      (((P.k₂ * compressionRatio P F + F : ℝ) : ℂ) * dξ 1 + (P.k₃ : ℂ) * d2ξ 2 -
        ((compressionRatio P F * (P.k₂ * compressionRatio P F + F) : ℝ) : ℂ) * ξ 2) /
        (P.γ₃ : ℂ) := by rw [linOpLC, invFricOpC_two, linOpMC_two]
@[simp] theorem fricOpC_linOpLC (P : RodConstitutiveParams) (F : ℝ) (ξ dξ d2ξ : Fin 3 → ℂ) :
    fricOpC P (linOpLC P F ξ dξ d2ξ) = linOpMC P F ξ dξ d2ξ := fricOpC_invFricOpC P _

/-- Primal boundary conditions for complex perturbations: $\xi(0) = 0$ and
$\mathcal{D}_{E^{(0)}}\xi(L) = 0$ (Appendix B, Eq. (60)). -/
def SatisfiesPrimalBCC (P : RodConstitutiveParams) (F : ℝ) (ξ dξ : ℝ → Fin 3 → ℂ) : Prop :=
  ξ 0 = 0 ∧ linStrainC P F (ξ P.L) (dξ P.L) = 0

@[simp] theorem satisfiesPrimalBCC_iff (P : RodConstitutiveParams) (F : ℝ)
    (ξ dξ : ℝ → Fin 3 → ℂ) :
    SatisfiesPrimalBCC P F ξ dξ ↔ ξ 0 = 0 ∧ linStrainC P F (ξ P.L) (dξ P.L) = 0 := by rfl

/-- Adjoint boundary conditions for $\mathcal{L}^\dagger$: $\psi(0) = 0$ and
$(K\mathcal{D}\psi + \mathrm{ad}^*_\psi \Sigma^{(0)})|_{u=L} = 0$ (Appendix B, Eq. (61)). -/
def SatisfiesAdjointBCC (P : RodConstitutiveParams) (F : ℝ) (ψ dψ : ℝ → Fin 3 → ℂ) : Prop :=
  ψ 0 = 0 ∧
    stiffOpC P (linStrainC P F (ψ P.L) (dψ P.L)) +
      coadC (ψ P.L) (fun i ↦ (eqStress F i : ℂ)) = 0

@[simp] theorem satisfiesAdjointBCC_iff (P : RodConstitutiveParams) (F : ℝ)
    (ψ dψ : ℝ → Fin 3 → ℂ) :
    SatisfiesAdjointBCC P F ψ dψ ↔ ψ 0 = 0 ∧
      stiffOpC P (linStrainC P F (ψ P.L) (dψ P.L)) +
        coadC (ψ P.L) (fun i ↦ (eqStress F i : ℂ)) = 0 := by rfl

private lemma hasDerivAt_stiffOpC_linStrainC {P : RodConstitutiveParams} {F u : ℝ}
    {ξ dξ d2ξ : ℝ → Fin 3 → ℂ}
    (hξ : ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u)
    (hdξ : ∀ i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u) (i : Fin 3) :
    HasDerivAt (fun s ↦ stiffOpC P (linStrainC P F (ξ s) (dξ s)) i)
      (stiffOpC P (linStrainC P F (dξ u) (d2ξ u)) i) u := by
  fin_cases i <;> dsimp
  · simpa [stiffOpC_zero, linStrainC_zero] using (hdξ 0).const_mul (P.k₁ : ℂ)
  · simpa [stiffOpC_one, linStrainC_one] using
      ((hdξ 1).sub ((hξ 2).const_mul (compressionRatio P F : ℂ))).const_mul (P.k₂ : ℂ)
  · simpa [stiffOpC_two, linStrainC_two] using (hdξ 2).const_mul (P.k₃ : ℂ)

private lemma hasDerivAt_stiffOpC_plus_coadC {P : RodConstitutiveParams} {F u : ℝ}
    {ψ dψ d2ψ : ℝ → Fin 3 → ℂ}
    (hψ : ∀ i, HasDerivAt (fun s ↦ ψ s i) (dψ u i) u)
    (hdψ : ∀ i, HasDerivAt (fun s ↦ dψ s i) (d2ψ u i) u) (i : Fin 3) :
    HasDerivAt
      (fun s ↦ (stiffOpC P (linStrainC P F (ψ s) (dψ s)) +
        coadC (ψ s) (fun j ↦ (eqStress F j : ℂ))) i)
      ((stiffOpC P (linStrainC P F (dψ u) (d2ψ u)) +
        coadC (dψ u) (fun j ↦ (eqStress F j : ℂ))) i) u := by
  refine (hasDerivAt_stiffOpC_linStrainC (P := P) (F := F) hψ hdψ i).add ?_
  fin_cases i <;> dsimp
  · simpa [coadC_zero] using hasDerivAt_const u (0 : ℂ)
  · simpa [coadC_one, eqStress_zero] using ((hψ 2).mul_const (-F : ℂ))
  · simpa [coadC_two, eqStress_zero, eqStress_one] using ((hψ 1).mul_const (F : ℂ))

/-- Full formal-adjoint integration-by-parts identity for $\mathcal{L}$ on $[0, L]$
(Appendix B, Eq. (58)). -/
theorem linOpLC_adjoint_identity (P : RodConstitutiveParams) (F : ℝ)
    {ξ dξ d2ξ ψ dψ d2ψ : ℝ → Fin 3 → ℂ}
    (hξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u)
    (hdξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u)
    (hψ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ψ s i) (dψ u i) u)
    (hdψ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dψ s i) (d2ψ u i) u)
    (hint_lhs : IntervalIntegrable
      (fun u ↦ pairingC (fricOpC P (ψ u)) (linOpLC P F (ξ u) (dξ u) (d2ξ u)))
      MeasureTheory.volume 0 P.L)
    (hint_rhs : IntervalIntegrable
      (fun u ↦ pairingC (fricOpC P (linOpLC P F (ψ u) (dψ u) (d2ψ u))) (ξ u))
      MeasureTheory.volume 0 P.L) :
    gammaInnerC P ψ (fun u ↦ linOpLC P F (ξ u) (dξ u) (d2ξ u)) =
      (star (pairingC (stiffOpC P (linStrainC P F (ξ P.L) (dξ P.L))) (ψ P.L)) -
        star (pairingC (stiffOpC P (linStrainC P F (ξ 0) (dξ 0))) (ψ 0))) -
      (pairingC (stiffOpC P (linStrainC P F (ψ P.L) (dψ P.L)) +
          coadC (ψ P.L) (fun i ↦ (eqStress F i : ℂ))) (ξ P.L) -
        pairingC (stiffOpC P (linStrainC P F (ψ 0) (dψ 0)) +
          coadC (ψ 0) (fun i ↦ (eqStress F i : ℂ))) (ξ 0)) +
      gammaInnerC P (fun u ↦ linOpLC P F (ψ u) (dψ u) (d2ψ u)) ξ := by
  let G : ℝ → ℂ := fun u ↦
    star (pairingC (stiffOpC P (linStrainC P F (ξ u) (dξ u))) (ψ u)) -
      pairingC (stiffOpC P (linStrainC P F (ψ u) (dψ u)) +
        coadC (ψ u) (fun i ↦ (eqStress F i : ℂ))) (ξ u)
  have hderiv : ∀ u ∈ Set.uIcc 0 P.L, HasDerivAt G
      (pairingC (fricOpC P (ψ u)) (linOpLC P F (ξ u) (dξ u) (d2ξ u)) -
        pairingC (fricOpC P (linOpLC P F (ψ u) (dψ u) (d2ψ u))) (ξ u)) u := fun u hu ↦ by
    rw [Set.uIcc_of_le (le_of_lt P.hL)] at hu
    have hG1 := hasDerivAt_star_of_hasDerivAt (hasDerivAt_pairingC_covDeriv (E := eqDeformation P F)
      (hasDerivAt_stiffOpC_linStrainC (P := P) (F := F) (hξ u hu) (hdξ u hu)) (hψ u hu))
    have hG2 := hasDerivAt_pairingC_covDeriv (E := eqDeformation P F)
      (hasDerivAt_stiffOpC_plus_coadC (P := P) (F := F) (hψ u hu) (hdψ u hu)) (hξ u hu)
    refine (hG1.sub hG2).congr_deriv ?_
    rw [pairingC_fricOpC_symm, fricOpC_linOpLC, fricOpC_linOpLC]
    simp only [pairingC_def, adC_zero, adC_one, adC_two, coadC_zero, coadC_one, coadC_two,
      linOpMC_zero, linOpMC_one, linOpMC_two, stiffOpC_zero, stiffOpC_one, stiffOpC_two,
      linStrainC_zero, linStrainC_one, linStrainC_two, Pi.add_apply, eqDeformation_zero,
      eqDeformation_one, eqDeformation_two, eqStress_zero, eqStress_one,
      star_add, star_sub, star_mul, star_neg, star_zero, star_star, star_ofReal_C]
    push_cast; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_lhs.sub hint_rhs)
  rw [intervalIntegral.integral_sub hint_lhs hint_rhs] at hftc
  change gammaInnerC P ψ (fun u ↦ linOpLC P F (ξ u) (dξ u) (d2ξ u)) -
      gammaInnerC P (fun u ↦ linOpLC P F (ψ u) (dψ u) (d2ψ u)) ξ = G P.L - G 0 at hftc
  dsimp only [G] at hftc; linear_combination hftc

/-- Vanishing of the boundary terms under primal BCs for $\xi$ and adjoint BCs for $\psi$:
$(\psi, \mathcal{L}\xi)_\Gamma = (\mathcal{L}^\dagger\psi, \xi)_\Gamma$ (Appendix B). -/
theorem linOpLC_adjoint_vanish_under_BCs (P : RodConstitutiveParams) (F : ℝ)
    {ξ dξ d2ξ ψ dψ d2ψ : ℝ → Fin 3 → ℂ}
    (hξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u)
    (hdξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u)
    (hψ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ψ s i) (dψ u i) u)
    (hdψ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dψ s i) (d2ψ u i) u)
    (hξbc : SatisfiesPrimalBCC P F ξ dξ) (hψbc : SatisfiesAdjointBCC P F ψ dψ)
    (hint_lhs : IntervalIntegrable
      (fun u ↦ pairingC (fricOpC P (ψ u)) (linOpLC P F (ξ u) (dξ u) (d2ξ u)))
      MeasureTheory.volume 0 P.L)
    (hint_rhs : IntervalIntegrable
      (fun u ↦ pairingC (fricOpC P (linOpLC P F (ψ u) (dψ u) (d2ψ u))) (ξ u))
      MeasureTheory.volume 0 P.L) :
    gammaInnerC P ψ (fun u ↦ linOpLC P F (ξ u) (dξ u) (d2ξ u)) =
      gammaInnerC P (fun u ↦ linOpLC P F (ψ u) (dψ u) (d2ψ u)) ξ := by
  have hibp := linOpLC_adjoint_identity P F hξ hdξ hψ hdψ hint_lhs hint_rhs
  obtain ⟨hξ0, hξL⟩ := (satisfiesPrimalBCC_iff P F ξ dξ).mp hξbc
  obtain ⟨hψ0, hψL⟩ := (satisfiesAdjointBCC_iff P F ψ dψ).mp hψbc
  simp only [hξL, hψ0, hψL, hξ0, pairingC_def, stiffOpC_zero, stiffOpC_one, stiffOpC_two,
    Pi.zero_apply, mul_zero, star_zero, zero_mul, add_zero, sub_zero] at hibp
  simpa using hibp

/-- At zero follower force ($\mathcal{F} = 0$), adjoint and primal BCs coincide (Appendix B). -/
theorem primal_iff_adjoint_zero_force (P : RodConstitutiveParams) (ψ dψ : ℝ → Fin 3 → ℂ) :
    SatisfiesAdjointBCC P 0 ψ dψ ↔ SatisfiesPrimalBCC P 0 ψ dψ := by
  rw [satisfiesAdjointBCC_iff, satisfiesPrimalBCC_iff]
  have hcoad : coadC (ψ P.L) (fun i ↦ (eqStress 0 i : ℂ)) = 0 := by
    ext i; fin_cases i <;> simp [coadC_zero, coadC_one, coadC_two]
  rw [hcoad, add_zero]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ext i; fin_cases i <;> simp⟩
  ext i; fin_cases i <;> dsimp
  · exact (mul_eq_zero.mp (by simpa using congrFun h 0)).resolve_left
      (Complex.ofReal_ne_zero.mpr (ne_of_gt P.hk₁))
  · exact (mul_eq_zero.mp (by simpa using congrFun h 1)).resolve_left
      (Complex.ofReal_ne_zero.mpr (ne_of_gt P.hk₂))
  · exact (mul_eq_zero.mp (by simpa using congrFun h 2)).resolve_left
      (Complex.ofReal_ne_zero.mpr (ne_of_gt P.hk₃))

/-- Hermiticity of $\mathcal{L}$ at zero follower force ($\mathcal{F} = 0$) on perturbations
satisfying the primal boundary conditions (Section VI & Appendix B). -/
theorem linOpLC_hermitian_zero_force (P : RodConstitutiveParams)
    {ξ dξ d2ξ ψ dψ d2ψ : ℝ → Fin 3 → ℂ}
    (hξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u)
    (hdξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u)
    (hψ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ψ s i) (dψ u i) u)
    (hdψ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dψ s i) (d2ψ u i) u)
    (hξbc : SatisfiesPrimalBCC P 0 ξ dξ) (hψbc : SatisfiesPrimalBCC P 0 ψ dψ)
    (hint_lhs : IntervalIntegrable
      (fun u ↦ pairingC (fricOpC P (ψ u)) (linOpLC P 0 (ξ u) (dξ u) (d2ξ u)))
      MeasureTheory.volume 0 P.L)
    (hint_rhs : IntervalIntegrable
      (fun u ↦ pairingC (fricOpC P (linOpLC P 0 (ψ u) (dψ u) (d2ψ u))) (ξ u))
      MeasureTheory.volume 0 P.L) :
    gammaInnerC P ψ (fun u ↦ linOpLC P 0 (ξ u) (dξ u) (d2ξ u)) =
      gammaInnerC P (fun u ↦ linOpLC P 0 (ψ u) (dψ u) (d2ψ u)) ξ :=
  linOpLC_adjoint_vanish_under_BCs P 0 hξ hdξ hψ hdψ hξbc
    ((primal_iff_adjoint_zero_force P ψ dψ).mpr hψbc) hint_lhs hint_rhs

private lemma continuousOn_linStrainC {P : RodConstitutiveParams} {F : ℝ}
    {ξ dξ : ℝ → Fin 3 → ℂ} (hξ : ContinuousOn ξ (Set.Icc 0 P.L))
    (hdξ : ContinuousOn dξ (Set.Icc 0 P.L)) :
    ContinuousOn (fun u ↦ linStrainC P F (ξ u) (dξ u)) (Set.Icc 0 P.L) := by
  have h0 : ContinuousOn (fun u ↦ linStrainC P F (ξ u) (dξ u) 0) (Set.Icc 0 P.L) := by
    simp only [linStrainC_zero]; exact continuousOn_pi.mp hdξ 0
  have h1 : ContinuousOn (fun u ↦ linStrainC P F (ξ u) (dξ u) 1) (Set.Icc 0 P.L) := by
    have ht : ContinuousOn (fun u ↦ dξ u 1 - (compressionRatio P F : ℂ) * ξ u 2)
        (Set.Icc 0 P.L) :=
      (continuousOn_pi.mp hdξ 1).sub
        ((continuousOn_const (c := (compressionRatio P F : ℂ))).mul (continuousOn_pi.mp hξ 2))
    simpa only [linStrainC_one] using ht
  have h2 : ContinuousOn (fun u ↦ linStrainC P F (ξ u) (dξ u) 2) (Set.Icc 0 P.L) := by
    simp only [linStrainC_two]; exact continuousOn_pi.mp hdξ 2
  rw [continuousOn_pi]; intro i; fin_cases i <;> [exact h0; exact h1; exact h2]

private lemma stiffEnergyC_re_eq {P : RodConstitutiveParams} {F : ℝ}
    {ξ dξ : ℝ → Fin 3 → ℂ} (hξ : ContinuousOn ξ (Set.Icc 0 P.L))
    (hdξ : ContinuousOn dξ (Set.Icc 0 P.L)) :
    (∫ u in 0..P.L, pairingC (stiffOpC P (linStrainC P F (ξ u) (dξ u)))
      (linStrainC P F (ξ u) (dξ u))) =
      Complex.ofReal (∫ u in 0..P.L, P.k₁ * Complex.normSq (linStrainC P F (ξ u) (dξ u) 0) +
        P.k₂ * Complex.normSq (linStrainC P F (ξ u) (dξ u) 1) +
        P.k₃ * Complex.normSq (linStrainC P F (ξ u) (dξ u) 2)) := by
  let e : ℝ → ℝ := fun u ↦ P.k₁ * Complex.normSq (linStrainC P F (ξ u) (dξ u) 0) +
    P.k₂ * Complex.normSq (linStrainC P F (ξ u) (dξ u) 1) +
    P.k₃ * Complex.normSq (linStrainC P F (ξ u) (dξ u) 2)
  have hpt : (fun u ↦ pairingC (stiffOpC P (linStrainC P F (ξ u) (dξ u)))
      (linStrainC P F (ξ u) (dξ u))) = fun u ↦ (e u : ℂ) :=
    funext fun u ↦ pairingC_stiffOpC_self_eq P _
  have hint_e : IntervalIntegrable (fun u ↦ (e u : ℂ)) MeasureTheory.volume 0 P.L :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_normSq_sum (continuousOn_linStrainC hξ hdξ))).intervalIntegrable_of_Icc
        (le_of_lt P.hL)
  have hre := intervalIntegral.intervalIntegral_re hint_e
  have him := intervalIntegral.intervalIntegral_im hint_e
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re,
    Complex.ofReal_im, intervalIntegral.integral_zero] at hre him
  rw [hpt]; exact Complex.ext (by simpa [e] using hre.symm) (by simpa using him.symm)

/-- Negative semi-definiteness identity at zero follower force ($\mathcal{F} = 0$)
(Appendix B, Eq. (62)). -/
theorem linOpLC_neg_semidef_zero_force (P : RodConstitutiveParams) {ξ dξ d2ξ : ℝ → Fin 3 → ℂ}
    (hξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u)
    (hdξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u)
    (hξbc : SatisfiesPrimalBCC P 0 ξ dξ)
    (hint : IntervalIntegrable
      (fun u ↦ pairingC (fricOpC P (ξ u)) (linOpLC P 0 (ξ u) (dξ u) (d2ξ u)))
      MeasureTheory.volume 0 P.L) :
    gammaInnerC P ξ (fun u ↦ linOpLC P 0 (ξ u) (dξ u) (d2ξ u)) =
      -(∫ u in 0..P.L, pairingC (stiffOpC P (linStrainC P 0 (ξ u) (dξ u)))
        (linStrainC P 0 (ξ u) (dξ u))) ∧
      (gammaInnerC P ξ (fun u ↦ linOpLC P 0 (ξ u) (dξ u) (d2ξ u))).re ≤ 0 ∧
      (gammaInnerC P ξ (fun u ↦ linOpLC P 0 (ξ u) (dξ u) (d2ξ u))).im = 0 := by
  let H : ℝ → ℂ := fun u ↦ star (pairingC (stiffOpC P (linStrainC P 0 (ξ u) (dξ u))) (ξ u))
  have hderiv : ∀ u ∈ Set.uIcc 0 P.L, HasDerivAt H
      (pairingC (fricOpC P (ξ u)) (linOpLC P 0 (ξ u) (dξ u) (d2ξ u)) +
        pairingC (stiffOpC P (linStrainC P 0 (ξ u) (dξ u))) (linStrainC P 0 (ξ u) (dξ u))) u := by
    intro u hu; rw [Set.uIcc_of_le (le_of_lt P.hL)] at hu
    refine (hasDerivAt_star_of_hasDerivAt (hasDerivAt_pairingC_covDeriv (E := eqDeformation P 0)
      (hasDerivAt_stiffOpC_linStrainC (P := P) (F := 0) (hξ u hu) (hdξ u hu))
      (hξ u hu))).congr_deriv ?_
    rw [pairingC_fricOpC_symm, fricOpC_linOpLC]
    simp only [pairingC_def, adC_zero, adC_one, adC_two, coadC_zero, coadC_one, coadC_two,
      linOpMC_zero, linOpMC_one, linOpMC_two, stiffOpC_zero, stiffOpC_one, stiffOpC_two,
      linStrainC_zero, linStrainC_one, linStrainC_two, Pi.add_apply, eqDeformation_zero,
      eqDeformation_one, eqDeformation_two, star_add, star_sub, star_mul, star_neg,
      star_zero, star_star, star_ofReal_C]
    push_cast; ring
  have hξ_cont := continuousOn_pi_of_hasDerivAt hξ
  have hdξ_cont := continuousOn_pi_of_hasDerivAt hdξ
  have hint_en : IntervalIntegrable
      (fun u ↦ pairingC (stiffOpC P (linStrainC P 0 (ξ u) (dξ u)))
        (linStrainC P 0 (ξ u) (dξ u))) MeasureTheory.volume 0 P.L := by
    rw [funext fun u ↦ pairingC_stiffOpC_self_eq P _]
    exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_normSq_sum
      (continuousOn_linStrainC hξ_cont hdξ_cont))).intervalIntegrable_of_Icc (le_of_lt P.hL)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.add hint_en)
  rw [intervalIntegral.integral_add hint hint_en] at hftc
  obtain ⟨hξ0, hξL⟩ := (satisfiesPrimalBCC_iff P 0 ξ dξ).mp hξbc
  have hHL : H P.L = 0 := by dsimp only [H]; rw [hξL]; simp [pairingC_def]
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [hξ0]; simp [pairingC_def]
  rw [hHL, hH0, sub_zero] at hftc
  have hid : gammaInnerC P ξ (fun u ↦ linOpLC P 0 (ξ u) (dξ u) (d2ξ u)) =
      -(∫ u in 0..P.L, pairingC (stiffOpC P (linStrainC P 0 (ξ u) (dξ u)))
        (linStrainC P 0 (ξ u) (dξ u))) := eq_neg_of_add_eq_zero_left hftc
  have hstiff := stiffEnergyC_re_eq (P := P) (F := 0) hξ_cont hdξ_cont
  refine ⟨hid, ?_, ?_⟩
  · rw [hid, hstiff, Complex.neg_re, Complex.ofReal_re, neg_nonpos]
    exact intervalIntegral.integral_nonneg (le_of_lt P.hL) fun u _ ↦
      add_nonneg (add_nonneg (mul_nonneg (le_of_lt P.hk₁) (Complex.normSq_nonneg _))
        (mul_nonneg (le_of_lt P.hk₂) (Complex.normSq_nonneg _)))
        (mul_nonneg (le_of_lt P.hk₃) (Complex.normSq_nonneg _))
  · rw [hid, hstiff, Complex.neg_im, Complex.ofReal_im, neg_zero]

private lemma eq_zero_of_linStrainC_eq_zero {P : RodConstitutiveParams} {F : ℝ}
    {ξ dξ : ℝ → Fin 3 → ℂ}
    (hξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u)
    (hξ0 : ξ 0 = 0) (hD0 : ∀ u ∈ Set.Icc 0 P.L, linStrainC P F (ξ u) (dξ u) = 0) :
    ∀ u ∈ Set.Icc 0 P.L, ξ u = 0 := by
  have hconst : ∀ (i : Fin 3), (∀ s ∈ Set.Icc 0 P.L, dξ s i = 0) →
      ∀ u ∈ Set.Icc 0 P.L, ξ u i = 0 := fun i hdz u hu ↦ by
    have hd : ∀ s ∈ Set.uIcc 0 u, HasDerivAt (fun t ↦ ξ t i) 0 s := fun s hs ↦ by
      rw [Set.uIcc_of_le hu.1] at hs
      have hsI : s ∈ Set.Icc 0 P.L := ⟨hs.1, le_trans hs.2 hu.2⟩
      simpa [hdz s hsI] using hξ s hsI i
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, congrFun hξ0 i, Pi.zero_apply, sub_zero] at hftc
    exact hftc.symm
  have h2 := hconst 2 (fun s hs ↦ by simpa [linStrainC_two] using congrFun (hD0 s hs) 2)
  have h1 := hconst 1 fun s hs ↦ by
    simpa [linStrainC_one, h2 s hs] using congrFun (hD0 s hs) 1
  have h0 := hconst 0 (fun s hs ↦ by simpa [linStrainC_zero] using congrFun (hD0 s hs) 0)
  intro u hu; ext i; fin_cases i <;> dsimp <;> [exact h0 u hu; exact h1 u hu; exact h2 u hu]

/-- Strict negative definiteness of $\mathcal{L}$ at zero follower force ($\mathcal{F} = 0$). -/
theorem linOpLC_neg_def_zero_force (P : RodConstitutiveParams) {ξ dξ d2ξ : ℝ → Fin 3 → ℂ}
    (hξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u)
    (hdξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u)
    (hξbc : SatisfiesPrimalBCC P 0 ξ dξ) (hnz : ∃ u ∈ Set.Icc 0 P.L, ξ u ≠ 0)
    (hint : IntervalIntegrable
      (fun u ↦ pairingC (fricOpC P (ξ u)) (linOpLC P 0 (ξ u) (dξ u) (d2ξ u)))
      MeasureTheory.volume 0 P.L) :
    (gammaInnerC P ξ (fun u ↦ linOpLC P 0 (ξ u) (dξ u) (d2ξ u))).re < 0 ∧
      (gammaInnerC P ξ (fun u ↦ linOpLC P 0 (ξ u) (dξ u) (d2ξ u))).im = 0 := by
  have ⟨hid, hre_le, him⟩ := linOpLC_neg_semidef_zero_force P hξ hdξ hξbc hint
  refine ⟨lt_of_le_of_ne hre_le ?_, him⟩
  intro hre0
  have hξ_cont := continuousOn_pi_of_hasDerivAt hξ
  have hdξ_cont := continuousOn_pi_of_hasDerivAt hdξ
  rw [hid, stiffEnergyC_re_eq (P := P) (F := 0) hξ_cont hdξ_cont,
    Complex.neg_re, Complex.ofReal_re] at hre0
  have hD0 := forall_eq_zero_of_integral_diag_normSq_eq_zero P.hk₁ P.hk₂ P.hk₃ P.hL
    (continuousOn_linStrainC hξ_cont hdξ_cont) (neg_eq_zero.mp hre0)
  have hzero := eq_zero_of_linStrainC_eq_zero hξ
    ((satisfiesPrimalBCC_iff P 0 ξ dξ).mp hξbc).1 hD0
  obtain ⟨u, hu, hne⟩ := hnz
  exact hne (hzero u hu)

/-- At zero follower force ($\mathcal{F} = 0$), every eigenvalue $\lambda \in \mathbb{C}$ of
$\mathcal{L}$ for a nontrivial $C^2$ eigenmode with primal BCs is real and strictly negative. -/
theorem linOpLC_eigenvalue_real_neg_zero_force (P : RodConstitutiveParams) (lam : ℂ)
    {ξ dξ d2ξ : ℝ → Fin 3 → ℂ}
    (hξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u)
    (hdξ : ∀ u ∈ Set.Icc 0 P.L, ∀ i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u)
    (hξbc : SatisfiesPrimalBCC P 0 ξ dξ) (hnz : ∃ u ∈ Set.Icc 0 P.L, ξ u ≠ 0)
    (heig : ∀ u ∈ Set.Icc 0 P.L, linOpLC P 0 (ξ u) (dξ u) (d2ξ u) = lam • ξ u) :
    lam.im = 0 ∧ lam.re < 0 := by
  have hξ_cont := continuousOn_pi_of_hasDerivAt hξ
  have hint_self : IntervalIntegrable (fun u ↦ pairingC (fricOpC P (ξ u)) (ξ u))
      MeasureTheory.volume 0 P.L := by
    rw [funext fun u ↦ pairingC_fricOpC_self_eq P (ξ u)]
    exact (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_normSq_sum hξ_cont)).intervalIntegrable_of_Icc (le_of_lt P.hL)
  have hint_eig : IntervalIntegrable
      (fun u ↦ pairingC (fricOpC P (ξ u)) (linOpLC P 0 (ξ u) (dξ u) (d2ξ u)))
      MeasureTheory.volume 0 P.L := by
    refine (intervalIntegrable_congr fun u hu ↦ ?_).mp (hint_self.const_mul lam)
    rw [Set.uIoc_of_le (le_of_lt P.hL)] at hu
    rw [heig u (Set.Ioc_subset_Icc_self hu), pairingC_def, pairingC_def]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hcongr : gammaInnerC P ξ (fun u ↦ linOpLC P 0 (ξ u) (dξ u) (d2ξ u)) =
      lam * gammaInnerC P ξ ξ := by
    have hc : gammaInnerC P ξ (fun u ↦ linOpLC P 0 (ξ u) (dξ u) (d2ξ u)) =
        gammaInnerC P ξ (fun u ↦ lam • ξ u) := by
      simp only [gammaInnerC]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (le_of_lt P.hL)] at hu
      rw [heig u hu]
    rw [hc, gammaInnerC_smul_right]
  have ⟨hre_lt, him_eq⟩ := linOpLC_neg_def_zero_force P hξ hdξ hξbc hnz hint_eig
  have ⟨hnn, him_self⟩ := gammaInnerC_self_nonneg P ξ
  have hne_zero : gammaInnerC P ξ ξ ≠ 0 := fun h0 ↦ by
    obtain ⟨u, hu, hne⟩ := hnz; exact hne ((gammaInnerC_eq_zero_iff P hξ_cont).mp h0 u hu)
  have hpos_re : 0 < (gammaInnerC P ξ ξ).re :=
    lt_of_le_of_ne hnn fun hre0 ↦ hne_zero (Complex.ext (by simp [hre0.symm]) (by simp [him_self]))
  have hreal_self : gammaInnerC P ξ ξ = ((gammaInnerC P ξ ξ).re : ℂ) :=
    Complex.ext (by simp) (by simp [him_self])
  rw [hcongr, hreal_self] at hre_lt him_eq
  simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add] at him_eq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre_lt
  exact ⟨(mul_eq_zero.mp him_eq).resolve_right (ne_of_gt hpos_re),
    (mul_neg_iff.mp hre_lt).elim (fun h ↦ absurd hpos_re (not_lt.mpr (le_of_lt h.2)))
      (fun h ↦ h.1)⟩

private lemma continuous_pairingC_fricOpC_linOpLC {P : RodConstitutiveParams} {F : ℝ}
    {ψ ξ dξ d2ξ : ℝ → Fin 3 → ℂ} (hψ : Continuous ψ) (hξ : Continuous ξ)
    (hdξ : Continuous dξ) (hd2ξ : Continuous d2ξ) :
    Continuous (fun u ↦ pairingC (fricOpC P (ψ u)) (linOpLC P F (ξ u) (dξ u) (d2ξ u))) := by
  have hL : Continuous (fun u ↦ linOpLC P F (ξ u) (dξ u) (d2ξ u)) := by
    have h0 : Continuous (fun u ↦ linOpLC P F (ξ u) (dξ u) (d2ξ u) 0) := by
      have ht : Continuous (fun u ↦ ((P.k₁ : ℂ) * d2ξ u 0) / (P.γ₁ : ℂ)) :=
        ((continuous_const (y := (P.k₁ : ℂ))).mul (continuous_pi_iff.mp hd2ξ 0)).div_const
          (P.γ₁ : ℂ)
      simpa only [linOpLC_zero] using ht
    have h1 : Continuous (fun u ↦ linOpLC P F (ξ u) (dξ u) (d2ξ u) 1) := by
      have ht : Continuous (fun u ↦ ((P.k₂ : ℂ) * d2ξ u 1 -
          ((P.k₂ * compressionRatio P F + F : ℝ) : ℂ) * dξ u 2) / (P.γ₂ : ℂ)) :=
        (((continuous_const (y := (P.k₂ : ℂ))).mul (continuous_pi_iff.mp hd2ξ 1)).sub
          ((continuous_const (y := ((P.k₂ * compressionRatio P F + F : ℝ) : ℂ))).mul
            (continuous_pi_iff.mp hdξ 2))).div_const (P.γ₂ : ℂ)
      simpa only [linOpLC_one] using ht
    have h2 : Continuous (fun u ↦ linOpLC P F (ξ u) (dξ u) (d2ξ u) 2) := by
      have ht : Continuous (fun u ↦ (((P.k₂ * compressionRatio P F + F : ℝ) : ℂ) * dξ u 1 +
          (P.k₃ : ℂ) * d2ξ u 2 - ((compressionRatio P F *
            (P.k₂ * compressionRatio P F + F) : ℝ) : ℂ) * ξ u 2) / (P.γ₃ : ℂ)) :=
        ((((continuous_const (y := ((P.k₂ * compressionRatio P F + F : ℝ) : ℂ))).mul
          (continuous_pi_iff.mp hdξ 1)).add
          ((continuous_const (y := (P.k₃ : ℂ))).mul (continuous_pi_iff.mp hd2ξ 2))).sub
          ((continuous_const (y := ((compressionRatio P F *
            (P.k₂ * compressionRatio P F + F) : ℝ) : ℂ))).mul
            (continuous_pi_iff.mp hξ 2))).div_const (P.γ₃ : ℂ)
      simpa only [linOpLC_two] using ht
    rw [continuous_pi_iff]; intro i; fin_cases i <;> [exact h0; exact h1; exact h2]
  have hpt : (fun u ↦ pairingC (fricOpC P (ψ u)) (linOpLC P F (ξ u) (dξ u) (d2ξ u))) =
      fun u ↦ star ((P.γ₁ : ℂ) * ψ u 0) * linOpLC P F (ξ u) (dξ u) (d2ξ u) 0 +
        star ((P.γ₂ : ℂ) * ψ u 1) * linOpLC P F (ξ u) (dξ u) (d2ξ u) 1 +
        star ((P.γ₃ : ℂ) * ψ u 2) * linOpLC P F (ξ u) (dξ u) (d2ξ u) 2 := by
    ext u; rw [pairingC_def]; simp
  rw [hpt]
  exact (((Complex.continuous_conj.comp
    ((continuous_const (y := (P.γ₁ : ℂ))).mul (continuous_pi_iff.mp hψ 0))).mul
      (continuous_pi_iff.mp hL 0)).add
    ((Complex.continuous_conj.comp
      ((continuous_const (y := (P.γ₂ : ℂ))).mul (continuous_pi_iff.mp hψ 1))).mul
        (continuous_pi_iff.mp hL 1))).add
    ((Complex.continuous_conj.comp
      ((continuous_const (y := (P.γ₃ : ℂ))).mul (continuous_pi_iff.mp hψ 2))).mul
        (continuous_pi_iff.mp hL 2))

/-- Explicit boundary mismatch formula for the quadratic test perturbations
$\psi(u) = (0, 2Lu - u^2, 0)$ and $\xi(u) = (0, \nu L^2 u, 2Lu - u^2)$:
$(\psi, \mathcal{L}\xi)_\Gamma - (\mathcal{L}\psi, \xi)_\Gamma = -\mathcal{F} L^4$. -/
theorem linOpLC_nonhermitian_mismatch_eq (P : RodConstitutiveParams) (F : ℝ) :
    let ψ : ℝ → Fin 3 → ℂ := fun u ↦ ![0, ((2 * P.L * u - u * u : ℝ) : ℂ), 0]
    let dψ : ℝ → Fin 3 → ℂ := fun u ↦ ![0, ((2 * P.L - 2 * u : ℝ) : ℂ), 0]
    let d2ψ : ℝ → Fin 3 → ℂ := fun _ ↦ ![0, (-2 : ℂ), 0]
    let ξ : ℝ → Fin 3 → ℂ := fun u ↦
      ![0, ((compressionRatio P F * P.L * P.L * u : ℝ) : ℂ), ((2 * P.L * u - u * u : ℝ) : ℂ)]
    let dξ : ℝ → Fin 3 → ℂ := fun u ↦
      ![0, ((compressionRatio P F * P.L * P.L : ℝ) : ℂ), ((2 * P.L - 2 * u : ℝ) : ℂ)]
    let d2ξ : ℝ → Fin 3 → ℂ := fun _ ↦ ![0, 0, (-2 : ℂ)]
    (∀ u i, HasDerivAt (fun s ↦ ψ s i) (dψ u i) u) ∧
      (∀ u i, HasDerivAt (fun s ↦ dψ s i) (d2ψ u i) u) ∧
      (∀ u i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u) ∧
      (∀ u i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u) ∧
      SatisfiesPrimalBCC P F ψ dψ ∧ SatisfiesPrimalBCC P F ξ dξ ∧
      gammaInnerC P ψ (fun u ↦ linOpLC P F (ξ u) (dξ u) (d2ξ u)) -
        gammaInnerC P (fun u ↦ linOpLC P F (ψ u) (dψ u) (d2ψ u)) ξ =
        -((F * P.L ^ 4 : ℝ) : ℂ) := by
  intro ψ dψ d2ψ ξ dξ d2ξ
  have hquad : ∀ u, HasDerivAt (fun s : ℝ ↦ ((2 * P.L * s - s * s : ℝ) : ℂ))
      ((2 * P.L - 2 * u : ℝ) : ℂ) u := fun u ↦
    (hasDerivAt_ofReal_comp (((hasDerivAt_id u).const_mul (2 * P.L)).sub
      ((hasDerivAt_id u).mul (hasDerivAt_id u)))).congr_deriv (by congr 1; dsimp; ring)
  have hlin : ∀ u, HasDerivAt (fun s : ℝ ↦ ((2 * P.L - 2 * s : ℝ) : ℂ)) (-2 : ℂ) u := fun u ↦
    (hasDerivAt_ofReal_comp ((hasDerivAt_const u (2 * P.L)).sub
      ((hasDerivAt_id u).const_mul 2))).congr_deriv (by simp)
  have hψ : ∀ u i, HasDerivAt (fun s ↦ ψ s i) (dψ u i) u := fun u i ↦ by
    fin_cases i <;> dsimp [ψ, dψ]; exacts [hasDerivAt_const u 0, hquad u, hasDerivAt_const u 0]
  have hdψ : ∀ u i, HasDerivAt (fun s ↦ dψ s i) (d2ψ u i) u := fun u i ↦ by
    fin_cases i <;> dsimp [dψ, d2ψ]; exacts [hasDerivAt_const u 0, hlin u, hasDerivAt_const u 0]
  have hξ : ∀ u i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u := fun u i ↦ by
    fin_cases i <;> dsimp [ξ, dξ]
    · exact hasDerivAt_const u 0
    · exact (hasDerivAt_ofReal_comp ((hasDerivAt_id u).const_mul _)).congr_deriv
        (by congr 1; ring)
    · exact hquad u
  have hdξ : ∀ u i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u := fun u i ↦ by
    fin_cases i <;> dsimp [dξ, d2ξ]; exacts [hasDerivAt_const u 0, hasDerivAt_const u _, hlin u]
  have hψbc : SatisfiesPrimalBCC P F ψ dψ :=
    ⟨by ext i; fin_cases i <;> simp [ψ], by ext i; fin_cases i <;> simp [ψ, dψ]⟩
  have hξbc : SatisfiesPrimalBCC P F ξ dξ :=
    ⟨by ext i; fin_cases i <;> simp [ξ], by ext i; fin_cases i <;> simp [ξ, dξ]; ring⟩
  have hc_cont : ∀ {f df : ℝ → Fin 3 → ℂ}, (∀ u i, HasDerivAt (fun s ↦ f s i) (df u i) u) →
      Continuous f := fun hf ↦ continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun u ↦
    (hf u i).continuousAt
  have hint_lhs : IntervalIntegrable
      (fun u ↦ pairingC (fricOpC P (ψ u)) (linOpLC P F (ξ u) (dξ u) (d2ξ u)))
      MeasureTheory.volume 0 P.L :=
    (continuous_pairingC_fricOpC_linOpLC (hc_cont hψ) (hc_cont hξ) (hc_cont hdξ)
      continuous_const).intervalIntegrable 0 P.L
  have hint_rhs : IntervalIntegrable
      (fun u ↦ pairingC (fricOpC P (linOpLC P F (ψ u) (dψ u) (d2ψ u))) (ξ u))
      MeasureTheory.volume 0 P.L := by
    rw [funext fun u ↦ pairingC_fricOpC_symm P _ (ξ u)]
    exact (Complex.continuous_conj.comp (continuous_pairingC_fricOpC_linOpLC (hc_cont hξ)
      (hc_cont hψ) (hc_cont hdψ) continuous_const)).intervalIntegrable 0 P.L
  have hibp := linOpLC_adjoint_identity P F (fun u _ i ↦ hξ u i) (fun u _ i ↦ hdξ u i)
    (fun u _ i ↦ hψ u i) (fun u _ i ↦ hdψ u i) hint_lhs hint_rhs
  refine ⟨hψ, hdψ, hξ, hdξ, hψbc, hξbc, ?_⟩
  rw [hibp, hξbc.2, hψbc.2, hψbc.1, hξbc.1]
  simp only [pairingC_def, Pi.add_apply, Pi.zero_apply, stiffOpC_zero, stiffOpC_one, stiffOpC_two,
    mul_zero, zero_add, coadC_zero, coadC_one, coadC_two, eqStress_zero, eqStress_one,
    ψ, ξ, cons3_zero, cons3_one, cons3_two, star_zero, zero_mul, add_zero, sub_zero]
  push_cast
  simp only [star_sub, star_neg, star_mul, star_ofReal_C, star_ofNat]
  ring

/-- Non-Hermiticity of $\mathcal{L}$ for every nonzero follower force $\mathcal{F} \neq 0$:
there exist smooth perturbations $\psi, \xi$ both satisfying the primal boundary conditions such
that $\psi$ fails the adjoint boundary conditions and
$(\psi, \mathcal{L}\xi)_\Gamma \neq (\mathcal{L}\psi, \xi)_\Gamma$
(Section VI & Appendix B). -/
theorem linOpLC_nonhermitian_nonzero_force (P : RodConstitutiveParams) {F : ℝ} (hF : F ≠ 0) :
    ∃ (ψ dψ d2ψ ξ dξ d2ξ : ℝ → Fin 3 → ℂ),
      (∀ u i, HasDerivAt (fun s ↦ ψ s i) (dψ u i) u) ∧
      (∀ u i, HasDerivAt (fun s ↦ dψ s i) (d2ψ u i) u) ∧
      (∀ u i, HasDerivAt (fun s ↦ ξ s i) (dξ u i) u) ∧
      (∀ u i, HasDerivAt (fun s ↦ dξ s i) (d2ξ u i) u) ∧
      SatisfiesPrimalBCC P F ψ dψ ∧ SatisfiesPrimalBCC P F ξ dξ ∧
      ¬ SatisfiesAdjointBCC P F ψ dψ ∧
      gammaInnerC P ψ (fun u ↦ linOpLC P F (ξ u) (dξ u) (d2ξ u)) ≠
        gammaInnerC P (fun u ↦ linOpLC P F (ψ u) (dψ u) (d2ψ u)) ξ := by
  have hm := linOpLC_nonhermitian_mismatch_eq P F
  dsimp only at hm
  obtain ⟨hψ, hdψ, hξ, hdξ, hψbc, hξbc, hdiff⟩ := hm
  refine ⟨_, _, _, _, _, _, hψ, hdψ, hξ, hdξ, hψbc, hξbc, ?_, ?_⟩
  · intro hadj
    have hLψ := ((satisfiesAdjointBCC_iff P F _ _).mp hadj).2
    rw [hψbc.2] at hLψ
    have hcoad2 : (stiffOpC P (0 : Fin 3 → ℂ) +
        coadC ![0, ((2 * P.L * P.L - P.L * P.L : ℝ) : ℂ), 0]
          (fun i ↦ (eqStress F i : ℂ))) 2 = ((F * P.L ^ 2 : ℝ) : ℂ) := by
      simp only [Pi.add_apply, stiffOpC_two, Pi.zero_apply, mul_zero, zero_add,
        coadC_two, eqStress_zero, eqStress_one, cons3_one, Complex.ofReal_zero]
      push_cast; ring
    have hcomp := congrFun hLψ 2
    rw [hcoad2] at hcomp
    exact hF ((mul_eq_zero.mp (Complex.ofReal_eq_zero.mp hcomp)).resolve_right
      (pow_ne_zero 2 (ne_of_gt P.hL)))
  · intro heq
    rw [heq, sub_self] at hdiff
    exact hF ((mul_eq_zero.mp (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hdiff.symm))).resolve_right
      (pow_ne_zero 4 (ne_of_gt P.hL)))

end Papers.arxiv_2510_18125
