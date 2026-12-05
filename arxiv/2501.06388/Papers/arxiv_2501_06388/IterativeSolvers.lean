module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hunter, Eirik Endeve, M. Paul Laiu,
   Yulong Xing, "Realizability-Preserving Discontinuous Galerkin Method for Spectral Two-Moment
   Radiation Transport in Special Relativity", arXiv:2501.06388,
   https://arxiv.org/abs/2501.06388. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06388.MomentRealizability

/-!
# Realizability-Preserving Iterative Moment-Conversion and Collision Solvers

This module formalizes the linear conversion between conserved Eulerian moments and hat moments,
the backward-Euler collision reformulation, and the realizability-preservation results for the
modified Richardson moment-conversion and implicit collision solvers from Hunter, Endeve, Laiu,
and Xing (`arXiv:2501.06388`, Sections 3.3, 4.2, and 4.5):

- Section 3.3 (Eqs. 1166–1179, 1257–1296, Remark 5): invertibility of `hatToConserved` and
  `conservedToHat`, collision-source decomposition, backward-Euler equivalence, and the
  zero-opacity specialization of `collisionMap` to `momentConvMap`.
- Section 4.2 (Lemma 5 / `lem:realizable_hat_moments`, Lemma 6 / `lem:momentconversion_realizable`):
  exact Minkowski invariance under `conservedToHat`, realizability of hat moments, and
  realizability preservation of `momentConvMap` under exact closure.
- Section 4.5 (Lemma 11 / `lem:realizable_collision_solver`, Lemma 12 / `lemma12`, Eq. 2032):
  the Minerbo Eddington-factor polynomial inequality, realizability preservation of
  `primToHat` and `hatToConserved ∘ primToHat` under the algebraic Minerbo closure, realizability
  preservation of `collisionMap` under both exact and algebraic closures, and preservation along
  all fixed-point iterates and their limits.

All theorems are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_06388

open scoped RealInnerProductSpace
open MeasureTheory

public section
noncomputable section

/-! ### Private Algebraic and Four-Vector Helpers -/

private lemma vec4_eq_of_isLagrangianMoment {v : Vec3} {a b : Vec4}
    (ha : a 0 = ⟪v, spatialPart a⟫) (hb : b 0 = ⟪v, spatialPart b⟫)
    (hsp : spatialPart a = spatialPart b) : a = b := by
  ext μ
  refine Fin.cases ?_ (fun i => ?_) μ
  · rw [ha, hb, hsp]
  · have h := congr_arg (fun x : Vec3 => x i) hsp
    simpa [spatialPart_apply] using h

private lemma momentPair_eq_of_lagrangian {v : Vec3} (hv : ‖v‖ < 1) {M₁ M₂ : MomentPair}
    (h₁ : IsLagrangianMoment v M₁) (h₂ : IsLagrangianMoment v M₂)
    (hfst : M₁.1 = M₂.1) (hsp : spatialPart M₁.2 = spatialPart M₂.2) : M₁ = M₂ := by
  ext
  · exact hfst
  · exact congr_fun (vec4_eq_of_isLagrangianMoment
      ((isLagrangianMoment_iff hv).mp h₁) ((isLagrangianMoment_iff hv).mp h₂) hsp) _

private lemma minkowskiNormSq_add (a b : Vec4) :
    minkowskiNormSq (a + b) =
      minkowskiNormSq a + 2 * minkowskiInner a b + minkowskiNormSq b := by
  rw [minkowskiNormSq_eq, minkowskiNormSq_eq, minkowskiNormSq_eq, minkowskiInner_eq,
    Pi.add_apply, spatialPart_add, norm_add_sq_real]
  ring

private lemma minkowskiInner_lincomb (a b : Vec4) (α β : ℝ) :
    minkowskiNormSq (α • a + β • b) =
      α ^ 2 * minkowskiNormSq a + 2 * α * β * minkowskiInner a b + β ^ 2 * minkowskiNormSq b := by
  rw [minkowskiNormSq_add, minkowskiNormSq_smul, minkowskiNormSq_smul,
    minkowskiInner_smul_right, minkowskiInner_comm, minkowskiInner_smul_right,
    minkowskiInner_comm]
  ring

private lemma isLagrangianMoment_scale_vec {v : Vec3} {M : MomentPair}
    (hM : IsLagrangianMoment v M) (c : ℝ) :
    IsLagrangianMoment v (M.1, c • M.2) := by
  simp only [isLagrangianMoment_def] at hM ⊢
  rw [minkowskiInner_smul_right, hM, mul_zero]

private lemma closureRealizable_scale_vec {M : MomentPair}
    (hM : IsClosureRealizable M) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsClosureRealizable (M.1, c • M.2) := by
  simp only [isClosureRealizable_def] at hM ⊢
  refine ⟨hM.1, ?_, ?_⟩
  · rw [minkowskiNormSq_smul]
    exact mul_nonneg (sq_nonneg c) hM.2.1
  · rw [minkowskiNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0]
    calc c * Real.sqrt (minkowskiNormSq M.2)
        ≤ 1 * Real.sqrt (minkowskiNormSq M.2) :=
          mul_le_mul_of_nonneg_right hc1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (minkowskiNormSq M.2) := one_mul _
      _ ≤ M.1 := hM.2.2

private lemma realizable_scale_vec {M : MomentPair}
    (hM : IsRealizable M) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsRealizable (M.1, c • M.2) := by
  have hcl := closureRealizable_scale_vec hM.toClosure hc0 hc1
  simp only [isRealizable_def, isClosureRealizable_def] at hM hcl ⊢
  exact ⟨hM.1, hcl.2.1, hcl.2.2⟩

private lemma closureRealizable_lagrangian_scalar (v : Vec3) {c : ℝ} (hc : 0 ≤ c) :
    IsClosureRealizable (c, (0 : Vec4)) ∧ IsLagrangianMoment v (c, (0 : Vec4)) := by
  refine ⟨?_, ?_⟩
  · simp [isClosureRealizable_def, hc]
  · simp [isLagrangianMoment_def, minkowskiInner_eq]

private lemma abs_inner_v_le_of_isLagrangianMoment {v : Vec3} (hv : ‖v‖ < 1)
    {M : MomentPair} (hM : IsLagrangianMoment v M) :
    |⟪v, spatialPart M.2⟫| ≤ lorentzW v * ‖v‖ * Real.sqrt (minkowskiNormSq M.2) := by
  set b : Vec4 := (lorentzBoostInv v).mulVec M.2
  have hMb : M.2 = (lorentzBoost v).mulVec b := (lorentzBoost_mulVec_inv hv M.2).symm
  have hb0 : b 0 = 0 := by
    have hinner : minkowskiInner nFourVec b = 0 := by
      have h1 := hM
      simp only [isLagrangianMoment_def] at h1
      rw [← lorentzBoost_mulVec_nFourVec v, hMb, minkowskiInner_lorentzBoost hv] at h1
      exact h1
    rw [minkowskiInner_eq] at hinner
    simp only [nFourVec_zero, spatialPart_nFourVec, inner_zero_left, add_zero] at hinner
    linarith
  have hnorm : minkowskiNormSq M.2 = ‖spatialPart b‖ ^ 2 := by
    rw [hMb, minkowskiNormSq_lorentzBoost hv, minkowskiNormSq_eq, hb0]
    ring
  have hsqrt : Real.sqrt (minkowskiNormSq M.2) = ‖spatialPart b‖ := by
    rw [hnorm, Real.sqrt_sq (norm_nonneg _)]
  have hM0 : ⟪v, spatialPart M.2⟫ = lorentzW v * ⟪v, spatialPart b⟫ := by
    rw [← (isLagrangianMoment_iff hv).mp hM, hMb, lorentzBoost_mulVec_zero, hb0, zero_add]
  rw [hM0, hsqrt, abs_mul, abs_of_pos (lorentzW_pos hv), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v (spatialPart b))
    (le_of_lt (lorentzW_pos hv))

private lemma closureRealizable_lagrangian_of_nonneg_int {v : Vec3} (hv : ‖v‖ < 1)
    {g : Sphere2 → ℝ} (hg_int : Integrable g sphereMeasure) (hg_nonneg : ∀ ω : Sphere2, 0 ≤ g ω) :
    let M : MomentPair :=
      (∫ ω : Sphere2, g ω ∂sphereMeasure,
       fun μ => ∫ ω : Sphere2, g ω * lagrangianDir v ω μ ∂sphereMeasure)
    IsClosureRealizable M ∧ IsLagrangianMoment v M := by
  dsimp only
  have hI_nonneg : 0 ≤ ∫ ω : Sphere2, g ω ∂sphereMeasure := integral_nonneg hg_nonneg
  rcases eq_or_lt_of_le hI_nonneg with hI0 | hIpos
  · have hg0 : g =ᵐ[sphereMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hI0.symm
    have hvec0 : (fun μ => ∫ ω : Sphere2, g ω * lagrangianDir v ω μ ∂sphereMeasure) = 0 := by
      ext μ
      have hprod0 : (fun ω => g ω * lagrangianDir v ω μ) =ᵐ[sphereMeasure] fun _ => (0 : ℝ) := by
        filter_upwards [hg0] with ω hω
        simp [hω]
      rw [integral_congr_ae hprod0, integral_zero]
      rfl
    rw [← hI0, hvec0]
    exact ⟨isClosureRealizable_zero, isLagrangianMoment_zero v⟩
  · have hg_dist : IsRealizableDist g := by
      rw [isRealizableDist_def]
      exact ⟨hg_int, hg_nonneg, hIpos⟩
    have hL := prop_momentBoundsLagrangian hv one_pos hg_dist
    have heq : (momentJ 1 g, momentH v 1 g) =
        (∫ ω : Sphere2, g ω ∂sphereMeasure,
         fun μ => ∫ ω : Sphere2, g ω * lagrangianDir v ω μ ∂sphereMeasure) := by
      ext
      · simp [momentJ_def]
      · simp [momentH_def]
    rw [heq] at hL
    exact ⟨hL.1.toClosure, hL.2⟩

private lemma integrable_mul_lagrangianDir_coord (v : Vec3) (μ : Fin 4) {g : Sphere2 → ℝ}
    (hg : Integrable g sphereMeasure) :
    Integrable (fun ω => g ω * lagrangianDir v ω μ) sphereMeasure := by
  have hcont : Continuous (fun ω : Sphere2 => lagrangianDir v ω μ) := by
    refine Fin.cases ?_ (fun i => ?_) μ
    · have h : (fun ω : Sphere2 => lagrangianDir v ω 0) =
          fun ω : Sphere2 => lorentzW v * ⟪v, (ω : Vec3)⟫ := by
        ext ω; exact lagrangianDir_zero v ω
      rw [h]
      exact continuous_const.mul (continuous_const.inner continuous_subtype_val)
    · have h : (fun ω : Sphere2 => lagrangianDir v ω i.succ) =
          fun ω : Sphere2 => (ω : Vec3) i +
            lorentzW v ^ 2 / (lorentzW v + 1) * ⟪v, (ω : Vec3)⟫ * v i := by
        ext ω; exact lagrangianDir_succ v ω i
      rw [h]
      exact ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).add
        ((continuous_const.mul (continuous_const.inner continuous_subtype_val)).mul
          continuous_const)
  have hbdd : ∃ C : ℝ, ∀ ω : Sphere2, |lagrangianDir v ω μ| ≤ C := by
    have hne : (Set.univ : Set Sphere2).Nonempty :=
      ⟨⟨WithLp.toLp 2 ![1, 0, 0], by
        rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2]
        simp [Fin.sum_univ_three]⟩, Set.mem_univ _⟩
    obtain ⟨ω₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hcont.norm.continuousOn
    exact ⟨‖lagrangianDir v ω₀ μ‖, fun ω => by
      simpa [Real.norm_eq_abs] using hmax (Set.mem_univ ω)⟩
  have h := integrable_mul_of_bdd hg hcont.aestronglyMeasurable hbdd
  simpa [mul_comm] using h

/-! ### Section 3.3: Conserved–Hat Linear Conversion and Collision Source -/

/-- `hatToConserved v Uhat` always produces an Eulerian moment pair ($\mathcal{F}^0 = 0$). -/
theorem isEulerianMoment_hatToConserved (v : Vec3) (Uhat : MomentPair) :
    IsEulerianMoment (hatToConserved v Uhat) := by
  simp [isEulerianMoment_def, hatToConserved_def]

/-- `conservedToHat v U` always produces a Lagrangian moment pair ($u_\mu \widehat{\mathcal{F}}^\mu
= 0$) whenever $\|v\| < 1$. -/
theorem isLagrangianMoment_conservedToHat {v : Vec3} (hv : ‖v‖ < 1) (U : MomentPair) :
    IsLagrangianMoment v (conservedToHat v U) := by
  rw [isLagrangianMoment_iff hv]
  simp [conservedToHat_def]

/-- `hatToConserved v` is additive in the hat moment pair. -/
theorem hatToConserved_add (v : Vec3) (U₁ U₂ : MomentPair) :
    hatToConserved v (U₁ + U₂) = hatToConserved v U₁ + hatToConserved v U₂ := by
  simp only [hatToConserved_def]
  ext
  · simp only [Prod.fst_add, Prod.snd_add, spatialPart_add, inner_add_right]
    ring
  · rename_i μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mkVec4_succ, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, spatialPart_add, spatialPart_apply]
      ring

/-- `hatToConserved v` is homogeneous in the hat moment pair. -/
theorem hatToConserved_smul (v : Vec3) (c : ℝ) (U : MomentPair) :
    hatToConserved v (c • U) = c • hatToConserved v U := by
  simp only [hatToConserved_def]
  ext
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, spatialPart_smul, inner_smul_right]
    ring
  · rename_i μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mkVec4_succ,
        PiLp.add_apply, PiLp.smul_apply, spatialPart_smul, spatialPart_apply]
      ring

/-- `conservedToHat v` is additive in the conserved moment pair. -/
theorem conservedToHat_add (v : Vec3) (U₁ U₂ : MomentPair) :
    conservedToHat v (U₁ + U₂) = conservedToHat v U₁ + conservedToHat v U₂ := by
  simp only [conservedToHat_def]
  have hE : lorentzW v * (U₁.1 + U₂.1 - ⟪v, spatialPart (U₁.2 + U₂.2)⟫) =
      lorentzW v * (U₁.1 - ⟪v, spatialPart U₁.2⟫) +
        lorentzW v * (U₂.1 - ⟪v, spatialPart U₂.2⟫) := by
    rw [spatialPart_add, inner_add_right]
    ring
  have hsp : spatialPart (U₁.2 + U₂.2) -
        (lorentzW v * (lorentzW v * (U₁.1 + U₂.1 - ⟪v, spatialPart (U₁.2 + U₂.2)⟫))) • v =
      (spatialPart U₁.2 -
          (lorentzW v * (lorentzW v * (U₁.1 - ⟪v, spatialPart U₁.2⟫))) • v) +
        (spatialPart U₂.2 -
          (lorentzW v * (lorentzW v * (U₂.1 - ⟪v, spatialPart U₂.2⟫))) • v) := by
    rw [hE]
    ext i
    simp only [spatialPart_add, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  ext
  · simpa [Prod.fst_add, Prod.snd_add] using hE
  · rename_i μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mkVec4_zero]
      rw [hsp, inner_add_right]
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mkVec4_succ]
      have hi := congr_arg (fun x : Vec3 => x i) hsp
      simpa [PiLp.add_apply] using hi

/-- `conservedToHat v` is homogeneous in the conserved moment pair. -/
theorem conservedToHat_smul (v : Vec3) (c : ℝ) (U : MomentPair) :
    conservedToHat v (c • U) = c • conservedToHat v U := by
  simp only [conservedToHat_def]
  have hE : lorentzW v * (c * U.1 - ⟪v, spatialPart (c • U.2)⟫) =
      c * (lorentzW v * (U.1 - ⟪v, spatialPart U.2⟫)) := by
    rw [spatialPart_smul, inner_smul_right]
    ring
  have hsp : spatialPart (c • U.2) -
        (lorentzW v * (lorentzW v * (c * U.1 - ⟪v, spatialPart (c • U.2)⟫))) • v =
      c • (spatialPart U.2 -
        (lorentzW v * (lorentzW v * (U.1 - ⟪v, spatialPart U.2⟫))) • v) := by
    rw [hE]
    ext i
    simp only [spatialPart_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  ext
  · simpa [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using hE
  · rename_i μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mkVec4_zero]
      rw [hsp, inner_smul_right]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mkVec4_succ]
      have hi := congr_arg (fun x : Vec3 => x i) hsp
      simpa [PiLp.smul_apply, smul_eq_mul] using hi

/-- `hatToConserved v` is a left inverse of `conservedToHat v` on Eulerian moments. -/
theorem hatToConserved_conservedToHat {v : Vec3} (hv : ‖v‖ < 1) {U : MomentPair}
    (hU : IsEulerianMoment U) :
    hatToConserved v (conservedToHat v U) = U := by
  have hW : lorentzW v ^ 2 * (1 - ‖v‖ ^ 2) = 1 := lorentzW_sq_mul_one_sub hv
  have hU0 : U.2 0 = 0 := by simpa [isEulerianMoment_def] using hU
  simp only [hatToConserved_def, conservedToHat_def, spatialPart_mkVec4]
  ext
  · dsimp only
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    linear_combination (U.1 - ⟪v, spatialPart U.2⟫) * hW
  · rename_i μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp [hU0]
    · simp only [mkVec4_succ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        spatialPart_apply]
      ring

/-- `conservedToHat v` is a left inverse of `hatToConserved v` on Lagrangian moments. -/
theorem conservedToHat_hatToConserved {v : Vec3} (hv : ‖v‖ < 1) {Uhat : MomentPair}
    (hU : IsLagrangianMoment v Uhat) :
    conservedToHat v (hatToConserved v Uhat) = Uhat := by
  have hW : lorentzW v ^ 2 * (1 - ‖v‖ ^ 2) = 1 := lorentzW_sq_mul_one_sub hv
  have hU0 : Uhat.2 0 = ⟪v, spatialPart Uhat.2⟫ := (isLagrangianMoment_iff hv).mp hU
  simp only [conservedToHat_def, hatToConserved_def, spatialPart_mkVec4]
  have hE : lorentzW v * (lorentzW v * Uhat.1 + ⟪v, spatialPart Uhat.2⟫ -
      ⟪v, spatialPart Uhat.2 + (lorentzW v * Uhat.1) • v⟫) = Uhat.1 := by
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    linear_combination Uhat.1 * hW
  have hsp : spatialPart Uhat.2 + (lorentzW v * Uhat.1) • v -
      (lorentzW v * (lorentzW v * (lorentzW v * Uhat.1 + ⟪v, spatialPart Uhat.2⟫ -
        ⟪v, spatialPart Uhat.2 + (lorentzW v * Uhat.1) • v⟫))) • v = spatialPart Uhat.2 := by
    rw [hE]
    ext i
    simp
  ext
  · exact hE
  · rename_i μ
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp only [mkVec4_zero]
      rw [hsp, hU0]
    · simp only [mkVec4_succ]
      have hi := congr_arg (fun x : Vec3 => x i) hsp
      simpa [spatialPart_apply] using hi

/-- Hat-frame collision source term $\widehat{\mathbf{C}}(\mathbf{M})$ for absorption opacity
$\chi$, total opacity $\kappa$, and equilibrium energy density $\mathcal{J}_{\mathrm{Eq}}$. -/
def collisionSourceHat (v : Vec3) (chi kappa JEq : ℝ) (M : MomentPair) : MomentPair :=
  (chi * (JEq - M.1), mkVec4 (-kappa * ⟪v, spatialPart M.2⟫) ((-kappa) • spatialPart M.2))

lemma collisionSourceHat_def :
    collisionSourceHat = fun v chi kappa JEq M =>
      (chi * (JEq - M.1),
       mkVec4 (-kappa * ⟪v, spatialPart M.2⟫) ((-kappa) • spatialPart M.2)) := by rfl

/-- The hat-frame collision source term is orthogonal to the fluid four-velocity. -/
theorem isLagrangianMoment_collisionSourceHat {v : Vec3} (hv : ‖v‖ < 1)
    (chi kappa JEq : ℝ) (M : MomentPair) :
    IsLagrangianMoment v (collisionSourceHat v chi kappa JEq M) := by
  rw [isLagrangianMoment_iff hv]
  simp [collisionSourceHat_def, inner_smul_right]

/-- Conserved Eulerian collision source term $\mathbf{C}(\mathbf{M}) =
A(\mathbf{v})\widehat{\mathbf{C}}(\mathbf{M})$. -/
def collisionSource (v : Vec3) (chi kappa JEq : ℝ) (M : MomentPair) : MomentPair :=
  hatToConserved v (collisionSourceHat v chi kappa JEq M)

lemma collisionSource_def :
    collisionSource = fun v chi kappa JEq M =>
      hatToConserved v (collisionSourceHat v chi kappa JEq M) := by rfl

/-- The conserved collision source term is an Eulerian moment pair. -/
theorem isEulerianMoment_collisionSource (v : Vec3) (chi kappa JEq : ℝ) (M : MomentPair) :
    IsEulerianMoment (collisionSource v chi kappa JEq M) :=
  isEulerianMoment_hatToConserved v _

/-- Explicit energy component of the conserved collision source term. -/
theorem collisionSource_fst (v : Vec3) (chi kappa JEq : ℝ) (M : MomentPair) :
    (collisionSource v chi kappa JEq M).1 =
      lorentzW v * chi * (JEq - M.1) - kappa * ⟪v, spatialPart M.2⟫ := by
  simp only [collisionSource_def, hatToConserved_def, collisionSourceHat_def, spatialPart_mkVec4,
    inner_smul_right]
  ring

/-- Explicit spatial momentum component of the conserved collision source term. -/
theorem collisionSource_snd (v : Vec3) (chi kappa JEq : ℝ) (M : MomentPair) :
    spatialPart (collisionSource v chi kappa JEq M).2 =
      (-kappa) • spatialPart M.2 + (lorentzW v * chi * (JEq - M.1)) • v := by
  simp only [collisionSource_def, hatToConserved_def, collisionSourceHat_def, spatialPart_mkVec4]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Equivalence between the backward-Euler collision update in conserved Eulerian variables and
its transformed hat-moment formulation. -/
theorem backwardEuler_conserved_iff_hat {v : Vec3} (hv : ‖v‖ < 1)
    {U Ustar M : MomentPair} (hU : IsEulerianMoment U) (hUstar : IsEulerianMoment Ustar)
    (dtau chi kappa JEq : ℝ) :
    U = Ustar + dtau • collisionSource v chi kappa JEq M ↔
      conservedToHat v U =
        conservedToHat v Ustar + dtau • collisionSourceHat v chi kappa JEq M := by
  constructor
  · intro h
    rw [h, conservedToHat_add, conservedToHat_smul, collisionSource_def,
      conservedToHat_hatToConserved hv (isLagrangianMoment_collisionSourceHat hv chi kappa JEq M)]
  · intro h
    have h' := congr_arg (hatToConserved v) h
    rw [hatToConserved_conservedToHat hv hU, hatToConserved_add, hatToConserved_smul,
      hatToConserved_conservedToHat hv hUstar] at h'
    simpa [collisionSource_def] using h'

/-- When both absorption and total opacities vanish, the implicit collision fixed-point map
reduces identically to the conserved-to-primitive moment-conversion fixed-point map. -/
theorem collisionMap_zero_opacities (v : Vec3)
    (K : MomentPair → Matrix (Fin 4) (Fin 4) ℝ) (lam dtau JEq : ℝ)
    (Uhat M : MomentPair) :
    collisionMap v K lam dtau 0 0 JEq Uhat M = momentConvMap v K lam Uhat M := by
  simp only [collisionMap_def, momentConvMap_def, mul_zero, zero_mul, add_zero, sub_zero,
    zero_smul, div_eq_mul_inv]

/-! ### Section 4.2: Lemma 5 (Realizable Hat Moments) -/

/-- Exact Minkowski-invariant identity relating conserved Eulerian moments and their transformed
hat moments: $\widehat{\mathcal{E}}^2 - \widehat{\mathcal{F}}_\mu\widehat{\mathcal{F}}^\mu =
\mathcal{E}^2 - \mathcal{F}_\mu\mathcal{F}^\mu$. -/
theorem minkowski_diff_conservedToHat {v : Vec3} (hv : ‖v‖ < 1) {U : MomentPair}
    (hU : IsEulerianMoment U) :
    (conservedToHat v U).1 ^ 2 - minkowskiNormSq (conservedToHat v U).2 =
      U.1 ^ 2 - minkowskiNormSq U.2 := by
  have hW : lorentzW v ^ 2 * (1 - ‖v‖ ^ 2) = 1 := lorentzW_sq_mul_one_sub hv
  have hU0 : U.2 0 = 0 := by simpa [isEulerianMoment_def] using hU
  set W := lorentzW v
  set F := spatialPart U.2
  set vF := ⟪v, F⟫
  set Ehat := W * (U.1 - vF)
  set FhatSp : Vec3 := F - (W * Ehat) • v
  have hnorm_sq : ‖FhatSp‖ ^ 2 = ‖F‖ ^ 2 - 2 * (W * Ehat) * vF + (W * Ehat) ^ 2 * ‖v‖ ^ 2 := by
    dsimp only [FhatSp]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      real_inner_comm]
    ring
  have hinner_v : ⟪v, FhatSp⟫ = vF - W * Ehat * ‖v‖ ^ 2 := by
    dsimp only [FhatSp]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hcon_norm : minkowskiNormSq (conservedToHat v U).2 =
      ‖FhatSp‖ ^ 2 - ⟪v, FhatSp⟫ ^ 2 := by
    simp only [conservedToHat_def]
    rw [minkowskiNormSq_eq, mkVec4_zero, spatialPart_mkVec4]
    ring
  have hU_norm : minkowskiNormSq U.2 = ‖F‖ ^ 2 := by
    rw [minkowskiNormSq_eq, hU0]
    ring
  have hcon_fst : (conservedToHat v U).1 = Ehat := by
    simp [conservedToHat_def, Ehat, W, vF, F]
  rw [hcon_fst, hcon_norm, hU_norm, hnorm_sq, hinner_v]
  dsimp only [Ehat]
  linear_combination
    (-(U.1 - vF) * (U.1 * W ^ 2 * ‖v‖ ^ 2 - U.1 - W ^ 2 * ‖v‖ ^ 2 * vF - vF)) * hW

/-- Exact Minkowski-invariant identity for `hatToConserved` on Lagrangian moments. -/
theorem minkowski_diff_hatToConserved {v : Vec3} (hv : ‖v‖ < 1) {Uhat : MomentPair}
    (hU : IsLagrangianMoment v Uhat) :
    (hatToConserved v Uhat).1 ^ 2 - minkowskiNormSq (hatToConserved v Uhat).2 =
      Uhat.1 ^ 2 - minkowskiNormSq Uhat.2 := by
  have h := minkowski_diff_conservedToHat hv (isEulerianMoment_hatToConserved v Uhat)
  rw [conservedToHat_hatToConserved hv hU] at h
  exact h.symm

/-- If conserved Eulerian moments `U` are realizable, then the linearly transformed hat moments
`conservedToHat v U` are realizable and orthogonal to the fluid four-velocity. -/
theorem lemma_realizable_hat_moments {v : Vec3} (hv : ‖v‖ < 1) {U : MomentPair}
    (hUe : IsEulerianMoment U) (hUr : IsRealizable U) :
    IsRealizable (conservedToHat v U) ∧ IsLagrangianMoment v (conservedToHat v U) := by
  have hlag : IsLagrangianMoment v (conservedToHat v U) :=
    isLagrangianMoment_conservedToHat hv U
  have hUe_r := (isRealizable_eulerian_iff hUe).mp hUr
  have hE_pos : 0 < U.1 := hUe_r.1
  have hF_le : ‖spatialPart U.2‖ ≤ U.1 := hUe_r.2
  have hEhat_pos : 0 < (conservedToHat v U).1 := by
    simp only [conservedToHat_def]
    refine mul_pos (lorentzW_pos hv) ?_
    have hcs : ⟪v, spatialPart U.2⟫ ≤ ‖v‖ * ‖spatialPart U.2‖ :=
      le_trans (le_abs_self _) (abs_real_inner_le_norm v (spatialPart U.2))
    have hstrict : ‖v‖ * ‖spatialPart U.2‖ < U.1 := by
      rcases eq_or_lt_of_le (norm_nonneg (spatialPart U.2)) with h0 | hpos
      · rw [← h0, mul_zero]; exact hE_pos
      · exact lt_of_lt_of_le (mul_lt_of_lt_one_left hpos hv) hF_le
    linarith
  have hdiff := minkowski_diff_conservedToHat hv hUe
  have hUr_sq := (isRealizable_iff_sq.mp hUr).2.2
  refine ⟨isRealizable_iff_sq.mpr ⟨hEhat_pos,
    minkowskiNormSq_nonneg_of_isLagrangianMoment hv hlag, ?_⟩, hlag⟩
  linarith

/-! ### Section 4.2: Lemma 6 (Realizable Moment Conversion Iteration) -/

/-- Exact-closure residual `(W * J - lam * Ehat, W * H - lam * Fhat)` is closure-realizable and
Lagrangian whenever $0 \le \lambda \le (1 + \|v\|)^{-1}$. -/
private lemma exact_collision_residual_closureRealizable {v : Vec3} {ε lam : ℝ}
    {f : Sphere2 → ℝ} {K : MomentPair → Matrix (Fin 4) (Fin 4) ℝ}
    (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (hK : K (momentJ ε f, momentH v ε f) = momentK v ε f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹) :
    let M : MomentPair := (momentJ ε f, momentH v ε f)
    let UhatM := primToHat v (K M) M
    let R : MomentPair := (lorentzW v * M.1 - lam * UhatM.1, lorentzW v • M.2 - lam • UhatM.2)
    IsClosureRealizable R ∧ IsLagrangianMoment v R := by
  dsimp only
  have hf' := isRealizableDist_def ▸ hf
  have hf_int : Integrable f sphereMeasure := hf'.1
  have hf_nonneg : ∀ ω : Sphere2, 0 ≤ f ω := hf'.2.1
  set M : MomentPair := (momentJ ε f, momentH v ε f)
  set UhatM := primToHat v (K M) M
  set R : MomentPair := (lorentzW v * M.1 - lam * UhatM.1, lorentzW v • M.2 - lam • UhatM.2)
  have hML := prop_momentBoundsLagrangian hv hε hf
  have hUhatM_lag : IsLagrangianMoment v UhatM := by
    rw [isLagrangianMoment_iff hv]; simp [UhatM, primToHat_def]
  have hR_lag : IsLagrangianMoment v R := by
    have hR_eq : R = lorentzW v • M + (-lam) • UhatM := by
      ext
      · simp [R]; ring
      · simp [R, sub_eq_add_neg]
    rw [hR_eq]
    exact isLagrangianMoment_add (isLagrangianMoment_smul hML.2 _)
      (isLagrangianMoment_smul hUhatM_lag _)
  have hprim : UhatM = (momentEHat v ε f, momentFHat v ε f) := by
    dsimp only [UhatM]
    rw [hK]
    exact (momentFHat_eq_primToHat hv ε hf_int).symm
  have hWpos : 0 < lorentzW v := lorentzW_pos hv
  have hlamv : lam * (1 + ‖v‖) ≤ 1 := by
    have hpos : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
    calc lam * (1 + ‖v‖) ≤ (1 + ‖v‖)⁻¹ * (1 + ‖v‖) :=
          mul_le_mul_of_nonneg_right hlam1 (le_of_lt hpos)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
  set w : Sphere2 → ℝ := fun ω => (1 - lam) * lorentzW v - lam * lagrangianDir v ω 0
  set g : Sphere2 → ℝ := fun ω => w ω * (ε * f ω)
  have hw_nonneg : ∀ ω : Sphere2, 0 ≤ w ω := fun ω => by
    dsimp only [w]
    have hl : lagrangianDir v ω 0 ≤ lorentzW v * ‖v‖ :=
      (abs_le.mp (lagrangianDir_zero_abs_le hv ω)).2
    nlinarith
  have hg_nonneg : ∀ ω : Sphere2, 0 ≤ g ω := fun ω =>
    mul_nonneg (hw_nonneg ω) (mul_nonneg (le_of_lt hε) (hf_nonneg ω))
  have hεf_int : Integrable (fun ω => ε * f ω) sphereMeasure := hf_int.const_mul ε
  have hg_int : Integrable g sphereMeasure := by
    have heq : g = fun ω => ((1 - lam) * lorentzW v) * (ε * f ω) -
        lam * ((ε * f ω) * lagrangianDir v ω 0) := by
      ext ω; dsimp only [g, w]; ring
    rw [heq]
    exact (hεf_int.const_mul _).sub ((integrable_mul_lagrangianDir_coord v 0 hεf_int).const_mul _)
  set Mscr : MomentPair :=
    (∫ ω : Sphere2, g ω ∂sphereMeasure,
     fun μ => ∫ ω : Sphere2, g ω * lagrangianDir v ω μ ∂sphereMeasure)
  have hMscr := closureRealizable_lagrangian_of_nonneg_int hv hg_int hg_nonneg
  have hReq : R = Mscr := by
    apply momentPair_eq_of_lagrangian hv hR_lag hMscr.2
    · simp only [R, hprim, M, momentJ_def, momentEHat_def, ← integral_const_mul]
      have hE_int : Integrable (fun ω => eulerianEnergy v ε ω * f ω) sphereMeasure := by
        have heq : (fun ω => eulerianEnergy v ε ω * f ω) =
            fun ω => lorentzW v * (ε * f ω) + (ε * f ω) * lagrangianDir v ω 0 := by
          ext ω; simp only [eulerianEnergy_def]; ring
        rw [heq]
        exact (hεf_int.const_mul _).add (integrable_mul_lagrangianDir_coord v 0 hεf_int)
      have hWε : (fun ω => lorentzW v * (ε * f ω)) = fun ω => lorentzW v * (ε * f ω) := rfl
      rw [← integral_sub (hεf_int.const_mul _) (hE_int.const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [g, w, eulerianEnergy_def]
      ring
    · ext j
      simp only [R, hprim, M, spatialPart_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        momentH_def, momentFHat_def, ← integral_const_mul]
      have hl_int : Integrable (fun ω => (ε * f ω) * lagrangianDir v ω j.succ) sphereMeasure :=
        integrable_mul_lagrangianDir_coord v j.succ hεf_int
      have hEl_int : Integrable (fun ω => eulerianEnergy v ε ω * f ω *
          lagrangianDir v ω j.succ) sphereMeasure := by
        have heq : (fun ω => eulerianEnergy v ε ω * f ω * lagrangianDir v ω j.succ) =
            fun ω => (lorentzW v * (ε * f ω) + (ε * f ω) * lagrangianDir v ω 0) *
              lagrangianDir v ω j.succ := by
          ext ω; simp only [eulerianEnergy_def]; ring
        rw [heq]
        exact integrable_mul_lagrangianDir_coord v j.succ
          ((hεf_int.const_mul _).add (integrable_mul_lagrangianDir_coord v 0 hεf_int))
      have hH_eq : (fun ω => lorentzW v * (ε * (f ω * lagrangianDir v ω j.succ))) =
          fun ω => lorentzW v * ((ε * f ω) * lagrangianDir v ω j.succ) := by ext ω; ring
      rw [hH_eq, ← integral_sub (hl_int.const_mul _) (hEl_int.const_mul _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [g, w, eulerianEnergy_def]
      ring
  rw [hReq]
  exact hMscr

/-- One step of the modified Richardson moment-conversion map preserves realizability and
Lagrangian orthogonality under exact closure whenever $0 \le \lambda \le (1 + \|v\|)^{-1}$. -/
theorem lemma_momentconversion_realizable {v : Vec3} {ε lam : ℝ} {f : Sphere2 → ℝ}
    {Uhat : MomentPair} {K : MomentPair → Matrix (Fin 4) (Fin 4) ℝ}
    (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (hK : K (momentJ ε f, momentH v ε f) = momentK v ε f)
    (hUhat_lag : IsLagrangianMoment v Uhat) (hUhat_r : IsRealizable Uhat)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹) :
    IsRealizable (momentConvMap v K lam Uhat (momentJ ε f, momentH v ε f)) ∧
      IsLagrangianMoment v (momentConvMap v K lam Uhat (momentJ ε f, momentH v ε f)) := by
  set M : MomentPair := (momentJ ε f, momentH v ε f)
  have hML := prop_momentBoundsLagrangian hv hε hf
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · have hM0 : momentConvMap v K 0 Uhat M = M := by
      apply momentPair_eq_of_lagrangian hv
      · rw [isLagrangianMoment_iff hv]; simp [momentConvMap_def]
      · exact hML.2
      · simp [momentConvMap_def]
      · simp [momentConvMap_def]
    rw [hM0]
    exact hML
  · have hWpos : 0 < lorentzW v := lorentzW_pos hv
    have hWne : lorentzW v ≠ 0 := ne_of_gt hWpos
    set UhatM := primToHat v (K M) M
    set R : MomentPair := (lorentzW v * M.1 - lam * UhatM.1, lorentzW v • M.2 - lam • UhatM.2)
    have hR := exact_collision_residual_closureRealizable hv hε hf hK hlam0 hlam1
    set Mscr : MomentPair := (lorentzW v)⁻¹ • R
    have hMscr_c : IsClosureRealizable Mscr :=
      closureRealizable_smul hR.1 (le_of_lt (inv_pos.mpr hWpos))
    have hMscr_l : IsLagrangianMoment v Mscr := isLagrangianMoment_smul hR.2 _
    have hT2_r : IsRealizable ((lam / lorentzW v) • Uhat) :=
      realizable_smul hUhat_r (div_pos hlam_pos hWpos)
    have hT2_l : IsLagrangianMoment v ((lam / lorentzW v) • Uhat) :=
      isLagrangianMoment_smul hUhat_lag _
    have hsplit : momentConvMap v K lam Uhat M = (lam / lorentzW v) • Uhat + Mscr := by
      apply momentPair_eq_of_lagrangian hv
      · rw [isLagrangianMoment_iff hv]; simp [momentConvMap_def]
      · exact isLagrangianMoment_add hT2_l hMscr_l
      · simp only [momentConvMap_def, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Mscr, R, UhatM]
        field_simp [hWne]
        ring
      · ext j
        simp only [momentConvMap_def, spatialPart_mkVec4, spatialPart_add, spatialPart_smul,
          PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spatialPart_apply,
          Prod.snd_add, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, Mscr, R, UhatM]
        field_simp [hWne]
        ring
    rw [hsplit]
    exact realizable_add_closureRealizable_lagrangian hv hT2_l hMscr_l hT2_r hMscr_c

/-! ### Section 4.5: General Collision-Step Realizability Reduction & Lemma 11 -/

private lemma collisionMap_realizable_of_residual {v : Vec3} {lam dtau chi kappa JEq : ℝ}
    {Ustar M : MomentPair} {K : MomentPair → Matrix (Fin 4) (Fin 4) ℝ}
    (hv : ‖v‖ < 1) (hM_lag : IsLagrangianMoment v M) (hM_r : IsRealizable M)
    (hUe : IsEulerianMoment Ustar) (hUr : IsRealizable Ustar)
    (hlam0 : 0 ≤ lam) (hdtau : 0 ≤ dtau) (hchi : 0 ≤ chi) (hchikappa : chi ≤ kappa)
    (hJEq : 0 ≤ JEq)
    (hR : let UhatM := primToHat v (K M) M
          let R : MomentPair := (lorentzW v * M.1 - lam * UhatM.1, lorentzW v • M.2 - lam • UhatM.2)
          IsClosureRealizable R ∧ IsLagrangianMoment v R) :
    IsRealizable (collisionMap v K lam dtau chi kappa JEq (conservedToHat v Ustar) M) ∧
      IsLagrangianMoment v
        (collisionMap v K lam dtau chi kappa JEq (conservedToHat v Ustar) M) := by
  set UhatStar : MomentPair := conservedToHat v Ustar
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · have hM0 : collisionMap v K 0 dtau chi kappa JEq UhatStar M = M := by
      apply momentPair_eq_of_lagrangian hv
      · rw [isLagrangianMoment_iff hv]; simp [collisionMap_def]
      · exact hM_lag
      · simp [collisionMap_def]
      · simp [collisionMap_def]
    rw [hM0]
    exact ⟨hM_r, hM_lag⟩
  · have hWpos : 0 < lorentzW v := lorentzW_pos hv
    have hUhat := lemma_realizable_hat_moments hv hUe hUr
    set W := lorentzW v
    set muChi := (W + lam * dtau * chi)⁻¹
    set muKappa := (W + lam * dtau * kappa)⁻¹
    have hldc : 0 ≤ lam * dtau * chi := by positivity
    have hkappa : 0 ≤ kappa := le_trans hchi hchikappa
    have hldk : 0 ≤ lam * dtau * kappa := by positivity
    have hdenChi_pos : 0 < W + lam * dtau * chi := by linarith
    have hdenKappa_pos : 0 < W + lam * dtau * kappa := by linarith
    have hden_le : W + lam * dtau * chi ≤ W + lam * dtau * kappa := by
      have hld : 0 ≤ lam * dtau := mul_nonneg (le_of_lt hlam_pos) hdtau
      nlinarith
    have hmuChi_pos : 0 < muChi := inv_pos.mpr hdenChi_pos
    have hmuKappa_pos : 0 < muKappa := inv_pos.mpr hdenKappa_pos
    have hmu_le : muKappa ≤ muChi := (inv_le_inv₀ hdenKappa_pos hdenChi_pos).mpr hden_le
    set ratio := muKappa / muChi
    have hratio0 : 0 ≤ ratio := div_nonneg (le_of_lt hmuKappa_pos) (le_of_lt hmuChi_pos)
    have hratio1 : ratio ≤ 1 := (div_le_one hmuChi_pos).mpr hmu_le
    set UhatM := primToHat v (K M) M
    set R : MomentPair := (W * M.1 - lam * UhatM.1, W • M.2 - lam • UhatM.2)
    set Mscr0 : MomentPair := muChi • R
    have hMscr0_c : IsClosureRealizable Mscr0 := closureRealizable_smul hR.1 (le_of_lt hmuChi_pos)
    have hMscr0_l : IsLagrangianMoment v Mscr0 := isLagrangianMoment_smul hR.2 muChi
    set Mscr : MomentPair := (Mscr0.1, ratio • Mscr0.2)
    have hMscr_c : IsClosureRealizable Mscr :=
      closureRealizable_scale_vec hMscr0_c hratio0 hratio1
    have hMscr_l : IsLagrangianMoment v Mscr := isLagrangianMoment_scale_vec hMscr0_l ratio
    set T2 : MomentPair := (lam * muChi) • (UhatStar.1, ratio • UhatStar.2)
    have hT2_r : IsRealizable T2 :=
      realizable_smul (realizable_scale_vec hUhat.1 hratio0 hratio1) (mul_pos hlam_pos hmuChi_pos)
    have hT2_l : IsLagrangianMoment v T2 :=
      isLagrangianMoment_smul (isLagrangianMoment_scale_vec hUhat.2 ratio) _
    set T3 : MomentPair := (lam * muChi * dtau * chi * JEq, (0 : Vec4))
    have hT3 := closureRealizable_lagrangian_scalar v
      (show 0 ≤ lam * muChi * dtau * chi * JEq by positivity)
    have hMscr3 := closureRealizable_add_lagrangian hv hMscr_l hT3.2 hMscr_c hT3.1
    have hmuChi_id : 1 - lam * muChi * dtau * chi = muChi * W := by
      have hne : W + lam * dtau * chi ≠ 0 := ne_of_gt hdenChi_pos
      dsimp only [muChi]; field_simp [hne]; ring
    have hmuKappa_id : 1 - lam * muKappa * dtau * kappa = muKappa * W := by
      have hne : W + lam * dtau * kappa ≠ 0 := ne_of_gt hdenKappa_pos
      dsimp only [muKappa]; field_simp [hne]; ring
    have hratio_mul : ratio * muChi = muKappa := div_mul_cancel₀ muKappa (ne_of_gt hmuChi_pos)
    have hsplit : collisionMap v K lam dtau chi kappa JEq UhatStar M = T2 + (Mscr + T3) := by
      apply momentPair_eq_of_lagrangian hv
      · rw [isLagrangianMoment_iff hv]; simp [collisionMap_def]
      · exact isLagrangianMoment_add hT2_l hMscr3.2
      · simp only [collisionMap_def, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
          T2, Mscr, Mscr0, R, T3, UhatM]
        have h1 : M.1 - lam * muChi *
            (UhatM.1 - (UhatStar.1 + dtau * chi * (JEq - M.1))) =
            (1 - lam * muChi * dtau * chi) * M.1 - lam * muChi * UhatM.1 +
              lam * muChi * UhatStar.1 + lam * muChi * dtau * chi * JEq := by ring
        change M.1 - lam * muChi *
            (UhatM.1 - (UhatStar.1 + dtau * chi * (JEq - M.1))) = _
        rw [h1, hmuChi_id]
        ring
      · ext j
        simp only [collisionMap_def, spatialPart_mkVec4, spatialPart_add, spatialPart_smul,
          PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spatialPart_apply,
          Prod.snd_add, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, add_zero,
          T2, Mscr, Mscr0, R, T3, UhatM]
        have h1 : M.2 j.succ - lam * muKappa *
            (UhatM.2 j.succ - (UhatStar.2 j.succ - dtau * kappa * M.2 j.succ)) =
            (1 - lam * muKappa * dtau * kappa) * M.2 j.succ -
              lam * muKappa * UhatM.2 j.succ + lam * muKappa * UhatStar.2 j.succ := by ring
        change M.2 j.succ - lam * muKappa *
            (UhatM.2 j.succ - (UhatStar.2 j.succ - dtau * kappa * M.2 j.succ)) = _
        rw [h1, hmuKappa_id]
        calc muKappa * W * M.2 j.succ - lam * muKappa * UhatM.2 j.succ +
              lam * muKappa * UhatStar.2 j.succ
            = lam * (ratio * muChi) * UhatStar.2 j.succ +
                (ratio * muChi) * (W * M.2 j.succ - lam * UhatM.2 j.succ) := by
              rw [hratio_mul]; ring
          _ = lam * muChi * (ratio * UhatStar.2 j.succ) +
                ratio * (muChi * (W * M.2 j.succ - lam * UhatM.2 j.succ)) := by ring
    rw [hsplit]
    exact realizable_add_closureRealizable_lagrangian hv hT2_l hMscr3.2 hT2_r hMscr3.1

/-- One step of the implicit collision fixed-point map preserves realizability and Lagrangian
orthogonality under exact closure whenever $0 \le \lambda \le (1 + \|v\|)^{-1}$,
$\Delta\tau \ge 0$, $0 \le \chi \le \kappa$, and $\mathcal{J}_{\mathrm{Eq}} \ge 0$. -/
theorem lemma_realizable_collision_solver {v : Vec3} {ε lam dtau chi kappa JEq : ℝ}
    {f : Sphere2 → ℝ} {Ustar : MomentPair} {K : MomentPair → Matrix (Fin 4) (Fin 4) ℝ}
    (hv : ‖v‖ < 1) (hε : 0 < ε) (hf : IsRealizableDist f)
    (hK : K (momentJ ε f, momentH v ε f) = momentK v ε f)
    (hUe : IsEulerianMoment Ustar) (hUr : IsRealizable Ustar)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹)
    (hdtau : 0 ≤ dtau) (hchi : 0 ≤ chi) (hchikappa : chi ≤ kappa) (hJEq : 0 ≤ JEq) :
    IsRealizable (collisionMap v K lam dtau chi kappa JEq
        (conservedToHat v Ustar) (momentJ ε f, momentH v ε f)) ∧
      IsLagrangianMoment v (collisionMap v K lam dtau chi kappa JEq
        (conservedToHat v Ustar) (momentJ ε f, momentH v ε f)) := by
  have hML := prop_momentBoundsLagrangian hv hε hf
  exact collisionMap_realizable_of_residual hv hML.2 hML.1 hUe hUr hlam0 hdtau hchi hchikappa hJEq
    (exact_collision_residual_closureRealizable hv hε hf hK hlam0 hlam1)

/-! ### Section 4.5: Lemma 12 (Algebraic Minerbo Closure Realizability) -/

/-- Core polynomial inequality for the algebraic Minerbo closure: for all flux factors
$h \in [0, 1]$ and all $s \in \mathbb{R}$ (in particular $|s| \le 1$), the quadratic form
controlling $\widehat{\mathcal{E}}^2 - \widehat{\mathcal{F}}_\mu\widehat{\mathcal{F}}^\mu$ is
nonnegative. -/
theorem sufficientCondition_nonneg {h s : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 ≤ (1 - h ^ 2 - (1 - eddingtonFactor h) ^ 2 / 4) +
      2 * (1 - eddingtonFactor h) * s * h +
      (h ^ 2 - (1 + eddingtonFactor h) * (3 * eddingtonFactor h - 1) / 4) * s ^ 2 := by
  rcases eq_or_lt_of_le hh0 with rfl | hh_pos
  · simp [eddingtonFactor_def]; norm_num
  · rcases eq_or_lt_of_le hh1 with rfl | hh_lt1
    · simp [eddingtonFactor_def]; norm_num
    · set c0 : ℝ := 1 - h ^ 2 - (1 - eddingtonFactor h) ^ 2 / 4
      set c1 : ℝ := 2 * (1 - eddingtonFactor h) * h
      set c2 : ℝ := h ^ 2 - (1 + eddingtonFactor h) * (3 * eddingtonFactor h - 1) / 4
      have hc2_eq : c2 = h ^ 2 * (1 - h) *
          (9 * h ^ 5 + 3 * h ^ 4 + 22 * h ^ 3 + 16 * h ^ 2 + 55 * h + 45) / 75 := by
        simp only [c2, eddingtonFactor_def]; ring
      have hdisc_eq : 4 * c0 * c2 - c1 ^ 2 =
          4 * h ^ 2 * (1 - h) ^ 4 * (3 * h ^ 2 + 5 * h + 10) *
            (3 * h ^ 4 - h ^ 3 + 3 * h ^ 2 + 15 * h + 10) *
            (9 * h ^ 4 + 12 * h ^ 3 + 34 * h ^ 2 + 50 * h + 15) / 16875 := by
        simp only [c0, c1, c2, eddingtonFactor_def]; ring
      have h1mh : 0 < 1 - h := sub_pos.mpr hh_lt1
      have hc2_pos : 0 < c2 := by rw [hc2_eq]; positivity
      have hfac2 : 0 ≤ 3 * h ^ 4 - h ^ 3 + 3 * h ^ 2 + 15 * h + 10 := by
        have : h ^ 3 ≤ h ^ 2 := by nlinarith
        nlinarith [sq_nonneg (h ^ 2)]
      have hdisc_nonneg : 0 ≤ 4 * c0 * c2 - c1 ^ 2 := by rw [hdisc_eq]; positivity
      have hquad : 4 * c2 * (c0 + c1 * s + c2 * s ^ 2) =
          (2 * c2 * s + c1) ^ 2 + (4 * c0 * c2 - c1 ^ 2) := by ring
      have hprod_nonneg : 0 ≤ 4 * c2 * (c0 + c1 * s + c2 * s ^ 2) := by
        rw [hquad]
        exact add_nonneg (sq_nonneg _) hdisc_nonneg
      have hgoal : 0 ≤ c0 + c1 * s + c2 * s ^ 2 :=
        nonneg_of_mul_nonneg_right hprod_nonneg (by linarith)
      simpa [c0, c1, c2, mul_assoc, mul_comm, mul_left_comm] using hgoal

private def vPerp (v : Vec3) : Vec4 :=
  mkVec4 (lorentzW v ^ 2 * ‖v‖ ^ 2) (lorentzW v ^ 2 • v)

private lemma minkowskiNormSq_vPerp {v : Vec3} (hv : ‖v‖ < 1) :
    minkowskiNormSq (vPerp v) = lorentzW v ^ 2 * ‖v‖ ^ 2 := by
  have hW : lorentzW v ^ 2 * (1 - ‖v‖ ^ 2) = 1 := lorentzW_sq_mul_one_sub hv
  rw [vPerp, minkowskiNormSq_eq, mkVec4_zero, spatialPart_mkVec4, norm_smul, Real.norm_eq_abs,
    abs_of_pos (sq_pos_of_pos (lorentzW_pos hv)), mul_pow]
  linear_combination (lorentzW v ^ 2 * ‖v‖ ^ 2) * hW

private lemma minkowskiInner_vPerp {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (hM : IsLagrangianMoment v M) :
    minkowskiInner M.2 (vPerp v) = ⟪v, spatialPart M.2⟫ := by
  have hW : lorentzW v ^ 2 * (1 - ‖v‖ ^ 2) = 1 := lorentzW_sq_mul_one_sub hv
  rw [vPerp, minkowskiInner_eq, mkVec4_zero, spatialPart_mkVec4,
    (isLagrangianMoment_iff hv).mp hM, inner_smul_right, real_inner_comm v (spatialPart M.2)]
  linear_combination ⟪v, spatialPart M.2⟫ * hW

private lemma primToHat_algebraic_vec_eq {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (hM : IsLagrangianMoment v M) :
    (primToHat v (algebraicPressureTensor v M) M).2 =
      (lorentzW v + (((1 : ℝ) / 5) * (3 - Real.sqrt (minkowskiNormSq M.2) / M.1 +
          3 * (Real.sqrt (minkowskiNormSq M.2) / M.1) ^ 2) / M.1) * ⟪v, spatialPart M.2⟫) • M.2 +
        (((1 - eddingtonFactor (Real.sqrt (minkowskiNormSq M.2) / M.1)) / 2) * M.1) • vPerp v := by
  set Hnorm := Real.sqrt (minkowskiNormSq M.2)
  set h := Hnorm / M.1
  set k := eddingtonFactor h
  set cH := ((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) / M.1
  have hW : lorentzW v ^ 2 * (1 - ‖v‖ ^ 2) = 1 := lorentzW_sq_mul_one_sub hv
  have hvn : ∑ i : Fin 3, v i * v i = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [sq]
  have hvH : ∑ i : Fin 3, v i * M.2 i.succ = ⟪v, spatialPart M.2⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [RCLike.inner_apply, spatialPart_apply, mul_comm]
  have hsp : spatialPart (primToHat v (algebraicPressureTensor v M) M).2 =
      spatialPart ((lorentzW v + cH * ⟪v, spatialPart M.2⟫) • M.2 +
        (((1 - k) / 2) * M.1) • vPerp v) := by
    ext j
    simp only [primToHat_def, spatialPart_mkVec4, spatialPart_add, spatialPart_smul,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, spatialPart_apply, vPerp,
      algebraicPressureTensor_apply, lagrangianProjContra_apply, minkowskiSign_succ,
      uFourVec_succ]
    have hsum1 : ∑ i : Fin 3, v i * ((if j.succ = i.succ then (1 : ℝ) else 0) +
        lorentzW v * v j * (lorentzW v * v i)) = lorentzW v ^ 2 * v j := by
      have hterm : ∀ i : Fin 3,
          v i * ((if j.succ = i.succ then (1 : ℝ) else 0) +
            lorentzW v * v j * (lorentzW v * v i)) =
          (if j = i then v i else 0) + lorentzW v ^ 2 * v j * (v i * v i) := fun i => by
        by_cases hji : j = i
        · subst hji; simp; ring
        · have hne : j.succ ≠ i.succ := fun h' => hji (Fin.succ_injective _ h')
          simp [hji, hne]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum, hvn]
      linear_combination -v j * hW
    have hsum2 : ∑ i : Fin 3, v i * (M.2 j.succ * M.2 i.succ / M.1) =
        (M.2 j.succ / M.1) * ⟪v, spatialPart M.2⟫ := by
      rw [← hvH, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsplit_sum : ∑ i : Fin 3, v i *
        (((1 - k) / 2) * M.1 * ((if j.succ = i.succ then (1 : ℝ) else 0) +
          lorentzW v * v j * (lorentzW v * v i)) +
          ((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) * (M.2 j.succ * M.2 i.succ / M.1)) =
        ((1 - k) / 2) * M.1 * (lorentzW v ^ 2 * v j) +
          ((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) * ((M.2 j.succ / M.1) * ⟪v, spatialPart M.2⟫) := by
      have hterm : ∀ i : Fin 3,
          v i * (((1 - k) / 2) * M.1 * ((if j.succ = i.succ then (1 : ℝ) else 0) +
              lorentzW v * v j * (lorentzW v * v i)) +
            ((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) * (M.2 j.succ * M.2 i.succ / M.1)) =
          (((1 - k) / 2) * M.1) * (v i * ((if j.succ = i.succ then (1 : ℝ) else 0) +
              lorentzW v * v j * (lorentzW v * v i))) +
          (((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2)) * (v i * (M.2 j.succ * M.2 i.succ / M.1)) :=
        fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hsum1, hsum2]
    change lorentzW v * M.2 j.succ + ∑ i : Fin 3, v i *
        (((1 - k) / 2) * M.1 * ((if j.succ = i.succ then (1 : ℝ) else 0) +
          lorentzW v * v j * (lorentzW v * v i)) +
          ((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) * (M.2 j.succ * M.2 i.succ / M.1)) = _
    rw [hsplit_sum]
    dsimp only [cH]
    ring
  apply vec4_eq_of_isLagrangianMoment (v := v)
  · simp [primToHat_def]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, spatialPart_add, spatialPart_smul,
      inner_add_right, inner_smul_right, vPerp, mkVec4_zero, spatialPart_mkVec4,
      real_inner_self_eq_norm_sq, (isLagrangianMoment_iff hv).mp hM]
  · exact hsp

private def algebraicDirCosine (v : Vec3) (M : MomentPair) : ℝ :=
  let Hnorm := Real.sqrt (minkowskiNormSq M.2)
  if Hnorm = 0 then 0 else ⟪v, spatialPart M.2⟫ / (lorentzW v * Hnorm)

private lemma algebraicDirCosine_spec {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (hM_lag : IsLagrangianMoment v M) (hM_r : IsRealizable M) :
    let h := Real.sqrt (minkowskiNormSq M.2) / M.1
    0 ≤ h ∧ h ≤ 1 ∧ |algebraicDirCosine v M| ≤ ‖v‖ ∧
      ⟪v, spatialPart M.2⟫ = lorentzW v * algebraicDirCosine v M * h * M.1 := by
  dsimp only
  have hMr' := isRealizable_def ▸ hM_r
  have hWpos : 0 < lorentzW v := lorentzW_pos hv
  have hJpos : 0 < M.1 := hMr'.1
  have hJne : M.1 ≠ 0 := ne_of_gt hJpos
  set Hnorm := Real.sqrt (minkowskiNormSq M.2)
  have hvH_abs : |⟪v, spatialPart M.2⟫| ≤ lorentzW v * ‖v‖ * Hnorm :=
    abs_inner_v_le_of_isLagrangianMoment hv hM_lag
  refine ⟨div_nonneg (Real.sqrt_nonneg _) (le_of_lt hJpos),
    (div_le_one hJpos).mpr hMr'.2.2, ?_, ?_⟩
  · dsimp only [algebraicDirCosine]
    split_ifs with h0
    · simp [norm_nonneg]
    · have hWHpos : 0 < lorentzW v * Hnorm :=
        mul_pos hWpos (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0))
      rw [abs_div, abs_of_pos hWHpos, div_le_iff₀ hWHpos]
      linarith
  · dsimp only [algebraicDirCosine]
    split_ifs with h0
    · have h0' : Hnorm = 0 := h0
      rw [h0', mul_zero] at hvH_abs
      have hzero : ⟪v, spatialPart M.2⟫ = 0 := abs_nonpos_iff.mp hvH_abs
      rw [hzero]; ring
    · have hWHne : lorentzW v * Real.sqrt (minkowskiNormSq M.2) ≠ 0 :=
        mul_ne_zero (ne_of_gt hWpos) h0
      dsimp only [Hnorm]
      field_simp [hWHne, hJne]

/-- Unified Minkowski norm-square formula for linear combinations `α • (W • M.2) + β • (K M *ᵥ v)`
under the algebraic Minerbo closure. -/
private lemma algebraic_normSq_lincomb {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (hM_lag : IsLagrangianMoment v M) (hM_r : IsRealizable M) (α β : ℝ) :
    let Hnorm := Real.sqrt (minkowskiNormSq M.2)
    let h := Hnorm / M.1
    let k := eddingtonFactor h
    let W := lorentzW v
    let s := algebraicDirCosine v M
    let cH := ((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) / M.1
    minkowskiNormSq
      ((α * W + β * cH * ⟪v, spatialPart M.2⟫) • M.2 + (β * (((1 - k) / 2) * M.1)) • vPerp v) =
      (W * M.1) ^ 2 *
        ((α * h + β * ((3 * k - 1) / 2) * s) ^ 2 +
          (α * h + β * ((3 * k - 1) / 2) * s) * (β * (1 - k)) * s +
          (β * ((1 - k) / 2)) ^ 2 * ‖v‖ ^ 2) := by
  dsimp only
  have hMr' := isRealizable_def ▸ hM_r
  have hspec := algebraicDirCosine_spec hv hM_lag hM_r
  have hJne : M.1 ≠ 0 := ne_of_gt hMr'.1
  set Hnorm := Real.sqrt (minkowskiNormSq M.2)
  set h := Hnorm / M.1
  set k := eddingtonFactor h
  set W := lorentzW v
  set s := algebraicDirCosine v M
  set cH := ((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) / M.1
  have hHnorm_sq : minkowskiNormSq M.2 = Hnorm ^ 2 := (Real.sq_sqrt hMr'.2.1).symm
  have hHnorm_eq : Hnorm = h * M.1 := (div_mul_cancel₀ Hnorm hJne).symm
  have hvH_eq : ⟪v, spatialPart M.2⟫ = W * s * h * M.1 := hspec.2.2.2
  have hcH_mul : cH * (W * s * h * M.1) * Hnorm = W * M.1 * ((3 * k - 1) / 2 * s) := by
    have h3k : 3 * k - 1 = (2 : ℝ) / 5 * h ^ 2 * (3 - h + 3 * h ^ 2) := by
      simp only [k, eddingtonFactor_def]; ring
    rw [h3k, hHnorm_eq]
    dsimp only [cH]
    field_simp [hJne]
  have haH : (α * W + β * cH * ⟪v, spatialPart M.2⟫) * Hnorm =
      W * M.1 * (α * h + β * ((3 * k - 1) / 2) * s) := by
    rw [hvH_eq, add_mul]
    have h1 : β * cH * (W * s * h * M.1) * Hnorm = β * (cH * (W * s * h * M.1) * Hnorm) := by ring
    rw [h1, hcH_mul, hHnorm_eq]
    ring
  have ha_sq : (α * W + β * cH * ⟪v, spatialPart M.2⟫) ^ 2 * Hnorm ^ 2 =
      (W * M.1) ^ 2 * (α * h + β * ((3 * k - 1) / 2) * s) ^ 2 := by
    have h2 := congr_arg (· ^ 2) haH
    linarith [h2]
  have hab : 2 * (α * W + β * cH * ⟪v, spatialPart M.2⟫) * (β * (((1 - k) / 2) * M.1)) *
      ⟪v, spatialPart M.2⟫ =
      (W * M.1) ^ 2 * ((α * h + β * ((3 * k - 1) / 2) * s) * (β * (1 - k)) * s) := by
    by_cases h0 : Hnorm = 0
    · have hs0 : s = 0 := by
        dsimp only [s, algebraicDirCosine]
        exact ite_eq_left_iff.mpr fun hne =>
          absurd (show Real.sqrt (minkowskiNormSq M.2) = 0 from h0) hne
      rw [hvH_eq, hs0]; ring
    · have hmul : (α * W + β * cH * ⟪v, spatialPart M.2⟫) * ⟪v, spatialPart M.2⟫ =
          W ^ 2 * M.1 * (α * h + β * ((3 * k - 1) / 2) * s) * s := by
        have h2 : ⟪v, spatialPart M.2⟫ = Hnorm * (W * s) := by rw [hvH_eq, hHnorm_eq]; ring
        calc (α * W + β * cH * ⟪v, spatialPart M.2⟫) * ⟪v, spatialPart M.2⟫
            = ((α * W + β * cH * ⟪v, spatialPart M.2⟫) * Hnorm) * (W * s) := by rw [h2]; ring
          _ = (W * M.1 * (α * h + β * ((3 * k - 1) / 2) * s)) * (W * s) := by rw [haH]
          _ = W ^ 2 * M.1 * (α * h + β * ((3 * k - 1) / 2) * s) * s := by ring
      calc 2 * (α * W + β * cH * ⟪v, spatialPart M.2⟫) * (β * (((1 - k) / 2) * M.1)) *
              ⟪v, spatialPart M.2⟫
          = ((α * W + β * cH * ⟪v, spatialPart M.2⟫) * ⟪v, spatialPart M.2⟫) *
              (β * (1 - k) * M.1) := by ring
        _ = (W ^ 2 * M.1 * (α * h + β * ((3 * k - 1) / 2) * s) * s) *
              (β * (1 - k) * M.1) := by rw [hmul]
        _ = (W * M.1) ^ 2 *
              ((α * h + β * ((3 * k - 1) / 2) * s) * (β * (1 - k)) * s) := by ring
  rw [minkowskiInner_lincomb, minkowskiInner_vPerp hv hM_lag, minkowskiNormSq_vPerp hv,
    hHnorm_sq, ha_sq, hab]
  ring

/-- Step 1 of the algebraic Minerbo closure realizability theorem: `primToHat` applied with
`algebraicPressureTensor` maps realizable Lagrangian moments to realizable Lagrangian hat
moments. -/
theorem primToHat_algebraic_realizable {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (hM_lag : IsLagrangianMoment v M) (hM_r : IsRealizable M) :
    IsRealizable (primToHat v (algebraicPressureTensor v M) M) ∧
      IsLagrangianMoment v (primToHat v (algebraicPressureTensor v M) M) := by
  have hlag : IsLagrangianMoment v (primToHat v (algebraicPressureTensor v M) M) := by
    rw [isLagrangianMoment_iff hv]; simp [primToHat_def]
  obtain ⟨hh0, hh1, hs_abs, hvH_eq⟩ := algebraicDirCosine_spec hv hM_lag hM_r
  set h := Real.sqrt (minkowskiNormSq M.2) / M.1
  set k := eddingtonFactor h
  set W := lorentzW v
  set s := algebraicDirCosine v M
  have hEhat_eq : (primToHat v (algebraicPressureTensor v M) M).1 = W * M.1 * (1 + s * h) := by
    simp only [primToHat_def]; rw [hvH_eq]; ring
  have hEhat_pos : 0 < (primToHat v (algebraicPressureTensor v M) M).1 := by
    rw [hEhat_eq]
    have hs_lb : -‖v‖ ≤ s := (abs_le.mp hs_abs).1
    have hsh : -‖v‖ ≤ s * h := by nlinarith [norm_nonneg v]
    exact mul_pos (mul_pos (lorentzW_pos hv) (isRealizable_def ▸ hM_r).1) (by linarith)
  have hFhat_norm :
      minkowskiNormSq (primToHat v (algebraicPressureTensor v M) M).2 =
        (W * M.1) ^ 2 * ((h + (3 * k - 1) / 2 * s) ^ 2 +
          (h + (3 * k - 1) / 2 * s) * (1 - k) * s + ((1 - k) / 2) ^ 2 * ‖v‖ ^ 2) := by
    have hlin := algebraic_normSq_lincomb hv hM_lag hM_r 1 1
    have hvec := primToHat_algebraic_vec_eq hv hM_lag
    simp only [one_mul] at hlin
    rw [hvec]
    simpa [h, k, W, s] using hlin
  have hdiff_nonneg : 0 ≤ (primToHat v (algebraicPressureTensor v M) M).1 ^ 2 -
      minkowskiNormSq (primToHat v (algebraicPressureTensor v M) M).2 := by
    rw [hEhat_eq, hFhat_norm]
    have hP := sufficientCondition_nonneg (s := s) hh0 hh1
    have h1mv : 0 ≤ 1 - ‖v‖ ^ 2 := le_of_lt (one_sub_norm_sq_pos hv)
    have hident : (W * M.1 * (1 + s * h)) ^ 2 -
        (W * M.1) ^ 2 * ((h + (3 * k - 1) / 2 * s) ^ 2 +
          (h + (3 * k - 1) / 2 * s) * (1 - k) * s + ((1 - k) / 2) ^ 2 * ‖v‖ ^ 2) =
        (W * M.1) ^ 2 * (((1 - h ^ 2 - (1 - k) ^ 2 / 4) + 2 * (1 - k) * s * h +
          (h ^ 2 - (1 + k) * (3 * k - 1) / 4) * s ^ 2) +
          ((1 - k) / 2) ^ 2 * (1 - ‖v‖ ^ 2)) := by ring
    rw [hident]
    exact mul_nonneg (sq_nonneg _) (add_nonneg hP (mul_nonneg (sq_nonneg _) h1mv))
  refine ⟨isRealizable_iff_sq.mpr ⟨hEhat_pos,
    minkowskiNormSq_nonneg_of_isLagrangianMoment hv hlag, by linarith⟩, hlag⟩

/-- Step 2 of the algebraic closure realizability theorem: `hatToConserved` maps realizable
Lagrangian hat moments to realizable conserved Eulerian moments. -/
theorem hatToConserved_realizable {v : Vec3} (hv : ‖v‖ < 1) {Uhat : MomentPair}
    (hUhat_lag : IsLagrangianMoment v Uhat) (hUhat_r : IsRealizable Uhat) :
    IsRealizable (hatToConserved v Uhat) ∧ IsEulerianMoment (hatToConserved v Uhat) := by
  have hUr' := isRealizable_def ▸ hUhat_r
  have heul : IsEulerianMoment (hatToConserved v Uhat) :=
    isEulerianMoment_hatToConserved v Uhat
  have hE_pos : 0 < (hatToConserved v Uhat).1 := by
    simp only [hatToConserved_def]
    have hvF := abs_inner_v_le_of_isLagrangianMoment hv hUhat_lag
    have hlb : -(lorentzW v * ‖v‖ * Real.sqrt (minkowskiNormSq Uhat.2)) ≤
        ⟪v, spatialPart Uhat.2⟫ := (abs_le.mp hvF).1
    have hWpos : 0 < lorentzW v := lorentzW_pos hv
    have h1 : lorentzW v * ‖v‖ * Real.sqrt (minkowskiNormSq Uhat.2) ≤
        lorentzW v * ‖v‖ * Uhat.1 :=
      mul_le_mul_of_nonneg_left hUr'.2.2 (mul_nonneg (le_of_lt hWpos) (norm_nonneg v))
    have h2 : lorentzW v * ‖v‖ * Uhat.1 < lorentzW v * Uhat.1 := by
      have : lorentzW v * ‖v‖ < lorentzW v := by nlinarith
      exact mul_lt_mul_of_pos_right this hUr'.1
    linarith
  have hdiff := minkowski_diff_hatToConserved hv hUhat_lag
  have hU_sq := (isRealizable_iff_sq.mp hUhat_r).2.2
  have hnorm_nonneg : 0 ≤ minkowskiNormSq (hatToConserved v Uhat).2 := by
    rw [minkowskiNormSq_of_isEulerianMoment heul]
    exact sq_nonneg _
  refine ⟨isRealizable_iff_sq.mpr ⟨hE_pos, hnorm_nonneg, by linarith⟩, heul⟩

/-- Conserved Eulerian moments reconstructed via the algebraic Minerbo closure from realizable
Lagrangian moments are realizable and Eulerian. -/
theorem lemma_12 {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (hM_lag : IsLagrangianMoment v M) (hM_r : IsRealizable M) :
    IsRealizable (hatToConserved v (primToHat v (algebraicPressureTensor v M) M)) ∧
      IsEulerianMoment (hatToConserved v (primToHat v (algebraicPressureTensor v M) M)) := by
  have h1 := primToHat_algebraic_realizable hv hM_lag hM_r
  exact hatToConserved_realizable hv h1.2 h1.1

/-! ### Algebraic-Closure Implicit Collision Solver, Iterates, and Limits -/

private lemma algebraic_residual_poly_eq (h u lam nv : ℝ) :
    let k := eddingtonFactor h
    let B := lam * nv
    let d := (1 - lam) - B
    ((1 - lam) - lam * (u * nv) * h) ^ 2 -
      (((1 - lam) * h + (-lam) * ((3 * k - 1) / 2) * (u * nv)) ^ 2 +
        ((1 - lam) * h + (-lam) * ((3 * k - 1) / 2) * (u * nv)) * ((-lam) * (1 - k)) * (u * nv) +
        ((-lam) * ((1 - k) / 2)) ^ 2 * nv ^ 2) =
      B ^ 2 * ((1 - h ^ 2 - (1 - k) ^ 2 / 4) + 2 * (1 - k) * (-u) * h +
        (h ^ 2 - (1 + k) * (3 * k - 1) / 4) * (-u) ^ 2) +
      d ^ 2 * (1 - h ^ 2) +
      d * (2 * B * (1 - h) / 15) *
        (15 * (1 + h) - u * (6 * h ^ 4 + 4 * h ^ 3 + 10 * h ^ 2 + 10 * h)) := by
  simp only [eddingtonFactor_def]
  ring

private lemma algebraic_collision_residual_closureRealizable {v : Vec3} (hv : ‖v‖ < 1)
    {M : MomentPair} (hM_lag : IsLagrangianMoment v M) (hM_r : IsRealizable M)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹) :
    let UhatM := primToHat v (algebraicPressureTensor v M) M
    let R : MomentPair := (lorentzW v * M.1 - lam * UhatM.1, lorentzW v • M.2 - lam • UhatM.2)
    IsClosureRealizable R ∧ IsLagrangianMoment v R := by
  dsimp only
  set UhatM := primToHat v (algebraicPressureTensor v M) M
  set R : MomentPair := (lorentzW v * M.1 - lam * UhatM.1, lorentzW v • M.2 - lam • UhatM.2)
  have hUhatM_lag : IsLagrangianMoment v UhatM := by
    rw [isLagrangianMoment_iff hv]; simp [UhatM, primToHat_def]
  have hR_lag : IsLagrangianMoment v R := by
    have hR_eq : R = lorentzW v • M + (-lam) • UhatM := by
      ext
      · simp [R]; ring
      · simp [R, sub_eq_add_neg]
    rw [hR_eq]
    exact isLagrangianMoment_add (isLagrangianMoment_smul hM_lag _)
      (isLagrangianMoment_smul hUhatM_lag _)
  obtain ⟨hh0, hh1, hs_abs, hvH_eq⟩ := algebraicDirCosine_spec hv hM_lag hM_r
  set h := Real.sqrt (minkowskiNormSq M.2) / M.1
  set k := eddingtonFactor h
  set W := lorentzW v
  set s := algebraicDirCosine v M
  have hlamv : lam * (1 + ‖v‖) ≤ 1 := by
    have hpos : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
    calc lam * (1 + ‖v‖) ≤ (1 + ‖v‖)⁻¹ * (1 + ‖v‖) :=
          mul_le_mul_of_nonneg_right hlam1 (le_of_lt hpos)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
  have hR1_eq : R.1 = W * M.1 * ((1 - lam) - lam * s * h) := by
    simp only [R, UhatM, primToHat_def]; rw [hvH_eq]; ring
  have hR1_nonneg : 0 ≤ R.1 := by
    rw [hR1_eq]
    have hs_ub : s ≤ ‖v‖ := (abs_le.mp hs_abs).2
    have hsh : s * h ≤ ‖v‖ := by nlinarith [norm_nonneg v]
    exact mul_nonneg
      (mul_nonneg (le_of_lt (lorentzW_pos hv)) (le_of_lt (isRealizable_def ▸ hM_r).1))
      (by nlinarith)
  have hR2_eq : R.2 =
      ((1 - lam) * W + (-lam) * (((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) / M.1) *
          ⟪v, spatialPart M.2⟫) • M.2 +
        ((-lam) * (((1 - k) / 2) * M.1)) • vPerp v := by
    dsimp only [R, UhatM]
    rw [primToHat_algebraic_vec_eq hv hM_lag]
    ext μ
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, W, h, k]
    ring
  have hR2_norm : minkowskiNormSq R.2 =
      (W * M.1) ^ 2 *
        (((1 - lam) * h + (-lam) * ((3 * k - 1) / 2) * s) ^ 2 +
          ((1 - lam) * h + (-lam) * ((3 * k - 1) / 2) * s) * ((-lam) * (1 - k)) * s +
          ((-lam) * ((1 - k) / 2)) ^ 2 * ‖v‖ ^ 2) := by
    rw [hR2_eq]
    simpa [h, k, W, s] using algebraic_normSq_lincomb hv hM_lag hM_r (1 - lam) (-lam)
  have hQ_nonneg : 0 ≤ ((1 - lam) - lam * s * h) ^ 2 -
      (((1 - lam) * h + (-lam) * ((3 * k - 1) / 2) * s) ^ 2 +
        ((1 - lam) * h + (-lam) * ((3 * k - 1) / 2) * s) * ((-lam) * (1 - k)) * s +
        ((-lam) * ((1 - k) / 2)) ^ 2 * ‖v‖ ^ 2) := by
    rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
    · have hs0 : s = 0 := abs_nonpos_iff.mp (by linarith)
      rw [← hv0, hs0]
      have hsimp : ((1 - lam) - lam * 0 * h) ^ 2 -
          (((1 - lam) * h + (-lam) * ((3 * k - 1) / 2) * 0) ^ 2 +
            ((1 - lam) * h + (-lam) * ((3 * k - 1) / 2) * 0) * ((-lam) * (1 - k)) * 0 +
            ((-lam) * ((1 - k) / 2)) ^ 2 * 0 ^ 2) = (1 - lam) ^ 2 * (1 - h ^ 2) := by ring
      rw [hsimp]
      exact mul_nonneg (sq_nonneg _) (by nlinarith)
    · set u := s / ‖v‖
      have hu_abs : |u| ≤ 1 := by
        rw [abs_div, abs_of_pos hvpos, div_le_one hvpos]
        exact hs_abs
      have hs_eq : s = u * ‖v‖ := (div_mul_cancel₀ s (ne_of_gt hvpos)).symm
      set B := lam * ‖v‖
      set d := (1 - lam) - B
      have hB0 : 0 ≤ B := mul_nonneg hlam0 (le_of_lt hvpos)
      have hd0 : 0 ≤ d := by dsimp only [d, B]; linarith
      have hP := sufficientCondition_nonneg (s := -u) hh0 hh1
      have hlin_fac : 0 ≤ 15 * (1 + h) - u * (6 * h ^ 4 + 4 * h ^ 3 + 10 * h ^ 2 + 10 * h) := by
        have hpoly_nonneg : 0 ≤ 6 * h ^ 4 + 4 * h ^ 3 + 10 * h ^ 2 + 10 * h := by positivity
        have hu1 : u ≤ 1 := (abs_le.mp hu_abs).2
        have hbound : u * (6 * h ^ 4 + 4 * h ^ 3 + 10 * h ^ 2 + 10 * h) ≤
            6 * h ^ 4 + 4 * h ^ 3 + 10 * h ^ 2 + 10 * h := by nlinarith
        have hrem : 15 * (1 + h) - (6 * h ^ 4 + 4 * h ^ 3 + 10 * h ^ 2 + 10 * h) =
            (1 - h) * (6 * h ^ 3 + 10 * h ^ 2 + 20 * h + 15) := by ring
        have hrem0 : 0 ≤ (1 - h) * (6 * h ^ 3 + 10 * h ^ 2 + 20 * h + 15) :=
          mul_nonneg (sub_nonneg.mpr hh1) (by positivity)
        linarith
      rw [hs_eq]
      have hdecomp := algebraic_residual_poly_eq h u lam ‖v‖
      dsimp only at hdecomp
      rw [hdecomp]
      have h1mh : 0 ≤ 1 - h := sub_nonneg.mpr hh1
      have h1mh2 : 0 ≤ 1 - h ^ 2 := by
        rw [show 1 - h ^ 2 = (1 - h) * (1 + h) by ring]
        exact mul_nonneg h1mh (by linarith only [hh0])
      exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg B) hP)
        (mul_nonneg (sq_nonneg d) h1mh2))
        (mul_nonneg (mul_nonneg hd0 (by positivity)) hlin_fac)
  have hdiff_nonneg : 0 ≤ R.1 ^ 2 - minkowskiNormSq R.2 := by
    rw [hR1_eq, hR2_norm]
    have hmul : (W * M.1 * ((1 - lam) - lam * s * h)) ^ 2 -
        (W * M.1) ^ 2 *
          (((1 - lam) * h + (-lam) * ((3 * k - 1) / 2) * s) ^ 2 +
            ((1 - lam) * h + (-lam) * ((3 * k - 1) / 2) * s) * ((-lam) * (1 - k)) * s +
            ((-lam) * ((1 - k) / 2)) ^ 2 * ‖v‖ ^ 2) =
        (W * M.1) ^ 2 * (((1 - lam) - lam * s * h) ^ 2 -
          (((1 - lam) * h + (-lam) * ((3 * k - 1) / 2) * s) ^ 2 +
            ((1 - lam) * h + (-lam) * ((3 * k - 1) / 2) * s) * ((-lam) * (1 - k)) * s +
            ((-lam) * ((1 - k) / 2)) ^ 2 * ‖v‖ ^ 2)) := by ring
    rw [hmul]
    exact mul_nonneg (sq_nonneg _) hQ_nonneg
  have hR2_nonneg : 0 ≤ minkowskiNormSq R.2 :=
    minkowskiNormSq_nonneg_of_isLagrangianMoment hv hR_lag
  refine ⟨?_, hR_lag⟩
  simp only [isClosureRealizable_def]
  refine ⟨hR1_nonneg, hR2_nonneg, ?_⟩
  rw [← Real.sqrt_sq hR1_nonneg]
  exact Real.sqrt_le_sqrt (by linarith)

/-- One step of the implicit collision fixed-point map under the algebraic Minerbo closure
preserves realizability and Lagrangian orthogonality for any realizable Lagrangian iterate `M`,
without requiring an underlying distribution function. -/
theorem lemma_realizable_collision_solver_algebraic {v : Vec3} {lam dtau chi kappa JEq : ℝ}
    {Ustar M : MomentPair} (hv : ‖v‖ < 1)
    (hM_lag : IsLagrangianMoment v M) (hM_r : IsRealizable M)
    (hUe : IsEulerianMoment Ustar) (hUr : IsRealizable Ustar)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹)
    (hdtau : 0 ≤ dtau) (hchi : 0 ≤ chi) (hchikappa : chi ≤ kappa) (hJEq : 0 ≤ JEq) :
    IsRealizable (collisionMap v (algebraicPressureTensor v) lam dtau chi kappa JEq
        (conservedToHat v Ustar) M) ∧
      IsLagrangianMoment v (collisionMap v (algebraicPressureTensor v) lam dtau chi kappa JEq
        (conservedToHat v Ustar) M) :=
  collisionMap_realizable_of_residual hv hM_lag hM_r hUe hUr hlam0 hdtau hchi hchikappa hJEq
    (algebraic_collision_residual_closureRealizable hv hM_lag hM_r hlam0 hlam1)

private lemma collisionMap_fst_ge_algebraic {v : Vec3} {lam dtau chi kappa JEq : ℝ}
    {Ustar M : MomentPair} (hv : ‖v‖ < 1)
    (hM_lag : IsLagrangianMoment v M) (hM_r : IsRealizable M)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹)
    (hdtau : 0 ≤ dtau) (hchi : 0 ≤ chi) (hJEq : 0 ≤ JEq) :
    lam * (lorentzW v + lam * dtau * chi)⁻¹ * (conservedToHat v Ustar).1 ≤
      (collisionMap v (algebraicPressureTensor v) lam dtau chi kappa JEq
        (conservedToHat v Ustar) M).1 := by
  set W := lorentzW v
  set muChi := (W + lam * dtau * chi)⁻¹
  have hWpos : 0 < W := lorentzW_pos hv
  have hldc : 0 ≤ lam * dtau * chi := by positivity
  have hdenChi_pos : 0 < W + lam * dtau * chi := by linarith
  have hmuChi_pos : 0 < muChi := inv_pos.mpr hdenChi_pos
  have hmuChi_id : 1 - lam * muChi * dtau * chi = muChi * W := by
    have hne : W + lam * dtau * chi ≠ 0 := ne_of_gt hdenChi_pos
    dsimp only [muChi]; field_simp [hne]; ring
  have hR := algebraic_collision_residual_closureRealizable hv hM_lag hM_r hlam0 hlam1
  have hR1 : 0 ≤ W * M.1 - lam * (primToHat v (algebraicPressureTensor v M) M).1 :=
    (isClosureRealizable_def ▸ hR.1).1
  have hT3 : 0 ≤ lam * muChi * dtau * chi * JEq := by positivity
  simp only [collisionMap_def]
  have h1 : M.1 - lam * muChi *
      ((primToHat v (algebraicPressureTensor v M) M).1 -
        ((conservedToHat v Ustar).1 + dtau * chi * (JEq - M.1))) =
      lam * muChi * (conservedToHat v Ustar).1 +
        muChi * (W * M.1 - lam * (primToHat v (algebraicPressureTensor v M) M).1) +
        lam * muChi * dtau * chi * JEq := by
    have h2 : M.1 - lam * muChi *
        ((primToHat v (algebraicPressureTensor v M) M).1 -
          ((conservedToHat v Ustar).1 + dtau * chi * (JEq - M.1))) =
        (1 - lam * muChi * dtau * chi) * M.1 -
          lam * muChi * (primToHat v (algebraicPressureTensor v M) M).1 +
          lam * muChi * (conservedToHat v Ustar).1 + lam * muChi * dtau * chi * JEq := by ring
    rw [h2, hmuChi_id]
    ring
  change lam * muChi * (conservedToHat v Ustar).1 ≤ M.1 - lam * muChi *
      ((primToHat v (algebraicPressureTensor v M) M).1 -
        ((conservedToHat v Ustar).1 + dtau * chi * (JEq - M.1)))
  rw [h1]
  nlinarith

/-- Every iterate of the algebraic-closure implicit collision map starting from a realizable
Lagrangian moment pair remains realizable and Lagrangian. -/
theorem collisionMap_iterate_realizable_algebraic {v : Vec3} {lam dtau chi kappa JEq : ℝ}
    {Ustar M₀ : MomentPair} (hv : ‖v‖ < 1)
    (hM₀_lag : IsLagrangianMoment v M₀) (hM₀_r : IsRealizable M₀)
    (hUe : IsEulerianMoment Ustar) (hUr : IsRealizable Ustar)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹)
    (hdtau : 0 ≤ dtau) (hchi : 0 ≤ chi) (hchikappa : chi ≤ kappa) (hJEq : 0 ≤ JEq)
    (k : ℕ) :
    let Q := collisionMap v (algebraicPressureTensor v) lam dtau chi kappa JEq
      (conservedToHat v Ustar)
    IsRealizable (Q^[k] M₀) ∧ IsLagrangianMoment v (Q^[k] M₀) := by
  dsimp only
  induction k with
  | zero => exact ⟨hM₀_r, hM₀_lag⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact lemma_realizable_collision_solver_algebraic hv ih.2 ih.1 hUe hUr hlam0 hlam1
      hdtau hchi hchikappa hJEq

/-- Every iterate of the algebraic-closure implicit collision map initialized at
`conservedToHat v Ustar` remains realizable and Lagrangian. -/
theorem collisionMap_iterate_from_conservedToHat_realizable_algebraic
    {v : Vec3} {lam dtau chi kappa JEq : ℝ} {Ustar : MomentPair}
    (hv : ‖v‖ < 1) (hUe : IsEulerianMoment Ustar) (hUr : IsRealizable Ustar)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹)
    (hdtau : 0 ≤ dtau) (hchi : 0 ≤ chi) (hchikappa : chi ≤ kappa) (hJEq : 0 ≤ JEq)
    (k : ℕ) :
    let UhatStar := conservedToHat v Ustar
    let Q := collisionMap v (algebraicPressureTensor v) lam dtau chi kappa JEq UhatStar
    IsRealizable (Q^[k] UhatStar) ∧ IsLagrangianMoment v (Q^[k] UhatStar) := by
  have h0 := lemma_realizable_hat_moments hv hUe hUr
  exact collisionMap_iterate_realizable_algebraic hv h0.2 h0.1 hUe hUr hlam0 hlam1
    hdtau hchi hchikappa hJEq k

/-- Any limit of the algebraic-closure implicit collision iterates with strictly positive
relaxation parameter `lam > 0` is strictly realizable and Lagrangian. -/
theorem collisionMap_limit_realizable_algebraic {v : Vec3} {lam dtau chi kappa JEq : ℝ}
    {Ustar M₀ Mstar : MomentPair} (hv : ‖v‖ < 1)
    (hM₀_lag : IsLagrangianMoment v M₀) (hM₀_r : IsRealizable M₀)
    (hUe : IsEulerianMoment Ustar) (hUr : IsRealizable Ustar)
    (hlam_pos : 0 < lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹)
    (hdtau : 0 ≤ dtau) (hchi : 0 ≤ chi) (hchikappa : chi ≤ kappa) (hJEq : 0 ≤ JEq)
    (htend : Filter.Tendsto
      (fun k => (collisionMap v (algebraicPressureTensor v) lam dtau chi kappa JEq
        (conservedToHat v Ustar))^[k] M₀)
      Filter.atTop (nhds Mstar)) :
    IsRealizable Mstar ∧ IsLagrangianMoment v Mstar := by
  set Q := collisionMap v (algebraicPressureTensor v) lam dtau chi kappa JEq
    (conservedToHat v Ustar)
  have hiter : ∀ k : ℕ, IsRealizable (Q^[k] M₀) ∧ IsLagrangianMoment v (Q^[k] M₀) :=
    collisionMap_iterate_realizable_algebraic hv hM₀_lag hM₀_r hUe hUr
      (le_of_lt hlam_pos) hlam1 hdtau hchi hchikappa hJEq
  have hcont_fst : Continuous (fun M : MomentPair => M.1) := continuous_fst
  have hcont_coord : ∀ μ : Fin 4, Continuous (fun M : MomentPair => M.2 μ) := fun μ =>
    (continuous_apply μ).comp continuous_snd
  have hcont_vsp : Continuous (fun M : MomentPair => ⟪v, spatialPart M.2⟫) := by
    have heq : (fun M : MomentPair => ⟪v, spatialPart M.2⟫) =
        fun M => M.2 (0 : Fin 3).succ * v 0 + M.2 (1 : Fin 3).succ * v 1 +
          M.2 (2 : Fin 3).succ * v 2 := by
      ext M
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [spatialPart_apply]
    rw [heq]
    exact (((hcont_coord _).mul continuous_const).add
      ((hcont_coord _).mul continuous_const)).add ((hcont_coord _).mul continuous_const)
  have hcont_normSq : Continuous (fun M : MomentPair => minkowskiNormSq M.2) := by
    have heq : (fun M : MomentPair => minkowskiNormSq M.2) =
        fun M => -(M.2 0) ^ 2 +
          ((M.2 (0 : Fin 3).succ) ^ 2 + (M.2 (1 : Fin 3).succ) ^ 2 +
            (M.2 (2 : Fin 3).succ) ^ 2) := by
      ext M
      rw [minkowskiNormSq_eq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp [spatialPart_apply, sq]
    rw [heq]
    exact ((hcont_coord 0).pow 2).neg.add
      ((((hcont_coord _).pow 2).add ((hcont_coord _).pow 2)).add ((hcont_coord _).pow 2))
  have hlag_star : IsLagrangianMoment v Mstar := by
    rw [isLagrangianMoment_iff hv]
    have ht1 : Filter.Tendsto (fun k => (Q^[k] M₀).2 0) Filter.atTop (nhds (Mstar.2 0)) :=
      (hcont_coord 0).continuousAt.tendsto.comp htend
    have ht2 : Filter.Tendsto (fun k => ⟪v, spatialPart (Q^[k] M₀).2⟫) Filter.atTop
        (nhds ⟪v, spatialPart Mstar.2⟫) :=
      hcont_vsp.continuousAt.tendsto.comp htend
    have heq : (fun k => (Q^[k] M₀).2 0) = fun k => ⟪v, spatialPart (Q^[k] M₀).2⟫ := by
      ext k; exact (isLagrangianMoment_iff hv).mp (hiter k).2
    rw [heq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hUhat_pos : 0 < (conservedToHat v Ustar).1 :=
    (isRealizable_def ▸ (lemma_realizable_hat_moments hv hUe hUr).1).1
  set lb : ℝ := lam * (lorentzW v + lam * dtau * chi)⁻¹ * (conservedToHat v Ustar).1
  have hlb_pos : 0 < lb := by
    have hWpos : 0 < lorentzW v := lorentzW_pos hv
    have hldc : 0 ≤ lam * dtau * chi := by positivity
    have hden : 0 < lorentzW v + lam * dtau * chi := by linarith
    exact mul_pos (mul_pos hlam_pos (inv_pos.mpr hden)) hUhat_pos
  have hfst_ge : lb ≤ Mstar.1 := by
    have ht : Filter.Tendsto (fun k => (Q^[k] M₀).1) Filter.atTop (nhds Mstar.1) :=
      hcont_fst.continuousAt.tendsto.comp htend
    refine ge_of_tendsto ht (Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_succ_apply']
    exact collisionMap_fst_ge_algebraic hv (hiter m).2 (hiter m).1
      (le_of_lt hlam_pos) hlam1 hdtau hchi hJEq
  have hgap_nonneg : 0 ≤ Mstar.1 ^ 2 - minkowskiNormSq Mstar.2 := by
    have hcont_gap : Continuous (fun M : MomentPair => M.1 ^ 2 - minkowskiNormSq M.2) :=
      (hcont_fst.pow 2).sub hcont_normSq
    have ht : Filter.Tendsto (fun k => (Q^[k] M₀).1 ^ 2 - minkowskiNormSq (Q^[k] M₀).2)
        Filter.atTop (nhds (Mstar.1 ^ 2 - minkowskiNormSq Mstar.2)) :=
      hcont_gap.continuousAt.tendsto.comp htend
    refine ge_of_tendsto ht (Filter.Eventually.of_forall fun k => ?_)
    have hsq := (isRealizable_iff_sq.mp (hiter k).1).2.2
    linarith
  refine ⟨isRealizable_iff_sq.mpr ⟨lt_of_lt_of_le hlb_pos hfst_ge,
    minkowskiNormSq_nonneg_of_isLagrangianMoment hv hlag_star, by linarith⟩, hlag_star⟩

end
end

end Papers.arxiv_2501_06388
