module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Shkolnikov, Peter Petrov, "$PSL_2$
   tropicalization and lines on surfaces", arXiv:2503.10182, https://arxiv.org/abs/2503.10182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10182.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Rpow

/-!
# Hyperbolic Amoeba, Spherical Coamoeba, Homotheties, and the Cone Picture

This module defines the hyperbolic amoeba map $\varkappa : PSL_2(\mathbb{C}) \to \mathbb{H}^3$,
the spherical coamoeba map $\varkappa^\circ : PSL_2(\mathbb{C}) \to PSU(2)$, the homotheties
$R_h$ on $\mathbb{H}^3$ and their lifts $\tilde{R}_h$ on $\mathbb{C}P^3$, the circle bundle
$\mathcal{S} \to Q(\mathbb{C})$, and the cone picture bijection `coneEquivCP3` between
`ConePoint` and $\mathbb{C}P^3$. All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2503_10182

open Matrix
open scoped ComplexConjugate LinearAlgebra.Projectivization MatrixOrder ComplexOrder

public section

/-! ### Amoeba, Coamoeba, and Homotheties -/

private noncomputable def chooseDetOne {K : Type*} [Field K] [IsAlgClosed K]
    {x : ℙ K (Mat2 K)} (hx : x ∈ psl2Set K) : Mat2 K :=
  (exists_rep_det_one hx).choose

private theorem chooseDetOne_ne_zero {K : Type*} [Field K] [IsAlgClosed K]
    {x : ℙ K (Mat2 K)} (hx : x ∈ psl2Set K) : chooseDetOne hx ≠ 0 :=
  (exists_rep_det_one hx).choose_spec.choose

private theorem chooseDetOne_det {K : Type*} [Field K] [IsAlgClosed K]
    {x : ℙ K (Mat2 K)} (hx : x ∈ psl2Set K) : (chooseDetOne hx).det = 1 :=
  (exists_rep_det_one hx).choose_spec.choose_spec.1

private theorem mk_chooseDetOne {K : Type*} [Field K] [IsAlgClosed K]
    {x : ℙ K (Mat2 K)} (hx : x ∈ psl2Set K) :
    Projectivization.mk K (chooseDetOne hx) (chooseDetOne_ne_zero hx) = x :=
  (exists_rep_det_one hx).choose_spec.choose_spec.2

/-- The Hermitian polar factor is invariant under negation. -/
@[simp]
theorem polarHerm_neg (A : Mat2 ℂ) : polarHerm (-A) = polarHerm A := by
  simp [polarHerm_def, Matrix.conjTranspose_neg]

/-- The unitary polar factor is odd under negation. -/
@[simp]
theorem polarUnit_neg (A : Mat2 ℂ) : polarUnit (-A) = -polarUnit A := by
  simp [polarUnit_def, polarHerm_neg]

/-- For $U \in SU(2)$, the Hermitian polar factor is the identity matrix. -/
theorem polarHerm_of_mem_su2 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    polarHerm (U : Mat2 ℂ) = 1 := by
  have hunit : (U : Mat2 ℂ) * (U : Mat2 ℂ)ᴴ = 1 := by
    have hu := Matrix.specialUnitaryGroup_le_unitaryGroup U.2
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hu
  rw [polarHerm_eq_of_det_one U.2.2, hunit]
  have htr : (1 : Mat2 ℂ).trace = 2 := by
    simp [Matrix.trace, Matrix.diag]
  rw [htr, show ((2 : ℂ).re + 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- For $U \in SU(2)$, the unitary polar factor is $U$ itself. -/
theorem polarUnit_of_mem_su2 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    polarUnit (U : Mat2 ℂ) = (U : Mat2 ℂ) := by
  rw [polarUnit_def, polarHerm_of_mem_su2 U]
  simp

/-- The hyperbolic amoeba map $\varkappa : PSL_2(\mathbb{C}) \to \mathbb{H}^3$, sending
$[A]_{\mathbb{C}^*}$ with $\det A = 1$ to $A A^*$. -/
noncomputable def amoebaMap (x : PSL2C) : Mat2 ℂ :=
  chooseDetOne x.2 * (chooseDetOne x.2)ᴴ

/-- Evaluation of `amoebaMap` on a determinant-$1$ representative. -/
theorem amoebaMap_mk {A : Mat2 ℂ} (hA : A.det = 1) :
    amoebaMap ⟨Projectivization.mk ℂ A (ne_zero_of_det_one hA),
      (mem_psl2Set_mk_iff _).mpr (by rw [hA]; exact one_ne_zero)⟩ = A * Aᴴ := by
  unfold amoebaMap
  set hx : Projectivization.mk ℂ A (ne_zero_of_det_one hA) ∈ psl2Set ℂ :=
    (mem_psl2Set_mk_iff _).mpr (by rw [hA]; exact one_ne_zero)
  rcases eq_or_eq_neg_of_mk_eq_of_det_one _ _ (chooseDetOne_det hx) hA (mk_chooseDetOne hx) with
    h | h
  · rw [h]
  · rw [h, Matrix.conjTranspose_neg, neg_mul_neg]

/-- The image of `amoebaMap` lies in $\mathbb{H}^3$. -/
theorem amoebaMap_mem_hyp3 (x : PSL2C) : amoebaMap x ∈ Hyp3 := by
  unfold amoebaMap
  have hdet := chooseDetOne_det x.2
  rw [mem_hyp3_iff]
  refine ⟨mul_conjTranspose_posDef_of_det_one hdet, ?_⟩
  simp [Matrix.det_mul, hdet]

/-- The spherical coamoeba map $\varkappa^\circ : PSL_2(\mathbb{C}) \to PSU(2)$, sending
$[A]_{\mathbb{C}^*}$ with $\det A = 1$ to the class of its unitary polar factor. -/
noncomputable def coamoebaMap (x : PSL2C) : PSU2 :=
  su2ToPSU2 ⟨polarUnit (chooseDetOne x.2), polarUnit_mem_su2 (chooseDetOne_det x.2)⟩

/-- Evaluation of `coamoebaMap` on a determinant-$1$ representative. -/
theorem coamoebaMap_mk {A : Mat2 ℂ} (hA : A.det = 1) :
    coamoebaMap ⟨Projectivization.mk ℂ A (ne_zero_of_det_one hA),
      (mem_psl2Set_mk_iff _).mpr (by rw [hA]; exact one_ne_zero)⟩ =
      su2ToPSU2 ⟨polarUnit A, polarUnit_mem_su2 hA⟩ := by
  unfold coamoebaMap
  set hx : Projectivization.mk ℂ A (ne_zero_of_det_one hA) ∈ psl2Set ℂ :=
    (mem_psl2Set_mk_iff _).mpr (by rw [hA]; exact one_ne_zero)
  rw [su2ToPSU2_eq_iff]
  rcases eq_or_eq_neg_of_mk_eq_of_det_one _ _ (chooseDetOne_det hx) hA (mk_chooseDetOne hx) with
    h | h
  · left; exact congrArg polarUnit h
  · right; simp [h]

/-- `coamoebaMap` is a left inverse to `psu2ToCP3`. -/
@[simp]
theorem coamoebaMap_psu2ToCP3 (u : PSU2) :
    coamoebaMap ⟨psu2ToCP3 u, psu2ToCP3_mem_psl2Set u⟩ = u := by
  obtain ⟨U, rfl⟩ := su2ToPSU2_surjective u
  have hUdet : (U : Mat2 ℂ).det = 1 := U.2.2
  have hsub : (⟨psu2ToCP3 (su2ToPSU2 U), psu2ToCP3_mem_psl2Set (su2ToPSU2 U)⟩ : PSL2C) =
      ⟨Projectivization.mk ℂ U.1 (ne_zero_of_det_one hUdet),
        (mem_psl2Set_mk_iff _).mpr (by rw [hUdet]; exact one_ne_zero)⟩ := by
    apply Subtype.ext
    exact psu2ToCP3_su2ToPSU2 U
  rw [hsub, coamoebaMap_mk hUdet, su2ToPSU2_eq_iff]
  left
  exact polarUnit_of_mem_su2 U

/-- The homothety $R_h(P) = P^h$ on $\mathbb{H}^3$ centered at $I_2$. -/
noncomputable def homothety (h : ℝ) (P : Mat2 ℂ) : Mat2 ℂ := P ^ h

/-- Definitional unfolding of `homothety`. -/
theorem homothety_def (h : ℝ) (P : Mat2 ℂ) : homothety h P = P ^ h := by
  unfold homothety; rfl

/-- `homothety h` preserves $\mathbb{H}^3$. -/
theorem homothety_mem_hyp3 {P : Mat2 ℂ} (hP : P ∈ Hyp3) (h : ℝ) : homothety h P ∈ Hyp3 := by
  rcases (mem_hyp3_iff P).mp hP with ⟨hpd, hdet⟩
  rw [mem_hyp3_iff, homothety_def]
  refine ⟨?_, ?_⟩
  · rw [hpd.rpow_eq_exp_smul_cfc_log h]
    have hlog : (cfc Real.log P).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSelfAdjoint]
      exact cfc_predicate Real.log P
    have hsmul : (h • cfc Real.log P).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSelfAdjoint] at hlog ⊢
      exact (IsSelfAdjoint.all h).smul hlog
    exact hsmul.posDef_exp
  · rw [hpd.posSemidef.det_rpow, hdet]
    simp

/-- Determinant-$1$ preservation for `(polarHerm A) ^ h * polarUnit A`. -/
theorem det_rpow_polarHerm_mul_polarUnit {A : Mat2 ℂ} (hA : A.det = 1) (h : ℝ) :
    ((polarHerm A) ^ h * polarUnit A).det = 1 := by
  have hPh := homothety_mem_hyp3 (polarHerm_mem_hyp3 hA) h
  rw [mem_hyp3_iff, homothety_def] at hPh
  have hUdet : (polarUnit A).det = 1 := (polarUnit_mem_su2 hA).2
  rw [Matrix.det_mul, hPh.2, hUdet, one_mul]

/-- The lifted homothety $\tilde{R}_h : \mathbb{C}P^3 \to \mathbb{C}P^3$, acting by
$[PU]_{\mathbb{C}^*} \mapsto [P^h U]_{\mathbb{C}^*}$ on $PSL_2(\mathbb{C})$ and as the
identity on $Q(\mathbb{C})$. -/
noncomputable def homothetyLift (h : ℝ) (x : CP3) : CP3 := by
  classical
  exact if hx : x ∈ psl2Set ℂ then
    let A := chooseDetOne hx
    let hA := chooseDetOne_det hx
    Projectivization.mk ℂ ((polarHerm A) ^ h * polarUnit A)
      (ne_zero_of_det_one (det_rpow_polarHerm_mul_polarUnit hA h))
  else x

/-- Evaluation of `homothetyLift` on a determinant-$1$ representative in $PSL_2(\mathbb{C})$. -/
theorem homothetyLift_mk_of_det_one {A : Mat2 ℂ} (hA : A.det = 1) (h : ℝ) :
    homothetyLift h (Projectivization.mk ℂ A (ne_zero_of_det_one hA)) =
      Projectivization.mk ℂ ((polarHerm A) ^ h * polarUnit A)
        (ne_zero_of_det_one (det_rpow_polarHerm_mul_polarUnit hA h)) := by
  classical
  unfold homothetyLift
  have hx : Projectivization.mk ℂ A (ne_zero_of_det_one hA) ∈ psl2Set ℂ :=
    (mem_psl2Set_mk_iff _).mpr (by rw [hA]; exact one_ne_zero)
  split_ifs with h
  · rcases eq_or_eq_neg_of_mk_eq_of_det_one _ _ (chooseDetOne_det h) hA (mk_chooseDetOne h) with
      hB | hB
    · simp only [hB]
    · rw [Projectivization.mk_eq_mk_iff]
      refine ⟨-1, ?_⟩
      simp [hB]
  · exact absurd hx h

/-- `homothetyLift` acts as the identity on the quadric $Q(\mathbb{C})$. -/
theorem homothetyLift_of_mem_quadric {x : CP3} (hx : x ∈ quadric ℂ) (h : ℝ) :
    homothetyLift h x = x := by
  classical
  unfold homothetyLift
  have hnot : x ∉ psl2Set ℂ := by
    rw [psl2Set_def, Set.mem_compl_iff, not_not]
    exact hx
  simp [hnot]

/-- `homothetyLift` preserves $PSL_2(\mathbb{C})$. -/
theorem homothetyLift_mem_psl2Set {x : CP3} (hx : x ∈ psl2Set ℂ) (h : ℝ) :
    homothetyLift h x ∈ psl2Set ℂ := by
  classical
  unfold homothetyLift
  split_ifs
  rw [mem_psl2Set_mk_iff, det_rpow_polarHerm_mul_polarUnit (chooseDetOne_det hx) h]
  exact one_ne_zero

/-! ### Circle Bundle and Cone Picture -/

/-- The circle bundle $\mathcal{S} = \{ [B]_{\mathbb{R}^*} \mid \det B = 0 \}$ in
$\mathbb{P}_{\mathbb{R}}(\mathrm{Mat}_2(\mathbb{C}))$ over $Q(\mathbb{C})$. -/
abbrev CircleBundle : Type :=
  { s : ℙ ℝ (Mat2 ℂ) // s.rep.det = 0 }

/-- Construct an element of `CircleBundle` from a nonzero rank-$1$ matrix. -/
noncomputable def circleBundleMk (B : Mat2 ℂ) (hB : B ≠ 0) (hdet : B.det = 0) : CircleBundle :=
  ⟨Projectivization.mk ℝ B hB, by
    obtain ⟨r, hr⟩ := Projectivization.exists_smul_eq_mk_rep ℝ B hB
    have hr' : (Projectivization.mk ℝ B hB).rep = ((r : ℝ) : ℂ) • B := by
      rw [← hr]
      ext i j
      simp [Units.smul_def, Complex.real_smul]
    rw [hr', Matrix.det_smul, Fintype.card_fin, hdet, mul_zero]⟩

/-- Recovering a `CircleBundle` point from its chosen representative. -/
@[simp]
theorem circleBundleMk_rep (s : CircleBundle) :
    circleBundleMk s.1.rep s.1.rep_ne_zero s.2 = s := by
  unfold circleBundleMk
  apply Subtype.ext
  exact Projectivization.mk_rep s.1

/-- Two rank-$1$ matrices represent the same point of `CircleBundle` iff they differ by a nonzero
real scalar. -/
theorem circleBundleMk_eq_iff {B₁ B₂ : Mat2 ℂ} (h1 : B₁ ≠ 0) (hd1 : B₁.det = 0)
    (h2 : B₂ ≠ 0) (hd2 : B₂.det = 0) :
    circleBundleMk B₁ h1 hd1 = circleBundleMk B₂ h2 hd2 ↔
      ∃ r : ℝ, r ≠ 0 ∧ r • B₂ = B₁ := by
  unfold circleBundleMk
  rw [Subtype.ext_iff, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, r.ne_zero, hr⟩
  · rintro ⟨r, hr0, hr⟩
    exact ⟨Units.mk0 r hr0, hr⟩

/-- The bundle projection $\mathcal{S} \to Q(\mathbb{C})$, sending $[B]_{\mathbb{R}^*}$ to
$[B]_{\mathbb{C}^*}$. -/
noncomputable def circleBundleProj (s : CircleBundle) : QuadricC :=
  ⟨Projectivization.mk ℂ s.1.rep s.1.rep_ne_zero, (mem_quadric_mk_iff _).mpr s.2⟩

/-- Evaluation of `circleBundleProj` on `circleBundleMk`. -/
@[simp]
theorem circleBundleProj_mk {B : Mat2 ℂ} (hB : B ≠ 0) (hdet : B.det = 0) :
    circleBundleProj (circleBundleMk B hB hdet) =
      ⟨Projectivization.mk ℂ B hB, (mem_quadric_mk_iff hB).mpr hdet⟩ := by
  unfold circleBundleProj circleBundleMk
  apply Subtype.ext
  obtain ⟨r, hr⟩ := Projectivization.exists_smul_eq_mk_rep ℝ B hB
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((r : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr r.ne_zero), ?_⟩
  rw [← hr]
  ext i j
  simp [Units.smul_def, Complex.real_smul]

/-- The projection $\mathcal{S} \to Q(\mathbb{C})$ is surjective. -/
theorem circleBundleProj_surjective : Function.Surjective circleBundleProj := by
  intro q
  refine ⟨circleBundleMk q.1.rep q.1.rep_ne_zero ((mem_quadric_iff q.1).mp q.2), ?_⟩
  rw [circleBundleProj_mk]
  apply Subtype.ext
  exact Projectivization.mk_rep q.1

/-- Fiber characterization for `circleBundleProj`: two points of $\mathcal{S}$ have the same
projection to $Q(\mathbb{C})$ iff their representatives differ by a nonzero complex scalar. -/
theorem circleBundleProj_eq_iff (s t : CircleBundle) :
    circleBundleProj s = circleBundleProj t ↔ ∃ c : ℂ, c ≠ 0 ∧ c • t.1.rep = s.1.rep := by
  unfold circleBundleProj
  rw [Subtype.ext_iff, Projectivization.mk_eq_mk_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, c.ne_zero, hc⟩
  · rintro ⟨c, hc0, hc⟩
    exact ⟨Units.mk0 c hc0, hc⟩

/-- A point in the cone picture of $\mathbb{C}P^3$: the tip $PSU(2)$, the open cylinder
$(0, \infty) \times \mathcal{S}$, or the base $Q(\mathbb{C})$. -/
inductive ConePoint : Type
  | tip : PSU2 → ConePoint
  | cyl : { α : ℝ // 0 < α } → CircleBundle → ConePoint
  | base : QuadricC → ConePoint

/-- For any rank-$1$ matrix $B$ ($\det B = 0$) and $\alpha \in \mathbb{R}$,
$\det(e^\alpha B + e^{-\alpha} (B^{\mathrm{adj}})^*) = \|B\|_F^2$. -/
theorem det_exp_add_exp_neg_realInvolutionMat {B : Mat2 ℂ} (hdet : B.det = 0) (α : ℝ) :
    (Real.exp α • B + Real.exp (-α) • realInvolutionMat B).det = (frobNormSq B : ℂ) := by
  have hdet' : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hdet
  have hdet_conj : star (B 0 0) * star (B 1 1) - star (B 0 1) * star (B 1 0) = 0 := by
    have h := congrArg star hdet'
    simpa [mul_comm] using h
  have hexp : (Real.exp α : ℂ) * (Real.exp (-α) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hmul : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    realInvolutionMat_eq_of_entries, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, frobNormSq_def, Fin.sum_univ_two,
    Complex.ofReal_add]
  have h00 := hmul (B 0 0)
  have h01 := hmul (B 0 1)
  have h10 := hmul (B 1 0)
  have h11 := hmul (B 1 1)
  linear_combination
    (Real.exp α : ℂ) ^ 2 * hdet' + (Real.exp (-α) : ℂ) ^ 2 * hdet_conj +
    (B 0 0 * star (B 0 0) + B 0 1 * star (B 0 1) + B 1 0 * star (B 1 0) +
      B 1 1 * star (B 1 1)) * hexp + h00 + h01 + h10 + h11

/-- For nonzero $B$ with $\det B = 0$, the matrix $e^\alpha B + e^{-\alpha} (B^{\mathrm{adj}})^*$
is nonzero. -/
theorem exp_add_exp_neg_realInvolutionMat_ne_zero {B : Mat2 ℂ} (hB : B ≠ 0) (hdet : B.det = 0)
    (α : ℝ) : Real.exp α • B + Real.exp (-α) • realInvolutionMat B ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h0
  rw [det_exp_add_exp_neg_realInvolutionMat hdet α, Matrix.det_zero] at hd
  exact hB ((frobNormSq_eq_zero_iff B).mp (Complex.ofReal_eq_zero.mp hd))

private theorem frobNormSq_exp_add_exp_neg {B : Mat2 ℂ} (hdet : B.det = 0) (α : ℝ) :
    frobNormSq (Real.exp α • B + Real.exp (-α) • realInvolutionMat B) =
      (Real.exp (2 * α) + Real.exp (-2 * α)) * frobNormSq B := by
  have hdet' : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hdet
  have hdet_conj : star (B 0 0) * star (B 1 1) - star (B 0 1) * star (B 1 0) = 0 := by
    have h := congrArg star hdet'
    simpa [mul_comm] using h
  have hre : ∀ z w : ℂ,
      ‖(Real.exp α : ℂ) * z + (Real.exp (-α) : ℂ) * w‖ ^ 2 =
        Real.exp (2 * α) * ‖z‖ ^ 2 + Real.exp (-2 * α) * ‖w‖ ^ 2 +
          2 * (z * star w).re := by
    intro z w
    have h1 : ‖(Real.exp α : ℂ) * z + (Real.exp (-α) : ℂ) * w‖ ^ 2 =
        (((Real.exp α : ℂ) * z + (Real.exp (-α) : ℂ) * w) *
          star ((Real.exp α : ℂ) * z + (Real.exp (-α) : ℂ) * w)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h1]
    have hmul : ∀ u : ℂ, (u * star u).re = ‖u‖ ^ 2 := fun u => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hexp1 : Real.exp α * Real.exp α = Real.exp (2 * α) := by
      rw [← Real.exp_add, two_mul]
    have hexp2 : Real.exp (-α) * Real.exp (-α) = Real.exp (-2 * α) := by
      rw [← Real.exp_add]; ring_nf
    have hexp12 : Real.exp α * Real.exp (-α) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hzw : (star z * w).re = (z * star w).re := by
      simp [mul_comm]
    have hsr : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => Complex.conj_ofReal r
    have hexpand : ((Real.exp α : ℂ) * z + (Real.exp (-α) : ℂ) * w) *
        star ((Real.exp α : ℂ) * z + (Real.exp (-α) : ℂ) * w) =
        ((Real.exp (2 * α) : ℂ) * (z * star z)) + ((Real.exp (-2 * α) : ℂ) * (w * star w)) +
        (z * star w + star z * w) := by
      simp only [star_add, star_mul', hsr]
      have hc1 : (Real.exp α : ℂ) * (Real.exp α : ℂ) = (Real.exp (2 * α) : ℂ) := by
        rw [← Complex.ofReal_mul, hexp1]
      have hc2 : (Real.exp (-α) : ℂ) * (Real.exp (-α) : ℂ) = (Real.exp (-2 * α) : ℂ) := by
        rw [← Complex.ofReal_mul, hexp2]
      have hc12 : (Real.exp α : ℂ) * (Real.exp (-α) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hexp12, Complex.ofReal_one]
      linear_combination (z * star z) * hc1 + (w * star w) * hc2 +
        (z * star w + star z * w) * hc12
    rw [hexpand]
    simp only [Complex.add_re, Complex.re_ofReal_mul, hmul, hzw]
    ring
  simp only [frobNormSq_def, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul, realInvolutionMat_eq_of_entries, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hre, hre, hre, hre]
  have hdet_re : (B 0 0 * B 1 1 - B 0 1 * B 1 0).re = 0 := by rw [hdet', Complex.zero_re]
  simp only [star_neg, star_star, norm_neg, norm_star, mul_neg, Complex.neg_re,
    Complex.sub_re] at hdet_re ⊢
  rw [mul_comm (B 1 1) (B 0 0), mul_comm (B 1 0) (B 0 1)]
  linarith

private theorem frobNormSq_sub_realInvolutionMat {M : Mat2 ℂ} (hM : M.det = 1) :
    frobNormSq (M - realInvolutionMat M) = 2 * (frobNormSq M - 2) := by
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hM
  have hre : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
    intro z w
    have h1 : ‖z - w‖ ^ 2 = ((z - w) * star (z - w)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h1]
    have hmul : ∀ u : ℂ, (u * star u).re = ‖u‖ ^ 2 := fun u => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hzw : (w * star z).re = (z * star w).re := by
      simp [mul_comm]
    have hexp : (z - w) * star (z - w) = z * star z + w * star w - (z * star w + w * star z) := by
      simp only [star_sub]; ring
    rw [hexp]
    simp only [Complex.sub_re, Complex.add_re, hmul, hzw]
    ring
  simp only [frobNormSq_def, Fin.sum_univ_two, Matrix.sub_apply, realInvolutionMat_eq_of_entries,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hre, hre, hre, hre]
  have hdet_re : (M 0 0 * M 1 1 - M 0 1 * M 1 0).re = 1 := by rw [hdet', Complex.one_re]
  simp only [star_neg, star_star, norm_neg, norm_star, mul_neg, Complex.neg_re,
    Complex.sub_re] at hdet_re ⊢
  rw [mul_comm (M 1 1) (M 0 0), mul_comm (M 1 0) (M 0 1)]
  linarith

private theorem frobNormSq_neg (X : Mat2 ℂ) : frobNormSq (-X) = frobNormSq X := by
  simpa using frobNormSq_smul (-1 : ℂ) X

private theorem frobNormSq_eq_two_of_mem_su2 (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    frobNormSq (U : Mat2 ℂ) = 2 := by
  have hq := mem_quaternionSubspace_of_mem_su2 U
  have hsub : (U : Mat2 ℂ) - realInvolutionMat (U : Mat2 ℂ) = 0 := by
    rw [(mem_quaternionSubspace_iff _).mp hq, sub_self]
  have hf := frobNormSq_sub_realInvolutionMat U.2.2
  rw [hsub, (frobNormSq_eq_zero_iff 0).mpr rfl] at hf
  linarith

private theorem exp_add_exp_neg_gt_two {x : ℝ} (hx : 0 < x) :
    2 < Real.exp x + Real.exp (-x) := by
  have hne : Real.exp x ≠ 1 := by
    intro h
    exact hx.ne' (Real.exp_injective (h.trans Real.exp_zero.symm))
  have hsq : 0 < (Real.exp x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hinv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [hinv]
  have hmul : (Real.exp x + (Real.exp x)⁻¹ - 2) * Real.exp x = (Real.exp x - 1) ^ 2 := by
    field_simp [hpos.ne']
    ring
  nlinarith

private theorem exp_add_exp_neg_injOn_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Real.exp x + Real.exp (-x) = Real.exp y + Real.exp (-y)) : x = y := by
  have hfact : (Real.exp x - Real.exp y) * (Real.exp (x + y) - 1) = 0 := by
    have h1 : Real.exp x * Real.exp y = Real.exp (x + y) := (Real.exp_add x y).symm
    have h2 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    have h3 : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
    rw [h2, h3] at h
    have hxpos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have hypos : Real.exp y ≠ 0 := (Real.exp_pos y).ne'
    have hmul : (Real.exp x - Real.exp y) * (Real.exp x * Real.exp y - 1) = 0 := by
      have hc : (Real.exp x + (Real.exp x)⁻¹ - (Real.exp y + (Real.exp y)⁻¹)) *
          (Real.exp x * Real.exp y) = 0 := by rw [h, sub_self, zero_mul]
      have halg : (Real.exp x + (Real.exp x)⁻¹ - (Real.exp y + (Real.exp y)⁻¹)) *
          (Real.exp x * Real.exp y) =
          (Real.exp x - Real.exp y) * (Real.exp x * Real.exp y - 1) := by
        field_simp [hxpos, hypos]
        ring
      linarith
    rw [← h1]
    exact hmul
  have hpos : Real.exp (x + y) - 1 ≠ 0 := by
    have : 1 < Real.exp (x + y) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  exact Real.exp_injective (sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right hpos))

private theorem det_exp_sub_exp_neg_realInvolutionMat {M : Mat2 ℂ} (hM : M.det = 1) (α : ℝ) :
    (Real.exp α • M - Real.exp (-α) • realInvolutionMat M).det =
      ((Real.exp (2 * α) + Real.exp (-2 * α) - frobNormSq M : ℝ) : ℂ) := by
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hM
  have hdet_conj : star (M 0 0) * star (M 1 1) - star (M 0 1) * star (M 1 0) = 1 := by
    have h := congrArg star hdet'
    simpa [mul_comm] using h
  have hexp1 : (Real.exp α : ℂ) * (Real.exp α : ℂ) = (Real.exp (2 * α) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, two_mul]
  have hexp2 : (Real.exp (-α) : ℂ) * (Real.exp (-α) : ℂ) = (Real.exp (-2 * α) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
  have hexp12 : (Real.exp α : ℂ) * (Real.exp (-α) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  have hmul : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    realInvolutionMat_eq_of_entries, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, frobNormSq_def, Fin.sum_univ_two,
    Complex.ofReal_sub, Complex.ofReal_add]
  have h00 := hmul (M 0 0)
  have h01 := hmul (M 0 1)
  have h10 := hmul (M 1 0)
  have h11 := hmul (M 1 1)
  linear_combination
    (Real.exp α : ℂ) ^ 2 * hdet' + (Real.exp (-α) : ℂ) ^ 2 * hdet_conj +
    hexp1 + hexp2 -
    (M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1) + M 1 0 * star (M 1 0) +
      M 1 1 * star (M 1 1)) * hexp12 - h00 - h01 - h10 - h11

/-- The canonical map from the cone picture `ConePoint` to $\mathbb{C}P^3$. -/
noncomputable def coneToCP3 : ConePoint → CP3
  | .tip u => psu2ToCP3 u
  | .cyl α s =>
      Projectivization.mk ℂ (Real.exp α.1 • s.1.rep + Real.exp (-α.1) • realInvolutionMat s.1.rep)
        (exp_add_exp_neg_realInvolutionMat_ne_zero s.1.rep_ne_zero s.2 α.1)
  | .base q => q.1

/-- Evaluation of `coneToCP3` on the tip. -/
@[simp]
theorem coneToCP3_tip (u : PSU2) : coneToCP3 (.tip u) = psu2ToCP3 u := by
  unfold coneToCP3; rfl

/-- Evaluation of `coneToCP3` on the base. -/
@[simp]
theorem coneToCP3_base (q : QuadricC) : coneToCP3 (.base q) = q.1 := by
  unfold coneToCP3; rfl

/-- Evaluation of `coneToCP3` on a cylinder point given by any rank-$1$ matrix representative. -/
theorem coneToCP3_cyl_mk (α : { α : ℝ // 0 < α }) {B : Mat2 ℂ} (hB : B ≠ 0) (hdet : B.det = 0) :
    coneToCP3 (.cyl α (circleBundleMk B hB hdet)) =
      Projectivization.mk ℂ (Real.exp α.1 • B + Real.exp (-α.1) • realInvolutionMat B)
        (exp_add_exp_neg_realInvolutionMat_ne_zero hB hdet α.1) := by
  unfold coneToCP3 circleBundleMk
  obtain ⟨r, hr⟩ := Projectivization.exists_smul_eq_mk_rep ℝ B hB
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((r : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr r.ne_zero), ?_⟩
  rw [← hr]
  have hrsmul : ∀ X : Mat2 ℂ, (r : ℝ) • X = ((r : ℝ) : ℂ) • X := fun X => by
    ext i j; simp [Complex.real_smul]
  rw [Units.smul_def, Units.smul_def, realInvolutionMat_real_smul, smul_comm (Real.exp α.1),
    smul_comm (Real.exp (-α.1)), ← smul_add, hrsmul]
  rfl

/-- The cone picture map `coneToCP3` is bijective. -/
theorem coneToCP3_bijective : Function.Bijective coneToCP3 := by
  constructor
  · -- Injectivity
    have hcyl_det1 : ∀ (α : { α : ℝ // 0 < α }) (s : CircleBundle),
        let B := s.1.rep
        let k := Real.sqrt (frobNormSq B)
        let N := k⁻¹ • (Real.exp α.1 • B + Real.exp (-α.1) • realInvolutionMat B)
        N.det = 1 ∧ frobNormSq N = Real.exp (2 * α.1) + Real.exp (-2 * α.1) ∧
          coneToCP3 (.cyl α s) = Projectivization.mk ℂ N (by
            intro h0
            have hk : 0 < k := Real.sqrt_pos.mpr (frobNormSq_pos s.1.rep_ne_zero)
            exact exp_add_exp_neg_realInvolutionMat_ne_zero s.1.rep_ne_zero s.2 α.1
              ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero hk.ne'))) := by
      intro α s B k N
      have hfpos : 0 < frobNormSq B := frobNormSq_pos s.1.rep_ne_zero
      have hkpos : 0 < k := Real.sqrt_pos.mpr hfpos
      have hNsmul : N =
          ((k⁻¹ : ℝ) : ℂ) • (Real.exp α.1 • B + Real.exp (-α.1) • realInvolutionMat B) := by
        ext i j; simp [N, Complex.real_smul]; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hNsmul, Matrix.det_smul, Fintype.card_fin,
          det_exp_add_exp_neg_realInvolutionMat s.2 α.1, ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, inv_pow, Real.sq_sqrt hfpos.le, inv_mul_cancel₀ hfpos.ne',
          Complex.ofReal_one]
      · rw [hNsmul, frobNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hkpos), inv_pow, Real.sq_sqrt hfpos.le,
          frobNormSq_exp_add_exp_neg s.2 α.1]
        change (frobNormSq B)⁻¹ * ((Real.exp (2 * α.1) + Real.exp (-2 * α.1)) * frobNormSq B) = _
        field_simp [hfpos.ne']
      · unfold coneToCP3
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (k : ℂ) (Complex.ofReal_ne_zero.mpr hkpos.ne'), ?_⟩
        rw [Units.smul_def, Units.val_mk0, hNsmul, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hkpos.ne', Complex.ofReal_one, one_smul]
    have htip_ne_cyl : ∀ (u : PSU2) (α : { α : ℝ // 0 < α }) (s : CircleBundle),
        coneToCP3 (.tip u) ≠ coneToCP3 (.cyl α s) := by
      intro u α s hxy
      obtain ⟨U, rfl⟩ := su2ToPSU2_surjective u
      obtain ⟨hNdet, hNfrob, hNmk⟩ := hcyl_det1 α s
      rw [coneToCP3_tip, psu2ToCP3_su2ToPSU2, hNmk] at hxy
      have hgt := exp_add_exp_neg_gt_two (show 0 < 2 * α.1 by linarith [α.2])
      rw [show -(2 * α.1) = -2 * α.1 by ring] at hgt
      have hf : frobNormSq (U : Mat2 ℂ) = Real.exp (2 * α.1) + Real.exp (-2 * α.1) := by
        rcases eq_or_eq_neg_of_mk_eq_of_det_one _ _ U.2.2 hNdet hxy with h | h
        · rw [h, hNfrob]
        · rw [h, frobNormSq_neg, hNfrob]
      rw [frobNormSq_eq_two_of_mem_su2 U] at hf
      linarith
    have htip_ne_base : ∀ (u : PSU2) (q : QuadricC), coneToCP3 (.tip u) ≠ coneToCP3 (.base q) := by
      intro u q hxy
      have hmem := psu2ToCP3_mem_psl2Set u
      rw [← coneToCP3_tip, hxy, coneToCP3_base, psl2Set_def] at hmem
      exact hmem q.2
    have hcyl_ne_base : ∀ (α : { α : ℝ // 0 < α }) (s : CircleBundle) (q : QuadricC),
        coneToCP3 (.cyl α s) ≠ coneToCP3 (.base q) := by
      intro α s q hxy
      obtain ⟨hNdet, _, hNmk⟩ := hcyl_det1 α s
      have hmem : coneToCP3 (.cyl α s) ∈ psl2Set ℂ := by
        rw [hNmk, mem_psl2Set_mk_iff, hNdet]; exact one_ne_zero
      rw [hxy, coneToCP3_base, psl2Set_def] at hmem
      exact hmem q.2
    intro x y hxy
    cases x with
    | tip u₁ =>
      cases y with
      | tip u₂ => exact congrArg ConePoint.tip (psu2ToCP3_injective (by simpa using hxy))
      | cyl α s => exact absurd hxy (htip_ne_cyl u₁ α s)
      | base q => exact absurd hxy (htip_ne_base u₁ q)
    | cyl α₁ s₁ =>
      cases y with
      | tip u₂ => exact absurd hxy.symm (htip_ne_cyl u₂ α₁ s₁)
      | base q => exact absurd hxy (hcyl_ne_base α₁ s₁ q)
      | cyl α₂ s₂ =>
        obtain ⟨hN1det, hN1frob, hN1mk⟩ := hcyl_det1 α₁ s₁
        obtain ⟨hN2det, hN2frob, hN2mk⟩ := hcyl_det1 α₂ s₂
        set B₁ := s₁.1.rep
        set B₂ := s₂.1.rep
        set k₁ := Real.sqrt (frobNormSq B₁)
        set k₂ := Real.sqrt (frobNormSq B₂)
        set N₁ := k₁⁻¹ • (Real.exp α₁.1 • B₁ + Real.exp (-α₁.1) • realInvolutionMat B₁)
        set N₂ := k₂⁻¹ • (Real.exp α₂.1 • B₂ + Real.exp (-α₂.1) • realInvolutionMat B₂)
        rw [hN1mk, hN2mk] at hxy
        have hsign : ∃ ε : ℝ, ε ≠ 0 ∧ N₁ = ε • N₂ := by
          rcases eq_or_eq_neg_of_mk_eq_of_det_one _ _ hN1det hN2det hxy with h | h
          · exact ⟨1, one_ne_zero, by simpa using h⟩
          · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simpa using h⟩
        rcases hsign with ⟨ε, hε0, hN12⟩
        have hαeq : α₁ = α₂ := by
          have hf12 : frobNormSq N₁ = frobNormSq N₂ := by
            rcases eq_or_eq_neg_of_mk_eq_of_det_one _ _ hN1det hN2det hxy with h | h
            · rw [h]
            · rw [h, frobNormSq_neg]
          rw [hN1frob, hN2frob] at hf12
          have h2eq := exp_add_exp_neg_injOn_pos (x := 2 * α₁.1) (y := 2 * α₂.1)
            (by linarith [α₁.2]) (by linarith [α₂.2])
            (by simpa [neg_mul] using hf12)
          exact Subtype.ext (by linarith)
        subst hαeq
        have hrec : ∀ (B : Mat2 ℂ) (k : ℝ),
            Real.exp α₁.1 • (k⁻¹ • (Real.exp α₁.1 • B + Real.exp (-α₁.1) • realInvolutionMat B)) -
              Real.exp (-α₁.1) • realInvolutionMat
                (k⁻¹ • (Real.exp α₁.1 • B + Real.exp (-α₁.1) • realInvolutionMat B)) =
              (k⁻¹ * (Real.exp (2 * α₁.1) - Real.exp (-2 * α₁.1))) • B := by
          intro B k
          rw [realInvolutionMat_real_smul, realInvolutionMat_add, realInvolutionMat_real_smul,
            realInvolutionMat_real_smul, realInvolutionMat_realInvolutionMat]
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
            Complex.ofReal_mul, Complex.ofReal_sub]
          have he1 : (Real.exp α₁.1 : ℂ) * (Real.exp α₁.1 : ℂ) = (Real.exp (2 * α₁.1) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.exp_add, two_mul]
          have he2 : (Real.exp (-α₁.1) : ℂ) * (Real.exp (-α₁.1) : ℂ) =
              (Real.exp (-2 * α₁.1) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
          linear_combination ((k⁻¹ : ℝ) : ℂ) * B i j * he1 - ((k⁻¹ : ℝ) : ℂ) * B i j * he2
        have hB12 : (k₁⁻¹ * (Real.exp (2 * α₁.1) - Real.exp (-2 * α₁.1))) • B₁ =
            (ε * (k₂⁻¹ * (Real.exp (2 * α₁.1) - Real.exp (-2 * α₁.1)))) • B₂ := by
          have h1 := congrArg (fun X => Real.exp α₁.1 • X - Real.exp (-α₁.1) • realInvolutionMat X)
            hN12
          rw [show realInvolutionMat (ε • N₂) = ε • realInvolutionMat N₂ from
            realInvolutionMat_real_smul ε N₂, smul_comm (Real.exp α₁.1) ε,
            smul_comm (Real.exp (-α₁.1)) ε, ← smul_sub] at h1
          rw [hrec B₁ k₁, hrec B₂ k₂, smul_smul] at h1
          exact h1
        have hdiff : Real.exp (2 * α₁.1) - Real.exp (-2 * α₁.1) ≠ 0 := by
          have : Real.exp (-2 * α₁.1) < Real.exp (2 * α₁.1) :=
            Real.exp_lt_exp.mpr (by linarith [α₁.2])
          linarith
        have hk1pos : 0 < k₁ := Real.sqrt_pos.mpr (frobNormSq_pos s₁.1.rep_ne_zero)
        have hk2pos : 0 < k₂ := Real.sqrt_pos.mpr (frobNormSq_pos s₂.1.rep_ne_zero)
        have hc1 : k₁⁻¹ * (Real.exp (2 * α₁.1) - Real.exp (-2 * α₁.1)) ≠ 0 :=
          mul_ne_zero (inv_ne_zero hk1pos.ne') hdiff
        have hc2 : ε * (k₂⁻¹ * (Real.exp (2 * α₁.1) - Real.exp (-2 * α₁.1))) ≠ 0 :=
          mul_ne_zero hε0 (mul_ne_zero (inv_ne_zero hk2pos.ne') hdiff)
        have hs12 : s₁ = s₂ := by
          rw [← circleBundleMk_rep s₁, ← circleBundleMk_rep s₂, circleBundleMk_eq_iff]
          refine ⟨(k₁⁻¹ * (Real.exp (2 * α₁.1) - Real.exp (-2 * α₁.1)))⁻¹ *
              (ε * (k₂⁻¹ * (Real.exp (2 * α₁.1) - Real.exp (-2 * α₁.1)))),
            mul_ne_zero (inv_ne_zero hc1) hc2, ?_⟩
          rw [mul_smul, ← hB12, inv_smul_smul₀ hc1]
        rw [hs12]
    | base q₁ =>
      cases y with
      | tip u₂ => exact absurd hxy.symm (htip_ne_base u₂ q₁)
      | cyl α₂ s₂ => exact absurd hxy.symm (hcyl_ne_base α₂ s₂ q₁)
      | base q₂ => exact congrArg ConePoint.base (Subtype.ext (by simpa using hxy))
  · -- Surjectivity
    intro x
    by_cases hq : x ∈ quadric ℂ
    · exact ⟨.base ⟨x, hq⟩, rfl⟩
    · have hx : x ∈ psl2Set ℂ := by rw [psl2Set_def]; exact hq
      obtain ⟨M, hM0, hMdet, hMmk⟩ := exists_rep_det_one hx
      have hge : 2 ≤ frobNormSq M := by
        have hnn := frobNormSq_nonneg (M - realInvolutionMat M)
        rw [frobNormSq_sub_realInvolutionMat hMdet] at hnn
        linarith
      by_cases hf2 : frobNormSq M = 2
      · have hfix : M ∈ QuaternionSubspace := by
          have h0 : frobNormSq (M - realInvolutionMat M) = 0 := by
            rw [frobNormSq_sub_realInvolutionMat hMdet, hf2]; ring
          have hsub := (frobNormSq_eq_zero_iff _).mp h0
          rw [mem_quaternionSubspace_iff]
          exact (sub_eq_zero.mp hsub).symm
        let U : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
          ⟨M, mem_su2_of_mem_quaternionSubspace_of_det_one hfix hMdet⟩
        refine ⟨.tip (su2ToPSU2 U), ?_⟩
        rw [coneToCP3_tip, psu2ToCP3_su2ToPSU2, hMmk]
      · have hgt : 2 < frobNormSq M := lt_of_le_of_ne hge (Ne.symm hf2)
        let t : ℝ := frobNormSq M / 2
        have ht : 1 < t := by dsimp [t]; linarith
        have ht2 : 0 < t ^ 2 - 1 := by nlinarith
        let y : ℝ := t + Real.sqrt (t ^ 2 - 1)
        have hy : 1 < y := by
          have hsq : 0 < Real.sqrt (t ^ 2 - 1) := Real.sqrt_pos.mpr ht2
          dsimp [y]; linarith
        let α : ℝ := Real.log y / 2
        have hα : 0 < α := by
          have hlog : 0 < Real.log y := Real.log_pos hy
          dsimp [α]; linarith
        have hexp2 : Real.exp (2 * α) = y := by
          have : 2 * α = Real.log y := by dsimp [α]; ring
          rw [this, Real.exp_log (by linarith)]
        have hexpm2 : Real.exp (-2 * α) = t - Real.sqrt (t ^ 2 - 1) := by
          have hprod : y * (t - Real.sqrt (t ^ 2 - 1)) = 1 := by
            dsimp [y]
            have hsq : Real.sqrt (t ^ 2 - 1) ^ 2 = t ^ 2 - 1 := Real.sq_sqrt ht2.le
            nlinarith
          have hinv : y⁻¹ = t - Real.sqrt (t ^ 2 - 1) :=
            inv_eq_of_mul_eq_one_right hprod
          rw [show (-2 * α : ℝ) = -(2 * α) by ring, Real.exp_neg, hexp2, hinv]
        have hsum : Real.exp (2 * α) + Real.exp (-2 * α) = frobNormSq M := by
          rw [hexp2, hexpm2]; dsimp [y, t]; ring
        let B : Mat2 ℂ := Real.exp α • M - Real.exp (-α) • realInvolutionMat M
        have hBdet : B.det = 0 := by
          dsimp [B]
          rw [det_exp_sub_exp_neg_realInvolutionMat hMdet α, hsum, sub_self, Complex.ofReal_zero]
        have hcomb : Real.exp α • B + Real.exp (-α) • realInvolutionMat B =
            (Real.exp (2 * α) - Real.exp (-2 * α)) • M := by
          dsimp [B]
          rw [sub_eq_add_neg (Real.exp α • M), realInvolutionMat_add, realInvolutionMat_neg,
            realInvolutionMat_real_smul, realInvolutionMat_real_smul,
            realInvolutionMat_realInvolutionMat]
          ext i j
          simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul,
            Complex.ofReal_sub]
          have he1 : (Real.exp α : ℂ) * (Real.exp α : ℂ) = (Real.exp (2 * α) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.exp_add, two_mul]
          have he2 : (Real.exp (-α) : ℂ) * (Real.exp (-α) : ℂ) = (Real.exp (-2 * α) : ℂ) := by
            rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
          linear_combination M i j * he1 - M i j * he2
        have hdiff : Real.exp (2 * α) - Real.exp (-2 * α) ≠ 0 := by
          have : Real.exp (-2 * α) < Real.exp (2 * α) := Real.exp_lt_exp.mpr (by linarith)
          linarith
        have hBne : B ≠ 0 := by
          intro h0
          rw [h0, realInvolutionMat_zero, smul_zero, smul_zero, add_zero] at hcomb
          exact hM0 ((smul_eq_zero.mp hcomb.symm).resolve_left hdiff)
        refine ⟨.cyl ⟨α, hα⟩ (circleBundleMk B hBne hBdet), ?_⟩
        rw [coneToCP3_cyl_mk, ← hMmk, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 ((Real.exp (2 * α) - Real.exp (-2 * α) : ℝ) : ℂ)
          (Complex.ofReal_ne_zero.mpr hdiff), ?_⟩
        rw [hcomb]
        ext i j
        simp [Units.smul_def, Complex.real_smul]

/-- The cone picture bijection `ConePoint ≃ CP3`. -/
noncomputable def coneEquivCP3 : ConePoint ≃ CP3 :=
  Equiv.ofBijective coneToCP3 coneToCP3_bijective

/-- Application of `coneEquivCP3` agrees with `coneToCP3`. -/
@[simp]
theorem coneEquivCP3_apply (p : ConePoint) : coneEquivCP3 p = coneToCP3 p := by
  unfold coneEquivCP3; rfl

end

end Papers.arxiv_2503_10182
