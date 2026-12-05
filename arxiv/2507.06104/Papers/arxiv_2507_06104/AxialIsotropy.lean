module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Gabriele Peluso, "Moduli
   space of spin connections on three-dimensional homogeneous spaces", arXiv:2507.06104 (v1),
   https://arxiv.org/abs/2507.06104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.SpecialOrthogonalThree
public import PaperLib.Topology.Circle.MapDegree
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.CoordinateRotation
import TauCeti.RepresentationTheory.SU2.Adjoint
import TauCeti.RepresentationTheory.SU2.ConjugacyClasses

/-!
# Axial Symmetry: SO(3) Isotropy Homomorphisms and Axial Wang Subspace

Formalizes the axial `SO(2)` subgroup, isotropy homomorphisms `λ_± : Circle → SO(3)`, their
conjugacy classification (`paper.tex`, lines 367–377), and the `3`-dimensional axial Wang
matrix subspace `𝒜^{ax}` (`paper.tex`, lines 379–401) from Section 4 of Matteo Bruno and
Gabriele Peluso, *"Moduli space of spin connections on three-dimensional homogeneous spaces"*
(`arXiv:2507.06104v1`), under standard Lean axioms.

## Main declarations

* `axialSO2Subgroup`, `axialSO2MulEquivCircle`, `axialIsoPos`, `axialIsoNeg`,
  `centralizer_range_axialIsoPos_eq`, `centralizer_range_axialIsoNeg_eq`: the axial `SO(2)`
  stabilizer subgroup `{O ∈ SO(3) | O 0 0 = 1}`, its centralizer property, and the two
  continuous homomorphisms `λ_± : Circle →ₜ* SO(3)`.
* `eq_axialIsoPos_or_axialIsoNeg_of_injective_into_axialSO2`,
  `axialIsoPos_not_conj_axialIsoNeg_in_axialSO2`, `axialIsoPos_conj_coordinateHalfTurn`,
  `exists_conj_eq_axialIsoPos_of_injective`: classification of injective continuous
  homomorphisms `Circle → SO(3)` up to conjugacy.
* `axialWangSubmodule`, `mem_axialWangSubmodule_iff`, `axialWangEquivRealProdComplex`,
  `axialWangCLE`, `axialWangEquivFin3`: the `3`-dimensional axial Wang subspace `𝒜^{ax}` and
  its `Circle`-action.

## Source correspondence

`arXiv:2507.06104v1`, Section 4 (`paper.tex`, lines 366–401):
axial isotropy homomorphisms `λ_±` and the axial Wang subspace `𝒜^{ax}`.
In `paper.tex` lines 367–377, `λ_+` and `λ_-` are the two distinct injective continuous
homomorphisms `U(1) → SO(2)` into a fixed maximal torus, yet they are `SO(3)`-conjugate via
`diag(-1, -1, 1) ∈ SO(3)`, so `Hom_inj(U(1), SO(3)) / SO(3)` has one conjugacy class rather
than two. See `axialIsoPos_not_conj_axialIsoNeg_in_axialSO2`,
`axialIsoPos_conj_coordinateHalfTurn`, `exists_conj_eq_axialIsoPos_of_injective`, and
`Papers/arxiv_2507_06104/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_06104

open Complex Function Matrix Set Topology TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

private abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ
private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-! ### 1. Axial `SO(2)` Subgroup, Isotropy Homomorphisms `λ_±`, and Source Conjugacy Remark -/

section AxialIsotropy

private def axialMat (a b c : ℝ) : M3 :=
  !![a, 0, 0; 0, b, -c; 0, c, b]

private lemma axialMat_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    axialMat a₁ b₁ c₁ * axialMat a₂ b₂ c₂ =
      axialMat (a₁ * a₂) (b₁ * b₂ - c₁ * c₂) (c₁ * b₂ + b₁ * c₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [axialMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma axialMat_one : axialMat 1 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [axialMat]

private lemma axialMat_mem_SO3 {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    axialMat 1 c s ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, by simp [axialMat, Matrix.det_fin_three]; nlinarith [hcs]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [axialMat, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [hcs]

private lemma so3_coe_inv (O : SO3) : ((O⁻¹ : SO3) : M3) = O.1ᵀ := by
  have hO : O.1 * O.1ᵀ = 1 :=
    (_root_.Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
      (_root_.Matrix.mem_specialOrthogonalGroup_iff.mp O.2).1
  have hmem : O.1ᵀ ∈ SO3 := by
    rw [_root_.Matrix.mem_specialOrthogonalGroup_iff, _root_.Matrix.mem_orthogonalGroup_iff']
    exact ⟨by simpa using hO, by
      rw [Matrix.det_transpose]; exact (_root_.Matrix.mem_specialOrthogonalGroup_iff.mp O.2).2⟩
  exact congrArg Subtype.val
    (inv_eq_of_mul_eq_one_right (Subtype.ext hO : O * ⟨O.1ᵀ, hmem⟩ = 1))

private lemma so3_col0_sq_sum (O : SO3) : O.1 0 0 ^ 2 + O.1 1 0 ^ 2 + O.1 2 0 ^ 2 = 1 := by
  have h := congrFun (congrFun ((_root_.Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (_root_.Matrix.mem_specialOrthogonalGroup_iff.mp O.2).1) 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at h
  linarith [sq (O.1 0 0), sq (O.1 1 0), sq (O.1 2 0)]

private lemma so3_row0_sq_sum (O : SO3) : O.1 0 0 ^ 2 + O.1 0 1 ^ 2 + O.1 0 2 ^ 2 = 1 := by
  have h := congrFun (congrFun ((_root_.Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (_root_.Matrix.mem_specialOrthogonalGroup_iff.mp O.2).1) 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at h
  linarith [sq (O.1 0 0), sq (O.1 0 1), sq (O.1 0 2)]

private lemma eq_axialMat_of_zero_zero_eq_one {O : SO3} (h00 : O.1 0 0 = 1) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ O.1 = axialMat 1 c s := by
  have hcol := so3_col0_sq_sum O; have hrow := so3_row0_sq_sum O
  rw [h00, one_pow] at hcol hrow
  have h10 : O.1 1 0 = 0 := by nlinarith [sq_nonneg (O.1 1 0), sq_nonneg (O.1 2 0)]
  have h20 : O.1 2 0 = 0 := by nlinarith [sq_nonneg (O.1 1 0), sq_nonneg (O.1 2 0)]
  have h01 : O.1 0 1 = 0 := by nlinarith [sq_nonneg (O.1 0 1), sq_nonneg (O.1 0 2)]
  have h02 : O.1 0 2 = 0 := by nlinarith [sq_nonneg (O.1 0 1), sq_nonneg (O.1 0 2)]
  have horth := (_root_.Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (_root_.Matrix.mem_specialOrthogonalGroup_iff.mp O.2).1
  have h11 := congrFun (congrFun horth 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
    Fin.sum_univ_three, h01, zero_mul, zero_add] at h11
  have h22 := congrFun (congrFun horth 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
    Fin.sum_univ_three, h02, zero_mul, zero_add] at h22
  have hdet := (_root_.Matrix.mem_specialOrthogonalGroup_iff.mp O.2).2
  rw [Matrix.det_fin_three, h00, h10, h20, h01, h02] at hdet
  have hid : (O.1 1 1 - O.1 2 2) ^ 2 + (O.1 1 2 + O.1 2 1) ^ 2 =
      (O.1 1 1 * O.1 1 1 + O.1 2 1 * O.1 2 1) +
        (O.1 1 2 * O.1 1 2 + O.1 2 2 * O.1 2 2) -
        2 * (1 * O.1 1 1 * O.1 2 2 - 1 * O.1 1 2 * O.1 2 1 - 0 * 0 * O.1 2 2 +
          0 * O.1 1 2 * 0 + 0 * 0 * O.1 2 1 - 0 * O.1 1 1 * 0) := by ring
  have hsq : (O.1 1 1 - O.1 2 2) ^ 2 + (O.1 1 2 + O.1 2 1) ^ 2 = 0 := by
    linarith [hid, h11, h22, hdet]
  have h22_eq : O.1 2 2 = O.1 1 1 := by nlinarith [sq_nonneg (O.1 1 1 - O.1 2 2)]
  have h12_eq : O.1 1 2 = -O.1 2 1 := by nlinarith [sq_nonneg (O.1 1 2 + O.1 2 1)]
  refine ⟨O.1 1 1, O.1 2 1, by nlinarith, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [axialMat, h00, h01, h02, h10, h20, h22_eq, h12_eq]

/-- The axial `SO(2)` subgroup `{O ∈ SO(3) | O 0 0 = 1}` fixing the first coordinate axis. -/
def axialSO2Subgroup : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ) where
  carrier := {O | O.1 0 0 = 1}
  one_mem' := rfl
  mul_mem' {O₁ O₂} h₁ h₂ := by
    obtain ⟨c₁, s₁, _, hO₁⟩ := eq_axialMat_of_zero_zero_eq_one h₁
    obtain ⟨c₂, s₂, _, hO₂⟩ := eq_axialMat_of_zero_zero_eq_one h₂
    change (O₁.1 * O₂.1) 0 0 = 1; rw [hO₁, hO₂, axialMat_mul]; simp [axialMat]
  inv_mem' {O} hO := by change (O⁻¹ : SO3).1 0 0 = 1; rw [so3_coe_inv]; exact hO

@[simp, grind =]
theorem mem_axialSO2Subgroup_iff {O : Matrix.specialOrthogonalGroup (Fin 3) ℝ} :
    O ∈ axialSO2Subgroup ↔ (O : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 1 := Iff.rfl

theorem mem_axialSO2Subgroup_iff_mulVec {O : Matrix.specialOrthogonalGroup (Fin 3) ℝ} :
    O ∈ axialSO2Subgroup ↔
      (O : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  refine ⟨fun hO ↦ ?_, fun hmul ↦ by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hmul 0⟩
  obtain ⟨c, s, _, hmat⟩ := eq_axialMat_of_zero_zero_eq_one hO
  ext i; fin_cases i <;> simp [hmat, axialMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem mem_axialSO2Subgroup_iff_exists_matrix
    {O : Matrix.specialOrthogonalGroup (Fin 3) ℝ} :
    O ∈ axialSO2Subgroup ↔
      ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
        (O : Matrix (Fin 3) (Fin 3) ℝ) = !![1, 0, 0; 0, c, -s; 0, s, c] :=
  ⟨eq_axialMat_of_zero_zero_eq_one,
    fun ⟨_, _, _, hmat⟩ ↦ by rw [mem_axialSO2Subgroup_iff, hmat]; rfl⟩

/-- Positive axial isotropy homomorphism `λ_+ : Circle → SO(3)`, sending `e^{iθ}` to rotation
about the `x`-axis by angle `θ`. -/
def axialIsoPos : ContinuousMonoidHom Circle (Matrix.specialOrthogonalGroup (Fin 3) ℝ) where
  toFun z := ⟨axialMat 1 (z : ℂ).re (z : ℂ).im, axialMat_mem_SO3 <| by
    simpa [sq, Complex.normSq_apply] using Circle.normSq_coe z⟩
  map_one' := Subtype.ext (by simp [axialMat_one])
  map_mul' z₁ z₂ := Subtype.ext <| by
    change axialMat 1 ((z₁ * z₂ : Circle) : ℂ).re ((z₁ * z₂ : Circle) : ℂ).im =
      axialMat 1 (z₁ : ℂ).re (z₁ : ℂ).im * axialMat 1 (z₂ : ℂ).re (z₂ : ℂ).im
    rw [axialMat_mul, one_mul, Circle.coe_mul, Complex.mul_re, Complex.mul_im]
    (congr 1; ring)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    have hre : Continuous fun z : Circle ↦ (z : ℂ).re :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous fun z : Circle ↦ (z : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    fin_cases i <;> fin_cases j <;> simp only [axialMat] <;>
      first | exact continuous_const | exact hre | exact him | exact him.neg

theorem coe_axialIsoPos (z : Circle) :
    (axialIsoPos z : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; 0, (z : ℂ).re, -(z : ℂ).im; 0, (z : ℂ).im, (z : ℂ).re] := by rfl

@[simp]
theorem axialIsoPos_exp (θ : ℝ) :
    (axialIsoPos (Circle.exp θ) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ] := by
  rw [coe_axialIsoPos, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

theorem axialIsoPos_injective : Function.Injective axialIsoPos := fun _ _ h ↦ by
  have h11 := congrFun (congrFun (congrArg Subtype.val h) 1) 1
  have h21 := congrFun (congrFun (congrArg Subtype.val h) 2) 1
  simp only [coe_axialIsoPos, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_two] at h11 h21
  exact Subtype.ext (Complex.ext h11 h21)

theorem axialIsoPos_mem_axialSO2 (z : Circle) : axialIsoPos z ∈ axialSO2Subgroup := by
  rw [mem_axialSO2Subgroup_iff, coe_axialIsoPos]; rfl

private lemma axialSO2_toCircle_mem (O : axialSO2Subgroup) :
    ({ re := Matrix.specialOrthogonalGroup.coeEntries O.1 1 1,
       im := Matrix.specialOrthogonalGroup.coeEntries O.1 2 1 } : ℂ) ∈
      Submonoid.unitSphere ℂ := by
  obtain ⟨c, s, hcs, hmat⟩ := eq_axialMat_of_zero_zero_eq_one O.2
  change _ ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk]
  have h11 : Matrix.specialOrthogonalGroup.coeEntries O.1 1 1 = c := by
    change O.1.1 1 1 = c; rw [hmat]; rfl
  have h21 : Matrix.specialOrthogonalGroup.coeEntries O.1 2 1 = s := by
    change O.1.1 2 1 = s; rw [hmat]; rfl
  rw [h11, h21, ← sq, ← sq, hcs, Real.sqrt_one]

/-- Continuous group isomorphism `axialSO2Subgroup ≃ₜ* Circle`. -/
def axialSO2MulEquivCircle : axialSO2Subgroup ≃ₜ* Circle where
  toFun O := ⟨⟨Matrix.specialOrthogonalGroup.coeEntries O.1 1 1,
    Matrix.specialOrthogonalGroup.coeEntries O.1 2 1⟩, axialSO2_toCircle_mem O⟩
  invFun z := ⟨axialIsoPos z, axialIsoPos_mem_axialSO2 z⟩
  left_inv O := Subtype.ext <| Subtype.ext <| by
    obtain ⟨c, s, _, hmat⟩ := eq_axialMat_of_zero_zero_eq_one O.2
    have h11 : O.1.1 1 1 = c := by rw [hmat]; rfl
    have h21 : O.1.1 2 1 = s := by rw [hmat]; rfl
    let z : Circle := ⟨⟨Matrix.specialOrthogonalGroup.coeEntries O.1 1 1,
      Matrix.specialOrthogonalGroup.coeEntries O.1 2 1⟩, axialSO2_toCircle_mem O⟩
    change (axialIsoPos z : M3) = O.1.1
    rw [coe_axialIsoPos, hmat]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [z, h11, h21, axialMat, Matrix.specialOrthogonalGroup.coeEntries_apply]
  right_inv _ := Subtype.ext (Complex.ext rfl rfl)
  map_mul' O₁ O₂ := by
    obtain ⟨c₁, s₁, _, hO₁⟩ := eq_axialMat_of_zero_zero_eq_one O₁.2
    obtain ⟨c₂, s₂, _, hO₂⟩ := eq_axialMat_of_zero_zero_eq_one O₂.2
    let f : axialSO2Subgroup → Circle := fun O ↦
      ⟨⟨Matrix.specialOrthogonalGroup.coeEntries O.1 1 1,
        Matrix.specialOrthogonalGroup.coeEntries O.1 2 1⟩, axialSO2_toCircle_mem O⟩
    change f (O₁ * O₂) = f O₁ * f O₂
    apply Subtype.ext; apply Complex.ext
    · have hre : ((f O₁ * f O₂ : Circle) : ℂ).re =
          (f O₁ : ℂ).re * (f O₂ : ℂ).re - (f O₁ : ℂ).im * (f O₂ : ℂ).im := by
        rw [Circle.coe_mul, Complex.mul_re]
      rw [hre]
      change (O₁.1.1 * O₂.1.1) 1 1 = O₁.1.1 1 1 * O₂.1.1 1 1 - O₁.1.1 2 1 * O₂.1.1 2 1
      rw [hO₁, hO₂, axialMat_mul]; simp [axialMat]
    · have him : ((f O₁ * f O₂ : Circle) : ℂ).im =
          (f O₁ : ℂ).re * (f O₂ : ℂ).im + (f O₁ : ℂ).im * (f O₂ : ℂ).re := by
        rw [Circle.coe_mul, Complex.mul_im]
      rw [him]
      change (O₁.1.1 * O₂.1.1) 2 1 = O₁.1.1 1 1 * O₂.1.1 2 1 + O₁.1.1 2 1 * O₂.1.1 1 1
      rw [hO₁, hO₂, axialMat_mul]; simp [axialMat]; ring
  continuous_toFun := Continuous.subtype_mk
    (((Complex.continuous_ofReal.comp
        ((Matrix.specialOrthogonalGroup.contMDiff_entry_coe 1 1).continuous.comp
          continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp
          ((Matrix.specialOrthogonalGroup.contMDiff_entry_coe 2 1).continuous.comp
            continuous_subtype_val)).mul
        (continuous_const (y := Complex.I)))).congr fun O ↦
      Complex.ext (by simp) (by simp)) _
  continuous_invFun := (map_continuous axialIsoPos).subtype_mk axialIsoPos_mem_axialSO2

@[simp]
theorem axialSO2MulEquivCircle_symm_coe (z : Circle) :
    (axialSO2MulEquivCircle.symm z : Matrix.specialOrthogonalGroup (Fin 3) ℝ) =
      axialIsoPos z := by rfl

@[simp]
theorem axialSO2MulEquivCircle_apply_axialIsoPos (z : Circle) :
    axialSO2MulEquivCircle ⟨axialIsoPos z, axialIsoPos_mem_axialSO2 z⟩ = z :=
  axialSO2MulEquivCircle.apply_symm_apply z

/-- Negative axial isotropy homomorphism `λ_- : Circle → SO(3)`, defined by
`λ_-(z) = λ_+(z⁻¹)` so that `e^{-iθ} ↦ R_x(θ)`. -/
def axialIsoNeg : ContinuousMonoidHom Circle (Matrix.specialOrthogonalGroup (Fin 3) ℝ) where
  toFun z := axialIsoPos z⁻¹
  map_one' := by simp
  map_mul' z₁ z₂ := by rw [_root_.mul_inv_rev, mul_comm z₂⁻¹ z₁⁻¹, map_mul]
  continuous_toFun := (map_continuous axialIsoPos).comp continuous_inv

theorem axialIsoNeg_apply (z : Circle) : axialIsoNeg z = axialIsoPos z⁻¹ := by rfl

theorem coe_axialIsoNeg (z : Circle) :
    (axialIsoNeg z : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; 0, (z : ℂ).re, (z : ℂ).im; 0, -(z : ℂ).im, (z : ℂ).re] := by
  change (axialIsoPos z⁻¹ : M3) = _; rw [coe_axialIsoPos, Circle.coe_inv_eq_conj]
  simp [Complex.conj_re, Complex.conj_im]

@[simp]
theorem axialIsoNeg_exp (θ : ℝ) :
    (axialIsoNeg (Circle.exp θ) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; 0, Real.cos θ, Real.sin θ; 0, -Real.sin θ, Real.cos θ] := by
  rw [coe_axialIsoNeg, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

theorem axialIsoNeg_exp_neg (θ : ℝ) :
    (axialIsoNeg (Circle.exp (-θ)) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ] := by
  rw [axialIsoNeg_exp, Real.cos_neg, Real.sin_neg, neg_neg]

theorem axialIsoNeg_injective : Function.Injective axialIsoNeg :=
  axialIsoPos_injective.comp inv_injective

theorem axialIsoNeg_mem_axialSO2 (z : Circle) : axialIsoNeg z ∈ axialSO2Subgroup :=
  axialIsoPos_mem_axialSO2 z⁻¹

private lemma zpow_injective_eq_one_or_neg_one {d : ℤ}
    (hd : Function.Injective (fun z : Circle ↦ z ^ d)) : d = 1 ∨ d = -1 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h' : (-1 : ℂ) = 1 :=
      congrArg Subtype.val (hd (show (-1 : Circle) ^ (0 : ℤ) = (1 : Circle) ^ (0 : ℤ) by simp))
    norm_num at h'
  by_contra hnot
  have h1 : d.natAbs ≠ 1 := fun _ ↦ hnot (by rcases Int.natAbs_eq d with h | h <;> omega)
  let t : ℝ := (2 * Real.pi) / (d : ℝ)
  have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd0
  have hpow : Circle.exp t ^ d = (1 : Circle) ^ d := by
    rw [← Circle.zpowContinuousMap_apply d (Circle.exp t), Circle.zpowContinuousMap_exp,
      show (d : ℝ) * t = 2 * Real.pi by simp [t, mul_div_cancel₀ _ hdR],
      Circle.exp_two_pi, _root_.one_zpow]
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp (hd hpow)
  have hmul : k * d = 1 := by
    have hkR : (k : ℝ) * (d : ℝ) = 1 := mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      (by have h2 : t * (d : ℝ) = 2 * Real.pi := div_mul_cancel₀ _ hdR; rw [hk] at h2; linarith)
    exact_mod_cast hkR
  exact h1
    (Nat.eq_one_of_mul_eq_one_left (by simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul))

/-- Every injective continuous homomorphism `Circle → axialSO2Subgroup` equals `λ_+` or `λ_-`. -/
theorem eq_axialIsoPos_or_axialIsoNeg_of_injective_into_axialSO2
    (φ : ContinuousMonoidHom Circle axialSO2Subgroup) (hφ : Function.Injective φ) :
    (∀ z : Circle, (φ z : Matrix.specialOrthogonalGroup (Fin 3) ℝ) = axialIsoPos z) ∨
      (∀ z : Circle, (φ z : Matrix.specialOrthogonalGroup (Fin 3) ℝ) = axialIsoNeg z) := by
  let e : ContinuousMonoidHom axialSO2Subgroup Circle :=
    ⟨axialSO2MulEquivCircle.toMonoidHom, axialSO2MulEquivCircle.continuous⟩
  obtain ⟨d, hd, -⟩ := Circle.existsUnique_zpowContinuousMonoidHom (e.comp φ)
  have hχ_inj : Function.Injective (fun z : Circle ↦ z ^ d) := fun z₁ z₂ hz ↦ by
    have h1 := DFunLike.congr_fun hd z₁; have h2 := DFunLike.congr_fun hd z₂
    simp only [Circle.zpowContinuousMonoidHom_apply] at h1 h2
    exact hφ (axialSO2MulEquivCircle.injective (h1.symm.trans (hz.trans h2)))
  rcases zpow_injective_eq_one_or_neg_one hχ_inj with rfl | rfl
  · left; intro z
    have hz : axialSO2MulEquivCircle (φ z) = z := by
      simpa [e, Circle.zpowContinuousMonoidHom_apply] using (DFunLike.congr_fun hd z).symm
    simpa [axialSO2MulEquivCircle_symm_coe] using
      congrArg (fun u ↦ (axialSO2MulEquivCircle.symm u : SO3)) hz
  · right; intro z
    have hz : axialSO2MulEquivCircle (φ z) = z⁻¹ := by
      simpa [e, Circle.zpowContinuousMonoidHom_apply] using (DFunLike.congr_fun hd z).symm
    have hs := congrArg (fun u ↦ (axialSO2MulEquivCircle.symm u : SO3)) hz
    rwa [ContinuousMulEquiv.symm_apply_apply, axialSO2MulEquivCircle_symm_coe] at hs

/-- Inside the abelian subgroup `axialSO2Subgroup`, `λ_+` and `λ_-` are not conjugate. -/
theorem axialIsoPos_not_conj_axialIsoNeg_in_axialSO2 :
    ¬ ∃ O : axialSO2Subgroup, ∀ z : Circle,
      O * ⟨axialIsoPos z, axialIsoPos_mem_axialSO2 z⟩ * O⁻¹ =
        ⟨axialIsoNeg z, axialIsoNeg_mem_axialSO2 z⟩ := by
  rintro ⟨O, hO⟩
  let z₀ : Circle := Circle.exp (Real.pi / 2)
  have hcomm : O * ⟨axialIsoPos z₀, axialIsoPos_mem_axialSO2 z₀⟩ * O⁻¹ =
      ⟨axialIsoPos z₀, axialIsoPos_mem_axialSO2 z₀⟩ :=
    axialSO2MulEquivCircle.injective (by simp [map_mul, map_inv, mul_assoc])
  have heq : axialIsoPos z₀ = axialIsoNeg z₀ := congrArg Subtype.val (hcomm.symm.trans (hO z₀))
  have h12 := congrFun (congrFun (congrArg Subtype.val heq) 1) 2
  rw [axialIsoPos_exp, axialIsoNeg_exp] at h12; simp [Real.sin_pi_div_two] at h12; linarith

private lemma coordinateHalfTurn_sq_eq_one (i j : Fin 3) (hij : i ≠ j) :
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) i j hij ^ 2 = 1 := by
  apply Subtype.ext; apply Matrix.ext_iff_mulVec.mpr; intro w; ext a
  rw [sq, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, OneMemClass.coe_one, Matrix.one_mulVec,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec]
  split_ifs <;> simp

private lemma coordinateHalfTurn_inv_eq (i j : Fin 3) (hij : i ≠ j) :
    (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) i j hij)⁻¹ =
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (R := ℝ) i j hij :=
  inv_eq_of_mul_eq_one_left (by rw [← sq]; exact coordinateHalfTurn_sq_eq_one i j hij)

/-- **Source erratum (`paper.tex`, lines 367–377)**: In `SO(3)`, `diag(-1, -1, 1)` conjugates
`λ_+` into `λ_-`, so `λ_+` and `λ_-`
lie in the same `SO(3)` conjugacy class. -/
theorem axialIsoPos_conj_coordinateHalfTurn (z : Circle) :
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (n := Fin 3) (R := ℝ) 0 1
        (by decide) * axialIsoPos z *
      (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (n := Fin 3) (R := ℝ) 0 1
        (by decide))⁻¹ =
      axialIsoNeg z := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext; apply Matrix.ext_iff_mulVec.mpr; intro w; ext a
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec]
  have hpos : ∀ u : Fin 3 → ℝ, (axialIsoPos z : M3) *ᵥ u =
      ![u 0, (z : ℂ).re * u 1 - (z : ℂ).im * u 2, (z : ℂ).im * u 1 + (z : ℂ).re * u 2] :=
    fun u ↦ by
      ext k; fin_cases k <;>
        simp [coe_axialIsoPos, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hneg : ∀ u : Fin 3 → ℝ, (axialIsoNeg z : M3) *ᵥ u =
      ![u 0, (z : ℂ).re * u 1 + (z : ℂ).im * u 2, -(z : ℂ).im * u 1 + (z : ℂ).re * u 2] :=
    fun u ↦ by
      ext k; fin_cases k <;>
        simp [coe_axialIsoNeg, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hpos, hneg]; fin_cases a <;> simp; ring

private lemma torusExp_sq_toSO3_eq {θ : ℝ}
    (hsq : TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ) ^ 2 = 1)
    (hne : TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ) ≠ 1) :
    TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ) =
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (n := Fin 3) (R := ℝ) 0 1
        (by decide) := by
  let z : Circle := Circle.exp (2 * θ)
  have hz : ((Circle.exp θ : ℂ) ^ 2) = (z : ℂ) := by
    rw [sq, ← Circle.coe_mul, ← Circle.exp_add, ← two_mul]
  have hmat : (TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ) : M3) =
      !![(z : ℂ).re, (z : ℂ).im, 0; -(z : ℂ).im, (z : ℂ).re, 0; 0, 0, 1] := by
    rw [TauCeti.SU2.torusExp_def, TauCeti.SU2.coe_toSO3_torusHom, hz]
  have hzne : z ≠ 1 := fun h1 ↦ hne <| Subtype.ext <| by
    rw [hmat, h1, Circle.coe_one, OneMemClass.coe_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq_mat : ((TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ) ^ 2 : SO3) : M3) = 1 := by
    rw [hsq, OneMemClass.coe_one]
  rw [sq, Submonoid.coe_mul, hmat] at hsq_mat
  have h00 := congrFun (congrFun hsq_mat 0) 0; have h01 := congrFun (congrFun hsq_mat 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h00 h01
  have hzsq : (z : ℂ) ^ 2 = 1 := Complex.ext
    (by rw [sq, Complex.mul_re, Complex.one_re]; linarith)
    (by rw [sq, Complex.mul_im, Complex.one_im]; linarith)
  have hz_neg : z = -1 :=
    (sq_eq_one_iff.mp hzsq).elim (fun h ↦ False.elim (hzne (Circle.ext h)))
      (fun h ↦ Circle.ext (by simpa using h))
  apply Subtype.ext; apply Matrix.ext_iff_mulVec.mpr; intro w; ext a
  rw [hmat, hz_neg, Circle.coe_neg, Circle.coe_one,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec]
  fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma conj_halfTurn01_by_rot02 :
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (n := Fin 3) (R := ℝ) 0 2
        (by decide) *
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (n := Fin 3) (R := ℝ) 0 1
        (by decide) *
      (TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (n := Fin 3) (R := ℝ) 0 2
        (by decide))⁻¹ =
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (n := Fin 3) (R := ℝ) 1 2
        (by decide) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext; apply Matrix.ext_iff_mulVec.mpr; intro w; ext a
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation_mulVec,
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec]
  fin_cases a <;> simp

private lemma zero_zero_eq_pm_one_of_comm_halfTurn12 {O : SO3}
    (hcomm : O *
        TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (n := Fin 3) (R := ℝ) 1 2
          (by decide) =
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (n := Fin 3) (R := ℝ) 1 2
          (by decide) * O) :
    O.1 0 0 = 1 ∨ O.1 0 0 = -1 := by
  let D := TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (n := Fin 3) (R := ℝ) 1 2
    (by decide)
  have hcol := congrArg (fun A : SO3 ↦ (A : M3) *ᵥ Pi.single 0 1) hcomm
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec] at hcol
  have hD0 : (D : M3) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    ext b
    rw [TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec]
    fin_cases b <;> simp
  change (O : M3) *ᵥ ((D : M3) *ᵥ Pi.single 0 1) = (D : M3) *ᵥ ((O : M3) *ᵥ Pi.single 0 1) at hcol
  rw [hD0] at hcol
  have h10 : O.1 1 0 = 0 := by
    have h := congrFun hcol 1
    rw [TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec] at h
    simp at h; linarith
  have h20 : O.1 2 0 = 0 := by
    have h := congrFun hcol 2
    rw [TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec] at h
    simp at h; linarith
  have hsq := so3_col0_sq_sum O; rw [h10, h20] at hsq; exact sq_eq_one_iff.mp (by linarith)

/-- Every injective continuous homomorphism `Circle → SO(3)` is conjugate in `SO(3)` to `λ_+`.
In particular, `Hom_inj(U(1), SO(3)) / SO(3)` is a singleton (`paper.tex`, lines 367–377). -/
theorem exists_conj_eq_axialIsoPos_of_injective
    (φ : ContinuousMonoidHom Circle (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    (hφ : Function.Injective φ) :
    ∃ O : Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ z : Circle, O * φ z * O⁻¹ = axialIsoPos z := by
  have hne_neg1 : (-1 : Circle) ≠ 1 := fun h ↦ by
    have h' := congrArg Subtype.val h; norm_num at h'
  have hφneg_ne : φ (-1) ≠ 1 := fun h ↦ hne_neg1 (hφ (h.trans (map_one φ).symm))
  have hφneg_sq : φ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  obtain ⟨g, hg⟩ := TauCeti.SU2.toSO3_surjective (φ (-1))
  obtain ⟨θ, _, u, hu_eq⟩ := TauCeti.SU2.exists_isConj_torusExp_mem_Icc g
  let R₀₂ := TauCeti.Matrix.SpecialOrthogonalGroup.coordinateRotation (n := Fin 3) (R := ℝ) 0 2
    (by decide)
  let U : SO3 := R₀₂ * TauCeti.SU2.toSO3 (u : TauCeti.SU2)
  have hT_conj : TauCeti.SU2.toSO3 (u : TauCeti.SU2) * φ (-1) *
      (TauCeti.SU2.toSO3 (u : TauCeti.SU2))⁻¹ =
      TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ) := by
    rw [← hg, ← map_inv, ← map_mul, ← map_mul, hu_eq.eq, mul_inv_cancel_right]
  have hT_sq : TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ) ^ 2 = 1 := by
    rw [← hT_conj, conj_pow, hφneg_sq, mul_one, mul_inv_cancel]
  have hT_ne : TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp θ) ≠ 1 := fun h ↦ hφneg_ne <| by
    rw [← hT_conj] at h
    simpa [mul_assoc] using congrArg
      (fun A : SO3 ↦ (TauCeti.SU2.toSO3 u)⁻¹ * A * TauCeti.SU2.toSO3 u) h
  have hU_neg : U * φ (-1) * U⁻¹ =
      TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (n := Fin 3) (R := ℝ) 1 2
        (by decide) := by
    calc U * φ (-1) * U⁻¹
        = R₀₂ * (TauCeti.SU2.toSO3 u * φ (-1) * (TauCeti.SU2.toSO3 u)⁻¹) * R₀₂⁻¹ := by
          simp [U, mul_assoc]
      _ = R₀₂ * TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (n := Fin 3) (R := ℝ)
            0 1 (by decide) * R₀₂⁻¹ := by rw [hT_conj, torusExp_sq_toSO3_eq hT_sq hT_ne]
      _ = _ := conj_halfTurn01_by_rot02
  let ψ : ContinuousMonoidHom Circle SO3 :=
    { toFun := fun z ↦ U * φ z * U⁻¹
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [map_mul, mul_assoc]
      continuous_toFun := (continuous_const.mul (map_continuous φ)).mul continuous_const }
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦
    hφ (by simpa [ψ, mul_assoc] using congrArg (fun A : SO3 ↦ U⁻¹ * A * U) h)
  have h00_pm : ∀ z : Circle, (ψ z : M3) 0 0 = 1 ∨ (ψ z : M3) 0 0 = -1 := fun z ↦
    zero_zero_eq_pm_one_of_comm_halfTurn12 (by
      rw [← hU_neg]
      have hψ : ψ z * ψ (-1) = ψ (-1) * ψ z := by rw [← map_mul, mul_comm z (-1), map_mul]
      exact hψ)
  let f : Circle → ℝ := fun z ↦ Matrix.specialOrthogonalGroup.coeEntries (ψ z) 0 0
  have hf_cont : Continuous f :=
    (Matrix.specialOrthogonalGroup.contMDiff_entry_coe 0 0).continuous.comp (map_continuous ψ)
  have hsub_pos : f '' Set.univ ⊆ Set.Ioi 0 :=
    (isPreconnected_univ.image f hf_cont.continuousOn).subset_right_of_subset_union
      (isOpen_Iio (a := (0 : ℝ))) (isOpen_Ioi (a := (0 : ℝ)))
      (Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ by
        linarith [Set.mem_Iio.mp hx1, Set.mem_Ioi.mp hx2])
      (by rintro _ ⟨z, -, rfl⟩
          rcases h00_pm z with h | h
          · right; change (0 : ℝ) < (ψ z : M3) 0 0; rw [h]; norm_num
          · left; change (ψ z : M3) 0 0 < 0; rw [h]; norm_num)
      ⟨f 1, ⟨1, Set.mem_univ _, rfl⟩, by simp [f, map_one]⟩
  have hmem_ax : ∀ z : Circle, ψ z ∈ axialSO2Subgroup := fun z ↦ by
    have hz_pos : (0 : ℝ) < f z := hsub_pos ⟨z, Set.mem_univ _, rfl⟩
    rcases h00_pm z with h | h
    · exact h
    · exfalso; have hfz : (ψ z : M3) 0 0 = f z := rfl; linarith
  let ψax : ContinuousMonoidHom Circle axialSO2Subgroup :=
    { toFun := fun z ↦ ⟨ψ z, hmem_ax z⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ψ _ _)
      continuous_toFun := (map_continuous ψ).subtype_mk hmem_ax }
  rcases eq_axialIsoPos_or_axialIsoNeg_of_injective_into_axialSO2 ψax
      (fun _ _ h ↦ hψ_inj (congrArg Subtype.val h)) with hpos | hneg
  · exact ⟨U, fun z ↦ hpos z⟩
  · let J := TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn (n := Fin 3) (R := ℝ) 0 1
      (by decide)
    refine ⟨J * U, fun z ↦ ?_⟩
    have hJ2 : J * J = 1 := by rw [← sq]; exact coordinateHalfTurn_sq_eq_one 0 1 (by decide)
    have hJi : J⁻¹ * J⁻¹ = 1 := by rw [coordinateHalfTurn_inv_eq, hJ2]
    have hψz : ψ z = axialIsoNeg z := hneg z
    have hcJ : J * axialIsoPos z * J⁻¹ = axialIsoNeg z := axialIsoPos_conj_coordinateHalfTurn z
    calc (J * U) * φ z * (J * U)⁻¹ = J * ψ z * J⁻¹ := by simp [ψ, mul_assoc]
      _ = J * axialIsoNeg z * J⁻¹ := by rw [hψz]
      _ = (J * J) * axialIsoPos z * (J⁻¹ * J⁻¹) := by rw [← hcJ]; simp only [mul_assoc]
      _ = axialIsoPos z := by rw [hJ2, hJi, one_mul, mul_one]

end AxialIsotropy

/-! ### 2. Axial Wang Matrix Subspace `𝒜^{ax}` -/

section AxialWangSubspace

private lemma eq_axialMat_of_comm_quarterTurn {M : M3}
    (hc : Commute M (axialIsoPos (Circle.exp (Real.pi / 2))).1) :
    ∃ a b c : ℝ, M = axialMat a b c := by
  change M * (axialIsoPos (Circle.exp (Real.pi / 2)) : M3) =
    (axialIsoPos (Circle.exp (Real.pi / 2)) : M3) * M at hc
  rw [axialIsoPos_exp, Real.cos_pi_div_two, Real.sin_pi_div_two] at hc
  have h01 := congrFun (congrFun hc 0) 1
  have h02 := congrFun (congrFun hc 0) 2
  have h10 := congrFun (congrFun hc 1) 0
  have h20 := congrFun (congrFun hc 2) 0
  have h11 := congrFun (congrFun hc 1) 1
  have h12 := congrFun (congrFun hc 1) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h01 h02 h10 h20 h11 h12
  refine ⟨M 0 0, M 1 1, M 2 1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [axialMat] <;> linarith

/-- The 3-dimensional axial Wang subspace `𝒜^{ax} = {M ∈ M₃(ℝ) | ∀ z ∈ U(1), M λ_+(z) = λ_+(z) M}`.
-/
def axialWangSubmodule : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {M | ∀ z : Circle, Commute M (axialIsoPos z).1}
  zero_mem' _ := by simp [Commute, SemiconjBy]
  add_mem' h₁ h₂ z := by simpa [Commute, SemiconjBy] using (h₁ z).add_left (h₂ z)
  smul_mem' c _ h z := by simpa [Commute, SemiconjBy] using (h z).smul_left c

theorem mem_axialWangSubmodule_commute (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M ∈ axialWangSubmodule ↔ ∀ z : Circle, Commute M (axialIsoPos z).1 :=
  Iff.rfl

theorem mem_axialWangSubmodule_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M ∈ axialWangSubmodule ↔
      ∃ a b c : ℝ, M = !![a, 0, 0; 0, b, -c; 0, c, b] := by
  refine ⟨fun hM ↦ eq_axialMat_of_comm_quarterTurn (hM (Circle.exp (Real.pi / 2))), ?_⟩
  rintro ⟨a, b, c, rfl⟩ z
  change axialMat a b c * (axialIsoPos z : M3) = (axialIsoPos z : M3) * axialMat a b c
  rw [coe_axialIsoPos]
  change axialMat a b c * axialMat 1 (z : ℂ).re (z : ℂ).im =
    axialMat 1 (z : ℂ).re (z : ℂ).im * axialMat a b c
  rw [axialMat_mul, axialMat_mul, mul_one, one_mul]; congr 1 <;> ring

theorem mem_axialWangSubmodule_iff_axialIsoNeg (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M ∈ axialWangSubmodule ↔ ∀ z : Circle, Commute M (axialIsoNeg z).1 :=
  ⟨fun h z ↦ by rw [axialIsoNeg_apply]; exact h z⁻¹,
    fun h z ↦ by rw [← inv_inv z, ← axialIsoNeg_apply]; exact h z⁻¹⟩

private lemma axialMat_mem_axialWangSubmodule (a b c : ℝ) :
    axialMat a b c ∈ axialWangSubmodule :=
  (mem_axialWangSubmodule_iff _).mpr ⟨a, b, c, rfl⟩

/-- Continuous linear equivalence `axialWangSubmodule ≃L[ℝ] ℝ × ℂ` sending
`diag(a, [[b, -c], [c, b]])` to `(a, b + c * I)`. -/
def axialWangCLE : axialWangSubmodule ≃L[ℝ] ℝ × ℂ where
  toFun M := (M.1 0 0, ⟨M.1 1 1, M.1 2 1⟩)
  invFun p := ⟨axialMat p.1 p.2.re p.2.im, axialMat_mem_axialWangSubmodule p.1 p.2.re p.2.im⟩
  left_inv M := Subtype.ext <| by
    obtain ⟨a, b, c, hM⟩ := (mem_axialWangSubmodule_iff M.1).mp M.2
    have h00 : M.1 0 0 = a := by rw [hM]; rfl
    have h11 : M.1 1 1 = b := by rw [hM]; rfl
    have h21 : M.1 2 1 = c := by rw [hM]; rfl
    dsimp only; rw [h00, h11, h21, hM, axialMat]
  right_inv _ := by ext <;> rfl
  map_add' _ _ := Prod.ext rfl (Complex.ext (by simp) (by simp))
  map_smul' _ _ := Prod.ext rfl (Complex.ext (by simp) (by simp))
  continuous_toFun := by
    have h00 : Continuous fun M : axialWangSubmodule ↦ M.1 0 0 :=
      (continuous_apply 0).comp ((continuous_apply 0).comp continuous_subtype_val)
    have h11 : Continuous fun M : axialWangSubmodule ↦ M.1 1 1 :=
      (continuous_apply 1).comp ((continuous_apply 1).comp continuous_subtype_val)
    have h21 : Continuous fun M : axialWangSubmodule ↦ M.1 2 1 :=
      (continuous_apply 1).comp ((continuous_apply 2).comp continuous_subtype_val)
    exact Continuous.prodMk h00 (((Complex.continuous_ofReal.comp h11).add
      ((Complex.continuous_ofReal.comp h21).mul
        (continuous_const (y := Complex.I)))).congr fun M ↦ Complex.ext (by simp) (by simp))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
    have ha : Continuous fun p : ℝ × ℂ ↦ p.1 := continuous_fst
    have hre : Continuous fun p : ℝ × ℂ ↦ p.2.re := Complex.continuous_re.comp continuous_snd
    have him : Continuous fun p : ℝ × ℂ ↦ p.2.im := Complex.continuous_im.comp continuous_snd
    fin_cases i <;> fin_cases j <;> simp only [axialMat] <;>
      first | exact continuous_const | exact ha | exact hre | exact him | exact him.neg

/-- Linear equivalence `axialWangSubmodule ≃ₗ[ℝ] ℝ × ℂ` sending
`diag(a, [[b, -c], [c, b]])` to `(a, b + c * I)`. -/
def axialWangEquivRealProdComplex : axialWangSubmodule ≃ₗ[ℝ] ℝ × ℂ :=
  axialWangCLE.toLinearEquiv

@[simp]
theorem axialWangCLE_apply (M : axialWangSubmodule) :
    axialWangCLE M = (M.1 0 0, ⟨M.1 1 1, M.1 2 1⟩) := by
  rfl

@[simp]
theorem coe_axialWangCLE_symm (p : ℝ × ℂ) :
    (axialWangCLE.symm p : Matrix (Fin 3) (Fin 3) ℝ) =
      !![p.1, 0, 0; 0, p.2.re, -p.2.im; 0, p.2.im, p.2.re] := by
  rfl

@[simp]
theorem axialWangEquivRealProdComplex_apply (M : axialWangSubmodule) :
    axialWangEquivRealProdComplex M = (M.1 0 0, ⟨M.1 1 1, M.1 2 1⟩) := by
  rfl

@[simp]
theorem coe_axialWangEquivRealProdComplex_symm (p : ℝ × ℂ) :
    (axialWangEquivRealProdComplex.symm p : Matrix (Fin 3) (Fin 3) ℝ) =
      !![p.1, 0, 0; 0, p.2.re, -p.2.im; 0, p.2.im, p.2.re] := by
  rfl

/-- Coordinate isomorphism `axialWangSubmodule ≃ₗ[ℝ] (Fin 3 → ℝ)` sending
`diag(a, [[b, -c], [c, b]])` to `![a, b, c]`. -/
def axialWangEquivFin3 : axialWangSubmodule ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun M := ![M.1 0 0, M.1 1 1, M.1 2 1]
  invFun v := ⟨axialMat (v 0) (v 1) (v 2), axialMat_mem_axialWangSubmodule (v 0) (v 1) (v 2)⟩
  left_inv M := Subtype.ext <| by
    obtain ⟨a, b, c, hM⟩ := (mem_axialWangSubmodule_iff M.1).mp M.2
    have h00 : M.1 0 0 = a := by rw [hM]; rfl
    have h11 : M.1 1 1 = b := by rw [hM]; rfl
    have h21 : M.1 2 1 = c := by rw [hM]; rfl
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h21, hM, axialMat]
  right_inv _ := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

@[simp]
theorem axialWangEquivFin3_apply (M : axialWangSubmodule) :
    axialWangEquivFin3 M = ![M.1 0 0, M.1 1 1, M.1 2 1] := by
  rfl

@[simp]
theorem coe_axialWangEquivFin3_symm (v : Fin 3 → ℝ) :
    (axialWangEquivFin3.symm v : Matrix (Fin 3) (Fin 3) ℝ) =
      !![v 0, 0, 0; 0, v 1, -v 2; 0, v 2, v 1] := by
  rfl

theorem axialIsoPos_mul_mem_axialWang (z : Circle) (M : axialWangSubmodule) :
    (axialIsoPos z).1 * M.1 ∈ axialWangSubmodule := by
  obtain ⟨a, b, c, hM⟩ := (mem_axialWangSubmodule_iff M.1).mp M.2
  rw [hM, coe_axialIsoPos]
  change axialMat 1 (z : ℂ).re (z : ℂ).im * axialMat a b c ∈ axialWangSubmodule
  rw [axialMat_mul]; exact axialMat_mem_axialWangSubmodule _ _ _

/-- Left `MulAction` of `Circle` on `axialWangSubmodule` via `(z, M) ↦ (axialIsoPos z).1 * M`. -/
instance instMulActionCircleAxialWang : MulAction Circle axialWangSubmodule where
  smul z M := ⟨(axialIsoPos z).1 * M.1, axialIsoPos_mul_mem_axialWang z M⟩
  one_smul M := Subtype.ext <| by
    change (axialIsoPos (1 : Circle)).1 * M.1 = M.1
    rw [map_one, OneMemClass.coe_one, Matrix.one_mul]
  mul_smul z₁ z₂ M := Subtype.ext <| by
    change (axialIsoPos (z₁ * z₂)).1 * M.1 = (axialIsoPos z₁).1 * ((axialIsoPos z₂).1 * M.1)
    rw [map_mul, Submonoid.coe_mul, Matrix.mul_assoc]

@[simp]
theorem coe_circle_smul_axialWang (z : Circle) (M : axialWangSubmodule) :
    ((z • M : axialWangSubmodule) : Matrix (Fin 3) (Fin 3) ℝ) = (axialIsoPos z).1 * M.1 := by
  rfl

/-- Left `MulAction` of `axialSO2Subgroup` on `axialWangSubmodule` via `(O, M) ↦ O.1.1 * M`. -/
@[instance_reducible]
def axialSO2WangMulAction : MulAction axialSO2Subgroup axialWangSubmodule :=
  MulAction.compHom axialWangSubmodule axialSO2MulEquivCircle.toMonoidHom

theorem axialSO2WangMulAction_smul_coe (O : axialSO2Subgroup) (M : axialWangSubmodule) :
    ((@HSMul.hSMul _ _ _ (@instHSMul _ _ axialSO2WangMulAction.toSMul) O M :
      axialWangSubmodule) : Matrix (Fin 3) (Fin 3) ℝ) = O.1.1 * M.1 := by
  change (axialIsoPos (axialSO2MulEquivCircle O)).1 * M.1 = O.1.1 * M.1
  have hO : axialIsoPos (axialSO2MulEquivCircle O) = O.1 := by
    rw [← axialSO2MulEquivCircle_symm_coe]
    exact congrArg Subtype.val (axialSO2MulEquivCircle.symm_apply_apply O)
  rw [hO]

/-- Continuity of the `Circle` action on `axialWangSubmodule`. -/
instance instContinuousSMulCircleAxialWang :
    ContinuousSMul Circle axialWangSubmodule where
  continuous_smul := Continuous.subtype_mk
    (((continuous_subtype_val.comp (map_continuous axialIsoPos)).comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)) _

/-- `axialWangEquivRealProdComplex` intertwines `z • M` with `(a, (z : ℂ) * w)`. -/
theorem axialWangEquivRealProdComplex_smul (z : Circle) (M : axialWangSubmodule) :
    axialWangEquivRealProdComplex (z • M) =
      ((axialWangEquivRealProdComplex M).1, (z : ℂ) * (axialWangEquivRealProdComplex M).2) := by
  obtain ⟨a, b, c, hM⟩ := (mem_axialWangSubmodule_iff M.1).mp M.2
  have h1 : (z • M).1 = axialMat (1 * a) ((z : ℂ).re * b - (z : ℂ).im * c)
      ((z : ℂ).im * b + (z : ℂ).re * c) := by
    rw [coe_circle_smul_axialWang, coe_axialIsoPos, hM]
    change axialMat 1 (z : ℂ).re (z : ℂ).im * axialMat a b c = _; rw [axialMat_mul]
  have hM00 : M.1 0 0 = a := by rw [hM]; rfl
  have hM11 : M.1 1 1 = b := by rw [hM]; rfl
  have hM21 : M.1 2 1 = c := by rw [hM]; rfl
  rw [axialWangEquivRealProdComplex_apply, axialWangEquivRealProdComplex_apply]
  refine Prod.ext (by change (z • M).1 0 0 = M.1 0 0; rw [h1, axialMat, one_mul, hM00]; rfl)
    (Complex.ext
      (by
        change (z • M).1 1 1 = ((z : ℂ) * ⟨M.1 1 1, M.1 2 1⟩).re
        rw [h1, Complex.mul_re, hM11, hM21]; rfl)
      (by
        change (z • M).1 2 1 = ((z : ℂ) * ⟨M.1 1 1, M.1 2 1⟩).im
        rw [h1, Complex.mul_im, hM11, hM21]; simp [axialMat]; ring))

/-- `axialWangCLE` intertwines `z • M` with `(a, (z : ℂ) * w)`. -/
theorem axialWangCLE_smul (z : Circle) (M : axialWangSubmodule) :
    axialWangCLE (z • M) = ((axialWangCLE M).1, (z : ℂ) * (axialWangCLE M).2) :=
  axialWangEquivRealProdComplex_smul z M

end AxialWangSubspace

/-! ### 3. Concrete Axial Homogeneous Space and Proposition 4.1 -/

section AxialHomogeneousSpace

theorem centralizer_range_axialIsoPos_eq :
    Subgroup.centralizer (Set.range (axialIsoPos : Circle →
      Matrix.specialOrthogonalGroup (Fin 3) ℝ)) = axialSO2Subgroup := by
  apply le_antisymm
  · intro O hO
    have hcomm : Commute O.1 (axialIsoPos (Circle.exp (Real.pi / 2))).1 :=
      congrArg Subtype.val
        (Subgroup.mem_centralizer_iff.mp hO _ ⟨Circle.exp (Real.pi / 2), rfl⟩).symm
    obtain ⟨a, b, c, hmat⟩ := eq_axialMat_of_comm_quarterTurn hcomm
    have horth := (_root_.Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
      (_root_.Matrix.mem_specialOrthogonalGroup_iff.mp O.2).1
    have h11 : b * b + c * c = 1 := by
      have h := congrFun (congrFun horth 1) 1
      simpa [hmat, axialMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] using h
    have hdet : a * (b * b + c * c) = 1 := by
      have hd := (_root_.Matrix.mem_specialOrthogonalGroup_iff.mp O.2).2
      rw [hmat, axialMat, Matrix.det_fin_three] at hd
      simp at hd; linarith
    change O.1 0 0 = 1
    have ha00 : O.1 0 0 = a := by rw [hmat]; rfl
    rw [ha00]; nlinarith
  · intro O hO; rw [Subgroup.mem_centralizer_iff]; rintro _ ⟨z, rfl⟩
    let w : Circle := axialSO2MulEquivCircle ⟨O, hO⟩
    have hw : axialIsoPos w = O := by
      rw [← axialSO2MulEquivCircle_symm_coe]
      exact congrArg Subtype.val (axialSO2MulEquivCircle.symm_apply_apply ⟨O, hO⟩)
    rw [← hw, ← map_mul, mul_comm z w, map_mul]

theorem centralizer_range_axialIsoNeg_eq :
    Subgroup.centralizer (Set.range (axialIsoNeg : Circle →
      Matrix.specialOrthogonalGroup (Fin 3) ℝ)) = axialSO2Subgroup := by
  have hr : Set.range (axialIsoNeg : Circle → SO3) = Set.range (axialIsoPos : Circle → SO3) := by
    ext O
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z⁻¹, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z⁻¹, by simpa [axialIsoNeg_apply] using hz⟩⟩
  rw [hr, centralizer_range_axialIsoPos_eq]

theorem contMDiff_axialIsoPos : ContMDiff (𝓡 1) (𝓡 3) ω axialIsoPos := by
  have _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω (fun z : Circle ↦ (z : ℂ)) := contMDiff_coe_sphere
  have hre := Complex.reCLM.contDiff.contMDiff.comp hcoe
  have him := Complex.imCLM.contDiff.contMDiff.comp hcoe
  refine ContMDiff.codRestrict_specialOrthogonalGroup_of_entries (fun i j ↦ ?_) fun z ↦
    (axialIsoPos z).2
  fin_cases i <;> fin_cases j <;> simp only [coe_axialIsoPos, Matrix.of_apply] <;>
    first | exact contMDiff_const | exact hre | exact him | exact him.neg

theorem contMDiff_axialIsoNeg : ContMDiff (𝓡 1) (𝓡 3) ω axialIsoNeg :=
  contMDiff_axialIsoPos.comp (contMDiff_inv (I := 𝓡 1) ω)


end AxialHomogeneousSpace

end Papers.arxiv_2507_06104
