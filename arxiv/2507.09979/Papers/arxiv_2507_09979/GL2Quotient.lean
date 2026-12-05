module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import Papers.arxiv_2507_09979.GL2Cosets
public import Papers.arxiv_2507_09979.GL2HaarMeasure
public import Papers.arxiv_2507_09979.GL2Theta

import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Group.ProperlyDiscontinuous

/-!
# Arithmetic Quotient $\mathrm{GL}_2(\mathbb{R}) / \mathrm{GL}_2(\mathbb{Z})$ and Quotient Measure

This module embeds nonsingular integer $2 \times 2$ matrices and $\mathrm{GL}_2(\mathbb{Z})$ into
$\mathrm{GL}_2(\mathbb{R})$, proves that $\mathrm{GL}_2(\mathbb{Z})$ acts properly discontinuously
and freely on $\mathrm{GL}_2(\mathbb{R})$ by right multiplication, constructs a measurable
fundamental domain and the canonical quotient Haar measure `HeckeBaxter.gl2QuotientHaar` on
`GL (Fin 2) ℝ ⧸ gl2ZSubgroup`, descends the Gram involution $g \mapsto (g^\top)^{-1}$ to a
measure-preserving equivalence of the quotient, and defines the $\mathrm{GL}_2(\mathbb{Z})$-reduced
theta series $\Theta^{**}$ (`\label{Theta23}`, eq. `(4.37)`).

## Main declarations

- **Embeddings of $\mathrm{Mat}_2^*(\mathbb{Z})$ and $\mathrm{GL}_2(\mathbb{Z})$**:
  `HeckeBaxter.mat2StarToGL2R`, `HeckeBaxter.upperTriRepGL`, `HeckeBaxter.mat2StarRepGL`,
  `HeckeBaxter.mat2StarEquivGL2ZProd`, `HeckeBaxter.gl2ZSubgroup`, `HeckeBaxter.gl2ZToSubgroup`.
- **Proper discontinuity, fundamental domain, and quotient Haar measure**:
  `HeckeBaxter.tendsto_gl2ZSubgroup_cofinite_cocompact`,
  `HeckeBaxter.instProperlyDiscontinuousSMulGL2ZOp`, `HeckeBaxter.gl2ZFundDomain`,
  `HeckeBaxter.measurableSet_gl2ZFundDomain`, `HeckeBaxter.isFundamentalDomain_gl2ZFundDomain`,
  `HeckeBaxter.gl2QuotientHaar`, `HeckeBaxter.gl2QuotientHaar_eq_of_isFundamentalDomain`.
- **Quotient invariants, Gram involution, and $\Theta^{**}$**:
  `HeckeBaxter.quotientAbsDet`, `HeckeBaxter.gramInvQuot`,
  `HeckeBaxter.measurePreserving_gramInvQuot`, `HeckeBaxter.gl2ThetaDoubleStar`,
  `HeckeBaxter.gl2ThetaDoubleStarC`, `HeckeBaxter.tsum_gl2ZSubgroup_gl2ThetaDoubleStar_gram`.

## Source correspondence

- `HBGL2Qv2.tex` (`arXiv:2507.09979v2`):
  - Section 4, eqs. `(4.34)` (`\label{GHBO1x}`), `(4.37)` (`\label{Theta23}`), `(4.39)`
    (`\label{ALL}`), and Section 5, eqs. `(5.1)`, `(5.8)`–`(5.12)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open MeasureTheory Measure Set Filter Real TopologicalSpace
open scoped ENNReal NNReal Matrix Topology Papers.arxiv_2507_09979.HeckeBaxter

/-! ### 1. Embedding nonsingular integer matrices into `GL (Fin 2) ℝ` -/

private lemma det_map_intCast_eq (x : Matrix (Fin 2) (Fin 2) ℤ) :
    (x.map (Int.cast : ℤ → ℝ)).det = (x.det : ℝ) := by
  simpa only [RingHom.mapMatrix_apply, Int.coe_castRingHom] using
    ((Int.castRingHom ℝ).map_det x).symm

/-- Embed a nonsingular integer matrix `x : Matrix (Fin 2) (Fin 2) ℤ` (`x.det ≠ 0`) as an element
of `GL (Fin 2) ℝ`. -/
def mat2StarToGL2R (x : Matrix (Fin 2) (Fin 2) ℤ) (hx : x.det ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mk'' (x.map (Int.cast : ℤ → ℝ))
    (isUnit_iff_ne_zero.mpr <| by rw [det_map_intCast_eq]; exact Int.cast_ne_zero.mpr hx)

/-- Defining equation for `mat2StarToGL2R` at the matrix level. -/
theorem mat2StarToGL2R_def (x : Matrix (Fin 2) (Fin 2) ℤ) (hx : x.det ≠ 0) :
    mat2StarToGL2R x hx =
      Matrix.GeneralLinearGroup.mk'' (x.map (Int.cast : ℤ → ℝ))
        (isUnit_iff_ne_zero.mpr <| by rw [det_map_intCast_eq]; exact Int.cast_ne_zero.mpr hx) := by
  rfl

@[simp]
theorem mat2StarToGL2R_coe (x : Matrix (Fin 2) (Fin 2) ℤ) (hx : x.det ≠ 0) :
    (mat2StarToGL2R x hx : Matrix (Fin 2) (Fin 2) ℝ) = x.map (Int.cast : ℤ → ℝ) := by
  rfl

/-- Determinant of `mat2StarToGL2R x hx` equals `(x.det : ℝ)`. -/
theorem mat2StarToGL2R_det (x : Matrix (Fin 2) (Fin 2) ℤ) (hx : x.det ≠ 0) :
    (mat2StarToGL2R x hx : Matrix (Fin 2) (Fin 2) ℝ).det = (x.det : ℝ) :=
  det_map_intCast_eq x

/-- Absolute determinant of `mat2StarToGL2R x hx` equals `(x.det.natAbs : ℝ)`. -/
theorem mat2StarToGL2R_det_abs (x : Matrix (Fin 2) (Fin 2) ℤ) (hx : x.det ≠ 0) :
    |(mat2StarToGL2R x hx : Matrix (Fin 2) (Fin 2) ℝ).det| = (x.det.natAbs : ℝ) := by
  rw [mat2StarToGL2R_det, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- `mat2StarToGL2R` preserves matrix multiplication of nonsingular integer matrices. -/
theorem mat2StarToGL2R_mul (x y : Matrix (Fin 2) (Fin 2) ℤ) (hx : x.det ≠ 0) (hy : y.det ≠ 0) :
    mat2StarToGL2R (x * y) (by rw [Matrix.det_mul]; exact mul_ne_zero hx hy) =
      mat2StarToGL2R x hx * mat2StarToGL2R y hy := by
  apply Units.ext
  simpa only [mat2StarToGL2R_coe, Units.val_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom]
    using (Int.castRingHom ℝ).mapMatrix.map_mul x y

/-- On `γ : GL (Fin 2) ℤ`, `mat2StarToGL2R` agrees with `Matrix.GeneralLinearGroup.map`. -/
theorem mat2StarToGL2R_gl2Z_coe (γ : GL (Fin 2) ℤ) :
    mat2StarToGL2R (γ : Matrix (Fin 2) (Fin 2) ℤ) (Matrix.GeneralLinearGroup.det_ne_zero γ) =
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ := by
  apply Units.ext
  rfl

/-- Embed an upper-triangular representative `t : UpperTriRepIndex n` into `GL (Fin 2) ℝ`. -/
def upperTriRepGL {n : ℕ+} (t : UpperTriRepIndex n) : GL (Fin 2) ℝ :=
  mat2StarToGL2R (upperTriRepMat t)
    (by rw [upperTriRepMat_det]; exact Int.natCast_ne_zero.mpr n.ne_zero)

/-- Defining equation for `upperTriRepGL`. -/
theorem upperTriRepGL_def {n : ℕ+} (t : UpperTriRepIndex n) :
    upperTriRepGL t =
      mat2StarToGL2R (upperTriRepMat t)
        (by rw [upperTriRepMat_det]; exact Int.natCast_ne_zero.mpr n.ne_zero) := by
  rfl

@[simp]
theorem upperTriRepGL_coe {n : ℕ+} (t : UpperTriRepIndex n) :
    (upperTriRepGL t : Matrix (Fin 2) (Fin 2) ℝ) = (upperTriRepMat t).map (Int.cast : ℤ → ℝ) := by
  rfl

/-- Determinant of `upperTriRepGL t` equals `(n : ℝ)`. -/
theorem upperTriRepGL_det {n : ℕ+} (t : UpperTriRepIndex n) :
    (upperTriRepGL t : Matrix (Fin 2) (Fin 2) ℝ).det = (n : ℝ) := by
  rw [upperTriRepGL_def, mat2StarToGL2R_det, upperTriRepMat_det, Int.cast_natCast]

/-- Absolute determinant of `upperTriRepGL t` equals `(n : ℝ)`. -/
theorem upperTriRepGL_det_abs {n : ℕ+} (t : UpperTriRepIndex n) :
    |(upperTriRepGL t : Matrix (Fin 2) (Fin 2) ℝ).det| = (n : ℝ) := by
  rw [upperTriRepGL_det, abs_of_pos (Nat.cast_pos.mpr n.pos)]

/-- Embed a coset representative `t : Mat2StarRepIndex` of
$\mathrm{GL}_2(\mathbb{Z}) \backslash \mathrm{Mat}_2^*(\mathbb{Z})$ into `GL (Fin 2) ℝ`. -/
def mat2StarRepGL (t : Mat2StarRepIndex) : GL (Fin 2) ℝ :=
  mat2StarToGL2R (mat2StarRepMat t) (mat2StarRepMat_det_ne_zero t)

/-- Defining equation for `mat2StarRepGL`. -/
theorem mat2StarRepGL_def (t : Mat2StarRepIndex) :
    mat2StarRepGL t = mat2StarToGL2R (mat2StarRepMat t) (mat2StarRepMat_det_ne_zero t) := by
  rfl

@[simp]
theorem mat2StarRepGL_coe (t : Mat2StarRepIndex) :
    (mat2StarRepGL t : Matrix (Fin 2) (Fin 2) ℝ) = (mat2StarRepMat t).map (Int.cast : ℤ → ℝ) := by
  rfl

/-- Determinant of `mat2StarRepGL t` equals `t.1.1 * t.1.2.2`. -/
theorem mat2StarRepGL_det (t : Mat2StarRepIndex) :
    (mat2StarRepGL t : Matrix (Fin 2) (Fin 2) ℝ).det = (t.1.1 : ℝ) * (t.1.2.2 : ℝ) := by
  rw [mat2StarRepGL_def, mat2StarToGL2R_det, mat2StarRepMat_det, Int.cast_mul, Int.cast_natCast,
    Int.cast_natCast]

/-- Absolute determinant of `mat2StarRepGL t` equals `((t.1.1 * t.1.2.2 : ℕ) : ℝ)`. -/
theorem mat2StarRepGL_det_abs (t : Mat2StarRepIndex) :
    |(mat2StarRepGL t : Matrix (Fin 2) (Fin 2) ℝ).det| = ((t.1.1 * t.1.2.2 : ℕ) : ℝ) := by
  rw [mat2StarRepGL_det, Nat.cast_mul,
    abs_of_pos (mul_pos (Nat.cast_pos.mpr t.2.1) (Nat.cast_pos.mpr t.2.2.1))]

@[simp]
theorem mat2StarRepGL_equivSigma_symm (s : Σ n : ℕ+, UpperTriRepIndex n) :
    mat2StarRepGL (mat2StarRepIndexEquivSigma.symm s) = upperTriRepGL s.2 := by
  apply Units.ext
  rfl

/-- Canonical bijection $\mathrm{GL}_2(\mathbb{Z}) \times \mathrm{Mat2StarRepIndex} \simeq
\mathrm{Mat}_2^*(\mathbb{Z})$ sending $(\gamma, t) \mapsto \gamma \cdot \mathrm{mat2StarRepMat}\,t$
(Lemma 4.1). -/
def mat2StarEquivGL2ZProd :
    GL (Fin 2) ℤ × Mat2StarRepIndex ≃ { α : Matrix (Fin 2) (Fin 2) ℤ // α.det ≠ 0 } where
  toFun p :=
    ⟨(p.1 : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat p.2, by
      rw [Matrix.det_mul]
      exact mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero p.1)
        (mat2StarRepMat_det_ne_zero p.2)⟩
  invFun α :=
    let ht := existsUnique_gl2Z_mul_mat2StarRep α.1 α.2
    (ht.choose_spec.1.choose, ht.choose)
  left_inv p := by
    dsimp only
    set α : Matrix (Fin 2) (Fin 2) ℤ := (p.1 : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat p.2
    have hα : α.det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero p.1)
        (mat2StarRepMat_det_ne_zero p.2)
    let ht := existsUnique_gl2Z_mul_mat2StarRep α hα
    have hγ_uniq : ∃! γ : GL (Fin 2) ℤ, α = (γ : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat p.2 :=
      ⟨p.1, rfl, fun γ₁ hγ₁ ↦ by
        have hδ := HeckeBaxter.gl2Z_cancel_left hγ₁
        rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul] at hδ
        exact inv_mul_eq_one.mp (HeckeBaxter.upperTriRep_unique_aux p.2.2.1 p.2.2.2.1 p.2.2.2.2
          p.2.2.1 p.2.2.2.1 p.2.2.2.2 hδ).2.2.2⟩
    have ht_eq : ht.choose = p.2 := (ht.choose_spec.2 p.2 hγ_uniq).symm
    refine Prod.ext ?_ ht_eq
    have hγ_spec : α = (ht.choose_spec.1.choose : Matrix (Fin 2) (Fin 2) ℤ) *
        mat2StarRepMat p.2 := by
      simpa only [ht_eq] using ht.choose_spec.1.choose_spec.1
    exact hγ_uniq.unique hγ_spec rfl
  right_inv α := by
    apply Subtype.ext
    dsimp only
    exact (existsUnique_gl2Z_mul_mat2StarRep α.1 α.2).choose_spec.1.choose_spec.1.symm

@[simp]
theorem mat2StarEquivGL2ZProd_coe (p : GL (Fin 2) ℤ × Mat2StarRepIndex) :
    (mat2StarEquivGL2ZProd p).1 = (p.1 : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat p.2 := by
  rfl

/-- Embedding `mat2StarEquivGL2ZProd p` into `GL (Fin 2) ℝ` factors as the product of the embedded
`GL (Fin 2) ℤ` element and `mat2StarRepGL p.2`. -/
theorem mat2StarToGL2R_mat2StarEquivGL2ZProd (p : GL (Fin 2) ℤ × Mat2StarRepIndex) :
    mat2StarToGL2R (mat2StarEquivGL2ZProd p).1 (mat2StarEquivGL2ZProd p).2 =
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) p.1 * mat2StarRepGL p.2 := by
  apply Units.ext
  ext i j
  change (((p.1 : Matrix (Fin 2) (Fin 2) ℤ) * mat2StarRepMat p.2).map (Int.cast : ℤ → ℝ)) i j =
    (((p.1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) *
      (mat2StarRepMat p.2).map (Int.cast : ℤ → ℝ)) i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### 2. Arithmetic subgroup `gl2ZSubgroup` and proper discontinuity -/

/-- The arithmetic subgroup $\mathrm{GL}_2(\mathbb{Z}) \le \mathrm{GL}_2(\mathbb{R})$ realized as
the range of `Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)`. -/
def gl2ZSubgroup : Subgroup (GL (Fin 2) ℝ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range

/-- Defining equation for `gl2ZSubgroup`. -/
theorem gl2ZSubgroup_def :
    gl2ZSubgroup = (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range := by
  rfl

/-- Membership in `gl2ZSubgroup` characterizes matrices lifted from `GL (Fin 2) ℤ`. -/
theorem mem_gl2ZSubgroup_iff (g : GL (Fin 2) ℝ) :
    g ∈ gl2ZSubgroup ↔
      ∃ γ : GL (Fin 2) ℤ, Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ = g :=
  Iff.rfl

private lemma map_intCastRingHom_injective :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)) := by
  intro γ₁ γ₂ h
  apply Units.ext
  ext i j
  have hij := congr_fun (congr_fun
    (congrArg (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) h) i) j
  exact Int.cast_injective hij

/-- Canonical group isomorphism `GL (Fin 2) ℤ ≃* gl2ZSubgroup`. -/
def gl2ZToSubgroup : GL (Fin 2) ℤ ≃* gl2ZSubgroup :=
  MulEquiv.ofBijective
    ((Matrix.GeneralLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)).rangeRestrict)
    ⟨fun _ _ h ↦ map_intCastRingHom_injective (congrArg Subtype.val h),
      fun ⟨_, γ, hγ⟩ ↦ ⟨γ, Subtype.ext hγ⟩⟩

@[simp]
theorem gl2ZToSubgroup_coe (γ : GL (Fin 2) ℤ) :
    (gl2ZToSubgroup γ : GL (Fin 2) ℝ) = Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ := by
  rfl

@[simp]
theorem gl2ZSubgroup_det_abs (γ : gl2ZSubgroup) :
    |((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
  obtain ⟨γ₀, rfl⟩ := gl2ZToSubgroup.surjective γ
  have hdet : (((gl2ZToSubgroup γ₀ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).det =
      ((γ₀ : Matrix (Fin 2) (Fin 2) ℤ).det : ℝ) := by
    simpa [gl2ZToSubgroup_coe] using det_map_intCast_eq (γ₀ : Matrix (Fin 2) (Fin 2) ℤ)
  rw [hdet, ← Matrix.GeneralLinearGroup.val_det_apply]
  rcases Int.units_eq_one_or γ₀.det with h1 | h1 <;> simp [h1]

/-- `GL (Fin 2) ℤ` is countable. -/
scoped instance instCountableGL2Z : Countable (GL (Fin 2) ℤ) := by
  let toTuple : GL (Fin 2) ℤ → (Fin 2 × Fin 2 → ℤ) := fun γ p ↦
    (γ : Matrix (Fin 2) (Fin 2) ℤ) p.1 p.2
  have hinj : Function.Injective toTuple := fun γ₁ γ₂ h ↦ by
    apply Units.ext
    ext i j
    exact congr_fun h (i, j)
  exact hinj.countable

/-- `gl2ZSubgroup` is countable. -/
instance instCountableGL2ZSubgroup : Countable gl2ZSubgroup :=
  gl2ZToSubgroup.toEquiv.countable_iff.mp inferInstance

/-- `gl2ZSubgroup.op` is countable. -/
instance instCountableGL2ZSubgroupOp : Countable gl2ZSubgroup.op :=
  (Subgroup.equivOp gl2ZSubgroup).countable_iff.mp inferInstance

/-- Right multiplication by `gl2ZSubgroup.op` on `GL (Fin 2) ℝ` is continuous in each element. -/
instance instContinuousConstSMulGL2ZOp :
    ContinuousConstSMul gl2ZSubgroup.op (GL (Fin 2) ℝ) where
  continuous_const_smul _ := continuous_id.mul continuous_const

/-- Inclusion of `gl2ZSubgroup` into `GL (Fin 2) ℝ` is a proper map (`cofinite → cocompact`),
reflecting discreteness and closedness of $\mathrm{GL}_2(\mathbb{Z})$ in
$\mathrm{GL}_2(\mathbb{R})$. -/
theorem tendsto_gl2ZSubgroup_cofinite_cocompact :
    Tendsto gl2ZSubgroup.subtype cofinite (cocompact (GL (Fin 2) ℝ)) := by
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  rw [Filter.eventually_cofinite]
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  let normSum : GL (Fin 2) ℝ → ℝ := fun g ↦
    ∑ i : Fin 2, ∑ j : Fin 2, |(g : Matrix (Fin 2) (Fin 2) ℝ) i j|
  have hcont_val : Continuous (Units.val : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
    Units.continuous_val
  have hcont_entry : ∀ i j : Fin 2,
      Continuous (fun g : GL (Fin 2) ℝ ↦ |(g : Matrix (Fin 2) (Fin 2) ℝ) i j|) :=
    fun i j ↦ continuous_abs.comp ((continuous_apply j).comp ((continuous_apply i).comp hcont_val))
  have hcont : Continuous normSum := by
    have hfn : normSum = fun g : GL (Fin 2) ℝ ↦
        |(g : Matrix (Fin 2) (Fin 2) ℝ) 0 0| + |(g : Matrix (Fin 2) (Fin 2) ℝ) 0 1| +
        (|(g : Matrix (Fin 2) (Fin 2) ℝ) 1 0| + |(g : Matrix (Fin 2) (Fin 2) ℝ) 1 1|) := by
      funext g; simp [normSum, Fin.sum_univ_two, add_assoc]
    rw [hfn]
    exact ((hcont_entry 0 0).add (hcont_entry 0 1)).add
      ((hcont_entry 1 0).add (hcont_entry 1 1))
  obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
  set N : ℕ := Nat.ceil (max (normSum x₀) 0)
  let box : Set (Fin 2 × Fin 2 → ℤ) :=
    Set.pi Set.univ fun _ ↦ Set.Icc (-(N : ℤ)) (N : ℤ)
  have hbox : box.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  let toEntries : gl2ZSubgroup → (Fin 2 × Fin 2 → ℤ) := fun γ p ↦
    (gl2ZToSubgroup.symm γ : Matrix (Fin 2) (Fin 2) ℤ) p.1 p.2
  have hinj : Function.Injective toEntries := by
    intro γ₁ γ₂ h
    apply gl2ZToSubgroup.symm.injective
    apply Units.ext
    ext i j
    exact congr_fun h (i, j)
  refine (hbox.preimage hinj.injOn).subset fun γ hγ ↦ ?_
  have hγK : (γ : GL (Fin 2) ℝ) ∈ K := by simpa using hγ
  intro p _
  have hle_sum : |((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) p.1 p.2| ≤ normSum γ := by
    have h1 : |((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) p.1 p.2| ≤
        ∑ j : Fin 2, |((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) p.1 j| :=
      Finset.single_le_sum (f := fun j ↦ |((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) p.1 j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p.2)
    exact h1.trans (Finset.single_le_sum
      (f := fun i ↦ ∑ j : Fin 2, |((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p.1))
  have hle_N : |((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) p.1 p.2| ≤ (N : ℝ) :=
    (hle_sum.trans (hx₀ hγK)).trans ((le_max_left _ _).trans (Nat.le_ceil _))
  have hentry :
      ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) p.1 p.2 = (toEntries γ p : ℝ) := by
    have hsymm := gl2ZToSubgroup.right_inv γ
    conv_lhs => rw [← hsymm]
    rfl
  rw [hentry, ← Int.cast_abs] at hle_N
  have habs : |toEntries γ p| ≤ (N : ℤ) := by exact_mod_cast hle_N
  exact abs_le.mp habs

/-- Right multiplication by `gl2ZSubgroup.op` on `GL (Fin 2) ℝ` is properly discontinuous. -/
instance instProperlyDiscontinuousSMulGL2ZOp :
    ProperlyDiscontinuousSMul gl2ZSubgroup.op (GL (Fin 2) ℝ) :=
  Subgroup.properlyDiscontinuousSMul_opposite_of_tendsto_cofinite gl2ZSubgroup
    tendsto_gl2ZSubgroup_cofinite_cocompact

/-! ### 3. Measurable fundamental domain and quotient Haar measure -/

private lemma freeLocus_gl2ZSubgroupOp_compl_eq_empty :
    (TauCeti.freeLocus gl2ZSubgroup.op (GL (Fin 2) ℝ) : Set (GL (Fin 2) ℝ))ᶜ = ∅ := by
  rw [Set.compl_empty_iff]
  ext g
  simp only [Set.mem_univ, iff_true, SetLike.mem_coe, TauCeti.mem_freeLocus,
    Subgroup.eq_bot_iff_forall]
  intro γ hγ
  change g * γ.1.unop = g at hγ
  have h1 : γ.1.unop = 1 := by simpa using congrArg (g⁻¹ * ·) hγ
  exact Subtype.ext (MulOpposite.unop_injective h1)

open scoped Pointwise in
private theorem exists_gl2ZFundDomain_aux :
    ∃ s : Set (GL (Fin 2) ℝ),
      MeasurableSet s ∧
      (Pairwise fun g h : gl2ZSubgroup.op ↦ Disjoint (g • s) (h • s)) ∧
      IsFundamentalDomain gl2ZSubgroup.op s gl2Haar := by
  refine Measure.exists_isFundamentalDomain_of_properlyDiscontinuousSMul gl2Haar ?_
  rw [freeLocus_gl2ZSubgroupOp_compl_eq_empty, measure_empty]

/-- Canonical measurable fundamental domain for the right action of `gl2ZSubgroup` on
`GL (Fin 2) ℝ` with respect to `gl2Haar`. -/
def gl2ZFundDomain : Set (GL (Fin 2) ℝ) :=
  exists_gl2ZFundDomain_aux.choose

/-- `gl2ZFundDomain` is a Borel measurable subset of `GL (Fin 2) ℝ`. -/
theorem measurableSet_gl2ZFundDomain : MeasurableSet gl2ZFundDomain :=
  exists_gl2ZFundDomain_aux.choose_spec.1

open scoped Pointwise in
/-- Distinct right `gl2ZSubgroup`-translates of `gl2ZFundDomain` are strictly disjoint. -/
theorem pairwise_disjoint_gl2ZFundDomain :
    Pairwise fun g h : gl2ZSubgroup.op ↦ Disjoint (g • gl2ZFundDomain) (h • gl2ZFundDomain) :=
  exists_gl2ZFundDomain_aux.choose_spec.2.1

/-- `gl2ZFundDomain` is a fundamental domain for `gl2ZSubgroup.op` on `GL (Fin 2) ℝ` under
`gl2Haar`. -/
theorem isFundamentalDomain_gl2ZFundDomain :
    IsFundamentalDomain gl2ZSubgroup.op gl2ZFundDomain gl2Haar :=
  exists_gl2ZFundDomain_aux.choose_spec.2.2

/-- Canonical quotient Haar measure on $\mathrm{GL}_2(\mathbb{R}) / \mathrm{GL}_2(\mathbb{Z})$
(`GL (Fin 2) ℝ ⧸ gl2ZSubgroup`), independent of the choice of measurable fundamental domain. -/
def gl2QuotientHaar : Measure (GL (Fin 2) ℝ ⧸ gl2ZSubgroup) :=
  QuotientGroup.quotientMeasure gl2ZSubgroup gl2Haar gl2ZFundDomain

/-- Defining equation for `gl2QuotientHaar`. -/
theorem gl2QuotientHaar_def :
    gl2QuotientHaar = QuotientGroup.quotientMeasure gl2ZSubgroup gl2Haar gl2ZFundDomain := by
  rfl

/-- `gl2QuotientHaar` coincides with `QuotientGroup.quotientMeasure` for any fundamental domain `𝓕`
of `gl2ZSubgroup.op`. -/
theorem gl2QuotientHaar_eq_of_isFundamentalDomain {𝓕 : Set (GL (Fin 2) ℝ)}
    (h𝓕 : IsFundamentalDomain gl2ZSubgroup.op 𝓕 gl2Haar) :
    gl2QuotientHaar = QuotientGroup.quotientMeasure gl2ZSubgroup gl2Haar 𝓕 :=
  QuotientGroup.quotientMeasure_eq isFundamentalDomain_gl2ZFundDomain h𝓕

/-- `GL (Fin 2) ℝ` acts by left-invariant measure-preserving transformations on
`(GL (Fin 2) ℝ ⧸ gl2ZSubgroup, gl2QuotientHaar)`. -/
instance instSMulInvariantMeasureGL2QuotientHaar :
    SMulInvariantMeasure (GL (Fin 2) ℝ) (GL (Fin 2) ℝ ⧸ gl2ZSubgroup) gl2QuotientHaar :=
  QuotientGroup.smulInvariantMeasure_quotientMeasure isFundamentalDomain_gl2ZFundDomain

/-! ### 4. Quotient absolute determinant and measure-preserving Gram involution `gramInvQuot` -/

/-- Absolute determinant $|\det g| > 0$ descended to `GL (Fin 2) ℝ ⧸ gl2ZSubgroup`. -/
def quotientAbsDet : GL (Fin 2) ℝ ⧸ gl2ZSubgroup → ℝ :=
  Quotient.lift (fun g : GL (Fin 2) ℝ ↦ |(g : Matrix (Fin 2) (Fin 2) ℝ).det|) fun g₁ g₂ h ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ gl2ZSubgroup := QuotientGroup.leftRel_apply.mp h
    let γ : gl2ZSubgroup := ⟨g₁⁻¹ * g₂, hmem⟩
    have hg₂ : g₂ = g₁ * (γ : GL (Fin 2) ℝ) := by simp [γ]
    rw [hg₂, Units.val_mul, Matrix.det_mul, abs_mul, gl2ZSubgroup_det_abs, mul_one]

@[simp]
theorem quotientAbsDet_mk (g : GL (Fin 2) ℝ) :
    quotientAbsDet (g : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) = |(g : Matrix (Fin 2) (Fin 2) ℝ).det| := by
  rfl

/-- Every coset in `GL (Fin 2) ℝ ⧸ gl2ZSubgroup` has strictly positive `quotientAbsDet`. -/
theorem quotientAbsDet_pos (x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) : 0 < quotientAbsDet x := by
  induction x using QuotientGroup.induction_on with
  | H g => exact abs_pos.mpr (Matrix.GeneralLinearGroup.det_ne_zero g)

/-- `quotientAbsDet` is Borel measurable on `GL (Fin 2) ℝ ⧸ gl2ZSubgroup`. -/
@[fun_prop]
theorem measurable_quotientAbsDet : Measurable quotientAbsDet :=
  QuotientGroup.measurable_from_quotient.mpr <|
    continuous_abs.measurable.comp ((Continuous.matrix_det Units.continuous_val).measurable)

/-- `gramInvGL` ($g \mapsto (g^\top)^{-1}$) is a multiplicative group automorphism of
`GL (Fin 2) ℝ`. -/
def gramInvMulEquiv : GL (Fin 2) ℝ ≃* GL (Fin 2) ℝ where
  toEquiv := gramInvGL.toEquiv
  map_mul' x y := by
    apply Units.ext
    simp [gramInvGL_coe, mul_inv_rev, Matrix.transpose_mul]

@[simp]
theorem gramInvMulEquiv_apply (g : GL (Fin 2) ℝ) : gramInvMulEquiv g = gramInvGL g := by
  rfl

/-- `gramInvGL` preserves group multiplication on `GL (Fin 2) ℝ`. -/
theorem gramInvGL_mul (x y : GL (Fin 2) ℝ) :
    gramInvGL (x * y) = gramInvGL x * gramInvGL y :=
  gramInvMulEquiv.map_mul x y

/-- `gramInvGL` commutes with group inversion on `GL (Fin 2) ℝ`. -/
theorem gramInvGL_inv (x : GL (Fin 2) ℝ) :
    gramInvGL x⁻¹ = (gramInvGL x)⁻¹ :=
  map_inv gramInvMulEquiv x

/-- `gramInvGL` preserves the arithmetic subgroup `gl2ZSubgroup`. -/
theorem gramInvGL_mem_gl2ZSubgroup {g : GL (Fin 2) ℝ} (hg : g ∈ gl2ZSubgroup) :
    gramInvGL g ∈ gl2ZSubgroup := by
  rcases hg with ⟨γ, rfl⟩
  let γT : GL (Fin 2) ℤ :=
    ⟨(γ⁻¹ : GL (Fin 2) ℤ).valᵀ, (γ : Matrix (Fin 2) (Fin 2) ℤ)ᵀ,
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  refine ⟨γT, ?_⟩
  apply Units.ext
  have hinv :
      (((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)⁻¹ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) =
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ⁻¹ : GL (Fin 2) ℝ) := by
    rw [map_inv]
  rw [gramInvGL_coe, hinv]
  ext i j
  rfl

private def gramInvQuotAux : GL (Fin 2) ℝ ⧸ gl2ZSubgroup → GL (Fin 2) ℝ ⧸ gl2ZSubgroup :=
  Quotient.lift (fun g : GL (Fin 2) ℝ ↦ (gramInvGL g : GL (Fin 2) ℝ ⧸ gl2ZSubgroup))
    fun g₁ g₂ h ↦ by
      rw [QuotientGroup.eq, ← gramInvGL_inv, ← gramInvGL_mul]
      exact gramInvGL_mem_gl2ZSubgroup (QuotientGroup.leftRel_apply.mp h)

/-- The Gram involution $g \mapsto (g^\top)^{-1}$ descended to an involutive equivalence of the
quotient `GL (Fin 2) ℝ ⧸ gl2ZSubgroup` (Section 5, eq. `(5.8)`). -/
def gramInvQuot : (GL (Fin 2) ℝ ⧸ gl2ZSubgroup) ≃ (GL (Fin 2) ℝ ⧸ gl2ZSubgroup) where
  toFun := gramInvQuotAux
  invFun := gramInvQuotAux
  left_inv x := by
    induction x using QuotientGroup.induction_on with
    | H g =>
      change (gramInvGL (gramInvGL g) : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) = g
      rw [gramInvGL_involution]
  right_inv x := by
    induction x using QuotientGroup.induction_on with
    | H g =>
      change (gramInvGL (gramInvGL g) : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) = g
      rw [gramInvGL_involution]

@[simp]
theorem gramInvQuot_mk (g : GL (Fin 2) ℝ) :
    gramInvQuot (g : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) =
      (gramInvGL g : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) := by
  rfl

@[simp]
theorem gramInvQuot_symm : gramInvQuot.symm = gramInvQuot := by
  rfl

@[simp]
theorem gramInvQuot_involution (x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) :
    gramInvQuot (gramInvQuot x) = x :=
  gramInvQuot.left_inv x

@[simp]
theorem quotientAbsDet_gramInvQuot (x : GL (Fin 2) ℝ ⧸ gl2ZSubgroup) :
    quotientAbsDet (gramInvQuot x) = (quotientAbsDet x)⁻¹ := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [gramInvQuot_mk, quotientAbsDet_mk, quotientAbsDet_mk, gramInvGL_det, abs_inv]

/-- `gramInvQuot` is measurable with respect to the quotient $\sigma$-algebra. -/
@[fun_prop]
theorem measurable_gramInvQuot : Measurable gramInvQuot := by
  refine QuotientGroup.measurable_from_quotient.mpr ?_
  have hcomp : (gramInvQuot ∘ (@QuotientGroup.mk (GL (Fin 2) ℝ) _ gl2ZSubgroup)) =
      (@QuotientGroup.mk (GL (Fin 2) ℝ) _ gl2ZSubgroup) ∘ gramInvGL := by
    funext g; rfl
  rw [hcomp]
  exact QuotientGroup.measurable_coe.comp gramInvGL.continuous.measurable

private def gramInvSubgroupOpEquiv : gl2ZSubgroup.op ≃ gl2ZSubgroup.op where
  toFun γ := Subgroup.equivOp gl2ZSubgroup
    ⟨gramInvGL ((Subgroup.equivOp gl2ZSubgroup).symm γ).1,
      gramInvGL_mem_gl2ZSubgroup ((Subgroup.equivOp gl2ZSubgroup).symm γ).2⟩
  invFun γ := Subgroup.equivOp gl2ZSubgroup
    ⟨gramInvGL ((Subgroup.equivOp gl2ZSubgroup).symm γ).1,
      gramInvGL_mem_gl2ZSubgroup ((Subgroup.equivOp gl2ZSubgroup).symm γ).2⟩
  left_inv γ := by
    apply (Subgroup.equivOp gl2ZSubgroup).symm.injective
    ext
    simp [gramInvGL_involution]
  right_inv γ := by
    apply (Subgroup.equivOp gl2ZSubgroup).symm.injective
    ext
    simp [gramInvGL_involution]

private lemma smul_gramInvGL_eq (γ : gl2ZSubgroup.op) (x : GL (Fin 2) ℝ) :
    gramInvGL (γ • x) = gramInvSubgroupOpEquiv γ • gramInvGL x := by
  change gramInvGL (x * γ.1.unop) =
    gramInvGL x * ((gramInvSubgroupOpEquiv γ).1.unop : GL (Fin 2) ℝ)
  rw [gramInvGL_mul]
  rfl

open scoped Pointwise in
private lemma smul_gl2ZOp_image_gramInvGL (γ : gl2ZSubgroup.op) (s : Set (GL (Fin 2) ℝ)) :
    γ • (gramInvGL '' s) = gramInvGL '' (gramInvSubgroupOpEquiv γ • s) := by
  have hinv : gramInvSubgroupOpEquiv (gramInvSubgroupOpEquiv γ) = γ :=
    gramInvSubgroupOpEquiv.left_inv γ
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨gramInvSubgroupOpEquiv γ • x, ⟨x, hx, rfl⟩, ?_⟩
    change gramInvGL (gramInvSubgroupOpEquiv γ • x) = γ • gramInvGL x
    rw [smul_gramInvGL_eq, hinv]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨gramInvGL x, ⟨x, hx, rfl⟩, ?_⟩
    change γ • gramInvGL x = gramInvGL (gramInvSubgroupOpEquiv γ • x)
    rw [smul_gramInvGL_eq, hinv]

open scoped Pointwise in
private lemma isFundamentalDomain_image_gramInvGL :
    IsFundamentalDomain gl2ZSubgroup.op (gramInvGL '' gl2ZFundDomain) gl2Haar := by
  refine ⟨(gramInvGL.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr
    measurableSet_gl2ZFundDomain).nullMeasurableSet, ?_, ?_⟩
  · have hae :=
      measurePreserving_gramInvGL_gl2Haar.quasiMeasurePreserving.ae
        isFundamentalDomain_gl2ZFundDomain.ae_covers
    filter_upwards [hae] with y ⟨δ, hδ⟩
    refine ⟨gramInvSubgroupOpEquiv δ, δ • gramInvGL y, hδ, ?_⟩
    rw [smul_gramInvGL_eq, gramInvGL_involution]
  · intro γ₁ γ₂ hne
    dsimp only [Function.onFun]
    rw [smul_gl2ZOp_image_gramInvGL, smul_gl2ZOp_image_gramInvGL]
    exact (Set.disjoint_image_of_injective gramInvGL.injective
      (pairwise_disjoint_gl2ZFundDomain (gramInvSubgroupOpEquiv.injective.ne hne))).aedisjoint

/-- The quotient Gram involution `gramInvQuot` preserves `gl2QuotientHaar` (Section 5, eq. `(5.8)`).
-/
theorem measurePreserving_gramInvQuot :
    MeasurePreserving gramInvQuot gl2QuotientHaar gl2QuotientHaar where
  measurable := measurable_gramInvQuot
  map_eq := by
    have hdef :
        gl2QuotientHaar =
          Measure.map (@QuotientGroup.mk (GL (Fin 2) ℝ) _ gl2ZSubgroup)
            (gl2Haar.restrict gl2ZFundDomain) := by
      rw [gl2QuotientHaar_def, QuotientGroup.quotientMeasure_def]
    have hcomp : (gramInvQuot ∘ (@QuotientGroup.mk (GL (Fin 2) ℝ) _ gl2ZSubgroup)) =
        (@QuotientGroup.mk (GL (Fin 2) ℝ) _ gl2ZSubgroup) ∘ gramInvGL := by
      funext g; rfl
    have hmap_restr :
        Measure.map gramInvGL (gl2Haar.restrict gl2ZFundDomain) =
          gl2Haar.restrict (gramInvGL '' gl2ZFundDomain) := by
      ext A hA
      rw [Measure.map_apply gramInvGL.continuous.measurable hA,
        Measure.restrict_apply (gramInvGL.continuous.measurable hA),
        Measure.restrict_apply hA]
      have hset : gramInvGL ⁻¹' A ∩ gl2ZFundDomain =
          gramInvGL ⁻¹' (A ∩ gramInvGL '' gl2ZFundDomain) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
        exact ⟨fun ⟨hxA, hxF⟩ ↦ ⟨hxA, x, hxF, rfl⟩,
          fun ⟨hxA, y, hyF, hyx⟩ ↦ ⟨hxA, gramInvGL.injective hyx ▸ hyF⟩⟩
      rw [hset, measurePreserving_gramInvGL_gl2Haar.measure_preimage
        (hA.inter (gramInvGL.isOpenEmbedding.measurableEmbedding.measurableSet_image.mpr
          measurableSet_gl2ZFundDomain)).nullMeasurableSet]
    calc
      Measure.map gramInvQuot gl2QuotientHaar
        = Measure.map (gramInvQuot ∘ (@QuotientGroup.mk (GL (Fin 2) ℝ) _ gl2ZSubgroup))
            (gl2Haar.restrict gl2ZFundDomain) := by
          rw [hdef, Measure.map_map measurable_gramInvQuot QuotientGroup.measurable_coe]
      _ = Measure.map (@QuotientGroup.mk (GL (Fin 2) ℝ) _ gl2ZSubgroup)
            (Measure.map gramInvGL (gl2Haar.restrict gl2ZFundDomain)) := by
          rw [hcomp, Measure.map_map QuotientGroup.measurable_coe gramInvGL.continuous.measurable]
      _ = QuotientGroup.quotientMeasure gl2ZSubgroup gl2Haar (gramInvGL '' gl2ZFundDomain) := by
          rw [hmap_restr, ← QuotientGroup.quotientMeasure_def]
      _ = gl2QuotientHaar :=
          (gl2QuotientHaar_eq_of_isFundamentalDomain isFundamentalDomain_image_gramInvGL).symm

/-! ### 5. Reduced matrix theta series $\Theta^{**}$ (`\label{Theta23}`, eq. `(4.37)`) -/

/-- The $\mathrm{GL}_2(\mathbb{Z})$-reduced matrix theta constant $\Theta^{**}(0 \mid \imath A) =
\sum_{\alpha \in \mathrm{GL}_2(\mathbb{Z}) \backslash \mathrm{Mat}_2^*(\mathbb{Z})}
\exp(-\pi\,\mathrm{Tr}(A \alpha \alpha^\top))$ summed over the canonical upper-triangular
representatives `Mat2StarRepIndex` (eq. `(4.37)`, `\label{Theta23}`). -/
def gl2ThetaDoubleStar (A : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ∑' t : Mat2StarRepIndex,
    Complex.exp (-(Real.pi : ℂ) *
      ((A * ((mat2StarRepMat t).map Int.cast) * ((mat2StarRepMat t).map Int.cast)ᵀ).trace : ℝ))

/-- Defining equation for `gl2ThetaDoubleStar`. -/
theorem gl2ThetaDoubleStar_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2ThetaDoubleStar A =
      ∑' t : Mat2StarRepIndex,
        Complex.exp (-(Real.pi : ℂ) *
          ((A * ((mat2StarRepMat t).map Int.cast) *
            ((mat2StarRepMat t).map Int.cast)ᵀ).trace : ℝ)) := by
  rfl

/-- Complex-parametrized reduced matrix theta constant $\Theta^{**}(0 \mid T) =
\sum_{\alpha \in \mathrm{GL}_2(\mathbb{Z}) \backslash \mathrm{Mat}_2^*(\mathbb{Z})}
\exp(\imath \pi\,\mathrm{Tr}(T \alpha \alpha^\top))$ (`\label{Theta23}`, eq. `(4.37)`). -/
def gl2ThetaDoubleStarC (T : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑' t : Mat2StarRepIndex,
    Complex.exp (Complex.I * Real.pi *
      (T * ((mat2StarRepMat t).map Int.cast) * ((mat2StarRepMat t).map Int.cast)ᵀ).trace)

/-- Defining equation for `gl2ThetaDoubleStarC`. -/
theorem gl2ThetaDoubleStarC_def (T : Matrix (Fin 2) (Fin 2) ℂ) :
    gl2ThetaDoubleStarC T =
      ∑' t : Mat2StarRepIndex,
        Complex.exp (Complex.I * Real.pi *
          (T * ((mat2StarRepMat t).map Int.cast) *
            ((mat2StarRepMat t).map Int.cast)ᵀ).trace) := by
  rfl

@[simp]
theorem gl2ThetaDoubleStarC_I_smul (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gl2ThetaDoubleStarC (Complex.I • A.map Complex.ofReal) = gl2ThetaDoubleStar A := by
  rw [gl2ThetaDoubleStarC_def, gl2ThetaDoubleStar_def]
  refine tsum_congr fun t ↦ ?_
  set M := mat2StarRepMat t
  have hcast : (M.map (Int.cast : ℤ → ℂ)) = (M.map (Int.cast : ℤ → ℝ)).map Complex.ofReal := by
    ext i j; simp
  have hmul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal := fun X Y ↦ by
    ext i j; simp [Matrix.mul_apply]
  have htr : ∀ X : Matrix (Fin 2) (Fin 2) ℝ, (X.map Complex.ofReal).trace = (X.trace : ℂ) :=
    fun X ↦ by simp [Matrix.trace, Matrix.diag]
  rw [hcast, ← Matrix.transpose_map, Matrix.smul_mul, Matrix.smul_mul, hmul, hmul,
    Matrix.trace_smul, htr, smul_eq_mul]
  congr 1
  rw [show Complex.I * ↑Real.pi * (Complex.I *
        ↑(A * M.map (Int.cast : ℤ → ℝ) * (M.map (Int.cast : ℤ → ℝ))ᵀ).trace) =
      Complex.I ^ 2 * ↑Real.pi *
        ↑(A * M.map (Int.cast : ℤ → ℝ) * (M.map (Int.cast : ℤ → ℝ))ᵀ).trace by ring,
    Complex.I_sq]
  ring

/-- Absolute convergence of `gl2ThetaDoubleStar A` for positive-definite `A`. -/
theorem summable_gl2ThetaDoubleStar_term {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    Summable fun t : Mat2StarRepIndex ↦
      Complex.exp (-(Real.pi : ℂ) *
        ((A * ((mat2StarRepMat t).map Int.cast) *
          ((mat2StarRepMat t).map Int.cast)ᵀ).trace : ℝ)) := by
  have hsum := summable_gl2ThetaHat_term hA (Matrix.PosDef.one (n := Fin 2) (R := ℝ))
  have hinj : Function.Injective mat2StarRepMat := fun t₁ t₂ h ↦
    (Prod.ext_iff.mp (mat2StarEquivGL2ZProd.injective (a₁ := (1, t₁)) (a₂ := (1, t₂))
      (Subtype.ext (by simp [mat2StarEquivGL2ZProd_coe, h])))).2
  refine (hsum.comp_injective hinj).congr fun t ↦ ?_
  simp [Function.comp_apply]

/-- Unfolding identity relating `gl2ThetaStar (g^\top g)` to the `gl2ZSubgroup`-sum of
`gl2ThetaDoubleStar ((g \gamma)^\top (g \gamma))` for `g : GL (Fin 2) ℝ` (`\label{Theta2}` vs
`\label{Theta23}`). -/
theorem tsum_gl2ZSubgroup_gl2ThetaDoubleStar_gram (g : GL (Fin 2) ℝ) :
    (∑' γ : gl2ZSubgroup,
      gl2ThetaDoubleStar (((g * γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        ((g * γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))) =
      gl2ThetaStar ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)) := by
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (g : Matrix (Fin 2) (Fin 2) ℝ)
  have hA : A.PosDef := by
    simpa only [A, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (g : Matrix (Fin 2) (Fin 2) ℝ)
        (Matrix.mulVec_injective_of_isUnit g.isUnit)
  have hsum_all :
      Summable fun α : { α : Matrix (Fin 2) (Fin 2) ℤ // α.det ≠ 0 } ↦
        Complex.exp (-(Real.pi : ℂ) * ((A * (α.1.map Int.cast) * (α.1.map Int.cast)ᵀ).trace : ℝ)) :=
    ((summable_gl2ThetaHat_term hA (Matrix.PosDef.one (n := Fin 2) (R := ℝ))).comp_injective
      Subtype.val_injective).congr fun α ↦ by
      simp only [Function.comp_apply, Matrix.mul_one]
  rw [gl2ThetaStar_def, ← mat2StarEquivGL2ZProd.tsum_eq]
  have hsum_prod :
      Summable (fun p : GL (Fin 2) ℤ × Mat2StarRepIndex ↦
        Complex.exp (-(Real.pi : ℂ) *
          ((A * ((mat2StarEquivGL2ZProd p).1.map Int.cast) *
            ((mat2StarEquivGL2ZProd p).1.map Int.cast)ᵀ).trace : ℝ))) :=
    mat2StarEquivGL2ZProd.summable_iff.mpr hsum_all
  rw [hsum_prod.tsum_prod, ← gl2ZToSubgroup.toEquiv.tsum_eq]
  refine tsum_congr fun γ₀ ↦ ?_
  rw [gl2ThetaDoubleStar_def]
  refine tsum_congr fun t ↦ ?_
  congr 1
  congr 1
  congr 1
  set Γ : Matrix (Fin 2) (Fin 2) ℝ := (γ₀ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)
  set M : Matrix (Fin 2) (Fin 2) ℝ := (mat2StarRepMat t).map (Int.cast : ℤ → ℝ)
  have hgγ :
      (((g * (gl2ZToSubgroup.toEquiv γ₀ : GL (Fin 2) ℝ) : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        ((g * (gl2ZToSubgroup.toEquiv γ₀ : GL (Fin 2) ℝ) : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ)) =
        Γᵀ * A * Γ := by
    have hcoe : ((gl2ZToSubgroup.toEquiv γ₀ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Γ := rfl
    rw [Units.val_mul, hcoe, Matrix.transpose_mul]
    simp only [A, Matrix.mul_assoc]
  have hcast :
      ((mat2StarEquivGL2ZProd (γ₀, t)).1.map (Int.cast : ℤ → ℝ)) = Γ * M := by
    simpa only [mat2StarEquivGL2ZProd_coe, RingHom.mapMatrix_apply, Int.coe_castRingHom] using
      (Int.castRingHom ℝ).mapMatrix.map_mul (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) (mat2StarRepMat t)
  rw [hgγ, hcast, Matrix.transpose_mul]
  calc
    (Γᵀ * A * Γ * M * Mᵀ).trace
      = (Γᵀ * (A * Γ * M * Mᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = ((A * Γ * M * Mᵀ) * Γᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (A * (Γ * M) * (Mᵀ * Γᵀ)).trace := by simp only [Matrix.mul_assoc]

end HeckeBaxter
end Papers.arxiv_2507_09979
