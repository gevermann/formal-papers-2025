module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung The Tran, "Raimi's theorem for
   manifolds with circle symmetry", arXiv:2512.08676, https://arxiv.org/abs/2512.08676.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.SpecialOrthogonal

/-!
# Ambient Circle Rotation Action

This module constructs the canonical circle rotation action of $C = \mathbb{R}/\mathbb{Z}$
(`AddCircle (1 : ℝ)`) in the $(x_1, x_2)$-plane of `EuclideanSpace ℝ (Fin n)` ($n \ge 2$) via the
planar $SO(2)$ homomorphism `circleSO2`, its block-diagonal lift `planeRotationSO`, and the
induced linear isometric action `planeRotation`.

## Main declarations

- `Papers.arxiv_2512_08676.circleSO2`, `Papers.arxiv_2512_08676.circleSO2_def`,
  `Papers.arxiv_2512_08676.circleSO2_coe`, `Papers.arxiv_2512_08676.circleSO2_zero`,
  `Papers.arxiv_2512_08676.circleSO2_add`, `Papers.arxiv_2512_08676.circleSO2_neg`,
  `Papers.arxiv_2512_08676.circleSO2_continuous`,
  `Papers.arxiv_2512_08676.circleSO2_measurable`,
  `Papers.arxiv_2512_08676.circleSO2_injective`,
  `Papers.arxiv_2512_08676.circleSO2_surjective`: continuous group homomorphism (`AddChar`) from
  `AddCircle (1 : ℝ)` onto `Matrix.specialOrthogonalGroup (Fin 2) ℝ` sending `(t : ℝ)` modulo `1`
  to `so2Rotation (2 * Real.pi * t)`.
- `Papers.arxiv_2512_08676.planeRotationSO`, `Papers.arxiv_2512_08676.planeRotationSO_def`,
  `Papers.arxiv_2512_08676.planeRotationSO_apply`,
  `Papers.arxiv_2512_08676.planeRotationSO_coe`,
  `Papers.arxiv_2512_08676.planeRotationSO_continuous`,
  `Papers.arxiv_2512_08676.planeRotationSO_measurable`,
  `Papers.arxiv_2512_08676.planeRotationSO_injective`: block-diagonal lift of `circleSO2` into
  `Matrix.specialOrthogonalGroup (Fin n) ℝ` for `2 ≤ n` via
  `Matrix.SpecialOrthogonalGroup.stabilizerEmb`.
- `Papers.arxiv_2512_08676.planeRotation`, `Papers.arxiv_2512_08676.planeRotation_def`,
  `Papers.arxiv_2512_08676.planeRotation_zero`, `Papers.arxiv_2512_08676.planeRotation_add`,
  `Papers.arxiv_2512_08676.planeRotation_planeRotation`,
  `Papers.arxiv_2512_08676.planeRotation_neg`, `Papers.arxiv_2512_08676.planeRotation_symm`,
  `Papers.arxiv_2512_08676.planeRotation_apply_of_two_le`,
  `Papers.arxiv_2512_08676.planeRotation_apply_coe`,
  `Papers.arxiv_2512_08676.planeRotation_apply_coe_zero`,
  `Papers.arxiv_2512_08676.planeRotation_apply_coe_one`,
  `Papers.arxiv_2512_08676.isometry_planeRotation`,
  `Papers.arxiv_2512_08676.continuous_planeRotation`,
  `Papers.arxiv_2512_08676.continuous_planeRotation_right`,
  `Papers.arxiv_2512_08676.continuous_planeRotation_left`,
  `Papers.arxiv_2512_08676.measurable_planeRotation`,
  `Papers.arxiv_2512_08676.measurable_planeRotation_right`,
  `Papers.arxiv_2512_08676.measurable_planeRotation_left`,
  `Papers.arxiv_2512_08676.norm_planeRotation`,
  `Papers.arxiv_2512_08676.euclideanHausdorffMeasure_image_planeRotation`,
  `Papers.arxiv_2512_08676.measurePreserving_planeRotation_euclideanHausdorffMeasure`,
  `Papers.arxiv_2512_08676.euclideanHausdorffMeasure_preimage_planeRotation`: ambient linear
  isometric rotation $R_\theta$ on `EuclideanSpace ℝ (Fin n)`, its explicit coordinate formula,
  joint continuity and Borel measurability on `AddCircle (1 : ℝ) × EuclideanSpace ℝ (Fin n)`, and
  invariance of Euclidean norms and `euclideanHausdorffMeasure`.

## Source correspondence

- `\label{definition-rotation}` (`Raimi_s_theorem__1_.tex`,
  Section 1): ambient planar rotation $R_\theta(x_1, x_2, x'', x_n)$ on $\mathbb{R}^n$ for
  $\theta \in C = \mathbb{R}/\mathbb{Z}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08676

open MeasureTheory Set
open scoped ENNReal Matrix

/-! ### 1. Circle Homomorphism `AddCircle (1 : ℝ) → SO(2)` -/

section CircleSO2

private def realSO2AddHom : ℝ →+ Additive (Matrix.specialOrthogonalGroup (Fin 2) ℝ) where
  toFun t := Additive.ofMul (Matrix.SpecialOrthogonalGroup.so2Rotation (2 * Real.pi * t))
  map_zero' := by
    rw [mul_zero, Matrix.SpecialOrthogonalGroup.so2Rotation_zero]
    rfl
  map_add' t₁ t₂ := by
    change Additive.ofMul
        (Matrix.SpecialOrthogonalGroup.so2Rotation (2 * Real.pi * (t₁ + t₂))) =
      Additive.ofMul (Matrix.SpecialOrthogonalGroup.so2Rotation (2 * Real.pi * t₁) *
        Matrix.SpecialOrthogonalGroup.so2Rotation (2 * Real.pi * t₂))
    rw [mul_add, Matrix.SpecialOrthogonalGroup.so2Rotation_add]

private lemma realSO2AddHom_zmultiples_one :
    ∀ t ∈ AddSubgroup.zmultiples (1 : ℝ), realSO2AddHom t = 0 := by
  intro t ht
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
  change Additive.ofMul
      (Matrix.SpecialOrthogonalGroup.so2Rotation (2 * Real.pi * (k • (1 : ℝ)))) =
    Additive.ofMul 1
  rw [zsmul_one, show 2 * Real.pi * (k : ℝ) = 0 + k * (2 * Real.pi) by ring,
    Matrix.SpecialOrthogonalGroup.so2Rotation_periodic.int_mul k 0,
    Matrix.SpecialOrthogonalGroup.so2Rotation_zero]

/-- Canonical additive character from `AddCircle (1 : ℝ)` (`ℝ ⧸ ℤ`) to $SO(2)$, sending the
coset of `t : ℝ` to the planar rotation matrix by angle `2 * Real.pi * t`. -/
def circleSO2 : AddChar (AddCircle (1 : ℝ)) (Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
  AddChar.toAddMonoidHomEquiv.symm <|
    QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ)) realSO2AddHom
      realSO2AddHom_zmultiples_one

/-- Definitional characterization of `circleSO2`. -/
theorem circleSO2_def :
    circleSO2 =
      AddChar.toAddMonoidHomEquiv.symm
        (QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ))
          { toFun := fun t ↦
              Additive.ofMul (Matrix.SpecialOrthogonalGroup.so2Rotation (2 * Real.pi * t))
            map_zero' := congrArg Additive.ofMul
              ((congrArg Matrix.SpecialOrthogonalGroup.so2Rotation (mul_zero _)).trans
                Matrix.SpecialOrthogonalGroup.so2Rotation_zero)
            map_add' := fun t₁ t₂ ↦ congrArg Additive.ofMul
              ((congrArg Matrix.SpecialOrthogonalGroup.so2Rotation
                  (mul_add _ t₁ t₂)).trans
                (Matrix.SpecialOrthogonalGroup.so2Rotation_add _ _)) }
          fun t ht ↦ by
            obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
            change Additive.ofMul
                (Matrix.SpecialOrthogonalGroup.so2Rotation (2 * Real.pi * (k • (1 : ℝ)))) =
              Additive.ofMul 1
            rw [zsmul_one, show 2 * Real.pi * (k : ℝ) = 0 + k * (2 * Real.pi) by ring,
              Matrix.SpecialOrthogonalGroup.so2Rotation_periodic.int_mul k 0,
              Matrix.SpecialOrthogonalGroup.so2Rotation_zero]) := by
  rfl

/-- Evaluation of `circleSO2` on a real angle representative `t : ℝ`. -/
@[simp, grind =]
theorem circleSO2_coe (t : ℝ) :
    circleSO2 (t : AddCircle (1 : ℝ)) =
      Matrix.SpecialOrthogonalGroup.so2Rotation (2 * Real.pi * t) := by
  rfl

/-- `circleSO2` sends `0` to the identity matrix in $SO(2)$. -/
theorem circleSO2_zero : circleSO2 0 = 1 :=
  circleSO2.map_zero_eq_one

/-- `circleSO2` converts addition on `AddCircle (1 : ℝ)` into multiplication in $SO(2)$. -/
@[grind =]
theorem circleSO2_add (θ₁ θ₂ : AddCircle (1 : ℝ)) :
    circleSO2 (θ₁ + θ₂) = circleSO2 θ₁ * circleSO2 θ₂ :=
  circleSO2.map_add_eq_mul θ₁ θ₂

/-- `circleSO2` converts negation on `AddCircle (1 : ℝ)` into inversion in $SO(2)$. -/
@[simp, grind =]
theorem circleSO2_neg (θ : AddCircle (1 : ℝ)) :
    circleSO2 (-θ) = (circleSO2 θ)⁻¹ :=
  circleSO2.map_neg_eq_inv θ

/-- Continuity of `circleSO2 : AddCircle (1 : ℝ) → SO(2)`. -/
@[continuity, fun_prop]
theorem circleSO2_continuous : Continuous circleSO2 := by
  refine isQuotientMap_quotient_mk'.continuous_iff.mpr ?_
  exact (Matrix.SpecialOrthogonalGroup.continuous_so2Rotation.comp
    (continuous_const.mul continuous_id)).congr fun t ↦ (circleSO2_coe t).symm

/-- Borel measurability of `circleSO2 : AddCircle (1 : ℝ) → SO(2)`. -/
@[fun_prop]
theorem circleSO2_measurable : Measurable circleSO2 :=
  circleSO2_continuous.measurable

/-- `circleSO2` is injective on `AddCircle (1 : ℝ)`. -/
theorem circleSO2_injective : Function.Injective circleSO2 := by
  have : Fact ((0 : ℝ) < 1) := ⟨Real.zero_lt_one⟩
  intro θ₁ θ₂ h
  obtain ⟨t, ht_mem, hθ⟩ := AddCircle.eq_coe_Ico (θ₁ - θ₂)
  have h1 : circleSO2 (t : AddCircle (1 : ℝ)) = 1 := by
    rw [hθ, sub_eq_add_neg, circleSO2_add, circleSO2_neg, h, mul_inv_cancel]
  rw [circleSO2_coe] at h1
  have hpi : 0 < 2 * Real.pi := by positivity
  have ht_two_pi : 2 * Real.pi * t ∈ Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg hpi.le ht_mem.1, by nlinarith [ht_mem.2]⟩
  have h0_mem : (0 : ℝ) ∈ Ico 0 (2 * Real.pi) := ⟨le_rfl, hpi⟩
  have hmul0 : 2 * Real.pi * t = 0 :=
    (Matrix.SpecialOrthogonalGroup.existsUnique_so2Rotation_Ico 1).unique
      ⟨ht_two_pi, h1⟩ ⟨h0_mem, Matrix.SpecialOrthogonalGroup.so2Rotation_zero⟩
  have ht0 : t = 0 := (mul_eq_zero.mp hmul0).resolve_left hpi.ne'
  rw [ht0, QuotientAddGroup.mk_zero] at hθ
  exact sub_eq_zero.mp hθ.symm

/-- `circleSO2` is surjective onto `Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem circleSO2_surjective : Function.Surjective circleSO2 := fun g ↦ by
  obtain ⟨γ, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective g
  refine ⟨((γ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [circleSO2_coe, mul_div_cancel₀ γ (by positivity)]

end CircleSO2

/-! ### 2. Planar Rotation Subgroup Lift `AddCircle (1 : ℝ) → SO(n)` -/

section PlaneRotationSO

/-- Additive character lifting `circleSO2` into `Matrix.specialOrthogonalGroup (Fin n) ℝ`
(`2 ≤ n`) as upper-left $2 \times 2$ planar rotations fixing coordinates `2, ..., n - 1`. -/
def planeRotationSO {n : ℕ} (hn : 2 ≤ n) :
    AddChar (AddCircle (1 : ℝ)) (Matrix.specialOrthogonalGroup (Fin n) ℝ) :=
  (Matrix.SpecialOrthogonalGroup.stabilizerEmb hn).compAddChar circleSO2

/-- Definitional characterization of `planeRotationSO`. -/
theorem planeRotationSO_def {n : ℕ} (hn : 2 ≤ n) :
    planeRotationSO hn =
      (Matrix.SpecialOrthogonalGroup.stabilizerEmb hn).compAddChar circleSO2 := by
  rfl

/-- Evaluation of `planeRotationSO hn` at `θ : AddCircle (1 : ℝ)`. -/
theorem planeRotationSO_apply {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ)) :
    planeRotationSO hn θ = Matrix.SpecialOrthogonalGroup.stabilizerEmb hn (circleSO2 θ) := by
  rfl

/-- Evaluation of `planeRotationSO hn` on a real angle representative `t : ℝ`. -/
@[simp, grind =]
theorem planeRotationSO_coe {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    planeRotationSO hn (t : AddCircle (1 : ℝ)) =
      Matrix.SpecialOrthogonalGroup.stabilizerEmb hn
        (Matrix.SpecialOrthogonalGroup.so2Rotation (2 * Real.pi * t)) := by
  rfl

/-- Continuity of `planeRotationSO hn : AddCircle (1 : ℝ) → SO(n)`. -/
@[continuity, fun_prop]
theorem planeRotationSO_continuous {n : ℕ} (hn : 2 ≤ n) :
    Continuous (planeRotationSO hn) :=
  (Matrix.SpecialOrthogonalGroup.continuous_stabilizerEmb hn).comp circleSO2_continuous

/-- Borel measurability of `planeRotationSO hn : AddCircle (1 : ℝ) → SO(n)`. -/
@[fun_prop]
theorem planeRotationSO_measurable {n : ℕ} (hn : 2 ≤ n) :
    Measurable (planeRotationSO hn) :=
  (planeRotationSO_continuous hn).measurable

/-- Injectivity of `planeRotationSO hn`. -/
theorem planeRotationSO_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (planeRotationSO hn) :=
  (Matrix.SpecialOrthogonalGroup.stabilizerEmb_injective hn).comp circleSO2_injective

end PlaneRotationSO

/-! ### 3. Ambient Planar Rotation Action on `EuclideanSpace ℝ (Fin n)` -/

section PlaneRotation

/-- Ambient linear isometric rotation $R_\theta$ on `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`) by
angle `2π θ` in the $(x_0, x_1)$-plane, fixing all remaining coordinates. -/
def planeRotation {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv (planeRotationSO hn θ)

/-- Definitional characterization of `planeRotation`. -/
theorem planeRotation_def {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ)) :
    planeRotation hn θ =
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv (planeRotationSO hn θ) := by
  rfl

/-- Rotation by `0` is the identity linear isometry equivalence on `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem planeRotation_zero {n : ℕ} (hn : 2 ≤ n) :
    planeRotation hn 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [planeRotation_def, AddChar.map_zero_eq_one, map_one]
  rfl

/-- Group law for `planeRotation`: `planeRotation hn (θ₁ + θ₂)` is the product (composition) of
`planeRotation hn θ₁` and `planeRotation hn θ₂`. -/
theorem planeRotation_add {n : ℕ} (hn : 2 ≤ n) (θ₁ θ₂ : AddCircle (1 : ℝ)) :
    planeRotation hn (θ₁ + θ₂) = planeRotation hn θ₁ * planeRotation hn θ₂ := by
  rw [planeRotation_def, planeRotation_def, planeRotation_def, AddChar.map_add_eq_mul, map_mul]

/-- Pointwise composition of planar rotations adds their angles. -/
@[simp, grind =]
theorem planeRotation_planeRotation {n : ℕ} (hn : 2 ≤ n) (θ₁ θ₂ : AddCircle (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    planeRotation hn θ₁ (planeRotation hn θ₂ x) = planeRotation hn (θ₁ + θ₂) x := by
  rw [planeRotation_add, LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-- Rotation by `-θ` is the inverse linear isometry equivalence `(planeRotation hn θ).symm`. -/
theorem planeRotation_neg {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ)) :
    planeRotation hn (-θ) = (planeRotation hn θ).symm := by
  rw [planeRotation_def, planeRotation_def, AddChar.map_neg_eq_inv, map_inv]
  rfl

/-- The inverse of `planeRotation hn θ` is `planeRotation hn (-θ)`. -/
@[simp, grind =]
theorem planeRotation_symm {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ)) :
    (planeRotation hn θ).symm = planeRotation hn (-θ) :=
  (planeRotation_neg hn θ).symm

/-- Every coordinate `i` with `2 ≤ i.val` is fixed by `planeRotation hn θ`. -/
@[simp, grind =]
theorem planeRotation_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} (hi : 2 ≤ i.val) :
    planeRotation hn θ x i = x i := by
  rw [planeRotation_def, planeRotationSO_apply,
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply_ofLp]
  simp [Matrix.SpecialOrthogonalGroup.stabilizerEmb_apply_of_le_left hn _ hi]

/-- Explicit coordinate formula for `planeRotation hn (t : AddCircle (1 : ℝ)) x`, matching
`\eqref{definition-rotation}`: coordinate `0` is `x 0 cos(2πt) - x 1 sin(2πt)`, coordinate `1` is
`x 0 sin(2πt) + x 1 cos(2πt)`, and coordinate `i` for `2 ≤ i.val` is `x i`. -/
theorem planeRotation_apply_coe {n : ℕ} (hn : 2 ≤ n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    planeRotation hn (t : AddCircle (1 : ℝ)) x i =
      if i.val = 0 then
        x ⟨0, by omega⟩ * Real.cos (2 * Real.pi * t) -
          x ⟨1, by omega⟩ * Real.sin (2 * Real.pi * t)
      else if i.val = 1 then
        x ⟨0, by omega⟩ * Real.sin (2 * Real.pi * t) +
          x ⟨1, by omega⟩ * Real.cos (2 * Real.pi * t)
      else x i := by
  by_cases hi : 2 ≤ i.val
  · have hi0 : i.val ≠ 0 := by omega
    have hi1 : i.val ≠ 1 := by omega
    rw [planeRotation_apply_of_two_le hn _ x hi]
    simp [hi0, hi1]
  · have hi_lt : i.val < 2 := Nat.lt_of_not_ge hi
    let γ := 2 * Real.pi * t
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
    have hi_cast : i = Fin.castLE hn ⟨i.val, hi_lt⟩ := by ext; simp
    rw [planeRotation_def, planeRotationSO_coe,
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply_ofLp, ← e.sum_comp,
      Fintype.sum_sum_type]
    have htail : ∑ m : Fin (n - 2),
        (Matrix.SpecialOrthogonalGroup.stabilizerEmb hn
          (Matrix.SpecialOrthogonalGroup.so2Rotation γ) : Matrix (Fin n) (Fin n) ℝ)
          i (e (Sum.inr m)) * x.ofLp (e (Sum.inr m)) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hm : 2 ≤ (e (Sum.inr m)).val := by simp [e]
      have him : i ≠ e (Sum.inr m) := fun heq ↦ by omega
      rw [Matrix.SpecialOrthogonalGroup.stabilizerEmb_apply_of_le_right hn _ i hm]
      simp [him]
    rw [htail, add_zero, Fin.sum_univ_two]
    have he0 : e (Sum.inl 0) = Fin.castLE hn 0 := by ext; simp [e]
    have he1 : e (Sum.inl 1) = Fin.castLE hn 1 := by ext; simp [e]
    have hc0 : Fin.castLE hn 0 = ⟨0, by omega⟩ := by ext; simp
    have hc1 : Fin.castLE hn 1 = ⟨1, by omega⟩ := by ext; simp
    rw [he0, he1, hi_cast, Matrix.SpecialOrthogonalGroup.stabilizerEmb_castLE,
      Matrix.SpecialOrthogonalGroup.stabilizerEmb_castLE, hc0, hc1]
    have hk : i.val = 0 ∨ i.val = 1 := by omega
    rcases hk with hi0 | hi1
    · have hk0 : (⟨i.val, hi_lt⟩ : Fin 2) = 0 := Fin.ext hi0
      rw [hk0, Fin.val_castLE]
      simp only [Fin.val_zero, ↓reduceIte,
        Matrix.SpecialOrthogonalGroup.so2Rotation_apply_zero_zero,
        Matrix.SpecialOrthogonalGroup.so2Rotation_apply_zero_one]
      ring
    · have hk1 : (⟨i.val, hi_lt⟩ : Fin 2) = 1 := Fin.ext hi1
      rw [hk1, Fin.val_castLE]
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte,
        Matrix.SpecialOrthogonalGroup.so2Rotation_apply_one_zero,
        Matrix.SpecialOrthogonalGroup.so2Rotation_apply_one_one]
      ring

/-- First coordinate (`0`) of `planeRotation hn (t : AddCircle (1 : ℝ)) x`. -/
@[simp, grind =]
theorem planeRotation_apply_coe_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    planeRotation hn (t : AddCircle (1 : ℝ)) x 0 =
      x 0 * Real.cos (2 * Real.pi * t) - x 1 * Real.sin (2 * Real.pi * t) := by
  have h0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by simp)
  have h1 : (⟨1, by omega⟩ : Fin n) = 1 := Fin.ext (Nat.mod_eq_of_lt hn).symm
  rw [planeRotation_apply_coe hn t x 0, h0, h1]
  simp

/-- Second coordinate (`1`) of `planeRotation hn (t : AddCircle (1 : ℝ)) x`. -/
@[simp, grind =]
theorem planeRotation_apply_coe_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    planeRotation hn (t : AddCircle (1 : ℝ)) x 1 =
      x 0 * Real.sin (2 * Real.pi * t) + x 1 * Real.cos (2 * Real.pi * t) := by
  have h0 : (⟨0, by omega⟩ : Fin n) = 0 := Fin.ext (by simp)
  have h1 : (⟨1, by omega⟩ : Fin n) = 1 := Fin.ext (Nat.mod_eq_of_lt hn).symm
  have h1val : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt hn
  rw [planeRotation_apply_coe hn t x 1, h0, h1, h1val]
  norm_num

/-- `planeRotation hn θ` is an isometry of `EuclideanSpace ℝ (Fin n)`. -/
theorem isometry_planeRotation {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ)) :
    Isometry (planeRotation hn θ) :=
  (planeRotation hn θ).isometry

/-- Joint continuity of `(θ, x) ↦ planeRotation hn θ x` on
`AddCircle (1 : ℝ) × EuclideanSpace ℝ (Fin n)`. -/
@[continuity, fun_prop]
theorem continuous_planeRotation {n : ℕ} (hn : 2 ≤ n) :
    Continuous fun p : AddCircle (1 : ℝ) × EuclideanSpace ℝ (Fin n) ↦
      planeRotation hn p.1 p.2 := by
  have hmat : Continuous fun p : AddCircle (1 : ℝ) × EuclideanSpace ℝ (Fin n) ↦
      ((planeRotationSO hn p.1 : Matrix (Fin n) (Fin n) ℝ), p.2) :=
    (continuous_subtype_val.comp (planeRotationSO_continuous hn)).prodMap continuous_id
  refine (Matrix.continuous_uncurry_toEuclideanCLM.comp hmat).congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Matrix.toEuclideanCLM_apply, planeRotation_def,
    Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply]
  rfl

/-- Continuity of `x ↦ planeRotation hn θ x` for fixed `θ`. -/
@[continuity, fun_prop]
theorem continuous_planeRotation_right {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ)) :
    Continuous (planeRotation hn θ) :=
  (planeRotation hn θ).continuous

/-- Continuity of the orbit map `θ ↦ planeRotation hn θ x` for fixed `x`. -/
@[continuity]
theorem continuous_planeRotation_left {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous fun θ : AddCircle (1 : ℝ) ↦ planeRotation hn θ x :=
  ((continuous_planeRotation hn).comp (continuous_id.prodMk continuous_const)).congr fun _ ↦ by
    dsimp only [Function.comp_apply, id_eq]

/-- Joint Borel measurability of `(θ, x) ↦ planeRotation hn θ x` on
`AddCircle (1 : ℝ) × EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem measurable_planeRotation {n : ℕ} (hn : 2 ≤ n) :
    Measurable fun p : AddCircle (1 : ℝ) × EuclideanSpace ℝ (Fin n) ↦
      planeRotation hn p.1 p.2 :=
  (continuous_planeRotation hn).measurable

/-- Borel measurability of `x ↦ planeRotation hn θ x` for fixed `θ`. -/
@[fun_prop]
theorem measurable_planeRotation_right {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ)) :
    Measurable (planeRotation hn θ) :=
  (continuous_planeRotation_right hn θ).measurable

/-- Borel measurability of `θ ↦ planeRotation hn θ x` for fixed `x`. -/
theorem measurable_planeRotation_left {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable fun θ : AddCircle (1 : ℝ) ↦ planeRotation hn θ x :=
  (continuous_planeRotation_left hn x).measurable

/-- `planeRotation hn θ` preserves the Euclidean norm. -/
@[grind =]
theorem norm_planeRotation {n : ℕ} (hn : 2 ≤ n) (θ : AddCircle (1 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖planeRotation hn θ x‖ = ‖x‖ :=
  (planeRotation hn θ).norm_map x

/-- `planeRotation hn θ` preserves the `d`-dimensional Euclidean Hausdorff measure `μHE[d]` of
every subset of `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem euclideanHausdorffMeasure_image_planeRotation {n : ℕ} (hn : 2 ≤ n)
    (θ : AddCircle (1 : ℝ)) (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin n))) :
    μHE[d] (planeRotation hn θ '' s) = μHE[d] s :=
  (isometry_planeRotation hn θ).euclideanHausdorffMeasure_image s

/-- `planeRotation hn θ` is measure-preserving for `μHE[d]` on `EuclideanSpace ℝ (Fin n)`. -/
theorem measurePreserving_planeRotation_euclideanHausdorffMeasure {n : ℕ} (hn : 2 ≤ n)
    (θ : AddCircle (1 : ℝ)) (d : ℕ) :
    MeasurePreserving (planeRotation hn θ) μHE[d] μHE[d] :=
  (planeRotation hn θ).toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure d

/-- Preimage invariance of `μHE[d]` under `planeRotation hn θ`. -/
@[simp, grind =]
theorem euclideanHausdorffMeasure_preimage_planeRotation {n : ℕ} (hn : 2 ≤ n)
    (θ : AddCircle (1 : ℝ)) (d : ℕ) (s : Set (EuclideanSpace ℝ (Fin n))) :
    μHE[d] (planeRotation hn θ ⁻¹' s) = μHE[d] s := by
  rw [(isometry_planeRotation hn θ).euclideanHausdorffMeasure_preimage,
    (planeRotation hn θ).surjective.range_eq, inter_univ]

end PlaneRotation

end Papers.arxiv_2512_08676

end
