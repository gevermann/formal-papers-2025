module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu. Sachkov, "Families of Lorentzian problems on the Heisenberg group", arXiv:2511.19140
(2025-11-24), https://arxiv.org/abs/2511.19140. Original paper copyright (c) 2025 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_19140/README.md. -/

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import all TauCeti.Geometry.Manifold.Riemannian.Nil.Basic

/-!
# The 3D Heisenberg Group, Left-Invariant Frame, and Lorentzian Control Systems

Foundational structures for the optimal control formalization of left-invariant Lorentzian
problems on the three-dimensional Heisenberg group `M = ℝ³_{x,y,z}`, canonically identified with
`TauCeti.Nil` and `TauCeti.HeisenbergGroup ℝ` via exponential coordinates of the first kind.

## Main declarations

- `Papers.arxiv_2511_19140.HeisVec`, `heisMul`, `heisOne`, `heisInv`: exponential coordinates of
  the first kind `(x, y, z) ∈ ℝ³` with multiplication
  `(x₁, y₁, z₁) · (x₂, y₂, z₂) = (x₁ + x₂, y₁ + y₂, z₁ + z₂ + (x₁ y₂ - x₂ y₁)/2)`.
- `Papers.arxiv_2511_19140.expCoordEquivNil`, `expCoordDiffeo`: canonical equivalence and smooth
  diffeomorphism onto `TauCeti.Nil` (and via `TauCeti.Nil.toHeisenberg` onto
  `TauCeti.HeisenbergGroup ℝ`).
- `Papers.arxiv_2511_19140.heisX₁`, `heisX₂`, `heisX₃`, `heisOmega₁`, `heisOmega₂`,
  `heisOmega₃`: left-invariant vector-field frame and dual coframe.
- `Papers.arxiv_2511_19140.firstLorentzForm`, `firstControlSet`, `IsAdmissibleTrajectory`,
  `firstAttainableSetAt`, `firstAttainableSet`, `firstPastAttainableSet`,
  `firstAttainableSetFrom`, `firstPastAttainableSetFrom`, `firstLength`, `IsFirstOptimal`:
  control system, attainable sets, and length-maximization setup for the first Lorentzian family.

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`, Section 2.1, eqs. (1)–(3)):
  Heisenberg group law, left-invariant frame `{X₁, X₂, X₃}`, dual coframe `{ω₁, ω₂, ω₃}`,
  Lorentzian form `g = -ω₁² + ω₂² + ω₃² / ε²`, control set `U = {u₁ ≥ √(u₂² + u₃²)}`, and length
  functional `l = ∫₀^{t₁} √(u₁² - u₂² - u₃²) dt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2511_19140

/-- Exponential coordinates of the first kind `(x, y, z)` on the 3D Heisenberg group `M = ℝ³`. -/
abbrev HeisVec := ℝ × ℝ × ℝ

/-- Group multiplication on `M = ℝ³_{x,y,z}` in exponential coordinates of the first kind:
`(x₁, y₁, z₁) · (x₂, y₂, z₂) = (x₁ + x₂, y₁ + y₂, z₁ + z₂ + (x₁ y₂ - x₂ y₁)/2)`. -/
def heisMul (p q : HeisVec) : HeisVec :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + (p.1 * q.2.1 - q.1 * p.2.1) / 2)

/-- Group identity `q₀ = Id = (0, 0, 0)` on `M = ℝ³_{x,y,z}`. -/
def heisOne : HeisVec := (0, 0, 0)

/-- Group inverse `(x, y, z)⁻¹ = (-x, -y, -z)` on `M = ℝ³_{x,y,z}`. -/
def heisInv (p : HeisVec) : HeisVec := (-p.1, -p.2.1, -p.2.2)

/-- Definitional unfolding of `heisMul`. -/
lemma heisMul_def (p q : HeisVec) :
    heisMul p q = (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2 + (p.1 * q.2.1 - q.1 * p.2.1) / 2) :=
  rfl

/-- Definitional unfolding of `heisOne`. -/
lemma heisOne_def : heisOne = (0, 0, 0) := rfl

/-- Definitional unfolding of `heisInv`. -/
lemma heisInv_def (p : HeisVec) : heisInv p = (-p.1, -p.2.1, -p.2.2) := rfl

@[simp] lemma heisMul_fst (p q : HeisVec) : (heisMul p q).1 = p.1 + q.1 := rfl
@[simp] lemma heisMul_snd_fst (p q : HeisVec) : (heisMul p q).2.1 = p.2.1 + q.2.1 := rfl
@[simp] lemma heisMul_snd_snd (p q : HeisVec) :
    (heisMul p q).2.2 = p.2.2 + q.2.2 + (p.1 * q.2.1 - q.1 * p.2.1) / 2 := rfl

@[simp] lemma heisOne_fst : heisOne.1 = 0 := rfl
@[simp] lemma heisOne_snd_fst : heisOne.2.1 = 0 := rfl
@[simp] lemma heisOne_snd_snd : heisOne.2.2 = 0 := rfl

@[simp] lemma heisInv_fst (p : HeisVec) : (heisInv p).1 = -p.1 := rfl
@[simp] lemma heisInv_snd_fst (p : HeisVec) : (heisInv p).2.1 = -p.2.1 := rfl
@[simp] lemma heisInv_snd_snd (p : HeisVec) : (heisInv p).2.2 = -p.2.2 := rfl

@[simp] theorem heisMul_one (p : HeisVec) : heisMul p heisOne = p := by
  ext <;> simp [heisMul, heisOne]

@[simp] theorem one_heisMul (p : HeisVec) : heisMul heisOne p = p := by
  ext <;> simp [heisMul, heisOne]

theorem heisMul_assoc (p q r : HeisVec) :
    heisMul (heisMul p q) r = heisMul p (heisMul q r) := by
  ext <;> simp [heisMul] <;> ring

@[simp] theorem heisInv_heisMul (p : HeisVec) : heisMul (heisInv p) p = heisOne := by
  ext <;> simp [heisMul, heisInv, heisOne]

@[simp] theorem heisMul_heisInv (p : HeisVec) : heisMul p (heisInv p) = heisOne := by
  ext <;> simp [heisMul, heisInv, heisOne]

/-- Coordinate change `(x, y, z) ↦ TauCeti.Nil.mk x y (z + x * y / 2)` from exponential
coordinates of the first kind to `TauCeti.Nil`. -/
def expCoordToNil (p : HeisVec) : TauCeti.Nil :=
  TauCeti.Nil.mk p.1 p.2.1 (p.2.2 + p.1 * p.2.1 / 2)

/-- Inverse coordinate change `p ↦ (p.x, p.y, p.z - p.x * p.y / 2)` from `TauCeti.Nil`. -/
def nilToExpCoord (p : TauCeti.Nil) : HeisVec :=
  (p.x, p.y, p.z - p.x * p.y / 2)

@[simp] lemma expCoordToNil_x (p : HeisVec) : (expCoordToNil p).x = p.1 :=
  TauCeti.Nil.x_mk _ _ _

@[simp] lemma expCoordToNil_y (p : HeisVec) : (expCoordToNil p).y = p.2.1 :=
  TauCeti.Nil.y_mk _ _ _

@[simp] lemma expCoordToNil_z (p : HeisVec) :
    (expCoordToNil p).z = p.2.2 + p.1 * p.2.1 / 2 :=
  TauCeti.Nil.z_mk _ _ _

@[simp] lemma nilToExpCoord_fst (p : TauCeti.Nil) : (nilToExpCoord p).1 = p.x := rfl
@[simp] lemma nilToExpCoord_snd_fst (p : TauCeti.Nil) : (nilToExpCoord p).2.1 = p.y := rfl
@[simp] lemma nilToExpCoord_snd_snd (p : TauCeti.Nil) :
    (nilToExpCoord p).2.2 = p.z - p.x * p.y / 2 := rfl

@[simp] theorem nilToExpCoord_expCoordToNil (p : HeisVec) :
    nilToExpCoord (expCoordToNil p) = p := by
  ext <;> simp [expCoordToNil, nilToExpCoord]

@[simp] theorem expCoordToNil_nilToExpCoord (p : TauCeti.Nil) :
    expCoordToNil (nilToExpCoord p) = p := by
  apply TauCeti.Nil.ext <;> simp [expCoordToNil, nilToExpCoord]

@[simp] theorem expCoordToNil_heisOne : expCoordToNil heisOne = 1 := by
  apply TauCeti.Nil.ext <;> simp [expCoordToNil, heisOne]

@[simp] theorem expCoordToNil_heisMul (p q : HeisVec) :
    expCoordToNil (heisMul p q) = expCoordToNil p * expCoordToNil q := by
  apply TauCeti.Nil.ext
  · simp [expCoordToNil, heisMul]
  · simp [expCoordToNil, heisMul]
  · simp [expCoordToNil, heisMul]; ring

/-- Equivalence between `HeisVec` and `TauCeti.Nil`. -/
def expCoordEquivNil : HeisVec ≃ TauCeti.Nil where
  toFun := expCoordToNil
  invFun := nilToExpCoord
  left_inv := nilToExpCoord_expCoordToNil
  right_inv := expCoordToNil_nilToExpCoord

@[simp] lemma expCoordEquivNil_apply (p : HeisVec) :
    expCoordEquivNil p = expCoordToNil p := rfl

@[simp] lemma expCoordEquivNil_symm_apply (p : TauCeti.Nil) :
    expCoordEquivNil.symm p = nilToExpCoord p := rfl

/-- Smooth diffeomorphism `ℝ × ℝ × ℝ ≃ₘ^∞ TauCeti.Nil` identifying exponential coordinates with
the canonical Lie group manifold `TauCeti.Nil`. -/
def expCoordDiffeo :
    HeisVec ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ TauCeti.Nil where
  toEquiv := expCoordEquivNil
  contMDiff_toFun := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun p : HeisVec ↦ (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2)) :=
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        (contDiff_snd.snd.add ((contDiff_fst.mul contDiff_snd.fst).div_const 2)))).contMDiff
    have h2 : (⇑expCoordEquivNil) =
        ⇑TauCeti.Nil.toProdDiffeomorph.symm ∘
          (fun p : HeisVec ↦ (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2)) := by
      funext p
      rw [Function.comp_apply, TauCeti.Nil.coe_toProdDiffeomorph_symm]
      apply TauCeti.Nil.ext <;> simp [expCoordEquivNil_apply, expCoordToNil]
    rw [h2]
    exact TauCeti.Nil.toProdDiffeomorph.symm.contMDiff.comp h1
  contMDiff_invFun := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.1, r.2.2 - r.1 * r.2.1 / 2)) :=
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        (contDiff_snd.snd.sub ((contDiff_fst.mul contDiff_snd.fst).div_const 2)))).contMDiff
    have h2 : (⇑expCoordEquivNil.symm) =
        (fun r : ℝ × ℝ × ℝ ↦ (r.1, r.2.1, r.2.2 - r.1 * r.2.1 / 2)) ∘
          ⇑TauCeti.Nil.toProdDiffeomorph := by
      funext p
      rw [Function.comp_apply, TauCeti.Nil.coe_toProdDiffeomorph]
      rfl
    rw [h2]
    exact h1.comp TauCeti.Nil.toProdDiffeomorph.contMDiff

@[simp] lemma coe_expCoordDiffeo : ⇑expCoordDiffeo = expCoordToNil := rfl

@[simp] lemma coe_expCoordDiffeo_symm : ⇑expCoordDiffeo.symm = nilToExpCoord := rfl

/-- Left-invariant vector field `X₁ = ∂_x - (y / 2) ∂_z` on `M`. -/
def heisX₁ (q : HeisVec) : HeisVec := (1, 0, -q.2.1 / 2)

/-- Left-invariant vector field `X₂ = ∂_y + (x / 2) ∂_z` on `M`. -/
def heisX₂ (q : HeisVec) : HeisVec := (0, 1, q.1 / 2)

/-- Left-invariant vector field `X₃ = ∂_z` on `M`. -/
def heisX₃ (_q : HeisVec) : HeisVec := (0, 0, 1)

@[simp] lemma heisX₁_apply (q : HeisVec) : heisX₁ q = (1, 0, -q.2.1 / 2) := rfl
@[simp] lemma heisX₂_apply (q : HeisVec) : heisX₂ q = (0, 1, q.1 / 2) := rfl
@[simp] lemma heisX₃_apply (q : HeisVec) : heisX₃ q = (0, 0, 1) := rfl

/-- Dual left-invariant 1-form `ω₁ = dx` on `M`. -/
def heisOmega₁ (_q : HeisVec) : HeisVec →ₗ[ℝ] ℝ where
  toFun v := v.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dual left-invariant 1-form `ω₂ = dy` on `M`. -/
def heisOmega₂ (_q : HeisVec) : HeisVec →ₗ[ℝ] ℝ where
  toFun v := v.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dual left-invariant 1-form `ω₃ = (y / 2) dx - (x / 2) dy + dz` on `M`. -/
def heisOmega₃ (q : HeisVec) : HeisVec →ₗ[ℝ] ℝ where
  toFun v := q.2.1 / 2 * v.1 - q.1 / 2 * v.2.1 + v.2.2
  map_add' v w := by dsimp; ring
  map_smul' c v := by dsimp; ring

@[simp] lemma heisOmega₁_apply (q v : HeisVec) : heisOmega₁ q v = v.1 := rfl
@[simp] lemma heisOmega₂_apply (q v : HeisVec) : heisOmega₂ q v = v.2.1 := rfl
@[simp] lemma heisOmega₃_apply (q v : HeisVec) :
    heisOmega₃ q v = q.2.1 / 2 * v.1 - q.1 / 2 * v.2.1 + v.2.2 := rfl

@[simp] theorem heisOmega₁_X₁ (q : HeisVec) : heisOmega₁ q (heisX₁ q) = 1 := rfl
@[simp] theorem heisOmega₁_X₂ (q : HeisVec) : heisOmega₁ q (heisX₂ q) = 0 := rfl
@[simp] theorem heisOmega₁_X₃ (q : HeisVec) : heisOmega₁ q (heisX₃ q) = 0 := rfl
@[simp] theorem heisOmega₂_X₁ (q : HeisVec) : heisOmega₂ q (heisX₁ q) = 0 := rfl
@[simp] theorem heisOmega₂_X₂ (q : HeisVec) : heisOmega₂ q (heisX₂ q) = 1 := rfl
@[simp] theorem heisOmega₂_X₃ (q : HeisVec) : heisOmega₂ q (heisX₃ q) = 0 := rfl
theorem heisOmega₃_X₁ (q : HeisVec) : heisOmega₃ q (heisX₁ q) = 0 := by
  simp [heisOmega₃, heisX₁]; ring
theorem heisOmega₃_X₂ (q : HeisVec) : heisOmega₃ q (heisX₂ q) = 0 := by
  simp [heisOmega₃, heisX₂]
theorem heisOmega₃_X₃ (q : HeisVec) : heisOmega₃ q (heisX₃ q) = 1 := by
  simp [heisOmega₃, heisX₃]

/-- First-family Lorentzian quadratic form `g_ε = -ω₁² + ω₂² + ω₃² / ε²` on `T_q M`. -/
def firstLorentzForm (ε : ℝ) (q v : HeisVec) : ℝ :=
  -(heisOmega₁ q v) ^ 2 + (heisOmega₂ q v) ^ 2 + (heisOmega₃ q v) ^ 2 / ε ^ 2

/-- Definitional unfolding of `firstLorentzForm`. -/
lemma firstLorentzForm_def (ε : ℝ) (q v : HeisVec) :
    firstLorentzForm ε q v =
      -(heisOmega₁ q v) ^ 2 + (heisOmega₂ q v) ^ 2 + (heisOmega₃ q v) ^ 2 / ε ^ 2 :=
  rfl

/-- Evaluation of `firstLorentzForm` on the orthonormal frame `u₁ X₁ + u₂ X₂ + ε u₃ X₃`. -/
theorem firstLorentzForm_frame {ε : ℝ} (hε : ε ≠ 0) (q u : HeisVec) :
    firstLorentzForm ε q (u.1 • heisX₁ q + u.2.1 • heisX₂ q + (ε * u.2.2) • heisX₃ q) =
      -u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 := by
  simp only [firstLorentzForm_def, map_add, map_smul, smul_eq_mul, heisOmega₁_X₁, heisOmega₁_X₂,
    heisOmega₁_X₃, heisOmega₂_X₁, heisOmega₂_X₂, heisOmega₂_X₃, heisOmega₃_X₁, heisOmega₃_X₂,
    heisOmega₃_X₃, mul_one, mul_zero, add_zero, zero_add]
  field_simp [hε]

/-- Controlled drift vector field `u₁ X₁(q) + u₂ X₂(q) + ε u₃ X₃(q)` on `M`. -/
def heisControlField (ε : ℝ) (q u : HeisVec) : HeisVec :=
  u.1 • heisX₁ q + u.2.1 • heisX₂ q + (ε * u.2.2) • heisX₃ q

/-- Coordinate expansion of `heisControlField`. -/
@[simp] theorem heisControlField_eq (ε : ℝ) (q u : HeisVec) :
    heisControlField ε q u =
      (u.1, u.2.1, -(q.2.1 / 2) * u.1 + (q.1 / 2) * u.2.1 + ε * u.2.2) := by
  ext <;> simp [heisControlField, heisX₁, heisX₂, heisX₃]; ring

/-- Left-translation differential linear map `d(L_p)(v)` on `M = ℝ³`. -/
def heisLeftDeriv (p v : HeisVec) : HeisVec :=
  (v.1, v.2.1, v.2.2 + (p.1 * v.2.1 - v.1 * p.2.1) / 2)

/-- Left-invariance of the controlled vector field `heisControlField`. -/
theorem heisLeftDeriv_heisControlField (ε : ℝ) (p q u : HeisVec) :
    heisLeftDeriv p (heisControlField ε q u) = heisControlField ε (heisMul p q) u := by
  ext <;> simp [heisLeftDeriv, heisControlField_eq, heisMul]; ring

/-- Admissible control set `U₁ = {(u₁, u₂, u₃) ∈ ℝ³ | u₁ ≥ √(u₂² + u₃²)}` of the first family. -/
def firstControlSet : Set HeisVec :=
  {u | √(u.2.1 ^ 2 + u.2.2 ^ 2) ≤ u.1}

/-- Membership characterization for `firstControlSet`. -/
@[simp] lemma mem_firstControlSet_iff {u : HeisVec} :
    u ∈ firstControlSet ↔ √(u.2.1 ^ 2 + u.2.2 ^ 2) ≤ u.1 :=
  Iff.rfl

/-- Every control `u ∈ firstControlSet` satisfies `0 ≤ u₁` and `|u₂| ≤ u₁`. -/
theorem firstControlSet_nonneg_and_abs_le {u : HeisVec} (hu : u ∈ firstControlSet) :
    0 ≤ u.1 ∧ |u.2.1| ≤ u.1 := by
  rw [mem_firstControlSet_iff] at hu
  have h1 : 0 ≤ u.1 := le_trans (Real.sqrt_nonneg _) hu
  have h2 : |u.2.1| ≤ √(u.2.1 ^ 2 + u.2.2 ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg u.2.2))
  exact ⟨h1, le_trans h2 hu⟩

/-- Positive cone property of `firstControlSet`: scaling by `c ≥ 0` preserves `firstControlSet`. -/
theorem smul_mem_firstControlSet {c : ℝ} (hc : 0 ≤ c) {u : HeisVec} (hu : u ∈ firstControlSet) :
    c • u ∈ firstControlSet := by
  rw [mem_firstControlSet_iff] at hu ⊢
  have hsq : (c • u).2.1 ^ 2 + (c • u).2.2 ^ 2 = c ^ 2 * (u.2.1 ^ 2 + u.2.2 ^ 2) := by
    simp [smul_eq_mul]; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  exact mul_le_mul_of_nonneg_left hu hc

/-- Admissible trajectory `(q, u)` on `[0, T]` (`0 ≤ T`) for a control constraint set `U ⊆ ℝ³`:
`q` is continuous on `[0, T]`, `u` is bounded on `[0, T]` with `u(t) ∈ U` a.e. on `(0, T]`, and
`(x(t), y(t), z(t))` satisfies the componentwise Carathéodory integral equations for
`q̇ = u₁ X₁(q) + u₂ X₂(q) + ε u₃ X₃(q)` on `[0, T]`. -/
structure IsAdmissibleTrajectory (ε : ℝ) (U : Set HeisVec) (T : ℝ)
    (q : ℝ → HeisVec) (u : ℝ → HeisVec) : Prop where
  /-- Nonnegative terminal time `0 ≤ T`. -/
  nonneg_time : 0 ≤ T
  /-- Continuity of the state curve on `[0, T]`. -/
  continuousOn_q : ContinuousOn q (Icc 0 T)
  /-- Uniform bound on the control on `[0, T]`. -/
  bounded_u : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ‖u t‖ ≤ M
  /-- Interval integrability of the first control component `u₁` on `[0, T]`. -/
  integrable_u1 : IntervalIntegrable (fun t ↦ (u t).1) volume 0 T
  /-- Interval integrability of the second control component `u₂` on `[0, T]`. -/
  integrable_u2 : IntervalIntegrable (fun t ↦ (u t).2.1) volume 0 T
  /-- Interval integrability of the third control component `u₃` on `[0, T]`. -/
  integrable_u3 : IntervalIntegrable (fun t ↦ (u t).2.2) volume 0 T
  /-- Interval integrability of the vertical drift `-(y/2) u₁ + (x/2) u₂ + ε u₃` on `[0, T]`. -/
  integrable_z_vel :
    IntervalIntegrable (fun t ↦ -((q t).2.1 / 2) * (u t).1 + ((q t).1 / 2) * (u t).2.1 +
      ε * (u t).2.2) volume 0 T
  /-- Integral equation for `x(t)` on `[0, T]`. -/
  integral_x : ∀ t ∈ Icc 0 T, (q t).1 = (q 0).1 + ∫ s in (0 : ℝ)..t, (u s).1
  /-- Integral equation for `y(t)` on `[0, T]`. -/
  integral_y : ∀ t ∈ Icc 0 T, (q t).2.1 = (q 0).2.1 + ∫ s in (0 : ℝ)..t, (u s).2.1
  /-- Integral equation for `z(t)` on `[0, T]`. -/
  integral_z : ∀ t ∈ Icc 0 T, (q t).2.2 = (q 0).2.2 +
    ∫ s in (0 : ℝ)..t, (-((q s).2.1 / 2) * (u s).1 + ((q s).1 / 2) * (u s).2.1 + ε * (u s).2.2)
  /-- Almost-everywhere control constraint `u(t) ∈ U` on `(0, T]`. -/
  ae_mem_U : ∀ᵐ t ∂volume.restrict (Ioc 0 T), u t ∈ U

/-- Left-translation of an admissible trajectory by `p ∈ M` is again admissible. -/
theorem IsAdmissibleTrajectory.mul_left {ε : ℝ} {U : Set HeisVec} {T : ℝ}
    {q u : ℝ → HeisVec} (h : IsAdmissibleTrajectory ε U T q u) (p : HeisVec) :
    IsAdmissibleTrajectory ε U T (fun t ↦ heisMul p (q t)) u where
  nonneg_time := h.nonneg_time
  continuousOn_q := by
    have hcont : Continuous (fun r : HeisVec ↦ heisMul p r) := by
      unfold heisMul
      fun_prop
    exact hcont.comp_continuousOn h.continuousOn_q
  bounded_u := h.bounded_u
  integrable_u1 := h.integrable_u1
  integrable_u2 := h.integrable_u2
  integrable_u3 := h.integrable_u3
  integrable_z_vel := by
    have heq :
        (fun t ↦ -((heisMul p (q t)).2.1 / 2) * (u t).1 +
          ((heisMul p (q t)).1 / 2) * (u t).2.1 + ε * (u t).2.2) =
        (fun t ↦ (-((q t).2.1 / 2) * (u t).1 + ((q t).1 / 2) * (u t).2.1 + ε * (u t).2.2) +
          ((p.1 / 2) * (u t).2.1 - (p.2.1 / 2) * (u t).1)) := by
      funext t
      simp only [heisMul_fst, heisMul_snd_fst]
      ring
    rw [heq]
    exact h.integrable_z_vel.add
      ((h.integrable_u2.const_mul (p.1 / 2)).sub (h.integrable_u1.const_mul (p.2.1 / 2)))
  integral_x := by
    intro t ht
    simp only [heisMul_fst]
    rw [h.integral_x t ht]
    ring
  integral_y := by
    intro t ht
    simp only [heisMul_snd_fst]
    rw [h.integral_y t ht]
    ring
  integral_z := by
    intro t ht
    have ht' : t ∈ uIcc 0 T := by
      rw [uIcc_of_le h.nonneg_time]
      exact ht
    have hu1_t : IntervalIntegrable (fun s ↦ (u s).1) volume 0 t :=
      h.integrable_u1.mono_set (uIcc_subset_uIcc_left ht')
    have hu2_t : IntervalIntegrable (fun s ↦ (u s).2.1) volume 0 t :=
      h.integrable_u2.mono_set (uIcc_subset_uIcc_left ht')
    have hz_t : IntervalIntegrable
        (fun s ↦ -((q s).2.1 / 2) * (u s).1 + ((q s).1 / 2) * (u s).2.1 + ε * (u s).2.2)
        volume 0 t :=
      h.integrable_z_vel.mono_set (uIcc_subset_uIcc_left ht')
    have heq :
        (fun s ↦ -((heisMul p (q s)).2.1 / 2) * (u s).1 +
          ((heisMul p (q s)).1 / 2) * (u s).2.1 + ε * (u s).2.2) =
        (fun s ↦ (-((q s).2.1 / 2) * (u s).1 + ((q s).1 / 2) * (u s).2.1 + ε * (u s).2.2) +
          ((p.1 / 2) * (u s).2.1 - (p.2.1 / 2) * (u s).1)) := by
      funext s
      simp only [heisMul_fst, heisMul_snd_fst]
      ring
    simp only [heisMul_snd_snd]
    rw [heq, intervalIntegral.integral_add hz_t
      ((hu2_t.const_mul (p.1 / 2)).sub (hu1_t.const_mul (p.2.1 / 2))),
      intervalIntegral.integral_sub (hu2_t.const_mul (p.1 / 2)) (hu1_t.const_mul (p.2.1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h.integral_x t ht, h.integral_y t ht, h.integral_z t ht]
    ring
  ae_mem_U := h.ae_mem_U

/-- Attainable set `𝒜(t₁)` of the first family from `q₀ = heisOne` in exact time `t₁ ≥ 0`. -/
def firstAttainableSetAt (ε t₁ : ℝ) : Set HeisVec :=
  {q₁ | ∃ q u, IsAdmissibleTrajectory ε firstControlSet t₁ q u ∧ q 0 = heisOne ∧ q t₁ = q₁}

/-- Attainable set `𝒜` of the first family from `q₀ = heisOne` in arbitrary time `t₁ ≥ 0`. -/
def firstAttainableSet (ε : ℝ) : Set HeisVec :=
  {q₁ | ∃ t₁ q u, IsAdmissibleTrajectory ε firstControlSet t₁ q u ∧ q 0 = heisOne ∧ q t₁ = q₁}

/-- Causal past attainable set `𝒜⁻` of the first family from `q₀ = heisOne` (points `q₁` from
which `q₀` is reachable in nonnegative time). -/
def firstPastAttainableSet (ε : ℝ) : Set HeisVec :=
  {q₁ | ∃ t₁ q u, IsAdmissibleTrajectory ε firstControlSet t₁ q u ∧ q 0 = q₁ ∧ q t₁ = heisOne}

/-- Forward attainable set `𝒜_{q₁}` of the first family starting at `q₁ ∈ M`. -/
def firstAttainableSetFrom (ε : ℝ) (q₁ : HeisVec) : Set HeisVec :=
  {q | ∃ t₁ q_cur u, IsAdmissibleTrajectory ε firstControlSet t₁ q_cur u ∧
    q_cur 0 = q₁ ∧ q_cur t₁ = q}

/-- Backward attainable set `𝒜_{q₁}⁻` of the first family ending at `q₁ ∈ M`. -/
def firstPastAttainableSetFrom (ε : ℝ) (q₁ : HeisVec) : Set HeisVec :=
  {q | ∃ t₁ q_cur u, IsAdmissibleTrajectory ε firstControlSet t₁ q_cur u ∧
    q_cur 0 = q ∧ q_cur t₁ = q₁}

/-- Lorentzian length functional `l(u) = ∫₀^{t₁} √(u₁(t)² - u₂(t)² - u₃(t)²) dt` of the first
family. -/
def firstLength (t₁ : ℝ) (u : ℝ → HeisVec) : ℝ :=
  ∫ t in (0 : ℝ)..t₁, √((u t).1 ^ 2 - (u t).2.1 ^ 2 - (u t).2.2 ^ 2)

/-- Definitional unfolding of `firstLength`. -/
lemma firstLength_def (t₁ : ℝ) (u : ℝ → HeisVec) :
    firstLength t₁ u = ∫ t in (0 : ℝ)..t₁, √((u t).1 ^ 2 - (u t).2.1 ^ 2 - (u t).2.2 ^ 2) :=
  rfl

/-- An admissible trajectory `(q*, u*)` on `[0, T*]` from `q₀` to `q₁` is optimal for the first
family if it maximizes `firstLength` among all admissible trajectories from `q₀` to `q₁`. -/
def IsFirstOptimal (ε : ℝ) (q₁ : HeisVec) (T_star : ℝ)
    (q_star : ℝ → HeisVec) (u_star : ℝ → HeisVec) : Prop :=
  IsAdmissibleTrajectory ε firstControlSet T_star q_star u_star ∧
    q_star 0 = heisOne ∧ q_star T_star = q₁ ∧
    ∀ T q u, IsAdmissibleTrajectory ε firstControlSet T q u →
      q 0 = heisOne → q T = q₁ → firstLength T u ≤ firstLength T_star u_star

end Papers.arxiv_2511_19140
