module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Action
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination

/-!
# Projective Spaces and Moduli of Smooth Marked Conics (`Section 4.1`, `Lemma 4.2`)

Formalization of the projective spaces `ℙ¹_ℂ`, `ℙ²_ℂ`, `ℙ⁵_ℂ` (using the canonical shared
carriers `TauCeti.AlgebraicGeometry.projectiveLine` and `AlgebraicGeometry.coordProjectiveSpace`),
the open moduli locus `ℂ = ℙ² \ (AB ∪ AC ∪ BC ∪ AD)` of smooth marked conics passing through
`A, B, C` with tangent direction `l = AD` at `A`, its rational parametrization, `PGL₃(ℂ)`
rigidity, and Lemma 4.2 (`\label{modcon}`) in Lean with standard axioms.

## Main declarations

- `P2`, `P1`, `P5`, `P2Point`, `P1Point`, `P5Point`, `projPointToScheme`, `projPointToScheme_mk`,
  `projPointToScheme_injective`, `mkP2`, `mkP1`, `mkP5`, `mkP1_eq_iff_cross`
- `pointA`, `pointB`, `pointC`, `pointD`, `lineBC`, `lineAC`, `lineAB`, `lineAD`
- `OpenModuliConicC`, `openModuliConicCRing`, `openModuliConicCScheme`
- `conicPoly`, `conicMatrix`, `conicPoly_nonSingular_iff`, `MarkedConic`
- `conicParamHom`, `conicParamAffine`, `hasDerivAt_conicParamAffine`
- `GL3`, `PGL3`, `gl3_stabilizer_ABC_lineAD`, `pgl3_rigidity_fixing_ABC_tangentVec`,
  `markedConic_aut_trivial`, `openModuliConicC_equiv_markedConics`

## Source correspondence

- `main.tex` (`arXiv:2511.04561`):
  - Section 4.1 (`\label{subs:compM}`, lines 808–846, Lemma `\label{modcon}` lines 817–822):
    `OpenModuliConicC`, `MarkedConic`, `conicMatrix`, `conicPoly_nonSingular_iff`,
    `conicParamHom`, `conicParamAffine`, `pgl3_rigidity_fixing_ABC_tangentVec`,
    `markedConic_aut_trivial`, `openModuliConicC_equiv_markedConics`.
-/

public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Papers.arxiv_2511_04561

noncomputable section

/-- The complex projective plane `ℙ²_ℂ = Proj ℂ[X₀, X₁, X₂]`. -/
abbrev P2 : Scheme.{0} :=
  AlgebraicGeometry.coordProjectiveSpace ℂ (Fin 3)

/-- The complex projective line `ℙ¹_ℂ`. -/
abbrev P1 : Scheme.{0} :=
  TauCeti.AlgebraicGeometry.projectiveLine ℂ

/-- The complex projective 5-space `ℙ⁵_ℂ = Proj ℂ[Z₀, …, Z₅]`. -/
abbrev P5 : Scheme.{0} :=
  AlgebraicGeometry.coordProjectiveSpace ℂ (Fin 6)

/-- Type of `ℂ`-points of `ℙ²_ℂ` as lines in `ℂ³`. -/
abbrev P2Point : Type := ℙ ℂ (Fin 3 → ℂ)

/-- Type of `ℂ`-points of `ℙ¹_ℂ` as lines in `ℂ²`. -/
abbrev P1Point : Type := ℙ ℂ (Fin 2 → ℂ)

/-- Type of `ℂ`-points of `ℙ⁵_ℂ` as lines in `ℂ⁶`. -/
abbrev P5Point : Type := ℙ ℂ (Fin 6 → ℂ)

private theorem x_mem_homSubmodule (n : ℕ) (i : Fin (n + 1)) :
    (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 1 :=
  AlgebraicGeometry.X_mem_homogeneousSubmodule_one ℂ (Fin (n + 1)) i

/-- Canonical `Spec ℂ`-morphism into `ℙⁿ_ℂ` determined by a projective point
`p : ℙ ℂ (Fin (n + 1) → ℂ)`. -/
def projPointToScheme {n : ℕ} (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    Spec (.of ℂ) ⟶ AlgebraicGeometry.coordProjectiveSpace ℂ (Fin (n + 1)) :=
  let i := Classical.choose (Function.ne_iff.mp p.rep_ne_zero)
  have hi : IsUnit (MvPolynomial.eval p.rep (MvPolynomial.X i)) := by
    rw [MvPolynomial.eval_X]
    exact isUnit_iff_ne_zero.mpr (Classical.choose_spec (Function.ne_iff.mp p.rep_ne_zero))
  Spec.map (CommRingCat.ofHom
      (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.eval p.rep) hi)) ≫
    AlgebraicGeometry.coordAwayι ℂ (Fin (n + 1)) i

/-- Evaluation of `projPointToScheme` on any homogeneous representative `(v, hv)` and chart `i`
with `v i ≠ 0`. -/
theorem projPointToScheme_mk {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0)
    (i : Fin (n + 1)) (hi : v i ≠ 0) :
    projPointToScheme (Projectivization.mk ℂ v hv) =
      Spec.map (CommRingCat.ofHom
          (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
            (MvPolynomial.eval v) (isUnit_iff_ne_zero.mpr (by simpa using hi)))) ≫
        AlgebraicGeometry.coordAwayι ℂ (Fin (n + 1)) i := by
  let p := Projectivization.mk ℂ v hv
  obtain ⟨c, hrep⟩ := (Projectivization.mk_eq_mk_iff ℂ p.rep v p.rep_ne_zero hv).mp
    (by rw [p.mk_rep])
  let j := Classical.choose (Function.ne_iff.mp p.rep_ne_zero)
  have hj : p.rep j ≠ 0 := Classical.choose_spec (Function.ne_iff.mp p.rep_ne_zero)
  have hpi : p.rep i ≠ 0 := fun h0 ↦ hi (by
    have h1 := congrFun hrep i
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at h1
    rw [h0] at h1
    exact (mul_eq_zero.mp h1).resolve_left c.ne_zero)
  have hchart := Proj.SpecMap_awayLift_awayι_eq (R := ℂ) (MvPolynomial.eval p.rep)
    (x_mem_homSubmodule n j) Nat.one_pos (x_mem_homSubmodule n i) Nat.one_pos
    (isUnit_iff_ne_zero.mpr (by simpa using hj))
    (isUnit_iff_ne_zero.mpr (by simpa using hpi))
  change Spec.map (CommRingCat.ofHom (Away.lift _ (MvPolynomial.eval p.rep) _)) ≫
      Proj.awayι _ (MvPolynomial.X j) _ _ = _
  rw [hchart]
  congr 2
  exact congrArg CommRingCat.ofHom (Away.lift_eq_of_forall_mem
    (MvPolynomial.eval v) (MvPolynomial.eval p.rep) c
    (fun m a ha ↦ by
      rw [← hrep, Units.smul_def, ((MvPolynomial.mem_homogeneousSubmodule m a).mp ha).eval_smul])
    (x_mem_homSubmodule n i)
    (isUnit_iff_ne_zero.mpr (by simpa using hpi))
    (isUnit_iff_ne_zero.mpr (by simpa using hi)))

private theorem projPointToScheme_coord_ne_zero {n : ℕ} {v₁ v₂ : Fin (n + 1) → ℂ}
    {hv₁ : v₁ ≠ 0} {hv₂ : v₂ ≠ 0}
    (h : projPointToScheme (Projectivization.mk ℂ v₁ hv₁) =
      projPointToScheme (Projectivization.mk ℂ v₂ hv₂))
    {k : Fin (n + 1)} (hk₂ : v₂ k ≠ 0) : v₁ k ≠ 0 := by
  obtain ⟨i, hi₁⟩ := Function.ne_iff.mp hv₁
  rw [projPointToScheme_mk v₁ hv₁ i hi₁, projPointToScheme_mk v₂ hv₂ k hk₂] at h
  have h' : Spec.map (CommRingCat.ofHom
        (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          (MvPolynomial.eval v₁) (f := MvPolynomial.X i)
          (isUnit_iff_ne_zero.mpr (by simpa using hi₁)))) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          (MvPolynomial.X i) (x_mem_homSubmodule n i) Nat.one_pos =
      Spec.map (CommRingCat.ofHom
        (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          (MvPolynomial.eval v₂) (f := MvPolynomial.X k)
          (isUnit_iff_ne_zero.mpr (by simpa using hk₂)))) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          (MvPolynomial.X k) (x_mem_homSubmodule n k) Nat.one_pos := h
  let x₀ : (Spec (CommRingCat.of ℂ)).carrier := IsLocalRing.closedPoint ℂ
  have himg : (Spec.map (CommRingCat.ofHom
        (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          (MvPolynomial.eval v₁) (f := MvPolynomial.X i)
          (isUnit_iff_ne_zero.mpr (by simpa using hi₁))))).base x₀ ∈
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.X i) (x_mem_homSubmodule n i) Nat.one_pos ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.X k) := by
    change (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      (MvPolynomial.X i) (x_mem_homSubmodule n i) Nat.one_pos).base
      ((Spec.map (CommRingCat.ofHom
        (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          (MvPolynomial.eval v₁) (f := MvPolynomial.X i)
          (isUnit_iff_ne_zero.mpr (by simpa using hi₁))))).base x₀) ∈
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.X k)
    have hcomp := congrArg (fun f ↦ f.base x₀) h'
    simp only [Scheme.Hom.comp_apply] at hcomp
    rw [hcomp]
    exact (Proj.opensRange_awayι _ (MvPolynomial.X k) (x_mem_homSubmodule n k)
      Nat.one_pos) ▸ ⟨(Spec.map (CommRingCat.ofHom
        (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          (MvPolynomial.eval v₂) (f := MvPolynomial.X k)
          (isUnit_iff_ne_zero.mpr (by simpa using hk₂))))).base x₀, rfl⟩
  rw [Proj.awayι_preimage_basicOpen (g_deg := x_mem_homSubmodule n k) (hm' := Nat.one_pos)] at himg
  have hne : (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      (MvPolynomial.eval v₁) (f := MvPolynomial.X i)
      (isUnit_iff_ne_zero.mpr (by simpa using hi₁)))
      (Away.isLocalizationElem (x_mem_homSubmodule n i) (x_mem_homSubmodule n k)) ≠ 0 := by
    intro hz
    have hmem : (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.eval v₁) (f := MvPolynomial.X i)
        (isUnit_iff_ne_zero.mpr (by simpa using hi₁)))
        (Away.isLocalizationElem (x_mem_homSubmodule n i) (x_mem_homSubmodule n k)) ∉
        (IsLocalRing.closedPoint ℂ).asIdeal := himg
    rw [hz] at hmem
    exact hmem (Ideal.zero_mem _)
  rw [Away.isLocalizationElem, Away.lift_mk] at hne
  intro hvk
  apply hne
  simp [hvk]

/-- `projPointToScheme` is injective: distinct projective points define distinct `Spec ℂ`-points
of `ℙⁿ_ℂ`. -/
theorem projPointToScheme_injective {n : ℕ} :
    Function.Injective (projPointToScheme (n := n)) := by
  intro p₁ p₂ h
  let v₁ := p₁.rep; have hv₁ : v₁ ≠ 0 := p₁.rep_ne_zero
  let v₂ := p₂.rep; have hv₂ : v₂ ≠ 0 := p₂.rep_ne_zero
  rw [← p₁.mk_rep, ← p₂.mk_rep] at h ⊢
  obtain ⟨k, hk₂⟩ := Function.ne_iff.mp hv₂
  have hk₁ : v₁ k ≠ 0 := projPointToScheme_coord_ne_zero h hk₂
  rw [projPointToScheme_mk v₁ hv₁ k hk₁, projPointToScheme_mk v₂ hv₂ k hk₂] at h
  have hspec : Spec.map (CommRingCat.ofHom
      (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.eval v₁) (f := MvPolynomial.X k)
        (isUnit_iff_ne_zero.mpr (by simpa using hk₁)))) =
      Spec.map (CommRingCat.ofHom
      (Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.eval v₂) (f := MvPolynomial.X k)
        (isUnit_iff_ne_zero.mpr (by simpa using hk₂)))) :=
    (cancel_mono (AlgebraicGeometry.coordAwayι ℂ (Fin (n + 1)) k)).mp h
  have hring := Spec.map_injective hspec
  refine (Projectivization.mk_eq_mk_iff ℂ v₁ v₂ hv₁ hv₂).mpr
    ⟨Units.mk0 (v₁ k / v₂ k) (div_ne_zero hk₁ hk₂), funext fun j ↦ ?_⟩
  let A := Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X k)
  have heval := congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of ℂ ↦
    f.hom (Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      (x_mem_homSubmodule n k) 1 (MvPolynomial.X j)
      (by simpa using x_mem_homSubmodule n j))) hring
  change Away.lift _ (MvPolynomial.eval v₁) _ _ = Away.lift _ (MvPolynomial.eval v₂) _ _ at heval
  rw [Away.lift_mk, Away.lift_mk] at heval
  simp only [pow_one, Units.val_inv_eq_inv_val, MvPolynomial.eval_X] at heval
  have hratio : v₁ j / v₁ k = v₂ j / v₂ k := by simpa [div_eq_mul_inv] using heval
  simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
  calc
    v₁ k / v₂ k * v₂ j = v₁ k * (v₂ j / v₂ k) := by ring
    _ = v₁ k * (v₁ j / v₁ k) := by rw [hratio]
    _ = v₁ j := mul_div_cancel₀ _ hk₁

/-- Helper to construct a `P2Point` from a `Fin 3 → ℂ` vector and nonzero coordinate proof. -/
def mkP2 (v : Fin 3 → ℂ) (hv : v ≠ 0) : P2Point := Projectivization.mk ℂ v hv

theorem mkP2_def (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    mkP2 v hv = Projectivization.mk ℂ v hv := by rfl

/-- Helper to construct a `P1Point` from a `Fin 2 → ℂ` vector and nonzero proof. -/
def mkP1 (v : Fin 2 → ℂ) (hv : v ≠ 0) : P1Point := Projectivization.mk ℂ v hv

theorem mkP1_def (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    mkP1 v hv = Projectivization.mk ℂ v hv := by rfl

/-- Helper to construct a `P5Point` from a `Fin 6 → ℂ` vector and nonzero proof. -/
def mkP5 (v : Fin 6 → ℂ) (hv : v ≠ 0) : P5Point := Projectivization.mk ℂ v hv

theorem mkP5_def (v : Fin 6 → ℂ) (hv : v ≠ 0) :
    mkP5 v hv = Projectivization.mk ℂ v hv := by rfl

@[simp]
theorem mkP2_eq_mkP2_iff {v₁ v₂ : Fin 3 → ℂ} {hv₁ : v₁ ≠ 0} {hv₂ : v₂ ≠ 0} :
    mkP2 v₁ hv₁ = mkP2 v₂ hv₂ ↔ ∃ c : ℂ, c ≠ 0 ∧ v₁ = c • v₂ := by
  rw [mkP2_def, mkP2_def, Projectivization.mk_eq_mk_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, u.ne_zero, hu.symm⟩, fun ⟨c, hc, h⟩ ↦ ⟨Units.mk0 c hc, h.symm⟩⟩

@[simp]
theorem mkP1_eq_mkP1_iff {v₁ v₂ : Fin 2 → ℂ} {hv₁ : v₁ ≠ 0} {hv₂ : v₂ ≠ 0} :
    mkP1 v₁ hv₁ = mkP1 v₂ hv₂ ↔ ∃ c : ℂ, c ≠ 0 ∧ v₁ = c • v₂ := by
  rw [mkP1_def, mkP1_def, Projectivization.mk_eq_mk_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, u.ne_zero, hu.symm⟩, fun ⟨c, hc, h⟩ ↦ ⟨Units.mk0 c hc, h.symm⟩⟩

@[simp]
theorem mkP5_eq_mkP5_iff {v₁ v₂ : Fin 6 → ℂ} {hv₁ : v₁ ≠ 0} {hv₂ : v₂ ≠ 0} :
    mkP5 v₁ hv₁ = mkP5 v₂ hv₂ ↔ ∃ c : ℂ, c ≠ 0 ∧ v₁ = c • v₂ := by
  rw [mkP5_def, mkP5_def, Projectivization.mk_eq_mk_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, u.ne_zero, hu.symm⟩, fun ⟨c, hc, h⟩ ↦ ⟨Units.mk0 c hc, h.symm⟩⟩

/-- Cross-multiplication criterion for equality of two points in `ℙ¹_ℂ`. -/
theorem mkP1_eq_iff_cross {v₁ v₂ : Fin 2 → ℂ} {hv₁ : v₁ ≠ 0} {hv₂ : v₂ ≠ 0} :
    mkP1 v₁ hv₁ = mkP1 v₂ hv₂ ↔ v₁ 0 * v₂ 1 = v₁ 1 * v₂ 0 := by
  rw [mkP1_eq_mkP1_iff]
  constructor
  · rintro ⟨c, -, h⟩
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1; rw [h0, h1]; ring
  · intro hcross
    by_cases h20 : v₂ 0 = 0
    · have h21 : v₂ 1 ≠ 0 := fun h21 ↦ hv₂ (funext fun i ↦ by fin_cases i <;> assumption)
      rw [h20, mul_zero] at hcross
      have h10 : v₁ 0 = 0 := (mul_eq_zero.mp hcross).resolve_right h21
      have h11 : v₁ 1 ≠ 0 := fun h11 ↦ hv₁ (funext fun i ↦ by fin_cases i <;> assumption)
      refine ⟨v₁ 1 / v₂ 1, div_ne_zero h11 h21, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [h10, h20]
      · simp [div_mul_cancel₀ _ h21]
    · refine ⟨v₁ 0 / v₂ 0, div_ne_zero (fun h10 ↦ by
        rw [h10, zero_mul] at hcross
        exact h20 ((mul_eq_zero.mp hcross.symm).resolve_left
          (fun h11 ↦ hv₁ (funext fun i ↦ by fin_cases i <;> assumption)))) h20,
        funext fun i ↦ ?_⟩
      fin_cases i
      · simp [div_mul_cancel₀ _ h20]
      · change v₁ 1 = v₁ 0 / v₂ 0 * v₂ 1
        rw [div_mul_eq_mul_div, hcross, mul_div_cancel_right₀ _ h20]

/-- The base point `A = [1 : 0 : 0] ∈ ℙ²_ℂ`. -/
def pointA : P2Point := mkP2 ![1, 0, 0] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)

theorem pointA_def : pointA = mkP2 ![1, 0, 0] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩) := by rfl

/-- The base point `B = [0 : 1 : 0] ∈ ℙ²_ℂ`. -/
def pointB : P2Point := mkP2 ![0, 1, 0] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩)

theorem pointB_def : pointB = mkP2 ![0, 1, 0] (Function.ne_iff.mpr ⟨1, one_ne_zero⟩) := by rfl

/-- The base point `C = [0 : 0 : 1] ∈ ℙ²_ℂ`. -/
def pointC : P2Point := mkP2 ![0, 0, 1] (Function.ne_iff.mpr ⟨2, one_ne_zero⟩)

theorem pointC_def : pointC = mkP2 ![0, 0, 1] (Function.ne_iff.mpr ⟨2, one_ne_zero⟩) := by rfl

/-- The auxiliary point `D = [1 : 1 : 1] ∈ ℙ²_ℂ` determining the tangent direction `l = AD`. -/
def pointD : P2Point := mkP2 ![1, 1, 1] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)

theorem pointD_def : pointD = mkP2 ![1, 1, 1] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩) := by rfl

theorem pointA_ne_pointB : pointA ≠ pointB := by
  intro h; rw [pointA_def, pointB_def] at h
  obtain ⟨c, -, hc⟩ := mkP2_eq_mkP2_iff.mp h; have h0 := congrFun hc 0; simp at h0

theorem pointA_ne_pointC : pointA ≠ pointC := by
  intro h; rw [pointA_def, pointC_def] at h
  obtain ⟨c, -, hc⟩ := mkP2_eq_mkP2_iff.mp h; have h0 := congrFun hc 0; simp at h0

theorem pointB_ne_pointC : pointB ≠ pointC := by
  intro h; rw [pointB_def, pointC_def] at h
  obtain ⟨c, -, hc⟩ := mkP2_eq_mkP2_iff.mp h; have h1 := congrFun hc 1; simp at h1

theorem pointA_ne_pointD : pointA ≠ pointD := by
  intro h; rw [pointA_def, pointD_def] at h
  obtain ⟨c, -, hc⟩ := mkP2_eq_mkP2_iff.mp h
  have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp at h0 h1
  exact one_ne_zero (h0.trans h1.symm)

theorem pointB_ne_pointD : pointB ≠ pointD := by
  intro h; rw [pointB_def, pointD_def] at h
  obtain ⟨c, -, hc⟩ := mkP2_eq_mkP2_iff.mp h
  have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp at h0 h1
  exact one_ne_zero (h1.trans h0.symm)

theorem pointC_ne_pointD : pointC ≠ pointD := by
  intro h; rw [pointC_def, pointD_def] at h
  obtain ⟨c, -, hc⟩ := mkP2_eq_mkP2_iff.mp h
  have h0 := congrFun hc 0; have h2 := congrFun hc 2; simp at h0 h2
  exact one_ne_zero (h2.trans h0.symm)

/-- Homogeneous linear form `X₀` cutting out `lineBC`. -/
def polyLineBC : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0

/-- Homogeneous linear form `X₁` cutting out `lineAC`. -/
def polyLineAC : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1

/-- Homogeneous linear form `X₂` cutting out `lineAB`. -/
def polyLineAB : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2

/-- Homogeneous linear form `X₁ - X₂` cutting out `lineAD`. -/
def polyLineAD : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1 - MvPolynomial.X 2

theorem isHomogeneous_polyLineBC : polyLineBC.IsHomogeneous 1 := isHomogeneous_X ℂ 0
theorem isHomogeneous_polyLineAC : polyLineAC.IsHomogeneous 1 := isHomogeneous_X ℂ 1
theorem isHomogeneous_polyLineAB : polyLineAB.IsHomogeneous 1 := isHomogeneous_X ℂ 2
theorem isHomogeneous_polyLineAD : polyLineAD.IsHomogeneous 1 :=
  (isHomogeneous_X ℂ 1).sub (isHomogeneous_X ℂ 2)

/-- The line `BC = {X₀ = 0} ⊂ ℙ²_ℂ`. -/
def lineBC : Set P2Point := TauCeti.complexProjectiveZeroLocus ![polyLineBC]

/-- The line `AC = {X₁ = 0} ⊂ ℙ²_ℂ`. -/
def lineAC : Set P2Point := TauCeti.complexProjectiveZeroLocus ![polyLineAC]

/-- The line `AB = {X₂ = 0} ⊂ ℙ²_ℂ`. -/
def lineAB : Set P2Point := TauCeti.complexProjectiveZeroLocus ![polyLineAB]

/-- The tangent line `AD = {X₁ = X₂} ⊂ ℙ²_ℂ`. -/
def lineAD : Set P2Point := TauCeti.complexProjectiveZeroLocus ![polyLineAD]

@[simp, grind =]
theorem mkP2_mem_lineBC_iff (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    mkP2 v hv ∈ lineBC ↔ v 0 = 0 := by
  rw [lineBC, mkP2_def, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![polyLineBC])
    (d := fun _ ↦ 1) (fun i ↦ by fin_cases i; exact isHomogeneous_polyLineBC)]
  simp [polyLineBC]

@[simp, grind =]
theorem mkP2_mem_lineAC_iff (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    mkP2 v hv ∈ lineAC ↔ v 1 = 0 := by
  rw [lineAC, mkP2_def, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![polyLineAC])
    (d := fun _ ↦ 1) (fun i ↦ by fin_cases i; exact isHomogeneous_polyLineAC)]
  simp [polyLineAC]

@[simp, grind =]
theorem mkP2_mem_lineAB_iff (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    mkP2 v hv ∈ lineAB ↔ v 2 = 0 := by
  rw [lineAB, mkP2_def, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![polyLineAB])
    (d := fun _ ↦ 1) (fun i ↦ by fin_cases i; exact isHomogeneous_polyLineAB)]
  simp [polyLineAB]

@[simp, grind =]
theorem mkP2_mem_lineAD_iff (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    mkP2 v hv ∈ lineAD ↔ v 1 = v 2 := by
  rw [lineAD, mkP2_def, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![polyLineAD])
    (d := fun _ ↦ 1) (fun i ↦ by fin_cases i; exact isHomogeneous_polyLineAD)]
  simp [polyLineAD, sub_eq_zero]

theorem pointA_mem_lineAB : pointA ∈ lineAB := by simp [pointA_def]
theorem pointB_mem_lineAB : pointB ∈ lineAB := by simp [pointB_def]
theorem pointA_mem_lineAC : pointA ∈ lineAC := by simp [pointA_def]
theorem pointC_mem_lineAC : pointC ∈ lineAC := by simp [pointC_def]
theorem pointB_mem_lineBC : pointB ∈ lineBC := by simp [pointB_def]
theorem pointC_mem_lineBC : pointC ∈ lineBC := by simp [pointC_def]
theorem pointA_mem_lineAD : pointA ∈ lineAD := by simp [pointA_def]
theorem pointD_mem_lineAD : pointD ∈ lineAD := by simp [pointD_def]
theorem pointB_notMem_lineAD : pointB ∉ lineAD := by simp [pointB_def]
theorem pointC_notMem_lineAD : pointC ∉ lineAD := by simp [pointC_def]

/-- Characterization of `pointA` by vanishing of `v 1` and `v 2`. -/
theorem mkP2_eq_pointA_of_zero {v : Fin 3 → ℂ} (hv : v ≠ 0) (h1 : v 1 = 0) (h2 : v 2 = 0) :
    mkP2 v hv = pointA := by
  rw [pointA_def, mkP2_eq_mkP2_iff]
  exact ⟨v 0, fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption),
    funext fun i ↦ by fin_cases i <;> simp [h1, h2]⟩

/-- Characterization of `pointB` by vanishing of `v 0` and `v 2`. -/
theorem mkP2_eq_pointB_of_zero {v : Fin 3 → ℂ} (hv : v ≠ 0) (h0 : v 0 = 0) (h2 : v 2 = 0) :
    mkP2 v hv = pointB := by
  rw [pointB_def, mkP2_eq_mkP2_iff]
  exact ⟨v 1, fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption),
    funext fun i ↦ by fin_cases i <;> simp [h0, h2]⟩

/-- Characterization of `pointC` by vanishing of `v 0` and `v 1`. -/
theorem mkP2_eq_pointC_of_zero {v : Fin 3 → ℂ} (hv : v ≠ 0) (h0 : v 0 = 0) (h1 : v 1 = 0) :
    mkP2 v hv = pointC := by
  rw [pointC_def, mkP2_eq_mkP2_iff]
  exact ⟨v 2, fun h2 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption),
    funext fun i ↦ by fin_cases i <;> simp [h0, h1]⟩

/-- The open moduli locus `ℂ = ℙ² \ (AB ∪ AC ∪ BC ∪ AD)`. -/
def OpenModuliConicC : Set P2Point :=
  {P | P ∉ lineAB ∧ P ∉ lineAC ∧ P ∉ lineBC ∧ P ∉ lineAD}

theorem openModuliConicC_def :
    OpenModuliConicC = {P | P ∉ lineAB ∧ P ∉ lineAC ∧ P ∉ lineBC ∧ P ∉ lineAD} := by rfl

@[simp, grind =]
theorem mkP2_mem_openModuliConicC_iff (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    mkP2 v hv ∈ OpenModuliConicC ↔ v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ v 2 ≠ 0 ∧ v 1 ≠ v 2 := by
  simp only [openModuliConicC_def, Set.mem_ofPred_eq, mkP2_mem_lineAB_iff, mkP2_mem_lineAC_iff,
    mkP2_mem_lineBC_iff, mkP2_mem_lineAD_iff]
  tauto

/-- Coordinate ring `ℂ[x₁±¹, x₂±¹, (x₂ - x₁)⁻¹]` of the affine open moduli scheme `ℂ`. -/
abbrev openModuliConicCRing : Type :=
  Localization.Away
    ((MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)) :
      MvPolynomial (Fin 2) ℂ)

/-- Affine open scheme `Spec ℂ[x₁±¹, x₂±¹, (x₂ - x₁)⁻¹]` realizing `ℂ ⊂ ℙ²_ℂ`. -/
def openModuliConicCScheme : Scheme.{0} :=
  Spec (.of openModuliConicCRing)

theorem openModuliConicCScheme_def :
    openModuliConicCScheme = Spec (.of openModuliConicCRing) := by rfl

/-- Defining homogeneous quadratic polynomial `X₁ X₂ + a (X₀ X₁ - X₀ X₂)` of the conic `C_a`. -/
def conicPoly (a : ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 1 * MvPolynomial.X 2 + C a * (MvPolynomial.X 0 * MvPolynomial.X 1 -
    MvPolynomial.X 0 * MvPolynomial.X 2)

theorem conicPoly_def (a : ℂ) :
    conicPoly a =
      MvPolynomial.X 1 * MvPolynomial.X 2 + C a * (MvPolynomial.X 0 * MvPolynomial.X 1 -
        MvPolynomial.X 0 * MvPolynomial.X 2) := by rfl

theorem isHomogeneous_conicPoly (a : ℂ) : (conicPoly a).IsHomogeneous 2 := by
  rw [conicPoly_def]
  have h1 : (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 :=
    (isHomogeneous_X ℂ 1).mul (isHomogeneous_X ℂ 2)
  have h2 : (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 :=
    ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).sub
      ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 2))
  have h3 : (C a * (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 2) :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 := by
    simpa using (isHomogeneous_C (Fin 3) a).mul h2
  exact h1.add h3

/-- Symmetric `3 × 3` matrix associated to the quadratic form `conicPoly a`. -/
def conicMatrix (a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, a / 2, -a / 2; a / 2, 0, 1 / 2; -a / 2, 1 / 2, 0]

theorem conicMatrix_def (a : ℂ) :
    conicMatrix a = !![0, a / 2, -a / 2; a / 2, 0, 1 / 2; -a / 2, 1 / 2, 0] := by rfl

theorem conicMatrix_isSymm (a : ℂ) : (conicMatrix a).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conicMatrix_def]

theorem quadraticForm_conicMatrix (a : ℂ) (v : Fin 3 → ℂ) :
    (∑ i : Fin 3, ∑ j : Fin 3, v i * conicMatrix a i j * v j) = eval v (conicPoly a) := by
  simp only [Fin.sum_univ_three, conicMatrix_def, conicPoly_def, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
    Matrix.tail_cons, Matrix.vecHead, eval_add, eval_mul, eval_C, eval_X, eval_sub]
  ring

theorem det_conicMatrix (a : ℂ) : (conicMatrix a).det = -a ^ 2 / 4 := by
  rw [conicMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.tail_cons, Matrix.vecHead]
  ring

/-- Smoothness criterion via the symmetric matrix determinant: `det (conicMatrix a) ≠ 0 ↔ a ≠ 0`. -/
theorem isUnit_det_conicMatrix_iff (a : ℂ) : IsUnit (conicMatrix a).det ↔ a ≠ 0 := by
  rw [det_conicMatrix, isUnit_iff_ne_zero, ne_eq, div_eq_zero_iff]
  simp

/-- Jacobian singularity condition for `p : MvPolynomial σ R` at `v : σ → R`:
`p` and all of its partial derivatives vanish at `v`. -/
def isSingularAt {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) (v : σ → R) : Prop :=
  MvPolynomial.eval v p = 0 ∧ ∀ i, MvPolynomial.eval v (MvPolynomial.pderiv i p) = 0

theorem isSingularAt_def {σ R : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) (v : σ → R) :
    isSingularAt p v =
      (MvPolynomial.eval v p = 0 ∧ ∀ i, MvPolynomial.eval v (MvPolynomial.pderiv i p) = 0) := by
  rfl

theorem isSingularAt_iff {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {v : σ → R} :
    isSingularAt p v ↔
      MvPolynomial.eval v p = 0 ∧ ∀ i, MvPolynomial.eval v (MvPolynomial.pderiv i p) = 0 := by
  rfl

theorem isSingularAt_fin3_iff {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin 3) R} {v : Fin 3 → R} :
    isSingularAt p v ↔
      MvPolynomial.eval v p = 0 ∧
        MvPolynomial.eval v (MvPolynomial.pderiv 0 p) = 0 ∧
        MvPolynomial.eval v (MvPolynomial.pderiv 1 p) = 0 ∧
        MvPolynomial.eval v (MvPolynomial.pderiv 2 p) = 0 := by
  rw [isSingularAt_iff]
  refine ⟨fun ⟨hp, h⟩ ↦ ⟨hp, h 0, h 1, h 2⟩, fun ⟨hp, h0, h1, h2⟩ ↦ ⟨hp, fun i ↦ ?_⟩⟩
  fin_cases i <;> assumption

/-- Jacobian smoothness criterion on `ℙ²_ℂ`: `conicPoly a` has no singular points in `ℂ³ \ {0}`
if and only if `a ≠ 0`. -/
theorem conicPoly_nonSingular_iff (a : ℂ) :
    (∀ v : Fin 3 → ℂ, v ≠ 0 → ¬ isSingularAt (conicPoly a) v) ↔ a ≠ 0 := by
  constructor
  · intro h ha
    apply h ![1, 0, 0] (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)
    rw [isSingularAt_iff]
    refine ⟨by simp [conicPoly_def, ha], fun i ↦ ?_⟩
    fin_cases i <;> simp [conicPoly_def, ha, pderiv_X]
  · intro ha v hv hsing
    rw [isSingularAt_iff] at hsing
    have h0 := hsing.2 0; have h1 := hsing.2 1; have h2 := hsing.2 2
    simp only [conicPoly_def, map_add, map_sub, pderiv_mul, pderiv_C, pderiv_X,
      Pi.single_apply, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, zero_mul, zero_add, add_zero,
      sub_zero, zero_sub, eval_mul, eval_C, eval_X, map_one, eval_neg]
      at h0 h1 h2
    have hv12 : v 1 = v 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h0)).resolve_left ha)
    have hv2 : v 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination h1 + h2 - hv12)).resolve_left two_ne_zero
    have hv1 : v 1 = 0 := hv12.trans hv2
    have hv0 : v 0 = 0 := by
      have h1' : a * v 0 = 0 := by linear_combination h1 - hv2
      exact (mul_eq_zero.mp h1').resolve_left ha
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)

/-- A smooth marked conic `(C; A, B, C, P, l)` in normal form: a smooth conic `C_a` (`a ∈ ℂ*`)
passing through `A, B, C` with tangent line `AD` at `A` and a marked point `P ∈ C_a \ {A, B, C}`. -/
structure MarkedConic where
  /-- Parameter `a ∈ ℂ*` in the defining equation `X₁ X₂ + a(X₀ X₁ - X₀ X₂) = 0`. -/
  param : ℂˣ
  /-- The marked point `P ∈ C_a \ {A, B, C}`. -/
  markedPoint : P2Point
  /-- Incidence condition `P ∈ C_a`. -/
  on_conic : markedPoint ∈ TauCeti.complexProjectiveZeroLocus ![conicPoly param]
  /-- `P ≠ A`. -/
  ne_A : markedPoint ≠ pointA
  /-- `P ≠ B`. -/
  ne_B : markedPoint ≠ pointB
  /-- `P ≠ C`. -/
  ne_C : markedPoint ≠ pointC

@[ext]
theorem MarkedConic.ext {M₁ M₂ : MarkedConic} (hp : M₁.param = M₂.param)
    (hm : M₁.markedPoint = M₂.markedPoint) : M₁ = M₂ := by
  cases M₁; cases M₂; simp only [mk.injEq]; exact ⟨hp, hm⟩

theorem conicPoly_passes_ABC (a : ℂ) :
    pointA ∈ TauCeti.complexProjectiveZeroLocus ![conicPoly a] ∧
      pointB ∈ TauCeti.complexProjectiveZeroLocus ![conicPoly a] ∧
      pointC ∈ TauCeti.complexProjectiveZeroLocus ![conicPoly a] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pointA_def, mkP2_def, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![conicPoly a])
      (d := fun _ ↦ 2) (fun i ↦ by fin_cases i; exact isHomogeneous_conicPoly a)]
    intro i; fin_cases i; simp [conicPoly_def]
  · rw [pointB_def, mkP2_def, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![conicPoly a])
      (d := fun _ ↦ 2) (fun i ↦ by fin_cases i; exact isHomogeneous_conicPoly a)]
    intro i; fin_cases i; simp [conicPoly_def]
  · rw [pointC_def, mkP2_def, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![conicPoly a])
      (d := fun _ ↦ 2) (fun i ↦ by fin_cases i; exact isHomogeneous_conicPoly a)]
    intro i; fin_cases i; simp [conicPoly_def]

/-- Homogeneous rational parametrization `ℙ¹_ℂ → C_a ⊂ ℙ²_ℂ` sending
`[s₀ : s₁] ↦ [s₀ s₁ : a s₁ (s₀ - s₁) : a s₀ (s₀ - s₁)]`. -/
def conicParamHom (a : ℂˣ) (s : P1Point) : P2Point :=
  let v := s.rep
  mkP2 ![v 0 * v 1, (a : ℂ) * v 1 * (v 0 - v 1), (a : ℂ) * v 0 * (v 0 - v 1)] (by
    intro h0
    have hA : v 0 * v 1 = 0 := congrFun h0 0
    have hB : (a : ℂ) * v 1 * (v 0 - v 1) = 0 := congrFun h0 1
    have hC : (a : ℂ) * v 0 * (v 0 - v 1) = 0 := congrFun h0 2
    rcases mul_eq_zero.mp hA with hv0 | hv1
    · have hv1 : v 1 ≠ 0 := fun h ↦ s.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hv0, zero_sub, mul_neg, neg_eq_zero] at hB
      exact a.ne_zero ((mul_eq_zero.mp ((mul_eq_zero.mp hB).resolve_right hv1)).resolve_right hv1)
    · have hv0 : v 0 ≠ 0 := fun h ↦ s.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hv1, sub_zero] at hC
      exact a.ne_zero ((mul_eq_zero.mp ((mul_eq_zero.mp hC).resolve_right hv0)).resolve_right hv0))

theorem conicParamHom_mem (a : ℂˣ) (s : P1Point) :
    conicParamHom a s ∈ TauCeti.complexProjectiveZeroLocus ![conicPoly a] := by
  rw [conicParamHom, mkP2_def, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![conicPoly a])
    (d := fun _ ↦ 2) (fun i ↦ by fin_cases i; exact isHomogeneous_conicPoly a)]
  intro i; fin_cases i
  change eval ![s.rep 0 * s.rep 1, (a : ℂ) * s.rep 1 * (s.rep 0 - s.rep 1),
    (a : ℂ) * s.rep 0 * (s.rep 0 - s.rep 1)] (conicPoly a) = 0
  simp only [conicPoly_def, eval_add, eval_mul, eval_X, eval_C, eval_sub,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Affine parametrization `γ(s) = (a(s - 1)/s, a(s - 1))` of `C_a` in the chart `X₀ = 1`. -/
def conicParamAffine (a : ℂˣ) (s : ℂ) : ℂ × ℂ :=
  ((a : ℂ) * (s - 1) / s, (a : ℂ) * (s - 1))

theorem conicParamAffine_def (a : ℂˣ) (s : ℂ) :
    conicParamAffine a s = ((a : ℂ) * (s - 1) / s, (a : ℂ) * (s - 1)) := by rfl

theorem conicParamAffine_one (a : ℂˣ) : conicParamAffine a 1 = (0, 0) := by
  simp [conicParamAffine_def]

/-- Tangent vector computation `γ'(1) = (a, a)` along `conicParamAffine`. -/
theorem hasDerivAt_conicParamAffine (a : ℂˣ) :
    HasDerivAt (conicParamAffine a) ((a : ℂ), (a : ℂ)) 1 := by
  have hnum : HasDerivAt (fun s : ℂ ↦ (a : ℂ) * (s - 1)) (a : ℂ) 1 := by
    simpa using ((hasDerivAt_id' (1 : ℂ)).sub_const 1).const_mul (a : ℂ)
  have hdiv : HasDerivAt (fun s : ℂ ↦ (a : ℂ) * (s - 1) / s) (a : ℂ) 1 := by
    convert hnum.div (hasDerivAt_id' (1 : ℂ)) one_ne_zero using 1
    ring
  exact hdiv.prodMk hnum

/-- General linear group `GL₃(ℂ)` acting on `ℙ²_ℂ`. -/
abbrev GL3 : Type := LinearMap.GeneralLinearGroup ℂ (Fin 3 → ℂ)

/-- Projective linear group `PGL₃(ℂ) = GL₃(ℂ) / Z(GL₃(ℂ))`. -/
abbrev PGL3 : Type := GL3 ⧸ Subgroup.center GL3

/-- Any `g ∈ GL₃(ℂ)` fixing `A, B, C` and preserving the tangent line `AD` at `A` has diagonal
form `diag(c, d, d)` for some `c, d ∈ ℂ*`. -/
theorem gl3_stabilizer_ABC_lineAD (g : GL3) (hA : g • pointA = pointA)
    (hB : g • pointB = pointB) (hC : g • pointC = pointC)
    (hAD : ∀ P ∈ lineAD, g • P ∈ lineAD) :
    ∃ c d : ℂˣ, ∀ v : Fin 3 → ℂ, g • v = ![c * v 0, d * v 1, d * v 2] := by
  obtain ⟨u0, hu0⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
    (by simpa [pointA_def, mkP2_def, Projectivization.smul_mk] using hA)
  obtain ⟨u1, hu1⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
    (by simpa [pointB_def, mkP2_def, Projectivization.smul_mk] using hB)
  obtain ⟨u2, hu2⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
    (by simpa [pointC_def, mkP2_def, Projectivization.smul_mk] using hC)
  have hD_mem : g • pointD ∈ lineAD := hAD pointD pointD_mem_lineAD
  rw [pointD_def, mkP2_def, Projectivization.smul_mk] at hD_mem
  have hg_apply : ∀ v : Fin 3 → ℂ, g • v = ![(u0 : ℂ) * v 0, (u1 : ℂ) * v 1, (u2 : ℂ) * v 2] := by
    intro v
    have hv : v = v 0 • (![1, 0, 0] : Fin 3 → ℂ) + v 1 • (![0, 1, 0] : Fin 3 → ℂ) +
        v 2 • (![0, 0, 1] : Fin 3 → ℂ) := by
      ext i; fin_cases i <;> simp
    change g.1 v = _
    conv_lhs => rw [hv]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    change v 0 • (g • (![1, 0, 0] : Fin 3 → ℂ)) + v 1 • (g • (![0, 1, 0] : Fin 3 → ℂ)) +
      v 2 • (g • (![0, 0, 1] : Fin 3 → ℂ)) = _
    rw [← hu0, ← hu1, ← hu2]
    ext i; fin_cases i <;> simp [Units.smul_def, smul_eq_mul] <;> ring
  have hc12 : (u1 : ℂ) = (u2 : ℂ) := by
    have hmem := (mkP2_mem_lineAD_iff (g • ![1, 1, 1]) _).mp hD_mem
    rw [hg_apply ![1, 1, 1]] at hmem; simpa using hmem
  exact ⟨u0, u1, fun v ↦ by rw [hg_apply v, hc12]⟩

/-- Rigidity in `PGL₃(ℂ)`: an automorphism fixing `A, B, C` and `D = [1:1:1]` (the tangent
vector `(1, 1) ∈ T_A ℙ²`) acts trivially on `ℙ²_ℂ` and equals `1` in `PGL₃(ℂ)`. -/
theorem pgl3_rigidity_fixing_ABC_tangentVec (g : GL3) (hA : g • pointA = pointA)
    (hB : g • pointB = pointB) (hC : g • pointC = pointC) (hD : g • pointD = pointD) :
    (QuotientGroup.mk g : PGL3) = 1 ∧ ∀ P : P2Point, g • P = P := by
  obtain ⟨u0, hu0⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
    (by simpa [pointA_def, mkP2_def, Projectivization.smul_mk] using hA)
  obtain ⟨u1, hu1⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
    (by simpa [pointB_def, mkP2_def, Projectivization.smul_mk] using hB)
  obtain ⟨u2, hu2⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
    (by simpa [pointC_def, mkP2_def, Projectivization.smul_mk] using hC)
  have hg_diag : ∀ v : Fin 3 → ℂ, g • v = ![(u0 : ℂ) * v 0, (u1 : ℂ) * v 1, (u2 : ℂ) * v 2] := by
    intro v
    have hv : v = v 0 • (![1, 0, 0] : Fin 3 → ℂ) + v 1 • (![0, 1, 0] : Fin 3 → ℂ) +
        v 2 • (![0, 0, 1] : Fin 3 → ℂ) := by
      ext i; fin_cases i <;> simp
    change g.1 v = _
    conv_lhs => rw [hv]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    change v 0 • (g • (![1, 0, 0] : Fin 3 → ℂ)) + v 1 • (g • (![0, 1, 0] : Fin 3 → ℂ)) +
      v 2 • (g • (![0, 0, 1] : Fin 3 → ℂ)) = _
    rw [← hu0, ← hu1, ← hu2]
    ext i; fin_cases i <;> simp [Units.smul_def, smul_eq_mul] <;> ring
  obtain ⟨k, hDk⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
    (by simpa [pointD_def, mkP2_def, Projectivization.smul_mk] using hD)
  have h0 := congrFun hDk 0; have h1 := congrFun hDk 1; have h2 := congrFun hDk 2
  rw [hg_diag ![1, 1, 1]] at h0 h1 h2
  simp only [Fin.isValue, Pi.smul_apply, Units.smul_def, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    mul_one] at h0 h1 h2
  have hu01 : u0 = u1 := Units.ext (h0.symm.trans h1)
  have hu02 : u0 = u2 := Units.ext (h0.symm.trans h2)
  subst hu01; subst hu02
  have hgv_smul : ∀ v : Fin 3 → ℂ, g • v = (u0 : ℂ) • v := fun v ↦ by
    ext j; rw [hg_diag v]; fin_cases j <;> simp [smul_eq_mul]
  have hcenter : g ∈ Subgroup.center GL3 := by
    rw [Subgroup.mem_center_iff]
    intro h; apply Units.ext; apply LinearMap.ext; intro v
    change h.1 (g • v) = g • h.1 v
    rw [hgv_smul v, hgv_smul (h.1 v), map_smul]
  refine ⟨(QuotientGroup.eq_one_iff g).mpr hcenter, fun P ↦ ?_⟩
  let v := P.rep; have hv : v ≠ 0 := P.rep_ne_zero; have hmk : mkP2 v hv = P := P.mk_rep
  rw [← hmk, mkP2_def, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff]
  exact ⟨u0, (hgv_smul v).symm⟩

/-- Rigidity of marked conics under `PGL₃(ℂ)`: any automorphism of `ℙ²_ℂ` fixing `A, B, C`,
preserving `AD`, and preserving a smooth conic `C_a` acts trivially on `ℙ²_ℂ`. -/
theorem markedConic_aut_trivial (a : ℂˣ) (g : GL3) (hA : g • pointA = pointA)
    (hB : g • pointB = pointB) (hC : g • pointC = pointC)
    (hAD : ∀ P ∈ lineAD, g • P ∈ lineAD)
    (hCa : ∀ P ∈ TauCeti.complexProjectiveZeroLocus ![conicPoly a],
      g • P ∈ TauCeti.complexProjectiveZeroLocus ![conicPoly a]) :
    (QuotientGroup.mk g : PGL3) = 1 ∧ ∀ P : P2Point, g • P = P := by
  obtain ⟨c, d, hg⟩ := gl3_stabilizer_ABC_lineAD g hA hB hC hAD
  let P₀ : P2Point := mkP2 ![(2 : ℂ), (a : ℂ), (2 : ℂ) * a] (fun h0 ↦ two_ne_zero (congrFun h0 0))
  have hP₀_mem : P₀ ∈ TauCeti.complexProjectiveZeroLocus ![conicPoly a] := by
    dsimp only [P₀]
    rw [mkP2_def, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![conicPoly a])
      (d := fun _ ↦ 2) (fun i ↦ by fin_cases i; exact isHomogeneous_conicPoly a)]
    intro i; fin_cases i
    change eval ![(2 : ℂ), (a : ℂ), (2 : ℂ) * a] (conicPoly a) = 0
    simp only [conicPoly_def, eval_add, eval_mul, eval_X, eval_C, eval_sub,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  have hgP₀ := hCa P₀ hP₀_mem
  dsimp only [P₀] at hgP₀
  rw [mkP2_def, Projectivization.smul_mk, TauCeti.complexProjectiveZeroLocus_mk_iff
    (p := ![conicPoly a]) (d := fun _ ↦ 2)
    (fun i ↦ by fin_cases i; exact isHomogeneous_conicPoly a)] at hgP₀
  have heval := hgP₀ 0
  change eval (g • ![(2 : ℂ), (a : ℂ), (2 : ℂ) * a]) (conicPoly a) = 0 at heval
  rw [hg] at heval
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, conicPoly_def, eval_add, eval_mul, eval_X, eval_C,
    eval_sub] at heval
  have hfac : (d : ℂ) * ((d : ℂ) - (c : ℂ)) * (2 * (a : ℂ) ^ 2) = 0 := by
    linear_combination heval
  have hdc : (d : ℂ) - (c : ℂ) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 a.ne_zero)))).resolve_left d.ne_zero
  have hcd : c = d := Units.ext (sub_eq_zero.mp hdc).symm
  subst hcd
  exact pgl3_rigidity_fixing_ABC_tangentVec g hA hB hC (by
    rw [pointD_def, mkP2_def, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨c, funext fun j ↦ by
      rw [hg]; fin_cases j <;> simp [Units.smul_def, smul_eq_mul]⟩)

/-- **Lemma 4.2 (`\label{modcon}`):** Canonical bijection between `OpenModuliConicC` and
`MarkedConic` (smooth marked conics `(C; A, B, C, P, l)`). -/
def openModuliConicC_equiv_markedConics : OpenModuliConicC ≃ MarkedConic where
  toFun P :=
    let v := P.1.rep
    have hv : v 0 ≠ 0 ∧ v 1 ≠ 0 ∧ v 2 ≠ 0 ∧ v 1 ≠ v 2 :=
      (mkP2_mem_openModuliConicC_iff v P.1.rep_ne_zero).mp (by
        rw [mkP2_def, P.1.mk_rep]; exact P.2)
    let aVal : ℂ := -(v 1 * v 2) / (v 0 * (v 1 - v 2))
    have haVal : aVal ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hv.2.1 hv.2.2.1))
      (mul_ne_zero hv.1 (sub_ne_zero.mpr hv.2.2.2))
    { param := Units.mk0 aVal haVal
      markedPoint := P.1
      on_conic := by
        rw [← P.1.mk_rep, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![conicPoly _])
          (d := fun _ ↦ 2) (fun i ↦ by fin_cases i; exact isHomogeneous_conicPoly _)]
        intro i; fin_cases i
        change eval v (conicPoly (Units.mk0 aVal haVal)) = 0
        have hden : v 0 * (v 1 - v 2) ≠ 0 := mul_ne_zero hv.1 (sub_ne_zero.mpr hv.2.2.2)
        simp only [conicPoly_def, eval_add, eval_mul, eval_X, eval_C, Units.val_mk0, eval_sub,
          aVal, div_eq_mul_inv]
        calc
          v 1 * v 2 + -(v 1 * v 2) * (v 0 * (v 1 - v 2))⁻¹ * (v 0 * v 1 - v 0 * v 2)
              = v 1 * v 2 - v 1 * v 2 * (v 0 * (v 1 - v 2) * (v 0 * (v 1 - v 2))⁻¹) := by ring
          _ = v 1 * v 2 - v 1 * v 2 * 1 := by rw [mul_inv_cancel₀ hden]
          _ = 0 := by ring
      ne_A := fun hA ↦ P.2.1 (hA ▸ pointA_mem_lineAB)
      ne_B := fun hB ↦ P.2.2.2.1 (hB ▸ pointB_mem_lineBC)
      ne_C := fun hC ↦ P.2.2.2.1 (hC ▸ pointC_mem_lineBC) }
  invFun M :=
    ⟨M.markedPoint, by
      let v := M.markedPoint.rep
      have hv : v ≠ 0 := M.markedPoint.rep_ne_zero
      have hmk : mkP2 v hv = M.markedPoint := M.markedPoint.mk_rep
      rw [← hmk, mkP2_mem_openModuliConicC_iff]
      have hon := M.on_conic
      rw [← hmk, mkP2_def, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![conicPoly M.param])
        (d := fun _ ↦ 2) (fun i ↦ by fin_cases i; exact isHomogeneous_conicPoly M.param)] at hon
      have heq : v 1 * v 2 + (M.param : ℂ) * (v 0 * v 1 - v 0 * v 2) = 0 := by
        simpa [conicPoly_def] using hon 0
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hv0
        have heq' : v 1 * v 2 = 0 := by
          simp only [hv0, zero_mul, sub_self, mul_zero, add_zero] at heq; exact heq
        rcases mul_eq_zero.mp heq' with hv1 | hv2
        · exact M.ne_C (hmk ▸ mkP2_eq_pointC_of_zero hv hv0 hv1)
        · exact M.ne_B (hmk ▸ mkP2_eq_pointB_of_zero hv hv0 hv2)
      · intro hv1
        have heq' : (M.param : ℂ) * (v 0 * v 2) = 0 := by
          simp only [hv1, zero_mul, mul_zero, zero_add, zero_sub, mul_neg] at heq
          linear_combination -heq
        rcases mul_eq_zero.mp ((mul_eq_zero.mp heq').resolve_left M.param.ne_zero) with hv0 | hv2
        · exact M.ne_C (hmk ▸ mkP2_eq_pointC_of_zero hv hv0 hv1)
        · exact M.ne_A (hmk ▸ mkP2_eq_pointA_of_zero hv hv1 hv2)
      · intro hv2
        have heq' : (M.param : ℂ) * (v 0 * v 1) = 0 := by
          simp only [hv2, mul_zero, zero_add, sub_zero] at heq; exact heq
        rcases mul_eq_zero.mp ((mul_eq_zero.mp heq').resolve_left M.param.ne_zero) with hv0 | hv1
        · exact M.ne_B (hmk ▸ mkP2_eq_pointB_of_zero hv hv0 hv2)
        · exact M.ne_A (hmk ▸ mkP2_eq_pointA_of_zero hv hv1 hv2)
      · intro hv12
        have heq' : v 2 * v 2 = 0 := by
          simp only [hv12, sub_self, mul_zero, add_zero] at heq; exact heq
        have hv2 : v 2 = 0 := mul_self_eq_zero.mp heq'
        exact M.ne_A (hmk ▸ mkP2_eq_pointA_of_zero hv (hv12.trans hv2) hv2)⟩
  left_inv P := by ext; rfl
  right_inv M := by
    ext
    · dsimp only
      let v := M.markedPoint.rep
      have hv : v ≠ 0 := M.markedPoint.rep_ne_zero
      have hmk : mkP2 v hv = M.markedPoint := M.markedPoint.mk_rep
      have hon := M.on_conic
      rw [← hmk, mkP2_def, TauCeti.complexProjectiveZeroLocus_mk_iff (p := ![conicPoly M.param])
        (d := fun _ ↦ 2) (fun i ↦ by fin_cases i; exact isHomogeneous_conicPoly M.param)] at hon
      have heq : v 1 * v 2 + (M.param : ℂ) * (v 0 * v 1 - v 0 * v 2) = 0 := by
        simpa [conicPoly_def] using hon 0
      have hv0 : v 0 ≠ 0 := fun h ↦ M.ne_C (by
        by_cases hv1 : v 1 = 0
        · exact hmk ▸ mkP2_eq_pointC_of_zero hv h hv1
        · exfalso
          have heq' : v 1 * v 2 = 0 := by
            simp only [h, zero_mul, sub_self, mul_zero, add_zero] at heq; exact heq
          exact M.ne_B (hmk ▸ mkP2_eq_pointB_of_zero hv h ((mul_eq_zero.mp heq').resolve_left hv1)))
      have hv12 : v 1 ≠ v 2 := fun h12 ↦ by
        have heq' : v 2 * v 2 = 0 := by
          simp only [h12, sub_self, mul_zero, add_zero] at heq; exact heq
        have hv2 : v 2 = 0 := mul_self_eq_zero.mp heq'
        exact M.ne_A (hmk ▸ mkP2_eq_pointA_of_zero hv (h12.trans hv2) hv2)
      simp only [Units.val_mk0]
      change -(v 1 * v 2) / (v 0 * (v 1 - v 2)) = (M.param : ℂ)
      rw [div_eq_iff (mul_ne_zero hv0 (sub_ne_zero.mpr hv12))]
      linear_combination -heq
    · rfl

end

end Papers.arxiv_2511_04561
