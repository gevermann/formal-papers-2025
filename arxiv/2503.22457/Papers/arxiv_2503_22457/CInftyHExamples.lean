module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Kastis, Derek Kitson, "The
   Rigid Unit Mode spectrum for symmetric frameworks", arXiv:2503.22457,
   https://arxiv.org/abs/2503.22457. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2503_22457.TwistedAlmostPeriodic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# $C_{\infty h}$-Symmetric Gain Frameworks, Irrational Rotation Density, and Examples

This module formalizes Section 5.1 (Examples 5.1 and 5.2) of Kastis and Kitson under standard
Lean axioms. For $\Gamma = \mathbb{Z}_2 \times \mathbb{Z}$ acting on $\mathbb{R}^3$ and
$\mathbb{C}^3$ by $xy$-plane reflection and clockwise rotation by an irrational angle
$\vartheta \in 2\pi(\mathbb{R} \setminus \mathbb{Q})$ about the $z$-axis, we construct the
two-loop gain framework $\mathcal{G}_0 = (G_0, m, \varphi, \tau)$ and its dual characters
$\chi_{j,\omega}$, show that $\Omega(\mathcal{G}_0) = \widehat{\Gamma}$ and that the bounded
infinitesimal flex space is infinite-dimensional, determine the joint spectrum and $3$-dimensional
translation space, prove density of the vertex orbit $p(V)$ in the two radius-$2$ circles
$z = \pm 1$, and compute the Euclidean orbit matrices and rotational twisted almost periodic
flexes about the $z$-, $x$-, and $y$-axes.

## Main declarations

- Section 5.1 setup: `CInftyHGroup`, `cInftyHGraph`, `cInftyHGain`, `cInftyHTauReal`, `cInftyHTau`,
  `cInftyHEta`, `cInftyHChar`, `cInftyHChar_bijective`, `infinite_pontryaginDual_cInftyHGroup`.
- Example 5.1: `cInftyHGainFramework`, `cInftyH_orbitMatrix_apply_zero`,
  `cInftyH_orbitMatrix_apply_one`, `cInftyH_rumSpectrum_eq_univ`,
  `cInftyH_not_finite_boundedInfinitesimalFlexSubmodule`, `isPointGroupGeneratingTuple_cInftyH`,
  `jointSpectrum_cInftyHTuple`, `jointSpectralChar_cInftyH_eq`, `jointSpectralPoints_cInftyHTau`,
  `span_cInftyHJointSpectralVecs_eq_translationSubmodule`.
- Orbit placement & density: `cInftyHPlacement`, `cInftyHPlacement_eq_trig`, `twoCircles`,
  `cInftyHPlacement_mem_twoCircles`, `closure_range_cInftyHPlacement_eq_twoCircles`.
- Example 5.2: `cInftyHEuclideanPhi`, `cInftyHEuclideanGainFramework`,
  `cInftyHEuclidean_orbitMatrix_apply`, `ker_cInftyHEuclidean_orbitMatrix_01`,
  `ker_cInftyHEuclidean_orbitMatrix_1Eta`, `ker_cInftyHEuclidean_orbitMatrix_1StarEta`,
  `cInftyHEuclidean_z01_components`, `cInftyHEuclidean_z1Eta_components`,
  `cInftyHEuclidean_z1StarEta_components`, `cInftyHEuclidean_z1EtaRe_isTwistedAPFlex`,
  `cInftyHEuclidean_z1EtaIm_isTwistedAPFlex`.

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`:
- Section 5.1, lines 1288–1306: group, graph, gain, representation, dual.
- Example 5.1 (`\label{Ex:2loopsinfty}`, `\eqref{Ex:2loopsOrbitinf}`), lines 1309–1339: orbit
  matrix, RUM spectrum, infinite-dimensional bounded flex space, joint spectrum, translations.
- Orbit placement $p$ and density on the two radius-$2$ circles, lines 1341–1350.
- Example 5.2, lines 1352–1384: Euclidean functionals, orbit matrix,
  kernels at $\chi_{0,1}, \chi_{1,\eta}, \chi_{1,\bar{\eta}}$, rotational twisted AP flexes.

## Formalization Notes

None.
-/

public section

noncomputable section

open BoundedContinuousFunction Complex Function Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2503_22457

/-! ### Section 5.1: The $C_{\infty h}$ group, two-loop gain graph, representation, and dual -/

/-- The symmetry group $\Gamma = \mathbb{Z}_2 \times \mathbb{Z}$ of a $C_{\infty h}$-symmetric
framework, endowed with the discrete topology. -/
structure CInftyHGroup where
  /-- The $\mathbb{Z}_2$ reflection coordinate. -/
  fst : ZMod 2
  /-- The $\mathbb{Z}$ rotation coordinate. -/
  snd : ℤ
  deriving DecidableEq

/-- Equivalence between `CInftyHGroup` and `ZMod 2 × ℤ`. -/
def cInftyHGroupEquiv : CInftyHGroup ≃ ZMod 2 × ℤ where
  toFun g := (g.fst, g.snd); invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =] theorem cInftyHGroupEquiv_apply (g : CInftyHGroup) :
    cInftyHGroupEquiv g = (g.fst, g.snd) := by rfl
@[simp, grind =] theorem cInftyHGroupEquiv_symm_apply (p : ZMod 2 × ℤ) :
    cInftyHGroupEquiv.symm p = ⟨p.1, p.2⟩ := by rfl

instance instAddCommGroupCInftyHGroup : AddCommGroup CInftyHGroup := cInftyHGroupEquiv.addCommGroup
instance instTopologicalSpaceCInftyHGroup : TopologicalSpace CInftyHGroup := ⊥
instance instDiscreteTopologyCInftyHGroup : DiscreteTopology CInftyHGroup := ⟨rfl⟩
instance instInfiniteCInftyHGroup : Infinite CInftyHGroup :=
  Infinite.of_injective (fun m : ℤ ↦ ⟨0, m⟩) (fun _ _ h ↦ congrArg CInftyHGroup.snd h)

@[ext] theorem CInftyHGroup.ext {a b : CInftyHGroup} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) :
    a = b := by cases a; cases b; cases h1; cases h2; rfl
@[simp, grind =] theorem CInftyHGroup.zero_fst : (0 : CInftyHGroup).fst = 0 := by rfl
@[simp, grind =] theorem CInftyHGroup.zero_snd : (0 : CInftyHGroup).snd = 0 := by rfl
@[simp, grind =] theorem CInftyHGroup.add_fst (a b : CInftyHGroup) :
    (a + b).fst = a.fst + b.fst := by rfl
@[simp, grind =] theorem CInftyHGroup.add_snd (a b : CInftyHGroup) :
    (a + b).snd = a.snd + b.snd := by rfl
@[simp, grind =] theorem CInftyHGroup.neg_fst (a : CInftyHGroup) : (-a).fst = -a.fst := by rfl
@[simp, grind =] theorem CInftyHGroup.neg_snd (a : CInftyHGroup) : (-a).snd = -a.snd := by rfl
@[simp, grind =] theorem CInftyHGroup.sub_fst (a b : CInftyHGroup) :
    (a - b).fst = a.fst - b.fst := by rfl
@[simp, grind =] theorem CInftyHGroup.sub_snd (a b : CInftyHGroup) :
    (a - b).snd = a.snd - b.snd := by rfl

private theorem zmod2_cases_cInftyH (l : ZMod 2) : l = 0 ∨ l = 1 := by
  fin_cases l <;> [exact Or.inl rfl; exact Or.inr rfl]
private theorem zmod2_val_one_cInftyH : (1 : ZMod 2).val = 1 := by decide
private theorem cInftyHGroup_nsmul (n : ℕ) (g : CInftyHGroup) :
    n • g = ⟨n • g.fst, n • g.snd⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ k ih => rw [succ_nsmul, ih, succ_nsmul, succ_nsmul]; ext <;> simp

private theorem cInftyHGroup_ofAdd_decomp (l : ZMod 2) (m : ℤ) :
    Multiplicative.ofAdd (⟨l, m⟩ : CInftyHGroup) =
      Multiplicative.ofAdd (⟨1, 0⟩ : CInftyHGroup) ^ l.val *
      Multiplicative.ofAdd (⟨0, 1⟩ : CInftyHGroup) ^ m := by
  have hz : ∀ g : CInftyHGroup, m • g = ⟨m • g.fst, m • g.snd⟩ := fun g ↦ by
    cases m with
    | ofNat n => simpa using cInftyHGroup_nsmul n g
    | negSucc n =>
      rw [negSucc_zsmul, negSucc_zsmul, negSucc_zsmul, cInftyHGroup_nsmul]; ext <;> simp
  rw [← ofAdd_nsmul, ← ofAdd_zsmul, ← ofAdd_add, cInftyHGroup_nsmul, hz]; congr 1; ext
  · rcases zmod2_cases_cInftyH l with rfl | rfl <;> simp [zmod2_val_one_cInftyH]
  · simp

/-- The single-vertex directed multigraph with loops $e_1 = 0, e_2 = 1$ of Section 5.1. -/
def cInftyHGraph : DirectedMultigraph Unit (Fin 2) where src _ := (); tgt _ := ()
theorem cInftyHGraph_def : cInftyHGraph = ⟨fun _ ↦ (), fun _ ↦ ()⟩ := by rfl
@[simp, grind =] theorem cInftyHGraph_src (e : Fin 2) : cInftyHGraph.src e = () := by rfl
@[simp, grind =] theorem cInftyHGraph_tgt (e : Fin 2) : cInftyHGraph.tgt e = () := by rfl

/-- The gain assignment $m(e_1) = (0, 1)$, $m(e_2) = (1, 1)$ on `cInftyHGraph`. -/
def cInftyHGain : Fin 2 → CInftyHGroup := ![⟨0, 1⟩, ⟨1, 1⟩]
theorem cInftyHGain_def : cInftyHGain = ![⟨0, 1⟩, ⟨1, 1⟩] := by rfl
@[simp, grind =] theorem cInftyHGain_zero : cInftyHGain 0 = ⟨0, 1⟩ := by rfl
@[simp, grind =] theorem cInftyHGain_one : cInftyHGain 1 = ⟨1, 1⟩ := by rfl

/-- Helper constructing a vector in `EuclideanSpace 𝕜 (Fin 3)` from three coordinates. -/
def cInftyHVec3 {𝕜 : Type*} (x y z : 𝕜) : EuclideanSpace 𝕜 (Fin 3) := WithLp.toLp 2 ![x, y, z]
theorem cInftyHVec3_def {𝕜 : Type*} (x y z : 𝕜) :
    cInftyHVec3 x y z = WithLp.toLp 2 ![x, y, z] := by rfl
@[simp, grind =] theorem cInftyHVec3_zero {𝕜 : Type*} (x y z : 𝕜) :
    cInftyHVec3 x y z 0 = x := by rfl
@[simp, grind =] theorem cInftyHVec3_one {𝕜 : Type*} (x y z : 𝕜) :
    cInftyHVec3 x y z 1 = y := by rfl
@[simp, grind =] theorem cInftyHVec3_two {𝕜 : Type*} (x y z : 𝕜) :
    cInftyHVec3 x y z 2 = z := by rfl

private theorem cInftyHVec3_ne_zero {x y z : ℂ} (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    cInftyHVec3 x y z ≠ 0 := fun heq ↦ by
  rcases h with hx | hy | hz
  · exact hx (by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) heq)
  · exact hy (by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) heq)
  · exact hz (by simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 2) heq)

private theorem cInftyH_monoidHom_mul {M : Type*} [Monoid M] (r : M) (hr : r * r = 1)
    (rot : ℝ → M) (hadd : ∀ α β, rot (α + β) = rot α * rot β)
    (hcomm : ∀ α, Commute r (rot α)) (ϑ : ℝ) (g₁ g₂ : Multiplicative CInftyHGroup) :
    r ^ (Multiplicative.toAdd (g₁ * g₂)).fst.val *
        rot (((Multiplicative.toAdd (g₁ * g₂)).snd : ℝ) * ϑ) =
      (r ^ (Multiplicative.toAdd g₁).fst.val * rot (((Multiplicative.toAdd g₁).snd : ℝ) * ϑ)) *
      (r ^ (Multiplicative.toAdd g₂).fst.val * rot (((Multiplicative.toAdd g₂).snd : ℝ) * ϑ)) := by
  let l₁ := (Multiplicative.toAdd g₁).fst; let m₁ := (Multiplicative.toAdd g₁).snd
  let l₂ := (Multiplicative.toAdd g₂).fst; let m₂ := (Multiplicative.toAdd g₂).snd
  have hl : r ^ (l₁ + l₂).val = r ^ (l₁.val + l₂.val) := by
    have hsq : r ^ 2 = 1 := by simpa [sq] using hr
    rw [ZMod.val_add]
    conv_rhs => rw [← Nat.div_add_mod (l₁.val + l₂.val) 2, pow_add, pow_mul, hsq, one_pow, one_mul]
  have hm : rot ((((m₁ + m₂ : ℤ) : ℝ)) * ϑ) = rot ((m₁ : ℝ) * ϑ) * rot ((m₂ : ℝ) * ϑ) := by
    rw [Int.cast_add, add_mul, hadd]
  change r ^ (l₁ + l₂).val * rot ((((m₁ + m₂ : ℤ) : ℝ)) * ϑ) = _
  rw [hl, hm, pow_add, mul_assoc, ← mul_assoc (r ^ l₂.val),
    ← ((hcomm ((m₁ : ℝ) * ϑ)).symm.pow_right l₂.val).eq]
  simp only [mul_assoc]; rfl

private def cInftyHReflOf (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 3) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin 3) where
  toFun a := cInftyHVec3 (a 0) (a 1) (-a 2)
  invFun a := cInftyHVec3 (a 0) (a 1) (-a 2)
  map_add' a b := by ext i; fin_cases i <;> simp; ring
  map_smul' c a := by ext i; fin_cases i <;> simp
  left_inv a := by ext i; fin_cases i <;> simp
  right_inv a := by ext i; fin_cases i <;> simp
  norm_map' a := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖cInftyHVec3 (a 0) (a 1) (-a 2)‖ ^ 2 = ‖a‖ ^ 2
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])

/-- Real orthogonal reflection across the $xy$-plane: $(x, y, z) \mapsto (x, y, -z)$. -/
def cInftyHReflReal : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := cInftyHReflOf ℝ
@[simp, grind =] theorem cInftyHReflReal_apply (a : EuclideanSpace ℝ (Fin 3)) :
    cInftyHReflReal a = cInftyHVec3 (a 0) (a 1) (-a 2) := by rfl

/-- Complex orthogonal reflection across the $xy$-plane: $(x, y, z) \mapsto (x, y, -z)$. -/
def cInftyHRefl : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) := cInftyHReflOf ℂ
@[simp, grind =] theorem cInftyHRefl_apply (a : EuclideanSpace ℂ (Fin 3)) :
    cInftyHRefl a = cInftyHVec3 (a 0) (a 1) (-a 2) := by rfl

private theorem cInftyHReflReal_pow_apply (l : ZMod 2) (a : EuclideanSpace ℝ (Fin 3)) :
    (cInftyHReflReal ^ l.val) a = cInftyHVec3 (a 0) (a 1) ((-1 : ℝ) ^ l.val * a 2) := by
  rcases zmod2_cases_cInftyH l with rfl | rfl <;>
    (ext i; fin_cases i <;> simp [zmod2_val_one_cInftyH])

private theorem cInftyHRefl_pow_apply (l : ZMod 2) (a : EuclideanSpace ℂ (Fin 3)) :
    (cInftyHRefl ^ l.val) a = cInftyHVec3 (a 0) (a 1) ((-1 : ℂ) ^ l.val * a 2) := by
  rcases zmod2_cases_cInftyH l with rfl | rfl <;>
    (ext i; fin_cases i <;> simp [zmod2_val_one_cInftyH])

/-- Real clockwise rotation by angle $\alpha \in \mathbb{R}$ about the $z$-axis. -/
def cInftyHRotReal (α : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun a := cInftyHVec3
    (Real.cos α * a 0 + Real.sin α * a 1) (-Real.sin α * a 0 + Real.cos α * a 1) (a 2)
  invFun a := cInftyHVec3
    (Real.cos α * a 0 - Real.sin α * a 1) (Real.sin α * a 0 + Real.cos α * a 1) (a 2)
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp <;> ring
  left_inv a := by
    ext i; fin_cases i <;> simp
    · linear_combination a 0 * Real.cos_sq_add_sin_sq α
    · linear_combination a 1 * Real.cos_sq_add_sin_sq α
  right_inv a := by
    ext i; fin_cases i <;> simp
    · linear_combination a 0 * Real.cos_sq_add_sin_sq α
    · linear_combination a 1 * Real.cos_sq_add_sin_sq α
  norm_map' a := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖cInftyHVec3 (Real.cos α * a 0 + Real.sin α * a 1)
      (-Real.sin α * a 0 + Real.cos α * a 1) (a 2)‖ ^ 2 = ‖a‖ ^ 2
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, cInftyHVec3_zero,
      cInftyHVec3_one, cInftyHVec3_two, Real.norm_eq_abs, sq_abs]
    linear_combination (a 0 ^ 2 + a 1 ^ 2) * Real.cos_sq_add_sin_sq α)

@[simp, grind =] theorem cInftyHRotReal_apply (α : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    cInftyHRotReal α a = cInftyHVec3
      (Real.cos α * a 0 + Real.sin α * a 1) (-Real.sin α * a 0 + Real.cos α * a 1) (a 2) := by rfl

private theorem cInftyHRotReal_zero : cInftyHRotReal 0 = 1 := by ext a i; fin_cases i <;> simp

/-- The real linear $C_{\infty h}$ representation $\Gamma \to O(3)$ sending $(1, 0)$ to reflection
in the $xy$-plane and $(0, 1)$ to clockwise rotation by $\vartheta$ about the $z$-axis. -/
def cInftyHTauRealLinear (ϑ : ℝ) :
    Multiplicative CInftyHGroup →*
      (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) where
  toFun g := cInftyHReflReal ^ (Multiplicative.toAdd g).fst.val *
    cInftyHRotReal (((Multiplicative.toAdd g).snd : ℝ) * ϑ)
  map_one' := by simp [cInftyHRotReal_zero]
  map_mul' g₁ g₂ := cInftyH_monoidHom_mul cInftyHReflReal (by ext a i; fin_cases i <;> simp)
    cInftyHRotReal
    (fun α β ↦ by ext a i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring)
    (fun α ↦ by ext a i; fin_cases i <;> simp) ϑ g₁ g₂

/-- The real affine isometric $C_{\infty h}$ representation
$\Gamma \to \mathrm{Isom}(\mathbb{R}^3)$. -/
def cInftyHTauReal (ϑ : ℝ) :
    Multiplicative CInftyHGroup →*
      (EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) where
  toFun g := (cInftyHTauRealLinear ϑ g).toAffineIsometryEquiv
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp [map_mul]

theorem cInftyHTauReal_def (ϑ : ℝ) (g : Multiplicative CInftyHGroup) :
    cInftyHTauReal ϑ g = (cInftyHTauRealLinear ϑ g).toAffineIsometryEquiv := by rfl
@[simp, grind =] theorem cInftyHTauReal_apply (ϑ : ℝ) (g : Multiplicative CInftyHGroup)
    (x : EuclideanSpace ℝ (Fin 3)) : cInftyHTauReal ϑ g x = cInftyHTauRealLinear ϑ g x := by rfl
theorem cInftyHTauReal_ofAdd_apply (ϑ : ℝ) (l : ZMod 2) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    cInftyHTauReal ϑ (Multiplicative.ofAdd ⟨l, m⟩) x =
      (cInftyHReflReal ^ l.val * cInftyHRotReal ((m : ℝ) * ϑ)) x := by rfl
theorem cInftyHTauReal_one_zero (ϑ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cInftyHTauReal ϑ (Multiplicative.ofAdd ⟨1, 0⟩) x = cInftyHReflReal x := by
  rw [cInftyHTauReal_ofAdd_apply]; simp [zmod2_val_one_cInftyH, cInftyHRotReal_zero]
theorem cInftyHTauReal_zero_one (ϑ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cInftyHTauReal ϑ (Multiplicative.ofAdd ⟨0, 1⟩) x = cInftyHRotReal ϑ x := by
  rw [cInftyHTauReal_ofAdd_apply]; simp
theorem cInftyHTauReal_one_one (ϑ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cInftyHTauReal ϑ (Multiplicative.ofAdd ⟨1, 1⟩) x = cInftyHReflReal (cInftyHRotReal ϑ x) := by
  rw [cInftyHTauReal_ofAdd_apply]; simp [zmod2_val_one_cInftyH]

/-- Complexified clockwise rotation by angle $\alpha \in \mathbb{R}$ about the $z$-axis. -/
def cInftyHRot (α : ℝ) : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) where
  toFun a := cInftyHVec3 ((Real.cos α : ℂ) * a 0 + (Real.sin α : ℂ) * a 1)
    (-(Real.sin α : ℂ) * a 0 + (Real.cos α : ℂ) * a 1) (a 2)
  invFun a := cInftyHVec3 ((Real.cos α : ℂ) * a 0 - (Real.sin α : ℂ) * a 1)
    ((Real.sin α : ℂ) * a 0 + (Real.cos α : ℂ) * a 1) (a 2)
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c a := by ext i; fin_cases i <;> simp <;> ring
  left_inv a := by
    ext i; fin_cases i <;> simp
    · linear_combination a 0 * Complex.cos_sq_add_sin_sq (α : ℂ)
    · linear_combination a 1 * Complex.cos_sq_add_sin_sq (α : ℂ)
  right_inv a := by
    ext i; fin_cases i <;> simp
    · linear_combination a 0 * Complex.cos_sq_add_sin_sq (α : ℂ)
    · linear_combination a 1 * Complex.cos_sq_add_sin_sq (α : ℂ)
  norm_map' a := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖cInftyHVec3 ((Real.cos α : ℂ) * a 0 + (Real.sin α : ℂ) * a 1)
      (-(Real.sin α : ℂ) * a 0 + (Real.cos α : ℂ) * a 1) (a 2)‖ ^ 2 = ‖a‖ ^ 2
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, cInftyHVec3_zero, cInftyHVec3_one,
      cInftyHVec3_two, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination ((a 0).re ^ 2 + (a 0).im ^ 2 + (a 1).re ^ 2 + (a 1).im ^ 2) *
      Real.cos_sq_add_sin_sq α)

@[simp, grind =] theorem cInftyHRot_apply (α : ℝ) (a : EuclideanSpace ℂ (Fin 3)) :
    cInftyHRot α a = cInftyHVec3 ((Real.cos α : ℂ) * a 0 + (Real.sin α : ℂ) * a 1)
      (-(Real.sin α : ℂ) * a 0 + (Real.cos α : ℂ) * a 1) (a 2) := by rfl

private theorem cInftyHRot_zero : cInftyHRot 0 = 1 := by ext a i; fin_cases i <;> simp

/-- The complex unitary representation $\tau_{\mathrm{lin}} : \Gamma \to U(\mathbb{C}^3)$ for
$C_{\infty h}$-symmetry with rotation angle $\vartheta$. -/
def cInftyHTauLinear (ϑ : ℝ) :
    Multiplicative CInftyHGroup →*
      (EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)) where
  toFun g := cInftyHRefl ^ (Multiplicative.toAdd g).fst.val *
    cInftyHRot (((Multiplicative.toAdd g).snd : ℝ) * ϑ)
  map_one' := by simp [cInftyHRot_zero]
  map_mul' g₁ g₂ := cInftyH_monoidHom_mul cInftyHRefl (by ext a i; fin_cases i <;> simp)
    cInftyHRot
    (fun α β ↦ by ext a i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring)
    (fun α ↦ by ext a i; fin_cases i <;> simp) ϑ g₁ g₂

/-- The complex affine isometric representation $\tau : \Gamma \to \mathrm{Isom}(\mathbb{C}^3)$
for $C_{\infty h}$-symmetry with rotation angle $\vartheta$; it is linear ($\tau(\gamma)(0) = 0$
and $d\tau = \tau$). -/
def cInftyHTau (ϑ : ℝ) :
    Multiplicative CInftyHGroup →*
      (EuclideanSpace ℂ (Fin 3) ≃ᵃⁱ[ℂ] EuclideanSpace ℂ (Fin 3)) where
  toFun g := (cInftyHTauLinear ϑ g).toAffineIsometryEquiv
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp [map_mul]

theorem cInftyHTau_def (ϑ : ℝ) (g : Multiplicative CInftyHGroup) :
    cInftyHTau ϑ g = (cInftyHTauLinear ϑ g).toAffineIsometryEquiv := by rfl
@[simp, grind =] theorem cInftyHTau_apply (ϑ : ℝ) (g : Multiplicative CInftyHGroup)
    (x : EuclideanSpace ℂ (Fin 3)) : cInftyHTau ϑ g x = cInftyHTauLinear ϑ g x := by rfl
theorem cInftyHTau_zero (ϑ : ℝ) (g : Multiplicative CInftyHGroup) :
    cInftyHTau ϑ g 0 = 0 := by simp [cInftyHTau_apply]

/-- Since $\tau$ is linear, $d\tau(\gamma) = \tau(\gamma)$ for every $\gamma \in \Gamma$. -/
@[simp, grind =] theorem dτ_cInftyHTau_apply (ϑ : ℝ) (g : Multiplicative CInftyHGroup)
    (x : EuclideanSpace ℂ (Fin 3)) : dτ (cInftyHTau ϑ) g x = cInftyHTau ϑ g x := by
  rw [dτ_apply_eq_sub, cInftyHTau_zero, sub_zero]
theorem dτ_cInftyHTau_ofAdd_apply (ϑ : ℝ) (l : ZMod 2) (m : ℤ) (x : EuclideanSpace ℂ (Fin 3)) :
    dτ (cInftyHTau ϑ) (Multiplicative.ofAdd ⟨l, m⟩) x =
      (cInftyHRefl ^ l.val * cInftyHRot ((m : ℝ) * ϑ)) x := by
  rw [dτ_cInftyHTau_apply, cInftyHTau_apply]; rfl
theorem dτ_cInftyHTau_one_zero (ϑ : ℝ) (x : EuclideanSpace ℂ (Fin 3)) :
    dτ (cInftyHTau ϑ) (Multiplicative.ofAdd ⟨1, 0⟩) x = cInftyHRefl x := by
  rw [dτ_cInftyHTau_ofAdd_apply]; simp [zmod2_val_one_cInftyH, cInftyHRot_zero]
theorem dτ_cInftyHTau_zero_one (ϑ : ℝ) (x : EuclideanSpace ℂ (Fin 3)) :
    dτ (cInftyHTau ϑ) (Multiplicative.ofAdd ⟨0, 1⟩) x = cInftyHRot ϑ x := by
  rw [dτ_cInftyHTau_ofAdd_apply]; simp
theorem dτ_cInftyHTau_one_one (ϑ : ℝ) (x : EuclideanSpace ℂ (Fin 3)) :
    dτ (cInftyHTau ϑ) (Multiplicative.ofAdd ⟨1, 1⟩) x = cInftyHRefl (cInftyHRot ϑ x) := by
  rw [dτ_cInftyHTau_ofAdd_apply]; simp [zmod2_val_one_cInftyH]

/-- Explicit matrix entries of $\tau(1, 0)$ in the standard basis of $\mathbb{C}^3$:
$\mathrm{diag}(1, 1, -1)$. -/
theorem cInftyHTau_one_zero_matrix (ϑ : ℝ) (i j : Fin 3) :
    cInftyHTau ϑ (Multiplicative.ofAdd ⟨1, 0⟩) (EuclideanSpace.single j (1 : ℂ)) i =
      (!![(1 : ℂ), 0, 0; 0, 1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℂ) i j := by
  rw [← dτ_cInftyHTau_apply, dτ_cInftyHTau_one_zero]; fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix entries of $\tau(0, 1)$ in the standard basis of $\mathbb{C}^3$:
clockwise rotation by $\vartheta$ about the $z$-axis. -/
theorem cInftyHTau_zero_one_matrix (ϑ : ℝ) (i j : Fin 3) :
    cInftyHTau ϑ (Multiplicative.ofAdd ⟨0, 1⟩) (EuclideanSpace.single j (1 : ℂ)) i =
      (!![(Real.cos ϑ : ℂ), (Real.sin ϑ : ℂ), 0;
          -(Real.sin ϑ : ℂ), (Real.cos ϑ : ℂ), 0;
          0, 0, 1] : Matrix (Fin 3) (Fin 3) ℂ) i j := by
  rw [← dτ_cInftyHTau_apply, dτ_cInftyHTau_zero_one]; fin_cases i <;> fin_cases j <;> simp

/-! ### The phase $\eta = e^{i\vartheta}$ and dual characters $\chi_{j,\omega}$ -/

/-- The unit complex number $\eta(\vartheta) = e^{i\vartheta} \in \mathbb{T}$. -/
def cInftyHEta (ϑ : ℝ) : Circle := Circle.exp ϑ
theorem cInftyHEta_def (ϑ : ℝ) : cInftyHEta ϑ = Circle.exp ϑ := by rfl
/-- Complex value $(\eta(\vartheta) : \mathbb{C}) = e^{i\vartheta}$. -/
theorem cInftyHEta_coe_eq_exp (ϑ : ℝ) :
    (cInftyHEta ϑ : ℂ) = Complex.exp ((ϑ : ℂ) * I) := by rw [cInftyHEta_def, Circle.coe_exp]
/-- Rectangular form $\eta(\vartheta) = \cos \vartheta + i \sin \vartheta$. -/
theorem cInftyHEta_coe_eq (ϑ : ℝ) :
    (cInftyHEta ϑ : ℂ) = (Real.cos ϑ : ℂ) + (Real.sin ϑ : ℂ) * I := by
  rw [cInftyHEta_coe_eq_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
/-- Conjugate value $\overline{\eta(\vartheta)} = \eta(\vartheta)^{-1}$ in $\mathbb{C}$. -/
theorem cInftyHEta_inv_coe_eq_star (ϑ : ℝ) :
    (((cInftyHEta ϑ)⁻¹ : Circle) : ℂ) = star (cInftyHEta ϑ : ℂ) := by
  rw [Circle.coe_inv_eq_conj, Complex.star_def]
/-- Conjugate rectangular form $\overline{\eta(\vartheta)} = \cos \vartheta - i \sin \vartheta$. -/
theorem star_cInftyHEta_coe_eq (ϑ : ℝ) :
    (((cInftyHEta ϑ)⁻¹ : Circle) : ℂ) = (Real.cos ϑ : ℂ) - (Real.sin ϑ : ℂ) * I := by
  rw [Circle.coe_inv_eq_conj, cInftyHEta_coe_eq]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
/-- Integer power formula $(\eta(\vartheta))^m = e^{i m \vartheta}$. -/
theorem cInftyHEta_zpow_coe (ϑ : ℝ) (m : ℤ) :
    (cInftyHEta ϑ : ℂ) ^ m = Complex.exp ((((m : ℝ) * ϑ : ℝ) : ℂ) * I) := by
  rw [cInftyHEta_coe_eq_exp, ← Complex.exp_int_mul]; congr 1; push_cast; ring
/-- If $\vartheta / (2\pi)$ is irrational, then $\sin \vartheta \neq 0$. -/
theorem sin_ne_zero_of_irrational_div_two_pi {ϑ : ℝ} (hϑ : Irrational (ϑ / (2 * Real.pi))) :
    Real.sin ϑ ≠ 0 := fun hsin ↦ by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  exact hϑ ⟨k / 2, by rw [← hk]; push_cast; field_simp [Real.pi_ne_zero]⟩
/-- If $\vartheta / (2\pi)$ is irrational, then $\cos \vartheta \neq 1$. -/
theorem cos_ne_one_of_irrational_div_two_pi {ϑ : ℝ} (hϑ : Irrational (ϑ / (2 * Real.pi))) :
    Real.cos ϑ ≠ 1 := fun hcos ↦ by
  have hcs := Real.cos_sq_add_sin_sq ϑ; rw [hcos, one_pow] at hcs
  exact sin_ne_zero_of_irrational_div_two_pi hϑ (sq_eq_zero_iff.mp (by linarith))
/-- If $\vartheta / (2\pi)$ is irrational, then $\eta(\vartheta) \neq 1$. -/
theorem cInftyHEta_ne_one_of_irrational {ϑ : ℝ} (hϑ : Irrational (ϑ / (2 * Real.pi))) :
    (cInftyHEta ϑ : ℂ) ≠ 1 := fun h ↦ by
  have him := congrArg Complex.im h
  rw [cInftyHEta_coe_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im] at him
  exact sin_ne_zero_of_irrational_div_two_pi hϑ (by linarith)
/-- If $\vartheta / (2\pi)$ is irrational, then $\overline{\eta(\vartheta)} \neq 1$. -/
theorem star_cInftyHEta_ne_one_of_irrational {ϑ : ℝ} (hϑ : Irrational (ϑ / (2 * Real.pi))) :
    (((cInftyHEta ϑ)⁻¹ : Circle) : ℂ) ≠ 1 := fun h ↦ by
  have him := congrArg Complex.im h
  rw [star_cInftyHEta_coe_eq, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im] at him
  exact sin_ne_zero_of_irrational_div_two_pi hϑ (by linarith)

/-- The character $\chi_{j, \omega} \in \widehat{\Gamma}$ on $\Gamma = \mathbb{Z}_2 \times
\mathbb{Z}$ given by $\chi_{j,\omega}(l, m) = (-1)^{jl} \omega^m$. -/
def cInftyHChar (j : ZMod 2) (ω : Circle) : PontryaginDual (Multiplicative CInftyHGroup) where
  toFun g := ZMod.toCircle (j * (Multiplicative.toAdd g).fst) * ω ^ (Multiplicative.toAdd g).snd
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp only [toAdd_mul, CInftyHGroup.add_fst, CInftyHGroup.add_snd, mul_add,
      AddChar.map_add_eq_mul, zpow_add]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun := continuous_of_discreteTopology

theorem cInftyHChar_def (j : ZMod 2) (ω : Circle) (g : Multiplicative CInftyHGroup) :
    cInftyHChar j ω g = ZMod.toCircle (j * (Multiplicative.toAdd g).fst) *
      ω ^ (Multiplicative.toAdd g).snd := by rfl
@[simp, grind =] theorem cInftyHChar_apply (j : ZMod 2) (ω : Circle) (l : ZMod 2) (m : ℤ) :
    cInftyHChar j ω (Multiplicative.ofAdd ⟨l, m⟩) = ZMod.toCircle (j * l) * ω ^ m := by rfl

private theorem zmod2_toCircle_coe_cInftyH (a : ZMod 2) :
    (ZMod.toCircle a : ℂ) = (-1 : ℂ) ^ a.val := by
  rcases zmod2_cases_cInftyH a with rfl | rfl
  · simp
  · rw [zmod2_val_one_cInftyH, pow_one, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) from rfl,
      ZMod.toCircle_natCast, show 2 * (Real.pi : ℂ) * I * ((1 : ℕ) : ℂ) / (2 : ℕ) =
        Real.pi * I by push_cast; ring, Complex.exp_pi_mul_I]

/-- Complex value $\chi_{j, \omega}(l, m) = (-1)^{jl} \omega^m$. -/
theorem cInftyHChar_coe_ofAdd (j : ZMod 2) (ω : Circle) (l : ZMod 2) (m : ℤ) :
    (cInftyHChar j ω (Multiplicative.ofAdd ⟨l, m⟩) : ℂ) =
      (-1 : ℂ) ^ (j.val * l.val) * (ω : ℂ) ^ m := by
  rw [cInftyHChar_apply, Circle.coe_mul, zmod2_toCircle_coe_cInftyH, Circle.coe_zpow]
  congr 1; rw [show j * l = ((j.val * l.val : ℕ) : ZMod 2) by simp, ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod (j.val * l.val) 2, pow_add, pow_mul,
    show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]

/-- The map $(j, \omega) \mapsto \chi_{j, \omega}$ is a bijection from
$\mathbb{Z}_2 \times \mathbb{T}$ onto the Pontryagin dual $\widehat{\Gamma}$. -/
theorem cInftyHChar_bijective : Function.Bijective (Function.uncurry cInftyHChar) := by
  constructor
  · rintro ⟨j₁, ω₁⟩ ⟨j₂, ω₂⟩ h
    have h10 := congrArg (fun χ : PontryaginDual (Multiplicative CInftyHGroup) ↦
      (χ (Multiplicative.ofAdd ⟨1, 0⟩) : ℂ)) h
    have h01 := congrArg (fun χ : PontryaginDual (Multiplicative CInftyHGroup) ↦
      (χ (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ)) h
    simp only [Function.uncurry_apply_pair, cInftyHChar_coe_ofAdd, zmod2_val_one_cInftyH,
      ZMod.val_zero, mul_one, mul_zero, pow_zero, zpow_zero, zpow_one, one_mul] at h10 h01
    refine Prod.ext ?_ (Subtype.ext h01)
    rcases zmod2_cases_cInftyH j₁ with rfl | rfl <;> rcases zmod2_cases_cInftyH j₂ with rfl | rfl
    · rfl
    · simp [zmod2_val_one_cInftyH] at h10; norm_num at h10
    · simp [zmod2_val_one_cInftyH] at h10; norm_num at h10
    · rfl
  · intro χ
    set α : ℂ := (χ (Multiplicative.ofAdd ⟨1, 0⟩) : ℂ)
    set ω : Circle := χ (Multiplicative.ofAdd ⟨0, 1⟩)
    have hα2 : α ^ 2 = 1 := by
      have h := congrArg (fun g ↦ (χ g : ℂ))
        (show Multiplicative.ofAdd (⟨1, 0⟩ : CInftyHGroup) *
            Multiplicative.ofAdd (⟨1, 0⟩ : CInftyHGroup) = 1 by
          rw [← ofAdd_add, show (⟨1, 0⟩ : CInftyHGroup) + ⟨1, 0⟩ = 0 by ext <;> decide]; rfl)
      simp only [map_mul, Circle.coe_mul, map_one, Circle.coe_one] at h; simpa [sq] using h
    obtain ⟨j, hj⟩ : ∃ j : ZMod 2, (-1 : ℂ) ^ j.val = α := by
      rcases mul_eq_zero.mp (show (α - 1) * (α + 1) = 0 by linear_combination hα2) with h1 | h2
      · exact ⟨0, by simp [sub_eq_zero.mp h1]⟩
      · exact ⟨1, by simp [zmod2_val_one_cInftyH, eq_neg_of_add_eq_zero_left h2]⟩
    refine ⟨(j, ω), ?_⟩; ext g
    set l := (Multiplicative.toAdd g).fst; set m := (Multiplicative.toAdd g).snd
    change (cInftyHChar j ω (Multiplicative.ofAdd ⟨l, m⟩) : ℂ) =
      (χ (Multiplicative.ofAdd ⟨l, m⟩) : ℂ)
    rw [cInftyHChar_coe_ofAdd, pow_mul, hj, cInftyHGroup_ofAdd_decomp l m,
      map_mul, Circle.coe_mul, map_pow, map_zpow, Circle.coe_pow, Circle.coe_zpow]

/-- The Pontryagin dual $\widehat{\Gamma} \cong \mathbb{Z}_2 \times \mathbb{T}$ is infinite. -/
theorem infinite_pontryaginDual_cInftyHGroup :
    Infinite (PontryaginDual (Multiplicative CInftyHGroup)) := by
  have hinj_exp : Function.Injective (fun n : ℕ ↦ Circle.exp (Real.pi / ((n : ℝ) + 2))) := by
    intro n₁ n₂ h
    have hcoe := congrArg Subtype.val h
    rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hcoe
    have hre := congrArg Complex.re hcoe
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero] at hre
    have hpi : 0 < Real.pi := Real.pi_pos
    have heq := Real.injOn_cos ⟨by positivity, div_le_self hpi.le (by linarith)⟩
      ⟨by positivity, div_le_self hpi.le (by linarith)⟩ hre
    have hmul : Real.pi * ((n₂ : ℝ) + 2) = Real.pi * ((n₁ : ℝ) + 2) := by
      have := (div_eq_div_iff (by positivity : (0 : ℝ) < (n₁ : ℝ) + 2).ne'
        (by positivity : (0 : ℝ) < (n₂ : ℝ) + 2).ne').mp heq; linarith
    exact_mod_cast add_right_cancel (mul_left_cancel₀ hpi.ne' hmul).symm
  exact Infinite.of_injective (fun n : ℕ ↦ cInftyHChar 0 (Circle.exp (Real.pi / ((n : ℝ) + 2))))
    fun n₁ n₂ h ↦ hinj_exp (congrArg Prod.snd (cInftyHChar_bijective.1
      (a₁ := (0, Circle.exp (Real.pi / ((n₁ : ℝ) + 2))))
      (a₂ := (0, Circle.exp (Real.pi / ((n₂ : ℝ) + 2)))) h))

/-! ### Example 5.1: General two-loop $C_{\infty h}$-gain framework -/

/-- The general two-loop $C_{\infty h}$-gain framework $\mathcal{G}_0 = (G_0, m, \varphi, \tau)$
of Example 5.1 for angle $\vartheta \in \mathbb{R}$ and functionals $\varphi = (\varphi_{e_1},
\varphi_{e_2})$ on $\mathbb{C}^3$. -/
def cInftyHGainFramework (ϑ : ℝ) (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)) :
    GainFramework CInftyHGroup Unit (Fin 2) (EuclideanSpace ℂ (Fin 3)) ℂ where
  G₀ := cInftyHGraph; m := cInftyHGain; φ := φ; τ := cInftyHTau ϑ
theorem cInftyHGainFramework_def (ϑ : ℝ) (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)) :
    cInftyHGainFramework ϑ φ = ⟨cInftyHGraph, cInftyHGain, φ, cInftyHTau ϑ⟩ := by rfl
/-- First row of the Example 5.1 orbit matrix:
$(O_{\mathcal{G}_0}(\chi_{j,\omega}) a)_{e_1} = \varphi_{e_1}(a - \omega \tau(0,1) a)$. -/
theorem cInftyH_orbitMatrix_apply_zero (ϑ : ℝ) (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ))
    (j : ZMod 2) (ω : Circle) (a : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3))) :
    (cInftyHGainFramework ϑ φ).orbitMatrix (cInftyHChar j ω) a 0 =
      φ 0 (a () - (ω : ℂ) • cInftyHRot ϑ (a ())) := by
  rw [GainFramework.orbitMatrix_apply]
  change φ 0 (a () - (cInftyHChar j ω (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ) •
    dτ (cInftyHTau ϑ) (Multiplicative.ofAdd ⟨0, 1⟩) (a ())) = _
  rw [cInftyHChar_coe_ofAdd, dτ_cInftyHTau_zero_one]; simp
/-- Second row of the Example 5.1 orbit matrix:
$(O_{\mathcal{G}_0}(\chi_{j,\omega}) a)_{e_2} = \varphi_{e_2}(a - (-1)^j \omega \tau(1,1) a)$. -/
theorem cInftyH_orbitMatrix_apply_one (ϑ : ℝ) (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ))
    (j : ZMod 2) (ω : Circle) (a : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3))) :
    (cInftyHGainFramework ϑ φ).orbitMatrix (cInftyHChar j ω) a 1 =
      φ 1 (a () - ((-1 : ℂ) ^ j.val * (ω : ℂ)) • cInftyHRefl (cInftyHRot ϑ (a ()))) := by
  rw [GainFramework.orbitMatrix_apply]
  change φ 1 (a () - (cInftyHChar j ω (Multiplicative.ofAdd ⟨1, 1⟩) : ℂ) •
    dτ (cInftyHTau ϑ) (Multiplicative.ofAdd ⟨1, 1⟩) (a ())) = _
  rw [cInftyHChar_coe_ofAdd, dτ_cInftyHTau_one_one]; simp [zmod2_val_one_cInftyH]
private theorem finrank_piLp_unit_cInftyH :
    Module.finrank ℂ (PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3))) = 3 := by
  rw [(WithLp.linearEquiv 2 ℂ (Unit → EuclideanSpace ℂ (Fin 3))).finrank_eq,
    Module.finrank_pi_fintype]; simp
private theorem finrank_piLp_fin2_cInftyH :
    Module.finrank ℂ (PiLp 2 (fun _ : Fin 2 ↦ ℂ)) = 2 := by
  rw [(WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).finrank_eq, Module.finrank_pi_fintype]; simp
/-- Example 5.1: By the rank-nullity theorem, $\Omega(\mathcal{G}_0) = \widehat{\Gamma}$ for any
pair $\varphi = (\varphi_{e_1}, \varphi_{e_2})$ of linear functionals on $\mathbb{C}^3$. -/
theorem cInftyH_rumSpectrum_eq_univ (ϑ : ℝ) (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)) :
    (cInftyHGainFramework ϑ φ).rumSpectrum = Set.univ := by
  ext χ; simp only [Set.mem_univ, iff_true]
  rw [GainFramework.rumSpectrum_def, Set.mem_ofPred_eq]; intro hker
  have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
  rw [finrank_piLp_unit_cInftyH, finrank_piLp_fin2_cInftyH] at hle; omega
/-- Example 5.1: Since $\Omega(\mathcal{G}_0) = \widehat{\Gamma}$ is infinite, the bounded
infinitesimal flex space is infinite-dimensional. -/
theorem cInftyH_not_finite_boundedInfinitesimalFlexSubmodule (ϑ : ℝ)
    (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)) :
    ¬ Module.Finite ℂ (cInftyHGainFramework ϑ φ).boundedInfinitesimalFlexSubmodule := by
  apply GainFramework.not_finite_boundedInfinitesimalFlexSubmodule_of_infinite_rumSpectrum
  rw [cInftyH_rumSpectrum_eq_univ]; have := infinite_pontryaginDual_cInftyHGroup
  exact Set.infinite_univ
/-- The generating pair $T = (\tau(1, 0), \tau(0, 1))$ of Example 5.1. -/
def cInftyHGenPair : Fin 2 → CInftyHGroup := ![⟨1, 0⟩, ⟨0, 1⟩]
@[simp, grind =] theorem cInftyHGenPair_zero : cInftyHGenPair 0 = ⟨1, 0⟩ := by rfl
@[simp, grind =] theorem cInftyHGenPair_one : cInftyHGenPair 1 = ⟨0, 1⟩ := by rfl
/-- The pair $T = (d\tau(1, 0), d\tau(0, 1))$ generates the point group $d\tau(\Gamma)$. -/
theorem isPointGroupGeneratingTuple_cInftyH (ϑ : ℝ) :
    IsPointGroupGeneratingTuple (cInftyHTau ϑ) cInftyHGenPair := by
  rw [isPointGroupGeneratingTuple_iff]; apply le_antisymm
  · rw [Subgroup.closure_le]; rintro _ ⟨j, rfl⟩
    exact ⟨Multiplicative.ofAdd (cInftyHGenPair j), rfl⟩
  · rintro _ ⟨g, rfl⟩
    set l := (Multiplicative.toAdd g).fst; set m := (Multiplicative.toAdd g).snd
    rw [show g = Multiplicative.ofAdd ⟨l, m⟩ from rfl, cInftyHGroup_ofAdd_decomp l m,
      map_mul, map_pow, map_zpow]
    exact Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range.mpr ⟨(0 : Fin 2), rfl⟩)) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range.mpr ⟨(1 : Fin 2), rfl⟩)) _)

/-- First joint eigenvector $a_{\lambda_1} = (0, 0, 1)$ of $T = (\tau(1,0), \tau(0,1))$. -/
def cInftyHEigVec1 : EuclideanSpace ℂ (Fin 3) := cInftyHVec3 0 0 1
/-- Second joint eigenvector $a_{\lambda_2} = (-i, 1, 0)$ of $T = (\tau(1,0), \tau(0,1))$. -/
def cInftyHEigVec2 : EuclideanSpace ℂ (Fin 3) := cInftyHVec3 (-I) 1 0
/-- Third joint eigenvector $a_{\lambda_3} = (i, 1, 0)$ of $T = (\tau(1,0), \tau(0,1))$. -/
def cInftyHEigVec3 : EuclideanSpace ℂ (Fin 3) := cInftyHVec3 I 1 0

theorem cInftyHEigVec1_def : cInftyHEigVec1 = cInftyHVec3 0 0 1 := by rfl
theorem cInftyHEigVec2_def : cInftyHEigVec2 = cInftyHVec3 (-I) 1 0 := by rfl
theorem cInftyHEigVec3_def : cInftyHEigVec3 = cInftyHVec3 I 1 0 := by rfl

theorem isJointEigenvector_cInftyHEigVec1 (ϑ : ℝ) :
    IsJointEigenvector (dτTuple (cInftyHTau ϑ) cInftyHGenPair) ![-1, 1] cInftyHEigVec1 := by
  rw [isJointEigenvector_iff]
  refine ⟨cInftyHVec3_ne_zero (Or.inr (Or.inr one_ne_zero)), fun j ↦ ?_⟩
  fin_cases j
  · simp only [Fin.zero_eta, cInftyHGenPair_zero, dτCLM_apply, dτ_cInftyHTau_one_zero,
      Matrix.cons_val_zero]; ext i; fin_cases i <;> simp [cInftyHEigVec1_def]
  · simp only [Fin.mk_one, cInftyHGenPair_one, dτCLM_apply, dτ_cInftyHTau_zero_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]; ext i; fin_cases i <;> simp [cInftyHEigVec1_def]

theorem isJointEigenvector_cInftyHEigVec2 (ϑ : ℝ) :
    IsJointEigenvector (dτTuple (cInftyHTau ϑ) cInftyHGenPair)
      ![1, (cInftyHEta ϑ : ℂ)] cInftyHEigVec2 := by
  rw [isJointEigenvector_iff]
  refine ⟨cInftyHVec3_ne_zero (Or.inr (Or.inl one_ne_zero)), fun j ↦ ?_⟩
  fin_cases j
  · simp only [Fin.zero_eta, cInftyHGenPair_zero, dτCLM_apply, dτ_cInftyHTau_one_zero,
      Matrix.cons_val_zero]; ext i; fin_cases i <;> simp [cInftyHEigVec2_def]
  · simp only [Fin.mk_one, cInftyHGenPair_one, dτCLM_apply, dτ_cInftyHTau_zero_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]; ext i; fin_cases i
    · simp only [Fin.zero_eta, cInftyHRot_apply, cInftyHEigVec2_def, cInftyHVec3_zero,
        cInftyHVec3_one, PiLp.smul_apply, smul_eq_mul, cInftyHEta_coe_eq]
      linear_combination (Real.sin ϑ : ℂ) * Complex.I_sq
    · simp only [Fin.mk_one, cInftyHRot_apply, cInftyHEigVec2_def, cInftyHVec3_zero,
        cInftyHVec3_one, PiLp.smul_apply, smul_eq_mul, cInftyHEta_coe_eq]; ring
    · simp [cInftyHEigVec2_def]

theorem isJointEigenvector_cInftyHEigVec3 (ϑ : ℝ) :
    IsJointEigenvector (dτTuple (cInftyHTau ϑ) cInftyHGenPair)
      ![1, (((cInftyHEta ϑ)⁻¹ : Circle) : ℂ)] cInftyHEigVec3 := by
  rw [isJointEigenvector_iff]
  refine ⟨cInftyHVec3_ne_zero (Or.inr (Or.inl one_ne_zero)), fun j ↦ ?_⟩
  fin_cases j
  · simp only [Fin.zero_eta, cInftyHGenPair_zero, dτCLM_apply, dτ_cInftyHTau_one_zero,
      Matrix.cons_val_zero]; ext i; fin_cases i <;> simp [cInftyHEigVec3_def]
  · simp only [Fin.mk_one, cInftyHGenPair_one, dτCLM_apply, dτ_cInftyHTau_zero_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]; ext i; fin_cases i
    · simp only [Fin.zero_eta, cInftyHRot_apply, cInftyHEigVec3_def, cInftyHVec3_zero,
        cInftyHVec3_one, PiLp.smul_apply, smul_eq_mul, star_cInftyHEta_coe_eq]
      linear_combination (Real.sin ϑ : ℂ) * Complex.I_sq
    · simp only [Fin.mk_one, cInftyHRot_apply, cInftyHEigVec3_def, cInftyHVec3_zero,
        cInftyHVec3_one, PiLp.smul_apply, smul_eq_mul, star_cInftyHEta_coe_eq]; ring
    · simp [cInftyHEigVec3_def]

/-- Example 5.1: The joint spectrum of $T = (\tau(1, 0), \tau(0, 1))$ is
$\{(-1, 1), (1, \eta), (1, \bar{\eta})\}$. -/
theorem jointSpectrum_cInftyHTuple (ϑ : ℝ) :
    jointSpectrum (dτTuple (cInftyHTau ϑ) cInftyHGenPair) =
      {![-1, 1], ![1, (cInftyHEta ϑ : ℂ)], ![1, (((cInftyHEta ϑ)⁻¹ : Circle) : ℂ)]} := by
  ext μ
  simp only [mem_jointSpectrum_iff, isJointEigenvector_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨a, ha_ne, ha_eig⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h0 := fun i ↦ congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v i) (ha_eig 0)
    have h1 := fun i ↦ congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v i) (ha_eig 1)
    have h0_0 := h0 0; have h0_1 := h0 1; have h0_2 := h0 2
    have h1_0 := h1 0; have h1_1 := h1 1; have h1_2 := h1 2
    simp only [cInftyHGenPair_zero, cInftyHGenPair_one, dτCLM_apply, dτ_cInftyHTau_one_zero,
      dτ_cInftyHTau_zero_one, cInftyHRefl_apply, cInftyHRot_apply, cInftyHVec3_zero,
      cInftyHVec3_one, cInftyHVec3_two, PiLp.smul_apply,
      smul_eq_mul] at h0_0 h0_1 h0_2 h1_0 h1_1 h1_2
    by_cases ha2 : a 2 ≠ 0
    · left
      have hμ0 : μ 0 = -1 := eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp (show (μ 0 + 1) * a 2 = 0 by linear_combination -h0_2)).resolve_right ha2)
      have hμ1 : μ 1 = 1 := sub_eq_zero.mp
        ((mul_eq_zero.mp (show (μ 1 - 1) * a 2 = 0 by linear_combination -h1_2)).resolve_right ha2)
      ext j; fin_cases j <;> simp [hμ0, hμ1]
    · push Not at ha2
      have hxy : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
        by_contra hall; push Not at hall
        exact ha_ne (by ext i; fin_cases i <;> simp [hall.1, hall.2, ha2])
      have hμ0 : μ 0 = 1 := hxy.elim
        (fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp (show (μ 0 - 1) * a 0 = 0 by
          linear_combination -h0_0)).resolve_right h))
        (fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp (show (μ 0 - 1) * a 1 = 0 by
          linear_combination -h0_1)).resolve_right h))
      have hquad : (μ 1 - (Real.cos ϑ : ℂ)) ^ 2 + (Real.sin ϑ : ℂ) ^ 2 = 0 := hxy.elim
        (fun h ↦ (mul_eq_zero.mp (show ((μ 1 - (Real.cos ϑ : ℂ)) ^ 2 + (Real.sin ϑ : ℂ) ^ 2) *
          a 0 = 0 by linear_combination -(μ 1 - (Real.cos ϑ : ℂ)) * h1_0 -
            (Real.sin ϑ : ℂ) * h1_1)).resolve_right h)
        (fun h ↦ (mul_eq_zero.mp (show ((μ 1 - (Real.cos ϑ : ℂ)) ^ 2 + (Real.sin ϑ : ℂ) ^ 2) *
          a 1 = 0 by linear_combination (Real.sin ϑ : ℂ) * h1_0 -
            (μ 1 - (Real.cos ϑ : ℂ)) * h1_1)).resolve_right h)
      rcases mul_eq_zero.mp (show (μ 1 - (cInftyHEta ϑ : ℂ)) *
          (μ 1 - (((cInftyHEta ϑ)⁻¹ : Circle) : ℂ)) = 0 by
        rw [cInftyHEta_coe_eq, star_cInftyHEta_coe_eq]
        linear_combination hquad - (Real.sin ϑ : ℂ) ^ 2 * Complex.I_sq) with hη | hηs
      · right; left; ext j; fin_cases j <;> simp [hμ0, sub_eq_zero.mp hη]
      · right; right; ext j; fin_cases j <;> simp [hμ0, sub_eq_zero.mp hηs]
  · rcases h with rfl | rfl | rfl
    · exact ⟨cInftyHEigVec1, isJointEigenvector_iff.mp (isJointEigenvector_cInftyHEigVec1 ϑ)⟩
    · exact ⟨cInftyHEigVec2, isJointEigenvector_iff.mp (isJointEigenvector_cInftyHEigVec2 ϑ)⟩
    · exact ⟨cInftyHEigVec3, isJointEigenvector_iff.mp (isJointEigenvector_cInftyHEigVec3 ϑ)⟩

private theorem cInftyH_char_ext_generators
    {χ₁ χ₂ : PontryaginDual (Multiplicative CInftyHGroup)}
    (h10 : (χ₁ (Multiplicative.ofAdd ⟨1, 0⟩) : ℂ) = (χ₂ (Multiplicative.ofAdd ⟨1, 0⟩) : ℂ))
    (h01 : (χ₁ (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ) = (χ₂ (Multiplicative.ofAdd ⟨0, 1⟩) : ℂ)) :
    χ₁ = χ₂ := by
  ext g; set l := (Multiplicative.toAdd g).fst; set m := (Multiplicative.toAdd g).snd
  rw [show g = Multiplicative.ofAdd ⟨l, m⟩ from rfl, cInftyHGroup_ofAdd_decomp l m]
  simp only [map_mul, Circle.coe_mul, map_pow, map_zpow, Circle.coe_pow, Circle.coe_zpow, h10, h01]

/-- Example 5.1: The three joint spectral characters satisfy $\bar{\chi}_{\lambda_1} = \chi_{1,1}$,
$\bar{\chi}_{\lambda_2} = \chi_{0,\bar{\eta}}$, and $\bar{\chi}_{\lambda_3} = \chi_{0,\eta}$. -/
theorem jointSpectralChar_cInftyH_eq (ϑ : ℝ) :
    jointSpectralChar (isPointGroupGeneratingTuple_cInftyH ϑ)
        (mem_jointSpectrum_iff.mpr ⟨cInftyHEigVec1, isJointEigenvector_cInftyHEigVec1 ϑ⟩) =
        cInftyHChar 1 1 ∧
      jointSpectralChar (isPointGroupGeneratingTuple_cInftyH ϑ)
        (mem_jointSpectrum_iff.mpr ⟨cInftyHEigVec2, isJointEigenvector_cInftyHEigVec2 ϑ⟩) =
        cInftyHChar 0 (cInftyHEta ϑ)⁻¹ ∧
      jointSpectralChar (isPointGroupGeneratingTuple_cInftyH ϑ)
        (mem_jointSpectrum_iff.mpr ⟨cInftyHEigVec3, isJointEigenvector_cInftyHEigVec3 ϑ⟩) =
        cInftyHChar 0 (cInftyHEta ϑ) := by
  have hg := fun {μ} hμ j ↦ jointSpectralChar_coe_ofAdd_gen
    (isPointGroupGeneratingTuple_cInftyH ϑ) (μ := μ) hμ j
  have hμ1 := mem_jointSpectrum_iff.mpr ⟨cInftyHEigVec1, isJointEigenvector_cInftyHEigVec1 ϑ⟩
  have hμ2 := mem_jointSpectrum_iff.mpr ⟨cInftyHEigVec2, isJointEigenvector_cInftyHEigVec2 ϑ⟩
  have hμ3 := mem_jointSpectrum_iff.mpr ⟨cInftyHEigVec3, isJointEigenvector_cInftyHEigVec3 ϑ⟩
  refine ⟨cInftyH_char_ext_generators ?_ ?_, cInftyH_char_ext_generators ?_ ?_,
    cInftyH_char_ext_generators ?_ ?_⟩
  · have h := hg hμ1 0; rw [cInftyHGenPair_zero, Matrix.cons_val_zero] at h
    rw [h, cInftyHChar_coe_ofAdd]; simp [zmod2_val_one_cInftyH]
  · have h := hg hμ1 1; rw [cInftyHGenPair_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [h, cInftyHChar_coe_ofAdd]; simp
  · have h := hg hμ2 0; rw [cInftyHGenPair_zero, Matrix.cons_val_zero] at h
    rw [h, cInftyHChar_coe_ofAdd]; simp
  · have h := hg hμ2 1; rw [cInftyHGenPair_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [h, cInftyHChar_coe_ofAdd, ZMod.val_zero, zero_mul, pow_zero, one_mul, zpow_one,
      cInftyHEta_inv_coe_eq_star]
  · have h := hg hμ3 0; rw [cInftyHGenPair_zero, Matrix.cons_val_zero] at h
    rw [h, cInftyHChar_coe_ofAdd]; simp
  · have h := hg hμ3 1; rw [cInftyHGenPair_one, Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [h, cInftyHChar_coe_ofAdd, ZMod.val_zero, zero_mul, pow_zero, one_mul, zpow_one,
      cInftyHEta_inv_coe_eq_star, star_star]

/-- Example 5.1: The joint spectral points in the RUM spectrum are
$\Omega_{js}(\tau) = \{\chi_{1,1}, \chi_{0,\bar{\eta}}, \chi_{0,\eta}\}$. -/
theorem jointSpectralPoints_cInftyHTau (ϑ : ℝ) :
    jointSpectralPoints (cInftyHTau ϑ) =
      {cInftyHChar 1 1, cInftyHChar 0 (cInftyHEta ϑ)⁻¹, cInftyHChar 0 (cInftyHEta ϑ)} := by
  rw [jointSpectralPoints_eq_tuple (isPointGroupGeneratingTuple_cInftyH ϑ)]
  obtain ⟨h1, h2, h3⟩ := jointSpectralChar_cInftyH_eq ϑ
  ext χ; simp only [mem_jointSpectralPointsTuple_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨μ, hμ, hχ⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hχ; rcases (jointSpectrum_cInftyHTuple ϑ ▸ hμ) with rfl | rfl | rfl
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · rcases h with rfl | rfl | rfl
    · exact ⟨![-1, 1],
        mem_jointSpectrum_iff.mpr ⟨cInftyHEigVec1, isJointEigenvector_cInftyHEigVec1 ϑ⟩, h1⟩
    · exact ⟨![1, (cInftyHEta ϑ : ℂ)],
        mem_jointSpectrum_iff.mpr ⟨cInftyHEigVec2, isJointEigenvector_cInftyHEigVec2 ϑ⟩, h2⟩
    · exact ⟨![1, (((cInftyHEta ϑ)⁻¹ : Circle) : ℂ)],
        mem_jointSpectrum_iff.mpr ⟨cInftyHEigVec3, isJointEigenvector_cInftyHEigVec3 ϑ⟩, h3⟩

/-- Example 5.1: The three joint spectral $\chi$-symmetric vectors are the constant translations
with values $a_{\lambda_1}, a_{\lambda_2}, a_{\lambda_3}$. -/
theorem cInftyHGainFramework_chiSymVec_jointSpectral (ϑ : ℝ)
    (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)) (γ : CInftyHGroup) :
    (cInftyHGainFramework ϑ φ).chiSymVec (cInftyHChar 1 1) (constVec Unit cInftyHEigVec1) γ =
        constVec Unit cInftyHEigVec1 ∧
      (cInftyHGainFramework ϑ φ).chiSymVec (cInftyHChar 0 (cInftyHEta ϑ)⁻¹)
          (constVec Unit cInftyHEigVec2) γ = constVec Unit cInftyHEigVec2 ∧
      (cInftyHGainFramework ϑ φ).chiSymVec (cInftyHChar 0 (cInftyHEta ϑ))
          (constVec Unit cInftyHEigVec3) γ = constVec Unit cInftyHEigVec3 := by
  obtain ⟨h1, h2, h3⟩ := jointSpectralChar_cInftyH_eq ϑ
  have hc := fun {μ : Fin 2 → ℂ} {a : EuclideanSpace ℂ (Fin 3)}
      (hμ : μ ∈ jointSpectrum (dτTuple (cInftyHTau ϑ) cInftyHGenPair))
      (ha : IsJointEigenvector (dτTuple (cInftyHTau ϑ) cInftyHGenPair) μ a) ↦
    (cInftyHGainFramework ϑ φ).chiSymVec_jointSpectralChar_constVec_apply
      (isPointGroupGeneratingTuple_cInftyH ϑ) hμ ha γ
  exact ⟨h1 ▸ hc _ (isJointEigenvector_cInftyHEigVec1 ϑ),
    h2 ▸ hc _ (isJointEigenvector_cInftyHEigVec2 ϑ),
    h3 ▸ hc _ (isJointEigenvector_cInftyHEigVec3 ϑ)⟩

/-- Example 5.1: The three joint spectral $\chi$-symmetric vectors span the $3$-dimensional
translation space $Z_{\mathcal{G}_0}$. -/
theorem span_cInftyHJointSpectralVecs_eq_translationSubmodule (ϑ : ℝ)
    (φ : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ)) :
    Submodule.span ℂ
        {(cInftyHGainFramework ϑ φ).chiSymVec (cInftyHChar 1 1) (constVec Unit cInftyHEigVec1),
          (cInftyHGainFramework ϑ φ).chiSymVec (cInftyHChar 0 (cInftyHEta ϑ)⁻¹)
            (constVec Unit cInftyHEigVec2),
          (cInftyHGainFramework ϑ φ).chiSymVec (cInftyHChar 0 (cInftyHEta ϑ))
            (constVec Unit cInftyHEigVec3)} =
        (cInftyHGainFramework ϑ φ).translationSubmodule ∧
      Module.finrank ℂ (cInftyHGainFramework ϑ φ).translationSubmodule = 3 := by
  have htr : ∀ a : EuclideanSpace ℂ (Fin 3), a = (a 2) • cInftyHEigVec1 +
      ((a 1 + I * a 0) / 2) • cInftyHEigVec2 + ((a 1 - I * a 0) / 2) • cInftyHEigVec3 := fun a ↦ by
    ext i; fin_cases i <;> simp [cInftyHEigVec1_def, cInftyHEigVec2_def, cInftyHEigVec3_def]
    · linear_combination a 0 * Complex.I_sq
    · ring
  have htrEq : ∀ χ u,
      (∀ γ, (cInftyHGainFramework ϑ φ).chiSymVec χ (constVec Unit u) γ = constVec Unit u) →
      (cInftyHGainFramework ϑ φ).chiSymVec χ (constVec Unit u) =
        translationVec CInftyHGroup Unit u := fun χ u h ↦ by
    ext γ v i; rw [translationVec_apply]
    exact congrArg (fun x : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) ↦ x v i) (h γ)
  have h1eq := htrEq _ _ fun γ ↦ (cInftyHGainFramework_chiSymVec_jointSpectral ϑ φ γ).1
  have h2eq := htrEq _ _ fun γ ↦ (cInftyHGainFramework_chiSymVec_jointSpectral ϑ φ γ).2.1
  have h3eq := htrEq _ _ fun γ ↦ (cInftyHGainFramework_chiSymVec_jointSpectral ϑ φ γ).2.2
  refine ⟨le_antisymm (Submodule.span_le.mpr ?_) fun f hf ↦ ?_, by
    rw [GainFramework.finrank_translationSubmodule, finrank_euclideanSpace_fin]⟩
  · rintro f (rfl | rfl | rfl) <;>
      rw [SetLike.mem_coe, GainFramework.mem_translationSubmodule_iff,
        GainFramework.isTranslation_iff_exists_translationVec]
    · exact ⟨cInftyHEigVec1, h1eq⟩
    · exact ⟨cInftyHEigVec2, h2eq⟩
    · exact ⟨cInftyHEigVec3, h3eq⟩
  · rw [GainFramework.mem_translationSubmodule_iff,
      GainFramework.isTranslation_iff_exists_translationVec] at hf
    obtain ⟨a, rfl⟩ := hf
    rw [show translationVec CInftyHGroup Unit a =
        (a 2) • (cInftyHGainFramework ϑ φ).chiSymVec (cInftyHChar 1 1)
          (constVec Unit cInftyHEigVec1) +
        ((a 1 + I * a 0) / 2) • (cInftyHGainFramework ϑ φ).chiSymVec
          (cInftyHChar 0 (cInftyHEta ϑ)⁻¹) (constVec Unit cInftyHEigVec2) +
        ((a 1 - I * a 0) / 2) • (cInftyHGainFramework ϑ φ).chiSymVec
          (cInftyHChar 0 (cInftyHEta ϑ)) (constVec Unit cInftyHEigVec3) by
      rw [h1eq, h2eq, h3eq, ← translationVec_smul, ← translationVec_smul, ← translationVec_smul,
        ← translationVec_add, ← translationVec_add, ← htr a]]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-! ### Orbit placement $p$ and density on the two radius-$2$ circles $z = \pm 1$ -/

/-- The real vertex placement $p : \Gamma \to \mathbb{R}^3$ with
$p(v_{0,0}) = (-\sqrt{3}, -1, 1)$ and $p(v_{l,m}) = \tau(l, m) p(v_{0,0})$. -/
def cInftyHPlacement (ϑ : ℝ) (v : CInftyHGroup) : EuclideanSpace ℝ (Fin 3) :=
  cInftyHTauReal ϑ (Multiplicative.ofAdd v) (cInftyHVec3 (-Real.sqrt 3) (-1) 1)
theorem cInftyHPlacement_def (ϑ : ℝ) (v : CInftyHGroup) :
    cInftyHPlacement ϑ v =
      cInftyHTauReal ϑ (Multiplicative.ofAdd v) (cInftyHVec3 (-Real.sqrt 3) (-1) 1) := by rfl
/-- Closed-form trigonometric coordinates
$p(v_{l,m}) = (-2 \sin(\pi/3 + m\vartheta), -2 \cos(\pi/3 + m\vartheta), (-1)^l)$. -/
theorem cInftyHPlacement_eq_trig (ϑ : ℝ) (l : ZMod 2) (m : ℤ) :
    cInftyHPlacement ϑ ⟨l, m⟩ = cInftyHVec3
      (-2 * Real.sin (Real.pi / 3 + (m : ℝ) * ϑ))
      (-2 * Real.cos (Real.pi / 3 + (m : ℝ) * ϑ)) ((-1 : ℝ) ^ l.val) := by
  rw [cInftyHPlacement_def, cInftyHTauReal_ofAdd_apply, LinearIsometryEquiv.coe_mul,
    Function.comp_apply, cInftyHReflReal_pow_apply]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, cInftyHRotReal_apply, cInftyHVec3_zero, cInftyHVec3_one,
      Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
  · simp only [Fin.mk_one, cInftyHRotReal_apply, cInftyHVec3_zero, cInftyHVec3_one,
      Real.cos_add, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
  · simp
/-- Explicit value $p(v_{0,0}) = (-\sqrt{3}, -1, 1)$. -/
theorem cInftyHPlacement_zero_zero (ϑ : ℝ) :
    cInftyHPlacement ϑ ⟨0, 0⟩ = cInftyHVec3 (-Real.sqrt 3) (-1) 1 := by
  rw [cInftyHPlacement_def, cInftyHTauReal_ofAdd_apply]; simp [cInftyHRotReal_zero]
/-- Explicit value $p(v_{0,1}) = (-\sqrt{3}\cos\vartheta - \sin\vartheta,
\sqrt{3}\sin\vartheta - \cos\vartheta, 1)$. -/
theorem cInftyHPlacement_zero_one (ϑ : ℝ) :
    cInftyHPlacement ϑ ⟨0, 1⟩ = cInftyHVec3
      (-Real.sqrt 3 * Real.cos ϑ - Real.sin ϑ) (Real.sqrt 3 * Real.sin ϑ - Real.cos ϑ) 1 := by
  rw [cInftyHPlacement_def, cInftyHTauReal_zero_one]; ext i; fin_cases i <;> simp <;> ring
/-- Explicit value $p(v_{1,1}) = (-\sqrt{3}\cos\vartheta - \sin\vartheta,
\sqrt{3}\sin\vartheta - \cos\vartheta, -1)$. -/
theorem cInftyHPlacement_one_one (ϑ : ℝ) :
    cInftyHPlacement ϑ ⟨1, 1⟩ = cInftyHVec3
      (-Real.sqrt 3 * Real.cos ϑ - Real.sin ϑ) (Real.sqrt 3 * Real.sin ϑ - Real.cos ϑ) (-1) := by
  rw [cInftyHPlacement_def, cInftyHTauReal_one_one]; ext i; fin_cases i <;> simp <;> ring
/-- The union of the two horizontal circles of radius $2$ at height $z = \pm 1$. -/
def twoCircles : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) = 2 ∧ (x 2 = 1 ∨ x 2 = -1)}
theorem twoCircles_def :
    twoCircles = {x : EuclideanSpace ℝ (Fin 3) |
      Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) = 2 ∧ (x 2 = 1 ∨ x 2 = -1)} := by rfl
@[simp] theorem mem_twoCircles_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ twoCircles ↔ Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) = 2 ∧ (x 2 = 1 ∨ x 2 = -1) := by rfl
/-- The union `twoCircles` of two circles in $\mathbb{R}^3$ is closed. -/
theorem isClosed_twoCircles : IsClosed twoCircles :=
  (isClosed_eq ((((PiLp.continuous_apply 2 _ 0).pow 2).add
    ((PiLp.continuous_apply 2 _ 1).pow 2)).sqrt) continuous_const).inter
    ((isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const).union
      (isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const))
/-- Every placed vertex $p(v_{l,m})$ lies on the two radius-$2$ circles $z = \pm 1$. -/
theorem cInftyHPlacement_mem_twoCircles (ϑ : ℝ) (v : CInftyHGroup) :
    cInftyHPlacement ϑ v ∈ twoCircles := by
  rcases v with ⟨l, m⟩; rw [cInftyHPlacement_eq_trig, mem_twoCircles_iff]
  refine ⟨?_, ?_⟩
  · have hsum : (-2 * Real.sin (Real.pi / 3 + (m : ℝ) * ϑ)) ^ 2 +
        (-2 * Real.cos (Real.pi / 3 + (m : ℝ) * ϑ)) ^ 2 = 2 ^ 2 := by
      linear_combination 4 * Real.sin_sq_add_cos_sq (Real.pi / 3 + (m : ℝ) * ϑ)
    simp only [cInftyHVec3_zero, cInftyHVec3_one]; rw [hsum, Real.sqrt_sq (by norm_num)]
  · rcases zmod2_cases_cInftyH l with rfl | rfl; · left; simp
    · right; simp [zmod2_val_one_cInftyH]

/-- Section 5.1: When $\vartheta / (2\pi)$ is irrational, the image $p(V)$ of the vertex set is
dense in the union of the two radius-$2$ circles $z = \pm 1$. -/
theorem closure_range_cInftyHPlacement_eq_twoCircles {ϑ : ℝ}
    (hϑ : Irrational (ϑ / (2 * Real.pi))) :
    closure (Set.range (cInftyHPlacement ϑ)) = twoCircles := by
  refine Set.Subset.antisymm (closure_minimal (Set.range_subset_iff.mpr
    (cInftyHPlacement_mem_twoCircles ϑ)) isClosed_twoCircles) fun x hx ↦ ?_
  rw [mem_twoCircles_iff] at hx; obtain ⟨hrad, hz⟩ := hx
  have hsq : (x 0) ^ 2 + (x 1) ^ 2 = 4 := by
    have h := congrArg (fun r : ℝ ↦ r ^ 2) hrad; rw [Real.sq_sqrt (by positivity)] at h; linarith
  let w : ℂ := ⟨-x 1 / 2, -x 0 / 2⟩
  have hwnorm : ‖w‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [w, show (-x 1 / 2) * (-x 1 / 2) +
      (-x 0 / 2) * (-x 0 / 2) = 1 by linarith]
  have hcosφ : Real.cos (Complex.arg w) = -x 1 / 2 := by
    simpa [hwnorm] using Complex.cos_arg (show w ≠ 0 by intro hw; simp [hw] at hwnorm)
  have hsinφ : Real.sin (Complex.arg w) = -x 0 / 2 := by simpa [hwnorm] using Complex.sin_arg w
  obtain ⟨l, hl⟩ : ∃ l : ZMod 2, ((-1 : ℝ) ^ l.val) = x 2 := by
    rcases hz with h1 | hm1; · exact ⟨0, by simp [h1]⟩
    · exact ⟨1, by simp [zmod2_val_one_cInftyH, hm1]⟩
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    cInftyHVec3 (-2 * Real.sin (Real.pi / 3 + t)) (-2 * Real.cos (Real.pi / 3 + t))
      ((-1 : ℝ) ^ l.val)
  have hg_cont : Continuous g :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi_iff.mpr fun i ↦ by
      fin_cases i
      · exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.add continuous_id))
      · exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.add continuous_id))
      · exact continuous_const)
  have hg_resp : ∀ a b : ℝ,
      (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi)) → g a = g b := fun a b hab ↦ by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hab; obtain ⟨k, hk⟩ := hab
    have hba : b = a + (k : ℝ) * (2 * Real.pi) := by
      have hk' : (k : ℝ) * (2 * Real.pi) = -a + b := by simpa [zsmul_eq_mul] using hk
      linarith
    ext i; fin_cases i
    · simp only [Fin.zero_eta, g, cInftyHVec3_zero, hba, ← add_assoc, Real.sin_add_int_mul_two_pi]
    · simp only [Fin.mk_one, g, cInftyHVec3_one, hba, ← add_assoc, Real.cos_add_int_mul_two_pi]
    · rfl
  let F : AddCircle (2 * Real.pi) → EuclideanSpace ℝ (Fin 3) :=
    Quotient.lift g (fun a b hab ↦ hg_resp a b (Quotient.sound hab))
  have hdense : DenseRange (fun m : ℤ ↦ m • (ϑ : AddCircle (2 * Real.pi))) := by
    simpa using (AddCircle.denseRange_zsmul_coe_iff (a := ϑ) (p := 2 * Real.pi)).mpr hϑ
  have hmem_F : F ((Complex.arg w - Real.pi / 3 : ℝ) : AddCircle (2 * Real.pi)) ∈
      closure (Set.range (fun m : ℤ ↦ F (m • (ϑ : AddCircle (2 * Real.pi))))) := by
    have himg := image_closure_subset_closure_image (hg_cont.quotient_lift _)
      (Set.mem_image_of_mem F (hdense ((Complex.arg w - Real.pi / 3 : ℝ) : AddCircle _)))
    rwa [← Set.range_comp] at himg
  rw [show F ((Complex.arg w - Real.pi / 3 : ℝ) : AddCircle (2 * Real.pi)) = x by
    change g (Complex.arg w - Real.pi / 3) = x; ext i; fin_cases i
    · simp only [Fin.zero_eta, g, cInftyHVec3_zero, add_sub_cancel, hsinφ]; ring
    · simp only [Fin.mk_one, g, cInftyHVec3_one, add_sub_cancel, hcosφ]; ring
    · simp only [Fin.reduceFinMk, g, cInftyHVec3_two, hl]] at hmem_F
  refine closure_mono ?_ hmem_F
  rintro _ ⟨m, rfl⟩; refine ⟨⟨l, m⟩, ?_⟩; dsimp only
  rw [show m • (ϑ : AddCircle (2 * Real.pi)) = (((m : ℝ) * ϑ : ℝ) : AddCircle (2 * Real.pi)) by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]]
  exact cInftyHPlacement_eq_trig ϑ l m

/-! ### Example 5.2: Euclidean $C_{\infty h}$-gain framework and rotational flexes -/

/-- Bilinear dot-product functional $a \mapsto w_0 a_0 + w_1 a_1 + w_2 a_2$ on $\mathbb{C}^3$. -/
def cInftyHDotFunctional (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ (w 0 : ℂ) * a 0 + (w 1 : ℂ) * a 1 + (w 2 : ℂ) * a 2
      map_add' := fun a b ↦ by simp; ring
      map_smul' := fun c a ↦ by simp; ring }
@[simp, grind =] theorem cInftyHDotFunctional_apply (w : EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℂ (Fin 3)) :
    cInftyHDotFunctional w a = (w 0 : ℂ) * a 0 + (w 1 : ℂ) * a 1 + (w 2 : ℂ) * a 2 := by rfl

/-- The Euclidean edge functionals $\varphi_{e_1}(a) = (p(v_{0,0}) - p(v_{0,1})) \cdot a$ and
$\varphi_{e_2}(a) = (p(v_{0,0}) - p(v_{1,1})) \cdot a$ of Example 5.2. -/
def cInftyHEuclideanPhi (ϑ : ℝ) : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ) :=
  ![cInftyHDotFunctional (cInftyHPlacement ϑ ⟨0, 0⟩ - cInftyHPlacement ϑ ⟨0, 1⟩),
    cInftyHDotFunctional (cInftyHPlacement ϑ ⟨0, 0⟩ - cInftyHPlacement ϑ ⟨1, 1⟩)]

/-- Explicit coordinate formulas for the edge difference vectors of Example 5.2. -/
theorem cInftyHEuclidean_edge_vectors (ϑ : ℝ) :
    cInftyHPlacement ϑ ⟨0, 0⟩ - cInftyHPlacement ϑ ⟨0, 1⟩ = cInftyHVec3
        (-Real.sqrt 3 * (1 - Real.cos ϑ) + Real.sin ϑ)
        (-Real.sqrt 3 * Real.sin ϑ - (1 - Real.cos ϑ)) 0 ∧
      cInftyHPlacement ϑ ⟨0, 0⟩ - cInftyHPlacement ϑ ⟨1, 1⟩ = cInftyHVec3
        (-Real.sqrt 3 * (1 - Real.cos ϑ) + Real.sin ϑ)
        (-Real.sqrt 3 * Real.sin ϑ - (1 - Real.cos ϑ)) 2 := by
  rw [cInftyHPlacement_zero_zero, cInftyHPlacement_zero_one, cInftyHPlacement_one_one]
  constructor <;> (ext i; fin_cases i <;> simp <;> ring)

@[simp] theorem cInftyHEuclideanPhi_zero (ϑ : ℝ) (a : EuclideanSpace ℂ (Fin 3)) :
    cInftyHEuclideanPhi ϑ 0 a =
      ((-(Real.sqrt 3 : ℂ) * (1 - (Real.cos ϑ : ℂ)) + (Real.sin ϑ : ℂ)) * a 0) +
      ((-(Real.sqrt 3 : ℂ) * (Real.sin ϑ : ℂ) - (1 - (Real.cos ϑ : ℂ))) * a 1) := by
  simp only [cInftyHEuclideanPhi, Matrix.cons_val_zero, (cInftyHEuclidean_edge_vectors ϑ).1,
    cInftyHDotFunctional_apply, cInftyHVec3_zero, cInftyHVec3_one, cInftyHVec3_two]
  push_cast; ring

@[simp] theorem cInftyHEuclideanPhi_one (ϑ : ℝ) (a : EuclideanSpace ℂ (Fin 3)) :
    cInftyHEuclideanPhi ϑ 1 a =
      ((-(Real.sqrt 3 : ℂ) * (1 - (Real.cos ϑ : ℂ)) + (Real.sin ϑ : ℂ)) * a 0) +
      ((-(Real.sqrt 3 : ℂ) * (Real.sin ϑ : ℂ) - (1 - (Real.cos ϑ : ℂ))) * a 1) + 2 * a 2 := by
  simp only [cInftyHEuclideanPhi, Matrix.cons_val_one, Matrix.cons_val_zero,
    (cInftyHEuclidean_edge_vectors ϑ).2, cInftyHDotFunctional_apply, cInftyHVec3_zero,
    cInftyHVec3_one, cInftyHVec3_two]; push_cast; ring

/-- The Euclidean $C_{\infty h}$-gain framework of Example 5.2. -/
def cInftyHEuclideanGainFramework (ϑ : ℝ) :
    GainFramework CInftyHGroup Unit (Fin 2) (EuclideanSpace ℂ (Fin 3)) ℂ :=
  cInftyHGainFramework ϑ (cInftyHEuclideanPhi ϑ)
theorem cInftyHEuclideanGainFramework_def (ϑ : ℝ) :
    cInftyHEuclideanGainFramework ϑ = cInftyHGainFramework ϑ (cInftyHEuclideanPhi ϑ) := by rfl

/-- Example 5.2: Explicit entries of the $2 \times 3$ orbit matrix
$O_{\mathcal{G}_0}(\chi_{j,\omega})$. -/
theorem cInftyHEuclidean_orbitMatrix_apply (ϑ : ℝ) (j : ZMod 2) (ω : Circle)
    (a : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3))) :
    (cInftyHEuclideanGainFramework ϑ).orbitMatrix (cInftyHChar j ω) a 0 =
        ((Real.sqrt 3 : ℂ) * (1 + (ω : ℂ)) * ((Real.cos ϑ : ℂ) - 1) +
          (1 - (ω : ℂ)) * (Real.sin ϑ : ℂ)) * a () 0 +
        ((1 + (ω : ℂ)) * ((Real.cos ϑ : ℂ) - 1) -
          (Real.sqrt 3 : ℂ) * (1 - (ω : ℂ)) * (Real.sin ϑ : ℂ)) * a () 1 ∧
      (cInftyHEuclideanGainFramework ϑ).orbitMatrix (cInftyHChar j ω) a 1 =
        ((Real.sqrt 3 : ℂ) * (1 + (-1 : ℂ) ^ j.val * (ω : ℂ)) * ((Real.cos ϑ : ℂ) - 1) +
          (1 - (-1 : ℂ) ^ j.val * (ω : ℂ)) * (Real.sin ϑ : ℂ)) * a () 0 +
        ((1 + (-1 : ℂ) ^ j.val * (ω : ℂ)) * ((Real.cos ϑ : ℂ) - 1) -
          (Real.sqrt 3 : ℂ) * (1 - (-1 : ℂ) ^ j.val * (ω : ℂ)) * (Real.sin ϑ : ℂ)) * a () 1 +
        (2 * (1 + (-1 : ℂ) ^ j.val * (ω : ℂ))) * a () 2 := by
  have hcs : (Real.cos ϑ : ℂ) ^ 2 + (Real.sin ϑ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ϑ
  rw [cInftyHEuclideanGainFramework_def]
  constructor
  · rw [cInftyH_orbitMatrix_apply_zero, cInftyHEuclideanPhi_zero]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cInftyHRot_apply,
      cInftyHVec3_zero, cInftyHVec3_one]
    linear_combination (-(Real.sqrt 3 : ℂ) * (ω : ℂ) * a () 0 - (ω : ℂ) * a () 1) * hcs
  · rw [cInftyH_orbitMatrix_apply_one, cInftyHEuclideanPhi_one]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cInftyHRefl_apply, cInftyHRot_apply,
      cInftyHVec3_zero, cInftyHVec3_one, cInftyHVec3_two]
    linear_combination (-(Real.sqrt 3 : ℂ) * ((-1 : ℂ) ^ j.val * (ω : ℂ)) * a () 0 -
      ((-1 : ℂ) ^ j.val * (ω : ℂ)) * a () 1) * hcs

private theorem cInftyH_span_ker_eq_of_triangular {ϑ : ℝ} {j : ZMod 2} {ω : Circle}
    {u : EuclideanSpace ℂ (Fin 3)} (hu_ker : (cInftyHEuclideanGainFramework ϑ).orbitMatrix
      (cInftyHChar j ω) (constVec Unit u) = 0) (hu_ne : u ≠ 0)
    (hr01 : (1 + (ω : ℂ)) * ((Real.cos ϑ : ℂ) - 1) -
      (Real.sqrt 3 : ℂ) * (1 - (ω : ℂ)) * (Real.sin ϑ : ℂ) ≠ 0)
    (hr12 : 2 * (1 + (-1 : ℂ) ^ j.val * (ω : ℂ)) ≠ 0) :
    Submodule.span ℂ {constVec Unit u} =
      LinearMap.ker ((cInftyHEuclideanGainFramework ϑ).orbitMatrix
        (cInftyHChar j ω)).toLinearMap := by
  let f := ((cInftyHEuclideanGainFramework ϑ).orbitMatrix (cInftyHChar j ω)).toLinearMap
  have hsurj : Function.Surjective f := fun y ↦ by
    let r01 : ℂ := (1 + (ω : ℂ)) * ((Real.cos ϑ : ℂ) - 1) -
      (Real.sqrt 3 : ℂ) * (1 - (ω : ℂ)) * (Real.sin ϑ : ℂ)
    let r11 : ℂ := (1 + (-1 : ℂ) ^ j.val * (ω : ℂ)) * ((Real.cos ϑ : ℂ) - 1) -
      (Real.sqrt 3 : ℂ) * (1 - (-1 : ℂ) ^ j.val * (ω : ℂ)) * (Real.sin ϑ : ℂ)
    let r12 : ℂ := 2 * (1 + (-1 : ℂ) ^ j.val * (ω : ℂ))
    let x1 : ℂ := y 0 / r01; let x2 : ℂ := (y 1 - r11 * x1) / r12
    refine ⟨constVec Unit (cInftyHVec3 0 x1 x2), ?_⟩
    ext e; obtain ⟨h0, h1⟩ := cInftyHEuclidean_orbitMatrix_apply ϑ j ω
      (constVec Unit (cInftyHVec3 0 x1 x2))
    fin_cases e
    · change f _ 0 = y 0; rw [show f _ 0 = _ from h0]
      simp only [constVec_apply, cInftyHVec3_zero, cInftyHVec3_one, mul_zero, zero_add]
      exact mul_div_cancel₀ _ hr01
    · change f _ 1 = y 1; rw [show f _ 1 = _ from h1]
      simp only [constVec_apply, cInftyHVec3_zero, cInftyHVec3_one, cInftyHVec3_two, mul_zero,
        zero_add]
      change r11 * x1 + r12 * ((y 1 - r11 * x1) / r12) = y 1; rw [mul_div_cancel₀ _ hr12]; ring
  have hdim : Module.finrank ℂ (LinearMap.ker f) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_piLp_fin2_cInftyH,
      finrank_piLp_unit_cInftyH] at hrn; omega
  have hfinW : FiniteDimensional ℂ (LinearMap.ker f) := Module.finite_of_finrank_pos (by omega)
  exact Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hu_ker)))
    (by rw [finrank_span_singleton ((constVec_ne_zero_iff Unit).mpr hu_ne), hdim])

/-- The kernel generator $u_{0,1} = (1, -\sqrt{3}, 0)$ of Example 5.2. -/
def cInftyHEuclU01 : EuclideanSpace ℂ (Fin 3) := cInftyHVec3 1 (-(Real.sqrt 3 : ℂ)) 0
/-- The kernel generator $u_{1,\eta} = (i, 1, 2 e^{i\pi/3})$ of Example 5.2. -/
def cInftyHEuclU1Eta : EuclideanSpace ℂ (Fin 3) :=
  cInftyHVec3 I 1 (2 * Complex.exp (Real.pi * I / 3))
/-- The kernel generator $u_{1,\bar{\eta}} = (-i, 1, 2 e^{-i\pi/3})$ of Example 5.2. -/
def cInftyHEuclU1StarEta : EuclideanSpace ℂ (Fin 3) :=
  cInftyHVec3 (-I) 1 (2 * Complex.exp (-(Real.pi * I / 3)))
theorem cInftyHEuclU01_def : cInftyHEuclU01 = cInftyHVec3 1 (-(Real.sqrt 3 : ℂ)) 0 := by rfl
theorem cInftyHEuclU1Eta_def :
    cInftyHEuclU1Eta = cInftyHVec3 I 1 (2 * Complex.exp (Real.pi * I / 3)) := by rfl
theorem cInftyHEuclU1StarEta_def :
    cInftyHEuclU1StarEta = cInftyHVec3 (-I) 1 (2 * Complex.exp (-(Real.pi * I / 3))) := by rfl

private theorem cInftyH_exp_neg_pi_div_three :
    Complex.exp (-(Real.pi * I / 3)) = (starRingEnd ℂ) (Complex.exp (Real.pi * I / 3)) := by
  rw [← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

private theorem cInftyHEucl_orbitMatrix_01_ker (ϑ : ℝ) :
    (cInftyHEuclideanGainFramework ϑ).orbitMatrix (cInftyHChar 0 1)
      (constVec Unit cInftyHEuclU01) = 0 := by
  ext e; obtain ⟨h0, h1⟩ := cInftyHEuclidean_orbitMatrix_apply ϑ 0 1 (constVec Unit cInftyHEuclU01)
  fin_cases e
  · change (cInftyHEuclideanGainFramework ϑ).orbitMatrix (cInftyHChar 0 1) _ 0 = 0
    rw [h0]; simp [cInftyHEuclU01_def]; ring
  · change (cInftyHEuclideanGainFramework ϑ).orbitMatrix (cInftyHChar 0 1) _ 1 = 0
    rw [h1]; simp [cInftyHEuclU01_def]; ring

private theorem cInftyHEucl_orbitMatrix_1Eta_ker (ϑ : ℝ) :
    (cInftyHEuclideanGainFramework ϑ).orbitMatrix (cInftyHChar 1 (cInftyHEta ϑ))
      (constVec Unit cInftyHEuclU1Eta) = 0 := by
  have hcs : (Real.cos ϑ : ℂ) ^ 2 + (Real.sin ϑ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ϑ
  have hη0 : (1 + (cInftyHEta ϑ : ℂ)) * ((Real.cos ϑ : ℂ) - 1) +
      I * (1 - (cInftyHEta ϑ : ℂ)) * (Real.sin ϑ : ℂ) = 0 := by
    rw [cInftyHEta_coe_eq]; linear_combination hcs - (Real.sin ϑ : ℂ) ^ 2 * Complex.I_sq
  have hη1 : (1 - (cInftyHEta ϑ : ℂ)) * ((Real.cos ϑ : ℂ) + 1) +
      I * (1 + (cInftyHEta ϑ : ℂ)) * (Real.sin ϑ : ℂ) = 0 := by
    rw [cInftyHEta_coe_eq]; linear_combination -hcs + (Real.sin ϑ : ℂ) ^ 2 * Complex.I_sq
  have hexp : 2 * Complex.exp (Real.pi * I / 3) = 1 + (Real.sqrt 3 : ℂ) * I := by
    rw [show (Real.pi : ℂ) * I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three]; push_cast; ring
  ext e; obtain ⟨h0, h1⟩ := cInftyHEuclidean_orbitMatrix_apply ϑ 1 (cInftyHEta ϑ)
    (constVec Unit cInftyHEuclU1Eta)
  fin_cases e
  · change (cInftyHEuclideanGainFramework ϑ).orbitMatrix (cInftyHChar 1 (cInftyHEta ϑ)) _ 0 = 0
    rw [h0]; simp only [constVec_apply, cInftyHEuclU1Eta_def, cInftyHVec3_zero, cInftyHVec3_one]
    linear_combination (1 + (Real.sqrt 3 : ℂ) * I) * hη0 -
      (Real.sqrt 3 : ℂ) * (1 - (cInftyHEta ϑ : ℂ)) * (Real.sin ϑ : ℂ) * Complex.I_sq
  · change (cInftyHEuclideanGainFramework ϑ).orbitMatrix (cInftyHChar 1 (cInftyHEta ϑ)) _ 1 = 0
    rw [h1]; simp only [constVec_apply, cInftyHEuclU1Eta_def, cInftyHVec3_zero, cInftyHVec3_one,
      cInftyHVec3_two, zmod2_val_one_cInftyH, pow_one, neg_one_mul, hexp]
    linear_combination (1 + (Real.sqrt 3 : ℂ) * I) * hη1 -
      (Real.sqrt 3 : ℂ) * (1 + (cInftyHEta ϑ : ℂ)) * (Real.sin ϑ : ℂ) * Complex.I_sq

private theorem cInftyHEucl_orbitMatrix_1StarEta_ker (ϑ : ℝ) :
    (cInftyHEuclideanGainFramework ϑ).orbitMatrix (cInftyHChar 1 (cInftyHEta ϑ)⁻¹)
      (constVec Unit cInftyHEuclU1StarEta) = 0 := by
  have hker := cInftyHEucl_orbitMatrix_1Eta_ker ϑ
  obtain ⟨h0, h1⟩ := cInftyHEuclidean_orbitMatrix_apply ϑ 1 (cInftyHEta ϑ)⁻¹
    (constVec Unit cInftyHEuclU1StarEta)
  obtain ⟨g0, g1⟩ := cInftyHEuclidean_orbitMatrix_apply ϑ 1 (cInftyHEta ϑ)
    (constVec Unit cInftyHEuclU1Eta)
  ext e; have hke := congrArg (fun v : PiLp 2 (fun _ : Fin 2 ↦ ℂ) ↦ v e) hker
  have hconj : (cInftyHEuclideanGainFramework ϑ).orbitMatrix (cInftyHChar 1 (cInftyHEta ϑ)⁻¹)
      (constVec Unit cInftyHEuclU1StarEta) e =
    star ((cInftyHEuclideanGainFramework ϑ).orbitMatrix (cInftyHChar 1 (cInftyHEta ϑ))
      (constVec Unit cInftyHEuclU1Eta) e) := by
    fin_cases e
    · change (cInftyHEuclideanGainFramework ϑ).orbitMatrix _ _ 0 =
        star ((cInftyHEuclideanGainFramework ϑ).orbitMatrix _ _ 0)
      rw [h0, g0]; simp only [constVec_apply, cInftyHEuclU1StarEta_def, cInftyHEuclU1Eta_def,
        cInftyHVec3_zero, cInftyHVec3_one, cInftyHEta_inv_coe_eq_star, Complex.star_def, map_add,
        map_sub, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I]
    · change (cInftyHEuclideanGainFramework ϑ).orbitMatrix _ _ 1 =
        star ((cInftyHEuclideanGainFramework ϑ).orbitMatrix _ _ 1)
      rw [h1, g1]; simp only [constVec_apply, cInftyHEuclU1StarEta_def, cInftyHEuclU1Eta_def,
        cInftyHVec3_zero, cInftyHVec3_one, cInftyHVec3_two, cInftyHEta_inv_coe_eq_star,
        Complex.star_def, map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I, cInftyH_exp_neg_pi_div_three]
  rw [hconj, hke]; simp

/-- Example 5.2: For irrational $\vartheta / (2\pi)$, $u_{0,1} = (1, -\sqrt{3}, 0)$ spans
$\ker O_{\mathcal{G}_0}(\chi_{0,1})$. -/
theorem ker_cInftyHEuclidean_orbitMatrix_01 {ϑ : ℝ} (hϑ : Irrational (ϑ / (2 * Real.pi))) :
    Submodule.span ℂ {constVec Unit cInftyHEuclU01} =
      LinearMap.ker ((cInftyHEuclideanGainFramework ϑ).orbitMatrix
        (cInftyHChar 0 1)).toLinearMap := by
  refine cInftyH_span_ker_eq_of_triangular (cInftyHEucl_orbitMatrix_01_ker ϑ)
    (cInftyHVec3_ne_zero (Or.inl one_ne_zero)) ?_ (by simp)
  simp only [Circle.coe_one, sub_self, mul_zero, zero_mul, sub_zero]
  refine mul_ne_zero (by norm_num) fun h ↦ cos_ne_one_of_irrational_div_two_pi hϑ ?_
  have hre := congrArg Complex.re h
  rw [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
  exact sub_eq_zero.mp hre

/-- Example 5.2: For irrational $\vartheta / (2\pi)$, $u_{1,\eta} = (i, 1, 2 e^{i\pi/3})$ spans
$\ker O_{\mathcal{G}_0}(\chi_{1,\eta})$. -/
theorem ker_cInftyHEuclidean_orbitMatrix_1Eta {ϑ : ℝ} (hϑ : Irrational (ϑ / (2 * Real.pi))) :
    Submodule.span ℂ {constVec Unit cInftyHEuclU1Eta} =
      LinearMap.ker ((cInftyHEuclideanGainFramework ϑ).orbitMatrix
        (cInftyHChar 1 (cInftyHEta ϑ))).toLinearMap := by
  have hcs : (Real.cos ϑ : ℂ) ^ 2 + (Real.sin ϑ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ϑ
  have hsin_ne : (Real.sin ϑ : ℂ) ≠ 0 := by exact_mod_cast sin_ne_zero_of_irrational_div_two_pi hϑ
  have h1mη_ne : (1 : ℂ) - (cInftyHEta ϑ : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (cInftyHEta_ne_one_of_irrational hϑ).symm
  refine cInftyH_span_ker_eq_of_triangular (cInftyHEucl_orbitMatrix_1Eta_ker ϑ)
    (cInftyHVec3_ne_zero (Or.inr (Or.inl one_ne_zero))) ?_ ?_
  · rw [show (1 + (cInftyHEta ϑ : ℂ)) * ((Real.cos ϑ : ℂ) - 1) -
        (Real.sqrt 3 : ℂ) * (1 - (cInftyHEta ϑ : ℂ)) * (Real.sin ϑ : ℂ) =
        (-(I : ℂ) - (Real.sqrt 3 : ℂ)) * (1 - (cInftyHEta ϑ : ℂ)) * (Real.sin ϑ : ℂ) by
      rw [cInftyHEta_coe_eq]; linear_combination hcs - (Real.sin ϑ : ℂ) ^ 2 * Complex.I_sq]
    exact mul_ne_zero (mul_ne_zero (fun h ↦ by simpa using congrArg Complex.im h) h1mη_ne) hsin_ne
  · simp only [zmod2_val_one_cInftyH, pow_one, neg_one_mul]
    exact mul_ne_zero two_ne_zero (by simpa [sub_eq_add_neg] using h1mη_ne)

/-- Example 5.2: For irrational $\vartheta / (2\pi)$, $u_{1,\bar{\eta}} = (-i, 1, 2 e^{-i\pi/3})$
spans $\ker O_{\mathcal{G}_0}(\chi_{1,\bar{\eta}})$. -/
theorem ker_cInftyHEuclidean_orbitMatrix_1StarEta {ϑ : ℝ} (hϑ : Irrational (ϑ / (2 * Real.pi))) :
    Submodule.span ℂ {constVec Unit cInftyHEuclU1StarEta} =
      LinearMap.ker ((cInftyHEuclideanGainFramework ϑ).orbitMatrix
        (cInftyHChar 1 (cInftyHEta ϑ)⁻¹)).toLinearMap := by
  have hcs : (Real.cos ϑ : ℂ) ^ 2 + (Real.sin ϑ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ϑ
  have hsin_ne : (Real.sin ϑ : ℂ) ≠ 0 := by exact_mod_cast sin_ne_zero_of_irrational_div_two_pi hϑ
  have h1ms_ne : (1 : ℂ) - (((cInftyHEta ϑ)⁻¹ : Circle) : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (star_cInftyHEta_ne_one_of_irrational hϑ).symm
  refine cInftyH_span_ker_eq_of_triangular (cInftyHEucl_orbitMatrix_1StarEta_ker ϑ)
    (cInftyHVec3_ne_zero (Or.inr (Or.inl one_ne_zero))) ?_ ?_
  · rw [show (1 + (((cInftyHEta ϑ)⁻¹ : Circle) : ℂ)) * ((Real.cos ϑ : ℂ) - 1) -
        (Real.sqrt 3 : ℂ) * (1 - (((cInftyHEta ϑ)⁻¹ : Circle) : ℂ)) * (Real.sin ϑ : ℂ) =
        ((I : ℂ) - (Real.sqrt 3 : ℂ)) * (1 - (((cInftyHEta ϑ)⁻¹ : Circle) : ℂ)) *
          (Real.sin ϑ : ℂ) by
      rw [star_cInftyHEta_coe_eq]; linear_combination hcs - (Real.sin ϑ : ℂ) ^ 2 * Complex.I_sq]
    exact mul_ne_zero (mul_ne_zero (fun h ↦ by simpa using congrArg Complex.im h) h1ms_ne) hsin_ne
  · simp only [zmod2_val_one_cInftyH, pow_one, neg_one_mul]
    exact mul_ne_zero two_ne_zero (by simpa [sub_eq_add_neg] using h1ms_ne)

/-- Explicit real-part extraction of a vector in `EuclideanSpace ℂ (Fin 3)`. -/
def cInftyHVec3Re (a : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cInftyHVec3 (a 0).re (a 1).re (a 2).re
/-- Explicit imaginary-part extraction of a vector in `EuclideanSpace ℂ (Fin 3)`. -/
def cInftyHVec3Im (a : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cInftyHVec3 (a 0).im (a 1).im (a 2).im
@[simp, grind =] theorem cInftyHVec3Re_apply (a : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    cInftyHVec3Re a i = (a i).re := by fin_cases i <;> rfl
@[simp, grind =] theorem cInftyHVec3Im_apply (a : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    cInftyHVec3Im a i = (a i).im := by fin_cases i <;> rfl

/-- Example 5.2: $z(\chi_{0,1}, u_{0,1})$ is a twisted almost periodic flex. -/
theorem cInftyHEuclidean_z01_isTwistedAPFlex (ϑ : ℝ) :
    (cInftyHEuclideanGainFramework ϑ).IsTwistedAPFlex
      ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 0 1)
        (constVec Unit cInftyHEuclU01)) :=
  GainFramework.chiSymVec_mem_twistedAPFlexSubmodule _
    ((GainFramework.isChiSymFlex_iff _).mpr (cInftyHEucl_orbitMatrix_01_ker ϑ))
/-- Example 5.2: $z(\chi_{1,\eta}, u_{1,\eta})$ is a twisted almost periodic flex. -/
theorem cInftyHEuclidean_z1Eta_isTwistedAPFlex (ϑ : ℝ) :
    (cInftyHEuclideanGainFramework ϑ).IsTwistedAPFlex
      ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
        (constVec Unit cInftyHEuclU1Eta)) :=
  GainFramework.chiSymVec_mem_twistedAPFlexSubmodule _
    ((GainFramework.isChiSymFlex_iff _).mpr (cInftyHEucl_orbitMatrix_1Eta_ker ϑ))
/-- Example 5.2: $z(\chi_{1,\bar{\eta}}, u_{1,\bar{\eta}})$ is a twisted almost periodic flex. -/
theorem cInftyHEuclidean_z1StarEta_isTwistedAPFlex (ϑ : ℝ) :
    (cInftyHEuclideanGainFramework ϑ).IsTwistedAPFlex
      ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ)⁻¹)
        (constVec Unit cInftyHEuclU1StarEta)) :=
  GainFramework.chiSymVec_mem_twistedAPFlexSubmodule _
    ((GainFramework.isChiSymFlex_iff _).mpr (cInftyHEucl_orbitMatrix_1StarEta_ker ϑ))

/-- Example 5.2: Explicit vertex components of $z(\chi_{0,1}, u_{0,1})$: purely real and equal to
$e_z \times p(v_{l,m})$ (anticlockwise infinitesimal rotation about the $z$-axis). -/
theorem cInftyHEuclidean_z01_components (ϑ : ℝ) (l : ZMod 2) (m : ℤ) :
    (cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 0 1)
        (constVec Unit cInftyHEuclU01) ⟨l, m⟩ () =
      cInftyHVec3 ((2 * Real.cos (Real.pi / 3 + (m : ℝ) * ϑ) : ℝ) : ℂ)
        ((-2 * Real.sin (Real.pi / 3 + (m : ℝ) * ϑ) : ℝ) : ℂ) 0 ∧
    cInftyHVec3Re ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 0 1)
        (constVec Unit cInftyHEuclU01) ⟨l, m⟩ ()) =
      WithLp.toLp 2 (crossProduct ![0, 0, (1 : ℝ)] (cInftyHPlacement ϑ ⟨l, m⟩).ofLp) ∧
    cInftyHVec3Im ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 0 1)
        (constVec Unit cInftyHEuclU01) ⟨l, m⟩ ()) = 0 := by
  have hcomp : (cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 0 1)
      (constVec Unit cInftyHEuclU01) ⟨l, m⟩ () =
    cInftyHVec3 ((2 * Real.cos (Real.pi / 3 + (m : ℝ) * ϑ) : ℝ) : ℂ)
      ((-2 * Real.sin (Real.pi / 3 + (m : ℝ) * ϑ) : ℝ) : ℂ) 0 := by
    rw [GainFramework.chiSymVec_apply, constVec_apply, cInftyHEuclideanGainFramework_def,
      cInftyHGainFramework_def, cInftyHChar_coe_ofAdd, dτ_cInftyHTau_ofAdd_apply,
      LinearIsometryEquiv.coe_mul, Function.comp_apply, cInftyHRefl_pow_apply]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, ZMod.val_zero, zero_mul, pow_zero, Circle.coe_one, one_zpow,
        mul_one, one_smul, cInftyHRot_apply, cInftyHEuclU01_def, cInftyHVec3_zero, cInftyHVec3_one,
        Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
    · simp only [Fin.mk_one, ZMod.val_zero, zero_mul, pow_zero, Circle.coe_one, one_zpow,
        mul_one, one_smul, cInftyHRot_apply, cInftyHEuclU01_def, cInftyHVec3_zero, cInftyHVec3_one,
        Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
    · simp [cInftyHEuclU01_def]
  refine ⟨hcomp, ?_, ?_⟩
  · have hre : cInftyHVec3Re ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 0 1)
        (constVec Unit cInftyHEuclU01) ⟨l, m⟩ ()) = cInftyHVec3
        (2 * Real.cos (Real.pi / 3 + (m : ℝ) * ϑ)) (-2 * Real.sin (Real.pi / 3 + (m : ℝ) * ϑ)) 0 :=
      by rw [hcomp]; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        cInftyHVec3Re_apply, cInftyHVec3_zero, cInftyHVec3_one, cInftyHVec3_two,
        Complex.ofReal_re, Complex.zero_re]
    rw [hre, cInftyHPlacement_eq_trig]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [hcomp]; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      cInftyHVec3Im_apply, cInftyHVec3_zero, cInftyHVec3_one, cInftyHVec3_two,
      PiLp.zero_apply, Complex.ofReal_im, Complex.zero_im]

/-- Example 5.2: Explicit vertex components of $z(\chi_{1,\eta}, u_{1,\eta})$:
$z_{(l,m)} = (i(-1)^l, (-1)^l, 2\eta^m e^{i\pi/3})$, with real part $-e_x \times p(v_{l,m})$
(rotation about the $x$-axis) and imaginary part $e_y \times p(v_{l,m})$ ($y$-axis). -/
theorem cInftyHEuclidean_z1Eta_components (ϑ : ℝ) (l : ZMod 2) (m : ℤ) :
    (cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
        (constVec Unit cInftyHEuclU1Eta) ⟨l, m⟩ () =
      cInftyHVec3 (I * (-1 : ℂ) ^ l.val) ((-1 : ℂ) ^ l.val)
        (2 * (cInftyHEta ϑ : ℂ) ^ m * Complex.exp (Real.pi * I / 3)) ∧
    cInftyHVec3Re ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
        (constVec Unit cInftyHEuclU1Eta) ⟨l, m⟩ ()) =
      cInftyHVec3 0 ((-1 : ℝ) ^ l.val) (2 * Real.cos (Real.pi / 3 + (m : ℝ) * ϑ)) ∧
    cInftyHVec3Re ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
        (constVec Unit cInftyHEuclU1Eta) ⟨l, m⟩ ()) =
      WithLp.toLp 2 (crossProduct ![(-1 : ℝ), 0, 0] (cInftyHPlacement ϑ ⟨l, m⟩).ofLp) ∧
    cInftyHVec3Im ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
        (constVec Unit cInftyHEuclU1Eta) ⟨l, m⟩ ()) =
      cInftyHVec3 ((-1 : ℝ) ^ l.val) 0 (2 * Real.sin (Real.pi / 3 + (m : ℝ) * ϑ)) ∧
    cInftyHVec3Im ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
        (constVec Unit cInftyHEuclU1Eta) ⟨l, m⟩ ()) =
      WithLp.toLp 2 (crossProduct ![0, (1 : ℝ), 0] (cInftyHPlacement ϑ ⟨l, m⟩).ofLp) := by
  have hcs : (Real.cos ((m : ℝ) * ϑ) : ℂ) ^ 2 + (Real.sin ((m : ℝ) * ϑ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq ((m : ℝ) * ϑ)
  have hηm : (cInftyHEta ϑ : ℂ) ^ m =
      (Real.cos ((m : ℝ) * ϑ) : ℂ) + (Real.sin ((m : ℝ) * ϑ) : ℂ) * I := by
    rw [cInftyHEta_zpow_coe, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hsq1 : ((-1 : ℂ) ^ l.val) * ((-1 : ℂ) ^ l.val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hcomp : (cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
      (constVec Unit cInftyHEuclU1Eta) ⟨l, m⟩ () =
    cInftyHVec3 (I * (-1 : ℂ) ^ l.val) ((-1 : ℂ) ^ l.val)
      (2 * (cInftyHEta ϑ : ℂ) ^ m * Complex.exp (Real.pi * I / 3)) := by
    rw [GainFramework.chiSymVec_apply, constVec_apply, cInftyHEuclideanGainFramework_def,
      cInftyHGainFramework_def, cInftyHChar_coe_ofAdd, dτ_cInftyHTau_ofAdd_apply,
      LinearIsometryEquiv.coe_mul, Function.comp_apply, cInftyHRefl_pow_apply]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, zmod2_val_one_cInftyH, one_mul, PiLp.smul_apply, smul_eq_mul,
        cInftyHRot_apply, cInftyHEuclU1Eta_def, cInftyHVec3_zero, cInftyHVec3_one, hηm]
      linear_combination (-1 : ℂ) ^ l.val * I * hcs + (-1 : ℂ) ^ l.val *
        (Real.cos ((m : ℝ) * ϑ) : ℂ) * (Real.sin ((m : ℝ) * ϑ) : ℂ) * Complex.I_sq
    · simp only [Fin.mk_one, zmod2_val_one_cInftyH, one_mul, PiLp.smul_apply, smul_eq_mul,
        cInftyHRot_apply, cInftyHEuclU1Eta_def, cInftyHVec3_zero, cInftyHVec3_one, hηm]
      linear_combination (-1 : ℂ) ^ l.val * hcs -
        (-1 : ℂ) ^ l.val * (Real.sin ((m : ℝ) * ϑ) : ℂ) ^ 2 * Complex.I_sq
    · simp only [Fin.reduceFinMk, zmod2_val_one_cInftyH, one_mul, PiLp.smul_apply, smul_eq_mul,
        cInftyHRot_apply, cInftyHEuclU1Eta_def, cInftyHVec3_two]
      linear_combination 2 * (cInftyHEta ϑ : ℂ) ^ m * Complex.exp (Real.pi * I / 3) * hsq1
  have h2exp : 2 * (cInftyHEta ϑ : ℂ) ^ m * Complex.exp (Real.pi * I / 3) =
      ((2 * Real.cos (Real.pi / 3 + (m : ℝ) * ϑ) : ℝ) : ℂ) +
      ((2 * Real.sin (Real.pi / 3 + (m : ℝ) * ϑ) : ℝ) : ℂ) * I := by
    rw [cInftyHEta_zpow_coe, mul_assoc, ← Complex.exp_add,
      show ((((m : ℝ) * ϑ : ℝ) : ℂ) * I + (Real.pi : ℂ) * I / 3) =
        ((Real.pi / 3 + (m : ℝ) * ϑ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hsign : (-1 : ℂ) ^ l.val = (((-1 : ℝ) ^ l.val : ℝ) : ℂ) := by push_cast; rfl
  have hre : cInftyHVec3Re ((cInftyHEuclideanGainFramework ϑ).chiSymVec
      (cInftyHChar 1 (cInftyHEta ϑ)) (constVec Unit cInftyHEuclU1Eta) ⟨l, m⟩ ()) =
    cInftyHVec3 0 ((-1 : ℝ) ^ l.val) (2 * Real.cos (Real.pi / 3 + (m : ℝ) * ϑ)) := by
    rw [hcomp, h2exp, hsign]; ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cInftyHVec3Re_apply, cInftyHVec3_zero,
        cInftyHVec3_one, cInftyHVec3_two, Complex.mul_re, Complex.add_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have him : cInftyHVec3Im ((cInftyHEuclideanGainFramework ϑ).chiSymVec
      (cInftyHChar 1 (cInftyHEta ϑ)) (constVec Unit cInftyHEuclU1Eta) ⟨l, m⟩ ()) =
    cInftyHVec3 ((-1 : ℝ) ^ l.val) 0 (2 * Real.sin (Real.pi / 3 + (m : ℝ) * ϑ)) := by
    rw [hcomp, h2exp, hsign]; ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cInftyHVec3Im_apply, cInftyHVec3_zero,
        cInftyHVec3_one, cInftyHVec3_two, Complex.mul_im, Complex.add_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  exact ⟨hcomp, hre, by rw [hre, cInftyHPlacement_eq_trig]; ext i; fin_cases i <;>
    simp [crossProduct], him, by rw [him, cInftyHPlacement_eq_trig]; ext i; fin_cases i <;>
    simp [crossProduct]⟩

/-- Example 5.2: Explicit vertex components of $z(\chi_{1,\bar{\eta}}, u_{1,\bar{\eta}})$,
matching componentwise the complex conjugates of $z(\chi_{1,\eta}, u_{1,\eta})$. -/
theorem cInftyHEuclidean_z1StarEta_components (ϑ : ℝ) (l : ZMod 2) (m : ℤ) :
    (cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ)⁻¹)
        (constVec Unit cInftyHEuclU1StarEta) ⟨l, m⟩ () =
      cInftyHVec3 (I * (-1 : ℂ) ^ (l.val + 1)) ((-1 : ℂ) ^ l.val)
        (2 * (((cInftyHEta ϑ)⁻¹ : Circle) : ℂ) ^ m * Complex.exp (-(Real.pi * I / 3))) ∧
    (∀ i : Fin 3,
      (cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ)⁻¹)
          (constVec Unit cInftyHEuclU1StarEta) ⟨l, m⟩ () i =
        star ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
          (constVec Unit cInftyHEuclU1Eta) ⟨l, m⟩ () i)) ∧
    cInftyHVec3Re ((cInftyHEuclideanGainFramework ϑ).chiSymVec
        (cInftyHChar 1 (cInftyHEta ϑ)⁻¹) (constVec Unit cInftyHEuclU1StarEta) ⟨l, m⟩ ()) =
      WithLp.toLp 2 (crossProduct ![(-1 : ℝ), 0, 0] (cInftyHPlacement ϑ ⟨l, m⟩).ofLp) ∧
    cInftyHVec3Im ((cInftyHEuclideanGainFramework ϑ).chiSymVec
        (cInftyHChar 1 (cInftyHEta ϑ)⁻¹) (constVec Unit cInftyHEuclU1StarEta) ⟨l, m⟩ ()) =
      WithLp.toLp 2 (crossProduct ![0, (-1 : ℝ), 0] (cInftyHPlacement ϑ ⟨l, m⟩).ofLp) := by
  have hconj : ∀ i : Fin 3,
      (cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ)⁻¹)
          (constVec Unit cInftyHEuclU1StarEta) ⟨l, m⟩ () i =
        star ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
          (constVec Unit cInftyHEuclU1Eta) ⟨l, m⟩ () i) := fun i ↦ by
    simp only [GainFramework.chiSymVec_apply, constVec_apply, cInftyHEuclideanGainFramework_def,
      cInftyHGainFramework_def, cInftyHChar_coe_ofAdd, dτ_cInftyHTau_ofAdd_apply,
      LinearIsometryEquiv.coe_mul, Function.comp_apply, cInftyHRefl_pow_apply,
      cInftyHEta_inv_coe_eq_star]
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, cInftyHRot_apply,
        cInftyHEuclU1StarEta_def, cInftyHEuclU1Eta_def, cInftyHVec3_zero, cInftyHVec3_one,
        Complex.star_def, map_mul, map_add, map_pow, map_zpow₀, map_neg, map_one,
        Complex.conj_ofReal, Complex.conj_I]
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, cInftyHRot_apply,
        cInftyHEuclU1StarEta_def, cInftyHEuclU1Eta_def, cInftyHVec3_zero, cInftyHVec3_one,
        Complex.star_def, map_mul, map_add, map_pow, map_zpow₀, map_neg, map_one,
        Complex.conj_ofReal, Complex.conj_I]
    · simp only [Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, cInftyHRot_apply,
        cInftyHEuclU1StarEta_def, cInftyHEuclU1Eta_def, cInftyHVec3_two, Complex.star_def,
        map_mul, map_pow, map_zpow₀, map_neg, map_one, map_ofNat, cInftyH_exp_neg_pi_div_three]
  refine ⟨?_, hconj, ?_, ?_⟩
  · ext i; rw [hconj i, (cInftyHEuclidean_z1Eta_components ϑ l m).1]; fin_cases i
    · simp [pow_succ]
    · simp
    · simp only [Fin.reduceFinMk, cInftyHVec3_two, Complex.star_def, map_mul, map_ofNat,
        map_zpow₀, cInftyH_exp_neg_pi_div_three, ← Circle.coe_inv_eq_conj]
  · rw [show cInftyHVec3Re _ = cInftyHVec3Re ((cInftyHEuclideanGainFramework ϑ).chiSymVec
        (cInftyHChar 1 (cInftyHEta ϑ)) (constVec Unit cInftyHEuclU1Eta) ⟨l, m⟩ ()) by
      ext i; rw [cInftyHVec3Re_apply, cInftyHVec3Re_apply, hconj i, Complex.star_def,
        Complex.conj_re]]
    exact (cInftyHEuclidean_z1Eta_components ϑ l m).2.2.1
  · rw [show cInftyHVec3Im _ = -cInftyHVec3Im ((cInftyHEuclideanGainFramework ϑ).chiSymVec
        (cInftyHChar 1 (cInftyHEta ϑ)) (constVec Unit cInftyHEuclU1Eta) ⟨l, m⟩ ()) by
      ext i; rw [cInftyHVec3Im_apply, PiLp.neg_apply, cInftyHVec3Im_apply, hconj i,
        Complex.star_def, Complex.conj_im], (cInftyHEuclidean_z1Eta_components ϑ l m).2.2.2.2]
    ext i; fin_cases i <;> simp [crossProduct]

/-- Real part $\mathrm{Re}\, z(\chi_{1,\eta}, u_{1,\eta})$. -/
def cInftyHEuclideanZ1EtaRe (ϑ : ℝ) :
    CInftyHGroup →ᵇ PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) :=
  (1 / 2 : ℂ) • ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
      (constVec Unit cInftyHEuclU1Eta) + (cInftyHEuclideanGainFramework ϑ).chiSymVec
      (cInftyHChar 1 (cInftyHEta ϑ)⁻¹) (constVec Unit cInftyHEuclU1StarEta))
/-- Imaginary part $\mathrm{Im}\, z(\chi_{1,\eta}, u_{1,\eta})$. -/
def cInftyHEuclideanZ1EtaIm (ϑ : ℝ) :
    CInftyHGroup →ᵇ PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) :=
  (1 / (2 * I) : ℂ) • ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
      (constVec Unit cInftyHEuclU1Eta) - (cInftyHEuclideanGainFramework ϑ).chiSymVec
      (cInftyHChar 1 (cInftyHEta ϑ)⁻¹) (constVec Unit cInftyHEuclU1StarEta))
theorem cInftyHEuclideanZ1EtaRe_def (ϑ : ℝ) :
    cInftyHEuclideanZ1EtaRe ϑ = (1 / 2 : ℂ) •
      ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
          (constVec Unit cInftyHEuclU1Eta) + (cInftyHEuclideanGainFramework ϑ).chiSymVec
          (cInftyHChar 1 (cInftyHEta ϑ)⁻¹) (constVec Unit cInftyHEuclU1StarEta)) := by rfl
theorem cInftyHEuclideanZ1EtaIm_def (ϑ : ℝ) :
    cInftyHEuclideanZ1EtaIm ϑ = (1 / (2 * I) : ℂ) •
      ((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
          (constVec Unit cInftyHEuclU1Eta) - (cInftyHEuclideanGainFramework ϑ).chiSymVec
          (cInftyHChar 1 (cInftyHEta ϑ)⁻¹) (constVec Unit cInftyHEuclU1StarEta)) := by rfl
/-- Vertex components of `cInftyHEuclideanZ1EtaRe ϑ` equal the real parts of $z(\chi_{1,\eta})$. -/
@[simp] theorem cInftyHEuclideanZ1EtaRe_apply (ϑ : ℝ) (v : CInftyHGroup) (i : Fin 3) :
    cInftyHEuclideanZ1EtaRe ϑ v () i =
      (((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
        (constVec Unit cInftyHEuclU1Eta) v () i).re : ℂ) := by
  rcases v with ⟨l, m⟩; rw [cInftyHEuclideanZ1EtaRe_def]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul, (cInftyHEuclidean_z1StarEta_components ϑ l m).2.1 i,
    Complex.star_def, Complex.add_conj]; push_cast; ring
/-- Components of `cInftyHEuclideanZ1EtaIm ϑ` equal the imaginary parts of $z(\chi_{1,\eta})$. -/
@[simp] theorem cInftyHEuclideanZ1EtaIm_apply (ϑ : ℝ) (v : CInftyHGroup) (i : Fin 3) :
    cInftyHEuclideanZ1EtaIm ϑ v () i =
      (((cInftyHEuclideanGainFramework ϑ).chiSymVec (cInftyHChar 1 (cInftyHEta ϑ))
        (constVec Unit cInftyHEuclU1Eta) v () i).im : ℂ) := by
  rcases v with ⟨l, m⟩; rw [cInftyHEuclideanZ1EtaIm_def]
  simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, (cInftyHEuclidean_z1StarEta_components ϑ l m).2.1 i,
    Complex.star_def, Complex.sub_conj]; push_cast; field_simp [Complex.I_ne_zero]
/-- Example 5.2: $\mathrm{Re}\, z(\chi_{1,\eta}, u_{1,\eta})$ is a twisted almost periodic flex. -/
theorem cInftyHEuclidean_z1EtaRe_isTwistedAPFlex (ϑ : ℝ) :
    (cInftyHEuclideanGainFramework ϑ).IsTwistedAPFlex (cInftyHEuclideanZ1EtaRe ϑ) := by
  rw [cInftyHEuclideanZ1EtaRe_def]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (cInftyHEuclidean_z1Eta_isTwistedAPFlex ϑ) (cInftyHEuclidean_z1StarEta_isTwistedAPFlex ϑ))
/-- Example 5.2: $\mathrm{Im}\, z(\chi_{1,\eta}, u_{1,\eta})$ is a twisted almost periodic flex. -/
theorem cInftyHEuclidean_z1EtaIm_isTwistedAPFlex (ϑ : ℝ) :
    (cInftyHEuclideanGainFramework ϑ).IsTwistedAPFlex (cInftyHEuclideanZ1EtaIm ϑ) := by
  rw [cInftyHEuclideanZ1EtaIm_def]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (cInftyHEuclidean_z1Eta_isTwistedAPFlex ϑ) (cInftyHEuclidean_z1StarEta_isTwistedAPFlex ϑ))

end Papers.arxiv_2503_22457
