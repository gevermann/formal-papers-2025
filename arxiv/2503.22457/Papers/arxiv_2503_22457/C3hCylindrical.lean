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

public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2503_22457.C3hExamples

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cylindrical $\ell_{2,\infty}^3$ $C_{3h}$-Symmetric Triangular-Prism Gain Framework

This module formalizes the cylindrical norm $\ell_{2,\infty}^3$ and Example 3.6 (`Ex:2loopsB`) in
Section 3.3 of Kastis and Kitson under standard Lean axioms. We define the cylindrical norm
$\|(x, y, z)\|_{2,\infty} = \max\{\sqrt{x^2 + y^2}, |z|\}$, prove that it satisfies the norm
axioms and is invariant under the real $C_{3h}$ representation $\tau$, construct the projections
$\pi_{xy}$ and $\pi_z$ and the cylindrical edge functionals
$\varphi = (\varphi_{e_1}, \varphi_{e_2})$, derive the explicit $2 \times 3$ orbit matrices
$O_{\mathcal{G}_0}(\chi_{j,k})$, prove $\dim_{\mathbb{C}} \ker O_{\mathcal{G}_0}(\chi_{j,k}) = 1$
for $(j, k) \neq (1, 0)$ and $\dim_{\mathbb{C}} \ker O_{\mathcal{G}_0}(\chi_{1,0}) = 2$, and
compute the kernel generators, all six vertex components of the $\chi$-symmetric vectors, and their
twisting geometric interpretations.

## Main declarations

- `Papers.arxiv_2503_22457.cylindricalNorm`,
  `Papers.arxiv_2503_22457.cylindricalNorm_eq_prod_norm`,
  `Papers.arxiv_2503_22457.cylindricalNorm_c3hTauReal`
- `Papers.arxiv_2503_22457.c3hProjXY`, `Papers.arxiv_2503_22457.c3hProjZ`,
  `Papers.arxiv_2503_22457.c3hCylindricalPhi`,
  `Papers.arxiv_2503_22457.c3hCylindricalGainFramework`
- `Papers.arxiv_2503_22457.c3hCylindricalGainFramework_orbitMatrix_apply`,
  `Papers.arxiv_2503_22457.finrank_ker_c3hCylindricalGainFramework_orbitMatrix_ne_10`,
  `Papers.arxiv_2503_22457.finrank_ker_c3hCylindricalGainFramework_orbitMatrix_10`
- `Papers.arxiv_2503_22457.c3hCylU00`, `Papers.arxiv_2503_22457.c3hCylU11`,
  `Papers.arxiv_2503_22457.c3hCylU12`, `Papers.arxiv_2503_22457.c3hCylU10`
- `Papers.arxiv_2503_22457.ker_c3hCylindricalGainFramework_orbitMatrix_00`,
  `Papers.arxiv_2503_22457.ker_c3hCylindricalGainFramework_orbitMatrix_11`,
  `Papers.arxiv_2503_22457.ker_c3hCylindricalGainFramework_orbitMatrix_12`,
  `Papers.arxiv_2503_22457.ker_c3hCylindricalGainFramework_orbitMatrix_10`
- `Papers.arxiv_2503_22457.c3hCylindrical_z00_components`,
  `Papers.arxiv_2503_22457.c3hCylindrical_z11_components`,
  `Papers.arxiv_2503_22457.c3hCylindrical_z12_components`,
  `Papers.arxiv_2503_22457.c3hCylindrical_z10_components`

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`:
- Cylindrical space $\ell_{2,\infty}^3$ and Example 3.6, lines 914–970:
  `cylindricalNorm`, `cylindricalNorm_c3hTauReal`, `c3hProjXY`, `c3hProjZ`, `c3hCylindricalPhi`,
  `c3hCylindricalGainFramework`, `c3hCylindricalGainFramework_orbitMatrix_apply`,
  `finrank_ker_c3hCylindricalGainFramework_orbitMatrix_ne_10`,
  `finrank_ker_c3hCylindricalGainFramework_orbitMatrix_10`,
  `ker_c3hCylindricalGainFramework_orbitMatrix_00`,
  `ker_c3hCylindricalGainFramework_orbitMatrix_11`,
  `ker_c3hCylindricalGainFramework_orbitMatrix_12`,
  `ker_c3hCylindricalGainFramework_orbitMatrix_10`, `c3hCylindrical_z00_components`,
  `c3hCylindrical_z11_components`, `c3hCylindrical_z12_components`,
  `c3hCylindrical_z10_components`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Function Set

namespace Papers.arxiv_2503_22457

private theorem cyl_zmod2_cases (l : ZMod 2) : l = 0 ∨ l = 1 := by
  fin_cases l
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem cyl_zmod3_cases (m : ZMod 3) : m = 0 ∨ m = 1 ∨ m = 2 := by
  fin_cases m
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem cyl_zmod2_val_one : (1 : ZMod 2).val = 1 := by decide
private theorem cyl_zmod3_val_one : (1 : ZMod 3).val = 1 := by decide
private theorem cyl_zmod3_val_two : (2 : ZMod 3).val = 2 := by decide

/-! ### The cylindrical norm $\ell_{2,\infty}^3$ and $C_{3h}$ isometry -/

/-- The cylindrical norm $\|(x, y, z)\|_{2,\infty} = \max\{\sqrt{x^2 + y^2}, |z|\}$ on
$\mathbb{R}^3$. -/
def cylindricalNorm (a : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max (Real.sqrt (a 0 ^ 2 + a 1 ^ 2)) |a 2|

theorem cylindricalNorm_def (a : EuclideanSpace ℝ (Fin 3)) :
    cylindricalNorm a = max (Real.sqrt (a 0 ^ 2 + a 1 ^ 2)) |a 2| := by rfl

/-- Linear equivalence identifying $\mathbb{R}^3$ with the $\ell_\infty$-sum
$\mathbb{R}^2 \oplus_\infty \mathbb{R}$ carrying the cylindrical norm. -/
def cylindricalToProd (a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  (WithLp.toLp 2 ![a 0, a 1], a 2)

@[simp]
theorem cylindricalToProd_add (a b : EuclideanSpace ℝ (Fin 3)) :
    cylindricalToProd (a + b) = cylindricalToProd a + cylindricalToProd b := by
  ext i
  · fin_cases i <;> rfl
  · rfl

@[simp]
theorem cylindricalToProd_smul (c : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    cylindricalToProd (c • a) = c • cylindricalToProd a := by
  ext i
  · fin_cases i <;> rfl
  · rfl

/-- The cylindrical norm coincides with the product $\ell_\infty$ norm on
$\mathbb{R}^2 \oplus_\infty \mathbb{R}$. -/
theorem cylindricalNorm_eq_prod_norm (a : EuclideanSpace ℝ (Fin 3)) :
    cylindricalNorm a = ‖cylindricalToProd a‖ := by
  rw [cylindricalNorm_def, Prod.norm_def, Real.norm_eq_abs]
  congr 1
  have hsq : ‖(WithLp.toLp 2 ![a 0, a 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]; rfl

/-- Nonnegativity of the cylindrical norm. -/
theorem cylindricalNorm_nonneg (a : EuclideanSpace ℝ (Fin 3)) : 0 ≤ cylindricalNorm a := by
  rw [cylindricalNorm_eq_prod_norm]; exact norm_nonneg _

/-- Definiteness of the cylindrical norm: $\|a\|_{2,\infty} = 0 \iff a = 0$. -/
theorem cylindricalNorm_eq_zero_iff (a : EuclideanSpace ℝ (Fin 3)) :
    cylindricalNorm a = 0 ↔ a = 0 := by
  rw [cylindricalNorm_eq_prod_norm, norm_eq_zero]
  constructor
  · intro h
    ext i
    fin_cases i
    · exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) h
    · exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) h
    · exact congrArg Prod.snd h
  · rintro rfl
    ext i
    · fin_cases i <;> rfl
    · rfl

/-- Homogeneity of the cylindrical norm: $\|c \cdot a\|_{2,\infty} = |c| \, \|a\|_{2,\infty}$. -/
theorem cylindricalNorm_smul (c : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    cylindricalNorm (c • a) = |c| * cylindricalNorm a := by
  rw [cylindricalNorm_eq_prod_norm, cylindricalToProd_smul, norm_smul, Real.norm_eq_abs,
    ← cylindricalNorm_eq_prod_norm]

/-- Triangle inequality for the cylindrical norm. -/
theorem cylindricalNorm_add_le (a b : EuclideanSpace ℝ (Fin 3)) :
    cylindricalNorm (a + b) ≤ cylindricalNorm a + cylindricalNorm b := by
  rw [cylindricalNorm_eq_prod_norm, cylindricalNorm_eq_prod_norm, cylindricalNorm_eq_prod_norm,
    cylindricalToProd_add]
  exact norm_add_le _ _

/-- The reflection $\tau(1, 0)$ preserves the cylindrical norm. -/
theorem cylindricalNorm_c3hReflReal (a : EuclideanSpace ℝ (Fin 3)) :
    cylindricalNorm (c3hReflReal a) = cylindricalNorm a := by
  simp [cylindricalNorm_def]

/-- The $2\pi/3$ rotation $\tau(0, 1)$ preserves the cylindrical norm. -/
theorem cylindricalNorm_c3hRotReal (a : EuclideanSpace ℝ (Fin 3)) :
    cylindricalNorm (c3hRotReal a) = cylindricalNorm a := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [cylindricalNorm_def, c3hRotReal_apply, vec3_zero, vec3_one, vec3_two]
  congr 2
  linear_combination ((1 / 4 : ℝ) * a 0 ^ 2 + (1 / 4 : ℝ) * a 1 ^ 2) * hs

/-- Every element $\tau(\gamma)$ of the $C_{3h}$ representation is an isometry of the cylindrical
space $\ell_{2,\infty}^3 = \mathbb{R}^2 \oplus_\infty \mathbb{R}$. -/
theorem cylindricalNorm_c3hTauReal (g : Multiplicative C3hGroup) (a : EuclideanSpace ℝ (Fin 3)) :
    cylindricalNorm (c3hTauReal g a) = cylindricalNorm a := by
  have hpow_refl : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin 3),
      cylindricalNorm ((c3hReflReal ^ n) x) = cylindricalNorm x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
        intro x
        rw [pow_succ']
        change cylindricalNorm (c3hReflReal ((c3hReflReal ^ n) x)) = cylindricalNorm x
        rw [cylindricalNorm_c3hReflReal, ih]
  have hpow_rot : ∀ n : ℕ, ∀ x : EuclideanSpace ℝ (Fin 3),
      cylindricalNorm ((c3hRotReal ^ n) x) = cylindricalNorm x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
        intro x
        rw [pow_succ']
        change cylindricalNorm (c3hRotReal ((c3hRotReal ^ n) x)) = cylindricalNorm x
        rw [cylindricalNorm_c3hRotReal, ih]
  rw [c3hTauReal_def]
  change cylindricalNorm
    ((c3hReflReal ^ (Multiplicative.toAdd g).fst.val)
      ((c3hRotReal ^ (Multiplicative.toAdd g).snd.val) a)) = cylindricalNorm a
  rw [hpow_refl, hpow_rot]

/-! ### Cylindrical edge functionals, orbit matrices, and kernel dimensions -/

/-- Orthogonal projection $\pi_{xy}(a_1, a_2, a_3) = (a_1, a_2, 0)$ onto the $xy$-plane. -/
def c3hProjXY (a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (a 0) (a 1) 0

/-- Orthogonal projection $\pi_z(a_1, a_2, a_3) = (0, 0, a_3)$ onto the $z$-axis. -/
def c3hProjZ (a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 0 0 (a 2)

@[simp, grind =]
theorem c3hProjXY_apply (a : EuclideanSpace ℝ (Fin 3)) :
    c3hProjXY a = vec3 (a 0) (a 1) 0 := by rfl

@[simp, grind =]
theorem c3hProjZ_apply (a : EuclideanSpace ℝ (Fin 3)) :
    c3hProjZ a = vec3 0 0 (a 2) := by rfl

/-- The cylindrical edge functionals
$\varphi_{e_1}(a) = \pi_{xy}(p(v_{0,0}) - \tau(0,1) p(v_{0,0})) \cdot a
= (-\sqrt{3}, -3, 0) \cdot a$ and
$\varphi_{e_2}(a) = \pi_z(p(v_{0,0}) - \tau(1,1) p(v_{0,0})) \cdot a = (0, 0, 2) \cdot a$. -/
def c3hCylindricalPhi : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ) :=
  ![dotFunctional (c3hProjXY (c3hPlacement ⟨0, 0⟩ - c3hPlacement ⟨0, 1⟩)),
    dotFunctional (c3hProjZ (c3hPlacement ⟨0, 0⟩ - c3hPlacement ⟨1, 1⟩))]

theorem c3hCylindricalPhi_def :
    c3hCylindricalPhi =
      ![dotFunctional (c3hProjXY (c3hPlacement ⟨0, 0⟩ - c3hPlacement ⟨0, 1⟩)),
        dotFunctional (c3hProjZ (c3hPlacement ⟨0, 0⟩ - c3hPlacement ⟨1, 1⟩))] := by rfl

/-- Explicit projected edge vectors in the cylindrical framework:
$\pi_{xy}(p(v_{0,0}) - p(v_{0,1})) = (-\sqrt{3}, -3, 0)$ and
$\pi_z(p(v_{0,0}) - p(v_{1,1})) = (0, 0, 2)$. -/
theorem c3hCylindrical_edge_vectors :
    c3hProjXY (c3hPlacement ⟨0, 0⟩ - c3hPlacement ⟨0, 1⟩) = vec3 (-Real.sqrt 3) (-3) 0 ∧
      c3hProjZ (c3hPlacement ⟨0, 0⟩ - c3hPlacement ⟨1, 1⟩) = vec3 0 0 2 := by
  obtain ⟨h00, _, h01, h11, _, _⟩ := c3hPlacement_values
  rw [h00, h01, h11]
  constructor
  · ext i; fin_cases i <;> simp; norm_num
  · ext i; fin_cases i <;> simp; norm_num

@[simp]
theorem c3hCylindricalPhi_zero (a : EuclideanSpace ℂ (Fin 3)) :
    c3hCylindricalPhi 0 a = (-(Real.sqrt 3 : ℂ)) * a 0 + (-3 : ℂ) * a 1 := by
  simp only [c3hCylindricalPhi_def, Matrix.cons_val_zero, c3hCylindrical_edge_vectors.1,
    dotFunctional_apply, vec3_zero, vec3_one, vec3_two]
  push_cast; ring

@[simp]
theorem c3hCylindricalPhi_one (a : EuclideanSpace ℂ (Fin 3)) :
    c3hCylindricalPhi 1 a = 2 * a 2 := by
  simp only [c3hCylindricalPhi_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    c3hCylindrical_edge_vectors.2, dotFunctional_apply, vec3_zero, vec3_one, vec3_two]
  push_cast; ring

/-- The cylindrical $\ell_{2,\infty}^3$ $C_{3h}$-gain framework on the triangular prism. -/
def c3hCylindricalGainFramework :
    GainFramework C3hGroup Unit (Fin 2) (EuclideanSpace ℂ (Fin 3)) ℂ :=
  c3hGainFramework c3hCylindricalPhi

theorem c3hCylindricalGainFramework_def :
    c3hCylindricalGainFramework = c3hGainFramework c3hCylindricalPhi := by rfl

/-- Explicit formula for the $2 \times 3$ orbit matrix $O_{\mathcal{G}_0}(\chi_{j,k})$ of the
cylindrical $C_{3h}$-gain framework. -/
theorem c3hCylindricalGainFramework_orbitMatrix_apply
    (j : ZMod 2) (k : ZMod 3) (a : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3))) :
    c3hCylindricalGainFramework.orbitMatrix (c3hChar j k) a 0 =
        (-(Real.sqrt 3 : ℂ) * (1 + 2 * c3hEta ^ k.val)) * a () 0 + (-3 : ℂ) * a () 1 ∧
      c3hCylindricalGainFramework.orbitMatrix (c3hChar j k) a 1 =
        (2 * (1 + (-1 : ℂ) ^ j.val * c3hEta ^ k.val)) * a () 2 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  obtain ⟨h0, h1⟩ := c3hGainFramework_orbitMatrix_apply c3hCylindricalPhi j k a
  rw [c3hCylindricalGainFramework_def, h0, h1, c3hCylindricalPhi_zero, c3hCylindricalPhi_one]
  constructor
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c3hRot_apply, vec3_zero, vec3_one]
    push_cast
    linear_combination (1 / 2 : ℂ) * c3hEta ^ k.val * a () 1 * hs
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c3hRefl_apply, c3hRot_apply,
      vec3_two]
    ring

/-- For every $(j, k) \in \Gamma \setminus \{(1, 0)\}$, the orbit matrix of the cylindrical
$C_{3h}$-gain framework has $1$-dimensional kernel. -/
theorem finrank_ker_c3hCylindricalGainFramework_orbitMatrix_ne_10
    {j : ZMod 2} {k : ZMod 3} (hjk : (⟨j, k⟩ : C3hGroup) ≠ ⟨1, 0⟩) :
    Module.finrank ℂ (LinearMap.ker
      (c3hCylindricalGainFramework.orbitMatrix (c3hChar j k)).toLinearMap) = 1 := by
  apply finrank_ker_eq_one_of_surjective_c3h
  intro y
  have hc_ne := one_add_sign_c3hEta_ne_zero hjk
  let x1 : ℂ := -y 0 / 3
  let x2 : ℂ := y 1 / (2 * (1 + (-1 : ℂ) ^ j.val * c3hEta ^ k.val))
  refine ⟨constVec Unit (vec3 0 x1 x2), ?_⟩
  ext e
  obtain ⟨h0, h1⟩ := c3hCylindricalGainFramework_orbitMatrix_apply j k
    (constVec Unit (vec3 0 x1 x2))
  fin_cases e
  · change c3hCylindricalGainFramework.orbitMatrix (c3hChar j k)
      (constVec Unit (vec3 0 x1 x2)) 0 = y 0
    rw [h0]
    simp only [constVec_apply, vec3_zero, vec3_one, mul_zero, zero_add, x1]
    ring
  · change c3hCylindricalGainFramework.orbitMatrix (c3hChar j k)
      (constVec Unit (vec3 0 x1 x2)) 1 = y 1
    rw [h1]
    simp only [constVec_apply, vec3_two, x2]
    have h2c : (2 * (1 + (-1 : ℂ) ^ j.val * c3hEta ^ k.val)) ≠ 0 :=
      mul_ne_zero two_ne_zero hc_ne
    field_simp [h2c]

/-- At $(j, k) = (1, 0)$, the orbit matrix of the cylindrical $C_{3h}$-gain framework has
$2$-dimensional kernel. -/
theorem finrank_ker_c3hCylindricalGainFramework_orbitMatrix_10 :
    Module.finrank ℂ (LinearMap.ker
      (c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 0)).toLinearMap) = 2 := by
  let f := (c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 0)).toLinearMap
  have hrange : LinearMap.range f = Submodule.span ℂ {WithLp.toLp 2 ![(1 : ℂ), 0]} := by
    apply le_antisymm
    · rintro y ⟨a, rfl⟩
      obtain ⟨h0, h1⟩ := c3hCylindricalGainFramework_orbitMatrix_apply 1 0 a
      have hy : f a = (f a 0) • WithLp.toLp 2 ![(1 : ℂ), 0] := by
        ext e; fin_cases e
        · simp
        · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 0) a 1 = _
          rw [h1]
          simp [cyl_zmod2_val_one]
      rw [hy]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      refine ⟨constVec Unit (vec3 0 (-(1 / 3 : ℂ)) 0), ?_⟩
      ext e
      obtain ⟨h0, h1⟩ := c3hCylindricalGainFramework_orbitMatrix_apply 1 0
        (constVec Unit (vec3 0 (-(1 / 3 : ℂ)) 0))
      fin_cases e
      · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 0)
          (constVec Unit (vec3 0 (-(1 / 3 : ℂ)) 0)) 0 = 1
        rw [h0]; simp
      · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 0)
          (constVec Unit (vec3 0 (-(1 / 3 : ℂ)) 0)) 1 = 0
        rw [h1]; simp [cyl_zmod2_val_one]
  have hne : (WithLp.toLp 2 ![(1 : ℂ), 0] : PiLp 2 (fun _ : Fin 2 ↦ ℂ)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : PiLp 2 (fun _ : Fin 2 ↦ ℂ) ↦ v 0) h
    simp at h0
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_span_singleton hne, finrank_piLp_unit_c3h] at hrn
  change Module.finrank ℂ (LinearMap.ker f) = 2
  omega

/-! ### Kernel spans and $\chi$-symmetric flex components -/

/-- The kernel generator $u_{0,0} = (1, -\sqrt{3}, 0)$ for the cylindrical framework. -/
def c3hCylU00 : EuclideanSpace ℂ (Fin 3) := vec3 1 (-(Real.sqrt 3 : ℂ)) 0
/-- The kernel generator $u_{1,1} = (i, 1, 0)$ for the cylindrical framework. -/
def c3hCylU11 : EuclideanSpace ℂ (Fin 3) := vec3 I 1 0
/-- The kernel generator $u_{1,2} = (i, -1, 0)$ for the cylindrical framework. -/
def c3hCylU12 : EuclideanSpace ℂ (Fin 3) := vec3 I (-1) 0
/-- The twisting kernel generator $u_{1,0} = (1, -\sqrt{3}, 0)$ for the cylindrical framework. -/
def c3hCylU10 : EuclideanSpace ℂ (Fin 3) := vec3 1 (-(Real.sqrt 3 : ℂ)) 0

theorem c3hCylU00_def : c3hCylU00 = vec3 1 (-(Real.sqrt 3 : ℂ)) 0 := by rfl
theorem c3hCylU11_def : c3hCylU11 = vec3 I 1 0 := by rfl
theorem c3hCylU12_def : c3hCylU12 = vec3 I (-1) 0 := by rfl
theorem c3hCylU10_def : c3hCylU10 = vec3 1 (-(Real.sqrt 3 : ℂ)) 0 := by rfl

/-- The vector $u_{0,0} = (1, -\sqrt{3}, 0)$ spans $\ker O_{\mathcal{G}_0}(\chi_{0,0})$. -/
theorem ker_c3hCylindricalGainFramework_orbitMatrix_00 :
    Submodule.span ℂ {constVec Unit c3hCylU00} =
      LinearMap.ker (c3hCylindricalGainFramework.orbitMatrix (c3hChar 0 0)).toLinearMap := by
  apply eq_span_singleton_of_finrank_eq_one
    (finrank_ker_c3hCylindricalGainFramework_orbitMatrix_ne_10
      (fun h ↦ absurd (congrArg C3hGroup.fst h) (by decide)))
  · rw [LinearMap.mem_ker]
    ext e
    obtain ⟨h0, h1⟩ := c3hCylindricalGainFramework_orbitMatrix_apply 0 0 (constVec Unit c3hCylU00)
    fin_cases e
    · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 0 0)
        (constVec Unit c3hCylU00) 0 = 0
      rw [h0]; simp [c3hCylU00_def]; ring
    · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 0 0)
        (constVec Unit c3hCylU00) 1 = 0
      rw [h1]; simp [c3hCylU00_def]
  · intro h
    have h0 := congrArg (fun x : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) ↦ x () 0) h
    simp [c3hCylU00_def] at h0

/-- The vector $u_{1,1} = (i, 1, 0)$ spans $\ker O_{\mathcal{G}_0}(\chi_{1,1})$. -/
theorem ker_c3hCylindricalGainFramework_orbitMatrix_11 :
    Submodule.span ℂ {constVec Unit c3hCylU11} =
      LinearMap.ker (c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 1)).toLinearMap := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : (Real.sqrt 3 : ℂ) ^ 2 * I ^ 2 = -3 := by rw [hs, Complex.I_sq]; norm_num
  apply eq_span_singleton_of_finrank_eq_one
    (finrank_ker_c3hCylindricalGainFramework_orbitMatrix_ne_10
      (fun h ↦ absurd (congrArg C3hGroup.snd h) (by decide)))
  · rw [LinearMap.mem_ker]
    ext e
    obtain ⟨h0, h1'⟩ := c3hCylindricalGainFramework_orbitMatrix_apply 1 1 (constVec Unit c3hCylU11)
    fin_cases e
    · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 1)
        (constVec Unit c3hCylU11) 0 = 0
      rw [h0]
      simp only [constVec_apply, c3hCylU11_def, vec3_zero, vec3_one, cyl_zmod3_val_one, pow_one,
        one_add_two_mul_c3hEta]
      linear_combination -h1
    · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 1)
        (constVec Unit c3hCylU11) 1 = 0
      rw [h1']; simp [c3hCylU11_def]
  · intro h
    have h1 := congrArg (fun x : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) ↦ x () 1) h
    simp [c3hCylU11_def] at h1

/-- The vector $u_{1,2} = (i, -1, 0)$ spans $\ker O_{\mathcal{G}_0}(\chi_{1,2})$. -/
theorem ker_c3hCylindricalGainFramework_orbitMatrix_12 :
    Submodule.span ℂ {constVec Unit c3hCylU12} =
      LinearMap.ker (c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 2)).toLinearMap := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : (Real.sqrt 3 : ℂ) ^ 2 * I ^ 2 = -3 := by rw [hs, Complex.I_sq]; norm_num
  apply eq_span_singleton_of_finrank_eq_one
    (finrank_ker_c3hCylindricalGainFramework_orbitMatrix_ne_10
      (fun h ↦ absurd (congrArg C3hGroup.snd h) (by decide)))
  · rw [LinearMap.mem_ker]
    ext e
    obtain ⟨h0, h1'⟩ := c3hCylindricalGainFramework_orbitMatrix_apply 1 2 (constVec Unit c3hCylU12)
    fin_cases e
    · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 2)
        (constVec Unit c3hCylU12) 0 = 0
      rw [h0]
      simp only [constVec_apply, c3hCylU12_def, vec3_zero, vec3_one, cyl_zmod3_val_two,
        c3hEta_sq_eq_star, one_add_two_mul_star_c3hEta]
      linear_combination h1
    · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 2)
        (constVec Unit c3hCylU12) 1 = 0
      rw [h1']; simp [c3hCylU12_def]
  · intro h
    have h1 := congrArg (fun x : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) ↦ x () 1) h
    simp [c3hCylU12_def] at h1

/-- The vectors $u_{1,0} = (1, -\sqrt{3}, 0)$ and $a_{\lambda_1} = (0, 0, 1)$ span the
$2$-dimensional kernel $\ker O_{\mathcal{G}_0}(\chi_{1,0})$. -/
theorem ker_c3hCylindricalGainFramework_orbitMatrix_10 :
    Submodule.span ℂ {constVec Unit c3hCylU10, constVec Unit c3hEigVec1} =
      LinearMap.ker (c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 0)).toLinearMap := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext e
      obtain ⟨h0, h1⟩ := c3hCylindricalGainFramework_orbitMatrix_apply 1 0
        (constVec Unit c3hCylU10)
      fin_cases e
      · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 0)
          (constVec Unit c3hCylU10) 0 = 0
        rw [h0]; simp [c3hCylU10_def]; ring
      · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 0)
          (constVec Unit c3hCylU10) 1 = 0
        rw [h1]; simp [c3hCylU10_def]
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext e
      obtain ⟨h0, h1⟩ := c3hCylindricalGainFramework_orbitMatrix_apply 1 0
        (constVec Unit c3hEigVec1)
      fin_cases e
      · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 0)
          (constVec Unit c3hEigVec1) 0 = 0
        rw [h0]; simp [c3hEigVec1_def]
      · change c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 0)
          (constVec Unit c3hEigVec1) 1 = 0
        rw [h1]; simp [c3hEigVec1_def, cyl_zmod2_val_one]
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    obtain ⟨h0, _⟩ := c3hCylindricalGainFramework_orbitMatrix_apply 1 0 x
    have hx0 : c3hCylindricalGainFramework.orbitMatrix (c3hChar 1 0) x 0 = 0 :=
      congrArg (fun v : PiLp 2 (fun _ : Fin 2 ↦ ℂ) ↦ v 0) hx
    rw [h0] at hx0
    simp only [ZMod.val_zero, pow_zero, mul_one] at hx0
    have hy : x () 1 = -(Real.sqrt 3 : ℂ) * x () 0 := by
      have h3 : (3 : ℂ) * (x () 1 + (Real.sqrt 3 : ℂ) * x () 0) = 0 := by
        linear_combination -hx0
      have hsum : x () 1 + (Real.sqrt 3 : ℂ) * x () 0 = 0 :=
        (mul_eq_zero.mp h3).resolve_left (by norm_num)
      linear_combination hsum
    have hdecomp :
        x = (x () 0) • constVec Unit c3hCylU10 + (x () 2) • constVec Unit c3hEigVec1 := by
      ext v i
      cases v
      fin_cases i <;> simp [c3hCylU10_def, c3hEigVec1_def, hy]
      ring
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private theorem c3hRot_c3hCylU00 :
    c3hRot c3hCylU00 = vec3 (-2) 0 0 ∧
      c3hRot (c3hRot c3hCylU00) = vec3 1 (Real.sqrt 3 : ℂ) 0 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : c3hRot c3hCylU00 = vec3 (-2) 0 0 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, c3hRot_apply, c3hCylU00_def, vec3_zero, vec3_one]
      push_cast; linear_combination (-(1 / 2 : ℂ)) * hs
    · simp only [Fin.mk_one, c3hRot_apply, c3hCylU00_def, vec3_zero, vec3_one]
      push_cast; ring
    · simp [c3hCylU00_def]
  refine ⟨h1, ?_⟩
  rw [h1]
  ext i; fin_cases i <;> simp

/-- Explicit vertex components of $z(\chi_{0,0}, u_{0,0})$ for the cylindrical framework and
verification that it describes an anticlockwise rotation about the $z$-axis:
$z_{(l,m)} = e_z \times p(v_{l,m})$. -/
theorem c3hCylindrical_z00_components :
    (∀ l : ZMod 2,
      c3hCylindricalGainFramework.chiSymVec (c3hChar 0 0) (constVec Unit c3hCylU00) ⟨l, 0⟩ () =
        vec3 1 (-(Real.sqrt 3 : ℂ)) 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 0 0) (constVec Unit c3hCylU00) ⟨l, 1⟩ () =
        vec3 (-2) 0 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 0 0) (constVec Unit c3hCylU00) ⟨l, 2⟩ () =
        vec3 1 (Real.sqrt 3 : ℂ) 0) ∧
    (∀ v : C3hGroup,
      vec3Re (c3hCylindricalGainFramework.chiSymVec (c3hChar 0 0)
        (constVec Unit c3hCylU00) v ()) =
        WithLp.toLp 2 (crossProduct ![0, 0, (1 : ℝ)] (c3hPlacement v).ofLp)) := by
  obtain ⟨hr1, hr2⟩ := c3hRot_c3hCylU00
  obtain ⟨g00, g01, g02, g10, g11, g12⟩ := c3hRefl_pow_mul_c3hRot_pow_cases c3hCylU00
  have hcomp : ∀ l : ZMod 2,
      c3hCylindricalGainFramework.chiSymVec (c3hChar 0 0) (constVec Unit c3hCylU00) ⟨l, 0⟩ () =
        vec3 1 (-(Real.sqrt 3 : ℂ)) 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 0 0) (constVec Unit c3hCylU00) ⟨l, 1⟩ () =
        vec3 (-2) 0 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 0 0) (constVec Unit c3hCylU00) ⟨l, 2⟩ () =
        vec3 1 (Real.sqrt 3 : ℂ) 0 := by
    intro l
    rcases cyl_zmod2_cases l with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g00]
        simp [c3hCylU00_def]
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g01, hr1]; simp
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g02, hr2]; simp
    · refine ⟨?_, ?_, ?_⟩
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g10]
        ext i; fin_cases i <;> simp [c3hCylU00_def]
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g11, hr1]
        ext i; fin_cases i <;> simp
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g12, hr2]
        ext i; fin_cases i <;> simp
  refine ⟨hcomp, ?_⟩
  intro ⟨l, m⟩
  obtain ⟨h00, h10, h01, h11, h02, h12⟩ := c3hPlacement_values
  rcases cyl_zmod2_cases l with rfl | rfl <;> rcases cyl_zmod3_cases m with rfl | rfl | rfl
  · rw [(hcomp 0).1, h00]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [(hcomp 0).2.1, h01]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [(hcomp 0).2.2, h02]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [(hcomp 1).1, h10]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [(hcomp 1).2.1, h11]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [(hcomp 1).2.2, h12]; ext i; fin_cases i <;> simp [crossProduct]

/-- Explicit six vertex components of $z(\chi_{1,1}, u_{1,1})$ for the cylindrical framework and
verification that its real part is an opposite-$y$ shearing motion between the two triangles
($z_{(l,m)} = (-1)^l e_y$) and its imaginary part is an opposite-$x$ shearing motion
($z_{(l,m)} = (-1)^l e_x$). -/
theorem c3hCylindrical_z11_components :
    (∀ m : ZMod 3,
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hCylU11) ⟨0, m⟩ () =
        vec3 I 1 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hCylU11) ⟨1, m⟩ () =
        vec3 (-I) (-1) 0) ∧
    (∀ l : ZMod 2, ∀ m : ZMod 3,
      vec3Re (c3hCylindricalGainFramework.chiSymVec (c3hChar 1 1)
          (constVec Unit c3hCylU11) ⟨l, m⟩ ()) =
        ((-1 : ℝ) ^ l.val) • vec3 0 1 0 ∧
      vec3Im (c3hCylindricalGainFramework.chiSymVec (c3hChar 1 1)
          (constVec Unit c3hCylU11) ⟨l, m⟩ ()) =
        ((-1 : ℝ) ^ l.val) • vec3 1 0 0) := by
  have hrot : c3hRot c3hCylU11 = star c3hEta • c3hCylU11 := by
    have h := (isJointEigenvector_iff.mp isJointEigenvector_c3hEigVec3).2 1
    simp only [dτCLM_apply, c3hGenPair_one, dτ_c3hTau_zero_one, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h
    simpa [c3hCylU11_def, c3hEigVec3_def] using h
  have hrot2 : c3hRot (c3hRot c3hCylU11) = c3hEta • c3hCylU11 := by
    rw [hrot, map_smul, hrot, smul_smul]
    have hst : star c3hEta * star c3hEta = c3hEta := by
      rw [← c3hEta_sq_eq_star, show c3hEta ^ 2 * c3hEta ^ 2 = c3hEta ^ 3 * c3hEta by ring,
        c3hEta_cube, one_mul]
    rw [hst]
  have hrefl : c3hRefl c3hCylU11 = c3hCylU11 := by
    ext i; fin_cases i <;> simp [c3hCylU11_def]
  have hmul : c3hEta * (starRingEnd ℂ) c3hEta = 1 := c3hEta_mul_star
  have hmul' : (starRingEnd ℂ) c3hEta * c3hEta = 1 := star_mul_c3hEta
  obtain ⟨g00, g01, g02, g10, g11, g12⟩ := c3hRefl_pow_mul_c3hRot_pow_cases c3hCylU11
  have hcomp : ∀ m : ZMod 3,
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hCylU11) ⟨0, m⟩ () =
        vec3 I 1 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hCylU11) ⟨1, m⟩ () =
        vec3 (-I) (-1) 0 := by
    intro m
    rcases cyl_zmod3_cases m with rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g00]
        simp [c3hCylU11_def]
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g10, hrefl]
        ext i; fin_cases i <;> simp [c3hCylU11_def, cyl_zmod2_val_one]
    · refine ⟨?_, ?_⟩
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g01, hrot,
          smul_smul]
        simp [cyl_zmod3_val_one, hmul, c3hCylU11_def]
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g11, hrot,
          map_smul, hrefl, smul_smul]
        ext i; fin_cases i <;> simp [cyl_zmod2_val_one, cyl_zmod3_val_one, hmul, c3hCylU11_def]
    · refine ⟨?_, ?_⟩
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g02, hrot2,
          smul_smul]
        simp [cyl_zmod3_val_one, cyl_zmod3_val_two, c3hEta_sq_eq_star, hmul', c3hCylU11_def]
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g12, hrot2,
          map_smul, hrefl, smul_smul]
        ext i; fin_cases i <;>
          simp [cyl_zmod2_val_one, cyl_zmod3_val_one, cyl_zmod3_val_two, c3hEta_sq_eq_star,
            hmul', c3hCylU11_def]
  refine ⟨hcomp, ?_⟩
  intro l m
  rcases cyl_zmod2_cases l with rfl | rfl
  · rw [(hcomp m).1]
    constructor <;> (ext i; fin_cases i <;> simp)
  · rw [(hcomp m).2]
    constructor <;> (ext i; fin_cases i <;> simp [cyl_zmod2_val_one])

/-- Explicit six vertex components of $z(\chi_{1,2}, u_{1,2})$ for the cylindrical framework and
verification that its real part is the opposite $y$-shearing motion and its imaginary part is the
same $x$-shearing motion as $z(\chi_{1,1}, u_{1,1})$. -/
theorem c3hCylindrical_z12_components :
    (∀ m : ZMod 3,
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hCylU12) ⟨0, m⟩ () =
        vec3 I (-1) 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hCylU12) ⟨1, m⟩ () =
        vec3 (-I) 1 0) ∧
    (∀ v : C3hGroup,
      vec3Re (c3hCylindricalGainFramework.chiSymVec (c3hChar 1 2)
          (constVec Unit c3hCylU12) v ()) =
        -vec3Re (c3hCylindricalGainFramework.chiSymVec (c3hChar 1 1)
          (constVec Unit c3hCylU11) v ()) ∧
      vec3Im (c3hCylindricalGainFramework.chiSymVec (c3hChar 1 2)
          (constVec Unit c3hCylU12) v ()) =
        vec3Im (c3hCylindricalGainFramework.chiSymVec (c3hChar 1 1)
          (constVec Unit c3hCylU11) v ())) := by
  have hmul : c3hEta * (starRingEnd ℂ) c3hEta = 1 := c3hEta_mul_star
  have hmul' : (starRingEnd ℂ) c3hEta * c3hEta = 1 := star_mul_c3hEta
  have heq_neg : c3hCylU12 = -c3hEigVec2 := by
    ext i; fin_cases i <;> simp [c3hCylU12_def, c3hEigVec2_def]
  have hrot : c3hRot c3hCylU12 = c3hEta • c3hCylU12 := by
    have h := (isJointEigenvector_iff.mp isJointEigenvector_c3hEigVec2).2 1
    simp only [dτCLM_apply, c3hGenPair_one, dτ_c3hTau_zero_one, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h
    rw [heq_neg, map_neg, h, smul_neg]
  have hrot2 : c3hRot (c3hRot c3hCylU12) = star c3hEta • c3hCylU12 := by
    rw [hrot, map_smul, hrot, smul_smul, ← sq, c3hEta_sq_eq_star]
  have hrefl : c3hRefl c3hCylU12 = c3hCylU12 := by
    ext i; fin_cases i <;> simp [c3hCylU12_def]
  have hpow4 : c3hEta ^ 4 = c3hEta := by
    calc c3hEta ^ 4 = c3hEta ^ 3 * c3hEta := by ring
      _ = c3hEta := by rw [c3hEta_cube, one_mul]
  obtain ⟨g00, g01, g02, g10, g11, g12⟩ := c3hRefl_pow_mul_c3hRot_pow_cases c3hCylU12
  have hcomp : ∀ m : ZMod 3,
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hCylU12) ⟨0, m⟩ () =
        vec3 I (-1) 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hCylU12) ⟨1, m⟩ () =
        vec3 (-I) 1 0 := by
    intro m
    rcases cyl_zmod3_cases m with rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g00]
        simp [c3hCylU12_def]
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g10, hrefl]
        ext i; fin_cases i <;> simp [c3hCylU12_def, cyl_zmod2_val_one]
    · refine ⟨?_, ?_⟩
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g01, hrot,
          smul_smul]
        simp [cyl_zmod3_val_one, cyl_zmod3_val_two, c3hEta_sq_eq_star, hmul', c3hCylU12_def]
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g11, hrot,
          map_smul, hrefl, smul_smul]
        ext i; fin_cases i <;>
          simp [cyl_zmod2_val_one, cyl_zmod3_val_one, cyl_zmod3_val_two, c3hEta_sq_eq_star,
            hmul', c3hCylU12_def]
    · refine ⟨?_, ?_⟩
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g02, hrot2,
          smul_smul]
        simp [cyl_zmod3_val_two, hpow4, hmul, c3hCylU12_def]
      · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g12, hrot2,
          map_smul, hrefl, smul_smul]
        ext i; fin_cases i <;>
          simp [cyl_zmod2_val_one, cyl_zmod3_val_two, hpow4, hmul, c3hCylU12_def]
  refine ⟨hcomp, ?_⟩
  intro ⟨l, m⟩
  rcases cyl_zmod2_cases l with rfl | rfl
  · rw [(hcomp m).1, (c3hCylindrical_z11_components.1 m).1]
    constructor <;> (ext i; fin_cases i <;> simp)
  · rw [(hcomp m).2, (c3hCylindrical_z11_components.1 m).2]
    constructor <;> (ext i; fin_cases i <;> simp)

/-- Explicit six vertex components of $z(\chi_{1,0}, u_{1,0})$ for the cylindrical framework and
verification that it describes a twisting motion with the $l = 0$ triangle rotating anticlockwise
about the $z$-axis ($+e_z \times p$) and the $l = 1$ triangle rotating clockwise ($-e_z \times p$).
-/
theorem c3hCylindrical_z10_components :
    (c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0) (constVec Unit c3hCylU10) ⟨0, 0⟩ () =
        vec3 1 (-(Real.sqrt 3 : ℂ)) 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0) (constVec Unit c3hCylU10) ⟨0, 1⟩ () =
        vec3 (-2) 0 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0) (constVec Unit c3hCylU10) ⟨0, 2⟩ () =
        vec3 1 (Real.sqrt 3 : ℂ) 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0) (constVec Unit c3hCylU10) ⟨1, 0⟩ () =
        vec3 (-1) (Real.sqrt 3 : ℂ) 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0) (constVec Unit c3hCylU10) ⟨1, 1⟩ () =
        vec3 2 0 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0) (constVec Unit c3hCylU10) ⟨1, 2⟩ () =
        vec3 (-1) (-(Real.sqrt 3 : ℂ)) 0) ∧
    (∀ l : ZMod 2, ∀ m : ZMod 3,
      vec3Re (c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0)
          (constVec Unit c3hCylU10) ⟨l, m⟩ ()) =
        ((-1 : ℝ) ^ l.val) •
          WithLp.toLp 2 (crossProduct ![0, 0, (1 : ℝ)] (c3hPlacement ⟨l, m⟩).ofLp)) := by
  have hu : c3hCylU10 = c3hCylU00 := rfl
  obtain ⟨hr1, hr2⟩ := c3hRot_c3hCylU00
  obtain ⟨g00, g01, g02, g10, g11, g12⟩ := c3hRefl_pow_mul_c3hRot_pow_cases c3hCylU10
  have hvals :
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0) (constVec Unit c3hCylU10) ⟨0, 0⟩ () =
        vec3 1 (-(Real.sqrt 3 : ℂ)) 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0) (constVec Unit c3hCylU10) ⟨0, 1⟩ () =
        vec3 (-2) 0 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0) (constVec Unit c3hCylU10) ⟨0, 2⟩ () =
        vec3 1 (Real.sqrt 3 : ℂ) 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0) (constVec Unit c3hCylU10) ⟨1, 0⟩ () =
        vec3 (-1) (Real.sqrt 3 : ℂ) 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0) (constVec Unit c3hCylU10) ⟨1, 1⟩ () =
        vec3 2 0 0 ∧
      c3hCylindricalGainFramework.chiSymVec (c3hChar 1 0) (constVec Unit c3hCylU10) ⟨1, 2⟩ () =
        vec3 (-1) (-(Real.sqrt 3 : ℂ)) 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g00]
      simp [c3hCylU10_def]
    · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g01, hu, hr1]; simp
    · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g02, hu, hr2]; simp
    · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g10]
      ext i; fin_cases i <;> simp [c3hCylU10_def, cyl_zmod2_val_one]
    · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g11, hu, hr1]
      ext i; fin_cases i <;> simp [cyl_zmod2_val_one]
    · rw [c3hCylindricalGainFramework_def, c3hGainFramework_chiSymVec_apply, g12, hu, hr2]
      ext i; fin_cases i <;> simp [cyl_zmod2_val_one]
  refine ⟨hvals, ?_⟩
  intro l m
  obtain ⟨z00, z01, z02, z10, z11, z12⟩ := hvals
  obtain ⟨p00, p10, p01, p11, p02, p12⟩ := c3hPlacement_values
  rcases cyl_zmod2_cases l with rfl | rfl <;> rcases cyl_zmod3_cases m with rfl | rfl | rfl
  · rw [z00, p00]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [z01, p01]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [z02, p02]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [z10, p10]; ext i; fin_cases i <;> simp [crossProduct, cyl_zmod2_val_one]
  · rw [z11, p11]; ext i; fin_cases i <;> simp [crossProduct, cyl_zmod2_val_one]
  · rw [z12, p12]; ext i; fin_cases i <;> simp [crossProduct, cyl_zmod2_val_one]

end Papers.arxiv_2503_22457
