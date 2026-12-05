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
# Euclidean $C_{3h}$-Symmetric Triangular-Prism Gain Framework

This module formalizes Example 3.5 (`Ex:2loopsA`) in Section 3.3 of Kastis and Kitson under
standard Lean axioms. Using the $C_{3h}$ group setup and triangular-prism placement $p$ from
`C3hExamples`, we construct the Euclidean norm-constraint edge functionals
$\varphi = (\varphi_{e_1}, \varphi_{e_2})$, compute the explicit $2 \times 3$ orbit matrices
$O_{\mathcal{G}_0}(\chi_{j,k})$, prove $\dim_{\mathbb{C}} \ker O_{\mathcal{G}_0}(\chi_{j,k}) = 1$
for all $(j, k) \in \Gamma$, determine the kernel generators $u_{0,0}, u_{1,1}, u_{1,2}$ and all
six vertex components of their $\chi$-symmetric vectors, and verify their rotational
interpretations as cross products $e_z \times p$, $-e_x \times p$, and $e_y \times p$.

## Main declarations

- `Papers.arxiv_2503_22457.c3hEuclideanPhi`,
  `Papers.arxiv_2503_22457.c3hEuclidean_edge_vectors`,
  `Papers.arxiv_2503_22457.c3hEuclideanGainFramework`
- `Papers.arxiv_2503_22457.c3hEuclideanGainFramework_orbitMatrix_apply`,
  `Papers.arxiv_2503_22457.finrank_ker_c3hEuclideanGainFramework_orbitMatrix`
- `Papers.arxiv_2503_22457.c3hEuclU00`, `Papers.arxiv_2503_22457.c3hEuclU11`,
  `Papers.arxiv_2503_22457.c3hEuclU12`
- `Papers.arxiv_2503_22457.ker_c3hEuclideanGainFramework_orbitMatrix_00`,
  `Papers.arxiv_2503_22457.ker_c3hEuclideanGainFramework_orbitMatrix_11`,
  `Papers.arxiv_2503_22457.ker_c3hEuclideanGainFramework_orbitMatrix_12`
- `Papers.arxiv_2503_22457.c3hEuclidean_z00_components`,
  `Papers.arxiv_2503_22457.c3hEuclidean_z11_components`,
  `Papers.arxiv_2503_22457.c3hEuclidean_z12_components`

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`:
- Example 3.5, lines 872–912: `c3hEuclideanPhi`,
  `c3hEuclidean_edge_vectors`, `c3hEuclideanGainFramework`,
  `c3hEuclideanGainFramework_orbitMatrix_apply`,
  `finrank_ker_c3hEuclideanGainFramework_orbitMatrix`,
  `ker_c3hEuclideanGainFramework_orbitMatrix_00`,
  `ker_c3hEuclideanGainFramework_orbitMatrix_11`,
  `ker_c3hEuclideanGainFramework_orbitMatrix_12`, `c3hEuclidean_z00_components`,
  `c3hEuclidean_z11_components`, `c3hEuclidean_z12_components`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Function Set

namespace Papers.arxiv_2503_22457

private theorem eucl_zmod2_cases (l : ZMod 2) : l = 0 ∨ l = 1 := by
  fin_cases l
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem eucl_zmod3_cases (m : ZMod 3) : m = 0 ∨ m = 1 ∨ m = 2 := by
  fin_cases m
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem eucl_zmod2_val_one : (1 : ZMod 2).val = 1 := by decide
private theorem eucl_zmod3_val_one : (1 : ZMod 3).val = 1 := by decide
private theorem eucl_zmod3_val_two : (2 : ZMod 3).val = 2 := by decide

/-- The Euclidean edge functionals
$\varphi_{e_1}(a) = (p(v_{0,0}) - \tau(0,1) p(v_{0,0})) \cdot a = (-\sqrt{3}, -3, 0) \cdot a$ and
$\varphi_{e_2}(a) = (p(v_{0,0}) - \tau(1,1) p(v_{0,0})) \cdot a = (-\sqrt{3}, -3, 2) \cdot a$. -/
def c3hEuclideanPhi : Fin 2 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ) :=
  ![dotFunctional (c3hPlacement ⟨0, 0⟩ - c3hPlacement ⟨0, 1⟩),
    dotFunctional (c3hPlacement ⟨0, 0⟩ - c3hPlacement ⟨1, 1⟩)]

theorem c3hEuclideanPhi_def :
    c3hEuclideanPhi =
      ![dotFunctional (c3hPlacement ⟨0, 0⟩ - c3hPlacement ⟨0, 1⟩),
        dotFunctional (c3hPlacement ⟨0, 0⟩ - c3hPlacement ⟨1, 1⟩)] := by rfl

/-- Explicit coordinate formulas for the Euclidean edge difference vectors
$p(v_{0,0}) - p(v_{0,1}) = (-\sqrt{3}, -3, 0)$ and
$p(v_{0,0}) - p(v_{1,1}) = (-\sqrt{3}, -3, 2)$. -/
theorem c3hEuclidean_edge_vectors :
    c3hPlacement ⟨0, 0⟩ - c3hPlacement ⟨0, 1⟩ = vec3 (-Real.sqrt 3) (-3) 0 ∧
      c3hPlacement ⟨0, 0⟩ - c3hPlacement ⟨1, 1⟩ = vec3 (-Real.sqrt 3) (-3) 2 := by
  obtain ⟨h00, _, h01, h11, _, _⟩ := c3hPlacement_values
  rw [h00, h01, h11]
  constructor <;> (ext i; fin_cases i <;> simp <;> norm_num)

@[simp]
theorem c3hEuclideanPhi_zero (a : EuclideanSpace ℂ (Fin 3)) :
    c3hEuclideanPhi 0 a = (-(Real.sqrt 3 : ℂ)) * a 0 + (-3 : ℂ) * a 1 := by
  simp only [c3hEuclideanPhi_def, Matrix.cons_val_zero, c3hEuclidean_edge_vectors.1,
    dotFunctional_apply, vec3_zero, vec3_one, vec3_two]
  push_cast; ring

@[simp]
theorem c3hEuclideanPhi_one (a : EuclideanSpace ℂ (Fin 3)) :
    c3hEuclideanPhi 1 a = (-(Real.sqrt 3 : ℂ)) * a 0 + (-3 : ℂ) * a 1 + 2 * a 2 := by
  simp only [c3hEuclideanPhi_def, Matrix.cons_val_one, Matrix.cons_val_zero,
    c3hEuclidean_edge_vectors.2, dotFunctional_apply, vec3_zero, vec3_one, vec3_two]
  push_cast; ring

/-- The Euclidean $C_{3h}$-gain framework on the triangular prism. -/
def c3hEuclideanGainFramework :
    GainFramework C3hGroup Unit (Fin 2) (EuclideanSpace ℂ (Fin 3)) ℂ :=
  c3hGainFramework c3hEuclideanPhi

theorem c3hEuclideanGainFramework_def :
    c3hEuclideanGainFramework = c3hGainFramework c3hEuclideanPhi := by rfl

/-- Explicit formula for the $2 \times 3$ orbit matrix $O_{\mathcal{G}_0}(\chi_{j,k})$ of the
Euclidean $C_{3h}$-gain framework. -/
theorem c3hEuclideanGainFramework_orbitMatrix_apply
    (j : ZMod 2) (k : ZMod 3) (a : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3))) :
    c3hEuclideanGainFramework.orbitMatrix (c3hChar j k) a 0 =
        (-(Real.sqrt 3 : ℂ) * (1 + 2 * c3hEta ^ k.val)) * a () 0 + (-3 : ℂ) * a () 1 ∧
      c3hEuclideanGainFramework.orbitMatrix (c3hChar j k) a 1 =
        (-(Real.sqrt 3 : ℂ) * (1 + 2 * (-1 : ℂ) ^ j.val * c3hEta ^ k.val)) * a () 0 +
          (-3 : ℂ) * a () 1 + (2 * (1 + (-1 : ℂ) ^ j.val * c3hEta ^ k.val)) * a () 2 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  obtain ⟨h0, h1⟩ := c3hGainFramework_orbitMatrix_apply c3hEuclideanPhi j k a
  rw [c3hEuclideanGainFramework_def, h0, h1, c3hEuclideanPhi_zero, c3hEuclideanPhi_one]
  constructor
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c3hRot_apply, vec3_zero, vec3_one]
    push_cast
    linear_combination (1 / 2 : ℂ) * c3hEta ^ k.val * a () 1 * hs
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, c3hRefl_apply, c3hRot_apply,
      vec3_zero, vec3_one, vec3_two]
    push_cast
    linear_combination (1 / 2 : ℂ) * (-1 : ℂ) ^ j.val * c3hEta ^ k.val * a () 1 * hs

/-- Every orbit matrix of the Euclidean $C_{3h}$-gain framework has $1$-dimensional kernel:
$\dim_{\mathbb{C}} \ker O_{\mathcal{G}_0}(\chi_{j,k}) = 1$ for all $(j, k) \in \Gamma$. -/
theorem finrank_ker_c3hEuclideanGainFramework_orbitMatrix (j : ZMod 2) (k : ZMod 3) :
    Module.finrank ℂ (LinearMap.ker
      (c3hEuclideanGainFramework.orbitMatrix (c3hChar j k)).toLinearMap) = 1 := by
  apply finrank_ker_eq_one_of_surjective_c3h
  intro y
  by_cases hjk : (⟨j, k⟩ : C3hGroup) = ⟨1, 0⟩
  · have hj : j = 1 := congrArg C3hGroup.fst hjk
    have hk : k = 0 := congrArg C3hGroup.snd hjk
    subst hj; subst hk
    have hsq3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    let x0 : ℂ := (y 1 - y 0) / (4 * Real.sqrt 3)
    let x1 : ℂ := -(y 0 + 3 * Real.sqrt 3 * x0) / 3
    refine ⟨constVec Unit (vec3 x0 x1 0), ?_⟩
    ext e
    obtain ⟨h0, h1⟩ := c3hEuclideanGainFramework_orbitMatrix_apply 1 0
      (constVec Unit (vec3 x0 x1 0))
    fin_cases e
    · change c3hEuclideanGainFramework.orbitMatrix (c3hChar 1 0)
        (constVec Unit (vec3 x0 x1 0)) 0 = y 0
      rw [h0]
      simp only [constVec_apply, vec3_zero, vec3_one, ZMod.val_zero, pow_zero, x1]
      ring
    · change c3hEuclideanGainFramework.orbitMatrix (c3hChar 1 0)
        (constVec Unit (vec3 x0 x1 0)) 1 = y 1
      rw [h1]
      simp only [constVec_apply, vec3_zero, vec3_one, vec3_two, eucl_zmod2_val_one, ZMod.val_zero,
        pow_one, pow_zero, x1, x0]
      field_simp [hsq3]
      ring
  · have hc_ne := one_add_sign_c3hEta_ne_zero hjk
    let x1 : ℂ := -y 0 / 3
    let x2 : ℂ := (y 1 - y 0) / (2 * (1 + (-1 : ℂ) ^ j.val * c3hEta ^ k.val))
    refine ⟨constVec Unit (vec3 0 x1 x2), ?_⟩
    ext e
    obtain ⟨h0, h1⟩ := c3hEuclideanGainFramework_orbitMatrix_apply j k
      (constVec Unit (vec3 0 x1 x2))
    fin_cases e
    · change c3hEuclideanGainFramework.orbitMatrix (c3hChar j k)
        (constVec Unit (vec3 0 x1 x2)) 0 = y 0
      rw [h0]
      simp only [constVec_apply, vec3_zero, vec3_one, mul_zero, zero_add, x1]
      ring
    · change c3hEuclideanGainFramework.orbitMatrix (c3hChar j k)
        (constVec Unit (vec3 0 x1 x2)) 1 = y 1
      rw [h1]
      simp only [constVec_apply, vec3_zero, vec3_one, vec3_two, mul_zero, zero_add, x1, x2]
      have h2c : (2 * (1 + (-1 : ℂ) ^ j.val * c3hEta ^ k.val)) ≠ 0 :=
        mul_ne_zero two_ne_zero hc_ne
      field_simp [h2c]
      ring

/-- The kernel generator $u_{0,0} = (1, -\sqrt{3}, 0)$ for the Euclidean framework. -/
def c3hEuclU00 : EuclideanSpace ℂ (Fin 3) := vec3 1 (-(Real.sqrt 3 : ℂ)) 0
/-- The kernel generator $u_{1,1} = (i, 1, -2\bar{\eta})$ for the Euclidean framework. -/
def c3hEuclU11 : EuclideanSpace ℂ (Fin 3) := vec3 I 1 (-2 * star c3hEta)
/-- The kernel generator $u_{1,2} = (i, -1, 2\eta)$ for the Euclidean framework. -/
def c3hEuclU12 : EuclideanSpace ℂ (Fin 3) := vec3 I (-1) (2 * c3hEta)

theorem c3hEuclU00_def : c3hEuclU00 = vec3 1 (-(Real.sqrt 3 : ℂ)) 0 := by rfl
theorem c3hEuclU11_def : c3hEuclU11 = vec3 I 1 (-2 * star c3hEta) := by rfl
theorem c3hEuclU12_def : c3hEuclU12 = vec3 I (-1) (2 * c3hEta) := by rfl

/-- The vector $u_{0,0} = (1, -\sqrt{3}, 0)$ spans $\ker O_{\mathcal{G}_0}(\chi_{0,0})$. -/
theorem ker_c3hEuclideanGainFramework_orbitMatrix_00 :
    Submodule.span ℂ {constVec Unit c3hEuclU00} =
      LinearMap.ker (c3hEuclideanGainFramework.orbitMatrix (c3hChar 0 0)).toLinearMap := by
  apply eq_span_singleton_of_finrank_eq_one
    (finrank_ker_c3hEuclideanGainFramework_orbitMatrix 0 0)
  · rw [LinearMap.mem_ker]
    ext e
    obtain ⟨h0, h1⟩ := c3hEuclideanGainFramework_orbitMatrix_apply 0 0 (constVec Unit c3hEuclU00)
    fin_cases e
    · change c3hEuclideanGainFramework.orbitMatrix (c3hChar 0 0)
        (constVec Unit c3hEuclU00) 0 = 0
      rw [h0]; simp [c3hEuclU00_def]; ring
    · change c3hEuclideanGainFramework.orbitMatrix (c3hChar 0 0)
        (constVec Unit c3hEuclU00) 1 = 0
      rw [h1]; simp [c3hEuclU00_def]; ring
  · intro h
    have h0 := congrArg (fun x : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) ↦ x () 0) h
    simp [c3hEuclU00_def] at h0

/-- The vector $u_{1,1} = (i, 1, -2\bar{\eta})$ spans $\ker O_{\mathcal{G}_0}(\chi_{1,1})$. -/
theorem ker_c3hEuclideanGainFramework_orbitMatrix_11 :
    Submodule.span ℂ {constVec Unit c3hEuclU11} =
      LinearMap.ker (c3hEuclideanGainFramework.orbitMatrix (c3hChar 1 1)).toLinearMap := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : (Real.sqrt 3 : ℂ) ^ 2 * I ^ 2 = -3 := by rw [hs, Complex.I_sq]; norm_num
  apply eq_span_singleton_of_finrank_eq_one
    (finrank_ker_c3hEuclideanGainFramework_orbitMatrix 1 1)
  · rw [LinearMap.mem_ker]
    ext e
    obtain ⟨h0, h1'⟩ := c3hEuclideanGainFramework_orbitMatrix_apply 1 1 (constVec Unit c3hEuclU11)
    fin_cases e
    · change c3hEuclideanGainFramework.orbitMatrix (c3hChar 1 1)
        (constVec Unit c3hEuclU11) 0 = 0
      rw [h0]
      simp only [constVec_apply, c3hEuclU11_def, vec3_zero, vec3_one, eucl_zmod3_val_one, pow_one,
        one_add_two_mul_c3hEta]
      linear_combination -h1
    · change c3hEuclideanGainFramework.orbitMatrix (c3hChar 1 1)
        (constVec Unit c3hEuclU11) 1 = 0
      rw [h1']
      simp only [constVec_apply, c3hEuclU11_def, vec3_zero, vec3_one, vec3_two, eucl_zmod2_val_one,
        eucl_zmod3_val_one, pow_one, neg_one_mul]
      rw [star_c3hEta_eq, c3hEta_eq]
      push_cast; ring
  · intro h
    have h1 := congrArg (fun x : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) ↦ x () 1) h
    simp [c3hEuclU11_def] at h1

/-- The vector $u_{1,2} = (i, -1, 2\eta)$ spans $\ker O_{\mathcal{G}_0}(\chi_{1,2})$. -/
theorem ker_c3hEuclideanGainFramework_orbitMatrix_12 :
    Submodule.span ℂ {constVec Unit c3hEuclU12} =
      LinearMap.ker (c3hEuclideanGainFramework.orbitMatrix (c3hChar 1 2)).toLinearMap := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : (Real.sqrt 3 : ℂ) ^ 2 * I ^ 2 = -3 := by rw [hs, Complex.I_sq]; norm_num
  apply eq_span_singleton_of_finrank_eq_one
    (finrank_ker_c3hEuclideanGainFramework_orbitMatrix 1 2)
  · rw [LinearMap.mem_ker]
    ext e
    obtain ⟨h0, h1'⟩ := c3hEuclideanGainFramework_orbitMatrix_apply 1 2 (constVec Unit c3hEuclU12)
    fin_cases e
    · change c3hEuclideanGainFramework.orbitMatrix (c3hChar 1 2)
        (constVec Unit c3hEuclU12) 0 = 0
      rw [h0]
      simp only [constVec_apply, c3hEuclU12_def, vec3_zero, vec3_one, eucl_zmod3_val_two,
        c3hEta_sq_eq_star, one_add_two_mul_star_c3hEta]
      linear_combination h1
    · change c3hEuclideanGainFramework.orbitMatrix (c3hChar 1 2)
        (constVec Unit c3hEuclU12) 1 = 0
      rw [h1']
      simp only [constVec_apply, c3hEuclU12_def, vec3_zero, vec3_one, vec3_two, eucl_zmod2_val_one,
        pow_one, eucl_zmod3_val_two, c3hEta_sq_eq_star, neg_one_mul]
      rw [star_c3hEta_eq, c3hEta_eq]
      push_cast; ring
  · intro h
    have h1 := congrArg (fun x : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin 3)) ↦ x () 1) h
    simp [c3hEuclU12_def] at h1

/-- Action of $\tau(0, 1)$ and $\tau(0, 2)$ on $u_{0,0} = (1, -\sqrt{3}, 0)$. -/
theorem c3hRot_c3hEuclU00 :
    c3hRot c3hEuclU00 = vec3 (-2) 0 0 ∧
      c3hRot (c3hRot c3hEuclU00) = vec3 1 (Real.sqrt 3 : ℂ) 0 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : c3hRot c3hEuclU00 = vec3 (-2) 0 0 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, c3hRot_apply, c3hEuclU00_def, vec3_zero, vec3_one]
      push_cast; linear_combination (-(1 / 2 : ℂ)) * hs
    · simp only [Fin.mk_one, c3hRot_apply, c3hEuclU00_def, vec3_zero, vec3_one]
      push_cast; ring
    · simp [c3hEuclU00_def]
  refine ⟨h1, ?_⟩
  rw [h1]
  ext i; fin_cases i <;> simp

/-- Explicit vertex components of $z(\chi_{0,0}, u_{0,0})$ and verification that it describes an
anticlockwise infinitesimal rotation about the $z$-axis: $z_{(l,m)} = e_z \times p(v_{l,m})$. -/
theorem c3hEuclidean_z00_components :
    (∀ l : ZMod 2,
      c3hEuclideanGainFramework.chiSymVec (c3hChar 0 0) (constVec Unit c3hEuclU00) ⟨l, 0⟩ () =
        vec3 1 (-(Real.sqrt 3 : ℂ)) 0 ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 0 0) (constVec Unit c3hEuclU00) ⟨l, 1⟩ () =
        vec3 (-2) 0 0 ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 0 0) (constVec Unit c3hEuclU00) ⟨l, 2⟩ () =
        vec3 1 (Real.sqrt 3 : ℂ) 0) ∧
    (∀ v : C3hGroup,
      vec3Re (c3hEuclideanGainFramework.chiSymVec (c3hChar 0 0)
        (constVec Unit c3hEuclU00) v ()) =
        WithLp.toLp 2 (crossProduct ![0, 0, (1 : ℝ)] (c3hPlacement v).ofLp)) := by
  obtain ⟨hr1, hr2⟩ := c3hRot_c3hEuclU00
  obtain ⟨g00, g01, g02, g10, g11, g12⟩ := c3hRefl_pow_mul_c3hRot_pow_cases c3hEuclU00
  have hcomp : ∀ l : ZMod 2,
      c3hEuclideanGainFramework.chiSymVec (c3hChar 0 0) (constVec Unit c3hEuclU00) ⟨l, 0⟩ () =
        vec3 1 (-(Real.sqrt 3 : ℂ)) 0 ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 0 0) (constVec Unit c3hEuclU00) ⟨l, 1⟩ () =
        vec3 (-2) 0 0 ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 0 0) (constVec Unit c3hEuclU00) ⟨l, 2⟩ () =
        vec3 1 (Real.sqrt 3 : ℂ) 0 := by
    intro l
    rcases eucl_zmod2_cases l with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g00]
        simp [c3hEuclU00_def]
      · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g01, hr1]; simp
      · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g02, hr2]; simp
    · refine ⟨?_, ?_, ?_⟩
      · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g10]
        ext i; fin_cases i <;> simp [c3hEuclU00_def]
      · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g11, hr1]
        ext i; fin_cases i <;> simp
      · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g12, hr2]
        ext i; fin_cases i <;> simp
  refine ⟨hcomp, ?_⟩
  intro ⟨l, m⟩
  obtain ⟨h00, h10, h01, h11, h02, h12⟩ := c3hPlacement_values
  rcases eucl_zmod2_cases l with rfl | rfl <;> rcases eucl_zmod3_cases m with rfl | rfl | rfl
  · rw [(hcomp 0).1, h00]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [(hcomp 0).2.1, h01]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [(hcomp 0).2.2, h02]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [(hcomp 1).1, h10]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [(hcomp 1).2.1, h11]; ext i; fin_cases i <;> simp [crossProduct]
  · rw [(hcomp 1).2.2, h12]; ext i; fin_cases i <;> simp [crossProduct]

/-- Explicit six vertex components of $z(\chi_{1,1}, u_{1,1})$ and verification that its real part
is an infinitesimal rotation about the $x$-axis ($-e_x \times p$) and its imaginary part is an
infinitesimal rotation about the $y$-axis ($e_y \times p$). -/
theorem c3hEuclidean_z11_components :
    (c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hEuclU11) ⟨0, 0⟩ () =
        vec3 I 1 (-2 * star c3hEta) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hEuclU11) ⟨0, 1⟩ () =
        vec3 I 1 (-2) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hEuclU11) ⟨0, 2⟩ () =
        vec3 I 1 (-2 * c3hEta) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hEuclU11) ⟨1, 0⟩ () =
        vec3 (-I) (-1) (-2 * star c3hEta) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hEuclU11) ⟨1, 1⟩ () =
        vec3 (-I) (-1) (-2) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hEuclU11) ⟨1, 2⟩ () =
        vec3 (-I) (-1) (-2 * c3hEta)) ∧
    (∀ v : C3hGroup,
      vec3Re (c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1)
          (constVec Unit c3hEuclU11) v ()) =
        WithLp.toLp 2 (crossProduct ![(-1 : ℝ), 0, 0] (c3hPlacement v).ofLp) ∧
      vec3Im (c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1)
          (constVec Unit c3hEuclU11) v ()) =
        WithLp.toLp 2 (crossProduct ![0, (1 : ℝ), 0] (c3hPlacement v).ofLp)) := by
  have hmul : c3hEta * (starRingEnd ℂ) c3hEta = 1 := c3hEta_mul_star
  have hmul' : (starRingEnd ℂ) c3hEta * c3hEta = 1 := star_mul_c3hEta
  have hsq : c3hEta ^ 2 = star c3hEta := c3hEta_sq_eq_star
  have hst : (starRingEnd ℂ) c3hEta * (starRingEnd ℂ) c3hEta = c3hEta := by
    change star c3hEta * star c3hEta = c3hEta
    rw [← hsq, show c3hEta ^ 2 * c3hEta ^ 2 = c3hEta ^ 3 * c3hEta by ring, c3hEta_cube, one_mul]
  have hrot_e3 : c3hRot c3hEigVec3 = star c3hEta • c3hEigVec3 := by
    have h := (isJointEigenvector_iff.mp isJointEigenvector_c3hEigVec3).2 1
    simp only [dτCLM_apply, c3hGenPair_one, dτ_c3hTau_zero_one, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h
    exact h
  have hrot_e1 : c3hRot c3hEigVec1 = c3hEigVec1 := by
    ext i; fin_cases i <;> simp [c3hEigVec1_def]
  have hdecomp : c3hEuclU11 = c3hEigVec3 + (-2 * star c3hEta) • c3hEigVec1 := by
    ext i; fin_cases i <;> simp [c3hEuclU11_def, c3hEigVec3_def, c3hEigVec1_def]
  have hrot : c3hRot c3hEuclU11 = vec3 (star c3hEta * I) (star c3hEta) (-2 * star c3hEta) := by
    rw [hdecomp, map_add, map_smul, hrot_e3, hrot_e1]
    ext i; fin_cases i <;> simp [c3hEigVec3_def, c3hEigVec1_def]
  have hrot2 : c3hRot (c3hRot c3hEuclU11) = vec3 (c3hEta * I) c3hEta (-2 * star c3hEta) := by
    rw [hdecomp, map_add, map_smul, hrot_e3, hrot_e1, map_add, map_smul, map_smul, hrot_e3,
      hrot_e1, smul_smul]
    ext i; fin_cases i <;> simp [c3hEigVec3_def, c3hEigVec1_def, hst]
  obtain ⟨g00, g01, g02, g10, g11, g12⟩ := c3hRefl_pow_mul_c3hRot_pow_cases c3hEuclU11
  have hvals :
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hEuclU11) ⟨0, 0⟩ () =
        vec3 I 1 (-2 * star c3hEta) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hEuclU11) ⟨0, 1⟩ () =
        vec3 I 1 (-2) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hEuclU11) ⟨0, 2⟩ () =
        vec3 I 1 (-2 * c3hEta) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hEuclU11) ⟨1, 0⟩ () =
        vec3 (-I) (-1) (-2 * star c3hEta) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hEuclU11) ⟨1, 1⟩ () =
        vec3 (-I) (-1) (-2) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1) (constVec Unit c3hEuclU11) ⟨1, 2⟩ () =
        vec3 (-I) (-1) (-2 * c3hEta) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g00]
      simp [c3hEuclU11_def]
    · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g01, hrot]
      ext i; fin_cases i <;> simp [eucl_zmod3_val_one, hmul]
      · linear_combination I * hmul
      · linear_combination 2 * hmul
    · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g02, hrot2]
      ext i; fin_cases i <;> simp [eucl_zmod3_val_one, eucl_zmod3_val_two, hsq, hmul']
      · linear_combination I * hmul'
      · linear_combination 2 * hst
    · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g10]
      ext i; fin_cases i <;> simp [c3hEuclU11_def, eucl_zmod2_val_one]
    · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g11, hrot]
      ext i; fin_cases i <;> simp [eucl_zmod2_val_one, eucl_zmod3_val_one, hmul]
      · linear_combination I * hmul
      · linear_combination 2 * hmul
    · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g12, hrot2]
      ext i; fin_cases i <;> simp [eucl_zmod2_val_one, eucl_zmod3_val_one, eucl_zmod3_val_two,
        hsq, hmul']
      · linear_combination I * hmul'
      · linear_combination 2 * hst
  refine ⟨hvals, ?_⟩
  intro ⟨l, m⟩
  obtain ⟨z00, z01, z02, z10, z11, z12⟩ := hvals
  obtain ⟨p00, p10, p01, p11, p02, p12⟩ := c3hPlacement_values
  rcases eucl_zmod2_cases l with rfl | rfl <;> rcases eucl_zmod3_cases m with rfl | rfl | rfl
  · rw [z00, p00]; constructor <;> (ext i; fin_cases i <;>
      simp [crossProduct, star_c3hEta_eq]; ring)
  · rw [z01, p01]; constructor <;> (ext i; fin_cases i <;> simp [crossProduct])
  · rw [z02, p02]; constructor <;> (ext i; fin_cases i <;>
      simp [crossProduct, c3hEta_eq]; ring)
  · rw [z10, p10]; constructor <;> (ext i; fin_cases i <;>
      simp [crossProduct, star_c3hEta_eq]; ring)
  · rw [z11, p11]; constructor <;> (ext i; fin_cases i <;> simp [crossProduct])
  · rw [z12, p12]; constructor <;> (ext i; fin_cases i <;>
      simp [crossProduct, c3hEta_eq]; ring)

/-- Explicit six vertex components of $z(\chi_{1,2}, u_{1,2})$ and verification that its real part
is the opposite $x$-axis rotation and its imaginary part coincides with the $y$-axis rotation of
$z(\chi_{1,1}, u_{1,1})$. -/
theorem c3hEuclidean_z12_components :
    (c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hEuclU12) ⟨0, 0⟩ () =
        vec3 I (-1) (2 * c3hEta) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hEuclU12) ⟨0, 1⟩ () =
        vec3 I (-1) 2 ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hEuclU12) ⟨0, 2⟩ () =
        vec3 I (-1) (2 * star c3hEta) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hEuclU12) ⟨1, 0⟩ () =
        vec3 (-I) 1 (2 * c3hEta) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hEuclU12) ⟨1, 1⟩ () =
        vec3 (-I) 1 2 ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hEuclU12) ⟨1, 2⟩ () =
        vec3 (-I) 1 (2 * star c3hEta)) ∧
    (∀ v : C3hGroup,
      vec3Re (c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2)
          (constVec Unit c3hEuclU12) v ()) =
        -vec3Re (c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1)
          (constVec Unit c3hEuclU11) v ()) ∧
      vec3Im (c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2)
          (constVec Unit c3hEuclU12) v ()) =
        vec3Im (c3hEuclideanGainFramework.chiSymVec (c3hChar 1 1)
          (constVec Unit c3hEuclU11) v ())) := by
  have hmul : c3hEta * (starRingEnd ℂ) c3hEta = 1 := c3hEta_mul_star
  have hmul' : (starRingEnd ℂ) c3hEta * c3hEta = 1 := star_mul_c3hEta
  have hsq : c3hEta ^ 2 = star c3hEta := c3hEta_sq_eq_star
  have hsq' : c3hEta * c3hEta = (starRingEnd ℂ) c3hEta := by
    simpa [sq, Complex.star_def] using hsq
  have hpow4 : c3hEta ^ 4 = c3hEta := by
    calc c3hEta ^ 4 = c3hEta ^ 3 * c3hEta := by ring
      _ = c3hEta := by rw [c3hEta_cube, one_mul]
  have hrot_e2 : c3hRot c3hEigVec2 = c3hEta • c3hEigVec2 := by
    have h := (isJointEigenvector_iff.mp isJointEigenvector_c3hEigVec2).2 1
    simp only [dτCLM_apply, c3hGenPair_one, dτ_c3hTau_zero_one, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h
    exact h
  have hrot_e1 : c3hRot c3hEigVec1 = c3hEigVec1 := by
    ext i; fin_cases i <;> simp [c3hEigVec1_def]
  have hdecomp : c3hEuclU12 = (-1 : ℂ) • c3hEigVec2 + (2 * c3hEta) • c3hEigVec1 := by
    ext i; fin_cases i <;> simp [c3hEuclU12_def, c3hEigVec2_def, c3hEigVec1_def]
  have hrot : c3hRot c3hEuclU12 = vec3 (c3hEta * I) (-c3hEta) (2 * c3hEta) := by
    rw [hdecomp, map_add, map_smul, map_smul, hrot_e2, hrot_e1]
    ext i; fin_cases i <;> simp [c3hEigVec2_def, c3hEigVec1_def]
  have hrot2 :
      c3hRot (c3hRot c3hEuclU12) = vec3 (star c3hEta * I) (-star c3hEta) (2 * c3hEta) := by
    rw [hdecomp, map_add, map_smul, map_smul, hrot_e2, hrot_e1, map_add, map_smul, map_smul,
      map_smul, hrot_e2, hrot_e1]
    ext i; fin_cases i <;> simp [c3hEigVec2_def, c3hEigVec1_def]
    · linear_combination I * hsq'
    · linear_combination hsq'
  obtain ⟨g00, g01, g02, g10, g11, g12⟩ := c3hRefl_pow_mul_c3hRot_pow_cases c3hEuclU12
  have hvals :
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hEuclU12) ⟨0, 0⟩ () =
        vec3 I (-1) (2 * c3hEta) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hEuclU12) ⟨0, 1⟩ () =
        vec3 I (-1) 2 ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hEuclU12) ⟨0, 2⟩ () =
        vec3 I (-1) (2 * star c3hEta) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hEuclU12) ⟨1, 0⟩ () =
        vec3 (-I) 1 (2 * c3hEta) ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hEuclU12) ⟨1, 1⟩ () =
        vec3 (-I) 1 2 ∧
      c3hEuclideanGainFramework.chiSymVec (c3hChar 1 2) (constVec Unit c3hEuclU12) ⟨1, 2⟩ () =
        vec3 (-I) 1 (2 * star c3hEta) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g00]
      simp [c3hEuclU12_def]
    · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g01, hrot]
      ext i; fin_cases i <;> simp [eucl_zmod3_val_one, eucl_zmod3_val_two, hsq, hmul']
      · linear_combination I * hmul'
      · linear_combination 2 * hmul'
    · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g02, hrot2]
      ext i; fin_cases i <;> simp [eucl_zmod3_val_two, hpow4, hmul]
      · linear_combination I * hmul
      · linear_combination 2 * hsq'
    · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g10]
      ext i; fin_cases i <;> simp [c3hEuclU12_def, eucl_zmod2_val_one]
    · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g11, hrot]
      ext i; fin_cases i <;> simp [eucl_zmod2_val_one, eucl_zmod3_val_one, eucl_zmod3_val_two,
        hsq, hmul']
      · linear_combination I * hmul'
      · linear_combination 2 * hmul'
    · rw [c3hEuclideanGainFramework_def, c3hGainFramework_chiSymVec_apply, g12, hrot2]
      ext i; fin_cases i <;> simp [eucl_zmod2_val_one, eucl_zmod3_val_two, hpow4, hmul]
      · linear_combination I * hmul
      · linear_combination 2 * hsq'
  refine ⟨hvals, ?_⟩
  intro ⟨l, m⟩
  obtain ⟨z00, z01, z02, z10, z11, z12⟩ := hvals
  obtain ⟨w00, w01, w02, w10, w11, w12⟩ := c3hEuclidean_z11_components.1
  rcases eucl_zmod2_cases l with rfl | rfl <;> rcases eucl_zmod3_cases m with rfl | rfl | rfl
  · rw [z00, w00]; constructor <;> (ext i; fin_cases i <;> (rw [star_c3hEta_eq, c3hEta_eq]; simp))
  · rw [z01, w01]; constructor <;> (ext i; fin_cases i <;> simp)
  · rw [z02, w02]; constructor <;> (ext i; fin_cases i <;> (rw [star_c3hEta_eq, c3hEta_eq]; simp))
  · rw [z10, w10]; constructor <;> (ext i; fin_cases i <;> (rw [star_c3hEta_eq, c3hEta_eq]; simp))
  · rw [z11, w11]; constructor <;> (ext i; fin_cases i <;> simp)
  · rw [z12, w12]; constructor <;> (ext i; fin_cases i <;> (rw [star_c3hEta_eq, c3hEta_eq]; simp))

end Papers.arxiv_2503_22457
