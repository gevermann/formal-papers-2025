module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Willems, Axel Klar, Giovanni Samaey,
   "Higher-Order Meshless Schemes for Hyperbolic Equations", arXiv:2504.05942,
   https://arxiv.org/abs/2504.05942, DOI: https://doi.org/10.1007/s10915-025-03124-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05942.Defs
public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weights

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher-Order Meshless MUSCL–MOOD and WENO Schemes

Formalization of Section 4 of Willems, Klar, and Samaey (`arXiv:2504.05942`):
1. **1D Meshless MUSCL (`section:MUSCLMOOD1D`)**: `muscl1DReconLeft`, `muscl1DReconRight`,
   `muscl1DMidpoint`, `muscl1DRhs`, quadratic exactness (`muscl1D_quadratic_exact`), and a
   3-point non-positivity witness (`muscl1D_not_positive_witness`).
2. **MOOD & Improved `u2` Detection (`section:MUSCLMOOD1D`)**: `SatisfiesStrictDMP`,
   `strictDMP_nonneg`, curvature extrema (`curvMin`, `curvMax`, `absCurvMin`, `absCurvMax`),
   `absCurvRatio_mem_Icc`, `diot_signed_curvRatio_gt_one`, `SatisfiesStrictU2`,
   `SatisfiesFlatDMP`, `SatisfiesRelaxedU2`, `IsMOODAdmissible`, `moodStep`, `moodStep_nonneg`,
   and sign-flip invariances (`strictU2_neg_invariant`, `relaxedU2_neg_invariant`,
   `flatDMP_neg_invariant`).
3. **2D Meshless MUSCL (`section:MUSCLMOOD2D`)**: `muscl2DReconLeft`, `muscl2DReconRight`
   (repaired `\Bar{u}_{ji}`), `muscl2DMidpoint`, `muscl2DRhs`, and `muscl2D_quadratic_exact`.
4. **1D & 2D Meshless WENO (`section:WENO1D`, `section:WENO2D`)**: `weno1DSmoothness`,
   `weno1DOptWeights`, `weno1DDeriv`, `weno2DSmoothness`, `weno2DDeriv`, `weno1DDeriv_const`,
   `weno1DDeriv_bounds`, `weno2DDeriv_const`, and `weno2DDeriv_bounds`.

All results are proved under standard Lean axioms.

## Source correspondence
* `section:MUSCLMOOD1D` (`main.tex:278-316`), eqs. `(20)`–`(34)`: 1D MUSCL reconstruction,
  quadratic exactness, non-positivity witness, and MOOD `u2` admissibility.
* `section:MUSCLMOOD2D` (`main.tex:317-335`), eqs. `(35)`–`(36)`: 2D MUSCL reconstruction and
  quadratic exactness.
* `section:WENO1D` & `section:WENO2D` (`main.tex:336-361`): 1D/2D meshless WENO schemes.

## Formalization Notes
In `main.tex:333` (`eq:2DMUSCLmidpointRec2`), the left-hand side is misprinted as `\Bar{u}_{ij}`
instead of `\Bar{u}_{ji}`; `muscl2DReconRight` uses `\Bar{u}_{ji}`. See
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2504_05942

/-! ### 1. One-Dimensional Meshless MUSCL Reconstruction -/

section MUSCL1D

variable {ι : Type*}

/-- Quadratic MUSCL reconstruction `\Bar{u}_{ij}` from node `i` (`eq:1DMUSCLmidpointRec1`). -/
noncomputable def muscl1DReconLeft (x : ι → ℝ) (κ lam : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i j : ι) : ℝ :=
  u i + ((x j - x i) / 2) * (∑ k ∈ C i, κ i k * (u k - u i)) +
    ((x j - x i) ^ 2 / 8) * (∑ k ∈ C i, lam i k * (u k - u i))

/-- Definitional formula for `muscl1DReconLeft`. -/
theorem muscl1DReconLeft_def (x : ι → ℝ) (κ lam : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i j : ι) :
    muscl1DReconLeft x κ lam u C i j =
      u i + ((x j - x i) / 2) * (∑ k ∈ C i, κ i k * (u k - u i)) +
        ((x j - x i) ^ 2 / 8) * (∑ k ∈ C i, lam i k * (u k - u i)) := rfl

/-- Quadratic MUSCL reconstruction `\Bar{u}_{ji}` from node `j` (`eq:1DMUSCLmidpointRec2`). -/
noncomputable def muscl1DReconRight (x : ι → ℝ) (κ lam : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i j : ι) : ℝ :=
  u j - ((x j - x i) / 2) * (∑ k ∈ C j, κ j k * (u k - u j)) +
    ((x j - x i) ^ 2 / 8) * (∑ k ∈ C j, lam j k * (u k - u j))

/-- Definitional formula for `muscl1DReconRight`. -/
theorem muscl1DReconRight_def (x : ι → ℝ) (κ lam : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i j : ι) :
    muscl1DReconRight x κ lam u C i j =
      u j - ((x j - x i) / 2) * (∑ k ∈ C j, κ j k * (u k - u j)) +
        ((x j - x i) ^ 2 / 8) * (∑ k ∈ C j, lam j k * (u k - u j)) := rfl

/-- Upwind midpoint state `u_{ij}` (`main.tex:284`). -/
noncomputable def muscl1DMidpoint (a : ℝ) (x : ι → ℝ) (κ lam : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i j : ι) : ℝ :=
  if 0 < a * (x j - x i) then muscl1DReconLeft x κ lam u C i j
  else muscl1DReconRight x κ lam u C i j

/-- Definitional formula for `muscl1DMidpoint`. -/
theorem muscl1DMidpoint_def (a : ℝ) (x : ι → ℝ) (κ lam : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i j : ι) :
    muscl1DMidpoint a x κ lam u C i j =
      if 0 < a * (x j - x i) then muscl1DReconLeft x κ lam u C i j
      else muscl1DReconRight x κ lam u C i j := rfl

/-- Semi-discrete 1D meshless MUSCL advection operator (`eq:1DMUSCLGradient`). -/
noncomputable def muscl1DRhs (a : ℝ) (x : ι → ℝ) (κ lam : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i : ι) : ℝ :=
  -2 * a * ∑ j ∈ C i, κ i j * (muscl1DMidpoint a x κ lam u C i j - u i)

/-- Definitional formula for `muscl1DRhs`. -/
theorem muscl1DRhs_def (a : ℝ) (x : ι → ℝ) (κ lam : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i : ι) :
    muscl1DRhs a x κ lam u C i =
      -2 * a * ∑ j ∈ C i, κ i j * (muscl1DMidpoint a x κ lam u C i j - u i) := rfl

/-- Quadratic polynomial consistency conditions for 1D third-order MLS weights. -/
def IsQuadraticExact1D (x : ι → ℝ) (κ lam : ι → ι → ℝ) (C : ι → Finset ι) : Prop :=
  ∀ i : ι,
    (∑ k ∈ C i, κ i k * (x k - x i) = 1) ∧ (∑ k ∈ C i, κ i k * (x k - x i) ^ 2 = 0) ∧
    (∑ k ∈ C i, lam i k * (x k - x i) = 0) ∧ (∑ k ∈ C i, lam i k * (x k - x i) ^ 2 = 2)

/-- Definitional characterization of `IsQuadraticExact1D`. -/
theorem isQuadraticExact1D_def (x : ι → ℝ) (κ lam : ι → ι → ℝ) (C : ι → Finset ι) :
    IsQuadraticExact1D x κ lam C ↔
      ∀ i : ι,
        (∑ k ∈ C i, κ i k * (x k - x i) = 1) ∧ (∑ k ∈ C i, κ i k * (x k - x i) ^ 2 = 0) ∧
        (∑ k ∈ C i, lam i k * (x k - x i) = 0) ∧ (∑ k ∈ C i, lam i k * (x k - x i) ^ 2 = 2) :=
  Iff.rfl

private theorem sum_kappa_quad1D {x : ι → ℝ} {κ lam : ι → ι → ℝ} {C : ι → Finset ι}
    (hex : IsQuadraticExact1D x κ lam C) (c₀ c₁ c₂ : ℝ) (i : ι) :
    ∑ k ∈ C i, κ i k * ((c₀ + c₁ * x k + c₂ * x k ^ 2) - (c₀ + c₁ * x i + c₂ * x i ^ 2)) =
      c₁ + 2 * c₂ * x i := by
  obtain ⟨hk1, hk2, _, _⟩ := hex i
  have hterm : ∀ k ∈ C i,
      κ i k * ((c₀ + c₁ * x k + c₂ * x k ^ 2) - (c₀ + c₁ * x i + c₂ * x i ^ 2)) =
        (c₁ + 2 * c₂ * x i) * (κ i k * (x k - x i)) + c₂ * (κ i k * (x k - x i) ^ 2) :=
    fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hk1, hk2]; ring

private theorem sum_lam_quad1D {x : ι → ℝ} {κ lam : ι → ι → ℝ} {C : ι → Finset ι}
    (hex : IsQuadraticExact1D x κ lam C) (c₀ c₁ c₂ : ℝ) (i : ι) :
    ∑ k ∈ C i, lam i k * ((c₀ + c₁ * x k + c₂ * x k ^ 2) - (c₀ + c₁ * x i + c₂ * x i ^ 2)) =
      2 * c₂ := by
  obtain ⟨_, _, hl1, hl2⟩ := hex i
  have hterm : ∀ k ∈ C i,
      lam i k * ((c₀ + c₁ * x k + c₂ * x k ^ 2) - (c₀ + c₁ * x i + c₂ * x i ^ 2)) =
        (c₁ + 2 * c₂ * x i) * (lam i k * (x k - x i)) + c₂ * (lam i k * (x k - x i) ^ 2) :=
    fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hl1, hl2]; ring

/-- Left MUSCL reconstruction reproduces `P((x_i + x_j)/2)` on quadratics. -/
theorem muscl1DReconLeft_quadratic {x : ι → ℝ} {κ lam : ι → ι → ℝ} {C : ι → Finset ι}
    (hex : IsQuadraticExact1D x κ lam C) (c₀ c₁ c₂ : ℝ) (i j : ι) :
    muscl1DReconLeft x κ lam (fun z ↦ c₀ + c₁ * x z + c₂ * x z ^ 2) C i j =
      c₀ + c₁ * ((x i + x j) / 2) + c₂ * ((x i + x j) / 2) ^ 2 := by
  rw [muscl1DReconLeft_def, sum_kappa_quad1D hex c₀ c₁ c₂ i, sum_lam_quad1D hex c₀ c₁ c₂ i]; ring

/-- Right MUSCL reconstruction reproduces `P((x_i + x_j)/2)` on quadratics. -/
theorem muscl1DReconRight_quadratic {x : ι → ℝ} {κ lam : ι → ι → ℝ} {C : ι → Finset ι}
    (hex : IsQuadraticExact1D x κ lam C) (c₀ c₁ c₂ : ℝ) (i j : ι) :
    muscl1DReconRight x κ lam (fun z ↦ c₀ + c₁ * x z + c₂ * x z ^ 2) C i j =
      c₀ + c₁ * ((x i + x j) / 2) + c₂ * ((x i + x j) / 2) ^ 2 := by
  rw [muscl1DReconRight_def, sum_kappa_quad1D hex c₀ c₁ c₂ j, sum_lam_quad1D hex c₀ c₁ c₂ j]; ring

/-- Upwind MUSCL midpoint state reproduces `P((x_i + x_j)/2)` on quadratics. -/
theorem muscl1DMidpoint_quadratic {x : ι → ℝ} {κ lam : ι → ι → ℝ} {C : ι → Finset ι}
    (hex : IsQuadraticExact1D x κ lam C) (a c₀ c₁ c₂ : ℝ) (i j : ι) :
    muscl1DMidpoint a x κ lam (fun z ↦ c₀ + c₁ * x z + c₂ * x z ^ 2) C i j =
      c₀ + c₁ * ((x i + x j) / 2) + c₂ * ((x i + x j) / 2) ^ 2 := by
  rw [muscl1DMidpoint_def]; split_ifs
  · exact muscl1DReconLeft_quadratic hex c₀ c₁ c₂ i j
  · exact muscl1DReconRight_quadratic hex c₀ c₁ c₂ i j

/-- **1D MUSCL Quadratic Exactness (`section:MUSCLMOOD1D`)**: `muscl1DRhs` reproduces
`-a (c₁ + 2 c₂ x_i)` on every quadratic polynomial `P(z) = c₀ + c₁ z + c₂ z²`. -/
theorem muscl1D_quadratic_exact {x : ι → ℝ} {κ lam : ι → ι → ℝ} {C : ι → Finset ι}
    (hex : IsQuadraticExact1D x κ lam C) (a c₀ c₁ c₂ : ℝ) (i : ι) :
    muscl1DRhs a x κ lam (fun z ↦ c₀ + c₁ * x z + c₂ * x z ^ 2) C i =
      -a * (c₁ + 2 * c₂ * x i) := by
  rw [muscl1DRhs_def]; obtain ⟨hk1, hk2, _, _⟩ := hex i
  have hterm : ∀ j ∈ C i,
      κ i j * (muscl1DMidpoint a x κ lam (fun z ↦ c₀ + c₁ * x z + c₂ * x z ^ 2) C i j -
        (c₀ + c₁ * x i + c₂ * x i ^ 2)) =
      ((c₁ + 2 * c₂ * x i) / 2) * (κ i j * (x j - x i)) +
        (c₂ / 4) * (κ i j * (x j - x i) ^ 2) := fun j _ ↦ by
    rw [muscl1DMidpoint_quadratic hex a c₀ c₁ c₂ i j]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hk1, hk2]; ring

private def witnessStencil1D : Fin 3 → Finset (Fin 3)
  | 0 => {1, 2}
  | 1 => {0, 2}
  | 2 => {0, 1}

private noncomputable def witnessKappa1D : Fin 3 → Fin 3 → ℝ
  | 0 => ![0, 2, -(1 / 2 : ℝ)]
  | 1 => ![-(1 / 2 : ℝ), 0, 1 / 2]
  | 2 => ![1 / 2, -2, 0]

private def witnessLam1D : Fin 3 → Fin 3 → ℝ
  | 0 => ![0, -2, 1]
  | 1 => ![1, 0, 1]
  | 2 => ![1, -2, 0]

private theorem witness_quadratic_exact1D :
    IsQuadraticExact1D (![-1, 0, 1] : Fin 3 → ℝ)
      witnessKappa1D witnessLam1D witnessStencil1D := by
  intro i; fin_cases i <;> simp [witnessStencil1D, witnessKappa1D, witnessLam1D] <;> norm_num

/-- **Non-positivity witness (`main.tex:297`)**: on `x = ![-1, 0, 1]`, `u = ![0, 0, 1]`, `a = 1`,
`dt = 1/4`, and exact quadratic MLS weights, a forward Euler step at `x 1 = 0` is negative. -/
theorem muscl1D_not_positive_witness :
    ∃ (κ lam : Fin 3 → Fin 3 → ℝ) (C : Fin 3 → Finset (Fin 3)),
      let x : Fin 3 → ℝ := ![-1, 0, 1]
      let u : Fin 3 → ℝ := ![0, 0, 1]
      IsQuadraticExact1D x κ lam C ∧ (∀ k : Fin 3, 0 ≤ u k) ∧ x 1 = 0 ∧
      u 1 + (1 / 4 : ℝ) * muscl1DRhs 1 x κ lam u C 1 < 0 := by
  refine ⟨witnessKappa1D, witnessLam1D, witnessStencil1D, ?_⟩; dsimp only
  refine ⟨witness_quadratic_exact1D, fun k ↦ by fin_cases k <;> norm_num, by simp, ?_⟩
  rw [muscl1DRhs_def]
  have hsum : (∑ j ∈ witnessStencil1D 1, witnessKappa1D 1 j *
      (muscl1DMidpoint 1 (![-1, 0, 1] : Fin 3 → ℝ) witnessKappa1D witnessLam1D
        (![0, 0, 1] : Fin 3 → ℝ) witnessStencil1D 1 j -
        (![0, 0, 1] : Fin 3 → ℝ) 1)) = 1 / 4 := by
    simp only [witnessStencil1D, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    simp only [muscl1DMidpoint_def, muscl1DReconLeft_def, muscl1DReconRight_def,
      witnessStencil1D, witnessKappa1D, witnessLam1D]
    norm_num
  rw [hsum]; norm_num

end MUSCL1D

/-! ### 2. MOOD Admissibility Criteria and Improved `u2` Detection -/

section MOOD

variable {ι : Type*}

/-- Strict Discrete Maximum Principle (`eq:DMP`) over `{i} ∪ C`. -/
def SatisfiesStrictDMP (uOld uNew : ι → ℝ) (C : Finset ι) (i : ι) : Prop :=
  (uOld i ≤ uNew i ∨ ∃ j ∈ C, uOld j ≤ uNew i) ∧
  (uNew i ≤ uOld i ∨ ∃ j ∈ C, uNew i ≤ uOld j)

/-- Definitional characterization of `SatisfiesStrictDMP`. -/
theorem satisfiesStrictDMP_def (uOld uNew : ι → ℝ) (C : Finset ι) (i : ι) :
    SatisfiesStrictDMP uOld uNew C i ↔
      (uOld i ≤ uNew i ∨ ∃ j ∈ C, uOld j ≤ uNew i) ∧
      (uNew i ≤ uOld i ∨ ∃ j ∈ C, uNew i ≤ uOld j) := Iff.rfl

/-- Strict DMP preserves nonnegativity from `{i} ∪ C` to `uNew i`. -/
theorem strictDMP_nonneg {uOld uNew : ι → ℝ} {C : Finset ι} {i : ι}
    (h0 : 0 ≤ uOld i) (hC : ∀ j ∈ C, 0 ≤ uOld j)
    (hdmp : SatisfiesStrictDMP uOld uNew C i) : 0 ≤ uNew i := by
  rcases hdmp.1 with hi | ⟨j, hj, hju⟩
  · exact le_trans h0 hi
  · exact le_trans (hC j hj) hju

private theorem inf'_neg (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    s.inf' hs (fun k ↦ -f k) = -s.sup' hs f := by
  apply le_antisymm
  · rw [le_neg]
    exact (Finset.sup'_le_iff hs f).mpr fun k hk ↦ le_neg.mp (Finset.inf'_le (fun k ↦ -f k) hk)
  · exact (Finset.le_inf'_iff hs _).mpr fun k hk ↦ neg_le_neg (Finset.le_sup' f hk)

private theorem sup'_neg (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    s.sup' hs (fun k ↦ -f k) = -s.inf' hs f := by
  have h := inf'_neg s hs (fun k ↦ -f k); simp only [neg_neg] at h; linarith

variable [DecidableEq ι]

/-- Minimum signed curvature `\mathcal{X}_i^{min}` over `{i} ∪ C` (`main.tex:303`). -/
def curvMin (d2u : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  (insert i C).inf' (Finset.insert_nonempty i C) d2u

/-- Maximum signed curvature `\mathcal{X}_i^{max}` over `{i} ∪ C` (`main.tex:303`). -/
def curvMax (d2u : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  (insert i C).sup' (Finset.insert_nonempty i C) d2u

/-- Minimum absolute curvature `\Tilde{\mathcal{X}}_i^{min}` over `{i} ∪ C` (`main.tex:302`). -/
def absCurvMin (d2u : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  (insert i C).inf' (Finset.insert_nonempty i C) fun k ↦ |d2u k|

/-- Maximum absolute curvature `\Tilde{\mathcal{X}}_i^{max}` over `{i} ∪ C` (`main.tex:302`). -/
def absCurvMax (d2u : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  (insert i C).sup' (Finset.insert_nonempty i C) fun k ↦ |d2u k|

/-- Nonnegativity of `absCurvMin`. -/
theorem absCurvMin_nonneg (d2u : ι → ℝ) (C : Finset ι) (i : ι) : 0 ≤ absCurvMin d2u C i :=
  (Finset.le_inf'_iff (Finset.insert_nonempty i C) _).mpr fun k _ ↦ abs_nonneg (d2u k)

/-- `absCurvMin ≤ absCurvMax`. -/
theorem absCurvMin_le_absCurvMax (d2u : ι → ℝ) (C : Finset ι) (i : ι) :
    absCurvMin d2u C i ≤ absCurvMax d2u C i :=
  le_trans (Finset.inf'_le _ (Finset.mem_insert_self i C))
    (Finset.le_sup' (fun k ↦ |d2u k|) (Finset.mem_insert_self i C))

/-- The unsigned curvature ratio `\Tilde{\mathcal{X}}_i^{min} / \Tilde{\mathcal{X}}_i^{max}`
lies in `[0, 1]` whenever `0 < absCurvMax d2u C i` (`main.tex:301-307`). -/
theorem absCurvRatio_mem_Icc {d2u : ι → ℝ} {C : Finset ι} {i : ι}
    (hpos : 0 < absCurvMax d2u C i) :
    0 ≤ absCurvMin d2u C i / absCurvMax d2u C i ∧
    absCurvMin d2u C i / absCurvMax d2u C i ≤ 1 :=
  ⟨div_nonneg (absCurvMin_nonneg d2u C i) hpos.le,
    (div_le_one hpos).mpr (absCurvMin_le_absCurvMax d2u C i)⟩

/-- Critique of Diot et al. Definition 3.4 (`main.tex:301`): at a strict local maximum where
`curvMin < curvMax < 0`, the signed curvature ratio `curvMin / curvMax` exceeds `1`. -/
theorem diot_signed_curvRatio_gt_one {d2u : ι → ℝ} {C : Finset ι} {i : ι}
    (hlt : curvMin d2u C i < curvMax d2u C i) (hneg : curvMax d2u C i < 0) :
    1 < curvMin d2u C i / curvMax d2u C i := by
  rw [lt_div_iff_of_neg hneg]; linarith

/-- Strict `u2` smooth-extremum detection criterion (`eq:MOODu3A`–`eq:MOODu3B`). -/
def SatisfiesStrictU2 (d2u : ι → ℝ) (C : Finset ι) (i : ι) : Prop :=
  0 < curvMin d2u C i * curvMax d2u C i ∧ 1 / 2 ≤ absCurvMin d2u C i / absCurvMax d2u C i

/-- Flat-region relaxation of DMP (`eq:RelaxedDMP`, `main.tex:311`). -/
def SatisfiesFlatDMP (uOld : ι → ℝ) (C : Finset ι) (δ : ℝ) (i : ι) : Prop :=
  |(insert i C).sup' (Finset.insert_nonempty i C) uOld -
    (insert i C).inf' (Finset.insert_nonempty i C) uOld| ≤ δ ^ 3

/-- Relaxed `u2` detection criterion (`eq:MOODu4A`–`eq:MOODu4B`, `main.tex:313-314`). -/
def SatisfiesRelaxedU2 (d2u : ι → ℝ) (C : Finset ι) (δ : ℝ) (i : ι) : Prop :=
  -δ < curvMin d2u C i * curvMax d2u C i ∧
  (1 / 2 ≤ absCurvMin d2u C i / absCurvMax d2u C i ∨ absCurvMax d2u C i < δ)

/-- Combined MOOD admissibility predicate (`main.tex:304-315`). -/
def IsMOODAdmissible (uOld uCand d2u : ι → ℝ) (C : Finset ι) (δ : ℝ) (i : ι) : Prop :=
  SatisfiesStrictDMP uOld uCand C i ∨
  SatisfiesFlatDMP uOld C δ i ∨
  SatisfiesRelaxedU2 d2u C δ i

/-- MOOD cell update selecting `uCand i` when admissible and `uFallback i` otherwise. -/
noncomputable def moodStep (uOld uCand uFallback d2u : ι → ℝ)
    (C : Finset ι) (δ : ℝ) (i : ι) : ℝ := by
  classical
  exact if IsMOODAdmissible uOld uCand d2u C δ i then uCand i else uFallback i

/-- Definitional formula for `moodStep`. -/
theorem moodStep_def (uOld uCand uFallback d2u : ι → ℝ) (C : Finset ι) (δ : ℝ) (i : ι) :
    moodStep uOld uCand uFallback d2u C δ i =
      let _ := Classical.propDecidable (IsMOODAdmissible uOld uCand d2u C δ i)
      if IsMOODAdmissible uOld uCand d2u C δ i then uCand i else uFallback i := rfl

/-- Nonnegativity of `moodStep` when fallback is nonnegative and admissible states obey DMP. -/
theorem moodStep_nonneg {uOld uCand uFallback d2u : ι → ℝ} {C : Finset ι} {δ : ℝ} {i : ι}
    (h0 : 0 ≤ uOld i) (hC : ∀ j ∈ C, 0 ≤ uOld j) (hfb : 0 ≤ uFallback i)
    (hadm : IsMOODAdmissible uOld uCand d2u C δ i → SatisfiesStrictDMP uOld uCand C i) :
    0 ≤ moodStep uOld uCand uFallback d2u C δ i := by
  rw [moodStep_def]; split_ifs with h
  · exact strictDMP_nonneg h0 hC (hadm h)
  · exact hfb

/-- Negating curvatures swaps `curvMin` and `-curvMax`. -/
theorem curvMin_neg (d2u : ι → ℝ) (C : Finset ι) (i : ι) :
    curvMin (fun k ↦ -d2u k) C i = -curvMax d2u C i :=
  inf'_neg (insert i C) (Finset.insert_nonempty i C) d2u

/-- Negating curvatures swaps `curvMax` and `-curvMin`. -/
theorem curvMax_neg (d2u : ι → ℝ) (C : Finset ι) (i : ι) :
    curvMax (fun k ↦ -d2u k) C i = -curvMin d2u C i :=
  sup'_neg (insert i C) (Finset.insert_nonempty i C) d2u

/-- `absCurvMin` is invariant under `d2u ↦ -d2u`. -/
@[simp] theorem absCurvMin_neg (d2u : ι → ℝ) (C : Finset ι) (i : ι) :
    absCurvMin (fun k ↦ -d2u k) C i = absCurvMin d2u C i := by simp only [absCurvMin, abs_neg]

/-- `absCurvMax` is invariant under `d2u ↦ -d2u`. -/
@[simp] theorem absCurvMax_neg (d2u : ι → ℝ) (C : Finset ι) (i : ι) :
    absCurvMax (fun k ↦ -d2u k) C i = absCurvMax d2u C i := by simp only [absCurvMax, abs_neg]

/-- Strict `u2` detection is invariant under `d2u ↦ -d2u`. -/
theorem strictU2_neg_invariant (d2u : ι → ℝ) (C : Finset ι) (i : ι) :
    SatisfiesStrictU2 (fun k ↦ -d2u k) C i ↔ SatisfiesStrictU2 d2u C i := by
  simp only [SatisfiesStrictU2, curvMin_neg, curvMax_neg, absCurvMin_neg, absCurvMax_neg]
  have h : -curvMax d2u C i * -curvMin d2u C i = curvMin d2u C i * curvMax d2u C i := by ring
  rw [h]

/-- Relaxed `u2` detection is invariant under `d2u ↦ -d2u`. -/
theorem relaxedU2_neg_invariant (d2u : ι → ℝ) (C : Finset ι) (δ : ℝ) (i : ι) :
    SatisfiesRelaxedU2 (fun k ↦ -d2u k) C δ i ↔ SatisfiesRelaxedU2 d2u C δ i := by
  simp only [SatisfiesRelaxedU2, curvMin_neg, curvMax_neg, absCurvMin_neg, absCurvMax_neg]
  have h : -curvMax d2u C i * -curvMin d2u C i = curvMin d2u C i * curvMax d2u C i := by ring
  rw [h]

/-- Flat-region DMP relaxation is invariant under sign reflection `uOld ↦ -uOld`. -/
theorem flatDMP_neg_invariant (uOld : ι → ℝ) (C : Finset ι) (δ : ℝ) (i : ι) :
    SatisfiesFlatDMP (fun k ↦ -uOld k) C δ i ↔ SatisfiesFlatDMP uOld C δ i := by
  simp only [SatisfiesFlatDMP, sup'_neg, inf'_neg]
  have h : -(insert i C).inf' (Finset.insert_nonempty i C) uOld -
      -(insert i C).sup' (Finset.insert_nonempty i C) uOld =
      (insert i C).sup' (Finset.insert_nonempty i C) uOld -
      (insert i C).inf' (Finset.insert_nonempty i C) uOld := by ring
  rw [h]

end MOOD

/-! ### 3. Two-Dimensional Meshless MUSCL Reconstruction -/

section MUSCL2D

variable {ι : Type*}

/-- 2D quadratic MUSCL reconstruction `\Bar{u}_{ij}` from node `i` (`eq:2DMUSCLmidpointRec1`). -/
noncomputable def muscl2DReconLeft (x y : ι → ℝ) (α β γ η ν : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i j : ι) : ℝ :=
  u i + ((x j - x i) / 2) * (∑ k ∈ C i, α i k * (u k - u i)) +
    ((y j - y i) / 2) * (∑ k ∈ C i, β i k * (u k - u i)) +
    ((x j - x i) ^ 2 / 8) * (∑ k ∈ C i, η i k * (u k - u i)) +
    ((y j - y i) ^ 2 / 8) * (∑ k ∈ C i, ν i k * (u k - u i)) +
    ((x j - x i) * (y j - y i) / 4) * (∑ k ∈ C i, γ i k * (u k - u i))

/-- Definitional formula for `muscl2DReconLeft`. -/
theorem muscl2DReconLeft_def (x y : ι → ℝ) (α β γ η ν : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i j : ι) :
    muscl2DReconLeft x y α β γ η ν u C i j =
      u i + ((x j - x i) / 2) * (∑ k ∈ C i, α i k * (u k - u i)) +
        ((y j - y i) / 2) * (∑ k ∈ C i, β i k * (u k - u i)) +
        ((x j - x i) ^ 2 / 8) * (∑ k ∈ C i, η i k * (u k - u i)) +
        ((y j - y i) ^ 2 / 8) * (∑ k ∈ C i, ν i k * (u k - u i)) +
        ((x j - x i) * (y j - y i) / 4) * (∑ k ∈ C i, γ i k * (u k - u i)) := rfl

/-- 2D quadratic MUSCL reconstruction `\Bar{u}_{ji}` from node `j`
(repaired `eq:2DMUSCLmidpointRec2`). -/
noncomputable def muscl2DReconRight (x y : ι → ℝ) (α β γ η ν : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i j : ι) : ℝ :=
  u j - ((x j - x i) / 2) * (∑ k ∈ C j, α j k * (u k - u j)) -
    ((y j - y i) / 2) * (∑ k ∈ C j, β j k * (u k - u j)) +
    ((x j - x i) ^ 2 / 8) * (∑ k ∈ C j, η j k * (u k - u j)) +
    ((y j - y i) ^ 2 / 8) * (∑ k ∈ C j, ν j k * (u k - u j)) +
    ((x j - x i) * (y j - y i) / 4) * (∑ k ∈ C j, γ j k * (u k - u j))

/-- Definitional formula for `muscl2DReconRight`. -/
theorem muscl2DReconRight_def (x y : ι → ℝ) (α β γ η ν : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i j : ι) :
    muscl2DReconRight x y α β γ η ν u C i j =
      u j - ((x j - x i) / 2) * (∑ k ∈ C j, α j k * (u k - u j)) -
        ((y j - y i) / 2) * (∑ k ∈ C j, β j k * (u k - u j)) +
        ((x j - x i) ^ 2 / 8) * (∑ k ∈ C j, η j k * (u k - u j)) +
        ((y j - y i) ^ 2 / 8) * (∑ k ∈ C j, ν j k * (u k - u j)) +
        ((x j - x i) * (y j - y i) / 4) * (∑ k ∈ C j, γ j k * (u k - u j)) := rfl

/-- 2D upwind midpoint state `u_{ij}` (`main.tex:327-330`). -/
noncomputable def muscl2DMidpoint (ax ay : ℝ) (x y : ι → ℝ) (α β γ η ν : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i j : ι) : ℝ :=
  if 0 < ax * (x j - x i) + ay * (y j - y i) then muscl2DReconLeft x y α β γ η ν u C i j
  else muscl2DReconRight x y α β γ η ν u C i j

/-- Definitional formula for `muscl2DMidpoint`. -/
theorem muscl2DMidpoint_def (ax ay : ℝ) (x y : ι → ℝ) (α β γ η ν : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i j : ι) :
    muscl2DMidpoint ax ay x y α β γ η ν u C i j =
      if 0 < ax * (x j - x i) + ay * (y j - y i) then muscl2DReconLeft x y α β γ η ν u C i j
      else muscl2DReconRight x y α β γ η ν u C i j := rfl

/-- Semi-discrete 2D meshless MUSCL advection operator (`main.tex:325`). -/
noncomputable def muscl2DRhs (ax ay : ℝ) (x y : ι → ℝ) (α β γ η ν : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i : ι) : ℝ :=
  -2 * ax * ∑ j ∈ C i, α i j * (muscl2DMidpoint ax ay x y α β γ η ν u C i j - u i) -
  2 * ay * ∑ j ∈ C i, β i j * (muscl2DMidpoint ax ay x y α β γ η ν u C i j - u i)

/-- Definitional formula for `muscl2DRhs`. -/
theorem muscl2DRhs_def (ax ay : ℝ) (x y : ι → ℝ) (α β γ η ν : ι → ι → ℝ) (u : ι → ℝ)
    (C : ι → Finset ι) (i : ι) :
    muscl2DRhs ax ay x y α β γ η ν u C i =
      -2 * ax * ∑ j ∈ C i, α i j * (muscl2DMidpoint ax ay x y α β γ η ν u C i j - u i) -
      2 * ay * ∑ j ∈ C i, β i j * (muscl2DMidpoint ax ay x y α β γ η ν u C i j - u i) := rfl

/-- Quadratic polynomial consistency conditions for 2D third-order MLS weights. -/
def IsQuadraticExact2D (x y : ι → ℝ) (α β γ η ν : ι → ι → ℝ) (C : ι → Finset ι) : Prop :=
  ∀ i : ι,
    (∑ k ∈ C i, α i k * (x k - x i) = 1) ∧ (∑ k ∈ C i, α i k * (y k - y i) = 0) ∧
    (∑ k ∈ C i, α i k * (x k - x i) ^ 2 = 0) ∧
    (∑ k ∈ C i, α i k * (x k - x i) * (y k - y i) = 0) ∧
    (∑ k ∈ C i, α i k * (y k - y i) ^ 2 = 0) ∧
    (∑ k ∈ C i, β i k * (x k - x i) = 0) ∧ (∑ k ∈ C i, β i k * (y k - y i) = 1) ∧
    (∑ k ∈ C i, β i k * (x k - x i) ^ 2 = 0) ∧
    (∑ k ∈ C i, β i k * (x k - x i) * (y k - y i) = 0) ∧
    (∑ k ∈ C i, β i k * (y k - y i) ^ 2 = 0) ∧
    (∑ k ∈ C i, γ i k * (x k - x i) = 0) ∧ (∑ k ∈ C i, γ i k * (y k - y i) = 0) ∧
    (∑ k ∈ C i, γ i k * (x k - x i) ^ 2 = 0) ∧
    (∑ k ∈ C i, γ i k * (x k - x i) * (y k - y i) = 1) ∧
    (∑ k ∈ C i, γ i k * (y k - y i) ^ 2 = 0) ∧
    (∑ k ∈ C i, η i k * (x k - x i) = 0) ∧ (∑ k ∈ C i, η i k * (y k - y i) = 0) ∧
    (∑ k ∈ C i, η i k * (x k - x i) ^ 2 = 2) ∧
    (∑ k ∈ C i, η i k * (x k - x i) * (y k - y i) = 0) ∧
    (∑ k ∈ C i, η i k * (y k - y i) ^ 2 = 0) ∧
    (∑ k ∈ C i, ν i k * (x k - x i) = 0) ∧ (∑ k ∈ C i, ν i k * (y k - y i) = 0) ∧
    (∑ k ∈ C i, ν i k * (x k - x i) ^ 2 = 0) ∧
    (∑ k ∈ C i, ν i k * (x k - x i) * (y k - y i) = 0) ∧
    (∑ k ∈ C i, ν i k * (y k - y i) ^ 2 = 2)

private abbrev quad2D (x y : ι → ℝ) (c₀ cx cy cxx cxy cyy : ℝ) (k : ι) : ℝ :=
  c₀ + cx * x k + cy * y k + cxx * x k ^ 2 + cxy * x k * y k + cyy * y k ^ 2

private theorem sum_weight_quad2D {x y : ι → ℝ} {C : Finset ι} {i : ι} (w : ι → ℝ)
    {mx my mxx mxy myy : ℝ}
    (hmx : ∑ k ∈ C, w k * (x k - x i) = mx) (hmy : ∑ k ∈ C, w k * (y k - y i) = my)
    (hmxx : ∑ k ∈ C, w k * (x k - x i) ^ 2 = mxx)
    (hmxy : ∑ k ∈ C, w k * (x k - x i) * (y k - y i) = mxy)
    (hmyy : ∑ k ∈ C, w k * (y k - y i) ^ 2 = myy) (c₀ cx cy cxx cxy cyy : ℝ) :
    ∑ k ∈ C, w k * (quad2D x y c₀ cx cy cxx cxy cyy k - quad2D x y c₀ cx cy cxx cxy cyy i) =
      (cx + 2 * cxx * x i + cxy * y i) * mx + (cy + cxy * x i + 2 * cyy * y i) * my +
      cxx * mxx + cxy * mxy + cyy * myy := by
  have hterm : ∀ k ∈ C,
      w k * (quad2D x y c₀ cx cy cxx cxy cyy k - quad2D x y c₀ cx cy cxx cxy cyy i) =
        ((cx + 2 * cxx * x i + cxy * y i) * (w k * (x k - x i)) +
         (cy + cxy * x i + 2 * cyy * y i) * (w k * (y k - y i))) +
        ((cxx * (w k * (x k - x i) ^ 2) + cxy * (w k * (x k - x i) * (y k - y i))) +
         cyy * (w k * (y k - y i) ^ 2)) := fun k _ ↦ by dsimp [quad2D]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hmx, hmy, hmxx, hmxy, hmyy]; ring

/-- Upwind 2D MUSCL midpoint state reproduces `P((x_i + x_j)/2, (y_i + y_j)/2)` on quadratics. -/
theorem muscl2DMidpoint_quadratic {x y : ι → ℝ} {α β γ η ν : ι → ι → ℝ}
    {C : ι → Finset ι} (hex : IsQuadraticExact2D x y α β γ η ν C)
    (ax ay c₀ cx cy cxx cxy cyy : ℝ) (i j : ι) :
    muscl2DMidpoint ax ay x y α β γ η ν
      (fun k ↦ c₀ + cx * x k + cy * y k + cxx * x k ^ 2 + cxy * x k * y k + cyy * y k ^ 2)
      C i j =
      c₀ + cx * ((x i + x j) / 2) + cy * ((y i + y j) / 2) +
      cxx * ((x i + x j) / 2) ^ 2 + cxy * ((x i + x j) / 2) * ((y i + y j) / 2) +
      cyy * ((y i + y j) / 2) ^ 2 := by
  rw [muscl2DMidpoint_def]; split_ifs
  · obtain ⟨ha1, ha2, ha3, ha4, ha5, hb1, hb2, hb3, hb4, hb5,
      hc1, hc2, hc3, hc4, hc5, he1, he2, he3, he4, he5, hn1, hn2, hn3, hn4, hn5⟩ := hex i
    rw [muscl2DReconLeft_def,
      sum_weight_quad2D (α i) ha1 ha2 ha3 ha4 ha5 c₀ cx cy cxx cxy cyy,
      sum_weight_quad2D (β i) hb1 hb2 hb3 hb4 hb5 c₀ cx cy cxx cxy cyy,
      sum_weight_quad2D (η i) he1 he2 he3 he4 he5 c₀ cx cy cxx cxy cyy,
      sum_weight_quad2D (ν i) hn1 hn2 hn3 hn4 hn5 c₀ cx cy cxx cxy cyy,
      sum_weight_quad2D (γ i) hc1 hc2 hc3 hc4 hc5 c₀ cx cy cxx cxy cyy]; ring
  · obtain ⟨ha1, ha2, ha3, ha4, ha5, hb1, hb2, hb3, hb4, hb5,
      hc1, hc2, hc3, hc4, hc5, he1, he2, he3, he4, he5, hn1, hn2, hn3, hn4, hn5⟩ := hex j
    rw [muscl2DReconRight_def,
      sum_weight_quad2D (α j) ha1 ha2 ha3 ha4 ha5 c₀ cx cy cxx cxy cyy,
      sum_weight_quad2D (β j) hb1 hb2 hb3 hb4 hb5 c₀ cx cy cxx cxy cyy,
      sum_weight_quad2D (η j) he1 he2 he3 he4 he5 c₀ cx cy cxx cxy cyy,
      sum_weight_quad2D (ν j) hn1 hn2 hn3 hn4 hn5 c₀ cx cy cxx cxy cyy,
      sum_weight_quad2D (γ j) hc1 hc2 hc3 hc4 hc5 c₀ cx cy cxx cxy cyy]; ring

/-- **2D MUSCL Quadratic Exactness (`section:MUSCLMOOD2D`)**: `muscl2DRhs` reproduces
`-(a_x ∂_x P(x_i, y_i) + a_y ∂_y P(x_i, y_i))` on every 2D quadratic polynomial. -/
theorem muscl2D_quadratic_exact {x y : ι → ℝ} {α β γ η ν : ι → ι → ℝ}
    {C : ι → Finset ι} (hex : IsQuadraticExact2D x y α β γ η ν C)
    (ax ay c₀ cx cy cxx cxy cyy : ℝ) (i : ι) :
    muscl2DRhs ax ay x y α β γ η ν
      (fun k ↦ c₀ + cx * x k + cy * y k + cxx * x k ^ 2 + cxy * x k * y k + cyy * y k ^ 2)
      C i =
      -(ax * (cx + 2 * cxx * x i + cxy * y i) + ay * (cy + cxy * x i + 2 * cyy * y i)) := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5, hb1, hb2, hb3, hb4, hb5, _⟩ := hex i
  have hsum : ∀ (w : ι → ℝ) (mx my : ℝ),
      ∑ k ∈ C i, w k * (x k - x i) = mx → ∑ k ∈ C i, w k * (y k - y i) = my →
      ∑ k ∈ C i, w k * (x k - x i) ^ 2 = 0 →
      ∑ k ∈ C i, w k * (x k - x i) * (y k - y i) = 0 →
      ∑ k ∈ C i, w k * (y k - y i) ^ 2 = 0 →
      ∑ j ∈ C i, w j *
        (muscl2DMidpoint ax ay x y α β γ η ν
          (fun k ↦ c₀ + cx * x k + cy * y k + cxx * x k ^ 2 + cxy * x k * y k + cyy * y k ^ 2)
          C i j -
          (c₀ + cx * x i + cy * y i + cxx * x i ^ 2 + cxy * x i * y i + cyy * y i ^ 2)) =
        ((cx + 2 * cxx * x i + cxy * y i) / 2) * mx +
        ((cy + cxy * x i + 2 * cyy * y i) / 2) * my := by
    intro w mx my hmx hmy hmxx hmxy hmyy
    have hterm : ∀ j ∈ C i,
        w j * (muscl2DMidpoint ax ay x y α β γ η ν
          (fun k ↦ c₀ + cx * x k + cy * y k + cxx * x k ^ 2 + cxy * x k * y k + cyy * y k ^ 2)
          C i j -
          (c₀ + cx * x i + cy * y i + cxx * x i ^ 2 + cxy * x i * y i + cyy * y i ^ 2)) =
        (((cx + 2 * cxx * x i + cxy * y i) / 2) * (w j * (x j - x i)) +
         ((cy + cxy * x i + 2 * cyy * y i) / 2) * (w j * (y j - y i))) +
        (((cxx / 4) * (w j * (x j - x i) ^ 2) + (cxy / 4) * (w j * (x j - x i) * (y j - y i))) +
         (cyy / 4) * (w j * (y j - y i) ^ 2)) := fun j _ ↦ by
      rw [muscl2DMidpoint_quadratic hex ax ay c₀ cx cy cxx cxy cyy i j]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hmx, hmy, hmxx, hmxy, hmyy]; ring
  rw [muscl2DRhs_def,
    hsum (α i) 1 0 ha1 ha2 ha3 ha4 ha5,
    hsum (β i) 0 1 hb1 hb2 hb3 hb4 hb5]; ring

end MUSCL2D

/-! ### 4. One- and Two-Dimensional Meshless WENO Schemes -/

section WENO

/-- 1D meshless WENO smoothness indicator `u_x² Δx² + u_{xx}² Δx⁴` (`eq:1DWENOCoeff`). -/
def weno1DSmoothness (du1 du2 dx : ℝ) : ℝ := du1 ^ 2 * dx ^ 2 + du2 ^ 2 * dx ^ 4

/-- Definitional formula for `weno1DSmoothness`. -/
theorem weno1DSmoothness_def (du1 du2 dx : ℝ) :
    weno1DSmoothness du1 du2 dx = du1 ^ 2 * dx ^ 2 + du2 ^ 2 * dx ^ 4 := rfl

/-- `weno1DSmoothness` is always nonnegative. -/
theorem weno1DSmoothness_nonneg (du1 du2 dx : ℝ) : 0 ≤ weno1DSmoothness du1 du2 dx :=
  add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _))

/-- Upwind-biased optimal linear WENO weights `(D_L, D_C, D_R)` (`main.tex:349-352`). -/
noncomputable def weno1DOptWeights (a : ℝ) : Fin 3 → ℝ :=
  if 0 ≤ a then ![1 / 2, 1 / 2, 0] else ![0, 1 / 2, 1 / 2]

/-- Definitional formula for `weno1DOptWeights`. -/
theorem weno1DOptWeights_def (a : ℝ) :
    weno1DOptWeights a = if 0 ≤ a then ![1 / 2, 1 / 2, 0] else ![0, 1 / 2, 1 / 2] := rfl

/-- Every optimal weight `weno1DOptWeights a k` is nonnegative. -/
theorem weno1DOptWeights_nonneg (a : ℝ) (k : Fin 3) : 0 ≤ weno1DOptWeights a k := by
  rw [weno1DOptWeights_def]; split_ifs <;> fin_cases k <;> norm_num

/-- Optimal WENO weights sum to `1`. -/
theorem sum_weno1DOptWeights (a : ℝ) : ∑ k : Fin 3, weno1DOptWeights a k = 1 := by
  rw [weno1DOptWeights_def]; split_ifs <;> simp [Fin.sum_univ_three] <;> norm_num

/-- 1D meshless WENO first-derivative reconstruction (`main.tex:343-352`). -/
noncomputable def weno1DDeriv (ε a dx : ℝ) (du1 du2 : Fin 3 → ℝ) : ℝ :=
  NumericalAnalysis.wenoRecon ε (weno1DOptWeights a)
    (fun k ↦ weno1DSmoothness (du1 k) (du2 k) dx) du1

/-- Definitional formula for `weno1DDeriv`. -/
theorem weno1DDeriv_def (ε a dx : ℝ) (du1 du2 : Fin 3 → ℝ) :
    weno1DDeriv ε a dx du1 du2 =
      NumericalAnalysis.wenoRecon ε (weno1DOptWeights a)
        (fun k ↦ weno1DSmoothness (du1 k) (du2 k) dx) du1 := rfl

/-- 2D meshless WENO smoothness indicator (`main.tex:359`). -/
def weno2DSmoothness (ux uxx uy uyy uxy dx dy : ℝ) : ℝ :=
  ux ^ 2 * dx ^ 2 + uxx ^ 2 * dx ^ 4 + uy ^ 2 * dy ^ 2 +
    uyy ^ 2 * dy ^ 4 + uxy ^ 2 * dx ^ 2 * dy ^ 2

/-- Definitional formula for `weno2DSmoothness`. -/
theorem weno2DSmoothness_def (ux uxx uy uyy uxy dx dy : ℝ) :
    weno2DSmoothness ux uxx uy uyy uxy dx dy =
      ux ^ 2 * dx ^ 2 + uxx ^ 2 * dx ^ 4 + uy ^ 2 * dy ^ 2 +
        uyy ^ 2 * dy ^ 4 + uxy ^ 2 * dx ^ 2 * dy ^ 2 := rfl

/-- `weno2DSmoothness` is always nonnegative. -/
theorem weno2DSmoothness_nonneg (ux uxx uy uyy uxy dx dy : ℝ) :
    0 ≤ weno2DSmoothness ux uxx uy uyy uxy dx dy := by
  rw [weno2DSmoothness_def]
  exact add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _)))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _)))
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

/-- 2D meshless WENO directional derivative reconstruction (`main.tex:358-360`). -/
noncomputable def weno2DDeriv (ε a dx dy : ℝ) (ux uxx uy uyy uxy slopes : Fin 3 → ℝ) : ℝ :=
  NumericalAnalysis.wenoRecon ε (weno1DOptWeights a)
    (fun k ↦ weno2DSmoothness (ux k) (uxx k) (uy k) (uyy k) (uxy k) dx dy) slopes

/-- Definitional formula for `weno2DDeriv`. -/
theorem weno2DDeriv_def (ε a dx dy : ℝ) (ux uxx uy uyy uxy slopes : Fin 3 → ℝ) :
    weno2DDeriv ε a dx dy ux uxx uy uyy uxy slopes =
      NumericalAnalysis.wenoRecon ε (weno1DOptWeights a)
        (fun k ↦ weno2DSmoothness (ux k) (uxx k) (uy k) (uyy k) (uxy k) dx dy) slopes := rfl

private theorem sum_wenoRawWeight_opt_pos {ε a : ℝ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hβ : ∀ k, 0 ≤ β k) :
    0 < ∑ k : Fin 3, NumericalAnalysis.wenoRawWeight ε (weno1DOptWeights a k) (β k) := by
  have h1 : 0 < weno1DOptWeights a 1 := by rw [weno1DOptWeights_def]; split_ifs <;> norm_num
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨1, Finset.mem_univ 1, ?_⟩
  · rw [NumericalAnalysis.wenoRawWeight_def]
    exact div_nonneg (weno1DOptWeights_nonneg a k) (sq_nonneg _)
  · exact NumericalAnalysis.wenoRawWeight_pos hε h1 (hβ 1)

private theorem wenoWeights_opt_nonneg {ε a : ℝ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hβ : ∀ k, 0 ≤ β k) (k : Fin 3) :
    0 ≤ NumericalAnalysis.wenoWeights ε (weno1DOptWeights a) β k := by
  rw [NumericalAnalysis.wenoWeights_apply, NumericalAnalysis.wenoRawWeight_def]
  exact div_nonneg (div_nonneg (weno1DOptWeights_nonneg a k) (sq_nonneg _))
    (sum_wenoRawWeight_opt_pos hε hβ).le

private theorem sum_wenoWeights_opt_eq_one {ε a : ℝ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hβ : ∀ k, 0 ≤ β k) :
    ∑ k : Fin 3, NumericalAnalysis.wenoWeights ε (weno1DOptWeights a) β k = 1 := by
  simp only [NumericalAnalysis.wenoWeights_apply, ← Finset.sum_div]
  exact div_self (sum_wenoRawWeight_opt_pos hε hβ).ne'

private theorem wenoRecon_opt_const {ε a c : ℝ} {β : Fin 3 → ℝ}
    (hε : 0 < ε) (hβ : ∀ k, 0 ≤ β k) :
    NumericalAnalysis.wenoRecon ε (weno1DOptWeights a) β (fun _ ↦ c) = c := by
  rw [NumericalAnalysis.wenoRecon_def, ← Finset.sum_mul, sum_wenoWeights_opt_eq_one hε hβ, one_mul]

private theorem wenoRecon_opt_bounds {ε a lo hi : ℝ} {β s : Fin 3 → ℝ}
    (hε : 0 < ε) (hβ : ∀ k, 0 ≤ β k) (hlo : ∀ k, lo ≤ s k) (hhi : ∀ k, s k ≤ hi) :
    lo ≤ NumericalAnalysis.wenoRecon ε (weno1DOptWeights a) β s ∧
    NumericalAnalysis.wenoRecon ε (weno1DOptWeights a) β s ≤ hi := by
  constructor
  · calc lo = ∑ k : Fin 3, NumericalAnalysis.wenoWeights ε (weno1DOptWeights a) β k * lo := by
          rw [← Finset.sum_mul, sum_wenoWeights_opt_eq_one hε hβ, one_mul]
      _ ≤ NumericalAnalysis.wenoRecon ε (weno1DOptWeights a) β s := by
          rw [NumericalAnalysis.wenoRecon_def]
          exact Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hlo k) (wenoWeights_opt_nonneg hε hβ k)
  · calc NumericalAnalysis.wenoRecon ε (weno1DOptWeights a) β s ≤
          ∑ k : Fin 3, NumericalAnalysis.wenoWeights ε (weno1DOptWeights a) β k * hi := by
          rw [NumericalAnalysis.wenoRecon_def]
          exact Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hhi k) (wenoWeights_opt_nonneg hε hβ k)
      _ = hi := by rw [← Finset.sum_mul, sum_wenoWeights_opt_eq_one hε hβ, one_mul]

/-- Constant-slope exactness for `weno1DDeriv` when `0 < ε`. -/
theorem weno1DDeriv_const {ε a dx : ℝ} (hε : 0 < ε) (c : ℝ) (du2 : Fin 3 → ℝ) :
    weno1DDeriv ε a dx (fun _ ↦ c) du2 = c :=
  wenoRecon_opt_const hε fun k ↦ weno1DSmoothness_nonneg _ (du2 k) dx

/-- Convex range bounds for `weno1DDeriv` when `0 < ε`. -/
theorem weno1DDeriv_bounds {ε a dx lo hi : ℝ} {du1 du2 : Fin 3 → ℝ}
    (hε : 0 < ε) (hlo : ∀ k, lo ≤ du1 k) (hhi : ∀ k, du1 k ≤ hi) :
    lo ≤ weno1DDeriv ε a dx du1 du2 ∧ weno1DDeriv ε a dx du1 du2 ≤ hi :=
  wenoRecon_opt_bounds hε (fun k ↦ weno1DSmoothness_nonneg (du1 k) (du2 k) dx) hlo hhi

/-- Constant-slope exactness for `weno2DDeriv` when `0 < ε`. -/
theorem weno2DDeriv_const {ε a dx dy : ℝ} (hε : 0 < ε)
    (ux uxx uy uyy uxy : Fin 3 → ℝ) (c : ℝ) :
    weno2DDeriv ε a dx dy ux uxx uy uyy uxy (fun _ ↦ c) = c :=
  wenoRecon_opt_const hε fun k ↦ weno2DSmoothness_nonneg (ux k) (uxx k) (uy k) (uyy k) (uxy k) dx dy

/-- Convex range bounds for `weno2DDeriv` when `0 < ε`. -/
theorem weno2DDeriv_bounds {ε a dx dy lo hi : ℝ}
    {ux uxx uy uyy uxy slopes : Fin 3 → ℝ}
    (hε : 0 < ε) (hlo : ∀ k, lo ≤ slopes k) (hhi : ∀ k, slopes k ≤ hi) :
    lo ≤ weno2DDeriv ε a dx dy ux uxx uy uyy uxy slopes ∧
    weno2DDeriv ε a dx dy ux uxx uy uyy uxy slopes ≤ hi :=
  wenoRecon_opt_bounds hε
    (fun k ↦ weno2DSmoothness_nonneg (ux k) (uxx k) (uy k) (uyy k) (uxy k) dx dy) hlo hhi

end WENO

end Papers.arxiv_2504_05942
