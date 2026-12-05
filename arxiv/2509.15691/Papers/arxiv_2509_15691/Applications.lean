module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, Filip Chudy, "Fast subdivision
   of Bézier curves", arXiv:2509.15691 (v3), https://arxiv.org/abs/2509.15691. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FastFourier.ArithmeticCircuit
public import Papers.arxiv_2509_15691.Basic
public import Papers.arxiv_2509_15691.EndpointDerivatives
public import Papers.arxiv_2509_15691.PolynomialSurfaces
public import Papers.arxiv_2509_15691.RationalCurves
public import Papers.arxiv_2509_15691.RationalSurfaces
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Applications to Bézier Surfaces and Planar Numerical Benchmarks

Formalization under standard Lean axioms of Sections 5 and 6 of
`BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`), re-exporting
the Section 5 extensions and proving the Section 4.1 / Section 6 empirical scaling factor and
planar test instances:

1. **Endpoint derivatives (Section 5.1)**: re-exported via `public import` from
   `Papers.arxiv_2509_15691.EndpointDerivatives`.
2. **Rational Bézier curves (Section 5.2)**: re-exported via `public import` from
   `Papers.arxiv_2509_15691.RationalCurves`.
3. **Rectangular polynomial and rational Bézier surfaces (Section 5.3)**: re-exported via
   `public import` from `Papers.arxiv_2509_15691.PolynomialSurfaces` and
   `Papers.arxiv_2509_15691.RationalSurfaces`.
4. **Empirical scaling factor and planar benchmarks (Section 4.1, Section 6)**:
   `empiricalScalingFactor`, `empiricalScalingFactor_def`, `empiricalScalingFactor_pos`,
   `empiricalScalingFactor_ne_zero`, `planarDerivativeWitness`,
   `planarRationalSubdivisionWitness`, and `planarSurfaceSubdivisionWitness`.

## Main declarations

- `Papers.arxiv_2509_15691.empiricalScalingFactor`,
  `Papers.arxiv_2509_15691.empiricalScalingFactor_def`,
  `Papers.arxiv_2509_15691.empiricalScalingFactor_pos`,
  `Papers.arxiv_2509_15691.empiricalScalingFactor_ne_zero`
- `Papers.arxiv_2509_15691.planarDerivativeWitness`,
  `Papers.arxiv_2509_15691.planarRationalSubdivisionWitness`,
  `Papers.arxiv_2509_15691.planarSurfaceSubdivisionWitness`

## Source correspondence

From `BC-fast-subdivision-NUMA-rev.tex` (`arXiv:2509.15691v3`):
- Section 4.1, Eq. (4.4), and Section 6, Examples 6.1–6.4:
  `empiricalScalingFactor`, `planarDerivativeWitness`, `planarRationalSubdivisionWitness`, and
  `planarSurfaceSubdivisionWitness`.
-/

public section

namespace Papers.arxiv_2509_15691

/-! ### Empirical Scaling Factor and Planar Non-Vacuity Benchmarks -/

/-- Empirical scaling factor $s(n) := \frac{3}{8} n + \frac{9}{10}$ ($0.375 n + 0.9$) used in the
planar numerical experiments. -/
@[expose]
noncomputable def empiricalScalingFactor (n : ℕ) : ℝ :=
  (3 : ℝ) / 8 * (n : ℝ) + 9 / 10

/-- Definitional unfolding of `empiricalScalingFactor`. -/
theorem empiricalScalingFactor_def (n : ℕ) :
    empiricalScalingFactor n = (3 : ℝ) / 8 * (n : ℝ) + 9 / 10 :=
  rfl

/-- Strict positivity of `empiricalScalingFactor n` for all `n : ℕ`. -/
theorem empiricalScalingFactor_pos (n : ℕ) :
    0 < empiricalScalingFactor n := by
  rw [empiricalScalingFactor_def]
  positivity

/-- Non-vanishing of `empiricalScalingFactor n` for all `n : ℕ`. -/
theorem empiricalScalingFactor_ne_zero (n : ℕ) :
    empiricalScalingFactor n ≠ 0 :=
  (empiricalScalingFactor_pos n).ne'

/-- Non-degenerate planar (`d = 2`) cubic (`n = 3`) Bézier curve witness with control points in
`[1, 2]^2`, verifying non-collinearity and exact endpoint-derivative circuit evaluation at `t = 0`
and `t = 1`. -/
theorem planarDerivativeWitness :
    ∃ W : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ i j, W i j ∈ Set.Icc (1 : ℝ) 2) ∧
      (W 1 0 - W 0 0) * (W 2 1 - W 0 1) ≠ (W 1 1 - W 0 1) * (W 2 0 - W 0 0) ∧
      ∀ b k j,
        (endpointDerivativesCircuit 2 3).eval (fun p ↦ W p.1 p.2) (b, k, j) =
          (iteratedDeriv k.val (bezierCurve 3 W) (if b then 1 else 0)) j := by
  let W : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    WithLp.toLp 2 (match i.val with
      | 0 => ![1, 1]
      | 1 => ![5 / 4, 7 / 4]
      | 2 => ![7 / 4, 5 / 4]
      | _ => ![2, 3 / 2])
  refine ⟨W, ?_, ?_, fun b k j ↦ endpointDerivativesCircuit_eval W b k j⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [W, Set.mem_Icc] <;> norm_num
  · simp only [W]
    norm_num

/-- Non-degenerate planar (`d = 2`) rational cubic (`n = 3`) Bézier curve witness with control
points in `[1, 2]^2`, strictly unequal positive weights, subdivision parameter `c = 2 / 5 ∈ (0, 1)`,
and empirical scaling `empiricalScalingFactor 3`. -/
theorem planarRationalSubdivisionWitness :
    ∃ (w : Fin (3 + 1) → ℝ) (W : Fin (3 + 1) → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      (∀ i, 0 < w i) ∧ w 0 ≠ w 1 ∧
      (∀ i j, W i j ∈ Set.Icc (1 : ℝ) 2) ∧
      c ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k, 0 < rationalLeftWeights 3 c w k) ∧
      (∀ t, rationalBezierCurve 3 (rationalLeftWeights 3 c w)
          (rationalLeftControlPoints 3 c w W) t = rationalBezierCurve 3 w W (c * t)) ∧
      ∀ k q,
        (fastRationalSubdivisionCircuit 2 3).eval
            (Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ empiricalScalingFactor 3))
              (fun p : Fin (3 + 1) × (Unit ⊕ Fin 2) ↦
                match p.2 with | .inl () => w p.1 | .inr j => W p.1 j))
            (k, q) =
          match q with
          | .inl () => rationalLeftWeights 3 c w k
          | .inr j => rationalLeftControlPoints 3 c w W k j := by
  let w : Fin (3 + 1) → ℝ := fun i ↦ match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 1
  let W : Fin (3 + 1) → EuclideanSpace ℝ (Fin 2) := fun i ↦
    WithLp.toLp 2 (match i.val with
      | 0 => ![1, 1]
      | 1 => ![5 / 4, 7 / 4]
      | 2 => ![7 / 4, 5 / 4]
      | _ => ![2, 3 / 2])
  have hw : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hc : (2 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨w, W, 2 / 5, hw, by norm_num [w], ?_, hc,
    rationalLeftWeights_pos 3 ⟨hc.1.le, hc.2.le⟩ hw,
    rationalLeftSubdivisionCurve_eq 3 ⟨hc.1.le, hc.2.le⟩ hw W,
    fun k q ↦ ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [W, Set.mem_Icc] <;> norm_num
  · refine (NumericalAnalysis.ArithmeticCircuit.eval_congr_env _ (fun x ↦ ?_) _).trans
      ((fastRationalSubdivisionCircuit_eval (2 / 5)
        (empiricalScalingFactor_ne_zero 3) w W k q).trans ?_)
    · rcases x with _ | ⟨a, ⟨⟩ | b⟩ <;> rfl
    · rcases q with ⟨⟩ | b <;> rfl

/-- Non-degenerate planar (`d = 2`) biquadratic (`n = 2`, `m = 2`) polynomial and rational Bézier
patch witness with control points in `[1, 2]^2`, unequal positive weights, subdivision parameter
`c = 3 / 10 ∈ (0, 1)`, and empirical scaling `empiricalScalingFactor 2`. -/
theorem planarSurfaceSubdivisionWitness :
    ∃ (w : Fin (2 + 1) → Fin (2 + 1) → ℝ)
      (W : Fin (2 + 1) → Fin (2 + 1) → EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      (∀ i j, 0 < w i j) ∧ w 0 0 ≠ w 1 1 ∧
      (∀ i j r, W i j r ∈ Set.Icc (1 : ℝ) 2) ∧
      c ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ t u, bezierSurface 2 2 (leftSubdivisionSurfaceControlPoints 2 2 c W) t u =
        bezierSurface 2 2 W (c * t) u) ∧
      (∀ i j r,
        (fastSurfaceSubdivisionCircuit 2 2 2).eval
            (Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ empiricalScalingFactor 2))
              (fun p : Fin 3 × Fin 3 × Fin 2 ↦ W p.1 p.2.1 p.2.2))
            (i, j, r) =
          (leftSubdivisionSurfaceControlPoints 2 2 c W i j) r) ∧
      (∀ t u, rationalBezierSurface 2 2 (rationalSurfaceLeftWeights 2 2 c w)
          (rationalSurfaceLeftControlPoints 2 2 c w W) t u =
        rationalBezierSurface 2 2 w W (c * t) u) ∧
      ∀ i j q,
        (fastRationalSurfaceSubdivisionCircuit 2 2 2).eval
            (Sum.elim (Sum.elim (fun _ ↦ c) (fun _ ↦ empiricalScalingFactor 2))
              (fun p : Fin (2 + 1) × Fin (2 + 1) × (Unit ⊕ Fin 2) ↦
                match p.2.2 with | .inl () => w p.1 p.2.1 | .inr r => W p.1 p.2.1 r))
            (i, j, q) =
          match q with
          | .inl () => rationalSurfaceLeftWeights 2 2 c w i j
          | .inr r => rationalSurfaceLeftControlPoints 2 2 c w W i j r := by
  let w : Fin (2 + 1) → Fin (2 + 1) → ℝ := fun i j ↦ (i.val + 1 : ℝ) + (j.val : ℝ) / 2
  let W : Fin (2 + 1) → Fin (2 + 1) → EuclideanSpace ℝ (Fin 2) := fun i j ↦
    WithLp.toLp 2 ![1 + (i.val : ℝ) / 2, 1 + (j.val : ℝ) / 2]
  have hw : ∀ i j, 0 < w i j := fun i j ↦ by positivity
  have hc : (3 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  refine ⟨w, W, 3 / 10, hw, by norm_num [w], ?_, hc,
    leftSubdivisionSurface_eq 2 2 (3 / 10) W,
    fastSurfaceSubdivisionCircuit_eval (3 / 10) (empiricalScalingFactor_ne_zero 2) W,
    rationalLeftSubdivisionSurface_eq 2 2 ⟨hc.1.le, hc.2.le⟩ hw W,
    fun i j q ↦ ?_⟩
  · intro i j r
    fin_cases i <;> fin_cases j <;> fin_cases r <;> simp only [W, Set.mem_Icc] <;> norm_num
  · refine (NumericalAnalysis.ArithmeticCircuit.eval_congr_env _ (fun x ↦ ?_) _).trans
      ((fastRationalSurfaceSubdivisionCircuit_eval (3 / 10)
        (empiricalScalingFactor_ne_zero 2) w W i j q).trans ?_)
    · rcases x with _ | ⟨a, b, ⟨⟩ | c'⟩ <;> rfl
    · rcases q with ⟨⟩ | c' <;> rfl

end Papers.arxiv_2509_15691
