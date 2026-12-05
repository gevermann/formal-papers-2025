module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul A. Sanders, Robbin Bastiaansen, "Early
   warning of critical transitions: distinguishing tipping points from Turing destabilizations",
   arXiv:2510.01959, https://arxiv.org/abs/2510.01959. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.PDE.TuringInstability
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Extended Klausmeier Homogeneous Equilibria, Saddle-Node Threshold, and Stability

Formalizes under standard Lean axioms the deterministic reaction kinetics, spatially homogeneous
steady states, saddle-node bifurcation threshold, Jacobian linearization, and homogeneous nonlinear
stability theory of the non-dimensionalized modified extended Klausmeier dryland ecosystem model
studied by Sanders and Bastiaansen (`arXiv:2510.01959`).

## Main declarations

* **Reaction kinetics & PDE bridges**:
  `Papers.arxiv_2510_01959.klausmeierWaterReaction`,
  `Papers.arxiv_2510_01959.klausmeierVegReaction`,
  `Papers.arxiv_2510_01959.klausmeierVectorField`,
  `Papers.arxiv_2510_01959.contDiff_klausmeierVectorField`,
  `Papers.arxiv_2510_01959.isTwoSpeciesRDSol_klausmeier_const_space_iff`,
  `Papers.arxiv_2510_01959.isTwoSpeciesRDSol_klausmeier_const_iff`.
* **Saddle-node threshold, discriminant & homogeneous steady states**:
  `Papers.arxiv_2510_01959.klausmeierSaddleNodeP`,
  `Papers.arxiv_2510_01959.klausmeierDisc`,
  `Papers.arxiv_2510_01959.klausmeierBareState`,
  `Papers.arxiv_2510_01959.klausmeierVegState1`,
  `Papers.arxiv_2510_01959.klausmeierVegState2`,
  `Papers.arxiv_2510_01959.klausmeierMainTextV`,
  `Papers.arxiv_2510_01959.klausmeierMainTextState`,
  `Papers.arxiv_2510_01959.klausmeierMainTextState_eq_vegState2`,
  `Papers.arxiv_2510_01959.klausmeierVectorField_eq_zero_iff_of_lt`,
  `Papers.arxiv_2510_01959.klausmeierVectorField_eq_zero_iff_of_le`,
  `Papers.arxiv_2510_01959.klausmeierVectorField_eq_zero_iff`.
* **Jacobian, bare-state stability, determinant repair & saddle instability**:
  `Papers.arxiv_2510_01959.klausmeierJacobian`,
  `Papers.arxiv_2510_01959.hasFDerivAt_klausmeierVectorField`,
  `Papers.arxiv_2510_01959.isLocallyAsymptoticallyStable_klausmeierBareState`,
  `Papers.arxiv_2510_01959.det_klausmeierJacobian_vegState1`,
  `Papers.arxiv_2510_01959.det_klausmeierJacobian_vegState2`,
  `Papers.arxiv_2510_01959.det_klausmeierJacobian_vegState1_neg`,
  `Papers.arxiv_2510_01959.det_klausmeierJacobian_vegState2_pos`,
  `Papers.arxiv_2510_01959.not_isLyapunovStable_klausmeierVegState1`,
  `Papers.arxiv_2510_01959.erratum_klausmeier_det_and_sign_counterexample`.
* **Trace formula & sharp homogeneous stability**:
  `Papers.arxiv_2510_01959.trace_klausmeierJacobian_vegState2`,
  `Papers.arxiv_2510_01959.trace_klausmeierJacobian_vegState2_neg`,
  `Papers.arxiv_2510_01959.isLocallyAsymptoticallyStable_klausmeierVegState2`,
  `Papers.arxiv_2510_01959.forall_trace_klausmeierJacobian_vegState2_neg_iff`.

## Source correspondence

* `main.tex`, Section 3.1 (`\label{sec:method_model}`, lines
  271–289): extended Klausmeier reaction-diffusion equation `\label{eq:Extended_klausmeier_2}`,
  main-text vegetated state `(u_*, v_*)` (Eq. 3.2), and saddle-node threshold
  `p_SN = 2 m (h + \sqrt{1 + h^2})`.
* `main.tex`, Appendix A (`\label{app:analysis_klausmeier}`, lines
  448–478): steady states `(u_0, v_0) = (p, 0)` and `(u_{1,2}, v_{1,2})` (Eq. A.1), homogeneous
  Jacobian `A_i(0)` (Eq. A.2), bare-soil eigenvalues `-1` and `-m`, determinant formula (Eq. A.3),
  trace formula (Eq. A.4), and homogeneous stability criterion `0 < m \le 2 + 2 h^2` for
  `p > p_SN`.

## Formalization Notes

* In `arXiv:2510.01959`, Appendix A, lines 468–470 (Eq. A.3 and following sentence), the closed
  form for `\det(A_{1,2})(0)` prints denominator `2m + hp` rather than `2m + 2hp`, and the prose
  states that for `p > p_SN`, `\det(A_1)` is positive and `\det(A_2)` is negative. Evaluating the
  Jacobian determinant directly from Eq. A.1 and Eq. A.2 yields
  `\det(A_1(0)) = (D - p \sqrt{D}) / (2m + 2hp) < 0` (confirming saddle instability of `(u_1, v_1)`)
  and `\det(A_2(0)) = (D + p \sqrt{D}) / (2m + 2hp) > 0` (matching the stability requirement
  `\det(A_2(0)) > 0` stated on line 466). Both the repaired formulas and the baseline-parameter
  witness (`p = 6, m = 1 / 2, h = 1 / 10`) are formalized below in
  `det_klausmeierJacobian_vegState1`, `det_klausmeierJacobian_vegState2`, and
  `erratum_klausmeier_det_and_sign_counterexample`.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set
open scoped ContDiff Topology

namespace Papers.arxiv_2510_01959

/-! ### 1. Deterministic Extended Klausmeier Reaction-Diffusion Model -/

/-- Water reaction kinetics `p - u - u * v ^ 2` of the extended Klausmeier dryland model at state
`pt = (u, v)` and rainfall parameter `p`. -/
def klausmeierWaterReaction (p : ℝ) (pt : ℝ × ℝ) : ℝ := p - pt.1 - pt.1 * pt.2 ^ 2
theorem klausmeierWaterReaction_def (p : ℝ) (pt : ℝ × ℝ) :
    klausmeierWaterReaction p pt = p - pt.1 - pt.1 * pt.2 ^ 2 := rfl
@[simp, grind =] theorem klausmeierWaterReaction_apply (p : ℝ) (pt : ℝ × ℝ) :
    klausmeierWaterReaction p pt = p - pt.1 - pt.1 * pt.2 ^ 2 := rfl

/-- Vegetation reaction kinetics `u * v ^ 2 * (1 - h * v) - m * v` of the extended Klausmeier
dryland model at state `pt = (u, v)`, mortality `m`, and carrying-capacity parameter `h`. -/
def klausmeierVegReaction (m h : ℝ) (pt : ℝ × ℝ) : ℝ :=
  pt.1 * pt.2 ^ 2 * (1 - h * pt.2) - m * pt.2
theorem klausmeierVegReaction_def (m h : ℝ) (pt : ℝ × ℝ) :
    klausmeierVegReaction m h pt = pt.1 * pt.2 ^ 2 * (1 - h * pt.2) - m * pt.2 := rfl
@[simp, grind =] theorem klausmeierVegReaction_apply (m h : ℝ) (pt : ℝ × ℝ) :
    klausmeierVegReaction m h pt = pt.1 * pt.2 ^ 2 * (1 - h * pt.2) - m * pt.2 := rfl

/-- Planar autonomous reaction vector field `(p - u - u * v ^ 2, u * v ^ 2 * (1 - h * v) - m * v)`
governing spatially homogeneous dynamics of the extended Klausmeier model. -/
def klausmeierVectorField (p m h : ℝ) (pt : ℝ × ℝ) : ℝ × ℝ :=
  (klausmeierWaterReaction p pt, klausmeierVegReaction m h pt)
theorem klausmeierVectorField_def (p m h : ℝ) (pt : ℝ × ℝ) :
    klausmeierVectorField p m h pt =
      (klausmeierWaterReaction p pt, klausmeierVegReaction m h pt) := rfl
@[simp, grind =] theorem klausmeierVectorField_apply (p m h : ℝ) (pt : ℝ × ℝ) :
    klausmeierVectorField p m h pt =
      (klausmeierWaterReaction p pt, klausmeierVegReaction m h pt) := rfl

/-- Smoothness (`C^∞`) of the water reaction kinetics `klausmeierWaterReaction p`. -/
theorem contDiff_klausmeierWaterReaction (p : ℝ) : ContDiff ℝ ⊤ (klausmeierWaterReaction p) := by
  rw [show klausmeierWaterReaction p = fun pt : ℝ × ℝ ↦ p - pt.1 - pt.1 * pt.2 ^ 2 from rfl]
  fun_prop

/-- Smoothness (`C^∞`) of the vegetation reaction kinetics `klausmeierVegReaction m h`. -/
theorem contDiff_klausmeierVegReaction (m h : ℝ) : ContDiff ℝ ⊤ (klausmeierVegReaction m h) := by
  rw [show klausmeierVegReaction m h =
      fun pt : ℝ × ℝ ↦ pt.1 * pt.2 ^ 2 * (1 - h * pt.2) - m * pt.2 from rfl]
  fun_prop

/-- Smoothness (`C^∞`) of the planar reaction vector field `klausmeierVectorField p m h`. -/
theorem contDiff_klausmeierVectorField (p m h : ℝ) :
    ContDiff ℝ ⊤ (klausmeierVectorField p m h) :=
  (contDiff_klausmeierWaterReaction p).prodMk (contDiff_klausmeierVegReaction m h)

/-- Spatially homogeneous profiles `(t, x) ↦ (u t, v t)` on `EuclideanSpace ℝ (Fin 1)` solve the
deterministic extended Klausmeier reaction-diffusion PDE on `I` iff `(u, v)` solves the planar
Klausmeier reaction ODE on `I`. -/
theorem isTwoSpeciesRDSol_klausmeier_const_space_iff {p m h δ : ℝ} {I : Set ℝ} {u v : ℝ → ℝ} :
    TauCeti.PDE.IsTwoSpeciesRDSol (klausmeierWaterReaction p) (klausmeierVegReaction m h) δ I
      (fun t (_ : EuclideanSpace ℝ (Fin 1)) ↦ u t)
      (fun t (_ : EuclideanSpace ℝ (Fin 1)) ↦ v t) ↔
      ∀ t ∈ I, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ v t ∧
        deriv u t = klausmeierWaterReaction p (u t, v t) ∧
        deriv v t = klausmeierVegReaction m h (u t, v t) :=
  TauCeti.PDE.isTwoSpeciesRDSol_const_space_iff

/-- Constant profiles `(t, x) ↦ pt` on `EuclideanSpace ℝ (Fin 1)` over a nonempty time interval `I`
solve the deterministic extended Klausmeier reaction-diffusion PDE iff `pt` is a zero of
`klausmeierVectorField p m h`. -/
theorem isTwoSpeciesRDSol_klausmeier_const_iff {p m h δ : ℝ} {I : Set ℝ} (hI : I.Nonempty)
    (pt : ℝ × ℝ) :
    TauCeti.PDE.IsTwoSpeciesRDSol (klausmeierWaterReaction p) (klausmeierVegReaction m h) δ I
      (fun _ (_ : EuclideanSpace ℝ (Fin 1)) ↦ pt.1)
      (fun _ (_ : EuclideanSpace ℝ (Fin 1)) ↦ pt.2) ↔
      klausmeierVectorField p m h pt = 0 := by
  rw [TauCeti.PDE.isTwoSpeciesRDSol_const_iff hI, Prod.ext_iff]; simp

/-! ### 2. Homogeneous Equilibria, Discriminant, and Saddle-Node Threshold -/

/-- Saddle-node rainfall threshold `p_SN = 2 * m * (h + √(1 + h ^ 2))` of the extended Klausmeier
model. -/
noncomputable def klausmeierSaddleNodeP (m h : ℝ) : ℝ := 2 * m * (h + Real.sqrt (1 + h ^ 2))
@[grind =] theorem klausmeierSaddleNodeP_def (m h : ℝ) :
    klausmeierSaddleNodeP m h = 2 * m * (h + Real.sqrt (1 + h ^ 2)) := rfl

/-- Equilibrium quadratic discriminant `D = p ^ 2 - 4 * h * m * p - 4 * m ^ 2` of the extended
Klausmeier model. -/
def klausmeierDisc (p m h : ℝ) : ℝ := p ^ 2 - 4 * h * m * p - 4 * m ^ 2
@[grind =] theorem klausmeierDisc_def (p m h : ℝ) :
    klausmeierDisc p m h = p ^ 2 - 4 * h * m * p - 4 * m ^ 2 := rfl

private lemma sqrt_one_add_sq_gt_abs (h : ℝ) : |h| < Real.sqrt (1 + h ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg h) (by linarith)
private lemma sub_lt_sqrt_one_add_sq (h : ℝ) : 0 < Real.sqrt (1 + h ^ 2) - h := by
  linarith [le_abs_self h, sqrt_one_add_sq_gt_abs h]
private lemma add_sqrt_one_add_sq_pos (h : ℝ) : 0 < h + Real.sqrt (1 + h ^ 2) := by
  linarith [neg_le_abs h, sqrt_one_add_sq_gt_abs h]

/-- For `0 < m` and every `h : ℝ`, the saddle-node rainfall threshold `klausmeierSaddleNodeP m h`
is strictly positive. -/
theorem klausmeierSaddleNodeP_pos {m h : ℝ} (hm : 0 < m) : 0 < klausmeierSaddleNodeP m h := by
  rw [klausmeierSaddleNodeP_def]; exact mul_pos (by positivity) (add_sqrt_one_add_sq_pos h)

private lemma klausmeierDisc_factor (p m h : ℝ) :
    klausmeierDisc p m h =
      (p - klausmeierSaddleNodeP m h) * (p + 2 * m * (Real.sqrt (1 + h ^ 2) - h)) := by
  have hsq : Real.sqrt (1 + h ^ 2) ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
  rw [klausmeierDisc_def, klausmeierSaddleNodeP_def]; linear_combination 4 * m ^ 2 * hsq
private lemma conjugate_factor_pos {p m : ℝ} (hm : 0 < m) (hp : 0 ≤ p) (h : ℝ) :
    0 < p + 2 * m * (Real.sqrt (1 + h ^ 2) - h) := by
  have hs := sub_lt_sqrt_one_add_sq h; nlinarith
private lemma mul_neg_iff_pos_right {a b : ℝ} (hb : 0 < b) : a * b < 0 ↔ a < 0 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos h hb⟩

/-- For `0 < m` and `0 ≤ p`, the discriminant `klausmeierDisc p m h` is strictly positive iff
`klausmeierSaddleNodeP m h < p`. -/
theorem klausmeierDisc_pos_iff {p m h : ℝ} (hm : 0 < m) (hp : 0 ≤ p) :
    0 < klausmeierDisc p m h ↔ klausmeierSaddleNodeP m h < p := by
  rw [klausmeierDisc_factor, mul_pos_iff_of_pos_right (conjugate_factor_pos hm hp h), sub_pos]

/-- For `0 < m` and `0 ≤ p`, the discriminant `klausmeierDisc p m h` vanishes iff
`p = klausmeierSaddleNodeP m h`. -/
theorem klausmeierDisc_eq_zero_iff {p m h : ℝ} (hm : 0 < m) (hp : 0 ≤ p) :
    klausmeierDisc p m h = 0 ↔ p = klausmeierSaddleNodeP m h := by
  rw [klausmeierDisc_factor, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (conjugate_factor_pos hm hp h).ne'

/-- For `0 < m` and `0 ≤ p`, the discriminant `klausmeierDisc p m h` is strictly negative iff
`p < klausmeierSaddleNodeP m h`. -/
theorem klausmeierDisc_neg_iff {p m h : ℝ} (hm : 0 < m) (hp : 0 ≤ p) :
    klausmeierDisc p m h < 0 ↔ p < klausmeierSaddleNodeP m h := by
  rw [klausmeierDisc_factor, mul_neg_iff_pos_right (conjugate_factor_pos hm hp h), sub_neg]

/-- For `0 < m` and `0 ≤ p`, the discriminant `klausmeierDisc p m h` is nonnegative iff
`klausmeierSaddleNodeP m h ≤ p`. -/
theorem klausmeierDisc_nonneg_iff {p m h : ℝ} (hm : 0 < m) (hp : 0 ≤ p) :
    0 ≤ klausmeierDisc p m h ↔ klausmeierSaddleNodeP m h ≤ p := by
  rw [← not_lt, klausmeierDisc_neg_iff hm hp, not_lt]

/-- Whenever `0 < m` and `klausmeierSaddleNodeP m h < p`, the discriminant `klausmeierDisc p m h`
is strictly positive (without assuming `0 ≤ p` separately). -/
theorem klausmeierDisc_pos_of_lt {p m h : ℝ} (hm : 0 < m)
    (hp : klausmeierSaddleNodeP m h < p) : 0 < klausmeierDisc p m h :=
  (klausmeierDisc_pos_iff hm ((klausmeierSaddleNodeP_pos hm).le.trans hp.le)).mpr hp

/-- Whenever `0 < m` and `klausmeierSaddleNodeP m h ≤ p`, the discriminant `klausmeierDisc p m h`
is nonnegative (without assuming `0 ≤ p` separately). -/
theorem klausmeierDisc_nonneg_of_le {p m h : ℝ} (hm : 0 < m)
    (hp : klausmeierSaddleNodeP m h ≤ p) : 0 ≤ klausmeierDisc p m h :=
  (klausmeierDisc_nonneg_iff hm ((klausmeierSaddleNodeP_pos hm).le.trans hp)).mpr hp

/-- At `p = klausmeierSaddleNodeP m h`, the discriminant `klausmeierDisc` vanishes identically. -/
@[simp, grind =] theorem klausmeierDisc_at_saddleNode (m h : ℝ) :
    klausmeierDisc (klausmeierSaddleNodeP m h) m h = 0 := by
  rw [klausmeierDisc_factor, sub_self, zero_mul]

private lemma sqrt_klausmeierDisc_lt_p {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) : Real.sqrt (klausmeierDisc p m h) < p := by
  have hp_pos : 0 < p := (klausmeierSaddleNodeP_pos hm).trans_le hp
  refine (Real.sqrt_lt' hp_pos).mpr ?_
  rw [klausmeierDisc_def]; have : 0 ≤ 4 * h * m * p := by positivity
  nlinarith [sq_pos_of_pos hm]

/-- Bare-soil (no-vegetation) homogeneous steady state `(u_0, v_0) = (p, 0)`. -/
def klausmeierBareState (p : ℝ) : ℝ × ℝ := (p, 0)
theorem klausmeierBareState_def (p : ℝ) : klausmeierBareState p = (p, 0) := rfl
@[simp, grind =] theorem klausmeierBareState_fst (p : ℝ) : (klausmeierBareState p).1 = p := rfl
@[simp, grind =] theorem klausmeierBareState_snd (p : ℝ) : (klausmeierBareState p).2 = 0 := rfl

/-- The bare-soil state `(p, 0)` is an equilibrium of `klausmeierVectorField p m h` for all
parameters `p, m, h`. -/
@[grind =] theorem klausmeierVectorField_bareState (p m h : ℝ) :
    klausmeierVectorField p m h (klausmeierBareState p) = 0 := by ext <;> simp

/-- Lower-biomass vegetated homogeneous steady state `(u_1, v_1)` with
`u_1 = (2 h m + p + 2 h^2 p + √D) / (2 + 2 h^2)` and `v_1 = (p - √D) / (2 m + 2 h p)`. -/
noncomputable def klausmeierVegState1 (p m h : ℝ) : ℝ × ℝ :=
  ((2 * h * m + p + 2 * h ^ 2 * p + Real.sqrt (klausmeierDisc p m h)) / (2 + 2 * h ^ 2),
   (p - Real.sqrt (klausmeierDisc p m h)) / (2 * m + 2 * h * p))
theorem klausmeierVegState1_def (p m h : ℝ) :
    klausmeierVegState1 p m h =
      ((2 * h * m + p + 2 * h ^ 2 * p + Real.sqrt (klausmeierDisc p m h)) / (2 + 2 * h ^ 2),
       (p - Real.sqrt (klausmeierDisc p m h)) / (2 * m + 2 * h * p)) := rfl
@[simp, grind =] theorem klausmeierVegState1_fst (p m h : ℝ) :
    (klausmeierVegState1 p m h).1 =
      (2 * h * m + p + 2 * h ^ 2 * p + Real.sqrt (klausmeierDisc p m h)) / (2 + 2 * h ^ 2) := rfl
@[simp, grind =] theorem klausmeierVegState1_snd (p m h : ℝ) :
    (klausmeierVegState1 p m h).2 =
      (p - Real.sqrt (klausmeierDisc p m h)) / (2 * m + 2 * h * p) := rfl

/-- Upper-biomass vegetated homogeneous steady state `(u_2, v_2)` with
`u_2 = (2 h m + p + 2 h^2 p - √D) / (2 + 2 h^2)` and `v_2 = (p + √D) / (2 m + 2 h p)`. -/
noncomputable def klausmeierVegState2 (p m h : ℝ) : ℝ × ℝ :=
  ((2 * h * m + p + 2 * h ^ 2 * p - Real.sqrt (klausmeierDisc p m h)) / (2 + 2 * h ^ 2),
   (p + Real.sqrt (klausmeierDisc p m h)) / (2 * m + 2 * h * p))
theorem klausmeierVegState2_def (p m h : ℝ) :
    klausmeierVegState2 p m h =
      ((2 * h * m + p + 2 * h ^ 2 * p - Real.sqrt (klausmeierDisc p m h)) / (2 + 2 * h ^ 2),
       (p + Real.sqrt (klausmeierDisc p m h)) / (2 * m + 2 * h * p)) := rfl
@[simp, grind =] theorem klausmeierVegState2_fst (p m h : ℝ) :
    (klausmeierVegState2 p m h).1 =
      (2 * h * m + p + 2 * h ^ 2 * p - Real.sqrt (klausmeierDisc p m h)) / (2 + 2 * h ^ 2) := rfl
@[simp, grind =] theorem klausmeierVegState2_snd (p m h : ℝ) :
    (klausmeierVegState2 p m h).2 =
      (p + Real.sqrt (klausmeierDisc p m h)) / (2 * m + 2 * h * p) := rfl

/-- Main-text dimensionless vegetation biomass expression
`v_* = (p / m + √((p / m)^2 - 4 (1 + (p / m) h))) / (2 (1 + (p / m) h))`. -/
noncomputable def klausmeierMainTextV (p m h : ℝ) : ℝ :=
  (p / m + Real.sqrt ((p / m) ^ 2 - 4 * (1 + (p / m) * h))) / (2 * (1 + (p / m) * h))
@[grind =] theorem klausmeierMainTextV_def (p m h : ℝ) :
    klausmeierMainTextV p m h =
      (p / m + Real.sqrt ((p / m) ^ 2 - 4 * (1 + (p / m) * h))) /
        (2 * (1 + (p / m) * h)) := rfl

/-- Main-text vegetated homogeneous state `(u_*, v_*)` with
`u_* = m * (p / m - v_* / (1 - h * v_*))` and `v_* = klausmeierMainTextV p m h`. -/
noncomputable def klausmeierMainTextState (p m h : ℝ) : ℝ × ℝ :=
  (m * (p / m - klausmeierMainTextV p m h / (1 - h * klausmeierMainTextV p m h)),
   klausmeierMainTextV p m h)
theorem klausmeierMainTextState_def (p m h : ℝ) :
    klausmeierMainTextState p m h =
      (m * (p / m - klausmeierMainTextV p m h / (1 - h * klausmeierMainTextV p m h)),
       klausmeierMainTextV p m h) := rfl
@[simp, grind =] theorem klausmeierMainTextState_fst (p m h : ℝ) :
    (klausmeierMainTextState p m h).1 =
      m * (p / m - klausmeierMainTextV p m h / (1 - h * klausmeierMainTextV p m h)) := rfl
@[simp, grind =] theorem klausmeierMainTextState_snd (p m h : ℝ) :
    (klausmeierMainTextState p m h).2 = klausmeierMainTextV p m h := rfl

/-! #### Algebraic master identities for the two vegetated branches -/

private lemma vegBranch_identities {p m h s : ℝ} (hm_hp : m + h * p ≠ 0)
    (hs : s ^ 2 = klausmeierDisc p m h) :
    let u := (2 * h * m + p + 2 * h ^ 2 * p - s) / (2 + 2 * h ^ 2)
    let v := (p + s) / (2 * m + 2 * h * p)
    (m + h * p) * v ^ 2 - p * v + m = 0 ∧ p * v * (1 - h * v) = m * (1 + v ^ 2) ∧
      u * (1 + v ^ 2) = p ∧ u * v * (1 - h * v) = m ∧ u * (v ^ 2 + 2 * h * v - 1) = s := by
  intro u v
  have hden1 : (2 + 2 * h ^ 2 : ℝ) ≠ 0 := by positivity
  have hden2 : 2 * m + 2 * h * p ≠ 0 := by
    rw [show 2 * m + 2 * h * p = 2 * (m + h * p) by ring]; exact mul_ne_zero two_ne_zero hm_hp
  rw [klausmeierDisc_def] at hs
  have hquad : (m + h * p) * v ^ 2 - p * v + m = 0 := by
    dsimp [v]; field_simp [hden2]; linear_combination hs
  have hpv : p * v * (1 - h * v) = m * (1 + v ^ 2) := by linear_combination -hquad
  have hu_water : u * (1 + v ^ 2) = p := by
    dsimp [u, v]; field_simp [hden1, hden2]
    linear_combination (2 * h * m - p + 2 * h ^ 2 * p - s) * hs
  have huv_veg : u * v * (1 - h * v) = m := by
    have h1v2 : 0 < 1 + v ^ 2 := by positivity
    apply mul_right_cancel₀ h1v2.ne'
    calc u * v * (1 - h * v) * (1 + v ^ 2) = (u * (1 + v ^ 2)) * v * (1 - h * v) := by ring
      _ = p * v * (1 - h * v) := by rw [hu_water]
      _ = m * (1 + v ^ 2) := hpv
  have hu_det : u * (v ^ 2 + 2 * h * v - 1) = s := by
    dsimp [u, v]; field_simp [hden1, hden2]
    linear_combination -(2 * h * m + p + 2 * h ^ 2 * p + s) * hs
  exact ⟨hquad, hpv, hu_water, huv_veg, hu_det⟩

private lemma vegState1_master {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    let u₁ := (klausmeierVegState1 p m h).1; let v₁ := (klausmeierVegState1 p m h).2
    (m + h * p) * v₁ ^ 2 - p * v₁ + m = 0 ∧ p * v₁ * (1 - h * v₁) = m * (1 + v₁ ^ 2) ∧
      u₁ * (1 + v₁ ^ 2) = p ∧ u₁ * v₁ * (1 - h * v₁) = m ∧
      u₁ * (v₁ ^ 2 + 2 * h * v₁ - 1) = -Real.sqrt (klausmeierDisc p m h) := by
  have hp_pos : 0 < p := (klausmeierSaddleNodeP_pos hm).trans_le hp
  have hm_hp : m + h * p ≠ 0 := (add_pos_of_pos_of_nonneg hm (mul_nonneg hh hp_pos.le)).ne'
  have hs : (-Real.sqrt (klausmeierDisc p m h)) ^ 2 = klausmeierDisc p m h := by
    rw [neg_sq, Real.sq_sqrt (klausmeierDisc_nonneg_of_le hm hp)]
  simpa [klausmeierVegState1_fst, klausmeierVegState1_snd, sub_neg_eq_add, ← sub_eq_add_neg] using
    vegBranch_identities hm_hp hs

private lemma vegState2_master {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    let u₂ := (klausmeierVegState2 p m h).1; let v₂ := (klausmeierVegState2 p m h).2
    (m + h * p) * v₂ ^ 2 - p * v₂ + m = 0 ∧ p * v₂ * (1 - h * v₂) = m * (1 + v₂ ^ 2) ∧
      u₂ * (1 + v₂ ^ 2) = p ∧ u₂ * v₂ * (1 - h * v₂) = m ∧
      u₂ * (v₂ ^ 2 + 2 * h * v₂ - 1) = Real.sqrt (klausmeierDisc p m h) := by
  have hp_pos : 0 < p := (klausmeierSaddleNodeP_pos hm).trans_le hp
  have hm_hp : m + h * p ≠ 0 := (add_pos_of_pos_of_nonneg hm (mul_nonneg hh hp_pos.le)).ne'
  have hs : Real.sqrt (klausmeierDisc p m h) ^ 2 = klausmeierDisc p m h :=
    Real.sq_sqrt (klausmeierDisc_nonneg_of_le hm hp)
  simpa [klausmeierVegState2_fst, klausmeierVegState2_snd] using vegBranch_identities hm_hp hs

/-- Strict positivity `0 < v_1` of the lower vegetated biomass for `p ≥ p_SN`. -/
theorem klausmeierVegState1_snd_pos {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) : 0 < (klausmeierVegState1 p m h).2 := by
  have hp_pos : 0 < p := (klausmeierSaddleNodeP_pos hm).trans_le hp
  rw [klausmeierVegState1_snd]
  exact div_pos (sub_pos.mpr (sqrt_klausmeierDisc_lt_p hm hh hp)) (by positivity)

/-- Strict positivity `0 < v_2` of the upper vegetated biomass for `p ≥ p_SN`. -/
theorem klausmeierVegState2_snd_pos {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) : 0 < (klausmeierVegState2 p m h).2 := by
  have hp_pos : 0 < p := (klausmeierSaddleNodeP_pos hm).trans_le hp
  rw [klausmeierVegState2_snd]
  exact div_pos (add_pos_of_pos_of_nonneg hp_pos (Real.sqrt_nonneg _)) (by positivity)

/-- Carrying-capacity margin `0 < 1 - h * v_1` for `klausmeierVegState1 p m h` (`p ≥ p_SN`). -/
theorem one_sub_mul_klausmeierVegState1_snd_pos {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) : 0 < 1 - h * (klausmeierVegState1 p m h).2 := by
  have hp_pos : 0 < p := (klausmeierSaddleNodeP_pos hm).trans_le hp
  have hv₁ := klausmeierVegState1_snd_pos hm hh hp
  have hprod : 0 < (p * (klausmeierVegState1 p m h).2) * (1 - h * (klausmeierVegState1 p m h).2) :=
    by rw [(vegState1_master hm hh hp).2.1]; positivity
  exact pos_of_mul_pos_right hprod (mul_pos hp_pos hv₁).le

/-- Carrying-capacity margin `0 < 1 - h * v_2` for `klausmeierVegState2 p m h` (`p ≥ p_SN`). -/
theorem one_sub_mul_klausmeierVegState2_snd_pos {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) : 0 < 1 - h * (klausmeierVegState2 p m h).2 := by
  have hp_pos : 0 < p := (klausmeierSaddleNodeP_pos hm).trans_le hp
  have hv₂ := klausmeierVegState2_snd_pos hm hh hp
  have hprod : 0 < (p * (klausmeierVegState2 p m h).2) * (1 - h * (klausmeierVegState2 p m h).2) :=
    by rw [(vegState2_master hm hh hp).2.1]; positivity
  exact pos_of_mul_pos_right hprod (mul_pos hp_pos hv₂).le

/-- Water balance `u_1 = p / (1 + v_1 ^ 2)` for `klausmeierVegState1 p m h` (`p ≥ p_SN`). -/
theorem klausmeierVegState1_fst_eq_div_one_add_sq {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    (klausmeierVegState1 p m h).1 = p / (1 + (klausmeierVegState1 p m h).2 ^ 2) :=
  eq_div_of_mul_eq (by positivity) (vegState1_master hm hh hp).2.2.1

/-- Water balance `u_2 = p / (1 + v_2 ^ 2)` for `klausmeierVegState2 p m h` (`p ≥ p_SN`). -/
theorem klausmeierVegState2_fst_eq_div_one_add_sq {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    (klausmeierVegState2 p m h).1 = p / (1 + (klausmeierVegState2 p m h).2 ^ 2) :=
  eq_div_of_mul_eq (by positivity) (vegState2_master hm hh hp).2.2.1

/-- Vegetation balance `u_1 = m / (v_1 * (1 - h * v_1))` for `klausmeierVegState1 p m h`
(`p ≥ p_SN`). -/
theorem klausmeierVegState1_fst_eq_div_mul_one_sub {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    (klausmeierVegState1 p m h).1 =
      m / ((klausmeierVegState1 p m h).2 * (1 - h * (klausmeierVegState1 p m h).2)) :=
  eq_div_of_mul_eq (mul_pos (klausmeierVegState1_snd_pos hm hh hp)
    (one_sub_mul_klausmeierVegState1_snd_pos hm hh hp)).ne'
    (by rw [← mul_assoc]; exact (vegState1_master hm hh hp).2.2.2.1)

/-- Vegetation balance `u_2 = m / (v_2 * (1 - h * v_2))` for `klausmeierVegState2 p m h`
(`p ≥ p_SN`). -/
theorem klausmeierVegState2_fst_eq_div_mul_one_sub {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    (klausmeierVegState2 p m h).1 =
      m / ((klausmeierVegState2 p m h).2 * (1 - h * (klausmeierVegState2 p m h).2)) :=
  eq_div_of_mul_eq (mul_pos (klausmeierVegState2_snd_pos hm hh hp)
    (one_sub_mul_klausmeierVegState2_snd_pos hm hh hp)).ne'
    (by rw [← mul_assoc]; exact (vegState2_master hm hh hp).2.2.2.1)

/-- Strict positivity `0 < u_1` of the lower-branch water concentration for `p ≥ p_SN`. -/
theorem klausmeierVegState1_fst_pos {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) : 0 < (klausmeierVegState1 p m h).1 := by
  rw [klausmeierVegState1_fst_eq_div_one_add_sq hm hh hp]
  have hp_pos : 0 < p := (klausmeierSaddleNodeP_pos hm).trans_le hp; positivity

/-- Strict positivity `0 < u_2` of the upper-branch water concentration for `p ≥ p_SN`. -/
theorem klausmeierVegState2_fst_pos {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) : 0 < (klausmeierVegState2 p m h).1 := by
  rw [klausmeierVegState2_fst_eq_div_one_add_sq hm hh hp]
  have hp_pos : 0 < p := (klausmeierSaddleNodeP_pos hm).trans_le hp; positivity

/-- For `0 < m`, `0 ≤ h`, and `klausmeierSaddleNodeP m h ≤ p`, `klausmeierVegState1 p m h` is a
homogeneous steady state (`klausmeierVectorField p m h (klausmeierVegState1 p m h) = 0`). -/
theorem klausmeierVectorField_vegState1 {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    klausmeierVectorField p m h (klausmeierVegState1 p m h) = 0 := by
  obtain ⟨_, _, hu_w, huv_v, _⟩ := vegState1_master hm hh hp
  ext <;> simp only [klausmeierVectorField_apply, klausmeierWaterReaction_apply,
    klausmeierVegReaction_apply, Prod.fst_zero, Prod.snd_zero]
  · linear_combination -hu_w
  · linear_combination (klausmeierVegState1 p m h).2 * huv_v

/-- For `0 < m`, `0 ≤ h`, and `klausmeierSaddleNodeP m h ≤ p`, `klausmeierVegState2 p m h` is a
homogeneous steady state (`klausmeierVectorField p m h (klausmeierVegState2 p m h) = 0`). -/
theorem klausmeierVectorField_vegState2 {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    klausmeierVectorField p m h (klausmeierVegState2 p m h) = 0 := by
  obtain ⟨_, _, hu_w, huv_v, _⟩ := vegState2_master hm hh hp
  ext <;> simp only [klausmeierVectorField_apply, klausmeierWaterReaction_apply,
    klausmeierVegReaction_apply, Prod.fst_zero, Prod.snd_zero]
  · linear_combination -hu_w
  · linear_combination (klausmeierVegState2 p m h).2 * huv_v

/-- Exact reconciliation of the dimensionless main-text vegetation biomass `klausmeierMainTextV`
with the upper steady-state component `(klausmeierVegState2 p m h).2` for `0 < m` (`0 ≤ h`). -/
theorem klausmeierMainTextV_eq_vegState2_snd {p m h : ℝ} (hm : 0 < m) :
    klausmeierMainTextV p m h = (klausmeierVegState2 p m h).2 := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hdisc_div : (p / m) ^ 2 - 4 * (1 + (p / m) * h) = klausmeierDisc p m h / m ^ 2 := by
    rw [klausmeierDisc_def]; field_simp [hm_ne]; ring
  rw [klausmeierMainTextV_def, hdisc_div, Real.sqrt_div' _ (sq_nonneg m),
    Real.sqrt_sq hm.le, klausmeierVegState2_snd]
  by_cases hden : m + h * p = 0
  · have h1 : 2 * (1 + p / m * h) = 0 := by
      have : 1 + p / m * h = (m + h * p) / m := by field_simp [hm_ne]
      rw [this, hden, zero_div, mul_zero]
    have h2 : 2 * m + 2 * h * p = 0 := by linear_combination 2 * hden
    rw [h1, h2, div_zero, div_zero]
  · field_simp [hm_ne, show 2 * m + 2 * h * p ≠ 0 by
      rw [show 2 * m + 2 * h * p = 2 * (m + h * p) by ring]; exact mul_ne_zero two_ne_zero hden]

/-- Exact reconciliation of the main-text vegetated state `klausmeierMainTextState p m h` with
`klausmeierVegState2 p m h` for `0 < m`, `0 ≤ h`, and `klausmeierSaddleNodeP m h ≤ p`. -/
theorem klausmeierMainTextState_eq_vegState2 {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    klausmeierMainTextState p m h = klausmeierVegState2 p m h := by
  have hv_eq := klausmeierMainTextV_eq_vegState2_snd (p := p) (h := h) hm
  obtain ⟨_, _, hu_w, huv_v, _⟩ := vegState2_master hm hh hp
  have h1hv₂ := (one_sub_mul_klausmeierVegState2_snd_pos hm hh hp).ne'
  ext
  · let u₂ := (klausmeierVegState2 p m h).1; let v₂ := (klausmeierVegState2 p m h).2
    have hm_v : m * v₂ = u₂ * v₂ ^ 2 * (1 - h * v₂) := by linear_combination -v₂ * huv_v
    change m * (p / m - klausmeierMainTextV p m h / (1 - h * klausmeierMainTextV p m h)) = u₂
    rw [hv_eq, show (klausmeierVegState2 p m h).2 = v₂ from rfl, mul_sub,
      mul_div_cancel₀ _ hm.ne', ← mul_div_assoc, hm_v, mul_div_cancel_right₀ _ h1hv₂]
    linear_combination -hu_w
  · exact hv_eq

/-! #### Saddle-node coalescence, quadratic ordering, and pairwise distinctness -/

/-- At `p = klausmeierSaddleNodeP m h`, the two vegetated steady states coalesce:
`klausmeierVegState1 p m h = klausmeierVegState2 p m h`. -/
theorem klausmeierVegState1_eq_vegState2_at_saddleNode (m h : ℝ) :
    klausmeierVegState1 (klausmeierSaddleNodeP m h) m h =
      klausmeierVegState2 (klausmeierSaddleNodeP m h) m h := by
  ext <;> simp [klausmeierDisc_at_saddleNode]

/-- At `p = klausmeierSaddleNodeP m h` (`0 < m`), the coalesced vegetation biomass equals
`√(1 + h ^ 2) - h`. -/
theorem klausmeierVegState2_snd_at_saddleNode {m h : ℝ} (hm : 0 < m) :
    (klausmeierVegState2 (klausmeierSaddleNodeP m h) m h).2 = Real.sqrt (1 + h ^ 2) - h := by
  have hsq : Real.sqrt (1 + h ^ 2) ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < h + Real.sqrt (1 + h ^ 2) := add_sqrt_one_add_sq_pos h
  have hden : 2 * m + 2 * h * klausmeierSaddleNodeP m h =
      2 * m * (h + Real.sqrt (1 + h ^ 2)) ^ 2 := by
    rw [klausmeierSaddleNodeP_def]; linear_combination -2 * m * hsq
  rw [klausmeierVegState2_snd, klausmeierDisc_at_saddleNode, Real.sqrt_zero, add_zero, hden,
    klausmeierSaddleNodeP_def]
  field_simp [hm.ne', hs_pos.ne']; linear_combination -hsq

/-- At `p = klausmeierSaddleNodeP m h` (`0 < m`), `(klausmeierVegState1 p m h).2` also equals
`√(1 + h ^ 2) - h`. -/
theorem klausmeierVegState1_snd_at_saddleNode {m h : ℝ} (hm : 0 < m) :
    (klausmeierVegState1 (klausmeierSaddleNodeP m h) m h).2 = Real.sqrt (1 + h ^ 2) - h := by
  rw [klausmeierVegState1_eq_vegState2_at_saddleNode, klausmeierVegState2_snd_at_saddleNode hm]

/-- Strict negativity `v_1 ^ 2 + 2 * h * v_1 - 1 < 0` on the lower vegetated branch for
`klausmeierSaddleNodeP m h < p`. -/
theorem klausmeierVegState1_quad_neg {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h < p) :
    (klausmeierVegState1 p m h).2 ^ 2 + 2 * h * (klausmeierVegState1 p m h).2 - 1 < 0 := by
  have hu₁ : 0 < (klausmeierVegState1 p m h).1 := klausmeierVegState1_fst_pos hm hh hp.le
  have hdet_id := (vegState1_master hm hh hp.le).2.2.2.2
  have hs_pos : 0 < Real.sqrt (klausmeierDisc p m h) :=
    Real.sqrt_pos.mpr (klausmeierDisc_pos_of_lt hm hp)
  exact neg_of_mul_neg_right (by rw [hdet_id]; linarith) hu₁.le

/-- Strict positivity `0 < v_2 ^ 2 + 2 * h * v_2 - 1` on the upper vegetated branch for
`klausmeierSaddleNodeP m h < p`. -/
theorem klausmeierVegState2_quad_pos {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h < p) :
    0 < (klausmeierVegState2 p m h).2 ^ 2 + 2 * h * (klausmeierVegState2 p m h).2 - 1 := by
  have hu₂ : 0 < (klausmeierVegState2 p m h).1 := klausmeierVegState2_fst_pos hm hh hp.le
  have hdet_id := (vegState2_master hm hh hp.le).2.2.2.2
  have hs_pos : 0 < Real.sqrt (klausmeierDisc p m h) :=
    Real.sqrt_pos.mpr (klausmeierDisc_pos_of_lt hm hp)
  exact pos_of_mul_pos_right (by rw [hdet_id]; exact hs_pos) hu₂.le

private lemma v_quad_factor (v h : ℝ) :
    v ^ 2 + 2 * h * v - 1 =
      (v - (Real.sqrt (1 + h ^ 2) - h)) * (v + h + Real.sqrt (1 + h ^ 2)) := by
  have hsq : Real.sqrt (1 + h ^ 2) ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
  linear_combination hsq

/-- Strict inequality `v_1 < √(1 + h ^ 2) - h` for `klausmeierSaddleNodeP m h < p`. -/
theorem klausmeierVegState1_snd_lt_saddleNodeV {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h < p) :
    (klausmeierVegState1 p m h).2 < Real.sqrt (1 + h ^ 2) - h := by
  have hq := klausmeierVegState1_quad_neg hm hh hp
  have hv₁ := klausmeierVegState1_snd_pos hm hh hp.le
  have hpos : 0 < (klausmeierVegState1 p m h).2 + h + Real.sqrt (1 + h ^ 2) := by
    linarith [add_sqrt_one_add_sq_pos h]
  rw [v_quad_factor, mul_neg_iff_pos_right hpos, sub_neg] at hq
  exact hq

/-- Strict inequality `√(1 + h ^ 2) - h < v_2` for `klausmeierSaddleNodeP m h < p`. -/
theorem saddleNodeV_lt_klausmeierVegState2_snd {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h < p) :
    Real.sqrt (1 + h ^ 2) - h < (klausmeierVegState2 p m h).2 := by
  have hq := klausmeierVegState2_quad_pos hm hh hp
  have hv₂ := klausmeierVegState2_snd_pos hm hh hp.le
  have hpos : 0 < (klausmeierVegState2 p m h).2 + h + Real.sqrt (1 + h ^ 2) := by
    linarith [add_sqrt_one_add_sq_pos h]
  rw [v_quad_factor, mul_pos_iff_of_pos_right hpos, sub_pos] at hq
  exact hq

/-- Strict ordering `v_1 < v_2` between the two vegetated steady states for
`klausmeierSaddleNodeP m h < p`. -/
theorem klausmeierVegState1_snd_lt_vegState2_snd {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h < p) :
    (klausmeierVegState1 p m h).2 < (klausmeierVegState2 p m h).2 :=
  (klausmeierVegState1_snd_lt_saddleNodeV hm hh hp).trans
    (saddleNodeV_lt_klausmeierVegState2_snd hm hh hp)

/-- For `0 < m`, `0 ≤ h`, and `klausmeierSaddleNodeP m h < p`, the three homogeneous steady states
`klausmeierBareState p`, `klausmeierVegState1 p m h`, and `klausmeierVegState2 p m h` are pairwise
distinct. -/
theorem klausmeierEquilibria_pairwise_distinct {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h < p) :
    klausmeierBareState p ≠ klausmeierVegState1 p m h ∧
      klausmeierBareState p ≠ klausmeierVegState2 p m h ∧
      klausmeierVegState1 p m h ≠ klausmeierVegState2 p m h := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h2 := congrArg Prod.snd heq
    exact (klausmeierVegState1_snd_pos hm hh hp.le).ne' (by simpa using h2.symm)
  · have h2 := congrArg Prod.snd heq
    exact (klausmeierVegState2_snd_pos hm hh hp.le).ne' (by simpa using h2.symm)
  · have h2 := congrArg Prod.snd heq
    exact (klausmeierVegState1_snd_lt_vegState2_snd hm hh hp).ne h2

/-! #### Exhaustive classification of homogeneous steady states -/

private lemma eq_veg_branches_of_zero {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (hp : 0 ≤ p)
    {pt : ℝ × ℝ} (hf : klausmeierVectorField p m h pt = 0) (hv : pt.2 ≠ 0) :
    klausmeierSaddleNodeP m h ≤ p ∧
      (pt = klausmeierVegState1 p m h ∨ pt = klausmeierVegState2 p m h) := by
  have hf1 : p - pt.1 - pt.1 * pt.2 ^ 2 = 0 := by
    simpa using congrArg Prod.fst hf
  have hf2 : pt.1 * pt.2 ^ 2 * (1 - h * pt.2) - m * pt.2 = 0 := by
    simpa using congrArg Prod.snd hf
  have hu_w : pt.1 * (1 + pt.2 ^ 2) = p := by linear_combination -hf1
  have huv_fac : pt.2 * (pt.1 * pt.2 * (1 - h * pt.2) - m) = 0 := by linear_combination hf2
  have huv_v : pt.1 * pt.2 * (1 - h * pt.2) = m :=
    sub_eq_zero.mp ((mul_eq_zero.mp huv_fac).resolve_left hv)
  have hquad : (m + h * p) * pt.2 ^ 2 - p * pt.2 + m = 0 := by
    linear_combination -(1 + pt.2 ^ 2) * huv_v + pt.2 * (1 - h * pt.2) * hu_w
  have hsq_disc : (2 * (m + h * p) * pt.2 - p) ^ 2 = klausmeierDisc p m h := by
    rw [klausmeierDisc_def]
    linear_combination 4 * (m + h * p) * hquad
  have hdisc_nn : 0 ≤ klausmeierDisc p m h := hsq_disc ▸ sq_nonneg _
  have hp_ge : klausmeierSaddleNodeP m h ≤ p := (klausmeierDisc_nonneg_iff hm hp).mp hdisc_nn
  refine ⟨hp_ge, ?_⟩
  have hden2 : 2 * m + 2 * h * p ≠ 0 := by
    have : 0 < m + h * p := add_pos_of_pos_of_nonneg hm (mul_nonneg hh hp)
    linarith
  have hsq_eq : (2 * (m + h * p) * pt.2 - p) ^ 2 = Real.sqrt (klausmeierDisc p m h) ^ 2 := by
    rw [hsq_disc, Real.sq_sqrt hdisc_nn]
  have hu_from_v : pt.1 = p / (1 + pt.2 ^ 2) := eq_div_of_mul_eq (by positivity) hu_w
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
  · right
    have hv_eq : pt.2 = (klausmeierVegState2 p m h).2 := by
      rw [klausmeierVegState2_snd]
      exact (eq_div_iff hden2).mpr (by linear_combination hpos)
    exact Prod.ext
      (by rw [hu_from_v, hv_eq, ← klausmeierVegState2_fst_eq_div_one_add_sq hm hh hp_ge]) hv_eq
  · left
    have hv_eq : pt.2 = (klausmeierVegState1 p m h).2 := by
      rw [klausmeierVegState1_snd]
      exact (eq_div_iff hden2).mpr (by linear_combination hneg)
    exact Prod.ext
      (by rw [hu_from_v, hv_eq, ← klausmeierVegState1_fst_eq_div_one_add_sq hm hh hp_ge]) hv_eq

/-- Sub-threshold equilibrium classification: for `0 < m`, `0 ≤ h`, `0 ≤ p`, and
`p < klausmeierSaddleNodeP m h`, the bare-soil state `(p, 0)` is the unique homogeneous steady
state of `klausmeierVectorField p m h`. -/
theorem klausmeierVectorField_eq_zero_iff_of_lt {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp₀ : 0 ≤ p) (hp : p < klausmeierSaddleNodeP m h) (pt : ℝ × ℝ) :
    klausmeierVectorField p m h pt = 0 ↔ pt = klausmeierBareState p := by
  refine ⟨fun hf ↦ ?_, fun hpt ↦ hpt ▸ klausmeierVectorField_bareState p m h⟩
  by_cases hv : pt.2 = 0
  · have hf1 : p - pt.1 - pt.1 * pt.2 ^ 2 = 0 := by simpa using congrArg Prod.fst hf
    simp only [hv, sq, mul_zero, sub_zero] at hf1
    exact Prod.ext (by rw [klausmeierBareState_fst]; linarith) hv
  · exact False.elim (not_le_of_gt hp (eq_veg_branches_of_zero hm hh hp₀ hf hv).1)

/-- Super-threshold equilibrium classification: for `0 < m`, `0 ≤ h`, and
`klausmeierSaddleNodeP m h ≤ p`, the homogeneous steady states of `klausmeierVectorField p m h` are
precisely `klausmeierBareState p`, `klausmeierVegState1 p m h`, and `klausmeierVegState2 p m h`. -/
theorem klausmeierVectorField_eq_zero_iff_of_le {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) (pt : ℝ × ℝ) :
    klausmeierVectorField p m h pt = 0 ↔
      pt = klausmeierBareState p ∨
        pt = klausmeierVegState1 p m h ∨
        pt = klausmeierVegState2 p m h := by
  have hp₀ : 0 ≤ p := (klausmeierSaddleNodeP_pos hm).le.trans hp
  refine ⟨fun hf ↦ ?_, ?_⟩
  · by_cases hv : pt.2 = 0
    · left
      have hf1 : p - pt.1 - pt.1 * pt.2 ^ 2 = 0 := by simpa using congrArg Prod.fst hf
      simp only [hv, sq, mul_zero, sub_zero] at hf1
      exact Prod.ext (by rw [klausmeierBareState_fst]; linarith) hv
    · exact Or.inr (eq_veg_branches_of_zero hm hh hp₀ hf hv).2
  · rintro (rfl | rfl | rfl)
    · exact klausmeierVectorField_bareState p m h
    · exact klausmeierVectorField_vegState1 hm hh hp
    · exact klausmeierVectorField_vegState2 hm hh hp

/-- Unified exhaustive equilibrium classification of `klausmeierVectorField p m h` across all
nonnegative rainfalls `0 ≤ p` (`0 < m`, `0 ≤ h`). -/
theorem klausmeierVectorField_eq_zero_iff {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) (hp₀ : 0 ≤ p)
    (pt : ℝ × ℝ) :
    klausmeierVectorField p m h pt = 0 ↔
      pt = klausmeierBareState p ∨
        (klausmeierSaddleNodeP m h ≤ p ∧
          (pt = klausmeierVegState1 p m h ∨ pt = klausmeierVegState2 p m h)) := by
  rcases lt_or_ge p (klausmeierSaddleNodeP m h) with hlt | hge
  · rw [klausmeierVectorField_eq_zero_iff_of_lt hm hh hp₀ hlt]
    exact ⟨Or.inl, fun h ↦ h.elim id fun hge ↦ False.elim (not_le_of_gt hlt hge.1)⟩
  · rw [klausmeierVectorField_eq_zero_iff_of_le hm hh hge]
    exact ⟨fun h ↦ h.imp_right fun h' ↦ ⟨hge, h'⟩, fun h ↦ h.imp_right And.right⟩

/-! ### 3. Jacobian, Bare-State Stability, Determinant Repair, and Saddle Instability -/

/-- Homogeneous `2 × 2` Jacobian matrix of `klausmeierVectorField p m h` at `pt = (u, v)`. -/
def klausmeierJacobian (m h : ℝ) (pt : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1 - pt.2 ^ 2, -2 * pt.2 * pt.1],
              ![pt.2 ^ 2 * (1 - h * pt.2), -m + 2 * pt.1 * pt.2 - 3 * h * pt.1 * pt.2 ^ 2]]
theorem klausmeierJacobian_def (m h : ℝ) (pt : ℝ × ℝ) :
    klausmeierJacobian m h pt =
      Matrix.of ![![-1 - pt.2 ^ 2, -2 * pt.2 * pt.1],
                  ![pt.2 ^ 2 * (1 - h * pt.2),
                    -m + 2 * pt.1 * pt.2 - 3 * h * pt.1 * pt.2 ^ 2]] := rfl
@[simp, grind =] theorem klausmeierJacobian_00 (m h : ℝ) (pt : ℝ × ℝ) :
    klausmeierJacobian m h pt 0 0 = -1 - pt.2 ^ 2 := rfl
@[simp, grind =] theorem klausmeierJacobian_01 (m h : ℝ) (pt : ℝ × ℝ) :
    klausmeierJacobian m h pt 0 1 = -2 * pt.2 * pt.1 := rfl
@[simp, grind =] theorem klausmeierJacobian_10 (m h : ℝ) (pt : ℝ × ℝ) :
    klausmeierJacobian m h pt 1 0 = pt.2 ^ 2 * (1 - h * pt.2) := rfl
@[simp, grind =] theorem klausmeierJacobian_11 (m h : ℝ) (pt : ℝ × ℝ) :
    klausmeierJacobian m h pt 1 1 = -m + 2 * pt.1 * pt.2 - 3 * h * pt.1 * pt.2 ^ 2 := rfl

/-- Fréchet derivative of `klausmeierVectorField p m h` at every `pt : ℝ × ℝ`, represented as
`ODE.prodMatrixCLM (klausmeierJacobian m h pt)`. -/
theorem hasFDerivAt_klausmeierVectorField (p m h : ℝ) (pt : ℝ × ℝ) :
    HasFDerivAt (klausmeierVectorField p m h) (ODE.prodMatrixCLM (klausmeierJacobian m h pt))
      pt := by
  have hd1 : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) pt :=
    hasFDerivAt_fst
  have hd2 : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) pt :=
    hasFDerivAt_snd
  have hdv2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
      ((2 * pt.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) pt := by
    rw [show (fun q : ℝ × ℝ ↦ q.2 ^ 2) = fun q : ℝ × ℝ ↦ q.2 * q.2 by funext q; ring]
    exact (hd2.fun_mul hd2).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  have hduv2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.2 ^ 2)
      (pt.2 ^ 2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (pt.1 * (2 * pt.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) pt :=
    (hd1.fun_mul hdv2).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  have hw : HasFDerivAt (klausmeierWaterReaction p)
      ((-1 - pt.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-2 * pt.2 * pt.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) pt := by
    rw [show klausmeierWaterReaction p = fun q : ℝ × ℝ ↦ (p - q.1) - q.1 * q.2 ^ 2 from rfl]
    exact (((hasFDerivAt_const p pt).sub hd1).sub hduv2).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  have hd1hv : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - h * q.2)
      ((-h) • ContinuousLinearMap.snd ℝ ℝ ℝ) pt :=
    ((hasFDerivAt_const (1 : ℝ) pt).sub (hd2.const_mul h)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp)
  have hv : HasFDerivAt (klausmeierVegReaction m h)
      ((pt.2 ^ 2 * (1 - h * pt.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-m + 2 * pt.1 * pt.2 - 3 * h * pt.1 * pt.2 ^ 2) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) pt := by
    rw [show klausmeierVegReaction m h =
        fun q : ℝ × ℝ ↦ (q.1 * q.2 ^ 2) * (1 - h * q.2) - m * q.2 from rfl]
    exact ((hduv2.fun_mul hd1hv).sub (hd2.const_mul m)).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp; ring)
  exact (hw.prodMk hv).congr_fderiv (ContinuousLinearMap.ext fun q ↦ by ext <;> simp)

/-! #### Bare-soil Jacobian, eigenvalues, and nonlinear local asymptotic stability -/

/-- At the bare-soil equilibrium `(p, 0)`, the Jacobian reduces to `diag(-1, -m)`. -/
theorem klausmeierJacobian_bareState (p m h : ℝ) :
    klausmeierJacobian m h (klausmeierBareState p) = Matrix.of ![![-1, 0], ![0, -m]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Trace of the bare-soil Jacobian: `-1 - m`. -/
@[simp, grind =] theorem trace_klausmeierJacobian_bareState (p m h : ℝ) :
    (klausmeierJacobian m h (klausmeierBareState p)).trace = -1 - m := by
  simp [Matrix.trace_fin_two]; ring

/-- Determinant of the bare-soil Jacobian: `m`. -/
@[simp, grind =] theorem det_klausmeierJacobian_bareState (p m h : ℝ) :
    (klausmeierJacobian m h (klausmeierBareState p)).det = m := by simp [Matrix.det_fin_two]

/-- Real eigenvalues of `klausmeierJacobian m h (klausmeierBareState p)` are `-1` and `-m`. -/
theorem charpoly_klausmeierJacobian_bareState_eval_eq_zero_iff (p m h μ : ℝ) :
    (klausmeierJacobian m h (klausmeierBareState p)).charpoly.eval μ = 0 ↔
      μ = -1 ∨ μ = -m := by
  rw [Matrix.charpoly_fin_two]
  simp only [trace_klausmeierJacobian_bareState, det_klausmeierJacobian_bareState,
    eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  rw [show μ ^ 2 - (-1 - m) * μ + m = (μ - (-1)) * (μ - (-m)) by ring, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

/-- Complex eigenvalues of `klausmeierJacobian m h (klausmeierBareState p)` are `-1` and `-m`. -/
theorem charpoly_complex_klausmeierJacobian_bareState_eval_eq_zero_iff (p m h : ℝ) (μ : ℂ) :
    ((klausmeierJacobian m h (klausmeierBareState p)).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = -1 ∨ μ = -(m : ℂ) := by
  rw [klausmeierJacobian_bareState, Matrix.charpoly_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.map_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  push_cast
  rw [show μ ^ 2 - (-1 + -(m : ℂ)) * μ + (-1 * -(m : ℂ) - 0 * 0) =
      (μ - (-1)) * (μ - -(m : ℂ)) by ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For `0 < m` and every `p, h : ℝ`, the bare-soil steady state `klausmeierBareState p` is locally
asymptotically stable under the nonlinear Klausmeier ODE flow. -/
theorem isLocallyAsymptoticallyStable_klausmeierBareState {m : ℝ} (hm : 0 < m) (p h : ℝ) :
    ODE.IsLocallyAsymptoticallyStable (klausmeierVectorField p m h) (klausmeierBareState p) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (klausmeierVectorField_bareState p m h)
    (hasFDerivAt_klausmeierVectorField p m h (klausmeierBareState p))
    (by rw [trace_klausmeierJacobian_bareState]; linarith)
    (by rw [det_klausmeierJacobian_bareState]; exact hm)

/-! #### Repaired vegetated determinant formulas, saddle instability, and baseline counterexample -/

/-- At any vegetated steady state `(u, v)` satisfying `u * v * (1 - h * v) = m`, the `(1, 1)`
Jacobian entry simplifies to `u * v * (1 - 2 * h * v)`. -/
theorem klausmeierJacobian_11_of_veg_balance {m h u v : ℝ} (hveg : u * v * (1 - h * v) = m) :
    klausmeierJacobian m h (u, v) 1 1 = u * v * (1 - 2 * h * v) := by
  rw [klausmeierJacobian_11]; linear_combination hveg

/-- At any vegetated steady state `(u, v)` satisfying `u * v * (1 - h * v) = m`, the Jacobian
determinant simplifies to `u * v * (v ^ 2 + 2 * h * v - 1)`. -/
theorem det_klausmeierJacobian_of_veg_balance {m h u v : ℝ} (hveg : u * v * (1 - h * v) = m) :
    (klausmeierJacobian m h (u, v)).det = u * v * (v ^ 2 + 2 * h * v - 1) := by
  rw [Matrix.det_fin_two, klausmeierJacobian_00, klausmeierJacobian_01, klausmeierJacobian_10,
    klausmeierJacobian_11_of_veg_balance hveg]; ring

/-- At any non-bare equilibrium `pt` (`klausmeierVectorField p m h pt = 0` and `pt.2 ≠ 0`), the
Jacobian determinant equals `pt.1 * pt.2 * (pt.2 ^ 2 + 2 * h * pt.2 - 1)`. -/
theorem det_klausmeierJacobian_of_vectorField_eq_zero {p m h : ℝ} {pt : ℝ × ℝ}
    (hf : klausmeierVectorField p m h pt = 0) (hv : pt.2 ≠ 0) :
    (klausmeierJacobian m h pt).det = pt.1 * pt.2 * (pt.2 ^ 2 + 2 * h * pt.2 - 1) := by
  have hf2 : pt.1 * pt.2 ^ 2 * (1 - h * pt.2) - m * pt.2 = 0 := by
    simpa using congrArg Prod.snd hf
  have huv_fac : pt.2 * (pt.1 * pt.2 * (1 - h * pt.2) - m) = 0 := by linear_combination hf2
  exact det_klausmeierJacobian_of_veg_balance
    (sub_eq_zero.mp ((mul_eq_zero.mp huv_fac).resolve_left hv))

/-- Closed-form Jacobian determinant at the lower vegetated steady state `klausmeierVegState1`:
`det = (D - p * √D) / (2 * m + 2 * h * p)` for `0 < m`, `0 ≤ h`, and `p_SN ≤ p`. -/
theorem det_klausmeierJacobian_vegState1 {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    (klausmeierJacobian m h (klausmeierVegState1 p m h)).det =
      (klausmeierDisc p m h - p * Real.sqrt (klausmeierDisc p m h)) / (2 * m + 2 * h * p) := by
  obtain ⟨_, _, _, huv_v, hu_det⟩ := vegState1_master hm hh hp
  have hsq := Real.sq_sqrt (klausmeierDisc_nonneg_of_le hm hp)
  rw [det_klausmeierJacobian_of_veg_balance huv_v,
    show (klausmeierVegState1 p m h).1 * (klausmeierVegState1 p m h).2 *
        ((klausmeierVegState1 p m h).2 ^ 2 + 2 * h * (klausmeierVegState1 p m h).2 - 1) =
      ((klausmeierVegState1 p m h).1 *
        ((klausmeierVegState1 p m h).2 ^ 2 + 2 * h * (klausmeierVegState1 p m h).2 - 1)) *
        (klausmeierVegState1 p m h).2 by ring,
    hu_det, klausmeierVegState1_snd, mul_div_assoc']
  congr 1; linear_combination hsq

/-- Closed-form Jacobian determinant at the upper vegetated steady state `klausmeierVegState2`:
`det = (D + p * √D) / (2 * m + 2 * h * p)` for `0 < m`, `0 ≤ h`, and `p_SN ≤ p`. -/
theorem det_klausmeierJacobian_vegState2 {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    (klausmeierJacobian m h (klausmeierVegState2 p m h)).det =
      (klausmeierDisc p m h + p * Real.sqrt (klausmeierDisc p m h)) / (2 * m + 2 * h * p) := by
  obtain ⟨_, _, _, huv_v, hu_det⟩ := vegState2_master hm hh hp
  have hsq := Real.sq_sqrt (klausmeierDisc_nonneg_of_le hm hp)
  rw [det_klausmeierJacobian_of_veg_balance huv_v,
    show (klausmeierVegState2 p m h).1 * (klausmeierVegState2 p m h).2 *
        ((klausmeierVegState2 p m h).2 ^ 2 + 2 * h * (klausmeierVegState2 p m h).2 - 1) =
      ((klausmeierVegState2 p m h).1 *
        ((klausmeierVegState2 p m h).2 ^ 2 + 2 * h * (klausmeierVegState2 p m h).2 - 1)) *
        (klausmeierVegState2 p m h).2 by ring,
    hu_det, klausmeierVegState2_snd, mul_div_assoc']
  congr 1; linear_combination hsq

/-- At the saddle-node threshold `p = klausmeierSaddleNodeP m h` (`0 < m`, `0 ≤ h`), the Jacobian
determinant at `klausmeierVegState1` vanishes. -/
theorem det_klausmeierJacobian_vegState1_at_saddleNode {m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) :
    (klausmeierJacobian m h (klausmeierVegState1 (klausmeierSaddleNodeP m h) m h)).det = 0 := by
  rw [det_klausmeierJacobian_vegState1 hm hh le_rfl, klausmeierDisc_at_saddleNode]; simp

/-- At the saddle-node threshold `p = klausmeierSaddleNodeP m h` (`0 < m`, `0 ≤ h`), the Jacobian
determinant at `klausmeierVegState2` vanishes. -/
theorem det_klausmeierJacobian_vegState2_at_saddleNode {m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) :
    (klausmeierJacobian m h (klausmeierVegState2 (klausmeierSaddleNodeP m h) m h)).det = 0 := by
  rw [det_klausmeierJacobian_vegState2 hm hh le_rfl, klausmeierDisc_at_saddleNode]; simp

/-- Strict negativity `(klausmeierJacobian m h (klausmeierVegState1 p m h)).det < 0` on the lower
vegetated branch for `0 < m`, `0 ≤ h`, and `klausmeierSaddleNodeP m h < p`. -/
theorem det_klausmeierJacobian_vegState1_neg {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h < p) :
    (klausmeierJacobian m h (klausmeierVegState1 p m h)).det < 0 := by
  rw [det_klausmeierJacobian_of_veg_balance (vegState1_master hm hh hp.le).2.2.2.1]
  exact mul_neg_of_pos_of_neg
    (mul_pos (klausmeierVegState1_fst_pos hm hh hp.le) (klausmeierVegState1_snd_pos hm hh hp.le))
    (klausmeierVegState1_quad_neg hm hh hp)

/-- Strict positivity `0 < (klausmeierJacobian m h (klausmeierVegState2 p m h)).det` on the upper
vegetated branch for `0 < m`, `0 ≤ h`, and `klausmeierSaddleNodeP m h < p`. -/
theorem det_klausmeierJacobian_vegState2_pos {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h < p) :
    0 < (klausmeierJacobian m h (klausmeierVegState2 p m h)).det := by
  rw [det_klausmeierJacobian_of_veg_balance (vegState2_master hm hh hp.le).2.2.2.1]
  exact mul_pos
    (mul_pos (klausmeierVegState2_fst_pos hm hh hp.le) (klausmeierVegState2_snd_pos hm hh hp.le))
    (klausmeierVegState2_quad_pos hm hh hp)

/-- Nonlinear saddle instability: for `0 < m`, `0 ≤ h`, and `klausmeierSaddleNodeP m h < p`, the
lower vegetated steady state `klausmeierVegState1 p m h` is not Lyapunov stable under
`klausmeierVectorField p m h`. -/
theorem not_isLyapunovStable_klausmeierVegState1 {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h < p) :
    ¬ ODE.IsLyapunovStable (klausmeierVectorField p m h) (klausmeierVegState1 p m h) :=
  ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (klausmeierVectorField_vegState1 hm hh hp.le)
    (((contDiff_klausmeierVectorField p m h).of_le le_top).contDiffAt)
    (hasFDerivAt_klausmeierVectorField p m h (klausmeierVegState1 p m h))
    (det_klausmeierJacobian_vegState1_neg hm hh hp)

/-- Baseline-parameter witness (`p = 6`, `m = 1 / 2`, `h = 1 / 10`) demonstrating simultaneously
that all standing parameter inequalities hold (`0 < m`, `0 < h`, `m ≤ 2 + 2 * h ^ 2`,
`klausmeierSaddleNodeP m h < p`), the denominator `2 * m + h * p` differs from the true Jacobian
determinant on both vegetated branches, and the signs of `det(J_1)` and `det(J_2)` are negative and
positive rather than positive and negative. -/
theorem erratum_klausmeier_det_and_sign_counterexample :
    let p : ℝ := 6; let m : ℝ := 1 / 2; let h : ℝ := 1 / 10; let D : ℝ := klausmeierDisc p m h
    0 < m ∧ 0 < h ∧ m ≤ 2 + 2 * h ^ 2 ∧ klausmeierSaddleNodeP m h < p ∧
      (klausmeierJacobian m h (klausmeierVegState1 p m h)).det ≠
        (D - p * Real.sqrt D) / (2 * m + h * p) ∧
      (klausmeierJacobian m h (klausmeierVegState2 p m h)).det ≠
        (D + p * Real.sqrt D) / (2 * m + h * p) ∧
      ¬ (0 < (klausmeierJacobian m h (klausmeierVegState1 p m h)).det) ∧
      ¬ ((klausmeierJacobian m h (klausmeierVegState2 p m h)).det < 0) := by
  dsimp only
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  have hh_pos : (0 : ℝ) < 1 / 10 := by norm_num
  have hm_le : (1 / 2 : ℝ) ≤ 2 + 2 * (1 / 10 : ℝ) ^ 2 := by norm_num
  have hp_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < 6 := by
    rw [klausmeierSaddleNodeP_def]
    have hsq : Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) < 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hdet1_neg := det_klausmeierJacobian_vegState1_neg hm hh_pos.le hp_gt
  have hdet2_pos := det_klausmeierJacobian_vegState2_pos hm hh_pos.le hp_gt
  refine ⟨hm, hh_pos, hm_le, hp_gt, ?_, ?_, not_lt_of_gt hdet1_neg, not_lt_of_gt hdet2_pos⟩
  · intro heq
    have htrue := det_klausmeierJacobian_vegState1 hm hh_pos.le hp_gt.le
    have hnum_ne : klausmeierDisc 6 (1 / 2) (1 / 10) -
        6 * Real.sqrt (klausmeierDisc 6 (1 / 2) (1 / 10)) ≠ 0 := by
      intro hz; rw [hz, zero_div] at htrue; exact hdet1_neg.ne htrue
    rw [htrue] at heq
    have hlin : (klausmeierDisc 6 (1 / 2) (1 / 10) -
        6 * Real.sqrt (klausmeierDisc 6 (1 / 2) (1 / 10))) * (3 / 5) = 0 := by
      field_simp at heq; linarith
    exact hnum_ne ((mul_eq_zero.mp hlin).resolve_right (by norm_num))
  · intro heq
    have htrue := det_klausmeierJacobian_vegState2 hm hh_pos.le hp_gt.le
    have hnum_ne : klausmeierDisc 6 (1 / 2) (1 / 10) +
        6 * Real.sqrt (klausmeierDisc 6 (1 / 2) (1 / 10)) ≠ 0 := by
      intro hz; rw [hz, zero_div] at htrue; exact hdet2_pos.ne' htrue
    rw [htrue] at heq
    have hlin : (klausmeierDisc 6 (1 / 2) (1 / 10) +
        6 * Real.sqrt (klausmeierDisc 6 (1 / 2) (1 / 10))) * (3 / 5) = 0 := by
      field_simp at heq; linarith
    exact hnum_ne ((mul_eq_zero.mp hlin).resolve_right (by norm_num))

/-! ### 4. Trace Formula and Sharp Homogeneous Stability Theorem (`0 < m ≤ 2 + 2 * h ^ 2`) -/

/-- Structural sign and entry identities of `klausmeierJacobian m h (klausmeierVegState2 p m h)`
for `0 < m`, `0 ≤ h`, and `klausmeierSaddleNodeP m h ≤ p`:
`J 0 0 < 0`, `J 0 1 < 0`, `0 < J 1 0`, and `J 1 1 = u_2 * v_2 * (1 - 2 * h * v_2)`. -/
theorem klausmeierJacobian_vegState2_entries {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    klausmeierJacobian m h (klausmeierVegState2 p m h) 0 0 < 0 ∧
      klausmeierJacobian m h (klausmeierVegState2 p m h) 0 1 < 0 ∧
      0 < klausmeierJacobian m h (klausmeierVegState2 p m h) 1 0 ∧
      klausmeierJacobian m h (klausmeierVegState2 p m h) 1 1 =
        (klausmeierVegState2 p m h).1 * (klausmeierVegState2 p m h).2 *
          (1 - 2 * h * (klausmeierVegState2 p m h).2) := by
  have hu₂ := klausmeierVegState2_fst_pos hm hh hp
  have hv₂ := klausmeierVegState2_snd_pos hm hh hp
  have h1hv₂ := one_sub_mul_klausmeierVegState2_snd_pos hm hh hp
  refine ⟨by rw [klausmeierJacobian_00]; nlinarith [sq_nonneg (klausmeierVegState2 p m h).2],
    by rw [klausmeierJacobian_01]; nlinarith,
    by rw [klausmeierJacobian_10]; positivity,
    klausmeierJacobian_11_of_veg_balance (vegState2_master hm hh hp).2.2.2.1⟩

/-- At any vegetated steady state `(u, v)` satisfying `u * v * (1 - h * v) = m`, the Jacobian trace
equals `-1 - v ^ 2 + u * v * (1 - 2 * h * v)`. -/
theorem trace_klausmeierJacobian_of_veg_balance {m h u v : ℝ} (hveg : u * v * (1 - h * v) = m) :
    (klausmeierJacobian m h (u, v)).trace = -1 - v ^ 2 + u * v * (1 - 2 * h * v) := by
  rw [Matrix.trace_fin_two, klausmeierJacobian_00, klausmeierJacobian_11_of_veg_balance hveg]

/-- Jacobian trace formula at `klausmeierVegState1 p m h` for `0 < m`, `0 ≤ h`, `p_SN ≤ p`. -/
theorem trace_klausmeierJacobian_vegState1 {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    (klausmeierJacobian m h (klausmeierVegState1 p m h)).trace =
      -1 - (klausmeierVegState1 p m h).2 ^ 2 +
        (klausmeierVegState1 p m h).1 * (klausmeierVegState1 p m h).2 *
          (1 - 2 * h * (klausmeierVegState1 p m h).2) :=
  trace_klausmeierJacobian_of_veg_balance (vegState1_master hm hh hp).2.2.2.1

/-- Jacobian trace formula at `klausmeierVegState2 p m h` for `0 < m`, `0 ≤ h`, `p_SN ≤ p`:
`trace = -1 - v_2 ^ 2 + u_2 * v_2 * (1 - 2 * h * v_2)`. -/
theorem trace_klausmeierJacobian_vegState2 {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    (klausmeierJacobian m h (klausmeierVegState2 p m h)).trace =
      -1 - (klausmeierVegState2 p m h).2 ^ 2 +
        (klausmeierVegState2 p m h).1 * (klausmeierVegState2 p m h).2 *
          (1 - 2 * h * (klausmeierVegState2 p m h).2) :=
  trace_klausmeierJacobian_of_veg_balance (vegState2_master hm hh hp).2.2.2.1

private lemma one_sub_mul_trace_vegState2 {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    let v₂ := (klausmeierVegState2 p m h).2
    (1 - h * v₂) * (klausmeierJacobian m h (klausmeierVegState2 p m h)).trace =
      -(1 + v₂ ^ 2) * (1 - h * v₂) + m * (1 - 2 * h * v₂) := by
  intro v₂; rw [trace_klausmeierJacobian_vegState2 hm hh hp]
  linear_combination (1 - 2 * h * v₂) * (vegState2_master hm hh hp).2.2.2.1

private lemma trace_poly_bound_identity (v h : ℝ) :
    -(1 + v ^ 2) * (1 - h * v) + (2 + 2 * h ^ 2) * (1 - 2 * h * v) =
      -(v ^ 2 + 2 * h * v - 1) * ((1 - h * v) + 2 * h ^ 2) := by ring

/-- Sufficiency of `0 < m ≤ 2 + 2 * h ^ 2`: for `0 < m`, `0 ≤ h`, `m ≤ 2 + 2 * h ^ 2`, and
`klausmeierSaddleNodeP m h < p`, the Jacobian trace at `klausmeierVegState2 p m h` is strictly
negative. -/
theorem trace_klausmeierJacobian_vegState2_neg {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hm_le : m ≤ 2 + 2 * h ^ 2) (hp : klausmeierSaddleNodeP m h < p) :
    (klausmeierJacobian m h (klausmeierVegState2 p m h)).trace < 0 := by
  let v₂ := (klausmeierVegState2 p m h).2
  have h1hv₂ : 0 < 1 - h * v₂ := one_sub_mul_klausmeierVegState2_snd_pos hm hh hp.le
  have hmul := one_sub_mul_trace_vegState2 hm hh hp.le
  have hprod_neg : (1 - h * v₂) * (klausmeierJacobian m h (klausmeierVegState2 p m h)).trace < 0 :=
    by
      rw [hmul]
      rcases le_or_gt (1 - 2 * h * v₂) 0 with hle | hgt
      · have hterm1 : -(1 + v₂ ^ 2) * (1 - h * v₂) < 0 :=
          mul_neg_of_neg_of_pos (by nlinarith [sq_nonneg v₂]) h1hv₂
        have hterm2 : m * (1 - 2 * h * v₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le hle
        linarith
      · have hm_mul : m * (1 - 2 * h * v₂) ≤ (2 + 2 * h ^ 2) * (1 - 2 * h * v₂) :=
          mul_le_mul_of_nonneg_right hm_le hgt.le
        have hq : 0 < v₂ ^ 2 + 2 * h * v₂ - 1 := klausmeierVegState2_quad_pos hm hh hp
        have hfac2 : 0 < (1 - h * v₂) + 2 * h ^ 2 := by positivity
        have hceil : -(1 + v₂ ^ 2) * (1 - h * v₂) + (2 + 2 * h ^ 2) * (1 - 2 * h * v₂) < 0 := by
          rw [trace_poly_bound_identity]
          exact mul_neg_of_neg_of_pos (neg_neg_of_pos hq) hfac2
        linarith
  exact neg_of_mul_neg_right hprod_neg h1hv₂.le

/-- Nonlinear homogeneous local asymptotic stability of `klausmeierVegState2 p m h`: for `0 < m`,
`0 ≤ h`, `m ≤ 2 + 2 * h ^ 2`, and `klausmeierSaddleNodeP m h < p`, the upper vegetated steady state
is locally asymptotically stable under `klausmeierVectorField p m h`. -/
theorem isLocallyAsymptoticallyStable_klausmeierVegState2 {p m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hm_le : m ≤ 2 + 2 * h ^ 2) (hp : klausmeierSaddleNodeP m h < p) :
    ODE.IsLocallyAsymptoticallyStable (klausmeierVectorField p m h)
      (klausmeierVegState2 p m h) :=
  ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (klausmeierVectorField_vegState2 hm hh hp.le)
    (hasFDerivAt_klausmeierVectorField p m h (klausmeierVegState2 p m h))
    (trace_klausmeierJacobian_vegState2_neg hm hh hm_le hp)
    (det_klausmeierJacobian_vegState2_pos hm hh hp)

/-- Exact closed-form trace at the saddle-node threshold `p = klausmeierSaddleNodeP m h` (`0 < m`,
`0 ≤ h`), vanishing precisely at the Bogdanov-Takens point `m = 2 + 2 * h ^ 2`. -/
theorem trace_klausmeierJacobian_vegState2_at_saddleNode {m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) :
    let v_sn := Real.sqrt (1 + h ^ 2) - h
    (klausmeierJacobian m h (klausmeierVegState2 (klausmeierSaddleNodeP m h) m h)).trace =
      v_sn ^ 2 / (1 - h * v_sn) * (m - (2 + 2 * h ^ 2)) := by
  intro v_sn
  have hv_eq : (klausmeierVegState2 (klausmeierSaddleNodeP m h) m h).2 = v_sn :=
    klausmeierVegState2_snd_at_saddleNode hm
  have h1hv : 0 < 1 - h * v_sn := by
    rw [← hv_eq]; exact one_sub_mul_klausmeierVegState2_snd_pos hm hh le_rfl
  have hmul := one_sub_mul_trace_vegState2 hm hh (le_rfl : klausmeierSaddleNodeP m h ≤ _)
  dsimp only at hmul; rw [hv_eq] at hmul
  have hv_quad : v_sn ^ 2 + 2 * h * v_sn - 1 = 0 := by rw [v_quad_factor]; simp [v_sn]
  have h12hv : 1 - 2 * h * v_sn = v_sn ^ 2 := by linear_combination -hv_quad
  have hpoly := trace_poly_bound_identity v_sn h
  rw [hv_quad, neg_zero, zero_mul] at hpoly
  rw [div_mul_eq_mul_div, eq_div_iff h1hv.ne', mul_comm _ (1 - h * v_sn), hmul]
  linear_combination hpoly + (m - (2 + 2 * h ^ 2)) * h12hv

/-- Sharpness and necessity-and-sufficiency of `m ≤ 2 + 2 * h ^ 2`: for `0 < m` and `0 ≤ h`, the
Jacobian trace at `klausmeierVegState2 p m h` is strictly negative for every
`p > klausmeierSaddleNodeP m h` iff `m ≤ 2 + 2 * h ^ 2`. -/
theorem forall_trace_klausmeierJacobian_vegState2_neg_iff {m h : ℝ} (hm : 0 < m) (hh : 0 ≤ h) :
    (∀ p > klausmeierSaddleNodeP m h,
        (klausmeierJacobian m h (klausmeierVegState2 p m h)).trace < 0) ↔
      m ≤ 2 + 2 * h ^ 2 := by
  refine ⟨fun hneg ↦ ?_, fun hm_le p hp ↦ trace_klausmeierJacobian_vegState2_neg hm hh hm_le hp⟩
  by_contra hm_gt; push Not at hm_gt
  let p_sn := klausmeierSaddleNodeP m h
  let g : ℝ → ℝ := fun p ↦ (klausmeierJacobian m h (klausmeierVegState2 p m h)).trace
  have hden1 : (2 + 2 * h ^ 2 : ℝ) ≠ 0 := by positivity
  have hden2 : 2 * m + 2 * h * p_sn ≠ 0 := by
    have hp_pos : 0 < p_sn := klausmeierSaddleNodeP_pos hm; positivity
  have hg_cont : ContinuousAt g p_sn := by
    have hform : g = fun p ↦
        -1 - ((p + Real.sqrt (p ^ 2 - 4 * h * m * p - 4 * m ^ 2)) / (2 * m + 2 * h * p)) ^ 2 +
          (-m + 2 * ((2 * h * m + p + 2 * h ^ 2 * p -
              Real.sqrt (p ^ 2 - 4 * h * m * p - 4 * m ^ 2)) / (2 + 2 * h ^ 2)) *
              ((p + Real.sqrt (p ^ 2 - 4 * h * m * p - 4 * m ^ 2)) / (2 * m + 2 * h * p)) -
            3 * h * ((2 * h * m + p + 2 * h ^ 2 * p -
              Real.sqrt (p ^ 2 - 4 * h * m * p - 4 * m ^ 2)) / (2 + 2 * h ^ 2)) *
              ((p + Real.sqrt (p ^ 2 - 4 * h * m * p - 4 * m ^ 2)) /
                (2 * m + 2 * h * p)) ^ 2) := by
      funext p; simp [g, Matrix.trace_fin_two, klausmeierDisc_def]
    rw [hform]; fun_prop (disch := assumption)
  have hg_pos : 0 < g p_sn := by
    dsimp only [g, p_sn]; rw [trace_klausmeierJacobian_vegState2_at_saddleNode hm hh]
    have hv_pos : 0 < Real.sqrt (1 + h ^ 2) - h := sub_lt_sqrt_one_add_sq h
    have h1hv_pos : 0 < 1 - h * (Real.sqrt (1 + h ^ 2) - h) := by
      rw [← klausmeierVegState2_snd_at_saddleNode hm]
      exact one_sub_mul_klausmeierVegState2_snd_pos hm hh le_rfl
    exact mul_pos (div_pos (sq_pos_of_pos hv_pos) h1hv_pos) (sub_pos.mpr hm_gt)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hg_cont.preimage_mem_nhds (Ioi_mem_nhds hg_pos))
  let p₁ := p_sn + δ / 2
  have hp₁_gt : p_sn < p₁ := by dsimp [p₁]; linarith
  have hp₁_mem : p₁ ∈ Metric.ball p_sn δ := by
    rw [Metric.mem_ball, Real.dist_eq, show p₁ - p_sn = δ / 2 by dsimp [p₁]; ring,
      abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  exact not_lt_of_gt (hball hp₁_mem) (hneg p₁ hp₁_gt)

end Papers.arxiv_2510_01959
