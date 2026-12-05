module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.LatticeIsing

import Papers.arxiv_2504_09661.OnsagerIdentities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Baxter–Enting Star-Triangle Solution of the 2D Ising Model

Formalization of Section 4 (`chapter:4`, L2104–2988) of "Ising 100: review of solutions"
(`arXiv:2504.09661v1`), presenting the Baxter–Enting star-triangle solution of the two-dimensional
Ising model on the honeycomb, triangular, Kagome, and square lattices. The auxiliary integral
calculus, Legendre ODE elimination, complete elliptic-integral limits, Landen unification, and
logarithmic critical singularity are located in
`Papers.«arxiv-2504.09661».StarTriangleElliptic`.

## Main declarations
- `starWeight`, `starWeight_eq_two_cosh`, `starTriangleR`, `starTriangleK₁`, `starTriangleK₂`,
  `starTriangleK₃`, `starTriangleK₁_def`, `starTriangleK₂_def`, `starTriangleK₃_def`,
  `starWeight_eq_triangleWeight`, `exp_two_add_starTriangleK₁₂`, `honeycombPartition`,
  `triangularPartition`, `honeycombPartition_eq_triangularPartition`:
  exact star-triangle Boltzmann transformation and finite honeycomb-to-triangular partition
  identity.
- `kagomeWeight12`, `kagomeWeight3`, `kagome_yang_baxter`:
  Yang–Baxter triangle solvability (line-shift invariance) for the Kagome eight-vertex weights.
- `starCondProb`, `starCondProb_eq_tanh`, `starW`, `starW₁`, `starW₂`, `starW₃`,
  `starCondProb_eq_linear`, `starW_eq_sinh_div`, `starTriangleModulus`,
  `sinh_two_starTriangleK₁_mul_sinh_two_L₁`, `starW_eq_sinh_K`, `starW₁_eq_mul_coth`,
  `baxter_enting_local_correlation`:
  local star conditional probability, hyperbolic modulus identities, and the Baxter–Enting linear
  correlation identity on arbitrary finite Ising graphs via `ProbabilityTheory.isingExpect`.
- `torusHorizCorr`, `torusHorizCorr_neg_left`, `torusHorizCorr_neg_right`,
  `starTriangle_cosh_sinh_identity`, `starTriangleModulus_eq_tanh`, `baxter_enting_functional_eq`:
  even-torus correlation symmetries, repaired hyperbolic star-triangle identity, $\tanh$-modulus
  formula, and functional-equation reduction.
- Located in `StarTriangleElliptic`: `baxterA`, `baxterB`, `baxterC`,
  `ode_elimination_legendre`, `tendsto_baxterA_lowTemp`, `tendsto_baxterB_lowTemp`, `baxterALow`,
  `baxterBLow`, `baxterLow_normalization`, `tendsto_baxterA_highTemp`, `tendsto_baxterB_highTemp`,
  `baxterAHigh`, `baxterBHigh`, `baxterHigh_normalization`, `landenModulus`, `baxterAUnified`,
  `baxterBUnified`, `baxterAUnified_eq_low`, `baxterBUnified_eq_low`, `baxterAUnified_eq_high`,
  `baxterBUnified_eq_high`, `tendsto_baxterBUnified_singularity`.

## Source correspondence
- Section 4 (`chapter:4`, L2104–2988) of `arXiv:2504.09661v1`.

## Formalization notes
- Eq. `identity` (L2452): printed `\cos 2L_3` is repaired to `\cosh 2L_3`.
- Eqs. `integrals` (L2601–2604) and L2788: documented in `StarTriangleElliptic` and
  `Papers/arxiv-2504.09661/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2504_09661

open Real ProbabilityTheory
open scoped Matrix

/-! ### 1. Honeycomb-to-Triangular Star-Triangle Relation -/

/-- The local star Boltzmann weight $\xi(\sigma_i, \sigma_j, \sigma_k) =
\sum_{\sigma_l = \pm 1} \exp(\sigma_l (L_1 \sigma_i + L_2 \sigma_j + L_3 \sigma_k))$ obtained by
summing out the central honeycomb spin $\sigma_l$. -/
noncomputable def starWeight (L₁ L₂ L₃ : ℝ) (sᵢ sⱼ sₖ : Bool) : ℝ :=
  ∑ sₗ : Bool,
    Real.exp (isingSpin sₗ * (L₁ * isingSpin sᵢ + L₂ * isingSpin sⱼ + L₃ * isingSpin sₖ))

/-- Definitional unfolding of `starWeight`. -/
theorem starWeight_def (L₁ L₂ L₃ : ℝ) (sᵢ sⱼ sₖ : Bool) :
    starWeight L₁ L₂ L₃ sᵢ sⱼ sₖ =
      ∑ sₗ : Bool,
        Real.exp (isingSpin sₗ * (L₁ * isingSpin sᵢ + L₂ * isingSpin sⱼ + L₃ * isingSpin sₖ)) := by
  rfl

/-- Evaluation of the star weight as $2\cosh(L_1 \sigma_i + L_2 \sigma_j + L_3 \sigma_k)$. -/
theorem starWeight_eq_two_cosh (L₁ L₂ L₃ : ℝ) (sᵢ sⱼ sₖ : Bool) :
    starWeight L₁ L₂ L₃ sᵢ sⱼ sₖ =
      2 * Real.cosh (L₁ * isingSpin sᵢ + L₂ * isingSpin sⱼ + L₃ * isingSpin sₖ) := by
  rw [starWeight_def, Fintype.sum_bool, isingSpin_true, isingSpin_false, Real.cosh_eq]
  ring

/-- Positivity of the local star Boltzmann weight for all couplings and boundary spins. -/
theorem starWeight_pos (L₁ L₂ L₃ : ℝ) (sᵢ sⱼ sₖ : Bool) :
    0 < starWeight L₁ L₂ L₃ sᵢ sⱼ sₖ := by
  rw [starWeight_eq_two_cosh]
  exact mul_pos two_pos (Real.cosh_pos _)

/-- Star-triangle auxiliary hyperbolic factor $c_0 = \cosh(L_1 + L_2 + L_3)$. -/
@[expose] noncomputable def starCosh₀ (L₁ L₂ L₃ : ℝ) : ℝ := Real.cosh (L₁ + L₂ + L₃)

/-- Star-triangle auxiliary hyperbolic factor $c_1 = \cosh(-L_1 + L_2 + L_3)$. -/
@[expose] noncomputable def starCosh₁ (L₁ L₂ L₃ : ℝ) : ℝ := Real.cosh (-L₁ + L₂ + L₃)

/-- Star-triangle auxiliary hyperbolic factor $c_2 = \cosh(L_1 - L_2 + L_3)$. -/
@[expose] noncomputable def starCosh₂ (L₁ L₂ L₃ : ℝ) : ℝ := Real.cosh (L₁ - L₂ + L₃)

/-- Star-triangle auxiliary hyperbolic factor $c_3 = \cosh(L_1 + L_2 - L_3)$. -/
@[expose] noncomputable def starCosh₃ (L₁ L₂ L₃ : ℝ) : ℝ := Real.cosh (L₁ + L₂ - L₃)

private lemma starCosh₀_def (L₁ L₂ L₃ : ℝ) : starCosh₀ L₁ L₂ L₃ = Real.cosh (L₁ + L₂ + L₃) := rfl
private lemma starCosh₁_def (L₁ L₂ L₃ : ℝ) : starCosh₁ L₁ L₂ L₃ = Real.cosh (-L₁ + L₂ + L₃) := rfl
private lemma starCosh₂_def (L₁ L₂ L₃ : ℝ) : starCosh₂ L₁ L₂ L₃ = Real.cosh (L₁ - L₂ + L₃) := rfl
private lemma starCosh₃_def (L₁ L₂ L₃ : ℝ) : starCosh₃ L₁ L₂ L₃ = Real.cosh (L₁ + L₂ - L₃) := rfl

/-- The star-triangle normalization factor $R = 2 (c_0 c_1 c_2 c_3)^{1/4}$. -/
noncomputable def starTriangleR (L₁ L₂ L₃ : ℝ) : ℝ :=
  2 * (starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
    starCosh₃ L₁ L₂ L₃) ^ (1 / 4 : ℝ)

/-- First dual triangular coupling $K_1 = \frac{1}{4} \ln\frac{c_0 c_1}{c_2 c_3}$. -/
noncomputable def starTriangleK₁ (L₁ L₂ L₃ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.log (starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ /
    (starCosh₂ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃))

/-- Second dual triangular coupling $K_2 = \frac{1}{4} \ln\frac{c_0 c_2}{c_1 c_3}$. -/
noncomputable def starTriangleK₂ (L₁ L₂ L₃ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.log (starCosh₀ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ /
    (starCosh₁ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃))

/-- Third dual triangular coupling $K_3 = \frac{1}{4} \ln\frac{c_0 c_3}{c_1 c_2}$. -/
noncomputable def starTriangleK₃ (L₁ L₂ L₃ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.log (starCosh₀ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃ /
    (starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃))

/-- Definitional unfolding of `starTriangleR`. -/
theorem starTriangleR_def (L₁ L₂ L₃ : ℝ) :
    starTriangleR L₁ L₂ L₃ =
      2 * (starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
        starCosh₃ L₁ L₂ L₃) ^ (1 / 4 : ℝ) := by rfl

/-- Definitional unfolding of `starTriangleK₁`. -/
theorem starTriangleK₁_def (L₁ L₂ L₃ : ℝ) :
    starTriangleK₁ L₁ L₂ L₃ = (1 / 4 : ℝ) * Real.log (starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ /
        (starCosh₂ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃)) := by rfl

/-- Definitional unfolding of `starTriangleK₂`. -/
theorem starTriangleK₂_def (L₁ L₂ L₃ : ℝ) :
    starTriangleK₂ L₁ L₂ L₃ = (1 / 4 : ℝ) * Real.log (starCosh₀ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ /
        (starCosh₁ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃)) := by rfl

/-- Definitional unfolding of `starTriangleK₃`. -/
theorem starTriangleK₃_def (L₁ L₂ L₃ : ℝ) :
    starTriangleK₃ L₁ L₂ L₃ = (1 / 4 : ℝ) * Real.log (starCosh₀ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃ /
        (starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃)) := by rfl

private lemma starCosh_pos (L₁ L₂ L₃ : ℝ) :
    0 < starCosh₀ L₁ L₂ L₃ ∧ 0 < starCosh₁ L₁ L₂ L₃ ∧
    0 < starCosh₂ L₁ L₂ L₃ ∧ 0 < starCosh₃ L₁ L₂ L₃ :=
  ⟨Real.cosh_pos _, Real.cosh_pos _, Real.cosh_pos _, Real.cosh_pos _⟩

private lemma starCosh_cycle (L₁ L₂ L₃ : ℝ) :
    starCosh₀ L₂ L₃ L₁ = starCosh₀ L₁ L₂ L₃ ∧
    starCosh₁ L₂ L₃ L₁ = starCosh₂ L₁ L₂ L₃ ∧
    starCosh₂ L₂ L₃ L₁ = starCosh₃ L₁ L₂ L₃ ∧
    starCosh₃ L₂ L₃ L₁ = starCosh₁ L₁ L₂ L₃ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [starCosh₀, starCosh₁, starCosh₂, starCosh₃] <;>
    congr 1 <;> ring

private lemma starCosh_cycle2 (L₁ L₂ L₃ : ℝ) :
    starCosh₀ L₃ L₁ L₂ = starCosh₀ L₁ L₂ L₃ ∧
    starCosh₁ L₃ L₁ L₂ = starCosh₃ L₁ L₂ L₃ ∧
    starCosh₂ L₃ L₁ L₂ = starCosh₁ L₁ L₂ L₃ ∧
    starCosh₃ L₃ L₁ L₂ = starCosh₂ L₁ L₂ L₃ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [starCosh₀, starCosh₁, starCosh₂, starCosh₃] <;>
    congr 1 <;> ring

private lemma starTriangleK₂_eq_cycle (L₁ L₂ L₃ : ℝ) :
    starTriangleK₂ L₁ L₂ L₃ = starTriangleK₁ L₂ L₃ L₁ := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_cycle L₁ L₂ L₃
  rw [starTriangleK₂_def, starTriangleK₁_def, h0, h1, h2, h3]; congr 2; ring

private lemma starTriangleK₃_eq_cycle (L₁ L₂ L₃ : ℝ) :
    starTriangleK₃ L₁ L₂ L₃ = starTriangleK₁ L₃ L₁ L₂ := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_cycle2 L₁ L₂ L₃
  rw [starTriangleK₃_def, starTriangleK₁_def, h0, h1, h2, h3]

private lemma sinh_pos_iff {x : ℝ} : 0 < Real.sinh x ↔ 0 < x := by
  rw [Real.sinh_eq]
  constructor
  · intro h
    have hlt : Real.exp (-x) < Real.exp x := by linarith
    linarith [Real.exp_lt_exp.mp hlt]
  · intro hx
    have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
    linarith

private lemma sinh_two_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh (2 * x) ≠ 0 := by
  intro h
  rw [Real.sinh_eq] at h
  have heq : Real.exp (2 * x) = Real.exp (-(2 * x)) := by linarith
  exact hx (by linarith [Real.exp_injective heq])

/-- Square of the star-triangle normalization factor: $R^2 = 4 \sqrt{c_0 c_1 c_2 c_3}$. -/
theorem starTriangleR_sq (L₁ L₂ L₃ : ℝ) :
    starTriangleR L₁ L₂ L₃ ^ 2 =
      4 * √(starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
        starCosh₃ L₁ L₂ L₃) := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  have hP : 0 ≤ starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
      starCosh₃ L₁ L₂ L₃ := by positivity
  rw [starTriangleR_def, mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ ^ _),
    ← Real.rpow_mul hP]
  norm_num

/-- **Exact star-triangle Boltzmann identity**: for all couplings $L_1, L_2, L_3 \in \mathbb{R}$ and
all boundary spins $\sigma_i, \sigma_j, \sigma_k \in \{-1, 1\}$,
$$\xi(\sigma_i, \sigma_j, \sigma_k) = R \exp(K_1 \sigma_k \sigma_j + K_2 \sigma_k \sigma_i +
  K_3 \sigma_i \sigma_j).$$ -/
theorem starWeight_eq_triangleWeight (L₁ L₂ L₃ : ℝ) (sᵢ sⱼ sₖ : Bool) :
    starWeight L₁ L₂ L₃ sᵢ sⱼ sₖ =
      starTriangleR L₁ L₂ L₃ *
        Real.exp (starTriangleK₁ L₁ L₂ L₃ * (isingSpin sₖ * isingSpin sⱼ) +
          starTriangleK₂ L₁ L₂ L₃ * (isingSpin sₖ * isingSpin sᵢ) +
          starTriangleK₃ L₁ L₂ L₃ * (isingSpin sᵢ * isingSpin sⱼ)) := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  set c₀ := starCosh₀ L₁ L₂ L₃; set c₁ := starCosh₁ L₁ L₂ L₃
  set c₂ := starCosh₂ L₁ L₂ L₃; set c₃ := starCosh₃ L₁ L₂ L₃
  have hR : starTriangleR L₁ L₂ L₃ =
      2 * Real.exp ((1 / 4 : ℝ) * (Real.log c₀ + Real.log c₁ + Real.log c₂ + Real.log c₃)) := by
    rw [starTriangleR_def, Real.rpow_def_of_pos (by positivity),
      Real.log_mul (by positivity) h3.ne', Real.log_mul (by positivity) h2.ne',
      Real.log_mul h0.ne' h1.ne']
    congr 2; ring
  have hK1 : starTriangleK₁ L₁ L₂ L₃ =
      (1 / 4 : ℝ) * (Real.log c₀ + Real.log c₁ - Real.log c₂ - Real.log c₃) := by
    rw [starTriangleK₁_def, Real.log_div (by positivity) (by positivity),
      Real.log_mul h0.ne' h1.ne', Real.log_mul h2.ne' h3.ne']; ring
  have hK2 : starTriangleK₂ L₁ L₂ L₃ =
      (1 / 4 : ℝ) * (Real.log c₀ + Real.log c₂ - Real.log c₁ - Real.log c₃) := by
    rw [starTriangleK₂_def, Real.log_div (by positivity) (by positivity),
      Real.log_mul h0.ne' h2.ne', Real.log_mul h1.ne' h3.ne']; ring
  have hK3 : starTriangleK₃ L₁ L₂ L₃ =
      (1 / 4 : ℝ) * (Real.log c₀ + Real.log c₃ - Real.log c₁ - Real.log c₂) := by
    rw [starTriangleK₃_def, Real.log_div (by positivity) (by positivity),
      Real.log_mul h0.ne' h3.ne', Real.log_mul h1.ne' h2.ne']; ring
  rw [starWeight_eq_two_cosh, hR, hK1, hK2, hK3, mul_assoc, ← Real.exp_add]
  congr 1
  cases sᵢ <;> cases sⱼ <;> cases sₖ <;>
    simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg, neg_neg]
  · rw [show Real.cosh (-L₁ + -L₂ + -L₃) = c₀ by rw [← Real.cosh_neg]; congr 1; ring]
    exact (Real.exp_log h0).symm.trans (congrArg Real.exp (by ring))
  · rw [show Real.cosh (-L₁ + -L₂ + L₃) = c₃ by rw [← Real.cosh_neg]; congr 1; ring]
    exact (Real.exp_log h3).symm.trans (congrArg Real.exp (by ring))
  · rw [show Real.cosh (-L₁ + L₂ + -L₃) = c₂ by rw [← Real.cosh_neg]; congr 1; ring]
    exact (Real.exp_log h2).symm.trans (congrArg Real.exp (by ring))
  · exact (Real.exp_log h1).symm.trans (congrArg Real.exp (by ring))
  · rw [show Real.cosh (L₁ + -L₂ + -L₃) = c₁ by rw [← Real.cosh_neg]; congr 1; ring]
    exact (Real.exp_log h1).symm.trans (congrArg Real.exp (by ring))
  · exact (Real.exp_log h2).symm.trans (congrArg Real.exp (by ring))
  · exact (Real.exp_log h3).symm.trans (congrArg Real.exp (by ring))
  · exact (Real.exp_log h0).symm.trans (congrArg Real.exp (by ring))

/-- Pairwise star-triangle coupling relation
$\exp(2 K_1 + 2 K_2) = \frac{\cosh(L_1 + L_2 + L_3)}{\cosh(L_1 + L_2 - L_3)}$. -/
theorem exp_two_add_starTriangleK₁₂ (L₁ L₂ L₃ : ℝ) :
    Real.exp (2 * starTriangleK₁ L₁ L₂ L₃ + 2 * starTriangleK₂ L₁ L₂ L₃) =
      Real.cosh (L₁ + L₂ + L₃) / Real.cosh (L₁ + L₂ - L₃) := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  rw [starTriangleK₁_def, starTriangleK₂_def,
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul h0.ne' h1.ne', Real.log_mul h2.ne' h3.ne',
    Real.log_mul h0.ne' h2.ne', Real.log_mul h1.ne' h3.ne']
  have hlog : 2 * ((1 / 4 : ℝ) * (Real.log (starCosh₀ L₁ L₂ L₃) + Real.log (starCosh₁ L₁ L₂ L₃) -
      (Real.log (starCosh₂ L₁ L₂ L₃) + Real.log (starCosh₃ L₁ L₂ L₃)))) +
      2 * ((1 / 4 : ℝ) * (Real.log (starCosh₀ L₁ L₂ L₃) + Real.log (starCosh₂ L₁ L₂ L₃) -
      (Real.log (starCosh₁ L₁ L₂ L₃) + Real.log (starCosh₃ L₁ L₂ L₃)))) =
      Real.log (starCosh₀ L₁ L₂ L₃ / starCosh₃ L₁ L₂ L₃) := by
    rw [Real.log_div h0.ne' h3.ne']; ring
  rw [hlog, Real.exp_log (div_pos h0 h3), starCosh₀_def, starCosh₃_def]

/-- Cyclic pairwise star-triangle coupling relation
$\exp(2 K_2 + 2 K_3) = \frac{\cosh(L_1 + L_2 + L_3)}{\cosh(-L_1 + L_2 + L_3)}$. -/
theorem exp_two_add_starTriangleK₂₃ (L₁ L₂ L₃ : ℝ) :
    Real.exp (2 * starTriangleK₂ L₁ L₂ L₃ + 2 * starTriangleK₃ L₁ L₂ L₃) =
      Real.cosh (L₁ + L₂ + L₃) / Real.cosh (-L₁ + L₂ + L₃) := by
  have h := exp_two_add_starTriangleK₁₂ L₂ L₃ L₁
  have h2 : starTriangleK₁ L₂ L₃ L₁ = starTriangleK₂ L₁ L₂ L₃ :=
    (starTriangleK₂_eq_cycle L₁ L₂ L₃).symm
  have h3 : starTriangleK₂ L₂ L₃ L₁ = starTriangleK₃ L₁ L₂ L₃ := by
    rw [starTriangleK₂_eq_cycle, starTriangleK₃_eq_cycle]
  rw [h2, h3, show L₂ + L₃ + L₁ = L₁ + L₂ + L₃ by ring,
    show L₂ + L₃ - L₁ = -L₁ + L₂ + L₃ by ring] at h
  exact h

/-- Cyclic pairwise star-triangle coupling relation
$\exp(2 K_3 + 2 K_1) = \frac{\cosh(L_1 + L_2 + L_3)}{\cosh(L_1 - L_2 + L_3)}$. -/
theorem exp_two_add_starTriangleK₃₁ (L₁ L₂ L₃ : ℝ) :
    Real.exp (2 * starTriangleK₃ L₁ L₂ L₃ + 2 * starTriangleK₁ L₁ L₂ L₃) =
      Real.cosh (L₁ + L₂ + L₃) / Real.cosh (L₁ - L₂ + L₃) := by
  have h := exp_two_add_starTriangleK₁₂ L₃ L₁ L₂
  have h1 : starTriangleK₁ L₃ L₁ L₂ = starTriangleK₃ L₁ L₂ L₃ :=
    (starTriangleK₃_eq_cycle L₁ L₂ L₃).symm
  have h2 : starTriangleK₂ L₃ L₁ L₂ = starTriangleK₁ L₁ L₂ L₃ := by
    rw [starTriangleK₂_eq_cycle]
  rw [h1, h2, show L₃ + L₁ + L₂ = L₁ + L₂ + L₃ by ring,
    show L₃ + L₁ - L₂ = L₁ - L₂ + L₃ by ring] at h
  exact h

/-- Partition function $Z_{2N}^H(L_1, L_2, L_3)$ of a finite bipartite honeycomb spin system whose
$N$ A-sublattice sites `v : Fin N` are each connected to three B-sublattice neighbors
`(a v, b v, c v)` in `V` with couplings `L₁, L₂, L₃`. -/
noncomputable def honeycombPartition {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (a b c : Fin N → V) (L₁ L₂ L₃ : ℝ) : ℝ :=
  ∑ σA : Fin N → Bool, ∑ σB : V → Bool,
    Real.exp (∑ v : Fin N, isingSpin (σA v) *
      (L₁ * isingSpin (σB (a v)) + L₂ * isingSpin (σB (b v)) + L₃ * isingSpin (σB (c v))))

/-- Definitional unfolding of `honeycombPartition`. -/
theorem honeycombPartition_def {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (a b c : Fin N → V) (L₁ L₂ L₃ : ℝ) :
    honeycombPartition a b c L₁ L₂ L₃ =
      ∑ σA : Fin N → Bool, ∑ σB : V → Bool,
        Real.exp (∑ v : Fin N, isingSpin (σA v) *
          (L₁ * isingSpin (σB (a v)) + L₂ * isingSpin (σB (b v)) +
            L₃ * isingSpin (σB (c v)))) := by rfl

/-- Partition function $Z_N^T(K_1, K_2, K_3)$ of the dual triangular spin system on `V` obtained by
replacing each star `(a v, b v, c v)` with a triangle of couplings `(K₁, K₂, K₃)`. -/
noncomputable def triangularPartition {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (a b c : Fin N → V) (K₁ K₂ K₃ : ℝ) : ℝ :=
  ∑ σB : V → Bool,
    Real.exp (∑ v : Fin N,
      (K₁ * (isingSpin (σB (c v)) * isingSpin (σB (b v))) +
        K₂ * (isingSpin (σB (c v)) * isingSpin (σB (a v))) +
        K₃ * (isingSpin (σB (a v)) * isingSpin (σB (b v)))))

/-- Definitional unfolding of `triangularPartition`. -/
theorem triangularPartition_def {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (a b c : Fin N → V) (K₁ K₂ K₃ : ℝ) :
    triangularPartition a b c K₁ K₂ K₃ =
      ∑ σB : V → Bool,
        Real.exp (∑ v : Fin N,
          (K₁ * (isingSpin (σB (c v)) * isingSpin (σB (b v))) +
            K₂ * (isingSpin (σB (c v)) * isingSpin (σB (a v))) +
            K₃ * (isingSpin (σB (a v)) * isingSpin (σB (b v))))) := by rfl

/-- **Finite honeycomb-to-triangular partition function identity**: summing out the $N$
A-sublattice spins yields $Z_{2N}^H(L) = R^N Z_N^T(K)$. -/
theorem honeycombPartition_eq_triangularPartition {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (a b c : Fin N → V) (L₁ L₂ L₃ : ℝ) :
    honeycombPartition a b c L₁ L₂ L₃ =
      starTriangleR L₁ L₂ L₃ ^ N *
        triangularPartition a b c (starTriangleK₁ L₁ L₂ L₃)
          (starTriangleK₂ L₁ L₂ L₃) (starTriangleK₃ L₁ L₂ L₃) := by
  rw [honeycombPartition_def, triangularPartition_def, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σB _ ↦ ?_
  have hsum : (∑ σA : Fin N → Bool, Real.exp (∑ v : Fin N, isingSpin (σA v) *
      (L₁ * isingSpin (σB (a v)) + L₂ * isingSpin (σB (b v)) + L₃ * isingSpin (σB (c v))))) =
      ∏ v : Fin N, starWeight L₁ L₂ L₃ (σB (a v)) (σB (b v)) (σB (c v)) := by
    simp_rw [Real.exp_sum]
    simpa [starWeight_def] using
      (Fintype.prod_sum (fun (v : Fin N) (s : Bool) ↦ Real.exp (isingSpin s *
        (L₁ * isingSpin (σB (a v)) + L₂ * isingSpin (σB (b v)) +
          L₃ * isingSpin (σB (c v)))))).symm
  rw [hsum]
  simp_rw [starWeight_eq_triangleWeight]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]

/-! ### 2. Kagome Yang–Baxter Solvability & Local Star Correlation Identity -/

/-- Eight-vertex Boltzmann weight $w_1(\mu, \gamma \mid \beta, \nu)$ or
$w_2(\mu, \gamma \mid \beta, \nu)$ for Kagome interaction types 1 and 2 induced by star-triangle
couplings $(L, K)$, supported on arrow configurations satisfying $\mu \gamma \beta \nu = 1$. -/
noncomputable def kagomeWeight12 (L K : ℝ) (μ γ β ν : Bool) : ℝ :=
  if isingSpin μ * isingSpin γ * isingSpin β * isingSpin ν = 1 then
    Real.exp (L * (isingSpin μ * isingSpin β) + K * (isingSpin μ * isingSpin γ))
  else 0

/-- Eight-vertex Boltzmann weight $w_3(\mu, \gamma \mid \beta, \nu)$ for Kagome interaction type 3
induced by star-triangle couplings $(L, K)$, supported on arrow configurations with
$\mu \gamma \beta \nu = 1$. -/
noncomputable def kagomeWeight3 (L K : ℝ) (μ γ β ν : Bool) : ℝ :=
  if isingSpin μ * isingSpin γ * isingSpin β * isingSpin ν = 1 then
    Real.exp (L * (isingSpin μ * isingSpin γ) + K * (isingSpin μ * isingSpin β))
  else 0

/-- Definitional unfolding of `kagomeWeight12`. -/
theorem kagomeWeight12_def (L K : ℝ) (μ γ β ν : Bool) :
    kagomeWeight12 L K μ γ β ν =
      if isingSpin μ * isingSpin γ * isingSpin β * isingSpin ν = 1 then
        Real.exp (L * (isingSpin μ * isingSpin β) + K * (isingSpin μ * isingSpin γ))
      else 0 := by rfl

/-- Definitional unfolding of `kagomeWeight3`. -/
theorem kagomeWeight3_def (L K : ℝ) (μ γ β ν : Bool) :
    kagomeWeight3 L K μ γ β ν =
      if isingSpin μ * isingSpin γ * isingSpin β * isingSpin ν = 1 then
        Real.exp (L * (isingSpin μ * isingSpin γ) + K * (isingSpin μ * isingSpin β))
      else 0 := by rfl

private lemma isingSpin_beq (a b : Bool) : isingSpin (a == b) = isingSpin a * isingSpin b := by
  cases a <;> cases b <;> norm_num

private lemma isingSpin_mul_self (a : Bool) : isingSpin a * isingSpin a = 1 := by
  cases a <;> norm_num

private lemma isingSpin_eq_one_iff (a b : Bool) :
    isingSpin a * isingSpin b = 1 ↔ a = b := by
  cases a <;> cases b <;> norm_num

private def bool_beq_equiv (a : Bool) : Bool ≃ Bool where
  toFun s := (a == s)
  invFun s := (a == s)
  left_inv s := by cases a <;> cases s <;> rfl
  right_inv s := by cases a <;> cases s <;> rfl

private lemma kagome_up_sum_eq_star (L₁ L₂ L₃ K₁ K₂ K₃ : ℝ)
    (α₁ α₂ α₃ α₄ α₅ α₆ σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ : Bool)
    (hα₁ : isingSpin α₁ = isingSpin σ₁ * isingSpin σ₂)
    (hα₂ : isingSpin α₂ = isingSpin σ₂ * isingSpin σ₃)
    (hα₃ : isingSpin α₃ = isingSpin σ₃ * isingSpin σ₄)
    (hα₄ : isingSpin α₄ = isingSpin σ₄ * isingSpin σ₅)
    (hα₅ : isingSpin α₅ = isingSpin σ₅ * isingSpin σ₆)
    (hα₆ : isingSpin α₆ = isingSpin σ₆ * isingSpin σ₁) :
    (∑ β₁ : Bool, ∑ β₂ : Bool, ∑ β₃ : Bool,
      kagomeWeight12 L₁ K₁ α₁ α₂ β₂ β₃ * kagomeWeight3 L₃ K₃ α₆ β₂ α₅ β₁ *
        kagomeWeight12 L₂ K₂ β₁ β₃ α₄ α₃) =
      starWeight L₁ L₂ L₃ σ₂ σ₄ σ₆ *
        Real.exp (K₁ * (isingSpin σ₁ * isingSpin σ₃) + K₂ * (isingSpin σ₃ * isingSpin σ₅) +
          K₃ * (isingSpin σ₁ * isingSpin σ₅)) := by
  rw [← Fintype.sum_equiv (bool_beq_equiv σ₅) (fun s₇ ↦ ∑ β₂ : Bool, ∑ β₃ : Bool,
      kagomeWeight12 L₁ K₁ α₁ α₂ β₂ β₃ * kagomeWeight3 L₃ K₃ α₆ β₂ α₅ (σ₅ == s₇) *
        kagomeWeight12 L₂ K₂ (σ₅ == s₇) β₃ α₄ α₃) _ (fun _ ↦ rfl),
    starWeight_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s₇ _ ↦ ?_
  rw [Finset.sum_eq_single (σ₁ == s₇)]
  · rw [Finset.sum_eq_single (σ₃ == s₇)]
    · have s1 := isingSpin_mul_self σ₁; have s2 := isingSpin_mul_self σ₂
      have s3 := isingSpin_mul_self σ₃; have s4 := isingSpin_mul_self σ₄
      have s5 := isingSpin_mul_self σ₅; have s6 := isingSpin_mul_self σ₆
      have s7 := isingSpin_mul_self s₇
      have hb1 := isingSpin_beq σ₅ s₇; have hb2 := isingSpin_beq σ₁ s₇
      have hb3 := isingSpin_beq σ₃ s₇
      have hc1 : isingSpin α₁ * isingSpin α₂ * isingSpin (σ₁ == s₇) *
          isingSpin (σ₃ == s₇) = 1 := by
        rw [hα₁, hα₂, hb2, hb3]
        calc
          _ = (isingSpin σ₁ * isingSpin σ₁) * (isingSpin σ₂ * isingSpin σ₂) *
              (isingSpin σ₃ * isingSpin σ₃) * (isingSpin s₇ * isingSpin s₇) := by ring
          _ = 1 := by rw [s1, s2, s3, s7]; norm_num
      have hc2 : isingSpin α₆ * isingSpin (σ₁ == s₇) * isingSpin α₅ *
          isingSpin (σ₅ == s₇) = 1 := by
        rw [hα₆, hα₅, hb1, hb2]
        calc
          _ = (isingSpin σ₁ * isingSpin σ₁) * (isingSpin σ₅ * isingSpin σ₅) *
              (isingSpin σ₆ * isingSpin σ₆) * (isingSpin s₇ * isingSpin s₇) := by ring
          _ = 1 := by rw [s1, s5, s6, s7]; norm_num
      have hc3 : isingSpin (σ₅ == s₇) * isingSpin (σ₃ == s₇) * isingSpin α₄ *
          isingSpin α₃ = 1 := by
        rw [hα₄, hα₃, hb1, hb3]
        calc
          _ = (isingSpin σ₃ * isingSpin σ₃) * (isingSpin σ₄ * isingSpin σ₄) *
              (isingSpin σ₅ * isingSpin σ₅) * (isingSpin s₇ * isingSpin s₇) := by ring
          _ = 1 := by rw [s3, s4, s5, s7]; norm_num
      simp only [kagomeWeight12_def, kagomeWeight3_def, hc1, hc2, hc3, ↓reduceIte, ← Real.exp_add]
      congr 1; rw [hα₁, hα₂, hα₄, hα₅, hα₆, hb1, hb2, hb3]
      have t1 : isingSpin σ₁ * isingSpin σ₂ * (isingSpin σ₁ * isingSpin s₇) =
          isingSpin σ₂ * isingSpin s₇ := by linear_combination (isingSpin σ₂ * isingSpin s₇) * s1
      have t2 : isingSpin σ₁ * isingSpin σ₂ * (isingSpin σ₂ * isingSpin σ₃) =
          isingSpin σ₁ * isingSpin σ₃ := by linear_combination (isingSpin σ₁ * isingSpin σ₃) * s2
      have t3 : isingSpin σ₆ * isingSpin σ₁ * (isingSpin σ₁ * isingSpin s₇) =
          isingSpin σ₆ * isingSpin s₇ := by linear_combination (isingSpin σ₆ * isingSpin s₇) * s1
      have t4 : isingSpin σ₆ * isingSpin σ₁ * (isingSpin σ₅ * isingSpin σ₆) =
          isingSpin σ₁ * isingSpin σ₅ := by linear_combination (isingSpin σ₁ * isingSpin σ₅) * s6
      have t5 : isingSpin σ₅ * isingSpin s₇ * (isingSpin σ₄ * isingSpin σ₅) =
          isingSpin σ₄ * isingSpin s₇ := by linear_combination (isingSpin σ₄ * isingSpin s₇) * s5
      have t6 : isingSpin σ₅ * isingSpin s₇ * (isingSpin σ₃ * isingSpin s₇) =
          isingSpin σ₃ * isingSpin σ₅ := by linear_combination (isingSpin σ₃ * isingSpin σ₅) * s7
      rw [t1, t2, t3, t4, t5, t6]; ring
    · intro β₃ _ hne
      have hbad : isingSpin (σ₅ == s₇) * isingSpin β₃ * isingSpin α₄ * isingSpin α₃ ≠ 1 := by
        intro h; rw [isingSpin_beq, hα₄, hα₃] at h
        have h1 : (isingSpin σ₅ * isingSpin s₇) * isingSpin β₃ * (isingSpin σ₄ * isingSpin σ₅) *
            (isingSpin σ₃ * isingSpin σ₄) = (isingSpin σ₄ * isingSpin σ₄) *
            (isingSpin σ₅ * isingSpin σ₅) * (isingSpin β₃ * (isingSpin σ₃ * isingSpin s₇)) := by
          ring
        rw [h, isingSpin_mul_self, isingSpin_mul_self, one_mul, one_mul] at h1
        exact hne ((isingSpin_eq_one_iff β₃ (σ₃ == s₇)).mp (by rw [isingSpin_beq]; exact h1.symm))
      simp [kagomeWeight12_def, hbad]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro β₂ _ hne
    refine Finset.sum_eq_zero fun β₃ _ ↦ ?_
    have hbad : isingSpin α₆ * isingSpin β₂ * isingSpin α₅ * isingSpin (σ₅ == s₇) ≠ 1 := by
      intro h; rw [isingSpin_beq, hα₆, hα₅] at h
      have h1 : (isingSpin σ₆ * isingSpin σ₁) * isingSpin β₂ * (isingSpin σ₅ * isingSpin σ₆) *
          (isingSpin σ₅ * isingSpin s₇) = (isingSpin σ₅ * isingSpin σ₅) *
          (isingSpin σ₆ * isingSpin σ₆) * (isingSpin β₂ * (isingSpin σ₁ * isingSpin s₇)) := by
        ring
      rw [h, isingSpin_mul_self, isingSpin_mul_self, one_mul, one_mul] at h1
      exact hne ((isingSpin_eq_one_iff β₂ (σ₁ == s₇)).mp (by rw [isingSpin_beq]; exact h1.symm))
    simp [kagomeWeight3_def, hbad]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma kagomeWeight12_rev (L K : ℝ) (a b c d : Bool) :
    kagomeWeight12 L K a b c d = kagomeWeight12 L K d c b a := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [kagomeWeight12_def] <;> norm_num

private lemma kagomeWeight3_rev (L K : ℝ) (a b c d : Bool) :
    kagomeWeight3 L K a b c d = kagomeWeight3 L K d c b a := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [kagomeWeight3_def] <;> norm_num

/-- **Kagome Yang–Baxter triangle solvability** (line-shift invariance): the eight-vertex Boltzmann
weights induced by the star-triangle parameters $(L_r, K_r)$ assign identical summed triangle
weights to pointing-up and pointing-down Kagome triangles for every boundary arrow configuration
$(\alpha_1, \dots, \alpha_6)$. -/
theorem kagome_yang_baxter (L₁ L₂ L₃ : ℝ) (α₁ α₂ α₃ α₄ α₅ α₆ : Bool) :
    let K₁ := starTriangleK₁ L₁ L₂ L₃
    let K₂ := starTriangleK₂ L₁ L₂ L₃
    let K₃ := starTriangleK₃ L₁ L₂ L₃
    (∑ β₁ : Bool, ∑ β₂ : Bool, ∑ β₃ : Bool,
      kagomeWeight12 L₁ K₁ α₁ α₂ β₂ β₃ *
        kagomeWeight3 L₃ K₃ α₆ β₂ α₅ β₁ *
        kagomeWeight12 L₂ K₂ β₁ β₃ α₄ α₃) =
    (∑ β₁ : Bool, ∑ β₂ : Bool, ∑ β₃ : Bool,
      kagomeWeight12 L₂ K₂ α₆ α₁ β₃ β₁ *
        kagomeWeight3 L₃ K₃ β₁ α₂ β₂ α₃ *
        kagomeWeight12 L₁ K₁ β₃ β₂ α₅ α₄) := by
  intro K₁ K₂ K₃
  have hrev :
      (∑ β₁ : Bool, ∑ β₂ : Bool, ∑ β₃ : Bool,
        kagomeWeight12 L₂ K₂ α₆ α₁ β₃ β₁ * kagomeWeight3 L₃ K₃ β₁ α₂ β₂ α₃ *
          kagomeWeight12 L₁ K₁ β₃ β₂ α₅ α₄) =
      (∑ β₁ : Bool, ∑ β₂ : Bool, ∑ β₃ : Bool,
        kagomeWeight12 L₁ K₁ α₄ α₅ β₂ β₃ * kagomeWeight3 L₃ K₃ α₃ β₂ α₂ β₁ *
          kagomeWeight12 L₂ K₂ β₁ β₃ α₁ α₆) := by
    refine Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦
      Finset.sum_congr rfl fun β₃ _ ↦ ?_
    rw [kagomeWeight12_rev L₂ K₂, kagomeWeight3_rev L₃ K₃, kagomeWeight12_rev L₁ K₁]; ring
  rw [hrev]
  by_cases hpar : isingSpin α₁ * isingSpin α₂ * isingSpin α₃ *
      isingSpin α₄ * isingSpin α₅ * isingSpin α₆ = 1
  · let σ₁ : Bool := true; let σ₂ : Bool := α₁; let σ₃ : Bool := (σ₂ == α₂)
    let σ₄ : Bool := (σ₃ == α₃); let σ₅ : Bool := (σ₄ == α₄); let σ₆ : Bool := (σ₅ == α₅)
    have hα₁ : isingSpin α₁ = isingSpin σ₁ * isingSpin σ₂ := by simp [σ₁, σ₂]
    have hα₂ : isingSpin α₂ = isingSpin σ₂ * isingSpin σ₃ := by
      simp only [σ₃, isingSpin_beq, ← mul_assoc, isingSpin_mul_self, one_mul]
    have hα₃ : isingSpin α₃ = isingSpin σ₃ * isingSpin σ₄ := by
      simp only [σ₄, isingSpin_beq, ← mul_assoc, isingSpin_mul_self, one_mul]
    have hα₄ : isingSpin α₄ = isingSpin σ₄ * isingSpin σ₅ := by
      simp only [σ₅, isingSpin_beq, ← mul_assoc, isingSpin_mul_self, one_mul]
    have hα₅ : isingSpin α₅ = isingSpin σ₅ * isingSpin σ₆ := by
      simp only [σ₆, isingSpin_beq, ← mul_assoc, isingSpin_mul_self, one_mul]
    have hα₆ : isingSpin α₆ = isingSpin σ₆ * isingSpin σ₁ := by
      have hm : isingSpin α₁ * isingSpin α₂ * isingSpin α₃ * isingSpin α₄ * isingSpin α₅ =
          isingSpin σ₁ * isingSpin σ₆ := by
        rw [hα₁, hα₂, hα₃, hα₄, hα₅]
        calc
          _ = (isingSpin σ₁ * isingSpin σ₆) * (isingSpin σ₂ * isingSpin σ₂) *
              (isingSpin σ₃ * isingSpin σ₃) * (isingSpin σ₄ * isingSpin σ₄) *
              (isingSpin σ₅ * isingSpin σ₅) := by ring
          _ = isingSpin σ₁ * isingSpin σ₆ := by
                rw [isingSpin_mul_self, isingSpin_mul_self, isingSpin_mul_self,
                  isingSpin_mul_self]; ring
      rw [hm] at hpar
      have hs1 : isingSpin σ₁ = 1 := rfl
      rw [hs1, one_mul] at hpar
      rw [hs1, mul_one]
      calc isingSpin α₆ = (isingSpin σ₆ * isingSpin σ₆) * isingSpin α₆ := by
            rw [isingSpin_mul_self, one_mul]
        _ = isingSpin σ₆ * (isingSpin σ₆ * isingSpin α₆) := by ring
        _ = isingSpin σ₆ := by rw [hpar, mul_one]
    rw [kagome_up_sum_eq_star L₁ L₂ L₃ K₁ K₂ K₃ α₁ α₂ α₃ α₄ α₅ α₆ σ₁ σ₂ σ₃ σ₄ σ₅ σ₆
          hα₁ hα₂ hα₃ hα₄ hα₅ hα₆,
      kagome_up_sum_eq_star L₁ L₂ L₃ K₁ K₂ K₃ α₄ α₅ α₆ α₁ α₂ α₃ σ₄ σ₅ σ₆ σ₁ σ₂ σ₃
          hα₄ hα₅ hα₆ hα₁ hα₂ hα₃,
      starWeight_eq_triangleWeight, starWeight_eq_triangleWeight,
      mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  · have hzero : ∀ {a₁ a₂ a₃ a₄ a₅ a₆ : Bool},
        isingSpin a₁ * isingSpin a₂ * isingSpin a₃ * isingSpin a₄ * isingSpin a₅ *
          isingSpin a₆ ≠ 1 → ∀ β₁ β₂ β₃ : Bool,
        kagomeWeight12 L₁ K₁ a₁ a₂ β₂ β₃ * kagomeWeight3 L₃ K₃ a₆ β₂ a₅ β₁ *
          kagomeWeight12 L₂ K₂ β₁ β₃ a₄ a₃ = 0 := by
      intro a₁ a₂ a₃ a₄ a₅ a₆ hne β₁ β₂ β₃
      simp only [kagomeWeight12_def, kagomeWeight3_def]
      split_ifs with h1 h2 h3
      · exfalso; apply hne
        have hrew : (isingSpin a₁ * isingSpin a₂ * isingSpin β₂ * isingSpin β₃) *
            (isingSpin a₆ * isingSpin β₂ * isingSpin a₅ * isingSpin β₁) *
            (isingSpin β₁ * isingSpin β₃ * isingSpin a₄ * isingSpin a₃) =
            (isingSpin a₁ * isingSpin a₂ * isingSpin a₃ * isingSpin a₄ * isingSpin a₅ *
              isingSpin a₆) * (isingSpin β₁ * isingSpin β₁) * (isingSpin β₂ * isingSpin β₂) *
              (isingSpin β₃ * isingSpin β₃) := by ring
        rw [h1, h2, h3, isingSpin_mul_self, isingSpin_mul_self, isingSpin_mul_self] at hrew
        linarith
      all_goals ring
    have hpar' : isingSpin α₄ * isingSpin α₅ * isingSpin α₆ *
        isingSpin α₁ * isingSpin α₂ * isingSpin α₃ ≠ 1 := fun h ↦ hpar (by linarith)
    simp [hzero hpar, hzero hpar']

/-- Conditional probability $P(\delta \mid \alpha, \beta, \gamma)$ of the central star spin
$\sigma_l = \delta$ given its three neighbors
$(\sigma_i, \sigma_j, \sigma_k) = (\alpha, \beta, \gamma)$. -/
noncomputable def starCondProb (L₁ L₂ L₃ : ℝ) (α β γ δ : Bool) : ℝ :=
  Real.exp (isingSpin δ * (L₁ * isingSpin α + L₂ * isingSpin β + L₃ * isingSpin γ)) /
    starWeight L₁ L₂ L₃ α β γ

/-- Definitional unfolding of `starCondProb`. -/
theorem starCondProb_def (L₁ L₂ L₃ : ℝ) (α β γ δ : Bool) :
    starCondProb L₁ L₂ L₃ α β γ δ =
      Real.exp (isingSpin δ * (L₁ * isingSpin α + L₂ * isingSpin β + L₃ * isingSpin γ)) /
        starWeight L₁ L₂ L₃ α β γ := by rfl

/-- Hyperbolic tangent formula $P(\delta \mid \alpha, \beta, \gamma) =
\frac{1}{2}(1 + \delta \tanh(L_1 \alpha + L_2 \beta + L_3 \gamma))$. -/
theorem starCondProb_eq_tanh (L₁ L₂ L₃ : ℝ) (α β γ δ : Bool) :
    starCondProb L₁ L₂ L₃ α β γ δ = (1 / 2 : ℝ) *
        (1 + isingSpin δ * Real.tanh (L₁ * isingSpin α + L₂ * isingSpin β + L₃ * isingSpin γ)) := by
  rw [starCondProb_def, starWeight_eq_two_cosh, mul_comm (isingSpin δ), exp_mul_isingSpin]
  have hc : Real.cosh (L₁ * isingSpin α + L₂ * isingSpin β + L₃ * isingSpin γ) ≠ 0 :=
    (Real.cosh_pos _).ne'
  field_simp [hc]

/-- Three-spin Hadamard coefficient $w$ in the local star conditional probability expansion. -/
noncomputable def starW (L₁ L₂ L₃ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (-Real.tanh (L₁ - L₂ - L₃) + Real.tanh (L₁ + L₂ - L₃) +
    Real.tanh (L₁ - L₂ + L₃) - Real.tanh (L₁ + L₂ + L₃))

/-- First linear Hadamard coefficient $w_1$ in the local star conditional probability expansion. -/
noncomputable def starW₁ (L₁ L₂ L₃ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (Real.tanh (L₁ - L₂ - L₃) + Real.tanh (L₁ + L₂ - L₃) +
    Real.tanh (L₁ - L₂ + L₃) + Real.tanh (L₁ + L₂ + L₃))

/-- Second linear Hadamard coefficient $w_2$ in the local star conditional probability expansion. -/
noncomputable def starW₂ (L₁ L₂ L₃ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (-Real.tanh (L₁ - L₂ - L₃) + Real.tanh (L₁ + L₂ - L₃) -
    Real.tanh (L₁ - L₂ + L₃) + Real.tanh (L₁ + L₂ + L₃))

/-- Third linear Hadamard coefficient $w_3$ in the local star conditional probability expansion. -/
noncomputable def starW₃ (L₁ L₂ L₃ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (-Real.tanh (L₁ - L₂ - L₃) - Real.tanh (L₁ + L₂ - L₃) +
    Real.tanh (L₁ - L₂ + L₃) + Real.tanh (L₁ + L₂ + L₃))

/-- Definitional unfolding of `starW`. -/
theorem starW_def (L₁ L₂ L₃ : ℝ) :
    starW L₁ L₂ L₃ = (1 / 4 : ℝ) * (-Real.tanh (L₁ - L₂ - L₃) + Real.tanh (L₁ + L₂ - L₃) +
      Real.tanh (L₁ - L₂ + L₃) - Real.tanh (L₁ + L₂ + L₃)) := by rfl

/-- Definitional unfolding of `starW₁`. -/
theorem starW₁_def (L₁ L₂ L₃ : ℝ) :
    starW₁ L₁ L₂ L₃ = (1 / 4 : ℝ) * (Real.tanh (L₁ - L₂ - L₃) + Real.tanh (L₁ + L₂ - L₃) +
      Real.tanh (L₁ - L₂ + L₃) + Real.tanh (L₁ + L₂ + L₃)) := by rfl

/-- Definitional unfolding of `starW₂`. -/
theorem starW₂_def (L₁ L₂ L₃ : ℝ) :
    starW₂ L₁ L₂ L₃ = (1 / 4 : ℝ) * (-Real.tanh (L₁ - L₂ - L₃) + Real.tanh (L₁ + L₂ - L₃) -
      Real.tanh (L₁ - L₂ + L₃) + Real.tanh (L₁ + L₂ + L₃)) := by rfl

/-- Definitional unfolding of `starW₃`. -/
theorem starW₃_def (L₁ L₂ L₃ : ℝ) :
    starW₃ L₁ L₂ L₃ = (1 / 4 : ℝ) * (-Real.tanh (L₁ - L₂ - L₃) - Real.tanh (L₁ + L₂ - L₃) +
      Real.tanh (L₁ - L₂ + L₃) + Real.tanh (L₁ + L₂ + L₃)) := by rfl

private lemma tanh_neg_eq (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  simp [Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div]

private lemma starW_cycle (L₁ L₂ L₃ : ℝ) :
    starW L₂ L₃ L₁ = starW L₁ L₂ L₃ ∧
    starW₁ L₂ L₃ L₁ = starW₂ L₁ L₂ L₃ ∧
    starW₁ L₃ L₁ L₂ = starW₃ L₁ L₂ L₃ := by
  have h1 : Real.tanh (L₂ - L₃ - L₁) = -Real.tanh (L₁ - L₂ + L₃) := by
    rw [← tanh_neg_eq]; congr 1; ring
  have h2 : Real.tanh (L₂ + L₃ - L₁) = -Real.tanh (L₁ - L₂ - L₃) := by
    rw [← tanh_neg_eq]; congr 1; ring
  have h3 : Real.tanh (L₂ - L₃ + L₁) = Real.tanh (L₁ + L₂ - L₃) := by congr 1; ring
  have h4 : Real.tanh (L₂ + L₃ + L₁) = Real.tanh (L₁ + L₂ + L₃) := by congr 1; ring
  have g1 : Real.tanh (L₃ - L₁ - L₂) = -Real.tanh (L₁ + L₂ - L₃) := by
    rw [← tanh_neg_eq]; congr 1; ring
  have g2 : Real.tanh (L₃ + L₁ - L₂) = Real.tanh (L₁ - L₂ + L₃) := by congr 1; ring
  have g3 : Real.tanh (L₃ - L₁ + L₂) = -Real.tanh (L₁ - L₂ - L₃) := by
    rw [← tanh_neg_eq]; congr 1; ring
  have g4 : Real.tanh (L₃ + L₁ + L₂) = Real.tanh (L₁ + L₂ + L₃) := by congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [starW_def, h1, h2, h3, h4]; ring
  · simp only [starW₁_def, starW₂_def, h1, h2, h3, h4]; ring
  · simp only [starW₁_def, starW₃_def, g1, g2, g3, g4]; ring

/-- Exact Fourier/Hadamard expansion of the local star conditional probability:
$$P(\delta \mid \alpha, \beta, \gamma) =
  \frac{1}{2}\bigl(1 + \delta(w_1 \alpha + w_2 \beta + w_3 \gamma
    - w \alpha \beta \gamma)\bigr).$$ -/
theorem starCondProb_eq_linear (L₁ L₂ L₃ : ℝ) (α β γ δ : Bool) :
    starCondProb L₁ L₂ L₃ α β γ δ =
      (1 / 2 : ℝ) * (1 + isingSpin δ *
        (starW₁ L₁ L₂ L₃ * isingSpin α + starW₂ L₁ L₂ L₃ * isingSpin β +
          starW₃ L₁ L₂ L₃ * isingSpin γ -
          starW L₁ L₂ L₃ * (isingSpin α * isingSpin β * isingSpin γ))) := by
  rw [starCondProb_eq_tanh]
  congr 2
  rw [starW_def, starW₁_def, starW₂_def, starW₃_def]
  cases α <;> cases β <;> cases γ <;>
    simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg, neg_neg]
  · rw [show -L₁ + -L₂ + -L₃ = -(L₁ + L₂ + L₃) by ring, tanh_neg_eq]; ring
  · rw [show -L₁ + -L₂ + L₃ = -(L₁ + L₂ - L₃) by ring, tanh_neg_eq]; ring
  · rw [show -L₁ + L₂ + -L₃ = -(L₁ - L₂ + L₃) by ring, tanh_neg_eq]; ring
  · rw [show -L₁ + L₂ + L₃ = -(L₁ - L₂ - L₃) by ring, tanh_neg_eq]; ring
  · rw [show L₁ + -L₂ + -L₃ = L₁ - L₂ - L₃ by ring]; ring
  · rw [show L₁ + -L₂ + L₃ = L₁ - L₂ + L₃ by ring]; ring
  · rw [show L₁ + L₂ + -L₃ = L₁ + L₂ - L₃ by ring]; ring
  · ring

private lemma starCosh_prod_sub (L₁ L₂ L₃ : ℝ) :
    starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ - starCosh₂ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃ =
      Real.sinh (2 * L₂) * Real.sinh (2 * L₃) := by
  simp only [starCosh₀_def, starCosh₁_def, starCosh₂_def, starCosh₃_def,
    Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp L₁ ≠ 0 := (Real.exp_pos L₁).ne'
  have h2 : Real.exp L₂ ≠ 0 := (Real.exp_pos L₂).ne'
  have h3 : Real.exp L₃ ≠ 0 := (Real.exp_pos L₃).ne'
  simp only [show 2 * L₂ = L₂ + L₂ by ring, show 2 * L₃ = L₃ + L₃ by ring,
    show -(L₁ + L₂ + L₃) = -L₁ + -L₂ + -L₃ by ring,
    show -(-L₁ + L₂ + L₃) = L₁ + -L₂ + -L₃ by ring,
    show -(L₂ + L₂) = -L₂ + -L₂ by ring, show -(L₃ + L₃) = -L₃ + -L₃ by ring,
    sub_eq_add_neg, neg_add, neg_neg, Real.exp_add, Real.exp_neg]
  field_simp [h1, h2, h3]
  ring

private lemma starCosh_prod_add (L₁ L₂ L₃ : ℝ) :
    starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ + starCosh₂ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃ =
      Real.cosh (2 * L₁) + Real.cosh (2 * L₂) * Real.cosh (2 * L₃) := by
  simp only [starCosh₀_def, starCosh₁_def, starCosh₂_def, starCosh₃_def, Real.cosh_eq]
  have h1 : Real.exp L₁ ≠ 0 := (Real.exp_pos L₁).ne'
  have h2 : Real.exp L₂ ≠ 0 := (Real.exp_pos L₂).ne'
  have h3 : Real.exp L₃ ≠ 0 := (Real.exp_pos L₃).ne'
  simp only [show 2 * L₁ = L₁ + L₁ by ring, show 2 * L₂ = L₂ + L₂ by ring,
    show 2 * L₃ = L₃ + L₃ by ring,
    show -(L₁ + L₂ + L₃) = -L₁ + -L₂ + -L₃ by ring,
    show -(-L₁ + L₂ + L₃) = L₁ + -L₂ + -L₃ by ring,
    show -(L₁ + L₁) = -L₁ + -L₁ by ring,
    show -(L₂ + L₂) = -L₂ + -L₂ by ring, show -(L₃ + L₃) = -L₃ + -L₃ by ring,
    sub_eq_add_neg, neg_add, neg_neg, Real.exp_add, Real.exp_neg]
  field_simp [h1, h2, h3]
  ring

private lemma tanh_add_tanh (x y : ℝ) :
    Real.tanh x + Real.tanh y = Real.sinh (x + y) / (Real.cosh x * Real.cosh y) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_add]
  field_simp [(Real.cosh_pos x).ne', (Real.cosh_pos y).ne']

private lemma tanh_sub_tanh (x y : ℝ) :
    Real.tanh x - Real.tanh y = Real.sinh (x - y) / (Real.cosh x * Real.cosh y) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_sub]
  field_simp [(Real.cosh_pos x).ne', (Real.cosh_pos y).ne']

/-- Exact hyperbolic formula
$w = \frac{\sinh(2 L_1) \sinh(2 L_2) \sinh(2 L_3)}{4 c_0 c_1 c_2 c_3}$. -/
theorem starW_eq_sinh_div (L₁ L₂ L₃ : ℝ) :
    starW L₁ L₂ L₃ =
      Real.sinh (2 * L₁) * Real.sinh (2 * L₂) * Real.sinh (2 * L₃) /
        (4 * (starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
          starCosh₃ L₁ L₂ L₃)) := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  rw [starW_def]
  have hp1 : Real.tanh (L₁ + L₂ - L₃) - Real.tanh (L₁ - L₂ - L₃) =
      Real.sinh (2 * L₂) / (starCosh₃ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃) := by
    rw [tanh_sub_tanh, show (L₁ + L₂ - L₃) - (L₁ - L₂ - L₃) = 2 * L₂ by ring,
      show Real.cosh (L₁ - L₂ - L₃) = starCosh₁ L₁ L₂ L₃ by
        rw [starCosh₁_def, ← Real.cosh_neg]; congr 1; ring]; rfl
  have hp2 : Real.tanh (L₁ + L₂ + L₃) - Real.tanh (L₁ - L₂ + L₃) =
      Real.sinh (2 * L₂) / (starCosh₀ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃) := by
    rw [tanh_sub_tanh, show (L₁ + L₂ + L₃) - (L₁ - L₂ + L₃) = 2 * L₂ by ring]; rfl
  have hdiff : -Real.tanh (L₁ - L₂ - L₃) + Real.tanh (L₁ + L₂ - L₃) +
      Real.tanh (L₁ - L₂ + L₃) - Real.tanh (L₁ + L₂ + L₃) =
      (Real.tanh (L₁ + L₂ - L₃) - Real.tanh (L₁ - L₂ - L₃)) -
      (Real.tanh (L₁ + L₂ + L₃) - Real.tanh (L₁ - L₂ + L₃)) := by ring
  rw [hdiff, hp1, hp2]
  have hcyc := starCosh_prod_sub L₂ L₃ L₁
  obtain ⟨c0, c1, c2, c3⟩ := starCosh_cycle L₁ L₂ L₃
  rw [c0, c1, c2, c3] at hcyc
  field_simp [h0.ne', h1.ne', h2.ne', h3.ne']
  linear_combination Real.sinh (2 * L₂) * hcyc

/-- Exact hyperbolic formula
$w_1 = \frac{\sinh(2 L_1)(\cosh(2 L_1) + \cosh(2 L_2)\cosh(2 L_3))}{4 c_0 c_1 c_2 c_3}$. -/
theorem starW₁_eq_sinh_div (L₁ L₂ L₃ : ℝ) :
    starW₁ L₁ L₂ L₃ =
      Real.sinh (2 * L₁) * (Real.cosh (2 * L₁) + Real.cosh (2 * L₂) * Real.cosh (2 * L₃)) /
        (4 * (starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
          starCosh₃ L₁ L₂ L₃)) := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  rw [starW₁_def]
  have hp1 : Real.tanh (L₁ + L₂ + L₃) + Real.tanh (L₁ - L₂ - L₃) =
      Real.sinh (2 * L₁) / (starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃) := by
    rw [tanh_add_tanh, show (L₁ + L₂ + L₃) + (L₁ - L₂ - L₃) = 2 * L₁ by ring,
      show Real.cosh (L₁ - L₂ - L₃) = starCosh₁ L₁ L₂ L₃ by
        rw [starCosh₁_def, ← Real.cosh_neg]; congr 1; ring]; rfl
  have hp2 : Real.tanh (L₁ + L₂ - L₃) + Real.tanh (L₁ - L₂ + L₃) =
      Real.sinh (2 * L₁) / (starCosh₃ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃) := by
    rw [tanh_add_tanh, show (L₁ + L₂ - L₃) + (L₁ - L₂ + L₃) = 2 * L₁ by ring]; rfl
  have hsum : Real.tanh (L₁ - L₂ - L₃) + Real.tanh (L₁ + L₂ - L₃) +
      Real.tanh (L₁ - L₂ + L₃) + Real.tanh (L₁ + L₂ + L₃) =
      (Real.tanh (L₁ + L₂ + L₃) + Real.tanh (L₁ - L₂ - L₃)) +
      (Real.tanh (L₁ + L₂ - L₃) + Real.tanh (L₁ - L₂ + L₃)) := by ring
  rw [hsum, hp1, hp2]
  have hadd := starCosh_prod_add L₁ L₂ L₃
  field_simp [h0.ne', h1.ne', h2.ne', h3.ne']
  linear_combination Real.sinh (2 * L₁) * hadd

private lemma sinh_half_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sinh ((1 / 2 : ℝ) * Real.log (x / y)) = (x - y) / (2 * √(x * y)) := by
  have he1 : Real.exp ((1 / 2 : ℝ) * Real.log (x / y)) = √x / √y := by
    rw [mul_comm, ← Real.rpow_def_of_pos (div_pos hx hy), ← Real.sqrt_eq_rpow, Real.sqrt_div hx.le]
  have he2 : Real.exp (-((1 / 2 : ℝ) * Real.log (x / y))) = √y / √x := by
    rw [Real.exp_neg, he1, inv_div]
  rw [Real.sinh_eq, he1, he2, Real.sqrt_mul hx.le]
  field_simp [(Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr hy).ne']
  rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

private lemma cosh_half_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.cosh ((1 / 2 : ℝ) * Real.log (x / y)) = (x + y) / (2 * √(x * y)) := by
  have he1 : Real.exp ((1 / 2 : ℝ) * Real.log (x / y)) = √x / √y := by
    rw [mul_comm, ← Real.rpow_def_of_pos (div_pos hx hy), ← Real.sqrt_eq_rpow, Real.sqrt_div hx.le]
  have he2 : Real.exp (-((1 / 2 : ℝ) * Real.log (x / y))) = √y / √x := by
    rw [Real.exp_neg, he1, inv_div]
  rw [Real.cosh_eq, he1, he2, Real.sqrt_mul hx.le]
  field_simp [(Real.sqrt_pos.mpr hx).ne', (Real.sqrt_pos.mpr hy).ne']
  rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

/-- Exponential star-triangle identity $\exp(4 K_1) = \frac{c_0 c_1}{c_2 c_3}$. -/
theorem exp_four_starTriangleK₁ (L₁ L₂ L₃ : ℝ) :
    Real.exp (4 * starTriangleK₁ L₁ L₂ L₃) =
      starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ / (starCosh₂ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃) := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  rw [starTriangleK₁_def, ← mul_assoc]; norm_num
  exact Real.exp_log (by positivity)

/-- Hyperbolic identity $\exp(4 K_1) - 1 = \frac{\sinh(2 L_2) \sinh(2 L_3)}{c_2 c_3}$. -/
theorem exp_four_starTriangleK₁_sub_one (L₁ L₂ L₃ : ℝ) :
    Real.exp (4 * starTriangleK₁ L₁ L₂ L₃) - 1 =
      Real.sinh (2 * L₂) * Real.sinh (2 * L₃) / (starCosh₂ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃) := by
  obtain ⟨_, _, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  rw [exp_four_starTriangleK₁]
  field_simp [h2.ne', h3.ne']
  linarith [starCosh_prod_sub L₁ L₂ L₃]

/-- Hyperbolic sine of $2 K_1$:
$\sinh(2 K_1) = \frac{\sinh(2 L_2) \sinh(2 L_3)}{2 \sqrt{c_0 c_1 c_2 c_3}}$. -/
theorem sinh_two_starTriangleK₁ (L₁ L₂ L₃ : ℝ) :
    Real.sinh (2 * starTriangleK₁ L₁ L₂ L₃) = Real.sinh (2 * L₂) * Real.sinh (2 * L₃) /
        (2 * √(starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
          starCosh₃ L₁ L₂ L₃)) := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  rw [starTriangleK₁_def, show 2 * ((1 / 4 : ℝ) * Real.log _) = (1 / 2 : ℝ) * Real.log _ by ring,
    sinh_half_log_div (mul_pos h0 h1) (mul_pos h2 h3), starCosh_prod_sub]
  congr 3; ring

/-- Hyperbolic sine of $2 K_2$. -/
theorem sinh_two_starTriangleK₂ (L₁ L₂ L₃ : ℝ) :
    Real.sinh (2 * starTriangleK₂ L₁ L₂ L₃) = Real.sinh (2 * L₃) * Real.sinh (2 * L₁) /
        (2 * √(starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
          starCosh₃ L₁ L₂ L₃)) := by
  rw [starTriangleK₂_eq_cycle, sinh_two_starTriangleK₁]
  obtain ⟨c0, c1, c2, c3⟩ := starCosh_cycle L₁ L₂ L₃
  rw [c0, c1, c2, c3]; congr 3; ring

/-- Hyperbolic sine of $2 K_3$. -/
theorem sinh_two_starTriangleK₃ (L₁ L₂ L₃ : ℝ) :
    Real.sinh (2 * starTriangleK₃ L₁ L₂ L₃) = Real.sinh (2 * L₁) * Real.sinh (2 * L₂) /
        (2 * √(starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
          starCosh₃ L₁ L₂ L₃)) := by
  rw [starTriangleK₃_eq_cycle, sinh_two_starTriangleK₁]
  obtain ⟨c0, c1, c2, c3⟩ := starCosh_cycle2 L₁ L₂ L₃
  rw [c0, c1, c2, c3]; congr 3; ring

/-- Hyperbolic cosine of $2 K_1$:
$\cosh(2 K_1) = \frac{\cosh(2 L_1) + \cosh(2 L_2)\cosh(2 L_3)}{2 \sqrt{c_0 c_1 c_2 c_3}}$. -/
theorem cosh_two_starTriangleK₁ (L₁ L₂ L₃ : ℝ) :
    Real.cosh (2 * starTriangleK₁ L₁ L₂ L₃) =
      (Real.cosh (2 * L₁) + Real.cosh (2 * L₂) * Real.cosh (2 * L₃)) /
        (2 * √(starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
          starCosh₃ L₁ L₂ L₃)) := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  rw [starTriangleK₁_def, show 2 * ((1 / 4 : ℝ) * Real.log _) = (1 / 2 : ℝ) * Real.log _ by ring,
    cosh_half_log_div (mul_pos h0 h1) (mul_pos h2 h3), starCosh_prod_add]
  congr 3; ring

/-- Hyperbolic cosine of $2 K_2$. -/
theorem cosh_two_starTriangleK₂ (L₁ L₂ L₃ : ℝ) :
    Real.cosh (2 * starTriangleK₂ L₁ L₂ L₃) =
      (Real.cosh (2 * L₂) + Real.cosh (2 * L₃) * Real.cosh (2 * L₁)) /
        (2 * √(starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
          starCosh₃ L₁ L₂ L₃)) := by
  rw [starTriangleK₂_eq_cycle, cosh_two_starTriangleK₁]
  obtain ⟨c0, c1, c2, c3⟩ := starCosh_cycle L₁ L₂ L₃
  rw [c0, c1, c2, c3]; congr 3; ring

/-- Hyperbolic cosine of $2 K_3$. -/
theorem cosh_two_starTriangleK₃ (L₁ L₂ L₃ : ℝ) :
    Real.cosh (2 * starTriangleK₃ L₁ L₂ L₃) =
      (Real.cosh (2 * L₃) + Real.cosh (2 * L₁) * Real.cosh (2 * L₂)) /
        (2 * √(starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
          starCosh₃ L₁ L₂ L₃)) := by
  rw [starTriangleK₃_eq_cycle, cosh_two_starTriangleK₁]
  obtain ⟨c0, c1, c2, c3⟩ := starCosh_cycle2 L₁ L₂ L₃
  rw [c0, c1, c2, c3]; congr 3; ring

/-- The Baxter–Enting star-triangle modulus
$k = \frac{2\sqrt{c_0 c_1 c_2 c_3}}{\sinh(2 L_1)\sinh(2 L_2)\sinh(2 L_3)}$, satisfying
$\sinh(2 K_r)\sinh(2 L_r) = k^{-1}$ for $r \in \{1, 2, 3\}$. -/
noncomputable def starTriangleModulus (L₁ L₂ L₃ : ℝ) : ℝ :=
  2 * √(starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
    starCosh₃ L₁ L₂ L₃) / (Real.sinh (2 * L₁) * Real.sinh (2 * L₂) * Real.sinh (2 * L₃))

/-- Definitional unfolding of `starTriangleModulus`. -/
theorem starTriangleModulus_def (L₁ L₂ L₃ : ℝ) :
    starTriangleModulus L₁ L₂ L₃ =
      2 * √(starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
        starCosh₃ L₁ L₂ L₃) /
        (Real.sinh (2 * L₁) * Real.sinh (2 * L₂) * Real.sinh (2 * L₃)) := by rfl

/-- Direction-independent modulus relation $\sinh(2 K_1)\sinh(2 L_1) = k^{-1}$ ($L_r \ne 0$). -/
theorem sinh_two_starTriangleK₁_mul_sinh_two_L₁ {L₁ L₂ L₃ : ℝ} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0)
    (h₃ : L₃ ≠ 0) : Real.sinh (2 * starTriangleK₁ L₁ L₂ L₃) * Real.sinh (2 * L₁) =
      (starTriangleModulus L₁ L₂ L₃)⁻¹ := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  have hP := mul_pos (mul_pos (mul_pos h0 h1) h2) h3
  rw [sinh_two_starTriangleK₁, starTriangleModulus_def]
  field_simp [sinh_two_ne_zero h₁, sinh_two_ne_zero h₂, sinh_two_ne_zero h₃,
    (Real.sqrt_pos.mpr hP).ne']

/-- Direction-independent modulus relation $\sinh(2 K_2)\sinh(2 L_2) = k^{-1}$ ($L_r \ne 0$). -/
theorem sinh_two_starTriangleK₂_mul_sinh_two_L₂ {L₁ L₂ L₃ : ℝ} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0)
    (h₃ : L₃ ≠ 0) : Real.sinh (2 * starTriangleK₂ L₁ L₂ L₃) * Real.sinh (2 * L₂) =
      (starTriangleModulus L₁ L₂ L₃)⁻¹ := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  have hP := mul_pos (mul_pos (mul_pos h0 h1) h2) h3
  rw [sinh_two_starTriangleK₂, starTriangleModulus_def]
  field_simp [sinh_two_ne_zero h₁, sinh_two_ne_zero h₂, sinh_two_ne_zero h₃,
    (Real.sqrt_pos.mpr hP).ne']

/-- Direction-independent modulus relation $\sinh(2 K_3)\sinh(2 L_3) = k^{-1}$ ($L_r \ne 0$). -/
theorem sinh_two_starTriangleK₃_mul_sinh_two_L₃ {L₁ L₂ L₃ : ℝ} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0)
    (h₃ : L₃ ≠ 0) : Real.sinh (2 * starTriangleK₃ L₁ L₂ L₃) * Real.sinh (2 * L₃) =
      (starTriangleModulus L₁ L₂ L₃)⁻¹ := by
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  have hP := mul_pos (mul_pos (mul_pos h0 h1) h2) h3
  rw [sinh_two_starTriangleK₃, starTriangleModulus_def]
  field_simp [sinh_two_ne_zero h₁, sinh_two_ne_zero h₂, sinh_two_ne_zero h₃,
    (Real.sqrt_pos.mpr hP).ne']

/-- Relation $R^2 = 2 k \sinh(2 L_1) \sinh(2 L_2) \sinh(2 L_3)$ for nonzero couplings. -/
theorem starTriangleR_sq_eq_modulus {L₁ L₂ L₃ : ℝ} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0) (h₃ : L₃ ≠ 0) :
    starTriangleR L₁ L₂ L₃ ^ 2 = 2 * starTriangleModulus L₁ L₂ L₃ *
        Real.sinh (2 * L₁) * Real.sinh (2 * L₂) * Real.sinh (2 * L₃) := by
  rw [starTriangleR_sq, starTriangleModulus_def]
  field_simp [sinh_two_ne_zero h₁, sinh_two_ne_zero h₂, sinh_two_ne_zero h₃]
  ring

/-- Dual hyperbolic expression $w = \frac{\sinh(2 K_1)\sinh(2 K_2)}{\sinh(2 L_3)}$ for
$L_3 \ne 0$. -/
theorem starW_eq_sinh_K {L₁ L₂ L₃ : ℝ} (h₃ : L₃ ≠ 0) :
    starW L₁ L₂ L₃ =
      Real.sinh (2 * starTriangleK₁ L₁ L₂ L₃) * Real.sinh (2 * starTriangleK₂ L₁ L₂ L₃) /
        Real.sinh (2 * L₃) := by
  obtain ⟨h0, h1, h2, h3'⟩ := starCosh_pos L₁ L₂ L₃
  have hP : 0 < starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
      starCosh₃ L₁ L₂ L₃ := by positivity
  rw [starW_eq_sinh_div, sinh_two_starTriangleK₁, sinh_two_starTriangleK₂]
  field_simp [sinh_two_ne_zero h₃, hP.ne', (Real.sqrt_pos.mpr hP).ne']
  rw [Real.sq_sqrt hP.le]; ring

/-- Cotangent ratio $w_1 = w \coth(2 K_1)$ for $L_2, L_3 \ne 0$. -/
theorem starW₁_eq_mul_coth {L₁ L₂ L₃ : ℝ} (h₂ : L₂ ≠ 0) (h₃ : L₃ ≠ 0) :
    starW₁ L₁ L₂ L₃ = starW L₁ L₂ L₃ *
        (Real.cosh (2 * starTriangleK₁ L₁ L₂ L₃) / Real.sinh (2 * starTriangleK₁ L₁ L₂ L₃)) := by
  obtain ⟨h0, h1, h2', h3'⟩ := starCosh_pos L₁ L₂ L₃
  have hP : 0 < starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
      starCosh₃ L₁ L₂ L₃ := by positivity
  rw [starW₁_eq_sinh_div, starW_eq_sinh_div, cosh_two_starTriangleK₁, sinh_two_starTriangleK₁]
  field_simp [sinh_two_ne_zero h₂, sinh_two_ne_zero h₃, hP.ne', (Real.sqrt_pos.mpr hP).ne']

/-- Cotangent ratio $w_2 = w \coth(2 K_2)$ for $L_1, L_3 \ne 0$. -/
theorem starW₂_eq_mul_coth {L₁ L₂ L₃ : ℝ} (h₁ : L₁ ≠ 0) (h₃ : L₃ ≠ 0) :
    starW₂ L₁ L₂ L₃ = starW L₁ L₂ L₃ *
        (Real.cosh (2 * starTriangleK₂ L₁ L₂ L₃) / Real.sinh (2 * starTriangleK₂ L₁ L₂ L₃)) := by
  obtain ⟨hw, hw2, _⟩ := starW_cycle L₁ L₂ L₃
  rw [← hw2, ← hw, starTriangleK₂_eq_cycle]
  exact starW₁_eq_mul_coth h₃ h₁

/-- Cotangent ratio $w_3 = w \coth(2 K_3)$ for $L_1, L_2 \ne 0$. -/
theorem starW₃_eq_mul_coth {L₁ L₂ L₃ : ℝ} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0) :
    starW₃ L₁ L₂ L₃ = starW L₁ L₂ L₃ *
        (Real.cosh (2 * starTriangleK₃ L₁ L₂ L₃) / Real.sinh (2 * starTriangleK₃ L₁ L₂ L₃)) := by
  obtain ⟨_, _, hw3⟩ := starW_cycle L₁ L₂ L₃
  rw [← hw3, (starW_cycle L₃ L₁ L₂).1, starTriangleK₃_eq_cycle]
  exact starW₁_eq_mul_coth h₁ h₂

private lemma sum_erase_eq_subtype {V : Type*} [Fintype V] [DecidableEq V] (l : V)
    (f : V → ℝ) : ∑ u ∈ Finset.univ.erase l, f u = ∑ u : {v : V // v ≠ l}, f u.1 :=
  Finset.sum_bij (fun u hu ↦ ⟨u, (Finset.mem_erase.mp hu).1⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun u _ ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma isingBoltzmannWeight_star_factor {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (h : V → ℝ) (i j k l : V) (L₁ L₂ L₃ : ℝ)
    (hJsymm : ∀ v : V, J v l = J l v) (hlh : h l = 0)
    (hi : i ≠ l) (hj : j ≠ l) (hk : k ≠ l)
    (hstar : ∀ v : V, v ≠ l →
      J l v = (if v = i then L₁ else 0) + (if v = j then L₂ else 0) +
        (if v = k then L₃ else 0))
    (ω' : {v : V // v ≠ l} → Bool) (δ : Bool) :
    isingBoltzmannWeight 1 J h (fun v ↦ if hv : v = l then δ else ω' ⟨v, hv⟩) =
      Real.exp ((1 / 2 : ℝ) * (J l l +
          ∑ u : {v : V // v ≠ l}, ∑ v : {v : V // v ≠ l},
            J u.1 v.1 * isingSpin (ω' u) * isingSpin (ω' v)) +
        ∑ u : {v : V // v ≠ l}, h u.1 * isingSpin (ω' u)) *
      Real.exp (isingSpin δ *
        (L₁ * isingSpin (ω' ⟨i, hi⟩) + L₂ * isingSpin (ω' ⟨j, hj⟩) +
          L₃ * isingSpin (ω' ⟨k, hk⟩))) := by
  let ω : V → Bool := fun v ↦ if hv : v = l then δ else ω' ⟨v, hv⟩
  rw [isingBoltzmannWeight_def, isingHamiltonian_def, ← Real.exp_add]
  congr 1
  have hfield : ∑ u : V, h u * isingSpin (ω u) =
      ∑ u : {v : V // v ≠ l}, h u.1 * isingSpin (ω' u) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l), hlh, zero_mul, add_zero,
      sum_erase_eq_subtype]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [ω, u.2]
  have hsplitRow : ∀ u : V,
      (∑ v : V, J u v * isingSpin (ω u) * isingSpin (ω v)) =
      J u l * isingSpin (ω u) * isingSpin δ +
        ∑ v : {v : V // v ≠ l}, J u v.1 * isingSpin (ω u) * isingSpin (ω' v) := fun u ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), sum_erase_eq_subtype]
    congr 1
    · simp [ω]
    · exact Finset.sum_congr rfl fun v _ ↦ by simp [ω, v.2]
  have hrowL : (∑ v : {v : V // v ≠ l}, J l v.1 * isingSpin (ω l) * isingSpin (ω' v)) =
      isingSpin δ * (L₁ * isingSpin (ω' ⟨i, hi⟩) + L₂ * isingSpin (ω' ⟨j, hj⟩) +
        L₃ * isingSpin (ω' ⟨k, hk⟩)) := by
    simp only [ω, ↓reduceDIte]
    have hterm : ∀ v : {v : V // v ≠ l}, J l v.1 * isingSpin δ * isingSpin (ω' v) =
        isingSpin δ * ((if v = ⟨i, hi⟩ then L₁ * isingSpin (ω' v) else 0) +
          (if v = ⟨j, hj⟩ then L₂ * isingSpin (ω' v) else 0) +
          (if v = ⟨k, hk⟩ then L₃ * isingSpin (ω' v) else 0)) := fun v ↦ by
      rw [hstar v.1 v.2]
      simp only [show (v.1 = i) ↔ (v = ⟨i, hi⟩) by simp [Subtype.ext_iff],
        show (v.1 = j) ↔ (v = ⟨j, hj⟩) by simp [Subtype.ext_iff],
        show (v.1 = k) ↔ (v = ⟨k, hk⟩) by simp [Subtype.ext_iff]]
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdouble : (∑ u : V, ∑ v : V, J u v * isingSpin (ω u) * isingSpin (ω v)) =
      J l l + 2 * (isingSpin δ * (L₁ * isingSpin (ω' ⟨i, hi⟩) + L₂ * isingSpin (ω' ⟨j, hj⟩) +
        L₃ * isingSpin (ω' ⟨k, hk⟩))) +
      ∑ u : {v : V // v ≠ l}, ∑ v : {v : V // v ≠ l},
        J u.1 v.1 * isingSpin (ω' u) * isingSpin (ω' v) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    simp_rw [hsplitRow]
    rw [Finset.sum_add_distrib, sum_erase_eq_subtype, sum_erase_eq_subtype]
    have hdiag : J l l * isingSpin (ω l) * isingSpin δ = J l l := by
      simp only [ω, ↓reduceDIte, mul_assoc, isingSpin_mul_self, mul_one]
    have hcolL : (∑ u : {v : V // v ≠ l}, J u.1 l * isingSpin (ω u.1) * isingSpin δ) =
        isingSpin δ * (L₁ * isingSpin (ω' ⟨i, hi⟩) + L₂ * isingSpin (ω' ⟨j, hj⟩) +
          L₃ * isingSpin (ω' ⟨k, hk⟩)) := by
      rw [← hrowL]
      exact Finset.sum_congr rfl fun u _ ↦ by simp only [ω, u.2, ↓reduceDIte, hJsymm u.1]; ring
    have hrest : (∑ u : {v : V // v ≠ l}, ∑ v : {v : V // v ≠ l},
          J u.1 v.1 * isingSpin (ω u.1) * isingSpin (ω' v)) =
        ∑ u : {v : V // v ≠ l}, ∑ v : {v : V // v ≠ l},
          J u.1 v.1 * isingSpin (ω' u) * isingSpin (ω' v) :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by simp [ω, u.2]
    rw [hdiag, hrowL, hcolL, hrest]; ring
  rw [hfield, hdouble]; ring

/-- **Baxter–Enting local star correlation identity**: on any finite Ising model on `V` with
symmetric coupling matrix `J`, inverse temperature $\beta = 1$, and external field `h` vanishing
at a star center `l` whose only nonzero off-diagonal couplings are `(L₁, L₂, L₃)` to
`(i, j, k)` (with `i, j, k ≠ l`), the Gibbs expectations satisfy
$$\langle \sigma_k \sigma_l \rangle = w_1 \langle \sigma_i \sigma_k \rangle +
  w_2 \langle \sigma_j \sigma_k \rangle + w_3 - w \langle \sigma_i \sigma_j \rangle.$$ -/
theorem baxter_enting_local_correlation {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (h : V → ℝ) (i j k l : V) (L₁ L₂ L₃ : ℝ)
    (hJsymm : ∀ v : V, J v l = J l v) (hlh : h l = 0)
    (hi : i ≠ l) (hj : j ≠ l) (hk : k ≠ l)
    (hstar : ∀ v : V, v ≠ l →
      J l v = (if v = i then L₁ else 0) + (if v = j then L₂ else 0) +
        (if v = k then L₃ else 0)) :
    isingExpect 1 J h (fun ω ↦ isingSpin (ω k) * isingSpin (ω l)) =
      starW₁ L₁ L₂ L₃ * isingExpect 1 J h (fun ω ↦ isingSpin (ω i) * isingSpin (ω k)) +
        starW₂ L₁ L₂ L₃ * isingExpect 1 J h (fun ω ↦ isingSpin (ω j) * isingSpin (ω k)) +
        starW₃ L₁ L₂ L₃ -
        starW L₁ L₂ L₃ * isingExpect 1 J h (fun ω ↦ isingSpin (ω i) * isingSpin (ω j)) := by
  classical
  have hZpos : isingPartition 1 J h ≠ 0 := (isingPartition_pos 1 J h).ne'
  simp only [isingExpect_eq_sum]
  have hfin : @Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)) = Finset.univ := by ext ω; simp
  rw [hfin]
  have hZeq : isingPartition 1 J h = ∑ ω : V → Bool, isingBoltzmannWeight 1 J h ω := by
    rw [isingPartition_def, hfin]
  let rhsObs : (V → Bool) → ℝ := fun ω ↦
    starW₁ L₁ L₂ L₃ * (isingSpin (ω i) * isingSpin (ω k)) +
      starW₂ L₁ L₂ L₃ * (isingSpin (ω j) * isingSpin (ω k)) +
      starW₃ L₁ L₂ L₃ - starW L₁ L₂ L₃ * (isingSpin (ω i) * isingSpin (ω j))
  have hrhs_eq :
      starW₁ L₁ L₂ L₃ * ((∑ ω : V → Bool, isingBoltzmannWeight 1 J h ω *
        (isingSpin (ω i) * isingSpin (ω k))) / isingPartition 1 J h) +
      starW₂ L₁ L₂ L₃ * ((∑ ω : V → Bool, isingBoltzmannWeight 1 J h ω *
        (isingSpin (ω j) * isingSpin (ω k))) / isingPartition 1 J h) +
      starW₃ L₁ L₂ L₃ -
      starW L₁ L₂ L₃ * ((∑ ω : V → Bool, isingBoltzmannWeight 1 J h ω *
        (isingSpin (ω i) * isingSpin (ω j))) / isingPartition 1 J h) =
      (∑ ω : V → Bool, isingBoltzmannWeight 1 J h ω * rhsObs ω) / isingPartition 1 J h := by
    field_simp [hZpos]; rw [hZeq]
    simp only [rhsObs, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
      exact Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [hrhs_eq]; congr 1
  let splitEquiv : (({v : V // v ≠ l} → Bool) × Bool) ≃ (V → Bool) :=
    { toFun := fun p v ↦ if hv : v = l then p.2 else p.1 ⟨v, hv⟩
      invFun := fun ω ↦ (fun u ↦ ω u.1, ω l)
      left_inv := fun ⟨ω', δ⟩ ↦ Prod.ext (funext fun u ↦ by simp [u.2]) (by simp)
      right_inv := fun ω ↦ by funext v; by_cases hv : v = l <;> simp [hv] }
  rw [← Fintype.sum_equiv splitEquiv (fun p ↦ isingBoltzmannWeight 1 J h (splitEquiv p) *
      (isingSpin (splitEquiv p k) * isingSpin (splitEquiv p l))) _ (fun _ ↦ rfl),
    ← Fintype.sum_equiv splitEquiv (fun p ↦ isingBoltzmannWeight 1 J h (splitEquiv p) *
      rhsObs (splitEquiv p)) _ (fun _ ↦ rfl)]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  set α := ω' ⟨i, hi⟩; set β := ω' ⟨j, hj⟩; set γ := ω' ⟨k, hk⟩
  set Rω := Real.exp ((1 / 2 : ℝ) * (J l l +
      ∑ u : {v : V // v ≠ l}, ∑ v : {v : V // v ≠ l},
        J u.1 v.1 * isingSpin (ω' u) * isingSpin (ω' v)) +
    ∑ u : {v : V // v ≠ l}, h u.1 * isingSpin (ω' u))
  set Cω := starW₁ L₁ L₂ L₃ * (isingSpin α * isingSpin γ) +
    starW₂ L₁ L₂ L₃ * (isingSpin β * isingSpin γ) +
    starW₃ L₁ L₂ L₃ - starW L₁ L₂ L₃ * (isingSpin α * isingSpin β)
  have hfac : ∀ δ : Bool, isingBoltzmannWeight 1 J h (splitEquiv (ω', δ)) =
      Rω * Real.exp (isingSpin δ * (L₁ * isingSpin α + L₂ * isingSpin β + L₃ * isingSpin γ)) :=
    fun δ ↦ isingBoltzmannWeight_star_factor J h i j k l L₁ L₂ L₃ hJsymm hlh hi hj hk hstar ω' δ
  have hEval : ∀ δ : Bool, splitEquiv (ω', δ) i = α ∧ splitEquiv (ω', δ) j = β ∧
      splitEquiv (ω', δ) k = γ ∧ splitEquiv (ω', δ) l = δ := fun δ ↦ by
    simp [splitEquiv, hi, hj, hk, α, β, γ]
  have hL : (∑ δ : Bool, isingBoltzmannWeight 1 J h (splitEquiv (ω', δ)) *
      (isingSpin (splitEquiv (ω', δ) k) * isingSpin (splitEquiv (ω', δ) l))) =
      Rω * starWeight L₁ L₂ L₃ α β γ * Cω := by
    have hsw : starWeight L₁ L₂ L₃ α β γ ≠ 0 := (starWeight_pos L₁ L₂ L₃ α β γ).ne'
    have hterm : ∀ δ : Bool, isingBoltzmannWeight 1 J h (splitEquiv (ω', δ)) *
        (isingSpin (splitEquiv (ω', δ) k) * isingSpin (splitEquiv (ω', δ) l)) =
        Rω * starWeight L₁ L₂ L₃ α β γ *
          (starCondProb L₁ L₂ L₃ α β γ δ * (isingSpin γ * isingSpin δ)) := fun δ ↦ by
      obtain ⟨_, _, hk', hl'⟩ := hEval δ
      rw [hk', hl', hfac δ, starCondProb_def]; field_simp [hsw]
    simp_rw [hterm, ← Finset.mul_sum, starCondProb_eq_linear, Fintype.sum_bool,
      isingSpin_true, isingSpin_false]
    congr 1; dsimp only [Cω]
    linear_combination
      (starW₃ L₁ L₂ L₃ - starW L₁ L₂ L₃ * (isingSpin α * isingSpin β)) * isingSpin_mul_self γ
  have hR : (∑ δ : Bool, isingBoltzmannWeight 1 J h (splitEquiv (ω', δ)) *
      rhsObs (splitEquiv (ω', δ))) = Rω * starWeight L₁ L₂ L₃ α β γ * Cω := by
    have hterm : ∀ δ : Bool, isingBoltzmannWeight 1 J h (splitEquiv (ω', δ)) *
        rhsObs (splitEquiv (ω', δ)) =
        (Rω * Real.exp (isingSpin δ *
          (L₁ * isingSpin α + L₂ * isingSpin β + L₃ * isingSpin γ))) * Cω := fun δ ↦ by
      obtain ⟨hi', hj', hk', _⟩ := hEval δ
      simp only [rhsObs, hi', hj', hk', hfac δ, Cω]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, starWeight_def]
  rw [hL, hR]

/-! ### 3. Correlation Symmetries, Repaired Hyperbolic Identity, and Modulus Formula -/

/-- Nearest-neighbor horizontal two-spin correlation $g_{m,n}(K, L)$ on the $m \times n$ toroidal
square lattice at site `p`. -/
noncomputable def torusHorizCorr (m n : ℕ) (K L : ℝ) (p : Fin m × Fin n) : ℝ :=
  (∑ σ : Fin m × Fin n → Bool,
    isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2)) *
      Real.exp (K * ∑ q : Fin m × Fin n, isingSpin (σ q) * isingSpin (σ (q.1, finNext q.2)) +
        L * ∑ q : Fin m × Fin n, isingSpin (σ q) * isingSpin (σ (finNext q.1, q.2)))) /
    torusPartition m n K L

/-- Definitional unfolding of `torusHorizCorr`. -/
theorem torusHorizCorr_def (m n : ℕ) (K L : ℝ) (p : Fin m × Fin n) :
    torusHorizCorr m n K L p =
      (∑ σ : Fin m × Fin n → Bool,
        isingSpin (σ p) * isingSpin (σ (p.1, finNext p.2)) *
          Real.exp (K * ∑ q : Fin m × Fin n, isingSpin (σ q) * isingSpin (σ (q.1, finNext q.2)) +
            L * ∑ q : Fin m × Fin n, isingSpin (σ q) * isingSpin (σ (finNext q.1, q.2)))) /
        torusPartition m n K L := by rfl

private lemma even_finNext_parity {n : ℕ} (c : Fin (2 * n)) :
    decide ((finNext c).val % 2 = 0) = !decide (c.val % 2 = 0) := by
  have hiff : (finNext c).val % 2 = 0 ↔ ¬(c.val % 2 = 0) := by
    rw [finNext_val]
    have hc := c.isLt
    by_cases h : c.val + 1 < 2 * n
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show c.val + 1 = 2 * n by omega, Nat.mod_self]; omega
  by_cases h0 : c.val % 2 = 0
  · rw [decide_eq_true h0, Bool.not_true, decide_eq_false (mt hiff.mp (not_not.mpr h0))]
  · rw [decide_eq_false h0, Bool.not_false, decide_eq_true (hiff.mpr h0)]

private def flipAltCols (m n : ℕ) : (Fin (2 * m) × Fin (2 * n) → Bool) ≃
    (Fin (2 * m) × Fin (2 * n) → Bool) where
  toFun σ p := if decide (p.2.val % 2 = 0) then σ p else !(σ p)
  invFun σ p := if decide (p.2.val % 2 = 0) then σ p else !(σ p)
  left_inv σ := by funext p; dsimp only; split_ifs <;> simp
  right_inv σ := by funext p; dsimp only; split_ifs <;> simp

private def flipAltRows (m n : ℕ) : (Fin (2 * m) × Fin (2 * n) → Bool) ≃
    (Fin (2 * m) × Fin (2 * n) → Bool) where
  toFun σ p := if decide (p.1.val % 2 = 0) then σ p else !(σ p)
  invFun σ p := if decide (p.1.val % 2 = 0) then σ p else !(σ p)
  left_inv σ := by funext p; dsimp only; split_ifs <;> simp
  right_inv σ := by funext p; dsimp only; split_ifs <;> simp

private lemma isingSpin_flipAltCols (m n : ℕ) (σ : Fin (2 * m) × Fin (2 * n) → Bool)
    (p : Fin (2 * m) × Fin (2 * n)) :
    isingSpin (flipAltCols m n σ p) = isingSpin (decide (p.2.val % 2 = 0)) * isingSpin (σ p) := by
  simp only [flipAltCols, Equiv.coe_fn_mk]
  cases h : decide (p.2.val % 2 = 0) <;> simp

private lemma isingSpin_flipAltRows (m n : ℕ) (σ : Fin (2 * m) × Fin (2 * n) → Bool)
    (p : Fin (2 * m) × Fin (2 * n)) :
    isingSpin (flipAltRows m n σ p) = isingSpin (decide (p.1.val % 2 = 0)) * isingSpin (σ p) := by
  simp only [flipAltRows, Equiv.coe_fn_mk]
  cases h : decide (p.1.val % 2 = 0) <;> simp

private lemma flipAltCols_bond (m n : ℕ) (σ : Fin (2 * m) × Fin (2 * n) → Bool)
    (q : Fin (2 * m) × Fin (2 * n)) :
    isingSpin (flipAltCols m n σ q) * isingSpin (flipAltCols m n σ (q.1, finNext q.2)) =
      -(isingSpin (σ q) * isingSpin (σ (q.1, finNext q.2))) ∧
    isingSpin (flipAltCols m n σ q) * isingSpin (flipAltCols m n σ (finNext q.1, q.2)) =
      isingSpin (σ q) * isingSpin (σ (finNext q.1, q.2)) := by
  refine ⟨?_, ?_⟩
  · rw [isingSpin_flipAltCols, isingSpin_flipAltCols, even_finNext_parity, isingSpin_not]
    linear_combination -(isingSpin (σ q) * isingSpin (σ (q.1, finNext q.2))) *
      isingSpin_mul_self (decide (q.2.val % 2 = 0))
  · rw [isingSpin_flipAltCols, isingSpin_flipAltCols]; dsimp only
    linear_combination (isingSpin (σ q) * isingSpin (σ (finNext q.1, q.2))) *
      isingSpin_mul_self (decide (q.2.val % 2 = 0))

private lemma flipAltRows_bond (m n : ℕ) (σ : Fin (2 * m) × Fin (2 * n) → Bool)
    (q : Fin (2 * m) × Fin (2 * n)) :
    isingSpin (flipAltRows m n σ q) * isingSpin (flipAltRows m n σ (q.1, finNext q.2)) =
      isingSpin (σ q) * isingSpin (σ (q.1, finNext q.2)) ∧
    isingSpin (flipAltRows m n σ q) * isingSpin (flipAltRows m n σ (finNext q.1, q.2)) =
      -(isingSpin (σ q) * isingSpin (σ (finNext q.1, q.2))) := by
  refine ⟨?_, ?_⟩
  · rw [isingSpin_flipAltRows, isingSpin_flipAltRows]; dsimp only
    linear_combination (isingSpin (σ q) * isingSpin (σ (q.1, finNext q.2))) *
      isingSpin_mul_self (decide (q.1.val % 2 = 0))
  · rw [isingSpin_flipAltRows, isingSpin_flipAltRows, even_finNext_parity, isingSpin_not]
    linear_combination -(isingSpin (σ q) * isingSpin (σ (finNext q.1, q.2))) *
      isingSpin_mul_self (decide (q.1.val % 2 = 0))

/-- Negating the horizontal coupling leaves the partition function of an even $\times$ even torus
unchanged: $Z_{2m, 2n}(-K, L) = Z_{2m, 2n}(K, L)$. -/
theorem torusPartition_neg_left (m n : ℕ) (K L : ℝ) :
    torusPartition (2 * m) (2 * n) (-K) L = torusPartition (2 * m) (2 * n) K L := by
  rw [torusPartition_def, torusPartition_def]
  refine Fintype.sum_equiv (flipAltCols m n) _ _ fun σ ↦ ?_
  congr 1
  simp_rw [(flipAltCols_bond m n σ _).1, (flipAltCols_bond m n σ _).2, Finset.sum_neg_distrib]
  ring

/-- Negating the vertical coupling leaves the partition function of an even $\times$ even torus
unchanged: $Z_{2m, 2n}(K, -L) = Z_{2m, 2n}(K, L)$. -/
theorem torusPartition_neg_right (m n : ℕ) (K L : ℝ) :
    torusPartition (2 * m) (2 * n) K (-L) = torusPartition (2 * m) (2 * n) K L := by
  rw [torusPartition_def, torusPartition_def]
  refine Fintype.sum_equiv (flipAltRows m n) _ _ fun σ ↦ ?_
  congr 1
  simp_rw [(flipAltRows_bond m n σ _).1, (flipAltRows_bond m n σ _).2, Finset.sum_neg_distrib]
  ring

/-- Odd symmetry in the parallel coupling on an even $\times$ even torus:
$g(-K, L) = -g(K, L)$. -/
theorem torusHorizCorr_neg_left (m n : ℕ) (K L : ℝ) (p : Fin (2 * m) × Fin (2 * n)) :
    torusHorizCorr (2 * m) (2 * n) (-K) L p = -torusHorizCorr (2 * m) (2 * n) K L p := by
  rw [torusHorizCorr_def, torusHorizCorr_def, torusPartition_neg_left, ← neg_div,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Fintype.sum_equiv (flipAltCols m n) _ _ fun σ ↦ ?_
  simp_rw [(flipAltCols_bond m n σ _).1, (flipAltCols_bond m n σ _).2, Finset.sum_neg_distrib]
  rw [show K * -(∑ q : Fin (2 * m) × Fin (2 * n),
      isingSpin (σ q) * isingSpin (σ (q.1, finNext q.2))) =
    -K * ∑ q : Fin (2 * m) × Fin (2 * n),
      isingSpin (σ q) * isingSpin (σ (q.1, finNext q.2)) by ring]
  ring

/-- Even symmetry in the perpendicular coupling on an even $\times$ even torus:
$g(K, -L) = g(K, L)$. -/
theorem torusHorizCorr_neg_right (m n : ℕ) (K L : ℝ) (p : Fin (2 * m) × Fin (2 * n)) :
    torusHorizCorr (2 * m) (2 * n) K (-L) p = torusHorizCorr (2 * m) (2 * n) K L p := by
  rw [torusHorizCorr_def, torusHorizCorr_def, torusPartition_neg_right]
  congr 1
  refine Fintype.sum_equiv (flipAltRows m n) _ _ fun σ ↦ ?_
  simp_rw [(flipAltRows_bond m n σ _).1, (flipAltRows_bond m n σ _).2, Finset.sum_neg_distrib]
  rw [show L * -(∑ q : Fin (2 * m) × Fin (2 * n),
      isingSpin (σ q) * isingSpin (σ (finNext q.1, q.2))) =
    -L * ∑ q : Fin (2 * m) × Fin (2 * n),
      isingSpin (σ q) * isingSpin (σ (finNext q.1, q.2)) by ring]

/-- Combined coupling-sign symmetry on an even $\times$ even torus: $g(-K, -L) = -g(K, L)$. -/
theorem torusHorizCorr_neg_both (m n : ℕ) (K L : ℝ) (p : Fin (2 * m) × Fin (2 * n)) :
    torusHorizCorr (2 * m) (2 * n) (-K) (-L) p = -torusHorizCorr (2 * m) (2 * n) K L p := by
  rw [torusHorizCorr_neg_right, torusHorizCorr_neg_left]

private lemma four_mul_starCosh_prod (L₁ L₂ L₃ : ℝ) :
    4 * (starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃) =
    Real.cosh (2 * L₁) ^ 2 + Real.cosh (2 * L₂) ^ 2 + Real.cosh (2 * L₃) ^ 2 +
      2 * Real.cosh (2 * L₁) * Real.cosh (2 * L₂) * Real.cosh (2 * L₃) - 1 := by
  have h4 : 4 * (starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
      starCosh₃ L₁ L₂ L₃) =
      (starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ + starCosh₂ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃) ^ 2 -
      (starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ - starCosh₂ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃) ^ 2 := by
    ring
  rw [h4, starCosh_prod_add, starCosh_prod_sub, mul_pow,
    show Real.sinh (2 * L₂) ^ 2 = Real.cosh (2 * L₂) ^ 2 - 1 by
      linarith [Real.cosh_sq_sub_sinh_sq (2 * L₂)],
    show Real.sinh (2 * L₃) ^ 2 = Real.cosh (2 * L₃) ^ 2 - 1 by
      linarith [Real.cosh_sq_sub_sinh_sq (2 * L₃)]]
  ring

/-- **Hyperbolic star-triangle identity** (repaired from `\cos 2L_3` to `\cosh 2L_3`):
$$\cosh(2K_1)\cosh(2K_2)\sinh(2K_3) + \sinh(2K_1)\sinh(2K_2)\cosh(2K_3) =
  \sinh(2K_3)\cosh(2L_3).$$ -/
theorem starTriangle_cosh_sinh_identity (L₁ L₂ L₃ : ℝ) :
    let K₁ := starTriangleK₁ L₁ L₂ L₃
    let K₂ := starTriangleK₂ L₁ L₂ L₃
    let K₃ := starTriangleK₃ L₁ L₂ L₃
    Real.cosh (2 * K₁) * Real.cosh (2 * K₂) * Real.sinh (2 * K₃) +
      Real.sinh (2 * K₁) * Real.sinh (2 * K₂) * Real.cosh (2 * K₃) =
    Real.sinh (2 * K₃) * Real.cosh (2 * L₃) := by
  intro K₁ K₂ K₃
  obtain ⟨h0, h1, h2, h3⟩ := starCosh_pos L₁ L₂ L₃
  set P := starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ * starCosh₃ L₁ L₂ L₃
  have hP : 0 < P := by positivity
  have hr : √P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  rw [cosh_two_starTriangleK₁, cosh_two_starTriangleK₂, cosh_two_starTriangleK₃,
    sinh_two_starTriangleK₁, sinh_two_starTriangleK₂, sinh_two_starTriangleK₃]
  set C₁ := Real.cosh (2 * L₁); set C₂ := Real.cosh (2 * L₂); set C₃ := Real.cosh (2 * L₃)
  set S₁ := Real.sinh (2 * L₁); set S₂ := Real.sinh (2 * L₂); set S₃ := Real.sinh (2 * L₃)
  change ((C₁ + C₂ * C₃) / (2 * √P)) * ((C₂ + C₃ * C₁) / (2 * √P)) * (S₁ * S₂ / (2 * √P)) +
    (S₂ * S₃ / (2 * √P)) * (S₃ * S₁ / (2 * √P)) * ((C₃ + C₁ * C₂) / (2 * √P)) =
    (S₁ * S₂ / (2 * √P)) * C₃
  field_simp [hr]
  have h4P : 4 * P = C₁ ^ 2 + C₂ ^ 2 + C₃ ^ 2 + 2 * C₁ * C₂ * C₃ - 1 :=
    four_mul_starCosh_prod L₁ L₂ L₃
  rw [Real.sq_sqrt hP.le, show S₃ ^ 2 = C₃ ^ 2 - 1 by linarith [Real.cosh_sq_sub_sinh_sq (2 * L₃)]]
  linear_combination -(S₁ * S₂ * C₃) * h4P

/-- **Exact $\tanh$-modulus formula**: for $L_1, L_2, L_3 > 0$ with $v_r = \tanh K_r$,
$$k = \frac{(1 - v_1^2)(1 - v_2^2)(1 - v_3^2)}{4 \sqrt{(1 + v_1 v_2 v_3)(v_1 + v_2 v_3)
  (v_2 + v_1 v_3)(v_3 + v_1 v_2)}}.$$ -/
theorem starTriangleModulus_eq_tanh {L₁ L₂ L₃ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃) :
    let v₁ := Real.tanh (starTriangleK₁ L₁ L₂ L₃)
    let v₂ := Real.tanh (starTriangleK₂ L₁ L₂ L₃)
    let v₃ := Real.tanh (starTriangleK₃ L₁ L₂ L₃)
    starTriangleModulus L₁ L₂ L₃ = (1 - v₁ ^ 2) * (1 - v₂ ^ 2) * (1 - v₃ ^ 2) /
        (4 * √((1 + v₁ * v₂ * v₃) * (v₁ + v₂ * v₃) * (v₂ + v₁ * v₃) * (v₃ + v₁ * v₂))) := by
  intro v₁ v₂ v₃
  obtain ⟨hc0, hc1, hc2, hc3⟩ := starCosh_pos L₁ L₂ L₃
  have hsL1 : 0 < Real.sinh (2 * L₁) := sinh_pos_iff.mpr (by linarith)
  have hsL2 : 0 < Real.sinh (2 * L₂) := sinh_pos_iff.mpr (by linarith)
  have hsL3 : 0 < Real.sinh (2 * L₃) := sinh_pos_iff.mpr (by linarith)
  have hP : 0 < starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
      starCosh₃ L₁ L₂ L₃ := by positivity
  have hk_pos : 0 < starTriangleModulus L₁ L₂ L₃ := by rw [starTriangleModulus_def]; positivity
  have hDpos : 0 < 2 * √(starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
      starCosh₃ L₁ L₂ L₃) := mul_pos two_pos (Real.sqrt_pos.mpr hP)
  have hK1_pos : 0 < starTriangleK₁ L₁ L₂ L₃ := by
    linarith [sinh_pos_iff.mp
      ((sinh_two_starTriangleK₁ L₁ L₂ L₃).symm ▸ div_pos (mul_pos hsL2 hsL3) hDpos)]
  have hK2_pos : 0 < starTriangleK₂ L₁ L₂ L₃ := by
    linarith [sinh_pos_iff.mp
      ((sinh_two_starTriangleK₂ L₁ L₂ L₃).symm ▸ div_pos (mul_pos hsL3 hsL1) hDpos)]
  have hK3_pos : 0 < starTriangleK₃ L₁ L₂ L₃ := by
    linarith [sinh_pos_iff.mp
      ((sinh_two_starTriangleK₃ L₁ L₂ L₃).symm ▸ div_pos (mul_pos hsL1 hsL2) hDpos)]
  have hv1_pos : 0 < v₁ := tanh_pos_of_pos hK1_pos
  have hv2_pos : 0 < v₂ := tanh_pos_of_pos hK2_pos
  have hv3_pos : 0 < v₃ := tanh_pos_of_pos hK3_pos
  have h1v : ∀ x, 0 < 1 - Real.tanh x ^ 2 := fun x ↦ by nlinarith [abs_lt.mp (abs_tanh_lt_one x)]
  have h1v1 : 0 < 1 - v₁ ^ 2 := h1v _
  have h1v2 : 0 < 1 - v₂ ^ 2 := h1v _
  have h1v3 : 0 < 1 - v₃ ^ 2 := h1v _
  set Q := (1 + v₁ * v₂ * v₃) * (v₁ + v₂ * v₃) * (v₂ + v₁ * v₃) * (v₃ + v₁ * v₂)
  have hQ : 0 < Q := by positivity
  have hrhs_pos : 0 < (1 - v₁ ^ 2) * (1 - v₂ ^ 2) * (1 - v₃ ^ 2) / (4 * √Q) := by positivity
  have hinv_sq : (starTriangleModulus L₁ L₂ L₃)⁻¹ ^ 2 =
      16 * Q / ((1 - v₁ ^ 2) * (1 - v₂ ^ 2) * (1 - v₃ ^ 2)) ^ 2 := by
    rw [← sinh_two_starTriangleK₃_mul_sinh_two_L₃ h₁.ne' h₂.ne' h₃.ne']
    have hstep : (Real.sinh (2 * starTriangleK₃ L₁ L₂ L₃) * Real.sinh (2 * L₃)) ^ 2 =
        (Real.sinh (2 * starTriangleK₃ L₁ L₂ L₃) * Real.cosh (2 * L₃)) ^ 2 -
          Real.sinh (2 * starTriangleK₃ L₁ L₂ L₃) ^ 2 := by
      have hsq : Real.sinh (2 * L₃) ^ 2 = Real.cosh (2 * L₃) ^ 2 - 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (2 * L₃)]
      calc
        _ = Real.sinh (2 * starTriangleK₃ L₁ L₂ L₃) ^ 2 * Real.sinh (2 * L₃) ^ 2 := by ring
        _ = Real.sinh (2 * starTriangleK₃ L₁ L₂ L₃) ^ 2 * (Real.cosh (2 * L₃) ^ 2 - 1) := by
              rw [hsq]
        _ = _ := by ring
    rw [hstep, ← starTriangle_cosh_sinh_identity L₁ L₂ L₃,
      cosh_two_eq_tanh, cosh_two_eq_tanh, cosh_two_eq_tanh,
      sinh_two_eq_tanh, sinh_two_eq_tanh, sinh_two_eq_tanh]
    change (((1 + v₁ ^ 2) / (1 - v₁ ^ 2)) * ((1 + v₂ ^ 2) / (1 - v₂ ^ 2)) *
        (2 * v₃ / (1 - v₃ ^ 2)) +
      (2 * v₁ / (1 - v₁ ^ 2)) * (2 * v₂ / (1 - v₂ ^ 2)) * ((1 + v₃ ^ 2) / (1 - v₃ ^ 2))) ^ 2 -
      (2 * v₃ / (1 - v₃ ^ 2)) ^ 2 = 16 * Q / ((1 - v₁ ^ 2) * (1 - v₂ ^ 2) * (1 - v₃ ^ 2)) ^ 2
    field_simp [h1v1.ne', h1v2.ne', h1v3.ne']; dsimp only [Q]; ring
  have hsq_eq : starTriangleModulus L₁ L₂ L₃ ^ 2 =
      ((1 - v₁ ^ 2) * (1 - v₂ ^ 2) * (1 - v₃ ^ 2) / (4 * √Q)) ^ 2 := by
    rw [div_pow, mul_pow (4 : ℝ) √Q, Real.sq_sqrt hQ.le]
    have h1 := congrArg Inv.inv hinv_sq
    rw [inv_pow, inv_inv, inv_div] at h1
    simpa [show (4 : ℝ) ^ 2 = 16 by norm_num] using h1
  nlinarith [hk_pos, hrhs_pos]

/-- Algebraic reduction of the Baxter–Enting local correlation functional equation:
if $f$ satisfies the star-triangle correlation relation
$\coth(2 L_3) f(L_3) = w_1 \coth(2 K_2) f(K_2) + w_2 \coth(2 K_1) f(K_1) + w_3 -
w \coth(2 K_3) f(K_3)$, then
$$f(K_1) + f(K_2) + f(K_3) - 1 =
  \frac{\cosh(2 L_3)}{\cosh(2 K_1)\cosh(2 K_2)}\bigl(f(K_3) + f(L_3) - 1\bigr).$$ -/
theorem baxter_enting_functional_eq {L₁ L₂ L₃ : ℝ} (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0) (h₃ : L₃ ≠ 0)
    (f : ℝ → ℝ)
    (hcorr :
      let K₁ := starTriangleK₁ L₁ L₂ L₃
      let K₂ := starTriangleK₂ L₁ L₂ L₃
      let K₃ := starTriangleK₃ L₁ L₂ L₃
      (Real.cosh (2 * L₃) / Real.sinh (2 * L₃)) * f L₃ =
        starW₁ L₁ L₂ L₃ * (Real.cosh (2 * K₂) / Real.sinh (2 * K₂)) * f K₂ +
        starW₂ L₁ L₂ L₃ * (Real.cosh (2 * K₁) / Real.sinh (2 * K₁)) * f K₁ +
        starW₃ L₁ L₂ L₃ -
        starW L₁ L₂ L₃ * (Real.cosh (2 * K₃) / Real.sinh (2 * K₃)) * f K₃) :
    let K₁ := starTriangleK₁ L₁ L₂ L₃
    let K₂ := starTriangleK₂ L₁ L₂ L₃
    let K₃ := starTriangleK₃ L₁ L₂ L₃
    f K₁ + f K₂ + f K₃ - 1 = (Real.cosh (2 * L₃) / (Real.cosh (2 * K₁) * Real.cosh (2 * K₂))) *
        (f K₃ + f L₃ - 1) := by
  intro K₁ K₂ K₃
  have hsL1 := sinh_two_ne_zero h₁; have hsL2 := sinh_two_ne_zero h₂
  have hsL3 := sinh_two_ne_zero h₃
  obtain ⟨hc0, hc1, hc2, hc3⟩ := starCosh_pos L₁ L₂ L₃
  have hP : 0 < starCosh₀ L₁ L₂ L₃ * starCosh₁ L₁ L₂ L₃ * starCosh₂ L₁ L₂ L₃ *
      starCosh₃ L₁ L₂ L₃ := by positivity
  have hsK1 : Real.sinh (2 * K₁) ≠ 0 := by
    rw [show K₁ = starTriangleK₁ L₁ L₂ L₃ from rfl, sinh_two_starTriangleK₁]
    exact div_ne_zero (mul_ne_zero hsL2 hsL3) (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hP).ne')
  have hsK2 : Real.sinh (2 * K₂) ≠ 0 := by
    rw [show K₂ = starTriangleK₂ L₁ L₂ L₃ from rfl, sinh_two_starTriangleK₂]
    exact div_ne_zero (mul_ne_zero hsL3 hsL1) (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hP).ne')
  have hsK3 : Real.sinh (2 * K₃) ≠ 0 := by
    rw [show K₃ = starTriangleK₃ L₁ L₂ L₃ from rfl, sinh_two_starTriangleK₃]
    exact div_ne_zero (mul_ne_zero hsL1 hsL2) (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hP).ne')
  have hcK1 : Real.cosh (2 * K₁) ≠ 0 := (Real.cosh_pos _).ne'
  have hcK2 : Real.cosh (2 * K₂) ≠ 0 := (Real.cosh_pos _).ne'
  have hid := starTriangle_cosh_sinh_identity L₁ L₂ L₃
  dsimp only at hcorr hid
  rw [starW₁_eq_mul_coth h₂ h₃, starW₂_eq_mul_coth h₁ h₃, starW₃_eq_mul_coth h₁ h₂,
    starW_eq_sinh_K h₃] at hcorr
  change (Real.cosh (2 * L₃) / Real.sinh (2 * L₃)) * f L₃ =
    (Real.sinh (2 * K₁) * Real.sinh (2 * K₂) / Real.sinh (2 * L₃) *
      (Real.cosh (2 * K₁) / Real.sinh (2 * K₁))) * (Real.cosh (2 * K₂) / Real.sinh (2 * K₂)) *
      f K₂ +
    (Real.sinh (2 * K₁) * Real.sinh (2 * K₂) / Real.sinh (2 * L₃) *
      (Real.cosh (2 * K₂) / Real.sinh (2 * K₂))) * (Real.cosh (2 * K₁) / Real.sinh (2 * K₁)) *
      f K₁ +
    Real.sinh (2 * K₁) * Real.sinh (2 * K₂) / Real.sinh (2 * L₃) *
      (Real.cosh (2 * K₃) / Real.sinh (2 * K₃)) -
    Real.sinh (2 * K₁) * Real.sinh (2 * K₂) / Real.sinh (2 * L₃) *
      (Real.cosh (2 * K₃) / Real.sinh (2 * K₃)) * f K₃ at hcorr
  field_simp [hsL3, hsK1, hsK2, hsK3, hcK1, hcK2] at hcorr ⊢
  suffices hmul :
      Real.cosh (2 * K₁) * Real.cosh (2 * K₂) * (f K₁ + f K₂ + f K₃ - 1) * Real.sinh (2 * K₃) =
      Real.cosh (2 * L₃) * (f K₃ + f L₃ - 1) * Real.sinh (2 * K₃) from
    mul_right_cancel₀ hsK3 hmul
  linear_combination -hcorr + (f K₃ - 1) * hid

end Papers.arxiv_2504_09661
