module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Choudhary, Sven Leyffer, Dominic
   Yang, "An Alternating Direction Method of Multipliers for Topology Optimization",
   arXiv:2509.19888 (v2), https://arxiv.org/abs/2509.19888v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19888.ADMMSubproblems
public import Papers.arxiv_2509_19888.FiniteElementProblem
public import Papers.arxiv_2509_19888.FunnelADMM

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Counterexamples for Statement Discrepancies in `arXiv:2509.19888v2`

Constructive counterexamples on the planar $P_1$ SIMP finite element discretization of the unit
square $[0, 1]^2$ (`EuclideanSpace ℝ (Fin 2)` controls and `EuclideanSpace ℝ (Fin 1)` free-node
states from `Papers.arxiv_2509_19888.FiniteElementProblem`) documenting five statement and
formulation discrepancies across Section 2 (`sn-article.tex`, lines 250–328) and the Appendix
convergence analysis (`sn-article.tex`, lines 389–561: Theorem 1 lines 411–430, Claim 1
lines 453–513, Claim 2 lines 515–561) of Harsh Choudhary, Sven Leyffer, and Dominic Yang,
*"An Alternating Direction Method of Multipliers for Topology Optimization"*
(`arXiv:2509.19888v2`).

Every witness in this module lives on the paper's actual discretized model (`E = Fin 2` right
triangles on $[0, 1]^2$ with west–north homogeneous Dirichlet boundary conditions, `N = Fin 1`,
SIMP parameters `δ = 1 / 2 ∈ (0, 1)` and `p = 1`, nonzero thermal load `f ≠ 0`, positive TV
regularization weight `α = 1 / 10 > 0`, symmetric element-adjacency graph with unit grid edge
weights `IsGridEdgeWeight`, volume fraction `vMax = 1 / 2 ∈ (0, 1]`, and funnel ADMM parameters
`β, ζ ∈ (0, 1)`, `γ > 1`, `c > 1`, `ρ₀ > 0`).

## Main declarations

- **Two-index funnel premise in the main convergence theorem** (`sn-article.tex`,
  lines 411–419; line 412):
  - `Papers.arxiv_2509_19888.erratum_two_index_funnel_init_counterexample`: exhibits an exact
    convergent trajectory of Algorithm 1 on the $2$-element unit-square $P_1$ SIMP FEM model (with
    Lipschitz reduced compliance and lower-bounded augmented Lagrangian) initialized by
    `τ₀ = max 1 (‖w₀ - v₀‖ ^ 2) * γ` (`β = 1 / 2`, `γ = 3 / 2`) for which `(j, n) = (0, 0)`
    violates `‖w (j + n) - v (j + n)‖ ^ 2 ≤ β * τ j`.
  - `Papers.arxiv_2509_19888.erratum_two_index_funnel_accepted_step_counterexample`: exhibits an
    exact convergent trajectory of Algorithm 1 on the same $2$-element unit-square $P_1$ SIMP FEM
    model with `β = 1 / 2`, `γ = 2`, `c = 2`, and `ρ₀ = 8` so `(j, n) = (0, 0)` holds, step `0` is
    accepted (`τ₁ < τ₀`), step `1` is rejected (`v₂ = v₁`, `w₂ = w₁`), and both `(j, n) = (1, 0)`
    and `(j, n) = (1, 1)` violate `‖w (j + n) - v (j + n)‖ ^ 2 ≤ β * τ j`.
- **Funnel contraction sign and factor in Case (i)** (`sn-article.tex`, lines 424–430;
  lines 428, 430):
  - `Papers.arxiv_2509_19888.erratum_funnel_contraction_sign_and_factor_counterexample`: proves
    that for all `β, ζ ∈ (0, 1)` and `τ > 0`, `(1 - ζ) * τ + ζ * β * τ ≤ -ζ * (1 - β) * τ` is
    false and the algebraic contraction factor is `1 - ζ * (1 - β) ∈ (0, 1)`, together with an
    accepted-step witness on `EuclideanSpace ℝ (Fin 2)` refuting `τ' ≤ ζ * (1 - β) * τ`.
- **Feasibility of `w` and fixed-multiplier scope in Claim 1** (`sn-article.tex`,
  lines 453–513; lines 453–455, 493):
  - `Papers.arxiv_2509_19888.erratum_claim1_infeasible_w_counterexample`: proves on the
    $2$-element unit-square $P_1$ SIMP FEM model (`vMax = 1 / 2`) that for the binary control
    `w = ![1, 1]` outside `relaxedFeasibleSet (1 / 2)` and `ε = 1 / 2 > 0`, optimal solutions of
    the continuous subproblem exist for every `ρ` and `lam` yet always satisfy `ε < ‖vStar - w‖`.
  - `Papers.arxiv_2509_19888.erratum_claim1_unbounded_lam_counterexample`: proves on the same
    $2$-element unit-square $P_1$ SIMP FEM model that even for
    `w = 0 ∈ discreteFeasibleSet (1 / 2)`, if the multiplier scales linearly with `ρ` as `ρ • d`,
    optimal solutions of the continuous subproblem stay at distance at least `1 / 2` from `w` for
    all `ρ ≥ 5`.
- **Unscaled vs `ρ`-scaled multiplier in the proof of Claim 2** (`sn-article.tex`,
  lines 515–561; lines 539, 550):
  - `Papers.arxiv_2509_19888.erratum_claim2_scaled_multiplier_counterexample`: proves on
    `EuclideanSpace ℝ (Fin 2)` that replacing the unscaled linear term `⟪lam, w - vStar⟫_ℝ` of
    `discSubprobObj` (`sn-article.tex`, lines 389–392, 437–438, and 539) by
    `ρ * ⟪lam, w - vStar⟫_ℝ` (`sn-article.tex`, line 550) makes `G(w₁) - G(w₂)` unbounded in `ρ`
    on `discreteFeasibleSet` and causes Claim 2 to fail for all `ρ ≥ 1`, whereas Claim 2 holds for
    all `ρ ≥ 5` on the exact same instance under the unscaled multiplier term.
- **Section 2 sign, scaling, and Algorithm 1 mismatch** (`sn-article.tex`, lines 250–328;
  Eqs. `(4)`–`(6)` lines 254–281 and Algorithm 1 line 320 vs. Appendix lines 389–561):
  - `Papers.arxiv_2509_19888.erratum_v2_sec2_sign_and_scaling_mismatch`: proves on `twoTriSIMP`
    that (1) `augLagrangianSec2Full` (Eq. `(4)`) equals `augLagrangianFull ... (ρ • lam)` yet
    disagrees with `augLagrangianFull ... (-(ρ • lam))` (which governs Eqs. `(5)`–`(6)`) at `ρ = 1`
    and with unscaled `augLagrangianFull ... lam` at `ρ = 2`; (2) under Eq. `(5)`
    (`IsContSubprobSec2Opt`), Claim 1 fails for `w = 0 ∈ discreteFeasibleSet (1 / 2)` and fixed
    `lam = ![-2, 0]` (`ρ ≥ 2`); and (3) under Eq. `(6)` (`IsDiscSubprobSec2Opt`), Claim 2 fails
    for `vStar = 0 ∈ relaxedFeasibleSet (1 / 2)` and fixed `lam = ![2, 0]` (`ρ ≥ 1`).
  - `Papers.arxiv_2509_19888.erratum_v2_sec2_algorithm_nonconvergence_counterexample`: exhibits an
    exact `IsFunnelADMMRunSec2` trajectory on `twoTriSIMP` (`β = 1 / 3`, `ζ = 1 / 2`, `γ = 2`,
    `c = 2`, `vSeq j = ![1, 0]`, `wSeq j = 0`, `lamSeq j = ![-2, 0]`, `τSeq j = 2`,
    `ρSeq j = 2 ^ (j + 1)`) with `LipschitzOnWith 4 (reducedCompliance ...)` and lower-bounded
    `augLagrangianSec2Red` (`2 + 5 * 2 ^ j ≥ 2`), where `ρSeq j → +∞` while
    `‖wSeq j - vSeq j‖ ^ 2 = 1` for every `j`.

## Source correspondence

Anchored to compiled `sn-article.tex` (`arXiv:2509.19888v2`):
- Section 2 (`\label{eq:aug_lagr}` Eq. `(4)`, `\label{eq:subprob1}` Eq. `(5)`,
  `\label{eq:subproblem2}` Eq. `(6)`, `\label{alg:admm_TO}` Algorithm 1, lines 250–328) and
  Appendix (`\label{s:app}`, lines 389–561: lines 411–430, 453–513,
  and 515–561).

## Formalization notes

1. `sn-article.tex`, lines 411–419 (line 412): states the two-index
   bound `‖w^{(j+n)} - v^{(j+n)}‖_2^2 ≤ β τ^{(j)}` for all `j, n ∈ ℕ`. Under Algorithm 1's
   initialization `τ^{(0)} = max(1, ‖w^{(0)} - v^{(0)}‖_2^2) γ` (line 311, `n = 0`), this fails
   whenever `β γ < 1` and `‖w^{(0)} - v^{(0)}‖_2^2 ≥ 1`; even when `β γ ≥ 1`, an accepted step
   tightening `τ^{(j)} < τ^{(j-1)}` (lines 318–319, where v2 updated Algorithm 1 to test and
   accept the trial iterates `‖w^* - v^*‖`) can leave
   `‖w^{(j)} - v^{(j)}‖_2^2 ∈ (β τ^{(j)}, β τ^{(j-1)}]`, violating `(j, 0)` and (if step `j` is
   rejected) `(j, 1)`. Case (i) of the proof only needs the single-step acceptance bound
   `‖w^{(j+1)} - v^{(j+1)}‖_2^2 ≤ β τ^{(j)}` along accepted steps `j ≥ J`.
2. `sn-article.tex`, lines 424–430 (lines 428, 430, proof of `\label{thm:conv_iters}`, Case (i)):
   bounds `(1 - ζ) τ^{(j)} + ζ β τ^{(j)} ≤ -ζ(1 - β) τ^{(j)}` (line 428) and defines
   `θ := ζ(1 - β)` (line 430), omitting the leading `1` in `(1 - ζ) + ζ β = 1 - ζ(1 - β) ∈ (0, 1)`.
3. `sn-article.tex`, lines 453–513 (Claim 1, lines 453–455, and line 493): omits the standing
   hypotheses that the target point `w` belongs to `relaxedFeasibleSet vMax` (used at line 480
   when comparing `v^*` against `v = w` in `\eqref{eq:subprob1}`, whereas line 493 writes
   `w ∈ {0, 1}^{|E|}` without the volume budget, which holds along Algorithm 1 iterates via
   `w^{(j)} ∈ discreteFeasibleSet vMax`) and that the multiplier `λ` is held fixed as `ρ → ∞`
   (which holds across rejected steps in Case (ii)).
4. `sn-article.tex`, lines 515–561 (proof of Claim 2): line 539 defines `G(w)` with the unscaled
   multiplier pairing `λ(w - v)` of the Appendix augmented Lagrangian (lines 389–392, 437–438),
   whereas line 550 writes `G(w)` with a scaled multiplier term `ρ λ(w - v^*)`; with
   `ρ λ(w - v^*)`, `G(w^*) - G(w)` is no longer bounded independently of `ρ` on `\mathcal{F}`
   (line 553) and Claim 2 fails.
5. `sn-article.tex`, lines 250–328 (Section 2 Eqs. `(4)`–`(6)` lines 254–281 and Algorithm 1
   line 320 vs. Appendix lines 389–561): while v2 revised Algorithm 1 lines 318–319 to use the
   trial iterates `‖w^* - v^*‖`, Eq. `(4)` (line 254) writes the scaled-quadratic augmented
   Lagrangian `(ρ / 2) ‖w - v + λ‖_2^2 - (ρ / 2) ‖λ‖_2^2`, Eqs. `(5)` and `(6)` (lines 264,
   280–281) write the opposite sign `-λ̄` inside the quadratic penalties
   (`(ρ / 2) ‖w̄ - v - λ̄‖_2^2` and `(ρ / 2) ‖w - v̄ - λ̄‖_2^2`), and Algorithm 1 line 320 keeps the
   unscaled multiplier update `λ^{(j+1)} ← λ^{(j)} + ρ^{(j)} (w^{(j+1)} - v^{(j+1)})`. As a
   result, Eqs. `(5)`–`(6)` minimize `augLagrangianSec2Full` at `-λ̄` rather than `+λ̄` and
   correspond to the unscaled Appendix subproblems at `-(ρ • λ̄)`; Claims 1 and 2 both fail for
   fixed `λ` and feasible anchors under Eqs. `(5)`–`(6)`, and `IsFunnelADMMRunSec2` admits a
   non-convergent trajectory with `ρ^{(j)} = 2^{j+1} → +∞` and bounded-below `augLagrangianSec2Red`.
-/

@[expose] public section

namespace Papers.arxiv_2509_19888

open Optimization Set
open scoped InnerProductSpace Matrix Topology

/-! ### Private Helpers on the `2`-Element Unit-Square `P_1` SIMP Model -/

section PrivateHelpers

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

@[simp] private lemma vec2_zero_apply (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] private lemma vec2_one_apply (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma vec2_zero_zero : vec2 0 0 = 0 :=
  PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma abs_apply_le_norm_fin2 (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private def unitLoad1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]

@[simp] private lemma unitLoad1_zero_apply : unitLoad1 0 = 1 := rfl

private lemma unitLoad1_ne_zero : unitLoad1 ≠ 0 := by
  intro h
  have h0 : unitLoad1 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 := congrArg (· 0) h
  norm_num at h0

private def twoTriAdj : Fin 2 → Finset (Fin 2) := ![{1}, {0}]

private def unitWeights : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1

private lemma isGridEdgeWeight_twoTri : IsGridEdgeWeight twoTriAdj unitWeights := by
  rw [isGridEdgeWeight_iff]
  intro _ _ _
  exact Or.inl rfl

private lemma discreteTV_twoTri (α : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    discreteTV α twoTriAdj unitWeights w = 2 * α * |w 0 - w 1| := by
  rw [discreteTV_def, Fin.sum_univ_two]
  simp only [twoTriAdj, unitWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.sum_singleton, mul_one, abs_sub_comm (w 1) (w 0)]
  ring

private lemma vec2_one_zero_mem_discreteFeasibleSet :
    vec2 1 0 ∈ discreteFeasibleSet (1 / 2) := by
  rw [mem_discreteFeasibleSet_iff, isBinaryControl_iff, isVolumeFeasible_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨(isBinary_iff _).mpr (Or.inr rfl),
    (isBinary_iff _).mpr (Or.inl rfl)⟩, ?_⟩
  norm_num [Fin.sum_univ_two]

private lemma vec2_one_zero_mem_relaxedFeasibleSet :
    vec2 1 0 ∈ relaxedFeasibleSet (1 / 2) :=
  discreteFeasibleSet_subset_relaxedFeasibleSet (1 / 2) vec2_one_zero_mem_discreteFeasibleSet

private lemma vec2_half_zero_mem_relaxedFeasibleSet :
    vec2 (1 / 2) 0 ∈ relaxedFeasibleSet (1 / 2) := by
  rw [mem_relaxedFeasibleSet_iff, isRelaxedControl_iff, isVolumeFeasible_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num [Fin.sum_univ_two]

private lemma vec2_zero_one_mem_relaxedFeasibleSet :
    vec2 0 1 ∈ relaxedFeasibleSet (1 / 2) := by
  rw [mem_relaxedFeasibleSet_iff, isRelaxedControl_iff, isVolumeFeasible_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num [Fin.sum_univ_two]

private lemma vec2_zero_half_mem_relaxedFeasibleSet :
    vec2 0 (1 / 2) ∈ relaxedFeasibleSet (1 / 2) := by
  rw [mem_relaxedFeasibleSet_iff, isRelaxedControl_iff, isVolumeFeasible_iff]
  refine ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num [Fin.sum_univ_two]

private lemma mem_discreteFeasibleSet_half_cases {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ discreteFeasibleSet (1 / 2)) :
    w = 0 ∨ w = vec2 1 0 ∨ w = vec2 0 1 := by
  rw [mem_discreteFeasibleSet_iff, isBinaryControl_iff, isVolumeFeasible_iff] at hw
  rcases hw with ⟨hBin, hVol⟩
  have h0 := (isBinary_iff (w 0)).mp (hBin 0)
  have h1 := (isBinary_iff (w 1)).mp (hBin 1)
  simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat] at hVol
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩)
  · right; right; exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩)
  · right; left; exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩)
  · linarith

private noncomputable abbrev twoTriSIMP :
    EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
  simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
    unitSquareSouthEastNode (1 / 2) 1

private lemma isUnit_twoTriSIMP_of_mem_relaxedFeasibleSet {vMax : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ relaxedFeasibleSet vMax) :
    IsUnit (twoTriSIMP v) :=
  isUnit_simpEllipticOperator_unitSquareTwoTri (by norm_num) (by norm_num) 1 hv

private lemma inv_smul_one_fin1 {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  Matrix.inv_eq_right_inv <| by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul]

private lemma reducedCompliance_twoTriSIMP {v : EuclideanSpace ℝ (Fin 2)} (hv0 : 0 ≤ v 0) :
    reducedCompliance twoTriSIMP unitLoad1 v = 4 / (1 + v 0) := by
  have hDen : 1 + v 0 ≠ 0 := by linarith
  have hc : (1 + v 0) / 4 ≠ 0 := by positivity
  have hMat : twoTriSIMP v = -(((1 + v 0) / 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    ext i j
    dsimp only [twoTriSIMP]
    rw [Fin.eq_zero i, Fin.eq_zero j, simpEllipticOperator_apply, simpStiffnessMatrix_def,
      p1DirichletStiffnessMatrix_unitSquareTwoTri_apply, simpConductivityNat_apply]
    simp; ring
  rw [reducedCompliance_def, PiLp.inner_apply, Fin.sum_univ_one]
  have hState : reducedState twoTriSIMP unitLoad1 v 0 = ((1 + v 0) / 4)⁻¹ := by
    rw [reducedState_ofLp, hMat, ← neg_smul, inv_smul_one_fin1 (neg_ne_zero.mpr hc),
      inv_neg, neg_smul, Matrix.neg_mulVec, neg_neg, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [unitLoad1]
  rw [hState, RCLike.inner_apply, conj_trivial, unitLoad1_zero_apply]
  field_simp [hDen]

private lemma lipschitzOnWith_reducedCompliance_twoTriSIMP (vMax : ℝ) :
    LipschitzOnWith 4 (reducedCompliance twoTriSIMP unitLoad1) (relaxedFeasibleSet vMax) := by
  refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
  have h10 : 0 ≤ v₁ 0 := (isRelaxedControl_iff.mp (mem_relaxedFeasibleSet_iff.mp hv₁).1 0).1
  have h20 : 0 ≤ v₂ 0 := (isRelaxedControl_iff.mp (mem_relaxedFeasibleSet_iff.mp hv₂).1 0).1
  have hProd : 1 ≤ (1 + v₁ 0) * (1 + v₂ 0) := by nlinarith
  rw [Real.dist_eq, dist_eq_norm, reducedCompliance_twoTriSIMP h10,
    reducedCompliance_twoTriSIMP h20]
  have hDiff : 4 / (1 + v₁ 0) - 4 / (1 + v₂ 0) =
      4 * (v₂ 0 - v₁ 0) / ((1 + v₁ 0) * (1 + v₂ 0)) := by
    field_simp [(by linarith : 1 + v₁ 0 ≠ 0), (by linarith : 1 + v₂ 0 ≠ 0)]
    ring
  rw [hDiff, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_pos (by positivity : 0 < (1 + v₁ 0) * (1 + v₂ 0)), abs_sub_comm (v₂ 0) (v₁ 0)]
  have hDivLe : 4 * |v₁ 0 - v₂ 0| / ((1 + v₁ 0) * (1 + v₂ 0)) ≤ 4 * |v₁ 0 - v₂ 0| :=
    div_le_self (by positivity) hProd
  have hCoord : |v₁ 0 - v₂ 0| ≤ ‖v₁ - v₂‖ := by simpa using abs_apply_le_norm_fin2 (v₁ - v₂) 0
  exact hDivLe.trans (by simpa using mul_le_mul_of_nonneg_left hCoord (by norm_num : (0 : ℝ) ≤ 4))

private lemma isContSubprobOpt_twoTriSIMP_of_red {vMax ρ : ℝ}
    {wBar lamBar vStar : EuclideanSpace ℝ (Fin 2)}
    (hRed : IsContRedSubprobOpt (reducedCompliance twoTriSIMP unitLoad1) vMax ρ wBar lamBar vStar) :
    IsContSubprobOpt twoTriSIMP unitLoad1 vMax ρ wBar lamBar
      (reducedState twoTriSIMP unitLoad1 vStar) vStar :=
  (isContSubprobOpt_iff_isContRedSubprobOpt fun _ hv ↦
    isUnit_twoTriSIMP_of_mem_relaxedFeasibleSet hv).mpr ⟨rfl, hRed⟩

private lemma exists_isContSubprobOpt_twoTriSIMP {vMax : ℝ} (hv : 0 ≤ vMax)
    (ρ : ℝ) (wBar lamBar : EuclideanSpace ℝ (Fin 2)) :
    ∃ (uStar : EuclideanSpace ℝ (Fin 1)) (vStar : EuclideanSpace ℝ (Fin 2)),
      IsContSubprobOpt twoTriSIMP unitLoad1 vMax ρ wBar lamBar uStar vStar :=
  exists_isContSubprobOpt unitLoad1 hv
    (continuous_simpEllipticOperator _ _ _ _ _).continuousOn
    (fun _ hvMem ↦ isUnit_twoTriSIMP_of_mem_relaxedFeasibleSet hvMem) ρ wBar lamBar

private lemma isContRedSubprobOpt_twoTriSIMP_oneZero_zero :
    IsContRedSubprobOpt (reducedCompliance twoTriSIMP unitLoad1)
      (1 / 2) 1 (vec2 1 0) 0 (vec2 1 0) := by
  refine isContRedSubprobOpt_iff.mpr ⟨vec2_one_zero_mem_relaxedFeasibleSet, fun v hv ↦ ?_⟩
  have hvRel := isRelaxedControl_iff.mp (mem_relaxedFeasibleSet_iff.mp hv).1
  have hv0 : 0 ≤ v 0 := (hvRel 0).1
  have hv01 : v 0 ≤ 1 := (hvRel 0).2
  rw [contSubprobRedObj_apply, contSubprobRedObj_apply,
    reducedCompliance_twoTriSIMP (by norm_num : (0 : ℝ) ≤ vec2 1 0 0),
    reducedCompliance_twoTriSIMP hv0, inner_fin2, inner_fin2, norm_sq_fin2, norm_sq_fin2]
  simp only [PiLp.sub_apply, PiLp.zero_apply, vec2_zero_apply, vec2_one_apply]
  have hDenPos : 0 < 1 + v 0 := by linarith
  have hDiff : (4 / (1 + v 0) + (0 * (1 - v 0) + 0 * (0 - v 1)) +
        1 / 2 * ((1 - v 0) ^ 2 + (0 - v 1) ^ 2)) -
      (4 / (1 + 1) + (0 * (1 - 1) + 0 * (0 - 0)) + 1 / 2 * ((1 - 1) ^ 2 + (0 - 0) ^ 2)) =
      2 * (1 - v 0) / (1 + v 0) + 1 / 2 * (1 - v 0) ^ 2 + 1 / 2 * (v 1) ^ 2 := by
    field_simp [hDenPos.ne']
    ring
  have hSub : 0 ≤ 1 - v 0 := by linarith
  have hTerm1 : 0 ≤ 2 * (1 - v 0) / (1 + v 0) := by positivity
  have hTerm2 : 0 ≤ 1 / 2 * (1 - v 0) ^ 2 := by positivity
  have hTerm3 : 0 ≤ 1 / 2 * (v 1) ^ 2 := by positivity
  linarith

private lemma discSubprobObj_twoTri_eq (α ρ : ℝ) (vBar lamBar w : EuclideanSpace ℝ (Fin 2)) :
    discSubprobObj α twoTriAdj unitWeights ρ vBar lamBar w =
      2 * α * |w 0 - w 1| + (lamBar 0 * (w 0 - vBar 0) + lamBar 1 * (w 1 - vBar 1)) +
        ρ / 2 * ((w 0 - vBar 0) ^ 2 + (w 1 - vBar 1) ^ 2) := by
  rw [discSubprobObj_apply, discreteTV_twoTri, inner_fin2, norm_sq_fin2]
  simp only [PiLp.sub_apply]

private lemma isDiscSubprobOpt_twoTri_of_le {α ρ : ℝ} {vBar lamBar wStar : EuclideanSpace ℝ (Fin 2)}
    (hwStar : wStar ∈ discreteFeasibleSet (1 / 2))
    (h0 : discSubprobObj α twoTriAdj unitWeights ρ vBar lamBar wStar ≤
      discSubprobObj α twoTriAdj unitWeights ρ vBar lamBar 0)
    (h1 : discSubprobObj α twoTriAdj unitWeights ρ vBar lamBar wStar ≤
      discSubprobObj α twoTriAdj unitWeights ρ vBar lamBar (vec2 1 0))
    (h2 : discSubprobObj α twoTriAdj unitWeights ρ vBar lamBar wStar ≤
      discSubprobObj α twoTriAdj unitWeights ρ vBar lamBar (vec2 0 1)) :
    IsDiscSubprobOpt α twoTriAdj unitWeights (1 / 2) ρ vBar lamBar wStar := by
  refine isDiscSubprobOpt_iff.mpr ⟨hwStar, fun w hw ↦ ?_⟩
  rcases mem_discreteFeasibleSet_half_cases hw with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

private lemma isDiscSubprobOpt_twoTri_oneZero_zero :
    IsDiscSubprobOpt (1 / 10) twoTriAdj unitWeights (1 / 2) 1 (vec2 1 0) 0 (vec2 1 0) :=
  isDiscSubprobOpt_twoTri_of_le vec2_one_zero_mem_discreteFeasibleSet
    (by
      rw [discSubprobObj_twoTri_eq, discSubprobObj_twoTri_eq]
      simp only [PiLp.zero_apply, vec2_zero_apply, vec2_one_apply]
      norm_num)
    le_rfl
    (by
      rw [discSubprobObj_twoTri_eq, discSubprobObj_twoTri_eq]
      simp only [PiLp.zero_apply, vec2_zero_apply, vec2_one_apply]
      norm_num)

private lemma isContRedSubprobOpt_twoTriSIMP_zero_negFour_ge_eight {μ₁ : ℝ} (hμ₁ : 8 ≤ μ₁) :
    IsContRedSubprobOpt (reducedCompliance twoTriSIMP unitLoad1)
      (1 / 2) 8 0 (vec2 (-4) μ₁) (vec2 0 1) := by
  refine isContRedSubprobOpt_iff.mpr ⟨vec2_zero_one_mem_relaxedFeasibleSet, fun v hv ↦ ?_⟩
  have hvRel := isRelaxedControl_iff.mp (mem_relaxedFeasibleSet_iff.mp hv).1
  have hv0 : 0 ≤ v 0 := (hvRel 0).1
  have hv11 : v 1 ≤ 1 := (hvRel 1).2
  rw [contSubprobRedObj_apply, contSubprobRedObj_apply,
    reducedCompliance_twoTriSIMP (by norm_num : (0 : ℝ) ≤ vec2 0 1 0),
    reducedCompliance_twoTriSIMP hv0, inner_fin2, inner_fin2, norm_sq_fin2, norm_sq_fin2]
  simp only [PiLp.sub_apply, PiLp.zero_apply, vec2_zero_apply, vec2_one_apply]
  have hDenPos : 0 < 1 + v 0 := by linarith
  have hDiff : (4 / (1 + v 0) + (-4 * (0 - v 0) + μ₁ * (0 - v 1)) +
        8 / 2 * ((0 - v 0) ^ 2 + (0 - v 1) ^ 2)) -
      (4 / (1 + 0) + (-4 * (0 - 0) + μ₁ * (0 - 1)) +
        8 / 2 * ((0 - 0) ^ 2 + (0 - 1) ^ 2)) =
      4 * (v 0) ^ 2 / (1 + v 0) + 4 * (v 0) ^ 2 + (1 - v 1) * (μ₁ - 4 * (1 + v 1)) := by
    field_simp [hDenPos.ne']
    ring
  have hTerm1 : 0 ≤ 4 * (v 0) ^ 2 / (1 + v 0) := by positivity
  have hTerm2 : 0 ≤ 4 * (v 0) ^ 2 := by positivity
  have hTerm3 : 0 ≤ (1 - v 1) * (μ₁ - 4 * (1 + v 1)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

private lemma isDiscSubprobOpt_twoTri_zero_of_bounds {ρ y μ₁ : ℝ}
    (h10 : (38 / 5 : ℝ) ≤ ρ) (h01 : (0 : ℝ) ≤ 1 / 5 + μ₁ + ρ / 2 * (1 - 2 * y)) :
    IsDiscSubprobOpt (1 / 10) twoTriAdj unitWeights
      (1 / 2) ρ (vec2 0 y) (vec2 (-4) μ₁) 0 := by
  refine isDiscSubprobOpt_twoTri_of_le (zero_mem_discreteFeasibleSet (by norm_num)) le_rfl ?_ ?_
  · rw [discSubprobObj_twoTri_eq, discSubprobObj_twoTri_eq]
    simp only [PiLp.zero_apply, vec2_zero_apply, vec2_one_apply]
    norm_num
    linarith
  · rw [discSubprobObj_twoTri_eq, discSubprobObj_twoTri_eq]
    simp only [PiLp.zero_apply, vec2_zero_apply, vec2_one_apply]
    norm_num
    linarith

private lemma isDiscSubprobOpt_twoTri_zeroOne_negFour_ge_eight {μ₁ : ℝ} (hμ₁ : 8 ≤ μ₁) :
    IsDiscSubprobOpt (1 / 10) twoTriAdj unitWeights
      (1 / 2) 8 (vec2 0 1) (vec2 (-4) μ₁) 0 :=
  isDiscSubprobOpt_twoTri_zero_of_bounds (by norm_num) (by linarith)

private lemma isContRedSubprobOpt_twoTriSIMP_zero_negFour_eight_sixteen :
    IsContRedSubprobOpt (reducedCompliance twoTriSIMP unitLoad1)
      (1 / 2) 16 0 (vec2 (-4) 8) (vec2 0 (1 / 2)) := by
  refine isContRedSubprobOpt_iff.mpr ⟨vec2_zero_half_mem_relaxedFeasibleSet, fun v hv ↦ ?_⟩
  have hv0 : 0 ≤ v 0 := (isRelaxedControl_iff.mp (mem_relaxedFeasibleSet_iff.mp hv).1 0).1
  rw [contSubprobRedObj_apply, contSubprobRedObj_apply,
    reducedCompliance_twoTriSIMP (by norm_num : (0 : ℝ) ≤ vec2 0 (1 / 2) 0),
    reducedCompliance_twoTriSIMP hv0, inner_fin2, inner_fin2, norm_sq_fin2, norm_sq_fin2]
  simp only [PiLp.sub_apply, PiLp.zero_apply, vec2_zero_apply, vec2_one_apply]
  have hDenPos : 0 < 1 + v 0 := by linarith
  have hDiff : (4 / (1 + v 0) + (-4 * (0 - v 0) + 8 * (0 - v 1)) +
        16 / 2 * ((0 - v 0) ^ 2 + (0 - v 1) ^ 2)) -
      (4 / (1 + 0) + (-4 * (0 - 0) + 8 * (0 - 1 / 2)) +
        16 / 2 * ((0 - 0) ^ 2 + (0 - 1 / 2) ^ 2)) =
      4 * (v 0) ^ 2 / (1 + v 0) + 8 * (v 0) ^ 2 + 8 * (v 1 - 1 / 2) ^ 2 := by
    field_simp [hDenPos.ne']
    ring
  have hTerm1 : 0 ≤ 4 * (v 0) ^ 2 / (1 + v 0) := by positivity
  have hTerm2 : 0 ≤ 8 * (v 0) ^ 2 := by positivity
  have hTerm3 : 0 ≤ 8 * (v 1 - 1 / 2) ^ 2 := by positivity
  linarith

private lemma isDiscSubprobOpt_twoTri_zeroHalf_negFour_eight_sixteen :
    IsDiscSubprobOpt (1 / 10) twoTriAdj unitWeights
      (1 / 2) 16 (vec2 0 (1 / 2)) (vec2 (-4) 8) 0 :=
  isDiscSubprobOpt_twoTri_zero_of_bounds (by norm_num) (by norm_num)

private lemma isContRedSubprobOpt_twoTriSIMP_zero_negFour_zero_sixteen :
    IsContRedSubprobOpt (reducedCompliance twoTriSIMP unitLoad1)
      (1 / 2) 16 0 (vec2 (-4) 0) 0 := by
  refine isContRedSubprobOpt_iff.mpr ⟨zero_mem_relaxedFeasibleSet (by norm_num), fun v hv ↦ ?_⟩
  have hv0 : 0 ≤ v 0 := (isRelaxedControl_iff.mp (mem_relaxedFeasibleSet_iff.mp hv).1 0).1
  rw [contSubprobRedObj_apply, contSubprobRedObj_apply,
    reducedCompliance_twoTriSIMP (by simp : (0 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin 2)) 0),
    reducedCompliance_twoTriSIMP hv0, inner_fin2, inner_fin2, norm_sq_fin2, norm_sq_fin2]
  simp only [PiLp.sub_apply, PiLp.zero_apply, vec2_zero_apply, vec2_one_apply]
  have hDenPos : 0 < 1 + v 0 := by linarith
  have hDiff : (4 / (1 + v 0) + (-4 * (0 - v 0) + 0 * (0 - v 1)) +
        16 / 2 * ((0 - v 0) ^ 2 + (0 - v 1) ^ 2)) -
      (4 / (1 + 0) + (-4 * (0 - 0) + 0 * (0 - 0)) +
        16 / 2 * ((0 - 0) ^ 2 + (0 - 0) ^ 2)) =
      4 * (v 0) ^ 2 / (1 + v 0) + 8 * (v 0) ^ 2 + 8 * (v 1) ^ 2 := by
    field_simp [hDenPos.ne']
    ring
  have hPos1 : 0 ≤ 4 * (v 0) ^ 2 / (1 + v 0) := by positivity
  have hPos2 : 0 ≤ 8 * (v 0) ^ 2 := by positivity
  have hPos3 : 0 ≤ 8 * (v 1) ^ 2 := by positivity
  linarith

private lemma isDiscSubprobOpt_twoTri_zero_negFour_zero_sixteen :
    IsDiscSubprobOpt (1 / 10) twoTriAdj unitWeights (1 / 2) 16 0 (vec2 (-4) 0) 0 := by
  have h := isDiscSubprobOpt_twoTri_zero_of_bounds (ρ := 16) (y := 0) (μ₁ := 0)
    (by norm_num) (by norm_num)
  rwa [vec2_zero_zero] at h

private lemma exists_isContSubprobSec2Opt_twoTriSIMP {vMax : ℝ} (hv : 0 ≤ vMax)
    (ρ : ℝ) (wBar lamBar : EuclideanSpace ℝ (Fin 2)) :
    ∃ (uStar : EuclideanSpace ℝ (Fin 1)) (vStar : EuclideanSpace ℝ (Fin 2)),
      IsContSubprobSec2Opt twoTriSIMP unitLoad1 vMax ρ wBar lamBar uStar vStar :=
  exists_isContSubprobSec2Opt unitLoad1 hv
    (continuous_simpEllipticOperator _ _ _ _ _).continuousOn
    (fun _ hvMem ↦ isUnit_twoTriSIMP_of_mem_relaxedFeasibleSet hvMem) ρ wBar lamBar

private lemma isContRedSubprobSec2Opt_twoTriSIMP_zero_negTwo_oneZero {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsContRedSubprobSec2Opt (reducedCompliance twoTriSIMP unitLoad1)
      (1 / 2) ρ 0 (vec2 (-2) 0) (vec2 1 0) := by
  refine isContRedSubprobSec2Opt_iff.mpr ⟨vec2_one_zero_mem_relaxedFeasibleSet, fun v hv ↦ ?_⟩
  have hvRel := isRelaxedControl_iff.mp (mem_relaxedFeasibleSet_iff.mp hv).1
  have hv0 : 0 ≤ v 0 := (hvRel 0).1
  have hv01 : v 0 ≤ 1 := (hvRel 0).2
  rw [contSubprobSec2RedObj_apply, contSubprobSec2RedObj_apply,
    reducedCompliance_twoTriSIMP (by norm_num : (0 : ℝ) ≤ vec2 1 0 0),
    reducedCompliance_twoTriSIMP hv0, norm_sq_fin2, norm_sq_fin2]
  simp only [PiLp.sub_apply, PiLp.zero_apply, vec2_zero_apply, vec2_one_apply]
  have hDen : 0 < 1 + v 0 := by linarith
  have hDiff : (4 / (1 + v 0) + ρ / 2 * ((0 - v 0 - -2) ^ 2 + (0 - v 1 - 0) ^ 2)) -
      (4 / (1 + 1) + ρ / 2 * ((0 - 1 - -2) ^ 2 + (0 - 0 - 0) ^ 2)) =
      2 * (1 - v 0) / (1 + v 0) + ρ / 2 * (1 - v 0) * (3 - v 0) + ρ / 2 * (v 1) ^ 2 := by
    field_simp [hDen.ne']
    ring
  have hOneSub : 0 ≤ 1 - v 0 := by linarith
  have hThreeSub : 0 ≤ 3 - v 0 := by linarith
  have hTerm1 : 0 ≤ 2 * (1 - v 0) / (1 + v 0) := by positivity
  have hTerm2 : 0 ≤ ρ / 2 * (1 - v 0) * (3 - v 0) := by positivity
  have hTerm3 : 0 ≤ ρ / 2 * (v 1) ^ 2 := by positivity
  linarith

private lemma eq_vec2_one_zero_of_isContRedSubprobSec2Opt_zero_negTwo {ρ : ℝ} (hρ : 2 ≤ ρ)
    {vStar : EuclideanSpace ℝ (Fin 2)}
    (hOpt : IsContRedSubprobSec2Opt (reducedCompliance twoTriSIMP unitLoad1)
      (1 / 2) ρ 0 (vec2 (-2) 0) vStar) :
    vStar = vec2 1 0 := by
  rcases isContRedSubprobSec2Opt_iff.mp hOpt with ⟨hvStar, hMin⟩
  have hvRel := isRelaxedControl_iff.mp (mem_relaxedFeasibleSet_iff.mp hvStar).1
  have hv0 : 0 ≤ vStar 0 := (hvRel 0).1
  have hv01 : vStar 0 ≤ 1 := (hvRel 0).2
  have hv1 : 0 ≤ vStar 1 := (hvRel 1).1
  have hVol := isVolumeFeasible_iff.mp (mem_relaxedFeasibleSet_iff.mp hvStar).2
  simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat] at hVol
  have hCmp := hMin (vec2 1 0) vec2_one_zero_mem_relaxedFeasibleSet
  rw [contSubprobSec2RedObj_apply, contSubprobSec2RedObj_apply,
    reducedCompliance_twoTriSIMP hv0,
    reducedCompliance_twoTriSIMP (by norm_num : (0 : ℝ) ≤ vec2 1 0 0),
    norm_sq_fin2, norm_sq_fin2] at hCmp
  simp only [PiLp.sub_apply, PiLp.zero_apply, vec2_zero_apply, vec2_one_apply] at hCmp
  have hDen : 0 < 1 + vStar 0 := by linarith
  have hDiff : (4 / (1 + vStar 0) +
        ρ / 2 * ((0 - vStar 0 - -2) ^ 2 + (0 - vStar 1 - 0) ^ 2)) -
      (4 / (1 + 1) + ρ / 2 * ((0 - 1 - -2) ^ 2 + (0 - 0 - 0) ^ 2)) =
      2 * (1 - vStar 0) / (1 + vStar 0) + ρ / 2 * (1 - vStar 0) * (3 - vStar 0) +
        ρ / 2 * (vStar 1) ^ 2 := by
    field_simp [hDen.ne']
    ring
  have hOneSubNonneg : 0 ≤ 1 - vStar 0 := by linarith
  have hThreeSub : 0 ≤ 3 - vStar 0 := by linarith
  have hTerm1 : 0 ≤ 2 * (1 - vStar 0) / (1 + vStar 0) := by positivity
  have hTerm3 : 0 ≤ ρ / 2 * (vStar 1) ^ 2 := by positivity
  have hCoeff : 2 ≤ ρ / 2 * (3 - vStar 0) := by nlinarith
  have hTerm2Le : ρ / 2 * (1 - vStar 0) * (3 - vStar 0) ≤ 0 := by linarith
  have hOneSub : 1 - vStar 0 ≤ 0 := by
    nlinarith [show ρ / 2 * (1 - vStar 0) * (3 - vStar 0) =
      (ρ / 2 * (3 - vStar 0)) * (1 - vStar 0) from by ring]
  have hv0Eq : vStar 0 = 1 := by linarith
  have hv1Eq : vStar 1 = 0 := by linarith
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by simp [hv0Eq], by simp [hv1Eq]⟩)

private lemma isDiscSubprobSec2Opt_twoTri_oneZero_negTwo_zero {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsDiscSubprobSec2Opt (1 / 10) twoTriAdj unitWeights
      (1 / 2) ρ (vec2 1 0) (vec2 (-2) 0) 0 := by
  refine isDiscSubprobSec2Opt_iff.mpr ⟨zero_mem_discreteFeasibleSet (by norm_num), fun w hw ↦ ?_⟩
  have hw0 : 0 ≤ w 0 :=
    (isRelaxedControl_iff.mp (mem_discreteFeasibleSet_iff.mp hw).1.isRelaxedControl 0).1
  rw [discSubprobSec2Obj_apply, discSubprobSec2Obj_apply, discreteTV_zero, discreteTV_twoTri,
    norm_sq_fin2, norm_sq_fin2]
  simp only [PiLp.sub_apply, PiLp.zero_apply, vec2_zero_apply, vec2_one_apply]
  have hTV : 0 ≤ 2 * (1 / 10 : ℝ) * |w 0 - w 1| := by positivity
  have hQuad : (1 : ℝ) ≤ (w 0 - 1 + 2) ^ 2 + (w 1) ^ 2 := by
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hPen : ρ / 2 ≤ ρ / 2 * ((w 0 - 1 + 2) ^ 2 + (w 1) ^ 2) := by nlinarith
  norm_num
  linarith

end PrivateHelpers

/-! ### 1. Counterexamples to the Two-Index Funnel Premise (`sn-article.tex`, lines 411–419) -/

section Discrepancy1

/-- On the $2$-element unit-square $P_1$ SIMP finite element discretization (`δ = 1 / 2`, `p = 1`,
`vMax = 1 / 2`, `α = 1 / 10`, unit grid edge weights, nonzero load), there exists an exact
convergent funnel-guided ADMM trajectory (`β = 1 / 2`, `ζ = 1 / 2`, `γ = 3 / 2`, `c = 2`, `ρ₀ = 1`)
with Lipschitz reduced compliance and lower-bounded augmented Lagrangian, initialized according to
`τ₀ = max 1 (‖w₀ - v₀‖ ^ 2) * γ`, that violates the two-index bound
`‖w (j + n) - v (j + n)‖ ^ 2 ≤ β * τ j` already at `(j, n) = (0, 0)`. -/
theorem erratum_two_index_funnel_init_counterexample :
    let A := simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode (1 / 2) 1
    ∃ (f : EuclideanSpace ℝ (Fin 1)) (α vMax β ζ γ c : ℝ)
      (adj : Fin 2 → Finset (Fin 2)) (s : Fin 2 → Fin 2 → ℝ)
      (v w lam : ℕ → EuclideanSpace ℝ (Fin 2)) (τ ρ : ℕ → ℝ),
      f ≠ 0 ∧ 0 < α ∧ IsGridEdgeWeight adj s ∧ vMax ∈ Ioc 0 1 ∧
      β ∈ Ioo 0 1 ∧ ζ ∈ Ioo 0 1 ∧ 1 < γ ∧ 1 < c ∧ 0 < ρ 0 ∧
      v 0 ∈ relaxedFeasibleSet vMax ∧ w 0 ∈ discreteFeasibleSet vMax ∧
      0 < ‖w 0 - v 0‖ ^ 2 ∧ τ 0 = max 1 (‖w 0 - v 0‖ ^ 2) * γ ∧
      (∀ j : ℕ, ∃ (uCand : EuclideanSpace ℝ (Fin 1)) (vCand wCand : EuclideanSpace ℝ (Fin 2)),
        IsContSubprobOpt A f vMax (ρ j) (w j) (lam j) uCand vCand ∧
        IsDiscSubprobOpt α adj s vMax (ρ j) vCand (lam j) wCand ∧
        (if ‖wCand - vCand‖ ^ 2 ≤ β * τ j then
          τ (j + 1) = (1 - ζ) * τ j + ζ * ‖wCand - vCand‖ ^ 2 ∧
          v (j + 1) = vCand ∧ w (j + 1) = wCand ∧
          lam (j + 1) = lam j + ρ j • (wCand - vCand) ∧ ρ (j + 1) = ρ j
        else
          τ (j + 1) = τ j ∧ v (j + 1) = v j ∧ w (j + 1) = w j ∧
          lam (j + 1) = lam j ∧ ρ (j + 1) = c * ρ j)) ∧
      (∃ L : NNReal, 0 < (L : ℝ) ∧
        LipschitzOnWith L (reducedCompliance A f) (relaxedFeasibleSet vMax)) ∧
      (∃ LLow : ℝ, ∀ j : ℕ,
        LLow ≤ augLagrangianRed (reducedCompliance A f) α adj s (ρ j) (v j) (w j) (lam j)) ∧
      Filter.Tendsto (fun j ↦ ‖w j - v j‖ ^ 2) Filter.atTop (nhds 0) ∧
      ¬ (‖w (0 + 0) - v (0 + 0)‖ ^ 2 ≤ β * τ 0) := by
  let vSeq : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => 0
    | _ + 1 => vec2 1 0
  let wSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ vec2 1 0
  let lamSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let τSeq : ℕ → ℝ := fun j ↦ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ j
  let ρSeq : ℕ → ℝ := fun _ ↦ 1
  have hInitNorm : ‖wSeq 0 - vSeq 0‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]; simp [vSeq, wSeq]
  refine ⟨unitLoad1, 1 / 10, 1 / 2, 1 / 2, 1 / 2, 3 / 2, 2, twoTriAdj, unitWeights,
    vSeq, wSeq, lamSeq, τSeq, ρSeq, unitLoad1_ne_zero, by norm_num, isGridEdgeWeight_twoTri,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, zero_mem_relaxedFeasibleSet (by norm_num),
    vec2_one_zero_mem_discreteFeasibleSet, by linarith,
    by rw [hInitNorm]; norm_num [τSeq], ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨reducedState twoTriSIMP unitLoad1 (vec2 1 0), vec2 1 0, vec2 1 0,
      isContSubprobOpt_twoTriSIMP_of_red isContRedSubprobOpt_twoTriSIMP_oneZero_zero,
      isDiscSubprobOpt_twoTri_oneZero_zero, ?_⟩
    have hτNonneg : 0 ≤ (1 / 2 : ℝ) * τSeq j := by dsimp [τSeq]; positivity
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      hτNonneg, ↓reduceIte, mul_zero, add_zero, smul_zero]
    refine ⟨by dsimp [τSeq]; ring, rfl, rfl, rfl, rfl⟩
  · exact ⟨4, by norm_num, lipschitzOnWith_reducedCompliance_twoTriSIMP (1 / 2)⟩
  · refine ⟨0, fun j ↦ ?_⟩
    cases j with
    | zero =>
      rw [augLagrangianRed_apply, discreteTV_twoTri,
        reducedCompliance_twoTriSIMP (by simp [vSeq] : (0 : ℝ) ≤ (vSeq 0) 0), hInitNorm]
      simp only [lamSeq, inner_zero_left, ρSeq]
      norm_num [vSeq, wSeq]
    | succ k =>
      rw [augLagrangianRed_apply, discreteTV_twoTri,
        reducedCompliance_twoTriSIMP (by simp [vSeq] : (0 : ℝ) ≤ (vSeq (k + 1)) 0)]
      simp only [vSeq, wSeq, lamSeq, ρSeq, sub_self, inner_zero_left, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
        vec2_zero_apply, vec2_one_apply]
      norm_num
  · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun j hj ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp [vSeq, wSeq]
  · rw [Nat.add_zero, hInitNorm]
    norm_num [τSeq]

/-- Even when `β * γ ≥ 1` so `(j, n) = (0, 0)` satisfies `‖w₀ - v₀‖ ^ 2 ≤ β * τ₀`, there exists
an exact convergent funnel-guided ADMM trajectory on the $2$-element unit-square $P_1$ SIMP finite
element discretization (`δ = 1 / 2`, `p = 1`, `vMax = 1 / 2`, `α = 1 / 10`, `β = 1 / 2`,
`ζ = 1 / 2`, `γ = 2`, `c = 2`, `ρ₀ = 8`) in which step `0` is accepted (`τ₁ < τ₀`), step `1` is
rejected (`v₂ = v₁`, `w₂ = w₁`, `ρ₂ = c * ρ₁`), and both `(j, n) = (1, 0)` and `(j, n) = (1, 1)`
violate `‖w (j + n) - v (j + n)‖ ^ 2 ≤ β * τ j`. -/
theorem erratum_two_index_funnel_accepted_step_counterexample :
    let A := simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode (1 / 2) 1
    ∃ (f : EuclideanSpace ℝ (Fin 1)) (α vMax β ζ γ c : ℝ)
      (adj : Fin 2 → Finset (Fin 2)) (s : Fin 2 → Fin 2 → ℝ)
      (v w lam : ℕ → EuclideanSpace ℝ (Fin 2)) (τ ρ : ℕ → ℝ),
      f ≠ 0 ∧ 0 < α ∧ IsGridEdgeWeight adj s ∧ vMax ∈ Ioc 0 1 ∧
      β ∈ Ioo 0 1 ∧ ζ ∈ Ioo 0 1 ∧ 1 < γ ∧ 1 < c ∧ 0 < ρ 0 ∧
      v 0 ∈ relaxedFeasibleSet vMax ∧ w 0 ∈ discreteFeasibleSet vMax ∧
      0 < ‖w 0 - v 0‖ ^ 2 ∧ τ 0 = max 1 (‖w 0 - v 0‖ ^ 2) * γ ∧
      ‖w (0 + 0) - v (0 + 0)‖ ^ 2 ≤ β * τ 0 ∧
      (∀ j : ℕ, ∃ (uCand : EuclideanSpace ℝ (Fin 1)) (vCand wCand : EuclideanSpace ℝ (Fin 2)),
        IsContSubprobOpt A f vMax (ρ j) (w j) (lam j) uCand vCand ∧
        IsDiscSubprobOpt α adj s vMax (ρ j) vCand (lam j) wCand ∧
        (if ‖wCand - vCand‖ ^ 2 ≤ β * τ j then
          τ (j + 1) = (1 - ζ) * τ j + ζ * ‖wCand - vCand‖ ^ 2 ∧
          v (j + 1) = vCand ∧ w (j + 1) = wCand ∧
          lam (j + 1) = lam j + ρ j • (wCand - vCand) ∧ ρ (j + 1) = ρ j
        else
          τ (j + 1) = τ j ∧ v (j + 1) = v j ∧ w (j + 1) = w j ∧
          lam (j + 1) = lam j ∧ ρ (j + 1) = c * ρ j)) ∧
      (∃ L : NNReal, 0 < (L : ℝ) ∧
        LipschitzOnWith L (reducedCompliance A f) (relaxedFeasibleSet vMax)) ∧
      (∃ LLow : ℝ, ∀ j : ℕ,
        LLow ≤ augLagrangianRed (reducedCompliance A f) α adj s (ρ j) (v j) (w j) (lam j)) ∧
      Filter.Tendsto (fun j ↦ ‖w j - v j‖ ^ 2) Filter.atTop (nhds 0) ∧
      τ 1 < τ 0 ∧ ρ 2 = c * ρ 1 ∧
      ¬ (‖w (1 + 0) - v (1 + 0)‖ ^ 2 ≤ β * τ 1) ∧
      ¬ (‖w (1 + 1) - v (1 + 1)‖ ^ 2 ≤ β * τ 1) := by
  let vSeq : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => vec2 0 1
    | 1 => vec2 0 1
    | 2 => vec2 0 1
    | 3 => vec2 0 (1 / 2)
    | _ + 4 => 0
  let wSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let lamSeq : ℕ → EuclideanSpace ℝ (Fin 2)
    | 0 => vec2 (-4) 16
    | 1 => vec2 (-4) 8
    | 2 => vec2 (-4) 8
    | _ + 3 => vec2 (-4) 0
  let τSeq : ℕ → ℝ
    | 0 => 2
    | 1 => 3 / 2
    | 2 => 3 / 2
    | k + 3 => (7 / 8 : ℝ) * (1 / 2 : ℝ) ^ k
  let ρSeq : ℕ → ℝ
    | 0 => 8
    | 1 => 8
    | _ + 2 => 16
  have hNormZeroOne : ‖(0 : EuclideanSpace ℝ (Fin 2)) - vec2 0 1‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]; simp
  have hNormZeroHalf : ‖(0 : EuclideanSpace ℝ (Fin 2)) - vec2 0 (1 / 2)‖ ^ 2 = 1 / 4 := by
    rw [norm_sq_fin2]; norm_num
  refine ⟨unitLoad1, 1 / 10, 1 / 2, 1 / 2, 1 / 2, 2, 2, twoTriAdj, unitWeights,
    vSeq, wSeq, lamSeq, τSeq, ρSeq, unitLoad1_ne_zero, by norm_num, isGridEdgeWeight_twoTri,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, vec2_zero_one_mem_relaxedFeasibleSet,
    zero_mem_discreteFeasibleSet (by norm_num),
    by rw [show ‖wSeq 0 - vSeq 0‖ ^ 2 = 1 from hNormZeroOne]; exact zero_lt_one,
    by rw [show ‖wSeq 0 - vSeq 0‖ ^ 2 = 1 from hNormZeroOne]; norm_num [τSeq],
    by rw [Nat.add_zero, show ‖wSeq 0 - vSeq 0‖ ^ 2 = 1 from hNormZeroOne]; norm_num [τSeq],
    ?_, ?_, ?_, ?_, by norm_num [τSeq], by norm_num [ρSeq], ?_, ?_⟩
  · intro j
    match j with
    | 0 =>
      refine ⟨reducedState twoTriSIMP unitLoad1 (vec2 0 1), vec2 0 1, 0,
        isContSubprobOpt_twoTriSIMP_of_red
          (isContRedSubprobOpt_twoTriSIMP_zero_negFour_ge_eight (by norm_num)),
        isDiscSubprobOpt_twoTri_zeroOne_negFour_ge_eight (by norm_num), ?_⟩
      rw [hNormZeroOne]
      have hCond : (1 : ℝ) ≤ (1 / 2) * τSeq 0 := by norm_num [τSeq]
      simp only [hCond, ↓reduceIte]
      refine ⟨by norm_num [τSeq], rfl, rfl, ?_, rfl⟩
      exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by norm_num [lamSeq, ρSeq],
        by norm_num [lamSeq, ρSeq]⟩)
    | 1 =>
      refine ⟨reducedState twoTriSIMP unitLoad1 (vec2 0 1), vec2 0 1, 0,
        isContSubprobOpt_twoTriSIMP_of_red
          (isContRedSubprobOpt_twoTriSIMP_zero_negFour_ge_eight (by norm_num)),
        isDiscSubprobOpt_twoTri_zeroOne_negFour_ge_eight (by norm_num), ?_⟩
      rw [hNormZeroOne]
      have hCond : ¬ ((1 : ℝ) ≤ (1 / 2) * τSeq 1) := by norm_num [τSeq]
      simp only [hCond, ↓reduceIte]
      exact ⟨by norm_num [τSeq], rfl, rfl, rfl, by norm_num [ρSeq]⟩
    | 2 =>
      refine ⟨reducedState twoTriSIMP unitLoad1 (vec2 0 (1 / 2)), vec2 0 (1 / 2), 0,
        isContSubprobOpt_twoTriSIMP_of_red
          isContRedSubprobOpt_twoTriSIMP_zero_negFour_eight_sixteen,
        isDiscSubprobOpt_twoTri_zeroHalf_negFour_eight_sixteen, ?_⟩
      rw [hNormZeroHalf]
      have hCond : (1 / 4 : ℝ) ≤ (1 / 2) * τSeq 2 := by norm_num [τSeq]
      simp only [hCond, ↓reduceIte]
      refine ⟨by norm_num [τSeq], rfl, rfl, ?_, rfl⟩
      exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by norm_num [lamSeq, ρSeq],
        by norm_num [lamSeq, ρSeq]⟩)
    | k + 3 =>
      refine ⟨reducedState twoTriSIMP unitLoad1 0, 0, 0,
        isContSubprobOpt_twoTriSIMP_of_red
          isContRedSubprobOpt_twoTriSIMP_zero_negFour_zero_sixteen,
        isDiscSubprobOpt_twoTri_zero_negFour_zero_sixteen, ?_⟩
      have hCond : (0 : ℝ) ≤ (1 / 2) * τSeq (k + 3) := by dsimp [τSeq]; positivity
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        hCond, ↓reduceIte, mul_zero, add_zero, smul_zero]
      exact ⟨by dsimp [τSeq]; ring, rfl, rfl, rfl, rfl⟩
  · exact ⟨4, by norm_num, lipschitzOnWith_reducedCompliance_twoTriSIMP (1 / 2)⟩
  · refine ⟨-8, fun j ↦ ?_⟩
    match j with
    | 0 =>
      rw [augLagrangianRed_apply, discreteTV_zero,
        reducedCompliance_twoTriSIMP (by norm_num : (0 : ℝ) ≤ vec2 0 1 0), inner_fin2,
        hNormZeroOne]
      norm_num [vSeq, wSeq, lamSeq, ρSeq]
    | 1 =>
      rw [augLagrangianRed_apply, discreteTV_zero,
        reducedCompliance_twoTriSIMP (by norm_num : (0 : ℝ) ≤ vec2 0 1 0), inner_fin2,
        hNormZeroOne]
      norm_num [vSeq, wSeq, lamSeq, ρSeq]
    | 2 =>
      rw [augLagrangianRed_apply, discreteTV_zero,
        reducedCompliance_twoTriSIMP (by norm_num : (0 : ℝ) ≤ vec2 0 1 0), inner_fin2,
        hNormZeroOne]
      norm_num [vSeq, wSeq, lamSeq, ρSeq]
    | 3 =>
      rw [augLagrangianRed_apply, discreteTV_zero,
        reducedCompliance_twoTriSIMP (by norm_num : (0 : ℝ) ≤ vec2 0 (1 / 2) 0), inner_fin2,
        hNormZeroHalf]
      norm_num [vSeq, wSeq, lamSeq, ρSeq]
    | k + 4 =>
      rw [augLagrangianRed_apply, discreteTV_zero,
        reducedCompliance_twoTriSIMP (by simp [vSeq] : (0 : ℝ) ≤ (vSeq (k + 4)) 0)]
      simp only [vSeq, wSeq, sub_self, inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]
      norm_num
  · refine tendsto_atTop_of_eventually_const (i₀ := 4) fun j hj ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp [vSeq, wSeq]
  · rw [Nat.add_zero, show ‖wSeq 1 - vSeq 1‖ ^ 2 = 1 from hNormZeroOne]
    norm_num [τSeq]
  · change ¬ (‖wSeq 2 - vSeq 2‖ ^ 2 ≤ (1 / 2) * τSeq 1)
    rw [show ‖wSeq 2 - vSeq 2‖ ^ 2 = 1 from hNormZeroOne]
    norm_num [τSeq]

end Discrepancy1

/-! ### 2. Funnel Contraction Sign and Factor (`sn-article.tex`, lines 424–430) -/

section Discrepancy2

/-- Disproof of the unshifted contraction factors `-ζ * (1 - β)` and `ζ * (1 - β)` for the funnel
width update, together with verification of the exact contraction factor `1 - ζ * (1 - β)`:
1. For every `β, ζ ∈ (0, 1)` and `τ > 0`, `(1 - ζ) * τ + ζ * β * τ > 0 > -ζ * (1 - β) * τ`, so
   `(1 - ζ) * τ + ζ * β * τ ≤ -ζ * (1 - β) * τ` is always false; the exact algebraic factor is
   `1 - ζ * (1 - β) ∈ (0, 1)`.
2. On `EuclideanSpace ℝ (Fin 2)` with `vMax = 1 / 2`, there exist valid parameters `β, ζ ∈ (0, 1)`,
   `τ > 0`, `w ∈ discreteFeasibleSet (1 / 2)`, and `v ∈ relaxedFeasibleSet (1 / 2)` satisfying the
   acceptance condition `‖w - v‖ ^ 2 ≤ β * τ` such that the updated funnel width
   `τ' = (1 - ζ) * τ + ζ * ‖w - v‖ ^ 2` violates both `τ' ≤ -ζ * (1 - β) * τ` and
   `τ' ≤ ζ * (1 - β) * τ`, while satisfying `τ' ≤ (1 - ζ * (1 - β)) * τ`. -/
theorem erratum_funnel_contraction_sign_and_factor_counterexample :
    (∀ β ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ Ioo (0 : ℝ) 1, ∀ τ : ℝ, 0 < τ →
      0 < (1 - ζ) * τ + ζ * β * τ ∧
      -ζ * (1 - β) * τ < 0 ∧
      ¬ ((1 - ζ) * τ + ζ * β * τ ≤ -ζ * (1 - β) * τ) ∧
      (1 - ζ) * τ + ζ * β * τ = (1 - ζ * (1 - β)) * τ ∧
      1 - ζ * (1 - β) ∈ Ioo (0 : ℝ) 1) ∧
    ∃ (vMax β ζ τ : ℝ) (w v : EuclideanSpace ℝ (Fin 2)),
      vMax ∈ Ioc 0 1 ∧ β ∈ Ioo 0 1 ∧ ζ ∈ Ioo 0 1 ∧ 0 < τ ∧
      w ∈ discreteFeasibleSet vMax ∧ v ∈ relaxedFeasibleSet vMax ∧
      ‖w - v‖ ^ 2 ≤ β * τ ∧
      ¬ ((1 - ζ) * τ + ζ * ‖w - v‖ ^ 2 ≤ -ζ * (1 - β) * τ) ∧
      ¬ ((1 - ζ) * τ + ζ * ‖w - v‖ ^ 2 ≤ ζ * (1 - β) * τ) ∧
      (1 - ζ) * τ + ζ * ‖w - v‖ ^ 2 ≤ (1 - ζ * (1 - β)) * τ := by
  refine ⟨fun β ⟨hβ0, hβ1⟩ ζ ⟨hζ0, hζ1⟩ τ hτ ↦ ?_, ?_⟩
  · have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
    have h1β : 0 < 1 - β := sub_pos.mpr hβ1
    have hLhsPos : 0 < (1 - ζ) * τ + ζ * β * τ := by positivity
    have hRhsNeg : -ζ * (1 - β) * τ < 0 := by nlinarith [mul_pos (mul_pos hζ0 h1β) hτ]
    refine ⟨hLhsPos, hRhsNeg, by linarith, by ring, ⟨?_, ?_⟩⟩
    · nlinarith [mul_lt_mul_of_pos_left h1β hζ0]
    · nlinarith [mul_pos hζ0 h1β]
  · refine ⟨1 / 2, 1 / 2, 1 / 4, 2, 0, vec2 (1 / 2) 0, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
      zero_mem_discreteFeasibleSet (by norm_num), vec2_half_zero_mem_relaxedFeasibleSet,
      ?_, ?_, ?_, ?_⟩
    · rw [norm_sq_fin2]; norm_num
    · rw [norm_sq_fin2]; norm_num
    · rw [norm_sq_fin2]; norm_num
    · rw [norm_sq_fin2]; norm_num

end Discrepancy2

/-! ### 3. Claim 1 Feasibility and Fixed-Multiplier Scope (`sn-article.tex`, lines 453–513) -/

section Discrepancy3

/-- On the $2$-element unit-square $P_1$ SIMP finite element discretization (`δ = 1 / 2`, `p = 1`,
`vMax = 1 / 2`, nonzero load), there exists a binary control `w ∈ {0, 1}^2` outside
`relaxedFeasibleSet (1 / 2)` (`w = ![1, 1]`, violating the volume constraint `w₀ + w₁ ≤ 1`) and
`ε = 1 / 2 > 0` such that for every multiplier `lam` and every `ρ : ℝ`, optimal solutions of the
continuous ADMM subproblem exist yet every optimal solution satisfies `ε < ‖vStar - w‖`; thus
high-penalty concentration around `w` requires `w ∈ relaxedFeasibleSet vMax`. -/
theorem erratum_claim1_infeasible_w_counterexample :
    let A := simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode (1 / 2) 1
    ∃ (f : EuclideanSpace ℝ (Fin 1)) (vMax ε : ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      f ≠ 0 ∧ vMax ∈ Ioc 0 1 ∧ 0 < ε ∧ IsBinaryControl w ∧ w ∉ relaxedFeasibleSet vMax ∧
      ∀ lam : EuclideanSpace ℝ (Fin 2),
        (∀ ρ : ℝ, ∃ uStar vStar, IsContSubprobOpt A f vMax ρ w lam uStar vStar) ∧
        (∀ ρ : ℝ, ∀ vStar : EuclideanSpace ℝ (Fin 2),
          IsContRedSubprobOpt (reducedCompliance A f) vMax ρ w lam vStar → ε < ‖vStar - w‖) ∧
        ¬ (∃ ρBar : ℝ, ∀ ρ ≥ ρBar, ∀ uStar vStar,
          IsContSubprobOpt A f vMax ρ w lam uStar vStar → ‖vStar - w‖ < ε) := by
  refine ⟨unitLoad1, 1 / 2, 1 / 2, vec2 1 1, unitLoad1_ne_zero, ⟨by norm_num, by norm_num⟩,
    by norm_num, ?_, ?_, fun lam ↦ ?_⟩
  · rw [isBinaryControl_iff]
    exact Fin.forall_fin_two.mpr
      ⟨(isBinary_iff _).mpr (Or.inr rfl), (isBinary_iff _).mpr (Or.inr rfl)⟩
  · rw [mem_relaxedFeasibleSet_iff, isVolumeFeasible_iff]
    rintro ⟨_, hVol⟩
    norm_num [Fin.sum_univ_two] at hVol
  · have hDist : ∀ v ∈ (relaxedFeasibleSet (1 / 2) : Set (EuclideanSpace ℝ (Fin 2))),
        (1 / 2 : ℝ) < ‖v - vec2 1 1‖ := fun v hv ↦ by
      have hVol := isVolumeFeasible_iff.mp (mem_relaxedFeasibleSet_iff.mp hv).2
      simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat] at hVol
      have hSq : (1 / 2 : ℝ) ≤ ‖v - vec2 1 1‖ ^ 2 := by
        rw [norm_sq_fin2]
        simp only [PiLp.sub_apply, vec2_zero_apply, vec2_one_apply]
        nlinarith [sq_nonneg ((1 - v 0) - (1 - v 1))]
      have hNormNonneg : 0 ≤ ‖v - vec2 1 1‖ := norm_nonneg _
      nlinarith
    refine ⟨fun ρ ↦ exists_isContSubprobOpt_twoTriSIMP (by norm_num) ρ (vec2 1 1) lam,
      fun ρ vStar hvStar ↦ hDist vStar (isContRedSubprobOpt_iff.mp hvStar).1, ?_⟩
    rintro ⟨ρBar, hClaim⟩
    obtain ⟨uStar, vStar, hOpt⟩ :=
      exists_isContSubprobOpt_twoTriSIMP (vMax := 1 / 2) (by norm_num) ρBar (vec2 1 1) lam
    have hLt := hClaim ρBar le_rfl uStar vStar hOpt
    have hGt := hDist vStar (isContSubprobOpt_iff.mp hOpt).2.1
    linarith

/-- Even when `w ∈ discreteFeasibleSet (1 / 2)` (hence `w ∈ relaxedFeasibleSet (1 / 2)`),
high-penalty concentration of the continuous ADMM subproblem around `w` requires the multiplier
`lam` to be held fixed rather than growing linearly with `ρ`: on the $2$-element unit-square $P_1$
SIMP finite element discretization, for `w = 0 ∈ discreteFeasibleSet (1 / 2)`, `d = ![2, 0] ≠ 0`,
and `ε = 1 / 2 > 0`, every optimal solution with scaled multiplier `ρ • d` satisfies
`ε ≤ ‖vStar - w‖` for all `ρ ≥ 5`. -/
theorem erratum_claim1_unbounded_lam_counterexample :
    let A := simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode (1 / 2) 1
    ∃ (f : EuclideanSpace ℝ (Fin 1)) (vMax ε : ℝ) (w d : EuclideanSpace ℝ (Fin 2)),
      f ≠ 0 ∧ vMax ∈ Ioc 0 1 ∧ 0 < ε ∧ w ∈ discreteFeasibleSet vMax ∧ d ≠ 0 ∧
      (∀ ρ : ℝ, ∃ uStar vStar, IsContSubprobOpt A f vMax ρ w (ρ • d) uStar vStar) ∧
      (∀ ρ ≥ 5, ∀ vStar : EuclideanSpace ℝ (Fin 2),
        IsContRedSubprobOpt (reducedCompliance A f) vMax ρ w (ρ • d) vStar →
          ε ≤ ‖vStar - w‖) ∧
      ¬ (∃ ρBar : ℝ, ∀ ρ ≥ ρBar, ∀ uStar vStar,
        IsContSubprobOpt A f vMax ρ w (ρ • d) uStar vStar → ‖vStar - w‖ < ε) := by
  have hdNe : vec2 2 0 ≠ 0 := by
    intro h
    have h0 : vec2 2 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (· 0) h
    norm_num at h0
  have hFar : ∀ ρ ≥ (5 : ℝ), ∀ vStar : EuclideanSpace ℝ (Fin 2),
      IsContRedSubprobOpt (reducedCompliance twoTriSIMP unitLoad1)
        (1 / 2) ρ 0 (ρ • vec2 2 0) vStar → (1 / 2 : ℝ) ≤ ‖vStar - 0‖ := by
    intro ρ hρ vStar hOpt
    by_contra hLt
    push Not at hLt
    rw [sub_zero] at hLt
    rcases isContRedSubprobOpt_iff.mp hOpt with ⟨hvStar, hMin⟩
    have hvStarRel := isRelaxedControl_iff.mp (mem_relaxedFeasibleSet_iff.mp hvStar).1
    have hvStar0 : 0 ≤ vStar 0 := (hvStarRel 0).1
    have hvStar01 : vStar 0 ≤ 1 := (hvStarRel 0).2
    have hCoordLt : vStar 0 < 1 / 2 := (le_abs_self _).trans_lt
      ((abs_apply_le_norm_fin2 vStar 0).trans_lt hLt)
    have hCmp := hMin (vec2 1 0) vec2_one_zero_mem_relaxedFeasibleSet
    rw [contSubprobRedObj_apply, contSubprobRedObj_apply,
      reducedCompliance_twoTriSIMP hvStar0,
      reducedCompliance_twoTriSIMP (by norm_num : (0 : ℝ) ≤ vec2 1 0 0),
      inner_fin2, inner_fin2, norm_sq_fin2, norm_sq_fin2] at hCmp
    simp only [PiLp.smul_apply, smul_eq_mul, vec2_zero_apply, vec2_one_apply, zero_sub,
      PiLp.neg_apply, mul_zero, zero_mul, add_zero, neg_sq] at hCmp
    have hCompLow : 2 ≤ 4 / (1 + vStar 0) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 + vStar 0)]
      linarith
    have hSqNonneg : 0 ≤ ρ / 2 * ((vStar 0) ^ 2 + (vStar 1) ^ 2) := by positivity
    nlinarith
  refine ⟨unitLoad1, 1 / 2, 1 / 2, 0, vec2 2 0, unitLoad1_ne_zero, ⟨by norm_num, by norm_num⟩,
    by norm_num, zero_mem_discreteFeasibleSet (by norm_num), hdNe,
    fun ρ ↦ exists_isContSubprobOpt_twoTriSIMP (by norm_num) ρ 0 (ρ • vec2 2 0), hFar, ?_⟩
  rintro ⟨ρBar, hClaim⟩
  let ρ := max ρBar 5
  obtain ⟨uStar, vStar, hOpt⟩ :=
    exists_isContSubprobOpt_twoTriSIMP (vMax := 1 / 2) (by norm_num) ρ 0 (ρ • vec2 2 0)
  have hRed : IsContRedSubprobOpt (reducedCompliance twoTriSIMP unitLoad1)
      (1 / 2) ρ 0 (ρ • vec2 2 0) vStar :=
    ((isContSubprobOpt_iff_isContRedSubprobOpt fun _ hv ↦
      isUnit_twoTriSIMP_of_mem_relaxedFeasibleSet hv).mp hOpt).2
  linarith [hClaim ρ (le_max_left _ _) uStar vStar hOpt, hFar ρ (le_max_right _ _) vStar hRed]

end Discrepancy3

/-! ### 4. Scaled Multiplier in Claim 2 (`sn-article.tex`, lines 515–561; lines 539, 550) -/

section Discrepancy4

/-- On `EuclideanSpace ℝ (Fin 2)` with `vMax = 1 / 2`, `α = 1 / 10 > 0`, unit grid edge weights,
`vStar = 0 ∈ relaxedFeasibleSet (1 / 2)`, and `lam = ![-2, 0]`:
1. `w = 0 ∈ discreteFeasibleSet (1 / 2)` is the unique minimizer of `‖vStar - w‖ ^ 2` over
   `discreteFeasibleSet (1 / 2)`.
2. For the `ρ`-scaled auxiliary expression `G_ρ(w) = discreteTV α adj s w + ρ * ⟪lam, w - vStar⟫_ℝ`,
   differences `G_ρ(w₁) - G_ρ(w₂)` are not bounded above on `discreteFeasibleSet (1 / 2)` by any
   constant `GBar` independent of `ρ > 0`.
3. For every `ρ ≥ 1`, optimal solutions `wStar` of the `ρ`-scaled discrete subproblem
   `IsDiscSubprobOpt α adj s (1 / 2) ρ vStar (ρ • lam) wStar` exist yet never minimize
   `‖vStar - w‖ ^ 2` over `discreteFeasibleSet (1 / 2)`.
4. By contrast, under the unscaled multiplier `lam` of `discSubprobObj`, for every `ρ ≥ 5` every
   optimal solution of `IsDiscSubprobOpt α adj s (1 / 2) ρ vStar lam wStar` minimizes
   `‖vStar - w‖ ^ 2` over `discreteFeasibleSet (1 / 2)`. -/
theorem erratum_claim2_scaled_multiplier_counterexample :
    ∃ (α vMax : ℝ) (adj : Fin 2 → Finset (Fin 2)) (s : Fin 2 → Fin 2 → ℝ)
      (vStar lam : EuclideanSpace ℝ (Fin 2)),
      0 < α ∧ IsGridEdgeWeight adj s ∧ vMax ∈ Ioc 0 1 ∧
      vStar ∈ relaxedFeasibleSet vMax ∧
      ((0 : EuclideanSpace ℝ (Fin 2)) ∈ discreteFeasibleSet vMax ∧
        ∀ w ∈ discreteFeasibleSet vMax, w ≠ 0 → ‖vStar - 0‖ ^ 2 < ‖vStar - w‖ ^ 2) ∧
      ¬ (∃ GBar : ℝ, ∀ ρ > 0, ∀ w₁ ∈ discreteFeasibleSet vMax, ∀ w₂ ∈ discreteFeasibleSet vMax,
        (discreteTV α adj s w₁ + ρ * ⟪lam, w₁ - vStar⟫_ℝ) -
          (discreteTV α adj s w₂ + ρ * ⟪lam, w₂ - vStar⟫_ℝ) ≤ GBar) ∧
      (∀ ρ ≥ 1, (∃ wStar, IsDiscSubprobOpt α adj s vMax ρ vStar (ρ • lam) wStar) ∧
        ∀ wStar : EuclideanSpace ℝ (Fin 2),
          IsDiscSubprobOpt α adj s vMax ρ vStar (ρ • lam) wStar →
            ¬ (∀ w ∈ discreteFeasibleSet vMax, ‖vStar - wStar‖ ^ 2 ≤ ‖vStar - w‖ ^ 2)) ∧
      ¬ (∃ ρBar > 0, ∀ ρ ≥ ρBar, ∀ wStar : EuclideanSpace ℝ (Fin 2),
        IsDiscSubprobOpt α adj s vMax ρ vStar (ρ • lam) wStar →
          ∀ w ∈ discreteFeasibleSet vMax, ‖vStar - wStar‖ ^ 2 ≤ ‖vStar - w‖ ^ 2) ∧
      (∀ ρ ≥ 5, ∀ wStar : EuclideanSpace ℝ (Fin 2),
        IsDiscSubprobOpt α adj s vMax ρ vStar lam wStar →
          ∀ w ∈ discreteFeasibleSet vMax, ‖vStar - wStar‖ ^ 2 ≤ ‖vStar - w‖ ^ 2) := by
  have hZeroMem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ discreteFeasibleSet (1 / 2) :=
    zero_mem_discreteFeasibleSet (by norm_num)
  have hStrictGap : ∀ w ∈ (discreteFeasibleSet (1 / 2) : Set (EuclideanSpace ℝ (Fin 2))),
      w ≠ 0 →
        ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 <
          ‖(0 : EuclideanSpace ℝ (Fin 2)) - w‖ ^ 2 := by
    intro w hw hne
    have hOne := one_le_norm_sub_sq_of_mem_discreteFeasibleSet_ne hZeroMem hw hne.symm
    simpa using lt_of_lt_of_le zero_lt_one hOne
  have hScaledFail : ∀ ρ ≥ (1 : ℝ),
      (∃ wStar, IsDiscSubprobOpt (1 / 10) twoTriAdj unitWeights
        (1 / 2) ρ 0 (ρ • vec2 (-2) 0) wStar) ∧
      ∀ wStar : EuclideanSpace ℝ (Fin 2),
        IsDiscSubprobOpt (1 / 10) twoTriAdj unitWeights (1 / 2) ρ 0 (ρ • vec2 (-2) 0) wStar →
          ¬ (∀ w ∈ discreteFeasibleSet (1 / 2),
            ‖(0 : EuclideanSpace ℝ (Fin 2)) - wStar‖ ^ 2 ≤
              ‖(0 : EuclideanSpace ℝ (Fin 2)) - w‖ ^ 2) := by
    intro ρ hρ
    refine ⟨exists_isDiscSubprobOpt (1 / 10) twoTriAdj unitWeights (by norm_num) ρ 0
      (ρ • vec2 (-2) 0), fun wStar hOpt hMinNorm ↦ ?_⟩
    have hwStarZero : wStar = 0 := by
      by_contra hne
      linarith [hMinNorm 0 hZeroMem,
        hStrictGap wStar (isDiscSubprobOpt_iff.mp hOpt).1 hne]
    subst hwStarZero
    have hCmp := (isDiscSubprobOpt_iff.mp hOpt).2 (vec2 1 0) vec2_one_zero_mem_discreteFeasibleSet
    rw [discSubprobObj_apply, discSubprobObj_apply, discreteTV_zero, discreteTV_twoTri,
      inner_fin2, inner_fin2, norm_sq_fin2, norm_sq_fin2] at hCmp
    simp only [PiLp.smul_apply, smul_eq_mul, vec2_zero_apply, vec2_one_apply, sub_zero,
      PiLp.zero_apply, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hCmp
    norm_num at hCmp
    linarith
  refine ⟨1 / 10, 1 / 2, twoTriAdj, unitWeights, 0, vec2 (-2) 0, by norm_num,
    isGridEdgeWeight_twoTri, ⟨by norm_num, by norm_num⟩,
    zero_mem_relaxedFeasibleSet (by norm_num), ⟨hZeroMem, hStrictGap⟩, ?_, hScaledFail, ?_, ?_⟩
  · rintro ⟨GBar, hGBar⟩
    let ρ := max 1 ((GBar + 1) / 2)
    have hρPos : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hBound := hGBar ρ hρPos 0 hZeroMem (vec2 1 0) vec2_one_zero_mem_discreteFeasibleSet
    rw [discreteTV_zero, discreteTV_twoTri, inner_fin2, inner_fin2] at hBound
    simp only [vec2_zero_apply, vec2_one_apply, PiLp.zero_apply, sub_zero,
      mul_zero, add_zero] at hBound
    norm_num at hBound
    have hHalf : (GBar + 1) / 2 ≤ ρ := le_max_right _ _
    linarith
  · rintro ⟨ρBar, _, hClaim2⟩
    let ρ := max ρBar 1
    obtain ⟨wStar, hOpt⟩ := (hScaledFail ρ (le_max_right _ _)).1
    exact (hScaledFail ρ (le_max_right _ _)).2 wStar hOpt
      (hClaim2 ρ (le_max_left _ _) wStar hOpt)
  · intro ρ hρ wStar hOpt
    rcases isDiscSubprobOpt_iff.mp hOpt with ⟨hwStar, hMinObj⟩
    have hwStarEq : wStar = 0 := by
      rcases mem_discreteFeasibleSet_half_cases hwStar with rfl | rfl | rfl
      · rfl
      · exfalso
        have hCmp := hMinObj 0 hZeroMem
        rw [discSubprobObj_apply, discSubprobObj_apply, discreteTV_twoTri, discreteTV_zero,
          inner_fin2, inner_fin2, norm_sq_fin2] at hCmp
        simp only [vec2_zero_apply, vec2_one_apply, PiLp.zero_apply, sub_zero,
          mul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] at hCmp
        norm_num at hCmp
        linarith
      · exfalso
        have hCmp := hMinObj 0 hZeroMem
        rw [discSubprobObj_apply, discSubprobObj_apply, discreteTV_twoTri, discreteTV_zero,
          inner_fin2, inner_fin2, norm_sq_fin2] at hCmp
        simp only [vec2_zero_apply, vec2_one_apply, PiLp.zero_apply, sub_zero,
          mul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] at hCmp
        norm_num at hCmp
        linarith
    subst hwStarEq
    intro w _
    simp

end Discrepancy4

/-! ### 5. Section 2 Sign, Scaling, and Algorithm 1 Mismatch (`sn-article.tex`, lines 250–328) -/

section Discrepancy5

/-- On the $2$-element unit-square $P_1$ SIMP finite element discretization (`twoTriSIMP`,
`unitLoad1`, `twoTriAdj`, `unitWeights`, `vMax = 1 / 2`, `α = 1 / 10`), documents the Section 2
sign and scaling discrepancy between Eq. `(4)` (`sn-article.tex`, lines 250–256), Eqs. `(5)`–`(6)`
(`sn-article.tex`, lines 260–285), Algorithm 1 (`line 320`), and the Appendix (`lines 389–561`):
1. At feasible `(v₀ = ![1, 0], w₀ = 0, lam₀ = ![2, 0])` and `u₀ = reducedState A f v₀`,
   `augLagrangianSec2Full` (Eq. `(4)`) equals `augLagrangianFull ... (ρ • lam₀)` yet disagrees with
   `augLagrangianFull ... (-(ρ • lam₀))` (which matches Eqs. `(5)`–`(6)`) at `ρ = 1`, and at
   `ρ = 2` disagrees with the unscaled Appendix Lagrangian `augLagrangianFull ... lam₀`.
2. Under Eq. `(5)` (`IsContSubprobSec2Opt`), Claim 1 fails even for feasible
   `w₁ = 0 ∈ discreteFeasibleSet (1 / 2)` and fixed `lam₁ = ![-2, 0]`: solutions exist for all
   `ρ ≥ 0`, yet for every `ρ ≥ 2` any `vStar` solving `IsContRedSubprobSec2Opt` satisfies
   `(1 / 2 : ℝ) ≤ ‖vStar - w₁‖`.
3. Under Eq. `(6)` (`IsDiscSubprobSec2Opt`), Claim 2 fails even for feasible
   `v₂ = 0 ∈ relaxedFeasibleSet (1 / 2)` and fixed `lam₂ = ![2, 0]`: `w₂ = 0` uniquely minimizes
   `‖v₂ - w‖ ^ 2` over `discreteFeasibleSet (1 / 2)`, yet for every `ρ ≥ 1` solutions of
   `IsDiscSubprobSec2Opt` exist and never minimize `‖v₂ - w‖ ^ 2`. -/
theorem erratum_v2_sec2_sign_and_scaling_mismatch :
    let A := simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode (1 / 2) 1
    ∃ (f : EuclideanSpace ℝ (Fin 1)) (α vMax : ℝ)
      (adj : Fin 2 → Finset (Fin 2)) (s : Fin 2 → Fin 2 → ℝ)
      (u₀ : EuclideanSpace ℝ (Fin 1)) (v₀ w₀ lam₀ : EuclideanSpace ℝ (Fin 2))
      (ε : ℝ) (w₁ lam₁ v₂ w₂ lam₂ : EuclideanSpace ℝ (Fin 2)),
      f ≠ 0 ∧ 0 < α ∧ IsGridEdgeWeight adj s ∧ vMax ∈ Ioc 0 1 ∧
      IsStateSol A f v₀ u₀ ∧ v₀ ∈ relaxedFeasibleSet vMax ∧ w₀ ∈ discreteFeasibleSet vMax ∧
      augLagrangianSec2Full f α adj s 1 u₀ v₀ w₀ lam₀ =
        augLagrangianFull f α adj s 1 u₀ v₀ w₀ ((1 : ℝ) • lam₀) ∧
      augLagrangianSec2Full f α adj s 1 u₀ v₀ w₀ lam₀ ≠
        augLagrangianFull f α adj s 1 u₀ v₀ w₀ (-((1 : ℝ) • lam₀)) ∧
      (∀ ρ uStar vStar, IsContSubprobSec2Opt A f vMax ρ w₀ lam₀ uStar vStar ↔
        IsContSubprobOpt A f vMax ρ w₀ (-(ρ • lam₀)) uStar vStar) ∧
      (∀ ρ wStar, IsDiscSubprobSec2Opt α adj s vMax ρ v₀ lam₀ wStar ↔
        IsDiscSubprobOpt α adj s vMax ρ v₀ (-(ρ • lam₀)) wStar) ∧
      augLagrangianSec2Full f α adj s 2 u₀ v₀ w₀ lam₀ =
        augLagrangianFull f α adj s 2 u₀ v₀ w₀ ((2 : ℝ) • lam₀) ∧
      augLagrangianSec2Full f α adj s 2 u₀ v₀ w₀ lam₀ ≠
        augLagrangianFull f α adj s 2 u₀ v₀ w₀ lam₀ ∧
      w₁ ∈ discreteFeasibleSet vMax ∧ 0 < ε ∧
      (∀ ρ ≥ (0 : ℝ), ∃ uStar vStar,
        IsContSubprobSec2Opt A f vMax ρ w₁ lam₁ uStar vStar) ∧
      (∀ ρ ≥ (2 : ℝ), ∀ vStar : EuclideanSpace ℝ (Fin 2),
        IsContRedSubprobSec2Opt (reducedCompliance A f) vMax ρ w₁ lam₁ vStar →
          ε ≤ ‖vStar - w₁‖) ∧
      ¬ (∃ ρBar : ℝ, ∀ ρ ≥ ρBar, ∀ uStar vStar,
        IsContSubprobSec2Opt A f vMax ρ w₁ lam₁ uStar vStar → ‖vStar - w₁‖ < ε) ∧
      v₂ ∈ relaxedFeasibleSet vMax ∧
      (w₂ ∈ discreteFeasibleSet vMax ∧
        ∀ w ∈ discreteFeasibleSet vMax, w ≠ w₂ → ‖v₂ - w₂‖ ^ 2 < ‖v₂ - w‖ ^ 2) ∧
      (∀ ρ ≥ (1 : ℝ), (∃ wStar, IsDiscSubprobSec2Opt α adj s vMax ρ v₂ lam₂ wStar) ∧
        ∀ wStar : EuclideanSpace ℝ (Fin 2),
          IsDiscSubprobSec2Opt α adj s vMax ρ v₂ lam₂ wStar →
            ¬ (∀ w ∈ discreteFeasibleSet vMax, ‖v₂ - wStar‖ ^ 2 ≤ ‖v₂ - w‖ ^ 2)) ∧
      ¬ (∃ ρBar > (0 : ℝ), ∀ ρ ≥ ρBar, ∀ wStar : EuclideanSpace ℝ (Fin 2),
        IsDiscSubprobSec2Opt α adj s vMax ρ v₂ lam₂ wStar →
          ∀ w ∈ discreteFeasibleSet vMax, ‖v₂ - wStar‖ ^ 2 ≤ ‖v₂ - w‖ ^ 2) := by
  have hZeroMem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ discreteFeasibleSet (1 / 2) :=
    zero_mem_discreteFeasibleSet (by norm_num)
  have hStrictGap : ∀ w ∈ (discreteFeasibleSet (1 / 2) : Set (EuclideanSpace ℝ (Fin 2))),
      w ≠ 0 →
        ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ^ 2 <
          ‖(0 : EuclideanSpace ℝ (Fin 2)) - w‖ ^ 2 := by
    intro w hw hne
    have hOne := one_le_norm_sub_sq_of_mem_discreteFeasibleSet_ne hZeroMem hw hne.symm
    simpa using lt_of_lt_of_le zero_lt_one hOne
  have hDiscFail : ∀ ρ ≥ (1 : ℝ),
      (∃ wStar, IsDiscSubprobSec2Opt (1 / 10) twoTriAdj unitWeights
        (1 / 2) ρ 0 (vec2 2 0) wStar) ∧
      ∀ wStar : EuclideanSpace ℝ (Fin 2),
        IsDiscSubprobSec2Opt (1 / 10) twoTriAdj unitWeights (1 / 2) ρ 0 (vec2 2 0) wStar →
          ¬ (∀ w ∈ discreteFeasibleSet (1 / 2),
            ‖(0 : EuclideanSpace ℝ (Fin 2)) - wStar‖ ^ 2 ≤
              ‖(0 : EuclideanSpace ℝ (Fin 2)) - w‖ ^ 2) := by
    intro ρ hρ
    refine ⟨exists_isDiscSubprobSec2Opt (1 / 10) twoTriAdj unitWeights (by norm_num) ρ 0
      (vec2 2 0), fun wStar hOpt hMinNorm ↦ ?_⟩
    have hwStarZero : wStar = 0 := by
      by_contra hne
      linarith [hMinNorm 0 hZeroMem,
        hStrictGap wStar (isDiscSubprobSec2Opt_iff.mp hOpt).1 hne]
    subst hwStarZero
    have hCmp := (isDiscSubprobSec2Opt_iff.mp hOpt).2 (vec2 1 0)
      vec2_one_zero_mem_discreteFeasibleSet
    rw [discSubprobSec2Obj_apply, discSubprobSec2Obj_apply, discreteTV_zero, discreteTV_twoTri,
      norm_sq_fin2, norm_sq_fin2] at hCmp
    simp only [PiLp.sub_apply, PiLp.zero_apply, vec2_zero_apply, vec2_one_apply] at hCmp
    norm_num at hCmp
    linarith
  let u₀ := reducedState twoTriSIMP unitLoad1 (vec2 1 0)
  refine ⟨unitLoad1, 1 / 10, 1 / 2, twoTriAdj, unitWeights, u₀, vec2 1 0, 0, vec2 2 0,
    1 / 2, 0, vec2 (-2) 0, 0, 0, vec2 2 0, unitLoad1_ne_zero, by norm_num,
    isGridEdgeWeight_twoTri, ⟨by norm_num, by norm_num⟩,
    isStateSol_reducedState (isUnit_twoTriSIMP_of_mem_relaxedFeasibleSet
      vec2_one_zero_mem_relaxedFeasibleSet),
    vec2_one_zero_mem_relaxedFeasibleSet, hZeroMem, ?_, ?_, ?_, ?_, ?_, ?_,
    hZeroMem, by norm_num, ?_, ?_, ?_, zero_mem_relaxedFeasibleSet (by norm_num),
    ⟨hZeroMem, hStrictGap⟩, hDiscFail, ?_⟩
  · exact augLagrangianSec2Full_eq_augLagrangianFull_smul _ _ _ _ _ _ _ _ _
  · intro hEq
    rw [augLagrangianSec2Full_apply, augLagrangianFull_apply, discreteTV_zero,
      inner_fin2, norm_sq_fin2, norm_sq_fin2, norm_sq_fin2] at hEq
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.sub_apply,
      PiLp.zero_apply, vec2_zero_apply, vec2_one_apply] at hEq
    norm_num at hEq
    linarith
  · intro ρ uStar vStar
    exact isContSubprobSec2Opt_iff_isContSubprobOpt_neg_smul
  · intro ρ wStar
    exact isDiscSubprobSec2Opt_iff_isDiscSubprobOpt_neg_smul
  · exact augLagrangianSec2Full_eq_augLagrangianFull_smul _ _ _ _ _ _ _ _ _
  · intro hEq
    rw [augLagrangianSec2Full_apply, augLagrangianFull_apply, discreteTV_zero,
      inner_fin2, norm_sq_fin2, norm_sq_fin2, norm_sq_fin2] at hEq
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, vec2_zero_apply,
      vec2_one_apply] at hEq
    norm_num at hEq
    linarith
  · intro ρ _
    exact exists_isContSubprobSec2Opt_twoTriSIMP (by norm_num) ρ 0 (vec2 (-2) 0)
  · intro ρ hρ vStar hvStar
    rw [eq_vec2_one_zero_of_isContRedSubprobSec2Opt_zero_negTwo hρ hvStar]
    have hSq : ‖vec2 1 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_sq_fin2]; simp
    have hNonneg : 0 ≤ ‖vec2 1 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
    nlinarith
  · rintro ⟨ρBar, hClaim⟩
    let ρ := max ρBar 2
    obtain ⟨uStar, vStar, hOpt⟩ :=
      exists_isContSubprobSec2Opt_twoTriSIMP (vMax := 1 / 2) (by norm_num) ρ 0 (vec2 (-2) 0)
    have hRed := (isContSubprobSec2Opt_iff_isContRedSubprobSec2Opt fun _ hv ↦
      isUnit_twoTriSIMP_of_mem_relaxedFeasibleSet hv).mp hOpt |>.2
    have hEq := eq_vec2_one_zero_of_isContRedSubprobSec2Opt_zero_negTwo (le_max_right _ _) hRed
    have hLt := hClaim ρ (le_max_left _ _) uStar vStar hOpt
    rw [hEq] at hLt
    have hSq : ‖vec2 1 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_sq_fin2]; simp
    have hNonneg : 0 ≤ ‖vec2 1 0 - (0 : EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
    nlinarith
  · rintro ⟨ρBar, _, hClaim2⟩
    let ρ := max ρBar 1
    obtain ⟨wStar, hOpt⟩ := (hDiscFail ρ (le_max_right _ _)).1
    exact (hDiscFail ρ (le_max_right _ _)).2 wStar hOpt
      (hClaim2 ρ (le_max_left _ _) wStar hOpt)

/-- On the $2$-element unit-square $P_1$ SIMP finite element discretization (`twoTriSIMP`,
`unitLoad1`, `twoTriAdj`, `unitWeights`, `vMax = 1 / 2`, `α = 1 / 10`, `β = 1 / 3`, `ζ = 1 / 2`,
`γ = 2`, `c = 2`), there exists an exact `IsFunnelADMMRunSec2` trajectory (`vSeq j = ![1, 0]`,
`wSeq j = 0`, `lamSeq j = ![-2, 0]`, `τSeq j = 2`, `ρSeq j = 2 ^ (j + 1)`) satisfying
`LipschitzOnWith 4 (reducedCompliance twoTriSIMP unitLoad1) (relaxedFeasibleSet (1 / 2))` and
lower-bounded `augLagrangianSec2Red` (`2 + 5 * 2 ^ j ≥ 2`), where every step is rejected so
`ρSeq j → +∞` while `‖wSeq j - vSeq j‖ ^ 2 = 1` fails to converge to `0`. -/
theorem erratum_v2_sec2_algorithm_nonconvergence_counterexample :
    let A := simpEllipticOperator unitSquareTwoTriIncidence unitSquareTwoTriMesh
      unitSquareSouthEastNode (1 / 2) 1
    ∃ (f : EuclideanSpace ℝ (Fin 1)) (α vMax β ζ γ c : ℝ)
      (adj : Fin 2 → Finset (Fin 2)) (s : Fin 2 → Fin 2 → ℝ)
      (vSeq wSeq lamSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (τSeq ρSeq : ℕ → ℝ),
      f ≠ 0 ∧ 0 < α ∧ IsGridEdgeWeight adj s ∧ vMax ∈ Ioc 0 1 ∧
      β ∈ Ioo 0 1 ∧ ζ ∈ Ioo 0 1 ∧ 1 < γ ∧ 1 < c ∧ 0 < ρSeq 0 ∧
      IsFunnelADMMRunSec2 (reducedCompliance A f) α adj s vMax γ β ζ c
        vSeq wSeq lamSeq τSeq ρSeq ∧
      LipschitzOnWith 4 (reducedCompliance A f) (relaxedFeasibleSet vMax) ∧
      BddBelow (Set.range fun j ↦
        augLagrangianSec2Red (reducedCompliance A f) α adj s (ρSeq j)
          (vSeq j) (wSeq j) (lamSeq j)) ∧
      (∀ j : ℕ, ‖wSeq j - vSeq j‖ ^ 2 = 1) ∧
      Filter.Tendsto ρSeq Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto (fun j : ℕ ↦ ‖wSeq j - vSeq j‖ ^ 2) Filter.atTop (nhds 0) := by
  let vSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ vec2 1 0
  let wSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let lamSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ vec2 (-2) 0
  let τSeq : ℕ → ℝ := fun _ ↦ 2
  let ρSeq : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (j + 1)
  have hNormZeroOne : ‖(0 : EuclideanSpace ℝ (Fin 2)) - vec2 1 0‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]; simp
  refine ⟨unitLoad1, 1 / 10, 1 / 2, 1 / 3, 1 / 2, 2, 2, twoTriAdj, unitWeights,
    vSeq, wSeq, lamSeq, τSeq, ρSeq, unitLoad1_ne_zero, by norm_num, isGridEdgeWeight_twoTri,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num [ρSeq], ?_,
    lipschitzOnWith_reducedCompliance_twoTriSIMP (1 / 2), ?_,
    fun _ ↦ hNormZeroOne, ?_, ?_⟩
  · refine ⟨vec2_one_zero_mem_relaxedFeasibleSet, zero_mem_discreteFeasibleSet (by norm_num),
      ?_, fun j ↦ ?_⟩
    · rw [admmFunnelInit_apply, hNormZeroOne]; norm_num [τSeq]
    · have hRhoNonneg : 0 ≤ ρSeq j := by dsimp [ρSeq]; positivity
      rw [isFunnelADMMStepSec2_iff]
      refine ⟨vec2 1 0, 0,
        isContRedSubprobSec2Opt_twoTriSIMP_zero_negTwo_oneZero hRhoNonneg,
        isDiscSubprobSec2Opt_twoTri_oneZero_negTwo_zero hRhoNonneg,
        Or.inr ⟨?_, rfl, rfl, rfl, rfl, ?_⟩⟩
      · rw [hNormZeroOne]; norm_num [τSeq]
      · dsimp [ρSeq]; ring
  · refine ⟨2, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [augLagrangianSec2Red_apply, discreteTV_zero,
      reducedCompliance_twoTriSIMP (by norm_num : (0 : ℝ) ≤ vec2 1 0 0),
      norm_sq_fin2, norm_sq_fin2]
    simp only [vSeq, wSeq, lamSeq, PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply,
      vec2_zero_apply, vec2_one_apply]
    have hPow : (0 : ℝ) ≤ ρSeq j := by dsimp [ρSeq]; positivity
    norm_num
    linarith
  · have hEq : ρSeq = fun j : ℕ ↦ 2 * (2 : ℝ) ^ j := funext fun j ↦ by dsimp [ρSeq]; ring
    rw [hEq]
    exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  · intro hLim
    have hEqFun : (fun j : ℕ ↦ ‖wSeq j - vSeq j‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ hNormZeroOne
    have hOne : Filter.Tendsto (fun j : ℕ ↦ ‖wSeq j - vSeq j‖ ^ 2) Filter.atTop (nhds 1) := by
      rw [hEqFun]
      exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique hOne hLim)

end Discrepancy5

end Papers.arxiv_2509_19888
