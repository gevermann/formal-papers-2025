module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russell Gabrys, Stefan Sremac, "A Convex
   Optimization Approach to the Discrete Hanging Chain Problem", arXiv:2510.20917,
   https://arxiv.org/abs/2510.20917v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20917.ConvexFormulation
public import PaperLib.Optimization.NonlinearProgramming.ConvexKKT

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# KKT Optimality Conditions and Univariate Multiplier Equation

Formalizes the Karush–Kuhn–Tucker sufficiency and multiplier algebra from Section 4
(`24HangingChain.tex:235-264`, `\label{eq:kkt1}`–`\label{eq:yi}`) together with the analytic
properties of the univariate multiplier equation `ϕ(μ) = 0` (`24HangingChain.tex:334-364`) from
Gabrys and Sremac, *A Convex Optimization Approach to the Discrete Hanging Chain Problem*
(`arXiv:2510.20917v1`).

## Main declarations

- `Papers.arxiv_2510_20917.isKKTPoint_isMinOn_of_convex`: global optimality of KKT points for
  differentiable convex nonlinear programs on a convex domain (Beck 2023, Theorem 11.12).
- `Papers.arxiv_2510_20917.ChainParams.IsChainKKT`: explicit KKT system
  (`\label{eq:kkt1}`–`\label{eq:kkt5}`), equivalence with `convProgram.IsKKTPoint`, positivity
  `0 < mu`, and closed-form inversion.
- `Papers.arxiv_2510_20917.ChainParams.halfTotalMass`,
  `Papers.arxiv_2510_20917.ChainParams.symmetricProfile`,
  `Papers.arxiv_2510_20917.ChainParams.radialResidual`: half total chain mass
  `c̄ = (1 / 2) ∑ m_i`, candidate profile `y_i(μ)`, and univariate residual
  `ϕ(μ) = d - μ ∑ ℓ_i / √((c_i - c̄)^2 + μ^2)`.
- `Papers.arxiv_2510_20917.ChainParams.radialResidual_strictAntiOn`,
  `Papers.arxiv_2510_20917.ChainParams.radialResidual_strictConvexOn`,
  `Papers.arxiv_2510_20917.ChainParams.existsUnique_radialResidual_eq_zero`: strict decrease,
  strict convexity, asymptotic limits at `0⁺` and `∞`, and unique positive root of `ϕ`.

## Source correspondence

- `\label{eq:kkt1}`–`\label{eq:kkt5}` (`24HangingChain.tex:236-247`): `ChainParams.IsChainKKT`,
  `isChainKKT_iff_isKKTPoint`, `isChainKKT_isOptimalConv`.
- `\label{eq:yi}` (`24HangingChain.tex:255-263`): `mu_pos_of_isChainKKT`,
  `isChainKKT_stationarity_iff`.
- `\label{eq:yifinal}` (`24HangingChain.tex:289-291`): `ChainParams.halfTotalMass`,
  `ChainParams.symmetricProfile`.
- `24HangingChain.tex:334-364`: `ChainParams.radialResidual`, `radialResidual_strictAntiOn`,
  `radialResidual_strictConvexOn`, `existsUnique_radialResidual_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2510_20917

/-! ### 1. KKT Sufficiency for Differentiable Convex Programs -/

/-- Sufficient Karush–Kuhn–Tucker optimality condition for a convex `Optimization.NonlinearProgram`
restricted to a convex domain `S` (Beck 2023, Theorem 11.12; `24HangingChain.tex:235`). -/
theorem isKKTPoint_isMinOn_of_convex {E ιEq ιIneq : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) {S : Set E} (hS : Convex ℝ S)
    {x : E} (hxS : x ∈ S) {μ : ιEq → ℝ} {lam : ιIneq → ℝ}
    (hkkt : P.IsKKTPoint x μ lam)
    (hObjConv : ConvexOn ℝ S P.obj)
    (hEqAff : ∀ i, ∀ y ∈ S, ∀ z ∈ S, ∀ a b : ℝ, a + b = 1 →
      P.eqCon i (a • y + b • z) = a * P.eqCon i y + b * P.eqCon i z)
    (hIneqConc : ∀ j, ConcaveOn ℝ S (P.ineqCon j))
    (hObjDiff : DifferentiableAt ℝ P.obj x)
    (hEqDiff : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneqDiff : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    IsMinOn P.obj (S ∩ P.feasibleSet) x :=
  P.isMinOn_of_isKKTPoint_of_affine hxS hkkt hObjDiff hEqDiff hIneqDiff hObjConv
    (fun i ↦ ⟨⟨hS, fun y hy z hz a b _ _ hab ↦ (hEqAff i y hy z hz a b hab).le⟩,
      ⟨hS, fun y hy z hz a b _ _ hab ↦ (hEqAff i y hy z hz a b hab).ge⟩⟩)
    hIneqConc

/-! ### 2. KKT Conditions and Algebraic Inversion for the Hanging Chain -/

namespace ChainParams

section ChainKKT
variable {n : ℕ}

/-- Explicit Karush–Kuhn–Tucker system `\label{eq:kkt1}`–`\label{eq:kkt5}` at `(y, λ, μ)` on the
strict interior `{y | ∀ i, |y i| < len i}` (`24HangingChain.tex:236-247`). -/
def IsChainKKT (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) (lam mu : ℝ) : Prop :=
  (∀ i : Fin n, |y i| < p.len i) ∧
    (∀ i : Fin n, p.coeff i + lam + mu * (y i / Real.sqrt (p.len i ^ 2 - y i ^ 2)) = 0) ∧
    (∑ i : Fin n, y i) = 0 ∧ p.ineqConstraint y ≤ 0 ∧ 0 ≤ mu ∧ mu * p.ineqConstraint y = 0

/-- Definitional unfolding of `ChainParams.IsChainKKT`. -/
theorem isChainKKT_def (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) (lam mu : ℝ) :
    p.IsChainKKT y lam mu = ((∀ i : Fin n, |y i| < p.len i) ∧
      (∀ i : Fin n, p.coeff i + lam + mu * (y i / Real.sqrt (p.len i ^ 2 - y i ^ 2)) = 0) ∧
      (∑ i : Fin n, y i) = 0 ∧ p.ineqConstraint y ≤ 0 ∧ 0 ≤ mu ∧ mu * p.ineqConstraint y = 0) :=
  rfl

@[simp, grind =] theorem isChainKKT_iff (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n))
    (lam mu : ℝ) :
    p.IsChainKKT y lam mu ↔ (∀ i : Fin n, |y i| < p.len i) ∧
      (∀ i : Fin n, p.coeff i + lam + mu * (y i / Real.sqrt (p.len i ^ 2 - y i ^ 2)) = 0) ∧
      (∑ i : Fin n, y i) = 0 ∧ p.ineqConstraint y ≤ 0 ∧ 0 ≤ mu ∧ mu * p.ineqConstraint y = 0 :=
  Iff.rfl

private lemma sub_sq_pos_of_abs_lt {a x : ℝ} (hx : |x| < a) : 0 < a ^ 2 - x ^ 2 := by
  have h1 : 0 < a + x := by linarith [(abs_lt.1 hx).1]
  have h2 : 0 < a - x := by linarith [(abs_lt.1 hx).2]
  have hmul : 0 < (a + x) * (a - x) := mul_pos h1 h2
  linarith

private noncomputable def projCL (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma projCL_apply {n : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    projCL n i z = z i := rfl

private lemma hasFDerivAt_objective (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt p.objective (∑ i : Fin n, p.coeff i • projCL n i) y := by
  have heq : p.objective = ∑ i : Fin n, p.coeff i • ⇑(projCL n i) := by
    ext z
    rw [objective_def]
    simp [projCL_apply, smul_eq_mul]
  rw [heq]
  exact HasFDerivAt.sum fun i _ ↦ ((projCL n i).hasFDerivAt).const_smul (p.coeff i)

private lemma hasFDerivAt_sum_coord (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, z i)
      (∑ i : Fin n, projCL n i) y := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, z i) =
      ∑ i : Fin n, fun z : EuclideanSpace ℝ (Fin n) ↦ projCL n i z := by
    ext z
    simp [projCL_apply]
  rw [heq]
  exact HasFDerivAt.sum fun i _ ↦ (projCL n i).hasFDerivAt

private lemma hasFDerivAt_neg_ineqConstraint (p : ChainParams n) {y : EuclideanSpace ℝ (Fin n)}
    (hbox : ∀ i : Fin n, |y i| < p.len i) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ -p.ineqConstraint z)
      (∑ i : Fin n, (-y i / Real.sqrt (p.len i ^ 2 - y i ^ 2)) • projCL n i) y := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ -p.ineqConstraint z) =
      fun z : EuclideanSpace ℝ (Fin n) ↦
        -p.dist + (∑ i : Fin n, fun w : EuclideanSpace ℝ (Fin n) ↦
          Real.sqrt (p.len i ^ 2 - (projCL n i w) ^ 2)) z := by
    ext z
    rw [ineqConstraint_def]
    simp only [Finset.sum_apply, projCL_apply]
    ring
  rw [heq]
  have hsum : HasFDerivAt
      (∑ i : Fin n, fun w : EuclideanSpace ℝ (Fin n) ↦
        Real.sqrt (p.len i ^ 2 - (projCL n i w) ^ 2))
      (∑ i : Fin n, (-y i / Real.sqrt (p.len i ^ 2 - y i ^ 2)) • projCL n i) y := by
    refine HasFDerivAt.sum fun i _ ↦ ?_
    have hpos : 0 < p.len i ^ 2 - y i ^ 2 := sub_sq_pos_of_abs_lt (hbox i)
    have h1d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (p.len i ^ 2 - t ^ 2))
        (-y i / Real.sqrt (p.len i ^ 2 - y i ^ 2)) (y i) := by
      have hinner : HasDerivAt (fun t : ℝ ↦ p.len i ^ 2 - t ^ 2) (0 - 2 * y i) (y i) :=
        (hasDerivAt_const (y i) (p.len i ^ 2)).sub (by simpa using hasDerivAt_pow 2 (y i))
      have hval : (0 - 2 * y i) / (2 * Real.sqrt (p.len i ^ 2 - y i ^ 2)) =
          -y i / Real.sqrt (p.len i ^ 2 - y i ^ 2) := by
        field_simp [(Real.sqrt_pos.2 hpos).ne']
        ring
      rw [← hval]
      exact hinner.sqrt hpos.ne'
    simpa [Function.comp_def] using h1d.comp_hasFDerivAt y (projCL n i).hasFDerivAt
  simpa using hsum.const_add (-p.dist)

/-- Equivalence between `ChainParams.IsChainKKT` and `convProgram.IsKKTPoint` (with equality
multiplier `-lam`) on the strict box interior `∀ i, |y i| < len i`. -/
theorem isChainKKT_iff_isKKTPoint (p : ChainParams n) {y : EuclideanSpace ℝ (Fin n)}
    (hbox : ∀ i : Fin n, |y i| < p.len i) (lam mu : ℝ) :
    p.IsChainKKT y lam mu ↔
      p.convProgram.IsKKTPoint y (fun _ : Fin 1 ↦ -lam) (fun _ : Fin 1 ↦ mu) := by
  rw [isChainKKT_iff, Optimization.NonlinearProgram.isKKTPoint_iff]
  have hobj_fd : fderiv ℝ p.convProgram.obj y = ∑ i : Fin n, p.coeff i • projCL n i :=
    (p.hasFDerivAt_objective y).fderiv
  have heq_fd : fderiv ℝ (p.convProgram.eqCon 0) y = ∑ i : Fin n, projCL n i :=
    (hasFDerivAt_sum_coord y).fderiv
  have hineq_fd : fderiv ℝ (p.convProgram.ineqCon 0) y =
      ∑ i : Fin n, (-y i / Real.sqrt (p.len i ^ 2 - y i ^ 2)) • projCL n i :=
    (p.hasFDerivAt_neg_ineqConstraint hbox).fderiv
  simp only [Optimization.NonlinearProgram.isFeasible_iff, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, forall_const]
  rw [hobj_fd, heq_fd, hineq_fd]
  simp only [ChainParams.convProgram_eqCon, ChainParams.convProgram_ineqCon, Left.nonneg_neg_iff,
    hbox, forall_const]
  have hstat_iff :
      (∀ i : Fin n, p.coeff i + lam + mu * (y i / Real.sqrt (p.len i ^ 2 - y i ^ 2)) = 0) ↔
      (∑ i : Fin n, p.coeff i • projCL n i) - (-lam) • (∑ i : Fin n, projCL n i) -
        mu • (∑ i : Fin n, (-y i / Real.sqrt (p.len i ^ 2 - y i ^ 2)) • projCL n i) = 0 := by
    have hcomb :
        (∑ i : Fin n, p.coeff i • projCL n i) - (-lam) • (∑ i : Fin n, projCL n i) -
          mu • (∑ i : Fin n, (-y i / Real.sqrt (p.len i ^ 2 - y i ^ 2)) • projCL n i) =
        ∑ i : Fin n,
          (p.coeff i + lam + mu * (y i / Real.sqrt (p.len i ^ 2 - y i ^ 2))) • projCL n i := by
      simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul, add_smul, neg_smul,
        sub_neg_eq_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnum : -(mu * (-y i / Real.sqrt (p.len i ^ 2 - y i ^ 2))) =
          mu * (y i / Real.sqrt (p.len i ^ 2 - y i ^ 2)) := by ring
      rw [sub_eq_add_neg, ← neg_smul, hnum]
    rw [hcomb]
    constructor
    · intro h
      exact Finset.sum_eq_zero fun i _ ↦ by rw [h i, zero_smul]
    · intro h i
      let ei : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
      have heval := congr_arg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ f ei) h
      simp only [sum_apply, smul_apply, projCL_apply, ei, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        zero_apply] at heval
      exact heval
  rw [hstat_iff]
  constructor
  · rintro ⟨_, hstat, hsum, hineq, hmu_nonneg, hcompl⟩
    exact ⟨⟨hsum, hineq⟩, hmu_nonneg, by linarith, hstat⟩
  · rintro ⟨⟨hsum, hineq⟩, hmu_nonneg, hcompl, hstat⟩
    exact ⟨fun _ ↦ trivial, hstat, hsum, hineq, hmu_nonneg, by linarith⟩

/-- Any KKT point `(y, λ, μ)` satisfying `IsChainKKT` is globally optimal for `\label{eq:conv}`
(`24HangingChain.tex:235-248`). -/
theorem isChainKKT_isOptimalConv {p : ChainParams n} (hp : p.IsValid)
    {y : EuclideanSpace ℝ (Fin n)} {lam mu : ℝ} (hkkt : p.IsChainKKT y lam mu) :
    p.IsOptimalConv y := by
  have hy_box : y ∈ p.boxSet := fun i ↦ (hkkt.1 i).le
  have hkkt_prog := (p.isChainKKT_iff_isKKTPoint hkkt.1 lam mu).1 hkkt
  have hobj_box : ConvexOn ℝ p.boxSet p.convProgram.obj := by
    refine ⟨p.boxSet_convex, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    rw [ChainParams.convProgram_obj]
    exact p.objective_convexOn.2 (mem_univ z₁) (mem_univ z₂) ha hb hab
  have hmin := isKKTPoint_isMinOn_of_convex p.convProgram p.boxSet_convex hy_box hkkt_prog
    hobj_box
    (fun _ z₁ _ z₂ _ a b _ ↦ by
      simp only [ChainParams.convProgram_eqCon, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum])
    (fun _ ↦ (p.ineqConstraint_strictConvexOn hp).convexOn.neg)
    (p.hasFDerivAt_objective y).differentiableAt
    (fun _ ↦ (hasFDerivAt_sum_coord y).differentiableAt)
    (fun _ ↦ (p.hasFDerivAt_neg_ineqConstraint hkkt.1).differentiableAt)
  refine ⟨⟨fun i ↦ (hkkt.1 i).le, hkkt.2.2.1, hkkt.2.2.2.1⟩, fun z hz ↦ ?_⟩
  have hz_mem : z ∈ p.boxSet ∩ p.convProgram.feasibleSet := by
    rw [Set.mem_inter_iff, mem_boxSet_iff, Optimization.NonlinearProgram.mem_feasibleSet_iff,
      ← p.isFeasibleConv_iff_program]
    exact hz
  exact hmin hz_mem

/-- Under `IsValid`, every KKT multiplier `μ` in `IsChainKKT` is strictly positive
(`24HangingChain.tex:262-264`). -/
theorem mu_pos_of_isChainKKT {p : ChainParams n} (hp : p.IsValid)
    {y : EuclideanSpace ℝ (Fin n)} {lam mu : ℝ} (hkkt : p.IsChainKKT y lam mu) :
    0 < mu := by
  refine lt_of_le_of_ne hkkt.2.2.2.2.1 ?_
  intro hmu0
  have hn : 2 ≤ n := hp.two_le
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h0 := hkkt.2.1 i₀
  have h1 := hkkt.2.1 i₁
  rw [← hmu0, zero_mul, add_zero] at h0 h1
  have hlt : p.coeff i₁ < p.coeff i₀ := coeff_strictAnti hp.mass_pos (by simp [i₀, i₁])
  linarith

/-- Closed-form inversion of the stationarity equation `\label{eq:kkt1}` for `y_i` when `μ > 0`
and `|y_i| < ℓ_i` (`\label{eq:yi}`, `24HangingChain.tex:249-263`). -/
theorem isChainKKT_stationarity_iff {p : ChainParams n} {i : Fin n} (hlen : 0 < p.len i)
    {lam mu yi : ℝ} (hmu : 0 < mu) (hyi : |yi| < p.len i) :
    p.coeff i + lam + mu * (yi / Real.sqrt (p.len i ^ 2 - yi ^ 2)) = 0 ↔
      yi = -(p.len i * (p.coeff i + lam)) / Real.sqrt ((p.coeff i + lam) ^ 2 + mu ^ 2) := by
  set w : ℝ := p.coeff i + lam
  have hs_pos : 0 < p.len i ^ 2 - yi ^ 2 := sub_sq_pos_of_abs_lt hyi
  set s : ℝ := Real.sqrt (p.len i ^ 2 - yi ^ 2)
  have hsr_pos : 0 < s := Real.sqrt_pos.2 hs_pos
  have hs_sq : s ^ 2 = p.len i ^ 2 - yi ^ 2 := Real.sq_sqrt hs_pos.le
  have hr2_pos : 0 < w ^ 2 + mu ^ 2 := by positivity
  set r : ℝ := Real.sqrt (w ^ 2 + mu ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 hr2_pos
  have hr_sq : r ^ 2 = w ^ 2 + mu ^ 2 := Real.sq_sqrt hr2_pos.le
  constructor
  · intro hstat
    have hmul : mu * yi = -w * s := by
      have : (w + mu * (yi / s)) * s = 0 := by rw [hstat, zero_mul]
      have h1 : w * s + mu * yi = 0 := by
        calc
          w * s + mu * yi = (w + mu * (yi / s)) * s := by field_simp [hsr_pos.ne']
          _ = 0 := this
      linarith
    have hsq_eq : (yi * r) ^ 2 = (-(p.len i * w)) ^ 2 := by
      calc
        (yi * r) ^ 2 = yi ^ 2 * r ^ 2 := by ring
        _ = yi ^ 2 * (w ^ 2 + mu ^ 2) := by rw [hr_sq]
        _ = yi ^ 2 * w ^ 2 + (mu * yi) ^ 2 := by ring
        _ = yi ^ 2 * w ^ 2 + (-w * s) ^ 2 := by rw [hmul]
        _ = w ^ 2 * (yi ^ 2 + s ^ 2) := by ring
        _ = w ^ 2 * p.len i ^ 2 := by rw [hs_sq]; ring
        _ = (-(p.len i * w)) ^ 2 := by ring
    have hwy_nonpos : yi * w ≤ 0 := by
      have hprod : mu * (yi * w) = -w ^ 2 * s := by
        calc
          mu * (yi * w) = (mu * yi) * w := by ring
          _ = (-w * s) * w := by rw [hmul]
          _ = -w ^ 2 * s := by ring
      have hnonpos : mu * (yi * w) ≤ 0 := by
        rw [hprod]
        nlinarith [sq_nonneg w, hsr_pos]
      exact nonpos_of_mul_nonpos_right hnonpos hmu
    have hprod_nonneg : 0 ≤ (yi * r) * (-(p.len i * w)) := by
      have : (yi * r) * (-(p.len i * w)) = p.len i * r * (-(yi * w)) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg hlen.le hr_pos.le) (neg_nonneg.2 hwy_nonpos)
    have heq_num : yi * r = -(p.len i * w) := by
      have hfac : (yi * r - -(p.len i * w)) * (yi * r + -(p.len i * w)) = 0 := by
        linear_combination hsq_eq
      rcases mul_eq_zero.1 hfac with hsub | hadd
      · linarith
      · have hneg : yi * r = p.len i * w := by linarith
        rw [hneg] at hprod_nonneg
        have hzero : p.len i * w = 0 := by
          nlinarith [sq_nonneg (p.len i * w)]
        linarith
    rw [eq_div_iff hr_pos.ne']
    exact heq_num
  · intro hy_eq
    have hrad : p.len i ^ 2 - yi ^ 2 = (p.len i * mu / r) ^ 2 := by
      rw [hy_eq]
      field_simp [hr_pos.ne']
      rw [hr_sq]
      ring
    have hs_eq : s = p.len i * mu / r := by
      have hpos_rhs : 0 < p.len i * mu / r := div_pos (mul_pos hlen hmu) hr_pos
      calc
        s = Real.sqrt ((p.len i * mu / r) ^ 2) := by rw [← hrad]
        _ = p.len i * mu / r := Real.sqrt_sq hpos_rhs.le
    rw [hy_eq, hs_eq]
    field_simp [hr_pos.ne', hlen.ne', hmu.ne']
    ring

end ChainKKT

/-! ### 3. Symmetric Candidate Profile and Univariate Residual `ϕ(μ)` -/

section RadialResidual
variable {n : ℕ}

/-- Half the total mass of the chain `c̄ = (1 / 2) ∑_{i=1}^n m_i` (`24HangingChain.tex:292`). -/
noncomputable def halfTotalMass (p : ChainParams n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, p.mass i

/-- Definitional unfolding of `ChainParams.halfTotalMass`. -/
theorem halfTotalMass_def (p : ChainParams n) :
    p.halfTotalMass = (1 / 2 : ℝ) * ∑ i : Fin n, p.mass i := rfl

/-- Candidate symmetric chain profile `y_i(μ) = -ℓ_i (c_i - c̄) / √((c_i - c̄)^2 + μ^2)`
(`\label{eq:yifinal}`, `24HangingChain.tex:289-291`). -/
noncomputable def symmetricProfile (p : ChainParams n) (mu : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    -(p.len i * (p.coeff i - p.halfTotalMass)) /
      Real.sqrt ((p.coeff i - p.halfTotalMass) ^ 2 + mu ^ 2)

@[simp, grind =] theorem symmetricProfile_apply (p : ChainParams n) (mu : ℝ) (i : Fin n) :
    p.symmetricProfile mu i =
      -(p.len i * (p.coeff i - p.halfTotalMass)) /
        Real.sqrt ((p.coeff i - p.halfTotalMass) ^ 2 + mu ^ 2) := rfl

/-- For `μ > 0` and `ℓ_i > 0`, every coordinate of `symmetricProfile` lies strictly inside
`(-ℓ_i, ℓ_i)`. -/
theorem symmetricProfile_strict_box {p : ChainParams n} (hlen : ∀ i, 0 < p.len i)
    {mu : ℝ} (hmu : 0 < mu) (i : Fin n) :
    |p.symmetricProfile mu i| < p.len i := by
  rw [symmetricProfile_apply]
  set w : ℝ := p.coeff i - p.halfTotalMass
  have hr2_pos : 0 < w ^ 2 + mu ^ 2 := by positivity
  set r : ℝ := Real.sqrt (w ^ 2 + mu ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 hr2_pos
  have hw_lt_r : |w| < r := by
    have hsq : |w| ^ 2 < r ^ 2 := by
      rw [Real.sq_sqrt hr2_pos.le, sq_abs]
      nlinarith [sq_pos_of_pos hmu]
    nlinarith [abs_nonneg w, hr_pos]
  rw [abs_div, abs_neg, abs_mul, abs_of_pos (hlen i), abs_of_pos hr_pos, div_lt_iff₀ hr_pos]
  exact mul_lt_mul_of_pos_left hw_lt_r (hlen i)

/-- Univariate residual function `ϕ(μ) = d - μ ∑_{i=1}^n ℓ_i / √((c_i - c̄)^2 + μ^2)` whose
positive root determines the unique multiplier `μ > 0` (`24HangingChain.tex:335-337`). -/
noncomputable def radialResidual (p : ChainParams n) (mu : ℝ) : ℝ :=
  p.dist - mu * ∑ i : Fin n, p.len i / Real.sqrt ((p.coeff i - p.halfTotalMass) ^ 2 + mu ^ 2)

/-- Definitional unfolding of `ChainParams.radialResidual`. -/
theorem radialResidual_def (p : ChainParams n) (mu : ℝ) :
    p.radialResidual mu =
      p.dist - mu * ∑ i : Fin n, p.len i /
        Real.sqrt ((p.coeff i - p.halfTotalMass) ^ 2 + mu ^ 2) := rfl

/-- On `(0, ∞)`, `ineqConstraint (symmetricProfile mu)` simplifies to `radialResidual mu`
(`24HangingChain.tex:329-333`). -/
theorem ineqConstraint_symmetricProfile {p : ChainParams n} (hlen : ∀ i, 0 < p.len i)
    {mu : ℝ} (hmu : 0 < mu) :
    p.ineqConstraint (p.symmetricProfile mu) = p.radialResidual mu := by
  rw [ineqConstraint_def, radialResidual_def]
  have hterm : ∀ i : Fin n,
      Real.sqrt (p.len i ^ 2 - (p.symmetricProfile mu i) ^ 2) =
        mu * (p.len i / Real.sqrt ((p.coeff i - p.halfTotalMass) ^ 2 + mu ^ 2)) := by
    intro i
    rw [symmetricProfile_apply]
    set w : ℝ := p.coeff i - p.halfTotalMass
    have hr2_pos : 0 < w ^ 2 + mu ^ 2 := by positivity
    set r : ℝ := Real.sqrt (w ^ 2 + mu ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.2 hr2_pos
    have hrad : p.len i ^ 2 - (-(p.len i * w) / r) ^ 2 = (mu * (p.len i / r)) ^ 2 := by
      field_simp [hr_pos.ne']
      rw [Real.sq_sqrt hr2_pos.le]
      ring
    rw [hrad, Real.sqrt_sq (mul_nonneg hmu.le (div_nonneg (hlen i).le hr_pos.le))]
  simp_rw [hterm, ← Finset.mul_sum]

private lemma hasDerivAt_radial_term (a l : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    HasDerivAt (fun t : ℝ ↦ t * l / Real.sqrt (a ^ 2 + t ^ 2))
      (l * a ^ 2 / (Real.sqrt (a ^ 2 + mu ^ 2) * (a ^ 2 + mu ^ 2))) mu := by
  have hpos : 0 < a ^ 2 + mu ^ 2 := by positivity
  set r : ℝ := Real.sqrt (a ^ 2 + mu ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 hpos
  have hnum : HasDerivAt (fun t : ℝ ↦ t * l) (1 * l) mu :=
    (hasDerivAt_id mu).mul_const l
  have hinner : HasDerivAt (fun t : ℝ ↦ a ^ 2 + t ^ 2) (0 + 2 * mu) mu :=
    (hasDerivAt_const mu (a ^ 2)).add (by simpa using hasDerivAt_pow 2 mu)
  have hden : HasDerivAt (fun t : ℝ ↦ Real.sqrt (a ^ 2 + t ^ 2)) ((0 + 2 * mu) / (2 * r)) mu :=
    hinner.sqrt hpos.ne'
  have hval : (1 * l * r - mu * l * ((0 + 2 * mu) / (2 * r))) / r ^ 2 =
      l * a ^ 2 / (r * (a ^ 2 + mu ^ 2)) := by
    field_simp [hr_pos.ne', hpos.ne']
    rw [Real.sq_sqrt hpos.le]
    ring
  rw [← hval]
  exact hnum.div hden hr_pos.ne'

private lemma hasDerivAt_radial_deriv_term (a l : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    HasDerivAt (fun t : ℝ ↦ l * a ^ 2 / (Real.sqrt (a ^ 2 + t ^ 2) * (a ^ 2 + t ^ 2)))
      (-(3 * l * a ^ 2 * mu / (Real.sqrt (a ^ 2 + mu ^ 2) * (a ^ 2 + mu ^ 2) ^ 2))) mu := by
  have hpos : 0 < a ^ 2 + mu ^ 2 := by positivity
  set r : ℝ := Real.sqrt (a ^ 2 + mu ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 hpos
  have hinner : HasDerivAt (fun t : ℝ ↦ a ^ 2 + t ^ 2) (0 + 2 * mu) mu :=
    (hasDerivAt_const mu (a ^ 2)).add (by simpa using hasDerivAt_pow 2 mu)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (a ^ 2 + t ^ 2)) ((0 + 2 * mu) / (2 * r)) mu :=
    hinner.sqrt hpos.ne'
  have hden : HasDerivAt (fun t : ℝ ↦ Real.sqrt (a ^ 2 + t ^ 2) * (a ^ 2 + t ^ 2))
      (((0 + 2 * mu) / (2 * r)) * (a ^ 2 + mu ^ 2) + r * (0 + 2 * mu)) mu :=
    hsqrt.mul hinner
  have hden_ne : r * (a ^ 2 + mu ^ 2) ≠ 0 := (mul_pos hr_pos hpos).ne'
  have hval : (0 * (r * (a ^ 2 + mu ^ 2)) -
      l * a ^ 2 * (((0 + 2 * mu) / (2 * r)) * (a ^ 2 + mu ^ 2) + r * (0 + 2 * mu))) /
      (r * (a ^ 2 + mu ^ 2)) ^ 2 =
      -(3 * l * a ^ 2 * mu / (r * (a ^ 2 + mu ^ 2) ^ 2)) := by
    field_simp [hr_pos.ne', hpos.ne']
    rw [Real.sq_sqrt hpos.le]
    ring
  rw [← hval]
  exact (hasDerivAt_const mu (l * a ^ 2)).div hden hden_ne

/-- First derivative formula for `radialResidual` on `(0, ∞)` (`24HangingChain.tex:354-355`). -/
theorem hasDerivAt_radialResidual (p : ChainParams n) {mu : ℝ} (hmu : 0 < mu) :
    HasDerivAt p.radialResidual
      (-∑ i : Fin n, p.len i * (p.coeff i - p.halfTotalMass) ^ 2 /
        (Real.sqrt ((p.coeff i - p.halfTotalMass) ^ 2 + mu ^ 2) *
          ((p.coeff i - p.halfTotalMass) ^ 2 + mu ^ 2))) mu := by
  have heq : p.radialResidual = (fun _ : ℝ ↦ p.dist) - ∑ i : Fin n, fun s : ℝ ↦
      s * p.len i / Real.sqrt ((p.coeff i - p.halfTotalMass) ^ 2 + s ^ 2) := by
    ext t
    rw [radialResidual_def, Finset.mul_sum]
    simp only [Pi.sub_apply, Finset.sum_apply]
    refine congr_arg (p.dist - ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [heq]
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    hasDerivAt_radial_term (p.coeff i - p.halfTotalMass) (p.len i) hmu
  simpa only [zero_sub] using (hasDerivAt_const mu p.dist).sub hsum

/-- Second derivative formula for `radialResidual` on `(0, ∞)` (`24HangingChain.tex:361-362`). -/
theorem hasDerivAt_deriv_radialResidual (p : ChainParams n) {mu : ℝ} (hmu : 0 < mu) :
    HasDerivAt (deriv p.radialResidual)
      (∑ i : Fin n, 3 * p.len i * (p.coeff i - p.halfTotalMass) ^ 2 * mu /
        (Real.sqrt ((p.coeff i - p.halfTotalMass) ^ 2 + mu ^ 2) *
          ((p.coeff i - p.halfTotalMass) ^ 2 + mu ^ 2) ^ 2)) mu := by
  have heq : deriv p.radialResidual =ᶠ[𝓝 mu] -(∑ i : Fin n, fun s : ℝ ↦
      p.len i * (p.coeff i - p.halfTotalMass) ^ 2 /
        (Real.sqrt ((p.coeff i - p.halfTotalMass) ^ 2 + s ^ 2) *
          ((p.coeff i - p.halfTotalMass) ^ 2 + s ^ 2))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hmu] with t ht
    simpa [Pi.neg_apply, Finset.sum_apply] using (p.hasDerivAt_radialResidual ht).deriv
  rw [heq.hasDerivAt_iff]
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    hasDerivAt_radial_deriv_term (p.coeff i - p.halfTotalMass) (p.len i) hmu
  simpa [Finset.sum_neg_distrib] using hsum.neg

private lemma exists_coeff_ne_halfTotalMass {p : ChainParams n} (hp : p.IsValid) :
    ∃ i : Fin n, p.coeff i ≠ p.halfTotalMass := by
  have hn : 2 ≤ n := hp.two_le
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hlt : p.coeff i₁ < p.coeff i₀ := coeff_strictAnti hp.mass_pos (by simp [i₀, i₁])
  by_cases h0 : p.coeff i₀ = p.halfTotalMass
  · exact ⟨i₁, by linarith⟩
  · exact ⟨i₀, h0⟩

/-- Under `IsValid`, `radialResidual` (`ϕ`) is strictly decreasing on `(0, ∞)`
(`24HangingChain.tex:352-360`). -/
theorem radialResidual_strictAntiOn {p : ChainParams n} (hp : p.IsValid) :
    StrictAntiOn p.radialResidual (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro mu hmu
    exact (p.hasDerivAt_radialResidual hmu).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro mu hmu
    rw [(p.hasDerivAt_radialResidual hmu).deriv, neg_lt_zero]
    obtain ⟨i₀, hi₀⟩ := exists_coeff_ne_halfTotalMass hp
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hleni : 0 ≤ p.len i := (hp.len_pos i).le
      positivity
    · have hw2 : 0 < (p.coeff i₀ - p.halfTotalMass) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hi₀)
      have hlen : 0 < p.len i₀ := hp.len_pos i₀
      have hden : 0 < Real.sqrt ((p.coeff i₀ - p.halfTotalMass) ^ 2 + mu ^ 2) *
          ((p.coeff i₀ - p.halfTotalMass) ^ 2 + mu ^ 2) := by positivity
      exact div_pos (mul_pos hlen hw2) hden

/-- Under `IsValid`, `radialResidual` (`ϕ`) is strictly convex on `(0, ∞)`
(`24HangingChain.tex:360-364`). -/
theorem radialResidual_strictConvexOn {p : ChainParams n} (hp : p.IsValid) :
    StrictConvexOn ℝ (Ioi 0) p.radialResidual := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro mu hmu
    exact (p.hasDerivAt_radialResidual hmu).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro mu hmu
    have hderiv2 : deriv^[2] p.radialResidual mu =
        ∑ i : Fin n, 3 * p.len i * (p.coeff i - p.halfTotalMass) ^ 2 * mu /
          (Real.sqrt ((p.coeff i - p.halfTotalMass) ^ 2 + mu ^ 2) *
            ((p.coeff i - p.halfTotalMass) ^ 2 + mu ^ 2) ^ 2) := by
      change deriv (deriv p.radialResidual) mu = _
      exact (p.hasDerivAt_deriv_radialResidual hmu).deriv
    rw [hderiv2]
    obtain ⟨i₀, hi₀⟩ := exists_coeff_ne_halfTotalMass hp
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hleni : 0 ≤ p.len i := (hp.len_pos i).le
      have hmu0 : 0 ≤ mu := hmu.le
      positivity
    · have hw2 : 0 < (p.coeff i₀ - p.halfTotalMass) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hi₀)
      have hlen : 0 < p.len i₀ := hp.len_pos i₀
      have hden : 0 < Real.sqrt ((p.coeff i₀ - p.halfTotalMass) ^ 2 + mu ^ 2) *
          ((p.coeff i₀ - p.halfTotalMass) ^ 2 + mu ^ 2) ^ 2 := by positivity
      exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hlen) hw2) hmu) hden

private lemma tendsto_finset_sum_of_forall {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_mul_div_sqrt_atTop (a l : ℝ) :
    Tendsto (fun t : ℝ ↦ t * l / Real.sqrt (a ^ 2 + t ^ 2)) atTop (𝓝 l) := by
  have hev : (fun t : ℝ ↦ t * l / Real.sqrt (a ^ 2 + t ^ 2)) =ᶠ[atTop]
      fun t : ℝ ↦ l / Real.sqrt ((a / t) ^ 2 + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1 : a ^ 2 + t ^ 2 = t ^ 2 * ((a / t) ^ 2 + 1) := by
      field_simp [ht.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    field_simp [ht.ne']
  rw [tendsto_congr' hev]
  have hlim_inner : Tendsto (fun t : ℝ ↦ (a / t) ^ 2 + 1) atTop (𝓝 ((0 : ℝ) ^ 2 + 1)) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).pow 2).add tendsto_const_nhds
  have hlim_sqrt : Tendsto (fun t : ℝ ↦ Real.sqrt ((a / t) ^ 2 + 1)) atTop
      (𝓝 (Real.sqrt ((0 : ℝ) ^ 2 + 1))) :=
    hlim_inner.sqrt
  have hlim_div : Tendsto (fun t : ℝ ↦ l / Real.sqrt ((a / t) ^ 2 + 1)) atTop
      (𝓝 (l / Real.sqrt ((0 : ℝ) ^ 2 + 1))) :=
    tendsto_const_nhds.div hlim_sqrt (by norm_num)
  simpa using hlim_div

/-- Asymptotic limit `lim_{μ → ∞} ϕ(μ) = d - ∑_{i=1}^n ℓ_i` (`24HangingChain.tex:339-342`). -/
theorem tendsto_radialResidual_atTop (p : ChainParams n) :
    Tendsto p.radialResidual atTop (𝓝 (p.dist - ∑ i : Fin n, p.len i)) := by
  have heq : p.radialResidual = fun t : ℝ ↦
      p.dist - ∑ i : Fin n, t * p.len i /
        Real.sqrt ((p.coeff i - p.halfTotalMass) ^ 2 + t ^ 2) := by
    ext t
    rw [radialResidual_def, Finset.mul_sum]
    refine congr_arg (p.dist - ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [heq]
  exact tendsto_const_nhds.sub
    (tendsto_finset_sum_of_forall Finset.univ fun i _ ↦
      tendsto_mul_div_sqrt_atTop (p.coeff i - p.halfTotalMass) (p.len i))

private lemma tendsto_mul_div_sqrt_nhdsGT_zero (a l : ℝ) :
    Tendsto (fun t : ℝ ↦ t * l / Real.sqrt (a ^ 2 + t ^ 2)) (𝓝[>] 0)
      (𝓝 (if a = 0 then l else 0)) := by
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hev : (fun t : ℝ ↦ t * l / Real.sqrt (t ^ 2)) =ᶠ[𝓝[>] 0] fun _ : ℝ ↦ l := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      rw [Real.sqrt_sq ht_pos.le]
      field_simp [ht_pos.ne']
    rw [tendsto_congr' hev]
    exact tendsto_const_nhds
  · simp only [ha, ↓reduceIte]
    have hcont : ContinuousAt (fun t : ℝ ↦ t * l / Real.sqrt (a ^ 2 + t ^ 2)) 0 := by
      refine ContinuousAt.div (continuousAt_id.mul continuousAt_const) ?_ ?_
      · exact (continuousAt_const.add (continuousAt_id.pow 2)).sqrt
      · have hpos : 0 < a ^ 2 + (0 : ℝ) ^ 2 := by positivity
        exact (Real.sqrt_pos.2 hpos).ne'
    have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using hlim

/-- Right-hand limit `lim_{μ ↘ 0} ϕ(μ) = d - ∑_{c_i = c̄} ℓ_i` (`24HangingChain.tex:345-349`). -/
theorem tendsto_radialResidual_nhdsGT_zero (p : ChainParams n) :
    Tendsto p.radialResidual (𝓝[>] 0)
      (𝓝 (p.dist - ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ p.coeff i = p.halfTotalMass),
        p.len i)) := by
  have heq : p.radialResidual = fun t : ℝ ↦
      p.dist - ∑ i : Fin n, t * p.len i /
        Real.sqrt ((p.coeff i - p.halfTotalMass) ^ 2 + t ^ 2) := by
    ext t
    rw [radialResidual_def, Finset.mul_sum]
    refine congr_arg (p.dist - ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [heq]
  have hsum_eq :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ p.coeff i = p.halfTotalMass), p.len i) =
      ∑ i : Fin n, if p.coeff i - p.halfTotalMass = 0 then p.len i else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sub_eq_zero]
  rw [hsum_eq]
  exact tendsto_const_nhds.sub
    (tendsto_finset_sum_of_forall Finset.univ fun i _ ↦
      tendsto_mul_div_sqrt_nhdsGT_zero (p.coeff i - p.halfTotalMass) (p.len i))

/-- Under `IsValid`, there exists a unique multiplier `μ > 0` satisfying `ϕ(μ) = 0`
(`24HangingChain.tex:338-358`). -/
theorem existsUnique_radialResidual_eq_zero {p : ChainParams n} (hp : p.IsValid) :
    ∃! mu : ℝ, 0 < mu ∧ p.radialResidual mu = 0 := by
  have hlim_top := p.tendsto_radialResidual_atTop
  have hneg_top : p.dist - ∑ i : Fin n, p.len i < 0 := sub_neg.2 hp.dist_lt_sum_len
  obtain ⟨b, hb_pos, hb_neg⟩ : ∃ b : ℝ, 0 < b ∧ p.radialResidual b < 0 := by
    have hev1 := hlim_top.eventually (Iio_mem_nhds hneg_top)
    have hev2 := eventually_gt_atTop (0 : ℝ)
    obtain ⟨b, hb1, hb2⟩ := (hev1.and hev2).exists
    exact ⟨b, hb2, hb1⟩
  have hlim_zero := p.tendsto_radialResidual_nhdsGT_zero
  have hpos_zero :
      0 < p.dist - ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ p.coeff i = p.halfTotalMass),
        p.len i := by
    set S := Finset.univ.filter (fun i : Fin n ↦ p.coeff i = p.halfTotalMass)
    by_cases hS : S = ∅
    · rw [hS, Finset.sum_empty, sub_zero]
      exact hp.dist_pos
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hS
      have hS_eq : S = {j} := by
        ext k
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
        constructor
        · intro hk
          exact (coeff_strictAnti hp.mass_pos).injective (hk.trans hj.symm)
        · rintro rfl
          exact hj
      rw [hS_eq, Finset.sum_singleton]
      exact sub_pos.2 (hp.len_lt_dist j)
  obtain ⟨a, ha_pos, ha_pos_val⟩ : ∃ a : ℝ, 0 < a ∧ 0 < p.radialResidual a := by
    have hev := hlim_zero.eventually (Ioi_mem_nhds hpos_zero)
    obtain ⟨a, ha_mem, ha_val⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨a, ha_val, ha_mem⟩
  have hab : a ≤ b := by
    by_contra hlt
    have hanti := (p.radialResidual_strictAntiOn hp) hb_pos ha_pos (not_le.1 hlt)
    linarith
  have hcont : ContinuousOn p.radialResidual (Icc a b) := by
    intro mu hmu
    have hmu_pos : 0 < mu := ha_pos.trans_le hmu.1
    exact (p.hasDerivAt_radialResidual hmu_pos).continuousAt.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Icc (p.radialResidual b) (p.radialResidual a) :=
    ⟨hb_neg.le, ha_pos_val.le⟩
  obtain ⟨mu, hmu_icc, hmu_eq⟩ := intermediate_value_Icc' hab hcont hzero_mem
  have hmu_pos : 0 < mu := ha_pos.trans_le hmu_icc.1
  refine ⟨mu, ⟨hmu_pos, hmu_eq⟩, fun mu' ⟨hmu'_pos, hmu'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy mu' mu with hlt | rfl | hgt
  · have := (p.radialResidual_strictAntiOn hp) hmu'_pos hmu_pos hlt
    linarith
  · rfl
  · have := (p.radialResidual_strictAntiOn hp) hmu_pos hmu'_pos hgt
    linarith

end RadialResidual

end ChainParams

end Papers.arxiv_2510_20917
