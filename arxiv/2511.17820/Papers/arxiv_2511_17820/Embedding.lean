module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tony Wong, Colin B. Macdonald, Byungjoon
   Lee, "The Closest Point Method for Surface PDEs with General Boundary Conditions",
   arXiv:2511.17820v2, https://arxiv.org/abs/2511.17820v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17820.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Embedding PDE, Discretization, and Co-Normal Approximation

Formalization of Section 2.2 (and the discrete specializations in Sections 3.1--3.2) of Wong,
Macdonald, and Lee (`arXiv:2511.17820`), covering the continuous embedding PDE
(`eqn:spoisson_embedding`), the penalty formulation (`eqn:embedding_equation`) and its exact
equivalence with the surface elliptic PDE (`eqn:spoisson`) under `eqn:extension`, the
matrix-vector discretized system (`eqn:embedding_equation_discretized`) and its specializations to
the Robin Poisson system (`eqn:poisson_numerical`) and Steklov generalized eigenvalue problem, and
the Taylor justification of the co-normal approximation `(cp(x) - cp_bar(x)) / ‖cp(x) - cp_bar(x)‖`
(`rem:conormal_approximation`).

## Main declarations

- `Papers.«arxiv-2511.17820».surfaceEllipticPDE`: Surface elliptic equation `Δ_S u - c u = f` on
  `S` (`eqn:spoisson`).
- `Papers.«arxiv-2511.17820».embeddingEquation` and
  `Papers.«arxiv-2511.17820».penaltyEmbeddingEquation`: Continuous embedding equation
  (`eqn:spoisson_embedding`) and penalized embedding equation (`eqn:embedding_equation`).
- `Papers.«arxiv-2511.17820».embeddingEquation_iff_surfaceEllipticPDE` and
  `Papers.«arxiv-2511.17820».penaltyEmbeddingEquation_iff_surfaceEllipticPDE`: Consistency
  equivalences on `B` under the Laplacian principle and `eqn:extension`.
- `Papers.«arxiv-2511.17820».discretizedBoundaryDiag` and
  `Papers.«arxiv-2511.17820».discretizedEmbeddingResidual`: Discretized diagonal boundary operator
  `D` and residual `eqn:embedding_equation_discretized`.
- `Papers.«arxiv-2511.17820».robinDiscretizedSystem_iff` and
  `Papers.«arxiv-2511.17820».steklovDiscretizedSystem_iff`: Linear system `A u = b`
  (`eqn:poisson_numerical`) and generalized Steklov eigenvalue system `A u = σ B u`.
- `Papers.«arxiv-2511.17820».cp_sub_modifiedClosestPoint_approx`,
  `Papers.«arxiv-2511.17820».normalized_cp_diff_coNormal_error`, and
  `Papers.«arxiv-2511.17820».extrapolation_weight_approx_error`: Remark 2
  (`rem:conormal_approximation`), proving `O(‖x - cp(x)‖)` unit co-normal error and
  `O(‖x - cp(x)‖²)` boundary weight error.

## Source correspondence

- `main.tex:307-321`: Continuous embedding equations `eqn:spoisson`, `eqn:spoisson_embedding`,
  and `eqn:embedding_equation`.
- `main.tex:323-327`: Discretized system `eqn:embedding_equation_discretized`.
- `main.tex:329-353`: Remark 2 (`rem:conormal_approximation`).
- `main.tex:371-375`: Discretized Robin Poisson linear system `eqn:poisson_numerical`.
- `main.tex:439-442`: Discretized Steklov generalized eigenvalue problem.
-/

namespace Papers.arxiv_2511_17820

open scoped RealInnerProductSpace

public section

/-- Surface elliptic equation `Δ_S u - c u = f` on `S` (`eqn:spoisson`). -/
def surfaceEllipticPDE (S : Set Vec3) (laplaceS : (Vec3 → ℝ) → Vec3 → ℝ)
    (c : ℝ) (f u : Vec3 → ℝ) : Prop :=
  ∀ y ∈ S, laplaceS u y - c * u y = f y

/-- Closest-point embedding equation `E(Δ u_bar - c u_bar - E f) = 0` on `B`
(`eqn:spoisson_embedding`). -/
def embeddingEquation (B : Set Vec3) (cp : Vec3 → Vec3)
    (laplaceCart : (Vec3 → ℝ) → Vec3 → ℝ) (c : ℝ) (f uBar : Vec3 → ℝ) : Prop :=
  ∀ x ∈ B,
    cpExtension cp (fun y ↦ laplaceCart uBar y - c * uBar y - cpExtension cp f y) x = 0

/-- Penalized embedding equation (`eqn:embedding_equation`) on `B`:
`E(Δ u_bar - c u_bar - E f)(x) - γ (u_bar(x) - E_bar u_bar(x) - 2 χ_{E(S)}(x) ⟨x - cp(x), n⟩ j)`
vanishes at every `x ∈ B`. -/
def penaltyEmbeddingEquation (dS B : Set Vec3) (cp n : Vec3 → Vec3)
    (laplaceCart : (Vec3 → ℝ) → Vec3 → ℝ) (c γ : ℝ) (f : Vec3 → ℝ)
    (j : Vec3 → ℝ → ℝ) (uBar : Vec3 → ℝ) : Prop :=
  ∀ x ∈ B,
    cpExtension cp (fun y ↦ laplaceCart uBar y - c * uBar y - cpExtension cp f y) x -
      γ * (uBar x - modifiedCpExtension cp uBar x -
        2 * (exteriorPoints dS B cp).indicator (fun _ ↦ (1 : ℝ)) x *
          ⟪x - cp x, n (cp x)⟫ * j (cp x) (cpExtension cp uBar x)) = 0

/-- **Consistency of the embedding equation (`eqn:spoisson_embedding`)**: When `u_bar` agrees
with `u` on `S` and satisfies the Laplacian principle `Δ u_bar|_S = Δ_S u`, the embedding
equation holds on `B` if and only if `Δ_S u - c u = f` on `S`. -/
theorem embeddingEquation_iff_surfaceEllipticPDE {S B : Set Vec3} {cp : Vec3 → Vec3}
    (hcp : IsClosestPointOn S B cp) (hSB : S ⊆ B)
    {laplaceS laplaceCart : (Vec3 → ℝ) → Vec3 → ℝ} {c : ℝ} {f u uBar : Vec3 → ℝ}
    (hlap : ∀ y ∈ S, laplaceCart uBar y = laplaceS u y)
    (huAgree : ∀ y ∈ S, uBar y = u y) :
    embeddingEquation B cp laplaceCart c f uBar ↔ surfaceEllipticPDE S laplaceS c f u := by
  constructor
  · intro hemb y hyS
    have hyB : y ∈ B := hSB hyS
    have hcpy : cp y = y := hcp.cp_eq_self hyS hyB
    have h := hemb y hyB
    simp only [cpExtension_apply, hcpy] at h
    rw [hlap y hyS, huAgree y hyS] at h
    linarith
  · intro hpde x hxB
    have hcpxS : cp x ∈ S := hcp.mem_surface hxB
    have hcpcp : cp (cp x) = cp x := hcp.cp_cp_eq hSB hxB
    simp only [cpExtension_apply, hcpcp]
    rw [hlap (cp x) hcpxS, huAgree (cp x) hcpxS]
    have h := hpde (cp x) hcpxS
    linarith

/-- **Consistency of the penalty embedding equation (`eqn:embedding_equation`)**: When `u_bar`
satisfies the combined extension formula `eqn:extension` on `B`, the Laplacian principle
`Δ u_bar|_S = Δ_S u`, and `u_bar|_S = u`, the penalty embedding equation holds on `B` if and
only if `Δ_S u - c u = f` on `S`. -/
theorem penaltyEmbeddingEquation_iff_surfaceEllipticPDE {S dS B : Set Vec3}
    {cp n : Vec3 → Vec3} (hcp : IsClosestPointOn S B cp) (hSB : S ⊆ B)
    {laplaceS laplaceCart : (Vec3 → ℝ) → Vec3 → ℝ} {c γ : ℝ} {f : Vec3 → ℝ}
    {j : Vec3 → ℝ → ℝ} {u uBar : Vec3 → ℝ}
    (hlap : ∀ y ∈ S, laplaceCart uBar y = laplaceS u y)
    (huAgree : ∀ y ∈ S, uBar y = u y)
    (hcomb : combinedExtensionFormula dS B cp n j uBar) :
    penaltyEmbeddingEquation dS B cp n laplaceCart c γ f j uBar ↔
      surfaceEllipticPDE S laplaceS c f u := by
  rw [combinedExtensionFormula_def] at hcomb
  have heq : penaltyEmbeddingEquation dS B cp n laplaceCart c γ f j uBar ↔
      embeddingEquation B cp laplaceCart c f uBar := by
    constructor
    · intro hpen x hxB
      have h := hpen x hxB
      have hc := hcomb x hxB
      have hpen0 : uBar x - modifiedCpExtension cp uBar x -
          2 * (exteriorPoints dS B cp).indicator (fun _ ↦ (1 : ℝ)) x *
            ⟪x - cp x, n (cp x)⟫ * j (cp x) (cpExtension cp uBar x) = 0 := by
        linarith
      rw [hpen0, mul_zero, sub_zero] at h
      exact h
    · intro hemb x hxB
      have h := hemb x hxB
      have hc := hcomb x hxB
      have hpen0 : uBar x - modifiedCpExtension cp uBar x -
          2 * (exteriorPoints dS B cp).indicator (fun _ ↦ (1 : ℝ)) x *
            ⟪x - cp x, n (cp x)⟫ * j (cp x) (cpExtension cp uBar x) = 0 := by
        linarith
      rw [h, hpen0, mul_zero, sub_zero]
  exact heq.trans (embeddingEquation_iff_surfaceEllipticPDE hcp hSB hlap huAgree)

/-- Diagonal boundary extrapolation matrix `D ∈ ℝ^{m × m}` with diagonal entries
`D_{i,i} = 2 χ_{E(S)}(x_i) ⟨x_i - cp(x_i), n(cp(x_i))⟩`. -/
noncomputable def discretizedBoundaryDiag {m : ℕ} (dS B : Set Vec3) (cp n : Vec3 → Vec3)
    (pts : Fin m → Vec3) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦
    2 * (exteriorPoints dS B cp).indicator (fun _ ↦ (1 : ℝ)) (pts i) *
      ⟪pts i - cp (pts i), n (cp (pts i))⟫

@[simp]
theorem discretizedBoundaryDiag_apply_same {m : ℕ} (dS B : Set Vec3) (cp n : Vec3 → Vec3)
    (pts : Fin m → Vec3) (i : Fin m) :
    discretizedBoundaryDiag dS B cp n pts i i =
      2 * (exteriorPoints dS B cp).indicator (fun _ ↦ (1 : ℝ)) (pts i) *
        ⟪pts i - cp (pts i), n (cp (pts i))⟫ := by
  unfold discretizedBoundaryDiag
  simp

/-- Discretized embedding residual (`eqn:embedding_equation_discretized`):
`E (L u - c u - f) - γ (u - E_bar u - D j(u))`. -/
def discretizedEmbeddingResidual {m : ℕ} (E EBar L D : Matrix (Fin m) (Fin m) ℝ)
    (c γ : ℝ) (f : Fin m → ℝ) (jVec : (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin m → ℝ) :
    Fin m → ℝ :=
  E.mulVec (L.mulVec u - c • u - f) - γ • (u - EBar.mulVec u - D.mulVec (jVec u))

/-- Linear system rearrangement for the Robin Poisson discretization (`eqn:poisson_numerical`):
`(E_bar L - γ (I - E_bar + κ D E)) u = E_bar f - γ g`. -/
theorem robinDiscretizedSystem_iff {m : ℕ} (E EBar L D : Matrix (Fin m) (Fin m) ℝ)
    (γ κ : ℝ) (f g u : Fin m → ℝ) :
    (EBar * L - γ • ((1 : Matrix (Fin m) (Fin m) ℝ) - EBar + κ • (D * E))).mulVec u =
        EBar.mulVec f - γ • g ↔
      EBar.mulVec (L.mulVec u - f) -
        γ • (u - EBar.mulVec u + κ • D.mulVec (E.mulVec u) - g) = 0 := by
  have hmul :
      (EBar * L - γ • ((1 : Matrix (Fin m) (Fin m) ℝ) - EBar + κ • (D * E))).mulVec u =
        EBar.mulVec (L.mulVec u) -
          γ • (u - EBar.mulVec u + κ • D.mulVec (E.mulVec u)) := by
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      Matrix.one_mulVec]
  rw [hmul, sub_eq_zero]
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub] at hi ⊢
    linarith
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sub] at hi ⊢
    linarith

/-- Generalized eigenvalue rearrangement for the Steklov discretization (`main.tex:439-442`):
`(E_bar L - γ (I - E_bar)) u = σ (-γ D E) u` if and only if
`E_bar (L u) - γ (u - E_bar u - D (σ E u)) = 0`. -/
theorem steklovDiscretizedSystem_iff {m : ℕ} (E EBar L D : Matrix (Fin m) (Fin m) ℝ)
    (γ σ : ℝ) (u : Fin m → ℝ) :
    (EBar * L - γ • ((1 : Matrix (Fin m) (Fin m) ℝ) - EBar)).mulVec u =
        σ • ((-γ • (D * E)).mulVec u) ↔
      EBar.mulVec (L.mulVec u) -
        γ • (u - EBar.mulVec u - D.mulVec (σ • E.mulVec u)) = 0 := by
  have hL :
      (EBar * L - γ • ((1 : Matrix (Fin m) (Fin m) ℝ) - EBar)).mulVec u =
        EBar.mulVec (L.mulVec u) - γ • (u - EBar.mulVec u) := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.one_mulVec]
  have hR :
      σ • ((-γ • (D * E)).mulVec u) =
        -(γ • D.mulVec (σ • E.mulVec u)) := by
    ext i
    simp only [Pi.smul_apply, Pi.neg_apply, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_smul, smul_eq_mul]
    ring
  rw [hL, hR, sub_eq_zero]
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith

private lemma taylorWithinEval_one_apply (p : ℝ → Vec3) (s : Set ℝ) (t : ℝ) :
    taylorWithinEval p 1 s 0 t = p 0 + t • derivWithin p s 0 := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, iteratedDerivWithin_zero,
    one_smul, Nat.factorial_one, pow_one, iteratedDerivWithin_one, sub_zero, one_mul]

/-- **Remark 2 (`rem:conormal_approximation`, Taylor expansion of `cp(x) - cp_bar(x)`)**:
When `cp(cp(x)) = cp(x)`, `cp` is differentiable at `cp(x)`, `D cp(cp(x))` annihilates the normal
`N(cp(x))` and fixes the co-normal `n(cp(x))`, `x - cp(x) ∈ span {N(cp(x)), n(cp(x))}`, and the
1D curve `p(t) = cp(cp(x) + t (cp(x) - x))` is `C²` on `[0, 1]` with `‖p''(t)‖ ≤ M₂ ‖x - cp(x)‖²`,
the difference `cp(x) - cp_bar(x) = ⟨x - cp(x), n(cp(x))⟩ n(cp(x)) + O(‖x - cp(x)‖²)`. -/
theorem cp_sub_modifiedClosestPoint_approx (cp N n : Vec3 → Vec3) {x : Vec3} {M₂ : ℝ}
    (hcpcp : cp (cp x) = cp x) (hcpDiff : DifferentiableAt ℝ cp (cp x))
    (hpC2 : ContDiffOn ℝ 2 (fun t : ℝ ↦ cp (cp x + t • (cp x - x))) (Set.Icc 0 1))
    (hM₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 2 (fun s : ℝ ↦ cp (cp x + s • (cp x - x))) (Set.Icc 0 1) t‖ ≤
        M₂ * ‖x - cp x‖ ^ 2)
    (hspan : x - cp x = ⟪N (cp x), x - cp x⟫ • N (cp x) + ⟪n (cp x), x - cp x⟫ • n (cp x))
    (hProjN : fderiv ℝ cp (cp x) (N (cp x)) = 0)
    (hProjn : fderiv ℝ cp (cp x) (n (cp x)) = n (cp x)) :
    ‖cp x - modifiedClosestPoint cp x - ⟪x - cp x, n (cp x)⟫ • n (cp x)‖ ≤
      M₂ * ‖x - cp x‖ ^ 2 := by
  let p : ℝ → Vec3 := fun t ↦ cp (cp x + t • (cp x - x))
  have hrem := taylor_mean_remainder_bound hpC2 (Set.right_mem_Icc.mpr zero_le_one) hM₂
  rw [taylorWithinEval_one_apply] at hrem
  have hp0 : p 0 = cp x := by
    dsimp [p]
    rw [zero_smul, add_zero, hcpcp]
  have hp1 : p 1 = modifiedClosestPoint cp x := by
    dsimp [p]
    rw [one_smul, modifiedClosestPoint_apply, reflectPoint_apply]
    congr 1
    module
  have hu01 : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hp_deriv0 : derivWithin p (Set.Icc 0 1) 0 = -(⟪x - cp x, n (cp x)⟫ • n (cp x)) := by
    have hline : HasDerivAt (fun t : ℝ ↦ cp x + t • (cp x - x)) (cp x - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (cp x - x)).const_add (cp x)
    have hAt : HasFDerivAt cp (fderiv ℝ cp (cp x)) (cp x + (0 : ℝ) • (cp x - x)) := by
      simpa using hcpDiff.hasFDerivAt
    have hcomp : HasDerivAt p (fderiv ℝ cp (cp x) (cp x - x)) 0 :=
      hAt.comp_hasDerivAt (0 : ℝ) hline
    rw [hcomp.hasDerivWithinAt.derivWithin (hu01 0 (Set.left_mem_Icc.mpr zero_le_one))]
    have hcpx_sub : cp x - x = -(x - cp x) := (neg_sub x (cp x)).symm
    rw [hcpx_sub, map_neg]
    congr 1
    conv_lhs => rw [hspan]
    rw [map_add, map_smul, map_smul, hProjN, hProjn, smul_zero, zero_add, real_inner_comm]
  dsimp [p] at hp0 hp1 hp_deriv0
  rw [hp0, hp1, hp_deriv0, one_smul] at hrem
  have hvec :
      modifiedClosestPoint cp x - (cp x + -(⟪x - cp x, n (cp x)⟫ • n (cp x))) =
        -(cp x - modifiedClosestPoint cp x - ⟪x - cp x, n (cp x)⟫ • n (cp x)) := by
    abel
  rw [hvec, norm_neg] at hrem
  calc
    ‖cp x - modifiedClosestPoint cp x - ⟪x - cp x, n (cp x)⟫ • n (cp x)‖
      ≤ M₂ * ‖x - cp x‖ ^ 2 * (1 - 0) ^ (1 + 1) / (Nat.factorial 1 : ℝ) := hrem
    _ = M₂ * ‖x - cp x‖ ^ 2 := by
      norm_num [Nat.factorial]

/-- **Remark 2 (`rem:conormal_approximation`, unit co-normal error `O(‖x - cp(x)‖)`)**:
When `w = (x - cp(x)) / ‖x - cp(x)‖` satisfies `⟪w, n(cp(x))⟫ ≥ c₀ > 0`, `‖n(cp(x))‖ = 1`,
and `2 M₂ ‖x - cp(x)‖ ≤ c₀`, the normalized vector
`ñ(x) = (cp(x) - cp_bar(x)) / ‖cp(x) - cp_bar(x)‖` approximates `n(cp(x))` to within
`(4 M₂ / c₀) ‖x - cp(x)‖`. -/
theorem normalized_cp_diff_coNormal_error (cp n : Vec3 → Vec3) {x : Vec3} {c₀ M₂ : ℝ}
    (hxne : x ≠ cp x) (hc₀ : 0 < c₀)
    (hwn : c₀ ≤ ⟪(‖x - cp x‖)⁻¹ • (x - cp x), n (cp x)⟫)
    (hnNorm : ‖n (cp x)‖ = 1)
    (hsmall : 2 * M₂ * ‖x - cp x‖ ≤ c₀)
    (happrox : ‖cp x - modifiedClosestPoint cp x - ⟪x - cp x, n (cp x)⟫ • n (cp x)‖ ≤
      M₂ * ‖x - cp x‖ ^ 2) :
    let v : Vec3 := cp x - modifiedClosestPoint cp x
    ‖(‖v‖)⁻¹ • v - n (cp x)‖ ≤ (4 * M₂ / c₀) * ‖x - cp x‖ := by
  intro v
  set h : ℝ := ‖x - cp x‖
  have hh : 0 < h := norm_pos_iff.mpr (sub_ne_zero.mpr hxne)
  set α : ℝ := ⟪x - cp x, n (cp x)⟫
  have hα_eq : α = h * ⟪h⁻¹ • (x - cp x), n (cp x)⟫ := by
    dsimp [α, h]
    rw [inner_smul_left, RCLike.conj_to_real, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  have hα_ge : c₀ * h ≤ α := by
    rw [hα_eq, mul_comm h]
    exact mul_le_mul_of_nonneg_right hwn hh.le
  have hα_pos : 0 < α := lt_of_lt_of_le (mul_pos hc₀ hh) hα_ge
  let r : Vec3 := v - α • n (cp x)
  have hr_norm : ‖r‖ ≤ M₂ * h ^ 2 := happrox
  have hv_eq : v = α • n (cp x) + r := (add_sub_cancel _ _).symm
  have hαn_norm : ‖α • n (cp x)‖ = α := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, hnNorm, mul_one]
  have hv_norm_diff : |‖v‖ - α| ≤ ‖r‖ := by
    have h1 := abs_norm_sub_norm_le (α • n (cp x) + r) (α • n (cp x))
    rw [← hv_eq, hαn_norm] at h1
    exact h1
  have hr_le_half : ‖r‖ ≤ (c₀ / 2) * h := by
    calc
      ‖r‖ ≤ M₂ * h ^ 2 := hr_norm
      _ = ((2 * M₂ * h) / 2) * h := by ring
      _ ≤ (c₀ / 2) * h :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsmall (by norm_num)) hh.le
  have hv_norm_ge : (c₀ / 2) * h ≤ ‖v‖ := by
    have h1 : α - ‖r‖ ≤ ‖v‖ := by linarith [(abs_le.mp hv_norm_diff).1]
    linarith
  have hv_norm_pos : 0 < ‖v‖ := lt_of_lt_of_le (mul_pos (by positivity) hh) hv_norm_ge
  have hnum : ‖v - ‖v‖ • n (cp x)‖ ≤ 2 * M₂ * h ^ 2 := by
    have hsplit : v - ‖v‖ • n (cp x) = r + (α - ‖v‖) • n (cp x) := by
      dsimp [r]
      rw [sub_smul]
      abel
    rw [hsplit]
    calc
      ‖r + (α - ‖v‖) • n (cp x)‖ ≤ ‖r‖ + ‖(α - ‖v‖) • n (cp x)‖ := norm_add_le _ _
      _ = ‖r‖ + |‖v‖ - α| := by
          rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, hnNorm, mul_one]
      _ ≤ ‖r‖ + ‖r‖ := add_le_add_right hv_norm_diff _
      _ ≤ M₂ * h ^ 2 + M₂ * h ^ 2 := add_le_add hr_norm hr_norm
      _ = 2 * M₂ * h ^ 2 := by ring
  have hscale : (‖v‖)⁻¹ • v - n (cp x) = (‖v‖)⁻¹ • (v - ‖v‖ • n (cp x)) := by
    symm
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hv_norm_pos.ne', one_smul]
  rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_norm_pos)]
  calc
    (‖v‖)⁻¹ * ‖v - ‖v‖ • n (cp x)‖
      ≤ ((c₀ / 2) * h)⁻¹ * (2 * M₂ * h ^ 2) :=
          mul_le_mul (inv_anti₀ (mul_pos (by positivity) hh) hv_norm_ge) hnum
            (norm_nonneg _) (inv_nonneg.mpr (mul_pos (by positivity) hh).le)
    _ = (4 * M₂ / c₀) * h := by
      field_simp [hc₀.ne', hh.ne']
      ring

/-- **Remark 2 (`rem:conormal_approximation`, `O(‖x - cp(x)‖²)` boundary weight error)**:
Substituting `ñ(x) = (cp(x) - cp_bar(x)) / ‖cp(x) - cp_bar(x)‖` into the boundary extrapolation
weight `2 ⟨x - cp(x), ñ(x)⟩` approximates `2 ⟨x - cp(x), n(cp(x))⟩` to order
`O(‖x - cp(x)‖²)`. -/
theorem extrapolation_weight_approx_error (cp n : Vec3 → Vec3) {x : Vec3} {c₀ M₂ : ℝ}
    (hxne : x ≠ cp x) (hc₀ : 0 < c₀)
    (hwn : c₀ ≤ ⟪(‖x - cp x‖)⁻¹ • (x - cp x), n (cp x)⟫)
    (hnNorm : ‖n (cp x)‖ = 1)
    (hsmall : 2 * M₂ * ‖x - cp x‖ ≤ c₀)
    (happrox : ‖cp x - modifiedClosestPoint cp x - ⟪x - cp x, n (cp x)⟫ • n (cp x)‖ ≤
      M₂ * ‖x - cp x‖ ^ 2) :
    let v : Vec3 := cp x - modifiedClosestPoint cp x
    |2 * ⟪x - cp x, (‖v‖)⁻¹ • v⟫ - 2 * ⟪x - cp x, n (cp x)⟫| ≤
      (8 * M₂ / c₀) * ‖x - cp x‖ ^ 2 := by
  intro v
  have hn_err := normalized_cp_diff_coNormal_error cp n hxne hc₀ hwn hnNorm hsmall happrox
  have hdiff :
      2 * ⟪x - cp x, (‖v‖)⁻¹ • v⟫ - 2 * ⟪x - cp x, n (cp x)⟫ =
        2 * ⟪x - cp x, (‖v‖)⁻¹ • v - n (cp x)⟫ := by
    rw [inner_sub_right]
    ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    2 * |⟪x - cp x, (‖v‖)⁻¹ • v - n (cp x)⟫|
      ≤ 2 * (‖x - cp x‖ * ‖(‖v‖)⁻¹ • v - n (cp x)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
    _ ≤ 2 * (‖x - cp x‖ * ((4 * M₂ / c₀) * ‖x - cp x‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hn_err (norm_nonneg _)) (by norm_num)
    _ = (8 * M₂ / c₀) * ‖x - cp x‖ ^ 2 := by ring

end

end Papers.arxiv_2511_17820
