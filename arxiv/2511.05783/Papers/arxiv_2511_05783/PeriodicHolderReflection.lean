module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
"Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
https://arxiv.org/abs/2511.05783.
Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.PDE.Parabolic.Holder.Operator
public import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction
public import TauCeti.Analysis.PDE.Parabolic.Holder.Solvability
public import TauCeti.Analysis.PDE.Parabolic.Holder.Trace
public import TauCeti.Analysis.PDE.Parabolic.Holder.Two
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Holder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# 1D Periodic Hölder Reflection and Dirichlet Parabolic Solver

This module builds the one-dimensional periodic reflection and parabolic Schauder solvability
machinery used to construct classical solutions of 1D nondegenerate parabolic initial-boundary
value problems with homogeneous Dirichlet boundary conditions on `[0, 1] × [0, T]`, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2511_05783.halfNN`: the Hölder exponent `1 / 2 : ℝ≥0`.
- `Papers.arxiv_2511_05783.e1OfReal`, `Papers.arxiv_2511_05783.realOfE1`,
  `Papers.arxiv_2511_05783.e1LinearIsometryEquiv`,
  `Papers.arxiv_2511_05783.e1IsometryEquiv`, `Papers.arxiv_2511_05783.norm_e1_sq`,
  `Papers.arxiv_2511_05783.toQuadraticForm'_fin1`: isometric bridge between
  `EuclideanSpace ℝ (Fin 1)` and `ℝ`, together with norm, derivative, and quadratic-form identities.
- `Papers.arxiv_2511_05783.foldUnit`: the `1`-Lipschitz, `2`-periodic even folding map
  `ℝ → [0, 1]`.
- `Papers.arxiv_2511_05783.IsBoundedLipschitzOnUnit`,
  `Papers.arxiv_2511_05783.evenReflHolder`: bounded parabolic Hölder (`α = 1 / 2`) even
  `2`-periodic extension of bounded Lipschitz coefficients on `[0, 1] × [0, T]`.
- `Papers.arxiv_2511_05783.oddRefl`, `Papers.arxiv_2511_05783.oddReflC2Holder`: odd
  `2`-periodic `C^{2, 1/2}` extension of compatible `C³` initial data satisfying
  `ψ(0) = ψ(1) = ψ''(0) = ψ''(1) = 0`.
- `Papers.arxiv_2511_05783.dirichletParabolicSol`,
  `Papers.arxiv_2511_05783.dirichletParabolicSol_zero_left`,
  `Papers.arxiv_2511_05783.dirichletParabolicSol_one_right`,
  `Papers.arxiv_2511_05783.dirichletParabolicSol_init`,
  `Papers.arxiv_2511_05783.dirichletParabolicSol_pde`,
  `Papers.arxiv_2511_05783.dirichletParabolicSol_continuousOn`,
  `Papers.arxiv_2511_05783.dirichletParabolicSol_restrict_eq`: classical 1D Dirichlet parabolic
  solver on `[0, 1] × [0, T]` via whole-space parabolic Schauder solvability and reflection
  symmetry.
-/

public section

open Filter Metric Real Set Topology TauCeti TauCeti.ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2511_05783

/-! ### Fixed Hölder Exponent `α = 1 / 2` -/

/-- The fixed Hölder exponent `1 / 2 : ℝ≥0`. -/
noncomputable def halfNN : ℝ≥0 := ⟨1 / 2, by norm_num⟩

theorem coe_halfNN : (halfNN : ℝ) = 1 / 2 := by rfl

theorem halfNN_pos : (0 : ℝ≥0) < halfNN := by
  change (0 : ℝ) < 1 / 2
  norm_num

theorem halfNN_lt_one : halfNN < 1 := by
  change (1 / 2 : ℝ) < 1
  norm_num

theorem halfNN_le_one : halfNN ≤ 1 := halfNN_lt_one.le

/-! ### 1D Euclidean Bridge (`EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`) -/

/-- Embed `x : ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
def e1OfReal (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x)

/-- Extract the sole coordinate of a vector in `EuclideanSpace ℝ (Fin 1)`. -/
def realOfE1 (v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  v 0

@[simp]
theorem e1OfReal_apply (x : ℝ) (i : Fin 1) : e1OfReal x i = x := by rfl

@[simp]
theorem realOfE1_apply (v : EuclideanSpace ℝ (Fin 1)) : realOfE1 v = v 0 := by rfl

theorem realOfE1_e1OfReal (x : ℝ) : realOfE1 (e1OfReal x) = x := by rfl

theorem e1OfReal_realOfE1 (v : EuclideanSpace ℝ (Fin 1)) : e1OfReal (realOfE1 v) = v := by
  ext i
  fin_cases i
  rfl

theorem e1OfReal_zero : e1OfReal 0 = 0 := by
  ext i
  fin_cases i
  rfl

theorem e1OfReal_one_eq_single : e1OfReal 1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  fin_cases i
  simp [EuclideanSpace.single]

@[simp]
theorem e1OfReal_add (x y : ℝ) : e1OfReal (x + y) = e1OfReal x + e1OfReal y := by
  ext i
  fin_cases i
  rfl

@[simp]
theorem e1OfReal_sub (x y : ℝ) : e1OfReal (x - y) = e1OfReal x - e1OfReal y := by
  ext i
  fin_cases i
  rfl

@[simp]
theorem e1OfReal_neg (x : ℝ) : e1OfReal (-x) = -e1OfReal x := by
  ext i
  fin_cases i
  rfl

@[simp]
theorem e1OfReal_smul (c x : ℝ) : e1OfReal (c * x) = c • e1OfReal x := by
  ext i
  fin_cases i
  rfl

theorem norm_e1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simpa using Real.sqrt_sq_eq_abs (v 0)

theorem norm_e1_sq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [norm_e1, sq_abs]

@[simp]
theorem norm_e1OfReal (x : ℝ) : ‖e1OfReal x‖ = |x| := by
  rw [norm_e1, e1OfReal_apply]

theorem dist_e1 (v w : EuclideanSpace ℝ (Fin 1)) : dist v w = |v 0 - w 0| := by
  rw [dist_eq_norm, norm_e1]
  rfl

/-- The canonical linear isometric equivalence `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`. -/
noncomputable def e1LinearIsometryEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun := realOfE1
  invFun := e1OfReal
  left_inv := e1OfReal_realOfE1
  right_inv := realOfE1_e1OfReal
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    change ‖realOfE1 v‖ = ‖v‖
    rw [Real.norm_eq_abs, norm_e1, realOfE1_apply]

/-- The canonical isometric equivalence `EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ`. -/
noncomputable def e1IsometryEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ :=
  e1LinearIsometryEquiv.toIsometryEquiv

@[simp]
theorem e1LinearIsometryEquiv_apply (v : EuclideanSpace ℝ (Fin 1)) :
    e1LinearIsometryEquiv v = v 0 := by rfl

@[simp]
theorem e1LinearIsometryEquiv_symm_apply (x : ℝ) :
    e1LinearIsometryEquiv.symm x = e1OfReal x := by rfl

@[simp]
theorem e1IsometryEquiv_apply (v : EuclideanSpace ℝ (Fin 1)) :
    e1IsometryEquiv v = v 0 := by rfl

@[simp]
theorem e1IsometryEquiv_symm_apply (x : ℝ) :
    e1IsometryEquiv.symm x = e1OfReal x := by rfl

/-- On `Fin 1`, the quadratic form of `Matrix.of a` evaluates to `a 0 0 * (ξ 0) ^ 2`. -/
theorem toQuadraticForm'_fin1 (a : Fin 1 → Fin 1 → ℝ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    (Matrix.of a).toQuadraticForm' ξ = a 0 0 * (ξ 0) ^ 2 := by
  simp [Matrix.toQuadraticForm'_apply, Matrix.mulVec, dotProduct]
  ring

/-- Composing a `C^n` scalar function with `realOfE1` preserves `ContDiff`. -/
theorem contDiff_comp_realOfE1 {n : WithTop ℕ∞} {g : ℝ → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun v : EuclideanSpace ℝ (Fin 1) ↦ g (v 0)) :=
  hg.comp e1LinearIsometryEquiv.contDiff

/-- The `k`-th iterated Fréchet derivative of `v ↦ g (v 0)` has the same norm as the `k`-th
scalar iterated derivative of `g` at `v 0`. -/
theorem norm_iteratedFDeriv_comp_realOfE1 (k : ℕ) (g : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin 1)) :
    ‖iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w 0)) v‖ =
      ‖iteratedDeriv k g (v 0)‖ := by
  have h1 : (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w 0)) = g ∘ e1LinearIsometryEquiv := rfl
  rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  rfl

/-- The `k`-th iterated Fréchet derivative of `v ↦ g (v 0)` preserves distances from
`iteratedDeriv`. -/
theorem dist_iteratedFDeriv_comp_realOfE1 (k : ℕ) (g : ℝ → ℝ)
    (v w : EuclideanSpace ℝ (Fin 1)) :
    dist (iteratedFDeriv ℝ k (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0)) v)
      (iteratedFDeriv ℝ k (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0)) w) =
      dist (iteratedDeriv k g (v 0)) (iteratedDeriv k g (w 0)) := by
  have h1 : (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0)) =
      g ∘ e1LinearIsometryEquiv.toContinuousLinearEquiv := rfl
  rw [h1, dist_eq_norm,
    e1LinearIsometryEquiv.toContinuousLinearEquiv.iteratedFDeriv_comp_right,
    e1LinearIsometryEquiv.toContinuousLinearEquiv.iteratedFDeriv_comp_right]
  set M := iteratedFDeriv ℝ k g (e1LinearIsometryEquiv v) -
      iteratedFDeriv ℝ k g (e1LinearIsometryEquiv w)
  have hsub :
      (iteratedFDeriv ℝ k g (e1LinearIsometryEquiv v)).compContinuousLinearMap
        (fun _ ↦ e1LinearIsometryEquiv.toContinuousLinearMap) -
      (iteratedFDeriv ℝ k g (e1LinearIsometryEquiv w)).compContinuousLinearMap
        (fun _ ↦ e1LinearIsometryEquiv.toContinuousLinearMap) =
      M.compContinuousLinearMap (fun _ ↦ e1LinearIsometryEquiv.toContinuousLinearMap) := by
    ext m
    simp [M]
  change ‖(iteratedFDeriv ℝ k g (e1LinearIsometryEquiv v)).compContinuousLinearMap
        (fun _ ↦ e1LinearIsometryEquiv.toContinuousLinearMap) -
      (iteratedFDeriv ℝ k g (e1LinearIsometryEquiv w)).compContinuousLinearMap
        (fun _ ↦ e1LinearIsometryEquiv.toContinuousLinearMap)‖ = _
  rw [hsub]
  have hnorm_eq : ‖M.compContinuousLinearMap
      (fun _ ↦ e1LinearIsometryEquiv.toContinuousLinearMap)‖ = ‖M‖ := by
    apply le_antisymm
    · have hle := M.norm_compContinuousLinearMap_le
        (fun _ : Fin k ↦ e1LinearIsometryEquiv.toContinuousLinearMap)
      have hle_one : ‖e1LinearIsometryEquiv.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [norm_e1]
      have hprod : ∏ _i : Fin k, ‖e1LinearIsometryEquiv.toContinuousLinearMap‖ ≤ 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hle_one
      exact hle.trans (mul_le_of_le_one_right (norm_nonneg M) hprod)
    · have hrec : (M.compContinuousLinearMap
          (fun _ ↦ e1LinearIsometryEquiv.toContinuousLinearMap)).compContinuousLinearMap
          (fun _ ↦ e1LinearIsometryEquiv.symm.toContinuousLinearMap) = M :=
        ContinuousMultilinearMap.ext fun m ↦ by simp
      rw [← hrec]
      have hle := (M.compContinuousLinearMap
          (fun _ ↦ e1LinearIsometryEquiv.toContinuousLinearMap)).norm_compContinuousLinearMap_le
        (fun _ : Fin k ↦ e1LinearIsometryEquiv.symm.toContinuousLinearMap)
      have hle_one : ‖e1LinearIsometryEquiv.symm.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
      have hprod : ∏ _i : Fin k, ‖e1LinearIsometryEquiv.symm.toContinuousLinearMap‖ ≤ 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hle_one
      exact hle.trans (mul_le_of_le_one_right (norm_nonneg _) hprod)
  rw [hnorm_eq, show ‖M‖ = dist (iteratedFDeriv ℝ k g (v 0)) (iteratedFDeriv ℝ k g (w 0)) from
    (dist_eq_norm _ _).symm, iteratedFDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).dist_map _ _

/-- Directional derivative along `EuclideanSpace.single 0 1` equals the scalar derivative along
`e1OfReal`. -/
theorem hasDerivAt_comp_e1OfReal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin 1) → F} {L : EuclideanSpace ℝ (Fin 1) →L[ℝ] F} {x : ℝ}
    (hu : HasFDerivAt u L (e1OfReal x)) :
    HasDerivAt (fun ξ : ℝ ↦ u (e1OfReal ξ)) (L (EuclideanSpace.single 0 1)) x := by
  have he1 : HasDerivAt e1OfReal (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
    have h := (e1LinearIsometryEquiv.symm.hasFDerivAt (x := x)).hasDerivAt
    have hfun : (⇑e1LinearIsometryEquiv.symm : ℝ → EuclideanSpace ℝ (Fin 1)) = e1OfReal :=
      funext e1LinearIsometryEquiv_symm_apply
    have hval : (e1LinearIsometryEquiv.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) 1 =
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := e1OfReal_one_eq_single
    rw [hfun, hval] at h
    exact h
  exact hu.comp_hasDerivAt x he1

/-- Scalar derivative along `e1OfReal` equals `fderiv` evaluated at `EuclideanSpace.single 0 1`. -/
theorem deriv_comp_e1OfReal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : EuclideanSpace ℝ (Fin 1) → F} {L : EuclideanSpace ℝ (Fin 1) →L[ℝ] F} {x : ℝ}
    (hu : HasFDerivAt u L (e1OfReal x)) :
    deriv (fun ξ : ℝ ↦ u (e1OfReal ξ)) x = L (EuclideanSpace.single 0 1) :=
  (hasDerivAt_comp_e1OfReal hu).deriv

/-- Second scalar derivative along `e1OfReal` equals the second Fréchet derivative evaluated at
`(EuclideanSpace.single 0 1, EuclideanSpace.single 0 1)`. -/
theorem deriv_deriv_comp_e1OfReal {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    {u' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ}
    {H : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ} {x : ℝ}
    (hu : ∀ y, HasFDerivAt u (u' y) y) (hu' : HasFDerivAt u' H (e1OfReal x)) :
    deriv (fun ξ : ℝ ↦ deriv (fun ζ : ℝ ↦ u (e1OfReal ζ)) ξ) x =
      H (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := by
  have hfun : (fun ξ : ℝ ↦ deriv (fun ζ : ℝ ↦ u (e1OfReal ζ)) ξ) =
      fun ξ ↦ u' (e1OfReal ξ) (EuclideanSpace.single 0 1) :=
    funext fun ξ ↦ deriv_comp_e1OfReal (hu (e1OfReal ξ))
  rw [hfun]
  have h1 : HasDerivAt (fun ξ : ℝ ↦ u' (e1OfReal ξ)) (H (EuclideanSpace.single 0 1)) x :=
    hasDerivAt_comp_e1OfReal hu'
  have hev : HasDerivAt (fun ξ : ℝ ↦ u' (e1OfReal ξ) (EuclideanSpace.single 0 1))
      ((H (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1)) x := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt.comp_hasDerivAt x h1
    exact hcomp
  exact hev.deriv

/-! ### 1-Lipschitz 2-Periodic Even Fold `foldUnit` -/

/-- The `1`-Lipschitz, `2`-periodic even folding map `ℝ → [0, 1]`, defined as the distance to
`2ℤ`. -/
noncomputable def foldUnit (x : ℝ) : ℝ :=
  Metric.infDist x (Set.range fun n : ℤ ↦ (2 * n : ℝ))

theorem foldUnit_def (x : ℝ) :
    foldUnit x = Metric.infDist x (Set.range fun n : ℤ ↦ (2 * n : ℝ)) := by rfl

theorem lipschitzWith_foldUnit : LipschitzWith 1 foldUnit := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.2 Metric.infDist_le_infDist_add_dist,
    sub_le_iff_le_add'.2 (by rw [dist_comm]; exact Metric.infDist_le_infDist_add_dist)⟩

theorem foldUnit_nonneg (x : ℝ) : 0 ≤ foldUnit x :=
  Metric.infDist_nonneg

theorem foldUnit_le_one (x : ℝ) : foldUnit x ≤ 1 := by
  let k : ℤ := round (x / 2)
  have hmem : (2 * k : ℝ) ∈ Set.range (fun n : ℤ ↦ (2 * n : ℝ)) := ⟨k, rfl⟩
  have hle : foldUnit x ≤ dist x (2 * k : ℝ) := Metric.infDist_le_dist_of_mem hmem
  have hround : |x / 2 - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (x / 2)
  have hdist : dist x (2 * k : ℝ) = 2 * |x / 2 - (k : ℝ)| := by
    rw [Real.dist_eq]
    have hEq : x - (2 * k : ℝ) = 2 * (x / 2 - (k : ℝ)) := by ring
    rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem foldUnit_mem_Icc (x : ℝ) : foldUnit x ∈ Icc (0 : ℝ) 1 :=
  ⟨foldUnit_nonneg x, foldUnit_le_one x⟩

theorem foldUnit_eq_self {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : foldUnit x = x := by
  apply le_antisymm
  · have hmem : (0 : ℝ) ∈ Set.range (fun n : ℤ ↦ (2 * n : ℝ)) := ⟨0, by simp⟩
    have hle := Metric.infDist_le_dist_of_mem (x := x) hmem
    simpa [foldUnit, Real.dist_eq, abs_of_nonneg hx.1] using hle
  · refine (Metric.le_infDist ⟨0, by simp⟩).2 fun y hy ↦ ?_
    rcases hy with ⟨n, rfl⟩
    rw [Real.dist_eq]
    rcases le_or_gt n 0 with hn | hn
    · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith [hx.1])]
      linarith
    · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [abs_of_nonpos (by linarith [hx.2])]
      linarith [hx.2]

theorem foldUnit_neg (x : ℝ) : foldUnit (-x) = foldUnit x := by
  have hle : ∀ y : ℝ, foldUnit (-y) ≤ foldUnit y := fun y ↦ by
    refine (Metric.le_infDist ⟨0, by simp⟩).2 fun z hz ↦ ?_
    rcases hz with ⟨n, rfl⟩
    have hmem : (2 * ((-n : ℤ) : ℝ)) ∈ Set.range (fun m : ℤ ↦ (2 * m : ℝ)) := ⟨-n, rfl⟩
    calc foldUnit (-y) ≤ dist (-y) (2 * ((-n : ℤ) : ℝ)) := Metric.infDist_le_dist_of_mem hmem
      _ = dist y (2 * n : ℝ) := by
        rw [Real.dist_eq, Real.dist_eq]
        have hEq : -y - 2 * ((-n : ℤ) : ℝ) = -(y - (2 * n : ℝ)) := by push_cast; ring
        rw [hEq, abs_neg]
  exact le_antisymm (hle x) (by simpa using hle (-x))

theorem foldUnit_add_two_mul_int (x : ℝ) (k : ℤ) : foldUnit (x + 2 * (k : ℝ)) = foldUnit x := by
  have hle : ∀ y : ℝ, ∀ m : ℤ, foldUnit (y + 2 * (m : ℝ)) ≤ foldUnit y := fun y m ↦ by
    refine (Metric.le_infDist ⟨0, by simp⟩).2 fun z hz ↦ ?_
    rcases hz with ⟨n, rfl⟩
    have hmem : (2 * ((n + m : ℤ) : ℝ)) ∈ Set.range (fun j : ℤ ↦ (2 * j : ℝ)) := ⟨n + m, rfl⟩
    calc foldUnit (y + 2 * (m : ℝ)) ≤ dist (y + 2 * (m : ℝ)) (2 * ((n + m : ℤ) : ℝ)) :=
          Metric.infDist_le_dist_of_mem hmem
      _ = dist y (2 * n : ℝ) := by
          rw [Real.dist_eq, Real.dist_eq]
          push_cast
          ring_nf
  refine le_antisymm (hle x k) ?_
  have h := hle (x + 2 * (k : ℝ)) (-k)
  have hEq : x + 2 * (k : ℝ) + 2 * ((-k : ℤ) : ℝ) = x := by push_cast; ring
  rwa [hEq] at h

theorem foldUnit_add_two (x : ℝ) : foldUnit (x + 2) = foldUnit x := by
  simpa using foldUnit_add_two_mul_int x 1

theorem foldUnit_two_sub (x : ℝ) : foldUnit (2 - x) = foldUnit x := by
  have hEq : 2 - x = -x + 2 := by ring
  rw [hEq, foldUnit_add_two, foldUnit_neg]

/-! ### Even 2-Periodic Parabolic Hölder Extension `evenReflHolder` -/

/-- A function `F : ℝ → ℝ → ℝ` is bounded and jointly Lipschitz on `[0, 1] × [0, T]`. -/
def IsBoundedLipschitzOnUnit (T : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |F x t| ≤ M) ∧
    (∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) T,
      ∀ x₂ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) T,
      |F x₁ t₁ - F x₂ t₂| ≤ L * (|x₁ - x₂| + |t₁ - t₂|))

/-- Characterization of `IsBoundedLipschitzOnUnit`. -/
theorem isBoundedLipschitzOnUnit_iff (T : ℝ) (F : ℝ → ℝ → ℝ) :
    IsBoundedLipschitzOnUnit T F ↔
      ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, |F x t| ≤ M) ∧
        (∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) T,
          ∀ x₂ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) T,
          |F x₁ t₁ - F x₂ t₂| ≤ L * (|x₁ - x₂| + |t₁ - t₂|)) :=
  Iff.rfl

/-- Restricting a bounded Lipschitz coefficient on `[0, 1] × [0, T₂]` to `[0, 1] × [0, T₁]`. -/
theorem IsBoundedLipschitzOnUnit.mono {T₁ T₂ : ℝ} {F : ℝ → ℝ → ℝ} (h : T₁ ≤ T₂)
    (hF : IsBoundedLipschitzOnUnit T₂ F) : IsBoundedLipschitzOnUnit T₁ F := by
  obtain ⟨M, L, hM, hL, hbdd, hlip⟩ := hF
  exact ⟨M, L, hM, hL, fun x hx t ht ↦ hbdd x hx t ⟨ht.1, ht.2.trans h⟩,
    fun x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂ ↦
      hlip x₁ hx₁ t₁ ⟨ht₁.1, ht₁.2.trans h⟩ x₂ hx₂ t₂ ⟨ht₂.1, ht₂.2.trans h⟩⟩

/-- Helper: a real-valued function on a metric space satisfying
`dist (f p) (f q) ≤ C * (dist p q) ^ (1 / 2)` is `halfNN`-Hölder. -/
private theorem holderWith_halfNN_of_dist_le {X : Type*} [MetricSpace X] {f : X → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ p q : X, dist (f p) (f q) ≤ C * (dist p q) ^ (1 / 2 : ℝ)) :
    HolderWith ⟨C, hC⟩ halfNN f := by
  intro p q
  rw [edist_dist, edist_dist]
  have h1 : ENNReal.ofReal (dist (f p) (f q)) ≤
      ENNReal.ofReal (C * (dist p q) ^ (1 / 2 : ℝ)) :=
    ENNReal.ofReal_le_ofReal (hf p q)
  let c : ℝ≥0 := ⟨C, hC⟩
  have hC_eq : ENNReal.ofReal C = (c : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hC
  rw [ENNReal.ofReal_mul hC, hC_eq,
    ← ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := p) (y := q)) (by norm_num)] at h1
  simpa [c, coe_halfNN] using h1

private theorem memHolder_evenRefl (T : ℝ) (F : ℝ → ℝ → ℝ) (hF : IsBoundedLipschitzOnUnit T F) :
    MemHolder halfNN
      (fun p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T ↦
        F (foldUnit ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).space 0))
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).time) := by
  obtain ⟨M, L, hM, hL, hbdd, hlip⟩ := hF
  refine ⟨⟨2 * L + 2 * M, by positivity⟩, holderWith_halfNN_of_dist_le (by positivity) fun p q ↦ ?_⟩
  set xp := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).space
  set xq := (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).space
  set tp := (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).time
  set tq := (q : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).time
  have htp : tp ∈ Icc (0 : ℝ) T := mem_slab.mp p.2
  have htq : tq ∈ Icc (0 : ℝ) T := mem_slab.mp q.2
  have hfxp : foldUnit (xp 0) ∈ Icc (0 : ℝ) 1 := foldUnit_mem_Icc _
  have hfxq : foldUnit (xq 0) ∈ Icc (0 : ℝ) 1 := foldUnit_mem_Icc _
  have hd_eq : dist p q = |xp 0 - xq 0| + √|tp - tq| := by
    rw [Subtype.dist_eq, ParabolicSpaceTime.dist_eq, dist_e1]
  rw [Real.dist_eq]
  rcases le_total (dist p q) 1 with hd | hd
  · have hfold : |foldUnit (xp 0) - foldUnit (xq 0)| ≤ |xp 0 - xq 0| := by
      have h := lipschitzWith_foldUnit.dist_le_mul (xp 0) (xq 0)
      simpa [Real.dist_eq] using h
    have hsp : |xp 0 - xq 0| ≤ dist p q := by
      rw [hd_eq]; linarith [Real.sqrt_nonneg |tp - tq|]
    have htm : |tp - tq| ≤ dist p q := by
      simpa [Subtype.dist_eq] using
        ParabolicSpaceTime.abs_time_sub_le_dist_of_dist_le_one p.1 q.1 hd
    have hdpow : dist p q ≤ (dist p q) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (dist p q) ^ 2 ≤ dist p q := by nlinarith [dist_nonneg (x := p) (y := q)]
      calc dist p q = √((dist p q) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(dist p q) := Real.sqrt_le_sqrt hsq
    calc |F (foldUnit (xp 0)) tp - F (foldUnit (xq 0)) tq|
        ≤ L * (|foldUnit (xp 0) - foldUnit (xq 0)| + |tp - tq|) :=
          hlip _ hfxp _ htp _ hfxq _ htq
      _ ≤ L * (dist p q + dist p q) := by nlinarith
      _ = 2 * L * dist p q := by ring
      _ ≤ 2 * L * (dist p q) ^ (1 / 2 : ℝ) := by gcongr
      _ ≤ (2 * L + 2 * M) * (dist p q) ^ (1 / 2 : ℝ) := by
          nlinarith [Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) (1 / 2 : ℝ)]
  · have h1le : (1 : ℝ) ≤ (dist p q) ^ (1 / 2 : ℝ) := Real.one_le_rpow hd (by norm_num)
    have htri : |F (foldUnit (xp 0)) tp - F (foldUnit (xq 0)) tq| ≤ 2 * M := by
      have h1 := hbdd _ hfxp _ htp
      have h2 := hbdd _ hfxq _ htq
      calc |F (foldUnit (xp 0)) tp - F (foldUnit (xq 0)) tq|
          ≤ |F (foldUnit (xp 0)) tp| + |F (foldUnit (xq 0)) tq| := abs_sub _ _
        _ ≤ 2 * M := by linarith
    calc |F (foldUnit (xp 0)) tp - F (foldUnit (xq 0)) tq|
        ≤ 2 * M := htri
      _ ≤ 2 * M * (dist p q) ^ (1 / 2 : ℝ) := by nlinarith
      _ ≤ (2 * L + 2 * M) * (dist p q) ^ (1 / 2 : ℝ) := by
          nlinarith [Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) (1 / 2 : ℝ)]

/-- The even `2`-periodic parabolic Hölder (`α = 1 / 2`) extension of a bounded Lipschitz
coefficient `F` on `[0, 1] × [0, T]`. -/
noncomputable def evenReflHolder (T : ℝ) (F : ℝ → ℝ → ℝ)
    (hF : IsBoundedLipschitzOnUnit T F) :
    HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ :=
  let g : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T → ℝ := fun p ↦
    F (foldUnit ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).space 0))
      (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).time
  have hmem : MemHolder halfNN g := memHolder_evenRefl T F hF
  have hcont : Continuous g := hmem.holderWith.continuous halfNN_pos
  have hM : ∃ M : ℝ, ∀ p, ‖g p‖ ≤ M := by
    obtain ⟨M, _, _, _, hbdd, _⟩ := hF
    exact ⟨M, fun p ↦ by
      simpa [Real.norm_eq_abs, g] using hbdd _ (foldUnit_mem_Icc _) _ (mem_slab.mp p.2)⟩
  let bcf : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨g, hcont⟩ (2 * hM.choose) fun p q ↦ by
      have h1 := hM.choose_spec p
      have h2 := hM.choose_spec q
      calc dist (g p) (g q) ≤ ‖g p‖ + ‖g q‖ := by
            rw [dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ 2 * hM.choose := by linarith
  HolderSpace.ofBoundedContinuousFunction bcf hmem

@[simp]
theorem evenReflHolder_apply (T : ℝ) (F : ℝ → ℝ → ℝ) (hF : IsBoundedLipschitzOnUnit T F)
    (p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) :
    evenReflHolder T F hF p =
      F (foldUnit ((p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).space 0))
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin 1))).time := by
  simp [evenReflHolder, HolderSpace.ofBoundedContinuousFunction_apply]

theorem evenReflHolder_eq_on_unit {T : ℝ} {F : ℝ → ℝ → ℝ} (hF : IsBoundedLipschitzOnUnit T F)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (t : Icc (0 : ℝ) T) :
    evenReflHolder T F hF (slabMk (e1OfReal x) t) = F x t := by
  simp [foldUnit_eq_self hx]

theorem evenReflHolder_neg {T : ℝ} {F : ℝ → ℝ → ℝ} (hF : IsBoundedLipschitzOnUnit T F)
    (v : EuclideanSpace ℝ (Fin 1)) (t : Icc (0 : ℝ) T) :
    evenReflHolder T F hF (slabMk (-v) t) = evenReflHolder T F hF (slabMk v t) := by
  simp only [evenReflHolder_apply, space_slabMk, time_slabMk]
  change F (foldUnit (-v 0)) t = F (foldUnit (v 0)) t
  rw [foldUnit_neg]

theorem evenReflHolder_two_sub {T : ℝ} {F : ℝ → ℝ → ℝ} (hF : IsBoundedLipschitzOnUnit T F)
    (v : EuclideanSpace ℝ (Fin 1)) (t : Icc (0 : ℝ) T) :
    evenReflHolder T F hF (slabMk (e1OfReal (2 - v 0)) t) =
      evenReflHolder T F hF (slabMk v t) := by
  simp only [evenReflHolder_apply, space_slabMk, time_slabMk, e1OfReal_apply]
  rw [foldUnit_two_sub]

/-! ### Odd 2-Periodic `C^{2, 1/2}` Extension `oddReflC2Holder` -/

/-- The odd `2`-periodic extension of `ψ : ℝ → ℝ` from `[0, 1]` to `ℝ`. -/
noncomputable def oddRefl (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  let r := x - 2 * (⌊x / 2⌋ : ℝ)
  if r ≤ 1 then ψ r else -ψ (2 - r)

theorem oddRefl_add_two (ψ : ℝ → ℝ) (x : ℝ) : oddRefl ψ (x + 2) = oddRefl ψ x := by
  unfold oddRefl
  have hdiv : (x + 2) / 2 = x / 2 + 1 := by ring
  rw [hdiv, Int.floor_add_one]
  push_cast
  have hr : x + 2 - 2 * ((⌊x / 2⌋ : ℝ) + 1) = x - 2 * (⌊x / 2⌋ : ℝ) := by ring
  rw [hr]

theorem oddRefl_add_two_mul_int (ψ : ℝ → ℝ) (x : ℝ) (k : ℤ) :
    oddRefl ψ (x + 2 * (k : ℝ)) = oddRefl ψ x := by
  unfold oddRefl
  have hdiv : (x + 2 * (k : ℝ)) / 2 = x / 2 + (k : ℝ) := by ring
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  have hr : x + 2 * (k : ℝ) - 2 * ((⌊x / 2⌋ : ℝ) + (k : ℝ)) = x - 2 * (⌊x / 2⌋ : ℝ) := by ring
  rw [hr]

theorem oddRefl_eq_on_Icc (ψ : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    oddRefl ψ x = ψ x := by
  unfold oddRefl
  have hfl : ⌊x / 2⌋ = 0 := Int.floor_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp [hfl, hx.2]

theorem oddRefl_eq_on_Icc_one_two {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) (h1 : ψ 1 = 0)
    {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    oddRefl ψ x = -ψ (2 - x) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · rw [oddRefl_eq_on_Icc ψ ⟨by norm_num, le_rfl⟩]; norm_num [h1]
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · have hEq : (2 : ℝ) = 0 + 2 := by norm_num
      rw [hEq, oddRefl_add_two, oddRefl_eq_on_Icc ψ ⟨le_rfl, by norm_num⟩]
      norm_num [h0]
    · unfold oddRefl
      have hfl : ⌊x / 2⌋ = 0 := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      have hnot : ¬ (x - 2 * (⌊x / 2⌋ : ℝ) ≤ 1) := by rw [hfl]; simp; linarith
      simp only [hfl, Int.cast_zero, mul_zero, sub_zero]
      split_ifs with hle
      · linarith
      · rfl

theorem oddRefl_neg {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) (h1 : ψ 1 = 0) (x : ℝ) :
    oddRefl ψ (-x) = -oddRefl ψ x := by
  set n : ℤ := ⌊x / 2⌋
  set r : ℝ := x - 2 * (n : ℝ)
  have hr0 : 0 ≤ r := by have := Int.floor_le (x / 2); linarith
  have hr2 : r < 2 := by have := Int.lt_floor_add_one (x / 2); linarith
  have hx_eq : x = r + 2 * (n : ℝ) := by ring
  have hnx_eq : -x = (2 - r) + 2 * ((-n - 1 : ℤ) : ℝ) := by push_cast; ring
  conv_lhs => rw [hnx_eq]
  conv_rhs => rw [hx_eq]
  rw [oddRefl_add_two_mul_int, oddRefl_add_two_mul_int]
  rcases le_total r 1 with hr1 | hr1
  · rw [oddRefl_eq_on_Icc ψ ⟨hr0, hr1⟩,
      oddRefl_eq_on_Icc_one_two h0 h1 ⟨by linarith, by linarith⟩]
    ring_nf
  · rw [oddRefl_eq_on_Icc_one_two h0 h1 ⟨hr1, hr2.le⟩,
      oddRefl_eq_on_Icc ψ ⟨by linarith, by linarith⟩]
    ring

theorem oddRefl_two_sub {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) (h1 : ψ 1 = 0) (x : ℝ) :
    oddRefl ψ (2 - x) = -oddRefl ψ x := by
  have hEq : 2 - x = -x + 2 := by ring
  rw [hEq, oddRefl_add_two, oddRefl_neg h0 h1]

/-- A function that is `K`-Lipschitz on every unit integer interval `[m, m + 1]` is globally
`K`-Lipschitz on `ℝ`. -/
private theorem lipschitzWith_of_lipschitzOnWith_Icc_int {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : ∀ m : ℤ, LipschitzOnWith K f (Icc (m : ℝ) (m + 1))) :
    LipschitzWith K f := by
  have hle : ∀ (n : ℕ) (x y : ℝ), x ≤ y → ⌊y⌋ - ⌊x⌋ ≤ (n : ℤ) →
      |f y - f x| ≤ (K : ℝ) * (y - x) := by
    intro n
    induction n with
    | zero =>
      intro x y hxy hfl
      have hmono : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
      have hEq : ⌊y⌋ = ⌊x⌋ := by omega
      have hx_mem : x ∈ Icc ((⌊x⌋ : ℝ)) ((⌊x⌋ : ℝ) + 1) :=
        ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
      have hy_mem : y ∈ Icc ((⌊x⌋ : ℝ)) ((⌊x⌋ : ℝ) + 1) := by
        rw [← hEq]
        exact ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩
      have h := (hf ⌊x⌋).dist_le_mul _ hy_mem _ hx_mem
      simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)] using h
    | succ n ih =>
      intro x y hxy hfl
      rcases eq_or_lt_of_le (Int.floor_mono hxy) with hEq | hlt
      · exact ih x y hxy (by omega)
      · set z : ℝ := (⌊x⌋ : ℝ) + 1
        have hxz : x ≤ z := (Int.lt_floor_add_one x).le
        have hzy : z ≤ y := by
          have h1 : ⌊x⌋ + 1 ≤ ⌊y⌋ := hlt
          have h2 : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) := by exact_mod_cast h1
          have h3 : z ≤ (⌊y⌋ : ℝ) := by simpa [z] using h2
          exact h3.trans (Int.floor_le y)
        have hflz : ⌊z⌋ = ⌊x⌋ + 1 := by
          have : z = ((⌊x⌋ + 1 : ℤ) : ℝ) := by push_cast; rfl
          rw [this, Int.floor_intCast]
        have h1 : |f z - f x| ≤ (K : ℝ) * (z - x) := by
          have hx_mem : x ∈ Icc ((⌊x⌋ : ℝ)) ((⌊x⌋ : ℝ) + 1) := ⟨Int.floor_le x, hxz⟩
          have hz_mem : z ∈ Icc ((⌊x⌋ : ℝ)) ((⌊x⌋ : ℝ) + 1) := ⟨by linarith, le_rfl⟩
          have h := (hf ⌊x⌋).dist_le_mul _ hz_mem _ hx_mem
          simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxz)] using h
        have h2 : |f y - f z| ≤ (K : ℝ) * (y - z) := ih z y hzy (by omega)
        calc |f y - f x| = |(f y - f z) + (f z - f x)| := by ring_nf
          _ ≤ |f y - f z| + |f z - f x| := abs_add_le _ _
          _ ≤ (K : ℝ) * (y - z) + (K : ℝ) * (z - x) := add_le_add h2 h1
          _ = (K : ℝ) * (y - x) := by ring
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · have h := hle (Int.toNat (⌊y⌋ - ⌊x⌋)) x y hxy (by
      have h0 : 0 ≤ ⌊y⌋ - ⌊x⌋ := sub_nonneg.2 (Int.floor_mono hxy)
      omega)
    rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy)]
    exact h
  · have h := hle (Int.toNat (⌊x⌋ - ⌊y⌋)) y x hyx (by
      have h0 : 0 ≤ ⌊x⌋ - ⌊y⌋ := sub_nonneg.2 (Int.floor_mono hyx)
      omega)
    simpa [abs_of_nonneg (sub_nonneg.2 hyx)] using h

private theorem oddRefl_eq_on_even_Icc (ψ : ℝ → ℝ) (k : ℤ) {x : ℝ}
    (hx : x ∈ Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) :
    oddRefl ψ x = ψ (x - 2 * (k : ℝ)) := by
  have hEq : x = (x - 2 * (k : ℝ)) + 2 * (k : ℝ) := by ring
  conv_lhs => rw [hEq]
  rw [oddRefl_add_two_mul_int, oddRefl_eq_on_Icc ψ ⟨by linarith [hx.1], by linarith [hx.2]⟩]

private theorem oddRefl_eq_on_odd_Icc {ψ : ℝ → ℝ} (h0 : ψ 0 = 0) (h1 : ψ 1 = 0) (k : ℤ) {x : ℝ}
    (hx : x ∈ Icc (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2)) :
    oddRefl ψ x = -ψ (2 * (k : ℝ) + 2 - x) := by
  have hEq : x = (x - 2 * (k : ℝ)) + 2 * (k : ℝ) := by ring
  conv_lhs => rw [hEq]
  rw [oddRefl_add_two_mul_int,
    oddRefl_eq_on_Icc_one_two h0 h1 ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  ring_nf

private theorem foldUnit_eq_on_even_Icc (k : ℤ) {x : ℝ}
    (hx : x ∈ Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) :
    foldUnit x = x - 2 * (k : ℝ) := by
  have hEq : x = (x - 2 * (k : ℝ)) + 2 * (k : ℝ) := by ring
  conv_lhs => rw [hEq]
  rw [foldUnit_add_two_mul_int, foldUnit_eq_self ⟨by linarith [hx.1], by linarith [hx.2]⟩]

private theorem foldUnit_eq_on_odd_Icc (k : ℤ) {x : ℝ}
    (hx : x ∈ Icc (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2)) :
    foldUnit x = 2 * (k : ℝ) + 2 - x := by
  have hEq : x = (x - 2 * (k : ℝ)) + 2 * (k : ℝ) := by ring
  conv_lhs => rw [hEq]
  rw [foldUnit_add_two_mul_int, ← foldUnit_two_sub]
  have h2 : 2 - (x - 2 * (k : ℝ)) = 2 * (k : ℝ) + 2 - x := by ring
  rw [h2, foldUnit_eq_self ⟨by linarith [hx.2], by linarith [hx.1]⟩]

/-- Helper: gluing left and right closed-interval derivatives on `[m - 1, m]` and `[m, m + 1]`
gives a full derivative at `x = m`, and interior points inherit the derivative immediately. -/
private theorem hasDerivAt_of_eqOn_Icc_int {f f' : ℝ → ℝ}
    (hR : ∀ m : ℤ, ∃ h : ℝ → ℝ, EqOn f h (Icc (m : ℝ) (m + 1)) ∧
      ∀ x ∈ Icc (m : ℝ) (m + 1), HasDerivAt h (f' x) x)
    (x : ℝ) : HasDerivAt f (f' x) x := by
  set m : ℤ := ⌊x⌋
  have hm_le : (m : ℝ) ≤ x := Int.floor_le x
  have hm_lt : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  rcases eq_or_lt_of_le hm_le with hx_eq | hx_gt
  · obtain ⟨h₁, heq₁, hd₁⟩ := hR m
    obtain ⟨h₀, heq₀, hd₀⟩ := hR (m - 1)
    have hIci : HasDerivWithinAt f (f' x) (Ici x) x := by
      have hmem : Icc (m : ℝ) ((m : ℝ) + 1) ∈ 𝓝[Ici x] x := by
        rw [← hx_eq]; exact Icc_mem_nhdsGE (by linarith)
      have hev : f =ᶠ[𝓝[Ici x] x] h₁ := Filter.eventually_of_mem hmem fun y hy ↦ heq₁ hy
      exact (hd₁ x ⟨hm_le, hm_lt.le⟩).hasDerivWithinAt.congr_of_eventuallyEq hev
        (heq₁ ⟨hm_le, hm_lt.le⟩)
    have hIic : HasDerivWithinAt f (f' x) (Iic x) x := by
      have hx_mem : x ∈ Icc (((m - 1 : ℤ) : ℝ)) (((m - 1 : ℤ) : ℝ) + 1) := by
        push_cast; exact ⟨by linarith, by linarith⟩
      have hmem : Icc (((m - 1 : ℤ) : ℝ)) (((m - 1 : ℤ) : ℝ) + 1) ∈ 𝓝[Iic x] x := by
        have hEq1 : (((m - 1 : ℤ) : ℝ) + 1) = x := by push_cast; linarith
        rw [hEq1]; exact Icc_mem_nhdsLE (by push_cast; linarith)
      have hev : f =ᶠ[𝓝[Iic x] x] h₀ := Filter.eventually_of_mem hmem fun y hy ↦ heq₀ hy
      exact (hd₀ x hx_mem).hasDerivWithinAt.congr_of_eventuallyEq hev (heq₀ hx_mem)
    have hunion := hIic.union hIci
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · obtain ⟨h₁, heq₁, hd₁⟩ := hR m
    have hmem : Icc (m : ℝ) ((m : ℝ) + 1) ∈ 𝓝 x := Icc_mem_nhds hx_gt hm_lt
    have hev : f =ᶠ[𝓝 x] h₁ := Filter.eventually_of_mem hmem fun y hy ↦ heq₁ hy
    exact (hd₁ x ⟨hm_le, hm_lt.le⟩).congr_of_eventuallyEq hev

/-- First derivative of `oddRefl ψ` is `deriv ψ ∘ foldUnit`. -/
theorem hasDerivAt_oddRefl {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 0) (x : ℝ) :
    HasDerivAt (oddRefl ψ) (deriv ψ (foldUnit x)) x := by
  have hdiff : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  refine hasDerivAt_of_eqOn_Icc_int (f := oddRefl ψ) (f' := fun y ↦ deriv ψ (foldUnit y))
    (fun m ↦ ?_) x
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · refine ⟨fun y ↦ ψ (y - 2 * (k : ℝ)), ?_, ?_⟩
    · intro y hy
      have hy' : y ∈ Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1) := by push_cast at hy; exact hy
      exact oddRefl_eq_on_even_Icc ψ k hy'
    · intro y hy
      have hy' : y ∈ Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1) := by push_cast at hy; exact hy
      rw [foldUnit_eq_on_even_Icc k hy']
      have hc := (hdiff (y - 2 * (k : ℝ))).hasDerivAt.comp y
        ((hasDerivAt_id y).sub_const (2 * (k : ℝ)))
      simpa [Function.comp_def] using hc
  · refine ⟨fun y ↦ -ψ (2 * (k : ℝ) + 2 - y), ?_, ?_⟩
    · intro y hy
      have hy' : y ∈ Icc (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2) := by
        push_cast at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact oddRefl_eq_on_odd_Icc h0 h1 k hy'
    · intro y hy
      have hy' : y ∈ Icc (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2) := by
        push_cast at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [foldUnit_eq_on_odd_Icc k hy']
      have hc := (hdiff (2 * (k : ℝ) + 2 - y)).hasDerivAt.comp y
        ((hasDerivAt_const y (2 * (k : ℝ) + 2)).sub (hasDerivAt_id y))
      simpa [Function.comp_def, Pi.neg_def] using hc.neg

private theorem contDiff_deriv_of_three {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 2 (deriv ψ) := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by rfl, contDiff_succ_iff_deriv] at hψ
  exact hψ.2.2

private theorem contDiff_deriv_of_two {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (deriv ψ) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv] at hψ
  exact hψ.2.2

private theorem contDiff_deriv_of_one {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 0 (deriv ψ) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_deriv] at hψ
  exact hψ.2.2

/-- Second derivative of `oddRefl ψ` is `oddRefl (deriv (deriv ψ))`. -/
theorem hasDerivAt_deriv_oddRefl {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (h0'' : deriv (deriv ψ) 0 = 0) (h1'' : deriv (deriv ψ) 1 = 0) (x : ℝ) :
    HasDerivAt (fun y ↦ deriv ψ (foldUnit y)) (oddRefl (deriv (deriv ψ)) x) x := by
  have hdiff' : Differentiable ℝ (deriv ψ) :=
    (contDiff_deriv_of_three hψ).differentiable (by norm_num)
  refine hasDerivAt_of_eqOn_Icc_int (f := fun y ↦ deriv ψ (foldUnit y))
    (f' := oddRefl (deriv (deriv ψ))) (fun m ↦ ?_) x
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · refine ⟨fun y ↦ deriv ψ (y - 2 * (k : ℝ)), ?_, ?_⟩
    · intro y hy
      have hy' : y ∈ Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1) := by push_cast at hy; exact hy
      dsimp only
      rw [foldUnit_eq_on_even_Icc k hy']
    · intro y hy
      have hy' : y ∈ Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1) := by push_cast at hy; exact hy
      rw [oddRefl_eq_on_even_Icc _ k hy']
      have hc := (hdiff' (y - 2 * (k : ℝ))).hasDerivAt.comp y
        ((hasDerivAt_id y).sub_const (2 * (k : ℝ)))
      simpa [Function.comp_def] using hc
  · refine ⟨fun y ↦ deriv ψ (2 * (k : ℝ) + 2 - y), ?_, ?_⟩
    · intro y hy
      have hy' : y ∈ Icc (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2) := by
        push_cast at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      dsimp only
      rw [foldUnit_eq_on_odd_Icc k hy']
    · intro y hy
      have hy' : y ∈ Icc (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2) := by
        push_cast at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [oddRefl_eq_on_odd_Icc h0'' h1'' k hy']
      have hc := (hdiff' (2 * (k : ℝ) + 2 - y)).hasDerivAt.comp y
        ((hasDerivAt_const y (2 * (k : ℝ) + 2)).sub (hasDerivAt_id y))
      simpa [Function.comp_def] using hc

theorem deriv_oddRefl {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (h0 : ψ 0 = 0) (h1 : ψ 1 = 0) :
    deriv (oddRefl ψ) = fun x ↦ deriv ψ (foldUnit x) :=
  funext fun x ↦ (hasDerivAt_oddRefl hψ h0 h1 x).deriv

theorem deriv_deriv_oddRefl {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 0)
    (h0'' : deriv (deriv ψ) 0 = 0) (h1'' : deriv (deriv ψ) 1 = 0) :
    deriv (deriv (oddRefl ψ)) = oddRefl (deriv (deriv ψ)) := by
  rw [deriv_oddRefl hψ h0 h1]
  exact funext fun x ↦ (hasDerivAt_deriv_oddRefl hψ h0'' h1'' x).deriv

private theorem lipschitzWith_oddRefl_of_contDiff_one {ϕ : ℝ → ℝ} (hϕ : ContDiff ℝ 1 ϕ)
    (h0 : ϕ 0 = 0) (h1 : ϕ 1 = 0) :
    ∃ K : ℝ≥0, LipschitzWith K (oddRefl ϕ) := by
  have hcont' : Continuous (deriv ϕ) := (contDiff_deriv_of_one hϕ).continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hcont'.continuousOn
  set K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, lipschitzWith_of_lipschitzOnWith_Icc_int fun m ↦ ?_⟩
  have hlip_unit : LipschitzOnWith K ϕ (Icc (0 : ℝ) 1) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 1)
      (fun y _ ↦ ((hϕ.differentiable (by norm_num)) y).hasDerivAt.hasDerivWithinAt)
      fun y hy ↦ ?_
    change ‖deriv ϕ y‖ ≤ (K : ℝ)
    exact (hC y hy).trans (le_max_left _ _)
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hx' : x ∈ Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1) := by push_cast at hx; exact hx
    have hy' : y ∈ Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1) := by push_cast at hy; exact hy
    rw [oddRefl_eq_on_even_Icc ϕ k hx', oddRefl_eq_on_even_Icc ϕ k hy']
    have h := hlip_unit.dist_le_mul (x - 2 * (k : ℝ)) ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      (y - 2 * (k : ℝ)) ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    simpa [Real.dist_eq] using h
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hx' : x ∈ Icc (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2) := by
      push_cast at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy' : y ∈ Icc (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 2) := by
      push_cast at hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [oddRefl_eq_on_odd_Icc h0 h1 k hx', oddRefl_eq_on_odd_Icc h0 h1 k hy', dist_neg_neg]
    have h := hlip_unit.dist_le_mul
      (2 * (k : ℝ) + 2 - x) ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
      (2 * (k : ℝ) + 2 - y) ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
    rw [Real.dist_eq, Real.dist_eq] at h ⊢
    have hsub : (2 * (k : ℝ) + 2 - x) - (2 * (k : ℝ) + 2 - y) = -(x - y) := by ring
    rwa [hsub, abs_neg] at h

private theorem exists_bound_oddRefl {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |oddRefl ϕ x| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hϕ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  unfold oddRefl
  set r : ℝ := x - 2 * (⌊x / 2⌋ : ℝ)
  have hr0 : 0 ≤ r := by have := Int.floor_le (x / 2); linarith
  have hr2 : r < 2 := by have := Int.lt_floor_add_one (x / 2); linarith
  dsimp only
  split_ifs with hr1
  · have h := hC r ⟨hr0, hr1⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · rw [abs_neg]
    have h := hC (2 - r) ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)

/-- The odd `2`-periodic extension `oddRefl ψ` is `C²` on `ℝ`. -/
theorem contDiff_oddRefl {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 0)
    (h0'' : deriv (deriv ψ) 0 = 0) (h1'' : deriv (deriv ψ) 1 = 0) :
    ContDiff ℝ 2 (oddRefl ψ) := by
  have hψ2 : ContDiff ℝ 1 (deriv (deriv ψ)) := contDiff_deriv_of_two (contDiff_deriv_of_three hψ)
  obtain ⟨K, hK⟩ := lipschitzWith_oddRefl_of_contDiff_one hψ2 h0'' h1''
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_oddRefl hψ h0 h1 x).differentiableAt,
    fun h ↦ absurd h (by decide), ?_⟩
  rw [deriv_oddRefl hψ h0 h1, show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_deriv_oddRefl hψ h0'' h1'' x).differentiableAt,
    fun h ↦ absurd h (by decide), ?_⟩
  rw [show deriv (fun x ↦ deriv ψ (foldUnit x)) = oddRefl (deriv (deriv ψ)) from
    funext fun x ↦ (hasDerivAt_deriv_oddRefl hψ h0'' h1'' x).deriv, contDiff_zero]
  exact hK.continuous

/-- The odd `2`-periodic `C^{2, 1/2}` extension on `EuclideanSpace ℝ (Fin 1)` packaged in
`CkHolderSpace 2 halfNN`. -/
noncomputable def oddReflC2Holder (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 0)
    (h0'' : deriv (deriv ψ) 0 = 0) (h1'' : deriv (deriv ψ) 1 = 0) :
    CkHolderSpace 2 halfNN (EuclideanSpace ℝ (Fin 1)) ℝ :=
  have hC2 : ContDiff ℝ 2 (oddRefl ψ) := contDiff_oddRefl hψ h0 h1 h0'' h1''
  have hψ' : ContDiff ℝ 2 (deriv ψ) := contDiff_deriv_of_three hψ
  have hψ'' : ContDiff ℝ 1 (deriv (deriv ψ)) := contDiff_deriv_of_two hψ'
  have hbdd : ∀ i ≤ 2, ∃ C, ∀ v : EuclideanSpace ℝ (Fin 1),
      ‖iteratedFDeriv ℝ i (fun w : EuclideanSpace ℝ (Fin 1) ↦ oddRefl ψ (w 0)) v‖ ≤ C := by
    intro i hi
    have hnorm : ∀ v,
        ‖iteratedFDeriv ℝ i (fun w : EuclideanSpace ℝ (Fin 1) ↦ oddRefl ψ (w 0)) v‖ =
          |iteratedDeriv i (oddRefl ψ) (v 0)| := fun v ↦ by
      rw [norm_iteratedFDeriv_comp_realOfE1, Real.norm_eq_abs]
    simp_rw [hnorm]
    interval_cases i
    · obtain ⟨M, _, hM⟩ := exists_bound_oddRefl hψ.continuous
      exact ⟨M, fun v ↦ by simpa [iteratedDeriv_zero] using hM (v 0)⟩
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) 1) hψ'.continuous.continuousOn
      refine ⟨M, fun v ↦ ?_⟩
      rw [iteratedDeriv_one, deriv_oddRefl hψ h0 h1]
      simpa [Real.norm_eq_abs] using hM (foldUnit (v 0)) (foldUnit_mem_Icc _)
    · obtain ⟨M, _, hM⟩ := exists_bound_oddRefl hψ''.continuous
      refine ⟨M, fun v ↦ ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_oddRefl hψ h0 h1 h0'' h1'']
      exact hM (v 0)
  have hholder : MemHolder halfNN
      (iteratedFDeriv ℝ 2 (fun w : EuclideanSpace ℝ (Fin 1) ↦ oddRefl ψ (w 0))) := by
    obtain ⟨K, hK⟩ := lipschitzWith_oddRefl_of_contDiff_one hψ'' h0'' h1''
    obtain ⟨M, hM0, hM⟩ := exists_bound_oddRefl hψ''.continuous
    refine ⟨⟨(K : ℝ) + 2 * M, by positivity⟩, fun v w ↦ ?_⟩
    rw [edist_dist, edist_dist, dist_iteratedFDeriv_comp_realOfE1]
    have hdd : iteratedDeriv 2 (oddRefl ψ) = oddRefl (deriv (deriv ψ)) := by
      ext x
      rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_deriv_oddRefl hψ h0 h1 h0'' h1'']
    rw [hdd, Real.dist_eq, dist_e1]
    have hbound : |oddRefl (deriv (deriv ψ)) (v 0) - oddRefl (deriv (deriv ψ)) (w 0)| ≤
        ((K : ℝ) + 2 * M) * |v 0 - w 0| ^ (1 / 2 : ℝ) := by
      rcases le_total |v 0 - w 0| 1 with hd | hd
      · have hdpow : |v 0 - w 0| ≤ |v 0 - w 0| ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          have hsq : |v 0 - w 0| ^ 2 ≤ |v 0 - w 0| := by nlinarith [abs_nonneg (v 0 - w 0)]
          calc |v 0 - w 0| = √(|v 0 - w 0| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
            _ ≤ √|v 0 - w 0| := Real.sqrt_le_sqrt hsq
        have hlip := hK.dist_le_mul (v 0) (w 0)
        rw [Real.dist_eq, Real.dist_eq] at hlip
        calc |oddRefl (deriv (deriv ψ)) (v 0) - oddRefl (deriv (deriv ψ)) (w 0)|
            ≤ (K : ℝ) * |v 0 - w 0| := hlip
          _ ≤ (K : ℝ) * |v 0 - w 0| ^ (1 / 2 : ℝ) := by gcongr
          _ ≤ ((K : ℝ) + 2 * M) * |v 0 - w 0| ^ (1 / 2 : ℝ) := by
              nlinarith [Real.rpow_nonneg (abs_nonneg (v 0 - w 0)) (1 / 2 : ℝ)]
      · have h1le : (1 : ℝ) ≤ |v 0 - w 0| ^ (1 / 2 : ℝ) := Real.one_le_rpow hd (by norm_num)
        calc |oddRefl (deriv (deriv ψ)) (v 0) - oddRefl (deriv (deriv ψ)) (w 0)|
            ≤ |oddRefl (deriv (deriv ψ)) (v 0)| + |oddRefl (deriv (deriv ψ)) (w 0)| := abs_sub _ _
          _ ≤ 2 * M := by linarith [hM (v 0), hM (w 0)]
          _ ≤ 2 * M * |v 0 - w 0| ^ (1 / 2 : ℝ) := by nlinarith
          _ ≤ ((K : ℝ) + 2 * M) * |v 0 - w 0| ^ (1 / 2 : ℝ) := by
              nlinarith [Real.rpow_nonneg (abs_nonneg (v 0 - w 0)) (1 / 2 : ℝ), K.coe_nonneg]
    have h1 := ENNReal.ofReal_le_ofReal hbound
    let c : ℝ≥0 := ⟨(K : ℝ) + 2 * M, by positivity⟩
    have hC_eq : ENNReal.ofReal ((K : ℝ) + 2 * M) = (c : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal (by positivity)
    rw [ENNReal.ofReal_mul (by positivity), hC_eq,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (v 0 - w 0)) (by norm_num)] at h1
    simpa [c, coe_halfNN] using h1
  CkHolderSpace.ofContDiff (fun w : EuclideanSpace ℝ (Fin 1) ↦ oddRefl ψ (w 0))
    (contDiff_comp_realOfE1 hC2) hbdd hholder

@[simp]
theorem oddReflC2Holder_apply (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 0)
    (h0'' : deriv (deriv ψ) 0 = 0) (h1'' : deriv (deriv ψ) 1 = 0)
    (v : EuclideanSpace ℝ (Fin 1)) :
    oddReflC2Holder ψ hψ h0 h1 h0'' h1'' v = oddRefl ψ (v 0) := by
  change (CkHolderSpace.ofContDiff _ _ _ _) v = _
  rw [CkHolderSpace.coe_ofContDiff]

theorem oddReflC2Holder_neg (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 0)
    (h0'' : deriv (deriv ψ) 0 = 0) (h1'' : deriv (deriv ψ) 1 = 0)
    (v : EuclideanSpace ℝ (Fin 1)) :
    oddReflC2Holder ψ hψ h0 h1 h0'' h1'' (-v) = -(oddReflC2Holder ψ hψ h0 h1 h0'' h1'' v) := by
  simp only [oddReflC2Holder_apply]
  exact oddRefl_neg h0 h1 (v 0)

theorem oddReflC2Holder_two_sub (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 0)
    (h0'' : deriv (deriv ψ) 0 = 0) (h1'' : deriv (deriv ψ) 1 = 0)
    (v : EuclideanSpace ℝ (Fin 1)) :
    oddReflC2Holder ψ hψ h0 h1 h0'' h1'' (e1OfReal (2 - v 0)) =
      -(oddReflC2Holder ψ hψ h0 h1 h0'' h1'' v) := by
  simp only [oddReflC2Holder_apply, e1OfReal_apply]
  exact oddRefl_two_sub h0 h1 (v 0)

/-! ### 1D Dirichlet Parabolic Solver (`dirichletParabolicSol`) -/

/-- Spatial affine reflection `v ↦ c - v` as an isometric equivalence on `E`. -/
private def spatialReflectEquiv {E : Type*} [NormedAddCommGroup E] (c : E) : E ≃ᵢ E where
  toFun v := c - v
  invFun v := c - v
  left_inv v := sub_sub_cancel c v
  right_inv v := sub_sub_cancel c v
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]

/-- Given `u ∈ C_b^{2+α, 1+α/2}` on a slab, build the negatively reflected map
`(v, t) ↦ -u(c - v, t)` in `ParabolicC2HolderSpace`. -/
private noncomputable def negSpatialReflect {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {hab : a < b} (c : E)
    (u : ParabolicC2HolderSpace α E ℝ hab) :
    ParabolicC2HolderSpace α E ℝ hab :=
  let φ : slab (E := E) a b ≃ᵢ slab (E := E) a b :=
    slabSpaceIsometryEquiv (spatialReflectEquiv c)
  let φC : C(slab (E := E) a b, slab (E := E) a b) := ⟨φ, φ.continuous⟩
  let val : slab (E := E) a b →ᵇ ℝ := -((ParabolicC2HolderSpace.valueL u).compContinuous φC)
  let grad : slab (E := E) a b →ᵇ (E →L[ℝ] ℝ) :=
    (ParabolicC2HolderSpace.spatialFDerivL u).compContinuous φC
  let hess : HolderSpace α (slab (E := E) a b) (E →L[ℝ] E →L[ℝ] ℝ) :=
    -(HolderSpace.compIsometryEquivLIE α (E →L[ℝ] E →L[ℝ] ℝ) φ
      (ParabolicC2HolderSpace.spatialSecondFDerivL u))
  let dt : HolderSpace α (slab (E := E) a b) ℝ :=
    -(HolderSpace.compIsometryEquivLIE α ℝ φ (ParabolicC2HolderSpace.timeDerivL u))
  ParabolicC2HolderSpace.mk val grad hess dt
    (fun t x ↦ by
      have href : HasFDerivAt (fun y : E ↦ c - y) (-ContinuousLinearMap.id ℝ E) x := by
        simpa [Pi.sub_def] using (hasFDerivAt_const c x).sub (hasFDerivAt_id x)
      have hneg := ((u.hasSpatialFDerivAt t (c - x)).comp x href).neg
      convert hneg using 1
      · ext y
        simp [val, φC, φ, spatialReflectEquiv, slabSpaceIsometryEquiv_apply, slabSpaceMap_slabMk]
      · ext h
        simp [grad, φC, φ, spatialReflectEquiv, slabSpaceIsometryEquiv_apply, slabSpaceMap_slabMk])
    (fun t x ↦ by
      have href : HasFDerivAt (fun y : E ↦ c - y) (-ContinuousLinearMap.id ℝ E) x := by
        simpa [Pi.sub_def] using (hasFDerivAt_const c x).sub (hasFDerivAt_id x)
      have hcomp := (u.hasSpatialSecondFDerivAt t (c - x)).comp x href
      convert hcomp using 1
      · ext y
        simp [grad, φC, φ, spatialReflectEquiv, slabSpaceIsometryEquiv_apply, slabSpaceMap_slabMk]
      · ext h₁ h₂
        simp [hess, φ, spatialReflectEquiv, slabSpaceIsometryEquiv_apply, slabSpaceMap_slabMk])
    (fun x t ↦ by
      have ht := (u.hasTimeDerivWithinAt (c - x) t).neg
      convert ht using 1
      · ext s
        simp [ParabolicC2HolderSpace.timeExtension_def, val, φC, φ, spatialReflectEquiv,
          slabSpaceIsometryEquiv_apply, slabSpaceMap_slabMk]
      · simp [dt, φ, spatialReflectEquiv, slabSpaceIsometryEquiv_apply, slabSpaceMap_slabMk])

private theorem negSpatialReflect_apply {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {hab : a < b} (c : E)
    (u : ParabolicC2HolderSpace α E ℝ hab) (x : E) (t : Icc a b) :
    negSpatialReflect c u (slabMk x t) = -u (slabMk (c - x) t) := by
  simp [negSpatialReflect, spatialReflectEquiv]

private theorem spatialSecondFDerivL_negSpatialReflect {α : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {hab : a < b} (c : E)
    (u : ParabolicC2HolderSpace α E ℝ hab) (x : E) (t : Icc a b) :
    ParabolicC2HolderSpace.spatialSecondFDerivL (negSpatialReflect c u) (slabMk x t) =
      -ParabolicC2HolderSpace.spatialSecondFDerivL u (slabMk (c - x) t) := by
  simp [negSpatialReflect, spatialReflectEquiv]

private theorem timeDerivL_negSpatialReflect {α : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {hab : a < b} (c : E)
    (u : ParabolicC2HolderSpace α E ℝ hab) (x : E) (t : Icc a b) :
    ParabolicC2HolderSpace.timeDerivL (negSpatialReflect c u) (slabMk x t) =
      -ParabolicC2HolderSpace.timeDerivL u (slabMk (c - x) t) := by
  simp [negSpatialReflect, spatialReflectEquiv]

private theorem uniformElliptic_evenRefl (T : ℝ) (A : ℝ → ℝ → ℝ)
    (hA : IsBoundedLipschitzOnUnit T A) {lam : ℝ}
    (hA_ell : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, lam ≤ A x t) :
    ∀ (p : slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) (ξ : EuclideanSpace ℝ (Fin 1)),
      lam * ‖ξ‖ ^ 2 ≤
        (Matrix.of fun (_ _ : Fin 1) ↦ evenReflHolder T A hA p).toQuadraticForm' ξ := by
  intro p ξ
  rw [toQuadraticForm'_fin1, norm_e1_sq, evenReflHolder_apply]
  exact mul_le_mul_of_nonneg_right
    (hA_ell _ (foldUnit_mem_Icc _) _ (mem_slab.mp p.2)) (sq_nonneg _)

/-- The 1D Dirichlet parabolic solution on `[0, 1] × [0, T]` constructed by solving the whole-space
Cauchy problem with even `2`-periodic coefficients `A, C` and odd `2`-periodic initial datum
`v₀`. -/
noncomputable def dirichletParabolicSol {T : ℝ≥0} (hT : (0 : ℝ) < T)
    (A C : ℝ → ℝ → ℝ) (hA : IsBoundedLipschitzOnUnit T A) (hC : IsBoundedLipschitzOnUnit T C)
    {lam : ℝ} (hlam : 0 < lam)
    (hA_ell : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, lam ≤ A x t)
    (v₀ : ℝ → ℝ) (hv₀ : ContDiff ℝ 3 v₀)
    (hv₀0 : v₀ 0 = 0) (hv₀1 : v₀ 1 = 0)
    (hv₀0'' : deriv (deriv v₀) 0 = 0) (hv₀1'' : deriv (deriv v₀) 1 = 0) :
    ParabolicC2HolderSpace halfNN (EuclideanSpace ℝ (Fin 1)) ℝ hT :=
  (ParabolicC2HolderSpace.euclideanInitialDataCLE halfNN_pos halfNN_lt_one hT
    (fun _ _ ↦ evenReflHolder T A hA) 0 (evenReflHolder T C hC)
    ⟨lam, hlam, uniformElliptic_evenRefl T A hA hA_ell⟩).symm
    (0, oddReflC2Holder v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1'')

private theorem dirichletParabolicSol_eq_negSpatialReflect {T : ℝ≥0} (hT : (0 : ℝ) < T)
    {A C : ℝ → ℝ → ℝ} (hA : IsBoundedLipschitzOnUnit T A) (hC : IsBoundedLipschitzOnUnit T C)
    {lam : ℝ} (hlam : 0 < lam)
    (hA_ell : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, lam ≤ A x t)
    {v₀ : ℝ → ℝ} (hv₀ : ContDiff ℝ 3 v₀)
    (hv₀0 : v₀ 0 = 0) (hv₀1 : v₀ 1 = 0)
    (hv₀0'' : deriv (deriv v₀) 0 = 0) (hv₀1'' : deriv (deriv v₀) 1 = 0)
    (c : EuclideanSpace ℝ (Fin 1))
    (hc_fold : ∀ x : ℝ, foldUnit (c 0 - x) = foldUnit x)
    (hc_odd : ∀ x : ℝ, oddRefl v₀ (c 0 - x) = -oddRefl v₀ x) :
    negSpatialReflect c
        (dirichletParabolicSol hT A C hA hC hlam hA_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1'') =
      dirichletParabolicSol hT A C hA hC hlam hA_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1'' := by
  set sol := dirichletParabolicSol hT A C hA hC hlam hA_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1''
  set a : Fin 1 → Fin 1 → HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ :=
    fun _ _ ↦ evenReflHolder T A hA
  set cc : HolderSpace halfNN (slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ :=
    evenReflHolder T C hC
  have hP0 : ParabolicC2HolderSpace.euclideanParabolicOperatorL halfNN_le_one a 0 cc sol = 0 :=
    ParabolicC2HolderSpace.euclideanParabolicOperatorL_euclideanInitialDataCLE_symm_apply _
  refine ParabolicC2HolderSpace.eq_of_euclideanParabolicOperatorL_eq halfNN_le_one
    (a := a) (b := 0) (c := cc)
    (fun p ξ ↦ (mul_nonneg hlam.le (sq_nonneg _)).trans
      (uniformElliptic_evenRefl T A hA hA_ell p ξ)) ?_ ?_
  · rw [hP0]
    ext p
    obtain ⟨v, t, rfl⟩ : ∃ v t, slabMk v t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hsol_pt := congrArg (fun f ↦ f (slabMk (c - v) t)) hP0
    simp only [ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply, Fin.sum_univ_one,
      Pi.zero_apply, HolderSpace.zero_apply, zero_mul, add_zero] at hsol_pt ⊢
    rw [timeDerivL_negSpatialReflect, spatialSecondFDerivL_negSpatialReflect,
      negSpatialReflect_apply]
    have ha_eq : a 0 0 (slabMk v t) = a 0 0 (slabMk (c - v) t) := by
      simp only [a, evenReflHolder_apply, space_slabMk, time_slabMk]
      change A (foldUnit (v 0)) t = A (foldUnit (c 0 - v 0)) t
      rw [hc_fold]
    have hc_eq : cc (slabMk v t) = cc (slabMk (c - v) t) := by
      simp only [cc, evenReflHolder_apply, space_slabMk, time_slabMk]
      change C (foldUnit (v 0)) t = C (foldUnit (c 0 - v 0)) t
      rw [hc_fold]
    rw [ha_eq, hc_eq]
    simp only [neg_apply]
    linarith
  · intro v
    rw [negSpatialReflect_apply]
    simp only [sol, dirichletParabolicSol,
      ParabolicC2HolderSpace.euclideanInitialDataCLE_symm_apply_slabMk_zero, oddReflC2Holder_apply]
    change -oddRefl v₀ (c 0 - v 0) = oddRefl v₀ (v 0)
    rw [hc_odd, neg_neg]

/-- Homogeneous left Dirichlet boundary condition `u(0, t) = 0`. -/
theorem dirichletParabolicSol_zero_left {T : ℝ≥0} (hT : (0 : ℝ) < T)
    (A C : ℝ → ℝ → ℝ) (hA : IsBoundedLipschitzOnUnit T A) (hC : IsBoundedLipschitzOnUnit T C)
    {lam : ℝ} (hlam : 0 < lam)
    (hA_ell : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, lam ≤ A x t)
    (v₀ : ℝ → ℝ) (hv₀ : ContDiff ℝ 3 v₀)
    (hv₀0 : v₀ 0 = 0) (hv₀1 : v₀ 1 = 0)
    (hv₀0'' : deriv (deriv v₀) 0 = 0) (hv₀1'' : deriv (deriv v₀) 1 = 0)
    (t : Icc (0 : ℝ) T) :
    dirichletParabolicSol hT A C hA hC hlam hA_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1''
      (slabMk (e1OfReal 0) t) = 0 := by
  have hsym := dirichletParabolicSol_eq_negSpatialReflect hT hA hC hlam hA_ell hv₀ hv₀0 hv₀1
    hv₀0'' hv₀1'' 0 (fun x ↦ by simpa using foldUnit_neg x)
    (fun x ↦ by simpa using oddRefl_neg hv₀0 hv₀1 x)
  have hpt := congrArg (fun f ↦ f (slabMk (e1OfReal 0) t)) hsym
  rw [negSpatialReflect_apply, e1OfReal_zero, sub_zero] at hpt
  rw [e1OfReal_zero]
  linarith

/-- Homogeneous right Dirichlet boundary condition `u(1, t) = 0`. -/
theorem dirichletParabolicSol_one_right {T : ℝ≥0} (hT : (0 : ℝ) < T)
    (A C : ℝ → ℝ → ℝ) (hA : IsBoundedLipschitzOnUnit T A) (hC : IsBoundedLipschitzOnUnit T C)
    {lam : ℝ} (hlam : 0 < lam)
    (hA_ell : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, lam ≤ A x t)
    (v₀ : ℝ → ℝ) (hv₀ : ContDiff ℝ 3 v₀)
    (hv₀0 : v₀ 0 = 0) (hv₀1 : v₀ 1 = 0)
    (hv₀0'' : deriv (deriv v₀) 0 = 0) (hv₀1'' : deriv (deriv v₀) 1 = 0)
    (t : Icc (0 : ℝ) T) :
    dirichletParabolicSol hT A C hA hC hlam hA_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1''
      (slabMk (e1OfReal 1) t) = 0 := by
  have hsym := dirichletParabolicSol_eq_negSpatialReflect hT hA hC hlam hA_ell hv₀ hv₀0 hv₀1
    hv₀0'' hv₀1'' (e1OfReal 2) (fun x ↦ by simpa using foldUnit_two_sub x)
    (fun x ↦ by simpa using oddRefl_two_sub hv₀0 hv₀1 x)
  have hpt := congrArg (fun f ↦ f (slabMk (e1OfReal 1) t)) hsym
  rw [negSpatialReflect_apply] at hpt
  have hsub : e1OfReal 2 - e1OfReal 1 = e1OfReal 1 := by
    rw [← e1OfReal_sub]; norm_num
  rw [hsub] at hpt
  linarith

/-- Initial condition `u(x, 0) = v₀(x)` on `[0, 1]`. -/
theorem dirichletParabolicSol_init {T : ℝ≥0} (hT : (0 : ℝ) < T)
    (A C : ℝ → ℝ → ℝ) (hA : IsBoundedLipschitzOnUnit T A) (hC : IsBoundedLipschitzOnUnit T C)
    {lam : ℝ} (hlam : 0 < lam)
    (hA_ell : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, lam ≤ A x t)
    (v₀ : ℝ → ℝ) (hv₀ : ContDiff ℝ 3 v₀)
    (hv₀0 : v₀ 0 = 0) (hv₀1 : v₀ 1 = 0)
    (hv₀0'' : deriv (deriv v₀) 0 = 0) (hv₀1'' : deriv (deriv v₀) 1 = 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    dirichletParabolicSol hT A C hA hC hlam hA_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1''
      (slabMk (e1OfReal x) ⟨0, left_mem_Icc.2 hT.le⟩) = v₀ x := by
  simp only [dirichletParabolicSol,
    ParabolicC2HolderSpace.euclideanInitialDataCLE_symm_apply_slabMk_zero,
    oddReflC2Holder_apply, e1OfReal_apply]
  exact oddRefl_eq_on_Icc v₀ hx

/-- Classical regularity and pointwise PDE satisfaction on `[0, 1] × (0, T)`. -/
theorem dirichletParabolicSol_pde {T : ℝ≥0} (hT : (0 : ℝ) < T)
    (A C : ℝ → ℝ → ℝ) (hA : IsBoundedLipschitzOnUnit T A) (hC : IsBoundedLipschitzOnUnit T C)
    {lam : ℝ} (hlam : 0 < lam)
    (hA_ell : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, lam ≤ A x t)
    (v₀ : ℝ → ℝ) (hv₀ : ContDiff ℝ 3 v₀)
    (hv₀0 : v₀ 0 = 0) (hv₀1 : v₀ 1 = 0)
    (hv₀0'' : deriv (deriv v₀) 0 = 0) (hv₀1'' : deriv (deriv v₀) 1 = 0)
    {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) T) :
    let sol := dirichletParabolicSol hT A C hA hC hlam hA_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1''
    let w : ℝ → ℝ → ℝ := fun ξ s ↦ ParabolicC2HolderSpace.timeExtension hT.le sol (e1OfReal ξ) s
    ContDiffAt ℝ 2 (fun ξ ↦ w ξ t) x ∧
    DifferentiableAt ℝ (fun s ↦ w x s) t ∧
    deriv (fun s ↦ w x s) t - A x t * deriv (fun ξ ↦ deriv (fun ζ ↦ w ζ t) ξ) x -
      C x t * w x t = 0 := by
  set sol := dirichletParabolicSol hT A C hA hC hlam hA_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1''
  set w : ℝ → ℝ → ℝ := fun ξ s ↦ ParabolicC2HolderSpace.timeExtension hT.le sol (e1OfReal ξ) s
  have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
  set t' : Icc (0 : ℝ) T := ⟨t, htIcc⟩
  have hw_slice : (fun ξ ↦ w ξ t) = fun ξ ↦ sol (slabMk (e1OfReal ξ) t') := by
    ext ξ
    exact ParabolicC2HolderSpace.timeExtension_of_mem hT.le sol (e1OfReal ξ) t'
  have hC2 : ContDiffAt ℝ 2 (fun ξ ↦ w ξ t) x := by
    rw [hw_slice]
    exact ((sol.contDiff_spatialSlice t').comp e1LinearIsometryEquiv.symm.contDiff).contDiffAt
  have hdt : HasDerivAt (fun s ↦ w x s)
      (ParabolicC2HolderSpace.timeDerivL sol (slabMk (e1OfReal x) t')) t :=
    (sol.hasTimeDerivWithinAt (e1OfReal x) t').hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨hC2, hdt.differentiableAt, ?_⟩
  have hdxx : deriv (fun ξ ↦ deriv (fun ζ ↦ w ζ t) ξ) x =
      ParabolicC2HolderSpace.spatialSecondFDerivL sol (slabMk (e1OfReal x) t')
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := by
    rw [hw_slice]
    exact deriv_deriv_comp_e1OfReal (sol.hasSpatialFDerivAt t')
      (sol.hasSpatialSecondFDerivAt t' (e1OfReal x))
  have hP0 : ParabolicC2HolderSpace.euclideanParabolicOperatorL halfNN_le_one
      (fun _ _ ↦ evenReflHolder T A hA) 0 (evenReflHolder T C hC) sol
      (slabMk (e1OfReal x) t') = 0 := by
    simp [sol, dirichletParabolicSol]
  simp only [ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply, Fin.sum_univ_one,
    Pi.zero_apply, HolderSpace.zero_apply, zero_mul, add_zero,
    evenReflHolder_eq_on_unit hA hx t', evenReflHolder_eq_on_unit hC hx t'] at hP0
  have hwx : w x t = sol (slabMk (e1OfReal x) t') :=
    ParabolicC2HolderSpace.timeExtension_of_mem hT.le sol (e1OfReal x) t'
  change deriv (fun s ↦ w x s) t - A x t * deriv (fun ξ ↦ deriv (fun ζ ↦ w ζ t) ξ) x -
    C x t * w x t = 0
  rw [hdt.deriv, hdxx, hwx]
  linarith

/-- Joint continuity of the Dirichlet parabolic solution on `[0, 1] × [0, T]`. -/
theorem dirichletParabolicSol_continuousOn {T : ℝ≥0} (hT : (0 : ℝ) < T)
    (A C : ℝ → ℝ → ℝ) (hA : IsBoundedLipschitzOnUnit T A) (hC : IsBoundedLipschitzOnUnit T C)
    {lam : ℝ} (hlam : 0 < lam)
    (hA_ell : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, lam ≤ A x t)
    (v₀ : ℝ → ℝ) (hv₀ : ContDiff ℝ 3 v₀)
    (hv₀0 : v₀ 0 = 0) (hv₀1 : v₀ 1 = 0)
    (hv₀0'' : deriv (deriv v₀) 0 = 0) (hv₀1'' : deriv (deriv v₀) 1 = 0) :
    let sol := dirichletParabolicSol hT A C hA hC hlam hA_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1''
    ContinuousOn
      (fun p : ℝ × ℝ ↦ ParabolicC2HolderSpace.timeExtension hT.le sol (e1OfReal p.1) p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) := by
  set sol := dirichletParabolicSol hT A C hA hC hlam hA_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1''
  have hcont : Continuous
      (fun p : ℝ × ℝ ↦ ParabolicC2HolderSpace.timeExtension hT.le sol (e1OfReal p.1) p.2) := by
    have h1 := ParabolicC2HolderSpace.continuous_timeExtension hT.le
      (ParabolicC2HolderSpace.valueL sol).continuous
    exact h1.comp
      (continuous_snd.prodMk (e1LinearIsometryEquiv.symm.continuous.comp continuous_fst))
  exact hcont.continuousOn

/-- Horizon consistency: restricting the solution on `[0, T₂]` to `[0, T₁]` (`0 < T₁ ≤ T₂`) yields
the solution on `[0, T₁]`. -/
theorem dirichletParabolicSol_restrict_eq {T₁ T₂ : ℝ≥0} (hT₁ : (0 : ℝ) < T₁) (hT₁₂ : T₁ ≤ T₂)
    (A C : ℝ → ℝ → ℝ)
    (hA₂ : IsBoundedLipschitzOnUnit T₂ A) (hC₂ : IsBoundedLipschitzOnUnit T₂ C)
    {lam : ℝ} (hlam : 0 < lam)
    (hA₂_ell : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T₂, lam ≤ A x t)
    (v₀ : ℝ → ℝ) (hv₀ : ContDiff ℝ 3 v₀)
    (hv₀0 : v₀ 0 = 0) (hv₀1 : v₀ 1 = 0)
    (hv₀0'' : deriv (deriv v₀) 0 = 0) (hv₀1'' : deriv (deriv v₀) 1 = 0)
    (x : ℝ) (t : Icc (0 : ℝ) T₁) :
    dirichletParabolicSol hT₁ A C (hA₂.mono (by exact_mod_cast hT₁₂))
      (hC₂.mono (by exact_mod_cast hT₁₂)) hlam
      (fun y hy s hs ↦ hA₂_ell y hy s ⟨hs.1, hs.2.trans (by exact_mod_cast hT₁₂)⟩)
      v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1'' (slabMk (e1OfReal x) t) =
    dirichletParabolicSol (lt_of_lt_of_le hT₁ (by exact_mod_cast hT₁₂)) A C hA₂ hC₂ hlam
      hA₂_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1''
      (slabMk (e1OfReal x) ⟨t.1, t.2.1, t.2.2.trans (by exact_mod_cast hT₁₂)⟩) := by
  have hT₁₂R : (T₁ : ℝ) ≤ (T₂ : ℝ) := by exact_mod_cast hT₁₂
  have hT₂ : (0 : ℝ) < T₂ := lt_of_lt_of_le hT₁ hT₁₂R
  set hA₁ := hA₂.mono hT₁₂R
  set hC₁ := hC₂.mono hT₁₂R
  set hA₁_ell : ∀ y ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) T₁, lam ≤ A y s :=
    fun y hy s hs ↦ hA₂_ell y hy s ⟨hs.1, hs.2.trans hT₁₂R⟩
  set sol₁ := dirichletParabolicSol hT₁ A C hA₁ hC₁ hlam hA₁_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1''
  set sol₂ := dirichletParabolicSol hT₂ A C hA₂ hC₂ hlam hA₂_ell v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1''
  set rest := ParabolicC2HolderSpace.restrictL (le_refl (0 : ℝ)) hT₁₂R hT₁ sol₂
  have heq : sol₁ = rest := by
    have hP₁ : ParabolicC2HolderSpace.euclideanParabolicOperatorL halfNN_le_one
        (fun _ _ ↦ evenReflHolder T₁ A hA₁) 0 (evenReflHolder T₁ C hC₁) sol₁ = 0 :=
      ParabolicC2HolderSpace.euclideanParabolicOperatorL_euclideanInitialDataCLE_symm_apply _
    have hP₂ : ParabolicC2HolderSpace.euclideanParabolicOperatorL halfNN_le_one
        (fun _ _ ↦ evenReflHolder T₂ A hA₂) 0 (evenReflHolder T₂ C hC₂) sol₂ = 0 :=
      ParabolicC2HolderSpace.euclideanParabolicOperatorL_euclideanInitialDataCLE_symm_apply _
    refine ParabolicC2HolderSpace.eq_of_euclideanParabolicOperatorL_eq halfNN_le_one
      (a := fun _ _ ↦ evenReflHolder T₁ A hA₁) (b := 0) (c := evenReflHolder T₁ C hC₁)
      (fun p ξ ↦ (mul_nonneg hlam.le (sq_nonneg _)).trans
        (uniformElliptic_evenRefl T₁ A hA₁ hA₁_ell p ξ)) ?_ ?_
    · rw [hP₁]
      ext p
      have hpt := congrArg (fun f ↦ f (Set.inclusion (slab_subset_slab le_rfl hT₁₂R) p)) hP₂
      simp only [rest, ParabolicC2HolderSpace.euclideanParabolicOperatorL_apply, Fin.sum_univ_one,
        Pi.zero_apply, HolderSpace.zero_apply, zero_mul, add_zero,
        ParabolicC2HolderSpace.timeDerivL_restrictL,
        ParabolicC2HolderSpace.spatialSecondFDerivL_restrictL,
        ParabolicC2HolderSpace.restrictL_apply,
        evenReflHolder_apply] at hpt ⊢
      exact hpt.symm
    · intro v
      simp only [rest, ParabolicC2HolderSpace.restrictL_apply,
        ParabolicSpaceTime.inclusion_slabMk]
      simp only [sol₁, sol₂, dirichletParabolicSol,
        ParabolicC2HolderSpace.euclideanInitialDataCLE_symm_apply_slabMk_zero]
  have hpt := congrArg (fun f ↦ f (slabMk (e1OfReal x) t)) heq
  simpa [rest, ParabolicC2HolderSpace.restrictL_apply,
    ParabolicSpaceTime.inclusion_slabMk] using hpt

/-- Independence of `dirichletParabolicSol` from the choice of ellipticity constant `lam`. -/
theorem dirichletParabolicSol_congr_lam {T : ℝ≥0} (hT : (0 : ℝ) < T)
    (A C : ℝ → ℝ → ℝ) (hA : IsBoundedLipschitzOnUnit T A) (hC : IsBoundedLipschitzOnUnit T C)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hA_ell₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, lam₁ ≤ A x t)
    (hA_ell₂ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, lam₂ ≤ A x t)
    (v₀ : ℝ → ℝ) (hv₀ : ContDiff ℝ 3 v₀)
    (hv₀0 : v₀ 0 = 0) (hv₀1 : v₀ 1 = 0)
    (hv₀0'' : deriv (deriv v₀) 0 = 0) (hv₀1'' : deriv (deriv v₀) 1 = 0) :
    dirichletParabolicSol hT A C hA hC hlam₁ hA_ell₁ v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1'' =
      dirichletParabolicSol hT A C hA hC hlam₂ hA_ell₂ v₀ hv₀ hv₀0 hv₀1 hv₀0'' hv₀1'' := by
  refine ParabolicC2HolderSpace.eq_of_euclideanParabolicOperatorL_eq halfNN_le_one
    (a := fun _ _ ↦ evenReflHolder T A hA) (b := 0) (c := evenReflHolder T C hC)
    (fun p ξ ↦ (mul_nonneg hlam₁.le (sq_nonneg _)).trans
      (uniformElliptic_evenRefl T A hA hA_ell₁ p ξ)) ?_ ?_
  · simp [dirichletParabolicSol]
  · intro v
    simp [dirichletParabolicSol]

end Papers.arxiv_2511_05783
