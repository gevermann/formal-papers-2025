module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Zheng, Tao Liu, Xuyang Wu,
   "Primal-Dual Bundle Methods for Linear Equality-Constrained Problems", arXiv:2511.14069 (v1),
   https://arxiv.org/abs/2511.14069. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.MaxAffineEnvelope
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2511_14069.Defs
public import TauCeti.Analysis.Convex.Intrinsic

/-!
# Candidate Primal and Dual Surrogate Models and Standing Convergence Assumptions

Candidate primal and dual surrogate models (Polyak, cutting-plane, Polyak cutting-plane, and
two-cut models), Remark 1 approximation-accuracy comparisons, and standing problem, model, Slater,
and KKT assumptions for `arXiv:2511.14069v1` (*Primal-Dual Bundle Methods for Linear
Equality-Constrained Problems* by Zhuoqing Zheng, Tao Liu, and Xuyang Wu), verified under standard
Lean axioms.

## Main declarations

* **Candidate primal and dual surrogate models**:
  `linearPrimalCut`, `polyakPrimalModel`, `cuttingPlanePrimalModel`,
  `polyakCuttingPlanePrimalModel`, `twoCutPrimalStep`, `twoCutPrimalModel`, `approxDualCut`,
  `polyakDualModel`, `cuttingPlaneDualModel`, `polyakCuttingPlaneDualModel`, `twoCutDualStep`,
  `twoCutDualModel`, `approxAugDualCut`, `polyakAugDualModel`, `cuttingPlaneAugDualModel`,
  `polyakCuttingPlaneAugDualModel`, `twoCutAugDualStep`, `twoCutAugDualModel`.
* **Standing assumptions and optimality predicates**:
  `ProblemAssumption`, `HasSlaterQualification`, `IsKKTMultiplier`, `PrimalModelAssumption`,
  `DualModelDAAssumption`, `DualModelMMAssumption`, `DualSubgradInRangeAssumption`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.14069v1`):

* Section 2.2.1 (`\label{eq:pol_model}`–`\label{eq:model_qrho}`, Remark 1): primal and dual
  candidate models, Polyak minimizer property, and Remark 1 approximation-error comparisons.
* Section 3.1 (`\label{asm:prob}`–`\label{asm:dual subgradient in range a}`):
  `ProblemAssumption`, `HasSlaterQualification`, `IsKKTMultiplier`, `PrimalModelAssumption`,
  `DualModelDAAssumption`, `DualModelMMAssumption`, `DualSubgradInRangeAssumption`.

## Formalization Notes

See `README.md#formalization-notes` regarding `HasSlaterQualification` for extended-real `h` in
`\label{lemma:vstar_in_R(A)}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_14069

open Set
open scoped RealInnerProductSpace Matrix Pointwise Matrix.Norms.L2Operator

/-! ### 3. Candidate primal and dual models and Remark 1 accuracy bounds -/

section PrimalModels

variable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)

/-- First-order cutting plane `f z + ⟪gradient f z, x - z⟫` of `f` at `z`. -/
def linearPrimalCut (z x : EuclideanSpace ℝ (Fin n)) : ℝ := f z + ⟪gradient f z, x - z⟫

theorem linearPrimalCut_def (z : EuclideanSpace ℝ (Fin n)) :
    linearPrimalCut f z = fun x ↦ f z + ⟪gradient f z, x - z⟫ := by rfl

@[simp, grind =] theorem linearPrimalCut_apply (z x : EuclideanSpace ℝ (Fin n)) :
    linearPrimalCut f z x = f z + ⟪gradient f z, x - z⟫ := by rfl

/-- Polyak primal surrogate model `max (linearPrimalCut f xk x) ℓ_f`. -/
def polyakPrimalModel (ℓ_f : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (linearPrimalCut f xk x) ℓ_f

theorem polyakPrimalModel_def (ℓ_f : ℝ) (xk : EuclideanSpace ℝ (Fin n)) :
    polyakPrimalModel f ℓ_f xk = fun x ↦ max (linearPrimalCut f xk x) ℓ_f := by rfl

@[simp, grind =] theorem polyakPrimalModel_apply (ℓ_f : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    polyakPrimalModel f ℓ_f xk x = max (linearPrimalCut f xk x) ℓ_f := by rfl

variable {f} in
/-- When `gradient f xk ≠ 0`, the Polyak steepest-descent step evaluates `polyakPrimalModel`
to `ℓ_f` and globally minimizes `polyakPrimalModel f ℓ_f xk`. -/
theorem polyakPrimalModel_polyakStep_eq (ℓ_f : ℝ) {xk : EuclideanSpace ℝ (Fin n)}
    (hg : gradient f xk ≠ 0) :
    polyakPrimalModel f ℓ_f xk
        (xk - ((f xk - ℓ_f) / ‖gradient f xk‖ ^ 2) • gradient f xk) = ℓ_f := by
  have hnorm : ‖gradient f xk‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  have hcut : linearPrimalCut f xk
      (xk - ((f xk - ℓ_f) / ‖gradient f xk‖ ^ 2) • gradient f xk) = ℓ_f := by
    rw [linearPrimalCut_apply, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm]; ring
  rw [polyakPrimalModel_apply, hcut, max_self]

variable {f} in
theorem isMinOn_polyakPrimalModel_polyakStep (ℓ_f : ℝ) {xk : EuclideanSpace ℝ (Fin n)}
    (hg : gradient f xk ≠ 0) :
    IsMinOn (polyakPrimalModel f ℓ_f xk) Set.univ
      (xk - ((f xk - ℓ_f) / ‖gradient f xk‖ ^ 2) • gradient f xk) := by
  rw [isMinOn_univ_iff, polyakPrimalModel_polyakStep_eq ℓ_f hg]
  exact fun x ↦ le_max_right _ _

/-- Cutting-plane primal surrogate model taking the maximum of historical cuts over `S`. -/
def cuttingPlanePrimalModel (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ)
    (hne : S.Nonempty) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.maxAffineFun S hne (fun t ↦ f (xSeq t)) (fun t ↦ gradient f (xSeq t)) xSeq x

theorem cuttingPlanePrimalModel_def (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ)
    (hne : S.Nonempty) : cuttingPlanePrimalModel f xSeq S hne =
      TauCeti.maxAffineFun S hne (fun t ↦ f (xSeq t)) (fun t ↦ gradient f (xSeq t)) xSeq := by rfl

theorem cuttingPlanePrimalModel_apply (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ)
    (hne : S.Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    cuttingPlanePrimalModel f xSeq S hne x =
      TauCeti.maxAffineFun S hne (fun t ↦ f (xSeq t)) (fun t ↦ gradient f (xSeq t)) xSeq x := by
  rfl

theorem cuttingPlanePrimalModel_eq_sup' (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ)
    (hne : S.Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    cuttingPlanePrimalModel f xSeq S hne x =
      S.sup' hne (fun t ↦ linearPrimalCut f (xSeq t) x) := by
  rw [cuttingPlanePrimalModel_apply, TauCeti.maxAffineFun_def, TauCeti.finsetSupFun_def]; rfl

/-- Polyak cutting-plane primal surrogate model `max ℓ_f (cuttingPlanePrimalModel ...)`. -/
def polyakCuttingPlanePrimalModel (ℓ_f : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ)
    (hne : S.Nonempty) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max ℓ_f (cuttingPlanePrimalModel f xSeq S hne x)

theorem polyakCuttingPlanePrimalModel_def (ℓ_f : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (S : Finset ℕ) (hne : S.Nonempty) : polyakCuttingPlanePrimalModel f ℓ_f xSeq S hne =
      fun x ↦ max ℓ_f (cuttingPlanePrimalModel f xSeq S hne x) := by rfl

@[simp, grind =] theorem polyakCuttingPlanePrimalModel_apply (ℓ_f : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hne : S.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    polyakCuttingPlanePrimalModel f ℓ_f xSeq S hne x =
      max ℓ_f (cuttingPlanePrimalModel f xSeq S hne x) := by rfl

/-- Single-step operator of the two-cut primal model. -/
def twoCutPrimalStep (prevModel : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gHat x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (prevModel xk + ⟪gHat, x - xk⟫) (linearPrimalCut f xk x)

theorem twoCutPrimalStep_def (prevModel : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gHat : EuclideanSpace ℝ (Fin n)) : twoCutPrimalStep f prevModel xk gHat =
      fun x ↦ max (prevModel xk + ⟪gHat, x - xk⟫) (linearPrimalCut f xk x) := by rfl

@[simp, grind =] theorem twoCutPrimalStep_apply (prevModel : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gHat x : EuclideanSpace ℝ (Fin n)) : twoCutPrimalStep f prevModel xk gHat x =
      max (prevModel xk + ⟪gHat, x - xk⟫) (linearPrimalCut f xk x) := by rfl

/-- Recursive two-cut primal model initialized at `linearPrimalCut f (xSeq 0)`. -/
def twoCutPrimalModel (xSeq gHatSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0 => linearPrimalCut f (xSeq 0)
  | k + 1 =>
    twoCutPrimalStep f (twoCutPrimalModel xSeq gHatSeq k) (xSeq (k + 1)) (gHatSeq (k + 1))

@[simp, grind =] theorem twoCutPrimalModel_zero (xSeq gHatSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    twoCutPrimalModel f xSeq gHatSeq 0 = linearPrimalCut f (xSeq 0) := by rfl

@[simp, grind =] theorem twoCutPrimalModel_succ (xSeq gHatSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (k : ℕ) : twoCutPrimalModel f xSeq gHatSeq (k + 1) =
      twoCutPrimalStep f (twoCutPrimalModel f xSeq gHatSeq k) (xSeq (k + 1)) (gHatSeq (k + 1)) :=
  by rfl

/-- The Polyak primal model approximates `f` at least as accurately as `linearPrimalCut`. -/
theorem sub_polyakPrimalModel_le_sub_linearPrimalCut (ℓ_f : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    f x - polyakPrimalModel f ℓ_f xk x ≤ f x - linearPrimalCut f xk x :=
  sub_le_sub_left (le_max_left _ _) (f x)

/-- The cutting-plane primal model over `S` (`k ∈ S`) approximates `f` at least as accurately as
`linearPrimalCut f (xSeq k)`. -/
theorem sub_cuttingPlanePrimalModel_le_sub_linearPrimalCut
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) {S : Finset ℕ} (hne : S.Nonempty) {k : ℕ} (hk : k ∈ S)
    (x : EuclideanSpace ℝ (Fin n)) :
    f x - cuttingPlanePrimalModel f xSeq S hne x ≤ f x - linearPrimalCut f (xSeq k) x :=
  sub_le_sub_left
    (TauCeti.le_maxAffineFun hne (fun t ↦ f (xSeq t)) (fun t ↦ gradient f (xSeq t)) xSeq hk x)
    (f x)

/-- The Polyak cutting-plane model improves on the Polyak model whenever `k ∈ S`. -/
theorem sub_polyakCuttingPlanePrimalModel_le_sub_polyakPrimalModel (ℓ_f : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) {S : Finset ℕ} (hne : S.Nonempty) {k : ℕ} (hk : k ∈ S)
    (x : EuclideanSpace ℝ (Fin n)) :
    f x - polyakCuttingPlanePrimalModel f ℓ_f xSeq S hne x ≤
      f x - polyakPrimalModel f ℓ_f (xSeq k) x := by
  refine sub_le_sub_left ?_ (f x)
  rw [polyakPrimalModel_apply, polyakCuttingPlanePrimalModel_apply, max_comm]
  exact max_le_max_left ℓ_f
    (TauCeti.le_maxAffineFun hne (fun t ↦ f (xSeq t)) (fun t ↦ gradient f (xSeq t)) xSeq hk x)

/-- The Polyak cutting-plane model improves on the cutting-plane model. -/
theorem sub_polyakCuttingPlanePrimalModel_le_sub_cuttingPlanePrimalModel (ℓ_f : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hne : S.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    f x - polyakCuttingPlanePrimalModel f ℓ_f xSeq S hne x ≤
      f x - cuttingPlanePrimalModel f xSeq S hne x :=
  sub_le_sub_left (le_max_right _ _) (f x)

/-- The two-cut primal model approximates `f` at least as accurately as
`linearPrimalCut f (xSeq k)`. -/
theorem sub_twoCutPrimalModel_le_sub_linearPrimalCut
    (xSeq gHatSeq : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    f x - twoCutPrimalModel f xSeq gHatSeq k x ≤ f x - linearPrimalCut f (xSeq k) x := by
  refine sub_le_sub_left ?_ (f x); cases k <;> simp

end PrimalModels

section DualModels

variable {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin n) → EReal)
  (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))

/-- Approximate dual cutting plane `C_q(v) = L(xNext, v)` from primal iterate `xNext`. -/
def approxDualCut (xNext : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  realLagrangian f h A b xNext v

theorem approxDualCut_def (xNext : EuclideanSpace ℝ (Fin n)) :
    approxDualCut f h A b xNext = realLagrangian f h A b xNext := by rfl

theorem approxDualCut_apply (xNext : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    approxDualCut f h A b xNext v = realLagrangian f h A b xNext v := by rfl

/-- First-order Taylor identity `L(xNext, vk) + ⟪A xNext - b, v - vk⟫ = C_q(v)` in `v`. -/
theorem approxDualCut_eq_taylor (xNext : EuclideanSpace ℝ (Fin n))
    (vk v : EuclideanSpace ℝ (Fin m)) :
    realLagrangian f h A b xNext vk + ⟪A.toEuclideanLin xNext - b, v - vk⟫ =
      approxDualCut f h A b xNext v := by
  rw [approxDualCut_apply, realLagrangian_apply, realLagrangian_apply,
    inner_sub_right (A.toEuclideanLin xNext - b) v vk,
    real_inner_comm (A.toEuclideanLin xNext - b) v,
    real_inner_comm (A.toEuclideanLin xNext - b) vk]; ring

variable {f h A b} in
theorem isBDADualStep_approxDualCut_iff {c_d : ℝ} (hcd : 0 < c_d)
    (xNext : EuclideanSpace ℝ (Fin n)) (vk vNext : EuclideanSpace ℝ (Fin m)) :
    IsBDADualStep (approxDualCut f h A b xNext) c_d vk vNext ↔
      vNext = vk + c_d⁻¹ • (A.toEuclideanLin xNext - b) := by
  have heq : approxDualCut f h A b xNext =
      fun v ↦ realLagrangian f h A b xNext vk + ⟪A.toEuclideanLin xNext - b, v - vk⟫ :=
    funext fun v ↦ (approxDualCut_eq_taylor f h A b xNext vk v).symm
  rw [heq, isBDADualStep_affine_iff hcd]

/-- Polyak dual surrogate model `min (approxDualCut f h A b xNext v) u_q`. -/
def polyakDualModel (u_q : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : ℝ := min (approxDualCut f h A b xNext v) u_q

theorem polyakDualModel_def (u_q : ℝ) (xNext : EuclideanSpace ℝ (Fin n)) :
    polyakDualModel f h A b u_q xNext = fun v ↦ min (approxDualCut f h A b xNext v) u_q := by rfl

@[simp, grind =] theorem polyakDualModel_apply (u_q : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    polyakDualModel f h A b u_q xNext v = min (approxDualCut f h A b xNext v) u_q := by rfl

/-- Cutting-plane dual surrogate model defined as the negated `TauCeti.maxAffineFun` envelope of
historical negated dual cutting planes over `S`. -/
def cuttingPlaneDualModel (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ)
    (hne : S.Nonempty) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -TauCeti.maxAffineFun S hne (fun t ↦ -approxDualCut f h A b (xSeq (t + 1)) 0)
    (fun t ↦ -(A.toEuclideanLin (xSeq (t + 1)) - b)) (fun _ ↦ 0) v

theorem cuttingPlaneDualModel_def (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ)
    (hne : S.Nonempty) : cuttingPlaneDualModel f h A b xSeq S hne = fun v ↦
      -TauCeti.maxAffineFun S hne (fun t ↦ -approxDualCut f h A b (xSeq (t + 1)) 0)
        (fun t ↦ -(A.toEuclideanLin (xSeq (t + 1)) - b)) (fun _ ↦ 0) v := by rfl

theorem neg_cuttingPlaneDualModel_eq_maxAffineFun (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (S : Finset ℕ) (hne : S.Nonempty) :
    (fun v ↦ -cuttingPlaneDualModel f h A b xSeq S hne v) =
      TauCeti.maxAffineFun S hne (fun t ↦ -approxDualCut f h A b (xSeq (t + 1)) 0)
        (fun t ↦ -(A.toEuclideanLin (xSeq (t + 1)) - b)) (fun _ ↦ 0) := by
  ext v; simp [cuttingPlaneDualModel_def]

@[simp, grind =] theorem cuttingPlaneDualModel_eq_inf' (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (S : Finset ℕ) (hne : S.Nonempty) (v : EuclideanSpace ℝ (Fin m)) :
    cuttingPlaneDualModel f h A b xSeq S hne v =
      S.inf' hne (fun t ↦ approxDualCut f h A b (xSeq (t + 1)) v) := by
  have hterm : ∀ t : ℕ, -approxDualCut f h A b (xSeq (t + 1)) 0 +
      ⟪-(A.toEuclideanLin (xSeq (t + 1)) - b), v - 0⟫ =
        -approxDualCut f h A b (xSeq (t + 1)) v := fun t ↦ by
    simp only [approxDualCut_apply, realLagrangian_apply, inner_zero_left, add_zero, sub_zero,
      inner_neg_left, real_inner_comm]; ring
  refine le_antisymm (Finset.le_inf' hne _ fun t ht ↦ neg_le.mp ?_) ?_
  · rw [← hterm t]
    exact TauCeti.le_maxAffineFun hne (fun k ↦ -approxDualCut f h A b (xSeq (k + 1)) 0)
      (fun k ↦ -(A.toEuclideanLin (xSeq (k + 1)) - b)) (fun _ ↦ 0) ht v
  · rw [cuttingPlaneDualModel_def, le_neg, TauCeti.maxAffineFun_le_iff]
    exact fun t ht ↦ by rw [hterm t, neg_le_neg_iff]; exact Finset.inf'_le _ ht

/-- Polyak cutting-plane dual surrogate model `min u_q (cuttingPlaneDualModel ...)`. -/
def polyakCuttingPlaneDualModel (u_q : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ)
    (hne : S.Nonempty) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  min u_q (cuttingPlaneDualModel f h A b xSeq S hne v)

theorem polyakCuttingPlaneDualModel_def (u_q : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (S : Finset ℕ) (hne : S.Nonempty) : polyakCuttingPlaneDualModel f h A b u_q xSeq S hne =
      fun v ↦ min u_q (cuttingPlaneDualModel f h A b xSeq S hne v) := by rfl

@[simp, grind =] theorem polyakCuttingPlaneDualModel_apply (u_q : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hne : S.Nonempty)
    (v : EuclideanSpace ℝ (Fin m)) : polyakCuttingPlaneDualModel f h A b u_q xSeq S hne v =
      min u_q (cuttingPlaneDualModel f h A b xSeq S hne v) := by rfl

/-- Single-step operator of the two-cut dual model. -/
def twoCutDualStep (prevModel : EuclideanSpace ℝ (Fin m) → ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (vk gqHat v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  min (prevModel vk + ⟪gqHat, v - vk⟫) (approxDualCut f h A b xNext v)

theorem twoCutDualStep_def (prevModel : EuclideanSpace ℝ (Fin m) → ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (vk gqHat : EuclideanSpace ℝ (Fin m)) :
    twoCutDualStep f h A b prevModel xNext vk gqHat =
      fun v ↦ min (prevModel vk + ⟪gqHat, v - vk⟫) (approxDualCut f h A b xNext v) := by rfl

@[simp, grind =] theorem twoCutDualStep_apply (prevModel : EuclideanSpace ℝ (Fin m) → ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (vk gqHat v : EuclideanSpace ℝ (Fin m)) :
    twoCutDualStep f h A b prevModel xNext vk gqHat v =
      min (prevModel vk + ⟪gqHat, v - vk⟫) (approxDualCut f h A b xNext v) := by rfl

/-- Recursive two-cut dual model initialized at `approxDualCut f h A b (xSeq 1)`. -/
def twoCutDualModel (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (vSeq gqHatSeq : ℕ → EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m) → ℝ
  | 0 => approxDualCut f h A b (xSeq 1)
  | k + 1 =>
    twoCutDualStep f h A b (twoCutDualModel xSeq vSeq gqHatSeq k)
      (xSeq (k + 2)) (vSeq (k + 1)) (gqHatSeq (k + 1))

@[simp, grind =] theorem twoCutDualModel_zero (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (vSeq gqHatSeq : ℕ → EuclideanSpace ℝ (Fin m)) :
    twoCutDualModel f h A b xSeq vSeq gqHatSeq 0 = approxDualCut f h A b (xSeq 1) := by rfl

@[simp, grind =] theorem twoCutDualModel_succ (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (vSeq gqHatSeq : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    twoCutDualModel f h A b xSeq vSeq gqHatSeq (k + 1) =
      twoCutDualStep f h A b (twoCutDualModel f h A b xSeq vSeq gqHatSeq k)
        (xSeq (k + 2)) (vSeq (k + 1)) (gqHatSeq (k + 1)) := by rfl

/-- Approximate augmented-dual cutting plane `C_{q, ρ}(v) = L_ρ(xNext, v)`. -/
def approxAugDualCut (ρ : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : ℝ := realAugLagrangian f h A b ρ xNext v

theorem approxAugDualCut_def (ρ : ℝ) (xNext : EuclideanSpace ℝ (Fin n)) :
    approxAugDualCut f h A b ρ xNext = realAugLagrangian f h A b ρ xNext := by rfl

theorem approxAugDualCut_apply (ρ : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    approxAugDualCut f h A b ρ xNext v = realAugLagrangian f h A b ρ xNext v := by rfl

/-- First-order Taylor identity `L_ρ(xNext, vk) + ⟪A xNext - b, v - vk⟫ = C_{q, ρ}(v)` in `v`. -/
theorem approxAugDualCut_eq_taylor (ρ : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (vk v : EuclideanSpace ℝ (Fin m)) :
    realAugLagrangian f h A b ρ xNext vk + ⟪A.toEuclideanLin xNext - b, v - vk⟫ =
      approxAugDualCut f h A b ρ xNext v := by
  rw [approxAugDualCut_apply, realAugLagrangian_apply, realAugLagrangian_apply,
    inner_sub_right (A.toEuclideanLin xNext - b) v vk,
    real_inner_comm (A.toEuclideanLin xNext - b) v,
    real_inner_comm (A.toEuclideanLin xNext - b) vk]; ring

variable {f h A b} in
theorem isBDADualStep_approxAugDualCut_iff {c_d : ℝ} (hcd : 0 < c_d) (ρ : ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (vk vNext : EuclideanSpace ℝ (Fin m)) :
    IsBDADualStep (approxAugDualCut f h A b ρ xNext) c_d vk vNext ↔
      vNext = vk + c_d⁻¹ • (A.toEuclideanLin xNext - b) := by
  have heq : approxAugDualCut f h A b ρ xNext =
      fun v ↦ realAugLagrangian f h A b ρ xNext vk + ⟪A.toEuclideanLin xNext - b, v - vk⟫ :=
    funext fun v ↦ (approxAugDualCut_eq_taylor f h A b ρ xNext vk v).symm
  rw [heq, isBDADualStep_affine_iff hcd]

/-- Polyak augmented-dual surrogate model `min (approxAugDualCut f h A b ρ xNext v) u_q`. -/
def polyakAugDualModel (ρ u_q : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) : ℝ := min (approxAugDualCut f h A b ρ xNext v) u_q

theorem polyakAugDualModel_def (ρ u_q : ℝ) (xNext : EuclideanSpace ℝ (Fin n)) :
    polyakAugDualModel f h A b ρ u_q xNext =
      fun v ↦ min (approxAugDualCut f h A b ρ xNext v) u_q := by rfl

@[simp, grind =] theorem polyakAugDualModel_apply (ρ u_q : ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    polyakAugDualModel f h A b ρ u_q xNext v = min (approxAugDualCut f h A b ρ xNext v) u_q := by
  rfl

/-- Cutting-plane augmented-dual surrogate model defined as the negated `TauCeti.maxAffineFun`
envelope of historical negated augmented-dual cutting planes over `S`. -/
def cuttingPlaneAugDualModel (ρ : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ)
    (hne : S.Nonempty) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -TauCeti.maxAffineFun S hne (fun t ↦ -approxAugDualCut f h A b ρ (xSeq (t + 1)) 0)
    (fun t ↦ -(A.toEuclideanLin (xSeq (t + 1)) - b)) (fun _ ↦ 0) v

theorem cuttingPlaneAugDualModel_def (ρ : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (S : Finset ℕ) (hne : S.Nonempty) : cuttingPlaneAugDualModel f h A b ρ xSeq S hne = fun v ↦
      -TauCeti.maxAffineFun S hne (fun t ↦ -approxAugDualCut f h A b ρ (xSeq (t + 1)) 0)
        (fun t ↦ -(A.toEuclideanLin (xSeq (t + 1)) - b)) (fun _ ↦ 0) v := by rfl

theorem neg_cuttingPlaneAugDualModel_eq_maxAffineFun (ρ : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hne : S.Nonempty) :
    (fun v ↦ -cuttingPlaneAugDualModel f h A b ρ xSeq S hne v) =
      TauCeti.maxAffineFun S hne (fun t ↦ -approxAugDualCut f h A b ρ (xSeq (t + 1)) 0)
        (fun t ↦ -(A.toEuclideanLin (xSeq (t + 1)) - b)) (fun _ ↦ 0) := by
  ext v; simp [cuttingPlaneAugDualModel_def]

@[simp, grind =] theorem cuttingPlaneAugDualModel_eq_inf' (ρ : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hne : S.Nonempty)
    (v : EuclideanSpace ℝ (Fin m)) : cuttingPlaneAugDualModel f h A b ρ xSeq S hne v =
      S.inf' hne (fun t ↦ approxAugDualCut f h A b ρ (xSeq (t + 1)) v) := by
  have hterm : ∀ t : ℕ, -approxAugDualCut f h A b ρ (xSeq (t + 1)) 0 +
      ⟪-(A.toEuclideanLin (xSeq (t + 1)) - b), v - 0⟫ =
        -approxAugDualCut f h A b ρ (xSeq (t + 1)) v := fun t ↦ by
    simp only [approxAugDualCut_apply, realAugLagrangian_apply, inner_zero_left, add_zero, sub_zero,
      inner_neg_left, real_inner_comm]; ring
  refine le_antisymm (Finset.le_inf' hne _ fun t ht ↦ neg_le.mp ?_) ?_
  · rw [← hterm t]
    exact TauCeti.le_maxAffineFun hne (fun k ↦ -approxAugDualCut f h A b ρ (xSeq (k + 1)) 0)
      (fun k ↦ -(A.toEuclideanLin (xSeq (k + 1)) - b)) (fun _ ↦ 0) ht v
  · rw [cuttingPlaneAugDualModel_def, le_neg, TauCeti.maxAffineFun_le_iff]
    exact fun t ht ↦ by rw [hterm t, neg_le_neg_iff]; exact Finset.inf'_le _ ht

/-- Polyak cutting-plane augmented-dual surrogate model `min u_q (cuttingPlaneAugDualModel ...)`. -/
def polyakCuttingPlaneAugDualModel (ρ u_q : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (S : Finset ℕ) (hne : S.Nonempty) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  min u_q (cuttingPlaneAugDualModel f h A b ρ xSeq S hne v)

theorem polyakCuttingPlaneAugDualModel_def (ρ u_q : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (S : Finset ℕ) (hne : S.Nonempty) :
    polyakCuttingPlaneAugDualModel f h A b ρ u_q xSeq S hne =
      fun v ↦ min u_q (cuttingPlaneAugDualModel f h A b ρ xSeq S hne v) := by rfl

@[simp, grind =] theorem polyakCuttingPlaneAugDualModel_apply (ρ u_q : ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (S : Finset ℕ) (hne : S.Nonempty)
    (v : EuclideanSpace ℝ (Fin m)) :
    polyakCuttingPlaneAugDualModel f h A b ρ u_q xSeq S hne v =
      min u_q (cuttingPlaneAugDualModel f h A b ρ xSeq S hne v) := by rfl

/-- Single-step operator of the two-cut augmented-dual model. -/
def twoCutAugDualStep (ρ : ℝ) (prevModel : EuclideanSpace ℝ (Fin m) → ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (vk gqHat v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  min (prevModel vk + ⟪gqHat, v - vk⟫) (approxAugDualCut f h A b ρ xNext v)

theorem twoCutAugDualStep_def (ρ : ℝ) (prevModel : EuclideanSpace ℝ (Fin m) → ℝ)
    (xNext : EuclideanSpace ℝ (Fin n)) (vk gqHat : EuclideanSpace ℝ (Fin m)) :
    twoCutAugDualStep f h A b ρ prevModel xNext vk gqHat =
      fun v ↦ min (prevModel vk + ⟪gqHat, v - vk⟫) (approxAugDualCut f h A b ρ xNext v) := by rfl

@[simp, grind =] theorem twoCutAugDualStep_apply (ρ : ℝ)
    (prevModel : EuclideanSpace ℝ (Fin m) → ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (vk gqHat v : EuclideanSpace ℝ (Fin m)) :
    twoCutAugDualStep f h A b ρ prevModel xNext vk gqHat v =
      min (prevModel vk + ⟪gqHat, v - vk⟫) (approxAugDualCut f h A b ρ xNext v) := by rfl

/-- Recursive two-cut augmented-dual model initialized at `approxAugDualCut f h A b ρ (xSeq 1)`. -/
def twoCutAugDualModel (ρ : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (vSeq gqHatSeq : ℕ → EuclideanSpace ℝ (Fin m)) : ℕ → EuclideanSpace ℝ (Fin m) → ℝ
  | 0 => approxAugDualCut f h A b ρ (xSeq 1)
  | k + 1 =>
    twoCutAugDualStep f h A b ρ (twoCutAugDualModel ρ xSeq vSeq gqHatSeq k)
      (xSeq (k + 2)) (vSeq (k + 1)) (gqHatSeq (k + 1))

@[simp, grind =] theorem twoCutAugDualModel_zero (ρ : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (vSeq gqHatSeq : ℕ → EuclideanSpace ℝ (Fin m)) :
    twoCutAugDualModel f h A b ρ xSeq vSeq gqHatSeq 0 =
      approxAugDualCut f h A b ρ (xSeq 1) := by rfl

@[simp, grind =] theorem twoCutAugDualModel_succ (ρ : ℝ) (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (vSeq gqHatSeq : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    twoCutAugDualModel f h A b ρ xSeq vSeq gqHatSeq (k + 1) =
      twoCutAugDualStep f h A b ρ (twoCutAugDualModel f h A b ρ xSeq vSeq gqHatSeq k)
        (xSeq (k + 2)) (vSeq (k + 1)) (gqHatSeq (k + 1)) := by rfl

end DualModels

/-! ### 4. Standing assumptions, Slater qualification, and KKT multipliers -/

section Assumptions

variable {m n : ℕ}

/-- Standing problem assumption: convex `β`-smooth `f`, proper closed convex `h`, and primal
optimum `xStar`. -/
def ProblemAssumption (f : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  ConvexOn ℝ Set.univ f ∧ IsBetaSmooth β f ∧ TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
    IsPrimalOpt f h A b xStar

theorem problemAssumption_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)) :
    ProblemAssumption f β h A b xStar ↔
      ConvexOn ℝ Set.univ f ∧ IsBetaSmooth β f ∧ TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
        IsPrimalOpt f h A b xStar := by rfl

@[simp, grind =] theorem problemAssumption_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {β : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)} :
    ProblemAssumption f β h A b xStar ↔
      ConvexOn ℝ Set.univ f ∧ IsBetaSmooth β f ∧ TauCeti.IsProper h ∧ LowerSemicontinuous h ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
        IsPrimalOpt f h A b xStar := by rfl

variable (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin n) → EReal)
  (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))

/-- Relative-interior Slater constraint qualification `∃ x₀ ∈ ri(dom h), A x₀ = b`. -/
def HasSlaterQualification : Prop :=
  ∃ x₀ ∈ intrinsicInterior ℝ {x | h x ≠ ⊤}, A.toEuclideanLin x₀ = b

theorem hasSlaterQualification_def : HasSlaterQualification h A b ↔
    ∃ x₀ ∈ intrinsicInterior ℝ {x | h x ≠ ⊤}, A.toEuclideanLin x₀ = b := by rfl

variable {h A b} in
@[simp, grind =] theorem hasSlaterQualification_iff : HasSlaterQualification h A b ↔
    ∃ x₀ ∈ intrinsicInterior ℝ {x | h x ≠ ⊤}, A.toEuclideanLin x₀ = b := by rfl

variable {h A b} in
/-- Whenever `h` is finite everywhere (`∀ x, h x ≠ ⊤`, in particular `h = 0`) and `xStar` is
feasible, `HasSlaterQualification h A b` holds automatically. -/
theorem hasSlaterQualification_of_forall_ne_top {xStar : EuclideanSpace ℝ (Fin n)}
    (hdom : ∀ x, h x ≠ ⊤) (hfeas : A.toEuclideanLin xStar = b) :
    HasSlaterQualification h A b := by
  have huniv : {x : EuclideanSpace ℝ (Fin n) | h x ≠ ⊤} = Set.univ := Set.eq_univ_of_forall hdom
  rw [hasSlaterQualification_iff, huniv, TauCeti.intrinsicInterior_univ]
  exact ⟨xStar, mem_univ xStar, hfeas⟩

/-- KKT stationarity multiplier condition `-Aᵀ vStar ∈ ∂F(xStar)`, equivalent to
`0 ∈ ∂F(xStar) + {Aᵀ vStar}`. -/
def IsKKTMultiplier (xStar : EuclideanSpace ℝ (Fin n)) (vStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  -Aᵀ.toEuclideanLin vStar ∈
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (TauCeti.erealCompositeObj f h) xStar

theorem isKKTMultiplier_def (xStar : EuclideanSpace ℝ (Fin n))
    (vStar : EuclideanSpace ℝ (Fin m)) : IsKKTMultiplier f h A xStar vStar ↔
      -Aᵀ.toEuclideanLin vStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.erealCompositeObj f h) xStar := by rfl

variable {f h A} in
theorem isKKTMultiplier_iff {xStar : EuclideanSpace ℝ (Fin n)}
    {vStar : EuclideanSpace ℝ (Fin m)} : IsKKTMultiplier f h A xStar vStar ↔
      -Aᵀ.toEuclideanLin vStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.erealCompositeObj f h) xStar := by rfl

variable {f h A} in
@[simp, grind =] theorem isKKTMultiplier_iff_zero_mem {xStar : EuclideanSpace ℝ (Fin n)}
    {vStar : EuclideanSpace ℝ (Fin m)} : IsKKTMultiplier f h A xStar vStar ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.erealCompositeObj f h) xStar + {Aᵀ.toEuclideanLin vStar} := by
  rw [isKKTMultiplier_iff, Set.mem_add]
  refine ⟨fun hmem ↦ ⟨-Aᵀ.toEuclideanLin vStar, hmem, Aᵀ.toEuclideanLin vStar, rfl,
    neg_add_cancel _⟩, ?_⟩
  rintro ⟨g, hg, u, rfl, hsum⟩
  rwa [eq_neg_of_add_eq_zero_left hsum] at hg

variable {f h A b} in
/-- Every KKT multiplier `vStar` at `xStar` makes `xStar` a global minimizer of `L(·, vStar)`. -/
theorem IsKKTMultiplier.isDAPrimalStep {xStar : EuclideanSpace ℝ (Fin n)}
    {vStar : EuclideanSpace ℝ (Fin m)} (hkkt : IsKKTMultiplier f h A xStar vStar) :
    IsDAPrimalStep f h A b vStar xStar := by
  rw [isDAPrimalStep_iff, isMinOn_univ_iff]
  have hmem := isKKTMultiplier_iff.mp hkkt
  obtain ⟨hbot, htop, hsub⟩ := (TauCeti.mem_subdifferential_iff _).mp hmem
  have hxbot : h xStar ≠ ⊥ := mt TauCeti.erealCompositeObj_eq_bot_iff.mpr hbot
  have hxtop : h xStar ≠ ⊤ := mt TauCeti.erealCompositeObj_eq_top_iff.mpr htop
  have hadj : ∀ z : EuclideanSpace ℝ (Fin n),
      ⟪z, Aᵀ.toEuclideanLin vStar⟫ = ⟪A.toEuclideanLin z, vStar⟫ := fun z ↦ by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  intro x
  rcases eq_or_ne (h x) ⊤ with hx_top | hx_top
  · rw [lagrangian_apply f h A b x vStar, TauCeti.erealCompositeObj_eq_top_iff.mpr hx_top,
      EReal.top_add_coe]
    exact le_top
  · have hx_bot : h x ≠ ⊥ := mt TauCeti.erealCompositeObj_eq_bot_iff.mpr
      (TauCeti.apply_ne_bot_of_mem_subdifferential _ hmem x)
    have hle := hsub x
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj hxbot hxtop,
      TauCeti.erealCompositeObj_eq_coe_compositeObj hx_bot hx_top, ← EReal.coe_add,
      EReal.coe_le_coe_iff, innerₗ_apply_apply, inner_neg_right, hadj, map_sub,
      inner_sub_left] at hle
    rw [lagrangian_eq_coe_realLagrangian hxbot hxtop,
      lagrangian_eq_coe_realLagrangian hx_bot hx_top, EReal.coe_le_coe_iff,
      realLagrangian_apply, realLagrangian_apply, inner_sub_right, inner_sub_right,
      real_inner_comm (A.toEuclideanLin xStar) vStar,
      real_inner_comm (A.toEuclideanLin x) vStar]
    linarith

variable {f h A b} in
/-- Strong duality identity `dualFunc f h A b vStar = F(xStar)` at any feasible KKT pair. -/
theorem IsKKTMultiplier.dualFunc_eq {xStar : EuclideanSpace ℝ (Fin n)}
    {vStar : EuclideanSpace ℝ (Fin m)} (hkkt : IsKKTMultiplier f h A xStar vStar)
    (hfeas : A.toEuclideanLin xStar = b) :
    dualFunc f h A b vStar = TauCeti.erealCompositeObj f h xStar := by
  simpa [lagrangian_apply, hfeas] using (hkkt.isDAPrimalStep (b := b)).dualFunc_eq

/-- Standing primal model assumption: `fHat` is a convex minorant of `f` majorizing
`linearPrimalCut f xk`. -/
def PrimalModelAssumption (xk : EuclideanSpace ℝ (Fin n))
    (fHat : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ fHat ∧ (∀ x, linearPrimalCut f xk x ≤ fHat x) ∧ (∀ x, fHat x ≤ f x)

theorem primalModelAssumption_def (xk : EuclideanSpace ℝ (Fin n))
    (fHat : EuclideanSpace ℝ (Fin n) → ℝ) : PrimalModelAssumption f xk fHat ↔
      ConvexOn ℝ Set.univ fHat ∧ (∀ x, linearPrimalCut f xk x ≤ fHat x) ∧
        (∀ x, fHat x ≤ f x) := by rfl

variable {f} in
@[simp, grind =] theorem primalModelAssumption_iff {xk : EuclideanSpace ℝ (Fin n)}
    {fHat : EuclideanSpace ℝ (Fin n) → ℝ} : PrimalModelAssumption f xk fHat ↔
      ConvexOn ℝ Set.univ fHat ∧ (∀ x, linearPrimalCut f xk x ≤ fHat x) ∧
        (∀ x, fHat x ≤ f x) := by rfl

variable {f} in
theorem PrimalModelAssumption.eval_eq {xk : EuclideanSpace ℝ (Fin n)}
    {fHat : EuclideanSpace ℝ (Fin n) → ℝ} (hm : PrimalModelAssumption f xk fHat) :
    fHat xk = f xk :=
  le_antisymm (hm.2.2 xk) (by simpa using hm.2.1 xk)

/-- Standing dual model assumption for BDA: `qHat` is concave and sandwiched between `dualFunc`
and `lagrangian f h A b xNext`. -/
def DualModelDAAssumption (xNext : EuclideanSpace ℝ (Fin n))
    (qHat : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ConcaveOn ℝ Set.univ qHat ∧ (∀ v, (qHat v : EReal) ≤ lagrangian f h A b xNext v) ∧
    (∀ v, dualFunc f h A b v ≤ (qHat v : EReal))

theorem dualModelDAAssumption_def (xNext : EuclideanSpace ℝ (Fin n))
    (qHat : EuclideanSpace ℝ (Fin m) → ℝ) : DualModelDAAssumption f h A b xNext qHat ↔
      ConcaveOn ℝ Set.univ qHat ∧ (∀ v, (qHat v : EReal) ≤ lagrangian f h A b xNext v) ∧
        (∀ v, dualFunc f h A b v ≤ (qHat v : EReal)) := by rfl

variable {f h A b} in
@[simp, grind =] theorem dualModelDAAssumption_iff {xNext : EuclideanSpace ℝ (Fin n)}
    {qHat : EuclideanSpace ℝ (Fin m) → ℝ} : DualModelDAAssumption f h A b xNext qHat ↔
      ConcaveOn ℝ Set.univ qHat ∧ (∀ v, (qHat v : EReal) ≤ lagrangian f h A b xNext v) ∧
        (∀ v, dualFunc f h A b v ≤ (qHat v : EReal)) := by rfl

/-- Standing dual model assumption for BMM: `qRhoHat` is concave and sandwiched between
`augDualFunc` and `augLagrangian f h A b ρ xNext`. -/
def DualModelMMAssumption (ρ : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (qRhoHat : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ConcaveOn ℝ Set.univ qRhoHat ∧
    (∀ v, (qRhoHat v : EReal) ≤ augLagrangian f h A b ρ xNext v) ∧
    (∀ v, augDualFunc f h A b ρ v ≤ (qRhoHat v : EReal))

theorem dualModelMMAssumption_def (ρ : ℝ) (xNext : EuclideanSpace ℝ (Fin n))
    (qRhoHat : EuclideanSpace ℝ (Fin m) → ℝ) : DualModelMMAssumption f h A b ρ xNext qRhoHat ↔
      ConcaveOn ℝ Set.univ qRhoHat ∧
        (∀ v, (qRhoHat v : EReal) ≤ augLagrangian f h A b ρ xNext v) ∧
        (∀ v, augDualFunc f h A b ρ v ≤ (qRhoHat v : EReal)) := by rfl

variable {f h A b} in
@[simp, grind =] theorem dualModelMMAssumption_iff {ρ : ℝ} {xNext : EuclideanSpace ℝ (Fin n)}
    {qRhoHat : EuclideanSpace ℝ (Fin m) → ℝ} : DualModelMMAssumption f h A b ρ xNext qRhoHat ↔
      ConcaveOn ℝ Set.univ qRhoHat ∧
        (∀ v, (qRhoHat v : EReal) ≤ augLagrangian f h A b ρ xNext v) ∧
        (∀ v, augDualFunc f h A b ρ v ≤ (qRhoHat v : EReal)) := by rfl

/-- Standing dual subgradient range assumption `∂(-qHat)(v) ⊆ range(A)` for all `v`. -/
def DualSubgradInRangeAssumption (qHat : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ v, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun w ↦ (-qHat w : EReal)) v ⊆
    (LinearMap.range A.toEuclideanLin : Set (EuclideanSpace ℝ (Fin m)))

theorem dualSubgradInRangeAssumption_def (qHat : EuclideanSpace ℝ (Fin m) → ℝ) :
    DualSubgradInRangeAssumption A qHat ↔
      ∀ v, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
          (fun w ↦ (-qHat w : EReal)) v ⊆
        (LinearMap.range A.toEuclideanLin : Set (EuclideanSpace ℝ (Fin m))) := by rfl

variable {A} in
@[simp, grind =] theorem dualSubgradInRangeAssumption_iff {qHat : EuclideanSpace ℝ (Fin m) → ℝ} :
    DualSubgradInRangeAssumption A qHat ↔
      ∀ v, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
          (fun w ↦ (-qHat w : EReal)) v ⊆
        (LinearMap.range A.toEuclideanLin : Set (EuclideanSpace ℝ (Fin m))) := by rfl

end Assumptions

end Papers.arxiv_2511_14069
