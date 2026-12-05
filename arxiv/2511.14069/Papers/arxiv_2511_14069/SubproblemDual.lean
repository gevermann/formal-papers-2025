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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2511_14069.AssistingLemmas

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Subproblem Reformulation, Lagrange Duality, and Danskin Gradient

Simplified bundle subproblem, linearly-constrained epigraph reformulation, simplex Lagrange dual,
Danskin gradient smoothness, strong duality with unique primal recovery, and isotropic proximal
evaluation for `arXiv:2511.14069v1` (*Primal-Dual Bundle Methods for Linear Equality-Constrained
Problems* by Zhuoqing Zheng, Tao Liu, and Xuyang Wu), verified under standard Lean axioms.

## Source correspondence & errata

* Section 2.2.2 (`\label{eq:simplified_primal_prob}`, lines 560–612) and Appendix A.1
  (`\label{appen:subproblem_dual}`,
  lines 1091–1120): `subprobPrimalObj`, `cuttingPlaneMatrix`, `cuttingPlaneOffset`, BDA/BMM primal
  and dual step specializations, `posDef_smul_one`, `posDef_bmm_subprob_matrix`,
  `IsSubprobEpigraphFeasible`, `subprobEpigraphObj`, `subprobDualSimplex`,
  `subprobEpigraphLagrangian`, `subprobInnerObj`, `subprobInnerMin`, `subprobDualFunc`,
  `hasGradientAt_subprobDualFunc`, `lem_subproblem_dual`, and
  `subprobInnerMin_smul_one_eq_proximalMap`.
* Errata (`main.tex` lines 603, 609): `\nabla g(\lambda) = \tilde{A} x_\lambda + b` omits the tilde
  on `\tilde{b}` (written `\tilde{A} x_\lambda + \tilde{b}` in Appendix A.1 line 1116), and line
  609 appends a stray `+ \tilde{b}` to `x_\lambda = \mathrm{prox}_{h / c_p}(-(d + \tilde{A}^T
  \lambda) / c_p)`; `exists_counterexample_subprobDual_grad_untilde_b` and
  `exists_counterexample_subprobInnerMin_add_btilde` witness both (see
  `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_14069

open Set Filter
open scoped NNReal RealInnerProductSpace Matrix Pointwise Matrix.Norms.L2Operator Topology

/-! ### 1. Simplified primal subproblem, specializations, and epigraph reformulation -/

section PrimalAndEpigraph

private lemma ereal_coe_add_assoc (a b : ℝ) (u : EReal) :
    ((a + b : ℝ) : EReal) + u = (a : EReal) + ((b : EReal) + u) := by
  cases u with
  | bot => simp | top => simp [EReal.add_top_of_ne_bot]
  | coe r => simp only [← EReal.coe_add]; congr 1; ring

private lemma ereal_coe_add_right_comm (a c : ℝ) (u : EReal) :
    ((a + c : ℝ) : EReal) + u = (a : EReal) + u + (c : EReal) := by
  cases u with
  | bot => simp | top => simp [EReal.add_top_of_ne_bot, EReal.top_add_of_ne_bot]
  | coe r => simp only [← EReal.coe_add]; congr 1; ring

private lemma ereal_add_middle_eq {a b c d : ℝ} {u : EReal} (h : a + b = c + d) :
    (a : EReal) + u + (b : EReal) = (c : EReal) + u + (d : EReal) := by
  rw [← ereal_coe_add_right_comm, ← ereal_coe_add_right_comm, h]

private lemma ereal_add_coe_cancel (u : EReal) (c : ℝ) :
    u + (c : EReal) + ((-c : ℝ) : EReal) = u := by
  cases u with
  | bot => simp | top => simp [EReal.top_add_of_ne_bot]
  | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; simp

private lemma ereal_add_coe_le_iff {a b : EReal} (c : ℝ) :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b :=
  ⟨fun h ↦ ereal_add_coe_cancel a c ▸ ereal_add_coe_cancel b c ▸ add_le_add_left h _,
    fun h ↦ add_le_add_left h _⟩

private lemma iInf_add_coe_ereal {ι : Sort*} (φ : ι → EReal) (c : ℝ) :
    (⨅ i, φ i + (c : EReal)) = (⨅ i, φ i) + (c : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i ↦ add_le_add_left (iInf_le φ i) _)
  rw [← ereal_add_coe_le_iff (-c), ereal_add_coe_cancel]
  exact le_iInf fun i ↦ by
    have h := add_le_add_left (iInf_le (fun j ↦ φ j + (c : EReal)) i) ((-c : ℝ) : EReal)
    rwa [ereal_add_coe_cancel] at h

private lemma toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec x.ofLp)

private lemma adj_inner_toEuclideanLin {M n : ℕ} (B : Matrix (Fin M) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪Bᵀ.toEuclideanLin v, x⟫ = ⟪v, B.toEuclideanLin x⟫ := by
  rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]

private lemma ne_top_of_coe_add_le {a b : ℝ} {u₀ u₁ : EReal} (hu₀ : u₀ ≠ ⊤)
    (hle : (a : EReal) + u₁ ≤ (b : EReal) + u₀) : u₁ ≠ ⊤ := fun htop ↦ by
  rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle
  exact EReal.add_ne_top (EReal.coe_ne_top _) hu₀ hle

variable {M m n : ℕ}

section PrimalDefs
variable (A_tilde : Matrix (Fin M) (Fin n) ℝ) (b_tilde : EuclideanSpace ℝ (Fin M)) (hM : 0 < M)
  (C : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
  (h : EuclideanSpace ℝ (Fin n) → EReal)

/-- Simplified primal bundle subproblem objective `\eqref{eq:simplified_primal_prob}`. -/
def subprobPrimalObj (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
      fun i : Fin M ↦ (A_tilde.toEuclideanLin x).ofLp i + b_tilde.ofLp i) +
    1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ : ℝ) : EReal) + h x

theorem subprobPrimalObj_def : subprobPrimalObj A_tilde b_tilde hM C d h = fun x ↦
    (((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
        fun i : Fin M ↦ (A_tilde.toEuclideanLin x).ofLp i + b_tilde.ofLp i) +
      1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ : ℝ) : EReal) + h x := by rfl

@[simp, grind =] theorem subprobPrimalObj_apply (x : EuclideanSpace ℝ (Fin n)) :
    subprobPrimalObj A_tilde b_tilde hM C d h x =
      (((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
          fun i : Fin M ↦ (A_tilde.toEuclideanLin x).ofLp i + b_tilde.ofLp i) +
        1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ : ℝ) : EReal) + h x := by rfl
end PrimalDefs

section CuttingPlaneData
variable (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : Fin M → EuclideanSpace ℝ (Fin n))

/-- Row matrix of historical gradients `(∇f(z_i))ᵀ` for a cutting-plane model. -/
def cuttingPlaneMatrix : Matrix (Fin M) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (gradient f (z i)).ofLp j

theorem cuttingPlaneMatrix_def :
    cuttingPlaneMatrix f z = Matrix.of fun i j ↦ (gradient f (z i)).ofLp j := by rfl

@[simp, grind =] theorem cuttingPlaneMatrix_apply (i : Fin M) (j : Fin n) :
    cuttingPlaneMatrix f z i j = (gradient f (z i)).ofLp j := by rfl

/-- Offset vector `f(z_i) - ⟪∇f(z_i), z_i⟫` for a cutting-plane model. -/
def cuttingPlaneOffset : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun i ↦ f (z i) - ⟪gradient f (z i), z i⟫

theorem cuttingPlaneOffset_def :
    cuttingPlaneOffset f z = WithLp.toLp 2 fun i ↦ f (z i) - ⟪gradient f (z i), z i⟫ := by rfl

@[simp, grind =] theorem cuttingPlaneOffset_ofLp_apply (i : Fin M) :
    (cuttingPlaneOffset f z).ofLp i = f (z i) - ⟪gradient f (z i), z i⟫ := by rfl

/-- Each row of `(cuttingPlaneMatrix f z, cuttingPlaneOffset f z)` reproduces
`linearPrimalCut f (z i)`. -/
theorem cuttingPlaneMatrix_mul_add_offset (x : EuclideanSpace ℝ (Fin n)) (i : Fin M) :
    ((cuttingPlaneMatrix f z).toEuclideanLin x).ofLp i + (cuttingPlaneOffset f z).ofLp i =
      linearPrimalCut f (z i) x := by
  have hmul : ((cuttingPlaneMatrix f z).toEuclideanLin x).ofLp i = ⟪gradient f (z i), x⟫ := by
    change (cuttingPlaneMatrix f z *ᵥ x.ofLp) i = _
    rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [cuttingPlaneMatrix_apply, mul_comm]
  rw [hmul, cuttingPlaneOffset_ofLp_apply, linearPrimalCut_apply, inner_sub_right]; ring
end CuttingPlaneData

/-- Over `Finset.range M` (`0 < M`), `cuttingPlanePrimalModel` equals the `Fin M` supremum. -/
theorem cuttingPlanePrimalModel_range_eq_sup' (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) (hM : 0 < M) (x : EuclideanSpace ℝ (Fin n)) :
    cuttingPlanePrimalModel f xSeq (Finset.range M) (Finset.nonempty_range_iff.mpr hM.ne') x =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩) fun i : Fin M ↦
        ((cuttingPlaneMatrix f (fun j : Fin M ↦ xSeq j.1)).toEuclideanLin x).ofLp i +
          (cuttingPlaneOffset f (fun j : Fin M ↦ xSeq j.1)).ofLp i := by
  rw [cuttingPlanePrimalModel_eq_sup']; simp_rw [cuttingPlaneMatrix_mul_add_offset]
  exact le_antisymm
    (Finset.sup'_le _ _ fun t ht ↦ Finset.le_sup' (fun j : Fin M ↦ linearPrimalCut f (xSeq j.1) x)
      (Finset.mem_univ ⟨t, Finset.mem_range.mp ht⟩))
    (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' (fun t ↦ linearPrimalCut f (xSeq t) x)
      (Finset.mem_range.mpr i.2))

section StepSpecializations
variable {fHat : EuclideanSpace ℝ (Fin n) → ℝ} {A_tilde : Matrix (Fin M) (Fin n) ℝ}
  {b_tilde : EuclideanSpace ℝ (Fin M)} (hM : 0 < M)
  (hfHat : ∀ x, fHat x = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
    fun i : Fin M ↦ (A_tilde.toEuclideanLin x).ofLp i + b_tilde.ofLp i)
  (h : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin m))

include hfHat in
/-- BDA primal objective identity with `C = c_p • 1` and `d = Aᵀ vk - c_p • xk`. -/
theorem bda_primal_obj_eq_subprobPrimalObj (c_p : ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (vk : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangian fHat h A b x vk + ((c_p / 2 * ‖x - xk‖ ^ 2 : ℝ) : EReal) =
      subprobPrimalObj A_tilde b_tilde hM (c_p • (1 : Matrix (Fin n) (Fin n) ℝ))
          (Aᵀ.toEuclideanLin vk - c_p • xk) h x +
        ((c_p / 2 * ‖xk‖ ^ 2 - ⟪vk, b⟫ : ℝ) : EReal) := by
  rw [lagrangian_apply, TauCeti.erealCompositeObj_def, subprobPrimalObj_apply,
    add_assoc ((fHat x : EReal) + h x) _ _, ← EReal.coe_add]
  refine ereal_add_middle_eq ?_
  rw [hfHat x, inner_sub_right, norm_sub_sq_real, map_smul, LinearMap.smul_apply,
    toEuclideanLin_one_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, inner_sub_left,
    real_inner_smul_left, adj_inner_toEuclideanLin A vk x, real_inner_comm x xk]; ring

include hfHat in
/-- Equivalence between `IsBDAPrimalStep` and minimizing `subprobPrimalObj`. -/
theorem isBDAPrimalStep_iff_isMinOn_subprobPrimalObj (c_p : ℝ)
    (xk xNext : EuclideanSpace ℝ (Fin n)) (vk : EuclideanSpace ℝ (Fin m)) :
    IsBDAPrimalStep fHat h A b c_p xk vk xNext ↔
      IsMinOn (subprobPrimalObj A_tilde b_tilde hM (c_p • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Aᵀ.toEuclideanLin vk - c_p • xk) h) Set.univ xNext := by
  rw [isBDAPrimalStep_iff]
  simp_rw [bda_primal_obj_eq_subprobPrimalObj hM hfHat h A b c_p xk vk, isMinOn_univ_iff,
    ereal_add_coe_le_iff]

include hfHat in
/-- BMM primal objective identity with `C = c_p • 1 + ρ • (Aᵀ * A)` and
`d = Aᵀ vk - c_p • xk - ρ • Aᵀ b`. -/
theorem bmm_primal_obj_eq_subprobPrimalObj (ρ c_p : ℝ) (xk : EuclideanSpace ℝ (Fin n))
    (vk : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    augLagrangian fHat h A b ρ x vk + ((c_p / 2 * ‖x - xk‖ ^ 2 : ℝ) : EReal) =
      subprobPrimalObj A_tilde b_tilde hM
          (c_p • (1 : Matrix (Fin n) (Fin n) ℝ) + ρ • (Aᵀ * A))
          (Aᵀ.toEuclideanLin vk - c_p • xk - ρ • Aᵀ.toEuclideanLin b) h x +
        ((c_p / 2 * ‖xk‖ ^ 2 + ρ / 2 * ‖b‖ ^ 2 - ⟪vk, b⟫ : ℝ) : EReal) := by
  have hAtA : (Aᵀ * A).toEuclideanLin x = Aᵀ.toEuclideanLin (A.toEuclideanLin x) :=
    WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec x.ofLp Aᵀ A).symm
  rw [augLagrangian_apply, TauCeti.erealCompositeObj_def, subprobPrimalObj_apply,
    add_assoc ((fHat x : EReal) + h x) _ _, ← EReal.coe_add]
  refine ereal_add_middle_eq ?_
  rw [hfHat x, inner_sub_right, norm_sub_sq_real, norm_sub_sq_real, map_add, map_smul, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
    hAtA, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_toEuclideanLin_transpose, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    adj_inner_toEuclideanLin A vk x, adj_inner_toEuclideanLin A b x,
    real_inner_comm x xk, real_inner_comm (A.toEuclideanLin x) b]; ring

include hfHat in
/-- Equivalence between `IsBMMPrimalStep` and minimizing `subprobPrimalObj`. -/
theorem isBMMPrimalStep_iff_isMinOn_subprobPrimalObj (ρ c_p : ℝ)
    (xk xNext : EuclideanSpace ℝ (Fin n)) (vk : EuclideanSpace ℝ (Fin m)) :
    IsBMMPrimalStep fHat h A b ρ c_p xk vk xNext ↔
      IsMinOn (subprobPrimalObj A_tilde b_tilde hM
        (c_p • (1 : Matrix (Fin n) (Fin n) ℝ) + ρ • (Aᵀ * A))
        (Aᵀ.toEuclideanLin vk - c_p • xk - ρ • Aᵀ.toEuclideanLin b) h) Set.univ xNext := by
  rw [isBMMPrimalStep_iff]
  simp_rw [bmm_primal_obj_eq_subprobPrimalObj hM hfHat h A b ρ c_p xk vk, isMinOn_univ_iff,
    ereal_add_coe_le_iff]
end StepSpecializations

/-- BDA dual bundle step reduction to `subprobPrimalObj` (`main.tex` line 612). -/
theorem isBDADualStep_iff_isMinOn_subprobPrimalObj {qHat : EuclideanSpace ℝ (Fin m) → ℝ}
    {A_tilde : Matrix (Fin M) (Fin m) ℝ} {b_tilde : EuclideanSpace ℝ (Fin M)} (hM : 0 < M)
    (hqHat : ∀ v, -qHat v = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
      fun i : Fin M ↦ (A_tilde.toEuclideanLin v).ofLp i + b_tilde.ofLp i)
    (c_d : ℝ) (vk vNext : EuclideanSpace ℝ (Fin m)) :
    IsBDADualStep qHat c_d vk vNext ↔
      IsMinOn (subprobPrimalObj A_tilde b_tilde hM (c_d • (1 : Matrix (Fin m) (Fin m) ℝ))
        (-(c_d • vk)) 0) Set.univ vNext := by
  have hobj (v : EuclideanSpace ℝ (Fin m)) :
      subprobPrimalObj A_tilde b_tilde hM (c_d • (1 : Matrix (Fin m) (Fin m) ℝ)) (-(c_d • vk)) 0 v =
        ((-qHat v + c_d / 2 * ‖v - vk‖ ^ 2 - c_d / 2 * ‖vk‖ ^ 2 : ℝ) : EReal) := by
    rw [subprobPrimalObj_apply, Pi.zero_apply, add_zero, ← hqHat v]; congr 1
    rw [norm_sub_sq_real, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, inner_neg_left, real_inner_smul_left,
      real_inner_comm v vk]; ring
  rw [isBDADualStep_iff, isMinOn_univ_iff, isMinOn_univ_iff]; simp_rw [hobj, EReal.coe_le_coe_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- BMM dual bundle step reduction to `subprobPrimalObj` (`main.tex` line 612). -/
theorem isBMMDualStep_iff_isMinOn_subprobPrimalObj {qRhoHat : EuclideanSpace ℝ (Fin m) → ℝ}
    {A_tilde : Matrix (Fin M) (Fin m) ℝ} {b_tilde : EuclideanSpace ℝ (Fin M)} (hM : 0 < M)
    (hqRhoHat : ∀ v, -qRhoHat v = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
      fun i : Fin M ↦ (A_tilde.toEuclideanLin v).ofLp i + b_tilde.ofLp i)
    (c_d : ℝ) (vk vNext : EuclideanSpace ℝ (Fin m)) :
    IsBMMDualStep qRhoHat c_d vk vNext ↔
      IsMinOn (subprobPrimalObj A_tilde b_tilde hM (c_d • (1 : Matrix (Fin m) (Fin m) ℝ))
        (-(c_d • vk)) 0) Set.univ vNext :=
  (isBMMDualStep_iff_isBDADualStep).trans
    (isBDADualStep_iff_isMinOn_subprobPrimalObj hM hqRhoHat c_d vk vNext)

/-- Positive definiteness of `c_p • 1` for `0 < c_p`. -/
theorem posDef_smul_one {c_p : ℝ} (hcp : 0 < c_p) :
    (c_p • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hcp

/-- Positive definiteness of `c_p • 1 + ρ • (Aᵀ * A)` for `0 < c_p` and `0 ≤ ρ`. -/
theorem posDef_bmm_subprob_matrix (A : Matrix (Fin m) (Fin n) ℝ) {c_p ρ : ℝ} (hcp : 0 < c_p)
    (hρ : 0 ≤ ρ) : (c_p • (1 : Matrix (Fin n) (Fin n) ℝ) + ρ • (Aᵀ * A)).PosDef :=
  (posDef_smul_one hcp).add_posSemidef ((Matrix.conjTranspose_eq_transpose_of_trivial A ▸
    Matrix.posSemidef_conjTranspose_mul_self A).smul hρ)

/-- Linear epigraph feasibility `(A_tilde x)_i + b_tilde_i ≤ t`. -/
def IsSubprobEpigraphFeasible (A_tilde : Matrix (Fin M) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin M)) (p : EuclideanSpace ℝ (Fin n) × ℝ) : Prop :=
  ∀ i : Fin M, (A_tilde.toEuclideanLin p.1).ofLp i + b_tilde.ofLp i ≤ p.2

theorem isSubprobEpigraphFeasible_def (A_tilde : Matrix (Fin M) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin M)) (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    IsSubprobEpigraphFeasible A_tilde b_tilde p ↔
      ∀ i : Fin M, (A_tilde.toEuclideanLin p.1).ofLp i + b_tilde.ofLp i ≤ p.2 := by rfl

@[simp, grind =] theorem isSubprobEpigraphFeasible_iff {A_tilde : Matrix (Fin M) (Fin n) ℝ}
    {b_tilde : EuclideanSpace ℝ (Fin M)} {p : EuclideanSpace ℝ (Fin n) × ℝ} :
    IsSubprobEpigraphFeasible A_tilde b_tilde p ↔
      ∀ i : Fin M, (A_tilde.toEuclideanLin p.1).ofLp i + b_tilde.ofLp i ≤ p.2 := by rfl

section EpigraphObj
variable (C : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
  (h : EuclideanSpace ℝ (Fin n) → EReal)

/-- Epigraph reformulation objective `t + (1 / 2) ⟪x, C x⟫ + ⟪d, x⟫ + h(x)`. -/
def subprobEpigraphObj (p : EuclideanSpace ℝ (Fin n) × ℝ) : EReal :=
  ((p.2 + 1 / 2 * ⟪p.1, C.toEuclideanLin p.1⟫ + ⟪d, p.1⟫ : ℝ) : EReal) + h p.1

theorem subprobEpigraphObj_def : subprobEpigraphObj C d h = fun p ↦
    ((p.2 + 1 / 2 * ⟪p.1, C.toEuclideanLin p.1⟫ + ⟪d, p.1⟫ : ℝ) : EReal) + h p.1 := by rfl

@[simp, grind =] theorem subprobEpigraphObj_apply (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    subprobEpigraphObj C d h p =
      ((p.2 + 1 / 2 * ⟪p.1, C.toEuclideanLin p.1⟫ + ⟪d, p.1⟫ : ℝ) : EReal) + h p.1 := by rfl
end EpigraphObj

/-- Optimal-value equivalence between `\eqref{eq:QP}` and `\eqref{eq:simplified_primal_prob}`. -/
theorem iInf_subprobEpigraphObj_eq (A_tilde : Matrix (Fin M) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin M)) (hM : 0 < M) (C : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin n) → EReal) :
    (⨅ p : {p | IsSubprobEpigraphFeasible A_tilde b_tilde p}, subprobEpigraphObj C d h p.1) =
      ⨅ x, subprobPrimalObj A_tilde b_tilde hM C d h x := by
  let hne : (Finset.univ : Finset (Fin M)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩
  refine le_antisymm (le_iInf fun x ↦ iInf_le_of_le ⟨(x, Finset.univ.sup' hne fun i ↦
    (A_tilde.toEuclideanLin x).ofLp i + b_tilde.ofLp i), fun i ↦ Finset.le_sup'
    (fun j : Fin M ↦ (A_tilde.toEuclideanLin x).ofLp j + b_tilde.ofLp j) (Finset.mem_univ i)⟩
    le_rfl) (le_iInf fun ⟨p, hp⟩ ↦ (iInf_le _ p.1).trans ?_)
  rw [subprobPrimalObj_apply, subprobEpigraphObj_apply]
  have hsup := Finset.sup'_le hne _ fun i _ ↦ isSubprobEpigraphFeasible_iff.mp hp i
  gcongr

/-- Minimizer equivalence between `\eqref{eq:QP}` and `\eqref{eq:simplified_primal_prob}`. -/
theorem isMinOn_subprobEpigraphObj_iff (A_tilde : Matrix (Fin M) (Fin n) ℝ)
    (b_tilde : EuclideanSpace ℝ (Fin M)) (hM : 0 < M) (C : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) {h : EuclideanSpace ℝ (Fin n) → EReal}
    (hh : TauCeti.IsProper h) (xStar : EuclideanSpace ℝ (Fin n)) (tStar : ℝ) :
    (IsSubprobEpigraphFeasible A_tilde b_tilde (xStar, tStar) ∧
      IsMinOn (subprobEpigraphObj C d h)
        {p | IsSubprobEpigraphFeasible A_tilde b_tilde p} (xStar, tStar)) ↔
      (IsMinOn (subprobPrimalObj A_tilde b_tilde hM C d h) Set.univ xStar ∧
        tStar = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
          fun i : Fin M ↦ (A_tilde.toEuclideanLin xStar).ofLp i + b_tilde.ofLp i) := by
  let hne : (Finset.univ : Finset (Fin M)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩
  let s (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
    Finset.univ.sup' hne fun i : Fin M ↦ (A_tilde.toEuclideanLin x).ofLp i + b_tilde.ofLp i
  have hs_feas (x) : IsSubprobEpigraphFeasible A_tilde b_tilde (x, s x) := fun i ↦
    Finset.le_sup' (fun j : Fin M ↦ (A_tilde.toEuclideanLin x).ofLp j + b_tilde.ofLp j)
      (Finset.mem_univ i)
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ?_, fun ⟨hmin, htEq⟩ ↦ ⟨htEq ▸ hs_feas xStar, fun p hp ↦ ?_⟩⟩
  · obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
    have h0 : subprobEpigraphObj C d h (xStar, tStar) ≤ subprobEpigraphObj C d h (x₀, s x₀) :=
      hmin (hs_feas x₀)
    rw [subprobEpigraphObj_apply, subprobEpigraphObj_apply] at h0
    have hxStar_top := ne_top_of_coe_add_le hx₀ h0
    have hle :
        subprobEpigraphObj C d h (xStar, tStar) ≤ subprobEpigraphObj C d h (xStar, s xStar) :=
      hmin (hs_feas xStar)
    rw [subprobEpigraphObj_apply, subprobEpigraphObj_apply,
      ← EReal.coe_toReal hxStar_top (hh.ne_bot xStar), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    have htEq : tStar = s xStar := le_antisymm (by linarith) (Finset.sup'_le _ _ fun i _ ↦ hfeas i)
    refine ⟨isMinOn_univ_iff.mpr fun x ↦ ?_, htEq⟩
    have hle_x : subprobEpigraphObj C d h (xStar, tStar) ≤ subprobEpigraphObj C d h (x, s x) :=
      hmin (hs_feas x)
    rwa [subprobEpigraphObj_apply, subprobEpigraphObj_apply, htEq] at hle_x
  · change subprobEpigraphObj C d h (xStar, tStar) ≤ subprobEpigraphObj C d h p
    have hsup : s p.1 ≤ p.2 := Finset.sup'_le _ _ fun i _ ↦ hp i
    rw [subprobEpigraphObj_apply, htEq, ← subprobPrimalObj_apply A_tilde b_tilde hM C d h xStar]
    refine (isMinOn_univ_iff.mp hmin p.1).trans ?_
    rw [subprobPrimalObj_apply, subprobEpigraphObj_apply]; gcongr

end PrimalAndEpigraph

/-! ### 2. Simplex domain and epigraph Lagrangian -/

section SimplexAndLagrangian

/-- Standard probability simplex `Δ_M = {λ ∈ ℝ^M | ∑_i λ_i = 1 ∧ ∀ i, 0 ≤ λ_i}`. -/
def subprobDualSimplex (M : ℕ) : Set (EuclideanSpace ℝ (Fin M)) :=
  {lam | (∑ i : Fin M, lam.ofLp i) = 1 ∧ ∀ i : Fin M, 0 ≤ lam.ofLp i}

theorem subprobDualSimplex_def (M : ℕ) : subprobDualSimplex M =
    {lam | (∑ i : Fin M, lam.ofLp i) = 1 ∧ ∀ i : Fin M, 0 ≤ lam.ofLp i} := by rfl

@[simp, grind =] theorem mem_subprobDualSimplex_iff {M : ℕ} {lam : EuclideanSpace ℝ (Fin M)} :
    lam ∈ subprobDualSimplex M ↔ (∑ i : Fin M, lam.ofLp i) = 1 ∧ ∀ i : Fin M, 0 ≤ lam.ofLp i := by
  rfl

/-- Every standard basis vector `WithLp.toLp 2 (Pi.single i 1)` lies in `subprobDualSimplex M`. -/
theorem single_mem_subprobDualSimplex {M : ℕ} (i : Fin M) :
    WithLp.toLp 2 (Pi.single i (1 : ℝ)) ∈ subprobDualSimplex M :=
  ⟨by simp, fun j ↦ by rcases eq_or_ne j i with rfl | hne <;> simp [*]⟩

/-- Nonemptiness of `subprobDualSimplex M` for `0 < M`. -/
theorem subprobDualSimplex_nonempty {M : ℕ} (hM : 0 < M) : (subprobDualSimplex M).Nonempty :=
  ⟨WithLp.toLp 2 (Pi.single ⟨0, hM⟩ (1 : ℝ)), single_mem_subprobDualSimplex ⟨0, hM⟩⟩

/-- Convexity of `subprobDualSimplex M`. -/
theorem convex_subprobDualSimplex (M : ℕ) : Convex ℝ (subprobDualSimplex M) := by
  intro lam₁ h₁ lam₂ h₂ a b ha hb hab; rw [mem_subprobDualSimplex_iff] at h₁ h₂ ⊢
  exact ⟨by simp [Finset.sum_add_distrib, ← Finset.mul_sum, h₁.1, h₂.1, hab],
    fun i ↦ add_nonneg (mul_nonneg ha (h₁.2 i)) (mul_nonneg hb (h₂.2 i))⟩

/-- Compactness of `subprobDualSimplex M`. -/
theorem isCompact_subprobDualSimplex (M : ℕ) : IsCompact (subprobDualSimplex M) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  have hcont_sum : Continuous (fun lam : EuclideanSpace ℝ (Fin M) ↦ ∑ i : Fin M, lam.ofLp i) := by
    have hsum : (fun lam : EuclideanSpace ℝ (Fin M) ↦ ∑ i : Fin M, lam.ofLp i) =
        fun lam ↦ ⟪WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℝ)), lam⟫ := by
      ext lam; simp [PiLp.inner_apply]
    exact hsum ▸ Continuous.inner (E := EuclideanSpace ℝ (Fin M)) continuous_const continuous_id
  have heq : subprobDualSimplex M =
      ((fun lam : EuclideanSpace ℝ (Fin M) ↦ ∑ i : Fin M, lam.ofLp i) ⁻¹' {1}) ∩
        ⋂ i : Fin M, (fun lam : EuclideanSpace ℝ (Fin M) ↦ lam.ofLp i) ⁻¹' Ici 0 := by
    ext lam; simp
  refine ⟨heq ▸ (isClosed_singleton.preimage hcont_sum).inter (isClosed_iInter fun i ↦
    isClosed_Ici.preimage (EuclideanSpace.proj i).continuous), ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin M))]
  refine ⟨1, fun lam hlam ↦ ?_⟩; rw [mem_subprobDualSimplex_iff] at hlam
  rw [EuclideanSpace.closedBall_zero_eq 1 zero_le_one, Set.mem_ofPred_eq, one_pow]
  exact (Finset.sum_le_sum fun i _ ↦ by
    nlinarith [hlam.2 i, hlam.1 ▸ Finset.single_le_sum (fun j _ ↦ hlam.2 j) (Finset.mem_univ i)]
    ).trans_eq hlam.1

variable {M n : ℕ} (A_tilde : Matrix (Fin M) (Fin n) ℝ) (b_tilde : EuclideanSpace ℝ (Fin M))
  (C : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
  (h : EuclideanSpace ℝ (Fin n) → EReal)

/-- Inner objective `(1 / 2) ⟪x, C x⟫ + ⟪d, x⟫ + ⟪λ, A_tilde x⟫ + h(x)`. -/
def subprobInnerObj (lam : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ + ⟪lam, A_tilde.toEuclideanLin x⟫ : ℝ) : EReal) + h x

theorem subprobInnerObj_def (lam : EuclideanSpace ℝ (Fin M)) :
    subprobInnerObj A_tilde C d h lam = fun x ↦
      ((1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ +
        ⟪lam, A_tilde.toEuclideanLin x⟫ : ℝ) : EReal) + h x := by rfl

@[simp, grind =] theorem subprobInnerObj_apply (lam : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin n)) : subprobInnerObj A_tilde C d h lam x =
      ((1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ +
        ⟪lam, A_tilde.toEuclideanLin x⟫ : ℝ) : EReal) + h x := by rfl

/-- Extended-real Lagrange dual objective `(⨅ x, subprobInnerObj ...) + ⟪b_tilde, λ⟫`. -/
def subprobDualObj (lam : EuclideanSpace ℝ (Fin M)) : EReal :=
  (⨅ x, subprobInnerObj A_tilde C d h lam x) + ((⟪b_tilde, lam⟫ : ℝ) : EReal)

theorem subprobDualObj_def : subprobDualObj A_tilde b_tilde C d h = fun lam ↦
    (⨅ x, subprobInnerObj A_tilde C d h lam x) + ((⟪b_tilde, lam⟫ : ℝ) : EReal) := by rfl

@[simp, grind =] theorem subprobDualObj_apply (lam : EuclideanSpace ℝ (Fin M)) :
    subprobDualObj A_tilde b_tilde C d h lam =
      (⨅ x, subprobInnerObj A_tilde C d h lam x) + ((⟪b_tilde, lam⟫ : ℝ) : EReal) := by rfl

/-- Epigraph Lagrangian `L(x, t, λ)` (`main.tex` line 1094). -/
def subprobEpigraphLagrangian (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (lam : EuclideanSpace ℝ (Fin M)) : EReal :=
  ((t + 1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ +
    ⟪lam, A_tilde.toEuclideanLin x + b_tilde -
      t • WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℝ))⟫ : ℝ) : EReal) + h x

theorem subprobEpigraphLagrangian_def : subprobEpigraphLagrangian A_tilde b_tilde C d h =
    fun x t lam ↦ ((t + 1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ +
      ⟪lam, A_tilde.toEuclideanLin x + b_tilde -
        t • WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℝ))⟫ : ℝ) : EReal) + h x := by rfl

@[simp, grind =] theorem subprobEpigraphLagrangian_apply (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (lam : EuclideanSpace ℝ (Fin M)) :
    subprobEpigraphLagrangian A_tilde b_tilde C d h x t lam =
      ((t + 1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ +
        ⟪lam, A_tilde.toEuclideanLin x + b_tilde -
          t • WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℝ))⟫ : ℝ) : EReal) + h x := by rfl

private lemma subprobEpigraphLagrangian_decomp (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (lam : EuclideanSpace ℝ (Fin M)) :
    t + 1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ +
        ⟪lam, A_tilde.toEuclideanLin x + b_tilde -
          t • WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℝ))⟫ =
      t * (1 - ∑ i : Fin M, lam.ofLp i) +
        (1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ + ⟪lam, A_tilde.toEuclideanLin x⟫) +
        ⟪b_tilde, lam⟫ := by
  have hones : ⟪lam, WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℝ))⟫ = ∑ i : Fin M, lam.ofLp i := by
    simp [PiLp.inner_apply]
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, hones, real_inner_comm lam b_tilde]
  ring

/-- When `∑_i λ_i = 1`, `inf_{x, t} L(x, t, λ) = subprobDualObj`. -/
theorem iInf_subprobEpigraphLagrangian_of_sum_eq_one {lam : EuclideanSpace ℝ (Fin M)}
    (hsum : (∑ i : Fin M, lam.ofLp i) = 1) :
    (⨅ p : EuclideanSpace ℝ (Fin n) × ℝ,
      subprobEpigraphLagrangian A_tilde b_tilde C d h p.1 p.2 lam) =
      subprobDualObj A_tilde b_tilde C d h lam := by
  have hpt (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
      subprobEpigraphLagrangian A_tilde b_tilde C d h x t lam =
        subprobInnerObj A_tilde C d h lam x + ((⟪b_tilde, lam⟫ : ℝ) : EReal) := by
    rw [subprobEpigraphLagrangian_apply, subprobEpigraphLagrangian_decomp, hsum, sub_self,
      mul_zero, zero_add, ereal_coe_add_right_comm, subprobInnerObj_apply]
  rw [subprobDualObj_apply, ← iInf_add_coe_ereal]
  exact le_antisymm (le_iInf fun x ↦ iInf_le_of_le (x, 0) (by rw [hpt x 0]))
    (le_iInf fun ⟨x, t⟩ ↦ (iInf_le _ x).trans_eq (hpt x t).symm)

variable {h} in
/-- When `∑_i λ_i ≠ 1` and `h` is proper, `inf_{x, t} L(x, t, λ) = ⊥`. -/
theorem iInf_subprobEpigraphLagrangian_of_sum_ne_one (hh : TauCeti.IsProper h)
    {lam : EuclideanSpace ℝ (Fin M)} (hsum : (∑ i : Fin M, lam.ofLp i) ≠ 1) :
    (⨅ p : EuclideanSpace ℝ (Fin n) × ℝ,
      subprobEpigraphLagrangian A_tilde b_tilde C d h p.1 p.2 lam) = ⊥ := by
  obtain ⟨x₀, r₀, hx₀⟩ := hh.exists_eq_coe
  set c₀ : ℝ := (1 / 2 * ⟪x₀, C.toEuclideanLin x₀⟫ + ⟪d, x₀⟫ +
    ⟪lam, A_tilde.toEuclideanLin x₀⟫) + ⟪b_tilde, lam⟫ + r₀
  have hle_all (r : ℝ) : (⨅ p : EuclideanSpace ℝ (Fin n) × ℝ,
      subprobEpigraphLagrangian A_tilde b_tilde C d h p.1 p.2 lam) ≤ (r : EReal) := by
    refine iInf_le_of_le (x₀, (r - c₀) / (1 - ∑ i : Fin M, lam.ofLp i)) ?_
    rw [subprobEpigraphLagrangian_apply, subprobEpigraphLagrangian_decomp, hx₀, ← EReal.coe_add,
      EReal.coe_le_coe_iff, div_mul_cancel₀ _ (sub_ne_zero.mpr hsum.symm)]
    dsimp only [c₀]; linarith
  cases hv : ⨅ p : EuclideanSpace ℝ (Fin n) × ℝ,
      subprobEpigraphLagrangian A_tilde b_tilde C d h p.1 p.2 lam with
  | bot => rfl
  | top => exact (EReal.coe_ne_top 0 (top_le_iff.mp (hv ▸ hle_all 0))).elim
  | coe v => have := hle_all (v - 1); rw [hv, EReal.coe_le_coe_iff] at this; linarith

end SimplexAndLagrangian

/-! ### 3. Inner minimizer, Danskin gradient smoothness, and strong duality -/

section InnerMinAndStrongDuality

variable {M m n : ℕ}

private lemma inner_posDef_symm {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (x y : EuclideanSpace ℝ (Fin n)) : ⟪x, C.toEuclideanLin y⟫ = ⟪y, C.toEuclideanLin x⟫ := by
  have hCT : Cᵀ = C := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hC.isHermitian.eq]
  rw [← adj_inner_toEuclideanLin C, hCT, real_inner_comm]

private lemma exists_pos_coercive_of_posDef {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) :
    ∃ γ > 0, ∀ z : EuclideanSpace ℝ (Fin n), γ * ‖z‖ ^ 2 ≤ ⟪z, C.toEuclideanLin z⟫ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, zero_lt_one, fun z ↦ by rw [Subsingleton.elim z 0]; simp⟩
  · let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))
    have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [e₀]
    let q (z : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪z, C.toEuclideanLin z⟫
    have hqc : Continuous q := Continuous.inner (E := EuclideanSpace ℝ (Fin n)) continuous_id
      C.toEuclideanLin.toContinuousLinearMap.continuous
    obtain ⟨u₀, hu₀_S, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn ⟨e₀, he₀⟩ hqc.continuousOn
    have hp := hC.dotProduct_mulVec_pos (x := u₀.ofLp) (fun h0 ↦ by
      have : ‖u₀‖ = 1 := by simpa using hu₀_S
      simp [WithLp.ofLp_injective 2 h0] at this)
    rw [star_trivial] at hp
    refine ⟨q u₀, hp.trans_eq (by
      dsimp only [q]; rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _), fun z ↦ ?_⟩
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hu_S : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le), inv_mul_cancel₀ hzn.ne']
      exact (le_div_iff₀ (sq_pos_of_pos hzn)).mp ((hu₀_min hu_S).trans_eq (by
        dsimp only [q]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        field_simp [hzn.ne']))

private lemma quad_combo_identity {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    (x y : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a + b = 1) :
    1 / 2 * ⟪a • x + b • y, C.toEuclideanLin (a • x + b • y)⟫ =
      a * (1 / 2 * ⟪x, C.toEuclideanLin x⟫) + b * (1 / 2 * ⟪y, C.toEuclideanLin y⟫) -
        a * b * (1 / 2 * ⟪x - y, C.toEuclideanLin (x - y)⟫) := by
  have ha1 : a = 1 - b := by linarith
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_posDef_symm hC y x]
  rw [ha1]; ring

private lemma strongConvexOn_half_quad {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) {γ : ℝ}
    (hcoerc : ∀ z : EuclideanSpace ℝ (Fin n), γ * ‖z‖ ^ 2 ≤ ⟪z, C.toEuclideanLin z⟫)
    (w : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn univ γ (fun z ↦ 1 / 2 * ⟪z, C.toEuclideanLin z⟫ + ⟪w, z⟫) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  rw [quad_combo_identity hC x y hab, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left (by linarith [hcoerc (x - y)] :
    γ / 2 * ‖x - y‖ ^ 2 ≤ 1 / 2 * ⟪x - y, C.toEuclideanLin (x - y)⟫) (mul_nonneg ha hb)]

private lemma strongConvexOn_toReal_add {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal} {γ : ℝ} (hbot : ∀ z, Φ z ≠ ⊥)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ (p.2 : EReal)})
    (hq : StrongConvexOn univ γ q) :
    StrongConvexOn {z | Φ z ≠ ⊤} γ (fun z ↦ q z + (Φ z).toReal) := by
  have hdom : Convex ℝ {z | Φ z ≠ ⊤} := TauCeti.convex_setOf_ne_top hconv
  refine ⟨hdom, fun x hx y hy a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hq_le := hq.2 (mem_univ x) (mem_univ y) ha hb hab; simp only [smul_eq_mul] at hq_le
  have hΦ_le := TauCeti.le_coe_of_convex_epigraph hconv hx hy ha hb hab
  rw [← EReal.coe_toReal (hdom hx hy ha hb hab) (hbot _), EReal.coe_le_coe_iff] at hΦ_le
  linarith

private lemma isMinOn_toReal_of_isMinOn {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal} {xStar : EuclideanSpace ℝ (Fin n)}
    (hbot : ∀ z, Φ z ≠ ⊥) (hxStar : Φ xStar ≠ ⊤)
    (hmin : IsMinOn (fun z ↦ (q z : EReal) + Φ z) univ xStar) :
    IsMinOn (fun z ↦ q z + (Φ z).toReal) {z | Φ z ≠ ⊤} xStar := fun z hz ↦ by
  have hle := isMinOn_univ_iff.mp hmin z; dsimp only at hle ⊢
  rw [← EReal.coe_toReal hxStar (hbot xStar), ← EReal.coe_toReal hz (hbot z), ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact hle

private lemma toReal_subprobInnerObj_of_ne_top (A_tilde : Matrix (Fin M) (Fin n) ℝ)
    {C : Matrix (Fin n) (Fin n) ℝ} (d : EuclideanSpace ℝ (Fin n))
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hh_prop : TauCeti.IsProper h)
    (lam : EuclideanSpace ℝ (Fin M)) {x : EuclideanSpace ℝ (Fin n)} (hx : h x ≠ ⊤) :
    (subprobInnerObj A_tilde C d h lam x).toReal =
      1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ + ⟪lam, A_tilde.toEuclideanLin x⟫ +
        (h x).toReal := by
  have hhx : h x = ((h x).toReal : EReal) := (EReal.coe_toReal hx (hh_prop.ne_bot x)).symm
  conv_lhs => rw [subprobInnerObj_apply, hhx, ← EReal.coe_add]
  rw [EReal.toReal_coe]

section InnerMin
variable (A_tilde : Matrix (Fin M) (Fin n) ℝ) {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
  (d : EuclideanSpace ℝ (Fin n)) {h : EuclideanSpace ℝ (Fin n) → EReal}
  (hh_prop : TauCeti.IsProper h) (hh_lsc : LowerSemicontinuous h)
  (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)})

include hC hh_prop hh_lsc hh_conv in
/-- Existence and uniqueness of `x_λ` minimizing `subprobInnerObj`. -/
theorem existsUnique_isMinOn_subprobInnerObj (lam : EuclideanSpace ℝ (Fin M)) :
    ∃! x : EuclideanSpace ℝ (Fin n), IsMinOn (subprobInnerObj A_tilde C d h lam) Set.univ x := by
  obtain ⟨γ, hγ, hcoerc⟩ := exists_pos_coercive_of_posDef hC
  let q₀ (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
    1 / 2 * ⟪z, C.toEuclideanLin z⟫ - (γ / 2) / 2 * ‖z‖ ^ 2 + ⟪d + A_tildeᵀ.toEuclideanLin lam, z⟫
  have hq₀_conv : ConvexOn ℝ univ q₀ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsc := (strongConvexOn_half_quad hC hcoerc (d + A_tildeᵀ.toEuclideanLin lam)).2
      (mem_univ x) (mem_univ y) ha hb hab
    have hid := quad_combo_identity (Matrix.PosDef.one (n := Fin n) (R := ℝ)) x y hab
    simp only [toEuclideanLin_one_apply, real_inner_self_eq_norm_sq] at hid
    simp only [q₀, smul_eq_mul] at hsc ⊢
    have hmul : a * b * (γ / 2 / 2 * ‖x - y‖ ^ 2) =
        γ / 2 * (a * (1 / 2 * ‖x‖ ^ 2) + b * (1 / 2 * ‖y‖ ^ 2) - 1 / 2 * ‖a • x + b • y‖ ^ 2) :=
      by linear_combination (γ / 2) * hid
    have hgap : 0 ≤ a * b * (γ / 2 / 2 * ‖x - y‖ ^ 2) := by positivity
    linarith
  have heq (z) : lagrangian q₀ h (0 : Matrix (Fin 0) (Fin n) ℝ) 0 z 0 +
      (((γ / 2) / 2 * ‖z - 0‖ ^ 2 : ℝ) : EReal) = subprobInnerObj A_tilde C d h lam z := by
    rw [lagrangian_apply, inner_zero_left, EReal.coe_zero, add_zero, sub_zero,
      TauCeti.erealCompositeObj_def, ← ereal_coe_add_right_comm, subprobInnerObj_apply]
    congr 2; simp only [q₀, inner_add_left, adj_inner_toEuclideanLin]; ring
  simpa only [isBDAPrimalStep_iff, heq] using
    existsUnique_isBDAPrimalStep (A := (0 : Matrix (Fin 0) (Fin n) ℝ)) (b := 0)
      hq₀_conv hh_prop hh_lsc hh_conv (half_pos hγ) 0 0

/-- Unique inner minimizer `x_λ = argmin_x subprobInnerObj A_tilde C d h λ x` (`Lemma 2.1`). -/
def subprobInnerMin (lam : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin n) :=
  (existsUnique_isMinOn_subprobInnerObj A_tilde hC d hh_prop hh_lsc hh_conv lam).choose

theorem subprobInnerMin_def (lam : EuclideanSpace ℝ (Fin M)) :
    subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam =
      (existsUnique_isMinOn_subprobInnerObj A_tilde hC d hh_prop hh_lsc hh_conv lam).choose := by
  rfl

/-- `subprobInnerMin` globally minimizes `subprobInnerObj A_tilde C d h lam`. -/
theorem isMinOn_subprobInnerMin (lam : EuclideanSpace ℝ (Fin M)) :
    IsMinOn (subprobInnerObj A_tilde C d h lam) Set.univ
      (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam) :=
  (existsUnique_isMinOn_subprobInnerObj A_tilde hC d hh_prop hh_lsc hh_conv lam).choose_spec.1

/-- Uniqueness characterization of `subprobInnerMin`. -/
theorem subprobInnerMin_eq_iff (lam : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin n)) :
    subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam = x ↔
      IsMinOn (subprobInnerObj A_tilde C d h lam) Set.univ x :=
  have u :=
    (existsUnique_isMinOn_subprobInnerObj A_tilde hC d hh_prop hh_lsc hh_conv lam).choose_spec
  ⟨fun hEq ↦ hEq ▸ u.1, fun hx ↦ (u.2 x hx).symm⟩

private lemma h_subprobInnerMin_ne_top (lam : EuclideanSpace ℝ (Fin M)) :
    h (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam) ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hh_prop.exists_ne_top
  have h0 : subprobInnerObj A_tilde C d h lam
        (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam) ≤
      subprobInnerObj A_tilde C d h lam z₀ :=
    isMinOn_univ_iff.mp (isMinOn_subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam) z₀
  rw [subprobInnerObj_apply, subprobInnerObj_apply] at h0
  exact ne_top_of_coe_add_le hz₀ h0

private lemma subprobInnerMin_quad_growth {γ : ℝ}
    (hcoerc : ∀ z : EuclideanSpace ℝ (Fin n), γ * ‖z‖ ^ 2 ≤ ⟪z, C.toEuclideanLin z⟫)
    (lam : EuclideanSpace ℝ (Fin M)) {z : EuclideanSpace ℝ (Fin n)} (hz : h z ≠ ⊤) :
    let x := subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam
    1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d + A_tildeᵀ.toEuclideanLin lam, x⟫ + (h x).toReal +
        γ / 2 * ‖z - x‖ ^ 2 ≤
      1 / 2 * ⟪z, C.toEuclideanLin z⟫ + ⟪d + A_tildeᵀ.toEuclideanLin lam, z⟫ + (h z).toReal := by
  have hx := h_subprobInnerMin_ne_top A_tilde hC d hh_prop hh_lsc hh_conv lam
  have hobj : subprobInnerObj A_tilde C d h lam =
      fun w ↦ ((1 / 2 * ⟪w, C.toEuclideanLin w⟫ + ⟪d + A_tildeᵀ.toEuclideanLin lam, w⟫ : ℝ) :
        EReal) + h w := by
    ext w; simp only [subprobInnerObj_apply, inner_add_left, adj_inner_toEuclideanLin, add_assoc]
  have hle := (strongConvexOn_toReal_add hh_prop.ne_bot hh_conv
    (strongConvexOn_half_quad hC hcoerc (d + A_tildeᵀ.toEuclideanLin lam)))
    |>.half_mul_norm_sub_sq_le_of_isMinOn hx (isMinOn_toReal_of_isMinOn hh_prop.ne_bot hx
      (hobj ▸ isMinOn_subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam)) hz
  linarith

private lemma subprobInnerMin_lipschitz_of_coercive {γ : ℝ} (hγ : 0 < γ)
    (hcoerc : ∀ z : EuclideanSpace ℝ (Fin n), γ * ‖z‖ ^ 2 ≤ ⟪z, C.toEuclideanLin z⟫)
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin M)) :
    ‖subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam₁ -
      subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam₂‖ ≤
      (‖A_tilde.toEuclideanLin.toContinuousLinearMap‖ / γ) * ‖lam₁ - lam₂‖ := by
  let x₁ := subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam₁
  let x₂ := subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam₂
  have hg₁ := subprobInnerMin_quad_growth A_tilde hC d hh_prop hh_lsc hh_conv hcoerc lam₁
    (h_subprobInnerMin_ne_top A_tilde hC d hh_prop hh_lsc hh_conv lam₂)
  have hg₂ := subprobInnerMin_quad_growth A_tilde hC d hh_prop hh_lsc hh_conv hcoerc lam₂
    (h_subprobInnerMin_ne_top A_tilde hC d hh_prop hh_lsc hh_conv lam₁)
  change _ + γ / 2 * ‖x₂ - x₁‖ ^ 2 ≤ _ at hg₁; change _ + γ / 2 * ‖x₁ - x₂‖ ^ 2 ≤ _ at hg₂
  rw [norm_sub_rev x₂ x₁] at hg₁
  simp only [inner_add_left, adj_inner_toEuclideanLin] at hg₁ hg₂
  have hsum : γ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪lam₁ - lam₂, A_tilde.toEuclideanLin (x₂ - x₁)⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; linarith
  let Lmap := A_tilde.toEuclideanLin.toContinuousLinearMap
  have hcs : ⟪lam₁ - lam₂, A_tilde.toEuclideanLin (x₂ - x₁)⟫ ≤
      ‖Lmap‖ * ‖lam₁ - lam₂‖ * ‖x₁ - x₂‖ :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (Lmap.le_opNorm (x₂ - x₁))
      (norm_nonneg _)).trans_eq (by rw [norm_sub_rev x₂ x₁]; ring))
  rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with h0 | hpos
  · rw [← h0]; positivity
  · rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hγ).mpr (le_of_mul_le_mul_right (by nlinarith) hpos)
end InnerMin

section DualFunc
variable (A_tilde : Matrix (Fin M) (Fin n) ℝ) (b_tilde : EuclideanSpace ℝ (Fin M))
  {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef) (d : EuclideanSpace ℝ (Fin n))
  {h : EuclideanSpace ℝ (Fin n) → EReal} (hh_prop : TauCeti.IsProper h)
  (hh_lsc : LowerSemicontinuous h)
  (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)})

/-- Real-valued Lagrange dual function `g(λ)`. -/
def subprobDualFunc (lam : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (subprobInnerObj A_tilde C d h lam
    (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam)).toReal + ⟪b_tilde, lam⟫

theorem subprobDualFunc_def :
    subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv = fun lam ↦
      (subprobInnerObj A_tilde C d h lam
        (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam)).toReal + ⟪b_tilde, lam⟫ := by
  rfl

@[simp, grind =] theorem subprobDualFunc_apply (lam : EuclideanSpace ℝ (Fin M)) :
    subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam =
      (subprobInnerObj A_tilde C d h lam
        (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam)).toReal + ⟪b_tilde, lam⟫ := by
  rfl

/-- Coercing `subprobDualFunc` to `EReal` recovers `subprobDualObj`. -/
theorem coe_subprobDualFunc_eq_subprobDualObj (lam : EuclideanSpace ℝ (Fin M)) :
    ((subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam : ℝ) : EReal) =
      subprobDualObj A_tilde b_tilde C d h lam := by
  let x_lam := subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam
  have htop := h_subprobInnerMin_ne_top A_tilde hC d hh_prop hh_lsc hh_conv lam
  have hobj_top : subprobInnerObj A_tilde C d h lam x_lam ≠ ⊤ :=
    EReal.add_ne_top (EReal.coe_ne_top _) htop
  have hobj_bot : subprobInnerObj A_tilde C d h lam x_lam ≠ ⊥ := by
    rw [subprobInnerObj_apply, (EReal.coe_toReal htop (hh_prop.ne_bot _)).symm, ← EReal.coe_add]
    exact EReal.coe_ne_bot _
  have hiInf : (⨅ x, subprobInnerObj A_tilde C d h lam x) =
      subprobInnerObj A_tilde C d h lam x_lam := le_antisymm (iInf_le _ x_lam) (le_iInf
    (isMinOn_univ_iff.mp (isMinOn_subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam)))
  rw [subprobDualFunc_apply]
  change (((subprobInnerObj A_tilde C d h lam x_lam).toReal + ⟪b_tilde, lam⟫ : ℝ) : EReal) = _
  rw [EReal.coe_add, EReal.coe_toReal hobj_top hobj_bot, subprobDualObj_apply, hiInf]

private lemma subprobDualFunc_le_at_ne_top (lam : EuclideanSpace ℝ (Fin M))
    {x : EuclideanSpace ℝ (Fin n)} (hx : h x ≠ ⊤) :
    subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam ≤
      (1 / 2 * ⟪x, C.toEuclideanLin x⟫ + ⟪d, x⟫ + ⟪lam, A_tilde.toEuclideanLin x⟫ +
        (h x).toReal) + ⟪b_tilde, lam⟫ := by
  have hx_lam := h_subprobInnerMin_ne_top A_tilde hC d hh_prop hh_lsc hh_conv lam
  have hle := isMinOn_univ_iff.mp
    (isMinOn_subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam) x
  rw [subprobInnerObj_apply, subprobInnerObj_apply, ← EReal.coe_toReal hx_lam (hh_prop.ne_bot _),
    ← EReal.coe_toReal hx (hh_prop.ne_bot x), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  rw [subprobDualFunc_apply, toReal_subprobInnerObj_of_ne_top A_tilde d hh_prop lam hx_lam]
  linarith

private lemma subprobDualFunc_eq_at (lam : EuclideanSpace ℝ (Fin M)) :
    subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam =
      1 / 2 * ⟪subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam,
        C.toEuclideanLin (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam)⟫ +
      ⟪d, subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam⟫ +
      ⟪lam, A_tilde.toEuclideanLin (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam)⟫ +
      (h (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam)).toReal + ⟪b_tilde, lam⟫ := by
  rw [subprobDualFunc_apply, toReal_subprobInnerObj_of_ne_top A_tilde d hh_prop lam
    (h_subprobInnerMin_ne_top A_tilde hC d hh_prop hh_lsc hh_conv lam)]

/-- Concavity of `subprobDualFunc` on `ℝ^M`. -/
theorem concaveOn_subprobDualFunc :
    ConcaveOn ℝ Set.univ (subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  let lam := a • lam₁ + b • lam₂
  let x_lam := subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam
  have hx := h_subprobInnerMin_ne_top A_tilde hC d hh_prop hh_lsc hh_conv lam
  have h₁ := subprobDualFunc_le_at_ne_top A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam₁ hx
  have h₂ := subprobDualFunc_le_at_ne_top A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam₂ hx
  have heq := subprobDualFunc_eq_at A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam
  change _ = _ + ⟪a • lam₁ + b • lam₂, A_tilde.toEuclideanLin x_lam⟫ + _ +
    ⟪b_tilde, a • lam₁ + b • lam₂⟫ at heq
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_right,
    real_inner_smul_right, real_inner_smul_right] at heq
  have hc : (a + b) * (1 / 2 * ⟪x_lam, C.toEuclideanLin x_lam⟫ + ⟪d, x_lam⟫ + (h x_lam).toReal) =
      1 / 2 * ⟪x_lam, C.toEuclideanLin x_lam⟫ + ⟪d, x_lam⟫ + (h x_lam).toReal := by
    rw [hab, one_mul]
  change a * _ + b * _ ≤ _
  linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- Danskin gradient formula (`Lemma 2.1`, Appendix A.1 line 1116, correcting `\tilde{b}`):
`HasGradientAt (subprobDualFunc ...) (A_tilde x_λ + b_tilde) λ`. -/
theorem hasGradientAt_subprobDualFunc (lam : EuclideanSpace ℝ (Fin M)) :
    HasGradientAt (subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv)
      (A_tilde.toEuclideanLin (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam) + b_tilde)
      lam := by
  obtain ⟨γ, hγ, hcoerc⟩ := exists_pos_coercive_of_posDef hC
  let g := subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv
  let xm := subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv
  let G (μ : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
    A_tilde.toEuclideanLin (xm μ) + b_tilde
  let Lmap := A_tilde.toEuclideanLin.toContinuousLinearMap
  set M_lip : ℝ := ‖Lmap‖ ^ 2 / γ
  have hsand (δ : EuclideanSpace ℝ (Fin M)) :
      ‖g (lam + δ) - g lam - ⟪G lam, δ⟫‖ ≤ M_lip * ‖δ‖ ^ 2 := by
    have hle₁ := subprobDualFunc_le_at_ne_top A_tilde b_tilde hC d hh_prop hh_lsc hh_conv (lam + δ)
      (h_subprobInnerMin_ne_top A_tilde hC d hh_prop hh_lsc hh_conv lam)
    have hle₂ := subprobDualFunc_le_at_ne_top A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam
      (h_subprobInnerMin_ne_top A_tilde hC d hh_prop hh_lsc hh_conv (lam + δ))
    have heq₁ := subprobDualFunc_eq_at A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam
    have heq₂ := subprobDualFunc_eq_at A_tilde b_tilde hC d hh_prop hh_lsc hh_conv (lam + δ)
    have hup : g (lam + δ) - g lam - ⟪G lam, δ⟫ ≤ 0 := by
      change g (lam + δ) ≤ _ at hle₁; change g lam = _ at heq₁
      rw [inner_add_left, inner_add_right, real_inner_comm (A_tilde.toEuclideanLin (xm lam)) δ]
        at hle₁
      dsimp only [G]; rw [inner_add_left]; linarith
    have hstep : ⟪G (lam + δ) - G lam, δ⟫ ≤ g (lam + δ) - g lam - ⟪G lam, δ⟫ := by
      change g lam ≤ _ at hle₂; change g (lam + δ) = _ at heq₂
      rw [inner_add_left, inner_add_right,
        real_inner_comm (A_tilde.toEuclideanLin (xm (lam + δ))) δ] at heq₂
      dsimp only [G]; rw [inner_sub_left, inner_add_left, inner_add_left]; linarith
    have hxlip := subprobInnerMin_lipschitz_of_coercive A_tilde hC d hh_prop hh_lsc hh_conv
      hγ hcoerc (lam + δ) lam
    rw [add_sub_cancel_left] at hxlip
    have hdiff_G : ‖G (lam + δ) - G lam‖ ≤ M_lip * ‖δ‖ := by
      have hsub : G (lam + δ) - G lam = Lmap (xm (lam + δ) - xm lam) := by simp [G, Lmap, map_sub]
      calc ‖G (lam + δ) - G lam‖ = ‖Lmap (xm (lam + δ) - xm lam)‖ := by rw [hsub]
        _ ≤ ‖Lmap‖ * ((‖Lmap‖ / γ) * ‖δ‖) :=
            (Lmap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxlip (norm_nonneg _))
        _ = M_lip * ‖δ‖ := by dsimp only [M_lip]; ring
    have h1 : -⟪G (lam + δ) - G lam, δ⟫ ≤ ‖G (lam + δ) - G lam‖ * ‖δ‖ := by
      rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hdiff_G (norm_nonneg δ)],
      hup.trans (by positivity)⟩
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; have hK : 0 < M_lip + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin M)) (div_pos hc hK)] with δ hδ
  have hδ_lt : ‖δ‖ < c / (M_lip + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hδ
  have hle : (M_lip + 1) * ‖δ‖ < c := by
    simpa [mul_div_cancel₀ c hK.ne'] using mul_lt_mul_of_pos_left hδ_lt hK
  rw [InnerProductSpace.toDual_apply_apply]
  exact (hsand δ).trans ((by ring : M_lip * ‖δ‖ ^ 2 = (M_lip * ‖δ‖) * ‖δ‖).trans_le
    (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg δ]) (norm_nonneg δ)))

/-- Pointwise gradient formula `∇g(λ) = A_tilde x_λ + b_tilde`. -/
theorem gradient_subprobDualFunc (lam : EuclideanSpace ℝ (Fin M)) :
    gradient (subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv) lam =
      A_tilde.toEuclideanLin (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam) + b_tilde :=
  (hasGradientAt_subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam).gradient

private lemma hasGradientAt_neg_subprobDualFunc (lam : EuclideanSpace ℝ (Fin M)) :
    HasGradientAt (fun μ ↦ -subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv μ)
      (-(A_tilde.toEuclideanLin (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam) +
        b_tilde)) lam := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfd := (hasGradientAt_subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv
    lam).hasFDerivAt.neg
  change HasFDerivAt (fun μ ↦ -subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv μ) _ lam
    at hfd
  rwa [map_neg]

/-- Smoothness (`IsBetaSmooth` and `TauCeti.HasLipschitzGrad`) of `-subprobDualFunc`. -/
theorem exists_hasLipschitzGrad_subprobDualFunc :
    ∃ L > 0,
      IsBetaSmooth L
        (fun lam ↦ -subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam) ∧
      TauCeti.HasLipschitzGrad L
        (fun lam ↦ -subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam)
        (fun lam ↦ -(A_tilde.toEuclideanLin
          (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam) + b_tilde)) := by
  obtain ⟨γ, hγ, hcoerc⟩ := exists_pos_coercive_of_posDef hC
  let φ := fun lam ↦ -subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam
  let xm := subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv
  let gφ := fun lam ↦ -(A_tilde.toEuclideanLin (xm lam) + b_tilde)
  let Lmap := A_tilde.toEuclideanLin.toContinuousLinearMap
  let L : ℝ := ‖Lmap‖ ^ 2 / γ + 1
  have hgφ := hasGradientAt_neg_subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv
  have hgrad_eq : gradient φ = gφ := funext fun lam ↦ (hgφ lam).gradient
  have hsmooth : IsBetaSmooth L φ := isBetaSmooth_iff.mpr
    ⟨by positivity, fun lam ↦ (hgφ lam).differentiableAt, fun lam₁ lam₂ ↦ by
      rw [hgrad_eq]
      have hsub : gφ lam₁ - gφ lam₂ = -(Lmap (xm lam₁ - xm lam₂)) := by simp [gφ, Lmap]; abel
      have hxlip := subprobInnerMin_lipschitz_of_coercive A_tilde hC d hh_prop hh_lsc hh_conv
        hγ hcoerc lam₁ lam₂
      have hle_lip : ‖Lmap‖ * (‖Lmap‖ / γ * ‖lam₁ - lam₂‖) ≤ L * ‖lam₁ - lam₂‖ := by
        have h1 : ‖Lmap‖ * (‖Lmap‖ / γ * ‖lam₁ - lam₂‖) = (‖Lmap‖ ^ 2 / γ) * ‖lam₁ - lam₂‖ := by
          ring
        rw [h1]; dsimp only [L]; nlinarith [norm_nonneg (lam₁ - lam₂)]
      calc ‖gφ lam₁ - gφ lam₂‖ = ‖Lmap (xm lam₁ - xm lam₂)‖ := by rw [hsub, norm_neg]
        _ ≤ ‖Lmap‖ * ((‖Lmap‖ / γ) * ‖lam₁ - lam₂‖) :=
            (Lmap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxlip (norm_nonneg _))
        _ ≤ L * ‖lam₁ - lam₂‖ := hle_lip⟩
  have hhl := hsmooth.hasLipschitzGrad; rw [hgrad_eq] at hhl
  exact ⟨L, by positivity, hsmooth, hhl⟩

/-- Existence of a maximizer `λ^\star ∈ Δ_M` of `subprobDualFunc` for `0 < M`. -/
theorem exists_isMaxOn_subprobDualFunc (hM : 0 < M) :
    ∃ lamStar ∈ subprobDualSimplex M,
      IsMaxOn (subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv)
        (subprobDualSimplex M) lamStar :=
  (isCompact_subprobDualSimplex M).exists_isMaxOn (subprobDualSimplex_nonempty hM) fun lam _ ↦
    (hasGradientAt_subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv
      lam).continuousAt.continuousWithinAt

/-- Weak duality `g(λ) ≤ subprobPrimalObj(x)` for all `λ ∈ Δ_M` and all `x ∈ ℝ^n`. -/
theorem subprobDualFunc_le_subprobPrimalObj (hM : 0 < M) {lam : EuclideanSpace ℝ (Fin M)}
    (hlam : lam ∈ subprobDualSimplex M) (x : EuclideanSpace ℝ (Fin n)) :
    ((subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam : ℝ) : EReal) ≤
      subprobPrimalObj A_tilde b_tilde hM C d h x := by
  rcases eq_or_ne (h x) ⊤ with htop | hx_top
  · rw [subprobPrimalObj_apply, htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · rw [mem_subprobDualSimplex_iff] at hlam
    let sx : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
      fun i : Fin M ↦ (A_tilde.toEuclideanLin x).ofLp i + b_tilde.ofLp i
    have hcomb : ⟪lam, A_tilde.toEuclideanLin x⟫ + ⟪b_tilde, lam⟫ ≤ sx := by
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
      calc ∑ i : Fin M,
            ((A_tilde.toEuclideanLin x).ofLp i * lam.ofLp i + lam.ofLp i * b_tilde.ofLp i)
          = ∑ i : Fin M, lam.ofLp i * ((A_tilde.toEuclideanLin x).ofLp i + b_tilde.ofLp i) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ i : Fin M, lam.ofLp i * sx := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup'
                (fun j : Fin M ↦ (A_tilde.toEuclideanLin x).ofLp j + b_tilde.ofLp j)
                (Finset.mem_univ i)) (hlam.2 i)
        _ = sx := by rw [← Finset.sum_mul, hlam.1, one_mul]
    have hle := subprobDualFunc_le_at_ne_top A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lam hx_top
    rw [subprobPrimalObj_apply, ← EReal.coe_toReal hx_top (hh_prop.ne_bot x), ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    dsimp only [sx] at hcomb; linarith

/-- **Lemma 2.1**: Strong Lagrange duality and unique primal
recovery for `\eqref{eq:simplified_primal_prob}` from any maximizer `lamStar ∈ Δ_M`. -/
theorem lem_subproblem_dual (hM : 0 < M) {lamStar : EuclideanSpace ℝ (Fin M)}
    (hlamStar : lamStar ∈ subprobDualSimplex M)
    (hmax : IsMaxOn (subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv)
      (subprobDualSimplex M) lamStar) :
    ((subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lamStar : ℝ) : EReal) =
        (⨅ x, subprobPrimalObj A_tilde b_tilde hM C d h x) ∧
      IsMinOn (subprobPrimalObj A_tilde b_tilde hM C d h) Set.univ
        (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lamStar) ∧
      ∀ x, IsMinOn (subprobPrimalObj A_tilde b_tilde hM C d h) Set.univ x ↔
        x = subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lamStar := by
  let g := subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv
  let xm := subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv
  let xStar := xm lamStar
  have hxStar_top := h_subprobInnerMin_ne_top A_tilde hC d hh_prop hh_lsc hh_conv lamStar
  have hfderiv_φ :
      HasFDerivAt (-subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv)
        (innerSL ℝ (-(A_tilde.toEuclideanLin (xm lamStar) + b_tilde))) lamStar := by
    have hg := (hasGradientAt_subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv
      lamStar).hasFDerivAt.neg
    rwa [← map_neg, show (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin M))
      (-(A_tilde.toEuclideanLin (xm lamStar) + b_tilde)) :
      EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) =
      innerSL ℝ (-(A_tilde.toEuclideanLin (xm lamStar) + b_tilde)) by ext; simp] at hg
  have hvi := (TauCeti.isMinOn_iff_forall_inner_grad_nonneg
    (g := fun μ ↦ -(A_tilde.toEuclideanLin (xm μ) + b_tilde)) (convex_subprobDualSimplex M)
    (concaveOn_subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv).neg hlamStar
    hfderiv_φ).mp (fun μ hμ ↦ neg_le_neg (hmax hμ))
  let s (z : EuclideanSpace ℝ (Fin n)) : ℝ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
    fun i : Fin M ↦ (A_tilde.toEuclideanLin z).ofLp i + b_tilde.ofLp i
  have hs_le : s xStar ≤ ⟪lamStar, A_tilde.toEuclideanLin xStar⟫ + ⟪b_tilde, lamStar⟫ := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hi := hvi (WithLp.toLp 2 (Pi.single i (1 : ℝ))) (single_mem_subprobDualSimplex i)
    have heval : ⟪A_tilde.toEuclideanLin xStar + b_tilde, WithLp.toLp 2 (Pi.single i (1 : ℝ))⟫ =
        (A_tilde.toEuclideanLin xStar).ofLp i + b_tilde.ofLp i := by simp [PiLp.inner_apply]
    change 0 ≤ ⟪-(A_tilde.toEuclideanLin xStar + b_tilde), _⟫ at hi
    rw [inner_neg_left, inner_sub_right, heval, inner_add_left,
      real_inner_comm lamStar (A_tilde.toEuclideanLin xStar)] at hi; linarith
  have hgap_eq : ((g lamStar : ℝ) : EReal) = subprobPrimalObj A_tilde b_tilde hM C d h xStar := by
    refine le_antisymm (subprobDualFunc_le_subprobPrimalObj A_tilde b_tilde hC d hh_prop hh_lsc
      hh_conv hM hlamStar xStar) ?_
    rw [subprobPrimalObj_apply, ← EReal.coe_toReal hxStar_top (hh_prop.ne_bot xStar),
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hg_eq := subprobDualFunc_eq_at A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lamStar
    change g lamStar = _ at hg_eq; dsimp only [s] at hs_le; linarith
  have hxStar_min : IsMinOn (subprobPrimalObj A_tilde b_tilde hM C d h) Set.univ xStar :=
    isMinOn_univ_iff.mpr fun x ↦ hgap_eq ▸ subprobDualFunc_le_subprobPrimalObj A_tilde b_tilde hC d
      hh_prop hh_lsc hh_conv hM hlamStar x
  refine ⟨hgap_eq.trans (le_antisymm (le_iInf (isMinOn_univ_iff.mp hxStar_min)) (iInf_le _ xStar)),
    hxStar_min, fun x ↦ ⟨fun hxmin ↦ ?_, fun hEq ↦ hEq ▸ hxStar_min⟩⟩
  obtain ⟨γ, hγ, hcoerc⟩ := exists_pos_coercive_of_posDef hC
  let q (z : EuclideanSpace ℝ (Fin n)) : ℝ := 1 / 2 * ⟪z, C.toEuclideanLin z⟫ + ⟪d, z⟫
  let Φ : EuclideanSpace ℝ (Fin n) → EReal := TauCeti.erealCompositeObj s h
  have hs_conv : ConvexOn ℝ Set.univ s := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ Finset.sup'_le _ _ fun i _ ↦ ?_⟩
    simp only [smul_eq_mul, map_add, map_smul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply]
    have hu := Finset.le_sup' (fun j : Fin M ↦ (A_tilde.toEuclideanLin u).ofLp j + b_tilde.ofLp j)
      (Finset.mem_univ i)
    have hv := Finset.le_sup' (fun j : Fin M ↦ (A_tilde.toEuclideanLin v).ofLp j + b_tilde.ofLp j)
      (Finset.mem_univ i)
    have hbb : b_tilde.ofLp i = (a + b) * b_tilde.ofLp i := by rw [hab, one_mul]
    nlinarith
  have hobj_eq : subprobPrimalObj A_tilde b_tilde hM C d h = fun z ↦ (q z : EReal) + Φ z := by
    ext z; rw [subprobPrimalObj_apply]; dsimp only [q, Φ, s]
    rw [TauCeti.erealCompositeObj_def, ← ereal_coe_add_assoc]; congr 2; ring
  have hΦ_xStar : Φ xStar ≠ ⊤ := mt TauCeti.erealCompositeObj_eq_top_iff.mp hxStar_top
  have h0 : subprobPrimalObj A_tilde b_tilde hM C d h x ≤
      subprobPrimalObj A_tilde b_tilde hM C d h xStar := isMinOn_univ_iff.mp hxmin xStar
  rw [hobj_eq] at h0
  have hΦ_x : Φ x ≠ ⊤ := ne_top_of_coe_add_le hΦ_xStar h0
  exact (strongConvexOn_toReal_add (TauCeti.erealCompositeObj_ne_bot hh_prop.ne_bot)
    (convex_epigraph_erealCompositeObj hs_conv hh_prop.ne_bot hh_conv)
    (strongConvexOn_half_quad hC hcoerc d)).eq_of_isMinOn hγ hΦ_x hΦ_xStar
    (isMinOn_toReal_of_isMinOn (TauCeti.erealCompositeObj_ne_bot hh_prop.ne_bot) hΦ_x
      (hobj_eq ▸ hxmin))
    (isMinOn_toReal_of_isMinOn (TauCeti.erealCompositeObj_ne_bot hh_prop.ne_bot) hΦ_xStar
      (hobj_eq ▸ hxStar_min))
end DualFunc

end InnerMinAndStrongDuality

/-! ### 4. Isotropic proximal formula, errata counterexamples, and non-vacuity witness -/

section ProximalAndCounterexamples

variable {M n : ℕ}

/-- Closed-form isotropic evaluation `x_λ = prox_{h / c_p}(-(d + A_tildeᵀ λ) / c_p)` when
`C = c_p • 1` (`0 < c_p`), correcting the stray `+ \tilde{b}` in `main.tex` line 609. -/
theorem subprobInnerMin_smul_one_eq_proximalMap (A_tilde : Matrix (Fin M) (Fin n) ℝ) {c_p : ℝ}
    (hcp : 0 < c_p) {hC : (c_p • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef}
    (d : EuclideanSpace ℝ (Fin n)) {h : EuclideanSpace ℝ (Fin n) → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_lsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | h p.1 ≤ (p.2 : EReal)})
    (lam : EuclideanSpace ℝ (Fin M)) :
    subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam =
      TauCeti.proximalMap h ⟨c_p⁻¹, inv_nonneg.mpr hcp.le⟩
        (-c_p⁻¹ • (d + A_tildeᵀ.toEuclideanLin lam)) := by
  let τ : ℝ≥0 := ⟨c_p⁻¹, inv_nonneg.mpr hcp.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.mp (inv_pos.mpr hcp)
  let u : EuclideanSpace ℝ (Fin n) := -c_p⁻¹ • (d + A_tildeᵀ.toEuclideanLin lam)
  obtain ⟨_, hp_mem, _⟩ :=
    TauCeti.existsUnique_mem_moreauYosidaResolvent hh_prop hh_conv hh_lsc hτ u
  have hprox_mem := (TauCeti.mem_moreauYosidaResolvent_iff_isMinOn).mp
    (TauCeti.proximalMap_mem_of_nonempty ⟨_, hp_mem⟩)
  have hrewrite (x : EuclideanSpace ℝ (Fin n)) :
      h x + (((edist u x ^ 2 / (2 * (τ : ENNReal)) : ENNReal)) : EReal) =
        subprobInnerObj A_tilde (c_p • (1 : Matrix (Fin n) (Fin n) ℝ)) d h lam x +
          ((c_p / 2 * ‖u‖ ^ 2 : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ u x, dist_eq_norm, norm_sub_rev]
    have htau : ‖x - u‖ ^ 2 / (2 * (τ : ℝ)) = c_p / 2 * ‖x - u‖ ^ 2 := by
      change ‖x - u‖ ^ 2 / (2 * c_p⁻¹) = c_p / 2 * ‖x - u‖ ^ 2; field_simp [hcp.ne']
    have hquad : c_p / 2 * ‖x - u‖ ^ 2 =
        (1 / 2 * ⟪x, (c_p • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x⟫ +
          ⟪d, x⟫ + ⟪lam, A_tilde.toEuclideanLin x⟫) + c_p / 2 * ‖u‖ ^ 2 := by
      dsimp only [u]
      rw [norm_sub_sq_real, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
        real_inner_smul_right x (d + A_tildeᵀ.toEuclideanLin lam) (-c_p⁻¹),
        real_inner_smul_right x x c_p, real_inner_self_eq_norm_sq, inner_add_right,
        real_inner_comm x d, inner_toEuclideanLin_transpose,
        real_inner_comm (A_tilde.toEuclideanLin x) lam]
      field_simp [hcp.ne']; ring
    rw [htau, hquad, add_comm (h x), ereal_coe_add_right_comm, subprobInnerObj_apply]
  simp_rw [hrewrite] at hprox_mem
  exact (subprobInnerMin_eq_iff A_tilde hC d hh_prop hh_lsc hh_conv lam _).mpr
    (isMinOn_univ_iff.mpr fun z ↦ (ereal_add_coe_le_iff _).mp (hprox_mem (mem_univ z)))

private lemma convex_epigraph_zero_ereal :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | ((0 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  convert (convexOn_const (0 : ℝ)
    (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1)))).convex_epigraph using 1
  ext ⟨_, r⟩; simp

/-- **Errata counterexample 1 (`main.tex` line 603)**: concrete `M = m = n = 1` instance where
`∇g(λ) = A_tilde x_λ + b_tilde ≠ A_tilde x_λ + b`. -/
theorem exists_counterexample_subprobDual_grad_untilde_b :
    ∃ (A_tilde C : Matrix (Fin 1) (Fin 1) ℝ) (hC : C.PosDef)
      (b_tilde b d lam : EuclideanSpace ℝ (Fin 1)) (h : EuclideanSpace ℝ (Fin 1) → EReal)
      (hh_prop : TauCeti.IsProper h) (hh_lsc : LowerSemicontinuous h)
      (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | h p.1 ≤ (p.2 : EReal)}),
      lam ∈ subprobDualSimplex 1 ∧
      gradient (subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv) lam =
        A_tilde.toEuclideanLin (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam) +
          b_tilde ∧
      gradient (subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv) lam ≠
        A_tilde.toEuclideanLin (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lam) + b := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  refine ⟨0, 1, Matrix.PosDef.one, e₁, 0, 0, e₁, fun _ ↦ ((0 : ℝ) : EReal), TauCeti.isProper_coe _,
    continuous_const.lowerSemicontinuous, convex_epigraph_zero_ereal,
    single_mem_subprobDualSimplex 0, gradient_subprobDualFunc _ _ _ _ _ _ _ _, ?_⟩
  rw [gradient_subprobDualFunc]; intro hEq
  have h1 : e₁.ofLp 0 = 0 := by rw [show e₁ = 0 by simpa using hEq]; rfl
  simp [e₁] at h1

/-- **Errata counterexample 2 (`main.tex` line 609)**: concrete `M = n = 1` instance where adding
`+ b_tilde` to `prox_{h / c_p}(-(d + A_tildeᵀ λ) / c_p)` fails to equal `subprobInnerMin`. -/
theorem exists_counterexample_subprobInnerMin_add_btilde :
    ∃ (A_tilde : Matrix (Fin 1) (Fin 1) ℝ) (c_p : ℝ) (hcp : 0 < c_p)
      (b_tilde d lam : EuclideanSpace ℝ (Fin 1)) (h : EuclideanSpace ℝ (Fin 1) → EReal)
      (hh_prop : TauCeti.IsProper h) (hh_lsc : LowerSemicontinuous h)
      (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 1) × ℝ | h p.1 ≤ (p.2 : EReal)}),
      lam ∈ subprobDualSimplex 1 ∧
      subprobInnerMin A_tilde (posDef_smul_one hcp) d hh_prop hh_lsc hh_conv lam ≠
        TauCeti.proximalMap h ⟨c_p⁻¹, inv_nonneg.mpr hcp.le⟩
          (-c_p⁻¹ • (d + A_tildeᵀ.toEuclideanLin lam)) + b_tilde := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  refine ⟨0, 1, zero_lt_one, e₁, 0, e₁, fun _ ↦ ((0 : ℝ) : EReal), TauCeti.isProper_coe _,
    continuous_const.lowerSemicontinuous, convex_epigraph_zero_ereal,
    single_mem_subprobDualSimplex 0, ?_⟩
  rw [subprobInnerMin_smul_one_eq_proximalMap 0 zero_lt_one 0 _ _ _ e₁]; intro hEq
  have h1 : e₁.ofLp 0 = 0 := by rw [add_eq_left.mp hEq.symm]; rfl
  simp [e₁] at h1

/-- Non-vacuity witness on `M = 2, n = 2` jointly satisfying all hypotheses and conclusions of
`lem_subproblem_dual` with nontrivial `A_tilde ≠ 0`, `b_tilde ≠ 0`, `d ≠ 0`, and `h ≠ 0`. -/
theorem exists_nontrivial_subproblem_dual_witness :
    ∃ (A_tilde C : Matrix (Fin 2) (Fin 2) ℝ) (hC : C.PosDef)
      (b_tilde d lamStar : EuclideanSpace ℝ (Fin 2)) (h : EuclideanSpace ℝ (Fin 2) → EReal)
      (hh_prop : TauCeti.IsProper h) (hh_lsc : LowerSemicontinuous h)
      (hh_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | h p.1 ≤ (p.2 : EReal)}),
      A_tilde ≠ 0 ∧ b_tilde ≠ 0 ∧ d ≠ 0 ∧ h ≠ 0 ∧ lamStar ∈ subprobDualSimplex 2 ∧
      IsMaxOn (subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv)
        (subprobDualSimplex 2) lamStar ∧
      ((subprobDualFunc A_tilde b_tilde hC d hh_prop hh_lsc hh_conv lamStar : ℝ) : EReal) =
        (⨅ x, subprobPrimalObj A_tilde b_tilde Nat.zero_lt_two C d h x) ∧
      IsMinOn (subprobPrimalObj A_tilde b_tilde Nat.zero_lt_two C d h) Set.univ
        (subprobInnerMin A_tilde hC d hh_prop hh_lsc hh_conv lamStar) := by
  let A_tilde : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b_tilde : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 1 (1 : ℝ))
  let h : EuclideanSpace ℝ (Fin 2) → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
  have hC : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hh_prop : TauCeti.IsProper h := TauCeti.isProper_half_norm_sq
  have hh_lsc : LowerSemicontinuous h := TauCeti.lowerSemicontinuous_half_norm_sq
  have hh_conv := TauCeti.convex_epigraph_half_norm_sq (H := EuclideanSpace ℝ (Fin 2))
  obtain ⟨lamStar, hlamStar, hmax⟩ := exists_isMaxOn_subprobDualFunc A_tilde b_tilde hC d
    hh_prop hh_lsc hh_conv Nat.zero_lt_two
  obtain ⟨hstrong, hmin, -⟩ := lem_subproblem_dual A_tilde b_tilde hC d hh_prop hh_lsc hh_conv
    Nat.zero_lt_two hlamStar hmax
  refine ⟨A_tilde, 1, hC, b_tilde, d, lamStar, h, hh_prop, hh_lsc, hh_conv,
    fun h0 ↦ by have := congrArg (fun M ↦ M 0 0) h0; simp [A_tilde] at this,
    fun h0 ↦ by have := congrArg (fun v ↦ v.ofLp 0) h0; simp [b_tilde] at this,
    fun h0 ↦ by have := congrArg (fun v ↦ v.ofLp 1) h0; simp [d] at this,
    fun h0 ↦ by
      have hv := congrFun h0 b_tilde
      have hn : ‖b_tilde‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [b_tilde]
      simp [h, hn] at hv,
    hlamStar, hmax, hstrong, hmin⟩

end ProximalAndCounterexamples

end Papers.arxiv_2511_14069
