module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qichao Cao, Shangzhi Zeng, Jin Zhang, "A
   Single-Loop Gradient Algorithm for Pessimistic Bilevel Optimization via Smooth
   Approximation", arXiv:2509.26240, https://arxiv.org/abs/2509.26240. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26240.SmoothApprox

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Single-Loop Pessimistic Bilevel Algorithm (SiPBA) and Auxiliary Descent Estimates

Formalization of the Single-loop Pessimistic Bilevel Algorithm (SiPBA) and its auxiliary
contraction, sensitivity, tracking-error, and smooth-value descent estimates on real Hilbert
spaces from Cao, Zeng, and Zhang (`arXiv:2509.26240`), proved under standard Lean axioms.

## Main declarations

- `sipbaDirY`, `sipbaDirZ`, `sipbaDirX`, `sipbaNextY`, `sipbaNextZ`, `sipbaNextU`, `sipbaNextX`,
  `sipbaNextU_eq_metricProj`, `sipbaSeq`, `IsSipbaSeq`: Search directions, projected updates, and
  trajectory API.
- `norm_sipbaNextU_sub_uStar_sq_le_quad`, `norm_sipbaNextU_sub_uStar_sq_le`,
  `norm_sipbaU_sub_uStar_sq_le`: One-step inner saddle-point contraction.
- `saddleBoundMy`, `saddleBoundMf`, `saddleBoundMgradF`, `norm_uStar_param_sub_le`,
  `norm_uStar_succ_sub_le`: Supremum constants `(M_y, M_f, M_{∇f})` and parameter-shift
  sensitivity of `u*_k(x)`.
- `sipba_tracking_error_step`, `smoothPhi_succ_sub_le`, `sipba_value_step`,
  `exists_lowerBound_smoothPhi`: Tracking-error recursion, parameter-shift bound on `φ_{k+1} - φ_k`,
  smoothed value descent, and uniform lower bound.
-/

@[expose] public section

namespace Papers.arxiv_2509_26240

open Set Filter Topology Optimization GameTheory
open scoped InnerProductSpace

section Directions
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Inner `y`-ascent search direction `∇_y F(x, y) - ρ ∇_y f(x, y) - σ z` of SiPBA. -/
noncomputable def sipbaDirY (F f : E₁ → E₂ → ℝ) (ρ σ : ℝ) (x : E₁) (y z : E₂) : E₂ :=
  gradY F x y - ρ • gradY f x y - σ • z
theorem sipbaDirY_def (F f : E₁ → E₂ → ℝ) (ρ σ : ℝ) (x : E₁) (y z : E₂) :
    sipbaDirY F f ρ σ x y z = gradY F x y - ρ • gradY f x y - σ • z := rfl
/-- Inner `z`-descent search direction `ρ ∇_y f(x, z) + σ (z - y)` of SiPBA. -/
noncomputable def sipbaDirZ (f : E₁ → E₂ → ℝ) (ρ σ : ℝ) (x : E₁) (y z : E₂) : E₂ :=
  ρ • gradY f x z + σ • (z - y)
theorem sipbaDirZ_def (f : E₁ → E₂ → ℝ) (ρ σ : ℝ) (x : E₁) (y z : E₂) :
    sipbaDirZ f ρ σ x y z = ρ • gradY f x z + σ • (z - y) := rfl
/-- The first component of `saddleOp` equals `-sipbaDirY`. -/
theorem saddleOp_fst_eq_neg_sipbaDirY (F f : E₁ → E₂ → ℝ) (ρ σ : ℝ) (x : E₁)
    (u : WithLp 2 (E₂ × E₂)) : (saddleOp F f ρ σ x u).fst = -sipbaDirY F f ρ σ x u.fst u.snd := by
  rw [saddleOp_fst, sipbaDirY_def]; abel
/-- The second component of `saddleOp` equals `sipbaDirZ`. -/
theorem saddleOp_snd_eq_sipbaDirZ (F f : E₁ → E₂ → ℝ) (ρ σ : ℝ) (x : E₁)
    (u : WithLp 2 (E₂ × E₂)) : (saddleOp F f ρ σ x u).snd = sipbaDirZ f ρ σ x u.fst u.snd := by
  rw [saddleOp_snd, sipbaDirZ_def]

/-- Single projected gradient ascent step `Proj_Y(y + β d_y)` for `y`. -/
noncomputable def sipbaNextY (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (β ρ σ : ℝ) (x : E₁) (y z : E₂) :
    E₂ := Optimization.metricProj Y (y + β • sipbaDirY F f ρ σ x y z)
theorem sipbaNextY_def (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (β ρ σ : ℝ) (x : E₁) (y z : E₂) :
    sipbaNextY Y F f β ρ σ x y z = Optimization.metricProj Y (y + β • sipbaDirY F f ρ σ x y z) :=
  rfl
/-- Single projected gradient descent step `Proj_Y(z - β d_z)` for `z`. -/
noncomputable def sipbaNextZ (Y : Set E₂) (f : E₁ → E₂ → ℝ) (β ρ σ : ℝ) (x : E₁) (y z : E₂) :
    E₂ := Optimization.metricProj Y (z - β • sipbaDirZ f ρ σ x y z)
theorem sipbaNextZ_def (Y : Set E₂) (f : E₁ → E₂ → ℝ) (β ρ σ : ℝ) (x : E₁) (y z : E₂) :
    sipbaNextZ Y f β ρ σ x y z = Optimization.metricProj Y (z - β • sipbaDirZ f ρ σ x y z) := rfl
/-- Joint `(y, z)` one-step update `(sipbaNextY, sipbaNextZ)` in `WithLp 2 (E₂ × E₂)`. -/
noncomputable def sipbaNextU (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (β ρ σ : ℝ) (x : E₁)
    (u : WithLp 2 (E₂ × E₂)) : WithLp 2 (E₂ × E₂) :=
  WithLp.toLp 2 (sipbaNextY Y F f β ρ σ x u.fst u.snd, sipbaNextZ Y f β ρ σ x u.fst u.snd)
theorem sipbaNextU_def (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (β ρ σ : ℝ) (x : E₁)
    (u : WithLp 2 (E₂ × E₂)) : sipbaNextU Y F f β ρ σ x u = WithLp.toLp 2
      (sipbaNextY Y F f β ρ σ x u.fst u.snd, sipbaNextZ Y f β ρ σ x u.fst u.snd) := rfl
@[simp] theorem sipbaNextU_fst (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (β ρ σ : ℝ) (x : E₁)
    (u : WithLp 2 (E₂ × E₂)) :
    (sipbaNextU Y F f β ρ σ x u).fst = sipbaNextY Y F f β ρ σ x u.fst u.snd := rfl
@[simp] theorem sipbaNextU_snd (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (β ρ σ : ℝ) (x : E₁)
    (u : WithLp 2 (E₂ × E₂)) :
    (sipbaNextU Y F f β ρ σ x u).snd = sipbaNextZ Y f β ρ σ x u.fst u.snd := rfl

/-- Product metric-projection identity `u⁺ = Proj_{Y × Y}(u - β T_{ρ,σ}(x, u))`. -/
theorem sipbaNextU_eq_metricProj {Y : Set E₂} (hY_ne : Y.Nonempty) (hY_cl : IsClosed Y)
    (hY_conv : Convex ℝ Y) (F f : E₁ → E₂ → ℝ) (β ρ σ : ℝ) (x : E₁) (u : WithLp 2 (E₂ × E₂)) :
    sipbaNextU Y F f β ρ σ x u =
      Optimization.metricProj (prodSetLp Y Y) (u - β • saddleOp F f ρ σ x u) := by
  rw [Optimization.metricProj_eq_hilbertProjection (nonempty_prodSetLp hY_ne hY_ne)
      (isClosed_prodSetLp hY_cl hY_cl) (convex_prodSetLp hY_conv hY_conv),
    Optimization.hilbertProjection_prodSetLp hY_ne hY_cl.isComplete hY_conv
      hY_ne hY_cl.isComplete hY_conv,
    ← Optimization.metricProj_eq_hilbertProjection hY_ne hY_cl hY_conv,
    ← Optimization.metricProj_eq_hilbertProjection hY_ne hY_cl hY_conv,
    sipbaNextU_def, sipbaNextY_def, sipbaNextZ_def]
  have h1 : (u - β • saddleOp F f ρ σ x u).fst = u.fst + β • sipbaDirY F f ρ σ x u.fst u.snd := by
    change u.fst - β • (saddleOp F f ρ σ x u).fst = _
    rw [saddleOp_fst_eq_neg_sipbaDirY, smul_neg, sub_neg_eq_add]
  have h2 : (u - β • saddleOp F f ρ σ x u).snd = u.snd - β • sipbaDirZ f ρ σ x u.fst u.snd := by
    change u.snd - β • (saddleOp F f ρ σ x u).snd = _; rw [saddleOp_snd_eq_sipbaDirZ]
  rw [h1, h2]
end Directions

section UpperAndTrajectory
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- Upper-level inexact gradient direction `∇_x F(x, y⁺) - ρ (∇_x f(x, y⁺) - ∇_x f(x, z⁺))`. -/
noncomputable def sipbaDirX (F f : E₁ → E₂ → ℝ) (ρ : ℝ) (x : E₁) (yNext zNext : E₂) : E₁ :=
  gradX F x yNext - ρ • (gradX f x yNext - gradX f x zNext)
theorem sipbaDirX_def (F f : E₁ → E₂ → ℝ) (ρ : ℝ) (x : E₁) (yNext zNext : E₂) :
    sipbaDirX F f ρ x yNext zNext = gradX F x yNext - ρ • (gradX f x yNext - gradX f x zNext) :=
  rfl
/-- Expanded form `∇_x F(x, y⁺) - ρ ∇_x f(x, y⁺) + ρ ∇_x f(x, z⁺)` of `sipbaDirX`. -/
theorem sipbaDirX_eq_sub_add (F f : E₁ → E₂ → ℝ) (ρ : ℝ) (x : E₁) (yNext zNext : E₂) :
    sipbaDirX F f ρ x yNext zNext = gradX F x yNext - ρ • gradX f x yNext + ρ • gradX f x zNext :=
  by rw [sipbaDirX_def]; module
/-- Single projected gradient descent step `Proj_X(x - α d_x)` for `x`. -/
noncomputable def sipbaNextX (X : Set E₁) (F f : E₁ → E₂ → ℝ) (α ρ : ℝ) (x : E₁)
    (yNext zNext : E₂) : E₁ := Optimization.metricProj X (x - α • sipbaDirX F f ρ x yNext zNext)
theorem sipbaNextX_def (X : Set E₁) (F f : E₁ → E₂ → ℝ) (α ρ : ℝ) (x : E₁) (yNext zNext : E₂) :
    sipbaNextX X F f α ρ x yNext zNext =
      Optimization.metricProj X (x - α • sipbaDirX F f ρ x yNext zNext) := rfl

variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

omit [CompleteSpace E₂] in
/-- Evaluating `sipbaDirX` at `(y*_{ρ,σ}(x), z*_{ρ,σ}(x))` recovers `gradSmoothPhi`. -/
theorem sipbaDirX_yStar_zStar_eq_gradSmoothPhi (F f : E₁ → E₂ → ℝ) (Y : Set E₂) (ρ σ : ℝ)
    (x : E₁) :
    sipbaDirX F f ρ x (yStar F f Y ρ σ x) (zStar F f Y ρ σ x) = gradSmoothPhi F f Y ρ σ x := by
  rw [sipbaDirX_eq_sub_add, gradSmoothPhi_def]
/-- `L²`-product tracking-error bound between `gradSmoothPhi` and `sipbaDirX`. -/
theorem norm_gradSmoothPhi_sub_sipbaDirX_le {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ}
    {L_F L_f μ ρ σ : ℝ} (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) {y z : E₂} (hy : y ∈ Y) (hz : z ∈ Y) :
    ‖gradSmoothPhi F f Y ρ σ x - sipbaDirX F f ρ x y z‖ ≤
      (L_F + 2 * ρ * L_f) * ‖WithLp.toLp 2 (y, z) - uStar F f Y ρ σ x‖ := by
  have hb := norm_gradRegPsiX_sub_le hF hf hρ.le hx hx
    (yStar_mem hY_cl hY_conv hF hf hρ hσ hx) hy (zStar_mem hY_cl hY_conv hF hf hρ hσ hx) hz
  rw [sub_self, norm_zero, zero_add, zero_add, norm_sub_rev (yStar F f Y ρ σ x) y,
    norm_sub_rev (zStar F f Y ρ σ x) z, ← gradSmoothPhi_def, ← sipbaDirX_eq_sub_add] at hb
  have hy_le := norm_fst_le_norm_lp (WithLp.toLp 2 (y, z) - uStar F f Y ρ σ x)
  have hz_le := norm_snd_le_norm_lp (WithLp.toLp 2 (y, z) - uStar F f Y ρ σ x)
  change ‖y - yStar F f Y ρ σ x‖ ≤ _ at hy_le; change ‖z - zStar F f Y ρ σ x‖ ≤ _ at hz_le
  nlinarith [hF.L_nonneg, hf.L_nonneg, hρ.le, mul_nonneg hρ.le hf.L_nonneg]

section SipbaSeqApi
variable (X : Set E₁) (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (α β ρ σ : ℕ → ℝ) (x₀ : E₁) (y₀ z₀ : E₂)
/-- Recursive iterate sequence `(x^k, y^k, z^k)` generated by SiPBA from `(x₀, y₀, z₀)`. -/
noncomputable def sipbaSeq : ℕ → E₁ × E₂ × E₂
  | 0 => (x₀, y₀, z₀)
  | k + 1 =>
    let cur := sipbaSeq k
    let yNext := sipbaNextY Y F f (β k) (ρ k) (σ k) cur.1 cur.2.1 cur.2.2
    let zNext := sipbaNextZ Y f (β k) (ρ k) (σ k) cur.1 cur.2.1 cur.2.2
    (sipbaNextX X F f (α k) (ρ k) cur.1 yNext zNext, yNext, zNext)
@[simp] theorem sipbaSeq_zero : sipbaSeq X Y F f α β ρ σ x₀ y₀ z₀ 0 = (x₀, y₀, z₀) := rfl
@[simp] theorem sipbaSeq_succ (k : ℕ) : sipbaSeq X Y F f α β ρ σ x₀ y₀ z₀ (k + 1) =
    let cur := sipbaSeq X Y F f α β ρ σ x₀ y₀ z₀ k
    let yNext := sipbaNextY Y F f (β k) (ρ k) (σ k) cur.1 cur.2.1 cur.2.2
    let zNext := sipbaNextZ Y f (β k) (ρ k) (σ k) cur.1 cur.2.1 cur.2.2
    (sipbaNextX X F f (α k) (ρ k) cur.1 yNext zNext, yNext, zNext) := rfl
/-- Upper-level `x^k` iterate sequence of `sipbaSeq`. -/
noncomputable def sipbaX (k : ℕ) : E₁ := (sipbaSeq X Y F f α β ρ σ x₀ y₀ z₀ k).1
/-- Inner `y^k` iterate sequence of `sipbaSeq`. -/
noncomputable def sipbaY (k : ℕ) : E₂ := (sipbaSeq X Y F f α β ρ σ x₀ y₀ z₀ k).2.1
/-- Inner `z^k` iterate sequence of `sipbaSeq`. -/
noncomputable def sipbaZ (k : ℕ) : E₂ := (sipbaSeq X Y F f α β ρ σ x₀ y₀ z₀ k).2.2
/-- Joint `L²` inner iterate `u^k = (y^k, z^k)` of `sipbaSeq`. -/
noncomputable def sipbaU (k : ℕ) : WithLp 2 (E₂ × E₂) :=
  WithLp.toLp 2 (sipbaY X Y F f α β ρ σ x₀ y₀ z₀ k, sipbaZ X Y F f α β ρ σ x₀ y₀ z₀ k)
theorem sipbaX_def (k : ℕ) :
    sipbaX X Y F f α β ρ σ x₀ y₀ z₀ k = (sipbaSeq X Y F f α β ρ σ x₀ y₀ z₀ k).1 := rfl
theorem sipbaY_def (k : ℕ) :
    sipbaY X Y F f α β ρ σ x₀ y₀ z₀ k = (sipbaSeq X Y F f α β ρ σ x₀ y₀ z₀ k).2.1 := rfl
theorem sipbaZ_def (k : ℕ) :
    sipbaZ X Y F f α β ρ σ x₀ y₀ z₀ k = (sipbaSeq X Y F f α β ρ σ x₀ y₀ z₀ k).2.2 := rfl
theorem sipbaU_def (k : ℕ) : sipbaU X Y F f α β ρ σ x₀ y₀ z₀ k =
    WithLp.toLp 2 (sipbaY X Y F f α β ρ σ x₀ y₀ z₀ k, sipbaZ X Y F f α β ρ σ x₀ y₀ z₀ k) := rfl
@[simp] theorem sipbaX_zero : sipbaX X Y F f α β ρ σ x₀ y₀ z₀ 0 = x₀ := rfl
@[simp] theorem sipbaY_zero : sipbaY X Y F f α β ρ σ x₀ y₀ z₀ 0 = y₀ := rfl
@[simp] theorem sipbaZ_zero : sipbaZ X Y F f α β ρ σ x₀ y₀ z₀ 0 = z₀ := rfl
@[simp] theorem sipbaU_zero : sipbaU X Y F f α β ρ σ x₀ y₀ z₀ 0 = WithLp.toLp 2 (y₀, z₀) := rfl
@[simp] theorem sipbaY_succ (k : ℕ) : sipbaY X Y F f α β ρ σ x₀ y₀ z₀ (k + 1) =
    sipbaNextY Y F f (β k) (ρ k) (σ k) (sipbaX X Y F f α β ρ σ x₀ y₀ z₀ k)
      (sipbaY X Y F f α β ρ σ x₀ y₀ z₀ k) (sipbaZ X Y F f α β ρ σ x₀ y₀ z₀ k) := rfl
@[simp] theorem sipbaZ_succ (k : ℕ) : sipbaZ X Y F f α β ρ σ x₀ y₀ z₀ (k + 1) =
    sipbaNextZ Y f (β k) (ρ k) (σ k) (sipbaX X Y F f α β ρ σ x₀ y₀ z₀ k)
      (sipbaY X Y F f α β ρ σ x₀ y₀ z₀ k) (sipbaZ X Y F f α β ρ σ x₀ y₀ z₀ k) := rfl
@[simp] theorem sipbaU_succ (k : ℕ) : sipbaU X Y F f α β ρ σ x₀ y₀ z₀ (k + 1) =
    sipbaNextU Y F f (β k) (ρ k) (σ k) (sipbaX X Y F f α β ρ σ x₀ y₀ z₀ k)
      (sipbaU X Y F f α β ρ σ x₀ y₀ z₀ k) := rfl
@[simp] theorem sipbaX_succ (k : ℕ) : sipbaX X Y F f α β ρ σ x₀ y₀ z₀ (k + 1) =
    sipbaNextX X F f (α k) (ρ k) (sipbaX X Y F f α β ρ σ x₀ y₀ z₀ k)
      (sipbaY X Y F f α β ρ σ x₀ y₀ z₀ (k + 1)) (sipbaZ X Y F f α β ρ σ x₀ y₀ z₀ (k + 1)) := rfl
end SipbaSeqApi

/-- Trajectory predicate for any sequence `(x^k, y^k, z^k)` generated by SiPBA in `X × Y × Y`. -/
def IsSipbaSeq (X : Set E₁) (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (α β ρ σ : ℕ → ℝ)
    (xSeq : ℕ → E₁) (ySeq zSeq : ℕ → E₂) : Prop :=
  (xSeq 0 ∈ X ∧ ySeq 0 ∈ Y ∧ zSeq 0 ∈ Y) ∧ ∀ k : ℕ,
    ySeq (k + 1) = sipbaNextY Y F f (β k) (ρ k) (σ k) (xSeq k) (ySeq k) (zSeq k) ∧
    zSeq (k + 1) = sipbaNextZ Y f (β k) (ρ k) (σ k) (xSeq k) (ySeq k) (zSeq k) ∧
    xSeq (k + 1) = sipbaNextX X F f (α k) (ρ k) (xSeq k) (ySeq (k + 1)) (zSeq (k + 1))
theorem isSipbaSeq_def (X : Set E₁) (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (α β ρ σ : ℕ → ℝ)
    (xSeq : ℕ → E₁) (ySeq zSeq : ℕ → E₂) : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq ↔
      (xSeq 0 ∈ X ∧ ySeq 0 ∈ Y ∧ zSeq 0 ∈ Y) ∧ ∀ k : ℕ,
        ySeq (k + 1) = sipbaNextY Y F f (β k) (ρ k) (σ k) (xSeq k) (ySeq k) (zSeq k) ∧
        zSeq (k + 1) = sipbaNextZ Y f (β k) (ρ k) (σ k) (xSeq k) (ySeq k) (zSeq k) ∧
        xSeq (k + 1) =
          sipbaNextX X F f (α k) (ρ k) (xSeq k) (ySeq (k + 1)) (zSeq (k + 1)) := Iff.rfl
/-- For `(x₀, y₀, z₀) ∈ X × Y × Y`, `(sipbaX, sipbaY, sipbaZ)` satisfies `IsSipbaSeq`. -/
theorem isSipbaSeq_sipbaSeq {X : Set E₁} {Y : Set E₂} (F f : E₁ → E₂ → ℝ) (α β ρ σ : ℕ → ℝ)
    {x₀ : E₁} {y₀ z₀ : E₂} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) (hz₀ : z₀ ∈ Y) :
    IsSipbaSeq X Y F f α β ρ σ (sipbaX X Y F f α β ρ σ x₀ y₀ z₀)
      (sipbaY X Y F f α β ρ σ x₀ y₀ z₀) (sipbaZ X Y F f α β ρ σ x₀ y₀ z₀) :=
  ⟨⟨hx₀, hy₀, hz₀⟩, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
theorem IsSipbaSeq.u_succ {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {α β ρ σ : ℕ → ℝ}
    {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂} (h : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq)
    (k : ℕ) : WithLp.toLp 2 (ySeq (k + 1), zSeq (k + 1)) =
      sipbaNextU Y F f (β k) (ρ k) (σ k) (xSeq k) (WithLp.toLp 2 (ySeq k, zSeq k)) := by
  rw [(h.2 k).1, (h.2 k).2.1, sipbaNextU_def]; rfl
theorem IsSipbaSeq.x_succ {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {α β ρ σ : ℕ → ℝ}
    {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂} (h : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq)
    (k : ℕ) : xSeq (k + 1) =
      sipbaNextX X F f (α k) (ρ k) (xSeq k) (ySeq (k + 1)) (zSeq (k + 1)) := (h.2 k).2.2
/-- Feasibility `(x^k, y^k, z^k) ∈ X × Y × Y` along any `IsSipbaSeq` for closed convex `X, Y`. -/
theorem mem_of_isSipbaSeq {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {α β ρ σ : ℕ → ℝ}
    {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hSeq : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq) (k : ℕ) :
    xSeq k ∈ X ∧ ySeq k ∈ Y ∧ zSeq k ∈ Y := by
  induction k with
  | zero => exact hSeq.1
  | succ n _ =>
    rw [(hSeq.2 n).2.2, (hSeq.2 n).1, (hSeq.2 n).2.1,
      sipbaNextX_def, sipbaNextY_def, sipbaNextZ_def]
    exact ⟨Optimization.metricProj_mem ⟨xSeq 0, hSeq.1.1⟩ hX_cl hX_conv _,
      Optimization.metricProj_mem ⟨ySeq 0, hSeq.1.2.1⟩ hY_cl hY_conv _,
      Optimization.metricProj_mem ⟨ySeq 0, hSeq.1.2.1⟩ hY_cl hY_conv _⟩
/-- Index-shifting invariance of `IsSipbaSeq` on closed convex feasible sets. -/
theorem IsSipbaSeq.shift {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {α β ρ σ : ℕ → ℝ}
    {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂} (hSeq : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq)
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (K : ℕ) : IsSipbaSeq X Y F f (fun k ↦ α (k + K)) (fun k ↦ β (k + K)) (fun k ↦ ρ (k + K))
      (fun k ↦ σ (k + K)) (fun k ↦ xSeq (k + K)) (fun k ↦ ySeq (k + K))
      (fun k ↦ zSeq (k + K)) := by
  refine ⟨by simpa only [Nat.zero_add] using mem_of_isSipbaSeq hX_cl hX_conv hY_cl hY_conv hSeq K,
    fun k ↦ ?_⟩
  simp only [Nat.succ_add]; exact hSeq.2 (k + K)
end UpperAndTrajectory

section Contraction
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
variable {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}

/-- Fixed-point identity `u* = Proj_{Y × Y}(u* - β T_{ρ,σ}(x, u*))` for `β, ρ, σ > 0`. -/
theorem uStar_eq_metricProj_sub_smul (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {β ρ σ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    uStar F f Y ρ σ x = Optimization.metricProj (prodSetLp Y Y)
      (uStar F f Y ρ σ x - β • saddleOp F f ρ σ x (uStar F f Y ρ σ x)) := by
  have hY_ne : Y.Nonempty := (hf.sol_nonempty x hx).mono (lowerSolSet_subset f Y x)
  have hne := Optimization.nonempty_prodSetLp hY_ne hY_ne
  have hcl := Optimization.isClosed_prodSetLp hY_cl hY_cl
  have hconv := Optimization.convex_prodSetLp hY_conv hY_conv
  rw [Optimization.metricProj_eq_hilbertProjection hne hcl hconv]
  exact ((GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    hne hcl.isComplete hconv hβ).mp
    (isVariationalInequalitySol_uStar hY_cl hY_conv hF hf hρ hσ hx)).symm
/-- General quadratic contraction estimate for `sipbaNextU` toward `uStar` when `β > 0`. -/
theorem norm_sipbaNextU_sub_uStar_sq_le_quad (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {β ρ σ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X)
    {u : WithLp 2 (E₂ × E₂)} (hu : u ∈ prodSetLp Y Y) :
    ‖sipbaNextU Y F f β ρ σ x u - uStar F f Y ρ σ x‖ ^ 2 ≤
      (1 + (L_F + ρ * L_f + 2 * σ) ^ 2 * β ^ 2 - 2 * β * min σ μ) *
        ‖u - uStar F f Y ρ σ x‖ ^ 2 := by
  set u₀ := uStar F f Y ρ σ x; set T := saddleOp F f ρ σ x
  have hu₀ := uStar_mem hY_cl hY_conv hF hf hρ hσ hx
  have hlip := (Optimization.lipschitzWith_one_metricProj (prodSetLp Y Y)).dist_le_mul
    (u - β • T u) (u₀ - β • T u₀)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← sipbaNextU_eq_metricProj ⟨u.fst, hu.1⟩ hY_cl hY_conv F f β ρ σ x u,
    ← uStar_eq_metricProj_sub_smul hY_cl hY_conv hF hf hβ hρ hσ hx] at hlip
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _)
    (hlip.trans_eq (by rw [smul_sub]; abel_nf :
      ‖(u - β • T u) - (u₀ - β • T u₀)‖ = ‖(u - u₀) - β • (T u - T u₀)‖)) 2
  have hexpand : ‖(u - u₀) - β • (T u - T u₀)‖ ^ 2 =
      ‖u - u₀‖ ^ 2 - 2 * β * ⟪T u - T u₀, u - u₀⟫_ℝ + β ^ 2 * ‖T u - T u₀‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (u - u₀) (T u - T u₀),
      norm_smul, Real.norm_of_nonneg hβ.le, mul_pow]; ring
  have hmono := isStronglyMonotoneOperatorOn_saddleOp hF hf hρ.le σ hx u hu u₀ hu₀
  have hTsq : ‖T u - T u₀‖ ^ 2 ≤ (L_F + ρ * L_f + 2 * σ) ^ 2 * ‖u - u₀‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (norm_saddleOp_sub_le_coarse hF hf hρ.le hσ.le hx hu hu₀) 2).trans_eq (mul_pow _ _ 2)
  nlinarith [hβ.le, sq_nonneg β]
/-- Non-expansion of `‖sipbaNextU - uStar‖²` on `0 < β < 2 min σ μ / (L_F + ρ L_f + 2 σ)²`. -/
theorem norm_sipbaNextU_sub_uStar_sq_le_of_lt_two_mul (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f) {β ρ σ : ℝ}
    (hβ_pos : 0 < β) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hβ_lt : β < 2 * min σ μ / (L_F + ρ * L_f + 2 * σ) ^ 2) {x : E₁} (hx : x ∈ X)
    {u : WithLp 2 (E₂ × E₂)} (hu : u ∈ prodSetLp Y Y) :
    ‖sipbaNextU Y F f β ρ σ x u - uStar F f Y ρ σ x‖ ^ 2 ≤ ‖u - uStar F f Y ρ σ x‖ ^ 2 := by
  have hq := norm_sipbaNextU_sub_uStar_sq_le_quad hY_cl hY_conv hF hf hβ_pos hρ hσ hx hu
  have hM_pos : 0 < L_F + ρ * L_f + 2 * σ := by nlinarith [hF.L_nonneg, hf.L_nonneg, hρ.le]
  have hmul := mul_lt_mul_of_pos_left ((lt_div_iff₀ (sq_pos_of_pos hM_pos)).mp hβ_lt) hβ_pos
  nlinarith [sq_nonneg ‖u - uStar F f Y ρ σ x‖]
/-- Single-step contraction `‖u⁺ - u*‖² ≤ (1 - min σ μ * β) ‖u - u*‖²`. -/
theorem norm_sipbaNextU_sub_uStar_sq_le (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f) {β ρ σ : ℝ}
    (hβ_pos : 0 < β) (hρ : 0 < ρ) (hσ : 0 < σ) (hβ_lt : β < min σ μ / (L_F + ρ * L_f + 2 * σ) ^ 2)
    {x : E₁} (hx : x ∈ X) {u : WithLp 2 (E₂ × E₂)} (hu : u ∈ prodSetLp Y Y) :
    ‖sipbaNextU Y F f β ρ σ x u - uStar F f Y ρ σ x‖ ^ 2 ≤
      (1 - min σ μ * β) * ‖u - uStar F f Y ρ σ x‖ ^ 2 := by
  have hq := norm_sipbaNextU_sub_uStar_sq_le_quad hY_cl hY_conv hF hf hβ_pos hρ hσ hx hu
  have hM_pos : 0 < L_F + ρ * L_f + 2 * σ := by nlinarith [hF.L_nonneg, hf.L_nonneg, hρ.le]
  have hmul := mul_lt_mul_of_pos_left ((lt_div_iff₀ (sq_pos_of_pos hM_pos)).mp hβ_lt) hβ_pos
  nlinarith [sq_nonneg ‖u - uStar F f Y ρ σ x‖]
/-- Trajectory contraction `‖u^{k+1} - u*_k(x^k)‖² ≤ (1 - min(σ_k, μ) β_k) ‖u^k - u*_k(x^k)‖²`. -/
theorem norm_sipbaU_sub_uStar_sq_le {α β ρ σ : ℕ → ℝ} {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    (hSeq : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq) {k : ℕ} (hρ : 0 < ρ k) (hσ : 0 < σ k)
    (hβ_pos : 0 < β k) (hβ_lt : β k < min (σ k) μ / (L_F + ρ k * L_f + 2 * σ k) ^ 2) :
    ‖WithLp.toLp 2 (ySeq (k + 1), zSeq (k + 1)) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2 ≤
      (1 - min (σ k) μ * β k) *
        ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2 := by
  have hm := mem_of_isSipbaSeq hX_cl hX_conv hY_cl hY_conv hSeq k
  rw [hSeq.u_succ k]
  exact norm_sipbaNextU_sub_uStar_sq_le hY_cl hY_conv hF hf hβ_pos hρ hσ hβ_lt hm.1 ⟨hm.2.1, hm.2.2⟩
end Contraction

section SaddleBoundsAndSensitivity
private lemma bddAbove_range_of_succ_le {σ : ℕ → ℝ} (hσ : ∀ k, σ (k + 1) ≤ σ k) :
    BddAbove (Set.range σ) :=
  ⟨σ 0, by rintro _ ⟨k, rfl⟩; exact antitone_nat_of_succ_le hσ (Nat.zero_le k)⟩
private lemma quad_bound_of_mul_sq_le {μ K₁ K₂ r : ℝ} (hμ : 0 < μ) (hK₁ : 0 ≤ K₁)
    (h : (μ / 2) * r ^ 2 ≤ K₁ + K₂ * r) : r ≤ max 1 ((2 / μ) * (K₁ + max K₂ 0)) := by
  by_contra hlt; push Not at hlt
  have hgt1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hlt
  have hm := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right _ _) hlt) (half_pos hμ)
  have hc : (μ / 2) * ((2 / μ) * (K₁ + max K₂ 0)) = K₁ + max K₂ 0 := by field_simp [hμ.ne']
  nlinarith [le_max_left K₂ 0, le_max_right K₂ 0]
private lemma norm_add_sq_le_one_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) {δ : ℝ} (hδ : 0 < δ) : ‖a + b‖ ^ 2 ≤ (1 + δ) * ‖a‖ ^ 2 + (1 + 1 / δ) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ ‖a‖ ^ 2 + 2 * (‖a‖ * ‖b‖) + ‖b‖ ^ 2 := by
    rw [norm_add_sq_real]; linarith [real_inner_le_norm a b]
  have h2 : 0 ≤ (δ * ‖a‖ - ‖b‖) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
  have h3 : (1 + δ) * ‖a‖ ^ 2 + (1 + 1 / δ) * ‖b‖ ^ 2 - (‖a‖ ^ 2 + 2 * (‖a‖ * ‖b‖) + ‖b‖ ^ 2) =
      (δ * ‖a‖ - ‖b‖) ^ 2 / δ := by field_simp [hδ.ne']; ring
  linarith
private lemma norm_add_sq_le_two_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real]; nlinarith [real_inner_le_norm a b, sq_nonneg (‖a‖ - ‖b‖)]

section DefsOnlyE₂
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
/-- Uniform saddle-point norm supremum `M_y = sup_{k, x ∈ X} max { ‖y*_k(x)‖, ‖z*_k(x)‖ }`. -/
noncomputable def saddleBoundMy (X : Set E₁) (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (ρ σ : ℕ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ k : ℕ, ∃ x ∈ X, r = max ‖yStar F f Y (ρ k) (σ k) x‖ ‖zStar F f Y (ρ k) (σ k) x‖}
theorem saddleBoundMy_def (X : Set E₁) (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (ρ σ : ℕ → ℝ) :
    saddleBoundMy X Y F f ρ σ = sSup {r : ℝ | ∃ k : ℕ, ∃ x ∈ X,
      r = max ‖yStar F f Y (ρ k) (σ k) x‖ ‖zStar F f Y (ρ k) (σ k) x‖} := rfl
/-- Nonnegativity of `saddleBoundMy`. -/
theorem saddleBoundMy_nonneg (X : Set E₁) (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (ρ σ : ℕ → ℝ) :
    0 ≤ saddleBoundMy X Y F f ρ σ :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact (norm_nonneg _).trans (le_max_left _ _))
/-- Uniform lower-level value supremum `M_f = sup_{k, x ∈ X} max { |f(x, y*_k)|, |f(x, z*_k)| }`. -/
noncomputable def saddleBoundMf (X : Set E₁) (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (ρ σ : ℕ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ k : ℕ, ∃ x ∈ X,
    r = max |f x (yStar F f Y (ρ k) (σ k) x)| |f x (zStar F f Y (ρ k) (σ k) x)|}
theorem saddleBoundMf_def (X : Set E₁) (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (ρ σ : ℕ → ℝ) :
    saddleBoundMf X Y F f ρ σ = sSup {r : ℝ | ∃ k : ℕ, ∃ x ∈ X,
      r = max |f x (yStar F f Y (ρ k) (σ k) x)| |f x (zStar F f Y (ρ k) (σ k) x)|} := rfl
/-- Nonnegativity of `saddleBoundMf`. -/
theorem saddleBoundMf_nonneg (X : Set E₁) (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (ρ σ : ℕ → ℝ) :
    0 ≤ saddleBoundMf X Y F f ρ σ :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact (abs_nonneg _).trans (le_max_left _ _))
end DefsOnlyE₂

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Uniform gradient supremum `M_{∇f} = sup_{k, x ∈ X} max { ‖∇ f(x, y*_k)‖, ‖∇ f(x, z*_k)‖ }`. -/
noncomputable def saddleBoundMgradF (X : Set E₁) (Y : Set E₂) (F f : E₁ → E₂ → ℝ)
    (ρ σ : ℕ → ℝ) : ℝ := sSup {r : ℝ | ∃ k : ℕ, ∃ x ∈ X,
      r = max ‖gradient (uncurryLp f) (WithLp.toLp 2 (x, yStar F f Y (ρ k) (σ k) x))‖
        ‖gradient (uncurryLp f) (WithLp.toLp 2 (x, zStar F f Y (ρ k) (σ k) x))‖}
theorem saddleBoundMgradF_def (X : Set E₁) (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (ρ σ : ℕ → ℝ) :
    saddleBoundMgradF X Y F f ρ σ = sSup {r : ℝ | ∃ k : ℕ, ∃ x ∈ X,
      r = max ‖gradient (uncurryLp f) (WithLp.toLp 2 (x, yStar F f Y (ρ k) (σ k) x))‖
        ‖gradient (uncurryLp f) (WithLp.toLp 2 (x, zStar F f Y (ρ k) (σ k) x))‖} := rfl
/-- Nonnegativity of `saddleBoundMgradF`. -/
theorem saddleBoundMgradF_nonneg (X : Set E₁) (Y : Set E₂) (F f : E₁ → E₂ → ℝ) (ρ σ : ℕ → ℝ) :
    0 ≤ saddleBoundMgradF X Y F f ρ σ :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact (norm_nonneg _).trans (le_max_left _ _))

private lemma exists_grad_and_eval_bound_on_bounded {X : Set E₁} {Y S : Set E₂} {g : E₁ → E₂ → ℝ}
    {L : ℝ} (hX_conv : Convex ℝ X) (hY_conv : Convex ℝ Y) (hX_bdd : Bornology.IsBounded X)
    (hS_sub : S ⊆ Y) (hS_bdd : Bornology.IsBounded S) (hL : 0 ≤ L)
    (hg : ContDiff ℝ 1 (uncurryLp g)) (hlip : ∀ p ∈ prodSetLp X Y, ∀ q ∈ prodSetLp X Y,
      ‖gradient (uncurryLp g) p - gradient (uncurryLp g) q‖ ≤ L * ‖p - q‖) :
    ∃ C ≥ 0, ∀ x ∈ X, ∀ y ∈ S,
      |g x y| ≤ C ∧ ‖gradient (uncurryLp g) (WithLp.toLp 2 (x, y))‖ ≤ C := by
  by_cases hne : X.Nonempty ∧ S.Nonempty
  · obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hne
    set G := gradient (uncurryLp g); set p₀ := WithLp.toLp 2 (x₀, y₀); set g₀ := ‖G p₀‖
    have hp₀ : p₀ ∈ prodSetLp X Y := ⟨hx₀, hS_sub hy₀⟩
    obtain ⟨R_B, hR_B⟩ := hX_bdd.subset_closedBall x₀
    obtain ⟨R_S, hR_S⟩ := hS_bdd.subset_closedBall y₀
    set R := max R_B 0 + max R_S 0; have hR_nn : 0 ≤ R := by positivity
    have hlg : PaperLib.Optimization.IsLipschitzGradOn L (uncurryLp g) G (prodSetLp X Y) :=
      PaperLib.Optimization.isLipschitzGradOn_iff.mpr
        ⟨hL, fun q _ ↦ hasFDerivAt_uncurryLp hg q, hlip⟩
    refine ⟨max (g₀ + L * R) (|g x₀ y₀| + g₀ * R + L / 2 * R ^ 2), by positivity,
      fun x hx y hy ↦ ?_⟩
    set p := WithLp.toLp 2 (x, y); have hp : p ∈ prodSetLp X Y := ⟨hx, hS_sub hy⟩
    have hdB := (Metric.mem_closedBall.mp (hR_B hx)).trans (le_max_left R_B 0)
    have hdS := (Metric.mem_closedBall.mp (hR_S hy)).trans (le_max_left R_S 0)
    rw [dist_eq_norm] at hdB hdS
    have hdp : ‖p - p₀‖ ≤ R := (norm_toLp_prod_le (x - x₀) (y - y₀)).trans (add_le_add hdB hdS)
    have hqs := hlg.abs_sub_sub_inner_le (Optimization.convex_prodSetLp hX_conv hY_conv) hp₀ hp
    change |g x y - g x₀ y₀ - ⟪G p₀, p - p₀⟫_ℝ| ≤ L / 2 * ‖p - p₀‖ ^ 2 at hqs
    have hcs := (abs_real_inner_le_norm (G p₀) (p - p₀)).trans
      (mul_le_mul_of_nonneg_left hdp (norm_nonneg _))
    have ht := (abs_add_le (g x y - g x₀ y₀ - ⟪G p₀, p - p₀⟫_ℝ)
      (g x₀ y₀ + ⟪G p₀, p - p₀⟫_ℝ)).trans (add_le_add (le_refl _) (abs_add_le _ _))
    rw [show (g x y - g x₀ y₀ - ⟪G p₀, p - p₀⟫_ℝ) + (g x₀ y₀ + ⟪G p₀, p - p₀⟫_ℝ) = g x y by ring]
      at ht
    have hgrad : ‖G p‖ ≤ g₀ + L * R := by
      linarith [hlip p hp p₀ hp₀, norm_sub_norm_le (G p) (G p₀), mul_le_mul_of_nonneg_left hdp hL]
    exact ⟨(by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hdp 2] :
      |g x y| ≤ |g x₀ y₀| + g₀ * R + L / 2 * R ^ 2).trans (le_max_right _ _),
      hgrad.trans (le_max_left _ _)⟩
  · exact ⟨0, le_refl 0, fun x hx y hy ↦ False.elim (hne ⟨⟨x, hx⟩, ⟨y, hy⟩⟩)⟩

variable {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}

private lemma exists_lowerSol_witness_and_quad_upper (hX_conv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {x₀ : E₁} (hx₀ : x₀ ∈ X) : ∃ y₀ ∈ Y, ∃ C_D ≥ 0, ∃ C₀ ≥ 0,
      (∀ x ∈ X, ∃ yHat ∈ lowerSolSet f Y x, ‖yHat‖ ≤ C_D ∧ -C₀ ≤ F x yHat) ∧
      (∀ x ∈ X, ∀ y ∈ Y, F x y ≤ C₀ + C₀ * ‖y - y₀‖ - (μ / 2) * ‖y - y₀‖ ^ 2) := by
  obtain ⟨y₀, hy₀_sol⟩ := hf.sol_nonempty x₀ hx₀
  obtain ⟨D, hD_bdd, hD_inter⟩ := hf.sol_bdd_intersect X Subset.rfl hX_bdd
  obtain ⟨R_D, hR_D⟩ := hD_bdd.subset_closedBall 0
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_grad_and_eval_bound_on_bounded hX_conv hY_conv hX_bdd
    (inter_subset_left (s := Y) (t := D ∪ {y₀}))
    ((hD_bdd.union Bornology.isBounded_singleton).subset inter_subset_right)
    hF.L_nonneg hF.contDiff hF.grad_lip
  refine ⟨y₀, hy₀_sol.1, max R_D 0, le_max_right _ _, C₀, hC₀_nn, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · obtain ⟨yHat, hyHat_sol, hyHat_D⟩ := hD_inter x hx
    have hm := hR_D hyHat_D; rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact ⟨yHat, hyHat_sol, hm.trans (le_max_left _ _),
      neg_le_of_abs_le (hC₀ x hx yHat ⟨hyHat_sol.1, Or.inl hyHat_D⟩).1⟩
  · have hc := hC₀ x hx y₀ ⟨hy₀_sol.1, Or.inr (mem_singleton y₀)⟩
    have hgy0 : ‖gradY F x y₀‖ ≤ C₀ := by
      rw [gradY_eq_snd hF.contDiff]; exact (norm_snd_le_norm_lp _).trans hc.2
    have hsc := Optimization.le_add_inner_sub_half_of_strongConcaveOn
      (hF.strongConcave x hx) hy₀_sol.1 hy (hasFDerivAt_gradY hF.contDiff x y₀)
    linarith [(le_abs_self (F x y₀)).trans hc.1, (real_inner_le_norm (gradY F x y₀) (y - y₀)).trans
      (mul_le_mul_of_nonneg_right hgy0 (norm_nonneg _))]

private lemma exists_uniform_saddle_bounds (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) (hσ : ∀ k, 0 < σ k)
    (hσ_bdd : BddAbove (Set.range σ)) : ∃ C ≥ 0, ∀ k : ℕ, ∀ x ∈ X,
      (‖yStar F f Y (ρ k) (σ k) x‖ ≤ C ∧ ‖zStar F f Y (ρ k) (σ k) x‖ ≤ C) ∧
      (|f x (yStar F f Y (ρ k) (σ k) x)| ≤ C ∧ |f x (zStar F f Y (ρ k) (σ k) x)| ≤ C) ∧
      (‖gradient (uncurryLp f) (WithLp.toLp 2 (x, yStar F f Y (ρ k) (σ k) x))‖ ≤ C ∧
        ‖gradient (uncurryLp f) (WithLp.toLp 2 (x, zStar F f Y (ρ k) (σ k) x))‖ ≤ C) := by
  by_cases hX_ne : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX_ne
    obtain ⟨y₀, _, C_D, hCD_nn, C₀, hC₀_nn, hHat, hQuadF⟩ :=
      exists_lowerSol_witness_and_quad_upper hX_conv hX_bdd hY_conv hF hf hx₀
    obtain ⟨S₀, hS₀⟩ := hσ_bdd; set S_max := max S₀ 0; have hS_nn : 0 ≤ S_max := le_max_right _ _
    set K₁ := 2 * C₀ + S_max * C_D ^ 2 + S_max * ‖y₀‖ * C_D; set K₂ := C₀ + S_max * C_D
    set M := 2 * (‖y₀‖ + max 1 ((2 / μ) * (K₁ + max K₂ 0))) + C_D
    have hM_nn : 0 ≤ M := by positivity [hF.mu_pos.le]
    have hM_yz : ∀ k : ℕ, ∀ x ∈ X,
        ‖yStar F f Y (ρ k) (σ k) x‖ ≤ M ∧ ‖zStar F f Y (ρ k) (σ k) x‖ ≤ M := fun k x hx ↦ by
      set y_k := yStar F f Y (ρ k) (σ k) x; set z_k := zStar F f Y (ρ k) (σ k) x
      have hy_k := yStar_mem hY_cl hY_conv hF hf (hρ k) (hσ k) hx
      have hz_k := zStar_mem hY_cl hY_conv hF hf (hρ k) (hσ k) hx
      obtain ⟨yHat, hyHat_sol, hyHat_norm, hF_hat⟩ := hHat x hx
      have hσ_le : σ k ≤ S_max := (hS₀ ⟨k, rfl⟩).trans (le_max_left _ _)
      have hsad_low := regPsi_le_saddlePoint hY_cl hY_conv hF hf (hρ k) (hσ k) hx hyHat_sol.1
      have hsad_high := saddlePoint_le_regPsi hY_cl hY_conv hF hf (hρ k) (hσ k) hx hyHat_sol.1
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hyHat_norm 2
      have hpsi_low : -C₀ - (S_max / 2) * C_D ^ 2 ≤ regPsi F f (ρ k) (σ k) x yHat z_k := by
        rw [regPsi_eq_sub_sq]
        have h1 : 0 ≤ (σ k / 2) * ‖z_k - yHat‖ ^ 2 := by positivity [(hσ k).le]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (hρ k).le (sub_nonpos.mpr (hyHat_sol.2 hz_k)),
          (hσ k).le, sq_nonneg ‖yHat‖]
      have hyk_n := (congrArg norm (by abel : y_k = y₀ + (y_k - y₀))).trans_le (norm_add_le _ _)
      have hpsi_high : regPsi F f (ρ k) (σ k) x y_k yHat ≤
          F x y_k + (S_max / 2) * C_D ^ 2 + S_max * (‖y₀‖ + ‖y_k - y₀‖) * C_D := by
        rw [regPsi_def]
        have h3 : -σ k * ⟪y_k, yHat⟫_ℝ ≤ S_max * (‖y₀‖ + ‖y_k - y₀‖) * C_D :=
          (le_of_eq (by ring : -σ k * ⟪y_k, yHat⟫_ℝ = σ k * (-⟪y_k, yHat⟫_ℝ))).trans
            ((mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_real_inner_le_norm y_k yHat))
              (hσ k).le).trans ((mul_le_mul hσ_le (mul_le_mul hyk_n hyHat_norm (norm_nonneg _)
                (by positivity)) (by positivity) hS_nn).trans_eq (by ring)))
        nlinarith [mul_nonneg (hρ k).le (sub_nonneg.mpr (hyHat_sol.2 hy_k)), (hσ k).le,
          sq_nonneg ‖yHat‖]
      have hry := quad_bound_of_mul_sq_le hF.mu_pos (by positivity) (by
        dsimp only [K₁, K₂]
        linarith [hpsi_low, hsad_low, hsad_high, hpsi_high, hQuadF x hx y_k hy_k] :
          (μ / 2) * ‖y_k - y₀‖ ^ 2 ≤ K₁ + K₂ * ‖y_k - y₀‖)
      have hyk_le := hyk_n.trans (add_le_add (le_refl _) hry)
      have hzk_diff : ‖z_k - y_k‖ ≤ ‖yHat - y_k‖ := by
        rw [regPsi_eq_sub_sq, regPsi_eq_sub_sq] at hsad_high
        have h2 := le_of_mul_le_mul_left (by
          linarith [mul_nonneg (hρ k).le (sub_nonneg.mpr (hyHat_sol.2 hz_k))] :
          (σ k / 2) * ‖z_k - y_k‖ ^ 2 ≤ (σ k / 2) * ‖yHat - y_k‖ ^ 2) (half_pos (hσ k))
        nlinarith [norm_nonneg (z_k - y_k), norm_nonneg (yHat - y_k)]
      have hz_tri := (congrArg norm (by abel : z_k = y_k + (z_k - y_k))).trans_le (norm_add_le _ _)
      exact ⟨by dsimp only [M]; linarith [norm_nonneg y_k, hCD_nn],
        by dsimp only [M]; linarith [norm_sub_le yHat y_k]⟩
    obtain ⟨C_f, _, hCf⟩ := exists_grad_and_eval_bound_on_bounded hX_conv hY_conv hX_bdd
      (inter_subset_left (s := Y) (t := Metric.closedBall 0 M))
      ((Metric.isBounded_closedBall (x := (0 : E₂)) (r := M)).subset inter_subset_right)
      hf.L_nonneg hf.contDiff hf.grad_lip
    refine ⟨max M C_f, le_max_of_le_left hM_nn, fun k x hx ↦ ?_⟩
    have hy := hCf x hx _
      ⟨yStar_mem hY_cl hY_conv hF hf (hρ k) (hσ k) hx, by simp [(hM_yz k x hx).1]⟩
    have hz := hCf x hx _
      ⟨zStar_mem hY_cl hY_conv hF hf (hρ k) (hσ k) hx, by simp [(hM_yz k x hx).2]⟩
    exact ⟨⟨(hM_yz k x hx).1.trans (le_max_left _ _), (hM_yz k x hx).2.trans (le_max_left _ _)⟩,
      ⟨hy.1.trans (le_max_right _ _), hz.1.trans (le_max_right _ _)⟩,
      ⟨hy.2.trans (le_max_right _ _), hz.2.trans (le_max_right _ _)⟩⟩
  · exact ⟨0, le_refl 0, fun _ x hx ↦ False.elim (hX_ne ⟨x, hx⟩)⟩

/-- Boundedness above of the defining set of `saddleBoundMy` on bounded convex `X`. -/
theorem bddAbove_saddleBoundMy_set (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) (hσ : ∀ k, 0 < σ k)
    (hσ_bdd : BddAbove (Set.range σ)) : BddAbove {r : ℝ | ∃ k : ℕ, ∃ x ∈ X,
      r = max ‖yStar F f Y (ρ k) (σ k) x‖ ‖zStar F f Y (ρ k) (σ k) x‖} := by
  obtain ⟨C, _, hC⟩ := exists_uniform_saddle_bounds hX_conv hX_bdd hY_cl hY_conv hF hf hρ hσ hσ_bdd
  exact ⟨C, by rintro _ ⟨k, x, hx, rfl⟩; exact max_le (hC k x hx).1.1 (hC k x hx).1.2⟩
/-- Boundedness above of the defining set of `saddleBoundMf` on bounded convex `X`. -/
theorem bddAbove_saddleBoundMf_set (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) (hσ : ∀ k, 0 < σ k)
    (hσ_bdd : BddAbove (Set.range σ)) : BddAbove {r : ℝ | ∃ k : ℕ, ∃ x ∈ X,
      r = max |f x (yStar F f Y (ρ k) (σ k) x)| |f x (zStar F f Y (ρ k) (σ k) x)|} := by
  obtain ⟨C, _, hC⟩ := exists_uniform_saddle_bounds hX_conv hX_bdd hY_cl hY_conv hF hf hρ hσ hσ_bdd
  exact ⟨C, by rintro _ ⟨k, x, hx, rfl⟩; exact max_le (hC k x hx).2.1.1 (hC k x hx).2.1.2⟩
/-- Boundedness above of the defining set of `saddleBoundMgradF` on bounded convex `X`. -/
theorem bddAbove_saddleBoundMgradF_set (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) (hσ : ∀ k, 0 < σ k)
    (hσ_bdd : BddAbove (Set.range σ)) : BddAbove {r : ℝ | ∃ k : ℕ, ∃ x ∈ X,
      r = max ‖gradient (uncurryLp f) (WithLp.toLp 2 (x, yStar F f Y (ρ k) (σ k) x))‖
        ‖gradient (uncurryLp f) (WithLp.toLp 2 (x, zStar F f Y (ρ k) (σ k) x))‖} := by
  obtain ⟨C, _, hC⟩ := exists_uniform_saddle_bounds hX_conv hX_bdd hY_cl hY_conv hF hf hρ hσ hσ_bdd
  exact ⟨C, by rintro _ ⟨k, x, hx, rfl⟩; exact max_le (hC k x hx).2.2.1 (hC k x hx).2.2.2⟩
/-- Pointwise bounds `‖y*_k(x)‖ ≤ saddleBoundMy` and `‖z*_k(x)‖ ≤ saddleBoundMy`. -/
theorem norm_yStar_zStar_le_saddleBoundMy (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hσ : ∀ n, 0 < σ n)
    (hσ_bdd : BddAbove (Set.range σ)) (k : ℕ) {x : E₁} (hx : x ∈ X) :
    ‖yStar F f Y (ρ k) (σ k) x‖ ≤ saddleBoundMy X Y F f ρ σ ∧
      ‖zStar F f Y (ρ k) (σ k) x‖ ≤ saddleBoundMy X Y F f ρ σ := by
  have hb := le_csSup
    (bddAbove_saddleBoundMy_set hX_conv hX_bdd hY_cl hY_conv hF hf hρ hσ hσ_bdd) ⟨k, x, hx, rfl⟩
  exact ⟨(le_max_left _ _).trans hb, (le_max_right _ _).trans hb⟩
/-- Pointwise bounds `|f(x, y*_k(x))| ≤ saddleBoundMf` and `|f(x, z*_k(x))| ≤ saddleBoundMf`. -/
theorem abs_eval_yStar_zStar_le_saddleBoundMf (hX_conv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n) (hσ : ∀ n, 0 < σ n) (hσ_bdd : BddAbove (Set.range σ)) (k : ℕ)
    {x : E₁} (hx : x ∈ X) : |f x (yStar F f Y (ρ k) (σ k) x)| ≤ saddleBoundMf X Y F f ρ σ ∧
      |f x (zStar F f Y (ρ k) (σ k) x)| ≤ saddleBoundMf X Y F f ρ σ := by
  have hb := le_csSup
    (bddAbove_saddleBoundMf_set hX_conv hX_bdd hY_cl hY_conv hF hf hρ hσ hσ_bdd) ⟨k, x, hx, rfl⟩
  exact ⟨(le_max_left _ _).trans hb, (le_max_right _ _).trans hb⟩
/-- Pointwise bounds on full and partial `y`-gradients of `f` at `(y*_k, z*_k)` by `M_{∇f}`. -/
theorem norm_grad_yStar_zStar_le_saddleBoundMgradF (hX_conv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n) (hσ : ∀ n, 0 < σ n) (hσ_bdd : BddAbove (Set.range σ)) (k : ℕ)
    {x : E₁} (hx : x ∈ X) :
    ‖gradient (uncurryLp f) (WithLp.toLp 2 (x, yStar F f Y (ρ k) (σ k) x))‖ ≤
        saddleBoundMgradF X Y F f ρ σ ∧
      ‖gradient (uncurryLp f) (WithLp.toLp 2 (x, zStar F f Y (ρ k) (σ k) x))‖ ≤
        saddleBoundMgradF X Y F f ρ σ ∧
      ‖gradY f x (yStar F f Y (ρ k) (σ k) x)‖ ≤ saddleBoundMgradF X Y F f ρ σ ∧
      ‖gradY f x (zStar F f Y (ρ k) (σ k) x)‖ ≤ saddleBoundMgradF X Y F f ρ σ := by
  have hb := le_csSup
    (bddAbove_saddleBoundMgradF_set hX_conv hX_bdd hY_cl hY_conv hF hf hρ hσ hσ_bdd) ⟨k, x, hx, rfl⟩
  have h1 := (le_max_left _ _).trans hb; have h2 := (le_max_right _ _).trans hb
  rw [gradY_eq_snd hf.contDiff, gradY_eq_snd hf.contDiff]
  exact ⟨h1, h2, (norm_snd_le_norm_lp _).trans h1, (norm_snd_le_norm_lp _).trans h2⟩

/-- Pointwise two-parameter sensitivity bound for `uStar` when `0 < ρ₁ ≤ ρ₂` and `0 < σ₂ ≤ σ₁`. -/
theorem norm_uStar_param_sub_le (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ₁ ρ₂ σ₁ σ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hσ₂ : 0 < σ₂) (hσ : σ₂ ≤ σ₁)
    {x : E₁} (hx : x ∈ X) :
    ‖uStar F f Y ρ₂ σ₂ x - uStar F f Y ρ₁ σ₁ x‖ ≤
      (ρ₂ - ρ₁) / min σ₁ μ *
          (‖gradY f x (yStar F f Y ρ₂ σ₂ x)‖ + ‖gradY f x (zStar F f Y ρ₂ σ₂ x)‖) +
        (σ₁ - σ₂) / min σ₁ μ * (2 * ‖zStar F f Y ρ₂ σ₂ x‖ + ‖yStar F f Y ρ₂ σ₂ x‖) := by
  have hρ₂ := lt_of_lt_of_le hρ₁ hρ; have hσ₁ := lt_of_lt_of_le hσ₂ hσ
  set u₁ := uStar F f Y ρ₁ σ₁ x; set u₂ := uStar F f Y ρ₂ σ₂ x
  set y₂ := yStar F f Y ρ₂ σ₂ x; set z₂ := zStar F f Y ρ₂ σ₂ x; set σBar := min σ₁ μ
  set ΔT := saddleOp F f ρ₂ σ₂ x u₂ - saddleOp F f ρ₁ σ₁ x u₂
  have hσBar : 0 < σBar := lt_min hσ₁ hF.mu_pos
  have hvi₁ := isVariationalInequalitySol_uStar hY_cl hY_conv hF hf hρ₁ hσ₁ hx
  have hvi₂ := isVariationalInequalitySol_uStar hY_cl hY_conv hF hf hρ₂ hσ₂ hx
  have hmono := isStronglyMonotoneOperatorOn_saddleOp hF hf hρ₁.le σ₁ hx u₂ hvi₂.1 u₁ hvi₁.1
  have hopt₂ : ⟪saddleOp F f ρ₂ σ₂ x u₂, u₂ - u₁⟫_ℝ ≤ 0 := by
    have h := hvi₂.2 u₁ hvi₁.1
    rw [show u₁ - u₂ = -(u₂ - u₁) by abel, inner_neg_right] at h; linarith
  have hinner : σBar * ‖u₂ - u₁‖ ^ 2 ≤ ⟪-ΔT, u₂ - u₁⟫_ℝ := by
    have hs : ⟪saddleOp F f ρ₁ σ₁ x u₂ - saddleOp F f ρ₁ σ₁ x u₁, u₂ - u₁⟫_ℝ =
        ⟪-ΔT, u₂ - u₁⟫_ℝ + ⟪saddleOp F f ρ₂ σ₂ x u₂, u₂ - u₁⟫_ℝ -
          ⟪saddleOp F f ρ₁ σ₁ x u₁, u₂ - u₁⟫_ℝ := by
      dsimp only [ΔT]; rw [neg_sub, inner_sub_left, inner_sub_left]; ring
    linarith [hvi₁.2 u₂ hvi₂.1]
  have hdρ : 0 ≤ ρ₂ - ρ₁ := sub_nonneg.mpr hρ; have hdσ : 0 ≤ σ₁ - σ₂ := sub_nonneg.mpr hσ
  have hfst_n : ‖ΔT.fst‖ ≤ (ρ₂ - ρ₁) * ‖gradY f x y₂‖ + (σ₁ - σ₂) * ‖z₂‖ := by
    have heq : ΔT.fst = (ρ₂ - ρ₁) • gradY f x y₂ - (σ₁ - σ₂) • z₂ := by
      change (-gradY F x y₂ + ρ₂ • gradY f x y₂ + σ₂ • z₂) -
        (-gradY F x y₂ + ρ₁ • gradY f x y₂ + σ₁ • z₂) = _; module
    rw [heq]; refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hdρ, Real.norm_of_nonneg hdσ]
  have hsnd_n : ‖ΔT.snd‖ ≤ (ρ₂ - ρ₁) * ‖gradY f x z₂‖ + (σ₁ - σ₂) * (‖z₂‖ + ‖y₂‖) := by
    have heq : ΔT.snd = (ρ₂ - ρ₁) • gradY f x z₂ - (σ₁ - σ₂) • (z₂ - y₂) := by
      change (ρ₂ • gradY f x z₂ + σ₂ • (z₂ - y₂)) -
        (ρ₁ • gradY f x z₂ + σ₁ • (z₂ - y₂)) = _; module
    rw [heq]; refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hdρ, Real.norm_of_nonneg hdσ]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (norm_sub_le z₂ y₂) hdσ)
  set B := (ρ₂ - ρ₁) * (‖gradY f x y₂‖ + ‖gradY f x z₂‖) + (σ₁ - σ₂) * (2 * ‖z₂‖ + ‖y₂‖)
  have hT_diff : ‖ΔT‖ ≤ B := (norm_toLp_prod_le ΔT.fst ΔT.snd).trans (by dsimp only [B]; linarith)
  have hcs := hinner.trans (real_inner_le_norm _ _); rw [norm_neg] at hcs
  have hprod := hcs.trans (mul_le_mul_of_nonneg_right hT_diff (norm_nonneg _))
  have hlin : σBar * ‖u₂ - u₁‖ ≤ B := by
    by_cases h0 : ‖u₂ - u₁‖ = 0
    · rw [h0, mul_zero]; positivity
    · exact le_of_mul_le_mul_right (by linarith : (σBar * ‖u₂ - u₁‖) * ‖u₂ - u₁‖ ≤ B * ‖u₂ - u₁‖)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  exact ((le_div_iff₀ hσBar).mpr (by linarith : ‖u₂ - u₁‖ * σBar ≤ B)).trans_eq
    (by dsimp only [B, σBar]; ring)

/-- Consecutive-iteration parameter-shift sensitivity of `u*_k(x)` via `M_{∇f}` and `M_y`. -/
theorem norm_uStar_succ_sub_le (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℕ → ℝ} (hρ_pos : ∀ n, 0 < ρ n)
    (hσ_pos : ∀ n, 0 < σ n) (hσ_anti : ∀ n, σ (n + 1) ≤ σ n) {k : ℕ} (hρ_mono : ρ k ≤ ρ (k + 1))
    {x : E₁} (hx : x ∈ X) :
    ‖uStar F f Y (ρ (k + 1)) (σ (k + 1)) x - uStar F f Y (ρ k) (σ k) x‖ ≤
      2 * (ρ (k + 1) - ρ k) / min (σ k) μ * saddleBoundMgradF X Y F f ρ σ +
        3 * (σ k - σ (k + 1)) / min (σ k) μ * saddleBoundMy X Y F f ρ σ := by
  have hσ_bdd := bddAbove_range_of_succ_le hσ_anti
  have hp := norm_uStar_param_sub_le hY_cl hY_conv hF hf (hρ_pos k) hρ_mono (hσ_pos (k + 1))
    (hσ_anti k) hx
  have hg := norm_grad_yStar_zStar_le_saddleBoundMgradF hX_conv hX_bdd hY_cl hY_conv hF hf
    hρ_pos hσ_pos hσ_bdd (k + 1) hx
  have hyz := norm_yStar_zStar_le_saddleBoundMy hX_conv hX_bdd hY_cl hY_conv hF hf
    hρ_pos hσ_pos hσ_bdd (k + 1) hx
  have hσBar : 0 < min (σ k) μ := lt_min (hσ_pos k) hF.mu_pos
  calc ‖uStar F f Y (ρ (k + 1)) (σ (k + 1)) x - uStar F f Y (ρ k) (σ k) x‖
      ≤ (ρ (k + 1) - ρ k) / min (σ k) μ * (2 * saddleBoundMgradF X Y F f ρ σ) +
          (σ k - σ (k + 1)) / min (σ k) μ * (3 * saddleBoundMy X Y F f ρ σ) :=
        hp.trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith [hg.2.2.1, hg.2.2.2])
          (div_nonneg (sub_nonneg.mpr hρ_mono) hσBar.le)) (mul_le_mul_of_nonneg_left
            (by linarith [hyz.1, hyz.2]) (div_nonneg (sub_nonneg.mpr (hσ_anti k)) hσBar.le)))
    _ = _ := by ring
end SaddleBoundsAndSensitivity

section DescentAndLowerBound
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
variable {X : Set E₁} {Y : Set E₂} {F f : E₁ → E₂ → ℝ} {L_F L_f μ : ℝ}

/-- One-step evolution of the squared tracking error `‖u^k - u*_k(x^k)‖²` along SiPBA. -/
theorem sipba_tracking_error_step {α β ρ σ : ℕ → ℝ} {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) (hSeq : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq)
    (hρ_pos : ∀ n, 0 < ρ n) (hσ_pos : ∀ n, 0 < σ n) (hσ_anti : ∀ n, σ (n + 1) ≤ σ n)
    {k : ℕ} (hρ_mono : ρ k ≤ ρ (k + 1)) (hβ_pos : 0 < β k)
    (hβ_lt : β k < min (σ k) μ / (L_F + ρ k * L_f + 2 * σ k) ^ 2) :
    ‖WithLp.toLp 2 (ySeq (k + 1), zSeq (k + 1)) -
        uStar F f Y (ρ (k + 1)) (σ (k + 1)) (xSeq (k + 1))‖ ^ 2 -
      ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2 ≤
      -(1 / 2) * (β k * min (σ k) μ) *
          ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2 +
        2 * (1 + 2 / (β k * min (σ k) μ)) * ((L_F + 2 * ρ k * L_f) ^ 2 / min (σ k) μ ^ 2) *
          ‖xSeq (k + 1) - xSeq k‖ ^ 2 +
        2 * (1 + 2 / (β k * min (σ k) μ)) *
          (8 * (ρ (k + 1) - ρ k) ^ 2 / min (σ k) μ ^ 2 * saddleBoundMgradF X Y F f ρ σ ^ 2 +
            18 * (σ k - σ (k + 1)) ^ 2 / min (σ k) μ ^ 2 * saddleBoundMy X Y F f ρ σ ^ 2) := by
  set u_k := WithLp.toLp 2 (ySeq k, zSeq k); set u_n := WithLp.toLp 2 (ySeq (k + 1), zSeq (k + 1))
  set uS_kk := uStar F f Y (ρ k) (σ k) (xSeq k); set uS_k1 := uStar F f Y (ρ k) (σ k) (xSeq (k + 1))
  set uS_n := uStar F f Y (ρ (k + 1)) (σ (k + 1)) (xSeq (k + 1))
  set σBar := min (σ k) μ; have hσBar : 0 < σBar := lt_min (hσ_pos k) hF.mu_pos
  set δ := (1 / 2) * (β k * σBar); have hδ : 0 < δ := by positivity
  have hδ_inv : 1 / δ = 2 / (β k * σBar) := by dsimp only [δ]; field_simp [hβ_pos.ne', hσBar.ne']
  have hx_k := (mem_of_isSipbaSeq hX_cl hX_conv hY_cl hY_conv hSeq k).1
  have hx_k1 := (mem_of_isSipbaSeq hX_cl hX_conv hY_cl hY_conv hSeq (k + 1)).1
  have hcs1 : ‖u_n - uS_n‖ ^ 2 ≤ (1 + δ) * ‖u_n - uS_kk‖ ^ 2 + (1 + 1 / δ) * ‖uS_n - uS_kk‖ ^ 2 :=
    by rw [show u_n - uS_n = (u_n - uS_kk) + (uS_kk - uS_n) by abel, norm_sub_rev uS_n uS_kk]
       exact norm_add_sq_le_one_add _ _ hδ
  have hcs2 : ‖uS_n - uS_kk‖ ^ 2 ≤ 2 * ‖uS_k1 - uS_kk‖ ^ 2 + 2 * ‖uS_n - uS_k1‖ ^ 2 := by
    rw [show uS_n - uS_kk = (uS_k1 - uS_kk) + (uS_n - uS_k1) by abel]
    exact norm_add_sq_le_two_mul _ _
  have hterm1 : (1 + δ) * ‖u_n - uS_kk‖ ^ 2 ≤ (1 - δ) * ‖u_k - uS_kk‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (norm_sipbaU_sub_uStar_sq_le hX_cl hX_conv hY_cl hY_conv hF hf hSeq
      (hρ_pos k) (hσ_pos k) hβ_pos hβ_lt) (by linarith)).trans
      ((le_of_eq (by dsimp only [δ]; ring : (1 + δ) * ((1 - σBar * β k) * ‖u_k - uS_kk‖ ^ 2) =
        (1 - δ - 2 * δ ^ 2) * ‖u_k - uS_kk‖ ^ 2)).trans
        (by nlinarith [sq_nonneg δ, sq_nonneg ‖u_k - uS_kk‖]))
  have hb2_sq : ‖uS_k1 - uS_kk‖ ^ 2 ≤
      ((L_F + 2 * ρ k * L_f) ^ 2 / σBar ^ 2) * ‖xSeq (k + 1) - xSeq k‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (norm_uStar_sub_le hY_cl hY_conv hF hf (hρ_pos k) (hσ_pos k) hx_k hx_k1) 2).trans_eq (by ring)
  set A := (ρ (k + 1) - ρ k) / σBar * saddleBoundMgradF X Y F f ρ σ
  set B := (σ k - σ (k + 1)) / σBar * saddleBoundMy X Y F f ρ σ
  have hb3' : ‖uS_n - uS_k1‖ ≤ 2 * A + 3 * B :=
    (norm_uStar_succ_sub_le hX_conv hX_bdd hY_cl hY_conv hF hf hρ_pos hσ_pos hσ_anti
      hρ_mono hx_k1).trans_eq (by dsimp only [A, B, σBar]; ring)
  have hAB : (2 * A + 3 * B) ^ 2 ≤ 8 * A ^ 2 + 18 * B ^ 2 := by
    nlinarith [sq_nonneg (2 * A - 3 * B)]
  have hb3_sq : ‖uS_n - uS_k1‖ ^ 2 ≤
      8 * (ρ (k + 1) - ρ k) ^ 2 / σBar ^ 2 * saddleBoundMgradF X Y F f ρ σ ^ 2 +
        18 * (σ k - σ (k + 1)) ^ 2 / σBar ^ 2 * saddleBoundMy X Y F f ρ σ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hb3' 2).trans (hAB.trans_eq (by dsimp only [A, B]; ring))
  rw [hδ_inv] at hcs1; have h1d_nn : 0 ≤ 1 + 2 / (β k * σBar) := by positivity
  dsimp only [δ, σBar] at hterm1 hcs1 hb2_sq hb3_sq h1d_nn ⊢
  nlinarith [hcs1, hcs2, hterm1, hb2_sq, hb3_sq]

/-- Pointwise two-parameter upper bound on `smoothPhi F f Y ρ₂ σ₂ x - smoothPhi F f Y ρ₁ σ₁ x`. -/
theorem smoothPhi_param_sub_le (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f)
    {ρ₁ ρ₂ σ₁ σ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ : ρ₁ ≤ ρ₂) (hσ₂ : 0 < σ₂) (hσ : σ₂ ≤ σ₁)
    {x : E₁} (hx : x ∈ X) :
    smoothPhi F f Y ρ₂ σ₂ x - smoothPhi F f Y ρ₁ σ₁ x ≤
      ((σ₁ - σ₂) / 2) * ‖yStar F f Y ρ₂ σ₂ x‖ ^ 2 +
        (ρ₂ - ρ₁) * (|f x (yStar F f Y ρ₂ σ₂ x)| + |f x (zStar F f Y ρ₁ σ₁ x)|) := by
  have hρ₂ := lt_of_lt_of_le hρ₁ hρ; have hσ₁ := lt_of_lt_of_le hσ₂ hσ
  set y₂ := yStar F f Y ρ₂ σ₂ x; set z₁ := zStar F f Y ρ₁ σ₁ x
  have hφ₂ := (smoothPhi_eq_eval_saddlePoint hY_cl hY_conv hF hf hρ₂ hσ₂ hx).trans_le
    (saddlePoint_le_regPsi hY_cl hY_conv hF hf hρ₂ hσ₂ hx
      (zStar_mem hY_cl hY_conv hF hf hρ₁ hσ₁ hx))
  have hφ₁ := (regPsi_le_saddlePoint hY_cl hY_conv hF hf hρ₁ hσ₁ hx
    (yStar_mem hY_cl hY_conv hF hf hρ₂ hσ₂ hx)).trans_eq
    (smoothPhi_eq_eval_saddlePoint hY_cl hY_conv hF hf hρ₁ hσ₁ hx).symm
  rw [regPsi_eq_sub_sq] at hφ₂ hφ₁
  have h1 := mul_nonpos_of_nonpos_of_nonneg (by linarith : (σ₂ - σ₁) / 2 ≤ 0) (sq_nonneg ‖z₁ - y₂‖)
  have h2 : f x z₁ - f x y₂ ≤ |f x y₂| + |f x z₁| := by
    linarith [le_abs_self (f x z₁), neg_abs_le (f x y₂)]
  linarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hρ)]

/-- Consecutive-parameter upper bound on `φ_{k+1}(x) - φ_k(x)` via `M_y` and `M_f`. -/
theorem smoothPhi_succ_sub_le (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℕ → ℝ} (hρ_pos : ∀ n, 0 < ρ n)
    (hσ_pos : ∀ n, 0 < σ n) (hσ_anti : ∀ n, σ (n + 1) ≤ σ n) {k : ℕ} (hρ_mono : ρ k ≤ ρ (k + 1))
    {x : E₁} (hx : x ∈ X) :
    smoothPhi F f Y (ρ (k + 1)) (σ (k + 1)) x - smoothPhi F f Y (ρ k) (σ k) x ≤
      (σ k - σ (k + 1)) * (saddleBoundMy X Y F f ρ σ ^ 2 / 2) +
        2 * (ρ (k + 1) - ρ k) * saddleBoundMf X Y F f ρ σ := by
  have hσ_bdd := bddAbove_range_of_succ_le hσ_anti
  have hp := smoothPhi_param_sub_le hY_cl hY_conv hF hf (hρ_pos k) hρ_mono (hσ_pos (k + 1))
    (hσ_anti k) hx
  have hysq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_yStar_zStar_le_saddleBoundMy hX_conv hX_bdd hY_cl hY_conv hF hf
      hρ_pos hσ_pos hσ_bdd (k + 1) hx).1 2
  have hf1 := (abs_eval_yStar_zStar_le_saddleBoundMf hX_conv hX_bdd hY_cl hY_conv hF hf
    hρ_pos hσ_pos hσ_bdd (k + 1) hx).1
  have hf2 := (abs_eval_yStar_zStar_le_saddleBoundMf hX_conv hX_bdd hY_cl hY_conv hF hf
    hρ_pos hσ_pos hσ_bdd k hx).2
  nlinarith [sub_nonneg.mpr (hσ_anti k), sub_nonneg.mpr hρ_mono]

/-- One-step smoothed value descent estimate along SiPBA. -/
theorem sipba_value_step {α β ρ σ : ℕ → ℝ} {xSeq : ℕ → E₁} {ySeq zSeq : ℕ → E₂}
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) (hSeq : IsSipbaSeq X Y F f α β ρ σ xSeq ySeq zSeq)
    (hρ_pos : ∀ n, 0 < ρ n) (hσ_pos : ∀ n, 0 < σ n) (hσ_anti : ∀ n, σ (n + 1) ≤ σ n)
    {k : ℕ} (hρ_mono : ρ k ≤ ρ (k + 1)) (hα_pos : 0 < α k) (hβ_pos : 0 < β k)
    (hβ_lt : β k < min (σ k) μ / (L_F + ρ k * L_f + 2 * σ k) ^ 2) :
    smoothPhi F f Y (ρ (k + 1)) (σ (k + 1)) (xSeq (k + 1)) -
        smoothPhi F f Y (ρ k) (σ k) (xSeq k) +
      (1 / (2 * α k) - smoothPhiLipConst L_F L_f (ρ k) (σ k) μ / 2) *
        ‖xSeq (k + 1) - xSeq k‖ ^ 2 ≤
      (α k / 2) * (L_F + 2 * ρ k * L_f) ^ 2 * (1 - min (σ k) μ * β k) *
          ‖WithLp.toLp 2 (ySeq k, zSeq k) - uStar F f Y (ρ k) (σ k) (xSeq k)‖ ^ 2 +
        (σ k - σ (k + 1)) * (saddleBoundMy X Y F f ρ σ ^ 2 / 2) +
        2 * (ρ (k + 1) - ρ k) * saddleBoundMf X Y F f ρ σ := by
  have hm_k := mem_of_isSipbaSeq hX_cl hX_conv hY_cl hY_conv hSeq k
  have hm_k1 := mem_of_isSipbaSeq hX_cl hX_conv hY_cl hY_conv hSeq (k + 1)
  set dx := sipbaDirX F f (ρ k) (xSeq k) (ySeq (k + 1)) (zSeq (k + 1))
  have hproj : ⟪dx, xSeq (k + 1) - xSeq k⟫_ℝ ≤ -(1 / α k) * ‖xSeq (k + 1) - xSeq k‖ ^ 2 := by
    rw [hSeq.x_succ k, sipbaNextX_def]
    exact Optimization.inner_neg_smul_metricProj_le hX_cl hX_conv hm_k.1 dx hα_pos
  set u_k := WithLp.toLp 2 (ySeq k, zSeq k); set u_n := WithLp.toLp 2 (ySeq (k + 1), zSeq (k + 1))
  set uS_kk := uStar F f Y (ρ k) (σ k) (xSeq k)
  set a := (L_F + 2 * ρ k * L_f) * ‖u_n - uS_kk‖; set b := ‖xSeq (k + 1) - xSeq k‖
  have hcs := (real_inner_le_norm (gradSmoothPhi F f Y (ρ k) (σ k) (xSeq k) - dx)
    (xSeq (k + 1) - xSeq k)).trans (mul_le_mul_of_nonneg_right
      (norm_gradSmoothPhi_sub_sipbaDirX_le hY_cl hY_conv hF hf (hρ_pos k) (hσ_pos k) hm_k.1
        hm_k1.2.1 hm_k1.2.2) (norm_nonneg _))
  have hyoung : a * b ≤ (α k / 2) * a ^ 2 + (1 / (2 * α k)) * b ^ 2 := by
    have hsq : 0 ≤ (α k * a - b) ^ 2 / (2 * α k) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (α k / 2) * a ^ 2 + (1 / (2 * α k)) * b ^ 2 - a * b =
        (α k * a - b) ^ 2 / (2 * α k) := by field_simp [hα_pos.ne']; ring
    linarith
  have hnn : 0 ≤ (α k / 2) * (L_F + 2 * ρ k * L_f) ^ 2 := by positivity
  have ha_sq : (α k / 2) * a ^ 2 ≤
      (α k / 2) * (L_F + 2 * ρ k * L_f) ^ 2 * (1 - min (σ k) μ * β k) * ‖u_k - uS_kk‖ ^ 2 := by
    rw [show a ^ 2 = (L_F + 2 * ρ k * L_f) ^ 2 * ‖u_n - uS_kk‖ ^ 2 from mul_pow _ _ 2]
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left
      (norm_sipbaU_sub_uStar_sq_le hX_cl hX_conv hY_cl hY_conv hF hf hSeq
        (hρ_pos k) (hσ_pos k) hβ_pos hβ_lt) hnn).trans_eq (by ring))
  have hinner_split : ⟪gradSmoothPhi F f Y (ρ k) (σ k) (xSeq k), xSeq (k + 1) - xSeq k⟫_ℝ =
      ⟪gradSmoothPhi F f Y (ρ k) (σ k) (xSeq k) - dx, xSeq (k + 1) - xSeq k⟫_ℝ +
        ⟪dx, xSeq (k + 1) - xSeq k⟫_ℝ := by rw [inner_sub_left]; ring
  have hsub : (1 / α k) * b ^ 2 - (1 / (2 * α k)) * b ^ 2 = (1 / (2 * α k)) * b ^ 2 := by
    rw [← sub_mul]; congr 1; field_simp [hα_pos.ne']; ring
  linarith [smoothPhi_succ_sub_le hX_conv hX_bdd hY_cl hY_conv hF hf hρ_pos hσ_pos hσ_anti
    hρ_mono hm_k1.1, smoothPhi_sub_le_inner_add_sq hX_conv hY_cl hY_conv hF hf (hρ_pos k)
    (hσ_pos k) hm_k.1 hm_k1.1, hproj, hcs, hyoung, ha_sq, hinner_split, hsub]
private lemma smoothPhi_ge_pboValue_sub_norm_sq (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) {x : E₁} (hx : x ∈ X) :
    pboValue F f Y x - (σ / 2) * ‖upperOpt F f Y x‖ ^ 2 ≤ smoothPhi F f Y ρ σ x := by
  have hyOpt := upperOpt_mem_lowerSolSet hY_cl hF hf hx
  have hsad := (regPsi_le_saddlePoint hY_cl hY_conv hF hf hρ hσ hx hyOpt.1).trans_eq
    (smoothPhi_eq_eval_saddlePoint hY_cl hY_conv hF hf hρ hσ hx).symm
  rw [regPsi_eq_sub_sq, ← pboValue_eq_eval_upperOpt hY_cl hF hf hx] at hsad
  have h2 : 0 ≤ (σ / 2) * ‖zStar F f Y ρ σ x - upperOpt F f Y x‖ ^ 2 := by positivity [hσ.le]
  linarith [mul_nonpos_of_nonneg_of_nonpos hρ.le
    (sub_nonpos.mpr (hyOpt.2 (zStar_mem hY_cl hY_conv hF hf hρ hσ hx)))]
private lemma exists_norm_upperOpt_le_of_isBounded (hX_conv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X) (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hF : IsUpperPboObjective X Y F L_F μ) (hf : IsLowerPboObjective X Y f L_f) :
    ∃ M ≥ 0, ∀ x ∈ X, ‖upperOpt F f Y x‖ ≤ M := by
  by_cases hX_ne : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX_ne
    obtain ⟨y₀, _, _, _, C₀, hC₀_nn, hHat, hQuadF⟩ :=
      exists_lowerSol_witness_and_quad_upper hX_conv hX_bdd hY_conv hF hf hx₀
    refine ⟨‖y₀‖ + max 1 ((2 / μ) * (2 * C₀ + max C₀ 0)), by positivity [hF.mu_pos.le],
      fun x hx ↦ ?_⟩
    set yOpt := upperOpt F f Y x; have hyOpt_sol := upperOpt_mem_lowerSolSet hY_cl hF hf hx
    obtain ⟨yHat, hyHat_sol, _, hF_hat⟩ := hHat x hx
    have hF_le : F x yHat ≤ F x yOpt := isMaxOn_upperOpt hY_cl hF hf hx hyHat_sol
    have hry := quad_bound_of_mul_sq_le hF.mu_pos (by positivity)
      (by linarith [hQuadF x hx yOpt hyOpt_sol.1] :
        (μ / 2) * ‖yOpt - y₀‖ ^ 2 ≤ 2 * C₀ + C₀ * ‖yOpt - y₀‖)
    exact ((congrArg norm (by abel : yOpt = y₀ + (yOpt - y₀))).trans_le (norm_add_le _ _)).trans
      (add_le_add (le_refl _) hry)
  · exact ⟨0, le_refl 0, fun x hx ↦ False.elim (hX_ne ⟨x, hx⟩)⟩
/-- Uniform lower bound on `smoothPhi F f Y (ρ k) (σ k) x` across all `k : ℕ` and `x ∈ X`. -/
theorem exists_lowerBound_smoothPhi (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) (hσ : ∀ k, 0 < σ k)
    (hσ_lim : Tendsto σ atTop (𝓝 0)) (hbdd : BddBelow ((pboValue F f Y) '' X)) :
    ∃ φ_low : ℝ, ∀ k : ℕ, ∀ x ∈ X, φ_low ≤ smoothPhi F f Y (ρ k) (σ k) x := by
  obtain ⟨φ₀, hφ₀⟩ := hbdd
  obtain ⟨M, _, hM⟩ := exists_norm_upperOpt_le_of_isBounded hX_conv hX_bdd hY_cl hY_conv hF hf
  obtain ⟨S₀, hS₀⟩ := hσ_lim.bddAbove_range; set S_max := max S₀ 0
  refine ⟨φ₀ - (S_max / 2) * M ^ 2, fun k x hx ↦ ?_⟩
  nlinarith [smoothPhi_ge_pboValue_sub_norm_sq hY_cl hY_conv hF hf (hρ k) (hσ k) hx,
    (hφ₀ ⟨x, hx, rfl⟩ : φ₀ ≤ pboValue F f Y x), pow_le_pow_left₀ (norm_nonneg _) (hM x hx) 2,
    (hS₀ ⟨k, rfl⟩).trans (le_max_left S₀ 0), (hσ k).le, sq_nonneg ‖upperOpt F f Y x‖]
/-- Uniform lower bound on `smoothPhi` stated universally over all trajectories `{x^k} ⊂ X`. -/
theorem exists_lowerBound_smoothPhi_seq (hX_conv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hY_cl : IsClosed Y) (hY_conv : Convex ℝ Y) (hF : IsUpperPboObjective X Y F L_F μ)
    (hf : IsLowerPboObjective X Y f L_f) {ρ σ : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) (hσ : ∀ k, 0 < σ k)
    (hσ_lim : Tendsto σ atTop (𝓝 0)) (hbdd : BddBelow ((pboValue F f Y) '' X)) :
    ∃ φ_low : ℝ, ∀ xSeq : ℕ → E₁, (∀ k, xSeq k ∈ X) →
      ∀ k : ℕ, φ_low ≤ smoothPhi F f Y (ρ k) (σ k) (xSeq k) := by
  obtain ⟨φ_low, hφ⟩ := exists_lowerBound_smoothPhi hX_conv hX_bdd hY_cl hY_conv hF hf
    hρ hσ hσ_lim hbdd
  exact ⟨φ_low, fun xSeq hxSeq k ↦ hφ k (xSeq k) (hxSeq k)⟩
end DescentAndLowerBound
end Papers.arxiv_2509_26240
