module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant A. Joshi, Saviz Mowlavi, Mouhacine
   Benosman, "A Dual Ensemble Kalman Filter Approach to Robust Control of Nonlinear Systems: An
   Application to Partial Differential Equations", arXiv:2508.21684,
   https://arxiv.org/abs/2508.21684v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21684.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Shared Norm, Calculus, Quadratic Form, and Pseudoinverse Helpers

Shared finite-dimensional Euclidean norm, positive-definite quadratic bound, gradient chain-rule,
full-row-rank Moore–Penrose pseudoinverse, sliding-mode Lyapunov absorption, and trajectory lemmas
used across the formalization of `arXiv:2508.21684v1`.

## Main declarations

- `euclidNorm_nonneg`, `euclidNorm_sq`, `euclidNorm_eq_zero_iff`, `euclidNorm_pos_of_ne_zero`,
  `abs_dotProduct_le_euclidNorm`, `dotProduct_le_euclidNorm`, `norm_le_euclidNorm`,
  `continuous_euclidNorm`: basic Euclidean norm identities and bounds.
- `mulVec_ne_zero_of_posDef`, `posDef_lower_quad`, `posDef_upper_quad`: positive-definite
  matrix coercivity and upper quadratic bounds.
- `mul_pinv_eq_one_of_rank`, `mulVec_pinv_eq_self_of_rank`, `pythagoras_pinv_fiber`:
  right-inverse and least-norm orthogonal decomposition identities for `Matrix.pinv`.
- `hasDerivAt_of_hasGradientAt`, `continuous_of_hasGradientAt`, `hasDerivAt_dotProduct`,
  `hasDerivAt_const_mulVec`, `dotProduct_mulVec_symm`, `transpose_mulVec_dotProduct`:
  calculus and bilinear-form identities.
- `IsControlAffineTrajectory.toSliding`, `antitoneOn_and_absorb_of_pos_hasDerivAt_neg`:
  sliding-mode trajectory coercion and absorption/monotonicity for nonnegative continuous
  functions with strictly negative derivative wherever positive.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2508_21684

section SharedHelpers

variable {n m : Type*}

/-- Nonnegativity of `euclidNorm`. -/
theorem euclidNorm_nonneg [Fintype n] (x : n → ℝ) : 0 ≤ euclidNorm x := by
  rw [euclidNorm_def]
  exact norm_nonneg _

/-- Squared Euclidean norm identity `euclidNorm x ^ 2 = x ⬝ᵥ x`. -/
theorem euclidNorm_sq [Fintype n] (x : n → ℝ) : euclidNorm x ^ 2 = x ⬝ᵥ x := by
  rw [euclidNorm_def, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- Definiteness of `euclidNorm`: `euclidNorm x = 0 ↔ x = 0`. -/
theorem euclidNorm_eq_zero_iff [Fintype n] (x : n → ℝ) : euclidNorm x = 0 ↔ x = 0 := by
  rw [euclidNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ by ext i; exact congrFun (congrArg WithLp.ofLp h) i, fun h ↦ by subst h; rfl⟩

/-- Strict positivity of `euclidNorm` for nonzero coordinate vectors. -/
theorem euclidNorm_pos_of_ne_zero [Fintype n] {x : n → ℝ} (hx : x ≠ 0) : 0 < euclidNorm x :=
  lt_of_le_of_ne (euclidNorm_nonneg x) (Ne.symm ((euclidNorm_eq_zero_iff x).not.mpr hx))

/-- Cauchy–Schwarz inequality for coordinate dot products:
`|x ⬝ᵥ y| ≤ euclidNorm x * euclidNorm y`. -/
theorem abs_dotProduct_le_euclidNorm [Fintype n] (x y : n → ℝ) :
    |x ⬝ᵥ y| ≤ euclidNorm x * euclidNorm y := by
  have hinner : inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = x ⬝ᵥ y := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [← hinner, euclidNorm_def, euclidNorm_def]
  exact abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Signed Cauchy–Schwarz upper bound `x ⬝ᵥ y ≤ euclidNorm x * euclidNorm y`. -/
theorem dotProduct_le_euclidNorm [Fintype n] (x y : n → ℝ) :
    x ⬝ᵥ y ≤ euclidNorm x * euclidNorm y :=
  (le_abs_self (x ⬝ᵥ y)).trans (abs_dotProduct_le_euclidNorm x y)

/-- Sup-norm bound `‖x‖ ≤ euclidNorm x`. -/
theorem norm_le_euclidNorm [Fintype n] (x : n → ℝ) : ‖x‖ ≤ euclidNorm x := by
  rw [pi_norm_le_iff_of_nonneg (euclidNorm_nonneg x)]
  intro i
  simpa [euclidNorm_def] using PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-- Continuity of `euclidNorm`. -/
theorem continuous_euclidNorm [Fintype n] : Continuous (euclidNorm (n := n)) := by
  have h : (euclidNorm (n := n)) = fun x ↦ ‖WithLp.toLp 2 x‖ := funext euclidNorm_def
  rw [h]
  exact continuous_norm.comp (PiLp.continuous_toLp 2 _)

/-- Symmetry identity `x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x)` for a symmetric matrix `P`. -/
theorem dotProduct_mulVec_symm [Fintype n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hP.eq, Matrix.vecMul_transpose, dotProduct_comm, hP.eq]

/-- Adjoint identity `Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y)`. -/
theorem transpose_mulVec_dotProduct [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

/-- Product rule for finite coordinate dot products. -/
theorem hasDerivAt_dotProduct [Fintype n] {f g : ℝ → n → ℝ} {df dg : n → ℝ}
    {t : ℝ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  have hsum := HasDerivAt.fun_sum fun (i : n) (_ : i ∈ Finset.univ) ↦
    (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using hsum

/-- Derivative of a constant matrix acting on a differentiable curve `x : ℝ → m → ℝ`. -/
theorem hasDerivAt_const_mulVec [Finite n] [Fintype m] (M : Matrix n m ℝ)
    {x : ℝ → m → ℝ} {dx : m → ℝ} {t : ℝ} (hx : HasDerivAt x dx t) :
    HasDerivAt (fun τ ↦ M *ᵥ x τ) (M *ᵥ dx) t := by
  have := Fintype.ofFinite n
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hsum := HasDerivAt.fun_sum fun (j : m) (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_pi.mp hx j).const_mul (M i j)
  simpa only [Matrix.mulVec, dotProduct] using hsum

/-- A positive definite matrix maps nonzero vectors to nonzero vectors. -/
theorem mulVec_ne_zero_of_posDef [Fintype n] {P : Matrix n n ℝ} (hP : P.PosDef)
    {x : n → ℝ} (hx : x ≠ 0) : P *ᵥ x ≠ 0 := by
  intro h0
  exact hx (hP.mulVec_injective (h0.trans (Matrix.mulVec_zero P).symm))

/-- Lower quadratic coercivity bound for a positive definite matrix on a nonempty finite space. -/
theorem posDef_lower_quad [Fintype n] [Nonempty n] {M : Matrix n n ℝ} (hM : M.PosDef) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ z : n → ℝ, m₀ * euclidNorm z ^ 2 ≤ z ⬝ᵥ (M *ᵥ z) := by
  classical
  let f : EuclideanSpace ℝ n → ℝ := fun u ↦ u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)
  have hf_cont : Continuous f := by
    dsimp only [f, dotProduct, Matrix.mulVec]
    fun_prop
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ n) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMinOn hsphere_ne hf_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
  have hu₀_ne : u₀.ofLp ≠ 0 := by
    intro h0
    have : u₀ = 0 := by ext i; exact congrFun h0 i
    rw [this, norm_zero] at hu₀_norm
    norm_num at hu₀_norm
  have hm₀_pos : 0 < f u₀ := by
    simpa [f] using hM.dotProduct_mulVec_pos hu₀_ne
  refine ⟨f u₀, hm₀_pos, fun z ↦ ?_⟩
  by_cases hz : z = 0
  · subst hz; simp
  · set r : ℝ := euclidNorm z
    have hr_pos : 0 < r := euclidNorm_pos_of_ne_zero hz
    let u : EuclideanSpace ℝ n := r⁻¹ • WithLp.toLp 2 z
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        ← euclidNorm_def, inv_mul_cancel₀ hr_pos.ne']
    have hmin : f u₀ ≤ f u := hu₀_min hu_mem
    have hhom : f u = (r ^ 2)⁻¹ * (z ⬝ᵥ (M *ᵥ z)) := by
      dsimp only [f, u]
      have hof : (r⁻¹ • WithLp.toLp 2 z).ofLp = r⁻¹ • z := rfl
      rw [hof, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hhom] at hmin
    have hmul := (le_inv_mul_iff₀ (sq_pos_of_pos hr_pos)).mp hmin
    linarith

/-- Upper quadratic bound for a positive definite matrix on a nonempty finite space. -/
theorem posDef_upper_quad [Fintype n] [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ p₁ : ℝ, 0 < p₁ ∧ ∀ z : n → ℝ, z ⬝ᵥ (P *ᵥ z) ≤ p₁ * euclidNorm z ^ 2 := by
  classical
  let f : EuclideanSpace ℝ n → ℝ := fun u ↦ u.ofLp ⬝ᵥ (P *ᵥ u.ofLp)
  have hf_cont : Continuous f := by
    dsimp only [f, dotProduct, Matrix.mulVec]
    fun_prop
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ n) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u₁, hu₁_mem, hu₁_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMaxOn hsphere_ne hf_cont.continuousOn
  have hu₁_norm : ‖u₁‖ = 1 := mem_sphere_zero_iff_norm.mp hu₁_mem
  have hu₁_ne : u₁.ofLp ≠ 0 := by
    intro h0
    have : u₁ = 0 := by ext i; exact congrFun h0 i
    rw [this, norm_zero] at hu₁_norm
    norm_num at hu₁_norm
  have hp₁_pos : 0 < f u₁ := by
    simpa [f] using hP.dotProduct_mulVec_pos hu₁_ne
  refine ⟨f u₁, hp₁_pos, fun z ↦ ?_⟩
  by_cases hz : z = 0
  · subst hz; simp
  · set r : ℝ := euclidNorm z
    have hr_pos : 0 < r := euclidNorm_pos_of_ne_zero hz
    let u : EuclideanSpace ℝ n := r⁻¹ • WithLp.toLp 2 z
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        ← euclidNorm_def, inv_mul_cancel₀ hr_pos.ne']
    have hmax : f u ≤ f u₁ := hu₁_max hu_mem
    have hhom : f u = (r ^ 2)⁻¹ * (z ⬝ᵥ (P *ᵥ z)) := by
      dsimp only [f, u]
      have hof : (r⁻¹ • WithLp.toLp 2 z).ofLp = r⁻¹ • z := rfl
      rw [hof, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hhom] at hmax
    have hmul := (inv_mul_le_iff₀ (sq_pos_of_pos hr_pos)).mp hmax
    linarith

/-- Full row rank `B.rank = Fintype.card n` implies `B * B.pinv = 1`. -/
theorem mul_pinv_eq_one_of_rank [Fintype n] [Fintype m] [DecidableEq n]
    {B : Matrix n m ℝ} (hB : B.rank = Fintype.card n) :
    B * B.pinv = 1 := by
  have hinj : Function.Injective B.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective B).mp hB
  have hunit : IsUnit (B * Bᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective B).mpr hinj
  have hdet : IsUnit (B * Bᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv (B * Bᴴ) hdet]

/-- Vector right-inverse identity `B *ᵥ (B.pinv *ᵥ y) = y` under full row rank. -/
theorem mulVec_pinv_eq_self_of_rank [Fintype n] [Fintype m]
    {B : Matrix n m ℝ} (hB : B.rank = Fintype.card n) (y : n → ℝ) :
    B *ᵥ (B.pinv *ᵥ y) = y := by
  classical
  rw [Matrix.mulVec_mulVec, mul_pinv_eq_one_of_rank hB, Matrix.one_mulVec]

/-- Chain rule along differentiable curves `x : ℝ → (n → ℝ)` for a scalar function `V` with
Euclidean gradient `gradV`. -/
theorem hasDerivAt_of_hasGradientAt [Fintype n]
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)}
    (hgrad : ∀ z : n → ℝ,
      HasGradientAt (fun w : EuclideanSpace ℝ n ↦ V w.ofLp)
        (WithLp.toLp 2 (gradV z)) (WithLp.toLp 2 z))
    {x : ℝ → (n → ℝ)} {dx : n → ℝ} {t : ℝ} (hx : HasDerivAt x dx t) :
    HasDerivAt (fun τ ↦ V (x τ)) (gradV (x t) ⬝ᵥ dx) t := by
  have hcurve : HasDerivAt (fun τ ↦ WithLp.toLp 2 (x τ)) (WithLp.toLp 2 dx) t :=
    (EuclideanSpace.equiv n ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hx
  have hcomp := (hgrad (x t)).hasFDerivAt.comp_hasDerivAt t hcurve
  refine hcomp.congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- Continuity of `V : (n → ℝ) → ℝ` from everywhere differentiability on `EuclideanSpace ℝ n`. -/
theorem continuous_of_hasGradientAt [Fintype n]
    {V : (n → ℝ) → ℝ} {gradV : (n → ℝ) → (n → ℝ)}
    (hgrad : ∀ z : n → ℝ,
      HasGradientAt (fun w : EuclideanSpace ℝ n ↦ V w.ofLp)
        (WithLp.toLp 2 (gradV z)) (WithLp.toLp 2 z)) :
    Continuous V := by
  have hcontE : Continuous (fun w : EuclideanSpace ℝ n ↦ V w.ofLp) := by
    rw [continuous_iff_continuousAt]
    intro w
    exact (hgrad w.ofLp).hasFDerivAt.continuousAt
  exact hcontE.comp (PiLp.continuous_toLp 2 _)

/-- Every classical closed-loop trajectory `IsControlAffineTrajectory` is also a
`IsSlidingControlAffineTrajectory`. -/
theorem IsControlAffineTrajectory.toSliding [Finite n] [Fintype m]
    {sys : ControlAffineSystem n m} {u : ℝ → (n → ℝ) → (m → ℝ)} {x : ℝ → (n → ℝ)}
    (hx : IsControlAffineTrajectory sys u x) :
    IsSlidingControlAffineTrajectory sys u x := by
  have := Fintype.ofFinite n
  rw [isControlAffineTrajectory_iff] at hx
  rw [isSlidingControlAffineTrajectory_iff]
  refine ⟨fun t ht ↦ ?_, fun t ht _ ↦ hx t ht⟩
  exact continuousWithinAt_pi.mpr fun i ↦
    (hasDerivAt_pi.mp (hx t ht) i).continuousAt.continuousWithinAt

/-- Orthogonal Pythagoras decomposition along a fiber `B *ᵥ w = target` relative to the
minimum-norm Moore–Penrose solution `v = B.pinv *ᵥ target`. -/
theorem pythagoras_pinv_fiber [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) (target : n → ℝ) {w : m → ℝ} (hw : B *ᵥ w = target) :
    let v : m → ℝ := B.pinv *ᵥ target
    euclidNorm w ^ 2 = euclidNorm v ^ 2 + euclidNorm (w - v) ^ 2 := by
  intro v
  have hv_eq : v = B.pinv *ᵥ (B *ᵥ w) := by rw [hw]
  have hproj : B.pinv *ᵥ (B *ᵥ v) = v := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.pinv_mul_self_mul_pinv]
  have hsymm : (B.pinv * B)ᵀ = B.pinv * B := by
    simpa [Matrix.IsHermitian] using Matrix.isHermitian_pinv_mul B
  have horth : v ⬝ᵥ (w - v) = 0 := by
    have h1 : (B.pinv * B) *ᵥ v = v := by rwa [← Matrix.mulVec_mulVec]
    have h2 : (B.pinv * B) *ᵥ (w - v) = 0 := by
      rw [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← hv_eq, h1, sub_self]
    calc
      v ⬝ᵥ (w - v) = (w - v) ⬝ᵥ ((B.pinv * B) *ᵥ v) := by rw [h1, dotProduct_comm]
      _ = (w - v) ᵥ* (B.pinv * B) ⬝ᵥ v := Matrix.dotProduct_mulVec (w - v) (B.pinv * B) v
      _ = v ⬝ᵥ ((B.pinv * B)ᵀ *ᵥ (w - v)) := by
            rw [dotProduct_comm, Matrix.mulVec_transpose]
      _ = v ⬝ᵥ ((B.pinv * B) *ᵥ (w - v)) := by rw [hsymm]
      _ = 0 := by rw [h2, dotProduct_zero]
  have hw_decomp : w = v + (w - v) := (add_sub_cancel v w).symm
  rw [euclidNorm_sq, euclidNorm_sq, euclidNorm_sq]
  conv_lhs => rw [hw_decomp]
  simp only [add_dotProduct, dotProduct_add]
  rw [dotProduct_comm (w - v) v, horth]
  ring

/-- A nonnegative continuous function `v` on `[0, ∞)` whose derivative is strictly negative at every
point where `v(t) > 0` is both absorbing at `0` (`v t₀ = 0 → ∀ t ≥ t₀, v t = 0`) and antitone on
`[0, ∞)`. This handles sliding-mode trajectories without requiring differentiability at `0`. -/
theorem antitoneOn_and_absorb_of_pos_hasDerivAt_neg {v : ℝ → ℝ}
    (hv_nonneg : ∀ t : ℝ, 0 ≤ v t) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_neg : ∀ t : ℝ, 0 ≤ t → 0 < v t → ∃ dv : ℝ, HasDerivAt v dv t ∧ dv < 0) :
    (∀ t₀ : ℝ, 0 ≤ t₀ → v t₀ = 0 → ∀ t : ℝ, t₀ ≤ t → v t = 0) ∧
    AntitoneOn v (Set.Ici 0) := by
  classical
  have hv_absorb : ∀ t₀ : ℝ, 0 ≤ t₀ → v t₀ = 0 → ∀ t : ℝ, t₀ ≤ t → v t = 0 := by
    intro t₀ ht₀ hvt₀ t₁ ht₁
    by_contra hne
    have hvt₁_pos : 0 < v t₁ := lt_of_le_of_ne (hv_nonneg t₁) (Ne.symm hne)
    have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₁ (fun h ↦ hne (h ▸ hvt₀))
    let S : Set ℝ := Set.Icc t₀ t₁ ∩ {s | v s = 0}
    have hv_cont_Icc : ContinuousOn v (Set.Icc t₀ t₁) :=
      hv_cont.mono (fun _ hs ↦ le_trans ht₀ hs.1)
    have hS_closed : IsClosed S :=
      hv_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hS_compact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
    have ht_star_mem : sSup S ∈ S :=
      hS_compact.sSup_mem ⟨t₀, ⟨⟨le_rfl, le_of_lt ht₀_lt_t₁⟩, hvt₀⟩⟩
    set t_star : ℝ := sSup S
    have ht_star_lt_t₁ : t_star < t₁ :=
      lt_of_le_of_ne ht_star_mem.1.2 (fun h ↦ hne (h ▸ ht_star_mem.2))
    have hv_pos_on_Ioo : ∀ s ∈ Set.Ioo t_star t₁, 0 < v s := by
      intro s hs
      refine lt_of_le_of_ne (hv_nonneg s) (fun hvs0 ↦ ?_)
      have hs_mem : s ∈ S :=
        ⟨⟨le_trans ht_star_mem.1.1 (le_of_lt hs.1), le_of_lt hs.2⟩, hvs0.symm⟩
      linarith [le_csSup hS_compact.bddAbove hs_mem, hs.1]
    let dv_fn : ℝ → ℝ := fun s ↦
      if hs : s ∈ Set.Ioo t_star t₁ then
        Classical.choose (hv_neg s
          (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hs.1))) (hv_pos_on_Ioo s hs))
      else 0
    obtain ⟨c, hc_mem, hc_slope⟩ :=
      exists_hasDerivAt_eq_slope v dv_fn ht_star_lt_t₁
        (hv_cont_Icc.mono (Set.Icc_subset_Icc_left ht_star_mem.1.1))
        (fun s hs ↦ by
          simp only [dv_fn, hs, dite_true]
          exact (Classical.choose_spec (hv_neg s
            (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hs.1)))
            (hv_pos_on_Ioo s hs))).1)
    have hdvc_neg : dv_fn c < 0 := by
      simp only [dv_fn, hc_mem, dite_true]
      exact (Classical.choose_spec (hv_neg c
        (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hc_mem.1)))
        (hv_pos_on_Ioo c hc_mem))).2
    rw [ht_star_mem.2, sub_zero] at hc_slope
    have hslope_pos : 0 < v t₁ / (t₁ - t_star) :=
      div_pos hvt₁_pos (sub_pos.mpr ht_star_lt_t₁)
    linarith
  refine ⟨hv_absorb, fun t₀ ht₀ t₁ ht₁ ht₀₁ ↦ ?_⟩
  by_contra! hlt
  by_cases hvt₀ : v t₀ = 0
  · exact absurd (hv_absorb t₀ ht₀ hvt₀ t₁ ht₀₁) (by linarith)
  · have hvt₀_pos : 0 < v t₀ := lt_of_le_of_ne (hv_nonneg t₀) (Ne.symm hvt₀)
    have ht₀_lt_t₁ : t₀ < t₁ :=
      lt_of_le_of_ne ht₀₁ (fun h ↦ by subst h; exact lt_irrefl _ hlt)
    let S : Set ℝ := Set.Icc t₀ t₁ ∩ {s | v s ≤ v t₀}
    have hv_cont_Icc : ContinuousOn v (Set.Icc t₀ t₁) :=
      hv_cont.mono (fun _ hs ↦ le_trans ht₀ hs.1)
    have hS_closed : IsClosed S :=
      hv_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_compact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
    have ht_star_mem : sSup S ∈ S :=
      hS_compact.sSup_mem ⟨t₀, ⟨⟨le_rfl, ht₀₁⟩, le_refl (v t₀)⟩⟩
    set t_star : ℝ := sSup S
    have hts : v t_star ≤ v t₀ := ht_star_mem.2
    have ht_star_lt_t₁ : t_star < t₁ :=
      lt_of_le_of_ne ht_star_mem.1.2 (fun h ↦ by linarith [h ▸ hts])
    have hv_pos_on_Ioo : ∀ s ∈ Set.Ioo t_star t₁, 0 < v s := by
      intro s hs
      by_contra! hle
      have hs_mem : s ∈ S :=
        ⟨⟨le_trans ht_star_mem.1.1 (le_of_lt hs.1), le_of_lt hs.2⟩,
          hle.trans hvt₀_pos.le⟩
      linarith [le_csSup hS_compact.bddAbove hs_mem, hs.1]
    let dv_fn : ℝ → ℝ := fun s ↦
      if hs : s ∈ Set.Ioo t_star t₁ then
        Classical.choose (hv_neg s
          (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hs.1))) (hv_pos_on_Ioo s hs))
      else 0
    obtain ⟨c, hc_mem, hc_slope⟩ :=
      exists_hasDerivAt_eq_slope v dv_fn ht_star_lt_t₁
        (hv_cont_Icc.mono (Set.Icc_subset_Icc_left ht_star_mem.1.1))
        (fun s hs ↦ by
          simp only [dv_fn, hs, dite_true]
          exact (Classical.choose_spec (hv_neg s
            (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hs.1)))
            (hv_pos_on_Ioo s hs))).1)
    have hdvc_neg : dv_fn c < 0 := by
      simp only [dv_fn, hc_mem, dite_true]
      exact (Classical.choose_spec (hv_neg c
        (le_trans ht₀ (le_trans ht_star_mem.1.1 (le_of_lt hc_mem.1)))
        (hv_pos_on_Ioo c hc_mem))).2
    have hslope_pos : 0 < (v t₁ - v t_star) / (t₁ - t_star) :=
      div_pos (by linarith) (sub_pos.mpr ht_star_lt_t₁)
    linarith

end SharedHelpers

end Papers.arxiv_2508_21684
