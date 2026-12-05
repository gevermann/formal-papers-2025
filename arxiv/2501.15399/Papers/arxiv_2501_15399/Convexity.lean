module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Bong Nguyen, Huu-Quang Nguyen, "A new
   separable property of the joint numerical range of quadratic functions and its applications
   to the Smallest Enclosing Ball Problem", arXiv:2501.15399, https://arxiv.org/abs/2501.15399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15399.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Convexity Characterization of the Joint Numerical Range

Characterization of when the joint numerical range `jointQuadRange a θ aᵢ θᵢ` of monic
quadratic functions on `EuclideanSpace ℝ (Fin n)` is convex (`arXiv:2501.15399`, Section 2):

1. **Quadratic-linear joint range**: `quadLinearRange a aᵢ` is the image of
   `x ↦ (‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ, ⟪aᵢ 0, x⟫_ℝ, ..., ⟪aᵢ (m - 1), x⟫_ℝ)`. When `m ≤ n - 1`,
   `quadLinearRange a aᵢ` is both closed and convex (`isClosed_and_convex_quadLinearRange`).
2. **Necessary and sufficient convexity criterion**: for `n ≥ 1`, `jointQuadRange a θ aᵢ θᵢ` is
   convex if and only if the shifted centers `{aᵢ i - a | i : Fin m}` span a proper subspace of
   `EuclideanSpace ℝ (Fin n)`, equivalently `Module.finrank ℝ (Submodule.span ℝ ...) ≤ n - 1`
   (`convex_jointQuadRange_iff`) or `< n` (`convex_jointQuadRange_iff_lt`).
3. **Non-convex planar witness**: in `EuclideanSpace ℝ (Fin 2)` with `a = (1, 1)`, `a₁ = (0, 1)`,
   and `a₂ = (1, 0)`, the span has dimension `2`, `(1, 0, 0)` is omitted from the joint range,
   and `jointQuadRange a 0 aᵢ 0` is not convex (`not_convex_jointQuadRange_fin_two_example`).

## Main declarations

- `Papers.arxiv_2501_15399.quadLinearRange`, `quadLinearRange_def`, `mem_quadLinearRange_iff`.
- `Papers.arxiv_2501_15399.isClosed_and_convex_quadLinearRange`.
- `Papers.arxiv_2501_15399.convex_jointQuadRange_iff`,
  `Papers.arxiv_2501_15399.convex_jointQuadRange_iff_lt`.
- `Papers.arxiv_2501_15399.not_convex_jointQuadRange_fin_two_example`.

## Source correspondence

Results from Section 2 of `arXiv:2501.15399`:
- Lemma 1: `isClosed_and_convex_quadLinearRange`.
- Theorem 1: `convex_jointQuadRange_iff`, `convex_jointQuadRange_iff_lt`.
- Example 1: `not_convex_jointQuadRange_fin_two_example`.
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2501_15399

/-! ### Quadratic-Linear Joint Range -/

section QuadLinearRange

/-- The joint range of one monic quadratic function and `m` linear functionals on
`EuclideanSpace ℝ (Fin n)`:
`x ↦ consEuclidean (‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ) (fun i ↦ ⟪aᵢ i, x⟫_ℝ)`. -/
def quadLinearRange {n m : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
    consEuclidean (‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ) (fun i ↦ ⟪aᵢ i, x⟫_ℝ)

/-- Definitional expansion of `quadLinearRange`. -/
lemma quadLinearRange_def {n m : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) :
    quadLinearRange a aᵢ =
      Set.range fun x : EuclideanSpace ℝ (Fin n) ↦
        consEuclidean (‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ) (fun i ↦ ⟪aᵢ i, x⟫_ℝ) := by
  rfl

/-- Membership characterization for `quadLinearRange`. -/
@[simp, grind =]
lemma mem_quadLinearRange_iff {n m : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    {aᵢ : Fin m → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin (m + 1))} :
    z ∈ quadLinearRange a aᵢ ↔
      ∃ x : EuclideanSpace ℝ (Fin n),
        consEuclidean (‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ) (fun i ↦ ⟪aᵢ i, x⟫_ℝ) = z := by
  rfl

private lemma exists_unit_orthogonal_of_finrank_lt {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW : Module.finrank ℝ W < Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ u ∈ Wᗮ, ‖u‖ = 1 := by
  have hW_ne_top : W ≠ ⊤ := by
    rintro rfl
    rw [finrank_top] at hW
    exact lt_irrefl _ hW
  have hW_fin : FiniteDimensional ℝ W := FiniteDimensional.finiteDimensional_submodule W
  have hW_comp : CompleteSpace W :=
    completeSpace_coe_iff_isComplete.mpr W.isComplete_of_finiteDimensional
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hW_orth_ne_bot : Wᗮ ≠ ⊥ := by
    intro hbot
    apply hW_ne_top
    rw [← W.orthogonal_orthogonal, hbot, eq_top_iff]
    intro x _
    rw [Submodule.mem_orthogonal']
    intro y hy
    simp only [Submodule.mem_bot] at hy
    rw [hy, inner_zero_right]
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne_bot
  refine ⟨‖v‖⁻¹ • v, Wᗮ.smul_mem _ hv_mem, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]

private lemma convex_quadLinearRange_of_unit_orthogonal {n m : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) (aᵢ : Fin m → EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu_orth : ∀ i : Fin m, ⟪aᵢ i, u⟫_ℝ = 0) (hu_norm : ‖u‖ = 1) :
    Convex ℝ (quadLinearRange a aᵢ) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ p q hp hq hpq
  rw [mem_quadLinearRange_iff]
  let z₀ : EuclideanSpace ℝ (Fin n) := p • x + q • y
  let b : ℝ := ⟪z₀ - a, u⟫_ℝ
  let d : ℝ := p * q * ‖x - y‖ ^ 2
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg hp hq) (sq_nonneg _)
  let t : ℝ := Real.sqrt (b ^ 2 + d) - b
  refine ⟨z₀ + t • u, ?_⟩
  rw [← consEuclidean_smul, ← consEuclidean_smul, ← consEuclidean_add]
  congr 1
  · have hquad_comb :
        p * (‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ) + q * (‖y‖ ^ 2 - 2 * ⟪a, y⟫_ℝ) =
          ‖z₀‖ ^ 2 - 2 * ⟪a, z₀⟫_ℝ + d := by
      have hz₀_sq : ‖z₀‖ ^ 2 =
          p ^ 2 * ‖x‖ ^ 2 + 2 * p * q * ⟪x, y⟫_ℝ + q ^ 2 * ‖y‖ ^ 2 := by
        simp only [z₀, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hp,
          Real.norm_of_nonneg hq, real_inner_smul_left, real_inner_smul_right]
        ring
      have hxy_sq : d = p * q * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by
        simp only [d, norm_sub_sq_real]
      have ha_lin : ⟪a, z₀⟫_ℝ = p * ⟪a, x⟫_ℝ + q * ⟪a, y⟫_ℝ := by
        simp only [z₀, inner_add_right, real_inner_smul_right]
      have hpx : p ^ 2 * ‖x‖ ^ 2 + p * q * ‖x‖ ^ 2 = p * ‖x‖ ^ 2 := by
        calc
          p ^ 2 * ‖x‖ ^ 2 + p * q * ‖x‖ ^ 2 = p * (p + q) * ‖x‖ ^ 2 := by ring
          _ = p * 1 * ‖x‖ ^ 2 := by rw [hpq]
          _ = p * ‖x‖ ^ 2 := by ring
      have hqy : q ^ 2 * ‖y‖ ^ 2 + p * q * ‖y‖ ^ 2 = q * ‖y‖ ^ 2 := by
        calc
          q ^ 2 * ‖y‖ ^ 2 + p * q * ‖y‖ ^ 2 = q * (p + q) * ‖y‖ ^ 2 := by ring
          _ = q * 1 * ‖y‖ ^ 2 := by rw [hpq]
          _ = q * ‖y‖ ^ 2 := by ring
      linarith [hz₀_sq, hxy_sq, ha_lin, hpx, hqy]
    have hshift :
        ‖z₀ + t • u‖ ^ 2 - 2 * ⟪a, z₀ + t • u⟫_ℝ =
          (t + b) ^ 2 - b ^ 2 + (‖z₀‖ ^ 2 - 2 * ⟪a, z₀⟫_ℝ) := by
      have h1 : ‖z₀ + t • u‖ ^ 2 = ‖z₀‖ ^ 2 + 2 * t * ⟪z₀, u⟫_ℝ + t ^ 2 := by
        rw [norm_add_sq_real, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right]
        ring
      have h2 : ⟪a, z₀ + t • u⟫_ℝ = ⟪a, z₀⟫_ℝ + t * ⟪a, u⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right]
      have hb : b = ⟪z₀, u⟫_ℝ - ⟪a, u⟫_ℝ := by
        simp only [b, inner_sub_left]
      rw [h1, h2, hb]
      ring
    have hsqrt : (t + b) ^ 2 = b ^ 2 + d := by
      have htb : t + b = Real.sqrt (b ^ 2 + d) := sub_add_cancel _ _
      rw [htb, Real.sq_sqrt (add_nonneg (sq_nonneg _) hd)]
    linarith
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z₀, inner_add_right,
      real_inner_smul_right, hu_orth i, mul_zero, add_zero]

private lemma isClosed_quadLinearRange_of_unit_orthogonal {n m : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) (aᵢ : Fin m → EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu_orth : u ∈ (Submodule.span ℝ (Set.range aᵢ))ᗮ)
    (hu_norm : ‖u‖ = 1) :
    IsClosed (quadLinearRange a aᵢ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range aᵢ)
  have hW_fin : FiniteDimensional ℝ W := FiniteDimensional.finiteDimensional_submodule W
  have hW_comp : CompleteSpace W :=
    completeSpace_coe_iff_isComplete.mpr W.isComplete_of_finiteDimensional
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let L : W →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w i ↦ ⟪aᵢ i, (w : E)⟫_ℝ
      map_add' := fun w₁ w₂ ↦ by
        ext i
        simp [inner_add_right]
      map_smul' := fun c w ↦ by
        ext i
        simp [real_inner_smul_right] }
  have hL_ker : LinearMap.ker L = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hw_orth : (w : E) ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      induction hv using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨i, rfl⟩ := hmem
        exact congr_fun hw i
      | zero => simp
      | add x y _ _ hx hy => simp [inner_add_left, hx, hy]
      | smul c x _ hx => simp [real_inner_smul_left, hx]
    have hw_bot : (w : E) ∈ (⊥ : Submodule ℝ E) :=
      W.orthogonal_disjoint.le_bot ⟨w.2, hw_orth⟩
    exact Subtype.ext (by simpa using hw_bot)
  obtain ⟨L_inv, hL_inv⟩ := L.exists_leftInverse_of_injective hL_ker
  let L_invC : (Fin m → ℝ) →L[ℝ] W := L_inv.toContinuousLinearMap
  let aW : E := W.starProjection a
  let aP : E := a - aW
  have haW_mem : aW ∈ W := W.starProjection_apply_mem a
  have haP_orth : aP ∈ Wᗮ := W.sub_starProjection_mem_orthogonal a
  have hchar : quadLinearRange a aᵢ =
      {z : EuclideanSpace ℝ (Fin (m + 1)) | (fun i ↦ z i.succ) ∈ LinearMap.range L} ∩
      {z : EuclideanSpace ℝ (Fin (m + 1)) |
        ‖(L_invC (fun i ↦ z i.succ) : E) - aW‖ ^ 2 - ‖a‖ ^ 2 ≤ z 0} := by
    ext z
    simp only [mem_quadLinearRange_iff, mem_inter_iff, Set.mem_ofPred_eq, LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      let xW : W := W.orthogonalProjectionOnto x
      let xP : E := x - (xW : E)
      have hxP_orth : xP ∈ Wᗮ := by
        simp [xP, xW, Submodule.coe_orthogonalProjectionOnto_apply]
      have hLxW : L xW = fun i ↦ ⟪aᵢ i, x⟫_ℝ := by
        ext i
        have hai_mem : aᵢ i ∈ W := Submodule.subset_span ⟨i, rfl⟩
        have hzero : ⟪aᵢ i, xP⟫_ℝ = 0 := (Submodule.mem_orthogonal W xP).mp hxP_orth (aᵢ i) hai_mem
        have hx_eq : x = (xW : E) + xP := (add_sub_cancel (xW : E) x).symm
        conv_rhs => rw [hx_eq, inner_add_right, hzero, add_zero]
        rfl
      refine ⟨⟨xW, by simpa using hLxW⟩, ?_⟩
      have hLinv_val : L_invC (fun i ↦ ⟪aᵢ i, x⟫_ℝ) = xW := by
        change L_inv (fun i ↦ ⟪aᵢ i, x⟫_ℝ) = xW
        rw [← hLxW]
        exact LinearMap.congr_fun hL_inv xW
      simp only [consEuclidean_zero, consEuclidean_succ, hLinv_val]
      have hquad : ‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ = ‖x - a‖ ^ 2 - ‖a‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]
        ring
      have hsplit : x - a = ((xW : E) - aW) + (xP - aP) := by
        simp only [xP, aP]
        abel
      have horth_diff : ⟪(xW : E) - aW, xP - aP⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal W (xP - aP)).mp (Wᗮ.sub_mem hxP_orth haP_orth)
          ((xW : E) - aW) (W.sub_mem xW.2 haW_mem)
      have hpyth : ‖x - a‖ ^ 2 = ‖(xW : E) - aW‖ ^ 2 + ‖xP - aP‖ ^ 2 := by
        rw [hsplit, norm_add_sq_real, horth_diff]
        ring
      linarith [sq_nonneg ‖xP - aP‖]
    · rintro ⟨⟨xW, hxW⟩, hineq⟩
      let r : ℝ := z 0 - (‖(L_invC (fun i ↦ z i.succ) : E) - aW‖ ^ 2 - ‖a‖ ^ 2)
      have hr : 0 ≤ r := sub_nonneg.mpr hineq
      have hLinv_eq : L_invC (fun i ↦ z i.succ) = xW := by
        change L_inv (fun i ↦ z i.succ) = xW
        rw [← hxW]
        exact LinearMap.congr_fun hL_inv xW
      let xP : E := aP + Real.sqrt r • u
      have hxP_orth : xP ∈ Wᗮ := Wᗮ.add_mem haP_orth (Wᗮ.smul_mem _ hu_orth)
      let x : E := (xW : E) + xP
      refine ⟨x, ?_⟩
      have hfirst : ‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ = z 0 := by
        have hquad : ‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ = ‖x - a‖ ^ 2 - ‖a‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_comm]
          ring
        have hsplit : x - a = ((xW : E) - aW) + Real.sqrt r • u := by
          simp only [x, xP, aP]
          abel
        have horth_diff : ⟪(xW : E) - aW, Real.sqrt r • u⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal W (Real.sqrt r • u)).mp (Wᗮ.smul_mem _ hu_orth)
            ((xW : E) - aW) (W.sub_mem xW.2 haW_mem)
        have hpyth : ‖x - a‖ ^ 2 = ‖(xW : E) - aW‖ ^ 2 + ‖Real.sqrt r • u‖ ^ 2 := by
          rw [hsplit, norm_add_sq_real, horth_diff]
          ring
        have hru : ‖Real.sqrt r • u‖ ^ 2 = r := by
          rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg r),
            Real.sq_sqrt hr]
        rw [hquad, hpyth, hru, ← hLinv_eq]
        dsimp [r]
        ring
      have hsucc : (fun i : Fin m ↦ ⟪aᵢ i, x⟫_ℝ) = fun i : Fin m ↦ z i.succ := by
        ext i
        have hai_mem : aᵢ i ∈ W := Submodule.subset_span ⟨i, rfl⟩
        have hzero : ⟪aᵢ i, xP⟫_ℝ = 0 := (Submodule.mem_orthogonal W xP).mp hxP_orth (aᵢ i) hai_mem
        rw [show x = (xW : E) + xP from rfl, inner_add_right, hzero, add_zero]
        exact congr_fun hxW i
      rw [hfirst, hsucc, consEuclidean_eta]
  rw [hchar]
  have htail_cont : Continuous fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ fun i : Fin m ↦ z i.succ :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i.succ
  refine IsClosed.inter ?_ ?_
  · exact (LinearMap.range L).isClosed_of_finiteDimensional.preimage htail_cont
  · have hleft_cont : Continuous fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖(L_invC (fun i ↦ z i.succ) : E) - aW‖ ^ 2 - ‖a‖ ^ 2 :=
      ((W.subtypeL.comp L_invC).continuous.comp htail_cont |>.sub continuous_const).norm.pow 2
        |>.sub continuous_const
    exact isClosed_le hleft_cont (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) 0)

/-- When `m ≤ n - 1` (with `n ≥ 1`), the quadratic-linear joint numerical range
`quadLinearRange a aᵢ` is closed and convex. -/
theorem isClosed_and_convex_quadLinearRange {n m : ℕ} [NeZero n] (hm : m ≤ n - 1)
    (a : EuclideanSpace ℝ (Fin n)) (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsClosed (quadLinearRange a aᵢ) ∧ Convex ℝ (quadLinearRange a aᵢ) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range aᵢ)
  have hW_lt : Module.finrank ℝ W < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    have hle : Module.finrank ℝ W ≤ m := by
      have hcard : (Set.range aᵢ).toFinset.card ≤ m := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le.trans (by simp)
      exact (finrank_span_le_card (Set.range aᵢ)).trans hcard
    have hn_pos : 0 < n := NeZero.pos n
    omega
  obtain ⟨u, hu_orth, hu_norm⟩ := exists_unit_orthogonal_of_finrank_lt W hW_lt
  have hu_coord : ∀ i : Fin m, ⟪aᵢ i, u⟫_ℝ = 0 := fun i ↦
    (Submodule.mem_orthogonal W u).mp hu_orth (aᵢ i) (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨isClosed_quadLinearRange_of_unit_orthogonal a aᵢ hu_orth hu_norm,
    convex_quadLinearRange_of_unit_orthogonal a aᵢ hu_coord hu_norm⟩

end QuadLinearRange

/-! ### Convexity Characterization of the Joint Quadratic Range -/

section JointQuadConvexity

/-- For `n ≥ 1`, the joint quadratic numerical range `jointQuadRange a θ aᵢ θᵢ` is convex if and
only if `Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) ≤ n - 1`. -/
theorem convex_jointQuadRange_iff {n m : ℕ} [NeZero n] (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ) :
    Convex ℝ (jointQuadRange a θ aᵢ θᵢ) ↔
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) ≤ n - 1 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)
  change Convex ℝ (jointQuadRange a θ aᵢ θᵢ) ↔ Module.finrank ℝ W ≤ n - 1
  constructor
  · intro hconv
    by_contra! hgt
    have hW_top : W = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hle : Module.finrank ℝ W ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
        Submodule.finrank_le W
      rw [finrank_euclideanSpace_fin] at hle ⊢
      have hn_pos : 0 < n := NeZero.pos n
      omega
    let F_lin : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      { toFun := fun z ↦ consEuclidean (z 0) (fun i ↦ z i.succ + z 0)
        map_add' := fun x y ↦ by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp [add_add_add_comm]
        map_smul' := fun c x ↦ by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp [mul_add] }
    let F : EuclideanSpace ℝ (Fin (m + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      { toFun := fun z ↦ consEuclidean (z 0 + θ) (fun i ↦ z i.succ + z 0 - (θᵢ i - θ))
        linear := F_lin
        map_vadd' := fun z v ↦ by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [F_lin]
            ring
          · intro j
            simp [F_lin]
            ring }
    let D : Set (EuclideanSpace ℝ (Fin (m + 1))) := F '' jointQuadRange a θ aᵢ θᵢ
    have hD_conv : Convex ℝ D := hconv.affine_image F
    have hF_apply : ∀ x : EuclideanSpace ℝ (Fin n),
        F (jointQuadMap a θ aᵢ θᵢ x) =
          consEuclidean (-‖x‖ ^ 2 + 2 * ⟪a, x⟫_ℝ) (fun i ↦ -2 * ⟪aᵢ i - a, x⟫_ℝ) := fun x ↦ by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp only [F, AffineMap.coe_mk, consEuclidean_zero, jointQuadMap_apply, unitQuad_apply]
        ring
      · intro j
        simp only [F, AffineMap.coe_mk, consEuclidean_succ, jointQuadMap_apply, consEuclidean_zero,
          unitQuad_apply, inner_sub_left]
        ring
    let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
    have hv_norm : ‖v‖ = 1 := by simp [v]
    have hp₁ : consEuclidean (-‖v‖ ^ 2 + 2 * ⟪a, v⟫_ℝ) (fun i ↦ -2 * ⟪aᵢ i - a, v⟫_ℝ) ∈ D :=
      ⟨jointQuadMap a θ aᵢ θᵢ v, ⟨v, rfl⟩, hF_apply v⟩
    have hp₂ : consEuclidean (-‖-v‖ ^ 2 + 2 * ⟪a, -v⟫_ℝ) (fun i ↦ -2 * ⟪aᵢ i - a, -v⟫_ℝ) ∈ D :=
      ⟨jointQuadMap a θ aᵢ θᵢ (-v), ⟨-v, rfl⟩, hF_apply (-v)⟩
    have hmid_mem :
        (1 / 2 : ℝ) • consEuclidean (-‖v‖ ^ 2 + 2 * ⟪a, v⟫_ℝ) (fun i ↦ -2 * ⟪aᵢ i - a, v⟫_ℝ) +
        (1 / 2 : ℝ) • consEuclidean (-‖-v‖ ^ 2 + 2 * ⟪a, -v⟫_ℝ) (fun i ↦ -2 * ⟪aᵢ i - a, -v⟫_ℝ) ∈
          D :=
      hD_conv hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
    have hmid_eq :
        (1 / 2 : ℝ) • consEuclidean (-‖v‖ ^ 2 + 2 * ⟪a, v⟫_ℝ) (fun i ↦ -2 * ⟪aᵢ i - a, v⟫_ℝ) +
        (1 / 2 : ℝ) • consEuclidean (-‖-v‖ ^ 2 + 2 * ⟪a, -v⟫_ℝ) (fun i ↦ -2 * ⟪aᵢ i - a, -v⟫_ℝ) =
          consEuclidean (-1) 0 := by
      rw [← consEuclidean_smul, ← consEuclidean_smul, ← consEuclidean_add]
      congr 1
      · simp only [norm_neg, hv_norm, one_pow, inner_neg_right]
        ring
      · ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, inner_neg_right]
        ring
    rw [hmid_eq] at hmid_mem
    obtain ⟨x, ⟨y, rfl⟩, hy⟩ := hmid_mem
    rw [hF_apply] at hy
    have hy₀ : -‖y‖ ^ 2 + 2 * ⟪a, y⟫_ℝ = -1 := by
      have := congr_arg (fun z ↦ z 0) hy
      simpa using this
    have hyᵢ : ∀ i : Fin m, ⟪aᵢ i - a, y⟫_ℝ = 0 := fun i ↦ by
      have := congr_arg (fun z ↦ z i.succ) hy
      simp only [consEuclidean_succ, Pi.zero_apply] at this
      linarith
    have hy_orth : y ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨i, rfl⟩ := hmem
        exact hyᵢ i
      | zero => simp
      | add u₁ u₂ _ _ hu₁ hu₂ => simp [inner_add_left, hu₁, hu₂]
      | smul c u₁ _ hu₁ => simp [real_inner_smul_left, hu₁]
    have hy_self : ⟪y, y⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal W y).mp hy_orth y (hW_top ▸ Submodule.mem_top)
    have hy_zero : y = 0 := inner_self_eq_zero.mp hy_self
    rw [hy_zero] at hy₀
    norm_num at hy₀
  · intro hp
    let p : ℕ := Module.finrank ℝ W
    let b : Module.Basis (Fin p) ℝ W := Module.finBasis ℝ W
    let bVec : Fin p → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ (2 : ℝ) • (b j : EuclideanSpace ℝ (Fin n))
    have hC_conv : Convex ℝ (quadLinearRange a bVec) :=
      (isClosed_and_convex_quadLinearRange hp a bVec).2
    let α : Fin m → Fin p → ℝ := fun i j ↦
      b.repr ⟨aᵢ i - a, Submodule.subset_span ⟨i, rfl⟩⟩ j
    have hα_sum : ∀ i : Fin m,
        ∑ j : Fin p, α i j • (b j : EuclideanSpace ℝ (Fin n)) = aᵢ i - a := fun i ↦ by
      have hrepr : ∑ j : Fin p, α i j • b j = ⟨aᵢ i - a, Submodule.subset_span ⟨i, rfl⟩⟩ :=
        b.sum_repr ⟨aᵢ i - a, Submodule.subset_span ⟨i, rfl⟩⟩
      simpa using congr_arg Subtype.val hrepr
    have hlin_sum : ∀ (k : Fin m) (x : EuclideanSpace ℝ (Fin n)),
        ∑ j : Fin p, α k j * (2 * ⟪(b j : EuclideanSpace ℝ (Fin n)), x⟫_ℝ) =
          2 * ⟪aᵢ k - a, x⟫_ℝ := fun k x ↦ by
      rw [← hα_sum k, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left]
      ring
    let A_lin : EuclideanSpace ℝ (Fin (p + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      { toFun := fun w ↦
          consEuclidean (-w 0) (fun i ↦ w 0 - ∑ j : Fin p, α i j * w j.succ)
        map_add' := fun u v ↦ by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
            ring
          · intro k
            simp only [consEuclidean_succ, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
            ring
        map_smul' := fun c u ↦ by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro k
            simp only [consEuclidean_succ, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hsum : ∑ j : Fin p, α k j * (c * u j.succ) =
                c * ∑ j : Fin p, α k j * u j.succ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
            rw [hsum]
            ring }
    let A : EuclideanSpace ℝ (Fin (p + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      { toFun := fun w ↦
          consEuclidean (-w 0 - θ) (fun i ↦ w 0 - (∑ j : Fin p, α i j * w j.succ) + θᵢ i)
        linear := A_lin
        map_vadd' := fun w v ↦ by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [A_lin]
            ring
          · intro k
            simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk, vadd_eq_add, consEuclidean_succ,
              PiLp.add_apply, mul_add, Finset.sum_add_distrib]
            ring }
    have himg : A '' quadLinearRange a bVec = jointQuadRange a θ aᵢ θᵢ := by
      ext z
      simp only [mem_image, mem_quadLinearRange_iff, mem_jointQuadRange_iff]
      constructor
      · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
        refine ⟨x, ?_⟩
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [A, AffineMap.coe_mk, consEuclidean_zero, jointQuadMap_apply, unitQuad_apply]
          ring
        · intro k
          simp only [A, AffineMap.coe_mk, consEuclidean_succ, consEuclidean_zero, bVec,
            real_inner_smul_left, jointQuadMap_apply, unitQuad_apply]
          rw [hlin_sum k x, inner_sub_left]
          ring
      · rintro ⟨x, rfl⟩
        refine ⟨consEuclidean (‖x‖ ^ 2 - 2 * ⟪a, x⟫_ℝ) (fun j ↦ ⟪bVec j, x⟫_ℝ), ⟨x, rfl⟩, ?_⟩
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [A, AffineMap.coe_mk, consEuclidean_zero, jointQuadMap_apply, unitQuad_apply]
          ring
        · intro k
          simp only [A, AffineMap.coe_mk, consEuclidean_succ, consEuclidean_zero, bVec,
            real_inner_smul_left, jointQuadMap_apply, unitQuad_apply]
          rw [hlin_sum k x, inner_sub_left]
          ring
    rw [← himg]
    exact hC_conv.affine_image A

/-- Strict-inequality form of `convex_jointQuadRange_iff`: for `n ≥ 1`, `jointQuadRange a θ aᵢ θᵢ`
is convex if and only if
`Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) < n`. -/
theorem convex_jointQuadRange_iff_lt {n m : ℕ} [NeZero n] (a : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (aᵢ : Fin m → EuclideanSpace ℝ (Fin n)) (θᵢ : Fin m → ℝ) :
    Convex ℝ (jointQuadRange a θ aᵢ θᵢ) ↔
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ aᵢ i - a)) < n := by
  rw [convex_jointQuadRange_iff, Nat.le_sub_one_iff_lt (NeZero.pos n)]

/-- Non-convexity witness in `EuclideanSpace ℝ (Fin 2)` with `a = (1, 1)`, `a₁ = (0, 1)`,
`a₂ = (1, 0)`, and `θ = θ₁ = θ₂ = 0`: the shifted centers span `ℝ²` (dimension `2`),
`consEuclidean 1 ![0, 0]` is not in `jointQuadRange a 0 aᵢ 0`, and `jointQuadRange a 0 aᵢ 0`
is not convex. -/
theorem not_convex_jointQuadRange_fin_two_example :
    let a : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    let a₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
    let a₂ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let aᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![a₁, a₂]
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin 2 ↦ aᵢ i - a)) = 2 ∧
      consEuclidean 1 ![0, 0] ∉ jointQuadRange a 0 aᵢ 0 ∧
      ¬ Convex ℝ (jointQuadRange a 0 aᵢ 0) := by
  intro a a₁ a₂ aᵢ
  have hspan : Submodule.span ℝ (Set.range fun i : Fin 2 ↦ aᵢ i - a) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (-x 0) • (aᵢ 0 - a) + (-x 1) • (aᵢ 1 - a) := by
      ext i
      fin_cases i <;> simp [a, a₁, a₂, aᵢ]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hfinrank : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin 2 ↦ aᵢ i - a)) = 2 := by
    rw [hspan, finrank_top, finrank_euclideanSpace_fin]
  have hnot_mem : consEuclidean 1 ![0, 0] ∉ jointQuadRange a 0 aᵢ 0 := by
    rintro ⟨x, hx⟩
    have h0 : -(x 0 ^ 2 + x 1 ^ 2 - 2 * (x 0 + x 1)) = 1 := by
      have hz := congr_arg (fun z ↦ z 0) hx
      rw [jointQuadMap_apply, consEuclidean_zero, consEuclidean_zero] at hz
      simp only [unitQuad_apply, PiLp.inner_apply, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2,
        Real.norm_eq_abs, sq_abs, add_zero] at hz
      simpa [a] using hz
    have h1 : x 0 ^ 2 + x 1 ^ 2 - 2 * x 1 = 0 := by
      have hz := congr_arg (fun z ↦ z (0 : Fin 2).succ) hx
      rw [jointQuadMap_apply, consEuclidean_succ, consEuclidean_succ] at hz
      simp only [unitQuad_apply, PiLp.inner_apply, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2,
        Real.norm_eq_abs, sq_abs] at hz
      simpa [a₁, aᵢ] using hz
    have h2 : x 0 ^ 2 + x 1 ^ 2 - 2 * x 0 = 0 := by
      have hz := congr_arg (fun z ↦ z (1 : Fin 2).succ) hx
      rw [jointQuadMap_apply, consEuclidean_succ, consEuclidean_succ] at hz
      simp only [unitQuad_apply, PiLp.inner_apply, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2,
        Real.norm_eq_abs, sq_abs] at hz
      simpa [a₂, aᵢ] using hz
    nlinarith [sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1 - 1 / 2)]
  refine ⟨hfinrank, hnot_mem, ?_⟩
  intro hconv
  let u : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  have hmid : (1 / 2 : ℝ) • jointQuadMap a 0 aᵢ 0 u +
      (1 / 2 : ℝ) • jointQuadMap a 0 aᵢ 0 v ∈ jointQuadRange a 0 aᵢ 0 :=
    hconv ⟨u, rfl⟩ ⟨v, rfl⟩ (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • jointQuadMap a 0 aᵢ 0 u +
      (1 / 2 : ℝ) • jointQuadMap a 0 aᵢ 0 v = consEuclidean 1 ![0, 0] := by
    rw [jointQuadMap_apply, jointQuadMap_apply, ← consEuclidean_smul, ← consEuclidean_smul,
      ← consEuclidean_add]
    congr 1
    · simp [u, v, a, PiLp.inner_apply, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2]
      norm_num
    · ext j
      fin_cases j
      · simp [u, v, a₁, aᵢ, PiLp.inner_apply, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2]
        norm_num
      · simp [u, v, a₂, aᵢ, PiLp.inner_apply, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2]
        norm_num
  exact hnot_mem (heq ▸ hmid)

end JointQuadConvexity

end Papers.arxiv_2501_15399
