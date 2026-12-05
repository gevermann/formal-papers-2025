module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Rivera, Pedro Pérez-Aros,
   Emilio Vilches, "A Projected Variable Smoothing for Weakly Convex Optimization and Supremum
   Functions", arXiv:2502.00525, https://arxiv.org/abs/2502.00525. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.ExtendedWeakConvexity
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Key Real-Power, Sum-Integral, and Proximal Growth Bounds

Formalizes the auxiliary analytical estimates from Appendix A.2 (`Key inequalities`) and the
sum-integral comparisons used in Sections 3 and 4 of López-Rivera, Pérez-Aros, and Vilches
(`arXiv:2502.00525`):

- **Real-power monotonicity bounds**: `rpow_sub_one_ge` and
  `rpow_sub_rpow_ge`.
- **Sum-integral comparisons**: lower bounds `sum_rpow_neg_ge_sub_rpow` and
  `sum_rpow_neg_Ico_dyadic_ge` for partial sums of `k ^ (-α)` with `α ∈ (0, 1)`.
- **Quadratic proximal growth and local Moreau gradient bounds**: `exists_prox_norm_sq_bound` on
  general real Hilbert spaces and
  `exists_moreauGrad_norm_bound_on_bounded` on bounded subsets
  of `EuclideanSpace ℝ (Fin m)`.

## Main declarations

- `Papers.arxiv_2502_00525.rpow_sub_one_ge`
- `Papers.arxiv_2502_00525.rpow_sub_rpow_ge`
- `Papers.arxiv_2502_00525.sum_rpow_neg_ge_sub_rpow`
- `Papers.arxiv_2502_00525.sum_rpow_neg_Ico_dyadic_ge`
- `Papers.arxiv_2502_00525.exists_prox_norm_sq_bound`
- `Papers.arxiv_2502_00525.exists_moreauGrad_norm_bound_on_bounded`

## Source correspondence

- Section 3 and Section 4: sum-integral estimates
  `\label{sum_k_alpha}` and dyadic block lower bounds.
- Appendix A.2 (`Key inequalities`): Lemma `\label{claim_des}`, Lemma `\label{claim_N}`,
  Proposition `\label{prop_1.1}`, and Proposition `\label{prop_prox_w_convex}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2502_00525

open scoped RealInnerProductSpace NNReal Gradient
open Set

public section

section PowerAndSumBounds

private lemma hasDerivAt_rpow_diff_aux {α θ x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (t + 1) ^ (1 - α) - θ * t ^ (1 - α))
      ((1 - α) * ((x + 1) ^ (-α) - θ * x ^ (-α))) x := by
  have hx1 : 0 < x + 1 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ (1 - α))
      ((1 - α) * (x + 1) ^ ((1 - α) - 1)) x := by
    simpa using ((hasDerivAt_id x).add_const (1 : ℝ)).rpow_const (p := 1 - α) (Or.inl hx1.ne')
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - α)) ((1 - α) * x ^ ((1 - α) - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (p := 1 - α) (Or.inl hx.ne')
  convert h1.sub (h2.const_mul θ) using 1
  have hexp : 1 - α - 1 = -α := by ring
  rw [hexp]
  ring

private lemma rpow_neg_add_one_ge_mul_of_le {α θ b x : ℝ} (hα0 : 0 < α) (hb0 : 0 < b)
    (hθ : θ ≤ b ^ (-α)) (hx0 : 0 < x) (hxb : x + 1 ≤ b * x) :
    θ * x ^ (-α) ≤ (x + 1) ^ (-α) := by
  have hx1 : 0 < x + 1 := by linarith
  have hxα_pos : 0 < x ^ (-α) := Real.rpow_pos_of_pos hx0 (-α)
  have hmono : (b * x) ^ (-α) ≤ (x + 1) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hx1 hxb (neg_nonpos.2 hα0.le)
  have hmul : (b * x) ^ (-α) = b ^ (-α) * x ^ (-α) := Real.mul_rpow hb0.le hx0.le
  calc θ * x ^ (-α) ≤ b ^ (-α) * x ^ (-α) := mul_le_mul_of_nonneg_right hθ hxα_pos.le
    _ = (b * x) ^ (-α) := hmul.symm
    _ ≤ (x + 1) ^ (-α) := hmono

/-- Real-power inequality `(2 ^ (1 - α) - 1) * K ^ (1 - α) ≤ (K + 1) ^ (1 - α) - 1` for
`α ∈ (0, 1)` and all `K : ℕ`. -/
theorem rpow_sub_one_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (K : ℕ) :
    ((2 : ℝ) ^ (1 - α) - 1) * (K : ℝ) ^ (1 - α) ≤ ((K : ℝ) + 1) ^ (1 - α) - 1 := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [Real.zero_rpow h1α.ne']
  · set θ : ℝ := (2 : ℝ) ^ (1 - α) - 1
    set φ : ℝ → ℝ := fun x ↦ (x + 1) ^ (1 - α) - 1 - θ * x ^ (1 - α)
    have h2_split : (2 : ℝ) ^ (1 - α) = 2 * (2 : ℝ) ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have h2_lt : (2 : ℝ) ^ (-α) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα0)
    have hθ_le : θ ≤ (2 : ℝ) ^ (-α) := by
      dsimp only [θ]
      linarith
    have hmono : MonotoneOn φ (Ici (1 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · intro x hx
        have hx1 : (1 : ℝ) ≤ x := hx
        have hx0 : 0 < x := by linarith
        have hx1_0 : 0 < x + 1 := by linarith
        exact (((continuousAt_id.add continuousAt_const).rpow_const (Or.inl hx1_0.ne')).sub
          continuousAt_const).sub
          (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx0.ne')))
          |>.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx1 : (1 : ℝ) < x := hx
        have hx0 : 0 < x := by linarith
        have hd : HasDerivAt φ ((1 - α) * ((x + 1) ^ (-α) - θ * x ^ (-α))) x := by
          convert (hasDerivAt_rpow_diff_aux (θ := θ) hx0).sub_const 1 using 1
          ext t
          dsimp only [φ]
          ring
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx1 : (1 : ℝ) < x := hx
        have hx0 : 0 < x := by linarith
        have hd : HasDerivAt φ ((1 - α) * ((x + 1) ^ (-α) - θ * x ^ (-α))) x := by
          convert (hasDerivAt_rpow_diff_aux (θ := θ) hx0).sub_const 1 using 1
          ext t
          dsimp only [φ]
          ring
        rw [hd.deriv]
        have hge := rpow_neg_add_one_ge_mul_of_le hα0 (by norm_num : (0 : ℝ) < 2)
          hθ_le hx0 (by linarith)
        exact mul_nonneg h1α.le (sub_nonneg.2 hge)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hφ1 : φ 1 = 0 := by
      simp only [φ, θ, Real.one_rpow, mul_one]
      norm_num
    have hle := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hK1) hK1
    rw [hφ1] at hle
    dsimp only [φ] at hle
    linarith

/-- Real-power inequality
`((1 + 1 / N) ^ (1 - α) - 1) * K ^ (1 - α) ≤ (K + 1) ^ (1 - α) - N ^ (1 - α)` for
`α ∈ (0, 1)`, `N ≥ 1` with `(1 + 1 / N) ^ (1 - α) - 1 < 1 / 2`, and `K ≥ N`. -/
theorem rpow_sub_rpow_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {N : ℕ} (hN : 1 ≤ N)
    (hθ : (1 + 1 / (N : ℝ)) ^ (1 - α) - 1 < 1 / 2) {K : ℕ} (hNK : N ≤ K) :
    ((1 + 1 / (N : ℝ)) ^ (1 - α) - 1) * (K : ℝ) ^ (1 - α) ≤
      ((K : ℝ) + 1) ^ (1 - α) - (N : ℝ) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  set b : ℝ := 1 + 1 / (N : ℝ)
  have hb0 : 0 < b := by positivity
  have hb_le2 : b ≤ 2 := by
    have hdiv1 : 1 / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN0]
      exact hN1
    dsimp only [b]
    linarith
  have hbα_lt2 : b ^ α < 2 := by
    calc b ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow hb0.le hb_le2 hα0.le
      _ < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα1
      _ = 2 := Real.rpow_one 2
  have hbα_pos : 0 < b ^ α := Real.rpow_pos_of_pos hb0 α
  have hhalf_lt : 1 / 2 < b ^ (-α) := by
    rw [Real.rpow_neg hb0.le, one_div, inv_lt_inv₀ (by norm_num) hbα_pos]
    exact hbα_lt2
  set θ : ℝ := b ^ (1 - α) - 1
  have hθ_le : θ ≤ b ^ (-α) := by
    dsimp only [θ, b] at hθ ⊢
    linarith
  set φ : ℝ → ℝ := fun x ↦ (x + 1) ^ (1 - α) - (N : ℝ) ^ (1 - α) - θ * x ^ (1 - α)
  have hmono : MonotoneOn φ (Ici (N : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (N : ℝ)) ?_ ?_ ?_
    · intro x hx
      have hxN : (N : ℝ) ≤ x := hx
      have hx0 : 0 < x := by linarith
      have hx1_0 : 0 < x + 1 := by linarith
      exact (((continuousAt_id.add continuousAt_const).rpow_const (Or.inl hx1_0.ne')).sub
        continuousAt_const).sub
        (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hx0.ne')))
        |>.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxN : (N : ℝ) < x := hx
      have hx0 : 0 < x := by linarith
      have hd : HasDerivAt φ ((1 - α) * ((x + 1) ^ (-α) - θ * x ^ (-α))) x := by
        convert (hasDerivAt_rpow_diff_aux (θ := θ) hx0).sub_const ((N : ℝ) ^ (1 - α)) using 1
        ext t
        dsimp only [φ]
        ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hxN : (N : ℝ) < x := hx
      have hx0 : 0 < x := by linarith
      have hd : HasDerivAt φ ((1 - α) * ((x + 1) ^ (-α) - θ * x ^ (-α))) x := by
        convert (hasDerivAt_rpow_diff_aux (θ := θ) hx0).sub_const ((N : ℝ) ^ (1 - α)) using 1
        ext t
        dsimp only [φ]
        ring
      rw [hd.deriv]
      have hxb : x + 1 ≤ b * x := by
        have h1 : (N : ℝ) / (N : ℝ) = 1 := div_self hN0.ne'
        have h2 : x / (N : ℝ) ≥ 1 := by
          rw [ge_iff_le, one_le_div hN0]
          exact hxN.le
        have hmul : b * x = x + x / (N : ℝ) := by
          dsimp only [b]
          ring
        linarith
      exact mul_nonneg h1α.le (sub_nonneg.2 (rpow_neg_add_one_ge_mul_of_le hα0 hb0 hθ_le hx0 hxb))
  have hφN : φ (N : ℝ) = 0 := by
    have hN1_eq : (N : ℝ) + 1 = (N : ℝ) * b := by
      dsimp only [b]
      field_simp [hN0.ne']
    dsimp only [φ, θ]
    rw [hN1_eq, Real.mul_rpow hN0.le hb0.le]
    ring
  have hNK_real : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast hNK
  have hle := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hNK_real) hNK_real
  rw [hφN] at hle
  dsimp only [φ] at hle
  linarith

/-- Sum-integral comparison `\label{sum_k_alpha}`: for `α ∈ (0, 1)` and `1 ≤ N ≤ K`,
`(((K : ℝ) + 1) ^ (1 - α) - N ^ (1 - α)) / (1 - α) ≤ ∑ k ∈ Finset.Icc N K, (k : ℝ) ^ (-α)`. -/
theorem sum_rpow_neg_ge_sub_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {N K : ℕ}
    (hN : 1 ≤ N) (hNK : N ≤ K) :
    (((K : ℝ) + 1) ^ (1 - α) - (N : ℝ) ^ (1 - α)) / (1 - α) ≤
      ∑ k ∈ Finset.Icc N K, (k : ℝ) ^ (-α) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-α)) (Icc (N : ℝ) ((K + 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := lt_of_lt_of_le hN0 hx.1
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (neg_nonpos.2 hα0.le)
  have hint_le : ∫ x in (N : ℝ)..((K + 1 : ℕ) : ℝ), x ^ (-α) ≤
      ∑ k ∈ Finset.Ico N (K + 1), (k : ℝ) ^ (-α) :=
    hanti.integral_le_sum_Ico (Nat.le_succ_of_le hNK)
  have hint_eq : ∫ x in (N : ℝ)..((K + 1 : ℕ) : ℝ), x ^ (-α) =
      (((K : ℝ) + 1) ^ (1 - α) - (N : ℝ) ^ (1 - α)) / (1 - α) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < -α))]
    have hexp : -α + 1 = 1 - α := by ring
    push_cast
    rw [hexp]
  have hico : Finset.Ico N (K + 1) = Finset.Icc N K := by
    ext k
    simp
  rw [← hint_eq, ← hico]
  exact hint_le

/-- Dyadic-block sum-integral lower bound used in Section 4: for `α ∈ (0, 1)`
and `l : ℕ`,
`((2 ^ (1 - α) - 1) / (1 - α)) * ((2 : ℝ) ^ l) ^ (1 - α) ≤ ∑_{2^l ≤ k < 2^{l+1}} k ^ (-α)`. -/
theorem sum_rpow_neg_Ico_dyadic_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (l : ℕ) :
    ((2 : ℝ) ^ (1 - α) - 1) / (1 - α) * ((2 : ℝ) ^ l) ^ (1 - α) ≤
      ∑ k ∈ Finset.Ico (2 ^ l : ℕ) (2 ^ (l + 1) : ℕ), (k : ℝ) ^ (-α) := by
  have hpos : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hlt : 2 ^ l ≤ 2 ^ (l + 1) - 1 := by
    have : 2 ^ l + 1 ≤ 2 ^ (l + 1) := by
      rw [pow_succ]
      omega
    omega
  have hsum := sum_rpow_neg_ge_sub_rpow hα0 hα1 hpos hlt
  have hsucc : (2 ^ (l + 1) - 1) + 1 = 2 ^ (l + 1) :=
    Nat.sub_add_cancel (Nat.le_trans hpos (by omega))
  have hico : Finset.Icc (2 ^ l) (2 ^ (l + 1) - 1) = Finset.Ico (2 ^ l) (2 ^ (l + 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hico] at hsum
  have hcast_succ : ((2 ^ (l + 1) - 1 : ℕ) : ℝ) + 1 = ((2 ^ (l + 1) : ℕ) : ℝ) := by
    exact_mod_cast hsucc
  rw [hcast_succ] at hsum
  have hpow2 : ((2 ^ (l + 1) : ℕ) : ℝ) = (2 : ℝ) * ((2 : ℝ) ^ l) := by
    push_cast
    rw [pow_succ']
  have hpow_base : ((2 ^ l : ℕ) : ℝ) = (2 : ℝ) ^ l := by push_cast; rfl
  rw [hpow2, hpow_base, Real.mul_rpow (by norm_num) (by positivity)] at hsum
  have hlin : (((2 : ℝ) ^ (1 - α) * ((2 : ℝ) ^ l) ^ (1 - α) - ((2 : ℝ) ^ l) ^ (1 - α)) /
      (1 - α)) = ((2 : ℝ) ^ (1 - α) - 1) / (1 - α) * ((2 : ℝ) ^ l) ^ (1 - α) := by
    ring
  rwa [hlin] at hsum

end PowerAndSumBounds

section ProximalQuadraticGrowth

private lemma exists_quadratic_lower_of_isErealWeaklyConvex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ρ : ℝ} {g : H → EReal}
    (hprop : TauCeti.IsProper g) (hlsc : LowerSemicontinuous g)
    (hwc : NonsmoothOptimization.IsErealWeaklyConvex ρ g) :
    ∃ θ : ℝ, 1 ≤ θ ∧ 1 + ρ ≤ θ ∧
      ∀ y : H, ((-(θ / 2) * (1 + ‖y‖ ^ 2) : ℝ) : EReal) ≤ g y := by
  have hg0 := NonsmoothOptimization.inGamma0_add_half_norm_sq hprop hlsc hwc
  set ψ : H → EReal := fun z ↦ g z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  have hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ (p.2 : EReal)} := hg0.convex_epigraph
  have hψ_lsc : LowerSemicontinuous ψ := hg0.lowerSemicontinuous
  have hψ_bot : ∀ z : H, ψ z ≠ ⊥ := hg0.ne_bot
  obtain ⟨z₁, hz₁_top⟩ := hg0.exists_ne_top
  have hz₁_bot : ψ z₁ ≠ ⊥ := hψ_bot z₁
  set t₁ : ℝ := (ψ z₁).toReal - 1
  have ht₁_lt : (t₁ : EReal) < ψ z₁ := by
    rw [← EReal.coe_toReal hz₁_top hz₁_bot, EReal.coe_lt_coe_iff]
    dsimp only [t₁]
    linarith
  obtain ⟨ℓ, β, haff, _⟩ := TauCeti.exists_affine_le_of_lt hψ_conv hψ_lsc hψ_bot ht₁_lt
  set xStar : H := (InnerProductSpace.toDual ℝ H).symm ℓ
  set θ : ℝ := max 1 (max (‖xStar‖ ^ 2 - 2 * β) (1 + ρ))
  refine ⟨θ, le_max_left _ _, (le_max_right _ _).trans (le_max_right _ _), fun y ↦ ?_⟩
  cases hgy : g y with
  | bot => exact absurd hgy (hprop.ne_bot y)
  | top => exact le_top
  | coe s =>
    rw [EReal.coe_le_coe_iff]
    have haff_y := haff y
    simp only [ψ, hgy, ← EReal.coe_add, EReal.coe_le_coe_iff] at haff_y
    have hℓ_eq : ℓ y = ⟪xStar, y⟫ := by
      simp [xStar]
    have hcs : -⟪xStar, y⟫ ≤ ‖xStar‖ ^ 2 / 2 + ‖y‖ ^ 2 / 2 := by
      have h1 : -⟪xStar, y⟫ ≤ ‖xStar‖ * ‖y‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm xStar y)
      have h2 : 0 ≤ (‖xStar‖ - ‖y‖) ^ 2 := sq_nonneg _
      linarith
    have hθ1 : ‖xStar‖ ^ 2 - 2 * β ≤ θ := (le_max_left _ _).trans (le_max_right _ _)
    have hθ2 : 1 + ρ ≤ θ := (le_max_right _ _).trans (le_max_right _ _)
    rw [hℓ_eq] at haff_y
    nlinarith [sq_nonneg ‖y‖]

private lemma norm_sq_le_of_quadratic_lower_and_prox_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {θ μ r : ℝ} (hθ : 1 ≤ θ) (hμ0 : 0 < μ) (hμ1 : μ < 1 / (2 * θ))
    (hμ2 : μ < 1 / (1 + θ)) (x x₀ y : H)
    (hquad : -(θ / 2) * (1 + ‖y‖ ^ 2) + ‖x - y‖ ^ 2 / (2 * μ) ≤
      r + ‖x - x₀‖ ^ 2 / (2 * μ)) :
    ‖y‖ ^ 2 ≤ 4 * (max 0 r + 2 * ‖x₀‖ ^ 2 + 1 / 2 + 5 * ‖x‖ ^ 2) := by
  have h1μθ_half : 1 / 2 < 1 - μ * θ := by
    have : μ * θ < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * θ)).1 hμ1
      linarith
    linarith
  have h1μθ_pos : 0 < 1 - μ * θ := by linarith
  have hμ_lt_sub : μ < 1 - μ * θ := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + θ)).1 hμ2
    linarith
  have hα_pos : 0 < (1 - μ * θ) / 2 := half_pos h1μθ_pos
  have hxy_norm : ‖x - y‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2 := by
    rw [norm_sub_rev, norm_sub_sq_real]
  have hxx0_norm : ‖x - x₀‖ ^ 2 = ‖x₀‖ ^ 2 - 2 * ⟪x₀, x⟫ + ‖x‖ ^ 2 := by
    rw [norm_sub_rev, norm_sub_sq_real]
  rw [hxy_norm, hxx0_norm] at hquad
  have hquad_mul : -(θ / 2) * (1 + ‖y‖ ^ 2) * (2 * μ) + (‖y‖ ^ 2 - 2 * ⟪y, x⟫ + ‖x‖ ^ 2) ≤
      r * (2 * μ) + (‖x₀‖ ^ 2 - 2 * ⟪x₀, x⟫ + ‖x‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hquad (by positivity : 0 ≤ 2 * μ)
    have hden : 2 * μ ≠ 0 := by positivity
    field_simp [hden] at hmul ⊢
    linarith
  have hx0_inner : -2 * ⟪x₀, x⟫ ≤ ‖x₀‖ ^ 2 + ‖x‖ ^ 2 := by
    have h1 : -⟪x₀, x⟫ ≤ ‖x₀‖ * ‖x‖ := (neg_le_abs _).trans (abs_real_inner_le_norm x₀ x)
    have h2 : 0 ≤ (‖x₀‖ - ‖x‖) ^ 2 := sq_nonneg _
    linarith
  set α : ℝ := (1 - μ * θ) / 2
  have hyx_inner : 2 * ⟪y, x⟫ ≤ α * ‖y‖ ^ 2 + α⁻¹ * ‖x‖ ^ 2 := by
    have h1 : ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
    have h2 : 0 ≤ (α * ‖y‖ - ‖x‖) ^ 2 := sq_nonneg _
    have h3 : 2 * (‖y‖ * ‖x‖) ≤ α * ‖y‖ ^ 2 + α⁻¹ * ‖x‖ ^ 2 := by
      have h4 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hα_pos.le)
      have hα_ne : α ≠ 0 := hα_pos.ne'
      field_simp [hα_ne] at h4 ⊢
      linarith
    linarith
  have hmain : ((1 - μ * θ) / 2) * ‖y‖ ^ 2 ≤
      2 * μ * r + 2 * ‖x₀‖ ^ 2 + (α⁻¹ + 1) * ‖x‖ ^ 2 + μ * θ := by
    dsimp only [α] at hyx_inner ⊢
    linarith
  have hmul4 : ‖y‖ ^ 2 ≤ 4 * ((μ / (1 - μ * θ)) * r + (1 / (1 - μ * θ)) * ‖x₀‖ ^ 2 +
      ((1 / (1 - μ * θ)) ^ 2 + 1 / (2 * (1 - μ * θ))) * ‖x‖ ^ 2 +
      (μ * θ) / (2 * (1 - μ * θ))) := by
    have hscale := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 4 / (1 - μ * θ))
    have hne : 1 - μ * θ ≠ 0 := h1μθ_pos.ne'
    have hα_eq : α⁻¹ = 2 / (1 - μ * θ) := by
      dsimp only [α]
      field_simp [hne]
    rw [hα_eq] at hscale
    field_simp [hne] at hscale ⊢
    linarith
  have hc1 : μ / (1 - μ * θ) ≤ 1 := (div_le_one h1μθ_pos).2 hμ_lt_sub.le
  have hr_term : (μ / (1 - μ * θ)) * r ≤ max 0 r := by
    calc (μ / (1 - μ * θ)) * r ≤ (μ / (1 - μ * θ)) * max 0 r :=
          mul_le_mul_of_nonneg_left (le_max_right 0 r) (by positivity)
      _ ≤ 1 * max 0 r := mul_le_mul_of_nonneg_right hc1 (le_max_left 0 r)
      _ = max 0 r := one_mul _
  have hc2 : 1 / (1 - μ * θ) ≤ 2 := by
    rw [div_le_iff₀ h1μθ_pos]
    linarith
  have hc3 : (1 / (1 - μ * θ)) ^ 2 + 1 / (2 * (1 - μ * θ)) ≤ 5 := by
    have hpos_inv : 0 ≤ 1 / (1 - μ * θ) := by positivity
    have hsq : (1 / (1 - μ * θ)) ^ 2 ≤ 4 := by nlinarith
    have hhalf : 1 / (2 * (1 - μ * θ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hc4 : (μ * θ) / (2 * (1 - μ * θ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hμθ : μ * θ < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * θ)).1 hμ1
      linarith
    linarith
  nlinarith [sq_nonneg ‖x₀‖, sq_nonneg ‖x‖]

/-- Quadratic growth bound for the proximal operator of a proper lsc `ρ`-weakly convex
functional: there exists `μ₀ ∈ (0, min 1 (1 / (2ρ)))` such that for all
`0 < μ < μ₀`, `x : H`, and `x₀ ∈ dom g` with `g x₀ = r`,
`‖prox_{μ g}(x)‖ ^ 2 ≤ 4 * (max 0 r + 2 * ‖x₀‖ ^ 2 + 1 / 2 + 5 * ‖x‖ ^ 2)`. -/
theorem exists_prox_norm_sq_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ρ : ℝ} (hρ : 0 ≤ ρ) {g : H → EReal}
    (hprop : TauCeti.IsProper g) (hlsc : LowerSemicontinuous g)
    (hwc : NonsmoothOptimization.IsErealWeaklyConvex ρ g) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ < 1 ∧ 2 * ρ * μ₀ < 1 ∧
      ∀ (μ : ℝ≥0), 0 < (μ : ℝ) → (μ : ℝ) < μ₀ →
        ∀ (x x₀ : H) (r : ℝ), g x₀ = (r : EReal) →
          ‖TauCeti.proximalMap g μ x‖ ^ 2 ≤
            4 * (max 0 r + 2 * ‖x₀‖ ^ 2 + 1 / 2 + 5 * ‖x‖ ^ 2) := by
  obtain ⟨θ, hθ1, hρθ, hquad⟩ :=
    exists_quadratic_lower_of_isErealWeaklyConvex hprop hlsc hwc
  set μ₀ : ℝ := min (1 / (2 * θ)) (1 / (1 + θ))
  have hμ₀_pos : 0 < μ₀ := lt_min (by positivity) (by positivity)
  have hμ₀_lt1 : μ₀ < 1 := by
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [div_lt_one (by positivity)]
    linarith
  have h2ρμ₀ : 2 * ρ * μ₀ < 1 := by
    have hle : μ₀ ≤ 1 / (2 * θ) := min_le_left _ _
    have hρ_lt_θ : ρ < θ := by linarith
    calc 2 * ρ * μ₀ ≤ 2 * ρ * (1 / (2 * θ)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ < 2 * θ * (1 / (2 * θ)) := by
        have hpos_inv : 0 < 1 / (2 * θ) := by positivity
        nlinarith
      _ = 1 := by field_simp [(by positivity : θ ≠ 0)]
  refine ⟨μ₀, hμ₀_pos, hμ₀_lt1, h2ρμ₀, fun μ hμ_pos hμ_lt x x₀ r hx₀ ↦ ?_⟩
  have hμ_nn : 0 < μ := NNReal.coe_pos.1 hμ_pos
  have hρμ : 0 < 1 - ρ * (μ : ℝ) := by
    have : 2 * ρ * (μ : ℝ) < 1 := by nlinarith
    linarith
  set y : H := TauCeti.proximalMap g μ x
  have hy_top : g y ≠ ⊤ :=
    NonsmoothOptimization.apply_proximalMap_ne_top_of_isErealWeaklyConvex hprop hlsc hwc hμ_nn hρμ x
  have hy_bot : g y ≠ ⊥ := hprop.ne_bot y
  have heq := NonsmoothOptimization.moreauEnvelope_eq_toReal_add_div_of_isErealWeaklyConvex
    hprop hlsc hwc hμ_nn hρμ x
  have hle := NonsmoothOptimization.moreauEnvelope_le_toReal_add_div_of_isErealWeaklyConvex
    hprop hlsc hwc hμ_nn hρμ x (hx₀ ▸ EReal.coe_ne_top r)
  have hgy_low : -(θ / 2) * (1 + ‖y‖ ^ 2) ≤ (g y).toReal := by
    have h1 := hquad y
    rw [← EReal.coe_toReal hy_top hy_bot, EReal.coe_le_coe_iff] at h1
    exact h1
  have hx₀_toReal : (g x₀).toReal = r := by
    rw [hx₀, EReal.toReal_coe]
  rw [hx₀_toReal] at hle
  have hcomb : -(θ / 2) * (1 + ‖y‖ ^ 2) + ‖x - y‖ ^ 2 / (2 * (μ : ℝ)) ≤
      r + ‖x - x₀‖ ^ 2 / (2 * (μ : ℝ)) := by
    linarith
  exact norm_sq_le_of_quadratic_lower_and_prox_bound hθ1 hμ_pos
    (lt_of_lt_of_le hμ_lt (min_le_left _ _)) (lt_of_lt_of_le hμ_lt (min_le_right _ _)) x x₀ y hcomb

end ProximalQuadraticGrowth

section BoundedSetMoreauGrad

private lemma exists_lipschitzOn_closedBall_of_isWeaklyConvex {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ LipschitzOnWith (Real.toNNReal L) g (Metric.closedBall 0 R) := by
  set φ : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ g z + (ρ / 2) * ‖z‖ ^ 2
  have hφ_conv : ConvexOn ℝ univ φ := NonsmoothOptimization.isWeaklyConvex_iff.1 hwc
  have hcomp_ball : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 2)) :=
    isCompact_closedBall _ _
  obtain ⟨M', hM'⟩ := hcomp_ball.exists_bound_of_continuousOn
    hφ_conv.locallyLipschitz.continuous.continuousOn
  set M : ℝ := max M' 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hφ_ball : ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (R + 2)) φ :=
    hφ_conv.subset (subset_univ _) (convex_ball _ _)
  have hφ_lip_ball := hφ_ball.lipschitzOnWith_of_abs_le (M := M) zero_lt_one fun a ha ↦ by
    have ha_mem : a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 2) :=
      Metric.ball_subset_closedBall ha
    rw [← Real.norm_eq_abs]
    exact (hM' a ha_mem).trans (le_max_left M' 0)
  have hsub_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (R + 2 - 1) := by
    intro u hu
    rw [Metric.mem_closedBall] at hu
    rw [Metric.mem_ball]
    linarith
  set Lφ : ℝ≥0 := (2 * M / 1).toNNReal
  have hLφ : LipschitzOnWith Lφ φ (Metric.closedBall 0 R) := hφ_lip_ball.mono hsub_ball
  set L : ℝ := (Lφ : ℝ) + ρ * R
  have hL_nn : 0 ≤ L := by positivity
  refine ⟨L, hL_nn, LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  rw [Real.coe_toNNReal L hL_nn, dist_eq_norm, dist_eq_norm]
  have huR : ‖u‖ ≤ R := by simpa [dist_zero_right] using hu
  have hvR : ‖v‖ ≤ R := by simpa [dist_zero_right] using hv
  have hφ_uv : |φ u - φ v| ≤ (Lφ : ℝ) * ‖u - v‖ := by
    have hd := hLφ.dist_le_mul u hu v hv
    rwa [Real.dist_eq, dist_eq_norm] at hd
  have hnorm_diff : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ 2 * R * ‖u - v‖ := by
    have hfac : ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖u‖ + ‖v‖)]
    have hrev : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
    nlinarith [norm_nonneg u, norm_nonneg v, abs_nonneg (‖u‖ - ‖v‖), norm_nonneg (u - v)]
  have hguv : |g u - g v| ≤ L * ‖u - v‖ := by
    have hsplit : g u - g v = (φ u - φ v) - (ρ / 2) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
      dsimp only [φ]
      ring
    have habs : |g u - g v| ≤ |φ u - φ v| + (ρ / 2) * |‖u‖ ^ 2 - ‖v‖ ^ 2| := by
      rw [hsplit]
      calc |(φ u - φ v) - (ρ / 2) * (‖u‖ ^ 2 - ‖v‖ ^ 2)|
          ≤ |φ u - φ v| + |(ρ / 2) * (‖u‖ ^ 2 - ‖v‖ ^ 2)| := abs_sub _ _
        _ = |φ u - φ v| + (ρ / 2) * |‖u‖ ^ 2 - ‖v‖ ^ 2| := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ρ / 2)]
    dsimp only [L]
    nlinarith [norm_nonneg (u - v)]
  rwa [Real.norm_eq_abs]

private lemma norm_le_of_mem_innerLimitingSubdiff_and_lipschitzOn {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g)
    {R L : ℝ} (hL : 0 ≤ L)
    (hg_lip : LipschitzOnWith (Real.toNNReal L) g (Metric.closedBall 0 (R + 2)))
    {y v : EuclideanSpace ℝ (Fin m)} (hy : ‖y‖ ≤ R + 1)
    (hv : v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g z : EReal)) y) :
    ‖v‖ ≤ L := by
  by_cases hv0 : v = 0
  · simp [hv0, hL]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hwcE : NonsmoothOptimization.IsErealWeaklyConvex ρ (fun z ↦ (g z : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set t : ℝ := min (1 / ‖v‖) (2 * ε / ((ρ + 1) * ‖v‖))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have hmin1 : t ≤ 1 / ‖v‖ := min_le_left _ _
  have ht_norm : t * ‖v‖ ≤ 1 := (le_div_iff₀ hv_pos).1 hmin1
  have hmin2 : t ≤ 2 * ε / ((ρ + 1) * ‖v‖) := min_le_right _ _
  have ht_eps : (ρ / 2) * (t * ‖v‖) ≤ ε := by
    have h1 : t * ((ρ + 1) * ‖v‖) ≤ 2 * ε :=
      (le_div_iff₀ (by positivity : 0 < (ρ + 1) * ‖v‖)).1 hmin2
    nlinarith [mul_nonneg ht_pos.le hv_pos.le]
  set z : EuclideanSpace ℝ (Fin m) := y + t • v
  have hzy : z - y = t • v := add_sub_cancel_left y (t • v)
  have hzy_norm : ‖z - y‖ = t * ‖v‖ := by
    rw [hzy, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z‖ ≤ ‖y‖ + ‖t • v‖ := norm_add_le y (t • v)
      _ = ‖y‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ ≤ (R + 1) + 1 := add_le_add hy ht_norm
      _ = R + 2 := by ring
  have hsub := NonsmoothOptimization.toReal_add_sub_le_toReal_of_mem_innerLimitingSubdiff
    (fun _ ↦ EReal.coe_ne_bot _) hwcE hv (EReal.coe_ne_top (g z))
  simp only [EReal.toReal_coe, hzy] at hsub
  have hlip_zy : g z - g y ≤ L * (t * ‖v‖) := by
    have hd := hg_lip.dist_le_mul z hz_mem y hy_mem
    rw [Real.coe_toNNReal L hL, Real.dist_eq, dist_eq_norm, hzy_norm] at hd
    exact (le_abs_self _).trans hd
  have hinner : ⟪v, t • v⟫ = t * ‖v‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_sq : ‖t • v‖ ^ 2 = (t * ‖v‖) * (t * ‖v‖) := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    ring
  rw [hinner, hnorm_sq] at hsub
  have hmul_le : (t * ‖v‖) * ‖v‖ ≤ (t * ‖v‖) * (L + ε) := by
    nlinarith [mul_nonneg ht_pos.le hv_pos.le]
  exact le_of_mul_le_mul_left hmul_le (mul_pos ht_pos hv_pos)

/-- Uniform bound on `‖∇g_μ(x)‖ = μ⁻¹ ‖x - prox_{μ g}(x)‖` over a nonempty bounded subset
`S ⊆ EuclideanSpace ℝ (Fin m)` for a `ρ`-weakly convex lsc function `g`
(`\label{prop_prox_w_convex}`; stated without the redundant closedness/convexity assumptions
on `S`). -/
theorem exists_moreauGrad_norm_bound_on_bounded {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hwc : NonsmoothOptimization.IsWeaklyConvex ρ g) (hlsc : LowerSemicontinuous g) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ < 1 ∧ 2 * ρ * μ₀ ≤ 1 ∧
      ∀ (μ : ℝ≥0), 0 < (μ : ℝ) → (μ : ℝ) < μ₀ → ∀ x ∈ S,
        ‖∇ (TauCeti.moreauEnvelope (fun z ↦ (g z : EReal)) μ) x‖ =
            (μ : ℝ)⁻¹ * ‖x - TauCeti.proximalMap (fun z ↦ (g z : EReal)) μ x‖ ∧
          ‖∇ (TauCeti.moreauEnvelope (fun z ↦ (g z : EReal)) μ) x‖ ≤ ℓ ∧
          (μ : ℝ)⁻¹ * ‖x - TauCeti.proximalMap (fun z ↦ (g z : EReal)) μ x‖ ≤ ℓ := by
  obtain ⟨R', hSR'⟩ := hS_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  set R : ℝ := max R' 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hSR : ∀ x ∈ S, ‖x‖ ≤ R := fun x hx ↦ by
    have h1 := hSR' hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  obtain ⟨L, hL_nn, hg_lip⟩ :=
    exists_lipschitzOn_closedBall_of_isWeaklyConvex hρ hwc (by linarith : 0 ≤ R + 2)
  have hwcE : NonsmoothOptimization.IsErealWeaklyConvex ρ (fun z ↦ (g z : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 hwc
  have hlscE : LowerSemicontinuous (fun z ↦ (g z : EReal)) := by
    intro y a
    cases a with
    | bot => intro _; exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => intro h; exact absurd h not_top_lt
    | coe r =>
      intro h
      exact (hlsc y r (EReal.coe_lt_coe_iff.1 h)).mono fun _ hx ↦ EReal.coe_lt_coe_iff.2 hx
  have hpropE : TauCeti.IsProper (fun z ↦ (g z : EReal)) := TauCeti.isProper_coe g
  obtain ⟨μ₁, hμ₁_pos, hμ₁_lt1, h2ρμ₁, hprox_bound⟩ :=
    exists_prox_norm_sq_bound hρ hpropE hlscE hwcE
  obtain ⟨θ, hθ1, _, hquad⟩ :=
    exists_quadratic_lower_of_isErealWeaklyConvex hpropE hlscE hwcE
  obtain ⟨x₀, hx₀S⟩ := hS_ne
  set M_y : ℝ := 4 * (max 0 (g x₀) + 2 * ‖x₀‖ ^ 2 + 1 / 2 + 5 * R ^ 2)
  have hM_y_nn : 0 ≤ M_y := by
    have hmax := le_max_left (0 : ℝ) (g x₀)
    have hsq1 : 0 ≤ ‖x₀‖ ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ R ^ 2 := sq_nonneg _
    dsimp only [M_y]
    linarith
  set C₀ : ℝ := max 1 (|g x₀| + L * (2 * R) + (θ / 2) * (1 + M_y))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set μ₀ : ℝ := min μ₁ (1 / (2 * C₀))
  have hμ₀_pos : 0 < μ₀ := lt_min hμ₁_pos (by positivity)
  have hμ₀_lt1 : μ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) hμ₁_lt1
  have h2ρμ₀ : 2 * ρ * μ₀ ≤ 1 := by
    have hle : μ₀ ≤ μ₁ := min_le_left _ _
    nlinarith
  refine ⟨L, hL_nn, μ₀, hμ₀_pos, hμ₀_lt1, h2ρμ₀, fun μ hμ_pos hμ_lt x hxS ↦ ?_⟩
  have hμ_nn : 0 < μ := NNReal.coe_pos.1 hμ_pos
  have hμ_lt_μ₁ : (μ : ℝ) < μ₁ := lt_of_lt_of_le hμ_lt (min_le_left _ _)
  have hρμ : 0 < 1 - ρ * (μ : ℝ) := by
    have : 2 * ρ * (μ : ℝ) < 1 := by nlinarith
    linarith
  set y : EuclideanSpace ℝ (Fin m) := TauCeti.proximalMap (fun z ↦ (g z : EReal)) μ x
  have hy_sq : ‖y‖ ^ 2 ≤ M_y := by
    have hb := hprox_bound μ hμ_pos hμ_lt_μ₁ x x₀ (g x₀) rfl
    have hxR : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x, hSR x hxS]
    dsimp only [M_y]
    linarith
  have hx_ball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hSR x hxS]
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hSR x₀ hx₀S]
  have hgx_le : g x ≤ |g x₀| + L * (2 * R) := by
    have hd := hg_lip.dist_le_mul x hx_ball x₀ hx₀_ball
    rw [Real.coe_toNNReal L hL_nn, Real.dist_eq, dist_eq_norm] at hd
    have hxx0 : ‖x - x₀‖ ≤ 2 * R := by
      calc ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
        _ ≤ R + R := add_le_add (hSR x hxS) (hSR x₀ hx₀S)
        _ = 2 * R := by ring
    have h1 : g x - g x₀ ≤ L * (2 * R) :=
      (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_left hxx0 hL_nn))
    have h2 : g x₀ ≤ |g x₀| := le_abs_self _
    linarith
  have hgy_low : -(θ / 2) * (1 + M_y) ≤ g y := by
    have h1 := hquad y
    rw [EReal.coe_le_coe_iff] at h1
    nlinarith
  have heq := NonsmoothOptimization.moreauEnvelope_eq_toReal_add_div_of_isErealWeaklyConvex
    hpropE hlscE hwcE hμ_nn hρμ x
  have hle := NonsmoothOptimization.moreauEnvelope_le_toReal_add_div_of_isErealWeaklyConvex
    hpropE hlscE hwcE hμ_nn hρμ x (EReal.coe_ne_top (g x))
  simp only [EReal.toReal_coe, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero] at heq hle
  have hdiff_sq : ‖x - y‖ ^ 2 ≤ 2 * (μ : ℝ) * C₀ := by
    have h1 : ‖x - y‖ ^ 2 / (2 * (μ : ℝ)) ≤ g x - g y := by linarith
    have h2 : g x - g y ≤ C₀ := by
      have hC := le_max_right (1 : ℝ) (|g x₀| + L * (2 * R) + (θ / 2) * (1 + M_y))
      dsimp only [C₀]
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith
  have hdiff_le1 : ‖x - y‖ ≤ 1 := by
    have hμ_c : (μ : ℝ) ≤ 1 / (2 * C₀) := (lt_of_lt_of_le hμ_lt (min_le_right _ _)).le
    have hsq1 : ‖x - y‖ ^ 2 ≤ 1 := by
      have hmul : 2 * (μ : ℝ) * C₀ ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hμ_c (by norm_num : (0 : ℝ) ≤ 2)
        have h2 := mul_le_mul_of_nonneg_right h1 hC₀_pos.le
        have hne : C₀ ≠ 0 := hC₀_pos.ne'
        field_simp [hne] at h2 ⊢
        linarith
      linarith
    nlinarith [norm_nonneg (x - y)]
  have hy_norm : ‖y‖ ≤ R + 1 := by
    calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le x (x - y)
      _ ≤ R + 1 := add_le_add (hSR x hxS) hdiff_le1
  have hgrad_eq : ∇ (TauCeti.moreauEnvelope (fun z ↦ (g z : EReal)) μ) x =
      (μ : ℝ)⁻¹ • (x - y) :=
    NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
      hpropE hlscE hwcE hμ_nn hρμ x
  have hgrad_mem := NonsmoothOptimization.smul_sub_proximalMap_mem_innerLimitingSubdiff
    hpropE hlscE hwcE hμ_nn hρμ x
  have hgrad_bound : ‖∇ (TauCeti.moreauEnvelope (fun z ↦ (g z : EReal)) μ) x‖ ≤ L := by
    rw [hgrad_eq]
    exact norm_le_of_mem_innerLimitingSubdiff_and_lipschitzOn hρ hwc hL_nn hg_lip hy_norm
      hgrad_mem
  have hnorm_eq : ‖∇ (TauCeti.moreauEnvelope (fun z ↦ (g z : EReal)) μ) x‖ =
      (μ : ℝ)⁻¹ * ‖x - y‖ := by
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hμ_pos.le)]
  exact ⟨hnorm_eq, hgrad_bound, hnorm_eq ▸ hgrad_bound⟩

end BoundedSetMoreauGrad

end

end Papers.arxiv_2502_00525
