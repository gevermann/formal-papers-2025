module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Ceci, Luca Semerari, "Explicit
   Solution to a government debt reduction problem: a stochastic control approach",
   arXiv:2512.15296 (v1), https://arxiv.org/abs/2512.15296. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15296.SubcriticalThreshold

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Smooth Pasting, C^2 Regularity, and Polynomial Growth of the Subcritical Value

This module establishes the analytical regularity of the candidate value function `subcriticalValue`
in the subcritical regime `0 < α < 1` (Section 3, Eqs. (3.19)–(3.23) and Proposition 3.6 of
Ceci and Semerari, `arXiv:2512.15296v1`, CC BY 4.0):

1. **Branch derivatives and smooth pasting (`subcritical_smooth_pasting`)**: computes first and
   second derivatives of `subcriticalLeftBranch` and `subcriticalRightBranch` on `(0, ∞)` and
   proves order-2 smooth pasting `f₁(b) = f₂(b)`, `f₁'(b) = f₂'(b)`, and `f₁''(b) = f₂''(b)` at
   `b = subcriticalThreshold`.
2. **Global derivatives on `(0, ∞)` (`hasDerivAt_subcriticalValue`,
   `hasDerivAt_deriv_subcriticalValue`)**: glues the left and right branch derivatives across
   `(0, b]` and `[b, ∞)` using order-2 smooth pasting.
3. **`C^2((0, ∞))` regularity and polynomial growth (`contDiffOn_subcriticalValue`,
   `contDiffOn_subcriticalValue_of_bounded`, `subcriticalValue_polyBound`,
   `subcriticalValue_polyBound_of_bounded`)**: proves `subcriticalValue ∈ C^2((0, ∞))` and
   `|V(y)| ≤ C₁ (1 + y^m)` on `(0, ∞)`.

## Main declarations

* `Papers.arxiv_2512_15296.hasDerivAt_subcriticalLeftBranch`,
  `Papers.arxiv_2512_15296.hasDerivAt_subcriticalRightBranch`
* `Papers.arxiv_2512_15296.hasDerivAt_deriv_subcriticalLeftBranch`,
  `Papers.arxiv_2512_15296.hasDerivAt_deriv_subcriticalRightBranch`
* `Papers.arxiv_2512_15296.subcritical_smooth_pasting`
* `Papers.arxiv_2512_15296.hasDerivAt_subcriticalValue`,
  `Papers.arxiv_2512_15296.deriv_subcriticalValue`,
  `Papers.arxiv_2512_15296.hasDerivAt_deriv_subcriticalValue`,
  `Papers.arxiv_2512_15296.deriv_deriv_subcriticalValue`
* `Papers.arxiv_2512_15296.contDiffOn_subcriticalValue`,
  `Papers.arxiv_2512_15296.contDiffOn_subcriticalValue_of_bounded`
* `Papers.arxiv_2512_15296.subcriticalValue_polyBound`,
  `Papers.arxiv_2512_15296.subcriticalValue_polyBound_of_bounded`

## Source correspondence

* `main.tex` (`arXiv:2512.15296v1`):
  * Eqs. `\eqref{ramo1}`–`\eqref{gamma}` and Proposition 3.6 (`\label{propvfun}`, lines 639–1043).

## Formalization notes

* Uses the repaired particular-solution coefficient `particularCoeff μ σ lam m` (`μ m` instead of
  the printed `μ (m - 1)` typo in Lemma 3.4 / Eq. `\eqref{gamma}`, `main.tex:710`).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2512_15296

/-! ### 1. Branch derivatives and order-2 smooth pasting -/

/-- First derivative of `subcriticalLeftBranch` at `y > 0`. -/
theorem hasDerivAt_subcriticalLeftBranch {r g₀ σ U₁ U₂ α C k lam m y : ℝ} (hy : 0 < y) :
    HasDerivAt (subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m)
      (subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m *
          charRootPos (r - g₀ + (1 - α) * U₁) σ lam *
          y ^ (charRootPos (r - g₀ + (1 - α) * U₁) σ lam - 1) +
        C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * m * y ^ (m - 1)) y := by
  have heq : subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m = fun z : ℝ ↦
      subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m *
          z ^ charRootPos (r - g₀ + (1 - α) * U₁) σ lam +
        C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * z ^ m - k * U₁ / lam :=
    funext (subcriticalLeftBranch_apply r g₀ σ U₁ U₂ α C k lam m)
  rw [heq]
  exact ((hasDerivAt_const_mul_rpow hy).fun_add
    (hasDerivAt_const_mul_rpow hy)).sub_const (k * U₁ / lam)

/-- First derivative of `subcriticalRightBranch` at `y > 0`. -/
theorem hasDerivAt_subcriticalRightBranch {r g₀ σ U₁ U₂ α C k lam m y : ℝ} (hy : 0 < y) :
    HasDerivAt (subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m)
      (subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m *
          charRootNeg (r - g₀ - (1 - α) * U₂) σ lam *
          y ^ (charRootNeg (r - g₀ - (1 - α) * U₂) σ lam - 1) +
        C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * m * y ^ (m - 1)) y := by
  have heq : subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m = fun z : ℝ ↦
      subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m *
          z ^ charRootNeg (r - g₀ - (1 - α) * U₂) σ lam +
        C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * z ^ m + k * U₂ / lam :=
    funext (subcriticalRightBranch_apply r g₀ σ U₁ U₂ α C k lam m)
  rw [heq]
  exact ((hasDerivAt_const_mul_rpow hy).fun_add
    (hasDerivAt_const_mul_rpow hy)).add_const (k * U₂ / lam)

/-- Second derivative of `subcriticalLeftBranch` at `y > 0`. -/
theorem hasDerivAt_deriv_subcriticalLeftBranch {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hy : 0 < y) :
    HasDerivAt (deriv (subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m))
      (subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m *
          charRootPos (r - g₀ + (1 - α) * U₁) σ lam *
          (charRootPos (r - g₀ + (1 - α) * U₁) σ lam - 1) *
          y ^ (charRootPos (r - g₀ + (1 - α) * U₁) σ lam - 2) +
        C * particularCoeff (r - g₀ + (1 - α) * U₁) σ lam m * m * (m - 1) *
          y ^ (m - 2)) y := by
  set μ₁ := r - g₀ + (1 - α) * U₁
  set γ₂ := charRootPos μ₁ σ lam
  set ζ₁ := particularCoeff μ₁ σ lam m
  set A₁ := subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m
  have hev : deriv (subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m) =ᶠ[𝓝 y]
      fun z : ℝ ↦ A₁ * γ₂ * z ^ (γ₂ - 1) + C * ζ₁ * m * z ^ (m - 1) := by
    filter_upwards [eventually_gt_nhds hy] with z hz
    exact (hasDerivAt_subcriticalLeftBranch hz).deriv
  have hd := (hasDerivAt_const_mul_rpow (a := A₁ * γ₂) (p := γ₂ - 1) hy).fun_add
    (hasDerivAt_const_mul_rpow (a := C * ζ₁ * m) (p := m - 1) hy)
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring_nf)

/-- Second derivative of `subcriticalRightBranch` at `y > 0`. -/
theorem hasDerivAt_deriv_subcriticalRightBranch {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hy : 0 < y) :
    HasDerivAt (deriv (subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m))
      (subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m *
          charRootNeg (r - g₀ - (1 - α) * U₂) σ lam *
          (charRootNeg (r - g₀ - (1 - α) * U₂) σ lam - 1) *
          y ^ (charRootNeg (r - g₀ - (1 - α) * U₂) σ lam - 2) +
        C * particularCoeff (r - g₀ - (1 - α) * U₂) σ lam m * m * (m - 1) *
          y ^ (m - 2)) y := by
  set μ₂ := r - g₀ - (1 - α) * U₂
  set bg₁ := charRootNeg μ₂ σ lam
  set ζ₂ := particularCoeff μ₂ σ lam m
  set A₂ := subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m
  have hev : deriv (subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m) =ᶠ[𝓝 y]
      fun z : ℝ ↦ A₂ * bg₁ * z ^ (bg₁ - 1) + C * ζ₂ * m * z ^ (m - 1) := by
    filter_upwards [eventually_gt_nhds hy] with z hz
    exact (hasDerivAt_subcriticalRightBranch hz).deriv
  have hd := (hasDerivAt_const_mul_rpow (a := A₂ * bg₁) (p := bg₁ - 1) hy).fun_add
    (hasDerivAt_const_mul_rpow (a := C * ζ₂ * m) (p := m - 1) hy)
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring_nf)

private lemma subcritical_smooth_pasting_alg {C ζ₁ ζ₂ γ₂ bg₁ m k U₁ U₂ lam b : ℝ}
    (hC : C ≠ 0) (hlam : lam ≠ 0) (hb : b ≠ 0) (hbgm : bg₁ - m ≠ 0) (hmbg : m - bg₁ ≠ 0)
    (hγm : γ₂ - m ≠ 0) (hζ : ζ₁ - ζ₂ ≠ 0) (hγbg : γ₂ - bg₁ ≠ 0) :
    let bm := bg₁ * γ₂ * k * (U₁ + U₂) / (C * lam * (bg₁ - m) * (γ₂ - m) * (ζ₁ - ζ₂))
    let A₁b := -(k * (U₁ + U₂) * (-bg₁) * m) / (lam * (γ₂ - m) * (γ₂ - bg₁))
    let A₂b := -(k * (U₁ + U₂) * γ₂ * m) / (lam * (m - bg₁) * (γ₂ - bg₁))
    (A₁b + C * ζ₁ * bm - k * U₁ / lam = A₂b + C * ζ₂ * bm + k * U₂ / lam) ∧
      (A₁b * γ₂ / b + C * ζ₁ * m * (bm / b) = A₂b * bg₁ / b + C * ζ₂ * m * (bm / b)) ∧
      (A₁b * γ₂ * (γ₂ - 1) / b ^ 2 + C * ζ₁ * m * (m - 1) * (bm / b ^ 2) =
        A₂b * bg₁ * (bg₁ - 1) / b ^ 2 + C * ζ₂ * m * (m - 1) * (bm / b ^ 2)) := by
  intro bm A₁b A₂b
  refine ⟨?_, ?_, ?_⟩ <;> · rw [← sub_eq_zero]; dsimp only [bm, A₁b, A₂b]; field_simp; ring

/-- Order-2 smooth pasting at `b` under the quadratic bound. -/
theorem subcritical_smooth_pasting_of_quad {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0) :
    let f₁ := subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m
    let f₂ := subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m
    let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
    f₁ b = f₂ b ∧ deriv f₁ b = deriv f₂ b ∧ deriv (deriv f₁) b = deriv (deriv f₂) b := by
  intro f₁ f₂ b
  set μ₁ := r - g₀ + (1 - α) * U₁
  set μ₂ := r - g₀ - (1 - α) * U₂
  set γ₂ := charRootPos μ₁ σ lam
  set bg₁ := charRootNeg μ₂ σ lam
  set ζ₁ := particularCoeff μ₁ σ lam m
  set ζ₂ := particularCoeff μ₂ σ lam m
  set A₁ := subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m
  set A₂ := subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m
  obtain ⟨hbg₁, hγ₂, _, hζ, _, _⟩ := subcritical_roots_of_quad hσ hU₁ hU₂ hα1 hm hlam0 hquad₁
  change bg₁ < 0 at hbg₁
  change m < γ₂ at hγ₂
  change ζ₂ < ζ₁ at hζ
  obtain ⟨hb_pos, hb_pow⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have h1 := subcriticalCoeff₁_mul_rpow_eq_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have h2 := subcriticalCoeff₂_mul_rpow_eq_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have halg := subcritical_smooth_pasting_alg (C := C) (ζ₁ := ζ₁) (ζ₂ := ζ₂) (γ₂ := γ₂)
    (bg₁ := bg₁) (m := m) (k := k) (U₁ := U₁) (U₂ := U₂) (lam := lam) (b := b)
    hC.ne' hlam0.ne' hb_pos.ne' (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hpow1 (p : ℝ) : b ^ (p - 1) = b ^ p / b := by
    rw [Real.rpow_sub hb_pos p 1, Real.rpow_one]
  have hpow2 (p : ℝ) : b ^ (p - 2) = b ^ p / b ^ 2 := by
    rw [Real.rpow_sub hb_pos p 2, Real.rpow_two]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [f₁, f₂]
    rw [subcriticalLeftBranch_apply, subcriticalRightBranch_apply]
    change A₁ * b ^ γ₂ + C * ζ₁ * b ^ m - k * U₁ / lam =
      A₂ * b ^ bg₁ + C * ζ₂ * b ^ m + k * U₂ / lam
    rw [h1, h2, hb_pow]
    exact halg.1
  · dsimp [f₁, f₂]
    rw [(hasDerivAt_subcriticalLeftBranch hb_pos).deriv,
      (hasDerivAt_subcriticalRightBranch hb_pos).deriv]
    change A₁ * γ₂ * b ^ (γ₂ - 1) + C * ζ₁ * m * b ^ (m - 1) =
      A₂ * bg₁ * b ^ (bg₁ - 1) + C * ζ₂ * m * b ^ (m - 1)
    rw [hpow1 γ₂, hpow1 bg₁, hpow1 m,
      show A₁ * γ₂ * (b ^ γ₂ / b) = (A₁ * b ^ γ₂) * γ₂ / b by ring,
      show A₂ * bg₁ * (b ^ bg₁ / b) = (A₂ * b ^ bg₁) * bg₁ / b by ring, h1, h2, hb_pow]
    exact halg.2.1
  · dsimp [f₁, f₂]
    rw [(hasDerivAt_deriv_subcriticalLeftBranch hb_pos).deriv,
      (hasDerivAt_deriv_subcriticalRightBranch hb_pos).deriv]
    change A₁ * γ₂ * (γ₂ - 1) * b ^ (γ₂ - 2) + C * ζ₁ * m * (m - 1) * b ^ (m - 2) =
      A₂ * bg₁ * (bg₁ - 1) * b ^ (bg₁ - 2) + C * ζ₂ * m * (m - 1) * b ^ (m - 2)
    rw [hpow2 γ₂, hpow2 bg₁, hpow2 m,
      show A₁ * γ₂ * (γ₂ - 1) * (b ^ γ₂ / b ^ 2) =
        (A₁ * b ^ γ₂) * γ₂ * (γ₂ - 1) / b ^ 2 by ring,
      show A₂ * bg₁ * (bg₁ - 1) * (b ^ bg₁ / b ^ 2) =
        (A₂ * b ^ bg₁) * bg₁ * (bg₁ - 1) / b ^ 2 by ring, h1, h2, hb_pow]
    exact halg.2.2

/-- Smooth pasting at the threshold `b`: the two branches match to order 2 at `x = b`. -/
theorem subcritical_smooth_pasting {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) :
    let f₁ := subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m
    let f₂ := subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m
    let b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
    f₁ b = f₂ b ∧ deriv f₁ b = deriv f₂ b ∧ deriv (deriv f₁) b = deriv (deriv f₂) b := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcritical_smooth_pasting_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁

/-! ### 2. First and second derivatives of the subcritical value function -/

private lemma Ioc_union_Ici_eq_Ioi {b : ℝ} (hb : 0 < b) : Ioc (0 : ℝ) b ∪ Ici b = Ioi 0 := by
  ext z
  simp only [mem_union, mem_Ioc, mem_Ici, mem_Ioi]
  exact ⟨fun h ↦ h.elim (·.1) (hb.trans_le), fun h ↦ (le_or_gt z b).imp (⟨h, ·⟩) (·.le)⟩

private lemma piecewise_hasDerivAt {f₁ f₂ v : ℝ → ℝ} {b y : ℝ}
    (hb : 0 < b) (hy : 0 < y)
    (hv : ∀ z, 0 < z → v z = if z ≤ b then f₁ z else f₂ z)
    (hf₁ : HasDerivAt f₁ (deriv f₁ y) y) (hf₂ : HasDerivAt f₂ (deriv f₂ y) y)
    (h0 : f₁ b = f₂ b) (h1 : deriv f₁ b = deriv f₂ b) :
    HasDerivAt v (if y ≤ b then deriv f₁ y else deriv f₂ y) y := by
  rcases lt_trichotomy y b with hlt | heq | hgt
  · simp only [hlt.le, ↓reduceIte]
    refine hf₁.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hy hlt] with z hz
    rw [hv z hz.1, ite_eq_left_iff.mpr fun h ↦ absurd hz.2.le h]
  · rw [heq]
    simp only [le_rfl, ↓reduceIte]
    have hleft : HasDerivWithinAt v (deriv f₁ b) (Ioc 0 b) b :=
      (heq ▸ hf₁).hasDerivWithinAt.congr
        (fun z hz ↦ by rw [hv z hz.1, ite_eq_left_iff.mpr fun h ↦ absurd hz.2 h])
        (by rw [hv b hb, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h])
    have hright : HasDerivWithinAt v (deriv f₁ b) (Ici b) b :=
      (h1 ▸ heq ▸ hf₂).hasDerivWithinAt.congr (fun z hz ↦ by
        rw [hv z (hb.trans_le hz)]
        rcases eq_or_lt_of_le hz with rfl | hlt
        · simp [h0]
        · simp [hlt.not_ge])
        (by rw [hv b hb]; simp [h0])
    exact (Ioc_union_Ici_eq_Ioi hb ▸ hleft.union hright).hasDerivAt (Ioi_mem_nhds hb)
  · simp only [hgt.not_ge, ↓reduceIte]
    refine hf₂.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with z hz
    rw [hv z (hb.trans hz), ite_eq_right_iff.mpr fun h ↦ absurd h hz.not_ge]

/-- First derivative property of `subcriticalValue` on `(0, ∞)` under the quadratic bound. -/
theorem hasDerivAt_subcriticalValue_of_quad {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0)
    (hy : 0 < y) :
    HasDerivAt (subcriticalValue r g₀ σ U₁ U₂ α C k lam m)
      (if y ≤ subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m then
        deriv (subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m) y
      else
        deriv (subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m) y) y := by
  obtain ⟨hb_pos, _⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hp := subcritical_smooth_pasting_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hd1 := (hasDerivAt_subcriticalLeftBranch (r := r) (g₀ := g₀) (σ := σ) (U₁ := U₁)
    (U₂ := U₂) (α := α) (C := C) (k := k) (lam := lam) (m := m) hy).congr_deriv
    (hasDerivAt_subcriticalLeftBranch hy).deriv.symm
  have hd2 := (hasDerivAt_subcriticalRightBranch (r := r) (g₀ := g₀) (σ := σ) (U₁ := U₁)
    (U₂ := U₂) (α := α) (C := C) (k := k) (lam := lam) (m := m) hy).congr_deriv
    (hasDerivAt_subcriticalRightBranch hy).deriv.symm
  exact piecewise_hasDerivAt hb_pos hy (fun z _ ↦ by
    simp [subcriticalValue_apply, subcriticalLeftBranch_apply, subcriticalRightBranch_apply])
    hd1 hd2 hp.1 hp.2.1

/-- First derivative property of `subcriticalValue` on `(0, ∞)`. -/
theorem hasDerivAt_subcriticalValue {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) (hy : 0 < y) :
    HasDerivAt (subcriticalValue r g₀ σ U₁ U₂ α C k lam m)
      (if y ≤ subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m then
        deriv (subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m) y
      else
        deriv (subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m) y) y := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact hasDerivAt_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hy

/-- Formula for `deriv (subcriticalValue ...)` on `(0, ∞)`. -/
theorem deriv_subcriticalValue {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) (hy : 0 < y) :
    deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y =
      if y ≤ subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m then
        deriv (subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m) y
      else
        deriv (subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m) y :=
  (hasDerivAt_subcriticalValue hr hσ hU₁ hU₂ hα0 hα1 hgBar₁ hC hk hm hlam hy).deriv

/-- Left-branch derivative equality for `subcriticalValue` on `(0, b]`. -/
theorem deriv_subcriticalValue_left_eq {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0)
    (hy0 : 0 < y) (hyb : y ≤ subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m) :
    deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y =
      deriv (subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m) y := by
  rw [(hasDerivAt_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hy0).deriv,
    ite_eq_left_iff.mpr fun h ↦ absurd hyb h]

/-- Right-branch derivative equality for `subcriticalValue` on `[b, ∞)`. -/
theorem deriv_subcriticalValue_right_eq {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0)
    (hby : subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m ≤ y) :
    deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) y =
      deriv (subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m) y := by
  obtain ⟨hb_pos, _⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  rw [(hasDerivAt_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
    (hb_pos.trans_le hby)).deriv]
  rcases eq_or_lt_of_le hby with rfl | hlt
  · simp [(subcritical_smooth_pasting_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁).2.1]
  · simp [hlt.not_ge]

/-- Second derivative property of `subcriticalValue` on `(0, ∞)` under the quadratic bound. -/
theorem hasDerivAt_deriv_subcriticalValue_of_quad {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0)
    (hy : 0 < y) :
    HasDerivAt (deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m))
      (if y ≤ subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m then
        deriv (deriv (subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m)) y
      else
        deriv (deriv (subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m)) y) y := by
  obtain ⟨hb_pos, _⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hp := subcritical_smooth_pasting_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hd1 := (hasDerivAt_deriv_subcriticalLeftBranch (r := r) (g₀ := g₀) (σ := σ) (U₁ := U₁)
    (U₂ := U₂) (α := α) (C := C) (k := k) (lam := lam) (m := m) hy).congr_deriv
    (hasDerivAt_deriv_subcriticalLeftBranch hy).deriv.symm
  have hd2 := (hasDerivAt_deriv_subcriticalRightBranch (r := r) (g₀ := g₀) (σ := σ) (U₁ := U₁)
    (U₂ := U₂) (α := α) (C := C) (k := k) (lam := lam) (m := m) hy).congr_deriv
    (hasDerivAt_deriv_subcriticalRightBranch hy).deriv.symm
  exact piecewise_hasDerivAt hb_pos hy (fun z hz ↦
    (hasDerivAt_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hz).deriv)
    hd1 hd2 hp.2.1 hp.2.2

/-- Second derivative property of `subcriticalValue` on `(0, ∞)`. -/
theorem hasDerivAt_deriv_subcriticalValue {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) (hy : 0 < y) :
    HasDerivAt (deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m))
      (if y ≤ subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m then
        deriv (deriv (subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m)) y
      else
        deriv (deriv (subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m)) y) y := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact hasDerivAt_deriv_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hy

/-- Formula for `deriv (deriv (subcriticalValue ...))` on `(0, ∞)`. -/
theorem deriv_deriv_subcriticalValue {r g₀ σ U₁ U₂ α C k lam m y : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) (hy : 0 < y) :
    deriv (deriv (subcriticalValue r g₀ σ U₁ U₂ α C k lam m)) y =
      if y ≤ subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m then
        deriv (deriv (subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m)) y
      else
        deriv (deriv (subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m)) y :=
  (hasDerivAt_deriv_subcriticalValue hr hσ hU₁ hU₂ hα0 hα1 hgBar₁ hC hk hm hlam hy).deriv

/-! ### 3. C^2 regularity and polynomial growth -/

/-- `subcriticalValue` is `C^2` on `(0, ∞)` under the quadratic bound. -/
theorem contDiffOn_subcriticalValue_of_quad {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0) :
    ContDiffOn ℝ 2 (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) (Ioi 0) := by
  set b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
  set f₁ := subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m
  set f₂ := subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m
  set v := subcriticalValue r g₀ σ U₁ U₂ α C k lam m
  obtain ⟨hb_pos, _⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have hp := subcritical_smooth_pasting_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have cont_second {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ioi 0)) :
      ContinuousOn (deriv (deriv g)) (Ioi 0) := by
    have h1 : ContDiffOn ℝ 1 (deriv g) (Ioi 0) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp (by
        rwa [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at hg)).2.2
    exact contDiffOn_zero.mp ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp (by
      rwa [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num] at h1)).2.2
  have hf₁'' := cont_second (contDiffOn_subcriticalLeftBranch r g₀ σ U₁ U₂ α C k lam m)
  have hf₂'' := cont_second (contDiffOn_subcriticalRightBranch r g₀ σ U₁ U₂ α C k lam m)
  have hv''_eq (z : ℝ) (hz : 0 < z) :
      deriv (deriv v) z = if z ≤ b then deriv (deriv f₁) z else deriv (deriv f₂) z :=
    (hasDerivAt_deriv_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁ hz).deriv
  have hv''_cont : ContinuousOn (deriv (deriv v)) (Ioi 0) := by
    intro y (hy : 0 < y)
    rcases lt_trichotomy y b with hlt | heq | hgt
    · refine (hf₁''.continuousAt (Ioi_mem_nhds hy) |>.congr ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds hy hlt] with z hz
      rw [hv''_eq z hz.1, ite_eq_left_iff.mpr fun h ↦ absurd hz.2.le h]
    · rw [heq]
      have hc1 : ContinuousWithinAt (deriv (deriv v)) (Ioc 0 b) b :=
        (hf₁''.continuousAt (Ioi_mem_nhds hb_pos)).continuousWithinAt.congr
          (fun z hz ↦ by rw [hv''_eq z hz.1, ite_eq_left_iff.mpr fun h ↦ absurd hz.2 h])
          (by rw [hv''_eq b hb_pos, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h])
      have hc2 : ContinuousWithinAt (deriv (deriv v)) (Ici b) b :=
        (hf₂''.continuousAt (Ioi_mem_nhds hb_pos)).continuousWithinAt.congr (fun z hz ↦ by
          rw [hv''_eq z (hb_pos.trans_le hz)]
          rcases eq_or_lt_of_le hz with rfl | hlt
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
            exact hp.2.2
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge])
          (by
            rw [hv''_eq b hb_pos, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
            exact hp.2.2)
      exact (Ioc_union_Ici_eq_Ioi hb_pos ▸ hc1.union hc2)
    · refine (hf₂''.continuousAt (Ioi_mem_nhds hy) |>.congr ?_).continuousWithinAt
      filter_upwards [eventually_gt_nhds hgt] with z hz
      rw [hv''_eq z (hb_pos.trans hz), ite_eq_right_iff.mpr fun h ↦ absurd h hz.not_ge]
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun y hy ↦ (hasDerivAt_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0
    hquad₁ hy).differentiableAt.differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun y hy ↦ (hasDerivAt_deriv_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0
    hquad₁ hy).differentiableAt.differentiableWithinAt, fun h ↦ absurd h (by simp),
    contDiffOn_zero.mpr hv''_cont⟩

/-- `subcriticalValue` is `C^2` on `(0, ∞)`. -/
theorem contDiffOn_subcriticalValue {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) :
    ContDiffOn ℝ 2 (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) (Ioi 0) := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact contDiffOn_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁

/-- `IsBoundedGrowthRate` variant of `contDiffOn_subcriticalValue`. -/
theorem contDiffOn_subcriticalValue_of_bounded {r g₀ σ U₁ U₂ α gBar₁ gBar₂ C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) :
    ContDiffOn ℝ 2 (subcriticalValue r g₀ σ U₁ U₂ α C k lam m) (Ioi 0) := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_bounded hr hU₁ hU₂ hα0 hα1 hg hm hlam
  exact contDiffOn_subcriticalValue_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁

/-- Polynomial growth bound `|V(y)| ≤ C₁ (1 + y^m)` on `(0, ∞)` under the quadratic bound. -/
theorem subcriticalValue_polyBound_of_quad {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα1 : α < 1)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m) (hlam0 : 0 < lam)
    (hquad₁ : (1 / 2) * σ ^ 2 * m * (m - 1) + (r - g₀ + (1 - α) * U₁) * m - lam < 0) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ y : ℝ, 0 < y →
      |subcriticalValue r g₀ σ U₁ U₂ α C k lam m y| ≤ C₁ * (1 + y ^ m) := by
  set μ₁ := r - g₀ + (1 - α) * U₁
  set μ₂ := r - g₀ - (1 - α) * U₂
  set γ₂ := charRootPos μ₁ σ lam
  set bg₁ := charRootNeg μ₂ σ lam
  set ζ₁ := particularCoeff μ₁ σ lam m
  set ζ₂ := particularCoeff μ₂ σ lam m
  set b := subcriticalThreshold r g₀ σ U₁ U₂ α C k lam m
  set A₁ := subcriticalCoeff₁ r g₀ σ U₁ U₂ α C k lam m
  set A₂ := subcriticalCoeff₂ r g₀ σ U₁ U₂ α C k lam m
  obtain ⟨hbg₁, hγ₂, _, _, _, _⟩ := subcritical_roots_of_quad hσ hU₁ hU₂ hα1 hm hlam0 hquad₁
  change bg₁ < 0 at hbg₁
  change m < γ₂ at hγ₂
  obtain ⟨hb_pos, _⟩ :=
    subcriticalThreshold_pos_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁
  have h_bγ : 0 ≤ b ^ γ₂ := (Real.rpow_pos_of_pos hb_pos γ₂).le
  have h_bbg : 0 ≤ b ^ bg₁ := (Real.rpow_pos_of_pos hb_pos bg₁).le
  let C₁ : ℝ :=
    |A₁| * b ^ γ₂ + |A₂| * b ^ bg₁ + |C * ζ₁| + |C * ζ₂| + |k * U₁ / lam| + |k * U₂ / lam| + 1
  have hC₁_1 : |A₁| * b ^ γ₂ + |k * U₁ / lam| ≤ C₁ := by
    dsimp only [C₁]
    linarith [mul_nonneg (abs_nonneg A₂) h_bbg, abs_nonneg (C * ζ₁), abs_nonneg (C * ζ₂),
      abs_nonneg (k * U₂ / lam)]
  have hC₁_2 : |A₂| * b ^ bg₁ + |k * U₂ / lam| ≤ C₁ := by
    dsimp only [C₁]
    linarith [abs_nonneg (C * ζ₁), abs_nonneg (C * ζ₂), abs_nonneg (k * U₁ / lam),
      mul_nonneg (abs_nonneg A₁) h_bγ]
  have hC₁_ζ₁ : |C * ζ₁| ≤ C₁ := by
    dsimp only [C₁]
    linarith [abs_nonneg (C * ζ₂), abs_nonneg (k * U₁ / lam), abs_nonneg (k * U₂ / lam),
      mul_nonneg (abs_nonneg A₁) h_bγ, mul_nonneg (abs_nonneg A₂) h_bbg]
  have hC₁_ζ₂ : |C * ζ₂| ≤ C₁ := by
    dsimp only [C₁]
    linarith [abs_nonneg (C * ζ₁), abs_nonneg (k * U₁ / lam), abs_nonneg (k * U₂ / lam),
      mul_nonneg (abs_nonneg A₁) h_bγ, mul_nonneg (abs_nonneg A₂) h_bbg]
  refine ⟨C₁, by positivity, fun y hy ↦ ?_⟩
  rw [subcriticalValue_apply]
  have hypow : 0 ≤ y ^ m := Real.rpow_nonneg hy.le m
  split_ifs with hyb
  · change y ≤ b at hyb
    have hyγ := Real.rpow_le_rpow hy.le hyb (by linarith : 0 ≤ γ₂)
    calc |A₁ * y ^ γ₂ + C * ζ₁ * y ^ m - k * U₁ / lam|
        ≤ |A₁ * y ^ γ₂| + |C * ζ₁ * y ^ m| + |k * U₁ / lam| := by
          linarith [abs_sub (A₁ * y ^ γ₂ + C * ζ₁ * y ^ m) (k * U₁ / lam),
            abs_add_le (A₁ * y ^ γ₂) (C * ζ₁ * y ^ m)]
      _ = |A₁| * y ^ γ₂ + |C * ζ₁| * y ^ m + |k * U₁ / lam| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy.le γ₂), abs_of_nonneg hypow]
      _ ≤ |A₁| * b ^ γ₂ + |C * ζ₁| * y ^ m + |k * U₁ / lam| := by
          linarith [mul_le_mul_of_nonneg_left hyγ (abs_nonneg A₁)]
      _ = (|A₁| * b ^ γ₂ + |k * U₁ / lam|) + |C * ζ₁| * y ^ m := by ring
      _ ≤ C₁ + C₁ * y ^ m := add_le_add hC₁_1 (mul_le_mul_of_nonneg_right hC₁_ζ₁ hypow)
      _ = C₁ * (1 + y ^ m) := by ring
  · change ¬y ≤ b at hyb
    have hybg := Real.rpow_le_rpow_of_nonpos hb_pos (le_of_not_ge hyb) hbg₁.le
    calc |A₂ * y ^ bg₁ + C * ζ₂ * y ^ m + k * U₂ / lam|
        ≤ |A₂ * y ^ bg₁| + |C * ζ₂ * y ^ m| + |k * U₂ / lam| := by
          linarith [abs_add_le (A₂ * y ^ bg₁ + C * ζ₂ * y ^ m) (k * U₂ / lam),
            abs_add_le (A₂ * y ^ bg₁) (C * ζ₂ * y ^ m)]
      _ = |A₂| * y ^ bg₁ + |C * ζ₂| * y ^ m + |k * U₂ / lam| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy.le bg₁), abs_of_nonneg hypow]
      _ ≤ |A₂| * b ^ bg₁ + |C * ζ₂| * y ^ m + |k * U₂ / lam| := by
          linarith [mul_le_mul_of_nonneg_left hybg (abs_nonneg A₂)]
      _ = (|A₂| * b ^ bg₁ + |k * U₂ / lam|) + |C * ζ₂| * y ^ m := by ring
      _ ≤ C₁ + C₁ * y ^ m := add_le_add hC₁_2 (mul_le_mul_of_nonneg_right hC₁_ζ₂ hypow)
      _ = C₁ * (1 + y ^ m) := by ring

/-- Polynomial growth bound `|V(y)| ≤ C₁ (1 + y^m)` on `(0, ∞)` for `subcriticalValue`. -/
theorem subcriticalValue_polyBound {r g₀ σ U₁ U₂ α C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hgBar₁ : g₀ - α * U₂ < 0) (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ (g₀ - α * U₂) m < lam) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ y : ℝ, 0 < y →
      |subcriticalValue r g₀ σ U₁ U₂ α C k lam m y| ≤ C₁ * (1 + y ^ m) := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_standing hr hU₁ hU₂ hα0 hα1 hgBar₁ hm hlam
  exact subcriticalValue_polyBound_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁

/-- `IsBoundedGrowthRate` variant of `subcriticalValue_polyBound`. -/
theorem subcriticalValue_polyBound_of_bounded {r g₀ σ U₁ U₂ α gBar₁ gBar₂ C k lam m : ℝ}
    (hr : 0 ≤ r) (hσ : 0 < σ) (hU₁ : 0 < U₁) (hU₂ : 0 < U₂) (hα0 : 0 < α) (hα1 : α < 1)
    (hg : IsBoundedGrowthRate U₁ U₂ (linearGdpGrowth g₀ α) gBar₁ gBar₂)
    (hC : 0 < C) (hk : 0 < k) (hm : 2 ≤ m)
    (hlam : growthRateUpperBound r σ U₁ gBar₁ m < lam) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ y : ℝ, 0 < y →
      |subcriticalValue r g₀ σ U₁ U₂ α C k lam m y| ≤ C₁ * (1 + y ^ m) := by
  obtain ⟨hlam0, hquad₁⟩ := quad_of_bounded hr hU₁ hU₂ hα0 hα1 hg hm hlam
  exact subcriticalValue_polyBound_of_quad hσ hU₁ hU₂ hα1 hC hk hm hlam0 hquad₁

end Papers.arxiv_2512_15296
