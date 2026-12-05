module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, "Plug and Play
   Splitting Techniques for Poisson Image Restoration", arXiv:2507.19378,
   https://arxiv.org/abs/2507.19378. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19378.AdmmSplitting

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Convergence of ADMM (Proposition 1)

This module formalizes **Proposition 1 (`\label{prp:convergence}`, `PoissPnP.tex`, lines 192–206)**
of Alessandro Benfenati, *Plug and Play Splitting Techniques for Poisson Image Restoration*
(`arXiv:2507.19378v2`), citing Setzer et al. (2012, Proposition 2.2), for general proper,
convex-epigraph, lower semicontinuous functionals $\psi : H_1 \to \overline{\mathbb{R}}$ and
$\beta\varphi : H_2 \to \overline{\mathbb{R}}$ on real Hilbert spaces:

- `subgrad_quadMin`, `firmlyNonexpansive_quadMin_image`, `admm_saddle_quadMin`.
- `admm_residuals_tendsto_zero`, `admm_dual_aux_converges` (Proposition 1, Part 0).
- `admm_primal_converges_of_unique_primal_min` (Proposition 1, Condition 1).
- `admm_primal_converges_of_unique_subproblem_min` (Proposition 1, Condition 2).
- `admm_primal_dual_converges` (Unified Proposition 1).

## Implementation notes

See `Papers/arxiv_2507_19378/README.md` (`## Formalization Notes`, item 1) regarding the
explicit saddle-point existence hypothesis added to `\label{prp:convergence}` (`PoissPnP.tex`,
lines 192–206).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2507_19378

section QuadMinSubgrad

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- First-order variational inequality for a global minimizer `x₁` of
`u ↦ ψ u + (1 / (2 * γ)) * ‖M u + c - z‖ ^ 2`: `ψ x₁` is finite and
`(ψ x₁).toReal - (ψ u).toReal ≤ γ⁻¹ * ⟪M x₁ + c - z, M u - M x₁⟫_ℝ` for every `u` with
`ψ u ≠ ⊤`. -/
theorem subgrad_quadMin
    {ψ : H₁ → EReal} {M : H₁ →L[ℝ] H₂} {c z : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_dom : ∃ u₀, ψ u₀ ≠ ⊤)
    {x₁ : H₁}
    (hmin : ∀ u : H₁,
      ψ x₁ + (((1 / (2 * γ)) * ‖M x₁ + c - z‖ ^ 2 : ℝ) : EReal) ≤
        ψ u + (((1 / (2 * γ)) * ‖M u + c - z‖ ^ 2 : ℝ) : EReal)) :
    ψ x₁ ≠ ⊤ ∧
    ∀ {u : H₁}, ψ u ≠ ⊤ →
      (ψ x₁).toReal - (ψ u).toReal ≤ γ⁻¹ * ⟪M x₁ + c - z, M u - M x₁⟫_ℝ := by
  have hx₁_top : ψ x₁ ≠ ⊤ := by
    obtain ⟨u₀, hu₀⟩ := hψ_dom
    intro htop
    have hle := hmin u₀
    rw [htop, EReal.top_add_coe, ← EReal.coe_toReal hu₀ (hψ_bot u₀), ← EReal.coe_add] at hle
    exact (EReal.coe_lt_top _).not_ge hle
  refine ⟨hx₁_top, fun {u} hu_top ↦ ?_⟩
  set a : ℝ := (ψ x₁).toReal
  set b : ℝ := (ψ u).toReal
  set d : H₂ := M x₁ + c - z
  set v : H₂ := M u - M x₁
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
      a - b ≤ γ⁻¹ * ⟪d, v⟫_ℝ + t * ((1 / (2 * γ)) * ‖v‖ ^ 2) := by
    intro t ht_pos ht_le
    have hmem₁ : (x₁, a) ∈ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
      simp [a, EReal.coe_toReal hx₁_top (hψ_bot x₁)]
    have hmem₂ : (u, b) ∈ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
      simp [b, EReal.coe_toReal hu_top (hψ_bot u)]
    have hconv_t : ψ ((1 - t) • x₁ + t • u) ≤ (((1 - t) * a + t * b : ℝ) : EReal) :=
      hψ_conv hmem₁ hmem₂ (sub_nonneg.mpr ht_le) ht_pos.le (sub_add_cancel 1 t)
    have hM_t : M ((1 - t) • x₁ + t • u) + c - z = d + t • v := by
      rw [map_add, map_smul, map_smul, sub_smul, one_smul]; dsimp only [d, v]; rw [smul_sub]; abel
    have hle := (hmin ((1 - t) • x₁ + t • u)).trans (add_le_add_left hconv_t _)
    rw [hM_t, ← EReal.coe_toReal hx₁_top (hψ_bot x₁), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    have hnorm : ‖d + t • v‖ ^ 2 = ‖d‖ ^ 2 + 2 * t * ⟪d, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
        real_inner_smul_right]; ring
    rw [hnorm] at hle
    have hdiff : t * (a - b - γ⁻¹ * ⟪d, v⟫_ℝ - t * ((1 / (2 * γ)) * ‖v‖ ^ 2)) ≤ 0 := by
      have hid : (1 / (2 * γ)) * (‖d‖ ^ 2 + 2 * t * ⟪d, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2) -
          (1 / (2 * γ)) * ‖d‖ ^ 2 =
          t * (γ⁻¹ * ⟪d, v⟫_ℝ) + t ^ 2 * ((1 / (2 * γ)) * ‖v‖ ^ 2) := by
        field_simp [hγ.ne']; ring
      linarith
    linarith [nonpos_of_mul_nonpos_right hdiff ht_pos]
  by_contra hlt; push Not at hlt
  set δ : ℝ := a - b - γ⁻¹ * ⟪d, v⟫_ℝ
  set C : ℝ := (1 / (2 * γ)) * ‖v‖ ^ 2 + 1
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hC : 0 < C := by dsimp only [C]; positivity
  set t : ℝ := min 1 (δ / (2 * C))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
  have hbound := hstep t ht_pos (min_le_left _ _)
  have htc : t * ((1 / (2 * γ)) * ‖v‖ ^ 2) ≤ δ / 2 :=
    calc t * ((1 / (2 * γ)) * ‖v‖ ^ 2)
        ≤ t * C := mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) ht_pos.le
      _ ≤ (δ / (2 * C)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
      _ = δ / 2 := by field_simp [hC.ne']
  dsimp only [δ] at htc hδ; linarith

/-- Firm nonexpansiveness of the affine image `x ↦ M x + c` of minimizers of
`u ↦ ψ u + (1 / (2 * γ)) * ‖M u + c - z‖ ^ 2` with respect to `z`. -/
theorem firmlyNonexpansive_quadMin_image
    {ψ : H₁ → EReal} {M : H₁ →L[ℝ] H₂} {c z₁ z₂ : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_dom : ∃ u₀, ψ u₀ ≠ ⊤)
    {x₁ x₂ : H₁}
    (hmin₁ : ∀ u : H₁,
      ψ x₁ + (((1 / (2 * γ)) * ‖M x₁ + c - z₁‖ ^ 2 : ℝ) : EReal) ≤
        ψ u + (((1 / (2 * γ)) * ‖M u + c - z₁‖ ^ 2 : ℝ) : EReal))
    (hmin₂ : ∀ u : H₁,
      ψ x₂ + (((1 / (2 * γ)) * ‖M x₂ + c - z₂‖ ^ 2 : ℝ) : EReal) ≤
        ψ u + (((1 / (2 * γ)) * ‖M u + c - z₂‖ ^ 2 : ℝ) : EReal)) :
    ‖(M x₁ + c) - (M x₂ + c)‖ ^ 2 ≤ ⟪z₁ - z₂, (M x₁ + c) - (M x₂ + c)⟫_ℝ := by
  obtain ⟨hx₁_top, hsub₁⟩ := subgrad_quadMin hγ hψ_conv hψ_bot hψ_dom hmin₁
  obtain ⟨hx₂_top, hsub₂⟩ := subgrad_quadMin hγ hψ_conv hψ_bot hψ_dom hmin₂
  have hsum : 0 ≤ γ⁻¹ * (⟪M x₁ + c - z₁, M x₂ - M x₁⟫_ℝ + ⟪M x₂ + c - z₂, M x₁ - M x₂⟫_ℝ) := by
    linarith [hsub₁ hx₂_top, hsub₂ hx₁_top]
  have hinner : ⟪M x₁ + c - z₁, M x₂ - M x₁⟫_ℝ + ⟪M x₂ + c - z₂, M x₁ - M x₂⟫_ℝ =
      ⟪z₁ - z₂, (M x₁ + c) - (M x₂ + c)⟫_ℝ - ‖(M x₁ + c) - (M x₂ + c)‖ ^ 2 := by
    have hdiff1 : M x₂ - M x₁ = -((M x₁ + c) - (M x₂ + c)) := by abel
    have hdiff2 : M x₁ - M x₂ = (M x₁ + c) - (M x₂ + c) := by abel
    rw [hdiff1, hdiff2, inner_neg_right, ← sub_eq_neg_add, ← inner_sub_left,
      show (M x₂ + c - z₂) - (M x₁ + c - z₁) = (z₁ - z₂) - ((M x₁ + c) - (M x₂ + c)) by abel,
      inner_sub_left, real_inner_self_eq_norm_sq]
  rw [hinner] at hsum
  linarith [nonneg_of_mul_nonneg_right hsum (inv_pos.mpr hγ)]

private lemma ereal_cancel_right {a b c : EReal} (hc_bot : c ≠ ⊥) (hc_top : c ≠ ⊤)
    (h : a + c ≤ b + c) : a ≤ b := by
  have hc_eq : c = (c.toReal : EReal) := (EReal.coe_toReal hc_top hc_bot).symm
  rw [hc_eq] at h
  have hadd := add_le_add h (le_refl ((-c.toReal : ℝ) : EReal))
  have hcan : ∀ x : EReal, x + (c.toReal : EReal) + ((-c.toReal : ℝ) : EReal) = x := by
    intro x
    induction x using EReal.rec with
    | bot | top => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  rwa [hcan, hcan] at hadd

/-- Quadratic-regularized optimality of a saddle point `(xStar, wStar, muStar)` for both the
`x`-subproblem and the `w`-subproblem at penalty parameter `0 < γ`. -/
theorem admm_saddle_quadMin
    {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_dom : ∃ u₀, ψ u₀ ≠ ⊤)
    (hφ_bot : ∀ z, (β : EReal) * φ z ≠ ⊥) (hφ_dom : ∃ w₀, (β : EReal) * φ w₀ ≠ ⊤)
    {xStar : H₁} {wStar muStar : H₂}
    (hsad : ADMM.IsAdmmSaddlePoint ψ (fun z ↦ (β : EReal) * φ z) M
      (-ContinuousLinearMap.id ℝ H₂) (-c) xStar wStar muStar) :
    (∀ u : H₁,
      ψ xStar + (((1 / (2 * γ)) * ‖M xStar + c - (wStar - γ • muStar)‖ ^ 2 : ℝ) : EReal) ≤
        ψ u + (((1 / (2 * γ)) * ‖M u + c - (wStar - γ • muStar)‖ ^ 2 : ℝ) : EReal)) ∧
    (∀ z : H₂,
      (β : EReal) * φ wStar +
        (((1 / (2 * γ)) * ‖(wStar + γ • muStar) - wStar‖ ^ 2 : ℝ) : EReal) ≤
        (β : EReal) * φ z +
          (((1 / (2 * γ)) * ‖(wStar + γ • muStar) - z‖ ^ 2 : ℝ) : EReal)) := by
  obtain ⟨u₀, hu₀⟩ := hψ_dom
  obtain ⟨w₀, hw₀⟩ := hφ_dom
  have hpf := hsad.primal_feasible hψ_bot hφ_bot ⟨u₀, w₀, hu₀, hw₀⟩
  have hfeas : M xStar + c = wStar := by
    have h := hpf.2.2.2.2
    rw [neg_apply, ContinuousLinearMap.id_apply] at h
    calc M xStar + c = (M xStar + -wStar) + wStar + c := by abel
      _ = -c + wStar + c := by rw [h]
      _ = wStar := by abel
  have hscaled := isScaledAdmmSaddlePoint_of_isAdmmSaddlePoint hγ hψ_bot hφ_bot
    ⟨u₀, w₀, hu₀, hw₀⟩ hsad
  have hsplit : ∀ (r s : ℝ), ((r - s : ℝ) : EReal) = (r : EReal) + ((-s : ℝ) : EReal) :=
    fun r s ↦ by rw [← EReal.coe_add, ← sub_eq_add_neg]
  refine ⟨fun u ↦ ?_, fun z ↦ ?_⟩
  · have hle := hscaled.2 u wStar
    rw [scaledAugLagrangian_def, scaledAugLagrangian_def, hsplit, hsplit] at hle
    have h1 := ereal_cancel_right (c := ((-(1 / (2 * γ) * ‖γ • muStar‖ ^ 2) : ℝ) : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (by simpa only [← add_assoc] using hle)
    have h2 :
        ψ xStar + (((1 / (2 * γ)) * ‖M xStar - wStar + γ • muStar + c‖ ^ 2 : ℝ) : EReal) ≤
          ψ u + (((1 / (2 * γ)) * ‖M u - wStar + γ • muStar + c‖ ^ 2 : ℝ) : EReal) :=
      ereal_cancel_right hpf.2.2.1 hpf.2.2.2.1
        ((by ac_rfl : _ = _).trans_le (h1.trans_eq (by ac_rfl)))
    have hvec : ∀ v : H₁, M v - wStar + γ • muStar + c = M v + c - (wStar - γ • muStar) :=
      fun v ↦ by abel
    rwa [hvec xStar, hvec u] at h2
  · have hle := hscaled.2 xStar z
    rw [scaledAugLagrangian_def, scaledAugLagrangian_def, hsplit, hsplit] at hle
    have h1 := ereal_cancel_right (c := ((-(1 / (2 * γ) * ‖γ • muStar‖ ^ 2) : ℝ) : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) (by simpa only [← add_assoc] using hle)
    have h2 :
        (β : EReal) * φ wStar +
          (((1 / (2 * γ)) * ‖M xStar - wStar + γ • muStar + c‖ ^ 2 : ℝ) : EReal) ≤
          (β : EReal) * φ z +
            (((1 / (2 * γ)) * ‖M xStar - z + γ • muStar + c‖ ^ 2 : ℝ) : EReal) :=
      ereal_cancel_right hpf.1 hpf.2.1
        ((by ac_rfl : _ = _).trans_le (h1.trans_eq (by ac_rfl)))
    have hvec : ∀ v : H₂, M xStar - v + γ • muStar + c = (wStar + γ • muStar) - v := fun v ↦ by
      calc M xStar - v + γ • muStar + c = (M xStar + c) + γ • muStar - v := by abel
        _ = (wStar + γ • muStar) - v := by rw [hfeas]
    rwa [hvec wStar, hvec z] at h2

private lemma admm_x_quadMin {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} {x : ℕ → H₁} {w lam : ℕ → H₂}
    (htraj : IsAdmmTraj ψ β φ M c γ x w lam) (k : ℕ) (u : H₁) :
    ψ (x (k + 1)) + (((1 / (2 * γ)) * ‖M (x (k + 1)) + c - (w k - lam k)‖ ^ 2 : ℝ) : EReal) ≤
      ψ u + (((1 / (2 * γ)) * ‖M u + c - (w k - lam k)‖ ^ 2 : ℝ) : EReal) := by
  have h := (htraj k).1 u
  have hvec : ∀ v : H₁, M v - w k + lam k + c = M v + c - (w k - lam k) := fun v ↦ by abel
  rwa [hvec (x (k + 1)), hvec u] at h

private lemma admm_w_quadMin {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} {x : ℕ → H₁} {w lam : ℕ → H₂}
    (htraj : IsAdmmTraj ψ β φ M c γ x w lam) (k : ℕ) (z : H₂) :
    (β : EReal) * φ (w (k + 1)) +
      (((1 / (2 * γ)) * ‖ContinuousLinearMap.id ℝ H₂ (w (k + 1)) + 0 -
        ((M (x (k + 1)) + c) + lam k)‖ ^ 2 : ℝ) : EReal) ≤
      (β : EReal) * φ z +
        (((1 / (2 * γ)) * ‖ContinuousLinearMap.id ℝ H₂ z + 0 -
          ((M (x (k + 1)) + c) + lam k)‖ ^ 2 : ℝ) : EReal) := by
  have h := (htraj k).2.1 z
  have hvec : ∀ v : H₂,
      ‖M (x (k + 1)) - v + lam k + c‖ =
        ‖ContinuousLinearMap.id ℝ H₂ v + 0 - ((M (x (k + 1)) + c) + lam k)‖ := fun v ↦ by
    rw [ContinuousLinearMap.id_apply, add_zero, norm_sub_rev]; congr 1; abel
  rwa [hvec (w (k + 1)), hvec z] at h

private lemma admm_traj_fne
    {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_dom : ∃ u₀, ψ u₀ ≠ ⊤)
    (hφ_conv : Convex ℝ {p : H₂ × ℝ | (β : EReal) * φ p.1 ≤ (p.2 : EReal)})
    (hφ_bot : ∀ z, (β : EReal) * φ z ≠ ⊥) (hφ_dom : ∃ w₀, (β : EReal) * φ w₀ ≠ ⊤)
    {x : ℕ → H₁} {w lam : ℕ → H₂}
    (htraj : IsAdmmTraj ψ β φ M c γ x w lam)
    {xStar : H₁} {wStar muStar : H₂}
    (hsad : ADMM.IsAdmmSaddlePoint ψ (fun z ↦ (β : EReal) * φ z) M
      (-ContinuousLinearMap.id ℝ H₂) (-c) xStar wStar muStar) :
    (∀ k : ℕ, lam (k + 1) = lam k + (M (x (k + 1)) + c) - w (k + 1)) ∧
    (∀ j k : ℕ, ‖(M (x (k + 1)) + c) - (M (x (j + 1)) + c)‖ ^ 2 ≤
      ⟪(w k - lam k) - (w j - lam j), (M (x (k + 1)) + c) - (M (x (j + 1)) + c)⟫_ℝ) ∧
    (∀ j k : ℕ, ‖w (k + 1) - w (j + 1)‖ ^ 2 ≤
      ⟪((M (x (k + 1)) + c) + lam k) - ((M (x (j + 1)) + c) + lam j),
        w (k + 1) - w (j + 1)⟫_ℝ) ∧
    (∀ k : ℕ, ‖(M (x (k + 1)) + c) - wStar‖ ^ 2 ≤
      ⟪(w k - lam k) - (wStar - γ • muStar), (M (x (k + 1)) + c) - wStar⟫_ℝ) ∧
    (∀ k : ℕ, ‖w (k + 1) - wStar‖ ^ 2 ≤
      ⟪((M (x (k + 1)) + c) + lam k) - (wStar + γ • muStar), w (k + 1) - wStar⟫_ℝ) := by
  obtain ⟨u₀, hu₀⟩ := hψ_dom
  obtain ⟨w₀, hw₀⟩ := hφ_dom
  have hpf := hsad.primal_feasible hψ_bot hφ_bot ⟨u₀, w₀, hu₀, hw₀⟩
  have hfeas : M xStar + c = wStar := by
    have h := hpf.2.2.2.2
    rw [neg_apply, ContinuousLinearMap.id_apply] at h
    calc M xStar + c = (M xStar + -wStar) + wStar + c := by abel
      _ = -c + wStar + c := by rw [h]
      _ = wStar := by abel
  obtain ⟨hsad_x, hsad_w⟩ :=
    admm_saddle_quadMin hγ hψ_bot ⟨u₀, hu₀⟩ hφ_bot ⟨w₀, hw₀⟩ hsad
  have hsad_w' : ∀ z,
      (β : EReal) * φ wStar +
        (((1 / (2 * γ)) * ‖ContinuousLinearMap.id ℝ H₂ wStar + 0 -
          (wStar + γ • muStar)‖ ^ 2 : ℝ) : EReal) ≤
        (β : EReal) * φ z +
          (((1 / (2 * γ)) * ‖ContinuousLinearMap.id ℝ H₂ z + 0 -
            (wStar + γ • muStar)‖ ^ 2 : ℝ) : EReal) := fun z ↦ by
    have h := hsad_w z
    have hvec : ∀ v : H₂,
        ‖(wStar + γ • muStar) - v‖ =
          ‖ContinuousLinearMap.id ℝ H₂ v + 0 - (wStar + γ • muStar)‖ := fun v ↦ by
      rw [ContinuousLinearMap.id_apply, add_zero, norm_sub_rev]
    rwa [hvec wStar, hvec z] at h
  refine ⟨fun k ↦ by rw [(htraj k).2.2]; abel, fun j k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_⟩
  · exact firmlyNonexpansive_quadMin_image hγ hψ_conv hψ_bot ⟨u₀, hu₀⟩
      (admm_x_quadMin htraj k) (admm_x_quadMin htraj j)
  · simpa only [ContinuousLinearMap.id_apply, add_zero] using
      firmlyNonexpansive_quadMin_image hγ hφ_conv hφ_bot ⟨w₀, hw₀⟩
        (admm_w_quadMin htraj k) (admm_w_quadMin htraj j)
  · simpa only [hfeas] using
      firmlyNonexpansive_quadMin_image hγ hψ_conv hψ_bot ⟨u₀, hu₀⟩
        (admm_x_quadMin htraj k) hsad_x
  · simpa only [ContinuousLinearMap.id_apply, add_zero] using
      firmlyNonexpansive_quadMin_image hγ hφ_conv hφ_bot ⟨w₀, hw₀⟩
        (admm_w_quadMin htraj k) hsad_w'

/-- **Primal and dual residual convergence**:
for general proper convex-epigraph `ψ : H₁ → EReal` and `β * φ : H₂ → EReal`, along any exact
ADMM trajectory with `0 < γ` possessing a saddle point, the primal feasibility residual
`M (x (k + 1)) - w (k + 1) + c`, dual increment `lam (k + 1) - lam k`, and auxiliary increment
`w (k + 1) - w k` all converge to `0` (without requiring `ProperSpace`). -/
theorem admm_residuals_tendsto_zero
    {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_dom : ∃ u₀, ψ u₀ ≠ ⊤)
    (hφ_conv : Convex ℝ {p : H₂ × ℝ | (β : EReal) * φ p.1 ≤ (p.2 : EReal)})
    (hφ_bot : ∀ z, (β : EReal) * φ z ≠ ⊥) (hφ_dom : ∃ w₀, (β : EReal) * φ w₀ ≠ ⊤)
    {x : ℕ → H₁} {w lam : ℕ → H₂}
    (htraj : IsAdmmTraj ψ β φ M c γ x w lam)
    {xStar : H₁} {wStar muStar : H₂}
    (hsad : ADMM.IsAdmmSaddlePoint ψ (fun z ↦ (β : EReal) * φ z) M
      (-ContinuousLinearMap.id ℝ H₂) (-c) xStar wStar muStar) :
    Tendsto (fun k : ℕ ↦ ‖M (x (k + 1)) - w (k + 1) + c‖) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦ ‖lam (k + 1) - lam k‖) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ ↦ ‖w (k + 1) - w k‖) atTop (𝓝 0) := by
  obtain ⟨hlam, _, hw_fne, hu_star, hw_star⟩ :=
    admm_traj_fne hγ hψ_conv hψ_bot hψ_dom hφ_conv hφ_bot hφ_dom htraj hsad
  obtain ⟨huw, hlam0, hw0⟩ :=
    douglasRachford_residuals_tendsto_zero (u := fun k ↦ M (x k) + c)
      hlam hw_fne hu_star hw_star
  exact ⟨huw.congr fun k ↦ by congr 1; abel, hlam0, hw0⟩

/-- **Proposition 1, Part 0**:
on a proper Hilbert space `H₂`, for general proper convex-epigraph `ψ` and `β * φ`, any `0 < γ`,
and any starting point, whenever a saddle point exists, the sequences `w`, `lam`, and
`k ↦ M (x (k + 1)) + c` converge. -/
theorem admm_dual_aux_converges [ProperSpace H₂]
    {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_dom : ∃ u₀, ψ u₀ ≠ ⊤)
    (hφ_conv : Convex ℝ {p : H₂ × ℝ | (β : EReal) * φ p.1 ≤ (p.2 : EReal)})
    (hφ_bot : ∀ z, (β : EReal) * φ z ≠ ⊥) (hφ_dom : ∃ w₀, (β : EReal) * φ w₀ ≠ ⊤)
    {x : ℕ → H₁} {w lam : ℕ → H₂}
    (htraj : IsAdmmTraj ψ β φ M c γ x w lam)
    {xStar : H₁} {wStar muStar : H₂}
    (hsad : ADMM.IsAdmmSaddlePoint ψ (fun z ↦ (β : EReal) * φ z) M
      (-ContinuousLinearMap.id ℝ H₂) (-c) xStar wStar muStar) :
    ∃ (wHat lamHat : H₂),
      Tendsto w atTop (𝓝 wHat) ∧
      Tendsto lam atTop (𝓝 lamHat) ∧
      Tendsto (fun k : ℕ ↦ M (x (k + 1)) + c) atTop (𝓝 wHat) := by
  obtain ⟨hlam, hu_fne, hw_fne, hu_star, hw_star⟩ :=
    admm_traj_fne hγ hψ_conv hψ_bot hψ_dom hφ_conv hφ_bot hφ_dom htraj hsad
  obtain ⟨wHat, lamHat, hw_lim, hlam_lim, hu_lim, _, _⟩ :=
    douglasRachford_pair_converges (u := fun k ↦ M (x k) + c)
      hlam hu_fne hw_fne hu_star hw_star
  exact ⟨wHat, lamHat, hw_lim, hlam_lim, hu_lim⟩

end QuadMinSubgrad

/-! ### Primal Convergence under Conditions 1 and 2 of Proposition 1 -/

section PrimalConvergence

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private lemma lsc_le_of_tendsto_upper {α : Type*} [TopologicalSpace α]
    {g : α → EReal} (hg_lsc : LowerSemicontinuous g) (hg_bot : ∀ a, g a ≠ ⊥)
    {y : ℕ → α} {yHat : α} (hy : Tendsto y atTop (𝓝 yHat))
    (hy_top : ∀ k, g (y k) ≠ ⊤)
    {b : ℕ → ℝ} {B : ℝ} (hb : Tendsto b atTop (𝓝 B))
    (hle : ∀ k, (g (y k)).toReal ≤ b k) :
    g yHat ≤ (B : EReal) := by
  by_contra hnot
  have hlt : (B : EReal) < g yHat := lt_of_not_ge hnot
  have hex : ∃ t : ℝ, B < t ∧ (t : EReal) < g yHat := by
    induction hval : g yHat using EReal.rec with
    | bot => exact absurd hval (hg_bot yHat)
    | top => exact ⟨B + 1, lt_add_one B, EReal.coe_lt_top _⟩
    | coe r =>
      rw [hval, EReal.coe_lt_coe_iff] at hlt
      exact ⟨(B + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨t, hBt, htg⟩ := hex
  obtain ⟨k, hk1, hk2⟩ :=
    ((hy.eventually (hg_lsc yHat (t : EReal) htg)).and (hb.eventually (Iio_mem_nhds hBt))).exists
  rw [← EReal.coe_toReal (hy_top k) (hg_bot (y k)), gt_iff_lt, EReal.coe_lt_coe_iff] at hk1
  linarith [hle k]

omit [InnerProductSpace ℝ H₁] in
private lemma tendsto_of_bdd_of_subseq_eq [ProperSpace H₁]
    {y : ℕ → H₁} {y₀ : H₁} {R : ℝ} (hbdd : ∀ k, dist (y k) y₀ ≤ R)
    (huniq : ∀ (φ : ℕ → ℕ) (yBar : H₁),
      StrictMono φ → Tendsto (y ∘ φ) atTop (𝓝 yBar) → yBar = y₀) :
    Tendsto y atTop (𝓝 y₀) := by
  rw [Metric.tendsto_atTop]
  by_contra hnot; push Not at hnot
  obtain ⟨ε, hε, hinf⟩ := hnot
  choose next hnext using hinf
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next (prev + 1)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (hnext (φ n + 1)).1
  have hφ_far : ∀ n : ℕ, ε ≤ dist (y (φ n)) y₀ := fun n ↦ by
    cases n with
    | zero => exact (hnext 0).2
    | succ m => exact (hnext (φ m + 1)).2
  obtain ⟨yBar, _, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_closedBall y₀ R).tendsto_subseq (x := y ∘ φ) fun n ↦ hbdd (φ n)
  have heq : yBar = y₀ := huniq (φ ∘ ψ) yBar (hφ_mono.comp hψ_mono) hψ_lim
  rw [heq] at hψ_lim
  have hdist : Tendsto (fun j ↦ dist (y (φ (ψ j))) y₀) atTop (𝓝 0) := by
    simpa [dist_self] using hψ_lim.dist (tendsto_const_nhds (x := y₀))
  linarith [ge_of_tendsto hdist (Filter.Eventually.of_forall fun j ↦ hφ_far (ψ j))]

private lemma bdd_of_tendsto {α : Type*} [NormedAddCommGroup α]
    {a : ℕ → α} {aHat : α} (h : Tendsto a atTop (𝓝 aHat)) :
    ∃ B : ℝ, ∀ k : ℕ, ‖a k‖ ≤ B := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 zero_lt_one
  refine ⟨‖aHat‖ + 1 + ∑ i ∈ Finset.range N, ‖a i‖, fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · have hd := hN k hk
    rw [dist_eq_norm] at hd
    have hsum : 0 ≤ ∑ i ∈ Finset.range N, ‖a i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith [norm_sub_norm_le (a k) aHat]
  · push Not at hk
    have hle := Finset.single_le_sum (f := fun i ↦ ‖a i‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr hk)
    linarith [norm_nonneg aHat]

private lemma exists_recession_dir_of_unbounded [ProperSpace H₁]
    {ψ : H₁ → EReal} {M : H₁ →L[ℝ] H₂}
    (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_lsc : LowerSemicontinuous ψ)
    {x₀ : H₁} (hx₀_top : ψ x₀ ≠ ⊤)
    {y : ℕ → H₁} (hy_top : ∀ k, ψ (y k) ≠ ⊤)
    {B_M C_ψ : ℝ} (hM_bdd : ∀ k, ‖M (y k)‖ ≤ B_M) (hψ_bdd : ∀ k, (ψ (y k)).toReal ≤ C_ψ)
    (hunbdd : ∀ R : ℝ, ∃ k : ℕ, R < ‖y k - x₀‖) :
    ∃ d : H₁, ‖d‖ = 1 ∧ M d = 0 ∧ ψ (x₀ + d) ≤ ψ x₀ := by
  choose idx hidx using fun n : ℕ ↦ hunbdd ((n : ℝ) + 1)
  set t : ℕ → ℝ := fun n ↦ ‖y (idx n) - x₀‖
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ lt_trans (by positivity) (hidx n)
  have ht_ge1 : ∀ n : ℕ, 1 ≤ t n := fun n ↦
    le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hidx n).le
  set d : ℕ → H₁ := fun n ↦ (t n)⁻¹ • (y (idx n) - x₀)
  have hd_norm : ∀ n : ℕ, ‖d n‖ = 1 := fun n ↦ by
    dsimp only [d]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le),
      inv_mul_cancel₀ (ht_pos n).ne']
  obtain ⟨dHat, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : H₁) 1).tendsto_subseq (x := d) fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, hd_norm n]
  have hdHat_norm : ‖dHat‖ = 1 :=
    tendsto_nhds_unique hφ_lim.norm (by simp [hd_norm])
  have hinv_zero : Tendsto (fun j : ℕ ↦ (t (φ j))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ inv_nonneg.mpr (ht_pos (φ j)).le) (fun j ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [one_div]
    have hle : (j : ℝ) + 1 ≤ t (φ j) := by
      have h1 : (j : ℝ) ≤ (φ j : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le j)
      linarith [hidx (φ j)]
    exact inv_anti₀ (by positivity) hle
  have hMdHat : M dHat = 0 := by
    have hM_lim0 : Tendsto (fun j ↦ M (d (φ j))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (by simpa using hinv_zero.mul (tendsto_const_nhds (x := B_M + ‖M x₀‖)))
      dsimp only [d]
      rw [map_smul, map_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos _).le)]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le (M (y (idx (φ j)))) (M x₀)).trans (add_le_add_left (hM_bdd _) _))
        (inv_nonneg.mpr (ht_pos _).le)
    exact tendsto_nhds_unique ((M.continuous.tendsto dHat).comp hφ_lim) hM_lim0
  have hψ_le : ∀ j : ℕ,
      ψ (x₀ + d (φ j)) ≤
        (((1 - (t (φ j))⁻¹) * (ψ x₀).toReal + (t (φ j))⁻¹ * C_ψ : ℝ) : EReal) := by
    intro j
    set α : ℝ := (t (φ j))⁻¹
    have hα_pos : 0 < α := inv_pos.mpr (ht_pos (φ j))
    have hmem₀ : (x₀, (ψ x₀).toReal) ∈ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
      simp [EReal.coe_toReal hx₀_top (hψ_bot x₀)]
    have hmem₁ : (y (idx (φ j)), (ψ (y (idx (φ j)))).toReal) ∈
        {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
      simp [EReal.coe_toReal (hy_top (idx (φ j))) (hψ_bot _)]
    have hcomb : (1 - α) • x₀ + α • y (idx (φ j)) = x₀ + d (φ j) := by
      rw [sub_smul, one_smul]; dsimp only [d, α]; rw [smul_sub]; abel
    have hconv_j : ψ (x₀ + d (φ j)) ≤
        (((1 - α) * (ψ x₀).toReal + α * (ψ (y (idx (φ j)))).toReal : ℝ) : EReal) := by
      rw [← hcomb]
      exact hψ_conv hmem₀ hmem₁ (sub_nonneg.mpr (inv_le_one_of_one_le₀ (ht_ge1 (φ j))))
        hα_pos.le (sub_add_cancel 1 α)
    exact hconv_j.trans (EReal.coe_le_coe_iff.mpr (by nlinarith [hψ_bdd (idx (φ j))]))
  have htop_j : ∀ j : ℕ, ψ (x₀ + d (φ j)) ≠ ⊤ := fun j htop ↦ by
    have h := hψ_le j; rw [htop] at h; exact (EReal.coe_lt_top _).not_ge h
  have hreal_j : ∀ j : ℕ,
      (ψ (x₀ + d (φ j))).toReal ≤ (1 - (t (φ j))⁻¹) * (ψ x₀).toReal + (t (φ j))⁻¹ * C_ψ := by
    intro j; have h := hψ_le j
    rwa [← EReal.coe_toReal (htop_j j) (hψ_bot _), EReal.coe_le_coe_iff] at h
  have hb_lim : Tendsto (fun j ↦ (1 - (t (φ j))⁻¹) * (ψ x₀).toReal + (t (φ j))⁻¹ * C_ψ)
      atTop (𝓝 (ψ x₀).toReal) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_zero).mul
      tendsto_const_nhds).add (hinv_zero.mul (tendsto_const_nhds (x := C_ψ)))
  have hlim_le := lsc_le_of_tendsto_upper hψ_lsc hψ_bot
    ((tendsto_const_nhds (x := x₀)).add hφ_lim) htop_j hb_lim hreal_j
  rw [EReal.coe_toReal hx₀_top (hψ_bot x₀)] at hlim_le
  exact ⟨dHat, hdHat_norm, hMdHat, hlim_le⟩

private lemma cluster_x_subgrad_lim
    {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_dom : ∃ u₀, ψ u₀ ≠ ⊤)
    (hψ_lsc : LowerSemicontinuous ψ)
    {x : ℕ → H₁} {w lam : ℕ → H₂} (htraj : IsAdmmTraj ψ β φ M c γ x w lam)
    {wHat lamHat : H₂} (hw_lim : Tendsto w atTop (𝓝 wHat))
    (hlam_lim : Tendsto lam atTop (𝓝 lamHat))
    (hMx_lim : Tendsto (fun k : ℕ ↦ M (x (k + 1)) + c) atTop (𝓝 wHat))
    {idx : ℕ → ℕ} (hidx : StrictMono idx) {xBar : H₁}
    (hx_sub : Tendsto (fun j ↦ x (idx j + 1)) atTop (𝓝 xBar))
    {u : H₁} (hu_ntop : ψ u ≠ ⊤) :
    ψ xBar ≤ (((ψ u).toReal + γ⁻¹ * ⟪lamHat, M u - M xBar⟫_ℝ : ℝ) : EReal) := by
  have hsub : ∀ j, ψ (x (idx j + 1)) ≠ ⊤ ∧ (ψ (x (idx j + 1))).toReal ≤
      (ψ u).toReal + γ⁻¹ * ⟪M (x (idx j + 1)) + c - (w (idx j) - lam (idx j)),
        M u - M (x (idx j + 1))⟫_ℝ := fun j ↦ by
    obtain ⟨htop, hsg⟩ := subgrad_quadMin hγ hψ_conv hψ_bot hψ_dom (admm_x_quadMin htraj (idx j))
    exact ⟨htop, by linarith [hsg hu_ntop]⟩
  have hleft : Tendsto (fun j ↦ M (x (idx j + 1)) + c - (w (idx j) - lam (idx j)))
      atTop (𝓝 lamHat) := by
    have h := (hMx_lim.comp hidx.tendsto_atTop).sub
      ((hw_lim.comp hidx.tendsto_atTop).sub (hlam_lim.comp hidx.tendsto_atTop))
    rwa [show wHat - (wHat - lamHat) = lamHat by abel] at h
  have hright : Tendsto (fun j ↦ M u - M (x (idx j + 1))) atTop (𝓝 (M u - M xBar)) :=
    tendsto_const_nhds.sub ((M.continuous.tendsto xBar).comp hx_sub)
  exact lsc_le_of_tendsto_upper hψ_lsc hψ_bot hx_sub (fun j ↦ (hsub j).1)
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (hleft.inner hright))) (fun j ↦ (hsub j).2)

private lemma cluster_w_subgrad_lim
    {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hφ_conv : Convex ℝ {p : H₂ × ℝ | (β : EReal) * φ p.1 ≤ (p.2 : EReal)})
    (hφ_bot : ∀ z, (β : EReal) * φ z ≠ ⊥) (hφ_dom : ∃ w₀, (β : EReal) * φ w₀ ≠ ⊤)
    (hφ_lsc : LowerSemicontinuous (fun z ↦ (β : EReal) * φ z))
    {x : ℕ → H₁} {w lam : ℕ → H₂} (htraj : IsAdmmTraj ψ β φ M c γ x w lam)
    {wHat lamHat : H₂} (hw_lim : Tendsto w atTop (𝓝 wHat))
    (hlam_lim : Tendsto lam atTop (𝓝 lamHat))
    (hMx_lim : Tendsto (fun k : ℕ ↦ M (x (k + 1)) + c) atTop (𝓝 wHat))
    {idx : ℕ → ℕ} (hidx : StrictMono idx)
    {z : H₂} (hz_ntop : (β : EReal) * φ z ≠ ⊤) :
    (β : EReal) * φ wHat ≤
      ((((β : EReal) * φ z).toReal + γ⁻¹ * ⟪-lamHat, z - wHat⟫_ℝ : ℝ) : EReal) := by
  have hsub : ∀ j, (β : EReal) * φ (w (idx j + 1)) ≠ ⊤ ∧
      ((β : EReal) * φ (w (idx j + 1))).toReal ≤ ((β : EReal) * φ z).toReal +
        γ⁻¹ * ⟪w (idx j + 1) - ((M (x (idx j + 1)) + c) + lam (idx j)),
          z - w (idx j + 1)⟫_ℝ := fun j ↦ by
    obtain ⟨htop, hsg⟩ := subgrad_quadMin hγ hφ_conv hφ_bot hφ_dom (admm_w_quadMin htraj (idx j))
    have hsg' := hsg hz_ntop
    simp only [ContinuousLinearMap.id_apply, add_zero] at hsg'
    exact ⟨htop, by linarith⟩
  have hw_succ : Tendsto (fun j ↦ w (idx j + 1)) atTop (𝓝 wHat) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hw_lim).comp hidx.tendsto_atTop
  have hleft : Tendsto (fun j ↦ w (idx j + 1) - ((M (x (idx j + 1)) + c) + lam (idx j)))
      atTop (𝓝 (-lamHat)) := by
    have h := hw_succ.sub
      ((hMx_lim.comp hidx.tendsto_atTop).add (hlam_lim.comp hidx.tendsto_atTop))
    rwa [show wHat - (wHat + lamHat) = -lamHat by abel] at h
  exact lsc_le_of_tendsto_upper hφ_lsc hφ_bot hw_succ (fun j ↦ (hsub j).1)
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (hleft.inner (tendsto_const_nhds.sub hw_succ))))
    (fun j ↦ (hsub j).2)

private lemma isConstrainedSplitMin_of_cluster
    {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_dom : ∃ u₀, ψ u₀ ≠ ⊤) (hψ_lsc : LowerSemicontinuous ψ)
    (hφ_conv : Convex ℝ {p : H₂ × ℝ | (β : EReal) * φ p.1 ≤ (p.2 : EReal)})
    (hφ_bot : ∀ z, (β : EReal) * φ z ≠ ⊥) (hφ_dom : ∃ w₀, (β : EReal) * φ w₀ ≠ ⊤)
    (hφ_lsc : LowerSemicontinuous (fun z ↦ (β : EReal) * φ z))
    {x : ℕ → H₁} {w lam : ℕ → H₂} (htraj : IsAdmmTraj ψ β φ M c γ x w lam)
    {wHat lamHat : H₂} (hw_lim : Tendsto w atTop (𝓝 wHat))
    (hlam_lim : Tendsto lam atTop (𝓝 lamHat))
    (hMx_lim : Tendsto (fun k : ℕ ↦ M (x (k + 1)) + c) atTop (𝓝 wHat))
    {idx : ℕ → ℕ} (hidx : StrictMono idx) {xBar : H₁}
    (hx_sub : Tendsto (fun j ↦ x (idx j + 1)) atTop (𝓝 xBar)) :
    IsConstrainedSplitMin ψ β φ M c xBar wHat := by
  have hMx_bar : M xBar + c = wHat :=
    tendsto_nhds_unique (((M.continuous.tendsto xBar).comp hx_sub).add tendsto_const_nhds)
      (hMx_lim.comp hidx.tendsto_atTop)
  refine ⟨by rw [show M xBar - wHat + c = (M xBar + c) - wHat by abel, hMx_bar, sub_self],
    fun u z hfeas_uz ↦ ?_⟩
  rcases eq_or_ne (ψ u) ⊤ with hu_top | hu_ntop
  · rw [hu_top, EReal.top_add_of_ne_bot (hφ_bot z)]; exact le_top
  rcases eq_or_ne ((β : EReal) * φ z) ⊤ with hz_top | hz_ntop
  · rw [hz_top, EReal.add_top_of_ne_bot (hψ_bot u)]; exact le_top
  have hx_le := cluster_x_subgrad_lim hγ hψ_conv hψ_bot hψ_dom hψ_lsc htraj hw_lim hlam_lim
    hMx_lim hidx hx_sub hu_ntop
  have hw_le := cluster_w_subgrad_lim hγ hφ_conv hφ_bot hφ_dom hφ_lsc htraj hw_lim hlam_lim
    hMx_lim hidx hz_ntop
  have hadd := add_le_add hx_le hw_le
  rw [← EReal.coe_add] at hadd
  have hMz : M u - M xBar = z - wHat := by
    have hz_eq : M u + c = z := by
      calc M u + c = (M u - z + c) + z := by abel
        _ = 0 + z := by rw [hfeas_uz]
        _ = z := zero_add z
    rw [← hz_eq, ← hMx_bar]; abel
  have hcancel : ((ψ u).toReal + γ⁻¹ * ⟪lamHat, M u - M xBar⟫_ℝ) +
      (((β : EReal) * φ z).toReal + γ⁻¹ * ⟪-lamHat, z - wHat⟫_ℝ) =
      (ψ u).toReal + ((β : EReal) * φ z).toReal := by
    rw [hMz, inner_neg_left]; ring
  rw [hcancel, EReal.coe_add, EReal.coe_toReal hu_ntop (hψ_bot u),
    EReal.coe_toReal hz_ntop (hφ_bot z)] at hadd
  exact hadd

private lemma admm_x_bdd_of_no_recession [ProperSpace H₁]
    {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_lsc : LowerSemicontinuous ψ)
    {x : ℕ → H₁} {w lam : ℕ → H₂} (htraj : IsAdmmTraj ψ β φ M c γ x w lam)
    {wHat lamHat : H₂} (hw_lim : Tendsto w atTop (𝓝 wHat))
    (hlam_lim : Tendsto lam atTop (𝓝 lamHat))
    (hMx_lim : Tendsto (fun k : ℕ ↦ M (x (k + 1)) + c) atTop (𝓝 wHat))
    {x₀ : H₁} (hx₀_top : ψ x₀ ≠ ⊤)
    (hno_rec : ∀ d : H₁, ‖d‖ = 1 → M d = 0 → ψ (x₀ + d) ≤ ψ x₀ → False) :
    (∀ k : ℕ, ψ (x (k + 1)) ≠ ⊤) ∧ ∃ R : ℝ, ∀ k : ℕ, dist (x (k + 1)) x₀ ≤ R := by
  have hx_top : ∀ k : ℕ, ψ (x (k + 1)) ≠ ⊤ := fun k htop ↦ by
    have h := (htraj k).1 x₀
    rw [htop, EReal.top_add_coe, ← EReal.coe_toReal hx₀_top (hψ_bot x₀), ← EReal.coe_add] at h
    exact (EReal.coe_lt_top _).not_ge h
  obtain ⟨B, hB⟩ := bdd_of_tendsto
    (((tendsto_const_nhds (x := M x₀)).sub hw_lim).add hlam_lim |>.add (tendsto_const_nhds (x :=
      c)))
  have hψ_bdd : ∀ k : ℕ, (ψ (x (k + 1))).toReal ≤ (ψ x₀).toReal + (1 / (2 * γ)) * B ^ 2 := by
    intro k
    have h := (htraj k).1 x₀
    rw [← EReal.coe_toReal (hx_top k) (hψ_bot _), ← EReal.coe_toReal hx₀_top (hψ_bot x₀),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    have hpen_nn : 0 ≤ (1 / (2 * γ)) * ‖M (x (k + 1)) - w k + lam k + c‖ ^ 2 := by positivity
    have hsq : ‖M x₀ - w k + lam k + c‖ ^ 2 ≤ B ^ 2 := by
      nlinarith [hB k, norm_nonneg (M x₀ - w k + lam k + c)]
    have hcoef : 0 ≤ 1 / (2 * γ) := by positivity
    nlinarith
  obtain ⟨B_M, hM_bdd⟩ := bdd_of_tendsto (hMx_lim.sub (tendsto_const_nhds (x := c)))
  refine ⟨hx_top, ?_⟩
  by_contra hunbdd; push Not at hunbdd
  obtain ⟨d, hd_norm, hMd, hψ_d⟩ := exists_recession_dir_of_unbounded hψ_conv hψ_bot hψ_lsc
    hx₀_top hx_top (fun k ↦ by simpa [add_sub_cancel_right] using hM_bdd k) hψ_bdd
    (fun R ↦ by obtain ⟨k, hk⟩ := hunbdd R; exact ⟨k, by rwa [dist_eq_norm] at hk⟩)
  exact hno_rec d hd_norm hMd hψ_d

/-- **Proposition 1, Condition 1**:
on proper Hilbert spaces `H₁, H₂`, for proper convex-epigraph lower semicontinuous `ψ` and
`β * φ`, if a saddle point `(xStar, wStar, muStar)` exists and the constrained splitting problem
has `xStar` as its unique primal minimizer, then `w k → wStar`, `lam k → lamHat`, and
`x k → xStar`. -/
theorem admm_primal_converges_of_unique_primal_min [ProperSpace H₁] [ProperSpace H₂]
    {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_dom : ∃ u₀, ψ u₀ ≠ ⊤)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hφ_conv : Convex ℝ {p : H₂ × ℝ | (β : EReal) * φ p.1 ≤ (p.2 : EReal)})
    (hφ_bot : ∀ z, (β : EReal) * φ z ≠ ⊥) (hφ_dom : ∃ w₀, (β : EReal) * φ w₀ ≠ ⊤)
    (hφ_lsc : LowerSemicontinuous (fun z ↦ (β : EReal) * φ z))
    {x : ℕ → H₁} {w lam : ℕ → H₂}
    (htraj : IsAdmmTraj ψ β φ M c γ x w lam)
    {xStar : H₁} {wStar muStar : H₂}
    (hsad : ADMM.IsAdmmSaddlePoint ψ (fun z ↦ (β : EReal) * φ z) M
      (-ContinuousLinearMap.id ℝ H₂) (-c) xStar wStar muStar)
    (huniq : ∀ (x' : H₁) (w' : H₂), IsConstrainedSplitMin ψ β φ M c x' w' → x' = xStar) :
    ∃ lamHat : H₂,
      Tendsto w atTop (𝓝 wStar) ∧
      Tendsto lam atTop (𝓝 lamHat) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      IsConstrainedSplitMin ψ β φ M c xStar wStar := by
  obtain ⟨u₀, hu₀⟩ := hψ_dom
  obtain ⟨w₀, hw₀⟩ := hφ_dom
  have hpf := hsad.primal_feasible hψ_bot hφ_bot ⟨u₀, w₀, hu₀, hw₀⟩
  have hmin_star : IsConstrainedSplitMin ψ β φ M c xStar wStar := by
    have hfeas : M xStar - wStar + c = 0 := by
      have h := hpf.2.2.2.2
      rw [neg_apply, ContinuousLinearMap.id_apply] at h
      calc M xStar - wStar + c = (M xStar + -wStar) + c := by abel
        _ = -c + c := by rw [h]
        _ = 0 := neg_add_cancel c
    refine ⟨hfeas, fun u z huz ↦ hsad.primal_optimal hψ_bot hφ_bot ⟨u₀, w₀, hu₀, hw₀⟩ ?_⟩
    rw [neg_apply, ContinuousLinearMap.id_apply]
    calc M u + -z = (M u - z + c) - c := by abel
      _ = 0 - c := by rw [huz]
      _ = -c := zero_sub c
  obtain ⟨wHat, lamHat, hw_lim, hlam_lim, hMx_lim⟩ :=
    admm_dual_aux_converges hγ hψ_conv hψ_bot ⟨u₀, hu₀⟩ hφ_conv hφ_bot ⟨w₀, hw₀⟩ htraj hsad
  obtain ⟨_, R, hR⟩ := admm_x_bdd_of_no_recession hγ hψ_conv hψ_bot hψ_lsc htraj hw_lim hlam_lim
    hMx_lim hpf.2.1 fun d hd_norm hMd hψ_d ↦ by
      have hmin_d : IsConstrainedSplitMin ψ β φ M c (xStar + d) wStar :=
        ⟨by rw [map_add, hMd, add_zero]; exact hmin_star.1,
          fun u z huz ↦ (add_le_add_left hψ_d _).trans (hmin_star.2 u z huz)⟩
      have hd_zero : d = 0 := by simpa using huniq (xStar + d) wStar hmin_d
      rw [hd_zero, norm_zero] at hd_norm; norm_num at hd_norm
  have hx_succ_lim : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xStar) :=
    tendsto_of_bdd_of_subseq_eq hR fun idx xBar hidx hx_sub ↦
      huniq xBar wHat (isConstrainedSplitMin_of_cluster hγ hψ_conv hψ_bot ⟨u₀, hu₀⟩ hψ_lsc
        hφ_conv hφ_bot ⟨w₀, hw₀⟩ hφ_lsc htraj hw_lim hlam_lim hMx_lim hidx hx_sub)
  have hwHat_eq : wHat = wStar := by
    have h1 : Tendsto (fun k ↦ M (x (k + 1)) + c) atTop (𝓝 (M xStar + c)) :=
      ((M.continuous.tendsto xStar).comp hx_succ_lim).add tendsto_const_nhds
    have h2 : M xStar + c = wStar := by
      calc M xStar + c = (M xStar - wStar + c) + wStar := by abel
        _ = 0 + wStar := by rw [hmin_star.1]
        _ = wStar := zero_add wStar
    rw [h2] at h1
    exact tendsto_nhds_unique hMx_lim h1
  subst hwHat_eq
  exact ⟨lamHat, hw_lim, hlam_lim, (tendsto_add_atTop_iff_nat 1).mp hx_succ_lim, hmin_star⟩

/-- **Proposition 1, Condition 2**:
on a proper Hilbert space `H₁`, given proper convex-epigraph lower semicontinuous `ψ` and `β * φ`
and an ADMM trajectory whose auxiliary/dual/image sequences satisfy `w k → wHat`, `lam k → lamHat`,
and `M (x (k + 1)) + c → wHat`, if the limiting `x`-subproblem
`u ↦ ψ u + (1 / (2 * γ)) * ‖M u - wHat + lamHat + c‖ ^ 2` has a unique minimizer `xHat`, then
`x k → xHat` and `(xHat, wHat)` solves the constrained splitting problem. -/
theorem admm_primal_converges_of_unique_subproblem_min [ProperSpace H₁]
    {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_dom : ∃ u₀, ψ u₀ ≠ ⊤)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hφ_conv : Convex ℝ {p : H₂ × ℝ | (β : EReal) * φ p.1 ≤ (p.2 : EReal)})
    (hφ_bot : ∀ z, (β : EReal) * φ z ≠ ⊥) (hφ_dom : ∃ w₀, (β : EReal) * φ w₀ ≠ ⊤)
    (hφ_lsc : LowerSemicontinuous (fun z ↦ (β : EReal) * φ z))
    {x : ℕ → H₁} {w lam : ℕ → H₂}
    (htraj : IsAdmmTraj ψ β φ M c γ x w lam)
    {wHat lamHat : H₂}
    (hw_lim : Tendsto w atTop (𝓝 wHat))
    (hlam_lim : Tendsto lam atTop (𝓝 lamHat))
    (hMx_lim : Tendsto (fun k : ℕ ↦ M (x (k + 1)) + c) atTop (𝓝 wHat))
    (huniq : ∃! xHat : H₁, ∀ v : H₁,
      ψ xHat + (((1 / (2 * γ)) * ‖M xHat - wHat + lamHat + c‖ ^ 2 : ℝ) : EReal) ≤
        ψ v + (((1 / (2 * γ)) * ‖M v - wHat + lamHat + c‖ ^ 2 : ℝ) : EReal)) :
    ∃ xHat : H₁,
      Tendsto x atTop (𝓝 xHat) ∧
      IsConstrainedSplitMin ψ β φ M c xHat wHat := by
  obtain ⟨xHat, hxHat_min, hxHat_uniq⟩ := huniq
  have hxHat_top : ψ xHat ≠ ⊤ := by
    obtain ⟨u₀, hu₀⟩ := hψ_dom
    intro htop
    have h := hxHat_min u₀
    rw [htop, EReal.top_add_coe, ← EReal.coe_toReal hu₀ (hψ_bot u₀), ← EReal.coe_add] at h
    exact (EReal.coe_lt_top _).not_ge h
  obtain ⟨hx_top, R, hR⟩ := admm_x_bdd_of_no_recession hγ hψ_conv hψ_bot hψ_lsc htraj hw_lim
    hlam_lim hMx_lim hxHat_top fun d hd_norm hMd hψ_d ↦ by
      have hd_zero : d = 0 := by
        simpa using hxHat_uniq (xHat + d) fun v ↦ by
          rw [map_add, hMd, add_zero]
          exact (add_le_add_left hψ_d _).trans (hxHat_min v)
      rw [hd_zero, norm_zero] at hd_norm; norm_num at hd_norm
  have hx_succ_lim : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xHat) :=
    tendsto_of_bdd_of_subseq_eq hR fun idx xBar hidx hx_sub ↦ hxHat_uniq xBar fun v ↦ by
      rcases eq_or_ne (ψ v) ⊤ with hv_top | hv_ntop
      · rw [hv_top, EReal.top_add_coe]; exact le_top
      have hw_sub := hw_lim.comp hidx.tendsto_atTop
      have hlam_sub := hlam_lim.comp hidx.tendsto_atTop
      have hreal_j : ∀ j : ℕ, (ψ (x (idx j + 1))).toReal ≤
          (ψ v).toReal + (1 / (2 * γ)) * ‖M v - w (idx j) + lam (idx j) + c‖ ^ 2 -
            (1 / (2 * γ)) * ‖M (x (idx j + 1)) - w (idx j) + lam (idx j) + c‖ ^ 2 := fun j ↦ by
        have h := (htraj (idx j)).1 v
        rw [← EReal.coe_toReal (hx_top (idx j)) (hψ_bot _), ← EReal.coe_toReal hv_ntop (hψ_bot v),
          ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
        linarith
      have hb_lim : Tendsto (fun j ↦
          (ψ v).toReal + (1 / (2 * γ)) * ‖M v - w (idx j) + lam (idx j) + c‖ ^ 2 -
            (1 / (2 * γ)) * ‖M (x (idx j + 1)) - w (idx j) + lam (idx j) + c‖ ^ 2) atTop
          (𝓝 ((ψ v).toReal + (1 / (2 * γ)) * ‖M v - wHat + lamHat + c‖ ^ 2 -
            (1 / (2 * γ)) * ‖M xBar - wHat + lamHat + c‖ ^ 2)) := by
        have h1 : Tendsto (fun j ↦ M v - w (idx j) + lam (idx j) + c) atTop
            (𝓝 (M v - wHat + lamHat + c)) :=
          (((tendsto_const_nhds (x := M v)).sub hw_sub).add hlam_sub).add
            (tendsto_const_nhds (x := c))
        have h2 : Tendsto (fun j ↦ M (x (idx j + 1)) - w (idx j) + lam (idx j) + c) atTop
            (𝓝 (M xBar - wHat + lamHat + c)) :=
          ((((M.continuous.tendsto xBar).comp hx_sub).sub hw_sub).add hlam_sub).add
            (tendsto_const_nhds (x := c))
        exact ((tendsto_const_nhds (x := (ψ v).toReal)).add
          ((tendsto_const_nhds (x := 1 / (2 * γ))).mul (h1.norm.pow 2))).sub
          ((tendsto_const_nhds (x := 1 / (2 * γ))).mul (h2.norm.pow 2))
      have hadd := add_le_add_left
        (lsc_le_of_tendsto_upper hψ_lsc hψ_bot hx_sub (fun j ↦ hx_top (idx j)) hb_lim hreal_j)
        (((1 / (2 * γ)) * ‖M xBar - wHat + lamHat + c‖ ^ 2 : ℝ) : EReal)
      rw [← EReal.coe_add] at hadd
      have hsimp : ((ψ v).toReal + (1 / (2 * γ)) * ‖M v - wHat + lamHat + c‖ ^ 2 -
          (1 / (2 * γ)) * ‖M xBar - wHat + lamHat + c‖ ^ 2) +
          (1 / (2 * γ)) * ‖M xBar - wHat + lamHat + c‖ ^ 2 =
          (ψ v).toReal + (1 / (2 * γ)) * ‖M v - wHat + lamHat + c‖ ^ 2 := by ring
      rw [hsimp, EReal.coe_add, EReal.coe_toReal hv_ntop (hψ_bot v)] at hadd
      exact hadd
  exact ⟨xHat, (tendsto_add_atTop_iff_nat 1).mp hx_succ_lim,
    isConstrainedSplitMin_of_cluster hγ hψ_conv hψ_bot hψ_dom hψ_lsc hφ_conv hφ_bot hφ_dom hφ_lsc
      htraj hw_lim hlam_lim hMx_lim strictMono_id hx_succ_lim⟩

/-- **Unified Proposition 1 (`\label{prp:convergence}`, `PoissPnP.tex`, lines 192–206)**:
on proper Hilbert spaces `H₁, H₂`, for proper convex-epigraph lower semicontinuous `ψ` and
`β * φ`, any `0 < γ`, and any starting point, whenever a saddle point `(xStar, wStar, muStar)`
exists:
1. The sequences `w` and `lam` converge to limits `(wHat, lamHat)`;
2. If either Condition 1 (unique primal minimizer) or Condition 2 (unique minimizer of the
   limiting `x`-subproblem) holds, then `x` converges to a limit `xHat` such that `(xHat, wHat)`
   solves the constrained splitting problem (`eq:varProb`). -/
theorem admm_primal_dual_converges [ProperSpace H₁] [ProperSpace H₂]
    {ψ : H₁ → EReal} {β : ℝ} {φ : H₂ → EReal}
    {M : H₁ →L[ℝ] H₂} {c : H₂} {γ : ℝ} (hγ : 0 < γ)
    (hψ_conv : Convex ℝ {p : H₁ × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    (hψ_bot : ∀ u, ψ u ≠ ⊥) (hψ_dom : ∃ u₀, ψ u₀ ≠ ⊤)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hφ_conv : Convex ℝ {p : H₂ × ℝ | (β : EReal) * φ p.1 ≤ (p.2 : EReal)})
    (hφ_bot : ∀ z, (β : EReal) * φ z ≠ ⊥) (hφ_dom : ∃ w₀, (β : EReal) * φ w₀ ≠ ⊤)
    (hφ_lsc : LowerSemicontinuous (fun z ↦ (β : EReal) * φ z))
    {x : ℕ → H₁} {w lam : ℕ → H₂}
    (htraj : IsAdmmTraj ψ β φ M c γ x w lam)
    {xStar : H₁} {wStar muStar : H₂}
    (hsad : ADMM.IsAdmmSaddlePoint ψ (fun z ↦ (β : EReal) * φ z) M
      (-ContinuousLinearMap.id ℝ H₂) (-c) xStar wStar muStar) :
    ∃ (wHat lamHat : H₂),
      Tendsto w atTop (𝓝 wHat) ∧
      Tendsto lam atTop (𝓝 lamHat) ∧
      (((∀ (x' : H₁) (w' : H₂), IsConstrainedSplitMin ψ β φ M c x' w' → x' = xStar) ∨
        (∃! xHat : H₁, ∀ v : H₁,
          ψ xHat + (((1 / (2 * γ)) * ‖M xHat - wHat + lamHat + c‖ ^ 2 : ℝ) : EReal) ≤
            ψ v + (((1 / (2 * γ)) * ‖M v - wHat + lamHat + c‖ ^ 2 : ℝ) : EReal))) →
        ∃ xHat : H₁,
          Tendsto x atTop (𝓝 xHat) ∧
          IsConstrainedSplitMin ψ β φ M c xHat wHat) := by
  obtain ⟨wHat, lamHat, hw_lim, hlam_lim, hMx_lim⟩ :=
    admm_dual_aux_converges hγ hψ_conv hψ_bot hψ_dom hφ_conv hφ_bot hφ_dom htraj hsad
  refine ⟨wHat, lamHat, hw_lim, hlam_lim, fun hcond ↦ ?_⟩
  rcases hcond with hcond1 | hcond2
  · obtain ⟨_, hw_star, _, hx_star, hmin_star⟩ :=
      admm_primal_converges_of_unique_primal_min hγ hψ_conv hψ_bot hψ_dom hψ_lsc
        hφ_conv hφ_bot hφ_dom hφ_lsc htraj hsad hcond1
    have hw_eq : wHat = wStar := tendsto_nhds_unique hw_lim hw_star
    rw [hw_eq]
    exact ⟨xStar, hx_star, hmin_star⟩
  · exact admm_primal_converges_of_unique_subproblem_min hγ hψ_conv hψ_bot hψ_dom hψ_lsc
      hφ_conv hφ_bot hφ_dom hφ_lsc htraj hw_lim hlam_lim hMx_lim hcond2

end PrimalConvergence

end Papers.arxiv_2507_19378
