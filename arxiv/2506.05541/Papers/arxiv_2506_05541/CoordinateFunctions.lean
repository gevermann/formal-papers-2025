module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Danilo Antonio Caprio, "The coordinate functions of the Heighway dragon curve", arXiv:2506.05541
(2025-06-24), https://arxiv.org/abs/2506.05541. Original paper copyright (c) 2025 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2506_05541.DyadicPiecewise

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coordinate Functions, Uniform Convergence, and Planar Graphs of the Dragon Curve

This module formalizes the stage-$k$ piecewise-affine coordinate approximations $x_k, y_k$, their
uniform Cauchy convergence in $\mathcal{C}[0, 1]$ to the limit coordinate functions $x_\theta$ and
$y_\theta$, the dyadic fixed-point property, continuous dependence on the angle $\theta$
(including convergence along sequences of rational angles), and the planar graphs $X_\theta$ and
$Y_\theta$ in `EuclideanSpace ℝ (Fin 2)` from Sections 2, 3, and 4 of Danilo Antonio Caprio,
*The coordinate functions of the Heighway dragon curve* (`arXiv:2506.05541`).

## Main declarations

- **Finite-stage coordinate approximations (Proposition 1)**:
  `Papers.arxiv_2506_05541.dragonApproxXFun`, `Papers.arxiv_2506_05541.dragonApproxYFun`,
  `Papers.arxiv_2506_05541.dragonApproxX`, `Papers.arxiv_2506_05541.dragonApproxY`,
  `Papers.arxiv_2506_05541.dragonApproxXFun_eq_on_Icc`,
  `Papers.arxiv_2506_05541.dragonApproxYFun_eq_on_Icc`,
  `Papers.arxiv_2506_05541.dragonApproxXFun_eq_on_Icc_one_based`,
  `Papers.arxiv_2506_05541.dragonApproxYFun_eq_on_Icc_one_based`,
  `Papers.arxiv_2506_05541.dragonApproxXFun_dyadic_add`,
  `Papers.arxiv_2506_05541.dragonApproxYFun_dyadic_add`,
  `Papers.arxiv_2506_05541.dragonApproxX_pi`, `Papers.arxiv_2506_05541.dragonApproxY_pi`.
- **Uniform convergence & limit coordinate functions**:
  `Papers.arxiv_2506_05541.dist_dragonApproxX_succ_le`,
  `Papers.arxiv_2506_05541.dist_dragonApproxY_succ_le`,
  `Papers.arxiv_2506_05541.cauchySeq_dragonApproxX`,
  `Papers.arxiv_2506_05541.cauchySeq_dragonApproxY`, `Papers.arxiv_2506_05541.dragonX`,
  `Papers.arxiv_2506_05541.dragonY`, `Papers.arxiv_2506_05541.tendsto_dragonApproxX`,
  `Papers.arxiv_2506_05541.tendsto_dragonApproxY`,
  `Papers.arxiv_2506_05541.tendstoUniformly_dragonApproxX`,
  `Papers.arxiv_2506_05541.tendstoUniformly_dragonApproxY`,
  `Papers.arxiv_2506_05541.dist_dragonApproxX_dragonX_le`,
  `Papers.arxiv_2506_05541.dist_dragonApproxY_dragonY_le`.
- **Dyadic fixed-point property, symmetries, and angle continuity**:
  `Papers.arxiv_2506_05541.dragonX_dyadic`, `Papers.arxiv_2506_05541.dragonY_dyadic`,
  `Papers.arxiv_2506_05541.dragonX_zero`, `Papers.arxiv_2506_05541.dragonX_one`,
  `Papers.arxiv_2506_05541.dragonY_zero`, `Papers.arxiv_2506_05541.dragonY_one`,
  `Papers.arxiv_2506_05541.dragonX_two_pi_sub`, `Papers.arxiv_2506_05541.dragonY_two_pi_sub`,
  `Papers.arxiv_2506_05541.dragonX_pi`, `Papers.arxiv_2506_05541.dragonY_pi`,
  `Papers.arxiv_2506_05541.continuousOn_dragonX`,
  `Papers.arxiv_2506_05541.continuousOn_dragonY`,
  `Papers.arxiv_2506_05541.tendsto_dragonX_of_tendsto`,
  `Papers.arxiv_2506_05541.tendsto_dragonY_of_tendsto`.
- **Planar graphs**: `Papers.arxiv_2506_05541.dragonGraphX`,
  `Papers.arxiv_2506_05541.dragonGraphY`, `Papers.arxiv_2506_05541.isCompact_dragonGraphX`,
  `Papers.arxiv_2506_05541.isCompact_dragonGraphY`,
  `Papers.arxiv_2506_05541.isBounded_dragonGraphX`,
  `Papers.arxiv_2506_05541.isBounded_dragonGraphY`,
  `Papers.arxiv_2506_05541.dragonGraphX_two_pi_sub`,
  `Papers.arxiv_2506_05541.dragonGraphY_two_pi_sub`.

## Source correspondence

- Section 2, symmetry & degenerate line segment (line 107, `dragoncurve.tex`):
  `dragonX_two_pi_sub`, `dragonY_two_pi_sub`, `dragonX_pi`, `dragonY_pi`,
  `dragonGraphX_two_pi_sub`, `dragonGraphY_two_pi_sub`.
- Section 2, Proposition 1 (lines 170–246): `dragonApproxXFun`, `dragonApproxYFun`,
  `dragonApproxX`, `dragonApproxY`, `dragonApproxXFun_eq_on_Icc`, `dragonApproxYFun_eq_on_Icc`,
  `dragonApproxXFun_eq_on_Icc_one_based`, `dragonApproxYFun_eq_on_Icc_one_based`.
- Section 2, Lemma `\label{cauchy}` (lines 250–315): `dist_dragonApproxX_succ_le`,
  `dist_dragonApproxY_succ_le`, `cauchySeq_dragonApproxX`, `cauchySeq_dragonApproxY`,
  `dragonX`, `dragonY`, `tendsto_dragonApproxX`, `tendsto_dragonApproxY`,
  `tendstoUniformly_dragonApproxX`, `tendstoUniformly_dragonApproxY`.
- Section 3, Lemma `\label{fixedpoint}` (lines 415–441): `dragonApproxXFun_dyadic_add`,
  `dragonApproxYFun_dyadic_add`, `dragonX_dyadic`, `dragonY_dyadic`, `dragonX_zero`,
  `dragonX_one`, `dragonY_zero`, `dragonY_one`.
- Section 3, Lemma `\label{allangles}` (lines 630–698): `continuousOn_dragonX`,
  `continuousOn_dragonY`, `tendsto_dragonX_of_tendsto`, `tendsto_dragonY_of_tendsto`,
  `tendstoUniformly_dragonX_of_tendsto`, `tendstoUniformly_dragonY_of_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_05541

open Filter Set
open scoped Topology unitInterval

/-! ### Stage-$k$ Coordinate Functions (Proposition 1) -/

section StageApproximations

/-- Real-valued stage-$k$ horizontal coordinate approximation $x_{\theta, k}$ on $\mathbb{R}$. -/
noncomputable def dragonApproxXFun (θ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  dyadicPiecewise (dragonFx θ k) t

/-- Real-valued stage-$k$ vertical coordinate approximation $y_{\theta, k}$ on $\mathbb{R}$. -/
noncomputable def dragonApproxYFun (θ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  dyadicPiecewise (dragonGy θ k) t

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonApproxXFun`. -/
theorem dragonApproxXFun_def (θ : ℝ) (k : ℕ) (t : ℝ) :
    dragonApproxXFun θ k t = dyadicPiecewise (dragonFx θ k) t :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonApproxYFun`. -/
theorem dragonApproxYFun_def (θ : ℝ) (k : ℕ) (t : ℝ) :
    dragonApproxYFun θ k t = dyadicPiecewise (dragonGy θ k) t :=
  rfl

/-- Stage-$k$ horizontal coordinate function $x_{\theta, k} \in \mathcal{C}[0, 1]$. -/
noncomputable def dragonApproxX (θ : ℝ) (k : ℕ) : C(I, ℝ) where
  toFun t := dragonApproxXFun θ k t
  continuous_toFun :=
    (continuous_dyadicPiecewise (dragonFx θ k)).comp continuous_subtype_val

/-- Stage-$k$ vertical coordinate function $y_{\theta, k} \in \mathcal{C}[0, 1]$. -/
noncomputable def dragonApproxY (θ : ℝ) (k : ℕ) : C(I, ℝ) where
  toFun t := dragonApproxYFun θ k t
  continuous_toFun :=
    (continuous_dyadicPiecewise (dragonGy θ k)).comp continuous_subtype_val

/-- Evaluation of `Papers.arxiv_2506_05541.dragonApproxX` on `[0, 1]`. -/
@[simp, grind =]
theorem dragonApproxX_apply (θ : ℝ) (k : ℕ) (t : I) :
    dragonApproxX θ k t = dragonApproxXFun θ k t :=
  rfl

/-- Evaluation of `Papers.arxiv_2506_05541.dragonApproxY` on `[0, 1]`. -/
@[simp, grind =]
theorem dragonApproxY_apply (θ : ℝ) (k : ℕ) (t : I) :
    dragonApproxY θ k t = dragonApproxYFun θ k t :=
  rfl

/-- Proposition 1 (0-based): on $[j/2^k, (j+1)/2^k]$,
$x_k(t) = 2^k f_{k,j}(t - j/2^k) + \sum_{i < j} f_{k,i}$. -/
theorem dragonApproxXFun_eq_on_Icc (θ : ℝ) {k : ℕ} (j : Fin (2 ^ k)) {t : ℝ}
    (ht : t ∈ Set.Icc ((j.1 : ℝ) / 2 ^ k) (((j.1 : ℝ) + 1) / 2 ^ k)) :
    dragonApproxXFun θ k t =
      (2 : ℝ) ^ k * dragonFx θ k j * (t - (j.1 : ℝ) / 2 ^ k) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j.1), dragonFx θ k i :=
  dyadicPiecewise_eq_on_Icc (dragonFx θ k) j ht

/-- Proposition 1 (0-based): on $[j/2^k, (j+1)/2^k]$,
$y_k(t) = 2^k g_{k,j}(t - j/2^k) + \sum_{i < j} g_{k,i}$. -/
theorem dragonApproxYFun_eq_on_Icc (θ : ℝ) {k : ℕ} (j : Fin (2 ^ k)) {t : ℝ}
    (ht : t ∈ Set.Icc ((j.1 : ℝ) / 2 ^ k) (((j.1 : ℝ) + 1) / 2 ^ k)) :
    dragonApproxYFun θ k t =
      (2 : ℝ) ^ k * dragonGy θ k j * (t - (j.1 : ℝ) / 2 ^ k) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j.1), dragonGy θ k i :=
  dyadicPiecewise_eq_on_Icc (dragonGy θ k) j ht

/-- Proposition 1 (1-based): for $1 \le j \le 2^k$ and $t \in [(j-1)/2^k, j/2^k]$,
$x_k(t) = 2^k f_{k,j-1}(t - (j-1)/2^k) + \sum_{i < j - 1} f_{k,i}$. -/
theorem dragonApproxXFun_eq_on_Icc_one_based (θ : ℝ) {k j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 ^ k)
    {t : ℝ} (ht : t ∈ Set.Icc (((j : ℝ) - 1) / 2 ^ k) ((j : ℝ) / 2 ^ k)) :
    dragonApproxXFun θ k t =
      (2 : ℝ) ^ k * dragonFx θ k ⟨j - 1, by omega⟩ * (t - ((j : ℝ) - 1) / 2 ^ k) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j - 1), dragonFx θ k i := by
  have hj_lt : j - 1 < 2 ^ k := by omega
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  have ht' : t ∈ Set.Icc (((⟨j - 1, hj_lt⟩ : Fin (2 ^ k)).1 : ℝ) / 2 ^ k)
      ((((⟨j - 1, hj_lt⟩ : Fin (2 ^ k)).1 : ℝ) + 1) / 2 ^ k) := by
    dsimp only; rw [hcast, sub_add_cancel]; exact ht
  have h' := dragonApproxXFun_eq_on_Icc θ ⟨j - 1, hj_lt⟩ ht'
  simpa only [hcast] using h'

/-- Proposition 1 (1-based): for $1 \le j \le 2^k$ and $t \in [(j-1)/2^k, j/2^k]$,
$y_k(t) = 2^k g_{k,j-1}(t - (j-1)/2^k) + \sum_{i < j - 1} g_{k,i}$. -/
theorem dragonApproxYFun_eq_on_Icc_one_based (θ : ℝ) {k j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 ^ k)
    {t : ℝ} (ht : t ∈ Set.Icc (((j : ℝ) - 1) / 2 ^ k) ((j : ℝ) / 2 ^ k)) :
    dragonApproxYFun θ k t =
      (2 : ℝ) ^ k * dragonGy θ k ⟨j - 1, by omega⟩ * (t - ((j : ℝ) - 1) / 2 ^ k) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j - 1), dragonGy θ k i := by
  have hj_lt : j - 1 < 2 ^ k := by omega
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  have ht' : t ∈ Set.Icc (((⟨j - 1, hj_lt⟩ : Fin (2 ^ k)).1 : ℝ) / 2 ^ k)
      ((((⟨j - 1, hj_lt⟩ : Fin (2 ^ k)).1 : ℝ) + 1) / 2 ^ k) := by
    dsimp only; rw [hcast, sub_add_cancel]; exact ht
  have h' := dragonApproxYFun_eq_on_Icc θ ⟨j - 1, hj_lt⟩ ht'
  simpa only [hcast] using h'

/-- On the first dyadic subinterval $[0, 1/2^k]$, $x_k(t) = 2^k f_{k,0} t$. -/
theorem dragonApproxXFun_eq_on_Icc_zero (θ : ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2 ^ k)) :
    dragonApproxXFun θ k t = (2 : ℝ) ^ k * dragonFx θ k ⟨0, pow_pos two_pos k⟩ * t := by
  have h := dragonApproxXFun_eq_on_Icc θ ⟨0, pow_pos two_pos k⟩
    (by simpa only [Nat.cast_zero, zero_div, zero_add] using ht)
  simpa using h

/-- On the first dyadic subinterval $[0, 1/2^k]$, $y_k(t) = 2^k g_{k,0} t$. -/
theorem dragonApproxYFun_eq_on_Icc_zero (θ : ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2 ^ k)) :
    dragonApproxYFun θ k t = (2 : ℝ) ^ k * dragonGy θ k ⟨0, pow_pos two_pos k⟩ * t := by
  have h := dragonApproxYFun_eq_on_Icc θ ⟨0, pow_pos two_pos k⟩
    (by simpa only [Nat.cast_zero, zero_div, zero_add] using ht)
  simpa using h

/-- Boundary value $x_{\theta, k}(0) = 0$. -/
@[simp]
theorem dragonApproxXFun_zero (θ : ℝ) (k : ℕ) : dragonApproxXFun θ k 0 = 0 :=
  dyadicPiecewise_zero _

/-- Boundary value $y_{\theta, k}(0) = 0$. -/
@[simp]
theorem dragonApproxYFun_zero (θ : ℝ) (k : ℕ) : dragonApproxYFun θ k 0 = 0 :=
  dyadicPiecewise_zero _

/-- Boundary value $x_{\theta, k}(1) = 1$ for $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem dragonApproxXFun_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k : ℕ) : dragonApproxXFun θ k 1 = 1 := by
  rw [dragonApproxXFun_def, dyadicPiecewise_one, sum_dragonFx_eq_one hθ k]

/-- Boundary value $y_{\theta, k}(1) = 0$ for $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem dragonApproxYFun_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k : ℕ) : dragonApproxYFun θ k 1 = 0 := by
  rw [dragonApproxYFun_def, dyadicPiecewise_one, sum_dragonGy_eq_zero hθ k]

/-- Reflection symmetry $\theta \mapsto 2\pi - \theta$ leaves $x_{\theta, k}$ invariant. -/
@[simp]
theorem dragonApproxX_two_pi_sub (θ : ℝ) (k : ℕ) :
    dragonApproxX (2 * Real.pi - θ) k = dragonApproxX θ k := by
  ext t
  simp [dragonApproxXFun_def, dyadicPiecewise_def]

/-- Reflection symmetry $\theta \mapsto 2\pi - \theta$ negates $y_{\theta, k}$. -/
@[simp]
theorem dragonApproxY_two_pi_sub (θ : ℝ) (k : ℕ) :
    dragonApproxY (2 * Real.pi - θ) k = -dragonApproxY θ k := by
  ext t
  simp [dragonApproxYFun_def, dyadicPiecewise_def, Finset.sum_neg_distrib]

/-- At $\theta = \pi$, $x_{\pi, k}(t) = t$ for all $t \in [0, 1]$. -/
theorem dragonApproxX_pi (k : ℕ) (t : I) : dragonApproxX Real.pi k t = t := by
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · have ht : t = 1 := Subtype.ext ht1
    subst ht
    have hone : ((1 : I) : ℝ) = 1 := rfl
    rw [dragonApproxX_apply, hone]
    exact dragonApproxXFun_one ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ k
  · let δ : ℝ := (2 : ℝ)⁻¹ ^ k
    have hδ : 0 < δ := by positivity
    have hpowδ : (2 : ℝ) ^ k * δ = 1 := by
      dsimp [δ]; rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    let j : ℕ := ⌊(t : ℝ) / δ⌋₊
    have hj_lt : j < 2 ^ k := by
      refine (Nat.floor_lt (div_nonneg t.2.1 hδ.le)).mpr ?_
      push_cast; rw [div_lt_iff₀ hδ, hpowδ]; exact ht1
    have hmem : (t : ℝ) ∈ Set.Icc ((j : ℝ) / 2 ^ k) (((j : ℝ) + 1) / 2 ^ k) := by
      have hdiv : ∀ a : ℝ, a / (2 : ℝ) ^ k = a * δ := fun a ↦ by
        dsimp [δ]; rw [div_eq_mul_inv, inv_pow]
      rw [hdiv, hdiv]
      exact ⟨(le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg t.2.1 hδ.le)),
        ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)).le⟩
    rw [dragonApproxX_apply, dragonApproxXFun_eq_on_Icc Real.pi ⟨j, hj_lt⟩ hmem]
    simp only [dragonFx_pi, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun i : Fin (2 ^ k) ↦ i.1 < j).card = j := by
      rw [← Finset.card_range j]
      refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ by simpa using hi)
        (fun _ _ _ _ h ↦ Fin.ext h) fun x hx ↦
          ⟨⟨x, (Finset.mem_range.mp hx).trans hj_lt⟩, by simpa using hx, rfl⟩
    rw [hcard]
    have hpow : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    calc
      (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k * ((t : ℝ) - (j : ℝ) / (2 : ℝ) ^ k) + (j : ℝ) * (2 : ℝ)⁻¹ ^ k
          = ((t : ℝ) - (j : ℝ) / (2 : ℝ) ^ k) + (j : ℝ) / (2 : ℝ) ^ k := by
            rw [hpow, one_mul, div_eq_mul_inv, inv_pow]
      _ = t := by ring

/-- At $\theta = \pi$, $y_{\pi, k} = 0$. -/
@[simp]
theorem dragonApproxY_pi (k : ℕ) : dragonApproxY Real.pi k = 0 := by
  ext t
  simp [dragonApproxYFun_def, dyadicPiecewise_def]

private lemma sum_filter_lt_two_mul_fin {k j : ℕ} (w : Fin (2 ^ (k + 1)) → ℝ)
    (v : Fin (2 ^ k) → ℝ)
    (hpair : ∀ i : Fin (2 ^ k),
      w ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ +
        w ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩ = v i) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (k + 1)) ↦ i.1 < 2 * j), w i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j), v i := by
  let S : Finset (Fin (2 ^ k)) := Finset.univ.filter fun i : Fin (2 ^ k) ↦ i.1 < j
  let T : Finset (Fin (2 ^ (k + 1))) := Finset.univ.filter fun i : Fin (2 ^ (k + 1)) ↦ i.1 < 2 * j
  have hsum_eq : ∑ r ∈ T, w r = ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin 2)),
      w ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; rw [pow_succ']; omega⟩ := by
    refine (Finset.sum_bij
      (fun p _ ↦ ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; rw [pow_succ']; omega⟩)
      (fun p hp ↦ ?_) (fun a _ b _ h ↦ ?_) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)).symm
    · have hp1 : p.1.1 < j := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      have hp2 := p.2.2
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · have ha := Fin.mk.inj h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · have hr2j : r.1 < 2 * j := (Finset.mem_filter.mp hr).2
      have hr2 : r.1 < 2 * 2 ^ k := by rw [← pow_succ']; exact r.2
      have hdiv_lt : r.1 / 2 < 2 ^ k := Nat.div_lt_of_lt_mul hr2
      have hdec : r.1 = 2 * (r.1 / 2) + r.1 % 2 := (Nat.div_add_mod r.1 2).symm
      have hmod := Nat.mod_lt r.1 two_pos
      refine ⟨(⟨r.1 / 2, hdiv_lt⟩, ⟨r.1 % 2, hmod⟩), Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩,
        Fin.ext (by dsimp; omega)⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  change ∑ r ∈ T, w r = ∑ i ∈ S, v i
  rw [hsum_eq, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  exact hpair i

/-- One-step dyadic nodal persistence for `dragonApproxXFun`. -/
theorem dragonApproxXFun_dyadic_succ {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k j : ℕ) :
    dragonApproxXFun θ (k + 1) ((j : ℝ) / 2 ^ k) = dragonApproxXFun θ k ((j : ℝ) / 2 ^ k) := by
  have heq_t : ((j : ℝ) / 2 ^ k) = ((2 * j : ℕ) : ℝ) / 2 ^ (k + 1) := by
    rw [pow_succ']; push_cast; ring
  rw [dragonApproxXFun_def, dragonApproxXFun_def, dyadicPiecewise_dyadic _ j,
    heq_t, dyadicPiecewise_dyadic _ (2 * j)]
  exact sum_filter_lt_two_mul_fin (dragonFx θ (k + 1)) (dragonFx θ k) (dragonFx_pair_sum hθ k)

/-- One-step dyadic nodal persistence for `dragonApproxYFun`. -/
theorem dragonApproxYFun_dyadic_succ {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k j : ℕ) :
    dragonApproxYFun θ (k + 1) ((j : ℝ) / 2 ^ k) = dragonApproxYFun θ k ((j : ℝ) / 2 ^ k) := by
  have heq_t : ((j : ℝ) / 2 ^ k) = ((2 * j : ℕ) : ℝ) / 2 ^ (k + 1) := by
    rw [pow_succ']; push_cast; ring
  rw [dragonApproxYFun_def, dragonApproxYFun_def, dyadicPiecewise_dyadic _ j,
    heq_t, dyadicPiecewise_dyadic _ (2 * j)]
  exact sum_filter_lt_two_mul_fin (dragonGy θ (k + 1)) (dragonGy θ k) (dragonGy_pair_sum hθ k)

/-- Lemma `\label{fixedpoint}` (finite stage):
$x_{k+l}(j / 2^k) = x_k(j / 2^k)$ for all $k, l, j \in \mathbb{N}$. -/
theorem dragonApproxXFun_dyadic_add {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (k l j : ℕ) :
    dragonApproxXFun θ (k + l) ((j : ℝ) / 2 ^ k) = dragonApproxXFun θ k ((j : ℝ) / 2 ^ k) := by
  induction l generalizing k j with
  | zero => simp
  | succ l ih =>
    have hpow : k + (l + 1) = (k + 1) + l := by omega
    have heq_t : ((j : ℝ) / 2 ^ k) = ((2 * j : ℕ) : ℝ) / 2 ^ (k + 1) := by
      rw [pow_succ']; push_cast; ring
    rw [hpow, heq_t, ih (k + 1) (2 * j), ← heq_t]
    exact dragonApproxXFun_dyadic_succ hθ k j

/-- Lemma `\label{fixedpoint}` (finite stage):
$y_{k+l}(j / 2^k) = y_k(j / 2^k)$ for all $k, l, j \in \mathbb{N}$. -/
theorem dragonApproxYFun_dyadic_add {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (k l j : ℕ) :
    dragonApproxYFun θ (k + l) ((j : ℝ) / 2 ^ k) = dragonApproxYFun θ k ((j : ℝ) / 2 ^ k) := by
  induction l generalizing k j with
  | zero => simp
  | succ l ih =>
    have hpow : k + (l + 1) = (k + 1) + l := by omega
    have heq_t : ((j : ℝ) / 2 ^ k) = ((2 * j : ℕ) : ℝ) / 2 ^ (k + 1) := by
      rw [pow_succ']; push_cast; ring
    rw [hpow, heq_t, ih (k + 1) (2 * j), ← heq_t]
    exact dragonApproxYFun_dyadic_succ hθ k j

end StageApproximations

/-! ### Uniform Convergence and Limit Coordinate Functions -/

section UniformConvergence

/-- Sharp one-step uniform distance bound between stage-$n$ and stage-$(n+1)$ horizontal
approximations in $\mathcal{C}[0, 1]$. -/
theorem dist_dragonApproxX_succ_le {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (n : ℕ) :
    dist (dragonApproxX θ n) (dragonApproxX θ (n + 1)) ≤
      |Real.sin (dragonAlpha θ)| / (2 * Real.cos (dragonAlpha θ)) ^ (n + 1) := by
  have hcos_pos : 0 < 2 * Real.cos (dragonAlpha θ) := by
    linarith [one_lt_two_mul_cos_dragonAlpha hθ]
  have hnonneg : 0 ≤ |Real.sin (dragonAlpha θ)| / (2 * Real.cos (dragonAlpha θ)) ^ (n + 1) := by
    positivity
  rw [dist_comm, ContinuousMap.dist_le hnonneg]
  intro t
  rw [Real.dist_eq]
  have hsub := abs_dyadicPiecewise_sub_le (dragonFx_pair_sum hθ n) (by positivity)
    (abs_dragonFx_pair_sub_le hθ n) (t : ℝ)
  have hhalf :
      (2 * |Real.sin (dragonAlpha θ)| / (2 * Real.cos (dragonAlpha θ)) ^ (n + 1)) / 2 =
        |Real.sin (dragonAlpha θ)| / (2 * Real.cos (dragonAlpha θ)) ^ (n + 1) := by ring
  simpa only [dragonApproxX_apply, dragonApproxXFun_def, hhalf] using hsub

/-- Sharp one-step uniform distance bound between stage-$n$ and stage-$(n+1)$ vertical
approximations in $\mathcal{C}[0, 1]$. -/
theorem dist_dragonApproxY_succ_le {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (n : ℕ) :
    dist (dragonApproxY θ n) (dragonApproxY θ (n + 1)) ≤
      |Real.sin (dragonAlpha θ)| / (2 * Real.cos (dragonAlpha θ)) ^ (n + 1) := by
  have hcos_pos : 0 < 2 * Real.cos (dragonAlpha θ) := by
    linarith [one_lt_two_mul_cos_dragonAlpha hθ]
  have hnonneg : 0 ≤ |Real.sin (dragonAlpha θ)| / (2 * Real.cos (dragonAlpha θ)) ^ (n + 1) := by
    positivity
  rw [dist_comm, ContinuousMap.dist_le hnonneg]
  intro t
  rw [Real.dist_eq]
  have hsub := abs_dyadicPiecewise_sub_le (dragonGy_pair_sum hθ n) (by positivity)
    (abs_dragonGy_pair_sub_le hθ n) (t : ℝ)
  have hhalf :
      (2 * |Real.sin (dragonAlpha θ)| / (2 * Real.cos (dragonAlpha θ)) ^ (n + 1)) / 2 =
        |Real.sin (dragonAlpha θ)| / (2 * Real.cos (dragonAlpha θ)) ^ (n + 1) := by ring
  simpa only [dragonApproxY_apply, dragonApproxYFun_def, hhalf] using hsub

private lemma div_pow_succ_le_four_div {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (n : ℕ) :
    |Real.sin (dragonAlpha θ)| / (2 * Real.cos (dragonAlpha θ)) ^ (n + 1) ≤
      4 / |2 * Real.cos (dragonAlpha θ)| ^ n := by
  have h2c : 1 < 2 * Real.cos (dragonAlpha θ) := one_lt_two_mul_cos_dragonAlpha hθ
  have hden : 0 < 2 * Real.cos (dragonAlpha θ) := by linarith
  have hpow : 0 < (2 * Real.cos (dragonAlpha θ)) ^ n := pow_pos hden n
  rw [abs_of_pos hden, pow_succ']
  calc
    |Real.sin (dragonAlpha θ)| / (2 * Real.cos (dragonAlpha θ) * (2 * Real.cos (dragonAlpha θ)) ^ n)
        ≤ 1 / (1 * (2 * Real.cos (dragonAlpha θ)) ^ n) :=
          div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity) (by gcongr)
    _ ≤ 4 / (2 * Real.cos (dragonAlpha θ)) ^ n := by
          rw [one_mul]; exact div_le_div_of_nonneg_right (by norm_num) hpow.le

/-- One-step bound $4 / |2\cos\alpha|^n$ matching Lemma `\label{cauchy}` for $x_n$. -/
theorem dist_dragonApproxX_succ_le_four {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (n : ℕ) :
    dist (dragonApproxX θ n) (dragonApproxX θ (n + 1)) ≤
      4 / |2 * Real.cos (dragonAlpha θ)| ^ n :=
  (dist_dragonApproxX_succ_le hθ n).trans (div_pow_succ_le_four_div hθ n)

/-- One-step bound $4 / |2\cos\alpha|^n$ matching Lemma `\label{cauchy}` for $y_n$. -/
theorem dist_dragonApproxY_succ_le_four {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (n : ℕ) :
    dist (dragonApproxY θ n) (dragonApproxY θ (n + 1)) ≤
      4 / |2 * Real.cos (dragonAlpha θ)| ^ n :=
  (dist_dragonApproxY_succ_le hθ n).trans (div_pow_succ_le_four_div hθ n)

private lemma sin_div_pow_succ_eq (r s : ℝ) (n : ℕ) :
    s / r ^ (n + 1) = (s * r⁻¹) * (r⁻¹) ^ n := by
  rw [pow_succ', div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-- Lemma `\label{cauchy}`: $(x_{\theta, n})_{n \ge 0}$ is a Cauchy sequence in $\mathcal{C}[0, 1]$
for every $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem cauchySeq_dragonApproxX {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    CauchySeq (dragonApproxX θ) := by
  let q : ℝ := (2 * Real.cos (dragonAlpha θ))⁻¹
  refine cauchySeq_of_le_geometric q (|Real.sin (dragonAlpha θ)| * q)
    (inv_lt_one_of_one_lt₀ (one_lt_two_mul_cos_dragonAlpha hθ)) fun n ↦ ?_
  exact (dist_dragonApproxX_succ_le hθ n).trans_eq (sin_div_pow_succ_eq _ _ n)

/-- Lemma `\label{cauchy}`: $(y_{\theta, n})_{n \ge 0}$ is a Cauchy sequence in $\mathcal{C}[0, 1]$
for every $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem cauchySeq_dragonApproxY {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    CauchySeq (dragonApproxY θ) := by
  let q : ℝ := (2 * Real.cos (dragonAlpha θ))⁻¹
  refine cauchySeq_of_le_geometric q (|Real.sin (dragonAlpha θ)| * q)
    (inv_lt_one_of_one_lt₀ (one_lt_two_mul_cos_dragonAlpha hθ)) fun n ↦ ?_
  exact (dist_dragonApproxY_succ_le hθ n).trans_eq (sin_div_pow_succ_eq _ _ n)

/-- The limit horizontal coordinate function $x_\theta = \lim_{n \to \infty} x_{\theta, n}$ in
$\mathcal{C}[0, 1]$. -/
noncomputable def dragonX (θ : ℝ) : C(I, ℝ) :=
  (ContinuousMap.equivBoundedOfCompact I ℝ).symm
    (limUnder atTop fun n ↦ ContinuousMap.equivBoundedOfCompact I ℝ (dragonApproxX θ n))

/-- The limit vertical coordinate function $y_\theta = \lim_{n \to \infty} y_{\theta, n}$ in
$\mathcal{C}[0, 1]$. -/
noncomputable def dragonY (θ : ℝ) : C(I, ℝ) :=
  (ContinuousMap.equivBoundedOfCompact I ℝ).symm
    (limUnder atTop fun n ↦ ContinuousMap.equivBoundedOfCompact I ℝ (dragonApproxY θ n))

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonX`. -/
theorem dragonX_def (θ : ℝ) :
    dragonX θ =
      (ContinuousMap.equivBoundedOfCompact I ℝ).symm
        (limUnder atTop fun n ↦ ContinuousMap.equivBoundedOfCompact I ℝ (dragonApproxX θ n)) :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonY`. -/
theorem dragonY_def (θ : ℝ) :
    dragonY θ =
      (ContinuousMap.equivBoundedOfCompact I ℝ).symm
        (limUnder atTop fun n ↦ ContinuousMap.equivBoundedOfCompact I ℝ (dragonApproxY θ n)) :=
  rfl

private theorem tendsto_of_cauchySeq_continuousMap {F : ℕ → C(I, ℝ)} (hF : CauchySeq F) :
    Tendsto F atTop
      (𝓝 ((ContinuousMap.equivBoundedOfCompact I ℝ).symm
        (limUnder atTop fun n ↦ ContinuousMap.equivBoundedOfCompact I ℝ (F n)))) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact I ℝ
  have hF_bdd : CauchySeq (fun n ↦ e (F n)) := e.isometry.uniformContinuous.comp_cauchySeq hF
  have hex : ∃ g : BoundedContinuousFunction I ℝ, Tendsto (fun n ↦ e (F n)) atTop (𝓝 g) :=
    cauchySeq_tendsto_of_complete hF_bdd
  have hlim : Tendsto (fun n ↦ e (F n)) atTop (𝓝 (limUnder atTop fun n ↦ e (F n))) :=
    tendsto_nhds_limUnder hex
  have hback : Tendsto (fun n ↦ e.symm (e (F n))) atTop
      (𝓝 (e.symm (limUnder atTop fun n ↦ e (F n)))) :=
    (e.symm.continuous.tendsto _).comp hlim
  simp only [IsometryEquiv.symm_apply_apply] at hback
  exact hback

/-- Lemma `\label{cauchy}`: $(x_{\theta, n})_{n \ge 0}$ converges to $x_\theta$ in
$\mathcal{C}[0, 1]$ for all $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem tendsto_dragonApproxX {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Tendsto (dragonApproxX θ) atTop (𝓝 (dragonX θ)) :=
  tendsto_of_cauchySeq_continuousMap (cauchySeq_dragonApproxX hθ)

/-- Lemma `\label{cauchy}`: $(y_{\theta, n})_{n \ge 0}$ converges to $y_\theta$ in
$\mathcal{C}[0, 1]$ for all $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem tendsto_dragonApproxY {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    Tendsto (dragonApproxY θ) atTop (𝓝 (dragonY θ)) :=
  tendsto_of_cauchySeq_continuousMap (cauchySeq_dragonApproxY hθ)

private theorem tendstoUniformly_of_tendsto_continuousMap {F : ℕ → C(I, ℝ)} {f : C(I, ℝ)}
    (h : Tendsto F atTop (𝓝 f)) : TendstoUniformly (fun n (t : I) ↦ F n t) f atTop := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact I ℝ
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ((e.continuous.tendsto _).comp h)

/-- Uniform convergence $x_{\theta, n} \to x_\theta$ on $[0, 1]$ for
$\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem tendstoUniformly_dragonApproxX {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    TendstoUniformly (fun n (t : I) ↦ dragonApproxX θ n t) (dragonX θ) atTop :=
  tendstoUniformly_of_tendsto_continuousMap (tendsto_dragonApproxX hθ)

/-- Uniform convergence $y_{\theta, n} \to y_\theta$ on $[0, 1]$ for
$\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem tendstoUniformly_dragonApproxY {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    TendstoUniformly (fun n (t : I) ↦ dragonApproxY θ n t) (dragonY θ) atTop :=
  tendstoUniformly_of_tendsto_continuousMap (tendsto_dragonApproxY hθ)

private lemma tail_geom_eq (r : ℝ) (hr : 1 < r) (s : ℝ) (k : ℕ) :
    (s * r⁻¹) * (r⁻¹) ^ k / (1 - r⁻¹) = s / (r ^ k * (r - 1)) := by
  have hr0 : r ≠ 0 := by linarith
  have h1r : r - 1 ≠ 0 := by linarith
  have hrk : r ^ k ≠ 0 := pow_ne_zero k hr0
  rw [inv_pow]
  field_simp [hr0, h1r, hrk]

/-- Sharp quantitative tail bound between $x_{\theta, k}$ and $x_\theta$ in $\mathcal{C}[0, 1]$. -/
theorem dist_dragonApproxX_dragonX_le {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (k : ℕ) :
    dist (dragonApproxX θ k) (dragonX θ) ≤
      |Real.sin (dragonAlpha θ)| /
        ((2 * Real.cos (dragonAlpha θ)) ^ k * (2 * Real.cos (dragonAlpha θ) - 1)) := by
  let r : ℝ := 2 * Real.cos (dragonAlpha θ)
  have hr : 1 < r := one_lt_two_mul_cos_dragonAlpha hθ
  have hle := dist_le_of_le_geometric_of_tendsto r⁻¹ (|Real.sin (dragonAlpha θ)| * r⁻¹)
    (inv_lt_one_of_one_lt₀ hr)
    (fun n ↦ (dist_dragonApproxX_succ_le hθ n).trans_eq (sin_div_pow_succ_eq _ _ n))
    (tendsto_dragonApproxX hθ) k
  exact hle.trans_eq (tail_geom_eq r hr _ k)

/-- Sharp quantitative tail bound between $y_{\theta, k}$ and $y_\theta$ in $\mathcal{C}[0, 1]$. -/
theorem dist_dragonApproxY_dragonY_le {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (k : ℕ) :
    dist (dragonApproxY θ k) (dragonY θ) ≤
      |Real.sin (dragonAlpha θ)| /
        ((2 * Real.cos (dragonAlpha θ)) ^ k * (2 * Real.cos (dragonAlpha θ) - 1)) := by
  let r : ℝ := 2 * Real.cos (dragonAlpha θ)
  have hr : 1 < r := one_lt_two_mul_cos_dragonAlpha hθ
  have hle := dist_le_of_le_geometric_of_tendsto r⁻¹ (|Real.sin (dragonAlpha θ)| * r⁻¹)
    (inv_lt_one_of_one_lt₀ hr)
    (fun n ↦ (dist_dragonApproxY_succ_le hθ n).trans_eq (sin_div_pow_succ_eq _ _ n))
    (tendsto_dragonApproxY hθ) k
  exact hle.trans_eq (tail_geom_eq r hr _ k)

/-- Pointwise tail bound $|x_\theta(t) - x_{\theta, k}(t)| \le |\sin\alpha| /
((2\cos\alpha)^k (2\cos\alpha - 1))$ for all $t \in [0, 1]$. -/
theorem abs_dragonX_sub_dragonApproxX_le {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (k : ℕ) (t : I) :
    |dragonX θ t - dragonApproxX θ k t| ≤
      |Real.sin (dragonAlpha θ)| /
        ((2 * Real.cos (dragonAlpha θ)) ^ k * (2 * Real.cos (dragonAlpha θ) - 1)) := by
  rw [← Real.dist_eq, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist t).trans (dist_dragonApproxX_dragonX_le hθ k)

/-- Pointwise tail bound $|y_\theta(t) - y_{\theta, k}(t)| \le |\sin\alpha| /
((2\cos\alpha)^k (2\cos\alpha - 1))$ for all $t \in [0, 1]$. -/
theorem abs_dragonY_sub_dragonApproxY_le {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) (k : ℕ) (t : I) :
    |dragonY θ t - dragonApproxY θ k t| ≤
      |Real.sin (dragonAlpha θ)| /
        ((2 * Real.cos (dragonAlpha θ)) ^ k * (2 * Real.cos (dragonAlpha θ) - 1)) := by
  rw [← Real.dist_eq, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist t).trans (dist_dragonApproxY_dragonY_le hθ k)

/-- Lemma `\label{fixedpoint}` (limit form): $x_\theta(j / 2^k) = x_{\theta, k}(j / 2^k)$ for
every dyadic rational $j / 2^k \in [0, 1]$. -/
theorem dragonX_dyadic {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k j : ℕ) (hj : j ≤ 2 ^ k) :
    dragonX θ ⟨(j : ℝ) / 2 ^ k, ⟨by positivity, by
      rw [div_le_one (by positivity)]; exact_mod_cast hj⟩⟩ =
      dragonApproxXFun θ k ((j : ℝ) / 2 ^ k) := by
  let t : I := ⟨(j : ℝ) / 2 ^ k, ⟨by positivity, by
    rw [div_le_one (by positivity)]; exact_mod_cast hj⟩⟩
  have hev : Tendsto (fun n ↦ dragonApproxX θ n t) atTop (𝓝 (dragonX θ t)) :=
    ((continuous_eval_const t).tendsto _).comp (tendsto_dragonApproxX hθ)
  have hshift : Tendsto (fun l ↦ dragonApproxX θ (l + k) t) atTop (𝓝 (dragonX θ t)) :=
    hev.comp (tendsto_add_atTop_nat k)
  have hconst : (fun l ↦ dragonApproxX θ (l + k) t) =
      fun _ ↦ dragonApproxXFun θ k ((j : ℝ) / 2 ^ k) := by
    ext l
    simpa [Nat.add_comm] using dragonApproxXFun_dyadic_add hθ k l j
  rw [hconst] at hshift
  exact (tendsto_const_nhds_iff.mp hshift).symm

/-- Lemma `\label{fixedpoint}` (limit form): $y_\theta(j / 2^k) = y_{\theta, k}(j / 2^k)$ for
every dyadic rational $j / 2^k \in [0, 1]$. -/
theorem dragonY_dyadic {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k j : ℕ) (hj : j ≤ 2 ^ k) :
    dragonY θ ⟨(j : ℝ) / 2 ^ k, ⟨by positivity, by
      rw [div_le_one (by positivity)]; exact_mod_cast hj⟩⟩ =
      dragonApproxYFun θ k ((j : ℝ) / 2 ^ k) := by
  let t : I := ⟨(j : ℝ) / 2 ^ k, ⟨by positivity, by
    rw [div_le_one (by positivity)]; exact_mod_cast hj⟩⟩
  have hev : Tendsto (fun n ↦ dragonApproxY θ n t) atTop (𝓝 (dragonY θ t)) :=
    ((continuous_eval_const t).tendsto _).comp (tendsto_dragonApproxY hθ)
  have hshift : Tendsto (fun l ↦ dragonApproxY θ (l + k) t) atTop (𝓝 (dragonY θ t)) :=
    hev.comp (tendsto_add_atTop_nat k)
  have hconst : (fun l ↦ dragonApproxY θ (l + k) t) =
      fun _ ↦ dragonApproxYFun θ k ((j : ℝ) / 2 ^ k) := by
    ext l
    simpa [Nat.add_comm] using dragonApproxYFun_dyadic_add hθ k l j
  rw [hconst] at hshift
  exact (tendsto_const_nhds_iff.mp hshift).symm

/-- Boundary value $x_\theta(0) = 0$ for $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem dragonX_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    dragonX θ 0 = 0 := by
  simpa using dragonX_dyadic hθ 0 0 (by norm_num)

/-- Boundary value $x_\theta(1) = 1$ for $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem dragonX_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    dragonX θ 1 = 1 := by
  simpa [dragonApproxXFun_one hθ 0] using dragonX_dyadic hθ 0 1 (by norm_num)

/-- Boundary value $y_\theta(0) = 0$ for $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem dragonY_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    dragonY θ 0 = 0 := by
  simpa using dragonY_dyadic hθ 0 0 (by norm_num)

/-- Boundary value $y_\theta(1) = 0$ for $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem dragonY_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    dragonY θ 1 = 0 := by
  simpa [dragonApproxYFun_one hθ 0] using dragonY_dyadic hθ 0 1 (by norm_num)

/-- Reflection symmetry $\theta \mapsto 2\pi - \theta$ leaves $x_\theta$ invariant. -/
@[simp]
theorem dragonX_two_pi_sub (θ : ℝ) : dragonX (2 * Real.pi - θ) = dragonX θ := by
  rw [dragonX_def, dragonX_def]
  simp only [dragonApproxX_two_pi_sub]

/-- Reflection symmetry $\theta \mapsto 2\pi - \theta$ negates $y_\theta$ for
$\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem dragonY_two_pi_sub {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    dragonY (2 * Real.pi - θ) = -dragonY θ := by
  have hθ' : 2 * Real.pi - θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) := by
    rcases hθ with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have h1 : Tendsto (dragonApproxY (2 * Real.pi - θ)) atTop (𝓝 (dragonY (2 * Real.pi - θ))) :=
    tendsto_dragonApproxY hθ'
  have h2 : Tendsto (fun n ↦ -dragonApproxY θ n) atTop (𝓝 (-dragonY θ)) :=
    (tendsto_dragonApproxY hθ).neg
  have heq : dragonApproxY (2 * Real.pi - θ) = fun n ↦ -dragonApproxY θ n :=
    funext (dragonApproxY_two_pi_sub θ)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- At the degenerate angle $\theta = \pi$, $x_\pi(t) = t$ for all $t \in [0, 1]$. -/
@[simp]
theorem dragonX_pi (t : I) : dragonX Real.pi t = t := by
  have hpi : Real.pi ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hev : Tendsto (fun n ↦ dragonApproxX Real.pi n t) atTop (𝓝 (dragonX Real.pi t)) :=
    ((continuous_eval_const t).tendsto _).comp (tendsto_dragonApproxX hpi)
  have hconst : (fun n ↦ dragonApproxX Real.pi n t) = fun _ ↦ (t : ℝ) := by
    ext n; exact dragonApproxX_pi n t
  rw [hconst] at hev
  exact (tendsto_const_nhds_iff.mp hev).symm

/-- At the degenerate angle $\theta = \pi$, $y_\pi = 0$. -/
@[simp]
theorem dragonY_pi : dragonY Real.pi = 0 := by
  have hpi : Real.pi ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h1 : Tendsto (dragonApproxY Real.pi) atTop (𝓝 (dragonY Real.pi)) :=
    tendsto_dragonApproxY hpi
  have heq : dragonApproxY Real.pi = fun _ ↦ (0 : C(I, ℝ)) := funext dragonApproxY_pi
  rw [heq] at h1
  exact (tendsto_const_nhds_iff.mp h1).symm

end UniformConvergence

/-! ### Planar Graphs `dragonGraphX` and `dragonGraphY` -/

section DragonGraphs

/-- The planar graph $X_\theta = \{(t, x_\theta(t)) : t \in [0, 1]\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def dragonGraphX (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun t : I ↦ WithLp.toLp 2 ![(t : ℝ), dragonX θ t]) '' Set.univ

/-- The planar graph $Y_\theta = \{(t, y_\theta(t)) : t \in [0, 1]\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def dragonGraphY (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun t : I ↦ WithLp.toLp 2 ![(t : ℝ), dragonY θ t]) '' Set.univ

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonGraphX`. -/
theorem dragonGraphX_def (θ : ℝ) :
    dragonGraphX θ = (fun t : I ↦ WithLp.toLp 2 ![(t : ℝ), dragonX θ t]) '' Set.univ :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonGraphY`. -/
theorem dragonGraphY_def (θ : ℝ) :
    dragonGraphY θ = (fun t : I ↦ WithLp.toLp 2 ![(t : ℝ), dragonY θ t]) '' Set.univ :=
  rfl

/-- Membership characterization for `Papers.arxiv_2506_05541.dragonGraphX`. -/
@[simp, grind =]
theorem mem_dragonGraphX_iff {θ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ dragonGraphX θ ↔ ∃ t : I, WithLp.toLp 2 ![(t : ℝ), dragonX θ t] = p := by
  simp [dragonGraphX_def]

/-- Membership characterization for `Papers.arxiv_2506_05541.dragonGraphY`. -/
@[simp, grind =]
theorem mem_dragonGraphY_iff {θ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ dragonGraphY θ ↔ ∃ t : I, WithLp.toLp 2 ![(t : ℝ), dragonY θ t] = p := by
  simp [dragonGraphY_def]

/-- `Papers.arxiv_2506_05541.dragonGraphX θ` is nonempty for every $\theta \in \mathbb{R}$. -/
theorem dragonGraphX_nonempty (θ : ℝ) : (dragonGraphX θ).Nonempty :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), dragonX θ 0], mem_dragonGraphX_iff.mpr ⟨0, rfl⟩⟩

/-- `Papers.arxiv_2506_05541.dragonGraphY θ` is nonempty for every $\theta \in \mathbb{R}$. -/
theorem dragonGraphY_nonempty (θ : ℝ) : (dragonGraphY θ).Nonempty :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), dragonY θ 0], mem_dragonGraphY_iff.mpr ⟨0, rfl⟩⟩

private lemma continuous_graph_embed (f : C(I, ℝ)) :
    Continuous (fun t : I ↦ WithLp.toLp 2 ![(t : ℝ), f t]) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_subtype_val
  · exact f.continuous

/-- Every dragon curve horizontal graph $X_\theta$ is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_dragonGraphX (θ : ℝ) : IsCompact (dragonGraphX θ) :=
  isCompact_univ.image (continuous_graph_embed (dragonX θ))

/-- Every dragon curve vertical graph $Y_\theta$ is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_dragonGraphY (θ : ℝ) : IsCompact (dragonGraphY θ) :=
  isCompact_univ.image (continuous_graph_embed (dragonY θ))

/-- Every dragon curve horizontal graph $X_\theta$ is metrically bounded. -/
theorem isBounded_dragonGraphX (θ : ℝ) : Bornology.IsBounded (dragonGraphX θ) :=
  (isCompact_dragonGraphX θ).isBounded

/-- Every dragon curve vertical graph $Y_\theta$ is metrically bounded. -/
theorem isBounded_dragonGraphY (θ : ℝ) : Bornology.IsBounded (dragonGraphY θ) :=
  (isCompact_dragonGraphY θ).isBounded

/-- Reflection symmetry leaves $X_\theta$ invariant: $X_{2\pi - \theta} = X_\theta$. -/
@[simp]
theorem dragonGraphX_two_pi_sub (θ : ℝ) : dragonGraphX (2 * Real.pi - θ) = dragonGraphX θ := by
  simp [dragonGraphX_def]

/-- Reflection symmetry reflects $Y_\theta$ across the horizontal axis. -/
theorem dragonGraphY_two_pi_sub {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    dragonGraphY (2 * Real.pi - θ) =
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![p 0, -p 1]) '' dragonGraphY θ := by
  ext p
  simp only [mem_dragonGraphY_iff, Set.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨WithLp.toLp 2 ![(t : ℝ), dragonY θ t], ⟨t, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [dragonY_two_pi_sub hθ]
  · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
    refine ⟨t, ?_⟩
    ext i
    fin_cases i <;> simp [dragonY_two_pi_sub hθ]

end DragonGraphs

/-! ### Continuous Angle Dependence and Rational-Angle Convergence (Lemma `\label{allangles}`) -/

section AngleContinuity

private lemma continuousOn_dyadicPiecewise (k : ℕ) (coeff : ℝ → Fin (2 ^ k) → ℝ)
    (hcoeff : ∀ i : Fin (2 ^ k),
      ContinuousOn (fun θ ↦ coeff θ i) (Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))) :
    ContinuousOn
      (fun θ ↦ (⟨fun t : I ↦ dyadicPiecewise (coeff θ) t,
        (continuous_dyadicPiecewise (coeff θ)).comp continuous_subtype_val⟩ : C(I, ℝ)))
      (Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Metric.continuous_iff.mpr fun θ₀ ε hε ↦ ?_
  have hcont_i : ∀ i : Fin (2 ^ k),
      ContinuousAt (fun θ : Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) ↦ coeff θ.1 i) θ₀ :=
    fun i ↦ ((hcoeff i).comp_continuous continuous_subtype_val fun x ↦ x.2).continuousAt
  have hsum_cont : ContinuousAt
      (fun θ : Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) ↦
        ∑ i : Fin (2 ^ k), |coeff θ.1 i - coeff θ₀.1 i|) θ₀ := by
    have hc : ∀ i : Fin (2 ^ k),
        ContinuousAt (fun θ : Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) ↦
          |coeff θ.1 i - coeff θ₀.1 i|) θ₀ := fun i ↦ ((hcont_i i).sub tendsto_const_nhds).abs
    fun_prop
  have hval0 : (∑ i : Fin (2 ^ k), |coeff θ₀.1 i - coeff θ₀.1 i|) = 0 := by simp
  have hev : ∀ᶠ θ in 𝓝 θ₀, ∑ i : Fin (2 ^ k), |coeff θ.1 i - coeff θ₀.1 i| < ε :=
    hsum_cont.tendsto.eventually (gt_mem_nhds (by simpa [hval0] using hε))
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun {θ} hθδ ↦ ?_⟩
  have hsum_lt : ∑ i : Fin (2 ^ k), |coeff θ.1 i - coeff θ₀.1 i| < ε := hball hθδ
  refine (ContinuousMap.dist_lt_iff hε).mpr fun t ↦ ?_
  rw [Real.dist_eq, Set.domRestrict_apply, Set.domRestrict_apply]
  change |dyadicPiecewise (coeff θ.1) t - dyadicPiecewise (coeff θ₀.1) t| < ε
  rw [dyadicPiecewise_def, dyadicPiecewise_def, ← Finset.sum_sub_distrib]
  have htri : |∑ i : Fin (2 ^ k),
      (coeff θ.1 i * dyadicRamp k i.1 t - coeff θ₀.1 i * dyadicRamp k i.1 t)| ≤
      ∑ i : Fin (2 ^ k), |coeff θ.1 i - coeff θ₀.1 i| := by
    calc
      |∑ i : Fin (2 ^ k),
          (coeff θ.1 i * dyadicRamp k i.1 t - coeff θ₀.1 i * dyadicRamp k i.1 t)|
          ≤ ∑ i : Fin (2 ^ k),
              |coeff θ.1 i * dyadicRamp k i.1 t - coeff θ₀.1 i * dyadicRamp k i.1 t| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (2 ^ k), |coeff θ.1 i - coeff θ₀.1 i| * |dyadicRamp k i.1 t| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← sub_mul, abs_mul]
      _ ≤ ∑ i : Fin (2 ^ k), |coeff θ.1 i - coeff θ₀.1 i| * 1 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hr := dyadicRamp_mem_Icc k i.1 (t : ℝ)
            exact abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
      _ = ∑ i : Fin (2 ^ k), |coeff θ.1 i - coeff θ₀.1 i| := by simp
  exact htri.trans_lt hsum_lt

private lemma continuousOn_dragon_limit (approx : ℝ → ℕ → C(I, ℝ)) (limf : ℝ → C(I, ℝ))
    (happrox_cont : ∀ k : ℕ,
      ContinuousOn (fun θ ↦ approx θ k) (Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)))
    (htail : ∀ ⦃θ : ℝ⦄, θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) → ∀ k : ℕ,
      dist (approx θ k) (limf θ) ≤
        |Real.sin (dragonAlpha θ)| /
          ((2 * Real.cos (dragonAlpha θ)) ^ k * (2 * Real.cos (dragonAlpha θ) - 1))) :
    ContinuousOn limf (Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) := by
  intro θ₀ hθ₀
  rw [continuousWithinAt_iff_continuousAt (isOpen_Ioo.mem_nhds hθ₀), Metric.continuousAt_iff]
  intro ε hε
  let r₀ : ℝ := (1 + 2 * Real.cos (dragonAlpha θ₀)) / 2
  have h2c0 : 1 < 2 * Real.cos (dragonAlpha θ₀) := one_lt_two_mul_cos_dragonAlpha hθ₀
  have hr₀_gt : 1 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < 2 * Real.cos (dragonAlpha θ₀) := by dsimp [r₀]; linarith
  have hcont_r : Continuous (fun θ ↦ 2 * Real.cos (dragonAlpha θ)) :=
    continuous_const.mul (Real.continuous_cos.comp continuous_dragonAlpha)
  have hU₁ : ∀ᶠ θ in 𝓝 θ₀, r₀ < 2 * Real.cos (dragonAlpha θ) :=
    hcont_r.continuousAt.eventually (lt_mem_nhds hr₀_lt)
  have hU₂ : ∀ᶠ θ in 𝓝 θ₀, θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3) :=
    isOpen_Ioo.mem_nhds hθ₀
  have htend0 : Tendsto (fun k : ℕ ↦ (r₀⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr₀_gt)
  obtain ⟨k, hk⟩ :=
    (htend0.eventually (gt_mem_nhds (by positivity : 0 < (ε / 3) * (r₀ - 1)))).exists
  have htail_bound : 1 / (r₀ ^ k * (r₀ - 1)) < ε / 3 := by
    rw [one_div, mul_inv, ← inv_pow]
    exact (div_lt_iff₀ (sub_pos.mpr hr₀_gt)).mpr hk
  have hk_cont : ContinuousAt (fun θ ↦ approx θ k) θ₀ :=
    (happrox_cont k).continuousAt (isOpen_Ioo.mem_nhds hθ₀)
  have hU₃ : ∀ᶠ θ in 𝓝 θ₀, dist (approx θ k) (approx θ₀ k) < ε / 3 :=
    hk_cont.tendsto.eventually (Metric.ball_mem_nhds (approx θ₀ k) (by positivity))
  rcases Metric.eventually_nhds_iff.mp (hU₁.and (hU₂.and hU₃)) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun {θ} hθδ ↦ ?_⟩
  rcases hball hθδ with ⟨hrθ, hθ_mem, hdistk⟩
  have hr₀_pos : 0 < r₀ := by linarith
  have htail_θ : dist (approx θ k) (limf θ) < ε / 3 := by
    refine (htail hθ_mem k).trans_lt ?_
    have hden_le : r₀ ^ k * (r₀ - 1) ≤
        (2 * Real.cos (dragonAlpha θ)) ^ k * (2 * Real.cos (dragonAlpha θ) - 1) :=
      mul_le_mul (pow_le_pow_left₀ hr₀_pos.le hrθ.le k) (by linarith) (by linarith)
        (pow_nonneg (by linarith) k)
    exact (div_le_div₀ zero_le_one (Real.abs_sin_le_one _)
      (mul_pos (pow_pos hr₀_pos k) (by linarith)) hden_le).trans_lt htail_bound
  have htail_θ₀ : dist (approx θ₀ k) (limf θ₀) < ε / 3 := by
    refine (htail hθ₀ k).trans_lt ?_
    have hden_le : r₀ ^ k * (r₀ - 1) ≤
        (2 * Real.cos (dragonAlpha θ₀)) ^ k * (2 * Real.cos (dragonAlpha θ₀) - 1) :=
      mul_le_mul (pow_le_pow_left₀ hr₀_pos.le hr₀_lt.le k) (by linarith)
        (by linarith) (pow_nonneg (by linarith) k)
    exact (div_le_div₀ zero_le_one (Real.abs_sin_le_one _)
      (mul_pos (pow_pos hr₀_pos k) (by linarith)) hden_le).trans_lt htail_bound
  calc
    dist (limf θ) (limf θ₀)
        ≤ dist (limf θ) (approx θ k) + dist (approx θ k) (limf θ₀) := dist_triangle _ _ _
    _ ≤ dist (limf θ) (approx θ k) + (dist (approx θ k) (approx θ₀ k) +
          dist (approx θ₀ k) (limf θ₀)) :=
        add_le_add le_rfl (dist_triangle (approx θ k) (approx θ₀ k) (limf θ₀))
    _ = dist (approx θ k) (limf θ) + dist (approx θ k) (approx θ₀ k) +
          dist (approx θ₀ k) (limf θ₀) := by rw [dist_comm (limf θ) (approx θ k)]; ring
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add htail_θ hdistk) htail_θ₀
    _ = ε := by ring

/-- Continuity of $\theta \mapsto x_\theta$ from $(\pi / 3, 5\pi / 3)$ into $\mathcal{C}[0, 1]$. -/
theorem continuousOn_dragonX :
    ContinuousOn dragonX (Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :=
  continuousOn_dragon_limit dragonApproxX dragonX
    (fun k ↦ continuousOn_dyadicPiecewise k (fun θ i ↦ dragonFx θ k i) (continuousOn_dragonFx k))
    fun _ hθ k ↦ dist_dragonApproxX_dragonX_le hθ k

/-- Continuity of $\theta \mapsto y_\theta$ from $(\pi / 3, 5\pi / 3)$ into $\mathcal{C}[0, 1]$. -/
theorem continuousOn_dragonY :
    ContinuousOn dragonY (Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :=
  continuousOn_dragon_limit dragonApproxY dragonY
    (fun k ↦ continuousOn_dyadicPiecewise k (fun θ i ↦ dragonGy θ k i) (continuousOn_dragonGy k))
    fun _ hθ k ↦ dist_dragonApproxY_dragonY_le hθ k

/-- Lemma `\label{allangles}` (norm convergence in $\mathcal{C}[0, 1]$ for $x_{\theta_n}$):
if $\theta_n \to \theta \in (\pi / 3, 5\pi / 3)$, then $x_{\theta_n} \to x_\theta$ in
$\mathcal{C}[0, 1]$. -/
theorem tendsto_dragonX_of_tendsto {θseq : ℕ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (htend : Tendsto θseq atTop (𝓝 θ)) :
    Tendsto (fun n ↦ dragonX (θseq n)) atTop (𝓝 (dragonX θ)) :=
  ((continuousOn_dragonX.continuousAt (isOpen_Ioo.mem_nhds hθ)).tendsto).comp htend

/-- Lemma `\label{allangles}` (norm convergence in $\mathcal{C}[0, 1]$ for $y_{\theta_n}$):
if $\theta_n \to \theta \in (\pi / 3, 5\pi / 3)$, then $y_{\theta_n} \to y_\theta$ in
$\mathcal{C}[0, 1]$. -/
theorem tendsto_dragonY_of_tendsto {θseq : ℕ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (htend : Tendsto θseq atTop (𝓝 θ)) :
    Tendsto (fun n ↦ dragonY (θseq n)) atTop (𝓝 (dragonY θ)) :=
  ((continuousOn_dragonY.continuousAt (isOpen_Ioo.mem_nhds hθ)).tendsto).comp htend

/-- Lemma `\label{allangles}` (uniform convergence on $[0, 1]$ for $x_{\theta_n}$):
if $\theta_n \to \theta \in (\pi / 3, 5\pi / 3)$, then $x_{\theta_n} \to x_\theta$ uniformly on
$[0, 1]$. -/
theorem tendstoUniformly_dragonX_of_tendsto {θseq : ℕ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (htend : Tendsto θseq atTop (𝓝 θ)) :
    TendstoUniformly (fun n (t : I) ↦ dragonX (θseq n) t) (dragonX θ) atTop :=
  tendstoUniformly_of_tendsto_continuousMap (tendsto_dragonX_of_tendsto hθ htend)

/-- Lemma `\label{allangles}` (uniform convergence on $[0, 1]$ for $y_{\theta_n}$):
if $\theta_n \to \theta \in (\pi / 3, 5\pi / 3)$, then $y_{\theta_n} \to y_\theta$ uniformly on
$[0, 1]$. -/
theorem tendstoUniformly_dragonY_of_tendsto {θseq : ℕ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (htend : Tendsto θseq atTop (𝓝 θ)) :
    TendstoUniformly (fun n (t : I) ↦ dragonY (θseq n) t) (dragonY θ) atTop :=
  tendstoUniformly_of_tendsto_continuousMap (tendsto_dragonY_of_tendsto hθ htend)

end AngleContinuity

end Papers.arxiv_2506_05541
