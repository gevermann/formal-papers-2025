module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Danilo Antonio Caprio, "The coordinate functions of the Heighway dragon curve", arXiv:2506.05541
(2025-06-24), https://arxiv.org/abs/2506.05541. Original paper copyright (c) 2025 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2506_05541.AngleWords

/-!
# Segment Projections and Dyadic Piecewise-Linear Interpolation

This module formalizes the horizontal and vertical projections $f_{k,i}, g_{k,i}$ of the stage-$k$
segments of the generalized Heighway dragon curve $\mathcal{D}_{\theta,k}$ together with the
clamped dyadic ramp functions and piecewise-linear interpolation on $[0, 1]$ used in Sections 2
and 3 of Danilo Antonio Caprio, *The coordinate functions of the Heighway dragon curve*
(`arXiv:2506.05541`).

## Main declarations

- **Segment projections**: `Papers.arxiv_2506_05541.dragonFx`,
  `Papers.arxiv_2506_05541.dragonGy`, `Papers.arxiv_2506_05541.dragonFx_pair_sum`,
  `Papers.arxiv_2506_05541.dragonGy_pair_sum`, `Papers.arxiv_2506_05541.sum_dragonFx_eq_one`,
  `Papers.arxiv_2506_05541.sum_dragonGy_eq_zero`,
  `Papers.arxiv_2506_05541.abs_dragonFx_pair_sub_le`,
  `Papers.arxiv_2506_05541.abs_dragonGy_pair_sub_le`,
  `Papers.arxiv_2506_05541.continuousOn_dragonFx`,
  `Papers.arxiv_2506_05541.continuousOn_dragonGy`.
- **Dyadic piecewise-linear interpolation**: `Papers.arxiv_2506_05541.dyadicRamp`,
  `Papers.arxiv_2506_05541.dyadicPiecewise`,
  `Papers.arxiv_2506_05541.dyadicPiecewise_eq_on_Icc`,
  `Papers.arxiv_2506_05541.dyadicPiecewise_dyadic`,
  `Papers.arxiv_2506_05541.abs_dyadicPiecewise_sub_le`.

## Source correspondence

- Section 2, Proposition 1 (lines 170–246, `dragoncurve.tex`): `dragonFx`, `dragonGy`, and
  affine interpolation on $[j / 2^k, (j + 1) / 2^k]$.
- Section 2, Lemma `\label{cauchy}` (lines 250–313): `dragonFx_pair_sum`, `dragonGy_pair_sum`,
  and `abs_dyadicPiecewise_sub_le`.
- Section 3, Lemma `\label{fixedpoint}` (lines 415–441): `dyadicPiecewise_dyadic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_05541

open Filter Set
open scoped Topology

/-! ### Segment Projections `dragonFx` and `dragonGy` -/

section SegmentProjections

/-- Horizontal projection $f_{k,i} = \cos b_{k,i} / (2\cos\alpha)^k$ of the $i$-th segment
(0-based `i : Fin (2 ^ k)`) of the stage-$k$ dragon curve $\mathcal{D}_{\theta,k}$. -/
noncomputable def dragonFx (θ : ℝ) (k : ℕ) (i : Fin (2 ^ k)) : ℝ :=
  Real.cos (dragonAngle (dragonAlpha θ) k i) / (2 * Real.cos (dragonAlpha θ)) ^ k

/-- Vertical projection $g_{k,i} = \sin b_{k,i} / (2\cos\alpha)^k$ of the $i$-th segment
(0-based `i : Fin (2 ^ k)`) of the stage-$k$ dragon curve $\mathcal{D}_{\theta,k}$. -/
noncomputable def dragonGy (θ : ℝ) (k : ℕ) (i : Fin (2 ^ k)) : ℝ :=
  Real.sin (dragonAngle (dragonAlpha θ) k i) / (2 * Real.cos (dragonAlpha θ)) ^ k

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonFx`. -/
theorem dragonFx_def (θ : ℝ) (k : ℕ) (i : Fin (2 ^ k)) :
    dragonFx θ k i =
      Real.cos (dragonAngle (dragonAlpha θ) k i) / (2 * Real.cos (dragonAlpha θ)) ^ k :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dragonGy`. -/
theorem dragonGy_def (θ : ℝ) (k : ℕ) (i : Fin (2 ^ k)) :
    dragonGy θ k i =
      Real.sin (dragonAngle (dragonAlpha θ) k i) / (2 * Real.cos (dragonAlpha θ)) ^ k :=
  rfl

/-- At stage $k = 0$, the unique horizontal segment projection equals $1$. -/
@[simp, grind =]
theorem dragonFx_zero (θ : ℝ) (i : Fin (2 ^ 0)) : dragonFx θ 0 i = 1 := by
  simp [dragonFx_def]

/-- At stage $k = 0$, the unique vertical segment projection equals $0$. -/
@[simp, grind =]
theorem dragonGy_zero (θ : ℝ) (i : Fin (2 ^ 0)) : dragonGy θ 0 i = 0 := by
  simp [dragonGy_def]

/-- Reflection symmetry $\theta \mapsto 2\pi - \theta$ leaves `dragonFx` invariant. -/
@[simp, grind =]
theorem dragonFx_two_pi_sub (θ : ℝ) (k : ℕ) (i : Fin (2 ^ k)) :
    dragonFx (2 * Real.pi - θ) k i = dragonFx θ k i := by
  simp [dragonFx_def]

/-- Reflection symmetry $\theta \mapsto 2\pi - \theta$ negates `dragonGy`. -/
@[simp, grind =]
theorem dragonGy_two_pi_sub (θ : ℝ) (k : ℕ) (i : Fin (2 ^ k)) :
    dragonGy (2 * Real.pi - θ) k i = -dragonGy θ k i := by
  simp [dragonGy_def, neg_div]

/-- At the degenerate angle $\theta = \pi$, every horizontal projection equals $2^{-k}$. -/
@[simp, grind =]
theorem dragonFx_pi (k : ℕ) (i : Fin (2 ^ k)) :
    dragonFx Real.pi k i = (2 : ℝ)⁻¹ ^ k := by
  obtain ⟨c, hc⟩ := exists_int_mul_eq_dragonAngle k i
  have hcos : Real.cos (dragonAngle (dragonAlpha Real.pi) k i) = 1 := by
    rw [dragonAlpha_pi, hc 0, mul_zero, Real.cos_zero]
  rw [dragonFx_def, hcos, dragonAlpha_pi, Real.cos_zero, mul_one, one_div, inv_pow]

/-- At the degenerate angle $\theta = \pi$, every vertical projection vanishes. -/
@[simp, grind =]
theorem dragonGy_pi (k : ℕ) (i : Fin (2 ^ k)) : dragonGy Real.pi k i = 0 := by
  obtain ⟨c, hc⟩ := exists_int_mul_eq_dragonAngle k i
  have hsin : Real.sin (dragonAngle (dragonAlpha Real.pi) k i) = 0 := by
    rw [dragonAlpha_pi, hc 0, mul_zero, Real.sin_zero]
  rw [dragonGy_def, hsin, zero_div]

private theorem two_mul_cos_dragonAlpha_ne_zero {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) :
    2 * Real.cos (dragonAlpha θ) ≠ 0 := by
  linarith [one_lt_two_mul_cos_dragonAlpha hθ]

/-- Two-child horizontal projection sum:
$f_{k+1, 2i} + f_{k+1, 2i+1} = f_{k, i}$ for $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem dragonFx_pair_sum {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k : ℕ) (i : Fin (2 ^ k)) :
    dragonFx θ (k + 1) ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ +
      dragonFx θ (k + 1) ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩ =
      dragonFx θ k i := by
  have hcos : Real.cos (dragonAlpha θ) ≠ 0 := (cos_dragonAlpha_pos hθ).ne'
  simp only [dragonFx_def, ← add_div, cos_dragonAngle_pair_sum]
  rw [pow_succ]
  field_simp [hcos]

/-- Two-child vertical projection sum:
$g_{k+1, 2i} + g_{k+1, 2i+1} = g_{k, i}$ for $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem dragonGy_pair_sum {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k : ℕ) (i : Fin (2 ^ k)) :
    dragonGy θ (k + 1) ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ +
      dragonGy θ (k + 1) ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩ =
      dragonGy θ k i := by
  have hcos : Real.cos (dragonAlpha θ) ≠ 0 := (cos_dragonAlpha_pos hθ).ne'
  simp only [dragonGy_def, ← add_div, sin_dragonAngle_pair_sum]
  rw [pow_succ]
  field_simp [hcos]

private theorem sum_fin_two_pow_pair {k : ℕ} (w : Fin (2 ^ (k + 1)) → ℝ) :
    (∑ j : Fin (2 ^ (k + 1)), w j) =
      ∑ i : Fin (2 ^ k),
        (w ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ +
          w ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩) := by
  let e : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by have := p.1.2; have := p.2.2; rw [pow_succ']; omega⟩
      invFun := fun j ↦
        (⟨j.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.2)⟩,
         ⟨j.1 % 2, Nat.mod_lt j.1 two_pos⟩)
      left_inv := fun p ↦ by rcases p with ⟨⟨i, hi⟩, ⟨r, hr⟩⟩; ext <;> dsimp <;> omega
      right_inv := fun j ↦ by rcases j with ⟨j, hj⟩; ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

/-- The sum of all stage-$k$ horizontal segment projections equals $1$. -/
theorem sum_dragonFx_eq_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k : ℕ) : (∑ i : Fin (2 ^ k), dragonFx θ k i) = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_fin_two_pow_pair]; simp_rw [dragonFx_pair_sum hθ]; exact ih

/-- The sum of all stage-$k$ vertical segment projections equals $0$. -/
theorem sum_dragonGy_eq_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k : ℕ) : (∑ i : Fin (2 ^ k), dragonGy θ k i) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_fin_two_pow_pair]; simp_rw [dragonGy_pair_sum hθ]; exact ih

/-- Magnitude bound $|f_{k,i}| \le (2\cos\alpha)^{-k}$ for $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem abs_dragonFx_le {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k : ℕ) (i : Fin (2 ^ k)) :
    |dragonFx θ k i| ≤ 1 / (2 * Real.cos (dragonAlpha θ)) ^ k := by
  have hpos : 0 < (2 * Real.cos (dragonAlpha θ)) ^ k :=
    pow_pos (by linarith [one_lt_two_mul_cos_dragonAlpha hθ]) k
  rw [dragonFx_def, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hpos.le

/-- Magnitude bound $|g_{k,i}| \le (2\cos\alpha)^{-k}$ for $\theta \in (\pi / 3, 5\pi / 3)$. -/
theorem abs_dragonGy_le {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k : ℕ) (i : Fin (2 ^ k)) :
    |dragonGy θ k i| ≤ 1 / (2 * Real.cos (dragonAlpha θ)) ^ k := by
  have hpos : 0 < (2 * Real.cos (dragonAlpha θ)) ^ k :=
    pow_pos (by linarith [one_lt_two_mul_cos_dragonAlpha hθ]) k
  rw [dragonGy_def, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hpos.le

/-- Sharp child-difference bound for horizontal projections:
$|f_{k+1, 2i} - f_{k+1, 2i+1}| \le 2|\sin\alpha| / (2\cos\alpha)^{k+1}$. -/
theorem abs_dragonFx_pair_sub_le {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k : ℕ) (i : Fin (2 ^ k)) :
    |dragonFx θ (k + 1) ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ -
        dragonFx θ (k + 1) ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩| ≤
      2 * |Real.sin (dragonAlpha θ)| / (2 * Real.cos (dragonAlpha θ)) ^ (k + 1) := by
  have hpos : 0 < (2 * Real.cos (dragonAlpha θ)) ^ (k + 1) :=
    pow_pos (by linarith [one_lt_two_mul_cos_dragonAlpha hθ]) (k + 1)
  rw [dragonFx_def, dragonFx_def, ← sub_div, dragonAngle_two_mul, dragonAngle_two_mul_add_one,
    abs_div, abs_of_pos hpos]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have hnum :
      |Real.cos (dragonAngle (dragonAlpha θ) k i +
            if Even i.1 then dragonAlpha θ else -dragonAlpha θ) -
          Real.cos (dragonAngle (dragonAlpha θ) k i -
            if Even i.1 then dragonAlpha θ else -dragonAlpha θ)| =
        2 * |Real.sin (dragonAngle (dragonAlpha θ) k i)| * |Real.sin (dragonAlpha θ)| := by
    split_ifs
    · have htr : Real.cos (dragonAngle (dragonAlpha θ) k i + dragonAlpha θ) -
          Real.cos (dragonAngle (dragonAlpha θ) k i - dragonAlpha θ) =
          -(2 * Real.sin (dragonAngle (dragonAlpha θ) k i) * Real.sin (dragonAlpha θ)) := by
        rw [Real.cos_add, Real.cos_sub]; ring
      rw [htr, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos]
    · have htr : Real.cos (dragonAngle (dragonAlpha θ) k i + -dragonAlpha θ) -
          Real.cos (dragonAngle (dragonAlpha θ) k i - -dragonAlpha θ) =
          2 * Real.sin (dragonAngle (dragonAlpha θ) k i) * Real.sin (dragonAlpha θ) := by
        rw [Real.cos_add, Real.cos_sub, Real.cos_neg, Real.sin_neg]; ring
      rw [htr, abs_mul, abs_mul, abs_of_pos two_pos]
  rw [hnum]
  have hle : 2 * |Real.sin (dragonAngle (dragonAlpha θ) k i)| ≤ 2 * 1 :=
    mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) zero_le_two
  calc
    2 * |Real.sin (dragonAngle (dragonAlpha θ) k i)| * |Real.sin (dragonAlpha θ)|
        ≤ 2 * 1 * |Real.sin (dragonAlpha θ)| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = 2 * |Real.sin (dragonAlpha θ)| := by ring

/-- Sharp child-difference bound for vertical projections:
$|g_{k+1, 2i} - g_{k+1, 2i+1}| \le 2|\sin\alpha| / (2\cos\alpha)^{k+1}$. -/
theorem abs_dragonGy_pair_sub_le {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 3) (5 * Real.pi / 3))
    (k : ℕ) (i : Fin (2 ^ k)) :
    |dragonGy θ (k + 1) ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ -
        dragonGy θ (k + 1) ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩| ≤
      2 * |Real.sin (dragonAlpha θ)| / (2 * Real.cos (dragonAlpha θ)) ^ (k + 1) := by
  have hpos : 0 < (2 * Real.cos (dragonAlpha θ)) ^ (k + 1) :=
    pow_pos (by linarith [one_lt_two_mul_cos_dragonAlpha hθ]) (k + 1)
  rw [dragonGy_def, dragonGy_def, ← sub_div, dragonAngle_two_mul, dragonAngle_two_mul_add_one,
    abs_div, abs_of_pos hpos]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  have hnum :
      |Real.sin (dragonAngle (dragonAlpha θ) k i +
            if Even i.1 then dragonAlpha θ else -dragonAlpha θ) -
          Real.sin (dragonAngle (dragonAlpha θ) k i -
            if Even i.1 then dragonAlpha θ else -dragonAlpha θ)| =
        2 * |Real.cos (dragonAngle (dragonAlpha θ) k i)| * |Real.sin (dragonAlpha θ)| := by
    split_ifs
    · have htr : Real.sin (dragonAngle (dragonAlpha θ) k i + dragonAlpha θ) -
          Real.sin (dragonAngle (dragonAlpha θ) k i - dragonAlpha θ) =
          2 * Real.cos (dragonAngle (dragonAlpha θ) k i) * Real.sin (dragonAlpha θ) := by
        rw [Real.sin_add, Real.sin_sub]; ring
      rw [htr, abs_mul, abs_mul, abs_of_pos two_pos]
    · have htr : Real.sin (dragonAngle (dragonAlpha θ) k i + -dragonAlpha θ) -
          Real.sin (dragonAngle (dragonAlpha θ) k i - -dragonAlpha θ) =
          -(2 * Real.cos (dragonAngle (dragonAlpha θ) k i) * Real.sin (dragonAlpha θ)) := by
        rw [Real.sin_add, Real.sin_sub, Real.cos_neg, Real.sin_neg]; ring
      rw [htr, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos]
  rw [hnum]
  have hle : 2 * |Real.cos (dragonAngle (dragonAlpha θ) k i)| ≤ 2 * 1 :=
    mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) zero_le_two
  calc
    2 * |Real.cos (dragonAngle (dragonAlpha θ) k i)| * |Real.sin (dragonAlpha θ)|
        ≤ 2 * 1 * |Real.sin (dragonAlpha θ)| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = 2 * |Real.sin (dragonAlpha θ)| := by ring

/-- Continuity of $\theta \mapsto f_{k, i}(\theta)$ on $(\pi / 3, 5\pi / 3)$. -/
theorem continuousOn_dragonFx (k : ℕ) (i : Fin (2 ^ k)) :
    ContinuousOn (fun θ ↦ dragonFx θ k i) (Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) := by
  have hfun : (fun θ ↦ dragonFx θ k i) =
      fun θ ↦ Real.cos (dragonAngle (dragonAlpha θ) k i) / (2 * Real.cos (dragonAlpha θ)) ^ k :=
    funext fun θ ↦ dragonFx_def θ k i
  rw [hfun]
  refine ContinuousOn.div ?_ ?_ fun θ hθ ↦ pow_ne_zero k (two_mul_cos_dragonAlpha_ne_zero hθ)
  · exact ((Real.continuous_cos.comp (continuous_dragonAngle k i)).comp
      continuous_dragonAlpha).continuousOn
  · exact ((continuous_const.mul (Real.continuous_cos.comp continuous_dragonAlpha)).pow
      k).continuousOn

/-- Continuity of $\theta \mapsto g_{k, i}(\theta)$ on $(\pi / 3, 5\pi / 3)$. -/
theorem continuousOn_dragonGy (k : ℕ) (i : Fin (2 ^ k)) :
    ContinuousOn (fun θ ↦ dragonGy θ k i) (Set.Ioo (Real.pi / 3) (5 * Real.pi / 3)) := by
  have hfun : (fun θ ↦ dragonGy θ k i) =
      fun θ ↦ Real.sin (dragonAngle (dragonAlpha θ) k i) / (2 * Real.cos (dragonAlpha θ)) ^ k :=
    funext fun θ ↦ dragonGy_def θ k i
  rw [hfun]
  refine ContinuousOn.div ?_ ?_ fun θ hθ ↦ pow_ne_zero k (two_mul_cos_dragonAlpha_ne_zero hθ)
  · exact ((Real.continuous_sin.comp (continuous_dragonAngle k i)).comp
      continuous_dragonAlpha).continuousOn
  · exact ((continuous_const.mul (Real.continuous_cos.comp continuous_dragonAlpha)).pow
      k).continuousOn

end SegmentProjections

/-! ### Dyadic Piecewise-Linear Interpolation `dyadicPiecewise` -/

section DyadicPiecewise

/-- The clamped dyadic ramp function $\tau_{k,i}(t) = \max(0, \min(1, 2^k t - i))$. -/
noncomputable def dyadicRamp (k i : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 ((2 : ℝ) ^ k * t - (i : ℝ)))

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dyadicRamp`. -/
theorem dyadicRamp_def (k i : ℕ) (t : ℝ) :
    dyadicRamp k i t = max 0 (min 1 ((2 : ℝ) ^ k * t - (i : ℝ))) :=
  rfl

/-- Continuity of `Papers.arxiv_2506_05541.dyadicRamp k i`. -/
theorem continuous_dyadicRamp (k i : ℕ) : Continuous (dyadicRamp k i) := by
  have hfun : dyadicRamp k i = fun t ↦ max 0 (min 1 ((2 : ℝ) ^ k * t - (i : ℝ))) :=
    funext (dyadicRamp_def k i)
  rw [hfun]
  fun_prop

/-- `dyadicRamp k i t` always takes values in `[0, 1]`. -/
theorem dyadicRamp_mem_Icc (k i : ℕ) (t : ℝ) : dyadicRamp k i t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [dyadicRamp_def, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `dyadicRamp k i t = 0` whenever $2^k t \le i$. -/
theorem dyadicRamp_eq_zero {k i : ℕ} {t : ℝ} (ht : (2 : ℝ) ^ k * t ≤ (i : ℝ)) :
    dyadicRamp k i t = 0 := by
  rw [dyadicRamp_def]
  exact max_eq_left (min_le_of_right_le (by linarith))

/-- `dyadicRamp k i t = 1` whenever $i + 1 \le 2^k t$. -/
theorem dyadicRamp_eq_one {k i : ℕ} {t : ℝ} (ht : (i : ℝ) + 1 ≤ (2 : ℝ) ^ k * t) :
    dyadicRamp k i t = 1 := by
  rw [dyadicRamp_def, min_eq_left (by linarith)]
  exact max_eq_right zero_le_one

/-- `dyadicRamp k i t = 2^k t - i` when $i \le 2^k t \le i + 1$. -/
theorem dyadicRamp_eq_sub {k i : ℕ} {t : ℝ} (hlo : (i : ℝ) ≤ (2 : ℝ) ^ k * t)
    (hhi : (2 : ℝ) ^ k * t ≤ (i : ℝ) + 1) :
    dyadicRamp k i t = (2 : ℝ) ^ k * t - (i : ℝ) := by
  rw [dyadicRamp_def, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Refinement identity for dyadic ramps:
$\tau_{k,i}(t) = (\tau_{k+1, 2i}(t) + \tau_{k+1, 2i+1}(t)) / 2$ for all $t \in \mathbb{R}$. -/
theorem dyadicRamp_eq_avg_succ (k i : ℕ) (t : ℝ) :
    dyadicRamp k i t = (dyadicRamp (k + 1) (2 * i) t + dyadicRamp (k + 1) (2 * i + 1) t) / 2 := by
  let u : ℝ := (2 : ℝ) ^ k * t - (i : ℝ)
  have h2u : (2 : ℝ) ^ (k + 1) * t - ((2 * i : ℕ) : ℝ) = 2 * u := by
    dsimp [u]; rw [pow_succ']; push_cast; ring
  have h2u1 : (2 : ℝ) ^ (k + 1) * t - ((2 * i + 1 : ℕ) : ℝ) = 2 * u - 1 := by
    dsimp [u]; rw [pow_succ']; push_cast; ring
  rw [dyadicRamp_def, dyadicRamp_def, dyadicRamp_def]
  change max 0 (min 1 u) = _
  rw [h2u, h2u1]
  rcases le_total u 0 with hu0 | hu0
  · rw [min_eq_right (by linarith), max_eq_left hu0, min_eq_right (by linarith),
      max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rcases le_total u (1 / 2) with hu12 | hu12
    · rw [min_eq_right (by linarith), max_eq_right hu0, min_eq_right (by linarith),
        max_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rcases le_total u 1 with hu1 | hu1
      · rw [min_eq_right hu1, max_eq_right hu0, min_eq_left (by linarith),
          max_eq_right zero_le_one, min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rw [min_eq_left hu1, max_eq_right zero_le_one, min_eq_left (by linarith),
          max_eq_right zero_le_one, min_eq_left (by linarith), max_eq_right zero_le_one]
        ring

/-- Dyadic piecewise-linear interpolation of step increments `v : Fin (2 ^ k) → ℝ` on $[0, 1]$:
$\sum_{i < 2^k} v_i \tau_{k,i}(t)$. -/
noncomputable def dyadicPiecewise {k : ℕ} (v : Fin (2 ^ k) → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (2 ^ k), v i * dyadicRamp k i.1 t

/-- Definitional unfolding of `Papers.arxiv_2506_05541.dyadicPiecewise`. -/
theorem dyadicPiecewise_def {k : ℕ} (v : Fin (2 ^ k) → ℝ) (t : ℝ) :
    dyadicPiecewise v t = ∑ i : Fin (2 ^ k), v i * dyadicRamp k i.1 t :=
  rfl

/-- Continuity of `Papers.arxiv_2506_05541.dyadicPiecewise v`. -/
theorem continuous_dyadicPiecewise {k : ℕ} (v : Fin (2 ^ k) → ℝ) :
    Continuous (dyadicPiecewise v) := by
  have hfun : dyadicPiecewise v = fun t ↦ ∑ i : Fin (2 ^ k), v i * dyadicRamp k i.1 t :=
    funext (dyadicPiecewise_def v)
  rw [hfun]
  have hc : ∀ i : Fin (2 ^ k), Continuous (fun t ↦ v i * dyadicRamp k i.1 t) := fun i ↦
    continuous_const.mul (continuous_dyadicRamp k i.1)
  fun_prop

/-- On the $j$-th closed dyadic subinterval $[j / 2^k, (j + 1) / 2^k]$, `dyadicPiecewise v t`
equals the affine expression $2^k v_j (t - j / 2^k) + \sum_{i < j} v_i$. -/
theorem dyadicPiecewise_eq_on_Icc {k : ℕ} (v : Fin (2 ^ k) → ℝ) (j : Fin (2 ^ k)) {t : ℝ}
    (ht : t ∈ Set.Icc ((j.1 : ℝ) / 2 ^ k) (((j.1 : ℝ) + 1) / 2 ^ k)) :
    dyadicPiecewise v t =
      (2 : ℝ) ^ k * v j * (t - (j.1 : ℝ) / 2 ^ k) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j.1), v i := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlo : (j.1 : ℝ) ≤ (2 : ℝ) ^ k * t := by
    have := ht.1; rw [div_le_iff₀ hpow] at this; linarith
  have hhi : (2 : ℝ) ^ k * t ≤ (j.1 : ℝ) + 1 := by
    have := ht.2; rw [le_div_iff₀ hpow] at this; linarith
  rw [dyadicPiecewise_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 ^ k) ↦ i.1 < j.1)]
  have hlt : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j.1),
      v i * dyadicRamp k i.1 t =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j.1), v i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij_real : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hi).2
    rw [dyadicRamp_eq_one (hij_real.trans hlo), mul_one]
  have hge : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ ¬ i.1 < j.1),
      v i * dyadicRamp k i.1 t =
      (2 : ℝ) ^ k * v j * (t - (j.1 : ℝ) / 2 ^ k) := by
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ ¬ i.1 < j.1) := by simp
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hrest : ∑ i ∈ (Finset.univ.filter (fun i : Fin (2 ^ k) ↦ ¬ i.1 < j.1)).erase j,
        v i * dyadicRamp k i.1 t = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_erase, Finset.mem_filter] at hi
      have hji : j.1 < i.1 := by
        rcases lt_trichotomy i.1 j.1 with h1 | h1 | h1
        · exact (hi.2.2 h1).elim
        · exact (hi.1 (Fin.ext h1)).elim
        · exact h1
      have hji_real : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hji
      rw [dyadicRamp_eq_zero (hhi.trans hji_real), mul_zero]
    rw [hrest, add_zero, dyadicRamp_eq_sub hlo hhi]
    field_simp [hpow.ne']
  rw [hlt, hge, add_comm]

/-- Evaluation of `dyadicPiecewise v` at any dyadic grid point $j / 2^k$. -/
theorem dyadicPiecewise_dyadic {k : ℕ} (v : Fin (2 ^ k) → ℝ) (j : ℕ) :
    dyadicPiecewise v ((j : ℝ) / 2 ^ k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j), v i := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [dyadicPiecewise_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 ^ k) ↦ i.1 < j)]
  have hlt : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j),
      v i * dyadicRamp k i.1 ((j : ℝ) / 2 ^ k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.1 < j), v i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij_real : (i.1 : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hi).2
    rw [dyadicRamp_eq_one (by rwa [mul_div_cancel₀ _ hpow.ne']), mul_one]
  have hge : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ ¬ i.1 < j),
      v i * dyadicRamp k i.1 ((j : ℝ) / 2 ^ k) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij_real : (j : ℝ) ≤ (i.1 : ℝ) := by
      exact_mod_cast Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
    rw [dyadicRamp_eq_zero (by rwa [mul_div_cancel₀ _ hpow.ne']), mul_zero]
  rw [hlt, hge, add_zero]

/-- At $t = 0$, `dyadicPiecewise v 0 = 0`. -/
@[simp]
theorem dyadicPiecewise_zero {k : ℕ} (v : Fin (2 ^ k) → ℝ) : dyadicPiecewise v 0 = 0 := by
  simpa using dyadicPiecewise_dyadic v 0

/-- At $t = 1$, `dyadicPiecewise v 1 = ∑ i, v i`. -/
@[simp]
theorem dyadicPiecewise_one {k : ℕ} (v : Fin (2 ^ k) → ℝ) :
    dyadicPiecewise v 1 = ∑ i : Fin (2 ^ k), v i := by
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  have h := dyadicPiecewise_dyadic v (2 ^ k)
  have hone : ((2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k = 1 := by push_cast; exact div_self hpow
  rw [hone] at h
  rw [h]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp

private lemma hat_nonneg (k i : ℕ) (t : ℝ) :
    0 ≤ dyadicRamp (k + 1) (2 * i) t - dyadicRamp (k + 1) (2 * i + 1) t := by
  rw [dyadicRamp_def, dyadicRamp_def]
  have hle : (2 : ℝ) ^ (k + 1) * t - ((2 * i + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (k + 1) * t - ((2 * i : ℕ) : ℝ) := by push_cast; linarith
  exact sub_nonneg.mpr (max_le_max_left 0 (min_le_min_left 1 hle))

private lemma sum_hat_le_one (k : ℕ) (t : ℝ) :
    ∑ i : Fin (2 ^ k), |dyadicRamp (k + 1) (2 * i.1) t - dyadicRamp (k + 1) (2 * i.1 + 1) t| ≤
      1 := by
  have hrew : ∀ i : Fin (2 ^ k),
      |dyadicRamp (k + 1) (2 * i.1) t - dyadicRamp (k + 1) (2 * i.1 + 1) t| =
        dyadicRamp (k + 1) (2 * i.1) t - dyadicRamp (k + 1) (2 * i.1 + 1) t := fun i ↦
    abs_of_nonneg (hat_nonneg k i.1 t)
  simp_rw [hrew]
  by_cases hex : ∃ j : Fin (2 ^ k), (j.1 : ℝ) < (2 : ℝ) ^ k * t ∧ (2 : ℝ) ^ k * t < (j.1 : ℝ) + 1
  · rcases hex with ⟨j, hj_lo, hj_hi⟩
    rw [Finset.sum_eq_single j]
    · have h1 := (dyadicRamp_mem_Icc (k + 1) (2 * j.1) t).2
      have h0 := (dyadicRamp_mem_Icc (k + 1) (2 * j.1 + 1) t).1
      linarith
    · intro i _ hij
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hij_real : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
        have hmul : ((2 * i.1 + 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) * t := by
          rw [pow_succ']; push_cast; linarith
        have hmul0 : ((2 * i.1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) * t := by
          push_cast at hmul ⊢; linarith
        rw [dyadicRamp_eq_one hmul0, dyadicRamp_eq_one hmul, sub_self]
      · exact (hij (Fin.ext heq)).elim
      · have hji_real : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
        have hmul0 : (2 : ℝ) ^ (k + 1) * t ≤ ((2 * i.1 : ℕ) : ℝ) := by
          rw [pow_succ']; push_cast; linarith
        have hmul1 : (2 : ℝ) ^ (k + 1) * t ≤ ((2 * i.1 + 1 : ℕ) : ℝ) := by
          push_cast at hmul0 ⊢; linarith
        rw [dyadicRamp_eq_zero hmul0, dyadicRamp_eq_zero hmul1, sub_self]
    · intro hj; simp at hj
  · push Not at hex
    have hzero : ∀ i : Fin (2 ^ k),
        dyadicRamp (k + 1) (2 * i.1) t - dyadicRamp (k + 1) (2 * i.1 + 1) t = 0 := by
      intro i
      rcases le_or_gt ((2 : ℝ) ^ k * t) (i.1 : ℝ) with hle | hgt
      · have hmul0 : (2 : ℝ) ^ (k + 1) * t ≤ ((2 * i.1 : ℕ) : ℝ) := by
          rw [pow_succ']; push_cast; linarith
        have hmul1 : (2 : ℝ) ^ (k + 1) * t ≤ ((2 * i.1 + 1 : ℕ) : ℝ) := by
          push_cast at hmul0 ⊢; linarith
        rw [dyadicRamp_eq_zero hmul0, dyadicRamp_eq_zero hmul1, sub_self]
      · have hge : (i.1 : ℝ) + 1 ≤ (2 : ℝ) ^ k * t := hex i hgt
        have hmul1 : ((2 * i.1 + 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) * t := by
          rw [pow_succ']; push_cast; linarith
        have hmul0 : ((2 * i.1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) * t := by
          push_cast at hmul1 ⊢; linarith
        rw [dyadicRamp_eq_one hmul0, dyadicRamp_eq_one hmul1, sub_self]
    simp [hzero]

/-- Faber–Schauder bound between consecutive dyadic piecewise interpolants. -/
theorem abs_dyadicPiecewise_sub_le {k : ℕ} {v : Fin (2 ^ k) → ℝ} {w : Fin (2 ^ (k + 1)) → ℝ}
    (hsum : ∀ i : Fin (2 ^ k),
      w ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ +
        w ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩ = v i)
    {B : ℝ} (hB : 0 ≤ B)
    (hdiff : ∀ i : Fin (2 ^ k),
      |w ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ -
        w ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩| ≤ B)
    (t : ℝ) :
    |dyadicPiecewise w t - dyadicPiecewise v t| ≤ B / 2 := by
  have heq : dyadicPiecewise w t - dyadicPiecewise v t =
      ∑ i : Fin (2 ^ k),
        ((w ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ -
            w ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩) / 2) *
          (dyadicRamp (k + 1) (2 * i.1) t - dyadicRamp (k + 1) (2 * i.1 + 1) t) := by
    rw [dyadicPiecewise_def, dyadicPiecewise_def, sum_fin_two_pow_pair, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [← hsum i, dyadicRamp_eq_avg_succ k i.1 t]
    ring
  rw [heq]
  calc
    |∑ i : Fin (2 ^ k),
        ((w ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ -
            w ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩) / 2) *
          (dyadicRamp (k + 1) (2 * i.1) t - dyadicRamp (k + 1) (2 * i.1 + 1) t)|
        ≤ ∑ i : Fin (2 ^ k),
            |((w ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ -
                w ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩) / 2) *
              (dyadicRamp (k + 1) (2 * i.1) t - dyadicRamp (k + 1) (2 * i.1 + 1) t)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (2 ^ k),
          (|w ⟨2 * i.1, by have := i.2; rw [pow_succ']; omega⟩ -
              w ⟨2 * i.1 + 1, by have := i.2; rw [pow_succ']; omega⟩| / 2) *
            |dyadicRamp (k + 1) (2 * i.1) t - dyadicRamp (k + 1) (2 * i.1 + 1) t| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    _ ≤ ∑ i : Fin (2 ^ k),
          (B / 2) * |dyadicRamp (k + 1) (2 * i.1) t - dyadicRamp (k + 1) (2 * i.1 + 1) t| :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hdiff i) zero_le_two) (abs_nonneg _)
    _ = (B / 2) * ∑ i : Fin (2 ^ k),
          |dyadicRamp (k + 1) (2 * i.1) t - dyadicRamp (k + 1) (2 * i.1 + 1) t| :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (B / 2) * 1 := mul_le_mul_of_nonneg_left (sum_hat_le_one k t) (by positivity)
    _ = B / 2 := mul_one _

end DyadicPiecewise


end Papers.arxiv_2506_05541
