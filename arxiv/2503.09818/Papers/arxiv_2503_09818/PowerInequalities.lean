module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Vector Power Inequalities on Real Inner Product Spaces

For exponents `1 < p ≤ 2`, this module establishes quantitative Hölder-continuity and
first-order Taylor-remainder estimates for the norm-power functional `x ↦ ‖x‖ ^ p` on an
arbitrary real inner product space `E`, together with their combined specialization to finite-
dimensional Euclidean space `EuclideanSpace ℝ (Fin N)`.

## Main declarations

- `Papers.arxiv_2503_09818.abs_norm_rpow_add_sub_le`,
  `Papers.arxiv_2503_09818.exists_norm_rpow_add_sub_le`: explicit-constant (`2 * p`) and
  existential forms of the difference bound
  `|‖x + y‖ ^ p - ‖x + z‖ ^ p| ≤ C * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖`.
- `Papers.arxiv_2503_09818.abs_norm_rpow_linearized_diff_le`,
  `Papers.arxiv_2503_09818.exists_norm_rpow_linearized_diff_le`: explicit-constant (`8 * p`) and
  existential forms of the linearized difference bound
  `|‖x + y‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ - ‖x + z‖ ^ p + p * ‖x‖ ^ (p - 2) * ⟪x, z⟫_ℝ| ≤`
  `C * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖`.
- `Papers.arxiv_2503_09818.abs_norm_rpow_sub_linear_le`,
  `Papers.arxiv_2503_09818.exists_norm_rpow_sub_linear_le`: explicit-constant (`8 * p`) and
  existential forms of the first-order remainder bound
  `|‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ| ≤ C * ‖y‖ ^ p`.
- `Papers.arxiv_2503_09818.norm_rpow_inequalities_euclidean`: combined existential statement of
  all three inequalities on `EuclideanSpace ℝ (Fin N)`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{lemmainequality}`: `Papers.arxiv_2503_09818.norm_rpow_inequalities_euclidean`.
- `\label{first-inequality estimate}`: `Papers.arxiv_2503_09818.abs_norm_rpow_sub_linear_le`,
  `Papers.arxiv_2503_09818.exists_norm_rpow_sub_linear_le`.
- `\label{second inequlity estimate}`:
  `Papers.arxiv_2503_09818.abs_norm_rpow_linearized_diff_le`,
  `Papers.arxiv_2503_09818.exists_norm_rpow_linearized_diff_le`.
- `\label{third inequality estimate}`: `Papers.arxiv_2503_09818.abs_norm_rpow_add_sub_le`,
  `Papers.arxiv_2503_09818.exists_norm_rpow_add_sub_le`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2503_09818

private lemma max_rpow_le_add_rpow {q a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (max a b) ^ q ≤ a ^ q + b ^ q := by
  rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.rpow_nonneg hb q]
  · linarith [Real.rpow_nonneg ha q]

private lemma abs_rpow_sub_rpow_le {p a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ p - b ^ p| ≤ p * (a ^ (p - 1) + b ^ (p - 1)) * |a - b| := by
  let s : Set ℝ := Set.Icc 0 (max a b)
  have hs : Convex ℝ s := convex_Icc 0 (max a b)
  have ha_mem : a ∈ s := ⟨ha, le_max_left a b⟩
  have hb_mem : b ∈ s := ⟨hb, le_max_right a b⟩
  have hderiv : ∀ t ∈ s, HasDerivWithinAt (fun r : ℝ ↦ r ^ p) (p * t ^ (p - 1)) s t := fun t _ ↦
    (Real.hasDerivAt_rpow_const (Or.inr hp.le)).hasDerivWithinAt
  have hbound : ∀ t ∈ s, ‖p * t ^ (p - 1)‖ ≤ p * (max a b) ^ (p - 1) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht.2 (by linarith)) (by positivity)
  have hmvt : |a ^ p - b ^ p| ≤ p * (max a b) ^ (p - 1) * |a - b| := by
    simpa only [Real.norm_eq_abs] using
      hs.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hb_mem ha_mem
  have hmax : (max a b) ^ (p - 1) ≤ a ^ (p - 1) + b ^ (p - 1) :=
    max_rpow_le_add_rpow ha hb
  calc |a ^ p - b ^ p|
      ≤ p * (max a b) ^ (p - 1) * |a - b| := hmvt
    _ ≤ p * (a ^ (p - 1) + b ^ (p - 1)) * |a - b| := by
        gcongr

private lemma abs_rpow_sub_two_sub_le {p m a b : ℝ} (hp_hi : p ≤ 2) (hm : 0 < m)
    (ha : m ≤ a) (hb : m ≤ b) :
    |a ^ (p - 2) - b ^ (p - 2)| ≤ (2 - p) * m ^ (p - 3) * |a - b| := by
  have hs : Convex ℝ (Set.Ici m) := convex_Ici m
  have hderiv : ∀ t ∈ Set.Ici m,
      HasDerivWithinAt (fun s : ℝ ↦ s ^ (p - 2)) ((p - 2) * t ^ (p - 2 - 1)) (Set.Ici m) t := by
    intro t ht
    have ht_pos : 0 < t := hm.trans_le ht
    exact (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ici m, ‖(p - 2) * t ^ (p - 2 - 1)‖ ≤ (2 - p) * m ^ (p - 3) := by
    intro t ht
    have ht_pos : 0 < t := hm.trans_le ht
    have hpow : t ^ (p - 2 - 1) ≤ m ^ (p - 2 - 1) :=
      Real.rpow_le_rpow_of_nonpos hm ht (by linarith)
    have hsub : p - 2 - 1 = p - 3 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (by linarith), neg_sub,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    calc (2 - p) * t ^ (p - 2 - 1)
        ≤ (2 - p) * m ^ (p - 2 - 1) := mul_le_mul_of_nonneg_left hpow (by linarith)
      _ = (2 - p) * m ^ (p - 3) := by rw [hsub]
  simpa only [Real.norm_eq_abs] using
    hs.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hb ha

section NormedAddCommGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- For `1 < p ≤ 2` and any elements `x, y, z` in a normed additive commutative group `E`,
`|‖x + y‖ ^ p - ‖x + z‖ ^ p|` is bounded above by
`(2 * p) * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖`. -/
theorem abs_norm_rpow_add_sub_le {p : ℝ} (hp_lo : 1 < p) (hp_hi : p ≤ 2) (x y z : E) :
    |‖x + y‖ ^ p - ‖x + z‖ ^ p| ≤
      (2 * p) * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖ := by
  have hxy : ‖x + y‖ ^ (p - 1) ≤ ‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) := by
    calc ‖x + y‖ ^ (p - 1)
        ≤ (‖x‖ + ‖y‖) ^ (p - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x y) (by linarith)
      _ ≤ ‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) :=
          Real.rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg y) (by linarith) (by linarith)
  have hxz : ‖x + z‖ ^ (p - 1) ≤ ‖x‖ ^ (p - 1) + ‖z‖ ^ (p - 1) := by
    calc ‖x + z‖ ^ (p - 1)
        ≤ (‖x‖ + ‖z‖) ^ (p - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x z) (by linarith)
      _ ≤ ‖x‖ ^ (p - 1) + ‖z‖ ^ (p - 1) :=
          Real.rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg z) (by linarith) (by linarith)
  have hsum :
      ‖x + y‖ ^ (p - 1) + ‖x + z‖ ^ (p - 1) ≤
        2 * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) := by
    have hy0 : 0 ≤ ‖y‖ ^ (p - 1) := by positivity
    have hz0 : 0 ≤ ‖z‖ ^ (p - 1) := by positivity
    linarith
  have hnorm_diff : |‖x + y‖ - ‖x + z‖| ≤ ‖y - z‖ := by
    have hsub : (x + y) - (x + z) = y - z := by abel
    simpa only [hsub] using abs_norm_sub_norm_le (x + y) (x + z)
  calc |‖x + y‖ ^ p - ‖x + z‖ ^ p|
      ≤ p * (‖x + y‖ ^ (p - 1) + ‖x + z‖ ^ (p - 1)) * |‖x + y‖ - ‖x + z‖| :=
        abs_rpow_sub_rpow_le hp_lo (norm_nonneg _) (norm_nonneg _)
    _ ≤ p * (2 * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1))) * ‖y - z‖ := by
        gcongr
    _ = (2 * p) * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖ := by ring

/-- For `1 < p ≤ 2`, there exists a positive constant `C` such that for all `x, y, z` in a normed
additive commutative group `E`,
`|‖x + y‖ ^ p - ‖x + z‖ ^ p| ≤ C * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖`. -/
theorem exists_norm_rpow_add_sub_le {p : ℝ} (hp_lo : 1 < p) (hp_hi : p ≤ 2) :
    ∃ C > 0, ∀ x y z : E,
      |‖x + y‖ ^ p - ‖x + z‖ ^ p| ≤
        C * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖ := by
  refine ⟨2 * p, by linarith, ?_⟩
  intro x y z
  exact abs_norm_rpow_add_sub_le hp_lo hp_hi x y z

end NormedAddCommGroup

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma abs_rpow_sub_two_mul_inner_le {p : ℝ} (x v : E) :
    |‖x‖ ^ (p - 2) * ⟪x, v⟫_ℝ| ≤ ‖x‖ ^ (p - 1) * ‖v‖ := by
  by_cases hx : x = 0
  · subst hx
    simp only [inner_zero_left, mul_zero, abs_zero]
    positivity
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    calc ‖x‖ ^ (p - 2) * |⟪x, v⟫_ℝ|
        ≤ ‖x‖ ^ (p - 2) * (‖x‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (by positivity)
      _ = (‖x‖ ^ (p - 2) * ‖x‖) * ‖v‖ := by ring
      _ = ‖x‖ ^ (p - 2 + 1) * ‖v‖ := by rw [← Real.rpow_add_one hx_pos.ne' (p - 2)]
      _ = ‖x‖ ^ (p - 1) * ‖v‖ := by ring_nf

private lemma norm_rpow_sub_two_smul_sub_le {p R : ℝ} (hp_lo : 1 < p) (hp_hi : p ≤ 2)
    (hR : 0 ≤ R) {x w : E} (hw : ‖w‖ ≤ R) (hxR : 2 * R < ‖x‖) :
    ‖‖x + w‖ ^ (p - 2) • (x + w) - ‖x‖ ^ (p - 2) • x‖ ≤ 3 * R ^ (p - 1) := by
  let m : ℝ := ‖x‖ / 2
  have hm : 0 < m := by
    dsimp [m]
    linarith
  have hwm : ‖w‖ ≤ m := by
    dsimp [m]
    linarith
  have hx_ge : m ≤ ‖x‖ := by
    dsimp [m]
    linarith
  have hxw_ge : m ≤ ‖x + w‖ := by
    have htri : ‖x‖ ≤ ‖x + w‖ + ‖w‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x + w) w
    dsimp [m]
    linarith
  have hdecomp :
      ‖x + w‖ ^ (p - 2) • (x + w) - ‖x‖ ^ (p - 2) • x =
        ‖x + w‖ ^ (p - 2) • w + (‖x + w‖ ^ (p - 2) - ‖x‖ ^ (p - 2)) • x := by
    rw [smul_add, sub_smul]
    abel
  have hterm1 : ‖‖x + w‖ ^ (p - 2) • w‖ ≤ m ^ (p - 2) * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm hxw_ge (by linarith))
      (norm_nonneg w)
  have hterm2 : ‖(‖x + w‖ ^ (p - 2) - ‖x‖ ^ (p - 2)) • x‖ ≤ 2 * (m ^ (p - 2) * ‖w‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmvt : |‖x + w‖ ^ (p - 2) - ‖x‖ ^ (p - 2)| ≤ (2 - p) * m ^ (p - 3) * ‖w‖ := by
      have hdiff : |‖x + w‖ - ‖x‖| ≤ ‖w‖ := by
        simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (x + w) x
      calc |‖x + w‖ ^ (p - 2) - ‖x‖ ^ (p - 2)|
          ≤ (2 - p) * m ^ (p - 3) * |‖x + w‖ - ‖x‖| :=
            abs_rpow_sub_two_sub_le hp_hi hm hxw_ge hx_ge
        _ ≤ (2 - p) * m ^ (p - 3) * ‖w‖ :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hxm : ‖x‖ = 2 * m := by
      dsimp [m]
      ring
    have hm_pow : m ^ (p - 3) * m = m ^ (p - 2) := by
      rw [← Real.rpow_add_one hm.ne' (p - 3)]
      ring_nf
    calc |‖x + w‖ ^ (p - 2) - ‖x‖ ^ (p - 2)| * ‖x‖
        ≤ ((2 - p) * m ^ (p - 3) * ‖w‖) * (2 * m) :=
          mul_le_mul_of_nonneg_right hmvt (norm_nonneg x) |>.trans_eq (by rw [hxm])
      _ = 2 * (2 - p) * ((m ^ (p - 3) * m) * ‖w‖) := by ring
      _ = 2 * (2 - p) * (m ^ (p - 2) * ‖w‖) := by rw [hm_pow]
      _ ≤ 2 * (m ^ (p - 2) * ‖w‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hmw : m ^ (p - 2) * ‖w‖ ≤ R ^ (p - 1) := by
    by_cases hw0 : w = 0
    · subst hw0
      simp only [norm_zero, mul_zero]
      exact Real.rpow_nonneg hR (p - 1)
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      calc m ^ (p - 2) * ‖w‖
          ≤ ‖w‖ ^ (p - 2) * ‖w‖ :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hw_pos hwm (by linarith)) hw_pos.le
        _ = ‖w‖ ^ (p - 2 + 1) := by rw [← Real.rpow_add_one hw_pos.ne' (p - 2)]
        _ = ‖w‖ ^ (p - 1) := by ring_nf
        _ ≤ R ^ (p - 1) := Real.rpow_le_rpow hw_pos.le hw (by linarith)
  calc ‖‖x + w‖ ^ (p - 2) • (x + w) - ‖x‖ ^ (p - 2) • x‖
      ≤ ‖‖x + w‖ ^ (p - 2) • w‖ + ‖(‖x + w‖ ^ (p - 2) - ‖x‖ ^ (p - 2)) • x‖ := by
        rw [hdecomp]
        exact norm_add_le _ _
    _ ≤ m ^ (p - 2) * ‖w‖ + 2 * (m ^ (p - 2) * ‖w‖) := add_le_add hterm1 hterm2
    _ = 3 * (m ^ (p - 2) * ‖w‖) := by ring
    _ ≤ 3 * R ^ (p - 1) := mul_le_mul_of_nonneg_left hmw (by norm_num)

/-- For `1 < p ≤ 2` and any vectors `x, y, z` in a real inner product space `E`,
`|‖x + y‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ - ‖x + z‖ ^ p + p * ‖x‖ ^ (p - 2) * ⟪x, z⟫_ℝ|`
is bounded above by `(8 * p) * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖`. -/
theorem abs_norm_rpow_linearized_diff_le {p : ℝ} (hp_lo : 1 < p) (hp_hi : p ≤ 2) (x y z : E) :
    |‖x + y‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ - ‖x + z‖ ^ p +
        p * ‖x‖ ^ (p - 2) * ⟪x, z⟫_ℝ| ≤
      (8 * p) * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖ := by
  let R : ℝ := max ‖y‖ ‖z‖
  have hR_nonneg : 0 ≤ R := le_trans (norm_nonneg y) (le_max_left ‖y‖ ‖z‖)
  have hR_rpow : R ^ (p - 1) ≤ ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1) :=
    max_rpow_le_add_rpow (norm_nonneg y) (norm_nonneg z)
  by_cases hxR : ‖x‖ ≤ 2 * R
  · have hrewrite :
        ‖x + y‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ - ‖x + z‖ ^ p +
            p * ‖x‖ ^ (p - 2) * ⟪x, z⟫_ℝ =
          (‖x + y‖ ^ p - ‖x + z‖ ^ p) - p * (‖x‖ ^ (p - 2) * ⟪x, y - z⟫_ℝ) := by
      rw [inner_sub_right]
      ring
    have hx_rpow : ‖x‖ ^ (p - 1) ≤ 2 * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) := by
      calc ‖x‖ ^ (p - 1)
          ≤ (R + R) ^ (p - 1) := by
            refine Real.rpow_le_rpow (norm_nonneg x) ?_ (by linarith)
            linarith
        _ ≤ R ^ (p - 1) + R ^ (p - 1) :=
            Real.rpow_add_le_add_rpow hR_nonneg hR_nonneg (by linarith) (by linarith)
        _ = 2 * R ^ (p - 1) := by ring
        _ ≤ 2 * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) :=
            mul_le_mul_of_nonneg_left hR_rpow (by norm_num)
    have hlin : |p * (‖x‖ ^ (p - 2) * ⟪x, y - z⟫_ℝ)| ≤ p * ‖x‖ ^ (p - 1) * ‖y - z‖ := by
      rw [abs_mul, abs_of_pos (by linarith)]
      calc p * |‖x‖ ^ (p - 2) * ⟪x, y - z⟫_ℝ|
          ≤ p * (‖x‖ ^ (p - 1) * ‖y - z‖) :=
            mul_le_mul_of_nonneg_left (abs_rpow_sub_two_mul_inner_le x (y - z)) (by linarith)
        _ = p * ‖x‖ ^ (p - 1) * ‖y - z‖ := by ring
    have hthird := abs_norm_rpow_add_sub_le hp_lo hp_hi x y z
    have hcoeff :
        (2 * p) * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) + p * ‖x‖ ^ (p - 1) ≤
          (8 * p) * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) := by
      nlinarith
    calc |‖x + y‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ - ‖x + z‖ ^ p +
            p * ‖x‖ ^ (p - 2) * ⟪x, z⟫_ℝ|
        ≤ |‖x + y‖ ^ p - ‖x + z‖ ^ p| + |p * (‖x‖ ^ (p - 2) * ⟪x, y - z⟫_ℝ)| := by
          rw [hrewrite]
          exact abs_sub _ _
      _ ≤ (2 * p) * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖ +
            p * ‖x‖ ^ (p - 1) * ‖y - z‖ := add_le_add hthird hlin
      _ = ((2 * p) * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) + p * ‖x‖ ^ (p - 1)) *
            ‖y - z‖ := by ring
      _ ≤ (8 * p) * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖ :=
          mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  · push Not at hxR
    let s : Set E := Metric.closedBall 0 R
    have hs : Convex ℝ s := convex_closedBall 0 R
    have hy_mem : y ∈ s := by simp [s, R]
    have hz_mem : z ∈ s := by simp [s, R]
    let f : E → ℝ := fun w ↦ ‖x + w‖ ^ p
    let f' : E → E →L[ℝ] ℝ := fun w ↦ (p * ‖x + w‖ ^ (p - 2)) • innerSL ℝ (x + w)
    let φ : E →L[ℝ] ℝ := (p * ‖x‖ ^ (p - 2)) • innerSL ℝ x
    have hf : ∀ w ∈ s, HasFDerivWithinAt f (f' w) s w := by
      intro w _
      have hcomp := (hasFDerivAt_norm_rpow (x + w) hp_lo).comp w ((hasFDerivAt_id w).const_add x)
      simpa only [f, f', ContinuousLinearMap.comp_id, Function.comp_def] using
        hcomp.hasFDerivWithinAt
    have hbound : ∀ w ∈ s, ‖f' w - φ‖ ≤ (3 * p) * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) := by
      intro w hw_mem
      have hwR : ‖w‖ ≤ R := by simpa [s] using hw_mem
      have hvec : ‖‖x + w‖ ^ (p - 2) • (x + w) - ‖x‖ ^ (p - 2) • x‖ ≤ 3 * R ^ (p - 1) :=
        norm_rpow_sub_two_smul_sub_le hp_lo hp_hi hR_nonneg hwR hxR
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have happly :
          (f' w - φ) v =
            p * ⟪‖x + w‖ ^ (p - 2) • (x + w) - ‖x‖ ^ (p - 2) • x, v⟫_ℝ := by
        simp only [f', φ, sub_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left,
          inner_smul_left, RCLike.conj_to_real]
        ring
      rw [Real.norm_eq_abs, happly, abs_mul, abs_of_pos (by linarith)]
      calc p * |⟪‖x + w‖ ^ (p - 2) • (x + w) - ‖x‖ ^ (p - 2) • x, v⟫_ℝ|
          ≤ p * (‖‖x + w‖ ^ (p - 2) • (x + w) - ‖x‖ ^ (p - 2) • x‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ v) (by linarith)
        _ ≤ p * ((3 * R ^ (p - 1)) * ‖v‖) := by gcongr
        _ ≤ p * ((3 * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1))) * ‖v‖) := by gcongr
        _ = (3 * p) * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖v‖ := by ring
    have hmvt := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' hf hbound hz_mem hy_mem
    have hgoal_eq :
        f y - f z - φ (y - z) =
          ‖x + y‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ - ‖x + z‖ ^ p +
            p * ‖x‖ ^ (p - 2) * ⟪x, z⟫_ℝ := by
      simp only [f, φ, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_right]
      ring
    rw [Real.norm_eq_abs, hgoal_eq] at hmvt
    calc |‖x + y‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ - ‖x + z‖ ^ p +
            p * ‖x‖ ^ (p - 2) * ⟪x, z⟫_ℝ|
        ≤ (3 * p) * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖ := hmvt
      _ ≤ (8 * p) * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- For `1 < p ≤ 2`, there exists a positive constant `C` such that for all `x, y, z` in a real
inner product space `E`,
`|‖x + y‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ - ‖x + z‖ ^ p + p * ‖x‖ ^ (p - 2) * ⟪x, z⟫_ℝ|`
is bounded above by `C * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖`. -/
theorem exists_norm_rpow_linearized_diff_le {p : ℝ} (hp_lo : 1 < p) (hp_hi : p ≤ 2) :
    ∃ C > 0, ∀ x y z : E,
      |‖x + y‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ - ‖x + z‖ ^ p +
          p * ‖x‖ ^ (p - 2) * ⟪x, z⟫_ℝ| ≤
        C * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖ := by
  refine ⟨8 * p, by linarith, ?_⟩
  intro x y z
  exact abs_norm_rpow_linearized_diff_le hp_lo hp_hi x y z

/-- For `1 < p ≤ 2` and any vectors `x, y` in a real inner product space `E`,
`|‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ| ≤ (8 * p) * ‖y‖ ^ p`. -/
theorem abs_norm_rpow_sub_linear_le {p : ℝ} (hp_lo : 1 < p) (hp_hi : p ≤ 2) (x y : E) :
    |‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ| ≤ (8 * p) * ‖y‖ ^ p := by
  have h := abs_norm_rpow_linearized_diff_le hp_lo hp_hi x y 0
  have hz_pow : ‖(0 : E)‖ ^ (p - 1) = 0 := by
    rw [norm_zero, Real.zero_rpow (by linarith)]
  have hy_pow : ‖y‖ ^ (p - 1) * ‖y‖ = ‖y‖ ^ p := by
    rw [← Real.rpow_add_one' (norm_nonneg y) (by linarith)]
    ring_nf
  have hlhs :
      ‖x + y‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ - ‖x + 0‖ ^ p +
          p * ‖x‖ ^ (p - 2) * ⟪x, (0 : E)⟫_ℝ =
        ‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ := by
    simp only [add_zero, inner_zero_right, mul_zero]
    ring
  have hrhs :
      (8 * p) * (‖y‖ ^ (p - 1) + ‖(0 : E)‖ ^ (p - 1)) * ‖y - 0‖ = (8 * p) * ‖y‖ ^ p := by
    rw [hz_pow, add_zero, sub_zero, mul_assoc, hy_pow]
  rwa [hlhs, hrhs] at h

/-- For `1 < p ≤ 2`, there exists a positive constant `C` such that for all `x, y` in a real inner
product space `E`,
`|‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ| ≤ C * ‖y‖ ^ p`. -/
theorem exists_norm_rpow_sub_linear_le {p : ℝ} (hp_lo : 1 < p) (hp_hi : p ≤ 2) :
    ∃ C > 0, ∀ x y : E,
      |‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ| ≤ C * ‖y‖ ^ p := by
  refine ⟨8 * p, by linarith, ?_⟩
  intro x y
  exact abs_norm_rpow_sub_linear_le hp_lo hp_hi x y

end InnerProductSpace

/-- For `1 < p ≤ 2`, there exists a positive constant `C` such that for all
`x, y, z ∈ EuclideanSpace ℝ (Fin N)`, the first-order norm-power remainder estimate, the
linearized norm-power difference estimate, and the norm-power difference estimate hold
simultaneously with constant `C`. -/
theorem norm_rpow_inequalities_euclidean {N : ℕ} {p : ℝ} (hp_lo : 1 < p) (hp_hi : p ≤ 2) :
    ∃ C > 0, ∀ x y z : EuclideanSpace ℝ (Fin N),
      |‖x + y‖ ^ p - ‖x‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ| ≤ C * ‖y‖ ^ p ∧
      |‖x + y‖ ^ p - p * ‖x‖ ^ (p - 2) * ⟪x, y⟫_ℝ - ‖x + z‖ ^ p +
          p * ‖x‖ ^ (p - 2) * ⟪x, z⟫_ℝ| ≤
        C * (‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖ ∧
      |‖x + y‖ ^ p - ‖x + z‖ ^ p| ≤
        C * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1) + ‖z‖ ^ (p - 1)) * ‖y - z‖ := by
  refine ⟨8 * p, by linarith, fun x y z ↦ ⟨?_, ?_, ?_⟩⟩
  · exact abs_norm_rpow_sub_linear_le hp_lo hp_hi x y
  · exact abs_norm_rpow_linearized_diff_le hp_lo hp_hi x y z
  · refine (abs_norm_rpow_add_sub_le hp_lo hp_hi x y z).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Papers.arxiv_2503_09818
