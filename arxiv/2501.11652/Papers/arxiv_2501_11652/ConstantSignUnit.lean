module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2501_11652.Defs
public import Papers.arxiv_2501_11652.SecondOrderGreen
public import Papers.arxiv_2501_11652.ReflectionGreen
public import Papers.arxiv_2501_11652.PeriodicPiecewise

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2501_11652.ReflectionGreenSign

/-!
# Diagonal Branch and Derivatives of `\overline{H}_{m, M}` for `T ∈ (0, 1]`

Formalization of the first part of Section 5.3 of `arXiv:2501.11652v2`
(`Artigo-reflection-piecewise-periodico-v2.tex`, lines 1541–1745): specialization of
`\overline{H}_{m, M}` to `T ∈ (0, 1]`, Remark 5.16 jump formulas (preceding
Figure `\label{salto}`), `t`-derivative and diagonal branch `\overline{q}(s) =
\overline{H}_{m, M}(s^-, s)`, and Proposition 5.17. Verified
under standard Lean axioms.

## Formalization Notes and boundary notes

- Remark 5.16 (line 1574, preceding Figure `\label{salto}`): prints
  `\overline{H}_{m,M}(0, 0^+) - \overline{H}_{m,M}(0, 0^-) = m / (m + M)`, whereas the jump is
  `-(m / (m + M))` (`salto_remark_sign_discrepancy`).
- Lines 1666–1667 / 1798: `\overline{q}''(s)` is printed as `-m^2 (3 \overline{G}_m(s^-, s) +
  \overline{H}_{m, M}(s^-, s))`, omitting `-2 m^2` from `\overline{H}_{m, M}((-s)^+, -s) =
  \overline{q}(s) + 1` (`qBar_secondDeriv_discrepancy`).
- Proposition 5.17(4) (`\label{carq}`, lines 1677, 1717–1739): prints `\overline{q}'(T) =
  \overline{q}'(-T)`, whereas `\overline{q}'(-T^+) - \overline{q}'(T^-) = 2 m`
  (`carq_part4_discrepancy`).
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_11652

public section

private lemma mem_Icc_zero {T : ℝ} (hT : 0 < T) : (0 : ℝ) ∈ Icc (-T) T :=
  ⟨by linarith, hT.le⟩

private lemma sin_neg_of_Ioo_neg {x : ℝ} (hx1 : -(Real.pi / 4) < x) (hx2 : x < 0) :
    Real.sin x < 0 := by
  rw [← neg_pos, ← Real.sin_neg]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

private lemma nonEigenvalue_of_mem_Ioo {T m : ℝ} (hT : 0 < T)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0) :
    ∀ k : ℤ, m ≠ k * Real.pi / T := by
  refine (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mpr ⟨hm, ?_⟩
  rcases lt_or_gt_of_ne hm with hm0 | hm0
  · exact (sin_neg_of_Ioo_neg hmT.1 (mul_neg_of_neg_of_pos hm0 hT)).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos hm0 hT)
      (by linarith [hmT.2, Real.pi_pos])).ne'

private lemma continuousAt_reflGreen_snd_ne (T m t s : ℝ) (hne : s ≠ t) :
    ContinuousAt (reflGreen T m t) s := by
  rcases lt_or_gt_of_ne hne with hst | hts
  · exact ((continuous_reflGreenLower T m).comp (continuous_const.prodMk continuous_id)
      ).continuousAt.congr (Eventually.mono (Iio_mem_nhds hst) fun _ hy ↦
        (reflGreen_of_lt hy).symm)
  · exact ((continuous_reflGreenUpper T m).comp (continuous_const.prodMk continuous_id)
      ).continuousAt.congr (Eventually.mono (Ioi_mem_nhds hts) fun _ (hy : t < _) ↦
        (reflGreen_of_le hy.le).symm)

/-! ### 1. Determinant, explicit formula `\label{exparti2}`, and jumps -/

/-- Determinant of `pieceMatrix` for `reflGreen` when `0 < T ≤ 1` and
`∀ k : ℤ, m ≠ k * π / T`: `(pieceMatrix T M (reflGreen T m)).det = (m + M) / m`. -/
theorem det_pieceMatrix_reflGreen_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) :
    (pieceMatrix T M (reflGreen T m)).det = (m + M) / m := by
  have ⟨hm_ne, _⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  rw [det_pieceMatrix_of_le_one hT hT1, integral_reflGreen_eq_inv hT hm (mem_Icc_zero hT)]
  field_simp [hm_ne]

/-- Invertibility criterion for `pieceMatrix T M (reflGreen T m)` when `0 < T ≤ 1`:
`IsUnit (pieceMatrix T M (reflGreen T m)).det ↔ m + M ≠ 0`. -/
theorem isUnit_det_pieceMatrix_reflGreen_iff_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) :
    IsUnit (pieceMatrix T M (reflGreen T m)).det ↔ m + M ≠ 0 := by
  have ⟨hm_ne, _⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  rw [isUnit_iff_ne_zero, det_pieceMatrix_reflGreen_of_le_one hT hT1 hm]
  exact div_ne_zero_iff.trans (and_iff_left hm_ne)

/-- Explicit Green's kernel `\overline{H}_{m, M}` for `T ∈ (0, 1]`:
`\overline{H}_{m, M}(t, s) = \overline{G}_m(t, s) - (M / (m + M)) \overline{G}_m(0, s)`
for `t ∈ [-T, T]` and `s ∈ ℝ`. -/
theorem reflPieceGreen_of_le_one {T m M t s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (ht : t ∈ Icc (-T) T) :
    reflPieceGreen T m M t s =
      reflGreen T m t s - (M / (m + M)) * reflGreen T m 0 s := by
  have ⟨hm_ne, _⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hI0 := integral_reflGreen_eq_inv hT hm (mem_Icc_zero hT)
  have hIt := integral_reflGreen_eq_inv hT hm ht
  have hdenom : 1 + M * ∫ r in (-T)..T, reflGreen T m 0 r ≠ 0 := by
    rw [hI0]; field_simp [hm_ne]; exact div_ne_zero hmM hm_ne
  rw [reflPieceGreen_def, combinedKernel_of_le_one hT hT1 (reflGreen T m) hdenom t s, hI0, hIt]
  field_simp [hm_ne, hmM]

/-- Jump of `s ↦ reflPieceGreen T m M t s` at `t ∈ [-T, T] \ {0}` when `0 < T ≤ 1`:
`\overline{H}_{m, M}(t, t^-) - \overline{H}_{m, M}(t, t^+) = 1`. -/
theorem tendsto_reflPieceGreen_snd_jump_of_ne_zero {T m M t : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (ht : t ∈ Icc (-T) T) (ht0 : t ≠ 0) :
    ∃ Lminus Lplus : ℝ, Tendsto (reflPieceGreen T m M t) (𝓝[<] t) (𝓝 Lminus) ∧
      Tendsto (reflPieceGreen T m M t) (𝓝[>] t) (𝓝 Lplus) ∧ Lminus - Lplus = 1 := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hcL := (continuousAt_reflGreen_snd_ne T m 0 t ht0).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio t))
  have hcR := (continuousAt_reflGreen_snd_ne T m 0 t ht0).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi t))
  refine ⟨_, _, ((tendsto_reflGreen_snd_left T m t).sub
      ((tendsto_const_nhds (x := M / (m + M))).mul hcL)).congr
      (fun s ↦ (reflPieceGreen_of_le_one hT hT1 hm hmM ht).symm),
    ((tendsto_reflGreen_snd_right T m t).sub
      ((tendsto_const_nhds (x := M / (m + M))).mul hcR)).congr
      (fun s ↦ (reflPieceGreen_of_le_one hT hT1 hm hmM ht).symm), ?_⟩
  linear_combination reflGreenLower_sub_reflGreenUpper_diag hsin t

/-- Left lateral limit at `t = 0`:
`s ↦ reflPieceGreen T m M 0 s` tends to `(m / (m + M)) * reflGreenLower T m 0 0` as `s → 0⁻`. -/
theorem tendsto_reflPieceGreen_snd_zero_left {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    Tendsto (reflPieceGreen T m M 0) (𝓝[<] 0)
      (𝓝 ((m / (m + M)) * reflGreenLower T m 0 0)) := by
  refine ((tendsto_reflGreen_snd_left T m 0).const_mul (m / (m + M))).congr fun s ↦ ?_
  rw [reflPieceGreen_of_le_one hT hT1 hm hmM (mem_Icc_zero hT)]; field_simp [hmM]; ring

/-- Right lateral limit at `t = 0`:
`s ↦ reflPieceGreen T m M 0 s` tends to `(m / (m + M)) * reflGreenUpper T m 0 0` as `s → 0⁺`. -/
theorem tendsto_reflPieceGreen_snd_zero_right {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    Tendsto (reflPieceGreen T m M 0) (𝓝[>] 0)
      (𝓝 ((m / (m + M)) * reflGreenUpper T m 0 0)) := by
  refine ((tendsto_reflGreen_snd_right T m 0).const_mul (m / (m + M))).congr fun s ↦ ?_
  rw [reflPieceGreen_of_le_one hT hT1 hm hmM (mem_Icc_zero hT)]; field_simp [hmM]; ring

/-- Jump at `t = 0`: `L0⁻ - L0⁺ = m / (m + M)` and `L0⁺ - L0⁻ = -(m / (m + M))`. -/
theorem tendsto_reflPieceGreen_snd_jump_zero {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    ∃ Lminus Lplus : ℝ, Tendsto (reflPieceGreen T m M 0) (𝓝[<] 0) (𝓝 Lminus) ∧
      Tendsto (reflPieceGreen T m M 0) (𝓝[>] 0) (𝓝 Lplus) ∧
      Lminus - Lplus = m / (m + M) ∧ Lplus - Lminus = -(m / (m + M)) := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hdiag := reflGreenLower_sub_reflGreenUpper_diag hsin 0
  refine ⟨_, _, tendsto_reflPieceGreen_snd_zero_left hT hT1 hm hmM,
    tendsto_reflPieceGreen_snd_zero_right hT hT1 hm hmM,
    by rw [← mul_sub, hdiag, mul_one], by rw [← mul_sub]; linear_combination -m / (m + M) * hdiag⟩

/-- Counterexample at `T = 1, m = 1, M = 1` showing that the right-minus-left limit at `(0, 0)`
is `-1 / 2` rather than `+m / (m + M) = 1 / 2`. -/
theorem salto_remark_sign_discrepancy :
    ∃ Lminus Lplus : ℝ, Tendsto (reflPieceGreen 1 1 1 0) (𝓝[<] 0) (𝓝 Lminus) ∧
      Tendsto (reflPieceGreen 1 1 1 0) (𝓝[>] 0) (𝓝 Lplus) ∧
      Lminus - Lplus = 1 / 2 ∧ Lplus - Lminus = -(1 / 2) ∧
      Lplus - Lminus ≠ (1 : ℝ) / (1 + 1) := by
  have hsin : Real.sin (1 * 1) ≠ 0 := by
    rw [mul_one]
    exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])).ne'
  have hm := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero zero_lt_one).mpr ⟨one_ne_zero, hsin⟩
  obtain ⟨Lminus, Lplus, hL, hR, h1, h2⟩ :=
    tendsto_reflPieceGreen_snd_jump_zero zero_lt_one le_rfl hm (by norm_num : (1 : ℝ) + 1 ≠ 0)
  norm_num at h1 h2; exact ⟨Lminus, Lplus, hL, hR, h1, h2, by linarith⟩

/-! ### 2. Derivative in `t` and minimum at `t = s⁻` (L1593–1613) -/

/-- Derivative of `t ↦ reflPieceGreen T m M t s` on `(-T, T)` when `0 < T ≤ 1`:
`∂_t \overline{H}_{m, M}(t, s) = -m \overline{G}_m(-t, s)` for `t ∈ (-T, T)`, `t ≠ s`, `t ≠ -s`.
-/
theorem hasDerivAt_reflPieceGreen_fst_of_le_one {T m M t s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0)
    (ht : t ∈ Ioo (-T) T) (hne1 : t ≠ s) (hne2 : t ≠ -s) :
    HasDerivAt (fun x ↦ reflPieceGreen T m M x s) (-m * reflGreen T m (-t) s) t := by
  have hd := (hasDerivAt_reflGreen_fst (T := T) (m := m) (t := t) (s := s) hne1.symm
    (fun h ↦ hne2 (by linarith))).sub_const ((M / (m + M)) * reflGreen T m 0 s)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact reflPieceGreen_of_le_one (s := s) hT hT1 hm hmM (Ioo_subset_Icc_self hx)

private lemma strictAntiOn_Icc_of_deriv_neg_except {a b c : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ≠ c → ∃ d < 0, HasDerivAt f d x) :
    StrictAntiOn f (Icc a b) := by
  have hsub : ∀ {u v : ℝ}, a ≤ u → u < v → v ≤ b → c ∉ Ioo u v → f v < f u := by
    intro u v hau huv hvb hnc
    refine (strictAntiOn_of_deriv_neg (convex_Icc u v) (hf.mono (Icc_subset_Icc hau hvb))
      fun x hx ↦ ?_) (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
    rw [interior_Icc] at hx
    obtain ⟨d, hd0, hdx⟩ := hd x ⟨hau.trans_lt hx.1, hx.2.trans_le hvb⟩ fun h ↦ hnc (h ▸ hx)
    rw [hdx.deriv]; exact hd0
  intro x hx y hy hxy
  by_cases hc : c ∈ Ioo x y
  · exact (hsub (hx.1.trans hc.1.le) hc.2 hy.2 fun h ↦ h.1.ne rfl).trans
      (hsub hx.1 hc.1 (hc.2.le.trans hy.2) fun h ↦ h.2.ne rfl)
  · exact hsub hx.1 hxy hy.2 hc

private lemma mul_reflGreen_pos_of_mem_Ioo {T m t s : ℝ} (hT : 0 < T)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0)
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) : 0 < m * reflGreen T m t s := by
  rcases lt_or_gt_of_ne hm with hm0 | hm0
  · exact mul_pos_of_neg_of_neg hm0 (((reflGreen_neg_of_mem_Ioo_neg_pi_div_four_zero hT hmT.1
      (mul_neg_of_neg_of_pos hm0 hT)).2 t ht s hs).2.1)
  · exact mul_pos hm0 (((reflGreen_pos_of_mem_Ioo_zero_pi_div_four hT (mul_pos hm0 hT)
      hmT.2).2 t ht s hs).2)

private lemma reflGreenLower_T_eq_reflGreenUpper_neg_T {T m s : ℝ} (hs : s ∈ Icc (-T) T) :
    reflGreenLower T m T s = reflGreenUpper T m (-T) s := by
  rw [reflGreenLower_def, reflGreenUpper_def, abs_of_nonneg (by linarith [hs.1]),
    show -T + s = -(T - s) by ring, abs_neg, abs_of_nonneg (by linarith [hs.2]),
    show m * (T - (T + s)) = -(m * s) by ring, show m * (T + s - T) = m * s by ring,
    show m * (T - (T - s)) = m * s by ring, show m * (T - s + -T) = -(m * s) by ring,
    Real.cos_neg, Real.sin_neg, sub_neg_eq_add]

/-- Diagonal upper-branch minimum of `\overline{G}_m` on `[-T, T] × [-T, T]` for
`m * T ∈ (-π/4, π/4) \ {0}`: `reflGreenUpper T m s s ≤ reflGreen T m t s`. -/
theorem reflGreenUpper_diag_le_reflGreen {T m t s : ℝ} (hT : 0 < T)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0)
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    reflGreenUpper T m s s ≤ reflGreen T m t s := by
  have hU : StrictAntiOn (fun x ↦ reflGreenUpper T m x s) (Icc (-T) s) :=
    strictAntiOn_Icc_of_deriv_neg_except (c := -s)
      ((continuous_reflGreenUpper T m).comp (continuous_id.prodMk continuous_const)).continuousOn
      fun x hx hne ↦ by
        have hxmem : -x ∈ Icc (-T) T := ⟨by linarith [hx.2, hs.2], by linarith [hx.1]⟩
        refine ⟨-m * reflGreen T m (-x) s,
          by linarith [mul_reflGreen_pos_of_mem_Ioo hT hmT hm hxmem hs], ?_⟩
        exact (hasDerivAt_reflGreen_fst (T := T) (m := m) (t := x) (s := s) hx.2.ne.symm
          fun h ↦ hne (by linarith)).congr_of_eventuallyEq
          (Eventually.mono (Iio_mem_nhds hx.2) fun _ hτ ↦ (reflGreen_of_le hτ.le).symm)
  have hL : StrictAntiOn (fun x ↦ reflGreenLower T m x s) (Icc s T) :=
    strictAntiOn_Icc_of_deriv_neg_except (c := -s)
      ((continuous_reflGreenLower T m).comp (continuous_id.prodMk continuous_const)).continuousOn
      fun x hx hne ↦ by
        have hxmem : -x ∈ Icc (-T) T := ⟨by linarith [hx.2], by linarith [hx.1, hs.1]⟩
        refine ⟨-m * reflGreen T m (-x) s,
          by linarith [mul_reflGreen_pos_of_mem_Ioo hT hmT hm hxmem hs], ?_⟩
        exact (hasDerivAt_reflGreen_fst (T := T) (m := m) (t := x) (s := s) hx.1.ne
          fun h ↦ hne (by linarith)).congr_of_eventuallyEq
          (Eventually.mono (Ioi_mem_nhds hx.1) fun _ hτ ↦ (reflGreen_of_lt hτ).symm)
  rcases le_or_gt t s with hts | hst
  · rw [reflGreen_of_le hts]; exact hU.antitoneOn ⟨ht.1, hts⟩ ⟨hs.1, le_rfl⟩ hts
  · rw [reflGreen_of_lt hst]
    have h1 := hU.antitoneOn (left_mem_Icc.mpr hs.1) ⟨hs.1, le_rfl⟩ hs.1
    rw [← reflGreenLower_T_eq_reflGreenUpper_neg_T hs] at h1
    exact h1.trans (hL.antitoneOn ⟨hst.le, ht.2⟩ (right_mem_Icc.mpr hs.2) ht.2)

/-! ### 3. Diagonal `\overline{q}`, derivatives, Prop `\label{carq}` -/

/-- Diagonal minimum branch `\overline{q}(s) = \overline{H}_{m, M}(s^-, s)`, defined as
`reflPieceGreenUpperAt T m M s`. -/
@[expose] noncomputable def qBar (T m M s : ℝ) : ℝ := reflPieceGreenUpperAt T m M s

/-- Definitional unfolding of `qBar`. -/
theorem qBar_def (T m M s : ℝ) : qBar T m M s = reflPieceGreenUpperAt T m M s := rfl

/-- `qBar T m M s` agrees identically with `reflPieceGreen T m M s s` for `0 ≤ T`. -/
theorem qBar_eq_reflPieceGreen_diag {T : ℝ} (hT : 0 ≤ T) (m M s : ℝ) :
    qBar T m M s = reflPieceGreen T m M s s := by
  rw [qBar_def, reflPieceGreenUpperAt_def, reflPieceGreen_eq_sum_pieceInterval hT,
    reflGreen_of_le le_rfl]

/-- Explicit `T ≤ 1` representation of `qBar`:
`qBar T m M s = reflGreenUpper T m s s - (M / (m + M)) * reflGreen T m 0 s` for `s ∈ [-T, T]`. -/
theorem qBar_eq_of_le_one {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hs : s ∈ Icc (-T) T) :
    qBar T m M s = reflGreenUpper T m s s - (M / (m + M)) * reflGreen T m 0 s := by
  rw [qBar_eq_reflPieceGreen_diag hT.le, reflPieceGreen_of_le_one hT hT1 hm hmM hs,
    reflGreen_of_le le_rfl]

/-- Minimum property of `\overline{q}` on `[-T, T] × [-T, T]` for `0 < T ≤ 1` and
`m * T ∈ (-π/4, π/4) \ {0}`: `qBar T m M s ≤ reflPieceGreen T m M t s`. -/
theorem qBar_le_reflPieceGreen_of_le_one {T m M t s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hmT : m * T ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4)) (hm : m ≠ 0) (hmM : m + M ≠ 0)
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Icc (-T) T) :
    qBar T m M s ≤ reflPieceGreen T m M t s := by
  have hm_ne := nonEigenvalue_of_mem_Ioo hT hmT hm
  rw [qBar_eq_of_le_one hT hT1 hm_ne hmM hs, reflPieceGreen_of_le_one hT hT1 hm_ne hmM ht]
  linarith [reflGreenUpper_diag_le_reflGreen hT hmT hm ht hs]

/-- Left lateral limit in `t` recovers `qBar`: `\lim_{t → s⁻} \overline{H}_{m, M}(t, s) =
\overline{q}(s)`. -/
theorem tendsto_reflPieceGreen_fst_left_eq_qBar {T : ℝ} (hT : 0 ≤ T) (m M s : ℝ) :
    Tendsto (fun x ↦ reflPieceGreen T m M x s) (𝓝[<] s) (𝓝 (qBar T m M s)) :=
  tendsto_reflPieceGreen_fst_left hT m M s

/-- Right lateral limit at `-T` in `s`:
`\lim_{s → (-T)⁺} \overline{H}_{m, M}(-T, s) = \overline{q}(-T)` even when `T = 1`. -/
theorem tendsto_reflPieceGreen_snd_neg_T_right {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    Tendsto (reflPieceGreen T m M (-T)) (𝓝[>] (-T)) (𝓝 (qBar T m M (-T))) := by
  have hT_mem : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith⟩
  rw [qBar_eq_of_le_one hT hT1 hm hmM hT_mem]
  have hc := (continuousAt_reflGreen_snd_ne T m 0 (-T) (by linarith)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (-T)))
  exact ((tendsto_reflGreen_snd_right T m (-T)).sub
    ((tendsto_const_nhds (x := M / (m + M))).mul hc)).congr
    fun s ↦ (reflPieceGreen_of_le_one hT hT1 hm hmM hT_mem).symm

/-- Left limit `\overline{q}(0^-) = \lim_{s → 0⁻} \overline{q}(s)` for `T ∈ (0, 1]`. -/
@[expose] noncomputable def qBarZeroLeft (T m M : ℝ) : ℝ :=
  (m * Real.cos (m * T) - (m + 2 * M) * Real.sin (m * T)) / (2 * (m + M) * Real.sin (m * T))

/-- Definitional unfolding of `qBarZeroLeft`. -/
theorem qBarZeroLeft_def (T m M : ℝ) : qBarZeroLeft T m M =
    (m * Real.cos (m * T) - (m + 2 * M) * Real.sin (m * T)) /
      (2 * (m + M) * Real.sin (m * T)) := rfl

/-- Right limit `\overline{q}(0^+) = \lim_{s → 0⁺} \overline{q}(s)` for `T ∈ (0, 1]`. -/
@[expose] noncomputable def qBarZeroRight (T m M : ℝ) : ℝ :=
  m * (Real.cos (m * T) - Real.sin (m * T)) / (2 * (m + M) * Real.sin (m * T))

/-- Definitional unfolding of `qBarZeroRight`. -/
theorem qBarZeroRight_def (T m M : ℝ) : qBarZeroRight T m M =
    m * (Real.cos (m * T) - Real.sin (m * T)) / (2 * (m + M) * Real.sin (m * T)) := rfl

/-- Boundary limit `qBarZeroLeft` expressed in terms of `(1 / 2) * m * (-1 + cot (m * T)) - M`. -/
theorem qBarZeroLeft_eq_div {T m M : ℝ} (hmM : m + M ≠ 0) (hsin : Real.sin (m * T) ≠ 0) :
    qBarZeroLeft T m M = ((1 / 2) * m * (-1 + Real.cot (m * T)) - M) / (m + M) := by
  rw [qBarZeroLeft_def, Real.cot_eq_cos_div_sin]; field_simp [hmM, hsin]; ring

/-- Boundary limit `qBarZeroRight` expressed in terms of `(1 / 2) * m * (-1 + cot (m * T))`. -/
theorem qBarZeroRight_eq_div {T m M : ℝ} (hmM : m + M ≠ 0) (hsin : Real.sin (m * T) ≠ 0) :
    qBarZeroRight T m M = ((1 / 2) * m * (-1 + Real.cot (m * T))) / (m + M) := by
  rw [qBarZeroRight_def, Real.cot_eq_cos_div_sin]; field_simp [hmM, hsin]; ring

private noncomputable def qBarNegF (T m M s : ℝ) : ℝ :=
  ((m + M) * (Real.cos (m * (T + 2 * s)) - Real.sin (m * T)) -
    M * (Real.cos (m * (T + s)) + Real.sin (m * (T + s)))) / (2 * (m + M) * Real.sin (m * T))

private noncomputable def qBarPosF (T m M s : ℝ) : ℝ :=
  ((m + M) * (Real.cos (m * (T - 2 * s)) - Real.sin (m * T)) -
    M * (Real.cos (m * (T - s)) - Real.sin (m * (T - s)))) / (2 * (m + M) * Real.sin (m * T))

private lemma qBar_eq_qBarNegF {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hs : s ∈ Ico (-T) 0) :
    qBar T m M s = qBarNegF T m M s := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  rw [qBar_eq_of_le_one hT hT1 hm hmM ⟨hs.1, hs.2.le.trans hT.le⟩, reflGreenUpper_def,
    reflGreen_of_lt hs.2, reflGreenLower_def, zero_add, show s + s = 2 * s by ring,
    abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos hs.2.le,
    show T - -(2 * s) = T + 2 * s by ring, show T - s + s = T by ring,
    show T - -s = T + s by ring, show T + s - 0 = T + s by ring]
  simp only [qBarNegF]; field_simp [hmM, hsin]

private lemma qBar_eq_qBarPosF {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hs : s ∈ Icc 0 T) :
    qBar T m M s = qBarPosF T m M s := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  rw [qBar_eq_of_le_one hT hT1 hm hmM ⟨by linarith [hs.1, hT], hs.2⟩,
    reflGreenUpper_def, reflGreen_of_le hs.1, reflGreenUpper_def, zero_add,
    show s + s = 2 * s by ring, abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg hs.1,
    show T - s + s = T by ring, show T - s + 0 = T - s by ring]
  simp only [qBarPosF]; field_simp [hmM, hsin]

/-- Closed-form trigonometric expression for `qBar T m M s` on `[-T, 0)` when `0 < T ≤ 1`. -/
theorem qBar_eq_neg_trig {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hs : s ∈ Ico (-T) 0) :
    qBar T m M s = ((m + M) * (Real.cos (m * (T + 2 * s)) - Real.sin (m * T)) -
      M * (Real.cos (m * (T + s)) + Real.sin (m * (T + s)))) /
      (2 * (m + M) * Real.sin (m * T)) :=
  qBar_eq_qBarNegF hT hT1 hm hmM hs

/-- Closed-form trigonometric expression for `qBar T m M s` on `[0, T]` when `0 < T ≤ 1`. -/
theorem qBar_eq_pos_trig {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hs : s ∈ Icc 0 T) :
    qBar T m M s = ((m + M) * (Real.cos (m * (T - 2 * s)) - Real.sin (m * T)) -
      M * (Real.cos (m * (T - s)) - Real.sin (m * (T - s)))) /
      (2 * (m + M) * Real.sin (m * T)) :=
  qBar_eq_qBarPosF hT hT1 hm hmM hs

private lemma qBarNegF_zero (T m M : ℝ) : qBarNegF T m M 0 = qBarZeroLeft T m M := by
  simp only [qBarNegF, qBarZeroLeft_def, mul_zero, add_zero]; ring

private lemma qBarPosF_zero (T m M : ℝ) : qBarPosF T m M 0 = qBarZeroRight T m M := by
  simp only [qBarPosF, qBarZeroRight_def, mul_zero, sub_zero]; ring

/-- Value of `qBar` at `0`: `qBar T m M 0 = qBarZeroRight T m M`. -/
theorem qBar_zero_eq {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    qBar T m M 0 = qBarZeroRight T m M := by
  rw [qBar_eq_qBarPosF hT hT1 hm hmM ⟨le_rfl, hT.le⟩, qBarPosF_zero]

/-- Jump at `s = 0` for `qBar`: `qBarZeroRight T m M - qBarZeroLeft T m M = M / (m + M)`. -/
theorem qBarZeroRight_sub_qBarZeroLeft {T m M : ℝ} (hmM : m + M ≠ 0)
    (hsin : Real.sin (m * T) ≠ 0) :
    qBarZeroRight T m M - qBarZeroLeft T m M = M / (m + M) := by
  simp only [qBarZeroRight_def, qBarZeroLeft_def]; field_simp [hmM, hsin]; ring

private lemma contDiff_qBarNegF (T m M : ℝ) : ContDiff ℝ 2 (qBarNegF T m M) := by
  unfold qBarNegF; fun_prop

private lemma contDiff_qBarPosF (T m M : ℝ) : ContDiff ℝ 2 (qBarPosF T m M) := by
  unfold qBarPosF; fun_prop

/-- Left lateral limit of `qBar` at `0`:
`Tendsto (qBar T m M) (𝓝[<] 0) (𝓝 (qBarZeroLeft T m M))`. -/
theorem tendsto_qBar_zero_left {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    Tendsto (qBar T m M) (𝓝[<] 0) (𝓝 (qBarZeroLeft T m M)) := by
  rw [← qBarNegF_zero]
  refine ((contDiff_qBarNegF T m M).continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hT)))
    self_mem_nhdsWithin] with s hs
  exact (qBar_eq_qBarNegF hT hT1 hm hmM ⟨hs.1.le, hs.2⟩).symm

/-- Right lateral limit of `qBar` at `0`:
`Tendsto (qBar T m M) (𝓝[>] 0) (𝓝 (qBarZeroRight T m M))`. -/
theorem tendsto_qBar_zero_right {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    Tendsto (qBar T m M) (𝓝[>] 0) (𝓝 (qBarZeroRight T m M)) := by
  rw [← qBarPosF_zero]
  refine ((contDiff_qBarPosF T m M).continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT))]
    with s hs
  exact (qBar_eq_qBarPosF hT hT1 hm hmM ⟨hs.1.le, hs.2.le⟩).symm

/-- Endpoint periodicity of `qBar`: `qBar T m M T = qBar T m M (-T)`. -/
theorem qBar_period {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    qBar T m M T = qBar T m M (-T) := by
  rw [qBar_eq_qBarPosF hT hT1 hm hmM ⟨hT.le, le_rfl⟩,
    qBar_eq_qBarNegF hT hT1 hm hmM ⟨le_rfl, neg_lt_zero.mpr hT⟩]
  simp only [qBarPosF, qBarNegF, show m * (T - 2 * T) = -(m * T) by ring,
    show m * (T + 2 * -T) = -(m * T) by ring, show T - T = 0 by ring, show T + -T = 0 by ring,
    Real.cos_neg, mul_zero, Real.cos_zero, Real.sin_zero]; ring

private noncomputable def qBarNegD (T m M s : ℝ) : ℝ :=
  (-2 * m * (m + M) * Real.sin (m * (T + 2 * s)) -
    m * M * (Real.cos (m * (T + s)) - Real.sin (m * (T + s)))) / (2 * (m + M) * Real.sin (m * T))

private noncomputable def qBarPosD (T m M s : ℝ) : ℝ :=
  (2 * m * (m + M) * Real.sin (m * (T - 2 * s)) -
    m * M * (Real.cos (m * (T - s)) + Real.sin (m * (T - s)))) / (2 * (m + M) * Real.sin (m * T))

private lemma hasDerivAt_qBarNegF (T m M s : ℝ) :
    HasDerivAt (qBarNegF T m M) (qBarNegD T m M s) s := by
  have h1 : HasDerivAt (fun x ↦ m * (T + 2 * x)) (2 * m) s :=
    ((((hasDerivAt_id s).const_mul 2).const_add T).const_mul m).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ m * (T + x)) m s := by
    simpa using ((hasDerivAt_id s).const_add T).const_mul m
  refine (((((((Real.hasDerivAt_cos _).comp s h1).sub_const (Real.sin (m * T))).const_mul
    (m + M)).sub ((((Real.hasDerivAt_cos _).comp s h2).add
    ((Real.hasDerivAt_sin _).comp s h2)).const_mul M)).div_const
    (2 * (m + M) * Real.sin (m * T))).congr_deriv ?_)
  simp only [qBarNegD]; ring

private lemma hasDerivAt_qBarPosF (T m M s : ℝ) :
    HasDerivAt (qBarPosF T m M) (qBarPosD T m M s) s := by
  have h1 : HasDerivAt (fun x ↦ m * (T - 2 * x)) (-2 * m) s :=
    ((((hasDerivAt_id s).const_mul 2).const_sub T).const_mul m).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ m * (T - x)) (-m) s := by
    simpa using ((hasDerivAt_id s).const_sub T).const_mul m
  refine (((((((Real.hasDerivAt_cos _).comp s h1).sub_const (Real.sin (m * T))).const_mul
    (m + M)).sub ((((Real.hasDerivAt_cos _).comp s h2).sub
    ((Real.hasDerivAt_sin _).comp s h2)).const_mul M)).div_const
    (2 * (m + M) * Real.sin (m * T))).congr_deriv ?_)
  simp only [qBarPosD, mul_neg]; ring

private lemma qBarD_eq_formula {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hs : s ∈ Ioo (-T) T) (hs0 : s ≠ 0) :
    (if s < 0 then qBarNegD T m M s else qBarPosD T m M s) =
      m * (reflPieceGreen T m M s (-s) - reflGreen T m (-s) s) := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  rw [reflPieceGreen_of_le_one hT hT1 hm hmM (Ioo_subset_Icc_self hs)]
  rcases lt_or_gt_of_ne hs0 with hsneg | hspos
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsneg h), reflGreen_of_le (by linarith : s ≤ -s),
      reflGreen_of_lt (by linarith : s < -s), reflGreen_of_le (by linarith : (0 : ℝ) ≤ -s),
      reflGreenUpper_def, reflGreenLower_def, reflGreenUpper_def,
      show s + -s = 0 by ring, show -s + s = 0 by ring, zero_add, abs_zero, sub_zero,
      abs_of_pos (by linarith : 0 < -s), show T - -s + s = T + 2 * s by ring,
      show T + s - -s = T + 2 * s by ring, show T - -s = T + s by ring,
      show T + s + 0 = T + s by ring]
    simp only [qBarNegD]; field_simp [hmM, hsin]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hspos.le)),
      reflGreen_of_lt (by linarith : -s < s), reflGreen_of_le (by linarith : -s ≤ s),
      reflGreen_of_lt (by linarith : -s < 0), reflGreenLower_def, reflGreenUpper_def,
      reflGreenLower_def, show s + -s = 0 by ring, show -s + s = 0 by ring, zero_add, abs_zero,
      sub_zero, abs_of_nonpos (by linarith : -s ≤ 0), neg_neg, show T + -s - s = T - 2 * s by ring,
      show T - s + -s = T - 2 * s by ring, show T + -s - 0 = T - s by ring]
    simp only [qBarPosD]; field_simp [hmM, hsin]; ring

/-- First derivative of `\overline{q}` on `(-T, T) \ {0}` (`T ∈ (0, 1]`):
`qBar'(s) = m * (\overline{H}_{m, M}(s, -s) - \overline{G}_m(-s, s))`. -/
theorem hasDerivAt_qBar_of_le_one {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hs : s ∈ Ioo (-T) T) (hs0 : s ≠ 0) :
    HasDerivAt (qBar T m M) (m * (reflPieceGreen T m M s (-s) - reflGreen T m (-s) s)) s := by
  rw [← qBarD_eq_formula hT hT1 hm hmM hs hs0]
  rcases lt_or_gt_of_ne hs0 with hsneg | hspos
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsneg h)]
    exact (hasDerivAt_qBarNegF T m M s).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hs.1 hsneg) fun x hx ↦
        qBar_eq_qBarNegF hT hT1 hm hmM ⟨hx.1.le, hx.2⟩)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hspos.le))]
    exact (hasDerivAt_qBarPosF T m M s).congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hspos hs.2) fun x hx ↦
        qBar_eq_qBarPosF hT hT1 hm hmM ⟨hx.1.le, hx.2.le⟩)

private lemma qBar_secondDeriv_eq_formula {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hs : s ∈ Icc (-T) T) :
    -2 * m ^ 2 * (qBar T m M s + reflPieceGreenLowerAt T m M (-s)) -
        m * M * (reflPieceGreen T m M 0 s + 2 * reflPieceGreen T m M 0 (-s)) =
      -m ^ 2 * (3 * reflGreenUpper T m s s + qBar T m M s) - 2 * m ^ 2 := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hns : -s ∈ Icc (-T) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hL : reflPieceGreenLowerAt T m M (-s) = qBar T m M (-s) + 1 := by
    rw [qBar_def]; linarith [reflPieceGreenLowerAt_sub_reflPieceGreenUpperAt (M := M) hsin (-s)]
  have hU_even : reflGreenUpper T m (-s) (-s) = reflGreenUpper T m s s := by
    simp only [reflGreenUpper_def, show -s + -s = -(s + s) by ring, abs_neg,
      show T - -s + -s = T by ring, show T - s + s = T by ring]
  rw [hL, qBar_eq_of_le_one hT hT1 hm hmM hs, qBar_eq_of_le_one hT hT1 hm hmM hns, hU_even,
    reflPieceGreen_of_le_one hT hT1 hm hmM (mem_Icc_zero hT),
    reflPieceGreen_of_le_one hT hT1 hm hmM (mem_Icc_zero hT)]
  field_simp [hmM]; ring

private noncomputable def qBarNegDD (T m M s : ℝ) : ℝ :=
  (-4 * m ^ 2 * (m + M) * Real.cos (m * (T + 2 * s)) +
    m ^ 2 * M * (Real.sin (m * (T + s)) + Real.cos (m * (T + s)))) /
    (2 * (m + M) * Real.sin (m * T))

private noncomputable def qBarPosDD (T m M s : ℝ) : ℝ :=
  (-4 * m ^ 2 * (m + M) * Real.cos (m * (T - 2 * s)) -
    m ^ 2 * M * (Real.sin (m * (T - s)) - Real.cos (m * (T - s)))) /
    (2 * (m + M) * Real.sin (m * T))

private lemma hasDerivAt_qBarNegD (T m M s : ℝ) :
    HasDerivAt (qBarNegD T m M) (qBarNegDD T m M s) s := by
  have h1 : HasDerivAt (fun x ↦ m * (T + 2 * x)) (2 * m) s :=
    ((((hasDerivAt_id s).const_mul 2).const_add T).const_mul m).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ m * (T + x)) m s := by
    simpa using ((hasDerivAt_id s).const_add T).const_mul m
  refine (((((((Real.hasDerivAt_sin _).comp s h1).const_mul (-2 * m * (m + M)))).sub
    ((((Real.hasDerivAt_cos _).comp s h2).sub
      ((Real.hasDerivAt_sin _).comp s h2)).const_mul (m * M))).div_const
    (2 * (m + M) * Real.sin (m * T))).congr_deriv ?_)
  simp only [qBarNegDD]; ring

private lemma hasDerivAt_qBarPosD (T m M s : ℝ) :
    HasDerivAt (qBarPosD T m M) (qBarPosDD T m M s) s := by
  have h1 : HasDerivAt (fun x ↦ m * (T - 2 * x)) (-2 * m) s :=
    ((((hasDerivAt_id s).const_mul 2).const_sub T).const_mul m).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x ↦ m * (T - x)) (-m) s := by
    simpa using ((hasDerivAt_id s).const_sub T).const_mul m
  refine (((((((Real.hasDerivAt_sin _).comp s h1).const_mul (2 * m * (m + M)))).sub
    ((((Real.hasDerivAt_cos _).comp s h2).add
      ((Real.hasDerivAt_sin _).comp s h2)).const_mul (m * M))).div_const
    (2 * (m + M) * Real.sin (m * T))).congr_deriv ?_)
  simp only [qBarPosDD]; ring

private lemma qBarDD_eq_formula {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hs : s ∈ Ioo (-T) T) (hs0 : s ≠ 0) :
    (if s < 0 then qBarNegDD T m M s else qBarPosDD T m M s) =
      -m ^ 2 * (3 * reflGreenUpper T m s s + qBar T m M s) - 2 * m ^ 2 := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  rcases lt_or_gt_of_ne hs0 with hsneg | hspos
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsneg h),
      qBar_eq_qBarNegF hT hT1 hm hmM ⟨hs.1.le, hsneg⟩, reflGreenUpper_def,
      show s + s = 2 * s by ring, abs_of_nonpos (by linarith),
      show T - -(2 * s) = T + 2 * s by ring, show T - s + s = T by ring]
    simp only [qBarNegDD, qBarNegF]; field_simp [hmM, hsin]; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hspos.le)),
      qBar_eq_qBarPosF hT hT1 hm hmM ⟨hspos.le, hs.2.le⟩, reflGreenUpper_def,
      show s + s = 2 * s by ring, abs_of_nonneg (by linarith), show T - s + s = T by ring]
    simp only [qBarPosDD, qBarPosF]; field_simp [hmM, hsin]; ring

/-- Second derivative of `\overline{q}` on `(-T, T) \ {0}` (`T ∈ (0, 1]`):
both the exact Green's-kernel expression (including the diagonal jump `-2 m^2`) and its
simplified closed form `-m^2 (3 G_m(s^-, s) + qBar(s)) - 2 m^2`. -/
theorem hasDerivAt_deriv_qBar_of_le_one {T m M s : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) (hs : s ∈ Ioo (-T) T) (hs0 : s ≠ 0) :
    HasDerivAt (fun x ↦ m * (reflPieceGreen T m M x (-x) - reflGreen T m (-x) x))
        (-2 * m ^ 2 * (qBar T m M s + reflPieceGreenLowerAt T m M (-s)) -
          m * M * (reflPieceGreen T m M 0 s + 2 * reflPieceGreen T m M 0 (-s))) s ∧
      HasDerivAt (deriv (qBar T m M))
        (-m ^ 2 * (3 * reflGreenUpper T m s s + qBar T m M s) - 2 * m ^ 2) s := by
  have hd_eq : HasDerivAt (deriv (qBar T m M))
      (-m ^ 2 * (3 * reflGreenUpper T m s s + qBar T m M s) - 2 * m ^ 2) s := by
    rw [← qBarDD_eq_formula hT hT1 hm hmM hs hs0]
    rcases lt_or_gt_of_ne hs0 with hsneg | hspos
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsneg h)]
      refine (hasDerivAt_qBarNegD T m M s).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hsneg] with x hx
      rw [(hasDerivAt_qBar_of_le_one hT hT1 hm hmM ⟨hx.1, hx.2.trans hT⟩ hx.2.ne).deriv,
        ← qBarD_eq_formula hT hT1 hm hmM ⟨hx.1, hx.2.trans hT⟩ hx.2.ne,
        ite_eq_left_iff.mpr (fun h ↦ absurd hx.2 h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hspos.le))]
      refine (hasDerivAt_qBarPosD T m M s).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hspos hs.2] with x hx
      rw [(hasDerivAt_qBar_of_le_one hT hT1 hm hmM ⟨(neg_lt_zero.mpr hT).trans hx.1, hx.2⟩
        hx.1.ne').deriv, ← qBarD_eq_formula hT hT1 hm hmM
        ⟨(neg_lt_zero.mpr hT).trans hx.1, hx.2⟩ hx.1.ne',
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx.1.le))]
  refine ⟨?_, hd_eq⟩
  rw [qBar_secondDeriv_eq_formula hT hT1 hm hmM (Ioo_subset_Icc_self hs)]
  refine hd_eq.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2, isOpen_ne.mem_nhds hs0] with x hx hx0
  exact (hasDerivAt_qBar_of_le_one hT hT1 hm hmM hx hx0).deriv.symm

/-- Counterexample at `T = 1, m = π/6, M = 0, s = 1/2` showing
`qBar''(1/2) = -π² / 9`, whereas `-m² (3 G_m(s⁻, s) + H_{m,M}(s⁻, s)) = -π² / 18`. -/
theorem qBar_secondDeriv_discrepancy :
    deriv (deriv (qBar 1 (Real.pi / 6) 0)) (1 / 2) = -(Real.pi ^ 2 / 9) ∧
    -(Real.pi / 6) ^ 2 *
      (3 * reflGreenUpper 1 (Real.pi / 6) (1 / 2) (1 / 2) +
        reflPieceGreenUpperAt 1 (Real.pi / 6) 0 (1 / 2)) = -(Real.pi ^ 2 / 18) ∧
    deriv (deriv (qBar 1 (Real.pi / 6) 0)) (1 / 2) ≠
      -(Real.pi / 6) ^ 2 *
        (3 * reflGreenUpper 1 (Real.pi / 6) (1 / 2) (1 / 2) +
          reflPieceGreenUpperAt 1 (Real.pi / 6) 0 (1 / 2)) := by
  have hm : ∀ k : ℤ, Real.pi / 6 ≠ k * Real.pi / 1 := nonEigenvalue_of_mem_Ioo zero_lt_one
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by positivity)
  have hmM : (Real.pi / 6 : ℝ) + 0 ≠ 0 := by linarith [Real.pi_pos]
  have hd := (hasDerivAt_deriv_qBar_of_le_one zero_lt_one le_rfl hm hmM
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo (-1) 1) (by norm_num)).2.deriv
  have hG : reflGreenUpper 1 (Real.pi / 6) (1 / 2) (1 / 2) = 1 / 2 := by
    rw [reflGreenUpper_def, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      show Real.pi / 6 * (1 - |1|) = 0 by simp, Real.cos_zero,
      show Real.pi / 6 * (1 - 1 / 2 + 1 / 2) = Real.pi / 6 by ring,
      show Real.pi / 6 * 1 = Real.pi / 6 by ring, Real.sin_pi_div_six]; norm_num
  have hq : reflPieceGreenUpperAt 1 (Real.pi / 6) 0 (1 / 2) = 1 / 2 := by
    have h := qBar_eq_of_le_one zero_lt_one le_rfl hm hmM
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (-1) 1)
    rw [qBar_def, zero_div, zero_mul, sub_zero] at h; rw [h, hG]
  rw [hd, qBar_def, hq, hG]
  exact ⟨by ring, by ring, fun heq ↦ pow_ne_zero 2 Real.pi_ne_zero (by linarith)⟩

/-- `C²` regularity of `qBar T m M` on `(-T, T) \ {0}` for `0 < T ≤ 1`. -/
theorem contDiffOn_qBar_of_le_one {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    ContDiffOn ℝ 2 (qBar T m M) (Ioo (-T) T \ {0}) := by
  intro s hs
  rcases lt_or_gt_of_ne hs.2 with hsneg | hspos
  · exact ((contDiff_qBarNegF T m M).contDiffAt.congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hs.1.1 hsneg)
        fun x hx ↦ qBar_eq_qBarNegF hT hT1 hm hmM ⟨hx.1.le, hx.2⟩)).contDiffWithinAt
  · exact ((contDiff_qBarPosF T m M).contDiffAt.congr_of_eventuallyEq
      (Eventually.mono (Ioo_mem_nhds hspos hs.1.2)
        fun x hx ↦ qBar_eq_qBarPosF hT hT1 hm hmM ⟨hx.1.le, hx.2.le⟩)).contDiffWithinAt

/-- One-sided left derivative of `qBar` on `[-T, T]` at `T`: equals
`-m - m M / (2 (m + M) sin (m T))`. -/
theorem hasDerivWithinAt_qBar_T {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    HasDerivWithinAt (qBar T m M)
      (-m - m * M / (2 * (m + M) * Real.sin (m * T))) (Icc (-T) T) T := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hval : qBarPosD T m M T = -m - m * M / (2 * (m + M) * Real.sin (m * T)) := by
    simp only [qBarPosD, show m * (T - 2 * T) = -(m * T) by ring, show T - T = 0 by ring,
      Real.sin_neg, mul_zero, Real.cos_zero, Real.sin_zero, add_zero]
    field_simp [hmM, hsin]
  rw [← hval]
  refine (hasDerivAt_qBarPosF T m M T).hasDerivWithinAt.congr_of_eventuallyEq ?_
    (qBar_eq_qBarPosF hT hT1 hm hmM ⟨hT.le, le_rfl⟩)
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)) self_mem_nhdsWithin]
    with x hx
  exact qBar_eq_qBarPosF hT hT1 hm hmM ⟨hx.1.le, hx.2.2⟩

/-- One-sided right derivative of `qBar` on `[-T, T]` at `-T`: equals
`m - m M / (2 (m + M) sin (m T))`. -/
theorem hasDerivWithinAt_qBar_neg_T {T m M : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hm : ∀ k : ℤ, m ≠ k * Real.pi / T) (hmM : m + M ≠ 0) :
    HasDerivWithinAt (qBar T m M)
      (m - m * M / (2 * (m + M) * Real.sin (m * T))) (Icc (-T) T) (-T) := by
  have ⟨_, hsin⟩ := (nonEigenvalue_iff_ne_zero_and_sin_ne_zero hT).mp hm
  have hval : qBarNegD T m M (-T) = m - m * M / (2 * (m + M) * Real.sin (m * T)) := by
    simp only [qBarNegD, show m * (T + 2 * -T) = -(m * T) by ring, show T + -T = 0 by ring,
      Real.sin_neg, mul_zero, Real.cos_zero, Real.sin_zero, sub_zero]
    field_simp [hmM, hsin]
  rw [← hval]
  refine (hasDerivAt_qBarNegF T m M (-T)).hasDerivWithinAt.congr_of_eventuallyEq ?_
    (qBar_eq_qBarNegF hT hT1 hm hmM ⟨le_rfl, neg_lt_zero.mpr hT⟩)
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (neg_lt_zero.mpr hT)))
    self_mem_nhdsWithin] with x hx
  exact qBar_eq_qBarNegF hT hT1 hm hmM ⟨hx.2.1, hx.1⟩

/-- Counterexample at `T = 1, m = π/6, M = 1` showing the one-sided derivatives of `qBar` at `-T`
and `T` differ by `2 m = π/3 ≠ 0`. -/
theorem carq_part4_discrepancy :
    derivWithin (qBar 1 (Real.pi / 6) 1) (Icc (-1) 1) (-1) -
      derivWithin (qBar 1 (Real.pi / 6) 1) (Icc (-1) 1) 1 = 2 * (Real.pi / 6) ∧
    derivWithin (qBar 1 (Real.pi / 6) 1) (Icc (-1) 1) 1 ≠
      derivWithin (qBar 1 (Real.pi / 6) 1) (Icc (-1) 1) (-1) := by
  have hm : ∀ k : ℤ, Real.pi / 6 ≠ k * Real.pi / 1 := nonEigenvalue_of_mem_Ioo zero_lt_one
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by positivity)
  have hmM : (Real.pi / 6 : ℝ) + 1 ≠ 0 := by positivity
  have hud := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)
  rw [(hasDerivWithinAt_qBar_T zero_lt_one le_rfl hm hmM).derivWithin (hud 1 ⟨by norm_num, le_rfl⟩),
    (hasDerivWithinAt_qBar_neg_T zero_lt_one le_rfl hm hmM).derivWithin
      (hud (-1) ⟨le_rfl, by norm_num⟩)]
  exact ⟨by ring, fun heq ↦ Real.pi_ne_zero (by linarith)⟩

end

end Papers.arxiv_2501_11652
