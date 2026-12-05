module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen-Thi Dang, Nihar Gargava, Jialun Li,
   "Density of shapes of periodic tori in the cubic case", arXiv:2502.12754,
   https://arxiv.org/abs/2502.12754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12754.PeriodicTori
public import Papers.arxiv_2502_12754.SuborderEval235

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Density of Shapes of Periodic Tori in the Cubic Case

Under standard Lean axioms, this module completes Sections 1, 5.3, and 5.4 of Nguyen-Thi Dang,
Nihar Gargava, and Jialun Li, *Density of shapes of periodic tori in the cubic case*
(`arXiv:2502.12754`):

1. **Chinese remainder sequence `(crtA1 N, crtA2 N)` (Section 5.3)**:
   Constructs $a_{1,N} \in [30^N, 2 \cdot 30^N)$ and $a_{2,N} \in [30^{2N}, 2 \cdot 30^{2N})$
   simultaneously satisfying $a_{1,N}, a_{2,N} - a_{1,N} > C$ (for $N \ge 40$) and the
   $(2^N, 3^N, 5^N)$ congruences of Proposition 4.3, and proves convergence of the rescaled basis
   matrix $g_N$ (`dukeShapeGL2`) to the limit `crtLimitSL2` at $\lambda = 1/2$.
2. **Density of unit-lattice shapes and periodic torus shapes (Theorems 1.1, 1.2, and 5.4)**:
   - `dense_dukeSuborder235_unit_shapes`: the explicit CRT family of $(2, 3, 5)$ suborders
     has dense unit-lattice shapes in $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$.
   - `dense_cubicOrderUnitShape` and `dense_cubicOrderPosUnitShape`: shapes of unit groups and
     totally positive unit groups of totally real cubic orders are dense.
   - **Theorem 1.1 (`co:ds`, `dense_periodicWeylTorus_shapes`)**: shapes of compact periodic tori in
     $M \backslash \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$ are dense in
     $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$.
   - **Theorem 1.2 / Section 5.4 Theorem (`dense_periodicSL3Torus_shapes`)**: shapes of compact
     periodic tori in $\mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$ are dense in
     $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$.
   - **Intended-domain witness (`exists_dukeSuborder235_periodicTori_witness`)**: explicit
     non-vacuity witness at $(N, c, d, r) = (40, 4, 2, 2)$ in both homogeneous quotients.

## Main declarations

- `Papers.arxiv_2502_12754.crtA1`, `Papers.arxiv_2502_12754.crtA2`,
  `Papers.arxiv_2502_12754.dukeThreshold_lt_crtA1`,
  `Papers.arxiv_2502_12754.dukeThreshold_lt_crtA2_sub_crtA1`
- `Papers.arxiv_2502_12754.dense_dukeSuborder235_unit_shapes`,
  `Papers.arxiv_2502_12754.dense_cubicOrderUnitShape`,
  `Papers.arxiv_2502_12754.dense_cubicOrderPosUnitShape`
- `Papers.arxiv_2502_12754.dense_periodicWeylTorus_shapes`,
  `Papers.arxiv_2502_12754.dense_periodicSL3Torus_shapes`,
  `Papers.arxiv_2502_12754.exists_dukeSuborder235_periodicTori_witness`

## Source correspondence

- `shape-density-periodic-tori.tex` (`arXiv:2502.12754`):
  - Section 5.3 (`\label{ss:proof_of_density}`, lines 1287–1313): `crtA1`, `crtA2`,
    `dense_dukeSuborder235_unit_shapes`.
  - Section 1 (`\label{co:ds}`, lines 188–192 & 203–205) and Section 5.4 (lines 1361–1364):
    `dense_cubicOrderUnitShape`, `dense_cubicOrderPosUnitShape`, `dense_periodicWeylTorus_shapes`,
    `dense_periodicSL3Torus_shapes`.

## Formalization Notes

None in this module (Section 5.4 Lemma 5.3's congruence-hypothesis omission is formalized and
witnessed in `Papers.arxiv_2502_12754.SuborderEval235`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_12754

open Dynamics Filter Function Matrix Module NumberField Set Topology
open TauCeti.GlobalNumberFields
open scoped MatrixGroups

/-! ### 1. Chinese remainder sequence `(a_{1, N}, a_{2, N})` and convergence of `g_N` -/

section CRTSequence

private lemma coprime_two_fifteen_pow (N : ℕ) : Nat.Coprime (2 ^ N) (15 ^ N) := by
  apply Nat.Coprime.pow; decide

private lemma coprime_three_ten_pow (N : ℕ) : Nat.Coprime (3 ^ N) (10 ^ N) := by
  apply Nat.Coprime.pow; decide

private def crtR1 (N : ℕ) : ℕ :=
  (Nat.chineseRemainder (coprime_two_fifteen_pow N) 0 1).1

private def crtR2 (N : ℕ) : ℕ :=
  (Nat.chineseRemainder (coprime_three_ten_pow N) 0 1).1

private lemma crtR1_lt (N : ℕ) : crtR1 N < 30 ^ N := by
  have hlt := Nat.chineseRemainder_lt_mul (coprime_two_fifteen_pow N) 0 1
    (pow_ne_zero N (by decide)) (pow_ne_zero N (by decide))
  simpa only [crtR1, ← mul_pow, show 2 * 15 = 30 by decide] using hlt

private lemma crtR2_lt (N : ℕ) : crtR2 N < 30 ^ N := by
  have hlt := Nat.chineseRemainder_lt_mul (coprime_three_ten_pow N) 0 1
    (pow_ne_zero N (by decide)) (pow_ne_zero N (by decide))
  simpa only [crtR2, ← mul_pow, show 3 * 10 = 30 by decide] using hlt

/-- Explicit CRT sequence $a_{1, N} = 30^N + r_{1, N}$ satisfying
$a_{1, N} \equiv 0 \pmod{2^N}$ and $a_{1, N} \equiv 1 \pmod{3^N \cdot 5^N}$ (Section 5.3). -/
def crtA1 (N : ℕ) : ℤ := (30 : ℤ) ^ N + (crtR1 N : ℤ)

private lemma crtA1_def (N : ℕ) : crtA1 N = (30 : ℤ) ^ N + (crtR1 N : ℤ) := by rw [crtA1]

/-- Explicit CRT sequence $a_{2, N} = 30^{2N} + r_{2, N}$ satisfying
$a_{2, N} \equiv 0 \pmod{3^N}$ and $a_{2, N} \equiv 1 \pmod{2^N \cdot 5^N}$ (Section 5.3). -/
def crtA2 (N : ℕ) : ℤ := (30 : ℤ) ^ (2 * N) + (crtR2 N : ℤ)

private lemma crtA2_def (N : ℕ) : crtA2 N = (30 : ℤ) ^ (2 * N) + (crtR2 N : ℤ) := by rw [crtA2]

private lemma crtA1_bounds (N : ℕ) :
    (30 : ℝ) ^ N ≤ (crtA1 N : ℝ) ∧ (crtA1 N : ℝ) < 2 * (30 : ℝ) ^ N := by
  rw [crtA1_def]; push_cast
  have hr0 : (0 : ℝ) ≤ (crtR1 N : ℝ) := Nat.cast_nonneg _
  have hrlt : (crtR1 N : ℝ) < (30 : ℝ) ^ N := by exact_mod_cast crtR1_lt N
  exact ⟨by linarith, by linarith⟩

private lemma crtA2_bounds (N : ℕ) :
    (30 : ℝ) ^ (2 * N) ≤ (crtA2 N : ℝ) ∧ (crtA2 N : ℝ) < 2 * (30 : ℝ) ^ (2 * N) := by
  rw [crtA2_def]; push_cast
  have hr0 : (0 : ℝ) ≤ (crtR2 N : ℝ) := Nat.cast_nonneg _
  have hle : (30 : ℝ) ^ N ≤ (30 : ℝ) ^ (2 * N) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 30) (by omega)
  have hrlt : (crtR2 N : ℝ) < (30 : ℝ) ^ N := by exact_mod_cast crtR2_lt N
  exact ⟨by linarith, by linarith⟩

/-- For all $N \ge 40$, $a_{1, N}$ exceeds `dukeThreshold`. -/
theorem dukeThreshold_lt_crtA1 {N : ℕ} (hN : 40 ≤ N) :
    dukeThreshold < (crtA1 N : ℝ) := by
  rw [dukeThreshold_def]
  have hpow : (2 : ℝ) ^ (150 : ℕ) < (30 : ℝ) ^ N := by
    calc (2 : ℝ) ^ (150 : ℕ) < (2 : ℝ) ^ (160 : ℕ) := by norm_num
      _ = ((2 : ℝ) ^ (4 : ℕ)) ^ (40 : ℕ) := by norm_num
      _ ≤ (30 : ℝ) ^ (40 : ℕ) := pow_le_pow_left₀ (by positivity) (by norm_num) 40
      _ ≤ (30 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
  exact hpow.trans_le (crtA1_bounds N).1

/-- For all $N \ge 40$, $a_{2, N} - a_{1, N}$ exceeds `dukeThreshold`. -/
theorem dukeThreshold_lt_crtA2_sub_crtA1 {N : ℕ} (hN : 40 ≤ N) :
    dukeThreshold < (crtA2 N : ℝ) - (crtA1 N : ℝ) := by
  rw [dukeThreshold_def]
  have h3 : (3 : ℝ) ≤ (30 : ℝ) ^ N := le_trans (by norm_num)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 30) (by omega : 1 ≤ N))
  have hsq : 3 * (30 : ℝ) ^ N ≤ (30 : ℝ) ^ (2 * N) := by
    rw [two_mul, pow_add]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 30) N]
  have hpow : (2 : ℝ) ^ (150 : ℕ) < (30 : ℝ) ^ N := by
    calc (2 : ℝ) ^ (150 : ℕ) < (2 : ℝ) ^ (160 : ℕ) := by norm_num
      _ = ((2 : ℝ) ^ (4 : ℕ)) ^ (40 : ℕ) := by norm_num
      _ ≤ (30 : ℝ) ^ (40 : ℕ) := pow_le_pow_left₀ (by positivity) (by norm_num) 40
      _ ≤ (30 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
  linarith [(crtA1_bounds N).2, (crtA2_bounds N).1]

private lemma crtA1_crtA2_congruences {c d r N : ℕ} (hc : c ≤ N) (hd : d ≤ N) (hr : r ≤ N) :
    ((2 : ℤ) ^ c ∣ crtA1 N) ∧ ((2 : ℤ) ^ c ∣ crtA2 N - 1) ∧
    ((3 : ℤ) ^ d ∣ crtA1 N - 1) ∧ ((3 : ℤ) ^ d ∣ crtA2 N) ∧
    ((5 : ℤ) ^ r ∣ crtA1 N - 1) ∧ ((5 : ℤ) ^ r ∣ crtA2 N - 1) := by
  have h1 := (Nat.chineseRemainder (coprime_two_fifteen_pow N) 0 1).2
  have h2 := (Nat.chineseRemainder (coprime_three_ten_pow N) 0 1).2
  have hd2 : (2 : ℤ) ^ N ∣ (30 : ℤ) ^ N := ⟨(15 : ℤ) ^ N, by rw [← mul_pow]; norm_num⟩
  have hd3 : (3 : ℤ) ^ N ∣ (30 : ℤ) ^ N := ⟨(10 : ℤ) ^ N, by rw [← mul_pow]; norm_num⟩
  have hd5 : (5 : ℤ) ^ N ∣ (30 : ℤ) ^ N := ⟨(6 : ℤ) ^ N, by rw [← mul_pow]; norm_num⟩
  have hd30 : (30 : ℤ) ^ N ∣ (30 : ℤ) ^ (2 * N) := ⟨(30 : ℤ) ^ N, by rw [two_mul, pow_add]⟩
  have hr1_2 : (2 : ℤ) ^ N ∣ (crtR1 N : ℤ) := by
    have h0 := Nat.modEq_iff_dvd.mp h1.1
    simpa [crtR1] using h0.neg_right
  have hr1_3 : (3 : ℤ) ^ N ∣ (crtR1 N : ℤ) - 1 := by
    have h15 := Nat.modEq_iff_dvd.mp h1.2
    have h3_15 : ((3 ^ N : ℕ) : ℤ) ∣ ((15 ^ N : ℕ) : ℤ) := by
      push_cast; exact ⟨(5 : ℤ) ^ N, by rw [← mul_pow]; norm_num⟩
    simpa [crtR1] using dvd_sub_comm.mp (h3_15.trans h15)
  have hr1_5 : (5 : ℤ) ^ N ∣ (crtR1 N : ℤ) - 1 := by
    have h15 := Nat.modEq_iff_dvd.mp h1.2
    have h5_15 : ((5 ^ N : ℕ) : ℤ) ∣ ((15 ^ N : ℕ) : ℤ) := by
      push_cast; exact ⟨(3 : ℤ) ^ N, by rw [← mul_pow]; norm_num⟩
    simpa [crtR1] using dvd_sub_comm.mp (h5_15.trans h15)
  have hr2_3 : (3 : ℤ) ^ N ∣ (crtR2 N : ℤ) := by
    have h0 := Nat.modEq_iff_dvd.mp h2.1
    simpa [crtR2] using h0.neg_right
  have hr2_2 : (2 : ℤ) ^ N ∣ (crtR2 N : ℤ) - 1 := by
    have h10 := Nat.modEq_iff_dvd.mp h2.2
    have h2_10 : ((2 ^ N : ℕ) : ℤ) ∣ ((10 ^ N : ℕ) : ℤ) := by
      push_cast; exact ⟨(5 : ℤ) ^ N, by rw [← mul_pow]; norm_num⟩
    simpa [crtR2] using dvd_sub_comm.mp (h2_10.trans h10)
  have hr2_5 : (5 : ℤ) ^ N ∣ (crtR2 N : ℤ) - 1 := by
    have h10 := Nat.modEq_iff_dvd.mp h2.2
    have h5_10 : ((5 ^ N : ℕ) : ℤ) ∣ ((10 ^ N : ℕ) : ℤ) := by
      push_cast; exact ⟨(2 : ℤ) ^ N, by rw [← mul_pow]; norm_num⟩
    simpa [crtR2] using dvd_sub_comm.mp (h5_10.trans h10)
  rw [crtA1_def, crtA2_def]
  refine ⟨(pow_dvd_pow (2 : ℤ) hc).trans (dvd_add hd2 hr1_2),
    (pow_dvd_pow (2 : ℤ) hc).trans ?_,
    (pow_dvd_pow (3 : ℤ) hd).trans ?_,
    (pow_dvd_pow (3 : ℤ) hd).trans (dvd_add (hd3.trans hd30) hr2_3),
    (pow_dvd_pow (5 : ℤ) hr).trans ?_,
    (pow_dvd_pow (5 : ℤ) hr).trans ?_⟩
  · rw [add_sub_assoc]; exact dvd_add (hd2.trans hd30) hr2_2
  · rw [add_sub_assoc]; exact dvd_add hd3 hr1_3
  · rw [add_sub_assoc]; exact dvd_add hd5 hr1_5
  · rw [add_sub_assoc]; exact dvd_add (hd5.trans hd30) hr2_5

private def crtLimitMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    cartanToPlane (![mkCartan (-3 / 2) (1 / 2) 1 (by ring),
      mkCartan (1 / 2) (-3 / 2) 1 (by ring)] j) i

private lemma crtLimitMatrix_entries :
    crtLimitMatrix 0 0 = 2 / Real.sqrt 2 ∧ crtLimitMatrix 0 1 = -2 / Real.sqrt 2 ∧
    crtLimitMatrix 1 0 = 3 / Real.sqrt 6 ∧ crtLimitMatrix 1 1 = 3 / Real.sqrt 6 := by
  simp only [crtLimitMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, cartanToPlane_apply_zero, cartanToPlane_apply_one,
    mkCartan_apply_zero, mkCartan_apply_one, mkCartan_apply_two]
  exact ⟨by ring, by ring, by ring, by ring⟩

private lemma det_crtLimitMatrix_pos : 0 < crtLimitMatrix.det := by
  obtain ⟨h00, h01, h10, h11⟩ := crtLimitMatrix_entries
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  have hsqrt : 0 < Real.sqrt 2 * Real.sqrt 6 := by positivity
  rw [show 2 / Real.sqrt 2 * (3 / Real.sqrt 6) - -2 / Real.sqrt 2 * (3 / Real.sqrt 6) =
    12 / (Real.sqrt 2 * Real.sqrt 6) by ring]
  positivity

private def crtLimitGL2 : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero crtLimitMatrix det_crtLimitMatrix_pos.ne'

private lemma det_crtLimitGL2_pos : 0 < crtLimitGL2.det.val := det_crtLimitMatrix_pos

private def crtLimitSL2 : SL(2, ℝ) :=
  gl2PosToSL2 crtLimitGL2 det_crtLimitGL2_pos

private lemma crtLimitSL2_apply (i j : Fin 2) :
    (crtLimitSL2 : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (Real.sqrt crtLimitMatrix.det)⁻¹ * crtLimitMatrix i j := by
  rw [crtLimitSL2, gl2PosToSL2_apply, GeneralLinearGroup.val_det_apply]; rfl

private def crtShapeSL2 (N : ℕ) : SL(2, ℝ) :=
  if hN : 40 ≤ N then
    let ha₁ := three_le_of_dukeThreshold_lt (dukeThreshold_lt_crtA1 hN)
    let ha₁₂ := lt_of_dukeThreshold_lt_sub (dukeThreshold_lt_crtA2_sub_crtA1 hN)
    gl2PosToSL2 (dukeShapeGL2 (crtA1 N) (crtA2 N) ha₁ ha₁₂) (det_dukeShapeGL2_pos ha₁ ha₁₂)
  else 1

private lemma abs_cartanToPlane_sub_le' (u v : CartanSubspace) (i : Fin 2) :
    |cartanToPlane u i - cartanToPlane v i| ≤ ‖u - v‖ := by
  rw [← Pi.sub_apply, ← map_sub]
  have h1 : |cartanToPlane (u - v) i| = |(cartanToEuclidean2 (u - v)).ofLp i| := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, cartanToPlane_apply_zero,
      cartanToEuclidean2_apply_zero, cartanToPlane_apply_one, cartanToEuclidean2_apply_one]
  rw [h1, ← cartanToEuclidean2.norm_map]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (cartanToEuclidean2 (u - v)) i

private lemma tendsto_crtLam :
    Tendsto (fun N : ℕ ↦ Real.log (crtA1 N : ℝ) / Real.log (crtA2 N : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hl30 : 0 < Real.log 30 := Real.log_pos (by norm_num)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hbound : Tendsto (fun N : ℕ ↦ Real.log 2 / (2 * Real.log 30) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hbound)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hp30 : (0 : ℝ) < (30 : ℝ) ^ N := by positivity
  have hp30_2 : (0 : ℝ) < (30 : ℝ) ^ (2 * N) := by positivity
  have ha1_lo : (N : ℝ) * Real.log 30 ≤ Real.log (crtA1 N : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log hp30 (crtA1_bounds N).1
  have ha1_hi : Real.log (crtA1 N : ℝ) ≤ (N : ℝ) * Real.log 30 + Real.log 2 := by
    have h := Real.log_le_log (hp30.trans_le (crtA1_bounds N).1) (crtA1_bounds N).2.le
    rwa [Real.log_mul two_ne_zero hp30.ne', Real.log_pow, add_comm] at h
  have ha2_lo : 2 * (N : ℝ) * Real.log 30 ≤ Real.log (crtA2 N : ℝ) := by
    have h := Real.log_le_log hp30_2 (crtA2_bounds N).1
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h; linarith
  have ha2_hi : Real.log (crtA2 N : ℝ) ≤ 2 * (N : ℝ) * Real.log 30 + Real.log 2 := by
    have h := Real.log_le_log (hp30_2.trans_le (crtA2_bounds N).1) (crtA2_bounds N).2.le
    rw [Real.log_mul two_ne_zero hp30_2.ne', Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  have hla2 : 0 < Real.log (crtA2 N : ℝ) := lt_of_lt_of_le (by positivity) ha2_lo
  have hA : 0 < (N : ℝ) * Real.log 30 := by positivity
  have hup : Real.log (crtA1 N : ℝ) / Real.log (crtA2 N : ℝ) - 1 / 2 ≤
      Real.log 2 / (2 * Real.log 30) / (N : ℝ) := by
    have h1 : Real.log (crtA1 N : ℝ) / Real.log (crtA2 N : ℝ) ≤
        ((N : ℝ) * Real.log 30 + Real.log 2) / (2 * (N : ℝ) * Real.log 30) :=
      div_le_div₀ (by positivity) ha1_hi (by positivity) ha2_lo
    have h2 : ((N : ℝ) * Real.log 30 + Real.log 2) / (2 * (N : ℝ) * Real.log 30) - 1 / 2 =
        Real.log 2 / (2 * Real.log 30) / (N : ℝ) := by
      field_simp [hN0.ne', hl30.ne']; ring
    linarith
  have hlo : -(Real.log 2 / (2 * Real.log 30) / (N : ℝ)) ≤
      Real.log (crtA1 N : ℝ) / Real.log (crtA2 N : ℝ) - 1 / 2 := by
    have h1 : (N : ℝ) * Real.log 30 / (2 * (N : ℝ) * Real.log 30 + Real.log 2) ≤
        Real.log (crtA1 N : ℝ) / Real.log (crtA2 N : ℝ) :=
      div_le_div₀ (hA.le.trans ha1_lo) ha1_lo hla2 ha2_hi
    have h2 : 1 / 2 - (N : ℝ) * Real.log 30 / (2 * (N : ℝ) * Real.log 30 + Real.log 2) =
        Real.log 2 / (2 * (2 * (N : ℝ) * Real.log 30 + Real.log 2)) := by
      field_simp [show 2 * (N : ℝ) * Real.log 30 + Real.log 2 ≠ 0 by positivity]; ring
    have h3 : Real.log 2 / (2 * (2 * (N : ℝ) * Real.log 30 + Real.log 2)) ≤
        Real.log 2 / (2 * Real.log 30) / (N : ℝ) := by
      rw [show Real.log 2 / (2 * Real.log 30) / (N : ℝ) =
        Real.log 2 / (2 * ((N : ℝ) * Real.log 30)) by field_simp [hN0.ne', hl30.ne']]
      exact div_le_div_of_nonneg_left hl2 (by positivity) (by linarith)
    linarith
  rw [Real.norm_eq_abs, abs_le]; exact ⟨hlo, hup⟩

private lemma tendsto_crtShapeSL2 :
    Tendsto crtShapeSL2 atTop (𝓝 crtLimitSL2) := by
  obtain ⟨C_shape, hC_pos, hshape⟩ := duke_shape_basis_approx
  let M_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun N ↦
    if hN : 40 ≤ N then
      let ha₁ := three_le_of_dukeThreshold_lt (dukeThreshold_lt_crtA1 hN)
      let ha₁₂ := lt_of_dukeThreshold_lt_sub (dukeThreshold_lt_crtA2_sub_crtA1 hN)
      (dukeShapeGL2 (crtA1 N) (crtA2 N) ha₁ ha₁₂ : Matrix (Fin 2) (Fin 2) ℝ)
    else crtLimitMatrix
  have hE_zero : Tendsto (fun N : ℕ ↦ max (1 / (crtA1 N : ℝ))
      (max (1 / (crtA2 N : ℝ))
        (1 / ((crtA2 N : ℝ) - (crtA1 N : ℝ)) + (crtA1 N : ℝ) / (crtA2 N : ℝ))))
      atTop (𝓝 0) := by
    have hgeom : Tendsto (fun N : ℕ ↦ (3 : ℝ) * (30 : ℝ)⁻¹ ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (30 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).const_mul 3
    refine squeeze_zero' ?_ ?_ hgeom
    · filter_upwards [eventually_ge_atTop 40] with N hN
      have ha1 : (0 : ℝ) < (crtA1 N : ℝ) :=
        lt_trans dukeThreshold_pos (dukeThreshold_lt_crtA1 hN)
      have ha12 : (0 : ℝ) < (crtA2 N : ℝ) - (crtA1 N : ℝ) :=
        lt_trans dukeThreshold_pos (dukeThreshold_lt_crtA2_sub_crtA1 hN)
      positivity
    · filter_upwards [eventually_ge_atTop 40] with N hN
      have hp30 : (0 : ℝ) < (30 : ℝ) ^ N := by positivity
      have hp30_2 : (0 : ℝ) < (30 : ℝ) ^ (2 * N) := by positivity
      have hp_le : (30 : ℝ) ^ N ≤ (30 : ℝ) ^ (2 * N) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 30) (by omega)
      have h1 : 1 / (crtA1 N : ℝ) ≤ (30 : ℝ)⁻¹ ^ N := by
        rw [inv_pow, ← one_div]; exact one_div_le_one_div_of_le hp30 (crtA1_bounds N).1
      have h2 : 1 / (crtA2 N : ℝ) ≤ (30 : ℝ)⁻¹ ^ N := by
        rw [inv_pow, ← one_div]
        exact one_div_le_one_div_of_le hp30 (hp_le.trans (crtA2_bounds N).1)
      have h3 : 1 / ((crtA2 N : ℝ) - (crtA1 N : ℝ)) ≤ (30 : ℝ)⁻¹ ^ N := by
        rw [inv_pow, ← one_div]
        have h3_le : (3 : ℝ) ≤ (30 : ℝ) ^ N := le_trans (by norm_num)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 30) (by omega : 1 ≤ N))
        have hsq : 3 * (30 : ℝ) ^ N ≤ (30 : ℝ) ^ (2 * N) := by
          rw [two_mul, pow_add]; nlinarith
        exact one_div_le_one_div_of_le hp30 (by linarith [(crtA1_bounds N).2, (crtA2_bounds N).1])
      have h4 : (crtA1 N : ℝ) / (crtA2 N : ℝ) ≤ 2 * (30 : ℝ)⁻¹ ^ N := by
        have hdiv : (crtA1 N : ℝ) / (crtA2 N : ℝ) ≤ (2 * (30 : ℝ) ^ N) / (30 : ℝ) ^ (2 * N) :=
          div_le_div₀ (by positivity) (crtA1_bounds N).2.le hp30_2 (crtA2_bounds N).1
        have heq : (2 * (30 : ℝ) ^ N) / (30 : ℝ) ^ (2 * N) = 2 * (30 : ℝ)⁻¹ ^ N := by
          rw [show (30 : ℝ) ^ (2 * N) = (30 : ℝ) ^ N * (30 : ℝ) ^ N by rw [two_mul, pow_add],
            inv_pow]
          field_simp [hp30.ne']
        exact hdiv.trans_eq heq
      have h30_nonneg : (0 : ℝ) ≤ (30 : ℝ)⁻¹ ^ N := by positivity
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hM_entry (i j : Fin 2) :
      Tendsto (fun N ↦ M_seq N i j) atTop (𝓝 (crtLimitMatrix i j)) := by
    let lam_n : ℕ → ℝ := fun N ↦ Real.log (crtA1 N : ℝ) / Real.log (crtA2 N : ℝ)
    let L_n : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun N ↦ Matrix.of fun a b : Fin 2 ↦
      cartanToPlane (![mkCartan (-1 - lam_n N) (lam_n N) 1 (by ring),
        mkCartan (lam_n N) (-1 - lam_n N) 1 (by ring)] b) a
    have hdiff_zero : Tendsto (fun N ↦ M_seq N i j - L_n N i j) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hE_zero.const_mul C_shape)
      filter_upwards [eventually_ge_atTop 40] with N hN
      have hta1 := dukeThreshold_lt_crtA1 hN
      have hta12 := dukeThreshold_lt_crtA2_sub_crtA1 hN
      have ha₁ := three_le_of_dukeThreshold_lt hta1
      have ha₁₂ := lt_of_dukeThreshold_lt_sub hta12
      obtain ⟨_, _, hb1, hb2⟩ := hshape (crtA1 N) (crtA2 N) ha₁ ha₁₂ hta1 hta12
      simp only [one_div] at hb1 hb2
      simp only [M_seq, hN, dite_true, L_n, Real.norm_eq_abs, dukeShapeGL2_apply,
        Matrix.of_apply]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb1 hb2 ⊢ <;>
        [exact (abs_cartanToPlane_sub_le' _ _ i).trans hb1;
         exact (abs_cartanToPlane_sub_le' _ _ i).trans hb2]
    have hL_tend : Tendsto (fun N ↦ L_n N i j) atTop (𝓝 (crtLimitMatrix i j)) := by
      have hlim_zero : Tendsto (fun N ↦ L_n N i j - crtLimitMatrix i j) atTop (𝓝 0) := by
        have hlam2 : Tendsto (fun N ↦ 2 * |lam_n N - 1 / 2|) atTop (𝓝 0) := by
          simpa using (tendsto_crtLam.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))).abs.const_mul 2
        refine squeeze_zero_norm ?_ hlam2
        intro N
        rw [Real.norm_eq_abs]
        obtain ⟨c00, c01, c10, c11⟩ := crtLimitMatrix_entries
        have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by simp
        have h1 : |2 * (lam_n N - 1 / 2) / Real.sqrt 2| ≤ 2 * |lam_n N - 1 / 2| := by
          rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
          exact (div_le_self (by positivity) hs2).trans_eq (by rw [abs_mul, abs_two])
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, L_n, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            cartanToPlane_apply_zero, cartanToPlane_apply_one, mkCartan_apply_zero,
            mkCartan_apply_one, mkCartan_apply_two, c00, c01, c10, c11]
        · rw [show (lam_n N - (-1 - lam_n N)) / Real.sqrt 2 - 2 / Real.sqrt 2 =
            2 * (lam_n N - 1 / 2) / Real.sqrt 2 by ring]
          exact h1
        · rw [show (-1 - lam_n N - lam_n N) / Real.sqrt 2 - -2 / Real.sqrt 2 =
            -(2 * (lam_n N - 1 / 2) / Real.sqrt 2) by ring, abs_neg]
          exact h1
        · norm_num [abs_nonneg]
        · norm_num [abs_nonneg]
      simpa using hlim_zero.add (tendsto_const_nhds (x := crtLimitMatrix i j))
    simpa using hdiff_zero.add hL_tend
  have hdet_tend : Tendsto (fun N ↦ (M_seq N).det) atTop (𝓝 crtLimitMatrix.det) :=
    (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hM_entry i j)
  rw [Matrix.SpecialLinearGroup.tendsto_iff_tendsto_apply]
  intro i j
  rw [crtLimitSL2_apply]
  refine Filter.Tendsto.congr' ?_
    (((Real.continuous_sqrt.continuousAt.tendsto.comp hdet_tend).inv₀
      (Real.sqrt_ne_zero'.mpr det_crtLimitMatrix_pos)).mul (hM_entry i j))
  filter_upwards [eventually_ge_atTop 40] with N hN
  simp only [Function.comp_apply, crtShapeSL2, M_seq, hN, dite_true, gl2PosToSL2_apply,
    GeneralLinearGroup.val_det_apply]

end CRTSequence

/-! ### 2. Main density theorems (Theorems 1.1, 1.2, 5.4, and Section 5.3) -/

section MainDensity

/-- **Section 5.3 Density**: the unit-lattice shapes of the $(2, 3, 5)$ suborders
$\mathcal{O}^{(a_{1,N}, a_{2,N})}_{c,d,r} = \mathbb{Z} + 2^c 3^d 5^r \mathcal{O}^{(a_{1,N},
a_{2,N})}$ ($N \ge 40$, $4 \le c \le N$, $2 \le d \le N$, $2 \le r \le N$) are dense in
$\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$. -/
theorem dense_dukeSuborder235_unit_shapes :
    Dense {x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 |
      ∃ (N c d r : ℕ) (hN : 40 ≤ N) (_ : 4 ≤ c) (_ : 2 ≤ d) (_ : 2 ≤ r)
        (_ : c ≤ N) (_ : d ≤ N) (_ : r ≤ N),
        have ha₁ : 3 ≤ crtA1 N := three_le_of_dukeThreshold_lt (dukeThreshold_lt_crtA1 hN)
        have ha₁₂ : crtA1 N < crtA2 N :=
          lt_of_dukeThreshold_lt_sub (dukeThreshold_lt_crtA2_sub_crtA1 hN)
        have hM : 2 ^ c * 3 ^ d * 5 ^ r ≠ 0 := by positivity
        cubicOrderUnitShape (dukeEmbeddings (crtA1 N) (crtA2 N) ha₁ ha₁₂)
          (intAddSmulOrder (dukeOrder (crtA1 N) (crtA2 N) ha₁ ha₁₂)
            (2 ^ c * 3 ^ d * 5 ^ r) hM) = x} := by
  rw [dense_iff_inter_open]
  intro U hU_open hU_ne
  obtain ⟨x, hxU⟩ := hU_ne
  let gSmith : SL(2, ℝ) := gl2PosToSL2 smithGL2 det_smithGL2_pos
  let g₀ : SL(2, ℝ) := crtLimitSL2 * gSmith
  let y : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 := g₀⁻¹ • x
  let φ : SL(2, ℝ) × (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) →
      SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 :=
    fun p ↦ (p.1 * gSmith) • p.2
  have hφ_cont : Continuous φ :=
    (continuous_fst.mul continuous_const).smul continuous_snd
  have hφ_xy : φ (crtLimitSL2, y) ∈ U := by
    simpa [φ, y, g₀, mul_smul] using hxU
  obtain ⟨V, W, hV_open, hW_open, hV_mem, hW_mem, hVW_sub⟩ :=
    isOpen_prod_iff.mp (hU_open.preimage hφ_cont) crtLimitSL2 y hφ_xy
  obtain ⟨z, hzW, c, d, r, hc, hd, hr, rfl⟩ :=
    dense_iff_inter_open.mp dense_auxLatticeShape235_ge_four_two_two W hW_open ⟨y, hW_mem⟩
  have hev_V : ∀ᶠ N in atTop, crtShapeSL2 N ∈ V :=
    tendsto_crtShapeSL2.eventually (hV_open.mem_nhds hV_mem)
  obtain ⟨N, hNV, hN⟩ :=
    (hev_V.and (eventually_ge_atTop (max 40 (max c (max d r))))).exists
  have hN40 : 40 ≤ N := le_trans (le_max_left _ _) hN
  have hcN : c ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hdN : d ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hrN : r ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hta1 := dukeThreshold_lt_crtA1 hN40
  have hta12 := dukeThreshold_lt_crtA2_sub_crtA1 hN40
  have ha₁ := three_le_of_dukeThreshold_lt hta1
  have ha₁₂ := lt_of_dukeThreshold_lt_sub hta12
  obtain ⟨h2_1, h2_2, h3_1, h3_2, h5_1, h5_2⟩ := crtA1_crtA2_congruences hcN hdN hrN
  have hM : 2 ^ c * 3 ^ d * 5 ^ r ≠ 0 := by positivity
  let shapePt := cubicOrderUnitShape (dukeEmbeddings (crtA1 N) (crtA2 N) ha₁ ha₁₂)
    (intAddSmulOrder (dukeOrder (crtA1 N) (crtA2 N) ha₁ ha₁₂) (2 ^ c * 3 ^ d * 5 ^ r) hM)
  have hshape_eq : shapePt = φ (crtShapeSL2 N, auxLatticeShape235 c d r) := by
    have hformula := cubicOrderUnitShape_dukeOrder_suborder235 hc hd (by omega : 1 ≤ r)
      ha₁ ha₁₂ hta1 hta12 h2_1 h2_2 h3_1 h3_2 h5_1 h5_2
    have hcN_eq : crtShapeSL2 N =
        gl2PosToSL2 (dukeShapeGL2 (crtA1 N) (crtA2 N) ha₁ ha₁₂)
          (det_dukeShapeGL2_pos ha₁ ha₁₂) := by
      simp only [crtShapeSL2, hN40, dite_true]
    exact hformula.trans (by simp [φ, gSmith, hcN_eq, mul_smul])
  refine ⟨shapePt, hshape_eq ▸ hVW_sub ⟨hNV, hzW⟩, ?_⟩
  exact ⟨N, c, d, r, hN40, hc, hd, hr, hcN, hdN, hrN, rfl⟩

/-- The unit-lattice shapes $\{[\psi_\sigma(\mathcal{O}^\times)]\}$ of all orders in totally
real cubic fields are dense in $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$. -/
theorem dense_cubicOrderUnitShape :
    Dense {x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 |
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K)
        (_ : Module.finrank ℚ K = 3) (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K),
        cubicOrderUnitShape σ O = x} := by
  refine Dense.mono ?_ dense_dukeSuborder235_unit_shapes
  rintro x ⟨N, c, d, r, hN, _, _, _, _, _, _, rfl⟩
  have ha₁ := three_le_of_dukeThreshold_lt (dukeThreshold_lt_crtA1 hN)
  have ha₁₂ := lt_of_dukeThreshold_lt_sub (dukeThreshold_lt_crtA2_sub_crtA1 hN)
  have hM : 2 ^ c * 3 ^ d * 5 ^ r ≠ 0 := by positivity
  exact ⟨DukeField (crtA1 N) (crtA2 N) ha₁ ha₁₂, inferInstance, inferInstance, inferInstance,
    finrank_dukeField _ _ ha₁ ha₁₂, dukeEmbeddings (crtA1 N) (crtA2 N) ha₁ ha₁₂,
    intAddSmulOrder (dukeOrder (crtA1 N) (crtA2 N) ha₁ ha₁₂) (2 ^ c * 3 ^ d * 5 ^ r) hM, rfl⟩

/-- The totally positive unit-lattice shapes $\{[\psi_\sigma(\mathcal{O}^{\times, +})]\}$ of all
orders in totally real cubic fields are dense in
$\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$ (Section 5.4). -/
theorem dense_cubicOrderPosUnitShape :
    Dense {x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 |
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K)
        (_ : Module.finrank ℚ K = 3) (σ : Fin 3 ≃ (K →+* ℝ)) (O : NumberFieldOrder K),
        cubicOrderPosUnitShape σ O = x} := by
  refine Dense.mono ?_ dense_dukeSuborder235_unit_shapes
  rintro x ⟨N, c, d, r, hN, hc, hd, hr, hcN, hdN, hrN, rfl⟩
  have hta1 := dukeThreshold_lt_crtA1 hN
  have hta12 := dukeThreshold_lt_crtA2_sub_crtA1 hN
  have ha₁ := three_le_of_dukeThreshold_lt hta1
  have ha₁₂ := lt_of_dukeThreshold_lt_sub hta12
  obtain ⟨h2_1, h2_2, h3_1, h3_2, h5_1, h5_2⟩ := crtA1_crtA2_congruences hcN hdN hrN
  have hM : 2 ^ c * 3 ^ d * 5 ^ r ≠ 0 := by positivity
  refine ⟨DukeField (crtA1 N) (crtA2 N) ha₁ ha₁₂, inferInstance, inferInstance, inferInstance,
    finrank_dukeField _ _ ha₁ ha₁₂, dukeEmbeddings (crtA1 N) (crtA2 N) ha₁ ha₁₂,
    intAddSmulOrder (dukeOrder (crtA1 N) (crtA2 N) ha₁ ha₁₂) (2 ^ c * 3 ^ d * 5 ^ r) hM, ?_⟩
  exact (duke_suborder235_pos_unit_shape_eq (by omega) (by omega) (by omega)
    ha₁ ha₁₂ hta1 hta12 h2_1 h2_2 h3_1 h3_2 h5_1 h5_2).symm

/-- **Theorem 1.1** (`\label{co:ds}`, lines 188–192): the shapes of periodic tori in the space of
Weyl chambers $M \backslash \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$ are dense in
$\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$. -/
theorem dense_periodicWeylTorus_shapes :
    Dense {x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 |
      ∃ (F : Set WeylChamberSpace) (hF : IsPeriodicWeylTorus F),
        IsCompact F ∧ weylTorusShape F hF = x} := by
  refine Dense.mono ?_ dense_cubicOrderUnitShape
  rintro x ⟨K, _, _, _, hK, σ, O, rfl⟩
  exact exists_periodicWeylTorus_with_shape hK σ O

/-- **Theorem 1.2 / Section 5.4 Theorem** (lines 203–205 and 1362–1364): the shapes of periodic
tori for the left diagonal action on $\mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$ are
dense in $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$. -/
theorem dense_periodicSL3Torus_shapes :
    Dense {x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 |
      ∃ (F : Set SL3Quotient) (hF : IsPeriodicSL3Torus F),
        IsCompact F ∧ sl3TorusShape F hF = x} := by
  refine Dense.mono ?_ dense_cubicOrderPosUnitShape
  rintro x ⟨K, _, _, _, hK, σ, O, rfl⟩
  exact exists_periodicSL3Torus_with_shape hK σ O

/-- Explicit non-vacuity witness: the $(2, 3, 5)$ suborder at $N = 40$, $(c, d, r) = (4, 2, 2)$
yields nonempty compact periodic tori in both `WeylChamberSpace` and `SL3Quotient` sharing the
same shape in $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$. -/
theorem exists_dukeSuborder235_periodicTori_witness :
    ∃ (F_W : Set WeylChamberSpace) (hW : IsPeriodicWeylTorus F_W)
      (F_S : Set SL3Quotient) (hS : IsPeriodicSL3Torus F_S),
      F_W.Nonempty ∧ F_S.Nonempty ∧ IsCompact F_W ∧ IsCompact F_S ∧
      weylTorusShape F_W hW = sl3TorusShape F_S hS := by
  have hN : (40 : ℕ) ≤ 40 := le_refl 40
  have hta1 := dukeThreshold_lt_crtA1 hN
  have hta12 := dukeThreshold_lt_crtA2_sub_crtA1 hN
  have ha₁ := three_le_of_dukeThreshold_lt hta1
  have ha₁₂ := lt_of_dukeThreshold_lt_sub hta12
  obtain ⟨h2_1, h2_2, h3_1, h3_2, h5_1, h5_2⟩ :=
    crtA1_crtA2_congruences (by decide : 4 ≤ 40) (by decide : 2 ≤ 40) (by decide : 2 ≤ 40)
  have hM : 2 ^ 4 * 3 ^ 2 * 5 ^ 2 ≠ 0 := by decide
  let O := intAddSmulOrder (dukeOrder (crtA1 40) (crtA2 40) ha₁ ha₁₂) (2 ^ 4 * 3 ^ 2 * 5 ^ 2) hM
  let σ := dukeEmbeddings (crtA1 40) (crtA2 40) ha₁ ha₁₂
  obtain ⟨b, hb⟩ := exists_oriented_order_basis (finrank_dukeField (crtA1 40) (crtA2 40) ha₁ ha₁₂)
    σ O
  refine ⟨cubicOrderWeylOrbit σ b hb, isPeriodicWeylTorus_cubicOrderWeylOrbit σ b hb,
    cubicOrderSL3Orbit σ b hb, isPeriodicSL3Torus_cubicOrderSL3Orbit σ b hb,
    ⟨weylMk (orderBasisSL3 σ b hb),
      (cubicOrderWeylOrbit_def σ b hb).symm ▸ MulAction.mem_orbit_self _⟩,
    ⟨QuotientGroup.mk (orderBasisSL3 σ b hb),
      (cubicOrderSL3Orbit_def σ b hb).symm ▸ MulAction.mem_orbit_self _⟩,
    isCompact_cubicOrderWeylOrbit σ b hb, isCompact_cubicOrderSL3Orbit σ b hb, ?_⟩
  rw [weylTorusShape_cubicOrderWeylOrbit, sl3TorusShape_cubicOrderSL3Orbit]
  exact duke_suborder235_pos_unit_shape_eq (by decide) (by decide) (by decide)
    ha₁ ha₁₂ hta1 hta12 h2_1 h2_2 h3_1 h3_2 h5_1 h5_2

end MainDensity

end Papers.arxiv_2502_12754
