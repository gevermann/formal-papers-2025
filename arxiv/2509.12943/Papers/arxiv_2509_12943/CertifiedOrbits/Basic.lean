module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Rat.Interval
public import PaperLib.Dynamics.DiscreteStability.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Certified Interval Arithmetic, Krawczyk, and MVT Certifiers for 3D Maps

This module builds on `PaperLib.Data.Rat.Interval.ScaledInterval` at precision $10^{-22}$
(`ivScaleNat = 10 ^ 22`, `ivScale = 10 ^ 22`), providing shared 3D interval vectors/matrices,
degree-8 trigonometric enclosures, kernel-decidable (`decide`) Krawczyk existence/uniqueness,
MVT exclusion, and shared `Fin`/period/chain helpers under standard Lean axioms.

## Main declarations

* Scale & `ScaledInterval` helpers: `ivScaleNat`, `ivScale`, `ivOfScaled`, `ivBall`, `ivOfRat`,
  `ivScaleInt`, `ivDivNat`, `ivDiv`, `ivAbsMax`, `ivAbsMin`, `ivWiden`, `pos_of_iv_lo_pos`,
  `neg_of_iv_hi_neg`, `mem_iv_of_Ioo_scaled`, `abs_lt_one_of_Ioo_scaled`,
  `one_lt_abs_of_Ioo_scaled`.
* Trigonometric enclosures: `ivPi`, `ivAltSeries8`, `ivCosSinDegU`, `ivCosSinDegFast`,
  `ivCosSinDegFast_mem`.
* 3D interval vectors/matrices, Krawczyk & MVT: `ScaledVec3`, `ScaledMat3`, `scaledVec3`,
  `scaledMat3`, `ivMat3DetInt`, `krawczykEps0`, `krawczykAlpha`,
  `existsUnique_fixedPt_of_ivKrawczyk`, `not_isFixedPt_of_scaledVec3`,
  `not_isFixedPt_in_ball_of_mvt`, `not_isFixedPt_in_ball_of_ivMVT`.
* Shared `Fin`/period/chain helpers: `finProdInt`, `finAllBool`, `tab10`, `get10`, `tab5`, `get5`,
  `jacobianMatrix_id`, `jacobianMatrix_iterate_succ`, `minimalPeriod_eq_five`,
  `minimalPeriod_eq_ten`.

## Source correspondence

* Rigorous numerical verification of fixed points and cycles in Sections 4 and 5 of S. Biswas,
  S. Banerjee, V. Avrutin, I. Sushko, *Doubling bifurcations of invariant closed curves in 3D
  maps*, `arXiv:2509.12943v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_12943

open Dynamics
open scoped InnerProductSpace Matrix

/-! ### Section 1: Fixed-scale (`10^22`) helpers on `ScaledInterval` -/

/-- Natural decimal scale factor $10^{22}$ for `ScaledInterval` arithmetic. -/
def ivScaleNat : ℕ := 10000000000000000000000
/-- Integer decimal scale factor $10^{22}$. -/
def ivScale : ℤ := 10000000000000000000000
theorem ivScaleNat_pos : 0 < ivScaleNat := by decide
theorem ivScaleNat_eq : ivScaleNat = 10 ^ 22 := by decide
lemma ivScale_def : ivScale = 10 ^ 22 := by decide
lemma ivScale_natCast : (ivScaleNat : ℤ) = ivScale := rfl
theorem ivScale_pos : (0 : ℤ) < ivScale := by decide
theorem ivScale_ne_zero : ivScale ≠ 0 := ivScale_pos.ne'
theorem ivScale_real_pos : (0 : ℝ) < (ivScale : ℝ) := by exact_mod_cast ivScale_pos
theorem ivScale_real_ne_zero : (ivScale : ℝ) ≠ 0 := ivScale_real_pos.ne'

private lemma ivScaleNat_real_eq : ((ivScaleNat : ℕ) : ℝ) = (ivScale : ℝ) := rfl

lemma ivMem_lo_le_hi {I : ScaledInterval} {x : ℝ} (hx : I.mem ivScaleNat x) : I.lo ≤ I.hi := by
  rw [ScaledInterval.mem_def, ivScaleNat_real_eq] at hx
  exact_mod_cast (div_le_div_iff_of_pos_right ivScale_real_pos).mp (hx.1.trans hx.2)

lemma ivMem_lo_div_le {I : ScaledInterval} {x : ℝ} (hx : I.mem ivScaleNat x) :
    (I.lo : ℝ) / ivScale ≤ x := hx.1

lemma ivMem_le_hi_div {I : ScaledInterval} {x : ℝ} (hx : I.mem ivScaleNat x) :
    x ≤ (I.hi : ℝ) / ivScale := hx.2

/-- Exact scaled singleton interval `[n / ivScale, n / ivScale]`. -/
def ivOfScaled (n : ℤ) : ScaledInterval := ⟨n, n⟩
lemma ivOfScaled_def (n : ℤ) : ivOfScaled n = ⟨n, n⟩ := rfl
theorem ivOfScaled_mem (n : ℤ) : (ivOfScaled n).mem ivScaleNat ((n : ℝ) / ivScale) := by
  rw [ivOfScaled_def, ScaledInterval.mem_def, ivScaleNat_real_eq]; exact ⟨le_rfl, le_rfl⟩

/-- Interval ball `[(center - rad) / ivScale, (center + rad) / ivScale]`. -/
def ivBall (center rad : ℤ) : ScaledInterval := ⟨center - rad, center + rad⟩
lemma ivBall_def (center rad : ℤ) : ivBall center rad = ⟨center - rad, center + rad⟩ := rfl
theorem mem_ivBall_iff {center rad : ℤ} {x : ℝ} :
    (ivBall center rad).mem ivScaleNat x ↔ |x - (center : ℝ) / ivScale| ≤ (rad : ℝ) / ivScale := by
  have hS := ivScale_real_pos
  rw [ivBall_def, ScaledInterval.mem_def, ivScaleNat_real_eq, abs_le]
  push_cast
  have heq1 : ((center : ℝ) - rad) / ivScale = (center : ℝ) / ivScale - (rad : ℝ) / ivScale := by
    ring
  have heq2 : ((center : ℝ) + rad) / ivScale = (center : ℝ) / ivScale + (rad : ℝ) / ivScale := by
    ring
  rw [heq1, heq2]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Outward-rounded rational interval enclosing `num / den` via `ScaledInterval.ofRat`. -/
def ivOfRat (num : ℤ) (den : ℕ) : ScaledInterval :=
  ScaledInterval.ofRat ivScaleNat (mkRat num den)
lemma ivOfRat_def (num : ℤ) (den : ℕ) :
    ivOfRat num den = ScaledInterval.ofRat ivScaleNat (mkRat num den) := rfl
theorem ivOfRat_mem (num : ℤ) {den : ℕ} (_hden : 0 < den) :
    (ivOfRat num den).mem ivScaleNat ((num : ℝ) / den) := by
  have hcast : ((mkRat num den : ℚ) : ℝ) = (num : ℝ) / den := by
    rw [Rat.mkRat_eq_div]; push_cast; rfl
  rw [ivOfRat_def, ← hcast]; exact ScaledInterval.mem_ofRat ivScaleNat_pos (mkRat num den)

/-- Exact integer scaling of a `ScaledInterval`. -/
def ivScaleInt (k : ℤ) (I : ScaledInterval) : ScaledInterval :=
  if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩
lemma ivScaleInt_def (k : ℤ) (I : ScaledInterval) :
    ivScaleInt k I = if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩ := rfl
theorem ivScaleInt_mem (k : ℤ) {I : ScaledInterval} {x : ℝ} (hx : I.mem ivScaleNat x) :
    (ivScaleInt k I).mem ivScaleNat ((k : ℝ) * x) := by
  rw [ScaledInterval.mem_def, ivScaleNat_real_eq] at hx
  rw [ivScaleInt_def, ScaledInterval.mem_def, ivScaleNat_real_eq]
  split_ifs with hk
  · have hkr : (0 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast; simp only [mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hkr, mul_le_mul_of_nonneg_left hx.2 hkr⟩
  · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hk).le
    push_cast; simp only [mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hkr, mul_le_mul_of_nonpos_left hx.1 hkr⟩

/-- Outward division of a `ScaledInterval` by a positive natural number `d`. -/
def ivDivNat (I : ScaledInterval) (d : ℕ) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv I.lo d, ScaledInterval.ceilDiv I.hi d⟩
lemma ivDivNat_def (I : ScaledInterval) (d : ℕ) :
    ivDivNat I d = ⟨ScaledInterval.floorDiv I.lo d, ScaledInterval.ceilDiv I.hi d⟩ := rfl
theorem ivDivNat_mem {I : ScaledInterval} {x : ℝ} (hx : I.mem ivScaleNat x) {d : ℕ}
    (hd : 0 < d) : (ivDivNat I d).mem ivScaleNat (x / d) := by
  have hdr : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [ivDivNat_def, ScaledInterval.mem_def, ivScaleNat_real_eq]
  rw [ScaledInterval.mem_def, ivScaleNat_real_eq] at hx
  have h1 := div_le_div_of_nonneg_right (ScaledInterval.floorDiv_le_div (a := I.lo) hd)
    ivScale_real_pos.le
  have h2 := div_le_div_of_nonneg_right (ScaledInterval.div_le_ceilDiv (a := I.hi) hd)
    ivScale_real_pos.le
  rw [div_right_comm] at h1 h2
  exact ⟨h1.trans (div_le_div_of_nonneg_right hx.1 hdr.le),
    (div_le_div_of_nonneg_right hx.2 hdr.le).trans h2⟩

/-- Totalized outward division via `ScaledInterval.div?`. -/
def ivDiv (I J : ScaledInterval) : ScaledInterval :=
  (I.div? ivScaleNat J).getD ⟨0, 0⟩
lemma ivDiv_def (I J : ScaledInterval) : ivDiv I J = (I.div? ivScaleNat J).getD ⟨0, 0⟩ := rfl
theorem ivDiv_mem_of_isSome {I J : ScaledInterval} {x y : ℝ} (hx : I.mem ivScaleNat x)
    (hy : J.mem ivScaleNat y) (hdiv : (I.div? ivScaleNat J).isSome = true) :
    (ivDiv I J).mem ivScaleNat (x / y) := by
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hdiv
  rw [ivDiv_def, hK, Option.getD_some]
  exact ScaledInterval.mem_div? ivScaleNat_pos hK hx hy

/-- Maximum scaled absolute value `max |I.lo| |I.hi|`. -/
def ivAbsMax (I : ScaledInterval) : ℤ := max |I.lo| |I.hi|
lemma ivAbsMax_def (I : ScaledInterval) : ivAbsMax I = max |I.lo| |I.hi| := rfl
theorem ivAbsMax_nonneg (I : ScaledInterval) : 0 ≤ ivAbsMax I :=
  le_max_of_le_left (abs_nonneg I.lo)
theorem abs_le_ivAbsMax_of_mem {I : ScaledInterval} {x : ℝ} (hx : I.mem ivScaleNat x) :
    (ivScale : ℝ) * |x| ≤ ivAbsMax I := by
  rw [ScaledInterval.mem_def, ivScaleNat_real_eq] at hx
  have hlo : (I.lo : ℝ) ≤ ivScale * x := mul_comm x _ ▸ (div_le_iff₀ ivScale_real_pos).mp hx.1
  have hhi : (ivScale : ℝ) * x ≤ I.hi := mul_comm x _ ▸ (le_div_iff₀ ivScale_real_pos).mp hx.2
  rw [← abs_of_pos ivScale_real_pos, ← abs_mul, abs_le]
  exact ⟨(by exact_mod_cast neg_le.mpr (le_trans (neg_le_abs I.lo) (le_max_left _ _)) :
      -(ivAbsMax I : ℝ) ≤ I.lo).trans hlo,
    hhi.trans (by exact_mod_cast le_trans (le_abs_self I.hi) (le_max_right _ _))⟩

/-- Minimum scaled distance of `I` from `0`. -/
def ivAbsMin (I : ScaledInterval) : ℤ := if 0 < I.lo then I.lo else if I.hi < 0 then -I.hi else 0
lemma ivAbsMin_def (I : ScaledInterval) :
    ivAbsMin I = if 0 < I.lo then I.lo else if I.hi < 0 then -I.hi else 0 := rfl
theorem ivAbsMin_nonneg (I : ScaledInterval) : 0 ≤ ivAbsMin I := by
  rw [ivAbsMin_def]; split_ifs <;> omega
theorem ivAbsMin_le_abs_of_mem {I : ScaledInterval} {x : ℝ} (hx : I.mem ivScaleNat x) :
    (ivAbsMin I : ℝ) ≤ ivScale * |x| := by
  rw [ScaledInterval.mem_def, ivScaleNat_real_eq] at hx
  have hlo : (I.lo : ℝ) ≤ ivScale * x := mul_comm x _ ▸ (div_le_iff₀ ivScale_real_pos).mp hx.1
  have hhi : (ivScale : ℝ) * x ≤ I.hi := mul_comm x _ ▸ (le_div_iff₀ ivScale_real_pos).mp hx.2
  rw [← abs_of_pos ivScale_real_pos, ← abs_mul, ivAbsMin_def]
  split_ifs
  · exact le_trans hlo (le_abs_self _)
  · push_cast; exact le_trans (neg_le_neg hhi) (neg_le_abs _)
  · push_cast; exact abs_nonneg _

/-- Widening a `ScaledInterval` outward by scaled integer radius `r`. -/
def ivWiden (I : ScaledInterval) (r : ℤ) : ScaledInterval := ⟨I.lo - r, I.hi + r⟩
lemma ivWiden_def (I : ScaledInterval) (r : ℤ) : ivWiden I r = ⟨I.lo - r, I.hi + r⟩ := rfl
theorem ivWiden_mem {I : ScaledInterval} {x y : ℝ} {r : ℤ} (hy : I.mem ivScaleNat y)
    (hxy : |x - y| ≤ (r : ℝ) / ivScale) : (ivWiden I r).mem ivScaleNat x := by
  rw [ScaledInterval.mem_def, ivScaleNat_real_eq] at hy
  rw [ivWiden_def, ScaledInterval.mem_def, ivScaleNat_real_eq]
  rcases abs_le.mp hxy with ⟨h1, h2⟩; push_cast
  have heq1 : ((I.lo : ℝ) - r) / ivScale = (I.lo : ℝ) / ivScale - (r : ℝ) / ivScale := by ring
  have heq2 : ((I.hi : ℝ) + r) / ivScale = (I.hi : ℝ) / ivScale + (r : ℝ) / ivScale := by ring
  rw [heq1, heq2]; exact ⟨by linarith, by linarith⟩

lemma pos_of_iv_lo_pos {I : ScaledInterval} {x : ℝ} (hx : I.mem ivScaleNat x) (hlo : 0 < I.lo) :
    0 < x :=
  (div_pos (by exact_mod_cast hlo) ivScale_real_pos).trans_le hx.1

lemma neg_of_iv_hi_neg {I : ScaledInterval} {x : ℝ} (hx : I.mem ivScaleNat x) (hhi : I.hi < 0) :
    x < 0 :=
  hx.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast hhi) ivScale_real_pos)

lemma mem_iv_of_Ioo_scaled {a b : ℤ} {r : ℝ}
    (hr : r ∈ Set.Ioo ((a : ℝ) / ivScale) ((b : ℝ) / ivScale)) :
    (⟨a, b⟩ : ScaledInterval).mem ivScaleNat r :=
  ⟨hr.1.le, hr.2.le⟩

lemma abs_lt_one_of_Ioo_scaled {u v : ℤ} {r : ℝ} (hu : -ivScale ≤ u) (hv : v ≤ ivScale)
    (hr : r ∈ Set.Ioo ((u : ℝ) / ivScale) ((v : ℝ) / ivScale)) : |r| < 1 := by
  have hS := ivScale_real_pos
  exact abs_lt.mpr
    ⟨((le_div_iff₀ hS).mpr (by rw [neg_one_mul]; exact_mod_cast hu)).trans_lt hr.1,
     hr.2.trans_le ((div_le_iff₀ hS).mpr (by rw [one_mul]; exact_mod_cast hv))⟩

lemma one_lt_abs_of_Ioo_scaled {u v : ℤ} {r : ℝ} (huv : v ≤ -ivScale ∨ ivScale ≤ u)
    (hr : r ∈ Set.Ioo ((u : ℝ) / ivScale) ((v : ℝ) / ivScale)) : 1 < |r| := by
  have hS := ivScale_real_pos; rw [lt_abs]
  rcases huv with hv | hu
  · have hhi : (v : ℝ) / ivScale ≤ -1 :=
      (div_le_iff₀ hS).mpr (by rw [neg_one_mul]; exact_mod_cast hv)
    exact Or.inr (by linarith [hr.2])
  · exact Or.inl (((le_div_iff₀ hS).mpr (by rw [one_mul]; exact_mod_cast hu)).trans_lt hr.1)

/-! ### Section 2: Certified $\pi$ and degree-8 trigonometric enclosures (`cosSinDegFast`) -/

/-- Certified 20-digit enclosure of $\pi$ scaled by $10^{22}$. -/
def ivPi : ScaledInterval := ⟨314159265358979323846 * 100, 314159265358979323847 * 100⟩
lemma ivPi_def : ivPi = ⟨314159265358979323846 * 100, 314159265358979323847 * 100⟩ := rfl
theorem ivPi_mem : ivPi.mem ivScaleNat Real.pi := by
  rw [ivPi_def, ScaledInterval.mem_def, ivScaleNat_real_eq, ivScale_def]
  have h1 := Real.pi_gt_d20; have h2 := Real.pi_lt_d20
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((10 ^ 22 : ℤ) : ℝ)),
    div_le_iff₀ (by positivity : (0 : ℝ) < ((10 ^ 22 : ℤ) : ℝ))]
  push_cast; constructor <;> linarith

/-- Balanced degree-8 alternating factorial series `∑_{j=0}^8 (-1)^j w^j / (2j + off)!`. -/
def ivAltSeries8 (w : ScaledInterval) (off : ℕ) : ScaledInterval :=
  let one := ScaledInterval.ofInt ivScaleNat 1
  let w2 := w.sq ivScaleNat; let w3 := w2.mul ivScaleNat w; let w4 := w2.sq ivScaleNat
  let w5 := w4.mul ivScaleNat w; let w6 := w4.mul ivScaleNat w2; let w7 := w6.mul ivScaleNat w
  let w8 := w4.sq ivScaleNat
  let t0 := (ivDivNat one (Nat.factorial off)).sub (ivDivNat w (Nat.factorial (2 + off)))
  let t1 := (ivDivNat w2 (Nat.factorial (4 + off))).sub (ivDivNat w3 (Nat.factorial (6 + off)))
  let t2 := (ivDivNat w4 (Nat.factorial (8 + off))).sub (ivDivNat w5 (Nat.factorial (10 + off)))
  let t3 := (ivDivNat w6 (Nat.factorial (12 + off))).sub (ivDivNat w7 (Nat.factorial (14 + off)))
  (t0.add t1).add (t2.add (t3.add (ivDivNat w8 (Nat.factorial (16 + off)))))

/-- Quarter-angle radian interval `(num / den) * π / 720`. -/
def ivCosSinDegU (num : ℤ) (den : ℕ) : ScaledInterval :=
  ivDivNat (ivDivNat ((ivOfRat num den).mul ivScaleNat ivPi) 180) 4
lemma ivCosSinDegU_def (num : ℤ) (den : ℕ) :
    ivCosSinDegU num den = ivDivNat (ivDivNat ((ivOfRat num den).mul ivScaleNat ivPi) 180) 4 := rfl

/-- Fast certified `(cos θ, sin θ)` enclosure for rational angle `num / den` in degrees. -/
def ivCosSinDegFast (num : ℤ) (den : ℕ) : ScaledInterval × ScaledInterval :=
  let u := ivCosSinDegU num den; let w := u.sq ivScaleNat
  let c0 := ivWiden (ivAltSeries8 w 0) 1; let s0 := ivWiden (u.mul ivScaleNat (ivAltSeries8 w 1)) 1
  let c1 := (c0.sq ivScaleNat).sub (s0.sq ivScaleNat)
  let s1 := ivScaleInt 2 (s0.mul ivScaleNat c0)
  ((c1.sq ivScaleNat).sub (s1.sq ivScaleNat), ivScaleInt 2 (s1.mul ivScaleNat c1))

private lemma ivAltSeries8_mem {w : ScaledInterval} {r : ℝ} (hw : w.mem ivScaleNat r) (off : ℕ) :
    (ivAltSeries8 w off).mem ivScaleNat
      (∑ j ∈ Finset.range 9, (-1 : ℝ) ^ j * r ^ j / ((2 * j + off).factorial : ℝ)) := by
  have hone : (ScaledInterval.ofInt ivScaleNat 1).mem ivScaleNat (1 : ℝ) := by
    simpa using ScaledInterval.mem_ofInt ivScaleNat_pos 1
  have pw {n : ℕ} {J : ScaledInterval} (hJ : J.mem ivScaleNat (r ^ n)) :
      (J.mul ivScaleNat w).mem ivScaleNat (r ^ (n + 1)) := by
    rw [pow_succ]; exact ScaledInterval.mem_mul ivScaleNat_pos hJ hw
  have pwa {a b : ℕ} {J K : ScaledInterval} (hJ : J.mem ivScaleNat (r ^ a))
      (hK : K.mem ivScaleNat (r ^ b)) : (J.mul ivScaleNat K).mem ivScaleNat (r ^ (a + b)) := by
    rw [pow_add]; exact ScaledInterval.mem_mul ivScaleNat_pos hJ hK
  have sqw {a : ℕ} {J : ScaledInterval} (hJ : J.mem ivScaleNat (r ^ a)) :
      (J.sq ivScaleNat).mem ivScaleNat (r ^ (a + a)) := by
    rw [← two_mul, pow_mul']; exact ScaledInterval.mem_sq ivScaleNat_pos hJ
  have h2 := ScaledInterval.mem_sq ivScaleNat_pos hw; have h3 := pw h2
  have h4 := sqw h2; have h5 := pw h4; have h6 := pwa h4 h2; have h7 := pw h6; have h8 := sqw h4
  have hsum : ∑ j ∈ Finset.range 9, (-1 : ℝ) ^ j * r ^ j / ((2 * j + off).factorial : ℝ) =
      ((1 / (Nat.factorial off : ℝ) - r / (Nat.factorial (2 + off) : ℝ)) +
        (r ^ 2 / (Nat.factorial (4 + off) : ℝ) - r ^ 3 / (Nat.factorial (6 + off) : ℝ))) +
      ((r ^ 4 / (Nat.factorial (8 + off) : ℝ) - r ^ 5 / (Nat.factorial (10 + off) : ℝ)) +
        ((r ^ 6 / (Nat.factorial (12 + off) : ℝ) - r ^ 7 / (Nat.factorial (14 + off) : ℝ)) +
          r ^ 8 / (Nat.factorial (16 + off) : ℝ))) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
      mul_zero]; ring
  rw [hsum]
  exact ScaledInterval.mem_add
    (ScaledInterval.mem_add
      (ScaledInterval.mem_sub (ivDivNat_mem hone (Nat.factorial_pos _))
        (ivDivNat_mem hw (Nat.factorial_pos _)))
      (ScaledInterval.mem_sub (ivDivNat_mem h2 (Nat.factorial_pos _))
        (ivDivNat_mem h3 (Nat.factorial_pos _))))
    (ScaledInterval.mem_add
      (ScaledInterval.mem_sub (ivDivNat_mem h4 (Nat.factorial_pos _))
        (ivDivNat_mem h5 (Nat.factorial_pos _)))
      (ScaledInterval.mem_add
        (ScaledInterval.mem_sub (ivDivNat_mem h6 (Nat.factorial_pos _))
          (ivDivNat_mem h7 (Nat.factorial_pos _)))
        (ivDivNat_mem h8 (Nat.factorial_pos _))))

private theorem complex_exp_bound_18 {u : ScaledInterval} {r : ℝ} (hu : u.mem ivScaleNat r)
    (hmax : 10 * ivAbsMax u ≤ 4 * ivScale) :
    |Real.cos r - ∑ j ∈ Finset.range 9, (-1 : ℝ) ^ j * (r ^ 2) ^ j / ((2 * j).factorial : ℝ)| ≤
        (1 : ℝ) / ivScale ∧
      |Real.sin r - r * ∑ j ∈ Finset.range 9,
          (-1 : ℝ) ^ j * (r ^ 2) ^ j / ((2 * j + 1).factorial : ℝ)| ≤
        (1 : ℝ) / ivScale := by
  have hS := ivScale_real_pos; have habs := abs_le_ivAbsMax_of_mem hu
  have hmax_r : (10 : ℝ) * ivAbsMax u ≤ 4 * ivScale := by exact_mod_cast hmax
  have hr_bd : |r| ≤ (2 : ℝ) / 5 := by nlinarith
  have hc_bd : ‖(r : ℂ) * Complex.I‖ ≤ 1 := by
    rw [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]; linarith
  have hcb := Complex.exp_bound hc_bd (n := 18) (by decide)
  rw [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs] at hcb
  have hpow : |r| ^ 18 ≤ ((2 : ℝ) / 5) ^ 18 := pow_le_pow_left₀ (abs_nonneg r) hr_bd 18
  have hok : (2 ^ 18 * 19 * ivScale : ℤ) ≤ (5 ^ 18 * Nat.factorial 18 * 18 : ℤ) := by decide
  have hbd : ‖Complex.exp ((r : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 18, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)‖ ≤
      (1 : ℝ) / ivScale := by
    refine hcb.trans ((mul_le_mul_of_nonneg_right hpow (by positivity)).trans ?_)
    rw [show ((2 : ℝ) / 5) ^ 18 *
          (((18 : ℕ).succ : ℝ) * ((Nat.factorial 18 : ℝ) * (18 : ℕ))⁻¹) =
          (2 ^ 18 * 19 : ℝ) / ((5 : ℝ) ^ 18 * (Nat.factorial 18 * 18 : ℕ)) by norm_num,
      div_le_div_iff₀ (by positivity) hS]
    have hrem : (2 ^ 18 * 19 : ℝ) * ivScale ≤ (5 ^ 18 * Nat.factorial 18 * 18 : ℕ) := by
      exact_mod_cast hok
    push_cast at hrem ⊢; linarith
  have hd : ∀ n : ℕ, ∑ m ∈ Finset.range (2 * n), ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      ∑ j ∈ Finset.range n, (((r : ℂ) * Complex.I) ^ (2 * j) / ((2 * j).factorial : ℂ) +
        ((r : ℂ) * Complex.I) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, add_assoc]
  have hexp18 : ∑ m ∈ Finset.range 18, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      ((∑ j ∈ Finset.range 9, (-1 : ℝ) ^ j * (r ^ 2) ^ j / ((2 * j).factorial : ℝ) : ℝ) : ℂ) +
      ((r * ∑ j ∈ Finset.range 9,
          (-1 : ℝ) ^ j * (r ^ 2) ^ j / ((2 * j + 1).factorial : ℝ) : ℝ) : ℂ) * Complex.I := by
    rw [show (18 : ℕ) = 2 * 9 by rfl, hd 9, Finset.sum_add_distrib]; push_cast
    rw [Finset.mul_sum, Finset.sum_mul]; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_pow, pow_mul, pow_mul, Complex.I_sq]; ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, pow_succ, pow_succ, pow_mul, pow_mul, Complex.I_sq]; ring
  have hre : (Complex.exp ((r : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 18, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      Real.cos r - ∑ j ∈ Finset.range 9,
        (-1 : ℝ) ^ j * (r ^ 2) ^ j / ((2 * j).factorial : ℝ) := by
    rw [Complex.exp_mul_I, hexp18, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
  have him : (Complex.exp ((r : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 18, ((r : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).im =
      Real.sin r -
        r * ∑ j ∈ Finset.range 9, (-1 : ℝ) ^ j * (r ^ 2) ^ j / ((2 * j + 1).factorial : ℝ) := by
    rw [Complex.exp_mul_I, hexp18, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
  exact ⟨by rw [← hre]; simpa using (Complex.abs_re_le_norm _).trans hbd,
    by rw [← him]; simpa using (Complex.abs_im_le_norm _).trans hbd⟩

/-- Soundness of `ivCosSinDegFast` whenever `0 < den` and `10 * ivAbsMax (ivCosSinDegU num den) ≤
4 * ivScale`. -/
theorem ivCosSinDegFast_mem (num : ℤ) {den : ℕ} (hden : 0 < den)
    (hmax : 10 * ivAbsMax (ivCosSinDegU num den) ≤ 4 * ivScale) :
    (ivCosSinDegFast num den).1.mem ivScaleNat (Real.cos (((num : ℝ) / den) * Real.pi / 180)) ∧
      (ivCosSinDegFast num den).2.mem ivScaleNat
        (Real.sin (((num : ℝ) / den) * Real.pi / 180)) := by
  let θ := ((num : ℝ) / den) * Real.pi / 180
  let r := θ / 4
  have hu : (ivCosSinDegU num den).mem ivScaleNat r := by
    simpa [ivCosSinDegU_def, θ, r, div_div, mul_comm] using ivDivNat_mem (ivDivNat_mem
      (ScaledInterval.mem_mul ivScaleNat_pos (ivOfRat_mem num hden) ivPi_mem)
      (by decide : 0 < 180)) (by decide : 0 < 4)
  obtain ⟨hc_bd, hs_bd⟩ := complex_exp_bound_18 hu hmax
  have hw := ScaledInterval.mem_sq ivScaleNat_pos hu
  have hc0 : (ivWiden (ivAltSeries8 ((ivCosSinDegU num den).sq ivScaleNat) 0) 1).mem ivScaleNat
      (Real.cos r) :=
    ivWiden_mem (by simpa using ivAltSeries8_mem hw 0) (by simpa using hc_bd)
  have hs0 : (ivWiden ((ivCosSinDegU num den).mul ivScaleNat
      (ivAltSeries8 ((ivCosSinDegU num den).sq ivScaleNat) 1)) 1).mem ivScaleNat (Real.sin r) :=
    ivWiden_mem (ScaledInterval.mem_mul ivScaleNat_pos hu (by simpa using ivAltSeries8_mem hw 1))
      (by simpa using hs_bd)
  have hc1 := ScaledInterval.mem_sub (ScaledInterval.mem_sq ivScaleNat_pos hc0)
    (ScaledInterval.mem_sq ivScaleNat_pos hs0)
  rw [← Real.cos_two_mul', show 2 * r = θ / 2 by dsimp [r]; ring] at hc1
  have hs1 := ivScaleInt_mem 2 (ScaledInterval.mem_mul ivScaleNat_pos hs0 hc0)
  rw [show ((2 : ℤ) : ℝ) * (Real.sin r * Real.cos r) = Real.sin (θ / 2) by
    have h2 := Real.sin_two_mul r; rw [show 2 * r = θ / 2 by dsimp [r]; ring] at h2
    rw [h2]; push_cast; ring] at hs1
  have hθc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa [show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul' (θ / 2)
  have hθs : Real.sin θ = ((2 : ℤ) : ℝ) * (Real.sin (θ / 2) * Real.cos (θ / 2)) := by
    have h2 := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2
    rw [h2]; push_cast; ring
  dsimp [ivCosSinDegFast]
  exact ⟨hθc ▸ ScaledInterval.mem_sub (ScaledInterval.mem_sq ivScaleNat_pos hc1)
      (ScaledInterval.mem_sq ivScaleNat_pos hs1),
    hθs ▸ ivScaleInt_mem 2 (ScaledInterval.mem_mul ivScaleNat_pos hs1 hc1)⟩

/-! ### Section 3: Packed 3D interval vectors/matrices, Krawczyk certifier, and MVT exclusion -/

/-- Packed 3-component `ScaledInterval` vector avoiding `Fin 3` closures in `decide`. -/
@[ext]
structure ScaledVec3 where
  /-- Coordinate 0 enclosure. -/
  x0 : ScaledInterval
  /-- Coordinate 1 enclosure. -/
  x1 : ScaledInterval
  /-- Coordinate 2 enclosure. -/
  x2 : ScaledInterval
  deriving DecidableEq, Repr

/-- Projection of `ScaledVec3` to `Fin 3 → ScaledInterval`. -/
def ScaledVec3.get (v : ScaledVec3) : Fin 3 → ScaledInterval
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2
/-- Real vector `i ↦ (x i : ℝ) / ivScale` represented by `x : Fin 3 → ℤ`. -/
noncomputable def scaledVec3 (x : Fin 3 → ℤ) : Fin 3 → ℝ := fun i ↦ (x i : ℝ) / ivScale
lemma scaledVec3_def (x : Fin 3 → ℤ) : scaledVec3 x = fun i ↦ (x i : ℝ) / ivScale := rfl
@[simp, grind =] lemma scaledVec3_apply (x : Fin 3 → ℤ) (i : Fin 3) :
    scaledVec3 x i = (x i : ℝ) / ivScale := rfl

/-- Coordinatewise enclosure of `x : Fin 3 → ℝ` inside `v : ScaledVec3`. -/
def ScaledVec3.mem (v : ScaledVec3) (x : Fin 3 → ℝ) : Prop :=
  v.x0.mem ivScaleNat (x 0) ∧ v.x1.mem ivScaleNat (x 1) ∧ v.x2.mem ivScaleNat (x 2)
lemma ScaledVec3.mem_def (v : ScaledVec3) (x : Fin 3 → ℝ) :
    v.mem x = (v.x0.mem ivScaleNat (x 0) ∧ v.x1.mem ivScaleNat (x 1) ∧
      v.x2.mem ivScaleNat (x 2)) := rfl
lemma ScaledVec3.mem_iff_forall {v : ScaledVec3} {x : Fin 3 → ℝ} :
    v.mem x ↔ ∀ i : Fin 3, (v.get i).mem ivScaleNat (x i) :=
  ⟨fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2],
   fun h ↦ ⟨h 0, h 1, h 2⟩⟩

/-- Exact scaled integer `ScaledVec3`. -/
def ScaledVec3.ofScaled (x : Fin 3 → ℤ) : ScaledVec3 :=
  ⟨⟨x 0, x 0⟩, ⟨x 1, x 1⟩, ⟨x 2, x 2⟩⟩
theorem ScaledVec3.ofScaled_mem (x : Fin 3 → ℤ) :
    (ScaledVec3.ofScaled x).mem (scaledVec3 x) :=
  ⟨ivOfScaled_mem (x 0), ivOfScaled_mem (x 1), ivOfScaled_mem (x 2)⟩

/-- Coordinatewise box around `x` of radius `delta`. -/
def ScaledVec3.ball (x : Fin 3 → ℤ) (delta : ℤ) : ScaledVec3 :=
  ⟨ivBall (x 0) delta, ivBall (x 1) delta, ivBall (x 2) delta⟩
theorem mem_closedBall_scaledVec3_iff_ball {x0 : Fin 3 → ℤ} {delta : ℤ} (hdelta : 0 ≤ delta)
    {y : Fin 3 → ℝ} :
    y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale) ↔
      (ScaledVec3.ball x0 delta).mem y := by
  have hr : (0 : ℝ) ≤ delta / ivScale := div_nonneg (by exact_mod_cast hdelta) ivScale_real_pos.le
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr, ScaledVec3.mem_iff_forall]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, scaledVec3_apply]
  fin_cases i <;> exact mem_ivBall_iff.symm

/-- Coordinatewise addition of `ScaledVec3`. -/
def ScaledVec3.add (u v : ScaledVec3) : ScaledVec3 :=
  ⟨u.x0.add v.x0, u.x1.add v.x1, u.x2.add v.x2⟩
theorem ScaledVec3.add_mem {u v : ScaledVec3} {x y : Fin 3 → ℝ} (hx : u.mem x) (hy : v.mem y) :
    (u.add v).mem (x + y) :=
  ⟨ScaledInterval.mem_add hx.1 hy.1, ScaledInterval.mem_add hx.2.1 hy.2.1,
   ScaledInterval.mem_add hx.2.2 hy.2.2⟩

/-- Coordinatewise subtraction of `ScaledVec3`. -/
def ScaledVec3.sub (u v : ScaledVec3) : ScaledVec3 :=
  ⟨u.x0.sub v.x0, u.x1.sub v.x1, u.x2.sub v.x2⟩
theorem ScaledVec3.sub_mem {u v : ScaledVec3} {x y : Fin 3 → ℝ} (hx : u.mem x) (hy : v.mem y) :
    (u.sub v).mem (x - y) :=
  ⟨ScaledInterval.mem_sub hx.1 hy.1, ScaledInterval.mem_sub hx.2.1 hy.2.1,
   ScaledInterval.mem_sub hx.2.2 hy.2.2⟩

/-- Interval Euclidean inner product of two `ScaledVec3` vectors. -/
def ScaledVec3.dot (u v : ScaledVec3) : ScaledInterval :=
  ((u.x0.mul ivScaleNat v.x0).add (u.x1.mul ivScaleNat v.x1)).add (u.x2.mul ivScaleNat v.x2)
theorem ScaledVec3.dot_mem_inner {u v : ScaledVec3} {x y : EuclideanSpace ℝ (Fin 3)}
    (hu : u.mem x.ofLp) (hv : v.mem y.ofLp) : (u.dot v).mem ivScaleNat (inner ℝ x y) := by
  have heq : inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp; ring
  rw [heq]
  exact ScaledInterval.mem_add
    (ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos hu.1 hv.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hu.2.1 hv.2.1))
    (ScaledInterval.mem_mul ivScaleNat_pos hu.2.2 hv.2.2)

/-- Certified integer sign (`1`, `-1`, or `0` if ambiguous) of `u.dot v`. -/
def ScaledVec3.stepSign (u v : ScaledVec3) : ℤ :=
  let d := u.dot v; if 0 < d.lo then 1 else if d.hi < 0 then -1 else 0

/-- Scaled sup-norm upper bound of a `ScaledVec3`. -/
def ScaledVec3.normInfBound (v : ScaledVec3) : ℤ :=
  max (ivAbsMax v.x0) (max (ivAbsMax v.x1) (ivAbsMax v.x2))
theorem ScaledVec3.normInfBound_nonneg (v : ScaledVec3) : 0 ≤ v.normInfBound :=
  le_max_of_le_left (ivAbsMax_nonneg v.x0)
theorem ScaledVec3.norm_le_normInfBound_of_mem {v : ScaledVec3} {x : Fin 3 → ℝ} (hx : v.mem x) :
    ‖x‖ ≤ (v.normInfBound : ℝ) / ivScale := by
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (by exact_mod_cast v.normInfBound_nonneg)
    ivScale_real_pos.le)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, le_div_iff₀' ivScale_real_pos]
  have hle : (ivAbsMax (v.get i) : ℝ) ≤ v.normInfBound := by
    exact_mod_cast (by fin_cases i <;>
      simp [ScaledVec3.normInfBound, ScaledVec3.get, le_max_iff] :
        ivAbsMax (v.get i) ≤ v.normInfBound)
  exact (abs_le_ivAbsMax_of_mem (ScaledVec3.mem_iff_forall.mp hx i)).trans hle

/-- Maximum over `i` of `ivAbsMin` (certified lower bound on `‖x‖`). -/
def ScaledVec3.absMinMax (v : ScaledVec3) : ℤ :=
  max (ivAbsMin v.x0) (max (ivAbsMin v.x1) (ivAbsMin v.x2))
theorem ScaledVec3.absMinMax_nonneg (v : ScaledVec3) : 0 ≤ v.absMinMax :=
  le_max_of_le_left (ivAbsMin_nonneg v.x0)
theorem ScaledVec3.exists_absMinMax_le_of_mem {v : ScaledVec3} {x : Fin 3 → ℝ} (hx : v.mem x) :
    ∃ i : Fin 3, (v.absMinMax : ℝ) / ivScale ≤ |x i| := by
  by_cases h0 : ivAbsMin v.x0 = v.absMinMax
  · exact ⟨0, (div_le_iff₀' ivScale_real_pos).mpr (h0 ▸ ivAbsMin_le_abs_of_mem hx.1)⟩
  · by_cases h1 : ivAbsMin v.x1 = v.absMinMax
    · exact ⟨1, (div_le_iff₀' ivScale_real_pos).mpr (h1 ▸ ivAbsMin_le_abs_of_mem hx.2.1)⟩
    · exact ⟨2, (div_le_iff₀' ivScale_real_pos).mpr
        ((by rw [ScaledVec3.absMinMax] at h0 h1 ⊢; omega : ivAbsMin v.x2 = v.absMinMax) ▸
          ivAbsMin_le_abs_of_mem hx.2.2)⟩

theorem ScaledVec3.ne_zero_of_absMinMax_pos {u : ScaledVec3} {x : Fin 3 → ℝ} (hx : u.mem x)
    (hpos : 0 < u.absMinMax) : x ≠ 0 := fun h0 ↦ by
  obtain ⟨i, hi⟩ := u.exists_absMinMax_le_of_mem hx
  have hlt : (0 : ℝ) < (u.absMinMax : ℝ) / ivScale :=
    div_pos (by exact_mod_cast hpos) ivScale_real_pos
  rw [h0, Pi.zero_apply, abs_zero] at hi; linarith

theorem ScaledVec3.ne_of_sub_absMinMax_pos {u v : ScaledVec3} {x y : Fin 3 → ℝ} (hx : u.mem x)
    (hy : v.mem y) (hpos : 0 < (u.sub v).absMinMax) : x ≠ y := fun hxy ↦
  (u.sub v).ne_zero_of_absMinMax_pos (u.sub_mem hx hy) hpos (sub_eq_zero.mpr hxy)

theorem ScaledVec3.vec_ne_zero {u : ScaledVec3} {x : Fin 3 → ℝ} (hu : u.mem x)
    (hpos : 0 < u.absMinMax) : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h0 ↦
  u.ne_zero_of_absMinMax_pos hu hpos (congrArg WithLp.ofLp h0)

/-- Packed $3 \times 3$ `ScaledInterval` matrix avoiding `Fin 3` closures in `decide`. -/
@[ext]
structure ScaledMat3 where
  /-- Row 0 enclosure. -/
  r0 : ScaledVec3
  /-- Row 1 enclosure. -/
  r1 : ScaledVec3
  /-- Row 2 enclosure. -/
  r2 : ScaledVec3
  deriving DecidableEq, Repr

/-- Projection of `ScaledMat3` to `Fin 3 → Fin 3 → ScaledInterval`. -/
def ScaledMat3.get (M : ScaledMat3) : Fin 3 → Fin 3 → ScaledInterval
  | 0 => M.r0.get | 1 => M.r1.get | 2 => M.r2.get

/-- Real matrix `(i, j) ↦ (B i j : ℝ) / ivScale` represented by `B : Fin 3 → Fin 3 → ℤ`. -/
noncomputable def scaledMat3 (B : Fin 3 → Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (B i j : ℝ) / ivScale
lemma scaledMat3_def (B : Fin 3 → Fin 3 → ℤ) :
    scaledMat3 B = Matrix.of fun i j ↦ (B i j : ℝ) / ivScale := rfl
@[simp, grind =] lemma scaledMat3_apply (B : Fin 3 → Fin 3 → ℤ) (i j : Fin 3) :
    scaledMat3 B i j = (B i j : ℝ) / ivScale := rfl

/-- Entrywise enclosure of `A : Matrix (Fin 3) (Fin 3) ℝ` inside `M : ScaledMat3`. -/
def ScaledMat3.mem (M : ScaledMat3) (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  M.r0.mem (A 0) ∧ M.r1.mem (A 1) ∧ M.r2.mem (A 2)
lemma ScaledMat3.mem_iff_forall {M : ScaledMat3} {A : Matrix (Fin 3) (Fin 3) ℝ} :
    M.mem A ↔ ∀ i j : Fin 3, (M.get i j).mem ivScaleNat (A i j) := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ ⟨ScaledVec3.mem_iff_forall.mpr (h 0),
    ScaledVec3.mem_iff_forall.mpr (h 1), ScaledVec3.mem_iff_forall.mpr (h 2)⟩⟩
  fin_cases i
  · exact ScaledVec3.mem_iff_forall.mp h.1 j
  · exact ScaledVec3.mem_iff_forall.mp h.2.1 j
  · exact ScaledVec3.mem_iff_forall.mp h.2.2 j

/-- Exact scaled integer `ScaledMat3`. -/
def ScaledMat3.ofScaled (B : Fin 3 → Fin 3 → ℤ) : ScaledMat3 :=
  ⟨⟨⟨B 0 0, B 0 0⟩, ⟨B 0 1, B 0 1⟩, ⟨B 0 2, B 0 2⟩⟩,
   ⟨⟨B 1 0, B 1 0⟩, ⟨B 1 1, B 1 1⟩, ⟨B 1 2, B 1 2⟩⟩,
   ⟨⟨B 2 0, B 2 0⟩, ⟨B 2 1, B 2 1⟩, ⟨B 2 2, B 2 2⟩⟩⟩
theorem ScaledMat3.ofScaled_mem (B : Fin 3 → Fin 3 → ℤ) :
    (ScaledMat3.ofScaled B).mem (scaledMat3 B) :=
  ⟨⟨ivOfScaled_mem _, ivOfScaled_mem _, ivOfScaled_mem _⟩,
   ⟨ivOfScaled_mem _, ivOfScaled_mem _, ivOfScaled_mem _⟩,
   ⟨ivOfScaled_mem _, ivOfScaled_mem _, ivOfScaled_mem _⟩⟩

/-- Identity `ScaledMat3`. -/
def ScaledMat3.id : ScaledMat3 :=
  ⟨⟨⟨ivScale, ivScale⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
   ⟨⟨0, 0⟩, ⟨ivScale, ivScale⟩, ⟨0, 0⟩⟩,
   ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨ivScale, ivScale⟩⟩⟩
theorem ScaledMat3.id_mem : ScaledMat3.id.mem (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  ScaledMat3.mem_iff_forall.mpr fun i j ↦ by
    rw [ScaledInterval.mem_def, ivScaleNat_real_eq]
    fin_cases i <;> fin_cases j <;>
      simp [ScaledMat3.get, ScaledMat3.id, ScaledVec3.get, div_self ivScale_real_ne_zero]

/-- Entrywise addition of `ScaledMat3`. -/
def ScaledMat3.add (M N : ScaledMat3) : ScaledMat3 :=
  ⟨M.r0.add N.r0, M.r1.add N.r1, M.r2.add N.r2⟩
theorem ScaledMat3.add_mem {M N : ScaledMat3} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : M.mem A) (hB : N.mem B) : (M.add N).mem (A + B) :=
  ⟨M.r0.add_mem hA.1 hB.1, M.r1.add_mem hA.2.1 hB.2.1, M.r2.add_mem hA.2.2 hB.2.2⟩

/-- Entrywise subtraction of `ScaledMat3`. -/
def ScaledMat3.sub (M N : ScaledMat3) : ScaledMat3 :=
  ⟨M.r0.sub N.r0, M.r1.sub N.r1, M.r2.sub N.r2⟩
theorem ScaledMat3.sub_mem {M N : ScaledMat3} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : M.mem A) (hB : N.mem B) : (M.sub N).mem (A - B) :=
  ⟨M.r0.sub_mem hA.1 hB.1, M.r1.sub_mem hA.2.1 hB.2.1, M.r2.sub_mem hA.2.2 hB.2.2⟩

/-- Matrix multiplication of `ScaledMat3`. -/
def ScaledMat3.mul (M N : ScaledMat3) : ScaledMat3 :=
  let row (r : ScaledVec3) : ScaledVec3 :=
    ⟨((r.x0.mul ivScaleNat N.r0.x0).add (r.x1.mul ivScaleNat N.r1.x0)).add
        (r.x2.mul ivScaleNat N.r2.x0),
     ((r.x0.mul ivScaleNat N.r0.x1).add (r.x1.mul ivScaleNat N.r1.x1)).add
        (r.x2.mul ivScaleNat N.r2.x1),
     ((r.x0.mul ivScaleNat N.r0.x2).add (r.x1.mul ivScaleNat N.r1.x2)).add
        (r.x2.mul ivScaleNat N.r2.x2)⟩
  ⟨row M.r0, row M.r1, row M.r2⟩

private lemma scaledMat3_mulRow_mem {r : ScaledVec3} {a : Fin 3 → ℝ} (ha : r.mem a)
    {N : ScaledMat3} {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : N.mem B) :
    ScaledVec3.mem
      ⟨((r.x0.mul ivScaleNat N.r0.x0).add (r.x1.mul ivScaleNat N.r1.x0)).add
          (r.x2.mul ivScaleNat N.r2.x0),
       ((r.x0.mul ivScaleNat N.r0.x1).add (r.x1.mul ivScaleNat N.r1.x1)).add
          (r.x2.mul ivScaleNat N.r2.x1),
       ((r.x0.mul ivScaleNat N.r0.x2).add (r.x1.mul ivScaleNat N.r1.x2)).add
          (r.x2.mul ivScaleNat N.r2.x2)⟩
      (fun j ↦ a 0 * B 0 j + a 1 * B 1 j + a 2 * B 2 j) :=
  ⟨ScaledInterval.mem_add
     (ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos ha.1 hB.1.1)
       (ScaledInterval.mem_mul ivScaleNat_pos ha.2.1 hB.2.1.1))
     (ScaledInterval.mem_mul ivScaleNat_pos ha.2.2 hB.2.2.1),
   ScaledInterval.mem_add
     (ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos ha.1 hB.1.2.1)
       (ScaledInterval.mem_mul ivScaleNat_pos ha.2.1 hB.2.1.2.1))
     (ScaledInterval.mem_mul ivScaleNat_pos ha.2.2 hB.2.2.2.1),
   ScaledInterval.mem_add
     (ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos ha.1 hB.1.2.2)
       (ScaledInterval.mem_mul ivScaleNat_pos ha.2.1 hB.2.1.2.2))
     (ScaledInterval.mem_mul ivScaleNat_pos ha.2.2 hB.2.2.2.2)⟩

theorem ScaledMat3.mul_mem {M N : ScaledMat3} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : M.mem A) (hB : N.mem B) : (M.mul N).mem (A * B) := by
  have hrow : ∀ i : Fin 3, (A * B) i = fun j ↦ A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j :=
    fun i ↦ funext fun j ↦ by rw [Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨hrow 0 ▸ scaledMat3_mulRow_mem hA.1 hB, hrow 1 ▸ scaledMat3_mulRow_mem hA.2.1 hB,
    hrow 2 ▸ scaledMat3_mulRow_mem hA.2.2 hB⟩

/-- Matrix-vector multiplication of `ScaledMat3` and `ScaledVec3`. -/
def ScaledMat3.mulVec (M : ScaledMat3) (v : ScaledVec3) : ScaledVec3 :=
  ⟨M.r0.dot v, M.r1.dot v, M.r2.dot v⟩
theorem ScaledMat3.mulVec_mem {M : ScaledMat3} {v : ScaledVec3}
    {A : Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ} (hA : M.mem A) (hx : v.mem x) :
    (M.mulVec v).mem (A *ᵥ x) := by
  have hrow : ∀ i : Fin 3, (A *ᵥ x) i = A i 0 * x 0 + A i 1 * x 1 + A i 2 * x 2 := fun i ↦ by
    simp [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_three]
  have hdot (r : ScaledVec3) {a : Fin 3 → ℝ} (ha : r.mem a) :
      (r.dot v).mem ivScaleNat (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) :=
    ScaledInterval.mem_add
      (ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos ha.1 hx.1)
        (ScaledInterval.mem_mul ivScaleNat_pos ha.2.1 hx.2.1))
      (ScaledInterval.mem_mul ivScaleNat_pos ha.2.2 hx.2.2)
  exact ⟨hrow 0 ▸ hdot M.r0 hA.1, hrow 1 ▸ hdot M.r1 hA.2.1, hrow 2 ▸ hdot M.r2 hA.2.2⟩

/-- Scaled `ℓ^1` row sum of `ScaledVec3`. -/
def ScaledVec3.sumAbsMax (v : ScaledVec3) : ℤ :=
  ivAbsMax v.x0 + ivAbsMax v.x1 + ivAbsMax v.x2
lemma ScaledVec3.sumAbsMax_nonneg (v : ScaledVec3) : 0 ≤ v.sumAbsMax :=
  add_nonneg (add_nonneg (ivAbsMax_nonneg v.x0) (ivAbsMax_nonneg v.x1)) (ivAbsMax_nonneg v.x2)

/-- Scaled `ℓ^1` row sum of `M : ScaledMat3` at row `i`. -/
def ScaledMat3.rowSum (M : ScaledMat3) : Fin 3 → ℤ
  | 0 => M.r0.sumAbsMax | 1 => M.r1.sumAbsMax | 2 => M.r2.sumAbsMax
theorem ScaledMat3.rowSum_nonneg (M : ScaledMat3) (i : Fin 3) : 0 ≤ M.rowSum i := by
  fin_cases i <;> exact ScaledVec3.sumAbsMax_nonneg _

/-- Scaled operator `∞`-norm bound of `M : ScaledMat3`. -/
def ScaledMat3.rowNormInfBound (M : ScaledMat3) : ℤ :=
  max M.r0.sumAbsMax (max M.r1.sumAbsMax M.r2.sumAbsMax)
theorem ScaledMat3.rowNormInfBound_nonneg (M : ScaledMat3) : 0 ≤ M.rowNormInfBound :=
  le_max_of_le_left M.r0.sumAbsMax_nonneg

/-- Operator norm bound for `Matrix.toLin' A` on `Fin 3 → ℝ` from row-wise `ℓ¹` bounds. -/
theorem opNorm_toLin'_le_of_rowSum_le {A : Matrix (Fin 3) (Fin 3) ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hrow : ∀ i : Fin 3, ∑ j, |A i j| ≤ α) :
    ‖(Matrix.toLin' A).toContinuousLinearMap‖ ≤ α := by
  refine ContinuousLinearMap.opNorm_le_bound _ hα fun x ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hα (norm_nonneg x))).mpr fun i ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Real.norm_eq_abs,
    Matrix.mulVec_apply, dotProduct]
  calc |∑ j : Fin 3, A i j * x j| ≤ ∑ j : Fin 3, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 3, |A i j| * |x j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin 3, |A i j| * ‖x‖ :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ = (∑ j : Fin 3, |A i j|) * ‖x‖ := (Finset.sum_mul ..).symm
    _ ≤ α * ‖x‖ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg x)

/-- Operator norm bound for `Matrix.toLin' A` from `ScaledMat3.mem M A`. -/
theorem opNorm_toLin'_le_of_scaledMat3 {M : ScaledMat3} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.mem A) :
    ‖(Matrix.toLin' A).toContinuousLinearMap‖ ≤ (M.rowNormInfBound : ℝ) / ivScale := by
  refine opNorm_toLin'_le_of_rowSum_le
    (div_nonneg (by exact_mod_cast M.rowNormInfBound_nonneg) ivScale_real_pos.le) fun i ↦ ?_
  rw [Fin.sum_univ_three, le_div_iff₀' ivScale_real_pos, mul_add, mul_add]
  have hAf := ScaledMat3.mem_iff_forall.mp hM
  have hrow : (M.rowSum i : ℝ) ≤ M.rowNormInfBound := by
    exact_mod_cast (by fin_cases i <;>
      simp [ScaledMat3.rowSum, ScaledMat3.rowNormInfBound, le_max_iff] :
        M.rowSum i ≤ M.rowNormInfBound)
  have hrsum : M.rowSum i = ivAbsMax (M.get i 0) + ivAbsMax (M.get i 1) +
      ivAbsMax (M.get i 2) := by
    fin_cases i <;> rfl
  rw [hrsum] at hrow; push_cast at hrow
  linarith [abs_le_ivAbsMax_of_mem (hAf i 0), abs_le_ivAbsMax_of_mem (hAf i 1),
    abs_le_ivAbsMax_of_mem (hAf i 2)]

/-- Exact scaled integer determinant of a $3 \times 3$ integer matrix `B`. -/
def ivMat3DetInt (B : Fin 3 → Fin 3 → ℤ) : ℤ :=
  B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) - B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) +
    B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0)
lemma ivMat3DetInt_def (B : Fin 3 → Fin 3 → ℤ) : ivMat3DetInt B =
    B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) - B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) +
      B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) := rfl
private theorem scaledMat3_det_eq (B : Fin 3 → Fin 3 → ℤ) :
    (scaledMat3 B).det = (ivMat3DetInt B : ℝ) / (ivScale : ℝ) ^ 3 := by
  rw [Matrix.det_fin_three]; simp only [scaledMat3_apply, ivMat3DetInt_def]
  push_cast; field_simp [ivScale_real_ne_zero]; ring

/-- Computable scaled residual norm bound `ε₀` in the Krawczyk certifier. -/
def krawczykEps0 (Bint : Fin 3 → Fin 3 → ℤ) (Fx0 : ScaledVec3) (x0 : Fin 3 → ℤ) : ℤ :=
  ((ScaledMat3.ofScaled Bint).mulVec (Fx0.sub (ScaledVec3.ofScaled x0))).normInfBound
lemma krawczykEps0_def (Bint : Fin 3 → Fin 3 → ℤ) (Fx0 : ScaledVec3) (x0 : Fin 3 → ℤ) :
    krawczykEps0 Bint Fx0 x0 =
      ((ScaledMat3.ofScaled Bint).mulVec (Fx0.sub (ScaledVec3.ofScaled x0))).normInfBound := rfl

/-- Computable scaled contraction factor `α` in the Krawczyk certifier. -/
def krawczykAlpha (Bint : Fin 3 → Fin 3 → ℤ) (Jbox : ScaledMat3) : ℤ :=
  (ScaledMat3.id.sub ((ScaledMat3.ofScaled Bint).mul (Jbox.sub ScaledMat3.id))).rowNormInfBound
lemma krawczykAlpha_def (Bint : Fin 3 → Fin 3 → ℤ) (Jbox : ScaledMat3) :
    krawczykAlpha Bint Jbox =
      (ScaledMat3.id.sub
        ((ScaledMat3.ofScaled Bint).mul (Jbox.sub ScaledMat3.id))).rowNormInfBound := rfl

private lemma toLin'_jacobianMatrix_clm (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (y : Fin 3 → ℝ) :
    fderiv ℝ F y = (Matrix.toLin' (Dynamics.jacobianMatrix F y)).toContinuousLinearMap := by
  ext v i; exact (congrFun (LinearMap.congr_fun (Dynamics.toLin'_jacobianMatrix F y) v) i).symm

/-- **Krawczyk / Banach Fixed-Point Certifier on $\mathbb{R}^3$.** -/
theorem existsUnique_fixedPt_of_ivKrawczyk
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hdiff : Differentiable ℝ F)
    (x0 : Fin 3 → ℤ) (delta : ℤ) (hdelta : 0 < delta)
    (Bint : Fin 3 → Fin 3 → ℤ) (Fx0 : ScaledVec3) (Jbox : ScaledMat3)
    (hFx0 : Fx0.mem (F (scaledVec3 x0)))
    (hJbox : ∀ y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale),
      Jbox.mem (Dynamics.jacobianMatrix F y))
    (hdet : ivMat3DetInt Bint ≠ 0)
    (hcontract : krawczykEps0 Bint Fx0 x0 * ivScale +
      krawczykAlpha Bint Jbox * delta < delta * ivScale) :
    ∃! x : Fin 3 → ℝ,
      x ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale) ∧
        Function.IsFixedPt F x := by
  have hS := ivScale_real_pos; let x0r := scaledVec3 x0; let r : ℝ := delta / ivScale
  let Br := scaledMat3 Bint; let Bop := (Matrix.toLin' Br).toContinuousLinearMap
  let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y ↦ y - Bop (F y - y)
  have hr_pos : 0 < r := div_pos (by exact_mod_cast hdelta) hS
  have hBr_unit : IsUnit Br.det := by
    rw [isUnit_iff_ne_zero, scaledMat3_det_eq]
    exact div_ne_zero (by exact_mod_cast hdet) (pow_ne_zero 3 hS.ne')
  have hT_fp : ∀ y : Fin 3 → ℝ, T y = y ↔ Function.IsFixedPt F y := fun y ↦ by
    change y - Bop (F y - y) = y ↔ F y = y; rw [sub_eq_self]; constructor
    · intro hB
      have hinv := congrArg (fun v ↦ Br⁻¹ *ᵥ v) (by simpa [Bop, Matrix.toLin'_apply] using hB :
        Br *ᵥ (F y - y) = 0)
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Br hBr_unit,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact sub_eq_zero.mp hinv
    · intro hFy; simp [hFy]
  have hT_diff : ∀ y : Fin 3 → ℝ, HasFDerivAt T
      ((Matrix.toLin' (1 - Br * (Dynamics.jacobianMatrix F y - 1))).toContinuousLinearMap) y := by
    intro y
    have hFy : HasFDerivAt F
        ((Matrix.toLin' (Dynamics.jacobianMatrix F y)).toContinuousLinearMap) y := by
      rw [← toLin'_jacobianMatrix_clm F y]; exact (hdiff y).hasFDerivAt
    have hcomp := (hasFDerivAt_id y).sub (Bop.hasFDerivAt.comp y (hFy.sub (hasFDerivAt_id y)))
    rwa [show ContinuousLinearMap.id ℝ (Fin 3 → ℝ) -
        Bop.comp ((Matrix.toLin' (Dynamics.jacobianMatrix F y)).toContinuousLinearMap -
          ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) =
        (Matrix.toLin' (1 - Br * (Dynamics.jacobianMatrix F y - 1))).toContinuousLinearMap by
      ext v; simp [Bop, Matrix.toLin'_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec]] at hcomp
  let alpha : ℤ := krawczykAlpha Bint Jbox; let eps0 : ℤ := krawczykEps0 Bint Fx0 x0
  have halpha_nn : 0 ≤ alpha := ScaledMat3.rowNormInfBound_nonneg _
  have halpha_lt_S : alpha < ivScale := by
    have : 0 ≤ eps0 := ScaledVec3.normInfBound_nonneg _
    have : alpha * delta < delta * ivScale := by nlinarith [ivScale_pos]
    nlinarith
  let K : NNReal := ⟨(alpha : ℝ) / ivScale, div_nonneg (by exact_mod_cast halpha_nn) hS.le⟩
  have hT_lip : ∀ y ∈ Metric.closedBall x0r r, ∀ z ∈ Metric.closedBall x0r r,
      ‖T y - T z‖ ≤ (K : ℝ) * ‖y - z‖ := fun y hy z hz ↦
    (convex_closedBall x0r r).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ (hT_diff u).differentiableAt) (fun u hu ↦ by
        rw [(hT_diff u).fderiv]
        exact opNorm_toLin'_le_of_scaledMat3 (ScaledMat3.sub_mem ScaledMat3.id_mem
          (ScaledMat3.mul_mem (ScaledMat3.ofScaled_mem Bint)
            (ScaledMat3.sub_mem (hJbox u hu) ScaledMat3.id_mem)))) hz hy
  have hTx0_bd : ‖T x0r - x0r‖ ≤ (eps0 : ℝ) / ivScale := by
    rw [show T x0r - x0r = -(Br *ᵥ (F x0r - x0r)) by simp [T, Bop, Matrix.toLin'_apply], norm_neg]
    exact ScaledVec3.norm_le_normInfBound_of_mem (ScaledMat3.mulVec_mem
      (ScaledMat3.ofScaled_mem Bint) (ScaledVec3.sub_mem hFx0 (ScaledVec3.ofScaled_mem x0)))
  have hmaps : ∀ y ∈ Metric.closedBall x0r r, T y ∈ Metric.closedBall x0r r := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    have hbound : (K : ℝ) * r + (eps0 : ℝ) / ivScale ≤ r := by
      calc ((alpha : ℝ) / ivScale) * ((delta : ℝ) / ivScale) + (eps0 : ℝ) / ivScale
          = ((eps0 : ℝ) * ivScale + (alpha : ℝ) * delta) / (ivScale : ℝ) ^ 2 := by
              field_simp [hS.ne']; ring
        _ ≤ (delta * ivScale) / (ivScale : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcontract.le :
              ((eps0 : ℝ) * ivScale + (alpha : ℝ) * delta) ≤ delta * ivScale) (by positivity)
        _ = (delta : ℝ) / ivScale := by field_simp [hS.ne']
    exact (by simpa [sub_add_sub_cancel] using norm_add_le (T y - T x0r) (T x0r - x0r) :
      ‖T y - x0r‖ ≤ ‖T y - T x0r‖ + ‖T x0r - x0r‖).trans
      ((add_le_add (hT_lip y (by rwa [Metric.mem_closedBall, dist_eq_norm]) x0r
        (Metric.mem_closedBall_self hr_pos.le)) hTx0_bd).trans
        ((add_le_add (mul_le_mul_of_nonneg_left hy K.coe_nonneg) le_rfl).trans hbound))
  let s := Metric.closedBall x0r r
  have : Nonempty s := ⟨⟨x0r, Metric.mem_closedBall_self hr_pos.le⟩⟩
  have : CompleteSpace s := Metric.isClosed_closedBall.completeSpace_coe
  let Ts : s → s := fun y ↦ ⟨T y.1, hmaps y.1 y.2⟩
  have hTs_ctr : ContractingWith K Ts :=
    ⟨(div_lt_one hS).mpr (by exact_mod_cast halpha_lt_S),
      LipschitzWith.of_dist_le_mul fun y z ↦ hT_lip y.1 y.2 z.1 z.2⟩
  refine ⟨(hTs_ctr.fixedPoint Ts).1, ⟨(hTs_ctr.fixedPoint Ts).2,
    (hT_fp _).mp (congrArg Subtype.val hTs_ctr.fixedPoint_isFixedPt)⟩, fun y ⟨hy_b, hy_fp⟩ ↦ ?_⟩
  exact congrArg Subtype.val (hTs_ctr.fixedPoint_unique (Subtype.ext ((hT_fp y).mpr hy_fp) :
    Function.IsFixedPt Ts ⟨y, hy_b⟩))

/-- Pointwise fixed-point refutation when a coordinate residual has positive `ivAbsMin`. -/
theorem not_isFixedPt_of_scaledVec3 {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    {Fp pv : ScaledVec3} (hFp : Fp.mem (F p)) (hp : pv.mem p)
    (hpos : 0 < (Fp.sub pv).absMinMax) : ¬ Function.IsFixedPt F p := fun hfp ↦
  (Fp.sub pv).ne_zero_of_absMinMax_pos (Fp.sub_mem hFp hp) hpos (sub_eq_zero.mpr hfp.eq)

/-- Real MVT fixed-point exclusion inside `Metric.closedBall x0r r`. -/
theorem not_isFixedPt_in_ball_of_mvt
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hdiff : Differentiable ℝ F)
    (x0r : Fin 3 → ℝ) (r lb L : ℝ) (hr : 0 < r)
    (hlb : ∃ i : Fin 3, lb ≤ |(F x0r - x0r) i|)
    (hJ : ∀ y ∈ Metric.closedBall x0r r,
      ‖(Matrix.toLin' (Dynamics.jacobianMatrix F y - 1)).toContinuousLinearMap‖ ≤ L)
    (hlt : L * r < lb) : ∀ y ∈ Metric.closedBall x0r r, ¬ Function.IsFixedPt F y := by
  intro y hy hfp; let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z ↦ F z - z
  have hmvt : ‖(F y - y) - (F x0r - x0r)‖ ≤ L * ‖y - x0r‖ :=
    (convex_closedBall x0r r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hdiff z).sub differentiableAt_id) (fun z hz ↦ by
        have hfd := ((hdiff z).hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
        change fderiv ℝ g z = _ at hfd
        rw [show fderiv ℝ (F - id) z = fderiv ℝ g z from rfl, hfd, toLin'_jacobianMatrix_clm F z,
          show (Matrix.toLin' (Dynamics.jacobianMatrix F z)).toContinuousLinearMap -
              ContinuousLinearMap.id ℝ (Fin 3 → ℝ) =
              (Matrix.toLin' (Dynamics.jacobianMatrix F z - 1)).toContinuousLinearMap by
            ext v; simp [Matrix.toLin'_apply]]
        exact hJ z hz) (Metric.mem_closedBall_self hr.le) hy
  rw [show (F y - y) - (F x0r - x0r) = -(F x0r - x0r) by simp [Function.IsFixedPt.eq hfp],
    norm_neg] at hmvt
  obtain ⟨i, hi⟩ := hlb
  have hcoord : |(F x0r - x0r) i| ≤ ‖F x0r - x0r‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (F x0r - x0r) i
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hL_nn : 0 ≤ L := (norm_nonneg _).trans (hJ x0r (Metric.mem_closedBall_self hr.le))
  linarith [mul_le_mul_of_nonneg_left hy hL_nn]

/-- Interval-certified MVT fixed-point exclusion inside
`Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale)`. -/
theorem not_isFixedPt_in_ball_of_ivMVT
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hdiff : Differentiable ℝ F)
    (x0 : Fin 3 → ℤ) (delta : ℤ) (hdelta : 0 < delta)
    (Fx0 : ScaledVec3) (Jbox : ScaledMat3)
    (hFx0 : Fx0.mem (F (scaledVec3 x0)))
    (hJbox : ∀ y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale),
      Jbox.mem (Dynamics.jacobianMatrix F y))
    (hmvt : (Jbox.sub ScaledMat3.id).rowNormInfBound * delta <
      (Fx0.sub (ScaledVec3.ofScaled x0)).absMinMax * ivScale) :
    ∀ y ∈ Metric.closedBall (scaledVec3 x0) ((delta : ℝ) / ivScale),
      ¬ Function.IsFixedPt F y := by
  have hS := ivScale_real_pos
  refine not_isFixedPt_in_ball_of_mvt hdiff (scaledVec3 x0) (delta / ivScale)
    (((Fx0.sub (ScaledVec3.ofScaled x0)).absMinMax : ℝ) / ivScale)
    (((Jbox.sub ScaledMat3.id).rowNormInfBound : ℝ) / ivScale)
    (div_pos (by exact_mod_cast hdelta) hS)
    ((Fx0.sub (ScaledVec3.ofScaled x0)).exists_absMinMax_le_of_mem
      (ScaledVec3.sub_mem hFx0 (ScaledVec3.ofScaled_mem x0)))
    (fun y hy ↦
      opNorm_toLin'_le_of_scaledMat3 (ScaledMat3.sub_mem (hJbox y hy) ScaledMat3.id_mem)) ?_
  calc (((Jbox.sub ScaledMat3.id).rowNormInfBound : ℝ) / ivScale) * (delta / ivScale)
      = (((Jbox.sub ScaledMat3.id).rowNormInfBound : ℝ) * delta) / (ivScale : ℝ) ^ 2 := by ring
    _ < (((Fx0.sub (ScaledVec3.ofScaled x0)).absMinMax : ℝ) * ivScale) / (ivScale : ℝ) ^ 2 :=
      div_lt_div_of_pos_right (by exact_mod_cast hmvt) (pow_pos hS 2)
    _ = ((Fx0.sub (ScaledVec3.ofScaled x0)).absMinMax : ℝ) / ivScale := by field_simp [hS.ne']

/-! ### Section 4: Shared `Fin`, period, and Jacobian chain-rule helpers -/

/-- Recursive `Fin n` integer product for fast kernel reduction. -/
def finProdInt : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 1
  | k + 1, g => g 0 * finProdInt k (fun i ↦ g i.succ)

/-- Equivalence between `finProdInt` and `Finset.prod` over `Fin n`. -/
lemma finProdInt_eq_prod : ∀ (n : ℕ) (g : Fin n → ℤ),
    finProdInt n g = ∏ i : Fin n, g i
  | 0, _ => by simp [finProdInt]
  | k + 1, g => by rw [finProdInt, Fin.prod_univ_succ, ← finProdInt_eq_prod]

/-- Recursive `Fin n` boolean conjunction for fast kernel reduction. -/
def finAllBool : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | k + 1, g => g 0 && finAllBool k (fun i ↦ g i.succ)

/-- Characterization of `finAllBool n g = true` as universal truth over `Fin n`. -/
lemma finAllBool_eq_true_iff : ∀ (n : ℕ) (g : Fin n → Bool),
    finAllBool n g = true ↔ ∀ i : Fin n, g i = true
  | 0, _ => ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ rfl⟩
  | k + 1, g => by
      simp only [finAllBool, Bool.and_eq_true, finAllBool_eq_true_iff k]
      exact ⟨fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i, fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩

/-- Memoize a `Fin 10 → α` table into nested tuples. -/
def tab10 {α : Type*} (f : Fin 10 → α) : (α × α × α × α × α) × (α × α × α × α × α) :=
  ((f 0, f 1, f 2, f 3, f 4), (f 5, f 6, f 7, f 8, f 9))

/-- Projection from a 10-tuple by `k : Fin 10`. -/
def get10 {α : Type*} (t : (α × α × α × α × α) × (α × α × α × α × α)) : Fin 10 → α
  | ⟨0, _⟩ => t.1.1 | ⟨1, _⟩ => t.1.2.1 | ⟨2, _⟩ => t.1.2.2.1 | ⟨3, _⟩ => t.1.2.2.2.1
  | ⟨4, _⟩ => t.1.2.2.2.2 | ⟨5, _⟩ => t.2.1 | ⟨6, _⟩ => t.2.2.1 | ⟨7, _⟩ => t.2.2.2.1
  | ⟨8, _⟩ => t.2.2.2.2.1 | ⟨9, _⟩ => t.2.2.2.2.2

/-- Soundness of `get10 (tab10 f) k`. -/
lemma get10_tab10 {α : Type*} (f : Fin 10 → α) (k : Fin 10) :
    get10 (tab10 f) k = f k := by fin_cases k <;> rfl

/-- Memoize a `Fin 5 → α` table into a 5-tuple. -/
def tab5 {α : Type*} (f : Fin 5 → α) : α × α × α × α × α := (f 0, f 1, f 2, f 3, f 4)

/-- Projection from a 5-tuple by `k : Fin 5`. -/
def get5 {α : Type*} (t : α × α × α × α × α) : Fin 5 → α
  | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1 | ⟨3, _⟩ => t.2.2.2.1 | ⟨4, _⟩ => t.2.2.2.2

/-- Soundness of `get5 (tab5 f) k`. -/
lemma get5_tab5 {α : Type*} (f : Fin 5 → α) (k : Fin 5) :
    get5 (tab5 f) k = f k := by fin_cases k <;> rfl

/-- Coordinate Jacobian matrix of `id` on `Fin 3 → ℝ`. -/
lemma jacobianMatrix_id (x : Fin 3 → ℝ) : Dynamics.jacobianMatrix id x = 1 := by
  refine Dynamics.jacobianMatrix_eq_of_hasFDerivAt ?_
  have hid : (Matrix.toLin' (1 : Matrix (Fin 3) (Fin 3) ℝ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by ext v i; simp
  rw [hid]; exact hasFDerivAt_id x

/-- Chain rule for `Dynamics.jacobianMatrix (F^[k + 1])`. -/
lemma jacobianMatrix_iterate_succ {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hdiff : Differentiable ℝ F) (k : ℕ) (x : Fin 3 → ℝ) :
    Dynamics.jacobianMatrix (F^[k + 1]) x =
      Dynamics.jacobianMatrix F ((F^[k]) x) * Dynamics.jacobianMatrix (F^[k]) x := by
  refine Dynamics.jacobianMatrix_eq_of_hasFDerivAt ?_; rw [Function.iterate_succ']
  refine (((hdiff ((F^[k]) x)).hasFDerivAt.comp x (hdiff.iterate k x).hasFDerivAt).congr_fderiv ?_)
  ext v; simp [toLin'_jacobianMatrix_clm, Matrix.toLin'_apply, Matrix.mulVec_mulVec]

/-- Minimal period `5` from `(f^[5]) x = x` and `f x ≠ x`. -/
lemma minimalPeriod_eq_five {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hp5 : (f^[5]) x = x) (hne1 : f x ≠ x) : Function.minimalPeriod f x = 5 := by
  have hper : Function.IsPeriodicPt f 5 x := hp5; let d := Function.minimalPeriod f x
  change d = 5; have hpos : 0 < d := hper.minimalPeriod_pos (by decide)
  have hdvd : d ∣ 5 := hper.minimalPeriod_dvd; have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hdvd
  have hit : f^[d] x = x := Function.iterate_minimalPeriod
  interval_cases d <;>
    first | exact False.elim (hne1 (by simpa using hit)) | (norm_num at hdvd; done) | rfl

/-- Minimal period `10` from `(f^[10]) x = x` and non-periodicity at `1, 2, 5`. -/
lemma minimalPeriod_eq_ten {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hp10 : (f^[10]) x = x) (hne1 : f x ≠ x) (hne2 : (f^[2]) x ≠ x) (hne5 : (f^[5]) x ≠ x) :
    Function.minimalPeriod f x = 10 := by
  have hper : Function.IsPeriodicPt f 10 x := hp10; let d := Function.minimalPeriod f x
  change d = 10; have hpos : 0 < d := hper.minimalPeriod_pos (by decide)
  have hdvd : d ∣ 10 := hper.minimalPeriod_dvd; have hle : d ≤ 10 := Nat.le_of_dvd (by decide) hdvd
  have hit : f^[d] x = x := Function.iterate_minimalPeriod
  interval_cases d <;>
    first | exact False.elim (hne1 (by simpa using hit)) | exact False.elim (hne2 hit) |
      exact False.elim (hne5 hit) | (norm_num at hdvd; done) | rfl

end Papers.arxiv_2509_12943
