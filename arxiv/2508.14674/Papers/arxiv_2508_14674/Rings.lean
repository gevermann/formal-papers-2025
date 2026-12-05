module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linh Dinh, Neil J. Ross, "Contributions to
   the Theory of Clifford-Cyclotomic Circuits", arXiv:2508.14674,
   https://arxiv.org/abs/2508.14674, DOI: https://doi.org/10.4204/EPTCS.426.9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.Nat.Totient

import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cyclotomic and Dyadic Rings for Clifford-Cyclotomic Circuits

This module formalizes Section 2.1 (`ssec:cyclo`) and the ring `ℤ[√3]` from Section 2.2 of
Linh Dinh & Neil J. Ross, *Contributions to the Theory of Clifford-Cyclotomic Circuits*
(`arXiv:2508.14674`).

## Main definitions

* `Papers.arxiv_2508_14674.zeta`: the primitive `n`-th root of unity `e^{2πi/n} ∈ ℂ`.
* `Papers.arxiv_2508_14674.cycloInt`: the ring of cyclotomic integers `ℤ[ζ_n] ⊆ ℂ`.
* `Papers.arxiv_2508_14674.dyadic`: the ring of dyadic fractions `𝔻 = ℤ[1/2] ⊆ ℂ`.
* `Papers.arxiv_2508_14674.ringR`: the ring `ℛ_n = ℤ[1/2, ζ_n] ⊆ ℂ`.
* `Papers.arxiv_2508_14674.quadSqrtThree`: the quadratic integer ring `ℤ[√3] ⊆ ℂ`.

## Main results

* `cycloInt_basis_existsUnique`, `ringR_basis_existsUnique`: unique `ℤ`- and `𝔻`-linear
  combination characterizations (`eq:cycloring`, `eq:cycloring2`).
* `cycloInt_two_mul_existsUnique`, `ringR_two_mul_existsUnique`: unique decomposition
  `u = a + b * ζ_{2m}` for even `m ≥ 2`.
* `quadSqrtThree_existsUnique`: unique representation `a + b√3` for `ℤ[√3]`.
-/

public section

namespace Papers.arxiv_2508_14674

open scoped ComplexConjugate

/-! ### Primitive roots of unity and subrings of `ℂ` -/

/-- The primitive `n`-th root of unity `ζ_n = exp (2πi / n) ∈ ℂ` (Section 2.1). -/
noncomputable def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- The ring of cyclotomic integers `ℤ[ζ_n]`, the smallest subring of `ℂ` containing `ζ_n`. -/
noncomputable def cycloInt (n : ℕ) : Subring ℂ :=
  Subring.closure {zeta n}

/-- The ring of dyadic fractions `𝔻 = {a / 2^ℓ | a ∈ ℤ, ℓ ∈ ℕ}`, the smallest subring of `ℂ`
containing `1/2`. -/
noncomputable def dyadic : Subring ℂ :=
  Subring.closure {(2 : ℂ)⁻¹}

/-- The ring `ℛ_n`, the smallest subring of `ℂ` containing `1/2` and `ζ_n`. -/
noncomputable def ringR (n : ℕ) : Subring ℂ :=
  Subring.closure {(2 : ℂ)⁻¹, zeta n}

/-- The quadratic integer ring `ℤ[√3]`, the smallest subring of `ℂ` containing `√3`. -/
noncomputable def quadSqrtThree : Subring ℂ :=
  Subring.closure {((Real.sqrt 3 : ℝ) : ℂ)}

/-! ### Basic properties of `zeta` -/

/-- For `n ≠ 0`, `zeta n` is a primitive `n`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_zeta {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zeta n) n :=
  Complex.isPrimitiveRoot_exp n hn

/-- `(zeta n) ^ n = 1` for `n ≠ 0`. -/
theorem zeta_pow_self {n : ℕ} (hn : n ≠ 0) : zeta n ^ n = 1 :=
  (isPrimitiveRoot_zeta hn).pow_eq_one

/-- `‖zeta n‖ = 1` for `n ≠ 0`. -/
theorem norm_zeta {n : ℕ} (hn : n ≠ 0) : ‖zeta n‖ = 1 :=
  (isPrimitiveRoot_zeta hn).norm'_eq_one hn

/-- `zeta n ≠ 0` for all `n`. -/
theorem zeta_ne_zero (n : ℕ) : zeta n ≠ 0 :=
  Complex.exp_ne_zero _

/-- `(zeta n) ^ k = exp (2πi * k / n)`. -/
theorem zeta_pow_eq_exp (n k : ℕ) :
    zeta n ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- `star (zeta n) = (zeta n)⁻¹` for `n ≠ 0`. -/
theorem conj_zeta_eq_inv {n : ℕ} (hn : n ≠ 0) : star (zeta n) = (zeta n)⁻¹ := by
  have h : zeta n * star (zeta n) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zeta hn]
    norm_num
  exact eq_inv_of_mul_eq_one_right h

/-- `star (zeta n) = zeta n ^ (n - 1)` for `n ≠ 0`. -/
theorem conj_zeta {n : ℕ} (hn : n ≠ 0) : star (zeta n) = zeta n ^ (n - 1) := by
  rw [conj_zeta_eq_inv hn]
  apply eq_comm.mp
  apply eq_inv_of_mul_eq_one_right
  rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), zeta_pow_self hn]

/-- `zeta (d * n) ^ d = zeta n` for `d ≠ 0`. -/
theorem zeta_mul_pow_left {d n : ℕ} (hd : d ≠ 0) : zeta (d * n) ^ d = zeta n := by
  rw [zeta_pow_eq_exp, zeta, Nat.cast_mul]
  congr 1
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  field_simp [hdC]

/-- `zeta (n * d) ^ d = zeta n` for `d ≠ 0`. -/
theorem zeta_mul_pow_right {n d : ℕ} (hd : d ≠ 0) : zeta (n * d) ^ d = zeta n := by
  rw [mul_comm, zeta_mul_pow_left hd]

/-- `zeta (2 * n) ^ 2 = zeta n`. -/
theorem zeta_two_mul_sq (n : ℕ) : zeta (2 * n) ^ 2 = zeta n :=
  zeta_mul_pow_left (by norm_num)

/-- `zeta (2 * n) ^ n = -1` for `n ≠ 0`. -/
theorem zeta_two_mul_pow_half {n : ℕ} (hn : n ≠ 0) : zeta (2 * n) ^ n = -1 := by
  rw [zeta_pow_eq_exp, Nat.cast_mul, Nat.cast_ofNat]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have harg : 2 * ↑Real.pi * Complex.I * ↑n / (2 * ↑n) = ↑Real.pi * Complex.I := by
    field_simp [hnC]
  rw [harg, Complex.exp_pi_mul_I]

/-- `zeta 1 = 1`. -/
theorem zeta_one : zeta 1 = 1 := by
  simp [zeta]

/-- `zeta 2 = -1`. -/
theorem zeta_two : zeta 2 = -1 := by
  have h := zeta_two_mul_pow_half (n := 1) one_ne_zero
  simpa using h

/-- `zeta 4 = I`. -/
theorem zeta_four : zeta 4 = Complex.I := by
  rw [zeta]
  have h : 2 * (Real.pi : ℂ) * Complex.I / (4 : ℕ) = (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

/-- `zeta 8 ^ 2 = I`. -/
theorem zeta_eight_sq : zeta 8 ^ 2 = Complex.I := by
  have h := zeta_two_mul_sq 4
  simpa [zeta_four] using h

/-- `zeta 8 ^ 4 = -1`. -/
theorem zeta_eight_pow_four : zeta 8 ^ 4 = -1 :=
  zeta_two_mul_pow_half (by norm_num)

/-- `zeta 8 + star (zeta 8) = √2`. -/
theorem zeta_eight_add_conj : zeta 8 + star (zeta 8) = ((Real.sqrt 2 : ℝ) : ℂ) := by
  have h8 : zeta 8 = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [zeta]; congr 1; push_cast; ring
  rw [h8, RCLike.star_def, Complex.exp_mul_I, map_add, map_mul, Complex.conj_I]
  have h1 : Complex.cos (Real.pi / 4 : ℝ) = ((Real.cos (Real.pi / 4) : ℝ) : ℂ) :=
    (Complex.ofReal_cos _).symm
  have h2 : Complex.sin (Real.pi / 4 : ℝ) = ((Real.sin (Real.pi / 4) : ℝ) : ℂ) :=
    (Complex.ofReal_sin _).symm
  rw [h1, h2, Complex.conj_ofReal, Complex.conj_ofReal, Real.cos_pi_div_four]
  push_cast
  ring

/-- `zeta 12 ^ 3 = I`. -/
theorem zeta_twelve_pow_three : zeta 12 ^ 3 = Complex.I := by
  have h := zeta_mul_pow_left (d := 3) (n := 4) (by norm_num)
  simpa [zeta_four] using h

/-- `zeta 12 ^ 6 = -1`. -/
theorem zeta_twelve_pow_six : zeta 12 ^ 6 = -1 :=
  zeta_two_mul_pow_half (by norm_num)

/-- `zeta 12 ^ 4 - zeta 12 ^ 2 + 1 = 0`. -/
theorem zeta_twelve_cyclotomic : zeta 12 ^ 4 - zeta 12 ^ 2 + 1 = 0 := by
  have hprod : (zeta 12 ^ 2 + 1) * (zeta 12 ^ 4 - zeta 12 ^ 2 + 1) = 0 := by
    have h6 := zeta_twelve_pow_six
    calc (zeta 12 ^ 2 + 1) * (zeta 12 ^ 4 - zeta 12 ^ 2 + 1)
        = zeta 12 ^ 6 + 1 := by ring
      _ = 0 := by rw [h6]; ring
  have hne : zeta 12 ^ 2 + 1 ≠ 0 := by
    intro h0
    have hsq : zeta 12 ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
    have h4 : zeta 12 ^ 4 = 1 := by
      calc zeta 12 ^ 4 = (zeta 12 ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hsq]
        _ = 1 := by norm_num
    have hprim := isPrimitiveRoot_zeta (n := 12) (by norm_num)
    exact hprim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) h4
  exact (mul_eq_zero.mp hprod).resolve_left hne

/-- `zeta 12 + star (zeta 12) = √3`. -/
theorem zeta_twelve_add_conj : zeta 12 + star (zeta 12) = ((Real.sqrt 3 : ℝ) : ℂ) := by
  have h12 : zeta 12 = Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
    rw [zeta]; congr 1; push_cast; ring
  rw [h12, RCLike.star_def, Complex.exp_mul_I, map_add, map_mul, Complex.conj_I]
  have h1 : Complex.cos (Real.pi / 6 : ℝ) = ((Real.cos (Real.pi / 6) : ℝ) : ℂ) :=
    (Complex.ofReal_cos _).symm
  have h2 : Complex.sin (Real.pi / 6 : ℝ) = ((Real.sin (Real.pi / 6) : ℝ) : ℂ) :=
    (Complex.ofReal_sin _).symm
  rw [h1, h2, Complex.conj_ofReal, Complex.conj_ofReal, Real.cos_pi_div_six]
  push_cast
  ring

/-- `star (zeta 12) = zeta 12 - zeta 12 ^ 3`. -/
theorem conj_zeta_twelve : star (zeta 12) = zeta 12 - zeta 12 ^ 3 := by
  rw [conj_zeta (by norm_num)]
  have h4 := zeta_twelve_cyclotomic
  have h6 := zeta_twelve_pow_six
  calc zeta 12 ^ 11
      = zeta 12 ^ 6 * zeta 12 ^ 5 := by ring
    _ = -zeta 12 ^ 5 := by rw [h6]; ring
    _ = -zeta 12 * (zeta 12 ^ 4 - zeta 12 ^ 2 + 1) + (zeta 12 - zeta 12 ^ 3) := by ring
    _ = zeta 12 - zeta 12 ^ 3 := by rw [h4]; ring

/-- `zeta 16 ^ 8 = -1`. -/
theorem zeta_sixteen_pow_eight : zeta 16 ^ 8 = -1 :=
  zeta_two_mul_pow_half (by norm_num)

/-! ### Closure and monotonicity of `cycloInt`, `dyadic`, and `ringR` -/

/-- `zeta n ∈ cycloInt n`. -/
theorem zeta_mem_cycloInt (n : ℕ) : zeta n ∈ cycloInt n :=
  Subring.subset_closure (Set.mem_singleton _)

/-- `cycloInt n` is closed under complex conjugation when `n ≠ 0`. -/
theorem star_mem_cycloInt {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : z ∈ cycloInt n) :
    star z ∈ cycloInt n := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx, conj_zeta hn]
    exact pow_mem (zeta_mem_cycloInt n) _
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
  | neg x _ hx => rw [star_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [star_mul, mul_comm]; exact mul_mem hx hy

/-- `dyadic` is closed under complex conjugation. -/
theorem star_mem_dyadic {z : ℂ} (hz : z ∈ dyadic) : star z ∈ dyadic := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    have : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
    rw [this]
    exact Subring.subset_closure (Set.mem_singleton _)
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
  | neg x _ hx => rw [star_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [star_mul, mul_comm]; exact mul_mem hx hy

/-- `(2 : ℂ)⁻¹ ∈ ringR n`. -/
theorem half_mem_ringR (n : ℕ) : (2 : ℂ)⁻¹ ∈ ringR n :=
  Subring.subset_closure (by simp)

/-- `zeta n ∈ ringR n`. -/
theorem zeta_mem_ringR (n : ℕ) : zeta n ∈ ringR n :=
  Subring.subset_closure (by simp)

/-- `cycloInt n ≤ ringR n`. -/
theorem cycloInt_le_ringR (n : ℕ) : cycloInt n ≤ ringR n :=
  Subring.closure_mono (by intro x hx; simp [Set.mem_singleton_iff.mp hx])

/-- `dyadic ≤ ringR n`. -/
theorem dyadic_le_ringR (n : ℕ) : dyadic ≤ ringR n :=
  Subring.closure_mono (by intro x hx; simp [Set.mem_singleton_iff.mp hx])

/-- `ringR n` is closed under complex conjugation when `n ≠ 0`. -/
theorem star_mem_ringR {n : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : z ∈ ringR n) :
    star z ∈ ringR n := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · have : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp
      rw [this]; exact half_mem_ringR n
    · rw [Set.mem_singleton_iff.mp hx', conj_zeta hn]
      exact pow_mem (zeta_mem_ringR n) _
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
  | neg x _ hx => rw [star_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [star_mul, mul_comm]; exact mul_mem hx hy

/-- If `d ∣ n` and `n ≠ 0`, then `cycloInt d ≤ cycloInt n`. -/
theorem cycloInt_le_of_dvd {d n : ℕ} (hdn : d ∣ n) (hn : n ≠ 0) :
    cycloInt d ≤ cycloInt n := by
  rcases hdn with ⟨q, rfl⟩
  have hq : q ≠ 0 := right_ne_zero_of_mul hn
  apply Subring.closure_le.mpr
  intro x hx
  rw [Set.mem_singleton_iff.mp hx, ← zeta_mul_pow_right hq]
  exact pow_mem (zeta_mem_cycloInt _) _

/-- If `d ∣ n` and `n ≠ 0`, then `ringR d ≤ ringR n`. -/
theorem ringR_le_of_dvd {d n : ℕ} (hdn : d ∣ n) (hn : n ≠ 0) :
    ringR d ≤ ringR n := by
  rcases hdn with ⟨q, rfl⟩
  have hq : q ≠ 0 := right_ne_zero_of_mul hn
  apply Subring.closure_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx'
  · exact half_mem_ringR _
  · rw [Set.mem_singleton_iff.mp hx', ← zeta_mul_pow_right hq]
    exact pow_mem (zeta_mem_ringR _) _

/-- Characterization of `dyadic`: `z ∈ dyadic ↔ ∃ a : ℤ, ∃ l : ℕ, z = (a : ℂ) / 2 ^ l`. -/
theorem mem_dyadic_iff (z : ℂ) :
    z ∈ dyadic ↔ ∃ (a : ℤ) (l : ℕ), z = (a : ℂ) / (2 : ℂ) ^ l := by
  constructor
  · intro hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨1, 1, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨1, 0, by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨a, l₁, rfl⟩
      rcases hy with ⟨b, l₂, rfl⟩
      refine ⟨a * 2 ^ l₂ + b * 2 ^ l₁, l₁ + l₂, ?_⟩
      push_cast
      rw [pow_add]
      field_simp
    | neg x _ hx =>
      rcases hx with ⟨a, l, rfl⟩
      exact ⟨-a, l, by push_cast; ring⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨a, l₁, rfl⟩
      rcases hy with ⟨b, l₂, rfl⟩
      refine ⟨a * b, l₁ + l₂, ?_⟩
      push_cast
      rw [pow_add]
      ring
  · rintro ⟨a, l, rfl⟩
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem (intCast_mem dyadic a) (pow_mem (Subring.subset_closure (Set.mem_singleton _)) l)

/-- Every element of `dyadic` is the cast of a rational number. -/
theorem dyadic_exists_rat {z : ℂ} (hz : z ∈ dyadic) : ∃ q : ℚ, (q : ℂ) = z := by
  rcases (mem_dyadic_iff z).mp hz with ⟨a, l, rfl⟩
  refine ⟨(a : ℚ) / 2 ^ l, ?_⟩
  push_cast
  rfl

/-- If `8 ∣ n` and `n ≠ 0`, then `I ∈ ringR n` (Section 2.1, lines 295–298). -/
theorem I_mem_ringR_of_eight_dvd {n : ℕ} (h8 : 8 ∣ n) (hn : n ≠ 0) :
    Complex.I ∈ ringR n := by
  have h4 : 4 ∣ n := dvd_trans (by norm_num) h8
  rw [← zeta_four]
  exact ringR_le_of_dvd h4 hn (zeta_mem_ringR 4)

/-- If `8 ∣ n` and `n ≠ 0`, then `√2 ∈ ringR n`. -/
theorem sqrt_two_mem_ringR_of_eight_dvd {n : ℕ} (h8 : 8 ∣ n) (hn : n ≠ 0) :
    ((Real.sqrt 2 : ℝ) : ℂ) ∈ ringR n := by
  rw [← zeta_eight_add_conj]
  have hmem : zeta 8 ∈ ringR n := ringR_le_of_dvd h8 hn (zeta_mem_ringR 8)
  exact add_mem hmem (star_mem_ringR hn hmem)

/-- If `8 ∣ n` and `n ≠ 0`, then `(√2)⁻¹ ∈ ringR n`. -/
theorem inv_sqrt_two_mem_ringR_of_eight_dvd {n : ℕ} (h8 : 8 ∣ n) (hn : n ≠ 0) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ∈ ringR n := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) * (2 : ℂ)⁻¹ := by
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
    apply mul_left_cancel₀ hne
    have hmul : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hinv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
    calc ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        = 1 := by rw [← Complex.ofReal_mul, hinv]; simp
      _ = ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ) * (2 : ℂ)⁻¹) := by
          rw [← mul_assoc, hmul]; norm_num
  rw [hsq]
  exact mul_mem (sqrt_two_mem_ringR_of_eight_dvd h8 hn) (half_mem_ringR n)

/-! ### Unique basis characterizations of `ℤ[ζ_n]` and `ℛ_n` (`eq:cycloring`, `eq:cycloring2`) -/

/-- The powers `1, ζ_n, …, ζ_n^(φ(n)-1)` are `ℚ`-linearly independent for `n ≠ 0`. -/
theorem zeta_powers_rat_linearIndependent {n : ℕ} (hn : n ≠ 0)
    {c : Fin n.totient → ℚ}
    (hc : ∑ j : Fin n.totient, (c j : ℂ) * zeta n ^ j.val = 0) :
    ∀ j, c j = 0 := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hprim : IsPrimitiveRoot (zeta n) n := isPrimitiveRoot_zeta hn
  have hmin : minpoly ℚ (zeta n) = Polynomial.cyclotomic n ℚ :=
    (Polynomial.cyclotomic_eq_minpoly_rat hprim hpos).symm
  let p : Polynomial ℚ := ∑ j : Fin n.totient, Polynomial.C (c j) * Polynomial.X ^ j.val
  have hp_coeff : ∀ k : ℕ, p.coeff k = if h : k < n.totient then c ⟨k, h⟩ else 0 := by
    intro k
    change (Polynomial.lcoeff ℚ k) p = _
    simp only [p, map_sum, Polynomial.lcoeff_apply]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro i _ hi
        have hne : k ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hne : k ≠ i.val := by omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  have hp_eval : Polynomial.aeval (zeta n) p = 0 := by
    simp only [p, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      eq_ratCast]
    exact hc
  have hdvd : Polynomial.cyclotomic n ℚ ∣ p := by
    rw [← hmin]
    exact minpoly.dvd ℚ (zeta n) hp_eval
  have hp_zero : p = 0 := by
    by_contra hpne
    have hdeg_le : (Polynomial.cyclotomic n ℚ).natDegree ≤ p.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hpne
    rw [Polynomial.natDegree_cyclotomic] at hdeg_le
    have hcoeff_nz : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpne
    have hcoeff_z : p.coeff p.natDegree = 0 := by
      rw [hp_coeff]
      exact dite_eq_right (not_lt.mpr hdeg_le)
    exact hcoeff_nz hcoeff_z
  intro j
  have h0 := congrArg (fun q : Polynomial ℚ => q.coeff j.val) hp_zero
  rw [hp_coeff, dite_eq_left j.isLt, Polynomial.coeff_zero] at h0
  exact h0

/-- Uniqueness of `ℤ`-linear combinations of `1, ζ_n, …, ζ_n^(φ(n)-1)` for `n ≠ 0`. -/
theorem cycloInt_repr_unique {n : ℕ} (hn : n ≠ 0) {a b : Fin n.totient → ℤ}
    (h : ∑ j : Fin n.totient, (a j : ℂ) * zeta n ^ j.val =
         ∑ j : Fin n.totient, (b j : ℂ) * zeta n ^ j.val) :
    a = b := by
  have hzero : ∑ j : Fin n.totient, (((a j - b j : ℤ) : ℚ) : ℂ) * zeta n ^ j.val = 0 := by
    have hsub : ∑ j : Fin n.totient, ((a j : ℂ) - (b j : ℂ)) * zeta n ^ j.val = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, h, sub_self]
    convert hsub using 2 with j
    push_cast
    rfl
  have hq := zeta_powers_rat_linearIndependent hn hzero
  funext j
  have hj := hq j
  exact_mod_cast sub_eq_zero.mp (by exact_mod_cast hj)

/-- Existence and uniqueness of the `ℤ`-basis representation of `ℤ[ζ_n]` (`eq:cycloring`). -/
theorem cycloInt_basis_existsUnique {n : ℕ} (hn : n ≠ 0) {u : ℂ} (hu : u ∈ cycloInt n) :
    ∃! a : Fin n.totient → ℤ, u = ∑ j : Fin n.totient, (a j : ℂ) * zeta n ^ j.val := by
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  have hprim : IsPrimitiveRoot (zeta n) n := isPrimitiveRoot_zeta hn
  let S : Set ℂ := {v | ∃ p : Polynomial ℤ, Polynomial.aeval (zeta n) p = v}
  have hmemS : u ∈ S := by
    induction hu using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨Polynomial.X, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨1, by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨p, rfl⟩
      rcases hy with ⟨q, rfl⟩
      exact ⟨p + q, by simp⟩
    | neg x _ hx =>
      rcases hx with ⟨p, rfl⟩
      exact ⟨-p, by simp⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨p, rfl⟩
      rcases hy with ⟨q, rfl⟩
      exact ⟨p * q, by simp⟩
  rcases hmemS with ⟨p, rfl⟩
  let Φ : Polynomial ℤ := Polynomial.cyclotomic n ℤ
  have hmon : Φ.Monic := Polynomial.cyclotomic.monic n ℤ
  have hroot : Polynomial.aeval (zeta n) Φ = 0 := by
    have hr := hprim.isRoot_cyclotomic hpos
    rw [Polynomial.IsRoot] at hr
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    simpa [Φ, Polynomial.map_cyclotomic] using hr
  let r : Polynomial ℤ := p %ₘ Φ
  have heval_r : Polynomial.aeval (zeta n) p = Polynomial.aeval (zeta n) r := by
    have hdiv := Polynomial.modByMonic_add_div p Φ
    have hmap := congrArg (Polynomial.aeval (zeta n)) hdiv
    simp only [map_add, map_mul, hroot, zero_mul, add_zero] at hmap
    exact hmap.symm
  have hdeg_r : r.degree < (n.totient : WithBot ℕ) := by
    have h1 := Polynomial.degree_modByMonic_lt p hmon
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, Polynomial.natDegree_cyclotomic] at h1
    exact h1
  have hr_sum : Polynomial.aeval (zeta n) r =
      ∑ j : Fin n.totient, (r.coeff j.val : ℂ) * zeta n ^ j.val := by
    rw [Polynomial.aeval_eq_sum_range]
    have hle : r.natDegree + 1 ≤ n.totient := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]
        exact Nat.totient_pos.mpr hpos
      · rw [Polynomial.degree_eq_natDegree hr0] at hdeg_r
        exact Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp hdeg_r)
    rw [Finset.sum_fin_eq_sum_range]
    symm
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < n.totient := lt_of_lt_of_le (Finset.mem_range.mp hi) hle
      simp [hilt]
    · intro i hi hni
      have hgt : r.natDegree < i := by
        have := Finset.mem_range.not.mp hni
        omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  refine ⟨fun j => r.coeff j.val, heval_r.trans hr_sum, ?_⟩
  intro a ha
  exact cycloInt_repr_unique hn (ha.symm.trans (heval_r.trans hr_sum))

/-- Every element of `ringR n` can be written as `v / 2^ℓ` with `v ∈ cycloInt n` and `ℓ ∈ ℕ`. -/
theorem mem_ringR_iff_div_two_pow {n : ℕ} (u : ℂ) :
    u ∈ ringR n ↔ ∃ v ∈ cycloInt n, ∃ l : ℕ, u = v / (2 : ℂ) ^ l := by
  constructor
  · intro hu
    induction hu using Subring.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact ⟨1, one_mem _, 1, by simp⟩
      · rw [Set.mem_singleton_iff.mp hx']
        exact ⟨zeta n, zeta_mem_cycloInt n, 0, by simp⟩
    | zero => exact ⟨0, zero_mem _, 0, by simp⟩
    | one => exact ⟨1, one_mem _, 0, by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨v₁, hv₁, l₁, rfl⟩
      rcases hy with ⟨v₂, hv₂, l₂, rfl⟩
      refine ⟨v₁ * (2 : ℂ) ^ l₂ + v₂ * (2 : ℂ) ^ l₁,
        add_mem (mul_mem hv₁ (pow_mem (natCast_mem _ 2) l₂))
                (mul_mem hv₂ (pow_mem (natCast_mem _ 2) l₁)),
        l₁ + l₂, ?_⟩
      rw [pow_add]
      field_simp
    | neg x _ hx =>
      rcases hx with ⟨v, hv, l, rfl⟩
      exact ⟨-v, neg_mem hv, l, by ring⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨v₁, hv₁, l₁, rfl⟩
      rcases hy with ⟨v₂, hv₂, l₂, rfl⟩
      exact ⟨v₁ * v₂, mul_mem hv₁ hv₂, l₁ + l₂, by rw [pow_add]; ring⟩
  · rintro ⟨v, hv, l, rfl⟩
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem (cycloInt_le_ringR n hv) (pow_mem (half_mem_ringR n) l)

/-- Existence and uniqueness of the `𝔻`-basis representation of `ℛ_n` (`eq:cycloring2`). -/
theorem ringR_basis_existsUnique {n : ℕ} (hn : n ≠ 0) {u : ℂ} (hu : u ∈ ringR n) :
    ∃! a : Fin n.totient → dyadic, u = ∑ j : Fin n.totient, (a j : ℂ) * zeta n ^ j.val := by
  rcases (mem_ringR_iff_div_two_pow u).mp hu with ⟨v, hv, l, rfl⟩
  rcases (cycloInt_basis_existsUnique hn hv).exists with ⟨c, hc⟩
  let a : Fin n.totient → dyadic := fun j =>
    ⟨(c j : ℂ) / (2 : ℂ) ^ l, (mem_dyadic_iff _).mpr ⟨c j, l, rfl⟩⟩
  have ha_eq : v / (2 : ℂ) ^ l = ∑ j : Fin n.totient, (a j : ℂ) * zeta n ^ j.val := by
    rw [hc, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a, div_eq_mul_inv]
    ring
  refine ⟨a, ha_eq, ?_⟩
  intro b hb
  have hq : ∀ j, ∃ q : ℚ, (q : ℂ) = (b j : ℂ) - (a j : ℂ) := fun j =>
    dyadic_exists_rat (sub_mem (b j).2 (a j).2)
  choose d hd using hq
  have hsum : ∑ j : Fin n.totient, (d j : ℂ) * zeta n ^ j.val = 0 := by
    have hdiff : ∑ j : Fin n.totient, ((b j : ℂ) - (a j : ℂ)) * zeta n ^ j.val = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← hb, ← ha_eq, sub_self]
    convert hdiff using 2 with j
    rw [hd j]
  have hd0 := zeta_powers_rat_linearIndependent hn hsum
  funext j
  apply Subtype.ext
  have := hd j
  rw [hd0 j, Rat.cast_zero] at this
  exact sub_eq_zero.mp this.symm

/-! ### Quadratic-step unique decomposition for `2m` (`m` even) -/

/-- For even `m`, `φ(2m) = 2 φ(m)`. -/
private theorem totient_two_mul_of_even {m : ℕ} (hm : 2 ∣ m) : (2 * m).totient = 2 * m.totient :=
  Nat.totient_mul_of_dvd hm

/-- For even `m ≥ 2`, every `u ∈ ℤ[ζ_{2m}]` can be uniquely written as `u = a + b * ζ_{2m}`
with `a, b ∈ ℤ[ζ_m]` (Section 2.1, lines 276–280). -/
theorem cycloInt_two_mul_existsUnique {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0)
    {u : ℂ} (hu : u ∈ cycloInt (2 * m)) :
    ∃! p : cycloInt m × cycloInt m, u = (p.1 : ℂ) + (p.2 : ℂ) * zeta (2 * m) := by
  have h2m : 2 * m ≠ 0 := mul_ne_zero (by norm_num) hm0
  have htot : (2 * m).totient = 2 * m.totient := totient_two_mul_of_even hm2
  have htot' : (2 * m).totient = m.totient * 2 := by rw [htot, mul_comm]
  let e : Fin (2 * m).totient ≃ Fin m.totient × Fin 2 :=
    (finCongr htot').trans (finProdFinEquiv (m := m.totient) (n := 2)).symm
  have he_val : ∀ j : Fin (2 * m).totient, 2 * (e j).1.val + (e j).2.val = j.val := by
    intro j
    have hinv := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (finCongr htot' j))
    simpa [e, add_comm, mul_comm] using hinv
  rcases (cycloInt_basis_existsUnique h2m hu).exists with ⟨c, hc⟩
  let aVal : ℂ := ∑ r : Fin m.totient,
    (c ⟨2 * r.val, by omega⟩ : ℂ) * zeta m ^ r.val
  let bVal : ℂ := ∑ r : Fin m.totient,
    (c ⟨2 * r.val + 1, by omega⟩ : ℂ) * zeta m ^ r.val
  have haMem : aVal ∈ cycloInt m :=
    sum_mem fun r _ => mul_mem (intCast_mem _ _) (pow_mem (zeta_mem_cycloInt m) _)
  have hbMem : bVal ∈ cycloInt m :=
    sum_mem fun r _ => mul_mem (intCast_mem _ _) (pow_mem (zeta_mem_cycloInt m) _)
  have heq : u = aVal + bVal * zeta (2 * m) := by
    rw [hc]
    have hsplit : ∑ j : Fin (2 * m).totient, (c j : ℂ) * zeta (2 * m) ^ j.val =
        ∑ p : Fin m.totient × Fin 2,
          (c ⟨2 * p.1.val + p.2.val, by omega⟩ : ℂ) * zeta (2 * m) ^ (2 * p.1.val + p.2.val) := by
      refine Fintype.sum_equiv e _ _ fun j => ?_
      have hj : (⟨2 * (e j).1.val + (e j).2.val, by omega⟩ : Fin (2 * m).totient) = j :=
        Fin.ext (he_val j)
      rw [hj, he_val j]
    rw [hsplit, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero, Finset.sum_add_distrib,
      Finset.sum_mul, aVal, bVal]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_mul, zeta_two_mul_sq]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ, pow_mul, zeta_two_mul_sq, mul_assoc]
  refine ⟨(⟨aVal, haMem⟩, ⟨bVal, hbMem⟩), heq, ?_⟩
  rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab
  rcases (cycloInt_basis_existsUnique hm0 ha').exists with ⟨ca, hca⟩
  rcases (cycloInt_basis_existsUnique hm0 hb').exists with ⟨cb, hcb⟩
  let c' : Fin (2 * m).totient → ℤ := fun j =>
    if h : j.val % 2 = 0 then ca ⟨j.val / 2, by omega⟩ else cb ⟨j.val / 2, by omega⟩
  have hc' : ∑ j : Fin (2 * m).totient, (c' j : ℂ) * zeta (2 * m) ^ j.val =
      a' + b' * zeta (2 * m) := by
    have hsplit : ∑ j : Fin (2 * m).totient, (c' j : ℂ) * zeta (2 * m) ^ j.val =
        ∑ p : Fin m.totient × Fin 2,
          (c' ⟨2 * p.1.val + p.2.val, by omega⟩ : ℂ) *
            zeta (2 * m) ^ (2 * p.1.val + p.2.val) := by
      refine Fintype.sum_equiv e _ _ fun j => ?_
      have hj : (⟨2 * (e j).1.val + (e j).2.val, by omega⟩ : Fin (2 * m).totient) = j :=
        Fin.ext (he_val j)
      rw [hj, he_val j]
    rw [hsplit, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero, Finset.sum_add_distrib,
      hca, hcb, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hmod : (2 * r.val) % 2 = 0 := Nat.mul_mod_right 2 r.val
      have hdiv : (⟨(2 * r.val) / 2, by omega⟩ : Fin m.totient) = r :=
        Fin.ext (Nat.mul_div_cancel_left r.val (by norm_num))
      simp only [c', hmod, ↓reduceDIte, hdiv, pow_mul, zeta_two_mul_sq]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hmod : (2 * r.val + 1) % 2 ≠ 0 := by omega
      have hdiv : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m.totient) = r :=
        Fin.ext (show (2 * r.val + 1) / 2 = r.val by omega)
      simp only [c', hmod, ↓reduceDIte, hdiv]
      rw [pow_succ, pow_mul, zeta_two_mul_sq, mul_assoc]
  have hcc' : c' = c := cycloInt_repr_unique h2m (by rw [hc', ← hab, ← hc])
  apply Prod.ext <;> apply Subtype.ext
  · change a' = aVal
    rw [hca]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr := congrFun hcc' ⟨2 * r.val, by omega⟩
    have hmod : (2 * r.val) % 2 = 0 := Nat.mul_mod_right 2 r.val
    have hdiv : (⟨(2 * r.val) / 2, by omega⟩ : Fin m.totient) = r :=
      Fin.ext (Nat.mul_div_cancel_left r.val (by norm_num))
    simp only [c', hmod, ↓reduceDIte, hdiv] at hr
    rw [hr]
  · change b' = bVal
    rw [hcb]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr := congrFun hcc' ⟨2 * r.val + 1, by omega⟩
    have hmod : (2 * r.val + 1) % 2 ≠ 0 := by omega
    have hdiv : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin m.totient) = r :=
      Fin.ext (show (2 * r.val + 1) / 2 = r.val by omega)
    simp only [c', hmod, ↓reduceDIte, hdiv] at hr
    rw [hr]

/-- For even `m ≥ 2`, every `u ∈ ℛ_{2m}` can be uniquely written as `u = a + b * ζ_{2m}`
with `a, b ∈ ℛ_m` (Section 5, lines 640–642 & 733–737). -/
theorem ringR_two_mul_existsUnique {m : ℕ} (hm2 : 2 ∣ m) (hm0 : m ≠ 0)
    {u : ℂ} (hu : u ∈ ringR (2 * m)) :
    ∃! p : ringR m × ringR m, u = (p.1 : ℂ) + (p.2 : ℂ) * zeta (2 * m) := by
  rcases (mem_ringR_iff_div_two_pow u).mp hu with ⟨v, hv, l, rfl⟩
  rcases (cycloInt_two_mul_existsUnique hm2 hm0 hv).exists with ⟨⟨a, b⟩, hvab⟩
  have haR : (a : ℂ) / (2 : ℂ) ^ l ∈ ringR m :=
    (mem_ringR_iff_div_two_pow _).mpr ⟨a, a.2, l, rfl⟩
  have hbR : (b : ℂ) / (2 : ℂ) ^ l ∈ ringR m :=
    (mem_ringR_iff_div_two_pow _).mpr ⟨b, b.2, l, rfl⟩
  refine ⟨(⟨(a : ℂ) / (2 : ℂ) ^ l, haR⟩, ⟨(b : ℂ) / (2 : ℂ) ^ l, hbR⟩), ?_, ?_⟩
  · rw [hvab]; ring
  · rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab
    rcases (mem_ringR_iff_div_two_pow a').mp ha' with ⟨va, hva, la, rfl⟩
    rcases (mem_ringR_iff_div_two_pow b').mp hb' with ⟨vb, hvb, lb, rfl⟩
    let L := max l (max la lb)
    have hL1 : l ≤ L := le_max_left _ _
    have hL2 : la ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
    have hL3 : lb ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2L : (2 : ℂ) ^ L ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsimp : ∀ (x : ℂ) (k : ℕ), k ≤ L → x / (2 : ℂ) ^ k * (2 : ℂ) ^ L =
        x * (2 : ℂ) ^ (L - k) := by
      intro x k hk
      have hLk : L = k + (L - k) := (Nat.add_sub_of_le hk).symm
      have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      conv_lhs => rw [hLk, pow_add]
      field_simp [h2k]
    have hmul : v * (2 : ℂ) ^ (L - l) =
        va * (2 : ℂ) ^ (L - la) + vb * (2 : ℂ) ^ (L - lb) * zeta (2 * m) := by
      have h := congrArg (· * (2 : ℂ) ^ L) hab
      rw [hsimp v l hL1, add_mul, hsimp va la hL2, mul_right_comm, hsimp vb lb hL3] at h
      exact h
    have hmul2 : v * (2 : ℂ) ^ (L - l) =
        (a : ℂ) * (2 : ℂ) ^ (L - l) + (b : ℂ) * (2 : ℂ) ^ (L - l) * zeta (2 * m) := by
      rw [hvab]; ring
    have hu_mem : v * (2 : ℂ) ^ (L - l) ∈ cycloInt (2 * m) :=
      mul_mem hv (pow_mem (natCast_mem _ 2) _)
    have hp1 : ((⟨va * (2 : ℂ) ^ (L - la), mul_mem hva (pow_mem (natCast_mem _ 2) _)⟩,
        ⟨vb * (2 : ℂ) ^ (L - lb), mul_mem hvb (pow_mem (natCast_mem _ 2) _)⟩) :
          cycloInt m × cycloInt m) =
        (⟨(a : ℂ) * (2 : ℂ) ^ (L - l), mul_mem a.2 (pow_mem (natCast_mem _ 2) _)⟩,
        ⟨(b : ℂ) * (2 : ℂ) ^ (L - l), mul_mem b.2 (pow_mem (natCast_mem _ 2) _)⟩) :=
      (cycloInt_two_mul_existsUnique hm2 hm0 hu_mem).unique hmul hmul2
    have h1 : va * (2 : ℂ) ^ (L - la) = (a : ℂ) * (2 : ℂ) ^ (L - l) :=
      congrArg (fun p => (p.1 : ℂ)) hp1
    have h2 : vb * (2 : ℂ) ^ (L - lb) = (b : ℂ) * (2 : ℂ) ^ (L - l) :=
      congrArg (fun p => (p.2 : ℂ)) hp1
    apply Prod.ext <;> apply Subtype.ext
    · change va / (2 : ℂ) ^ la = (a : ℂ) / (2 : ℂ) ^ l
      apply mul_right_cancel₀ h2L
      rw [hsimp va la hL2, hsimp a l hL1, h1]
    · change vb / (2 : ℂ) ^ lb = (b : ℂ) / (2 : ℂ) ^ l
      apply mul_right_cancel₀ h2L
      rw [hsimp vb lb hL3, hsimp b l hL1, h2]

/-! ### Quadratic integer ring `ℤ[√3]` -/

/-- `√3 ∈ quadSqrtThree`. -/
theorem sqrt_three_mem_quadSqrtThree : ((Real.sqrt 3 : ℝ) : ℂ) ∈ quadSqrtThree :=
  Subring.subset_closure (Set.mem_singleton _)

/-- `quadSqrtThree ≤ cycloInt 12`. -/
theorem quadSqrtThree_le_cycloInt_twelve : quadSqrtThree ≤ cycloInt 12 := by
  apply Subring.closure_le.mpr
  intro x hx
  rw [Set.mem_singleton_iff.mp hx, ← zeta_twelve_add_conj]
  exact add_mem (zeta_mem_cycloInt 12) (star_mem_cycloInt (by norm_num) (zeta_mem_cycloInt 12))

/-- There are no positive integers `a, b` with `a^2 = 3 b^2`. -/
private theorem not_sq_eq_three_mul_sq : ∀ b a : ℕ, b ≠ 0 → a ^ 2 ≠ 3 * b ^ 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a hb hEq
    have h3a : 3 ∣ a := by
      have hmod : a % 3 = 0 := by
        have h := congrArg (· % 3) hEq
        have h1 : (a ^ 2) % 3 = ((a % 3) * (a % 3)) % 3 := by rw [sq, Nat.mul_mod]
        have h2 : (3 * b ^ 2) % 3 = 0 := Nat.mul_mod_right 3 _
        rw [h1, h2] at h
        have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases hcases with h3 | h3 | h3
        · exact h3
        · rw [h3] at h; norm_num at h
        · rw [h3] at h; norm_num at h
      exact Nat.dvd_of_mod_eq_zero hmod
    rcases h3a with ⟨a', rfl⟩
    have hbEq : b ^ 2 = 3 * a' ^ 2 := by linarith
    have h3b : 3 ∣ b := by
      have hmod : b % 3 = 0 := by
        have h := congrArg (· % 3) hbEq
        have h1 : (b ^ 2) % 3 = ((b % 3) * (b % 3)) % 3 := by rw [sq, Nat.mul_mod]
        have h2 : (3 * a' ^ 2) % 3 = 0 := Nat.mul_mod_right 3 _
        rw [h1, h2] at h
        have hcases : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
        rcases hcases with h3 | h3 | h3
        · exact h3
        · rw [h3] at h; norm_num at h
        · rw [h3] at h; norm_num at h
      exact Nat.dvd_of_mod_eq_zero hmod
    rcases h3b with ⟨b', rfl⟩
    have hb'_ne : b' ≠ 0 := fun h => hb (by simp [h])
    have hb'_lt : b' < 3 * b' := by omega
    exact ih b' hb'_lt a' hb'_ne (by linarith)

/-- `√3` is irrational, so `a + b√3 = a' + b'√3` in `ℂ` implies `a = a'` and `b = b'`
for `a, b, a', b' ∈ ℤ`. -/
theorem quadSqrtThree_repr_unique {a b a' b' : ℤ}
    (h : (a : ℂ) + (b : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) =
         (a' : ℂ) + (b' : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)) :
    a = a' ∧ b = b' := by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hsub : ((a - a' : ℤ) : ℝ) + ((b - b' : ℤ) : ℝ) * Real.sqrt 3 = 0 := by
    push_cast; linarith
  have hb : b = b' := by
    by_contra hne
    have hsq : ((a - a' : ℤ) : ℝ) ^ 2 = 3 * ((b - b' : ℤ) : ℝ) ^ 2 := by
      have h1 : ((a - a' : ℤ) : ℝ) = -(((b - b' : ℤ) : ℝ) * Real.sqrt 3) := by linarith
      calc ((a - a' : ℤ) : ℝ) ^ 2
          = (((b - b' : ℤ) : ℝ) * Real.sqrt 3) ^ 2 := by rw [h1]; ring
        _ = ((b - b' : ℤ) : ℝ) ^ 2 * (Real.sqrt 3) ^ 2 := by ring
        _ = 3 * ((b - b' : ℤ) : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
    have hZ : (a - a') ^ 2 = 3 * (b - b') ^ 2 := by exact_mod_cast hsq
    have hnat : (a - a').natAbs ^ 2 = 3 * (b - b').natAbs ^ 2 := by
      have := congrArg Int.natAbs hZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact not_sq_eq_three_mul_sq _ _ (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)) hnat
  subst hb
  have ha : (a : ℝ) = (a' : ℝ) := by linarith
  exact ⟨by exact_mod_cast ha, rfl⟩

/-- Every element of `ℤ[√3]` is uniquely of the form `a + b√3` with `a, b ∈ ℤ`. -/
theorem quadSqrtThree_existsUnique {z : ℂ} (hz : z ∈ quadSqrtThree) :
    ∃! p : ℤ × ℤ, z = (p.1 : ℂ) + (p.2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) := by
  have hex : ∃ p : ℤ × ℤ, z = (p.1 : ℂ) + (p.2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) := by
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨(0, 1), by simp⟩
    | zero => exact ⟨(0, 0), by simp⟩
    | one => exact ⟨(1, 0), by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨⟨a, b⟩, rfl⟩
      rcases hy with ⟨⟨c, d⟩, rfl⟩
      exact ⟨(a + c, b + d), by push_cast; ring⟩
    | neg x _ hx =>
      rcases hx with ⟨⟨a, b⟩, rfl⟩
      exact ⟨(-a, -b), by push_cast; ring⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨⟨a, b⟩, rfl⟩
      rcases hy with ⟨⟨c, d⟩, rfl⟩
      refine ⟨(a * c + 3 * b * d, a * d + b * c), ?_⟩
      have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      push_cast
      calc ((a : ℂ) + (b : ℂ) * ↑(Real.sqrt 3)) * ((c : ℂ) + (d : ℂ) * ↑(Real.sqrt 3))
          = (a : ℂ) * (c : ℂ) + (b : ℂ) * (d : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 +
            ((a : ℂ) * (d : ℂ) + (b : ℂ) * (c : ℂ)) * ((Real.sqrt 3 : ℝ) : ℂ) := by ring
        _ = (a : ℂ) * (c : ℂ) + 3 * (b : ℂ) * (d : ℂ) +
            ((a : ℂ) * (d : ℂ) + (b : ℂ) * (c : ℂ)) * ((Real.sqrt 3 : ℝ) : ℂ) := by
            rw [h3]; ring
  rcases hex with ⟨p, hp⟩
  refine ⟨p, hp, ?_⟩
  rintro ⟨a', b'⟩ h'
  have ⟨h1, h2⟩ := quadSqrtThree_repr_unique (h'.symm.trans hp)
  exact Prod.ext h1 h2

end Papers.arxiv_2508_14674

end
