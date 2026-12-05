module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Pagni, Gary Schmiedinghoff, Kevin
   Lively, Michael Epping, Michael Felderer, "Sublinear Classical-to-Quantum Data Encoding using
   $n$-Toffoli Gates", arXiv:2505.06054, https://arxiv.org/abs/2505.06054, DOI:
   https://doi.org/10.1109/QCE65121.2025.00034. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Pre-Processing and Single-Element $R_y$ Encoding

This module formalizes Section 2 (Algorithm 1, `s:preprocessing`, `al:preprocessing`, and the
worked example `s:example`), Section 3.1 (`IIIA`, Eq. `phi_angles` and single-element $R_y$
encoding), and the data-density bounds (Eq. `density`) of Pagni–Schmiedinghoff–Lively–Epping–
Felderer, *"Sublinear Classical-to-Quantum Data Encoding using $n$-Toffoli Gates"*
(`arXiv:2505.06054`, `main.tex`).

## Main definitions

* `Papers.arxiv_2505_06054.rescaledAngle`: rescaled angle
  $\theta_i = \arcsin(v_i / \Vert v \Vert_\infty) / (\pi / 2)$.
* `Papers.arxiv_2505_06054.signedBinaryMagnitude`, `Papers.arxiv_2505_06054.signedBinaryValue`:
  signed $L$-bit binary value $(-1)^{B_{i,0}} \sum_{j=1}^{L-1} 2^{-j} B_{i,j}$.
* `Papers.arxiv_2505_06054.classicalPreprocess`: Algorithm 1 producing the binary matrix
  $\mathbf{B} \in \mathbb{F}_2^{N \times L}$.
* `Papers.arxiv_2505_06054.phiAngle`: power-of-two rotation angles $\phi_0 = 2\pi$ and
  $\phi_l = \pi / 2^l$ for $l \ge 1$.
* `Papers.arxiv_2505_06054.rotYMatrix`, `Papers.arxiv_2505_06054.rotYGate`: single-qubit
  $R_y(\theta)$ rotation unitary as a `Cslib.Quantum.Gate 1`.
* `Papers.arxiv_2505_06054.singleElementEncoderCircuit`: sequential $R_y(\phi_l)^{B_{i,l}}$
  single-qubit circuit.
* `Papers.arxiv_2505_06054.dataDensity`: the data density parameter
  $\rho = \frac{1}{N}\sum_i (v_i / \Vert v \Vert_\infty)^2$.

## Main results

* `Papers.arxiv_2505_06054.rescaledAngle_mem_Icc`: $\theta_i \in [-1, 1]$.
* `Papers.arxiv_2505_06054.abs_rescaledAngle_sub_classicalPreprocess_le`:
  $L$-bit truncation error bound $|\theta_i - \tilde\theta_i| \le 2^{-(L-1)}$.
* `Papers.arxiv_2505_06054.abs_reconstructed_sub_normalized_le`:
  amplitude reconstruction error bound
  $|\sin(\frac{\pi}{2}\tilde\theta_i) - v_i / \Vert v \Vert_\infty| \le \frac{\pi}{2} 2^{-(L-1)}$.
* `Papers.arxiv_2505_06054.rotYGate_mul`, `Papers.arxiv_2505_06054.rotYGate_comm`:
  additivity and commutativity of $R_y$ gates.
* `Papers.arxiv_2505_06054.run_singleElementEncoderCircuit_exact`: exact reconstruction of
  $(-1)^{B_{i,0}}\sqrt{1 - (v_i/\Vert v\Vert_\infty)^2}|0\rangle +
  (v_i/\Vert v\Vert_\infty)|1\rangle$.
* `Papers.arxiv_2505_06054.source_note_eq_343_counterexample`: counterexample showing that the
  literal parenthesized sign factor in `main.tex:343` flips the $|1\rangle$ amplitude for $v_0 < 0$.
* `Papers.arxiv_2505_06054.dataDensity_mem_Icc`: $\rho \in [1 / 2^n, 1]$ for all $v \ne 0$,
  with tightness witnesses.
* Worked Example 2.1 (`main.tex:275-299`): `exampleVec`, `norm_exampleVec`, `exampleB`.
-/

public section

namespace Papers.arxiv_2505_06054

open Cslib.Quantum Matrix Real Finset

/-! ### Classical pre-processing (Section 2, Algorithm 1) -/

/-- The rescaled angle $\theta_i = \arcsin(v_i / \Vert v \Vert_\infty) / (\pi / 2)$ from
Section 2 (`main.tex:253`, Algorithm 1 line 4), where `‖v‖` is the $\ell^\infty$ norm on `ι → ℝ`. -/
noncomputable def rescaledAngle {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) : ℝ :=
  Real.arcsin (v i / ‖v‖) / (Real.pi / 2)

/-- Every rescaled angle lies in `[-1, 1]` (`main.tex:253`). -/
theorem rescaledAngle_mem_Icc {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    rescaledAngle v i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hmem := Real.arcsin_mem_Icc (v i / ‖v‖)
  refine ⟨?_, ?_⟩
  · rw [rescaledAngle, le_div_iff₀ hpi]
    linarith [hmem.1]
  · rw [rescaledAngle, div_le_iff₀ hpi]
    linarith [hmem.2]

/-- For a nonzero vector `v : ι → ℝ`, every normalized entry `v i / ‖v‖` lies in `[-1, 1]`. -/
theorem div_norm_mem_Icc {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) (i : ι) :
    v i / ‖v‖ ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hle : |v i| ≤ ‖v‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
  rw [abs_le] at hle
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

/-- Reconstructing `v i / ‖v‖` from `rescaledAngle v i` via `sin ((π / 2) * θ_i)`. -/
theorem sin_half_pi_mul_rescaledAngle {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) (i : ι) :
    Real.sin ((Real.pi / 2) * rescaledAngle v i) = v i / ‖v‖ := by
  have hpi : Real.pi / 2 ≠ 0 := ne_of_gt (half_pos Real.pi_pos)
  rw [rescaledAngle, mul_div_cancel₀ _ hpi]
  exact Real.sin_arcsin' (div_norm_mem_Icc hv i)

/-- Cosine of `(π / 2) * rescaledAngle v i` equals `√(1 - (v i / ‖v‖)^2)`. -/
theorem cos_half_pi_mul_rescaledAngle {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    Real.cos ((Real.pi / 2) * rescaledAngle v i) = Real.sqrt (1 - (v i / ‖v‖) ^ 2) := by
  have hpi : Real.pi / 2 ≠ 0 := ne_of_gt (half_pos Real.pi_pos)
  rw [rescaledAngle, mul_div_cancel₀ _ hpi]
  exact Real.cos_arcsin (v i / ‖v‖)

/-- Sign bit $B_{i,0}$ of an $L$-bit row (defaulting to `false` when `L = 0`). -/
def signBit {L : ℕ} (row : Fin L → Bool) : Bool :=
  if h : 0 < L then row ⟨0, h⟩ else false

/-- The fractional magnitude $\sum_{j=1}^{L-1} 2^{-j} B_{i,j}$ of an $L$-bit row. -/
noncomputable def signedBinaryMagnitude {L : ℕ} (row : Fin L → Bool) : ℝ :=
  ∑ j : Fin L, if j.val = 0 then 0 else if row j then (2 : ℝ)⁻¹ ^ j.val else 0

/-- The signed $L$-bit binary value $(-1)^{B_{i,0}} \sum_{j=1}^{L-1} 2^{-j} B_{i,j}$
(Algorithm 1 line 5, `main.tex:269`). -/
noncomputable def signedBinaryValue {L : ℕ} (row : Fin L → Bool) : ℝ :=
  (if signBit row then (-1 : ℝ) else 1) * signedBinaryMagnitude row

/-- `signedBinaryMagnitude` is always nonnegative. -/
theorem signedBinaryMagnitude_nonneg {L : ℕ} (row : Fin L → Bool) :
    0 ≤ signedBinaryMagnitude row := by
  unfold signedBinaryMagnitude
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs <;> positivity

/-- For `L ≥ 1`, `signedBinaryMagnitude row` is bounded above by `1 - 2^(-(L-1))`. -/
theorem signedBinaryMagnitude_le {L : ℕ} (hL : 1 ≤ L) (row : Fin L → Bool) :
    signedBinaryMagnitude row ≤ 1 - (2 : ℝ)⁻¹ ^ (L - 1) := by
  have hle : signedBinaryMagnitude row ≤
      ∑ j : Fin L, if j.val = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ j.val := by
    unfold signedBinaryMagnitude
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs <;> first | exact le_rfl | positivity
  have hsum : (∑ j : Fin L, if j.val = 0 then (0 : ℝ) else (2 : ℝ)⁻¹ ^ j.val) =
      1 - (2 : ℝ)⁻¹ ^ (L - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, (Nat.sub_add_cancel hL).symm⟩
    clear hL row hle
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte]
      rw [ih]
      ring
  linarith

/-- For `L ≥ 1`, `signedBinaryMagnitude row` is strictly less than `1`. -/
theorem signedBinaryMagnitude_lt_one {L : ℕ} (hL : 1 ≤ L) (row : Fin L → Bool) :
    signedBinaryMagnitude row < 1 := by
  have h := signedBinaryMagnitude_le hL row
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (L - 1) := by positivity
  linarith

/-- Helper: integer truncation of `|θ|` to `L - 1` fractional bits, capped at `2^(L-1) - 1`. -/
private noncomputable def truncInt (L : ℕ) (θ : ℝ) : ℕ :=
  min (2 ^ (L - 1) - 1) ⌊|θ| * (2 : ℝ) ^ (L - 1)⌋₊

/-- Algorithm 1 (`al:preprocessing`, `main.tex:258-274`): classical pre-processing mapping a real
vector `v : ι → ℝ` and bit precision `L` to its signed $L$-bit binary matrix `B : ι → Fin L → Bool`.
Column `0` stores the sign bit `θ_i < 0`, and columns `1, …, L-1` store the big-endian `(L-1)`-bit
binary expansion of `min (2^(L-1) - 1) ⌊|θ_i| * 2^(L-1)⌋`. -/
noncomputable def classicalPreprocess {ι : Type*} [Fintype ι] (L : ℕ) (v : ι → ℝ) :
    ι → Fin L → Bool :=
  fun i j ↦
    if j.val = 0 then
      decide (rescaledAngle v i < 0)
    else
      Nat.testBit (truncInt L (rescaledAngle v i)) (L - 1 - j.val)

private theorem sum_testBit_pow_two (m k : ℕ) (hm : m < 2 ^ k) :
    (∑ r : Fin k, if Nat.testBit m r.val then (2 : ℝ) ^ r.val else 0) = (m : ℝ) := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hm
    subst hm
    simp
  | succ k ih =>
    have hdiv : m / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      simpa [pow_succ] using hm
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, Nat.testBit_succ]
    have hih := ih (m / 2) hdiv
    have htail : (∑ x : Fin k, if Nat.testBit (m / 2) x.val then (2 : ℝ) ^ (x.val + 1) else 0) =
        2 * ∑ x : Fin k, if Nat.testBit (m / 2) x.val then (2 : ℝ) ^ x.val else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    rw [htail, hih]
    have hmod : (if Nat.testBit m 0 then (1 : ℝ) else 0) = ((m % 2 : ℕ) : ℝ) := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [hmod]
    have hnat : (m % 2 : ℕ) + 2 * (m / 2) = m := Nat.mod_add_div m 2
    exact_mod_cast hnat

private theorem signedBinaryMagnitude_classicalPreprocess {ι : Type*} [Fintype ι]
    {L : ℕ} (hL : 1 ≤ L) (v : ι → ℝ) (i : ι) :
    signedBinaryMagnitude (classicalPreprocess L v i) =
      (truncInt L (rescaledAngle v i) : ℝ) / (2 : ℝ) ^ (L - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, (Nat.sub_add_cancel hL).symm⟩
  simp only [Nat.add_sub_cancel]
  set m := truncInt (k + 1) (rescaledAngle v i)
  have hm : m < 2 ^ k := by
    have hpos : 0 < 2 ^ k := by positivity
    have hle : m ≤ 2 ^ k - 1 := Nat.min_le_left _ _
    omega
  unfold signedBinaryMagnitude
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_ne_zero,
    classicalPreprocess]
  have hrev : (∑ x : Fin k,
      if Nat.testBit m (k - (x.val + 1)) then (2 : ℝ)⁻¹ ^ (x.val + 1) else 0) =
      (∑ r : Fin k, if Nat.testBit m r.val then (2 : ℝ) ^ r.val else 0) / (2 : ℝ) ^ k := by
    rw [Finset.sum_div]
    refine Fintype.sum_equiv (Fin.revPerm) _ _ fun x ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have hx : x.val + 1 ≤ k := x.isLt
    split_ifs with h
    · have hpow : (2 : ℝ) ^ (k - (x.val + 1)) * (2 : ℝ) ^ (x.val + 1) = (2 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hx]
      have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hpos' : (2 : ℝ) ^ (x.val + 1) ≠ 0 := by positivity
      rw [inv_pow, eq_div_iff hpos, inv_mul_eq_iff_eq_mul₀ hpos', mul_comm, hpow]
    · simp
  simp only [Nat.add_sub_cancel]
  rw [show (∑ x : Fin k,
        if (truncInt (k + 1) (rescaledAngle v i)).testBit (k - (x.val + 1)) then
          (2 : ℝ)⁻¹ ^ (x.val + 1)
        else 0) =
      (∑ x : Fin k,
        if Nat.testBit m (k - (x.val + 1)) then (2 : ℝ)⁻¹ ^ (x.val + 1) else 0)
      from rfl]
  rw [hrev, sum_testBit_pow_two m k hm]

/-- Truncation error bound for Algorithm 1 (`al:preprocessing`, `main.tex:256,269`): for any
precision `L ≥ 1`, every rescaled angle `θ_i` is approximated within `2^(-(L-1))` by
`signedBinaryValue (classicalPreprocess L v i)`. -/
theorem abs_rescaledAngle_sub_classicalPreprocess_le {ι : Type*} [Fintype ι]
    {L : ℕ} (hL : 1 ≤ L) (v : ι → ℝ) (i : ι) :
    |rescaledAngle v i - signedBinaryValue (classicalPreprocess L v i)| ≤
      (2 : ℝ)⁻¹ ^ (L - 1) := by
  set θ := rescaledAngle v i
  have hθ : θ ∈ Set.Icc (-1 : ℝ) 1 := rescaledAngle_mem_Icc v i
  have habs_le : |θ| ≤ 1 := abs_le.mpr hθ
  have hmag := signedBinaryMagnitude_classicalPreprocess hL v i
  have hsign : signBit (classicalPreprocess L v i) = decide (θ < 0) := by
    have h0 : 0 < L := by omega
    simp [signBit, h0, classicalPreprocess, θ]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (L - 1) := by positivity
  have hmag_err : |(|θ| - signedBinaryMagnitude (classicalPreprocess L v i))| ≤
      (2 : ℝ)⁻¹ ^ (L - 1) := by
    rw [hmag, inv_pow]
    set m := truncInt L θ
    have hle1 : (m : ℝ) / (2 : ℝ) ^ (L - 1) ≤ |θ| := by
      rw [div_le_iff₀ h2pos]
      have hm_le : (m : ℝ) ≤ (⌊|θ| * (2 : ℝ) ^ (L - 1)⌋₊ : ℝ) :=
        Nat.cast_le.mpr (Nat.min_le_right _ _)
      exact hm_le.trans (Nat.floor_le (by positivity))
    have hge : |θ| - (m : ℝ) / (2 : ℝ) ^ (L - 1) ≤ ((2 : ℝ) ^ (L - 1))⁻¹ := by
      by_cases hcap : ⌊|θ| * (2 : ℝ) ^ (L - 1)⌋₊ ≤ 2 ^ (L - 1) - 1
      · have hm_eq : m = ⌊|θ| * (2 : ℝ) ^ (L - 1)⌋₊ := Nat.min_eq_right hcap
        have hlt : |θ| * (2 : ℝ) ^ (L - 1) < (m : ℝ) + 1 := by
          rw [hm_eq]; exact Nat.lt_floor_add_one _
        rw [inv_eq_one_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ h2pos]
        linarith
      · have hm_eq : m = 2 ^ (L - 1) - 1 := Nat.min_eq_left (by omega)
        have hpos_pow : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
        have hm_cast : (m : ℝ) = (2 : ℝ) ^ (L - 1) - 1 := by
          rw [hm_eq, Nat.cast_sub hpos_pow]; norm_num
        rw [hm_cast, inv_eq_one_div, sub_div, div_self (ne_of_gt h2pos)]
        linarith
    rw [abs_of_nonneg (by linarith)]
    exact hge
  have hval : θ - signedBinaryValue (classicalPreprocess L v i) =
      (if θ < 0 then -1 else 1) * (|θ| - signedBinaryMagnitude (classicalPreprocess L v i)) := by
    unfold signedBinaryValue
    rw [hsign]
    by_cases hneg : θ < 0
    · simp only [hneg, decide_true, ↓reduceIte, abs_of_neg hneg]
      ring
    · simp only [hneg, decide_false, ↓reduceIte, Bool.false_eq_true, one_mul,
        abs_of_nonneg (not_lt.mp hneg)]
  rw [hval, abs_mul]
  have hunit : |(if θ < 0 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
  rw [hunit, one_mul]
  exact hmag_err

/-- Reconstructed raw amplitude $\sin(\frac{\pi}{2}\tilde\theta_i) \in [-1, 1]$ from an $L$-bit
binary row. -/
noncomputable def reconstructedAmplitude {L : ℕ} (row : Fin L → Bool) : ℝ :=
  Real.sin ((Real.pi / 2) * signedBinaryValue row)

/-- Characterization of `reconstructedAmplitude`. -/
theorem reconstructedAmplitude_eq {L : ℕ} (row : Fin L → Bool) :
    reconstructedAmplitude row = Real.sin ((Real.pi / 2) * signedBinaryValue row) := by
  rfl

/-- Every reconstructed amplitude satisfies `reconstructedAmplitude row ^ 2 ≤ 1`. -/
theorem reconstructedAmplitude_sq_le_one {L : ℕ} (row : Fin L → Bool) :
    reconstructedAmplitude row ^ 2 ≤ 1 :=
  Real.sin_sq_le_one _

/-- Amplitude reconstruction error bound (`main.tex:256`): for `v ≠ 0` and `L ≥ 1`, the encoded
amplitude converges to `v i / ‖v‖` with error at most `(π / 2) * 2^(-(L-1))`. -/
theorem abs_reconstructed_sub_normalized_le {ι : Type*} [Fintype ι]
    {L : ℕ} (hL : 1 ≤ L) {v : ι → ℝ} (hv : v ≠ 0) (i : ι) :
    |reconstructedAmplitude (classicalPreprocess L v i) - v i / ‖v‖| ≤
      (Real.pi / 2) * (2 : ℝ)⁻¹ ^ (L - 1) := by
  rw [reconstructedAmplitude, ← sin_half_pi_mul_rescaledAngle hv i]
  have hlip := Real.lipschitzWith_sin.dist_le_mul
    ((Real.pi / 2) * signedBinaryValue (classicalPreprocess L v i))
    ((Real.pi / 2) * rescaledAngle v i)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
  have hsub : |(Real.pi / 2) * signedBinaryValue (classicalPreprocess L v i) -
      (Real.pi / 2) * rescaledAngle v i| =
      (Real.pi / 2) * |rescaledAngle v i - signedBinaryValue (classicalPreprocess L v i)| := by
    rw [← mul_sub, abs_mul, abs_of_pos (half_pos Real.pi_pos), abs_sub_comm]
  rw [hsub] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left
    (abs_rescaledAngle_sub_classicalPreprocess_le hL v i) (le_of_lt (half_pos Real.pi_pos)))

/-! ### Single-qubit $R_y$ gate and single-element encoding (Section 3.1) -/

/-- The rotation angles $\phi_0 = 2\pi$ and $\phi_l = \pi / 2^l$ for $l \ge 1$
(`main.tex:319-323`, Eq. `phi_angles`). -/
noncomputable def phiAngle (l : ℕ) : ℝ :=
  if l = 0 then 2 * Real.pi else Real.pi / (2 : ℝ) ^ l

/-- `phiAngle 0 = 2 * π`. -/
@[simp] theorem phiAngle_zero : phiAngle 0 = 2 * Real.pi := by
  simp [phiAngle]

/-- For `l ≠ 0`, `phiAngle l = π / 2 ^ l`. -/
theorem phiAngle_of_ne_zero {l : ℕ} (hl : l ≠ 0) : phiAngle l = Real.pi / (2 : ℝ) ^ l := by
  simp [phiAngle, hl]

/-- Total rotation angle $\sum_{l=0}^{L-1} B_{i,l} \phi_l$ for an $L$-bit row. -/
noncomputable def rowAngleSum {L : ℕ} (row : Fin L → Bool) : ℝ :=
  ∑ l : Fin L, if row l then phiAngle l.val else 0

/-- Expansion of `rowAngleSum` as a finite sum over `Fin L`. -/
theorem rowAngleSum_eq {L : ℕ} (row : Fin L → Bool) :
    rowAngleSum row = ∑ l : Fin L, if row l then phiAngle l.val else 0 := by
  rfl

/-- Half of `rowAngleSum row` decomposes into the sign-flip shift `B_{i,0} · π` plus
`(π / 2) * signedBinaryMagnitude row`. -/
theorem rowAngleSum_div_two {L : ℕ} (row : Fin L → Bool) :
    rowAngleSum row / 2 =
      (if signBit row then Real.pi else 0) + (Real.pi / 2) * signedBinaryMagnitude row := by
  unfold rowAngleSum signedBinaryMagnitude
  rw [Finset.sum_div, Finset.mul_sum]
  cases L with
  | zero =>
    simp [signBit]
  | succ k =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, mul_zero, zero_add, Fin.val_succ, Nat.succ_ne_zero]
    have h0 : (if row 0 then phiAngle 0 else 0) / 2 = if signBit row then Real.pi else 0 := by
      simp only [signBit, Nat.zero_lt_succ, ↓reduceDIte, phiAngle, ↓reduceIte]
      change (if row 0 then 2 * Real.pi else 0) / 2 = if row 0 then Real.pi else 0
      cases row 0 <;> simp [mul_div_cancel_left₀]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [phiAngle, Nat.succ_ne_zero, ↓reduceIte]
    cases row j.succ
    · simp
    · simp only [↓reduceIte, inv_pow]
      ring

/-- Cosine of `rowAngleSum row / 2` factors out the sign `(-1)^{B_{i,0}}` (`main.tex:337`). -/
theorem cos_rowAngleSum_div_two {L : ℕ} (row : Fin L → Bool) :
    Real.cos (rowAngleSum row / 2) =
      (if signBit row then (-1 : ℝ) else 1) *
        Real.cos ((Real.pi / 2) * signedBinaryMagnitude row) := by
  rw [rowAngleSum_div_two]
  cases signBit row
  · simp
  · simp [Real.cos_add]

/-- Sine of `rowAngleSum row / 2` equals `(-1)^{B_{i,0}} sin((π/2) ∑_{j≥1} 2^{-j} B_{i,j})`
and equivalently `reconstructedAmplitude row` (`main.tex:338`). -/
theorem sin_rowAngleSum_div_two {L : ℕ} (row : Fin L → Bool) :
    Real.sin (rowAngleSum row / 2) = reconstructedAmplitude row := by
  rw [rowAngleSum_div_two, reconstructedAmplitude, signedBinaryValue]
  cases signBit row
  · simp
  · simp [Real.sin_add]

/-- The $2 \times 2$ single-qubit $R_y(\theta)$ rotation matrix
`[[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def rotYMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true  => -(Real.sin (θ / 2) : ℂ)
    | true,  false => (Real.sin (θ / 2) : ℂ)
    | true,  true  => (Real.cos (θ / 2) : ℂ)

/-- `(0, 0)` entry of `rotYMatrix θ`. -/
@[simp] theorem rotYMatrix_false_false (θ : ℝ) :
    rotYMatrix θ false false = (Real.cos (θ / 2) : ℂ) := by rfl

/-- `(0, 1)` entry of `rotYMatrix θ`. -/
@[simp] theorem rotYMatrix_false_true (θ : ℝ) :
    rotYMatrix θ false true = -(Real.sin (θ / 2) : ℂ) := by rfl

/-- `(1, 0)` entry of `rotYMatrix θ`. -/
@[simp] theorem rotYMatrix_true_false (θ : ℝ) :
    rotYMatrix θ true false = (Real.sin (θ / 2) : ℂ) := by rfl

/-- `(1, 1)` entry of `rotYMatrix θ`. -/
@[simp] theorem rotYMatrix_true_true (θ : ℝ) :
    rotYMatrix θ true true = (Real.cos (θ / 2) : ℂ) := by rfl

/-- Multiplication law $R_y(\alpha) R_y(\beta) = R_y(\alpha + \beta)$. -/
theorem rotYMatrix_mul (α β : ℝ) : rotYMatrix α * rotYMatrix β = rotYMatrix (α + β) := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  have hcos : Real.cos ((α + β) / 2) =
      Real.cos (α / 2) * Real.cos (β / 2) - Real.sin (α / 2) * Real.sin (β / 2) := by
    rw [add_div, Real.cos_add]
  have hsin : Real.sin ((α + β) / 2) =
      Real.sin (α / 2) * Real.cos (β / 2) + Real.cos (α / 2) * Real.sin (β / 2) := by
    rw [add_div, Real.sin_add]
  cases b <;> cases c <;>
    simp only [rotYMatrix, Matrix.of_apply, hcos, hsin] <;> push_cast <;> ring

/-- Zero rotation is the identity: $R_y(0) = I$. -/
@[simp] theorem rotYMatrix_zero : rotYMatrix 0 = 1 := by
  ext b c
  cases b <;> cases c <;> simp [rotYMatrix]

/-- Conjugate transpose of $R_y(\theta)$ is $R_y(-\theta)$. -/
theorem star_rotYMatrix (θ : ℝ) : star (rotYMatrix θ) = rotYMatrix (-θ) := by
  ext b c
  cases b <;> cases c <;>
    simp [rotYMatrix, Matrix.star_apply, neg_div, Real.cos_neg, Real.sin_neg,
      -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Every $R_y(\theta)$ matrix is unitary. -/
theorem rotYMatrix_mem_unitaryGroup (θ : ℝ) : rotYMatrix θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_rotYMatrix, rotYMatrix_mul, add_neg_cancel, rotYMatrix_zero]

/-- Single-qubit $R_y(\theta)$ gate as a `Cslib.Quantum.Gate 1`. -/
noncomputable def rotYGate (θ : ℝ) : Cslib.Quantum.Gate 1 :=
  ⟨(rotYMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rotYMatrix_mem_unitaryGroup θ)⟩

/-- Entry evaluation of `rotYGate θ`. -/
theorem rotYGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotYGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotYMatrix θ (y 0) (x 0) := by
  rfl

/-- Composition of $R_y$ gates adds their angles: $R_y(\alpha) R_y(\beta) = R_y(\alpha + \beta)$. -/
theorem rotYGate_mul (α β : ℝ) : rotYGate α * rotYGate β = rotYGate (α + β) := by
  apply Subtype.ext
  change (rotYMatrix α).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) *
    (rotYMatrix β).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) =
    (rotYMatrix (α + β)).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)
  rw [Matrix.submatrix_mul_equiv, rotYMatrix_mul]

/-- Zero-angle $R_y$ gate is the identity gate. -/
@[simp] theorem rotYGate_zero : rotYGate 0 = 1 := by
  apply Subtype.ext
  change (rotYMatrix 0).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool) = 1
  rw [rotYMatrix_zero, Matrix.submatrix_one_equiv]

/-- All $R_y$ gates pairwise commute (`main.tex:346`). -/
theorem rotYGate_comm (α β : ℝ) : rotYGate α * rotYGate β = rotYGate β * rotYGate α := by
  rw [rotYGate_mul, rotYGate_mul, add_comm]

/-- Applying `rotYGate θ` to `|0⟩` produces `cos(θ/2)|0⟩ + sin(θ/2)|1⟩` (`main.tex:333`). -/
theorem unitaryEquiv_rotYGate_ket_false (θ : ℝ) :
    Cslib.Quantum.unitaryEquiv (rotYGate θ) (Cslib.Quantum.ket (fun _ : Fin 1 ↦ false)) =
      (Real.cos (θ / 2) : ℂ) • Cslib.Quantum.ket (fun _ : Fin 1 ↦ false) +
        (Real.sin (θ / 2) : ℂ) • Cslib.Quantum.ket (fun _ : Fin 1 ↦ true) := by
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    ket_apply]
  rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ false)]
  · simp only [↓reduceIte, mul_one, rotYGate_apply]
    have hy0 : (y = fun _ ↦ false) ↔ y 0 = false := by
      constructor
      · intro h; simp [h]
      · intro h; ext i; fin_cases i; exact h
    have hy1 : (y = fun _ ↦ true) ↔ y 0 = true := by
      constructor
      · intro h; simp [h]
      · intro h; ext i; fin_cases i; exact h
    simp only [hy0, hy1]
    cases y 0 <;> simp [rotYMatrix]
  · intro x _ hx
    simp [hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Single-element encoding circuit (`main.tex:332,355-365`, Fig. `mcx_encoder`): applies
$R_y(\phi_l)^{B_{i,l}}$ for $l = 0, \dots, L-1$ sequentially on a single qubit. -/
noncomputable def singleElementEncoderCircuit {L : ℕ} (row : Fin L → Bool) :
    Cslib.Quantum.Circuit 1 :=
  (List.finRange L).map fun l ↦
    { arity := 1
      gate := rotYGate (if row l then phiAngle l.val else 0)
      wires := Function.Embedding.refl (Fin 1) }

private theorem placedGate_rotY_matrix_eq (θ : ℝ) :
    (PlacedGate.mk 1 (rotYGate θ) (Function.Embedding.refl (Fin 1))).matrix = rotYGate θ := by
  apply Subtype.ext
  ext y x
  rw [PlacedGate.matrix_apply]
  have hcomp : y ∘ ⇑(Function.Embedding.refl (Fin 1)) = y ∧
      x ∘ ⇑(Function.Embedding.refl (Fin 1)) = x := ⟨rfl, rfl⟩
  simp [hcomp.1, hcomp.2]

/-- The matrix of `singleElementEncoderCircuit row` equals `rotYGate (rowAngleSum row)`. -/
theorem matrix_singleElementEncoderCircuit {L : ℕ} (row : Fin L → Bool) :
    Circuit.matrix (singleElementEncoderCircuit row) = rotYGate (rowAngleSum row) := by
  unfold singleElementEncoderCircuit rowAngleSum
  have hfold : ∀ (ls : List (Fin L)),
      Circuit.matrix (ls.map fun l ↦
        PlacedGate.mk 1 (rotYGate (if row l then phiAngle l.val else 0))
          (Function.Embedding.refl (Fin 1))) =
      rotYGate (ls.map (fun l ↦ if row l then phiAngle l.val else 0)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, Circuit.matrix_cons, ih, placedGate_rotY_matrix_eq, rotYGate_mul,
        List.map_cons, List.sum_cons, add_comm]
  rw [hfold]
  congr 1

/-- Running `singleElementEncoderCircuit row` on `|0⟩` produces
`cos(rowAngleSum row / 2)|0⟩ + sin(rowAngleSum row / 2)|1⟩` (`main.tex:333`). -/
theorem run_singleElementEncoderCircuit {L : ℕ} (row : Fin L → Bool) :
    Circuit.run (singleElementEncoderCircuit row) (fun _ ↦ false) =
      (Real.cos (rowAngleSum row / 2) : ℂ) • ket (fun _ : Fin 1 ↦ false) +
        (Real.sin (rowAngleSum row / 2) : ℂ) • ket (fun _ : Fin 1 ↦ true) := by
  rw [Circuit.run, Circuit.eval, matrix_singleElementEncoderCircuit,
    unitaryEquiv_rotYGate_ket_false]

/-- Exact single-element reconstruction (`main.tex:337-345`, repaired Eq. 343): when `row`
represents `rescaledAngle v i` exactly (`rescaledAngle v i = signedBinaryValue row`) and `v ≠ 0`,
running `singleElementEncoderCircuit row` on `|0⟩` produces
`(-1)^{B_{i,0}} √(1 - (v i / ‖v‖)^2) |0⟩ + (v i / ‖v‖) |1⟩`. -/
theorem run_singleElementEncoderCircuit_exact {ι : Type*} [Fintype ι] {L : ℕ}
    {v : ι → ℝ} (hv : v ≠ 0) (i : ι) (row : Fin L → Bool)
    (hrep : rescaledAngle v i = signedBinaryValue row) :
    Circuit.run (singleElementEncoderCircuit row) (fun _ ↦ false) =
      (((if signBit row then (-1 : ℝ) else 1) * Real.sqrt (1 - (v i / ‖v‖) ^ 2) : ℝ) : ℂ) •
          ket (fun _ : Fin 1 ↦ false) +
        ((v i / ‖v‖ : ℝ) : ℂ) • ket (fun _ : Fin 1 ↦ true) := by
  rw [run_singleElementEncoderCircuit, cos_rowAngleSum_div_two, sin_rowAngleSum_div_two,
    reconstructedAmplitude, ← hrep, sin_half_pi_mul_rescaledAngle hv i]
  have hcos : Real.cos ((Real.pi / 2) * signedBinaryMagnitude row) =
      Real.sqrt (1 - (v i / ‖v‖) ^ 2) := by
    have hcos_eq : Real.cos ((Real.pi / 2) * signedBinaryMagnitude row) =
        Real.cos ((Real.pi / 2) * rescaledAngle v i) := by
      rw [hrep, signedBinaryValue]
      cases signBit row <;> simp [Real.cos_neg]
    rw [hcos_eq, cos_half_pi_mul_rescaledAngle]
  rw [hcos]

/-- Counterexample to the literal parenthesized sign expression in `main.tex:343` (Section 3.1):
for `v = (-√2 / 2, 1)` (so `‖v‖ = 1`, `v 0 / ‖v‖ = -√2 / 2 < 0`, `θ_0 = -1/2`) and exact 2-bit
encoding `row = ![true, true]`, the actual single-qubit circuit output has `|1⟩`-amplitude
`-√2 / 2 = v 0 / ‖v‖`, whereas the literal parenthesized formula
`sign(v_0) * (√(1 - (v_0/v_∞)^2) |0⟩ + (v_0/v_∞) |1⟩)` assigns `|1⟩`-amplitude
`(-1) * (-√2 / 2) = +√2 / 2 ≠ -√2 / 2`. -/
theorem source_note_eq_343_counterexample :
    ∃ (v : Fin 2 → ℝ) (row : Fin 2 → Bool),
      v ≠ 0 ∧ v 0 < 0 ∧ rescaledAngle v 0 = signedBinaryValue row ∧
        (Circuit.run (singleElementEncoderCircuit row) (fun _ ↦ false)).ofLp (fun _ ↦ true) =
          ((v 0 / ‖v‖ : ℝ) : ℂ) ∧
        (((-1 : ℝ) * (v 0 / ‖v‖) : ℝ) : ℂ) ≠
          (Circuit.run (singleElementEncoderCircuit row) (fun _ ↦ false)).ofLp (fun _ ↦ true) := by
  let v : Fin 2 → ℝ := ![-(Real.sqrt 2 / 2), 1]
  let row : Fin 2 → Bool := ![true, true]
  have hv_norm : ‖v‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i
      · change |-(Real.sqrt 2 / 2)| ≤ 1
        rw [abs_neg, abs_of_nonneg (by positivity)]
        have hsqrt : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        linarith
      · change |(1 : ℝ)| ≤ 1
        norm_num
    · calc (1 : ℝ) = ‖v 1‖ := by simp [v]
        _ ≤ ‖v‖ := norm_le_pi_norm v 1
  have hv_ne : v ≠ 0 := by
    intro h
    have : ‖v‖ = 0 := by simp [h]
    linarith
  have hv0_neg : v 0 < 0 := by
    simp only [v, Matrix.cons_val_zero, neg_lt_zero]
    positivity
  have hrep : rescaledAngle v 0 = signedBinaryValue row := by
    rw [rescaledAngle, hv_norm, div_one]
    simp only [v, Matrix.cons_val_zero]
    have harcsin : Real.arcsin (-(Real.sqrt 2 / 2)) = -(Real.pi / 4) := by
      rw [Real.arcsin_neg, ← Real.sin_pi_div_four, Real.arcsin_sin] <;> linarith [Real.pi_pos]
    rw [harcsin]
    have hval : signedBinaryValue row = -(1 / 2 : ℝ) := by
      simp [signedBinaryValue, signBit, signedBinaryMagnitude, row, Fin.sum_univ_two]
    rw [hval]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
    ring
  have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hsign : signBit row = true := rfl
  refine ⟨v, row, hv_ne, hv0_neg, hrep, ?_, ?_⟩
  · rw [run_singleElementEncoderCircuit_exact hv_ne 0 row hrep, hsign]
    simp [ket_apply, hne]
  · rw [run_singleElementEncoderCircuit_exact hv_ne 0 row hrep, hsign]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, hne, ↓reduceIte,
      mul_zero, zero_add, mul_one]
    intro heq
    have hreal : (-1 : ℝ) * (v 0 / ‖v‖) = v 0 / ‖v‖ := by exact_mod_cast heq
    rw [hv_norm, div_one] at hreal
    linarith

/-! ### Data density parameter (Section 3.2, Eq. `density`) -/

/-- The data density parameter $\rho = \frac{1}{N} \sum_{i=0}^{N-1} (v_i / \Vert v \Vert_\infty)^2$
(`main.tex:433`, Eq. `density`). -/
noncomputable def dataDensity {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  (∑ i : ι, (v i / ‖v‖) ^ 2) / Fintype.card ι

/-- Formula for `dataDensity v`. -/
theorem dataDensity_eq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    dataDensity v = (∑ i : ι, (v i / ‖v‖) ^ 2) / Fintype.card ι := by
  rfl

/-- For any nonzero vector `v` on a nonempty finite index type `ι`, the data density satisfies
`1 / |ι| ≤ dataDensity v ≤ 1` (`main.tex:433`, Eq. `density`). -/
theorem dataDensity_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {v : ι → ℝ} (hv : v ≠ 0) :
    dataDensity v ∈ Set.Icc ((1 : ℝ) / Fintype.card ι) 1 := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hterm_le : ∀ i : ι, (v i / ‖v‖) ^ 2 ≤ 1 := by
    intro i
    have hm := div_norm_mem_Icc hv i
    nlinarith [hm.1, hm.2]
  have hexists_max : ∃ i₀ : ι, |v i₀| = ‖v‖ := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |v i|) Finset.univ_nonempty
    refine ⟨i₀, le_antisymm ?_ ?_⟩
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm v i₀
    · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro i
      simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)
  refine ⟨?_, ?_⟩
  · unfold dataDensity
    rw [div_le_div_iff_of_pos_right hcard_pos]
    obtain ⟨i₀, hi₀⟩ := hexists_max
    have hsq : (v i₀ / ‖v‖) ^ 2 = 1 := by
      rw [div_pow, ← sq_abs (v i₀), hi₀, div_self (pow_ne_zero 2 (ne_of_gt hnorm_pos))]
    calc (1 : ℝ) = (v i₀ / ‖v‖) ^ 2 := hsq.symm
      _ ≤ ∑ i : ι, (v i / ‖v‖) ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ (v i / ‖v‖) ^ 2) (fun i _ ↦ sq_nonneg _)
          (Finset.mem_univ i₀)
  · unfold dataDensity
    rw [div_le_one hcard_pos]
    calc ∑ i : ι, (v i / ‖v‖) ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = Fintype.card ι := by simp

/-- Expected number of attempts `1 / dataDensity v` lies in `[1, |ι|]` (`main.tex:959`). -/
theorem inv_dataDensity_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {v : ι → ℝ} (hv : v ≠ 0) :
    (dataDensity v)⁻¹ ∈ Set.Icc (1 : ℝ) (Fintype.card ι) := by
  have hmem := dataDensity_mem_Icc hv
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_pos : 0 < dataDensity v := lt_of_lt_of_le (div_pos one_pos hcard_pos) hmem.1
  refine ⟨?_, ?_⟩
  · exact (one_le_inv₀ hρ_pos).mpr hmem.2
  · rw [inv_le_comm₀ hρ_pos hcard_pos]
    simpa [one_div] using hmem.1

/-- Tightness of the lower bound `dataDensity = 1 / 2^n` on a 1-hot vector. -/
theorem dataDensity_oneHot (n : ℕ) :
    dataDensity (fun x : Fin n → Bool ↦ if x = fun _ ↦ false then (1 : ℝ) else 0) =
      1 / (2 ^ n : ℝ) := by
  let e : (Fin n → Bool) → ℝ := fun x ↦ if x = fun _ ↦ false then 1 else 0
  have he_norm : ‖e‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro x; simp only [e]; split_ifs <;> norm_num
    · calc (1 : ℝ) = ‖e (fun _ ↦ false)‖ := by simp [e]
        _ ≤ ‖e‖ := norm_le_pi_norm e _
  change (∑ x : Fin n → Bool, (e x / ‖e‖) ^ 2) / Fintype.card (Fin n → Bool) = 1 / (2 ^ n : ℝ)
  rw [he_norm]
  have hsum : (∑ x : Fin n → Bool, (e x / 1) ^ 2) = 1 := by
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp [e]
    · intro x _ hx; simp [e, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

/-- Tightness of the upper bound `dataDensity = 1` on a constant nonzero vector. -/
theorem dataDensity_const_one (n : ℕ) :
    dataDensity (fun _ : Fin n → Bool ↦ (1 : ℝ)) = 1 := by
  let c : (Fin n → Bool) → ℝ := fun _ ↦ 1
  have hc_norm : ‖c‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro _; simp [c]
    · calc (1 : ℝ) = ‖c (fun _ ↦ false)‖ := by simp [c]
        _ ≤ ‖c‖ := norm_le_pi_norm c (fun _ ↦ false)
  change (∑ _ : Fin n → Bool, ((1 : ℝ) / ‖c‖) ^ 2) / Fintype.card (Fin n → Bool) = 1
  rw [hc_norm]
  simp

/-! ### Worked example from Section 2.1 (`main.tex:275-299`) -/

/-- The 8-entry real vector `v` from Section 2.1 (`main.tex:278`). -/
noncomputable def exampleVec : Fin 8 → ℝ :=
  fun i ↦ (![(15 : ℝ), 13, 10, -11, 12, -15, 5, 16] i) / Real.sqrt 1265

/-- The worked example vector `exampleVec` has unit Euclidean norm (`∑ v_i^2 = 1`). -/
theorem sum_sq_exampleVec : ∑ i : Fin 8, exampleVec i ^ 2 = 1 := by
  simp only [exampleVec, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1265)]
  norm_num

/-- The $\ell^\infty$ norm of `exampleVec` is `16 / √1265`. -/
theorem norm_exampleVec : ‖exampleVec‖ = 16 / Real.sqrt 1265 := by
  have hsq : 0 < Real.sqrt 1265 := Real.sqrt_pos.mpr (by norm_num)
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · change |(15 : ℝ) / Real.sqrt 1265| ≤ 16 / Real.sqrt 1265
      rw [abs_div, abs_of_pos hsq, div_le_div_iff_of_pos_right hsq]; norm_num
    · change |(13 : ℝ) / Real.sqrt 1265| ≤ 16 / Real.sqrt 1265
      rw [abs_div, abs_of_pos hsq, div_le_div_iff_of_pos_right hsq]; norm_num
    · change |(10 : ℝ) / Real.sqrt 1265| ≤ 16 / Real.sqrt 1265
      rw [abs_div, abs_of_pos hsq, div_le_div_iff_of_pos_right hsq]; norm_num
    · change |(-11 : ℝ) / Real.sqrt 1265| ≤ 16 / Real.sqrt 1265
      rw [abs_div, abs_of_pos hsq, div_le_div_iff_of_pos_right hsq]; norm_num
    · change |(12 : ℝ) / Real.sqrt 1265| ≤ 16 / Real.sqrt 1265
      rw [abs_div, abs_of_pos hsq, div_le_div_iff_of_pos_right hsq]; norm_num
    · change |(-15 : ℝ) / Real.sqrt 1265| ≤ 16 / Real.sqrt 1265
      rw [abs_div, abs_of_pos hsq, div_le_div_iff_of_pos_right hsq]; norm_num
    · change |(5 : ℝ) / Real.sqrt 1265| ≤ 16 / Real.sqrt 1265
      rw [abs_div, abs_of_pos hsq, div_le_div_iff_of_pos_right hsq]; norm_num
    · change |(16 : ℝ) / Real.sqrt 1265| ≤ 16 / Real.sqrt 1265
      rw [abs_div, abs_of_pos hsq, div_le_div_iff_of_pos_right hsq]; norm_num
  · calc 16 / Real.sqrt 1265 = ‖exampleVec 7‖ := by
          simp [exampleVec, Real.norm_eq_abs, abs_of_pos hsq]
      _ ≤ ‖exampleVec‖ := norm_le_pi_norm exampleVec 7

/-- The exact data density of `exampleVec` is `1265 / (8 * 256) = 1265 / 2048`. -/
theorem dataDensity_exampleVec : dataDensity exampleVec = 1265 / 2048 := by
  unfold dataDensity
  rw [norm_exampleVec]
  have hsq : Real.sqrt 1265 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp only [exampleVec, Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fintype.card_fin]
  field_simp [hsq]
  norm_num

/-- The `8 × 5` binary matrix $\mathbf{B}$ from Eq. `eq:example_B` (`main.tex:289-298`). -/
def exampleB : Fin 8 → Fin 5 → Bool :=
  ![ ![false, true,  true,  false, false],
     ![false, true,  false, false, true],
     ![false, false, true,  true,  false],
     ![true,  false, true,  true,  true],
     ![false, true,  false, false, false],
     ![true,  true,  true,  false, false],
     ![false, false, false, true,  true],
     ![false, true,  true,  true,  true] ]

/-- Exact signed binary angle values of the 8 rows of `exampleB` (`main.tex:289-298`). -/
theorem signedBinaryValue_exampleB :
    (fun i : Fin 8 ↦ signedBinaryValue (exampleB i)) =
      ![(12 / 16 : ℝ), 9 / 16, 6 / 16, -(7 / 16), 8 / 16, -(12 / 16), 3 / 16, 15 / 16] := by
  ext i
  fin_cases i <;>
    simp [signedBinaryValue, signBit, signedBinaryMagnitude, exampleB, Fin.sum_univ_five] <;>
    norm_num

end Papers.arxiv_2505_06054
