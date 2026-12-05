module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Sperling, Sandeep S. Kulkarni, "SONNI:
   Secure Oblivious Neural Network Inference", arXiv:2504.18974,
   https://arxiv.org/abs/2504.18974. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SONNI Core Definitions, Multikey FHE Model, and the Silver Platter Attack

This module defines the foundational mathematical structures for Luke Sperling and Sandeep S.
Kulkarni, *SONNI: Secure Oblivious Neural Network Inference* (`arXiv:2504.18974`), covering:

- Section 2 (`sec:background`): batched FHE slot vectors (`Fin (d + m) → R`), elementwise
  homomorphic arithmetic, cyclic slot rotations, and multikey encryption with partial decryption
  and combination.
- Section 3 (`sec:atk`): the baseline outsourced oblivious neural network inference protocol
  (Chen et al., 2019) and the **Silver Platter** model-stealing attack, in which a malicious server
  colluding with a client substitutes an encryption of the model parameters for the inference
  output and succeeds with probability `1` without detection.
- Section 4.3 (`sec:protocoldetails`): uniform quantization (`UniformQuantizer`) used to absorb
  bounded FHE approximation noise during oblivious result checking.

## Main definitions

- `Papers.arxiv_2504_18974.padClientVector`, `padProviderVector`, `appendSlotVectors`: slot
  vector padding and concatenation for client input `x` and provider verification input `y`.
- `Papers.arxiv_2504_18974.cyclicShift`, `rotateSlots`, `leftRotateSlots`: cyclic slot rotations
  on `Fin n → R`.
- `Papers.arxiv_2504_18974.UniformQuantizer`: uniform interval quantizer with noise tolerance.
- `Papers.arxiv_2504_18974.MultikeyFHE`: algebraic model of a two-key homomorphic encryption
  scheme supporting client/provider encryption, homomorphic addition, multiplication, plaintext
  masking, partial decryption, and combination.
- `Papers.arxiv_2504_18974.linearMultikeyFHE`: a concrete, non-degenerate Chen-style linear
  triple multikey FHE instantiation over any commutative ring.
- `Papers.arxiv_2504_18974.standardONNIDecrypt`, `silverPlatterCiphertext`: the baseline
  Chen et al. outsourced inference protocol and its Silver Platter attack.

## Main results

- `Papers.arxiv_2504_18974.UniformQuantizer.quantizeScalar_eq_of_noise_lt`: bounded FHE noise
  inside the quantization margin preserves quantized values.
- `Papers.arxiv_2504_18974.silverPlatter_recovers_model`: in the baseline multikey ONNI
  protocol, the Silver Platter attack recovers the exact model parameters while leaving the
  provider unable to detect tampering.
-/

public section

namespace Papers.arxiv_2504_18974

/-! ### Batched FHE Slot Vector Operations -/

/-- Pad a client input vector `x : Fin d → R` with `m` trailing zeros to form a `(d + m)`-slot
plaintext vector `(x[0], ..., x[d-1], 0, ..., 0)` (Algorithm 1, Step 1). -/
def padClientVector {d m : ℕ} {R : Type*} [Zero R] (x : Fin d → R) : Fin (d + m) → R :=
  Fin.addCases x (fun _ ↦ 0)

/-- Embed a provider verification vector `y : Fin m → R` into the trailing `m` slots of a
`(d + m)`-slot plaintext vector `(0, ..., 0, y[0], ..., y[m-1])`. -/
def padProviderVector {d m : ℕ} {R : Type*} [Zero R] (y : Fin m → R) : Fin (d + m) → R :=
  Fin.addCases (fun _ ↦ 0) y

/-- Concatenate client vector `x : Fin d → R` and provider vector `y : Fin m → R` into a single
`(d + m)`-slot plaintext vector (Algorithm 1, Step 2). -/
def appendSlotVectors {d m : ℕ} {R : Type*} (x : Fin d → R) (y : Fin m → R) : Fin (d + m) → R :=
  Fin.addCases x y

/-- Elementwise addition on batched slot vectors. -/
def slotAdd {n : ℕ} {R : Type*} [Add R] (u v : Fin n → R) : Fin n → R :=
  fun i ↦ u i + v i

/-- Elementwise multiplication on batched slot vectors. -/
def slotMul {n : ℕ} {R : Type*} [Mul R] (u v : Fin n → R) : Fin n → R :=
  fun i ↦ u i * v i

/-- Elementwise division used by the client in Algorithm 1 Step 16 to unmask `f'(x)` once the
provider reveals the nonzero random mask `rand`. -/
def unmaskSlots {n : ℕ} {R : Type*} [Div R] (masked rand : Fin n → R) : Fin n → R :=
  fun i ↦ masked i / rand i

/-- Permute a slot vector by `σ : Equiv.Perm (Fin n)`, sending slot `j` to slot `σ j`. -/
def permuteSlots {n : ℕ} {R : Type*} (σ : Equiv.Perm (Fin n)) (v : Fin n → R) : Fin n → R :=
  fun i ↦ v (σ.symm i)

/-- Standard basis mask vector `e_idx` with `1` at slot `idx` and `0` elsewhere (Algorithm 2). -/
def slotMask {n : ℕ} {R : Type*} [Zero R] [One R] (idx : Fin n) : Fin n → R :=
  fun j ↦ if j = idx then 1 else 0

/-- Complement mask vector `1 - e_idx` with `0` at slot `idx` and `1` elsewhere (Algorithm 2). -/
def complSlotMask {n : ℕ} {R : Type*} [Zero R] [One R] (idx : Fin n) : Fin n → R :=
  fun j ↦ if j = idx then 0 else 1

/-- Cyclic right-shift permutation on `Fin n` by an integer offset `k`, mapping `j` to
`(j + k) mod n`. -/
def cyclicShift (n : ℕ) [NeZero n] (k : ℤ) : Equiv.Perm (Fin n) where
  toFun j := ⟨Int.toNat (((j.val : ℤ) + k) % (n : ℤ)), by
    have hn : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (NeZero.pos n)
    have hlt : ((j.val : ℤ) + k) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hn
    omega⟩
  invFun j := ⟨Int.toNat (((j.val : ℤ) - k) % (n : ℤ)), by
    have hn : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (NeZero.pos n)
    have hlt : ((j.val : ℤ) - k) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ hn
    omega⟩
  left_inv j := by
    ext
    have hn : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (NeZero.pos n)
    have hmod_nonneg : 0 ≤ ((j.val : ℤ) + k) % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn)
    have hval : (((j.val : ℤ) + k) % (n : ℤ) - k) % (n : ℤ) = (j.val : ℤ) := by
      have hsub : (((j.val : ℤ) + k) % (n : ℤ) - k) % (n : ℤ) =
          (((j.val : ℤ) + k) - k) % (n : ℤ) := by
        rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      rw [hsub, add_sub_cancel_right]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg j.val) (Int.ofNat_lt.mpr j.isLt)
    have hto : (Int.toNat (((j.val : ℤ) + k) % (n : ℤ)) : ℤ) = ((j.val : ℤ) + k) % (n : ℤ) :=
      Int.toNat_of_nonneg hmod_nonneg
    dsimp only
    rw [hto, hval]
    exact Int.toNat_natCast j.val
  right_inv j := by
    ext
    have hn : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (NeZero.pos n)
    have hmod_nonneg : 0 ≤ ((j.val : ℤ) - k) % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn)
    have hval : (((j.val : ℤ) - k) % (n : ℤ) + k) % (n : ℤ) = (j.val : ℤ) := by
      have hadd : (((j.val : ℤ) - k) % (n : ℤ) + k) % (n : ℤ) =
          (((j.val : ℤ) - k) + k) % (n : ℤ) := by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      rw [hadd, sub_add_cancel]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg j.val) (Int.ofNat_lt.mpr j.isLt)
    have hto : (Int.toNat (((j.val : ℤ) - k) % (n : ℤ)) : ℤ) = ((j.val : ℤ) - k) % (n : ℤ) :=
      Int.toNat_of_nonneg hmod_nonneg
    dsimp only
    rw [hto, hval]
    exact Int.toNat_natCast j.val

/-- Right cyclic rotation of a batched slot vector by `k` slots (moving slot `j` to `j + k mod n`),
as used in Algorithm 2 (`rotate(maskedvalue, d + i - index)`). -/
def rotateSlots {n : ℕ} [NeZero n] {R : Type*} (v : Fin n → R) (k : ℤ) : Fin n → R :=
  permuteSlots (cyclicShift n k) v

/-- Left cyclic rotation of a batched slot vector by `k` slots (moving slot `j` to `j - k mod n`),
matching the Section 2.1 illustration `Rotate([1,2,3,4], 1) = [2,3,4,1]`. -/
def leftRotateSlots {n : ℕ} [NeZero n] {R : Type*} (v : Fin n → R) (k : ℤ) : Fin n → R :=
  rotateSlots v (-k)

/-! ### Semantic API for Slot Vector Operations -/

@[simp]
theorem padClientVector_castAdd {d m : ℕ} {R : Type*} [Zero R] (x : Fin d → R) (j : Fin d) :
    padClientVector (m := m) x (Fin.castAdd m j) = x j := by
  simp [padClientVector]

@[simp]
theorem padClientVector_natAdd {d m : ℕ} {R : Type*} [Zero R] (x : Fin d → R) (i : Fin m) :
    padClientVector (m := m) x (Fin.natAdd d i) = 0 := by
  simp [padClientVector]

@[simp]
theorem padProviderVector_castAdd {d m : ℕ} {R : Type*} [Zero R] (y : Fin m → R) (j : Fin d) :
    padProviderVector (d := d) y (Fin.castAdd m j) = 0 := by
  simp [padProviderVector]

@[simp]
theorem padProviderVector_natAdd {d m : ℕ} {R : Type*} [Zero R] (y : Fin m → R) (i : Fin m) :
    padProviderVector (d := d) y (Fin.natAdd d i) = y i := by
  simp [padProviderVector]

@[simp]
theorem appendSlotVectors_castAdd {d m : ℕ} {R : Type*} (x : Fin d → R) (y : Fin m → R)
    (j : Fin d) : appendSlotVectors x y (Fin.castAdd m j) = x j := by
  simp [appendSlotVectors]

@[simp]
theorem appendSlotVectors_natAdd {d m : ℕ} {R : Type*} (x : Fin d → R) (y : Fin m → R)
    (i : Fin m) : appendSlotVectors x y (Fin.natAdd d i) = y i := by
  simp [appendSlotVectors]

/-- Adding the zero-padded client and provider vectors yields `appendSlotVectors x y`. -/
theorem padClientVector_add_padProviderVector {d m : ℕ} {R : Type*} [AddZeroClass R]
    (x : Fin d → R) (y : Fin m → R) :
    slotAdd (padClientVector (m := m) x) (padProviderVector (d := d) y) =
      appendSlotVectors x y := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [slotAdd]
  · simp [slotAdd]

/-- Coordinate evaluation of `slotAdd`. -/
theorem slotAdd_apply {n : ℕ} {R : Type*} [Add R] (u v : Fin n → R) (i : Fin n) :
    slotAdd u v i = u i + v i := by
  rfl

/-- Coordinate evaluation of `slotMul`. -/
theorem slotMul_apply {n : ℕ} {R : Type*} [Mul R] (u v : Fin n → R) (i : Fin n) :
    slotMul u v i = u i * v i := by
  rfl

/-- Coordinate evaluation of `unmaskSlots`. -/
theorem unmaskSlots_apply {n : ℕ} {R : Type*} [Div R] (masked rand : Fin n → R) (i : Fin n) :
    unmaskSlots masked rand i = masked i / rand i := by
  rfl

/-- Coordinate evaluation of `permuteSlots`. -/
theorem permuteSlots_apply {n : ℕ} {R : Type*} (σ : Equiv.Perm (Fin n)) (v : Fin n → R)
    (i : Fin n) : permuteSlots σ v i = v (σ.symm i) := by
  rfl

@[simp]
theorem permuteSlots_apply_perm {n : ℕ} {R : Type*} (σ : Equiv.Perm (Fin n)) (v : Fin n → R)
    (j : Fin n) : permuteSlots σ v (σ j) = v j := by
  simp [permuteSlots]

@[simp]
theorem permuteSlots_one {n : ℕ} {R : Type*} (v : Fin n → R) :
    permuteSlots 1 v = v := by
  funext i
  rfl

/-- Slot permutation respects composition of permutations in `Equiv.Perm (Fin n)`. -/
theorem permuteSlots_mul {n : ℕ} {R : Type*} (σ τ : Equiv.Perm (Fin n)) (v : Fin n → R) :
    permuteSlots (σ * τ) v = permuteSlots σ (permuteSlots τ v) := by
  funext i
  rfl

/-- Inverting a slot permutation recovers the original vector. -/
theorem permuteSlots_symm_self {n : ℕ} {R : Type*} (σ : Equiv.Perm (Fin n)) (v : Fin n → R) :
    permuteSlots σ.symm (permuteSlots σ v) = v := by
  funext i
  simp [permuteSlots]

/-- Slot permutation commutes with elementwise multiplication. -/
theorem permuteSlots_slotMul {n : ℕ} {R : Type*} [Mul R] (σ : Equiv.Perm (Fin n))
    (u v : Fin n → R) :
    permuteSlots σ (slotMul u v) = slotMul (permuteSlots σ u) (permuteSlots σ v) := by
  funext i
  simp [permuteSlots, slotMul]

/-- Slot permutation commutes with elementwise addition. -/
theorem permuteSlots_slotAdd {n : ℕ} {R : Type*} [Add R] (σ : Equiv.Perm (Fin n))
    (u v : Fin n → R) :
    permuteSlots σ (slotAdd u v) = slotAdd (permuteSlots σ u) (permuteSlots σ v) := by
  funext i
  simp [permuteSlots, slotAdd]

@[simp]
theorem slotMask_self {n : ℕ} {R : Type*} [Zero R] [One R] (idx : Fin n) :
    (slotMask idx : Fin n → R) idx = 1 := by
  simp [slotMask]

/-- `slotMask idx` vanishes at all indices `j ≠ idx`. -/
theorem slotMask_ne {n : ℕ} {R : Type*} [Zero R] [One R] {idx j : Fin n} (h : j ≠ idx) :
    (slotMask idx : Fin n → R) j = 0 := by
  simp [slotMask, h]

@[simp]
theorem complSlotMask_self {n : ℕ} {R : Type*} [Zero R] [One R] (idx : Fin n) :
    (complSlotMask idx : Fin n → R) idx = 0 := by
  simp [complSlotMask]

/-- `complSlotMask idx` equals `1` at all indices `j ≠ idx`. -/
theorem complSlotMask_ne {n : ℕ} {R : Type*} [Zero R] [One R] {idx j : Fin n} (h : j ≠ idx) :
    (complSlotMask idx : Fin n → R) j = 1 := by
  simp [complSlotMask, h]

/-- `slotMask idx` and `complSlotMask idx` partition the all-ones vector. -/
theorem slotMask_add_complSlotMask {n : ℕ} {R : Type*} [AddZeroClass R] [One R] (idx : Fin n) :
    slotAdd (slotMask idx : Fin n → R) (complSlotMask idx) = fun _ ↦ 1 := by
  funext j
  by_cases h : j = idx
  · subst h; simp [slotAdd]
  · simp [slotAdd, slotMask_ne h, complSlotMask_ne h]

/-- Shifting `src` by `dst - src` moves slot `src` directly to `dst`. -/
theorem cyclicShift_sub_apply {n : ℕ} [NeZero n] (src dst : Fin n) :
    cyclicShift n ((dst.val : ℤ) - (src.val : ℤ)) src = dst := by
  ext
  have hval : ((src.val : ℤ) + ((dst.val : ℤ) - (src.val : ℤ))) % (n : ℤ) = (dst.val : ℤ) := by
    rw [add_sub_cancel]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg dst.val) (Int.ofNat_lt.mpr dst.isLt)
  dsimp only [cyclicShift, Equiv.coe_fn_mk]
  rw [hval]
  exact Int.toNat_natCast dst.val

/-- Isolating slot `src` with `slotMask src` and rotating by `dst - src` places `v src` at slot
`dst` and `0` everywhere else. -/
theorem rotateSlots_slotMul_slotMask {n : ℕ} [NeZero n] {R : Type*} [MulZeroOneClass R]
    (v : Fin n → R) (src dst : Fin n) (j : Fin n) :
    rotateSlots (slotMul v (slotMask src)) ((dst.val : ℤ) - (src.val : ℤ)) j =
      if j = dst then v src else 0 := by
  rw [rotateSlots, permuteSlots_apply, slotMul_apply]
  by_cases h : j = dst
  · subst h
    have hsymm : (cyclicShift n ((j.val : ℤ) - (src.val : ℤ))).symm j = src := by
      rw [Equiv.symm_apply_eq]
      exact (cyclicShift_sub_apply src j).symm
    rw [hsymm, slotMask_self, mul_one, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
  · have hne : (cyclicShift n ((dst.val : ℤ) - (src.val : ℤ))).symm j ≠ src := by
      intro heq
      apply h
      have := congrArg (cyclicShift n ((dst.val : ℤ) - (src.val : ℤ))) heq
      rw [Equiv.apply_symm_apply, cyclicShift_sub_apply] at this
      exact this
    rw [slotMask_ne hne, mul_zero, ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]

/-- Section 2.1 (`main.tex:181`) concrete rotation check: left-rotating `[1, 2, 3, 4]` by `1`
yields `[2, 3, 4, 1]`. -/
theorem leftRotateSlots_example :
    leftRotateSlots (![1, 2, 3, 4] : Fin 4 → ℤ) 1 = ![2, 3, 4, 1] := by
  funext i
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide

/-- Exact unmasking recovery: dividing `slotMul v rand` by a nowhere-zero mask `rand` recovers `v`
exactly (Algorithm 1, Step 16). -/
theorem unmaskSlots_slotMul {n : ℕ} {R : Type*} [Field R] (v rand : Fin n → R)
    (hrand : ∀ i, rand i ≠ 0) :
    unmaskSlots (slotMul v rand) rand = v := by
  funext i
  simp [unmaskSlots, slotMul, mul_div_cancel_right₀ _ (hrand i)]

/-- Approximate unmasking error bound for CKKS: if the noisy masked decryption `noisy` is within
`η` of `slotMul honest rand` at slot `i`, then unmasking incurs error at most `η / |rand i|`. -/
theorem unmaskSlots_approx_error {n : ℕ} (honest noisy rand : Fin n → ℝ) (i : Fin n) {η : ℝ}
    (hrand : rand i ≠ 0) (hnoise : |noisy i - honest i * rand i| ≤ η) :
    |unmaskSlots noisy rand i - honest i| ≤ η / |rand i| := by
  have hpos : 0 < |rand i| := abs_pos.mpr hrand
  have hsub : unmaskSlots noisy rand i - honest i = (noisy i - honest i * rand i) / rand i := by
    simp only [unmaskSlots_apply]
    field_simp [hrand]
  rw [hsub, abs_div]
  exact div_le_div_of_nonneg_right hnoise hpos.le

/-! ### Uniform Quantization (Section 4.3.2) -/

/-- A uniform interval quantization scheme `q` of bin width `step > 0` (Section 4.3.2,
`main.tex:495`), mapping each real value to its nearest quantization bin index. -/
@[ext]
structure UniformQuantizer where
  /-- Width of each uniform quantization interval. -/
  step : ℝ
  /-- Positivity of the quantization interval width. -/
  step_pos : 0 < step

/-- Quantize a scalar real number to its nearest integer bin index `round (x / step)`. -/
noncomputable def UniformQuantizer.quantizeScalar (q : UniformQuantizer) (x : ℝ) : ℤ :=
  round (x / q.step)

/-- Apply uniform quantization entrywise to a vector of real values. -/
noncomputable def UniformQuantizer.quantizeVec {ι : Type*} (q : UniformQuantizer) (v : ι → ℝ) :
    ι → ℤ :=
  fun i ↦ q.quantizeScalar (v i)

/-- Noise tolerance of uniform quantization: if the exact value `x` lies within strict distance
`q.step / 2 - |y - x|` of a bin center `k * q.step`, then the noisy value `y` quantizes to the same
bin `k` as `x`. -/
theorem UniformQuantizer.quantizeScalar_eq_of_noise_lt (q : UniformQuantizer) (x y : ℝ) (k : ℤ)
    (hmargin : |x - (k : ℝ) * q.step| + |y - x| < q.step / 2) :
    q.quantizeScalar y = q.quantizeScalar x := by
  have hpos : 0 < q.step := q.step_pos
  have hne : q.step ≠ 0 := hpos.ne'
  have hx_lt : |x / q.step - (k : ℝ)| < 1 / 2 := by
    have hx1 : |x - (k : ℝ) * q.step| < q.step / 2 := by linarith [abs_nonneg (y - x)]
    have hdiv : x / q.step - (k : ℝ) = (x - (k : ℝ) * q.step) / q.step := by field_simp [hne]
    rw [hdiv, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
    linarith
  have hy_lt : |y / q.step - (k : ℝ)| < 1 / 2 := by
    have htri : |y - (k : ℝ) * q.step| ≤ |y - x| + |x - (k : ℝ) * q.step| := by
      have : y - (k : ℝ) * q.step = (y - x) + (x - (k : ℝ) * q.step) := by ring
      rw [this]
      exact abs_add_le _ _
    have hdiv : y / q.step - (k : ℝ) = (y - (k : ℝ) * q.step) / q.step := by field_simp [hne]
    rw [hdiv, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
    linarith
  have hround_of_abs : ∀ z : ℝ, |z - (k : ℝ)| < 1 / 2 → round z = k := by
    intro z hz
    rw [abs_lt] at hz
    rw [round_eq]
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  simp only [UniformQuantizer.quantizeScalar, hround_of_abs _ hx_lt, hround_of_abs _ hy_lt]

/-- Vector version of uniform quantization noise tolerance: if every coordinate satisfies the
margin condition, the client's noisy masked vector and provider's exact masked vector quantize
identically (Section 4.3.2, `main.tex:347, 495`). -/
theorem UniformQuantizer.quantizeVec_eq_of_noise_lt {ι : Type*} (q : UniformQuantizer)
    (exact noisy : ι → ℝ) (centers : ι → ℤ)
    (hmargin : ∀ i, |exact i - (centers i : ℝ) * q.step| + |noisy i - exact i| < q.step / 2) :
    q.quantizeVec noisy = q.quantizeVec exact := by
  funext i
  exact q.quantizeScalar_eq_of_noise_lt (exact i) (noisy i) (centers i) (hmargin i)

/-! ### Multikey Homomorphic Encryption Model (Sections 2.1–2.2) -/

/-- Algebraic specification of a two-key homomorphic encryption scheme over `(d + m)`-slot vectors
`Fin (d + m) → R` (Section 2.2, `main.tex:185-190`), capturing client and provider single-key
encryptions, lifting to symmetric multikey ciphertexts `enc_{c,p} = enc_{p,c}`, homomorphic
addition, multiplication, plaintext multiplication, partial decryption, and combination. -/
structure MultikeyFHE (d m : ℕ) (R : Type*) [CommRing R] where
  /-- Type of client public keys. -/
  ClientPK : Type*
  /-- Type of client secret keys. -/
  ClientSK : Type*
  /-- Type of provider public keys. -/
  ProviderPK : Type*
  /-- Type of provider secret keys. -/
  ProviderSK : Type*
  /-- Encryption randomness for client ciphertexts. -/
  ClientCoin : Type*
  /-- Encryption randomness for provider ciphertexts. -/
  ProviderCoin : Type*
  /-- Valid client key-pair relation. -/
  validClientKey : ClientPK → ClientSK → Prop
  /-- Valid provider key-pair relation. -/
  validProviderKey : ProviderPK → ProviderSK → Prop
  /-- Type of client-encrypted ciphertexts `enc_c(·)`. -/
  ClientCt : Type*
  /-- Type of provider-encrypted ciphertexts `enc_p(·)`. -/
  ProviderCt : Type*
  /-- Type of multikey ciphertexts `enc_{c,p}(·)`. -/
  JointCt : Type*
  /-- Type of client partial decryptions. -/
  ClientPartDec : Type*
  /-- Type of provider partial decryptions. -/
  ProviderPartDec : Type*
  /-- Encrypt a plaintext slot vector under the client's public key. -/
  encClient : ClientPK → ClientCoin → (Fin (d + m) → R) → ClientCt
  /-- Encrypt a plaintext slot vector under the provider's public key. -/
  encProvider : ProviderPK → ProviderCoin → (Fin (d + m) → R) → ProviderCt
  /-- Lift a client ciphertext to a multikey `(c, p)` ciphertext. -/
  liftClient : ClientPK → ProviderPK → ClientCt → JointCt
  /-- Lift a provider ciphertext to a multikey `(c, p)` ciphertext (used by the Silver Platter
  attack to convert `enc_p(f)` into `enc_{c,p}(f)`). -/
  liftProvider : ClientPK → ProviderPK → ProviderCt → JointCt
  /-- Homomorphic addition of multikey ciphertexts. -/
  addJoint : JointCt → JointCt → JointCt
  /-- Homomorphic elementwise multiplication of multikey ciphertexts. -/
  mulJoint : ClientPK → ProviderPK → JointCt → JointCt → JointCt
  /-- Homomorphic elementwise multiplication of a multikey ciphertext by a plaintext vector. -/
  mulPlaintext : JointCt → (Fin (d + m) → R) → JointCt
  /-- Partial decryption by the client using `sk_c`. -/
  partialDecClient : ClientSK → JointCt → ClientPartDec
  /-- Partial decryption by the provider using `sk_p`. -/
  partialDecProvider : ProviderSK → JointCt → ProviderPartDec
  /-- Combine both partial decryptions to recover the plaintext vector. -/
  combine : ClientPartDec → ProviderPartDec → (Fin (d + m) → R)
  /-- Correctness of decrypting a lifted client ciphertext. -/
  combine_liftClient : ∀ {pkC skC pkP skP r v},
    validClientKey pkC skC → validProviderKey pkP skP →
    combine (partialDecClient skC (liftClient pkC pkP (encClient pkC r v)))
      (partialDecProvider skP (liftClient pkC pkP (encClient pkC r v))) = v
  /-- Correctness of decrypting a lifted provider ciphertext. -/
  combine_liftProvider : ∀ {pkC skC pkP skP r v},
    validClientKey pkC skC → validProviderKey pkP skP →
    combine (partialDecClient skC (liftProvider pkC pkP (encProvider pkP r v)))
      (partialDecProvider skP (liftProvider pkC pkP (encProvider pkP r v))) = v
  /-- Homomorphic addition correctness on multikey ciphertexts. -/
  combine_addJoint : ∀ {pkC skC pkP skP c₁ c₂},
    validClientKey pkC skC → validProviderKey pkP skP →
    combine (partialDecClient skC (addJoint c₁ c₂)) (partialDecProvider skP (addJoint c₁ c₂)) =
      slotAdd (combine (partialDecClient skC c₁) (partialDecProvider skP c₁))
        (combine (partialDecClient skC c₂) (partialDecProvider skP c₂))
  /-- Homomorphic multiplication correctness on multikey ciphertexts. -/
  combine_mulJoint : ∀ {pkC skC pkP skP c₁ c₂},
    validClientKey pkC skC → validProviderKey pkP skP →
    combine (partialDecClient skC (mulJoint pkC pkP c₁ c₂))
      (partialDecProvider skP (mulJoint pkC pkP c₁ c₂)) =
      slotMul (combine (partialDecClient skC c₁) (partialDecProvider skP c₁))
        (combine (partialDecClient skC c₂) (partialDecProvider skP c₂))
  /-- Homomorphic plaintext multiplication correctness on multikey ciphertexts. -/
  combine_mulPlaintext : ∀ {pkC skC pkP skP c w},
    validClientKey pkC skC → validProviderKey pkP skP →
    combine (partialDecClient skC (mulPlaintext c w))
      (partialDecProvider skP (mulPlaintext c w)) =
      slotMul (combine (partialDecClient skC c) (partialDecProvider skP c)) w

/-- A concrete Chen-et-al.-style linear-triple multikey FHE instantiation over any commutative ring
`R`: a multikey ciphertext `(c₀, c₁, c₂)` satisfies `c₀ + c₁ * s_c + c₂ * s_p = v`, with additive
homomorphism, plaintext masking, and relinearized multiplication. This witnesses that
`MultikeyFHE` is inhabited on arbitrary non-degenerate dimensions `d, m` and rings `R`. -/
@[expose]
def linearMultikeyFHE (d m : ℕ) (R : Type*) [CommRing R] : MultikeyFHE d m R where
  ClientPK := R
  ClientSK := R
  ProviderPK := R
  ProviderSK := R
  ClientCoin := Fin (d + m) → R
  ProviderCoin := Fin (d + m) → R
  validClientKey pk sk := pk = sk
  validProviderKey pk sk := pk = sk
  ClientCt := (Fin (d + m) → R) × (Fin (d + m) → R)
  ProviderCt := (Fin (d + m) → R) × (Fin (d + m) → R)
  JointCt := (Fin (d + m) → R) × (Fin (d + m) → R) × (Fin (d + m) → R)
  ClientPartDec := (Fin (d + m) → R) × (Fin (d + m) → R)
  ProviderPartDec := Fin (d + m) → R
  encClient pkC r v := (fun i ↦ v i - r i * pkC, r)
  encProvider pkP r v := (fun i ↦ v i - r i * pkP, r)
  liftClient _ _ c := (c.1, c.2, fun _ ↦ 0)
  liftProvider _ _ c := (c.1, fun _ ↦ 0, c.2)
  addJoint c₁ c₂ :=
    (fun i ↦ c₁.1 i + c₂.1 i, fun i ↦ c₁.2.1 i + c₂.2.1 i, fun i ↦ c₁.2.2 i + c₂.2.2 i)
  mulJoint pkC pkP c₁ c₂ :=
    let v₁ := fun i ↦ c₁.1 i + c₁.2.1 i * pkC + c₁.2.2 i * pkP
    let v₂ := fun i ↦ c₂.1 i + c₂.2.1 i * pkC + c₂.2.2 i * pkP
    (fun i ↦ v₁ i * v₂ i, fun _ ↦ 0, fun _ ↦ 0)
  mulPlaintext c w :=
    (fun i ↦ c.1 i * w i, fun i ↦ c.2.1 i * w i, fun i ↦ c.2.2 i * w i)
  partialDecClient skC c := (c.1, fun i ↦ c.2.1 i * skC)
  partialDecProvider skP c := fun i ↦ c.2.2 i * skP
  combine pc pp := fun i ↦ pc.1 i + pc.2 i + pp i
  combine_liftClient := by
    intro pkC skC pkP skP r v hC hP
    subst hC; subst hP
    funext i
    ring
  combine_liftProvider := by
    intro pkC skC pkP skP r v hC hP
    subst hC; subst hP
    funext i
    ring
  combine_addJoint := by
    intro pkC skC pkP skP c₁ c₂ hC hP
    subst hC; subst hP
    funext i
    simp only [slotAdd_apply]
    ring
  combine_mulJoint := by
    intro pkC skC pkP skP c₁ c₂ hC hP
    subst hC; subst hP
    funext i
    simp only [slotMul_apply]
    ring
  combine_mulPlaintext := by
    intro pkC skC pkP skP c w hC hP
    subst hC; subst hP
    funext i
    simp only [slotMul_apply]
    ring

/-! ### Section 3: Baseline Outsourced ONNI and the Silver Platter Attack -/

/-- Execute the baseline multikey outsourced oblivious neural network inference protocol of
Chen et al. (2019) (Section 3, `main.tex:220-233`) for an arbitrary server response `serverCt`:
the provider performs partial decryption without checking the plaintext semantics, and the client
combines both partial decryptions to recover a vector. -/
def standardONNIDecrypt {d m : ℕ} {R : Type*} [CommRing R] (E : MultikeyFHE d m R)
    (skC : E.ClientSK) (skP : E.ProviderSK) (serverCt : E.JointCt) : Fin (d + m) → R :=
  E.combine (E.partialDecClient skC serverCt) (E.partialDecProvider skP serverCt)

/-- The **Silver Platter** attack ciphertext constructed by a malicious server in Section 3
(`main.tex:224`): instead of computing `enc_{c,p}(f(x))`, the server directly lifts the provider's
model-parameter ciphertext `enc_p(f)` to `enc_{c,p}(f)` and returns it for joint decryption. -/
def silverPlatterCiphertext {d m : ℕ} {R : Type*} [CommRing R] (E : MultikeyFHE d m R)
    (pkC : E.ClientPK) (pkP : E.ProviderPK) (ctModel : E.ProviderCt) : E.JointCt :=
  E.liftProvider pkC pkP ctModel

/-- **Section 3 Silver Platter Attack Correctness (`main.tex:132, 224, 233`)**: In the baseline
multikey ONNI protocol, returning `silverPlatterCiphertext` instead of `enc_{c,p}(f(x))` delivers
the exact model parameters `params` to the colluding client with probability `1` (deterministically
for every valid key pair and encryption coin), while the baseline provider performs no check and
never aborts. -/
theorem silverPlatter_recovers_model {d m : ℕ} {R : Type*} [CommRing R] (E : MultikeyFHE d m R)
    {pkC : E.ClientPK} {skC : E.ClientSK} {pkP : E.ProviderPK} {skP : E.ProviderSK}
    (hC : E.validClientKey pkC skC) (hP : E.validProviderKey pkP skP)
    (rP : E.ProviderCoin) (params : Fin (d + m) → R) :
    standardONNIDecrypt E skC skP
      (silverPlatterCiphertext E pkC pkP (E.encProvider pkP rP params)) = params :=
  E.combine_liftProvider hC hP

/-- Alternative multiplicative form of the Silver Platter attack (Section 3, `main.tex:186, 224`):
even if the server must produce a ciphertext via homomorphic multiplication of a client ciphertext
and the provider's parameter ciphertext, multiplying `enc_p(params)` by `enc_c(1)` recovers the
exact model parameters `params`. -/
theorem silverPlatter_mul_one_recovers_model {d m : ℕ} {R : Type*} [CommRing R]
    (E : MultikeyFHE d m R) {pkC : E.ClientPK} {skC : E.ClientSK} {pkP : E.ProviderPK}
    {skP : E.ProviderSK} (hC : E.validClientKey pkC skC) (hP : E.validProviderKey pkP skP)
    (rC : E.ClientCoin) (rP : E.ProviderCoin) (params : Fin (d + m) → R) :
    standardONNIDecrypt E skC skP
      (E.mulJoint pkC pkP
        (E.liftClient pkC pkP (E.encClient pkC rC (fun _ ↦ 1)))
        (E.liftProvider pkC pkP (E.encProvider pkP rP params))) = params := by
  rw [standardONNIDecrypt, E.combine_mulJoint hC hP, E.combine_liftClient hC hP,
    E.combine_liftProvider hC hP]
  funext i
  simp [slotMul]

end Papers.arxiv_2504_18974
