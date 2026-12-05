module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Correia, Ivan Silva, Ivone Amorim,
   Eva Maia, Isabel Praça, "Federated Learning: An approach with Hybrid Homomorphic Encryption",
   arXiv:2509.03427, https://arxiv.org/abs/2509.03427. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Federated Averaging, Quantization, Modular Decoding, and Chunking

This module formalizes the mathematical primitives and parameter bounds from
P. Correia, I. Silva, I. Amorim, E. Maia, and I. Praça,
*Federated Learning: An approach with Hybrid Homomorphic Encryption* (`arXiv:2509.03427`):

- Section 2.1, Eq. (1) (`main.tex:119-123`): Federated Averaging (`fedAvg`), deferred division
  (`main.tex:282`, Algorithm 3 line 393), range preservation, and perturbation stability.
- Section 5 (`main.tex:310-351`, `main.tex:363-404`, Algorithms 2 & 3): symmetric clipping,
  signed `int8` scale quantization (`127 / α`) and dequantization, error bounds, and a compiling
  counterexample to the prose formula `round(x * 2^(b-1) / α)` (`main.tex:316`) overflowing `int8`
  at `x = α`.
- Algorithm 3 (`main.tex:386-390`) & Section 6.2 (`main.tex:419-447`, Table 1): centered modular
  decoding over `ZMod q`, exact no-wraparound conditions for `q = 2^16 + 1 = 65537`, verification
  of the Table 1 configuration (`K = 4`, `n_k = 63`, `α = 5`), and compiling witnesses clarifying
  the exponent notation and signed half-modulus bound in `main.tex:420-421`.
- Algorithms 1–3 & Section 6.3 (`main.tex:473, 545-546`): chunk splitting/reassembly, linear HESD
  chunk-runtime scaling (`hesdTotalTime`, `sum_chunk_hesdTime`, `hesdTotalTime_le_linear`), and
  HHE vs. FHE communication volume comparisons (`hheUploadVolume`, `fheUploadVolume`,
  `hhe_upload_lt_fhe_upload`, `hhe_total_comm_gt_half_fhe`).
-/

public section

namespace Papers.arxiv_2509_03427

/-! ### Section 2.1 (Eq. 1): Federated Averaging and Deferred Division -/

/-- Federated Averaging (FedAvg) global weight update from Section 2.1, Eq. (1)
(`main.tex:121-123`): `w_{t+1} = ∑_{k=1}^K (n_k / n) * w_{t+1}^k`, where `n = ∑_k n_k`. -/
noncomputable def fedAvg {K d : ℕ} (weights : Fin K → Fin d → ℝ) (counts : Fin K → ℕ) :
    Fin d → ℝ :=
  fun j ↦ ∑ k : Fin K, ((counts k : ℝ) / (∑ i : Fin K, (counts i : ℝ))) * weights k j

/-- Deferred-division identity (`main.tex:282`, Algorithm 3 line 393): computing the weighted sum
`∑_k n_k w^k` on the server and dividing by `n = ∑_k n_k` on the client equals FedAvg Eq. (1). -/
theorem fedAvg_eq_div_sum {K d : ℕ} (weights : Fin K → Fin d → ℝ) (counts : Fin K → ℕ)
    (j : Fin d) :
    fedAvg weights counts j =
      (∑ k : Fin K, (counts k : ℝ) * weights k j) / (∑ i : Fin K, (counts i : ℝ)) := by
  unfold fedAvg
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Convex range preservation: if every participating client's coordinate lies in `[a, b]` and the
total sample count `∑_k n_k` is positive, then the FedAvg global coordinate lies in `[a, b]`. -/
theorem fedAvg_mem_Icc {K d : ℕ} {weights : Fin K → Fin d → ℝ} {counts : Fin K → ℕ}
    {a b : ℝ} {j : Fin d} (hn : 0 < ∑ i : Fin K, counts i)
    (hw : ∀ k : Fin K, weights k j ∈ Set.Icc a b) :
    fedAvg weights counts j ∈ Set.Icc a b := by
  rw [fedAvg_eq_div_sum]
  have hnpos : (0 : ℝ) < ∑ i : Fin K, (counts i : ℝ) := by
    exact_mod_cast hn
  constructor
  · rw [le_div_iff₀ hnpos, mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hw k).1 (Nat.cast_nonneg _)
  · rw [div_le_iff₀ hnpos, mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hw k).2 (Nat.cast_nonneg _)

/-- Perturbation stability of FedAvg: if every client's local coordinate is perturbed by at most
`ε`, then the FedAvg global coordinate changes by at most `ε` (weighted averaging does not amplify
per-client quantization error). -/
theorem abs_fedAvg_sub_le {K d : ℕ} {weights₁ weights₂ : Fin K → Fin d → ℝ}
    {counts : Fin K → ℕ} {ε : ℝ} {j : Fin d} (hn : 0 < ∑ i : Fin K, counts i)
    (herr : ∀ k : Fin K, |weights₁ k j - weights₂ k j| ≤ ε) :
    |fedAvg weights₁ counts j - fedAvg weights₂ counts j| ≤ ε := by
  rw [fedAvg_eq_div_sum, fedAvg_eq_div_sum, ← sub_div, ← Finset.sum_sub_distrib]
  have hnpos : (0 : ℝ) < ∑ i : Fin K, (counts i : ℝ) := by
    exact_mod_cast hn
  rw [abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
  calc
    |∑ k : Fin K, ((counts k : ℝ) * weights₁ k j - (counts k : ℝ) * weights₂ k j)|
      ≤ ∑ k : Fin K, |(counts k : ℝ) * weights₁ k j - (counts k : ℝ) * weights₂ k j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin K, (counts k : ℝ) * |weights₁ k j - weights₂ k j| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ k : Fin K, (counts k : ℝ) * ε :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (herr k) (Nat.cast_nonneg _)
    _ = ε * ∑ i : Fin K, (counts i : ℝ) := by
        rw [← Finset.sum_mul, mul_comm]

/-! ### Section 5 (Algorithms 2 & 3): Clipping, Scale Quantization, and Dequantization -/

/-- Symmetric clipping of a real weight `x` to `[-α, α]` (Algorithm 2, `main.tex:335`). -/
def clip (α x : ℝ) : ℝ :=
  max (-α) (min α x)

/-- Clipped values always lie in `[-α, α]` whenever `0 ≤ α`. -/
theorem clip_mem_Icc {α : ℝ} (hα : 0 ≤ α) (x : ℝ) : clip α x ∈ Set.Icc (-α) α := by
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Clipping acts as the identity on values already inside `[-α, α]`. -/
theorem clip_eq_self {α x : ℝ} (hx : x ∈ Set.Icc (-α) α) : clip α x = x := by
  unfold clip
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- Maximum signed integer magnitude `2^(b-1) - 1` for `b`-bit signed integers
(Algorithm 2 line 337 and Algorithm 3 line 396 take `b = 8`, giving `127`). -/
def intMax (b : ℕ) : ℕ :=
  2 ^ (b - 1) - 1

/-- For `b = 8` (`int8` precision), `intMax 8 = 127`. -/
@[simp] theorem intMax_eight : intMax 8 = 127 := by
  norm_num [intMax]

/-- Quantization scale factor `(2^(b-1) - 1) / α` from Algorithm 2 (`main.tex:337`) and
Algorithm 3 (`main.tex:396`). -/
noncomputable def scaleFactor (b : ℕ) (α : ℝ) : ℝ :=
  (intMax b : ℝ) / α

/-- For `b = 8`, the quantization scale factor is `127 / α`. -/
@[simp] theorem scaleFactor_eight (α : ℝ) : scaleFactor 8 α = 127 / α := by
  simp [scaleFactor]

/-- Positivity of `intMax b` for `b ≥ 2`. -/
theorem intMax_pos {b : ℕ} (hb : 2 ≤ b) : 0 < intMax b := by
  have h1 : 1 ≤ b - 1 := by omega
  have h2 : 2 ≤ 2 ^ (b - 1) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) h1
  unfold intMax
  omega

/-- Positivity of `scaleFactor b α` for `b ≥ 2` and `α > 0`. -/
theorem scaleFactor_pos {b : ℕ} {α : ℝ} (hb : 2 ≤ b) (hα : 0 < α) : 0 < scaleFactor b α := by
  unfold scaleFactor
  exact div_pos (Nat.cast_pos.mpr (intMax_pos hb)) hα

/-- Clip-and-scale quantization from Algorithm 2 (`main.tex:335-339`):
`round(clip(x, -α, α) * ((2^(b-1) - 1) / α))`. -/
noncomputable def quantize (b : ℕ) (α x : ℝ) : ℤ :=
  round (clip α x * scaleFactor b α)

/-- Dequantization from Algorithm 3 (`main.tex:396-399`): divides by `scaleFactor b α`. -/
noncomputable def dequantize (b : ℕ) (α z : ℝ) : ℝ :=
  z / scaleFactor b α

/-- Dequantization commutes with scalar division. -/
theorem dequantize_div (b : ℕ) (α x y : ℝ) :
    dequantize b α (x / y) = dequantize b α x / y := by
  unfold dequantize
  rw [div_right_comm]

/-- Dequantization commutes with left scalar multiplication. -/
theorem dequantize_mul_left (b : ℕ) (α c x : ℝ) :
    dequantize b α (c * x) = c * dequantize b α x := by
  unfold dequantize
  rw [mul_div_assoc]

/-- Dequantization distributes over finite sums. -/
theorem dequantize_sum {ι : Type*} (s : Finset ι) (b : ℕ) (α : ℝ) (f : ι → ℝ) :
    dequantize b α (∑ i ∈ s, f i) = ∑ i ∈ s, dequantize b α (f i) := by
  unfold dequantize
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv]

/-- Every quantized weight lies in `[-(2^(b-1) - 1), 2^(b-1) - 1]` whenever `0 < α`. -/
theorem quantize_mem_range {b : ℕ} {α : ℝ} (hα : 0 < α) (x : ℝ) :
    -(intMax b : ℤ) ≤ quantize b α x ∧ quantize b α x ≤ (intMax b : ℤ) := by
  have hclip := clip_mem_Icc hα.le x
  have hscale_nonneg : 0 ≤ scaleFactor b α := div_nonneg (Nat.cast_nonneg _) hα.le
  have hprod_lo : -((intMax b : ℝ)) ≤ clip α x * scaleFactor b α := by
    have h1 : (-α) * scaleFactor b α ≤ clip α x * scaleFactor b α :=
      mul_le_mul_of_nonneg_right hclip.1 hscale_nonneg
    have h2 : (-α) * scaleFactor b α = -((intMax b : ℝ)) := by
      unfold scaleFactor
      field_simp [hα.ne']
    linarith
  have hprod_hi : clip α x * scaleFactor b α ≤ (intMax b : ℝ) := by
    have h1 : clip α x * scaleFactor b α ≤ α * scaleFactor b α :=
      mul_le_mul_of_nonneg_right hclip.2 hscale_nonneg
    have h2 : α * scaleFactor b α = (intMax b : ℝ) := by
      unfold scaleFactor
      field_simp [hα.ne']
    linarith
  unfold quantize
  constructor
  · have hlt : -((intMax b : ℝ)) - 1 / 2 < (round (clip α x * scaleFactor b α) : ℝ) := by
      linarith [sub_half_lt_round (clip α x * scaleFactor b α)]
    have hcast : ((-(intMax b : ℤ) : ℤ) : ℝ) - 1 <
        (round (clip α x * scaleFactor b α) : ℝ) := by
      push_cast
      linarith
    have hint : -(intMax b : ℤ) - 1 < round (clip α x * scaleFactor b α) := by
      exact_mod_cast hcast
    omega
  · have hle : (round (clip α x * scaleFactor b α) : ℝ) ≤ (intMax b : ℝ) + 1 / 2 := by
      linarith [round_le_add_half (clip α x * scaleFactor b α)]
    have hcast : (round (clip α x * scaleFactor b α) : ℝ) <
        (((intMax b : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hint : round (clip α x * scaleFactor b α) < (intMax b : ℤ) + 1 := by
      exact_mod_cast hcast
    omega

/-- Absolute-value bound on `quantize b α x` for `0 < α`. -/
theorem abs_quantize_le {b : ℕ} {α : ℝ} (hα : 0 < α) (x : ℝ) :
    |quantize b α x| ≤ (intMax b : ℤ) := by
  exact abs_le.mpr (quantize_mem_range hα x)

/-- Algorithm 2 (`b = 8`, `0 < α`) always produces values in `[-127, 127]`, strictly inside the
signed `int8` range `[-128, 127]`. -/
theorem quantize_eight_mem_int8 {α : ℝ} (hα : 0 < α) (x : ℝ) :
    -127 ≤ quantize 8 α x ∧ quantize 8 α x ≤ 127 := by
  simpa using quantize_mem_range (b := 8) hα x

/-- Exact round-trip quantization/dequantization error bound for any `x ∈ [-α, α]` (`b ≥ 2`,
`α > 0`): `|dequantize b α (quantize b α x) - x| ≤ α / (2 * (2^(b-1) - 1))`. -/
theorem abs_dequantize_quantize_sub_le {b : ℕ} {α x : ℝ} (hb : 2 ≤ b) (hα : 0 < α)
    (hx : x ∈ Set.Icc (-α) α) :
    |dequantize b α (quantize b α x : ℝ) - x| ≤ α / (2 * (intMax b : ℝ)) := by
  have hs : 0 < scaleFactor b α := scaleFactor_pos hb hα
  have hclip : clip α x = x := clip_eq_self hx
  unfold dequantize quantize
  rw [hclip]
  have hrew : (round (x * scaleFactor b α) : ℝ) / scaleFactor b α - x =
      ((round (x * scaleFactor b α) : ℝ) - x * scaleFactor b α) / scaleFactor b α := by
    field_simp [hs.ne']
  rw [hrew, abs_div, abs_of_pos hs, abs_sub_comm]
  calc
    |x * scaleFactor b α - (round (x * scaleFactor b α) : ℝ)| / scaleFactor b α
      ≤ (1 / 2) / scaleFactor b α := by
        gcongr
        exact abs_sub_round _
    _ = α / (2 * (intMax b : ℝ)) := by
        unfold scaleFactor
        have hm : (intMax b : ℝ) ≠ 0 := by exact_mod_cast (intMax_pos hb).ne'
        field_simp [hα.ne', hm]

/-- At `int8` precision (`b = 8`), quantization followed by dequantization has worst-case error at
most `α / 254` on `[-α, α]`. -/
theorem abs_dequantize_quantize_eight_sub_le {α x : ℝ} (hα : 0 < α)
    (hx : x ∈ Set.Icc (-α) α) :
    |dequantize 8 α (quantize 8 α x : ℝ) - x| ≤ α / 254 := by
  have h := abs_dequantize_quantize_sub_le (b := 8) (by norm_num) hα hx
  simpa [intMax_eight, show (2 : ℝ) * 127 = 254 by norm_num] using h

/-- For Table 1's clipping bound `α = 5` (`main.tex:441`), every weight in `[-5, 5]` has
quantization error at most `5 / 254 < 0.02`. -/
theorem abs_dequantize_quantize_chosenConfig_le {x : ℝ} (hx : x ∈ Set.Icc (-5 : ℝ) 5) :
    |dequantize 8 5 (quantize 8 5 x : ℝ) - x| ≤ 5 / 254 :=
  abs_dequantize_quantize_eight_sub_le (by norm_num) hx

/-- Prose quantization formula displayed at `main.tex:316`: `round(clip(x, -α, α) * (2^(b-1) / α))`,
which differs from Algorithm 2 (`main.tex:337`) by omitting `- 1` in the numerator. -/
noncomputable def proseQuantize (b : ℕ) (α x : ℝ) : ℤ :=
  round (clip α x * ((2 ^ (b - 1) : ℕ) / α))

/-- Exact value of the prose formula (`main.tex:316`) at the upper clipping boundary `x = α`. -/
theorem proseQuantize_at_bound (b : ℕ) {α : ℝ} (hα : 0 < α) :
    proseQuantize b α α = (2 ^ (b - 1) : ℤ) := by
  unfold proseQuantize
  have hclip : clip α α = α := clip_eq_self ⟨by linarith, le_rfl⟩
  rw [hclip]
  have hmul : α * ((2 ^ (b - 1) : ℕ) / α) = ((2 ^ (b - 1) : ℤ) : ℝ) := by
    push_cast
    field_simp [hα.ne']
  rw [hmul, round_intCast]

/-- Source discrepancy witness (`main.tex:316` vs. `main.tex:311, 337, 396`): for every `b : ℕ`
and `α > 0`, evaluating the prose quantization formula `round(x * 2^(b-1) / α)` at `x = α` yields
`2^(b-1)`, which strictly exceeds the signed `b`-bit upper bound `2^(b-1) - 1` (`128 > 127` for
`b = 8`). Algorithm 2 (`main.tex:337`) repairs this by scaling by `(2^(8-1) - 1) / α = 127 / α`. -/
theorem proseQuantize_overflows_int8 (b : ℕ) {α : ℝ} (hα : 0 < α) :
    (intMax b : ℤ) < proseQuantize b α α := by
  rw [proseQuantize_at_bound b hα]
  have hpos : 1 ≤ 2 ^ (b - 1) := Nat.one_le_pow _ _ (by norm_num)
  unfold intMax
  rw [Nat.cast_sub hpos]
  push_cast
  omega

/-- Concrete `b = 8, α = 5` instance of `proseQuantize_overflows_int8`: `proseQuantize 8 5 5 = 128`,
which overflows signed `int8` `[-128, 127]`. -/
theorem proseQuantize_eight_five_eq_128 : proseQuantize 8 5 5 = 128 := by
  rw [proseQuantize_at_bound 8 (by norm_num)]
  norm_num

/-! ### Algorithm 3 (`main.tex:386-390`): Centered Modular Decoding in `ZMod q` -/

/-- Centered lift from `ZMod q` to `ℤ` matching Algorithm 3 (`main.tex:386-390`):
`if x > modulus // 2 then x - modulus else x`. -/
def centeredDecode (q : ℕ) (u : ZMod q) : ℤ :=
  if q / 2 < u.val then (u.val : ℤ) - (q : ℤ) else (u.val : ℤ)

/-- Exact round-trip recovery for centered modular decoding: any integer `z` in
`[-((q - 1) / 2), q / 2]` encoded modulo `q` (`q ≥ 2`) is recovered verbatim by
`centeredDecode q`. -/
theorem centeredDecode_intCast {q : ℕ} [NeZero q] (hq : 2 ≤ q) {z : ℤ}
    (hlo : -(((q - 1) / 2 : ℕ) : ℤ) ≤ z) (hhi : z ≤ ((q / 2 : ℕ) : ℤ)) :
    centeredDecode q (z : ZMod q) = z := by
  have hval : ((z : ZMod q).val : ℤ) = z % (q : ℤ) := ZMod.val_intCast z
  unfold centeredDecode
  by_cases hz : 0 ≤ z
  · have hmod : z % (q : ℤ) = z := Int.emod_eq_of_lt hz (by omega)
    have hlt : ¬ q / 2 < (z : ZMod q).val := by omega
    simp only [hlt, ↓reduceIte]
    omega
  · have hmod : z % (q : ℤ) = z + (q : ℤ) := by
      have h1 : 0 ≤ z + (q : ℤ) := by omega
      have h2 : z + (q : ℤ) < (q : ℤ) := by omega
      rw [← Int.add_emod_right z (q : ℤ), Int.emod_eq_of_lt h1 h2]
    have hgt : q / 2 < (z : ZMod q).val := by omega
    simp only [hgt, ↓reduceIte]
    omega

/-- Symmetric centered decoding theorem for odd moduli `q` (such as `q = 65537`): any integer `z`
with `|z| ≤ q / 2` is recovered verbatim by `centeredDecode q`. -/
theorem centeredDecode_odd_intCast {q : ℕ} [NeZero q] (hq : Odd q) {z : ℤ}
    (hz : |z| ≤ ((q / 2 : ℕ) : ℤ)) :
    centeredDecode q (z : ZMod q) = z := by
  rcases hq with ⟨m, rfl⟩
  have h2 : 2 ≤ 2 * m + 1 ∨ m = 0 := by omega
  rcases h2 with hge | rfl
  · have habs := abs_le.mp hz
    refine centeredDecode_intCast hge ?_ ?_
    · have : (2 * m + 1 - 1) / 2 = (2 * m + 1) / 2 := by omega
      rw [this]
      exact habs.1
    · exact habs.2
  · have hz0 : z = 0 := by
      have habs := abs_le.mp hz
      omega
    subst hz0
    simp [centeredDecode]

/-- Sharpness of centered decoding (positive overflow): for every odd `q ≥ 3`, encoding
`q / 2 + 1` wraps around to `-(q / 2)`. -/
theorem centeredDecode_overflow_pos {q : ℕ} [NeZero q] (hq : Odd q) (h3 : 3 ≤ q) :
    centeredDecode q ((((q / 2 : ℕ) : ℤ) + 1 : ℤ) : ZMod q) = -((q / 2 : ℕ) : ℤ) := by
  rcases hq with ⟨m, rfl⟩
  set z : ℤ := ((2 * m + 1) / 2 : ℕ) + 1
  have hz_eq : z = (m : ℤ) + 1 := by
    have : (2 * m + 1) / 2 = m := by omega
    simp only [z, this]
  have hval : ((z : ZMod (2 * m + 1)).val : ℤ) = (m : ℤ) + 1 := by
    rw [ZMod.val_intCast, hz_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  unfold centeredDecode
  have hgt : (2 * m + 1) / 2 < (z : ZMod (2 * m + 1)).val := by omega
  simp only [hgt, ↓reduceIte]
  omega

/-- Sharpness of centered decoding (negative underflow): for every odd `q ≥ 3`, encoding
`-(q / 2 + 1)` wraps around to `+(q / 2)`. -/
theorem centeredDecode_overflow_neg {q : ℕ} [NeZero q] (hq : Odd q) (h3 : 3 ≤ q) :
    centeredDecode q ((-(((q / 2 : ℕ) : ℤ) + 1) : ℤ) : ZMod q) = ((q / 2 : ℕ) : ℤ) := by
  rcases hq with ⟨m, rfl⟩
  set z : ℤ := -(((2 * m + 1) / 2 : ℕ) + 1)
  have hz_eq : z = -((m : ℤ) + 1) := by
    have : (2 * m + 1) / 2 = m := by omega
    simp only [z, this]
  have hval : ((z : ZMod (2 * m + 1)).val : ℤ) = (m : ℤ) := by
    rw [ZMod.val_intCast, hz_eq]
    have hadd : -((m : ℤ) + 1) + ((2 * m + 1 : ℕ) : ℤ) = (m : ℤ) := by
      push_cast
      ring
    rw [← Int.add_emod_right (-((m : ℤ) + 1)) ((2 * m + 1 : ℕ) : ℤ), hadd,
      Int.emod_eq_of_lt (by omega) (by omega)]
  unfold centeredDecode
  have hle : ¬ (2 * m + 1) / 2 < (z : ZMod (2 * m + 1)).val := by omega
  simp only [hle, ↓reduceIte]
  omega

/-! ### Section 6.2 (`main.tex:419-447`, Table 1): Plaintext Modulus and No-Overflow Bounds -/

/-- Plaintext modulus `q = 2^16 + 1 = 65537` used by PASTA and BFV (`main.tex:420, 443`). -/
def pastaModulus : ℕ :=
  2 ^ 16 + 1

/-- Explicit numerical value `pastaModulus = 65537`. -/
theorem pastaModulus_eq : pastaModulus = 65537 := by
  norm_num [pastaModulus]

/-- `pastaModulus` is nonzero. -/
instance instNeZeroPastaModulus : NeZero pastaModulus :=
  ⟨by norm_num [pastaModulus]⟩

/-- `pastaModulus` is odd. -/
theorem pastaModulus_odd : Odd pastaModulus :=
  ⟨32768, by norm_num [pastaModulus]⟩

/-- `pastaModulus = 65537` is prime (the fourth Fermat prime `F₄`). -/
theorem pastaModulus_prime : Nat.Prime pastaModulus := by
  rw [pastaModulus_eq]
  norm_num

/-- Because `pastaModulus = 65537` is prime, `gcd(q, φ(q)) = 1`, which enables exact Paillier
instantiation directly over `ZMod pastaModulus`. -/
theorem pastaModulus_coprime_totient : Nat.Coprime pastaModulus pastaModulus.totient := by
  rw [Nat.totient_prime pastaModulus_prime, pastaModulus_eq]
  change Nat.Coprime (65536 + 1) 65536
  exact (Nat.coprime_self_add_left (m := 1) (n := 65536)).mpr (Nat.coprime_one_left 65536)

/-- Triangle-inequality bound on an integer weighted sum of bounded client weights. -/
theorem abs_weightedSum_le {K : ℕ} (weights : Fin K → ℤ) (counts : Fin K → ℕ) {M : ℕ}
    (hbound : ∀ k : Fin K, |weights k| ≤ (M : ℤ)) :
    |∑ k : Fin K, (counts k : ℤ) * weights k| ≤
      (M : ℤ) * ((∑ k : Fin K, counts k : ℕ) : ℤ) := by
  calc
    |∑ k : Fin K, (counts k : ℤ) * weights k|
      ≤ ∑ k : Fin K, |(counts k : ℤ) * weights k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin K, (counts k : ℤ) * |weights k| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ k : Fin K, (counts k : ℤ) * (M : ℤ) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hbound k) (Nat.cast_nonneg _)
    _ = (M : ℤ) * ((∑ k : Fin K, counts k : ℕ) : ℤ) := by
        rw [← Finset.sum_mul, mul_comm, Nat.cast_sum]

/-- Exact no-overflow theorem for server-side homomorphic weighted aggregation in `ZMod q`:
whenever `q` is odd, every quantized weight satisfies `|w_k| ≤ M`, and `M * ∑_k n_k ≤ q / 2`,
centered decoding recovers the exact integer weighted sum `∑_k n_k w_k`. -/
theorem centeredDecode_weightedSum_eq {q K : ℕ} [NeZero q] (hq : Odd q)
    (weights : Fin K → ℤ) (counts : Fin K → ℕ) {M : ℕ}
    (hbound : ∀ k : Fin K, |weights k| ≤ (M : ℤ))
    (hcap : M * ∑ k : Fin K, counts k ≤ q / 2) :
    centeredDecode q (∑ k : Fin K, (counts k : ZMod q) * (weights k : ZMod q)) =
      ∑ k : Fin K, (counts k : ℤ) * weights k := by
  have hcast :
      (∑ k : Fin K, (counts k : ZMod q) * (weights k : ZMod q)) =
        ((∑ k : Fin K, (counts k : ℤ) * weights k : ℤ) : ZMod q) := by
    push_cast
    rfl
  rw [hcast]
  refine centeredDecode_odd_intCast hq ?_
  calc
    |∑ k : Fin K, (counts k : ℤ) * weights k|
      ≤ (M : ℤ) * ((∑ k : Fin K, counts k : ℕ) : ℤ) := abs_weightedSum_le weights counts hbound
    _ ≤ ((q / 2 : ℕ) : ℤ) := by exact_mod_cast hcap

/-- Signed `int8` no-overflow theorem at `q = 2^16 + 1 = 65537` (`main.tex:420-421`):
whenever all quantized weights lie in `[-128, 128]` (in particular Algorithm 2's `[-127, 127]`)
and the total client-batch weight satisfies `∑_k n_k ≤ 2^8 = 256`, the server-side modular sum
decodes with zero wrap-around. -/
theorem signed_int8_aggregation_no_overflow {K : ℕ} (weights : Fin K → ℤ) (counts : Fin K → ℕ)
    (hbound : ∀ k : Fin K, |weights k| ≤ 128) (hcap : ∑ k : Fin K, counts k ≤ 2 ^ 8) :
    centeredDecode pastaModulus
        (∑ k : Fin K, (counts k : ZMod pastaModulus) * (weights k : ZMod pastaModulus)) =
      ∑ k : Fin K, (counts k : ℤ) * weights k := by
  refine centeredDecode_weightedSum_eq pastaModulus_odd weights counts (M := 128) hbound ?_
  have hhalf : pastaModulus / 2 = 32768 := by norm_num [pastaModulus]
  rw [hhalf]
  omega

/-- Verification of the Table 1 chosen configuration (`main.tex:425-447`): with `K = 4` training
clients, `n_k = 63` training batches per client (`∑ n_k = 252`), and Algorithm 2 weights in
`[-127, 127]`, the worst-case sum magnitude is `252 * 127 = 32004 ≤ 32768`, guaranteeing exact
overflow-free aggregation modulo `65537`. -/
theorem chosenConfig_no_overflow (weights : Fin 4 → ℤ)
    (hbound : ∀ k : Fin 4, |weights k| ≤ 127) :
    centeredDecode pastaModulus
        (∑ k : Fin 4, ((63 : ℕ) : ZMod pastaModulus) * (weights k : ZMod pastaModulus)) =
      ∑ k : Fin 4, ((63 : ℕ) : ℤ) * weights k := by
  refine signed_int8_aggregation_no_overflow weights (fun _ ↦ 63) (fun k ↦ ?_) ?_
  · exact (hbound k).trans (by norm_num)
  · simp

/-- Source discrepancy witness (`main.tex:421`): taken literally with `x₁ = 63` (batches per client)
and `x₂ = 4` (training clients), `2^(x₁ + x₂) ≤ 2^8` fails (`2^67 > 2^8`). The constraint is
satisfied when `x₁, x₂` denote bit-widths so that `B * K ≤ 2^(x₁ + x₂) ≤ 2^8` (`63 * 4 = 252 ≤
256`). -/
theorem literal_exponent_constraint_fails_chosenConfig : ¬ (2 ^ (63 + 4) ≤ 2 ^ 8) := by
  norm_num

/-- Source discrepancy witness (`main.tex:420-421` vs. Algorithm 3 `main.tex:387-388`): although
`256 * 255 = 65280 < 65537 = q`, Algorithm 3's centered lift wraps any value above `q / 2 = 32768`
to a negative integer (`65280` decodes to `-257`). Thus centered decoding requires the signed
half-modulus bound `|∑ n_k w_k| ≤ 2^15 = 32768`, which holds for signed `int8` (`2^7 * 2^8 = 2^15`)
rather than unsigned magnitude `2^8`. -/
theorem unsigned_max_wraps_centeredDecode :
    centeredDecode pastaModulus (((256 * 255 : ℕ) : ℤ) : ZMod pastaModulus) = -257 := by
  have hval : ((((256 * 255 : ℕ) : ℤ) : ZMod pastaModulus)).val = 65280 := by
    have h := ZMod.val_intCast (n := pastaModulus) ((256 * 255 : ℕ) : ℤ)
    rw [pastaModulus_eq] at h ⊢
    omega
  unfold centeredDecode
  rw [hval, pastaModulus_eq]
  norm_num

/-! ### Algorithms 1–3 & Section 6.3 (`main.tex:473, 545-546`): Chunking and Scaling -/

/-- Split a flattened parameter list into consecutive slices `xs[i : i + chunkSize]` matching
Algorithm 2 (`main.tex:344-348`). When `chunkSize = 0`, returns `[]` on empty input and `[xs]` on
nonempty input. -/
def splitChunks {α : Type*} (chunkSize : ℕ) (xs : List α) : List (List α) :=
  match chunkSize, xs with
  | _, [] => []
  | 0, x :: xs => [x :: xs]
  | c + 1, x :: xs =>
      ((x :: xs).take (c + 1)) :: splitChunks (c + 1) ((x :: xs).drop (c + 1))
termination_by xs.length
decreasing_by
  simp [List.length_drop]

/-- Empty input produces zero chunks. -/
@[simp] theorem splitChunks_nil {α : Type*} (c : ℕ) : splitChunks c ([] : List α) = [] := by
  cases c <;> simp [splitChunks]

/-- Reassembling all chunks via concatenation recovers the original flattened vector
(Algorithm 3, `main.tex:380`). -/
theorem flatten_splitChunks {α : Type*} (c : ℕ) (xs : List α) :
    (splitChunks c xs).flatten = xs := by
  cases c with
  | zero =>
    cases xs <;> simp [splitChunks]
  | succ c =>
    induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
    | ind n ih =>
      subst hlen
      cases xs with
      | nil => simp
      | cons x rest =>
        rw [splitChunks]
        simp only [List.flatten_cons]
        have hdrop : ((x :: rest).drop (c + 1)).length < (x :: rest).length := by
          simp only [List.length_drop, List.length_cons]
          omega
        rw [ih _ hdrop _ rfl, List.take_append_drop]

/-- Exact chunk count `N_chunks = ⌈len / c⌉ = (len + c - 1) / c` for `0 < c`. -/
theorem length_splitChunks {α : Type*} {c : ℕ} (hc : 0 < c) (xs : List α) :
    (splitChunks c xs).length = (xs.length + c - 1) / c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    subst hlen
    cases xs with
    | nil =>
      simp only [splitChunks_nil, List.length_nil, Nat.zero_add]
      exact (Nat.div_eq_of_lt (by omega)).symm
    | cons x rest =>
      rw [splitChunks, List.length_cons]
      have hdrop : ((x :: rest).drop (k + 1)).length < (x :: rest).length := by
        simp only [List.length_drop, List.length_cons]
        omega
      rw [ih _ hdrop _ rfl]
      simp only [List.length_drop, List.length_cons]
      by_cases hle : rest.length + 1 ≤ k + 1
      · have hzero : rest.length + 1 - (k + 1) = 0 := by omega
        rw [hzero]
        have h1 : (0 + (k + 1) - 1) / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
        have h2 : (rest.length + 1 + (k + 1) - 1) / (k + 1) = 1 := by
          have : rest.length + 1 + (k + 1) - 1 = (k + 1) + rest.length := by omega
          rw [this, Nat.add_div_left _ (Nat.succ_pos k), Nat.div_eq_of_lt (by omega)]
        change (0 + (k + 1) - 1) / (k + 1) + 1 = (rest.length + 1 + (k + 1) - 1) / (k + 1)
        rw [h1, h2]
      · have heq : rest.length + 1 + (k + 1) - 1 =
            (rest.length + 1 - (k + 1) + (k + 1) - 1) + (k + 1) := by omega
        change (rest.length + 1 - (k + 1) + (k + 1) - 1) / (k + 1) + 1 =
          (rest.length + 1 + (k + 1) - 1) / (k + 1)
        rw [heq, Nat.add_div_right _ (Nat.succ_pos k)]

/-- Every chunk produced by `splitChunks c xs` for `0 < c` is nonempty and has length at most `c`.
-/
theorem length_mem_splitChunks_le {α : Type*} {c : ℕ} (hc : 0 < c) {xs ch : List α}
    (hch : ch ∈ splitChunks c xs) : 0 < ch.length ∧ ch.length ≤ c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | ind n ih =>
    subst hlen
    cases xs with
    | nil => simp at hch
    | cons x rest =>
      rw [splitChunks, List.mem_cons] at hch
      rcases hch with rfl | hmem
      · simp only [List.length_take, List.length_cons]
        omega
      · have hdrop : ((x :: rest).drop (k + 1)).length < (x :: rest).length := by
          simp only [List.length_drop, List.length_cons]
          omega
        exact ih _ hdrop hmem rfl

/-- Mapping a coordinatewise function commutes with chunk splitting. -/
theorem map_splitChunks {α β : Type*} (c : ℕ) (f : α → β) (xs : List α) :
    (splitChunks c xs).map (List.map f) = splitChunks c (xs.map f) := by
  cases c with
  | zero =>
    cases xs <;> simp [splitChunks]
  | succ k =>
    induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
    | ind n ih =>
      subst hlen
      cases xs with
      | nil => simp
      | cons x rest =>
        rw [List.map_cons, splitChunks, splitChunks, List.map_cons]
        have hdrop : ((x :: rest).drop (k + 1)).length < (x :: rest).length := by
          simp only [List.length_drop, List.length_cons]
          omega
        congr 1
        · rw [List.map_take, List.map_cons]
        · rw [ih _ hdrop _ rfl, List.map_drop, List.map_cons]

/-- Equal-length vectors produce chunks with identical length profiles. -/
theorem map_length_splitChunks_eq {α β : Type*} (c : ℕ) {xs : List α} {ys : List β}
    (hxy : xs.length = ys.length) :
    (splitChunks c xs).map List.length = (splitChunks c ys).map List.length := by
  cases c with
  | zero =>
    cases xs <;> cases ys <;> simp_all [splitChunks]
  | succ k =>
    induction hlen : xs.length using Nat.strong_induction_on generalizing xs ys with
    | ind n ih =>
      subst hlen
      cases xs with
      | nil =>
        cases ys with
        | nil => simp
        | cons _ _ => simp at hxy
      | cons x rest =>
        cases ys with
        | nil => simp at hxy
        | cons y rest' =>
          rw [splitChunks, splitChunks, List.map_cons, List.map_cons]
          have hdrop : ((x :: rest).drop (k + 1)).length < (x :: rest).length := by
            simp only [List.length_drop, List.length_cons]
            omega
          have hdropeq :
              ((x :: rest).drop (k + 1)).length = ((y :: rest').drop (k + 1)).length := by
            simp only [List.length_drop, hxy]
          congr 1
          · simp only [List.length_take, hxy]
          · exact ih _ hdrop hdropeq rfl

/-- Chunkwise `zipWith` commutes with `splitChunks` on equal-length vectors. -/
theorem zipWith_splitChunks {α β γ : Type*} (c : ℕ) (f : α → β → γ) {xs : List α} {ys : List β}
    (hxy : xs.length = ys.length) :
    List.zipWith (List.zipWith f) (splitChunks c xs) (splitChunks c ys) =
      splitChunks c (List.zipWith f xs ys) := by
  cases c with
  | zero =>
    cases xs <;> cases ys <;> simp_all [splitChunks]
  | succ k =>
    induction hlen : xs.length using Nat.strong_induction_on generalizing xs ys with
    | ind n ih =>
      subst hlen
      cases xs with
      | nil =>
        cases ys with
        | nil => simp
        | cons _ _ => simp at hxy
      | cons x rest =>
        cases ys with
        | nil => simp at hxy
        | cons y rest' =>
          have hdrop : ((x :: rest).drop (k + 1)).length < (x :: rest).length := by
            simp only [List.length_drop, List.length_cons]
            omega
          have hdropeq :
              ((x :: rest).drop (k + 1)).length = ((y :: rest').drop (k + 1)).length := by
            simp only [List.length_drop, hxy]
          conv_lhs => rw [splitChunks, splitChunks, List.zipWith_cons_cons]
          conv_rhs => rw [List.zipWith_cons_cons, splitChunks]
          congr 1
          · rw [← List.zipWith_cons_cons, List.take_zipWith]
          · rw [ih _ hdrop hdropeq rfl, ← List.zipWith_cons_cons, List.drop_zipWith]

/-- Total HESD runtime formula from Section 6.3 (`main.tex:545-546`):
`T_HESD = T_chunk * N_chunks`, where `N_chunks = (dim + chunkSize - 1) / chunkSize`. -/
def hesdTotalTime (tChunk : ℝ) (chunkSize dim : ℕ) : ℝ :=
  tChunk * (((dim + chunkSize - 1) / chunkSize : ℕ) : ℝ)

/-- Summing a constant per-chunk HESD cost `tChunk` over the chunks of a `dim`-element vector
equals `hesdTotalTime tChunk chunkSize dim` (`main.tex:546`). -/
theorem sum_chunk_hesdTime {α : Type*} (tChunk : ℝ) {chunkSize : ℕ} (hc : 0 < chunkSize)
    (xs : List α) :
    ((splitChunks chunkSize xs).map (fun _ ↦ tChunk)).sum =
      hesdTotalTime tChunk chunkSize xs.length := by
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, length_splitChunks hc xs,
    mul_comm, hesdTotalTime]

/-- Linear growth upper bound for chunk-based HESD runtime (`main.tex:545`): for `0 < chunkSize`
and `0 ≤ tChunk`, `T_HESD ≤ tChunk * (dim / chunkSize + 1)`. -/
theorem hesdTotalTime_le_linear {tChunk : ℝ} (ht : 0 ≤ tChunk) {chunkSize : ℕ}
    (hc : 0 < chunkSize) (dim : ℕ) :
    hesdTotalTime tChunk chunkSize dim ≤ tChunk * ((dim / chunkSize + 1 : ℕ) : ℝ) := by
  unfold hesdTotalTime
  refine mul_le_mul_of_nonneg_left ?_ ht
  exact_mod_cast (show (dim + chunkSize - 1) / chunkSize ≤ dim / chunkSize + 1 by
    have h1 : dim + chunkSize - 1 ≤ dim + chunkSize := Nat.sub_le _ _
    calc
      (dim + chunkSize - 1) / chunkSize ≤ (dim + chunkSize) / chunkSize :=
        Nat.div_le_div_right h1
      _ = dim / chunkSize + 1 := Nat.add_div_right dim hc)

/-- Client-to-server upload volume in HHE (`main.tex:473`): one homomorphically encrypted
symmetric key (`keySize`) plus `nChunks` symmetric ciphertext chunks of size `sSym`. -/
def hheUploadVolume (nChunks keySize sSym : ℕ) : ℕ :=
  keySize + nChunks * sSym

/-- Client-to-server (and server-to-client) volume in pure FHE (`main.tex:473`): `nChunks`
homomorphic ciphertext chunks of size `sFHE`. -/
def fheUploadVolume (nChunks sFHE : ℕ) : ℕ :=
  nChunks * sFHE

/-- Client upload bandwidth reduction (`main.tex:473`): when symmetric chunk size `sSym` is
strictly smaller than homomorphic chunk size `sFHE`, HHE upload volume is strictly smaller than
pure FHE upload volume whenever `keySize < nChunks * (sFHE - sSym)`. -/
theorem hhe_upload_lt_fhe_upload {nChunks keySize sSym sFHE : ℕ}
    (hchunk : sSym < sFHE) (hkey : keySize < nChunks * (sFHE - sSym)) :
    hheUploadVolume nChunks keySize sSym < fheUploadVolume nChunks sFHE := by
  unfold hheUploadVolume fheUploadVolume
  have hmul : nChunks * (sFHE - sSym) + nChunks * sSym = nChunks * sFHE := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hchunk.le]
  omega

/-- Total round-trip communication lower bound (`main.tex:473`): because server-to-client download
remains BFV (`fheUploadVolume nChunks sFHE`) in both HHE and pure FHE, HHE round-trip volume
strictly exceeds half of pure FHE's round-trip volume `2 * fheUploadVolume nChunks sFHE` whenever
`0 < hheUploadVolume nChunks keySize sSym` (showing the asymptotic `2×` total-communication
reduction ceiling observed in Section 6.3). -/
theorem hhe_total_comm_gt_half_fhe {nChunks keySize sSym sFHE : ℕ}
    (hpos : 0 < hheUploadVolume nChunks keySize sSym) :
    fheUploadVolume nChunks sFHE <
      hheUploadVolume nChunks keySize sSym + fheUploadVolume nChunks sFHE := by
  omega

end Papers.arxiv_2509_03427
