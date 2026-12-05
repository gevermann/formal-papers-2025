module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Hai Le, Thanh Phong Pham, Tuan Thanh
   Nguyen, Kui Cai, Kees A. Schouhamer Immink, "From One-Dimensional Codes to Two-Dimensional
   Codes: A Universal Framework for the Bounded-Weight Constraint", arXiv:2509.01240 (v1),
   https://arxiv.org/abs/2509.01240. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01240.RedundancySerialization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.InformationTheory.Hamming

/-!
# Universal 2D Bounded-Weight Encoder and Main Capacity Theorem

This module formalizes the interleaved redundancy array $C$, full 2D encoder and decoder
`encode2D` / `decode2D`, and **Theorem 1** (`\label{main-theorem}`) from Section 3.3 of
Viet Hai Le, Thanh Phong Pham, Tuan Thanh Nguyen, Kui Cai, and Kees A. Schouhamer Immink,
"From One-Dimensional Codes to Two-Dimensional Codes: A Universal Framework for the
Bounded-Weight Constraint" (`arXiv:2509.01240v1`).

## Main declarations

* `slotBlockHeight`, `slotPeriod`, `slotCapacity`, `dcRedundancyBits_le_slotCapacity`: slot-count
  verification $|{\rm Re}(n)| \le L \cdot s \cdot \lfloor n / s \rfloor$ for all $c < n$,
  $0 < f(n) \le n$.
* `encodeRedundancyArray`, `decodeRedundancyArray`, `decodeRedundancyArray_encodeRedundancyArray`,
  `encodeRedundancyArray_row_weight_le`, `encodeRedundancyArray_col_weight_le`: interleaved
  redundancy placement with row weight $\le \lfloor n / s \rfloor \le f(n)$ and column weight
  $\le L \le \lfloor c f(n) / n \rfloor$.
* `joinRows`, `topRows`, `botRows`, `encode2D`, `decode2D`, `isBoundedWeightEncoder2D_encode2D`:
  full 2D $f$-bounded encoder and left-inverse decoder.
* `capacity2D_eq_capacity1D_and_capacityApproaching`: **Theorem 1** (`\label{main-theorem}`):
  for every $f = \omega(\log_2 n)$ admitting capacity-approaching 1D encoders, `encode2D` yields
  capacity-approaching 2D codes and $\mathbf{cap}_f = \mathbf{c}_f$.

## Source correspondence

* `3.tex` (`\label{mainresult}`):
  * Lines 6–58 & Section 3.3 (lines 191–209): `encodeRedundancyArray`, `decodeRedundancyArray`,
    `joinRows`, `encode2D`, `decode2D`, `isBoundedWeightEncoder2D_encode2D`.
  * Theorem 1 (`\label{main-theorem}`, lines 215–229):
    `capacity2D_eq_capacity1D_and_capacityApproaching`.
  * See `README.md#formalization-notes` for the row-weight indexing note on `3.tex`
    lines 191–202 (attested in `Papers/arxiv-2509.01240/ExamplesAndErrata.lean`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2509_01240

section SlotCapacity

/-- Exact integer block height $L(n) = \lceil \log_2 n + 6 \rceil$ used in `redundancyRows`. -/
noncomputable def slotBlockHeight (n : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (n : ℝ) + 6)

/-- Unfolding lemma for `slotBlockHeight`. -/
theorem slotBlockHeight_def (n : ℕ) :
    slotBlockHeight n = Nat.ceil (Real.logb 2 (n : ℝ) + 6) := by
  unfold slotBlockHeight
  rfl

/-- Exact integer column spacing $s(n, f) = \lceil n / f(n) \rceil$ used in `redundancyRows`. -/
noncomputable def slotPeriod (n : ℕ) (f : ℕ → ℝ) : ℕ :=
  Nat.ceil ((n : ℝ) / f n)

/-- Unfolding lemma for `slotPeriod`. -/
theorem slotPeriod_def (n : ℕ) (f : ℕ → ℝ) :
    slotPeriod n f = Nat.ceil ((n : ℝ) / f n) := by
  unfold slotPeriod
  rfl

/-- `redundancyRows n f` factors as `slotPeriod n f * slotBlockHeight n`. -/
theorem redundancyRows_eq_period_mul_height (n : ℕ) (f : ℕ → ℝ) :
    redundancyRows n f = slotPeriod n f * slotBlockHeight n := by
  rw [redundancyRows_def, slotPeriod_def, slotBlockHeight_def]

/-- Total available interleaved redundancy bit slots $L \cdot s \cdot \lfloor n / s \rfloor$. -/
noncomputable def slotCapacity (n : ℕ) (f : ℕ → ℝ) : ℕ :=
  slotBlockHeight n * slotPeriod n f * (n / slotPeriod n f)

/-- Unfolding lemma for `slotCapacity`. -/
theorem slotCapacity_def (n : ℕ) (f : ℕ → ℝ) :
    slotCapacity n f = slotBlockHeight n * slotPeriod n f * (n / slotPeriod n f) := by
  unfold slotCapacity
  rfl

private theorem slotBlockHeight_ge_six {n : ℕ} (hn : 1 ≤ n) :
    6 ≤ slotBlockHeight n := by
  rw [slotBlockHeight_def]
  have hlog : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h6 : (5 : ℝ) < Real.logb 2 (n : ℝ) + 6 := by linarith
  have hlt : 5 < Nat.ceil (Real.logb 2 (n : ℝ) + 6) :=
    Nat.lt_ceil.mpr (by exact_mod_cast h6)
  omega

private theorem slotBlockHeight_ge_real {n : ℕ} :
    Real.logb 2 (n : ℝ) + 6 ≤ (slotBlockHeight n : ℝ) := by
  rw [slotBlockHeight_def]
  exact Nat.le_ceil _

private theorem slotPeriod_pos {n : ℕ} {f : ℕ → ℝ} (hn : 1 ≤ n) (hf : 0 < f n) :
    1 ≤ slotPeriod n f := by
  rw [slotPeriod_def]
  have hpos : (0 : ℝ) < (n : ℝ) / f n := div_pos (Nat.cast_pos.mpr hn) hf
  exact Nat.ceil_pos.mpr hpos

private theorem redundancyRows_ge_sixteen_of_period_ge_two {n : ℕ} {f : ℕ → ℝ}
    (hn : 1 ≤ n) (hs : 2 ≤ slotPeriod n f) (hc : redundancyRows n f < n) :
    16 ≤ n := by
  have hL : 6 ≤ slotBlockHeight n := slotBlockHeight_ge_six hn
  have hc_ge : 2 * 6 ≤ slotPeriod n f * slotBlockHeight n := Nat.mul_le_mul hs hL
  rw [← redundancyRows_eq_period_mul_height] at hc_ge
  have hn13 : 13 ≤ n := by omega
  have hlog_ge : 3 < Real.logb 2 (n : ℝ) := by
    have hlt : (2 : ℝ) ^ (3 : ℝ) < (n : ℝ) := by
      have : (8 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 8 < n)
      norm_num at this ⊢
      exact this
    exact (Real.lt_logb_iff_rpow_lt (by norm_num) (Nat.cast_pos.mpr hn)).mpr hlt
  have hL10 : 10 ≤ slotBlockHeight n := by
    rw [slotBlockHeight_def]
    have hlt : (9 : ℝ) < Real.logb 2 (n : ℝ) + 6 := by linarith
    have hceil : 9 < Nat.ceil (Real.logb 2 (n : ℝ) + 6) :=
      Nat.lt_ceil.mpr (by exact_mod_cast hlt)
    omega
  have hc20 : 2 * 10 ≤ redundancyRows n f := by
    rw [redundancyRows_eq_period_mul_height]
    exact Nat.mul_le_mul hs hL10
  omega

/-- Slot capacity always dominates `dcRedundancyBits (payloadRows n f) n` whenever
$0 < f(n) \le n$ and $c = \mathrm{redundancyRows}\, n\, f < n$. -/
theorem dcRedundancyBits_le_slotCapacity {n : ℕ} {f : ℕ → ℝ}
    (hf_pos : 0 < f n) (hc : redundancyRows n f < n) :
    dcRedundancyBits (payloadRows n f) n ≤ slotCapacity n f := by
  have hn : 1 ≤ n := by omega
  have hm : 1 ≤ payloadRows n f := by
    rw [payloadRows_def]
    omega
  have hs_pos : 1 ≤ slotPeriod n f := slotPeriod_pos hn hf_pos
  have hL_real : Real.logb 2 (n : ℝ) + 6 ≤ (slotBlockHeight n : ℝ) := slotBlockHeight_ge_real
  have hm_lt : payloadRows n f < n := by
    rw [payloadRows_def]
    have hc_pos : 1 ≤ redundancyRows n f := by
      rw [redundancyRows_eq_period_mul_height]
      exact Nat.mul_pos hs_pos (by have := slotBlockHeight_ge_six hn; omega)
    omega
  have hm_le : (payloadRows n f : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt hm_lt)
  have hlog_mn : Real.logb 2 (payloadRows n f : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hm) hm_le
  by_cases hs1 : slotPeriod n f = 1
  · have hcap : slotCapacity n f = slotBlockHeight n * n := by
      rw [slotCapacity_def, hs1, mul_one, Nat.div_one]
    have hdc := dcRedundancyBits_le hm hn
    have hcapR : (n : ℝ) * (6 + Real.logb 2 (payloadRows n f : ℝ)) ≤
        ((slotBlockHeight n * n : ℕ) : ℝ) := by
      have h1 : 6 + Real.logb 2 (payloadRows n f : ℝ) ≤ (slotBlockHeight n : ℝ) := by linarith
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h2 := mul_le_mul_of_nonneg_left h1 hn_nn
      push_cast
      linarith
    exact Nat.cast_le (α := ℝ).mp (by rw [hcap]; exact le_trans hdc hcapR)
  · have hs2 : 2 ≤ slotPeriod n f := by omega
    have hn16 : 16 ≤ n := redundancyRows_ge_sixteen_of_period_ge_two hn hs2 hc
    have hdiv_bound : n ≤ slotPeriod n f * (n / slotPeriod n f) + (slotPeriod n f - 1) := by
      have := Nat.div_add_mod n (slotPeriod n f)
      have hmod := Nat.mod_lt n hs_pos
      omega
    have hslot_lb : (slotBlockHeight n : ℝ) * (n : ℝ) - (redundancyRows n f : ℝ) ≤
        (slotCapacity n f : ℝ) := by
      have h1 : slotBlockHeight n * n ≤ slotCapacity n f + redundancyRows n f := by
        have hmul : slotBlockHeight n * n ≤
            slotBlockHeight n * (slotPeriod n f * (n / slotPeriod n f) + slotPeriod n f) := by
          exact Nat.mul_le_mul_left _ (by omega)
        have hred : slotBlockHeight n * slotPeriod n f = redundancyRows n f := by
          rw [redundancyRows_eq_period_mul_height, Nat.mul_comm]
        rw [slotCapacity_def]
        linarith [Nat.mul_add (slotBlockHeight n) (slotPeriod n f * (n / slotPeriod n f))
          (slotPeriod n f)]
      have h1R : ((slotBlockHeight n * n : ℕ) : ℝ) ≤
          ((slotCapacity n f + redundancyRows n f : ℕ) : ℝ) := Nat.cast_le.mpr h1
      push_cast at h1R
      linarith
    have hmul_n : (n : ℝ) * (Real.logb 2 (n : ℝ) + 6) ≤ (slotBlockHeight n : ℝ) * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hL_real (Nat.cast_nonneg n)
      linarith
    by_cases hc_half : 2 * redundancyRows n f ≤ n
    · have hdc := dcRedundancyBits_le_tight hm hn16
      have hlog_nn : 0 ≤ Real.logb 2 (payloadRows n f : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
      have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      have hred_le : (redundancyRows n f : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
        have h1 : ((2 * redundancyRows n f : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hc_half
        push_cast at h1
        linarith
      have hdc_le_slot : (dcRedundancyBits (payloadRows n f) n : ℝ) ≤ (slotCapacity n f : ℝ) := by
        have h1 : ((n : ℝ) - 1) * Real.logb 2 (payloadRows n f : ℝ) ≤
            (n : ℝ) * Real.logb 2 (n : ℝ) := by
          have hn1_pos : (0 : ℝ) ≤ (n : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have ha := mul_le_mul_of_nonneg_left hlog_mn hn1_pos
          nlinarith
        linarith
      exact Nat.cast_le (α := ℝ).mp hdc_le_slot
    · have hc_gt : n < 2 * redundancyRows n f := by omega
      have hm_lt_half : 2 * payloadRows n f < n := by
        rw [payloadRows_def]
        omega
      have hm_lt_real : (2 : ℝ) * (payloadRows n f : ℝ) ≤ (n : ℝ) := by
        have : 2 * payloadRows n f ≤ n := by omega
        exact_mod_cast this
      have hlog_half : Real.logb 2 (payloadRows n f : ℝ) ≤ Real.logb 2 (n : ℝ) - 1 := by
        have hpos2m : (0 : ℝ) < 2 * (payloadRows n f : ℝ) :=
          mul_pos (by norm_num) (Nat.cast_pos.mpr hm)
        have hlog1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos2m hm_lt_real
        have hmul : Real.logb 2 (2 * (payloadRows n f : ℝ)) =
            1 + Real.logb 2 (payloadRows n f : ℝ) := by
          rw [Real.logb_mul (by norm_num) (Nat.cast_pos.mpr hm).ne',
            Real.logb_self_eq_one (by norm_num)]
        linarith
      have hdc := dcRedundancyBits_le hm hn
      have hred_lt : (redundancyRows n f : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_of_lt hc)
      have hdc_le_slot : (dcRedundancyBits (payloadRows n f) n : ℝ) ≤ (slotCapacity n f : ℝ) := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h1 : (n : ℝ) * (6 + Real.logb 2 (payloadRows n f : ℝ)) ≤
            (n : ℝ) * (5 + Real.logb 2 (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hn_nn
        linarith
      exact Nat.cast_le (α := ℝ).mp hdc_le_slot

end SlotCapacity

section ArrayAssembly

/-- Row-wise coordinate of redundancy slot `idx < slotCapacity n f`:
`row(idx) = q * L + b`, where `b = idx % L` and `q = (idx / L) % s`. -/
private def slotRow (L s idx : ℕ) : ℕ :=
  ((idx / L) % s) * L + idx % L

/-- Column-wise coordinate of redundancy slot `idx < slotCapacity n f`:
`col(idx) = t * s + q`, where `t = idx / (L * s)` and `q = (idx / L) % s`. -/
private def slotCol (L s idx : ℕ) : ℕ :=
  (idx / (L * s)) * s + (idx / L) % s

private theorem slotRow_lt {L s idx : ℕ} (hL : 0 < L) (hs : 0 < s) :
    slotRow L s idx < s * L := by
  have hq : (idx / L) % s < s := Nat.mod_lt _ hs
  have hb : idx % L < L := Nat.mod_lt _ hL
  have h1 : ((idx / L) % s) * L + idx % L < ((idx / L) % s + 1) * L := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left hb _
  have h2 : ((idx / L) % s + 1) * L ≤ s * L := Nat.mul_le_mul_right L (by omega)
  exact lt_of_lt_of_le h1 h2

private theorem slotCol_lt {n L s idx : ℕ} (hidx : idx < L * s * (n / s)) :
    slotCol L s idx < n := by
  have hdiv : idx / (L * s) < n / s := by
    rw [Nat.div_lt_iff_lt_mul (by
      by_contra h0
      have hLs0 : L * s = 0 := by omega
      simp [hLs0] at hidx)]
    simpa [Nat.mul_comm, Nat.mul_assoc] using hidx
  have hs_pos : 0 < s := by
    by_contra hs0
    have : s = 0 := by omega
    subst this
    simp at hidx
  have hq : (idx / L) % s < s := Nat.mod_lt _ hs_pos
  have h1 : (idx / (L * s)) * s + (idx / L) % s < (idx / (L * s) + 1) * s := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left hq _
  have h2 : (idx / (L * s) + 1) * s ≤ (n / s) * s := Nat.mul_le_mul_right s (by omega)
  have h3 : (n / s) * s ≤ n := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le n s
  exact lt_of_lt_of_le h1 (le_trans h2 h3)

/-- Given matrix coordinates `(i, j)` in the $c \times n$ redundancy array ($c = s L$), determine
whether `(i, j)` belongs to a redundancy slot `idx < slotCapacity n f`, and if so return `some idx`.
Specifically, a cell `(i, j)` is a slot iff `i / L = j % s` and `j / s < n / s`. -/
private def slotIndexOf (L s n i j : ℕ) : Option ℕ :=
  if _hcond : i / L = j % s ∧ j / s < n / s then
    let b := i % L
    let q := i / L
    let t := j / s
    some ((t * s + q) * L + b)
  else
    none

private theorem slotIndexOf_slotRow_slotCol {n L s idx : ℕ}
    (hL : 0 < L) (hs : 0 < s) (hidx : idx < L * s * (n / s)) :
    slotIndexOf L s n (slotRow L s idx) (slotCol L s idx) = some idx := by
  have hb_lt : idx % L < L := Nat.mod_lt _ hL
  have hq_lt : (idx / L) % s < s := Nat.mod_lt _ hs
  have ht_lt : idx / (L * s) < n / s := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hL hs)]
    simpa [Nat.mul_comm, Nat.mul_assoc] using hidx
  have hrow_div : slotRow L s idx / L = (idx / L) % s := by
    rw [slotRow, Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hb_lt, Nat.zero_add]
  have hrow_mod : slotRow L s idx % L = idx % L := by
    rw [slotRow, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb_lt]
  have hcol_div : slotCol L s idx / s = idx / (L * s) := by
    rw [slotCol, Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hq_lt, Nat.zero_add]
  have hcol_mod : slotCol L s idx % s = (idx / L) % s := by
    rw [slotCol, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq_lt]
  rw [slotIndexOf, dite_eq_left_of_eq_true (eq_true ⟨by rw [hrow_div, hcol_mod],
    by rw [hcol_div]; exact ht_lt⟩)]
  dsimp only
  rw [hrow_mod, hrow_div, hcol_div]
  have hq_eq : (idx / L) / s * s + (idx / L) % s = idx / L := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hdiv_eq : idx / (L * s) = (idx / L) / s := by rw [Nat.div_div_eq_div_mul]
  have hid : ((idx / L) / s * s + (idx / L) % s) * L + idx % L = idx := by
    rw [hq_eq, Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [hdiv_eq, hid]

/-- Interleaved placement of `len` bits (`bits : Fin len → ZMod 2`) into a $c \times n$ array $C$
($c = \mathrm{redundancyRows}\, n\, f = s \cdot L$). Every row of $C$ has nonzero entries only at
columns $j$ with $j \bmod s = i / L$ and $j / s < \lfloor n / s \rfloor$, giving row weight at most
$\lfloor n / s \rfloor \le f(n)$. Every column $j$ has nonzero entries only in rows
$i \in [(j \bmod s) L, (j \bmod s + 1) L)$, giving column weight at most
$L \le \lfloor c f(n) / n \rfloor$. -/
noncomputable def encodeRedundancyArray (n : ℕ) (f : ℕ → ℝ) (len : ℕ)
    (_hlen : len ≤ slotCapacity n f) (bits : Fin len → ZMod 2) :
    Matrix (Fin (redundancyRows n f)) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦
    match slotIndexOf (slotBlockHeight n) (slotPeriod n f) n i.val j.val with
    | some idx => if h : idx < len then bits ⟨idx, h⟩ else 0
    | none => 0

/-- Extract the length-`len` redundancy bit vector back from an interleaved $c \times n$
redundancy array $C$. -/
noncomputable def decodeRedundancyArray (n : ℕ) (f : ℕ → ℝ) (len : ℕ)
    (_hlen : len ≤ slotCapacity n f) (C : Matrix (Fin (redundancyRows n f)) (Fin n) (ZMod 2)) :
    Fin len → ZMod 2 :=
  fun idx ↦
    let L := slotBlockHeight n
    let s := slotPeriod n f
    let r := slotRow L s idx.val
    let col := slotCol L s idx.val
    if h : r < redundancyRows n f ∧ col < n then
      C ⟨r, h.1⟩ ⟨col, h.2⟩
    else
      0

/-- Lossless round-trip decoding of the interleaved redundancy array:
`decodeRedundancyArray n f len hlen (encodeRedundancyArray n f len hlen bits) = bits`. -/
theorem decodeRedundancyArray_encodeRedundancyArray {n : ℕ} {f : ℕ → ℝ} (hn : 1 ≤ n)
    (hf_pos : 0 < f n) {len : ℕ} (hlen : len ≤ slotCapacity n f)
    (bits : Fin len → ZMod 2) :
    decodeRedundancyArray n f len hlen (encodeRedundancyArray n f len hlen bits) = bits := by
  ext ⟨idx, hidx⟩
  have hcap : idx < slotBlockHeight n * slotPeriod n f * (n / slotPeriod n f) := by
    rw [← slotCapacity_def]; exact lt_of_lt_of_le hidx hlen
  have hL : 0 < slotBlockHeight n := by have := slotBlockHeight_ge_six hn; omega
  have hs : 0 < slotPeriod n f := slotPeriod_pos hn hf_pos
  have hr : slotRow (slotBlockHeight n) (slotPeriod n f) idx < redundancyRows n f := by
    rw [redundancyRows_eq_period_mul_height]
    exact slotRow_lt hL hs
  have hcol : slotCol (slotBlockHeight n) (slotPeriod n f) idx < n := slotCol_lt hcap
  rw [decodeRedundancyArray]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true ⟨hr, hcol⟩), encodeRedundancyArray, Matrix.of_apply,
    slotIndexOf_slotRow_slotCol hL hs hcap]
  dsimp only
  exact dite_eq_left_of_eq_true (eq_true hidx)

/-- Evaluation of `encodeRedundancyArray` at the row and column coordinates of slot `idx`. -/
theorem encodeRedundancyArray_apply_slot {n : ℕ} {f : ℕ → ℝ} (hn : 1 ≤ n)
    (hf_pos : 0 < f n) {len : ℕ} (hlen : len ≤ slotCapacity n f)
    (bits : Fin len → ZMod 2) (idx : Fin len)
    (hr : ((idx.val / slotBlockHeight n) % slotPeriod n f) * slotBlockHeight n +
      idx.val % slotBlockHeight n < redundancyRows n f)
    (hc : (idx.val / (slotBlockHeight n * slotPeriod n f)) * slotPeriod n f +
      (idx.val / slotBlockHeight n) % slotPeriod n f < n) :
    encodeRedundancyArray n f len hlen bits ⟨_, hr⟩ ⟨_, hc⟩ = bits idx := by
  have hcap : idx.val < slotBlockHeight n * slotPeriod n f * (n / slotPeriod n f) := by
    rw [← slotCapacity_def]
    exact lt_of_lt_of_le idx.isLt hlen
  have hL : 0 < slotBlockHeight n := by have := slotBlockHeight_ge_six hn; omega
  have hs : 0 < slotPeriod n f := slotPeriod_pos hn hf_pos
  have hslot := slotIndexOf_slotRow_slotCol hL hs hcap
  change encodeRedundancyArray n f len hlen bits
      ⟨slotRow (slotBlockHeight n) (slotPeriod n f) idx.val, hr⟩
      ⟨slotCol (slotBlockHeight n) (slotPeriod n f) idx.val, hc⟩ = bits idx
  rw [encodeRedundancyArray, Matrix.of_apply, hslot]
  dsimp only
  exact dite_eq_left_of_eq_true (eq_true idx.isLt)

/-- Row Hamming weight of `encodeRedundancyArray`: every row of $C$ is $f$-bounded
($\mathrm{wt}(C_i) \le \lfloor n / s \rfloor \le f(n)$). -/
theorem encodeRedundancyArray_row_weight_le {n : ℕ} {f : ℕ → ℝ} (hn : 1 ≤ n)
    (hf_pos : 0 < f n) {len : ℕ} (hlen : len ≤ slotCapacity n f)
    (bits : Fin len → ZMod 2) (i : Fin (redundancyRows n f)) :
    IsBoundedWeightSeq f (encodeRedundancyArray n f len hlen bits i) := by
  classical
  rw [isBoundedWeightSeq_iff]
  set L := slotBlockHeight n
  set s := slotPeriod n f
  have hs : 0 < s := slotPeriod_pos hn hf_pos
  let q := i.val / L
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ j.val / s < n / s ∧ j.val % s = q
  have hsub :
      Finset.univ.filter (fun j : Fin n ↦ encodeRedundancyArray n f len hlen bits i j ≠ 0) ⊆ S := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, ?_⟩
    rcases hj with ⟨_, hne⟩
    have hcond : i.val / L = j.val % s ∧ j.val / s < n / s := by
      by_contra hno
      have hnone : slotIndexOf L s n i.val j.val = none := by
        rw [slotIndexOf, dite_eq_right_of_eq_false (eq_false hno)]
      have h0 : encodeRedundancyArray n f len hlen bits i j = 0 := by
        simp [encodeRedundancyArray, L, s, hnone]
      exact hne h0
    exact ⟨hcond.2, hcond.1.symm⟩
  have hcard_le : S.card ≤ n / s := by
    have hinj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁.val / s = j₂.val / s → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_filter] at hj₁ hj₂
      apply Fin.ext
      have h1 : s * (j₁.val / s) + j₁.val % s = j₁.val := Nat.div_add_mod _ _
      have h2 : s * (j₂.val / s) + j₂.val % s = j₂.val := Nat.div_add_mod _ _
      rw [hj₁.2.2, heq] at h1
      rw [hj₂.2.2] at h2
      omega
    have himg : S.image (fun j : Fin n ↦ j.val / s) ⊆ Finset.range (n / s) := by
      intro t ht
      rw [Finset.mem_image] at ht
      rcases ht with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj
      exact Finset.mem_range.mpr hj.2.1
    have h1 := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn (fun a ha b hb hab ↦ hinj a ha b hb hab),
      Finset.card_range] at h1
    exact h1
  have hwt_nat : hammingNorm (encodeRedundancyArray n f len hlen bits i) ≤ n / s := by
    have h1 : hammingNorm (encodeRedundancyArray n f len hlen bits i) ≤ S.card := by
      simpa [hammingNorm] using Finset.card_le_card hsub
    exact le_trans h1 hcard_le
  have hdiv_le : ((n / s : ℕ) : ℝ) ≤ f n := by
    have hnat : (n / s) * s ≤ n := by rw [Nat.mul_comm]; exact Nat.mul_div_le n s
    have hnatR : ((n / s : ℕ) : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    have hs_ge : (n : ℝ) / f n ≤ (s : ℝ) := by
      dsimp [s]; rw [slotPeriod_def]; exact Nat.le_ceil _
    have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hfn_le : (n : ℝ) / (s : ℝ) ≤ f n := (div_le_iff₀ hs_posR).mpr (by
      have := mul_le_mul_of_nonneg_left hs_ge (le_of_lt hf_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hf_pos)] at this)
    have hdivR : ((n / s : ℕ) : ℝ) ≤ (n : ℝ) / (s : ℝ) := (le_div_iff₀ hs_posR).mpr hnatR
    exact le_trans hdivR hfn_le
  exact le_trans (Nat.cast_le.mpr hwt_nat) hdiv_le

/-- Column Hamming weight of `encodeRedundancyArray`: every column $j$ of $C$ has weight at most
$L = \mathrm{slotBlockHeight}\, n \le \lfloor c f(n) / n \rfloor$. -/
theorem encodeRedundancyArray_col_weight_le {n : ℕ} {f : ℕ → ℝ} (hn : 1 ≤ n)
    (hf_pos : 0 < f n) {len : ℕ} (hlen : len ≤ slotCapacity n f)
    (bits : Fin len → ZMod 2) (j : Fin n) :
    hammingNorm (fun i ↦ encodeRedundancyArray n f len hlen bits i j) ≤
      Int.toNat (Int.floor ((redundancyRows n f : ℝ) * f n / (n : ℝ))) := by
  classical
  set L := slotBlockHeight n
  set s := slotPeriod n f
  have hL : 0 < L := by have := slotBlockHeight_ge_six hn; omega
  let S : Finset (Fin (redundancyRows n f)) := Finset.univ.filter fun i ↦ i.val / L = j.val % s
  have hsub : Finset.univ.filter
      (fun i : Fin (redundancyRows n f) ↦ encodeRedundancyArray n f len hlen bits i j ≠ 0) ⊆ S := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, ?_⟩
    rcases hi with ⟨_, hne⟩
    have hcond : i.val / L = j.val % s ∧ j.val / s < n / s := by
      by_contra hno
      have hnone : slotIndexOf L s n i.val j.val = none := by
        rw [slotIndexOf, dite_eq_right_of_eq_false (eq_false hno)]
      have h0 : encodeRedundancyArray n f len hlen bits i j = 0 := by
        simp [encodeRedundancyArray, L, s, hnone]
      exact hne h0
    exact hcond.1
  have hcard_le : S.card ≤ L := by
    have hinj : ∀ i₁ ∈ S, ∀ i₂ ∈ S, i₁.val % L = i₂.val % L → i₁ = i₂ := by
      intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_filter] at hi₁ hi₂
      apply Fin.ext
      have h1 : L * (i₁.val / L) + i₁.val % L = i₁.val := Nat.div_add_mod _ _
      have h2 : L * (i₂.val / L) + i₂.val % L = i₂.val := Nat.div_add_mod _ _
      rw [hi₁.2] at h1
      rw [hi₂.2] at h2
      omega
    have himg : S.image (fun i : Fin (redundancyRows n f) ↦ i.val % L) ⊆ Finset.range L := by
      intro b hb
      rw [Finset.mem_image] at hb
      rcases hb with ⟨i, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hL)
    have h1 := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn (fun a ha b hb hab ↦ hinj a ha b hb hab),
      Finset.card_range] at h1
    exact h1
  have hwt_le_L : hammingNorm (fun i ↦ encodeRedundancyArray n f len hlen bits i j) ≤ L := by
    have h1 : hammingNorm (fun i ↦ encodeRedundancyArray n f len hlen bits i j) ≤ S.card := by
      simpa [hammingNorm] using Finset.card_le_card hsub
    exact le_trans h1 hcard_le
  have hL_le_floor : L ≤ Int.toNat (Int.floor ((redundancyRows n f : ℝ) * f n / (n : ℝ))) := by
    have hs_ge : (n : ℝ) / f n ≤ (s : ℝ) := by
      dsimp [s]; rw [slotPeriod_def]; exact Nat.le_ceil _
    have hc_def : (redundancyRows n f : ℝ) = (s : ℝ) * (L : ℝ) := by
      rw [redundancyRows_eq_period_mul_height]; push_cast; rfl
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hL_leR : (L : ℝ) ≤ (redundancyRows n f : ℝ) * f n / (n : ℝ) := by
      rw [hc_def, le_div_iff₀ hn_pos]
      have hmul := mul_le_mul_of_nonneg_left hs_ge (le_of_lt hf_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hf_pos)] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg L)
      linarith
    have hfl : (L : ℤ) ≤ Int.floor ((redundancyRows n f : ℝ) * f n / (n : ℝ)) :=
      Int.le_floor.mpr (by exact_mod_cast hL_leR)
    omega
  exact le_trans hwt_le_L hL_le_floor

/-- Vertical concatenation of a top $m \times n$ matrix $B$ and a bottom $c \times n$ matrix $C$
into an $(m + c) \times n$ matrix. -/
def joinRows {α : Type*} {m c n : ℕ} (B : Matrix (Fin m) (Fin n) α)
    (C : Matrix (Fin c) (Fin n) α) : Matrix (Fin (m + c)) (Fin n) α :=
  fun i j ↦ Fin.addCases (fun i₁ ↦ B i₁ j) (fun i₂ ↦ C i₂ j) i

/-- Extract the top $m$ rows of an $(m + c) \times n$ matrix. -/
def topRows {α : Type*} {m c n : ℕ} (D : Matrix (Fin (m + c)) (Fin n) α) :
    Matrix (Fin m) (Fin n) α :=
  fun i j ↦ D (Fin.castAdd c i) j

/-- Extract the bottom $c$ rows of an $(m + c) \times n$ matrix. -/
def botRows {α : Type*} {m c n : ℕ} (D : Matrix (Fin (m + c)) (Fin n) α) :
    Matrix (Fin c) (Fin n) α :=
  fun i j ↦ D (Fin.natAdd m i) j

@[simp]
theorem topRows_joinRows {α : Type*} {m c n : ℕ} (B : Matrix (Fin m) (Fin n) α)
    (C : Matrix (Fin c) (Fin n) α) :
    topRows (joinRows B C) = B := by
  ext i j
  simp [topRows, joinRows]

@[simp]
theorem botRows_joinRows {α : Type*} {m c n : ℕ} (B : Matrix (Fin m) (Fin n) α)
    (C : Matrix (Fin c) (Fin n) α) :
    botRows (joinRows B C) = C := by
  ext i j
  simp [botRows, joinRows]

theorem hammingNorm_col_joinRows {m c n : ℕ} (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : Matrix (Fin c) (Fin n) (ZMod 2)) (j : Fin n) :
    hammingNorm (fun i ↦ joinRows B C i j) =
      hammingNorm (fun i ↦ B i j) + hammingNorm (fun i ↦ C i j) := by
  classical
  have h1 :
      (Finset.univ.filter (fun i : Fin (m + c) ↦ joinRows B C i j ≠ 0)).card =
        ∑ i : Fin (m + c), if joinRows B C i j ≠ 0 then 1 else 0 := Finset.card_filter _ _
  have h2 :
      (Finset.univ.filter (fun i : Fin m ↦ B i j ≠ 0)).card =
        ∑ i : Fin m, if B i j ≠ 0 then 1 else 0 := Finset.card_filter _ _
  have h3 :
      (Finset.univ.filter (fun i : Fin c ↦ C i j ≠ 0)).card =
        ∑ i : Fin c, if C i j ≠ 0 then 1 else 0 := Finset.card_filter _ _
  simp only [hammingNorm, h1, h2, h3]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [joinRows]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [joinRows]

end ArrayAssembly

section MainEncoderAndTheorem1

/-- Helper producing the balanced $m \times n$ matrix $B$ and valid divide-and-conquer history $h$
for the payload array $A$, proving column weights $\le \lfloor m f(n) / n \rfloor$, row weights
$\le f(n)$, and lossless invertibility via `dcUnbalance`. -/
noncomputable def dcEncodeBalanced {n k : ℕ} {f : ℕ → ℝ}
    (hf_pos : 0 < f n) (hc : redundancyRows n f < n)
    (enc1D : (Fin k → ZMod 2) → (Fin n → ZMod 2))
    (henc : ∀ x : Fin k → ZMod 2, IsBoundedWeightSeq f (enc1D x))
    (msg : Fin (payloadRows n f * k) → ZMod 2) :
    { p : Matrix (Fin (payloadRows n f)) (Fin n) (ZMod 2) × DCHistory n //
      p.2.Valid (payloadRows n f) ∧
      (∀ j : Fin n, hammingNorm (fun i ↦ p.1 i j) ≤
        Int.toNat (Int.floor ((payloadRows n f : ℝ) * f n / (n : ℝ)))) ∧
      (∀ i : Fin (payloadRows n f), IsBoundedWeightSeq f (p.1 i)) ∧
      dcUnbalance (by have := hc; rw [payloadRows_def]; omega) p.1 p.2 =
        Matrix.of fun i j ↦ enc1D ((rowMajorFlattenEquiv (payloadRows n f) k).symm msg i) j } := by
  classical
  let m := payloadRows n f
  have hm : 0 < m := by dsimp [m]; rw [payloadRows_def]; omega
  let A : Matrix (Fin m) (Fin n) (ZMod 2) :=
    Matrix.of fun i j ↦ enc1D ((rowMajorFlattenEquiv m k).symm msg i) j
  have hn1 : 1 ≤ n := by omega
  let α : ℝ := (m : ℝ) * f n / (n : ℝ)
  have hα : 0 < α := div_pos (mul_pos (Nat.cast_pos.mpr hm) hf_pos) (Nat.cast_pos.mpr hn1)
  have hrowA : ∀ i : Fin m, (hammingNorm (A i) : ℝ) ≤ f n := by
    intro i
    have hbi := henc ((rowMajorFlattenEquiv m k).symm msg i)
    rw [isBoundedWeightSeq_iff] at hbi
    exact hbi
  have hwtA : arrayWeight A ≤ Int.toNat (Int.floor ((n : ℝ) * α)) := by
    have hsum : (arrayWeight A : ℝ) ≤ (m : ℝ) * f n := by
      rw [arrayWeight_eq_sum_rows]
      push_cast
      calc
        ∑ i : Fin m, (hammingNorm (A i) : ℝ)
            ≤ ∑ _i : Fin m, f n := Finset.sum_le_sum fun i _ ↦ hrowA i
        _ = (m : ℝ) * f n := by simp [Finset.sum_const, nsmul_eq_mul]
    have hmul_eq : (n : ℝ) * α = (m : ℝ) * f n := by
      dsimp [α]
      rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn1).ne']
    rw [hmul_eq]
    have hfl : (arrayWeight A : ℤ) ≤ Int.floor ((m : ℝ) * f n) := Int.le_floor.mpr hsum
    omega
  let ex := exists_dcBalance hm hn1 hα A hwtA
  let B := Classical.choose ex
  let h := Classical.choose (Classical.choose_spec ex)
  have hspec := Classical.choose_spec (Classical.choose_spec ex)
  refine ⟨(B, h), hspec.1, hspec.2.1, fun i ↦ ?_, ?_⟩
  · rw [isBoundedWeightSeq_iff]
    have hri : (hammingNorm (B i) : ℝ) ≤ (hammingNorm (A i) : ℝ) :=
      Nat.cast_le.mpr (hspec.2.2.1 i)
    exact le_trans hri (hrowA i)
  · exact hspec.2.2.2

/-- Full 2D encoder `encode2D : (Fin (m * k) → ZMod 2) → Matrix (Fin n) (Fin n) (ZMod 2)` combining
1D row encoding, divide-and-conquer balancing, redundancy tree serialization, interleaved array $C$,
and vertical concatenation $D = (B; C)$. -/
noncomputable def encode2D {n k : ℕ} {f : ℕ → ℝ}
    (hf_pos : 0 < f n) (hc : redundancyRows n f < n)
    (enc1D : (Fin k → ZMod 2) → (Fin n → ZMod 2))
    (henc : ∀ x : Fin k → ZMod 2, IsBoundedWeightSeq f (enc1D x))
    (msg : Fin (payloadRows n f * k) → ZMod 2) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  let m := payloadRows n f
  let bal := dcEncodeBalanced hf_pos hc enc1D henc msg
  let B := bal.1.1
  let h := bal.1.2
  let hlen : dcRedundancyBits m n ≤ slotCapacity n f :=
    dcRedundancyBits_le_slotCapacity hf_pos hc
  let bits := encodeDCHistory m h
  let C := encodeRedundancyArray n f (dcRedundancyBits m n) hlen bits
  let J := joinRows B C
  fun i j ↦ J (Fin.cast (payloadRows_add_redundancyRows (le_of_lt hc)).symm i) j

/-- Deterministic 2D decoder `decode2D` inverting `encode2D` by extracting $C$, deserializing $h$,
running `dcUnbalance`, and applying the 1D decoder `dec1D` to every reconstructed row of $A$. -/
noncomputable def decode2D {n k : ℕ} {f : ℕ → ℝ}
    (hf_pos : 0 < f n) (hc : redundancyRows n f < n)
    (dec1D : (Fin n → ZMod 2) → (Fin k → ZMod 2))
    (D : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Fin (payloadRows n f * k) → ZMod 2 :=
  let m := payloadRows n f
  let D' : Matrix (Fin (m + redundancyRows n f)) (Fin n) (ZMod 2) :=
    fun i j ↦ D (Fin.cast (payloadRows_add_redundancyRows (le_of_lt hc)) i) j
  let B := topRows D'
  let C := botRows D'
  let hlen : dcRedundancyBits m n ≤ slotCapacity n f :=
    dcRedundancyBits_le_slotCapacity hf_pos hc
  let bits := decodeRedundancyArray n f (dcRedundancyBits m n) hlen C
  match decodeDCHistory m n bits with
  | some h =>
      let hm : 0 < m := by dsimp [m]; rw [payloadRows_def]; omega
      let A := dcUnbalance hm B h
      rowMajorFlattenEquiv m k (Matrix.of fun i ↦ dec1D (A i))
  | none => 0

/-- Every matrix produced by `encode2D` belongs to $\mathcal{B}(n; f)$, and `decode2D` is a
left-inverse of `encode2D` whenever `dec1D` is a left-inverse of `enc1D`. Hence `encode2D` is a
valid 2D $f$-bounded encoder in the sense of Definition 3 (`IsBoundedWeightEncoder2D`). -/
theorem isBoundedWeightEncoder2D_encode2D {n k : ℕ} {f : ℕ → ℝ}
    (hf_pos : 0 < f n) (hc : redundancyRows n f < n)
    (enc1D : (Fin k → ZMod 2) → (Fin n → ZMod 2))
    (henc : IsBoundedWeightEncoder1D n k f enc1D) :
    IsBoundedWeightEncoder2D n (payloadRows n f * k) f
      (encode2D hf_pos hc enc1D
        ((isBoundedWeightEncoder1D_iff n k f enc1D).mp henc).1) := by
  have henc_bd : ∀ x : Fin k → ZMod 2, IsBoundedWeightSeq f (enc1D x) :=
    ((isBoundedWeightEncoder1D_iff n k f enc1D).mp henc).1
  have henc_dec :
      ∃ dec : (Fin n → ZMod 2) → (Fin k → ZMod 2), Function.LeftInverse dec enc1D :=
    ((isBoundedWeightEncoder1D_iff n k f enc1D).mp henc).2
  set m := payloadRows n f
  have hm : 0 < m := by dsimp [m]; rw [payloadRows_def]; omega
  have hn1 : 1 ≤ n := by omega
  have hmc : m + redundancyRows n f = n := payloadRows_add_redundancyRows (le_of_lt hc)
  have hlen : dcRedundancyBits m n ≤ slotCapacity n f :=
    dcRedundancyBits_le_slotCapacity hf_pos hc
  rw [isBoundedWeightEncoder2D_iff]
  refine ⟨fun msg ↦ ?_, ?_⟩
  · rw [mem_boundedWeightArraySet]
    let bal := dcEncodeBalanced hf_pos hc enc1D henc_bd msg
    let B := bal.1.1
    let h := bal.1.2
    let bits := encodeDCHistory m h
    let C := encodeRedundancyArray n f (dcRedundancyBits m n) hlen bits
    let J := joinRows B C
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi' : (encode2D hf_pos hc enc1D henc_bd msg i) =
          J (Fin.cast hmc.symm i) := rfl
      rw [hi']
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) (Fin.cast hmc.symm i)
      · have hrow1 : J (Fin.castAdd (redundancyRows n f) i₁) = B i₁ := by
          ext col
          simp [J, joinRows]
        change IsBoundedWeightSeq f (J (Fin.castAdd (redundancyRows n f) i₁))
        rw [hrow1]
        exact bal.2.2.2.1 i₁
      · have hrow2 : J (Fin.natAdd (payloadRows n f) i₂) = C i₂ := by
          ext col
          simp [J, joinRows]
        change IsBoundedWeightSeq f (J (Fin.natAdd (payloadRows n f) i₂))
        rw [hrow2]
        exact encodeRedundancyArray_row_weight_le hn1 hf_pos hlen bits i₂
    · have hcol_eq : hammingNorm (fun i ↦ encode2D hf_pos hc enc1D henc_bd msg i j) =
          hammingNorm (fun i ↦ J i j) := by
        have heq_fun : (fun i ↦ encode2D hf_pos hc enc1D henc_bd msg i j) =
            (fun i ↦ J i j) ∘ finCongr hmc.symm := by
          ext i
          rfl
        rw [heq_fun]
        exact Equiv.hammingNorm_comp (finCongr hmc.symm) (fun i ↦ J i j)
      rw [isBoundedWeightSeq_iff, hcol_eq, hammingNorm_col_joinRows]
      have hB_col := bal.2.2.1 j
      have hC_col := encodeRedundancyArray_col_weight_le hn1 hf_pos hlen bits j
      have hB_real : (hammingNorm (fun i ↦ B i j) : ℝ) ≤ (m : ℝ) * f n / (n : ℝ) := by
        have hnn : 0 ≤ (m : ℝ) * f n / (n : ℝ) := by positivity
        have heq : (Int.toNat (Int.floor ((m : ℝ) * f n / (n : ℝ))) : ℤ) =
            Int.floor ((m : ℝ) * f n / (n : ℝ)) :=
          Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
        have hle := Int.floor_le ((m : ℝ) * f n / (n : ℝ))
        have hfl : ((Int.toNat (Int.floor ((m : ℝ) * f n / (n : ℝ))) : ℕ) : ℝ) ≤
            (m : ℝ) * f n / (n : ℝ) := by
          have hcast : ((Int.toNat (Int.floor ((m : ℝ) * f n / (n : ℝ))) : ℕ) : ℝ) =
              ((Int.floor ((m : ℝ) * f n / (n : ℝ)) : ℤ) : ℝ) := by exact_mod_cast heq
          linarith
        exact le_trans (Nat.cast_le.mpr hB_col) hfl
      have hC_real : (hammingNorm (fun i ↦ C i j) : ℝ) ≤
          (redundancyRows n f : ℝ) * f n / (n : ℝ) := by
        have hnn : 0 ≤ (redundancyRows n f : ℝ) * f n / (n : ℝ) := by positivity
        have heq :
            (Int.toNat (Int.floor ((redundancyRows n f : ℝ) * f n / (n : ℝ))) : ℤ) =
              Int.floor ((redundancyRows n f : ℝ) * f n / (n : ℝ)) :=
          Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn)
        have hle := Int.floor_le ((redundancyRows n f : ℝ) * f n / (n : ℝ))
        have hfl :
            ((Int.toNat (Int.floor ((redundancyRows n f : ℝ) * f n / (n : ℝ))) : ℕ) : ℝ) ≤
              (redundancyRows n f : ℝ) * f n / (n : ℝ) := by
          have hcast :
              ((Int.toNat (Int.floor ((redundancyRows n f : ℝ) * f n / (n : ℝ))) : ℕ) : ℝ) =
                ((Int.floor ((redundancyRows n f : ℝ) * f n / (n : ℝ)) : ℤ) : ℝ) := by
            exact_mod_cast heq
          linarith
        exact le_trans (Nat.cast_le.mpr hC_col) hfl
      have hsum_mc : (m : ℝ) * f n / (n : ℝ) + (redundancyRows n f : ℝ) * f n / (n : ℝ) = f n := by
        have hmcR : (m : ℝ) + (redundancyRows n f : ℝ) = (n : ℝ) := by exact_mod_cast hmc
        rw [← add_div, ← add_mul, hmcR, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn1).ne']
      push_cast
      linarith
  · obtain ⟨dec1D, hdec1D⟩ := henc_dec
    refine ⟨decode2D hf_pos hc dec1D, fun msg ↦ ?_⟩
    let bal := dcEncodeBalanced hf_pos hc enc1D henc_bd msg
    let B := bal.1.1
    let h := bal.1.2
    let bits := encodeDCHistory m h
    let C := encodeRedundancyArray n f (dcRedundancyBits m n) hlen bits
    have hD' : (fun (i : Fin (m + redundancyRows n f)) (j : Fin n) ↦
        encode2D hf_pos hc enc1D henc_bd msg (Fin.cast hmc i) j) = joinRows B C := by
      ext i j
      change joinRows B C (Fin.cast hmc.symm (Fin.cast hmc i)) j = joinRows B C i j
      rw [Fin.cast_cast, Fin.cast_refl]
      rfl
    have hbits_dec :
        decodeRedundancyArray n f (dcRedundancyBits m n) hlen C = bits :=
      decodeRedundancyArray_encodeRedundancyArray hn1 hf_pos hlen bits
    have hh_dec : decodeDCHistory m n bits = some h :=
      decodeDCHistory_encodeDCHistory m h bal.2.1
    have hA_dec : dcUnbalance hm B h =
        Matrix.of fun i j ↦ enc1D ((rowMajorFlattenEquiv m k).symm msg i) j :=
      bal.2.2.2.2
    rw [decode2D]
    dsimp only
    rw [hD', topRows_joinRows, botRows_joinRows, hbits_dec, hh_dec]
    dsimp only
    rw [hA_dec]
    have hrow_dec : (Matrix.of fun i : Fin m ↦
        dec1D ((Matrix.of fun i j ↦ enc1D ((rowMajorFlattenEquiv m k).symm msg i) j) i)) =
        fun i ↦ (rowMajorFlattenEquiv m k).symm msg i := by
      ext i t
      change dec1D (enc1D ((rowMajorFlattenEquiv m k).symm msg i)) t =
        (rowMajorFlattenEquiv m k).symm msg i t
      rw [hdec1D]
    rw [hrow_dec]
    exact (rowMajorFlattenEquiv m k).apply_symm_apply msg

private theorem boundedWeightArraySet_card_le {n : ℕ} {f : ℕ → ℝ} :
    (boundedWeightArraySet n f).card ≤ (boundedWeightSeqSet n f).card ^ n := by
  have hinj : Set.InjOn (fun A : Matrix (Fin n) (Fin n) (ZMod 2) ↦ fun i : Fin n ↦ A i)
      (boundedWeightArraySet n f) := by
    intro A₁ _ A₂ _ heq
    ext i j
    exact congrArg (fun r ↦ r i j) heq
  have himg : (boundedWeightArraySet n f).image (fun A i ↦ A i) ⊆
      Fintype.piFinset (fun _ : Fin n ↦ boundedWeightSeqSet n f) := by
    intro R hR
    rw [Finset.mem_image] at hR
    rcases hR with ⟨A, hA, rfl⟩
    rw [mem_boundedWeightArraySet] at hA
    rw [Fintype.mem_piFinset]
    intro i
    exact mem_boundedWeightSeqSet.mpr (hA.1 i)
  have h1 := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj, Fintype.card_piFinset] at h1
  simpa [Finset.prod_const, Finset.card_univ] using h1

private theorem tendsto_logb_div_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hnat : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    hnat.tendsto_div_nhds_zero
  have hmul := ht.const_mul (1 / Real.log 2)
  rw [mul_zero] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [Real.logb]
  ring

private theorem tendsto_redundancyRows_div_atTop {f : ℕ → ℝ}
    (hf_pos : ∀ᶠ n in atTop, 0 < f n)
    (hf_omega : IsLittleOmegaSeq f (fun n ↦ Real.logb 2 (n : ℝ))) :
    Tendsto (fun n ↦ (redundancyRows n f : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / f n) atTop (nhds 0) :=
    (isLittleOmegaSeq_def f (fun n ↦ Real.logb 2 (n : ℝ))).mp hf_omega
  have hinv_f : Tendsto (fun n : ℕ ↦ (1 : ℝ) / f n) atTop (nhds 0) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        0 ≤ (1 : ℝ) / f n ∧ (1 : ℝ) / f n ≤ Real.logb 2 (n : ℝ) / f n := by
      filter_upwards [hf_pos, eventually_ge_atTop 2] with n hn_pos hn2
      have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have hle : (2 : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        exact (Real.le_logb_iff_rpow_le (by norm_num) hn_posR).mpr hle
      refine ⟨div_nonneg zero_le_one (le_of_lt hn_pos), ?_⟩
      exact div_le_div_of_nonneg_right hlog1 (le_of_lt hn_pos)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  have hinv_n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hf_part : Tendsto (fun n : ℕ ↦ (Real.logb 2 (n : ℝ) + 7) / f n) atTop (nhds 0) := by
    have hsum : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / f n + 7 * ((1 : ℝ) / f n)) atTop
        (nhds (0 + 7 * 0)) := hlog_div.add (tendsto_const_nhds.mul hinv_f)
    simp only [mul_zero, add_zero] at hsum
    exact hsum.congr fun n ↦ by ring
  have hn_part : Tendsto (fun n : ℕ ↦ (Real.logb 2 (n : ℝ) + 7) / (n : ℝ)) atTop (nhds 0) := by
    have hsum : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ) + 7 * ((1 : ℝ) / (n : ℝ)))
        atTop (nhds (0 + 7 * 0)) := tendsto_logb_div_nat_atTop.add (tendsto_const_nhds.mul hinv_n)
    simp only [mul_zero, add_zero] at hsum
    exact hsum.congr fun n ↦ by ring
  have hupper : Tendsto (fun n : ℕ ↦
      (Real.logb 2 (n : ℝ) + 7) / f n + (Real.logb 2 (n : ℝ) + 7) / (n : ℝ)) atTop (nhds 0) := by
    simpa using hf_part.add hn_part
  have hev : ∀ᶠ n : ℕ in atTop,
      0 ≤ (redundancyRows n f : ℝ) / (n : ℝ) ∧
      (redundancyRows n f : ℝ) / (n : ℝ) ≤
        (Real.logb 2 (n : ℝ) + 7) / f n + (Real.logb 2 (n : ℝ) + 7) / (n : ℝ) := by
    filter_upwards [hf_pos, eventually_ge_atTop 1] with n hn_pos hn1
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hc_def : (redundancyRows n f : ℝ) =
        (Nat.ceil ((n : ℝ) / f n) : ℝ) * (Nat.ceil (Real.logb 2 (n : ℝ) + 6) : ℝ) := by
      rw [redundancyRows_def]; push_cast; rfl
    have hceil1 : (Nat.ceil ((n : ℝ) / f n) : ℝ) ≤ (n : ℝ) / f n + 1 := by
      have hlt := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) (le_of_lt hn_pos))
      exact le_of_lt hlt
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) + 6 := by
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
      linarith
    have hceil2 : (Nat.ceil (Real.logb 2 (n : ℝ) + 6) : ℝ) ≤ Real.logb 2 (n : ℝ) + 7 := by
      have hlt := Nat.ceil_lt_add_one hlog_nn
      linarith
    have hmul : (redundancyRows n f : ℝ) ≤ ((n : ℝ) / f n + 1) * (Real.logb 2 (n : ℝ) + 7) := by
      rw [hc_def]
      exact mul_le_mul hceil1 hceil2 (Nat.cast_nonneg _) (by positivity)
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hn_posR)
    have hid : ((n : ℝ) / f n + 1) * (Real.logb 2 (n : ℝ) + 7) / (n : ℝ) =
        (Real.logb 2 (n : ℝ) + 7) / f n + (Real.logb 2 (n : ℝ) + 7) / (n : ℝ) := by
      field_simp [hn_posR.ne']
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)

/-- **Theorem 1** (`\label{main-theorem}`, `3.tex`, lines 215–229):
Suppose $0 < f(n)$ eventually, $f = \omega(\log_2 n)$, and there exists a family of 1D
$f$-bounded encoders $\phi_n : \{0,1\}^{k(n)} \to \{0,1\}^n$ approaching the 1D channel capacity
$\mathbf{c}_f = \lim_{n \to \infty} \frac{\log_2 |\mathcal{B}_{1\mathrm{D}}(n; f)|}{n}$ (with
$\lim_{n \to \infty} \frac{k(n)}{n} = \mathbf{c}_f$). Then:
1. For every sufficiently large $n$, $c(n) = \mathrm{redundancyRows}\, n\, f < n$, and `encode2D`
   yields a valid 2D $f$-bounded encoder `IsBoundedWeightEncoder2D n (m * k n) f`;
2. Taking $\mathcal{C}_n = \mathrm{image}(\mathrm{encode2D}_n)$ (defaulting to `{0}` for the
   finitely many indices where $c(n) \ge n$), the 2D channel capacity limit exists and equals
   $\mathbf{c}_f$: $\mathbf{cap}_f = \mathbf{c}_f$;
3. The constructed 2D code family $\mathcal{C}_n \subseteq \mathcal{B}(n; f)$ is
   capacity-approaching (`IsCapacityApproaching2D f C`). -/
theorem capacity2D_eq_capacity1D_and_capacityApproaching
    {f : ℕ → ℝ} {k : ℕ → ℕ}
    (enc1D : ∀ n, (Fin (k n) → ZMod 2) → (Fin n → ZMod 2))
    (hf_pos : ∀ᶠ n in atTop, 0 < f n)
    (hf_omega : IsLittleOmegaSeq f (fun n ↦ Real.logb 2 (n : ℝ)))
    (henc1D : ∀ᶠ n in atTop, IsBoundedWeightEncoder1D n (k n) f (enc1D n))
    (hcap1D_lim : Tendsto (fun n ↦ Real.logb 2 ((boundedWeightSeqSet n f).card : ℝ) / (n : ℝ))
      atTop (nhds (capacity1D f)))
    (h1D_approaching : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds (capacity1D f))) :
    ∃ C : ∀ n : ℕ, Finset (Matrix (Fin n) (Fin n) (ZMod 2)),
      (∀ᶠ n in atTop, ∃ (hf_pos_n : 0 < f n) (hc_n : redundancyRows n f < n)
          (henc_n : IsBoundedWeightEncoder1D n (k n) f (enc1D n)),
        IsBoundedWeightEncoder2D n (payloadRows n f * k n) f
          (encode2D hf_pos_n hc_n (enc1D n)
            ((isBoundedWeightEncoder1D_iff n (k n) f (enc1D n)).mp henc_n).1) ∧
        C n = Finset.univ.image (encode2D hf_pos_n hc_n (enc1D n)
          ((isBoundedWeightEncoder1D_iff n (k n) f (enc1D n)).mp henc_n).1)) ∧
      Tendsto (fun n ↦ Real.logb 2 ((boundedWeightArraySet n f).card : ℝ) / ((n : ℝ) ^ 2))
        atTop (nhds (capacity1D f)) ∧
      capacity2D f = capacity1D f ∧
      IsCapacityApproaching2D f C := by
  classical
  have hc_div : Tendsto (fun n ↦ (redundancyRows n f : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_redundancyRows_div_atTop hf_pos hf_omega
  have hc_lt : ∀ᶠ n in atTop, redundancyRows n f < n := by
    have hhalf := hc_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hhalf, eventually_ge_atTop 1] with n hn_lt hn1
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hltR : (redundancyRows n f : ℝ) < (n : ℝ) := (div_lt_one hn_posR).mp hn_lt
    exact Nat.cast_lt.mp hltR
  let C : ∀ n : ℕ, Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := fun n ↦
    if h : 0 < f n ∧ redundancyRows n f < n ∧ IsBoundedWeightEncoder1D n (k n) f (enc1D n) then
      Finset.univ.image (encode2D h.1 h.2.1 (enc1D n)
        ((isBoundedWeightEncoder1D_iff n (k n) f (enc1D n)).mp h.2.2).1)
    else
      {0}
  have hcode_ev : ∀ᶠ n in atTop, ∃ (hf_pos_n : 0 < f n) (hc_n : redundancyRows n f < n)
      (henc_n : IsBoundedWeightEncoder1D n (k n) f (enc1D n)),
      IsBoundedWeightEncoder2D n (payloadRows n f * k n) f
        (encode2D hf_pos_n hc_n (enc1D n)
          ((isBoundedWeightEncoder1D_iff n (k n) f (enc1D n)).mp henc_n).1) ∧
      C n = Finset.univ.image (encode2D hf_pos_n hc_n (enc1D n)
        ((isBoundedWeightEncoder1D_iff n (k n) f (enc1D n)).mp henc_n).1) := by
    filter_upwards [hf_pos, hc_lt, henc1D] with n hf_pos_n hc_n henc_n
    refine ⟨hf_pos_n, hc_n, henc_n,
      isBoundedWeightEncoder2D_encode2D hf_pos_n hc_n (enc1D n) henc_n, ?_⟩
    dsimp only [C]
    rw [dite_eq_left_of_eq_true (eq_true ⟨hf_pos_n, hc_n, henc_n⟩)]
  have hm_div : Tendsto (fun n ↦ (payloadRows n f : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hc_div
    simp only [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hc_lt, eventually_ge_atTop 1] with n hc_n hn1
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hmc : payloadRows n f + redundancyRows n f = n :=
      payloadRows_add_redundancyRows (le_of_lt hc_n)
    have hmcR : (payloadRows n f : ℝ) + (redundancyRows n f : ℝ) = (n : ℝ) := by
      exact_mod_cast hmc
    field_simp [hn_posR.ne']
    linarith
  have hrate_lb : Tendsto (fun n ↦ (payloadRows n f : ℝ) * (k n : ℝ) / ((n : ℝ) ^ 2))
      atTop (nhds (capacity1D f)) := by
    have hprod := hm_div.mul h1D_approaching
    rw [one_mul] at hprod
    refine hprod.congr fun n ↦ ?_
    ring
  have hC_rate : Tendsto (fun n ↦ codeRate2D n (C n)) atTop (nhds (capacity1D f)) := by
    refine hrate_lb.congr' ?_
    filter_upwards [hcode_ev] with n ⟨hf_pos_n, hc_n, henc_n, henc2D, hCn⟩
    have hr := henc2D.codeRate2D_image.2
    rw [hCn, hr, Nat.cast_mul]
  have hC_sub : ∀ᶠ n in atTop, C n ⊆ boundedWeightArraySet n f := by
    filter_upwards [hcode_ev] with n ⟨_, _, _, henc2D, hCn⟩
    rw [hCn]
    exact henc2D.codeRate2D_image.1
  have hB_lim : Tendsto
      (fun n ↦ Real.logb 2 ((boundedWeightArraySet n f).card : ℝ) / ((n : ℝ) ^ 2))
      atTop (nhds (capacity1D f)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hC_rate hcap1D_lim ?_ ?_
    · filter_upwards [hC_sub, eventually_ge_atTop 1] with n hsub _hn1
      rw [codeRate2D_def]
      have hcard_le : (C n).card ≤ (boundedWeightArraySet n f).card := Finset.card_le_card hsub
      have hCn_pos : 0 < (C n).card := by
        rw [Finset.card_pos]
        dsimp [C]
        split_ifs
        · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
        · exact ⟨0, Finset.mem_singleton_self _⟩
      have hcard_posR : (0 : ℝ) < ((C n).card : ℝ) := Nat.cast_pos.mpr hCn_pos
      have hlog_le : Real.logb 2 ((C n).card : ℝ) ≤
          Real.logb 2 ((boundedWeightArraySet n f).card : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hcard_posR (Nat.cast_le.mpr hcard_le)
      exact div_le_div_of_nonneg_right hlog_le (sq_nonneg _)
    · filter_upwards [hf_pos, eventually_ge_atTop 1] with n hf_pos_n hn1
      have hnonempty : (boundedWeightArraySet n f).Nonempty :=
        boundedWeightArraySet_nonempty (le_of_lt hf_pos_n)
      have hB_pos : 0 < (boundedWeightArraySet n f).card := Finset.card_pos.mpr hnonempty
      have hB_posR : (0 : ℝ) < ((boundedWeightArraySet n f).card : ℝ) := Nat.cast_pos.mpr hB_pos
      have hcard_le :
          ((boundedWeightArraySet n f).card : ℝ) ≤ ((boundedWeightSeqSet n f).card : ℝ) ^ n := by
        exact_mod_cast boundedWeightArraySet_card_le (n := n) (f := f)
      have hlog_le : Real.logb 2 ((boundedWeightArraySet n f).card : ℝ) ≤
          (n : ℝ) * Real.logb 2 ((boundedWeightSeqSet n f).card : ℝ) := by
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hB_posR hcard_le
        rwa [Real.logb_pow] at h1
      have hdiv := div_le_div_of_nonneg_right hlog_le (sq_nonneg (n : ℝ))
      have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hrhs : (n : ℝ) * Real.logb 2 ((boundedWeightSeqSet n f).card : ℝ) / ((n : ℝ) ^ 2) =
          Real.logb 2 ((boundedWeightSeqSet n f).card : ℝ) / (n : ℝ) := by
        field_simp [hn_posR.ne']
      linarith
  have hcap2D_eq : capacity2D f = capacity1D f := by
    rw [capacity2D_def]
    exact hB_lim.limUnder_eq
  refine ⟨C, hcode_ev, hB_lim, hcap2D_eq, ?_⟩
  rw [isCapacityApproaching2D_iff]
  refine ⟨hC_sub, ?_⟩
  rw [hcap2D_eq]
  exact hC_rate

end MainEncoderAndTheorem1

end Papers.arxiv_2509_01240
