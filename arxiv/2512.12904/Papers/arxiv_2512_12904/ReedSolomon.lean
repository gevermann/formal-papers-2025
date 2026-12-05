module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Dong, Hui Feng, Qian Wang, "OptHQC:
   Optimize HQC for High-Performance Post-Quantum Cryptography", arXiv:2512.12904,
   https://arxiv.org/abs/2512.12904. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2512_12904.Defs

import Mathlib.RingTheory.Polynomial.Basic

/-!
# Table-Driven Reed–Solomon Encoding and Nibble-Sliced Syndrome Computation

Formalization of Section 3.4 (`\label{sec:enc}`, Figure 3 `\label{fig:rs_lookup_table}`,
`main.tex:248-269`) of *OptHQC: Optimize HQC for High-Performance Post-Quantum Cryptography*
(`arXiv:2512.12904`).

## Main definitions

* `Papers.arxiv_2512_12904.rsLfsrStep`, `rsLfsrParity`, `rsSystematicEncode`: standard
  systematic parity shift-register (LFSR) Reed–Solomon encoder over a characteristic-2 field.
* `Papers.arxiv_2512_12904.rsEncodeTable`, `rsTableLfsrStep`, `rsTableParity`,
  `rsTableSystematicEncode`: OptHQC precomputed lookup-table streaming RS encoder storing
  `g_j · x ∈ GF(2^8)` (`main.tex:257, 265-266`).
* `Papers.arxiv_2512_12904.loNibble`, `hiNibble`, `fromLo`, `fromHi`, `syndromeHiTable`,
  `syndromeLoTable`, `rsSyndrome`, `rsNibbleSyndrome`: direct algebraic RS syndromes and OptHQC
  nibble-sliced XOR-lookup syndrome computation (`main.tex:268`).
* `Papers.arxiv_2512_12904.rsGenPoly`, `rsSyndromeCode`: generator polynomial
  `∏_{i=1}^s (X - α^i)` and syndrome-defined shortened Reed–Solomon code.

## Main results

* `Papers.arxiv_2512_12904.codewordToPoly_rsLfsrParity`: the LFSR computes the exact
  polynomial remainder `(codewordToPoly m * X ^ r) %ₘ g`.
* `Papers.arxiv_2512_12904.rsTableSystematicEncode_eq_rsSystematicEncode`: OptHQC's
  lookup-table streaming encoder is bit-for-bit identical to the direct LFSR encoder and always
  produces codewords in `TauCeti.cyclicCodeOfGenPoly (r + k) g`.
* `Papers.arxiv_2512_12904.rsNibbleSyndrome_eq_rsSyndrome`: OptHQC's nibble-sliced
  `hi ⊕ lo` lookup syndrome equals the exact algebraic RS syndrome
  `∑_{j=0}^{n-1} r_j · α^{(i+1)j} = (codewordToPoly r).eval (α^(i+1))`.
* `Papers.arxiv_2512_12904.rsNibbleSyndrome_rsTableSystematicEncode_eq_zero`: every
  table-encoded RS codeword has all `s` nibble-sliced syndromes equal to `0`.
* `Papers.arxiv_2512_12904.rsSyndromeMulCount_hqc1`: HQC-1 eliminates `30 × 45 = 1350`
  nontrivial `GF(2^8)` multiplications per codeword (`main.tex:268`).
* `Papers.arxiv_2512_12904.rsSyndromeCode_eq_grsCode`, `hqc1_rsCode_params`,
  `hqc3_rsCode_params`, `hqc5_rsCode_params`: exact connection to `TauCeti.grsCode`, proving
  MDS parameters `[46, 16, 31]`, `[56, 24, 33]`, and `[90, 32, 59]` over `GaloisField 2 8`.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2512_12904

/-! ### Characteristic-2 helper lemmas -/

private theorem neg_eq_self_charTwo {F : Type*} [Ring F] [CharP F 2] (a : F) : -a = a := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have haa : a + a = 0 := by
    calc a + a = (2 : F) * a := by rw [two_mul]
      _ = 0 * a := by rw [h2]
      _ = 0 := zero_mul a
  exact neg_eq_of_add_eq_zero_right haa

private theorem sub_eq_add_charTwo {F : Type*} [Ring F] [CharP F 2] (a b : F) :
    a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_self_charTwo]

private theorem coeff_codewordToPoly_of_lt {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R)
    {d : ℕ} (hd : d < n) :
    (TauCeti.codewordToPoly v).coeff d = v ⟨d, hd⟩ :=
  TauCeti.coeff_codewordToPoly v ⟨d, hd⟩

/-! ### Systematic LFSR and table-driven Reed–Solomon encoding (`main.tex:255-266`) -/

section RsEncoding

/-- One step of the standard systematic Reed–Solomon parity shift register (LFSR) over a field
`F` of characteristic `2`, updating register `reg : Fin r → F` with message symbol `msgByte`. -/
def rsLfsrStep {F : Type*} [Ring F] (g : F[X]) (r : ℕ) [NeZero r]
    (reg : Fin r → F) (msgByte : F) : Fin r → F :=
  let fb := msgByte + reg ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩
  fun j ↦ (if h : 0 < j.val then reg ⟨j.val - 1, by omega⟩ else 0) + g.coeff j.val * fb

/-- Polynomial remainder invariant for one LFSR step: over a characteristic-2 field with monic
`g` of degree `r`, one LFSR step computes `(X * codewordToPoly reg + C msgByte * X ^ r) %ₘ g`. -/
theorem codewordToPoly_rsLfsrStep {F : Type*} [Field F] [CharP F 2]
    {g : F[X]} {r : ℕ} [NeZero r] (hg_monic : g.Monic) (hg_deg : g.natDegree = r)
    (reg : Fin r → F) (msgByte : F) :
    TauCeti.codewordToPoly (rsLfsrStep g r reg msgByte) =
      (Polynomial.X * TauCeti.codewordToPoly reg + Polynomial.C msgByte * Polynomial.X ^ r) %ₘ
        g := by
  let fb : F := msgByte + reg ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩
  have hrpos : 0 < r := NeZero.pos r
  have hpoly :
      Polynomial.X * TauCeti.codewordToPoly reg + Polynomial.C msgByte * Polynomial.X ^ r -
        Polynomial.C fb * g =
      TauCeti.codewordToPoly (rsLfsrStep g r reg msgByte) := by
    ext d
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul]
    cases d with
    | zero =>
      have h0ne : (0 : ℕ) ≠ r := by omega
      rw [Polynomial.coeff_X_mul_zero, coeff_codewordToPoly_of_lt _ hrpos, rsLfsrStep]
      simp only [h0ne, ↓reduceIte, zero_add, lt_self_iff_false, dite_false]
      rw [sub_eq_add_charTwo, zero_add, mul_comm]
    | succ d =>
      rw [Polynomial.coeff_X_mul]
      by_cases hdr : d + 1 < r
      · have hdne : d + 1 ≠ r := by omega
        rw [coeff_codewordToPoly_of_lt _ (by omega : d < r),
          coeff_codewordToPoly_of_lt _ hdr, rsLfsrStep]
        simp only [hdne, ↓reduceIte, add_zero, Nat.succ_pos, dite_true, Nat.add_sub_cancel]
        rw [sub_eq_add_charTwo, mul_comm fb (g.coeff (d + 1))]
      · by_cases hdeq : d + 1 = r
        · have hlead : g.coeff (d + 1) = 1 := by
            rw [hdeq, ← hg_deg]
            exact hg_monic.leadingCoeff
          rw [coeff_codewordToPoly_of_lt _ (by omega : d < r),
            TauCeti.coeff_codewordToPoly_of_ge _ (by omega : r ≤ d + 1), hlead, mul_one]
          simp only [hdeq, ↓reduceIte]
          have hfin : (⟨d, by omega⟩ : Fin r) = ⟨r - 1, Nat.sub_lt hrpos Nat.one_pos⟩ :=
            Fin.ext (show d = r - 1 by omega)
          rw [hfin]
          change reg ⟨r - 1, _⟩ + msgByte - (msgByte + reg ⟨r - 1, _⟩) = 0
          rw [add_comm (reg _), sub_self]
        · have hdne : d + 1 ≠ r := hdeq
          rw [TauCeti.coeff_codewordToPoly_of_ge _ (by omega : r ≤ d),
            TauCeti.coeff_codewordToPoly_of_ge _ (by omega : r ≤ d + 1),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < d + 1)]
          simp [hdne]
  have hdvd :
      g ∣ (Polynomial.X * TauCeti.codewordToPoly reg + Polynomial.C msgByte * Polynomial.X ^ r) -
        TauCeti.codewordToPoly (rsLfsrStep g r reg msgByte) := by
    refine ⟨Polynomial.C fb, ?_⟩
    rw [← hpoly]
    ring
  have hdeg_lt : (TauCeti.codewordToPoly (rsLfsrStep g r reg msgByte)).degree < g.degree := by
    rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_deg]
    exact TauCeti.degree_codewordToPoly_lt _
  calc TauCeti.codewordToPoly (rsLfsrStep g r reg msgByte)
      = TauCeti.codewordToPoly (rsLfsrStep g r reg msgByte) %ₘ g :=
        ((Polynomial.modByMonic_eq_self_iff hg_monic).mpr hdeg_lt).symm
    _ = (Polynomial.X * TauCeti.codewordToPoly reg +
          Polynomial.C msgByte * Polynomial.X ^ r) %ₘ g :=
        (Polynomial.modByMonic_eq_of_dvd_sub hg_monic (by
          simpa only [neg_sub] using hdvd.neg_right))

/-- Streaming systematic RS parity computation processing message coefficients from `m_{k-1}` down
to `m_0` through `rsLfsrStep`. -/
def rsLfsrParity {F : Type*} [Ring F] (g : F[X]) (r : ℕ) [NeZero r] :
    {k : ℕ} → (Fin k → F) → Fin r → F
  | 0, _ => fun _ ↦ 0
  | _ + 1, m =>
    let prev := rsLfsrParity g r (fun i ↦ m i.succ)
    rsLfsrStep g r prev (m 0)

private theorem codewordToPoly_cons_succ {F : Type*} [CommRing F] {k : ℕ} (m : Fin (k + 1) → F) :
    TauCeti.codewordToPoly m =
      Polynomial.C (m 0) + Polynomial.X * TauCeti.codewordToPoly (fun i : Fin k ↦ m i.succ) := by
  ext d
  rw [Polynomial.coeff_add, Polynomial.coeff_C]
  cases d with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, coeff_codewordToPoly_of_lt _ (Nat.succ_pos k)]
    simp
  | succ d =>
    rw [Polynomial.coeff_X_mul]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    by_cases hdk : d < k
    · rw [coeff_codewordToPoly_of_lt _ (Nat.succ_lt_succ hdk),
        coeff_codewordToPoly_of_lt _ hdk]
      rfl
    · rw [TauCeti.coeff_codewordToPoly_of_ge _ (by omega : k + 1 ≤ d + 1),
        TauCeti.coeff_codewordToPoly_of_ge _ (by omega : k ≤ d)]

/-- **LFSR remainder theorem**: for any monic generator polynomial `g` of degree `r` over a
characteristic-2 field, `rsLfsrParity g r m` computes the exact remainder
`(codewordToPoly m * X ^ r) %ₘ g`. -/
theorem codewordToPoly_rsLfsrParity {F : Type*} [Field F] [CharP F 2]
    {g : F[X]} {r k : ℕ} [NeZero r] (hg_monic : g.Monic) (hg_deg : g.natDegree = r)
    (m : Fin k → F) :
    TauCeti.codewordToPoly (rsLfsrParity g r m) =
      (TauCeti.codewordToPoly m * Polynomial.X ^ r) %ₘ g := by
  induction k with
  | zero =>
    have hm : m = 0 := Subsingleton.elim m 0
    have h0 : rsLfsrParity g r m = 0 := rfl
    rw [h0, hm, map_zero, map_zero, zero_mul, Polynomial.zero_modByMonic]
  | succ k ih =>
    unfold rsLfsrParity
    rw [codewordToPoly_rsLfsrStep hg_monic hg_deg, ih (fun i : Fin k ↦ m i.succ)]
    refine Polynomial.modByMonic_eq_of_dvd_sub hg_monic ?_
    rw [codewordToPoly_cons_succ m, add_mul, add_comm (Polynomial.C (m 0) * Polynomial.X ^ r)]
    have hsub :
        Polynomial.X * ((TauCeti.codewordToPoly (fun i : Fin k ↦ m i.succ) * Polynomial.X ^ r) %ₘ
          g) + Polynomial.C (m 0) * Polynomial.X ^ r -
        (Polynomial.X * TauCeti.codewordToPoly (fun i : Fin k ↦ m i.succ) * Polynomial.X ^ r +
          Polynomial.C (m 0) * Polynomial.X ^ r) =
        Polynomial.X *
          ((TauCeti.codewordToPoly (fun i : Fin k ↦ m i.succ) * Polynomial.X ^ r) %ₘ g -
            TauCeti.codewordToPoly (fun i : Fin k ↦ m i.succ) * Polynomial.X ^ r) := by
      ring
    rw [hsub]
    exact dvd_mul_of_dvd_right (Polynomial.dvd_modByMonic_sub _ g) Polynomial.X

/-- Systematic Reed–Solomon encoder placing the `r` parity symbols in positions `0, ..., r - 1`
and the `k` message symbols in positions `r, ..., r + k - 1`. -/
def rsSystematicEncode {F : Type*} [Ring F] (g : F[X]) (r k : ℕ) [NeZero r]
    (m : Fin k → F) : Fin (r + k) → F :=
  let p := rsLfsrParity g r m
  fun i ↦ if h : i.val < r then p ⟨i.val, h⟩ else m ⟨i.val - r, by omega⟩

/-- The upper `k` coordinates of `rsSystematicEncode` recover the message `m` verbatim. -/
theorem rsSystematicEncode_upper {F : Type*} [Ring F] (g : F[X]) (r k : ℕ) [NeZero r]
    (m : Fin k → F) (j : Fin k) :
    rsSystematicEncode g r k m ⟨r + j.val, by omega⟩ = m j := by
  unfold rsSystematicEncode
  dsimp only
  have hnot : ¬ (r + j.val < r) := by omega
  simp only [hnot, dite_false]
  congr 1
  exact Fin.ext (show r + j.val - r = j.val by omega)

/-- Polynomial representation of a systematic RS codeword: `p(X) + m(X) * X ^ r`. -/
theorem codewordToPoly_rsSystematicEncode {F : Type*} [CommRing F] (g : F[X]) (r k : ℕ)
    [NeZero r] (m : Fin k → F) :
    TauCeti.codewordToPoly (rsSystematicEncode g r k m) =
      TauCeti.codewordToPoly (rsLfsrParity g r m) +
        TauCeti.codewordToPoly m * Polynomial.X ^ r := by
  ext d
  rw [Polynomial.coeff_add, Polynomial.coeff_mul_X_pow']
  by_cases hdr : d < r
  · have hlt : d < r + k := by omega
    rw [coeff_codewordToPoly_of_lt _ hlt, coeff_codewordToPoly_of_lt _ hdr]
    simp [rsSystematicEncode, hdr, show ¬ (r ≤ d) by omega]
  · rw [TauCeti.coeff_codewordToPoly_of_ge _ (by omega : r ≤ d), zero_add]
    simp only [show r ≤ d by omega, ↓reduceIte]
    by_cases hdtot : d < r + k
    · rw [coeff_codewordToPoly_of_lt _ hdtot,
        coeff_codewordToPoly_of_lt _ (by omega : d - r < k)]
      simp [rsSystematicEncode, hdr]
    · rw [TauCeti.coeff_codewordToPoly_of_ge _ (by omega : r + k ≤ d),
        TauCeti.coeff_codewordToPoly_of_ge _ (by omega : k ≤ d - r)]

/-- Every systematic RS codeword is divisible by `g` (belongs to `cyclicCodeOfGenPoly`). -/
theorem rsSystematicEncode_mem_cyclicCode {F : Type*} [Field F] [CharP F 2]
    {g : F[X]} {r k : ℕ} [NeZero r] (hg_monic : g.Monic) (hg_deg : g.natDegree = r)
    (m : Fin k → F) :
    rsSystematicEncode g r k m ∈ TauCeti.cyclicCodeOfGenPoly (r + k) g := by
  rw [TauCeti.mem_cyclicCodeOfGenPoly, codewordToPoly_rsSystematicEncode,
    codewordToPoly_rsLfsrParity hg_monic hg_deg]
  have hdiv := Polynomial.modByMonic_add_div (TauCeti.codewordToPoly m * Polynomial.X ^ r) g
  refine ⟨(TauCeti.codewordToPoly m * Polynomial.X ^ r) /ₘ g, ?_⟩
  have h2 :
      (TauCeti.codewordToPoly m * Polynomial.X ^ r) %ₘ g +
        (TauCeti.codewordToPoly m * Polynomial.X ^ r) %ₘ g = 0 := by
    ext d
    rw [Polynomial.coeff_add, Polynomial.coeff_zero, ← sub_eq_add_charTwo, sub_self]
  calc (TauCeti.codewordToPoly m * Polynomial.X ^ r) %ₘ g +
          TauCeti.codewordToPoly m * Polynomial.X ^ r
      = (TauCeti.codewordToPoly m * Polynomial.X ^ r) %ₘ g +
          ((TauCeti.codewordToPoly m * Polynomial.X ^ r) %ₘ g +
            g * ((TauCeti.codewordToPoly m * Polynomial.X ^ r) /ₘ g)) := by rw [hdiv]
    _ = ((TauCeti.codewordToPoly m * Polynomial.X ^ r) %ₘ g +
          (TauCeti.codewordToPoly m * Polynomial.X ^ r) %ₘ g) +
          g * ((TauCeti.codewordToPoly m * Polynomial.X ^ r) /ₘ g) := by rw [add_assoc]
    _ = g * ((TauCeti.codewordToPoly m * Polynomial.X ^ r) /ₘ g) := by rw [h2, zero_add]

/-- OptHQC precomputed RS encoding lookup table storing `g_j · x` for each generator coefficient
index `j : Fin r` and field element `x : F` (Figure 3, `main.tex:257, 265`). -/
def rsEncodeTable {F : Type*} [Ring F] (g : F[X]) (r : ℕ) : Fin r → F → F :=
  fun j x ↦ g.coeff j.val * x

/-- Table-driven LFSR step replacing per-byte field multiplications with constant-time table
lookups and XORs (`main.tex:265-266`). -/
def rsTableLfsrStep {F : Type*} [Add F] [Zero F] {r : ℕ} [NeZero r]
    (table : Fin r → F → F) (reg : Fin r → F) (msgByte : F) : Fin r → F :=
  let fb := msgByte + reg ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩
  fun j ↦ (if h : 0 < j.val then reg ⟨j.val - 1, by omega⟩ else 0) + table j fb

/-- Streaming table-driven RS parity computation (`main.tex:265-266`). -/
def rsTableParity {F : Type*} [Ring F] (g : F[X]) (r : ℕ) [NeZero r] :
    {k : ℕ} → (Fin k → F) → Fin r → F
  | 0, _ => fun _ ↦ 0
  | _ + 1, m =>
    let prev := rsTableParity g r (fun i ↦ m i.succ)
    rsTableLfsrStep (rsEncodeTable g r) prev (m 0)

/-- OptHQC table-driven systematic Reed–Solomon encoder (`main.tex:255-266`). -/
def rsTableSystematicEncode {F : Type*} [Ring F] (g : F[X]) (r k : ℕ) [NeZero r]
    (m : Fin k → F) : Fin (r + k) → F :=
  let p := rsTableParity g r m
  fun i ↦ if h : i.val < r then p ⟨i.val, h⟩ else m ⟨i.val - r, by omega⟩

/-- One table-driven LFSR step equals one direct-multiplication LFSR step. -/
theorem rsTableLfsrStep_eq {F : Type*} [Ring F] (g : F[X]) (r : ℕ) [NeZero r]
    (reg : Fin r → F) (msgByte : F) :
    rsTableLfsrStep (rsEncodeTable g r) reg msgByte = rsLfsrStep g r reg msgByte := by
  rfl

/-- **Table-driven RS encoding equivalence (Section 3.4, `main.tex:255-266`)**:
OptHQC's lookup-table streaming encoder computes the exact same codeword as the direct LFSR
encoder for every generator polynomial `g` and message `m`. -/
theorem rsTableSystematicEncode_eq_rsSystematicEncode {F : Type*} [Ring F] (g : F[X])
    (r k : ℕ) [NeZero r] (m : Fin k → F) :
    rsTableSystematicEncode g r k m = rsSystematicEncode g r k m := by
  have hp : ∀ {k : ℕ} (m : Fin k → F), rsTableParity g r m = rsLfsrParity g r m := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro m
      unfold rsTableParity rsLfsrParity
      rw [ih, rsTableLfsrStep_eq]
  unfold rsTableSystematicEncode rsSystematicEncode
  rw [hp]

/-- Every codeword produced by OptHQC's table-driven encoder belongs to
`TauCeti.cyclicCodeOfGenPoly (r + k) g`. -/
theorem rsTableSystematicEncode_mem_cyclicCode {F : Type*} [Field F] [CharP F 2]
    {g : F[X]} {r k : ℕ} [NeZero r] (hg_monic : g.Monic) (hg_deg : g.natDegree = r)
    (m : Fin k → F) :
    rsTableSystematicEncode g r k m ∈ TauCeti.cyclicCodeOfGenPoly (r + k) g := by
  rw [rsTableSystematicEncode_eq_rsSystematicEncode]
  exact rsSystematicEncode_mem_cyclicCode hg_monic hg_deg m

/-- Entry count (in bytes, 1 byte per `GF(2^8)` element) of the RS encoding lookup table for
parity degree `r = n - k` (`main.tex:265`). -/
noncomputable def rsEncodeTableBytes (r : ℕ) : ℕ :=
  r * Nat.card (GaloisField 2 8)

/-- Exact byte size formula `rsEncodeTableBytes r = r * 256` over `GF(2^8)`. -/
theorem rsEncodeTableBytes_eq (r : ℕ) : rsEncodeTableBytes r = r * 256 := by
  unfold rsEncodeTableBytes
  rw [GaloisField.card 2 8 (by decide)]
  norm_num

/-- Table sizes for HQC-1 (`7680` B ≈ 8 KB), HQC-3 (`8192` B = 8 KB), and HQC-5 (`14848` B)
(`main.tex:265`). -/
theorem rsEncodeTableBytes_hqc_sets :
    rsEncodeTableBytes (hqc1Params.rsN - hqc1Params.rsK) = 7680 ∧
    rsEncodeTableBytes (hqc3Params.rsN - hqc3Params.rsK) = 8192 ∧
    rsEncodeTableBytes (hqc5Params.rsN - hqc5Params.rsK) = 14848 := by
  simp only [rsEncodeTableBytes_eq, hqc1Params_rsN, hqc1Params_rsK, hqc3Params_rsN,
    hqc3Params_rsK, hqc5Params_rsN, hqc5Params_rsK]
  decide

end RsEncoding

/-! ### Nibble-sliced lookup-table Reed–Solomon syndrome computation (`main.tex:268`) -/

section NibbleSyndromes

/-- Low `m`-bit nibble of `x : F` under an `F_2`-linear isomorphism
`φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)` (with `m = 4` for `GF(2^8)`). -/
def loNibble {F : Type*} [AddCommMonoid F] [Module (ZMod 2) F] {m : ℕ}
    (φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) (x : F) : Fin m → ZMod 2 :=
  fun j ↦ φ x ⟨j.val, by omega⟩

/-- High `m`-bit nibble of `x : F` under `φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)`. -/
def hiNibble {F : Type*} [AddCommMonoid F] [Module (ZMod 2) F] {m : ℕ}
    (φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) (x : F) : Fin m → ZMod 2 :=
  fun j ↦ φ x ⟨m + j.val, by omega⟩

/-- Embed a low `m`-bit nibble back into `F` with zero high nibble. -/
def fromLo {F : Type*} [AddCommMonoid F] [Module (ZMod 2) F] {m : ℕ}
    (φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) (u : Fin m → ZMod 2) : F :=
  φ.symm fun i : Fin (2 * m) ↦ if h : i.val < m then u ⟨i.val, h⟩ else 0

/-- Embed a high `m`-bit nibble back into `F` with zero low nibble. -/
def fromHi {F : Type*} [AddCommMonoid F] [Module (ZMod 2) F] {m : ℕ}
    (φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) (v : Fin m → ZMod 2) : F :=
  φ.symm fun i : Fin (2 * m) ↦ if h : m ≤ i.val then v ⟨i.val - m, by omega⟩ else 0

/-- Exact direct-sum nibble decomposition `fromHi (hiNibble x) + fromLo (loNibble x) = x`. -/
theorem fromHi_add_fromLo {F : Type*} [AddCommMonoid F] [Module (ZMod 2) F] {m : ℕ}
    (φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) (x : F) :
    fromHi φ (hiNibble φ x) + fromLo φ (loNibble φ x) = x := by
  apply φ.injective
  rw [map_add, fromHi, fromLo, φ.apply_symm_apply, φ.apply_symm_apply]
  ext i
  rw [Pi.add_apply]
  by_cases h : i.val < m
  · have hnot : ¬ (m ≤ i.val) := by omega
    simp only [hnot, h, dite_false, dite_true, zero_add, loNibble]
  · have hge : m ≤ i.val := by omega
    simp only [hge, h, dite_true, dite_false, add_zero, hiNibble]
    exact congrArg (φ x) (Fin.ext (show m + (i.val - m) = i.val by omega))

/-- Distributivity of field multiplication over nibble decomposition (`hi ⊕ lo`, `main.tex:268`). -/
theorem mul_eq_hi_add_lo {F : Type*} [Ring F] [Module (ZMod 2) F] {m : ℕ}
    (φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) (x c : F) :
    x * c = fromHi φ (hiNibble φ x) * c + fromLo φ (loNibble φ x) * c := by
  rw [← add_mul, fromHi_add_fromLo]

/-- Direct algebraic Reed–Solomon syndrome `S_{i+1}(r) = ∑_{j=0}^{n-1} r_j · α^{(i+1)j}`
matching `α^{i(j-1)}` in 1-indexed notation (`main.tex:268`). -/
def rsSyndrome {F : Type*} [CommSemiring F] (α : F) {n : ℕ} (s : ℕ)
    (r : Fin n → F) (i : Fin s) : F :=
  ∑ j : Fin n, r j * α ^ ((i.val + 1) * j.val)

/-- Algebraic RS syndrome equals polynomial evaluation of `codewordToPoly r` at `α^(i + 1)`. -/
theorem rsSyndrome_eq_eval {F : Type*} [CommRing F] (α : F) {n : ℕ} (s : ℕ)
    (r : Fin n → F) (i : Fin s) :
    rsSyndrome α s r i = (TauCeti.codewordToPoly r).eval (α ^ (i.val + 1)) := by
  rw [rsSyndrome, TauCeti.eval_codewordToPoly]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul]

/-- Precomputed high-nibble lookup table storing `fromHi u · α^{(i+1)j}` (`main.tex:268`). -/
def syndromeHiTable {F : Type*} [Ring F] [Module (ZMod 2) F] {m n s : ℕ}
    (φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) (α : F)
    (i : Fin s) (j : Fin n) (u : Fin m → ZMod 2) : F :=
  fromHi φ u * α ^ ((i.val + 1) * j.val)

/-- Precomputed low-nibble lookup table storing `fromLo v · α^{(i+1)j}` (`main.tex:268`). -/
def syndromeLoTable {F : Type*} [Ring F] [Module (ZMod 2) F] {m n s : ℕ}
    (φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) (α : F)
    (i : Fin s) (j : Fin n) (v : Fin m → ZMod 2) : F :=
  fromLo φ v * α ^ ((i.val + 1) * j.val)

/-- OptHQC nibble-sliced lookup-table syndrome computation resolving every byte multiplication
through a pair of XOR lookups (`hi ⊕ lo`, `main.tex:268`). -/
def rsNibbleSyndrome {F : Type*} [Ring F] [Module (ZMod 2) F] {m n : ℕ}
    (φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) (α : F) (s : ℕ)
    (r : Fin n → F) (i : Fin s) : F :=
  ∑ j : Fin n,
    (syndromeHiTable φ α i j (hiNibble φ (r j)) + syndromeLoTable φ α i j (loNibble φ (r j)))

/-- **Nibble-sliced syndrome equivalence (Section 3.4, `main.tex:268`)**:
for every received word `r : Fin n → F` and syndrome index `i : Fin s`, OptHQC's nibble-sliced
`hi ⊕ lo` lookup sum equals the exact algebraic Reed–Solomon syndrome `rsSyndrome α s r i`. -/
theorem rsNibbleSyndrome_eq_rsSyndrome {F : Type*} [CommRing F] [Module (ZMod 2) F] {m n : ℕ}
    (φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) (α : F) (s : ℕ)
    (r : Fin n → F) (i : Fin s) :
    rsNibbleSyndrome φ α s r i = rsSyndrome α s r i := by
  unfold rsNibbleSyndrome rsSyndrome syndromeHiTable syndromeLoTable
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (mul_eq_hi_add_lo φ (r j) (α ^ ((i.val + 1) * j.val))).symm

/-- Standard Reed–Solomon generator polynomial `g(X) = ∏_{i=1}^s (X - α^i)`. -/
noncomputable def rsGenPoly {F : Type*} [CommRing F] (α : F) (s : ℕ) : F[X] :=
  ∏ i : Fin s, (Polynomial.X - Polynomial.C (α ^ (i.val + 1)))

/-- `rsGenPoly α s` is monic. -/
theorem rsGenPoly_monic {F : Type*} [CommRing F] (α : F) (s : ℕ) : (rsGenPoly α s).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- `rsGenPoly α s` has degree exactly `s` over any nontrivial commutative ring. -/
theorem natDegree_rsGenPoly {F : Type*} [CommRing F] [Nontrivial F] (α : F) (s : ℕ) :
    (rsGenPoly α s).natDegree = s := by
  unfold rsGenPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

/-- Every `α ^ (i + 1)` (`i : Fin s`) is a root of `rsGenPoly α s`. -/
theorem eval_rsGenPoly_pow {F : Type*} [CommRing F] (α : F) {s : ℕ} (i : Fin s) :
    (rsGenPoly α s).eval (α ^ (i.val + 1)) = 0 := by
  unfold rsGenPoly
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- **Encode–syndrome consistency**: every codeword produced by OptHQC's table-driven RS encoder
with generator `rsGenPoly α s` has all `s` nibble-sliced lookup syndromes equal to `0`
(`main.tex:255-268`). -/
theorem rsNibbleSyndrome_rsTableSystematicEncode_eq_zero
    {F : Type*} [Field F] [CharP F 2] [Module (ZMod 2) F] {m s k : ℕ} [NeZero s]
    (φ : F ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) (α : F) (msg : Fin k → F) (i : Fin s) :
    rsNibbleSyndrome φ α s (rsTableSystematicEncode (rsGenPoly α s) s k msg) i = 0 := by
  rw [rsNibbleSyndrome_eq_rsSyndrome, rsSyndrome_eq_eval]
  have hmem := rsTableSystematicEncode_mem_cyclicCode (rsGenPoly_monic α s)
    (natDegree_rsGenPoly α s) msg
  obtain ⟨q, hq⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hmem
  rw [hq, Polynomial.eval_mul, eval_rsGenPoly_pow, zero_mul]

/-- Number of nontrivial `GF(2^8)` multiplications (`j ≥ 1`, since `α^0 = 1`) required to compute
`s = n - k` syndromes of a length-`n` Reed–Solomon codeword (`main.tex:268`). -/
def rsSyndromeMulCount (n s : ℕ) : ℕ := s * (n - 1)

/-- HQC-1 syndrome multiplication count: `30 × 45 = 1350`, matching `main.tex:268` verbatim
("eliminating roughly 1,350 GF(2^8) multiplications per codeword"). -/
theorem rsSyndromeMulCount_hqc1 :
    rsSyndromeMulCount hqc1Params.rsN (hqc1Params.rsN - hqc1Params.rsK) = 1350 := by
  simp only [rsSyndromeMulCount, hqc1Params_rsN, hqc1Params_rsK]

/-- Syndrome multiplication counts eliminated for HQC-3 (`1760`) and HQC-5 (`5162`). -/
theorem rsSyndromeMulCount_hqc3_hqc5 :
    rsSyndromeMulCount hqc3Params.rsN (hqc3Params.rsN - hqc3Params.rsK) = 1760 ∧
    rsSyndromeMulCount hqc5Params.rsN (hqc5Params.rsN - hqc5Params.rsK) = 5162 := by
  simp only [rsSyndromeMulCount, hqc3Params_rsN, hqc3Params_rsK, hqc5Params_rsN, hqc5Params_rsK]
  decide

end NibbleSyndromes

/-! ### Canonical MDS characterization via `TauCeti.grsCode` (`PaperLib`) -/

section CanonicalReedSolomonBridge

/-- The shortened Reed–Solomon code defined as the kernel of the `s`-syndrome map
`r ↦ (rsSyndrome α s r i)_{i : Fin s}`. -/
def rsSyndromeCode {F : Type*} [Field F] (α : F) (n s : ℕ) : TauCeti.LinearCode F (Fin n) where
  carrier := {r | ∀ i : Fin s, rsSyndrome α s r i = 0}
  zero_mem' := fun i ↦ by simp [rsSyndrome]
  add_mem' := fun {u v} hu hv i ↦ by
    calc rsSyndrome α s (u + v) i
        = ∑ j : Fin n, (u j * α ^ ((i.val + 1) * j.val) + v j * α ^ ((i.val + 1) * j.val)) :=
          Finset.sum_congr rfl fun j _ ↦ add_mul (u j) (v j) _
      _ = rsSyndrome α s u i + rsSyndrome α s v i := Finset.sum_add_distrib
      _ = 0 := by rw [hu i, hv i, add_zero]
  smul_mem' := fun c {u} hu i ↦ by
    have hu' : rsSyndrome α s u i = 0 := hu i
    simp only [rsSyndrome, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    change c * rsSyndrome α s u i = 0
    rw [hu', mul_zero]

/-- Membership characterization of `rsSyndromeCode`. -/
theorem mem_rsSyndromeCode_iff {F : Type*} [Field F] {α : F} {n s : ℕ} {r : Fin n → F} :
    r ∈ rsSyndromeCode α n s ↔ ∀ i : Fin s, rsSyndrome α s r i = 0 :=
  Iff.rfl

/-- Evaluation points `β j = α ^ j` for a shortened Reed–Solomon code of length `n`. -/
def rsEvalPoints {F : Type*} [Field F] (α : F) (n : ℕ) : Fin n → F :=
  fun j ↦ α ^ j.val

/-- Nonzero column multipliers `v j = α ^ j` for the dual GRS syndrome matrix. -/
def rsDualUnits {F : Type*} [Field F] {α : F} (hα : α ≠ 0) (n : ℕ) : Fin n → Fˣ :=
  fun j ↦ Units.mk0 (α ^ j.val) (pow_ne_zero j.val hα)

/-- `rsSyndromeCode α n s` equals the Euclidean dual of the generalized Reed–Solomon code
`TauCeti.grsCode (rsEvalPoints α n) (rsDualUnits hα n) s`. -/
theorem rsSyndromeCode_eq_euclideanDual_grsCode {F : Type*} [Field F] {α : F} (hα : α ≠ 0)
    (n s : ℕ) :
    rsSyndromeCode α n s =
      Submodule.euclideanDual (TauCeti.grsCode (rsEvalPoints α n) (rsDualUnits hα n) s) := by
  ext r
  rw [mem_rsSyndromeCode_iff, ← TauCeti.generatedBy_grsVandermonde,
    Matrix.generatedBy_eq_span_rows, Submodule.mem_euclideanDual_span]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  have hrow : ∀ i : Fin s,
      (TauCeti.grsVandermonde (rsEvalPoints α n) (rsDualUnits hα n) s).row i ⬝ᵥ r =
        rsSyndrome α s r i := by
    intro i
    rw [dotProduct, rsSyndrome]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.row_apply, TauCeti.grsVandermonde_apply, rsDualUnits, rsEvalPoints]
    dsimp only [Units.val_mk0]
    rw [mul_comm, ← pow_mul, ← pow_add, show j.val + j.val * i.val = (i.val + 1) * j.val by ring]
  simp only [hrow]

/-- **Canonical GRS identification**: when `j ↦ α ^ j` is injective on `Fin n` and `s ≤ n`,
`rsSyndromeCode α n s` equals the `PaperLib` generalized Reed–Solomon code
`TauCeti.grsCode (rsEvalPoints α n) (grsDualMultiplier hβ (rsDualUnits hα n)) (n - s)`. -/
theorem rsSyndromeCode_eq_grsCode {F : Type*} [Field F] {α : F} (hα : α ≠ 0) {n s : ℕ}
    (hβ : Function.Injective (rsEvalPoints α n)) (hsn : s ≤ n) :
    rsSyndromeCode α n s =
      TauCeti.grsCode (rsEvalPoints α n) (TauCeti.grsDualMultiplier hβ (rsDualUnits hα n))
        (n - s) := by
  rw [rsSyndromeCode_eq_euclideanDual_grsCode hα,
    TauCeti.euclideanDual_grsCode hβ (rsDualUnits hα n) (by simpa using hsn)]
  simp

/-- Exact dimension `n - s` of `rsSyndromeCode α n s`. -/
theorem finrank_rsSyndromeCode {F : Type*} [Field F] {α : F} (hα : α ≠ 0) {n s : ℕ}
    (hβ : Function.Injective (rsEvalPoints α n)) (hsn : s ≤ n) :
    Module.finrank F (rsSyndromeCode α n s) = n - s := by
  rw [rsSyndromeCode_eq_grsCode hα hβ hsn]
  exact TauCeti.finrank_grsCode hβ _ (by simp)

/-- Exact minimum Hamming distance `s + 1` of `rsSyndromeCode α n s` when `s < n`. -/
theorem hammingMinDist_rsSyndromeCode {F : Type*} [Field F] [DecidableEq F] {α : F} (hα : α ≠ 0)
    {n s : ℕ} (hβ : Function.Injective (rsEvalPoints α n)) (hsn : s < n) :
    (rsSyndromeCode α n s : Set (Fin n → F)).hammingMinDist = s + 1 := by
  rw [rsSyndromeCode_eq_grsCode hα hβ (Nat.le_of_lt hsn),
    TauCeti.hammingMinDist_grsCode hβ _ (by omega) (by simp)]
  simp only [Fintype.card_fin]
  omega

/-- `rsSyndromeCode α n s` is MDS (`TauCeti.IsMDS`) whenever `s < n`. -/
theorem isMDS_rsSyndromeCode {F : Type*} [Field F] [DecidableEq F] {α : F} (hα : α ≠ 0)
    {n s : ℕ} (hβ : Function.Injective (rsEvalPoints α n)) (hsn : s < n) :
    TauCeti.IsMDS (rsSyndromeCode α n s) := by
  rw [rsSyndromeCode_eq_grsCode hα hβ (Nat.le_of_lt hsn)]
  exact TauCeti.isMDS_grsCode hβ _ (by omega) (by simp)

/-- When the roots `α ^ (i + 1)` (`i : Fin s`) are pairwise distinct, `rsSyndromeCode α n s`
coincides with the generator-polynomial code `TauCeti.cyclicCodeOfGenPoly n (rsGenPoly α s)`. -/
theorem rsSyndromeCode_eq_cyclicCodeOfGenPoly {F : Type*} [Field F] {α : F} {n s : ℕ}
    (hinj : Function.Injective fun i : Fin s ↦ α ^ (i.val + 1)) :
    rsSyndromeCode α n s = TauCeti.cyclicCodeOfGenPoly n (rsGenPoly α s) := by
  ext r
  rw [mem_rsSyndromeCode_iff, TauCeti.mem_cyclicCodeOfGenPoly, rsGenPoly]
  have hcop : Pairwise fun i j : Fin s ↦
      IsCoprime (Polynomial.X - Polynomial.C (α ^ (i.val + 1)))
        (Polynomial.X - Polynomial.C (α ^ (j.val + 1))) := by
    intro i j hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr (hinj.ne hij)))
  constructor
  · intro hr
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ hcop hij) fun i _ ↦ ?_
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← rsSyndrome_eq_eval]
    exact hr i
  · intro hdvd i
    have hi : Polynomial.X - Polynomial.C (α ^ (i.val + 1)) ∣ TauCeti.codewordToPoly r :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hdvd
    rw [rsSyndrome_eq_eval]
    exact Polynomial.dvd_iff_isRoot.mp hi

/-! ### Concrete `GF(2^8)` instantiations for HQC-1, HQC-3, and HQC-5 -/

private theorem exists_isPrimitiveRoot_gf256 :
    ∃ α : GaloisField 2 8, IsPrimitiveRoot α 255 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 8)ˣ)
  refine ⟨(g : GaloisField 2 8), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf, hg, Nat.card_units,
    GaloisField.card 2 8 (by decide)]
  decide

/-- Chosen primitive element `α` of `GaloisField 2 8` (order `255`). -/
noncomputable def gf256Prim : GaloisField 2 8 :=
  Classical.choose exists_isPrimitiveRoot_gf256

/-- Canonical `F_2`-linear 8-bit coordinate isomorphism on `GaloisField 2 8`, giving high and
low 4-bit nibbles. -/
noncomputable def gf256NibbleEquiv : GaloisField 2 8 ≃ₗ[ZMod 2] (Fin (2 * 4) → ZMod 2) :=
  LinearEquiv.ofFinrankEq _ _ <| by
    rw [GaloisField.finrank 2 (by decide), Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- `gf256Prim` is a primitive `255`-th root of unity in `GaloisField 2 8`. -/
theorem isPrimitiveRoot_gf256Prim : IsPrimitiveRoot gf256Prim 255 :=
  Classical.choose_spec exists_isPrimitiveRoot_gf256

/-- `gf256Prim ≠ 0`. -/
theorem gf256Prim_ne_zero : gf256Prim ≠ 0 :=
  isPrimitiveRoot_gf256Prim.ne_zero (by decide)

/-- For any shortened RS length `n ≤ 255`, `j ↦ gf256Prim ^ j` is injective on `Fin n`. -/
theorem injective_rsEvalPoints_gf256 {n : ℕ} (hn : n ≤ 255) :
    Function.Injective (rsEvalPoints gf256Prim n) := by
  intro i j hij
  have hi : i.val ∈ (Finset.range 255 : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_lt_of_le i.isLt hn))
  have hj : j.val ∈ (Finset.range 255 : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_lt_of_le j.isLt hn))
  exact Fin.ext (isPrimitiveRoot_gf256Prim.injOn_pow hi hj hij)

/-- For any syndrome count `s < 255`, the generator roots `gf256Prim ^ (i + 1)` are distinct. -/
theorem injective_rsGenRoots_gf256 {s : ℕ} (hs : s < 255) :
    Function.Injective fun i : Fin s ↦ gf256Prim ^ (i.val + 1) := by
  intro i j hij
  have hi : i.val + 1 ∈ (Finset.range 255 : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := i.isLt; omega))
  have hj : j.val + 1 ∈ (Finset.range 255 : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := j.isLt; omega))
  have h := isPrimitiveRoot_gf256Prim.injOn_pow hi hj hij
  exact Fin.ext (by omega)

/-- **HQC-1 outer shortened Reed–Solomon code (`[46, 16, 31]` over `GF(2^8)`, Table 1)**:
exact dimension `16`, minimum distance `31`, MDS property, and equality with the
generator-polynomial code `cyclicCodeOfGenPoly 46 (rsGenPoly gf256Prim 30)`. -/
theorem hqc1_rsCode_params :
    let _ : DecidableEq (GaloisField 2 8) := Classical.decEq _
    Module.finrank (GaloisField 2 8) (rsSyndromeCode gf256Prim 46 30) = 16 ∧
    (rsSyndromeCode gf256Prim 46 30 : Set (Fin 46 → GaloisField 2 8)).hammingMinDist = 31 ∧
    TauCeti.IsMDS (rsSyndromeCode gf256Prim 46 30) ∧
    rsSyndromeCode gf256Prim 46 30 =
      TauCeti.cyclicCodeOfGenPoly 46 (rsGenPoly gf256Prim 30) := by
  intro _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact finrank_rsSyndromeCode gf256Prim_ne_zero (injective_rsEvalPoints_gf256 (by decide))
      (by decide)
  · exact hammingMinDist_rsSyndromeCode gf256Prim_ne_zero
      (injective_rsEvalPoints_gf256 (by decide)) (by decide)
  · exact isMDS_rsSyndromeCode gf256Prim_ne_zero (injective_rsEvalPoints_gf256 (by decide))
      (by decide)
  · exact rsSyndromeCode_eq_cyclicCodeOfGenPoly (injective_rsGenRoots_gf256 (by decide))

/-- **HQC-3 outer shortened Reed–Solomon code (`[56, 24, 33]` over `GF(2^8)`, Table 1)**:
exact dimension `24`, minimum distance `33`, MDS property, and generator-polynomial equality. -/
theorem hqc3_rsCode_params :
    let _ : DecidableEq (GaloisField 2 8) := Classical.decEq _
    Module.finrank (GaloisField 2 8) (rsSyndromeCode gf256Prim 56 32) = 24 ∧
    (rsSyndromeCode gf256Prim 56 32 : Set (Fin 56 → GaloisField 2 8)).hammingMinDist = 33 ∧
    TauCeti.IsMDS (rsSyndromeCode gf256Prim 56 32) ∧
    rsSyndromeCode gf256Prim 56 32 =
      TauCeti.cyclicCodeOfGenPoly 56 (rsGenPoly gf256Prim 32) := by
  intro _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact finrank_rsSyndromeCode gf256Prim_ne_zero (injective_rsEvalPoints_gf256 (by decide))
      (by decide)
  · exact hammingMinDist_rsSyndromeCode gf256Prim_ne_zero
      (injective_rsEvalPoints_gf256 (by decide)) (by decide)
  · exact isMDS_rsSyndromeCode gf256Prim_ne_zero (injective_rsEvalPoints_gf256 (by decide))
      (by decide)
  · exact rsSyndromeCode_eq_cyclicCodeOfGenPoly (injective_rsGenRoots_gf256 (by decide))

/-- **HQC-5 outer shortened Reed–Solomon code (`[90, 32, 59]` over `GF(2^8)`, Table 1)**:
exact dimension `32`, minimum distance `59`, MDS property, and generator-polynomial equality. -/
theorem hqc5_rsCode_params :
    let _ : DecidableEq (GaloisField 2 8) := Classical.decEq _
    Module.finrank (GaloisField 2 8) (rsSyndromeCode gf256Prim 90 58) = 32 ∧
    (rsSyndromeCode gf256Prim 90 58 : Set (Fin 90 → GaloisField 2 8)).hammingMinDist = 59 ∧
    TauCeti.IsMDS (rsSyndromeCode gf256Prim 90 58) ∧
    rsSyndromeCode gf256Prim 90 58 =
      TauCeti.cyclicCodeOfGenPoly 90 (rsGenPoly gf256Prim 58) := by
  intro _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact finrank_rsSyndromeCode gf256Prim_ne_zero (injective_rsEvalPoints_gf256 (by decide))
      (by decide)
  · exact hammingMinDist_rsSyndromeCode gf256Prim_ne_zero
      (injective_rsEvalPoints_gf256 (by decide)) (by decide)
  · exact isMDS_rsSyndromeCode gf256Prim_ne_zero (injective_rsEvalPoints_gf256 (by decide))
      (by decide)
  · exact rsSyndromeCode_eq_cyclicCodeOfGenPoly (injective_rsGenRoots_gf256 (by decide))

/-- End-to-end concrete `GF(2^8)` HQC-1 witness: table-driven RS encoding of any 16-byte message
yields a codeword in the `[46, 16, 31]` RS code whose 30 nibble-sliced syndromes all vanish. -/
theorem hqc1_rsTableEncode_nibbleSyndrome_zero (msg : Fin 16 → GaloisField 2 8) :
    let c := rsTableSystematicEncode (rsGenPoly gf256Prim 30) 30 16 msg
    c ∈ rsSyndromeCode gf256Prim 46 30 ∧
    ∀ i : Fin 30, rsNibbleSyndrome gf256NibbleEquiv gf256Prim 30 c i = 0 := by
  intro c
  have hzero : ∀ i : Fin 30, rsNibbleSyndrome gf256NibbleEquiv gf256Prim 30 c i = 0 :=
    rsNibbleSyndrome_rsTableSystematicEncode_eq_zero gf256NibbleEquiv gf256Prim msg
  refine ⟨?_, hzero⟩
  rw [mem_rsSyndromeCode_iff]
  intro i
  rw [← rsNibbleSyndrome_eq_rsSyndrome gf256NibbleEquiv]
  exact hzero i

end CanonicalReedSolomonBridge

end Papers.arxiv_2512_12904
