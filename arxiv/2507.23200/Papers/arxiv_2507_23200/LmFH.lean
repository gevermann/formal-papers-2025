module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fanping Du, "Efficient DFT of Zadoff-Chu
   Sequences using lmFH Pattern", arXiv:2507.23200 (v1), https://arxiv.org/abs/2507.23200.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Cazac.ZadoffChuDft
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Linear Micro-Frequency Hopping Patterns and Visual DFT/IDFT of Zadoff–Chu Sequences

This module formalizes Section 2 (including Subsections 2.1–2.3 and Figures 1–6) and Appendix A of
Fanping Du, *Efficient DFT of Zadoff-Chu Sequences using lmFH Pattern* (`arXiv:2507.23200v1`):

1. **lmFH symbol family (`Eq. 1–7`)**:
   `lmfhSymbol` ($L_s$), `mfhFreqShift` ($F_s'$), `lmfhSymbolShift` ($L_s^{F_s}$), and
   `lmfhSymbolShiftOffset` ($L_s^{F_s, P_o}$), together with the conjugate/slope identification
   $L_u = Z_u^*$, $L_{-u} = Z_u$ and the lmFH phase-offset representations (`Eq. 4–7`) of the
   Beyme–Leung DFT formula for odd-prime-length Zadoff–Chu sequences.
2. **Visual DFT and IDFT via time–frequency plane reflections (`Sec. 2.1–2.2`, `Fig. 1–4`)**:
   the anti-diagonal reflection `dftFlipMatrix` ($\sigma_x$, $\det = -1$), frequency-axis reflection
   `freqAxisFlipMatrix` ($\det = -1$), and negated reflection `idftFlipMatrix` ($-\sigma_x$,
   $\det = -1$), together with the modular-inverse visualization, exact congruence origins of the
   DFT and IDFT frequency shifts, the unnormalized IDFT formula (`Eq. 9`), the $1 \pmod p$
   shift difference between DFT and IDFT, and concrete checks on $(P, u) = (13, 3)$.
3. **Cyclic time shift and Appendix A (`Sec. 2.3`, `Fig. 5–6`, `Eq. 10`, `App. A`)**:
   shifted DFT (`Eq. 10`), Popović's identity (`L265`), the repaired modulo-$2p$ derivation to
   `Eq. 10`, and a counterexample showing that the intermediate congruence substitutions in
   `DFT_ZC_lmFH.tex:267–269` introduce a spurious sign at
   $(p, u, u^{-1}, T_s, k) = (3, 2, 2, 0, 1)$.

## Main declarations

* `Papers.arxiv_2507_23200.lmfhSymbol`, `Papers.arxiv_2507_23200.lmfhSymbolShift`,
  `Papers.arxiv_2507_23200.lmfhSymbolShiftOffset`: lmFH symbols with optional frequency shift and
  phase offset.
* `Papers.arxiv_2507_23200.lmfhSymbol_neg_eq_zadoffChu`,
  `Papers.arxiv_2507_23200.dft_eq_beymeLeung`, `Papers.arxiv_2507_23200.dft_eq_lmfhSymbolShift`,
  `Papers.arxiv_2507_23200.dft_eq_lmfhSymbolShiftOffset`,
  `Papers.arxiv_2507_23200.dft_eq_lmfhSymbolShiftOffset_neg`: Section 2 identities (`Eq. 1–7`).
* `Papers.arxiv_2507_23200.dftFlipMatrix`, `Papers.arxiv_2507_23200.idftFlipMatrix`,
  `Papers.arxiv_2507_23200.freqAxisFlipMatrix`: $2 \times 2$ time–frequency reflection matrices.
* `Papers.arxiv_2507_23200.visual_dft_first_freq_shift`,
  `Papers.arxiv_2507_23200.visual_idft_first_freq_shift`,
  `Papers.arxiv_2507_23200.dft_idft_freqShift_sub`,
  `Papers.arxiv_2507_23200.unnormInvDFT_eq_idft_zc`: visual DFT/IDFT frequency shifts (`Eq. 8–9`).
* `Papers.arxiv_2507_23200.dft_zadoffChuShift_eq_beymeLeung`,
  `Papers.arxiv_2507_23200.popovic_shifted_dft_eq`,
  `Papers.arxiv_2507_23200.appendixA_step2_counterexample`: `Eq. 10` and Appendix A audit.

## Source correspondence

* `DFT_ZC_lmFH.tex` (`arXiv:2507.23200v1`):
  - `Eq. 1–3`:
    `lmfhSymbol`, `mfhFreqShift`, `lmfhSymbolShift`, `lmfhSymbolShiftOffset`,
    `lmfhSymbol_eq_star_zadoffChu`, `lmfhSymbol_neg_eq_zadoffChu`.
  - `Eq. 4–7`: `dft_eq_beymeLeung`, `dft_eq_lmfhSymbolShift`,
    `dft_eq_lmfhSymbolShiftOffset`, `dft_eq_lmfhSymbolShiftOffset_neg`.
  - `Sec. 2.1`, `Fig. 1–3`, `Eq. 8`: `dftFlipMatrix`, `freqAxisFlipMatrix`,
    `centeredFreq`, `visual_dft_slope_congr`, `visual_dft_first_freq_shift`,
    `visual_dft_obverse_slope_congr`, `dft_eq_dual_zadoffChu`.
  - `Sec. 2.2`, `Fig. 4`, `Eq. 9`: `idftFlipMatrix`,
    `visual_idft_slope_congr`, `visual_idft_first_freq_shift`, `unnormInvDFT_eq_idft_zc`,
    `dft_idft_freqShift_sub`, `unnormInvDFT_eq_star_dft_neg`.
  - `Sec. 2.3`, `Fig. 5–6`, `Eq. 10`, `App. A`:
    `dft_zadoffChuShift_eq_beymeLeung`, `popovic_shifted_dft_eq`, `appendixA_start_eq_eq10`,
    `appendixA_step2_counterexample`.

## Formalization Notes

* Intermediate algebraic lines `DFT_ZC_lmFH.tex:267–269` in Appendix A substitute $u u^{-1} \equiv 1
  \pmod{P}$ directly into an $\exp(i\pi(\cdots)/P)$ exponent whose period is $2P$, not $P$;
  `appendixA_step2_counterexample` proves that at $p = 3$, $u = 2$, $u^{-1} = 2$, $T_s = 0$,
  $k = 1$, those intermediate lines negate the true value (`-F_2(1) ≠ F_2(1)`), whereas the
  starting line `L265` and target `Eq. 10` (`L270`) remain unconditionally valid.
-/

public section

open scoped BigOperators ZMod
open PaperLib

namespace Papers.arxiv_2507_23200

/-! ### Private Helpers -/

section Helpers

private lemma two_mul_sum_range_succ (n : ℕ) :
    2 * ∑ t ∈ Finset.range (n + 1), (t : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_range_succ_mul (s : ℤ) (n : ℕ) :
    2 * ∑ t ∈ Finset.range (n + 1), s * (t : ℤ) = s * (n : ℤ) * ((n : ℤ) + 1) := by
  rw [← Finset.mul_sum, mul_left_comm, two_mul_sum_range_succ]
  ring

end Helpers

/-! ### Section 2: lmFH Symbols and Beyme–Leung Phase Representations (`Eq. 1–7`) -/

section LmfhSymbols

/-- Linear micro-frequency hopping (lmFH) symbol with slope `s` and length `p` (for `p > 0`, where
`k.val ∈ {0, …, p - 1}` and `(p : ℂ) ≠ 0`):
`L_s(k) = exp(i * 2π * (∑_{t=0}^{k.val} s * t) / p)`. -/
noncomputable def lmfhSymbol (p : ℕ) (s : ℤ) (k : ZMod p) : ℂ :=
  Complex.exp
    (2 * Real.pi * Complex.I * ((∑ t ∈ Finset.range (k.val + 1), s * (t : ℤ) : ℤ) : ℂ) /
      (p : ℂ))

/-- Definitional formula for `lmfhSymbol`. -/
theorem lmfhSymbol_def (p : ℕ) (s : ℤ) :
    lmfhSymbol p s = fun k : ZMod p ↦
      Complex.exp
        (2 * Real.pi * Complex.I * ((∑ t ∈ Finset.range (k.val + 1), s * (t : ℤ) : ℤ) : ℂ) /
          (p : ℂ)) := by rfl

/-- Pointwise evaluation formula for `lmfhSymbol`. -/
@[simp, grind =]
theorem lmfhSymbol_apply (p : ℕ) (s : ℤ) (k : ZMod p) :
    lmfhSymbol p s k = Complex.exp
      (2 * Real.pi * Complex.I * ((∑ t ∈ Finset.range (k.val + 1), s * (t : ℤ) : ℤ) : ℂ) /
        (p : ℂ)) := by rfl

/-- Zero-initial-phase frequency shift sequence `F_s'(t) = if t = 0 then 0 else F_s`. -/
def mfhFreqShift (Fs : ℝ) (t : ℕ) : ℝ :=
  if t = 0 then 0 else Fs

/-- Definitional formula for `mfhFreqShift`. -/
theorem mfhFreqShift_def (Fs : ℝ) :
    mfhFreqShift Fs = fun t : ℕ ↦ if t = 0 then 0 else Fs := by rfl

/-- Pointwise evaluation formula for `mfhFreqShift`. -/
theorem mfhFreqShift_apply (Fs : ℝ) (t : ℕ) :
    mfhFreqShift Fs t = if t = 0 then 0 else Fs := by rfl

/-- At `t = 0`, `mfhFreqShift Fs 0 = 0`. -/
@[simp, grind =]
theorem mfhFreqShift_zero (Fs : ℝ) : mfhFreqShift Fs 0 = 0 := by rfl

/-- For nonzero `t`, `mfhFreqShift Fs t = Fs`. -/
@[simp, grind =]
theorem mfhFreqShift_of_ne_zero (Fs : ℝ) {t : ℕ} (ht : t ≠ 0) : mfhFreqShift Fs t = Fs := by
  simp [mfhFreqShift, ht]

/-- Cumulative sum of `mfhFreqShift Fs` over `Finset.range (n + 1)` equals `n * Fs`. -/
theorem sum_range_succ_mfhFreqShift (Fs : ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), mfhFreqShift Fs t = (n : ℝ) * Fs := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, mfhFreqShift_of_ne_zero Fs (Nat.succ_ne_zero m)]
    push_cast
    ring

/-- Frequency-shifted lmFH symbol `L_s^{F_s}(k)` with slope `s` and frequency shift `Fs` (for
positive length `p > 0`). -/
noncomputable def lmfhSymbolShift (p : ℕ) (s : ℤ) (Fs : ℝ) (k : ZMod p) : ℂ :=
  Complex.exp
    (2 * Real.pi * Complex.I *
      ((∑ t ∈ Finset.range (k.val + 1), ((s : ℝ) * (t : ℝ) + mfhFreqShift Fs t) : ℝ) : ℂ) /
      (p : ℂ))

/-- Definitional formula for `lmfhSymbolShift`. -/
theorem lmfhSymbolShift_def (p : ℕ) (s : ℤ) (Fs : ℝ) :
    lmfhSymbolShift p s Fs = fun k : ZMod p ↦
      Complex.exp
        (2 * Real.pi * Complex.I *
          ((∑ t ∈ Finset.range (k.val + 1), ((s : ℝ) * (t : ℝ) + mfhFreqShift Fs t) : ℝ) : ℂ) /
          (p : ℂ)) := by rfl

/-- Pointwise evaluation formula for `lmfhSymbolShift`. -/
@[simp, grind =]
theorem lmfhSymbolShift_apply (p : ℕ) (s : ℤ) (Fs : ℝ) (k : ZMod p) :
    lmfhSymbolShift p s Fs k = Complex.exp
      (2 * Real.pi * Complex.I *
        ((∑ t ∈ Finset.range (k.val + 1), ((s : ℝ) * (t : ℝ) + mfhFreqShift Fs t) : ℝ) : ℂ) /
        (p : ℂ)) := by rfl

/-- Frequency-shifted and phase-offset lmFH symbol `L_s^{F_s, P_o}(k)` with slope `s`, frequency
shift `Fs`, and phase offset `Po` (for positive length `p > 0`). -/
noncomputable def lmfhSymbolShiftOffset (p : ℕ) (s : ℤ) (Fs Po : ℝ)
    (k : ZMod p) : ℂ :=
  Complex.exp
    (Complex.I *
      (2 * Real.pi *
        ((∑ t ∈ Finset.range (k.val + 1), ((s : ℝ) * (t : ℝ) + mfhFreqShift Fs t) : ℝ) : ℂ) /
        (p : ℂ) + (Po : ℂ)))

/-- Definitional formula for `lmfhSymbolShiftOffset`. -/
theorem lmfhSymbolShiftOffset_def (p : ℕ) (s : ℤ) (Fs Po : ℝ) :
    lmfhSymbolShiftOffset p s Fs Po = fun k : ZMod p ↦
      Complex.exp
        (Complex.I *
          (2 * Real.pi *
            ((∑ t ∈ Finset.range (k.val + 1),
              ((s : ℝ) * (t : ℝ) + mfhFreqShift Fs t) : ℝ) : ℂ) / (p : ℂ) + (Po : ℂ))) := by
  rfl

/-- Pointwise evaluation formula for `lmfhSymbolShiftOffset`. -/
@[simp, grind =]
theorem lmfhSymbolShiftOffset_apply (p : ℕ) (s : ℤ) (Fs Po : ℝ) (k : ZMod p) :
    lmfhSymbolShiftOffset p s Fs Po k = Complex.exp
      (Complex.I *
        (2 * Real.pi *
          ((∑ t ∈ Finset.range (k.val + 1), ((s : ℝ) * (t : ℝ) + mfhFreqShift Fs t) : ℝ) : ℂ) /
          (p : ℂ) + (Po : ℂ))) := by rfl

/-- Separation of the constant phase offset factor `exp(i * Po)` from `lmfhSymbolShiftOffset`. -/
theorem lmfhSymbolShiftOffset_eq (p : ℕ) (s : ℤ) (Fs Po : ℝ) (k : ZMod p) :
    lmfhSymbolShiftOffset p s Fs Po k =
      lmfhSymbolShift p s Fs k * Complex.exp (Complex.I * (Po : ℂ)) := by
  rw [lmfhSymbolShiftOffset_apply, lmfhSymbolShift_apply, ← Complex.exp_add]
  congr 1
  ring

/-- Factorization of `lmfhSymbolShift` into `lmfhSymbol` and the linear frequency-shift phase. -/
theorem lmfhSymbolShift_eq_mul_lmfhSymbol (p : ℕ) (s : ℤ) (Fs : ℝ) (k : ZMod p) :
    lmfhSymbolShift p s Fs k =
      lmfhSymbol p s k *
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (Fs : ℂ) / (p : ℂ)) := by
  rw [lmfhSymbolShift_apply, lmfhSymbol_apply, ← Complex.exp_add]
  congr 1
  rw [Finset.sum_add_distrib, sum_range_succ_mfhFreqShift]
  have hsum_cast : ((∑ x ∈ Finset.range (k.val + 1), (s : ℝ) * (x : ℝ) : ℝ) : ℂ) =
      ((∑ x ∈ Finset.range (k.val + 1), s * (x : ℤ) : ℤ) : ℂ) := by
    push_cast
    rfl
  rw [Complex.ofReal_add, hsum_cast]
  push_cast
  ring

/-- For odd length `p`, `lmfhSymbol p u k` equals the conjugate Zadoff–Chu sequence
`star (ZMod.zadoffChu p u 0 k)`. -/
theorem lmfhSymbol_eq_star_zadoffChu {p : ℕ} [NeZero p] (hp : Odd p) (u : ℤ) (k : ZMod p) :
    lmfhSymbol p u k = star (ZMod.zadoffChu p u 0 k) := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp hp
  have hk_cast : ((k.val : ℤ) : ZMod p) = k := by simp
  rw [lmfhSymbol_apply, ZMod.star_zadoffChu]
  conv_rhs => rw [← hk_cast, ZMod.zadoffChu_intCast_eq_exp]
  rw [hp_odd]
  congr 1
  have h2sum : (2 : ℂ) * ((∑ t ∈ Finset.range (k.val + 1), u * (t : ℤ) : ℤ) : ℂ) =
      (u : ℂ) * (k.val : ℂ) * ((k.val : ℂ) + 1) := by
    have hz := sum_range_succ_mul u k.val
    have hc : ((2 * ∑ t ∈ Finset.range (k.val + 1), u * (t : ℤ) : ℤ) : ℂ) =
        ((u * (k.val : ℤ) * ((k.val : ℤ) + 1) : ℤ) : ℂ) := congrArg Int.cast hz
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_one] using hc
  have hsum : ((∑ t ∈ Finset.range (k.val + 1), u * (t : ℤ) : ℤ) : ℂ) =
      (u : ℂ) * (k.val : ℂ) * ((k.val : ℂ) + 1) / 2 := by
    rw [← h2sum]
    ring
  rw [hsum]
  push_cast
  ring

/-- For odd length `p`, `lmfhSymbol p (-u) k` equals `ZMod.zadoffChu p u 0 k`. -/
theorem lmfhSymbol_neg_eq_zadoffChu {p : ℕ} [NeZero p] (hp : Odd p) (u : ℤ) (k : ZMod p) :
    lmfhSymbol p (-u) k = ZMod.zadoffChu p u 0 k := by
  rw [lmfhSymbol_eq_star_zadoffChu hp (-u) k, ZMod.star_zadoffChu, neg_neg]

/-- Beyme–Leung DFT formula for an odd prime `p` and modular inverse `u * iu ≡ 1 [ZMOD p]`. -/
theorem dft_eq_beymeLeung {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (k : ZMod p) :
    𝓕 (ZMod.zadoffChu p u 0) k =
      star (ZMod.zadoffChu p iu 0 k) *
        ZMod.stdAddChar (((((p + 1 : ℤ) / 2 : ℤ) * (1 - iu) : ℤ) : ZMod p) * k) *
        𝓕 (ZMod.zadoffChu p u 0) 0 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  exact ZMod.dft_zadoffChu_odd hp_odd hinv k

/-- Shifted lmFH symbol representation of the Zadoff–Chu DFT for an odd prime `p`. -/
theorem dft_eq_lmfhSymbolShift {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (k : ZMod p) :
    𝓕 (ZMod.zadoffChu p u 0) k =
      lmfhSymbolShift p iu ((((p + 1 : ℤ) / 2 : ℤ) * (1 - iu) : ℤ) : ℝ) k *
        𝓕 (ZMod.zadoffChu p u 0) 0 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  rw [dft_eq_beymeLeung hp2 hinv k, lmfhSymbolShift_eq_mul_lmfhSymbol,
    lmfhSymbol_eq_star_zadoffChu hp_odd iu k]
  have hk_cast : ((k.val : ℤ) : ZMod p) = k := by simp
  have hchar :
      ZMod.stdAddChar (((((p + 1 : ℤ) / 2 : ℤ) * (1 - iu) : ℤ) : ZMod p) * k) =
        Complex.exp
          (2 * Real.pi * Complex.I * (k.val : ℂ) *
            (((((p + 1 : ℤ) / 2 : ℤ) * (1 - iu) : ℤ) : ℝ) : ℂ) / (p : ℂ)) := by
    nth_rw 1 [← hk_cast]
    rw [← Int.cast_mul, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [hchar]

/-- Polar phase-offset lmFH representation of the Zadoff–Chu DFT for an odd prime `p`, using
`Complex.arg` as the zero-frequency phase angle $\angle F_u(0)$. -/
theorem dft_eq_lmfhSymbolShiftOffset {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (k : ZMod p) :
    𝓕 (ZMod.zadoffChu p u 0) k =
      lmfhSymbolShiftOffset p iu ((((p + 1 : ℤ) / 2 : ℤ) * (1 - iu) : ℤ) : ℝ)
        (Complex.arg (𝓕 (ZMod.zadoffChu p u 0) 0)) k *
        (‖𝓕 (ZMod.zadoffChu p u 0) 0‖ : ℂ) := by
  rw [dft_eq_lmfhSymbolShift hp2 hinv k, lmfhSymbolShiftOffset_eq]
  have hpol : 𝓕 (ZMod.zadoffChu p u 0) 0 =
      (‖𝓕 (ZMod.zadoffChu p u 0) 0‖ : ℂ) *
        Complex.exp ((Complex.arg (𝓕 (ZMod.zadoffChu p u 0) 0) : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (𝓕 (ZMod.zadoffChu p u 0) 0)).symm
  conv_lhs => rw [hpol]
  rw [mul_comm (Complex.arg (𝓕 (ZMod.zadoffChu p u 0) 0) : ℂ) Complex.I]
  ring

/-- Negated-exponent lmFH representation of the Zadoff–Chu DFT for an odd prime `p`. -/
theorem dft_eq_lmfhSymbolShiftOffset_neg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (k : ZMod p) :
    𝓕 (ZMod.zadoffChu p u 0) k =
      Complex.exp (-Complex.I *
        (2 * Real.pi *
          ((∑ t ∈ Finset.range (k.val + 1),
            (((-iu : ℤ) : ℝ) * (t : ℝ) +
              mfhFreqShift ((((p + 1 : ℤ) / 2 : ℤ) * (iu - 1) : ℤ) : ℝ) t) : ℝ) : ℂ) /
          (p : ℂ) -
          (Complex.arg (𝓕 (ZMod.zadoffChu p u 0) 0) : ℂ))) *
        (‖𝓕 (ZMod.zadoffChu p u 0) 0‖ : ℂ) := by
  rw [dft_eq_lmfhSymbolShiftOffset hp2 hinv k, lmfhSymbolShiftOffset_apply]
  congr 2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_range_succ_mfhFreqShift,
    sum_range_succ_mfhFreqShift]
  have hneg : ∑ x ∈ Finset.range (k.val + 1), ((-iu : ℤ) : ℝ) * (x : ℝ) =
      -∑ x ∈ Finset.range (k.val + 1), (iu : ℝ) * (x : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    push_cast
    ring
  rw [hneg]
  push_cast
  ring

end LmfhSymbols

/-! ### Subsections 2.1–2.2: Visual DFT and IDFT via Time–Frequency Plane Reflections -/

section VisualDftIdft

/-- Anti-diagonal reflection matrix $\sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$
representing the time–frequency reflection across $f = t$. -/
def dftFlipMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

/-- Negated anti-diagonal reflection matrix $-\sigma_x = \begin{pmatrix} 0 & -1 \\ -1 & 0
\end{pmatrix}$ representing the time–frequency reflection across $f = -t$. -/
def idftFlipMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  -dftFlipMatrix

/-- Reflection matrix $\begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$ flipping across the
vertical frequency axis $t = 0$. -/
def freqAxisFlipMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then -1 else 1) else 0

/-- Centered modular residue in `[-(p-1)/2, (p-1)/2]` for visual lmFH frequency coordinates. -/
def centeredFreq (p : ℕ) (f : ℤ) : ℤ :=
  (f + (p - 1 : ℤ) / 2) % (p : ℤ) - (p - 1 : ℤ) / 2

/-- Definitional formula for `centeredFreq`. -/
theorem centeredFreq_def (p : ℕ) (f : ℤ) :
    centeredFreq p f = (f + (p - 1 : ℤ) / 2) % (p : ℤ) - (p - 1 : ℤ) / 2 := by rfl

/-- For odd `p`, `centeredFreq p f` is congruent to `f` modulo `p` and lies in
`[-(p-1)/2, (p-1)/2]`. -/
theorem centeredFreq_modEq_and_bounds {p : ℕ} (hp : Odd p) (f : ℤ) :
    centeredFreq p f ≡ f [ZMOD (p : ℤ)] ∧
      -((p - 1 : ℤ) / 2) ≤ centeredFreq p f ∧ centeredFreq p f ≤ (p - 1 : ℤ) / 2 := by
  obtain ⟨k, rfl⟩ := hp
  have hp_pos : (0 : ℤ) < (2 * k + 1 : ℕ) := by omega
  have hmod_nn : 0 ≤ (f + ((2 * k + 1 : ℕ) - 1 : ℤ) / 2) % ((2 * k + 1 : ℕ) : ℤ) :=
    Int.emod_nonneg _ hp_pos.ne'
  have hmod_lt : (f + ((2 * k + 1 : ℕ) - 1 : ℤ) / 2) % ((2 * k + 1 : ℕ) : ℤ) <
      ((2 * k + 1 : ℕ) : ℤ) :=
    Int.emod_lt_of_pos _ hp_pos
  have hcongr : centeredFreq (2 * k + 1) f ≡ f [ZMOD ((2 * k + 1 : ℕ) : ℤ)] := by
    rw [centeredFreq_def, Int.modEq_iff_dvd]
    refine ⟨(f + ((2 * k + 1 : ℕ) - 1 : ℤ) / 2) / ((2 * k + 1 : ℕ) : ℤ), ?_⟩
    have hdiv := Int.emod_add_mul_ediv (f + ((2 * k + 1 : ℕ) - 1 : ℤ) / 2) ((2 * k + 1 : ℕ) : ℤ)
    linarith
  refine ⟨hcongr, ?_, ?_⟩
  · rw [centeredFreq_def]; omega
  · rw [centeredFreq_def]; omega

/-- Determinant of `dftFlipMatrix` ($\sigma_x$) is `-1`, reversing orientation. -/
@[simp]
theorem det_dftFlipMatrix : dftFlipMatrix.det = -1 := by
  rw [Matrix.det_fin_two]
  simp [dftFlipMatrix]

/-- Action of `dftFlipMatrix` swaps coordinates `(t, f) ↦ (f, t)`. -/
@[simp]
theorem dftFlipMatrix_mulVec (t f : ℤ) : dftFlipMatrix.mulVec ![t, f] = ![f, t] := by
  ext i
  fin_cases i <;> simp [dftFlipMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `dftFlipMatrix` is an involution: `dftFlipMatrix * dftFlipMatrix = 1`. -/
@[simp]
theorem dftFlipMatrix_sq : dftFlipMatrix * dftFlipMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dftFlipMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Determinant of `idftFlipMatrix` ($-\sigma_x$) is `-1`, reversing orientation. -/
@[simp]
theorem det_idftFlipMatrix : idftFlipMatrix.det = -1 := by
  rw [idftFlipMatrix, Matrix.det_neg, Fintype.card_fin]
  simp [det_dftFlipMatrix]

/-- Action of `idftFlipMatrix` negates and swaps `(t, f) ↦ (-f, -t)`. -/
@[simp]
theorem idftFlipMatrix_mulVec (t f : ℤ) : idftFlipMatrix.mulVec ![t, f] = ![-f, -t] := by
  rw [idftFlipMatrix, Matrix.neg_mulVec, dftFlipMatrix_mulVec]
  ext i
  fin_cases i <;> simp

/-- Determinant of `freqAxisFlipMatrix` is `-1`, restoring orientation after a second flip. -/
@[simp]
theorem det_freqAxisFlipMatrix : freqAxisFlipMatrix.det = -1 := by
  rw [Matrix.det_fin_two]
  simp [freqAxisFlipMatrix]

/-- Action of `freqAxisFlipMatrix` negates time while fixing frequency `(t, f) ↦ (-t, f)`. -/
@[simp]
theorem freqAxisFlipMatrix_mulVec (t f : ℤ) :
    freqAxisFlipMatrix.mulVec ![t, f] = ![-t, f] := by
  ext i
  fin_cases i <;> simp [freqAxisFlipMatrix, Matrix.mulVec, dotProduct]

/-- Visual slope inversion and modular-inverse relation under `dftFlipMatrix`:
flipping `(t, -u * t)` across `f = t` sends it to `(t', f') = (-u * t, t)`, which satisfies
`f' ≡ -iu * t' [ZMOD p]`; in particular, `t' ≡ 1 [ZMOD p]` forces `-f' ≡ iu [ZMOD p]`. -/
theorem visual_dft_slope_congr {p : ℕ} {u iu : ℤ} (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (t : ℤ) :
    let q := dftFlipMatrix.mulVec ![t, -u * t]
    q 1 ≡ -iu * q 0 [ZMOD (p : ℤ)] ∧
      (q 0 ≡ 1 [ZMOD (p : ℤ)] → -(q 1) ≡ iu [ZMOD (p : ℤ)]) := by
  dsimp only
  rw [dftFlipMatrix_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hslope : t ≡ -iu * (-u * t) [ZMOD (p : ℤ)] := by
    have hmul : u * iu * t ≡ 1 * t [ZMOD (p : ℤ)] := hinv.mul_right t
    rw [one_mul] at hmul
    simpa [mul_comm, mul_left_comm, mul_assoc, neg_mul_neg] using hmul.symm
  refine ⟨hslope, fun hq0 ↦ ?_⟩
  have h1 : iu * (-u * t) ≡ iu * 1 [ZMOD (p : ℤ)] := hq0.mul_left iu
  rw [mul_one] at h1
  have h2 : (-u * t) * iu ≡ -t [ZMOD (p : ℤ)] := by
    have ht := hinv.mul_right (-t)
    simpa [mul_comm, mul_left_comm, mul_assoc, neg_mul] using ht
  have h2' : iu * (-u * t) ≡ -t [ZMOD (p : ℤ)] := by
    simpa [mul_comm] using h2
  exact h2'.symm.trans h1

/-- Congruence origin of the DFT frequency shift `F_s`: for odd `p`, the time coordinate
`t₀ = ((p - 1)/2) * u⁻¹` satisfies `t₀ * (-u) ≡ -(p - 1)/2 [ZMOD p]` and yields
`F_s = t₀ - (p - 1)/2 ≡ ((p + 1)/2) * (1 - u⁻¹) [ZMOD p]`. -/
theorem visual_dft_first_freq_shift {p : ℕ} (hp : Odd p) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) :
    let t₀ : ℤ := ((p - 1 : ℤ) / 2) * iu
    t₀ * (-u) ≡ -((p - 1 : ℤ) / 2) [ZMOD (p : ℤ)] ∧
      t₀ - (p - 1 : ℤ) / 2 ≡ ((p + 1 : ℤ) / 2) * (1 - iu) [ZMOD (p : ℤ)] := by
  intro t₀
  obtain ⟨k, rfl⟩ := hp
  have hk1 : ((2 * k + 1 : ℕ) - 1 : ℤ) / 2 = (k : ℤ) := by omega
  have hk2 : ((2 * k + 1 : ℕ) + 1 : ℤ) / 2 = (k : ℤ) + 1 := by omega
  have hp_eq : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by omega
  dsimp only [t₀]
  rw [hk1, hk2]
  constructor
  · have ht : (k : ℤ) * iu * (-u) = (u * iu) * (-(k : ℤ)) := by ring
    rw [ht]
    have hmul := hinv.mul_right (-(k : ℤ))
    rwa [one_mul] at hmul
  · rw [Int.modEq_iff_dvd]
    refine ⟨1 - iu, ?_⟩
    rw [hp_eq]
    ring

/-- Second visual flip across the frequency axis: `freqAxisFlipMatrix` reverses the slope from
`-iu` to `iu` while leaving the vertical axis (`t = 0`) fixed. -/
theorem visual_dft_obverse_slope_congr {p : ℕ} (iu t f : ℤ) (hf : f ≡ -iu * t [ZMOD (p : ℤ)]) :
    let q := freqAxisFlipMatrix.mulVec ![t, f]
    q 1 ≡ iu * q 0 [ZMOD (p : ℤ)] ∧ (t = 0 → q 0 = 0 ∧ q 1 = f) := by
  intro q
  have hq0 : q 0 = -t := by simp [q]
  have hq1 : q 1 = f := by simp [q]
  rw [hq0, hq1]
  refine ⟨?_, fun ht ↦ ⟨by omega, rfl⟩⟩
  simpa [mul_neg, neg_mul] using hf

/-- Dual Zadoff–Chu form of the DFT after flipping across the frequency axis. -/
theorem dft_eq_dual_zadoffChu {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (k : ZMod p) :
    𝓕 (ZMod.zadoffChu p u 0) k =
      ZMod.zadoffChu p (-iu) 0 k *
        ZMod.stdAddChar (((((p + 1 : ℤ) / 2 : ℤ) * (1 - iu) : ℤ) : ZMod p) * k) *
        𝓕 (ZMod.zadoffChu p u 0) 0 := by
  rw [dft_eq_beymeLeung hp2 hinv k, ZMod.star_zadoffChu]

/-- Visual IDFT slope invariance under `idftFlipMatrix` ($-\sigma_x$):
mapping `(t, -u * t)` to `(-f, -t) = (u * t, -t)` retains slope `-u⁻¹`. -/
theorem visual_idft_slope_congr {p : ℕ} {u iu : ℤ} (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (t : ℤ) :
    let q := idftFlipMatrix.mulVec ![t, -u * t]
    q 1 ≡ -iu * q 0 [ZMOD (p : ℤ)] := by
  dsimp only
  rw [idftFlipMatrix_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hmul := hinv.mul_right (-t)
  simpa [mul_comm, mul_left_comm, mul_assoc, neg_mul] using hmul.symm

/-- Congruence origin of the IDFT frequency shift: for odd `p`, the time coordinate
`t₁ = ((p + 1)/2) * u⁻¹` satisfies `t₁ * (-u) ≡ (p - 1)/2 [ZMOD p]` and gives
`-(t₁ - (p - 1)/2) ≡ ((p - 1)/2) * (u⁻¹ + 1) [ZMOD p]`. -/
theorem visual_idft_first_freq_shift {p : ℕ} (hp : Odd p) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) :
    let t₁ : ℤ := ((p + 1 : ℤ) / 2) * iu
    t₁ * (-u) ≡ (p - 1 : ℤ) / 2 [ZMOD (p : ℤ)] ∧
      -(t₁ - (p - 1 : ℤ) / 2) ≡ ((p - 1 : ℤ) / 2) * (iu + 1) [ZMOD (p : ℤ)] := by
  intro t₁
  obtain ⟨k, rfl⟩ := hp
  have hk1 : ((2 * k + 1 : ℕ) - 1 : ℤ) / 2 = (k : ℤ) := by omega
  have hk2 : ((2 * k + 1 : ℕ) + 1 : ℤ) / 2 = (k : ℤ) + 1 := by omega
  have hp_eq : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by omega
  dsimp only [t₁]
  rw [hk1, hk2]
  constructor
  · have hdiff : (k : ℤ) - ((k : ℤ) + 1) * iu * (-u) =
        (u * iu - 1) * ((k : ℤ) + 1) + (2 * (k : ℤ) + 1) := by ring
    rw [Int.modEq_iff_dvd, hdiff]
    rcases hinv.symm.dvd with ⟨m, hm⟩
    have hu_iu : u * iu - 1 = (2 * (k : ℤ) + 1) * m := by rwa [hp_eq] at hm
    rw [hu_iu, hp_eq]
    exact ⟨m * ((k : ℤ) + 1) + 1, by ring⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨iu, ?_⟩
    rw [hp_eq]
    ring

/-- Unnormalized IDFT formula for Zadoff–Chu sequences of odd prime length `p`. -/
theorem unnormInvDFT_eq_idft_zc {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (k : ZMod p) :
    ZMod.unnormInvDFT (ZMod.zadoffChu p u 0) k =
      star (ZMod.zadoffChu p iu 0 k) *
        ZMod.stdAddChar (((((p - 1 : ℤ) / 2 : ℤ) * (iu + 1) : ℤ) : ZMod p) * k) *
        𝓕 (ZMod.zadoffChu p u 0) 0 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  exact ZMod.unnormInvDFT_zadoffChu_odd hp_odd hinv k

/-- Conjugation-duality derivation of the unnormalized IDFT:
`unnormInvDFT Z_u k = star (𝓕 Z_{-u} k)`. -/
theorem unnormInvDFT_eq_star_dft_neg (p : ℕ) [NeZero p] (u : ℤ) (k : ZMod p) :
    ZMod.unnormInvDFT (ZMod.zadoffChu p u 0) k = star (𝓕 (ZMod.zadoffChu p (-u) 0) k) := by
  rw [ZMod.unnormInvDFT_eq_star_dft_star]
  have hfun : (fun j : ZMod p ↦ star (ZMod.zadoffChu p u 0 j)) = ZMod.zadoffChu p (-u) 0 := by
    ext j
    exact ZMod.star_zadoffChu p u 0 j
  rw [hfun]

/-- Difference between the DFT and IDFT frequency shifts:
`((p + 1)/2) * (1 - iu) - ((p - 1)/2) * (iu + 1) ≡ 1 [ZMOD p]`. -/
theorem dft_idft_freqShift_sub {p : ℕ} (hp : Odd p) (iu : ℤ) :
    ((p + 1 : ℤ) / 2) * (1 - iu) - ((p - 1 : ℤ) / 2) * (iu + 1) ≡ 1 [ZMOD (p : ℤ)] := by
  obtain ⟨k, rfl⟩ := hp
  have hk1 : ((2 * k + 1 : ℕ) - 1 : ℤ) / 2 = (k : ℤ) := by omega
  have hk2 : ((2 * k + 1 : ℕ) + 1 : ℤ) / 2 = (k : ℤ) + 1 := by omega
  have hp_eq : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by omega
  rw [hk1, hk2, Int.modEq_iff_dvd]
  refine ⟨iu, ?_⟩
  rw [hp_eq]
  ring

/-- Concrete non-degenerate visualization check on `(P, u) = (13, 3)`:
`centeredFreq 13 (-3 * 2) = -6`, `centeredFreq 13 (-3 * 11) = 6`, DFT frequency shift
`9 ≡ -4 (mod 13)`, IDFT frequency shift `8 ≡ -5 (mod 13)`, and `9 - 8 = 1`. -/
theorem example_p13_u3_visual :
    Nat.Prime 13 ∧
      3 * 9 ≡ 1 [ZMOD 13] ∧
      centeredFreq 13 (-3 * 2) = -6 ∧
      centeredFreq 13 (-3 * 11) = 6 ∧
      (((13 + 1 : ℤ) / 2) * (1 - 9)) % 13 = 9 ∧
      (((13 - 1 : ℤ) / 2) * (9 + 1)) % 13 = 8 ∧
      (9 : ℤ) - 8 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩

end VisualDftIdft

/-! ### Subsection 2.3 and Appendix A: Cyclic Time Shift (`Eq. 10`) and Erratum Audit -/

section CyclicShiftAndAppendixA

/-- Beyme–Leung DFT of a cyclically time-shifted Zadoff–Chu sequence of odd prime length `p`. -/
theorem dft_zadoffChuShift_eq_beymeLeung {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (Ts : ℤ) (k : ZMod p) :
    𝓕 (fun j : ZMod p ↦ ZMod.zadoffChu p u 0 (j + (Ts : ZMod p))) k =
      ZMod.zadoffChu p (-iu) 0 k *
        ZMod.stdAddChar (((((p + 1 : ℤ) / 2 : ℤ) * (1 - iu) + Ts : ℤ) : ZMod p) * k) *
        𝓕 (ZMod.zadoffChu p u 0) 0 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  exact ZMod.dft_zadoffChu_shift_odd hp_odd hinv Ts k

/-- Popović's shifted-DFT identity for odd length `p`:
`𝓕 (fun j ↦ Z_u(j + Ts)) k = Z_u^*(iu * k + Ts) * Z_u(Ts) * F_u(0)`. -/
theorem popovic_shifted_dft_eq {p : ℕ} [NeZero p] (hp : Odd p) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (Ts : ℤ) (k : ZMod p) :
    𝓕 (fun j : ZMod p ↦ ZMod.zadoffChu p u 0 (j + (Ts : ZMod p))) k =
      star (ZMod.zadoffChu p u 0 ((iu : ZMod p) * k + (Ts : ZMod p))) *
        ZMod.zadoffChu p u 0 (Ts : ZMod p) *
        𝓕 (ZMod.zadoffChu p u 0) 0 := by
  have hk_cast : ((k.val : ℤ) : ZMod p) = k := by simp
  rw [ZMod.dft_zadoffChu_shift_odd hp hinv Ts k]
  congr 1
  have hiu_k : (iu : ZMod p) * k + (Ts : ZMod p) = ((iu * (k.val : ℤ) + Ts : ℤ) : ZMod p) := by
    nth_rw 1 [← hk_cast]
    push_cast
    rfl
  have hchar :
      ZMod.stdAddChar (((((p + 1 : ℤ) / 2 : ℤ) * (1 - iu) + Ts : ℤ) : ZMod p) * k) =
        ZMod.twiddle p (-(((p + 1 : ℤ) / 2 * (1 - iu) + Ts) * (k.val : ℤ))) := by
    nth_rw 1 [← hk_cast]
    rw [← Int.cast_mul, ← ZMod.twiddle_neg_eq_stdAddChar]
  have hzc_lhs : ZMod.zadoffChu p (-iu) 0 k =
      ZMod.twiddleHalf p ((-iu) * ((k.val : ℤ) + (p % 2 : ℕ) + 2 * 0) * (k.val : ℤ)) := by
    nth_rw 1 [← hk_cast]
    exact ZMod.zadoffChu_intCast p (-iu) 0 (k.val : ℤ)
  rw [hiu_k, hchar, hzc_lhs, ZMod.star_zadoffChu, ZMod.zadoffChu_intCast, ZMod.zadoffChu_intCast]
  rw [← ZMod.twiddleHalf_two_mul, ← ZMod.twiddleHalf_add, ← ZMod.twiddleHalf_add]
  refine ZMod.twiddleHalf_congr_mod ?_
  have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hp
  obtain ⟨n0, hn0⟩ := hp
  have hp_eq : (p : ℤ) = 2 * (n0 : ℤ) + 1 := by omega
  have hhalf : (p + 1 : ℤ) / 2 = (n0 : ℤ) + 1 := by omega
  rcases hinv.symm.dvd with ⟨m, hm⟩
  have hu_iu : u * iu = 1 + (p : ℤ) * m := by linarith
  let K : ℤ := (k.val : ℤ)
  have hdiff :
      ((-u) * ((iu * K + Ts) + 1) * (iu * K + Ts) + u * (Ts + 1) * Ts) -
        ((-iu) * (K + 1) * K + 2 * (-(((p + 1 : ℤ) / 2 * (1 - iu) + Ts) * K))) =
      -(p : ℤ) * (K * (m * (iu * K + 2 * Ts + 1) + (iu - 1))) := by
    rw [hhalf, hp_eq]
    calc ((-u) * ((iu * K + Ts) + 1) * (iu * K + Ts) + u * (Ts + 1) * Ts) -
          ((-iu) * (K + 1) * K + 2 * (-((((n0 : ℤ) + 1) * (1 - iu) + Ts) * K)))
        = -(u * iu - 1) * K * (iu * K + 2 * Ts + 1) -
            (2 * (n0 : ℤ) + 1) * K * (iu - 1) := by ring
      _ = -((2 * (n0 : ℤ) + 1) * m) * K * (iu * K + 2 * Ts + 1) -
            (2 * (n0 : ℤ) + 1) * K * (iu - 1) := by rw [← hp_eq, hu_iu, add_sub_cancel_left]
      _ = -(2 * (n0 : ℤ) + 1) * (K * (m * (iu * K + 2 * Ts + 1) + (iu - 1))) := by ring
  have heven : (2 : ℤ) ∣ K * (m * (iu * K + 2 * Ts + 1) + (iu - 1)) := by
    rcases Int.even_or_odd K with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨r * (m * (iu * (r + r) + 2 * Ts + 1) + (iu - 1)), ?_⟩
      rw [hr]; ring
    · rcases Int.even_or_odd iu with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · have hm_odd : m % 2 = 1 := by
          have hm' : u * (s + s) - 1 = (2 * (n0 : ℤ) + 1) * m := by rwa [hp_eq] at hm
          have hmul : ((2 * (n0 : ℤ) + 1) * m) % 2 = 1 := by
            rw [← hm']
            have : u * (s + s) - 1 = 2 * (u * s) - 1 := by ring
            omega
          rw [Int.mul_emod, (by omega : (2 * (n0 : ℤ) + 1) % 2 = 1), one_mul] at hmul
          exact Int.emod_emod m 2 ▸ hmul
        obtain ⟨qm, hqm⟩ : ∃ qm, m = 2 * qm + 1 := ⟨m / 2, by omega⟩
        refine ⟨(2 * r + 1) * ((2 * qm + 1) * (s * (2 * r + 1) + Ts) + qm + s), ?_⟩
        rw [hr, hqm]; ring
      · refine ⟨(2 * r + 1) * (m * ((2 * s + 1) * r + s + Ts + 1) + s), ?_⟩
        rw [hr]; ring
  have hclean_l :
      (-iu) * (K + (p % 2 : ℕ) + 2 * 0) * K +
          2 * (-(((p + 1 : ℤ) / 2 * (1 - iu) + Ts) * K)) =
        (-iu) * (K + (p % 2 : ℕ)) * K +
          2 * (-(((p + 1 : ℤ) / 2 * (1 - iu) + Ts) * K)) := by ring
  have hclean_r :
      (-u) * (iu * K + Ts + (p % 2 : ℕ) + 2 * 0) * (iu * K + Ts) +
          u * (Ts + (p % 2 : ℕ) + 2 * 0) * Ts =
        (-u) * ((iu * K + Ts) + (p % 2 : ℕ)) * (iu * K + Ts) +
          u * (Ts + (p % 2 : ℕ)) * Ts := by ring
  change (-iu) * (K + (p % 2 : ℕ) + 2 * 0) * K +
        2 * (-(((p + 1 : ℤ) / 2 * (1 - iu) + Ts) * K)) ≡
      (-u) * (iu * K + Ts + (p % 2 : ℕ) + 2 * 0) * (iu * K + Ts) +
        u * (Ts + (p % 2 : ℕ) + 2 * 0) * Ts [ZMOD 2 * (p : ℤ)]
  rw [hclean_l, hclean_r, hmod2, Nat.cast_one, Int.modEq_iff_dvd, hdiff]
  rcases heven with ⟨q, hq⟩
  exact ⟨-q, by rw [hq]; ring⟩

/-- Modulo-`2p` algebraic equivalence linking Popović's shifted-DFT formula directly to the dual
Zadoff–Chu formula when `Odd p` and `u * iu ≡ 1 [ZMOD p]`. -/
theorem appendixA_start_eq_eq10 {p : ℕ} [NeZero p] (hp : Odd p) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (Ts : ℤ) (k : ZMod p) :
    star (ZMod.zadoffChu p u 0 ((iu : ZMod p) * k + (Ts : ZMod p))) *
        ZMod.zadoffChu p u 0 (Ts : ZMod p) *
        𝓕 (ZMod.zadoffChu p u 0) 0 =
      ZMod.zadoffChu p (-iu) 0 k *
        ZMod.stdAddChar (((((p + 1 : ℤ) / 2 : ℤ) * (1 - iu) + Ts : ℤ) : ZMod p) * k) *
        𝓕 (ZMod.zadoffChu p u 0) 0 := by
  rw [← popovic_shifted_dft_eq hp hinv Ts k, ZMod.dft_zadoffChu_shift_odd hp hinv Ts k]

/-- Counterexample showing that substituting `u * iu ≡ 1 (mod p)` directly inside an
`exp(π * i * (⋯) / p)` numerator (whose period is `2p`, not `p`) negates the value at
`p = 3`, `u = 2`, `iu = 2` (`1 ≤ iu < p`, `u * iu ≡ 1 [ZMOD 3]`), `Ts = 0`, `k = 1`, while the
initial Popović expression and final dual-sequence formula both equal `F_2(1) ≠ 0`. -/
theorem appendixA_step2_counterexample :
    let p : ℕ := 3
    let u : ℤ := 2
    let iu : ℤ := 2
    let Ts : ℤ := 0
    let k : ℤ := 1
    let F0 : ℂ := 𝓕 (ZMod.zadoffChu p u 0) (0 : ZMod p)
    let exprStart : ℂ :=
      Complex.exp (Real.pi * Complex.I * (u : ℂ) * ((iu * k + Ts : ℤ) : ℂ) *
          ((iu * k + Ts + 1 : ℤ) : ℂ) / (p : ℂ)) *
        Complex.exp (-Real.pi * Complex.I * (u : ℂ) * (Ts : ℂ) * ((Ts + 1 : ℤ) : ℂ) / (p : ℂ)) *
        F0
    let exprMid1 : ℂ :=
      Complex.exp (Real.pi * Complex.I *
          (((k + u * Ts) * (iu * k + Ts + 1) - u * (Ts ^ 2 + Ts) : ℤ) : ℂ) / (p : ℂ)) * F0
    let exprMid2 : ℂ :=
      Complex.exp (Real.pi * Complex.I *
          ((iu * k ^ 2 + k * (Ts + 1) + k * Ts : ℤ) : ℂ) / (p : ℂ)) * F0
    let exprMid3 : ℂ :=
      Complex.exp (Real.pi * Complex.I *
          ((iu * k ^ 2 + 2 * k * Ts + k + iu * k - iu * k : ℤ) : ℂ) / (p : ℂ)) * F0
    let exprEnd : ℂ :=
      Complex.exp (Real.pi * Complex.I * (iu : ℂ) * ((k * (k + 1) : ℤ) : ℂ) / (p : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((p + 1 : ℤ) / 2 : ℤ) * (1 - iu) + Ts : ℤ) : ℂ) * (k : ℂ) / (p : ℂ)) * F0
    Nat.Prime p ∧ p ≠ 2 ∧ 1 ≤ u ∧ u < p ∧ 1 ≤ iu ∧ iu < p ∧
      u * iu ≡ 1 [ZMOD (p : ℤ)] ∧ F0 ≠ 0 ∧
      exprStart = exprEnd ∧
      exprMid1 = -exprStart ∧
      exprMid2 = exprMid1 ∧
      exprMid3 = exprMid1 ∧
      exprMid1 ≠ exprStart ∧
      exprMid2 ≠ exprStart ∧
      exprMid3 ≠ exprStart := by
  intro p u iu Ts k F0 exprStart exprMid1 exprMid2 exprMid3 exprEnd
  have hnorm : ‖F0‖ = Real.sqrt (3 : ℕ) :=
    ZMod.norm_dft_zadoffChu_zero_odd (by decide : Odd 3) (by decide : Int.gcd 2 3 = 1)
  have hF0_ne : F0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    have hpos : (0 : ℝ) < Real.sqrt (3 : ℕ) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hStart : exprStart = F0 := by
    have h1 : Complex.exp (Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (((2 * 1 + 0 : ℤ) : ℤ) : ℂ) *
        (((2 * 1 + 0 + 1 : ℤ) : ℤ) : ℂ) / ((3 : ℕ) : ℂ)) = 1 := by
      have hexp : Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (((2 * 1 + 0 : ℤ) : ℤ) : ℂ) *
          (((2 * 1 + 0 + 1 : ℤ) : ℤ) : ℂ) / ((3 : ℕ) : ℂ) =
          ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    have h2 : Complex.exp (-Real.pi * Complex.I * ((2 : ℤ) : ℂ) * ((0 : ℤ) : ℂ) *
        (((0 + 1 : ℤ) : ℤ) : ℂ) / ((3 : ℕ) : ℂ)) = 1 := by
      simp
    dsimp only [exprStart, p, u, iu, Ts, k]
    rw [h1, h2, one_mul, one_mul]
  have hMid1 : exprMid1 = -F0 := by
    have h1 : Complex.exp (Real.pi * Complex.I *
        ((((1 + 2 * 0) * (2 * 1 + 0 + 1) - 2 * (0 ^ 2 + 0) : ℤ) : ℤ) : ℂ) / ((3 : ℕ) : ℂ)) =
        -1 := by
      have hexp : Real.pi * Complex.I *
          ((((1 + 2 * 0) * (2 * 1 + 0 + 1) - 2 * (0 ^ 2 + 0) : ℤ) : ℤ) : ℂ) / ((3 : ℕ) : ℂ) =
          Real.pi * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.exp_pi_mul_I]
    dsimp only [exprMid1, p, u, iu, Ts, k]
    rw [h1, neg_one_mul]
  have hMid2 : exprMid2 = exprMid1 := by
    dsimp only [exprMid2, exprMid1, p, u, iu, Ts, k]
    norm_num
  have hMid3 : exprMid3 = exprMid1 := by
    dsimp only [exprMid3, exprMid1, p, u, iu, Ts, k]
    norm_num
  have hEnd : exprEnd = F0 := by
    have hdiv : ((3 : ℕ) + 1 : ℤ) / 2 = 2 := by decide
    have hexp :
        Real.pi * Complex.I * ((2 : ℤ) : ℂ) * (((1 * (1 + 1) : ℤ) : ℤ) : ℂ) / ((3 : ℕ) : ℂ) +
          2 * Real.pi * Complex.I *
            (((((3 : ℕ) + 1 : ℤ) / 2 : ℤ) * (1 - 2) + 0 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) /
            ((3 : ℕ) : ℂ) = 0 := by
      rw [hdiv]
      push_cast
      ring
    dsimp only [exprEnd, p, u, iu, Ts, k]
    rw [← Complex.exp_add, hexp, Complex.exp_zero, one_mul]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, hF0_ne,
    ?_, ?_, hMid2, hMid3, ?_, ?_, ?_⟩
  · rw [hStart, hEnd]
  · rw [hMid1, hStart]
  · rw [hMid1, hStart]; exact neg_ne_self.mpr hF0_ne
  · rw [hMid2, hMid1, hStart]; exact neg_ne_self.mpr hF0_ne
  · rw [hMid3, hMid1, hStart]; exact neg_ne_self.mpr hF0_ne

end CyclicShiftAndAppendixA

end Papers.arxiv_2507_23200
