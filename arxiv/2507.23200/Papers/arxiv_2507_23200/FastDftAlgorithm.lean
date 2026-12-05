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

public import Papers.arxiv_2507_23200.LmFH
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Gauss Sum Phase Offset and Efficient Iterative lmFH DFT/IDFT Algorithm

This module formalizes Sections 3 and 4 (including Subsections 3.1–3.2, `Eq. 11–13`, Algorithm 1,
and Figure 7) of Fanping Du, *Efficient DFT of Zadoff-Chu Sequences using lmFH Pattern*
(`arXiv:2507.23200v1`):

1. **Generalized Quadratic Gauss Sum and quasi phase offset (`Sec. 3.1`, `Eq. 11–13`)**:
   the closed-form zero-frequency sum `dft_zero_eq_gqgs` (`Eq. 11`), the identity
   $\left(\frac{2^{-1} u}{p}\right) = \left(\frac{2 u}{p}\right)$, the three-step phase expansion
   `dft_zero_eq_gqgs_phase_chain` (`Eq. 12`), the quasi phase offset `quasiPhaseOffset` ($QP_o \in
   \frac{1}{4}\mathbb{Z}$), and the cumulative-frequency DFT formula `dft_zadoffChuShift_lmfh`
   (`Eq. 13`).
2. **Efficient iterative lmFH DFT algorithm and flowchart (`Sec. 3.2`, `Algo. 1`, `Fig. 7`)**:
   the Euclidean real remainder `realMod` (`x mod p`), iterative frequency/phase recurrences
   `algoFreq` and `algoPhase`, Algorithm 1 output `lmfhDftAlgoOutput`, exact loop invariant proving
   that Algorithm 1 computes $(1 / \sqrt{p})\,\mathcal{F}(Z_u(\cdot + T_s))(k)$ at every index
   $0 \le k < p$, Fermat modular-inverse and Euler-criterion Legendre-symbol parameter formulas from
   Figure 7, exact loop operation counts ($2(p - 1)$ additions, $2(p - 1)$ modulo operations, $p$
   complex exponentials), and normalized CORDIC angles $\Theta(i) = \arctan(2^{-i})\,p / (2\pi)$.
3. **Unified DFT/IDFT frequency-shift switch (`Sec. 4`)**:
   running the exact same Algorithm 1 recurrence with initial frequency shift
   $F_s = \frac{p + 1}{2}(u^{-1} + 1) + T_s$ computes $(1 / \sqrt{p})$ times the unnormalized IDFT
   of $Z_u(\cdot + T_s)$ (`lmfhDftAlgoWithShift_idft_mul_sqrt`), together with non-degenerate
   instantiations at $(P, u) = (13, 3)$ and $(3, 1)$.

## Main declarations

* `Papers.arxiv_2507_23200.quasiPhaseOffset`: quasi phase offset
  $QP_o = \frac{(3 - 2\ell_{2u} - (p \bmod 4))p + u(p + 1)^3}{8}$.
* `Papers.arxiv_2507_23200.dft_zero_eq_gqgs`,
  `Papers.arxiv_2507_23200.legendreSym_half_mul_eq_two_mul`,
  `Papers.arxiv_2507_23200.dft_zero_eq_gqgs_phase_chain`,
  `Papers.arxiv_2507_23200.dft_zadoffChuShift_lmfh`: Subsection 3.1 results (`Eq. 11–13`).
* `Papers.arxiv_2507_23200.realMod`, `Papers.arxiv_2507_23200.algoFreq`,
  `Papers.arxiv_2507_23200.algoPhase`, `Papers.arxiv_2507_23200.lmfhDftAlgoWithShift`,
  `Papers.arxiv_2507_23200.lmfhDftAlgoOutput`: Algorithm 1 state recurrences and output.
* `Papers.arxiv_2507_23200.lmfhDftAlgoOutput_mul_sqrt_eq_dft`,
  `Papers.arxiv_2507_23200.fermat_modInverse_chart`,
  `Papers.arxiv_2507_23200.euler_legendre_chart`,
  `Papers.arxiv_2507_23200.algoOpCounts_eq`,
  `Papers.arxiv_2507_23200.cordicNormalizedAngle`,
  `Papers.arxiv_2507_23200.exp_phase_div_cordic_step`: Algorithm 1 correctness, Figure 7
  parameter formulas, operation counts, and CORDIC angle normalization.
* `Papers.arxiv_2507_23200.lmfhDftAlgoWithShift_idft_mul_sqrt`: Section 4 unified IDFT formula.

## Source correspondence

* `DFT_ZC_lmFH.tex` (`arXiv:2507.23200v1`):
  - `Sec. 3.1`, `Eq. 11–13`:
    `dft_zero_eq_gqgs`, `legendreSym_half_mul_eq_two_mul`, `dft_zero_eq_gqgs_phase_chain`,
    `quasiPhaseOffset`, `dft_zero_eq_quasiPhaseOffset`, `norm_dft_zero_prime`,
    `dft_zadoffChuShift_lmfh`.
  - `Sec. 3.2`, `Algo. 1`, `Fig. 7`:
    `realMod`, `algoFreq`, `algoPhase`, `lmfhDftAlgoWithShift`, `lmfhDftAlgoOutput`,
    `algoFreq_mod_int`, `algoPhase_mod_int`, `lmfhDftAlgoWithShift_eq_closed`,
    `lmfhDftAlgoOutput_mul_sqrt_eq_dft`, `lmfhDftAlgoOutput_eq_inv_sqrt_mul_dft`,
    `fermat_modInverse_chart`, `euler_legendre_chart`, `algoAddCount`, `algoModCount`,
    `algoExpCount`, `algoOpCounts_eq`, `cordicNormalizedAngle`, `tan_two_pi_cordicNormalizedAngle`,
    `exp_phase_div_cordic_step`.
  - `Sec. 4` (Conclusion DFT/IDFT switch): `lmfhDftAlgoWithShift_dft_mul_sqrt`,
    `lmfhDftAlgoWithShift_idft_mul_sqrt`, `example_p13_u3_algo`.

## Formalization notes

Algorithm 1 explicitly states `"Ignoring the magnitude"` at line 204, so its unit-circle output
multiplies by $\sqrt{p}$ to recover `Eq. 13`, and Section 4 follows the same unnormalized IDFT
convention as Section 2.2.
-/

public section

open scoped BigOperators ZMod
open PaperLib

namespace Papers.arxiv_2507_23200

/-! ### Private Helpers -/

section Helpers

private lemma two_sum_range_succ_real (n : ℕ) :
    (2 : ℝ) * ∑ t ∈ Finset.range (n + 1), (t : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_range_succ_slope_shift (iu Fs : ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), (-iu * (t : ℝ) + mfhFreqShift Fs t) =
      -iu * (n : ℝ) * ((n : ℝ) + 1) / 2 + (n : ℝ) * Fs := by
  rw [Finset.sum_add_distrib, sum_range_succ_mfhFreqShift]
  have hslope : ∑ x ∈ Finset.range (n + 1), -iu * (x : ℝ) =
      -iu * ∑ x ∈ Finset.range (n + 1), (x : ℝ) := by
    rw [Finset.mul_sum]
  have hsum : ∑ x ∈ Finset.range (n + 1), (x : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    have h2 := two_sum_range_succ_real n
    linarith
  rw [hslope, hsum]
  ring

private lemma sum_range_affine_step (iu Fs : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (Fs - ((j : ℝ) + 1) * iu) =
      ∑ t ∈ Finset.range (n + 1), (-iu * (t : ℝ) + mfhFreqShift Fs t) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun t ↦ -iu * (t : ℝ) + mfhFreqShift Fs t) (m + 1),
      mfhFreqShift_of_ne_zero Fs (Nat.succ_ne_zero m)]
    push_cast
    ring

end Helpers

/-! ### Subsection 3.1: Generalized Quadratic Gauss Sum and Quasi Phase Offset (`Eq. 11–13`) -/

section QuasiPhaseOffset

/-- Quasi phase offset $QP_o = \frac{(3 - 2\ell_{2u} - (p \bmod 4))p + u(p + 1)^3}{8}$ of an
odd-prime Zadoff–Chu sequence. -/
noncomputable def quasiPhaseOffset (p : ℕ) [Fact p.Prime] (u : ℤ) : ℝ :=
  (((3 - 2 * legendreSym p (2 * u) - ((p % 4 : ℕ) : ℤ) : ℤ) : ℝ) * (p : ℝ) +
    (u : ℝ) * ((p : ℝ) + 1) ^ 3) / 8

/-- Definitional formula for `quasiPhaseOffset`. -/
theorem quasiPhaseOffset_def (p : ℕ) [Fact p.Prime] (u : ℤ) :
    quasiPhaseOffset p u =
      (((3 - 2 * legendreSym p (2 * u) - ((p % 4 : ℕ) : ℤ) : ℤ) : ℝ) * (p : ℝ) +
        (u : ℝ) * ((p : ℝ) + 1) ^ 3) / 8 := by rfl

/-- Closed-form Generalized Quadratic Gauss Sum evaluation of `F_u(0)` for an odd prime `p` and
`¬ ((p : ℤ) ∣ u)`. -/
theorem dft_zero_eq_gqgs {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    𝓕 (ZMod.zadoffChu p u 0) 0 =
      (Real.sqrt p : ℂ) * (legendreSym p (2 * u) : ℂ) * ZMod.etaSign p *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) *
          (((p + 1 : ℤ) / 2 : ℤ) : ℂ) ^ 3 / (p : ℂ)) :=
  ZMod.dft_zadoffChu_zero_prime hp2 hu

/-- Equivalence $\left(\frac{2^{-1} u}{p}\right) = \left(\frac{2 u}{p}\right)$ for every odd prime
`p` (`2⁻¹ ≡ (p + 1)/2 (mod p)`). -/
theorem legendreSym_half_mul_eq_two_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (u : ℤ) :
    legendreSym p (((p + 1 : ℤ) / 2) * u) = legendreSym p (2 * u) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hp_odd
  have hhalf : (p + 1 : ℤ) / 2 = (k : ℤ) + 1 := by omega
  have hp_eq : (p : ℤ) = 2 * (k : ℤ) + 1 := by omega
  have h2_ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hdvd : p ∣ 2 := Int.natCast_dvd_natCast.mp h0
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp_prime.ne_one)
  have hsq : legendreSym p (2 ^ 2) = 1 := legendreSym.sq_one' p h2_ne
  have hcongr : 4 * (((p + 1 : ℤ) / 2) * u) % (p : ℤ) = (2 * u) % (p : ℤ) := by
    change 4 * (((p + 1 : ℤ) / 2) * u) ≡ 2 * u [ZMOD (p : ℤ)]
    rw [Int.modEq_iff_dvd]
    refine ⟨-(2 * u), ?_⟩
    rw [hhalf, hp_eq]
    ring
  calc legendreSym p (((p + 1 : ℤ) / 2) * u)
      = 1 * legendreSym p (((p + 1 : ℤ) / 2) * u) := (one_mul _).symm
    _ = legendreSym p (2 ^ 2) * legendreSym p (((p + 1 : ℤ) / 2) * u) := by rw [hsq]
    _ = legendreSym p (4 * (((p + 1 : ℤ) / 2) * u)) := by
          rw [← legendreSym.mul]
          norm_num
    _ = legendreSym p (4 * (((p + 1 : ℤ) / 2) * u) % (p : ℤ)) := legendreSym.mod p _
    _ = legendreSym p ((2 * u) % (p : ℤ)) := by rw [hcongr]
    _ = legendreSym p (2 * u) := (legendreSym.mod p (2 * u)).symm

/-- Non-vanishing of the Legendre symbol $\ell_{2u} = \left(\frac{2u}{p}\right)$ when `p` is an odd
prime and `¬ ((p : ℤ) ∣ u)`. -/
theorem legendreSym_two_mul_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ}
    (hu : ¬ ((p : ℤ) ∣ u)) : legendreSym p (2 * u) ≠ 0 := by
  have hp_prime : p.Prime := Fact.out
  rw [ne_eq, legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have hdvd_nat : p ∣ 2 * u.natAbs := by
    simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hdvd
  rcases hp_prime.dvd_mul.mp hdvd_nat with hp2' | hpu
  · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp2' |>.resolve_left hp_prime.ne_one)
  · exact hu (Int.dvd_natAbs.mp (Int.natCast_dvd.mpr hpu))

/-- Three-step exponential phase chain for `F_u(0)` (`¬ ((p : ℤ) ∣ u)`). -/
theorem dft_zero_eq_gqgs_phase_chain {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ}
    (hu : ¬ ((p : ℤ) ∣ u)) :
    let l : ℤ := legendreSym p (2 * u)
    𝓕 (ZMod.zadoffChu p u 0) 0 =
        (Real.sqrt p : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ)) / 4) *
          Complex.exp (2 * Real.pi * Complex.I * (1 - ((p % 4 : ℕ) : ℂ)) / 8) *
          Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((p : ℂ) + 1) ^ 3 / (8 * (p : ℂ))) ∧
      𝓕 (ZMod.zadoffChu p u 0) 0 =
        (Real.sqrt p : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((1 - (l : ℂ)) / 4 + (1 - ((p % 4 : ℕ) : ℂ)) / 8 +
              (u : ℂ) * ((p : ℂ) + 1) ^ 3 / (8 * (p : ℂ)))) ∧
      𝓕 (ZMod.zadoffChu p u 0) 0 =
        (Real.sqrt p : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((3 - 2 * l - ((p % 4 : ℕ) : ℤ) : ℤ) : ℂ) * (p : ℂ) +
              (u : ℂ) * ((p : ℂ) + 1) ^ 3) / (8 * (p : ℂ)))) := by
  intro l
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have h2u_ne : ((2 * u : ℤ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ← legendreSym.eq_zero_iff]
    exact legendreSym_two_mul_ne_zero hp2 hu
  have hl_exp : (l : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ)) / 4) := by
    rcases legendreSym.eq_one_or_neg_one p h2u_ne with hl | hl
    · dsimp only [l]; rw [hl]; simp
    · dsimp only [l]; rw [hl]
      have harg : 2 * Real.pi * Complex.I * (1 - ((-1 : ℤ) : ℂ)) / 4 = Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
      norm_num
  have hhalf : (((p + 1 : ℤ) / 2 : ℤ) : ℂ) = ((p : ℂ) + 1) / 2 := by
    obtain ⟨k, hk⟩ := hp_odd
    have hk_eq : (p + 1 : ℤ) / 2 = (k : ℤ) + 1 := by omega
    have hp_eq : (p : ℂ) = 2 * (k : ℂ) + 1 := by exact_mod_cast hk
    rw [hk_eq, hp_eq]
    push_cast
    ring
  have hstep1 : 𝓕 (ZMod.zadoffChu p u 0) 0 =
      (Real.sqrt p : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ)) / 4) *
        Complex.exp (2 * Real.pi * Complex.I * (1 - ((p % 4 : ℕ) : ℂ)) / 8) *
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * ((p : ℂ) + 1) ^ 3 / (8 * (p : ℂ))) := by
    rw [dft_zero_eq_gqgs hp2 hu]
    dsimp only [l]
    rw [← hl_exp, ZMod.etaSign_eq_exp hp_odd, hhalf]
    congr 1
    congr 1
    ring
  have hstep2 : 𝓕 (ZMod.zadoffChu p u 0) 0 =
      (Real.sqrt p : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((1 - (l : ℂ)) / 4 + (1 - ((p % 4 : ℕ) : ℂ)) / 8 +
            (u : ℂ) * ((p : ℂ) + 1) ^ 3 / (8 * (p : ℂ)))) := by
    rw [hstep1, mul_assoc (Real.sqrt p : ℂ), mul_assoc (Real.sqrt p : ℂ),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring
  refine ⟨hstep1, hstep2, ?_⟩
  dsimp only [l]
  exact ZMod.dft_zadoffChu_zero_prime_exp hp2 hu

/-- Representation of `F_u(0)` via `quasiPhaseOffset`:
`𝓕 (ZMod.zadoffChu p u 0) 0 = √p * exp(2π i * QP_o / p)`. -/
theorem dft_zero_eq_quasiPhaseOffset {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ}
    (hu : ¬ ((p : ℤ) ∣ u)) :
    𝓕 (ZMod.zadoffChu p u 0) 0 =
      (Real.sqrt p : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (quasiPhaseOffset p u : ℂ) / (p : ℂ)) := by
  rw [ZMod.dft_zadoffChu_zero_prime_exp hp2 hu, quasiPhaseOffset_def]
  congr 2
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_intCast]
  simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

/-- Exact zero-frequency modulus `‖𝓕 (ZMod.zadoffChu p u 0) 0‖ = √p` for an odd prime `p` and
`¬ ((p : ℤ) ∣ u)`. -/
theorem norm_dft_zero_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    ‖𝓕 (ZMod.zadoffChu p u 0) 0‖ = Real.sqrt p := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hcop : Int.gcd u p = 1 := by
    change Nat.Coprime u.natAbs p
    exact (hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
      hu (Int.dvd_natAbs.mp (Int.natCast_dvd.mpr hdvd))).symm
  exact ZMod.norm_dft_zadoffChu_zero_odd hp_odd hcop

/-- Cumulative-frequency lmFH representation of the shifted Zadoff–Chu DFT: for an odd prime `p`,
`u * iu ≡ 1 [ZMOD p]`, and shift `Ts`, setting `Fs = ((p + 1)/2) * (iu - 1) - Ts` and
`QP_o = quasiPhaseOffset p u` gives
`𝓕 (fun j ↦ Z_u(j + Ts)) k =
  exp(-2π i * ((∑_{t=0}^k (-iu * t + mfhFreqShift Fs t)) - QP_o) / p) * √p`. -/
theorem dft_zadoffChuShift_lmfh {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (Ts : ℤ) (k : ZMod p) :
    let Fs : ℝ := ((((p + 1 : ℤ) / 2 : ℤ) * (iu - 1) - Ts : ℤ) : ℝ)
    𝓕 (fun j : ZMod p ↦ ZMod.zadoffChu p u 0 (j + (Ts : ZMod p))) k =
      Complex.exp
        (-2 * Real.pi * Complex.I *
          (((∑ t ∈ Finset.range (k.val + 1),
              (-(iu : ℝ) * (t : ℝ) + mfhFreqShift Fs t) : ℝ) -
            quasiPhaseOffset p u : ℝ) : ℂ) / (p : ℂ)) *
        (Real.sqrt p : ℂ) := by
  intro Fs
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hu : ¬ ((p : ℤ) ∣ u) := by
    rintro ⟨q, rfl⟩
    rcases hinv.symm.dvd with ⟨m, hm⟩
    have h1 : (p : ℤ) ∣ 1 := ⟨q * iu - m, by linarith⟩
    have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
    exact hp_prime.not_dvd_one hp1
  have hk_cast : ((k.val : ℤ) : ZMod p) = k := by simp
  have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  rw [dft_zadoffChuShift_eq_beymeLeung hp2 hinv Ts k, dft_zero_eq_quasiPhaseOffset hp2 hu]
  have hzc : ZMod.zadoffChu p (-iu) 0 k =
      Complex.exp (Real.pi * Complex.I * (iu : ℂ) * ((k.val : ℂ) + 1) * (k.val : ℂ) / (p : ℂ)) := by
    conv_lhs => rw [← hk_cast, ZMod.zadoffChu_intCast_eq_exp]
    rw [hmod2]
    congr 1
    push_cast
    ring
  have hchar :
      ZMod.stdAddChar (((((p + 1 : ℤ) / 2 : ℤ) * (1 - iu) + Ts : ℤ) : ZMod p) * k) =
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (Fs : ℂ) / (p : ℂ)) := by
    nth_rw 1 [← hk_cast]
    rw [← Int.cast_mul, ZMod.stdAddChar_coe]
    dsimp only [Fs]
    congr 1
    push_cast
    ring
  rw [hzc, hchar, sum_range_succ_slope_shift (iu : ℝ) Fs k.val]
  have hexp_mul :
      Complex.exp (Real.pi * Complex.I * (iu : ℂ) * ((k.val : ℂ) + 1) * (k.val : ℂ) / (p : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (Fs : ℂ) / (p : ℂ)) *
        ((Real.sqrt p : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (quasiPhaseOffset p u : ℂ) / (p : ℂ))) =
      (Complex.exp (Real.pi * Complex.I * (iu : ℂ) * ((k.val : ℂ) + 1) * (k.val : ℂ) / (p : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (Fs : ℂ) / (p : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (quasiPhaseOffset p u : ℂ) / (p : ℂ))) *
        (Real.sqrt p : ℂ) := by ring
  rw [hexp_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  field_simp
  ring

end QuasiPhaseOffset

/-! ### Subsection 3.2: Algorithm 1, Figure 7 Flowchart, Operation Counts, and CORDIC Angles -/

section FastAlgorithm

/-- Real Euclidean modulo operation `x mod p = x - p * ⌊x / p⌋` on `ℝ`, reducing arbitrary
rational/real phase and frequency accumulators (including quarter-integer `QP_o`) into `[0, p)`
while preserving `exp(-2π i * phase / p)`. -/
noncomputable def realMod (x : ℝ) (p : ℕ) : ℝ :=
  x - (p : ℝ) * (⌊x / (p : ℝ)⌋ : ℝ)

/-- Definitional formula for `realMod`. -/
theorem realMod_def (x : ℝ) (p : ℕ) :
    realMod x p = x - (p : ℝ) * (⌊x / (p : ℝ)⌋ : ℝ) := by rfl

/-- For `p > 0`, `realMod x p` lies in `[0, p)` and differs from `x` by an integer multiple of
`p`. -/
theorem realMod_mem_Ico_and_sub {x : ℝ} {p : ℕ} (hp : 0 < p) :
    0 ≤ realMod x p ∧ realMod x p < (p : ℝ) ∧ ∃ m : ℤ, realMod x p - x = (m : ℝ) * (p : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hp0 : (p : ℝ) ≠ 0 := hpR.ne'
  have hfract : realMod x p = Int.fract (x / (p : ℝ)) * (p : ℝ) := by
    rw [realMod_def, Int.fract]
    field_simp
  refine ⟨?_, ?_, ⟨-⌊x / (p : ℝ)⌋, ?_⟩⟩
  · rw [hfract]
    exact mul_nonneg (Int.fract_nonneg _) hpR.le
  · rw [hfract]
    exact (mul_lt_iff_lt_one_left hpR).mpr (Int.fract_lt_one _)
  · rw [realMod_def]
    push_cast
    ring

/-- On integer inputs `n : ℤ` and `p > 0`, `realMod (n : ℝ) p` equals `((n % p : ℤ) : ℝ)`. -/
theorem realMod_intCast {n : ℤ} {p : ℕ} (hp : 0 < p) :
    realMod (n : ℝ) p = ((n % (p : ℤ) : ℤ) : ℝ) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hfract : realMod (n : ℝ) p = Int.fract ((n : ℝ) / (p : ℝ)) * (p : ℝ) := by
    rw [realMod_def, Int.fract]
    field_simp
  rw [hfract, Int.fract_div_intCast_eq_div_intCast_mod]
  field_simp

/-- Iterative frequency register `freq_k` in the cumulative-phase DFT loop:
`freq_0 = Fs` and `freq_{k+1} = (freq_k - iu) mod p`. -/
noncomputable def algoFreq (p : ℕ) (iu : ℤ) (Fs : ℝ) : ℕ → ℝ
  | 0 => Fs
  | k + 1 => realMod (algoFreq p iu Fs k - (iu : ℝ)) p

/-- Initial value of `algoFreq` at `k = 0`. -/
@[simp, grind =]
theorem algoFreq_zero (p : ℕ) (iu : ℤ) (Fs : ℝ) : algoFreq p iu Fs 0 = Fs := by rfl

/-- Step recurrence of `algoFreq` at `k + 1`. -/
@[simp, grind =]
theorem algoFreq_succ (p : ℕ) (iu : ℤ) (Fs : ℝ) (k : ℕ) :
    algoFreq p iu Fs (k + 1) = realMod (algoFreq p iu Fs k - (iu : ℝ)) p := by rfl

/-- Iterative phase register `phase_k` in the cumulative-phase DFT loop, using updated `freq_{k+1}`:
`phase_0 = -QPo` and `phase_{k+1} = (phase_k + freq_{k+1}) mod p`. -/
noncomputable def algoPhase (p : ℕ) (iu : ℤ) (Fs QPo : ℝ) : ℕ → ℝ
  | 0 => -QPo
  | k + 1 => realMod (algoPhase p iu Fs QPo k + algoFreq p iu Fs (k + 1)) p

/-- Initial value of `algoPhase` at `k = 0`. -/
@[simp, grind =]
theorem algoPhase_zero (p : ℕ) (iu : ℤ) (Fs QPo : ℝ) : algoPhase p iu Fs QPo 0 = -QPo := by rfl

/-- Step recurrence of `algoPhase` at `k + 1`. -/
@[simp, grind =]
theorem algoPhase_succ (p : ℕ) (iu : ℤ) (Fs QPo : ℝ) (k : ℕ) :
    algoPhase p iu Fs QPo (k + 1) =
      realMod (algoPhase p iu Fs QPo k + algoFreq p iu Fs (k + 1)) p := by rfl

/-- Output of the parameterized cumulative-phase loop at index `k`: `exp(-2π i * phase_k / p)`. -/
noncomputable def lmfhDftAlgoWithShift (p : ℕ) (iu : ℤ) (Fs QPo : ℝ) (k : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (algoPhase p iu Fs QPo k : ℂ) / (p : ℂ))

/-- Definitional formula for `lmfhDftAlgoWithShift`. -/
theorem lmfhDftAlgoWithShift_def (p : ℕ) (iu : ℤ) (Fs QPo : ℝ) (k : ℕ) :
    lmfhDftAlgoWithShift p iu Fs QPo k =
      Complex.exp (-2 * Real.pi * Complex.I * (algoPhase p iu Fs QPo k : ℂ) / (p : ℂ)) := by rfl

/-- Cumulative-phase DFT output for prime length `p`, root `u`, modular inverse `iu`, and cyclic
shift `Ts` (`Fs = ((p + 1)/2) * (iu - 1) - Ts`, `QPo = quasiPhaseOffset p u`). -/
noncomputable def lmfhDftAlgoOutput (p : ℕ) [Fact p.Prime] (u iu Ts : ℤ) (k : ℕ) : ℂ :=
  lmfhDftAlgoWithShift p iu ((((p + 1 : ℤ) / 2 : ℤ) * (iu - 1) - Ts : ℤ) : ℝ)
    (quasiPhaseOffset p u) k

/-- Definitional formula for `lmfhDftAlgoOutput`. -/
theorem lmfhDftAlgoOutput_def (p : ℕ) [Fact p.Prime] (u iu Ts : ℤ) (k : ℕ) :
    lmfhDftAlgoOutput p u iu Ts k =
      lmfhDftAlgoWithShift p iu ((((p + 1 : ℤ) / 2 : ℤ) * (iu - 1) - Ts : ℤ) : ℝ)
        (quasiPhaseOffset p u) k := by rfl

/-- Loop invariant for `algoFreq`: at step `k`, `algoFreq p iu Fs k` differs from `Fs - k * iu` by
an integer multiple of `p`. -/
theorem algoFreq_mod_int (p : ℕ) (iu : ℤ) (Fs : ℝ) (k : ℕ) :
    ∃ m : ℤ, algoFreq p iu Fs k - (Fs - (k : ℝ) * (iu : ℝ)) = (m : ℝ) * (p : ℝ) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    rcases ih with ⟨m, hm⟩
    rw [algoFreq_succ, realMod_def]
    refine ⟨m - ⌊(algoFreq p iu Fs n - (iu : ℝ)) / (p : ℝ)⌋, ?_⟩
    push_cast
    linarith

/-- Loop invariant for `algoPhase`: at step `k`, `algoPhase p iu Fs QPo k` differs from
`(∑_{t=0}^k (-iu * t + mfhFreqShift Fs t)) - QPo` by an integer multiple of `p`. -/
theorem algoPhase_mod_int (p : ℕ) (iu : ℤ) (Fs QPo : ℝ) (k : ℕ) :
    ∃ m : ℤ,
      algoPhase p iu Fs QPo k -
        ((∑ t ∈ Finset.range (k + 1), (-(iu : ℝ) * (t : ℝ) + mfhFreqShift Fs t)) - QPo) =
      (m : ℝ) * (p : ℝ) := by
  suffices h : ∀ n : ℕ, ∃ m : ℤ,
      algoPhase p iu Fs QPo n -
        ((∑ j ∈ Finset.range n, (Fs - ((j : ℝ) + 1) * (iu : ℝ))) - QPo) =
      (m : ℝ) * (p : ℝ) by
    rcases h k with ⟨m, hm⟩
    rw [← sum_range_affine_step (iu : ℝ) Fs k]
    exact ⟨m, hm⟩
  intro n
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    rcases ih with ⟨m₁, hm₁⟩
    rcases algoFreq_mod_int p iu Fs (r + 1) with ⟨m₂, hm₂⟩
    rw [algoPhase_succ, realMod_def, Finset.sum_range_succ]
    refine ⟨m₁ + m₂ -
      ⌊(algoPhase p iu Fs QPo r + algoFreq p iu Fs (r + 1)) / (p : ℝ)⌋, ?_⟩
    push_cast at hm₂ ⊢
    linarith

/-- Closed-form exponential equivalence for `lmfhDftAlgoWithShift`: modulo-`p` reductions in the
loop leave `exp(-2π i * phase_k / p)` unchanged for every `p > 0`. -/
theorem lmfhDftAlgoWithShift_eq_closed {p : ℕ} (hp : 0 < p) (iu : ℤ) (Fs QPo : ℝ) (k : ℕ) :
    lmfhDftAlgoWithShift p iu Fs QPo k =
      Complex.exp (-2 * Real.pi * Complex.I *
        (((∑ t ∈ Finset.range (k + 1),
          (-(iu : ℝ) * (t : ℝ) + mfhFreqShift Fs t)) - QPo : ℝ) : ℂ) /
        (p : ℂ)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rcases algoPhase_mod_int p iu Fs QPo k with ⟨m, hm⟩
  have hphase : algoPhase p iu Fs QPo k =
      ((∑ t ∈ Finset.range (k + 1), (-(iu : ℝ) * (t : ℝ) + mfhFreqShift Fs t)) - QPo) +
        (m : ℝ) * (p : ℝ) := by linarith
  rw [lmfhDftAlgoWithShift_def, hphase]
  have hexp :
      -2 * Real.pi * Complex.I *
          ((((∑ t ∈ Finset.range (k + 1), (-(iu : ℝ) * (t : ℝ) + mfhFreqShift Fs t)) - QPo) +
            (m : ℝ) * (p : ℝ) : ℝ) : ℂ) / (p : ℂ) =
        -2 * Real.pi * Complex.I *
          (((∑ t ∈ Finset.range (k + 1),
            (-(iu : ℝ) * (t : ℝ) + mfhFreqShift Fs t)) - QPo : ℝ) : ℂ) /
          (p : ℂ) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Main correctness theorem for the cumulative-phase DFT algorithm**: for every odd prime `p`,
root `u` and inverse `iu` with `u * iu ≡ 1 [ZMOD p]`, cyclic shift `Ts`, and index `k < p`,
multiplying `lmfhDftAlgoOutput p u iu Ts k` by `√p` recovers the exact DFT coefficient
`𝓕 (fun j ↦ ZMod.zadoffChu p u 0 (j + Ts)) k`. -/
theorem lmfhDftAlgoOutput_mul_sqrt_eq_dft {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (Ts : ℤ) {k : ℕ} (hk : k < p) :
    lmfhDftAlgoOutput p u iu Ts k * (Real.sqrt p : ℂ) =
      𝓕 (fun j : ZMod p ↦ ZMod.zadoffChu p u 0 (j + (Ts : ZMod p))) (k : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have hk_val : ((k : ZMod p).val) = k := ZMod.val_natCast_of_lt hk
  rw [lmfhDftAlgoOutput_def, lmfhDftAlgoWithShift_eq_closed hp_prime.pos,
    dft_zadoffChuShift_lmfh hp2 hinv Ts (k : ZMod p), hk_val]

/-- Normalized unit-circle form of `lmfhDftAlgoOutput`: `lmfhDftAlgoOutput p u iu Ts k` equals
`(√p)⁻¹ * 𝓕 (fun j ↦ ZMod.zadoffChu p u 0 (j + Ts)) k` for every `k < p`. -/
theorem lmfhDftAlgoOutput_eq_inv_sqrt_mul_dft {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (Ts : ℤ) {k : ℕ} (hk : k < p) :
    lmfhDftAlgoOutput p u iu Ts k =
      (Real.sqrt p : ℂ)⁻¹ *
        𝓕 (fun j : ZMod p ↦ ZMod.zadoffChu p u 0 (j + (Ts : ZMod p))) (k : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp_prime.pos)).ne'
  rw [← lmfhDftAlgoOutput_mul_sqrt_eq_dft hp2 hinv Ts hk, mul_comm _ (Real.sqrt p : ℂ),
    inv_mul_cancel_left₀ hsqrt_ne]

/-- Fermat modular-inverse formula: for every prime `p` and `¬ ((p : ℤ) ∣ u)`,
`iu = (u ^ (p - 2)) % p` satisfies `u * iu ≡ 1 [ZMOD p]`. -/
theorem fermat_modInverse_chart {p : ℕ} [Fact p.Prime] {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    u * ((u ^ (p - 2)) % (p : ℤ)) ≡ 1 [ZMOD (p : ℤ)] := by
  have hp_prime : p.Prime := Fact.out
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hp1 : (p - 2) + 1 = p - 1 := by omega
  have hu_ne : (u : ZMod p) ≠ 0 := by
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hpow : (u : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu_ne
  rw [← ZMod.intCast_eq_intCast_iff]
  rw [Int.cast_mul, ZMod.intCast_mod, Int.cast_pow, Int.cast_one, ← pow_succ', hp1, hpow]

/-- Euler-criterion Legendre-symbol formula: for an odd prime `p` and `¬ ((p : ℤ) ∣ u)`, setting
`t = ((2 * u) ^ ((p - 1) / 2)) % p` gives `t = 1` when `legendreSym p (2 * u) = 1` and `t = p - 1`
(so the `1 < t` branch outputs `-1`) when `legendreSym p (2 * u) = -1`; hence
`if 1 < t then -1 else t` equals `legendreSym p (2 * u)`. -/
theorem euler_legendre_chart {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ}
    (hu : ¬ ((p : ℤ) ∣ u)) :
    let t : ℤ := ((2 * u) ^ ((p - 1) / 2)) % (p : ℤ)
    (if 1 < t then (-1 : ℤ) else t) = legendreSym p (2 * u) := by
  intro t
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp_prime.two_le hp2.symm
  have hdiv : (p - 1) / 2 = p / 2 := by obtain ⟨k, rfl⟩ := hp_odd; omega
  have h2u_ne : ((2 * u : ℤ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ← legendreSym.eq_zero_iff]
    exact legendreSym_two_mul_ne_zero hp2 hu
  have heuler : (legendreSym p (2 * u) : ZMod p) = ((2 * u : ℤ) : ZMod p) ^ (p / 2) :=
    legendreSym.eq_pow p (2 * u)
  have ht_cast : (t : ZMod p) = (legendreSym p (2 * u) : ZMod p) := by
    dsimp only [t]
    rw [ZMod.intCast_mod, Int.cast_pow, hdiv, heuler]
  have ht_bounds : 0 ≤ t ∧ t < (p : ℤ) := by
    dsimp only [t]
    have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp_prime.pos
    exact ⟨Int.emod_nonneg _ hpZ.ne', Int.emod_lt_of_pos _ hpZ⟩
  rcases legendreSym.eq_one_or_neg_one p h2u_ne with hl | hl
  · rw [hl] at ht_cast ⊢
    have hdvd : (p : ℤ) ∣ t - 1 :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub 1 t p).mp ht_cast.symm
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by nlinarith [ht_bounds.1, ht_bounds.2]
    have ht1 : t = 1 := by subst hq0; omega
    simp [ht1]
  · rw [hl] at ht_cast ⊢
    have hpm1 : (((p : ℤ) - 1 : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) := by simp
    rw [← hpm1] at ht_cast
    have hdvd : (p : ℤ) ∣ t - ((p : ℤ) - 1) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub ((p : ℤ) - 1) t p).mp ht_cast.symm
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by nlinarith [ht_bounds.1, ht_bounds.2]
    have htp : t = (p : ℤ) - 1 := by subst hq0; omega
    have ht_gt1 : (1 : ℤ) < t := by omega
    simp [ht_gt1]

/-- Number of frequency/phase additions executed across the `p` loop iterations, where iteration
`k = p - 1` exits after `exp` without updating `freq` or `phase`. -/
def algoAddCount (p : ℕ) : ℕ :=
  ∑ k ∈ Finset.range p, if k < p - 1 then 2 else 0

/-- Number of modulo reductions executed across the `p` loop iterations. -/
def algoModCount (p : ℕ) : ℕ :=
  ∑ k ∈ Finset.range p, if k < p - 1 then 2 else 0

/-- Number of complex exponential evaluations executed across the `p` loop iterations. -/
def algoExpCount (p : ℕ) : ℕ :=
  ∑ _k ∈ Finset.range p, 1

/-- Exact loop operation-count theorem: for `p ≥ 1`, the flowchart loop performs `2 * (p - 1)`
additions, `2 * (p - 1)` modulo operations, and `p` complex exponentials. -/
theorem algoOpCounts_eq {p : ℕ} (hp : 1 ≤ p) :
    algoAddCount p = 2 * (p - 1) ∧
      algoModCount p = 2 * (p - 1) ∧
      algoExpCount p = p := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := Nat.exists_eq_add_of_le' hp
  have hsum : (∑ k ∈ Finset.range (m + 1), if k < m then 2 else 0) = 2 * m := by
    rw [Finset.sum_range_succ, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl m), add_zero]
    have hconst : (∑ k ∈ Finset.range m, if k < m then 2 else 0) = ∑ _k ∈ Finset.range m, 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mp hk) hnot
    rw [hconst, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp [algoAddCount, hsum]
  · simp [algoModCount, hsum]
  · simp [algoExpCount]

/-- Normalized CORDIC elementary angle $\Theta(i) = \arctan(2^{-i}) \cdot \frac{p}{2\pi}$. -/
noncomputable def cordicNormalizedAngle (p : ℕ) (i : ℕ) : ℝ :=
  Real.arctan ((2 : ℝ) ^ (-(i : ℤ))) * (p : ℝ) / (2 * Real.pi)

/-- Definitional formula for `cordicNormalizedAngle`. -/
theorem cordicNormalizedAngle_def (p : ℕ) (i : ℕ) :
    cordicNormalizedAngle p i =
      Real.arctan ((2 : ℝ) ^ (-(i : ℤ))) * (p : ℝ) / (2 * Real.pi) := by rfl

/-- Exact tangent law `tan(2π * Θ(i) / p) = 2^{-i}` for `p > 0`. -/
theorem tan_two_pi_cordicNormalizedAngle {p : ℕ} (hp : 0 < p) (i : ℕ) :
    Real.tan (2 * Real.pi * cordicNormalizedAngle p i / (p : ℝ)) = (2 : ℝ) ^ (-(i : ℤ)) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [cordicNormalizedAngle_def]
  have harg : 2 * Real.pi * (Real.arctan ((2 : ℝ) ^ (-(i : ℤ))) * (p : ℝ) / (2 * Real.pi)) /
      (p : ℝ) = Real.arctan ((2 : ℝ) ^ (-(i : ℤ))) := by
    field_simp
  rw [harg, Real.tan_arctan]

/-- Eliminating division by `p` in CORDIC complex-exponential evaluation: decomposing a normalized
phase as `phase = ∑_{i < M} σ_i * Θ(i) + rem` factors `exp(-2π i * phase / p)` directly into
elementary `arctan(2^{-i})` rotations without dividing `phase` by `p`. -/
theorem exp_phase_div_cordic_step {p : ℕ} (hp : 0 < p) (M : ℕ) (σ : ℕ → ℝ) (rem : ℝ) :
    let phase : ℝ := (∑ i ∈ Finset.range M, σ i * cordicNormalizedAngle p i) + rem
    Complex.exp (-2 * Real.pi * Complex.I * (phase : ℂ) / (p : ℂ)) =
      (∏ i ∈ Finset.range M,
        Complex.exp (-Complex.I * (σ i : ℂ) * (Real.arctan ((2 : ℝ) ^ (-(i : ℤ))) : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (rem : ℂ) / (p : ℂ)) := by
  intro phase
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  dsimp only [phase]
  have hsum :
      (∑ i ∈ Finset.range M, -Complex.I * (σ i : ℂ) *
          (Real.arctan ((2 : ℝ) ^ (-(i : ℤ))) : ℂ)) =
        ∑ i ∈ Finset.range M,
          -2 * Real.pi * Complex.I * ((σ i * cordicNormalizedAngle p i : ℝ) : ℂ) / (p : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cordicNormalizedAngle_def]
    push_cast
    field_simp
  rw [hsum, ← Finset.sum_div, ← Finset.mul_sum]
  push_cast
  ring

end FastAlgorithm

/-! ### Section 4: Unified DFT and IDFT Parameter Switch -/

section ConclusionUnifiedDftIdft

/-- DFT specialization of `lmfhDftAlgoWithShift`: setting `Fs = ((p + 1)/2) * (iu - 1) - Ts` and
multiplying by `√p` yields the DFT of the cyclically shifted Zadoff–Chu sequence. -/
theorem lmfhDftAlgoWithShift_dft_mul_sqrt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (Ts : ℤ) {k : ℕ} (hk : k < p) :
    lmfhDftAlgoWithShift p iu ((((p + 1 : ℤ) / 2 : ℤ) * (iu - 1) - Ts : ℤ) : ℝ)
        (quasiPhaseOffset p u) k * (Real.sqrt p : ℂ) =
      𝓕 (fun j : ZMod p ↦ ZMod.zadoffChu p u 0 (j + (Ts : ZMod p))) (k : ZMod p) :=
  lmfhDftAlgoOutput_mul_sqrt_eq_dft hp2 hinv Ts hk

/-- **Unified IDFT theorem**: running the exact same cumulative-phase recurrence
`lmfhDftAlgoWithShift` with initial frequency shift `Fs = ((p + 1)/2) * (iu + 1) + Ts` and
multiplying by `√p` computes the unnormalized IDFT `ZMod.unnormInvDFT` of the cyclically shifted
Zadoff–Chu sequence `j ↦ ZMod.zadoffChu p u 0 (j + Ts)`. -/
theorem lmfhDftAlgoWithShift_idft_mul_sqrt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u iu : ℤ}
    (hinv : u * iu ≡ 1 [ZMOD (p : ℤ)]) (Ts : ℤ) (k : ℕ) :
    lmfhDftAlgoWithShift p iu ((((p + 1 : ℤ) / 2 : ℤ) * (iu + 1) + Ts : ℤ) : ℝ)
        (quasiPhaseOffset p u) k * (Real.sqrt p : ℂ) =
      ZMod.unnormInvDFT (fun j : ZMod p ↦ ZMod.zadoffChu p u 0 (j + (Ts : ZMod p)))
        (k : ZMod p) := by
  let Fs : ℝ := ((((p + 1 : ℤ) / 2 : ℤ) * (iu + 1) + Ts : ℤ) : ℝ)
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hu : ¬ ((p : ℤ) ∣ u) := by
    rintro ⟨q, rfl⟩
    rcases hinv.symm.dvd with ⟨m, hm⟩
    have h1 : (p : ℤ) ∣ 1 := ⟨q * iu - m, by linarith⟩
    exact hp_prime.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  have hmod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  rw [ZMod.unnormInvDFT_zadoffChu_shift_odd hp_odd hinv Ts (k : ZMod p),
    dft_zero_eq_quasiPhaseOffset hp2 hu,
    lmfhDftAlgoWithShift_eq_closed hp_prime.pos iu Fs (quasiPhaseOffset p u) k,
    sum_range_succ_slope_shift (iu : ℝ) Fs k]
  have hzc : star (ZMod.zadoffChu p iu 0 (k : ZMod p)) =
      Complex.exp (Real.pi * Complex.I * (iu : ℂ) * ((k : ℂ) + 1) * (k : ℂ) / (p : ℂ)) := by
    rw [ZMod.star_zadoffChu, ZMod.zadoffChu_natCast_eq_exp, hmod2]
    congr 1
    push_cast
    ring
  have hchar :
      ZMod.stdAddChar
          (-(((((p + 1 : ℤ) / 2 : ℤ) * (iu + 1) + Ts : ℤ) : ZMod p) * (k : ZMod p))) =
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (Fs : ℂ) / (p : ℂ)) := by
    have harg : -(((((p + 1 : ℤ) / 2 : ℤ) * (iu + 1) + Ts : ℤ) : ZMod p) * (k : ZMod p)) =
        ((-((((p + 1 : ℤ) / 2 : ℤ) * (iu + 1) + Ts) * (k : ℤ)) : ℤ) : ZMod p) := by
      push_cast; ring
    rw [harg, ZMod.stdAddChar_coe]
    dsimp only [Fs]
    congr 1
    push_cast
    ring
  rw [hzc, hchar]
  have hexp_mul :
      Complex.exp (Real.pi * Complex.I * (iu : ℂ) * ((k : ℂ) + 1) * (k : ℂ) / (p : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (Fs : ℂ) / (p : ℂ)) *
        ((Real.sqrt p : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (quasiPhaseOffset p u : ℂ) / (p : ℂ))) =
      (Complex.exp (Real.pi * Complex.I * (iu : ℂ) * ((k : ℂ) + 1) * (k : ℂ) / (p : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (Fs : ℂ) / (p : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (quasiPhaseOffset p u : ℂ) / (p : ℂ))) *
        (Real.sqrt p : ℂ) := by ring
  rw [hexp_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  field_simp
  ring

local instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Non-degenerate intended-domain verification on `(P, u) = (13, 3)` (`Ts = 2`) and `(3, 1)`:
jointly verifies primality (`p = 13 ≠ 2`), Fermat modular inverse `(3 ^ 11) % 13 = 9`, Euler
criterion `((6 ^ 6) % 13 = 12 ↦ -1)`, half-integer `quasiPhaseOffset 13 3 = 2071 / 2`,
quarter-integer `quasiPhaseOffset 3 1 = 35 / 4`, operation counts `(24, 24, 13)`, and exact DFT &
IDFT agreement for every frequency bin `k < 13`. -/
theorem example_p13_u3_algo :
    ((3 : ℤ) ^ (13 - 2)) % 13 = 9 ∧
      (let t : ℤ := ((2 * (3 : ℤ)) ^ ((13 - 1) / 2)) % 13;
        (if 1 < t then (-1 : ℤ) else t) = -1) ∧
      legendreSym 13 (2 * 3) = -1 ∧
      quasiPhaseOffset 13 3 = 2071 / 2 ∧
      quasiPhaseOffset 3 1 = 35 / 4 ∧
      algoAddCount 13 = 24 ∧ algoModCount 13 = 24 ∧ algoExpCount 13 = 13 ∧
      (∀ k : ℕ, k < 13 →
        lmfhDftAlgoOutput 13 3 9 2 k * (Real.sqrt (13 : ℕ) : ℂ) =
          𝓕 (fun j : ZMod 13 ↦ ZMod.zadoffChu 13 3 0 (j + (2 : ZMod 13))) (k : ZMod 13)) ∧
      (∀ k : ℕ, k < 13 →
        lmfhDftAlgoWithShift 13 9 ((((13 + 1 : ℤ) / 2 : ℤ) * (9 + 1) + 2 : ℤ) : ℝ)
            (quasiPhaseOffset 13 3) k * (Real.sqrt (13 : ℕ) : ℂ) =
          ZMod.unnormInvDFT (fun j : ZMod 13 ↦ ZMod.zadoffChu 13 3 0 (j + (2 : ZMod 13)))
            (k : ZMod 13)) := by
  have hl13 : legendreSym 13 (2 * 3) = -1 := by
    have h := euler_legendre_chart (p := 13) (by decide) (u := 3) (by decide)
    have ht : (let t : ℤ := ((2 * (3 : ℤ)) ^ ((13 - 1) / 2)) % 13;
        (if 1 < t then (-1 : ℤ) else t)) = -1 := by decide
    exact h.symm.trans ht
  have hl3 : legendreSym 3 (2 * 1) = -1 := by
    have h := euler_legendre_chart (p := 3) (by decide) (u := 1) (by decide)
    have ht : (let t : ℤ := ((2 * (1 : ℤ)) ^ ((3 - 1) / 2)) % 3;
        (if 1 < t then (-1 : ℤ) else t)) = -1 := by decide
    exact h.symm.trans ht
  have hqp13 : quasiPhaseOffset 13 3 = 2071 / 2 := by
    rw [quasiPhaseOffset_def]
    have hnum : ((3 - 2 * legendreSym 13 (2 * 3) - ((13 % 4 : ℕ) : ℤ) : ℤ) : ℝ) = 4 := by
      have hz : (3 - 2 * legendreSym 13 (2 * 3) - ((13 % 4 : ℕ) : ℤ) : ℤ) = 4 := by
        rw [hl13]; decide
      exact_mod_cast hz
    rw [hnum]
    norm_num
  have hqp3 : quasiPhaseOffset 3 1 = 35 / 4 := by
    rw [quasiPhaseOffset_def]
    have hnum : ((3 - 2 * legendreSym 3 (2 * 1) - ((3 % 4 : ℕ) : ℤ) : ℤ) : ℝ) = 2 := by
      have hz : (3 - 2 * legendreSym 3 (2 * 1) - ((3 % 4 : ℕ) : ℤ) : ℤ) = 2 := by
        rw [hl3]; decide
      exact_mod_cast hz
    rw [hnum]
    norm_num
  have hops := algoOpCounts_eq (p := 13) (by decide)
  refine ⟨by decide, by decide, hl13, hqp13, hqp3, ?_, ?_, ?_, ?_, ?_⟩
  · exact hops.1
  · exact hops.2.1
  · exact hops.2.2
  · intro k hk
    exact lmfhDftAlgoOutput_mul_sqrt_eq_dft (p := 13) (by decide) (by decide) 2 hk
  · intro k _hk
    exact lmfhDftAlgoWithShift_idft_mul_sqrt (p := 13) (by decide) (by decide) 2 k

end ConclusionUnifiedDftIdft

end Papers.arxiv_2507_23200
