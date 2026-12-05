module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00701.LayeredCircuit
public import Papers.arxiv_2505_00701.OptimisticCircuits

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimistic Commutation of Phase Gates (Appendix B, Lemma 2)

Formalization of Lemma 2 (`lem:commutation-error`, lines 784–917 of `main.tex`) from
`arXiv:2505.00701`.

Given three adjacent blocks of sizes `(m, m, r)` with `1 ≤ r ≤ m` (the main `3m`-qubit case is
`r = m`), we define the two unitaries `commW m r = Q₁⁻¹ P₁₂ Q₁ P₀₁` and
`commW' m r = P₀₁ Q₁⁻¹ P₁₂ Q₁` depicted in Figure 4 (`fig:commutation-lemma`), where `Q₁` is
`qftBitRev m` on the middle block and `P₀₁`, `P₁₂` are the adjacent-block phase rotations.
Using the quantum phase estimation (QPE) amplitude bound via Jordan's inequality and elementary
finite harmonic / inverse-square estimates, we prove:

* `commutation_frobenius_sq_le`: `‖commW m r - commW' m r‖_F² ≤ 104 * m * 2 ^ (m + r)` for all
  `m ≥ 1`, `1 ≤ r ≤ m`.
* `commutation_frobenius_error_3m`: specialization `r = m` to `3m` qubits,
  `‖commW m m - commW' m m‖_F² ≤ 104 * m * 2 ^ (2 * m)`.
* `commutation_normalized_frobenius_le`: normalized squared Frobenius error
  `frobeniusErrorSq (commW m r) (commW' m r) ≤ 104 * m / 2 ^ m`.

Note: in `main.tex` (lines 754, 760, 787, 914), the upper bound is written `Ω(m)` where `O(m)` is
meant; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Elementary Analytic Bounds (Complex Exponential, QPE Amplitudes, Finite Sums) -/

section AnalyticHelpers

/-- Exact chord formula `‖exp(i θ) - 1‖ = 2 * |sin(θ / 2)|`. -/
theorem norm_exp_I_mul_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hfac : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hmul : (2 : ℂ) * Complex.I *
        ((Complex.exp (-((θ : ℂ) / 2) * Complex.I) - Complex.exp ((θ : ℂ) / 2 * Complex.I)) *
          Complex.I / 2) =
        Complex.exp ((θ : ℂ) / 2 * Complex.I) - Complex.exp (-((θ : ℂ) / 2) * Complex.I) := by
      set a := Complex.exp (-((θ : ℂ) / 2) * Complex.I) - Complex.exp ((θ : ℂ) / 2 * Complex.I)
      have h1 : (2 : ℂ) * Complex.I * (a * Complex.I / 2) = -a := by
        have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
        field_simp [h2]
        linear_combination a * Complex.I_mul_I
      rw [h1]; simp only [a]; ring
    rw [hmul, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have ha : Complex.I * ((θ : ℂ) / 2) + (θ : ℂ) / 2 * Complex.I = Complex.I * (θ : ℂ) := by ring
    have hb : Complex.I * ((θ : ℂ) / 2) + -((θ : ℂ) / 2) * Complex.I = 0 := by ring
    rw [ha, hb, Complex.exp_zero]
  rw [hfac, norm_mul, mul_comm Complex.I ((θ / 2 : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I,
    one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

/-- Elementary chord bound `‖1 - exp(i θ)‖ ≤ |θ|` for all real `θ`. -/
theorem norm_one_sub_exp_I_mul_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ |θ| := by
  rw [norm_sub_rev, norm_exp_I_mul_sub_one]
  have h1 := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  linarith

/-- Jordan's inequality on `[-1/2, 1/2]`: `2 * |u| ≤ |sin(π * u)|`. -/
theorem two_mul_abs_le_abs_sin_pi_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    2 * |u| ≤ |Real.sin (π * u)| := by
  have h0 : 0 ≤ π * |u| := by positivity
  have hle : π * |u| ≤ π / 2 := by nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin h0 hle
  have hval : 2 / π * (π * |u|) = 2 * |u| := by field_simp [Real.pi_ne_zero]
  rw [hval] at hsin
  have hsn : 0 ≤ Real.sin (π * |u|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have habs : Real.sin (π * |u|) = |Real.sin (π * u)| := by
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hsn ⊢
      exact (abs_of_nonneg hsn).symm
    · rw [abs_of_neg hu0, mul_neg, Real.sin_neg] at hsn ⊢
      rw [← abs_neg (Real.sin (π * u))]
      exact (abs_of_nonneg hsn).symm
  linarith

/-- Quantum phase estimation (QPE) amplitude for phase offset `θ / 2^m`:
`qpeAmp m θ = (2^m)⁻¹ ∑_{K=0}^{2^m - 1} exp(2πi · θ · K / 2^m)`. -/
noncomputable def qpeAmp (m : ℕ) (θ : ℝ) : ℂ :=
  (((2 ^ m : ℕ) : ℂ))⁻¹ *
    ∑ K ∈ Finset.range (2 ^ m),
      Complex.exp (2 * π * Complex.I * (θ : ℂ) * (K : ℂ) / ((2 ^ m : ℕ) : ℂ))

/-- Trivial unit bound `‖qpeAmp m θ‖ ≤ 1`. -/
theorem norm_qpeAmp_le_one (m : ℕ) (θ : ℝ) : ‖qpeAmp m θ‖ ≤ 1 := by
  unfold qpeAmp
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hpos : (0 : ℝ) < (2 ^ m : ℕ) := by positivity
  rw [inv_mul_le_iff₀ hpos, mul_one]
  calc ‖∑ K ∈ Finset.range (2 ^ m),
        Complex.exp (2 * π * Complex.I * (θ : ℂ) * (K : ℂ) / ((2 ^ m : ℕ) : ℂ))‖
      ≤ ∑ K ∈ Finset.range (2 ^ m),
        ‖Complex.exp (2 * π * Complex.I * (θ : ℂ) * (K : ℂ) / ((2 ^ m : ℕ) : ℂ))‖ :=
          norm_sum_le _ _
    _ = ∑ _K ∈ Finset.range (2 ^ m), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun K _ => ?_
          have harg : 2 * π * Complex.I * (θ : ℂ) * (K : ℂ) / ((2 ^ m : ℕ) : ℂ) =
              ((2 * π * θ * K / (2 ^ m : ℕ) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
    _ = (2 ^ m : ℕ) := by simp

/-- **QPE amplitude tail bound (Nielsen & Chuang Eq. 5.29 / `eq:alpha-bound`)**:
If `|θ - k * 2^m| ≤ 2^m / 2` and `t = |θ - k * 2^m| > 0` for some integer `k`, then
`‖qpeAmp m θ‖ ≤ 1 / (2 * t)`. -/
theorem norm_qpeAmp_le_inv_two_mul (m : ℕ) (θ : ℝ) (k : ℤ)
    (hpos : 0 < |θ - (k : ℝ) * (2 ^ m : ℕ)|)
    (hle : |θ - (k : ℝ) * (2 ^ m : ℕ)| ≤ ((2 ^ m : ℕ) : ℝ) / 2) :
    ‖qpeAmp m θ‖ ≤ 1 / (2 * |θ - (k : ℝ) * (2 ^ m : ℕ)|) := by
  set M : ℕ := 2 ^ m
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  set u : ℝ := (θ - (k : ℝ) * M) / M
  have hu_abs : |u| = |θ - (k : ℝ) * M| / M := by
    simp [u, abs_div, abs_of_pos hMpos]
  have hu_pos : 0 < |u| := by rw [hu_abs]; exact div_pos hpos hMpos
  have hu_le : |u| ≤ 1 / 2 := by
    rw [hu_abs, div_le_iff₀ hMpos]
    linarith
  -- Express the sum as a geometric series `∑_{K < M} z^K` with `z = exp(2πi u)`.
  set z : ℂ := Complex.exp (Complex.I * ((2 * π * u : ℝ) : ℂ))
  have hterm : ∀ K : ℕ,
      Complex.exp (2 * π * Complex.I * (θ : ℂ) * (K : ℂ) / (M : ℂ)) = z ^ K := fun K => by
    rw [← Complex.exp_nat_mul]
    have hdiff : 2 * π * Complex.I * (θ : ℂ) * (K : ℂ) / (M : ℂ) =
        (K : ℂ) * (Complex.I * ((2 * π * u : ℝ) : ℂ)) +
          ((k * K : ℤ) : ℂ) * (2 * π * Complex.I) := by
      simp only [u]
      push_cast
      have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      field_simp [hMc]
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow,
      mul_one]
  have hsin : 2 * |u| ≤ |Real.sin (π * u)| := two_mul_abs_le_abs_sin_pi_mul hu_le
  have hsin_pos : 0 < |Real.sin (π * u)| := by linarith
  have hznorm : ‖z - 1‖ = 2 * |Real.sin (π * u)| := by
    have h := norm_exp_I_mul_sub_one (2 * π * u)
    have hhalf : 2 * π * u / 2 = π * u := by ring
    rwa [hhalf] at h
  have hz_ne : z ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at hznorm
    linarith
  have hgeom : ∑ K ∈ Finset.range M, z ^ K = (z ^ M - 1) / (z - 1) :=
    geom_sum_eq hz_ne M
  have hnum : ‖z ^ M - 1‖ ≤ 2 := by
    calc ‖z ^ M - 1‖ ≤ ‖z ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ M + 1 := by rw [norm_pow, norm_one]
      _ = 1 ^ M + 1 := by
          have hz1 : ‖z‖ = 1 := by
            simp only [z, mul_comm Complex.I]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hz1]
      _ = 2 := by norm_num
  unfold qpeAmp
  change ‖((M : ℂ))⁻¹ * ∑ K ∈ Finset.range M,
      Complex.exp (2 * π * Complex.I * (θ : ℂ) * (K : ℂ) / (M : ℂ))‖ ≤ _
  simp_rw [hterm]
  rw [hgeom, norm_mul, norm_inv, Complex.norm_natCast, norm_div, hznorm]
  have hden_pos : 0 < 2 * |Real.sin (π * u)| := by positivity
  calc (M : ℝ)⁻¹ * (‖z ^ M - 1‖ / (2 * |Real.sin (π * u)|))
      ≤ (M : ℝ)⁻¹ * (2 / (2 * |Real.sin (π * u)|)) := by gcongr
    _ = 1 / ((M : ℝ) * |Real.sin (π * u)|) := by field_simp [hMpos.ne', hsin_pos.ne']
    _ ≤ 1 / ((M : ℝ) * (2 * |u|)) := by gcongr
    _ = 1 / (2 * |θ - (k : ℝ) * M|) := by
        rw [hu_abs]
        field_simp [hMpos.ne', hpos.ne']

/-- Finite harmonic bound by dyadic grouping: `∑_{j=1}^{2^m - 1} (1 / j) ≤ m`. -/
theorem harmonic_sum_lt_pow_two_le (m : ℕ) :
    ∑ j ∈ Finset.Ico (1 : ℕ) (2 ^ m), ((j : ℝ))⁻¹ ≤ (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico 1 (2 ^ (m + 1)) =
        Finset.Ico 1 (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
      exact (Finset.Ico_union_Ico_eq_Ico h1 h2).symm
    have hdisj : Disjoint (Finset.Ico 1 (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) :=
      Finset.Ico_disjoint_Ico_consecutive 1 (2 ^ m) (2 ^ (m + 1))
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), ((j : ℝ))⁻¹ ≤ 1 := by
      have hle : ∀ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
          ((j : ℝ))⁻¹ ≤ ((2 ^ m : ℕ) : ℝ)⁻¹ := by
        intro j hj
        have hlo : (2 ^ m : ℕ) ≤ j := (Finset.mem_Ico.mp hj).1
        have hpos : (0 : ℝ) < (2 ^ m : ℕ) := by positivity
        exact inv_anti₀ hpos (Nat.cast_le.mpr hlo)
      calc ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), ((j : ℝ))⁻¹
          ≤ ∑ _j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), ((2 ^ m : ℕ) : ℝ)⁻¹ :=
            Finset.sum_le_sum hle
        _ = ((2 ^ (m + 1) - 2 ^ m : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ)⁻¹ := by
            simp
        _ = 1 := by
            have hsub : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [pow_succ]; omega
            rw [hsub, mul_inv_cancel₀ (by positivity)]
    push_cast
    linarith

/-- Finite telescoping inverse-square bound: for `2 ≤ a`,
`∑_{j ∈ [a, b)} (1 / j²) ≤ 1 / (a - 1)`. -/
theorem sum_inv_sq_Ico_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ j ∈ Finset.Ico a b, ((j : ℝ) ^ 2)⁻¹ ≤ ((a - 1 : ℕ) : ℝ)⁻¹ := by
  by_cases hab : b ≤ a
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity
  · push Not at hab
    have hterm : ∀ j ∈ Finset.Ico a b,
        ((j : ℝ) ^ 2)⁻¹ ≤ ((j - 1 : ℕ) : ℝ)⁻¹ - ((j : ℝ))⁻¹ := fun j hj => by
      have hj2 : 2 ≤ j := le_trans ha (Finset.mem_Ico.mp hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
        exact Nat.cast_pos.mpr (by omega)
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hj1_pos ⊢
      have hsub : ((j : ℝ) - 1)⁻¹ - (j : ℝ)⁻¹ = ((j : ℝ) * ((j : ℝ) - 1))⁻¹ := by
        field_simp [hj_pos.ne', hj1_pos.ne']
        ring
      rw [hsub]
      refine inv_anti₀ (mul_pos hj_pos hj1_pos) ?_
      nlinarith
    have htele : ∑ j ∈ Finset.Ico a b, (((j - 1 : ℕ) : ℝ)⁻¹ - ((j : ℝ))⁻¹) =
        ((a - 1 : ℕ) : ℝ)⁻¹ - ((b - 1 : ℕ) : ℝ)⁻¹ := by
      have hshift : ∀ k : ℕ, a ≤ k →
          ∑ j ∈ Finset.Ico a k, (((j - 1 : ℕ) : ℝ)⁻¹ - ((j : ℝ))⁻¹) =
            if a < k then ((a - 1 : ℕ) : ℝ)⁻¹ - ((k - 1 : ℕ) : ℝ)⁻¹ else 0 := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hak : a = k + 1
          · subst hak; simp
          · have hle : a ≤ k := by omega
            have hlt : a < k + 1 := by omega
            rw [Finset.sum_Ico_succ_top hle, ih hle, ite_eq_left hlt]
            by_cases hak' : a < k
            · rw [ite_eq_left hak']
              have hsub : k + 1 - 1 = k := by omega
              rw [hsub]
              ring
            · have hakeq : a = k := by omega
              subst hakeq
              rw [ite_eq_right (lt_irrefl _), zero_add]
              have hsub : a + 1 - 1 = a := by omega
              rw [hsub]
      simpa [hab] using hshift b hab.le
    calc ∑ j ∈ Finset.Ico a b, ((j : ℝ) ^ 2)⁻¹
        ≤ ∑ j ∈ Finset.Ico a b, (((j - 1 : ℕ) : ℝ)⁻¹ - ((j : ℝ))⁻¹) :=
          Finset.sum_le_sum hterm
      _ = ((a - 1 : ℕ) : ℝ)⁻¹ - ((b - 1 : ℕ) : ℝ)⁻¹ := htele
      _ ≤ ((a - 1 : ℕ) : ℝ)⁻¹ := by
          have : (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ)⁻¹ := by positivity
          linarith

end AnalyticHelpers

/-! ### Three-Block Commutation Unitaries `W` and `W'` -/

section CommutationUnitaries

/-- Embedding of block 0 (`m` qubits) into `m + m + r` qubits. -/
@[expose] def commBlock0Emb (m r : ℕ) : Fin m ↪ Fin (m + m + r) :=
  blockEmb 0 (by omega)

/-- Embedding of block 1 (`m` qubits) into `m + m + r` qubits. -/
@[expose] def commBlock1Emb (m r : ℕ) : Fin m ↪ Fin (m + m + r) :=
  blockEmb m (by omega)

theorem commBlock1Emb_val (m r : ℕ) (i : Fin m) : (commBlock1Emb m r i : ℕ) = m + i.val := by
  simp [commBlock1Emb, blockEmb_apply_val, Nat.add_comm]

/-- Embedding of blocks `(0, 1)` (`m + m` qubits) into `m + m + r` qubits. -/
@[expose] def commPair01Emb (m r : ℕ) : Fin (m + m) ↪ Fin (m + m + r) :=
  blockEmb 0 (by omega)

theorem commPair01Emb_val (m r : ℕ) (i : Fin (m + m)) : (commPair01Emb m r i : ℕ) = i.val := by
  simp [commPair01Emb, blockEmb_apply_val]

/-- Embedding of blocks `(1, 2)` (`m + r` qubits) into `m + m + r` qubits. -/
@[expose] def commPair12Emb (m r : ℕ) : Fin (m + r) ↪ Fin (m + m + r) :=
  blockEmb m (by omega)

theorem commPair12Emb_val (m r : ℕ) (i : Fin (m + r)) : (commPair12Emb m r i : ℕ) = m + i.val := by
  simp [commPair12Emb, blockEmb_apply_val, Nat.add_comm]

/-- The 4-gate sequence `W = Q₁⁻¹ P₁₂ Q₁ P₀₁` of Figure 4(a) (`fig:commutation-lemma`) on three
contiguous blocks of sizes `(m, m, r)`. -/
@[expose] noncomputable def commW (m r : ℕ) : unitaryGroup (Fin (m + m + r) → Bool) ℂ :=
  let P₀₁ := place (commPair01Emb m r) (blockPhaseRot m m)
  let Q₁ := place (commBlock1Emb m r) (qftBitRev m)
  let P₁₂ := place (commPair12Emb m r) (blockPhaseRot m r)
  Q₁⁻¹ * P₁₂ * Q₁ * P₀₁

theorem commW_eq_prod (m r : ℕ) :
    commW m r = (place (commBlock1Emb m r) (qftBitRev m))⁻¹ *
      place (commPair12Emb m r) (blockPhaseRot m r) *
      place (commBlock1Emb m r) (qftBitRev m) *
      place (commPair01Emb m r) (blockPhaseRot m m) := by rfl

/-- The commuted 4-gate sequence `W' = P₀₁ Q₁⁻¹ P₁₂ Q₁` of Figure 4(b) (`fig:commutation-lemma`)
on three contiguous blocks of sizes `(m, m, r)`. -/
@[expose] noncomputable def commW' (m r : ℕ) : unitaryGroup (Fin (m + m + r) → Bool) ℂ :=
  let P₀₁ := place (commPair01Emb m r) (blockPhaseRot m m)
  let Q₁ := place (commBlock1Emb m r) (qftBitRev m)
  let P₁₂ := place (commPair12Emb m r) (blockPhaseRot m r)
  P₀₁ * Q₁⁻¹ * P₁₂ * Q₁

theorem commW'_eq_prod (m r : ℕ) :
    commW' m r = place (commPair01Emb m r) (blockPhaseRot m m) *
      (place (commBlock1Emb m r) (qftBitRev m))⁻¹ *
      place (commPair12Emb m r) (blockPhaseRot m r) *
      place (commBlock1Emb m r) (qftBitRev m) := by rfl

/-- Extract block 0 (`Fin m → Bool`) from a `(m + m + r)`-bit string. -/
def splitBlock0 {m r : ℕ} (x : Fin (m + m + r) → Bool) : Fin m → Bool :=
  fun i => x ⟨i.val, by omega⟩

/-- Extract block 1 (`Fin m → Bool`) from a `(m + m + r)`-bit string. -/
def splitBlock1 {m r : ℕ} (x : Fin (m + m + r) → Bool) : Fin m → Bool :=
  fun i => x ⟨m + i.val, by omega⟩

/-- Extract block 2 (`Fin r → Bool`) from a `(m + m + r)`-bit string. -/
def splitBlock2 {m r : ℕ} (x : Fin (m + m + r) → Bool) : Fin r → Bool :=
  fun i => x ⟨m + m + i.val, by omega⟩

/-- Recombine three blocks `(b₀, b₁, b₂)` into a `(m + m + r)`-bit string. -/
def joinBlocks {m r : ℕ} (b₀ : Fin m → Bool) (b₁ : Fin m → Bool) (b₂ : Fin r → Bool) :
    Fin (m + m + r) → Bool :=
  fun k =>
    if h0 : k.val < m then b₀ ⟨k.val, h0⟩
    else if h1 : k.val < m + m then b₁ ⟨k.val - m, by omega⟩
    else b₂ ⟨k.val - (m + m), by omega⟩

/-- Equivalence `(Fin (m + m + r) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) × (Fin r → Bool)`. -/
def threeBlockEquiv (m r : ℕ) :
    (Fin (m + m + r) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) × (Fin r → Bool) where
  toFun x := (splitBlock0 x, splitBlock1 x, splitBlock2 x)
  invFun t := joinBlocks t.1 t.2.1 t.2.2
  left_inv x := by
    funext k
    dsimp only [joinBlocks, splitBlock0, splitBlock1, splitBlock2]
    split_ifs with h0 h1
    · rfl
    · congr 1; ext; dsimp; omega
    · congr 1; ext; dsimp; omega
  right_inv t := by
    rcases t with ⟨b₀, b₁, b₂⟩
    ext i
    · unfold splitBlock0 joinBlocks; simp [i.isLt]
    · unfold splitBlock1 joinBlocks
      have h1 : ¬ (m + i.val < m) := by omega
      have h2 : m + i.val < m + m := by omega
      simp only [dite_eq_right h1, dite_eq_left h2]
      congr 1; ext; dsimp; omega
    · unfold splitBlock2 joinBlocks
      have h1 : ¬ (m + m + i.val < m) := by omega
      have h2 : ¬ (m + m + i.val < m + m) := by omega
      simp only [dite_eq_right h1, dite_eq_right h2]
      congr 1; ext; dsimp; omega

private theorem place_commPair01_apply (m r : ℕ) (y x : Fin (m + m + r) → Bool) :
    (place (commPair01Emb m r) (blockPhaseRot m m) : Matrix _ _ ℂ) y x =
      if y = x then
        Complex.exp (2 * π * Complex.I * (bitsToNatLittle (splitBlock0 x) : ℂ) *
          (bitsToNatBig (splitBlock1 x) : ℂ) / ((2 ^ (m + m) : ℕ) : ℂ))
      else 0 := by
  rw [place_apply, blockPhaseRot_apply]
  by_cases hyx : y = x
  · subst hyx
    have h0 : (fun i : Fin m => (y ∘ commPair01Emb m r) (Fin.castAdd m i)) = splitBlock0 y := by
      funext i; apply congrArg y; ext; simp [commPair01Emb, blockEmb_apply_val]
    have h1 : (fun j : Fin m => (y ∘ commPair01Emb m r) (Fin.natAdd m j)) = splitBlock1 y := by
      funext j; apply congrArg y; ext
      simp only [commPair01Emb, blockEmb_apply_val, Fin.val_natAdd]; omega
    simp only [↓reduceIte, h0, h1, implies_true]
  · simp only [hyx, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; apply hyx; funext k
      by_cases hk : k.val < m + m
      · have hidx : commPair01Emb m r ⟨k.val, hk⟩ = k := by
          ext; simp [commPair01Emb, blockEmb_apply_val]
        simpa [Function.comp_apply, hidx] using congrFun h2 ⟨k.val, hk⟩
      · refine h1 k fun ⟨i, hi⟩ => hk ?_
        have hval := congrArg Fin.val hi
        rw [commPair01Emb, blockEmb_apply_val] at hval
        omega
    · rfl
    · rfl

private theorem place_commPair12_apply (m r : ℕ) (y x : Fin (m + m + r) → Bool) :
    (place (commPair12Emb m r) (blockPhaseRot m r) : Matrix _ _ ℂ) y x =
      if y = x then
        Complex.exp (2 * π * Complex.I * (bitsToNatLittle (splitBlock1 x) : ℂ) *
          (bitsToNatBig (splitBlock2 x) : ℂ) / ((2 ^ (m + r) : ℕ) : ℂ))
      else 0 := by
  rw [place_apply, blockPhaseRot_apply]
  by_cases hyx : y = x
  · subst hyx
    have h1 : (fun i : Fin m => (y ∘ commPair12Emb m r) (Fin.castAdd r i)) = splitBlock1 y := by
      funext i; apply congrArg y; ext
      simp only [commPair12Emb, blockEmb_apply_val, Fin.val_castAdd]; omega
    have h2 : (fun j : Fin r => (y ∘ commPair12Emb m r) (Fin.natAdd m j)) = splitBlock2 y := by
      funext j; apply congrArg y; ext
      simp only [commPair12Emb, blockEmb_apply_val, Fin.val_natAdd]; omega
    simp only [↓reduceIte, h1, h2, implies_true]
  · simp only [hyx, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso; apply hyx; funext k
      by_cases hk : m ≤ k.val
      · have hidx : commPair12Emb m r ⟨k.val - m, by omega⟩ = k := by
          ext; rw [commPair12Emb, blockEmb_apply_val]; dsimp; omega
        simpa [Function.comp_apply, hidx] using congrFun h2 ⟨k.val - m, by omega⟩
      · refine h1 k fun ⟨i, hi⟩ => hk ?_
        have hval := congrArg Fin.val hi
        rw [commPair12Emb, blockEmb_apply_val] at hval
        omega
    · rfl
    · rfl

private theorem place_commBlock1_apply (m r : ℕ) (U : Gate m) (y x : Fin (m + m + r) → Bool) :
    (place (commBlock1Emb m r) U : Matrix _ _ ℂ) y x =
      if splitBlock0 y = splitBlock0 x ∧ splitBlock2 y = splitBlock2 x then
        (U : Matrix _ _ ℂ) (splitBlock1 y) (splitBlock1 x)
      else 0 := by
  rw [place_apply]
  have hiff : (∀ j : Fin (m + m + r), (¬∃ i : Fin m, commBlock1Emb m r i = j) → y j = x j) ↔
      splitBlock0 y = splitBlock0 x ∧ splitBlock2 y = splitBlock2 x := by
    constructor
    · intro h
      constructor
      · funext i
        refine h ⟨i.val, by omega⟩ fun ⟨a, ha⟩ => ?_
        have hval := congrArg Fin.val ha
        simp only [commBlock1Emb, blockEmb_apply_val] at hval
        have := i.isLt; omega
      · funext j
        refine h ⟨m + m + j.val, by omega⟩ fun ⟨a, ha⟩ => ?_
        have hval := congrArg Fin.val ha
        simp only [commBlock1Emb, blockEmb_apply_val] at hval
        have := a.isLt; omega
    · rintro ⟨h0, h2⟩ j hj
      by_cases hj0 : j.val < m
      · exact congrFun h0 ⟨j.val, hj0⟩
      · by_cases hj1 : j.val < m + m
        · exfalso
          refine hj ⟨⟨j.val - m, by omega⟩, ?_⟩
          ext; rw [commBlock1Emb, blockEmb_apply_val]; dsimp; omega
        · have := congrFun h2 ⟨j.val - (m + m), by omega⟩
          simp only [splitBlock2] at this
          have heq : (⟨m + m + (j.val - (m + m)), by omega⟩ : Fin (m + m + r)) = j := by
            ext; dsimp; omega
          rwa [heq] at this
  have hcomp : ∀ z : Fin (m + m + r) → Bool, z ∘ commBlock1Emb m r = splitBlock1 z := fun z => by
    funext i; apply congrArg z; ext
    simp only [commBlock1Emb, blockEmb_apply_val]; omega
  rw [if_congr hiff rfl rfl, hcomp y, hcomp x]

/-- Exact entry formula for the middle sandwich `Q₁⁻¹ P₁₂ Q₁` in terms of `qpeAmp`. -/
private theorem sandwich_entry (m r : ℕ) (y x : Fin (m + m + r) → Bool) :
    let Q₁ := place (commBlock1Emb m r) (qftBitRev m)
    let P₁₂ := place (commPair12Emb m r) (blockPhaseRot m r)
    ((Q₁⁻¹ * P₁₂ * Q₁ : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x =
      if splitBlock0 y = splitBlock0 x ∧ splitBlock2 y = splitBlock2 x then
        qpeAmp m ((bitsToNatBig (splitBlock1 x) : ℝ) - (bitsToNatBig (splitBlock1 y) : ℝ) +
          (bitsToNatBig (splitBlock2 x) : ℝ) / (2 ^ r : ℕ))
      else 0 := by
  intro Q₁ P₁₂
  let M_T := Matrix (Fin (m + m + r) → Bool) (Fin (m + m + r) → Bool) ℂ
  have hQinv : (Q₁⁻¹.val : M_T) = star (Q₁.val : M_T) := by
    have h1 : (Q₁⁻¹.val : M_T) * (Q₁.val : M_T) = 1 := by simp
    have h2 : (Q₁.val : M_T) * star (Q₁.val : M_T) = 1 := Matrix.mem_unitaryGroup_iff.mp Q₁.2
    calc (Q₁⁻¹.val : M_T) = (Q₁⁻¹.val : M_T) * 1 := (Matrix.mul_one _).symm
      _ = (Q₁⁻¹.val : M_T) * ((Q₁.val : M_T) * star (Q₁.val : M_T)) := by rw [h2]
      _ = ((Q₁⁻¹.val : M_T) * (Q₁.val : M_T)) * star (Q₁.val : M_T) := by rw [Matrix.mul_assoc]
      _ = star (Q₁.val : M_T) := by rw [h1, Matrix.one_mul]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  have hPmul : ∀ z, ((Q₁⁻¹.val : M_T) * (P₁₂.val : M_T)) y z =
      (Q₁⁻¹.val : M_T) y z *
        Complex.exp (2 * π * Complex.I * (bitsToNatLittle (splitBlock1 z) : ℂ) *
          (bitsToNatBig (splitBlock2 z) : ℂ) / ((2 ^ (m + r) : ℕ) : ℂ)) := fun z => by
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · rw [place_commPair12_apply, ite_eq_left rfl]
    · intro w _ hw; rw [place_commPair12_apply, ite_eq_right hw, mul_zero]
    · intro h; exact absurd (Finset.mem_univ z) h
  simp_rw [hPmul, hQinv]
  have hQ_apply : ∀ u v, (Q₁.val : M_T) u v =
      if splitBlock0 u = splitBlock0 v ∧ splitBlock2 u = splitBlock2 v then
        (qftBitRev m : Matrix _ _ ℂ) (splitBlock1 u) (splitBlock1 v)
      else 0 := fun u v => place_commBlock1_apply m r (qftBitRev m) u v
  simp_rw [Matrix.star_apply, hQ_apply]
  by_cases h02 : splitBlock0 y = splitBlock0 x ∧ splitBlock2 y = splitBlock2 x
  · rw [ite_eq_left h02]
    have hsum : ∑ z : Fin (m + m + r) → Bool,
        star (if splitBlock0 z = splitBlock0 y ∧ splitBlock2 z = splitBlock2 y then
            (qftBitRev m : Matrix _ _ ℂ) (splitBlock1 z) (splitBlock1 y) else 0) *
          Complex.exp (2 * π * Complex.I * (bitsToNatLittle (splitBlock1 z) : ℂ) *
            (bitsToNatBig (splitBlock2 z) : ℂ) / ((2 ^ (m + r) : ℕ) : ℂ)) *
          (if splitBlock0 z = splitBlock0 x ∧ splitBlock2 z = splitBlock2 x then
            (qftBitRev m : Matrix _ _ ℂ) (splitBlock1 z) (splitBlock1 x) else 0) =
        ∑ b₁ : Fin m → Bool,
          star ((qftBitRev m : Matrix _ _ ℂ) b₁ (splitBlock1 y)) *
            Complex.exp (2 * π * Complex.I * (bitsToNatLittle b₁ : ℂ) *
              (bitsToNatBig (splitBlock2 x) : ℂ) / ((2 ^ (m + r) : ℕ) : ℂ)) *
            (qftBitRev m : Matrix _ _ ℂ) b₁ (splitBlock1 x) := by
      rw [← Fintype.sum_equiv (threeBlockEquiv m r).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (splitBlock0 x)]
      · refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single (splitBlock2 x)]
        · have hs := (threeBlockEquiv m r).apply_symm_apply (splitBlock0 x, b₁, splitBlock2 x)
          have h0 : splitBlock0 (joinBlocks (splitBlock0 x) b₁ (splitBlock2 x)) = splitBlock0 x :=
            congrArg Prod.fst hs
          have h1 : splitBlock1 (joinBlocks (splitBlock0 x) b₁ (splitBlock2 x)) = b₁ :=
            congrArg (fun t => t.2.1) hs
          have h2 : splitBlock2 (joinBlocks (splitBlock0 x) b₁ (splitBlock2 x)) = splitBlock2 x :=
            congrArg (fun t => t.2.2) hs
          dsimp only [threeBlockEquiv, Equiv.coe_fn_symm_mk]
          simp only [h0, h1, h2, h02.1, h02.2, and_self, ↓reduceIte]
        · intro b₂ _ hb₂
          have hs := (threeBlockEquiv m r).apply_symm_apply (splitBlock0 x, b₁, b₂)
          have h2 : splitBlock2 (joinBlocks (splitBlock0 x) b₁ b₂) = b₂ :=
            congrArg (fun t => t.2.2) hs
          dsimp only [threeBlockEquiv, Equiv.coe_fn_symm_mk]
          simp only [h2, hb₂, and_false, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b₀ _ hb₀
        refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
        have hs := (threeBlockEquiv m r).apply_symm_apply (b₀, b₁, b₂)
        have h0 : splitBlock0 (joinBlocks b₀ b₁ b₂) = b₀ := congrArg Prod.fst hs
        dsimp only [threeBlockEquiv, Equiv.coe_fn_symm_mk]
        simp only [h0, hb₀, false_and, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    unfold qpeAmp
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun b₁ _ => bitsToNatLittle b₁)
      (fun b₁ _ => Finset.mem_range.mpr (bitsToNatLittle_lt b₁))
      (fun a _ b _ h => by
        rw [← natToBitsLittle_bitsToNatLittle a, ← natToBitsLittle_bitsToNatLittle b, h])
      (fun K hK => ⟨natToBitsLittle m K, Finset.mem_univ _,
        bitsToNatLittle_natToBitsLittle m (Finset.mem_range.mp hK)⟩)
      (fun b₁ _ => ?_)
    rw [qftBitRev_apply, qftBitRev_apply, star_div₀, Complex.star_def, ← Complex.exp_conj,
      Complex.conj_ofReal]
    have hconj : starRingEnd ℂ (2 * π * Complex.I * (bitsToNatBig (splitBlock1 y) : ℂ) *
        (bitsToNatLittle b₁ : ℂ) / ((2 ^ m : ℕ) : ℂ)) =
        -(2 * π * Complex.I * (bitsToNatBig (splitBlock1 y) : ℂ) *
          (bitsToNatLittle b₁ : ℂ) / ((2 ^ m : ℕ) : ℂ)) := by
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj]
    have hsq : ((Real.sqrt ((2 ^ m : ℕ) : ℝ) : ℂ))⁻¹ * ((Real.sqrt ((2 ^ m : ℕ) : ℝ) : ℂ))⁻¹ =
        ((2 ^ m : ℕ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    have hpow : ((2 ^ (m + r) : ℕ) : ℂ) = ((2 ^ m : ℕ) : ℂ) * ((2 ^ r : ℕ) : ℂ) := by
      rw [pow_add, Nat.cast_mul]
    have h2m : ((2 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have h2r : ((2 ^ r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    calc Complex.exp (-(2 * π * Complex.I * (bitsToNatBig (splitBlock1 y) : ℂ) *
            (bitsToNatLittle b₁ : ℂ) / ((2 ^ m : ℕ) : ℂ))) / (Real.sqrt ((2 ^ m : ℕ) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (bitsToNatLittle b₁ : ℂ) *
            (bitsToNatBig (splitBlock2 x) : ℂ) / ((2 ^ (m + r) : ℕ) : ℂ)) *
          (Complex.exp (2 * π * Complex.I * (bitsToNatBig (splitBlock1 x) : ℂ) *
            (bitsToNatLittle b₁ : ℂ) / ((2 ^ m : ℕ) : ℂ)) / (Real.sqrt ((2 ^ m : ℕ) : ℝ) : ℂ))
        = (((Real.sqrt ((2 ^ m : ℕ) : ℝ) : ℂ))⁻¹ * ((Real.sqrt ((2 ^ m : ℕ) : ℝ) : ℂ))⁻¹) *
          (Complex.exp (-(2 * π * Complex.I * (bitsToNatBig (splitBlock1 y) : ℂ) *
            (bitsToNatLittle b₁ : ℂ) / ((2 ^ m : ℕ) : ℂ))) *
          Complex.exp (2 * π * Complex.I * (bitsToNatLittle b₁ : ℂ) *
            (bitsToNatBig (splitBlock2 x) : ℂ) / ((2 ^ (m + r) : ℕ) : ℂ)) *
          Complex.exp (2 * π * Complex.I * (bitsToNatBig (splitBlock1 x) : ℂ) *
            (bitsToNatLittle b₁ : ℂ) / ((2 ^ m : ℕ) : ℂ))) := by ring
      _ = ((2 ^ m : ℕ) : ℂ)⁻¹ *
          Complex.exp (2 * π * Complex.I *
            (((bitsToNatBig (splitBlock1 x) : ℝ) - (bitsToNatBig (splitBlock1 y) : ℝ) +
              (bitsToNatBig (splitBlock2 x) : ℝ) / (2 ^ r : ℕ) : ℝ) : ℂ) *
            (bitsToNatLittle b₁ : ℂ) / ((2 ^ m : ℕ) : ℂ)) := by
          rw [hsq, ← Complex.exp_add, ← Complex.exp_add]
          congr 2; rw [hpow]; push_cast; field_simp [h2m, h2r]; ring
  · rw [ite_eq_right h02]
    refine Finset.sum_eq_zero fun z _ => ?_
    split_ifs with h1 h2
    · exfalso; exact h02 ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
    all_goals simp

/-- Exact entrywise squared-norm formula for `commW m r - commW' m r`. -/
private theorem commW_sub_commW'_norm_sq (m r : ℕ) (y x : Fin (m + m + r) → Bool) :
    ‖(commW m r : Matrix _ _ ℂ) y x - (commW' m r : Matrix _ _ ℂ) y x‖ ^ 2 =
      if splitBlock0 y = splitBlock0 x ∧ splitBlock2 y = splitBlock2 x then
        ‖(1 : ℂ) - Complex.exp (Complex.I *
          ((2 * π * (bitsToNatLittle (splitBlock0 x) : ℝ) *
            ((bitsToNatBig (splitBlock1 y) : ℝ) - (bitsToNatBig (splitBlock1 x) : ℝ)) /
            ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
        ‖qpeAmp m ((bitsToNatBig (splitBlock1 x) : ℝ) - (bitsToNatBig (splitBlock1 y) : ℝ) +
          (bitsToNatBig (splitBlock2 x) : ℝ) / (2 ^ r : ℕ))‖ ^ 2
      else 0 := by
  let P₀₁ := place (commPair01Emb m r) (blockPhaseRot m m)
  let Q₁ := place (commBlock1Emb m r) (qftBitRev m)
  let P₁₂ := place (commPair12Emb m r) (blockPhaseRot m r)
  let S := Q₁⁻¹ * P₁₂ * Q₁
  have hW : (commW m r : Matrix _ _ ℂ) y x =
      (S : Matrix _ _ ℂ) y x *
        Complex.exp (2 * π * Complex.I * (bitsToNatLittle (splitBlock0 x) : ℂ) *
          (bitsToNatBig (splitBlock1 x) : ℂ) / ((2 ^ (m + m) : ℕ) : ℂ)) := by
    change ((S * P₀₁ : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x = _
    rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [place_commPair01_apply, ite_eq_left rfl]
    · intro z _ hz; rw [place_commPair01_apply, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hW' : (commW' m r : Matrix _ _ ℂ) y x =
      Complex.exp (2 * π * Complex.I * (bitsToNatLittle (splitBlock0 y) : ℂ) *
        (bitsToNatBig (splitBlock1 y) : ℂ) / ((2 ^ (m + m) : ℕ) : ℂ)) *
        (S : Matrix _ _ ℂ) y x := by
    change ((P₀₁ * Q₁⁻¹ * P₁₂ * Q₁ : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x = _
    have hassoc : P₀₁ * Q₁⁻¹ * P₁₂ * Q₁ = P₀₁ * S := by simp [S, mul_assoc]
    rw [hassoc, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [place_commPair01_apply, ite_eq_left rfl]
    · intro z _ hz; rw [place_commPair01_apply, ite_eq_right (Ne.symm hz), zero_mul]
    · intro h; exact absurd (Finset.mem_univ y) h
  rw [hW, hW', sandwich_entry m r y x]
  by_cases h02 : splitBlock0 y = splitBlock0 x ∧ splitBlock2 y = splitBlock2 x
  · rw [ite_eq_left h02, ite_eq_left h02, h02.1]
    set φ₁ : ℝ := 2 * π * (bitsToNatLittle (splitBlock0 x) : ℝ) *
      (bitsToNatBig (splitBlock1 x) : ℝ) / ((2 ^ (m + m) : ℕ) : ℝ)
    set φ₂ : ℝ := 2 * π * (bitsToNatLittle (splitBlock0 x) : ℝ) *
      (bitsToNatBig (splitBlock1 y) : ℝ) / ((2 ^ (m + m) : ℕ) : ℝ)
    have hφ₁ : 2 * π * Complex.I * (bitsToNatLittle (splitBlock0 x) : ℂ) *
        (bitsToNatBig (splitBlock1 x) : ℂ) / ((2 ^ (m + m) : ℕ) : ℂ) = Complex.I * (φ₁ : ℂ) := by
      simp only [φ₁]; push_cast; ring
    have hφ₂ : 2 * π * Complex.I * (bitsToNatLittle (splitBlock0 x) : ℂ) *
        (bitsToNatBig (splitBlock1 y) : ℂ) / ((2 ^ (m + m) : ℕ) : ℂ) = Complex.I * (φ₂ : ℂ) := by
      simp only [φ₂]; push_cast; ring
    have hφdiff : 2 * π * (bitsToNatLittle (splitBlock0 x) : ℝ) *
        ((bitsToNatBig (splitBlock1 y) : ℝ) - (bitsToNatBig (splitBlock1 x) : ℝ)) /
        ((2 ^ (m + m) : ℕ) : ℝ) = φ₂ - φ₁ := by
      simp only [φ₁, φ₂]; ring
    rw [hφ₁, hφ₂, hφdiff]
    set a := qpeAmp m ((bitsToNatBig (splitBlock1 x) : ℝ) - (bitsToNatBig (splitBlock1 y) : ℝ) +
      (bitsToNatBig (splitBlock2 x) : ℝ) / (2 ^ r : ℕ))
    have hfac : a * Complex.exp (Complex.I * (φ₁ : ℂ)) -
        Complex.exp (Complex.I * (φ₂ : ℂ)) * a =
        Complex.exp (Complex.I * (φ₁ : ℂ)) *
          ((1 : ℂ) - Complex.exp (Complex.I * ((φ₂ - φ₁ : ℝ) : ℂ))) * a := by
      have hexp : Complex.exp (Complex.I * (φ₁ : ℂ)) *
          Complex.exp (Complex.I * ((φ₂ - φ₁ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (φ₂ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      linear_combination a * hexp
    rw [hfac, norm_mul, norm_mul, mul_comm Complex.I (φ₁ : ℂ), Complex.norm_exp_ofReal_mul_I,
      one_mul, mul_pow]
  · rw [ite_eq_right h02, ite_eq_right h02]
    simp

/-! ### Per-Row Close and Far Error Bounds -/

/-- Sum of squared QPE amplitudes over `X' ∈ [0, 2^m)` equals `1` (unitarity of `Q₁⁻¹ P₁₂ Q₁`). -/
private theorem sum_norm_sq_qpeAmp (m : ℕ) (X : ℕ) (_hX : X < 2 ^ m) (δ : ℝ) :
    ∑ X' ∈ Finset.range (2 ^ m), ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 = 1 := by
  -- Direct Parseval calculation: expand `‖qpeAmp‖² = (2^m)⁻² ∑_{K, L} exp(2πi(X-X'+δ)(K-L)/2^m)`.
  set M : ℕ := 2 ^ m
  have hM : (M : ℝ) ≠ 0 := by positivity
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hreal : ((∑ X' ∈ Finset.range M, ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]
    have hsq : ∀ X' : ℕ, ((‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 : ℝ) : ℂ) =
        qpeAmp m ((X : ℝ) - (X' : ℝ) + δ) * star (qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)) := fun X' => by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hsq]
    have hprod : ∀ X' : ℕ,
        qpeAmp m ((X : ℝ) - (X' : ℝ) + δ) * star (qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)) =
        ((M : ℂ) ^ 2)⁻¹ * ∑ K ∈ Finset.range M, ∑ L ∈ Finset.range M,
          Complex.exp (2 * π * Complex.I * (((X : ℝ) + δ : ℝ) : ℂ) * ((K : ℂ) - (L : ℂ)) /
            (M : ℂ)) *
          Complex.exp (2 * π * Complex.I * ((L : ℂ) - (K : ℂ)) / (M : ℂ)) ^ X' := fun X' => by
      unfold qpeAmp
      let e : ℕ → ℂ := fun K =>
        Complex.exp (2 * π * Complex.I * (((X : ℝ) - (X' : ℝ) + δ : ℝ) : ℂ) * (K : ℂ) / (M : ℂ))
      change ((M : ℂ)⁻¹ * ∑ K ∈ Finset.range M, e K) *
        star ((M : ℂ)⁻¹ * ∑ L ∈ Finset.range M, e L) = _
      rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_natCast, map_sum]
      set S₁ : ℂ := ∑ K ∈ Finset.range M, e K
      set S₂ : ℂ := ∑ L ∈ Finset.range M, (starRingEnd ℂ) (e L)
      have hreord : (M : ℂ)⁻¹ * S₁ * ((M : ℂ)⁻¹ * S₂) = ((M : ℂ) ^ 2)⁻¹ * (S₁ * S₂) := by ring
      rw [hreord]
      congr 1
      dsimp only [S₁, S₂, e]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun L _ => ?_
      rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      push_cast; ring
    simp_rw [hprod]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hswap : ∑ K ∈ Finset.range M, ∑ X' ∈ Finset.range M, ∑ L ∈ Finset.range M,
        Complex.exp (2 * π * Complex.I * (((X : ℝ) + δ : ℝ) : ℂ) * ((K : ℂ) - (L : ℂ)) /
          (M : ℂ)) *
        Complex.exp (2 * π * Complex.I * ((L : ℂ) - (K : ℂ)) / (M : ℂ)) ^ X' =
        ∑ K ∈ Finset.range M, ∑ L ∈ Finset.range M,
          Complex.exp (2 * π * Complex.I * (((X : ℝ) + δ : ℝ) : ℂ) * ((K : ℂ) - (L : ℂ)) /
            (M : ℂ)) *
          ∑ X' ∈ Finset.range M,
            Complex.exp (2 * π * Complex.I * ((L : ℂ) - (K : ℂ)) / (M : ℂ)) ^ X' := by
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hinner : ∀ K ∈ Finset.range M, ∀ L ∈ Finset.range M,
        ∑ X' ∈ Finset.range M,
          Complex.exp (2 * π * Complex.I * ((L : ℂ) - (K : ℂ)) / (M : ℂ)) ^ X' =
        if K = L then (M : ℂ) else 0 := fun K hK L hL => by
      by_cases hKL : K = L
      · subst hKL; simp
      · rw [ite_eq_right hKL]
        set w : ℂ := Complex.exp (2 * π * Complex.I * ((L : ℂ) - (K : ℂ)) / (M : ℂ))
        have hw_ne : w ≠ 1 := by
          intro hw1
          rw [Complex.exp_eq_one_iff] at hw1
          obtain ⟨q, hq⟩ := hw1
          have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hq' : ((L : ℂ) - (K : ℂ)) / (M : ℂ) = (q : ℂ) := by
            apply mul_left_cancel₀ hpi
            have : 2 * π * Complex.I * (((L : ℂ) - (K : ℂ)) / (M : ℂ)) =
                2 * π * Complex.I * ((L : ℂ) - (K : ℂ)) / (M : ℂ) := by ring
            rw [this, hq]; ring
          have hqZ : (((L : ℤ) - (K : ℤ) : ℤ) : ℂ) = ((q * (M : ℤ) : ℤ) : ℂ) := by
            push_cast
            have := congrArg (· * (M : ℂ)) hq'
            simpa [div_mul_cancel₀ _ hMc] using this
          have hint : (L : ℤ) - (K : ℤ) = q * (M : ℤ) := Int.cast_injective hqZ
          have hKLlt := Finset.mem_range.mp hK
          have hLLlt := Finset.mem_range.mp hL
          have hq0 : q = 0 := by nlinarith
          subst hq0
          have : L = K := by omega
          exact hKL this.symm
        rw [geom_sum_eq hw_ne M, ← Complex.exp_nat_mul]
        have hexp : (M : ℂ) * (2 * π * Complex.I * ((L : ℂ) - (K : ℂ)) / (M : ℂ)) =
            (((L : ℤ) - (K : ℤ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
          push_cast; field_simp [hMc]
        rw [hexp, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow,
          sub_self, zero_div]
    have hdiag : ∑ K ∈ Finset.range M, ∑ L ∈ Finset.range M,
        Complex.exp (2 * π * Complex.I * (((X : ℝ) + δ : ℝ) : ℂ) * ((K : ℂ) - (L : ℂ)) /
          (M : ℂ)) *
        (∑ X' ∈ Finset.range M,
          Complex.exp (2 * π * Complex.I * ((L : ℂ) - (K : ℂ)) / (M : ℂ)) ^ X') =
        (M : ℂ) ^ 2 := by
      have h1 : ∀ K ∈ Finset.range M,
          ∑ L ∈ Finset.range M,
            Complex.exp (2 * π * Complex.I * (((X : ℝ) + δ : ℝ) : ℂ) * ((K : ℂ) - (L : ℂ)) /
              (M : ℂ)) *
            (∑ X' ∈ Finset.range M,
              Complex.exp (2 * π * Complex.I * ((L : ℂ) - (K : ℂ)) / (M : ℂ)) ^ X') = (M : ℂ) := by
        intro K hK
        rw [Finset.sum_eq_single K]
        · rw [hinner K hK K hK, ite_eq_left rfl]; simp
        · intro L hL hLK
          rw [hinner K hK L hL, ite_eq_right (Ne.symm hLK), mul_zero]
        · intro h; exact absurd hK h
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
    rw [hdiag, inv_mul_cancel₀ (pow_ne_zero 2 hMc)]
  exact_mod_cast hreal

/-- Trivial per-`(X, Y, Z)` upper bound `≤ 4` using `‖1 - exp(iθ)‖² ≤ 4` and Parseval. -/
private theorem row_error_le_four (m : ℕ) (X Y : ℕ) (hX : X < 2 ^ m) (δ : ℝ) :
    ∑ X' ∈ Finset.range (2 ^ m),
      ‖(1 : ℂ) - Complex.exp (Complex.I *
        ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
      ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 ≤ 4 := by
  have hterm : ∀ X' ∈ Finset.range (2 ^ m),
      ‖(1 : ℂ) - Complex.exp (Complex.I *
        ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
      ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 ≤
      4 * ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 := fun X' _ => by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h2 : ‖(1 : ℂ) - Complex.exp (Complex.I *
        ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤ 2 := by
      calc ‖(1 : ℂ) - _‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp _‖ := norm_sub_le _ _
        _ = 1 + 1 := by
            rw [norm_one, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        _ = 2 := by norm_num
    nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I *
        ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ)))]
  calc ∑ X' ∈ Finset.range (2 ^ m), _
      ≤ ∑ X' ∈ Finset.range (2 ^ m), 4 * ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 :=
        Finset.sum_le_sum hterm
    _ = 4 * ∑ X' ∈ Finset.range (2 ^ m), ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = 4 := by rw [sum_norm_sq_qpeAmp m X hX δ, mul_one]

/-- Interior per-`(X, Y, Z)` error bound for `m ≥ 3` and `3 ≤ X ≤ 2^m - 3` (`X* = min X (2^m - X)`):
the sum over `X' < 2^m` is bounded by `80 / 2^m + 2 / (X* - 2)`. -/
private theorem row_error_interior_le {m X Y : ℕ} (hm : 3 ≤ m)
    (hXlo : 3 ≤ X) (hXhi : X + 3 ≤ 2 ^ m) (hY : Y < 2 ^ m)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ∑ X' ∈ Finset.range (2 ^ m),
      ‖(1 : ℂ) - Complex.exp (Complex.I *
        ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
      ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 ≤
      80 / ((2 ^ m : ℕ) : ℝ) + 2 / ((min X (2 ^ m - X) - 2 : ℕ) : ℝ) := by
  set M : ℕ := 2 ^ m
  have hM8 : 8 ≤ M := by
    have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    simpa [M] using this
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMeven : 2 * (M / 2) = M := by
    have hdvd : 2 ∣ M := by
      have : 2 ^ 1 ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
      simpa [M] using this
    exact Nat.mul_div_cancel' hdvd
  set Xstar : ℕ := min X (M - X)
  have hXstar_ge3 : 3 ≤ Xstar := by omega
  have hXstar_le : Xstar ≤ M / 2 := by omega
  have hXstar_leX : Xstar ≤ X := Nat.min_le_left _ _
  have hXstar_leMX : Xstar ≤ M - X := Nat.min_le_right _ _
  -- Split `Finset.range M` into close (`|X' - X| < Xstar`) and far (`≥ Xstar`).
  let isClose : ℕ → Prop := fun X' => X < X' + Xstar ∧ X' < X + Xstar
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) isClose]
  -- **Part 1: Close sum** (`|X' - X| < Xstar`).
  have hclose : ∑ X' ∈ (Finset.range M).filter isClose,
      ‖(1 : ℂ) - Complex.exp (Complex.I *
        ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
      ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 ≤ 80 / (M : ℝ) := by
    have hphase : ∀ X' : ℕ,
        ‖(1 : ℂ) - Complex.exp (Complex.I *
          ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 ≤
        (4 * π ^ 2 / (M : ℝ) ^ 2) * ((X' : ℝ) - (X : ℝ)) ^ 2 := fun X' => by
      set α : ℝ := 2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ)
      have h1 := norm_one_sub_exp_I_mul_le α
      have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * (α : ℂ))‖ ^ 2 ≤ α ^ 2 := by
        calc ‖(1 : ℂ) - Complex.exp (Complex.I * (α : ℂ))‖ ^ 2
            ≤ |α| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = α ^ 2 := sq_abs α
      refine hsq.trans ?_
      dsimp only [α]
      have hYle : (Y : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hY.le
      have hpow : ((2 ^ (m + m) : ℕ) : ℝ) = (M : ℝ) * (M : ℝ) := by
        simp [M, pow_add]
      rw [hpow]
      have hY2 : (Y : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
      have hcalc : (2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((M : ℝ) * (M : ℝ))) ^ 2 =
          (4 * π ^ 2 / (M : ℝ) ^ 2) * ((Y : ℝ) ^ 2 / (M : ℝ) ^ 2) * ((X' : ℝ) - (X : ℝ)) ^ 2 := by
        field_simp [hMpos.ne']
        ring
      rw [hcalc]
      have hYM : (Y : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hY2
      have hnn : 0 ≤ (4 * π ^ 2 / (M : ℝ) ^ 2) * ((X' : ℝ) - (X : ℝ)) ^ 2 := by positivity
      calc (4 * π ^ 2 / (M : ℝ) ^ 2) * ((Y : ℝ) ^ 2 / (M : ℝ) ^ 2) * ((X' : ℝ) - (X : ℝ)) ^ 2
          = ((Y : ℝ) ^ 2 / (M : ℝ) ^ 2) *
              ((4 * π ^ 2 / (M : ℝ) ^ 2) * ((X' : ℝ) - (X : ℝ)) ^ 2) := by ring
        _ ≤ 1 * ((4 * π ^ 2 / (M : ℝ) ^ 2) * ((X' : ℝ) - (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hYM hnn
        _ = _ := one_mul _
    -- On every close `X'`, `((X' - X)^2) * ‖qpeAmp‖^2 ≤ 1`!
    have hprod_le_one : ∀ X' ∈ (Finset.range M).filter isClose,
        ((X' : ℝ) - (X : ℝ)) ^ 2 * ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 ≤ 1 := by
      intro X' hX'
      have hc := (Finset.mem_filter.mp hX').2
      by_cases h0 : X' = X
      · subst h0; simp
      · by_cases h1 : X' = X + 1
        · subst h1
          have hamp := norm_qpeAmp_le_one m ((X : ℝ) - ((X + 1 : ℕ) : ℝ) + δ)
          have hdiff : (((X + 1 : ℕ) : ℝ) - (X : ℝ)) ^ 2 = 1 := by push_cast; ring
          rw [hdiff, one_mul]
          nlinarith [norm_nonneg (qpeAmp m ((X : ℝ) - ((X + 1 : ℕ) : ℝ) + δ))]
        · -- Either `X' < X` (so `Δ = X' - X ≤ -1`) or `X' ≥ X + 2` (so `Δ ≥ 2`).
          -- In both cases, `|θ| = |(X - X') + δ| ≤ M / 2` and `|X' - X| ≤ 2 * |θ|`!
          set θ : ℝ := (X : ℝ) - (X' : ℝ) + δ
          have hθ_bound : |θ| ≤ (M : ℝ) / 2 := by
            rw [abs_le]
            have hX'lt : (X' : ℝ) ≤ (X : ℝ) + (Xstar : ℝ) - 1 := by
              have : X' + 1 ≤ X + Xstar := hc.2
              have := Nat.cast_le (α := ℝ).mpr this
              push_cast at this; linarith
            have hXlt : (X : ℝ) ≤ (X' : ℝ) + (Xstar : ℝ) - 1 := by
              have : X + 1 ≤ X' + Xstar := hc.1
              have := Nat.cast_le (α := ℝ).mpr this
              push_cast at this; linarith
            have hXstar_r : (Xstar : ℝ) ≤ (M : ℝ) / 2 := by
              have := Nat.cast_le (α := ℝ).mpr hXstar_le
              have hMe : 2 * ((M / 2 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hMeven
              linarith
            constructor <;> linarith
          have hθ_ge : |(X' : ℝ) - (X : ℝ)| ≤ 2 * |θ| := by
            rcases lt_or_gt_of_ne h0 with hlt | hgt
            · -- `X' < X`: `θ = (X - X') + δ ≥ X - X' = |X' - X| > 0`.
              have hge1 : (X' : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast hlt
              have hθpos : 0 < θ := by linarith
              rw [abs_of_neg (by linarith : (X' : ℝ) - (X : ℝ) < 0), abs_of_pos hθpos]
              linarith
            · -- `X' ≥ X + 2`: `|θ| = X' - X - δ ≥ (X' - X) / 2`.
              have hge2 : (X : ℝ) + 2 ≤ (X' : ℝ) := by
                have : X + 2 ≤ X' := by omega
                exact_mod_cast this
              have hθneg : θ < 0 := by linarith
              rw [abs_of_pos (by linarith : 0 < (X' : ℝ) - (X : ℝ)), abs_of_neg hθneg]
              linarith
          have hθ_pos : 0 < |θ| := by
            have hne : (X' : ℝ) - (X : ℝ) ≠ 0 := by
              intro heq; exact h0 (Nat.cast_injective (sub_eq_zero.mp heq))
            have : 0 < |(X' : ℝ) - (X : ℝ)| := abs_pos.mpr hne
            linarith
          have hqpe := norm_qpeAmp_le_inv_two_mul m θ 0
            (by simpa [M] using hθ_pos) (by simpa [M] using hθ_bound)
          simp only [Int.cast_zero, zero_mul, sub_zero] at hqpe
          have hmul : |(X' : ℝ) - (X : ℝ)| * ‖qpeAmp m θ‖ ≤ 1 := by
            calc |(X' : ℝ) - (X : ℝ)| * ‖qpeAmp m θ‖
                ≤ (2 * |θ|) * (1 / (2 * |θ|)) :=
                  mul_le_mul hθ_ge hqpe (norm_nonneg _) (by positivity)
              _ = 1 := by field_simp [hθ_pos.ne']
          have hsq : (|(X' : ℝ) - (X : ℝ)| * ‖qpeAmp m θ‖) ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmul 2
          rwa [mul_pow, sq_abs, one_pow] at hsq
    have hcard : ((Finset.range M).filter isClose).card ≤ M := by
      calc ((Finset.range M).filter isClose).card
          ≤ (Finset.range M).card := Finset.card_filter_le _ _
        _ = M := Finset.card_range M
    have hpi : 4 * π ^ 2 ≤ 80 := by
      have h := Real.pi_lt_four
      nlinarith [Real.pi_pos]
    calc ∑ X' ∈ (Finset.range M).filter isClose, _
        ≤ ∑ X' ∈ (Finset.range M).filter isClose,
            (4 * π ^ 2 / (M : ℝ) ^ 2) *
              (((X' : ℝ) - (X : ℝ)) ^ 2 * ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2) := by
          refine Finset.sum_le_sum fun X' _ => ?_
          have hp := hphase X'
          have hnn : 0 ≤ ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 := sq_nonneg _
          have := mul_le_mul_of_nonneg_right hp hnn
          linarith
      _ ≤ ∑ _X' ∈ (Finset.range M).filter isClose, (4 * π ^ 2 / (M : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun X' hX' => ?_
          have h1 := hprod_le_one X' hX'
          have hnn : 0 ≤ 4 * π ^ 2 / (M : ℝ) ^ 2 := by positivity
          nlinarith
      _ = (((Finset.range M).filter isClose).card : ℝ) * (4 * π ^ 2 / (M : ℝ) ^ 2) := by
          simp
      _ ≤ (M : ℝ) * (80 / (M : ℝ) ^ 2) := by
          have hcr : (((Finset.range M).filter isClose).card : ℝ) ≤ (M : ℝ) :=
            Nat.cast_le.mpr hcard
          have h1 : 4 * π ^ 2 / (M : ℝ) ^ 2 ≤ 80 / (M : ℝ) ^ 2 := by gcongr
          exact mul_le_mul hcr h1 (by positivity) (by positivity)
      _ = 80 / (M : ℝ) := by field_simp [hMpos.ne']
  -- **Part 2: Far sum** (`|X' - X| ≥ Xstar`).
  have hfar : ∑ X' ∈ (Finset.range M).filter (fun X' => ¬ isClose X'),
      ‖(1 : ℂ) - Complex.exp (Complex.I *
        ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
      ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 ≤ 2 / ((Xstar - 2 : ℕ) : ℝ) := by
    -- Bound phase factor by `4`.
    have h4 : ∀ X' ∈ (Finset.range M).filter (fun X' => ¬ isClose X'),
        ‖(1 : ℂ) - Complex.exp (Complex.I *
          ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
        ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 ≤
        4 * ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 := fun X' _ => by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h2 : ‖(1 : ℂ) - Complex.exp (Complex.I *
          ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤ 2 := by
        calc ‖(1 : ℂ) - _‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp _‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_one, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
          _ = 2 := by norm_num
      nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I *
          ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ)))]
    -- Map each far `X'` injectively to `r = (X' + M - X) % M ∈ [Xstar, M - Xstar]`.
    let rMap : ℕ → ℕ := fun X' => if X ≤ X' then X' - X else M + X' - X
    have hr_mem : ∀ X' ∈ (Finset.range M).filter (fun X' => ¬ isClose X'),
        rMap X' ∈ Finset.Icc Xstar (M - Xstar) := by
      intro X' hX'
      have hlt : X' < M := Finset.mem_range.mp (Finset.mem_filter.mp hX').1
      have hnot : ¬ (X < X' + Xstar ∧ X' < X + Xstar) := (Finset.mem_filter.mp hX').2
      simp only [Finset.mem_Icc, rMap]
      split_ifs with hle <;> omega
    have hr_inj : Set.InjOn rMap ((Finset.range M).filter (fun X' => ¬ isClose X')) := by
      intro a ha b hb heq
      have hal : a < M := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hbl : b < M := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      simp only [rMap] at heq
      split_ifs at heq <;> omega
    -- Bound `‖qpeAmp m (X - X' + δ)‖²` in terms of `r = rMap X'`:
    -- If `r ≤ M / 2`, `‖qpeAmp‖² ≤ 1 / (4 * (r - 1)^2)`;
    -- If `r > M / 2`, `‖qpeAmp‖² ≤ 1 / (4 * (M - r)^2)`.
    have hqpe_r : ∀ X' ∈ (Finset.range M).filter (fun X' => ¬ isClose X'),
        4 * ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 ≤
          if rMap X' ≤ M / 2 then (((rMap X' - 1 : ℕ) : ℝ) ^ 2)⁻¹
          else (((M - rMap X' : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro X' hX'
      have hrI := Finset.mem_Icc.mp (hr_mem X' hX')
      have hlt : X' < M := Finset.mem_range.mp (Finset.mem_filter.mp hX').1
      set r := rMap X'
      have hr_mod : ∃ q : ℤ, ((X : ℝ) - (X' : ℝ) + δ) - (q : ℝ) * (M : ℝ) = -(r : ℝ) + δ := by
        by_cases hle : X ≤ X'
        · refine ⟨0, ?_⟩
          have hr_eq : r = X' - X := by dsimp only [r, rMap]; exact ite_eq_left hle
          rw [hr_eq, Nat.cast_sub hle]
          simp
        · refine ⟨1, ?_⟩
          have hr_eq : r = M + X' - X := by dsimp only [r, rMap]; exact ite_eq_right hle
          have hle2 : X ≤ M + X' := by omega
          rw [hr_eq, Nat.cast_sub hle2, Nat.cast_add]
          push_cast; ring
      obtain ⟨q, hq⟩ := hr_mod
      by_cases hhalf : r ≤ M / 2
      · rw [ite_eq_left hhalf]
        have hdist_eq : ((X : ℝ) - (X' : ℝ) + δ) - (q : ℝ) * (M : ℝ) = -((r : ℝ) - δ) := by
          linarith
        have hr_ge : (r : ℝ) - δ ≥ ((r - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
        have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have habs : |((X : ℝ) - (X' : ℝ) + δ) - (q : ℝ) * (M : ℝ)| = (r : ℝ) - δ := by
          rw [hdist_eq, abs_neg, abs_of_pos (by linarith)]
        have habs_le : |((X : ℝ) - (X' : ℝ) + δ) - (q : ℝ) * (M : ℝ)| ≤ (M : ℝ) / 2 := by
          rw [habs]
          have hMe : 2 * ((M / 2 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hMeven
          have : (r : ℝ) ≤ (M / 2 : ℕ) := Nat.cast_le.mpr hhalf
          linarith
        have hqpe := norm_qpeAmp_le_inv_two_mul m ((X : ℝ) - (X' : ℝ) + δ) q
          (by rw [habs]; linarith) habs_le
        rw [habs] at hqpe
        have hle1 : ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ≤ 1 / (2 * ((r - 1 : ℕ) : ℝ)) := by
          refine hqpe.trans ?_
          gcongr
        have hsq : ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 ≤
            (1 / (2 * ((r - 1 : ℕ) : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle1 2
        calc 4 * ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2
            ≤ 4 * (1 / (2 * ((r - 1 : ℕ) : ℝ))) ^ 2 := by gcongr
          _ = (((r - 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp [hr1_pos.ne']; ring
      · rw [ite_eq_right hhalf]
        have hdist_eq : ((X : ℝ) - (X' : ℝ) + δ) - ((q - 1 : ℤ) : ℝ) * (M : ℝ) =
            ((M - r : ℕ) : ℝ) + δ := by
          have hrle : r ≤ M := by omega
          rw [Nat.cast_sub hrle]
          push_cast; linarith
        have hMr_pos : (0 : ℝ) < ((M - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have habs : |((X : ℝ) - (X' : ℝ) + δ) - ((q - 1 : ℤ) : ℝ) * (M : ℝ)| =
            ((M - r : ℕ) : ℝ) + δ := by
          rw [hdist_eq, abs_of_pos (by linarith)]
        have habs_le : |((X : ℝ) - (X' : ℝ) + δ) - ((q - 1 : ℤ) : ℝ) * (M : ℝ)| ≤ (M : ℝ) / 2 := by
          rw [habs]
          have hMe : 2 * ((M / 2 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hMeven
          have hMr_le : M - r + 1 ≤ M / 2 := by omega
          have : ((M - r : ℕ) : ℝ) + 1 ≤ (M / 2 : ℕ) := by exact_mod_cast hMr_le
          linarith
        have hqpe := norm_qpeAmp_le_inv_two_mul m ((X : ℝ) - (X' : ℝ) + δ) (q - 1)
          (by rw [habs]; linarith) habs_le
        rw [habs] at hqpe
        have hle1 : ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ≤ 1 / (2 * ((M - r : ℕ) : ℝ)) := by
          refine hqpe.trans ?_
          gcongr; linarith
        have hsq : ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 ≤
            (1 / (2 * ((M - r : ℕ) : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle1 2
        calc 4 * ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2
            ≤ 4 * (1 / (2 * ((M - r : ℕ) : ℝ))) ^ 2 := by gcongr
          _ = (((M - r : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp [hMr_pos.ne']; ring
    -- Sum over `r ∈ Icc Xstar (M - Xstar)` by splitting at `M / 2`.
    let g : ℕ → ℝ := fun r =>
      if r ≤ M / 2 then (((r - 1 : ℕ) : ℝ) ^ 2)⁻¹ else (((M - r : ℕ) : ℝ) ^ 2)⁻¹
    have hsum_r : ∑ X' ∈ (Finset.range M).filter (fun X' => ¬ isClose X'), g (rMap X') ≤
        ∑ r ∈ Finset.Icc Xstar (M - Xstar), g r := by
      rw [← Finset.sum_image (f := g) (g := rMap) (fun a ha b hb h => hr_inj ha hb h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr hr_mem) (fun r _ _ => by dsimp [g]; split_ifs <;> positivity)
    have hsplitI : Finset.Icc Xstar (M - Xstar) =
        Finset.Ico Xstar (M / 2 + 1) ∪ Finset.Ico (M / 2 + 1) (M - Xstar + 1) := by
      have h1 : Xstar ≤ M / 2 + 1 := by omega
      have h2 : M / 2 + 1 ≤ M - Xstar + 1 := by omega
      rw [Finset.Ico_union_Ico_eq_Ico h1 h2]
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hdisjI :
        Disjoint (Finset.Ico Xstar (M / 2 + 1)) (Finset.Ico (M / 2 + 1) (M - Xstar + 1)) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    have hleft : ∑ r ∈ Finset.Ico Xstar (M / 2 + 1), g r ≤ ((Xstar - 2 : ℕ) : ℝ)⁻¹ := by
      have heq : ∑ r ∈ Finset.Ico Xstar (M / 2 + 1), g r =
          ∑ j ∈ Finset.Ico (Xstar - 1) (M / 2), ((j : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_bij (fun r _ => r - 1)
          (fun r hr => by simp only [Finset.mem_Ico] at hr ⊢; omega)
          (fun r₁ hr₁ r₂ hr₂ h => by simp only [Finset.mem_Ico] at hr₁ hr₂; omega)
          (fun j hj => ⟨j + 1, by simp only [Finset.mem_Ico] at hj ⊢; omega, by omega⟩)
          (fun r hr => by
            have hle : r ≤ M / 2 := by have := (Finset.mem_Ico.mp hr).2; omega
            simp [g, hle])
      rw [heq]
      have hsub : Xstar - 1 - 1 = Xstar - 2 := by omega
      simpa [hsub] using sum_inv_sq_Ico_le (a := Xstar - 1) (b := M / 2) (by omega)
    have hright : ∑ r ∈ Finset.Ico (M / 2 + 1) (M - Xstar + 1), g r ≤ ((Xstar - 2 : ℕ) : ℝ)⁻¹ := by
      have heq : ∑ r ∈ Finset.Ico (M / 2 + 1) (M - Xstar + 1), g r =
          ∑ j ∈ Finset.Ico Xstar (M / 2), ((j : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_bij (fun r _ => M - r)
          (fun r hr => by simp only [Finset.mem_Ico] at hr ⊢; omega)
          (fun r₁ hr₁ r₂ hr₂ h => by simp only [Finset.mem_Ico] at hr₁ hr₂; omega)
          (fun j hj => ⟨M - j, by simp only [Finset.mem_Ico] at hj ⊢; omega, by
            simp only [Finset.mem_Ico] at hj; omega⟩)
          (fun r hr => by
            have hgt : ¬ (r ≤ M / 2) := by have := (Finset.mem_Ico.mp hr).1; omega
            simp [g, hgt])
      rw [heq]
      refine (sum_inv_sq_Ico_le (a := Xstar) (b := M / 2) (by omega)).trans ?_
      exact inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
    calc ∑ X' ∈ (Finset.range M).filter (fun X' => ¬ isClose X'), _
        ≤ ∑ X' ∈ (Finset.range M).filter (fun X' => ¬ isClose X'),
            4 * ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + δ)‖ ^ 2 := Finset.sum_le_sum h4
      _ ≤ ∑ X' ∈ (Finset.range M).filter (fun X' => ¬ isClose X'), g (rMap X') :=
          Finset.sum_le_sum hqpe_r
      _ ≤ ∑ r ∈ Finset.Icc Xstar (M - Xstar), g r := hsum_r
      _ = ∑ r ∈ Finset.Ico Xstar (M / 2 + 1), g r +
            ∑ r ∈ Finset.Ico (M / 2 + 1) (M - Xstar + 1), g r := by
          rw [hsplitI, Finset.sum_union hdisjI]
      _ ≤ ((Xstar - 2 : ℕ) : ℝ)⁻¹ + ((Xstar - 2 : ℕ) : ℝ)⁻¹ := add_le_add hleft hright
      _ = 2 / ((Xstar - 2 : ℕ) : ℝ) := by ring
  exact add_le_add hclose hfar

/-! ### Main Theorem: Lemma 2 (`lem:commutation-error`) -/

/-- **Lemma 2 (Optimistic commutation of phase gates, general `(m, m, r)` form)**:
For any `m ≥ 1` and `r : ℕ`, the squared Frobenius error between `commW m r` and `commW' m r`
on `2m + r` qubits satisfies `‖W - W'‖_F² ≤ 104 * m * 2^(m + r)`. -/
theorem commutation_frobenius_sq_le {m r : ℕ} (hm : 1 ≤ m) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
        (Qubits (m + m + r)) (Qubits (m + m + r))
        ((unitaryEquiv (commW m r)).toLinearMap - (unitaryEquiv (commW' m r)).toLinearMap) ^ 2 ≤
      104 * (m : ℝ) * (2 : ℝ) ^ (m + r) := by
  set M : ℕ := 2 ^ m
  set R : ℕ := 2 ^ r
  -- Express squared Frobenius norm as sum of squared entrywise differences.
  have hcard : Fintype.card (Fin (m + m + r) → Bool) = 2 ^ (m + m + r) := by
    simp [Fintype.card_pi]
  have hfro_eq : TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
        (Qubits (m + m + r)) (Qubits (m + m + r))
        ((unitaryEquiv (commW m r)).toLinearMap - (unitaryEquiv (commW' m r)).toLinearMap) ^ 2 =
      ∑ x : Fin (m + m + r) → Bool, ∑ y : Fin (m + m + r) → Bool,
        ‖(commW m r : Matrix _ _ ℂ) y x - (commW' m r : Matrix _ _ ℂ) y x‖ ^ 2 := by
    let b := EuclideanSpace.basisFun (Fin (m + m + r) → Bool) ℂ
    rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ‖unitaryEquiv (commW m r) (b x) - unitaryEquiv (commW' m r) (b x)‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : (unitaryEquiv (commW m r) (b x)).ofLp y = (commW m r : Matrix _ _ ℂ) y x := by
      change Matrix.mulVec (commW m r : Matrix _ _ ℂ) (b x).ofLp y = _
      simp [b, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
    have h2 : (unitaryEquiv (commW' m r) (b x)).ofLp y = (commW' m r : Matrix _ _ ℂ) y x := by
      change Matrix.mulVec (commW' m r : Matrix _ _ ℂ) (b x).ofLp y = _
      simp [b, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]
    simp only [PiLp.sub_apply, h1, h2]
  rw [hfro_eq]
  -- Case split on `m ≤ 2` vs `m ≥ 3`.
  by_cases hm3 : m < 3
  · -- For `m ∈ {1, 2}`, `M ≤ 4`, so trivial unitary bound suffices.
    have h4 := frobeniusErrorSq_le_four (unitaryEquiv (commW' m r)) (unitaryEquiv (commW m r))
    rw [frobeniusErrorSq_unitaryEquiv_eq_sum] at h4
    have hpos : (0 : ℝ) < ((2 ^ (m + m + r) : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hpos] at h4
    refine h4.trans ?_
    have hM4 : (2 : ℝ) ^ m ≤ 4 := by
      have : 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpow : ((2 ^ (m + m + r) : ℕ) : ℝ) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m + r) := by
      push_cast; rw [← pow_add]; congr 1; omega
    rw [hpow]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m + r)]
  · push Not at hm3
    -- Reduce the double sum over `(x, y)` to a 4-fold sum over `Z < R, Y < M, X < M, X' < M`.
    have hreduce : ∑ x : Fin (m + m + r) → Bool, ∑ y : Fin (m + m + r) → Bool,
        ‖(commW m r : Matrix _ _ ℂ) y x - (commW' m r : Matrix _ _ ℂ) y x‖ ^ 2 =
      ∑ Z ∈ Finset.range R, ∑ Y ∈ Finset.range M, ∑ X ∈ Finset.range M, ∑ X' ∈ Finset.range M,
        ‖(1 : ℂ) - Complex.exp (Complex.I *
          ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
        ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + (Z : ℝ) / (R : ℝ))‖ ^ 2 := by
      let T := (Fin m → Bool) × (Fin m → Bool) × (Fin r → Bool)
      let F : T → T → ℝ := fun x y =>
        if splitBlock0 ((threeBlockEquiv m r).symm y) =
            splitBlock0 ((threeBlockEquiv m r).symm x) ∧
          splitBlock2 ((threeBlockEquiv m r).symm y) =
            splitBlock2 ((threeBlockEquiv m r).symm x) then
          ‖(1 : ℂ) - Complex.exp (Complex.I *
            ((2 * π * (bitsToNatLittle (splitBlock0 ((threeBlockEquiv m r).symm x)) : ℝ) *
              ((bitsToNatBig (splitBlock1 ((threeBlockEquiv m r).symm y)) : ℝ) -
                (bitsToNatBig (splitBlock1 ((threeBlockEquiv m r).symm x)) : ℝ)) /
              ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
          ‖qpeAmp m ((bitsToNatBig (splitBlock1 ((threeBlockEquiv m r).symm x)) : ℝ) -
            (bitsToNatBig (splitBlock1 ((threeBlockEquiv m r).symm y)) : ℝ) +
            (bitsToNatBig (splitBlock2 ((threeBlockEquiv m r).symm x)) : ℝ) / (2 ^ r : ℕ))‖ ^ 2
        else 0
      simp_rw [commW_sub_commW'_norm_sq]
      rw [← Fintype.sum_equiv (threeBlockEquiv m r).symm _ _ (fun _ => rfl)]
      simp_rw [← Fintype.sum_equiv (threeBlockEquiv m r).symm _ _ (fun _ => rfl)]
      change ∑ x : T, ∑ y : T, F x y = _
      rw [Fintype.sum_prod_type]
      have hinner : ∀ (b₀ b₁ : Fin m → Bool) (b₂ : Fin r → Bool),
          ∑ y : T, F (b₀, b₁, b₂) y =
          ∑ y₁ : Fin m → Bool,
            ‖(1 : ℂ) - Complex.exp (Complex.I *
              ((2 * π * (bitsToNatLittle b₀ : ℝ) *
                ((bitsToNatBig y₁ : ℝ) - (bitsToNatBig b₁ : ℝ)) /
                ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
            ‖qpeAmp m ((bitsToNatBig b₁ : ℝ) - (bitsToNatBig y₁ : ℝ) +
              (bitsToNatBig b₂ : ℝ) / (2 ^ r : ℕ))‖ ^ 2 := by
        intro b₀ b₁ b₂
        rw [Fintype.sum_prod_type]
        have h2 : ∀ y₀ : Fin m → Bool,
            ∑ p : (Fin m → Bool) × (Fin r → Bool), F (b₀, b₁, b₂) (y₀, p) =
            ∑ y₁ : Fin m → Bool, ∑ y₂ : Fin r → Bool, F (b₀, b₁, b₂) (y₀, y₁, y₂) :=
          fun y₀ => Fintype.sum_prod_type _
        simp_rw [h2]
        have hproj : ∀ (a b : Fin m → Bool) (c : Fin r → Bool),
            splitBlock0 ((threeBlockEquiv m r).symm (a, b, c)) = a ∧
            splitBlock1 ((threeBlockEquiv m r).symm (a, b, c)) = b ∧
            splitBlock2 ((threeBlockEquiv m r).symm (a, b, c)) = c := fun a b c => by
          have hs := (threeBlockEquiv m r).apply_symm_apply (a, b, c)
          exact ⟨congrArg Prod.fst hs, congrArg (fun t => t.2.1) hs, congrArg (fun t => t.2.2) hs⟩
        rw [Finset.sum_eq_single b₀]
        · refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_eq_single b₂]
          · obtain ⟨h0a, h1a, h2a⟩ := hproj b₀ y₁ b₂
            obtain ⟨h0b, h1b, h2b⟩ := hproj b₀ b₁ b₂
            simp [F, h0a, h1a, h2a, h0b, h1b, h2b]
          · intro y₂ _ hy₂
            obtain ⟨_, _, h2a⟩ := hproj b₀ y₁ y₂
            obtain ⟨_, _, h2b⟩ := hproj b₀ b₁ b₂
            dsimp only [F]; rw [h2a, h2b, ite_eq_right (fun h => hy₂ h.2)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y₀ _ hy₀
          refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
          obtain ⟨h0a, _, _⟩ := hproj y₀ y₁ y₂
          obtain ⟨h0b, _, _⟩ := hproj b₀ b₁ b₂
          dsimp only [F]; rw [h0a, h0b, ite_eq_right (fun h => hy₀ h.1)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have houter : ∀ b₀ : Fin m → Bool,
          ∑ p : (Fin m → Bool) × (Fin r → Bool), ∑ y : T, F (b₀, p) y =
          ∑ b₁ : Fin m → Bool, ∑ b₂ : Fin r → Bool,
            ∑ y₁ : Fin m → Bool,
              ‖(1 : ℂ) - Complex.exp (Complex.I *
                ((2 * π * (bitsToNatLittle b₀ : ℝ) *
                  ((bitsToNatBig y₁ : ℝ) - (bitsToNatBig b₁ : ℝ)) /
                  ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
              ‖qpeAmp m ((bitsToNatBig b₁ : ℝ) - (bitsToNatBig y₁ : ℝ) +
                (bitsToNatBig b₂ : ℝ) / (2 ^ r : ℕ))‖ ^ 2 := fun b₀ => by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => hinner b₀ b₁ b₂
      simp_rw [houter]
      -- Reorder sums to `b₂`, `b₀`, `b₁`, `y₁` and biject each to `Finset.range`.
      have hbijBig : ∀ (k : ℕ) (f : ℕ → ℝ),
          ∑ b : Fin k → Bool, f (bitsToNatBig b) = ∑ t ∈ Finset.range (2 ^ k), f t := by
        intro k f
        refine Finset.sum_bij (fun b _ => bitsToNatBig b)
          (fun b _ => Finset.mem_range.mpr (bitsToNatBig_lt b))
          (fun a _ b _ h => by
            have : NeZero (2 ^ k) := ⟨by positivity⟩
            apply (bitsEquivZModBig k).injective
            apply ZMod.val_injective
            rwa [bitsEquivZModBig_val, bitsEquivZModBig_val])
          (fun t ht => by
            have : NeZero (2 ^ k) := ⟨by positivity⟩
            refine ⟨(bitsEquivZModBig k).symm (t : ZMod (2 ^ k)), Finset.mem_univ _, ?_⟩
            rw [← bitsEquivZModBig_val, (bitsEquivZModBig k).apply_symm_apply,
              ZMod.val_natCast_of_lt (Finset.mem_range.mp ht)])
          (fun _ _ => rfl)
      have hbijLit : ∀ (k : ℕ) (f : ℕ → ℝ),
          ∑ b : Fin k → Bool, f (bitsToNatLittle b) = ∑ t ∈ Finset.range (2 ^ k), f t := by
        intro k f
        refine Finset.sum_bij (fun b _ => bitsToNatLittle b)
          (fun b _ => Finset.mem_range.mpr (bitsToNatLittle_lt b))
          (fun a _ b _ h => by
            rw [← natToBitsLittle_bitsToNatLittle a, ← natToBitsLittle_bitsToNatLittle b, h])
          (fun t ht => ⟨natToBitsLittle k t, Finset.mem_univ _,
            bitsToNatLittle_natToBitsLittle k (Finset.mem_range.mp ht)⟩)
          (fun _ _ => rfl)
      let g : ℕ → ℕ → ℕ → ℕ → ℝ := fun Y X Z X' =>
        ‖(1 : ℂ) - Complex.exp (Complex.I *
          ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) /
            ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
        ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + (Z : ℝ) / (R : ℝ))‖ ^ 2
      change ∑ b₀ : Fin m → Bool, ∑ b₁ : Fin m → Bool, ∑ b₂ : Fin r → Bool, ∑ y₁ : Fin m → Bool,
          g (bitsToNatLittle b₀) (bitsToNatBig b₁) (bitsToNatBig b₂) (bitsToNatBig y₁) =
        ∑ Z ∈ Finset.range R, ∑ Y ∈ Finset.range M, ∑ X ∈ Finset.range M, ∑ X' ∈ Finset.range M,
          g Y X Z X'
      have h3 : ∀ (b₀ b₁ : Fin m → Bool) (b₂ : Fin r → Bool),
          ∑ y₁ : Fin m → Bool,
            g (bitsToNatLittle b₀) (bitsToNatBig b₁) (bitsToNatBig b₂) (bitsToNatBig y₁) =
          ∑ X' ∈ Finset.range M,
            g (bitsToNatLittle b₀) (bitsToNatBig b₁) (bitsToNatBig b₂) X' :=
        fun b₀ b₁ b₂ => hbijBig m
          (fun X' => g (bitsToNatLittle b₀) (bitsToNatBig b₁) (bitsToNatBig b₂) X')
      have h2 : ∀ (b₀ b₁ : Fin m → Bool),
          ∑ b₂ : Fin r → Bool, ∑ X' ∈ Finset.range M,
            g (bitsToNatLittle b₀) (bitsToNatBig b₁) (bitsToNatBig b₂) X' =
          ∑ Z ∈ Finset.range R, ∑ X' ∈ Finset.range M,
            g (bitsToNatLittle b₀) (bitsToNatBig b₁) Z X' :=
        fun b₀ b₁ => hbijBig r
          (fun Z => ∑ X' ∈ Finset.range M, g (bitsToNatLittle b₀) (bitsToNatBig b₁) Z X')
      have h1 : ∀ (b₀ : Fin m → Bool),
          ∑ b₁ : Fin m → Bool, ∑ Z ∈ Finset.range R, ∑ X' ∈ Finset.range M,
            g (bitsToNatLittle b₀) (bitsToNatBig b₁) Z X' =
          ∑ X ∈ Finset.range M, ∑ Z ∈ Finset.range R, ∑ X' ∈ Finset.range M,
            g (bitsToNatLittle b₀) X Z X' :=
        fun b₀ => hbijBig m
          (fun X => ∑ Z ∈ Finset.range R, ∑ X' ∈ Finset.range M, g (bitsToNatLittle b₀) X Z X')
      simp_rw [h3, h2, h1]
      rw [hbijLit m (fun Y => ∑ X ∈ Finset.range M, ∑ Z ∈ Finset.range R,
        ∑ X' ∈ Finset.range M, g Y X Z X')]
      have hsw : ∀ Y ∈ Finset.range M,
          ∑ X ∈ Finset.range M, ∑ Z ∈ Finset.range R, ∑ X' ∈ Finset.range M, g Y X Z X' =
          ∑ Z ∈ Finset.range R, ∑ X ∈ Finset.range M, ∑ X' ∈ Finset.range M, g Y X Z X' :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hsw, Finset.sum_comm]
    rw [hreduce]
    -- For each fixed `Z < R` and `Y < M`, bound the sum over `X < M` by `104 * m`!
    have hZY : ∀ Z ∈ Finset.range R, ∀ Y ∈ Finset.range M,
        ∑ X ∈ Finset.range M, ∑ X' ∈ Finset.range M,
          ‖(1 : ℂ) - Complex.exp (Complex.I *
            ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) / ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
          ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + (Z : ℝ) / (R : ℝ))‖ ^ 2 ≤ 104 * (m : ℝ) := by
      intro Z hZ Y hY
      have hZlt : Z < R := Finset.mem_range.mp hZ
      have hYlt : Y < M := Finset.mem_range.mp hY
      have hδ0 : 0 ≤ (Z : ℝ) / (R : ℝ) := by positivity
      have hδ1 : (Z : ℝ) / (R : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast hZlt
      have hM8 : 8 ≤ M := by
        have : 2 ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm3
        simpa [M] using this
      -- Split `X ∈ [0, M)` into boundary (≤ 5 values) and interior `3 ≤ X ≤ M - 3`.
      let isInt : ℕ → Prop := fun X => 3 ≤ X ∧ X + 3 ≤ M
      classical
      let f : ℕ → ℕ → ℝ := fun X X' =>
        ‖(1 : ℂ) - Complex.exp (Complex.I *
          ((2 * π * (Y : ℝ) * ((X' : ℝ) - (X : ℝ)) /
            ((2 ^ (m + m) : ℕ) : ℝ) : ℝ) : ℂ))‖ ^ 2 *
        ‖qpeAmp m ((X : ℝ) - (X' : ℝ) + (Z : ℝ) / (R : ℝ))‖ ^ 2
      change ∑ X ∈ Finset.range M, ∑ X' ∈ Finset.range M, f X X' ≤ 104 * (m : ℝ)
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) isInt]
      -- Boundary sum: at most 5 values, each `≤ 4`, total `≤ 20`.
      have hbd_card : ((Finset.range M).filter (fun X => ¬ isInt X)).card ≤ 5 := by
        have hsub : (Finset.range M).filter (fun X => ¬ isInt X) ⊆
            {0, 1, 2, M - 2, M - 1} := by
          intro X hX
          simp only [Finset.mem_filter, Finset.mem_range, isInt, not_and_or, not_le] at hX
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        refine (Finset.card_le_card hsub).trans ?_
        have h1 := Finset.card_insert_le 0 ({1, 2, M - 2, M - 1} : Finset ℕ)
        have h2 := Finset.card_insert_le 1 ({2, M - 2, M - 1} : Finset ℕ)
        have h3 := Finset.card_insert_le 2 ({M - 2, M - 1} : Finset ℕ)
        have h4 := Finset.card_insert_le (M - 2) ({M - 1} : Finset ℕ)
        simp only [Finset.card_singleton] at h4
        omega
      have hbd : ∑ X ∈ (Finset.range M).filter (fun X => ¬ isInt X),
          ∑ X' ∈ Finset.range M, f X X' ≤ 20 := by
        calc ∑ X ∈ (Finset.range M).filter (fun X => ¬ isInt X), ∑ X' ∈ Finset.range M, f X X'
            ≤ ∑ _X ∈ (Finset.range M).filter (fun X => ¬ isInt X), (4 : ℝ) :=
              Finset.sum_le_sum fun X hX =>
                row_error_le_four m X Y (Finset.mem_range.mp (Finset.mem_filter.mp hX).1) _
          _ = (((Finset.range M).filter (fun X => ¬ isInt X)).card : ℝ) * 4 := by simp
          _ ≤ 5 * 4 := by gcongr; exact_mod_cast hbd_card
          _ = 20 := by norm_num
      -- Interior sum: `∑ (80 / M + 2 / (X* - 2)) ≤ 80 + 4 * m`.
      have hint_sum : ∑ X ∈ (Finset.range M).filter isInt,
          ∑ X' ∈ Finset.range M, f X X' ≤ 80 + 4 * (m : ℝ) := by
        have h1 : ∑ X ∈ (Finset.range M).filter isInt, ∑ X' ∈ Finset.range M, f X X' ≤
            ∑ X ∈ (Finset.range M).filter isInt,
              (80 / (M : ℝ) + 2 / ((min X (M - X) - 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun X hX => by
            have hXi := (Finset.mem_filter.mp hX).2
            exact row_error_interior_le hm3 hXi.1 hXi.2 hYlt hδ0 hδ1
        rw [Finset.sum_add_distrib] at h1
        have hconst : ∑ _X ∈ (Finset.range M).filter isInt, (80 / (M : ℝ)) ≤ 80 := by
          have hc : (((Finset.range M).filter isInt).card : ℝ) ≤ (M : ℝ) :=
            Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))
          have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
          calc ∑ _X ∈ (Finset.range M).filter isInt, (80 / (M : ℝ))
              = (((Finset.range M).filter isInt).card : ℝ) * (80 / (M : ℝ)) := by simp
            _ ≤ (M : ℝ) * (80 / (M : ℝ)) := by gcongr
            _ = 80 := by field_simp [hMpos.ne']
        have hharm : ∑ X ∈ (Finset.range M).filter isInt,
            (2 / ((min X (M - X) - 2 : ℕ) : ℝ)) ≤ 4 * (m : ℝ) := by
          have hMe : 2 * (M / 2) = M :=
            Nat.mul_div_cancel' (by simpa [M] using Nat.pow_dvd_pow 2 (by omega : 1 ≤ m))
          have hfilt_eq : (Finset.range M).filter isInt = Finset.Ico 3 (M - 2) := by
            ext X; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, isInt]; omega
          rw [hfilt_eq, (Finset.Ico_union_Ico_eq_Ico (by omega : 3 ≤ M / 2 + 1)
              (by omega : M / 2 + 1 ≤ M - 2)).symm,
            Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
          have hL : ∑ X ∈ Finset.Ico 3 (M / 2 + 1), (2 / ((min X (M - X) - 2 : ℕ) : ℝ)) ≤
              2 * (m : ℝ) := by
            have hrew : ∑ X ∈ Finset.Ico 3 (M / 2 + 1), (2 / ((min X (M - X) - 2 : ℕ) : ℝ)) =
                2 * ∑ j ∈ Finset.Ico 1 (M / 2 - 1), ((j : ℝ))⁻¹ := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun X _ => X - 2)
                (fun X hX => by simp only [Finset.mem_Ico] at hX ⊢; omega)
                (fun X₁ h₁ X₂ h₂ h => by simp only [Finset.mem_Ico] at h₁ h₂; omega)
                (fun j hj => ⟨j + 2, by simp only [Finset.mem_Ico] at hj ⊢; omega, by omega⟩)
                (fun X hX => by
                  have hmin : min X (M - X) = X := by
                    simp only [Finset.mem_Ico] at hX; omega
                  rw [hmin, div_eq_mul_inv])
            rw [hrew]
            have hsub : Finset.Ico 1 (M / 2 - 1) ⊆ Finset.Ico 1 (2 ^ m) :=
              Finset.Ico_subset_Ico_right (by omega)
            have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => by positivity)).trans (harmonic_sum_lt_pow_two_le m)
            linarith
          have hR : ∑ X ∈ Finset.Ico (M / 2 + 1) (M - 2), (2 / ((min X (M - X) - 2 : ℕ) : ℝ)) ≤
              2 * (m : ℝ) := by
            have hrew : ∑ X ∈ Finset.Ico (M / 2 + 1) (M - 2),
                (2 / ((min X (M - X) - 2 : ℕ) : ℝ)) =
                2 * ∑ j ∈ Finset.Ico 1 (M / 2 - 2), ((j : ℝ))⁻¹ := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun X _ => M - X - 2)
                (fun X hX => by simp only [Finset.mem_Ico] at hX ⊢; omega)
                (fun X₁ h₁ X₂ h₂ h => by simp only [Finset.mem_Ico] at h₁ h₂; omega)
                (fun j hj => ⟨M - j - 2, by simp only [Finset.mem_Ico] at hj ⊢; omega, by
                  simp only [Finset.mem_Ico] at hj; omega⟩)
                (fun X hX => by
                  rw [show min X (M - X) = M - X by simp only [Finset.mem_Ico] at hX; omega,
                    div_eq_mul_inv])
            rw [hrew]
            have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_right (by omega : M / 2 - 2 ≤ 2 ^ m))
              (fun _ _ _ => by positivity)).trans (harmonic_sum_lt_pow_two_le m)
            linarith
          linarith
        linarith
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc ∑ Z ∈ Finset.range R, ∑ Y ∈ Finset.range M, ∑ X ∈ Finset.range M, ∑ X' ∈ Finset.range M, _
        ≤ ∑ _Z ∈ Finset.range R, ∑ _Y ∈ Finset.range M, (104 * (m : ℝ)) :=
          Finset.sum_le_sum fun Z hZ => Finset.sum_le_sum fun Y hY => hZY Z hZ Y hY
      _ = (R : ℝ) * ((M : ℝ) * (104 * (m : ℝ))) := by simp
      _ = 104 * (m : ℝ) * (2 : ℝ) ^ (m + r) := by
          simp only [R, M]; push_cast; rw [pow_add]; ring

/-- **Lemma 2 (Optimistic commutation of phase gates, `lem:commutation-error`, `3m`-qubit form)**:
For `W = commW m m` and `W' = commW' m m` on `3m` qubits (`m ≥ 1`), `‖W - W'‖_F² ≤ 104 m 2^(2m)`. -/
theorem commutation_frobenius_error_3m {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
        (Qubits (m + m + m)) (Qubits (m + m + m))
        ((unitaryEquiv (commW m m)).toLinearMap - (unitaryEquiv (commW' m m)).toLinearMap) ^ 2 ≤
      104 * (m : ℝ) * (2 : ℝ) ^ (2 * m) := by
  have h := commutation_frobenius_sq_le (r := m) hm; rwa [two_mul]

/-- Normalized squared Frobenius error: `(2^(2m+r))⁻¹ ‖W - W'‖_F² ≤ 104 m / 2^m`. -/
theorem commutation_normalized_frobenius_le {m r : ℕ} (hm : 1 ≤ m) :
    frobeniusErrorSq (unitaryEquiv (commW' m r)) (unitaryEquiv (commW m r)) ≤
      104 * (m : ℝ) / (2 : ℝ) ^ m := by
  refine (frobeniusErrorSq_le_of_frobenius_sq_le _ _ (commutation_frobenius_sq_le hm)).trans ?_
  have hdim : (Module.finrank ℂ (Qubits (m + m + r)) : ℝ) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m + r) := by
    change (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + m + r) → Bool)) : ℝ) = _
    rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rw [← pow_add]; congr 1; omega
  rw [hdim, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end CommutationUnitaries

end Papers.arxiv_2505_00701
