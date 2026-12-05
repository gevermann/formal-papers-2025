module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Nizhnik, "Deterministic diffusion in
   dynamical systems with a tiled phase space", arXiv:2501.00182,
   https://arxiv.org/abs/2501.00182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00182.HexagonMoments
import Mathlib.Data.Matrix.Mul

/-!
# First- and Second-Order Fourier Jets for Odd-`Λ` Hexagonal Tilings

Formalization of the complex rotation identities, uniform phase bounds, first-order linear jet
`hexLinearJet m lam`, Schur complement identity (`hex_schur_coupling`), and uniform-mode
second-order Taylor expansion (`fourierMatrixHex_uniform_taylor`) for the hexagonal transfer matrix
`fourierMatrixHex m` at odd dilation `Λ = 2m + 1 ≥ 3` from the final paragraph of Section 3 of
Irina Nizhnik, *Deterministic diffusion in dynamical systems with a tiled phase space*
(`arXiv:2501.00182v1`, lines 283–284), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `hexPhase`, `hexPhase_bound`:
  Linearized phase `λ₁ c₁ + λ₂ c₂` at hexagonal shift centers and its uniform bound `4(2m + 1)‖λ‖`.
* `hexLinearJet`, `hex_A1_row0`, `hex_A1_col0`, `hex_schur_coupling`:
  Exact first-order jet matrix of `fourierMatrixHex m`, its boundary row and column entries in the
  `hex3FourierMatrix` basis, and the Schur complement coupling into `hexEffDiffCoeff m`.
* `fourierMatrixHex_uniform_taylor`:
  Isotropic second-order Taylor expansion of the uniform-mode Rayleigh average of
  `fourierMatrixHex m lam` with exact `O(‖lam‖⁴)` remainder via antipodal sector pairing.

## Source correspondence

* Section 3 (final paragraph, lines 283–284): Fourier transfer jet and Schur complement reduction
  for hexagonal tilings at every odd integer `Λ = 2m + 1 ≥ 3`.

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open scoped BigOperators Matrix

/-! ### 1. Complex Rotation Laws and Uniform Phase Bounds -/

private lemma triThirdHeight_sq_C : (triThirdHeight : ℂ) ^ 2 = 1 / 3 := by
  simpa using congrArg ((↑) : ℝ → ℂ) triThirdHeight_sq

private noncomputable def hexDiffOmega : ℂ :=
  (1 / 2 : ℂ) + (3 / 2 : ℂ) * (triThirdHeight : ℂ) * Complex.I

private lemma hexDiffOmega_sq : hexDiffOmega ^ 2 = hexDiffOmega - 1 := by
  calc hexDiffOmega ^ 2 = (1 / 4 : ℂ) + (3 / 2 : ℂ) * (triThirdHeight : ℂ) * Complex.I +
        (9 / 4 : ℂ) * ((triThirdHeight : ℂ) ^ 2) * (Complex.I ^ 2) := by
          dsimp [hexDiffOmega]; ring
    _ = hexDiffOmega - 1 := by
        rw [triThirdHeight_sq_C, Complex.I_sq]; dsimp [hexDiffOmega]; ring

private lemma hexDiffOmega_pow_three : hexDiffOmega ^ 3 = -1 := by
  linear_combination (hexDiffOmega + 1) * hexDiffOmega_sq

private lemma hexDiffOmega_pow_six : hexDiffOmega ^ 6 = 1 := by
  linear_combination (hexDiffOmega ^ 3 - 1) * hexDiffOmega_pow_three

private lemma hexDiffOmega_pow_mod_six (n : ℕ) :
    hexDiffOmega ^ n = hexDiffOmega ^ (n % 6) := by
  conv_lhs =>
    rw [← Nat.div_add_mod n 6, pow_add, pow_mul, hexDiffOmega_pow_six, one_pow, one_mul]

private lemma hexDiffOmega_pow_eval (n : ℕ) : hexDiffOmega ^ n = match n % 6 with
    | 0 => 1 | 1 => hexDiffOmega | 2 => hexDiffOmega - 1
    | 3 => -1 | 4 => -hexDiffOmega | _ => 1 - hexDiffOmega := by
  have h4 : hexDiffOmega ^ 4 = -hexDiffOmega := by
    linear_combination hexDiffOmega * hexDiffOmega_pow_three
  have h5 : hexDiffOmega ^ 5 = 1 - hexDiffOmega := by
    linear_combination hexDiffOmega * h4 - hexDiffOmega_sq
  rw [hexDiffOmega_pow_mod_six]; have hlt : n % 6 < 6 := Nat.mod_lt n (by omega)
  interval_cases (n % 6) <;> simp [hexDiffOmega_sq, hexDiffOmega_pow_three, h4, h5]

private lemma hexDiffOmega_norm : ‖hexDiffOmega‖ = 1 := by
  have hsq : ‖hexDiffOmega‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [hexDiffOmega]; simp
    linarith [triThirdHeight_sq, show (3 / 2 * triThirdHeight) * (3 / 2 * triThirdHeight) =
      9 / 4 * triThirdHeight ^ 2 by ring]
  nlinarith [norm_nonneg hexDiffOmega]

private lemma starRingEnd_hexDiffOmega : (starRingEnd ℂ) hexDiffOmega = hexDiffOmega ^ 5 := by
  rw [hexDiffOmega_pow_eval (n := 5)]; dsimp [hexDiffOmega]
  simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma hexFourierBasis_eq_omega (k s : Fin 6) :
    hex3FourierBasis k s = ((1 / Real.sqrt 6 : ℝ) : ℂ) * hexDiffOmega ^ (k.val * s.val) := by
  rw [hex3FourierBasis_def]; rfl

private lemma hexFourier_inv_six :
    ((1 / Real.sqrt 6 : ℝ) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ) = 1 / 6 := by
  rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num

private noncomputable def hexCenterC (pq : ℤ × ℤ) : ℂ :=
  ((hexCenter pq.1 pq.2).1 : ℂ) + Complex.I * ((hexCenter pq.1 pq.2).2 : ℂ)

private lemma hexCenterC_hexLatticeRot60 (pq : ℤ × ℤ) :
    hexCenterC (hexLatticeRot60 pq) = hexDiffOmega * hexCenterC pq := by
  rw [hexCenterC, hexCenterC, hexCenter_hexLatticeRot60 pq]
  dsimp only [hexDiffOmega]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma hexShiftStep_iterate (n : ℕ) (x : (ℤ × ℤ) × Fin 6) :
    (Nat.iterate hexShiftStep n x).1 = Nat.iterate hexLatticeRot60 n x.1 ∧
    (Nat.iterate hexShiftStep n x).2 = x.2 + ⟨n % 6, Nat.mod_lt _ (by decide)⟩ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hexShiftStep_def]
    dsimp only
    refine ⟨congrArg hexLatticeRot60 ih.1, ?_⟩
    rw [ih.2]; ext; dsimp [Fin.add_def]; omega

private lemma hexCenterC_iterate (n : ℕ) (x : (ℤ × ℤ) × Fin 6) :
    hexCenterC (Nat.iterate hexShiftStep n x).1 = hexDiffOmega ^ n * hexCenterC x.1 := by
  rw [(hexShiftStep_iterate n x).1]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', hexCenterC_hexLatticeRot60, ih, pow_succ']; ring

private lemma hexCenterC_eq_uv (pq : ℤ × ℤ) :
    hexCenterC pq =
      (((pqToUV pq.1 pq.2).2 - (pqToUV pq.1 pq.2).1 : ℤ) : ℂ) +
        (2 * hexDiffOmega - 1) * (((pqToUV pq.1 pq.2).1 + (pqToUV pq.1 pq.2).2 : ℤ) : ℂ) := by
  have h2w : 2 * hexDiffOmega - 1 = 3 * (triThirdHeight : ℂ) * Complex.I := by
    dsimp [hexDiffOmega]; ring
  rw [hexCenterC, hexCenter_fst_eq_uv, hexCenter_snd_eq_uv]
  push_cast; rw [h2w]; ring

private lemma star_hexCenterC_eq_uv (pq : ℤ × ℤ) :
    (starRingEnd ℂ) (hexCenterC pq) =
      (((pqToUV pq.1 pq.2).2 - (pqToUV pq.1 pq.2).1 : ℤ) : ℂ) -
        (2 * hexDiffOmega - 1) * (((pqToUV pq.1 pq.2).1 + (pqToUV pq.1 pq.2).2 : ℤ) : ℂ) := by
  have h2w : (starRingEnd ℂ) (2 * hexDiffOmega - 1) = -(2 * hexDiffOmega - 1) := by
    simp only [map_sub, map_mul, map_ofNat, map_one, starRingEnd_hexDiffOmega]
    rw [hexDiffOmega_pow_eval (n := 5)]; simp only [Nat.reduceMod]; ring
  rw [hexCenterC_eq_uv]
  simp only [map_add, map_mul, map_intCast, h2w]; ring

private lemma hexCenterC_norm_sq (pq : ℤ × ℤ) :
    ‖hexCenterC pq‖ ^ 2 =
      4 * ((((pqToUV pq.1 pq.2).1 : ℝ) ^ 2 +
        ((pqToUV pq.1 pq.2).1 : ℝ) * ((pqToUV pq.1 pq.2).2 : ℝ) +
        ((pqToUV pq.1 pq.2).2 : ℝ) ^ 2)) := by
  rw [hexCenterC, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    zero_mul, Complex.I_im, mul_zero, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add]
  rw [hexCenter_fst_eq_uv, hexCenter_snd_eq_uv]
  push_cast
  have htri : triThirdHeight ^ 2 = 1 / 3 := triThirdHeight_sq
  linear_combination 9 * (((pqToUV pq.1 pq.2).1 : ℝ) + ((pqToUV pq.1 pq.2).2 : ℝ)) ^ 2 * htri

/-- Linearized Fourier phase `λ · c(dp, dq)` for a lattice-sector shift item. -/
noncomputable def hexPhase (lam : ℝ × ℝ) (item : (ℤ × ℤ) × Fin 6) : ℝ :=
  lam.1 * (hexCenter item.1.1 item.1.2).1 + lam.2 * (hexCenter item.1.1 item.1.2).2

theorem hexPhase_def (lam : ℝ × ℝ) (item : (ℤ × ℤ) × Fin 6) :
    hexPhase lam item =
      lam.1 * (hexCenter item.1.1 item.1.2).1 + lam.2 * (hexCenter item.1.1 item.1.2).2 := by
  dsimp [hexPhase]

private lemma hexPhase_ofReal_eq (lam : ℝ × ℝ) (item : (ℤ × ℤ) × Fin 6) :
    (hexPhase lam item : ℂ) =
      (1 / 2 : ℂ) *
        ((((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) * hexCenterC item.1) +
          (((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) * (starRingEnd ℂ) (hexCenterC item.1))) := by
  dsimp [hexPhase, hexCenterC]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma hexPhase_iterate_add_three (lam : ℝ × ℝ) (s : Fin 3) (item : (ℤ × ℤ) × Fin 6) :
    hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3 + 3).val item) =
      -hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) := by
  have hs3 : (s.castAdd 3 + 3 : Fin 6).val = (s.castAdd 3).val + 3 := by
    fin_cases s <;> decide
  have hc : hexCenterC (Nat.iterate hexShiftStep (s.castAdd 3 + 3).val item).1 =
      -hexCenterC (Nat.iterate hexShiftStep (s.castAdd 3).val item).1 := by
    rw [hexCenterC_iterate, hexCenterC_iterate, hs3, pow_add, hexDiffOmega_pow_three]; ring
  have hre : (hexCenter (Nat.iterate hexShiftStep (s.castAdd 3 + 3).val item).1.1
      (Nat.iterate hexShiftStep (s.castAdd 3 + 3).val item).1.2).1 =
      -(hexCenter (Nat.iterate hexShiftStep (s.castAdd 3).val item).1.1
        (Nat.iterate hexShiftStep (s.castAdd 3).val item).1.2).1 := by
    have := congrArg Complex.re hc; simpa [hexCenterC] using this
  have him : (hexCenter (Nat.iterate hexShiftStep (s.castAdd 3 + 3).val item).1.1
      (Nat.iterate hexShiftStep (s.castAdd 3 + 3).val item).1.2).2 =
      -(hexCenter (Nat.iterate hexShiftStep (s.castAdd 3).val item).1.1
        (Nat.iterate hexShiftStep (s.castAdd 3).val item).1.2).2 := by
    have := congrArg Complex.im hc; simpa [hexCenterC] using this
  rw [hexPhase_def, hexPhase_def, hre, him]; ring

private lemma hexShifts0_norm_le (m : ℕ) {item : (ℤ × ℤ) × Fin 6} (hmem : item ∈ hexShifts0 m) :
    ‖hexCenterC item.1‖ ≤ 2 * (2 * (m : ℝ) + 1) := by
  have huv_bd : 0 ≤ (pqToUV item.1.1 item.1.2).1 ∧
      0 ≤ (pqToUV item.1.1 item.1.2).2 ∧
      (pqToUV item.1.1 item.1.2).1 + (pqToUV item.1.1 item.1.2).2 ≤ 2 * (m : ℤ) + 1 := by
    rw [hexShifts0_def, List.mem_append, List.mem_flatMap, List.mem_flatMap] at hmem
    rcases hmem with ⟨d, hd, hmem⟩ | ⟨d, hd, hmem⟩
    · rw [List.mem_range] at hd
      rcases mem_hexDiagLower_iff.mp hmem with ⟨a, ha, rfl⟩
      have hp := hexDiagLower_item_prop ha
      refine ⟨hp.2.2.1.1, hp.2.2.1.2, ?_⟩
      rw [hp.2.1]; split_ifs <;> omega
    · rw [List.mem_range] at hd
      rcases mem_hexDiagUpper_iff.mp hmem with ⟨a, ha, rfl⟩
      have hp := hexDiagUpper_item_prop ha
      refine ⟨hp.2.2.1.1, hp.2.2.1.2, ?_⟩
      rw [hp.2.1]; split_ifs <;> omega
  have hu0 : (0 : ℝ) ≤ (pqToUV item.1.1 item.1.2).1 := by exact_mod_cast huv_bd.1
  have hv0 : (0 : ℝ) ≤ (pqToUV item.1.1 item.1.2).2 := by exact_mod_cast huv_bd.2.1
  have huv : ((pqToUV item.1.1 item.1.2).1 : ℝ) + ((pqToUV item.1.1 item.1.2).2 : ℝ) ≤
      2 * (m : ℝ) + 1 := by exact_mod_cast huv_bd.2.2
  have hsq : ‖hexCenterC item.1‖ ^ 2 ≤ (2 * (2 * (m : ℝ) + 1)) ^ 2 := by
    rw [hexCenterC_norm_sq]
    nlinarith [mul_nonneg hu0 hv0, sq_nonneg (2 * (m : ℝ) + 1)]
  nlinarith [norm_nonneg (hexCenterC item.1)]

/-- Uniform phase bound `|hexPhase lam item| ≤ 4 (2m + 1) ‖lam‖` for all `item ∈ hexShifts m s`. -/
lemma hexPhase_bound (m : ℕ) (lam : ℝ × ℝ) (s : Fin 6) {item : (ℤ × ℤ) × Fin 6}
    (hmem : item ∈ hexShifts m s) :
    |hexPhase lam item| ≤ 4 * (2 * (m : ℝ) + 1) * ‖lam‖ := by
  rw [hexShifts_def, List.mem_map] at hmem
  rcases hmem with ⟨it0, hit0, rfl⟩
  have hzn : ‖hexCenterC (Nat.iterate hexShiftStep s.val it0).1‖ ≤ 2 * (2 * (m : ℝ) + 1) := by
    rw [hexCenterC_iterate, norm_mul, norm_pow, hexDiffOmega_norm, one_pow, one_mul]
    exact hexShifts0_norm_le m hit0
  have hx1 : |(hexCenter (Nat.iterate hexShiftStep s.val it0).1.1
      (Nat.iterate hexShiftStep s.val it0).1.2).1| ≤ 2 * (2 * (m : ℝ) + 1) := by
    have := (Complex.abs_re_le_norm (hexCenterC (Nat.iterate hexShiftStep s.val it0).1)).trans hzn
    simpa [hexCenterC] using this
  have hx2 : |(hexCenter (Nat.iterate hexShiftStep s.val it0).1.1
      (Nat.iterate hexShiftStep s.val it0).1.2).2| ≤ 2 * (2 * (m : ℝ) + 1) := by
    have := (Complex.abs_im_le_norm (hexCenterC (Nat.iterate hexShiftStep s.val it0).1)).trans hzn
    simpa [hexCenterC] using this
  have h1 : |lam.1| ≤ ‖lam‖ := by simpa [Real.norm_eq_abs] using norm_fst_le lam
  have h2 : |lam.2| ≤ ‖lam‖ := by simpa [Real.norm_eq_abs] using norm_snd_le lam
  dsimp [hexPhase]
  calc |lam.1 * (hexCenter (Nat.iterate hexShiftStep s.val it0).1.1
          (Nat.iterate hexShiftStep s.val it0).1.2).1 +
        lam.2 * (hexCenter (Nat.iterate hexShiftStep s.val it0).1.1
          (Nat.iterate hexShiftStep s.val it0).1.2).2|
      ≤ |lam.1 * (hexCenter (Nat.iterate hexShiftStep s.val it0).1.1
            (Nat.iterate hexShiftStep s.val it0).1.2).1| +
          |lam.2 * (hexCenter (Nat.iterate hexShiftStep s.val it0).1.1
            (Nat.iterate hexShiftStep s.val it0).1.2).2| := abs_add_le _ _
    _ = |lam.1| * |(hexCenter (Nat.iterate hexShiftStep s.val it0).1.1
          (Nat.iterate hexShiftStep s.val it0).1.2).1| +
        |lam.2| * |(hexCenter (Nat.iterate hexShiftStep s.val it0).1.1
          (Nat.iterate hexShiftStep s.val it0).1.2).2| := by rw [abs_mul, abs_mul]
    _ ≤ ‖lam‖ * (2 * (2 * (m : ℝ) + 1)) + ‖lam‖ * (2 * (2 * (m : ℝ) + 1)) :=
        add_le_add (mul_le_mul h1 hx1 (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul h2 hx2 (abs_nonneg _) (norm_nonneg _))
    _ = 4 * (2 * (m : ℝ) + 1) * ‖lam‖ := by ring

/-! ### 2. First-Order Jet Matrix and Schur Complement Coupling -/

/-- First-order linear jet matrix `L₁(m, λ)` of `fourierMatrixHex m` at `λ = 0`. -/
def hexLinearJet (m : ℕ) (lam : ℝ × ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun s' s ↦
    (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * ((hexShifts m s).map fun item ↦
      if item.2 = s' then Complex.I * (hexPhase lam item : ℂ) else 0).sum

theorem hexLinearJet_apply (m : ℕ) (lam : ℝ × ℝ) (s' s : Fin 6) :
    hexLinearJet m lam s' s =
      (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * ((hexShifts m s).map fun item ↦
        if item.2 = s' then Complex.I * (hexPhase lam item : ℂ) else 0).sum := by
  dsimp [hexLinearJet]

private lemma hexDiffOmega_pow_sum_fin6 (a : ℕ) (ha : a < 6) :
    (∑ s : Fin 6, hexDiffOmega ^ (a * s.val)) = if a = 0 then (6 : ℂ) else 0 := by
  interval_cases a <;> simp [Fin.sum_univ_six, hexDiffOmega_pow_eval] <;> ring

private lemma hexShifts0_sum_z_conj (m : ℕ) :
    let L : ℂ := 2 * (m : ℂ) + 1
    let d : ℂ :=
      (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
        (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0)
    ((hexShifts0 m).map fun it ↦ hexCenterC it.1).sum =
      2 * (triThirdHeight : ℂ) * Complex.I * (L ^ 3 + d) ∧
    ((hexShifts0 m).map fun it ↦ (starRingEnd ℂ) (hexCenterC it.1)).sum =
      -(2 * (triThirdHeight : ℂ) * Complex.I * (L ^ 3 + d)) := by
  intro L d
  obtain ⟨hvu0, huv0, _⟩ := hexShifts0_axial_moments m
  have huv_C : ((hexShifts0 m).map fun it ↦
      ((pqToUV it.1.1 it.1.2).1 : ℂ) + ((pqToUV it.1.1 it.1.2).2 : ℂ)).sum =
      (2 / 3 : ℂ) * (L ^ 3 + d) := by
    have hm_int : ((3 * ((hexShifts0 m).map fun it ↦
          (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum : ℤ) : ℂ) =
        ((2 * ((2 * (m : ℤ) + 1) ^ 3 + ((if (2 * m + 1) % 3 = 2 then (1 : ℤ) else 0) -
          (if (2 * m + 1) % 3 = 1 then (1 : ℤ) else 0))) : ℤ) : ℂ) :=
      congrArg ((↑) : ℤ → ℂ) huv0
    have hcast : ∀ l : List ((ℤ × ℤ) × Fin 6),
        ((l.map fun it ↦ (pqToUV it.1.1 it.1.2).1 + (pqToUV it.1.1 it.1.2).2).sum : ℂ) =
        (l.map fun it ↦
          ((pqToUV it.1.1 it.1.2).1 : ℂ) + ((pqToUV it.1.1 it.1.2).2 : ℂ)).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
    rw [Int.cast_mul, Int.cast_ofNat, hcast] at hm_int
    push_cast at hm_int
    dsimp [L, d]; linear_combination hm_int / 3
  have hvu_C : ((hexShifts0 m).map fun it ↦
      ((pqToUV it.1.1 it.1.2).2 : ℂ) - ((pqToUV it.1.1 it.1.2).1 : ℂ)).sum = 0 := by
    have hm_int : ((((hexShifts0 m).map fun it ↦
        (pqToUV it.1.1 it.1.2).2 - (pqToUV it.1.1 it.1.2).1).sum : ℤ) : ℂ) = 0 := by
      exact_mod_cast hvu0
    have hcast : ∀ l : List ((ℤ × ℤ) × Fin 6),
        ((l.map fun it ↦ (pqToUV it.1.1 it.1.2).2 - (pqToUV it.1.1 it.1.2).1).sum : ℂ) =
        (l.map fun it ↦
          ((pqToUV it.1.1 it.1.2).2 : ℂ) - ((pqToUV it.1.1 it.1.2).1 : ℂ)).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_sub, ih]
    rwa [hcast] at hm_int
  have hsum_z0 : ((hexShifts0 m).map fun it ↦ hexCenterC it.1).sum =
      2 * (triThirdHeight : ℂ) * Complex.I * (L ^ 3 + d) := by
    have h2w : 2 * hexDiffOmega - 1 = 3 * (triThirdHeight : ℂ) * Complex.I := by
      dsimp [hexDiffOmega]; ring
    have hls : ∀ l : List ((ℤ × ℤ) × Fin 6), (l.map fun it ↦ hexCenterC it.1).sum =
        (l.map fun it ↦ ((pqToUV it.1.1 it.1.2).2 : ℂ) - ((pqToUV it.1.1 it.1.2).1 : ℂ)).sum +
        (2 * hexDiffOmega - 1) * (l.map fun it ↦
          ((pqToUV it.1.1 it.1.2).1 : ℂ) + ((pqToUV it.1.1 it.1.2).2 : ℂ)).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons, ih, hexCenterC_eq_uv]
        push_cast; ring
    rw [hls (hexShifts0 m), hvu_C, huv_C, h2w]; ring
  have hsum_zc : ((hexShifts0 m).map fun it ↦ (starRingEnd ℂ) (hexCenterC it.1)).sum =
      -(2 * (triThirdHeight : ℂ) * Complex.I * (L ^ 3 + d)) := by
    have hls : ∀ l : List ((ℤ × ℤ) × Fin 6),
        (l.map fun it ↦ (starRingEnd ℂ) (hexCenterC it.1)).sum =
        (starRingEnd ℂ) ((l.map fun it ↦ hexCenterC it.1).sum) := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih => simp [ih]
    have hLd : (starRingEnd ℂ) (L ^ 3 + d) = L ^ 3 + d := by
      dsimp [L, d]; simp only [map_add, map_pow, map_mul, map_ofNat, map_natCast, map_one, map_sub]
      split_ifs <;> simp
    rw [hls, hsum_z0]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, hLd]
    ring
  exact ⟨hsum_z0, hsum_zc⟩

/-- Row `0` of `hex3FourierMatrix * hexLinearJet m lam * hex3FourierMatrixᴴ`. -/
theorem hex_A1_row0 (m : ℕ) (lam : ℝ × ℝ) (q : Fin 6) :
    let L : ℂ := 2 * (m : ℂ) + 1
    let d : ℂ :=
      (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
        (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0)
    (hex3FourierMatrix * hexLinearJet m lam * hex3FourierMatrixᴴ) 0 q =
      match q.val with
      | 1 => ((L ^ 3 + d) / L ^ 2) * (triThirdHeight : ℂ) * (-(lam.1 : ℂ) + Complex.I * (lam.2 : ℂ))
      | 5 => ((L ^ 3 + d) / L ^ 2) * (triThirdHeight : ℂ) * ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ))
      | _ => 0 := by
  intro L d
  have hsum_col : ∀ sc : Fin 6, ∑ sr : Fin 6, hexLinearJet m lam sr sc =
      (1 / L ^ 2) * ((hexShifts m sc).map fun item ↦ Complex.I * (hexPhase lam item : ℂ)).sum := by
    intro sc; simp only [hexLinearJet_apply]
    rw [show ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ) = L ^ 2 by dsimp [L]; push_cast; ring,
      ← Finset.mul_sum]; congr 1
    induction (hexShifts m sc) with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]; congr 1
      rcases a with ⟨pq, s₀⟩; fin_cases s₀ <;> simp
  have hform : (hex3FourierMatrix * hexLinearJet m lam * hex3FourierMatrixᴴ) 0 q =
      (1 / (6 * L ^ 2)) * ∑ sc : Fin 6, hexDiffOmega ^ (5 * (q.val * sc.val)) *
        ((hexShifts m sc).map fun item ↦ Complex.I * (hexPhase lam item : ℂ)).sum := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hex3FourierMatrix_def,
      hexFourierBasis_eq_omega, Fin.val_zero, zero_mul, pow_zero, mul_one, star_mul, star_pow,
      Complex.star_def, Complex.conj_ofReal, starRingEnd_hexDiffOmega, ← pow_mul]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sc _ ↦ ?_
    calc _ = (((1 / Real.sqrt 6 : ℝ) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ)) *
            (hexDiffOmega ^ (5 * (q.val * sc.val)) * ∑ sr : Fin 6, hexLinearJet m lam sr sc) := by
          rw [← Finset.mul_sum]; ring
      _ = _ := by rw [hexFourier_inv_six, hsum_col sc]; ring
  have hshift_split : ∀ sc : Fin 6,
      ((hexShifts m sc).map fun item ↦ Complex.I * (hexPhase lam item : ℂ)).sum =
      hexDiffOmega ^ sc.val * ((Complex.I / 2) * ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) *
        ((hexShifts0 m).map fun item ↦ hexCenterC item.1).sum) +
      hexDiffOmega ^ (5 * sc.val) * ((Complex.I / 2) * ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) *
        ((hexShifts0 m).map fun item ↦ (starRingEnd ℂ) (hexCenterC item.1)).sum) := by
    intro sc; rw [hexShifts_def, List.map_map]
    have hterm : ∀ item : (ℤ × ℤ) × Fin 6,
        Complex.I * (hexPhase lam (Nat.iterate hexShiftStep sc.val item) : ℂ) =
        hexDiffOmega ^ sc.val * ((Complex.I / 2) * ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) *
          hexCenterC item.1) +
        hexDiffOmega ^ (5 * sc.val) * ((Complex.I / 2) * ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) *
          (starRingEnd ℂ) (hexCenterC item.1)) := fun item ↦ by
      rw [hexPhase_ofReal_eq, hexCenterC_iterate, map_mul, map_pow, starRingEnd_hexDiffOmega,
        ← pow_mul]; ring
    have hlist : ∀ l : List ((ℤ × ℤ) × Fin 6),
        (l.map fun item ↦
          Complex.I * (hexPhase lam (Nat.iterate hexShiftStep sc.val item) : ℂ)).sum =
        hexDiffOmega ^ sc.val * ((Complex.I / 2) * ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) *
          (l.map fun item ↦ hexCenterC item.1).sum) +
        hexDiffOmega ^ (5 * sc.val) * ((Complex.I / 2) * ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) *
          (l.map fun item ↦ (starRingEnd ℂ) (hexCenterC item.1)).sum) := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, hterm a, ih]; ring
    simpa [Function.comp_def] using hlist (hexShifts0 m)
  obtain ⟨hsum_z0, hsum_zc⟩ := hexShifts0_sum_z_conj m
  rw [hform]
  simp_rw [hshift_split, hsum_z0, hsum_zc]
  have hdistrib : ∀ sc : Fin 6,
      hexDiffOmega ^ (5 * (q.val * sc.val)) *
        (hexDiffOmega ^ sc.val * (Complex.I / 2 * ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) *
            (2 * (triThirdHeight : ℂ) * Complex.I * (L ^ 3 + d))) +
          hexDiffOmega ^ (5 * sc.val) * (Complex.I / 2 * ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) *
            -(2 * (triThirdHeight : ℂ) * Complex.I * (L ^ 3 + d)))) =
      (hexDiffOmega ^ (((5 * q.val + 1) % 6) * sc.val)) *
        ((L ^ 3 + d) * (triThirdHeight : ℂ) * (-(lam.1 : ℂ) + Complex.I * (lam.2 : ℂ))) +
      (hexDiffOmega ^ (((5 * q.val + 5) % 6) * sc.val)) *
        ((L ^ 3 + d) * (triThirdHeight : ℂ) * ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ))) := by
    intro sc
    have hp1 : hexDiffOmega ^ (5 * (q.val * sc.val)) * hexDiffOmega ^ sc.val =
        hexDiffOmega ^ (((5 * q.val + 1) % 6) * sc.val) := by
      rw [← pow_add, hexDiffOmega_pow_mod_six,
        hexDiffOmega_pow_mod_six (n := ((5 * q.val + 1) % 6) * sc.val)]
      congr 1; fin_cases q <;> fin_cases sc <;> decide
    have hp5 : hexDiffOmega ^ (5 * (q.val * sc.val)) * hexDiffOmega ^ (5 * sc.val) =
        hexDiffOmega ^ (((5 * q.val + 5) % 6) * sc.val) := by
      rw [← pow_add, hexDiffOmega_pow_mod_six,
        hexDiffOmega_pow_mod_six (n := ((5 * q.val + 5) % 6) * sc.val)]
      congr 1; fin_cases q <;> fin_cases sc <;> decide
    calc _ = (hexDiffOmega ^ (5 * (q.val * sc.val)) * hexDiffOmega ^ sc.val) *
          (Complex.I ^ 2 * (triThirdHeight : ℂ) * (L ^ 3 + d) *
            ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ))) +
          (hexDiffOmega ^ (5 * (q.val * sc.val)) * hexDiffOmega ^ (5 * sc.val)) *
          (-(Complex.I ^ 2) * (triThirdHeight : ℂ) * (L ^ 3 + d) *
            ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ))) := by ring
      _ = _ := by rw [hp1, hp5, Complex.I_sq]; ring
  rw [Finset.sum_congr rfl (fun sc _ ↦ hdistrib sc), Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, hexDiffOmega_pow_sum_fin6 _ (Nat.mod_lt _ (by decide)),
    hexDiffOmega_pow_sum_fin6 _ (Nat.mod_lt _ (by decide))]
  fin_cases q <;> simp [L, d] <;> ring

/-- Column `0` of `hex3FourierMatrix * hexLinearJet m lam * hex3FourierMatrixᴴ`. -/
theorem hex_A1_col0 (m : ℕ) (lam : ℝ × ℝ) (p : Fin 6) :
    let L : ℂ := 2 * (m : ℂ) + 1
    let d : ℂ :=
      (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
        (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0)
    (hex3FourierMatrix * hexLinearJet m lam * hex3FourierMatrixᴴ) p 0 =
      match p.val with
      | 1 => ((L + d) / L) * (triThirdHeight : ℂ) * (-(lam.1 : ℂ) - Complex.I * (lam.2 : ℂ))
      | 5 => ((L + d) / L) * (triThirdHeight : ℂ) * ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ))
      | _ => 0 := by
  intro L d
  have hsum_row : ∀ sc : Fin 6,
      ∑ sr : Fin 6, hexDiffOmega ^ (p.val * sr.val) * hexLinearJet m lam sr sc =
        (1 / L ^ 2) * ((hexShifts m sc).map fun item ↦
          hexDiffOmega ^ (p.val * item.2.val) * (Complex.I * (hexPhase lam item : ℂ))).sum := by
    intro sc; simp only [hexLinearJet_apply]
    rw [show ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ) = L ^ 2 by dsimp [L]; push_cast; ring]
    simp_rw [mul_left_comm (hexDiffOmega ^ (p.val * _)) (1 / L ^ 2), ← Finset.mul_sum]; congr 1
    induction (hexShifts m sc) with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]; congr 1
      rcases a with ⟨pq, s₀⟩; fin_cases s₀ <;> simp
  have hform : (hex3FourierMatrix * hexLinearJet m lam * hex3FourierMatrixᴴ) p 0 =
      (1 / (6 * L ^ 2)) * ∑ sc : Fin 6, ((hexShifts m sc).map fun item ↦
        hexDiffOmega ^ (p.val * item.2.val) * (Complex.I * (hexPhase lam item : ℂ))).sum := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hex3FourierMatrix_def,
      hexFourierBasis_eq_omega, Fin.val_zero, zero_mul, pow_zero, mul_one, Complex.star_def,
      Complex.conj_ofReal]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sc _ ↦ ?_
    calc _ = (((1 / Real.sqrt 6 : ℝ) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ)) *
            ∑ sr : Fin 6, hexDiffOmega ^ (p.val * sr.val) * hexLinearJet m lam sr sc := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun sr _ ↦ by ring
      _ = _ := by rw [hexFourier_inv_six, hsum_row sc]; ring
  have hshift_split : ∀ sc : Fin 6,
      ((hexShifts m sc).map fun item ↦
        hexDiffOmega ^ (p.val * item.2.val) * (Complex.I * (hexPhase lam item : ℂ))).sum =
      hexDiffOmega ^ (((p.val + 1) % 6) * sc.val) *
        ((1 / 2 : ℂ) * ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) * (Complex.I * ((hexShifts0 m).map
          fun item ↦ hexDiffOmega ^ (p.val * item.2.val) * hexCenterC item.1).sum)) +
      hexDiffOmega ^ (((p.val + 5) % 6) * sc.val) *
        ((1 / 2 : ℂ) * ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) * (Complex.I * ((hexShifts0 m).map
          fun item ↦ hexDiffOmega ^ (p.val * item.2.val) *
            (starRingEnd ℂ) (hexCenterC item.1)).sum)) := by
    intro sc; rw [hexShifts_def, List.map_map]
    have hterm : ∀ item : (ℤ × ℤ) × Fin 6,
        hexDiffOmega ^ (p.val * (Nat.iterate hexShiftStep sc.val item).2.val) *
          (Complex.I * (hexPhase lam (Nat.iterate hexShiftStep sc.val item) : ℂ)) =
        hexDiffOmega ^ (((p.val + 1) % 6) * sc.val) *
          ((1 / 2 : ℂ) * ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) *
            (Complex.I * (hexDiffOmega ^ (p.val * item.2.val) * hexCenterC item.1))) +
        hexDiffOmega ^ (((p.val + 5) % 6) * sc.val) *
          ((1 / 2 : ℂ) * ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) *
            (Complex.I * (hexDiffOmega ^ (p.val * item.2.val) *
              (starRingEnd ℂ) (hexCenterC item.1)))) := fun item ↦ by
      have hs := (hexShiftStep_iterate sc.val item).2
      rw [hs, show ⟨sc.val % 6, Nat.mod_lt _ (by decide)⟩ = sc from by
        ext; simp [Nat.mod_eq_of_lt sc.isLt]]
      rcases item with ⟨pq₀, s₀⟩
      have hp1 : hexDiffOmega ^ (p.val * (s₀ + sc).val) * hexDiffOmega ^ sc.val =
          hexDiffOmega ^ (((p.val + 1) % 6) * sc.val) * hexDiffOmega ^ (p.val * s₀.val) := by
        rw [← pow_add, ← pow_add, hexDiffOmega_pow_mod_six,
          hexDiffOmega_pow_mod_six (n := ((p.val + 1) % 6) * sc.val + p.val * s₀.val)]
        congr 1; fin_cases p <;> fin_cases sc <;> fin_cases s₀ <;> decide
      have hp5 : hexDiffOmega ^ (p.val * (s₀ + sc).val) * hexDiffOmega ^ (5 * sc.val) =
          hexDiffOmega ^ (((p.val + 5) % 6) * sc.val) * hexDiffOmega ^ (p.val * s₀.val) := by
        rw [← pow_add, ← pow_add, hexDiffOmega_pow_mod_six,
          hexDiffOmega_pow_mod_six (n := ((p.val + 5) % 6) * sc.val + p.val * s₀.val)]
        congr 1; fin_cases p <;> fin_cases sc <;> fin_cases s₀ <;> decide
      rw [hexPhase_ofReal_eq, hexCenterC_iterate, map_mul, map_pow, starRingEnd_hexDiffOmega,
        ← pow_mul]
      calc hexDiffOmega ^ (p.val * (s₀ + sc).val) * (Complex.I * ((1 / 2 : ℂ) *
            (((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) * (hexDiffOmega ^ sc.val * hexCenterC pq₀) +
             ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) *
              (hexDiffOmega ^ (5 * sc.val) * (starRingEnd ℂ) (hexCenterC pq₀)))))
          = (hexDiffOmega ^ (p.val * (s₀ + sc).val) * hexDiffOmega ^ sc.val) *
              ((1 / 2 : ℂ) * ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) *
                (Complex.I * hexCenterC pq₀)) +
            (hexDiffOmega ^ (p.val * (s₀ + sc).val) * hexDiffOmega ^ (5 * sc.val)) *
              ((1 / 2 : ℂ) * ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) *
                (Complex.I * (starRingEnd ℂ) (hexCenterC pq₀))) := by ring
        _ = _ := by rw [hp1, hp5]; ring
    have hlist : ∀ l : List ((ℤ × ℤ) × Fin 6),
        (l.map fun item ↦ hexDiffOmega ^ (p.val * (Nat.iterate hexShiftStep sc.val item).2.val) *
          (Complex.I * (hexPhase lam (Nat.iterate hexShiftStep sc.val item) : ℂ))).sum =
        hexDiffOmega ^ (((p.val + 1) % 6) * sc.val) *
          ((1 / 2 : ℂ) * ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) * (Complex.I * ((l.map
            fun item ↦ hexDiffOmega ^ (p.val * item.2.val) * hexCenterC item.1).sum))) +
        hexDiffOmega ^ (((p.val + 5) % 6) * sc.val) *
          ((1 / 2 : ℂ) * ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) * (Complex.I * ((l.map
            fun item ↦ hexDiffOmega ^ (p.val * item.2.val) *
              (starRingEnd ℂ) (hexCenterC item.1)).sum))) := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, hterm a, ih]; ring
    simpa [Function.comp_def] using hlist (hexShifts0 m)
  rw [hform]
  simp_rw [hshift_split, Finset.sum_add_distrib, ← Finset.sum_mul,
    hexDiffOmega_pow_sum_fin6 _ (Nat.mod_lt _ (by decide))]
  have hrot := hexShifts0_rot_weighted_sum m
  dsimp only at hrot
  have hL_ne : L ≠ 0 := by
    dsimp [L]; exact_mod_cast (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1).ne'
  fin_cases p <;> dsimp only <;> norm_num only
  · simp only [↓reduceIte, zero_mul, add_zero]
    ring
  · simp only [↓reduceIte, zero_mul, zero_add, one_mul]
    have heq : Complex.I * ((hexShifts0 m).map fun item ↦
        hexDiffOmega ^ item.2.val * (starRingEnd ℂ) (hexCenterC item.1)).sum =
        -(2 : ℂ) * L * (L + d) * (triThirdHeight : ℂ) := by
      have hmap : ((hexShifts0 m).map fun item ↦
          hexDiffOmega ^ item.2.val * (starRingEnd ℂ) (hexCenterC item.1)) =
          (hexShifts0 m).map fun it ↦
            let uv := pqToUV it.1.1 it.1.2
            hexDiffOmega ^ it.2.val *
              (((uv.2 - uv.1 : ℤ) : ℂ) - (2 * hexDiffOmega - 1) * ((uv.1 + uv.2 : ℤ) : ℂ)) :=
        List.map_congr_left fun x _ ↦ by rw [star_hexCenterC_eq_uv]
      rw [hmap]; exact hrot.1
    rw [heq]; field_simp [hL_ne]; ring
  · simp only [↓reduceIte, zero_mul, add_zero]
    ring
  · simp only [↓reduceIte, zero_mul, add_zero]
    ring
  · simp only [↓reduceIte, zero_mul, add_zero]
    ring
  · simp only [↓reduceIte, zero_mul, add_zero]
    have heq : Complex.I * ((hexShifts0 m).map fun item ↦
        hexDiffOmega ^ (5 * item.2.val) * hexCenterC item.1).sum =
        (2 : ℂ) * L * (L + d) * (triThirdHeight : ℂ) := by
      have hmap : ((hexShifts0 m).map fun item ↦
          hexDiffOmega ^ (5 * item.2.val) * hexCenterC item.1) =
          (hexShifts0 m).map fun it ↦
            let uv := pqToUV it.1.1 it.1.2
            hexDiffOmega ^ (5 * it.2.val) *
              (((uv.2 - uv.1 : ℤ) : ℂ) + (2 * hexDiffOmega - 1) * ((uv.1 + uv.2 : ℤ) : ℂ)) :=
        List.map_congr_left fun x _ ↦ by rw [hexCenterC_eq_uv]
      rw [hmap]; exact hrot.2
    rw [heq]; field_simp [hL_ne]

private lemma hexCirculantEigenvalues_one_five (m : ℕ) :
    let L : ℂ := 2 * (m : ℂ) + 1
    let d : ℂ :=
      (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
        (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0)
    hexCirculantEigenvalues m 1 = -d / L ^ 2 ∧ hexCirculantEigenvalues m 5 = -d / L ^ 2 := by
  intro L d
  have h15 : ∀ k : Fin 6, k = 1 ∨ k = 5 → hexCirculantEigenvalues m k = -d / L ^ 2 := by
    intro k hk
    have hL_eq : ((2 * (m : ℝ) + 1 : ℝ) : ℂ) = L := by dsimp [L]; push_cast; ring
    have heig := congrFun (fourierMatrixHex_zero_eigenvalues m k).1 0
    simp only [Matrix.mulVec, dotProduct, fourierMatrixHex_zero, hex3FourierBasis_def, Fin.val_zero,
      mul_zero, pow_zero, mul_one] at heig
    have hsqrt_ne : ((1 / Real.sqrt 6 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
    have hsum : (∑ x : Fin 6, (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) *
        (hexOverlapCount m (0 - x) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ) *
          ((1 / 2 : ℂ) + 3 / 2 * (triThirdHeight : ℂ) * Complex.I) ^ (k.val * x.val)) =
        ((1 / Real.sqrt 6 : ℝ) : ℂ) * (hexCirculantEigenvalues m k) := by
      have h0 := heig.symm
      rw [mul_comm (hexCirculantEigenvalues m k)] at h0
      calc ∑ x : Fin 6, (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) *
            (hexOverlapCount m (0 - x) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ) *
              ((1 / 2 : ℂ) + 3 / 2 * (triThirdHeight : ℂ) * Complex.I) ^ (k.val * x.val)
          = ∑ x : Fin 6, (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) *
              (hexOverlapCount m (0 - x) : ℂ) *
              (((1 / Real.sqrt 6 : ℝ) : ℂ) *
                ((1 / 2 : ℂ) + 3 / 2 * (triThirdHeight : ℂ) * Complex.I) ^ (k.val * x.val)) := by
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ((1 / Real.sqrt 6 : ℝ) : ℂ) * hexCirculantEigenvalues m k := h0.symm
    obtain ⟨h24, h15c, hd0, hd1, _, _⟩ := hexOverlapCount_relations m
    have h24C : (hexOverlapCount m 4 : ℂ) = hexOverlapCount m 2 := by exact_mod_cast h24.symm
    have h15C : (hexOverlapCount m 5 : ℂ) = hexOverlapCount m 1 := by exact_mod_cast h15c.symm
    have hd0C : (hexOverlapCount m 0 : ℂ) - hexOverlapCount m 2 =
        if (2 * m + 1) % 3 = 1 then 1 else 0 := by
      have := congrArg ((↑) : ℤ → ℂ) hd0
      push_cast at this; simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using this
    have hd1C : (hexOverlapCount m 3 : ℂ) - hexOverlapCount m 1 =
        if (2 * m + 1) % 3 = 2 then 1 else 0 := by
      have := congrArg ((↑) : ℤ → ℂ) hd1
      push_cast at this; simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using this
    have hsum2 : (1 / L ^ 2) * ∑ x : Fin 6, (hexOverlapCount m (0 - x) : ℂ) *
        hexDiffOmega ^ (k.val * x.val) = hexCirculantEigenvalues m k := by
      apply mul_left_cancel₀ hsqrt_ne
      rw [← hL_eq]
      calc ((1 / Real.sqrt 6 : ℝ) : ℂ) * ((1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) *
              ∑ x : Fin 6, (hexOverlapCount m (0 - x) : ℂ) * hexDiffOmega ^ (k.val * x.val))
          = ∑ x : Fin 6, (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) *
              (hexOverlapCount m (0 - x) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ) *
              ((1 / 2 : ℂ) + 3 / 2 * (triThirdHeight : ℂ) * Complex.I) ^ (k.val * x.val) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by dsimp [hexDiffOmega]; ring
        _ = ((1 / Real.sqrt 6 : ℝ) : ℂ) * hexCirculantEigenvalues m k := hsum
    rw [← hsum2]
    rcases hk with rfl | rfl
    · have hc : (hexOverlapCount m 0 : ℂ) * 1 + (hexOverlapCount m 1 : ℂ) * hexDiffOmega +
          (hexOverlapCount m 2 : ℂ) * (hexDiffOmega - 1) + (hexOverlapCount m 3 : ℂ) * (-1) +
          (hexOverlapCount m 2 : ℂ) * (-hexDiffOmega) +
          (hexOverlapCount m 1 : ℂ) * (1 - hexDiffOmega) = -d := by
        dsimp [d]; linear_combination hd0C - hd1C
      simp only [Fin.sum_univ_six, zero_sub, h24C, h15C,
        show -(0 : Fin 6) = 0 by decide, show -(1 : Fin 6) = 5 by decide,
        show -(2 : Fin 6) = 4 by decide, show -(3 : Fin 6) = 3 by decide,
        show -(4 : Fin 6) = 2 by decide, show -(5 : Fin 6) = 1 by decide]
      rw [show hexDiffOmega ^ ((1 : Fin 6).val * (0 : Fin 6).val) = 1 by simp,
        show hexDiffOmega ^ ((1 : Fin 6).val * (1 : Fin 6).val) = hexDiffOmega by simp,
        show hexDiffOmega ^ ((1 : Fin 6).val * (2 : Fin 6).val) = hexDiffOmega - 1 by
          simpa using hexDiffOmega_pow_eval 2,
        show hexDiffOmega ^ ((1 : Fin 6).val * (3 : Fin 6).val) = -1 by
          simpa using hexDiffOmega_pow_eval 3,
        show hexDiffOmega ^ ((1 : Fin 6).val * (4 : Fin 6).val) = -hexDiffOmega by
          simpa using hexDiffOmega_pow_eval 4,
        show hexDiffOmega ^ ((1 : Fin 6).val * (5 : Fin 6).val) = 1 - hexDiffOmega by
          simpa using hexDiffOmega_pow_eval 5,
        hc]; ring
    · have hc : (hexOverlapCount m 0 : ℂ) * 1 + (hexOverlapCount m 1 : ℂ) * (1 - hexDiffOmega) +
          (hexOverlapCount m 2 : ℂ) * (-hexDiffOmega) + (hexOverlapCount m 3 : ℂ) * (-1) +
          (hexOverlapCount m 2 : ℂ) * (hexDiffOmega - 1) +
          (hexOverlapCount m 1 : ℂ) * hexDiffOmega = -d := by
        dsimp [d]; linear_combination hd0C - hd1C
      simp only [Fin.sum_univ_six, zero_sub, h24C, h15C,
        show -(0 : Fin 6) = 0 by decide, show -(1 : Fin 6) = 5 by decide,
        show -(2 : Fin 6) = 4 by decide, show -(3 : Fin 6) = 3 by decide,
        show -(4 : Fin 6) = 2 by decide, show -(5 : Fin 6) = 1 by decide]
      rw [show hexDiffOmega ^ ((5 : Fin 6).val * (0 : Fin 6).val) = 1 by simp,
        show hexDiffOmega ^ ((5 : Fin 6).val * (1 : Fin 6).val) = 1 - hexDiffOmega by
          simpa using hexDiffOmega_pow_eval 5,
        show hexDiffOmega ^ ((5 : Fin 6).val * (2 : Fin 6).val) = -hexDiffOmega by
          simpa using hexDiffOmega_pow_eval 10,
        show hexDiffOmega ^ ((5 : Fin 6).val * (3 : Fin 6).val) = -1 by
          simpa using hexDiffOmega_pow_eval 15,
        show hexDiffOmega ^ ((5 : Fin 6).val * (4 : Fin 6).val) = hexDiffOmega - 1 by
          simpa using hexDiffOmega_pow_eval 20,
        show hexDiffOmega ^ ((5 : Fin 6).val * (5 : Fin 6).val) = hexDiffOmega by
          simpa using hexDiffOmega_pow_eval 25,
        hc]; ring
  exact ⟨h15 1 (Or.inl rfl), h15 5 (Or.inr rfl)⟩

/-- Schur complement coupling combining row `0` and column `0` of
`hex3FourierMatrix * hexLinearJet m lam * hex3FourierMatrixᴴ` across the non-zero Fourier modes
`(1, 5)`. -/
theorem hex_schur_coupling (m : ℕ) (hm : 1 ≤ m) (lam : ℝ × ℝ) :
    let L : ℂ := 2 * (m : ℂ) + 1
    let d : ℂ :=
      (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
        (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0)
    let A1 := hex3FourierMatrix * hexLinearJet m lam * hex3FourierMatrixᴴ
    let w : Fin 6 → ℂ := fun j ↦
      if j = 0 then 0 else A1 j 0 / (1 - hexCirculantEigenvalues m j)
    let wLeft : Fin 6 → ℂ := fun j ↦
      if j = 0 then 0 else A1 0 j / (1 - hexCirculantEigenvalues m j)
    (∑ j ∈ Finset.univ.erase 0, A1 0 j * w j) =
      (2 * (L ^ 3 + d) * (L + d) / (3 * L * (L ^ 2 + d))) *
        ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) ∧
    (∑ j ∈ Finset.univ.erase 0, A1 j 0 * wLeft j) =
      (2 * (L ^ 3 + d) * (L + d) / (3 * L * (L ^ 2 + d))) *
        ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) ∧
    (∀ i : Fin 6, i ≠ 0 → A1 i 0 + hexCirculantEigenvalues m i * w i = w i) ∧
    (∀ i : Fin 6, i ≠ 0 → A1 0 i + hexCirculantEigenvalues m i * wLeft i = wLeft i) := by
  intro L d A1 w wLeft
  have h1_sub_ne : ∀ i : Fin 6, i ≠ 0 → 1 - hexCirculantEigenvalues m i ≠ 0 := by
    intro i hi h0
    have hbd := (fourierMatrixHex_zero_eigenvalues m i).2 hm hi
    have hlt : 1 / (2 * (m : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have heig1 : hexCirculantEigenvalues m i = 1 := (sub_eq_zero.mp h0).symm
    rw [heig1, norm_one] at hbd; linarith
  have hL_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hL_ne : L ≠ 0 := by dsimp [L]; exact_mod_cast hL_pos.ne'
  have hL2d_ne : L ^ 2 + d ≠ 0 := by
    have hr : 0 < (2 * (m : ℝ) + 1) ^ 2 +
        ((if (2 * m + 1) % 3 = 2 then (1 : ℝ) else 0) -
          (if (2 * m + 1) % 3 = 1 then (1 : ℝ) else 0)) := by
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      split_ifs <;> nlinarith
    have hc : (((2 * (m : ℝ) + 1) ^ 2 +
        ((if (2 * m + 1) % 3 = 2 then (1 : ℝ) else 0) -
          (if (2 * m + 1) % 3 = 1 then (1 : ℝ) else 0)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hr.ne'
    dsimp [L, d]; push_cast at hc
    simpa only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using hc
  obtain ⟨heig1, heig5⟩ := hexCirculantEigenvalues_one_five m
  have hschur_eq :
      (∑ j ∈ Finset.univ.erase 0, A1 0 j * w j) =
        (2 * (L ^ 3 + d) * (L + d) / (3 * L * (L ^ 2 + d))) *
          ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) := by
    have hsum15 : (∑ j ∈ Finset.univ.erase (0 : Fin 6), A1 0 j * w j) =
        A1 0 1 * w 1 + A1 0 5 * w 5 := by
      have h02 : A1 0 2 = 0 := by dsimp [A1]; rw [hex_A1_row0]; rfl
      have h03 : A1 0 3 = 0 := by dsimp [A1]; rw [hex_A1_row0]; rfl
      have h04 : A1 0 4 = 0 := by dsimp [A1]; rw [hex_A1_row0]; rfl
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 6)), Fin.sum_univ_six,
        h02, h03, h04]
      ring
    rw [hsum15]
    have h01 : A1 0 1 =
        (L ^ 3 + d) / L ^ 2 * (triThirdHeight : ℂ) * (-(lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) := by
      dsimp [A1]; rw [hex_A1_row0]; rfl
    have h05 : A1 0 5 =
        (L ^ 3 + d) / L ^ 2 * (triThirdHeight : ℂ) * ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) := by
      dsimp [A1]; rw [hex_A1_row0]; rfl
    have h10' : A1 1 0 =
        (L + d) / L * (triThirdHeight : ℂ) * (-(lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) := by
      dsimp [A1]; rw [hex_A1_col0]; rfl
    have h50' : A1 5 0 =
        (L + d) / L * (triThirdHeight : ℂ) * ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) := by
      dsimp [A1]; rw [hex_A1_col0]; rfl
    have hw1 : w 1 = A1 1 0 / ((L ^ 2 + d) / L ^ 2) := by
      have hwdef : w 1 = A1 1 0 / (1 - hexCirculantEigenvalues m 1) := by simp [w]
      rw [hwdef, heig1]; congr 1; dsimp [L, d]
      field_simp [show (2 * (m : ℂ) + 1) ≠ 0 by exact hL_ne]; ring
    have hw5 : w 5 = A1 5 0 / ((L ^ 2 + d) / L ^ 2) := by
      have hwdef : w 5 = A1 5 0 / (1 - hexCirculantEigenvalues m 5) := by simp [w]
      rw [hwdef, heig5]; congr 1; dsimp [L, d]
      field_simp [show (2 * (m : ℂ) + 1) ≠ 0 by exact hL_ne]; ring
    rw [hw1, hw5, h01, h05, h10', h50']
    have htri : (triThirdHeight : ℂ) ^ 2 = 1 / 3 := triThirdHeight_sq_C
    calc (((L ^ 3 + d) / L ^ 2 * (triThirdHeight : ℂ) * (-(lam.1 : ℂ) + Complex.I * (lam.2 : ℂ))) *
            (((L + d) / L * (triThirdHeight : ℂ) * (-(lam.1 : ℂ) - Complex.I * (lam.2 : ℂ))) /
              ((L ^ 2 + d) / L ^ 2)) +
          ((L ^ 3 + d) / L ^ 2 * (triThirdHeight : ℂ) * ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ))) *
            (((L + d) / L * (triThirdHeight : ℂ) * ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ))) /
              ((L ^ 2 + d) / L ^ 2)))
        = (2 * (L ^ 3 + d) * (L + d) / (L * (L ^ 2 + d))) * (triThirdHeight : ℂ) ^ 2 *
            ((lam.1 : ℂ) ^ 2 - Complex.I ^ 2 * (lam.2 : ℂ) ^ 2) := by
          field_simp [hL_ne, hL2d_ne]; ring
      _ = (2 * (L ^ 3 + d) * (L + d) / (3 * L * (L ^ 2 + d))) *
            ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) := by
          rw [htri, Complex.I_sq]; field_simp [hL_ne, hL2d_ne]; ring
  have hsymm_eq :
      (∑ j ∈ Finset.univ.erase 0, A1 j 0 * wLeft j) =
        ∑ j ∈ Finset.univ.erase 0, A1 0 j * w j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [w, wLeft]; split_ifs with h0
    · simp [h0]
    · ring
  refine ⟨hschur_eq, hsymm_eq.trans hschur_eq, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [w, hi, ↓reduceIte]; field_simp [h1_sub_ne i hi]; ring
  · simp only [wLeft, hi, ↓reduceIte]; field_simp [h1_sub_ne i hi]; ring

/-! ### 3. Uniform-Mode Antipodal Second-Order Taylor Expansion -/

private lemma hex_uniform_avg_sum (m : ℕ) (lam : ℝ × ℝ) :
    (1 / 6 : ℂ) * ∑ s : Fin 6, ∑ s' : Fin 6, fourierMatrixHex m lam s' s =
      (1 / (6 * ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ))) *
        ∑ s : Fin 3, ((hexShifts0 m).map fun item ↦
          Complex.exp (Complex.I *
            (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ)) +
          Complex.exp (-Complex.I *
            (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ))).sum := by
  have hswap : ∀ s : Fin 6,
      (∑ s' : Fin 6, ((hexShifts m s).map fun item ↦
        if item.2 = s' then Complex.exp (Complex.I * (hexPhase lam item : ℂ)) else 0).sum) =
      ((hexShifts m s).map fun item ↦ Complex.exp (Complex.I * (hexPhase lam item : ℂ))).sum := by
    intro s; induction (hexShifts m s) with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]; congr 1
      rcases a with ⟨pq, s₀⟩; fin_cases s₀ <;> simp
  have havg : (1 / 6 : ℂ) * ∑ s : Fin 6, ∑ s' : Fin 6, fourierMatrixHex m lam s' s =
      (1 / (6 * ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ))) * ∑ s : Fin 6,
        ((hexShifts m s).map fun item ↦ Complex.exp (Complex.I * (hexPhase lam item : ℂ))).sum := by
    simp only [fourierMatrixHex_apply, ← Finset.mul_sum]; dsimp only [hexPhase] at hswap
    rw [Finset.sum_congr rfl fun s _ ↦ hswap s]; dsimp only [hexPhase]; ring
  have hpair : ∀ s : Fin 3,
      ((hexShifts m (s.castAdd 3)).map fun item ↦
        Complex.exp (Complex.I * (hexPhase lam item : ℂ))).sum +
      ((hexShifts m (s.castAdd 3 + 3)).map fun item ↦
        Complex.exp (Complex.I * (hexPhase lam item : ℂ))).sum =
      ((hexShifts0 m).map fun item ↦
        Complex.exp (Complex.I *
          (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ)) +
        Complex.exp (-Complex.I *
          (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ))).sum := by
    intro s
    rw [hexShifts_def, hexShifts_def, List.map_map, List.map_map]
    have hmap_neg : (hexShifts0 m).map
        ((fun item ↦ Complex.exp (Complex.I * (hexPhase lam item : ℂ))) ∘
          Nat.iterate hexShiftStep (s.castAdd 3 + 3).val) =
        (hexShifts0 m).map fun item ↦ Complex.exp (-Complex.I *
          (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ)) :=
      List.map_congr_left fun item _ ↦ by
        simp only [Function.comp_def, hexPhase_iterate_add_three, Complex.ofReal_neg, mul_neg]
        congr 1; ring
    rw [hmap_neg]
    have hsum_add : ∀ l : List ((ℤ × ℤ) × Fin 6),
        (l.map fun item ↦ Complex.exp (Complex.I *
          (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ))).sum +
        (l.map fun item ↦ Complex.exp (-Complex.I *
          (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ))).sum =
        (l.map fun item ↦
          Complex.exp (Complex.I *
            (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ)) +
          Complex.exp (-Complex.I *
            (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ))).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons]; linear_combination ih
    simp [Function.comp_def]
  rw [havg, Fin.sum_univ_six,
    show ∀ a b c d e f : ℂ, a + b + c + d + e + f = (a + d) + (b + e) + (c + f) from
      fun _ _ _ _ _ _ ↦ by ring,
    Fin.sum_univ_three]
  congr 1
  rw [show (3 : Fin 6) = (0 : Fin 3).castAdd 3 + 3 from rfl,
      show (4 : Fin 6) = (1 : Fin 3).castAdd 3 + 3 from rfl,
      show (5 : Fin 6) = (2 : Fin 3).castAdd 3 + 3 from rfl,
      show (0 : Fin 6) = (0 : Fin 3).castAdd 3 from rfl,
      show (1 : Fin 6) = (1 : Fin 3).castAdd 3 from rfl,
      show (2 : Fin 6) = (2 : Fin 3).castAdd 3 from rfl,
      hpair 0, hpair 1, hpair 2]

/-- Isotropic second-order Taylor expansion of the uniform-mode Rayleigh average of
`fourierMatrixHex m lam` for every `m : ℕ`. -/
theorem fourierMatrixHex_uniform_taylor (m : ℕ) :
    let L : ℂ := 2 * (m : ℂ) + 1
    let d : ℂ :=
      (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
        (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0)
    ∃ C > 0, ∀ lam : ℝ × ℝ, ‖lam‖ ≤ 1 →
      ‖((1 / 6 : ℂ) * ∑ s : Fin 6, ∑ s' : Fin 6, fourierMatrixHex m lam s' s) -
        (1 - ((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
          ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))‖ ≤ C * ‖lam‖ ^ 4 := by
  intro L d
  let R : ℝ := 4 * (2 * (m : ℝ) + 1)
  let C : ℝ := R ^ 4 * Real.exp R + 1
  refine ⟨C, by positivity, fun lam hlam ↦ ?_⟩; rw [hex_uniform_avg_sum]
  let rem : (ℤ × ℤ) × Fin 6 → Fin 3 → ℂ := fun item s ↦
    let θ := (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ)
    Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ) - (2 - θ ^ 2)
  have hsum_rot_sq : ∀ item : (ℤ × ℤ) × Fin 6,
      (∑ s : Fin 3,
        (2 - (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ) ^ 2)) =
      6 - 6 * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) *
        ((((pqToUV item.1.1 item.1.2).1 : ℂ) ^ 2 +
          ((pqToUV item.1.1 item.1.2).1 : ℂ) * ((pqToUV item.1.1 item.1.2).2 : ℂ) +
          ((pqToUV item.1.1 item.1.2).2 : ℂ) ^ 2)) := by
    intro item
    have hth : ∀ s : Fin 3,
        (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ) ^ 2 =
        (1 / 4 : ℂ) * (hexDiffOmega ^ (2 * s.val) *
            (((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) * hexCenterC item.1) ^ 2 +
          hexDiffOmega ^ (4 * s.val) *
            (((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) * (starRingEnd ℂ) (hexCenterC item.1)) ^ 2 +
          2 * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) *
            (hexCenterC item.1 * (starRingEnd ℂ) (hexCenterC item.1))) := fun s ↦ by
      rw [hexPhase_ofReal_eq, hexCenterC_iterate, map_mul, map_pow, starRingEnd_hexDiffOmega,
        ← pow_mul]
      have hws : hexDiffOmega ^ (s.castAdd 3).val * hexDiffOmega ^ (5 * (s.castAdd 3).val) = 1 := by
        rw [← pow_add, hexDiffOmega_pow_mod_six]; fin_cases s <;> simp [Fin.castAdd]
      have hw1 : (hexDiffOmega ^ (s.castAdd 3).val) ^ 2 = hexDiffOmega ^ (2 * s.val) := by
        rw [← pow_mul]; fin_cases s <;> simp [Fin.castAdd]
      have hw5 : (hexDiffOmega ^ (5 * (s.castAdd 3).val)) ^ 2 = hexDiffOmega ^ (4 * s.val) := by
        rw [← pow_mul, hexDiffOmega_pow_mod_six, hexDiffOmega_pow_mod_six (n := 4 * s.val)]
        congr 1; fin_cases s <;> decide
      have hlam2 : ((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) *
          ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) = (lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2 := by
        ring_nf; rw [Complex.I_sq]; ring
      calc ((1 / 2 : ℂ) * (((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) *
              (hexDiffOmega ^ (s.castAdd 3).val * hexCenterC item.1) +
            ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) *
              (hexDiffOmega ^ (5 * (s.castAdd 3).val) * (starRingEnd ℂ) (hexCenterC item.1)))) ^ 2
          = (1 / 4 : ℂ) * ((hexDiffOmega ^ (s.castAdd 3).val) ^ 2 *
              (((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) * hexCenterC item.1) ^ 2 +
            (hexDiffOmega ^ (5 * (s.castAdd 3).val)) ^ 2 *
              (((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ)) * (starRingEnd ℂ) (hexCenterC item.1)) ^ 2 +
            2 * (hexDiffOmega ^ (s.castAdd 3).val * hexDiffOmega ^ (5 * (s.castAdd 3).val)) *
              (((lam.1 : ℂ) - Complex.I * (lam.2 : ℂ)) *
                ((lam.1 : ℂ) + Complex.I * (lam.2 : ℂ))) *
              (hexCenterC item.1 * (starRingEnd ℂ) (hexCenterC item.1))) := by ring
        _ = _ := by rw [hw1, hw5, hws, hlam2]; ring
    have hw2_sum : (∑ s : Fin 3, hexDiffOmega ^ (2 * s.val)) = 0 := by
      simp only [Fin.sum_univ_three, hexDiffOmega_pow_eval, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    have hw4_sum : (∑ s : Fin 3, hexDiffOmega ^ (4 * s.val)) = 0 := by
      simp only [Fin.sum_univ_three, hexDiffOmega_pow_eval, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    have hnorm_prod : hexCenterC item.1 * (starRingEnd ℂ) (hexCenterC item.1) =
        4 * ((((pqToUV item.1.1 item.1.2).1 : ℂ) ^ 2 +
          ((pqToUV item.1.1 item.1.2).1 : ℂ) * ((pqToUV item.1.1 item.1.2).2 : ℂ) +
          ((pqToUV item.1.1 item.1.2).2 : ℂ) ^ 2)) := by
      have hsq : hexCenterC item.1 * (starRingEnd ℂ) (hexCenterC item.1) =
          (‖hexCenterC item.1‖ ^ 2 : ℝ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, hexCenterC_norm_sq]; push_cast; ring
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, hth, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      hw2_sum, hw4_sum, zero_mul, add_zero, zero_add, hnorm_prod]
    ring
  have hquad : ∑ s : Fin 3, ((hexShifts0 m).map fun item ↦
      (2 : ℂ) - (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ) ^ 2).sum =
      6 * L ^ 2 * (1 - ((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
        ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) := by
    have hswap : ∀ l : List ((ℤ × ℤ) × Fin 6),
        ∑ s : Fin 3, (l.map fun item ↦
          (2 : ℂ) - (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ) ^ 2).sum =
        (l.map fun item ↦ ∑ s : Fin 3,
          (2 - (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ) ^ 2)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    rw [hswap (hexShifts0 m)]
    have hsum_eq : ((hexShifts0 m).map fun item ↦ ∑ s : Fin 3,
        (2 - (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ) ^ 2)).sum =
        6 * ((hexShifts0 m).length : ℂ) - 6 * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) *
          ((hexShifts0 m).map fun it ↦ ((pqToUV it.1.1 it.1.2).1 : ℂ) ^ 2 +
            ((pqToUV it.1.1 it.1.2).1 : ℂ) * ((pqToUV it.1.1 it.1.2).2 : ℂ) +
            ((pqToUV it.1.1 it.1.2).2 : ℂ) ^ 2).sum := by
      have hmap : ((hexShifts0 m).map fun item ↦ ∑ s : Fin 3,
          (2 - (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ) ^ 2)) =
          (hexShifts0 m).map fun item ↦ 6 - 6 * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) *
            ((((pqToUV item.1.1 item.1.2).1 : ℂ) ^ 2 +
              ((pqToUV item.1.1 item.1.2).1 : ℂ) * ((pqToUV item.1.1 item.1.2).2 : ℂ) +
              ((pqToUV item.1.1 item.1.2).2 : ℂ) ^ 2)) :=
        List.map_congr_left fun item _ ↦ hsum_rot_sq item
      rw [hmap]
      induction (hexShifts0 m) with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        ring
    rw [hsum_eq, hexShifts0_length]
    obtain ⟨_, _, hq⟩ := hexShifts0_axial_moments m
    have hq_C : ((12 * ((hexShifts0 m).map fun it ↦
          let uv := pqToUV it.1.1 it.1.2; uv.1 ^ 2 + uv.1 * uv.2 + uv.2 ^ 2).sum : ℤ) : ℂ) =
        ((5 * (2 * (m : ℤ) + 1) ^ 4 + 3 * (2 * (m : ℤ) + 1) ^ 2 + 8 * (2 * (m : ℤ) + 1) *
          ((if (2 * m + 1) % 3 = 2 then (1 : ℤ) else 0) -
            (if (2 * m + 1) % 3 = 1 then (1 : ℤ) else 0)) : ℤ) : ℂ) :=
      congrArg ((↑) : ℤ → ℂ) hq
    have hsum_cast : ∀ l : List ((ℤ × ℤ) × Fin 6), ((l.map fun it ↦
        (pqToUV it.1.1 it.1.2).1 ^ 2 + (pqToUV it.1.1 it.1.2).1 * (pqToUV it.1.1 it.1.2).2 +
          (pqToUV it.1.1 it.1.2).2 ^ 2).sum : ℂ) =
        (l.map fun it ↦ ((pqToUV it.1.1 it.1.2).1 : ℂ) ^ 2 +
          ((pqToUV it.1.1 it.1.2).1 : ℂ) * ((pqToUV it.1.1 it.1.2).2 : ℂ) +
          ((pqToUV it.1.1 it.1.2).2 : ℂ) ^ 2).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_pow,
          Int.cast_mul, ih]
    rw [Int.cast_mul, Int.cast_ofNat, hsum_cast] at hq_C
    push_cast at hq_C
    have hsum_uv2 : ((hexShifts0 m).map fun it ↦
        ((pqToUV it.1.1 it.1.2).1 : ℂ) ^ 2 +
          ((pqToUV it.1.1 it.1.2).1 : ℂ) * ((pqToUV it.1.1 it.1.2).2 : ℂ) +
          ((pqToUV it.1.1 it.1.2).2 : ℂ) ^ 2).sum =
        (5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / 12 := by
      dsimp [L, d]; linear_combination hq_C / 12
    rw [hsum_uv2]
    have hL_ne : L ≠ 0 := by
      dsimp [L]; exact_mod_cast (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1).ne'
    have hL_pow : (((2 * m + 1) ^ 2 : ℕ) : ℂ) = L ^ 2 := by dsimp [L]; push_cast; ring
    rw [hL_pow]; field_simp [hL_ne]
  have hsplit : ((1 / (6 * ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ))) * ∑ s : Fin 3, ((hexShifts0 m).map
        fun item ↦ Complex.exp (Complex.I *
            (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ)) +
          Complex.exp (-Complex.I *
            (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ))).sum) -
      (1 - ((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
        ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) =
      (1 / (6 * L ^ 2)) * ∑ s : Fin 3, ((hexShifts0 m).map (fun item ↦ rem item s)).sum := by
    have hL_eq : ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ) = L ^ 2 := by dsimp [L]; push_cast; ring
    have hL_ne : L ≠ 0 := by
      dsimp [L]; exact_mod_cast (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1).ne'
    have hlist_sub : ∀ s : Fin 3, ∀ l : List ((ℤ × ℤ) × Fin 6),
        (l.map (fun item ↦ rem item s)).sum =
        (l.map fun item ↦ Complex.exp (Complex.I *
            (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ)) +
          Complex.exp (-Complex.I *
            (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ))).sum -
        (l.map fun item ↦
          (2 : ℂ) - (hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item) : ℂ) ^ 2).sum :=
      fun s l ↦ by induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; dsimp [rem]; ring
    simp_rw [hlist_sub, Finset.sum_sub_distrib, hquad, hL_eq]
    field_simp [hL_ne]
  have hrem_b : ∀ s : Fin 3, ∀ item ∈ hexShifts0 m,
      ‖rem item s‖ ≤ 2 * (R ^ 4 * Real.exp R) * ‖lam‖ ^ 4 := fun s item hmem ↦ by
    set θ : ℝ := hexPhase lam (Nat.iterate hexShiftStep (s.castAdd 3).val item)
    set z : ℂ := Complex.I * (θ : ℂ)
    have hmem' : Nat.iterate hexShiftStep (s.castAdd 3).val item ∈ hexShifts m (s.castAdd 3) := by
      rw [hexShifts_def, List.mem_map]; exact ⟨item, hmem, rfl⟩
    have hθ_bd : |θ| ≤ R * ‖lam‖ := hexPhase_bound m lam (s.castAdd 3) hmem'
    have hzn : ‖z‖ ≤ R * ‖lam‖ := by
      simpa [z, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using hθ_bd
    have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp z 4
    have h2 : ‖Complex.exp (-z) - ∑ k ∈ Finset.range 4, (-z) ^ k / k.factorial‖ ≤
        ‖z‖ ^ 4 * Real.exp ‖z‖ := by
      simpa [norm_neg] using Complex.norm_exp_sub_sum_le_norm_mul_exp (-z) 4
    have hsum4 : (∑ k ∈ Finset.range 4, z ^ k / k.factorial) +
        (∑ k ∈ Finset.range 4, (-z) ^ k / k.factorial) = 2 - (θ : ℂ) ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      calc _ = 2 + z ^ 2 := by push_cast; ring
        _ = 2 - (θ : ℂ) ^ 2 := by dsimp [z]; rw [mul_pow, Complex.I_sq]; ring
    have hre : rem item s = (Complex.exp z - ∑ k ∈ Finset.range 4, z ^ k / k.factorial) +
        (Complex.exp (-z) - ∑ k ∈ Finset.range 4, (-z) ^ k / k.factorial) := by
      dsimp only [rem]; rw [show -Complex.I * (θ : ℂ) = -z by dsimp [z]; ring, ← hsum4]; ring
    have hzR : ‖z‖ ≤ R := hzn.trans (mul_le_of_le_one_right (by dsimp [R]; positivity) hlam)
    have hpow : ‖z‖ ^ 4 * Real.exp ‖z‖ ≤ (R ^ 4 * Real.exp R) * ‖lam‖ ^ 4 :=
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzn 4) (Real.exp_le_exp.mpr hzR)
        (by positivity) (by positivity)).trans_eq (by ring)
    rw [hre]; linarith [norm_add_le (Complex.exp z - ∑ k ∈ Finset.range 4, z ^ k / k.factorial)
      (Complex.exp (-z) - ∑ k ∈ Finset.range 4, (-z) ^ k / k.factorial)]
  have hsum : ‖∑ s : Fin 3, ((hexShifts0 m).map (fun item ↦ rem item s)).sum‖ ≤
      6 * (2 * (m : ℝ) + 1) ^ 2 * (R ^ 4 * Real.exp R) * ‖lam‖ ^ 4 := by
    have hlist : ∀ s : Fin 3, ∀ l : List ((ℤ × ℤ) × Fin 6), (∀ x ∈ l, x ∈ hexShifts0 m) →
        ‖(l.map (fun item ↦ rem item s)).sum‖ ≤
          (l.length : ℝ) * (2 * (R ^ 4 * Real.exp R) * ‖lam‖ ^ 4) := fun s l hl ↦ by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [norm_add_le (rem a s) ((t.map (fun item ↦ rem item s)).sum),
          hrem_b s a (hl a (List.mem_cons_self ..)), ih fun y hy ↦ hl y (List.mem_cons_of_mem a hy)]
    have hsum_le : ∑ s : Fin 3, ‖((hexShifts0 m).map (fun item ↦ rem item s)).sum‖ ≤
        ∑ _s : Fin 3, ((2 * (m : ℝ) + 1) ^ 2) * (2 * (R ^ 4 * Real.exp R) * ‖lam‖ ^ 4) :=
      Finset.sum_le_sum fun s _ ↦ (hlist s _ fun _ hx ↦ hx).trans_eq (by
        rw [hexShifts0_length]; push_cast; ring)
    exact ((norm_sum_le Finset.univ _).trans hsum_le).trans_eq (by simp; ring)
  rw [hsplit, norm_mul, one_div, norm_inv]
  have hnorm6 : ‖(6 : ℂ) * L ^ 2‖ = 6 * (2 * (m : ℝ) + 1) ^ 2 := by
    have hL_real : (6 : ℂ) * L ^ 2 = ((6 * (2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
      dsimp [L]; push_cast; ring
    rw [hL_real, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm6, inv_mul_le_iff₀ (by positivity)]
  have hnn : 0 ≤ ‖lam‖ ^ 4 := by positivity
  calc ‖∑ s : Fin 3, ((hexShifts0 m).map (fun item ↦ rem item s)).sum‖
      ≤ 6 * (2 * (m : ℝ) + 1) ^ 2 * (R ^ 4 * Real.exp R) * ‖lam‖ ^ 4 := hsum
    _ ≤ (C * ‖lam‖ ^ 4) * (6 * (2 * (m : ℝ) + 1) ^ 2) := by
        dsimp [C]; nlinarith
    _ = 6 * (2 * (m : ℝ) + 1) ^ 2 * (C * ‖lam‖ ^ 4) := by ring

end Papers.arxiv_2501_00182

end
