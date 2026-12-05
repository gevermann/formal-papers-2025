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

public import Papers.arxiv_2501_00182.HexagonJet
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Matrix.Mul

/-!
# General Odd-`Λ` Hexagonal Deterministic Diffusion Limit

Formalization of the general odd-`Λ = 2m + 1 ≥ 3` spectral perturbation, rescaled `n`-step
Fourier Central Limit theorem for arbitrary initial sector weights (`tendsto_fourier_hex_rescaled`),
and 2D inverse Fourier Gaussian density (`inverseFourier_gaussian2D_hex`) from the final paragraph
of Section 3 of Irina Nizhnik, *Deterministic diffusion in dynamical systems with a tiled phase
space* (`arXiv:2501.00182v1`, lines 283–284), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `tendsto_fourier_hex_rescaled`:
  Rescaled `n`-step Fourier limit
  `∑ s', (fourierMatrixHex m (λ / √n) ^ n *ᵥ ρ₀) s' → exp(-D(m) ‖λ‖²) ∑ s, ρ₀ s` for every
  `1 ≤ m` and arbitrary initial sector weight vector `ρ₀ : Fin 6 → ℂ`.
* `inverseFourier_gaussian2D_hex`:
  2D inverse Fourier transform of `exp(-n D(m) ‖λ‖²)` giving the normal Gaussian density
  `(1 / (4 π n D(m))) exp(-(x₁² + x₂²) / (4 n D(m)))`.

## Source correspondence

* Section 3 (final paragraph, lines 283–284): deterministic diffusion for hexagonal tilings at every
  odd dilation factor `Λ = 2m + 1 ≥ 3`.

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open MeasureTheory Filter Topology
open scoped BigOperators Matrix

/-! ### 1. Unitarity, Uniform Bounds, and Quadratic Taylor Remainder -/

private lemma triThirdHeight_sq_C' : (triThirdHeight : ℂ) ^ 2 = 1 / 3 := by
  simpa using congrArg ((↑) : ℝ → ℂ) triThirdHeight_sq

private noncomputable def hexDiffOmega' : ℂ :=
  (1 / 2 : ℂ) + (3 / 2 : ℂ) * (triThirdHeight : ℂ) * Complex.I

private lemma hexDiffOmega'_sq : hexDiffOmega' ^ 2 = hexDiffOmega' - 1 := by
  calc hexDiffOmega' ^ 2 = (1 / 4 : ℂ) + (3 / 2 : ℂ) * (triThirdHeight : ℂ) * Complex.I +
        (9 / 4 : ℂ) * ((triThirdHeight : ℂ) ^ 2) * (Complex.I ^ 2) := by
          dsimp [hexDiffOmega']; ring
    _ = hexDiffOmega' - 1 := by
        rw [triThirdHeight_sq_C', Complex.I_sq]; dsimp [hexDiffOmega']; ring

private lemma hexDiffOmega'_pow_three : hexDiffOmega' ^ 3 = -1 := by
  linear_combination (hexDiffOmega' + 1) * hexDiffOmega'_sq

private lemma hexDiffOmega'_pow_six : hexDiffOmega' ^ 6 = 1 := by
  linear_combination (hexDiffOmega' ^ 3 - 1) * hexDiffOmega'_pow_three

private lemma hexDiffOmega'_pow_mod_six (n : ℕ) :
    hexDiffOmega' ^ n = hexDiffOmega' ^ (n % 6) := by
  conv_lhs =>
    rw [← Nat.div_add_mod n 6, pow_add, pow_mul, hexDiffOmega'_pow_six, one_pow, one_mul]

private lemma hexDiffOmega'_pow_eval (n : ℕ) : hexDiffOmega' ^ n = match n % 6 with
    | 0 => 1 | 1 => hexDiffOmega' | 2 => hexDiffOmega' - 1
    | 3 => -1 | 4 => -hexDiffOmega' | _ => 1 - hexDiffOmega' := by
  have h4 : hexDiffOmega' ^ 4 = -hexDiffOmega' := by
    linear_combination hexDiffOmega' * hexDiffOmega'_pow_three
  have h5 : hexDiffOmega' ^ 5 = 1 - hexDiffOmega' := by
    linear_combination hexDiffOmega' * h4 - hexDiffOmega'_sq
  rw [hexDiffOmega'_pow_mod_six]; have hlt : n % 6 < 6 := Nat.mod_lt n (by omega)
  interval_cases (n % 6) <;> simp [hexDiffOmega'_sq, hexDiffOmega'_pow_three, h4, h5]

private lemma hexDiffOmega'_norm : ‖hexDiffOmega'‖ = 1 := by
  have hsq : ‖hexDiffOmega'‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [hexDiffOmega']; simp
    linarith [triThirdHeight_sq, show (3 / 2 * triThirdHeight) * (3 / 2 * triThirdHeight) =
      9 / 4 * triThirdHeight ^ 2 by ring]
  nlinarith [norm_nonneg hexDiffOmega']

private lemma starRingEnd_hexDiffOmega' : (starRingEnd ℂ) hexDiffOmega' = hexDiffOmega' ^ 5 := by
  rw [hexDiffOmega'_pow_eval (n := 5)]; simp only [Nat.reduceMod]; dsimp [hexDiffOmega']
  simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma hexFourierBasis_eq_omega' (k s : Fin 6) :
    hex3FourierBasis k s = ((1 / Real.sqrt 6 : ℝ) : ℂ) * hexDiffOmega' ^ (k.val * s.val) := by
  rw [hex3FourierBasis_def]; rfl

private lemma hexFourier_inv_six' :
    ((1 / Real.sqrt 6 : ℝ) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ) = 1 / 6 := by
  rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma hexFourier_sqrt_six_mul :
    ((Real.sqrt 6 : ℝ) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))]; simp

private lemma hexFourier_unitary :
    hex3FourierMatrix * hex3FourierMatrixᴴ = 1 ∧ hex3FourierMatrixᴴ * hex3FourierMatrix = 1 := by
  have hunit : ∀ i j : Fin 6,
      (∑ s : Fin 6, hex3FourierBasis i s * star (hex3FourierBasis j s)) =
        (1 : Matrix (Fin 6) (Fin 6) ℂ) i j := fun i j ↦ by
    have horth :
        (∑ s : Fin 6, (1 / 6 : ℂ) * hexDiffOmega' ^ (i.val * s.val + 5 * (j.val * s.val))) =
        (1 : Matrix (Fin 6) (Fin 6) ℂ) i j := by
      fin_cases i <;> fin_cases j <;> dsimp only <;>
        simp only [Matrix.one_apply, Fin.sum_univ_six, hexDiffOmega'_pow_eval, Fin.ext_iff,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
          Fin.isValue] <;> norm_num <;> ring
    simp only [hexFourierBasis_eq_omega', star_mul, star_pow, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_hexDiffOmega', ← pow_mul]
    exact (Finset.sum_congr rfl fun s _ ↦ by
      rw [show (((1 / Real.sqrt 6 : ℝ) : ℂ) * hexDiffOmega' ^ (i.val * s.val)) *
          (hexDiffOmega' ^ (5 * (j.val * s.val)) * ((1 / Real.sqrt 6 : ℝ) : ℂ)) =
          (((1 / Real.sqrt 6 : ℝ) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ)) *
            (hexDiffOmega' ^ (i.val * s.val) * hexDiffOmega' ^ (5 * (j.val * s.val))) by ring,
        hexFourier_inv_six', ← pow_add]).trans horth
  refine ⟨?_, ?_⟩ <;> ext i j <;>
    simp only [hex3FourierMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · exact hunit i j
  · have hsymm : ∀ a b : Fin 6, hex3FourierBasis a b = hex3FourierBasis b a := fun a b ↦ by
      rw [hexFourierBasis_eq_omega', hexFourierBasis_eq_omega', Nat.mul_comm]
    simpa [hsymm, mul_comm, Matrix.one_apply, eq_comm] using hunit j i

private lemma hexFourier_entry_le_one (i s : Fin 6) : ‖hex3FourierMatrix i s‖ ≤ 1 := by
  rw [hex3FourierMatrix_def, hexFourierBasis_eq_omega', norm_mul, norm_pow, hexDiffOmega'_norm,
    one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact div_le_one_of_le₀
    (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by positivity)

private lemma hex_conj_entry_bound {X : Matrix (Fin 6) (Fin 6) ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ s' s : Fin 6, ‖X s' s‖ ≤ B) (p q : Fin 6) :
    ‖(hex3FourierMatrix * X * hex3FourierMatrixᴴ) p q‖ ≤ 36 * B := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ ↦
    (norm_mul _ _).trans_le (mul_le_mul ((norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦
      (norm_mul _ _).trans_le (mul_le_mul (hexFourier_entry_le_one p s) (hX s s')
        (norm_nonneg _) zero_le_one)))
      ((norm_star _).trans_le (hexFourier_entry_le_one q s'))
      (norm_nonneg _) (by positivity)))).trans_eq (by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one, one_mul]
    ring)

private lemma hexFourierMatrix_pow_entry_bound (m : ℕ) (lam : ℝ × ℝ) (n k : ℕ) (p q : Fin 6) :
    ‖(hex3FourierMatrix * fourierMatrixHex m (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) ^ k *
      hex3FourierMatrixᴴ) p q‖ ≤ 36 := by
  let M := fourierMatrixHex m (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)
  have hcol : ∀ s : Fin 6, ∑ s' : Fin 6, ‖M s' s‖ ≤ 1 := fun s ↦ by
    have hlen : (hexShifts m s).length = (2 * m + 1) ^ 2 := hexShifts_length m s
    let φ : (ℤ × ℤ) × Fin 6 → ℝ := fun item ↦
      (lam.1 / Real.sqrt n) * (hexCenter item.1.1 item.1.2).1 +
        (lam.2 / Real.sqrt n) * (hexCenter item.1.1 item.1.2).2
    have hlist : ∀ l : List ((ℤ × ℤ) × Fin 6), ∑ s' : Fin 6, ‖(l.map fun item ↦
        if item.2 = s' then Complex.exp (Complex.I * (φ item : ℂ)) else 0).sum‖ ≤
        (l.length : ℝ) := List.rec (by simp) fun x xs ih ↦ by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 : (∑ s' : Fin 6,
          ‖if x.2 = s' then Complex.exp (Complex.I * (φ x : ℂ)) else 0‖) = 1 := by
        rcases x with ⟨pq, s₀⟩; fin_cases s₀ <;>
          simp [Fin.sum_univ_six, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
      exact ((Finset.sum_le_sum fun _ _ ↦ norm_add_le _ _).trans_eq Finset.sum_add_distrib).trans
        ((add_le_add h1.le ih).trans_eq (add_comm _ _))
    have hinv_norm : ‖(1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ))‖ = 1 / (2 * (m : ℝ) + 1) ^ 2 := by
      have hreal : (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) =
          ((1 / (2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [M, fourierMatrixHex_apply, norm_mul, hinv_norm, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hlist (hexShifts m s)) (by positivity)).trans_eq ?_
    rw [hlen]; push_cast
    have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 2 := by positivity
    exact one_div_mul_cancel hpos.ne'
  have hpow : ∀ r s' s, ‖(M ^ r) s' s‖ ≤ 1 := Nat.rec
    (fun s' s ↦ by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp)
    fun r ih s' s ↦ by
      rw [pow_succ, Matrix.mul_apply]
      exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (ih s' u) (norm_nonneg _)).trans_eq (one_mul _))).trans
        (hcol s)
  simpa using hex_conj_entry_bound zero_le_one (hpow k) p q

private lemma hex_quad_err_bound (m : ℕ) (lam : ℝ × ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hRn : 4 * (2 * (m : ℝ) + 1) * ‖lam‖ + 1 ≤ Real.sqrt n) (s' s : Fin 6) :
    ‖fourierMatrixHex m (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s' s -
      (fourierMatrixHex m (0, 0) s' s + ((1 / Real.sqrt n : ℝ) : ℂ) * hexLinearJet m lam s' s)‖ ≤
      (4 * (2 * (m : ℝ) + 1) * ‖lam‖) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let Rlam : ℝ := 4 * (2 * (m : ℝ) + 1) * ‖lam‖
  let g : (ℤ × ℤ) × Fin 6 → ℂ := fun item ↦ if item.2 = s' then
    Complex.exp (Complex.I * ((hexPhase lam item / Real.sqrt n : ℝ) : ℂ)) -
      1 - Complex.I * ((hexPhase lam item / Real.sqrt n : ℝ) : ℂ) else 0
  have hdiff : fourierMatrixHex m (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s' s -
      (fourierMatrixHex m (0, 0) s' s + ((1 / Real.sqrt n : ℝ) : ℂ) * hexLinearJet m lam s' s) =
      (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) * ((hexShifts m s).map g).sum := by
    have hsub : ∀ l : List ((ℤ × ℤ) × Fin 6),
        (l.map fun item ↦ if item.2 = s' then Complex.exp (Complex.I *
          ((lam.1 / Real.sqrt n : ℝ) * (hexCenter item.1.1 item.1.2).1 +
            (lam.2 / Real.sqrt n : ℝ) * (hexCenter item.1.1 item.1.2).2)) else 0).sum -
        ((l.map fun item ↦ if item.2 = s' then (1 : ℂ) else 0).sum +
          ((1 / Real.sqrt n : ℝ) : ℂ) * (l.map fun item ↦ if item.2 = s' then
            Complex.I * (hexPhase lam item : ℂ) else 0).sum) = (l.map g).sum := fun l ↦ by
      induction l with
      | nil => simp [g]
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ← ih]; dsimp [g]; rw [hexPhase_def]
        split_ifs <;> simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_inv, one_div] <;> ring_nf
    rw [fourierMatrixHex_apply, fourierMatrixHex_apply, hexLinearJet_apply]
    have h0 : ((hexShifts m s).map fun item ↦ if item.2 = s' then
        Complex.exp (Complex.I * (((0 : ℝ) * (hexCenter item.1.1 item.1.2).1 +
          (0 : ℝ) * (hexCenter item.1.1 item.1.2).2 : ℝ) : ℂ)) else 0).sum =
        ((hexShifts m s).map fun item ↦ if item.2 = s' then (1 : ℂ) else 0).sum := by
      congr 1; exact List.map_congr_left fun item _ ↦ by split_ifs <;> simp
    rw [h0, ← hsub (hexShifts m s)]
    simp only [Complex.ofReal_add, Complex.ofReal_mul]; ring
  have hlist : ∀ l : List ((ℤ × ℤ) × Fin 6), (∀ x ∈ l, x ∈ hexShifts m s) →
      ‖(l.map g).sum‖ ≤ (l.length : ℝ) * (Rlam ^ 2 / (n : ℝ)) := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hx_norm : ‖g x‖ ≤ Rlam ^ 2 / (n : ℝ) := by
        dsimp [g]; split_ifs
        · set θ : ℝ := hexPhase lam x / Real.sqrt n
          have hθ : ‖Complex.I * (θ : ℂ)‖ ≤ Rlam / Real.sqrt n := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
              abs_of_pos hsq_pos]
            exact div_le_div_of_nonneg_right
              (hexPhase_bound m lam s (hl x (List.mem_cons_self ..))) hsq_pos.le
          exact (Complex.norm_exp_sub_one_sub_id_le
            (hθ.trans (by rw [div_le_one hsq_pos]; dsimp [Rlam]; linarith))).trans
            ((pow_le_pow_left₀ (norm_nonneg _) hθ 2).trans_eq
              (by rw [div_pow, Real.sq_sqrt hn_pos.le]))
        · simp only [norm_zero]; positivity
      linarith [norm_add_le (g x) ((xs.map g).sum), ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)]
  have hinv_norm : ‖(1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ))‖ = 1 / (2 * (m : ℝ) + 1) ^ 2 := by
    have hreal : (1 / ((2 * (m : ℝ) + 1 : ℝ) ^ 2 : ℂ)) =
        ((1 / (2 * (m : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hdiff, norm_mul, hinv_norm]
  refine (mul_le_mul_of_nonneg_left (hlist _ fun _ hx ↦ hx) (by positivity)).trans_eq ?_
  rw [hexShifts_length]; push_cast
  have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 2 := by positivity
  rw [← mul_assoc, one_div_mul_cancel hpos.ne', one_mul]

/-! ### 2. Transpose Perturbation Bound and Rescaled `n`-Step Limit -/

private lemma hex_pow_vec_err {n : ℕ} {A : Matrix (Fin 6) (Fin 6) ℂ} {v : Fin 6 → ℂ} {a : ℂ}
    {C₁ C₃ C₄ K M₁ C₅ : ℝ} (hn : 1 ≤ n) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁)
    (hM₁ : 2 * Real.exp K * C₄ ≤ M₁) (hC5_le : 5 * C₁ * M₁ + Real.exp K * C₃ ≤ C₅)
    (hA00 : ‖A 0 0‖ ≤ 1 + K / (n : ℝ)) (h1a : ‖1 + a / (n : ℂ)‖ ≤ 1 + K / (n : ℝ))
    (hdiff : ∀ p q : Fin 6, p ≠ q → ‖A p q‖ ≤ C₁ / Real.sqrt n)
    (hcontr : ∀ i : Fin 6, i ≠ 0 → ∑ j ∈ Finset.univ.erase 0, ‖A i j‖ ≤ 1 / 2)
    (hres0 : ‖(∑ j : Fin 6, A 0 j * v j) - (1 + a / (n : ℂ)) * v 0‖ ≤
      C₃ / ((n : ℝ) * Real.sqrt n))
    (hresi : ∀ i : Fin 6, i ≠ 0 → ‖(∑ j : Fin 6, A i j * v j) - (1 + a / (n : ℂ)) * v i‖ ≤
      C₄ / (n : ℝ))
    (k : ℕ) (hk : k ≤ n) :
    let z := ((A ^ k) *ᵥ v) - (1 + a / (n : ℂ)) ^ k • v
    let K' := K + 10 * C₁ ^ 2
    ‖z 0‖ ≤ (k : ℝ) * (C₅ * Real.exp K / ((n : ℝ) * Real.sqrt n)) * (1 + K' / (n : ℝ)) ^ k ∧
    ∀ i : Fin 6, i ≠ 0 → ‖z i‖ ≤ M₁ / (n : ℝ) +
      (k : ℝ) * (2 * C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) * (1 + K' / (n : ℝ)) ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hC3 : 0 ≤ C₃ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans hres0 |>.trans_eq (div_eq_mul_inv _ _)) (by positivity)
  have hC4 : 0 ≤ C₄ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hresi 1 (by decide)) |>.trans_eq (div_eq_mul_inv _ _)) (by positivity)
  have hM1_nn : 0 ≤ M₁ := by linarith [Real.exp_pos K, mul_nonneg (Real.exp_pos K).le hC4]
  have hC5_nn : 0 ≤ C₅ := by
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hC₁) hM1_nn,
      mul_nonneg (Real.exp_pos K).le hC3]
  set K' : ℝ := K + 10 * C₁ ^ 2; have hKK' : K ≤ K' := by dsimp [K']; nlinarith [sq_nonneg C₁]
  have h1K'_ge1 : 1 ≤ 1 + K' / (n : ℝ) := by linarith [div_nonneg (hK.trans hKK') hn_pos.le]
  have hexp : ∀ r : ℕ, r ≤ n → (1 + K / (n : ℝ)) ^ r ≤ Real.exp K := fun r hr ↦
    (pow_le_pow_right₀ (by linarith [div_nonneg hK hn_pos.le]) hr).trans
      ((pow_le_pow_left₀ (a := 1 + K / (n : ℝ)) (b := Real.exp (K / (n : ℝ))) (by positivity)
        (by linarith [Real.add_one_le_exp (K / (n : ℝ))]) n).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; exact mul_div_cancel₀ K hn_pos.ne'))
  induction k with
  | zero =>
    dsimp only; rw [pow_zero, Matrix.one_mulVec, pow_zero, one_smul, sub_self]
    refine ⟨?_, fun i _ ↦ ?_⟩
    · simp only [Pi.zero_apply, norm_zero, Nat.cast_zero, zero_mul, le_refl]
    · simp only [Pi.zero_apply, norm_zero, Nat.cast_zero, zero_mul, add_zero]
      exact div_nonneg hM1_nn hn_pos.le
  | succ r ihr =>
    have hr_le : r ≤ n := Nat.le_of_succ_le hk; rcases ihr hr_le with ⟨hz0_r, hzi_r⟩
    let zr := ((A ^ r) *ᵥ v) - (1 + a / (n : ℂ)) ^ r • v
    let res : Fin 6 → ℂ := fun i ↦ (∑ j : Fin 6, A i j * v j) - (1 + a / (n : ℂ)) * v i
    have hz_rec : ∀ i : Fin 6, (((A ^ (r + 1)) *ᵥ v) - (1 + a / (n : ℂ)) ^ (r + 1) • v) i =
        (∑ j : Fin 6, A i j * zr j) + (1 + a / (n : ℂ)) ^ r * res i := fun i ↦ by
      change ((A ^ (r + 1)) *ᵥ v) i - (1 + a / (n : ℂ)) ^ (r + 1) * v i =
        (∑ j : Fin 6, A i j * ((A ^ r *ᵥ v) j - (1 + a / (n : ℂ)) ^ r * v j)) +
          (1 + a / (n : ℂ)) ^ r * ((∑ j : Fin 6, A i j * v j) - (1 + a / (n : ℂ)) * v i)
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [show (∑ j : Fin 6, A i j * ((1 + a / (n : ℂ)) ^ r * v j)) =
          ∑ j : Fin 6, (1 + a / (n : ℂ)) ^ r * (A i j * v j) from
        Finset.sum_congr rfl fun _ _ ↦ by ring, pow_succ']; ring
    have hpow_a : ‖(1 + a / (n : ℂ)) ^ r‖ ≤ Real.exp K := by
      rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) h1a r).trans (hexp r hr_le)
    have hcard : (Finset.univ.erase (0 : Fin 6)).card = 5 := by decide
    have hstep_growth : (r : ℝ) * (1 + K' / (n : ℝ)) ^ r ≤
        ((r : ℝ) + 1) * (1 + K' / (n : ℝ)) ^ (r + 1) :=
      mul_le_mul (by linarith) (pow_le_pow_right₀ h1K'_ge1 (Nat.le_succ r)) (by positivity)
        (by positivity)
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [hz_rec 0, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6))]
      let α0 := C₅ * Real.exp K / ((n : ℝ) * Real.sqrt n)
      have h1 : ‖A 0 0 * zr 0‖ ≤ (r : ℝ) * α0 * ((1 + K / (n : ℝ)) * (1 + K' / (n : ℝ)) ^ r) :=
        (norm_mul _ _).trans_le ((mul_le_mul hA00 hz0_r (norm_nonneg _) (by positivity)).trans_eq
          (by dsimp [α0]; ring))
      have h2 : ‖∑ j ∈ Finset.univ.erase (0 : Fin 6), A 0 j * zr j‖ ≤
          (5 * C₁ * M₁) / ((n : ℝ) * Real.sqrt n) +
            (r : ℝ) * α0 * ((10 * C₁ ^ 2 / (n : ℝ)) * (1 + K' / (n : ℝ)) ^ r) :=
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦
          (norm_mul _ _).trans_le (mul_le_mul (hdiff 0 j (Finset.ne_of_mem_erase hj).symm)
            (hzi_r j (Finset.ne_of_mem_erase hj)) (norm_nonneg _) (by positivity)))).trans_eq (by
          rw [Finset.sum_const (b := (C₁ / Real.sqrt n) *
            (M₁ / (n : ℝ) + (r : ℝ) * (2 * C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) *
              (1 + K' / (n : ℝ)) ^ r)), hcard, nsmul_eq_mul, Nat.cast_ofNat]
          dsimp [α0]; field_simp [hn_pos.ne', hsq_pos.ne']; ring)
      have h3 : ‖(1 + a / (n : ℂ)) ^ r * res 0‖ ≤ (Real.exp K * C₃) / ((n : ℝ) * Real.sqrt n) :=
        (norm_mul _ _).trans_le ((mul_le_mul hpow_a hres0 (norm_nonneg _) (by positivity)).trans_eq
          (by ring))
      have h4 : (5 * C₁ * M₁ + Real.exp K * C₃) / ((n : ℝ) * Real.sqrt n) ≤
          α0 * (1 + K' / (n : ℝ)) ^ (r + 1) :=
        (mul_one _).symm.trans_le (mul_le_mul (div_le_div_of_nonneg_right
          (by nlinarith [Real.one_le_exp hK]) (by positivity)) (one_le_pow₀ h1K'_ge1)
          zero_le_one (by dsimp [α0]; positivity))
      have hcomb : (r : ℝ) * α0 * ((1 + K / (n : ℝ)) * (1 + K' / (n : ℝ)) ^ r) +
          (r : ℝ) * α0 * ((10 * C₁ ^ 2 / (n : ℝ)) * (1 + K' / (n : ℝ)) ^ r) =
          (r : ℝ) * α0 * (1 + K' / (n : ℝ)) ^ (r + 1) := by
        rw [pow_succ' (1 + K' / (n : ℝ)) r]; dsimp [K']; ring
      rw [Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul]
      linarith [norm_add_le (A 0 0 * zr 0 + ∑ j ∈ Finset.univ.erase (0 : Fin 6), A 0 j * zr j)
          ((1 + a / (n : ℂ)) ^ r * res 0),
        norm_add_le (A 0 0 * zr 0) (∑ j ∈ Finset.univ.erase (0 : Fin 6), A 0 j * zr j),
        show (5 * C₁ * M₁) / ((n : ℝ) * Real.sqrt n) + (Real.exp K * C₃) / ((n : ℝ) * Real.sqrt n) =
          (5 * C₁ * M₁ + Real.exp K * C₃) / ((n : ℝ) * Real.sqrt n) by ring]
    · rw [hz_rec i, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6))]
      have h1 : ‖A i 0 * zr 0‖ ≤ ((r : ℝ) + 1) * (C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) *
            (1 + K' / (n : ℝ)) ^ (r + 1) := by
        rw [norm_mul]; refine (mul_le_mul (hdiff i 0 hi) hz0_r (norm_nonneg _)
          (by positivity)).trans ?_
        rw [show (C₁ / Real.sqrt n) * ((r : ℝ) * (C₅ * Real.exp K / ((n : ℝ) * Real.sqrt n)) *
            (1 + K' / (n : ℝ)) ^ r) =
          (C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) * ((r : ℝ) * (1 + K' / (n : ℝ)) ^ r) by
            field_simp [hsq_pos.ne', hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring]
        exact (mul_le_mul_of_nonneg_left hstep_growth (by positivity)).trans_eq (by ring)
      let Bi := M₁ / (n : ℝ) +
        (r : ℝ) * (2 * C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) * (1 + K' / (n : ℝ)) ^ r
      have h2 : ‖∑ j ∈ Finset.univ.erase (0 : Fin 6), A i j * zr j‖ ≤ (1 / 2) * (M₁ / (n : ℝ)) +
            ((r : ℝ) + 1) * (C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) *
              (1 + K' / (n : ℝ)) ^ (r + 1) := by
        have hs1 : ‖∑ j ∈ Finset.univ.erase (0 : Fin 6), A i j * zr j‖ ≤ (1 / 2) * Bi :=
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left
              (hzi_r j (Finset.ne_of_mem_erase hj)) (norm_nonneg _))).trans
            (((Finset.sum_mul _ _ Bi).symm).trans_le
              (mul_le_mul_of_nonneg_right (hcontr i hi) (by dsimp [Bi]; positivity)))
        have hs2 : (1 / 2) * ((r : ℝ) * (2 * C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) *
            (1 + K' / (n : ℝ)) ^ r) ≤ ((r : ℝ) + 1) *
            (C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) * (1 + K' / (n : ℝ)) ^ (r + 1) := by
          rw [show (1 / 2) * ((r : ℝ) * (2 * C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) *
              (1 + K' / (n : ℝ)) ^ r) =
            (C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) * ((r : ℝ) * (1 + K' / (n : ℝ)) ^ r) by ring]
          exact (mul_le_mul_of_nonneg_left hstep_growth (by positivity)).trans_eq (by ring)
        dsimp [Bi] at hs1; linarith
      have h3 : ‖(1 + a / (n : ℂ)) ^ r * res i‖ ≤ (1 / 2) * (M₁ / (n : ℝ)) := by
        rw [norm_mul]; refine (mul_le_mul hpow_a (hresi i hi) (norm_nonneg _)
          (by positivity)).trans ?_
        rw [show Real.exp K * (C₄ / (n : ℝ)) = (1 / 2) * ((2 * Real.exp K * C₄) / (n : ℝ)) by ring]
        gcongr
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [norm_add_le (A i 0 * zr 0 + ∑ j ∈ Finset.univ.erase (0 : Fin 6), A i j * zr j)
          ((1 + a / (n : ℂ)) ^ r * res i),
        norm_add_le (A i 0 * zr 0) (∑ j ∈ Finset.univ.erase (0 : Fin 6), A i j * zr j),
        show ((r : ℝ) + 1) * (C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) * (1 + K' / (n : ℝ)) ^ (r + 1) +
            ((r : ℝ) + 1) * (C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) * (1 + K' / (n : ℝ)) ^ (r + 1) =
          ((r : ℝ) * (2 * C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) +
            2 * C₁ * C₅ * Real.exp K / (n : ℝ) ^ 2) * (1 + K' / (n : ℝ)) ^ (r + 1) by ring]

private lemma norm_entry0_sub_transpose_mulVec_le (P : Matrix (Fin 6) (Fin 6) ℂ) (v : Fin 6 → ℂ)
    (hv0 : v 0 = 1) (r : ℝ) (hP : ∀ i : Fin 6, ‖P i 0‖ ≤ 36) (hv : ∀ i : Fin 6, i ≠ 0 → ‖v i‖ ≤ r) :
    ‖P 0 0 - (Pᵀ *ᵥ v) 0‖ ≤ 180 * r := by
  have hdiff : P 0 0 - (Pᵀ *ᵥ v) 0 = -∑ i ∈ Finset.univ.erase 0, P i 0 * v i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6)), hv0, mul_one]; ring
  rw [hdiff, norm_neg]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦
    (norm_mul _ _).trans_le (mul_le_mul (hP i) (hv i (Finset.ne_of_mem_erase hi))
      (norm_nonneg _) (by norm_num))).trans_eq ?_)
  simp [Finset.card_erase_of_mem, nsmul_eq_mul]; ring

private lemma norm_entry0j_le_of_transpose_mulVec (P : Matrix (Fin 6) (Fin 6) ℂ) (v : Fin 6 → ℂ)
    (hv0 : v 0 = 1) {j : Fin 6} {r1 r2 : ℝ}
    (hP : ∀ i : Fin 6, ‖P i j‖ ≤ 36) (hv : ∀ i : Fin 6, i ≠ 0 → ‖v i‖ ≤ r1)
    (hPv : ‖(Pᵀ *ᵥ v) j‖ ≤ r2) :
    ‖P 0 j‖ ≤ r2 + 180 * r1 := by
  have hdiff : P 0 j = (Pᵀ *ᵥ v) j - ∑ i ∈ Finset.univ.erase 0, P i j * v i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6)), hv0, mul_one]; ring
  have hsum : ‖∑ i ∈ Finset.univ.erase 0, P i j * v i‖ ≤ 180 * r1 :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi ↦
      (norm_mul _ _).trans_le (mul_le_mul (hP i) (hv i (Finset.ne_of_mem_erase hi))
        (norm_nonneg _) (by norm_num))).trans_eq (by
      simp [Finset.card_erase_of_mem, nsmul_eq_mul]; ring))
  rw [hdiff]
  exact (norm_sub_le _ _).trans (add_le_add hPv hsum)

private lemma hex_eff_diff_cancel (m : ℕ) (hm : 1 ≤ m) (lam : ℝ × ℝ) :
    let L : ℂ := 2 * (m : ℂ) + 1
    let d : ℂ :=
      (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
        (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0)
    (2 * (L ^ 3 + d) * (L + d) / (3 * L * (L ^ 2 + d))) *
        ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) -
      ((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
        ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) =
      -(hexEffDiffCoeff m : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) := by
  intro L d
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
  have hd_sq : d ^ 2 = if (2 * m + 1) % 3 = 0 then (0 : ℂ) else 1 := by
    have hm3 : (2 * m + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
    dsimp [d]; interval_cases (2 * m + 1) % 3 <;> norm_num
  have hd_eq : (d ^ 2 - 1) * d = 0 := by
    rw [hd_sq]; have hm3 : (2 * m + 1) % 3 < 3 := Nat.mod_lt _ (by decide)
    dsimp [d]; interval_cases (2 * m + 1) % 3 <;> norm_num
  have hD_cast : (hexEffDiffCoeff m : ℂ) =
      (5 * L ^ 4 - 8 * L ^ 3 + 3 * L ^ 2 - d * (3 * L ^ 2 - 8 * L + 5)) / (12 * (L ^ 2 + d)) := by
    rw [hexEffDiffCoeff_def]
    dsimp [L, d]
    push_cast
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  rw [hD_cast]
  have hnum : -((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) * (L ^ 2 + d)) +
      8 * L * (L ^ 3 + d) * (L + d) =
      L ^ 2 * (-(5 * L ^ 4 - 8 * L ^ 3 + 3 * L ^ 2 - d * (3 * L ^ 2 - 8 * L + 5))) := by
    have hpoly : ∀ X Y : ℂ, -((5 * X ^ 4 + 3 * X ^ 2 + 8 * X * Y) * (X ^ 2 + Y)) +
        8 * X * (X ^ 3 + Y) * (X + Y) =
        X ^ 2 * (-(5 * X ^ 4 - 8 * X ^ 3 + 3 * X ^ 2 - Y * (3 * X ^ 2 - 8 * X + 5))) :=
      fun _ _ ↦ by ring
    exact hpoly L d
  calc (2 * (L ^ 3 + d) * (L + d) / (3 * L * (L ^ 2 + d))) *
          ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) -
        ((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
          ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)
      = ((-((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) * (L ^ 2 + d)) +
          8 * L * (L ^ 3 + d) * (L + d)) / (12 * L ^ 2 * (L ^ 2 + d))) *
            ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) := by
          field_simp [hL_ne, hL2d_ne]; ring
    _ = -((5 * L ^ 4 - 8 * L ^ 3 + 3 * L ^ 2 - d * (3 * L ^ 2 - 8 * L + 5)) /
          (12 * (L ^ 2 + d))) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2) := by
          rw [hnum]; field_simp [hL_ne, hL2d_ne]

private lemma hex_rescaled_setup (m : ℕ) (lam : ℝ × ℝ) :
    let U := hex3FourierMatrix; let A1 := U * hexLinearJet m lam * Uᴴ
    let wLeft : Fin 6 → ℂ := fun j ↦
      if j = 0 then 0 else A1 0 j / (1 - hexCirculantEigenvalues m j)
    let a : ℂ := -(hexEffDiffCoeff m : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)
    let L : ℂ := 2 * (m : ℂ) + 1
    let d : ℂ :=
      (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
        (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0)
    let c₂ : ℂ := -((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
      ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)
    let R : ℝ := 4 * (2 * (m : ℝ) + 1)
    ∃ (B C₀ : ℝ), 0 < C₀ ∧ 1 ≤ B ∧ C₀ ≤ B ∧ R * ‖lam‖ + 1 ≤ B ∧ (R * ‖lam‖) ^ 2 ≤ B ∧
      ‖a‖ ≤ B ∧ ‖c₂‖ ≤ B ∧ (∀ p q : Fin 6, ‖A1 p q‖ ≤ B) ∧ (∀ j : Fin 6, ‖wLeft j‖ ≤ B) ∧
      B ≤ B ^ 2 ∧ B ^ 2 ≤ B ^ 5 ∧ (∀ lam' : ℝ × ℝ, ‖lam'‖ ≤ 1 →
        ‖((1 / 6 : ℂ) * ∑ s : Fin 6, ∑ s' : Fin 6, fourierMatrixHex m lam' s' s) -
          (1 - ((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
            ((lam'.1 : ℂ) ^ 2 + (lam'.2 : ℂ) ^ 2))‖ ≤ C₀ * ‖lam'‖ ^ 4) := by
  intro U A1 wLeft a L d c₂ R
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := fourierMatrixHex_uniform_taylor m
  obtain ⟨B, hB_eq⟩ : ∃ x, x = 1 + C₀ + (R * ‖lam‖ + 1) + (R * ‖lam‖) ^ 2 +
    (∑ p : Fin 6, ∑ q : Fin 6, ‖A1 p q‖) + (∑ j : Fin 6, ‖wLeft j‖) + ‖a‖ + ‖c₂‖ := ⟨_, rfl⟩
  have hnn : 0 ≤ C₀ ∧ 0 ≤ R * ‖lam‖ + 1 ∧ 0 ≤ (R * ‖lam‖) ^ 2 ∧ 0 ≤ ‖a‖ ∧ 0 ≤ ‖c₂‖ ∧
      0 ≤ ∑ p : Fin 6, ∑ q : Fin 6, ‖A1 p q‖ ∧ 0 ≤ ∑ j : Fin 6, ‖wLeft j‖ :=
    ⟨hC₀_pos.le, by dsimp [R]; positivity, by positivity, norm_nonneg a, norm_nonneg c₂,
     Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
     Finset.sum_nonneg fun _ _ ↦ norm_nonneg _⟩
  obtain ⟨hB1, hC₀_B, hR_B, hC₂_B, ha_B, hc2_B⟩ :
      1 ≤ B ∧ C₀ ≤ B ∧ R * ‖lam‖ + 1 ≤ B ∧ (R * ‖lam‖) ^ 2 ≤ B ∧ ‖a‖ ≤ B ∧ ‖c₂‖ ≤ B := by
    rw [hB_eq]; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨B, C₀, hC₀_pos, hB1, hC₀_B, hR_B, hC₂_B, ha_B, hc2_B, fun p q ↦ ?_, fun j ↦ ?_,
    by simpa using pow_le_pow_right₀ hB1 (by decide : 1 ≤ 2),
    pow_le_pow_right₀ hB1 (by decide : 2 ≤ 5), hC₀⟩
  · have hle := (Finset.single_le_sum (f := fun q : Fin 6 ↦ ‖A1 p q‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (f := fun i : Fin 6 ↦ ∑ q : Fin 6, ‖A1 i q‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ p))
    rw [hB_eq]; linarith
  · have hle := Finset.single_le_sum (f := fun j : Fin 6 ↦ ‖wLeft j‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    rw [hB_eq]; linarith

private lemma add_two_le_sum6 {x y a b c d e f : ℝ}
    (hx : x ≤ e) (hy : y ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) :
    x + y ≤ a + b + c + d + e + f := by linarith

private lemma sum4_le_sum6 {a b b2 c d e f x : ℝ}
    (ha : 0 ≤ a) (hbb2 : b ≤ b2) (hf : 0 ≤ f) (hx : x ≤ e) :
    c + d + b + x ≤ a + b2 + c + d + e + f := by linarith

private lemma hex_rescaled_residuals (m : ℕ) (hm : 1 ≤ m) (lam : ℝ × ℝ)
    (U : Matrix (Fin 6) (Fin 6) ℂ) (M : ℕ → Matrix (Fin 6) (Fin 6) ℂ)
    (A : ℕ → Matrix (Fin 6) (Fin 6) ℂ) (A1 : Matrix (Fin 6) (Fin 6) ℂ)
    (wLeft : Fin 6 → ℂ) (a c₂ L d : ℂ) (B C₀ K : ℝ)
    (hU : U = hex3FourierMatrix)
    (hM : M = fun n : ℕ ↦ fourierMatrixHex m (lam.1 / Real.sqrt (n : ℝ), lam.2 / Real.sqrt (n : ℝ)))
    (hA : A = fun n ↦ U * M n * Uᴴ)
    (hA1 : A1 = U * hexLinearJet m lam * Uᴴ)
    (ha : a = -(hexEffDiffCoeff m : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))
    (hL : L = 2 * (m : ℂ) + 1)
    (hd : d = (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
      (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0))
    (hc2 : c₂ = -((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
      ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))
    (hA00 : ∀ X : Matrix (Fin 6) (Fin 6) ℂ,
      (U * X * Uᴴ) 0 0 = (1 / 6 : ℂ) * ∑ s : Fin 6, ∑ s' : Fin 6, X s' s)
    (hw_schur : ∑ j ∈ Finset.univ.erase (0 : Fin 6), A1 j 0 * wLeft j =
      (2 * (L ^ 3 + d) * (L + d) / (3 * L * (L ^ 2 + d))) *
        ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))
    (hw_off : ∀ i : Fin 6, i ≠ 0 → A1 0 i + hexCirculantEigenvalues m i * wLeft i = wLeft i)
    (hw0 : wLeft 0 = 0)
    (hB1 : 1 ≤ B) (hC₀_B : C₀ ≤ B) (hR_B : 4 * (2 * (m : ℝ) + 1) * ‖lam‖ + 1 ≤ B)
    (hC₂_B : (4 * (2 * (m : ℝ) + 1) * ‖lam‖) ^ 2 ≤ B)
    (ha_B : ‖a‖ ≤ B) (hc2_B : ‖c₂‖ ≤ B)
    (hA1_B : ∀ p q : Fin 6, ‖A1 p q‖ ≤ B) (hw_B : ∀ j : Fin 6, ‖wLeft j‖ ≤ B)
    (hB2 : B ≤ B ^ 2) (hB25 : B ^ 2 ≤ B ^ 5)
    (hC₀ : ∀ lam' : ℝ × ℝ, ‖lam'‖ ≤ 1 →
      ‖((1 / 6 : ℂ) * ∑ s : Fin 6, ∑ s' : Fin 6, fourierMatrixHex m lam' s' s) -
        (1 - ((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
          ((lam'.1 : ℂ) ^ 2 + (lam'.2 : ℂ) ^ 2))‖ ≤ C₀ * ‖lam'‖ ^ 4)
    (hK_eq : K = B + B ^ 5 + 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN1 : B ^ 2 < (n : ℝ)) (hnN2 : (1110 * B) ^ 2 < (n : ℝ)) :
    let At : Matrix (Fin 6) (Fin 6) ℂ := (A n)ᵀ
    let sn : ℂ := ((1 / Real.sqrt n : ℝ) : ℂ)
    let v : Fin 6 → ℂ := fun j ↦ (if j = 0 then (1 : ℂ) else 0) + sn * wLeft j
    (∀ p q : Fin 6, p ≠ q → ‖At p q‖ ≤ (37 * B) / Real.sqrt n) ∧
    (∀ i : Fin 6, i ≠ 0 → ∑ j ∈ Finset.univ.erase (0 : Fin 6), ‖At i j‖ ≤ 1 / 2) ∧
    ‖At 0 0‖ ≤ 1 + K / (n : ℝ) ∧
    ‖(∑ j : Fin 6, At 0 j * v j) - (1 + a / (n : ℂ)) * v 0‖ ≤
      (217 * B ^ 5) / ((n : ℝ) * Real.sqrt n) ∧
    (∀ i : Fin 6, i ≠ 0 →
      ‖(∑ j : Fin 6, At i j * v j) - (1 + a / (n : ℂ)) * v i‖ ≤ (259 * B ^ 2) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]; exact_mod_cast hn1
  have hsq_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨hn_pos.le, ?_⟩
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  have hsq_sq : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
    exact_mod_cast Real.sq_sqrt hn_pos.le
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let E0 := Finset.univ.erase (0 : Fin 6)
  let sn : ℂ := ((1 / Real.sqrt n : ℝ) : ℂ)
  have hsn_n : ‖sn‖ = 1 / Real.sqrt n := by
    dsimp [sn]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hBn : B ≤ Real.sqrt n := (Real.le_sqrt (by positivity) hn_pos.le).mpr hnN1.le
  let v : Fin 6 → ℂ := fun j ↦ (if j = 0 then (1 : ℂ) else 0) + sn * wLeft j
  have hv0 : v 0 = 1 := by simp [v, hw0]
  let B_err : Matrix (Fin 6) (Fin 6) ℂ :=
    A n - (Matrix.diagonal (hexCirculantEigenvalues m) + sn • A1)
  have hsum_er : ∀ (f : Fin 6 → ℂ) {D : ℝ}, (∀ j, ‖f j‖ ≤ D) →
      ‖∑ j ∈ E0, f j * wLeft j‖ ≤ 6 * D * B := fun f D hf ↦ by
    have hD : 0 ≤ D := (norm_nonneg (f 0)).trans (hf 0)
    have hle_univ : ∑ j ∈ E0, D * B ≤ ∑ _j : Fin 6, D * B :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul]; exact mul_le_mul (hf j) (hw_B j) (norm_nonneg _) hD)).trans
      (hle_univ.trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]; ring))
  have hB_err : ∀ p q : Fin 6, ‖B_err p q‖ ≤ (36 * B) / (n : ℝ) := fun p q ↦ by
    rw [show B_err = U * (M n - (fourierMatrixHex m (0, 0) + sn • hexLinearJet m lam)) * Uᴴ by
      dsimp [B_err]; rw [hA, hA1, hU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hexFourierMatrix_conj_zero]]
    rw [hU]
    exact (hex_conj_entry_bound (B := B / (n : ℝ)) (by positivity) (fun s' s ↦ by
      rw [hM]; exact (hex_quad_err_bound m lam hn1
        (hR_B.trans hBn) s' s).trans (div_le_div_of_nonneg_right hC₂_B hn_pos.le)) p q).trans_eq
      (by ring)
  have hA_err : ∀ p q : Fin 6, ‖sn * A1 p q + B_err p q‖ ≤ (37 * B) / Real.sqrt n := fun p q ↦ by
    linarith [norm_add_le (sn * A1 p q) (B_err p q),
      (hB_err p q).trans (div_le_div_of_nonneg_left (by positivity) hsq_pos hsq_le_n),
      show ‖sn * A1 p q‖ ≤ B / Real.sqrt n by
        rw [norm_mul, hsn_n]; exact (mul_le_mul_of_nonneg_left (hA1_B p q)
          (by positivity)).trans_eq (by ring),
      show B / Real.sqrt n + (36 * B) / Real.sqrt n = (37 * B) / Real.sqrt n by ring]
  let At : Matrix (Fin 6) (Fin 6) ℂ := (A n)ᵀ
  have hdiff : ∀ p q : Fin 6, p ≠ q → ‖At p q‖ ≤ (37 * B) / Real.sqrt n := fun p q hpq ↦ by
    dsimp only [At]; rw [Matrix.transpose_apply,
      show A n q p = sn * A1 q p + B_err q p by
        dsimp [B_err]
        simp only [Matrix.diagonal_apply_ne _ hpq.symm, zero_add]
        ring]
    exact hA_err q p
  have hA00_t : ‖A n 0 0 - (1 + c₂ / (n : ℂ))‖ ≤ B ^ 5 / (n : ℝ) ^ 2 := by
    have hln : ‖(lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)‖ ≤ B / Real.sqrt n := by
      rw [Prod.norm_def, max_le_iff]; simp only [Real.norm_eq_abs, abs_div, abs_of_pos hsq_pos]
      refine ⟨?_, ?_⟩ <;> rw [div_le_div_iff_of_pos_right hsq_pos] <;>
        nlinarith [Real.norm_eq_abs lam.1 ▸ norm_fst_le lam,
          Real.norm_eq_abs lam.2 ▸ norm_snd_le lam, norm_nonneg lam, hR_B]
    have ht := hC₀ (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)
      (hln.trans (div_le_one_of_le₀ hBn hsq_pos.le))
    have hM00 : (A n) 0 0 = (1 / 6 : ℂ) * ∑ s : Fin 6, ∑ s' : Fin 6,
        fourierMatrixHex m (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) s' s := by
      rw [hA]; dsimp only; rw [hA00, hM]
    rw [← hM00, show (1 : ℂ) - ((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
        (((lam.1 / Real.sqrt n : ℝ) : ℂ) ^ 2 + ((lam.2 / Real.sqrt n : ℝ) : ℂ) ^ 2) =
        1 + c₂ / (n : ℂ) by
      rw [hc2]; push_cast; rw [div_pow, div_pow, hsq_sq]; ring] at ht
    exact ht.trans ((mul_le_mul hC₀_B ((pow_le_pow_left₀ (norm_nonneg _) hln 4).trans_eq (by
      rw [div_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Real.sq_sqrt hn_pos.le]))
      (by positivity) (by positivity)).trans_eq (by ring))
  have hinv_sq : sn * sn = 1 / (n : ℂ) := by
    have hsq_ne : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq_pos.ne'
    dsimp [sn]; push_cast; field_simp [hsq_ne]; linear_combination -hsq_sq
  have hcancel : c₂ + ∑ j ∈ E0, A1 j 0 * wLeft j = a := by
    have hcc := hex_eff_diff_cancel m hm lam
    dsimp only at hcc
    rw [hc2, ha, hL, hd]
    rw [hL, hd] at hw_schur
    dsimp [E0]; rw [hw_schur]; linear_combination hcc
  have hres0 : ‖(∑ j : Fin 6, At 0 j * v j) - (1 + a / (n : ℂ)) * v 0‖ ≤
      (217 * B ^ 5) / ((n : ℝ) * Real.sqrt n) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6)), hv0, mul_one, mul_one]
    have hdj : ∀ j ∈ E0, At 0 j * v j =
        (1 / (n : ℂ)) * (A1 j 0 * wLeft j) + sn * (B_err j 0 * wLeft j) := fun j hj ↦ by
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      dsimp only [At]; rw [Matrix.transpose_apply,
        show A n j 0 = sn * A1 j 0 + B_err j 0 by dsimp [B_err]; simp [hj0],
        show v j = sn * wLeft j by dsimp [v]; simp [hj0]]
      linear_combination (A1 j 0 * wLeft j) * hinv_sq
    rw [Finset.sum_congr rfl hdj, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [At]; rw [Matrix.transpose_apply]
    have hrew : A n 0 0 + ((1 / (n : ℂ)) * (∑ j ∈ E0, A1 j 0 * wLeft j) +
          sn * ∑ j ∈ E0, B_err j 0 * wLeft j) - (1 + a / (n : ℂ)) =
        (A n 0 0 - (1 + c₂ / (n : ℂ))) + sn * ∑ j ∈ E0, B_err j 0 * wLeft j := by
      rw [← hcancel]; field_simp [hn_ne]; ring
    rw [hrew]
    have h1 : ‖A n 0 0 - (1 + c₂ / (n : ℂ))‖ ≤ B ^ 5 / ((n : ℝ) * Real.sqrt n) :=
      hA00_t.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by rw [sq]; exact mul_le_mul_of_nonneg_left hsq_le_n hn_pos.le))
    have h2 : ‖sn * ∑ j ∈ E0, B_err j 0 * wLeft j‖ ≤ (216 * B ^ 5) / ((n : ℝ) * Real.sqrt n) := by
      rw [norm_mul, hsn_n]
      exact ((mul_le_mul_of_nonneg_left (hsum_er (fun j ↦ B_err j 0) fun j ↦ hB_err j 0)
        (by positivity)).trans_eq (by ring)).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB25 (by norm_num)) (by positivity))
    linarith [norm_add_le (A n 0 0 - (1 + c₂ / (n : ℂ))) (sn * ∑ j ∈ E0, B_err j 0 * wLeft j),
      show B ^ 5 / ((n : ℝ) * Real.sqrt n) + (216 * B ^ 5) / ((n : ℝ) * Real.sqrt n) =
        (217 * B ^ 5) / ((n : ℝ) * Real.sqrt n) by ring]
  have hresi : ∀ i : Fin 6, i ≠ 0 →
      ‖(∑ j : Fin 6, At i j * v j) - (1 + a / (n : ℂ)) * v i‖ ≤ (259 * B ^ 2) / (n : ℝ) := by
    intro i hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6)), hv0, mul_one]
    have htm : ∀ j ∈ E0, At i j * v j =
        sn * ((if j = i then hexCirculantEigenvalues m i else 0) * wLeft j) +
        (1 / (n : ℂ)) * (A1 j i * wLeft j) + sn * (B_err j i * wLeft j) := fun j hj ↦ by
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      dsimp only [At]; rw [Matrix.transpose_apply,
        show A n j i = (if j = i then hexCirculantEigenvalues m i else 0) +
          sn * A1 j i + B_err j i by
            dsimp [B_err]; simp [Matrix.diagonal_apply]; split_ifs with hji
            · subst hji; ring
            · ring,
        show v j = sn * wLeft j by dsimp [v]; simp [hj0]]
      linear_combination (A1 j i * wLeft j) * hinv_sq
    rw [Finset.sum_congr rfl htm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [At]; rw [Matrix.transpose_apply]
    have hite_sum : ∑ j ∈ E0, (if j = i then hexCirculantEigenvalues m i else 0) * wLeft j =
        hexCirculantEigenvalues m i * wLeft i := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', E0, Finset.mem_erase, ne_eq, hi,
        not_false_eq_true, Finset.mem_univ, and_self, ↓reduceIte]
    rw [hite_sum]
    have hzero : sn * (A1 0 i + hexCirculantEigenvalues m i * wLeft i - wLeft i) = 0 := by
      rw [hw_off i hi, sub_self, mul_zero]
    rw [show A n 0 i = sn * A1 0 i + B_err 0 i by dsimp [B_err]; simp [hi.symm],
      show v i = sn * wLeft i by dsimp [v]; simp [hi],
      show sn * A1 0 i + B_err 0 i + (sn * (hexCirculantEigenvalues m i * wLeft i) +
          (1 / (n : ℂ)) * (∑ j ∈ E0, A1 j i * wLeft j) +
          sn * (∑ j ∈ E0, B_err j i * wLeft j)) - (1 + a / (n : ℂ)) * (sn * wLeft i) =
        B_err 0 i + (1 / (n : ℂ)) * (∑ j ∈ E0, A1 j i * wLeft j) +
          sn * (∑ j ∈ E0, B_err j i * wLeft j) - (a / (n : ℂ)) * (sn * wLeft i) by
        linear_combination hzero]
    have h1_sq : (1 / Real.sqrt n) ≤ 1 := div_le_one_of_le₀ hsq_ge1 (by positivity)
    linarith [norm_sub_le (B_err 0 i + (1 / (n : ℂ)) * (∑ j ∈ E0, A1 j i * wLeft j) +
        sn * (∑ j ∈ E0, B_err j i * wLeft j)) ((a / (n : ℂ)) * (sn * wLeft i)),
      norm_add_le (B_err 0 i + (1 / (n : ℂ)) * (∑ j ∈ E0, A1 j i * wLeft j))
        (sn * (∑ j ∈ E0, B_err j i * wLeft j)),
      norm_add_le (B_err 0 i) ((1 / (n : ℂ)) * (∑ j ∈ E0, A1 j i * wLeft j)),
      (hB_err 0 i).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB2 (by norm_num)) hn_pos.le),
      show ‖(1 / (n : ℂ)) * (∑ j ∈ E0, A1 j i * wLeft j)‖ ≤ (6 * B ^ 2) / (n : ℝ) by
        rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_left (hsum_er (fun j ↦ A1 j i) fun j ↦ hA1_B j i)
          (by positivity)).trans_eq (by ring),
      show ‖sn * (∑ j ∈ E0, B_err j i * wLeft j)‖ ≤ (216 * B ^ 2) / (n : ℝ) by
        rw [norm_mul, hsn_n]; exact (mul_le_mul h1_sq
          (hsum_er (fun j ↦ B_err j i) fun j ↦ hB_err j i)
          (norm_nonneg _) zero_le_one).trans_eq (by ring),
      show ‖(a / (n : ℂ)) * (sn * wLeft i)‖ ≤ B ^ 2 / (n : ℝ) by
        have hsw : ‖sn * wLeft i‖ ≤ B := by
          rw [norm_mul, hsn_n]
          exact (mul_le_mul h1_sq (hw_B i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        rw [norm_mul, norm_div, Complex.norm_natCast]
        exact (mul_le_mul (div_le_div_of_nonneg_right ha_B hn_pos.le) hsw
          (norm_nonneg _) (by positivity)).trans_eq (by ring),
      show (36 * B ^ 2) / (n : ℝ) + (6 * B ^ 2) / (n : ℝ) + (216 * B ^ 2) / (n : ℝ) +
        B ^ 2 / (n : ℝ) = (259 * B ^ 2) / (n : ℝ) by ring]
  have hcontr : ∀ i : Fin 6, i ≠ 0 → ∑ j ∈ E0, ‖At i j‖ ≤ 1 / 2 := fun i hi ↦ by
    have hgt : 1110 * B ≤ Real.sqrt (n : ℝ) := (Real.le_sqrt (by positivity) hn_pos.le).mpr hnN2.le
    have hsmall : 5 * ((37 * B) / Real.sqrt n) ≤ 1 / 6 := by
      rw [show 5 * ((37 * B) / Real.sqrt n) = (185 * B) / Real.sqrt n by ring,
        div_le_iff₀ hsq_pos]; linarith
    have heig_le : ‖hexCirculantEigenvalues m i‖ ≤ 1 / 3 := by
      have hbd := (fourierMatrixHex_zero_eigenvalues m i).2 hm hi
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h3 : (3 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith
      exact hbd.trans (one_div_le_one_div_of_le (by norm_num) h3)
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans ((by
      rw [Finset.sum_add_distrib, Finset.sum_const, show E0.card = 5 by decide]
      simp only [Matrix.diagonal_apply, apply_ite norm, norm_zero, Finset.sum_ite_eq, E0,
        Finset.mem_erase, ne_eq, hi, not_false_eq_true, Finset.mem_univ, and_self,
        ↓reduceIte, nsmul_eq_mul, Nat.cast_ofNat]
      linarith :
      ∑ j ∈ E0, (‖Matrix.diagonal (hexCirculantEigenvalues m) i j‖ + (37 * B) / Real.sqrt n) ≤
        1 / 2))
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      dsimp only [At]; rw [Matrix.transpose_apply]
      linarith [norm_sub_norm_le (A n i i) (hexCirculantEigenvalues m i),
        show ‖A n i i - hexCirculantEigenvalues m i‖ ≤ (37 * B) / Real.sqrt n by
          rw [show A n i i - hexCirculantEigenvalues m i = sn * A1 i i + B_err i i by
            dsimp [B_err]; simp; ring]; exact hA_err i i]
    · simp only [Matrix.diagonal_apply, hij, ↓reduceIte, norm_zero, zero_add]
      exact hdiff i j hij
  have hA00_norm : ‖At 0 0‖ ≤ 1 + K / (n : ℝ) := by
    have h1b : ‖(1 : ℂ) + c₂ / (n : ℂ)‖ ≤ 1 + B / (n : ℝ) := by
      refine (norm_add_le (1 : ℂ) (c₂ / (n : ℂ))).trans ?_
      rw [norm_one, norm_div, Complex.norm_natCast]
      exact add_le_add (le_refl 1) (div_le_div_of_nonneg_right hc2_B hn_pos.le)
    have hdiv2 : B ^ 5 / (n : ℝ) ^ 2 ≤ B ^ 5 / (n : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hn_pos (by nlinarith)
    have hK_bd : B / (n : ℝ) + B ^ 5 / (n : ℝ) ≤ K / (n : ℝ) := by
      rw [← add_div, div_le_div_iff_of_pos_right hn_pos, hK_eq]; linarith
    dsimp only [At]; rw [Matrix.transpose_apply]
    have htri : ‖A n 0 0‖ ≤ ‖(1 : ℂ) + c₂ / (n : ℂ)‖ + ‖A n 0 0 - (1 + c₂ / (n : ℂ))‖ := by
      have hadd := norm_add_le ((1 : ℂ) + c₂ / (n : ℂ)) (A n 0 0 - (1 + c₂ / (n : ℂ)))
      rw [add_sub_cancel] at hadd; exact hadd
    exact (htri.trans (add_le_add h1b (hA00_t.trans hdiv2))).trans
      (by rw [add_assoc]; exact add_le_add (le_refl 1) hK_bd)
  exact ⟨hdiff, hcontr, hA00_norm, hres0, hresi⟩

private lemma hex_rescaled_row0_step (m : ℕ) (hm : 1 ≤ m) (lam : ℝ × ℝ)
    (U : Matrix (Fin 6) (Fin 6) ℂ) (M : ℕ → Matrix (Fin 6) (Fin 6) ℂ)
    (A : ℕ → Matrix (Fin 6) (Fin 6) ℂ) (A1 : Matrix (Fin 6) (Fin 6) ℂ)
    (wLeft : Fin 6 → ℂ) (a c₂ L d : ℂ) (B C₀ K M₁ C₅ K' Ct : ℝ)
    (hU : U = hex3FourierMatrix)
    (hM : M = fun n : ℕ ↦ fourierMatrixHex m (lam.1 / Real.sqrt (n : ℝ), lam.2 / Real.sqrt (n : ℝ)))
    (hA : A = fun n ↦ U * M n * Uᴴ)
    (hA1 : A1 = U * hexLinearJet m lam * Uᴴ)
    (hwLeft : wLeft = fun j ↦ if j = 0 then 0 else A1 0 j / (1 - hexCirculantEigenvalues m j))
    (ha : a = -(hexEffDiffCoeff m : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))
    (hL : L = 2 * (m : ℂ) + 1)
    (hd : d = (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
      (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0))
    (hc2 : c₂ = -((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
      ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))
    (hA00 : ∀ X : Matrix (Fin 6) (Fin 6) ℂ,
      (U * X * Uᴴ) 0 0 = (1 / 6 : ℂ) * ∑ s : Fin 6, ∑ s' : Fin 6, X s' s)
    (hAnn_bd : ∀ n : ℕ, ∀ p q : Fin 6, ‖(A n ^ n) p q‖ ≤ 36)
    (hw_schur : ∑ j ∈ Finset.univ.erase (0 : Fin 6), A1 j 0 * wLeft j =
      (2 * (L ^ 3 + d) * (L + d) / (3 * L * (L ^ 2 + d))) *
        ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2))
    (hw_off : ∀ i : Fin 6, i ≠ 0 → A1 0 i + hexCirculantEigenvalues m i * wLeft i = wLeft i)
    (hB1 : 1 ≤ B) (hC₀_B : C₀ ≤ B) (hR_B : 4 * (2 * (m : ℝ) + 1) * ‖lam‖ + 1 ≤ B)
    (hC₂_B : (4 * (2 * (m : ℝ) + 1) * ‖lam‖) ^ 2 ≤ B)
    (ha_B : ‖a‖ ≤ B) (hc2_B : ‖c₂‖ ≤ B)
    (hA1_B : ∀ p q : Fin 6, ‖A1 p q‖ ≤ B) (hw_B : ∀ j : Fin 6, ‖wLeft j‖ ≤ B)
    (hB2 : B ≤ B ^ 2) (hB25 : B ^ 2 ≤ B ^ 5)
    (hC₀ : ∀ lam' : ℝ × ℝ, ‖lam'‖ ≤ 1 →
      ‖((1 / 6 : ℂ) * ∑ s : Fin 6, ∑ s' : Fin 6, fourierMatrixHex m lam' s' s) -
        (1 - ((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
          ((lam'.1 : ℂ) ^ 2 + (lam'.2 : ℂ) ^ 2))‖ ≤ C₀ * ‖lam'‖ ^ 4)
    (hK_eq : K = B + B ^ 5 + 1) (hM₁_eq : M₁ = 518 * Real.exp K * B ^ 2 + 1)
    (hC₅_eq : C₅ = 185 * B * M₁ + 217 * Real.exp K * B ^ 5 + 1)
    (hK'_eq : K' = K + 10 * (37 * B) ^ 2)
    (hCt_eq : Ct = C₅ * Real.exp K * Real.exp K' + 2 * B * Real.exp K + M₁ +
      2 * 37 * B * C₅ * Real.exp K * Real.exp K' + 216 * B + 1)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN1 : B ^ 2 < (n : ℝ)) (hnN2 : (1110 * B) ^ 2 < (n : ℝ)) :
    ‖(A n ^ n) 0 0 - (1 + a / (n : ℂ)) ^ n‖ ≤ Ct / Real.sqrt n ∧
    (∀ j : Fin 6, j ≠ 0 → ‖(A n ^ n) 0 j‖ ≤ Ct / Real.sqrt n) := by
  have hK_nn : 0 ≤ K := by rw [hK_eq]; positivity
  have hK'_nn : 0 ≤ K' := by rw [hK'_eq]; positivity
  have hC₅_pos : 0 < C₅ := by rw [hC₅_eq, hM₁_eq]; positivity
  have hM1_nn : 0 ≤ M₁ := by rw [hM₁_eq]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨hn_pos.le, ?_⟩
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  let sn : ℂ := ((1 / Real.sqrt n : ℝ) : ℂ)
  have hsn_n : ‖sn‖ = 1 / Real.sqrt n := by
    dsimp [sn]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hw0 : wLeft 0 = 0 := by simp [hwLeft]
  let v : Fin 6 → ℂ := fun j ↦ (if j = 0 then (1 : ℂ) else 0) + sn * wLeft j
  have hv0 : v 0 = 1 := by simp [v, hw0]
  have hv_tail : ∀ j : Fin 6, j ≠ 0 → ‖v j‖ ≤ (1 / Real.sqrt n) * B := fun j hj ↦ by
    have hvj : v j = sn * wLeft j := by simp [v, hj]
    rw [hvj, norm_mul, hsn_n]; exact mul_le_mul_of_nonneg_left (hw_B j) (by positivity)
  let At : Matrix (Fin 6) (Fin 6) ℂ := (A n)ᵀ
  have hAt_pow : ∀ k : ℕ, At ^ k = (A n ^ k)ᵀ := fun k ↦ by
    dsimp only [At]; rw [Matrix.transpose_pow]
  obtain ⟨hdiff, hcontr, hA00_norm, hres0, hresi⟩ := hex_rescaled_residuals m hm lam U M A A1 wLeft
    a c₂ L d B C₀ K hU hM hA hA1 ha hL hd hc2 hA00 hw_schur hw_off hw0 hB1 hC₀_B hR_B hC₂_B ha_B
    hc2_B hA1_B hw_B hB2 hB25 hC₀ hK_eq hn1 hnN1 hnN2
  have ha_le_K : ‖a‖ ≤ K := by
    have hb5 : 0 ≤ B ^ 5 := by positivity
    linarith [ha_B, hK_eq]
  have h1a_norm : ‖(1 : ℂ) + a / (n : ℂ)‖ ≤ 1 + K / (n : ℝ) := by
    refine (norm_add_le (1 : ℂ) (a / (n : ℂ))).trans ?_
    rw [norm_one, norm_div, Complex.norm_natCast]
    exact add_le_add (le_refl 1) (div_le_div_of_nonneg_right ha_le_K hn_pos.le)
  have hM1_bd : 2 * Real.exp K * (259 * B ^ 2) ≤ M₁ := by
    have : 0 ≤ Real.exp K * B ^ 2 := by positivity
    linarith [hM₁_eq]
  have hC5_bd : 5 * (37 * B) * M₁ + Real.exp K * (217 * B ^ 5) ≤ C₅ := by
    have : 0 ≤ Real.exp K * B ^ 5 := by positivity
    linarith [hC₅_eq]
  have hvec := hex_pow_vec_err (a := a) (C₁ := 37 * B) (C₃ := 217 * B ^ 5) (C₄ := 259 * B ^ 2)
    (K := K) (M₁ := M₁) (C₅ := C₅) hn1 hK_nn (by positivity) hM1_bd hC5_bd hA00_norm h1a_norm
    hdiff hcontr hres0 hresi n le_rfl
  have h1e : (1 + K' / (n : ℝ)) ^ n ≤ Real.exp K' :=
    (pow_le_pow_left₀ (b := Real.exp (K' / (n : ℝ))) (by positivity)
      (by linarith [Real.add_one_le_exp (K' / (n : ℝ))]) n).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; exact mul_div_cancel₀ K' hn_pos.ne')
  have h1a_pow : ‖(1 + a / (n : ℂ)) ^ n‖ ≤ Real.exp K := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1a_norm n).trans
      ((pow_le_pow_left₀ (b := Real.exp (K / (n : ℝ))) (by positivity)
        (by linarith [Real.add_one_le_exp (K / (n : ℝ))]) n).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; exact mul_div_cancel₀ K hn_pos.ne'))
  have h180 : 180 * B ≤ 216 * B :=
    mul_le_mul_of_nonneg_right (by norm_num) (le_trans zero_le_one hB1)
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have hvec0 : ‖((A n ^ n)ᵀ *ᵥ v) 0 - (1 + a / (n : ℂ)) ^ n‖ ≤
        C₅ * Real.exp K * Real.exp K' / Real.sqrt n := by
      have hv' := hvec.1
      dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv'
      rw [hAt_pow] at hv'
      change ‖((A n ^ n)ᵀ *ᵥ v) 0 - (1 + a / (n : ℂ)) ^ n * v 0‖ ≤ _ at hv'
      rw [hv0, mul_one, ← hK'_eq] at hv'
      have hcancel : (n : ℝ) * (C₅ * Real.exp K / ((n : ℝ) * Real.sqrt n)) * Real.exp K' =
          C₅ * Real.exp K * Real.exp K' / Real.sqrt n := by
        rw [show (n : ℝ) * (C₅ * Real.exp K / ((n : ℝ) * Real.sqrt n)) =
          ((C₅ * Real.exp K / Real.sqrt n) / (n : ℝ)) * (n : ℝ) by ring,
          div_mul_cancel₀ _ hn_pos.ne']; ring
      exact (hv'.trans (mul_le_mul_of_nonneg_left h1e (by positivity))).trans_eq hcancel
    have hw_tail : ‖(A n ^ n) 0 0 - ((A n ^ n)ᵀ *ᵥ v) 0‖ ≤ (180 * B) / Real.sqrt n :=
      (norm_entry0_sub_transpose_mulVec_le (A n ^ n) v hv0 ((1 / Real.sqrt n) * B)
        (fun i ↦ hAnn_bd n i 0) hv_tail).trans_eq (by ring)
    have htri := norm_add_le ((A n ^ n) 0 0 - ((A n ^ n)ᵀ *ᵥ v) 0)
      (((A n ^ n)ᵀ *ᵥ v) 0 - (1 + a / (n : ℂ)) ^ n)
    rw [sub_add_sub_cancel] at htri
    have hsub : ‖(A n ^ n) 0 0 - (1 + a / (n : ℂ)) ^ n‖ ≤
        (180 * B) / Real.sqrt n + C₅ * Real.exp K * Real.exp K' / Real.sqrt n :=
      htri.trans (add_le_add hw_tail hvec0)
    refine hsub.trans ?_
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [hCt_eq]
    exact add_two_le_sum6 h180 (le_refl _) (by positivity) hM1_nn (by positivity) zero_le_one
  · have hvecj : ‖((A n ^ n)ᵀ *ᵥ v) j - (1 + a / (n : ℂ)) ^ n * v j‖ ≤
        M₁ / (n : ℝ) + (2 * 37 * B * C₅ * Real.exp K * Real.exp K') / (n : ℝ) := by
      have hvj' := hvec.2 j hj
      dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hvj'
      rw [hAt_pow, ← hK'_eq] at hvj'
      have hcancel : (n : ℝ) * (2 * (37 * B) * C₅ * Real.exp K / (n : ℝ) ^ 2) * Real.exp K' =
          2 * 37 * B * C₅ * Real.exp K * Real.exp K' / (n : ℝ) := by
        field_simp [hn_pos.ne']
      have hle_j := add_le_add (le_refl (M₁ / (n : ℝ)))
        (mul_le_mul_of_nonneg_left h1e (by positivity :
          0 ≤ (n : ℝ) * (2 * (37 * B) * C₅ * Real.exp K / (n : ℝ) ^ 2)))
      exact (hvj'.trans hle_j).trans_eq (by rw [hcancel])
    have hpow_vj : ‖(1 + a / (n : ℂ)) ^ n * v j‖ ≤ (B * Real.exp K) / Real.sqrt n := by
      rw [norm_mul]
      exact (mul_le_mul h1a_pow (hv_tail j hj) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hPv : ‖((A n ^ n)ᵀ *ᵥ v) j‖ ≤
        (M₁ + 2 * 37 * B * C₅ * Real.exp K * Real.exp K' + B * Real.exp K) / Real.sqrt n := by
      have htri := norm_add_le (((A n ^ n)ᵀ *ᵥ v) j - (1 + a / (n : ℂ)) ^ n * v j)
        ((1 + a / (n : ℂ)) ^ n * v j)
      rw [sub_add_cancel] at htri
      have hsum_nn : 0 ≤ M₁ + 2 * 37 * B * C₅ * Real.exp K * Real.exp K' := by positivity
      have hle1 : M₁ / (n : ℝ) + 2 * 37 * B * C₅ * Real.exp K * Real.exp K' / (n : ℝ) ≤
          (M₁ + 2 * 37 * B * C₅ * Real.exp K * Real.exp K') / Real.sqrt n := by
        rw [← add_div]
        exact div_le_div_of_nonneg_left hsum_nn hsq_pos hsq_le_n
      have hcomb := htri.trans (add_le_add hvecj hpow_vj)
      exact hcomb.trans
        ((add_le_add hle1 (le_refl _)).trans_eq (add_div _ _ _).symm)
    have hmain := norm_entry0j_le_of_transpose_mulVec (A n ^ n) v hv0
      (fun i ↦ hAnn_bd n i j) hv_tail hPv
    have h180_eq : 180 * ((1 / Real.sqrt n) * B) = (180 * B) / Real.sqrt n := by ring
    rw [h180_eq] at hmain
    refine hmain.trans ?_
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [hCt_eq]
    have hbexp : B * Real.exp K ≤ 2 * B * Real.exp K := by
      have : 0 ≤ B * Real.exp K := by positivity
      linarith
    exact sum4_le_sum6 (by positivity) hbexp zero_le_one h180

private lemma hex_rescaled_row0_bound (m : ℕ) (hm : 1 ≤ m) (lam : ℝ × ℝ) :
    let U := hex3FourierMatrix
    let M : ℕ → Matrix (Fin 6) (Fin 6) ℂ := fun n ↦
      fourierMatrixHex m (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)
    let A : ℕ → Matrix (Fin 6) (Fin 6) ℂ := fun n ↦ U * M n * Uᴴ
    let a : ℂ := -(hexEffDiffCoeff m : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)
    ∃ (N₀ : ℕ) (Ct : ℝ), 0 < Ct ∧ ∀ n : ℕ, N₀ ≤ n →
      ‖(A n ^ n) 0 0 - (1 + a / (n : ℂ)) ^ n‖ ≤ Ct / Real.sqrt n ∧
      (∀ j : Fin 6, j ≠ 0 → ‖(A n ^ n) 0 j‖ ≤ Ct / Real.sqrt n) := by
  intro U M A a
  have hconj_pow : ∀ n k : ℕ, A n ^ k = U * M n ^ k * Uᴴ := fun n k ↦ by
    induction k with
    | zero => simp [A, U, hexFourier_unitary.1]
    | succ r ih =>
      calc A n ^ (r + 1) = (U * M n ^ r * Uᴴ) * (U * M n * Uᴴ) := by rw [pow_succ, ih]
        _ = U * (M n ^ r * (Uᴴ * U) * M n) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * M n ^ (r + 1) * Uᴴ := by
            rw [hexFourier_unitary.2, Matrix.mul_one, ← pow_succ]
  have hAnn_bd : ∀ n : ℕ, ∀ p q : Fin 6, ‖(A n ^ n) p q‖ ≤ 36 := fun n p q ↦ by
    rw [hconj_pow n n]; exact hexFourierMatrix_pow_entry_bound m lam n n p q
  have hA00 : ∀ X : Matrix (Fin 6) (Fin 6) ℂ,
      (U * X * Uᴴ) 0 0 = (1 / 6 : ℂ) * ∑ s : Fin 6, ∑ s' : Fin 6, X s' s := fun X ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, hex3FourierMatrix_def,
      hexFourierBasis_eq_omega', Fin.val_zero, zero_mul, pow_zero, mul_one,
      Complex.star_def, Complex.conj_ofReal]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [show ((1 / Real.sqrt 6 : ℝ) : ℂ) * X s' s * ((1 / Real.sqrt 6 : ℝ) : ℂ) =
      (((1 / Real.sqrt 6 : ℝ) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ)) * X s' s by ring,
      hexFourier_inv_six']
  let A1 : Matrix (Fin 6) (Fin 6) ℂ := U * hexLinearJet m lam * Uᴴ
  let wLeft : Fin 6 → ℂ := fun j ↦
    if j = 0 then 0 else A1 0 j / (1 - hexCirculantEigenvalues m j)
  let L : ℂ := 2 * (m : ℂ) + 1
  let d : ℂ :=
    (if (2 * m + 1) % 3 = 2 then (1 : ℂ) else 0) -
      (if (2 * m + 1) % 3 = 1 then (1 : ℂ) else 0)
  let c₂ : ℂ := -((5 * L ^ 4 + 3 * L ^ 2 + 8 * L * d) / (12 * L ^ 2)) *
    ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)
  obtain ⟨_, hw_schur, _, hw_off⟩ := hex_schur_coupling m hm lam
  obtain ⟨B, C₀, _hC₀_pos, hB1, hC₀_B, hR_B, hC₂_B, ha_B, hc2_B, hA1_B, hw_B, hB2, hB25, hC₀⟩ :=
    hex_rescaled_setup m lam
  obtain ⟨K, hK_eq⟩ : ∃ x, x = B + B ^ 5 + 1 := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁_eq⟩ : ∃ x, x = 518 * Real.exp K * B ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨C₅, hC₅_eq⟩ : ∃ x, x = 185 * B * M₁ + 217 * Real.exp K * B ^ 5 + 1 := ⟨_, rfl⟩
  obtain ⟨K', hK'_eq⟩ : ∃ x, x = K + 10 * (37 * B) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Ct, hCt_eq⟩ : ∃ x, x = C₅ * Real.exp K * Real.exp K' + 2 * B * Real.exp K + M₁ +
    2 * 37 * B * C₅ * Real.exp K * Real.exp K' + 216 * B + 1 := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (B ^ 2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((1110 * B) ^ 2)
  let N₀ : ℕ := max (max N₁ N₂) 1
  have hCt_pos : 0 < Ct := by
    have hK_nn : 0 ≤ K := by rw [hK_eq]; positivity
    have hM1_pos : 0 < M₁ := by rw [hM₁_eq]; positivity
    have hC5_pos : 0 < C₅ := by rw [hC₅_eq]; positivity
    rw [hCt_eq]; positivity
  refine ⟨N₀, Ct, hCt_pos, fun n hn ↦ ?_⟩
  exact hex_rescaled_row0_step m hm lam U M A A1 wLeft a c₂ L d B C₀ K M₁ C₅ K' Ct
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hA00 hAnn_bd hw_schur hw_off hB1 hC₀_B hR_B hC₂_B
    ha_B hc2_B hA1_B hw_B hB2 hB25 hC₀ hK_eq hM₁_eq hC₅_eq hK'_eq hCt_eq (by omega)
    (lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (by omega)))
    (lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (by omega)))

/-- General odd-`Λ` diffusive `n`-step Fourier scaling limit for hexagonal tilings (`Λ = 2m + 1`,
`1 ≤ m`): for any initial sector weight vector `ρ₀ : Fin 6 → ℂ` and frequency `λ : ℝ × ℝ`, the
total Fourier mass `∑ s', (fourierMatrixHex m (λ / √n) ^ n *ᵥ ρ₀) s'` converges as `n → ∞` to
`exp(-hexEffDiffCoeff m * (λ₁² + λ₂²)) * ∑ s, ρ₀ s`. -/
theorem tendsto_fourier_hex_rescaled (m : ℕ) (hm : 1 ≤ m) (lam : ℝ × ℝ) (ρ₀ : Fin 6 → ℂ) :
    Tendsto (fun n : ℕ ↦ ∑ s' : Fin 6,
      ((fourierMatrixHex m (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n) ^ n) *ᵥ ρ₀) s')
      atTop (nhds (Complex.exp (-(hexEffDiffCoeff m : ℂ) *
        ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)) * ∑ s : Fin 6, ρ₀ s)) := by
  let U := hex3FourierMatrix
  let M : ℕ → Matrix (Fin 6) (Fin 6) ℂ := fun n ↦
    fourierMatrixHex m (lam.1 / Real.sqrt n, lam.2 / Real.sqrt n)
  let A : ℕ → Matrix (Fin 6) (Fin 6) ℂ := fun n ↦ U * M n * Uᴴ
  let η : Fin 6 → ℂ := U *ᵥ ρ₀
  have hU0 : ∀ s : Fin 6, U 0 s = ((1 / Real.sqrt 6 : ℝ) : ℂ) := fun s ↦ by
    dsimp only [U]
    rw [hex3FourierMatrix_def, hex3FourierBasis_def, Fin.val_zero, zero_mul, pow_zero, mul_one]
  have hsum_id : ∀ n : ℕ, (∑ s' : Fin 6, (M n ^ n *ᵥ ρ₀) s') =
      ((Real.sqrt 6 : ℝ) : ℂ) * ∑ j : Fin 6, (A n ^ n) 0 j * η j := fun n ↦ by
    have hconj : ∀ r : ℕ, A n ^ r = U * M n ^ r * Uᴴ := fun r ↦ by
      induction r with
      | zero => simp [A, U, hexFourier_unitary.1]
      | succ k ihk =>
        calc A n ^ (k + 1) = (U * M n ^ k * Uᴴ) * (U * M n * Uᴴ) := by rw [pow_succ, ihk]
          _ = U * (M n ^ k * (Uᴴ * U) * M n) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * M n ^ (k + 1) * Uᴴ := by
              rw [hexFourier_unitary.2, Matrix.mul_one, ← pow_succ]
    have hvec : (A n ^ n) *ᵥ η = U *ᵥ (M n ^ n *ᵥ ρ₀) := by
      dsimp only [η]
      calc (A n ^ n) *ᵥ (U *ᵥ ρ₀)
          = (A n ^ n * U) *ᵥ ρ₀ := by rw [Matrix.mulVec_mulVec]
        _ = (U * M n ^ n * (Uᴴ * U)) *ᵥ ρ₀ := by
            rw [hconj n]; simp only [Matrix.mul_assoc]
        _ = (U * M n ^ n) *ᵥ ρ₀ := by rw [hexFourier_unitary.2, Matrix.mul_one]
        _ = U *ᵥ (M n ^ n *ᵥ ρ₀) := by rw [Matrix.mulVec_mulVec]
    have h0 := congrFun hvec 0
    simp only [Matrix.mulVec, dotProduct, hU0, ← Finset.mul_sum] at h0
    rw [h0, ← mul_assoc, hexFourier_sqrt_six_mul, one_mul]
    simp only [Matrix.mulVec, dotProduct]
  have hη0 : ((Real.sqrt 6 : ℝ) : ℂ) * η 0 = ∑ s : Fin 6, ρ₀ s := by
    simp only [η, Matrix.mulVec, dotProduct, hU0, ← Finset.mul_sum]
    rw [← mul_assoc, hexFourier_sqrt_six_mul, one_mul]
  let a : ℂ := -(hexEffDiffCoeff m : ℂ) * ((lam.1 : ℂ) ^ 2 + (lam.2 : ℂ) ^ 2)
  obtain ⟨N₀, Ct, hCt_pos, hbd⟩ := hex_rescaled_row0_bound m hm lam
  have h0_lim : Tendsto (fun n : ℕ ↦ (A n ^ n) 0 0) atTop (nhds (Complex.exp a)) := by
    have hdiff_lim : Tendsto (fun n : ℕ ↦ (A n ^ n) 0 0 - (1 + a / (n : ℂ)) ^ n)
        atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₄, hN₄⟩ := exists_nat_gt ((Ct / ε) ^ 2); refine ⟨max N₀ (max N₄ 1), fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hgt : Ct / ε < Real.sqrt (n : ℝ) := (Real.lt_sqrt (div_nonneg hCt_pos.le hε.le)).mpr
        (lt_of_lt_of_le hN₄ (Nat.cast_le.mpr (by omega)))
      rw [dist_zero_right]; refine (hbd n (by omega)).1.trans_lt ?_
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)]; rw [div_lt_iff₀ hε] at hgt; linarith
    simpa using (hdiff_lim.add (Complex.tendsto_one_add_div_pow_exp a)).congr fun n ↦ by ring
  have hj_lim : ∀ j : Fin 6, j ≠ 0 → Tendsto (fun n : ℕ ↦ (A n ^ n) 0 j) atTop (nhds 0) := by
    intro j hj; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₄, hN₄⟩ := exists_nat_gt ((Ct / ε) ^ 2); refine ⟨max N₀ (max N₄ 1), fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : Ct / ε < Real.sqrt (n : ℝ) := (Real.lt_sqrt (div_nonneg hCt_pos.le hε.le)).mpr
      (lt_of_lt_of_le hN₄ (Nat.cast_le.mpr (by omega)))
    rw [dist_zero_right]; refine ((hbd n (by omega)).2 j hj).trans_lt ?_
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)]; rw [div_lt_iff₀ hε] at hgt; linarith
  have hsum_lim : Tendsto (fun n : ℕ ↦
      ((Real.sqrt 6 : ℝ) : ℂ) * ∑ j : Fin 6, (A n ^ n) 0 j * η j) atTop
      (nhds (Complex.exp a * ∑ s : Fin 6, ρ₀ s)) := by
    have hterm : ∀ j : Fin 6, Tendsto (fun n : ℕ ↦ (A n ^ n) 0 j * η j) atTop
        (nhds (if j = 0 then Complex.exp a * η 0 else 0)) := fun j ↦ by
      split_ifs with h0
      · subst h0; exact h0_lim.mul_const (η 0)
      · simpa using (hj_lim j h0).mul_const (η j)
    have hfin : Tendsto (fun n : ℕ ↦ ∑ j : Fin 6, (A n ^ n) 0 j * η j) atTop
        (nhds (∑ j : Fin 6, if j = 0 then Complex.exp a * η 0 else 0)) := by
      simp_rw [Fin.sum_univ_six]
      exact (((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add
        (hterm 4)).add (hterm 5)
    have hrhs : (∑ j : Fin 6, if j = 0 then Complex.exp a * η 0 else 0) = Complex.exp a * η 0 := by
      simp
    rw [hrhs] at hfin
    have hmul := hfin.const_mul ((Real.sqrt 6 : ℝ) : ℂ)
    rw [show ((Real.sqrt 6 : ℝ) : ℂ) * (Complex.exp a * η 0) =
        Complex.exp a * (((Real.sqrt 6 : ℝ) : ℂ) * η 0) by ring, hη0] at hmul
    exact hmul
  exact hsum_lim.congr fun n ↦ (hsum_id n).symm

/-! ### 3. General Odd-`Λ` Two-Dimensional Inverse Fourier Gaussian Density -/

/-- Exact 2D inverse Fourier transform of `exp(-n D(m) (λ₁² + λ₂²))`, yielding the normal
diffusion density `(1 / (4 π n D(m))) exp(-(x₁² + x₂²) / (4 n D(m)))` for every `1 ≤ m` and
`1 ≤ n`. -/
theorem inverseFourier_gaussian2D_hex (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (x : ℝ × ℝ) :
    (1 / (4 * Real.pi ^ 2 : ℂ)) * ∫ lam1 : ℝ, ∫ lam2 : ℝ,
      Complex.exp (-Complex.I * ((lam1 : ℂ) * x.1 + (lam2 : ℂ) * x.2)) *
        Complex.exp (-(n : ℂ) * (hexEffDiffCoeff m : ℂ) *
          ((lam1 : ℂ) ^ 2 + (lam2 : ℂ) ^ 2)) =
    (((1 / (4 * Real.pi * (n : ℝ) * hexEffDiffCoeff m)) *
      Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / (4 * (n : ℝ) * hexEffDiffCoeff m)) : ℝ) : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hD_pos : 0 < hexEffDiffCoeff m := hexEffDiffCoeff_pos m hm
  have hD_ne : hexEffDiffCoeff m ≠ 0 := hD_pos.ne'
  set b : ℝ := (n : ℝ) * hexEffDiffCoeff m
  have hb_pos : 0 < b := mul_pos hn_pos hD_pos
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
  let I1 : ℝ → ℂ := fun y ↦ ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ)) *
    Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2)
  let c0 : ℂ := ((Real.pi / b : ℝ) : ℂ) ^ (1 / 2 : ℂ)
  have h1d : ∀ y : ℝ, I1 y = c0 * Complex.exp (-((y : ℂ) ^ 2) / (4 * (b : ℂ))) := fun y ↦ by
    dsimp [I1, c0]
    trans (∫ t : ℝ, Complex.exp (Complex.I * -(y : ℂ) * (t : ℂ)) *
      Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2))
    · exact integral_congr_ae (Eventually.of_forall fun t : ℝ ↦ by push_cast; ring_nf)
    · rw [fourierIntegral_gaussian hb_pos (-y)]
      push_cast; ring_nf
  have hfact : (∫ lam1 : ℝ, ∫ lam2 : ℝ,
        Complex.exp (-Complex.I * ((lam1 : ℂ) * x.1 + (lam2 : ℂ) * x.2)) *
          Complex.exp (-(n : ℂ) * (hexEffDiffCoeff m : ℂ) *
            ((lam1 : ℂ) ^ 2 + (lam2 : ℂ) ^ 2))) =
      I1 x.1 * I1 x.2 := by
    have hstep : ∀ lam1 : ℝ, (∫ lam2 : ℝ,
        Complex.exp (-Complex.I * ((lam1 : ℂ) * x.1 + (lam2 : ℂ) * x.2)) *
          Complex.exp (-(n : ℂ) * (hexEffDiffCoeff m : ℂ) *
            ((lam1 : ℂ) ^ 2 + (lam2 : ℂ) ^ 2))) =
        (Complex.exp (-Complex.I * (lam1 : ℂ) * x.1) *
          Complex.exp (-(b : ℂ) * (lam1 : ℂ) ^ 2)) * I1 x.2 := fun lam1 ↦ by
      dsimp [I1]; rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun lam2 : ℝ ↦ ?_); dsimp only
      rw [show -Complex.I * ((lam1 : ℂ) * x.1 + (lam2 : ℂ) * x.2) =
          (-Complex.I * (lam1 : ℂ) * x.1) + (-Complex.I * (lam2 : ℂ) * x.2) by ring,
        show -(n : ℂ) * (hexEffDiffCoeff m : ℂ) * ((lam1 : ℂ) ^ 2 + (lam2 : ℂ) ^ 2) =
          (-(b : ℂ) * (lam1 : ℂ) ^ 2) + (-(b : ℂ) * (lam2 : ℂ) ^ 2) by dsimp [b]; push_cast; ring,
        Complex.exp_add, Complex.exp_add]; ring
    rw [integral_congr_ae (Eventually.of_forall hstep), MeasureTheory.integral_mul_const]
  have hcpow_sq : c0 * c0 = ((Real.pi / b : ℝ) : ℂ) := by
    dsimp [c0]; rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  rw [hfact, h1d x.1, h1d x.2, mul_mul_mul_comm, hcpow_sq, ← Complex.exp_add,
    show -((x.1 : ℂ) ^ 2) / (4 * (b : ℂ)) + -((x.2 : ℂ) ^ 2) / (4 * (b : ℂ)) =
      ((-(x.1 ^ 2 + x.2 ^ 2) / (4 * (n : ℝ) * hexEffDiffCoeff m) : ℝ) : ℂ) by
        dsimp [b]; push_cast; ring, ← Complex.ofReal_exp]
  dsimp [b]; push_cast; field_simp [Real.pi_ne_zero, hn_pos.ne', hD_ne]

end Papers.arxiv_2501_00182

end
