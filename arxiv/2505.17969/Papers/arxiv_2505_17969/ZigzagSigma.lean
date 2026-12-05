module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Poggioni, Didier Clamond, Yves
   D'Angelo, "A new class of finite difference methods: The zigzag schemes", arXiv:2505.17969
   (v1), https://arxiv.org/abs/2505.17969v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2505_17969.ClassicalSchemes
public import Papers.arxiv_2505_17969.ZigzagSchemes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infinite-Order Zigzag Weights and Zigzag $\sigma$-Factors

Formalization of the infinite-order collocated zigzag weights $Z_\infty^j$, convergence
$Z_N^j \to Z_\infty^j$ as $N \to \infty$, decay $Z_\infty^j \to 0$ as $j \to \infty$, and the
zigzag spectral transfer functions ($\sigma$-factors) $\sigma_Z(k, N)$ and $\sigma_Z(k, \infty)$
from Sections 4.1 and 4.2 of Poggioni, Clamond, and D'Angelo (`arXiv:2505.17969v1`).

## Main declarations

* `Papers.arxiv_2505_17969.zigzagCoeffInf`,
  `Papers.arxiv_2505_17969.zigzagCoeffInf_odd_eq_neg_even`,
  `Papers.arxiv_2505_17969.tendsto_zigzagCoeff`,
  `Papers.arxiv_2505_17969.tendsto_zigzagCoeffInf`: infinite-order zigzag weights
  $Z_\infty^{2\ell} = -Z_\infty^{2\ell+1} = (-1)^{\ell+1} (2\ell)! / (4^\ell (\ell!)^2)$
  (Equation (26) `\eqref{vanishingZZcoeffsEq}`), convergence $Z_N^j \to Z_\infty^j$ as
  $N \to \infty$, and decay $Z_\infty^j \to 0$ as $j \to \infty$.
* `Papers.arxiv_2505_17969.zigzagSigma`: $N$-th order zigzag $\sigma$-factor $\sigma_Z(k, N)$
  from Equation (28) with orientation sign $s \in \{-1, 1\}$ (`s = 1` forward-first, `s = -1`
  backward-first).
* `Papers.arxiv_2505_17969.zigzagDiff1_exp_I`: action of the $N$-th order collocated zigzag
  operator on pure Fourier modes $x \mapsto e^{i k x}$ (Equation (27)).
* `Papers.arxiv_2505_17969.zigzagSigma_conj`, `Papers.arxiv_2505_17969.zigzagSigma_neg`,
  `Papers.arxiv_2505_17969.zigzagSigma_zero`,
  `Papers.arxiv_2505_17969.zigzagSigma_two_nyquist`,
  `Papers.arxiv_2505_17969.re_zigzagSigma_nyquist`: orientation-conjugation symmetry,
  wavenumber conjugate symmetry, consistency $\sigma_Z(0, N) = 1$, vanishing at $2 k_{\max}$,
  and vanishing real part at $k_{\max}$.
* `Papers.arxiv_2505_17969.zigzagSigma_one_eq`, `Papers.arxiv_2505_17969.zigzagSigma_two_eq`,
  `Papers.arxiv_2505_17969.zigzagSigma_three_eq`,
  `Papers.arxiv_2505_17969.zigzagSigma_four_eq`,
  `Papers.arxiv_2505_17969.zigzagDiff1_one_eq_forwardDiff1`,
  `Papers.arxiv_2505_17969.zigzagSigma_one_eq_forwardSigma`: explicit exponential-polynomial
  formulas for orders $N = 1, 2, 3, 4$ and coincidence of the first-order forward-first zigzag
  scheme with the first-order forward scheme.
* `Papers.arxiv_2505_17969.zigzagSigmaInf`: infinite-order zigzag $\sigma$-factor
  $\sigma_Z(k, \infty)$ from Equation (29), together with `zigzagArsinhTerm`,
  `zigzagArsinhTermPaper` (documenting the factorial exponent typo in Equation (30)), and
  `zigzagLogHalfTerm` (Equation (31)).

## Source correspondence

`zigzag.tex` (`arXiv:2505.17969v1`):
* Section 4.1 (Equation (26) `\eqref{vanishingZZcoeffsEq}`): `zigzagCoeffInf`,
  `zigzagCoeffInf_odd_eq_neg_even`, `tendsto_zigzagCoeff`, `tendsto_zigzagCoeffInf`.
* Section 4.2 (Equations (27)–(31)) & Sections 5.1.3, 5.2.5–5.2.6 ($N = 1$ coincidence and
  Equations (44), (57), (59), (60)): `zigzagSigma`, `zigzagDiff1_exp_I`, `zigzagSigma_conj`,
  `zigzagSigma_neg`, `zigzagSigma_zero`, `zigzagSigma_two_nyquist`, `re_zigzagSigma_nyquist`,
  `zigzagDiff1_one_eq_forwardDiff1`, `zigzagSigma_one_eq_forwardSigma`, `zigzagSigma_one_eq`,
  `zigzagSigma_two_eq`, `zigzagSigma_three_eq`, `zigzagSigma_four_eq`, `zigzagSigmaInf`,
  `zigzagArsinhTerm`, `zigzagArsinhTermPaper`, `zigzagLogHalfTerm`.

## Formalization Notes

* In Section 4.2, Equation (30) writes `(l!)^2` instead of `((l - 1)!)^2` in the denominator of
  the $\mathrm{arcsinh}(X)$ power series and omits the factor $X^{2l - 1} / (2l - 1)$ on the
  left-hand side (`zigzagArsinhTermPaper_two_ne`).
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2505_17969

/-! ### Infinite-Order Zigzag Coefficients $Z_\infty^j$ and Decay as $j \to \infty$ -/

/-- Infinite-order collocated zigzag coefficient `Z_∞^j`:
`Z_∞^{2l} = (-1)^{l+1} (2l)! / (4^l (l!)^2)` and `Z_∞^{2l+1} = -Z_∞^{2l}` for `l ≥ 1`,
with `Z_∞^0 = 0` and `Z_∞^1 = 1`. -/
noncomputable def zigzagCoeffInf (j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j = 1 then 1
  else
    let l := j / 2
    (-1 : ℝ) ^ (l + 1 + j % 2) * (Nat.factorial (2 * l) : ℝ) /
      ((4 : ℝ) ^ l * ((Nat.factorial l : ℝ) ^ 2))

/-- Definitional unfolding of `zigzagCoeffInf`. -/
lemma zigzagCoeffInf_def (j : ℕ) :
    zigzagCoeffInf j =
      if j = 0 then 0
      else if j = 1 then 1
      else
        let l := j / 2
        (-1 : ℝ) ^ (l + 1 + j % 2) * (Nat.factorial (2 * l) : ℝ) /
          ((4 : ℝ) ^ l * ((Nat.factorial l : ℝ) ^ 2)) := rfl

/-- Alternating-pair relation `Z_∞^{2l + 1} = -Z_∞^{2l}` for every `l ≥ 1`. -/
theorem zigzagCoeffInf_odd_eq_neg_even {l : ℕ} (hl : 1 ≤ l) :
    zigzagCoeffInf (2 * l + 1) = -zigzagCoeffInf (2 * l) := by
  simp only [zigzagCoeffInf_def, show 2 * l + 1 ≠ 0 by omega, show 2 * l ≠ 0 by omega,
    show 2 * l + 1 ≠ 1 by omega, show 2 * l ≠ 1 by omega, ↓reduceIte]
  have h1 : (2 * l + 1) / 2 = l := by omega
  have h2 : 2 * l / 2 = l := by omega
  have hm1 : (2 * l + 1) % 2 = 1 := by omega
  have hm2 : (2 * l) % 2 = 0 := by omega
  rw [h1, h2, hm1, hm2, add_zero, pow_succ (-1 : ℝ) (l + 1)]
  ring

private lemma tendsto_finset_prod_const {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun N ↦ ∏ i ∈ s, f i N) atTop (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hmul := (hf a (mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
    rw [prod_insert ha]
    refine hmul.congr' ?_
    filter_upwards with N
    rw [prod_insert ha]

private lemma tendsto_linear_ratio (a b : ℝ) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + a) / ((N : ℝ) + b)) atTop (𝓝 1) := by
  have hnum : Tendsto (fun N : ℕ ↦ (1 : ℝ) + a / (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ a / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hden : Tendsto (fun N : ℕ ↦ (1 : ℝ) + b / (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ b / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hd := hnum.div hden one_ne_zero
  rw [div_one] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Pi.div_apply]
  field_simp [hN0]

private lemma tendsto_floorDiv2_sub_div (c d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ ↦ (floorDiv2 ((N : ℤ) - (c : ℤ)) : ℝ) / ((N : ℝ) + (d : ℝ)))
      atTop (𝓝 (1 / 2)) := by
  have hlo : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (((N : ℝ) + (-(c : ℝ) - 1)) / ((N : ℝ) + (d : ℝ))))
      atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_linear_ratio (-(c : ℝ) - 1) d)
  have hhi : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (((N : ℝ) + (-(c : ℝ))) / ((N : ℝ) + (d : ℝ))))
      atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_linear_ratio (-(c : ℝ)) d)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro N
    have hden : (0 : ℝ) < (N : ℝ) + (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hz : ((N : ℤ) - (c : ℤ)) - 1 ≤ 2 * floorDiv2 ((N : ℤ) - (c : ℤ)) := by
      rw [floorDiv2_def]; omega
    have hr : (N : ℝ) - (c : ℝ) - 1 ≤ 2 * (floorDiv2 ((N : ℤ) - (c : ℤ)) : ℝ) := by
      exact_mod_cast hz
    dsimp only
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hden]
    nlinarith
  · intro N
    have hden : (0 : ℝ) < (N : ℝ) + (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hz : 2 * floorDiv2 ((N : ℤ) - (c : ℤ)) ≤ (N : ℤ) - (c : ℤ) := by
      rw [floorDiv2_def]; omega
    have hr : 2 * (floorDiv2 ((N : ℤ) - (c : ℤ)) : ℝ) ≤ (N : ℝ) - (c : ℝ) := by
      exact_mod_cast hz
    dsimp only
    rw [div_mul_div_comm, div_le_div_iff₀ hden (by positivity)]
    nlinarith

private lemma tendsto_ceilDiv2_add_div (c d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ ↦ (ceilDiv2 ((N : ℤ) + (c : ℤ)) : ℝ) / ((N : ℝ) + (d : ℝ)))
      atTop (𝓝 (1 / 2)) := by
  have hlo : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (((N : ℝ) + (c : ℝ)) / ((N : ℝ) + (d : ℝ))))
      atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_linear_ratio c d)
  have hhi : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (((N : ℝ) + ((c : ℝ) + 1)) / ((N : ℝ) + (d : ℝ))))
      atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_linear_ratio ((c : ℝ) + 1) d)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro N
    have hden : (0 : ℝ) < (N : ℝ) + (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hz : (N : ℤ) + (c : ℤ) ≤ 2 * ceilDiv2 ((N : ℤ) + (c : ℤ)) := by
      rw [ceilDiv2_def]; omega
    have hr : (N : ℝ) + (c : ℝ) ≤ 2 * (ceilDiv2 ((N : ℤ) + (c : ℤ)) : ℝ) := by
      exact_mod_cast hz
    dsimp only
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hden]
    nlinarith
  · intro N
    have hden : (0 : ℝ) < (N : ℝ) + (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hz : 2 * ceilDiv2 ((N : ℤ) + (c : ℤ)) ≤ (N : ℤ) + (c : ℤ) + 1 := by
      rw [ceilDiv2_def]; omega
    have hr : 2 * (ceilDiv2 ((N : ℤ) + (c : ℤ)) : ℝ) ≤ (N : ℝ) + (c : ℝ) + 1 := by
      exact_mod_cast hz
    dsimp only
    rw [div_mul_div_comm, div_le_div_iff₀ hden (by positivity)]
    nlinarith

private lemma tendsto_odd_zigzag_prefactor (l : ℕ) :
    Tendsto
      (fun N : ℕ ↦
        (2 * (N : ℝ) + ((2 * l + 1 : ℕ) : ℝ) - 2 - (((2 * l + 1 : ℕ) : ℝ) + 2) * (-1 : ℝ) ^ N) /
          ((N : ℝ) + ((2 * l + 1 : ℕ) : ℝ)))
      atTop (𝓝 2) := by
  have hlo : Tendsto (fun N : ℕ ↦ (2 : ℝ) * (((N : ℝ) + (-2 : ℝ)) / ((N : ℝ) + (2 * l + 1 : ℕ))))
      atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_linear_ratio (-2) (2 * l + 1 : ℕ))
  have hhi : Tendsto
      (fun N : ℕ ↦ (2 : ℝ) * (((N : ℝ) + (2 * (l : ℝ) + 1)) / ((N : ℝ) + (2 * l + 1 : ℕ))))
      atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_linear_ratio (2 * (l : ℝ) + 1) (2 * l + 1 : ℕ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
  · intro N
    have hden : (0 : ℝ) < (N : ℝ) + ((2 * l + 1 : ℕ) : ℝ) := by positivity
    have hpow_le : (-1 : ℝ) ^ N ≤ 1 := by
      rcases Nat.even_or_odd N with ⟨K, rfl⟩ | ⟨K, rfl⟩
      · rw [← two_mul, pow_mul, neg_one_sq, one_pow]
      · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; norm_num
    dsimp only
    rw [mul_div_assoc', div_le_div_iff₀ hden hden]
    refine mul_le_mul_of_nonneg_right ?_ hden.le
    push_cast
    nlinarith [show (0 : ℝ) ≤ (l : ℝ) by positivity]
  · intro N
    have hden : (0 : ℝ) < (N : ℝ) + ((2 * l + 1 : ℕ) : ℝ) := by positivity
    have hpow_ge : (-1 : ℝ) ≤ (-1 : ℝ) ^ N := by
      rcases Nat.even_or_odd N with ⟨K, rfl⟩ | ⟨K, rfl⟩
      · rw [← two_mul, pow_mul, neg_one_sq, one_pow]; norm_num
      · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; norm_num
    dsimp only
    rw [mul_div_assoc', div_le_div_iff₀ hden hden]
    refine mul_le_mul_of_nonneg_right ?_ hden.le
    push_cast
    nlinarith [show (0 : ℝ) ≤ (l : ℝ) by positivity]

private lemma factorial_add_two_mul_eq (N l : ℕ) :
    (Nat.factorial (N + 2 * l) : ℝ) =
      (Nat.factorial N : ℝ) *
        ∏ r ∈ range l, (((N : ℝ) + 2 * (r : ℝ) + 1) * ((N : ℝ) + 2 * (r : ℝ) + 2)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih,
      show N + 2 * (l + 1) = ((N + 2 * l) + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring

private lemma factorial_add_two_mul_odd_eq (N l : ℕ) (hl : 1 ≤ l) :
    (Nat.factorial (N + (2 * l + 1)) : ℝ) =
      (Nat.factorial N : ℝ) * (((N : ℝ) + 1) * ((N : ℝ) + 2)) *
        (∏ m ∈ Icc 1 (l - 1),
          (((N : ℝ) + 2 * (m : ℝ) + 1) * ((N : ℝ) + 2 * (m : ℝ) + 2))) *
        ((N : ℝ) + ((2 * l + 1 : ℕ) : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  rw [add_comm 1 k]
  induction k with
  | zero =>
    simp only [show 1 - 1 = 0 by omega, show Icc 1 0 = ∅ by decide, prod_empty, mul_one]
    conv_lhs =>
      rw [show N + (2 * 1 + 1) = ((N + 1) + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  | succ k ih =>
    have hIcc_split : Icc 1 (k + 1) = insert (k + 1) (Icc 1 (k + 1 - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : k + 1 ∉ Icc 1 (k + 1 - 1) := by simp only [mem_Icc]; omega
    conv_lhs =>
      rw [show N + (2 * (k + 1 + 1) + 1) = ((N + (2 * (k + 1) + 1)) + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [hIcc_split, prod_insert hnotmem, ih]
    push_cast
    ring

/-- Convergence of the $N$-th order collocated zigzag coefficients to the infinite-order
weights as `N → ∞`: `Z_N^j → Z_∞^j` for every `j : ℕ`. -/
theorem tendsto_zigzagCoeff (j : ℕ) :
    Tendsto (fun N : ℕ ↦ (zigzagCoeff N j : ℝ)) atTop (𝓝 (zigzagCoeffInf j)) := by
  by_cases hj0 : j = 0
  · subst hj0
    simp [zigzagCoeff, zigzagCoeffInf]
  by_cases hj1 : j = 1
  · subst hj1
    have hlim : Tendsto (fun N : ℕ ↦ ((N : ℝ) / ((N : ℝ) + 1))) atTop (𝓝 1) := by
      simpa using tendsto_linear_ratio 0 1
    have h1 : zigzagCoeffInf 1 = 1 := by simp [zigzagCoeffInf]
    rw [h1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds ?_ ?_
    · intro N
      rcases eq_or_ne N 0 with rfl | hN0
      · simp [zigzagCoeff]
      · dsimp only
        rw [zigzagCoeff_eq_closedForm]
        simp only [zigzagCoeffClosedForm_def, one_ne_zero, false_or, show ¬ N < 1 by omega,
          ↓reduceIte, Nat.factorial_succ]
        push_cast
        have hfacN : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hfacN, hN1]
        have hz : (N : ℤ) ≤ 2 * floorDiv2 ((N : ℤ) + 1) := by rw [floorDiv2_def]; omega
        have hr : (N : ℝ) ≤ 2 * (floorDiv2 ((N : ℤ) + 1) : ℝ) := by exact_mod_cast hz
        linarith
    · intro N
      rcases eq_or_ne N 0 with rfl | hN0
      · simp [zigzagCoeff]
      · dsimp only
        rw [zigzagCoeff_eq_closedForm]
        simp only [zigzagCoeffClosedForm_def, one_ne_zero, false_or, show ¬ N < 1 by omega,
          ↓reduceIte, Nat.factorial_succ]
        push_cast
        have hfacN : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hfacN, hN1]
        have hz : 2 * floorDiv2 ((N : ℤ) + 1) ≤ (N : ℤ) + 1 := by rw [floorDiv2_def]; omega
        have hr : 2 * (floorDiv2 ((N : ℤ) + 1) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hz
        linarith
  rcases Nat.even_or_odd j with ⟨l, hl⟩ | ⟨l, rfl⟩
  · -- j = 2 * l, l ≥ 1
    rw [← two_mul] at hl
    subst hl
    have hl1 : 1 ≤ l := by omega
    have hprod :
        Tendsto
          (fun N : ℕ ↦
            ∏ r ∈ range l,
              ((floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) : ℝ) / ((N : ℝ) + 2 * (r : ℝ) + 1)) *
                ((ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) : ℝ) / ((N : ℝ) + 2 * (r : ℝ) + 2)))
          atTop (𝓝 ((1 / 4 : ℝ) ^ l)) := by
      have h := tendsto_finset_prod_const (range l)
        (fun r N ↦
          ((floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) : ℝ) / ((N : ℝ) + 2 * (r : ℝ) + 1)) *
            ((ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) : ℝ) / ((N : ℝ) + 2 * (r : ℝ) + 2)))
        (fun _ ↦ (1 / 4 : ℝ)) fun r _ ↦ by
          have h1 : Tendsto
              (fun N : ℕ ↦ (floorDiv2 ((N : ℤ) - 2 * (r : ℤ)) : ℝ) / ((N : ℝ) + 2 * (r : ℝ) + 1))
              atTop (𝓝 (1 / 2)) := by
            simpa [Nat.cast_mul, add_assoc] using
              tendsto_floorDiv2_sub_div (2 * r) (2 * r + 1) (by omega)
          have h2 : Tendsto
              (fun N : ℕ ↦
                (ceilDiv2 ((N : ℤ) + 2 * (r : ℤ) + 1) : ℝ) / ((N : ℝ) + 2 * (r : ℝ) + 2))
              atTop (𝓝 (1 / 2)) := by
            simpa [Nat.cast_mul, add_assoc] using
              tendsto_ceilDiv2_add_div (2 * r + 1) (2 * r + 2) (by omega)
          convert h1.mul h2 using 2
          norm_num
      simpa [prod_const, card_range] using h
    have hconst := (tendsto_const_nhds (x :=
        (-1 : ℝ) ^ (l + 1) * (Nat.factorial (2 * l) : ℝ) / ((Nat.factorial l : ℝ) ^ 2))).mul hprod
    have hlim_eq :
        (-1 : ℝ) ^ (l + 1) * (Nat.factorial (2 * l) : ℝ) / ((Nat.factorial l : ℝ) ^ 2) *
          ((1 / 4 : ℝ) ^ l) = zigzagCoeffInf (2 * l) := by
      simp only [zigzagCoeffInf_def, show 2 * l ≠ 0 by omega, show 2 * l ≠ 1 by omega, ↓reduceIte]
      have hdiv : 2 * l / 2 = l := by omega
      have hmod : (2 * l) % 2 = 0 := by omega
      have h14 : ((1 / 4 : ℝ) ^ l) * (4 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
      have h4l : (4 : ℝ) ^ l ≠ 0 := by positivity
      rw [hdiv, hmod, add_zero]
      apply mul_right_cancel₀ h4l
      field_simp [h4l]
      exact h14
    rw [hlim_eq] at hconst
    refine hconst.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * l)] with N hN
    rw [zigzagCoeff_eq_closedForm]
    have hdiv : 2 * l / 2 = l := by omega
    simp only [zigzagCoeffClosedForm_def, hj0, false_or, not_lt_of_ge hN, hj1, hdiv, ↓reduceIte]
    split_ifs with h2 hodd
    · have hl_eq : l = 1 := by omega
      subst hl_eq
      simp only [range_one, prod_singleton]
      push_cast
      have hfacN : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
      have hfacN2 : (Nat.factorial (N + 2) : ℝ) =
          ((N : ℝ) + 2) * ((N : ℝ) + 1) * (Nat.factorial N : ℝ) := by
        rw [show N + 2 = (N + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      field_simp [hfacN, hN1, hN2]
      rw [hfacN2]
      ring
    · exact False.elim (Nat.not_odd_iff_even.mpr ⟨l, two_mul l⟩ hodd)
    · simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
        Rat.cast_natCast, Rat.cast_prod, Rat.cast_intCast]
      rw [factorial_add_two_mul_eq N l, prod_mul_distrib, prod_div_distrib, prod_div_distrib,
        prod_mul_distrib, prod_mul_distrib, add_comm 1 l]
      have hp1 : ((Nat.factorial l : ℝ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hp2 : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp3 : (∏ r ∈ range l, ((N : ℝ) + 2 * (r : ℝ) + 1)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
      have hp4 : (∏ r ∈ range l, ((N : ℝ) + 2 * (r : ℝ) + 2)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
      field_simp [hp1, hp2, hp3, hp4]
  · -- j = 2 * l + 1, l ≥ 1
    have hl1 : 1 ≤ l := by omega
    have hprod_mid :
        Tendsto
          (fun N : ℕ ↦
            ∏ m ∈ Icc 1 (l - 1),
              ((floorDiv2 ((N : ℤ) - 2 * (m : ℤ) - 1) : ℝ) / ((N : ℝ) + 2 * (m : ℝ) + 1)) *
                ((ceilDiv2 ((N : ℤ) + 2 * (m : ℤ) + 1) : ℝ) / ((N : ℝ) + 2 * (m : ℝ) + 2)))
          atTop (𝓝 ((1 / 4 : ℝ) ^ (l - 1))) := by
      have h := tendsto_finset_prod_const (Icc 1 (l - 1))
        (fun m N ↦
          ((floorDiv2 ((N : ℤ) - 2 * (m : ℤ) - 1) : ℝ) / ((N : ℝ) + 2 * (m : ℝ) + 1)) *
            ((ceilDiv2 ((N : ℤ) + 2 * (m : ℤ) + 1) : ℝ) / ((N : ℝ) + 2 * (m : ℝ) + 2)))
        (fun _ ↦ (1 / 4 : ℝ)) fun m _ ↦ by
          have h1 : Tendsto
              (fun N : ℕ ↦
                (floorDiv2 ((N : ℤ) - 2 * (m : ℤ) - 1) : ℝ) / ((N : ℝ) + 2 * (m : ℝ) + 1))
              atTop (𝓝 (1 / 2)) := by
            simpa [Nat.cast_mul, sub_sub, add_assoc] using
              tendsto_floorDiv2_sub_div (2 * m + 1) (2 * m + 1) (by omega)
          have h2 : Tendsto
              (fun N : ℕ ↦
                (ceilDiv2 ((N : ℤ) + 2 * (m : ℤ) + 1) : ℝ) / ((N : ℝ) + 2 * (m : ℝ) + 2))
              atTop (𝓝 (1 / 2)) := by
            simpa [Nat.cast_mul, add_assoc] using
              tendsto_ceilDiv2_add_div (2 * m + 1) (2 * m + 2) (by omega)
          convert h1.mul h2 using 2
          norm_num
      simpa [prod_const, Nat.card_Icc, show l - 1 + 1 - 1 = l - 1 by omega] using h
    have hf0 : Tendsto (fun N : ℕ ↦ (floorDiv2 (N : ℤ) : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_floorDiv2_sub_div 0 1 le_rfl
    have hc0 : Tendsto (fun N : ℕ ↦ (ceilDiv2 ((N : ℤ) + 1) : ℝ) / ((N : ℝ) + 2))
        atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_ceilDiv2_add_div 1 2 (by omega)
    have hconst :=
      (tendsto_const_nhds (x :=
        (-1 : ℝ) ^ l * (Nat.factorial (2 * l - 1) : ℝ) /
          ((Nat.factorial l : ℝ) * (Nat.factorial (l - 1) : ℝ)))).mul
        (((tendsto_odd_zigzag_prefactor l).mul (hf0.mul hc0)).mul hprod_mid)
    have hlim_eq :
        (-1 : ℝ) ^ l * (Nat.factorial (2 * l - 1) : ℝ) /
          ((Nat.factorial l : ℝ) * (Nat.factorial (l - 1) : ℝ)) *
          (2 * (1 / 2 * (1 / 2)) * (1 / 4 : ℝ) ^ (l - 1)) = zigzagCoeffInf (2 * l + 1) := by
      simp only [zigzagCoeffInf_def, show 2 * l + 1 ≠ 0 by omega, show 2 * l + 1 ≠ 1 by omega,
        ↓reduceIte]
      have hdiv : (2 * l + 1) / 2 = l := by omega
      have hmod : (2 * l + 1) % 2 = 1 := by omega
      rw [hdiv, hmod]
      have hfac2l : (Nat.factorial (2 * l) : ℝ) =
          (2 * (l : ℝ)) * (Nat.factorial (2 * l - 1) : ℝ) := by
        have hidx : 2 * l = (2 * l - 1) + 1 := by omega
        conv_lhs => rw [hidx, Nat.factorial_succ]
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * l)]
        push_cast; ring
      have hfacl : (Nat.factorial l : ℝ) = (l : ℝ) * (Nat.factorial (l - 1) : ℝ) := by
        have hidx : l = (l - 1) + 1 := by omega
        conv_lhs => rw [hidx, Nat.factorial_succ]
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ l)]
        push_cast; ring
      have h4pow : (4 : ℝ) ^ l = 4 * (4 : ℝ) ^ (l - 1) := by
        have : l = (l - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have h14 : ((1 / 4 : ℝ) ^ (l - 1)) * (4 : ℝ) ^ (l - 1) = 1 := by rw [← mul_pow]; norm_num
      have hp1 : (Nat.factorial (l - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h4l : (4 : ℝ) ^ (l - 1) ≠ 0 := by positivity
      rw [hfac2l, hfacl, h4pow]
      apply mul_right_cancel₀ h4l
      field_simp [hp1, hl_ne, h4l]
      linear_combination 4 * (-1 : ℝ) ^ l * h14
    rw [hlim_eq] at hconst
    refine hconst.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * l + 1)] with N hN
    rw [zigzagCoeff_eq_closedForm]
    simp only [zigzagCoeffClosedForm_def, hj0, false_or, not_lt_of_ge hN, hj1,
      show ¬ 2 * l + 1 = 2 by omega, show Odd (2 * l + 1) from ⟨l, rfl⟩, ↓reduceIte,
      Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_prod, Rat.cast_intCast]
    have hdiv1 : (2 * l + 1 - 1) / 2 = l := by omega
    have hdiv2 : (2 * l + 1) / 2 = l := by omega
    have hsub2 : 2 * l + 1 - 2 = 2 * l - 1 := by omega
    rw [hdiv1, hdiv2, hsub2, factorial_add_two_mul_odd_eq N l hl1]
    conv_lhs => rw [prod_mul_distrib, prod_div_distrib, prod_div_distrib]
    conv_rhs => rw [prod_mul_distrib, prod_mul_distrib]
    have hp1 : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp2 : (Nat.factorial (l - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp3 : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have hd2 : ((N : ℝ) + 2) ≠ 0 := by positivity
    have hd3 : ((N : ℝ) + ((2 * l + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hd4 : (∏ m ∈ Icc 1 (l - 1), ((N : ℝ) + 2 * (m : ℝ) + 1)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
    have hd5 : (∏ m ∈ Icc 1 (l - 1), ((N : ℝ) + 2 * (m : ℝ) + 2)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
    field_simp [hp1, hp2, hp3, hd1, hd2, hd3, hd4, hd5]

private lemma central_binom_sq_bound (l : ℕ) :
    ((Nat.factorial (2 * l) : ℝ) / ((4 : ℝ) ^ l * ((Nat.factorial l : ℝ) ^ 2))) ^ 2 ≤
      1 / ((2 * l + 1 : ℕ) : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hfac2 : (Nat.factorial (2 * (l + 1)) : ℝ) =
        (2 * (l : ℝ) + 2) * (2 * (l : ℝ) + 1) * (Nat.factorial (2 * l) : ℝ) := by
      rw [show 2 * (l + 1) = (2 * l + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac1 : (Nat.factorial (l + 1) : ℝ) = ((l : ℝ) + 1) * (Nat.factorial l : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hp : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : (4 : ℝ) ^ (l + 1) = 4 * (4 : ℝ) ^ l := by ring
    have hstep :
        ((Nat.factorial (2 * (l + 1)) : ℝ) /
            ((4 : ℝ) ^ (l + 1) * ((Nat.factorial (l + 1) : ℝ) ^ 2))) ^ 2 =
          (((Nat.factorial (2 * l) : ℝ) / ((4 : ℝ) ^ l * ((Nat.factorial l : ℝ) ^ 2))) ^ 2) *
            (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) + 2)) ^ 2) := by
      rw [hfac2, hfac1, h4]
      have h4l : (4 : ℝ) ^ l ≠ 0 := by positivity
      have hl1 : ((l : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hp, h4l, hl1]
      ring
    rw [hstep]
    have hfac_le : ((2 * (l : ℝ) + 1) / (2 * (l : ℝ) + 2)) ^ 2 ≤
        (2 * (l : ℝ) + 1) / (2 * (l : ℝ) + 3) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (l : ℝ) by positivity]
    calc
      (((Nat.factorial (2 * l) : ℝ) / ((4 : ℝ) ^ l * ((Nat.factorial l : ℝ) ^ 2))) ^ 2) *
          (((2 * (l : ℝ) + 1) / (2 * (l : ℝ) + 2)) ^ 2) ≤
        (1 / ((2 * l + 1 : ℕ) : ℝ)) * ((2 * (l : ℝ) + 1) / (2 * (l : ℝ) + 3)) :=
          mul_le_mul ih hfac_le (sq_nonneg _) (by positivity)
      _ = 1 / ((2 * (l + 1) + 1 : ℕ) : ℝ) := by
          push_cast
          have h21 : 2 * (l : ℝ) + 1 ≠ 0 := by positivity
          field_simp [h21]
          ring

/-- Decay of the infinite-order zigzag weights to zero as `j → ∞`: `Z_∞^j → 0`. -/
theorem tendsto_zigzagCoeffInf :
    Tendsto zigzagCoeffInf atTop (𝓝 0) := by
  have hsq : Tendsto (fun j : ℕ ↦ zigzagCoeffInf j ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : ℕ ↦ (0 : ℝ))
      (h := fun j : ℕ ↦ 2 / ((j : ℝ) + 1))
      tendsto_const_nhds ?_ (fun _ ↦ sq_nonneg _) ?_
    · have hden : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))
      exact tendsto_const_nhds.div_atTop hden
    · intro j
      by_cases hj0 : j = 0
      · subst hj0; simp [zigzagCoeffInf]
      by_cases hj1 : j = 1
      · subst hj1; simp only [zigzagCoeffInf]; norm_num
      simp only [zigzagCoeffInf_def, hj0, hj1, ↓reduceIte]
      have hsign : ((-1 : ℝ) ^ (j / 2 + 1 + j % 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hsq_eq :
          ((-1 : ℝ) ^ (j / 2 + 1 + j % 2) * (Nat.factorial (2 * (j / 2)) : ℝ) /
              ((4 : ℝ) ^ (j / 2) * ((Nat.factorial (j / 2) : ℝ) ^ 2))) ^ 2 =
            ((Nat.factorial (2 * (j / 2)) : ℝ) /
              ((4 : ℝ) ^ (j / 2) * ((Nat.factorial (j / 2) : ℝ) ^ 2))) ^ 2 := by
        rw [div_pow, mul_pow, hsign, one_mul, div_pow]
      rw [hsq_eq]
      refine le_trans (central_binom_sq_bound (j / 2)) ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnat : j + 1 ≤ 2 * (2 * (j / 2) + 1) := by omega
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ ((2 * (2 * (j / 2) + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add] at hcast
      push_cast at hcast ⊢
      simpa only [one_mul] using hcast
  have hnorm : Tendsto (fun j : ℕ ↦ ‖zigzagCoeffInf j‖) atTop (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ Real.sqrt x) := Real.continuous_sqrt
    have hsqrt := (hcont.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun j ↦ ?_
    simp [Real.sqrt_sq_eq_abs]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-! ### Section 4.2: Zigzag $\sigma$-Factors -/

/-- The $N$-th order zigzag $\sigma$-factor `\sigma_Z(k, N)` with orientation sign `s : ℝ`
(`s = 1` for forward-first, `s = -1` for backward-first):
`\sigma_Z(k, N) = \sum_{j=1}^N Z_N^j (\mathrm{sinc}(\theta_j) -`
`  s (-1)^j i (1 - \cos(\theta_j)) / \theta_j)`, where `\theta_j = j \pi k / k_{\max}`. -/
noncomputable def zigzagSigma (s kmax k : ℝ) (N : ℕ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    (zigzagCoeff N j : ℂ) *
      ((Real.sinc ((j : ℝ) * Real.pi * k / kmax) : ℂ) -
        (s : ℂ) * ((-1 : ℂ) ^ j) * Complex.I *
          (((1 - Real.cos ((j : ℝ) * Real.pi * k / kmax)) /
            ((j : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ))

/-- Definitional unfolding of `zigzagSigma`. -/
lemma zigzagSigma_def (s kmax k : ℝ) (N : ℕ) :
    zigzagSigma s kmax k N =
      ∑ j ∈ Icc 1 N,
        (zigzagCoeff N j : ℂ) *
          ((Real.sinc ((j : ℝ) * Real.pi * k / kmax) : ℂ) -
            (s : ℂ) * ((-1 : ℂ) ^ j) * Complex.I *
              (((1 - Real.cos ((j : ℝ) * Real.pi * k / kmax)) /
                ((j : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ)) := rfl

private lemma exp_I_sub_one_div_I {θ : ℝ} (hθ : θ ≠ 0) :
    (Complex.exp ((θ : ℂ) * Complex.I) - 1) / ((θ : ℂ) * Complex.I) =
      (Real.sinc θ : ℂ) +
        Complex.I * (((1 - Real.cos θ) / θ : ℝ) : ℂ) := by
  simp only [Real.sinc_of_ne_zero hθ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [hθc]
  ring_nf
  rw [hI2]
  ring

/-- Action of the $N$-th order collocated zigzag finite difference operator on a pure Fourier
mode `x ↦ exp(i k x)` for `s ∈ {-1, 1}` (`s ^ 2 = 1`) and `Δx ≠ 0`:
`(e^{i k x})_i' = i k e^{i k x} \sigma_Z(k, N)`. -/
theorem zigzagDiff1_exp_I {s dx : ℝ} (hs : s ^ 2 = 1) (hdx : dx ≠ 0) (N : ℕ) (k x : ℝ) :
    zigzagDiff1 s N dx (fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
      Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        zigzagSigma s (nyquistWavenumber dx) k N := by
  simp only [zigzagDiff1_def, zigzagSigma_def, mul_sum, Complex.ofReal_ratCast,
    Complex.ofReal_intCast]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hsj_ne : (zigzagNode j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (zigzagNode_ne_zero hj1)
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    norm_num at hs
  have hstep_ne : s * (zigzagNode j : ℝ) * dx ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs_ne hsj_ne) hdx
  have hexp_split :
      Complex.exp (Complex.I * (k : ℂ) * ((x + s * (zigzagNode j : ℝ) * dx : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          (Complex.exp (((k * (s * (zigzagNode j : ℝ) * dx) : ℝ) : ℂ) * Complex.I) - 1) := by
    have harg :
        Complex.I * (k : ℂ) * ((x + s * (zigzagNode j : ℝ) * dx : ℝ) : ℂ) =
          Complex.I * (k : ℂ) * (x : ℂ) +
            ((k * (s * (zigzagNode j : ℝ) * dx) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_add]
    ring
  rw [hexp_split]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0
    have hsc_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
    have hsjc_ne : (zigzagNode j : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (zigzagNode_ne_zero hj1)
    have hdxc_ne : (dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
    have hθ_ne : k * (s * (zigzagNode j : ℝ) * dx) ≠ 0 := mul_ne_zero hk0 hstep_ne
    have hθc_ne : ((k * (s * (zigzagNode j : ℝ) * dx) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hθ_ne
    have hquot :
        (Complex.exp (((k * (s * (zigzagNode j : ℝ) * dx) : ℝ) : ℂ) * Complex.I) - 1) /
          ((s : ℂ) * (zigzagNode j : ℂ) * (dx : ℂ)) =
          Complex.I * (k : ℂ) *
            ((Complex.exp (((k * (s * (zigzagNode j : ℝ) * dx) : ℝ) : ℂ) * Complex.I) - 1) /
              (((k * (s * (zigzagNode j : ℝ) * dx) : ℝ) : ℂ) * Complex.I)) := by
      push_cast at hθc_ne ⊢
      field_simp [hk_ne, hsc_ne, hsjc_ne, hdxc_ne]
    rw [mul_div_assoc, mul_div_assoc, hquot, exp_I_sub_one_div_I hθ_ne]
    have hθ_eq : k * (s * (zigzagNode j : ℝ) * dx) =
        (-s * ((-1 : ℝ) ^ j)) * ((j : ℝ) * Real.pi * k / nyquistWavenumber dx) := by
      simp only [nyquistWavenumber_def, zigzagNode_def]
      push_cast
      field_simp [hdx, Real.pi_ne_zero]
    have hsinc_eq :
        Real.sinc (k * (s * (zigzagNode j : ℝ) * dx)) =
          Real.sinc ((j : ℝ) * Real.pi * k / nyquistWavenumber dx) := by
      rw [hθ_eq]
      have hsign2 : (-s * ((-1 : ℝ) ^ j)) ^ 2 = 1 := by
        have hpow2 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        calc
          (-s * ((-1 : ℝ) ^ j)) ^ 2 = s ^ 2 * ((-1 : ℝ) ^ j) ^ 2 := by ring
          _ = 1 := by rw [hs, hpow2, one_mul]
      rcases sq_eq_one_iff.mp hsign2 with hpos | hneg
      · rw [hpos, one_mul]
      · rw [hneg, neg_one_mul, Real.sinc_neg]
    have hcos_div_eq :
        (1 - Real.cos (k * (s * (zigzagNode j : ℝ) * dx))) /
          (k * (s * (zigzagNode j : ℝ) * dx)) =
          (-s * ((-1 : ℝ) ^ j)) *
            ((1 - Real.cos ((j : ℝ) * Real.pi * k / nyquistWavenumber dx)) /
              ((j : ℝ) * Real.pi * k / nyquistWavenumber dx)) := by
      rw [hθ_eq]
      have hsign2 : (-s * ((-1 : ℝ) ^ j)) ^ 2 = 1 := by
        have hpow2 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        calc
          (-s * ((-1 : ℝ) ^ j)) ^ 2 = s ^ 2 * ((-1 : ℝ) ^ j) ^ 2 := by ring
          _ = 1 := by rw [hs, hpow2, one_mul]
      rcases sq_eq_one_iff.mp hsign2 with hpos | hneg
      · rw [hpos, one_mul, one_mul]
      · rw [hneg, neg_one_mul, Real.cos_neg, div_neg, neg_one_mul]
    rw [hsinc_eq, hcos_div_eq]
    push_cast
    ring

/-- Orientation conjugation symmetry: the backward-first zigzag $\sigma$-factor (`s = -1`) is the
complex conjugate of the forward-first zigzag $\sigma$-factor (`s = 1`). -/
theorem zigzagSigma_conj (s kmax k : ℝ) (N : ℕ) :
    zigzagSigma (-s) kmax k N = starRingEnd ℂ (zigzagSigma s kmax k N) := by
  simp only [zigzagSigma_def, map_sum, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I,
    map_ratCast, Complex.ofReal_neg, map_pow, map_neg, map_one]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- Wavenumber conjugate symmetry of the zigzag $\sigma$-factor:
`\sigma_Z(-k, N) = \overline{\sigma_Z(k, N)}`. -/
theorem zigzagSigma_neg (s kmax k : ℝ) (N : ℕ) :
    zigzagSigma s kmax (-k) N = starRingEnd ℂ (zigzagSigma s kmax k N) := by
  simp only [zigzagSigma_def, map_sum, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I,
    map_ratCast, map_pow, map_neg, map_one, mul_neg, neg_div, Real.sinc_neg,
    Real.cos_neg, div_neg, Complex.ofReal_neg]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- Consistency of the zigzag $\sigma$-factor at `k = 0`:
`\sigma_Z(0, N) = 1` for every `N ≥ 1`. -/
theorem zigzagSigma_zero (s kmax : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    zigzagSigma s kmax 0 N = 1 := by
  have hsum_q : ∑ j ∈ Icc 1 N, zigzagCoeff N j = 1 := by
    simpa using zigzagCoeff_polynomial_exact hN le_rfl hN
  simp only [zigzagSigma_def, mul_zero, zero_div, Real.sinc_zero, Complex.ofReal_one,
    Real.cos_zero, sub_self, Complex.ofReal_zero, mul_zero, sub_zero, mul_one]
  exact_mod_cast hsum_q

/-- Vanishing of the zigzag $\sigma$-factor at `k = 2 k_{\max}` for `k_{\max} ≠ 0`:
`\sigma_Z(2 k_{\max}, N) = 0`. -/
theorem zigzagSigma_two_nyquist (s : ℝ) {kmax : ℝ} (hkmax : kmax ≠ 0) (N : ℕ) :
    zigzagSigma s kmax (2 * kmax) N = 0 := by
  simp only [zigzagSigma_def]
  refine sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have harg : (j : ℝ) * Real.pi * (2 * kmax) / kmax = ((2 * j : ℕ) : ℝ) * Real.pi := by
    push_cast
    field_simp [hkmax]
  have hne : ((2 * j : ℕ) : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
  have heven : (-1 : ℝ) ^ (2 * j) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  rw [harg, Real.sinc_of_ne_zero hne, Real.sin_nat_mul_pi, zero_div, Complex.ofReal_zero,
    Real.cos_nat_mul_pi, heven, sub_self, zero_div, Complex.ofReal_zero, mul_zero, sub_zero,
    mul_zero]

/-- Vanishing of the real part of `\sigma_Z(k_{\max}, N)` at the Nyquist wavenumber
for `k_{\max} ≠ 0`: `\mathrm{Re}(\sigma_Z(k_{\max}, N)) = 0`. -/
theorem re_zigzagSigma_nyquist (s : ℝ) {kmax : ℝ} (hkmax : kmax ≠ 0) (N : ℕ) :
    (zigzagSigma s kmax kmax N).re = 0 := by
  simp only [zigzagSigma_def, Complex.re_sum, ← Complex.ofReal_ratCast, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have harg : (j : ℝ) * Real.pi * kmax / kmax = (j : ℝ) * Real.pi :=
    mul_div_cancel_right₀ _ hkmax
  have hne : (j : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
  have him_zero :
      ((s : ℂ) * ((-1 : ℂ) ^ j) * Complex.I *
        (((1 - Real.cos ((j : ℝ) * Real.pi)) / ((j : ℝ) * Real.pi) : ℝ) : ℂ)).re = 0 := by
    have hpow : ((-1 : ℂ) ^ j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by push_cast; rfl
    rw [hpow, ← Complex.ofReal_mul, mul_right_comm, ← Complex.ofReal_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, mul_zero,
      zero_mul, sub_self]
  rw [harg, Real.sinc_of_ne_zero hne, Real.sin_nat_mul_pi, zero_div, Complex.ofReal_zero,
    Complex.sub_re, Complex.zero_re, zero_sub, him_zero, neg_zero, mul_zero]

/-! ### Explicit Exponential-Polynomial Formulas for Orders $N = 1, 2, 3, 4$ -/

private lemma zigzagSigma_term_exp_I {s : ℝ} (hs : s ^ 2 = 1) (kmax k : ℝ) {j : ℕ} (hj : 1 ≤ j)
    (hkmax : kmax ≠ 0) (hk : k ≠ 0) :
    ((Real.sinc ((j : ℝ) * Real.pi * k / kmax) : ℂ) -
      (s : ℂ) * ((-1 : ℂ) ^ j) * Complex.I *
        (((1 - Real.cos ((j : ℝ) * Real.pi * k / kmax)) /
          ((j : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ)) =
      (Complex.exp (-((s : ℂ) * ((-1 : ℂ) ^ j) * (j : ℂ) *
          Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))) - 1) /
        (-((s : ℂ) * ((-1 : ℂ) ^ j) * (j : ℂ) *
          Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))) := by
  have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg_ne : (j : ℝ) * Real.pi * k / kmax ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hj_ne Real.pi_ne_zero) hk) hkmax
  have hsign2 : (-s * ((-1 : ℝ) ^ j)) ^ 2 = 1 := by
    have hpow2 : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    calc
      (-s * ((-1 : ℝ) ^ j)) ^ 2 = s ^ 2 * ((-1 : ℝ) ^ j) ^ 2 := by ring
      _ = 1 := by rw [hs, hpow2, one_mul]
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    norm_num at hs
  simp only [Real.sinc_of_ne_zero harg_ne, Complex.ofReal_div, Complex.ofReal_sin,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos]
  have hexp_real :
      Complex.exp (-((s : ℂ) * ((-1 : ℂ) ^ j) * (j : ℂ) *
          Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))) =
        Complex.exp ((((-s * ((-1 : ℝ) ^ j)) * ((j : ℝ) * Real.pi * k / kmax) : ℝ) : ℂ) *
          Complex.I) := by
    congr 1
    push_cast
    ring
  rw [hexp_real, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos_sin :
      Real.cos ((-s * ((-1 : ℝ) ^ j)) * ((j : ℝ) * Real.pi * k / kmax)) =
        Real.cos ((j : ℝ) * Real.pi * k / kmax) ∧
      Real.sin ((-s * ((-1 : ℝ) ^ j)) * ((j : ℝ) * Real.pi * k / kmax)) =
        (-s * ((-1 : ℝ) ^ j)) * Real.sin ((j : ℝ) * Real.pi * k / kmax) := by
    rcases sq_eq_one_iff.mp hsign2 with hpos | hneg
    · rw [hpos, one_mul, one_mul]
      exact ⟨rfl, rfl⟩
    · rw [hneg, neg_one_mul, neg_one_mul, Real.cos_neg, Real.sin_neg]
      exact ⟨rfl, rfl⟩
  rw [hcos_sin.1, hcos_sin.2]
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_ne
  have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  have hpowc : ((-1 : ℂ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hpow2c : (-1 : ℂ) ^ (j * 2) = 1 := by rw [mul_comm, pow_mul, neg_one_sq, one_pow]
  have hsc2 : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  push_cast
  field_simp [hsc, hjc, hpic, hkc, hkmaxc, hpowc]
  ring_nf
  rw [hI2, hpow2c, hsc2]
  ring

/-- At first order (`N = 1`), the forward-first collocated zigzag operator coincides with the
first-order purely forward finite difference operator. -/
theorem zigzagDiff1_one_eq_forwardDiff1 (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    zigzagDiff1 1 1 dx f x = forwardDiff1 1 dx f x := by
  have hz1 : zigzagCoeff 1 1 = 1 := zigzagCoeff_table_verified.1
  have hf1 : forwardCoeff 1 1 = 1 := by simp [forwardCoeff_def]
  have hn1 : zigzagNode 1 = 1 := by simp [zigzagNode_def]
  simp [zigzagDiff1_def, forwardDiff1_def, hz1, hf1, hn1]

/-- At first order (`N = 1`), the forward-first zigzag $\sigma$-factor coincides with the
first-order forward $\sigma$-factor. -/
theorem zigzagSigma_one_eq_forwardSigma (kmax k : ℝ) :
    zigzagSigma 1 kmax k 1 = forwardBackwardSigma 1 kmax k 1 := by
  have hz1 : zigzagCoeff 1 1 = 1 := zigzagCoeff_table_verified.1
  have hf1 : forwardCoeff 1 1 = 1 := by simp [forwardCoeff_def]
  simp only [zigzagSigma_def, forwardBackwardSigma_def, Icc_self, sum_singleton, hz1, hf1,
    Rat.cast_one, Complex.ofReal_one, one_mul, pow_one]
  ring

/-- Explicit exponential-polynomial representation of the first-order forward-first zigzag
$\sigma$-factor (`N = 1`) for `k_{\max} ≠ 0` and `k ≠ 0`:
`\sigma_Z(k, 1) = (e^{i \pi k / k_{\max}} - 1) / (i \pi k / k_{\max})`. -/
theorem zigzagSigma_one_eq {kmax k : ℝ} (hkmax : kmax ≠ 0) (hk : k ≠ 0) :
    zigzagSigma 1 kmax k 1 =
      (Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) - 1) /
        (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) := by
  simp only [zigzagSigma_def, Icc_self, sum_singleton]
  rw [zigzagSigma_term_exp_I (by norm_num) kmax k le_rfl hkmax hk]
  have hz1 : zigzagCoeff 1 1 = 1 := zigzagCoeff_table_verified.1
  rw [hz1]
  push_cast
  ring_nf

/-- Explicit exponential-polynomial representation of the second-order forward-first zigzag
$\sigma$-factor (`N = 2`) for `k_{\max} ≠ 0` and `k ≠ 0`:
`\sigma_Z(k, 2) = i (e^{-2 i \pi k / k_{\max}} - 4 e^{i \pi k / k_{\max}} + 3) /
  (6 \pi k / k_{\max})`. -/
theorem zigzagSigma_two_eq {kmax k : ℝ} (hkmax : kmax ≠ 0) (hk : k ≠ 0) :
    zigzagSigma 1 kmax k 2 =
      Complex.I *
        (Complex.exp (-2 * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) -
          4 * Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) + 3) /
        (6 * Real.pi * (k : ℂ) / (kmax : ℂ)) := by
  have hIcc2 : Icc 1 2 = {1, 2} := by decide
  simp only [zigzagSigma_def, hIcc2, sum_pair (by decide : (1 : ℕ) ≠ 2)]
  rw [zigzagSigma_term_exp_I (by norm_num) kmax k (by omega) hkmax hk,
    zigzagSigma_term_exp_I (by norm_num) kmax k (by omega) hkmax hk]
  rcases zigzagCoeff_table_verified with ⟨_, hz1, hz2, _⟩
  rw [hz1, hz2]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  field_simp [hpic, hkc, hkmaxc]
  ring_nf
  rw [hI2]
  ring

/-- Explicit exponential-polynomial representation of the third-order forward-first zigzag
$\sigma$-factor (`N = 3`) for `k_{\max} ≠ 0` and `k ≠ 0`:
`\sigma_Z(k, 3) = -(2 e^{3 i \pi k / k_{\max}} + 3 e^{-2 i \pi k / k_{\max}} -
  30 e^{i \pi k / k_{\max}} + 25) / (30 i \pi k / k_{\max})`. -/
theorem zigzagSigma_three_eq {kmax k : ℝ} (hkmax : kmax ≠ 0) (hk : k ≠ 0) :
    zigzagSigma 1 kmax k 3 =
      -(2 * Complex.exp (3 * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) +
          3 * Complex.exp (-2 * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) -
          30 * Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) + 25) /
        (30 * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) := by
  have hIcc3 : Icc 1 3 = {1, 2, 3} := by decide
  simp only [zigzagSigma_def, hIcc3, sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    sum_pair (by decide : (2 : ℕ) ≠ 3)]
  rw [zigzagSigma_term_exp_I (by norm_num) kmax k (by omega) hkmax hk,
    zigzagSigma_term_exp_I (by norm_num) kmax k (by omega) hkmax hk,
    zigzagSigma_term_exp_I (by norm_num) kmax k (by omega) hkmax hk]
  rcases zigzagCoeff_table_verified with ⟨_, _, _, hz1, hz2, hz3, _⟩
  rw [hz1, hz2, hz3]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  push_cast
  field_simp [hpic, hkc, hkmaxc]
  ring

/-- Explicit exponential-polynomial representation of the fourth-order forward-first zigzag
$\sigma$-factor (`N = 4`) for `k_{\max} ≠ 0` and `k ≠ 0`:
`\sigma_Z(k, 4) = (336 e^{i \pi k / k_{\max}} - 245 - 84 e^{-2 i \pi k / k_{\max}} -
  16 e^{3 i \pi k / k_{\max}} + 9 e^{-4 i \pi k / k_{\max}}) / (420 i \pi k / k_{\max})`. -/
theorem zigzagSigma_four_eq {kmax k : ℝ} (hkmax : kmax ≠ 0) (hk : k ≠ 0) :
    zigzagSigma 1 kmax k 4 =
      (336 * Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) - 245 -
          84 * Complex.exp (-2 * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) -
          16 * Complex.exp (3 * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) +
          9 * Complex.exp (-4 * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))) /
        (420 * Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ)) := by
  have hIcc4 : Icc 1 4 = {1, 2, 3, 4} := by decide
  simp only [zigzagSigma_def, hIcc4, sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    sum_pair (by decide : (3 : ℕ) ≠ 4)]
  rw [zigzagSigma_term_exp_I (by norm_num) kmax k (by omega) hkmax hk,
    zigzagSigma_term_exp_I (by norm_num) kmax k (by omega) hkmax hk,
    zigzagSigma_term_exp_I (by norm_num) kmax k (by omega) hkmax hk,
    zigzagSigma_term_exp_I (by norm_num) kmax k (by omega) hkmax hk]
  rcases zigzagCoeff_table_verified with ⟨_, _, _, _, _, _, hz1, hz2, hz3, hz4, _⟩
  rw [hz1, hz2, hz3, hz4]
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hkmaxc : (kmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkmax
  push_cast
  field_simp [hpic, hkc, hkmaxc]
  ring

/-! ### Infinite-Order Zigzag $\sigma$-Factor and Series Coefficients -/

/-- Closed-form infinite-order forward-first zigzag $\sigma$-factor `\sigma_Z(k, \infty)`
(extended continuously by `1` at `k = 0`). -/
noncomputable def zigzagSigmaInf (kmax k : ℝ) : ℂ :=
  if k = 0 then 1
  else
    let z : ℂ := Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))
    let zinv : ℂ := Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))
    ((kmax : ℂ) / (Complex.I * Real.pi * (k : ℂ))) *
      Complex.log ((z + (1 + z ^ 2) ^ ((1 : ℂ) / 2)) / (1 + (1 + zinv ^ 2) ^ ((1 : ℂ) / 2)))

/-- Definitional unfolding of `zigzagSigmaInf`. -/
lemma zigzagSigmaInf_def (kmax k : ℝ) :
    zigzagSigmaInf kmax k =
      if k = 0 then 1
      else
        let z : ℂ := Complex.exp (Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))
        let zinv : ℂ := Complex.exp (-Complex.I * Real.pi * (k : ℂ) / (kmax : ℂ))
        ((kmax : ℂ) / (Complex.I * Real.pi * (k : ℂ))) *
          Complex.log
            ((z + (1 + z ^ 2) ^ ((1 : ℂ) / 2)) / (1 + (1 + zinv ^ 2) ^ ((1 : ℂ) / 2))) := rfl

/-- At `k = 0`, `zigzagSigmaInf kmax 0 = 1`. -/
@[simp] lemma zigzagSigmaInf_zero (kmax : ℝ) : zigzagSigmaInf kmax 0 = 1 := by
  simp [zigzagSigmaInf]

/-- Exact $\ell$-th term (`\ell \ge 1`, `0` at `\ell = 0`) of the `\mathrm{arcsinh}(X)` Taylor
series, with denominator `((\ell - 1)!)^2` and monomial `X^{2\ell - 1} / (2\ell - 1)`. -/
noncomputable def zigzagArsinhTerm (l : ℕ) (X : ℝ) : ℝ :=
  if l = 0 then 0
  else
    4 * (-1 : ℝ) ^ (l + 1) * (Nat.factorial (2 * l - 2) : ℝ) /
      ((4 : ℝ) ^ l * ((Nat.factorial (l - 1) : ℝ) ^ 2)) *
      (X ^ (2 * l - 1) / ((2 * l - 1 : ℕ) : ℝ))

/-- Definitional unfolding of `zigzagArsinhTerm`. -/
lemma zigzagArsinhTerm_def (l : ℕ) (X : ℝ) :
    zigzagArsinhTerm l X =
      if l = 0 then 0
      else
        4 * (-1 : ℝ) ^ (l + 1) * (Nat.factorial (2 * l - 2) : ℝ) /
          ((4 : ℝ) ^ l * ((Nat.factorial (l - 1) : ℝ) ^ 2)) *
          (X ^ (2 * l - 1) / ((2 * l - 1 : ℕ) : ℝ)) := rfl

/-- Verbatim $\ell$-th coefficient printed in the source $\mathrm{arcsinh}$ display, which writes
`(\ell!)^2` in place of `((\ell - 1)!)^2` and omits `X^{2\ell - 1} / (2\ell - 1)`. -/
noncomputable def zigzagArsinhTermPaper (l : ℕ) : ℝ :=
  if l = 0 then 0
  else
    4 * (-1 : ℝ) ^ (l + 1) * (Nat.factorial (2 * l - 2) : ℝ) /
      ((4 : ℝ) ^ l * ((Nat.factorial l : ℝ) ^ 2))

/-- Definitional unfolding of `zigzagArsinhTermPaper`. -/
lemma zigzagArsinhTermPaper_def (l : ℕ) :
    zigzagArsinhTermPaper l =
      if l = 0 then 0
      else
        4 * (-1 : ℝ) ^ (l + 1) * (Nat.factorial (2 * l - 2) : ℝ) /
          ((4 : ℝ) ^ l * ((Nat.factorial l : ℝ) ^ 2)) := rfl

/-- At `\ell = 2` and `X = 1`, the exact $\mathrm{arcsinh}$ series term equals `-1/6`
(matching `X - X^3 / 6 + ...`), whereas `zigzagArsinhTermPaper 2` evaluates to `-1/8`. -/
theorem zigzagArsinhTermPaper_two_ne :
    zigzagArsinhTerm 2 1 ≠ zigzagArsinhTermPaper 2 := by
  have h1 : zigzagArsinhTerm 2 1 = -1 / 6 := by
    simp only [zigzagArsinhTerm, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
    norm_num [Nat.factorial]
  have h2 : zigzagArsinhTermPaper 2 = -1 / 8 := by
    simp only [zigzagArsinhTermPaper, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
    norm_num [Nat.factorial]
  rw [h1, h2]
  norm_num

/-- The $\ell$-th term (`\ell \ge 1`, `0` at `\ell = 0`) of the Taylor series for
`\log((1 + \sqrt{1 + X^2}) / 2)`. -/
noncomputable def zigzagLogHalfTerm (l : ℕ) (X : ℝ) : ℝ :=
  if l = 0 then 0
  else
    (-1 : ℝ) ^ (l + 1) * (Nat.factorial (2 * l) : ℝ) /
      ((4 : ℝ) ^ l * ((Nat.factorial l : ℝ) ^ 2)) *
      (X ^ (2 * l) / ((2 * l : ℕ) : ℝ))

/-- Definitional unfolding of `zigzagLogHalfTerm`. -/
lemma zigzagLogHalfTerm_def (l : ℕ) (X : ℝ) :
    zigzagLogHalfTerm l X =
      if l = 0 then 0
      else
        (-1 : ℝ) ^ (l + 1) * (Nat.factorial (2 * l) : ℝ) /
          ((4 : ℝ) ^ l * ((Nat.factorial l : ℝ) ^ 2)) *
          (X ^ (2 * l) / ((2 * l : ℕ) : ℝ)) := rfl

end Papers.arxiv_2505_17969
