module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswaldo Rio Branco de Oliveira, "The Change
   of Variable Formula Integrals, do they have equal value?", arXiv:2502.12679,
   https://arxiv.org/abs/2502.12679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Oswaldo Rio Branco de Oliveira,
"The Change of Variable Formula Integrals, do they have equal value?",
arXiv:2502.12679 (v5), https://arxiv.org/abs/2502.12679.
Original paper copyright (c) 2025 Oswaldo Rio Branco de Oliveira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2502_12679/README.md.
-/

public import Papers.arxiv_2502_12679.PrimitivesInterpolation

/-!
# Piecewise-Linear Approximation from Below (Approximation Lemma)

This module formalizes Section 3 (An approximation lemma, Equation `(2)`, Figures 1–2,
Equation `(3)`, and Lemma `\label{L1}`) of Oswaldo Rio Branco de Oliveira, *The Change of Variable
Formula Integrals, do they have equal value?* (`arXiv:2502.12679v5`), proved in Lean under standard
Lean axioms without employing Lebesgue measure theory.

## Main declarations

* `Papers.arxiv_2502_12679.approxStepLen`, `Papers.arxiv_2502_12679.approxEps`,
  `Papers.arxiv_2502_12679.approxSubLeft`, `Papers.arxiv_2502_12679.approxSubInf`,
  `Papers.arxiv_2502_12679.approxPiecewiseLinear`: the sequence $(f_n)_{n \ge 1}$ of
  piecewise-linear continuous approximations from below constructed on $[a, b]$ via $2^n$ equal
  subintervals $I_k$ and transition ramps of length $\epsilon_n = (b - a) / (n 2^n)$.
* `Papers.arxiv_2502_12679.approxPiecewiseLinear_nonneg`,
  `Papers.arxiv_2502_12679.approxPiecewiseLinear_le`: item 1 of Lemma `\label{L1}`
  ($0 \le f_n \le f$ on $[a, b]$).
* `Papers.arxiv_2502_12679.continuousOn_approxPiecewiseLinear`,
  `Papers.arxiv_2502_12679.isPiecewiseLinearContinuousOn_approxPiecewiseLinear`: item 2 of
  Lemma `\label{L1}` (continuity and piecewise-linear continuity of $f_n$ on $[a, b]$).
* `Papers.arxiv_2502_12679.tendsto_approxPiecewiseLinear_of_continuousWithinAt`,
  `Papers.arxiv_2502_12679.tendsto_approxPiecewiseLinear_of_continuousAt`: item 3 of
  Lemma `\label{L1}` ($f_n(p) \to f(p)$ at every continuity point $p \in [a, b]$).
* `Papers.arxiv_2502_12679.tendsto_integral_abs_approxPiecewiseLinear_sub`: item 4 of
  Lemma `\label{L1}` ($\int_c^d |f_n(x) - f(x)| \, dx \to 0$ on every subinterval $[c, d] \subseteq
  [a, b]$ where $f$ is Riemann integrable, including when $f$ is unbounded outside $[c, d]$).

## Source correspondence

`ChangeVariableTotal-ArXiv-V5.tex`:
* Section 3, Equations `(2)`–`(3)` and Figures 1–2 (lines 134–226) → `approxStepLen`,
  `approxEps`, `approxSubLeft`, `approxSubInf`, `approxPiecewiseLinear`
* Section 3, Lemma `\label{L1}`, item 1 (line 229) → `approxPiecewiseLinear_nonneg`,
  `approxPiecewiseLinear_le`
* Section 3, Lemma `\label{L1}`, item 2 (line 230) → `continuousOn_approxPiecewiseLinear`,
  `isPiecewiseLinearContinuousOn_approxPiecewiseLinear`
* Section 3, Lemma `\label{L1}`, item 3 (lines 231, 238–250) →
  `tendsto_approxPiecewiseLinear_of_continuousWithinAt`,
  `tendsto_approxPiecewiseLinear_of_continuousAt`
* Section 3, Lemma `\label{L1}`, item 4 (lines 232–233, 252–266) →
  `lowerDarbouxSum_sub_integral_approxPiecewiseLinear_le`,
  `tendsto_integral_abs_approxPiecewiseLinear_sub`
-/

public section

namespace Papers.arxiv_2502_12679

open Filter MeasureTheory Set
open scoped Topology

/-- Length `(b - a) / 2^n` of each of the `2^n` equal subintervals `I_1, ..., I_{2^n}` of `[a, b]`.
-/
noncomputable def approxStepLen (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / ((2 : ℝ) ^ n)

/-- Transition ramp width `ε_n = (b - a) / (n * 2^n)` (Equation `(2)` in Section 3). -/
noncomputable def approxEps (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / ((n : ℝ) * (2 : ℝ) ^ n)

/-- Left endpoint `a + k * ((b - a) / 2^n)` of the `(k + 1)`-st subinterval `I_{k + 1}` of `[a, b]`
(`0 ≤ k < 2^n`). -/
noncomputable def approxSubLeft (a b : ℝ) (n k : ℕ) : ℝ :=
  a + (k : ℝ) * approxStepLen a b n

/-- Infimum `m_{k + 1} = inf { f x | x ∈ I_{k + 1} }` on the `(k + 1)`-st subinterval
`[approxSubLeft a b n k, approxSubLeft a b n (k + 1)]`. -/
noncomputable def approxSubInf (f : ℝ → ℝ) (a b : ℝ) (n k : ℕ) : ℝ :=
  sInf (f '' Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1)))

/-- Left endpoint of the flat plateau `I_{k + 1}^2 ∪ I_{k + 1}^3` inside `I_{k + 1}` (`n ≥ 3`). -/
noncomputable def approxPlateauLeft (a b : ℝ) (n k : ℕ) : ℝ :=
  if k = 0 then approxSubLeft a b n k else approxSubLeft a b n k + approxEps a b n

/-- Right endpoint of the flat plateau `I_{k + 1}^2 ∪ I_{k + 1}^3` inside `I_{k + 1}` (`n ≥ 3`). -/
noncomputable def approxPlateauRight (a b : ℝ) (n k : ℕ) : ℝ :=
  if k + 1 = 2 ^ n then approxSubLeft a b n (k + 1)
  else approxSubLeft a b n (k + 1) - approxEps a b n

/-- Local piecewise-affine definition of `f_n` on the `(k + 1)`-st subinterval
`[approxSubLeft a b n k, approxSubLeft a b n (k + 1)]` for `n ≥ 3`. -/
noncomputable def approxPiece (f : ℝ → ℝ) (a b : ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  if x < approxPlateauLeft a b n k then
    if approxSubInf f a b n (k - 1) < approxSubInf f a b n k then
      affineInterp (approxSubLeft a b n k) (approxSubInf f a b n (k - 1))
        (approxSubLeft a b n k + approxEps a b n) (approxSubInf f a b n k) x
    else
      approxSubInf f a b n k
  else if x ≤ approxPlateauRight a b n k then
    approxSubInf f a b n k
  else if approxSubInf f a b n (k + 1) < approxSubInf f a b n k then
    affineInterp (approxSubLeft a b n (k + 1) - approxEps a b n) (approxSubInf f a b n k)
      (approxSubLeft a b n (k + 1)) (approxSubInf f a b n (k + 1)) x
  else
    approxSubInf f a b n k

/-- Piecewise-linear continuous approximation `f_n` of a non-negative function `f` on `[a, b]`
from below (`f_n = 0` for `n < 3`, matching `f_1 = f_2 = 0` in Section 3). -/
noncomputable def approxPiecewiseLinear (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n < 3 ∨ b ≤ a ∨ x < a ∨ b < x then 0
  else
    let k := min (2 ^ n - 1) ⌊(x - a) / approxStepLen a b n⌋₊
    approxPiece f a b n k x

private lemma approxStepLen_pos {a b : ℝ} (hab : a < b) (n : ℕ) : 0 < approxStepLen a b n := by
  unfold approxStepLen
  have hba : 0 < b - a := sub_pos.mpr hab
  positivity

private lemma approxEps_pos {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 3 ≤ n) :
    0 < approxEps a b n := by
  unfold approxEps
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  positivity

private lemma approxEps_le_third_step {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 3 ≤ n) :
    approxEps a b n ≤ approxStepLen a b n / 3 := by
  unfold approxEps approxStepLen
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn3 : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hn0 : (0 : ℝ) < n := by linarith
  rw [div_div, div_le_div_iff₀ (mul_pos hn0 h2) (mul_pos h2 zero_lt_three)]
  have hmul : (b - a) * (2 ^ n * 3) ≤ (b - a) * ((n : ℝ) * 2 ^ n) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hba.le
  linarith

private lemma approxSubLeft_zero (a b : ℝ) (n : ℕ) : approxSubLeft a b n 0 = a := by
  simp [approxSubLeft]

private lemma approxSubLeft_two_pow (a b : ℝ) (n : ℕ) : approxSubLeft a b n (2 ^ n) = b := by
  unfold approxSubLeft approxStepLen
  push_cast
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2]
  ring

private lemma approxSubLeft_succ (a b : ℝ) (n k : ℕ) :
    approxSubLeft a b n (k + 1) = approxSubLeft a b n k + approxStepLen a b n := by
  unfold approxSubLeft
  push_cast
  ring

private lemma approxSubLeft_mono {a b : ℝ} (hab : a < b) (n : ℕ) :
    Monotone (approxSubLeft a b n) := by
  intro i j hij
  unfold approxSubLeft
  have hstep : 0 ≤ approxStepLen a b n := (approxStepLen_pos hab n).le
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private lemma approxPlateau_order {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    approxSubLeft a b n k ≤ approxPlateauLeft a b n k ∧
      approxPlateauLeft a b n k < approxPlateauRight a b n k ∧
      approxPlateauRight a b n k ≤ approxSubLeft a b n (k + 1) := by
  have heps : 0 < approxEps a b n := approxEps_pos hab hn
  have hthird : approxEps a b n ≤ approxStepLen a b n / 3 := approxEps_le_third_step hab hn
  have hstep : 0 < approxStepLen a b n := approxStepLen_pos hab n
  have hsucc : approxSubLeft a b n (k + 1) = approxSubLeft a b n k + approxStepLen a b n :=
    approxSubLeft_succ a b n k
  unfold approxPlateauLeft approxPlateauRight
  split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩

private lemma approxPiece_left_end {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 3 ≤ n)
    {k : ℕ} (hk : 0 < k) :
    approxPiece f a b n k (approxSubLeft a b n k) =
      min (approxSubInf f a b n (k - 1)) (approxSubInf f a b n k) := by
  have heps : 0 < approxEps a b n := approxEps_pos hab hn
  have hpl : approxPlateauLeft a b n k = approxSubLeft a b n k + approxEps a b n := by
    simp [approxPlateauLeft, hk.ne']
  have hlt : approxSubLeft a b n k < approxPlateauLeft a b n k := by linarith
  simp only [approxPiece, ite_eq_left hlt]
  split_ifs with hinf
  · rw [affineInterp_left, min_eq_left hinf.le]
  · push Not at hinf
    rw [min_eq_right hinf]

private lemma approxPiece_right_end {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 3 ≤ n)
    {k : ℕ} (hk : k + 1 < 2 ^ n) :
    approxPiece f a b n k (approxSubLeft a b n (k + 1)) =
      min (approxSubInf f a b n k) (approxSubInf f a b n (k + 1)) := by
  have heps : 0 < approxEps a b n := approxEps_pos hab hn
  have hord := approxPlateau_order hab hn k
  have hpr : approxPlateauRight a b n k = approxSubLeft a b n (k + 1) - approxEps a b n := by
    simp [approxPlateauRight, hk.ne]
  have hnot_lt : ¬ approxSubLeft a b n (k + 1) < approxPlateauLeft a b n k := by
    linarith [hord.2.1, hord.2.2]
  have hnot_le : ¬ approxSubLeft a b n (k + 1) ≤ approxPlateauRight a b n k := by
    linarith
  simp only [approxPiece, ite_eq_right hnot_lt, ite_eq_right hnot_le]
  split_ifs with hinf
  · rw [affineInterp_right (by linarith), min_eq_right hinf.le]
  · push Not at hinf
    rw [min_eq_left hinf]

private lemma approxPiecewiseLinear_eq_approxPiece_of_mem_Icc (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    {n : ℕ} (hn : 3 ≤ n) {j : ℕ} (hj : j < 2 ^ n) {x : ℝ}
    (hx : x ∈ Icc (approxSubLeft a b n j) (approxSubLeft a b n (j + 1))) :
    approxPiecewiseLinear f a b n x = approxPiece f a b n j x := by
  have hx_ab : x ∈ Icc a b :=
    ⟨(approxSubLeft_zero a b n).symm.trans_le
        ((approxSubLeft_mono hab n (Nat.zero_le j)).trans hx.1),
     (hx.2.trans (approxSubLeft_mono hab n (Nat.succ_le_of_lt hj))).trans_eq
        (approxSubLeft_two_pow a b n)⟩
  have hcond : ¬ (n < 3 ∨ b ≤ a ∨ x < a ∨ b < x) := by
    push Not
    exact ⟨hn, hab, hx_ab.1, hx_ab.2⟩
  simp only [approxPiecewiseLinear, ite_eq_right hcond]
  have hstep : 0 < approxStepLen a b n := approxStepLen_pos hab n
  have hdiv_ge : (j : ℝ) ≤ (x - a) / approxStepLen a b n := by
    rw [le_div_iff₀ hstep]
    have := hx.1
    unfold approxSubLeft at this
    linarith
  have hdiv_le : (x - a) / approxStepLen a b n ≤ (j + 1 : ℕ) := by
    rw [div_le_iff₀ hstep]
    have := hx.2
    unfold approxSubLeft at this
    push_cast at this ⊢
    linarith
  have hfloor_ge : j ≤ ⌊(x - a) / approxStepLen a b n⌋₊ :=
    Nat.le_floor hdiv_ge
  have hfloor_le : ⌊(x - a) / approxStepLen a b n⌋₊ ≤ j + 1 :=
    Nat.floor_le_of_le hdiv_le
  rcases hx.2.eq_or_lt with rfl | hlt
  · have hdiv_eq : (approxSubLeft a b n (j + 1) - a) / approxStepLen a b n = (j + 1 : ℕ) := by
      unfold approxSubLeft
      push_cast
      field_simp [hstep.ne']
      ring
    have hfloor_eq : ⌊(approxSubLeft a b n (j + 1) - a) / approxStepLen a b n⌋₊ = j + 1 := by
      rw [hdiv_eq, Nat.floor_natCast]
    rw [hfloor_eq]
    by_cases hj1 : j + 1 < 2 ^ n
    · have hmin : min (2 ^ n - 1) (j + 1) = j + 1 := Nat.min_eq_right (by omega)
      rw [hmin, approxPiece_right_end hab hn hj1, approxPiece_left_end hab hn (Nat.succ_pos j)]
      simp
    · have hmin : min (2 ^ n - 1) (j + 1) = j :=
        (Nat.min_eq_left (by omega : 2 ^ n - 1 ≤ j + 1)).trans (by omega)
      rw [hmin]
  · have hdiv_lt : (x - a) / approxStepLen a b n < (j + 1 : ℕ) := by
      rw [div_lt_iff₀ hstep]
      unfold approxSubLeft at hlt
      push_cast at hlt ⊢
      linarith
    have hfloor_lt : ⌊(x - a) / approxStepLen a b n⌋₊ < j + 1 :=
      (Nat.floor_lt (div_nonneg (sub_nonneg.mpr hx_ab.1) hstep.le)).mpr hdiv_lt
    have hfloor_eq : ⌊(x - a) / approxStepLen a b n⌋₊ = j := by omega
    have hmin : min (2 ^ n - 1) ⌊(x - a) / approxStepLen a b n⌋₊ = j := by
      rw [hfloor_eq]
      exact Nat.min_eq_right (by omega)
    rw [hmin]

private lemma approxSubInf_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    0 ≤ approxSubInf f a b n k ∧
      ∀ x ∈ Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1)),
        approxSubInf f a b n k ≤ f x := by
  have hsub : Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1)) ⊆ Icc a b :=
    Icc_subset_Icc
      ((approxSubLeft_zero a b n).symm.trans_le (approxSubLeft_mono hab n (Nat.zero_le k)))
      ((approxSubLeft_mono hab n (Nat.succ_le_of_lt hk)).trans_eq (approxSubLeft_two_pow a b n))
  have hle : approxSubLeft a b n k ≤ approxSubLeft a b n (k + 1) :=
    approxSubLeft_mono hab n (Nat.le_succ k)
  have hne : (f '' Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1))).Nonempty :=
    ⟨f (approxSubLeft a b n k), approxSubLeft a b n k, left_mem_Icc.mpr hle, rfl⟩
  have hbdd : BddBelow (f '' Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1))) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hf0 x (hsub hx)⟩
  refine ⟨le_csInf hne ?_, fun x hx ↦ csInf_le hbdd ⟨x, hx, rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hf0 x (hsub hx)

private lemma approxPiece_bounds {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : k < 2 ^ n) {x : ℝ}
    (hx : x ∈ Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1))) :
    0 ≤ approxPiece f a b n k x ∧ approxPiece f a b n k x ≤ approxSubInf f a b n k := by
  have heps : 0 < approxEps a b n := approxEps_pos hab hn
  have hord := approxPlateau_order hab hn k
  have hcurr := approxSubInf_bounds hab hf0 n hk
  unfold approxPiece
  split_ifs with hlt hinf1 hle hinf2
  · have hk0 : k ≠ 0 := fun h0 ↦ by
      have : approxPlateauLeft a b n k = approxSubLeft a b n k := by simp [approxPlateauLeft, h0]
      linarith [hx.1]
    have hprev := approxSubInf_bounds hab hf0 n (by omega : k - 1 < 2 ^ n)
    have hpl : approxPlateauLeft a b n k = approxSubLeft a b n k + approxEps a b n := by
      simp [approxPlateauLeft, hk0]
    have hmem : x ∈ Icc (approxSubLeft a b n k) (approxSubLeft a b n k + approxEps a b n) :=
      ⟨hx.1, by linarith⟩
    have hlo := min_le_affineInterp (y₁ := approxSubInf f a b n (k - 1))
      (y₂ := approxSubInf f a b n k) (by linarith) hmem
    have hhi := affineInterp_le_max (y₁ := approxSubInf f a b n (k - 1))
      (y₂ := approxSubInf f a b n k) (by linarith) hmem
    rw [min_eq_left hinf1.le] at hlo
    rw [max_eq_right hinf1.le] at hhi
    exact ⟨hprev.1.trans hlo, hhi⟩
  · exact ⟨hcurr.1, le_rfl⟩
  · exact ⟨hcurr.1, le_rfl⟩
  · have hk1 : k + 1 < 2 ^ n := by
      by_contra hge
      have heq : k + 1 = 2 ^ n := by omega
      have : approxPlateauRight a b n k = approxSubLeft a b n (k + 1) := by
        simp [approxPlateauRight, heq]
      linarith [hx.2]
    have hnext := approxSubInf_bounds hab hf0 n hk1
    have hpr : approxPlateauRight a b n k = approxSubLeft a b n (k + 1) - approxEps a b n := by
      simp [approxPlateauRight, hk1.ne]
    have hmem : x ∈ Icc (approxSubLeft a b n (k + 1) - approxEps a b n)
        (approxSubLeft a b n (k + 1)) := ⟨by linarith, hx.2⟩
    have hlo := min_le_affineInterp (y₁ := approxSubInf f a b n k)
      (y₂ := approxSubInf f a b n (k + 1)) (by linarith) hmem
    have hhi := affineInterp_le_max (y₁ := approxSubInf f a b n k)
      (y₂ := approxSubInf f a b n (k + 1)) (by linarith) hmem
    rw [min_eq_right hinf2.le] at hlo
    rw [max_eq_left hinf2.le] at hhi
    exact ⟨hnext.1.trans hlo, hhi⟩
  · exact ⟨hcurr.1, le_rfl⟩

/-- **Approximation Lemma, item 1**: `0 ≤ approxPiecewiseLinear f a b n x` for
every `n` and every `x ∈ [a, b]` when `f ≥ 0` on `[a, b]`. -/
theorem approxPiecewiseLinear_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (n : ℕ) {x : ℝ} (hx : x ∈ Icc a b) :
    0 ≤ approxPiecewiseLinear f a b n x := by
  by_cases hn : n < 3
  · simp [approxPiecewiseLinear, hn]
  · push Not at hn
    have hstep : 0 < approxStepLen a b n := approxStepLen_pos hab n
    let j := min (2 ^ n - 1) ⌊(x - a) / approxStepLen a b n⌋₊
    have hj : j < 2 ^ n :=
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (by positivity) one_pos)
    have hxj : x ∈ Icc (approxSubLeft a b n j) (approxSubLeft a b n (j + 1)) := by
      refine ⟨?_, ?_⟩
      · have hle_fl : j ≤ ⌊(x - a) / approxStepLen a b n⌋₊ := Nat.min_le_right _ _
        have hle_r : (j : ℝ) ≤ (x - a) / approxStepLen a b n :=
          (Nat.cast_le.mpr hle_fl).trans
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hstep.le))
        rw [le_div_iff₀ hstep] at hle_r
        unfold approxSubLeft
        linarith
      · by_cases hcap : 2 ^ n - 1 ≤ ⌊(x - a) / approxStepLen a b n⌋₊
        · have hj_eq : j + 1 = 2 ^ n := by
            have : j = 2 ^ n - 1 := Nat.min_eq_left hcap
            omega
          rw [hj_eq, approxSubLeft_two_pow]
          exact hx.2
        · push Not at hcap
          have hj_eq : j = ⌊(x - a) / approxStepLen a b n⌋₊ := Nat.min_eq_right hcap.le
          have hlt_r : (x - a) / approxStepLen a b n < (j + 1 : ℕ) := by
            rw [hj_eq, Nat.cast_add, Nat.cast_one]
            exact Nat.lt_floor_add_one ((x - a) / approxStepLen a b n)
          rw [div_lt_iff₀ hstep] at hlt_r
          unfold approxSubLeft
          push_cast at hlt_r ⊢
          linarith
    rw [approxPiecewiseLinear_eq_approxPiece_of_mem_Icc f hab hn hj hxj]
    exact (approxPiece_bounds hab hf0 hn hj hxj).1

/-- **Approximation Lemma, item 1**: `approxPiecewiseLinear f a b n x ≤ f x` for
every `n` and every `x ∈ [a, b]` when `f ≥ 0` on `[a, b]`. -/
theorem approxPiecewiseLinear_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (n : ℕ) {x : ℝ} (hx : x ∈ Icc a b) :
    approxPiecewiseLinear f a b n x ≤ f x := by
  by_cases hn : n < 3
  · simp [approxPiecewiseLinear, hn, hf0 x hx]
  · push Not at hn
    have hstep : 0 < approxStepLen a b n := approxStepLen_pos hab n
    let j := min (2 ^ n - 1) ⌊(x - a) / approxStepLen a b n⌋₊
    have hj : j < 2 ^ n :=
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (by positivity) one_pos)
    have hxj : x ∈ Icc (approxSubLeft a b n j) (approxSubLeft a b n (j + 1)) := by
      refine ⟨?_, ?_⟩
      · have hle_fl : j ≤ ⌊(x - a) / approxStepLen a b n⌋₊ := Nat.min_le_right _ _
        have hle_r : (j : ℝ) ≤ (x - a) / approxStepLen a b n :=
          (Nat.cast_le.mpr hle_fl).trans
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hstep.le))
        rw [le_div_iff₀ hstep] at hle_r
        unfold approxSubLeft
        linarith
      · by_cases hcap : 2 ^ n - 1 ≤ ⌊(x - a) / approxStepLen a b n⌋₊
        · have hj_eq : j + 1 = 2 ^ n := by
            have : j = 2 ^ n - 1 := Nat.min_eq_left hcap
            omega
          rw [hj_eq, approxSubLeft_two_pow]
          exact hx.2
        · push Not at hcap
          have hj_eq : j = ⌊(x - a) / approxStepLen a b n⌋₊ := Nat.min_eq_right hcap.le
          have hlt_r : (x - a) / approxStepLen a b n < (j + 1 : ℕ) := by
            rw [hj_eq, Nat.cast_add, Nat.cast_one]
            exact Nat.lt_floor_add_one ((x - a) / approxStepLen a b n)
          rw [div_lt_iff₀ hstep] at hlt_r
          unfold approxSubLeft
          push_cast at hlt_r ⊢
          linarith
    rw [approxPiecewiseLinear_eq_approxPiece_of_mem_Icc f hab hn hj hxj]
    exact (approxPiece_bounds hab hf0 hn hj hxj).2.trans
      ((approxSubInf_bounds hab hf0 n hj).2 x hxj)

private lemma continuousOn_approxPiece {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    ContinuousOn (approxPiece f a b n k)
      (Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1))) := by
  have heps : 0 < approxEps a b n := approxEps_pos hab hn
  have hord := approxPlateau_order hab hn k
  let xL := approxSubLeft a b n k
  let pL := approxPlateauLeft a b n k
  let pR := approxPlateauRight a b n k
  let xR := approxSubLeft a b n (k + 1)
  let mC := approxSubInf f a b n k
  let g1 : ℝ → ℝ :=
    if approxSubInf f a b n (k - 1) < mC then
      affineInterp xL (approxSubInf f a b n (k - 1)) (xL + approxEps a b n) mC
    else fun _ ↦ mC
  let g3 : ℝ → ℝ :=
    if approxSubInf f a b n (k + 1) < mC then
      affineInterp (xR - approxEps a b n) mC xR (approxSubInf f a b n (k + 1))
    else fun _ ↦ mC
  have hg1_cont : ContinuousOn g1 (Icc xL pL) := by
    dsimp only [g1]
    split_ifs
    · exact (continuous_affineInterp _ _ _ _).continuousOn
    · exact continuousOn_const
  have hg3_cont : ContinuousOn g3 (Icc pR xR) := by
    dsimp only [g3]
    split_ifs
    · exact (continuous_affineInterp _ _ _ _).continuousOn
    · exact continuousOn_const
  have hg1_eq : EqOn (approxPiece f a b n k) g1 (Icc xL pL) := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl | hlt
    · have hpL_val : g1 pL = mC := by
        by_cases hk0 : k = 0
        · have hpL0 : pL = xL := by simp [pL, xL, approxPlateauLeft, hk0]
          rw [hpL0]
          dsimp only [g1]
          split_ifs with hlt0
          · simp [mC, hk0] at hlt0
          · rfl
        · have hpL1 : pL = xL + approxEps a b n := by simp [pL, xL, approxPlateauLeft, hk0]
          rw [hpL1]
          dsimp only [g1]
          split_ifs
          · exact affineInterp_right (by linarith)
          · rfl
      have hpiece_pL : approxPiece f a b n k pL = mC := by
        unfold approxPiece
        split_ifs <;> first | rfl | linarith [hord.2.1]
      exact hpiece_pL.trans hpL_val.symm
    · unfold approxPiece
      split_ifs
      · dsimp only [g1, mC, xL]; split_ifs; rfl
      · dsimp only [g1, mC, xL]; split_ifs; rfl
      · dsimp only [g1, mC, xL]; split_ifs; rfl
      · dsimp only [g1, mC, xL]; split_ifs; rfl
  have h12 : ContinuousOn (approxPiece f a b n k) (Icc xL pR) := by
    have hunion : Icc xL pL ∪ Icc pL pR = Icc xL pR :=
      Icc_union_Icc_eq_Icc hord.1 hord.2.1.le
    rw [← hunion]
    refine ContinuousOn.union_of_isClosed (hg1_cont.congr hg1_eq) ?_ isClosed_Icc isClosed_Icc
    exact (continuousOn_const (c := mC)).congr fun x hx ↦ by
      unfold approxPiece
      split_ifs <;> first | rfl | linarith [hx.1, hx.2]
  by_cases hk1 : k + 1 = 2 ^ n
  · have hpR0 : pR = xR := by simp [pR, xR, approxPlateauRight, hk1]
    have h12' : ContinuousOn (approxPiece f a b n k) (Icc xL xR) := by
      rw [← hpR0]
      exact h12
    exact h12'
  · have hg3_eq : EqOn (approxPiece f a b n k) g3 (Icc pR xR) := by
      intro x hx
      rcases hx.1.eq_or_lt with rfl | hgt
      · have hpR_val : g3 pR = mC := by
          have hpR1 : pR = xR - approxEps a b n := by simp [pR, xR, approxPlateauRight, hk1]
          rw [hpR1]
          dsimp only [g3]
          split_ifs
          · exact affineInterp_left _ _ _ _
          · rfl
        have hpiece_pR : approxPiece f a b n k pR = mC := by
          unfold approxPiece
          split_ifs <;> first | rfl | linarith [hord.2.1]
        exact hpiece_pR.trans hpR_val.symm
      · unfold approxPiece
        split_ifs
        · linarith [hord.2.1, hgt]
        · linarith [hord.2.1, hgt]
        · linarith [hord.2.1, hgt]
        · dsimp only [g3, mC, xR]; split_ifs; rfl
        · dsimp only [g3, mC, xR]; split_ifs; rfl
    have hunion : Icc xL pR ∪ Icc pR xR = Icc xL xR :=
      Icc_union_Icc_eq_Icc (hord.1.trans hord.2.1.le) hord.2.2
    rw [← hunion]
    exact ContinuousOn.union_of_isClosed h12 (hg3_cont.congr hg3_eq) isClosed_Icc isClosed_Icc

/-- **Approximation Lemma, item 2**: each `approxPiecewiseLinear f a b n` is
continuous on `[a, b]`. -/
theorem continuousOn_approxPiecewiseLinear (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    ContinuousOn (approxPiecewiseLinear f a b n) (Icc a b) := by
  by_cases hn : n < 3
  · exact (continuousOn_const (c := 0)).congr fun x _ ↦ by simp [approxPiecewiseLinear, hn]
  · push Not at hn
    have hprefix : ∀ m : ℕ, m ≤ 2 ^ n →
        ContinuousOn (approxPiecewiseLinear f a b n)
          (Icc (approxSubLeft a b n 0) (approxSubLeft a b n m)) := by
      intro m hm
      induction m with
      | zero =>
        rw [Icc_self]
        exact continuousOn_singleton _ _
      | succ m ih =>
        have hstep_cont : ContinuousOn (approxPiecewiseLinear f a b n)
            (Icc (approxSubLeft a b n m) (approxSubLeft a b n (m + 1))) :=
          (continuousOn_approxPiece hab hn m).congr fun x hx ↦
            approxPiecewiseLinear_eq_approxPiece_of_mem_Icc f hab hn hm hx
        have hunion : Icc (approxSubLeft a b n 0) (approxSubLeft a b n m) ∪
            Icc (approxSubLeft a b n m) (approxSubLeft a b n (m + 1)) =
            Icc (approxSubLeft a b n 0) (approxSubLeft a b n (m + 1)) :=
          Icc_union_Icc_eq_Icc (approxSubLeft_mono hab n (Nat.zero_le m))
            (approxSubLeft_mono hab n (Nat.le_succ m))
        rw [← hunion]
        exact ContinuousOn.union_of_isClosed (ih (Nat.le_of_succ_le hm)) hstep_cont
          isClosed_Icc isClosed_Icc
    simpa only [approxSubLeft_zero, approxSubLeft_two_pow] using hprefix (2 ^ n) le_rfl

/-- Each `approxPiecewiseLinear f a b n` is piecewise-linear continuous on `[a, b]`. -/
theorem isPiecewiseLinearContinuousOn_approxPiecewiseLinear (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (n : ℕ) :
    IsPiecewiseLinearContinuousOn (approxPiecewiseLinear f a b n) a b := by
  rw [isPiecewiseLinearContinuousOn_iff]
  refine ⟨continuousOn_approxPiecewiseLinear f hab n, ?_⟩
  by_cases hn : n < 3
  · refine ⟨1, le_rfl, ![a, b], ?_, rfl, rfl, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [hab.le]
    · intro i
      fin_cases i
      rw [isAffineOn_iff]
      refine ⟨0, 0, fun x _ ↦ ?_⟩
      simp [approxPiecewiseLinear, hn]
  · push Not at hn
    refine ⟨3 * 2 ^ n, by have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega,
      fun i : Fin (3 * 2 ^ n + 1) ↦
        let k := i.1 / 3
        match i.1 % 3 with
        | 0 => approxSubLeft a b n k
        | 1 => approxPlateauLeft a b n k
        | _ => approxPlateauRight a b n k, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hmono_k : ∀ k₁ k₂, k₁ ≤ k₂ →
          (match k₁ % 3 with
            | 0 => approxSubLeft a b n (k₁ / 3)
            | 1 => approxPlateauLeft a b n (k₁ / 3)
            | _ => approxPlateauRight a b n (k₁ / 3)) ≤
          (match k₂ % 3 with
            | 0 => approxSubLeft a b n (k₂ / 3)
            | 1 => approxPlateauLeft a b n (k₂ / 3)
            | _ => approxPlateauRight a b n (k₂ / 3)) := by
        intro k₁ k₂ hk12
        induction hk12 with
        | refl => exact le_rfl
        | @step m hm ih =>
          refine ih.trans ?_
          have hord := approxPlateau_order hab hn (m / 3)
          have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2
          · have hm1 : (m + 1) / 3 = m / 3 := by omega
            have hm2 : (m + 1) % 3 = 1 := by omega
            simp only [h0, hm1, hm2]
            exact hord.1
          · have hm1 : (m + 1) / 3 = m / 3 := by omega
            have hm2 : (m + 1) % 3 = 2 := by omega
            simp only [h1, hm1, hm2]
            exact hord.2.1.le
          · have hm1 : (m + 1) / 3 = m / 3 + 1 := by omega
            have hm2 : (m + 1) % 3 = 0 := by omega
            simp only [h2, hm1, hm2]
            exact hord.2.2
      exact hmono_k i.1 j.1 (Fin.val_le_of_le hij)
    · simp [approxSubLeft_zero]
    · have hmod : (3 * 2 ^ n) % 3 = 0 := by omega
      have hdiv : (3 * 2 ^ n) / 3 = 2 ^ n := by omega
      simp [Fin.last, hmod, hdiv, approxSubLeft_two_pow]
    · intro i
      have hi_lt : i.1 < 3 * 2 ^ n := i.2
      set k := i.1 / 3
      have hk_eq : i.1 / 3 = k := rfl
      have hk : k < 2 ^ n := by omega
      have hord := approxPlateau_order hab hn k
      have hord1 := hord.1
      have hord2 := hord.2.1
      have hord3 := hord.2.2
      have hmod : i.1 % 3 = 0 ∨ i.1 % 3 = 1 ∨ i.1 % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have h1m : (i.1 + 1) / 3 = k := by omega
        have h1r : (i.1 + 1) % 3 = 1 := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hk_eq, h0, h1m, h1r]
        by_cases hinf : approxSubInf f a b n (k - 1) < approxSubInf f a b n k
        · have haff := isAffineOn_affineInterp (approxSubLeft a b n k)
            (approxSubInf f a b n (k - 1)) (approxSubLeft a b n k + approxEps a b n)
            (approxSubInf f a b n k) (Icc (approxSubLeft a b n k) (approxPlateauLeft a b n k))
          rw [isAffineOn_iff] at haff ⊢
          obtain ⟨m, c, hmc⟩ := haff
          refine ⟨m, c, fun x hx ↦ ?_⟩
          have hx1 := hx.1
          have hx2 := hx.2
          have hxk : x ∈ Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1)) :=
            ⟨hx1, hx2.trans (hord2.le.trans hord3)⟩
          rw [approxPiecewiseLinear_eq_approxPiece_of_mem_Icc f hab hn hk hxk]
          rcases hx2.eq_or_lt with rfl | hlt
          · have hk0 : k ≠ 0 := fun hk0 ↦ by simp [hk0] at hinf
            have hpL : approxPlateauLeft a b n k = approxSubLeft a b n k + approxEps a b n := by
              simp [approxPlateauLeft, hk0]
            have h1 : approxPiece f a b n k (approxPlateauLeft a b n k) =
                approxSubInf f a b n k := by
              simp only [approxPiece, ite_eq_right (lt_irrefl _), ite_eq_left hord2.le]
            have h2 := hmc (approxPlateauLeft a b n k) ⟨hord1, le_rfl⟩
            rw [← hpL, affineInterp_right (by linarith [approxEps_pos hab hn])] at h2
            exact h1.trans h2
          · simp only [approxPiece, ite_eq_left hlt, ite_eq_left hinf]
            exact hmc x hx
        · rw [isAffineOn_iff]
          refine ⟨0, approxSubInf f a b n k, fun x hx ↦ ?_⟩
          have hx1 := hx.1
          have hx2 := hx.2
          have hxk : x ∈ Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1)) :=
            ⟨hx1, hx2.trans (hord2.le.trans hord3)⟩
          rw [approxPiecewiseLinear_eq_approxPiece_of_mem_Icc f hab hn hk hxk]
          rcases hx2.eq_or_lt with rfl | hlt
          · simp only [approxPiece, ite_eq_right (lt_irrefl _), ite_eq_left hord2.le]
            ring
          · simp only [approxPiece, ite_eq_left hlt, ite_eq_right hinf]
            ring
      · have h1m : (i.1 + 1) / 3 = k := by omega
        have h1r : (i.1 + 1) % 3 = 2 := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hk_eq, h1, h1m, h1r]
        rw [isAffineOn_iff]
        refine ⟨0, approxSubInf f a b n k, fun x hx ↦ ?_⟩
        have hx1 := hx.1
        have hx2 := hx.2
        have hxk : x ∈ Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1)) :=
          ⟨hord1.trans hx1, hx2.trans hord3⟩
        rw [approxPiecewiseLinear_eq_approxPiece_of_mem_Icc f hab hn hk hxk]
        simp only [approxPiece, ite_eq_right (not_lt_of_ge hx1), ite_eq_left hx2]
        ring
      · have h1m : (i.1 + 1) / 3 = k + 1 := by omega
        have h1r : (i.1 + 1) % 3 = 0 := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, hk_eq, h2, h1m, h1r]
        by_cases hk1 : k + 1 = 2 ^ n
        · have hpR : approxPlateauRight a b n k = approxSubLeft a b n (k + 1) := by
            simp [approxPlateauRight, hk1]
          rw [isAffineOn_iff]
          refine ⟨0, approxSubInf f a b n k, fun x hx ↦ ?_⟩
          have hx1 := hx.1
          have hx2 := hx.2
          have hx_eq : x = approxPlateauRight a b n k := by linarith
          have hxk : x ∈ Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1)) :=
            ⟨(hord1.trans hord2.le).trans hx1, hx2⟩
          rw [approxPiecewiseLinear_eq_approxPiece_of_mem_Icc f hab hn hk hxk, hx_eq]
          simp only [approxPiece, ite_eq_right (not_lt_of_ge hord2.le), ite_eq_left (le_refl _)]
          ring
        · by_cases hinf : approxSubInf f a b n (k + 1) < approxSubInf f a b n k
          · have haff := isAffineOn_affineInterp
              (approxSubLeft a b n (k + 1) - approxEps a b n) (approxSubInf f a b n k)
              (approxSubLeft a b n (k + 1)) (approxSubInf f a b n (k + 1))
              (Icc (approxPlateauRight a b n k) (approxSubLeft a b n (k + 1)))
            rw [isAffineOn_iff] at haff ⊢
            obtain ⟨m, c, hmc⟩ := haff
            refine ⟨m, c, fun x hx ↦ ?_⟩
            have hx1 := hx.1
            have hx2 := hx.2
            have hxk : x ∈ Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1)) :=
              ⟨(hord1.trans hord2.le).trans hx1, hx2⟩
            rw [approxPiecewiseLinear_eq_approxPiece_of_mem_Icc f hab hn hk hxk]
            rcases hx1.eq_or_lt with rfl | hgt
            · have hpR : approxPlateauRight a b n k =
                  approxSubLeft a b n (k + 1) - approxEps a b n := by
                simp [approxPlateauRight, hk1]
              have h1 : approxPiece f a b n k (approxPlateauRight a b n k) =
                  approxSubInf f a b n k := by
                simp only [approxPiece, ite_eq_right (not_lt_of_ge hord2.le),
                  ite_eq_left (le_refl _)]
              have h2 := hmc (approxPlateauRight a b n k) ⟨le_rfl, hord3⟩
              rw [← hpR, affineInterp_left] at h2
              exact h1.trans h2
            · have hnot1 : ¬ x < approxPlateauLeft a b n k := not_lt_of_ge (hord2.le.trans hgt.le)
              have hnot2 : ¬ x ≤ approxPlateauRight a b n k := not_le_of_gt hgt
              simp only [approxPiece, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left hinf]
              exact hmc x hx
          · rw [isAffineOn_iff]
            refine ⟨0, approxSubInf f a b n k, fun x hx ↦ ?_⟩
            have hx1 := hx.1
            have hx2 := hx.2
            have hxk : x ∈ Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1)) :=
              ⟨(hord1.trans hord2.le).trans hx1, hx2⟩
            rw [approxPiecewiseLinear_eq_approxPiece_of_mem_Icc f hab hn hk hxk]
            rcases hx1.eq_or_lt with rfl | hgt
            · simp only [approxPiece, ite_eq_right (not_lt_of_ge hord2.le), ite_eq_left (le_refl _)]
              ring
            · have hnot1 : ¬ x < approxPlateauLeft a b n k := not_lt_of_ge (hord2.le.trans hgt.le)
              have hnot2 : ¬ x ≤ approxPlateauRight a b n k := not_le_of_gt hgt
              simp only [approxPiece, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hinf]
              ring

/-- **Approximation Lemma, item 3**: if `f ≥ 0` on `[a, b]` and `f` is continuous
within `[a, b]` at `p ∈ [a, b]` (covering interior points `p ∈ (a, b)` as well as endpoints `p = a`
and `p = b`), then `approxPiecewiseLinear f a b n p → f p` as `n → ∞`. -/
theorem tendsto_approxPiecewiseLinear_of_continuousWithinAt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) {p : ℝ} (hp : p ∈ Icc a b)
    (hcont : ContinuousWithinAt f (Icc a b) p) :
    Tendsto (fun n ↦ approxPiecewiseLinear f a b n p) atTop (𝓝 (f p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (b - a)) / δ)
  refine ⟨max 3 N₀, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left 3 N₀).trans hn
  have hnN : N₀ ≤ n := (le_max_right 3 N₀).trans hn
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2pow_ge : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hstep_lt : approxStepLen a b n < δ / 2 := by
    unfold approxStepLen
    have hlt1 : (b - a) / ((2 : ℝ) ^ n) ≤ (b - a) / (n : ℝ) :=
      div_le_div_of_nonneg_left hba.le hn_pos h2pow_ge
    have hlt2 : (b - a) / (n : ℝ) < δ / 2 := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : 2 * (b - a) < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
      have h2 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
      nlinarith
    linarith
  have hstep : 0 < approxStepLen a b n := approxStepLen_pos hab n
  let k := min (2 ^ n - 1) ⌊(p - a) / approxStepLen a b n⌋₊
  have hk : k < 2 ^ n :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (by positivity) one_pos)
  have hpk : p ∈ Icc (approxSubLeft a b n k) (approxSubLeft a b n (k + 1)) := by
    refine ⟨?_, ?_⟩
    · have hle_fl : k ≤ ⌊(p - a) / approxStepLen a b n⌋₊ := Nat.min_le_right _ _
      have hle_r : (k : ℝ) ≤ (p - a) / approxStepLen a b n :=
        (Nat.le_floor_iff (div_nonneg (sub_nonneg.mpr hp.1) hstep.le)).mp hle_fl
      rw [le_div_iff₀ hstep] at hle_r
      unfold approxSubLeft
      linarith
    · by_cases hcap : 2 ^ n - 1 ≤ ⌊(p - a) / approxStepLen a b n⌋₊
      · have hk_eq : k + 1 = 2 ^ n := by
          have : k = 2 ^ n - 1 := Nat.min_eq_left hcap
          omega
        rw [hk_eq, approxSubLeft_two_pow]
        exact hp.2
      · push Not at hcap
        have hk_eq : k = ⌊(p - a) / approxStepLen a b n⌋₊ := Nat.min_eq_right hcap.le
        have hlt_r : (p - a) / approxStepLen a b n < (k + 1 : ℕ) := by
          rw [hk_eq, Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one ((p - a) / approxStepLen a b n)
        rw [div_lt_iff₀ hstep] at hlt_r
        unfold approxSubLeft
        push_cast at hlt_r ⊢
        linarith
  have hinf_close : ∀ j < 2 ^ n,
      Icc (approxSubLeft a b n j) (approxSubLeft a b n (j + 1)) ⊆
        Icc (p - 2 * approxStepLen a b n) (p + 2 * approxStepLen a b n) →
      f p - ε / 2 ≤ approxSubInf f a b n j ∧ approxSubInf f a b n j ≤ f p + ε / 2 := by
    intro j hj hsub_ball
    have hsub_ab : Icc (approxSubLeft a b n j) (approxSubLeft a b n (j + 1)) ⊆ Icc a b :=
      Icc_subset_Icc
        ((approxSubLeft_zero a b n).symm.trans_le (approxSubLeft_mono hab n (Nat.zero_le j)))
        ((approxSubLeft_mono hab n (Nat.succ_le_of_lt hj)).trans_eq (approxSubLeft_two_pow a b n))
    have hle_j : approxSubLeft a b n j ≤ approxSubLeft a b n (j + 1) :=
      approxSubLeft_mono hab n (Nat.le_succ j)
    have hne_j : (f '' Icc (approxSubLeft a b n j) (approxSubLeft a b n (j + 1))).Nonempty :=
      ⟨f (approxSubLeft a b n j), approxSubLeft a b n j, left_mem_Icc.mpr hle_j, rfl⟩
    have hbdd_j : BddBelow (f '' Icc (approxSubLeft a b n j) (approxSubLeft a b n (j + 1))) :=
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hf0 x (hsub_ab hx)⟩
    refine ⟨le_csInf hne_j ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx_ball := hsub_ball hx
      have hdist : dist x p < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx_ball.1], by linarith [hx_ball.2]⟩
      have hfx := hδ (hsub_ab hx) hdist
      rw [Real.dist_eq, abs_lt] at hfx
      linarith [hfx.1]
    · refine (csInf_le hbdd_j ⟨approxSubLeft a b n j, left_mem_Icc.mpr hle_j, rfl⟩).trans ?_
      have hx_ball := hsub_ball (left_mem_Icc.mpr hle_j)
      have hdist : dist (approxSubLeft a b n j) p < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx_ball.1], by linarith [hx_ball.2]⟩
      have hfx := hδ (hsub_ab (left_mem_Icc.mpr hle_j)) hdist
      rw [Real.dist_eq, abs_lt] at hfx
      linarith [hfx.2]
  have hsub_nbr : ∀ j, k - 1 ≤ j → j ≤ k + 1 →
      Icc (approxSubLeft a b n j) (approxSubLeft a b n (j + 1)) ⊆
        Icc (p - 2 * approxStepLen a b n) (p + 2 * approxStepLen a b n) := by
    intro j hj1 hj2 x hx
    have h1 : approxSubLeft a b n k - approxStepLen a b n ≤ approxSubLeft a b n j := by
      have hk_le : k ≤ j + 1 := by omega
      have hdiff : (k : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hk_le
      unfold approxSubLeft
      nlinarith
    have h2 : approxSubLeft a b n (j + 1) ≤ approxSubLeft a b n (k + 1) + approxStepLen a b n := by
      have hdiff : (j + 1 : ℕ) ≤ (k + 1) + 1 := by omega
      have hdiff' : ((j + 1 : ℕ) : ℝ) ≤ (k + 1 : ℕ) + 1 := by exact_mod_cast hdiff
      unfold approxSubLeft
      nlinarith
    exact ⟨by linarith [hx.1, hpk.2, approxSubLeft_succ a b n k],
           by linarith [hx.2, hpk.1, approxSubLeft_succ a b n k]⟩
  have hmk := hinf_close k hk (hsub_nbr k (Nat.sub_le k 1) (Nat.le_succ k))
  have hval : f p - ε / 2 ≤ approxPiece f a b n k p ∧
      approxPiece f a b n k p ≤ f p + ε / 2 := by
    unfold approxPiece
    split_ifs with hlt hinf1 hle hinf2
    · have hk0 : k ≠ 0 := fun h0 ↦ by
        have : approxPlateauLeft a b n k = approxSubLeft a b n k := by simp [approxPlateauLeft, h0]
        linarith [hpk.1]
      have hm_prev := hinf_close (k - 1) (by omega)
        (hsub_nbr (k - 1) le_rfl (by omega))
      have heps : 0 < approxEps a b n := approxEps_pos hab hn3
      have hpl : approxPlateauLeft a b n k = approxSubLeft a b n k + approxEps a b n := by
        simp [approxPlateauLeft, hk0]
      have hmem : p ∈ Icc (approxSubLeft a b n k) (approxSubLeft a b n k + approxEps a b n) :=
        ⟨hpk.1, by linarith⟩
      have hlo := min_le_affineInterp (y₁ := approxSubInf f a b n (k - 1))
        (y₂ := approxSubInf f a b n k) (by linarith) hmem
      have hhi := affineInterp_le_max (y₁ := approxSubInf f a b n (k - 1))
        (y₂ := approxSubInf f a b n k) (by linarith) hmem
      rw [min_eq_left hinf1.le] at hlo
      rw [max_eq_right hinf1.le] at hhi
      exact ⟨hm_prev.1.trans hlo, hhi.trans hmk.2⟩
    · exact hmk
    · exact hmk
    · have hk1 : k + 1 < 2 ^ n := by
        by_contra hge
        have heq : k + 1 = 2 ^ n := by omega
        have : approxPlateauRight a b n k = approxSubLeft a b n (k + 1) := by
          simp [approxPlateauRight, heq]
        linarith [hpk.2]
      have hm_next := hinf_close (k + 1) hk1 (hsub_nbr (k + 1) (by omega) le_rfl)
      have heps : 0 < approxEps a b n := approxEps_pos hab hn3
      have hpr : approxPlateauRight a b n k = approxSubLeft a b n (k + 1) - approxEps a b n := by
        simp [approxPlateauRight, hk1.ne]
      have hmem : p ∈ Icc (approxSubLeft a b n (k + 1) - approxEps a b n)
          (approxSubLeft a b n (k + 1)) := ⟨by linarith, hpk.2⟩
      have hlo := min_le_affineInterp (y₁ := approxSubInf f a b n k)
        (y₂ := approxSubInf f a b n (k + 1)) (by linarith) hmem
      have hhi := affineInterp_le_max (y₁ := approxSubInf f a b n k)
        (y₂ := approxSubInf f a b n (k + 1)) (by linarith) hmem
      rw [min_eq_right hinf2.le] at hlo
      rw [max_eq_left hinf2.le] at hhi
      exact ⟨hm_next.1.trans hlo, hhi.trans hmk.2⟩
    · exact hmk
  rw [approxPiecewiseLinear_eq_approxPiece_of_mem_Icc f hab hn3 hk hpk, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hval.1], by linarith [hval.2]⟩

/-- **Approximation Lemma, item 3 (`\label{L1}`, interior continuity form)**: if `f ≥ 0` on
`[a, b]` and `f` is continuous at `p ∈ [a, b]`, then `approxPiecewiseLinear f a b n p → f p`. -/
theorem tendsto_approxPiecewiseLinear_of_continuousAt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) {p : ℝ} (hp : p ∈ Icc a b) (hcont : ContinuousAt f p) :
    Tendsto (fun n ↦ approxPiecewiseLinear f a b n p) atTop (𝓝 (f p)) :=
  tendsto_approxPiecewiseLinear_of_continuousWithinAt hab hf0 hp hcont.continuousWithinAt

/-- Clamped partition of `[c, d] ⊆ [a, b]` induced by the `2^n` equal subintervals of `[a, b]`
(corresponding to `𝒫_n` in Section 3, line 253). -/
noncomputable def clampedApproxPartition (a b c d : ℝ) (n : ℕ) (i : Fin (2 ^ n + 1)) : ℝ :=
  min d (max c (approxSubLeft a b n i.1))

private lemma monotone_clampedApproxPartition {a b c d : ℝ} (hab : a < b) (n : ℕ) :
    Monotone (clampedApproxPartition a b c d n) := by
  intro i j hij
  unfold clampedApproxPartition
  exact min_le_min le_rfl (max_le_max le_rfl (approxSubLeft_mono hab n (Fin.val_le_of_le hij)))

private lemma clampedApproxPartition_zero {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (n : ℕ) :
    clampedApproxPartition a b c d n 0 = c := by
  simp [clampedApproxPartition, approxSubLeft_zero, max_eq_left hac, min_eq_right hcd]

private lemma clampedApproxPartition_last {a b c d : ℝ} (hcd : c ≤ d) (hdb : d ≤ b) (n : ℕ) :
    clampedApproxPartition a b c d n (Fin.last (2 ^ n)) = d := by
  simp [clampedApproxPartition, approxSubLeft_two_pow, max_eq_right (hcd.trans hdb),
    min_eq_left hdb]

private lemma partitionNorm_clampedApproxPartition_le {a b c d : ℝ} (hab : a < b) (n : ℕ) :
    partitionNorm (Nat.one_le_two_pow (n := n)) (clampedApproxPartition a b c d n) ≤
      approxStepLen a b n := by
  rw [partitionNorm_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hle : approxSubLeft a b n i.castSucc.1 ≤ approxSubLeft a b n i.succ.1 :=
    approxSubLeft_mono hab n i.castSucc_le_succ
  have hdiff : approxSubLeft a b n i.succ.1 - approxSubLeft a b n i.castSucc.1 =
      approxStepLen a b n := by
    simp [approxSubLeft_succ]
  unfold clampedApproxPartition
  have hmax : max c (approxSubLeft a b n i.succ.1) - max c (approxSubLeft a b n i.castSucc.1) ≤
      approxSubLeft a b n i.succ.1 - approxSubLeft a b n i.castSucc.1 := by
    rcases le_total c (approxSubLeft a b n i.castSucc.1) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (h1.trans hle)]
    · rw [max_eq_left h1]
      rcases le_total c (approxSubLeft a b n i.succ.1) with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2, sub_self]; linarith
  have hmin : min d (max c (approxSubLeft a b n i.succ.1)) -
      min d (max c (approxSubLeft a b n i.castSucc.1)) ≤
      max c (approxSubLeft a b n i.succ.1) - max c (approxSubLeft a b n i.castSucc.1) := by
    have hm_le : max c (approxSubLeft a b n i.castSucc.1) ≤
        max c (approxSubLeft a b n i.succ.1) := max_le_max le_rfl hle
    rcases le_total d (max c (approxSubLeft a b n i.castSucc.1)) with h1 | h1
    · rw [min_eq_left h1, min_eq_left (h1.trans hm_le), sub_self]; linarith
    · rw [min_eq_right h1]
      rcases le_total d (max c (approxSubLeft a b n i.succ.1)) with h2 | h2
      · rw [min_eq_left h2]; linarith
      · rw [min_eq_right h2]
  linarith

/-- **Equation `(3)` in Section 3 (uniform-bound form on `[c, d] ⊆ [a, b]`)**: for `n ≥ 3`,
if `0 ≤ f` on `[a, b]` and `f ≤ M` on `[c, d]` (`a ≤ c ≤ d ≤ b`), then the lower Darboux sum of `f`
for `clampedApproxPartition a b c d n` and the integral of `approxPiecewiseLinear f a b n` on
`[c, d]` satisfy `0 ≤ s(f, 𝒫_n) - ∫_c^d f_n ≤ 4 * M * (b - a) / n`. -/
theorem lowerDarbouxSum_sub_integral_approxPiecewiseLinear_le {f : ℝ → ℝ} {a b c d M : ℝ}
    (hab : a < b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hM : ∀ x ∈ Icc c d, f x ≤ M)
    {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ lowerDarbouxSum f (clampedApproxPartition a b c d n) -
      ∫ x in c..d, approxPiecewiseLinear f a b n x ∧
    lowerDarbouxSum f (clampedApproxPartition a b c d n) -
      ∫ x in c..d, approxPiecewiseLinear f a b n x ≤
      (4 * M * (b - a)) / (n : ℝ) := by
  let pts := clampedApproxPartition a b c d n
  let fn := approxPiecewiseLinear f a b n
  have hfn_cont : ContinuousOn fn (Icc c d) :=
    (continuousOn_approxPiecewiseLinear f hab n).mono (Icc_subset_Icc hac hdb)
  have hfn_int : IntervalIntegrable fn volume c d :=
    hfn_cont.intervalIntegrable_of_Icc hcd
  have h0_eq : pts 0 = c := clampedApproxPartition_zero (b := b) hac hcd n
  have hl_eq : pts (Fin.last (2 ^ n)) = d := clampedApproxPartition_last (a := a) hcd hdb n
  have htel : ∀ (m : ℕ) (hm : m ≤ 2 ^ n),
      ∑ i : Fin m, ∫ x in pts ⟨i.1, by omega⟩..pts ⟨i.1 + 1, by omega⟩, fn x =
        ∫ x in pts 0..pts ⟨m, Nat.lt_succ_of_le hm⟩, fn x := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      refine (congr_arg₂ (· + ·) (ih (Nat.le_of_succ_le hm)) rfl).trans ?_
      have hsub_uIcc : ∀ (k : ℕ) (hk : k ≤ 2 ^ n),
          uIcc (pts 0) (pts ⟨k, Nat.lt_succ_of_le hk⟩) ⊆ uIcc c d := by
        intro k hk
        rw [uIcc_of_le hcd]
        exact uIcc_subset_Icc
          ⟨h0_eq ▸ le_rfl, hl_eq ▸ monotone_clampedApproxPartition hab n (Fin.le_last _)⟩
          ⟨h0_eq ▸ monotone_clampedApproxPartition hab n (Fin.zero_le _),
           hl_eq ▸ monotone_clampedApproxPartition hab n (Fin.le_last _)⟩
      exact intervalIntegral.integral_add_adjacent_intervals
        (hfn_int.mono_set (hsub_uIcc m (Nat.le_of_succ_le hm)))
        (hfn_int.mono_set (uIcc_subset_uIcc
          (hsub_uIcc m (Nat.le_of_succ_le hm) right_mem_uIcc)
          (hsub_uIcc (m + 1) hm right_mem_uIcc)))
  have hsum_fn : ∑ i : Fin (2 ^ n), ∫ x in pts i.castSucc..pts i.succ, fn x =
      ∫ x in c..d, fn x := by
    have hsum_fn' : ∑ i : Fin (2 ^ n), ∫ x in pts i.castSucc..pts i.succ, fn x =
        ∫ x in pts 0..pts (Fin.last (2 ^ n)), fn x := htel (2 ^ n) le_rfl
    rwa [h0_eq, hl_eq] at hsum_fn'
  have hM0 : 0 ≤ M := by
    linarith [hf0 c ⟨hac, hcd.trans hdb⟩, hM c (left_mem_Icc.mpr hcd)]
  have hterm : ∀ i : Fin (2 ^ n),
      0 ≤ sInf (f '' Icc (pts i.castSucc) (pts i.succ)) * (pts i.succ - pts i.castSucc) -
        ∫ x in pts i.castSucc..pts i.succ, fn x ∧
      sInf (f '' Icc (pts i.castSucc) (pts i.succ)) * (pts i.succ - pts i.castSucc) -
        ∫ x in pts i.castSucc..pts i.succ, fn x ≤
        2 * M * approxEps a b n +
          (if approxSubLeft a b n i.1 < c ∧ c < approxSubLeft a b n (i.1 + 1) then
            M * approxStepLen a b n else 0) +
          (if approxSubLeft a b n i.1 < d ∧ d < approxSubLeft a b n (i.1 + 1) then
            M * approxStepLen a b n else 0) := by
    intro i
    have heps : 0 < approxEps a b n := approxEps_pos hab hn
    have hstep : 0 < approxStepLen a b n := approxStepLen_pos hab n
    have hle_pts : pts i.castSucc ≤ pts i.succ :=
      monotone_clampedApproxPartition hab n i.castSucc_le_succ
    rcases hle_pts.eq_or_lt with heq | hlt
    · have hb1 : 0 ≤ if approxSubLeft a b n i.1 < c ∧ c < approxSubLeft a b n (i.1 + 1) then
          M * approxStepLen a b n else 0 := by split_ifs <;> positivity
      have hb2 : 0 ≤ if approxSubLeft a b n i.1 < d ∧ d < approxSubLeft a b n (i.1 + 1) then
          M * approxStepLen a b n else 0 := by split_ifs <;> positivity
      simp only [heq, sub_self, mul_zero, intervalIntegral.integral_same, le_refl, true_and]
      linarith [mul_nonneg (mul_nonneg zero_le_two hM0) heps.le]
    · have hc_le_lo : c ≤ pts i.castSucc :=
        h0_eq ▸ monotone_clampedApproxPartition hab n (Fin.zero_le _)
      have hi_le_d : pts i.succ ≤ d :=
        hl_eq ▸ monotone_clampedApproxPartition hab n (Fin.le_last _)
      have hsub_cd : Icc (pts i.castSucc) (pts i.succ) ⊆ Icc c d :=
        Icc_subset_Icc hc_le_lo hi_le_d
      have hpts_lo_def : pts i.castSucc = min d (max c (approxSubLeft a b n i.1)) := rfl
      have hpts_hi_def : pts i.succ = min d (max c (approxSubLeft a b n (i.1 + 1))) := rfl
      have hx_lo : approxSubLeft a b n i.1 ≤ pts i.castSucc := by
        have h1 : pts i.castSucc < d := hlt.trans_le hi_le_d
        have h3 : max c (approxSubLeft a b n i.1) ≤ d := by
          by_contra hgt; push Not at hgt
          have : pts i.castSucc = d := by rw [hpts_lo_def, min_eq_left hgt.le]
          linarith
        rw [hpts_lo_def, min_eq_right h3]
        exact le_max_right _ _
      have hx_hi : pts i.succ ≤ approxSubLeft a b n (i.1 + 1) := by
        have h1 : c < pts i.succ := hc_le_lo.trans_lt hlt
        have h2 : max c (approxSubLeft a b n (i.1 + 1)) = approxSubLeft a b n (i.1 + 1) := by
          apply max_eq_right
          by_contra hlt'; push Not at hlt'
          have : pts i.succ = c := by rw [hpts_hi_def, max_eq_left hlt'.le, min_eq_right hcd]
          linarith
        rw [hpts_hi_def]
        exact (min_le_right _ _).trans_eq h2
      have hsub_Ik : Icc (pts i.castSucc) (pts i.succ) ⊆
          Icc (approxSubLeft a b n i.1) (approxSubLeft a b n (i.1 + 1)) :=
        Icc_subset_Icc hx_lo hx_hi
      have hbdd_pts : BddBelow (f '' Icc (pts i.castSucc) (pts i.succ)) :=
        ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hf0 x (Icc_subset_Icc hac hdb (hsub_cd hx))⟩
      have hne_pts : (f '' Icc (pts i.castSucc) (pts i.succ)).Nonempty :=
        ⟨f (pts i.castSucc), pts i.castSucc, left_mem_Icc.mpr hlt.le, rfl⟩
      have hm_le_inf : approxSubInf f a b n i.1 ≤
          sInf (f '' Icc (pts i.castSucc) (pts i.succ)) := by
        refine le_csInf hne_pts ?_
        rintro _ ⟨x, hx, rfl⟩
        exact (approxSubInf_bounds hab hf0 n i.2).2 x (hsub_Ik hx)
      have hinf_le_M : sInf (f '' Icc (pts i.castSucc) (pts i.succ)) ≤ M :=
        (csInf_le hbdd_pts ⟨pts i.castSucc, left_mem_Icc.mpr hlt.le, rfl⟩).trans
          (hM (pts i.castSucc) (hsub_cd (left_mem_Icc.mpr hlt.le)))
      have hfn_le_m : ∀ x ∈ Icc (pts i.castSucc) (pts i.succ),
          fn x ≤ approxSubInf f a b n i.1 := by
        intro x hx
        dsimp only [fn]
        rw [approxPiecewiseLinear_eq_approxPiece_of_mem_Icc f hab hn i.2 (hsub_Ik hx)]
        exact (approxPiece_bounds hab hf0 hn i.2 (hsub_Ik hx)).2
      have hfn_nn : ∀ x ∈ Icc (pts i.castSucc) (pts i.succ), 0 ≤ fn x := fun x hx ↦
        approxPiecewiseLinear_nonneg hab hf0 n (Icc_subset_Icc hac hdb (hsub_cd hx))
      have hint_sub : IntervalIntegrable fn volume (pts i.castSucc) (pts i.succ) :=
        hfn_int.mono_set (uIcc_subset_uIcc (uIcc_of_le hcd ▸ hsub_cd (left_mem_Icc.mpr hlt.le))
          (uIcc_of_le hcd ▸ hsub_cd (right_mem_Icc.mpr hlt.le)))
      have hlow : 0 ≤ sInf (f '' Icc (pts i.castSucc) (pts i.succ)) *
          (pts i.succ - pts i.castSucc) - ∫ x in pts i.castSucc..pts i.succ, fn x := by
        have hint_le : ∫ x in pts i.castSucc..pts i.succ, fn x ≤
            ∫ _ in pts i.castSucc..pts i.succ,
              sInf (f '' Icc (pts i.castSucc) (pts i.succ)) :=
          intervalIntegral.integral_mono_on hlt.le hint_sub intervalIntegrable_const
            fun x hx ↦ (hfn_le_m x hx).trans hm_le_inf
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hint_le
        linarith
      refine ⟨hlow, ?_⟩
      by_cases hc_split : approxSubLeft a b n i.1 < c
      · have hc_hi : c < approxSubLeft a b n (i.1 + 1) := by
          by_contra hle_c; push Not at hle_c
          have : pts i.castSucc = c := by
            rw [hpts_lo_def, max_eq_left hc_split.le, min_eq_right hcd]
          have : pts i.succ = c := by rw [hpts_hi_def, max_eq_left hle_c, min_eq_right hcd]
          linarith
        have hlen_le : pts i.succ - pts i.castSucc ≤ approxStepLen a b n := by
          have := approxSubLeft_succ a b n i.1
          linarith
        have hint_nn : 0 ≤ ∫ x in pts i.castSucc..pts i.succ, fn x :=
          intervalIntegral.integral_nonneg hlt.le fun x hx ↦ hfn_nn x hx
        have hterm_le : sInf (f '' Icc (pts i.castSucc) (pts i.succ)) *
            (pts i.succ - pts i.castSucc) - ∫ x in pts i.castSucc..pts i.succ, fn x ≤
            M * approxStepLen a b n := by
          nlinarith [sub_pos.mpr hlt]
        have hb1 : (if approxSubLeft a b n i.1 < c ∧ c < approxSubLeft a b n (i.1 + 1) then
            M * approxStepLen a b n else 0) = M * approxStepLen a b n := by
          split_ifs with h_in
          · rfl
          · exact absurd ⟨hc_split, hc_hi⟩ h_in
        have hb2 : 0 ≤ if approxSubLeft a b n i.1 < d ∧ d < approxSubLeft a b n (i.1 + 1) then
            M * approxStepLen a b n else 0 := by split_ifs <;> positivity
        linarith [mul_nonneg (mul_nonneg zero_le_two hM0) heps.le]
      · push Not at hc_split
        by_cases hd_split : d < approxSubLeft a b n (i.1 + 1)
        · have hd_lo : approxSubLeft a b n i.1 < d := by
            by_contra hle_d; push Not at hle_d
            have : pts i.castSucc = d := by
              rw [hpts_lo_def, max_eq_right (hcd.trans hle_d), min_eq_left hle_d]
            have : pts i.succ = d := by
              rw [hpts_hi_def, max_eq_right (hcd.trans hd_split.le), min_eq_left hd_split.le]
            linarith
          have hlen_le : pts i.succ - pts i.castSucc ≤ approxStepLen a b n := by
            have := approxSubLeft_succ a b n i.1
            linarith
          have hint_nn : 0 ≤ ∫ x in pts i.castSucc..pts i.succ, fn x :=
            intervalIntegral.integral_nonneg hlt.le fun x hx ↦ hfn_nn x hx
          have hterm_le : sInf (f '' Icc (pts i.castSucc) (pts i.succ)) *
              (pts i.succ - pts i.castSucc) - ∫ x in pts i.castSucc..pts i.succ, fn x ≤
              M * approxStepLen a b n := by
            nlinarith [sub_pos.mpr hlt]
          have hb1 : 0 ≤ if approxSubLeft a b n i.1 < c ∧ c < approxSubLeft a b n (i.1 + 1) then
              M * approxStepLen a b n else 0 := by split_ifs <;> positivity
          have hb2 : (if approxSubLeft a b n i.1 < d ∧ d < approxSubLeft a b n (i.1 + 1) then
              M * approxStepLen a b n else 0) = M * approxStepLen a b n := by
            split_ifs with h_in
            · rfl
            · exact absurd ⟨hd_lo, hd_split⟩ h_in
          linarith [mul_nonneg (mul_nonneg zero_le_two hM0) heps.le]
        · push Not at hd_split
          have hpts_lo_eq : pts i.castSucc = approxSubLeft a b n i.1 := by
            rw [hpts_lo_def, max_eq_right hc_split, min_eq_right (hd_split.trans'
              (approxSubLeft_mono hab n (Nat.le_succ i.1)))]
          have hpts_hi_eq : pts i.succ = approxSubLeft a b n (i.1 + 1) := by
            rw [hpts_hi_def, max_eq_right (hc_split.trans
              (approxSubLeft_mono hab n (Nat.le_succ i.1))), min_eq_right hd_split]
          let pL := approxPlateauLeft a b n i.1
          let pR := approxPlateauRight a b n i.1
          have hord := approxPlateau_order hab hn i.1
          let m_loc := sInf (f '' Icc (pts i.castSucc) (pts i.succ))
          have hm_loc_eq : m_loc = approxSubInf f a b n i.1 := by
            dsimp only [m_loc, approxSubInf]
            rw [hpts_lo_eq, hpts_hi_eq]
          have hfn_eq_m : ∀ x ∈ Icc (pts i.castSucc) (pts i.succ),
              x ∈ Icc pL pR → fn x = approxSubInf f a b n i.1 := by
            intro x hx hxP
            dsimp only [fn]
            rw [approxPiecewiseLinear_eq_approxPiece_of_mem_Icc f hab hn i.2 (hsub_Ik hx)]
            unfold approxPiece
            split_ifs <;> first | rfl | linarith [hxP.1, hxP.2]
          let g_up : ℝ → ℝ := fun x ↦
            if x < pL ∨ pR < x then M else 0
          have hdiff_le : ∀ x ∈ Icc (pts i.castSucc) (pts i.succ),
              m_loc - fn x ≤ g_up x := by
            intro x hx
            dsimp only [g_up]
            split_ifs with hout
            · have := hfn_nn x hx
              linarith
            · push Not at hout
              rw [hfn_eq_m x hx hout, hm_loc_eq, sub_self]
          have hg_int : IntervalIntegrable g_up volume (pts i.castSucc) (pts i.succ) := by
            have hg_eq : g_up =
                (Iio pL ∪ Ioi pR).indicator (fun _ ↦ M) := by
              ext x
              simp only [g_up, indicator, mem_union, mem_Iio, mem_Ioi]
            rw [hg_eq]
            exact ⟨intervalIntegrable_const.1.indicator (measurableSet_Iio.union measurableSet_Ioi),
              intervalIntegrable_const.2.indicator (measurableSet_Iio.union measurableSet_Ioi)⟩
          have hint_diff : ∫ x in pts i.castSucc..pts i.succ, (m_loc - fn x) ≤
              ∫ x in pts i.castSucc..pts i.succ, g_up x :=
            intervalIntegral.integral_mono_on hlt.le
              (intervalIntegrable_const.sub hint_sub) hg_int hdiff_le
          have hlhs_eq : ∫ x in pts i.castSucc..pts i.succ, (m_loc - fn x) =
              m_loc * (pts i.succ - pts i.castSucc) - ∫ x in pts i.castSucc..pts i.succ, fn x := by
            rw [intervalIntegral.integral_sub intervalIntegrable_const hint_sub,
              intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          have hrhs_le : ∫ x in pts i.castSucc..pts i.succ, g_up x ≤ 2 * M * approxEps a b n := by
            have hg_eq : g_up = (Iio pL ∪ Ioi pR).indicator (fun _ ↦ M) := by
              ext x; simp only [g_up, indicator, mem_union, mem_Iio, mem_Ioi]
            rw [hg_eq, intervalIntegral.integral_of_le hlt.le,
              integral_indicator (measurableSet_Iio.union measurableSet_Ioi),
              setIntegral_const, smul_eq_mul, mul_comm, measureReal_def,
              Measure.restrict_apply (measurableSet_Iio.union measurableSet_Ioi)]
            have hsub_union : (Iio pL ∪ Ioi pR) ∩ Ioc (pts i.castSucc) (pts i.succ) ⊆
                Icc (approxSubLeft a b n i.1) pL ∪ Icc pR (approxSubLeft a b n (i.1 + 1)) := by
              rintro x ⟨hx2, hx1⟩
              have hxk := hsub_Ik (Ioc_subset_Icc_self hx1)
              rcases hx2 with h2 | h2
              · exact Or.inl ⟨hxk.1, h2.le⟩
              · exact Or.inr ⟨h2.le, hxk.2⟩
            have hlenL : pL - approxSubLeft a b n i.1 ≤ approxEps a b n := by
              dsimp only [pL, approxPlateauLeft]
              split_ifs <;> linarith
            have hlenR : approxSubLeft a b n (i.1 + 1) - pR ≤ approxEps a b n := by
              dsimp only [pR, approxPlateauRight]
              split_ifs <;> linarith
            have hfin : volume (Icc (approxSubLeft a b n i.1) pL) +
                volume (Icc pR (approxSubLeft a b n (i.1 + 1))) ≠ ⊤ :=
              ENNReal.add_ne_top.mpr ⟨measure_Icc_lt_top.ne, measure_Icc_lt_top.ne⟩
            have hvol_le : (volume ((Iio pL ∪ Ioi pR) ∩ Ioc (pts i.castSucc) (pts i.succ))).toReal ≤
                2 * approxEps a b n := by
              calc (volume ((Iio pL ∪ Ioi pR) ∩ Ioc (pts i.castSucc) (pts i.succ))).toReal
                  ≤ (volume (Icc (approxSubLeft a b n i.1) pL) +
                      volume (Icc pR (approxSubLeft a b n (i.1 + 1)))).toReal :=
                    ENNReal.toReal_mono hfin
                      ((measure_mono hsub_union).trans (measure_union_le _ _))
                _ = (pL - approxSubLeft a b n i.1) + (approxSubLeft a b n (i.1 + 1) - pR) := by
                    rw [ENNReal.toReal_add measure_Icc_lt_top.ne measure_Icc_lt_top.ne,
                      Real.volume_Icc, Real.volume_Icc,
                      ENNReal.toReal_ofReal (sub_nonneg.mpr hord.1),
                      ENNReal.toReal_ofReal (sub_nonneg.mpr hord.2.2)]
                _ ≤ 2 * approxEps a b n := by linarith
            nlinarith
          have hb1 : 0 ≤ if approxSubLeft a b n i.1 < c ∧ c < approxSubLeft a b n (i.1 + 1) then
              M * approxStepLen a b n else 0 := by split_ifs <;> positivity
          have hb2 : 0 ≤ if approxSubLeft a b n i.1 < d ∧ d < approxSubLeft a b n (i.1 + 1) then
              M * approxStepLen a b n else 0 := by split_ifs <;> positivity
          linarith
  have hsum_bd : ∀ z : ℝ,
      (∑ i : Fin (2 ^ n),
        if approxSubLeft a b n i.1 < z ∧ z < approxSubLeft a b n (i.1 + 1) then
          M * approxStepLen a b n else 0) ≤ M * approxStepLen a b n := by
    intro z
    let s := Finset.univ.filter fun i : Fin (2 ^ n) ↦
      approxSubLeft a b n i.1 < z ∧ z < approxSubLeft a b n (i.1 + 1)
    have hsubsing : (s : Set (Fin (2 ^ n))).Subsingleton := by
      intro i hi j hj
      simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hle : approxSubLeft a b n (i.1 + 1) ≤ approxSubLeft a b n j.1 :=
          approxSubLeft_mono hab n (Nat.succ_le_of_lt hlt)
        linarith [hi.2, hj.1]
      · exact Fin.ext heq
      · have hle : approxSubLeft a b n (j.1 + 1) ≤ approxSubLeft a b n i.1 :=
          approxSubLeft_mono hab n (Nat.succ_le_of_lt hgt)
        linarith [hj.2, hi.1]
    have hcard : s.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ hsubsing hi hj
    calc (∑ i : Fin (2 ^ n),
            if approxSubLeft a b n i.1 < z ∧ z < approxSubLeft a b n (i.1 + 1) then
              M * approxStepLen a b n else 0)
        = ∑ i ∈ s, (M * approxStepLen a b n) := by
          rw [← Finset.sum_filter]
      _ = (s.card : ℝ) * (M * approxStepLen a b n) := by
          simp
      _ ≤ 1 * (M * approxStepLen a b n) := by
          have hc : (s.card : ℝ) ≤ 1 := by exact_mod_cast hcard
          have hpos : 0 ≤ M * approxStepLen a b n :=
            mul_nonneg hM0 (approxStepLen_pos hab n).le
          nlinarith
      _ = M * approxStepLen a b n := one_mul _
  rw [lowerDarbouxSum_def, ← hsum_fn, ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun i _ ↦ (hterm i).1, ?_⟩
  calc ∑ i : Fin (2 ^ n),
          (sInf (f '' Icc (pts i.castSucc) (pts i.succ)) * (pts i.succ - pts i.castSucc) -
            ∫ x in pts i.castSucc..pts i.succ, fn x)
      ≤ ∑ i : Fin (2 ^ n),
          (2 * M * approxEps a b n +
            (if approxSubLeft a b n i.1 < c ∧ c < approxSubLeft a b n (i.1 + 1) then
              M * approxStepLen a b n else 0) +
            (if approxSubLeft a b n i.1 < d ∧ d < approxSubLeft a b n (i.1 + 1) then
              M * approxStepLen a b n else 0)) :=
        Finset.sum_le_sum fun i _ ↦ (hterm i).2
    _ = ((2 : ℝ) ^ n) * (2 * M * approxEps a b n) +
          (∑ i : Fin (2 ^ n),
            if approxSubLeft a b n i.1 < c ∧ c < approxSubLeft a b n (i.1 + 1) then
              M * approxStepLen a b n else 0) +
          (∑ i : Fin (2 ^ n),
            if approxSubLeft a b n i.1 < d ∧ d < approxSubLeft a b n (i.1 + 1) then
              M * approxStepLen a b n else 0) := by
        simp [Finset.sum_add_distrib]
    _ ≤ ((2 : ℝ) ^ n) * (2 * M * approxEps a b n) + M * approxStepLen a b n +
          M * approxStepLen a b n := by
        linarith [hsum_bd c, hsum_bd d]
    _ ≤ (4 * M * (b - a)) / (n : ℝ) := by
        unfold approxEps approxStepLen
        have hba : 0 < b - a := sub_pos.mpr hab
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
        have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h2pow_ge : (n : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
        have h1 : ((2 : ℝ) ^ n) * (2 * M * ((b - a) / ((n : ℝ) * (2 : ℝ) ^ n))) =
            (2 * M * (b - a)) / (n : ℝ) := by
          field_simp [hn0, h2]
        have h2' : M * ((b - a) / ((2 : ℝ) ^ n)) ≤ (M * (b - a)) / (n : ℝ) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_left (mul_nonneg hM0 hba.le) hn_pos h2pow_ge
        have h4 : (2 * M * (b - a)) / (n : ℝ) + (M * (b - a)) / (n : ℝ) +
            (M * (b - a)) / (n : ℝ) = (4 * M * (b - a)) / (n : ℝ) := by ring
        linarith

/-- **Approximation Lemma, item 4**: if `f ≥ 0` on `[a, b]` and `f` is Riemann
integrable on `[c, d] ⊆ [a, b]` (`a ≤ c ≤ d ≤ b`), then
`∫ x in c..d, |approxPiecewiseLinear f a b n x - f x| → 0` as `n → ∞` (even when `f` is unbounded
outside `[c, d]`). -/
theorem tendsto_integral_abs_approxPiecewiseLinear_sub {f : ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hfcd : IsRiemannIntegrableOn f c d) :
    Tendsto (fun n ↦ ∫ x in c..d, |approxPiecewiseLinear f a b n x - f x|)
      atTop (𝓝 0) := by
  rcases hcd.eq_or_lt with rfl | hlt_cd
  · simp
  · obtain ⟨M, hM0, hM⟩ := hfcd.exists_bound_Icc hlt_cd
    have hM' : ∀ x ∈ Icc c d, f x ≤ M := fun x hx ↦ (le_abs_self _).trans (hM x hx)
    have hdarb : Tendsto (fun n ↦ lowerDarbouxSum f (clampedApproxPartition a b c d n))
        atTop (𝓝 (∫ x in c..d, f x)) := by
      refine tendsto_lowerDarbouxSum_of_isRiemannIntegrableOn hlt_cd hfcd
        (fun n ↦ Nat.one_le_two_pow (n := n))
        (fun n ↦ monotone_clampedApproxPartition hab n)
        (fun n ↦ clampedApproxPartition_zero (b := b) hac hcd n)
        (fun n ↦ clampedApproxPartition_last (a := a) hcd hdb n) ?_
      refine squeeze_zero (fun n ↦ ?_) (fun n ↦ partitionNorm_clampedApproxPartition_le hab n) ?_
      · let i₀ : Fin (2 ^ n) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
        exact le_trans (sub_nonneg.mpr
            (monotone_clampedApproxPartition hab n i₀.castSucc_le_succ))
          (sub_le_partitionNorm _ _ i₀)
      · unfold approxStepLen
        have h2tend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt one_lt_two
        simpa using tendsto_const_nhds.div_atTop h2tend
    have hdiff_tend : Tendsto (fun n ↦
        lowerDarbouxSum f (clampedApproxPartition a b c d n) -
          ∫ x in c..d, approxPiecewiseLinear f a b n x) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4 * M * (b - a)) / ε)
      refine ⟨max 3 N₀, fun n hn ↦ ?_⟩
      have hn3 : 3 ≤ n := (le_max_left 3 N₀).trans hn
      have hnN : N₀ ≤ n := (le_max_right 3 N₀).trans hn
      have hbd := lowerDarbouxSum_sub_integral_approxPiecewiseLinear_le hab hac hcd hdb hf0 hM' hn3
      have hba : 0 < b - a := sub_pos.mpr hab
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlt_eps : (4 * M * (b - a)) / (n : ℝ) < ε := by
        rw [div_lt_iff₀ hn_pos]
        have h1 : 4 * M * (b - a) < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
        have h2 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
        nlinarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hbd.1]
      linarith [hbd.2]
    have hfn_tend : Tendsto (fun n ↦ ∫ x in c..d, approxPiecewiseLinear f a b n x)
        atTop (𝓝 (∫ x in c..d, f x)) := by
      have hsub := hdarb.sub hdiff_tend
      simpa using hsub
    have habs_eq : ∀ n,
        ∫ x in c..d, |approxPiecewiseLinear f a b n x - f x| =
          (∫ x in c..d, f x) - ∫ x in c..d, approxPiecewiseLinear f a b n x := by
      intro n
      have hcongr : EqOn (fun x ↦ |approxPiecewiseLinear f a b n x - f x|)
          (fun x ↦ f x - approxPiecewiseLinear f a b n x) (uIcc c d) := by
        intro x hx
        dsimp only
        rw [uIcc_of_le hcd] at hx
        have hle := approxPiecewiseLinear_le hab hf0 n (Icc_subset_Icc hac hdb hx)
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      rw [intervalIntegral.integral_congr hcongr]
      have hfn_int : IntervalIntegrable (approxPiecewiseLinear f a b n) volume c d :=
        ((continuousOn_approxPiecewiseLinear f hab n).mono
          (Icc_subset_Icc hac hdb)).intervalIntegrable_of_Icc hcd
      exact intervalIntegral.integral_sub (hfcd.intervalIntegrable hcd) hfn_int
    simp_rw [habs_eq]
    simpa using (tendsto_const_nhds (x := ∫ x in c..d, f x)).sub hfn_tend

end Papers.arxiv_2502_12679
