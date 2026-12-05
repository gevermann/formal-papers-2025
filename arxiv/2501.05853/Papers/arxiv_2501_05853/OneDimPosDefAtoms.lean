module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kovalyov,
   "Multidimensional moment problem and diagonal Schur algorithm",
   arXiv:2501.05853 (2025-01-10), https://arxiv.org/abs/2501.05853.
   Original paper copyright (c) 2025 Ivan Kovalyov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2501_05853.OneDimSFractionAlgorithm

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Positive-Definite S-Fraction Atoms and Seidel–Stern Contraction Match

This module specializes the iterated 1D S-fraction and J-fraction Schur algorithms to
positive-definite Stieltjes sequences `IsPosDefStieltjesSeq` (`arXiv:2501.05853v1`, Sections 1–2):

## Main declarations (inside `namespace Papers.«arxiv-2501.05853»`)

* `posDefSeq`, `posDefAtomM`, `posDefAtomL`: positive-definite residual sequence and constant
  S-fraction atom sequences `(m_j, l_j)` with strict positivity `0 < posDefAtomM s j` and
  `0 < posDefAtomL s j` for all `j ≥ 1`.
* `posDef_sFrac_stepSpecs`, `jFractionStepSeqBy_one_hankelDet_pos`, `posDef_jFraction_stepSpecs`:
  preservation of positivity and step regularity specifications.
* `jAtomAOf_posDef_eq_contractedJA`, `jAtomBOf_posDef_eq_contractedJB`: identification of the
  iterated J-fraction atoms `(a_i, b_i)` with the Seidel–Stern contracted atoms
  `(contractedJA, contractedJB)` of `(posDefAtomM, posDefAtomL)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_05853

open Asymptotics Complex Filter Matrix Polynomial Set Topology
open scoped OnePoint

/-! ### 1. Positive-Definite S-Fraction Atoms and Step Specifications -/

section PosDefAtoms

/-- Iterated S-fraction residual sequence specialized to unit steps `νStep = 1`, `μGapStep = 0`. -/
def posDefSeq (s : ℕ → ℝ) (j : ℕ) : ℕ → ℝ :=
  sFracSeqBy (fun _ ↦ 1) (fun _ ↦ 0) s j

theorem posDefSeq_def (s : ℕ → ℝ) (j : ℕ) :
    posDefSeq s j = sFracSeqBy (fun _ ↦ 1) (fun _ ↦ 0) s j := by
  simp only [posDefSeq]

@[simp, grind =]
theorem posDefSeq_zero (s : ℕ → ℝ) : posDefSeq s 0 = s := by
  simp [posDefSeq]

@[simp, grind =]
theorem posDefSeq_succ (s : ℕ → ℝ) (j : ℕ) :
    posDefSeq s (j + 1) = sFracNextSeq (posDefSeq s j) 1 0 := by
  simp [posDefSeq]

/-- `1`-indexed scalar S-fraction atom `m_j(0)` (`m_0 = 0`, `m_{j+1} = (s^{(2j+1)}_0)⁻¹`). -/
def posDefAtomM (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (posDefSeq s j 0)⁻¹

theorem posDefAtomM_def (s : ℕ → ℝ) (j : ℕ) :
    posDefAtomM s j =
      match j with
      | 0 => 0
      | k + 1 => (posDefSeq s k 0)⁻¹ := by
  cases j <;> rfl

@[simp, grind =]
theorem posDefAtomM_zero (s : ℕ → ℝ) : posDefAtomM s 0 = 0 := by simp [posDefAtomM]

@[simp, grind =]
theorem posDefAtomM_succ (s : ℕ → ℝ) (j : ℕ) :
    posDefAtomM s (j + 1) = (posDefSeq s j 0)⁻¹ := by rw [posDefAtomM_def]

/-- `1`-indexed scalar S-fraction atom `l_j` (`l_0 = 0`,
`l_{j+1} = (s^{(2j+1)}_0)^2 / s^{(2j+1)}_1`). -/
def posDefAtomL (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (posDefSeq s j 0) ^ 2 / posDefSeq s j 1

theorem posDefAtomL_def (s : ℕ → ℝ) (j : ℕ) :
    posDefAtomL s j =
      match j with
      | 0 => 0
      | k + 1 => (posDefSeq s k 0) ^ 2 / posDefSeq s k 1 := by
  cases j <;> rfl

@[simp, grind =]
theorem posDefAtomL_zero (s : ℕ → ℝ) : posDefAtomL s 0 = 0 := by simp [posDefAtomL]

@[simp, grind =]
theorem posDefAtomL_succ (s : ℕ → ℝ) (j : ℕ) :
    posDefAtomL s (j + 1) = (posDefSeq s j 0) ^ 2 / posDefSeq s j 1 := by
  rw [posDefAtomL_def]

/-- Positive-definiteness is preserved across every `posDefSeq s j`. -/
theorem isPosDefStieltjesSeq_posDefSeq {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) (j : ℕ) :
    IsPosDefStieltjesSeq (posDefSeq s j) := by
  induction j with
  | zero => simpa using hs
  | succ j ih =>
    rw [posDefSeq_succ]
    exact (isPosDefStieltjesSeq_sFracNextSeq ih).2.2.2.2.2

/-- For `IsPosDefStieltjesSeq s`, every `j ≥ 1` has `0 < posDefAtomM s j ∧ 0 < posDefAtomL s j`. -/
theorem posDefAtoms_pos {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) :
    ∀ j ≥ 1, 0 < posDefAtomM s j ∧ 0 < posDefAtomL s j := by
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hpk := isPosDefStieltjesSeq_posDefSeq hs k
  have hpk1 := isPosDefStieltjesSeq_iff.mp hpk 1 le_rfl
  have h0 : 0 < posDefSeq s k 0 := by simpa [hankelDet_one] using hpk1.1
  have h1 : 0 < posDefSeq s k 1 := by simpa [shiftedHankelDet_one] using hpk1.2
  rw [posDefAtomM_succ, posDefAtomL_succ]
  exact ⟨inv_pos.mpr h0, div_pos (sq_pos_of_pos h0) h1⟩

/-- Identification of `sFracAtomMOf` under unit steps `νStep = 1, μGapStep = 0`. -/
theorem sFracAtomMOf_posDef (s : ℕ → ℝ) (j : ℕ) :
    sFracAtomMOf (fun _ ↦ 1) (fun _ ↦ 0) s j = Polynomial.C (posDefAtomM s j) := by
  cases j with
  | zero => simp [sFracAtomMOf_def]
  | succ k =>
    rw [sFracAtomMOf_succ, posDefAtomM_succ, ← posDefSeq_def]
    simp [sFracAtomM_def]

/-- Identification of `sFracAtomLOf` under unit steps `νStep = 1, μGapStep = 0`. -/
theorem sFracAtomLOf_posDef {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) (j : ℕ) :
    sFracAtomLOf (fun _ ↦ 1) (fun _ ↦ 0) s j = Polynomial.C (posDefAtomL s j) := by
  cases j with
  | zero => simp [sFracAtomLOf_def]
  | succ k =>
    have hpk := isPosDefStieltjesSeq_posDefSeq hs k
    have h0 : posDefSeq s k 0 ≠ 0 := by
      simpa [hankelDet_one] using (isPosDefStieltjesSeq_iff.mp hpk 1 le_rfl).1.ne'
    rw [sFracAtomLOf_succ, posDefAtomL_succ, ← posDefSeq_def,
      sFracAtomL_zero_eq le_rfl (fun _ h ↦ absurd h (Nat.not_lt_zero _)) h0]
    simp only [Nat.reduceAdd, Nat.sub_self, hankelDet_one, shiftedHankelDet_one]
    congr 1; ring

/-- Regularity step specifications for `sFracSeqBy (fun _ ↦ 1) (fun _ ↦ 0) s`. -/
theorem posDef_sFrac_stepSpecs {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) (N : ℕ) :
    (∀ j < N, 1 ≤ (1 : ℕ) ∧
      (∀ r < 1 - 1, sFracSeqBy (fun _ ↦ 1) (fun _ ↦ 0) s j r = 0) ∧
      sFracSeqBy (fun _ ↦ 1) (fun _ ↦ 0) s j (1 - 1) ≠ 0) ∧
    (∀ j < N,
      (∀ r < (0 : ℕ), sFracRemainderG (sFracSeqBy (fun _ ↦ 1) (fun _ ↦ 0) s j) 1 r = 0) ∧
      sFracRemainderG (sFracSeqBy (fun _ ↦ 1) (fun _ ↦ 0) s j) 1 0 ≠ 0) := by
  refine ⟨fun j _ ↦ ⟨le_rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), ?_⟩,
    fun j _ ↦ ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), ?_⟩⟩
  · have hpj := isPosDefStieltjesSeq_posDefSeq hs j
    simpa [posDefSeq, hankelDet_one] using (isPosDefStieltjesSeq_iff.mp hpj 1 le_rfl).1.ne'
  · have hpj := isPosDefStieltjesSeq_posDefSeq hs j
    have hpj1 := isPosDefStieltjesSeq_iff.mp hpj 1 le_rfl
    have h0 : sFracSeqBy (fun _ ↦ 1) (fun _ ↦ 0) s j 0 ≠ 0 := by
      simpa [posDefSeq, hankelDet_one] using hpj1.1.ne'
    have h1 : sFracSeqBy (fun _ ↦ 1) (fun _ ↦ 0) s j 1 ≠ 0 := by
      simpa [posDefSeq, shiftedHankelDet_one] using hpj1.2.ne'
    rw [sFracRemainderG_zero_eq le_rfl (fun _ h ↦ absurd h (Nat.not_lt_zero _)) h0,
      hankelDet_one, shiftedHankelDet_one]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero h0)) (div_ne_zero h1 h0)

/-- Positive-definiteness (`0 < hankelDet · k`) is preserved by unit-width J-steps
`jFractionStepSeqBy (fun _ ↦ 1) s j`. -/
theorem jFractionStepSeqBy_one_hankelDet_pos {s : ℕ → ℝ}
    (hD : ∀ n ≥ 1, 0 < hankelDet s n) (j : ℕ) :
    ∀ k ≥ 1, 0 < hankelDet (jFractionStepSeqBy (fun _ ↦ 1) s j) k := by
  induction j with
  | zero => simpa using hD
  | succ j ih =>
    intro k _
    have h0 : 0 < jFractionStepSeqBy (fun _ ↦ 1) s j 0 := by
      simpa [hankelDet_one] using ih 1 le_rfl
    have hstep := hankelDet_add_of_jStep (s := jFractionStepSeqBy (fun _ ↦ 1) s j) le_rfl
      (fun _ h ↦ absurd h (Nat.not_lt_zero _)) h0.ne' k
    have hLHS : 0 < hankelDet (jFractionStepSeqBy (fun _ ↦ 1) s j) (1 + k) :=
      ih (1 + k) (by omega)
    rw [hstep, hankelDet_one, Nat.sub_self] at hLHS
    have hpow : 0 < jFractionStepSeqBy (fun _ ↦ 1) s j 0 *
        jFractionStepSeqBy (fun _ ↦ 1) s j 0 ^ k := mul_pos h0 (pow_pos h0 k)
    rw [jFractionStepSeqBy_succ]
    exact (mul_pos_iff_of_pos_left hpow).mp hLHS

/-- Iterated J-fraction step specifications for `stepW = fun _ ↦ 1` under
`IsPosDefStieltjesSeq`. -/
theorem posDef_jFraction_stepSpecs {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) (N : ℕ) :
    ∀ j < N, 1 ≤ (1 : ℕ) ∧
      (∀ r < 1 - 1, jFractionStepSeqBy (fun _ ↦ 1) s j r = 0) ∧
      jFractionStepSeqBy (fun _ ↦ 1) s j (1 - 1) ≠ 0 := fun j _ ↦
  ⟨le_rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), by
    have hpos := jFractionStepSeqBy_one_hankelDet_pos
      (fun n hn ↦ (isPosDefStieltjesSeq_iff.mp hs n hn).1) j 1 le_rfl
    simpa [hankelDet_one] using hpos.ne'⟩

end PosDefAtoms

/-! ### 2. Seidel–Stern Contraction Match via Asymptotic Comparison -/

section ContractionMatch

private lemma jFraction_linear_asymp {α : Type*} {ℱ : Filter α} {w : α → ℂ}
    (hw : Tendsto (fun x ↦ ‖w x‖) ℱ atTop) (c : ℕ → ℝ) (b : ℕ → ℝ) (hb : ∀ j, b j ≠ 0) :
    ∀ K ≥ 1, ∀ (a : ℕ → Polynomial ℝ), (∀ j, a j = Polynomial.X - Polynomial.C (c j)) →
      (∀ᶠ x in ℱ, ∃ f : ℂ, jFraction a b K (w x) ((0 : ℂ) : OnePoint ℂ) = ↑f) ∧
        (∀ᶠ x in ℱ,
          ((jFraction a b K (w x) ((0 : ℂ) : OnePoint ℂ)).elim 0 id) ≠ 0) ∧
        (fun x ↦ ((jFraction a b K (w x) ((0 : ℂ) : OnePoint ℂ)).elim 0 id) +
          (b 0 : ℂ) / w x) =o[ℱ] (fun x ↦ 1 / w x) ∧
        (fun x ↦ ((jFraction a b K (w x) ((0 : ℂ) : OnePoint ℂ)).elim 0 id)) =o[ℱ]
          (fun _ ↦ (1 : ℂ)) := by
  intro K hK
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  clear hK
  induction k generalizing c b with
  | zero =>
    intro a ha
    have hden : ∀ᶠ x in ℱ, Polynomial.aeval (w x) (a 0) + (0 : ℂ) ≠ 0 := by
      filter_upwards [hw.eventually (eventually_gt_atTop (|c 0| + 1))] with x hx
      rw [ha 0, add_zero, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Complex.coe_algebraMap]
      intro h0
      have hweq : w x = (c 0 : ℂ) := sub_eq_zero.mp h0
      rw [hweq, Complex.norm_real, Real.norm_eq_abs] at hx; linarith
    have hfin : ∀ᶠ x in ℱ, ∃ f : ℂ, jFraction a b 1 (w x) ((0 : ℂ) : OnePoint ℂ) = ↑f := by
      filter_upwards [hden] with x hdx
      refine ⟨-(b 0 : ℂ) / (Polynomial.aeval (w x) (a 0) + 0), ?_⟩
      rw [jFraction_succ, jFraction_zero, jStep_coe_of_ne_zero _ hdx]
    have hne : ∀ᶠ x in ℱ, ((jFraction a b 1 (w x) ((0 : ℂ) : OnePoint ℂ)).elim 0 id) ≠ 0 := by
      filter_upwards [hden] with x hdx
      rw [jFraction_succ, jFraction_zero, jStep_coe_of_ne_zero _ hdx, OnePoint.elim_some, id_eq]
      exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hb 0))) hdx
    have hO2 : (fun x ↦ ((jFraction a b 1 (w x) ((0 : ℂ) : OnePoint ℂ)).elim 0 id) +
        (b 0 : ℂ) / w x) =O[ℱ] (fun x ↦ 1 / w x ^ 2) := by
      refine IsBigO.of_bound (2 * |b 0| * |c 0|) ?_
      filter_upwards [hden, hw.eventually (eventually_ge_atTop (max 1 (2 * |c 0|)))] with x hdx hx
      have hx1 : 1 ≤ ‖w x‖ := le_trans (le_max_left _ _) hx
      have hxc : 2 * |c 0| ≤ ‖w x‖ := le_trans (le_max_right _ _) hx
      have hwx0 : w x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx1; linarith
      rw [jFraction_succ, jFraction_zero, jStep_coe_of_ne_zero _ hdx, OnePoint.elim_some, id_eq,
        add_zero, ha 0, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Complex.coe_algebraMap]
      have hsub : -(b 0 : ℂ) / (w x - (c 0 : ℂ)) + (b 0 : ℂ) / w x =
          -((b 0 : ℂ) * (c 0 : ℂ)) / ((w x - (c 0 : ℂ)) * w x) := by
        have hwc0 : w x - (c 0 : ℂ) ≠ 0 := by simpa [ha 0] using hdx
        field_simp [hwc0, hwx0]; ring
      rw [hsub, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, norm_div, norm_one, norm_pow]
      have hlb : ‖w x‖ / 2 ≤ ‖w x - (c 0 : ℂ)‖ := by
        have htri := norm_sub_norm_le (w x) (c 0 : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at htri; linarith
      have hden_pos : 0 < ‖w x - (c 0 : ℂ)‖ * ‖w x‖ :=
        mul_pos (lt_of_lt_of_le (by linarith) hlb) (by linarith)
      have hle_den : ‖w x‖ ^ 2 / 2 ≤ ‖w x - (c 0 : ℂ)‖ * ‖w x‖ := by
        calc
          ‖w x‖ ^ 2 / 2 = (‖w x‖ / 2) * ‖w x‖ := by ring
          _ ≤ ‖w x - (c 0 : ℂ)‖ * ‖w x‖ := mul_le_mul_of_nonneg_right hlb (by linarith)
      rw [div_le_iff₀ hden_pos]
      calc
        |b 0| * |c 0| = (2 * |b 0| * |c 0|) * ((1 / ‖w x‖ ^ 2) * (‖w x‖ ^ 2 / 2)) := by
          field_simp [show ‖w x‖ ≠ 0 by linarith]
        _ ≤ (2 * |b 0| * |c 0|) * ((1 / ‖w x‖ ^ 2) * (‖w x - (c 0 : ℂ)‖ * ‖w x‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_den (by positivity))
            (by positivity)
        _ = (2 * |b 0| * |c 0|) * (1 / ‖w x‖ ^ 2) * (‖w x - (c 0 : ℂ)‖ * ‖w x‖) := by ring
    have ho1 : (fun x ↦ 1 / w x ^ 2) =o[ℱ] (fun x ↦ 1 / w x) := by
      rw [isLittleO_iff]
      intro ε hε
      filter_upwards [hw.eventually (eventually_ge_atTop (max 1 ε⁻¹))] with x hx
      have hx1 : 1 ≤ ‖w x‖ := le_trans (le_max_left _ _) hx
      have hxe : ε⁻¹ ≤ ‖w x‖ := le_trans (le_max_right _ _) hx
      have hwpos : 0 < ‖w x‖ := by linarith
      simp only [norm_div, norm_one, sq, norm_mul]
      rw [one_div, one_div]
      calc
        (‖w x‖ * ‖w x‖)⁻¹ = ‖w x‖⁻¹ * ‖w x‖⁻¹ := mul_inv _ _
        _ ≤ ε * ‖w x‖⁻¹ :=
          mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hε hxe) (inv_nonneg.mpr hwpos.le)
    have ho_main : (fun x ↦ ((jFraction a b 1 (w x) ((0 : ℂ) : OnePoint ℂ)).elim 0 id) +
        (b 0 : ℂ) / w x) =o[ℱ] (fun x ↦ 1 / w x) := hO2.trans_isLittleO ho1
    have ho_0 : (fun x ↦ ((jFraction a b 1 (w x) ((0 : ℂ) : OnePoint ℂ)).elim 0 id)) =o[ℱ]
        (fun _ ↦ (1 : ℂ)) := by
      have h1w : (fun x ↦ 1 / w x) =o[ℱ] (fun _ ↦ (1 : ℂ)) := by
        rw [isLittleO_one_iff]
        simpa [one_div, tendsto_zero_iff_norm_tendsto_zero] using tendsto_inv_atTop_zero.comp hw
      have hbw : (fun x ↦ -(b 0 : ℂ) / w x) =o[ℱ] (fun _ ↦ (1 : ℂ)) :=
        ((h1w.const_mul_left (b 0 : ℂ)).neg_left).congr_left fun x ↦ by ring
      exact ((ho_main.trans h1w).add hbw).congr_left fun x ↦ by ring
    exact ⟨hfin, hne, ho_main, ho_0⟩
  | succ k ih =>
    intro a ha
    let c₁ : ℕ → ℝ := fun j ↦ c (j + 1)
    let b₁ : ℕ → ℝ := fun j ↦ b (j + 1)
    let a₁ : ℕ → Polynomial ℝ := fun j ↦ a (j + 1)
    obtain ⟨hfin₁, _, _, ho₁⟩ := ih c₁ b₁ (fun j ↦ hb (j + 1)) a₁ (fun j ↦ ha (j + 1))
    let f₁ : α → ℂ := fun x ↦ (jFraction a₁ b₁ (k + 1) (w x) ((0 : ℂ) : OnePoint ℂ)).elim 0 id
    have hden : ∀ᶠ x in ℱ, Polynomial.aeval (w x) (a 0) + f₁ x ≠ 0 := by
      filter_upwards [hw.eventually (eventually_gt_atTop (|c 0| + 2)),
        ho₁.bound (by norm_num : (0 : ℝ) < 1 / 2)] with x hx hf₁
      rw [ha 0, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Complex.coe_algebraMap]
      intro h0
      have hweq : w x = (c 0 : ℂ) - f₁ x := eq_sub_of_add_eq (by linear_combination h0)
      have htri := norm_add_le (c 0 : ℂ) (-f₁ x)
      rw [← sub_eq_add_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs] at htri
      have hf1_le : ‖f₁ x‖ ≤ 1 / 2 := by simpa only [norm_one, mul_one] using hf₁
      linarith [hweq ▸ hx]
    have hfin : ∀ᶠ x in ℱ,
        ∃ f : ℂ, jFraction a b (k + 1 + 1) (w x) ((0 : ℂ) : OnePoint ℂ) = ↑f := by
      filter_upwards [hfin₁, hden] with x ⟨v₁, hv₁⟩ hdx
      have hf1x : f₁ x = v₁ := by dsimp [f₁]; rw [hv₁, OnePoint.elim_some, id_eq]
      have hdx' : Polynomial.aeval (w x) (a 0) + v₁ ≠ 0 := by rwa [← hf1x]
      refine ⟨-(b 0 : ℂ) / (Polynomial.aeval (w x) (a 0) + v₁), ?_⟩
      rw [jFraction_succ_eq_step, show (fun i ↦ a (i + 1)) = a₁ by rfl,
        show (fun i ↦ b (i + 1)) = b₁ by rfl, hv₁, jStep_coe_of_ne_zero _ hdx']
    have hne : ∀ᶠ x in ℱ,
        ((jFraction a b (k + 1 + 1) (w x) ((0 : ℂ) : OnePoint ℂ)).elim 0 id) ≠ 0 := by
      filter_upwards [hfin₁, hden] with x ⟨v₁, hv₁⟩ hdx
      have hf1x : f₁ x = v₁ := by dsimp [f₁]; rw [hv₁, OnePoint.elim_some, id_eq]
      have hdx' : Polynomial.aeval (w x) (a 0) + v₁ ≠ 0 := by rwa [← hf1x]
      rw [jFraction_succ_eq_step, show (fun i ↦ a (i + 1)) = a₁ by rfl,
        show (fun i ↦ b (i + 1)) = b₁ by rfl, hv₁, jStep_coe_of_ne_zero _ hdx',
        OnePoint.elim_some, id_eq]
      exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hb 0))) hdx'
    have ho_main : (fun x ↦ ((jFraction a b (k + 1 + 1) (w x)
        ((0 : ℂ) : OnePoint ℂ)).elim 0 id) + (b 0 : ℂ) / w x) =o[ℱ] (fun x ↦ 1 / w x) := by
      have htend0 : Tendsto (fun x ↦ (-(c 0 : ℂ) + f₁ x) / w x) ℱ (𝓝 0) := by
        have h1w : Tendsto (fun x ↦ ‖w x‖⁻¹) ℱ (𝓝 0) := tendsto_inv_atTop_zero.comp hw
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbdd : ∀ᶠ x in ℱ, ‖(-(c 0 : ℂ) + f₁ x) / w x‖ ≤ (|c 0| + 1) * ‖w x‖⁻¹ := by
          filter_upwards [ho₁.bound (by norm_num : (0 : ℝ) < 1),
            hw.eventually (eventually_ge_atTop (1 : ℝ))] with x hf₁ hx1
          have hwx0 : 0 < ‖w x‖ := by linarith
          rw [norm_div, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hwx0.le)
          have htri := norm_add_le (-(c 0 : ℂ)) (f₁ x)
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at htri
          have hf1' : ‖f₁ x‖ ≤ 1 := by simpa only [norm_one, mul_one] using hf₁
          linarith
        exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbdd
          (by simpa using h1w.const_mul (|c 0| + 1))
      rw [isLittleO_iff]
      intro ε hε
      have hε' : 0 < min (1 / 2) (ε / (2 * |b 0| + 1)) := by positivity
      filter_upwards [hfin₁, hden, hw.eventually (eventually_ge_atTop (1 : ℝ)),
        (tendsto_iff_norm_sub_tendsto_zero.mp htend0).eventually (gt_mem_nhds hε')]
        with x ⟨v₁, hv₁⟩ hdx hx1 hq
      have hwx0 : w x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx1; linarith
      have hf1x : f₁ x = v₁ := by dsimp [f₁]; rw [hv₁, OnePoint.elim_some, id_eq]
      have hdx' : Polynomial.aeval (w x) (a 0) + v₁ ≠ 0 := by rwa [← hf1x]
      rw [jFraction_succ_eq_step, show (fun i ↦ a (i + 1)) = a₁ by rfl,
        show (fun i ↦ b (i + 1)) = b₁ by rfl, hv₁, jStep_coe_of_ne_zero _ hdx',
        OnePoint.elim_some, id_eq, ← hf1x, ha 0, Polynomial.aeval_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, Complex.coe_algebraMap]
      set q : ℂ := (-(c 0 : ℂ) + f₁ x) / w x
      have hden_eq : w x - (c 0 : ℂ) + f₁ x = w x * (1 + q) := by
        dsimp only [q]; field_simp [hwx0]; ring
      have hq_lt1 : ‖q‖ < 1 / 2 := lt_of_lt_of_le (by simpa using hq) (min_le_left _ _)
      have h1q : 1 / 2 ≤ ‖1 + q‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-q)
        rw [norm_one, norm_neg, sub_neg_eq_add] at htri; linarith
      have hq_eps : ‖q‖ ≤ ε / (2 * |b 0| + 1) :=
        (le_of_lt (by simpa using hq)).trans (min_le_right _ _)
      have hdiff : -(b 0 : ℂ) / (w x - (c 0 : ℂ) + f₁ x) + (b 0 : ℂ) / w x =
          ((b 0 : ℂ) * q / (1 + q)) * (1 / w x) := by
        rw [hden_eq]
        have h1q0 : 1 + q ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at h1q; linarith
        field_simp [hwx0, h1q0]; ring
      rw [hdiff, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc
        |b 0| * ‖q‖ / ‖1 + q‖ ≤ |b 0| * (ε / (2 * |b 0| + 1)) / (1 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hq_eps (abs_nonneg _))
            (by norm_num) h1q
        _ = (2 * |b 0| / (2 * |b 0| + 1)) * ε := by ring
        _ ≤ 1 * ε :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) hε.le
        _ = ε := one_mul ε
    have ho_0 : (fun x ↦ ((jFraction a b (k + 1 + 1) (w x)
        ((0 : ℂ) : OnePoint ℂ)).elim 0 id)) =o[ℱ] (fun _ ↦ (1 : ℂ)) := by
      have h1w : (fun x ↦ 1 / w x) =o[ℱ] (fun _ ↦ (1 : ℂ)) := by
        rw [isLittleO_one_iff]
        simpa [one_div, tendsto_zero_iff_norm_tendsto_zero] using tendsto_inv_atTop_zero.comp hw
      have hbw : (fun x ↦ -(b 0 : ℂ) / w x) =o[ℱ] (fun _ ↦ (1 : ℂ)) :=
        ((h1w.const_mul_left (b 0 : ℂ)).neg_left).congr_left fun x ↦ by ring
      exact ((ho_main.trans h1w).add hbw).congr_left fun x ↦ by ring
    exact ⟨hfin, hne, ho_main, ho_0⟩

private lemma hankelOrthoPoly_one_eq {s : ℕ → ℝ} (h0 : s 0 ≠ 0) :
    hankelOrthoPoly s 1 = Polynomial.X - Polynomial.C (s 1 / s 0) := by
  have hmon : (hankelOrthoPoly s 1).Monic := by
    refine hankelOrthoPoly_monic (s := s) (n := 1) ?_
    simpa [hankelDet_one] using h0
  have hdeg : (hankelOrthoPoly s 1).natDegree = 1 := by
    refine hankelOrthoPoly_natDegree (s := s) (n := 1) ?_
    simpa [hankelDet_one] using h0
  have hcoeff1 : (hankelOrthoPoly s 1).coeff 1 = 1 := by
    conv_lhs => arg 2; rw [← hdeg]
    exact hmon.coeff_natDegree
  have hsplit := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
  rw [hcoeff1, Polynomial.C_1, one_mul] at hsplit
  have hev : (hankelOrthoPoly s 1).eval 0 = -(s 1 / s 0) := by
    rw [hankelOrthoPoly_eval_zero, pow_one, hankelDet_one, shiftedHankelDet_one]; ring
  have hcoeff0 : (hankelOrthoPoly s 1).coeff 0 = -(s 1 / s 0) := by
    have h0' := congrArg (Polynomial.eval 0) hsplit
    simpa [hev] using h0'.symm
  rw [hsplit, hcoeff0, sub_eq_add_neg, Polynomial.C_neg]

private lemma contraction_match_at {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) (i : ℕ) :
    jAtomBOf (fun _ ↦ 1) s i = contractedJB (posDefAtomM s) (posDefAtomL s) i ∧
      jAtomAOf (fun _ ↦ 1) s i = contractedJA (posDefAtomM s) (posDefAtomL s) i := by
  let m := posDefAtomM s
  let l := posDefAtomL s
  let a' := contractedJA m l
  let b' := contractedJB m l
  let ℱ := nontangentialFilter (Real.pi / 4)
  have hpi0 : (0 : ℝ) < Real.pi / 4 := by positivity
  have hpipi : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have : ℱ.NeBot := nontangentialFilter_neBot hpi0 hpipi
  have hw : Tendsto (fun z : ℂ ↦ ‖z‖) ℱ atTop := tendsto_norm_nontangentialFilter (Real.pi / 4)
  have hpos : ∀ r ≥ 1, 0 < m r ∧ 0 < l r := posDefAtoms_pos hs
  have hml : ∀ r ≥ 1, m r ≠ 0 ∧ l r ≠ 0 := fun r hr ↦ ⟨(hpos r hr).1.ne', (hpos r hr).2.ne'⟩
  have hb'_ne : ∀ r, b' r ≠ 0 := fun r ↦ by
    cases r with
    | zero => simpa [b', contractedJB_zero] using inv_ne_zero (hml 1 le_rfl).1
    | succ r =>
      rw [show b' (r + 1) = contractedJB m l (r + 1) by rfl, contractedJB_succ]
      exact inv_ne_zero (mul_ne_zero (mul_ne_zero (hml (r + 1) (by omega)).1
        (hml (r + 2) (by omega)).1) (pow_ne_zero 2 (hml (r + 1) (by omega)).2))
  let c' : ℕ → ℝ := fun r ↦ match r with
    | 0 => (m 1 * l 1)⁻¹
    | k + 1 => (m (k + 2) * l (k + 1))⁻¹ + (m (k + 2) * l (k + 2))⁻¹
  have ha'_eq : ∀ r, a' r = Polynomial.X - Polynomial.C (c' r) := fun r ↦ by
    cases r with
    | zero => simp [a', c', contractedJA_zero]
    | succ k => simp [a', c', contractedJA_succ]
  have hF_zero : HasInvPowerAsymptotic ℱ id (jFractionStepSeqBy (fun _ ↦ 1) s 0) (2 * (i + 1) - 1)
      (fun w ↦ ((jFraction a' b' (i + 1) w ((0 : ℂ) : OnePoint ℂ)).elim 0 id)) := by
    have hspec := posDef_sFrac_stepSpecs hs (i + 1)
    have hev := (hasInvPowerAsymptotic_evenSFraction_spec hw (Nat.succ_pos i) s (fun _ ↦ 1)
      (fun _ ↦ 0) hspec.1 hspec.2).2 (fun _ ↦ (0 : ℂ)) (isLittleO_zero _ _)
    have hsum_eq : ∑ j ∈ Finset.range (i + 1), ((1 : ℕ) + 0) = i + 1 := by simp
    rw [hsum_eq] at hev
    have hcongr_m : sFracAtomMOf (fun _ ↦ 1) (fun _ ↦ 0) s = fun j ↦ Polynomial.C (m j) :=
      funext (sFracAtomMOf_posDef s)
    have hcongr_l : sFracAtomLOf (fun _ ↦ 1) (fun _ ↦ 0) s = fun j ↦ Polynomial.C (l j) :=
      funext (sFracAtomLOf_posDef hs)
    rw [hcongr_m, hcongr_l] at hev
    have hfun_eq : (fun y ↦ ((jFraction a' b' (i + 1) y ((0 : ℂ) : OnePoint ℂ)).elim 0 id)) =
        (fun y ↦ ((evenSFraction (fun j ↦ Polynomial.C (m j)) (fun j ↦ Polynomial.C (l j))
          (i + 1) y ((0 : ℂ) : OnePoint ℂ)).elim 0 id)) := by
      ext y; rw [jFraction_contracted_zero_eq_evenSFraction_zero hml (i + 1) y]
    rw [jFractionStepSeqBy_zero, hfun_eq]
    exact hev.2
  have hextract_b : ∀ j ≤ i,
      HasInvPowerAsymptotic ℱ id (jFractionStepSeqBy (fun _ ↦ 1) s j) (2 * (i + 1 - j) - 1)
        (fun w ↦ ((jFraction (fun r ↦ a' (j + r)) (fun r ↦ b' (j + r))
          (i + 1 - j) w ((0 : ℂ) : OnePoint ℂ)).elim 0 id)) →
      jAtomBOf (fun _ ↦ 1) s j = b' j := by
    intro j hj hFj
    let aj := fun r ↦ a' (j + r)
    let bj := fun r ↦ b' (j + r)
    let cj := fun r ↦ c' (j + r)
    let Fj : ℂ → ℂ := fun w ↦ ((jFraction aj bj (i + 1 - j) w ((0 : ℂ) : OnePoint ℂ)).elim 0 id)
    obtain ⟨_, _, homainj, _⟩ := jFraction_linear_asymp hw cj bj (fun r ↦ hb'_ne (j + r))
      (i + 1 - j) (by omega) aj (fun r ↦ ha'_eq (j + r))
    have h0_Fj : HasInvPowerAsymptotic ℱ id (fun _ ↦ b' j) 0 Fj := by
      rw [hasInvPowerAsymptotic_iff]
      simpa [invPowerPartialSum_zero, zero_add, pow_one, bj] using homainj
    simpa [jAtomBOf_def] using (hFj.mono hw (by omega)).unique_moments h0_Fj hw 0 le_rfl
  have hhas : ∀ j ≤ i,
      HasInvPowerAsymptotic ℱ id (jFractionStepSeqBy (fun _ ↦ 1) s j) (2 * (i + 1 - j) - 1)
        (fun w ↦ ((jFraction (fun r ↦ a' (j + r)) (fun r ↦ b' (j + r))
          (i + 1 - j) w ((0 : ℂ) : OnePoint ℂ)).elim 0 id)) := by
    intro j
    induction j with
    | zero => intro _; simpa using hF_zero
    | succ k ih =>
      intro hk
      have hFk := ih (by omega)
      have hb_eq := hextract_b k (by omega) hFk
      have hk_ne0 : jFractionStepSeqBy (fun _ ↦ 1) s k 0 ≠ 0 := by
        rw [show jFractionStepSeqBy (fun _ ↦ 1) s k 0 = b' k by simpa [jAtomBOf_def] using hb_eq]
        exact hb'_ne k
      let ak := fun r ↦ a' (k + r)
      let bk := fun r ↦ b' (k + r)
      let ck := fun r ↦ c' (k + r)
      let Fk : ℂ → ℂ := fun w ↦
        ((jFraction ak bk (i + 1 - k) w ((0 : ℂ) : OnePoint ℂ)).elim 0 id)
      obtain ⟨_, hnek, _, _⟩ := jFraction_linear_asymp hw ck bk (fun r ↦ hb'_ne (k + r))
        (i + 1 - k) (by omega) ak (fun r ↦ ha'_eq (k + r))
      let a_next := fun r ↦ a' (k + 1 + r)
      let b_next := fun r ↦ b' (k + 1 + r)
      let c_next := fun r ↦ c' (k + 1 + r)
      let F_next : ℂ → ℂ := fun w ↦
        ((jFraction a_next b_next (i + 1 - (k + 1)) w ((0 : ℂ) : OnePoint ℂ)).elim 0 id)
      obtain ⟨hfin_next, _, _, ho_next⟩ :=
        jFraction_linear_asymp hw c_next b_next (fun r ↦ hb'_ne (k + 1 + r))
          (i + 1 - (k + 1)) (by omega) a_next (fun r ↦ ha'_eq (k + 1 + r))
      have hrel_Fk : ∀ᶠ w in ℱ,
          -((jFractionStepSeqBy (fun _ ↦ (1 : ℕ)) s k 0 : ℝ) : ℂ) / Fk w -
            Polynomial.aeval w (a' k) = F_next w := by
        filter_upwards [hfin_next, hnek,
          hw.eventually (eventually_gt_atTop (|c' k| + 2)),
          ho_next.bound (by norm_num : (0 : ℝ) < 1 / 2)] with w ⟨v, hv⟩ _ hnw hf_le
        have hF_w : F_next w = v := by dsimp only [F_next]; rw [hv, OnePoint.elim_some, id_eq]
        have hden : Polynomial.aeval w (a' k) + v ≠ 0 := by
          rw [ha'_eq k, Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Complex.coe_algebraMap]
          intro h0
          have hw' : w = (c' k : ℂ) - v := eq_sub_of_add_eq (by linear_combination h0)
          have htri := norm_add_le (c' k : ℂ) (-v)
          rw [← sub_eq_add_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs] at htri
          have hv' : ‖v‖ ≤ 1 / 2 := by rw [← hF_w]; simpa only [norm_one, mul_one] using hf_le
          linarith [hw' ▸ hnw]
        have hFk_eq : (Fk w : OnePoint ℂ) =
            ((-(b' k : ℂ) / (Polynomial.aeval w (a' k) + v) : ℂ) : OnePoint ℂ) := by
          have hsub : i + 1 - k = (i + 1 - (k + 1)) + 1 := by omega
          have ha_sub : (fun r ↦ ak (r + 1)) = a_next :=
            funext fun r ↦ congrArg a' (by omega)
          have hb_sub : (fun r ↦ bk (r + 1)) = b_next :=
            funext fun r ↦ congrArg b' (by omega)
          have hstep : jFraction ak bk (i + 1 - k) w ((0 : ℂ) : OnePoint ℂ) =
              jStep (ak 0) (bk 0) w
                (jFraction a_next b_next (i + 1 - (k + 1)) w ((0 : ℂ) : OnePoint ℂ)) := by
            rw [hsub, jFraction_succ_eq_step, ha_sub, hb_sub]
          have hcoe := hstep.trans (by rw [hv, jStep_coe_of_ne_zero _ (by simpa [ak] using hden)])
          rw [show Fk w = (jFraction ak bk (i + 1 - k) w ((0 : ℂ) : OnePoint ℂ)).elim 0 id by rfl,
            hcoe, OnePoint.elim_some, id_eq]
          simp [ak, bk]
        rw [OnePoint.coe_eq_coe] at hFk_eq
        have hb_eq' : ((jFractionStepSeqBy (fun _ ↦ (1 : ℕ)) s k 0 : ℝ) : ℂ) = (b' k : ℂ) := by
          congr 1; simpa [jAtomBOf_def] using hb_eq
        rw [hF_w, hFk_eq, hb_eq']
        field_simp [hb'_ne k, hden]; ring
      have hℓ_ge : 2 * 1 ≤ 2 * (i + 1 - k) - 1 := by omega
      have hjStep := (hasInvPowerAsymptotic_jStep_iff hw le_rfl hℓ_ge
        (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hk_ne0).mp hFk
      have hFnext_o1 :
          (fun w ↦ -((jFractionStepSeqBy (fun _ ↦ (1 : ℕ)) s k 0 : ℝ) : ℂ) / Fk w -
            Polynomial.aeval w (hankelOrthoPoly (jFractionStepSeqBy (fun _ ↦ 1) s k) 1)) =o[ℱ]
            (fun _ ↦ (1 : ℂ)) :=
        tendsto_zero_of_hasInvPowerAsymptotic hw hjStep.2
      have ho_diff : (fun w ↦ Polynomial.aeval w (hankelOrthoPoly
          (jFractionStepSeqBy (fun _ ↦ 1) s k) 1) - Polynomial.aeval w (a' k)) =o[ℱ]
          (fun _ ↦ (1 : ℂ)) := by
        have h1 : (fun w ↦ -((jFractionStepSeqBy (fun _ ↦ (1 : ℕ)) s k 0 : ℝ) : ℂ) / Fk w -
            Polynomial.aeval w (a' k)) =o[ℱ] (fun _ ↦ (1 : ℂ)) :=
          ho_next.congr' (hrel_Fk.mono fun _ h ↦ h.symm) EventuallyEq.rfl
        exact (h1.sub hFnext_o1).congr_left fun w ↦ by ring
      have ha_eq : hankelOrthoPoly (jFractionStepSeqBy (fun _ ↦ 1) s k) 1 = a' k := by
        rw [hankelOrthoPoly_one_eq hk_ne0, ha'_eq k]
        set d : ℝ := jFractionStepSeqBy (fun _ ↦ 1) s k 1 / jFractionStepSeqBy (fun _ ↦ 1) s k 0
        have hc_o : (fun _ : ℂ ↦ ((c' k - d : ℝ) : ℂ)) =o[ℱ] (fun _ ↦ (1 : ℂ)) := by
          rw [hankelOrthoPoly_one_eq hk_ne0, ha'_eq k] at ho_diff
          refine ho_diff.congr_left fun w ↦ ?_
          simp only [Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Complex.coe_algebraMap, ofReal_sub]
          ring
        have hcd0 : c' k - d = 0 := by
          by_contra hne
          have hpos' : 0 < |c' k - d| / 2 := half_pos (abs_pos.mpr hne)
          obtain ⟨w, hw'⟩ := (hc_o.bound hpos').exists
          simp only [Complex.norm_real, Real.norm_eq_abs, norm_one, mul_one] at hw'
          linarith
        rw [show d = c' k by linarith]
      have hres_sub : 2 * (i + 1 - k) - 1 - 2 * 1 = 2 * (i + 1 - (k + 1)) - 1 := by omega
      have hres := hjStep.2.eventuallyEq (hrel_Fk.mono fun w hw' ↦ by
        change -((jFractionStepSeqBy (fun _ ↦ (1 : ℕ)) s k (1 - 1) : ℝ) : ℂ) / Fk w -
            Polynomial.aeval w (hankelOrthoPoly (jFractionStepSeqBy (fun _ ↦ 1) s k) 1) =
          F_next w
        rw [Nat.sub_self, ha_eq, hw'])
      rw [hres_sub] at hres
      rw [jFractionStepSeqBy_succ]
      exact hres
  have hFi := hhas i le_rfl
  have hb_i := hextract_b i le_rfl hFi
  have hi_ne0 : jFractionStepSeqBy (fun _ ↦ 1) s i 0 ≠ 0 := by
    rw [show jFractionStepSeqBy (fun _ ↦ 1) s i 0 = b' i by simpa [jAtomBOf_def] using hb_i]
    exact hb'_ne i
  let ai := fun r ↦ a' (i + r)
  let bi := fun r ↦ b' (i + r)
  let ci := fun r ↦ c' (i + r)
  let Fi : ℂ → ℂ := fun w ↦ ((jFraction ai bi 1 w ((0 : ℂ) : OnePoint ℂ)).elim 0 id)
  obtain ⟨hfini, hnei, _, _⟩ := jFraction_linear_asymp hw ci bi (fun r ↦ hb'_ne (i + r))
    1 le_rfl ai (fun r ↦ ha'_eq (i + r))
  have hFi_eq : (fun w ↦ ((jFraction (fun r ↦ a' (i + r)) (fun r ↦ b' (i + r))
      (i + 1 - i) w ((0 : ℂ) : OnePoint ℂ)).elim 0 id)) = Fi := by
    simp [Fi, ai, bi, show i + 1 - i = 1 by omega]
  have h1eq : 2 * (i + 1 - i) - 1 = 1 := by omega
  have hFi' : HasInvPowerAsymptotic ℱ id (jFractionStepSeqBy (fun _ ↦ 1) s i) 1 Fi := by
    rw [h1eq, hFi_eq] at hFi
    exact hFi
  have hinv := (hasInvPowerAsymptotic_jStep_boundary_iff hw le_rfl
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hi_ne0).mp hFi'
  have ho_diff : (fun w ↦ Polynomial.aeval w (hankelOrthoPoly
      (jFractionStepSeqBy (fun _ ↦ 1) s i) 1) - Polynomial.aeval w (a' i)) =o[ℱ]
      (fun _ ↦ (1 : ℂ)) := by
    have hzero_f : ∀ᶠ w in ℱ, -((jFractionStepSeqBy (fun _ ↦ (1 : ℕ)) s i 0 : ℝ) : ℂ) / Fi w -
        Polynomial.aeval w (a' i) = 0 := by
      filter_upwards [hfini, hnei, hw.eventually (eventually_gt_atTop (|c' i| + 1))]
        with w ⟨v, hv⟩ hnv hnw
      have hFi_w : Fi w = v := by dsimp only [Fi]; rw [hv, OnePoint.elim_some, id_eq]
      have hden : Polynomial.aeval w (ai 0) + (0 : ℂ) ≠ 0 := by
        dsimp only [ai]
        rw [Nat.add_zero, add_zero, ha'_eq i, Polynomial.aeval_sub, Polynomial.aeval_X,
          Polynomial.aeval_C, Complex.coe_algebraMap]
        intro h0
        have hw' : w = (c' i : ℂ) := sub_eq_zero.mp h0
        rw [hw', Complex.norm_real, Real.norm_eq_abs] at hnw; linarith
      have hv_eq : (v : OnePoint ℂ) =
          ((-(bi 0 : ℂ) / (Polynomial.aeval w (ai 0) + 0) : ℂ) : OnePoint ℂ) := by
        rw [← hv, jFraction_succ, jFraction_zero, jStep_coe_of_ne_zero _ hden]
      have hv' : v = -(b' i : ℂ) / Polynomial.aeval w (a' i) := by
        simpa [ai, bi, OnePoint.coe_eq_coe, add_zero] using hv_eq
      have hden' : Polynomial.aeval w (a' i) ≠ 0 := by simpa [ai, add_zero] using hden
      have hFi_ne' : Fi w ≠ 0 := hnv
      rw [hFi_w, hv'] at hFi_ne' ⊢
      have hb_eq' : ((jFractionStepSeqBy (fun _ ↦ (1 : ℕ)) s i 0 : ℝ) : ℂ) = (b' i : ℂ) := by
        congr 1; simpa [jAtomBOf_def] using hb_i
      rw [hb_eq']; field_simp [hden', hb'_ne i]; ring
    have ho_0 : (fun w ↦ -((jFractionStepSeqBy (fun _ ↦ (1 : ℕ)) s i 0 : ℝ) : ℂ) / Fi w -
        Polynomial.aeval w (a' i)) =o[ℱ] (fun _ ↦ (1 : ℂ)) :=
      (isLittleO_zero _ _).congr' (hzero_f.mono fun _ h ↦ h.symm) EventuallyEq.rfl
    exact (ho_0.sub hinv.2).congr_left fun w ↦ by ring
  have ha_i : jAtomAOf (fun _ ↦ 1) s i = a' i := by
    rw [jAtomAOf_def, hankelOrthoPoly_one_eq hi_ne0, ha'_eq i]
    set d : ℝ := jFractionStepSeqBy (fun _ ↦ 1) s i 1 / jFractionStepSeqBy (fun _ ↦ 1) s i 0
    rw [hankelOrthoPoly_one_eq hi_ne0, ha'_eq i] at ho_diff
    have hc_o : (fun _ : ℂ ↦ ((c' i - d : ℝ) : ℂ)) =o[ℱ] (fun _ ↦ (1 : ℂ)) := by
      refine ho_diff.congr_left fun w ↦ ?_
      simp only [Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Complex.coe_algebraMap, ofReal_sub]
      ring
    have hcd0 : c' i - d = 0 := by
      by_contra hne
      have hpos' : 0 < |c' i - d| / 2 := half_pos (abs_pos.mpr hne)
      obtain ⟨w, hw'⟩ := (hc_o.bound hpos').exists
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_one, mul_one] at hw'
      linarith
    rw [show d = c' i by linarith]
  exact ⟨hb_i, ha_i⟩

/-- Under `IsPosDefStieltjesSeq s`, the unit-step J-fraction polynomial atom `jAtomAOf` matches the
Seidel–Stern contracted polynomial `contractedJA (posDefAtomM s) (posDefAtomL s)`. -/
theorem jAtomAOf_posDef_eq_contractedJA {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) (i : ℕ) :
    jAtomAOf (fun _ ↦ 1) s i = contractedJA (posDefAtomM s) (posDefAtomL s) i :=
  (contraction_match_at hs i).2

/-- Under `IsPosDefStieltjesSeq s`, the unit-step J-fraction scalar atom `jAtomBOf` matches the
Seidel–Stern contracted scalar `contractedJB (posDefAtomM s) (posDefAtomL s)`. -/
theorem jAtomBOf_posDef_eq_contractedJB {s : ℕ → ℝ} (hs : IsPosDefStieltjesSeq s) (i : ℕ) :
    jAtomBOf (fun _ ↦ 1) s i = contractedJB (posDefAtomM s) (posDefAtomL s) i :=
  (contraction_match_at hs i).1

end ContractionMatch

end Papers.arxiv_2501_05853

end
end
