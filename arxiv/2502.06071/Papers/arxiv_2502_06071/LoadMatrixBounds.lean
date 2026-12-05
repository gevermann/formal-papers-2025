module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryokichi Tanaka, "Cutoff for congestion
   dynamics and related generalized exclusion processes", arXiv:2502.06071,
   https://arxiv.org/abs/2502.06071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06071.LoadMatrix
public import Papers.arxiv_2502_06071.SmoothedNorm

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 3 (Part 2): Load-Matrix Stability and Square-Root Fluctuation Bounds

Formalization of the second half of Section 3 of Tanaka
(`arXiv:2502.06071`) under standard Lean axioms:

* `loadMatrixGoodConstant`, `configMatrixGoodSet_stay_bound`:
  typical load-matrix stability over $0 \le t \le n^2$.
* `glauberChainLaw_stationary_eval_real`, `configMatrixGoodSet_square_root_bound_of_law`,
  `configMatrixGoodSet_square_root_bound`, `configMatrixGoodSet_stationary_square_root_bound`:
  square-root
  fluctuation bounds at $t_n = \lceil \frac{1}{2} n \log n \rceil$.

## Source correspondence

`20250207congestion.tex` (`arXiv:2502.06071`):
lines 1250–1453 and 1844–1847.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open MeasureTheory ProbabilityTheory Filter Finset TauCeti.Probability

namespace Papers.arxiv_2502_06071

private lemma measurableSet_eval_mem {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (t : ℕ) (S : Set α) : MeasurableSet {ω : ℕ → α | ω t ∈ S} :=
  measurable_pi_apply t (.of_discrete : MeasurableSet S)

private lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma floor_pos_params {Q κ : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hn : 0 < ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊) :
    let N : ℕ := κ * Q; let n : ℕ := ⌊ρ * (N : ℝ)⌋₊
    0 < N ∧ 0 < κ ∧ n ≤ N ∧ (n : ℝ) ≤ ρ * (N : ℝ) ∧ ρ * (N : ℝ) - 1 < (n : ℝ) := by
  intro N n
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0
    exact hn.ne' (by change ⌊ρ * (N : ℝ)⌋₊ = 0; rw [Nat.le_zero.mp h0]; simp)
  exact ⟨hN_pos, Nat.pos_of_mul_pos_right hN_pos,
    Nat.floor_le_of_le ((mul_le_mul_of_nonneg_right hρ1.le (Nat.cast_nonneg N)).trans_eq
      (one_mul _)), Nat.floor_le (by positivity), by linarith [Nat.lt_floor_add_one (ρ * (N : ℝ))]⟩

/-! ### 4. Typical Load-Matrix Stability (`Lem:load_matrix_good`) -/

/-- Radius amplification constant $c_\star(Q, \rho) = \sqrt{\frac{\sqrt{Q}}{1 - \rho} +
\frac{\rho}{2 Q}}$ in `\label{Lem:load_matrix_good}`. -/
noncomputable def loadMatrixGoodConstant (Q : ℕ) (ρ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (Q : ℝ) / (1 - ρ) + ρ / (2 * (Q : ℝ)))

/-- Definitional equality for `loadMatrixGoodConstant`. -/
lemma loadMatrixGoodConstant_def (Q : ℕ) (ρ : ℝ) :
    loadMatrixGoodConstant Q ρ =
      Real.sqrt (Real.sqrt (Q : ℝ) / (1 - ρ) + ρ / (2 * (Q : ℝ))) := by rfl

/-- Strict positivity of `loadMatrixGoodConstant Q ρ` for $0 < Q$ and $0 < \rho < 1$. -/
lemma loadMatrixGoodConstant_pos {Q : ℕ} {ρ : ℝ} (hQ : 0 < Q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < loadMatrixGoodConstant Q ρ := by
  rw [loadMatrixGoodConstant_def]
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  exact Real.sqrt_pos.mpr (by positivity)

private lemma le_mul_sqrt_of_div_sq_le_lm {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : (a / b) ^ 2 ≤ x) : a ≤ b * Real.sqrt x := by
  have h1 : a / b ≤ Real.sqrt x := (Real.sqrt_sq (div_nonneg ha hb.le)) ▸ Real.sqrt_le_sqrt h
  have h2 := mul_le_mul_of_nonneg_left h1 hb.le; rwa [mul_div_cancel₀ _ hb.ne'] at h2

private noncomputable def loadMatrixSqXvec {Q n κ : ℕ} (ρ : ℝ)
    (σ₀ σ : ConfigSpace Q n κ) (u : Fin Q) : EuclideanSpace ℝ (Fin Q) :=
  (1 - 1 / (n : ℝ)) • loadMatrixDelta σ₀ σ u -
    (1 / ((n : ℝ) * (1 - ρ))) • loadDelta Q n κ ρ (toLoad σ)

private noncomputable def loadMatrixSqNoise {Q n κ : ℕ} (ρ : ℝ)
    (σ₀ σ σ' : ConfigSpace Q n κ) (u : Fin Q) : ℝ :=
  2 * inner ℝ (loadMatrixSqXvec ρ σ₀ σ u) (loadMatrixDeltaNoise ρ σ₀ σ σ' u) +
    ‖loadMatrixDeltaNoise ρ σ₀ σ σ' u‖ ^ 2

private lemma loadMatrix_sq_Mtilde_bounds {Q κ : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδlt : δ < ρ / (2 * (Q : ℝ)))
    (hn : 0 < ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ) (u : Fin Q) :
    let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
    (∀ σ σ' : ConfigSpace Q n κ, 0 < glauberMatrix Q n κ σ σ' →
      |loadMatrixSqNoise ρ σ₀ σ σ' u| ≤ 45 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 2 * (n : ℝ))) ∧
    (∀ σ : ConfigSpace Q n κ,
      |∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * loadMatrixSqNoise ρ σ₀ σ σ' u| ≤
        28 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2)) := by
  intro n
  let xvec : ConfigSpace Q n κ → EuclideanSpace ℝ (Fin Q) := fun σ ↦ loadMatrixSqXvec ρ σ₀ σ u
  let Mtilde : ConfigSpace Q n κ → ConfigSpace Q n κ → ℝ := fun σ σ' ↦ loadMatrixSqNoise ρ σ₀ σ σ' u
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have h1mρ_le : 1 - ρ ≤ 1 := by linarith
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrtQ_le : Real.sqrt (Q : ℝ) ≤ (Q : ℝ) := sqrt_le_self_of_one_le hQ1
  have hnorm_xvec : ∀ σ : ConfigSpace Q n κ, ‖xvec σ‖ ≤ 2 * Real.sqrt (Q : ℝ) / (1 - ρ) :=
    fun σ ↦ by
      have h1m_nn : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hn_r]; exact hn_ge1
      have h1m_le : 1 - 1 / (n : ℝ) ≤ 1 := by linarith [div_pos one_pos hn_r]
      dsimp only [xvec, loadMatrixSqXvec]
      calc ‖_ - _‖ ≤ (1 - 1 / (n : ℝ)) * ‖loadMatrixDelta σ₀ σ u‖ +
              (1 / ((n : ℝ) * (1 - ρ))) * ‖loadDelta Q n κ ρ (toLoad σ)‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg h1m_nn,
              Real.norm_of_nonneg (by positivity)])
        _ ≤ 1 * Real.sqrt (Q : ℝ) + (1 / (1 - ρ)) * Real.sqrt (Q : ℝ) := by
            have hdiv : 1 / ((n : ℝ) * (1 - ρ)) ≤ 1 / (1 - ρ) :=
              div_le_div_of_nonneg_left zero_le_one h1mρ (le_mul_of_one_le_left h1mρ.le hn_ge1)
            linarith [mul_le_mul h1m_le (norm_loadMatrixDelta_le σ₀ σ u)
              (norm_nonneg _) zero_le_one,
              mul_le_mul hdiv (norm_loadDelta_le hρ0.le hρ1.le (toLoad σ))
                (norm_nonneg _) (by positivity)]
        _ ≤ 2 * Real.sqrt (Q : ℝ) / (1 - ρ) := by
            have h1 : Real.sqrt (Q : ℝ) ≤ Real.sqrt (Q : ℝ) / (1 - ρ) :=
              (le_div_iff₀ h1mρ).mpr (mul_le_of_le_one_right (Real.sqrt_nonneg _) h1mρ_le)
            linarith [show 1 / (1 - ρ) * Real.sqrt (Q : ℝ) = Real.sqrt (Q : ℝ) / (1 - ρ) by ring,
              show Real.sqrt (Q : ℝ) / (1 - ρ) + Real.sqrt (Q : ℝ) / (1 - ρ) =
                2 * Real.sqrt (Q : ℝ) / (1 - ρ) by ring]
  refine ⟨fun σ σ' hpos ↦ ?_, fun σ ↦ ?_⟩
  · have hM := loadMatrixDeltaNoise_step_norm_le hQ hρ0 hρ1 hδlt hn hσ₀ u hpos
    have h1 : |2 * inner ℝ (xvec σ) (loadMatrixDeltaNoise ρ σ₀ σ σ' u)| ≤
        20 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 2 * (n : ℝ)) := by
      rw [abs_mul, abs_of_pos two_pos]
      calc 2 * |inner ℝ (xvec σ) _| ≤ 2 * ((2 * Real.sqrt (Q : ℝ) / (1 - ρ)) *
            (5 * (Q : ℝ) / ((1 - ρ) * (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hnorm_xvec σ) hM (norm_nonneg _) (by positivity))) two_pos.le
        _ = 20 * (Real.sqrt (Q : ℝ) * (Q : ℝ)) / ((1 - ρ) ^ 2 * (n : ℝ)) := by
            field_simp [h1mρ.ne', hn_r.ne']; ring
        _ ≤ 20 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 2 * (n : ℝ)) := by
            gcongr; rw [sq]; exact mul_le_mul_of_nonneg_right hsqrtQ_le (Nat.cast_nonneg Q)
    have h2 : |‖loadMatrixDeltaNoise ρ σ₀ σ σ' u‖ ^ 2| ≤
        25 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 2 * (n : ℝ)) := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact ((pow_le_pow_left₀ (norm_nonneg _) hM 2).trans_eq
        (by field_simp [h1mρ.ne', hn_r.ne']; ring)).trans (div_le_self (by positivity) hn_ge1)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by
      rw [← add_div, show 20 * (Q : ℝ) ^ 2 + 25 * (Q : ℝ) ^ 2 = 45 * (Q : ℝ) ^ 2 by ring]))
  · have hsum_eq : ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' * Mtilde σ σ' =
        2 * inner ℝ (xvec σ) (∑ σ' : ConfigSpace Q n κ,
          glauberMatrix Q n κ σ σ' • loadMatrixDeltaNoise ρ σ₀ σ σ' u) +
          ∑ σ' : ConfigSpace Q n κ,
            glauberMatrix Q n κ σ σ' * ‖loadMatrixDeltaNoise ρ σ₀ σ σ' u‖ ^ 2 := by
      simp_rw [Mtilde, loadMatrixSqNoise, mul_add, Finset.sum_add_distrib, inner_sum,
        real_inner_smul_right, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [xvec]; ring
    rw [hsum_eq]
    have hmean := loadMatrixDeltaNoise_mean_norm_le hQ hρ0 hρ1 hδlt hn hσ₀ u σ
    have h1 : |2 * inner ℝ (xvec σ) (∑ σ' : ConfigSpace Q n κ,
        glauberMatrix Q n κ σ σ' • loadMatrixDeltaNoise ρ σ₀ σ σ' u)| ≤
        12 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_pos two_pos]
      calc 2 * |inner ℝ (xvec σ) _|
          ≤ 2 * ((2 * Real.sqrt (Q : ℝ) / (1 - ρ)) * (3 / ((1 - ρ) ^ 2 * (n : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul (hnorm_xvec σ) hmean (norm_nonneg _) (by positivity))) two_pos.le
        _ = 12 * Real.sqrt (Q : ℝ) / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2) := by
            field_simp [h1mρ.ne', hn_r.ne']; ring
        _ ≤ 12 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2) := by gcongr; nlinarith [hsqrtQ_le, hQ1]
    have h2 : |∑ σ' : ConfigSpace Q n κ,
        glauberMatrix Q n κ σ σ' * ‖loadMatrixDeltaNoise ρ σ₀ σ σ' u‖ ^ 2| ≤
        16 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2) := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun σ' _ ↦
        mul_nonneg ((isStochasticMatrix_glauberMatrix Q n κ).nonneg σ σ') (sq_nonneg _))]
      exact ((loadMatrixDeltaNoise_sq_mean_le hQ hρ0 hρ1 hδlt hn hσ₀ u σ).trans
        (by gcongr; nlinarith)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by rw [show (1 - ρ) ^ 3 * (n : ℝ) ^ 2 = (1 - ρ) * ((1 - ρ) ^ 2 * (n : ℝ) ^ 2) by ring]
              exact mul_le_of_le_one_left (by positivity) h1mρ_le))
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by
      rw [← add_div, show 12 * (Q : ℝ) ^ 2 + 16 * (Q : ℝ) ^ 2 = 28 * (Q : ℝ) ^ 2 by ring]))

private noncomputable def goodPrefixInd {Q n κ : ℕ} (ρ δ : ℝ) (s : ℕ)
    (ω : ℕ → ConfigSpace Q n κ) : ℝ := by
  classical
  exact ∏ k ∈ Finset.range (s + 1), if ω k ∈ configGoodSet Q n κ ρ (2 * δ) then (1 : ℝ) else 0

private lemma goodPrefixInd_eq_one_iff {Q n κ : ℕ} {ρ δ : ℝ} {s : ℕ}
    {ω : ℕ → ConfigSpace Q n κ} :
    goodPrefixInd ρ δ s ω = 1 ↔ ∀ k ≤ s, ω k ∈ configGoodSet Q n κ ρ (2 * δ) := by
  classical
  unfold goodPrefixInd
  refine ⟨fun h1 k hk ↦ ?_, fun hall ↦ Finset.prod_eq_one fun k hk ↦
    ite_eq_left (hall k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))⟩
  by_contra hnot
  have hz : (∏ j ∈ Finset.range (s + 1),
      if ω j ∈ configGoodSet Q n κ ρ (2 * δ) then (1 : ℝ) else 0) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      (ite_eq_right fun h ↦ absurd h hnot)
  linarith

private lemma goodPrefixInd_cases {Q n κ : ℕ} (ρ δ : ℝ) (s : ℕ) (ω : ℕ → ConfigSpace Q n κ) :
    goodPrefixInd ρ δ s ω = 0 ∨ goodPrefixInd ρ δ s ω = 1 := by
  classical
  by_cases h : ∀ k ≤ s, ω k ∈ configGoodSet Q n κ ρ (2 * δ)
  · exact Or.inr (goodPrefixInd_eq_one_iff.mpr h)
  · left; push Not at h; obtain ⟨k, hk, hnot⟩ := h; unfold goodPrefixInd
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      (ite_eq_right fun hk' ↦ absurd hk' hnot)

private lemma goodPrefixInd_nonneg {Q n κ : ℕ} (ρ δ : ℝ) (s : ℕ) (ω : ℕ → ConfigSpace Q n κ) :
    0 ≤ goodPrefixInd ρ δ s ω := by
  rcases goodPrefixInd_cases ρ δ s ω with h | h <;> simp [h]

private lemma goodPrefixInd_le_one {Q n κ : ℕ} (ρ δ : ℝ) (s : ℕ) (ω : ℕ → ConfigSpace Q n κ) :
    goodPrefixInd ρ δ s ω ≤ 1 := by
  rcases goodPrefixInd_cases ρ δ s ω with h | h <;> simp [h]

private lemma goodPrefixInd_succ_le {Q n κ : ℕ} (ρ δ : ℝ) (s : ℕ) (ω : ℕ → ConfigSpace Q n κ) :
    goodPrefixInd ρ δ (s + 1) ω ≤ goodPrefixInd ρ δ s ω := by
  classical
  have hsucc : goodPrefixInd ρ δ (s + 1) ω =
      goodPrefixInd ρ δ s ω *
        (if ω (s + 1) ∈ configGoodSet Q n κ ρ (2 * δ) then (1 : ℝ) else 0) := by
    unfold goodPrefixInd; exact Finset.prod_range_succ _ (s + 1)
  rw [hsucc]
  exact mul_le_of_le_one_right (goodPrefixInd_nonneg ρ δ s ω) (by split_ifs <;> norm_num)

private lemma goodPrefixInd_stronglyMeasurable {Q n κ : ℕ} (ρ δ : ℝ) (s : ℕ) :
    StronglyMeasurable[Filtration.piLE s] (goodPrefixInd (Q := Q) (n := n) (κ := κ) ρ δ s) := by
  classical
  let gind : ConfigSpace Q n κ → ℝ := fun σ ↦ if σ ∈ configGoodSet Q n κ ρ (2 * δ) then 1 else 0
  have hstep : ∀ k, StronglyMeasurable[Filtration.piLE k]
      (fun ω : ℕ → ConfigSpace Q n κ ↦ gind (ω k)) := fun k ↦
    (Measurable.of_discrete (f := gind)).stronglyMeasurable.comp_measurable
      (Filtration.adapted_piLE k)
  induction s with
  | zero =>
    have h0 : goodPrefixInd (Q := Q) (n := n) (κ := κ) ρ δ 0 = fun ω ↦ gind (ω 0) := by
      ext ω; unfold goodPrefixInd; simp [gind]
    rw [h0]; exact hstep 0
  | succ s ih =>
    have hEq : goodPrefixInd (Q := Q) (n := n) (κ := κ) ρ δ (s + 1) =
        fun ω ↦ goodPrefixInd ρ δ s ω * gind (ω (s + 1)) := by
      ext ω; unfold goodPrefixInd; exact Finset.prod_range_succ (fun k ↦ gind (ω k)) (s + 1)
    rw [hEq]; exact (ih.mono (Filtration.mono _ (Nat.le_succ s))).mul (hstep (s + 1))

private lemma loadMatrix_stay_rec_step {Q κ : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ) (hδlt : δ < ρ / (2 * (Q : ℝ)))
    (hn2 : 2 ≤ ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ) (u : Fin Q) (s : ℕ)
    (ω : ℕ → ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ) :
    let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
    ‖loadMatrixDelta σ₀ (ω (s + 1)) u‖ ^ 2 * goodPrefixInd ρ δ (s + 1) ω -
        δ * Real.sqrt (Q : ℝ) / (1 - ρ) ≤
      (1 - 2 / (n : ℝ)) * (‖loadMatrixDelta σ₀ (ω s) u‖ ^ 2 * goodPrefixInd ρ δ s ω -
        δ * Real.sqrt (Q : ℝ) / (1 - ρ)) +
        ((Q : ℝ) / ((n : ℝ) ^ 2 * (1 - ρ) ^ 2) + (Q : ℝ) / (n : ℝ) ^ 2 +
          goodPrefixInd ρ δ s ω * loadMatrixSqNoise ρ σ₀ (ω s) (ω (s + 1)) u) := by
  intro n
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  obtain ⟨_, hκ, _, _, _⟩ := floor_pos_params hρ0 hρ1 hn_pos
  have hu_pos := (loadCount_gt_of_mem_configGoodSet hQpos hρ0 hδlt hσ₀ hκ u).2.2
  have hsq_id : ‖loadMatrixDelta σ₀ (ω (s + 1)) u‖ ^ 2 =
      ‖loadMatrixSqXvec ρ σ₀ (ω s) u‖ ^ 2 + loadMatrixSqNoise ρ σ₀ (ω s) (ω (s + 1)) u := by
    have hadd : loadMatrixDelta σ₀ (ω (s + 1)) u =
        loadMatrixSqXvec ρ σ₀ (ω s) u + loadMatrixDeltaNoise ρ σ₀ (ω s) (ω (s + 1)) u := by
      dsimp only [loadMatrixSqXvec]; rw [loadMatrixDeltaNoise_def, add_sub_cancel]
    rw [hadd, norm_add_sq_real]; dsimp only [loadMatrixSqNoise]; ring
  have hxvec_le : ‖loadMatrixSqXvec ρ σ₀ (ω s) u‖ ^ 2 * goodPrefixInd ρ δ s ω ≤
      (1 - 1 / (n : ℝ)) ^ 2 * ‖loadMatrixDelta σ₀ (ω s) u‖ ^ 2 * goodPrefixInd ρ δ s ω +
        (Q : ℝ) / ((n : ℝ) ^ 2 * (1 - ρ) ^ 2) +
        2 * δ * Real.sqrt (Q : ℝ) / ((1 - ρ) * (n : ℝ)) := by
    rcases goodPrefixInd_cases ρ δ s ω with h0 | h1
    · rw [h0, mul_zero, mul_zero, zero_add]; positivity
    · rw [h1, mul_one, mul_one]
      have hΔ_le := mem_configGoodSet_iff.mp (goodPrefixInd_eq_one_iff.mp h1 s le_rfl)
      have hΔ_sq := norm_loadDelta_sq_le hρ0.le hρ1.le (toLoad (ω s))
      have hM_half := norm_loadMatrixDelta_le_half_sqrt hQpos (ω s) u hu_pos
      have h1m_nn : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hn_r]; exact hn_ge1
      have h1m_le : 1 - 1 / (n : ℝ) ≤ 1 := by linarith [div_pos one_pos hn_r]
      dsimp only [loadMatrixSqXvec]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h1m_nn,
        Real.norm_of_nonneg (by positivity), mul_pow, mul_pow,
        real_inner_smul_left, real_inner_smul_right]
      have hcross : -(2 * ((1 - 1 / (n : ℝ)) * ((1 / ((n : ℝ) * (1 - ρ))) *
          inner ℝ (loadMatrixDelta σ₀ (ω s) u) (loadDelta Q n κ ρ (toLoad (ω s)))))) ≤
          2 * δ * Real.sqrt (Q : ℝ) / ((1 - ρ) * (n : ℝ)) := by
        have hprod : |inner ℝ (loadMatrixDelta σ₀ (ω s) u)
            (loadDelta Q n κ ρ (toLoad (ω s)))| ≤ Real.sqrt (Q : ℝ) * δ :=
          (abs_real_inner_le_norm _ _).trans ((mul_le_mul hM_half hΔ_le (norm_nonneg _)
            (by positivity)).trans_eq (by ring))
        have hcoef_le : 2 * ((1 - 1 / (n : ℝ)) * (1 / ((n : ℝ) * (1 - ρ)))) ≤
            2 / ((1 - ρ) * (n : ℝ)) := by
          have hnn : 0 ≤ 1 / ((n : ℝ) * (1 - ρ)) := by positivity
          have := mul_le_mul_of_nonneg_right h1m_le hnn
          linarith [show 2 * (1 * (1 / ((n : ℝ) * (1 - ρ)))) = 2 / ((1 - ρ) * (n : ℝ)) by ring]
        calc _ = (2 * ((1 - 1 / (n : ℝ)) * (1 / ((n : ℝ) * (1 - ρ))))) *
                (-inner ℝ (loadMatrixDelta σ₀ (ω s) u) (loadDelta Q n κ ρ (toLoad (ω s)))) :=
              by ring
          _ ≤ (2 / ((1 - ρ) * (n : ℝ))) * (Real.sqrt (Q : ℝ) * δ) :=
              (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hprod).1])
                (by positivity)).trans (mul_le_mul_of_nonneg_right hcoef_le (by positivity))
          _ = 2 * δ * Real.sqrt (Q : ℝ) / ((1 - ρ) * (n : ℝ)) := by ring
      have hquad : (1 / ((n : ℝ) * (1 - ρ))) ^ 2 * ‖loadDelta Q n κ ρ (toLoad (ω s))‖ ^ 2 ≤
          (Q : ℝ) / ((n : ℝ) ^ 2 * (1 - ρ) ^ 2) :=
        (mul_le_mul_of_nonneg_left hΔ_sq (sq_nonneg _)).trans_eq
          (by field_simp [hn_r.ne', h1mρ.ne'])
      linarith
  have hstep1 : ‖loadMatrixDelta σ₀ (ω (s + 1)) u‖ ^ 2 * goodPrefixInd ρ δ (s + 1) ω ≤
      ‖loadMatrixSqXvec ρ σ₀ (ω s) u‖ ^ 2 * goodPrefixInd ρ δ s ω +
        goodPrefixInd ρ δ s ω * loadMatrixSqNoise ρ σ₀ (ω s) (ω (s + 1)) u :=
    (mul_le_mul_of_nonneg_left (goodPrefixInd_succ_le ρ δ s ω) (sq_nonneg _)).trans_eq
      (by rw [hsq_id]; ring)
  have hsq_M : (1 / (n : ℝ) ^ 2) * (‖loadMatrixDelta σ₀ (ω s) u‖ ^ 2 * goodPrefixInd ρ δ s ω) ≤
      (Q : ℝ) / (n : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (sq_nonneg _)
      (goodPrefixInd_le_one ρ δ s ω)).trans (norm_loadMatrixDelta_sq_le σ₀ (ω s) u))
      (by positivity)).trans_eq (by ring)
  have halg : (1 - 1 / (n : ℝ)) ^ 2 * ‖loadMatrixDelta σ₀ (ω s) u‖ ^ 2 * goodPrefixInd ρ δ s ω +
      2 * δ * Real.sqrt (Q : ℝ) / ((1 - ρ) * (n : ℝ)) - δ * Real.sqrt (Q : ℝ) / (1 - ρ) =
      (1 - 2 / (n : ℝ)) * (‖loadMatrixDelta σ₀ (ω s) u‖ ^ 2 * goodPrefixInd ρ δ s ω -
        δ * Real.sqrt (Q : ℝ) / (1 - ρ)) +
        (1 / (n : ℝ) ^ 2) * (‖loadMatrixDelta σ₀ (ω s) u‖ ^ 2 * goodPrefixInd ρ δ s ω) := by
    field_simp [hn_r.ne', h1mρ.ne']; ring
  linarith

private noncomputable def loadMatrixStayNoise {Q n κ : ℕ} (ρ δ : ℝ)
    (σ₀ : ConfigSpace Q n κ) (u : Fin Q) (s : ℕ) (ω : ℕ → ConfigSpace Q n κ) : ℝ :=
  if s = 0 then 0
  else ((Q : ℝ) / ((n : ℝ) ^ 2 * (1 - ρ) ^ 2) + (Q : ℝ) / (n : ℝ) ^ 2) +
    goodPrefixInd ρ δ (s - 1) ω * loadMatrixSqNoise ρ σ₀ (ω (s - 1)) (ω s) u

private lemma loadMatrixStayNoise_bounds {Q κ : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδlt : δ < ρ / (2 * (Q : ℝ)))
    (hn2 : 2 ≤ ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ σ_star : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ) (u : Fin Q) (s : ℕ) :
    let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
    let μ := glauberChainLaw Q n κ (Measure.dirac σ_star)
    let C_M : ℝ := 47 * (Q : ℝ) ^ 2 / (1 - ρ) ^ 3
    StronglyMeasurable[Filtration.piLE (s + 1)] (loadMatrixStayNoise ρ δ σ₀ u (s + 1)) ∧
    Integrable (loadMatrixStayNoise ρ δ σ₀ u (s + 1)) μ ∧
    (∀ᵐ ω ∂μ, |loadMatrixStayNoise ρ δ σ₀ u (s + 1) ω| ≤ C_M / (n : ℝ)) ∧
    (∀ᵐ ω ∂μ, |μ[loadMatrixStayNoise ρ δ σ₀ u (s + 1) | Filtration.piLE s] ω| ≤
      C_M / (n : ℝ) ^ 2) := by
  intro n μ C_M
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have h1mρ_le : 1 - ρ ≤ 1 := by linarith
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  obtain ⟨hMtilde_abs, hMtilde_exp⟩ := loadMatrix_sq_Mtilde_bounds hQ hρ0 hρ1 hδlt hn_pos hσ₀ u
  let constErr : ℝ := (Q : ℝ) / ((n : ℝ) ^ 2 * (1 - ρ) ^ 2) + (Q : ℝ) / (n : ℝ) ^ 2
  have hM_eq : loadMatrixStayNoise ρ δ σ₀ u (s + 1) =
      fun ω ↦ constErr + goodPrefixInd ρ δ s ω * loadMatrixSqNoise ρ σ₀ (ω s) (ω (s + 1)) u := by
    ext ω; dsimp only [loadMatrixStayNoise, constErr]
    rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero s)), Nat.add_sub_cancel]
  have hconstErr_le : constErr ≤ 2 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2) := by
    have hden1 : (1 - ρ) ^ 3 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (1 - ρ) ^ 2 := by
      have : (1 - ρ) ^ 3 ≤ (1 - ρ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    have ha : (Q : ℝ) / ((n : ℝ) ^ 2 * (1 - ρ) ^ 2) ≤ (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2) :=
      div_le_div₀ (by positivity) (by nlinarith) (by positivity) hden1
    have hb : (Q : ℝ) / (n : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2) :=
      div_le_div₀ (by positivity) (by nlinarith) (by positivity)
        (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith))
    dsimp only [constErr]; rw [show 2 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2) =
      (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2) + (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2) by ring]
    linarith
  have hprod_int : Integrable
      (fun ω ↦ goodPrefixInd ρ δ s ω * loadMatrixSqNoise ρ σ₀ (ω s) (ω (s + 1)) u) μ :=
    (integrable_pair_glauberChainLaw (Measure.dirac σ_star) s
      (fun σ σ' ↦ loadMatrixSqNoise ρ σ₀ σ σ' u)).bdd_mul (c := 1)
      ((goodPrefixInd_stronglyMeasurable ρ δ s).mono (Filtration.piLE.le s)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (goodPrefixInd_nonneg ρ δ s ω)]
        exact goodPrefixInd_le_one ρ δ s ω)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM_eq]
    classical
    have hm2 : StronglyMeasurable[Filtration.piLE (s + 1)]
        (fun ω : ℕ → ConfigSpace Q n κ ↦ loadMatrixSqNoise ρ σ₀ (ω s) (ω (s + 1)) u) := by
      have hdecomp : (fun ω : ℕ → ConfigSpace Q n κ ↦ loadMatrixSqNoise ρ σ₀ (ω s) (ω (s + 1)) u) =
          fun ω ↦ ∑ σ : ConfigSpace Q n κ,
            (if ω s = σ then (1 : ℝ) else 0) * loadMatrixSqNoise ρ σ₀ σ (ω (s + 1)) u := by
        ext ω; rw [Finset.sum_eq_single (ω s)]
        · simp
        · intro σ _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdecomp]
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun σ _ ↦ ?_
      have h1 : StronglyMeasurable[Filtration.piLE (s + 1)]
          (fun ω : ℕ → ConfigSpace Q n κ ↦ if ω s = σ then (1 : ℝ) else 0) :=
        ((Measurable.of_discrete (f := fun x : ConfigSpace Q n κ ↦ if x = σ then (1 : ℝ) else 0)
          ).stronglyMeasurable.comp_measurable (Filtration.adapted_piLE s)).mono
            (Filtration.mono _ (Nat.le_succ s))
      have h2 : StronglyMeasurable[Filtration.piLE (s + 1)]
          (fun ω : ℕ → ConfigSpace Q n κ ↦ loadMatrixSqNoise ρ σ₀ σ (ω (s + 1)) u) :=
        (Measurable.of_discrete (f := fun x : ConfigSpace Q n κ ↦
          loadMatrixSqNoise ρ σ₀ σ x u)).stronglyMeasurable.comp_measurable
            (Filtration.adapted_piLE (s + 1))
      exact h1.mul h2
    exact stronglyMeasurable_const.add
      (((goodPrefixInd_stronglyMeasurable ρ δ s).mono (Filtration.mono _ (Nat.le_succ s))).mul hm2)
  · rw [hM_eq]; exact (integrable_const _).add hprod_int
  · rw [hM_eq]; filter_upwards [glauber_step_ae_pos (Measure.dirac σ_star) s] with ω hpos
    have h1 : |constErr| ≤ 2 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ)) := by
      rw [abs_of_nonneg (by dsimp only [constErr]; positivity)]
      exact hconstErr_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith, pow_pos h1mρ 3]))
    have h2 : |goodPrefixInd ρ δ s ω * loadMatrixSqNoise ρ σ₀ (ω s) (ω (s + 1)) u| ≤
        45 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (goodPrefixInd_nonneg ρ δ s ω)]
      exact ((mul_le_mul (goodPrefixInd_le_one ρ δ s ω) (hMtilde_abs _ _ hpos) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)).trans (div_le_div_of_nonneg_left (by positivity)
          (by positivity) (by
            rw [show (1 - ρ) ^ 3 * (n : ℝ) = (1 - ρ) * ((1 - ρ) ^ 2 * (n : ℝ)) by ring]
            exact mul_le_of_le_one_left (by positivity) h1mρ_le))
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by
      dsimp only [C_M]; rw [div_div, ← add_div, show 2 * (Q : ℝ) ^ 2 + 45 * (Q : ℝ) ^ 2 =
        47 * (Q : ℝ) ^ 2 by ring]))
  · rw [hM_eq]
    filter_upwards [condExp_add (μ := μ) (integrable_const constErr) hprod_int (Filtration.piLE s),
      condExp_mul_of_stronglyMeasurable_left (μ := μ) (goodPrefixInd_stronglyMeasurable ρ δ s)
        hprod_int (integrable_pair_glauberChainLaw (Measure.dirac σ_star) s
          (fun σ σ' ↦ loadMatrixSqNoise ρ σ₀ σ σ' u)),
      condExp_pair_glauberChainLaw (Measure.dirac σ_star) s
        (fun σ σ' ↦ loadMatrixSqNoise ρ σ₀ σ σ' u)] with ω ha hm hp
    change |μ[(fun _ ↦ constErr) + fun ω' ↦
      goodPrefixInd ρ δ s ω' * loadMatrixSqNoise ρ σ₀ (ω' s) (ω' (s + 1)) u |
        Filtration.piLE s] ω| ≤ _
    rw [ha, Pi.add_apply, condExp_const (Filtration.piLE.le s)]
    change |constErr + μ[goodPrefixInd ρ δ s *
      fun ω' ↦ loadMatrixSqNoise ρ σ₀ (ω' s) (ω' (s + 1)) u | Filtration.piLE s] ω| ≤ _
    rw [hm, Pi.mul_apply, hp]
    have hconstErr_nn : 0 ≤ constErr := by dsimp only [constErr]; positivity
    have h1 : |constErr| ≤ 2 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2) := by
      rw [abs_of_nonneg hconstErr_nn]; exact hconstErr_le
    have h2 : |goodPrefixInd ρ δ s ω * ∑ σ' : ConfigSpace Q n κ,
        glauberMatrix Q n κ (ω s) σ' * loadMatrixSqNoise ρ σ₀ (ω s) σ' u| ≤
        28 * (Q : ℝ) ^ 2 / ((1 - ρ) ^ 3 * (n : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (goodPrefixInd_nonneg ρ δ s ω)]
      exact (mul_le_mul (goodPrefixInd_le_one ρ δ s ω) (hMtilde_exp (ω s)) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    exact (abs_add_le _ _).trans (by
      dsimp only [C_M]; rw [div_div]
      have hnum : 2 * (Q : ℝ) ^ 2 + 28 * (Q : ℝ) ^ 2 ≤ 47 * (Q : ℝ) ^ 2 := by nlinarith
      refine (add_le_add h1 h2).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right hnum (by positivity))

private lemma configMatrixGoodSet_single_stay_tail {Q κ : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ) (hδlt : δ < ρ / (2 * (Q : ℝ)))
    (hn2 : 2 ≤ ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    (hnR : (lemGeneralThreshold 2 (47 * (Q : ℝ) ^ 2 / (1 - ρ) ^ 3) / δ ^ 2) ^ 2 ≤
      (⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ : ℝ))
    {σ₀ σ_star : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ)
    (hσ_star : σ_star ∈ configMatrixGoodSet σ₀ δ) (u : Fin Q) (t : ℕ) :
    let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
    let μ := glauberChainLaw Q n κ (Measure.dirac σ_star)
    μ.real {ω | goodPrefixInd ρ δ t ω = 1 ∧
        δ * Real.sqrt (Q : ℝ) / (1 - ρ) + δ ^ 2 ≤ ‖loadMatrixDelta σ₀ (ω t) u‖ ^ 2} ≤
      Real.exp (-lemGeneralRate 2 (47 * (Q : ℝ) ^ 2 / (1 - ρ) ^ 3) * δ ^ 4 * (n : ℝ)) := by
  intro n μ
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  let C_M : ℝ := 47 * (Q : ℝ) ^ 2 / (1 - ρ) ^ 3; have hCM_pos : 0 < C_M := by positivity
  let c₀ : ℝ := lemGeneralRate 2 C_M; let R₀ : ℝ := lemGeneralThreshold 2 C_M
  have hR₀_pos : 0 < R₀ := lemGeneralThreshold_pos two_pos hCM_pos
  let X : ℕ → (ℕ → ConfigSpace Q n κ) → ℝ := fun s ω ↦
    ‖loadMatrixDelta σ₀ (ω s) u‖ ^ 2 * goodPrefixInd ρ δ s ω - δ * Real.sqrt (Q : ℝ) / (1 - ρ)
  have hX_adp : StronglyAdapted (Filtration.piLE : Filtration ℕ _) X := fun s ↦
    (((Measurable.of_discrete (f := fun σ : ConfigSpace Q n κ ↦
      ‖loadMatrixDelta σ₀ σ u‖ ^ 2)).stronglyMeasurable.comp_measurable
        (Filtration.adapted_piLE s)).mul (goodPrefixInd_stronglyMeasurable ρ δ s)).sub
      stronglyMeasurable_const
  have hX_int : ∀ s, Integrable (X s) μ := fun s ↦
    ((integrable_eval_glauberChainLaw (Measure.dirac σ_star) s
      (fun σ ↦ ‖loadMatrixDelta σ₀ σ u‖ ^ 2)).bdd_mul (c := 1)
        ((goodPrefixInd_stronglyMeasurable ρ δ s).mono (Filtration.piLE.le s)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (goodPrefixInd_nonneg ρ δ s ω)]
          exact goodPrefixInd_le_one ρ δ s ω)
      |>.congr (Eventually.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)).sub
      (integrable_const _)
  have hM := fun s ↦ loadMatrixStayNoise_bounds (σ_star := σ_star) hQ hρ0 hρ1 hδlt hn2 hσ₀ u s
  have hrec : ∀ s < t, ∀ᵐ ω ∂μ, X (s + 1) ω ≤
      (1 - 2 / (n : ℝ)) * X s ω + loadMatrixStayNoise ρ δ σ₀ u (s + 1) ω :=
    fun s _ ↦ Eventually.of_forall fun ω ↦ by
      have hMeq : loadMatrixStayNoise ρ δ σ₀ u (s + 1) ω =
          ((Q : ℝ) / ((n : ℝ) ^ 2 * (1 - ρ) ^ 2) + (Q : ℝ) / (n : ℝ) ^ 2) +
            goodPrefixInd ρ δ s ω * loadMatrixSqNoise ρ σ₀ (ω s) (ω (s + 1)) u := by
        dsimp only [loadMatrixStayNoise]
        rw [ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero s)), Nat.add_sub_cancel]
      rw [hMeq]; exact loadMatrix_stay_rec_step hQ hρ0 hρ1 hδ0 hδlt hn2 hσ₀ u s ω
  let R : ℝ := δ ^ 2 * Real.sqrt (n : ℝ)
  have htail := measureReal_ge_pow_mul_add_div_sqrt_le_exp (μ := μ) (ℱ := Filtration.piLE)
    (lam := 2) (C := C_M) (N := (n : ℝ)) two_pos hCM_pos hn_ge2r hX_adp hX_int
    (fun s ↦ (hM s).1) (fun s ↦ (hM s).2.1) t hrec (fun s _ ↦ (hM s).2.2.1)
    (fun s _ ↦ (hM s).2.2.2) (le_mul_sqrt_of_div_sq_le_lm hR₀_pos.le (sq_pos_of_pos hδ0) hnR)
  change _ ≤ Real.exp (-c₀ * R ^ 2) at htail
  rw [show -c₀ * R ^ 2 = -c₀ * δ ^ 4 * (n : ℝ) by
    dsimp only [R]; rw [mul_pow, Real.sq_sqrt hn_r.le]; ring] at htail
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans htail
  filter_upwards [glauberChainLaw_dirac_eval_zero_ae σ_star] with ω hω0 ⟨h1, hge⟩
  change (1 - 2 / (n : ℝ)) ^ t * X 0 ω + R / Real.sqrt (n : ℝ) ≤ X t ω
  have hX0_le : X 0 ω ≤ 0 := by
    dsimp only [X]; rw [hω0]
    have h0_mul : ‖loadMatrixDelta σ₀ σ_star u‖ ^ 2 * goodPrefixInd ρ δ 0 ω ≤ δ ^ 2 :=
      (mul_le_of_le_one_right (sq_nonneg _) (goodPrefixInd_le_one ρ δ 0 ω)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (mem_configMatrixGoodSet_iff.mp hσ_star u) 2)
    have hδ_lt_1 : δ < 1 := lt_of_lt_of_le hδlt ((div_le_one (by positivity)).mpr (by linarith))
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hQ1
    have h1_le : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) / (1 - ρ) := (one_le_div h1mρ).mpr (by linarith)
    have : δ ^ 2 ≤ δ * (Real.sqrt (Q : ℝ) / (1 - ρ)) := by nlinarith
    linarith [show δ * (Real.sqrt (Q : ℝ) / (1 - ρ)) = δ * Real.sqrt (Q : ℝ) / (1 - ρ) by ring]
  have hpow_le : (1 - 2 / (n : ℝ)) ^ t * X 0 ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg (by rw [sub_nonneg, div_le_one hn_r]; exact hn_ge2r) t) hX0_le
  dsimp only [X]; rw [h1, mul_one, mul_div_cancel_right₀ (δ ^ 2) (Real.sqrt_pos.mpr hn_r).ne']
  linarith

/-- Typical load-matrix stability: for $Q \ge 2$,
$0 < \rho < 1$, and $0 < \delta < \rho / (2 Q)$, starting from $\sigma_\ast \in
\mathcal{S}(\sigma_0, \delta)$ with $\sigma_0 \in \mathcal{S}(\delta)$, the chain remains inside
$\mathcal{S}(\sigma_0, c_\star \sqrt{\delta})$ for all $0 \le t \le n^2$ except with probability
at most $e^{-c_\delta n}$ for all $n \ge n_\delta$. -/
theorem configMatrixGoodSet_stay_bound {Q : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ) (hδlt : δ < ρ / (2 * (Q : ℝ))) :
    ∃ c_δ > 0, ∃ n_δ : ℕ, ∀ κ : ℕ,
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      n_δ ≤ n →
        ∀ σ₀ ∈ configGoodSet Q n κ ρ δ,
        ∀ σ_star ∈ configMatrixGoodSet σ₀ δ,
          (glauberChainLaw Q n κ (Measure.dirac σ_star)).real
            (⋃ t ≤ n ^ 2,
              {ω | ω t ∉ configMatrixGoodSet σ₀ (loadMatrixGoodConstant Q ρ * Real.sqrt δ)}) ≤
            Real.exp (-c_δ * (n : ℝ)) := by
  classical
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  obtain ⟨c_stay, hc_stay, n_stay, hstay⟩ := configGoodSet_stay_bound_n hQ hρ0 hρ1 hδ0
  let C_M : ℝ := 47 * (Q : ℝ) ^ 2 / (1 - ρ) ^ 3; have hCM_pos : 0 < C_M := by positivity
  let c₀ : ℝ := lemGeneralRate 2 C_M; let R₀ : ℝ := lemGeneralThreshold 2 C_M
  have hc₀_pos : 0 < c₀ := lemGeneralRate_pos two_pos hCM_pos
  have hR₀_pos : 0 < R₀ := lemGeneralThreshold_pos two_pos hCM_pos
  let c_δ : ℝ := min (c_stay / 2) (c₀ * δ ^ 4 / 2)
  have hcδ_pos : 0 < c_δ := lt_min (by positivity) (by positivity)
  let n_δ : ℕ := max (max n_stay 2) (max (⌈1 / ((1 - ρ) * δ)⌉₊ + 1)
    (max ⌈(R₀ / δ ^ 2) ^ 2⌉₊ ⌈12 * (Q : ℝ) / c_δ ^ 3⌉₊))
  refine ⟨c_δ, hcδ_pos, n_δ, fun κ ↦ ?_⟩; intro n hn σ₀ hσ₀ σ_star hσ_star; let N : ℕ := κ * Q
  have hn_stay : n_stay ≤ n := by omega
  have hn_ge2 : 2 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_floor_err : 1 / ((1 - ρ) * δ) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    have : ⌈1 / ((1 - ρ) * δ)⌉₊ ≤ n := by omega
    exact_mod_cast this)
  have hn_R : (R₀ / δ ^ 2) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    have : ⌈(R₀ / δ ^ 2) ^ 2⌉₊ ≤ n := by omega
    exact_mod_cast this)
  have hn_exp : 12 * (Q : ℝ) / c_δ ^ 3 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    have : ⌈12 * (Q : ℝ) / c_δ ^ 3⌉₊ ≤ n := by omega
    exact_mod_cast this)
  obtain ⟨hN_pos, hκ, hn_le_N, hn_le_ρN, hn_gt_ρN⟩ := floor_pos_params hρ0 hρ1 hn_pos
  have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hσ_star_good : σ_star ∈ configGoodSet Q n κ ρ δ := by
    rw [mem_configGoodSet_iff]
    have h1 := norm_loadDelta_le_of_mem_configMatrixGoodSet (ρ := ρ) hQpos hκ
      (fun u ↦ (loadCount_gt_of_mem_configGoodSet hQpos hρ0 hδlt hσ₀ hκ u).2.2) hσ_star
    have ht1 : δ * (n : ℝ) / (N : ℝ) ≤ δ * ρ := by rw [div_le_iff₀ hN_r]; nlinarith
    have habs : |ρ - (n : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hN_r).mpr hn_le_ρN)), sub_le_iff_le_add,
        ← add_div, le_div_iff₀ hN_r]; linarith
    have ht2 : |ρ - (n : ℝ) / (N : ℝ)| / Real.sqrt (Q : ℝ) ≤ (1 - ρ) * δ := by
      have hsqrtQ : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hQ1
      calc _ ≤ (1 / (N : ℝ)) / Real.sqrt (Q : ℝ) :=
            div_le_div_of_nonneg_right habs (Real.sqrt_nonneg _)
        _ ≤ 1 / (N : ℝ) := div_le_self (by positivity) hsqrtQ
        _ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_left zero_le_one hn_r (Nat.cast_le.mpr hn_le_N)
        _ ≤ (1 - ρ) * δ := (div_le_iff₀ hn_r).mpr
            (by linarith [(div_le_iff₀ (by positivity : 0 < (1 - ρ) * δ)).mp hn_floor_err])
    linarith
  let μ := glauberChainLaw Q n κ (Measure.dirac σ_star)
  have hcover : (⋃ t ≤ n ^ 2, {ω : ℕ → ConfigSpace Q n κ |
      ω t ∉ configMatrixGoodSet σ₀ (loadMatrixGoodConstant Q ρ * Real.sqrt δ)}) ⊆
      (⋃ t ≤ n ^ 2, {ω : ℕ → ConfigSpace Q n κ | ω t ∉ configGoodSet Q n κ ρ (2 * δ)}) ∪
      ⋃ u ∈ (Finset.univ : Finset (Fin Q)), ⋃ t ∈ Finset.Iic (n ^ 2),
        {ω : ℕ → ConfigSpace Q n κ | goodPrefixInd ρ δ t ω = 1 ∧
          δ * Real.sqrt (Q : ℝ) / (1 - ρ) + δ ^ 2 ≤ ‖loadMatrixDelta σ₀ (ω t) u‖ ^ 2} := by
    intro ω hω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω; obtain ⟨t, ht, hnot⟩ := hω
    by_cases hall : ∀ k ≤ t, ω k ∈ configGoodSet Q n κ ρ (2 * δ)
    · right; rw [mem_configMatrixGoodSet_iff] at hnot; push Not at hnot; obtain ⟨u, hu_gt⟩ := hnot
      refine Set.mem_iUnion₂.mpr ⟨u, Finset.mem_univ u, Set.mem_iUnion₂.mpr
        ⟨t, Finset.mem_Iic.mpr ht, goodPrefixInd_eq_one_iff.mpr hall, ?_⟩⟩
      have hcm_nn : 0 ≤ loadMatrixGoodConstant Q ρ * Real.sqrt δ :=
        mul_nonneg (loadMatrixGoodConstant_pos hQpos hρ0 hρ1).le (Real.sqrt_nonneg δ)
      have hsq_gt := sq_lt_sq' (by linarith) hu_gt
      rw [mul_pow, loadMatrixGoodConstant_def, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hδ0.le] at hsq_gt
      have : δ ^ 2 < (ρ / (2 * (Q : ℝ))) * δ := by nlinarith
      linarith [show (Real.sqrt (Q : ℝ) / (1 - ρ) + ρ / (2 * (Q : ℝ))) * δ =
        δ * Real.sqrt (Q : ℝ) / (1 - ρ) + (ρ / (2 * (Q : ℝ))) * δ by ring]
    · left; push Not at hall; obtain ⟨k, hk, hbad⟩ := hall
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk.trans ht, hbad⟩⟩
  have hpart1 : μ.real (⋃ t ≤ n ^ 2, {ω | ω t ∉ configGoodSet Q n κ ρ (2 * δ)}) ≤
      Real.exp (-2 * c_δ * (n : ℝ)) :=
    (hstay κ hn_stay σ_star hσ_star_good).trans (Real.exp_le_exp.mpr (by
      have : 2 * c_δ ≤ c_stay := by linarith [min_le_left (c_stay / 2) (c₀ * δ ^ 4 / 2)]
      nlinarith))
  have hpart2 : μ.real (⋃ u ∈ (Finset.univ : Finset (Fin Q)), ⋃ t ∈ Finset.Iic (n ^ 2),
      {ω : ℕ → ConfigSpace Q n κ | goodPrefixInd ρ δ t ω = 1 ∧
        δ * Real.sqrt (Q : ℝ) / (1 - ρ) + δ ^ 2 ≤ ‖loadMatrixDelta σ₀ (ω t) u‖ ^ 2}) ≤
      (Q : ℝ) * ((n ^ 2 + 1 : ℕ) : ℝ) * Real.exp (-2 * c_δ * (n : ℝ)) := by
    have hterm : ∀ (u : Fin Q) (t : ℕ),
        μ.real {ω : ℕ → ConfigSpace Q n κ | goodPrefixInd ρ δ t ω = 1 ∧
            δ * Real.sqrt (Q : ℝ) / (1 - ρ) + δ ^ 2 ≤ ‖loadMatrixDelta σ₀ (ω t) u‖ ^ 2} ≤
          Real.exp (-2 * c_δ * (n : ℝ)) := fun u t ↦
      (configMatrixGoodSet_single_stay_tail hQ hρ0 hρ1 hδ0 hδlt hn_ge2 hn_R hσ₀ hσ_star u t).trans
        (Real.exp_le_exp.mpr (by
          have hle : 2 * c_δ ≤ c₀ * δ ^ 4 := by
            linarith [min_le_right (c_stay / 2) (c₀ * δ ^ 4 / 2)]
          dsimp only [c₀, C_M] at hle; nlinarith))
    exact (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun u _ ↦
      (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun t _ ↦ hterm u t).trans_eq
        (by rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]))).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]))
  have hpoly : 1 + (Q : ℝ) * ((n ^ 2 + 1 : ℕ) : ℝ) ≤ Real.exp (c_δ * (n : ℝ)) := by
    have htaylor := Real.sum_le_exp_of_nonneg (x := c_δ * (n : ℝ)) (by positivity) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at htaylor
    norm_num at htaylor
    have hcub : 2 * (Q : ℝ) * (n : ℝ) ^ 2 ≤ (c_δ * (n : ℝ)) ^ 3 / 6 := by
      have h1 := (div_le_iff₀ (by positivity : 0 < c_δ ^ 3)).mp hn_exp
      nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (n : ℝ))]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hq_le : (Q : ℝ) * ((n ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (Q : ℝ) * (n : ℝ) ^ 2 := by
      have h1n2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      push_cast; nlinarith [mul_le_mul_of_nonneg_left h1n2 (Nat.cast_nonneg Q)]
    linarith [show 0 ≤ c_δ * (n : ℝ) by positivity, show 0 ≤ (c_δ * (n : ℝ)) ^ 2 / 2 by positivity]
  calc μ.real _ ≤ μ.real _ + μ.real _ :=
        (measureReal_mono hcover (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    _ ≤ (1 + (Q : ℝ) * ((n ^ 2 + 1 : ℕ) : ℝ)) * Real.exp (-2 * c_δ * (n : ℝ)) := by linarith
    _ ≤ Real.exp (c_δ * (n : ℝ)) * Real.exp (-2 * c_δ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = Real.exp (-c_δ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

/-! ### 5. Square-Root Fluctuation Bounds (`Lem:load_matrix_square_root`) -/

/-- Under the stationary initial law `toFiniteMeasure gibbsDist`, the marginal at any time `t`
equals `toFiniteMeasure gibbsDist`. -/
lemma glauberChainLaw_stationary_eval_real {Q n κ : ℕ} (t : ℕ) (A : Set (ConfigSpace Q n κ)) :
    (glauberChainLaw Q n κ (toFiniteMeasure (gibbsDist (Q := Q) (n := n) (κ := κ)))).real
        {ω | ω t ∈ A} =
      (toFiniteMeasure (gibbsDist (Q := Q) (n := n) (κ := κ))).real A := by
  classical
  let π := gibbsDist (Q := Q) (n := n) (κ := κ)
  have hpi_nn : ∀ σ : ConfigSpace Q n κ, 0 ≤ π σ := fun σ ↦ (gibbsDist_pos σ).le
  have hpre : MeasurableSet {ω : ℕ → ConfigSpace Q n κ | ω t ∈ A} := measurableSet_eval_mem t A
  have h1 : (glauberChainLaw Q n κ (toFiniteMeasure π)).real {ω | ω t ∈ A} =
      ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) (ω t) ∂(glauberChainLaw Q n κ (toFiniteMeasure π)) := by
    rw [show (fun ω : ℕ → ConfigSpace Q n κ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω t)) =
        {ω | ω t ∈ A}.indicator (fun _ ↦ (1 : ℝ)) by ext ω; by_cases hω : ω t ∈ A <;> simp [hω],
      integral_indicator_const (1 : ℝ) hpre, smul_eq_mul, mul_one]
  rw [h1, show (toFiniteMeasure π).real A =
      ∫ σ, A.indicator (fun _ ↦ (1 : ℝ)) σ ∂(toFiniteMeasure π) by
    rw [integral_indicator_const (1 : ℝ) (.of_discrete : MeasurableSet A), smul_eq_mul, mul_one],
    glauberChainLaw_def, integral_eval_markovChainLaw (isStochasticMatrix_glauberMatrix Q n κ)
      (glauberKernel_apply_singleton Q n κ) hpi_nn t _,
    (isStationaryMeasure_glauberMatrix_gibbsDist Q n κ).pow t, integral_toFiniteMeasure hpi_nn]

private lemma integral_sq_ge_sq_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  let m : ℝ := ∫ ω, f ω ∂μ
  have h1 : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * m * f ω) μ := hf2.sub (hf.const_mul (2 * m))
  have hexp : ∫ ω, (f ω - m) ^ 2 ∂μ = (∫ ω, (f ω) ^ 2 ∂μ) - m ^ 2 := by
    rw [show (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ ((f ω) ^ 2 - 2 * m * f ω) + m ^ 2 from
        funext fun ω ↦ by ring,
      integral_add h1 (integrable_const _), integral_sub hf2 (hf.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [m]; ring
  linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (f ω - m)]

private lemma geom_sum_two_mul_le {a b : ℝ} (hb0 : 0 ≤ b) (hba : b < a) (t : ℕ) :
    ∑ s ∈ Finset.range t, a ^ s * b ^ (t - 1 - s) ≤ a ^ t / (a - b) := by
  have hident : ∀ k : ℕ,
      (a - b) * ∑ s ∈ Finset.range k, a ^ s * b ^ (k - 1 - s) = a ^ k - b ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hshift : ∑ s ∈ Finset.range k, a ^ s * b ^ (k - s) =
          b * ∑ s ∈ Finset.range k, a ^ s * b ^ (k - 1 - s) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsk := Finset.mem_range.mp hs
        rw [show k - s = (k - 1 - s) + 1 by omega, pow_succ]; ring
      rw [hshift, mul_add, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ih, pow_succ, pow_succ]; ring
  rw [le_div_iff₀' (sub_pos.mpr hba), hident t]; linarith [pow_nonneg hb0 t]

private lemma smoothedNorm_one_step_expectation_le {Q κ : ℕ} {ρ δ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδlt : δ < ρ / (2 * (Q : ℝ)))
    (hn : 0 < ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊)
    {σ₀ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ}
    (hσ₀ : σ₀ ∈ configGoodSet Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ ρ δ) (u : Fin Q)
    (σ : ConfigSpace Q ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊ κ) :
    let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
    ∑ σ' : ConfigSpace Q n κ,
        glauberMatrix Q n κ σ σ' * smoothedNorm n (loadMatrixDelta σ₀ σ' u) ≤
      (1 - 1 / (n : ℝ)) * smoothedNorm n (loadMatrixDelta σ₀ σ u) +
        (1 / ((n : ℝ) * (1 - ρ))) * ‖loadDelta Q n κ ρ (toLoad σ)‖ +
        11 * (Q : ℝ) / ((1 - ρ) ^ 2 * ((n : ℝ) * Real.sqrt (n : ℝ))) := by
  intro n
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_two hQ
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_r
  have h1mn_nn : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hn_r]; exact hn_ge1
  have h1mn_le : 1 - 1 / (n : ℝ) ≤ 1 := by linarith [div_pos one_pos hn_r]
  have hst := isStochasticMatrix_glauberMatrix Q n κ
  let x := (1 - 1 / (n : ℝ)) • loadMatrixDelta σ₀ σ u -
    (1 / ((n : ℝ) * (1 - ρ))) • loadDelta Q n κ ρ (toLoad σ)
  have hphix : smoothedNorm n x ≤ (1 - 1 / (n : ℝ)) * smoothedNorm n (loadMatrixDelta σ₀ σ u) +
      (1 / ((n : ℝ) * (1 - ρ))) * ‖loadDelta Q n κ ρ (toLoad σ)‖ := by
    dsimp only [x]; rw [sub_eq_add_neg]
    exact (smoothedNorm_smul_add_le n h1mn_nn h1mn_le _ _).trans_eq
      (by rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)])
  have hsum_step : ∑ σ' : ConfigSpace Q n κ,
      glauberMatrix Q n κ σ σ' * smoothedNorm n (loadMatrixDelta σ₀ σ' u) ≤
      smoothedNorm n x + inner ℝ (smoothedNormGrad n x)
        (∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' • loadMatrixDeltaNoise ρ σ₀ σ σ' u) +
        (Real.sqrt (n : ℝ) / 2) * ∑ σ' : ConfigSpace Q n κ,
          glauberMatrix Q n κ σ σ' * ‖loadMatrixDeltaNoise ρ σ₀ σ σ' u‖ ^ 2 := by
    calc _ ≤ ∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' *
          (smoothedNorm n x + inner ℝ (smoothedNormGrad n x) (loadMatrixDeltaNoise ρ σ₀ σ σ' u) +
            (Real.sqrt (n : ℝ) / 2) * ‖loadMatrixDeltaNoise ρ σ₀ σ σ' u‖ ^ 2) :=
          Finset.sum_le_sum fun σ' _ ↦ mul_le_mul_of_nonneg_left (by
            rw [show loadMatrixDelta σ₀ σ' u = x + loadMatrixDeltaNoise ρ σ₀ σ σ' u by
              dsimp only [x]; rw [loadMatrixDeltaNoise_def, add_sub_cancel]]
            exact smoothedNorm_add_le hn x _) (hst.nonneg σ σ')
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hst.row_sum σ, one_mul,
            inner_sum, real_inner_smul_right, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlin : inner ℝ (smoothedNormGrad n x)
      (∑ σ' : ConfigSpace Q n κ, glauberMatrix Q n κ σ σ' • loadMatrixDeltaNoise ρ σ₀ σ σ' u) ≤
      3 * (Q : ℝ) / ((1 - ρ) ^ 2 * ((n : ℝ) * Real.sqrt (n : ℝ))) := by
    have h1 := (real_inner_le_norm _ _).trans ((mul_le_mul (norm_smoothedNormGrad_le_one n x)
      (loadMatrixDeltaNoise_mean_norm_le hQ hρ0 hρ1 hδlt hn hσ₀ u σ)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hden : (1 - ρ) ^ 2 * ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ (1 - ρ) ^ 2 * (n : ℝ) ^ 2 := by
      have hmul : (n : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (sqrt_le_self_of_one_le hn_ge1) hn_r.le
      exact mul_le_mul_of_nonneg_left hmul (sq_nonneg _)
    have hnum : (3 : ℝ) ≤ 3 * (Q : ℝ) := by linarith
    exact h1.trans (div_le_div₀ (by positivity) hnum (by positivity) hden)
  have hquad : (Real.sqrt (n : ℝ) / 2) * ∑ σ' : ConfigSpace Q n κ,
      glauberMatrix Q n κ σ σ' * ‖loadMatrixDeltaNoise ρ σ₀ σ σ' u‖ ^ 2 ≤
      8 * (Q : ℝ) / ((1 - ρ) ^ 2 * ((n : ℝ) * Real.sqrt (n : ℝ))) :=
    (mul_le_mul_of_nonneg_left (loadMatrixDeltaNoise_sq_mean_le hQ hρ0 hρ1 hδlt hn hσ₀ u σ)
      (by positivity)).trans_eq (by
        have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_r.le
        field_simp [h1mρ.ne', hn_r.ne', hsqrt_n_pos.ne']; nlinarith [hsq])
  linarith [show 3 * (Q : ℝ) / ((1 - ρ) ^ 2 * ((n : ℝ) * Real.sqrt (n : ℝ))) +
    8 * (Q : ℝ) / ((1 - ρ) ^ 2 * ((n : ℝ) * Real.sqrt (n : ℝ))) =
      11 * (Q : ℝ) / ((1 - ρ) ^ 2 * ((n : ℝ) * Real.sqrt (n : ℝ))) by ring]

/-- Square-root fluctuation bound valid for any initial
probability measure $\nu$ on `ConfigSpace Q n κ`. -/
theorem configMatrixGoodSet_square_root_bound_of_law {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ κ : ℕ,
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      n₀ ≤ n →
        ∀ δ : ℝ, 0 < δ → δ < ρ / (2 * (Q : ℝ)) →
        ∀ σ₀ ∈ configGoodSet Q n κ ρ δ,
        ∀ (ν : Measure (ConfigSpace Q n κ)) [IsProbabilityMeasure ν] (R : ℝ), 1 < R →
          (glauberChainLaw Q n κ ν).real
            {ω | ω (glauberCutoffTime n) ∉ configMatrixGoodSet σ₀ (R / Real.sqrt (n : ℝ))} ≤
              C * (Q : ℝ) ^ 2 / R := by
  classical
  have hQpos : 0 < Q := lt_of_lt_of_le Nat.zero_lt_two hQ
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  obtain ⟨C_exp, hC_exp, N₀, hExp⟩ := load_norm_sq_expectation_le hQ hρ0 hρ1
  let γ : ℝ := loadGamma ρ; have hγ_pos : 0 < γ := loadGamma_pos hρ0 hρ1
  let C₂ : ℝ := 11 / (1 - ρ) ^ 2 + Real.sqrt C_exp / (1 - ρ)
  let C₃ : ℝ := 1 + 4 / ρ + C₂; let C : ℝ := max 2 (2 * C₃)
  have hC₂_pos : 0 < C₂ := by positivity
  have hC₃_pos : 0 < C₃ := by positivity
  let n₀ : ℕ := max (max N₀ 2) (max (⌈2 / ρ⌉₊ + 1) (⌈γ⌉₊ + 1))
  refine ⟨C, lt_of_lt_of_le two_pos (le_max_left _ _), n₀, fun κ ↦ ?_⟩
  intro n hn δ _ hδlt σ₀ hσ₀ ν _ R hR; let N : ℕ := κ * Q
  have hn_N0 : N₀ ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_r
  have h2ρ_le : 2 / ρ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by
    have : ⌈2 / ρ⌉₊ ≤ n := by omega
    exact_mod_cast this)
  have hγ_lt_n : γ < (n : ℝ) := by
    have hcast : (⌈γ⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast show ⌈γ⌉₊ + 1 ≤ n by omega
    linarith [Nat.le_ceil γ]
  obtain ⟨hN_pos, _, hn_le_N, _, hn_gt_ρN⟩ := floor_pos_params hρ0 hρ1 hn_pos
  have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_le_Nr : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_le_N
  let μ := glauberChainLaw Q n κ ν; let tn : ℕ := glauberCutoffTime n
  by_cases hR2 : R ≤ 2
  · calc μ.real {ω | ω tn ∉ configMatrixGoodSet σ₀ (R / Real.sqrt (n : ℝ))}
        ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
      _ ≤ 2 / R := (one_le_div (by linarith)).mpr hR2
      _ ≤ (2 * (Q : ℝ) ^ 2) / R := div_le_div_of_nonneg_right (by nlinarith) (by linarith)
      _ ≤ C * (Q : ℝ) ^ 2 / R := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (by linarith)
  · push Not at hR2
    have h1mn_nn : 0 ≤ 1 - 1 / (n : ℝ) := by rw [sub_nonneg, div_le_one hn_r]; exact hn_ge1
    have h1mγ_pos : 0 < 1 - γ / (N : ℝ) := by rw [sub_pos, div_lt_one hN_r]; linarith
    have hsqrtQ_le : Real.sqrt (Q : ℝ) ≤ (Q : ℝ) := sqrt_le_self_of_one_le hQ1
    have hE_Δ : ∀ t : ℕ, ∫ ω, ‖loadDelta Q n κ ρ (toLoad (ω t))‖ ∂μ ≤
        (1 - γ / (N : ℝ)) ^ t * Real.sqrt (Q : ℝ) + Real.sqrt (C_exp * (Q : ℝ) / (N : ℝ)) :=
      fun t ↦ by
        have hsq_exp : ∫ ω, ‖loadDelta Q n κ ρ (toLoad (ω t))‖ ^ 2 ∂μ ≤
            (1 - γ / (N : ℝ)) ^ (2 * t) * (Q : ℝ) + C_exp * (Q : ℝ) / (N : ℝ) := by
          rw [integral_comp_toLoad_glauberChainLaw ν t (fun ξ ↦ ‖loadDelta Q n κ ρ ξ‖ ^ 2)]
          have : IsProbabilityMeasure (ν.map toLoad) :=
            ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
              Set.preimage_univ, measure_univ]⟩
          exact hExp κ (hn_N0.trans hn_le_N) (ν.map toLoad) t
        have hjens := integral_sq_ge_sq_integral
          (integrable_eval_glauberChainLaw ν t fun σ ↦ ‖loadDelta Q n κ ρ (toLoad σ)‖)
          (integrable_eval_glauberChainLaw ν t fun σ ↦ ‖loadDelta Q n κ ρ (toLoad σ)‖ ^ 2)
        have hsqrt_le : ∫ ω, ‖loadDelta Q n κ ρ (toLoad (ω t))‖ ∂μ ≤
            Real.sqrt ((1 - γ / (N : ℝ)) ^ (2 * t) * (Q : ℝ) + C_exp * (Q : ℝ) / (N : ℝ)) := by
          rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact Real.sqrt_le_sqrt (hjens.trans hsq_exp)
        refine hsqrt_le.trans ((sqrt_add_le_add_sqrt (by positivity) (by positivity)).trans_eq ?_)
        rw [Real.sqrt_mul (pow_nonneg h1mγ_pos.le _), pow_mul',
          Real.sqrt_sq (pow_nonneg h1mγ_pos.le t)]
    have hgap : 1 / (2 * (1 - ρ) * (N : ℝ)) ≤ (1 - 1 / (n : ℝ)) - (1 - γ / (N : ℝ)) := by
      have hγ_split : γ = 1 / ρ + 1 / (1 - ρ) := by
        dsimp only [γ]; rw [loadGamma_def]; field_simp [hρ0.ne', h1mρ.ne']; ring
      have hNdiv : (N : ℝ) / (n : ℝ) - 1 / ρ ≤ 1 / (ρ * (n : ℝ)) := by
        rw [show (N : ℝ) / (n : ℝ) - 1 / ρ = (ρ * (N : ℝ) - (n : ℝ)) / (ρ * (n : ℝ)) by
          field_simp [hn_r.ne', hρ0.ne']]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h1ρn : 1 / (ρ * (n : ℝ)) ≤ 1 / (2 * (1 - ρ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by linarith [(div_le_iff₀ hρ0).mp h2ρ_le])
      have hγ_sub : 1 / (2 * (1 - ρ)) ≤ γ - (N : ℝ) / (n : ℝ) := by
        linarith [show 1 / (1 - ρ) - 1 / (2 * (1 - ρ)) = 1 / (2 * (1 - ρ)) by
          field_simp [h1mρ.ne']; ring]
      have hdiv := div_le_div_of_nonneg_right hγ_sub hN_r.le
      rwa [show (1 / (2 * (1 - ρ))) / (N : ℝ) = 1 / (2 * (1 - ρ) * (N : ℝ)) by
          field_simp [h1mρ.ne', hN_r.ne'],
        show (γ - (N : ℝ) / (n : ℝ)) / (N : ℝ) = (1 - 1 / (n : ℝ)) - (1 - γ / (N : ℝ)) by
          field_simp [hN_r.ne', hn_r.ne']; ring] at hdiv
    have hpow_tn : (1 - 1 / (n : ℝ)) ^ tn ≤ 1 / Real.sqrt (n : ℝ) := by
      have hmul_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ (tn : ℝ) / (n : ℝ) :=
        (le_div_iff₀ hn_r).mpr (by
          have : (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ (tn : ℝ) := by
            dsimp only [tn]; rw [glauberCutoffTime_def]; exact Nat.le_ceil _
          linarith)
      have hexp_eq : Real.exp (-((1 / 2 : ℝ) * Real.log (n : ℝ))) = 1 / Real.sqrt (n : ℝ) := by
        have hsq : (Real.exp (-((1 / 2 : ℝ) * Real.log (n : ℝ)))) ^ 2 =
            (1 / Real.sqrt (n : ℝ)) ^ 2 := by
          rw [← Real.exp_nat_mul, show (2 : ℕ) * (-((1 / 2 : ℝ) * Real.log (n : ℝ))) =
            -Real.log (n : ℝ) by push_cast; ring,
            Real.exp_neg, Real.exp_log hn_r, div_pow, one_pow, Real.sq_sqrt hn_r.le, one_div]
        rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq, Real.sqrt_sq (by positivity)]
      have hstep : 1 - 1 / (n : ℝ) ≤ Real.exp (-1 / (n : ℝ)) := by
        linarith [Real.add_one_le_exp (-1 / (n : ℝ)), neg_div (n : ℝ) 1]
      calc (1 - 1 / (n : ℝ)) ^ tn ≤ (Real.exp (-1 / (n : ℝ))) ^ tn :=
            pow_le_pow_left₀ h1mn_nn hstep tn
        _ = Real.exp ((tn : ℝ) * (-1 / (n : ℝ))) := (Real.exp_nat_mul _ tn).symm
        _ ≤ Real.exp (-((1 / 2 : ℝ) * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by
            rw [show (tn : ℝ) * (-1 / (n : ℝ)) = -((tn : ℝ) / (n : ℝ)) by ring]; linarith)
        _ = 1 / Real.sqrt (n : ℝ) := hexp_eq
    have hE_phi_tn : ∀ u : Fin Q,
        ∫ ω, smoothedNorm n (loadMatrixDelta σ₀ (ω tn) u) ∂μ ≤
          C₃ * (Q : ℝ) / Real.sqrt (n : ℝ) := fun u ↦ by
      let E : ℕ → ℝ := fun t ↦ ∫ ω, smoothedNorm n (loadMatrixDelta σ₀ (ω t) u) ∂μ
      have hE_step : ∀ t : ℕ, E (t + 1) ≤ (1 - 1 / (n : ℝ)) * E t +
          (1 - γ / (N : ℝ)) ^ t * (Real.sqrt (Q : ℝ) / ((n : ℝ) * (1 - ρ))) +
          C₂ * (Q : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := fun t ↦ by
        have hint_phi := integrable_eval_glauberChainLaw ν t
          (fun σ ↦ smoothedNorm n (loadMatrixDelta σ₀ σ u))
        have hint_Δ := integrable_eval_glauberChainLaw ν t
          (fun σ ↦ ‖loadDelta Q n κ ρ (toLoad σ)‖)
        have hlin_int : Integrable (fun ω ↦
            (1 - 1 / (n : ℝ)) * smoothedNorm n (loadMatrixDelta σ₀ (ω t) u) +
              (1 / ((n : ℝ) * (1 - ρ))) * ‖loadDelta Q n κ ρ (toLoad (ω t))‖) μ :=
          (hint_phi.const_mul _).add (hint_Δ.const_mul _)
        have h1 : E (t + 1) ≤ (1 - 1 / (n : ℝ)) * E t +
            (1 / ((n : ℝ) * (1 - ρ))) * (∫ ω, ‖loadDelta Q n κ ρ (toLoad (ω t))‖ ∂μ) +
            11 * (Q : ℝ) / ((1 - ρ) ^ 2 * ((n : ℝ) * Real.sqrt (n : ℝ))) := by
          dsimp only [E]; rw [← integral_condExp (Filtration.piLE.le t)]
          refine (integral_mono_ae integrable_condExp (hlin_int.add (integrable_const _))
            ((condExp_eval_succ_glauberChainLaw ν t
              (fun σ ↦ smoothedNorm n (loadMatrixDelta σ₀ σ u))).mono fun ω hω ↦ by
                rw [hω]; exact smoothedNorm_one_step_expectation_le hQ hρ0 hρ1 hδlt hn_pos hσ₀ u
                  (ω t))).trans_eq ?_
          change ∫ ω, ((1 - 1 / (n : ℝ)) * smoothedNorm n (loadMatrixDelta σ₀ (ω t) u) +
              (1 / ((n : ℝ) * (1 - ρ))) * ‖loadDelta Q n κ ρ (toLoad (ω t))‖) +
            (11 * (Q : ℝ) / ((1 - ρ) ^ 2 * ((n : ℝ) * Real.sqrt (n : ℝ)))) ∂μ = _
          rw [integral_add hlin_int (integrable_const _),
            integral_add (hint_phi.const_mul _) (hint_Δ.const_mul _),
            integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
        have hsqrt_term : (1 / ((n : ℝ) * (1 - ρ))) * Real.sqrt (C_exp * (Q : ℝ) / (N : ℝ)) ≤
            (Real.sqrt C_exp / (1 - ρ)) * (Q : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul hC_exp.le]
          have hsqrtN_ge : Real.sqrt (n : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hn_le_Nr
          calc _ ≤ (1 / ((n : ℝ) * (1 - ρ))) * (Real.sqrt C_exp * (Q : ℝ) / Real.sqrt (n : ℝ)) :=
                by gcongr
            _ = _ := by field_simp [hn_r.ne', h1mρ.ne', hsqrt_n_pos.ne']
        have h2 := mul_le_mul_of_nonneg_left (hE_Δ t) (by positivity : 0 ≤ 1 / ((n : ℝ) * (1 - ρ)))
        dsimp only [C₂]
        linarith [show (1 / ((n : ℝ) * (1 - ρ))) * ((1 - γ / (N : ℝ)) ^ t * Real.sqrt (Q : ℝ) +
          Real.sqrt (C_exp * (Q : ℝ) / (N : ℝ))) =
          (1 - γ / (N : ℝ)) ^ t * (Real.sqrt (Q : ℝ) / ((n : ℝ) * (1 - ρ))) +
            (1 / ((n : ℝ) * (1 - ρ))) * Real.sqrt (C_exp * (Q : ℝ) / (N : ℝ)) by ring,
          show 11 * (Q : ℝ) / ((1 - ρ) ^ 2 * ((n : ℝ) * Real.sqrt (n : ℝ))) +
            (Real.sqrt C_exp / (1 - ρ)) * (Q : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) =
            (11 / (1 - ρ) ^ 2 + Real.sqrt C_exp / (1 - ρ)) * (Q : ℝ) /
              ((n : ℝ) * Real.sqrt (n : ℝ)) by field_simp [hn_r.ne', h1mρ.ne', hsqrt_n_pos.ne']]
      have hE_ind : ∀ t : ℕ, E t ≤ (1 - 1 / (n : ℝ)) ^ t * E 0 +
          (Real.sqrt (Q : ℝ) / ((n : ℝ) * (1 - ρ))) *
            (∑ s ∈ Finset.range t, (1 - 1 / (n : ℝ)) ^ s * (1 - γ / (N : ℝ)) ^ (t - 1 - s)) +
          C₂ * (Q : ℝ) / Real.sqrt (n : ℝ) := by
        intro t; induction t with
        | zero =>
          simp only [one_div, pow_zero, one_mul, range_zero, zero_tsub, mul_one, sum_empty,
            mul_zero, add_zero, le_add_iff_nonneg_right]
          positivity
        | succ t ih =>
          have hmul := mul_le_mul_of_nonneg_left ih h1mn_nn
          have hsum_step : (1 - 1 / (n : ℝ)) *
              (∑ s ∈ Finset.range t, (1 - 1 / (n : ℝ)) ^ s * (1 - γ / (N : ℝ)) ^ (t - 1 - s)) +
              (1 - γ / (N : ℝ)) ^ t =
              ∑ s ∈ Finset.range (t + 1), (1 - 1 / (n : ℝ)) ^ s * (1 - γ / (N : ℝ)) ^ (t - s) := by
            rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero]
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hst := Finset.mem_range.mp hs
            rw [show t - (s + 1) = t - 1 - s by omega, pow_succ']; ring
          have hfix : (1 - 1 / (n : ℝ)) * (C₂ * (Q : ℝ) / Real.sqrt (n : ℝ)) +
              C₂ * (Q : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) =
              C₂ * (Q : ℝ) / Real.sqrt (n : ℝ) := by field_simp [hn_r.ne', hsqrt_n_pos.ne']; ring
          have hst_t := hE_step t; rw [pow_succ']
          have hrew : (1 - 1 / (n : ℝ)) * ((1 - 1 / (n : ℝ)) ^ t * E 0 +
              Real.sqrt (Q : ℝ) / ((n : ℝ) * (1 - ρ)) *
                (∑ s ∈ Finset.range t, (1 - 1 / (n : ℝ)) ^ s * (1 - γ / (N : ℝ)) ^ (t - 1 - s)) +
              C₂ * (Q : ℝ) / Real.sqrt (n : ℝ)) +
              (1 - γ / (N : ℝ)) ^ t * (Real.sqrt (Q : ℝ) / ((n : ℝ) * (1 - ρ))) +
              C₂ * (Q : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) =
              (1 - 1 / (n : ℝ)) * (1 - 1 / (n : ℝ)) ^ t * E 0 +
              Real.sqrt (Q : ℝ) / ((n : ℝ) * (1 - ρ)) *
                ((1 - 1 / (n : ℝ)) * (∑ s ∈ Finset.range t,
                  (1 - 1 / (n : ℝ)) ^ s * (1 - γ / (N : ℝ)) ^ (t - 1 - s)) +
                  (1 - γ / (N : ℝ)) ^ t) +
              ((1 - 1 / (n : ℝ)) * (C₂ * (Q : ℝ) / Real.sqrt (n : ℝ)) +
                C₂ * (Q : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) := by ring
          rw [hsum_step, hfix] at hrew
          simpa only [Nat.add_sub_cancel] using (hst_t.trans (by linarith))
      have hN_div_n : (N : ℝ) / (n : ℝ) ≤ 2 / ρ := by
        have h1 : 2 ≤ ρ * (N : ℝ) := by have := (div_le_iff₀ hρ0).mp h2ρ_le; nlinarith
        rw [div_le_div_iff₀ hn_r hρ0]; linarith
      have hmid_le : (Real.sqrt (Q : ℝ) / ((n : ℝ) * (1 - ρ))) *
          (∑ s ∈ Finset.range tn, (1 - 1 / (n : ℝ)) ^ s * (1 - γ / (N : ℝ)) ^ (tn - 1 - s)) ≤
          (4 / ρ) * Real.sqrt (Q : ℝ) * (1 - 1 / (n : ℝ)) ^ tn := by
        have hgeom := geom_sum_two_mul_le (a := 1 - 1 / (n : ℝ)) (b := 1 - γ / (N : ℝ))
          h1mγ_pos.le (by linarith [show 0 < 1 / (2 * (1 - ρ) * (N : ℝ)) by positivity]) tn
        have h1 : (1 - 1 / (n : ℝ)) ^ tn / ((1 - 1 / (n : ℝ)) - (1 - γ / (N : ℝ))) ≤
            2 * (1 - ρ) * (N : ℝ) * (1 - 1 / (n : ℝ)) ^ tn :=
          (div_le_div_of_nonneg_left (pow_nonneg h1mn_nn tn) (by positivity) hgap).trans_eq
            (by field_simp [h1mρ.ne', hN_r.ne'])
        calc _ ≤ 2 * ((N : ℝ) / (n : ℝ)) * Real.sqrt (Q : ℝ) * (1 - 1 / (n : ℝ)) ^ tn :=
              (mul_le_mul_of_nonneg_left (hgeom.trans h1) (by positivity)).trans_eq
                (by field_simp [hn_r.ne', h1mρ.ne'])
          _ ≤ 2 * (2 / ρ) * Real.sqrt (Q : ℝ) * (1 - 1 / (n : ℝ)) ^ tn := by gcongr
          _ = (4 / ρ) * Real.sqrt (Q : ℝ) * (1 - 1 / (n : ℝ)) ^ tn := by ring
      have hE0_le : E 0 ≤ Real.sqrt (Q : ℝ) :=
        (integral_mono_ae
          (integrable_eval_glauberChainLaw ν 0 fun σ ↦ smoothedNorm n (loadMatrixDelta σ₀ σ u))
          (integrable_const _) (Eventually.of_forall fun ω ↦
            (smoothedNorm_le_norm n _).trans (norm_loadMatrixDelta_le σ₀ (ω 0) u))).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
      calc E tn ≤ (1 / Real.sqrt (n : ℝ)) * Real.sqrt (Q : ℝ) +
              (4 / ρ) * Real.sqrt (Q : ℝ) * (1 / Real.sqrt (n : ℝ)) +
              C₂ * (Q : ℝ) / Real.sqrt (n : ℝ) := by
            linarith [hE_ind tn, hmid_le,
              mul_le_mul hpow_tn hE0_le (integral_nonneg fun _ ↦ smoothedNorm_nonneg n _)
                (by positivity),
              mul_le_mul_of_nonneg_left hpow_tn (by positivity : 0 ≤ (4 / ρ) * Real.sqrt (Q : ℝ))]
        _ = (1 + 4 / ρ) * Real.sqrt (Q : ℝ) / Real.sqrt (n : ℝ) +
              C₂ * (Q : ℝ) / Real.sqrt (n : ℝ) := by ring
        _ ≤ C₃ * (Q : ℝ) / Real.sqrt (n : ℝ) := by
            have : (1 + 4 / ρ) * Real.sqrt (Q : ℝ) / Real.sqrt (n : ℝ) ≤
                (1 + 4 / ρ) * (Q : ℝ) / Real.sqrt (n : ℝ) := by gcongr
            dsimp only [C₃]; linarith [show (1 + 4 / ρ + C₂) * (Q : ℝ) / Real.sqrt (n : ℝ) =
              (1 + 4 / ρ) * (Q : ℝ) / Real.sqrt (n : ℝ) + C₂ * (Q : ℝ) / Real.sqrt (n : ℝ) by ring]
    have hmarkov_u : ∀ u : Fin Q,
        μ.real {ω | R / Real.sqrt (n : ℝ) < ‖loadMatrixDelta σ₀ (ω tn) u‖} ≤
          2 * C₃ * (Q : ℝ) / R := fun u ↦ by
      let S_u : Set (ℕ → ConfigSpace Q n κ) :=
        {ω | (R - 1) / Real.sqrt (n : ℝ) < smoothedNorm n (loadMatrixDelta σ₀ (ω tn) u)}
      have hS_meas : MeasurableSet S_u := measurableSet_eval_mem tn
        {σ | (R - 1) / Real.sqrt (n : ℝ) < smoothedNorm n (loadMatrixDelta σ₀ σ u)}
      have hsub : {ω : ℕ → ConfigSpace Q n κ |
          R / Real.sqrt (n : ℝ) < ‖loadMatrixDelta σ₀ (ω tn) u‖} ⊆ S_u := fun ω hω ↦ by
        have hlow := norm_sub_inv_sqrt_le_smoothedNorm n (loadMatrixDelta σ₀ (ω tn) u)
        change R / Real.sqrt (n : ℝ) < ‖loadMatrixDelta σ₀ (ω tn) u‖ at hω
        change (R - 1) / Real.sqrt (n : ℝ) < smoothedNorm n (loadMatrixDelta σ₀ (ω tn) u)
        rw [sub_div]; linarith
      have hmk : ((R - 1) / Real.sqrt (n : ℝ)) * μ.real S_u ≤
          ∫ ω, smoothedNorm n (loadMatrixDelta σ₀ (ω tn) u) ∂μ := by
        have h1 := integral_mono ((integrable_const _).indicator hS_meas)
          (integrable_eval_glauberChainLaw ν tn
            (fun σ ↦ smoothedNorm n (loadMatrixDelta σ₀ σ u))) fun ω ↦ by
          by_cases hω : ω ∈ S_u
          · rw [Set.indicator_of_mem hω]; exact le_of_lt hω
          · rw [Set.indicator_of_notMem hω]; exact smoothedNorm_nonneg n _
        rwa [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm] at h1
      have hRm1 : 0 < R - 1 := by linarith
      have h1 := (le_div_iff₀' (div_pos hRm1 hsqrt_n_pos)).mpr (hmk.trans (hE_phi_tn u))
      rw [show (C₃ * (Q : ℝ) / Real.sqrt (n : ℝ)) / ((R - 1) / Real.sqrt (n : ℝ)) =
        C₃ * (Q : ℝ) / (R - 1) by field_simp [hsqrt_n_pos.ne', hRm1.ne']] at h1
      exact (measureReal_mono hsub).trans (h1.trans
        ((div_le_div_iff₀ hRm1 (by linarith)).mpr (by nlinarith [mul_pos hC₃_pos hQr])))
    have hunion : {ω : ℕ → ConfigSpace Q n κ |
        ω tn ∉ configMatrixGoodSet σ₀ (R / Real.sqrt (n : ℝ))} ⊆
        ⋃ u ∈ (Finset.univ : Finset (Fin Q)),
          {ω : ℕ → ConfigSpace Q n κ | R / Real.sqrt (n : ℝ) < ‖loadMatrixDelta σ₀ (ω tn) u‖} := by
      intro ω hω; rw [Set.mem_ofPred_eq, mem_configMatrixGoodSet_iff] at hω
      push Not at hω; obtain ⟨u, hu⟩ := hω; exact Set.mem_iUnion₂.mpr ⟨u, Finset.mem_univ u, hu⟩
    calc μ.real {ω | ω tn ∉ configMatrixGoodSet σ₀ (R / Real.sqrt (n : ℝ))}
        ≤ ∑ u ∈ (Finset.univ : Finset (Fin Q)),
            μ.real {ω | R / Real.sqrt (n : ℝ) < ‖loadMatrixDelta σ₀ (ω tn) u‖} :=
          (measureReal_mono hunion (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ ≤ (2 * C₃) * (Q : ℝ) ^ 2 / R := (Finset.sum_le_sum fun u _ ↦ hmarkov_u u).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      _ ≤ C * (Q : ℝ) ^ 2 / R := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (by linarith)

/-- Square-root fluctuation bound. -/
theorem configMatrixGoodSet_square_root_bound {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ κ : ℕ,
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      n₀ ≤ n →
        ∀ δ : ℝ, 0 < δ → δ < ρ / (2 * (Q : ℝ)) →
        ∀ σ₀ ∈ configGoodSet Q n κ ρ δ,
        ∀ (σ_star : ConfigSpace Q n κ) (R : ℝ), 1 < R →
          (glauberChainLaw Q n κ (Measure.dirac σ_star)).real
            {ω | ω (glauberCutoffTime n) ∉ configMatrixGoodSet σ₀ (R / Real.sqrt (n : ℝ))} ≤
              C * (Q : ℝ) ^ 2 / R := by
  obtain ⟨C, hC, n₀, hbound⟩ := configMatrixGoodSet_square_root_bound_of_law hQ hρ0 hρ1
  exact ⟨C, hC, n₀, fun κ hn δ hδ0 hδlt σ₀ hσ₀ σ_star R hR ↦
    hbound κ hn δ hδ0 hδlt σ₀ hσ₀ (Measure.dirac σ_star) R hR⟩

/-- Stationary square-root fluctuation bound. -/
theorem configMatrixGoodSet_stationary_square_root_bound {Q : ℕ} {ρ : ℝ} (hQ : 2 ≤ Q)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ κ : ℕ,
      let n : ℕ := ⌊ρ * ((κ * Q : ℕ) : ℝ)⌋₊
      n₀ ≤ n →
        ∀ δ : ℝ, 0 < δ → δ < ρ / (2 * (Q : ℝ)) →
        ∀ σ₀ ∈ configGoodSet Q n κ ρ δ,
        ∀ (R : ℝ), 1 < R →
          (glauberChainLaw Q n κ
              (toFiniteMeasure (gibbsDist (Q := Q) (n := n) (κ := κ)))).real
            {ω | ω (glauberCutoffTime n) ∉ configMatrixGoodSet σ₀ (R / Real.sqrt (n : ℝ))} ≤
              C * (Q : ℝ) ^ 2 / R := by
  obtain ⟨C, hC, n₀, hbound⟩ := configMatrixGoodSet_square_root_bound_of_law hQ hρ0 hρ1
  refine ⟨C, hC, n₀, fun κ ↦ ?_⟩; intro n hn δ hδ0 hδlt σ₀ hσ₀ R hR
  have : IsProbabilityMeasure (toFiniteMeasure (gibbsDist (Q := Q) (n := n) (κ := κ))) :=
    isProbabilityMeasure_toFiniteMeasure (isProbDist_gibbsDist (Nat.floor_le_of_le
      ((mul_le_mul_of_nonneg_right hρ1.le (Nat.cast_nonneg _)).trans_eq (one_mul _))))
  exact hbound κ hn δ hδ0 hδlt σ₀ hσ₀
    (toFiniteMeasure (gibbsDist (Q := Q) (n := n) (κ := κ))) R hR

end Papers.arxiv_2502_06071
