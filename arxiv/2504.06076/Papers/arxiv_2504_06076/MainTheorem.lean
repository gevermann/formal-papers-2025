module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Nicholas Spanier,
   "$K_4^-$-free triple systems without large stars in the complement", arXiv:2504.06076 (v1),
   https://arxiv.org/abs/2504.06076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06076.StepP
public import Papers.arxiv_2504_06076.StepQ
public import Papers.arxiv_2504_06076.Terminal

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemmas 4–5 and Main Theorems for $K_4^-$-Free Triple Systems Without Large Stars

This module formalizes, in Lean with standard axioms, the union of all one-step conditional bounds
into Lemma 5 (`secondary_lemma`), the multi-step trajectory probability lower bound Lemma 4
(`main_lemma`), the bipartite pseudorandomness existence result Theorem 2 (`main_theorem`), the
complement star-free construction Theorem 1 (`mainSn`), the Ramsey lower bound
`ramsey3Graph_k4Minus_star3Graph_lower`, and the tight asymptotic order Eq. (2)
(`ramsey3Graph_k4Minus_star3Graph_theta`) for Dhruv Mubayi and Nicholas Spanier,
*"$K_4^-$-free triple systems without large stars in the complement"* (`arXiv:2504.06076v1`).

## Main declarations

- **Lemma 5 & Lemma 4**:
  `stepCoin_not_eventG_le_rpow`, `cond_real_not_goodUpTo_succ_le_rpow`,
  `secondary_lemma`, `main_lemma`.
- **Main results (Theorem 2, Theorem 1, Eq. (2))**:
  `main_theorem`, `mainSn`, `ramsey3Graph_k4Minus_star3Graph_lower`,
  `ramsey3Graph_k4Minus_star3Graph_theta`, `main_theorem_joint_witness_nonvacuous`.

## Source correspondence

- Section 1, Eq. (2) (`\label{eqn:conj}`, `main.tex` line 110):
  `ramsey3Graph_k4Minus_star3Graph_theta`.
- Section 1, Theorem 1 (`\label{mainSn}`, `main.tex` lines 114–117):
  `mainSn`, `ramsey3Graph_k4Minus_star3Graph_lower`.
- Section 1, Theorem 2 (`\label{main_theorem}`, `main.tex` lines 122–125):
  `main_theorem`.
- Section 5, Lemma 4 (`\label{main_lemma}`, `main.tex` lines 555–558): `main_lemma`.
- Section 5, Lemma 5 (`\label{secondary_lemma}`, `main.tex` lines 562–566):
  `cond_real_not_goodUpTo_succ_le_rpow`, `secondary_lemma`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076

/-! ### 1. Lemma 5 (`secondary_lemma`) and Lemma 4 (`main_lemma`) -/

section TrajectoryUnion

/-- One-step conditional failure bound on `stepCoinMeasure` for `¬ eventG δ β n N (i + 1)`,
combining the polynomial-tail bounds for `eventN`, `eventP`, `eventPPair`, `eventPPlus`,
`eventQPlus`, and `eventQ` together with deterministic preservation of `IsValidState`. -/
theorem stepCoin_not_eventG_le_rpow {δ β C_min C_max : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ betaZero)
    (hC : 550 / (δ ^ 2 * Real.sqrt β) < C_min) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
        (stepCoinMeasure N i st).real
            {z | ¬ eventG δ β n N (i + 1) (coinToNextState st z)} ≤
          (N : ℝ) ^ (-(K : ℝ)) := by
  have hprod_pos : 0 < δ ^ 2 * Real.sqrt β :=
    mul_pos (sq_pos_of_pos hδ0) (Real.sqrt_pos.mpr hβ0)
  have hC_pos : 0 < C_min := (div_pos (by norm_num) hprod_pos).trans hC
  obtain ⟨N₁, hN₁⟩ := stepCoin_not_eventN_le_rpow hβ0 hβ1 (K + 1)
  obtain ⟨N₂, hN₂⟩ := stepCoin_not_eventP_le_rpow hβ0 hβ1 (K + 1)
  obtain ⟨N₃, hN₃⟩ := stepCoin_not_eventPPair_le_rpow hβ1 (K + 1)
  obtain ⟨N₄, hN₄⟩ := stepCoin_not_eventPPlus_le_rpow hβ1 (K + 1)
  obtain ⟨N₅, hN₅⟩ := stepCoin_not_eventQPlus_le hC_pos ((K + 1 : ℕ) : ℝ)
  obtain ⟨N₆, hN₆⟩ :=
    stepCoin_not_eventQ_le_rpow (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC (K + 1)
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) 6),
    fun N hN n i hn_lo hn_hi hi st hgood ↦ ?_⟩
  have hN1 : N₁ ≤ N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hN
  have hN3 : N₃ ≤ N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN
  have hN4 : N₄ ≤ N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hN
  have hN5 : N₅ ≤ N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hN6 : N₆ ≤ N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
  have hN6_val : 6 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rcases (stepGoodState_def δ β n N i st ▸ hgood).1 with
    ⟨hst, _, hP, hPP, _, hQP, _⟩
  let S_N : Set (StepCoin st) := {z | ¬ eventN N (i + 1) (coinToNextState st z)}
  let S_P : Set (StepCoin st) := {z | ¬ eventP N (i + 1) (coinToNextState st z)}
  let S_PP : Set (StepCoin st) := {z | ¬ eventPPair N (i + 1) (coinToNextState st z)}
  let S_PPl : Set (StepCoin st) := {z | ¬ eventPPlus N (i + 1) (coinToNextState st z)}
  let S_QPl : Set (StepCoin st) := {z | ¬ eventQPlus β n N (i + 1) (coinToNextState st z)}
  let S_Q : Set (StepCoin st) :=
    {z | ¬ eventQ δ n N (stepCount β N) (i + 1) (coinToNextState st z)}
  have hcov :
      {z : StepCoin st | ¬ eventG δ β n N (i + 1) (coinToNextState st z)} ⊆
        S_N ∪ (S_P ∪ (S_PP ∪ (S_PPl ∪ (S_QPl ∪ S_Q)))) := by
    intro z hz
    rw [Set.mem_ofPred_eq, eventG_def] at hz
    have hval : IsValidState N (coinToNextState st z) := isValidState_coinToNextState hst z
    by_cases h1 : eventN N (i + 1) (coinToNextState st z)
    · by_cases h2 : eventP N (i + 1) (coinToNextState st z)
      · by_cases h3 : eventPPair N (i + 1) (coinToNextState st z)
        · by_cases h4 : eventPPlus N (i + 1) (coinToNextState st z)
          · by_cases h5 : eventQPlus β n N (i + 1) (coinToNextState st z)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun h6 ↦
                hz ⟨hval, h1, h2, h3, h4, h5, h6⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  have hb1 : (stepCoinMeasure N i st).real S_N ≤ (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) :=
    hN₁ hN1 hδ0.le hi hgood
  have hb2 : (stepCoinMeasure N i st).real S_P ≤ (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) :=
    hN₂ hN2 hδ0.le hi hgood
  have hb3 : (stepCoinMeasure N i st).real S_PP ≤ (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) :=
    hN₃ hN3 hδ0.le hi hgood
  have hb4 : (stepCoinMeasure N i st).real S_PPl ≤ (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) :=
    hN₄ hN4 hδ0.le hi hgood
  have hb5 : (stepCoinMeasure N i st).real S_QPl ≤ (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) :=
    hN₅ hN5 ⟨hβ0.le, hβ1⟩ hn_lo hi hst hP hPP hQP
  have hb6 : (stepCoinMeasure N i st).real S_Q ≤ (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) :=
    hN₆ hN6 hn_lo hn_hi hi hgood
  have hmun :
      (stepCoinMeasure N i st).real (S_N ∪ (S_P ∪ (S_PP ∪ (S_PPl ∪ (S_QPl ∪ S_Q))))) ≤
        6 * (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) := by
    have h1 := measureReal_union_le S_N (S_P ∪ (S_PP ∪ (S_PPl ∪ (S_QPl ∪ S_Q))))
      (μ := stepCoinMeasure N i st)
    have h2 := measureReal_union_le S_P (S_PP ∪ (S_PPl ∪ (S_QPl ∪ S_Q)))
      (μ := stepCoinMeasure N i st)
    have h3 := measureReal_union_le S_PP (S_PPl ∪ (S_QPl ∪ S_Q))
      (μ := stepCoinMeasure N i st)
    have h4 := measureReal_union_le S_PPl (S_QPl ∪ S_Q) (μ := stepCoinMeasure N i st)
    have h5 := measureReal_union_le S_QPl S_Q (μ := stepCoinMeasure N i st)
    linarith
  have hinv : (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) = (N : ℝ)⁻¹ * (N : ℝ) ^ (-(K : ℝ)) := by
    rw [show -((K + 1 : ℕ) : ℝ) = (-1 : ℝ) + -(K : ℝ) by push_cast; ring,
      Real.rpow_add hN_pos, Real.rpow_neg_one]
  have h6_inv : 6 * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hN_pos]; exact_mod_cast hN6_val
  calc
    (stepCoinMeasure N i st).real
        {z | ¬ eventG δ β n N (i + 1) (coinToNextState st z)}
      ≤ (stepCoinMeasure N i st).real (S_N ∪ (S_P ∪ (S_PP ∪ (S_PPl ∪ (S_QPl ∪ S_Q))))) :=
          measureReal_mono hcov
    _ ≤ 6 * (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) := hmun
    _ = (6 * (N : ℝ)⁻¹) * (N : ℝ) ^ (-(K : ℝ)) := by rw [hinv]; ring
    _ ≤ (N : ℝ) ^ (-(K : ℝ)) := mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _) h6_inv

/-- Conditional polynomial-tail failure bound on `goodUpTo δ β n N (i + 1)` given
`goodUpTo δ β n N i`: for every `K : ℕ` and large enough `N`, the conditional probability of
leaving `goodUpTo` at step `i + 1` is at most `N^{-K}`. -/
theorem cond_real_not_goodUpTo_succ_le_rpow {δ β C_min C_max : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ betaZero)
    (hC : 550 / (δ ^ 2 * Real.sqrt β) < C_min) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
          {traj | ¬ goodUpTo δ β n N (i + 1) traj} ≤
        (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := stepCoin_not_eventG_le_rpow (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC K
  refine ⟨N₁, fun N hN n i hn_lo hn_hi hi ↦ ?_⟩
  set μ := nibbleMeasure N (stepCount β N)
  set A : Set (Fin (stepCount β N + 1) → NibbleState N) := {traj | goodUpTo δ β n N i traj}
  have hsub : μ[|A] {traj | ¬ goodUpTo δ β n N (i + 1) traj} ≤
      μ[|A] {traj | ¬ eventG δ β n N (i + 1) (traj ⟨i + 1, Nat.succ_lt_succ hi⟩)} := by
    rw [cond_apply (DiscreteMeasurableSpace.forall_measurableSet A),
      cond_apply (DiscreteMeasurableSpace.forall_measurableSet A)]
    have hinc : A ∩ {traj | ¬ goodUpTo δ β n N (i + 1) traj} ⊆
        A ∩ {traj | ¬ eventG δ β n N (i + 1) (traj ⟨i + 1, Nat.succ_lt_succ hi⟩)} :=
      fun traj ⟨hA_tr, hnot⟩ ↦ ⟨hA_tr, fun hg ↦ hnot ((goodUpTo_succ_iff hi).mpr ⟨hA_tr, hg⟩)⟩
    exact mul_le_mul_of_nonneg_left (measure_mono hinc) (by positivity)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) hsub).trans ?_
  exact (cond_real_step_le_of_validTrajectory (N := N) (I := stepCount β N) (i := i) hi
    (A := A) (fun traj₁ traj₂ h ↦ goodUpTo_depends_le traj₁ traj₂ h)
    (P_st := fun st ↦ StepGoodState δ β n N i st)
    (fun traj htr_val hA ↦ stepGoodState_of_goodUpTo hi.le htr_val hA)
    (B := fun _ st' ↦ ¬ eventG δ β n N (i + 1) st')
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (fun st _ hgood ↦ hN₁ hN hn_lo hn_hi hi hgood)).2

/-- Combined step and terminal polynomial-tail bounds: for `δ ∈ (0, 1]`, `β ∈ (0, betaZero]`,
`C_min > 550 / (δ^2 √β)`, and any `K : ℕ`, once `N` is sufficiently large, both
`ℙ(¬ 𝒢_{≤ i+1} | 𝒢_{≤ i}) ≤ N^{-K}` and `ℙ(¬ 𝒯 ∧ 𝒢_{≤ I}) ≤ N^{-K}` hold for all
`n ∈ [C_min √(N log N), C_max √(N log N)]` and `i < stepCount β N`. -/
theorem secondary_lemma {δ β C_min C_max : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ betaZero)
    (hC : 550 / (δ ^ 2 * Real.sqrt β) < C_min) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      (∀ (i : ℕ), i < stepCount β N →
        ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
            {traj | ¬ goodUpTo δ β n N (i + 1) traj} ≤
          (N : ℝ) ^ (-(K : ℝ))) ∧
      (nibbleMeasure N (stepCount β N)).real
          {traj | ¬ eventT δ β n N (traj (Fin.last (stepCount β N))) ∧
            goodUpTo δ β n N (stepCount β N) traj} ≤
        (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := cond_real_not_goodUpTo_succ_le_rpow (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC K
  obtain ⟨N₂, hN₂⟩ := measureReal_not_eventT_and_goodUpTo_le_rpow hδ0 hδ1 hβ0 hβ1 hC K
  exact ⟨max N₁ N₂, fun N hN n hn_lo hn_hi ↦
    ⟨fun i hi ↦ hN₁ (i := i) ((le_max_left _ _).trans hN) hn_lo hn_hi hi,
      hN₂ ((le_max_right _ _).trans hN) hn_lo⟩⟩

/-- High-probability survival of the terminal pseudorandomness and cumulative good events:
for `δ ∈ (0, 1]`, `β ∈ (0, betaZero]`, `C_min > 550 / (δ^2 √β)`, and any `K : ℕ`, once `N` is
sufficiently large, `ℙ(𝒯 ∧ 𝒢_{≤ I}) ≥ 1 - N^{-K}` for all
`n ∈ [C_min √(N log N), C_max √(N log N)]`. -/
theorem main_lemma {δ β C_min C_max : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ betaZero)
    (hC : 550 / (δ ^ 2 * Real.sqrt β) < C_min) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      1 - (N : ℝ) ^ (-(K : ℝ)) ≤
        (nibbleMeasure N (stepCount β N)).real
          {traj | eventT δ β n N (traj (Fin.last (stepCount β N))) ∧
            goodUpTo δ β n N (stepCount β N) traj} := by
  obtain ⟨N₁, hN₁⟩ := secondary_lemma (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC (K + 2)
  refine ⟨max N₁ 3, fun N hN n hn_lo hn_hi ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨hstep, hT⟩ := hN₁ hN1 hn_lo hn_hi
  have h0 : (nibbleMeasure N (stepCount β N)).real {traj | goodUpTo δ β n N 0 traj} = 1 :=
    measureReal_goodUpTo_zero hδ0.le β n (by omega)
  have hmain := one_sub_sum_le_measureReal_eventT_and_goodUpTo h0
    (fun _ ↦ (N : ℝ) ^ (-((K + 2 : ℕ) : ℝ))) ((N : ℝ) ^ (-((K + 2 : ℕ) : ℝ)))
    (fun i ↦ hstep i.1 i.2) hT
  have hβ_le1 : β ≤ 1 := hβ1.trans (by rw [betaZero_def]; norm_num)
  have hI_le : (stepCount β N : ℝ) < (N : ℝ) + 1 := by
    rw [stepCount_def]
    have h1 : ((Nat.ceil ((N : ℝ) ^ β) : ℕ) : ℝ) < (N : ℝ) ^ β + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le β)
    have h2 : (N : ℝ) ^ β ≤ (N : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN_ge1 hβ_le1
    linarith
  have hI_add1_le : ((stepCount β N : ℝ) + 1) ≤ (N : ℝ) ^ (2 : ℝ) := by
    have hN_r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    rw [Real.rpow_two]
    nlinarith
  have hsum_eq :
      (∑ _i : Fin (stepCount β N), (N : ℝ) ^ (-((K + 2 : ℕ) : ℝ))) +
        (N : ℝ) ^ (-((K + 2 : ℕ) : ℝ)) =
      ((stepCount β N : ℝ) + 1) * (N : ℝ) ^ (-((K + 2 : ℕ) : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum_le : ((stepCount β N : ℝ) + 1) * (N : ℝ) ^ (-((K + 2 : ℕ) : ℝ)) ≤
      (N : ℝ) ^ (-(K : ℝ)) := by
    calc
      ((stepCount β N : ℝ) + 1) * (N : ℝ) ^ (-((K + 2 : ℕ) : ℝ))
        ≤ (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-((K + 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hI_add1_le (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (-(K : ℝ)) := by
            rw [← Real.rpow_add hN_pos]; congr 1; push_cast; ring
  linarith

end TrajectoryUnion

/-! ### 2. Main Bipartite Existence Result (Theorem 2) and Non-Vacuity -/

section MainTheorem

private lemma sqrt_mul_log_le_two_mul_sqrt_sqrt_cube {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ 2 * (Real.sqrt (Real.sqrt (N : ℝ))) ^ 3 := by
  set s : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hN_ge1)
  have hs_pos : 0 < s := by linarith
  have hs2 : s ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = (N : ℝ) := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [hs2]
      _ = (N : ℝ) := Real.sq_sqrt (by positivity)
  have hlog : Real.log (N : ℝ) ≤ 4 * s := by
    have h1 : Real.log (N : ℝ) = 4 * Real.log s := by
      rw [← hs4, Real.log_pow]; norm_num
    have h2 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hmul : (N : ℝ) * Real.log (N : ℝ) ≤ (2 * s ^ 3) ^ 2 := by
    calc
      (N : ℝ) * Real.log (N : ℝ)
        ≤ s ^ 4 * (4 * s) := by
            rw [hs4]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 4 * s ^ 5 := by ring
      _ ≤ 4 * s ^ 6 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs_ge1 (by omega : 5 ≤ 6)) (by positivity)
      _ = (2 * s ^ 3) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by positivity))

private lemma exists_floor_sqrt_mul_log_bounds {C_min C : ℝ} (hC0 : 0 < C_min) (hC : C_min < C) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N →
      let n : ℕ := ⌊C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))⌋₊
      1 ≤ n ∧ 2 * n + 1 ≤ N ∧
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
  have hC_pos : 0 < C := hC0.trans hC
  have hgap : 0 < C - C_min := sub_pos.mpr hC
  set M_lo : ℕ := Nat.ceil ((1 / (C - C_min)) ^ 2) + 3
  set M_hi : ℕ := (Nat.ceil (4 * C + 1)) ^ 4 + 1
  refine ⟨max M_lo M_hi, fun N hN ↦ ?_⟩
  have hN_lo : M_lo ≤ N := (le_max_left _ _).trans hN
  have hN_hi : M_hi ≤ N := (le_max_right _ _).trans hN
  have hN3 : 3 ≤ N := by dsimp [M_lo] at hN_lo; omega
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have hexp1 : Real.exp 1 ≤ (N : ℝ) :=
      Real.exp_one_lt_three.le.trans (by exact_mod_cast hN3)
    simpa using Real.log_le_log (Real.exp_pos 1) hexp1
  have hNL_pos : 0 < (N : ℝ) * Real.log (N : ℝ) := mul_pos hN_pos (by linarith)
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hN_pos.le hlog_ge1)
  have hgap_ge1 : 1 ≤ (C - C_min) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
    have hsq : (1 / (C - C_min)) ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [M_lo] at hN_lo; omega :
        Nat.ceil ((1 / (C - C_min)) ^ 2) ≤ N))
    have h1 := mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le hsq).trans hsqrt_le) hgap.le
    rwa [mul_one_div_cancel hgap.ne'] at h1
  set x : ℝ := C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))
  have hx_nn : 0 ≤ x := mul_nonneg hC_pos.le (Real.sqrt_nonneg _)
  set n : ℕ := ⌊x⌋₊
  have hn_hi : (n : ℝ) ≤ x := Nat.floor_le hx_nn
  have hn_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_lo : C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) := by
    have hsub : C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ x - 1 := by
      dsimp [x]; linarith
    linarith
  have hn_pos_r : 0 < (n : ℝ) :=
    (mul_pos hC0 (Real.sqrt_pos.mpr hNL_pos)).trans_le hn_lo
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos_r)
  have h2n1_le : 2 * n + 1 ≤ N := by
    set s : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs4 : s ^ 4 = (N : ℝ) := by
      calc
        s ^ 4 = ((Real.sqrt (Real.sqrt (N : ℝ))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have h4C1_le : 4 * C + 1 ≤ s := by
      have hceil : (Nat.ceil (4 * C + 1) : ℝ) ^ 4 ≤ (N : ℝ) := by
        exact_mod_cast (by dsimp [M_hi] at hN_hi; omega : (Nat.ceil (4 * C + 1)) ^ 4 ≤ N)
      have hpow : (Nat.ceil (4 * C + 1) : ℝ) ^ 4 ≤ s ^ 4 := by rwa [hs4]
      have hle_s : (Nat.ceil (4 * C + 1) : ℝ) ≤ s := by
        by_contra! hlt
        exact absurd (pow_lt_pow_left₀ hlt hs_nn (by norm_num : 4 ≠ 0)) (not_lt.mpr hpow)
      exact (Nat.le_ceil _).trans hle_s
    have h1_le_s3 : 1 ≤ s ^ 3 :=
      one_le_pow₀ ((by linarith : (1 : ℝ) ≤ 4 * C + 1).trans h4C1_le)
    have hsqrt_N : Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ 2 * s ^ 3 :=
      sqrt_mul_log_le_two_mul_sqrt_sqrt_cube (by omega)
    have h2n1_r : (2 * (n : ℝ) + 1) ≤ (N : ℝ) := by
      calc
        2 * (n : ℝ) + 1 ≤ 2 * x + 1 := by linarith
        _ = 2 * C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) + 1 := by dsimp [x]; ring
        _ ≤ 2 * C * (2 * s ^ 3) + 1 := by
            have := mul_le_mul_of_nonneg_left hsqrt_N (by positivity : 0 ≤ 2 * C); linarith
        _ ≤ 4 * C * s ^ 3 + s ^ 3 := by linarith
        _ = (4 * C + 1) * s ^ 3 := by ring
        _ ≤ s * s ^ 3 := mul_le_mul_of_nonneg_right h4C1_le (pow_nonneg hs_nn 3)
        _ = s ^ 4 := by ring
        _ = (N : ℝ) := hs4
    exact_mod_cast h2n1_r
  exact ⟨hn1, h2n1_le, hn_lo, hn_hi⟩

/-- Existence of $K_4^-$-free pseudorandom `3`-uniform hypergraphs: there exist absolute constants
`β₀ > 0` (`= betaZero`) and `D₀ > 0` (`= 550`) such that for all `δ ∈ (0, 1]`, `β ∈ (0, β₀)`,
`C > D₀ / (δ^2 √β)`, and sufficiently large `N`, with `n = ⌊C √(N log N)⌋₊` (satisfying `1 ≤ n`
and `2 * n + 1 ≤ N`), there exists a $K_4^-$-free `3`-uniform hypergraph `H` on `Fin N` whose
bipartite link counts satisfy `(1 - δ) ρ n^2 ≤ e_{H, x}(A, B) ≤ (1 + δ) ρ n^2` for all disjoint
`n`-subsets `A, B ⊆ Fin N` and every `x ∉ A ∪ B`. -/
theorem main_theorem :
    ∃ β₀ > (0 : ℝ), ∃ D₀ > (0 : ℝ),
      ∀ ⦃δ : ℝ⦄, δ ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ ⦃β : ℝ⦄, β ∈ Set.Ioo (0 : ℝ) β₀ →
      ∀ ⦃C : ℝ⦄, D₀ / (δ ^ 2 * Real.sqrt β) < C →
      ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N →
        let n : ℕ := ⌊C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))⌋₊
        1 ≤ n ∧ 2 * n + 1 ≤ N ∧
        ∃ H : TauCeti.UniformHypergraph 3 (Fin N),
          IsK4MinusFree H ∧
          ∀ A B : Finset (Fin N), ∀ x : Fin N,
            Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
            (1 - δ) * rhoParam β N * (n : ℝ) ^ 2 ≤ (linkBipartiteEdges H A B x : ℝ) ∧
            (linkBipartiteEdges H A B x : ℝ) ≤ (1 + δ) * rhoParam β N * (n : ℝ) ^ 2 := by
  refine ⟨betaZero, by rw [betaZero_def]; norm_num, 550, by norm_num,
    fun δ hδ β hβ C hC ↦ ?_⟩
  have hprod_pos : 0 < δ ^ 2 * Real.sqrt β :=
    mul_pos (sq_pos_of_pos hδ.1) (Real.sqrt_pos.mpr hβ.1)
  set C_min : ℝ := (550 / (δ ^ 2 * Real.sqrt β) + C) / 2
  have hC_min_gt : 550 / (δ ^ 2 * Real.sqrt β) < C_min := by dsimp [C_min]; linarith
  have hC_min_lt : C_min < C := by dsimp [C_min]; linarith
  have hC_min_pos : 0 < C_min := (div_pos (by norm_num) hprod_pos).trans hC_min_gt
  obtain ⟨N₁, hN₁⟩ :=
    main_lemma (C_max := C) hδ.1 hδ.2 hβ.1 hβ.2.le hC_min_gt 1
  obtain ⟨N₂, hN₂⟩ := exists_floor_sqrt_mul_log_bounds hC_min_pos hC_min_lt
  refine ⟨max (max N₁ N₂) 2, fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_two : 2 ≤ N := (le_max_right _ _).trans hN
  dsimp only
  set n : ℕ := ⌊C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))⌋₊
  obtain ⟨hn1, h2n1, hn_lo, hn_hi⟩ := hN₂ hN2
  have hprob := hN₁ hN1 hn_lo hn_hi
  have hinv_le : (N : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast hN_two)
  set S : Set (Fin (stepCount β N + 1) → NibbleState N) :=
    {traj | eventT δ β n N (traj (Fin.last (stepCount β N))) ∧
      goodUpTo δ β n N (stepCount β N) traj}
  have hprob' : 1 - (N : ℝ) ^ (-(1 : ℝ)) ≤ (nibbleMeasure N (stepCount β N)).real S := by
    simpa [Nat.cast_one] using hprob
  have hpos_meas : 0 < (nibbleMeasure N (stepCount β N)).real S := by linarith
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hpos_meas
    exact lt_irrefl 0 hpos_meas
  rcases hne with ⟨traj, hT, hgood⟩
  have hG_last : eventG δ β n N (stepCount β N) (traj (Fin.last (stepCount β N))) :=
    (goodUpTo_def δ β n N (stepCount β N) traj ▸ hgood) (Fin.last (stepCount β N)) le_rfl
  have hval : IsValidState N (traj (Fin.last (stepCount β N))) := hG_last.1
  refine ⟨hn1, h2n1, (traj (Fin.last (stepCount β N))).toHypergraph, hval.isK4MinusFree, ?_⟩
  exact fun A B x hAB hA hB hx ↦ (eventT_def δ β n N _ ▸ hT) A B x hAB hA hB hx

/-- Explicit non-vacuity witness for `main_theorem`: concrete parameters
`(δ, β, C)` satisfy the hypotheses of `main_theorem`, and for sufficiently large `N` produce a
$K_4^-$-free `3`-graph `H` on `Fin N` together with explicit disjoint `n`-subsets `A, B` and a
vertex `x ∉ A ∪ B` achieving `0 < linkBipartiteEdges H A B x`. -/
theorem main_theorem_joint_witness_nonvacuous :
    ∃ β₀ > (0 : ℝ), ∃ D₀ > (0 : ℝ), ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ β ∈ Set.Ioo (0 : ℝ) β₀,
      ∃ C : ℝ, D₀ / (δ ^ 2 * Real.sqrt β) < C ∧
      ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N →
        let n : ℕ := ⌊C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))⌋₊
        ∃ H : TauCeti.UniformHypergraph 3 (Fin N),
          IsK4MinusFree H ∧
          ∃ A B : Finset (Fin N), ∃ x : Fin N,
            Disjoint A B ∧ #A = n ∧ #B = n ∧ x ∉ A ∪ B ∧
            0 < linkBipartiteEdges H A B x ∧
            (1 - δ) * rhoParam β N * (n : ℝ) ^ 2 ≤ (linkBipartiteEdges H A B x : ℝ) ∧
            (linkBipartiteEdges H A B x : ℝ) ≤ (1 + δ) * rhoParam β N * (n : ℝ) ^ 2 := by
  obtain ⟨β₀, hβ₀, D₀, hD₀, hmain⟩ := main_theorem
  set δ : ℝ := 1 / 2
  set β : ℝ := β₀ / 2
  set C : ℝ := D₀ / (δ ^ 2 * Real.sqrt β) + 1
  have hδ : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hβ : β ∈ Set.Ioo (0 : ℝ) β₀ := by dsimp [β]; exact ⟨by linarith, by linarith⟩
  have hC : D₀ / (δ ^ 2 * Real.sqrt β) < C := by dsimp [C]; linarith
  obtain ⟨N₁, hN₁⟩ := hmain hδ hβ hC
  refine ⟨β₀, hβ₀, D₀, hD₀, δ, hδ, β, hβ, C, hC, max N₁ 2, fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hn1, h2n1, H, hH_free, hH_links⟩ := hN₁ hN1
  dsimp only at hn1 h2n1 H hH_free hH_links ⊢
  set n : ℕ := ⌊C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))⌋₊
  let x : Fin N := ⟨0, by omega⟩
  let rest : Finset (Fin N) := Finset.univ.erase x
  have hrest_card : #rest = N - 1 := by simp [rest]
  obtain ⟨A, hA_sub, hA_card⟩ := exists_subset_card_eq (s := rest) (n := n) (by omega)
  obtain ⟨B, hB_sub, hB_card⟩ :=
    exists_subset_card_eq (s := rest \ A) (n := n) (by rw [card_sdiff_of_subset hA_sub]; omega)
  have hAB : Disjoint A B := disjoint_left.mpr fun a ha hb ↦ (mem_sdiff.mp (hB_sub hb)).2 ha
  have hx : x ∉ A ∪ B := fun h ↦ by
    rcases mem_union.mp h with ha | hb
    · exact (mem_erase.mp (hA_sub ha)).1 rfl
    · exact (mem_erase.mp (sdiff_subset (hB_sub hb))).1 rfl
  obtain ⟨hlo, hhi⟩ := hH_links A B x hAB hA_card hB_card hx
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hrho_pos : 0 < rhoParam β N := by
    rw [rhoParam_def]; exact Real.sqrt_pos.mpr (div_pos (mul_pos hβ.1 hlog_pos) (by positivity))
  have hn_pos_r : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hpos_r : (0 : ℝ) < (linkBipartiteEdges H A B x : ℝ) :=
    lt_of_lt_of_le (by dsimp [δ]; positivity) hlo
  exact ⟨H, hH_free, A, B, x, hAB, hA_card, hB_card, hx,
    by exact_mod_cast hpos_r, hlo, hhi⟩

end MainTheorem

/-! ### 3. Complement Star-Free Construction (Theorem 1) and Ramsey Asymptotics (Eq. (2)) -/

section RamseyLowerAndTheta

/-- Existence of $K_4^-$-free `3`-uniform hypergraphs without large stars in the complement: there
exists an absolute constant `c > 0` such that for all sufficiently large `N`, setting
`n := ⌊c √(N log N)⌋₊`, there exists a $K_4^-$-free `3`-uniform hypergraph on `Fin N` whose
complement contains no copy of the `n`-vertex `3`-star `star3Graph n`. -/
theorem mainSn :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N →
      let n : ℕ := ⌊c * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))⌋₊
      1 ≤ n ∧ n ≤ N ∧
      ∃ H : TauCeti.UniformHypergraph 3 (Fin N),
        IsK4MinusFree H ∧ ¬ (star3Graph n).Embeds H.edgeCompl := by
  obtain ⟨β₀, hβ₀, D₀, _, hmain⟩ := main_theorem
  set δ : ℝ := 1 / 2
  set β : ℝ := β₀ / 2
  set C : ℝ := D₀ / (δ ^ 2 * Real.sqrt β) + 1
  have hδ : δ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hβ : β ∈ Set.Ioo (0 : ℝ) β₀ := by dsimp [β]; exact ⟨by linarith, by linarith⟩
  have hC : D₀ / (δ ^ 2 * Real.sqrt β) < C := by dsimp [C]; linarith
  obtain ⟨N₁, hN₁⟩ := hmain hδ hβ hC
  set c : ℝ := 2 * C + 1
  have hC_pos : 0 < C := by
    have : 0 < D₀ / (δ ^ 2 * Real.sqrt β) := by positivity
    dsimp [C]; linarith
  have hc_pos : 0 < c := by dsimp [c]; linarith
  set M_hi : ℕ := (Nat.ceil (4 * c + 1)) ^ 4 + 1
  refine ⟨c, hc_pos, max (max N₁ M_hi) 5, fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_hi : M_hi ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN5 : 5 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hk1, _h2k1, H, hH_free, hH_links⟩ := hN₁ hN1
  dsimp only at hk1 hH_free hH_links ⊢
  set k : ℕ := ⌊C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))⌋₊
  set n : ℕ := ⌊c * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))⌋₊
  have hlog_gt1 : 1 < Real.log (N : ℝ) := by
    have hlt : Real.exp 1 < (N : ℝ) :=
      Real.exp_one_lt_three.trans (by exact_mod_cast (by omega : 3 < N))
    simpa using Real.log_lt_log (Real.exp_pos 1) hlt
  have hsqrt_gt2 : 2 < Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    have h4 : (4 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 4 < N)
    nlinarith
  have hk_le : (k : ℝ) ≤ C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
    Nat.floor_le (mul_nonneg hC_pos.le (Real.sqrt_nonneg _))
  have h2k1_lt : ((2 * k + 1 : ℕ) : ℝ) < c * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
    push_cast
    calc
      2 * (k : ℝ) + 1 ≤ 2 * (C * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) + 1 := by linarith
      _ < (2 * C + 1) * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by nlinarith
      _ = c * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := rfl
  have h2k1_le_n : 2 * k + 1 ≤ n := by
    have hn_gt : c * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) < (n : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    exact_mod_cast (Nat.lt_succ_iff.mp (by exact_mod_cast h2k1_lt.trans hn_gt : 2 * k + 1 < n + 1))
  have hn1 : 1 ≤ n := by omega
  have hn_le_N : n ≤ N := by
    set s : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs4 : s ^ 4 = (N : ℝ) := by
      calc
        s ^ 4 = ((Real.sqrt (Real.sqrt (N : ℝ))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have h4c1_le : 4 * c + 1 ≤ s := by
      have hceil : (Nat.ceil (4 * c + 1) : ℝ) ^ 4 ≤ (N : ℝ) := by
        exact_mod_cast (by dsimp [M_hi] at hN_hi; omega : (Nat.ceil (4 * c + 1)) ^ 4 ≤ N)
      have hpow : (Nat.ceil (4 * c + 1) : ℝ) ^ 4 ≤ s ^ 4 := by rwa [hs4]
      have hle_s : (Nat.ceil (4 * c + 1) : ℝ) ≤ s := by
        by_contra! hlt
        exact absurd (pow_lt_pow_left₀ hlt hs_nn (by norm_num : 4 ≠ 0)) (not_lt.mpr hpow)
      exact (Nat.le_ceil _).trans hle_s
    have hs_ge1 : 1 ≤ s := (by linarith : (1 : ℝ) ≤ 4 * c + 1).trans h4c1_le
    have h1_le_s3 : 1 ≤ s ^ 3 := one_le_pow₀ hs_ge1
    have hsqrt_N : Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ 2 * s ^ 3 :=
      sqrt_mul_log_le_two_mul_sqrt_sqrt_cube (by omega)
    have hn_le_c : (n : ℝ) ≤ c * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
      Nat.floor_le (mul_nonneg hc_pos.le (Real.sqrt_nonneg _))
    have hn_r : (n : ℝ) ≤ (N : ℝ) := by
      calc
        (n : ℝ) ≤ c * (2 * s ^ 3) :=
            hn_le_c.trans (mul_le_mul_of_nonneg_left hsqrt_N hc_pos.le)
        _ ≤ (4 * c + 1) * s ^ 3 := by nlinarith [hs_ge1]
        _ ≤ s * s ^ 3 := mul_le_mul_of_nonneg_right h4c1_le (pow_nonneg hs_nn 3)
        _ = s ^ 4 := by ring
        _ = (N : ℝ) := hs4
    exact_mod_cast hn_r
  have hrho_pos : 0 < rhoParam β N := by
    rw [rhoParam_def]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos hβ.1 (by linarith)) (by positivity))
  have hk_pos_r : 0 < (k : ℝ) := by exact_mod_cast hk1
  have hpos : ∀ A B : Finset (Fin N), ∀ x : Fin N,
      #A = k → #B = k → Disjoint A B → x ∉ A ∪ B → 0 < linkBipartiteEdges H A B x := by
    intro A B x hA hB hAB hx
    have hlo := (hH_links A B x hAB hA hB hx).1
    have hpos_r : (0 : ℝ) < (linkBipartiteEdges H A B x : ℝ) :=
      lt_of_lt_of_le (by dsimp [δ]; positivity) hlo
    exact_mod_cast hpos_r
  exact ⟨hn1, hn_le_N, H, hH_free,
    not_embeds_star3Graph_edgeCompl_of_le hk1 h2k1_le_n hpos⟩

/-- Lower bound on the hypergraph Ramsey number `r(K_4^-, S_n)`: there exists `c₀ > 0` such that
`r(K_4^-, S_n) ≥ c₀ n^2 / log n` for every `n ≥ 2`. -/
theorem ramsey3Graph_k4Minus_star3Graph_lower :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 2 ≤ n →
      c₀ * (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤ (ramsey3Graph k4Minus (star3Graph n) : ℝ) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := mainSn
  set N₁ : ℕ := max N₀ 4
  set m_exp : ℕ := Nat.ceil (Real.exp (1 / c ^ 2)) + 4
  set m_sq : ℕ := (Nat.ceil (16 * (max c 1) ^ 2 * (N₁ : ℝ))) ^ 2 + 4
  set m₀ : ℕ := max m_exp m_sq
  have hm₀_ge2 : 2 ≤ m₀ := by dsimp [m₀, m_exp]; omega
  set c₀ : ℝ := min (1 / (8 * c ^ 2)) (2 * Real.log 2 / (m₀ : ℝ) ^ 2)
  have hc₀ : 0 < c₀ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm₀_pos : 0 < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    exact lt_min (by positivity) (by positivity)
  refine ⟨c₀, hc₀, fun n hn2 ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  by_cases hn_big : m₀ ≤ n
  · have hn_exp : m_exp ≤ n := (le_max_left _ _).trans hn_big
    have hn_sq : m_sq ≤ n := (le_max_right _ _).trans hn_big
    have hlog_c2 : 1 / c ^ 2 ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp (1 / c ^ 2) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [m_exp] at hn_exp; omega :
          Nat.ceil (Real.exp (1 / c ^ 2)) ≤ n))
      simpa using Real.log_le_log (Real.exp_pos _) hexp
    have h4c2_log : 1 ≤ 4 * c ^ 2 * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_c2 (sq_nonneg c)
      rw [mul_one_div_cancel (sq_pos_of_pos hc).ne'] at this
      linarith
    have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)).trans (by linarith)
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        rw [← Real.sq_sqrt hn_pos.le, Real.log_pow]; norm_num
      linarith
    have hN₁_sqrt : 16 * c ^ 2 * (N₁ : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hceil_sq : (Nat.ceil (16 * (max c 1) ^ 2 * (N₁ : ℝ)) : ℝ) ^ 2 ≤ (n : ℝ) := by
        exact_mod_cast (by dsimp [m_sq] at hn_sq; omega :
          (Nat.ceil (16 * (max c 1) ^ 2 * (N₁ : ℝ))) ^ 2 ≤ n)
      have hc_max : c ^ 2 ≤ (max c 1) ^ 2 := pow_le_pow_left₀ hc.le (le_max_left _ _) 2
      have h1 : 16 * c ^ 2 * (N₁ : ℝ) ≤ (Nat.ceil (16 * (max c 1) ^ 2 * (N₁ : ℝ)) : ℝ) :=
        (by nlinarith [Nat.cast_nonneg (α := ℝ) N₁] :
          16 * c ^ 2 * (N₁ : ℝ) ≤ 16 * (max c 1) ^ 2 * (N₁ : ℝ)).trans (Nat.le_ceil _)
      exact h1.trans (Real.le_sqrt_of_sq_le hceil_sq)
    set R : ℝ := (n : ℝ) ^ 2 / (4 * c ^ 2 * Real.log (n : ℝ))
    have hR_ge : 4 * (N₁ : ℝ) ≤ R := by
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have h1 : 4 * (N₁ : ℝ) * (8 * c ^ 2 * Real.sqrt (n : ℝ)) ≤ (n : ℝ) ^ 2 := by
        calc
          4 * (N₁ : ℝ) * (8 * c ^ 2 * Real.sqrt (n : ℝ))
            = 2 * (16 * c ^ 2 * (N₁ : ℝ)) * Real.sqrt (n : ℝ) := by ring
          _ ≤ 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hN₁_sqrt zero_le_two) (Real.sqrt_nonneg _)
          _ = 2 * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
          _ ≤ (n : ℝ) ^ 2 := by nlinarith
      have h2 : 4 * (N₁ : ℝ) * (4 * c ^ 2 * Real.log (n : ℝ)) ≤ (n : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hlog_sqrt
          (by positivity : 0 ≤ 4 * (N₁ : ℝ) * (4 * c ^ 2))
        linarith [show 4 * (N₁ : ℝ) * (4 * c ^ 2) * Real.log (n : ℝ) =
            4 * (N₁ : ℝ) * (4 * c ^ 2 * Real.log (n : ℝ)) by ring,
          show 4 * (N₁ : ℝ) * (4 * c ^ 2) * (2 * Real.sqrt (n : ℝ)) =
            4 * (N₁ : ℝ) * (8 * c ^ 2 * Real.sqrt (n : ℝ)) by ring]
      exact (le_div_iff₀ (by positivity)).mpr h2
    set N : ℕ := ⌊R⌋₊
    have hR_nn : 0 ≤ R := by positivity
    have hN_le_R : (N : ℝ) ≤ R := Nat.floor_le hR_nn
    have hR_lt_N : R < (N : ℝ) + 1 := Nat.lt_floor_add_one R
    have hN_ge_N₁ : N₁ ≤ N := by
      have hN1_lt : (N₁ : ℝ) < (N : ℝ) + 1 := by
        have hN₁_ge4 : (4 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (le_max_right N₀ 4)
        linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hN1_lt : N₁ < N + 1)
    have hN_ge_N₀ : N₀ ≤ N := (le_max_left N₀ 4).trans hN_ge_N₁
    have hN1 : 1 ≤ N := le_trans (by dsimp [N₁]; omega) hN_ge_N₁
    have hN_le_n2 : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
      refine hN_le_R.trans ?_
      dsimp [R]; exact div_le_self (sq_nonneg _) h4c2_log
    have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hN_pos_r : 0 < (N : ℝ) := by exact_mod_cast hN1
      simpa [Real.log_pow] using Real.log_le_log hN_pos_r hN_le_n2
    have hk_le_n : ⌊c * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))⌋₊ ≤ n := by
      have hsq : (c * Real.sqrt ((N : ℝ) * Real.log (N : ℝ))) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N)
          (Real.log_nonneg (by exact_mod_cast hN1)))]
        calc
          c ^ 2 * ((N : ℝ) * Real.log (N : ℝ))
            ≤ c ^ 2 * (R * (2 * Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hN_le_R hlogN_le
                  (Real.log_nonneg (by exact_mod_cast hN1)) hR_nn) (sq_nonneg c)
          _ = (n : ℝ) ^ 2 / 2 := by
                dsimp [R]; field_simp [hc.ne', hlog_pos.ne']; ring
          _ ≤ (n : ℝ) ^ 2 := half_le_self (sq_nonneg _)
      have hreal : c * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) := by
        nlinarith [mul_nonneg hc.le (Real.sqrt_nonneg ((N : ℝ) * Real.log (N : ℝ))), hn_pos]
      exact Nat.floor_le_of_le (by exact_mod_cast hreal)
    obtain ⟨_hk1, _hkN, H, hH_free, hH_no_star⟩ := hN₀ hN_ge_N₀
    have hH_no_n : ¬ (star3Graph n).Embeds H.edgeCompl :=
      fun hemb ↦ hH_no_star (embeds_star3Graph_of_le hk_le_n hemb)
    have hlt_ram : (N : ℝ) < (ramsey3Graph k4Minus (star3Graph n) : ℝ) := by
      exact_mod_cast lt_ramsey3Graph_k4Minus_iff.mpr ⟨H, hH_free, hH_no_n⟩
    have hR_ge2 : 2 ≤ R := by
      have h4 : (4 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (le_max_right N₀ 4)
      linarith
    have hN_half : R / 2 ≤ (N : ℝ) := by linarith
    have hc₀_le : c₀ ≤ 1 / (8 * c ^ 2) := min_le_left _ _
    have h1 : (1 / (8 * c ^ 2)) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤ R / 2 := by
      dsimp [R]; rw [div_div, one_div_mul_eq_div, div_div]
      exact le_of_eq (by ring)
    have h2 : c₀ * (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤
        (1 / (8 * c ^ 2)) * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
      gcongr
    exact h2.trans (h1.trans (hN_half.trans hlt_ram.le))
  · push Not at hn_big
    let K₁ : TauCeti.UniformHypergraph 3 (Fin 1) :=
      { edges := ∅
        edge_card := fun _ h ↦ False.elim (Finset.notMem_empty _ h) }
    have hK₁_free : IsK4MinusFree K₁ := by
      rw [isK4MinusFree_iff_no_triple]
      rintro ⟨_, he₁, _⟩
      exact Finset.notMem_empty _ he₁
    have hK₁_no_star : ¬ (star3Graph n).Embeds K₁.edgeCompl := by
      intro hemb
      obtain ⟨S, hScard, _⟩ := (star3Graph_embeds_iff_of_pos (by omega)).mp hemb
      have hSle : #S ≤ 1 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 1)
      omega
    have hram_ge2 : (2 : ℝ) ≤ (ramsey3Graph k4Minus (star3Graph n) : ℝ) := by
      have hlt : 1 < ramsey3Graph k4Minus (star3Graph n) :=
        lt_ramsey3Graph_k4Minus_iff.mpr ⟨K₁, hK₁_free, hK₁_no_star⟩
      exact_mod_cast (by omega : 2 ≤ ramsey3Graph k4Minus (star3Graph n))
    have hc₀_le : c₀ ≤ 2 * Real.log 2 / (m₀ : ℝ) ^ 2 := min_le_right _ _
    have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have hn_le_m₀ : (n : ℝ) ^ 2 ≤ (m₀ : ℝ) ^ 2 :=
      pow_le_pow_left₀ hn_pos.le (by exact_mod_cast hn_big.le) 2
    have hm₀_pos : 0 < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    have hfrac : (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤ (m₀ : ℝ) ^ 2 / Real.log 2 :=
      div_le_div₀ (by positivity) hn_le_m₀ (Real.log_pos (by norm_num)) hlog2_le
    calc
      c₀ * (n : ℝ) ^ 2 / Real.log (n : ℝ)
        = c₀ * ((n : ℝ) ^ 2 / Real.log (n : ℝ)) := by ring
      _ ≤ (2 * Real.log 2 / (m₀ : ℝ) ^ 2) * ((m₀ : ℝ) ^ 2 / Real.log 2) :=
          mul_le_mul hc₀_le hfrac (by positivity) (by positivity)
      _ = 2 := by
          have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          field_simp [hm₀_pos.ne', hlog2_ne]
      _ ≤ (ramsey3Graph k4Minus (star3Graph n) : ℝ) := hram_ge2

/-- Tight asymptotic order of the hypergraph Ramsey number `r(K_4^-, S_n)`: there exist
`0 < c₁, c₂` such that `c₁ n^2 / log n ≤ r(K_4^-, S_n) ≤ c₂ n^2 / log n` for all `n ≥ 2`. -/
theorem ramsey3Graph_k4Minus_star3Graph_theta :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n →
      c₁ * (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤ (ramsey3Graph k4Minus (star3Graph n) : ℝ) ∧
      (ramsey3Graph k4Minus (star3Graph n) : ℝ) ≤ c₂ * (n : ℝ) ^ 2 / Real.log (n : ℝ) := by
  obtain ⟨c₁, hc₁, hlo⟩ := ramsey3Graph_k4Minus_star3Graph_lower
  obtain ⟨c₂, hc₂, hhi⟩ := ramsey3Graph_k4Minus_star3Graph_upper
  exact ⟨c₁, c₂, hc₁, hc₂, fun n hn ↦ ⟨hlo n hn, hhi n hn⟩⟩

end RamseyLowerAndTheta

end Papers.arxiv_2504_06076
