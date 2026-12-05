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

public import Papers.arxiv_2504_06076.StepX1
public import Papers.arxiv_2504_06076.StepQ2Hat
public import Papers.arxiv_2504_06076.StepPPairPlus

/-!
# Section 7.6: Lemma 12 and One-Step High-Probability Bound for $\mathcal{Q}_{i+1}$

This module formalizes, in Lean with standard axioms, Section 7.6 ("Proof of $\mathcal{Q}$",
including Lemma 12 `\label{Q event lemma}`, the deterministic open-link sandwich, the one-step
deduction of $\mathcal{Q}_{i+1}$ from $\bigcap_{A, B, x} \mathcal{Q}_{A, B, x}$, and the union bound
over all choices of $(x, A, B)$) for Dhruv Mubayi and Nicholas Spanier, *"$K_4^-$-free triple
systems without large stars in the complement"* (`arXiv:2504.06076v1`).

## Main declarations

- **Deterministic open-link sandwich**:
  `x1_sub_x2_sub_x3_le_card_linkEdgesBetween_next`.
- **Single-triple concentration event and Lemma 12**:
  `eventQABx`, `eventQABx_def`, `stepCoin_not_eventQABx_inter_le`.
- **Deterministic deduction of $\mathcal{Q}_{i+1}$**:
  `card_linkEdgesBetween_next_bounds_of_eventQABx`, `eventQ_succ_of_forall_eventQABx`.
- **Union bound and trajectory conditional bound on $\neg \mathcal{Q}_{i+1}$**:
  `stepCoin_not_eventQ_inter_le`, `stepCoin_not_eventQ_inter_le_rpow`,
  `stepCoin_not_eventQ_le_rpow`, `cond_real_not_eventQ_le_rpow`.

## Source correspondence

- Section 7.6, Lemma 12 (`\label{Q event lemma}`, `main.tex` lines 1151–1160):
  `eventQABx`, `stepCoin_not_eventQABx_inter_le`.
- Section 7.6, deterministic open-link sandwich (`main.tex` lines 1165–1169):
  `x1_sub_x2_sub_x3_le_card_linkEdgesBetween_next`.
- Section 7.6, deterministic deduction $\bigcap_{x, A, B} \mathcal{Q}_{A, B, x} \Rightarrow
  \mathcal{Q}_{i+1}$ (`main.tex` lines 1170–1198):
  `card_linkEdgesBetween_next_bounds_of_eventQABx`, `eventQ_succ_of_forall_eventQABx`.
- Section 7.6, union bound over $(x, A, B)$ (`main.tex` lines 1198–1205):
  `stepCoin_not_eventQ_inter_le`, `stepCoin_not_eventQ_inter_le_rpow`,
  `stepCoin_not_eventQ_le_rpow`, `cond_real_not_eventQ_le_rpow`.

## Formalization Notes

- In `arXiv:2504.06076v1`, Lemma 12 (`main.tex` lines 1151–1160) states the $X_1$ lower bound
  without an additive heavy-pair filtration term because Section 7.7.1 (`main.tex` lines 1218–1230)
  conditions on $\mathcal{N}_i^+$, and intersects $\neg \mathcal{Q}_{A, B, x}$ with
  $\mathcal{N}_{i+1} \cap \mathcal{P}_{i+1}$ while Section 7.7.2 (`main.tex` lines 1437–1450)
  further conditions on $\mathcal{N}_{i+1}^+$. Replacing $\mathcal{N}_i^+$ by the heavy-pair
  filtration on $\widetilde{\mathcal{P}}_i$ (`StepX1.lean`) contributes the deterministic heavy-pair
  allowance $-55 \sigma q_i^2 \sqrt{N} n$ to the $X_1$ lower bound in `eventQABx`, and intersecting
  with `eventN` and `eventPPair` ($\widetilde{\mathcal{P}}_{i+1}$, `StepQ2Hat.lean`) replaces the
  intermediate constant $100$ in `main.tex` lines 1179–1182 by $55 + 100 = 155$, which is absorbed
  identically into $\tau_i - \tau_{i+1}$ for $C_{\min} > 550 / (\delta^2 \sqrt{\beta})$.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076

/-! ### 1. Deterministic Open-Link Sandwich -/

section OpenLinkSandwich

private lemma linkEdgesBetween_next_subset_sdiff {N : ℕ} (st : NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) (z : StepCoin st) :
    linkEdgesBetween (coinToNextState st z).openEdges A B x ⊆
      linkEdgesBetween st.openEdges A B x \
        (closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z) := by
  intro e he
  rw [coinToNextState_openEdges, linkEdgesBetween_sdiff_left] at he
  rcases mem_sdiff.mp he with ⟨heL, heNot⟩
  refine mem_sdiff.mpr ⟨heL, fun hCY ↦ heNot ?_⟩
  rcases mem_union.mp hCY with hC1 | hY
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hC1))
  · exact mem_union_right _ hY

private lemma sdiff_linkEdgesBetween_subset_next_union {N : ℕ} (st : NibbleState N)
    (A B : Finset (Fin N)) (x : Fin N) (z : StepCoin st) :
    linkEdgesBetween st.openEdges A B x \
        (closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z) ⊆
      linkEdgesBetween (coinToNextState st z).openEdges A B x ∪
        (linkEdgesBetween st.openEdges A B x ∩
          closedTwo st.openEdges (gammaFromCoin st z)) ∪
        (linkEdgesBetween st.openEdges A B x ∩ gammaFromCoin st z) := by
  intro e he
  rcases mem_sdiff.mp he with ⟨heL, heNotCY⟩
  by_cases hC2 : e ∈ closedTwo st.openEdges (gammaFromCoin st z)
  · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨heL, hC2⟩))
  by_cases hG : e ∈ gammaFromCoin st z
  · exact mem_union_right _ (mem_inter.mpr ⟨heL, hG⟩)
  refine mem_union_left _ (mem_union_left _ ?_)
  rw [coinToNextState_openEdges, linkEdgesBetween_sdiff_left]
  refine mem_sdiff.mpr ⟨heL, fun hRem ↦ ?_⟩
  rcases mem_union.mp hRem with hGC12 | hY
  · rcases mem_union.mp hGC12 with hGC1 | hC2'
    · rcases mem_union.mp hGC1 with hG' | hC1
      · exact hG hG'
      · exact heNotCY (mem_union_left _ hC1)
    · exact hC2 hC2'
  · exact heNotCY (mem_union_right _ hY)

/-- Deterministic one-step open-link sandwich: at every coin configuration `z : StepCoin st`, the
surviving open `x`-link count in `coinToNextState st z` lies in `[X_1 - X_2 - X_3, X_1]`. -/
theorem x1_sub_x2_sub_x3_le_card_linkEdgesBetween_next {N : ℕ}
    (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N) (z : StepCoin st) :
    x1Count st A B x z - x2Count st A B x z - x3Count st A B x z ≤
        (#(linkEdgesBetween (coinToNextState st z).openEdges A B x) : ℝ) ∧
      (#(linkEdgesBetween (coinToNextState st z).openEdges A B x) : ℝ) ≤ x1Count st A B x z := by
  rw [x1Count_def, x2Count_def, x3Count_def]
  have h_up_nat : #(linkEdgesBetween (coinToNextState st z).openEdges A B x) ≤
      #(linkEdgesBetween st.openEdges A B x \
        (closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z)) :=
    card_le_card (linkEdgesBetween_next_subset_sdiff st A B x z)
  have h_dn_nat : #(linkEdgesBetween st.openEdges A B x \
        (closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z)) ≤
      #(linkEdgesBetween (coinToNextState st z).openEdges A B x) +
        #(linkEdgesBetween st.openEdges A B x ∩
          closedTwo st.openEdges (gammaFromCoin st z)) +
        #(linkEdgesBetween st.openEdges A B x ∩ gammaFromCoin st z) :=
    (card_le_card (sdiff_linkEdgesBetween_subset_next_union st A B x z)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have h_up : (#(linkEdgesBetween (coinToNextState st z).openEdges A B x) : ℝ) ≤
      (#(linkEdgesBetween st.openEdges A B x \
        (closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z)) : ℝ) := by
    exact_mod_cast h_up_nat
  have h_dn : (#(linkEdgesBetween st.openEdges A B x \
        (closedOne st.picked st.openEdges (gammaFromCoin st z) ∪ yFromCoin st z)) : ℝ) ≤
      (#(linkEdgesBetween (coinToNextState st z).openEdges A B x) : ℝ) +
        (#(linkEdgesBetween st.openEdges A B x ∩
          closedTwo st.openEdges (gammaFromCoin st z)) : ℝ) +
        (#(linkEdgesBetween st.openEdges A B x ∩ gammaFromCoin st z) : ℝ) := by
    exact_mod_cast h_dn_nat
  exact ⟨by linarith, h_up⟩

end OpenLinkSandwich

/-! ### 2. Lemma 12: Single-Triple Concentration Event $\mathcal{Q}_{A, B, x}$ -/

section EventQABxLemma

/-- Single-triple concentration event `\mathcal{Q}_{A, B, x}`, incorporating the heavy-pair
filtration allowance `-55 σ q_i^2 √N n` on `X_1`. -/
def eventQABx (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N)) (n : ℕ)
    (x : Fin N) (z : StepCoin st) : Prop :=
  (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
      (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
    55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
      x1Count st A B x z ∧
  x1Count st A B x z ≤
    (#(linkEdgesBetween st.openEdges A B x) : ℝ) * (qTraj N (i + 1) / qTraj N i) ∧
  x2Count st A B x z ≤
    6 * (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ) +
      100 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ∧
  x3Count st A B x z ≤
    2 * (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ)

/-- Definitional unfolding of `eventQABx`. -/
theorem eventQABx_def (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N)) (n : ℕ)
    (x : Fin N) (z : StepCoin st) :
    eventQABx N i st A B n x z = (
      (#(linkEdgesBetween st.openEdges A B x) : ℝ) *
          (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
        55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
          x1Count st A B x z ∧
      x1Count st A B x z ≤
        (#(linkEdgesBetween st.openEdges A B x) : ℝ) * (qTraj N (i + 1) / qTraj N i) ∧
      x2Count st A B x z ≤
        6 * (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ) +
          100 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ∧
      x3Count st A B x z ≤
        2 * (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ)) := rfl

/-- One-step single-triple concentration bound: for fixed disjoint `n`-element subsets
`A, B ⊆ Fin N` and `x ∉ A ∪ B`, on any good state `eventG δ β n N i st`, the probability that
`eventQABx N i st A B n x z` fails while `eventN` and `eventPPair` hold at step `i + 1` is at
most `6 * exp(-(1 / 1376) * n * (log N)^3)`. -/
theorem stepCoin_not_eventQABx_inter_le {δ β C_min C_max : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | ¬ eventQABx N i st A B n x z ∧
            eventN N (i + 1) (coinToNextState st z) ∧
            eventPPair N (i + 1) (coinToNextState st z)} ≤
          6 * Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
  obtain ⟨N₁, hx1⟩ := stepCoin_not_x1_bounds_inter_eventN_le hC_min
  obtain ⟨N₂, hx23⟩ := stepCoin_x2_and_x3_gt_inter_le (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC_min
  refine ⟨max (max N₁ N₂) 2, fun N hN n i hn_lo hn_hi hi st hG A B x hAB hA hB hx ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_two : 2 ≤ N := (le_max_right _ _).trans hN
  rcases eventG_def δ β n N i st ▸ hG with ⟨hst, _, hP, hPP, _, hQP, hQ⟩
  set L := (#(linkEdgesBetween st.openEdges A B x) : ℝ)
  let E₁ : Set (StepCoin st) :=
    {z | ¬ (L * (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
          55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
            x1Count st A B x z ∧
        x1Count st A B x z ≤ L * (qTraj N (i + 1) / qTraj N i)) ∧
      eventN N (i + 1) (coinToNextState st z)}
  let E₂₃ : Set (StepCoin st) :=
    {z | ¬ (x2Count st A B x z ≤
          6 * (sigmaParam N) ^ 2 * qTraj N i * L +
            33 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ∧
        x3Count st A B x z ≤ (sigmaParam N) ^ 2 * qTraj N i * L ∧
        x3Count st A B x z ≤ (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2) ∧
      eventN N (i + 1) (coinToNextState st z) ∧
      eventPPair N (i + 1) (coinToNextState st z)}
  have hterm_nn : 0 ≤ sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sigmaParam_nonneg N) (sq_nonneg _))
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  have hx3_nn : 0 ≤ (sigmaParam N) ^ 2 * qTraj N i * L :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (qTraj_nonneg N i)) (Nat.cast_nonneg _)
  have hcov :
      {z : StepCoin st | ¬ eventQABx N i st A B n x z ∧
        eventN N (i + 1) (coinToNextState st z) ∧
        eventPPair N (i + 1) (coinToNextState st z)} ⊆ E₁ ∪ E₂₃ := by
    rintro z ⟨hnot, hN_next, hPP_next⟩
    by_cases hz1 : z ∈ E₁
    · exact Or.inl hz1
    by_cases hz23 : z ∈ E₂₃
    · exact Or.inr hz23
    exfalso
    have hb1 : L * (qTraj N (i + 1) / qTraj N i - 8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
          55 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
            x1Count st A B x z ∧
        x1Count st A B x z ≤ L * (qTraj N (i + 1) / qTraj N i) := by
      by_contra hc
      exact hz1 ⟨hc, hN_next⟩
    have hb23 : x2Count st A B x z ≤
          6 * (sigmaParam N) ^ 2 * qTraj N i * L +
            33 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ∧
        x3Count st A B x z ≤ (sigmaParam N) ^ 2 * qTraj N i * L ∧
        x3Count st A B x z ≤ (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
      by_contra hc
      exact hz23 ⟨hc, hN_next, hPP_next⟩
    apply hnot
    rw [eventQABx_def]
    exact ⟨hb1.1, hb1.2, by linarith [hb23.1], by linarith [hb23.2.1]⟩
  have h_e1 : (stepCoinMeasure N i st).real E₁ ≤
      2 * Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) :=
    hx1 hN1 ⟨hβ0, hβ1⟩ ⟨hδ0, hδ1⟩ hn_lo hi.le hst hP hPP hQ hQP hAB hA hB x hx
  have h_e23 : (stepCoinMeasure N i st).real E₂₃ ≤
      4 * Real.exp (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2)) :=
    hx23 hN2 hn_lo hn_hi hi hG hAB hA hB hx
  have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hn_log_nn : 0 ≤ (n : ℝ) * (Real.log (N : ℝ)) ^ 3 :=
    mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hlog_nn 3)
  have hexp_le : Real.exp (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2)) ≤
      Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) :=
    Real.exp_le_exp.mpr (by linarith)
  calc (stepCoinMeasure N i st).real
        {z | ¬ eventQABx N i st A B n x z ∧
          eventN N (i + 1) (coinToNextState st z) ∧
          eventPPair N (i + 1) (coinToNextState st z)}
      ≤ (stepCoinMeasure N i st).real (E₁ ∪ E₂₃) := measureReal_mono hcov
    _ ≤ (stepCoinMeasure N i st).real E₁ + (stepCoinMeasure N i st).real E₂₃ :=
        measureReal_union_le E₁ E₂₃
    _ ≤ 6 * Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
        linarith [h_e1, h_e23, hexp_le]

end EventQABxLemma

/-! ### 3. Deterministic Deduction of $\mathcal{Q}_{i+1}$ -/

section DeterministicDeduction

private lemma log_ge_of_ceil_exp {C : ℝ} {N : ℕ} (h : Nat.ceil (Real.exp C) ≤ N) :
    C ≤ Real.log (N : ℝ) := by
  simpa using Real.log_le_log (Real.exp_pos C) ((Nat.le_ceil _).trans (by exact_mod_cast h))

private lemma three_twenty_div_le_tau_coeff {δ β C_min : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ betaZero)
    (hC : 550 / (δ ^ 2 * Real.sqrt β) < C_min) :
    0 < C_min ∧ 320 / C_min ≤ Real.sqrt 3 * δ / ((11 / 5) * Real.sqrt β) := by
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hden_pos : 0 < δ ^ 2 * Real.sqrt β := by positivity
  have hC_pos : 0 < C_min := (div_pos (by norm_num) hden_pos).trans hC
  refine ⟨hC_pos, ?_⟩
  rw [div_le_div_iff₀ hC_pos (mul_pos (by norm_num) hsβ_pos)]
  have h550 : 550 ≤ C_min * (δ ^ 2 * Real.sqrt β) := ((div_lt_iff₀ hden_pos).mp hC).le
  have h704 : 704 * Real.sqrt β ≤ (32 / 25 : ℝ) * (δ ^ 2 * β) * C_min := by
    have hm := mul_le_mul_of_nonneg_right h550 (by positivity : 0 ≤ (32 / 25 : ℝ) * Real.sqrt β)
    have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ0.le
    calc 704 * Real.sqrt β
        = 550 * ((32 / 25 : ℝ) * Real.sqrt β) := by ring
      _ ≤ C_min * (δ ^ 2 * Real.sqrt β) * ((32 / 25 : ℝ) * Real.sqrt β) := hm
      _ = (32 / 25 : ℝ) * (δ ^ 2 * (Real.sqrt β * Real.sqrt β)) * C_min := by ring
      _ = (32 / 25 : ℝ) * (δ ^ 2 * β) * C_min := by rw [hsq]
  have hβ_le1 : β ≤ 1 := hβ1.trans (by rw [betaZero_def]; norm_num)
  have hδβ_le : δ ^ 2 * β ≤ δ := by
    have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
    have h1 : δ ^ 2 * β ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hβ_le1 (sq_nonneg δ)
    linarith
  have hs3 : (32 / 25 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h_prod : (32 / 25 : ℝ) * (δ ^ 2 * β) ≤ Real.sqrt 3 * δ :=
    mul_le_mul hs3 hδβ_le (by positivity) (Real.sqrt_nonneg 3)
  calc 320 * ((11 / 5 : ℝ) * Real.sqrt β)
      = 704 * Real.sqrt β := by ring
    _ ≤ (32 / 25 : ℝ) * (δ ^ 2 * β) * C_min := h704
    _ ≤ (Real.sqrt 3 * δ) * C_min := mul_le_mul_of_nonneg_right h_prod hC_pos.le
    _ = Real.sqrt 3 * δ * C_min := by ring

private lemma sigma_sq_and_ratio_lower {N : ℕ} (hN33 : 33 ≤ N)
    (hlog16 : 16 ≤ Real.log (N : ℝ)) (i : ℕ) :
    (sigmaParam N) ^ 2 ≤ (sigmaParam N) ^ (3 / 2 : ℝ) ∧
      0 ≤ qTraj N (i + 1) / qTraj N i - 16 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i := by
  have hσ_pos : 0 < sigmaParam N := sigmaParam_pos (by omega)
  have hσ_le1 : sigmaParam N ≤ 1 := (sigmaParam_lt_one (by omega)).le
  have hσ_sq : (sigmaParam N) ^ 2 ≤ (sigmaParam N) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by norm_num)
  have hσ_32_le : (sigmaParam N) ^ (3 / 2 : ℝ) ≤ sigmaParam N := by
    conv_rhs => rw [← Real.rpow_one (sigmaParam N)]
    exact Real.rpow_le_rpow_of_exponent_ge hσ_pos hσ_le1 (by norm_num)
  have hσ_small : sigmaParam N ≤ 1 / 256 := by
    rw [sigmaParam_def]
    exact one_div_le_one_div_of_le (by norm_num)
      (by nlinarith : (256 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2)
  have h16_le : 16 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i ≤ 1 / 16 := by
    have h1 : 16 * (sigmaParam N) ^ (3 / 2 : ℝ) ≤ 1 / 16 := by linarith
    exact (mul_le_of_le_one_right (by positivity) (qTraj_le_one N i)).trans h1
  have hq_pos : 0 < qTraj N i := qTraj_pos N i
  have hratio_half : (1 / 2 : ℝ) ≤ qTraj N (i + 1) / qTraj N i := by
    rw [le_div_iff₀ hq_pos]
    linarith [qTraj_le_two_mul_succ hN33 i]
  exact ⟨hσ_sq, by linarith⟩

private lemma sqrt_term_le_sigma_five_quarters {N n i : ℕ} (hN2 : 2 ≤ N)
    {C_min : ℝ} (hC_pos : 0 < C_min)
    (hn_lo : C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ)) :
    155 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
      (155 / C_min) * (sigmaParam N) ^ (5 / 4 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hsL_pos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hsqrt_N : Real.sqrt (N : ℝ) ≤ (n : ℝ) / (C_min * Real.sqrt (Real.log (N : ℝ))) := by
    rw [le_div_iff₀ (mul_pos hC_pos hsL_pos)]
    have hmul : Real.sqrt (N : ℝ) * (C_min * Real.sqrt (Real.log (N : ℝ))) =
        C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg N)]; ring
    exact hmul.trans_le hn_lo
  have hfac_nn : 0 ≤ 155 * sigmaParam N * (qTraj N i) ^ 2 * (n : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sigmaParam_nonneg N)) (sq_nonneg _))
      (Nat.cast_nonneg n)
  calc 155 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ)
      = (155 * sigmaParam N * (qTraj N i) ^ 2 * (n : ℝ)) * Real.sqrt (N : ℝ) := by ring
    _ ≤ (155 * sigmaParam N * (qTraj N i) ^ 2 * (n : ℝ)) *
          ((n : ℝ) / (C_min * Real.sqrt (Real.log (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsqrt_N hfac_nn
    _ = (155 / C_min) * (sigmaParam N / Real.sqrt (Real.log (N : ℝ))) *
          (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
        field_simp [hC_pos.ne', hsL_pos.ne']
    _ = (155 / C_min) * (sigmaParam N) ^ (5 / 4 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
        rw [rpow_five_quarters_sigmaParam hN2]

/-- Single-triple deterministic deduction: for `0 < δ ≤ 1`, `0 < β ≤ betaZero`, and
`550 / (δ ^ 2 * √β) < C_min`, once `N` is sufficiently large, if `st` satisfies
`eventQ δ n N (stepCount β N) i st` and a disjoint `n`-element pair `(A, B)` with `x ∉ A ∪ B`
satisfies `eventQABx N i st A B n x z`, then the step-`(i + 1)` link count
`#(linkEdgesBetween (coinToNextState st z).openEdges A B x)` lies in
`[τ_{i+1} q_{i+1} n^2, q_{i+1} n^2]`. -/
theorem card_linkEdgesBetween_next_bounds_of_eventQABx {δ β C_min : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ betaZero)
    (hC : 550 / (δ ^ 2 * Real.sqrt β) < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      ∀ ⦃st : NibbleState N⦄, eventQ δ n N (stepCount β N) i st →
      ∀ ⦃A B : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        ∀ ⦃z : StepCoin st⦄, eventQABx N i st A B n x z →
          tauTraj δ N (stepCount β N) (i + 1) * qTraj N (i + 1) * (n : ℝ) ^ 2 ≤
              (#(linkEdgesBetween (coinToNextState st z).openEdges A B x) : ℝ) ∧
            (#(linkEdgesBetween (coinToNextState st z).openEdges A B x) : ℝ) ≤
              qTraj N (i + 1) * (n : ℝ) ^ 2 := by
  obtain ⟨hC_pos, htau_coeff⟩ := three_twenty_div_le_tau_coeff hδ0 hδ1 hβ0 hβ1 hC
  obtain ⟨N₁, htau_step⟩ := tauTraj_sub_succ_ge hβ0
  set L_req : ℝ := max 16 ((16 * C_min / 5) ^ 2)
  refine ⟨max N₁ (Nat.ceil (Real.exp L_req) + 33),
    fun N hN n i hn_lo st hQ A B x hAB hA hB hx z hQABx ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN_ceil : Nat.ceil (Real.exp L_req) + 33 ≤ N := (le_max_right _ _).trans hN
  have hN33 : 33 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hL_req : L_req ≤ Real.log (N : ℝ) := log_ge_of_ceil_exp (C := L_req) (by omega)
  have hlog16 : 16 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hL_req
  have hlog_C : (16 * C_min / 5) ^ 2 ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hL_req
  obtain ⟨hL_lo, hL_hi⟩ := (eventQ_def δ n N (stepCount β N) i st ▸ hQ) A B x hAB hA hB hx
  obtain ⟨hnext_dn, hnext_up⟩ := x1_sub_x2_sub_x3_le_card_linkEdgesBetween_next st A B x z
  rcases eventQABx_def N i st A B n x z ▸ hQABx with ⟨hx1_lo, hx1_hi, hx2_hi, hx3_hi⟩
  set L := (#(linkEdgesBetween st.openEdges A B x) : ℝ)
  have hL_nn : 0 ≤ L := Nat.cast_nonneg _
  have hqi_pos : 0 < qTraj N i := qTraj_pos N i
  have hqi1_pos : 0 < qTraj N (i + 1) := qTraj_pos N (i + 1)
  refine ⟨?_, ?_⟩
  · obtain ⟨hσ_sq, hratio_nn⟩ := sigma_sq_and_ratio_lower hN33 hlog16 i
    have h_step1 : L * (qTraj N (i + 1) / qTraj N i -
          16 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) -
        155 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ≤
          (#(linkEdgesBetween (coinToNextState st z).openEdges A B x) : ℝ) := by
      have h8 : 8 * (sigmaParam N) ^ 2 * qTraj N i * L ≤
          8 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i * L :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_sq (by norm_num))
            (qTraj_nonneg N i)) hL_nn
      linarith
    have h_step2 : (tauTraj δ N (stepCount β N) i * qTraj N i * (n : ℝ) ^ 2) *
          (qTraj N (i + 1) / qTraj N i - 16 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) ≤
        L * (qTraj N (i + 1) / qTraj N i - 16 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) :=
      mul_le_mul_of_nonneg_right hL_lo hratio_nn
    have htau_le1 : tauTraj δ N (stepCount β N) i ≤ 1 :=
      tauTraj_le_one hδ0.le hN2 (stepCount β N) i
    have h_step3 : tauTraj δ N (stepCount β N) i * qTraj N (i + 1) * (n : ℝ) ^ 2 -
          16 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 ≤
        (tauTraj δ N (stepCount β N) i * qTraj N i * (n : ℝ) ^ 2) *
          (qTraj N (i + 1) / qTraj N i - 16 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) := by
      have hexp_eq : (tauTraj δ N (stepCount β N) i * qTraj N i * (n : ℝ) ^ 2) *
            (qTraj N (i + 1) / qTraj N i - 16 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) =
          tauTraj δ N (stepCount β N) i * qTraj N (i + 1) * (n : ℝ) ^ 2 -
            tauTraj δ N (stepCount β N) i *
              (16 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2) := by
        field_simp [hqi_pos.ne']
      rw [hexp_eq]
      have hterm_pos : 0 ≤ 16 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
        have := sigmaParam_nonneg N; positivity
      linarith [mul_le_of_le_one_left hterm_pos htau_le1]
    have h155 := sqrt_term_le_sigma_five_quarters (i := i) hN2 hC_pos hn_lo
    have h16_quarter : 16 * (sigmaParam N) ^ (3 / 2 : ℝ) ≤
        (5 / C_min) * (sigmaParam N) ^ (5 / 4 : ℝ) := by
      have hσ_pos : 0 < sigmaParam N := sigmaParam_pos hN2
      have hσ_split : (sigmaParam N) ^ (3 / 2 : ℝ) =
          (sigmaParam N) ^ (1 / 4 : ℝ) * (sigmaParam N) ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_add hσ_pos]; congr 1; norm_num
      have hsL_ge : 16 * C_min / 5 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.le_sqrt_of_sq_le hlog_C
      have hsL_pos : 0 < Real.sqrt (Real.log (N : ℝ)) :=
        Real.sqrt_pos.mpr (by linarith : 0 < Real.log (N : ℝ))
      have hdiv_le : 16 * (1 / Real.sqrt (Real.log (N : ℝ))) ≤ 5 / C_min := by
        rw [mul_one_div, div_le_div_iff₀ hsL_pos hC_pos]
        linarith
      rw [hσ_split, rpow_quarter_sigmaParam hN2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdiv_le (Real.rpow_nonneg hσ_pos.le _)
    have h16_term : 16 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 ≤
        (5 / C_min) * (sigmaParam N) ^ (5 / 4 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h16_quarter (sq_nonneg _)) (sq_nonneg _)
    have hq_two : qTraj N i ≤ 2 * qTraj N (i + 1) := qTraj_le_two_mul_succ hN33 i
    have h_err_320 : (160 / C_min) * (sigmaParam N) ^ (5 / 4 : ℝ) *
          (qTraj N i) ^ 2 * (n : ℝ) ^ 2 ≤
        ((320 / C_min) * qTraj N i * (sigmaParam N) ^ (5 / 4 : ℝ)) *
          (qTraj N (i + 1) * (n : ℝ) ^ 2) := by
      have hfac_nn : 0 ≤ (160 / C_min) * (sigmaParam N) ^ (5 / 4 : ℝ) *
          qTraj N i * (n : ℝ) ^ 2 := by
        have := sigmaParam_nonneg N; have := qTraj_nonneg N i; positivity
      calc (160 / C_min) * (sigmaParam N) ^ (5 / 4 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2
          = ((160 / C_min) * (sigmaParam N) ^ (5 / 4 : ℝ) * qTraj N i * (n : ℝ) ^ 2) *
              qTraj N i := by ring
        _ ≤ ((160 / C_min) * (sigmaParam N) ^ (5 / 4 : ℝ) * qTraj N i * (n : ℝ) ^ 2) *
              (2 * qTraj N (i + 1)) := mul_le_mul_of_nonneg_left hq_two hfac_nn
        _ = ((320 / C_min) * qTraj N i * (sigmaParam N) ^ (5 / 4 : ℝ)) *
              (qTraj N (i + 1) * (n : ℝ) ^ 2) := by ring
    have h_tau_diff : (320 / C_min) * qTraj N i * (sigmaParam N) ^ (5 / 4 : ℝ) ≤
        tauTraj δ N (stepCount β N) i - tauTraj δ N (stepCount β N) (i + 1) := by
      have h1 : (320 / C_min) * (qTraj N i * (sigmaParam N) ^ (5 / 4 : ℝ)) ≤
          (Real.sqrt 3 * δ / ((11 / 5) * Real.sqrt β)) *
            (qTraj N i * (sigmaParam N) ^ (5 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right htau_coeff
          (mul_nonneg (qTraj_nonneg N i) (Real.rpow_nonneg (sigmaParam_nonneg N) _))
      have h2 := htau_step hN1 hδ0.le i
      calc (320 / C_min) * qTraj N i * (sigmaParam N) ^ (5 / 4 : ℝ)
          = (320 / C_min) * (qTraj N i * (sigmaParam N) ^ (5 / 4 : ℝ)) := by ring
        _ ≤ (Real.sqrt 3 * δ / ((11 / 5) * Real.sqrt β)) *
              (qTraj N i * (sigmaParam N) ^ (5 / 4 : ℝ)) := h1
        _ = Real.sqrt 3 * δ * qTraj N i * (sigmaParam N) ^ (5 / 4 : ℝ) /
              ((11 / 5) * Real.sqrt β) := by ring
        _ ≤ tauTraj δ N (stepCount β N) i - tauTraj δ N (stepCount β N) (i + 1) := h2
    have h_err_tau : ((320 / C_min) * qTraj N i * (sigmaParam N) ^ (5 / 4 : ℝ)) *
          (qTraj N (i + 1) * (n : ℝ) ^ 2) ≤
        (tauTraj δ N (stepCount β N) i - tauTraj δ N (stepCount β N) (i + 1)) *
          (qTraj N (i + 1) * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right h_tau_diff (mul_nonneg hqi1_pos.le (sq_nonneg _))
    have h_sum160 : (5 / C_min) * (sigmaParam N) ^ (5 / 4 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 +
          (155 / C_min) * (sigmaParam N) ^ (5 / 4 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 =
        (160 / C_min) * (sigmaParam N) ^ (5 / 4 : ℝ) * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by ring
    linarith
  · calc (#(linkEdgesBetween (coinToNextState st z).openEdges A B x) : ℝ)
        ≤ x1Count st A B x z := hnext_up
      _ ≤ L * (qTraj N (i + 1) / qTraj N i) := hx1_hi
      _ ≤ (qTraj N i * (n : ℝ) ^ 2) * (qTraj N (i + 1) / qTraj N i) :=
          mul_le_mul_of_nonneg_right hL_hi (div_nonneg hqi1_pos.le hqi_pos.le)
      _ = qTraj N (i + 1) * (n : ℝ) ^ 2 := by field_simp [hqi_pos.ne']

/-- Global deterministic deduction `\bigcap_{A, B, x} \mathcal{Q}_{A, B, x} ⇒ \mathcal{Q}_{i+1}`:
once `N` is sufficiently large, if `eventQ` holds at step `i` and `eventQABx N i st A B n x z`
holds for every disjoint `n`-element pair `(A, B)` and root `x ∉ A ∪ B`, then `eventQ` holds at
step `i + 1`. -/
theorem eventQ_succ_of_forall_eventQABx {δ β C_min : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ betaZero)
    (hC : 550 / (δ ^ 2 * Real.sqrt β) < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      ∀ ⦃st : NibbleState N⦄, eventQ δ n N (stepCount β N) i st →
      ∀ ⦃z : StepCoin st⦄,
        (∀ A B : Finset (Fin N), ∀ x : Fin N,
          Disjoint A B → #A = n → #B = n → x ∉ A ∪ B → eventQABx N i st A B n x z) →
        eventQ δ n N (stepCount β N) (i + 1) (coinToNextState st z) := by
  obtain ⟨N₀, hdet⟩ := card_linkEdgesBetween_next_bounds_of_eventQABx hδ0 hδ1 hβ0 hβ1 hC
  refine ⟨N₀, fun N hN n i hn_lo st hQ z hall ↦ ?_⟩
  rw [eventQ_def]
  intro A B x hAB hA hB hx
  exact hdet hN hn_lo hQ hAB hA hB hx (hall A B x hAB hA hB hx)

end DeterministicDeduction

/-! ### 4. Union Bound and Trajectory Conditional Bound on $\neg \mathcal{Q}_{i+1}$ -/

section UnionBoundAndTrajectory

private def validQTriples (N n : ℕ) : Finset (Fin N × Finset (Fin N) × Finset (Fin N)) :=
  (Finset.univ ×ˢ (((Finset.univ : Finset (Fin N)).powersetCard n) ×ˢ
    ((Finset.univ : Finset (Fin N)).powersetCard n))).filter
    (fun t ↦ Disjoint t.2.1 t.2.2 ∧ t.1 ∉ t.2.1 ∪ t.2.2)

private lemma mem_validQTriples_iff {N n : ℕ}
    {t : Fin N × Finset (Fin N) × Finset (Fin N)} :
    t ∈ validQTriples N n ↔
      #t.2.1 = n ∧ #t.2.2 = n ∧ Disjoint t.2.1 t.2.2 ∧ t.1 ∉ t.2.1 ∪ t.2.2 := by
  simp only [validQTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  tauto

private lemma card_validQTriples_le (N n : ℕ) :
    (#(validQTriples N n) : ℝ) ≤ (N : ℝ) ^ (2 * n + 1) := by
  have hsub : validQTriples N n ⊆ Finset.univ ×ˢ
      (((Finset.univ : Finset (Fin N)).powersetCard n) ×ˢ
        ((Finset.univ : Finset (Fin N)).powersetCard n)) := Finset.filter_subset _ _
  have hcard_le : #(validQTriples N n) ≤ N * (N.choose n * N.choose n) := by
    simpa [Finset.card_product, Fintype.card_fin, Finset.card_powersetCard] using
      card_le_card hsub
  have hcho_le : N.choose n ≤ N ^ n := by
    have h1 : N.descFactorial n ≤ N ^ n := Nat.descFactorial_le_pow N n
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
    have h2 : 1 * N.choose n ≤ n.factorial * N.choose n :=
      Nat.mul_le_mul_right _ (Nat.factorial_pos n)
    rw [one_mul] at h2
    exact h2.trans h1
  have hnat : #(validQTriples N n) ≤ N ^ (2 * n + 1) := by
    calc #(validQTriples N n)
        ≤ N * (N.choose n * N.choose n) := hcard_le
      _ ≤ N * (N ^ n * N ^ n) := by gcongr
      _ = N ^ (2 * n + 1) := by ring
  exact_mod_cast hnat

/-- Exponential union bound for `¬ eventQ`: on any good state `eventG δ β n N i st`, the
probability that `eventQ` fails at step `i + 1` while `eventN` and `eventPPair` hold is at most
`6 * N ^ (2 * n + 1) * exp(-(1 / 1376) * n * (log N)^3)`. -/
theorem stepCoin_not_eventQ_inter_le {δ β C_min C_max : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ betaZero)
    (hC : 550 / (δ ^ 2 * Real.sqrt β) < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
        (stepCoinMeasure N i st).real
          {z | ¬ eventQ δ n N (stepCount β N) (i + 1) (coinToNextState st z) ∧
            eventN N (i + 1) (coinToNextState st z) ∧
            eventPPair N (i + 1) (coinToNextState st z)} ≤
          6 * (N : ℝ) ^ (2 * n + 1) *
            Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
  obtain ⟨hC_pos, _⟩ := three_twenty_div_le_tau_coeff hδ0 hδ1 hβ0 hβ1 hC
  obtain ⟨N₁, hdet⟩ := eventQ_succ_of_forall_eventQABx hδ0 hδ1 hβ0 hβ1 hC
  obtain ⟨N₂, hlem12⟩ :=
    stepCoin_not_eventQABx_inter_le (C_max := C_max) hδ0.le hδ1 hβ0.le hβ1 hC_pos
  refine ⟨max N₁ N₂, fun N hN n i hn_lo hn_hi hi st hG ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
  have hQ_i : eventQ δ n N (stepCount β N) i st := (eventG_def δ β n N i st ▸ hG).2.2.2.2.2.2
  have hsub :
      {z : StepCoin st | ¬ eventQ δ n N (stepCount β N) (i + 1) (coinToNextState st z) ∧
          eventN N (i + 1) (coinToNextState st z) ∧
          eventPPair N (i + 1) (coinToNextState st z)} ⊆
        ⋃ t ∈ validQTriples N n,
          {z : StepCoin st | ¬ eventQABx N i st t.2.1 t.2.2 n t.1 z ∧
            eventN N (i + 1) (coinToNextState st z) ∧
            eventPPair N (i + 1) (coinToNextState st z)} := by
    rintro z ⟨hnotQ, hN_next, hPP_next⟩
    have hnot_all : ¬ ∀ A B : Finset (Fin N), ∀ x : Fin N,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B → eventQABx N i st A B n x z :=
      fun hall ↦ hnotQ (hdet hN1 hn_lo hQ_i hall)
    push Not at hnot_all
    rcases hnot_all with ⟨A, B, x, hAB, hA, hB, hx, hnot_abx⟩
    exact Set.mem_iUnion₂.mpr
      ⟨(x, A, B), mem_validQTriples_iff.mpr ⟨hA, hB, hAB, hx⟩, hnot_abx, hN_next, hPP_next⟩
  have h_each : ∀ t ∈ validQTriples N n,
      (stepCoinMeasure N i st).real
        {z | ¬ eventQABx N i st t.2.1 t.2.2 n t.1 z ∧
          eventN N (i + 1) (coinToNextState st z) ∧
          eventPPair N (i + 1) (coinToNextState st z)} ≤
        6 * Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
    rintro ⟨x, A, B⟩ ht
    rcases mem_validQTriples_iff.mp ht with ⟨hA, hB, hAB, hx⟩
    exact hlem12 hN2 hn_lo hn_hi hi hG hAB hA hB hx
  calc (stepCoinMeasure N i st).real
        {z | ¬ eventQ δ n N (stepCount β N) (i + 1) (coinToNextState st z) ∧
          eventN N (i + 1) (coinToNextState st z) ∧
          eventPPair N (i + 1) (coinToNextState st z)}
      ≤ ∑ t ∈ validQTriples N n,
          (stepCoinMeasure N i st).real
            {z | ¬ eventQABx N i st t.2.1 t.2.2 n t.1 z ∧
              eventN N (i + 1) (coinToNextState st z) ∧
              eventPPair N (i + 1) (coinToNextState st z)} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans
          (measureReal_biUnion_finset_le (validQTriples N n) _)
    _ ≤ ∑ _t ∈ validQTriples N n,
          6 * Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) :=
        Finset.sum_le_sum h_each
    _ = (#(validQTriples N n) : ℝ) *
          (6 * Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ (2 * n + 1) *
          (6 * Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3)) :=
        mul_le_mul_of_nonneg_right (card_validQTriples_le N n) (by positivity)
    _ = 6 * (N : ℝ) ^ (2 * n + 1) *
          Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 3) := by ring

/-- Polynomial-tail intersection bound for `¬ eventQ`: for every `K : ℕ` and sufficiently large
`N`, `(stepCoinMeasure N i st).real {z | ¬ eventQ ... ∧ eventN ... ∧ eventPPair ...} ≤
(N : ℝ) ^ (-(K : ℝ))`. -/
theorem stepCoin_not_eventQ_inter_le_rpow {δ β C_min C_max : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ betaZero)
    (hC : 550 / (δ ^ 2 * Real.sqrt β) < C_min) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
        (stepCoinMeasure N i st).real
          {z | ¬ eventQ δ n N (stepCount β N) (i + 1) (coinToNextState st z) ∧
            eventN N (i + 1) (coinToNextState st z) ∧
            eventPPair N (i + 1) (coinToNextState st z)} ≤
          (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨hC_pos, _⟩ := three_twenty_div_le_tau_coeff hδ0 hδ1 hβ0 hβ1 hC
  obtain ⟨N₁, hinter⟩ := stepCoin_not_eventQ_inter_le (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC
  set L_req : ℝ := max (1 / C_min ^ 2) (1376 * (4 + (K : ℝ)))
  refine ⟨max N₁ (Nat.ceil (Real.exp L_req) + 6), fun N hN n i hn_lo hn_hi hi st hG ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN_ceil : Nat.ceil (Real.exp L_req) + 6 ≤ N := (le_max_right _ _).trans hN
  have hN6 : 6 ≤ N := by omega
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  set L := Real.log (N : ℝ)
  have hL_req : L_req ≤ L := log_ge_of_ceil_exp (C := L_req) (by omega)
  have hL_Cmin : 1 / C_min ^ 2 ≤ L := (le_max_left _ _).trans hL_req
  have hL_K : 1376 * (4 + (K : ℝ)) ≤ L := (le_max_right _ _).trans hL_req
  have hL_ge1 : 1 ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have hNL : (1 / C_min) ^ 2 ≤ (N : ℝ) * L := by rw [one_div_pow]; nlinarith
    have hm := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hNL) hC_pos.le
    rw [mul_one_div_cancel hC_pos.ne'] at hm
    exact hm.trans hn_lo
  have h6_pow : 6 * (N : ℝ) ^ (2 * n + 1) ≤ Real.exp (((2 * n + 2 : ℕ) : ℝ) * L) := by
    have h6N : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
    calc 6 * (N : ℝ) ^ (2 * n + 1)
        ≤ (N : ℝ) * (N : ℝ) ^ (2 * n + 1) :=
          mul_le_mul_of_nonneg_right h6N (pow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (2 * n + 2) := by ring
      _ = Real.exp (((2 * n + 2 : ℕ) : ℝ) * L) := by
          rw [mul_comm, Real.exp_nat_mul, Real.exp_log hN_pos]
  have hexp_le : Real.exp (((2 * n + 2 : ℕ) : ℝ) * L) *
        Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * L ^ 3) ≤
      (N : ℝ) ^ (-(K : ℝ)) := by
    rw [← Real.exp_add, Real.rpow_def_of_pos hN_pos (-(K : ℝ))]
    refine Real.exp_le_exp.mpr ?_
    have h_lin1 : ((2 * n + 2 : ℕ) : ℝ) * L + (K : ℝ) * L ≤
        (4 + (K : ℝ)) * (n : ℝ) * L := by
      push_cast
      have h2n : 2 * (n : ℝ) + 2 + (K : ℝ) ≤ (4 + (K : ℝ)) * (n : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) K]
      exact (by ring : (2 * (n : ℝ) + 2) * L + (K : ℝ) * L =
        (2 * (n : ℝ) + 2 + (K : ℝ)) * L).trans_le
          (mul_le_mul_of_nonneg_right h2n (by linarith))
    have h_lin2 : (4 + (K : ℝ)) * (n : ℝ) * L ≤ (1 / 1376 : ℝ) * (n : ℝ) * L ^ 3 := by
      have hL2 : L ≤ L ^ 2 := by nlinarith
      have hcoef : 4 + (K : ℝ) ≤ (1 / 1376 : ℝ) * L ^ 2 := by linarith
      calc (4 + (K : ℝ)) * (n : ℝ) * L
          = (4 + (K : ℝ)) * ((n : ℝ) * L) := by ring
        _ ≤ ((1 / 1376 : ℝ) * L ^ 2) * ((n : ℝ) * L) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg (Nat.cast_nonneg n) (by linarith))
        _ = (1 / 1376 : ℝ) * (n : ℝ) * L ^ 3 := by ring
    linarith [show L * -(K : ℝ) = -((K : ℝ) * L) by ring]
  calc (stepCoinMeasure N i st).real
        {z | ¬ eventQ δ n N (stepCount β N) (i + 1) (coinToNextState st z) ∧
          eventN N (i + 1) (coinToNextState st z) ∧
          eventPPair N (i + 1) (coinToNextState st z)}
      ≤ (6 * (N : ℝ) ^ (2 * n + 1)) *
          Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * L ^ 3) := by
        simpa [L, mul_assoc] using hinter hN1 hn_lo hn_hi hi hG
    _ ≤ Real.exp (((2 * n + 2 : ℕ) : ℝ) * L) *
          Real.exp (-(1 / 1376 : ℝ) * (n : ℝ) * L ^ 3) :=
        mul_le_mul_of_nonneg_right h6_pow (Real.exp_nonneg _)
    _ ≤ (N : ℝ) ^ (-(K : ℝ)) := hexp_le

/-- One-step polynomial tail bound on `¬ eventQ`: combining `stepCoin_not_eventQ_inter_le_rpow`
with `stepCoin_not_eventN_le_rpow` and `stepCoin_not_eventPPair_le_rpow`, for every `K : ℕ` and
sufficiently large `N`, on any `StepGoodState δ β n N i st`, the one-step conditional probability of
`¬ eventQ δ n N (stepCount β N) (i + 1)` is at most `(N : ℝ) ^ (-(K : ℝ))`. -/
theorem stepCoin_not_eventQ_le_rpow {δ β C_min C_max : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ betaZero)
    (hC : 550 / (δ ^ 2 * Real.sqrt β) < C_min) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, StepGoodState δ β n N i st →
        (stepCoinMeasure N i st).real
          {z | ¬ eventQ δ n N (stepCount β N) (i + 1) (coinToNextState st z)} ≤
          (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨N₁, hQ_int⟩ :=
    stepCoin_not_eventQ_inter_le_rpow (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC (K + 1)
  obtain ⟨N₂, hN_step⟩ := stepCoin_not_eventN_le_rpow hβ0 hβ1 (K + 1)
  obtain ⟨N₃, hPP_step⟩ := stepCoin_not_eventPPair_le_rpow hβ1 (K + 1)
  refine ⟨max (max N₁ N₂) (max N₃ 3), fun N hN n i hn_lo hn_hi hi st hgood ↦ ?_⟩
  have hN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN3 : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_three : 3 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hG : eventG δ β n N i st := (stepGoodState_def δ β n N i st ▸ hgood).1
  let S_int : Set (StepCoin st) :=
    {z | ¬ eventQ δ n N (stepCount β N) (i + 1) (coinToNextState st z) ∧
      eventN N (i + 1) (coinToNextState st z) ∧
      eventPPair N (i + 1) (coinToNextState st z)}
  let S_N : Set (StepCoin st) := {z | ¬ eventN N (i + 1) (coinToNextState st z)}
  let S_PP : Set (StepCoin st) := {z | ¬ eventPPair N (i + 1) (coinToNextState st z)}
  have hcov :
      {z : StepCoin st | ¬ eventQ δ n N (stepCount β N) (i + 1) (coinToNextState st z)} ⊆
        S_int ∪ S_N ∪ S_PP := by
    intro z hz
    rw [Set.mem_ofPred_eq] at hz
    by_cases hNz : eventN N (i + 1) (coinToNextState st z)
    · by_cases hPPz : eventPPair N (i + 1) (coinToNextState st z)
      · exact Or.inl (Or.inl ⟨hz, hNz, hPPz⟩)
      · exact Or.inr hPPz
    · exact Or.inl (Or.inr hNz)
  have hb1 : (stepCoinMeasure N i st).real S_int ≤ (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) :=
    hQ_int hN1 hn_lo hn_hi hi hG
  have hb2 : (stepCoinMeasure N i st).real S_N ≤ (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) :=
    hN_step hN2 hδ0.le hi hgood
  have hb3 : (stepCoinMeasure N i st).real S_PP ≤ (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) :=
    hPP_step hN3 hδ0.le hi hgood
  have h_inv : (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) = (N : ℝ)⁻¹ * (N : ℝ) ^ (-(K : ℝ)) := by
    rw [show -((K + 1 : ℕ) : ℝ) = (-1 : ℝ) + -(K : ℝ) by push_cast; ring,
      Real.rpow_add hN_pos, Real.rpow_neg_one]
  have h3_inv : 3 * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hN_pos]; exact_mod_cast hN_three
  calc (stepCoinMeasure N i st).real
        {z | ¬ eventQ δ n N (stepCount β N) (i + 1) (coinToNextState st z)}
      ≤ (stepCoinMeasure N i st).real (S_int ∪ S_N ∪ S_PP) := measureReal_mono hcov
    _ ≤ (stepCoinMeasure N i st).real (S_int ∪ S_N) + (stepCoinMeasure N i st).real S_PP :=
        measureReal_union_le _ _
    _ ≤ (stepCoinMeasure N i st).real S_int + (stepCoinMeasure N i st).real S_N +
          (stepCoinMeasure N i st).real S_PP :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ 3 * (N : ℝ) ^ (-((K + 1 : ℕ) : ℝ)) := by linarith [hb1, hb2, hb3]
    _ = (3 * (N : ℝ)⁻¹) * (N : ℝ) ^ (-(K : ℝ)) := by rw [h_inv]; ring
    _ ≤ (N : ℝ) ^ (-(K : ℝ)) :=
        mul_le_of_le_one_left (Real.rpow_nonneg hN_pos.le _) h3_inv

/-- Polynomial-tail conditional probability bound on `nibbleMeasure` for
`¬ eventQ δ n N (stepCount β N) (i + 1)` given `goodUpTo δ β n N i`. -/
theorem cond_real_not_eventQ_le_rpow {δ β C_min C_max : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ betaZero)
    (hC : 550 / (δ ^ 2 * Real.sqrt β) < C_min) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      ∀ (hi : i < stepCount β N),
      ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
          {traj | ¬ eventQ δ n N (stepCount β N) (i + 1) (traj ⟨i + 1, Nat.succ_lt_succ hi⟩)} ≤
        (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := stepCoin_not_eventQ_le_rpow (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC K
  refine ⟨N₁, fun N hN n i hn_lo hn_hi hi ↦ ?_⟩
  exact (cond_real_step_le_of_validTrajectory (N := N) (I := stepCount β N) (i := i) hi
    (A := {traj | goodUpTo δ β n N i traj})
    (fun traj₁ traj₂ h ↦ goodUpTo_depends_le traj₁ traj₂ h)
    (P_st := fun st ↦ StepGoodState δ β n N i st)
    (fun traj htr_val hA ↦ stepGoodState_of_goodUpTo hi.le htr_val hA)
    (B := fun _ st' ↦ ¬ eventQ δ n N (stepCount β N) (i + 1) st')
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (fun st _ hgood ↦ hN₁ hN hn_lo hn_hi hi hgood)).2

end UnionBoundAndTrajectory

end Papers.arxiv_2504_06076
