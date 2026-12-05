module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Singh Kang, Landon Butler, Abhineet
   Agarwal, Yigit Efe Erginbas, Ramtin Pedarsani, Kannan Ramchandran, Bin Yu, "SPEX: Scaling
   Feature Interaction Explanations for LLMs", arXiv:2502.13870 (v1),
   https://arxiv.org/abs/2502.13870v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.CoalitionInteraction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_13870.FourierMasking
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fourier-to-Interaction Index Identities and Sparse Surrogate Attribution in SPEX

Closed-form conversions between Boolean Fourier coefficients and cooperative-game attribution and
interaction indices from `arXiv:2502.13870v1` (*SPEX: Scaling Feature Interaction Explanations
for LLMs*) under standard Lean axioms: Harsanyi dividends (Möbius coefficients), Banzhaf values
and interaction indices, Shapley values and interaction indices, Faith-Banzhaf, Faith-Shapley,
and Shapley-Taylor interaction indices, sparse surrogate post-processing over $\mathcal{K}$, and
a 3-feature double-negative parity benchmark.

## Main declarations

- `harsanyiDividend_eq_coalitionFourier`, `coalitionFourier_eq_harsanyiDividend`,
  `forall_harsanyiDividend_eq_zero_iff_coalitionFourier`,
  `banzhafInteraction_eq_coalitionFourier`, `banzhafValue_eq_coalitionFourier`,
  `shapleyInteraction_eq_coalitionFourier`, `shapleyValue_eq_coalitionFourier`.
- `faithBanzhafObjective`, `faithBanzhafInteraction`,
  `faithBanzhafObjective_faithBanzhafInteraction_le`, `faithBanzhafObjective_eq_min_iff`,
  `faithShapleyInteraction`, `faithShapleyInteraction_eq_coalitionFourier`,
  `shapleyTaylorInteraction`, `shapleyTaylorInteraction_eq_coalitionFourier`,
  `sum_shapleyTaylorInteraction`.
- `surrogateCoalitionGame`, `shapleyInteraction_surrogateCoalitionGame`,
  `doubleNegative_fin3_benchmark`.

## Source correspondence

- `\label{tab:fourier-def-1}`,
  `\label{eq:mobius}` (`appendix/algorithm_apdx.tex` L11–20; `appendix/interactions.tex` L1–119):
  `neg_one_pow_card_inter_eq_sum_unanimityGame`, `harsanyiDividend_eq_coalitionFourier`,
  `sum_powerset_filter_subset_neg_one_pow`, `coalitionFourier_eq_harsanyiDividend`,
  `forall_harsanyiDividend_eq_zero_iff_coalitionFourier`,
  `banzhafInteraction_eq_coalitionFourier`, `banzhafValue_eq_coalitionFourier`,
  `shapleyInteraction_eq_binomial_sum`, `integral_one_add_pow_eq_sum`,
  `sum_choose_neg_two_pow_div_succ_eq_neg_half`, `sum_choose_neg_two_pow_div_succ`,
  `shapleyInteraction_eq_coalitionFourier`, `shapleyValue_eq_coalitionFourier`,
  `table1_unscaled_shapleyValue_counterexample`,
  `shapleyInteraction_const_dividend_counterexample`, `faithBanzhafApprox`, `faithBanzhafObjective`,
  `faithBanzhafInteraction`, `faithBanzhafInteraction_eq_zero_of_lt`,
  `sum_sq_sub_eq_two_pow_mul_degree_split`, `parseval_unscaled_coalition_counterexample`,
  `faithBanzhafObjective_eq_fourier`, `faithBanzhafObjective_faithBanzhafInteraction_le`,
  `faithBanzhafObjective_eq_min_iff`, `faithBanzhafInteraction_of_ge_card`,
  `faithBanzhafInteraction_one_singleton`, `faithShapleyInteraction`,
  `faithShapleyInteraction_eq_zero_of_lt`, `faithShapley_choose_pos`,
  `faithShapleyInteraction_eq_coalitionFourier_interm`,
  `faithShapleyInteraction_eq_coalitionFourier`, `faithShapleyInteraction_of_ge_card`,
  `faithShapleyInteraction_one_singleton`, `shapleyTaylorInteraction`,
  `shapleyTaylorInteraction_of_card_lt`, `shapleyTaylorInteraction_of_card_gt`,
  `shapleyTaylorInteraction_of_card_eq_interm`, `shapleyTaylorInteraction_of_card_eq`,
  `shapleyTaylorInteraction_eq_coalitionFourier`, `shapleyTaylorInteraction_one_singleton`,
  `sum_shapleyTaylorInteraction`.
- `\label{sec:method}`, `\label{sec:intro}` (`sections/method.tex` L99; `sections/intro.tex` L26):
  `surrogateCoalitionGame`, `coalitionFourier_surrogateCoalitionGame`,
  `banzhafInteraction_surrogateCoalitionGame`, `shapleyInteraction_surrogateCoalitionGame`,
  `faithBanzhafInteraction_surrogateCoalitionGame`, `doubleNegative_fin3_benchmark`.

## Formalization Notes

- In `arXiv:2502.13870v1`, Table 1 col 1 (`appendix/algorithm_apdx.tex`, line 16) omits the
  factor $-2$ present in `appendix/interactions.tex`, line 63; `shapleyValue_eq_coalitionFourier`
  includes $-2$, and `table1_unscaled_shapleyValue_counterexample` checks `Fin 2`.
- In `arXiv:2502.13870v1`, `appendix/interactions.tex`, line 34 writes $I^M(S)$ in the numerator
  instead of $I^M(T)$ (used in lines 35–40); `shapleyInteraction_eq_binomial_sum` uses $I^M(T)$,
  and `shapleyInteraction_const_dividend_counterexample` checks `Fin 2`.
- In `arXiv:2502.13870v1`, `appendix/interactions.tex`, line 74 omits the Parseval factor $2^n$
  (which does not alter the minimizer); `faithBanzhafObjective_eq_fourier` retains `(2 : ℝ) ^ n`,
  and `parseval_unscaled_coalition_counterexample` illustrates the scaling on `Fin 2`.
-/

@[expose] public section
namespace Papers.arxiv_2502_13870
open GameTheory
open scoped BigOperators
local notation "F2[" n "]" => (Fin n → ZMod 2)

/-! ### Combinatorial Subset-Interval Helpers -/
private lemma sum_powerset_filter_subset_union {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    {S R : Finset ι} (hSR : S ⊆ R) (f : Finset ι → M) :
    ∑ T ∈ R.powerset.filter (S ⊆ ·), f T = ∑ W ∈ (R \ S).powerset, f (S ∪ W) := by
  symm; refine Finset.sum_nbij (fun W ↦ S ∪ W) ?_ ?_ ?_ fun _ _ ↦ rfl
  · exact fun W hW ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hSR
      ((Finset.mem_powerset.mp hW).trans Finset.sdiff_subset)), Finset.subset_union_left⟩
  · intro W₁ hW₁ W₂ hW₂ hEq; dsimp only at hEq
    rw [← Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right
      (Finset.mem_powerset.mp hW₁)), hEq, Finset.union_sdiff_cancel_left
      (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW₂))]
  · intro T hT; rcases Finset.mem_filter.mp (Finset.mem_coe.mp hT) with ⟨hTR, hST⟩
    exact ⟨T \ S, Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
      (Finset.mem_powerset.mp hTR) le_rfl)), Finset.union_sdiff_of_subset hST⟩
private lemma sum_powerset_filter_subset_card {ι : Type*} [DecidableEq ι] {S R : Finset ι}
    (hSR : S ⊆ R) (g : ℕ → ℝ) : ∑ T ∈ R.powerset.filter (S ⊆ ·), g T.card =
      ∑ k ∈ Finset.range (R.card - S.card + 1),
        ((R.card - S.card).choose k : ℝ) * g (S.card + k) := by
  have hcs : (R \ S).card = R.card - S.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSR]
  have hdisj : ∑ W ∈ (R \ S).powerset, g (S ∪ W).card =
      ∑ W ∈ (R \ S).powerset, g (S.card + W.card) := Finset.sum_congr rfl fun W hW ↦ by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right
      (Finset.mem_powerset.mp hW))]
  have hmaps : ∀ W ∈ (R \ S).powerset, W.card ∈ Finset.range (R.card - S.card + 1) := fun W hW ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hcs ▸ Finset.card_le_card
      (Finset.mem_powerset.mp hW)))
  rw [sum_powerset_filter_subset_union hSR, hdisj, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : ∑ W ∈ (R \ S).powerset.filter (fun W ↦ W.card = k), g (S.card + W.card) =
      ∑ _W ∈ (R \ S).powersetCard k, g (S.card + k) := by
    rw [Finset.powersetCard_eq_filter]
    exact Finset.sum_congr rfl fun W hW ↦ by rw [(Finset.mem_filter.mp hW).2]
  rw [hc, Finset.sum_const, Finset.card_powersetCard, hcs, nsmul_eq_mul]
private lemma sum_powerset_pow_card {ι : Type*} (A : Finset ι) (x : ℝ) :
    ∑ T ∈ A.powerset, x ^ T.card = (1 + x) ^ A.card := by
  classical
  have hf : A.powerset = A.powerset.filter (∅ ⊆ ·) := by ext T; simp
  rw [hf, sum_powerset_filter_subset_card (Finset.empty_subset A) (x ^ ·), add_comm 1 x, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.card_empty, tsub_zero, zero_add, one_pow, mul_one]; ring
private lemma sum_fubini_rel {α β : Type*} (A : Finset α) (B : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] (w : α → β → ℝ) (f : β → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B with P a b, w a b * f b) = ∑ b ∈ B, (∑ a ∈ A with P a b, w a b) * f b := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
private lemma sum_filter_fubini {n : ℕ} (P Q : Finset (Fin n) → Prop) [DecidablePred P]
    [DecidablePred Q] (hPQ : ∀ T R, P T → T ⊆ R → Q R) (w f : Finset (Fin n) → ℝ) :
    (∑ T ∈ Finset.univ.filter P, w T * ∑ R ∈ Finset.univ.filter (T ⊆ ·), f R) =
      ∑ R ∈ Finset.univ.filter Q, f R * ∑ T ∈ R.powerset.filter P, w T := by
  have hmul : (∑ T ∈ Finset.univ.filter P, w T * ∑ R ∈ Finset.univ.filter (T ⊆ ·), f R) =
      ∑ T ∈ Finset.univ.filter P, ∑ R ∈ Finset.univ with T ⊆ R, w T * f R :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  rw [hmul, sum_fubini_rel (Finset.univ.filter P) Finset.univ (fun T R ↦ T ⊆ R)
    (fun T _ ↦ w T) f, Finset.sum_filter (s := Finset.univ)]
  refine Finset.sum_congr rfl fun R _ ↦ ?_; by_cases hR : Q R
  · simp only [hR, ↓reduceIte]; rw [mul_comm]; congr 1
    exact Finset.sum_congr (by ext T; simp [and_comm]) fun _ _ ↦ rfl
  · simp only [hR, ↓reduceIte]
    have hempty : (Finset.univ.filter P).filter (· ⊆ R) = ∅ := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; exact fun ⟨hPT, hTR⟩ ↦ hR (hPQ T R hPT hTR)
    rw [hempty, Finset.sum_empty, zero_mul]
private lemma sum_filter_subset_swap {n : ℕ} (S : Finset (Fin n)) (w f : Finset (Fin n) → ℝ) :
    (∑ T ∈ Finset.univ.filter (S ⊆ ·), w T * ∑ R ∈ Finset.univ.filter (T ⊆ ·), f R) =
      ∑ R ∈ Finset.univ.filter (S ⊆ ·), f R * ∑ T ∈ R.powerset.filter (S ⊆ ·), w T :=
  sum_filter_fubini (S ⊆ ·) (S ⊆ ·) (fun _ _ hST hTR ↦ hST.trans hTR) w f

/-! ### 1. Fourier to Möbius Coefficients (Harsanyi Dividends) -/
/-- Expansion of $(-1)^{|S \cap R|}$ in the unanimity-game basis over subsets $T \subseteq R$. -/
theorem neg_one_pow_card_inter_eq_sum_unanimityGame {n : ℕ} (S R : Finset (Fin n)) :
    (-1 : ℝ) ^ (S ∩ R).card =
      ∑ T ∈ R.powerset, (-2 : ℝ) ^ T.card * Coalition.unanimityGame T S := by
  have hsub : ∑ T ∈ R.powerset, (-2 : ℝ) ^ T.card * Coalition.unanimityGame T S =
      ∑ T ∈ (S ∩ R).powerset, (-2 : ℝ) ^ T.card := by
    simp_rw [Coalition.unanimityGame_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext T; simp [and_comm]) fun _ _ ↦ rfl
  rw [hsub, sum_powerset_pow_card]; norm_num
/-- Harsanyi dividend $I^M(S) = (-2)^{|S|} \sum_{T \supseteq S} F(T)$ via Fourier coefficients. -/
theorem harsanyiDividend_eq_coalitionFourier {n : ℕ} (v : Finset (Fin n) → ℝ)
    (S : Finset (Fin n)) : Coalition.harsanyiDividend v S =
      (-2 : ℝ) ^ S.card * ∑ T ∈ Finset.univ.filter (S ⊆ ·), coalitionFourier v T := by
  symm; refine Coalition.eq_harsanyiDividend_of_forall_sum_powerset
    (c := fun U ↦ (-2 : ℝ) ^ U.card * ∑ R ∈ Finset.univ.filter (U ⊆ ·), coalitionFourier v R)
    (fun M ↦ ?_) S
  simp_rw [Finset.mul_sum]; rw [sum_fubini_rel M.powerset Finset.univ (fun U R ↦ U ⊆ R)
    (fun U _ ↦ (-2 : ℝ) ^ U.card) (coalitionFourier v), ← sum_coalitionFourier_eq v M]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [neg_one_pow_card_inter_eq_sum_unanimityGame M R]; congr 1
  simp_rw [Coalition.unanimityGame_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext U; simp [and_comm]) fun _ _ ↦ rfl
/-- Alternating sign sum $\sum_{S \subseteq T \subseteq R} (-1)^{|T|}$ over $[S, R]$. -/
theorem sum_powerset_filter_subset_neg_one_pow {n : ℕ} {S R : Finset (Fin n)} (hSR : S ⊆ R) :
    ∑ T ∈ R.powerset.filter (S ⊆ ·), (-1 : ℝ) ^ T.card =
      if R = S then (-1 : ℝ) ^ S.card else 0 := by
  have hs : ∑ W ∈ (R \ S).powerset, (-1 : ℝ) ^ (S ∪ W).card =
      (-1 : ℝ) ^ S.card * ∑ W ∈ (R \ S).powerset, (-1 : ℝ) ^ W.card := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W hW ↦ ?_
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hW)), pow_add]
  rw [sum_powerset_filter_subset_union hSR, hs, sum_powerset_pow_card, add_neg_cancel]
  split_ifs with hRS
  · subst hRS; simp
  · rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr fun he ↦
      hRS (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp he) hSR))), mul_zero]
/-- Inverse formula $F(S) = (-1)^{|S|} \sum_{T \supseteq S} 2^{-|T|} I^M(T)$. -/
theorem coalitionFourier_eq_harsanyiDividend {n : ℕ} (v : Finset (Fin n) → ℝ)
    (S : Finset (Fin n)) : coalitionFourier v S = (-1 : ℝ) ^ S.card *
      ∑ T ∈ Finset.univ.filter (S ⊆ ·),
        ((2 : ℝ) ^ T.card)⁻¹ * Coalition.harsanyiDividend v T := by
  have hterm (T : Finset (Fin n)) : ((2 : ℝ) ^ T.card)⁻¹ * Coalition.harsanyiDividend v T =
      (-1 : ℝ) ^ T.card * ∑ R ∈ Finset.univ.filter (T ⊆ ·), coalitionFourier v R := by
    rw [harsanyiDividend_eq_coalitionFourier,
      show (-2 : ℝ) ^ T.card = (2 : ℝ) ^ T.card * (-1 : ℝ) ^ T.card by rw [← mul_pow]; norm_num,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  simp_rw [hterm]; rw [sum_filter_subset_swap]
  have heval : ∑ R ∈ Finset.univ.filter (S ⊆ ·),
      coalitionFourier v R * (∑ T ∈ R.powerset.filter (S ⊆ ·), (-1 : ℝ) ^ T.card) =
      ∑ R ∈ Finset.univ.filter (S ⊆ ·),
        if R = S then coalitionFourier v R * (-1 : ℝ) ^ S.card else 0 :=
    Finset.sum_congr rfl fun R hR ↦ by
      rw [sum_powerset_filter_subset_neg_one_pow (Finset.mem_filter.mp hR).2]; split_ifs <;> ring
  rw [heval, Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, le_rfl, and_self, ↓reduceIte]
  have hsign : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by rw [← mul_pow]; norm_num
  linear_combination -coalitionFourier v S * hsign
/-- Equivalence of Möbius degree at most $\ell$ and Boolean Fourier degree at most $\ell$. -/
theorem forall_harsanyiDividend_eq_zero_iff_coalitionFourier {n : ℕ} (v : Finset (Fin n) → ℝ)
    (ℓ : ℕ) : (∀ S : Finset (Fin n), ℓ < S.card → Coalition.harsanyiDividend v S = 0) ↔
    (∀ S : Finset (Fin n), ℓ < S.card → coalitionFourier v S = 0) := by
  refine ⟨fun hH S hS ↦ ?_, fun hF S hS ↦ ?_⟩
  · rw [coalitionFourier_eq_harsanyiDividend, Finset.sum_eq_zero fun T hT ↦ ?_, mul_zero]
    rw [hH T (hS.trans_le (Finset.card_le_card (Finset.mem_filter.mp hT).2)), mul_zero]
  · rw [harsanyiDividend_eq_coalitionFourier, Finset.sum_eq_zero fun T hT ↦ ?_, mul_zero]
    exact hF T (hS.trans_le (Finset.card_le_card (Finset.mem_filter.mp hT).2))

/-! ### 2. Fourier to Banzhaf Interaction Indices and Banzhaf Value -/
/-- Closed-form Banzhaf interaction index $I^{\mathrm{BII}}(S) = (-2)^{|S|} F(S)$. -/
theorem banzhafInteraction_eq_coalitionFourier {n : ℕ} (v : Finset (Fin n) → ℝ)
    (S : Finset (Fin n)) :
    Coalition.banzhafInteraction v S = (-2 : ℝ) ^ S.card * coalitionFourier v S := by
  rw [Coalition.banzhafInteraction_eq_sum_harsanyiDividend, coalitionFourier_eq_harsanyiDividend,
    ← mul_assoc, show (-2 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = (2 : ℝ) ^ S.card by
      rw [← mul_pow]; norm_num, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [div_eq_mul_inv, mul_assoc]
/-- Closed-form Banzhaf value $\mathrm{BV}(i) = -2 F(\{i\})$. -/
theorem banzhafValue_eq_coalitionFourier {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    Coalition.banzhafValue v i = -2 * coalitionFourier v {i} := by
  rw [← Coalition.banzhafInteraction_singleton, banzhafInteraction_eq_coalitionFourier,
    Finset.card_singleton, pow_one]

/-! ### 3. Fourier to Shapley Interaction Indices and Shapley Value -/
/-- Binomial sum expansion of `Coalition.shapleyInteraction` over $k = |T| - |S|$. -/
theorem shapleyInteraction_eq_binomial_sum {n : ℕ} (v : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    Coalition.shapleyInteraction v S = (-2 : ℝ) ^ S.card *
      ∑ R ∈ Finset.univ.filter (S ⊆ ·), coalitionFourier v R *
        ∑ k ∈ Finset.range (R.card - S.card + 1),
          ((-2 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) * ((R.card - S.card).choose k : ℝ) := by
  have hsub : (∑ T ∈ Finset.univ.filter (S ⊆ ·),
      Coalition.harsanyiDividend v T / ((T.card - S.card + 1 : ℕ) : ℝ)) =
      ∑ T ∈ Finset.univ.filter (S ⊆ ·), ((-2 : ℝ) ^ T.card / ((T.card - S.card + 1 : ℕ) : ℝ)) *
        ∑ R ∈ Finset.univ.filter (T ⊆ ·), coalitionFourier v R :=
    Finset.sum_congr rfl fun T _ ↦ by
      rw [harsanyiDividend_eq_coalitionFourier, mul_div_right_comm]
  rw [Coalition.shapleyInteraction_eq_sum_harsanyiDividend, hsub, sum_filter_subset_swap,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun R hR ↦ ?_
  rw [sum_powerset_filter_subset_card (Finset.mem_filter.mp hR).2
    (fun j ↦ (-2 : ℝ) ^ j / ((j - S.card + 1 : ℕ) : ℝ))]
  have hinner : ∑ k ∈ Finset.range (R.card - S.card + 1), ((R.card - S.card).choose k : ℝ) *
        ((-2 : ℝ) ^ (S.card + k) / ((S.card + k - S.card + 1 : ℕ) : ℝ)) =
      (-2 : ℝ) ^ S.card * ∑ k ∈ Finset.range (R.card - S.card + 1),
        ((-2 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) * ((R.card - S.card).choose k : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel_left, pow_add]; ring
  rw [hinner]; ring
/-- Binomial expansion of the interval integral $\int_0^t (1 + x)^m \, dx$. -/
theorem integral_one_add_pow_eq_sum (m : ℕ) (t : ℝ) : ∫ x in (0 : ℝ)..t, (1 + x) ^ m =
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
  have hbinom (x : ℝ) : (1 + x) ^ m = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * x ^ k := by
    rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hbinom]; rw [intervalIntegral.integral_finsetSum fun k _ ↦
    (intervalIntegral.intervalIntegrable_pow k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero, Nat.cast_add, Nat.cast_one]
/-- Closed-form evaluation of $\sum_{k=0}^m \binom{m}{k} \frac{(-2)^k}{k+1}$ via $\int_0^{-2}$. -/
theorem sum_choose_neg_two_pow_div_succ_eq_neg_half (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((-2 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) =
      -((1 : ℝ) / 2) * (((-1 : ℝ) ^ (m + 1) - 1) / ((m + 1 : ℕ) : ℝ)) := by
  have hint := integral_one_add_pow_eq_sum m (-2)
  have hcomp : ∫ x in (0 : ℝ)..(-2 : ℝ), (1 + x) ^ m =
      (((-1 : ℝ) ^ (m + 1) - 1) / ((m + 1 : ℕ) : ℝ)) := by
    rw [intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ m) 1, integral_pow]
    norm_num [Nat.cast_add, Nat.cast_one]
  have hrhs : ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * ((-2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) = (-2 : ℝ) *
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((-2 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ]; ring
  rw [hcomp, hrhs] at hint; linarith
/-- Parity-split evaluation of $\sum_{k=0}^m \binom{m}{k} \frac{(-2)^k}{k+1}$. -/
theorem sum_choose_neg_two_pow_div_succ (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((-2 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) =
      if Even m then 1 / ((m + 1 : ℕ) : ℝ) else 0 := by
  rw [sum_choose_neg_two_pow_div_succ_eq_neg_half]; split_ifs with hm
  · rw [(hm.add_one).neg_one_pow]; ring
  · rw [((Nat.not_even_iff_odd.mp hm).add_one).neg_one_pow]; ring
private lemma even_sub_iff_neg_one_pow_eq {a b : ℕ} (hab : b ≤ a) :
    Even (a - b) ↔ (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have ha : a = a - b + b := (Nat.sub_add_cancel hab).symm
  refine ⟨fun he ↦ ?_, fun hp ↦ ?_⟩
  · conv_lhs => rw [ha, pow_add, he.neg_one_pow, one_mul]
  · by_contra hne; have hpow : (-1 : ℝ) ^ a = -((-1 : ℝ) ^ b) := by
      conv_lhs => rw [ha, pow_add, (Nat.not_even_iff_odd.mp hne).neg_one_pow, neg_one_mul]
    exact pow_ne_zero b (by norm_num : (-1 : ℝ) ≠ 0) (by linarith)
/-- Parity-filtered Fourier formula for `Coalition.shapleyInteraction`. -/
theorem shapleyInteraction_eq_coalitionFourier {n : ℕ} (v : Finset (Fin n) → ℝ)
    (S : Finset (Fin n)) : Coalition.shapleyInteraction v S = (-2 : ℝ) ^ S.card *
    ∑ R ∈ Finset.univ.filter (fun R ↦ S ⊆ R ∧ (-1 : ℝ) ^ R.card = (-1 : ℝ) ^ S.card),
      coalitionFourier v R / ((R.card - S.card + 1 : ℕ) : ℝ) := by
  rw [shapleyInteraction_eq_binomial_sum]; congr 1; simp_rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun R _ ↦ ?_; by_cases hSR : S ⊆ R
  · have hcomm : ∑ k ∈ Finset.range (R.card - S.card + 1),
        ((-2 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) * ((R.card - S.card).choose k : ℝ) =
        ∑ k ∈ Finset.range (R.card - S.card + 1),
          ((R.card - S.card).choose k : ℝ) * ((-2 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [hSR, ↓reduceIte, true_and, hcomm, sum_choose_neg_two_pow_div_succ,
      even_sub_iff_neg_one_pow_eq (Finset.card_le_card hSR)]; split_ifs <;> ring
  · simp [hSR]
/-- Closed-form Shapley value $\mathrm{SV}(i) = -2 \sum_{R \ni i,\, |R|\text{ odd}} F(R)/|R|$. -/
theorem shapleyValue_eq_coalitionFourier {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    Coalition.shapleyValue v i = -2 * ∑ R ∈ Finset.univ.filter (fun R ↦ i ∈ R ∧ Odd R.card),
      coalitionFourier v R / (R.card : ℝ) := by
  rw [← Coalition.shapleyInteraction_singleton, shapleyInteraction_eq_coalitionFourier,
    Finset.card_singleton, pow_one]; congr 1
  have hfilt : Finset.univ.filter
      (fun R : Finset (Fin n) ↦ ({i} : Finset (Fin n)) ⊆ R ∧ (-1 : ℝ) ^ R.card = (-1 : ℝ) ^ 1) =
      Finset.univ.filter (fun R : Finset (Fin n) ↦ i ∈ R ∧ Odd R.card) := by
    ext R; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_subset_iff,
      pow_one]; refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.neg_one_pow⟩
    by_contra hno; rw [(Nat.not_odd_iff_even.mp hno).neg_one_pow] at h; norm_num at h
  rw [hfilt]; exact Finset.sum_congr rfl fun R hR ↦ by
    rw [Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨i, (Finset.mem_filter.mp hR).2.1⟩)]
/-- On `Fin 2` with `v := Coalition.unanimityGame {0}`, `shapleyValue v 0 = 1` whereas the
unscaled odd-coalition Fourier sum equals `-1 / 2 ≠ 1`. -/
theorem table1_unscaled_shapleyValue_counterexample :
    let v : Finset (Fin 2) → ℝ := Coalition.unanimityGame {0}
    let unscaledSum : ℝ :=
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 2) ↦ (0 : Fin 2) ∈ S ∧ Odd S.card),
        coalitionFourier v S / (S.card : ℝ)
    Coalition.shapleyValue v 0 = 1 ∧
      unscaledSum = -1 / 2 ∧ unscaledSum ≠ Coalition.shapleyValue v 0 := by
  intro v unscaledSum
  have hsv : Coalition.shapleyValue v 0 = 1 := by simp [v, Coalition.shapleyValue_unanimityGame]
  have hsc := shapleyValue_eq_coalitionFourier v 0
  exact ⟨hsv, by linarith, by linarith⟩
/-- On `Fin 2` with `v := Coalition.unanimityGame Finset.univ` and `S := {0}`,
`shapleyInteraction v S = 1 / 2`, while summing `harsanyiDividend v S / (|T| - |S| + 1)` is `0`. -/
theorem shapleyInteraction_const_dividend_counterexample :
    let v : Finset (Fin 2) → ℝ := Coalition.unanimityGame Finset.univ
    let S : Finset (Fin 2) := {0}
    let constNumSum : ℝ := ∑ T ∈ Finset.univ.filter (S ⊆ ·),
      Coalition.harsanyiDividend v S / ((T.card - S.card + 1 : ℕ) : ℝ)
    Coalition.shapleyInteraction v S = 1 / 2 ∧
      constNumSum = 0 ∧ constNumSum ≠ Coalition.shapleyInteraction v S := by
  intro v S constNumSum
  have hsii : Coalition.shapleyInteraction v S = 1 / 2 := by
    rw [Coalition.shapleyInteraction_unanimityGame]; simp [S]
  have hne : S ≠ Finset.univ := fun h ↦ by
    have := congrArg Finset.card h; simp [S] at this
  have hd0 : Coalition.harsanyiDividend v S = 0 := by
    rw [Coalition.harsanyiDividend_unanimityGame]; simp [hne]
  have hc0 : constNumSum = 0 := Finset.sum_eq_zero fun _ _ ↦ by rw [hd0, zero_div]
  exact ⟨hsii, hc0, by linarith⟩

/-! ### 4. Fourier to Faith-Banzhaf Interaction Indices -/
/-- Degree-$\ell$ coalition polynomial $g(S) = \sum_{T \subseteq S,\, |T| \le \ell} c(T)$. -/
noncomputable def faithBanzhafApprox {n : ℕ} (c : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (S : Finset (Fin n)) : ℝ := ∑ T ∈ S.powerset.filter (fun T ↦ T.card ≤ ℓ), c T
lemma faithBanzhafApprox_def {n : ℕ} (c : Finset (Fin n) → ℝ) (ℓ : ℕ) (S : Finset (Fin n)) :
    faithBanzhafApprox c ℓ S = ∑ T ∈ S.powerset.filter (fun T ↦ T.card ≤ ℓ), c T := rfl
/-- Least-squares regression objective for degree-$\ell$ Faith-Banzhaf interaction indices. -/
noncomputable def faithBanzhafObjective {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (c : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (v S - ∑ T ∈ S.powerset.filter (fun T ↦ T.card ≤ ℓ), c T) ^ 2
lemma faithBanzhafObjective_def {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (c : Finset (Fin n) → ℝ) : faithBanzhafObjective v ℓ c =
    ∑ S : Finset (Fin n), (v S - ∑ T ∈ S.powerset.filter (fun T ↦ T.card ≤ ℓ), c T) ^ 2 := rfl
/-- Degree-$\ell$ Faith-Banzhaf interaction index via Boolean Fourier coefficients. -/
noncomputable def faithBanzhafInteraction {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  (-2 : ℝ) ^ S.card * ∑ T ∈ Finset.univ.filter (fun T ↦ S ⊆ T ∧ T.card ≤ ℓ), coalitionFourier v T
lemma faithBanzhafInteraction_def {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (S : Finset (Fin n)) : faithBanzhafInteraction v ℓ S = (-2 : ℝ) ^ S.card *
    ∑ T ∈ Finset.univ.filter (fun T ↦ S ⊆ T ∧ T.card ≤ ℓ), coalitionFourier v T := rfl
/-- Above degree $\ell$, `faithBanzhafInteraction v ℓ S` vanishes. -/
theorem faithBanzhafInteraction_eq_zero_of_lt {n : ℕ} (v : Finset (Fin n) → ℝ) {ℓ : ℕ}
    {S : Finset (Fin n)} (hS : ℓ < S.card) : faithBanzhafInteraction v ℓ S = 0 := by
  rw [faithBanzhafInteraction_def, Finset.sum_eq_zero fun T hT ↦ ?_, mul_zero]
  rcases Finset.mem_filter.mp hT with ⟨_, hST, hTℓ⟩
  exact absurd (hS.trans_le (Finset.card_le_card hST)) (not_lt.mpr hTℓ)
/-- Parseval decomposition of $\sum_S (v(S) - g(S))^2$ for $g$ of Fourier degree $\le \ell$. -/
theorem sum_sq_sub_eq_two_pow_mul_degree_split {n : ℕ} (v g : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (hg : ∀ S : Finset (Fin n), ℓ < S.card → coalitionFourier g S = 0) :
    ∑ S : Finset (Fin n), (v S - g S) ^ 2 = (2 : ℝ) ^ n *
      ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ ℓ),
          (coalitionFourier v S - coalitionFourier g S) ^ 2) +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ℓ < S.card),
          (coalitionFourier v S) ^ 2) := by
  rw [sum_sq_sub_eq_two_pow_mul_sum_coalitionFourier_sq]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin n))))
    (p := fun S : Finset (Fin n) ↦ S.card ≤ ℓ)]; congr 1; simp_rw [not_le]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [hg S (Finset.mem_filter.mp hS).2, sub_zero]
/-- On `Fin 2` with `v = 1` and `g = 0`, $\sum_S (v(S) - g(S))^2 = 4 \ne 1 = \sum_S (F - G)^2$. -/
theorem parseval_unscaled_coalition_counterexample :
    let v : Finset (Fin 2) → ℝ := fun _ ↦ 1
    let g : Finset (Fin 2) → ℝ := 0
    ∑ S : Finset (Fin 2), (v S - g S) ^ 2 = 4 ∧
      ∑ S : Finset (Fin 2), (coalitionFourier v S - coalitionFourier g S) ^ 2 = 1 ∧
      ∑ S : Finset (Fin 2), (v S - g S) ^ 2 ≠
        ∑ S : Finset (Fin 2), (coalitionFourier v S - coalitionFourier g S) ^ 2 := by
  intro v g; have hlhs : ∑ S : Finset (Fin 2), (v S - g S) ^ 2 = 4 := by
    simp only [v, g, Pi.zero_apply, sub_zero, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]; norm_num
  have hpa := sum_sq_sub_eq_two_pow_mul_sum_coalitionFourier_sq v g
  exact ⟨hlhs, by linarith, by linarith⟩
private lemma harsanyiDividend_faithBanzhafApprox {n : ℕ} (c : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (S : Finset (Fin n)) : Coalition.harsanyiDividend (faithBanzhafApprox c ℓ) S =
    if S.card ≤ ℓ then c S else 0 := by
  symm; refine Coalition.eq_harsanyiDividend_of_forall_sum_powerset
    (c := fun U ↦ if U.card ≤ ℓ then c U else 0) (fun R ↦ ?_) S
  rw [← Finset.sum_filter, faithBanzhafApprox_def]
private lemma coalitionFourier_faithBanzhafApprox_of_gt {n : ℕ} (c : Finset (Fin n) → ℝ)
    (ℓ : ℕ) {S : Finset (Fin n)} (hS : ℓ < S.card) :
    coalitionFourier (faithBanzhafApprox c ℓ) S = 0 :=
  (forall_harsanyiDividend_eq_zero_iff_coalitionFourier (faithBanzhafApprox c ℓ) ℓ).mp
    (fun T hT ↦ by rw [harsanyiDividend_faithBanzhafApprox]; simp [not_le.mpr hT]) S hS
private lemma coalitionFourier_faithBanzhafApprox_min {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (S : Finset (Fin n)) :
    coalitionFourier (faithBanzhafApprox (faithBanzhafInteraction v ℓ) ℓ) S =
      if S.card ≤ ℓ then coalitionFourier v S else 0 := by
  let vtrunc (U : Finset (Fin n)) : ℝ := surrogateFun (lowDegreeFreqs n ℓ)
    (spexFourier (maskValueFun v)) ((maskCoalitionEquiv n).symm U)
  have hvF (T : Finset (Fin n)) :
      coalitionFourier vtrunc T = if T.card ≤ ℓ then coalitionFourier v T else 0 := by
    have hmv : maskValueFun vtrunc =
        surrogateFun (lowDegreeFreqs n ℓ) (spexFourier (maskValueFun v)) := by
      ext m; simp [maskValueFun_def, vtrunc]
    rw [coalitionFourier_def, hmv, spexFourier_surrogateFun]; simp [coalitionFourier_def]
  have hvD (U : Finset (Fin n)) : Coalition.harsanyiDividend vtrunc U =
      Coalition.harsanyiDividend (faithBanzhafApprox (faithBanzhafInteraction v ℓ) ℓ) U := by
    rw [harsanyiDividend_eq_coalitionFourier, harsanyiDividend_faithBanzhafApprox]
    simp_rw [hvF]; split_ifs with hU
    · rw [faithBanzhafInteraction_def, ← Finset.sum_filter]
      exact congrArg _ (Finset.sum_congr (by ext T; simp [and_comm]) fun _ _ ↦ rfl)
    · exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun T hT ↦ ite_eq_right_iff.mpr fun hTℓ ↦
        absurd ((Finset.card_le_card (Finset.mem_filter.mp hT).2).trans hTℓ) hU)
  have heq : faithBanzhafApprox (faithBanzhafInteraction v ℓ) ℓ = vtrunc := by
    ext R; rw [← Coalition.sum_harsanyiDividend_powerset vtrunc R,
      ← Coalition.sum_harsanyiDividend_powerset
        (faithBanzhafApprox (faithBanzhafInteraction v ℓ) ℓ) R]
    exact Finset.sum_congr rfl fun U _ ↦ (hvD U).symm
  rw [heq, hvF]
private lemma sum_sq_faithBanzhafApprox_min {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ ℓ),
      (coalitionFourier v S -
        coalitionFourier (faithBanzhafApprox (faithBanzhafInteraction v ℓ) ℓ) S) ^ 2 = 0 :=
  Finset.sum_eq_zero fun S hS ↦ by
    rw [coalitionFourier_faithBanzhafApprox_min]; simp [(Finset.mem_filter.mp hS).2]
/-- Spectral decomposition of `faithBanzhafObjective v ℓ c` into low- and high-degree energy. -/
theorem faithBanzhafObjective_eq_fourier {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (c : Finset (Fin n) → ℝ) : faithBanzhafObjective v ℓ c = (2 : ℝ) ^ n *
    ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ ℓ),
        (coalitionFourier v S - coalitionFourier (faithBanzhafApprox c ℓ) S) ^ 2) +
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ℓ < S.card),
        (coalitionFourier v S) ^ 2) :=
  sum_sq_sub_eq_two_pow_mul_degree_split v (faithBanzhafApprox c ℓ) ℓ
    fun _ hS ↦ coalitionFourier_faithBanzhafApprox_of_gt c ℓ hS
/-- Global optimality of `faithBanzhafInteraction v ℓ` for `faithBanzhafObjective v ℓ`. -/
theorem faithBanzhafObjective_faithBanzhafInteraction_le {n : ℕ} (v : Finset (Fin n) → ℝ)
    (ℓ : ℕ) (c : Finset (Fin n) → ℝ) :
    faithBanzhafObjective v ℓ (faithBanzhafInteraction v ℓ) ≤ faithBanzhafObjective v ℓ c := by
  rw [faithBanzhafObjective_eq_fourier, faithBanzhafObjective_eq_fourier,
    sum_sq_faithBanzhafApprox_min, zero_add]
  have hnn : 0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ ℓ),
      (coalitionFourier v S - coalitionFourier (faithBanzhafApprox c ℓ) S) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
/-- Uniqueness of `faithBanzhafInteraction v ℓ` on coalitions of size at most $\ell$. -/
theorem faithBanzhafObjective_eq_min_iff {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (c : Finset (Fin n) → ℝ) :
    faithBanzhafObjective v ℓ c = faithBanzhafObjective v ℓ (faithBanzhafInteraction v ℓ) ↔
      ∀ S : Finset (Fin n), S.card ≤ ℓ → c S = faithBanzhafInteraction v ℓ S := by
  refine ⟨fun hEq S hS ↦ ?_, fun hEq ↦ ?_⟩
  · rw [faithBanzhafObjective_eq_fourier, faithBanzhafObjective_eq_fourier,
      sum_sq_faithBanzhafApprox_min, zero_add] at hEq
    have hlow_zero : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card ≤ ℓ),
        (coalitionFourier v T - coalitionFourier (faithBanzhafApprox c ℓ) T) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith : (2 : ℝ) ^ n * _ = 0)).resolve_left (by positivity)
    have hcf : coalitionFourier (faithBanzhafApprox c ℓ) =
        coalitionFourier (faithBanzhafApprox (faithBanzhafInteraction v ℓ) ℓ) := by
      ext T; rw [coalitionFourier_faithBanzhafApprox_min]; split_ifs with hT
      · have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hlow_zero T
          (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)
        exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
      · exact coalitionFourier_faithBanzhafApprox_of_gt c ℓ (not_le.mp hT)
    have hd : Coalition.harsanyiDividend (faithBanzhafApprox c ℓ) S =
        Coalition.harsanyiDividend (faithBanzhafApprox (faithBanzhafInteraction v ℓ) ℓ) S := by
      simp only [harsanyiDividend_eq_coalitionFourier, hcf]
    simpa only [harsanyiDividend_faithBanzhafApprox, hS, ↓reduceIte] using hd
  · simp only [faithBanzhafObjective_def]; refine Finset.sum_congr rfl fun S _ ↦ ?_; congr 2
    exact Finset.sum_congr rfl fun T hT ↦ hEq T (Finset.mem_filter.mp hT).2
/-- When $n \le \ell$, `faithBanzhafInteraction v ℓ S = Coalition.harsanyiDividend v S`. -/
theorem faithBanzhafInteraction_of_ge_card {n ℓ : ℕ} (v : Finset (Fin n) → ℝ) (hℓ : n ≤ ℓ)
    (S : Finset (Fin n)) : faithBanzhafInteraction v ℓ S = Coalition.harsanyiDividend v S := by
  rw [faithBanzhafInteraction_def, harsanyiDividend_eq_coalitionFourier]; congr 1
  refine Finset.sum_congr (by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    exact fun _ ↦ (Finset.card_le_univ T).trans (by simpa using hℓ)) fun _ _ ↦ rfl
/-- At $\ell = 1$ and singleton $\{i\}$, `faithBanzhafInteraction v 1 {i} = banzhafValue v i`. -/
theorem faithBanzhafInteraction_one_singleton {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    faithBanzhafInteraction v 1 {i} = Coalition.banzhafValue v i := by
  rw [faithBanzhafInteraction_def, banzhafValue_eq_coalitionFourier, Finset.card_singleton,
    pow_one]; congr 1
  have hfilt : Finset.univ.filter (fun T : Finset (Fin n) ↦ ({i} : Finset (Fin n)) ⊆ T ∧
      T.card ≤ 1) = {{i}} := by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hsub, hle⟩ ↦ (Finset.eq_of_subset_of_card_le hsub (by simpa using hle)).symm,
      fun h ↦ by subst h; simp⟩
  rw [hfilt, Finset.sum_singleton]

/-! ### 5. Fourier to Faith-Shapley Interaction Indices -/
/-- Degree-$\ell$ Faith-Shapley interaction index $I^{\mathrm{FSII}}(S, \ell)$ via dividends
(supported on coalitions $|S| \le \ell$). -/
noncomputable def faithShapleyInteraction {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  if S.card ≤ ℓ then
    Coalition.harsanyiDividend v S +
      (-1 : ℝ) ^ (ℓ - S.card) * ((S.card : ℝ) / ((ℓ + S.card : ℕ) : ℝ)) * (ℓ.choose S.card : ℝ) *
        ∑ T ∈ Finset.univ.filter (fun T ↦ S ⊂ T ∧ ℓ < T.card),
          (((T.card - 1).choose ℓ : ℝ) / ((T.card + ℓ - 1).choose (ℓ + S.card) : ℝ)) *
            Coalition.harsanyiDividend v T
  else 0
lemma faithShapleyInteraction_def {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (S : Finset (Fin n)) : faithShapleyInteraction v ℓ S =
    if S.card ≤ ℓ then
      Coalition.harsanyiDividend v S +
        (-1 : ℝ) ^ (ℓ - S.card) * ((S.card : ℝ) / ((ℓ + S.card : ℕ) : ℝ)) *
          (ℓ.choose S.card : ℝ) *
          ∑ T ∈ Finset.univ.filter (fun T ↦ S ⊂ T ∧ ℓ < T.card),
            (((T.card - 1).choose ℓ : ℝ) / ((T.card + ℓ - 1).choose (ℓ + S.card) : ℝ)) *
              Coalition.harsanyiDividend v T
    else 0 := rfl
/-- Above degree $\ell$, `faithShapleyInteraction v ℓ S` vanishes. -/
theorem faithShapleyInteraction_eq_zero_of_lt {n : ℕ} (v : Finset (Fin n) → ℝ) {ℓ : ℕ}
    {S : Finset (Fin n)} (hS : ℓ < S.card) : faithShapleyInteraction v ℓ S = 0 := by
  rw [faithShapleyInteraction_def]; simp [not_le.mpr hS]
/-- Positivity of $\binom{|T| + \ell - 1}{\ell + |S|}$ whenever $|S| \le \ell < |T|$. -/
theorem faithShapley_choose_pos {n ℓ : ℕ} {S T : Finset (Fin n)} (hS : S.card ≤ ℓ)
    (hT : ℓ < T.card) : 0 < (T.card + ℓ - 1).choose (ℓ + S.card) := Nat.choose_pos (by omega)
/-- Intermediate substitution of Fourier dividends into `faithShapleyInteraction` when
$|S| \le \ell$. -/
theorem faithShapleyInteraction_eq_coalitionFourier_interm {n : ℕ} (v : Finset (Fin n) → ℝ)
    {ℓ : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ ℓ) : faithShapleyInteraction v ℓ S =
    (-2 : ℝ) ^ S.card * (∑ T ∈ Finset.univ.filter (S ⊆ ·), coalitionFourier v T) +
      (-1 : ℝ) ^ (ℓ - S.card) * ((S.card : ℝ) / ((ℓ + S.card : ℕ) : ℝ)) * (ℓ.choose S.card : ℝ) *
        ∑ T ∈ Finset.univ.filter (fun T ↦ S ⊂ T ∧ ℓ < T.card),
          (((T.card - 1).choose ℓ : ℝ) / ((T.card + ℓ - 1).choose (ℓ + S.card) : ℝ)) *
            (-2 : ℝ) ^ T.card * ∑ R ∈ Finset.univ.filter (T ⊆ ·), coalitionFourier v R := by
  rw [faithShapleyInteraction_def, ite_eq_left_iff.mpr fun h ↦ absurd hS h,
    harsanyiDividend_eq_coalitionFourier]; congr 2
  exact Finset.sum_congr rfl fun T _ ↦ by rw [harsanyiDividend_eq_coalitionFourier, mul_assoc]
/-- Closed-form Fourier expansion of `faithShapleyInteraction v ℓ S` for $|S| \le \ell$. -/
theorem faithShapleyInteraction_eq_coalitionFourier {n : ℕ} (v : Finset (Fin n) → ℝ) {ℓ : ℕ}
    {S : Finset (Fin n)} (hS : S.card ≤ ℓ) : faithShapleyInteraction v ℓ S =
    (-2 : ℝ) ^ S.card * (∑ T ∈ Finset.univ.filter (S ⊆ ·), coalitionFourier v T) +
      (-1 : ℝ) ^ (ℓ - S.card) * ((S.card : ℝ) / ((ℓ + S.card : ℕ) : ℝ)) * (ℓ.choose S.card : ℝ) *
        ∑ R ∈ Finset.univ.filter (fun R ↦ S ⊂ R ∧ ℓ < R.card), coalitionFourier v R *
          ∑ T ∈ R.powerset.filter (fun T ↦ S ⊂ T ∧ ℓ < T.card),
            (((T.card - 1).choose ℓ : ℝ) / ((T.card + ℓ - 1).choose (ℓ + S.card) : ℝ)) *
              (-2 : ℝ) ^ T.card := by
  rw [faithShapleyInteraction_eq_coalitionFourier_interm v hS]; congr 2
  exact sum_filter_fubini (fun T ↦ S ⊂ T ∧ ℓ < T.card) (fun R ↦ S ⊂ R ∧ ℓ < R.card)
    (fun _ _ ⟨h1, h2⟩ hTR ↦ ⟨ssubset_of_ssubset_of_subset h1 hTR,
      h2.trans_le (Finset.card_le_card hTR)⟩)
    (fun T ↦ (((T.card - 1).choose ℓ : ℝ) / ((T.card + ℓ - 1).choose (ℓ + S.card) : ℝ)) *
      (-2 : ℝ) ^ T.card) (coalitionFourier v)
/-- When $n \le \ell$, `faithShapleyInteraction v ℓ S = Coalition.harsanyiDividend v S`. -/
theorem faithShapleyInteraction_of_ge_card {n ℓ : ℕ} (v : Finset (Fin n) → ℝ) (hℓ : n ≤ ℓ)
    (S : Finset (Fin n)) : faithShapleyInteraction v ℓ S = Coalition.harsanyiDividend v S := by
  have hS : S.card ≤ ℓ := (Finset.card_le_univ S).trans (by simpa using hℓ)
  rw [faithShapleyInteraction_def, ite_eq_left_iff.mpr fun h ↦ absurd hS h]
  have hempty : Finset.univ.filter (fun T : Finset (Fin n) ↦ S ⊂ T ∧ ℓ < T.card) = ∅ := by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; exact fun ⟨_, hT⟩ ↦
      absurd ((Finset.card_le_univ T).trans (by simpa using hℓ)) (not_le.mpr hT)
  rw [hempty, Finset.sum_empty, mul_zero, add_zero]
private lemma choose_two_mul_two : ∀ m : ℕ, m.choose 2 * 2 = m * (m - 1)
  | 0 | 1 => rfl
  | d + 1 + 1 => by
    have ih := choose_two_mul_two (d + 1)
    simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right,
      Nat.add_sub_cancel] at ih ⊢
    linarith [ih, show (d + 1 + 1) * (d + 1) = (d + 1) * d + 2 * d + 2 by ring]
/-- At $\ell = 1$ and singleton $\{i\}$, `faithShapleyInteraction v 1 {i} = shapleyValue v i`. -/
theorem faithShapleyInteraction_one_singleton {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    faithShapleyInteraction v 1 {i} = Coalition.shapleyValue v i := by
  rw [faithShapleyInteraction_def, Coalition.shapleyValue_eq_sum_harsanyiDividend,
    Finset.card_singleton, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
    show (-1 : ℝ) ^ (1 - 1) * (((1 : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ)) *
      ((1 : ℕ).choose 1 : ℝ) = (1 / 2 : ℝ) by norm_num, Finset.mul_sum]
  have hterm : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ ({i} : Finset (Fin n)) ⊂ T ∧
      1 < T.card), (1 / 2 : ℝ) * ((((T.card - 1).choose 1 : ℝ) /
        ((T.card + 1 - 1).choose (1 + 1) : ℝ)) * Coalition.harsanyiDividend v T) =
        Coalition.harsanyiDividend v T / (T.card : ℝ) := fun T hT ↦ by
    have hm : 2 ≤ T.card := (Finset.mem_filter.mp hT).2.2
    rw [Nat.choose_one_right, Nat.add_sub_cancel]
    have hcc : ((T.card.choose (1 + 1) : ℕ) : ℝ) * 2 =
        (T.card : ℝ) * ((T.card - 1 : ℕ) : ℝ) := by exact_mod_cast choose_two_mul_two T.card
    have hm_ne : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hch_ne : ((T.card.choose (1 + 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
    field_simp [hm_ne, hch_ne]; linear_combination -Coalition.harsanyiDividend v T * hcc
  have hpart : Finset.univ.filter (fun T : Finset (Fin n) ↦ i ∈ T) = insert ({i} : Finset (Fin n))
      (Finset.univ.filter (fun T : Finset (Fin n) ↦ ({i} : Finset (Fin n)) ⊂ T ∧
        1 < T.card)) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    refine ⟨fun hi ↦ (eq_or_ne T {i}).imp id fun hne ↦ ?_, ?_⟩
    · have hss := ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr hi) hne.symm
      exact ⟨hss, by simpa using Finset.card_lt_card hss⟩
    · rintro (rfl | ⟨hss, _⟩); · exact Finset.mem_singleton_self i
      · exact Finset.singleton_subset_iff.mp hss.subset
  rw [Finset.sum_congr rfl hterm, hpart, Finset.sum_insert (by simp)]; simp

/-! ### 6. Fourier to Shapley-Taylor Interaction Indices -/
/-- Degree-$\ell$ Shapley-Taylor interaction index $I^{\mathrm{STII}}(S, \ell)$. -/
noncomputable def shapleyTaylorInteraction {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  if S.card < ℓ then Coalition.harsanyiDividend v S
  else if S.card = ℓ then
    ∑ T ∈ Finset.univ.filter (S ⊆ ·), ((T.card.choose ℓ : ℝ))⁻¹ * Coalition.harsanyiDividend v T
  else 0
lemma shapleyTaylorInteraction_def {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (S : Finset (Fin n)) : shapleyTaylorInteraction v ℓ S =
    if S.card < ℓ then Coalition.harsanyiDividend v S
    else if S.card = ℓ then
      ∑ T ∈ Finset.univ.filter (S ⊆ ·),
        ((T.card.choose ℓ : ℝ))⁻¹ * Coalition.harsanyiDividend v T
    else 0 := rfl
/-- Below degree $\ell$, `shapleyTaylorInteraction v ℓ S` equals the Fourier dividend sum. -/
theorem shapleyTaylorInteraction_of_card_lt {n : ℕ} (v : Finset (Fin n) → ℝ) {ℓ : ℕ}
    {S : Finset (Fin n)} (hS : S.card < ℓ) : shapleyTaylorInteraction v ℓ S =
    (-2 : ℝ) ^ S.card * ∑ T ∈ Finset.univ.filter (S ⊆ ·), coalitionFourier v T := by
  rw [shapleyTaylorInteraction_def]
  simp only [hS, ↓reduceIte, harsanyiDividend_eq_coalitionFourier]
/-- Above degree $\ell$, `shapleyTaylorInteraction v ℓ S` vanishes. -/
theorem shapleyTaylorInteraction_of_card_gt {n : ℕ} (v : Finset (Fin n) → ℝ) {ℓ : ℕ}
    {S : Finset (Fin n)} (hS : ℓ < S.card) : shapleyTaylorInteraction v ℓ S = 0 := by
  rw [shapleyTaylorInteraction_def]; simp [not_lt.mpr hS.le, hS.ne']
/-- Top-degree intermediate substitution of Fourier dividends into `shapleyTaylorInteraction`. -/
theorem shapleyTaylorInteraction_of_card_eq_interm {n : ℕ} (v : Finset (Fin n) → ℝ) {ℓ : ℕ}
    {S : Finset (Fin n)} (hS : S.card = ℓ) : shapleyTaylorInteraction v ℓ S =
    ∑ T ∈ Finset.univ.filter (S ⊆ ·), (((T.card.choose ℓ : ℝ))⁻¹ * (-2 : ℝ) ^ T.card) *
      ∑ R ∈ Finset.univ.filter (T ⊆ ·), coalitionFourier v R := by
  rw [shapleyTaylorInteraction_def]; simp only [hS, lt_irrefl, ↓reduceIte]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [harsanyiDividend_eq_coalitionFourier, mul_assoc]
/-- At $|S| = \ell$, `shapleyTaylorInteraction v ℓ S` expands in Boolean Fourier modes. -/
theorem shapleyTaylorInteraction_of_card_eq {n : ℕ} (v : Finset (Fin n) → ℝ) {ℓ : ℕ}
    {S : Finset (Fin n)} (hS : S.card = ℓ) : shapleyTaylorInteraction v ℓ S =
    ∑ T ∈ Finset.univ.filter (S ⊆ ·), coalitionFourier v T *
      ∑ k ∈ Finset.Icc ℓ T.card,
        ((k.choose ℓ : ℝ))⁻¹ * (-2 : ℝ) ^ k * ((T.card - ℓ).choose (k - ℓ) : ℝ) := by
  rw [shapleyTaylorInteraction_of_card_eq_interm v hS, sum_filter_subset_swap]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
  have hℓT : ℓ ≤ T.card := hS ▸ Finset.card_le_card hST
  rw [sum_powerset_filter_subset_card hST (fun k ↦ ((k.choose ℓ : ℝ))⁻¹ * (-2 : ℝ) ^ k), hS]
  congr 1; refine Finset.sum_nbij (fun j ↦ ℓ + j) ?_ ?_ ?_ fun j _ ↦ ?_
  · intro j hj; have hjle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_right ℓ j, by omega⟩
  · intro j₁ _ j₂ _ hEq; dsimp only at hEq; omega
  · intro k hk; rcases Finset.mem_Icc.mp (Finset.mem_coe.mp hk) with ⟨hℓk, hkT⟩
    exact ⟨k - ℓ, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
  · rw [Nat.add_sub_cancel_left]; ring
/-- Unified piecewise Fourier representation of `shapleyTaylorInteraction v ℓ S`. -/
theorem shapleyTaylorInteraction_eq_coalitionFourier {n : ℕ} (v : Finset (Fin n) → ℝ) (ℓ : ℕ)
    (S : Finset (Fin n)) : shapleyTaylorInteraction v ℓ S =
    if S.card < ℓ then (-2 : ℝ) ^ S.card * ∑ T ∈ Finset.univ.filter (S ⊆ ·), coalitionFourier v T
    else if S.card = ℓ then
      ∑ T ∈ Finset.univ.filter (S ⊆ ·), coalitionFourier v T * ∑ k ∈ Finset.Icc ℓ T.card,
        ((k.choose ℓ : ℝ))⁻¹ * (-2 : ℝ) ^ k * ((T.card - ℓ).choose (k - ℓ) : ℝ)
    else 0 := by
  split_ifs with hlt heq
  · exact shapleyTaylorInteraction_of_card_lt v hlt
  · exact shapleyTaylorInteraction_of_card_eq v heq
  · exact shapleyTaylorInteraction_of_card_gt v (by omega)
/-- At $\ell = 1$ and singleton $\{i\}$, `shapleyTaylorInteraction v 1 {i} = shapleyValue v i`. -/
theorem shapleyTaylorInteraction_one_singleton {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    shapleyTaylorInteraction v 1 {i} = Coalition.shapleyValue v i := by
  rw [shapleyTaylorInteraction_def, Finset.card_singleton,
    Coalition.shapleyValue_eq_sum_harsanyiDividend]; simp only [lt_irrefl, ↓reduceIte]
  have hfilt : Finset.univ.filter (fun T : Finset (Fin n) ↦ ({i} : Finset (Fin n)) ⊆ T) =
      Finset.univ.filter (i ∈ ·) := by ext T; simp [Finset.singleton_subset_iff]
  rw [hfilt]; exact Finset.sum_congr rfl fun T _ ↦ by rw [Nat.choose_one_right, div_eq_inv_mul]
/-- Efficiency of Shapley-Taylor interaction indices for $\ell \ge 1$. -/
theorem sum_shapleyTaylorInteraction {n ℓ : ℕ} (v : Finset (Fin n) → ℝ) (hℓ : 1 ≤ ℓ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty ∧ S.card ≤ ℓ),
      shapleyTaylorInteraction v ℓ S = v Finset.univ - v ∅ := by
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun S : Finset (Fin n) ↦ S.card < ℓ)]
  have hf1 : (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty ∧ S.card ≤ ℓ)).filter
      (fun S ↦ S.card < ℓ) = (Finset.univ.erase ∅).filter (fun S ↦ S.card < ℓ) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      ne_eq, ← Finset.nonempty_iff_ne_empty]
    exact ⟨fun ⟨⟨h, _⟩, hlt⟩ ↦ ⟨h, hlt⟩, fun ⟨h, hlt⟩ ↦ ⟨⟨h, hlt.le⟩, hlt⟩⟩
  have hf2 : (Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty ∧ S.card ≤ ℓ)).filter
      (fun S ↦ ¬S.card < ℓ) = Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = ℓ) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Finset.card_pos]; omega
  have hf3 : (Finset.univ.erase (∅ : Finset (Fin n))).filter (fun S ↦ ¬S.card < ℓ) =
      Finset.univ.filter (fun T : Finset (Fin n) ↦ ℓ ≤ T.card) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
      ne_eq, ← Finset.nonempty_iff_ne_empty]
    exact ⟨fun ⟨_, h⟩ ↦ not_lt.mp h, fun h ↦ ⟨Finset.card_pos.mp (hℓ.trans h), not_lt.mpr h⟩⟩
  have hlow : ∑ S ∈ (Finset.univ.erase ∅).filter (fun S : Finset (Fin n) ↦ S.card < ℓ),
      shapleyTaylorInteraction v ℓ S = ∑ S ∈ (Finset.univ.erase ∅).filter (fun S ↦ S.card < ℓ),
        Coalition.harsanyiDividend v S := Finset.sum_congr rfl fun S hS ↦ by
    rw [shapleyTaylorInteraction_def]; simp [(Finset.mem_filter.mp hS).2]
  have htop : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = ℓ),
      shapleyTaylorInteraction v ℓ S = ∑ T ∈ Finset.univ.filter (fun T ↦ ℓ ≤ T.card),
        Coalition.harsanyiDividend v T := by
    have hexp : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = ℓ),
        shapleyTaylorInteraction v ℓ S = ∑ S ∈ Finset.univ.filter (fun S ↦ S.card = ℓ),
          (1 : ℝ) * ∑ T ∈ Finset.univ.filter (S ⊆ ·),
            ((T.card.choose ℓ : ℝ))⁻¹ * Coalition.harsanyiDividend v T :=
      Finset.sum_congr rfl fun S hS ↦ by
        rw [one_mul, shapleyTaylorInteraction_def]; simp [(Finset.mem_filter.mp hS).2]
    rw [hexp, sum_filter_fubini (fun S ↦ S.card = ℓ) (fun T ↦ ℓ ≤ T.card)
      (fun _ _ heq hST ↦ heq ▸ Finset.card_le_card hST) (fun _ ↦ 1)
      (fun T ↦ ((T.card.choose ℓ : ℝ))⁻¹ * Coalition.harsanyiDividend v T)]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hp : T.powerset.filter (fun S ↦ S.card = ℓ) = T.powersetCard ℓ := by
      ext S; simp [Finset.mem_powersetCard]
    have hne : (T.card.choose ℓ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Finset.mem_filter.mp hT).2).ne'
    rw [hp, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one, mul_comm,
      ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [hf1, hf2, hlow, htop, ← hf3, Finset.sum_filter_add_sum_filter_not]
  have huniv : v Finset.univ = ∑ S : Finset (Fin n), Coalition.harsanyiDividend v S := by
    rw [← Coalition.sum_harsanyiDividend_powerset v Finset.univ]
    exact Finset.sum_congr (by ext S; simp) fun _ _ ↦ rfl
  have hsp := Finset.add_sum_erase Finset.univ (Coalition.harsanyiDividend v) (Finset.mem_univ ∅)
  rw [Coalition.harsanyiDividend_empty] at hsp; linarith

/-! ### 7. Sparse Surrogate Attribution and Double-Negative Interaction Benchmark -/
/-- Coalition game induced on `Finset (Fin n)` by a sparse surrogate `surrogateFun K Fhat`. -/
noncomputable def surrogateCoalitionGame {n : ℕ} (K : Finset F2[n]) (Fhat : F2[n] → ℝ)
    (S : Finset (Fin n)) : ℝ := surrogateFun K Fhat ((maskCoalitionEquiv n).symm S)
lemma surrogateCoalitionGame_def {n : ℕ} (K : Finset F2[n]) (Fhat : F2[n] → ℝ)
    (S : Finset (Fin n)) :
    surrogateCoalitionGame K Fhat S = surrogateFun K Fhat ((maskCoalitionEquiv n).symm S) := rfl
/-- Boolean Fourier coefficient of `surrogateCoalitionGame K Fhat` at coalition `S`. -/
@[simp, grind =] theorem coalitionFourier_surrogateCoalitionGame {n : ℕ} (K : Finset F2[n])
    (Fhat : F2[n] → ℝ) (S : Finset (Fin n)) :
    coalitionFourier (surrogateCoalitionGame K Fhat) S =
      if (maskCoalitionEquiv n).symm S ∈ K then Fhat ((maskCoalitionEquiv n).symm S) else 0 := by
  have hmv : maskValueFun (surrogateCoalitionGame K Fhat) = surrogateFun K Fhat := by
    ext m; simp [maskValueFun_def, surrogateCoalitionGame_def]
  rw [coalitionFourier_def, hmv, spexFourier_surrogateFun]
private lemma sum_surrogateCoalitionGame_filter {n : ℕ} (K : Finset F2[n]) (Fhat : F2[n] → ℝ)
    (P : Finset (Fin n) → Prop) [DecidablePred P] (w : ℕ → ℝ) :
    ∑ R ∈ Finset.univ.filter P,
      coalitionFourier (surrogateCoalitionGame K Fhat) R * w R.card =
      ∑ k ∈ K.filter (fun k ↦ P (maskCoalitionEquiv n k)), Fhat k * w (hammingNorm k) := by
  have hk : K.filter (fun k ↦ P (maskCoalitionEquiv n k)) =
      Finset.univ.filter (fun k ↦ k ∈ K ∧ P (maskCoalitionEquiv n k)) := by ext k; simp
  rw [Finset.sum_filter, ← Equiv.sum_comp (maskCoalitionEquiv n), hk, Finset.sum_filter]
  simp_rw [coalitionFourier_surrogateCoalitionGame, Equiv.symm_apply_apply,
    card_maskCoalitionEquiv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkK : k ∈ K <;> by_cases hP : P (maskCoalitionEquiv n k) <;> simp [hkK, hP]
/-- Active-support Banzhaf interaction index of `surrogateCoalitionGame K Fhat`. -/
theorem banzhafInteraction_surrogateCoalitionGame {n : ℕ} (K : Finset F2[n])
    (Fhat : F2[n] → ℝ) (S : Finset (Fin n)) :
    Coalition.banzhafInteraction (surrogateCoalitionGame K Fhat) S =
      if (maskCoalitionEquiv n).symm S ∈ K then
        (-2 : ℝ) ^ S.card * Fhat ((maskCoalitionEquiv n).symm S) else 0 := by
  rw [banzhafInteraction_eq_coalitionFourier, coalitionFourier_surrogateCoalitionGame]
  split_ifs <;> ring
/-- Active-support Shapley interaction index of `surrogateCoalitionGame K Fhat` over $k \in K$. -/
theorem shapleyInteraction_surrogateCoalitionGame {n : ℕ} (K : Finset F2[n])
    (Fhat : F2[n] → ℝ) (S : Finset (Fin n)) :
    Coalition.shapleyInteraction (surrogateCoalitionGame K Fhat) S = (-2 : ℝ) ^ S.card *
      ∑ k ∈ K.filter (fun k ↦ S ⊆ maskCoalitionEquiv n k ∧
        (-1 : ℝ) ^ hammingNorm k = (-1 : ℝ) ^ S.card),
        Fhat k / ((hammingNorm k - S.card + 1 : ℕ) : ℝ) := by
  rw [shapleyInteraction_eq_coalitionFourier]; congr 1
  simpa only [div_eq_mul_inv, card_maskCoalitionEquiv] using
    sum_surrogateCoalitionGame_filter K Fhat
      (fun R ↦ S ⊆ R ∧ (-1 : ℝ) ^ R.card = (-1 : ℝ) ^ S.card)
      (fun m ↦ ((m - S.card + 1 : ℕ) : ℝ)⁻¹)
/-- Active-support degree-$\ell$ Faith-Banzhaf interaction index of `surrogateCoalitionGame`. -/
theorem faithBanzhafInteraction_surrogateCoalitionGame {n : ℕ} (K : Finset F2[n])
    (Fhat : F2[n] → ℝ) (ℓ : ℕ) (S : Finset (Fin n)) :
    faithBanzhafInteraction (surrogateCoalitionGame K Fhat) ℓ S = (-2 : ℝ) ^ S.card *
      ∑ k ∈ K.filter (fun k ↦ S ⊆ maskCoalitionEquiv n k ∧ hammingNorm k ≤ ℓ), Fhat k := by
  rw [faithBanzhafInteraction_def]; congr 1
  simpa only [mul_one, card_maskCoalitionEquiv] using
    sum_surrogateCoalitionGame_filter K Fhat (fun T ↦ S ⊆ T ∧ T.card ≤ ℓ) (fun _ ↦ 1)
/-- Three-feature double-negative interaction benchmark on `Fin 3` for pairwise XOR `{0, 1}`. -/
theorem doubleNegative_fin3_benchmark :
    let v : Finset (Fin 3) → ℝ :=
      fun S ↦ parityBasis (![1, 1, 0] : F2[3]) ((maskCoalitionEquiv 3).symm S)
    Coalition.shapleyValue v 0 = 0 ∧ Coalition.shapleyValue v 1 = 0 ∧
      Coalition.banzhafValue v 0 = 0 ∧ Coalition.banzhafValue v 1 = 0 ∧
      Coalition.banzhafInteraction v {0, 1} = 4 ∧ Coalition.shapleyInteraction v {0, 1} = 4 ∧
      faithBanzhafInteraction v 2 {0, 1} = 4 ∧ shapleyTaylorInteraction v 2 {0, 1} = 4 := by
  intro v; let k01 : F2[3] := ![1, 1, 0]
  have hk01 : (maskCoalitionEquiv 3).symm ({0, 1} : Finset (Fin 3)) = k01 := by
    ext i; fin_cases i <;> decide
  have hmv : maskValueFun v = parityBasis k01 := by ext m; simp [maskValueFun_def, v, k01]
  have hcf (S : Finset (Fin 3)) :
      coalitionFourier v S = if S = ({0, 1} : Finset (Fin 3)) then 1 else 0 := by
    rw [coalitionFourier_def, hmv, spexFourier_parityBasis, ← hk01]
    by_cases h : S = ({0, 1} : Finset (Fin 3)) <;> simp [h]
  have hcard01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hnot_odd : ¬Odd (({0, 1} : Finset (Fin 3)).card) := by rw [hcard01]; decide
  have hsv (i : Fin 3) : Coalition.shapleyValue v i = 0 := by
    rw [shapleyValue_eq_coalitionFourier, Finset.sum_eq_zero fun R hR ↦ ?_, mul_zero]
    rw [hcf R]; split_ifs with hEq
    · exact absurd (hEq ▸ (Finset.mem_filter.mp hR).2.2) hnot_odd
    · simp
  have hsii : Coalition.shapleyInteraction v {0, 1} = 4 := by
    rw [shapleyInteraction_eq_coalitionFourier, hcard01]; simp_rw [hcf, ite_div, zero_div]
    rw [Finset.sum_ite_eq']; simp [hcard01]; norm_num
  have hfbii : faithBanzhafInteraction v 2 {0, 1} = 4 := by
    rw [faithBanzhafInteraction_def, hcard01]; simp_rw [hcf]
    rw [Finset.sum_ite_eq']; simp [hcard01]; norm_num
  have hstii : shapleyTaylorInteraction v 2 {0, 1} = 4 := by
    rw [shapleyTaylorInteraction_of_card_eq v hcard01]; simp_rw [hcf, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']; simp [hcard01]; norm_num
  have hbv (i : Fin 3) (hi : ({i} : Finset (Fin 3)) ≠ {0, 1}) :
      Coalition.banzhafValue v i = 0 := by rw [banzhafValue_eq_coalitionFourier, hcf]; simp [hi]
  exact ⟨hsv 0, hsv 1, hbv 0 (by decide), hbv 1 (by decide),
    by rw [banzhafInteraction_eq_coalitionFourier, hcard01, hcf]; norm_num, hsii, hfbii, hstii⟩
end Papers.arxiv_2502_13870
