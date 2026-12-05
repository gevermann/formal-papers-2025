module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaniv Fogel, Meir Feder, "Leave-One-Out
   Learning with Log-Loss", arXiv:2511.12718 (v1), https://arxiv.org/abs/2511.12718v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12718.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm

/-!
# Two-Group Probabilistic Hypothesis Classes and VC-Dimension Upper Bound

Formalization of Section VIII (`\label{section_probabilistic}`, Theorem 9 and Discussion) and
Appendix B/C (`appendix_sections/stochastic_hypothesis_class.tex`) of "Leave-One-Out Learning with
Log-Loss" (`arXiv:2511.12718v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_12718.expWeightsMixture`, `expWeightsMixture_regret_le`: causal
  exponential-weights mixture over a finite expert pool and its telescoping regret bound.
- `Papers.arxiv_2511_12718.twoGroupFixedDistClass`,
  `probabilistic_twoGroup_fixedDist_regret_bound`: $d \log N / N + O(1 / N)$ LOO regret bound
  for fixed-distribution two-group classes.
- `Papers.arxiv_2511_12718.probabilistic_twoGroup_vcDim_regret_bound`: Theorem 9, proving
  $R^*_{\mathrm{loo}}(x^N, \Theta) \le \frac{d \log N}{N} + o(\frac{\log N}{N})$ via a warm-start
  permutation-averaged exponential-weights Laplace learner and Sauer–Shelah.
- `Papers.arxiv_2511_12718.deterministic_minimax_asymptotic_of_vcDim_injective`: Section VIII
  Discussion corollary sharpening the deterministic VC bound from $2 d \log N / N$ to
  $d \log N / N + o(\log N / N)$ when the feature sequence $x^N$ is injective.

## Source correspondence

Corresponds to `arXiv:2511.12718v1`:
- `sections/non_deterministic_hypothesis_classes.tex` (`\label{theorem_probabilistic_vc_dimension}`,
  lines 1–17) and `appendix_sections/stochastic_hypothesis_class.tex` (lines 10–52).

## Formalization Notes

See `Papers/arxiv_2511_12718/README.md` (`## Formalization Notes`) and
`ProbabilisticZeroVC.lean`: Theorem 9's display prints $+ o(1 / N)$ instead of $+ o(\log N / N)$,
which fails at $d = 0$, $Y = \mathrm{Fin}\,2$ when group distributions are unknown; the remainder
$+ o(\log N / N)$ matches the Abstract, Discussion, and Conclusions.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_12718

open Asymptotics Convexity Finset Filter ProbabilityTheory Real
open scoped BigOperators Topology

/-! ### 1. Finite-Experts Exponential-Weights Telescoping Bound -/

/-- Prefix $y_{< s} : \mathrm{Fin}\,s.1 \to Y$ of $y : \mathrm{Fin}\,r \to Y$ before step $s$. -/
@[expose]
def seqPrefix {r : ℕ} {Y : Type*} (y : Fin r → Y) (s : Fin r) : Fin s.1 → Y :=
  fun i ↦ y ⟨i.1, i.2.trans s.2⟩

theorem seqPrefix_def {r : ℕ} {Y : Type*} (y : Fin r → Y) (s : Fin r) :
    seqPrefix y s = fun i ↦ y ⟨i.1, i.2.trans s.2⟩ := rfl

@[simp] theorem seqPrefix_apply {r : ℕ} {Y : Type*} (y : Fin r → Y) (s : Fin r) (i : Fin s.1) :
    seqPrefix y s i = y ⟨i.1, i.2.trans s.2⟩ := rfl

private def expertPrefixLikelihood {ι Y : Type*} {r : ℕ}
    (p : ι → ∀ s : Fin r, (Fin s.1 → Y) → StdSimplex ℝ Y) (e : ι) (s : Fin r)
    (hist : Fin s.1 → Y) : ℝ :=
  ∏ i : Fin s.1,
    (p e ⟨i.1, i.2.trans s.2⟩ (fun j ↦ hist ⟨j.1, j.2.trans i.2⟩)).weights (hist i)

/-- Exponentially weighted mixture (unit learning rate under log-loss) over finite expert pool
`E : Finset ι`, weighting expert `e` at step `s` by $\prod_{i < s} p_e(y_i \mid y_{< i})$ with
`uniformSimplex Y` fallback if total prefix weight vanishes. -/
def expWeightsMixture {ι Y : Type*} [Fintype Y] [Nonempty Y] {r : ℕ} (E : Finset ι)
    (p : ι → ∀ s : Fin r, (Fin s.1 → Y) → StdSimplex ℝ Y) (s : Fin r)
    (hist : Fin s.1 → Y) : StdSimplex ℝ Y :=
  let Z : ℝ := ∑ e ∈ E, expertPrefixLikelihood p e s hist
  if hZ : 0 < Z then mkStdSimplex
    (fun b ↦ (∑ e ∈ E, expertPrefixLikelihood p e s hist * (p e s hist).weights b) / Z)
    (fun b ↦ div_nonneg (sum_nonneg fun e _ ↦ mul_nonneg
      (prod_nonneg fun _ _ ↦ (p e _ _).weights_nonneg _) ((p e s hist).weights_nonneg b)) hZ.le)
    (by
      rw [← sum_div, div_eq_iff hZ.ne', one_mul, sum_comm]; refine sum_congr rfl fun e _ ↦ ?_
      have ht := (p e s hist).total; rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at ht
      rw [← mul_sum, ht, mul_one])
  else uniformSimplex Y

@[simp] theorem expWeightsMixture_weights_apply {ι Y : Type*} [Fintype Y] [Nonempty Y] {r : ℕ}
    (E : Finset ι) (p : ι → ∀ s : Fin r, (Fin s.1 → Y) → StdSimplex ℝ Y) (s : Fin r)
    (hist : Fin s.1 → Y) (b : Y) :
    (expWeightsMixture E p s hist).weights b =
      let Z : ℝ := ∑ e ∈ E, ∏ i : Fin s.1,
        (p e ⟨i.1, i.2.trans s.2⟩ (fun j ↦ hist ⟨j.1, j.2.trans i.2⟩)).weights (hist i)
      if 0 < Z then (∑ e ∈ E, (∏ i : Fin s.1, (p e ⟨i.1, i.2.trans s.2⟩
        (fun j ↦ hist ⟨j.1, j.2.trans i.2⟩)).weights (hist i)) * (p e s hist).weights b) / Z
      else (Fintype.card Y : ℝ)⁻¹ := by
  dsimp only [expWeightsMixture]; by_cases hZ : 0 < ∑ e ∈ E, expertPrefixLikelihood p e s hist
  · rw [dite_eq_left hZ, mkStdSimplex_weights_apply]; exact (ite_eq_left hZ).symm
  · rw [dite_eq_right hZ, uniformSimplex_weights_apply]; exact (ite_eq_right hZ).symm

/-- Positivity of `expWeightsMixture` weights when `E` is nonempty and experts are positive. -/
theorem expWeightsMixture_weights_pos {ι Y : Type*} [Fintype Y] [Nonempty Y] {r : ℕ}
    {E : Finset ι} (hE : E.Nonempty)
    {p : ι → ∀ s : Fin r, (Fin s.1 → Y) → StdSimplex ℝ Y}
    (hp : ∀ e ∈ E, ∀ (s : Fin r) (hist : Fin s.1 → Y) (b : Y), 0 < (p e s hist).weights b)
    (s : Fin r) (hist : Fin s.1 → Y) (b : Y) : 0 < (expWeightsMixture E p s hist).weights b := by
  have hL : ∀ e ∈ E, 0 < expertPrefixLikelihood p e s hist :=
    fun e he ↦ prod_pos fun _ _ ↦ hp e he _ _ _
  have hZ : 0 < ∑ e ∈ E, expertPrefixLikelihood p e s hist := sum_pos hL hE
  dsimp only [expWeightsMixture]; simp only [hZ, ↓reduceDIte, mkStdSimplex_weights_apply]
  exact div_pos (sum_pos (fun e he ↦ mul_pos (hL e he) (hp e he s hist b)) hE) hZ

/-- Telescoping regret bound for `expWeightsMixture` over a nonempty finite expert pool
(Cesa-Bianchi & Lugosi 2006, Proposition 3.1): cumulative log-loss regret against any `e ∈ E` is
at most `Real.log E.card`. -/
theorem expWeightsMixture_regret_le {ι Y : Type*} [Fintype Y] [Nonempty Y] {r : ℕ}
    {E : Finset ι} (hE : E.Nonempty)
    {p : ι → ∀ s : Fin r, (Fin s.1 → Y) → StdSimplex ℝ Y}
    (hp : ∀ e ∈ E, ∀ (s : Fin r) (hist : Fin s.1 → Y) (b : Y), 0 < (p e s hist).weights b)
    (y : Fin r → Y) {e : ι} (he : e ∈ E) :
    ∑ s : Fin r, -log ((expWeightsMixture E p s (seqPrefix y s)).weights (y s)) ≤
      (∑ s : Fin r, -log ((p e s (seqPrefix y s)).weights (y s))) + log (E.card : ℝ) := by
  let L : ι → ℕ → ℝ := fun e' k ↦ if hk : k ≤ r then ∏ i : Fin k,
    (p e' ⟨i.1, lt_of_lt_of_le i.2 hk⟩ (seqPrefix y ⟨i.1, lt_of_lt_of_le i.2 hk⟩)).weights
      (y ⟨i.1, lt_of_lt_of_le i.2 hk⟩) else 1
  let Z : ℕ → ℝ := fun k ↦ ∑ e' ∈ E, L e' k
  have hL_pos : ∀ e' ∈ E, ∀ k ≤ r, 0 < L e' k := fun e' he' k hk ↦ by
    simp only [L, hk, ↓reduceDIte]; exact prod_pos fun _ _ ↦ hp e' he' _ _ _
  have hZ_pos : ∀ k ≤ r, 0 < Z k := fun k hk ↦ sum_pos (fun e' he' ↦ hL_pos e' he' k hk) hE
  have hstep (s : Fin r) : (expWeightsMixture E p s (seqPrefix y s)).weights (y s) =
      Z (s.1 + 1) / Z s.1 := by
    have hL_eq : ∀ e', expertPrefixLikelihood p e' s (seqPrefix y s) = L e' s.1 := fun e' ↦ by
      simp only [expertPrefixLikelihood, L, s.2.le, ↓reduceDIte, seqPrefix_apply]; rfl
    have hZ_eq : (∑ e' ∈ E, expertPrefixLikelihood p e' s (seqPrefix y s)) = Z s.1 :=
      sum_congr rfl fun e' _ ↦ hL_eq e'
    dsimp only [expWeightsMixture]; rw [dite_eq_left (hZ_eq ▸ hZ_pos s.1 s.2.le),
      mkStdSimplex_weights_apply, hZ_eq]; congr 1; refine sum_congr rfl fun e' _ ↦ ?_
    dsimp only [L]; rw [dite_eq_left (Nat.succ_le_of_lt s.2), Fin.prod_univ_castSucc, hL_eq e']
    dsimp only [L]; rw [dite_eq_left s.2.le]; rfl
  have hsum_tel : ∑ s : Fin r, -log ((expWeightsMixture E p s (seqPrefix y s)).weights (y s)) =
      log (Z 0) - log (Z r) := by
    simp_rw [show ∀ s : Fin r, -log ((expWeightsMixture E p s (seqPrefix y s)).weights (y s)) =
        log (Z s.1) - log (Z (s.1 + 1)) from fun s ↦ by
      rw [hstep s, log_div (hZ_pos (s.1 + 1) s.2).ne' (hZ_pos s.1 s.2.le).ne']; ring,
      Fin.sum_univ_eq_sum_range (fun k ↦ log (Z k) - log (Z (k + 1))) r]
    exact sum_range_sub' (fun k ↦ log (Z k)) r
  have hlog_le := log_le_log (hL_pos e he r le_rfl)
    (single_le_sum (fun e' he' ↦ (hL_pos e' he' r le_rfl).le) he)
  have hlog_Ler : log (L e r) = ∑ s : Fin r, log ((p e s (seqPrefix y s)).weights (y s)) := by
    simp only [L, le_rfl, ↓reduceDIte]; exact log_prod fun _ _ ↦ (hp e he _ _ _).ne'
  rw [hsum_tel, (show Z 0 = (E.card : ℝ) by simp [Z, L]), sum_neg_distrib]; linarith

/-! ### 2. LOO Context Recovery and Fixed-Distribution Two-Group Bound -/

private def recoverTestIdx {N : ℕ} {X : Type*} (hN : 1 ≤ N) (x : Fin N → X) (xTest : X) :
    Fin N :=
  let _ := Classical.propDecidable; if h : ∃ t : Fin N, x t = xTest then h.choose else ⟨0, hN⟩

private lemma recoverTestIdx_eq {N : ℕ} {X : Type*} (hN : 1 ≤ N) {x : Fin N → X}
    (hx : Function.Injective x) (t : Fin N) : recoverTestIdx hN x (x t) = t := by
  classical have hex : ∃ t' : Fin N, x t' = x t := ⟨t, rfl⟩
  dsimp only [recoverTestIdx]; simp only [hex, ↓reduceDIte]; exact hx hex.choose_spec

private def recoverLabelOutside {N : ℕ} {X Y : Type*} (w : Fin (N - 1) → X × Y) (t s : Fin N)
    (hne : s ≠ t) : Y :=
  if hlt : s.1 < t.1 then (w ⟨s.1, by have := t.2; omega⟩).2
  else (w ⟨s.1 - 1, by have : s.1 ≠ t.1 := fun h ↦ hne (Fin.ext h); have := s.2; omega⟩).2

private lemma recoverLabelOutside_eq {N : ℕ} {X Y : Type*} (x : Fin N → X) (y : Fin N → Y)
    (t s : Fin N) (hne : s ≠ t) :
    recoverLabelOutside (leaveOneOut (pairedSeq x y) t) t s hne = y s := by
  dsimp only [recoverLabelOutside]; split_ifs with hlt
  · simp [leaveOneOut_apply, pairedSeq_apply, hlt]
  · have hst : s.1 ≠ t.1 := Fin.val_ne_of_ne hne; have hnot : ¬ (s.1 - 1 < t.1) := by omega
    simp [leaveOneOut_apply, pairedSeq_apply, hnot,
      (Fin.ext (by dsimp; omega) : (⟨s.1 - 1 + 1, by omega⟩ : Fin N) = s)]

private lemma toReal_le_of_le_coe {z : EReal} {B : ℝ} (hB : 0 ≤ B) (h : z ≤ (B : EReal)) :
    z.toReal ≤ B := by
  cases z with | bot => simpa using hB | top => simp at h | coe r => exact_mod_cast h


private lemma log_tupleTrace_card_le {N d : ℕ} {X : Type*} {𝒢 : Set (Set X)} (h𝒢 : 𝒢.Nonempty)
    (hvc : HasVCDimLe 𝒢 d) (x : Fin N → X) :
    log ((tupleTrace 𝒢 x).card : ℝ) ≤ (d : ℝ) * log ((N : ℝ) + 1) :=
  (log_le_log (Nat.cast_pos.mpr (card_tupleTrace_pos h𝒢 x)) (by
    exact_mod_cast by simpa [Fintype.card_fin] using hvc.card_tupleTrace_le_add_one_pow x :
    ((tupleTrace 𝒢 x).card : ℝ) ≤ ((N + 1) ^ d : ℕ))).trans_eq (by push_cast; exact log_pow _ _)

private lemma log_add_one_le_log_add_one {N : ℕ} (hN1 : 1 ≤ N) :
    log ((N : ℝ) + 1) ≤ log (N : ℝ) + 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1 : log ((N : ℝ) + 1) - log N ≤ 1 / N := by
    rw [← log_div (by positivity) hN_pos.ne',
      show ((N : ℝ) + 1) / N = 1 + 1 / N by field_simp [hN_pos.ne']]
    linarith [log_le_sub_one_of_pos (show 0 < 1 + 1 / (N : ℝ) by positivity)]
  linarith [(div_le_one hN_pos).mpr (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)]

/-- Two-group probabilistic hypothesis class with fixed group distributions
$p_0, p_1 \in \Delta_Y$ across a partition family $\mathcal{G} \subseteq \mathcal{P}(X)$. -/
def twoGroupFixedDistClass {X Y : Type*} (𝒢 : Set (Set X)) (p₀ p₁ : StdSimplex ℝ Y) :
    Set (CondHypothesis X Y) :=
  {θ : CondHypothesis X Y | ∃ G ∈ 𝒢, θ = fun x ↦ by classical exact if x ∈ G then p₁ else p₀}

@[simp] theorem mem_twoGroupFixedDistClass_iff {X Y : Type*} {𝒢 : Set (Set X)}
    {p₀ p₁ : StdSimplex ℝ Y} {θ : CondHypothesis X Y} : θ ∈ twoGroupFixedDistClass 𝒢 p₀ p₁ ↔
      ∃ G ∈ 𝒢, θ = fun x ↦ by classical exact if x ∈ G then p₁ else p₀ := Iff.rfl

theorem twoGroupFixedDistClass_subset_twoGroupProbClass {X Y : Type*} (𝒢 : Set (Set X))
    (p₀ p₁ : StdSimplex ℝ Y) : twoGroupFixedDistClass 𝒢 p₀ p₁ ⊆ twoGroupProbClass 𝒢 :=
  fun _ hθ ↦ let ⟨G, hG, h⟩ := mem_twoGroupFixedDistClass_iff.mp hθ
    mem_twoGroupProbClass_iff.mpr ⟨G, hG, p₀, p₁, h⟩

/-- Exact finite-sample leave-one-out regret bound `log |(tupleTrace 𝒢 x)| / N` for a two-group
probabilistic class with fixed positive distributions $p_0, p_1 \in \Delta_Y$. -/
theorem probabilistic_twoGroup_fixedDist_regret_le_trace {N : ℕ} {X Y : Type*}
    [Finite Y] [Nonempty Y] (hN : 1 ≤ N) {𝒢 : Set (Set X)} (h𝒢 : 𝒢.Nonempty)
    {p₀ p₁ : StdSimplex ℝ Y} (hp₀ : ∀ b : Y, 0 < p₀.weights b)
    (hp₁ : ∀ b : Y, 0 < p₁.weights b) {x : Fin N → X} (hx : Function.Injective x) :
    minimaxLooRegretReal x (twoGroupFixedDistClass 𝒢 p₀ p₁) ≤
      Real.log ((ProbabilityTheory.tupleTrace 𝒢 x).card : ℝ) / (N : ℝ) := by
  cases nonempty_fintype Y; let E := tupleTrace 𝒢 x
  have hE : E.Nonempty := tupleTrace_nonempty_iff.mpr h𝒢
  let pExp : Finset (Fin N) → ∀ s : Fin N, (Fin s.1 → Y) → StdSimplex ℝ Y :=
    fun s t _ ↦ if t ∈ s then p₁ else p₀
  have hpExp : ∀ s ∈ E, ∀ (t : Fin N) (hist : Fin t.1 → Y) (b : Y),
      0 < (pExp s t hist).weights b := fun _ _ _ _ b ↦ by
    dsimp only [pExp]; split_ifs <;> [exact hp₁ b; exact hp₀ b]
  let qLoo : LooLearner N X Y := fun xTest w ↦ let t := recoverTestIdx hN x xTest
    expWeightsMixture E pExp t fun i ↦ recoverLabelOutside w t ⟨i.1, i.2.trans t.2⟩
      (by intro h; exact i.2.ne (congrArg Fin.val h))
  rw [minimaxLooRegretReal_def]; refine toReal_le_of_le_coe
    (div_nonneg (log_nonneg (by exact_mod_cast card_pos.mpr hE)) (Nat.cast_nonneg N)) ?_
  rw [minimaxLooRegret_def]; refine iInf_le_of_le qLoo ?_
  rw [worstCaseLooRegret_def, iSup_le_iff]; intro y; rw [looRegret_def, sSup_le_iff]
  rintro _ ⟨θ, hθ, rfl⟩; rcases mem_twoGroupFixedDistClass_iff.mp hθ with ⟨G, hG, hθ_eq⟩
  have hθ_pos : ∀ t : Fin N, 0 < (θ (x t)).weights (y t) := fun t ↦ by
    rw [hθ_eq]; classical dsimp only; split_ifs <;> [exact hp₁ (y t); exact hp₀ (y t)]
  have hq_eq (t : Fin N) : qLoo (x t) (leaveOneOut (pairedSeq x y) t) =
      expWeightsMixture E pExp t (seqPrefix y t) := by
    dsimp only [qLoo]; rw [recoverTestIdx_eq hN hx t]; congr 1; ext i
    exact recoverLabelOutside_eq x y t ⟨i.1, i.2.trans t.2⟩ _
  dsimp only; rw [hypLooRegret_eq_coe_of_pos (by omega) x y θ qLoo hθ_pos (fun t ↦
      (hq_eq t).symm ▸ expWeightsMixture_weights_pos hE hpExp t (seqPrefix y t) (y t)),
    ← EReal.coe_mul, EReal.coe_le_coe_iff]
  let sStar : Finset (Fin N) := by classical exact univ.filter fun t' : Fin N ↦ x t' ∈ G
  have hsStar : sStar ∈ E := filter_mem_tupleTrace hG x
  have hpStar (t : Fin N) : (pExp sStar t (seqPrefix y t)).weights (y t) =
      (θ (x t)).weights (y t) := by rw [hθ_eq]; classical simp [pExp, sStar]
  have hsum_le : ∑ t : Fin N, log ((θ (x t)).weights (y t) /
      (qLoo (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) ≤ log (E.card : ℝ) := by
    simp_rw [show ∀ t : Fin N, log ((θ (x t)).weights (y t) /
          (qLoo (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) =
        (-log ((expWeightsMixture E pExp t (seqPrefix y t)).weights (y t))) -
          (-log ((pExp sStar t (seqPrefix y t)).weights (y t))) from fun t ↦ by
      rw [hq_eq t, ← hpStar t, log_div (hpExp sStar hsStar t (seqPrefix y t) (y t)).ne'
        (expWeightsMixture_weights_pos hE hpExp t (seqPrefix y t) (y t)).ne']; ring,
      sum_sub_distrib]
    linarith [expWeightsMixture_regret_le hE hpExp y hsStar]
  rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Fixed-distribution corollary to Theorem 9: when positive distributions $p_0, p_1 \in \Delta_Y$
are fixed across $\Theta$, sequential exponential weights over `tupleTrace 𝒢 x` achieves
`minimaxLooRegretReal x (twoGroupFixedDistClass 𝒢 p₀ p₁) ≤ d * log N / N + r N` with
`r =O[Filter.atTop] (fun N ↦ 1 / (N : ℝ))` for all `N ≥ 2` and injective `x : Fin N → X`. -/
theorem probabilistic_twoGroup_fixedDist_regret_bound {X Y : Type*} [Finite Y] [Nonempty Y]
    (d : ℕ) {𝒢 : Set (Set X)} (h𝒢 : 𝒢.Nonempty) (hvc : ProbabilityTheory.HasVCDimLe 𝒢 d)
    {p₀ p₁ : StdSimplex ℝ Y} (hp₀ : ∀ b : Y, 0 < p₀.weights b)
    (hp₁ : ∀ b : Y, 0 < p₁.weights b) :
    ∃ r : ℕ → ℝ, r =O[Filter.atTop] (fun N : ℕ ↦ 1 / (N : ℝ)) ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ x : Fin N → X, Function.Injective x →
        minimaxLooRegretReal x (twoGroupFixedDistClass 𝒢 p₀ p₁) ≤
          (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) + r N := by
  refine ⟨fun N ↦ (d : ℝ) / N, ?_, fun N hN x hx ↦ ?_⟩
  · have := (isBigO_refl (fun N : ℕ ↦ 1 / (N : ℝ)) atTop).const_mul_left (d : ℝ)
    rwa [show (fun N : ℕ ↦ (d : ℝ) / N) = fun N : ℕ ↦ (d : ℝ) * (1 / N) by ext; ring]
  · have hN1 : 1 ≤ N := by omega
    have hmul : (d : ℝ) * log (N + 1) ≤ (d : ℝ) * log N + d := by
      nlinarith [Nat.cast_nonneg (α := ℝ) d, log_add_one_le_log_add_one hN1]
    exact ((probabilistic_twoGroup_fixedDist_regret_le_trace hN1 h𝒢 hp₀ hp₁ hx).trans
      (div_le_div_of_nonneg_right ((log_tupleTrace_card_le h𝒢 hvc x).trans hmul)
        (Nat.cast_nonneg N))).trans_eq (add_div _ _ _)

/-! ### 3. Warm-Start Permutation-Averaged Laplace Learner and Theorem 9 -/

private lemma log_div_avg_le_avg_log_div {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {c : ℝ} (hc : 0 < c) {f : α → ℝ} (hf : ∀ a ∈ s, 0 < f a) :
    0 < (∑ a ∈ s, f a) / (s.card : ℝ) ∧
      log (c / ((∑ a ∈ s, f a) / (s.card : ℝ))) ≤ (∑ a ∈ s, log (c / f a)) / (s.card : ℝ) := by
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hsum_pos : 0 < ∑ a ∈ s, f a := sum_pos hf hs
  let μ := (∑ a ∈ s, f a) / s.card; have hμ : 0 < μ := div_pos hsum_pos hs_pos
  refine ⟨hμ, (le_div_iff₀ hs_pos).mpr ?_⟩
  have hsum : ∑ a ∈ s, (log (c / μ) - log (c / f a)) ≤ ∑ a ∈ s, (f a / μ - 1) :=
    sum_le_sum fun a ha ↦ by
      have hfa := hf a ha
      rw [show log (c / μ) - log (c / f a) = log (f a / μ) by
        rw [log_div hc.ne' hμ.ne', log_div hc.ne' hfa.ne', log_div hfa.ne' hμ.ne']; ring]
      exact log_le_sub_one_of_pos (div_pos hfa hμ)
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_div,
    show (∑ a ∈ s, f a) / μ = s.card by dsimp only [μ]; field_simp [hsum_pos.ne', hs_pos.ne'],
    sum_const, nsmul_eq_mul, mul_one, sub_self, mul_comm (s.card : ℝ)] at hsum
  dsimp only [μ] at hsum; linarith

private def laplaceWeightOnSet {N : ℕ} {Y : Type*} [Fintype Y]
    (H : Finset (Fin N)) (y : Fin N → Y) (b : Y) : ℝ := by
  classical exact (((H.filter fun w ↦ y w = b).card : ℝ) + 1) / (H.card + Fintype.card Y)

private lemma laplaceWeightOnSet_pos {N : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (H : Finset (Fin N)) (y : Fin N → Y) (b : Y) : 0 < laplaceWeightOnSet H y b := by
  classical have : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  dsimp only [laplaceWeightOnSet]; positivity

private lemma laplace_subset_avg_le {N : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    {T : Finset (Fin N)} (hT : T.Nonempty) (y : Fin N → Y) {p : StdSimplex ℝ Y}
    (hp : ∀ z ∈ T, 0 < p.weights (y z)) :
    ∑ z ∈ T, log (p.weights (y z) / laplaceWeightOnSet (T.erase z) y (y z)) ≤
      ((Fintype.card Y : ℝ) - 1) := by
  classical
  let m : ℝ := Fintype.card Y; let K : ℝ := T.card; have hT1 : 1 ≤ T.card := card_pos.mpr hT
  have hK_pos : 0 < K := Nat.cast_pos.mpr hT1
  have hKm_pos : 0 < K - 1 + m := by
    have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hT1
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos; linarith
  let c : Y → ℕ := fun b ↦ (T.filter fun w ↦ y w = b).card
  have hlap_eq (z : Fin N) (hz : z ∈ T) :
      laplaceWeightOnSet (T.erase z) y (y z) = (c (y z) : ℝ) / (K - 1 + m) ∧ 1 ≤ c (y z) := by
    have hins : insert z ((T.erase z).filter fun w ↦ y w = y z) = T.filter fun w ↦ y w = y z := by
      ext w; simp only [mem_insert, mem_filter, mem_erase]
      exact ⟨by rintro (rfl | ⟨⟨_, hw⟩, hy⟩); exacts [⟨hz, rfl⟩, ⟨hw, hy⟩],
        by rintro ⟨hw, hy⟩; exact (eq_or_ne w z).imp id fun h ↦ ⟨⟨h, hw⟩, hy⟩⟩
    have hc_eq : ((T.erase z).filter fun w ↦ y w = y z).card + 1 = c (y z) := by
      dsimp only [c]; rw [← hins, card_insert_of_notMem (by simp)]
    refine ⟨?_, by omega⟩; dsimp only [laplaceWeightOnSet]
    rw [card_erase_of_mem hz, Nat.cast_sub hT1, Nat.cast_one, show
      (((T.erase z).filter fun w ↦ y w = y z).card : ℝ) + 1 = c (y z) by exact_mod_cast hc_eq]
  have hfiber : ∑ z ∈ T, p.weights (y z) / (c (y z) : ℝ) ≤ 1 := by
    rw [← sum_fiberwise_of_maps_to (g := y) (t := univ) (fun _ _ ↦ mem_univ _)]
    have htot := p.total; rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot
    refine (sum_le_sum fun b _ ↦ ?_).trans_eq htot
    rw [sum_congr rfl fun z hz ↦ by rw [(mem_filter.mp hz).2], sum_const, nsmul_eq_mul]
    by_cases hcb : c b = 0 <;> [simp [hcb, p.weights_nonneg b];
      exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hcb)).le]
  let X : Fin N → ℝ := fun z ↦ p.weights (y z) / laplaceWeightOnSet (T.erase z) y (y z)
  have hsum_X : ∑ z ∈ T, X z ≤ K - 1 + m := by
    rw [show ∑ z ∈ T, X z = (K - 1 + m) * ∑ z ∈ T, p.weights (y z) / (c (y z) : ℝ) by
      rw [mul_sum]; refine sum_congr rfl fun z hz ↦ ?_; dsimp only [X]; rw [(hlap_eq z hz).1]
      field_simp [(Nat.cast_pos.mpr (hlap_eq z hz).2).ne', hKm_pos.ne']]; nlinarith
  let B := (K - 1 + m) / K; have hB_pos : 0 < B := div_pos hKm_pos hK_pos
  have hsum_log : ∑ z ∈ T, (log (X z) - log B) ≤ ∑ z ∈ T, (X z / B - 1) :=
    sum_le_sum fun z hz ↦ by
      have hXz : 0 < X z := div_pos (hp z hz) (laplaceWeightOnSet_pos _ _ _)
      rw [← log_div hXz.ne' hB_pos.ne']; exact log_le_sub_one_of_pos (div_pos hXz hB_pos)
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← sum_div] at hsum_log
  have hXB_le : (∑ z ∈ T, X z) / B ≤ K := (div_le_iff₀ hB_pos).mpr
    ((by dsimp only [B]; field_simp [hK_pos.ne'] : K * B = K - 1 + m).symm ▸ hsum_X)
  have hlogB_le : K * log B ≤ m - 1 := by
    have hm := mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hB_pos).trans_eq
      (by dsimp only [B]; field_simp [hK_pos.ne']; ring : B - 1 = (m - 1) / K)) hK_pos.le
    rwa [mul_div_cancel₀ _ hK_pos.ne'] at hm
  rw [show (T.card : ℝ) = K from rfl] at hsum_log; change ∑ z ∈ T, log (X z) ≤ m - 1; linarith

private def extPerm {N : ℕ} (S : Finset (Fin N))
    (rho : Equiv.Perm {i : Fin N // i ∈ S}) : Equiv.Perm (Fin N) where
  toFun i := if h : i ∈ S then (rho ⟨i, h⟩).1 else i
  invFun i := if h : i ∈ S then (rho.symm ⟨i, h⟩).1 else i
  left_inv i := by dsimp only; by_cases h : i ∈ S <;> simp [h, (rho _).2]
  right_inv i := by dsimp only; by_cases h : i ∈ S <;> simp [h, (rho.symm _).2]

private lemma extPerm_mem_iff {N : ℕ} (S : Finset (Fin N))
    (rho : Equiv.Perm {i : Fin N // i ∈ S}) (i : Fin N) : extPerm S rho i ∈ S ↔ i ∈ S := by
  dsimp only [extPerm, Equiv.coe_fn_mk]; by_cases h : i ∈ S <;> simp [h, (rho _).2]

private def prevSame {N : ℕ} (S : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) (u : Fin N) :
    Finset (Fin N) :=
  (univ.filter fun v : Fin N ↦ v < u ∧ σ v ∈ S).map σ.toEmbedding

private lemma perm_step_laplace_le {N : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (S : Finset (Fin N)) (y : Fin N → Y) {p : StdSimplex ℝ Y}
    (hp : ∀ z ∈ S, 0 < p.weights (y z)) (u : Fin N) :
    ∑ σ : Equiv.Perm (Fin N), (if σ u ∈ S then
        log (p.weights (y (σ u)) / laplaceWeightOnSet (prevSame S σ u) y (y (σ u))) else 0) ≤
      ∑ σ : Equiv.Perm (Fin N), (if σ u ∈ S then ((Fintype.card Y : ℝ) - 1) /
        (((univ.filter fun v : Fin N ↦ v < u ∧ σ v ∈ S).card : ℝ) + 1) else 0) := by
  let PS := Equiv.Perm {i : Fin N // i ∈ S}
  let fL : Equiv.Perm (Fin N) → ℝ := fun σ ↦ if σ u ∈ S then
    log (p.weights (y (σ u)) / laplaceWeightOnSet (prevSame S σ u) y (y (σ u))) else 0
  let fR : Equiv.Perm (Fin N) → ℝ := fun σ ↦ if σ u ∈ S then ((Fintype.card Y : ℝ) - 1) /
    (((univ.filter fun v : Fin N ↦ v < u ∧ σ v ∈ S).card : ℝ) + 1) else 0
  have hinv (g : Equiv.Perm (Fin N) → ℝ) : (Fintype.card PS : ℝ) * ∑ σ, g σ =
      ∑ σ, ∑ rho : PS, g (extPerm S rho * σ) := by
    rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_congr rfl fun rho _ ↦
      (sum_equiv (Equiv.mulLeft (extPerm S rho)) (fun _ ↦ by simp) (fun _ _ ↦ rfl)).symm
  suffices h : (Fintype.card PS : ℝ) * ∑ σ, fL σ ≤ (Fintype.card PS : ℝ) * ∑ σ, fR σ from
    le_of_mul_le_mul_left h (Nat.cast_pos.mpr Fintype.card_pos)
  rw [hinv fL, hinv fR]; refine sum_le_sum fun σ _ ↦ ?_; by_cases hσu : σ u ∈ S
  · let Ple := univ.filter fun v : Fin N ↦ v ≤ u ∧ σ v ∈ S
    have hu_mem : u ∈ Ple := mem_filter.mpr ⟨mem_univ u, le_rfl, hσu⟩
    have hPle_er : Ple.erase u = univ.filter fun v : Fin N ↦ v < u ∧ σ v ∈ S := by
      ext v; simp only [Ple, mem_erase, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨lt_of_le_of_ne h2 h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.ne, h1.le, h2⟩⟩
    let emb0 : {v : Fin N // v ∈ Ple} ↪ {i : Fin N // i ∈ S} :=
      ⟨fun v ↦ ⟨σ v.1, (mem_filter.mp v.2).2.2⟩,
        fun _ _ h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h))⟩
    let T0 := Ple.attach.map emb0; let z0 : {i : Fin N // i ∈ S} := ⟨σ u, hσu⟩
    have hswap_sum : (T0.card : ℝ) * ∑ rho : PS, fL (extPerm S rho * σ) =
        ∑ rho : PS, ∑ w ∈ T0, fL (extPerm S (rho * Equiv.swap z0 w) * σ) := by
      rw [sum_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_congr rfl fun w _ ↦
        (sum_equiv (Equiv.mulRight (Equiv.swap z0 w)) (fun _ ↦ by simp) (fun _ _ ↦ rfl)).symm
    have hsum_rho : ∑ rho : PS, ∑ w ∈ T0, fL (extPerm S (rho * Equiv.swap z0 w) * σ) ≤
        (Fintype.card PS : ℝ) * ((Fintype.card Y : ℝ) - 1) := by
      refine (sum_le_sum fun rho _ ↦ ?_).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
      let embR : {i : Fin N // i ∈ S} ↪ Fin N :=
        ⟨fun q ↦ (rho q).1, fun _ _ h ↦ rho.injective (Subtype.ext h)⟩
      let Tρ := T0.map embR
      have hterm_w (w) (hw : w ∈ T0) : fL (extPerm S (rho * Equiv.swap z0 w) * σ) = log (p.weights
          (y (embR w)) / laplaceWeightOnSet (Tρ.erase (embR w)) y (y (embR w))) := by
        let rho' := rho * Equiv.swap z0 w; let τ := extPerm S rho' * σ
        have hτu_eq : τ u = embR w := by
          change (if h : σ u ∈ S then ((rho * Equiv.swap z0 w) ⟨σ u, h⟩).1 else σ u) = (rho w).1
          rw [dite_eq_left hσu, Equiv.Perm.mul_apply]; simp [z0]
        have hswap_T0 (q) (hq : q ∈ T0) : Equiv.swap z0 w q ∈ T0 := by
          by_cases h1 : q = z0; · rwa [h1, Equiv.swap_apply_left]
          · by_cases h2 : q = w
            · rw [h2, Equiv.swap_apply_right]; exact mem_map.mpr ⟨⟨u, hu_mem⟩, mem_attach _ _, rfl⟩
            · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hτ_val (v : Fin N) (hv : v ∈ Ple) :
            τ v = embR (Equiv.swap z0 w (emb0 ⟨v, hv⟩)) := by
          change (if h : σ v ∈ S then ((rho * Equiv.swap z0 w) ⟨σ v, h⟩).1 else σ v) =
            (rho (Equiv.swap z0 w (emb0 ⟨v, hv⟩))).1
          rw [dite_eq_left (mem_filter.mp hv).2.2, Equiv.Perm.mul_apply]; rfl
        have hmap_eq : Ple.map τ.toEmbedding = Tρ := by
          ext z; simp only [Finset.mem_map, Equiv.toEmbedding_apply, Tρ]; constructor
          · rintro ⟨v, hv, rfl⟩
            exact ⟨_, hswap_T0 _ (mem_map.mpr ⟨⟨v, hv⟩, mem_attach _ _, rfl⟩), (hτ_val v hv).symm⟩
          · rintro ⟨q, hq, rfl⟩; obtain ⟨⟨v', hv'⟩, _, he⟩ := mem_map.mp (hswap_T0 q hq)
            exact ⟨v', hv', by rw [hτ_val v' hv', he, Equiv.swap_apply_self]⟩
        have hprev_eq : prevSame S τ u = Tρ.erase (embR w) := by
          have hf : (univ.filter fun v : Fin N ↦ v < u ∧ τ v ∈ S) = Ple.erase u := by
            rw [hPle_er]; ext v; simp [τ, extPerm_mem_iff]
          dsimp only [prevSame]; rw [hf, map_erase, hmap_eq, Equiv.toEmbedding_apply, hτu_eq]
        dsimp only [fL]; change (if (extPerm S rho') (σ u) ∈ S then _ else 0) = _
        rw [ite_eq_left ((extPerm_mem_iff S rho' (σ u)).mpr hσu), hprev_eq, hτu_eq]
      rw [sum_congr rfl hterm_w, ← sum_map T0 embR
        (fun z ↦ log (p.weights (y z) / laplaceWeightOnSet (Tρ.erase z) y (y z)))]
      exact laplace_subset_avg_le ⟨(rho z0).1, mem_map.mpr ⟨z0, mem_map.mpr
        ⟨⟨u, hu_mem⟩, mem_attach _ _, rfl⟩, rfl⟩⟩ y
        (fun z hz ↦ by rcases mem_map.mp hz with ⟨q, _, rfl⟩; exact hp _ (rho q).2)
    have hPle_card : (Ple.card : ℝ) =
        ((univ.filter fun v : Fin N ↦ v < u ∧ σ v ∈ S).card : ℝ) + 1 := by
      rw [← hPle_er, card_erase_of_mem hu_mem, Nat.cast_sub (card_pos.mpr ⟨u, hu_mem⟩),
        Nat.cast_one]; ring
    have hT0_card : T0.card = Ple.card := by simp [T0]
    have hRHS_eq : ∑ rho : PS, fR (extPerm S rho * σ) =
        (Fintype.card PS : ℝ) * (((Fintype.card Y : ℝ) - 1) / T0.card) := by
      rw [sum_congr rfl (fun rho _ ↦ by
        have hfilt : (univ.filter fun v : Fin N ↦ v < u ∧ (extPerm S rho * σ) v ∈ S) =
            univ.filter fun v : Fin N ↦ v < u ∧ σ v ∈ S := by ext v; simp [extPerm_mem_iff]
        change (if (extPerm S rho) (σ u) ∈ S then _ else 0) = _
        rw [ite_eq_left ((extPerm_mem_iff S rho (σ u)).mpr hσu), hfilt, ← hPle_card, ← hT0_card]),
        sum_const, card_univ, nsmul_eq_mul]
    rw [hRHS_eq, ← mul_div_assoc, le_div_iff₀ (hT0_card ▸ Nat.cast_pos.mpr (card_pos.mpr
      ⟨u, hu_mem⟩)), mul_comm _ (T0.card : ℝ)]; exact hswap_sum.trans_le hsum_rho
  · have hnot (rho : PS) : (extPerm S rho * σ) u ∉ S :=
      fun h ↦ hσu ((extPerm_mem_iff S rho (σ u)).mp h)
    rw [sum_congr rfl fun rho _ ↦ ite_eq_right_iff.mpr (hnot rho · |>.elim),
      sum_congr rfl fun rho _ ↦ ite_eq_right_iff.mpr (hnot rho · |>.elim)]

private def permPosSet {N : ℕ} (S : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  univ.filter fun u : Fin N ↦ σ u ∈ S

private lemma permPosSet_card {N : ℕ} (S : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) :
    (permPosSet S σ).card = S.card := by
  rw [← card_map σ.toEmbedding, show (permPosSet S σ).map σ.toEmbedding = S from by
    ext z; simp only [permPosSet, Finset.mem_map, mem_filter, mem_univ, true_and,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ hu, fun hz ↦ ⟨σ.symm z, by simpa using hz, by simp⟩⟩]

private lemma card_filter_lt_orderIsoOfFin {N K : ℕ} (A : Finset (Fin N)) (hA : A.card = K)
    (a : Fin K) : (A.filter (· < (A.orderIsoOfFin hA a).1)).card = a.1 := by
  let e := A.orderIsoOfFin hA
  rw [show (A.filter (· < (e a).1)).card = (Iio a).card from card_bij
    (fun v hv ↦ e.symm ⟨v, (mem_filter.mp hv).1⟩) (fun v hv ↦ mem_Iio.mpr (e.lt_iff_lt.mp
      (by simpa using (mem_filter.mp hv).2 : (e (e.symm ⟨v, (mem_filter.mp hv).1⟩)).1 < (e a).1)))
    (fun _ _ _ _ h ↦ by simpa using congrArg (fun b ↦ (e b).1) h)
    (fun b hb ↦ ⟨(e b).1, mem_filter.mpr
      ⟨(e b).2, Subtype.coe_lt_coe.mpr (e.lt_iff_lt.mpr (mem_Iio.mp hb))⟩,
      by simp⟩), Fin.card_Iio]

private lemma log_gt_two_of_ge16 {N : ℕ} (hN : 16 ≤ N) : 2 < log (N : ℝ) := by
  have he1 : exp 1 < 3 := by linarith [exp_one_lt_d9]
  have he2 : exp 2 = exp 1 * exp 1 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  simpa using log_lt_log (exp_pos 2) (by nlinarith [exp_pos (1 : ℝ)])

private lemma sum_Ico_inv_add_one_le {N K a₀ : ℕ} (hN : 16 ≤ N)
    (ha₀ : a₀ = Nat.floor ((K : ℝ) / log (N : ℝ))) :
    ∑ k ∈ Ico a₀ K, (1 : ℝ) / (k + 1) ≤ 2 + log (log N) := by
  have hlogN := log_gt_two_of_ge16 hN
  have hll : 0 < log (log (N : ℝ)) := log_pos (by linarith)
  have hstep (k : ℕ) (hk : 1 ≤ k) : 1 / ((k : ℝ) + 1) ≤ log (k + 1) - log k := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hl := log_le_sub_one_of_pos (div_pos hk_pos (by positivity : (0 : ℝ) < k + 1))
    rw [log_div hk_pos.ne' (by positivity),
      show (k : ℝ) / (k + 1) - 1 = -(1 / (k + 1)) by field_simp; ring] at hl; linarith
  by_cases hltK : a₀ < K
  · by_cases ha0 : a₀ = 0
    · have hK1 : 1 ≤ K := by omega
      have hK_lt : (K : ℝ) < log N :=
        (div_lt_one (by linarith)).mp (Nat.floor_eq_zero.mp (ha0 ▸ ha₀.symm))
      rw [ha0, show Ico 0 K = insert 0 (Ico 1 K) by ext k; simp; omega, sum_insert (by simp)]
      have hs := (sum_le_sum fun k hk ↦ hstep k (mem_Ico.mp hk).1).trans_eq
        (by simpa [Nat.cast_add, Nat.cast_one] using sum_Ico_sub (fun k : ℕ ↦ log k) hK1)
      have := log_le_log (Nat.cast_pos.mpr hK1) hK_lt.le; norm_num at hs ⊢; linarith
    · have ha1 : 1 ≤ a₀ := by omega
      have ha_pos : (0 : ℝ) < a₀ := Nat.cast_pos.mpr ha1
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
      have hs := (sum_le_sum fun k hk ↦ hstep k (ha1.trans (mem_Ico.mp hk).1)).trans_eq
        (by simpa [Nat.cast_add, Nat.cast_one] using sum_Ico_sub (fun k : ℕ ↦ log k) hltK.le)
      rw [← log_div hK_pos.ne' ha_pos.ne'] at hs
      have hratio : (K : ℝ) / a₀ ≤ 2 * log N := by
        have hfl := Nat.lt_floor_add_one ((K : ℝ) / log N); rw [← ha₀] at hfl
        have ha1_r : (1 : ℝ) ≤ a₀ := by exact_mod_cast ha1
        have hm := mul_le_mul_of_nonneg_right
          (show (K : ℝ) / log N ≤ 2 * a₀ by linarith) (by linarith : 0 ≤ log (N : ℝ))
        rw [div_mul_cancel₀ _ (by linarith)] at hm; rw [div_le_iff₀ ha_pos]; linarith
      linarith [(log_le_log (div_pos hK_pos ha_pos) hratio).trans_eq
        (log_mul two_ne_zero (by linarith)), log_two_lt_d9]
  · rw [Ico_eq_empty hltK, sum_empty]; linarith

private lemma perm_rank_exp_le {N : ℕ} (S : Finset (Fin N)) (hK_pos : 0 < S.card)
    (a : Fin S.card) : ∑ σ : Equiv.Perm (Fin N),
        (((permPosSet S σ).orderIsoOfFin (permPosSet_card S σ) a).1.1 : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (((a.1 : ℝ) + 1) * (N + 1) / S.card) := by
  let K := S.card; have hKN : K ≤ N := by simpa [K] using S.card_le_univ
  let Pcard : ℝ := Fintype.card (Equiv.Perm (Fin N))
  have hPcard_pos : 0 < Pcard := Nat.cast_pos.mpr Fintype.card_pos
  let uRk : Equiv.Perm (Fin N) → Fin N :=
    fun σ ↦ ((permPosSet S σ).orderIsoOfFin (permPosSet_card S σ) a).1
  have hu_val (σ : Equiv.Perm (Fin N)) : ((uRk σ).1 : ℝ) =
      a.1 + ∑ z ∈ Sᶜ, (if σ.symm z < uRk σ then (1 : ℝ) else 0) := by
    let u := uRk σ; have h1 := card_filter_lt_orderIsoOfFin (permPosSet S σ) (permPosSet_card S σ) a
    have h2 : (Iio u).filter (σ · ∈ S) = (permPosSet S σ).filter (· < u) := by
      ext v; simp [permPosSet, and_comm]
    have h3 : ((Iio u).filter fun v ↦ σ v ∉ S).card = (Sᶜ.filter fun z ↦ σ.symm z < u).card :=
      card_bij (fun v _ ↦ σ v) (fun v hv ↦ mem_filter.mpr ⟨mem_compl.mpr (mem_filter.mp hv).2,
          by simpa using mem_Iio.mp (mem_filter.mp hv).1⟩)
        (fun _ _ _ _ h ↦ σ.injective h) (fun z hz ↦ ⟨σ.symm z, mem_filter.mpr
          ⟨mem_Iio.mpr (mem_filter.mp hz).2, by simpa using mem_compl.mp (mem_filter.mp hz).1⟩,
          by simp⟩)
    have hsplit := (card_filter_add_card_filter_not (s := Iio u) (p := (σ · ∈ S))).symm
    rw [Fin.card_Iio, h2, h1, h3] at hsplit
    rw [show ((u.1 : ℕ) : ℝ) = a.1 + ((Sᶜ.filter fun z ↦ σ.symm z < u).card : ℝ) from
      by exact_mod_cast hsplit, card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; rfl
  have hz_prob (z : Fin N) (hz : z ∈ Sᶜ) :
      ∑ σ : Equiv.Perm (Fin N), (if σ.symm z < uRk σ then (1 : ℝ) else 0) =
        Pcard * (((a.1 : ℝ) + 1) / (K + 1)) := by
    have hz_not : z ∉ S := mem_compl.mp hz
    let S' := insert z S; have hS'_card : S'.card = K + 1 := card_insert_of_notMem hz_not
    let rkS' : Equiv.Perm (Fin N) → Fin N → ℕ :=
      fun σ w ↦ (univ.filter fun v : Fin N ↦ v < σ.symm w ∧ σ v ∈ S').card
    have hiff (σ : Equiv.Perm (Fin N)) : σ.symm z < uRk σ ↔ rkS' σ z ≤ a.1 := by
      have hrk_u := card_filter_lt_orderIsoOfFin (permPosSet S σ) (permPosSet_card S σ) a
      have huS : σ (uRk σ) ∈ S :=
        (mem_filter.mp ((permPosSet S σ).orderIsoOfFin (permPosSet_card S σ) a).2).2
      refine ⟨fun hlt ↦ (card_le_card fun v hv ↦ ?_).trans_eq hrk_u, fun hle ↦ ?_⟩
      · rcases mem_filter.mp hv with ⟨_, hvz, hvS'⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ v, (mem_insert.mp hvS').resolve_left
          fun h ↦ hvz.ne (by simpa [h] using (σ.symm_apply_apply v).symm)⟩, hvz.trans hlt⟩
      · by_contra hnot_lt; push Not at hnot_lt
        have hlt_uz : uRk σ < σ.symm z := lt_of_le_of_ne hnot_lt fun h ↦
          hz_not (by have : σ (uRk σ) ∈ S := huS; rwa [h, Equiv.apply_symm_apply] at this)
        have hsub : insert (uRk σ) ((permPosSet S σ).filter (· < uRk σ)) ⊆
            univ.filter fun v : Fin N ↦ v < σ.symm z ∧ σ v ∈ S' := fun v hv ↦ by
          rcases mem_insert.mp hv with rfl | hv'
          · exact mem_filter.mpr ⟨mem_univ _, hlt_uz, mem_insert_of_mem huS⟩
          · rcases mem_filter.mp hv' with ⟨hp, hl⟩
            exact mem_filter.mpr
              ⟨mem_univ _, hl.trans hlt_uz, mem_insert_of_mem (mem_filter.mp hp).2⟩
        have := card_le_card hsub; rw [card_insert_of_notMem (by simp), hrk_u] at this
        dsimp only [rkS'] at hle; omega
    simp_rw [hiff]
    have hswap_w (w : Fin N) (hw : w ∈ S') : ∑ σ, (if rkS' σ z ≤ a.1 then (1 : ℝ) else 0) =
        ∑ σ, (if rkS' σ w ≤ a.1 then (1 : ℝ) else 0) :=
      sum_equiv (Equiv.mulLeft (Equiv.swap z w)) (fun _ ↦ by simp) fun σ _ ↦ by
        have hset : (univ.filter fun v : Fin N ↦
              v < (Equiv.swap z w * σ).symm w ∧ (Equiv.swap z w * σ) v ∈ S') =
            univ.filter fun v : Fin N ↦ v < σ.symm z ∧ σ v ∈ S' := by
          ext v; simp only [mem_filter, mem_univ, true_and, show (Equiv.swap z w * σ).symm w =
            σ.symm z by simp [Equiv.Perm.mul_def], Equiv.Perm.mul_apply]
          by_cases h1 : σ v = z; · simp [h1, hw, mem_insert_self z S, S']
          · by_cases h2 : σ v = w <;> simp [h1, h2, hw, mem_insert_self z S, S',
              Equiv.swap_apply_of_ne_of_ne]
        change (if rkS' σ z ≤ a.1 then (1 : ℝ) else 0) =
          if rkS' (Equiv.swap z w * σ) w ≤ a.1 then 1 else 0
        rw [show rkS' (Equiv.swap z w * σ) w = rkS' σ z from congrArg card hset]
    have hmul_sum : (∑ σ, (if rkS' σ z ≤ a.1 then (1 : ℝ) else 0)) * ((K : ℝ) + 1) =
        ∑ σ, ∑ w ∈ S', (if rkS' σ w ≤ a.1 then (1 : ℝ) else 0) := by
      rw [sum_comm, sum_congr (s₁ := S') rfl fun w hw ↦ (hswap_w w hw).symm,
        sum_const, hS'_card, nsmul_eq_mul]; push_cast; ring
    have hcount_w (σ : Equiv.Perm (Fin N)) :
        ∑ w ∈ S', (if rkS' σ w ≤ a.1 then (1 : ℝ) else 0) = a.1 + 1 := by
      have hposS'_card : (permPosSet S' σ).card = K + 1 := by rw [permPosSet_card, hS'_card]
      let e' := (permPosSet S' σ).orderIsoOfFin hposS'_card
      rw [show ∑ w ∈ S', (if rkS' σ w ≤ a.1 then (1 : ℝ) else 0) =
          ∑ b : Fin (K + 1), (if b.1 ≤ a.1 then (1 : ℝ) else 0) from (sum_bij
        (fun (b : Fin (K + 1)) _ ↦ σ (e' b).1) (fun b _ ↦ (mem_filter.mp (e' b).2).2)
        (fun _ _ _ _ h ↦ e'.injective (Subtype.ext (σ.injective h)))
        (fun w hw ↦ ⟨e'.symm ⟨σ.symm w, mem_filter.mpr ⟨mem_univ _, by simpa using hw⟩⟩,
          mem_univ _, by simp⟩) fun b _ ↦ by
          have h1 : rkS' σ (σ (e' b).1) = ((permPosSet S' σ).filter (· < (e' b).1)).card := by
            dsimp only [rkS']; rw [Equiv.symm_apply_apply]; congr 1; ext v
            simp [permPosSet, and_comm]
          rw [h1, card_filter_lt_orderIsoOfFin (permPosSet S' σ) hposS'_card b]).symm,
        sum_boole, show univ.filter (fun b : Fin (K + 1) ↦ b.1 ≤ a.1) =
          Iic ⟨a.1, Nat.lt_succ_of_lt a.2⟩ by ext; simp [Fin.le_iff_val_le_val],
        Fin.card_Iic, Nat.cast_add, Nat.cast_one]
    rw [mul_div_assoc', eq_div_iff_mul_eq (by positivity : (0 : ℝ) < K + 1).ne', hmul_sum]
    simp_rw [hcount_w]; rw [sum_const, card_univ, nsmul_eq_mul]
  change ∑ σ, ((uRk σ).1 : ℝ) ≤ _; simp_rw [hu_val]
  rw [sum_add_distrib, sum_comm, sum_congr rfl hz_prob, sum_const, card_univ,
    nsmul_eq_mul, sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, Nat.cast_sub hKN]
  have halg : (a.1 : ℝ) + (N - K) * (((a.1 : ℝ) + 1) / (K + 1)) ≤
      ((a.1 : ℝ) + 1) * (N + 1) / K := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hK_pos)]
    have hclear : ((a.1 : ℝ) + (N - K) * (((a.1 : ℝ) + 1) / (K + 1))) * K * (K + 1) =
        K * (((a.1 : ℝ) + 1) * N - K + a.1) := by
      field_simp [(by positivity : (0 : ℝ) < K + 1).ne']; ring
    nlinarith [show (a.1 : ℝ) < K by exact_mod_cast a.2]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left halg hPcard_pos.le)

private lemma singleGroup_perm_laplace_bound {N : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (hN : 16 ≤ N) (M : ℕ) (hM1 : 1 ≤ M) (hM_ge : (N : ℝ) / (2 * sqrt (log N)) ≤ M)
    (S : Finset (Fin N)) (y : Fin N → Y) {p : StdSimplex ℝ Y}
    (hp : ∀ z ∈ S, 0 < p.weights (y z)) :
    (1 / (Fintype.card (Equiv.Perm (Fin N)) : ℝ)) * ∑ σ : Equiv.Perm (Fin N), ∑ u : Fin N,
        (if M ≤ u.1 ∧ σ u ∈ S then
          log (p.weights (y (σ u)) / laplaceWeightOnSet (prevSame S σ u) y (y (σ u))) else 0) ≤
      ((Fintype.card Y : ℝ) - 1) * (6 + log (log N)) := by
  let m : ℝ := Fintype.card Y; let Pcard : ℝ := Fintype.card (Equiv.Perm (Fin N))
  have hm_sub : 0 ≤ m - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have hlogN_gt2 := log_gt_two_of_ge16 hN
  have hll : 0 < log (log (N : ℝ)) := log_pos (by linarith)
  have hPcard_pos : 0 < Pcard := Nat.cast_pos.mpr Fintype.card_pos
  have hstep1 : ∑ σ : Equiv.Perm (Fin N), ∑ u : Fin N, (if M ≤ u.1 ∧ σ u ∈ S then
        log (p.weights (y (σ u)) / laplaceWeightOnSet (prevSame S σ u) y (y (σ u))) else 0) ≤
      ∑ σ : Equiv.Perm (Fin N), ∑ u : Fin N, (if M ≤ u.1 ∧ σ u ∈ S then (m - 1) /
        (((univ.filter fun v : Fin N ↦ v < u ∧ σ v ∈ S).card : ℝ) + 1) else 0) := by
    rw [sum_comm]; (conv_rhs => rw [sum_comm])
    refine Finset.sum_le_sum (s := (univ : Finset (Fin N))) fun u _ ↦ ?_
    by_cases hMu : M ≤ u.1 <;> [simpa [hMu, m] using perm_step_laplace_le S y hp u; simp [hMu]]
  let K := S.card; rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
  · rw [card_eq_zero.mp hK0]
    simp only [notMem_empty, and_false, ↓reduceIte, sum_const_zero, mul_zero]; positivity
  let uRk : Equiv.Perm (Fin N) → Fin K → Fin N :=
    fun σ a ↦ ((permPosSet S σ).orderIsoOfFin (permPosSet_card S σ) a).1
  have hreindex (σ : Equiv.Perm (Fin N)) : ∑ u, (if M ≤ u.1 ∧ σ u ∈ S then (m - 1) /
        (((univ.filter fun v : Fin N ↦ v < u ∧ σ v ∈ S).card : ℝ) + 1) else 0) =
      ∑ a : Fin K, (if M ≤ (uRk σ a).1 then (m - 1) / (a.1 + 1) else 0) := by
    let e := (permPosSet S σ).orderIsoOfFin (permPosSet_card S σ)
    rw [show ∑ u, (if M ≤ u.1 ∧ σ u ∈ S then (m - 1) /
          (((univ.filter fun v : Fin N ↦ v < u ∧ σ v ∈ S).card : ℝ) + 1) else 0) =
        ∑ u ∈ permPosSet S σ, (if M ≤ u.1 then
          (m - 1) / ((((permPosSet S σ).filter (· < u)).card : ℝ) + 1) else 0) by
      rw [permPosSet, sum_filter]; refine sum_congr rfl fun u _ ↦ ?_
      by_cases huS : σ u ∈ S <;> by_cases hMu : M ≤ u.1 <;>
        simp only [huS, hMu, and_self, and_false, false_and, ↓reduceIte]
      congr 3; exact congrArg card (by ext v; simp [and_comm])]
    exact (sum_bij (fun (a : Fin K) _ ↦ (e a).1) (fun a _ ↦ (e a).2)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun u hu ↦ ⟨e.symm ⟨u, hu⟩, mem_univ _,
        by simp⟩) fun a _ ↦ by dsimp only [uRk]; rw [card_filter_lt_orderIsoOfFin _ _ a]).symm
  let a₀ := Nat.floor ((K : ℝ) / log N); have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hK_pos_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hcomb : (1 / Pcard) * ∑ σ : Equiv.Perm (Fin N), ∑ u : Fin N, (if M ≤ u.1 ∧ σ u ∈ S then
        (m - 1) / (((univ.filter fun v : Fin N ↦ v < u ∧ σ v ∈ S).card : ℝ) + 1) else 0) ≤
      ∑ a : Fin K, ((m - 1) / (a.1 + 1)) *
        (if a.1 < a₀ then ((a.1 : ℝ) + 1) * (N + 1) / (M * K) else 1) := by
    simp_rw [hreindex]; rw [sum_comm, mul_sum]; refine sum_le_sum fun a _ ↦ ?_
    rw [show ∑ i, (if M ≤ (uRk i a).1 then (m - 1) / (a.1 + 1) else 0) =
        ((m - 1) / (a.1 + 1)) * ∑ i, (if M ≤ (uRk i a).1 then (1 : ℝ) else 0) from by
      rw [mul_sum]; exact sum_congr rfl fun σ _ ↦ by split_ifs <;> ring,
      ← mul_assoc, mul_comm (1 / Pcard), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hm_sub (by positivity)); split_ifs with ha
    · have hsum_m : (∑ σ, if M ≤ (uRk σ a).1 then (1 : ℝ) else 0) ≤
          (∑ σ, ((uRk σ a).1 : ℝ)) / M := by
        rw [sum_div]; refine sum_le_sum fun σ _ ↦ ?_
        split_ifs with hM; · rw [le_div_iff₀ hM_pos, one_mul]; exact_mod_cast hM
        · exact div_nonneg (Nat.cast_nonneg _) hM_pos.le
      have hm := mul_le_mul_of_nonneg_left (hsum_m.trans (div_le_div_of_nonneg_right
        (perm_rank_exp_le S hK_pos a) hM_pos.le)) (div_nonneg zero_le_one hPcard_pos.le)
      rwa [show (1 / Pcard) * (Pcard * (((a.1 : ℝ) + 1) * (N + 1) / K) / M) = ((a.1 : ℝ) + 1) *
        (N + 1) / (M * K) by field_simp [hPcard_pos.ne', hM_pos.ne', hK_pos_r.ne']] at hm
    · have hsum_1 : (∑ σ, if M ≤ (uRk σ a).1 then (1 : ℝ) else 0) ≤ Pcard := by
        rw [sum_boole]; exact Nat.cast_le.mpr ((card_filter_le univ _).trans_eq card_univ)
      have hm := mul_le_mul_of_nonneg_left hsum_1 (div_nonneg zero_le_one hPcard_pos.le)
      rwa [one_div_mul_cancel hPcard_pos.ne'] at hm
  have hsplit_a : ∑ a : Fin K, ((m - 1) / (a.1 + 1)) *
        (if a.1 < a₀ then ((a.1 : ℝ) + 1) * (N + 1) / (M * K) else 1) ≤
      (m - 1) * (6 + log (log N)) := by
    simp_rw [show ∀ a : Fin K, ((m - 1) / (a.1 + 1)) * (if a.1 < a₀ then ((a.1 : ℝ) + 1) *
        (N + 1) / (M * K) else 1) = (if a.1 < a₀ then (m - 1) * (N + 1) / (M * K) else 0) +
          (if a₀ ≤ a.1 then (m - 1) * (1 / (a.1 + 1)) else 0) from fun a ↦ by
      have ha1_pos : (0 : ℝ) < a.1 + 1 := by positivity
      by_cases hlt : a.1 < a₀
      · simp only [hlt, not_le.mpr hlt, ↓reduceIte, add_zero]
        field_simp [ha1_pos.ne', hM_pos.ne', hK_pos_r.ne']
      · simp only [hlt, not_lt.mp hlt, ↓reduceIte, zero_add]; ring, sum_add_distrib]
    have hhead : ∑ a : Fin K, (if a.1 < a₀ then (m - 1) * (N + 1) / (M * K) else 0) ≤
        (m - 1) * 4 := by
      have hcard_lt : ((univ.filter fun a : Fin K ↦ a.1 < a₀).card : ℝ) ≤ a₀ := by
        simpa using (card_le_card_of_injOn (fun a : Fin K ↦ a.1)
          (s := univ.filter fun a : Fin K ↦ a.1 < a₀) (t := range a₀)
          (fun _ ha ↦ mem_range.mpr (mem_filter.mp ha).2) (fun _ _ _ _ h ↦ Fin.ext h))
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_right (hcard_lt.trans (Nat.floor_le (div_nonneg hK_pos_r.le
        (by linarith : 0 ≤ log N)))) (show 0 ≤ (m - 1) * (N + 1) / (M * K) by positivity)
      rw [show ((K : ℝ) / log N) * ((m - 1) * (N + 1) / (M * K)) = (m - 1) * ((N + 1) / (M *
        log N)) by field_simp [hK_pos_r.ne', hM_pos.ne', (by linarith : log (N : ℝ) ≠ 0)]] at h1
      have hratio4 : ((N : ℝ) + 1) / (M * log N) ≤ 4 := by
        rw [div_le_iff₀ (mul_pos hM_pos (by linarith))]
        have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
        have hsp : (0 : ℝ) < sqrt (log N) := by positivity
        have hm2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hM_ge) hsp.le
        nlinarith [mul_self_sqrt (by linarith : 0 ≤ log N),
          show 1 < sqrt (log N) by rw [lt_sqrt zero_le_one]; linarith]
      nlinarith
    have htail : ∑ a : Fin K, (if a₀ ≤ a.1 then (m - 1) * (1 / (a.1 + 1)) else 0) ≤
        (m - 1) * (2 + log (log N)) := by
      rw [← sum_filter, ← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hm_sub
      rw [show ∑ a ∈ univ.filter (fun a : Fin K ↦ a₀ ≤ a.1), (1 : ℝ) / (a.1 + 1) =
          ∑ k ∈ Ico a₀ K, (1 : ℝ) / (k + 1) from
        sum_bij (fun a _ ↦ a.1) (fun a ha ↦ mem_Ico.mpr ⟨(mem_filter.mp ha).2, a.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, (mem_Ico.mp hk).2⟩,
            mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hk).1⟩, rfl⟩) (fun _ _ ↦ rfl)]
      exact sum_Ico_inv_add_one_le hN rfl
    linarith
  exact ((mul_le_mul_of_nonneg_left hstep1 (div_nonneg zero_le_one hPcard_pos.le)).trans
    hcomb).trans hsplit_a

private def mkLaplaceSimplex {N M r : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (hMN : M + r ≤ N) (hM1 : 1 ≤ M) (σ : Equiv.Perm (Fin N)) (warm : Fin M → Y)
    (s : Finset (Fin N)) (k : Fin r) (hist : Fin k.1 → Y) : StdSimplex ℝ Y := by
  classical
  let u : Fin N := ⟨M + k.1, by omega⟩
  let prev := univ.filter fun v : Fin N ↦ v.1 < u.1 ∧ (σ v ∈ s ↔ σ u ∈ s)
  let lbl : Fin N → Y := fun v ↦ if hv : v.1 < M then warm ⟨v.1, hv⟩
    else if hk : v.1 - M < k.1 then hist ⟨v.1 - M, hk⟩ else warm ⟨0, hM1⟩
  exact mkStdSimplex
    (fun b ↦ (((prev.filter fun v ↦ lbl v = b).card : ℝ) + 1) / (prev.card + Fintype.card Y))
    (fun b ↦ by positivity) (by
      have hm_pos : (0 : ℝ) < prev.card + Fintype.card Y := by
        have := Nat.cast_pos (α := ℝ).mpr (Fintype.card_pos (α := Y)); positivity
      rw [← sum_div, div_eq_iff hm_pos.ne', one_mul, sum_add_distrib, sum_const, card_univ,
        nsmul_eq_mul, mul_one, ← Nat.cast_sum]
      simpa using congrArg (Nat.cast (R := ℝ)) (card_eq_sum_card_fiberwise (f := lbl) (s := prev)
        (t := univ) (fun _ _ ↦ mem_univ _)).symm)

private lemma mkLaplaceSimplex_weights_eq {N M r : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (hMN : M + r ≤ N) (hM1 : 1 ≤ M) (σ : Equiv.Perm (Fin N)) (y : Fin N → Y)
    (s : Finset (Fin N)) (k : Fin r) :
    let u : Fin N := ⟨M + k.1, by omega⟩; let S := if σ u ∈ s then s else sᶜ
    (mkLaplaceSimplex hMN hM1 σ (fun i : Fin M ↦ y (σ ⟨i.1, by omega⟩)) s k
      (seqPrefix (fun j : Fin r ↦ y (σ ⟨M + j.1, by omega⟩)) k)).weights (y (σ u)) =
      laplaceWeightOnSet (prevSame S σ u) y (y (σ u)) := by
  classical
  dsimp only [mkLaplaceSimplex, laplaceWeightOnSet]; rw [mkStdSimplex_weights_apply]
  have hS_iff : ∀ v : Fin N, σ v ∈ (if σ ⟨M + k.1, by omega⟩ ∈ s then s else sᶜ) ↔
      (σ v ∈ s ↔ σ ⟨M + k.1, by omega⟩ ∈ s) := fun v ↦ by split_ifs with hu <;> simp [hu]
  have hprev_eq : (univ.filter fun v : Fin N ↦ v.1 < (⟨M + k.1, by omega⟩ : Fin N).1 ∧
        (σ v ∈ s ↔ σ ⟨M + k.1, by omega⟩ ∈ s)).map σ.toEmbedding =
      prevSame (if σ ⟨M + k.1, by omega⟩ ∈ s then s else sᶜ) σ ⟨M + k.1, by omega⟩ := by
    dsimp only [prevSame]; congr 1; ext v; simp [hS_iff, Fin.lt_def]
  rw [← hprev_eq, card_map]; congr 2; congr 1
  have hlbl (v : Fin N) (hlt : v.1 < M + k.1) :
      (if hv : v.1 < M then y (σ ⟨v.1, by omega⟩) else
        if hk : v.1 - M < k.1 then seqPrefix (fun j : Fin r ↦ y (σ ⟨M + j.1, by omega⟩)) k
          ⟨v.1 - M, hk⟩ else y (σ ⟨0, by omega⟩)) = y (σ v) := by
    by_cases h1 : v.1 < M; · simp [h1, show (⟨v.1, by omega⟩ : Fin N) = v from Fin.ext rfl]
    · have hk : v.1 - M < k.1 := by omega
      simp [h1, hk, show (⟨M + (v.1 - M), by omega⟩ : Fin N) = v from Fin.ext (by simp; omega)]
  exact card_bij (fun v _ ↦ σ v) (fun v hv ↦ let ⟨hv1, hv2⟩ := mem_filter.mp hv
      mem_filter.mpr ⟨Finset.mem_map.mpr ⟨v, hv1, rfl⟩,
        (hlbl v (mem_filter.mp hv1).2.1).symm.trans hv2⟩)
    (fun _ _ _ _ h ↦ σ.injective h) (fun z hz ↦ by
      rcases mem_filter.mp hz with ⟨hz1, hz2⟩; rcases Finset.mem_map.mp hz1 with ⟨v, hv1, rfl⟩
      exact ⟨v, mem_filter.mpr ⟨hv1, (hlbl v (mem_filter.mp hv1).2.1).trans hz2⟩, rfl⟩)

private lemma mkLaplaceSimplex_weights_pos {N M r : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (hMN : M + r ≤ N) (hM1 : 1 ≤ M) (σ : Equiv.Perm (Fin N)) (warm : Fin M → Y)
    (s : Finset (Fin N)) (k : Fin r) (hist : Fin k.1 → Y) (b : Y) :
    0 < (mkLaplaceSimplex hMN hM1 σ warm s k hist).weights b := by
  classical dsimp only [mkLaplaceSimplex]; rw [mkStdSimplex_weights_apply]
  have : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos; positivity

private def blockIdx {N : ℕ} (M r : ℕ) (hr1 : 1 ≤ r) (u : Fin N) : Fin r :=
  if h : M ≤ u.1 ∧ u.1 - M < r then ⟨u.1 - M, h.2⟩ else ⟨0, hr1⟩

private lemma card_perm_ge_ge {N M : ℕ} (hMN : M ≤ N) (t : Fin N) :
    (univ.filter fun σ : Equiv.Perm (Fin N) ↦ M ≤ (σ.symm t).1).card =
      (N - M) * (N - 1).factorial := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos; · exact t.elim0
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
  have h1 : (univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦ M ≤ (σ.symm t).1).card =
      (univ.filter fun p : Fin (n + 1) × Equiv.Perm (Fin n) ↦ M ≤ p.1.1).card :=
    card_bij (fun σ _ ↦ Equiv.Perm.decomposeFin (σ.symm * Equiv.swap 0 t))
      (fun σ h ↦ mem_filter.mpr ⟨mem_univ _, by
        have hs0 := congrArg (· 0) (Equiv.Perm.decomposeFin.symm_apply_apply
          (σ.symm * Equiv.swap 0 t))
        rw [Equiv.Perm.decomposeFin_symm_apply_zero] at hs0; rw [hs0]; simpa using
          (mem_filter.mp h).2⟩)
      (fun _ _ _ _ h ↦ Equiv.symm_bijective.injective
        (mul_right_cancel (Equiv.Perm.decomposeFin.injective h)))
      (fun ⟨p, e⟩ h ↦ ⟨(Equiv.Perm.decomposeFin.symm (p, e) * Equiv.swap 0 t).symm,
        mem_filter.mpr ⟨mem_univ _, by
          simpa [Equiv.Perm.decomposeFin_symm_apply_zero] using (mem_filter.mp h).2⟩,
        by simp [mul_assoc]⟩)
  rw [h1, show (univ.filter fun p : Fin (n + 1) × Equiv.Perm (Fin n) ↦ M ≤ p.1.1) =
      (univ.filter fun p : Fin (n + 1) ↦ M ≤ p.1) ×ˢ univ by ext; simp,
    card_product, card_univ, Fintype.card_perm, Fintype.card_fin]
  have hlt : (univ.filter fun p : Fin (n + 1) ↦ p.1 < M).card = M :=
    (card_bij (fun p hp ↦ (⟨p.1, (mem_filter.mp hp).2⟩ : Fin M)) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun i _ ↦ ⟨⟨i.1, i.2.trans_le hMN⟩,
        mem_filter.mpr ⟨mem_univ _, i.2⟩, rfl⟩)).trans (by simp)
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1))))
    (p := fun p : Fin (n + 1) ↦ p.1 < M)
  rw [hlt, card_univ, Fintype.card_fin] at hsum
  have hK : (univ.filter fun p : Fin (n + 1) ↦ M ≤ p.1).card = n + 1 - M := by
    rw [show (univ.filter fun p : Fin (n + 1) ↦ M ≤ p.1) =
      univ.filter fun p : Fin (n + 1) ↦ ¬ p.1 < M by ext; simp [not_lt]]; omega
  rw [hK]; simp

private lemma warmStart_bounds_ge16 {N : ℕ} (hN : 16 ≤ N) :
    let M := Nat.floor ((N : ℝ) / sqrt (log N))
    2 < log (N : ℝ) ∧ 1 < sqrt (log N) ∧ 1 ≤ M ∧ M < N ∧ (N : ℝ) / (2 * sqrt (log N)) ≤ M := by
  have hlogN_gt2 := log_gt_two_of_ge16 hN; have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrt_gt1 : 1 < sqrt (log N) := by rw [lt_sqrt zero_le_one]; linarith
  let M := Nat.floor ((N : ℝ) / sqrt (log N))
  have hM_le : (M : ℝ) ≤ (N : ℝ) / sqrt (log N) := Nat.floor_le (by positivity)
  have hM_ge : (N : ℝ) / (2 * sqrt (log N)) ≤ M := by
    have h1 : 1 ≤ (N : ℝ) / (2 * sqrt (log N)) := by
      rw [one_le_div (by positivity)]
      have hsq : sqrt (log N) ≤ log N := by nlinarith [mul_self_sqrt (by linarith : 0 ≤ log N)]
      have hlog := log_le_sub_one_of_pos (show 0 < (N : ℝ) / 2 by linarith)
      rw [log_div (by linarith) two_ne_zero] at hlog; linarith [log_two_lt_d9]
    linarith [Nat.lt_floor_add_one ((N : ℝ) / sqrt (log N)),
      show (N : ℝ) / (2 * sqrt (log N)) = ((N : ℝ) / sqrt (log N)) / 2 by ring]
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hM_ge; linarith [show (0 : ℝ) < N / (2 * sqrt (log N)) by positivity]
  exact ⟨hlogN_gt2, hsqrt_gt1, hM1, (Nat.cast_lt (α := ℝ)).mp (hM_le.trans_lt
    ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [show (0 : ℝ) < N by positivity]))), hM_ge⟩

private lemma twoGroupWarmStart_ge16 {N : ℕ} {X Y : Type*} [Fintype Y] [Nonempty Y]
    (hN : 16 ≤ N) {d : ℕ} {𝒢 : Set (Set X)} (h𝒢 : 𝒢.Nonempty) (hvc : HasVCDimLe 𝒢 d)
    {x : Fin N → X} (hx : Function.Injective x) :
    let M := Nat.floor ((N : ℝ) / sqrt (log N))
    minimaxLooRegretReal x (twoGroupProbClass (Y := Y) 𝒢) ≤
      ((d : ℝ) * log (N + 1) + 2 * ((Fintype.card Y : ℝ) - 1) * (6 + log (log N))) /
        ((N - M : ℕ) : ℝ) := by
  classical
  let m : ℝ := Fintype.card Y
  obtain ⟨hlogN_gt2, _, hM1, hM_lt_N, hM_ge⟩ := warmStart_bounds_ge16 hN
  let M := Nat.floor ((N : ℝ) / sqrt (log N)); let r := N - M; have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1; have hMN : M + r ≤ N := by omega
  let E := tupleTrace 𝒢 x; have hE : E.Nonempty := tupleTrace_nonempty_iff.mpr h𝒢
  let P_t : Fin N → Finset (Equiv.Perm (Fin N)) :=
    fun t ↦ univ.filter fun σ : Equiv.Perm (Fin N) ↦ M ≤ (σ.symm t).1
  have hP_card : ∀ t, (P_t t).card = r * (N - 1).factorial := fun t ↦ card_perm_ge_ge hM_lt_N.le t
  have hP_ne : ∀ t, (P_t t).Nonempty := fun t ↦ by rw [← card_pos, hP_card t]; positivity
  let qStep : Fin N → (Fin (N - 1) → X × Y) → Equiv.Perm (Fin N) → StdSimplex ℝ Y :=
    fun t w σ ↦ let k := blockIdx M r hr1 (σ.symm t)
      let recLbl := fun u : Fin N ↦ if hne : σ u = t then (w ⟨0, by omega⟩).2
        else recoverLabelOutside w t (σ u) hne
      expWeightsMixture E (mkLaplaceSimplex hMN hM1 σ (fun i : Fin M ↦ recLbl ⟨i.1, by omega⟩))
        k (fun j : Fin k.1 ↦ recLbl ⟨M + j.1, by omega⟩)
  let qLoo : LooLearner N X Y := fun xTest w ↦ let t := recoverTestIdx (by omega) x xTest
    mkStdSimplex (fun b ↦ (∑ σ ∈ P_t t, (qStep t w σ).weights b) / (P_t t).card)
      (fun b ↦ div_nonneg (sum_nonneg fun σ _ ↦ (qStep t w σ).weights_nonneg b)
        (Nat.cast_nonneg _))
      (by have hP_pos : (0 : ℝ) < (P_t t).card := Nat.cast_pos.mpr (card_pos.mpr (hP_ne t))
          rw [← sum_div, div_eq_iff hP_pos.ne', one_mul, Finset.sum_comm]
          exact (sum_congr rfl fun σ _ ↦ (qStep t w σ).total.symm ▸
            (Finsupp.sum_fintype _ _ (fun _ ↦ rfl)).symm).trans (by simp))
  have hm1 : 0 ≤ m - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have hll0 : 0 ≤ log (log (N : ℝ)) := log_nonneg (by linarith)
  have hnum0 : 0 ≤ (d : ℝ) * log (N + 1) + 2 * (m - 1) * (6 + log (log N)) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith))) (by positivity)
  rw [minimaxLooRegretReal_def]; refine toReal_le_of_le_coe (div_nonneg hnum0 hr_pos.le) ?_
  rw [minimaxLooRegret_def]; refine iInf_le_of_le qLoo ?_
  rw [worstCaseLooRegret_def, iSup_le_iff]; intro y
  let yM : Equiv.Perm (Fin N) → Fin M → Y := fun σ i ↦ y (σ ⟨i.1, by omega⟩)
  let yR : Equiv.Perm (Fin N) → Fin r → Y := fun σ k ↦ y (σ ⟨M + k.1, by omega⟩)
  let mix := fun σ ↦ expWeightsMixture E (mkLaplaceSimplex hMN hM1 σ (yM σ))
  rw [looRegret_def, sSup_le_iff]; rintro _ ⟨θ, hθ, rfl⟩
  rcases mem_twoGroupProbClass_iff.mp hθ with ⟨G, hG, p₀, p₁, hθ_eq⟩
  by_cases hθ_pos : ∀ t : Fin N, 0 < (θ (x t)).weights (y t)
  swap
  · push Not at hθ_pos; rcases hθ_pos with ⟨t, ht⟩
    dsimp only; rw [hypLooRegret_eq_bot_of_zero (by omega) x y θ qLoo
      ⟨t, le_antisymm ht ((θ (x t)).weights_nonneg (y t))⟩]; exact bot_le
  have hq_eq (t : Fin N) (σ : Equiv.Perm (Fin N)) (hσ : σ ∈ P_t t) :
      qStep t (leaveOneOut (pairedSeq x y) t) σ = mix σ (blockIdx M r hr1 (σ.symm t))
        (seqPrefix (yR σ) (blockIdx M r hr1 (σ.symm t))) := by
    have hmem := (mem_filter.mp hσ).2
    have hne : ∀ v : Fin N, v.1 < (σ.symm t).1 → σ v ≠ t := fun v hv h ↦ by
      have := congrArg (fun w ↦ (σ.symm w).1) h; rw [Equiv.symm_apply_apply] at this; omega
    have hbk : (blockIdx M r hr1 (σ.symm t)).1 = (σ.symm t).1 - M := by
      have := (σ.symm t).2; dsimp only [blockIdx]; rw [dite_eq_left ⟨hmem, by omega⟩]
    dsimp only [qStep, mix]; congr 1
    · congr 1; ext i; rw [dite_eq_right (hne _ (by dsimp; omega)), recoverLabelOutside_eq]
    · funext j; rw [dite_eq_right (hne _ (by have := j.2; dsimp at hbk ⊢; omega)),
        recoverLabelOutside_eq, seqPrefix_apply]
  have hmix_pos (σ : Equiv.Perm (Fin N)) (k : Fin r) :
      0 < (mix σ k (seqPrefix (yR σ) k)).weights (y (σ ⟨M + k.1, by omega⟩)) :=
    expWeightsMixture_weights_pos hE
      (fun _ _ _ _ _ ↦ mkLaplaceSimplex_weights_pos hMN hM1 σ (yM σ) _ _ _ _) k _ _
  have hq_val (t : Fin N) : 0 < (qLoo (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) ∧
      log ((θ (x t)).weights (y t) / (qLoo (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t)) ≤
        (∑ σ ∈ P_t t, log ((θ (x t)).weights (y t) / (mix σ (blockIdx M r hr1 (σ.symm t))
          (seqPrefix (yR σ) (blockIdx M r hr1 (σ.symm t)))).weights (y t))) / (P_t t).card := by
    rw [show (qLoo (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) =
        (∑ σ ∈ P_t t, (mix σ (blockIdx M r hr1 (σ.symm t))
          (seqPrefix (yR σ) (blockIdx M r hr1 (σ.symm t)))).weights (y t)) / (P_t t).card by
      dsimp only [qLoo]; rw [recoverTestIdx_eq (by omega : 1 ≤ N) hx t, mkStdSimplex_weights_apply]
      exact congrArg (· / _) (sum_congr rfl fun σ hσ ↦ by rw [hq_eq t σ hσ])]
    refine log_div_avg_le_avg_log_div (hP_ne t) (hθ_pos t) fun σ hσ ↦ ?_
    have hlt : (σ.symm t).1 - M < r := by have := (σ.symm t).2; omega
    have hu_eq : σ ⟨M + ((σ.symm t).1 - M), by omega⟩ = t := by
      have hmem := (mem_filter.mp hσ).2
      rw [show (⟨M + ((σ.symm t).1 - M), by omega⟩ : Fin N) = σ.symm t by ext; simp; omega,
        Equiv.apply_symm_apply]
    rw [show blockIdx M r hr1 (σ.symm t) = ⟨(σ.symm t).1 - M, hlt⟩ by
      dsimp only [blockIdx]; rw [dite_eq_left ⟨(mem_filter.mp hσ).2, hlt⟩]]
    simpa [hu_eq] using hmix_pos σ ⟨(σ.symm t).1 - M, hlt⟩
  dsimp only; rw [hypLooRegret_eq_coe_of_pos (by omega) x y θ qLoo hθ_pos (fun t ↦ (hq_val t).1),
    ← EReal.coe_mul, EReal.coe_le_coe_iff]
  let g_pair : Fin N → Equiv.Perm (Fin N) → ℝ := fun t σ ↦
    log ((θ (x t)).weights (y t) / (mix σ (blockIdx M r hr1 (σ.symm t))
      (seqPrefix (yR σ) (blockIdx M r hr1 (σ.symm t)))).weights (y t))
  let Pcard_r : ℝ := r * (N - 1).factorial
  have hPcard_pos : 0 < Pcard_r := by have := Nat.factorial_pos (N - 1); positivity
  have hN_fac : (N : ℝ) * Pcard_r = r * Fintype.card (Equiv.Perm (Fin N)) := by
    rw [Fintype.card_perm, Fintype.card_fin, show N.factorial = N * (N - 1).factorial by
      cases N with | zero => omega | succ n => simpa using Nat.factorial_succ n, Nat.cast_mul]
    dsimp only [Pcard_r]; ring
  have hdouble : ∑ t : Fin N, (∑ σ ∈ P_t t, g_pair t σ) / (P_t t).card =
      (1 / Pcard_r) * ∑ σ, ∑ k : Fin r, g_pair (σ ⟨M + k.1, by omega⟩) σ := by
    rw [show ∑ t, (∑ σ ∈ P_t t, g_pair t σ) / (P_t t).card =
        (1 / Pcard_r) * ∑ t, ∑ σ ∈ P_t t, g_pair t σ from by
      rw [mul_sum]; exact sum_congr rfl fun t _ ↦ by rw [hP_card t, Nat.cast_mul]; ring]
    congr 1; simp_rw [P_t, sum_filter]; rw [sum_comm]; refine sum_congr rfl fun σ _ ↦ ?_
    rw [← sum_filter]; exact sum_bij
      (fun t _ ↦ ⟨(σ.symm t).1 - M, by have := (σ.symm t).2; omega⟩) (fun _ _ ↦ mem_univ _)
      (fun t₁ h1 t₂ h2 h ↦ by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2
        have hv := congrArg Fin.val h; dsimp at hv; exact σ.symm.injective (Fin.ext (by omega)))
      (fun k _ ↦ ⟨σ ⟨M + k.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
        rw [Equiv.symm_apply_apply]; exact Nat.le_add_right M k.1⟩, by ext; simp⟩)
      (fun t ht ↦ by
        have hm := (mem_filter.mp ht).2
        rw [show (⟨M + ((σ.symm t).1 - M), by omega⟩ : Fin N) = σ.symm t by ext; simp; omega,
          Equiv.apply_symm_apply])
  let sStar : Finset (Fin N) := by classical exact univ.filter fun v : Fin N ↦ x v ∈ G
  have hsStar : sStar ∈ E := filter_mem_tupleTrace hG x
  have hp_pos_G : ∀ z ∈ sStar, 0 < p₁.weights (y z) := fun z hz ↦ by
    simpa [sStar, (mem_filter.mp hz).2, hθ_eq] using hθ_pos z
  have hp_pos_Gc : ∀ z ∈ sStarᶜ, 0 < p₀.weights (y z) := fun z hz ↦ by
    have hzG : x z ∉ G := fun h' ↦ mem_compl.mp hz (mem_filter.mpr ⟨mem_univ z, h'⟩)
    simpa [hzG, hθ_eq] using hθ_pos z
  have hσ_bound (σ : Equiv.Perm (Fin N)) : ∑ k : Fin r, g_pair (σ ⟨M + k.1, by omega⟩) σ ≤
      log E.card +
        (∑ u : Fin N, if M ≤ u.1 ∧ σ u ∈ sStar then log (p₁.weights (y (σ u)) /
          laplaceWeightOnSet (prevSame sStar σ u) y (y (σ u))) else 0) +
        (∑ u : Fin N, if M ≤ u.1 ∧ σ u ∈ sStarᶜ then log (p₀.weights (y (σ u)) /
          laplaceWeightOnSet (prevSame sStarᶜ σ u) y (y (σ u))) else 0) := by
    have hreg := expWeightsMixture_regret_le hE (p := mkLaplaceSimplex hMN hM1 σ (yM σ))
      (fun s _ k hist b ↦ mkLaplaceSimplex_weights_pos hMN hM1 σ (yM σ) s k hist b) (yR σ) hsStar
    let lapTerm : Finset (Fin N) → StdSimplex ℝ Y → Fin N → ℝ := fun S p u ↦
      if σ u ∈ S then log (p.weights (y (σ u)) / laplaceWeightOnSet (prevSame S σ u) y (y (σ u)))
      else 0
    have hterm_g (k : Fin r) : g_pair (σ ⟨M + k.1, by omega⟩) σ =
        lapTerm sStar p₁ ⟨M + k.1, by omega⟩ + lapTerm sStarᶜ p₀ ⟨M + k.1, by omega⟩ +
          log ((mkLaplaceSimplex hMN hM1 σ (yM σ) sStar k (seqPrefix (yR σ) k)).weights
            (yR σ k)) - log ((mix σ k (seqPrefix (yR σ) k)).weights (yR σ k)) := by
      let u : Fin N := ⟨M + k.1, by omega⟩
      have hbk : blockIdx M r hr1 (σ.symm (σ u)) = k := by
        rw [Equiv.symm_apply_apply]; dsimp only [blockIdx]
        rw [dite_eq_left ⟨Nat.le_add_right M k.1, by dsimp [u]; omega⟩]; ext; simp [u]
      have hwl := mkLaplaceSimplex_weights_eq hMN hM1 σ y sStar k; dsimp only at hwl
      have hg_div : g_pair (σ u) σ = log ((θ (x (σ u))).weights (yR σ k)) -
          log ((mix σ k (seqPrefix (yR σ) k)).weights (yR σ k)) := by
        dsimp only [g_pair, yR]; rw [hbk, log_div (hθ_pos _).ne' (hmix_pos σ k).ne']
      have hlap_k : log ((θ (x (σ u))).weights (yR σ k)) - log ((mkLaplaceSimplex hMN hM1 σ (yM σ)
          sStar k (seqPrefix (yR σ) k)).weights (yR σ k)) =
          lapTerm sStar p₁ u + lapTerm sStarᶜ p₀ u := by
        by_cases hu : σ u ∈ sStar
        · rw [ite_eq_left hu] at hwl; dsimp only [lapTerm]
          rw [ite_eq_left hu, ite_eq_right (notMem_compl.mpr hu), add_zero,
            show (θ (x (σ u))).weights (yR σ k) = p₁.weights (y (σ u)) by
              rw [hθ_eq]; simp [(mem_filter.mp hu).2, yR, u],
            show (mkLaplaceSimplex hMN hM1 σ (yM σ) sStar k (seqPrefix (yR σ) k)).weights
              (yR σ k) = laplaceWeightOnSet (prevSame sStar σ u) y (y (σ u)) by
              simpa [yR, yM, u] using hwl,
            log_div (hp_pos_G _ hu).ne' (laplaceWeightOnSet_pos _ _ _).ne']
        · rw [ite_eq_right hu] at hwl; have hc : σ u ∈ sStarᶜ := mem_compl.mpr hu
          have huG : x (σ u) ∉ G := fun h' ↦ hu (mem_filter.mpr ⟨mem_univ _, h'⟩)
          dsimp only [lapTerm]; rw [ite_eq_right hu, ite_eq_left hc, zero_add,
            show (θ (x (σ u))).weights (yR σ k) = p₀.weights (y (σ u)) by
              rw [hθ_eq]; simp [huG, yR, u],
            show (mkLaplaceSimplex hMN hM1 σ (yM σ) sStar k (seqPrefix (yR σ) k)).weights
              (yR σ k) = laplaceWeightOnSet (prevSame sStarᶜ σ u) y (y (σ u)) by
              simpa [yR, yM, u] using hwl,
            log_div (hp_pos_Gc _ hc).ne' (laplaceWeightOnSet_pos _ _ _).ne']
      linarith
    have hbij_sum (S : Finset (Fin N)) (p : StdSimplex ℝ Y) :
        ∑ k : Fin r, lapTerm S p ⟨M + k.1, by omega⟩ = ∑ u : Fin N, if M ≤ u.1 ∧ σ u ∈ S then
          log (p.weights (y (σ u)) / laplaceWeightOnSet (prevSame S σ u) y (y (σ u))) else 0 := by
      rw [show ∑ k : Fin r, lapTerm S p ⟨M + k.1, by omega⟩ =
          ∑ u ∈ univ.filter (fun u : Fin N ↦ M ≤ u.1), lapTerm S p u from (sum_bij
        (fun u _ ↦ (⟨u.1 - M, by have := u.2; omega⟩ : Fin r)) (fun _ _ ↦ mem_univ _)
        (fun u₁ h1 u₂ h2 h ↦ Fin.ext (by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2
          have := congrArg Fin.val h; dsimp at this; omega))
        (fun k _ ↦ ⟨⟨M + k.1, by omega⟩, mem_filter.mpr ⟨mem_univ _, Nat.le_add_right M k.1⟩,
          Fin.ext (by simp)⟩)
        (fun u hu ↦ by
          have := (mem_filter.mp hu).2; congr 1; ext; dsimp; omega)).symm, sum_filter]
      exact sum_congr rfl fun u _ ↦ by
        dsimp only [lapTerm]; by_cases hM : M ≤ u.1 <;> by_cases hS : σ u ∈ S <;> simp [hM, hS]
    simp_rw [hterm_g, sum_sub_distrib, sum_add_distrib, hbij_sum]
    simp_rw [sum_neg_distrib] at hreg; linarith
  have hP_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin N)) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_σ : ∑ σ, ∑ k : Fin r, g_pair (σ ⟨M + k.1, by omega⟩) σ ≤
      Fintype.card (Equiv.Perm (Fin N)) *
        ((d : ℝ) * log (N + 1) + 2 * (m - 1) * (6 + log (log N))) := by
    have hsum1 := sum_le_sum fun σ (_ : σ ∈ univ) ↦ hσ_bound σ
    simp_rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum1
    have hb (S : Finset (Fin N)) {p : StdSimplex ℝ Y} (hp : ∀ z ∈ S, 0 < p.weights (y z)) :
        ∑ σ : Equiv.Perm (Fin N), ∑ u : Fin N, (if M ≤ u.1 ∧ σ u ∈ S then
          log (p.weights (y (σ u)) / laplaceWeightOnSet (prevSame S σ u) y (y (σ u))) else 0) ≤
        Fintype.card (Equiv.Perm (Fin N)) * ((m - 1) * (6 + log (log N))) :=
      (mul_le_mul_of_nonneg_left (singleGroup_perm_laplace_bound hN M hM1 hM_ge S y hp)
        hP_pos.le).trans_eq' (by rw [← mul_assoc, mul_one_div_cancel hP_pos.ne', one_mul])
    linarith [hb sStar hp_pos_G, hb sStarᶜ hp_pos_Gc,
      mul_le_mul_of_nonneg_left (log_tupleTrace_card_le h𝒢 hvc x) hP_pos.le]
  exact (mul_le_mul_of_nonneg_left (((sum_le_sum fun t _ ↦ (hq_val t).2).trans_eq hdouble).trans
    (mul_le_mul_of_nonneg_left hsum_σ (div_nonneg zero_le_one hPcard_pos.le)))
    (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq (by
    have hc : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) / (N * Pcard_r) = 1 / r := by
      rw [hN_fac]; field_simp [hr_pos.ne', hP_pos.ne']
    rw [show (N : ℝ)⁻¹ * ((1 / Pcard_r) * (Fintype.card (Equiv.Perm (Fin N)) * ((d : ℝ) *
        log (N + 1) + 2 * (m - 1) * (6 + log (log N))))) = ((Fintype.card (Equiv.Perm (Fin N)) :
        ℝ) / (N * Pcard_r)) * ((d : ℝ) * log (N + 1) + 2 * (m - 1) * (6 + log (log N))) by ring,
      hc]; ring)

private lemma probabilistic_twoGroup_vcDim_universal.{u, v} (Y : Type v) [Finite Y] [Nonempty Y]
    (d : ℕ) :
    ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) ∧
      ∀ N ≥ 2, ∀ (X : Type u) (𝒢 : Set (Set X)),
        𝒢.Nonempty → ProbabilityTheory.HasVCDimLe 𝒢 d →
        ∀ x : Fin N → X, Function.Injective x →
          minimaxLooRegretReal x (twoGroupProbClass (Y := Y) 𝒢) ≤
            (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) + r N := by
  cases nonempty_fintype Y; let m : ℝ := Fintype.card Y
  let rFn : ℕ → ℝ := fun N ↦ if 16 ≤ N then
    let M := Nat.floor ((N : ℝ) / sqrt (log N))
    ((d : ℝ) * log (N + 1) + 2 * (m - 1) * (6 + log (log N))) / ((N - M : ℕ) : ℝ) -
      (d : ℝ) * log N / N else log m
  refine ⟨rFn, ?_, fun N hN X 𝒢 h𝒢 hvc x hx ↦ ?_⟩
  · rw [isLittleO_iff_tendsto' (eventually_atTop.mpr ⟨16, fun N hN h0 ↦ by
      have : 0 < log (N : ℝ) / N := div_pos (by linarith [log_gt_two_of_ge16 hN])
        (Nat.cast_pos.mpr (by omega)); linarith⟩)]
    let uFn : ℕ → ℝ := fun N ↦ 1 / sqrt (log N); let wFn : ℕ → ℝ := fun N ↦ 1 / log N
    let rhsFn : ℕ → ℝ := fun N ↦ (d : ℝ) * (1 / (1 - uFn N) - 1 + (1 / (1 - uFn N)) * wFn N) +
      2 * (m - 1) * (1 / (1 - uFn N)) * (6 * wFn N + log (log N) / log N)
    have hlog_t := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hw_t : Tendsto wFn atTop (nhds 0) := by
      simpa [wFn, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hlog_t
    have hu_t : Tendsto uFn atTop (nhds 0) := by
      simpa [uFn, one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hlog_t)
    have hll_t : Tendsto (fun N : ℕ ↦ log (log N) / log N) atTop (nhds 0) := by
      have h := isLittleO_log_id_atTop.comp_tendsto hlog_t
      rw [isLittleO_iff_tendsto' (eventually_atTop.mpr ⟨16, fun N hN h0 ↦ by
        have := log_gt_two_of_ge16 hN; change log (N : ℝ) = 0 at h0; linarith⟩)] at h
      simpa [Function.comp_def, id_eq] using h
    have h1_u : Tendsto (fun N ↦ 1 / (1 - uFn N)) atTop (nhds 1) := by
      simpa [uFn, one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hu_t).inv₀ (by norm_num)
    have hrhs_t : Tendsto rhsFn atTop (nhds 0) := by
      simpa [rhsFn] using ((tendsto_const_nhds (x := (d : ℝ))).mul ((h1_u.sub
        (tendsto_const_nhds (x := (1 : ℝ)))).add (h1_u.mul hw_t))).add (((tendsto_const_nhds
        (x := 2 * (m - 1))).mul h1_u).mul
          (((tendsto_const_nhds (x := (6 : ℝ))).mul hw_t).add hll_t))
    have hev : ∀ᶠ N : ℕ in atTop,
        0 ≤ rFn N / (log (N : ℝ) / N) ∧ rFn N / (log (N : ℝ) / N) ≤ rhsFn N := by
      refine eventually_atTop.mpr ⟨16, fun N hN ↦ ?_⟩
      obtain ⟨hlogN_gt2, hsqrt_gt1, _, hM_lt_N, _⟩ := warmStart_bounds_ge16 hN
      let M := Nat.floor ((N : ℝ) / sqrt (log N)); have hN_pos : (0 : ℝ) < N := by positivity
      have hr_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr_le_N : ((N - M : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N M
      have hm1 : 0 ≤ m - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
      have hloglog : 0 ≤ log (log (N : ℝ)) := log_nonneg (by linarith)
      have hrFn_eq : rFn N = ((d : ℝ) * log (N + 1) + 2 * (m - 1) * (6 + log (log N))) /
          ((N - M : ℕ) : ℝ) - (d : ℝ) * log N / N := by dsimp only [rFn]; rw [ite_eq_left hN]
      have hdiv_pos : 0 < log (N : ℝ) / N := div_pos (by linarith) hN_pos
      have h1 : (d : ℝ) * log N / N ≤ (d : ℝ) * log (N + 1) / ((N - M : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hN_pos hr_pos]
        have h1_nn : 0 ≤ log ((N : ℝ) + 1) := log_nonneg (by linarith)
        nlinarith [Nat.cast_nonneg (α := ℝ) d, mul_le_mul
          (log_le_log hN_pos (by linarith : (N : ℝ) ≤ N + 1)) hr_le_N hr_pos.le h1_nn]
      have h2 : (d : ℝ) * log (N + 1) / ((N - M : ℕ) : ℝ) ≤ ((d : ℝ) * log (N + 1) +
          2 * (m - 1) * (6 + log (log N))) / ((N - M : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hr_pos.le
      have h1u_pos : 0 < 1 - uFn N := by
        have : uFn N < 1 := by dsimp [uFn]; rw [div_lt_one (by positivity)]; exact hsqrt_gt1
        linarith
      have hr_ge : (N : ℝ) * (1 - uFn N) ≤ ((N - M : ℕ) : ℝ) := by
        rw [Nat.cast_sub hM_lt_N.le, mul_sub, mul_one,
          show (N : ℝ) * uFn N = (N : ℝ) / sqrt (log N) by dsimp only [uFn]; ring]
        linarith [Nat.floor_le (by positivity : 0 ≤ (N : ℝ) / sqrt (log N))]
      have hfrac_le := mul_le_mul (show (d : ℝ) * log (N + 1) + 2 * (m - 1) * (6 + log (log N)) ≤
          (d : ℝ) * (log N + 1) + 2 * (m - 1) * (6 + log (log N)) by
          have := log_add_one_le_log_add_one (by omega : 1 ≤ N); gcongr)
        ((inv_le_inv₀ hr_pos (mul_pos hN_pos h1u_pos)).mpr hr_ge)
        (inv_nonneg.mpr hr_pos.le) (by positivity)
      rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hfrac_le
      have hr_sub : (((d : ℝ) * (log N + 1) + 2 * (m - 1) * (6 + log (log N))) /
            (N * (1 - uFn N)) - (d : ℝ) * log N / N) / (log N / N) = rhsFn N := by
        dsimp only [rhsFn, wFn]
        field_simp [hN_pos.ne', h1u_pos.ne', (by linarith : log (N : ℝ) ≠ 0)]; ring
      rw [hrFn_eq]; exact ⟨div_nonneg (by linarith) hdiv_pos.le,
        (div_le_div_of_nonneg_right (by linarith) hdiv_pos.le).trans_eq hr_sub⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_t
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  · by_cases h16 : 16 ≤ N
    · have hws := twoGroupWarmStart_ge16 (Y := Y) h16 h𝒢 hvc hx
      dsimp only [rFn]; rw [ite_eq_left h16]; dsimp only at hws; linarith
    · dsimp only [rFn]; rw [ite_eq_right h16]; have hN1 : 1 ≤ N := by omega
      have hle_logm := minimaxLooRegretReal_def x (twoGroupProbClass (Y := Y) 𝒢) ▸
        toReal_le_of_le_coe (log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos (α := Y))))
          (minimaxLooRegret_le_log_card hN1 x (twoGroupProbClass (Y := Y) 𝒢))
      have hlogN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN1)
      linarith [show 0 ≤ (d : ℝ) * log N / N by positivity]

/-- **Theorem 9**: for any finite nonempty outcome
type $Y$, feature type $X$, $d \in \mathbb{N}$, and nonempty partition family
$\mathcal{G} \subseteq \mathcal{P}(X)$ with VC-dimension at most $d$, the minimax leave-one-out
regret of `twoGroupProbClass (Y := Y) 𝒢` on any injective $x^N$ ($N \ge 2$) satisfies
`minimaxLooRegretReal x (twoGroupProbClass (Y := Y) 𝒢) ≤ d * Real.log N / N + r N` with
`r =o[Filter.atTop] (fun N ↦ Real.log N / N)` (repairing the $+ o(1 / N)$ typo in Theorem 9's
display to match the Abstract, Section VIII Discussion, and Conclusions). -/
theorem probabilistic_twoGroup_vcDim_regret_bound {X Y : Type*} [Finite Y] [Nonempty Y]
    (d : ℕ) {𝒢 : Set (Set X)} (h𝒢 : 𝒢.Nonempty) (hvc : ProbabilityTheory.HasVCDimLe 𝒢 d) :
    ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ x : Fin N → X, Function.Injective x →
        minimaxLooRegretReal x (twoGroupProbClass (Y := Y) 𝒢) ≤
          (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) + r N :=
  let ⟨r, ho, hb⟩ := probabilistic_twoGroup_vcDim_universal Y d
  ⟨r, ho, fun N hN x hx ↦ hb N hN X 𝒢 h𝒢 hvc x hx⟩

private lemma deterministic_subset_twoGroupProbClass {X : Type*}
    {Θ : Set (CondHypothesis X Bool)} (hΘ : IsDeterministicClass Θ) :
    Θ ⊆ twoGroupProbClass (positiveFamily Θ) := by
  intro θ hθ
  refine mem_twoGroupProbClass_iff.mpr
    ⟨positiveRegion θ, mem_positiveFamily_iff.mpr ⟨θ, hθ, rfl⟩,
      diracSimplex false, diracSimplex true, ?_⟩
  funext x
  have hdet := isDeterministicHyp_iff.mp (isDeterministicClass_iff.mp hΘ θ hθ) x true
  have htot : (θ x).weights true + (θ x).weights false = 1 := by
    have h := (θ x).total
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fintype.sum_bool] at h
  have hpq : ∀ p q : StdSimplex ℝ Bool, (∀ b : Bool, p.weights b = q.weights b) → p = q := by
    intro p q hpq; cases p; cases q; congr; exact Finsupp.ext hpq
  refine hpq _ _ fun b ↦ ?_
  split_ifs with hx
  · have ht : (θ x).weights true = 1 := mem_positiveRegion_iff.mp hx
    cases b
    · rw [diracSimplex_weights_ne Bool.false_ne_true]; linarith
    · rw [diracSimplex_weights_self, ht]
  · have hf : (θ x).weights true = 0 :=
      hdet.resolve_right (fun h ↦ hx (mem_positiveRegion_iff.mpr h))
    cases b
    · rw [diracSimplex_weights_self]; linarith
    · rw [diracSimplex_weights_ne Bool.false_ne_true.symm, hf]

private lemma det_minimaxLooRegret_nonneg {N : ℕ} {X Y : Type*} [Finite Y] (hN : 1 ≤ N)
    {Θ : Set (CondHypothesis X Y)} (hΘ : IsDeterministicClass Θ) (hne : Θ.Nonempty)
    (x : Fin N → X) : (0 : EReal) ≤ minimaxLooRegret x Θ := by
  let _ := Fintype.ofFinite Y
  obtain ⟨θ, hθ⟩ := hne
  have hex : ∀ z : X, ∃ b : Y, (θ z).weights b = 1 := fun z ↦ by
    by_contra hall; push Not at hall
    have hzero : ∀ b : Y, (θ z).weights b = 0 := fun b ↦
      (isDeterministicHyp_iff.mp (isDeterministicClass_iff.mp hΘ θ hθ) z b).resolve_right (hall b)
    have htot := (θ z).total
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at htot
    simp [hzero] at htot
  let y : Fin N → Y := fun t ↦ (hex (x t)).choose
  have hy1 : ∀ t : Fin N, (θ (x t)).weights (y t) = 1 := fun t ↦ (hex (x t)).choose_spec
  rw [minimaxLooRegret_def]; refine le_iInf fun q ↦ ?_
  rw [worstCaseLooRegret_def]; refine le_iSup_of_le y ?_
  rw [looRegret_def]; refine le_sSup_of_le ⟨θ, hθ, rfl⟩ ?_
  dsimp only
  by_cases hq : ∃ t : Fin N, (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) = 0
  · rw [hypLooRegret_eq_top_of_q_zero (by omega) x y θ q (fun t ↦ by rw [hy1 t]; norm_num) hq]
    exact le_top
  · push Not at hq
    have hq_pos : ∀ t : Fin N,
        0 < (q (x t) (leaveOneOut (pairedSeq x y) t)).weights (y t) := fun t ↦
      lt_of_le_of_ne ((q _ _).weights_nonneg _) (hq t).symm
    rw [hypLooRegret_eq_coe_of_pos (by omega) x y θ q (fun t ↦ by rw [hy1 t]; norm_num) hq_pos,
      ← EReal.coe_mul, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
    refine mul_nonneg (by positivity) (sum_nonneg fun t _ ↦ ?_)
    rw [hy1 t]
    exact log_nonneg ((one_le_div (hq_pos t)).mpr (stdSimplex_weights_le_one _ _))

private lemma minimaxLooRegretReal_det_le_of_subset {N : ℕ} {X Y : Type*} [Finite Y] [Nonempty Y]
    (hN : 1 ≤ N) {Θ₁ Θ₂ : Set (CondHypothesis X Y)} (hsub : Θ₁ ⊆ Θ₂)
    (hdet : IsDeterministicClass Θ₁) (hne : Θ₁.Nonempty) (x : Fin N → X) :
    minimaxLooRegretReal x Θ₁ ≤ minimaxLooRegretReal x Θ₂ := by
  cases nonempty_fintype Y
  have hmono : minimaxLooRegret x Θ₁ ≤ minimaxLooRegret x Θ₂ := by
    rw [minimaxLooRegret_def, minimaxLooRegret_def]
    refine iInf_mono fun q ↦ ?_
    rw [worstCaseLooRegret_def, worstCaseLooRegret_def]
    refine iSup_mono fun y ↦ ?_
    rw [looRegret_def, looRegret_def]
    exact sSup_le_sSup (Set.image_mono hsub)
  have h0 := det_minimaxLooRegret_nonneg hN hdet hne x
  have htop := minimaxLooRegret_le_log_card hN x Θ₂
  rw [minimaxLooRegretReal_def, minimaxLooRegretReal_def]
  cases h1 : minimaxLooRegret x Θ₁ with
  | bot => simp [h1] at h0
  | top =>
      rw [h1] at hmono
      exact absurd (hmono.trans htop) (not_le_of_gt (EReal.coe_lt_top _))
  | coe r₁ =>
      cases h2 : minimaxLooRegret x Θ₂ with
      | bot =>
          have h := h0.trans hmono
          simp [h2] at h
      | top => simp [h2] at htop
      | coe r₂ =>
          rw [h1, h2, EReal.coe_le_coe_iff] at hmono
          exact hmono

/-- Binary deterministic specialization (Section VIII Discussion): for any finite VC-dimension
$d \in \mathbb{N}$, there exists a universal remainder $r(N) = o(\log N / N)$ such that every
nonempty deterministic binary hypothesis class `Θ` with VC-dimension at most `d` satisfies
`minimaxLooRegretReal x Θ ≤ d * Real.log N / N + r N` on every injective feature sequence
`x : Fin N → X` ($N \ge 2$), halving the factor-$2$ leading constant obtained from general
one-inclusion graph peeling under feature injectivity. -/
theorem deterministic_minimax_asymptotic_of_vcDim_injective.{u} (d : ℕ) :
    ∃ r : ℕ → ℝ, r =o[Filter.atTop] (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) ∧
      ∀ N ≥ 2, ∀ (X : Type u) (Θ : Set (CondHypothesis X Bool)) (x : Fin N → X),
        IsDeterministicClass Θ → Θ.Nonempty → HasBinaryVCDimLe Θ d → Function.Injective x →
          minimaxLooRegretReal x Θ ≤ (d : ℝ) * Real.log (N : ℝ) / (N : ℝ) + r N := by
  obtain ⟨r, ho, hb⟩ := probabilistic_twoGroup_vcDim_universal.{u, 0} Bool d
  refine ⟨r, ho, fun N hN X Θ x hdet hne hvc hx ↦ ?_⟩
  have hle := minimaxLooRegretReal_det_le_of_subset (by omega)
    (deterministic_subset_twoGroupProbClass hdet) hdet hne x
  exact hle.trans (hb N hN X (positiveFamily Θ)
    (let ⟨θ, hθ⟩ := hne; ⟨positiveRegion θ, mem_positiveFamily_iff.mpr ⟨θ, hθ, rfl⟩⟩)
    (hasBinaryVCDimLe_iff.mp hvc) x hx)

end Papers.arxiv_2511_12718
