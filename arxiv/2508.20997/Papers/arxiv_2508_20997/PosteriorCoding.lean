module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Shuangyang Li, Giuseppe Caire,
   "On the Sensing Capacity of Gaussian "Beam-Pointing" Channels with Block Memory and
   Feedback", arXiv:2508.20997 (v1), https://arxiv.org/abs/2508.20997. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20997.PhysicalChannel
public import Papers.arxiv_2508_20997.PosteriorBelief

import PaperLib.Probability.Distributions.GammaMedian.ChenRubin
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Quantile
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Posterior Coded Beam Selection & Chi-Squared Feedback (`arXiv:2508.20997`, Section III-B)

Formalization of the semi-bisection beam probing rule,
true-alignment candidate partition and posterior intersections,
central and noncentral chi-squared binary feedback transition kernel,
highest-posterior candidate branch dominance (`line 786`), general false-alarm upper bound
$2q \le \nu \Rightarrow P_{\mathrm{FA}} < 1/2$ via the Chen–Rubin gamma median inequality
(disproving the reversed claim in `line 736`), and exact bridge to `PhysicalChannel` and
`PosteriorBelief` from Siyao Li, Shuangyang Li, and Giuseppe Caire, *On the Sensing Capacity of
Gaussian "Beam-Pointing" Channels with Block Memory and Feedback* (`arXiv:2508.20997v1`).

## Main declarations

- `Papers.arxiv_2508_20997.semiBisectionBeamCount`,
  `Papers.arxiv_2508_20997.one_le_semiBisectionBeamCount`,
  `Papers.arxiv_2508_20997.semiBisectionBeamCount_le`,
  `Papers.arxiv_2508_20997.semiBisectionBeamCount_eq_self`.
- `Papers.arxiv_2508_20997.trueAlignmentCandidateSet`,
  `Papers.arxiv_2508_20997.disjoint_trueAlignmentCandidateSet`,
  `Papers.arxiv_2508_20997.sum_card_trueAlignmentCandidateSet`,
  `Papers.arxiv_2508_20997.posteriorTrueInterSet`,
  `Papers.arxiv_2508_20997.card_eq_sum_card_posteriorTrueInterSet`.
- `Papers.arxiv_2508_20997.binaryFeedbackTransition`,
  `Papers.arxiv_2508_20997.binaryFeedbackTransition_PMF`,
  `Papers.arxiv_2508_20997.gbpMatrixFeedbackPMF_eq_binaryFeedbackTransition_PMF`,
  `Papers.arxiv_2508_20997.binaryFeedbackTransition_true_false_lt_one_half_of_two_mul_le`,
  `Papers.arxiv_2508_20997.prod_binaryFeedbackTransition_lt_self_of_ne`,
  `Papers.arxiv_2508_20997.beamPosteriorProb`,
  `Papers.arxiv_2508_20997.beamPosteriorProb_eq_posteriorStateSimplified`,
  `Papers.arxiv_2508_20997.posterior_strictly_maximized_on_matching_branch`,
  `Papers.arxiv_2508_20997.eq_trueAlignmentCandidateSet_of_max_posterior`,
  `Papers.arxiv_2508_20997.prod_binaryFeedbackTransition_reversed_of_gt_one_half`.

## Source correspondence

- Equation (16) (`\label{eq:semi-bi-sec-d-update}`, lines 738–759): `semiBisectionBeamCount`,
  `one_le_semiBisectionBeamCount`, `semiBisectionBeamCount_le`, `semiBisectionBeamCount_eq_self`.
- Equation (17) (`\label{eq:update-m-t}`, lines 765–774): `trueAlignmentCandidateSet`,
  `trueAlignmentCandidateSet_snoc`, `disjoint_trueAlignmentCandidateSet`,
  `sum_card_trueAlignmentCandidateSet`, `posteriorTrueInterSet`,
  `card_eq_sum_card_posteriorTrueInterSet`.
- Equation (18) (`\label{eq:condition-Z-T}`, lines 786–803): `binaryFeedbackTransition`,
  `binaryFeedbackTransition_self_mono`, `prod_binaryFeedbackTransition_lt_self_of_ne`,
  `beamPosteriorProb`, `beamPosteriorProb_eq_posteriorStateSimplified`,
  `posterior_strictly_maximized_on_matching_branch`,
  `eq_trueAlignmentCandidateSet_of_max_posterior`.

## Formalization Notes

1. **Detection inequality direction and threshold $\nu \ge 2q$ (line 736 vs. line 786)**:
   Line 736 states that $n_{z^0}$ is chosen so that both FA and MD probabilities exceed $0.5$ and
   that $\nu > 2q$ ensures $P_{\mathrm{FA}} > 0.5$, whereas line 786 requires $P_{\mathrm{FA}} <
   0.5$ and $P_{\mathrm{MD}} < 0.5$. In fact, for every $q \ge 1$ and $\nu \ge 2q$, the central
   chi-squared median lies strictly below the mean $2q$, so $P_{\mathrm{FA}} = 1 -
   F_{\chi^2_{2q}}(\nu) < 1/2$
   (`binaryFeedbackTransition_true_false_lt_one_half_of_two_mul_le`); moreover, if both
   $P_{\mathrm{FA}} > 1/2$ and $P_{\mathrm{MD}} > 1/2$, the likelihood ranking is strictly reversed
   (`prod_binaryFeedbackTransition_reversed_of_gt_one_half`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2508_20997

/-! ### 1. Semi-Bisection Beam Selection Rule -/

section SemiBisection

/-- Semi-bisection beam count $n = \max(\min(\lfloor d / 2 \rfloor, n_0), 1)$ when $d > 0$, and $0$
when $d = 0$ (Equation (16), lines 743–750). -/
def semiBisectionBeamCount (n₀ d : ℕ) : ℕ :=
  if d = 0 then 0 else max (min (d / 2) n₀) 1

/-- Definitional unfolding of `semiBisectionBeamCount`. -/
lemma semiBisectionBeamCount_def (n₀ d : ℕ) :
    semiBisectionBeamCount n₀ d = if d = 0 then 0 else max (min (d / 2) n₀) 1 := rfl

/-- When no candidate beams remain ($d = 0$), `semiBisectionBeamCount` selects $0$ beams. -/
@[simp, grind =]
lemma semiBisectionBeamCount_zero (n₀ : ℕ) :
    semiBisectionBeamCount n₀ 0 = 0 := rfl

/-- For $d > 0$, `semiBisectionBeamCount n₀ d = max (min (d / 2) n₀) 1`. -/
lemma semiBisectionBeamCount_of_pos (n₀ : ℕ) {d : ℕ} (hd : 0 < d) :
    semiBisectionBeamCount n₀ d = max (min (d / 2) n₀) 1 := by
  rw [semiBisectionBeamCount_def]
  split_ifs with h
  · exact absurd h hd.ne'
  · rfl

/-- `semiBisectionBeamCount n₀ d` vanishes iff $d = 0$. -/
@[simp]
lemma semiBisectionBeamCount_eq_zero_iff (n₀ d : ℕ) :
    semiBisectionBeamCount n₀ d = 0 ↔ d = 0 := by
  rw [semiBisectionBeamCount_def]
  split_ifs with hd
  · exact iff_of_true rfl hd
  · refine iff_of_false ?_ hd
    have : 1 ≤ max (min (d / 2) n₀) 1 := le_max_right _ _
    omega

/-- Whenever $d > 0$, at least one beam is selected by `semiBisectionBeamCount`. -/
theorem one_le_semiBisectionBeamCount (n₀ : ℕ) {d : ℕ} (hd : 0 < d) :
    1 ≤ semiBisectionBeamCount n₀ d := by
  rw [semiBisectionBeamCount_of_pos n₀ hd]
  exact le_max_right _ _

/-- Whenever $d > 0$, the number of selected beams is strictly positive. -/
theorem semiBisectionBeamCount_pos (n₀ : ℕ) {d : ℕ} (hd : 0 < d) :
    0 < semiBisectionBeamCount n₀ d :=
  one_le_semiBisectionBeamCount n₀ hd

/-- The semi-bisection beam count never exceeds the available candidate count $d$. -/
theorem semiBisectionBeamCount_le (n₀ d : ℕ) :
    semiBisectionBeamCount n₀ d ≤ d := by
  rw [semiBisectionBeamCount_def]
  split_ifs with hd
  · omega
  · exact max_le ((min_le_left _ _).trans (Nat.div_le_self d 2)) (Nat.pos_of_ne_zero hd)

/-- When $1 \le n_0 \le d / 2$, the semi-bisection rule selects $n_0$ beams. -/
theorem semiBisectionBeamCount_eq_self {n₀ d : ℕ} (hn₀ : 1 ≤ n₀) (hd : n₀ ≤ d / 2) :
    semiBisectionBeamCount n₀ d = n₀ := by
  have hd_pos : 0 < d := by omega
  rw [semiBisectionBeamCount_of_pos n₀ hd_pos, min_eq_right hd, max_eq_left hn₀]

end SemiBisection

/-! ### 2. True Alignment Candidate Partition & Intersections -/

section CandidatePartitions

/-- True alignment candidate set $\mathcal{B}_{t^j}(\underline{x}^j) \subseteq \mathrm{Fin}\,M$
associated with probed beam subsets $E : \mathrm{Fin}\,j \to \mathrm{Finset}(\mathrm{Fin}\,M)$ and
binary alignment sequence $t : \mathrm{Fin}\,j \to \mathrm{Bool}$
(Equation (17), lines 765–772). -/
def trueAlignmentCandidateSet {M j : ℕ} (E : Fin j → Finset (Fin M))
    (t : Fin j → Bool) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ ∀ k : Fin j, decide (m ∈ E k) = t k

/-- Definitional unfolding of `trueAlignmentCandidateSet`. -/
lemma trueAlignmentCandidateSet_def {M j : ℕ} (E : Fin j → Finset (Fin M))
    (t : Fin j → Bool) :
    trueAlignmentCandidateSet E t =
      Finset.univ.filter fun m ↦ ∀ k : Fin j, decide (m ∈ E k) = t k := rfl

/-- Pointwise membership in `trueAlignmentCandidateSet E t`. -/
@[simp, grind =]
lemma mem_trueAlignmentCandidateSet_iff {M j : ℕ} (E : Fin j → Finset (Fin M))
    (t : Fin j → Bool) (m : Fin M) :
    m ∈ trueAlignmentCandidateSet E t ↔ ∀ k : Fin j, decide (m ∈ E k) = t k := by
  simp [trueAlignmentCandidateSet_def]

/-- At stage $j = 0$, $\mathcal{B}_{t^0} = \mathrm{Finset.univ}$. -/
@[simp, grind =]
theorem trueAlignmentCandidateSet_zero {M : ℕ} (E : Fin 0 → Finset (Fin M))
    (t : Fin 0 → Bool) :
    trueAlignmentCandidateSet E t = Finset.univ := by
  ext m; simp [mem_trueAlignmentCandidateSet_iff]

/-- **Equation (17)**: recursive update of `trueAlignmentCandidateSet`
when appending a probed subset $E_j$ and alignment bit $t_j$. -/
@[simp, grind =]
theorem trueAlignmentCandidateSet_snoc {M j : ℕ} (E : Fin j → Finset (Fin M))
    (Ej : Finset (Fin M)) (t : Fin j → Bool) (tj : Bool) :
    trueAlignmentCandidateSet (Fin.snoc E Ej) (Fin.snoc t tj) =
      if tj then trueAlignmentCandidateSet E t ∩ Ej
      else trueAlignmentCandidateSet E t \ Ej := by
  ext m
  rw [mem_trueAlignmentCandidateSet_iff, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  cases tj <;> simp [mem_trueAlignmentCandidateSet_iff]

/-- Recursive decomposition of `trueAlignmentCandidateSet E t` at horizon $j + 1$. -/
theorem trueAlignmentCandidateSet_succ {M j : ℕ} (E : Fin (j + 1) → Finset (Fin M))
    (t : Fin (j + 1) → Bool) :
    trueAlignmentCandidateSet E t =
      if t (Fin.last j) then
        trueAlignmentCandidateSet (Fin.init E) (Fin.init t) ∩ E (Fin.last j)
      else
        trueAlignmentCandidateSet (Fin.init E) (Fin.init t) \ E (Fin.last j) := by
  conv_lhs => rw [← Fin.snoc_init_self E, ← Fin.snoc_init_self t]
  exact trueAlignmentCandidateSet_snoc (Fin.init E) (E (Fin.last j)) (Fin.init t) (t (Fin.last j))

/-- Bridge to `PhysicalChannel.trueAlignmentSeq`: when $q > 0$ and matrix $X_k$ is supported on
rows $E_k$, `trueAlignmentCandidateSet E t` equals
$\{m \mid \mathrm{trueAlignmentSeq}\,q\,m\,X = t\}$. -/
theorem mem_trueAlignmentCandidateSet_iff_trueAlignmentSeq {M j q : ℕ} (hq : 0 < q)
    (E : Fin j → Finset (Fin M)) (X : Fin j → Matrix (Fin M) (Fin q) ℂ)
    (hsupp : ∀ (k : Fin j) (m : Fin M), X k m ≠ 0 ↔ m ∈ E k)
    (t : Fin j → Bool) (m : Fin M) :
    m ∈ trueAlignmentCandidateSet E t ↔ trueAlignmentSeq q m X = t := by
  rw [mem_trueAlignmentCandidateSet_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [trueAlignmentSeq_apply]
  have h1 : trueAlignmentIndicator q m (X k) = decide (m ∈ E k) := by
    rw [Bool.eq_iff_iff, trueAlignmentIndicator_eq_true_iff_of_pos hq, decide_eq_true_iff]
    exact hsupp k m
  rw [h1]

/-- Pairwise disjointness of $\mathcal{B}_{t^j}(E)$ across distinct $t_1 \ne t_2$ (line 773). -/
theorem disjoint_trueAlignmentCandidateSet {M j : ℕ} (E : Fin j → Finset (Fin M))
    {t₁ t₂ : Fin j → Bool} (h : t₁ ≠ t₂) :
    Disjoint (trueAlignmentCandidateSet E t₁) (trueAlignmentCandidateSet E t₂) := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  rw [mem_trueAlignmentCandidateSet_iff] at hm₁ hm₂
  exact h (funext fun k ↦ (hm₁ k).symm.trans (hm₂ k))

/-- Partition sum identity $\sum_{t^j} |\mathcal{B}_{t^j}(E)| = M$ (line 773). -/
theorem sum_card_trueAlignmentCandidateSet {M j : ℕ} (E : Fin j → Finset (Fin M)) :
    ∑ t : Fin j → Bool, (trueAlignmentCandidateSet E t).card = M := by
  have hfib : ∀ t : Fin j → Bool,
      trueAlignmentCandidateSet E t =
        Finset.univ.filter fun m : Fin M ↦ (fun k : Fin j ↦ decide (m ∈ E k)) = t := by
    intro t; ext m; simp [mem_trueAlignmentCandidateSet_iff, funext_iff]
  simp_rw [hfib]
  rw [← Finset.card_eq_sum_card_fiberwise
    (f := fun m : Fin M ↦ fun k : Fin j ↦ decide (m ∈ E k))
    (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Posterior intersection $\mathcal{B}_{z^j}^{t^j}(\underline{x}^j) =
\mathcal{B}_{z^j}(\underline{x}^j) \cap \mathcal{B}_{t^j}(\underline{x}^j)$ (line 773). -/
def posteriorTrueInterSet {M j : ℕ} (Bz : Finset (Fin M))
    (E : Fin j → Finset (Fin M)) (t : Fin j → Bool) : Finset (Fin M) :=
  Bz ∩ trueAlignmentCandidateSet E t

/-- Definitional unfolding of `posteriorTrueInterSet`. -/
lemma posteriorTrueInterSet_def {M j : ℕ} (Bz : Finset (Fin M))
    (E : Fin j → Finset (Fin M)) (t : Fin j → Bool) :
    posteriorTrueInterSet Bz E t = Bz ∩ trueAlignmentCandidateSet E t := rfl

/-- Pointwise membership in `posteriorTrueInterSet Bz E t`. -/
@[simp, grind =]
lemma mem_posteriorTrueInterSet_iff {M j : ℕ} (Bz : Finset (Fin M))
    (E : Fin j → Finset (Fin M)) (t : Fin j → Bool) (m : Fin M) :
    m ∈ posteriorTrueInterSet Bz E t ↔
      m ∈ Bz ∧ ∀ k : Fin j, decide (m ∈ E k) = t k := by
  rw [posteriorTrueInterSet_def, Finset.mem_inter, mem_trueAlignmentCandidateSet_iff]

/-- Pairwise disjointness of $\mathcal{B}_{z^j}^{t^j}(E)$ across distinct $t_1 \ne t_2$. -/
theorem disjoint_posteriorTrueInterSet {M j : ℕ} (Bz : Finset (Fin M))
    (E : Fin j → Finset (Fin M)) {t₁ t₂ : Fin j → Bool} (h : t₁ ≠ t₂) :
    Disjoint (posteriorTrueInterSet Bz E t₁) (posteriorTrueInterSet Bz E t₂) :=
  (disjoint_trueAlignmentCandidateSet E h).mono Finset.inter_subset_right Finset.inter_subset_right

/-- Partition identity $d_{z^j} = \sum_{t^j} d_{z^j}^{t^j}$ (line 773). -/
theorem card_eq_sum_card_posteriorTrueInterSet {M j : ℕ} (Bz : Finset (Fin M))
    (E : Fin j → Finset (Fin M)) :
    Bz.card = ∑ t : Fin j → Bool, (posteriorTrueInterSet Bz E t).card := by
  have hfib : ∀ t : Fin j → Bool,
      posteriorTrueInterSet Bz E t =
        Bz.filter fun m : Fin M ↦ (fun k : Fin j ↦ decide (m ∈ E k)) = t := by
    intro t; ext m; simp [mem_posteriorTrueInterSet_iff, funext_iff]
  simp_rw [hfib]
  exact Finset.card_eq_sum_card_fiberwise
    (f := fun m : Fin M ↦ fun k : Fin j ↦ decide (m ∈ E k))
    (fun _ _ ↦ Finset.mem_univ _)

end CandidatePartitions

/-! ### 3. Chi-Squared Binary Feedback Kernel & Posterior Ranking -/

section BinaryTransitionAndPosterior

/-- Binary feedback transition probability $P_{Z_j \mid T_j}(z \mid t)$ at signal dimension $q$,
threshold $\nu$, and per-beam noncentrality $b \ge 0$ (Equation (18),
lines 791–802). -/
def binaryFeedbackTransition (q : ℕ) (ν : ℝ) (b : ℝ≥0) (z t : Bool) : ℝ :=
  match t, z with
  | false, false => cdf (chiSquaredMeasure (2 * (q : ℝ))) ν
  | false, true  => 1 - cdf (chiSquaredMeasure (2 * (q : ℝ))) ν
  | true,  false => cdf (noncentralChiSquaredMeasure (2 * (q : ℝ)) b) ν
  | true,  true  => 1 - cdf (noncentralChiSquaredMeasure (2 * (q : ℝ)) b) ν

/-- Definitional unfolding of `binaryFeedbackTransition`. -/
lemma binaryFeedbackTransition_def (q : ℕ) (ν : ℝ) (b : ℝ≥0) (z t : Bool) :
    binaryFeedbackTransition q ν b z t =
      match t, z with
      | false, false => cdf (chiSquaredMeasure (2 * (q : ℝ))) ν
      | false, true  => 1 - cdf (chiSquaredMeasure (2 * (q : ℝ))) ν
      | true,  false => cdf (noncentralChiSquaredMeasure (2 * (q : ℝ)) b) ν
      | true,  true  => 1 - cdf (noncentralChiSquaredMeasure (2 * (q : ℝ)) b) ν := rfl

/-- Correct rejection probability $P_{Z_j \mid T_j}(0 \mid 0) = F_{\chi^2_{2q}}(\nu)$. -/
@[simp, grind =]
lemma binaryFeedbackTransition_false_false (q : ℕ) (ν : ℝ) (b : ℝ≥0) :
    binaryFeedbackTransition q ν b false false =
      cdf (chiSquaredMeasure (2 * (q : ℝ))) ν := rfl

/-- False-alarm probability $P_{Z_j \mid T_j}(1 \mid 0) = 1 - F_{\chi^2_{2q}}(\nu)$. -/
@[simp, grind =]
lemma binaryFeedbackTransition_true_false (q : ℕ) (ν : ℝ) (b : ℝ≥0) :
    binaryFeedbackTransition q ν b true false =
      1 - cdf (chiSquaredMeasure (2 * (q : ℝ))) ν := rfl

/-- Miss-detection probability $P_{Z_j \mid T_j}(0 \mid 1) = F_{\chi^2_{2q}(b)}(\nu)$. -/
@[simp, grind =]
lemma binaryFeedbackTransition_false_true (q : ℕ) (ν : ℝ) (b : ℝ≥0) :
    binaryFeedbackTransition q ν b false true =
      cdf (noncentralChiSquaredMeasure (2 * (q : ℝ)) b) ν := rfl

/-- Detection probability $P_{Z_j \mid T_j}(1 \mid 1) = 1 - F_{\chi^2_{2q}(b)}(\nu)$. -/
@[simp, grind =]
lemma binaryFeedbackTransition_true_true (q : ℕ) (ν : ℝ) (b : ℝ≥0) :
    binaryFeedbackTransition q ν b true true =
      1 - cdf (noncentralChiSquaredMeasure (2 * (q : ℝ)) b) ν := rfl

/-- Complement identity $P_{Z_j \mid T_j}(t \mid t) = 1 - P_{Z_j \mid T_j}(\bar{t} \mid t)$
(line 802). -/
theorem binaryFeedbackTransition_self_eq_one_sub_not (q : ℕ) (ν : ℝ) (b : ℝ≥0) (t : Bool) :
    binaryFeedbackTransition q ν b t t = 1 - binaryFeedbackTransition q ν b (!t) t := by
  cases t <;> simp

/-- Sum over $z \in \{\mathrm{true}, \mathrm{false}\}$ equals $1$. -/
@[simp]
theorem binaryFeedbackTransition_true_add_false (q : ℕ) (ν : ℝ) (b : ℝ≥0) (t : Bool) :
    binaryFeedbackTransition q ν b true t + binaryFeedbackTransition q ν b false t = 1 := by
  cases t <;> simp

/-- Summing `binaryFeedbackTransition q ν b z t` over $z \in \mathrm{Bool}$ gives $1$. -/
theorem sum_binaryFeedbackTransition (q : ℕ) (ν : ℝ) (b : ℝ≥0) (t : Bool) :
    ∑ z : Bool, binaryFeedbackTransition q ν b z t = 1 := by
  cases t <;> simp

/-- Nonnegativity of `binaryFeedbackTransition`. -/
theorem binaryFeedbackTransition_nonneg (q : ℕ) (ν : ℝ) (b : ℝ≥0) (z t : Bool) :
    0 ≤ binaryFeedbackTransition q ν b z t := by
  have hk : (0 : ℝ) ≤ 2 * (q : ℝ) := by positivity
  let _ := isProbabilityMeasure_chiSquaredMeasure hk
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hk b
  cases t <;> cases z <;> simp [cdf_nonneg, sub_nonneg, cdf_le_one]

/-- Upper bound $P_{Z_j \mid T_j}(z \mid t) \le 1$. -/
theorem binaryFeedbackTransition_le_one (q : ℕ) (ν : ℝ) (b : ℝ≥0) (z t : Bool) :
    binaryFeedbackTransition q ν b z t ≤ 1 := by
  have hk : (0 : ℝ) ≤ 2 * (q : ℝ) := by positivity
  let _ := isProbabilityMeasure_chiSquaredMeasure hk
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure hk b
  cases t <;> cases z <;> simp [cdf_nonneg, cdf_le_one]

/-- Canonical `PMF Bool` packaging of `binaryFeedbackTransition q ν b · t`, connecting Equation (18)
directly to `SystemModel.blockJointPMF`. -/
def binaryFeedbackTransition_PMF (q : ℕ) (ν : ℝ) (b : ℝ≥0) (t : Bool) : PMF Bool :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (binaryFeedbackTransition q ν b z t)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add
      (binaryFeedbackTransition_nonneg q ν b true t)
      (binaryFeedbackTransition_nonneg q ν b false t),
      binaryFeedbackTransition_true_add_false, ENNReal.ofReal_one])

/-- `toReal` evaluation of `binaryFeedbackTransition_PMF` recovers `binaryFeedbackTransition`. -/
@[simp, grind =]
lemma binaryFeedbackTransition_PMF_toReal (q : ℕ) (ν : ℝ) (b : ℝ≥0) (t z : Bool) :
    (binaryFeedbackTransition_PMF q ν b t z).toReal = binaryFeedbackTransition q ν b z t := by
  rw [binaryFeedbackTransition_PMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (binaryFeedbackTransition_nonneg q ν b z t)]

/-- **Exact bridge from `PhysicalChannel.gbpMatrixFeedbackPMF` to `binaryFeedbackTransition_PMF`**:
for $q > 0$, the physical AWGN energy-threshold feedback `PMF Bool` kernel on matrix $X$ and
beam state $s$ coincides with `binaryFeedbackTransition_PMF` at scaled threshold $2\nu$,
noncentrality $2\|X_s\|^2$, and alignment indicator `trueAlignmentIndicator q s X`. -/
theorem gbpMatrixFeedbackPMF_eq_binaryFeedbackTransition_PMF {M q : ℕ} (hq : 0 < q) (ν : ℝ)
    (X : Matrix (Fin M) (Fin q) ℂ) (s : Fin M) :
    gbpMatrixFeedbackPMF ν X s =
      binaryFeedbackTransition_PMF q (2 * ν)
        ⟨2 * ∑ k : Fin q, Complex.normSq (X s k),
          mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩
        (trueAlignmentIndicator q s X) := by
  ext z
  set b_row : ℝ≥0 := ⟨2 * ∑ k : Fin q, Complex.normSq (X s k),
    mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)⟩
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ z) (PMF.apply_ne_top _ z)).1 ?_
  rw [binaryFeedbackTransition_PMF_toReal]
  rcases Bool.dichotomy (trueAlignmentIndicator q s X) with hT | hT
  · rw [hT]
    have hXs0 : X s = 0 := by
      by_contra hne
      exact Bool.noConfusion
        (hT.symm.trans ((trueAlignmentIndicator_eq_true_iff_of_pos hq s X).2 hne))
    have htrue := gbpMatrixFeedbackPMF_zero_row_toReal_true ν X s hXs0
    cases z
    · have hsum : (gbpMatrixFeedbackPMF ν X s true).toReal +
          (gbpMatrixFeedbackPMF ν X s false).toReal = 1 := by
        simpa [Fintype.sum_bool] using (gbpMatrixFeedbackPMF ν X s).sum_toReal_eq_one
      rw [htrue] at hsum
      simp only [binaryFeedbackTransition_false_false]
      linarith
    · simpa [binaryFeedbackTransition_true_false] using htrue
  · rw [hT]
    cases z
    · rw [binaryFeedbackTransition_false_true]
      exact gbpMatrixFeedbackPMF_toReal_false ν X s
    · rw [binaryFeedbackTransition_true_true]
      exact gbpMatrixFeedbackPMF_toReal_true ν X s


/-- **General false-alarm bound for $\nu \ge 2q$ (`line 736` disproof via Chen–Rubin)**:
for every signal dimension $q \ge 1$ and threshold $\nu \ge 2q$, the false-alarm probability
$P_{\mathrm{FA}} = 1 - F_{\chi^2_{2q}}(\nu)$ is strictly less than $1/2$ (not $> 1/2$ as written in
line 736). -/
theorem binaryFeedbackTransition_true_false_lt_one_half_of_two_mul_le {q : ℕ} (hq : 1 ≤ q)
    {ν : ℝ} (hν : 2 * (q : ℝ) ≤ ν) (b : ℝ≥0) :
    binaryFeedbackTransition q ν b true false < 1 / 2 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hmed : inverseRegularizedGamma (q : ℝ) (1 / 2) < ν / 2 :=
    (inverseRegularizedGamma_one_half_lt_self hq_pos).trans_le (by linarith)
  have hlt : (1 / 2 : ℝ) < regularizedGamma (q : ℝ) (ν / 2) :=
    (inverseRegularizedGamma_lt_iff hq_pos ⟨by norm_num, by norm_num⟩).1 hmed
  have hcdf : cdf (chiSquaredMeasure (2 * (q : ℝ))) ν = regularizedGamma (q : ℝ) (ν / 2) := by
    rw [cdf_chiSquaredMeasure_eq (by positivity), show 2 * (q : ℝ) / 2 = (q : ℝ) by ring]
  rw [binaryFeedbackTransition_true_false, hcdf]
  linarith

/-- Increasing per-beam probing power $b \ge b_0$ preserves or increases
$P_{Z_j \mid T_j}(t \mid t)$. -/
theorem binaryFeedbackTransition_self_mono (q : ℕ) (ν : ℝ) {b₀ b : ℝ≥0} (hb : b₀ ≤ b)
    (t : Bool) :
    binaryFeedbackTransition q ν b₀ t t ≤ binaryFeedbackTransition q ν b t t := by
  cases t
  · exact le_rfl
  · simp only [binaryFeedbackTransition_true_true, sub_le_sub_iff_left]
    exact cdf_noncentralChiSquaredMeasure_le (by positivity) le_rfl hb ν

/-- **Power monotonicity preservation of the $1/2$ detection threshold** (line 786). -/
theorem binaryFeedbackTransition_self_gt_one_half_of_le (q : ℕ) (ν : ℝ) {b₀ b : ℝ≥0}
    (hb : b₀ ≤ b) (h0 : ∀ t : Bool, (1 / 2 : ℝ) < binaryFeedbackTransition q ν b₀ t t)
    (t : Bool) :
    binaryFeedbackTransition q ν b (!t) t < 1 / 2 ∧
      (1 / 2 : ℝ) < binaryFeedbackTransition q ν b t t := by
  have hgt : (1 / 2 : ℝ) < binaryFeedbackTransition q ν b t t :=
    (h0 t).trans_le (binaryFeedbackTransition_self_mono q ν hb t)
  have hcomp := binaryFeedbackTransition_self_eq_one_sub_not q ν b t
  exact ⟨by linarith, hgt⟩

private lemma binaryFeedbackTransition_le_self (q : ℕ) (ν : ℝ) (b : ℝ≥0)
    (hgt : ∀ tk : Bool, (1 / 2 : ℝ) < binaryFeedbackTransition q ν b tk tk)
    (z t : Bool) :
    binaryFeedbackTransition q ν b z t ≤ binaryFeedbackTransition q ν b z z := by
  by_cases h : t = z
  · subst h; exact le_rfl
  · have hnot : z = !t := by cases t <;> cases z <;> trivial
    subst hnot
    linarith [hgt t, hgt (!t), binaryFeedbackTransition_self_eq_one_sub_not q ν b t]

private lemma binaryFeedbackTransition_lt_self_of_ne (q : ℕ) (ν : ℝ) (b : ℝ≥0)
    (hgt : ∀ tk : Bool, (1 / 2 : ℝ) < binaryFeedbackTransition q ν b tk tk)
    {z t : Bool} (hne : t ≠ z) :
    binaryFeedbackTransition q ν b z t < binaryFeedbackTransition q ν b z z := by
  have hnot : z = !t := by cases t <;> cases z <;> trivial
  subst hnot
  linarith [hgt t, hgt (!t), binaryFeedbackTransition_self_eq_one_sub_not q ν b t]

/-- **Strict multi-step likelihood dominance on the matching branch $t = z$** (line 786). -/
theorem prod_binaryFeedbackTransition_lt_self_of_ne {j : ℕ} (q : ℕ) (ν : ℝ)
    (b : Fin j → ℝ≥0)
    (hgt : ∀ (k : Fin j) (tk : Bool), (1 / 2 : ℝ) < binaryFeedbackTransition q ν (b k) tk tk)
    {z t : Fin j → Bool} (hne : t ≠ z) :
    ∏ k : Fin j, binaryFeedbackTransition q ν (b k) (z k) (t k) <
      ∏ k : Fin j, binaryFeedbackTransition q ν (b k) (z k) (z k) := by
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin j, t k ≠ z k := by
    by_contra h; push Not at h; exact hne (funext h)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have hlt₀ := binaryFeedbackTransition_lt_self_of_ne q ν (b k₀) (hgt k₀) hk₀
  have hle_rest :
      ∏ k ∈ Finset.univ.erase k₀, binaryFeedbackTransition q ν (b k) (z k) (t k) ≤
        ∏ k ∈ Finset.univ.erase k₀, binaryFeedbackTransition q ν (b k) (z k) (z k) :=
    Finset.prod_le_prod₀
      (fun k _ ↦ binaryFeedbackTransition_nonneg q ν (b k) (z k) (t k))
      (fun k _ ↦ binaryFeedbackTransition_le_self q ν (b k) (hgt k) (z k) (t k))
  have hpos_rest :
      0 < ∏ k ∈ Finset.univ.erase k₀, binaryFeedbackTransition q ν (b k) (z k) (z k) :=
    Finset.prod_pos fun k _ ↦ by linarith [hgt k (z k)]
  have hnn₀ := binaryFeedbackTransition_nonneg q ν (b k₀) (z k₀) (t k₀)
  calc binaryFeedbackTransition q ν (b k₀) (z k₀) (t k₀) *
        ∏ k ∈ Finset.univ.erase k₀, binaryFeedbackTransition q ν (b k) (z k) (t k)
      ≤ binaryFeedbackTransition q ν (b k₀) (z k₀) (t k₀) *
        ∏ k ∈ Finset.univ.erase k₀, binaryFeedbackTransition q ν (b k) (z k) (z k) :=
        mul_le_mul_of_nonneg_left hle_rest hnn₀
    _ < binaryFeedbackTransition q ν (b k₀) (z k₀) (z k₀) *
        ∏ k ∈ Finset.univ.erase k₀, binaryFeedbackTransition q ν (b k) (z k) (z k) :=
        mul_lt_mul_of_pos_right hlt₀ hpos_rest

/-- Posterior probability $P(\underline{S} = \underline{1}_m \mid \underline{x}^j, z^j)$ of beam
$m \in \mathrm{Fin}\,M$ after $j$ probing transmissions with beam subsets $E_k$ and per-beam
powers $b_k$. -/
def beamPosteriorProb {M j : ℕ} (q : ℕ) (ν : ℝ) (b : Fin j → ℝ≥0)
    (E : Fin j → Finset (Fin M)) (z : Fin j → Bool) (m : Fin M) : ℝ :=
  (∏ k : Fin j, binaryFeedbackTransition q ν (b k) (z k) (decide (m ∈ E k))) /
    ∑ m' : Fin M, ∏ k : Fin j, binaryFeedbackTransition q ν (b k) (z k) (decide (m' ∈ E k))

/-- Definitional unfolding of `beamPosteriorProb`. -/
lemma beamPosteriorProb_def {M j : ℕ} (q : ℕ) (ν : ℝ) (b : Fin j → ℝ≥0)
    (E : Fin j → Finset (Fin M)) (z : Fin j → Bool) (m : Fin M) :
    beamPosteriorProb q ν b E z m =
      (∏ k : Fin j, binaryFeedbackTransition q ν (b k) (z k) (decide (m ∈ E k))) /
        ∑ m' : Fin M, ∏ k : Fin j, binaryFeedbackTransition q ν (b k) (z k) (decide (m' ∈ E k)) :=
  rfl

/-- Exact bridge to `PosteriorBelief.posteriorStateSimplified` when the channel input at slot $k$
specifies $(E_k, b_k)$. -/
theorem beamPosteriorProb_eq_posteriorStateSimplified {M j : ℕ} (q : ℕ) (ν : ℝ)
    (b : Fin j → ℝ≥0) (E : Fin j → Finset (Fin M)) (z : Fin j → Bool) (m : Fin M) :
    beamPosteriorProb q ν b E z m =
      posteriorStateSimplified
        (fun z' (eb : Finset (Fin M) × ℝ≥0) m' ↦
          binaryFeedbackTransition q ν eb.2 z' (decide (m' ∈ eb.1)))
        (fun k ↦ (E k, b k)) z m := rfl

/-- Constant posterior probability on each true alignment candidate set $\mathcal{B}_{t^j}(E)$. -/
theorem beamPosteriorProb_eq_of_mem_trueAlignmentCandidateSet {M j : ℕ} (q : ℕ) (ν : ℝ)
    (b : Fin j → ℝ≥0) (E : Fin j → Finset (Fin M)) (z t : Fin j → Bool)
    {m : Fin M} (hm : m ∈ trueAlignmentCandidateSet E t) :
    beamPosteriorProb q ν b E z m =
      (∏ k : Fin j, binaryFeedbackTransition q ν (b k) (z k) (t k)) /
        ∑ m' : Fin M,
          ∏ k : Fin j, binaryFeedbackTransition q ν (b k) (z k) (decide (m' ∈ E k)) := by
  rw [beamPosteriorProb_def]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [(mem_trueAlignmentCandidateSet_iff E t m).1 hm k]

/-- **Highest-posterior candidate set identification (`line 786`)**: when
$P_{Z_k \mid T_k}(t_k \mid t_k) > 1/2$ for all $k \in \mathrm{Fin}\,j$ and $t_k \in \mathrm{Bool}$,
every beam $m \in \mathcal{B}_{z^j}(E)$ on the matching branch $t^j = z^j$ has strictly larger
posterior probability than every beam $m' \in \mathcal{B}_{t^j}(E)$ on any mismatched branch
$t^j \ne z^j$. -/
theorem posterior_strictly_maximized_on_matching_branch {M j : ℕ} (q : ℕ) (ν : ℝ)
    (b : Fin j → ℝ≥0) (E : Fin j → Finset (Fin M))
    (hgt : ∀ (k : Fin j) (tk : Bool), (1 / 2 : ℝ) < binaryFeedbackTransition q ν (b k) tk tk)
    {z t : Fin j → Bool} (hne : t ≠ z)
    {m m' : Fin M} (hm : m ∈ trueAlignmentCandidateSet E z)
    (hm' : m' ∈ trueAlignmentCandidateSet E t) :
    beamPosteriorProb q ν b E z m' < beamPosteriorProb q ν b E z m := by
  rw [beamPosteriorProb_eq_of_mem_trueAlignmentCandidateSet q ν b E z t hm',
    beamPosteriorProb_eq_of_mem_trueAlignmentCandidateSet q ν b E z z hm]
  have hnum_lt := prod_binaryFeedbackTransition_lt_self_of_ne q ν b hgt hne
  have hm_pos : 0 < ∏ k : Fin j, binaryFeedbackTransition q ν (b k) (z k) (decide (m ∈ E k)) :=
    Finset.prod_pos fun k _ ↦ by
      rw [(mem_trueAlignmentCandidateSet_iff E z m).1 hm k]
      linarith [hgt k (z k)]
  have hden_pos :
      0 < ∑ m'' : Fin M,
        ∏ k : Fin j, binaryFeedbackTransition q ν (b k) (z k) (decide (m'' ∈ E k)) :=
    lt_of_lt_of_le hm_pos
      (Finset.single_le_sum
        (f := fun m'' : Fin M ↦
          ∏ k : Fin j, binaryFeedbackTransition q ν (b k) (z k) (decide (m'' ∈ E k)))
        (fun m'' _ ↦ Finset.prod_nonneg fun k _ ↦
          binaryFeedbackTransition_nonneg q ν (b k) (z k) (decide (m'' ∈ E k)))
        (Finset.mem_univ m))
  exact div_lt_div_of_pos_right hnum_lt hden_pos

/-- **Exact candidate-set and off-branch intersection equalities (`line 786`)**:
when $P_{Z_k \mid T_k}(t_k \mid t_k) > 1/2$ at every step $k \in \mathrm{Fin}\,j$, any set
$B_z \subseteq \mathrm{Fin}\,M$ of cardinality $|\mathcal{B}_{z^j}(E)|$ storing beams of highest
posterior probability coincides with $\mathcal{B}_{z^j}(E)$, and satisfies
$\mathcal{B}_{z^j}^{t^j}(E) = \emptyset$ for all $t^j \ne z^j$. -/
theorem eq_trueAlignmentCandidateSet_of_max_posterior {M j : ℕ} (q : ℕ) (ν : ℝ)
    (b : Fin j → ℝ≥0) (E : Fin j → Finset (Fin M))
    (hgt : ∀ (k : Fin j) (tk : Bool), (1 / 2 : ℝ) < binaryFeedbackTransition q ν (b k) tk tk)
    (z : Fin j → Bool) (Bz : Finset (Fin M))
    (hcard : Bz.card = (trueAlignmentCandidateSet E z).card)
    (hmax : ∀ m ∈ Bz, ∀ m' ∉ Bz,
      beamPosteriorProb q ν b E z m' ≤ beamPosteriorProb q ν b E z m) :
    Bz = trueAlignmentCandidateSet E z ∧
      ∀ t : Fin j → Bool, t ≠ z → posteriorTrueInterSet Bz E t = ∅ := by
  have hsub : Bz ⊆ trueAlignmentCandidateSet E z := by
    intro m' hm'_Bz
    by_contra hm'_not
    have hnot_sub : ¬trueAlignmentCandidateSet E z ⊆ Bz := fun hs ↦
      hm'_not ((Finset.eq_of_subset_of_card_le hs hcard.le).symm ▸ hm'_Bz)
    obtain ⟨m, hm_Ez, hm_not_Bz⟩ := Finset.not_subset.1 hnot_sub
    let t : Fin j → Bool := fun k ↦ decide (m' ∈ E k)
    have hm'_Et : m' ∈ trueAlignmentCandidateSet E t := by
      simp [t, mem_trueAlignmentCandidateSet_iff]
    have hne : t ≠ z := fun htz ↦ hm'_not (htz ▸ hm'_Et)
    have hlt := posterior_strictly_maximized_on_matching_branch q ν b E hgt hne hm_Ez hm'_Et
    exact (hmax m' hm'_Bz m hm_not_Bz).not_gt hlt
  have heq : Bz = trueAlignmentCandidateSet E z :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  refine ⟨heq, fun t hne ↦ ?_⟩
  rw [posteriorTrueInterSet_def, heq, ← Finset.disjoint_iff_inter_eq_empty]
  exact disjoint_trueAlignmentCandidateSet E hne.symm

/-- **Counterexample to the reversed single-slot threshold prose (`line 736` erratum)**:
if $P_{\mathrm{FA}} > 1/2$ and $P_{\mathrm{MD}} > 1/2$, then for every $z_1 \in \mathrm{Bool}$,
$P_{Z_1 \mid T_1}(z_1 \mid z_1) < 1/2 < P_{Z_1 \mid T_1}(z_1 \mid \bar{z}_1)$. -/
theorem prod_binaryFeedbackTransition_reversed_of_gt_one_half (q : ℕ) (ν : ℝ) (b : ℝ≥0)
    (hFA : (1 / 2 : ℝ) < binaryFeedbackTransition q ν b true false)
    (hMD : (1 / 2 : ℝ) < binaryFeedbackTransition q ν b false true) (z₁ : Bool) :
    binaryFeedbackTransition q ν b z₁ z₁ < 1 / 2 ∧
      (1 / 2 : ℝ) < binaryFeedbackTransition q ν b z₁ (!z₁) := by
  cases z₁
  · have hcomp := binaryFeedbackTransition_self_eq_one_sub_not q ν b false
    simp only [Bool.not_false] at hcomp ⊢
    exact ⟨by linarith, hMD⟩
  · have hcomp := binaryFeedbackTransition_self_eq_one_sub_not q ν b true
    simp only [Bool.not_true] at hcomp ⊢
    exact ⟨by linarith, hFA⟩

end BinaryTransitionAndPosterior

end Papers.arxiv_2508_20997

end
