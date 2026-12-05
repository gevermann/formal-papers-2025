module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ridwan Olabiyi, Han Hu, and Ashif Iquebal, "Discovering Governing Equations in the Presence of
Uncertainty", arXiv:2507.09740 (v1), https://arxiv.org/abs/2507.09740. Original paper copyright
(c) 2025 Ridwan Olabiyi, Han Hu, and Ashif Iquebal, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_09740/README.md. -/

public import PaperLib.Statistics.Resampling.MovingBlockBootstrap

/-!
# Matched Block Bootstrap Resampling and Rejection Sampling Posterior Inference

This module formalizes Section 2.2 (Matched Block Bootstrap data resampling and Markov transition
kernel, Equation (9)) and Section 2.3 (Posterior Distribution Inference via Rejection Sampling,
Equation (10) and Algorithm 1) of Ridwan Olabiyi, Han Hu, and Ashif Iquebal, *Discovering Governing
Equations in the Presence of Uncertainty*, arXiv:2507.09740.

## Main declarations

- `Papers.arxiv_2507_09740.mbbContiguousBlock`: extraction of observation $k \in
  \mathrm{Fin}\,l$ from the $b$-th contiguous block ($b \in \mathrm{Fin}\,(n - l + 1)$) of length
  $l$ in a state trajectory $y : \mathbb{N} \to \mathbb{R}$ via `ProbabilityTheory.mbbBlockIndex`.
- `Papers.arxiv_2507_09740.mbbConcatTrajectory`: concatenated resampled trajectory of
  $q$ blocks of length $l$ indexed by $\mathrm{Fin}\,q \times \mathrm{Fin}\,l$.
- `Papers.arxiv_2507_09740.mbbTransitionWeight`: unnormalized matched block bootstrap
  transition weight from current block $b_q$ to candidate block $b_j$ matching the three branches
  of Equation (9) (`\label{eq:mbb}`).
- `Papers.arxiv_2507_09740.mbbTransitionSum`,
  `Papers.arxiv_2507_09740.mbbTransitionProb`: row-normalizing weight sum and
  normalized Markov transition probability $p(B_q, B_j)$ of Equation (9).
- `Papers.arxiv_2507_09740.mbbTransitionWeight_le_of_max_at_zero`,
  `Papers.arxiv_2507_09740.mbbTransitionWeight_eq_max_of_endpoint_match`: endpoint
  matching optimality showing that candidate blocks whose predecessor endpoint matches the current
  block's endpoint maximize the transition weight.
- `Papers.arxiv_2507_09740.likelihoodToPushforwardRatio`: the likelihood-to-pushforward
  density ratio $\varphi(\widehat{Q(\underline{\bm{\lambda}})}) =
  \pi_{\mathcal{Y}}(\widehat{Q(\underline{\bm{\lambda}})} \mid \underline{\bm{Y}}) /
  \pi_Q(\widehat{Q(\underline{\bm{\lambda}})})$ of Equation (10) (`\label{eq:transform}`).
- `Papers.arxiv_2507_09740.rejectionMaxEnvelope`,
  `Papers.arxiv_2507_09740.normalizedRejectionRatio`,
  `Papers.arxiv_2507_09740.rejectionAccepts`,
  `Papers.arxiv_2507_09740.acceptedSampleSet`: the global maximum envelope $M$,
  normalized acceptance ratio $\eta_i = \varphi_i / M$, acceptance predicate $\eta_i \ge \xi_i$,
  and finite accepted sample index set of Algorithm 1 (`\label{algorithm}`).
- `Papers.arxiv_2507_09740.normalizedRejectionRatio_mem_Icc`: proof of the claim in
  Section 2.3 (line 438) that normalization by $M$ ensures $0 \le \eta_i \le 1$ for all $i$.
- `Papers.arxiv_2507_09740.rejectionAcceptanceWeight`,
  `Papers.arxiv_2507_09740.acceptedSubMeasure`,
  `Papers.arxiv_2507_09740.acceptedSubMeasure_eq_smul_withDensity`,
  `Papers.arxiv_2507_09740.cond_acceptedSubMeasure_eq_withDensity`: measure-theoretic
  rejection sampling exactness proving that normalizing the accepted sub-probability measure by its
  total acceptance mass $M^{-1}$ recovers the exact target posterior measure.

## Source correspondence

Source: `main.tex`, lines 327–448.

- Section 2.2 (`\label{subsec:data-distribution}`, lines 327–332):
  `Papers.arxiv_2507_09740.mbbContiguousBlock`,
  `Papers.arxiv_2507_09740.mbbContiguousBlock_def`,
  `Papers.arxiv_2507_09740.mbbContiguousBlock_apply`,
  `Papers.arxiv_2507_09740.mbbContiguousBlock_index_lt`,
  `Papers.arxiv_2507_09740.mbbConcatTrajectory`,
  `Papers.arxiv_2507_09740.mbbConcatTrajectory_def`,
  `Papers.arxiv_2507_09740.mbbConcatTrajectory_apply`,
  `Papers.arxiv_2507_09740.mbbConcatTrajectory_eq_mbbBlockIndex`,
  `Papers.arxiv_2507_09740.mbbConcatTrajectory_index_lt`.
- Section 2.2, Equation (9) (`\label{eq:mbb}`, lines 348–364):
  `Papers.arxiv_2507_09740.mbbTransitionWeight`,
  `Papers.arxiv_2507_09740.mbbTransitionWeight_def`,
  `Papers.arxiv_2507_09740.mbbTransitionWeight_of_ne_zero`,
  `Papers.arxiv_2507_09740.mbbTransitionWeight_zero_of_lt`,
  `Papers.arxiv_2507_09740.mbbTransitionWeight_zero_of_ge`,
  `Papers.arxiv_2507_09740.mbbTransitionSum`,
  `Papers.arxiv_2507_09740.mbbTransitionSum_def`,
  `Papers.arxiv_2507_09740.mbbTransitionProb`,
  `Papers.arxiv_2507_09740.mbbTransitionProb_def`,
  `Papers.arxiv_2507_09740.mbbTransitionProb_apply`,
  `Papers.arxiv_2507_09740.mbbTransitionWeight_nonneg`,
  `Papers.arxiv_2507_09740.mbbTransitionSum_nonneg`,
  `Papers.arxiv_2507_09740.mbbTransitionProb_nonneg`,
  `Papers.arxiv_2507_09740.sum_mbbTransitionProb_eq_one`,
  `Papers.arxiv_2507_09740.mbbTransitionProb_le_one`,
  `Papers.arxiv_2507_09740.mbbTransitionWeight_symm_endpoint`,
  `Papers.arxiv_2507_09740.mbbTransitionWeight_le_of_max_at_zero`,
  `Papers.arxiv_2507_09740.mbbTransitionWeight_eq_max_of_endpoint_match`,
  `Papers.arxiv_2507_09740.mbbTransitionWeight_le_of_endpoint_match`.
- Section 2.3, Equation (10) (`\label{eq:transform}`, lines 376–390):
  `Papers.arxiv_2507_09740.likelihoodToPushforwardRatio`,
  `Papers.arxiv_2507_09740.likelihoodToPushforwardRatio_def`,
  `Papers.arxiv_2507_09740.likelihoodToPushforwardRatio_apply`,
  `Papers.arxiv_2507_09740.likelihoodToPushforwardRatio_nonneg`,
  `Papers.arxiv_2507_09740.mul_likelihoodToPushforwardRatio_cancel`.
- Section 2.3, Algorithm 1 (`\label{algorithm}`, lines 414–443):
  `Papers.arxiv_2507_09740.rejectionMaxEnvelope`,
  `Papers.arxiv_2507_09740.rejectionMaxEnvelope_def`,
  `Papers.arxiv_2507_09740.normalizedRejectionRatio`,
  `Papers.arxiv_2507_09740.normalizedRejectionRatio_def`,
  `Papers.arxiv_2507_09740.normalizedRejectionRatio_apply`,
  `Papers.arxiv_2507_09740.rejectionAccepts`,
  `Papers.arxiv_2507_09740.rejectionAccepts_def`,
  `Papers.arxiv_2507_09740.rejectionAccepts_iff`,
  `Papers.arxiv_2507_09740.acceptedSampleSet`,
  `Papers.arxiv_2507_09740.acceptedSampleSet_def`,
  `Papers.arxiv_2507_09740.mem_acceptedSampleSet`,
  `Papers.arxiv_2507_09740.le_rejectionMaxEnvelope`,
  `Papers.arxiv_2507_09740.exists_eq_rejectionMaxEnvelope`,
  `Papers.arxiv_2507_09740.normalizedRejectionRatio_nonneg`,
  `Papers.arxiv_2507_09740.normalizedRejectionRatio_le_one`,
  `Papers.arxiv_2507_09740.normalizedRejectionRatio_mem_Icc`,
  `Papers.arxiv_2507_09740.normalizedRejectionRatio_eq_one_of_eq_maxEnvelope`,
  `Papers.arxiv_2507_09740.rejectionAccepts_of_eq_maxEnvelope`,
  `Papers.arxiv_2507_09740.normalizedRejectionRatio_of_eq_zero`,
  `Papers.arxiv_2507_09740.not_rejectionAccepts_of_eq_zero`,
  `Papers.arxiv_2507_09740.rejectionAcceptanceWeight`,
  `Papers.arxiv_2507_09740.rejectionAcceptanceWeight_def`,
  `Papers.arxiv_2507_09740.rejectionAcceptanceWeight_apply`,
  `Papers.arxiv_2507_09740.acceptedSubMeasure`,
  `Papers.arxiv_2507_09740.acceptedSubMeasure_def`,
  `Papers.arxiv_2507_09740.acceptedSubMeasure_eq_smul_withDensity`,
  `Papers.arxiv_2507_09740.acceptedSubMeasure_univ`,
  `Papers.arxiv_2507_09740.acceptedSubMeasure_univ_of_lintegral_eq_one`,
  `Papers.arxiv_2507_09740.cond_acceptedSubMeasure_eq_withDensity`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2507_09740

section MatchedBlockBootstrap

/-- Extraction of the $k$-th observation ($k \in \mathrm{Fin}\,l$) from the $b$-th contiguous block
($b \in \mathrm{Fin}\,(n - l + 1)$) of length $l$ in a state trajectory $y : \mathbb{N} \to
\mathbb{R}$ of length $n$, corresponding to $B_b(t'_k) = y(b + k)$ in Section 2.2 of
Olabiyi et al. (2025). -/
def mbbContiguousBlock (n l : ℕ) (y : ℕ → ℝ) (b : Fin (n - l + 1)) (k : Fin l) : ℝ :=
  y (ProbabilityTheory.mbbBlockIndex (fun _ : Fin 1 ↦ b) 0 k)

/-- Defining formula for `Papers.arxiv_2507_09740.mbbContiguousBlock`. -/
lemma mbbContiguousBlock_def (n l : ℕ) (y : ℕ → ℝ) (b : Fin (n - l + 1)) (k : Fin l) :
    mbbContiguousBlock n l y b k =
      y (ProbabilityTheory.mbbBlockIndex (fun _ : Fin 1 ↦ b) 0 k) := rfl

/-- Evaluation of `Papers.arxiv_2507_09740.mbbContiguousBlock` at block index $b$ and
intra-block offset $k$ shifts the trajectory index to $b + k$. -/
@[simp, grind =]
lemma mbbContiguousBlock_apply (n l : ℕ) (y : ℕ → ℝ) (b : Fin (n - l + 1)) (k : Fin l) :
    mbbContiguousBlock n l y b k = y (b.val + k.val) := rfl

/-- When $l \le n$, the trajectory index accessed by
`Papers.arxiv_2507_09740.mbbContiguousBlock` lies strictly below the sample length
$n$. -/
theorem mbbContiguousBlock_index_lt {n l : ℕ} (hl : l ≤ n) (b : Fin (n - l + 1)) (k : Fin l) :
    ProbabilityTheory.mbbBlockIndex (fun _ : Fin 1 ↦ b) 0 k < n :=
  ProbabilityTheory.mbbBlockIndex_lt hl (fun _ : Fin 1 ↦ b) 0 k

/-- Concatenated resampled sample path of $q$ blocks of length $l$ constructed from block draws
$\mathrm{draws} : \mathrm{Fin}\,q \to \mathrm{Fin}\,(n - l + 1)$ and indexed by
$\mathrm{step} \in \mathrm{Fin}\,q \times \mathrm{Fin}\,l$. -/
def mbbConcatTrajectory (n l q : ℕ) (y : ℕ → ℝ) (draws : Fin q → Fin (n - l + 1))
    (step : Fin q × Fin l) : ℝ :=
  mbbContiguousBlock n l y (draws step.1) step.2

/-- Defining formula for `Papers.arxiv_2507_09740.mbbConcatTrajectory`. -/
lemma mbbConcatTrajectory_def (n l q : ℕ) (y : ℕ → ℝ) (draws : Fin q → Fin (n - l + 1))
    (step : Fin q × Fin l) :
    mbbConcatTrajectory n l q y draws step = mbbContiguousBlock n l y (draws step.1) step.2 := rfl

/-- Evaluation of `Papers.arxiv_2507_09740.mbbConcatTrajectory` at block slot
$\mathrm{step}.1$ and intra-block offset $\mathrm{step}.2$. -/
@[simp, grind =]
lemma mbbConcatTrajectory_apply (n l q : ℕ) (y : ℕ → ℝ) (draws : Fin q → Fin (n - l + 1))
    (step : Fin q × Fin l) :
    mbbConcatTrajectory n l q y draws step = y ((draws step.1).val + step.2.val) := rfl

/-- `Papers.arxiv_2507_09740.mbbConcatTrajectory` coincides with indexing the state
trajectory $y$ by `ProbabilityTheory.mbbBlockIndex`. -/
lemma mbbConcatTrajectory_eq_mbbBlockIndex (n l q : ℕ) (y : ℕ → ℝ)
    (draws : ProbabilityTheory.MBBDraw n l q) (step : Fin q × Fin l) :
    mbbConcatTrajectory n l q y draws step =
      y (ProbabilityTheory.mbbBlockIndex draws step.1 step.2) := rfl

/-- When $l \le n$, every sample index accessed by
`Papers.arxiv_2507_09740.mbbConcatTrajectory` lies strictly below $n$. -/
theorem mbbConcatTrajectory_index_lt {n l q : ℕ} (hl : l ≤ n)
    (draws : ProbabilityTheory.MBBDraw n l q) (step : Fin q × Fin l) :
    ProbabilityTheory.mbbBlockIndex draws step.1 step.2 < n :=
  ProbabilityTheory.mbbBlockIndex_lt hl draws step.1 step.2

/-- Unnormalized matched block bootstrap (MBB) transition weight from current block
$b_q \in \mathrm{Fin}\,(n - l + 1)$ to candidate next block $b_j \in \mathrm{Fin}\,(n - l + 1)$
after $q$ resampled blocks of length $l$, with kernel density $\kappa : \mathbb{R} \to \mathbb{R}$
and bandwidth $h \in \mathbb{R}$, matching the three branches of Equation (9) (`\label{eq:mbb}`) in
Section 2.2 of Olabiyi et al. (2025). -/
noncomputable def mbbTransitionWeight (n l q : ℕ) (κ : ℝ → ℝ) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q b_j : Fin (n - l + 1)) : ℝ :=
  if b_j.val ≠ 0 then
    κ ((B b_q (l - 1) - B ⟨b_j.val - 1, by omega⟩ (l - 1)) / h)
  else if q * l < n then
    κ ((B ⟨min (b_q.val + 1) (n - l), by omega⟩ 0 - B ⟨0, Nat.succ_pos (n - l)⟩ 0) / h)
  else
    0

/-- Defining formula for `Papers.arxiv_2507_09740.mbbTransitionWeight`. -/
lemma mbbTransitionWeight_def (n l q : ℕ) (κ : ℝ → ℝ) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q b_j : Fin (n - l + 1)) :
    mbbTransitionWeight n l q κ h B b_q b_j =
      if b_j.val ≠ 0 then
        κ ((B b_q (l - 1) - B ⟨b_j.val - 1, by omega⟩ (l - 1)) / h)
      else if q * l < n then
        κ ((B ⟨min (b_q.val + 1) (n - l), by omega⟩ 0 - B ⟨0, Nat.succ_pos (n - l)⟩ 0) / h)
      else
        0 := rfl

/-- First branch of Equation (9) (`\label{eq:mbb}`): for $b_j \neq 0$ ($j \neq 1$ in $1$-indexed
block notation), the transition weight compares the last observation $t'_l$ of $B_q$ with the last
observation $t'_l$ of the predecessor block $B_{j-1}$. -/
@[simp, grind =]
lemma mbbTransitionWeight_of_ne_zero (n l q : ℕ) (κ : ℝ → ℝ) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q : Fin (n - l + 1))
    {b_j : Fin (n - l + 1)} (hb : b_j.val ≠ 0) :
    mbbTransitionWeight n l q κ h B b_q b_j =
      κ ((B b_q (l - 1) - B ⟨b_j.val - 1, by omega⟩ (l - 1)) / h) := by
  simp [mbbTransitionWeight_def, hb]

/-- Second branch of Equation (9) (`\label{eq:mbb}`): when $b_j = 0$ ($j = 1$ in $1$-indexed block
notation) and $q l < n$, the transition weight compares the first observation $t'_1$ of the
successor block with the first observation $t'_1$ of the initial block $B_1$. -/
@[simp, grind =]
lemma mbbTransitionWeight_zero_of_lt (n l q : ℕ) (κ : ℝ → ℝ) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q : Fin (n - l + 1))
    {b_j : Fin (n - l + 1)} (hb : b_j.val = 0) (hql : q * l < n) :
    mbbTransitionWeight n l q κ h B b_q b_j =
      κ ((B ⟨min (b_q.val + 1) (n - l), by omega⟩ 0 - B ⟨0, Nat.succ_pos (n - l)⟩ 0) / h) := by
  simp [mbbTransitionWeight_def, hb, hql]

/-- Third branch of Equation (9) (`\label{eq:mbb}`): when $b_j = 0$ ($j = 1$ in $1$-indexed block
notation) and $q l \ge n$, the transition weight to the initial block vanishes. -/
@[simp, grind =]
lemma mbbTransitionWeight_zero_of_ge (n l q : ℕ) (κ : ℝ → ℝ) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q : Fin (n - l + 1))
    {b_j : Fin (n - l + 1)} (hb : b_j.val = 0) (hql : n ≤ q * l) :
    mbbTransitionWeight n l q κ h B b_q b_j = 0 := by
  simp [mbbTransitionWeight_def, hb, not_lt.mpr hql]

/-- Row-normalizing sum of unnormalized MBB transition weights out of block $b_q$. -/
noncomputable def mbbTransitionSum (n l q : ℕ) (κ : ℝ → ℝ) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q : Fin (n - l + 1)) : ℝ :=
  ∑ k : Fin (n - l + 1), mbbTransitionWeight n l q κ h B b_q k

/-- Defining formula for `Papers.arxiv_2507_09740.mbbTransitionSum`. -/
lemma mbbTransitionSum_def (n l q : ℕ) (κ : ℝ → ℝ) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q : Fin (n - l + 1)) :
    mbbTransitionSum n l q κ h B b_q =
      ∑ k : Fin (n - l + 1), mbbTransitionWeight n l q κ h B b_q k := rfl

/-- Normalized Markov transition probability $p(B_q, B_j)$ from block $b_q$ to block $b_j$ in
Equation (9) (`\label{eq:mbb}`) of Olabiyi et al. (2025). -/
noncomputable def mbbTransitionProb (n l q : ℕ) (κ : ℝ → ℝ) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q b_j : Fin (n - l + 1)) : ℝ :=
  mbbTransitionWeight n l q κ h B b_q b_j /
    ∑ k : Fin (n - l + 1), mbbTransitionWeight n l q κ h B b_q k

/-- Defining formula for `Papers.arxiv_2507_09740.mbbTransitionProb`. -/
lemma mbbTransitionProb_def (n l q : ℕ) (κ : ℝ → ℝ) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q b_j : Fin (n - l + 1)) :
    mbbTransitionProb n l q κ h B b_q b_j =
      mbbTransitionWeight n l q κ h B b_q b_j /
        ∑ k : Fin (n - l + 1), mbbTransitionWeight n l q κ h B b_q k := rfl

/-- Expression for `Papers.arxiv_2507_09740.mbbTransitionProb` in terms of
`Papers.arxiv_2507_09740.mbbTransitionSum`. -/
@[simp, grind =]
lemma mbbTransitionProb_apply (n l q : ℕ) (κ : ℝ → ℝ) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q b_j : Fin (n - l + 1)) :
    mbbTransitionProb n l q κ h B b_q b_j =
      mbbTransitionWeight n l q κ h B b_q b_j / mbbTransitionSum n l q κ h B b_q := rfl

/-- For a nonnegative kernel density $\kappa \ge 0$, every MBB transition weight is nonnegative. -/
theorem mbbTransitionWeight_nonneg (n l q : ℕ) {κ : ℝ → ℝ} (hκ : ∀ u, 0 ≤ κ u) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q b_j : Fin (n - l + 1)) :
    0 ≤ mbbTransitionWeight n l q κ h B b_q b_j := by
  rw [mbbTransitionWeight_def]
  split_ifs
  · exact hκ _
  · exact hκ _
  · exact le_rfl

/-- For a nonnegative kernel density $\kappa \ge 0$, the row-normalizing transition sum is
nonnegative. -/
theorem mbbTransitionSum_nonneg (n l q : ℕ) {κ : ℝ → ℝ} (hκ : ∀ u, 0 ≤ κ u) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q : Fin (n - l + 1)) :
    0 ≤ mbbTransitionSum n l q κ h B b_q :=
  Finset.sum_nonneg fun k _ ↦ mbbTransitionWeight_nonneg n l q hκ h B b_q k

/-- For a nonnegative kernel density $\kappa \ge 0$, every MBB Markov transition probability is
nonnegative. -/
theorem mbbTransitionProb_nonneg (n l q : ℕ) {κ : ℝ → ℝ} (hκ : ∀ u, 0 ≤ κ u) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q b_j : Fin (n - l + 1)) :
    0 ≤ mbbTransitionProb n l q κ h B b_q b_j :=
  div_nonneg (mbbTransitionWeight_nonneg n l q hκ h B b_q b_j)
    (mbbTransitionSum_nonneg n l q hκ h B b_q)

/-- Whenever the total outgoing transition weight from $b_q$ is strictly positive, the normalized
MBB transition probabilities out of $b_q$ sum to $1$. -/
theorem sum_mbbTransitionProb_eq_one (n l q : ℕ) (κ : ℝ → ℝ) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q : Fin (n - l + 1))
    (hsum : 0 < ∑ k : Fin (n - l + 1), mbbTransitionWeight n l q κ h B b_q k) :
    ∑ b_j : Fin (n - l + 1), mbbTransitionProb n l q κ h B b_q b_j = 1 := by
  simp_rw [mbbTransitionProb_def, ← Finset.sum_div]
  exact div_self (ne_of_gt hsum)

/-- For a nonnegative kernel density $\kappa \ge 0$, every MBB Markov transition probability is
at most $1$. -/
theorem mbbTransitionProb_le_one (n l q : ℕ) {κ : ℝ → ℝ} (hκ : ∀ u, 0 ≤ κ u) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q b_j : Fin (n - l + 1)) :
    mbbTransitionProb n l q κ h B b_q b_j ≤ 1 := by
  rw [mbbTransitionProb_def]
  have hle : mbbTransitionWeight n l q κ h B b_q b_j ≤
      ∑ k : Fin (n - l + 1), mbbTransitionWeight n l q κ h B b_q k :=
    Finset.single_le_sum (fun k _ ↦ mbbTransitionWeight_nonneg n l q hκ h B b_q k)
      (Finset.mem_univ b_j)
  exact div_le_one_of_le₀ hle (mbbTransitionSum_nonneg n l q hκ h B b_q)

/-- For a symmetric probability density $\kappa(-u) = \kappa(u)$ (Section 2.2, line 361), the
endpoint discrepancy weight for $b_j \neq 0$ is symmetric in the endpoints of $B_q$ and
$B_{j-1}$. -/
theorem mbbTransitionWeight_symm_endpoint (n l q : ℕ) {κ : ℝ → ℝ} (hκ : ∀ u, κ (-u) = κ u)
    (h : ℝ) (B : Fin (n - l + 1) → ℕ → ℝ) (b_q : Fin (n - l + 1))
    {b_j : Fin (n - l + 1)} (hb : b_j.val ≠ 0) :
    mbbTransitionWeight n l q κ h B b_q b_j =
      κ ((B ⟨b_j.val - 1, by omega⟩ (l - 1) - B b_q (l - 1)) / h) := by
  rw [mbbTransitionWeight_of_ne_zero n l q κ h B b_q hb]
  have hneg : (B b_q (l - 1) - B ⟨b_j.val - 1, by omega⟩ (l - 1)) / h =
      -((B ⟨b_j.val - 1, by omega⟩ (l - 1) - B b_q (l - 1)) / h) := by ring
  rw [hneg, hκ]

/-- When the kernel $\kappa$ attains its global maximum at $0$ ($\forall u,\; \kappa(u) \le
\kappa(0)$), every non-initial candidate block $b_j$ ($b_j \neq 0$) has transition weight bounded
above by $\kappa(0)$. -/
theorem mbbTransitionWeight_le_of_max_at_zero (n l q : ℕ) {κ : ℝ → ℝ} (hκ : ∀ u, κ u ≤ κ 0)
    (h : ℝ) (B : Fin (n - l + 1) → ℕ → ℝ) (b_q : Fin (n - l + 1))
    {b_j : Fin (n - l + 1)} (hb : b_j.val ≠ 0) :
    mbbTransitionWeight n l q κ h B b_q b_j ≤ κ 0 := by
  rw [mbbTransitionWeight_of_ne_zero n l q κ h B b_q hb]
  exact hκ _

/-- When the last observation of $B_q$ matches the last observation of the predecessor block
$B_{j-1}$ ($b_j \neq 0$), the transition weight attains $\kappa(0)$. -/
theorem mbbTransitionWeight_eq_max_of_endpoint_match (n l q : ℕ) (κ : ℝ → ℝ) (h : ℝ)
    (B : Fin (n - l + 1) → ℕ → ℝ) (b_q : Fin (n - l + 1))
    {b_j : Fin (n - l + 1)} (hb : b_j.val ≠ 0)
    (hmatch : B b_q (l - 1) = B ⟨b_j.val - 1, by omega⟩ (l - 1)) :
    mbbTransitionWeight n l q κ h B b_q b_j = κ 0 := by
  rw [mbbTransitionWeight_of_ne_zero n l q κ h B b_q hb, hmatch, sub_self, zero_div]

/-- Endpoint matching optimality (Section 2.2, lines 331–332 and 361): when $\kappa$ attains its
maximum at $0$, any block $b_j$ ($b_j \neq 0$) whose predecessor $B_{j-1}$ matches the final
observation of $B_q$ maximizes the MBB transition weight among all non-initial blocks $b_k$
($b_k \neq 0$). -/
theorem mbbTransitionWeight_le_of_endpoint_match (n l q : ℕ) {κ : ℝ → ℝ} (hκ : ∀ u, κ u ≤ κ 0)
    (h : ℝ) (B : Fin (n - l + 1) → ℕ → ℝ) (b_q : Fin (n - l + 1))
    {b_j b_k : Fin (n - l + 1)} (hb_j : b_j.val ≠ 0) (hb_k : b_k.val ≠ 0)
    (hmatch : B b_q (l - 1) = B ⟨b_j.val - 1, by omega⟩ (l - 1)) :
    mbbTransitionWeight n l q κ h B b_q b_k ≤ mbbTransitionWeight n l q κ h B b_q b_j := by
  rw [mbbTransitionWeight_eq_max_of_endpoint_match n l q κ h B b_q hb_j hmatch]
  exact mbbTransitionWeight_le_of_max_at_zero n l q hκ h B b_q hb_k

end MatchedBlockBootstrap

section RejectionSampling

/-- The likelihood-to-pushforward density ratio
$\varphi(q) = \pi_{\mathcal{Y}}(q \mid \underline{\bm{Y}}) / \pi_Q(q)$ of Equation (10)
(`\label{eq:transform}`) in Section 2.3 of Olabiyi et al. (2025). -/
noncomputable def likelihoodToPushforwardRatio {β : Type*} (π_Y π_Q : β → ℝ) (q : β) : ℝ :=
  π_Y q / π_Q q

/-- Defining formula for `Papers.arxiv_2507_09740.likelihoodToPushforwardRatio`. -/
lemma likelihoodToPushforwardRatio_def {β : Type*} (π_Y π_Q : β → ℝ) (q : β) :
    likelihoodToPushforwardRatio π_Y π_Q q = π_Y q / π_Q q := rfl

/-- Evaluation of `Papers.arxiv_2507_09740.likelihoodToPushforwardRatio` at $q$. -/
@[simp, grind =]
lemma likelihoodToPushforwardRatio_apply {β : Type*} (π_Y π_Q : β → ℝ) (q : β) :
    likelihoodToPushforwardRatio π_Y π_Q q = π_Y q / π_Q q := rfl

/-- The likelihood-to-pushforward ratio $\varphi(q)$ is nonnegative whenever the likelihood and
pushforward densities are nonnegative at $q$. -/
theorem likelihoodToPushforwardRatio_nonneg {β : Type*} {π_Y π_Q : β → ℝ} {q : β}
    (hY : 0 ≤ π_Y q) (hQ : 0 ≤ π_Q q) :
    0 ≤ likelihoodToPushforwardRatio π_Y π_Q q :=
  div_nonneg hY hQ

/-- Multiplying the pushforward density $\pi_Q(q)$ by the ratio $\varphi(q)$ recovers the
likelihood $\pi_{\mathcal{Y}}(q \mid \underline{\bm{Y}})$ wherever $\pi_Q(q) \neq 0$. -/
theorem mul_likelihoodToPushforwardRatio_cancel {β : Type*} (π_Y π_Q : β → ℝ) {q : β}
    (hQ : π_Q q ≠ 0) :
    π_Q q * likelihoodToPushforwardRatio π_Y π_Q q = π_Y q :=
  mul_div_cancel₀ (π_Y q) hQ

/-- The global maximum envelope
$M = \max_{1 \le i \le N+1} \varphi(\widehat{Q(\underline{\bm{\lambda}}_i)})$
in Algorithm 1 (`\label{algorithm}`, line 420) of Olabiyi et al. (2025). -/
def rejectionMaxEnvelope {N : ℕ} (φ_val : Fin (N + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty φ_val

/-- Defining formula for `Papers.arxiv_2507_09740.rejectionMaxEnvelope`. -/
lemma rejectionMaxEnvelope_def {N : ℕ} (φ_val : Fin (N + 1) → ℝ) :
    rejectionMaxEnvelope φ_val = Finset.univ.sup' Finset.univ_nonempty φ_val := rfl

/-- The normalized acceptance ratio $\eta_i = \varphi_i / M$ in Algorithm 1 (`\label{algorithm}`,
line 424) of Olabiyi et al. (2025). -/
noncomputable def normalizedRejectionRatio (φ_i M : ℝ) : ℝ :=
  φ_i / M

/-- Defining formula for `Papers.arxiv_2507_09740.normalizedRejectionRatio`. -/
lemma normalizedRejectionRatio_def (φ_i M : ℝ) :
    normalizedRejectionRatio φ_i M = φ_i / M := rfl

/-- Evaluation of `Papers.arxiv_2507_09740.normalizedRejectionRatio`. -/
@[simp, grind =]
lemma normalizedRejectionRatio_apply (φ_i M : ℝ) :
    normalizedRejectionRatio φ_i M = φ_i / M := rfl

/-- The acceptance criterion $\eta_i \ge \xi_i$ of Algorithm 1 (`\label{algorithm}`, line 425) for
a uniform draw $\xi_i \sim \mathrm{Uniform}(0, 1)$. -/
def rejectionAccepts (φ_i M ξ_i : ℝ) : Prop :=
  ξ_i ≤ normalizedRejectionRatio φ_i M

/-- Defining formula for `Papers.arxiv_2507_09740.rejectionAccepts`. -/
lemma rejectionAccepts_def (φ_i M ξ_i : ℝ) :
    rejectionAccepts φ_i M ξ_i = (ξ_i ≤ normalizedRejectionRatio φ_i M) := rfl

/-- Characterization of `Papers.arxiv_2507_09740.rejectionAccepts` as $\xi_i \le
\varphi_i / M$. -/
@[simp, grind =]
lemma rejectionAccepts_iff (φ_i M ξ_i : ℝ) :
    rejectionAccepts φ_i M ξ_i ↔ ξ_i ≤ φ_i / M := Iff.rfl

/-- The finite set of accepted prior sample indices $\{i \in \mathrm{Fin}\,(N + 1) \mid \eta_i \ge
\xi_i\}$ produced by Algorithm 1 (`\label{algorithm}`, lines 421–431). -/
noncomputable def acceptedSampleSet {N : ℕ} (φ_val ξ : Fin (N + 1) → ℝ) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun i ↦
    normalizedRejectionRatio (φ_val i) (rejectionMaxEnvelope φ_val) ≥ ξ i

/-- Defining formula for `Papers.arxiv_2507_09740.acceptedSampleSet`. -/
lemma acceptedSampleSet_def {N : ℕ} (φ_val ξ : Fin (N + 1) → ℝ) :
    acceptedSampleSet φ_val ξ =
      Finset.univ.filter fun i ↦
        normalizedRejectionRatio (φ_val i) (rejectionMaxEnvelope φ_val) ≥ ξ i := rfl

/-- Membership of sample index $i$ in `Papers.arxiv_2507_09740.acceptedSampleSet`. -/
@[simp, grind =]
lemma mem_acceptedSampleSet {N : ℕ} (φ_val ξ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    i ∈ acceptedSampleSet φ_val ξ ↔
      ξ i ≤ normalizedRejectionRatio (φ_val i) (rejectionMaxEnvelope φ_val) := by
  simp [acceptedSampleSet_def]

/-- Every sample ratio $\varphi_i$ is bounded above by the envelope $M =
\mathrm{rejectionMaxEnvelope}(\varphi_{\mathrm{val}})$. -/
theorem le_rejectionMaxEnvelope {N : ℕ} (φ_val : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    φ_val i ≤ rejectionMaxEnvelope φ_val :=
  Finset.le_sup' φ_val (Finset.mem_univ i)

/-- The finite sample envelope $M = \mathrm{rejectionMaxEnvelope}(\varphi_{\mathrm{val}})$ is
attained at some sample index $i \in \mathrm{Fin}\,(N + 1)$. -/
theorem exists_eq_rejectionMaxEnvelope {N : ℕ} (φ_val : Fin (N + 1) → ℝ) :
    ∃ i : Fin (N + 1), φ_val i = rejectionMaxEnvelope φ_val := by
  simpa only [rejectionMaxEnvelope_def, Finset.mem_univ, true_and, eq_comm] using
    Finset.exists_mem_eq_sup' Finset.univ_nonempty φ_val

/-- When all ratio evaluations $\varphi_i$ are nonnegative and $M > 0$, every normalized ratio
$\eta_i$ is nonnegative. -/
theorem normalizedRejectionRatio_nonneg {N : ℕ} {φ_val : Fin (N + 1) → ℝ}
    (hφ : ∀ i, 0 ≤ φ_val i) (hM : 0 < rejectionMaxEnvelope φ_val) (i : Fin (N + 1)) :
    0 ≤ normalizedRejectionRatio (φ_val i) (rejectionMaxEnvelope φ_val) :=
  div_nonneg (hφ i) hM.le

/-- Normalization bound of Algorithm 1 (Section 2.3, line 438): the normalization constant $M$ in
Algorithm 1 ensures that all ratios satisfy $\eta_i \le 1$. -/
theorem normalizedRejectionRatio_le_one {N : ℕ} (φ_val : Fin (N + 1) → ℝ)
    (hM : 0 < rejectionMaxEnvelope φ_val) (i : Fin (N + 1)) :
    normalizedRejectionRatio (φ_val i) (rejectionMaxEnvelope φ_val) ≤ 1 :=
  (div_le_one hM).mpr (le_rejectionMaxEnvelope φ_val i)

/-- Algorithm 1 normalization interval bound (Section 2.3, line 438): if $\varphi_i \ge 0$ for all
$i$ and $M > 0$, then every normalized ratio lies in $[0, 1]$. -/
theorem normalizedRejectionRatio_mem_Icc {N : ℕ} {φ_val : Fin (N + 1) → ℝ}
    (hφ : ∀ i, 0 ≤ φ_val i) (hM : 0 < rejectionMaxEnvelope φ_val) (i : Fin (N + 1)) :
    normalizedRejectionRatio (φ_val i) (rejectionMaxEnvelope φ_val) ∈ Set.Icc 0 1 :=
  ⟨normalizedRejectionRatio_nonneg hφ hM i, normalizedRejectionRatio_le_one φ_val hM i⟩

/-- At any maximizing index $i$ where $\varphi_i = M > 0$, the normalized ratio $\eta_i$ equals
$1$. -/
theorem normalizedRejectionRatio_eq_one_of_eq_maxEnvelope {N : ℕ} {φ_val : Fin (N + 1) → ℝ}
    {i : Fin (N + 1)} (hi : φ_val i = rejectionMaxEnvelope φ_val)
    (hM : 0 < rejectionMaxEnvelope φ_val) :
    normalizedRejectionRatio (φ_val i) (rejectionMaxEnvelope φ_val) = 1 := by
  rw [normalizedRejectionRatio_def, hi, div_self (ne_of_gt hM)]

/-- At any maximizing index $i$ where $\varphi_i = M > 0$, the sample is accepted into
`Papers.arxiv_2507_09740.acceptedSampleSet` for every uniform draw $\xi_i \le 1$. -/
theorem rejectionAccepts_of_eq_maxEnvelope {N : ℕ} {φ_val ξ : Fin (N + 1) → ℝ}
    {i : Fin (N + 1)} (hi : φ_val i = rejectionMaxEnvelope φ_val)
    (hM : 0 < rejectionMaxEnvelope φ_val) (hξ : ξ i ≤ 1) :
    i ∈ acceptedSampleSet φ_val ξ := by
  rw [mem_acceptedSampleSet, normalizedRejectionRatio_eq_one_of_eq_maxEnvelope hi hM]
  exact hξ

/-- At any sample index $i$ with $\varphi_i = 0$, the normalized acceptance ratio vanishes. -/
theorem normalizedRejectionRatio_of_eq_zero {φ_i : ℝ} (hφ : φ_i = 0) (M : ℝ) :
    normalizedRejectionRatio φ_i M = 0 := by
  simp [hφ]

/-- At any sample index $i$ where $\varphi_i = 0$, the sample is rejected whenever the uniform draw
satisfies $\xi_i > 0$. -/
theorem not_rejectionAccepts_of_eq_zero {N : ℕ} {φ_val ξ : Fin (N + 1) → ℝ}
    {i : Fin (N + 1)} (hi : φ_val i = 0) (hξ : 0 < ξ i) :
    i ∉ acceptedSampleSet φ_val ξ := by
  rw [mem_acceptedSampleSet, normalizedRejectionRatio_of_eq_zero hi]
  exact not_le.mpr hξ

/-- Pointwise acceptance probability weight
$\mathrm{ofReal}(\varphi(Q(\lambda)) / M) \in [0, \infty]$ of a prior parameter
$\lambda \in \Lambda$ under Algorithm 1 with forward map $Q : \Lambda \to \beta$, ratio
$\varphi : \beta \to \mathbb{R}$, and envelope $M \in \mathbb{R}$. -/
noncomputable def rejectionAcceptanceWeight {Λ β : Type*} (Q : Λ → β) (φ : β → ℝ) (M : ℝ)
    (lam : Λ) : ℝ≥0∞ :=
  ENNReal.ofReal (φ (Q lam) / M)

/-- Defining formula for `Papers.arxiv_2507_09740.rejectionAcceptanceWeight`. -/
lemma rejectionAcceptanceWeight_def {Λ β : Type*} (Q : Λ → β) (φ : β → ℝ) (M : ℝ) (lam : Λ) :
    rejectionAcceptanceWeight Q φ M lam = ENNReal.ofReal (φ (Q lam) / M) := rfl

/-- Evaluation of `Papers.arxiv_2507_09740.rejectionAcceptanceWeight` at $\lambda$. -/
@[simp, grind =]
lemma rejectionAcceptanceWeight_apply {Λ β : Type*} (Q : Λ → β) (φ : β → ℝ) (M : ℝ) (lam : Λ) :
    rejectionAcceptanceWeight Q φ M lam = ENNReal.ofReal (φ (Q lam) / M) := rfl

/-- The unnormalized accepted sub-probability measure on parameter space $\Lambda$ obtained by
weighting the prior measure $\mu_{\mathrm{prior}}$ by the pointwise acceptance probability
`Papers.arxiv_2507_09740.rejectionAcceptanceWeight`. -/
noncomputable def acceptedSubMeasure {Λ β : Type*} [MeasurableSpace Λ] (Q : Λ → β)
    (μ_prior : Measure Λ) (φ : β → ℝ) (M : ℝ) : Measure Λ :=
  μ_prior.withDensity (rejectionAcceptanceWeight Q φ M)

/-- Defining formula for `Papers.arxiv_2507_09740.acceptedSubMeasure`. -/
lemma acceptedSubMeasure_def {Λ β : Type*} [MeasurableSpace Λ] (Q : Λ → β)
    (μ_prior : Measure Λ) (φ : β → ℝ) (M : ℝ) :
    acceptedSubMeasure Q μ_prior φ M =
      μ_prior.withDensity (rejectionAcceptanceWeight Q φ M) := rfl

/-- For any positive envelope $M > 0$, the accepted sub-probability measure equals $M^{-1}$ times
the target posterior measure $\mu_{\mathrm{prior}}.\mathrm{withDensity}(\lambda \mapsto
\mathrm{ofReal}(\varphi(Q(\lambda))))$. -/
theorem acceptedSubMeasure_eq_smul_withDensity {Λ β : Type*} [MeasurableSpace Λ] (Q : Λ → β)
    (μ_prior : Measure Λ) (φ : β → ℝ) {M : ℝ} (hM : 0 < M) :
    acceptedSubMeasure Q μ_prior φ M =
      ENNReal.ofReal M⁻¹ •
        μ_prior.withDensity (fun lam ↦ ENNReal.ofReal (φ (Q lam))) := by
  ext s hs
  rw [acceptedSubMeasure_def, withDensity_apply _ hs, smul_apply, withDensity_apply _ hs,
    smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun lam ↦ ?_
  rw [rejectionAcceptanceWeight_def, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hM.le)]

/-- The total acceptance mass of `Papers.arxiv_2507_09740.acceptedSubMeasure` over the
parameter space $\Lambda$ equals
$M^{-1} \int^- \mathrm{ofReal}(\varphi(Q(\lambda)))\,d\mu_{\mathrm{prior}}$. -/
theorem acceptedSubMeasure_univ {Λ β : Type*} [MeasurableSpace Λ] (Q : Λ → β)
    (μ_prior : Measure Λ) (φ : β → ℝ) {M : ℝ} (hM : 0 < M) :
    acceptedSubMeasure Q μ_prior φ M Set.univ =
      ENNReal.ofReal M⁻¹ * ∫⁻ lam, ENNReal.ofReal (φ (Q lam)) ∂μ_prior := by
  rw [acceptedSubMeasure_eq_smul_withDensity Q μ_prior φ hM, smul_apply,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]

/-- When the target posterior density $\varphi \circ Q$ integrates to $1$ against
$\mu_{\mathrm{prior}}$, the total acceptance probability of Algorithm 1 equals $M^{-1}$. -/
theorem acceptedSubMeasure_univ_of_lintegral_eq_one {Λ β : Type*} [MeasurableSpace Λ] (Q : Λ → β)
    (μ_prior : Measure Λ) (φ : β → ℝ) {M : ℝ} (hM : 0 < M)
    (hnorm : ∫⁻ lam, ENNReal.ofReal (φ (Q lam)) ∂μ_prior = 1) :
    acceptedSubMeasure Q μ_prior φ M Set.univ = ENNReal.ofReal M⁻¹ := by
  rw [acceptedSubMeasure_univ Q μ_prior φ hM, hnorm, mul_one]

/-- Measure-theoretic rejection sampling exactness (Section 2.3, Algorithm 1): when $M > 0$ and
$\int^- \mathrm{ofReal}(\varphi(Q(\lambda)))\,d\mu_{\mathrm{prior}} = 1$, conditioning
`Papers.arxiv_2507_09740.acceptedSubMeasure` on acceptance (normalizing by its inverse
total mass) recovers the exact target posterior measure
$\mu_{\mathrm{prior}}.\mathrm{withDensity}(\lambda \mapsto
\mathrm{ofReal}(\varphi(Q(\lambda))))$. -/
theorem cond_acceptedSubMeasure_eq_withDensity {Λ β : Type*} [MeasurableSpace Λ] (Q : Λ → β)
    (μ_prior : Measure Λ) (φ : β → ℝ) {M : ℝ} (hM : 0 < M)
    (hnorm : ∫⁻ lam, ENNReal.ofReal (φ (Q lam)) ∂μ_prior = 1) :
    (acceptedSubMeasure Q μ_prior φ M Set.univ)⁻¹ • acceptedSubMeasure Q μ_prior φ M =
      μ_prior.withDensity (fun lam ↦ ENNReal.ofReal (φ (Q lam))) := by
  rw [acceptedSubMeasure_univ_of_lintegral_eq_one Q μ_prior φ hM hnorm,
    acceptedSubMeasure_eq_smul_withDensity Q μ_prior φ hM, smul_smul]
  have hne_zero : ENNReal.ofReal M⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hM)
  rw [ENNReal.inv_mul_cancel hne_zero ENNReal.ofReal_ne_top, one_smul]

end RejectionSampling

end Papers.arxiv_2507_09740
