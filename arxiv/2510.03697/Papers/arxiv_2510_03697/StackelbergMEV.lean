module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, Paolo Serafino, "A
   Time-Bound Signature Scheme for Blockchains", arXiv:2510.03697v1,
   https://arxiv.org/abs/2510.03697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03697.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Stackelberg Model of EIP-1559 with MEV Extraction and Time-Bound Signatures

Formalizes Section 5 (`sec:stack_model`, `main.tex:401-553`) of Benjamin Marsh and Paolo
Serafino, *"A Time-Bound Signature Scheme for Blockchains"* (`arXiv:2510.03697`).

## Main definitions

* `Papers.arxiv_2510_03697.MEVExtractionCurve`: the monotone MEV extraction curve
  $\Delta_i : \mathbb{N} \to \mathbb{R}$ vanishing for $t \le t_i$ and converging to its
  asymptote $\delta_i$ (`main.tex:423-425`).
* `Papers.arxiv_2510_03697.InclusionThresholdCDF`: continuous, monotone, bounded-support
  cumulative distribution function $F_I$ of the future-block minimum inclusion value $I$
  (`main.tex:431`), with density predicate `HasMonotoneDensity`.
* `Papers.arxiv_2510_03697.bidderUtility`: bidder $i$'s utility $u_i(\tau_i, \mathbf{x})$
  (`eq:bidder_utility`, `main.tex:436`).
* `Papers.arxiv_2510_03697.producerUtilityPublic`,
  `Papers.arxiv_2510_03697.producerUtilityPrivate`: block producer utilities in public and
  private mempools (`eq:miner_utility`, `main.tex:453, 469`).
* `Papers.arxiv_2510_03697.TBBid`, `Papers.arxiv_2510_03697.tbBidderUtility`,
  `Papers.arxiv_2510_03697.tbProducerUtility`,
  `Papers.arxiv_2510_03697.tbProducerEquilibriumRule`: the expanded Stackelberg game when
  bidders include a TB-Sig expiry height $t_e$ (`main.tex:514-531`).

## Main results

* **Lemma 2 (`thm:min_bid`, `main.tex:460-470`)**:
  `Papers.arxiv_2510_03697.min_bid_public_strict`,
  `Papers.arxiv_2510_03697.min_bid_public_weak`,
  `Papers.arxiv_2510_03697.min_bid_private_strict`, and
  `Papers.arxiv_2510_03697.min_bid_private_weak`.
* **Proposition 1 (Public mempool, `main.tex:474-489`)**:
  `Papers.arxiv_2510_03697.public_mempool_delayed_of_gt` and
  `Papers.arxiv_2510_03697.public_mempool_exists_mev_delayed`.
* **Proposition 2 (Private mempool, `main.tex:500-512`)**:
  `Papers.arxiv_2510_03697.private_mempool_delayed_of_gt` and
  `Papers.arxiv_2510_03697.private_mempool_exists_mev_delayed`.
* **Proposition 3 (Time-bound EIP-1559 equilibrium, `main.tex:521-531`)**:
  `Papers.arxiv_2510_03697.bidder_weakly_prefers_immediate`,
  `Papers.arxiv_2510_03697.tbProducer_immediate_bestResponse_of_expiry_eq`,
  `Papers.arxiv_2510_03697.timeBound_stackelberg_equilibrium`, and
  `Papers.arxiv_2510_03697.timeBound_stackelberg_eps_strict`.
-/

public section

namespace Papers.arxiv_2510_03697

/-! ### MEV extraction curve and inclusion-threshold CDF (`main.tex:423-432`) -/

/-- The MEV extraction curve $\Delta_i : \mathbb{N} \to \mathbb{R}$ for transaction $i$
(`main.tex:423-425`): vanishes at or before issue height $t_i$, is monotone non-decreasing,
and approaches a horizontal asymptote $\delta_i$ as $t \to \infty$. -/
@[ext]
structure MEVExtractionCurve where
  /-- The block height $t_i$ at which transaction $i$ is issued. -/
  issueHeight : ℕ
  /-- MEV extractable after block height $t$. -/
  extract : ℕ → ℝ
  /-- Horizontal asymptote $\delta_i$ representing maximum extractable MEV. -/
  asymptote : ℝ
  /-- Condition (i): $\Delta_i(t) = 0$ for all $t \le t_i$. -/
  zero_of_le : ∀ t ≤ issueHeight, extract t = 0
  /-- Condition (ii): $\Delta_i(t) \to \delta_i$ as $t \to \infty$. -/
  tendsto_asymptote : Filter.Tendsto extract Filter.atTop (nhds asymptote)
  /-- Condition (iii): $\Delta_i$ is monotone non-decreasing. -/
  monotone : Monotone extract

/-- Every MEV extraction curve is nonnegative at every block height $t$. -/
theorem MEVExtractionCurve.extract_nonneg (C : MEVExtractionCurve) (t : ℕ) :
    0 ≤ C.extract t := by
  by_cases h : t ≤ C.issueHeight
  · rw [C.zero_of_le t h]
  · have hge : C.issueHeight ≤ t := le_of_not_ge h
    calc (0 : ℝ) = C.extract C.issueHeight := (C.zero_of_le C.issueHeight le_rfl).symm
      _ ≤ C.extract t := C.monotone hge

/-- Every value of a monotone MEV curve is bounded above by its asymptote $\delta_i$. -/
theorem MEVExtractionCurve.extract_le_asymptote (C : MEVExtractionCurve) (t : ℕ) :
    C.extract t ≤ C.asymptote :=
  ge_of_tendsto C.tendsto_asymptote
    (Filter.eventually_atTop.mpr ⟨t, fun _ hs => C.monotone hs⟩)

/-- The asymptotic ceiling $\delta_i$ of a MEV extraction curve is nonnegative. -/
theorem MEVExtractionCurve.asymptote_nonneg (C : MEVExtractionCurve) :
    0 ≤ C.asymptote :=
  (C.extract_nonneg C.issueHeight).trans (C.extract_le_asymptote C.issueHeight)

/-- The cumulative distribution function $F_I : \mathbb{R} \to \mathbb{R}$ of the future-block
minimum inclusion threshold $I$ (`main.tex:431`): continuous, monotone non-decreasing, taking
values in $[0, 1]$, and supported on a bounded interval `[lowerBound, upperBound]`. -/
@[ext]
structure InclusionThresholdCDF where
  /-- The cumulative distribution function $F_I$. -/
  cdf : ℝ → ℝ
  /-- $F_I$ is continuous. -/
  continuous : Continuous cdf
  /-- $F_I$ is monotone non-decreasing. -/
  monotone : Monotone cdf
  /-- $0 \le F_I(x)$ for all $x \in \mathbb{R}$. -/
  nonneg : ∀ x, 0 ≤ cdf x
  /-- $F_I(x) \le 1$ for all $x \in \mathbb{R}$. -/
  le_one : ∀ x, cdf x ≤ 1
  /-- Lower endpoint of the bounded support. -/
  lowerBound : ℝ
  /-- Upper endpoint of the bounded support. -/
  upperBound : ℝ
  /-- $F_I(x) = 0$ at and below `lowerBound`. -/
  cdf_eq_zero_of_le : ∀ x ≤ lowerBound, cdf x = 0
  /-- $F_I(x) = 1$ at and above `upperBound`. -/
  cdf_eq_one_of_ge : ∀ x ≥ upperBound, cdf x = 1

/-- Density regularity condition from `main.tex:431`: `f` is a monotone non-decreasing
probability density function of `F` on its support `[F.lowerBound, F.upperBound]`. -/
def InclusionThresholdCDF.HasMonotoneDensity (F : InclusionThresholdCDF) (f : ℝ → ℝ) : Prop :=
  MonotoneOn f (Set.Icc F.lowerBound F.upperBound) ∧
    ∀ x ∈ Set.Icc F.lowerBound F.upperBound,
      HasDerivWithinAt F.cdf (f x) (Set.Icc F.lowerBound F.upperBound) x

/-- Characterization of `InclusionThresholdCDF.HasMonotoneDensity`. -/
theorem InclusionThresholdCDF.hasMonotoneDensity_iff (F : InclusionThresholdCDF) (f : ℝ → ℝ) :
    F.HasMonotoneDensity f ↔
      MonotoneOn f (Set.Icc F.lowerBound F.upperBound) ∧
        ∀ x ∈ Set.Icc F.lowerBound F.upperBound,
          HasDerivWithinAt F.cdf (f x) (Set.Icc F.lowerBound F.upperBound) x :=
  Iff.rfl

/-! ### Bidder and producer utilities (`eq:bidder_utility`, `eq:miner_utility`) -/

/-- `{0, 1}` indicator coercion of a producer inclusion choice `x : Bool` (`true` = immediate
inclusion $x_i = 1$, `false` = delayed inclusion $x_i = 0$). -/
def inclusionIndicator (x : Bool) : ℝ :=
  if x then 1 else 0

/-- `inclusionIndicator true = 1`. -/
@[simp]
theorem inclusionIndicator_true : inclusionIndicator true = 1 := by rfl

/-- `inclusionIndicator false = 0`. -/
@[simp]
theorem inclusionIndicator_false : inclusionIndicator false = 0 := by rfl

/-- Bidder $i$'s expected utility $u_i(\tau_i, \mathbf{x})$ (`eq:bidder_utility`,
`main.tex:436`), where `v = vBar - bf` is net valuation, `τ` is tip, `Δ` is MEV estimate,
and `x` indicates immediate (`true`) vs. delayed (`false`) inclusion. -/
def bidderUtility (v τ Δ : ℝ) (F : ℝ → ℝ) (x : Bool) : ℝ :=
  inclusionIndicator x * (v - τ) + (1 - inclusionIndicator x) * F (τ + Δ) * (v - τ)

/-- Immediate inclusion gives bidder $i$ utility $v_i - \tau_i$. -/
@[simp]
theorem bidderUtility_true (v τ Δ : ℝ) (F : ℝ → ℝ) :
    bidderUtility v τ Δ F true = v - τ := by
  simp [bidderUtility]

/-- Delayed inclusion gives bidder $i$ expected utility $F_I(\tau_i + \Delta_i)(v_i - \tau_i)$. -/
@[simp]
theorem bidderUtility_false (v τ Δ : ℝ) (F : ℝ → ℝ) :
    bidderUtility v τ Δ F false = F (τ + Δ) * (v - τ) := by
  simp [bidderUtility]

/-- Single-transaction producer utility in a **public mempool** (`eq:miner_utility`,
`main.tex:453`): $\tau_i$ if included immediately, and
$F_I(\Delta_i + \tau_i)(\Delta_i + \tau_i)\rho$ if delayed. -/
def producerTxUtilityPublic (τ Δ : ℝ) (F : ℝ → ℝ) (ρ : ℝ) (x : Bool) : ℝ :=
  inclusionIndicator x * τ + (1 - inclusionIndicator x) * (F (Δ + τ) * (Δ + τ) * ρ)

/-- Immediate-inclusion public-mempool utility for transaction $i$ is $\tau_i$. -/
@[simp]
theorem producerTxUtilityPublic_true (τ Δ : ℝ) (F : ℝ → ℝ) (ρ : ℝ) :
    producerTxUtilityPublic τ Δ F ρ true = τ := by
  simp [producerTxUtilityPublic]

/-- Delayed-inclusion public-mempool utility for transaction $i$ is
$F_I(\Delta_i + \tau_i)(\Delta_i + \tau_i)\rho$. -/
@[simp]
theorem producerTxUtilityPublic_false (τ Δ : ℝ) (F : ℝ → ℝ) (ρ : ℝ) :
    producerTxUtilityPublic τ Δ F ρ false = F (Δ + τ) * (Δ + τ) * ρ := by
  simp [producerTxUtilityPublic]

/-- Single-transaction producer utility in a **private mempool** (`main.tex:469`):
$\tau_i$ if included immediately, and $F_I(\Delta_i + \tau_i)(\Delta_i + \tau_i)$ if delayed. -/
def producerTxUtilityPrivate (τ Δ : ℝ) (F : ℝ → ℝ) (x : Bool) : ℝ :=
  inclusionIndicator x * τ + (1 - inclusionIndicator x) * (F (Δ + τ) * (Δ + τ))

/-- Private-mempool utility coincides with public-mempool utility at $\rho = 1$. -/
theorem producerTxUtilityPrivate_eq_public_one (τ Δ : ℝ) (F : ℝ → ℝ) (x : Bool) :
    producerTxUtilityPrivate τ Δ F x = producerTxUtilityPublic τ Δ F 1 x := by
  cases x <;> simp [producerTxUtilityPrivate, producerTxUtilityPublic]

/-- Immediate-inclusion private-mempool utility for transaction $i$ is $\tau_i$. -/
@[simp]
theorem producerTxUtilityPrivate_true (τ Δ : ℝ) (F : ℝ → ℝ) :
    producerTxUtilityPrivate τ Δ F true = τ := by
  simp [producerTxUtilityPrivate]

/-- Delayed-inclusion private-mempool utility for transaction $i$ is
$F_I(\Delta_i + \tau_i)(\Delta_i + \tau_i)$. -/
@[simp]
theorem producerTxUtilityPrivate_false (τ Δ : ℝ) (F : ℝ → ℝ) :
    producerTxUtilityPrivate τ Δ F false = F (Δ + τ) * (Δ + τ) := by
  simp [producerTxUtilityPrivate]

/-- Total block producer utility $u_M(\bm{\tau}, \mathbf{x})$ in a public mempool summed over
all $s^*$ eligible transactions (`eq:miner_utility`, `main.tex:453`). -/
def producerUtilityPublic {ι : Type*} [Fintype ι] (τ Δ : ι → ℝ) (F : ℝ → ℝ) (ρ : ℝ)
    (x : ι → Bool) : ℝ :=
  ∑ i : ι, producerTxUtilityPublic (τ i) (Δ i) F ρ (x i)

/-- Total block producer utility in a private mempool summed over all eligible transactions
(`main.tex:469`). -/
def producerUtilityPrivate {ι : Type*} [Fintype ι] (τ Δ : ι → ℝ) (F : ℝ → ℝ)
    (x : ι → Bool) : ℝ :=
  ∑ i : ι, producerTxUtilityPrivate (τ i) (Δ i) F (x i)

/-- A strategy profile `x : ι → Bool` is a producer best response in the public mempool if no
alternative profile `x'` achieves strictly higher total utility `producerUtilityPublic`. -/
def IsProducerBestResponsePublic {ι : Type*} [Fintype ι] (τ Δ : ι → ℝ) (F : ℝ → ℝ) (ρ : ℝ)
    (x : ι → Bool) : Prop :=
  ∀ x' : ι → Bool, producerUtilityPublic τ Δ F ρ x' ≤ producerUtilityPublic τ Δ F ρ x

/-- A strategy profile `x : ι → Bool` is a producer best response in the private mempool. -/
def IsProducerBestResponsePrivate {ι : Type*} [Fintype ι] (τ Δ : ι → ℝ) (F : ℝ → ℝ)
    (x : ι → Bool) : Prop :=
  ∀ x' : ι → Bool, producerUtilityPrivate τ Δ F x' ≤ producerUtilityPrivate τ Δ F x

/-- Additive separability of `producerUtilityPublic`: a profile `x` is a global best response
iff each coordinate `x i` maximizes transaction `i`'s individual producer utility. -/
theorem isProducerBestResponsePublic_iff {ι : Type*} [Fintype ι] (τ Δ : ι → ℝ) (F : ℝ → ℝ)
    (ρ : ℝ) (x : ι → Bool) :
    IsProducerBestResponsePublic τ Δ F ρ x ↔
      ∀ i : ι, ∀ b : Bool,
        producerTxUtilityPublic (τ i) (Δ i) F ρ b ≤
          producerTxUtilityPublic (τ i) (Δ i) F ρ (x i) := by
  classical
  constructor
  · intro hbr i b
    have hupd := hbr (Function.update x i b)
    simp only [producerUtilityPublic] at hupd
    have hsplit : ∀ f : ι → ℝ, ∑ j : ι, f j = f i + ∑ j ∈ Finset.univ.erase i, f j := fun f =>
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
    rw [hsplit, hsplit] at hupd
    have hrest : ∑ j ∈ Finset.univ.erase i,
        producerTxUtilityPublic (τ j) (Δ j) F ρ (Function.update x i b j) =
        ∑ j ∈ Finset.univ.erase i, producerTxUtilityPublic (τ j) (Δ j) F ρ (x j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self] at hupd
    linarith
  · intro hcoord x'
    exact Finset.sum_le_sum fun i _ => hcoord i (x' i)

/-- Additive separability of `producerUtilityPrivate`. -/
theorem isProducerBestResponsePrivate_iff {ι : Type*} [Fintype ι] (τ Δ : ι → ℝ) (F : ℝ → ℝ)
    (x : ι → Bool) :
    IsProducerBestResponsePrivate τ Δ F x ↔
      ∀ i : ι, ∀ b : Bool,
        producerTxUtilityPrivate (τ i) (Δ i) F b ≤
          producerTxUtilityPrivate (τ i) (Δ i) F (x i) := by
  have h : IsProducerBestResponsePrivate τ Δ F x ↔
      IsProducerBestResponsePublic τ Δ F 1 x := by
    simp only [IsProducerBestResponsePrivate, IsProducerBestResponsePublic,
      producerUtilityPrivate, producerUtilityPublic, producerTxUtilityPrivate_eq_public_one]
  rw [h, isProducerBestResponsePublic_iff]
  simp only [producerTxUtilityPrivate_eq_public_one]

/-! ### Lemma 2 (`thm:min_bid`, `main.tex:460-470`): Minimum tip for immediate inclusion -/

/-- **Lemma 2(i) (Strict best response, utility form, `thm:min_bid`, `main.tex:460-467`)**:
in a public mempool, immediate inclusion of transaction $i$ strictly beats delayed inclusion
iff $\tau_i > F_I(\Delta_i + \tau_i)(\Delta_i + \tau_i)\rho$. -/
theorem min_bid_public_utility_iff (τ Δ : ℝ) (F : ℝ → ℝ) (ρ : ℝ) :
    producerTxUtilityPublic τ Δ F ρ false < producerTxUtilityPublic τ Δ F ρ true ↔
      F (Δ + τ) * (Δ + τ) * ρ < τ := by
  simp

/-- **Lemma 2(i) (Strict best response, quotient form, `thm:min_bid`, `main.tex:461, 467`)**:
whenever $F_I(\Delta_i + \tau_i)\cdot\rho < 1$, immediate inclusion is a strict best response
for the producer iff
$$\tau_i > \Delta_i \cdot
  \frac{F_I(\Delta_i + \tau_i)\cdot \rho}{1 - F_I(\Delta_i + \tau_i)\cdot \rho}.$$ -/
theorem min_bid_public_strict (τ Δ : ℝ) (F : ℝ → ℝ) (ρ : ℝ)
    (hlt : F (Δ + τ) * ρ < 1) :
    producerTxUtilityPublic τ Δ F ρ false < producerTxUtilityPublic τ Δ F ρ true ↔
      Δ * (F (Δ + τ) * ρ / (1 - F (Δ + τ) * ρ)) < τ := by
  rw [min_bid_public_utility_iff]
  have hden : 0 < 1 - F (Δ + τ) * ρ := sub_pos.mpr hlt
  rw [mul_div_assoc', div_lt_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- **Lemma 2(i) (Weak best response, quotient form, `thm:min_bid`, `main.tex:461`)**:
whenever $F_I(\Delta_i + \tau_i)\cdot\rho < 1$, immediate inclusion is a (weak) best response
for the producer iff
$$\tau_i \ge \Delta_i \cdot
  \frac{F_I(\Delta_i + \tau_i)\cdot \rho}{1 - F_I(\Delta_i + \tau_i)\cdot \rho}.$$ -/
theorem min_bid_public_weak (τ Δ : ℝ) (F : ℝ → ℝ) (ρ : ℝ)
    (hlt : F (Δ + τ) * ρ < 1) :
    producerTxUtilityPublic τ Δ F ρ false ≤ producerTxUtilityPublic τ Δ F ρ true ↔
      Δ * (F (Δ + τ) * ρ / (1 - F (Δ + τ) * ρ)) ≤ τ := by
  simp only [producerTxUtilityPublic_false, producerTxUtilityPublic_true]
  have hden : 0 < 1 - F (Δ + τ) * ρ := sub_pos.mpr hlt
  rw [mul_div_assoc', div_le_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- **Lemma 2(ii) (Private mempool strict best response, `thm:min_bid`, `main.tex:462, 469`)**:
whenever $F_I(\Delta_i + \tau_i) < 1$, immediate inclusion in a private mempool is a strict
best response for the producer iff
$$\tau_i > \Delta_i \cdot \frac{F_I(\Delta_i + \tau_i)}{1 - F_I(\Delta_i + \tau_i)}.$$ -/
theorem min_bid_private_strict (τ Δ : ℝ) (F : ℝ → ℝ) (hlt : F (Δ + τ) < 1) :
    producerTxUtilityPrivate τ Δ F false < producerTxUtilityPrivate τ Δ F true ↔
      Δ * (F (Δ + τ) / (1 - F (Δ + τ))) < τ := by
  rw [producerTxUtilityPrivate_eq_public_one, producerTxUtilityPrivate_eq_public_one]
  simpa only [mul_one] using min_bid_public_strict τ Δ F 1 (by simpa only [mul_one] using hlt)

/-- **Lemma 2(ii) (Private mempool weak best response, `thm:min_bid`, `main.tex:462`)**:
whenever $F_I(\Delta_i + \tau_i) < 1$, immediate inclusion is a weak best response iff
$$\tau_i \ge \Delta_i \cdot \frac{F_I(\Delta_i + \tau_i)}{1 - F_I(\Delta_i + \tau_i)}.$$ -/
theorem min_bid_private_weak (τ Δ : ℝ) (F : ℝ → ℝ) (hlt : F (Δ + τ) < 1) :
    producerTxUtilityPrivate τ Δ F false ≤ producerTxUtilityPrivate τ Δ F true ↔
      Δ * (F (Δ + τ) / (1 - F (Δ + τ))) ≤ τ := by
  rw [producerTxUtilityPrivate_eq_public_one, producerTxUtilityPrivate_eq_public_one]
  simpa only [mul_one] using min_bid_public_weak τ Δ F 1 (by simpa only [mul_one] using hlt)

/-- Boundary behavior of Lemma 2(ii): when $F_I(\Delta_i + \tau_i) = 1$ and $\Delta_i \ge 0$,
immediate inclusion in a private mempool is never a strict best response (and never even a weak
best response if $\Delta_i > 0$). -/
theorem min_bid_private_boundary {τ Δ : ℝ} {F : ℝ → ℝ} (h1 : F (Δ + τ) = 1) (hΔ : 0 ≤ Δ) :
    producerTxUtilityPrivate τ Δ F true ≤ producerTxUtilityPrivate τ Δ F false := by
  simp only [producerTxUtilityPrivate_true, producerTxUtilityPrivate_false, h1, one_mul]
  linarith

/-! ### Proposition 1 (Public mempool, `main.tex:474-489`) -/

/-- **Proposition 1, Explicit Threshold (Public mempool, `main.tex:474-489`)**:
for any monotone $F_I$, nonnegative tip $\tau_i \ge 0$, positive relative stake $\rho > 0$
with $F_I(\tau_i) > 0$, if $\Delta_i > \frac{\tau_i}{F_I(\tau_i) \cdot \rho}$, then delayed
inclusion is strictly better than immediate inclusion (hence the unique best response for the
producer on transaction $i$). -/
theorem public_mempool_delayed_of_gt {F : ℝ → ℝ} (hFmono : Monotone F) {τ Δ ρ : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 < ρ) (hFτ : 0 < F τ) (hΔ : τ / (F τ * ρ) < Δ) :
    producerTxUtilityPublic τ Δ F ρ true < producerTxUtilityPublic τ Δ F ρ false := by
  simp only [producerTxUtilityPublic_true, producerTxUtilityPublic_false]
  have hden : 0 < F τ * ρ := mul_pos hFτ hρ
  have hΔpos : 0 < Δ := lt_of_le_of_lt (div_nonneg hτ (le_of_lt hden)) hΔ
  have hFge : F τ ≤ F (Δ + τ) := hFmono (by linarith)
  have hFpos : 0 < F (Δ + τ) := lt_of_lt_of_le hFτ hFge
  have h1 : τ < Δ * (F τ * ρ) := (div_lt_iff₀ hden).mp hΔ
  have h2 : Δ * (F τ * ρ) ≤ F (Δ + τ) * Δ * ρ := by
    have hmul := mul_le_mul_of_nonneg_right hFge (mul_nonneg (le_of_lt hΔpos) (le_of_lt hρ))
    linarith
  have h3 : 0 ≤ F (Δ + τ) * τ * ρ := by positivity
  nlinarith

/-- **Proposition 1, Existential Form (Public mempool, `main.tex:474-476`)**:
for any bounded-support CDF $F_I$, any tip $\tau_i \ge 0$, and any positive relative stake
$\rho > 0$ (even if $F_I(\tau_i) = 0$), there exists a value of MEV $\Delta_i > 0$ such that
delayed inclusion is the unique strict best response for the producer. -/
theorem public_mempool_exists_mev_delayed (F : InclusionThresholdCDF) {τ ρ : ℝ}
    (hτ : 0 ≤ τ) (hρ : 0 < ρ) :
    ∃ Δ > 0, producerTxUtilityPublic τ Δ F.cdf ρ true <
      producerTxUtilityPublic τ Δ F.cdf ρ false := by
  let Δ : ℝ := max (F.upperBound - τ) (τ / ρ) + 1
  have hΔ_ge1 : F.upperBound - τ + 1 ≤ Δ := by
    dsimp only [Δ]; linarith [le_max_left (F.upperBound - τ) (τ / ρ)]
  have hΔ_ge2 : τ / ρ + 1 ≤ Δ := by
    dsimp only [Δ]; linarith [le_max_right (F.upperBound - τ) (τ / ρ)]
  have hΔpos : 0 < Δ := by
    have : 0 ≤ τ / ρ := div_nonneg hτ (le_of_lt hρ)
    linarith
  have hF1 : F.cdf (Δ + τ) = 1 := F.cdf_eq_one_of_ge (Δ + τ) (by linarith)
  refine ⟨Δ, hΔpos, ?_⟩
  simp only [producerTxUtilityPublic_true, producerTxUtilityPublic_false, hF1, one_mul]
  have hmul : τ + ρ ≤ Δ * ρ := by
    have h1 := mul_le_mul_of_nonneg_right hΔ_ge2 (le_of_lt hρ)
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hρ), one_mul] at h1
    exact h1
  nlinarith

/-! ### Proposition 2 (Private mempool, `main.tex:500-512`) -/

/-- **Proposition 2, Explicit Threshold (Private mempool, `main.tex:500-512`)**:
for any monotone $F_I$ and nonnegative tip $\tau_i \ge 0$, if $\Delta_i > \tau_i$ and
$F_I(\Delta_i) > 1/2$, then delayed inclusion is strictly better than immediate inclusion
(hence the unique best response for the producer on transaction $i$). -/
theorem private_mempool_delayed_of_gt {F : ℝ → ℝ} (hFmono : Monotone F) {τ Δ : ℝ}
    (hτ : 0 ≤ τ) (hΔτ : τ < Δ) (hFhalf : (1 / 2 : ℝ) < F Δ) :
    producerTxUtilityPrivate τ Δ F true < producerTxUtilityPrivate τ Δ F false := by
  simp only [producerTxUtilityPrivate_true, producerTxUtilityPrivate_false]
  have hFge : (1 / 2 : ℝ) < F (Δ + τ) := lt_of_lt_of_le hFhalf (hFmono (by linarith))
  have hsum : 0 < Δ + τ := by linarith
  have h1 : (1 / 2 : ℝ) * (Δ + τ) < F (Δ + τ) * (Δ + τ) :=
    mul_lt_mul_of_pos_right hFge hsum
  linarith

/-- **Proposition 2, Existential Form (Private mempool, `main.tex:500-502`)**:
for any bounded-support CDF $F_I$ and any tip $\tau_i \ge 0$, there exists a value of MEV
$\Delta_i > 0$ such that delayed inclusion in a private mempool is the unique strict best
response for the producer. -/
theorem private_mempool_exists_mev_delayed (F : InclusionThresholdCDF) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ Δ > 0, producerTxUtilityPrivate τ Δ F.cdf true <
      producerTxUtilityPrivate τ Δ F.cdf false := by
  let Δ : ℝ := max F.upperBound τ + 1
  have hΔ_ge1 : F.upperBound + 1 ≤ Δ := by
    dsimp only [Δ]; linarith [le_max_left F.upperBound τ]
  have hΔ_ge2 : τ + 1 ≤ Δ := by
    dsimp only [Δ]; linarith [le_max_right F.upperBound τ]
  have hΔpos : 0 < Δ := by linarith
  have hF1 : F.cdf Δ = 1 := F.cdf_eq_one_of_ge Δ (by linarith)
  refine ⟨Δ, hΔpos, private_mempool_delayed_of_gt F.monotone hτ (by linarith) ?_⟩
  rw [hF1]
  norm_num

/-! ### Proposition 3 (Time-bound EIP-1559 Stackelberg equilibrium, `main.tex:514-531`) -/

/-- Bidder strategy `(b_i^c, τ_i, t_e)` in the time-bound EIP-1559 Stackelberg game
(`main.tex:515-525`): fee cap `feeCap`, tip `tip`, and TB-Sig expiry block height `expiry`. -/
@[ext]
structure TBBid where
  /-- Fee cap $b_i^c$, the maximum total fee per unit of gas the bidder is willing to pay. -/
  feeCap : ℝ
  /-- Priority tip $\tau_i$ per unit of gas. -/
  tip : ℝ
  /-- TB-Sig expiry block height $t_e$. -/
  expiry : ℕ

/-- Admissibility of a time-bound bid issued at current block height `t_i`: nonnegative tip
and expiry at least the current height (`t_i ≤ expiry`). -/
def TBBid.IsValid (t_i : ℕ) (b : TBBid) : Prop :=
  0 ≤ b.tip ∧ t_i ≤ b.expiry

/-- Eligibility of a transaction under steady-state EIP-1559 base fee `bf` (`main.tex:409`):
`bf ≤ b.feeCap`. -/
def TBBid.IsEligible (bf : ℝ) (b : TBBid) : Prop :=
  bf ≤ b.feeCap

/-- Effective tip received by the producer upon including an eligible transaction
(`main.tex:410`): `min b.tip (b.feeCap - bf)`. -/
def TBBid.effectiveTip (bf : ℝ) (b : TBBid) : ℝ :=
  min b.tip (b.feeCap - bf)

/-- For an eligible transaction with nonnegative tip, the effective tip is nonnegative. -/
theorem TBBid.effectiveTip_nonneg {bf : ℝ} {b : TBBid} (hτ : 0 ≤ b.tip) (helig : bf ≤ b.feeCap) :
    0 ≤ b.effectiveTip bf :=
  le_min hτ (sub_nonneg.mpr helig)

/-- Effective tip equals `0` whenever `b.tip = 0` and the transaction is eligible. -/
theorem TBBid.effectiveTip_zero {bf : ℝ} {b : TBBid} (hτ : b.tip = 0) (helig : bf ≤ b.feeCap) :
    b.effectiveTip bf = 0 := by
  simp only [TBBid.effectiveTip, hτ]
  exact min_eq_left (sub_nonneg.mpr helig)

/-- **Bidder preference for immediate inclusion (`main.tex:527`)**: from `eq:bidder_utility`,
whenever a bidder's net surplus `v - τ` is nonnegative and `F (τ + Δ) ≤ 1`, the bidder weakly
prefers immediate inclusion to delayed inclusion for all values of $\Delta_i$. -/
theorem bidder_weakly_prefers_immediate {v τ Δ : ℝ} {F : ℝ → ℝ}
    (hsurplus : 0 ≤ v - τ) (hFle : F (τ + Δ) ≤ 1) :
    bidderUtility v τ Δ F false ≤ bidderUtility v τ Δ F true := by
  simp only [bidderUtility_false, bidderUtility_true]
  nlinarith

/-- Single-transaction producer utility in the time-bound EIP-1559 game (`main.tex:515-531`):
ineligible transactions (`b.feeCap < bf`) cannot be included (`0`); eligible transactions
included immediately yield `b.effectiveTip bf`; delayed transactions can be included in a
future block `t_i + 1` only if `timeCheck (t_i + 1) b.expiry = true`, otherwise expiry
forces delayed utility to `0`. -/
noncomputable def tbProducerTxUtility (bf Δ : ℝ) (F : ℝ → ℝ) (ρ : ℝ) (t_i : ℕ)
    (b : TBBid) (x : Bool) : ℝ :=
  if bf ≤ b.feeCap then
    let τ_eff := b.effectiveTip bf
    if x then τ_eff
    else if timeCheck (t_i + 1) b.expiry then F (Δ + τ_eff) * (Δ + τ_eff) * ρ else 0
  else 0

/-- Total producer utility in the time-bound EIP-1559 game over a finite set of bidders `ι`. -/
noncomputable def tbProducerUtility {ι : Type*} [Fintype ι] (bf : ℝ) (Δ : ι → ℝ) (F : ℝ → ℝ)
    (ρ : ℝ) (t_i : ι → ℕ) (bids : ι → TBBid) (x : ι → Bool) : ℝ :=
  ∑ i : ι, tbProducerTxUtility bf (Δ i) F ρ (t_i i) (bids i) (x i)

/-- Single-transaction bidder utility in the time-bound EIP-1559 game (`main.tex:436, 515-531`):
ineligible transactions yield `0`; eligible transactions included immediately yield
`(vBar - bf) - b.effectiveTip bf`; delayed transactions yield
`F (b.effectiveTip bf + Δ) * ((vBar - bf) - b.effectiveTip bf)` if still valid at height
`t_i + 1` (`timeCheck (t_i + 1) b.expiry = true`), and `0` if expired. -/
noncomputable def tbBidderUtility (bf vBar Δ : ℝ) (F : ℝ → ℝ) (t_i : ℕ)
    (b : TBBid) (x : Bool) : ℝ :=
  if bf ≤ b.feeCap then
    let v := vBar - bf
    let τ_eff := b.effectiveTip bf
    if x then v - τ_eff
    else if timeCheck (t_i + 1) b.expiry then F (τ_eff + Δ) * (v - τ_eff) else 0
  else 0

/-- **Producer best response under one-block expiry (`main.tex:528`)**: if an eligible
transaction sets $t_e = t_i$ with $\tau_i \ge 0$, then `timeCheck (t_i + 1) t_i = false` makes
delayed inclusion impossible (payoff `0`), so immediate inclusion is a best response for the
producer (and strictly better whenever `0 < b.tip` and `bf < b.feeCap`). -/
theorem tbProducer_immediate_bestResponse_of_expiry_eq (bf Δ : ℝ) (F : ℝ → ℝ) (ρ : ℝ)
    (t_i : ℕ) {b : TBBid} (hexp : b.expiry = t_i) (hτ : 0 ≤ b.tip) (helig : bf ≤ b.feeCap) :
    tbProducerTxUtility bf Δ F ρ t_i b false ≤ tbProducerTxUtility bf Δ F ρ t_i b true ∧
      (0 < b.tip → bf < b.feeCap →
        tbProducerTxUtility bf Δ F ρ t_i b false < tbProducerTxUtility bf Δ F ρ t_i b true) := by
  have hfalse : timeCheck (t_i + 1) b.expiry = false := by
    rw [hexp]
    exact timeCheck_of_gt (Nat.lt_succ_self t_i)
  simp only [tbProducerTxUtility, helig, ↓reduceIte, hfalse, Bool.false_eq_true]
  refine ⟨TBBid.effectiveTip_nonneg hτ helig, fun hτpos hcap => ?_⟩
  exact lt_min hτpos (sub_pos.mpr hcap)

/-- The producer's equilibrium follower strategy `tbProducerEquilibriumRule`: rejects ineligible
transactions, immediately includes any eligible transaction whose immediate payoff is at least
its delayed payoff (in particular all eligible transactions with $t_e = t_i$ and $\tau_i \ge 0$),
and delays otherwise. -/
noncomputable def tbProducerEquilibriumRule (bf Δ : ℝ) (F : ℝ → ℝ) (ρ : ℝ) (t_i : ℕ)
    (b : TBBid) : Bool :=
  by
    classical
    exact decide (bf ≤ b.feeCap ∧
      tbProducerTxUtility bf Δ F ρ t_i b false ≤ tbProducerTxUtility bf Δ F ρ t_i b true)

/-- For every bid `b`, `tbProducerEquilibriumRule` maximizes `tbProducerTxUtility`. -/
theorem tbProducerEquilibriumRule_isBestResponse_tx (bf Δ : ℝ) (F : ℝ → ℝ) (ρ : ℝ)
    (t_i : ℕ) (b : TBBid) (x : Bool) :
    tbProducerTxUtility bf Δ F ρ t_i b x ≤
      tbProducerTxUtility bf Δ F ρ t_i b (tbProducerEquilibriumRule bf Δ F ρ t_i b) := by
  classical
  by_cases helig : bf ≤ b.feeCap
  · by_cases hle :
        tbProducerTxUtility bf Δ F ρ t_i b false ≤ tbProducerTxUtility bf Δ F ρ t_i b true
    · have hrule : tbProducerEquilibriumRule bf Δ F ρ t_i b = true := by
        simp [tbProducerEquilibriumRule, helig, hle]
      rw [hrule]
      cases x
      · exact hle
      · exact le_rfl
    · have hrule : tbProducerEquilibriumRule bf Δ F ρ t_i b = false := by
        simp [tbProducerEquilibriumRule, helig, hle]
      rw [hrule]
      cases x
      · exact le_rfl
      · exact le_of_lt (lt_of_not_ge hle)
  · simp [tbProducerTxUtility, helig]

/-- `tbProducerEquilibriumRule` applied coordinatewise maximizes total producer utility
`tbProducerUtility` across all producer strategies `x : ι → Bool`. -/
theorem tbProducerEquilibriumRule_isBestResponse {ι : Type*} [Fintype ι] (bf : ℝ) (Δ : ι → ℝ)
    (F : ℝ → ℝ) (ρ : ℝ) (t_i : ι → ℕ) (bids : ι → TBBid) (x : ι → Bool) :
    tbProducerUtility bf Δ F ρ t_i bids x ≤
      tbProducerUtility bf Δ F ρ t_i bids
        (fun i => tbProducerEquilibriumRule bf (Δ i) F ρ (t_i i) (bids i)) :=
  Finset.sum_le_sum fun i _ =>
    tbProducerEquilibriumRule_isBestResponse_tx bf (Δ i) F ρ (t_i i) (bids i) (x i)

/-- **Proposition 3 (Time-bound EIP-1559 Stackelberg Equilibrium, `main.tex:521-531`)**:
In an EIP-1559 steady state (for any CDF $F_I$ with values in $[0, 1]$, any stake parameter
$\rho$, covering both public mempool $\rho \in (0, 1)$ and private mempool $\rho = 1$), the
strategy profile in which:
1. every bidder $i$ plays $b_i^\star = (\bar{v}_i, 0, t_i)$ (fee cap equal to valuation,
   zero tip, one-block expiry $t_e = t_i$), and
2. the producer responds with `tbProducerEquilibriumRule`
is an exact Stackelberg equilibrium:
- **(a)** the producer's follower rule is a global best response to *every* bid profile;
- **(b)** at the equilibrium bid profile $b^\star$, the producer immediately includes every
  eligible transaction ($\bar{v}_i \ge b_f$) and excludes every ineligible transaction
  ($\bar{v}_i < b_f$);
- **(c)** for every bidder $i$, $b_i^\star = (\bar{v}_i, 0, t_i)$ is valid and achieves bidder
  $i$'s global maximum Stackelberg utility over *all* valid strategies `b'`
  (`0 ≤ b'.tip ∧ t_i i ≤ b'.expiry`). -/
theorem timeBound_stackelberg_equilibrium {ι : Type*} [Fintype ι] (bf : ℝ)
    (vBar Δ : ι → ℝ) (F : InclusionThresholdCDF) (ρ : ℝ) (t_i : ι → ℕ) :
    let bStar : ι → TBBid := fun i => ⟨vBar i, 0, t_i i⟩
    let xRule : (ι → TBBid) → (ι → Bool) :=
      fun bids i => tbProducerEquilibriumRule bf (Δ i) F.cdf ρ (t_i i) (bids i)
    (∀ bids x, tbProducerUtility bf Δ F.cdf ρ t_i bids x ≤
        tbProducerUtility bf Δ F.cdf ρ t_i bids (xRule bids)) ∧
      (∀ i, xRule bStar i = true ↔ bf ≤ vBar i) ∧
      (∀ i, (bStar i).IsValid (t_i i) ∧
        ∀ b' : TBBid, b'.IsValid (t_i i) →
          tbBidderUtility bf (vBar i) (Δ i) F.cdf (t_i i) b'
              (tbProducerEquilibriumRule bf (Δ i) F.cdf ρ (t_i i) b') ≤
            tbBidderUtility bf (vBar i) (Δ i) F.cdf (t_i i) (bStar i) (xRule bStar i)) := by
  intro bStar xRule
  refine ⟨fun bids x => tbProducerEquilibriumRule_isBestResponse bf Δ F.cdf ρ t_i bids x,
    ?_, ?_⟩
  · intro i
    classical
    simp only [xRule, tbProducerEquilibriumRule, decide_eq_true_eq]
    constructor
    · intro h; exact h.1
    · intro helig
      exact ⟨helig, (tbProducer_immediate_bestResponse_of_expiry_eq bf (Δ i) F.cdf ρ (t_i i)
        rfl le_rfl helig).1⟩
  · intro i
    refine ⟨⟨le_rfl, le_rfl⟩, fun b' hb' => ?_⟩
    have hstar_val :
        tbBidderUtility bf (vBar i) (Δ i) F.cdf (t_i i) (bStar i) (xRule bStar i) =
          max (vBar i - bf) 0 := by
      by_cases helig : bf ≤ vBar i
      · have hinc : xRule bStar i = true := by
          classical
          simp only [xRule, tbProducerEquilibriumRule, decide_eq_true_eq]
          exact ⟨helig, (tbProducer_immediate_bestResponse_of_expiry_eq bf (Δ i) F.cdf ρ (t_i i)
            rfl le_rfl helig).1⟩
        have htip : (bStar i).effectiveTip bf = 0 :=
          TBBid.effectiveTip_zero rfl helig
        simp only [tbBidderUtility, bStar, helig, ↓reduceIte, hinc]
        rw [htip, sub_zero, max_eq_left (sub_nonneg.mpr helig)]
      · simp only [tbBidderUtility, bStar, helig, ↓reduceIte]
        rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge helig))]
    rw [hstar_val]
    by_cases helig' : bf ≤ b'.feeCap
    · have hτeff : 0 ≤ b'.effectiveTip bf := TBBid.effectiveTip_nonneg hb'.1 helig'
      have hsurp_le : (vBar i - bf) - b'.effectiveTip bf ≤ max (vBar i - bf) 0 := by
        linarith [le_max_left (vBar i - bf) 0]
      simp only [tbBidderUtility, helig', ↓reduceIte]
      cases tbProducerEquilibriumRule bf (Δ i) F.cdf ρ (t_i i) b'
      · by_cases htc : timeCheck (t_i i + 1) b'.expiry = true
        · simp only [htc, ↓reduceIte]
          have hF0 : 0 ≤ F.cdf (b'.effectiveTip bf + Δ i) := F.nonneg _
          have hF1 : F.cdf (b'.effectiveTip bf + Δ i) ≤ 1 := F.le_one _
          by_cases hs : 0 ≤ (vBar i - bf) - b'.effectiveTip bf
          · calc F.cdf (b'.effectiveTip bf + Δ i) * ((vBar i - bf) - b'.effectiveTip bf)
                ≤ 1 * ((vBar i - bf) - b'.effectiveTip bf) :=
                  mul_le_mul_of_nonneg_right hF1 hs
              _ ≤ max (vBar i - bf) 0 := by linarith
          · have hneg : F.cdf (b'.effectiveTip bf + Δ i) *
                ((vBar i - bf) - b'.effectiveTip bf) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hF0 (le_of_lt (lt_of_not_ge hs))
            exact hneg.trans (le_max_right _ _)
        · simp only [htc, Bool.false_eq_true, ↓reduceIte]
          exact le_max_right _ _
      · exact hsurp_le
    · simp only [tbBidderUtility, helig', ↓reduceIte]
      exact le_max_right _ _

/-- **Proposition 3 (Tie-breaking-free strict $\varepsilon$-equilibrium, `main.tex:413, 523`)**:
even without optimistic producer tie-breaking, for *any* producer best-response rule `resp`
and *any* negligible positive tip $0 < \varepsilon \le \bar{v}_i - b_f$, bidding
$b_\varepsilon = (\bar{v}_i, \varepsilon, t_i)$ forces `resp` to include the transaction
immediately (`resp = true`) and yields bidder utility $(\bar{v}_i - b_f) - \varepsilon$,
within $\varepsilon$ of the global upper bound $\bar{v}_i - b_f$. -/
theorem timeBound_stackelberg_eps_strict (bf vBar Δ : ℝ) (F : InclusionThresholdCDF) (ρ : ℝ)
    (t_i : ℕ) {ε : ℝ} (hεpos : 0 < ε) (hεle : ε ≤ vBar - bf)
    (resp : Bool)
    (hbr : ∀ x : Bool,
      tbProducerTxUtility bf Δ F.cdf ρ t_i ⟨vBar, ε, t_i⟩ x ≤
        tbProducerTxUtility bf Δ F.cdf ρ t_i ⟨vBar, ε, t_i⟩ resp) :
    resp = true ∧
      tbBidderUtility bf vBar Δ F.cdf t_i ⟨vBar, ε, t_i⟩ resp = (vBar - bf) - ε := by
  have hcap : bf < vBar := by linarith
  have hstrict := (tbProducer_immediate_bestResponse_of_expiry_eq bf Δ F.cdf ρ t_i
    (b := ⟨vBar, ε, t_i⟩) rfl (le_of_lt hεpos) (le_of_lt hcap)).2 hεpos hcap
  have htrue : resp = true := by
    cases resp with
    | true => rfl
    | false => exact absurd (hbr true) (not_le_of_gt hstrict)
  refine ⟨htrue, ?_⟩
  have htip : (⟨vBar, ε, t_i⟩ : TBBid).effectiveTip bf = ε := by
    simp only [TBBid.effectiveTip]
    exact min_eq_left hεle
  simp [tbBidderUtility, le_of_lt hcap, htrue, htip]

end Papers.arxiv_2510_03697
