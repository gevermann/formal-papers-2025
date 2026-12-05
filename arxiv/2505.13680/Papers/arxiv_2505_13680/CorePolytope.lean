module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Prasad, Maria-Florina Balcan,
   Tuomas Sandholm, "Weakest Bidder Types and New Core-Selecting Combinatorial Auctions",
   arXiv:2505.13680 (v1), https://arxiv.org/abs/2505.13680v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Bargaining
public import PaperLib.Optimization.GameTheory.Cooperative
public import Papers.arxiv_2505_13680.WeakestTypeAuction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field

/-!
# The Combinatorial Auction Core Polytope, Cooperative Core, and Minimum-Revenue Core

This module formalizes the core polytope, cooperative game core equivalence, and minimum-revenue
core definitions from Section 2 (lines 112–123) of Siddharth Prasad, Maria-Florina Balcan, and
Tuomas Sandholm, *"Weakest Bidder Types and New Core-Selecting Combinatorial Auctions"*
(`arXiv:2505.13680v1`):

1. **Winning bidders, winner revenue, and individually rational boxes**: `winningBidders`
   ($W = \{i \in N : S_i^* \neq \emptyset\}$), `winnerRevenue` ($\sum_{i \in W} p_i$),
   `irRegionAbove`, and `minRevenueAbove` ($\mathsf{MR}_{\mathcal{A}}(\hat{\vec{p}})$).
2. **Core polytope (`\label{eq:core}`, lines 113–119) and geometric properties**: `corePolytope`
   ($\mathsf{Core}(\vec{v})$), singleton lower bound $p_i \ge p_i^{\mathrm{VCG}}(\vec{v})$
   (`vcgPayment_le_of_mem_corePolytope`), nonnegativity, convexity (`convex_corePolytope`),
   closedness (`isClosed_corePolytope`), upward closure in the IR box, and nonemptiness via
   full-surplus prices (`valuation_mem_corePolytope`).
3. **Minimum-revenue core (`\label{eq:core}`, lines 121–122)**: `minRevenueCoreAbove`
   ($\mathsf{MRC}(\hat{\vec{p}})$), `minRevenueCore` ($\mathsf{MRC}(\vec{p}^{\mathrm{VCG}})$),
   characterization `mem_minRevenueCore_iff`, and convexity (`convex_minRevenueCoreAbove`).
4. **Canonical `GameTheory` cooperative core bridges**: packages the seller-and-bidders
   coalitional game `auctionCoalitionGame` as `auctionCooperativeGame : GameTheory.CooperativeGame
   (Option N)`, proves exact equivalence between `corePolytope`, `GameTheory.InCore`
   (`mem_corePolytope_iff_inCore`), and `GameTheory.CooperativeGame.core`
   (`mem_corePolytope_iff_mem_cooperativeCore`), and transfers compactness and polytope structure
   (`isCompact_cooperativeCore_auctionCooperativeGame`,
   `isPolytope_cooperativeCore_auctionCooperativeGame`).

## Main declarations

- `Papers.arxiv_2505_13680.winningBidders`,
  `Papers.arxiv_2505_13680.winnerRevenue`,
  `Papers.arxiv_2505_13680.irRegionAbove`,
  `Papers.arxiv_2505_13680.minRevenueAbove`.
- `Papers.arxiv_2505_13680.corePolytope`,
  `Papers.arxiv_2505_13680.vcgPayment_le_of_mem_corePolytope`,
  `Papers.arxiv_2505_13680.le_valuation_of_mem_corePolytope`,
  `Papers.arxiv_2505_13680.nonneg_of_mem_corePolytope`,
  `Papers.arxiv_2505_13680.convex_corePolytope`,
  `Papers.arxiv_2505_13680.isClosed_corePolytope`,
  `Papers.arxiv_2505_13680.valuation_mem_corePolytope`.
- `Papers.arxiv_2505_13680.minRevenueCoreAbove`,
  `Papers.arxiv_2505_13680.minRevenueCore`,
  `Papers.arxiv_2505_13680.mem_minRevenueCore_iff`,
  `Papers.arxiv_2505_13680.convex_minRevenueCoreAbove`.
- `Papers.arxiv_2505_13680.auctionCoalitionGame`,
  `Papers.arxiv_2505_13680.auctionCooperativeGame`,
  `Papers.arxiv_2505_13680.auctionPayoff`,
  `Papers.arxiv_2505_13680.mem_corePolytope_iff_inCore`,
  `Papers.arxiv_2505_13680.mem_corePolytope_iff_mem_cooperativeCore`,
  `Papers.arxiv_2505_13680.isPolytope_cooperativeCore_auctionCooperativeGame`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 2,
lines 112–123):
- Winning bidders $W$ and core polytope `\label{eq:core}` (lines 112–119): `winningBidders`,
  `corePolytope`, `vcgPayment_le_of_mem_corePolytope`, `convex_corePolytope`,
  `isClosed_corePolytope`, `valuation_mem_corePolytope`.
- Cooperative game core interpretation (line 119): `auctionCoalitionGame`,
  `auctionCooperativeGame`, `auctionPayoff`, `mem_corePolytope_iff_inCore`,
  `mem_corePolytope_iff_mem_cooperativeCore`, `isCompact_cooperativeCore_auctionCooperativeGame`,
  `isPolytope_cooperativeCore_auctionCooperativeGame`.
- Minimum-revenue core $\mathsf{MRC}$ (lines 121–122): `winnerRevenue`, `irRegionAbove`,
  `minRevenueAbove`, `minRevenueCoreAbove`, `minRevenueCore`, `mem_minRevenueCore_iff`,
  `convex_minRevenueCoreAbove`.

## Formalization Notes

None in Section 2 (lines 112–123).
-/

public section

namespace Papers.arxiv_2505_13680

open Function

/-! ### 1. Winning bidders, winner revenue, core polytope, and MRC -/

section CorePolytopeAndMRC

variable {N M : Type*} [Fintype N] [DecidableEq M]

/-- The set of winning bidders $W = \{i \in N : S_i^* \neq \emptyset\}$ in an allocation
$\vec{S}^*$. -/
def winningBidders (S_star : N → Finset M) : Finset N :=
  Finset.univ.filter fun i ↦ S_star i ≠ ∅

/-- Definitional equality for `winningBidders`. -/
theorem winningBidders_def (S_star : N → Finset M) :
    winningBidders S_star = Finset.univ.filter fun i ↦ S_star i ≠ ∅ := by rfl

/-- Membership characterization for `winningBidders`. -/
@[simp, grind =]
theorem mem_winningBidders_iff {S_star : N → Finset M} {i : N} :
    i ∈ winningBidders S_star ↔ S_star i ≠ ∅ := by
  simp only [winningBidders_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- For a non-winner $i \notin W$, the allocated bundle is empty ($S_i^* = \emptyset$). -/
theorem eq_empty_of_notMem_winningBidders {S_star : N → Finset M} {i : N}
    (hi : i ∉ winningBidders S_star) :
    S_star i = ∅ := by
  simpa only [mem_winningBidders_iff, not_not] using hi

/-- Under normalized valuations ($v_i(\emptyset) = 0$), summing $v_i(S_i^*)$ over winners $i \in W$
equals the total allocation welfare $\sum_{i \in N} v_i(S_i^*)$. -/
theorem sum_winningBidders_valuation_eq_allocationWelfare {v : N → Finset M → ℝ}
    (hv : IsNonnegValuationMap v) (S_star : N → Finset M) :
    ∑ i ∈ winningBidders S_star, v i (S_star i) = allocationWelfare v S_star := by
  classical
  rw [allocationWelfare_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [eq_empty_of_notMem_winningBidders hi, (isNonnegValuationMap_iff.mp hv i).empty]

/-- Total winner revenue $\sum_{i \in W} p_i$ generated by a price vector $\vec{p}$. -/
def winnerRevenue (S_star : N → Finset M) (p : N → ℝ) : ℝ :=
  ∑ i ∈ winningBidders S_star, p i

/-- Definitional equality for `winnerRevenue`. -/
theorem winnerRevenue_def (S_star : N → Finset M) (p : N → ℝ) :
    winnerRevenue S_star p = ∑ i ∈ winningBidders S_star, p i := by rfl

/-- The set of individually rational price vectors in a region $\mathcal{A}$ lying above a
reference price vector $\hat{\vec{p}}$:
$\{\vec{p} \in \mathcal{A} : \hat{p}_i \le p_i \le v_i(S_i^*) \;\forall i \in W\}$. -/
def irRegionAbove (v : N → Finset M → ℝ) (S_star : N → Finset M)
    (calA : Set (N → ℝ)) (p_hat : N → ℝ) : Set (N → ℝ) :=
  {p ∈ calA | ∀ i ∈ winningBidders S_star, p_hat i ≤ p i ∧ p i ≤ v i (S_star i)}

/-- Definitional equality for `irRegionAbove`. -/
theorem irRegionAbove_def (v : N → Finset M → ℝ) (S_star : N → Finset M)
    (calA : Set (N → ℝ)) (p_hat : N → ℝ) :
    irRegionAbove v S_star calA p_hat =
      {p ∈ calA | ∀ i ∈ winningBidders S_star, p_hat i ≤ p i ∧ p i ≤ v i (S_star i)} := by rfl

/-- Membership characterization for `irRegionAbove`. -/
@[simp, grind =]
theorem mem_irRegionAbove_iff {v : N → Finset M → ℝ} {S_star : N → Finset M}
    {calA : Set (N → ℝ)} {p_hat p : N → ℝ} :
    p ∈ irRegionAbove v S_star calA p_hat ↔
      p ∈ calA ∧ ∀ i ∈ winningBidders S_star, p_hat i ≤ p i ∧ p i ≤ v i (S_star i) := by rfl

/-- The minimum-revenue subset $\mathsf{MR}_{\mathcal{A}}(\hat{\vec{p}})$:
$$\mathsf{MR}_{\mathcal{A}}(\hat{\vec{p}}) = \mathrm{argmin}\left\{\sum_{i \in W} p_i :
\vec{p} \in \mathcal{A},\; \hat{p}_i \le p_i \le v_i(S_i^*) \;\forall i \in W\right\}.$$ -/
def minRevenueAbove (v : N → Finset M → ℝ) (S_star : N → Finset M)
    (calA : Set (N → ℝ)) (p_hat : N → ℝ) : Set (N → ℝ) :=
  {p ∈ irRegionAbove v S_star calA p_hat |
    ∀ q ∈ irRegionAbove v S_star calA p_hat, winnerRevenue S_star p ≤ winnerRevenue S_star q}

/-- Definitional equality for `minRevenueAbove`. -/
theorem minRevenueAbove_def (v : N → Finset M → ℝ) (S_star : N → Finset M)
    (calA : Set (N → ℝ)) (p_hat : N → ℝ) :
    minRevenueAbove v S_star calA p_hat =
      {p ∈ irRegionAbove v S_star calA p_hat |
        ∀ q ∈ irRegionAbove v S_star calA p_hat,
          winnerRevenue S_star p ≤ winnerRevenue S_star q} := by rfl

/-- Membership characterization for `minRevenueAbove`. -/
@[simp, grind =]
theorem mem_minRevenueAbove_iff {v : N → Finset M → ℝ} {S_star : N → Finset M}
    {calA : Set (N → ℝ)} {p_hat p : N → ℝ} :
    p ∈ minRevenueAbove v S_star calA p_hat ↔
      p ∈ irRegionAbove v S_star calA p_hat ∧
        ∀ q ∈ irRegionAbove v S_star calA p_hat,
          winnerRevenue S_star p ≤ winnerRevenue S_star q := by rfl

/-- Convexity of the individually rational region `irRegionAbove v S_star R p_lb` whenever `R`
is convex. -/
theorem convex_irRegionAbove (v : N → Finset M → ℝ) (S_star : N → Finset M)
    {R : Set (N → ℝ)} (hR : Convex ℝ R) (p_lb : N → ℝ) :
    Convex ℝ (irRegionAbove v S_star R p_lb) := by
  intro p hp q hq a b ha hb hab
  rw [mem_irRegionAbove_iff] at hp hq ⊢
  refine ⟨hR hp.1 hq.1 ha hb hab, fun i hi ↦ ⟨?_, ?_⟩⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a * p_lb i ≤ a * p i := mul_le_mul_of_nonneg_left (hp.2 i hi).1 ha
    have h2 : b * p_lb i ≤ b * q i := mul_le_mul_of_nonneg_left (hq.2 i hi).1 hb
    have hid : a * p_lb i + b * p_lb i = p_lb i := by rw [← add_mul, hab, one_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a * p i ≤ a * v i (S_star i) := mul_le_mul_of_nonneg_left (hp.2 i hi).2 ha
    have h2 : b * q i ≤ b * v i (S_star i) := mul_le_mul_of_nonneg_left (hq.2 i hi).2 hb
    have hid : a * v i (S_star i) + b * v i (S_star i) = v i (S_star i) := by
      rw [← add_mul, hab, one_mul]
    linarith

/-- Convexity of the minimum-revenue subset `minRevenueAbove v S_star R p_lb` whenever `R`
is convex. -/
theorem convex_minRevenueAbove (v : N → Finset M → ℝ) (S_star : N → Finset M)
    {R : Set (N → ℝ)} (hR : Convex ℝ R) (p_lb : N → ℝ) :
    Convex ℝ (minRevenueAbove v S_star R p_lb) := by
  intro p hp q hq a b ha hb hab
  rw [mem_minRevenueAbove_iff] at hp hq ⊢
  refine ⟨convex_irRegionAbove v S_star hR p_lb hp.1 hq.1 ha hb hab, fun r hr ↦ ?_⟩
  have hlin : winnerRevenue S_star (a • p + b • q) =
      a * winnerRevenue S_star p + b * winnerRevenue S_star q := by
    simp only [winnerRevenue_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin]
  have h1 : a * winnerRevenue S_star p ≤ a * winnerRevenue S_star r :=
    mul_le_mul_of_nonneg_left (hp.2 r hr) ha
  have h2 : b * winnerRevenue S_star q ≤ b * winnerRevenue S_star r :=
    mul_le_mul_of_nonneg_left (hq.2 r hr) hb
  have hid : a * winnerRevenue S_star r + b * winnerRevenue S_star r = winnerRevenue S_star r := by
    rw [← add_mul, hab, one_mul]
  linarith

variable [DecidableEq N]

/-- The core polytope $\mathsf{Core}(\vec{v})$, consisting of price vectors $\vec{p}$ satisfying
coalitional core constraints for every $C \subseteq N$ and individual rationality for every
winning bidder $i \in W$:
$$\mathsf{Core}(\vec{v}) = \left\{\vec{p} :
\sum_{i \in W \setminus C} p_i \ge w(\vec{0}, \vec{v}_C) - \sum_{j \in C} v_j(S_j^*) \;\forall C
\subseteq N,\; v_i(S_i^*) - p_i \ge 0 \;\forall i \in W\right\}.$$ -/
def corePolytope (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) : Set (N → ℝ) :=
  {p | (∀ C : Finset N,
      efficientWelfare B (restrictValuations C v) - coalitionWelfare C v S_star ≤
        ∑ i ∈ winningBidders S_star \ C, p i) ∧
    ∀ i ∈ winningBidders S_star, 0 ≤ v i (S_star i) - p i}

/-- Definitional equality for `corePolytope`. -/
theorem corePolytope_def (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) :
    corePolytope B v S_star =
      {p | (∀ C : Finset N,
          efficientWelfare B (restrictValuations C v) - coalitionWelfare C v S_star ≤
            ∑ i ∈ winningBidders S_star \ C, p i) ∧
        ∀ i ∈ winningBidders S_star, 0 ≤ v i (S_star i) - p i} := by rfl

/-- Membership characterization for `corePolytope`. -/
@[simp, grind =]
theorem mem_corePolytope_iff {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {p : N → ℝ} :
    p ∈ corePolytope B v S_star ↔
      (∀ C : Finset N,
        efficientWelfare B (restrictValuations C v) - coalitionWelfare C v S_star ≤
          ∑ i ∈ winningBidders S_star \ C, p i) ∧
      ∀ i ∈ winningBidders S_star, 0 ≤ v i (S_star i) - p i := by rfl

/-- Singleton core constraint lower bound: when $W \setminus C = \{i\}$ (taking
$C = N \setminus \{i\}$ for a winner $i \in W$), the core constraint implies
$p_i \ge p_i^{\mathrm{VCG}}(\vec{v})$. -/
theorem vcgPayment_le_of_mem_corePolytope {B : N → Finset (Finset M)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M} {p : N → ℝ}
    (hp : p ∈ corePolytope B v S_star) {i : N} (hi : i ∈ winningBidders S_star) :
    vcgPayment B v S_star i ≤ p i := by
  have hC := hp.1 (Finset.univ.erase i)
  rw [restrictValuations_erase_univ, coalitionWelfare_erase_univ, ← vcgPayment_def] at hC
  have hsdiff : winningBidders S_star \ Finset.univ.erase i = {i} := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, not_not,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, hji⟩ ↦ hji, fun hji ↦ ⟨hji ▸ hi, hji⟩⟩
  simpa only [hsdiff, Finset.sum_singleton] using hC

/-- Individual rationality upper bound $p_i \le v_i(S_i^*)$ for every winner $i \in W$ at a core
payment vector $\vec{p} \in \mathsf{Core}(\vec{v})$. -/
theorem le_valuation_of_mem_corePolytope {B : N → Finset (Finset M)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M} {p : N → ℝ}
    (hp : p ∈ corePolytope B v S_star) {i : N} (hi : i ∈ winningBidders S_star) :
    p i ≤ v i (S_star i) :=
  sub_nonneg.mp (hp.2 i hi)

/-- Every core payment vector assigns non-negative prices $0 \le p_i$ to all winners $i \in W$
when $\vec{S}^* \in \Gamma(B)$. -/
theorem nonneg_of_mem_corePolytope {B : N → Finset (Finset M)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M} (hS : S_star ∈ feasibleAllocations B)
    {p : N → ℝ} (hp : p ∈ corePolytope B v S_star) {i : N} (hi : i ∈ winningBidders S_star) :
    0 ≤ p i :=
  (vcgPayment_nonneg v hS i).trans (vcgPayment_le_of_mem_corePolytope hp hi)

/-- For any feasible allocation $\vec{S}^* \in \Gamma(B)$ and core payment vector
$\vec{p} \in \mathsf{Core}(\vec{v})$, the $\ell_1$-norm $\sum_{i \in W} |p_i|$ on winning bidders
equals `winnerRevenue S_star p`. -/
theorem sum_abs_eq_winnerRevenue_of_mem_corePolytope {B : N → Finset (Finset M)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M} (hS : S_star ∈ feasibleAllocations B)
    {p : N → ℝ} (hp : p ∈ corePolytope B v S_star) :
    ∑ i ∈ winningBidders S_star, |p i| = winnerRevenue S_star p :=
  Finset.sum_congr rfl fun _ hi ↦ abs_of_nonneg (nonneg_of_mem_corePolytope hS hp hi)

/-- The core polytope $\mathsf{Core}(\vec{v})$ is convex. -/
theorem convex_corePolytope (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) :
    Convex ℝ (corePolytope B v S_star) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun C ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (hp.1 C) ha
    have h2 := mul_le_mul_of_nonneg_left (hq.1 C) hb
    linarith [show (a + b) *
        (efficientWelfare B (restrictValuations C v) - coalitionWelfare C v S_star) =
        efficientWelfare B (restrictValuations C v) - coalitionWelfare C v S_star by
      rw [hab, one_mul]]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hp.2 i hi) ha
    have h2 := mul_le_mul_of_nonneg_left (hq.2 i hi) hb
    linarith [show (a + b) * v i (S_star i) = v i (S_star i) by rw [hab, one_mul]]

/-- The core polytope $\mathsf{Core}(\vec{v})$ is a closed subset of $\mathbb{R}^N$. -/
theorem isClosed_corePolytope (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) :
    IsClosed (corePolytope B v S_star) := by
  have heq : corePolytope B v S_star =
      (⋂ C : Finset N, {p : N → ℝ |
        efficientWelfare B (restrictValuations C v) - coalitionWelfare C v S_star ≤
          ∑ i ∈ winningBidders S_star \ C, p i}) ∩
      (⋂ i : N, ⋂ (_ : i ∈ winningBidders S_star),
        {p : N → ℝ | 0 ≤ v i (S_star i) - p i}) := by
    ext p
    simp only [mem_corePolytope_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun C ↦ ?_)
    (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_)
  · have hcont : Continuous (fun p : N → ℝ ↦ ∑ i ∈ winningBidders S_star \ C, p i) :=
      continuous_finsetSum _ fun i _ ↦ continuous_apply i
    exact isClosed_le continuous_const hcont
  · exact isClosed_le continuous_const (continuous_const.sub (continuous_apply i))

/-- Upward closure of the core polytope within the individually rational box: if
$\vec{p} \in \mathsf{Core}(\vec{v})$ and $p_i \le p'_i \le v_i(S_i^*)$ for every winner $i \in W$,
then $\vec{p}' \in \mathsf{Core}(\vec{v})$. -/
theorem mem_corePolytope_of_le_of_le_valuation {B : N → Finset (Finset M)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M} {p p' : N → ℝ}
    (hp : p ∈ corePolytope B v S_star)
    (hle : ∀ i ∈ winningBidders S_star, p i ≤ p' i)
    (hIR : ∀ i ∈ winningBidders S_star, p' i ≤ v i (S_star i)) :
    p' ∈ corePolytope B v S_star := by
  refine ⟨fun C ↦ (hp.1 C).trans ?_, fun i hi ↦ sub_nonneg.mpr (hIR i hi)⟩
  exact Finset.sum_le_sum fun i hi ↦ hle i (Finset.mem_sdiff.mp hi).1

/-- At an efficient allocation $\vec{S}^*$ under normalized non-negative valuations and
$\emptyset \in B_i$, the full-surplus price vector $p_i = v_i(S_i^*)$ always lies in
$\mathsf{Core}(\vec{v})$. -/
theorem valuation_mem_corePolytope {B : N → Finset (Finset M)}
    (h0 : ∀ i : N, ∅ ∈ B i) {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star) :
    (fun i ↦ v i (S_star i)) ∈ corePolytope B v S_star := by
  refine ⟨fun C ↦ ?_, fun i _ ↦ by simp only [sub_self, le_refl]⟩
  have hsum : (∑ i ∈ winningBidders S_star \ C, v i (S_star i)) + coalitionWelfare C v S_star =
      allocationWelfare v S_star := by
    rw [← sum_winningBidders_valuation_eq_allocationWelfare hv S_star, coalitionWelfare_def]
    have hC : ∑ j ∈ C, v j (S_star j) =
        ∑ j ∈ winningBidders S_star ∩ C, v j (S_star j) := by
      refine (Finset.sum_subset Finset.inter_subset_right fun j hjC hjnot ↦ ?_).symm
      have hjW : j ∉ winningBidders S_star := fun hW ↦ hjnot (Finset.mem_inter.mpr ⟨hW, hjC⟩)
      rw [eq_empty_of_notMem_winningBidders hjW, (isNonnegValuationMap_iff.mp hv j).empty]
    rw [hC, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  rw [sub_le_iff_le_add, hsum, hS.allocationWelfare_eq]
  refine efficientWelfare_mono h0 fun j S _ ↦ ?_
  by_cases hj : j ∈ C
  · rw [restrictValuations_of_mem hj]
  · rw [restrictValuations_of_notMem hj]; exact (isNonnegValuationMap_iff.mp hv j).nonneg S

/-- The core polytope is always nonempty under normalized non-negative valuations and
$\emptyset \in B_i$. -/
theorem nonempty_corePolytope {B : N → Finset (Finset M)}
    (h0 : ∀ i : N, ∅ ∈ B i) {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star) :
    (corePolytope B v S_star).Nonempty :=
  ⟨fun i ↦ v i (S_star i), valuation_mem_corePolytope h0 hv hS⟩

/-- The minimum-revenue core above $\hat{\vec{p}}$:
$\mathsf{MRC}(\hat{\vec{p}}) = \mathsf{MR}_{\mathsf{Core}(\vec{v})}(\hat{\vec{p}})$. -/
def minRevenueCoreAbove (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (p_hat : N → ℝ) : Set (N → ℝ) :=
  minRevenueAbove v S_star (corePolytope B v S_star) p_hat

/-- Definitional equality for `minRevenueCoreAbove`. -/
theorem minRevenueCoreAbove_def (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (p_hat : N → ℝ) :
    minRevenueCoreAbove B v S_star p_hat =
      minRevenueAbove v S_star (corePolytope B v S_star) p_hat := by rfl

/-- Convexity of the minimum-revenue core section `minRevenueCoreAbove B v S_star p_lb`. -/
theorem convex_minRevenueCoreAbove (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (p_lb : N → ℝ) :
    Convex ℝ (minRevenueCoreAbove B v S_star p_lb) :=
  convex_minRevenueAbove v S_star (convex_corePolytope B v S_star) p_lb

/-- The classical minimum-revenue core
$\mathsf{MRC} = \mathrm{argmin}\{\sum_{i \in W} p_i : \vec{p} \in \mathsf{Core}(\vec{v})\}$,
defined as $\mathsf{MRC}(\vec{p}^{\mathrm{VCG}})$. -/
noncomputable def minRevenueCore (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) : Set (N → ℝ) :=
  minRevenueCoreAbove B v S_star (vcgPayment B v S_star)

/-- Definitional equality for `minRevenueCore`. -/
theorem minRevenueCore_def (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) :
    minRevenueCore B v S_star =
      minRevenueCoreAbove B v S_star (vcgPayment B v S_star) := by rfl

/-- Because every $\vec{p} \in \mathsf{Core}(\vec{v})$ automatically satisfies
$p_i^{\mathrm{VCG}}(\vec{v}) \le p_i \le v_i(S_i^*)$ for all $i \in W$, membership in
`minRevenueCore` is equivalent to minimizing `winnerRevenue` over `corePolytope`. -/
theorem mem_minRevenueCore_iff {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {p : N → ℝ} :
    p ∈ minRevenueCore B v S_star ↔
      p ∈ corePolytope B v S_star ∧
        ∀ q ∈ corePolytope B v S_star, winnerRevenue S_star p ≤ winnerRevenue S_star q := by
  have hir_eq : irRegionAbove v S_star (corePolytope B v S_star) (vcgPayment B v S_star) =
      corePolytope B v S_star := by
    ext r
    simp only [mem_irRegionAbove_iff]
    exact ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, fun i hi ↦
      ⟨vcgPayment_le_of_mem_corePolytope hr hi, le_valuation_of_mem_corePolytope hr hi⟩⟩⟩
  rw [minRevenueCore_def, minRevenueCoreAbove_def, mem_minRevenueAbove_iff, hir_eq]

end CorePolytopeAndMRC

/-! ### 2. Canonical `GameTheory` cooperative core bridges -/

section CooperativeCoreBridge

variable {N M : Type*} [Fintype N] [DecidableEq N]

/-- Characteristic function of the seller-and-bidders cooperative game on `Option N`
(`none` representing the seller and `some i` representing bidder $i \in N$): coalitions
containing the seller achieve the efficient welfare $w(\vec{0}, \vec{v}_C)$ of their bidder
members $C$, while coalitions without the seller achieve $0$. -/
noncomputable def auctionCoalitionGame (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S : Finset (Option N)) : ℝ :=
  if none ∈ S then
    efficientWelfare B (restrictValuations (Finset.univ.filter fun i ↦ some i ∈ S) v)
  else 0

/-- Definitional equality for `auctionCoalitionGame`. -/
theorem auctionCoalitionGame_def (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S : Finset (Option N)) :
    auctionCoalitionGame B v S =
      if none ∈ S then
        efficientWelfare B (restrictValuations (Finset.univ.filter fun i ↦ some i ∈ S) v)
      else 0 := by rfl

/-- The empty coalition has worth zero in `auctionCoalitionGame`. -/
@[simp]
theorem auctionCoalitionGame_empty (B : N → Finset (Finset M)) (v : N → Finset M → ℝ) :
    auctionCoalitionGame B v ∅ = 0 := by
  simp only [auctionCoalitionGame_def, Finset.notMem_empty, ↓reduceIte]

/-- The seller-and-bidders cooperative game packaged as a canonical
`GameTheory.CooperativeGame (Option N)`. -/
noncomputable def auctionCooperativeGame (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) : GameTheory.CooperativeGame (Option N) where
  val := auctionCoalitionGame B v
  val_empty := auctionCoalitionGame_empty B v

/-- Evaluation of `auctionCooperativeGame` equals `auctionCoalitionGame`. -/
@[simp, grind =]
theorem auctionCooperativeGame_apply (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S : Finset (Option N)) :
    auctionCooperativeGame B v S = auctionCoalitionGame B v S := by rfl

/-- Payoff allocation on `Option N` induced by an allocation $\vec{S}^*$ and payment vector
$\vec{p}$: the seller (`none`) receives `winnerRevenue S_star p`, each winning bidder
`some i` ($i \in W$) receives quasilinear utility $v_i(S_i^*) - p_i$, and each non-winner
receives $0$. -/
def auctionPayoff [DecidableEq M] (v : N → Finset M → ℝ) (S_star : N → Finset M)
    (p : N → ℝ) : Option N → ℝ
  | none => winnerRevenue S_star p
  | some i => if i ∈ winningBidders S_star then v i (S_star i) - p i else 0

/-- Equivalence between the payment-space core polytope $\mathsf{Core}(\vec{v})$ and the
canonical cooperative transferable-utility core `GameTheory.InCore` of the seller-and-bidders
coalitional game. -/
theorem mem_corePolytope_iff_inCore [DecidableEq M] {B : N → Finset (Finset M)}
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star) {p : N → ℝ} :
    p ∈ corePolytope B v S_star ↔
      GameTheory.InCore (auctionCoalitionGame B v) (auctionPayoff v S_star p) := by
  have hsum_univ : ∑ x : Option N, auctionPayoff v S_star p x =
      auctionCoalitionGame B v Finset.univ := by
    rw [Fintype.sum_option, auctionPayoff]
    have hsome : (∑ i : N, auctionPayoff v S_star p (some i)) =
        ∑ i ∈ winningBidders S_star, (v i (S_star i) - p i) := by
      simp only [auctionPayoff, ← Finset.sum_filter, Finset.filter_univ_mem]
    rw [hsome, winnerRevenue_def, Finset.sum_sub_distrib, add_sub_cancel,
      sum_winningBidders_valuation_eq_allocationWelfare hv S_star, hS.allocationWelfare_eq,
      auctionCoalitionGame_def]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.filter_true, restrictValuations_univ]
  have hcoal_sum : ∀ C : Finset N,
      auctionPayoff v S_star p none +
          ∑ i ∈ C, auctionPayoff v S_star p (some i) =
        (∑ i ∈ winningBidders S_star \ C, p i) + coalitionWelfare C v S_star := by
    intro C
    dsimp only [auctionPayoff]
    have h1 : ∑ i ∈ C, (if i ∈ winningBidders S_star then v i (S_star i) - p i else 0) =
        ∑ i ∈ winningBidders S_star ∩ C, (v i (S_star i) - p i) := by
      rw [← Finset.sum_filter]
      congr 1; ext i; simp [and_comm]
    have h2 : ∑ i ∈ winningBidders S_star ∩ C, v i (S_star i) = coalitionWelfare C v S_star := by
      rw [coalitionWelfare_def]
      refine Finset.sum_subset Finset.inter_subset_right fun j hjC hjnot ↦ ?_
      have hjW : j ∉ winningBidders S_star := fun hW ↦ hjnot (Finset.mem_inter.mpr ⟨hW, hjC⟩)
      rw [eq_empty_of_notMem_winningBidders hjW, (isNonnegValuationMap_iff.mp hv j).empty]
    have h3 : (∑ i ∈ winningBidders S_star \ C, p i) +
        (∑ i ∈ winningBidders S_star ∩ C, p i) = winnerRevenue S_star p := by
      rw [winnerRevenue_def, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter]
    rw [h1, Finset.sum_sub_distrib, h2]
    linarith
  rw [GameTheory.inCore_iff]
  refine ⟨fun hp ↦ ⟨hsum_univ, fun S ↦ ?_⟩, fun ⟨_, hcoal⟩ ↦ ⟨fun C ↦ ?_, fun i hi ↦ ?_⟩⟩
  · by_cases hnone : none ∈ S
    · let C : Finset N := Finset.univ.filter fun i ↦ some i ∈ S
      have hS_eq : S = insert none (C.image Option.some) := by
        ext x
        cases x with
        | none => simp [hnone]
        | some i => simp [C]
      have hnot_img : none ∉ C.image Option.some := by simp
      have hsum_S : ∑ x ∈ S, auctionPayoff v S_star p x =
          (∑ i ∈ winningBidders S_star \ C, p i) + coalitionWelfare C v S_star := by
        rw [hS_eq, Finset.sum_insert hnot_img,
          Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective N h)]
        exact hcoal_sum C
      rw [auctionCoalitionGame_def, hsum_S]
      simp only [hnone, ↓reduceIte]
      linarith [hp.1 C]
    · rw [auctionCoalitionGame_def]
      simp only [hnone, ↓reduceIte]
      refine Finset.sum_nonneg fun x hx ↦ ?_
      cases x with
      | none => exact absurd hx hnone
      | some i =>
        dsimp [auctionPayoff]
        split_ifs with hi
        · exact hp.2 i hi
        · exact le_rfl
  · let S : Finset (Option N) := insert none (C.image Option.some)
    have hnone : none ∈ S := Finset.mem_insert_self _ _
    have hnot_img : none ∉ C.image Option.some := by simp
    have hfilt : (Finset.univ.filter fun i : N ↦ some i ∈ S) = C := by
      ext i; simp [S]
    have hS_le := hcoal S
    rw [auctionCoalitionGame_def] at hS_le
    simp only [hnone, ↓reduceIte, hfilt] at hS_le
    rw [Finset.sum_insert hnot_img,
      Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective N h),
      hcoal_sum C] at hS_le
    linarith
  · have hsingle := hcoal {some i}
    rw [auctionCoalitionGame_def] at hsingle
    simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte, Finset.sum_singleton] at hsingle
    simpa only [auctionPayoff, hi, ↓reduceIte] using hsingle

/-- Exact equivalence between `p ∈ corePolytope B v S_star` and membership of
`auctionPayoff v S_star p` in the canonical `GameTheory.CooperativeGame.core` of
`auctionCooperativeGame B v`. -/
theorem mem_corePolytope_iff_mem_cooperativeCore [DecidableEq M] {B : N → Finset (Finset M)}
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star) {p : N → ℝ} :
    p ∈ corePolytope B v S_star ↔
      auctionPayoff v S_star p ∈ (auctionCooperativeGame B v).core := by
  rw [mem_corePolytope_iff_inCore hv hS, GameTheory.inCore_iff,
    GameTheory.CooperativeGame.mem_core_iff]
  simp only [auctionCooperativeGame_apply]

/-- The cooperative core of `auctionCooperativeGame B v` is always nonempty under normalized
non-negative valuations and $\emptyset \in B_i$. -/
theorem nonempty_cooperativeCore_auctionCooperativeGame {B : N → Finset (Finset M)}
    (h0 : ∀ i : N, ∅ ∈ B i) {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star) :
    (auctionCooperativeGame B v).core.Nonempty := by
  classical
  exact ⟨auctionPayoff v S_star (fun i ↦ v i (S_star i)),
    (mem_corePolytope_iff_mem_cooperativeCore hv hS).mp (valuation_mem_corePolytope h0 hv hS)⟩

/-- Compactness of the cooperative core of `auctionCooperativeGame B v`, inherited from
`GameTheory.CooperativeGame.isCompact_core`. -/
theorem isCompact_cooperativeCore_auctionCooperativeGame (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) :
    IsCompact (auctionCooperativeGame B v).core :=
  (auctionCooperativeGame B v).isCompact_core

/-- Polytope structure of the cooperative core of `auctionCooperativeGame B v`, inherited from
`GameTheory.CooperativeGame.isPolytope_core`. -/
theorem isPolytope_cooperativeCore_auctionCooperativeGame {B : N → Finset (Finset M)}
    (h0 : ∀ i : N, ∅ ∈ B i) {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star) :
    Convex.IsPolytope (auctionCooperativeGame B v).core :=
  (auctionCooperativeGame B v).isPolytope_core
    (nonempty_cooperativeCore_auctionCooperativeGame h0 hv hS)

end CooperativeCoreBridge

end Papers.arxiv_2505_13680
