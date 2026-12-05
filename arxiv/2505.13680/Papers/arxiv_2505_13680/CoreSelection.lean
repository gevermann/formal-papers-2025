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

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2505_13680.OptimalIncentives

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Core-Selecting Payment Rules and Quadratic Programming

This module formalizes Section 6 ("Experiments", lines 378–392) and the weighted sum-of-squares
rule discussed in Section 6.2 (line 494) of Siddharth Prasad, Maria-Florina Balcan, and Tuomas
Sandholm, *"Weakest Bidder Types and New Core-Selecting Combinatorial Auctions"*
(`arXiv:2505.13680v1`):

1. **Five core-selecting payment rules & weighted Euclidean rules (lines 380–390, 494)**:
   defines `weightedSqDistOnWinners`, `sqDistOnWinners`, `IsWeightedNearestOnWinners`, and
   `IsNearestOnWinners`, formalizes the five Section 6 payment rules (`isVanillaVCGNearest`,
   `isVanillaZeroNearest`, `isWTNearest`, `isZeroNearest`, `isVCGNearest`) plus the weighted
   $\mathsf{MRC}(\vec{p}^{\mathrm{WT}})$ family (`isWeightedNearestOnWinners_mrc`), proves
   unrestricted-type-space collapse (`isWTNearest_iff_isVanillaVCGNearest_of_unrestricted`,
   `isZeroNearest_iff_isVanillaZeroNearest_of_unrestricted`,
   `isVCGNearest_iff_isVanillaVCGNearest_of_unrestricted`), and proves uniqueness on winning
   bidders over any convex region (`eqOn_winningBidders_of_isWeightedNearestOnWinners_of_convex`).
2. **Revenue-minimization `LP` and strictly convex `QP(r)` bridge (line 391)**:
   defines the restricted coalition polytope `corePolytopeOn`, `coreLPFeasibleOn`,
   `IsCoreLPOptimalOn`, `coreQPFeasibleOn`, and `IsCoreWeightedQPOptimalOn`, proves LP
   compactness/attainment (`exists_isCoreLPOptimalOn`), embeds `QP(r)` into canonical
   `Optimization.QuadraticProgram` on `WinnerIdx S_star` (`coreQPHessian_posDef`,
   `isCoreWeightedQPOptimalOn_iff_isQPPrimalOpt`), proves exact equivalence of `(LP + QP(r*))`
   with `IsWeightedNearestOnWinners` on `minRevenueCoreAbove`
   (`lp_and_qp_iff_isWeightedNearestOnWinners`), proves existence and winner-uniqueness for all
   five Section 6 rules (`existsUnique_on_winningBidders_isWTNearest`, etc.), and shows why
   omitting the `LP` revenue bound `‖p‖₁ = r*` can select points outside `MRC`
   (`exists_closer_outside_minRevenueCoreAbove`).

(The Day–Sandholm reduced-bid core-constraint generation oracle and multi-step termination proof
live in `Papers.arxiv_2505_13680.CoreConstraintGeneration`.)

## Main declarations

- `Papers.arxiv_2505_13680.weightedSqDistOnWinners`,
  `Papers.arxiv_2505_13680.sqDistOnWinners`,
  `Papers.arxiv_2505_13680.IsWeightedNearestOnWinners`,
  `Papers.arxiv_2505_13680.IsNearestOnWinners`,
  `Papers.arxiv_2505_13680.isVanillaVCGNearest`,
  `Papers.arxiv_2505_13680.isVanillaZeroNearest`,
  `Papers.arxiv_2505_13680.isWTNearest`,
  `Papers.arxiv_2505_13680.isZeroNearest`,
  `Papers.arxiv_2505_13680.isVCGNearest`,
  `Papers.arxiv_2505_13680.eqOn_winningBidders_of_isWeightedNearestOnWinners_of_convex`,
  `Papers.arxiv_2505_13680.eqOn_winningBidders_of_isNearestOnWinners_of_convex`.
- `Papers.arxiv_2505_13680.WinnerIdx`,
  `Papers.arxiv_2505_13680.corePolytopeOn`,
  `Papers.arxiv_2505_13680.coreLPFeasibleOn`,
  `Papers.arxiv_2505_13680.IsCoreLPOptimalOn`,
  `Papers.arxiv_2505_13680.coreQPFeasibleOn`,
  `Papers.arxiv_2505_13680.IsCoreWeightedQPOptimalOn`,
  `Papers.arxiv_2505_13680.exists_isCoreLPOptimalOn`,
  `Papers.arxiv_2505_13680.isCoreWeightedQPOptimalOn_iff_isQPPrimalOpt`,
  `Papers.arxiv_2505_13680.lp_and_qp_iff_isWeightedNearestOnWinners`,
  `Papers.arxiv_2505_13680.existsUnique_on_winningBidders_isWeightedNearestOnWinners_mrc`,
  `Papers.arxiv_2505_13680.existsUnique_on_winningBidders_isWTNearest`,
  `Papers.arxiv_2505_13680.existsUnique_on_winningBidders_isZeroNearest`,
  `Papers.arxiv_2505_13680.existsUnique_on_winningBidders_isVCGNearest`,
  `Papers.arxiv_2505_13680.existsUnique_on_winningBidders_isVanillaVCGNearest`,
  `Papers.arxiv_2505_13680.existsUnique_on_winningBidders_isVanillaZeroNearest`,
  `Papers.arxiv_2505_13680.exists_closer_outside_minRevenueCoreAbove`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 6,
lines 378–392, and Section 6.2, line 494):
- Five core-selecting payment rules (lines 380–390) and weighted squares (line 494):
  `weightedSqDistOnWinners`, `sqDistOnWinners`, `IsWeightedNearestOnWinners`,
  `IsNearestOnWinners`, `isVanillaVCGNearest`, `isVanillaZeroNearest`, `isWTNearest`,
  `isZeroNearest`, `isVCGNearest`,
  `eqOn_winningBidders_of_isWeightedNearestOnWinners_of_convex`.
- Quadratic programming `QP(r)` and revenue-minimization `LP` (line 391): `corePolytopeOn`,
  `coreLPFeasibleOn`, `IsCoreLPOptimalOn`, `coreQPFeasibleOn`, `IsCoreWeightedQPOptimalOn`,
  `isCoreWeightedQPOptimalOn_iff_isQPPrimalOpt`, `lp_and_qp_iff_isWeightedNearestOnWinners`,
  `existsUnique_on_winningBidders_isWTNearest`,
  `existsUnique_on_winningBidders_isZeroNearest`,
  `existsUnique_on_winningBidders_isVCGNearest`,
  `existsUnique_on_winningBidders_isVanillaVCGNearest`,
  `existsUnique_on_winningBidders_isVanillaZeroNearest`,
  `exists_closer_outside_minRevenueCoreAbove`.

## Formalization Notes

None in Section 6 (lines 378–392) or Section 6.2 (line 494).
-/

public section

namespace Papers.arxiv_2505_13680

open Function Matrix

/-! ### 1. Core-selecting Euclidean / weighted rules and winner uniqueness -/

section CoreSelectingRules

variable {N M : Type*} [Fintype N] [DecidableEq M]

/-- Weighted squared Euclidean distance $\sum_{i \in W} w_i (p_i - p_i^{\mathrm{ref}})^2$ over the
winning bidders $W = \mathrm{winningBidders}(\vec{S}^*)$. -/
def weightedSqDistOnWinners (w : N → ℝ) (S_star : N → Finset M) (p p_ref : N → ℝ) : ℝ :=
  ∑ i ∈ winningBidders S_star, w i * (p i - p_ref i) ^ 2

/-- Definitional equality for `weightedSqDistOnWinners`. -/
theorem weightedSqDistOnWinners_def (w : N → ℝ) (S_star : N → Finset M) (p p_ref : N → ℝ) :
    weightedSqDistOnWinners w S_star p p_ref =
      ∑ i ∈ winningBidders S_star, w i * (p i - p_ref i) ^ 2 := by rfl

/-- Squared Euclidean distance $\sum_{i \in W} (p_i - p_i^{\mathrm{ref}})^2$ on winning bidders. -/
def sqDistOnWinners (S_star : N → Finset M) (p p_ref : N → ℝ) : ℝ :=
  weightedSqDistOnWinners (fun _ ↦ 1) S_star p p_ref

/-- Definitional equality for `sqDistOnWinners`. -/
theorem sqDistOnWinners_def (S_star : N → Finset M) (p p_ref : N → ℝ) :
    sqDistOnWinners S_star p p_ref =
      weightedSqDistOnWinners (fun _ ↦ 1) S_star p p_ref := by rfl

/-- Sum-of-squares expansion of `sqDistOnWinners`. -/
theorem sqDistOnWinners_eq_sum_sq (S_star : N → Finset M) (p p_ref : N → ℝ) :
    sqDistOnWinners S_star p p_ref =
      ∑ i ∈ winningBidders S_star, (p i - p_ref i) ^ 2 := by
  simp only [sqDistOnWinners_def, weightedSqDistOnWinners_def, one_mul]

/-- If two price vectors agree on `winningBidders S_star`, they have equal weighted squared
distance to any reference point `p_ref`. -/
theorem weightedSqDistOnWinners_eq_of_eqOn {w : N → ℝ} {S_star : N → Finset M} {p q p_ref : N → ℝ}
    (heq : ∀ i ∈ winningBidders S_star, p i = q i) :
    weightedSqDistOnWinners w S_star p p_ref = weightedSqDistOnWinners w S_star q p_ref := by
  rw [weightedSqDistOnWinners_def, weightedSqDistOnWinners_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [heq i hi]

/-- A price vector $\vec{p} \in R$ minimizes the weighted squared Euclidean distance
$\sum_{i \in W} w_i (q_i - p_i^{\mathrm{ref}})^2$ over a region $R \subseteq \mathbb{R}^N$. -/
def IsWeightedNearestOnWinners (w : N → ℝ) (S_star : N → Finset M)
    (R : Set (N → ℝ)) (p_ref p : N → ℝ) : Prop :=
  p ∈ R ∧ ∀ q ∈ R, weightedSqDistOnWinners w S_star p p_ref ≤
    weightedSqDistOnWinners w S_star q p_ref

/-- Definitional equality for `IsWeightedNearestOnWinners`. -/
theorem isWeightedNearestOnWinners_def (w : N → ℝ) (S_star : N → Finset M)
    (R : Set (N → ℝ)) (p_ref p : N → ℝ) :
    IsWeightedNearestOnWinners w S_star R p_ref p =
      (p ∈ R ∧ ∀ q ∈ R, weightedSqDistOnWinners w S_star p p_ref ≤
        weightedSqDistOnWinners w S_star q p_ref) := by rfl

/-- Logical characterization for `IsWeightedNearestOnWinners`. -/
@[simp, grind =]
theorem isWeightedNearestOnWinners_iff {w : N → ℝ} {S_star : N → Finset M}
    {R : Set (N → ℝ)} {p_ref p : N → ℝ} :
    IsWeightedNearestOnWinners w S_star R p_ref p ↔
      p ∈ R ∧ ∀ q ∈ R, weightedSqDistOnWinners w S_star p p_ref ≤
        weightedSqDistOnWinners w S_star q p_ref := Iff.rfl

/-- Membership projection from `IsWeightedNearestOnWinners`. -/
theorem IsWeightedNearestOnWinners.mem {w : N → ℝ} {S_star : N → Finset M}
    {R : Set (N → ℝ)} {p_ref p : N → ℝ}
    (h : IsWeightedNearestOnWinners w S_star R p_ref p) : p ∈ R := h.1

/-- Optimality projection from `IsWeightedNearestOnWinners`. -/
theorem IsWeightedNearestOnWinners.le {w : N → ℝ} {S_star : N → Finset M}
    {R : Set (N → ℝ)} {p_ref p q : N → ℝ}
    (h : IsWeightedNearestOnWinners w S_star R p_ref p) (hq : q ∈ R) :
    weightedSqDistOnWinners w S_star p p_ref ≤ weightedSqDistOnWinners w S_star q p_ref :=
  h.2 q hq

/-- Unweighted Euclidean nearest point on `winningBidders S_star` over a region $R$. -/
def IsNearestOnWinners (S_star : N → Finset M) (R : Set (N → ℝ)) (p_ref p : N → ℝ) : Prop :=
  IsWeightedNearestOnWinners (fun _ ↦ 1) S_star R p_ref p

/-- Definitional equality for `IsNearestOnWinners`. -/
theorem isNearestOnWinners_def (S_star : N → Finset M) (R : Set (N → ℝ)) (p_ref p : N → ℝ) :
    IsNearestOnWinners S_star R p_ref p =
      IsWeightedNearestOnWinners (fun _ ↦ 1) S_star R p_ref p := by rfl

/-- Logical characterization for `IsNearestOnWinners`. -/
@[simp, grind =]
theorem isNearestOnWinners_iff {S_star : N → Finset M} {R : Set (N → ℝ)} {p_ref p : N → ℝ} :
    IsNearestOnWinners S_star R p_ref p ↔
      p ∈ R ∧ ∀ q ∈ R, sqDistOnWinners S_star p p_ref ≤ sqDistOnWinners S_star q p_ref := by
  rfl

/-- Uniqueness on winning bidders: any two minimizers of a strictly positively weighted squared
Euclidean distance ($w_i > 0$ for all $i \in W$) over a convex region $R$ agree on every winning
bidder $i \in W$. -/
theorem eqOn_winningBidders_of_isWeightedNearestOnWinners_of_convex
    {w : N → ℝ} {S_star : N → Finset M} (hw : ∀ i ∈ winningBidders S_star, 0 < w i)
    {R : Set (N → ℝ)} (hR : Convex ℝ R) {p_ref p q : N → ℝ}
    (hp : IsWeightedNearestOnWinners w S_star R p_ref p)
    (hq : IsWeightedNearestOnWinners w S_star R p_ref q) :
    ∀ i ∈ winningBidders S_star, p i = q i := by
  let m : N → ℝ := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hm : m ∈ R := hR hp.mem hq.mem (by norm_num) (by norm_num) (by norm_num)
  have hpm := hp.le hm
  have hqm := hq.le hm
  have hpara :
      weightedSqDistOnWinners w S_star m p_ref +
        (1 / 4 : ℝ) * ∑ i ∈ winningBidders S_star, w i * (p i - q i) ^ 2 =
      (1 / 2 : ℝ) * weightedSqDistOnWinners w S_star p p_ref +
        (1 / 2 : ℝ) * weightedSqDistOnWinners w S_star q p_ref := by
    simp only [weightedSqDistOnWinners_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change w i * ((1 / 2 : ℝ) * p i + (1 / 2 : ℝ) * q i - p_ref i) ^ 2 +
        (1 / 4 : ℝ) * (w i * (p i - q i) ^ 2) =
      (1 / 2 : ℝ) * (w i * (p i - p_ref i) ^ 2) +
        (1 / 2 : ℝ) * (w i * (q i - p_ref i) ^ 2)
    ring
  have hsum_le : ∑ i ∈ winningBidders S_star, w i * (p i - q i) ^ 2 ≤ 0 := by linarith
  have hsum_zero : ∑ i ∈ winningBidders S_star, w i * (p i - q i) ^ 2 = 0 :=
    le_antisymm hsum_le
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi).le (sq_nonneg _))
  intro i hi
  have hterm_zero : w i * (p i - q i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
      mul_nonneg (hw j hj).le (sq_nonneg _)).mp hsum_zero i hi
  rcases mul_eq_zero.mp hterm_zero with hw0 | hsq0
  · exact absurd hw0 (ne_of_gt (hw i hi))
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Uniqueness on winning bidders for unweighted Euclidean nearest points over any convex
region $R$. -/
theorem eqOn_winningBidders_of_isNearestOnWinners_of_convex
    {S_star : N → Finset M} {R : Set (N → ℝ)} (hR : Convex ℝ R) {p_ref p q : N → ℝ}
    (hp : IsNearestOnWinners S_star R p_ref p)
    (hq : IsNearestOnWinners S_star R p_ref q) :
    ∀ i ∈ winningBidders S_star, p i = q i :=
  eqOn_winningBidders_of_isWeightedNearestOnWinners_of_convex (fun _ _ ↦ zero_lt_one) hR hp hq

section FiveRules

variable [DecidableEq N]

/-- Weighted sum-of-squares core-selecting rule over $\mathsf{MRC}(\vec{p}^{\mathrm{WT}}(\vec{v}))$
(Section 6.2, line 494; Bünz et al. 2022). -/
noncomputable def isWeightedNearestOnWinners_mrc (w : N → ℝ) (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (S_star : N → Finset M)
    (p_ref p : N → ℝ) : Prop :=
  IsWeightedNearestOnWinners w S_star
    (minRevenueCoreAbove B v S_star (wtPayment B Θ v S_star)) p_ref p

/-- Vanilla VCG-nearest rule (Day–Raghavan 2007 / Day–Cramton 2012):
$\arg\min_{\vec{p} \in \mathsf{MRC}(\vec{p}^{\mathrm{VCG}})}
\|\vec{p} - \vec{p}^{\mathrm{VCG}}\|_2^2$. -/
noncomputable def isVanillaVCGNearest (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (p : N → ℝ) : Prop :=
  IsNearestOnWinners S_star (minRevenueCore B v S_star) (vcgPayment B v S_star) p

/-- Vanilla zero-nearest rule (Erdil–Klemperer 2010):
$\arg\min_{\vec{p} \in \mathsf{MRC}(\vec{p}^{\mathrm{VCG}})} \|\vec{p}\|_2^2$. -/
noncomputable def isVanillaZeroNearest (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (p : N → ℝ) : Prop :=
  IsNearestOnWinners S_star (minRevenueCore B v S_star) 0 p

/-- WT-nearest rule (Prasad–Balcan–Sandholm, Section 6):
$\arg\min_{\vec{p} \in \mathsf{MRC}(\vec{p}^{\mathrm{WT}})}
\|\vec{p} - \vec{p}^{\mathrm{WT}}\|_2^2$. -/
noncomputable def isWTNearest (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (p : N → ℝ) : Prop :=
  IsNearestOnWinners S_star (minRevenueCoreAbove B v S_star (wtPayment B Θ v S_star))
    (wtPayment B Θ v S_star) p

/-- Zero-nearest rule above WT (Prasad–Balcan–Sandholm, Section 6):
$\arg\min_{\vec{p} \in \mathsf{MRC}(\vec{p}^{\mathrm{WT}})} \|\vec{p}\|_2^2$. -/
noncomputable def isZeroNearest (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (p : N → ℝ) : Prop :=
  IsNearestOnWinners S_star (minRevenueCoreAbove B v S_star (wtPayment B Θ v S_star)) 0 p

/-- VCG-nearest rule above WT (Prasad–Balcan–Sandholm, Section 6):
$\arg\min_{\vec{p} \in \mathsf{MRC}(\vec{p}^{\mathrm{WT}})}
\|\vec{p} - \vec{p}^{\mathrm{VCG}}\|_2^2$. -/
noncomputable def isVCGNearest (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (p : N → ℝ) : Prop :=
  IsNearestOnWinners S_star (minRevenueCoreAbove B v S_star (wtPayment B Θ v S_star))
    (vcgPayment B v S_star) p

/-- Definitional equality for `isWeightedNearestOnWinners_mrc`. -/
theorem isWeightedNearestOnWinners_mrc_def (w : N → ℝ) (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (S_star : N → Finset M)
    (p_ref p : N → ℝ) :
    isWeightedNearestOnWinners_mrc w B Θ v S_star p_ref p =
      IsWeightedNearestOnWinners w S_star
        (minRevenueCoreAbove B v S_star (wtPayment B Θ v S_star)) p_ref p := by rfl

/-- Definitional equality for `isVanillaVCGNearest`. -/
theorem isVanillaVCGNearest_def (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (p : N → ℝ) :
    isVanillaVCGNearest B v S_star p =
      IsNearestOnWinners S_star (minRevenueCore B v S_star) (vcgPayment B v S_star) p := by rfl

/-- Definitional equality for `isVanillaZeroNearest`. -/
theorem isVanillaZeroNearest_def (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (p : N → ℝ) :
    isVanillaZeroNearest B v S_star p =
      IsNearestOnWinners S_star (minRevenueCore B v S_star) 0 p := by rfl

/-- Definitional equality for `isWTNearest`. -/
theorem isWTNearest_def (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (p : N → ℝ) :
    isWTNearest B Θ v S_star p =
      IsNearestOnWinners S_star (minRevenueCoreAbove B v S_star (wtPayment B Θ v S_star))
        (wtPayment B Θ v S_star) p := by rfl

/-- Definitional equality for `isZeroNearest`. -/
theorem isZeroNearest_def (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (p : N → ℝ) :
    isZeroNearest B Θ v S_star p =
      IsNearestOnWinners S_star (minRevenueCoreAbove B v S_star (wtPayment B Θ v S_star)) 0 p :=
  by rfl

/-- Definitional equality for `isVCGNearest`. -/
theorem isVCGNearest_def (B : N → Finset (Finset M)) (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (p : N → ℝ) :
    isVCGNearest B Θ v S_star p =
      IsNearestOnWinners S_star (minRevenueCoreAbove B v S_star (wtPayment B Θ v S_star))
        (vcgPayment B v S_star) p := by rfl

/-- On an unrestricted type space, the WT-nearest rule collapses to vanilla VCG-nearest. -/
theorem isWTNearest_iff_isVanillaVCGNearest_of_unrestricted
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : v ∈ unrestrictedTypeSpace N M)
    (S_star : N → Finset M) (p : N → ℝ) :
    isWTNearest B (unrestrictedTypeSpace N M) v S_star p ↔
      isVanillaVCGNearest B v S_star p := by
  have hwt : wtPayment B (unrestrictedTypeSpace N M) v S_star = vcgPayment B v S_star :=
    funext fun i ↦ wtPayment_unrestrictedTypeSpace h0 hv S_star i
  rw [isWTNearest_def, isVanillaVCGNearest_def, hwt, ← minRevenueCore_def]

/-- On an unrestricted type space, the zero-nearest rule above WT collapses to vanilla
zero-nearest. -/
theorem isZeroNearest_iff_isVanillaZeroNearest_of_unrestricted
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : v ∈ unrestrictedTypeSpace N M)
    (S_star : N → Finset M) (p : N → ℝ) :
    isZeroNearest B (unrestrictedTypeSpace N M) v S_star p ↔
      isVanillaZeroNearest B v S_star p := by
  rw [isZeroNearest_def, isVanillaZeroNearest_def,
    minRevenueCoreAbove_wtPayment_eq_minRevenueCore_of_unrestricted h0 hv S_star]

/-- On an unrestricted type space, the VCG-nearest rule above WT collapses to vanilla
VCG-nearest. -/
theorem isVCGNearest_iff_isVanillaVCGNearest_of_unrestricted
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : v ∈ unrestrictedTypeSpace N M)
    (S_star : N → Finset M) (p : N → ℝ) :
    isVCGNearest B (unrestrictedTypeSpace N M) v S_star p ↔
      isVanillaVCGNearest B v S_star p := by
  rw [isVCGNearest_def, isVanillaVCGNearest_def,
    minRevenueCoreAbove_wtPayment_eq_minRevenueCore_of_unrestricted h0 hv S_star]

/-- Winner uniqueness for the weighted $\mathsf{MRC}(\vec{p}^{\mathrm{WT}})$ rule when weights on
winners are strictly positive. -/
theorem eqOn_winningBidders_of_isWeightedNearestOnWinners_mrc
    {w : N → ℝ} {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M}
    (hw : ∀ i ∈ winningBidders S_star, 0 < w i) {p_ref p q : N → ℝ}
    (hp : isWeightedNearestOnWinners_mrc w B Θ v S_star p_ref p)
    (hq : isWeightedNearestOnWinners_mrc w B Θ v S_star p_ref q) :
    ∀ i ∈ winningBidders S_star, p i = q i :=
  eqOn_winningBidders_of_isWeightedNearestOnWinners_of_convex hw
    (convex_minRevenueCoreAbove B v S_star (wtPayment B Θ v S_star)) hp hq

end FiveRules

end CoreSelectingRules

/-! ### 2. Revenue LP, strictly convex `QP(r)` bridge, and existence/uniqueness -/

section LPAndQPBridge

variable {N M : Type*} [Fintype N] [DecidableEq N] [DecidableEq M]

/-- Index subtype of winning bidders $W = \{i \in N : S_i^* \neq \emptyset\}$. -/
abbrev WinnerIdx (S_star : N → Finset M) :=
  {i : N // i ∈ winningBidders S_star}

/-- Restrict a price vector `p : N → ℝ` to the winning-bidder subspace `WinnerIdx S_star → ℝ`. -/
def restrictToWinners (S_star : N → Finset M) (p : N → ℝ) : WinnerIdx S_star → ℝ :=
  fun i ↦ p i.1

/-- Extend a winning-bidder price vector `x : WinnerIdx S_star → ℝ` back to `N → ℝ` using `p₀` on
non-winning bidders. -/
def extendFromWinners (S_star : N → Finset M) (p₀ : N → ℝ) (x : WinnerIdx S_star → ℝ) :
    N → ℝ :=
  fun i ↦ if hi : i ∈ winningBidders S_star then x ⟨i, hi⟩ else p₀ i

@[simp]
theorem extendFromWinners_of_mem {S_star : N → Finset M} (p₀ : N → ℝ)
    (x : WinnerIdx S_star → ℝ) {i : N} (hi : i ∈ winningBidders S_star) :
    extendFromWinners S_star p₀ x i = x ⟨i, hi⟩ := by
  simp only [extendFromWinners, hi, ↓reduceDIte]

@[simp]
theorem restrictToWinners_extendFromWinners {S_star : N → Finset M} (p₀ : N → ℝ)
    (x : WinnerIdx S_star → ℝ) :
    restrictToWinners S_star (extendFromWinners S_star p₀ x) = x := by
  ext i
  exact extendFromWinners_of_mem p₀ x i.2

/-- Restricted core polytope enforcing only coalitions $C \in C_0$ together with individual
rationality $p_i \le v_i(S_i^*)$ on all winners $i \in W$. -/
def corePolytopeOn (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C₀ : Set (Finset N)) : Set (N → ℝ) :=
  {p | (∀ C ∈ C₀,
      efficientWelfare B (restrictValuations C v) - coalitionWelfare C v S_star ≤
        ∑ i ∈ winningBidders S_star \ C, p i) ∧
    ∀ i ∈ winningBidders S_star, 0 ≤ v i (S_star i) - p i}

/-- Definitional equality for `corePolytopeOn`. -/
theorem corePolytopeOn_def (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C₀ : Set (Finset N)) :
    corePolytopeOn B v S_star C₀ =
      {p | (∀ C ∈ C₀,
          efficientWelfare B (restrictValuations C v) - coalitionWelfare C v S_star ≤
            ∑ i ∈ winningBidders S_star \ C, p i) ∧
        ∀ i ∈ winningBidders S_star, 0 ≤ v i (S_star i) - p i} := by rfl

/-- Membership characterization for `corePolytopeOn`. -/
@[simp, grind =]
theorem mem_corePolytopeOn_iff {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C₀ : Set (Finset N)} {p : N → ℝ} :
    p ∈ corePolytopeOn B v S_star C₀ ↔
      (∀ C ∈ C₀,
        efficientWelfare B (restrictValuations C v) - coalitionWelfare C v S_star ≤
          ∑ i ∈ winningBidders S_star \ C, p i) ∧
      ∀ i ∈ winningBidders S_star, 0 ≤ v i (S_star i) - p i := by rfl

/-- Full coalition coverage `C₀ = Set.univ` recovers `corePolytope`. -/
@[simp]
theorem corePolytopeOn_univ (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) :
    corePolytopeOn B v S_star Set.univ = corePolytope B v S_star := by
  ext p
  simp only [mem_corePolytopeOn_iff, Set.mem_univ, forall_true_left, mem_corePolytope_iff]

/-- Full `Finset.univ` coalition coverage recovers `corePolytope`. -/
theorem corePolytopeOn_finsetUniv (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) :
    corePolytopeOn B v S_star (Finset.univ : Finset (Finset N)) = corePolytope B v S_star := by
  rw [Finset.coe_univ, corePolytopeOn_univ]

/-- Restricted `LP` feasible region $\{\vec{p} \in \mathsf{Core}_{C_0}(\vec{v}) : p_i^{\mathrm{lb}}
\le p_i \le v_i(S_i^*) \;\forall i \in W\}$. -/
def coreLPFeasibleOn (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C₀ : Set (Finset N)) (p_lb : N → ℝ) : Set (N → ℝ) :=
  irRegionAbove v S_star (corePolytopeOn B v S_star C₀) p_lb

/-- Definitional equality for `coreLPFeasibleOn`. -/
theorem coreLPFeasibleOn_def (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C₀ : Set (Finset N)) (p_lb : N → ℝ) :
    coreLPFeasibleOn B v S_star C₀ p_lb =
      irRegionAbove v S_star (corePolytopeOn B v S_star C₀) p_lb := by rfl

/-- Membership characterization for `coreLPFeasibleOn`. -/
@[simp, grind =]
theorem mem_coreLPFeasibleOn_iff {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C₀ : Set (Finset N)} {p_lb p : N → ℝ} :
    p ∈ coreLPFeasibleOn B v S_star C₀ p_lb ↔
      p ∈ corePolytopeOn B v S_star C₀ ∧
      ∀ i ∈ winningBidders S_star, p_lb i ≤ p i ∧ p i ≤ v i (S_star i) := by
  rw [coreLPFeasibleOn_def, mem_irRegionAbove_iff]

/-- On `Finset.univ`, `coreLPFeasibleOn` equals
`irRegionAbove v S_star (corePolytope B v S_star) p_lb`. -/
theorem coreLPFeasibleOn_finsetUniv (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (p_lb : N → ℝ) :
    coreLPFeasibleOn B v S_star (Finset.univ : Finset (Finset N)) p_lb =
      irRegionAbove v S_star (corePolytope B v S_star) p_lb := by
  rw [coreLPFeasibleOn_def, corePolytopeOn_finsetUniv]

/-- Optimal revenue value $\inf\{\sum_{i \in W} p_i : \vec{p} \in \mathrm{coreLPFeasibleOn}\}$
of the restricted core revenue `LP`. -/
noncomputable def coreLPOptValueOn (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C₀ : Set (Finset N)) (p_lb : N → ℝ) : ℝ :=
  sInf (winnerRevenue S_star '' coreLPFeasibleOn B v S_star C₀ p_lb)

/-- Optimality predicate `IsCoreLPOptimalOn` for the restricted revenue-minimization `LP`. -/
def IsCoreLPOptimalOn (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C₀ : Set (Finset N)) (p_lb p : N → ℝ) : Prop :=
  p ∈ coreLPFeasibleOn B v S_star C₀ p_lb ∧
    ∀ q ∈ coreLPFeasibleOn B v S_star C₀ p_lb, winnerRevenue S_star p ≤ winnerRevenue S_star q

/-- Definitional equality for `IsCoreLPOptimalOn`. -/
theorem isCoreLPOptimalOn_def (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C₀ : Set (Finset N)) (p_lb p : N → ℝ) :
    IsCoreLPOptimalOn B v S_star C₀ p_lb p =
      (p ∈ coreLPFeasibleOn B v S_star C₀ p_lb ∧
        ∀ q ∈ coreLPFeasibleOn B v S_star C₀ p_lb,
          winnerRevenue S_star p ≤ winnerRevenue S_star q) := by rfl

/-- Feasibility projection from `IsCoreLPOptimalOn`. -/
theorem IsCoreLPOptimalOn.mem {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C₀ : Set (Finset N)} {p_lb p : N → ℝ}
    (h : IsCoreLPOptimalOn B v S_star C₀ p_lb p) :
    p ∈ coreLPFeasibleOn B v S_star C₀ p_lb := h.1

/-- Revenue-minimality projection from `IsCoreLPOptimalOn`. -/
theorem IsCoreLPOptimalOn.le {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C₀ : Set (Finset N)} {p_lb p q : N → ℝ}
    (h : IsCoreLPOptimalOn B v S_star C₀ p_lb p)
    (hq : q ∈ coreLPFeasibleOn B v S_star C₀ p_lb) :
    winnerRevenue S_star p ≤ winnerRevenue S_star q := h.2 q hq

/-- On `Finset.univ`, `IsCoreLPOptimalOn` is exact membership in `minRevenueCoreAbove`. -/
theorem isCoreLPOptimalOn_finsetUniv_iff {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {p_lb p : N → ℝ} :
    IsCoreLPOptimalOn B v S_star (Finset.univ : Finset (Finset N)) p_lb p ↔
      p ∈ minRevenueCoreAbove B v S_star p_lb := by
  rw [isCoreLPOptimalOn_def, coreLPFeasibleOn_finsetUniv, minRevenueCoreAbove_def,
    mem_minRevenueAbove_iff]

/-- Feasible set of the restricted quadratic program `QP(r)`:
$\{\vec{p} \in \mathrm{coreLPFeasibleOn} : \sum_{i \in W} p_i = r\}$. -/
def coreQPFeasibleOn (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C₀ : Set (Finset N)) (p_lb : N → ℝ) (r : ℝ) : Set (N → ℝ) :=
  {p ∈ coreLPFeasibleOn B v S_star C₀ p_lb | winnerRevenue S_star p = r}

/-- Definitional equality for `coreQPFeasibleOn`. -/
theorem coreQPFeasibleOn_def (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C₀ : Set (Finset N)) (p_lb : N → ℝ) (r : ℝ) :
    coreQPFeasibleOn B v S_star C₀ p_lb r =
      {p ∈ coreLPFeasibleOn B v S_star C₀ p_lb | winnerRevenue S_star p = r} := by rfl

/-- Membership characterization for `coreQPFeasibleOn`. -/
@[simp, grind =]
theorem mem_coreQPFeasibleOn_iff {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C₀ : Set (Finset N)} {p_lb : N → ℝ} {r : ℝ} {p : N → ℝ} :
    p ∈ coreQPFeasibleOn B v S_star C₀ p_lb r ↔
      p ∈ coreLPFeasibleOn B v S_star C₀ p_lb ∧ winnerRevenue S_star p = r := by rfl

/-- Optimality predicate for the weighted quadratic program `QP(r)` over `C₀`. -/
def IsCoreWeightedQPOptimalOn (w : N → ℝ) (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (C₀ : Set (Finset N)) (p_lb : N → ℝ)
    (r : ℝ) (p_ref p : N → ℝ) : Prop :=
  IsWeightedNearestOnWinners w S_star (coreQPFeasibleOn B v S_star C₀ p_lb r) p_ref p

/-- Definitional equality for `IsCoreWeightedQPOptimalOn`. -/
theorem isCoreWeightedQPOptimalOn_def (w : N → ℝ) (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (C₀ : Set (Finset N)) (p_lb : N → ℝ)
    (r : ℝ) (p_ref p : N → ℝ) :
    IsCoreWeightedQPOptimalOn w B v S_star C₀ p_lb r p_ref p =
      IsWeightedNearestOnWinners w S_star (coreQPFeasibleOn B v S_star C₀ p_lb r) p_ref p := by
  rfl

/-- Feasibility projection from `IsCoreWeightedQPOptimalOn`. -/
theorem IsCoreWeightedQPOptimalOn.mem {w : N → ℝ} {B : N → Finset (Finset M)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M} {C₀ : Set (Finset N)} {p_lb : N → ℝ}
    {r : ℝ} {p_ref p : N → ℝ}
    (h : IsCoreWeightedQPOptimalOn w B v S_star C₀ p_lb r p_ref p) :
    p ∈ coreQPFeasibleOn B v S_star C₀ p_lb r := h.1

/-- Optimality projection from `IsCoreWeightedQPOptimalOn`. -/
theorem IsCoreWeightedQPOptimalOn.le {w : N → ℝ} {B : N → Finset (Finset M)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M} {C₀ : Set (Finset N)} {p_lb : N → ℝ}
    {r : ℝ} {p_ref p q : N → ℝ}
    (h : IsCoreWeightedQPOptimalOn w B v S_star C₀ p_lb r p_ref p)
    (hq : q ∈ coreQPFeasibleOn B v S_star C₀ p_lb r) :
    weightedSqDistOnWinners w S_star p p_ref ≤ weightedSqDistOnWinners w S_star q p_ref :=
  h.2 q hq

private lemma mem_coreLPFeasibleOn_of_eqOn {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C₀ : Set (Finset N)} {p_lb p q : N → ℝ}
    (hp : p ∈ coreLPFeasibleOn B v S_star C₀ p_lb)
    (heq : ∀ i ∈ winningBidders S_star, p i = q i) :
    q ∈ coreLPFeasibleOn B v S_star C₀ p_lb := by
  rw [mem_coreLPFeasibleOn_iff, mem_corePolytopeOn_iff] at hp ⊢
  refine ⟨⟨fun C hC ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
  · have hsum : ∑ i ∈ winningBidders S_star \ C, q i = ∑ i ∈ winningBidders S_star \ C, p i :=
      Finset.sum_congr rfl fun i hi ↦ (heq i (Finset.mem_sdiff.mp hi).1).symm
    rw [hsum]
    exact hp.1.1 C hC
  · rw [← heq i hi]
    exact hp.1.2 i hi
  · rw [← heq i hi]
    exact hp.2 i hi

omit [DecidableEq N] in
private lemma winnerRevenue_eq_of_eqOn {S_star : N → Finset M} {p q : N → ℝ}
    (heq : ∀ i ∈ winningBidders S_star, p i = q i) :
    winnerRevenue S_star p = winnerRevenue S_star q := by
  rw [winnerRevenue_def, winnerRevenue_def]
  exact Finset.sum_congr rfl fun i hi ↦ heq i hi

private lemma mem_coreQPFeasibleOn_of_eqOn {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C₀ : Set (Finset N)} {p_lb : N → ℝ} {r : ℝ} {p q : N → ℝ}
    (hp : p ∈ coreQPFeasibleOn B v S_star C₀ p_lb r)
    (heq : ∀ i ∈ winningBidders S_star, p i = q i) :
    q ∈ coreQPFeasibleOn B v S_star C₀ p_lb r :=
  ⟨mem_coreLPFeasibleOn_of_eqOn hp.1 heq, (winnerRevenue_eq_of_eqOn heq).symm.trans hp.2⟩

/-- Exact equivalence between solving the full `LP` (revenue minimization over `Finset.univ`) plus
`QP(r_opt)` and selecting a weighted nearest point on `minRevenueCoreAbove`. -/
theorem lp_and_qp_iff_isWeightedNearestOnWinners
    {w : N → ℝ} {B : N → Finset (Finset M)} {v : N → Finset M → ℝ} {S_star : N → Finset M}
    {p_lb p_ref p_lp p : N → ℝ}
    (hlp : IsCoreLPOptimalOn B v S_star (Finset.univ : Finset (Finset N)) p_lb p_lp) :
    IsCoreWeightedQPOptimalOn w B v S_star (Finset.univ : Finset (Finset N)) p_lb
        (winnerRevenue S_star p_lp) p_ref p ↔
      IsWeightedNearestOnWinners w S_star (minRevenueCoreAbove B v S_star p_lb) p_ref p := by
  have hlp' := isCoreLPOptimalOn_finsetUniv_iff.mp hlp
  have hset : coreQPFeasibleOn B v S_star (Finset.univ : Finset (Finset N)) p_lb
        (winnerRevenue S_star p_lp) =
      minRevenueCoreAbove B v S_star p_lb := by
    ext q
    rw [mem_coreQPFeasibleOn_iff, coreLPFeasibleOn_finsetUniv, minRevenueCoreAbove_def,
      mem_minRevenueAbove_iff]
    constructor
    · rintro ⟨hq, hrev⟩
      refine ⟨hq, fun r hr ↦ ?_⟩
      rw [hrev]
      exact hlp.2 r ((coreLPFeasibleOn_finsetUniv B v S_star p_lb).symm ▸ hr)
    · rintro ⟨hq, hmin⟩
      refine ⟨hq, le_antisymm (hmin p_lp ?_) ?_⟩
      · have h1 := hlp'; rw [minRevenueCoreAbove_def, mem_minRevenueAbove_iff] at h1; exact h1.1
      · exact hlp.2 q ((coreLPFeasibleOn_finsetUniv B v S_star p_lb).symm ▸ hq)
  rw [isCoreWeightedQPOptimalOn_def, hset]

/-- Compactness and attainment of the restricted revenue-minimization `LP` over any finite
coalition collection `C₀ : Finset (Finset N)`: whenever `coreLPFeasibleOn` is nonempty, an optimal
`LP` solution exists. -/
theorem exists_isCoreLPOptimalOn
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ} {S_star : N → Finset M}
    {C₀ : Finset (Finset N)} {p_lb : N → ℝ}
    (hne : (coreLPFeasibleOn B v S_star (C₀ : Set (Finset N)) p_lb).Nonempty) :
    ∃ p_lp : N → ℝ, IsCoreLPOptimalOn B v S_star C₀ p_lb p_lp ∧
      winnerRevenue S_star p_lp = coreLPOptValueOn B v S_star C₀ p_lb := by
  obtain ⟨p₀, hp₀⟩ := hne
  let S_box : Set (WinnerIdx S_star → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.Icc (p_lb i.1) (v i.1 (S_star i.1))
  let S_feas : Set (WinnerIdx S_star → ℝ) :=
    {x | extendFromWinners S_star p₀ x ∈ coreLPFeasibleOn B v S_star (C₀ : Set (Finset N)) p_lb}
  have hS_box_cpt : IsCompact S_box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_feas_sub : S_feas ⊆ S_box := by
    intro x hx i _
    have hmem := (mem_coreLPFeasibleOn_iff.mp hx).2 i.1 i.2
    exact Set.mem_Icc.mpr (by simpa only [extendFromWinners_of_mem _ _ i.2] using hmem)
  have hS_feas_eq : S_feas =
      (⋂ C ∈ C₀, {x : WinnerIdx S_star → ℝ |
        efficientWelfare B (restrictValuations C v) - coalitionWelfare C v S_star ≤
          ∑ i ∈ winningBidders S_star \ C, extendFromWinners S_star p₀ x i}) ∩
      (⋂ i : WinnerIdx S_star, {x : WinnerIdx S_star → ℝ | p_lb i.1 ≤ x i}) ∩
      (⋂ i : WinnerIdx S_star, {x : WinnerIdx S_star → ℝ | x i ≤ v i.1 (S_star i.1)}) := by
    ext x
    simp only [S_feas, Set.mem_ofPred_eq, mem_coreLPFeasibleOn_iff, mem_corePolytopeOn_iff,
      Finset.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
    constructor
    · rintro ⟨⟨hc, _⟩, hbox⟩
      refine ⟨⟨hc, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
      · simpa only [extendFromWinners_of_mem _ _ hi] using (hbox i hi).1
      · simpa only [extendFromWinners_of_mem _ _ hi] using (hbox i hi).2
    · rintro ⟨⟨hc, hlb⟩, hir⟩
      refine ⟨⟨hc, fun i hi ↦ sub_nonneg.mpr ?_⟩, fun i hi ↦ ?_⟩
      · simpa only [extendFromWinners_of_mem _ _ hi] using hir i hi
      · simp only [extendFromWinners_of_mem _ _ hi]
        exact ⟨hlb i hi, hir i hi⟩
  have hcont_ext : ∀ i : N, Continuous (fun x : WinnerIdx S_star → ℝ ↦
      extendFromWinners S_star p₀ x i) := fun i ↦ by
    by_cases hi : i ∈ winningBidders S_star
    · have heq : (fun x : WinnerIdx S_star → ℝ ↦ extendFromWinners S_star p₀ x i) =
          fun x ↦ x (⟨i, hi⟩ : WinnerIdx S_star) := by
        ext x; exact extendFromWinners_of_mem p₀ x hi
      rw [heq]; exact continuous_apply (⟨i, hi⟩ : WinnerIdx S_star)
    · have heq : (fun x : WinnerIdx S_star → ℝ ↦ extendFromWinners S_star p₀ x i) =
          fun _ ↦ p₀ i := by
        ext x; simp only [extendFromWinners, hi, ↓reduceDIte]
      rw [heq]; exact continuous_const
  have hS_feas_closed : IsClosed S_feas := by
    rw [hS_feas_eq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun C ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_finsetSum _ fun i _ ↦ hcont_ext i)
    · exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const
  have hS_feas_cpt : IsCompact S_feas := hS_box_cpt.of_isClosed_subset hS_feas_closed hS_feas_sub
  have hx₀ : restrictToWinners S_star p₀ ∈ S_feas := by
    refine mem_coreLPFeasibleOn_of_eqOn hp₀ fun i hi ↦ ?_
    rw [extendFromWinners_of_mem _ _ hi]
    rfl
  have hcont_rev : Continuous fun x : WinnerIdx S_star → ℝ ↦ ∑ i : WinnerIdx S_star, x i :=
    continuous_finsetSum _ fun i _ ↦ continuous_apply i
  obtain ⟨x_opt, hx_opt, hmin⟩ :=
    hS_feas_cpt.exists_isMinOn ⟨restrictToWinners S_star p₀, hx₀⟩ hcont_rev.continuousOn
  let p_lp : N → ℝ := extendFromWinners S_star p₀ x_opt
  have hrev_x : ∀ x : WinnerIdx S_star → ℝ,
      winnerRevenue S_star (extendFromWinners S_star p₀ x) = ∑ i : WinnerIdx S_star, x i := by
    intro x
    rw [winnerRevenue_def, ← Finset.sum_coe_sort (winningBidders S_star)]
    exact Finset.sum_congr rfl fun i _ ↦ extendFromWinners_of_mem p₀ x i.2
  have hopt_le : ∀ q ∈ coreLPFeasibleOn B v S_star C₀ p_lb,
      winnerRevenue S_star p_lp ≤ winnerRevenue S_star q := by
    intro q hq
    let xq := restrictToWinners S_star q
    have hxq : xq ∈ S_feas := mem_coreLPFeasibleOn_of_eqOn hq fun i hi ↦ by
      rw [extendFromWinners_of_mem _ _ hi]; rfl
    have hrev_q : winnerRevenue S_star q = ∑ i : WinnerIdx S_star, xq i := by
      rw [← hrev_x xq]
      exact winnerRevenue_eq_of_eqOn fun i hi ↦ by rw [extendFromWinners_of_mem _ _ hi]; rfl
    rw [hrev_q, show winnerRevenue S_star p_lp = ∑ i : WinnerIdx S_star, x_opt i from hrev_x x_opt]
    exact hmin hxq
  have hbdd : BddBelow (winnerRevenue S_star '' coreLPFeasibleOn B v S_star C₀ p_lb) := by
    refine ⟨winnerRevenue S_star p_lp, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hopt_le q hq
  have hval_eq : winnerRevenue S_star p_lp = coreLPOptValueOn B v S_star C₀ p_lb := by
    refine le_antisymm ?_ (csInf_le hbdd ⟨p_lp, hx_opt, rfl⟩)
    refine le_csInf ⟨winnerRevenue S_star p_lp, p_lp, hx_opt, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hopt_le q hq
  exact ⟨p_lp, ⟨hx_opt, hopt_le⟩, hval_eq⟩

/-- Default feasibility of `coreLPFeasibleOn` whenever `p_lb i ≤ v i (S_star i)` for all winners
$i \in W$, $v \ge 0$, $\emptyset \in B_j$, and $\vec{S}^* \in \Gamma(B)$ is efficient (witnessed by
the full-surplus price vector $p_i = v_i(S_i^*)$). -/
theorem valuation_mem_coreLPFeasibleOn
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star)
    (C₀ : Set (Finset N)) {p_lb : N → ℝ}
    (hlb : ∀ i ∈ winningBidders S_star, p_lb i ≤ v i (S_star i)) :
    (fun i ↦ v i (S_star i)) ∈ coreLPFeasibleOn B v S_star C₀ p_lb := by
  have hcore := mem_corePolytope_iff.mp (valuation_mem_corePolytope h0 hv hS)
  rw [mem_coreLPFeasibleOn_iff, mem_corePolytopeOn_iff]
  exact ⟨⟨fun C _ ↦ hcore.1 C, hcore.2⟩, fun i hi ↦ ⟨hlb i hi, le_rfl⟩⟩

/-! #### Canonical `Optimization.QuadraticProgram` embedding for `QP(r)` -/

/-- Hessian matrix $H = \mathrm{diag}(2 w_i)_{i \in W}$ of the weighted quadratic program `QP(r)`
on `WinnerIdx S_star`. -/
def coreQPHessian (w : N → ℝ) (S_star : N → Finset M) :
    Matrix (WinnerIdx S_star) (WinnerIdx S_star) ℝ :=
  Matrix.diagonal fun i ↦ 2 * w i.1

/-- Gradient vector $g_i = -2 w_i p_i^{\mathrm{ref}}$ of the weighted quadratic program `QP(r)` on
`WinnerIdx S_star`. -/
def coreQPGrad (w : N → ℝ) (S_star : N → Finset M) (p_ref : N → ℝ) :
    WinnerIdx S_star → ℝ :=
  fun i ↦ -(2 * w i.1 * p_ref i.1)

/-- Constraint index type for `QP(r)` over a finite coalition subset `C₀ : Finset (Finset N)`:
- `C ∈ C₀` (coalitional core inequalities),
- `i ∈ W` (lower bounds $p_i \ge p_i^{\mathrm{lb}}$),
- `i ∈ W` (individual rationality upper bounds $p_i \le v_i(S_i^*)$),
- two `Unit` rows encoding the equality $\sum_{i \in W} p_i = r$ as $\le r$ and $\ge r$. -/
abbrev CoreQPConstraintIdx (S_star : N → Finset M) (C₀ : Finset (Finset N)) :=
  {C : Finset N // C ∈ C₀} ⊕ WinnerIdx S_star ⊕ WinnerIdx S_star ⊕ Unit ⊕ Unit

/-- Linear inequality constraint matrix $A$ of `QP(r)` in `Optimization.IsQPFeasible` form
$A x \le b$. -/
def coreQPMatrix (S_star : N → Finset M) (C₀ : Finset (Finset N)) :
    Matrix (CoreQPConstraintIdx S_star C₀) (WinnerIdx S_star) ℝ :=
  Matrix.of fun r j ↦
    match r with
    | .inl ⟨C, _⟩ => if j.1 ∉ C then -1 else 0
    | .inr (.inl i) => if i = j then -1 else 0
    | .inr (.inr (.inl i)) => if i = j then 1 else 0
    | .inr (.inr (.inr (.inl ()))) => 1
    | .inr (.inr (.inr (.inr ()))) => -1

/-- Right-hand side vector $b$ of `QP(r)` in `Optimization.IsQPFeasible` form $A x \le b$. -/
noncomputable def coreQPRHS (B : N → Finset (Finset M)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C₀ : Finset (Finset N)) (p_lb : N → ℝ) (r : ℝ) :
    CoreQPConstraintIdx S_star C₀ → ℝ
  | .inl ⟨C, _⟩ => -(efficientWelfare B (restrictValuations C v) - coalitionWelfare C v S_star)
  | .inr (.inl i) => -p_lb i.1
  | .inr (.inr (.inl i)) => v i.1 (S_star i.1)
  | .inr (.inr (.inr (.inl ()))) => r
  | .inr (.inr (.inr (.inr ()))) => -r

/-- Strict positive definiteness of `coreQPHessian w S_star` whenever $w_i > 0$ for all winners
$i \in W$. -/
theorem coreQPHessian_posDef {w : N → ℝ} {S_star : N → Finset M}
    (hw : ∀ i ∈ winningBidders S_star, 0 < w i) :
    (coreQPHessian w S_star).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [coreQPHessian]
    · simp [coreQPHessian, hij, Ne.symm hij]
  · have hquad : star x ⬝ᵥ (coreQPHessian w S_star *ᵥ x) =
        ∑ i : WinnerIdx S_star, 2 * w i.1 * (x i) ^ 2 := by
      simp only [coreQPHessian, star_trivial, dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (mul_nonneg (by norm_num) (hw i.1 i.2).le) (sq_nonneg _)
    · exact mul_pos (mul_pos (by norm_num) (hw i₀.1 i₀.2)) (sq_pos_of_ne_zero hi₀)

/-- Exact expansion of `Optimization.qpObj (coreQPHessian w S_star) (coreQPGrad w S_star p_ref) x`
in terms of `weightedSqDistOnWinners`. -/
theorem qpObj_coreQP_eq (w : N → ℝ) (S_star : N → Finset M) (p_ref : N → ℝ)
    (x : WinnerIdx S_star → ℝ) :
    Optimization.qpObj (coreQPHessian w S_star) (coreQPGrad w S_star p_ref) x =
      weightedSqDistOnWinners w S_star (extendFromWinners S_star 0 x) p_ref -
        ∑ i : WinnerIdx S_star, w i.1 * (p_ref i.1) ^ 2 := by
  rw [Optimization.qpObj_def, weightedSqDistOnWinners_def,
    ← Finset.sum_coe_sort (winningBidders S_star)]
  have h1 : coreQPGrad w S_star p_ref ⬝ᵥ x =
      ∑ i : WinnerIdx S_star, -(2 * w i.1 * p_ref i.1 * x i) := by
    simp only [dotProduct, coreQPGrad]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (1 / 2 : ℝ) * (x ⬝ᵥ (coreQPHessian w S_star *ᵥ x)) =
      ∑ i : WinnerIdx S_star, w i.1 * (x i) ^ 2 := by
    simp only [dotProduct, coreQPHessian, Matrix.mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [extendFromWinners_of_mem 0 x i.2]
  ring

private lemma coreQPMatrix_mulVec_apply {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C₀ : Finset (Finset N)} {p_lb : N → ℝ} {r : ℝ}
    (x : WinnerIdx S_star → ℝ) :
    (∀ C, ∀ hC : C ∈ C₀,
      ((coreQPMatrix S_star C₀ *ᵥ x) (.inl ⟨C, hC⟩) ≤
        coreQPRHS B v S_star C₀ p_lb r (.inl ⟨C, hC⟩)) ↔
      efficientWelfare B (restrictValuations C v) - coalitionWelfare C v S_star ≤
        ∑ i ∈ winningBidders S_star \ C, extendFromWinners S_star 0 x i) ∧
    (∀ i : WinnerIdx S_star,
      ((coreQPMatrix S_star C₀ *ᵥ x) (.inr (.inl i)) ≤
        coreQPRHS B v S_star C₀ p_lb r (.inr (.inl i))) ↔ p_lb i.1 ≤ x i) ∧
    (∀ i : WinnerIdx S_star,
      ((coreQPMatrix S_star C₀ *ᵥ x) (.inr (.inr (.inl i))) ≤
        coreQPRHS B v S_star C₀ p_lb r (.inr (.inr (.inl i)))) ↔ x i ≤ v i.1 (S_star i.1)) ∧
    (((coreQPMatrix S_star C₀ *ᵥ x) (.inr (.inr (.inr (.inl ())))) ≤
        coreQPRHS B v S_star C₀ p_lb r (.inr (.inr (.inr (.inl ()))))) ↔
      ∑ i : WinnerIdx S_star, x i ≤ r) ∧
    (((coreQPMatrix S_star C₀ *ᵥ x) (.inr (.inr (.inr (.inr ())))) ≤
        coreQPRHS B v S_star C₀ p_lb r (.inr (.inr (.inr (.inr ()))))) ↔
      r ≤ ∑ i : WinnerIdx S_star, x i) := by
  refine ⟨fun C hC ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · have hrow : (coreQPMatrix S_star C₀ *ᵥ x) (.inl ⟨C, hC⟩) =
        -(∑ i ∈ winningBidders S_star \ C, extendFromWinners S_star 0 x i) := by
      simp only [Matrix.mulVec, dotProduct, coreQPMatrix, Matrix.of_apply]
      have hfilt : ∑ i ∈ winningBidders S_star \ C, extendFromWinners S_star 0 x i =
          ∑ i ∈ (winningBidders S_star).filter (· ∉ C), extendFromWinners S_star 0 x i := by
        congr 1; ext j; simp only [Finset.mem_sdiff, Finset.mem_filter]
      rw [hfilt, Finset.sum_filter, ← Finset.sum_coe_sort (winningBidders S_star),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjC
      · ring
      · rw [extendFromWinners_of_mem 0 x j.2]; ring
    rw [hrow]
    dsimp only [coreQPRHS]
    exact neg_le_neg_iff
  · have hrow : (coreQPMatrix S_star C₀ *ᵥ x) (.inr (.inl i)) = -x i := by
      simp only [Matrix.mulVec, dotProduct, coreQPMatrix, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, neg_mul, one_mul]
      · intro j _ hji
        simp only [hji.symm, ↓reduceIte, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    rw [hrow]
    dsimp only [coreQPRHS]
    exact neg_le_neg_iff
  · have hrow : (coreQPMatrix S_star C₀ *ᵥ x) (.inr (.inr (.inl i))) = x i := by
      simp only [Matrix.mulVec, dotProduct, coreQPMatrix, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul]
      · intro j _ hji
        simp only [hji.symm, ↓reduceIte, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    rw [hrow]
    rfl
  · have hrow : (coreQPMatrix S_star C₀ *ᵥ x) (.inr (.inr (.inr (.inl ())))) =
        ∑ i : WinnerIdx S_star, x i := by
      simp only [Matrix.mulVec, dotProduct, coreQPMatrix, Matrix.of_apply, one_mul]
    rw [hrow]
    rfl
  · have hrow : (coreQPMatrix S_star C₀ *ᵥ x) (.inr (.inr (.inr (.inr ())))) =
        -(∑ i : WinnerIdx S_star, x i) := by
      simp only [Matrix.mulVec, dotProduct, coreQPMatrix, Matrix.of_apply, neg_mul, one_mul,
        Finset.sum_neg_distrib]
    rw [hrow]
    dsimp only [coreQPRHS]
    exact neg_le_neg_iff

/-- Exact feasibility equivalence between canonical `Optimization.IsQPFeasible` and
`coreQPFeasibleOn`. -/
theorem isQPFeasible_coreQP_iff {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C₀ : Finset (Finset N)} {p_lb : N → ℝ} {r : ℝ} {p : N → ℝ} :
    Optimization.IsQPFeasible (coreQPMatrix S_star C₀) (coreQPRHS B v S_star C₀ p_lb r)
        (restrictToWinners S_star p) ↔
      p ∈ coreQPFeasibleOn B v S_star C₀ p_lb r := by
  let x := restrictToWinners S_star p
  have heq : ∀ i ∈ winningBidders S_star, extendFromWinners S_star 0 x i = p i := fun i hi ↦ by
    rw [extendFromWinners_of_mem 0 x hi]; rfl
  have hmul := coreQPMatrix_mulVec_apply (B := B) (v := v) (C₀ := C₀) (p_lb := p_lb) (r := r) x
  rw [Optimization.isQPFeasible_iff, mem_coreQPFeasibleOn_iff, mem_coreLPFeasibleOn_iff,
    mem_corePolytopeOn_iff]
  constructor
  · intro h
    refine ⟨⟨⟨fun C hC ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩, ?_⟩
    · have hc := (hmul.1 C hC).mp (h (.inl ⟨C, hC⟩))
      have hsum : ∑ i ∈ winningBidders S_star \ C, p i =
          ∑ i ∈ winningBidders S_star \ C, extendFromWinners S_star 0 x i :=
        Finset.sum_congr rfl fun i hi ↦ (heq i (Finset.mem_sdiff.mp hi).1).symm
      rwa [hsum]
    · have hir := (hmul.2.2.1 ⟨i, hi⟩).mp (h (.inr (.inr (.inl ⟨i, hi⟩))))
      exact sub_nonneg.mpr hir
    · exact ⟨(hmul.2.1 ⟨i, hi⟩).mp (h (.inr (.inl ⟨i, hi⟩))),
        (hmul.2.2.1 ⟨i, hi⟩).mp (h (.inr (.inr (.inl ⟨i, hi⟩))))⟩
    · have hle := hmul.2.2.2.1.mp (h (.inr (.inr (.inr (.inl ())))))
      have hge := hmul.2.2.2.2.mp (h (.inr (.inr (.inr (.inr ())))))
      rw [winnerRevenue_def, ← Finset.sum_coe_sort (winningBidders S_star)]
      exact le_antisymm hle hge
  · rintro ⟨⟨⟨hc, _⟩, hbox⟩, hrev⟩ idx
    rcases idx with ⟨C, hC⟩ | i | i | u | u
    · refine (hmul.1 C hC).mpr ?_
      have hsum : ∑ i ∈ winningBidders S_star \ C, extendFromWinners S_star 0 x i =
          ∑ i ∈ winningBidders S_star \ C, p i :=
        Finset.sum_congr rfl fun i hi ↦ heq i (Finset.mem_sdiff.mp hi).1
      rw [hsum]
      exact hc C hC
    · exact (hmul.2.1 i).mpr (hbox i.1 i.2).1
    · exact (hmul.2.2.1 i).mpr (hbox i.1 i.2).2
    · cases u
      refine hmul.2.2.2.1.mpr ?_
      change ∑ i : WinnerIdx S_star, p i.1 ≤ r
      rw [Finset.sum_coe_sort (winningBidders S_star), ← winnerRevenue_def]
      exact le_of_eq hrev
    · cases u
      refine hmul.2.2.2.2.mpr ?_
      change r ≤ ∑ i : WinnerIdx S_star, p i.1
      rw [Finset.sum_coe_sort (winningBidders S_star), ← winnerRevenue_def]
      exact le_of_eq hrev.symm

/-- Exact optimality equivalence between canonical `Optimization.IsQPPrimalOpt` and
`IsCoreWeightedQPOptimalOn`. -/
theorem isCoreWeightedQPOptimalOn_iff_isQPPrimalOpt
    {w : N → ℝ} {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C₀ : Finset (Finset N)} {p_lb : N → ℝ}
    {r : ℝ} {p_ref p : N → ℝ} :
    IsCoreWeightedQPOptimalOn w B v S_star C₀ p_lb r p_ref p ↔
      Optimization.IsQPPrimalOpt (coreQPHessian w S_star) (coreQPGrad w S_star p_ref)
        (coreQPMatrix S_star C₀) (coreQPRHS B v S_star C₀ p_lb r)
        (restrictToWinners S_star p) := by
  have heq_p : ∀ i ∈ winningBidders S_star,
      extendFromWinners S_star 0 (restrictToWinners S_star p) i = p i := fun i hi ↦ by
    rw [extendFromWinners_of_mem 0 _ hi]; rfl
  rw [isCoreWeightedQPOptimalOn_def, isWeightedNearestOnWinners_iff, Optimization.isQPPrimalOpt_iff,
    isQPFeasible_coreQP_iff]
  constructor
  · rintro ⟨hp, hopt⟩
    refine ⟨hp, fun y hy ↦ ?_⟩
    let q := extendFromWinners S_star 0 y
    have hy_eq : restrictToWinners S_star q = y := restrictToWinners_extendFromWinners 0 y
    have hq : q ∈ coreQPFeasibleOn B v S_star C₀ p_lb r :=
      isQPFeasible_coreQP_iff.mp (hy_eq.symm ▸ hy)
    rw [qpObj_coreQP_eq, qpObj_coreQP_eq,
      weightedSqDistOnWinners_eq_of_eqOn heq_p]
    exact sub_le_sub_right (hopt q hq) _
  · rintro ⟨hp, hopt⟩
    refine ⟨hp, fun q hq ↦ ?_⟩
    have hopt_q := hopt (restrictToWinners S_star q) (isQPFeasible_coreQP_iff.mpr hq)
    have heq_q : ∀ i ∈ winningBidders S_star,
        extendFromWinners S_star 0 (restrictToWinners S_star q) i = q i := fun i hi ↦ by
      rw [extendFromWinners_of_mem 0 _ hi]; rfl
    rw [qpObj_coreQP_eq, qpObj_coreQP_eq,
      weightedSqDistOnWinners_eq_of_eqOn heq_p,
      weightedSqDistOnWinners_eq_of_eqOn heq_q] at hopt_q
    linarith

/-- Existence and uniqueness on winning bidders for `IsCoreWeightedQPOptimalOn` over any
`C₀ : Finset (Finset N)` and revenue target `r`, derived via
`Optimization.existsUnique_isQPPrimalOpt_of_posDef`. -/
theorem existsUnique_on_winningBidders_isCoreWeightedQPOptimalOn
    {w : N → ℝ} {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C₀ : Finset (Finset N)} {p_lb : N → ℝ} {r : ℝ} (p_ref : N → ℝ)
    (hw : ∀ i ∈ winningBidders S_star, 0 < w i)
    (hne : (coreQPFeasibleOn B v S_star C₀ p_lb r).Nonempty) :
    (∃ p : N → ℝ, IsCoreWeightedQPOptimalOn w B v S_star C₀ p_lb r p_ref p) ∧
    ∀ p q : N → ℝ,
      IsCoreWeightedQPOptimalOn w B v S_star C₀ p_lb r p_ref p →
      IsCoreWeightedQPOptimalOn w B v S_star C₀ p_lb r p_ref q →
      ∀ i ∈ winningBidders S_star, p i = q i := by
  obtain ⟨p₀, hp₀⟩ := hne
  have hfeas : ∃ x₀ : WinnerIdx S_star → ℝ,
      Optimization.IsQPFeasible (coreQPMatrix S_star C₀) (coreQPRHS B v S_star C₀ p_lb r) x₀ :=
    ⟨restrictToWinners S_star p₀, isQPFeasible_coreQP_iff.mpr hp₀⟩
  obtain ⟨x_opt, hx_opt, hx_uniq⟩ :=
    Optimization.existsUnique_isQPPrimalOpt_of_posDef (coreQPHessian_posDef hw)
      (coreQPGrad w S_star p_ref) (coreQPMatrix S_star C₀)
      (coreQPRHS B v S_star C₀ p_lb r) hfeas
  let p_opt := extendFromWinners S_star 0 x_opt
  have hp_opt : IsCoreWeightedQPOptimalOn w B v S_star C₀ p_lb r p_ref p_opt := by
    rw [isCoreWeightedQPOptimalOn_iff_isQPPrimalOpt, restrictToWinners_extendFromWinners]
    exact hx_opt
  refine ⟨⟨p_opt, hp_opt⟩, fun p q hp hq i hi ↦ ?_⟩
  have hxp := isCoreWeightedQPOptimalOn_iff_isQPPrimalOpt.mp hp
  have hxq := isCoreWeightedQPOptimalOn_iff_isQPPrimalOpt.mp hq
  have hp_eq := hx_uniq (restrictToWinners S_star p) hxp
  have hq_eq := hx_uniq (restrictToWinners S_star q) hxq
  have hcongr := congr_fun (hp_eq.trans hq_eq.symm) ⟨i, hi⟩
  simpa only [restrictToWinners] using hcongr

/-- Existence and winner-uniqueness for any weighted squared Euclidean rule on
`minRevenueCoreAbove B v S_star p_lb`, proved via `exists_isCoreLPOptimalOn` + `QP(r*)`. -/
theorem existsUnique_on_winningBidders_isWeightedNearestOnWinners_minRevenueCoreAbove
    {w : N → ℝ} {B : N → Finset (Finset M)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {p_lb : N → ℝ} (p_ref : N → ℝ)
    (hw : ∀ i ∈ winningBidders S_star, 0 < w i)
    (hne : (irRegionAbove v S_star (corePolytope B v S_star) p_lb).Nonempty) :
    (∃ p : N → ℝ,
      IsWeightedNearestOnWinners w S_star (minRevenueCoreAbove B v S_star p_lb) p_ref p) ∧
    ∀ p q : N → ℝ,
      IsWeightedNearestOnWinners w S_star (minRevenueCoreAbove B v S_star p_lb) p_ref p →
      IsWeightedNearestOnWinners w S_star (minRevenueCoreAbove B v S_star p_lb) p_ref q →
      ∀ i ∈ winningBidders S_star, p i = q i := by
  have hne' : (coreLPFeasibleOn B v S_star ((Finset.univ : Finset (Finset N)) : Set (Finset N))
      p_lb).Nonempty := by
    rwa [Finset.coe_univ, coreLPFeasibleOn_def, corePolytopeOn_univ]
  obtain ⟨p_lp, hlp, _⟩ := exists_isCoreLPOptimalOn hne'
  have hne_qp : (coreQPFeasibleOn B v S_star (Finset.univ : Finset (Finset N)) p_lb
      (winnerRevenue S_star p_lp)).Nonempty :=
    ⟨p_lp, hlp.1, rfl⟩
  obtain ⟨⟨p_qp, hp_qp⟩, _⟩ :=
    existsUnique_on_winningBidders_isCoreWeightedQPOptimalOn p_ref hw hne_qp
  have hp_mrc := (lp_and_qp_iff_isWeightedNearestOnWinners hlp).mp hp_qp
  exact ⟨⟨p_qp, hp_mrc⟩, fun p q hp hq ↦
    eqOn_winningBidders_of_isWeightedNearestOnWinners_of_convex hw
      (convex_minRevenueCoreAbove B v S_star p_lb) hp hq⟩

/-- Existence and uniqueness on winning bidders for `isWeightedNearestOnWinners_mrc` under
standard WT IR bounds `wtPayment ≤ v(S*)`. -/
theorem existsUnique_on_winningBidders_isWeightedNearestOnWinners_mrc
    {w : N → ℝ} {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star)
    (p_ref : N → ℝ)
    (hw : ∀ i ∈ winningBidders S_star, 0 < w i)
    (hir : ∀ i ∈ winningBidders S_star, wtPayment B Θ v S_star i ≤ v i (S_star i)) :
    (∃ p : N → ℝ, isWeightedNearestOnWinners_mrc w B Θ v S_star p_ref p) ∧
    ∀ p q : N → ℝ,
      isWeightedNearestOnWinners_mrc w B Θ v S_star p_ref p →
      isWeightedNearestOnWinners_mrc w B Θ v S_star p_ref q →
      ∀ i ∈ winningBidders S_star, p i = q i :=
  existsUnique_on_winningBidders_isWeightedNearestOnWinners_minRevenueCoreAbove p_ref hw
    ⟨fun i ↦ v i (S_star i),
      mem_irRegionAbove_iff.mpr
        ⟨valuation_mem_corePolytope h0 hv hS, fun i hi ↦ ⟨hir i hi, le_rfl⟩⟩⟩

/-- Existence and uniqueness on winning bidders for `isWTNearest`. -/
theorem existsUnique_on_winningBidders_isWTNearest
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star)
    (hir : ∀ i ∈ winningBidders S_star, wtPayment B Θ v S_star i ≤ v i (S_star i)) :
    (∃ p : N → ℝ, isWTNearest B Θ v S_star p) ∧
    ∀ p q : N → ℝ, isWTNearest B Θ v S_star p → isWTNearest B Θ v S_star q →
      ∀ i ∈ winningBidders S_star, p i = q i :=
  existsUnique_on_winningBidders_isWeightedNearestOnWinners_mrc h0 hv hS
    (wtPayment B Θ v S_star) (fun _ _ ↦ zero_lt_one) hir

/-- Existence and uniqueness on winning bidders for `isZeroNearest`. -/
theorem existsUnique_on_winningBidders_isZeroNearest
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star)
    (hir : ∀ i ∈ winningBidders S_star, wtPayment B Θ v S_star i ≤ v i (S_star i)) :
    (∃ p : N → ℝ, isZeroNearest B Θ v S_star p) ∧
    ∀ p q : N → ℝ, isZeroNearest B Θ v S_star p → isZeroNearest B Θ v S_star q →
      ∀ i ∈ winningBidders S_star, p i = q i :=
  existsUnique_on_winningBidders_isWeightedNearestOnWinners_mrc h0 hv hS 0
    (fun _ _ ↦ zero_lt_one) hir

/-- Existence and uniqueness on winning bidders for `isVCGNearest`. -/
theorem existsUnique_on_winningBidders_isVCGNearest
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star)
    (hir : ∀ i ∈ winningBidders S_star, wtPayment B Θ v S_star i ≤ v i (S_star i)) :
    (∃ p : N → ℝ, isVCGNearest B Θ v S_star p) ∧
    ∀ p q : N → ℝ, isVCGNearest B Θ v S_star p → isVCGNearest B Θ v S_star q →
      ∀ i ∈ winningBidders S_star, p i = q i :=
  existsUnique_on_winningBidders_isWeightedNearestOnWinners_mrc h0 hv hS
    (vcgPayment B v S_star) (fun _ _ ↦ zero_lt_one) hir

/-- Existence and uniqueness on winning bidders for `isVanillaVCGNearest`. -/
theorem existsUnique_on_winningBidders_isVanillaVCGNearest
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star) :
    (∃ p : N → ℝ, isVanillaVCGNearest B v S_star p) ∧
    ∀ p q : N → ℝ, isVanillaVCGNearest B v S_star p → isVanillaVCGNearest B v S_star q →
      ∀ i ∈ winningBidders S_star, p i = q i := by
  simp_rw [isVanillaVCGNearest_def, isNearestOnWinners_def, minRevenueCore_def]
  exact existsUnique_on_winningBidders_isWeightedNearestOnWinners_minRevenueCoreAbove
    (vcgPayment B v S_star) (fun _ _ ↦ zero_lt_one)
    ⟨fun i ↦ v i (S_star i),
      mem_irRegionAbove_iff.mpr
        ⟨valuation_mem_corePolytope h0 hv hS,
          fun i _ ↦ ⟨vcgPayment_le_valuation h0 hv hS i, le_rfl⟩⟩⟩

/-- Existence and uniqueness on winning bidders for `isVanillaZeroNearest`. -/
theorem existsUnique_on_winningBidders_isVanillaZeroNearest
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star) :
    (∃ p : N → ℝ, isVanillaZeroNearest B v S_star p) ∧
    ∀ p q : N → ℝ, isVanillaZeroNearest B v S_star p → isVanillaZeroNearest B v S_star q →
      ∀ i ∈ winningBidders S_star, p i = q i := by
  simp_rw [isVanillaZeroNearest_def, isNearestOnWinners_def, minRevenueCore_def]
  exact existsUnique_on_winningBidders_isWeightedNearestOnWinners_minRevenueCoreAbove
    0 (fun _ _ ↦ zero_lt_one)
    ⟨fun i ↦ v i (S_star i),
      mem_irRegionAbove_iff.mpr
        ⟨valuation_mem_corePolytope h0 hv hS,
          fun i _ ↦ ⟨vcgPayment_le_valuation h0 hv hS i, le_rfl⟩⟩⟩

/-- Necessity of the revenue-minimization `LP` (`‖p‖₁ = r*` in `QP(r)`, `arxiv.tex`, line 391):
if the reference point $\vec{p}^{\mathrm{ref}} \in \mathsf{Core}(\vec{v}) \cap \{\vec{p} \ge
\vec{p}^{\mathrm{lb}}\}$ strictly exceeds the minimum revenue in `minRevenueCoreAbove`, then
minimizing $\|\vec{p} - \vec{p}^{\mathrm{ref}}\|_2^2$ over `irRegionAbove (corePolytope) p_lb`
without the `LP` revenue constraint selects $\vec{p}^{\mathrm{ref}}$ itself at distance $0$, which
lies strictly outside `minRevenueCoreAbove`. -/
theorem exists_closer_outside_minRevenueCoreAbove
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ} {S_star : N → Finset M}
    {p_lb p_ref : N → ℝ}
    (hp_ref : p_ref ∈ irRegionAbove v S_star (corePolytope B v S_star) p_lb)
    (hstrict : ∃ p_min ∈ irRegionAbove v S_star (corePolytope B v S_star) p_lb,
      winnerRevenue S_star p_min < winnerRevenue S_star p_ref) :
    IsNearestOnWinners S_star (irRegionAbove v S_star (corePolytope B v S_star) p_lb)
        p_ref p_ref ∧
      p_ref ∉ minRevenueCoreAbove B v S_star p_lb ∧
      ∀ p_mrc ∈ minRevenueCoreAbove B v S_star p_lb,
        sqDistOnWinners S_star p_ref p_ref ≤ sqDistOnWinners S_star p_mrc p_ref ∧
        winnerRevenue S_star p_mrc < winnerRevenue S_star p_ref := by
  have hzero : sqDistOnWinners S_star p_ref p_ref = 0 := by
    rw [sqDistOnWinners_eq_sum_sq]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp
  have hnear : IsNearestOnWinners S_star
      (irRegionAbove v S_star (corePolytope B v S_star) p_lb) p_ref p_ref := by
    rw [isNearestOnWinners_iff]
    refine ⟨hp_ref, fun q _ ↦ ?_⟩
    rw [hzero, sqDistOnWinners_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨p_min, hp_min, hlt⟩ := hstrict
  have hnot_mrc : p_ref ∉ minRevenueCoreAbove B v S_star p_lb := by
    rw [minRevenueCoreAbove_def, mem_minRevenueAbove_iff]
    intro ⟨_, hmin⟩
    exact not_le_of_gt hlt (hmin p_min hp_min)
  refine ⟨hnear, hnot_mrc, fun p_mrc hp_mrc ↦ ⟨hnear.le ?_, ?_⟩⟩
  · rw [minRevenueCoreAbove_def, mem_minRevenueAbove_iff] at hp_mrc
    exact hp_mrc.1
  · rw [minRevenueCoreAbove_def, mem_minRevenueAbove_iff] at hp_mrc
    exact (hp_mrc.2 p_min hp_min).trans_lt hlt

end LPAndQPBridge

end Papers.arxiv_2505_13680
