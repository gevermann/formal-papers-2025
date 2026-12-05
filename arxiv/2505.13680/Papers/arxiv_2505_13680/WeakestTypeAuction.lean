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

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.QuasilinearVCG
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2505_13680.AuctionModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Type Spaces, Incentive Compatibility, VCG, and Weakest-Type VCG Auctions

This module formalizes the type-space and auction-mechanism layer of Section 2 (lines 98–111) of
Siddharth Prasad, Maria-Florina Balcan, and Tuomas Sandholm, *"Weakest Bidder Types and New
Core-Selecting Combinatorial Auctions"* (`arXiv:2505.13680v1`), and bridges combinatorial
bundle auctions directly to `MechanismDesign` (`PaperLib.Optimization.GameTheory.QuasilinearVCG`)
and `GameTheory` (`PaperLib.Optimization.GameTheory.Basic`):

1. **Joint and projected type spaces**: `projectedTypeSpace`
   ($\Theta_i(\vec{v}_{-i}) = \{\hat{v}_i : (\hat{v}_i, \vec{v}_{-i}) \in \bTheta\}$), convexity
   and closedness inheritance, and the unrestricted type space `unrestrictedTypeSpace`
   ($\bigtimes_{i \in N} \mathbb{R}_{\ge 0}^{2^M}$).
2. **Incentive compatibility and individual rationality**: `reportingUtility`,
   `IsIncentiveCompatible` and `IsIncentiveCompatibleOn` (bridged to `GameTheory.IsBestResponse`
   and `GameTheory.IsBestResponseOn`), and `IsIndividuallyRationalOn`.
3. **Groves, VCG, and Weakest-Type VCG (WT) auctions**: `grovesPayment`, `vcgPayment`, `wtPivot`,
   and `wtPayment` (Equation `(1)` / `\label{eq:wcvcg_payment}`), including IC, IR,
   $p^{\mathrm{VCG}} \le p^{\mathrm{WT}}$, collapse to VCG on unrestricted type spaces, and full
   surplus extraction on singleton type spaces.
4. **Canonical `MechanismDesign` outcome-space bridge**: lifts bundle valuations to outcome
   valuations `bundleOutcomeVal` and `profileOutcomeVal` over `{S // S ∈ feasibleAllocations B}`,
   identifying `vcgPayment` with `MechanismDesign.clarkePayment` and transferring
   `MaximizesWelfare`, `IsDSIC`, and `IsExPostIROn`.

## Main declarations

- `Papers.arxiv_2505_13680.projectedTypeSpace`,
  `Papers.arxiv_2505_13680.unrestrictedTypeSpace`,
  `Papers.arxiv_2505_13680.reportingUtility`,
  `Papers.arxiv_2505_13680.IsIncentiveCompatible`,
  `Papers.arxiv_2505_13680.IsIncentiveCompatibleOn`,
  `Papers.arxiv_2505_13680.IsIndividuallyRationalOn`.
- `Papers.arxiv_2505_13680.grovesPayment`,
  `Papers.arxiv_2505_13680.isIncentiveCompatible_grovesPayment`,
  `Papers.arxiv_2505_13680.vcgPayment`,
  `Papers.arxiv_2505_13680.wtPivot`,
  `Papers.arxiv_2505_13680.wtPayment`,
  `Papers.arxiv_2505_13680.isIncentiveCompatible_wtPayment`,
  `Papers.arxiv_2505_13680.isIndividuallyRationalOn_wtPayment`,
  `Papers.arxiv_2505_13680.vcgPayment_le_wtPayment`,
  `Papers.arxiv_2505_13680.wtPayment_unrestrictedTypeSpace`,
  `Papers.arxiv_2505_13680.wtPayment_singleton`.
- `Papers.arxiv_2505_13680.bundleOutcomeVal`,
  `Papers.arxiv_2505_13680.profileOutcomeVal`,
  `Papers.arxiv_2505_13680.clarkePayment_profileOutcomeVal_eq_vcgPayment`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 2,
lines 98–111):
- Type spaces and desiderata (lines 98–100): `projectedTypeSpace`, `unrestrictedTypeSpace`,
  `reportingUtility`, `IsIncentiveCompatible`, `IsIncentiveCompatibleOn`,
  `IsIndividuallyRationalOn`.
- VCG auction (line 106): `grovesPayment`, `isIncentiveCompatible_grovesPayment`, `vcgPayment`,
  `isIncentiveCompatible_vcgPayment`, `isIndividuallyRationalOn_vcgPayment`,
  `clarkePayment_profileOutcomeVal_eq_vcgPayment`.
- Weakest-Type VCG (WT) auction and `\label{eq:wcvcg_payment}` (lines 108–110): `wtPivot`,
  `wtPayment`, `isIncentiveCompatible_wtPayment`, `isIndividuallyRationalOn_wtPayment`,
  `vcgPayment_le_wtPayment`, `wtPayment_unrestrictedTypeSpace`, `wtPayment_singleton`,
  `sum_wtPayment_singleton_eq_efficientWelfare`.

## Formalization Notes

None in Section 2 (lines 98–111).
-/

public section

namespace Papers.arxiv_2505_13680

open Function

/-! ### 1. Type spaces, incentive compatibility, and individual rationality -/

section TypeSpacesAndDesiderata

variable {N M : Type*}

/-- The projected type space $\Theta_i(\vec{v}_{-i}) = \{\hat{v}_i : (\hat{v}_i, \vec{v}_{-i}) \in
\bTheta\}$ of bidder $i$ given the other bidders' valuations $\vec{v}_{-i}$. -/
def projectedTypeSpace [DecidableEq N] (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (i : N) : Set (Finset M → ℝ) :=
  {v_i | Function.update v i v_i ∈ Θ}

/-- Definitional equality for `projectedTypeSpace`. -/
theorem projectedTypeSpace_def [DecidableEq N] (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (i : N) :
    projectedTypeSpace Θ v i = {v_i | Function.update v i v_i ∈ Θ} := by rfl

/-- Membership characterization for `projectedTypeSpace`. -/
@[simp, grind =]
theorem mem_projectedTypeSpace_iff [DecidableEq N] {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {i : N} {v_i : Finset M → ℝ} :
    v_i ∈ projectedTypeSpace Θ v i ↔ Function.update v i v_i ∈ Θ := Iff.rfl

/-- Whenever $\vec{v} \in \bTheta$, bidder $i$'s true valuation $v_i$ belongs to
$\Theta_i(\vec{v}_{-i})$. -/
theorem self_mem_projectedTypeSpace [DecidableEq N] {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} (hv : v ∈ Θ) (i : N) :
    v i ∈ projectedTypeSpace Θ v i := by
  simpa only [mem_projectedTypeSpace_iff, update_eq_self] using hv

/-- The projected type space $\Theta_i(\vec{v}_{-i})$ does not depend on bidder $i$'s own
report. -/
@[simp]
theorem projectedTypeSpace_update_self [DecidableEq N] (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (i : N) (v_i : Finset M → ℝ) :
    projectedTypeSpace Θ (Function.update v i v_i) i = projectedTypeSpace Θ v i := by
  ext w_i
  simp only [mem_projectedTypeSpace_iff, update_idem]

/-- Convexity of the joint type space $\bTheta$ implies convexity of every projected type space
$\Theta_i(\vec{v}_{-i})$. -/
theorem Convex.projectedTypeSpace [DecidableEq N] {Θ : Set (N → Finset M → ℝ)}
    (hΘ : Convex ℝ Θ) (v : N → Finset M → ℝ) (i : N) :
    Convex ℝ (projectedTypeSpace Θ v i) := by
  intro x hx y hy a b ha hb hab
  rw [mem_projectedTypeSpace_iff] at hx hy ⊢
  have hlin : Function.update v i (a • x + b • y) =
      a • Function.update v i x + b • Function.update v i y := by
    ext j S
    by_cases hji : j = i
    · subst hji; simp only [update_self, Pi.add_apply, Pi.smul_apply]
    · simp only [update_of_ne hji, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc v j S = (a + b) * v j S := by rw [hab, one_mul]
        _ = a * v j S + b * v j S := by ring
  rw [hlin]
  exact hΘ hx hy ha hb hab

/-- Closedness of the joint type space $\bTheta$ implies closedness of every projected type space
$\Theta_i(\vec{v}_{-i})$. -/
theorem IsClosed.projectedTypeSpace [DecidableEq N] {Θ : Set (N → Finset M → ℝ)}
    (hΘ : IsClosed Θ) (v : N → Finset M → ℝ) (i : N) :
    IsClosed (projectedTypeSpace Θ v i) := by
  have hcont : Continuous (fun v_i : Finset M → ℝ ↦ Function.update v i v_i) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simpa only [update_self] using continuous_id'
    · simpa only [update_of_ne hji] using continuous_const
  exact hΘ.preimage hcont

/-- The unrestricted type space $\bigtimes_{i \in N} \mathbb{R}_{\ge 0}^{2^M}$ of all normalized
non-negative valuation profiles. -/
def unrestrictedTypeSpace (N M : Type*) : Set (N → Finset M → ℝ) :=
  {v | IsNonnegValuationMap v}

/-- Definitional equality for `unrestrictedTypeSpace`. -/
theorem unrestrictedTypeSpace_def (N M : Type*) :
    unrestrictedTypeSpace N M = {v | IsNonnegValuationMap v} := by rfl

/-- Membership characterization for `unrestrictedTypeSpace`. -/
@[simp, grind =]
theorem mem_unrestrictedTypeSpace_iff {v : N → Finset M → ℝ} :
    v ∈ unrestrictedTypeSpace N M ↔ IsNonnegValuationMap v := Iff.rfl

/-- Under `unrestrictedTypeSpace`, for any $\vec{v} \in \bTheta$, the projected type space
$\Theta_i(\vec{v}_{-i})$ is precisely `{v_i | IsNonnegValuation v_i}`. -/
theorem projectedTypeSpace_unrestrictedTypeSpace [DecidableEq N] {v : N → Finset M → ℝ}
    (hv : v ∈ unrestrictedTypeSpace N M) (i : N) :
    projectedTypeSpace (unrestrictedTypeSpace N M) v i = {v_i | IsNonnegValuation v_i} := by
  ext v_i
  simp only [mem_projectedTypeSpace_iff, mem_unrestrictedTypeSpace_iff,
    isNonnegValuationMap_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ by simpa only [update_self] using h i, fun h j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simpa only [update_self] using h
  · simpa only [update_of_ne hji] using
      isNonnegValuationMap_iff.mp (mem_unrestrictedTypeSpace_iff.mp hv) j

/-- Under `unrestrictedTypeSpace`, the zero valuation belongs to $\Theta_i(\vec{v}_{-i})$. -/
theorem zero_mem_projectedTypeSpace_unrestrictedTypeSpace [DecidableEq N]
    {v : N → Finset M → ℝ} (hv : v ∈ unrestrictedTypeSpace N M) (i : N) :
    (0 : Finset M → ℝ) ∈ projectedTypeSpace (unrestrictedTypeSpace N M) v i := by
  rw [projectedTypeSpace_unrestrictedTypeSpace hv i]
  exact isNonnegValuation_zero

/-- Bidder $i$'s quasilinear utility $v_i(S_i(\hat{\vec{v}})) - p_i(\hat{\vec{v}})$ under true
valuation profile $\vec{v}$ and reported profile $\hat{\vec{v}}$. -/
def reportingUtility (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) (v : N → Finset M → ℝ)
    (i : N) (v_rep : N → Finset M → ℝ) : ℝ :=
  v i (S_rule v_rep i) - p_rule v_rep i

/-- Definitional equality for `reportingUtility`. -/
theorem reportingUtility_def (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) (v : N → Finset M → ℝ)
    (i : N) (v_rep : N → Finset M → ℝ) :
    reportingUtility S_rule p_rule v i v_rep = v i (S_rule v_rep i) - p_rule v_rep i := by rfl

/-- Pointwise evaluation of `reportingUtility`. -/
@[simp, grind =]
theorem reportingUtility_apply (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) (v : N → Finset M → ℝ)
    (i : N) (v_rep : N → Finset M → ℝ) :
    reportingUtility S_rule p_rule v i v_rep = v i (S_rule v_rep i) - p_rule v_rep i := by rfl

/-- A combinatorial auction $(S_{\text{rule}}, p_{\text{rule}})$ is incentive compatible (IC) if
for every true profile $\vec{v}$ and every bidder $i \in N$, truthful bidding $v_i$ is an
unconstrained best response (`GameTheory.IsBestResponse`) in the induced reporting game. -/
def IsIncentiveCompatible [DecidableEq N]
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) : Prop :=
  ∀ (v : N → Finset M → ℝ) (i : N),
    GameTheory.IsBestResponse (reportingUtility S_rule p_rule v) i v (v i)

/-- Definitional equality for `IsIncentiveCompatible`. -/
theorem isIncentiveCompatible_def [DecidableEq N]
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) :
    IsIncentiveCompatible S_rule p_rule =
      ∀ (v : N → Finset M → ℝ) (i : N),
        GameTheory.IsBestResponse (reportingUtility S_rule p_rule v) i v (v i) := by rfl

/-- Explicit inequality characterization of `IsIncentiveCompatible`. -/
theorem isIncentiveCompatible_iff [DecidableEq N]
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ} :
    IsIncentiveCompatible S_rule p_rule ↔
      ∀ (v : N → Finset M → ℝ) (i : N) (v_i' : Finset M → ℝ),
        v i (S_rule (Function.update v i v_i') i) - p_rule (Function.update v i v_i') i ≤
          v i (S_rule v i) - p_rule v i := by
  simp only [isIncentiveCompatible_def, GameTheory.isBestResponse_iff,
    reportingUtility_apply, update_eq_self]

/-- A combinatorial auction $(S_{\text{rule}}, p_{\text{rule}})$ is incentive compatible on a joint
type space $\bTheta$ if for every $\vec{v} \in \bTheta$ and every bidder $i \in N$, truthful
bidding $v_i$ is a constrained best response (`GameTheory.IsBestResponseOn`) over
$\Theta_i(\vec{v}_{-i})$. -/
def IsIncentiveCompatibleOn [DecidableEq N] (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) : Prop :=
  ∀ v ∈ Θ, ∀ i : N,
    GameTheory.IsBestResponseOn (projectedTypeSpace Θ v)
      (reportingUtility S_rule p_rule v) i v (v i)

/-- Definitional equality for `IsIncentiveCompatibleOn`. -/
theorem isIncentiveCompatibleOn_def [DecidableEq N] (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) :
    IsIncentiveCompatibleOn Θ S_rule p_rule =
      ∀ v ∈ Θ, ∀ i : N,
        GameTheory.IsBestResponseOn (projectedTypeSpace Θ v)
          (reportingUtility S_rule p_rule v) i v (v i) := by rfl

/-- Explicit inequality characterization of `IsIncentiveCompatibleOn`. -/
theorem isIncentiveCompatibleOn_iff [DecidableEq N] {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ} :
    IsIncentiveCompatibleOn Θ S_rule p_rule ↔
      ∀ v ∈ Θ, ∀ (i : N), ∀ v_i' ∈ projectedTypeSpace Θ v i,
        v i (S_rule (Function.update v i v_i') i) - p_rule (Function.update v i v_i') i ≤
          v i (S_rule v i) - p_rule v i := by
  simp only [isIncentiveCompatibleOn_def, GameTheory.isBestResponseOn_iff,
    reportingUtility_apply, update_eq_self]
  exact ⟨fun h v hv i v_i' hv_i' ↦ (h v hv i).2 v_i' hv_i',
    fun h v hv i ↦ ⟨self_mem_projectedTypeSpace hv i, h v hv i⟩⟩

/-- Unconstrained incentive compatibility implies incentive compatibility on any type space
$\bTheta$. -/
theorem IsIncentiveCompatible.isIncentiveCompatibleOn [DecidableEq N]
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ}
    (hIC : IsIncentiveCompatible S_rule p_rule) (Θ : Set (N → Finset M → ℝ)) :
    IsIncentiveCompatibleOn Θ S_rule p_rule := by
  rw [isIncentiveCompatibleOn_iff]
  intro v _ i v_i' _
  exact isIncentiveCompatible_iff.mp hIC v i v_i'

/-- A combinatorial auction $(S_{\text{rule}}, p_{\text{rule}})$ is individually rational (IR) on a
type space $\bTheta$ if truthful bidders always obtain non-negative utility:
$0 \le v_i(S_i(\vec{v})) - p_i(\vec{v})$ for all $\vec{v} \in \bTheta$ and $i \in N$. -/
def IsIndividuallyRationalOn (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) : Prop :=
  ∀ v ∈ Θ, ∀ i : N, 0 ≤ v i (S_rule v i) - p_rule v i

/-- Definitional equality for `IsIndividuallyRationalOn`. -/
theorem isIndividuallyRationalOn_def (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (p_rule : (N → Finset M → ℝ) → N → ℝ) :
    IsIndividuallyRationalOn Θ S_rule p_rule =
      ∀ v ∈ Θ, ∀ i : N, 0 ≤ v i (S_rule v i) - p_rule v i := by rfl

/-- Logical characterization of `IsIndividuallyRationalOn`. -/
@[simp, grind =]
theorem isIndividuallyRationalOn_iff {Θ : Set (N → Finset M → ℝ)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {p_rule : (N → Finset M → ℝ) → N → ℝ} :
    IsIndividuallyRationalOn Θ S_rule p_rule ↔
      ∀ v ∈ Θ, ∀ i : N, 0 ≤ v i (S_rule v i) - p_rule v i := Iff.rfl

end TypeSpacesAndDesiderata

/-! ### 2. Groves, VCG, and Weakest-Type VCG (WT) auctions -/

section VCGAndWT

variable {N M : Type*} [Fintype N] [DecidableEq N]

/-- The Groves payment rule $p_i(\vec{v}) = h_i(\vec{v}) - \sum_{j \neq i} v_j(S_j(\vec{v}))$
associated with an allocation rule $S_{\text{rule}}$ and pivot functions $h_i$. -/
def grovesPayment (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (h : N → (N → Finset M → ℝ) → ℝ) (v : N → Finset M → ℝ) (i : N) : ℝ :=
  h i v - allocationWelfareWithout i v (S_rule v)

/-- Definitional equality for `grovesPayment`. -/
theorem grovesPayment_def (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (h : N → (N → Finset M → ℝ) → ℝ) (v : N → Finset M → ℝ) (i : N) :
    grovesPayment S_rule h v i = h i v - allocationWelfareWithout i v (S_rule v) := by rfl

/-- Under a Groves payment rule, bidder $i$'s utility from reporting $v_i'$ when the true profile is
$\vec{v}$ equals $\sum_{j \in N} v_j(S_j(v_i', \vec{v}_{-i})) - h_i(v_i', \vec{v}_{-i})$. -/
theorem reportingUtility_grovesPayment_update
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (h : N → (N → Finset M → ℝ) → ℝ) (v : N → Finset M → ℝ) (i : N)
    (v_i' : Finset M → ℝ) :
    reportingUtility S_rule (grovesPayment S_rule h) v i (Function.update v i v_i') =
      allocationWelfare v (S_rule (Function.update v i v_i')) -
        h i (Function.update v i v_i') := by
  simp only [reportingUtility_apply, grovesPayment_def,
    allocationWelfare_eq_add_allocationWelfareWithout i v,
    allocationWelfareWithout_update_self]
  ring

/-- Groves' theorem: any Groves mechanism with an efficient allocation rule $S_{\text{rule}}$ and
pivot terms $h_i$ independent of bidder $i$'s report is incentive compatible. -/
theorem isIncentiveCompatible_grovesPayment
    {B : N → Finset (Finset M)} {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ v, IsEfficientAllocation B v (S_rule v))
    {h : N → (N → Finset M → ℝ) → ℝ}
    (hIndep : ∀ (v : N → Finset M → ℝ) (i : N) (v_i' : Finset M → ℝ),
      h i (Function.update v i v_i') = h i v) :
    IsIncentiveCompatible S_rule (grovesPayment S_rule h) := by
  rw [isIncentiveCompatible_iff]
  intro v i v_i'
  have h1 := reportingUtility_grovesPayment_update S_rule h v i v_i'
  have h2 := reportingUtility_grovesPayment_update S_rule h v i (v i)
  rw [update_eq_self] at h2
  simp only [reportingUtility_apply] at h1 h2
  rw [h1, h2, hIndep v i v_i']
  exact sub_le_sub_right
    ((hEff v).allocationWelfare_le (hEff (Function.update v i v_i')).mem_feasibleAllocations)
    (h i v)

/-- The Vickrey–Clarke–Groves (VCG) payment
$p_i^{\mathrm{VCG}}(\vec{v}) = w(0, \vec{v}_{-i}) - \sum_{j \neq i} v_j(S_j^*)$ for bidder $i$ at
an allocation $\vec{S}^*$. -/
noncomputable def vcgPayment (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (i : N) : ℝ :=
  efficientWelfare B (zeroBidderValuations i v) - allocationWelfareWithout i v S_star

/-- Definitional equality for `vcgPayment`. -/
theorem vcgPayment_def (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (S_star : N → Finset M) (i : N) :
    vcgPayment B v S_star i =
      efficientWelfare B (zeroBidderValuations i v) - allocationWelfareWithout i v S_star := by rfl

/-- At an efficient allocation $\vec{S}^*$, bidder $i$'s VCG utility equals her marginal social
contribution $w(\vec{v}) - w(0, \vec{v}_{-i})$. -/
theorem IsEfficientAllocation.utility_vcgPayment_eq
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ} {S_star : N → Finset M}
    (hS : IsEfficientAllocation B v S_star) (i : N) :
    v i (S_star i) - vcgPayment B v S_star i =
      efficientWelfare B v - efficientWelfare B (zeroBidderValuations i v) := by
  rw [vcgPayment_def, ← hS.allocationWelfare_eq,
    allocationWelfare_eq_add_allocationWelfareWithout i v S_star]
  ring

/-- For any feasible allocation $\vec{S}^* \in \Gamma(B)$, VCG payments are non-negative:
$0 \le p_i^{\mathrm{VCG}}(\vec{v})$. -/
theorem vcgPayment_nonneg {B : N → Finset (Finset M)}
    (v : N → Finset M → ℝ) {S_star : N → Finset M} (hS : S_star ∈ feasibleAllocations B)
    (i : N) :
    0 ≤ vcgPayment B v S_star i := by
  rw [vcgPayment_def, sub_nonneg]
  exact allocationWelfareWithout_le_efficientWelfare_zeroBidderValuations v i hS

/-- At an efficient allocation $\vec{S}^*$ under non-negative valuations and $\emptyset \in B_i$,
the VCG payment is individually rational: $p_i^{\mathrm{VCG}}(\vec{v}) \le v_i(S_i^*)$. -/
theorem vcgPayment_le_valuation {B : N → Finset (Finset M)}
    (h0 : ∀ i : N, ∅ ∈ B i) {v : N → Finset M → ℝ} (hv : IsNonnegValuationMap v)
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star) (i : N) :
    vcgPayment B v S_star i ≤ v i (S_star i) := by
  rw [← sub_nonneg, hS.utility_vcgPayment_eq, sub_nonneg]
  refine efficientWelfare_mono h0 fun j S _ ↦ ?_
  by_cases hji : j = i
  · subst hji; rw [zeroBidderValuations_self]; exact (isNonnegValuationMap_iff.mp hv j).nonneg S
  · rw [zeroBidderValuations_of_ne hji]

/-- The VCG mechanism with any efficient allocation selection $S_{\text{rule}}$ is incentive
compatible. -/
theorem isIncentiveCompatible_vcgPayment {B : N → Finset (Finset M)}
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ v, IsEfficientAllocation B v (S_rule v)) :
    IsIncentiveCompatible S_rule (fun v i ↦ vcgPayment B v (S_rule v) i) := by
  refine isIncentiveCompatible_grovesPayment hEff (h := fun i v ↦
    efficientWelfare B (zeroBidderValuations i v)) fun v i v_i' ↦ ?_
  rw [zeroBidderValuations_update_self]

/-- The VCG mechanism with any efficient allocation selection $S_{\text{rule}}$ is individually
rational on any type space $\bTheta \subseteq \text{unrestrictedTypeSpace } N \; M$. -/
theorem isIndividuallyRationalOn_vcgPayment
    {B : N → Finset (Finset M)} (h0 : ∀ i : N, ∅ ∈ B i) {Θ : Set (N → Finset M → ℝ)}
    (hΘ : ∀ v ∈ Θ, IsNonnegValuationMap v)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ v, IsEfficientAllocation B v (S_rule v)) :
    IsIndividuallyRationalOn Θ S_rule (fun v i ↦ vcgPayment B v (S_rule v) i) := by
  intro v hv i
  rw [sub_nonneg]
  exact vcgPayment_le_valuation h0 (hΘ v hv) (hEff v) i

/-- The Weakest-Type VCG (WT) pivot term
$\inf_{\widetilde{v}_i \in \Theta_i(\vec{v}_{-i})} w(\widetilde{v}_i, \vec{v}_{-i})$ for
bidder $i$. -/
noncomputable def wtPivot (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N) : ℝ :=
  sInf ((fun v_tilde ↦ efficientWelfare B (Function.update v i v_tilde)) ''
    projectedTypeSpace Θ v i)

/-- Definitional equality for `wtPivot`. -/
theorem wtPivot_def (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N) :
    wtPivot B Θ v i =
      sInf ((fun v_tilde ↦ efficientWelfare B (Function.update v i v_tilde)) ''
        projectedTypeSpace Θ v i) := by rfl

/-- The WT pivot term `wtPivot B Θ v i` depends only on $\vec{v}_{-i}$ and is invariant under
unilateral changes to bidder $i$'s report. -/
@[simp]
theorem wtPivot_update_self (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N) (v_i' : Finset M → ℝ) :
    wtPivot B Θ (Function.update v i v_i') i = wtPivot B Θ v i := by
  simp only [wtPivot_def, projectedTypeSpace_update_self, update_idem]

/-- Whenever every candidate type $\widetilde{v}_i \in \Theta_i(\vec{v}_{-i})$ is non-negative on
$B_i$, the set of welfares $\{w(\widetilde{v}_i, \vec{v}_{-i}) : \widetilde{v}_i \in
\Theta_i(\vec{v}_{-i})\}$ is bounded below by $w(0, \vec{v}_{-i})$. -/
theorem bddBelow_wtPivot_image_of_nonneg
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    (hnonneg : ∀ v_tilde ∈ projectedTypeSpace Θ v i, ∀ S ∈ B i, 0 ≤ v_tilde S) :
    BddBelow ((fun v_tilde ↦ efficientWelfare B (Function.update v i v_tilde)) ''
      projectedTypeSpace Θ v i) := by
  refine ⟨efficientWelfare B (zeroBidderValuations i v), ?_⟩
  rintro _ ⟨v_tilde, hv_tilde, rfl⟩
  refine efficientWelfare_mono h0 fun j S hS ↦ ?_
  by_cases hji : j = i
  · subst hji
    rw [zeroBidderValuations_self, update_self, Pi.zero_apply]
    exact hnonneg v_tilde hv_tilde S hS
  · rw [zeroBidderValuations_of_ne hji, update_of_ne hji]

/-- Under `BddBelow`, `wtPivot B Θ v i` is at most $w(\widetilde{v}_i, \vec{v}_{-i})$ for every
$\widetilde{v}_i \in \Theta_i(\vec{v}_{-i})$. -/
theorem wtPivot_le_of_mem_projectedTypeSpace
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {i : N}
    (hbdd : BddBelow ((fun v_tilde ↦ efficientWelfare B (Function.update v i v_tilde)) ''
      projectedTypeSpace Θ v i))
    {v_tilde : Finset M → ℝ} (hv_tilde : v_tilde ∈ projectedTypeSpace Θ v i) :
    wtPivot B Θ v i ≤ efficientWelfare B (Function.update v i v_tilde) :=
  csInf_le hbdd ⟨v_tilde, hv_tilde, rfl⟩

/-- When $\vec{v} \in \bTheta$ and the WT pivot set is bounded below,
$\mathrm{wtPivot}(B, \bTheta, \vec{v}, i) \le w(\vec{v})$. -/
theorem wtPivot_le_efficientWelfare
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} (hv : v ∈ Θ) {i : N}
    (hbdd : BddBelow ((fun v_tilde ↦ efficientWelfare B (Function.update v i v_tilde)) ''
      projectedTypeSpace Θ v i)) :
    wtPivot B Θ v i ≤ efficientWelfare B v := by
  simpa only [update_eq_self] using
    wtPivot_le_of_mem_projectedTypeSpace hbdd (self_mem_projectedTypeSpace hv i)

/-- The Weakest-Type VCG (WT) payment:
$$p_i^{\mathrm{WT}}(\vec{v}) = \inf_{\widetilde{v}_i \in \Theta_i(\vec{v}_{-i})}
w(\widetilde{v}_i, \vec{v}_{-i}) - \sum_{j \neq i} v_j(S_j^*).$$ -/
noncomputable def wtPayment (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (i : N) : ℝ :=
  wtPivot B Θ v i - allocationWelfareWithout i v S_star

/-- Definitional equality for `wtPayment`. -/
theorem wtPayment_def (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (i : N) :
    wtPayment B Θ v S_star i = wtPivot B Θ v i - allocationWelfareWithout i v S_star := by rfl

/-- At an efficient allocation $\vec{S}^*$, bidder $i$'s utility under WT equals
$w(\vec{v}) -
  \inf_{\widetilde{v}_i \in \Theta_i(\vec{v}_{-i})} w(\widetilde{v}_i, \vec{v}_{-i})$. -/
theorem IsEfficientAllocation.utility_wtPayment_eq
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M}
    (hS : IsEfficientAllocation B v S_star) (i : N) :
    v i (S_star i) - wtPayment B Θ v S_star i =
      efficientWelfare B v - wtPivot B Θ v i := by
  rw [wtPayment_def, ← hS.allocationWelfare_eq,
    allocationWelfare_eq_add_allocationWelfareWithout i v S_star]
  ring

/-- The Weakest-Type VCG (WT) mechanism is an efficient Groves mechanism and is therefore
incentive compatible against all unilateral misreports. -/
theorem isIncentiveCompatible_wtPayment {B : N → Finset (Finset M)}
    (Θ : Set (N → Finset M → ℝ))
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ v, IsEfficientAllocation B v (S_rule v)) :
    IsIncentiveCompatible S_rule (fun v i ↦ wtPayment B Θ v (S_rule v) i) :=
  isIncentiveCompatible_grovesPayment hEff (h := fun i v ↦ wtPivot B Θ v i)
    fun v i v_i' ↦ wtPivot_update_self B Θ v i v_i'

/-- At an efficient allocation $\vec{S}^*$ with $\vec{v} \in \bTheta$, the WT payment satisfies
individual rationality: $p_i^{\mathrm{WT}}(\vec{v}) \le v_i(S_i^*)$. -/
theorem wtPayment_le_valuation
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} (hv : v ∈ Θ) {S_star : N → Finset M}
    (hS : IsEfficientAllocation B v S_star) {i : N}
    (hbdd : BddBelow ((fun v_tilde ↦ efficientWelfare B (Function.update v i v_tilde)) ''
      projectedTypeSpace Θ v i)) :
    wtPayment B Θ v S_star i ≤ v i (S_star i) := by
  rw [← sub_nonneg, hS.utility_wtPayment_eq, sub_nonneg]
  exact wtPivot_le_efficientWelfare hv hbdd

/-- The Weakest-Type VCG (WT) mechanism is individually rational on $\bTheta$ whenever projected
type spaces have bounded-below welfares. -/
theorem isIndividuallyRationalOn_wtPayment
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    (hbdd : ∀ v ∈ Θ, ∀ i : N,
      BddBelow ((fun v_tilde ↦ efficientWelfare B (Function.update v i v_tilde)) ''
        projectedTypeSpace Θ v i))
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ v, IsEfficientAllocation B v (S_rule v)) :
    IsIndividuallyRationalOn Θ S_rule (fun v i ↦ wtPayment B Θ v (S_rule v) i) := by
  intro v hv i
  rw [sub_nonneg]
  exact wtPayment_le_valuation hv (hEff v) (hbdd v hv i)

/-- Whenever $\Theta_i(\vec{v}_{-i})$ is nonempty and consists of valuations that are non-negative
on $B_i$, the WT payment dominates the VCG payment:
$p_i^{\mathrm{VCG}}(\vec{v}) \le p_i^{\mathrm{WT}}(\vec{v})$. -/
theorem vcgPayment_le_wtPayment
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ}
    (S_star : N → Finset M) {i : N}
    (hne : (projectedTypeSpace Θ v i).Nonempty)
    (hnonneg : ∀ v_tilde ∈ projectedTypeSpace Θ v i, ∀ S ∈ B i, 0 ≤ v_tilde S) :
    vcgPayment B v S_star i ≤ wtPayment B Θ v S_star i := by
  rw [vcgPayment_def, wtPayment_def]
  refine sub_le_sub_right ?_ _
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨v_tilde, hv_tilde, rfl⟩
  refine efficientWelfare_mono h0 fun j S hS ↦ ?_
  by_cases hji : j = i
  · subst hji
    rw [zeroBidderValuations_self, update_self, Pi.zero_apply]
    exact hnonneg v_tilde hv_tilde S hS
  · rw [zeroBidderValuations_of_ne hji, update_of_ne hji]

/-- Under the unrestricted type space $\bTheta = \bigtimes_{i \in N} \mathbb{R}_{\ge 0}^{2^M}$, the
weakest type is the zero valuation $\widetilde{v}_i = 0$ and WT payments coincide with VCG
payments: $p_i^{\mathrm{WT}}(\vec{v}) = p_i^{\mathrm{VCG}}(\vec{v})$. -/
theorem wtPayment_unrestrictedTypeSpace
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {v : N → Finset M → ℝ} (hv : v ∈ unrestrictedTypeSpace N M)
    (S_star : N → Finset M) (i : N) :
    wtPayment B (unrestrictedTypeSpace N M) v S_star i = vcgPayment B v S_star i := by
  have hzero : (0 : Finset M → ℝ) ∈ projectedTypeSpace (unrestrictedTypeSpace N M) v i :=
    zero_mem_projectedTypeSpace_unrestrictedTypeSpace hv i
  have hnonneg : ∀ v_tilde ∈ projectedTypeSpace (unrestrictedTypeSpace N M) v i,
      ∀ S ∈ B i, 0 ≤ v_tilde S := by
    intro v_tilde hv_tilde S _
    rw [projectedTypeSpace_unrestrictedTypeSpace hv i] at hv_tilde
    exact hv_tilde.nonneg S
  refine le_antisymm ?_ (vcgPayment_le_wtPayment h0 S_star ⟨0, hzero⟩ hnonneg)
  rw [wtPayment_def, vcgPayment_def]
  refine sub_le_sub_right ?_ _
  simpa only [zeroBidderValuations_def] using
    wtPivot_le_of_mem_projectedTypeSpace (bddBelow_wtPivot_image_of_nonneg h0 hnonneg) hzero

/-- Under a singleton type space $\bTheta = \{\vec{v}\}$ at an efficient allocation $\vec{S}^*$,
each bidder's WT payment equals her full winning valuation:
$p_i^{\mathrm{WT}}(\vec{v}) = v_i(S_i^*)$. -/
theorem wtPayment_singleton
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ} {S_star : N → Finset M}
    (hS : IsEfficientAllocation B v S_star) (i : N) :
    wtPayment B {v} v S_star i = v i (S_star i) := by
  have hproj : projectedTypeSpace ({v} : Set (N → Finset M → ℝ)) v i = {v i} := by
    ext v_i
    simp only [mem_projectedTypeSpace_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by simpa only [update_self] using congr_fun h i,
      fun h ↦ by rw [h, update_eq_self]⟩
  rw [wtPayment_def, wtPivot_def, hproj, Set.image_singleton, csInf_singleton,
    update_eq_self, ← hS.allocationWelfare_eq,
    allocationWelfare_eq_add_allocationWelfareWithout i v S_star, add_sub_cancel_right]

/-- Under a singleton type space $\bTheta = \{\vec{v}\}$ at an efficient allocation $\vec{S}^*$,
WT extracts the entire efficient social surplus $w(\vec{v})$ as seller revenue. -/
theorem sum_wtPayment_singleton_eq_efficientWelfare
    {B : N → Finset (Finset M)} {v : N → Finset M → ℝ} {S_star : N → Finset M}
    (hS : IsEfficientAllocation B v S_star) :
    ∑ i : N, wtPayment B {v} v S_star i = efficientWelfare B v := by
  simp_rw [wtPayment_singleton hS]
  rw [← allocationWelfare_def]
  exact hS.allocationWelfare_eq

end VCGAndWT

/-! ### 3. Canonical `MechanismDesign` outcome-space bridges (`QuasilinearVCG`) -/

section QuasilinearVCGBridge

variable {N M : Type*}

/-- Lift a single bidder's bundle valuation $v_i : 2^M \to \mathbb{R}$ to an outcome valuation
over the subtype of feasible allocations $\Gamma(B)$. -/
def bundleOutcomeVal (B : N → Finset (Finset M)) (i : N) (v_i : Finset M → ℝ)
    (a : {S : N → Finset M // S ∈ feasibleAllocations B}) : ℝ :=
  v_i (a.1 i)

/-- Definitional equality for `bundleOutcomeVal`. -/
theorem bundleOutcomeVal_def (B : N → Finset (Finset M)) (i : N) (v_i : Finset M → ℝ)
    (a : {S : N → Finset M // S ∈ feasibleAllocations B}) :
    bundleOutcomeVal B i v_i a = v_i (a.1 i) := by rfl

/-- Pointwise evaluation of `bundleOutcomeVal`. -/
@[simp, grind =]
theorem bundleOutcomeVal_apply (B : N → Finset (Finset M)) (i : N) (v_i : Finset M → ℝ)
    (a : {S : N → Finset M // S ∈ feasibleAllocations B}) :
    bundleOutcomeVal B i v_i a = v_i (a.1 i) := by rfl

/-- Lift a bundle valuation profile $\vec{v} : N \to 2^M \to \mathbb{R}$ to an outcome valuation
profile over `{S : N → Finset M // S ∈ feasibleAllocations B}`. -/
def profileOutcomeVal (B : N → Finset (Finset M)) (v : N → Finset M → ℝ) (i : N) :
    {S : N → Finset M // S ∈ feasibleAllocations B} → ℝ :=
  bundleOutcomeVal B i (v i)

/-- Definitional equality for `profileOutcomeVal`. -/
theorem profileOutcomeVal_def (B : N → Finset (Finset M)) (v : N → Finset M → ℝ) (i : N) :
    profileOutcomeVal B v i = bundleOutcomeVal B i (v i) := by rfl

/-- Pointwise evaluation of `profileOutcomeVal`. -/
@[simp, grind =]
theorem profileOutcomeVal_apply (B : N → Finset (Finset M)) (v : N → Finset M → ℝ) (i : N)
    (a : {S : N → Finset M // S ∈ feasibleAllocations B}) :
    profileOutcomeVal B v i a = v i (a.1 i) := by rfl

/-- Updating bidder $i$'s bundle valuation commutes with `profileOutcomeVal`. -/
theorem profileOutcomeVal_update [DecidableEq N] (B : N → Finset (Finset M))
    (v : N → Finset M → ℝ) (i : N) (v_i' : Finset M → ℝ) :
    profileOutcomeVal B (Function.update v i v_i') =
      Function.update (profileOutcomeVal B v) i (bundleOutcomeVal B i v_i') := by
  ext j a
  by_cases hji : j = i
  · subst hji; simp only [profileOutcomeVal_apply, update_self, bundleOutcomeVal_apply]
  · simp only [profileOutcomeVal_apply, update_of_ne hji]

/-- Any `MechanismDesign.MaximizesWelfare` outcome rule induces an efficient combinatorial auction
allocation rule. -/
theorem isEfficientAllocation_of_maximizesWelfare [Fintype N] {B : N → Finset (Finset M)}
    {f : (N → {S : N → Finset M // S ∈ feasibleAllocations B} → ℝ) →
      {S : N → Finset M // S ∈ feasibleAllocations B}}
    (hf : MechanismDesign.MaximizesWelfare f) (v : N → Finset M → ℝ) :
    IsEfficientAllocation B v (f (profileOutcomeVal B v)).1 := by
  rw [isEfficientAllocation_iff]
  refine ⟨(f (profileOutcomeVal B v)).2, fun S hS ↦ ?_⟩
  simpa only [allocationWelfare_def, profileOutcomeVal_apply] using
    (MechanismDesign.maximizesWelfare_iff.mp hf) (profileOutcomeVal B v) ⟨S, hS⟩

/-- Any `MechanismDesign.IsDSIC` outcome mechanism induces an `IsIncentiveCompatible`
combinatorial auction. -/
theorem isIncentiveCompatible_of_isDSIC [DecidableEq N] {B : N → Finset (Finset M)}
    {f : (N → {S : N → Finset M // S ∈ feasibleAllocations B} → ℝ) →
      {S : N → Finset M // S ∈ feasibleAllocations B}}
    {p : (N → {S : N → Finset M // S ∈ feasibleAllocations B} → ℝ) → N → ℝ}
    (hdsic : MechanismDesign.IsDSIC f p) :
    IsIncentiveCompatible (fun w ↦ (f (profileOutcomeVal B w)).1)
      (fun w ↦ p (profileOutcomeVal B w)) := by
  rw [isIncentiveCompatible_iff]
  intro v i v_i'
  have h := (MechanismDesign.isDSIC_iff.mp hdsic) i (bundleOutcomeVal B i (v i))
    (profileOutcomeVal B v) (bundleOutcomeVal B i v_i')
  rw [MechanismDesign.quasilinearUtility_apply, MechanismDesign.quasilinearUtility_apply,
    ← profileOutcomeVal_update, ← profileOutcomeVal_update, update_eq_self] at h
  exact h

/-- Any `MechanismDesign.IsExPostIROn` outcome mechanism over non-negative outcome valuations
induces an `IsIndividuallyRationalOn` combinatorial auction on `unrestrictedTypeSpace N M`. -/
theorem isIndividuallyRationalOn_of_isExPostIROn {B : N → Finset (Finset M)}
    {f : (N → {S : N → Finset M // S ∈ feasibleAllocations B} → ℝ) →
      {S : N → Finset M // S ∈ feasibleAllocations B}}
    {p : (N → {S : N → Finset M // S ∈ feasibleAllocations B} → ℝ) → N → ℝ}
    (hir : MechanismDesign.IsExPostIROn f p (fun _ ↦ {u | ∀ a, 0 ≤ u a})) :
    IsIndividuallyRationalOn (unrestrictedTypeSpace N M)
      (fun w ↦ (f (profileOutcomeVal B w)).1) (fun w ↦ p (profileOutcomeVal B w)) := by
  intro v hv i
  have hv' : IsNonnegValuationMap v := mem_unrestrictedTypeSpace_iff.mp hv
  have h := (MechanismDesign.isExPostIROn_iff_forall_profile.mp hir) (profileOutcomeVal B v)
    (fun j a ↦ (isNonnegValuationMap_iff.mp hv' j).nonneg (a.1 j)) i
  simpa only [MechanismDesign.quasilinearUtility_apply, profileOutcomeVal_apply] using h

/-- Exact coincidence of `MechanismDesign.clarkePayment` on the feasible-allocation subtype and
`vcgPayment`. -/
theorem clarkePayment_profileOutcomeVal_eq_vcgPayment [Fintype N] [DecidableEq N]
    {B : N → Finset (Finset M)}
    (f : (N → {S : N → Finset M // S ∈ feasibleAllocations B} → ℝ) →
      {S : N → Finset M // S ∈ feasibleAllocations B})
    [Fintype {S : N → Finset M // S ∈ feasibleAllocations B}]
    [Nonempty {S : N → Finset M // S ∈ feasibleAllocations B}]
    (v : N → Finset M → ℝ) (i : N) :
    MechanismDesign.clarkePayment f (profileOutcomeVal B v) i =
      vcgPayment B v (f (profileOutcomeVal B v)).1 i := by
  rw [MechanismDesign.clarkePayment_apply, vcgPayment_def]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun a : {S : N → Finset M // S ∈ feasibleAllocations B} ↦
          ∑ j ∈ Finset.univ.erase i, profileOutcomeVal B v j a) =
      efficientWelfare B (zeroBidderValuations i v) := by
    have hterm : ∀ a : {S : N → Finset M // S ∈ feasibleAllocations B},
        ∑ j ∈ Finset.univ.erase i, profileOutcomeVal B v j a =
          allocationWelfare (zeroBidderValuations i v) a.1 := by
      intro a
      rw [allocationWelfare_zeroBidderValuations, allocationWelfareWithout_def]
      simp only [profileOutcomeVal_apply]
    simp_rw [hterm]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
      exact allocationWelfare_le_efficientWelfare _ a.2
    · rw [efficientWelfare_def]
      refine csSup_le ?_ ?_
      · obtain ⟨a₀⟩ := ‹Nonempty {S : N → Finset M // S ∈ feasibleAllocations B}›
        exact ⟨allocationWelfare (zeroBidderValuations i v) a₀.1, a₀.1, a₀.2, rfl⟩
      · rintro _ ⟨S, hS, rfl⟩
        exact Finset.le_sup' (fun a : {S : N → Finset M // S ∈ feasibleAllocations B} ↦
          allocationWelfare (zeroBidderValuations i v) a.1) (Finset.mem_univ ⟨S, hS⟩)
  rw [hsup, allocationWelfareWithout_def]
  simp only [profileOutcomeVal_apply]

end QuasilinearVCGBridge

end Papers.arxiv_2505_13680
