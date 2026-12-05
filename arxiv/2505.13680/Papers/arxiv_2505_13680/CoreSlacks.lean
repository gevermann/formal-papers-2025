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

public import Papers.arxiv_2505_13680.RevenueEquivalence

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Core Slacks, Interpolated Groves Attainment, and Theorem 3.1 Part 2

This module formalizes the second clause of Theorem 3.1 (`\label{theorem:impossibility}`,
lines 136–146) of Siddharth Prasad, Maria-Florina Balcan, and Tuomas Sandholm, *"Weakest Bidder
Types and New Core-Selecting Combinatorial Auctions"* (`arXiv:2505.13680v1`):

- **Core slacks and interpolated Groves attainment (Theorem 3.1, Part 2)**:
  defines `coreSlack` ($s(C)$), `bindingCoreCoalitions` ($\mathfrak{C}$),
  `disjointFromBindingCoalitions` ($\mathfrak{C}'$), `perturbedWTPayment`, and
  `interpolatedGrovesPayment`, proves the sharp repaired coalitional characterization
  (`perturbedWTPayment_mem_corePolytope_iff`,
  `exists_interpolatedGrovesPayment_eq_of_mem_corePolytope`,
  `perturbedWTPayment_mem_corePolytope_and_attainable_of_sum_le`), and gives a concrete 2-bidder,
  2-item counterexample (`counterexample_theorem_3_1_unamended`) to the literal single-slack bound.

## Main declarations

- `Papers.arxiv_2505_13680.coreSlack`,
  `Papers.arxiv_2505_13680.bindingCoreCoalitions`,
  `Papers.arxiv_2505_13680.disjointFromBindingCoalitions`,
  `Papers.arxiv_2505_13680.perturbedWTPayment`,
  `Papers.arxiv_2505_13680.interpolatedGrovesPivot`,
  `Papers.arxiv_2505_13680.interpolatedGrovesPayment`,
  `Papers.arxiv_2505_13680.isIncentiveCompatible_interpolatedGrovesPayment`,
  `Papers.arxiv_2505_13680.isIndividuallyRationalOn_interpolatedGrovesPayment`,
  `Papers.arxiv_2505_13680.perturbedWTPayment_mem_corePolytope_iff`,
  `Papers.arxiv_2505_13680.exists_interpolatedGrovesPayment_eq_of_mem_corePolytope`,
  `Papers.arxiv_2505_13680.perturbedWTPayment_mem_corePolytope_and_attainable_of_sum_le`,
  `Papers.arxiv_2505_13680.disjointFromBindingCoalitions_eq_singleton_empty`,
  `Papers.arxiv_2505_13680.counterexample_theorem_3_1_unamended`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 3,
lines 136–146):
- Theorem 3.1 (`\label{theorem:impossibility}`, Part 2, lines 138–146): `coreSlack`,
  `bindingCoreCoalitions`, `disjointFromBindingCoalitions`, `perturbedWTPayment`,
  `interpolatedGrovesPivot`, `interpolatedGrovesPayment`,
  `isIncentiveCompatible_interpolatedGrovesPayment`,
  `isIndividuallyRationalOn_interpolatedGrovesPayment`,
  `perturbedWTPayment_mem_corePolytope_iff`,
  `exists_interpolatedGrovesPayment_eq_of_mem_corePolytope`,
  `perturbedWTPayment_mem_corePolytope_and_attainable_of_sum_le`,
  `disjointFromBindingCoalitions_eq_singleton_empty`, `counterexample_theorem_3_1_unamended`.

## Formalization Notes

In the second part of Theorem 3.1 (`\label{theorem:impossibility}`,
`arxiv.tex:136–146`, `arXiv:2505.13680v1`), $s(N) = 0$ makes
$\mathfrak{C}' = \{\emptyset\}$ (`disjointFromBindingCoalitions_eq_singleton_empty`), and even when
$\mathfrak{C}$ is restricted to proper coalitions $C \subsetneq N$, the single bound
$\norm{\vec{\varepsilon}}_1 \le s(C')$ does not constrain reductions on $W \cap C'$ against other
coalitions $D \neq C'$ (`counterexample_theorem_3_1_unamended`). The exact necessary and sufficient
repair is $\sum_{i \in (W \setminus D) \cap C'} \varepsilon_i \le s(D)$ for all $D \subseteq N$
(`perturbedWTPayment_mem_corePolytope_iff`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_13680

open Function

/-! ### 1. Core slacks, interpolated Groves mechanisms, and repaired Theorem 3.1 Part 2 -/

section ImpossibilityPartTwo

variable {N M : Type*} [Fintype N] [DecidableEq N] [DecidableEq M]

/-- The slack $s(C)$ of the $C$-core constraint at $\vec{p}^{\mathrm{WT}}(\vec{v})$:
$$s(C) = \sum_{i \in W \setminus C} p_i^{\mathrm{WT}}(\vec{v}) - w(\vec{0}, \vec{v}_C) +
\sum_{j \in C} v_j(S_j^*).$$ -/
noncomputable def coreSlack (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C : Finset N) : ℝ :=
  (∑ i ∈ winningBidders S_star \ C, wtPayment B Θ v S_star i) -
    efficientWelfare B (restrictValuations C v) + coalitionWelfare C v S_star

/-- Definitional equality for `coreSlack`. -/
theorem coreSlack_def (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C : Finset N) :
    coreSlack B Θ v S_star C =
      (∑ i ∈ winningBidders S_star \ C, wtPayment B Θ v S_star i) -
        efficientWelfare B (restrictValuations C v) + coalitionWelfare C v S_star := by rfl

/-- When $\vec{p}^{\mathrm{WT}}(\vec{v}) \in \mathsf{Core}(\vec{v})$, every coalition
$C \subseteq N$ has non-negative core slack $0 \le s(C)$. -/
theorem coreSlack_nonneg_of_mem_corePolytope
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M}
    (hcore : wtPayment B Θ v S_star ∈ corePolytope B v S_star) (C : Finset N) :
    0 ≤ coreSlack B Θ v S_star C := by
  have hC := (mem_corePolytope_iff.mp hcore).1 C
  rw [coreSlack_def]
  linarith

/-- For a winning bidder $i \in W$, the slack of the singleton-complement coalition
$C = N \setminus \{i\}$ equals $p_i^{\mathrm{WT}}(\vec{v}) - p_i^{\mathrm{VCG}}(\vec{v})$. -/
theorem coreSlack_erase_univ {B : N → Finset (Finset M)}
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {i : N} (hi : i ∈ winningBidders S_star) :
    coreSlack B Θ v S_star (Finset.univ.erase i) =
      wtPayment B Θ v S_star i - vcgPayment B v S_star i := by
  have hsdiff : winningBidders S_star \ Finset.univ.erase i = {i} := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, not_not,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, hji⟩ ↦ hji, fun hji ↦ ⟨hji ▸ hi, hji⟩⟩
  rw [coreSlack_def, hsdiff, Finset.sum_singleton, restrictValuations_erase_univ,
    coalitionWelfare_erase_univ, vcgPayment_def]
  ring

/-- At any efficient allocation $\vec{S}^*$, the grand coalition $C = N$ always satisfies
$s(N) = 0$. -/
theorem coreSlack_univ_eq_zero {B : N → Finset (Finset M)}
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star) :
    coreSlack B Θ v S_star Finset.univ = 0 := by
  have hsdiff : winningBidders S_star \ Finset.univ = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)
  have hcoal : coalitionWelfare Finset.univ v S_star = efficientWelfare B v := by
    rw [coalitionWelfare_def, ← allocationWelfare_def, hS.allocationWelfare_eq]
  rw [coreSlack_def, hsdiff, Finset.sum_empty, restrictValuations_univ, hcoal]
  ring

/-- The set $\mathfrak{C} \subseteq 2^N$ of coalitions whose core constraints are satisfied with
equality by $\vec{p}^{\mathrm{WT}}(\vec{v})$. -/
noncomputable def bindingCoreCoalitions (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) : Set (Finset N) :=
  {C | coreSlack B Θ v S_star C = 0}

/-- Definitional equality for `bindingCoreCoalitions`. -/
theorem bindingCoreCoalitions_def (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) :
    bindingCoreCoalitions B Θ v S_star = {C | coreSlack B Θ v S_star C = 0} := by rfl

/-- Membership characterization for `bindingCoreCoalitions`. -/
@[simp, grind =]
theorem mem_bindingCoreCoalitions_iff {B : N → Finset (Finset M)}
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C : Finset N} :
    C ∈ bindingCoreCoalitions B Θ v S_star ↔ coreSlack B Θ v S_star C = 0 := by rfl

/-- At any efficient allocation $\vec{S}^*$, the grand coalition $N$ always belongs to
$\mathfrak{C}$. -/
theorem univ_mem_bindingCoreCoalitions {B : N → Finset (Finset M)}
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} (hS : IsEfficientAllocation B v S_star) :
    Finset.univ ∈ bindingCoreCoalitions B Θ v S_star :=
  coreSlack_univ_eq_zero hS

/-- The collection $\mathfrak{C}' = \{C' \subseteq N : C' \cap C = \emptyset \;\forall C \in
\mathfrak{C}\}$ of coalitions disjoint from every binding core coalition. -/
noncomputable def disjointFromBindingCoalitions (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) : Set (Finset N) :=
  {C' | ∀ C ∈ bindingCoreCoalitions B Θ v S_star, Disjoint C' C}

/-- Definitional equality for `disjointFromBindingCoalitions`. -/
theorem disjointFromBindingCoalitions_def (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) :
    disjointFromBindingCoalitions B Θ v S_star =
      {C' | ∀ C ∈ bindingCoreCoalitions B Θ v S_star, Disjoint C' C} := by rfl

/-- Because $N \in \mathfrak{C}$ at any efficient allocation $\vec{S}^*$, the literal collection
$\mathfrak{C}' = \{C' \subseteq N : C' \cap C = \emptyset \;\forall C \in \mathfrak{C}\}$ reduces
to $\{\emptyset\}$. -/
theorem disjointFromBindingCoalitions_eq_singleton_empty
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M}
    (hS : IsEfficientAllocation B v S_star) :
    disjointFromBindingCoalitions B Θ v S_star = {∅} := by
  ext C'
  simp only [disjointFromBindingCoalitions_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun h ↦ Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_,
    fun h ↦ by subst h; intro _ _; exact Finset.disjoint_empty_left _⟩
  exact Finset.disjoint_right.mp (h Finset.univ (univ_mem_bindingCoreCoalitions hS))
    (Finset.mem_univ x) hx

/-- The perturbed Weakest-Type price vector
$\big(\vec{p}^{\mathrm{WT}}_{W \cap C'} - \vec{\varepsilon}, \vec{p}^{\mathrm{WT}}_{W \setminus
C'}\big)$, reducing prices by $\varepsilon_i$ on $W \cap C'$ and leaving prices unchanged outside
$W \cap C'$. -/
noncomputable def perturbedWTPayment (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C' : Finset N) (ε : N → ℝ) (i : N) : ℝ :=
  if i ∈ winningBidders S_star ∩ C' then wtPayment B Θ v S_star i - ε i
  else wtPayment B Θ v S_star i

/-- Definitional equality for `perturbedWTPayment`. -/
theorem perturbedWTPayment_def (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ)
    (S_star : N → Finset M) (C' : Finset N) (ε : N → ℝ) (i : N) :
    perturbedWTPayment B Θ v S_star C' ε i =
      if i ∈ winningBidders S_star ∩ C' then wtPayment B Θ v S_star i - ε i
      else wtPayment B Θ v S_star i := by rfl

/-- Evaluation of `perturbedWTPayment` on $i \in W \cap C'$. -/
@[simp]
theorem perturbedWTPayment_of_mem {B : N → Finset (Finset M)}
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C' : Finset N} {ε : N → ℝ} {i : N}
    (hi : i ∈ winningBidders S_star ∩ C') :
    perturbedWTPayment B Θ v S_star C' ε i = wtPayment B Θ v S_star i - ε i := by
  simp only [perturbedWTPayment_def, hi, ↓reduceIte]

/-- Evaluation of `perturbedWTPayment` on $i \notin W \cap C'$. -/
@[simp]
theorem perturbedWTPayment_of_notMem {B : N → Finset (Finset M)}
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ}
    {S_star : N → Finset M} {C' : Finset N} {ε : N → ℝ} {i : N}
    (hi : i ∉ winningBidders S_star ∩ C') :
    perturbedWTPayment B Θ v S_star C' ε i = wtPayment B Θ v S_star i := by
  simp only [perturbedWTPayment_def, hi, ↓reduceIte]

/-- The interpolated Groves pivot term interpolating between VCG and WT pivots:
$$h_i(\vec{v}_{-i}) = t_i \cdot w(0, \vec{v}_{-i}) + (1 - t_i) \cdot
\inf_{\widetilde{v}_i \in \Theta_i(\vec{v}_{-i})} w(\widetilde{v}_i, \vec{v}_{-i}).$$ -/
noncomputable def interpolatedGrovesPivot (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (t : N → ℝ) (i : N) (v : N → Finset M → ℝ) : ℝ :=
  t i * efficientWelfare B (zeroBidderValuations i v) + (1 - t i) * wtPivot B Θ v i

omit [DecidableEq M] in
/-- Definitional equality for `interpolatedGrovesPivot`. -/
theorem interpolatedGrovesPivot_def (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (t : N → ℝ) (i : N) (v : N → Finset M → ℝ) :
    interpolatedGrovesPivot B Θ t i v =
      t i * efficientWelfare B (zeroBidderValuations i v) + (1 - t i) * wtPivot B Θ v i := by rfl

omit [DecidableEq M] in
/-- The interpolated Groves pivot is independent of bidder $i$'s reported valuation. -/
@[simp]
theorem interpolatedGrovesPivot_update_self (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (t : N → ℝ) (i : N) (v : N → Finset M → ℝ)
    (v_i' : Finset M → ℝ) :
    interpolatedGrovesPivot B Θ t i (Function.update v i v_i') =
      interpolatedGrovesPivot B Θ t i v := by
  simp only [interpolatedGrovesPivot_def, zeroBidderValuations_update_self, wtPivot_update_self]

/-- The Groves payment rule associated with `interpolatedGrovesPivot`. -/
noncomputable def interpolatedGrovesPayment (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (t : N → ℝ) (v : N → Finset M → ℝ) (i : N) : ℝ :=
  grovesPayment S_rule (interpolatedGrovesPivot B Θ t) v i

omit [DecidableEq M] in
/-- Definitional equality for `interpolatedGrovesPayment`. -/
theorem interpolatedGrovesPayment_def (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (t : N → ℝ) (v : N → Finset M → ℝ) (i : N) :
    interpolatedGrovesPayment B Θ S_rule t v i =
      grovesPayment S_rule (interpolatedGrovesPivot B Θ t) v i := by rfl

omit [DecidableEq M] in
/-- Explicit affine formula for `interpolatedGrovesPayment`:
$p_i^{(t)}(\vec{v}) = p_i^{\mathrm{WT}}(\vec{v}) - t_i \left(p_i^{\mathrm{WT}}(\vec{v}) -
p_i^{\mathrm{VCG}}(\vec{v})\right)$. -/
theorem interpolatedGrovesPayment_eq (B : N → Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ))
    (S_rule : (N → Finset M → ℝ) → N → Finset M)
    (t : N → ℝ) (v : N → Finset M → ℝ) (i : N) :
    interpolatedGrovesPayment B Θ S_rule t v i =
      wtPayment B Θ v (S_rule v) i -
        t i * (wtPayment B Θ v (S_rule v) i - vcgPayment B v (S_rule v) i) := by
  simp only [interpolatedGrovesPayment_def, grovesPayment_def, interpolatedGrovesPivot_def,
    wtPayment_def, vcgPayment_def]
  ring

omit [DecidableEq M] in
/-- The interpolated Groves mechanism is incentive compatible for any parameter vector
$\vec{t} : N \to \mathbb{R}$. -/
theorem isIncentiveCompatible_interpolatedGrovesPayment
    {B : N → Finset (Finset M)} (Θ : Set (N → Finset M → ℝ))
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ v, IsEfficientAllocation B v (S_rule v)) (t : N → ℝ) :
    IsIncentiveCompatible S_rule (interpolatedGrovesPayment B Θ S_rule t) :=
  isIncentiveCompatible_grovesPayment hEff (h := interpolatedGrovesPivot B Θ t)
    fun v i v_i' ↦ interpolatedGrovesPivot_update_self B Θ t i v v_i'

omit [DecidableEq M] in
/-- For $t_i \in [0, 1]$ and non-negative valuations in $\bTheta$, the interpolated Groves
mechanism produces payments between VCG and WT and is therefore individually rational on
$\bTheta$. -/
theorem isIndividuallyRationalOn_interpolatedGrovesPayment
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} (hΘ : ∀ v ∈ Θ, IsNonnegValuationMap v)
    {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ v, IsEfficientAllocation B v (S_rule v))
    {t : N → ℝ} (ht : ∀ i : N, t i ∈ Set.Icc (0 : ℝ) 1) :
    IsIndividuallyRationalOn Θ S_rule (interpolatedGrovesPayment B Θ S_rule t) := by
  rw [isIndividuallyRationalOn_iff]
  intro v hv i
  rw [sub_nonneg, interpolatedGrovesPayment_eq]
  have hnonneg : ∀ v_tilde ∈ projectedTypeSpace Θ v i, ∀ S ∈ B i, 0 ≤ v_tilde S :=
    fun v_tilde hv_tilde S _ ↦ by
      simpa only [update_self] using
        (isNonnegValuationMap_iff.mp (hΘ _ (mem_projectedTypeSpace_iff.mp hv_tilde)) i).nonneg S
  have hbdd := bddBelow_wtPivot_image_of_nonneg h0 hnonneg
  have hwt_le := wtPayment_le_valuation hv (hEff v) hbdd
  have hvcg_le := vcgPayment_le_wtPayment h0 (S_rule v)
    ⟨v i, self_mem_projectedTypeSpace hv i⟩ hnonneg
  have hti := ht i
  nlinarith [hti.1, hti.2]

/-- Exact characterization of when a non-negative perturbation
$\big(\vec{p}^{\mathrm{WT}}_{W \cap C'} - \vec{\varepsilon}, \vec{p}^{\mathrm{WT}}_{W \setminus
C'}\big)$ belongs to $\mathsf{Core}(\vec{v})$: if $\vec{p}^{\mathrm{WT}}(\vec{v}) \in
\mathsf{Core}(\vec{v})$ and $\varepsilon_i \ge 0$ for all $i \in W \cap C'$, then the perturbed
price vector lies in $\mathsf{Core}(\vec{v})$ if and only if
$\sum_{i \in (W \setminus C) \cap C'} \varepsilon_i \le s(C)$ for every coalition
$C \subseteq N$. -/
theorem perturbedWTPayment_mem_corePolytope_iff
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_star : N → Finset M}
    (hcore : wtPayment B Θ v S_star ∈ corePolytope B v S_star)
    {C' : Finset N} {ε : N → ℝ}
    (hε : ∀ i ∈ winningBidders S_star ∩ C', 0 ≤ ε i) :
    perturbedWTPayment B Θ v S_star C' ε ∈ corePolytope B v S_star ↔
      ∀ C : Finset N, ∑ i ∈ (winningBidders S_star \ C) ∩ C', ε i ≤
        coreSlack B Θ v S_star C := by
  have hsum_eq : ∀ C : Finset N,
      ∑ i ∈ winningBidders S_star \ C, perturbedWTPayment B Θ v S_star C' ε i =
        (∑ i ∈ winningBidders S_star \ C, wtPayment B Θ v S_star i) -
          ∑ i ∈ (winningBidders S_star \ C) ∩ C', ε i := by
    intro C
    have h1 : ∑ i ∈ winningBidders S_star \ C, perturbedWTPayment B Θ v S_star C' ε i =
        ∑ i ∈ winningBidders S_star \ C,
          (wtPayment B Θ v S_star i - if i ∈ C' then ε i else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiW : i ∈ winningBidders S_star := (Finset.mem_sdiff.mp hi).1
      by_cases hiC' : i ∈ C'
      · simp only [perturbedWTPayment_def, Finset.mem_inter, hiW, hiC', and_self, ↓reduceIte]
      · simp only [perturbedWTPayment_def, Finset.mem_inter, hiW, hiC', and_false, ↓reduceIte,
          sub_zero]
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
  refine ⟨fun hp C ↦ ?_, fun hslack ↦ mem_corePolytope_iff.mpr ⟨fun C ↦ ?_, fun i hi ↦ ?_⟩⟩
  · have hC := (mem_corePolytope_iff.mp hp).1 C
    rw [hsum_eq C] at hC
    rw [coreSlack_def]
    linarith
  · have hC := hslack C
    rw [hsum_eq C]
    rw [coreSlack_def] at hC
    linarith
  · have hir := (mem_corePolytope_iff.mp hcore).2 i hi
    by_cases hiC' : i ∈ C'
    · have himem : i ∈ winningBidders S_star ∩ C' := Finset.mem_inter.mpr ⟨hi, hiC'⟩
      rw [perturbedWTPayment_of_mem himem]
      linarith [hε i himem]
    · have hinot : i ∉ winningBidders S_star ∩ C' :=
        fun h ↦ hiC' (Finset.mem_inter.mp h).2
      rw [perturbedWTPayment_of_notMem hinot]
      exact hir

/-- Every non-negative perturbation $\big(\vec{p}^{\mathrm{WT}}_{W \cap C'} - \vec{\varepsilon},
\vec{p}^{\mathrm{WT}}_{W \setminus C'}\big) \in \mathsf{Core}(\vec{v})$ is attained at $\vec{v}$ by
the interpolated Groves mechanism `interpolatedGrovesPayment` with parameters
$\vec{t} = ((t_i)_{i \in W \cap C'}, \vec{0})$ satisfying $t_i \in [0, 1]$. -/
theorem exists_interpolatedGrovesPayment_eq_of_mem_corePolytope
    {B : N → Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {S_rule : (N → Finset M → ℝ) → N → Finset M}
    {S_star : N → Finset M} (hSv : S_rule v = S_star)
    {C' : Finset N} {ε : N → ℝ}
    (hε : ∀ i ∈ winningBidders S_star ∩ C', 0 ≤ ε i)
    (hp : perturbedWTPayment B Θ v S_star C' ε ∈ corePolytope B v S_star) :
    ∃ t : N → ℝ,
      (∀ i : N, t i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i ∉ winningBidders S_star ∩ C', t i = 0) ∧
      ∀ i : N, interpolatedGrovesPayment B Θ S_rule t v i =
        perturbedWTPayment B Θ v S_star C' ε i := by
  let t : N → ℝ := fun i ↦
    if i ∈ winningBidders S_star ∩ C' then
      if wtPayment B Θ v S_star i - vcgPayment B v S_star i = 0 then 0
      else ε i / (wtPayment B Θ v S_star i - vcgPayment B v S_star i)
    else 0
  have hbound : ∀ i ∈ winningBidders S_star ∩ C',
      ε i ≤ wtPayment B Θ v S_star i - vcgPayment B v S_star i := by
    intro i hi
    have hiW : i ∈ winningBidders S_star := (Finset.mem_inter.mp hi).1
    have hvcg := vcgPayment_le_of_mem_corePolytope hp hiW
    rw [perturbedWTPayment_of_mem hi] at hvcg
    linarith
  refine ⟨t, fun i ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_⟩
  · dsimp [t]
    split_ifs with hi hzero
    · exact ⟨le_rfl, zero_le_one⟩
    · have hge := (hε i hi).trans (hbound i hi)
      have hpos : 0 < wtPayment B Θ v S_star i - vcgPayment B v S_star i :=
        lt_of_le_of_ne hge (Ne.symm hzero)
      exact ⟨div_nonneg (hε i hi) (le_of_lt hpos), (div_le_one hpos).mpr (hbound i hi)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · dsimp [t]; rw [ite_eq_right]; exact fun h ↦ absurd h hi
  · rw [interpolatedGrovesPayment_eq, hSv]
    by_cases hi : i ∈ winningBidders S_star ∩ C'
    · rw [perturbedWTPayment_of_mem hi]
      dsimp [t]
      rw [ite_eq_left]
      · by_cases hzero : wtPayment B Θ v S_star i - vcgPayment B v S_star i = 0
        · rw [ite_eq_left]
          · simp only [zero_mul, sub_zero]
            have h1 := hε i hi
            have h2 := hbound i hi
            linarith
          · exact hzero
        · rw [ite_eq_right]
          · rw [div_mul_cancel₀ _ hzero]
          · exact hzero
      · exact hi
    · rw [perturbedWTPayment_of_notMem hi]
      dsimp [t]
      rw [ite_eq_right]
      · simp only [zero_mul, sub_zero]
      · exact hi

/-- Sufficient coalitional-slack condition for core membership and Groves attainment: when
$\vec{p}^{\mathrm{WT}}(\vec{v}) \in \mathsf{Core}(\vec{v})$, for any subset of bidders
$C' \subseteq N$ and any non-negative perturbation $\vec{\varepsilon} \in \mathbb{R}_{\ge 0}^{W
\cap C'}$ whose $\ell_1$-norm $\sum_{i \in W \cap C'} \varepsilon_i$ is bounded by the slack $s(C)$
of every core constraint $C \subseteq N$ overlapping $W \cap C'$ (i.e. $(W \setminus C) \cap C'
\neq \emptyset$), the price vector
$\big(\vec{p}^{\mathrm{WT}}_{W \cap C'} - \vec{\varepsilon}, \vec{p}^{\mathrm{WT}}_{W \setminus
C'}\big)$ lies in $\mathsf{Core}(\vec{v})$ and is attained at $\vec{v}$ by an incentive-compatible,
individually rational Groves mechanism. -/
theorem perturbedWTPayment_mem_corePolytope_and_attainable_of_sum_le
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} (hΘ : ∀ w ∈ Θ, IsNonnegValuationMap w)
    {v : N → Finset M → ℝ} {S_rule : (N → Finset M → ℝ) → N → Finset M}
    (hEff : ∀ w, IsEfficientAllocation B w (S_rule w))
    {S_star : N → Finset M} (hSv : S_rule v = S_star)
    (hcore : wtPayment B Θ v S_star ∈ corePolytope B v S_star)
    {C' : Finset N} {ε : N → ℝ}
    (hε : ∀ i ∈ winningBidders S_star ∩ C', 0 ≤ ε i)
    (hsum : ∀ C : Finset N, ((winningBidders S_star \ C) ∩ C').Nonempty →
      ∑ i ∈ winningBidders S_star ∩ C', ε i ≤ coreSlack B Θ v S_star C) :
    perturbedWTPayment B Θ v S_star C' ε ∈ corePolytope B v S_star ∧
      ∃ t : N → ℝ,
        (∀ i : N, t i ∈ Set.Icc (0 : ℝ) 1) ∧
        IsIncentiveCompatible S_rule (interpolatedGrovesPayment B Θ S_rule t) ∧
        IsIndividuallyRationalOn Θ S_rule (interpolatedGrovesPayment B Θ S_rule t) ∧
        ∀ i : N, interpolatedGrovesPayment B Θ S_rule t v i =
          perturbedWTPayment B Θ v S_star C' ε i := by
  have hp : perturbedWTPayment B Θ v S_star C' ε ∈ corePolytope B v S_star := by
    rw [perturbedWTPayment_mem_corePolytope_iff hcore hε]
    intro C
    by_cases hne : ((winningBidders S_star \ C) ∩ C').Nonempty
    · refine le_trans ?_ (hsum C hne)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ ↦ hε i hi
      intro i hi
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).1,
        (Finset.mem_inter.mp hi).2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact coreSlack_nonneg_of_mem_corePolytope hcore C
  obtain ⟨t, ht, _, heq⟩ := exists_interpolatedGrovesPayment_eq_of_mem_corePolytope hSv hε hp
  exact ⟨hp, t, ht, isIncentiveCompatible_interpolatedGrovesPayment Θ hEff t,
    isIndividuallyRationalOn_interpolatedGrovesPayment h0 hΘ hEff ht, heq⟩

/-- Concrete 2-bidder (`Fin 2`), 2-item (`Fin 2`) counterexample demonstrating that bounding
$\sum_{i \in W \cap C'} \varepsilon_i$ solely by $s(C')$ does not preserve membership in
$\mathsf{Core}(\vec{v})$: bidder 0 bids $10$ on $\{0\}$ with type space $[5, 10]$
($p_0^{\mathrm{WT}} = 5$, $p_0^{\mathrm{VCG}} = 0$) and bidder 1 bids $10$ on $\{1\}$ with type
space $\{10\}$ ($p_1^{\mathrm{WT}} = 10$, $p_1^{\mathrm{VCG}} = 0$). Then $\bTheta$ is closed and
convex, $\vec{v} \in \bTheta$ is normalized and non-negative, $\vec{p}^{\mathrm{WT}}(\vec{v}) =
(5, 10) \in \mathsf{Core}(\vec{v})$, every proper coalition $C \subsetneq N$ has strictly positive
slack $s(C) > 0$, and for $C' = \{0\}$ we have $s(C') = p_1^{\mathrm{WT}}(\vec{v}) = 10$, yet
choosing $\varepsilon_0 = 8 \in [0, s(C')]$ produces the perturbed price vector
$(\vec{p}^{\mathrm{WT}}_{W \cap C'} - \vec{\varepsilon}, \vec{p}^{\mathrm{WT}}_{W \setminus C'}) =
(-3, 10) \notin \mathsf{Core}(\vec{v})$. -/
theorem counterexample_theorem_3_1_unamended :
    let B : Fin 2 → Finset (Finset (Fin 2)) :=
      ![({∅, {0}} : Finset (Finset (Fin 2))), ({∅, {1}} : Finset (Finset (Fin 2)))]
    let v : Fin 2 → Finset (Fin 2) → ℝ :=
      fun i S ↦ if S = {i} then 10 else 0
    let Θ : Set (Fin 2 → Finset (Fin 2) → ℝ) :=
      {w | IsNonnegValuationMap w ∧
        (∀ S, S ≠ {0} → w 0 S = 0) ∧ 5 ≤ w 0 {0} ∧ w 0 {0} ≤ 10 ∧
        (∀ S, S ≠ {1} → w 1 S = 0) ∧ w 1 {1} = 10}
    let S_star : Fin 2 → Finset (Fin 2) := fun i ↦ {i}
    let C' : Finset (Fin 2) := {0}
    let ε : Fin 2 → ℝ := ![8, 0]
    IsClosed Θ ∧ Convex ℝ Θ ∧ v ∈ Θ ∧ IsNonnegValuationMap v ∧
      IsEfficientAllocation B v S_star ∧
      wtPayment B Θ v S_star ∈ corePolytope B v S_star ∧
      (∀ C : Finset (Fin 2), C ≠ Finset.univ → C ∉ bindingCoreCoalitions B Θ v S_star) ∧
      (∀ i ∈ winningBidders S_star ∩ C', 0 ≤ ε i) ∧
      ∑ i ∈ winningBidders S_star ∩ C', ε i ≤ coreSlack B Θ v S_star C' ∧
      perturbedWTPayment B Θ v S_star C' ε ∉ corePolytope B v S_star := by
  intro B v Θ S_star C' ε
  have hClosed : IsClosed Θ := by
    have h1 : IsClosed {w : Fin 2 → Finset (Fin 2) → ℝ | IsNonnegValuationMap w} := by
      have heq : {w : Fin 2 → Finset (Fin 2) → ℝ | IsNonnegValuationMap w} =
          ⋂ i : Fin 2, ({w | w i ∅ = 0} ∩ ⋂ S : Finset (Fin 2), {w | 0 ≤ w i S}) := by
        ext w; simp only [Set.mem_ofPred_eq, isNonnegValuationMap_iff, isNonnegValuation_iff,
          Set.mem_iInter, Set.mem_inter_iff]
      rw [heq]
      refine isClosed_iInter fun i ↦ IsClosed.inter ?_ (isClosed_iInter fun S ↦ ?_)
      · exact isClosed_eq ((continuous_apply ∅).comp (continuous_apply i)) continuous_const
      · exact isClosed_le continuous_const ((continuous_apply S).comp (continuous_apply i))
    have h2 : IsClosed {w : Fin 2 → Finset (Fin 2) → ℝ | ∀ S, S ≠ {0} → w 0 S = 0} := by
      have heq : {w : Fin 2 → Finset (Fin 2) → ℝ | ∀ S, S ≠ {0} → w 0 S = 0} =
          ⋂ S : Finset (Fin 2), ⋂ (_ : S ≠ {0}), {w | w 0 S = 0} := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [heq]
      refine isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((continuous_apply S).comp (continuous_apply 0)) continuous_const
    have h3 : IsClosed {w : Fin 2 → Finset (Fin 2) → ℝ | 5 ≤ w 0 {0}} :=
      isClosed_le continuous_const ((continuous_apply {0}).comp (continuous_apply 0))
    have h4 : IsClosed {w : Fin 2 → Finset (Fin 2) → ℝ | w 0 {0} ≤ 10} :=
      isClosed_le ((continuous_apply {0}).comp (continuous_apply 0)) continuous_const
    have h5 : IsClosed {w : Fin 2 → Finset (Fin 2) → ℝ | ∀ S, S ≠ {1} → w 1 S = 0} := by
      have heq : {w : Fin 2 → Finset (Fin 2) → ℝ | ∀ S, S ≠ {1} → w 1 S = 0} =
          ⋂ S : Finset (Fin 2), ⋂ (_ : S ≠ {1}), {w | w 1 S = 0} := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [heq]
      refine isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((continuous_apply S).comp (continuous_apply 1)) continuous_const
    have h6 : IsClosed {w : Fin 2 → Finset (Fin 2) → ℝ | w 1 {1} = 10} :=
      isClosed_eq ((continuous_apply {1}).comp (continuous_apply 1)) continuous_const
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  have hConvex : Convex ℝ Θ := by
    rintro x ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ y ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ a b ha hb hab
    refine ⟨isNonnegValuationMap_iff.mpr fun i ↦ isNonnegValuation_iff.mpr ⟨?_, fun S ↦ ?_⟩,
      fun S hS ↦ ?_, ?_, ?_, fun S hS ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        (isNonnegValuationMap_iff.mp hx1 i).empty,
        (isNonnegValuationMap_iff.mp hy1 i).empty, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha ((isNonnegValuationMap_iff.mp hx1 i).nonneg S))
        (mul_nonneg hb ((isNonnegValuationMap_iff.mp hy1 i).nonneg S))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx2 S hS, hy2 S hS, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb,
        show (a + b) * 5 = 5 by rw [hab, one_mul]]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left hx4 ha, mul_le_mul_of_nonneg_left hy4 hb,
        show (a + b) * 10 = 10 by rw [hab, one_mul]]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx5 S hS, hy5 S hS, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx6, hy6]
      linarith
  have hvNonneg : IsNonnegValuationMap v := by
    rw [isNonnegValuationMap_iff]
    intro i
    rw [isNonnegValuation_iff]
    refine ⟨?_, fun S ↦ ?_⟩
    · dsimp [v]
    · dsimp [v]; split_ifs <;> norm_num
  have hvΘ : v ∈ Θ := by
    refine ⟨hvNonneg, fun S hS ↦ ?_, ?_, ?_, fun S hS ↦ ?_, ?_⟩
    · dsimp [v]; rw [ite_eq_right]; exact fun h ↦ absurd h hS
    · dsimp [v]; norm_num
    · dsimp [v]; norm_num
    · dsimp [v]; rw [ite_eq_right]; exact fun h ↦ absurd h hS
    · dsimp [v]
  have hS_feas : S_star ∈ feasibleAllocations B := by
    rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · decide
      · decide
      · exact False.elim (hij rfl)
  have hS_eff : IsEfficientAllocation B v S_star := by
    rw [isEfficientAllocation_iff]
    refine ⟨hS_feas, fun S hS ↦ ?_⟩
    rw [allocationWelfare_def, allocationWelfare_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : v 0 (S 0) ≤ v 0 (S_star 0) := by
      dsimp [v, S_star]; split_ifs <;> norm_num
    have h1 : v 1 (S 1) ≤ v 1 (S_star 1) := by
      dsimp [v, S_star]; split_ifs <;> norm_num
    linarith
  have h0B : ∀ j : Fin 2, ∅ ∈ B j := by intro j; fin_cases j <;> decide
  have hwel_v : efficientWelfare B v = 20 := by
    rw [← hS_eff.allocationWelfare_eq, allocationWelfare_def, Fin.sum_univ_two]
    dsimp [v, S_star]; norm_num
  have hwel_C0 : efficientWelfare B (restrictValuations {0} v) = 10 := by
    let S0 : Fin 2 → Finset (Fin 2) := ![{0}, ∅]
    have hS0 : IsEfficientAllocation B (restrictValuations {0} v) S0 := by
      rw [isEfficientAllocation_iff, mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
      refine ⟨⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_⟩, fun S _ ↦ ?_⟩
      · fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · decide
        · decide
        · exact False.elim (hij rfl)
      · rw [allocationWelfare_restrictValuations, allocationWelfare_restrictValuations,
          coalitionWelfare_def, coalitionWelfare_def, Finset.sum_singleton, Finset.sum_singleton]
        dsimp [v, S0]; split_ifs <;> norm_num
    rw [← hS0.allocationWelfare_eq, allocationWelfare_restrictValuations,
      coalitionWelfare_def, Finset.sum_singleton]
    dsimp [v, S0]
  have hwel_C1 : efficientWelfare B (restrictValuations {1} v) = 10 := by
    let S1 : Fin 2 → Finset (Fin 2) := ![∅, {1}]
    have hS1 : IsEfficientAllocation B (restrictValuations {1} v) S1 := by
      rw [isEfficientAllocation_iff, mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
      refine ⟨⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_⟩, fun S _ ↦ ?_⟩
      · fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · decide
        · decide
        · exact False.elim (hij rfl)
      · rw [allocationWelfare_restrictValuations, allocationWelfare_restrictValuations,
          coalitionWelfare_def, coalitionWelfare_def, Finset.sum_singleton, Finset.sum_singleton]
        dsimp [v, S1]; split_ifs <;> norm_num
    rw [← hS1.allocationWelfare_eq, allocationWelfare_restrictValuations,
      coalitionWelfare_def, Finset.sum_singleton]
    dsimp [v, S1]
  have hwel_empty : efficientWelfare B (restrictValuations ∅ v) = 0 := by
    have hSe : IsEfficientAllocation B (restrictValuations ∅ v) (fun _ ↦ ∅) := by
      rw [isEfficientAllocation_iff, mem_feasibleAllocations_iff]
      refine ⟨isFeasibleAllocation_empty h0B, fun S _ ↦ ?_⟩
      rw [allocationWelfare_restrictValuations, allocationWelfare_restrictValuations,
        coalitionWelfare_def, coalitionWelfare_def, Finset.sum_empty, Finset.sum_empty]
    rw [← hSe.allocationWelfare_eq, allocationWelfare_restrictValuations,
      coalitionWelfare_def, Finset.sum_empty]
  have hwt0 : wtPayment B Θ v S_star 0 = 5 := by
    have hpivot : wtPivot B Θ v 0 = 15 := by
      let v_min : Finset (Fin 2) → ℝ := fun S ↦ if S = {0} then 5 else 0
      have hv_min : v_min ∈ projectedTypeSpace Θ v 0 := by
        rw [mem_projectedTypeSpace_iff]
        refine ⟨isNonnegValuationMap_iff.mpr fun i ↦ ?_, fun S hS ↦ ?_, ?_, ?_,
          fun S hS ↦ ?_, ?_⟩
        · fin_cases i
          · change IsNonnegValuation (update v 0 v_min 0)
            rw [update_self, isNonnegValuation_iff]; refine ⟨?_, fun S ↦ ?_⟩
            · dsimp [v_min]
            · dsimp [v_min]; split_ifs <;> norm_num
          · change IsNonnegValuation (update v 0 v_min 1)
            rw [update_of_ne (by decide)]; exact isNonnegValuationMap_iff.mp hvNonneg 1
        · rw [update_self]; dsimp [v_min]; rw [ite_eq_right]; exact fun h ↦ absurd h hS
        · rw [update_self]; dsimp [v_min]; norm_num
        · rw [update_self]; dsimp [v_min]; norm_num
        · rw [update_of_ne (by decide)]; dsimp [v]; rw [ite_eq_right]; exact fun h ↦ absurd h hS
        · rw [update_of_ne (by decide)]; dsimp [v]
      have hwel_min : efficientWelfare B (Function.update v 0 v_min) = 15 := by
        have hSmin : IsEfficientAllocation B (Function.update v 0 v_min) S_star := by
          rw [isEfficientAllocation_iff]
          refine ⟨hS_feas, fun S _ ↦ ?_⟩
          rw [allocationWelfare_def, allocationWelfare_def, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
          have h0 : v_min (S 0) ≤ v_min (S_star 0) := by
            dsimp [v_min, S_star]; split_ifs <;> norm_num
          have h1 : v 1 (S 1) ≤ v 1 (S_star 1) := by
            dsimp [v, S_star]; split_ifs <;> norm_num
          linarith
        rw [← hSmin.allocationWelfare_eq, allocationWelfare_def, Fin.sum_univ_two]
        simp only [update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
        dsimp [v_min, v, S_star]; norm_num
      rw [wtPivot_def]
      refine le_antisymm ?_ ?_
      · rw [← hwel_min]
        refine csInf_le ⟨0, ?_⟩ ⟨v_min, hv_min, rfl⟩
        rintro _ ⟨w_i, hw_i, rfl⟩
        exact efficientWelfare_nonneg h0B (mem_projectedTypeSpace_iff.mp hw_i).1
      · refine le_csInf ⟨15, v_min, hv_min, hwel_min⟩ ?_
        rintro _ ⟨w_i, hw_i, rfl⟩
        have h15 : 15 ≤ allocationWelfare (Function.update v 0 w_i) S_star := by
          rw [allocationWelfare_def, Fin.sum_univ_two]
          simp only [update_self, update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
          have hw0 : 5 ≤ w_i {0} := by
            have h := (mem_projectedTypeSpace_iff.mp hw_i).2.2.1
            simpa only [update_self] using h
          dsimp [v, S_star]
          linarith
        exact h15.trans (allocationWelfare_le_efficientWelfare _ hS_feas)
    have hwithout : allocationWelfareWithout 0 v S_star = 10 := by
      rw [allocationWelfareWithout_def]
      have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
      rw [herase, Finset.sum_singleton]
      dsimp [v, S_star]
    rw [wtPayment_def, hpivot, hwithout]
    norm_num
  have hwt1 : wtPayment B Θ v S_star 1 = 10 := by
    have hpivot : wtPivot B Θ v 1 = 20 := by
      have hv1 : v 1 ∈ projectedTypeSpace Θ v 1 := self_mem_projectedTypeSpace hvΘ 1
      have hne1 : (projectedTypeSpace Θ v 1).Nonempty := ⟨v 1, hv1⟩
      rw [wtPivot_def]
      refine le_antisymm ?_ ?_
      · rw [← hwel_v]
        refine le_trans (csInf_le ⟨0, ?_⟩ ⟨v 1, hv1, rfl⟩) ?_
        · rintro _ ⟨w_i, hw_i, rfl⟩
          exact efficientWelfare_nonneg h0B (mem_projectedTypeSpace_iff.mp hw_i).1
        · exact le_of_eq (by dsimp only; rw [update_eq_self])
      · refine le_csInf (hne1.image _) ?_
        rintro _ ⟨w_i, hw_i, rfl⟩
        have h20 : 20 ≤ allocationWelfare (Function.update v 1 w_i) S_star := by
          rw [allocationWelfare_def, Fin.sum_univ_two]
          simp only [update_self, update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
          have hw1 : w_i {1} = 10 := by
            have h := (mem_projectedTypeSpace_iff.mp hw_i).2.2.2.2.2
            simpa only [update_self] using h
          dsimp [v, S_star]
          linarith
        exact h20.trans (allocationWelfare_le_efficientWelfare _ hS_feas)
    have hwithout : allocationWelfareWithout 1 v S_star = 10 := by
      rw [allocationWelfareWithout_def]
      have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
      rw [herase, Finset.sum_singleton]
      dsimp [v, S_star]
    rw [wtPayment_def, hpivot, hwithout]
    norm_num
  have hW : winningBidders S_star = Finset.univ := by
    ext i
    simp only [mem_winningBidders_iff, Finset.mem_univ, iff_true]
    dsimp [S_star]
    exact Finset.singleton_ne_empty i
  have hcoal_0 : coalitionWelfare {0} v S_star = 10 := by
    rw [coalitionWelfare_def, Finset.sum_singleton]; dsimp [v, S_star]
  have hcoal_1 : coalitionWelfare {1} v S_star = 10 := by
    rw [coalitionWelfare_def, Finset.sum_singleton]; dsimp [v, S_star]
  have hcoal_empty : coalitionWelfare ∅ v S_star = 0 := by
    rw [coalitionWelfare_def, Finset.sum_empty]
  have hcoal_univ : coalitionWelfare Finset.univ v S_star = 20 := by
    rw [coalitionWelfare_def, ← allocationWelfare_def, hS_eff.allocationWelfare_eq, hwel_v]
  have hC_cases : ∀ C : Finset (Fin 2),
      C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by
    have hall : ∀ C ∈ (Finset.univ : Finset (Fin 2)).powerset,
        C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by decide
    exact fun C ↦ hall C (Finset.mem_powerset.mpr (Finset.subset_univ C))
  have hslack_empty : coreSlack B Θ v S_star ∅ = 15 := by
    rw [coreSlack_def, hW, Finset.sdiff_empty, Fin.sum_univ_two, hwt0, hwt1,
      hwel_empty, hcoal_empty]
    norm_num
  have hslack_0 : coreSlack B Θ v S_star {0} = 10 := by
    have hsdiff : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
    rw [coreSlack_def, hW, hsdiff, Finset.sum_singleton, hwt1, hwel_C0, hcoal_0]
    norm_num
  have hslack_1 : coreSlack B Θ v S_star {1} = 5 := by
    have hsdiff : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
    rw [coreSlack_def, hW, hsdiff, Finset.sum_singleton, hwt0, hwel_C1, hcoal_1]
    norm_num
  have hwt_core : wtPayment B Θ v S_star ∈ corePolytope B v S_star := by
    rw [mem_corePolytope_iff]
    refine ⟨fun C ↦ ?_, fun i _ ↦ ?_⟩
    · have hsc : 0 ≤ coreSlack B Θ v S_star C := by
        rcases hC_cases C with rfl | rfl | rfl | rfl
        · rw [hslack_empty]; norm_num
        · rw [hslack_0]; norm_num
        · rw [hslack_1]; norm_num
        · rw [coreSlack_univ_eq_zero hS_eff]
      rw [coreSlack_def] at hsc
      linarith
    · fin_cases i
      · change 0 ≤ v 0 (S_star 0) - wtPayment B Θ v S_star 0
        rw [hwt0]; dsimp [v, S_star]; norm_num
      · change 0 ≤ v 1 (S_star 1) - wtPayment B Θ v S_star 1
        rw [hwt1]; dsimp [v, S_star]; norm_num
  have hnot_binding : ∀ C : Finset (Fin 2), C ≠ Finset.univ →
      C ∉ bindingCoreCoalitions B Θ v S_star := by
    intro C hCne
    rw [mem_bindingCoreCoalitions_iff]
    rcases hC_cases C with rfl | rfl | rfl | rfl
    · rw [hslack_empty]; norm_num
    · rw [hslack_0]; norm_num
    · rw [hslack_1]; norm_num
    · exact False.elim (hCne rfl)
  have hWC' : winningBidders S_star ∩ C' = {0} := by
    rw [hW]; decide
  have hε_nonneg : ∀ i ∈ winningBidders S_star ∩ C', 0 ≤ ε i := by
    rw [hWC']
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    dsimp [ε]; norm_num
  have hε_le_slack : ∑ i ∈ winningBidders S_star ∩ C', ε i ≤
      coreSlack B Θ v S_star C' := by
    rw [hWC', Finset.sum_singleton]
    dsimp [C', ε]
    rw [hslack_0]
    norm_num
  have hnot_core_pert : perturbedWTPayment B Θ v S_star C' ε ∉ corePolytope B v S_star := by
    intro hmem
    have hC1 := (mem_corePolytope_iff.mp hmem).1 {1}
    have hsdiff : winningBidders S_star \ {1} = {0} := by
      rw [hW]; decide
    rw [hsdiff, Finset.sum_singleton, hwel_C1, hcoal_1] at hC1
    have h0mem : (0 : Fin 2) ∈ winningBidders S_star ∩ C' := by
      rw [hWC']; exact Finset.mem_singleton_self 0
    rw [perturbedWTPayment_of_mem h0mem, hwt0] at hC1
    dsimp [ε] at hC1
    norm_num at hC1
  exact ⟨hClosed, hConvex, hvΘ, hvNonneg, hS_eff, hwt_core, hnot_binding,
    hε_nonneg, hε_le_slack, hnot_core_pert⟩

end ImpossibilityPartTwo

end Papers.arxiv_2505_13680
