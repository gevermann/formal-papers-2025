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

public import Papers.arxiv_2505_13680.WeakestTypeAuction
public import Papers.arxiv_2505_13680.WinnerDetermination

import Mathlib.Tactic.Linarith

/-!
# Formulations and Constraint Generation for Weakest-Type Computation

This module formalizes Section 5.2 ("Formulations and Constraint Generation for WT Computation")
of Siddharth Prasad, Maria-Florina Balcan, and Tuomas Sandholm, *"Weakest Bidder Types and New
Core-Selecting Combinatorial Auctions"* (`arXiv:2505.13680v1`, lines 265–306):

1. **Constrained bundle domains $\Gamma(\widetilde{B}_i, \vec{B}_{-i})$ (lines 267–269)**:
   defines `constrainedBidDomains B i B_tilde_i := Function.update B i B_tilde_i`, proves welfare
   preservation when $w_i$ vanishes outside $\widetilde{B}_i$
   (`efficientWelfare_constrainedBidDomains_eq`), and proves invariance of `wtPivot` when
   $\emptyset \in \widetilde{B}_i \subseteq B_i$ and $\Theta_i(\vec{v}_{-i})$ is closed under
   zeroing out bids outside $\widetilde{B}_i$ (`wtPivot_constrainedBidDomains_eq`).
2. **Balcan–Prasad–Sandholm `(BPS)` formulation (`\label{eq:wc-bps}`, lines 273–282)**:
   defines restricted feasibility `IsBPSFeasibleOn`, full constrained-domain feasibility
   `IsBPSFeasible`, and optimal values `bpsOptValueOn` / `bpsOptValue`, proves exact equivalence
   to `wtPivot` (`bpsOptValue_eq_wtPivot_constrained`, `bpsOptValue_eq_wtPivot`), characterizes
   the winner-determination separation oracle (`bps_separation_oracle_iff`,
   `bps_violated_constraint_of_lt`), proves single-step termination soundness
   (`bps_cg_sound_and_terminates`), and proves finite multi-step constraint-generation termination
   (`exists_bps_cg_termination`).
3. **Bikhchandani–Ostroy `(BO)` formulation (`\label{eq:wc-bo}`, lines 288–300)**:
   defines `IsBOFeasibleOn` and `IsBOFeasible` explicitly over $\widetilde{B}_i$ and $B_j$
   ($j \neq i$) via `constrainedBidDomains B i B_tilde_i` and
   $\Gamma(\widetilde{B}_i, \vec{B}_{-i})$, proves equivalence to `wtPivot`
   (`boOptValue_eq_wtPivot_constrained`, `boOptValue_eq_wtPivot`), characterizes the separation
   oracle on supporting prices $\widehat{p}_j(S)$
   (`bo_separation_oracle_iff`, `bo_violated_constraint_of_lt`), and proves finite multi-step
   constraint-generation termination (`exists_bo_cg_termination`).
4. **Finite type-space specialization (line 305)**:
   `wtPivot_eq_finset_inf'_of_finite_typeSpace`.

(Section 6 core-selecting rules, quadratic programming `QP(r)` / `LP`, and Day–Sandholm
core-constraint generation live in `Papers.arxiv_2505_13680.CoreSelection` and
`Papers.arxiv_2505_13680.CoreConstraintGeneration`.)

## Main declarations

- `Papers.arxiv_2505_13680.constrainedBidDomains`,
  `Papers.arxiv_2505_13680.efficientWelfare_constrainedBidDomains_eq`,
  `Papers.arxiv_2505_13680.wtPivot_constrainedBidDomains_eq`,
  `Papers.arxiv_2505_13680.finite_cg_trace_terminates`,
  `Papers.arxiv_2505_13680.cg_iteration_count_le`.
- `Papers.arxiv_2505_13680.IsBPSFeasibleOn`,
  `Papers.arxiv_2505_13680.IsBPSFeasible`,
  `Papers.arxiv_2505_13680.bpsOptValueOn`,
  `Papers.arxiv_2505_13680.bpsOptValue`,
  `Papers.arxiv_2505_13680.bpsOptValue_eq_wtPivot_constrained`,
  `Papers.arxiv_2505_13680.bpsOptValue_eq_wtPivot`,
  `Papers.arxiv_2505_13680.bps_separation_oracle_iff`,
  `Papers.arxiv_2505_13680.bps_violated_constraint_of_lt`,
  `Papers.arxiv_2505_13680.bps_cg_sound_and_terminates`,
  `Papers.arxiv_2505_13680.exists_bps_cg_termination`.
- `Papers.arxiv_2505_13680.IsBOFeasibleOn`,
  `Papers.arxiv_2505_13680.IsBOFeasible`,
  `Papers.arxiv_2505_13680.boOptValueOn`,
  `Papers.arxiv_2505_13680.boOptValue`,
  `Papers.arxiv_2505_13680.boOptValue_eq_wtPivot_constrained`,
  `Papers.arxiv_2505_13680.boOptValue_eq_wtPivot`,
  `Papers.arxiv_2505_13680.bo_separation_oracle_iff`,
  `Papers.arxiv_2505_13680.bo_violated_constraint_of_lt`,
  `Papers.arxiv_2505_13680.bo_cg_sound_and_terminates`,
  `Papers.arxiv_2505_13680.exists_bo_cg_termination`.
- `Papers.arxiv_2505_13680.wtPivot_eq_finset_inf'_of_finite_typeSpace`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2505.13680v1`, Section 5.2,
lines 265–306):
- Constrained bundle domains $\Gamma(\widetilde{B}_i, \vec{B}_{-i})$ (lines 267–269):
  `constrainedBidDomains`, `efficientWelfare_constrainedBidDomains_eq`,
  `wtPivot_constrainedBidDomains_eq`.
- Balcan–Prasad–Sandholm `(BPS)` formulation (`\label{eq:wc-bps}`, lines 273–282):
  `IsBPSFeasibleOn`, `IsBPSFeasible`, `bpsOptValueOn`, `bpsOptValue`,
  `bpsOptValue_eq_wtPivot_constrained`, `bpsOptValue_eq_wtPivot`, `bps_separation_oracle_iff`,
  `bps_violated_constraint_of_lt`, `bps_cg_sound_and_terminates`, `exists_bps_cg_termination`.
- Bikhchandani–Ostroy `(BO)` formulation (`\label{eq:wc-bo}`, lines 288–300):
  `IsBOFeasibleOn`, `IsBOFeasible`, `boOptValueOn`, `boOptValue`,
  `boOptValue_eq_wtPivot_constrained`, `boOptValue_eq_wtPivot`, `bo_separation_oracle_iff`,
  `bo_violated_constraint_of_lt`, `bo_cg_sound_and_terminates`, `exists_bo_cg_termination`.
- Finite type-space specialization (line 305): `wtPivot_eq_finset_inf'_of_finite_typeSpace`.

## Formalization Notes

None in Section 5.2.
-/

public section

namespace Papers.arxiv_2505_13680

open Function

/-! ### 1. Constrained bundle domains and generic finite constraint-generation termination -/

section ConstrainedDomainsAndCGCore

variable {N M : Type*} [DecidableEq N]

/-- The constrained bid-domain tuple $(\widetilde{B}_i, \vec{B}_{-i})$ replacing bidder $i$'s
XOR bundle domain $B_i$ with $\widetilde{B}_i$. -/
def constrainedBidDomains (B : N → Finset (Finset M)) (i : N)
    (B_tilde_i : Finset (Finset M)) : N → Finset (Finset M) :=
  Function.update B i B_tilde_i

/-- Definitional equality for `constrainedBidDomains`. -/
theorem constrainedBidDomains_def (B : N → Finset (Finset M)) (i : N)
    (B_tilde_i : Finset (Finset M)) :
    constrainedBidDomains B i B_tilde_i = Function.update B i B_tilde_i := by rfl

/-- Evaluation of `constrainedBidDomains` at bidder $i$. -/
@[simp]
theorem constrainedBidDomains_self (B : N → Finset (Finset M)) (i : N)
    (B_tilde_i : Finset (Finset M)) :
    constrainedBidDomains B i B_tilde_i i = B_tilde_i := by
  simp only [constrainedBidDomains_def, update_self]

/-- Evaluation of `constrainedBidDomains` at any bidder $j \neq i$. -/
theorem constrainedBidDomains_of_ne (B : N → Finset (Finset M)) {i j : N} (hji : j ≠ i)
    (B_tilde_i : Finset (Finset M)) :
    constrainedBidDomains B i B_tilde_i j = B j := by
  simp only [constrainedBidDomains_def, update_of_ne hji]

/-- Replacing `B i` with `B i` leaves the bid-domain tuple unchanged. -/
@[simp]
theorem constrainedBidDomains_eq_self (B : N → Finset (Finset M)) (i : N) :
    constrainedBidDomains B i (B i) = B := by
  simp only [constrainedBidDomains_def, update_eq_self]

/-- Whenever $\emptyset \in \widetilde{B}_i$ and $\emptyset \in B_j$ for all $j$, every bidder
has $\emptyset$ in `constrainedBidDomains B i B_tilde_i j`. -/
theorem empty_mem_constrainedBidDomains {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {i : N} {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i) :
    ∀ j : N, ∅ ∈ constrainedBidDomains B i B_tilde_i j := by
  intro j
  by_cases hj : j = i
  · subst hj; simp only [constrainedBidDomains_self, h0_tilde]
  · rw [constrainedBidDomains_of_ne B hj]; exact h0 j

/-- Any feasible allocation for $(\widetilde{B}_i, \vec{B}_{-i})$ is feasible for $\vec{B}$
whenever $\widetilde{B}_i \subseteq B_i$. -/
theorem feasibleAllocations_constrainedBidDomains_subset {B : N → Finset (Finset M)}
    {i : N} {B_tilde_i : Finset (Finset M)} (hsub : B_tilde_i ⊆ B i) :
    feasibleAllocations (constrainedBidDomains B i B_tilde_i) ⊆ feasibleAllocations B := by
  intro S_vec hS_vec
  rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff] at hS_vec ⊢
  obtain ⟨hSB, hdisj⟩ := hS_vec
  refine ⟨fun j ↦ ?_, hdisj⟩
  by_cases hj : j = i
  · subst hj; exact hsub (by simpa only [constrainedBidDomains_self] using hSB j)
  · rw [← constrainedBidDomains_of_ne B hj B_tilde_i]; exact hSB j

/-- Welfare equivalence on constrained domains: if $\emptyset \in \widetilde{B}_i \subseteq B_i$,
$w_i \ge 0$ on $B_i$, and $w_i(S) = 0$ for $S \notin \widetilde{B}_i$, then
$w_{(\widetilde{B}_i, \vec{B}_{-i})}(w_i, \vec{v}_{-i}) = w_{\vec{B}}(w_i, \vec{v}_{-i})$. -/
theorem efficientWelfare_constrainedBidDomains_eq [Fintype N]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j) {i : N}
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i) (hsub : B_tilde_i ⊆ B i)
    (v : N → Finset M → ℝ) {w_i : Finset M → ℝ} (hw_nn : ∀ S ∈ B i, 0 ≤ w_i S)
    (hw_zero : ∀ S ∉ B_tilde_i, w_i S = 0) :
    efficientWelfare (constrainedBidDomains B i B_tilde_i) (Function.update v i w_i) =
      efficientWelfare B (Function.update v i w_i) := by
  classical
  have h0' := empty_mem_constrainedBidDomains h0 (i := i) h0_tilde
  have hsub_feas := feasibleAllocations_constrainedBidDomains_subset (B := B) hsub
  refine le_antisymm ?_ ?_
  · obtain ⟨S_opt, hS_opt⟩ := exists_isEfficientAllocation h0' (Function.update v i w_i)
    rw [← hS_opt.allocationWelfare_eq]
    exact allocationWelfare_le_efficientWelfare _ (hsub_feas hS_opt.mem_feasibleAllocations)
  · obtain ⟨S_opt, hS_opt⟩ := exists_isEfficientAllocation h0 (Function.update v i w_i)
    have hS_opt_feas := mem_feasibleAllocations_iff.mp hS_opt.mem_feasibleAllocations
    let S_red : N → Finset M :=
      Function.update S_opt i (if S_opt i ∈ B_tilde_i then S_opt i else ∅)
    have hsub_S : ∀ j : N, S_red j ⊆ S_opt j := by
      intro j
      dsimp [S_red]
      by_cases hj : j = i
      · subst hj; rw [update_self]; split_ifs
        · exact Finset.Subset.refl _
        · exact Finset.empty_subset _
      · rw [update_of_ne hj]
    have hS_red_feas : S_red ∈ feasibleAllocations (constrainedBidDomains B i B_tilde_i) := by
      rw [mem_feasibleAllocations_iff, isFeasibleAllocation_iff]
      refine ⟨fun j ↦ ?_, fun {a b} hab ↦ (hS_opt_feas.disjoint hab).mono (hsub_S a) (hsub_S b)⟩
      dsimp [S_red]
      by_cases hj : j = i
      · subst hj; rw [constrainedBidDomains_self, update_self]
        split_ifs with hmem
        · exact hmem
        · exact h0_tilde
      · rw [constrainedBidDomains_of_ne B hj, update_of_ne hj]; exact hS_opt_feas.mem_bids j
    have hwel_cmp :
        allocationWelfare (Function.update v i w_i) S_opt ≤
          allocationWelfare (Function.update v i w_i) S_red := by
      rw [allocationWelfare_def, allocationWelfare_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj
        simp only [S_red, update_self]
        split_ifs with hmem
        · exact le_rfl
        · rw [hw_zero _ hmem]; exact hw_nn ∅ (h0 j)
      · simp only [S_red, update_of_ne hj, le_rfl]
    rw [← hS_opt.allocationWelfare_eq]
    exact hwel_cmp.trans (allocationWelfare_le_efficientWelfare _ hS_red_feas)

/-- Replacing bidder $i$'s bid domain $B_i$ with a subset of constrained bundles
$\widetilde{B}_i \subseteq B_i$ containing $\emptyset$ preserves `wtPivot` whenever
$\Theta_i(\vec{v}_{-i})$ is nonempty, consists of valuations non-negative on $B_i$, and is closed
under zeroing out bids outside $\widetilde{B}_i$. -/
theorem wtPivot_constrainedBidDomains_eq [Fintype N] [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i) (hsub : B_tilde_i ⊆ B i)
    (hne : (projectedTypeSpace Θ v i).Nonempty)
    (hnonneg : ∀ w_i ∈ projectedTypeSpace Θ v i, ∀ S ∈ B i, 0 ≤ w_i S)
    (hzero_out : ∀ w_i ∈ projectedTypeSpace Θ v i,
      (fun S ↦ if S ∈ B_tilde_i then w_i S else 0) ∈ projectedTypeSpace Θ v i) :
    wtPivot (constrainedBidDomains B i B_tilde_i) Θ v i = wtPivot B Θ v i := by
  let B' := constrainedBidDomains B i B_tilde_i
  have h0' : ∀ j : N, ∅ ∈ B' j := empty_mem_constrainedBidDomains h0 (i := i) h0_tilde
  have hsub_feas := feasibleAllocations_constrainedBidDomains_subset (B := B) hsub
  have hwel_le : ∀ u : N → Finset M → ℝ, efficientWelfare B' u ≤ efficientWelfare B u := by
    intro u
    obtain ⟨S_opt, hS_opt⟩ := exists_isEfficientAllocation h0' u
    rw [← hS_opt.allocationWelfare_eq]
    exact allocationWelfare_le_efficientWelfare u (hsub_feas hS_opt.mem_feasibleAllocations)
  have hbdd : BddBelow ((fun w_i ↦ efficientWelfare B (Function.update v i w_i)) ''
      projectedTypeSpace Θ v i) :=
    bddBelow_wtPivot_image_of_nonneg h0 hnonneg
  have hbdd' : BddBelow ((fun w_i ↦ efficientWelfare B' (Function.update v i w_i)) ''
      projectedTypeSpace Θ v i) := by
    refine bddBelow_wtPivot_image_of_nonneg h0' fun w_i hw S hS ↦ ?_
    dsimp only [B'] at hS
    rw [constrainedBidDomains_self] at hS
    exact hnonneg w_i hw S (hsub hS)
  refine le_antisymm ?_ ?_
  · rw [wtPivot_def (B := B)]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨w_i, hw, rfl⟩
    exact (wtPivot_le_of_mem_projectedTypeSpace hbdd' hw).trans (hwel_le (Function.update v i w_i))
  · rw [wtPivot_def (B := constrainedBidDomains B i B_tilde_i)]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨w_i, hw, rfl⟩
    let w_i0 : Finset M → ℝ := fun S ↦ if S ∈ B_tilde_i then w_i S else 0
    have hw0 : w_i0 ∈ projectedTypeSpace Θ v i := hzero_out w_i hw
    have hle_w0 : ∀ S ∈ B i, w_i0 S ≤ w_i S := by
      intro S hS
      dsimp [w_i0]
      split_ifs
      · exact le_rfl
      · exact hnonneg w_i hw S hS
    have hwel_mono : efficientWelfare B (Function.update v i w_i0) ≤
        efficientWelfare B' (Function.update v i w_i) := by
      calc efficientWelfare B (Function.update v i w_i0)
          = efficientWelfare B' (Function.update v i w_i0) :=
            (efficientWelfare_constrainedBidDomains_eq h0 h0_tilde hsub v
              (fun S hS ↦ by
                dsimp [w_i0]
                split_ifs
                · exact hnonneg w_i hw S hS
                · exact le_rfl)
              (fun S hS ↦ by simp only [w_i0, hS, ↓reduceIte])).symm
        _ ≤ efficientWelfare B' (Function.update v i w_i) := by
            refine efficientWelfare_mono h0' fun j S hS ↦ ?_
            by_cases hj : j = i
            · subst hj
              dsimp only [B'] at hS
              rw [constrainedBidDomains_self] at hS
              rw [update_self, update_self]
              exact hle_w0 S (hsub hS)
            · rw [update_of_ne hj, update_of_ne hj]
    exact (wtPivot_le_of_mem_projectedTypeSpace hbdd hw0).trans hwel_mono

omit [DecidableEq N] in
/-- Generic finite-universe constraint-generation termination trace: any step oracle on finite
subsets of a finite universe `U` that either certifies property `P Γ` (`step Γ = none`) or adds a
fresh universe element (`step Γ = some a` with `a ∈ U`, `a ∉ Γ`) terminates in at most
`U.card - Γ₀.card` iterations with a finite augmenting chain ending at a certified subset `Γ k`
satisfying `P (Γ k)`. -/
theorem finite_cg_trace_terminates {α : Type*} [DecidableEq α]
    (U : Finset α) (P : Finset α → Prop)
    (step : Finset α → Option α)
    (hstep_some : ∀ Γ a, Γ ⊆ U → step Γ = some a → a ∈ U ∧ a ∉ Γ)
    (hstep_none : ∀ Γ, Γ ⊆ U → step Γ = none → P Γ) :
    ∀ n : ℕ, ∀ Γ₀ : Finset α, Γ₀ ⊆ U → U.card - Γ₀.card ≤ n →
      ∃ k ≤ U.card - Γ₀.card, ∃ Γ : ℕ → Finset α,
        Γ 0 = Γ₀ ∧
        (∀ t < k, ∃ a ∈ U, a ∉ Γ t ∧ step (Γ t) = some a ∧ Γ (t + 1) = insert a (Γ t)) ∧
        step (Γ k) = none ∧
        Γ k ⊆ U ∧
        P (Γ k) := by
  intro n
  induction n with
  | zero =>
    intro Γ₀ hΓ₀ hn
    have hcard_eq : U.card = Γ₀.card := by
      have hle : Γ₀.card ≤ U.card := Finset.card_le_card hΓ₀
      omega
    have hnone : step Γ₀ = none := by
      cases hs : step Γ₀ with
      | none => rfl
      | some a =>
        obtain ⟨haU, ha_not⟩ := hstep_some Γ₀ a hΓ₀ hs
        have hlt : Γ₀.card < (insert a Γ₀).card := by
          rw [Finset.card_insert_of_notMem ha_not]
          exact Nat.lt_succ_self _
        have hle : (insert a Γ₀).card ≤ U.card :=
          Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨haU, hΓ₀⟩)
        omega
    exact ⟨0, Nat.zero_le _, fun _ ↦ Γ₀, rfl, fun _ ht ↦ False.elim (Nat.not_lt_zero _ ht),
      hnone, hΓ₀, hstep_none Γ₀ hΓ₀ hnone⟩
  | succ n ih =>
    intro Γ₀ hΓ₀ hn
    cases hs : step Γ₀ with
    | none =>
      exact ⟨0, Nat.zero_le _, fun _ ↦ Γ₀, rfl, fun _ ht ↦ False.elim (Nat.not_lt_zero _ ht),
        hs, hΓ₀, hstep_none Γ₀ hΓ₀ hs⟩
    | some a =>
      obtain ⟨haU, ha_not⟩ := hstep_some Γ₀ a hΓ₀ hs
      let Γ₁ := insert a Γ₀
      have hΓ₁ : Γ₁ ⊆ U := Finset.insert_subset_iff.mpr ⟨haU, hΓ₀⟩
      have hcard₁ : Γ₁.card = Γ₀.card + 1 := Finset.card_insert_of_notMem ha_not
      have hleU : Γ₁.card ≤ U.card := Finset.card_le_card hΓ₁
      have hdiff₁ : U.card - Γ₁.card ≤ n := by omega
      obtain ⟨k', hk', Γ', hΓ'_0, hΓ'_step, hΓ'_none, hΓ'_sub, hΓ'_P⟩ := ih Γ₁ hΓ₁ hdiff₁
      let Γ : ℕ → Finset α := fun t ↦ match t with | 0 => Γ₀ | t + 1 => Γ' t
      refine ⟨k' + 1, by omega, Γ, rfl, fun t ht ↦ ?_, hΓ'_none, hΓ'_sub, hΓ'_P⟩
      cases t with
      | zero => exact ⟨a, haU, ha_not, hs, hΓ'_0⟩
      | succ t' => exact hΓ'_step t' (Nat.lt_of_succ_lt_succ ht)

omit [DecidableEq N] in
/-- Finite iteration bound for constraint generation: any chain $\Gamma_0 \subset \Gamma_1
\subset \cdots \subset \Gamma_k \subseteq \Gamma_{\mathrm{all}}$ obtained by adding one strictly
new feasible allocation at each step has length $k \le |\Gamma_{\mathrm{all}}|$. -/
theorem cg_iteration_count_le [Fintype N] [DecidableEq M] {B : N → Finset (Finset M)}
    {Γ_all : Finset (N → Finset M)} {Γ : ℕ → Finset (N → Finset M)} {k : ℕ}
    (hsub : ∀ t ≤ k, Γ t ⊆ Γ_all)
    (hstep : ∀ t < k,
      ∃ S_t ∈ feasibleAllocations B, S_t ∉ Γ t ∧ Γ (t + 1) = insert S_t (Γ t)) :
    k ≤ Γ_all.card := by
  classical
  have hcard : ∀ t ≤ k, t ≤ (Γ t).card := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro htk
      obtain ⟨S_t, _, hnot, hins⟩ := hstep t (Nat.lt_of_succ_le htk)
      rw [hins, Finset.card_insert_of_notMem hnot]
      exact Nat.succ_le_succ (ih (Nat.le_of_succ_le htk))
  exact (hcard k le_rfl).trans (Finset.card_le_card (hsub k le_rfl))

end ConstrainedDomainsAndCGCore

/-! ### 2. Balcan–Prasad–Sandholm `(BPS)` formulation & constraint generation (Section 5.2) -/

section BPSFormulation

variable {N M : Type*} [Fintype N] [DecidableEq N]

/-- Restricted `(BPS)` feasibility over an allocation subset $\Gamma_0$:
$\widetilde{v}_i \in \Theta_i(\vec{v}_{-i})$ and
$\widetilde{v}_i(S_i) + \sum_{j \neq i} v_j(S_j) \le \gamma$ for all $\vec{S} \in \Gamma_0$. -/
def IsBPSFeasibleOn (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (i : N) (Γ₀ : Set (N → Finset M))
    (w_i : Finset M → ℝ) (γ : ℝ) : Prop :=
  w_i ∈ projectedTypeSpace Θ v i ∧
    ∀ S_vec ∈ Γ₀, allocationWelfare (Function.update v i w_i) S_vec ≤ γ

/-- Definitional equality for `IsBPSFeasibleOn`. -/
theorem isBPSFeasibleOn_def (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (i : N) (Γ₀ : Set (N → Finset M))
    (w_i : Finset M → ℝ) (γ : ℝ) :
    IsBPSFeasibleOn Θ v i Γ₀ w_i γ =
      (w_i ∈ projectedTypeSpace Θ v i ∧
        ∀ S_vec ∈ Γ₀, allocationWelfare (Function.update v i w_i) S_vec ≤ γ) := by rfl

/-- Full `(BPS)` feasibility over all feasible allocations
$\Gamma(\widetilde{B}_i, \vec{B}_{-i})$. -/
def IsBPSFeasible (B : N → Finset (Finset M)) (B_tilde_i : Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N)
    (w_i : Finset M → ℝ) (γ : ℝ) : Prop :=
  IsBPSFeasibleOn Θ v i (feasibleAllocations (constrainedBidDomains B i B_tilde_i)) w_i γ

/-- Definitional equality for `IsBPSFeasible`. -/
theorem isBPSFeasible_def (B : N → Finset (Finset M)) (B_tilde_i : Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N)
    (w_i : Finset M → ℝ) (γ : ℝ) :
    IsBPSFeasible B B_tilde_i Θ v i w_i γ =
      IsBPSFeasibleOn Θ v i (feasibleAllocations (constrainedBidDomains B i B_tilde_i)) w_i γ :=
  by rfl

/-- Optimal value $\inf \{\gamma \mid \exists \widetilde{v}_i,\, \text{IsBPSFeasibleOn}\}$ of the
restricted `(BPS)` program on $\Gamma_0$. -/
noncomputable def bpsOptValueOn (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (i : N) (Γ₀ : Set (N → Finset M)) : ℝ :=
  sInf {γ : ℝ | ∃ w_i, IsBPSFeasibleOn Θ v i Γ₀ w_i γ}

/-- Definitional equality for `bpsOptValueOn`. -/
theorem bpsOptValueOn_def (Θ : Set (N → Finset M → ℝ))
    (v : N → Finset M → ℝ) (i : N) (Γ₀ : Set (N → Finset M)) :
    bpsOptValueOn Θ v i Γ₀ = sInf {γ : ℝ | ∃ w_i, IsBPSFeasibleOn Θ v i Γ₀ w_i γ} := by rfl

/-- Optimal value of the full `(BPS)` mathematical program over
$\Gamma(\widetilde{B}_i, \vec{B}_{-i})$. -/
noncomputable def bpsOptValue (B : N → Finset (Finset M)) (B_tilde_i : Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N) : ℝ :=
  bpsOptValueOn Θ v i (feasibleAllocations (constrainedBidDomains B i B_tilde_i))

/-- Definitional equality for `bpsOptValue`. -/
theorem bpsOptValue_def (B : N → Finset (Finset M)) (B_tilde_i : Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N) :
    bpsOptValue B B_tilde_i Θ v i =
      bpsOptValueOn Θ v i (feasibleAllocations (constrainedBidDomains B i B_tilde_i)) := by rfl

/-- Full `(BPS)` feasibility is equivalent to `w_i ∈ projectedTypeSpace Θ v i` together with
$w_{(\widetilde{B}_i, \vec{B}_{-i})}(w_i, \vec{v}_{-i}) \le \gamma$. -/
theorem isBPSFeasible_iff_efficientWelfare_le {B : N → Finset (Finset M)}
    (h0 : ∀ j : N, ∅ ∈ B j) {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {w_i : Finset M → ℝ} {γ : ℝ} :
    IsBPSFeasible B B_tilde_i Θ v i w_i γ ↔
      w_i ∈ projectedTypeSpace Θ v i ∧
        efficientWelfare (constrainedBidDomains B i B_tilde_i) (Function.update v i w_i) ≤ γ := by
  have h0' := empty_mem_constrainedBidDomains h0 (i := i) h0_tilde
  refine ⟨fun ⟨hw, hγ⟩ ↦ ⟨hw, ?_⟩, fun ⟨hw, hγ⟩ ↦ ⟨hw, fun S_vec hS_vec ↦ ?_⟩⟩
  · obtain ⟨S_opt, hS_opt⟩ := exists_isEfficientAllocation h0' (Function.update v i w_i)
    rw [← hS_opt.allocationWelfare_eq]
    exact hγ S_opt hS_opt.mem_feasibleAllocations
  · exact (allocationWelfare_le_efficientWelfare (Function.update v i w_i) hS_vec).trans hγ

/-- Equivalence of constrained `(BPS)` and `wtPivot` on `constrainedBidDomains B i B_tilde_i`. -/
theorem bpsOptValue_eq_wtPivot_constrained {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    (hne : (projectedTypeSpace Θ v i).Nonempty)
    (hnonneg : ∀ w_i ∈ projectedTypeSpace Θ v i, ∀ S ∈ B_tilde_i, 0 ≤ w_i S) :
    bpsOptValue B B_tilde_i Θ v i = wtPivot (constrainedBidDomains B i B_tilde_i) Θ v i := by
  let B' := constrainedBidDomains B i B_tilde_i
  have h0' : ∀ j : N, ∅ ∈ B' j := empty_mem_constrainedBidDomains h0 (i := i) h0_tilde
  have hnonneg' : ∀ w_i ∈ projectedTypeSpace Θ v i, ∀ S ∈ B' i, 0 ≤ w_i S := by
    intro w_i hw S hS
    dsimp only [B'] at hS
    rw [constrainedBidDomains_self] at hS
    exact hnonneg w_i hw S hS
  have hbdd_wt : BddBelow ((fun w_i ↦ efficientWelfare B' (Function.update v i w_i)) ''
      projectedTypeSpace Θ v i) :=
    bddBelow_wtPivot_image_of_nonneg h0' hnonneg'
  have hbdd_bps :
      BddBelow {γ : ℝ | ∃ w_i, IsBPSFeasibleOn Θ v i (feasibleAllocations B') w_i γ} := by
    obtain ⟨lb, hlb⟩ := hbdd_wt
    refine ⟨lb, ?_⟩
    rintro γ ⟨w_i, hfeas⟩
    obtain ⟨hw, hle⟩ := (isBPSFeasible_iff_efficientWelfare_le h0 h0_tilde).mp hfeas
    exact (hlb ⟨w_i, hw, rfl⟩).trans hle
  obtain ⟨w0, hw0⟩ := hne
  have hne_bps :
      {γ : ℝ | ∃ w_i, IsBPSFeasibleOn Θ v i (feasibleAllocations B') w_i γ}.Nonempty :=
    ⟨efficientWelfare B' (Function.update v i w0), w0,
      (isBPSFeasible_iff_efficientWelfare_le h0 h0_tilde).mpr ⟨hw0, le_rfl⟩⟩
  rw [bpsOptValue_def, bpsOptValueOn_def, wtPivot_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨efficientWelfare B' (Function.update v i w0), w0, hw0, rfl⟩ ?_
    rintro _ ⟨w_i, hw, rfl⟩
    exact csInf_le hbdd_bps
      ⟨w_i, (isBPSFeasible_iff_efficientWelfare_le h0 h0_tilde).mpr ⟨hw, le_rfl⟩⟩
  · refine le_csInf hne_bps ?_
    rintro γ ⟨w_i, hfeas⟩
    obtain ⟨hw, hle⟩ := (isBPSFeasible_iff_efficientWelfare_le h0 h0_tilde).mp hfeas
    exact (csInf_le hbdd_wt ⟨w_i, hw, rfl⟩).trans hle

/-- Equivalence of `(BPS)` on constrained bundles $\widetilde{B}_i$ and `wtPivot B Θ v i`
whenever $\emptyset \in \widetilde{B}_i \subseteq B_i$, $\Theta_i(\vec{v}_{-i})$ is nonempty and
non-negative on $B_i$, and $\Theta_i(\vec{v}_{-i})$ is closed under zeroing out bids outside
$\widetilde{B}_i$. -/
theorem bpsOptValue_eq_wtPivot [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i) (hsub : B_tilde_i ⊆ B i)
    (hne : (projectedTypeSpace Θ v i).Nonempty)
    (hnonneg : ∀ w_i ∈ projectedTypeSpace Θ v i, ∀ S ∈ B i, 0 ≤ w_i S)
    (hzero_out : ∀ w_i ∈ projectedTypeSpace Θ v i,
      (fun S ↦ if S ∈ B_tilde_i then w_i S else 0) ∈ projectedTypeSpace Θ v i) :
    bpsOptValue B B_tilde_i Θ v i = wtPivot B Θ v i := by
  rw [bpsOptValue_eq_wtPivot_constrained h0 h0_tilde hne
    (fun w_i hw S hS ↦ hnonneg w_i hw S (hsub hS))]
  exact wtPivot_constrainedBidDomains_eq h0 h0_tilde hsub hne hnonneg hzero_out

/-- BPS separation oracle equivalence to winner determination over
$\Gamma(\widetilde{B}_i, \vec{B}_{-i})$: for a candidate $(w_i, \gamma)$ with
$w_i \in \Theta_i(\vec{v}_{-i})$, full `(BPS)` feasibility holds if and only if
$\gamma - w_{(\widetilde{B}_i, \vec{B}_{-i})}(w_i, \vec{v}_{-i}) \ge 0$. -/
theorem bps_separation_oracle_iff {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {w_i : Finset M → ℝ} (hw : w_i ∈ projectedTypeSpace Θ v i) (γ : ℝ) :
    IsBPSFeasible B B_tilde_i Θ v i w_i γ ↔
      0 ≤ γ - efficientWelfare (constrainedBidDomains B i B_tilde_i) (Function.update v i w_i) := by
  rw [isBPSFeasible_iff_efficientWelfare_le h0 h0_tilde, sub_nonneg]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hw, h⟩⟩

/-- BPS most-violated constraint extraction: if $(w_i, \gamma)$ is feasible for the restricted
`(BPS)` program on $\Gamma_0$ and $\gamma - w_{(\widetilde{B}_i, \vec{B}_{-i})}(w_i,
\vec{v}_{-i}) < 0$, then any efficient allocation $\widehat{\vec{S}}$ on
$(\widetilde{B}_i, \vec{B}_{-i})$ for $(w_i, \vec{v}_{-i})$ lies in
$\Gamma(\widetilde{B}_i, \vec{B}_{-i}) \setminus \Gamma_0$ and strictly violates the `(BPS)`
constraint at $(w_i, \gamma)$. -/
theorem bps_violated_constraint_of_lt {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {Γ₀ : Set (N → Finset M)} {w_i : Finset M → ℝ} {γ : ℝ}
    (hfeas : IsBPSFeasibleOn Θ v i Γ₀ w_i γ)
    (hlt : γ - efficientWelfare (constrainedBidDomains B i B_tilde_i)
      (Function.update v i w_i) < 0) :
    ∃ S_hat : N → Finset M,
      IsEfficientAllocation (constrainedBidDomains B i B_tilde_i) (Function.update v i w_i) S_hat ∧
      S_hat ∈ feasibleAllocations (constrainedBidDomains B i B_tilde_i) ∧
      S_hat ∉ Γ₀ ∧
      γ < allocationWelfare (Function.update v i w_i) S_hat := by
  have h0' := empty_mem_constrainedBidDomains h0 (i := i) h0_tilde
  obtain ⟨S_hat, hS_hat⟩ := exists_isEfficientAllocation h0' (Function.update v i w_i)
  have hgt : γ < allocationWelfare (Function.update v i w_i) S_hat := by
    rw [hS_hat.allocationWelfare_eq]
    linarith
  refine ⟨S_hat, hS_hat, hS_hat.mem_feasibleAllocations, fun hmem ↦ ?_, hgt⟩
  exact not_le_of_gt hgt (hfeas.2 S_hat hmem)

/-- Soundness of BPS constraint generation termination on constrained domains
$\Gamma(\widetilde{B}_i, \vec{B}_{-i})$. -/
theorem bps_cg_sound_and_terminates_constrained {B : N → Finset (Finset M)}
    (h0 : ∀ j : N, ∅ ∈ B j) {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    (hv_nn : IsNonnegValuationMap v)
    (hnonneg : ∀ w_i ∈ projectedTypeSpace Θ v i, IsNonnegValuation w_i)
    {Γ₀ : Set (N → Finset M)} (hΓ₀_ne : Γ₀.Nonempty)
    (hΓ₀ : Γ₀ ⊆ feasibleAllocations (constrainedBidDomains B i B_tilde_i))
    {w_i : Finset M → ℝ} {γ : ℝ}
    (hfeas : IsBPSFeasibleOn Θ v i Γ₀ w_i γ)
    (hopt : γ ≤ bpsOptValueOn Θ v i Γ₀)
    (horacle : 0 ≤ γ - efficientWelfare (constrainedBidDomains B i B_tilde_i)
      (Function.update v i w_i)) :
    IsBPSFeasible B B_tilde_i Θ v i w_i γ ∧
      γ = wtPivot (constrainedBidDomains B i B_tilde_i) Θ v i := by
  let B' := constrainedBidDomains B i B_tilde_i
  have h0' : ∀ j : N, ∅ ∈ B' j := empty_mem_constrainedBidDomains h0 (i := i) h0_tilde
  have hfull : IsBPSFeasible B B_tilde_i Θ v i w_i γ :=
    (bps_separation_oracle_iff h0 h0_tilde hfeas.1 γ).mpr horacle
  have hnonneg_B' : ∀ w_i' ∈ projectedTypeSpace Θ v i, ∀ S ∈ B' i, 0 ≤ w_i' S :=
    fun w_i' hw S _ ↦ (hnonneg w_i' hw).nonneg S
  have hbdd_wt : BddBelow ((fun w_i' ↦ efficientWelfare B' (Function.update v i w_i')) ''
      projectedTypeSpace Θ v i) :=
    bddBelow_wtPivot_image_of_nonneg h0' hnonneg_B'
  obtain ⟨S₀, hS₀⟩ := hΓ₀_ne
  have hbdd_on : BddBelow {γ' : ℝ | ∃ w_i', IsBPSFeasibleOn Θ v i Γ₀ w_i' γ'} := by
    refine ⟨0, ?_⟩
    rintro γ' ⟨w_i', hw', hle'⟩
    have h0_wel : 0 ≤ allocationWelfare (Function.update v i w_i') S₀ := by
      rw [allocationWelfare_def]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj; rw [update_self]; exact (hnonneg w_i' hw').nonneg _
      · rw [update_of_ne hj]; exact (isNonnegValuationMap_iff.mp hv_nn j).nonneg _
    exact h0_wel.trans (hle' S₀ hS₀)
  refine ⟨hfull, le_antisymm ?_ ?_⟩
  · rw [wtPivot_def]
    refine le_csInf ⟨efficientWelfare B' (Function.update v i w_i), w_i, hfeas.1, rfl⟩ ?_
    rintro _ ⟨w_i', hw', rfl⟩
    have hfeas' : IsBPSFeasibleOn Θ v i Γ₀ w_i'
        (efficientWelfare B' (Function.update v i w_i')) :=
      ⟨hw', fun S_vec hS_vec ↦ allocationWelfare_le_efficientWelfare _ (hΓ₀ hS_vec)⟩
    exact hopt.trans (csInf_le hbdd_on ⟨w_i', hfeas'⟩)
  · have hle_eff : efficientWelfare B' (Function.update v i w_i) ≤ γ := sub_nonneg.mp horacle
    exact (wtPivot_le_of_mem_projectedTypeSpace hbdd_wt hfeas.1).trans hle_eff

/-- Soundness of BPS constraint generation termination yielding `wtPivot B Θ v i` under
zeroing-out closure on $\widetilde{B}_i \subseteq B_i$. -/
theorem bps_cg_sound_and_terminates [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i) (hsub : B_tilde_i ⊆ B i)
    (hv_nn : IsNonnegValuationMap v)
    (hnonneg : ∀ w_i ∈ projectedTypeSpace Θ v i, IsNonnegValuation w_i)
    (hzero_out : ∀ w_i ∈ projectedTypeSpace Θ v i,
      (fun S ↦ if S ∈ B_tilde_i then w_i S else 0) ∈ projectedTypeSpace Θ v i)
    {Γ₀ : Set (N → Finset M)} (hΓ₀_ne : Γ₀.Nonempty)
    (hΓ₀ : Γ₀ ⊆ feasibleAllocations (constrainedBidDomains B i B_tilde_i))
    {w_i : Finset M → ℝ} {γ : ℝ}
    (hfeas : IsBPSFeasibleOn Θ v i Γ₀ w_i γ)
    (hopt : γ ≤ bpsOptValueOn Θ v i Γ₀)
    (horacle : 0 ≤ γ - efficientWelfare (constrainedBidDomains B i B_tilde_i)
      (Function.update v i w_i)) :
    IsBPSFeasible B B_tilde_i Θ v i w_i γ ∧ γ = wtPivot B Θ v i := by
  obtain ⟨hfull, hwt'⟩ := bps_cg_sound_and_terminates_constrained h0 h0_tilde hv_nn hnonneg
    hΓ₀_ne hΓ₀ hfeas hopt horacle
  refine ⟨hfull, hwt'.trans ?_⟩
  exact wtPivot_constrainedBidDomains_eq h0 h0_tilde hsub ⟨w_i, hfeas.1⟩
    (fun w' hw' S _ ↦ (hnonneg w' hw').nonneg S) hzero_out

/-- Inductive multi-step termination of `(BPS)` constraint generation: starting from any nonempty
initial allocation subset $\Gamma_0 \subseteq \Gamma(\widetilde{B}_i, \vec{B}_{-i})$, iteratively
solving the restricted `(BPS)` program and adding a violated efficient allocation terminates in
$k \le |\Gamma(\widetilde{B}_i, \vec{B}_{-i})| - |\Gamma_0|$ steps with an optimal `(BPS)`
solution attaining `wtPivot B Θ v i`. -/
theorem exists_bps_cg_termination [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i) (hsub : B_tilde_i ⊆ B i)
    (hv_nn : IsNonnegValuationMap v)
    (hnonneg : ∀ w_i ∈ projectedTypeSpace Θ v i, IsNonnegValuation w_i)
    (hzero_out : ∀ w_i ∈ projectedTypeSpace Θ v i,
      (fun S ↦ if S ∈ B_tilde_i then w_i S else 0) ∈ projectedTypeSpace Θ v i)
    (solveBPS : Finset (N → Finset M) → (Finset M → ℝ) × ℝ)
    (hsolve : ∀ Γ : Finset (N → Finset M), Γ.Nonempty →
      (Γ : Set (N → Finset M)) ⊆ feasibleAllocations (constrainedBidDomains B i B_tilde_i) →
      IsBPSFeasibleOn Θ v i Γ (solveBPS Γ).1 (solveBPS Γ).2 ∧
        (solveBPS Γ).2 ≤ bpsOptValueOn Θ v i Γ)
    (Γ₀ : Finset (N → Finset M)) (hΓ₀_ne : Γ₀.Nonempty)
    (hΓ₀ : (Γ₀ : Set (N → Finset M)) ⊆ feasibleAllocations (constrainedBidDomains B i B_tilde_i)) :
    let U_all := (finite_feasibleAllocations (constrainedBidDomains B i B_tilde_i)).toFinset
    ∃ k ≤ U_all.card - Γ₀.card, ∃ Γ : ℕ → Finset (N → Finset M),
      Γ 0 = Γ₀ ∧
      (∀ t < k, ∃ S_t ∈ U_all, S_t ∉ Γ t ∧
        IsEfficientAllocation (constrainedBidDomains B i B_tilde_i)
          (Function.update v i (solveBPS (Γ t)).1) S_t ∧
        (solveBPS (Γ t)).2 < allocationWelfare (Function.update v i (solveBPS (Γ t)).1) S_t ∧
        Γ (t + 1) = insert S_t (Γ t)) ∧
      Γ k ⊆ U_all ∧
      IsBPSFeasible B B_tilde_i Θ v i (solveBPS (Γ k)).1 (solveBPS (Γ k)).2 ∧
      (solveBPS (Γ k)).2 = wtPivot B Θ v i := by
  classical
  let B' := constrainedBidDomains B i B_tilde_i
  let U_all := (finite_feasibleAllocations B').toFinset
  have hU_mem : ∀ S_vec : N → Finset M,
      S_vec ∈ U_all ↔ S_vec ∈ feasibleAllocations B' := fun S_vec ↦
    Set.Finite.mem_toFinset (finite_feasibleAllocations B')
  have h0' : ∀ j : N, ∅ ∈ B' j := empty_mem_constrainedBidDomains h0 (i := i) h0_tilde
  let step : Finset (N → Finset M) → Option (N → Finset M) := fun Γ ↦
    let cand := solveBPS Γ
    if hlt : cand.2 - efficientWelfare B' (Function.update v i cand.1) < 0 then
      some (Classical.choose (exists_isEfficientAllocation h0' (Function.update v i cand.1)))
    else none
  let P : Finset (N → Finset M) → Prop := fun Γ ↦
    Γ.Nonempty →
      IsBPSFeasible B B_tilde_i Θ v i (solveBPS Γ).1 (solveBPS Γ).2 ∧
        (solveBPS Γ).2 = wtPivot B Θ v i
  have hstep_some : ∀ Γ S_hat, Γ ⊆ U_all → step Γ = some S_hat →
      S_hat ∈ U_all ∧ S_hat ∉ Γ := by
    intro Γ S_hat hΓU hstep
    dsimp [step] at hstep
    split_ifs at hstep with hlt
    injection hstep with hS_eq
    have hS_eff := Classical.choose_spec
      (exists_isEfficientAllocation h0' (Function.update v i (solveBPS Γ).1))
    rw [hS_eq] at hS_eff
    refine ⟨(hU_mem S_hat).mpr hS_eff.mem_feasibleAllocations, fun hmem ↦ ?_⟩
    by_cases hΓne : Γ.Nonempty
    · have hfeas := (hsolve Γ hΓne fun S hS ↦ (hU_mem S).mp (hΓU hS)).1
      have hgt : (solveBPS Γ).2 < allocationWelfare (Function.update v i (solveBPS Γ).1) S_hat := by
        rw [hS_eff.allocationWelfare_eq]; linarith
      exact not_le_of_gt hgt (hfeas.2 S_hat hmem)
    · exact hΓne ⟨S_hat, hmem⟩
  have hstep_none : ∀ Γ, Γ ⊆ U_all → step Γ = none → P Γ := by
    intro Γ hΓU hstep hΓne
    dsimp [step] at hstep
    split_ifs at hstep with hlt
    have horacle : 0 ≤ (solveBPS Γ).2 - efficientWelfare B' (Function.update v i (solveBPS Γ).1) :=
      not_lt.mp hlt
    have hsol := hsolve Γ hΓne fun S hS ↦ (hU_mem S).mp (hΓU hS)
    exact bps_cg_sound_and_terminates h0 h0_tilde hsub hv_nn hnonneg hzero_out hΓne
      (fun S hS ↦ (hU_mem S).mp (hΓU hS)) hsol.1 hsol.2 horacle
  have hΓ₀U : Γ₀ ⊆ U_all := fun S hS ↦ (hU_mem S).mpr (hΓ₀ hS)
  obtain ⟨k, hk, Γ, hΓ0, hstep_trace, _, hΓkU, hPk⟩ :=
    finite_cg_trace_terminates U_all P step hstep_some hstep_none (U_all.card - Γ₀.card)
      Γ₀ hΓ₀U le_rfl
  have hΓ_ne : ∀ t ≤ k, (Γ t).Nonempty := by
    intro t ht
    induction t with
    | zero => simpa only [hΓ0] using hΓ₀_ne
    | succ t' ih =>
      obtain ⟨S_t, _, _, _, hins⟩ := hstep_trace t' (Nat.lt_of_succ_le ht)
      rw [hins]
      exact Finset.insert_nonempty _ _
  refine ⟨k, hk, Γ, hΓ0, fun t ht ↦ ?_, hΓkU, hPk (hΓ_ne k le_rfl)⟩
  obtain ⟨S_t, hS_tU, hS_tnot, hstep_t, hins⟩ := hstep_trace t ht
  dsimp [step] at hstep_t
  split_ifs at hstep_t with hlt
  injection hstep_t with hS_eq
  have hS_eff := Classical.choose_spec
    (exists_isEfficientAllocation h0' (Function.update v i (solveBPS (Γ t)).1))
  rw [hS_eq] at hS_eff
  have hgt :
      (solveBPS (Γ t)).2 < allocationWelfare (Function.update v i (solveBPS (Γ t)).1) S_t := by
    rw [hS_eff.allocationWelfare_eq]; linarith
  exact ⟨S_t, hS_tU, hS_tnot, hS_eff, hgt, hins⟩

end BPSFormulation

/-! ### 3. Bikhchandani–Ostroy `(BO)` formulation & constraint generation (Section 5.2) -/

section BOFormulation

variable {N M : Type*} [Fintype N] [DecidableEq N]

/-- Restricted `(BO)` feasibility over an allocation subset $\Gamma_0$ and constrained bundle set
$\widetilde{B}_i$:
$\widetilde{v}_i \in \Theta_i(\vec{v}_{-i})$, bidder utility constraints
$\pi_i \ge \widetilde{v}_i(S) - p_i(S)$ for $S \in \widetilde{B}_i$ and
$\pi_j \ge v_j(S) - p_j(S)$ for $j \neq i, S \in B_j$, and seller revenue constraints
$\pi_s \ge \sum_{j \in N} p_j(S_j)$ for all $\vec{S} \in \Gamma_0$. -/
def IsBOFeasibleOn (B : N → Finset (Finset M)) (B_tilde_i : Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N) (Γ₀ : Set (N → Finset M))
    (w_i : Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ) (p_b : N → Finset M → ℝ) : Prop :=
  w_i ∈ projectedTypeSpace Θ v i ∧
    (∀ j : N, ∀ S ∈ constrainedBidDomains B i B_tilde_i j,
      Function.update v i w_i j S - p_b j S ≤ π_b j) ∧
    (∀ S_vec ∈ Γ₀, ∑ j : N, p_b j (S_vec j) ≤ π_s)

/-- Definitional equality for `IsBOFeasibleOn`. -/
theorem isBOFeasibleOn_def (B : N → Finset (Finset M)) (B_tilde_i : Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N) (Γ₀ : Set (N → Finset M))
    (w_i : Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ) (p_b : N → Finset M → ℝ) :
    IsBOFeasibleOn B B_tilde_i Θ v i Γ₀ w_i π_b π_s p_b =
      (w_i ∈ projectedTypeSpace Θ v i ∧
        (∀ j : N, ∀ S ∈ constrainedBidDomains B i B_tilde_i j,
          Function.update v i w_i j S - p_b j S ≤ π_b j) ∧
        (∀ S_vec ∈ Γ₀, ∑ j : N, p_b j (S_vec j) ≤ π_s)) := by rfl

/-- Explicit split of `IsBOFeasibleOn` into bidder $i$'s constraints over $\widetilde{B}_i$ and
bidders $j \neq i$'s constraints over $B_j$. -/
theorem isBOFeasibleOn_iff_split {B : N → Finset (Finset M)} {B_tilde_i : Finset (Finset M)}
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N} {Γ₀ : Set (N → Finset M)}
    {w_i : Finset M → ℝ} {π_b : N → ℝ} {π_s : ℝ} {p_b : N → Finset M → ℝ} :
    IsBOFeasibleOn B B_tilde_i Θ v i Γ₀ w_i π_b π_s p_b ↔
      w_i ∈ projectedTypeSpace Θ v i ∧
      (∀ S ∈ B_tilde_i, w_i S - p_b i S ≤ π_b i) ∧
      (∀ j : N, j ≠ i → ∀ S ∈ B j, v j S - p_b j S ≤ π_b j) ∧
      (∀ S_vec ∈ Γ₀, ∑ j : N, p_b j (S_vec j) ≤ π_s) := by
  rw [isBOFeasibleOn_def]
  constructor
  · rintro ⟨hw, hb, hs⟩
    refine ⟨hw, fun S hS ↦ ?_, fun j hj S hS ↦ ?_, hs⟩
    · have h := hb i S (by simpa only [constrainedBidDomains_self] using hS)
      rwa [update_self] at h
    · have h := hb j S (by rw [constrainedBidDomains_of_ne B hj]; exact hS)
      rwa [update_of_ne hj] at h
  · rintro ⟨hw, hbi, hbj, hs⟩
    refine ⟨hw, fun j S hS ↦ ?_, hs⟩
    by_cases hj : j = i
    · subst hj
      rw [constrainedBidDomains_self] at hS
      rw [update_self]
      exact hbi S hS
    · rw [constrainedBidDomains_of_ne B hj] at hS
      rw [update_of_ne hj]
      exact hbj j hj S hS

/-- Full `(BO)` feasibility over $\Gamma(\widetilde{B}_i, \vec{B}_{-i})$. -/
def IsBOFeasible (B : N → Finset (Finset M)) (B_tilde_i : Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N)
    (w_i : Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ) (p_b : N → Finset M → ℝ) : Prop :=
  IsBOFeasibleOn B B_tilde_i Θ v i
    (feasibleAllocations (constrainedBidDomains B i B_tilde_i)) w_i π_b π_s p_b

/-- Definitional equality for `IsBOFeasible`. -/
theorem isBOFeasible_def (B : N → Finset (Finset M)) (B_tilde_i : Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N)
    (w_i : Finset M → ℝ) (π_b : N → ℝ) (π_s : ℝ) (p_b : N → Finset M → ℝ) :
    IsBOFeasible B B_tilde_i Θ v i w_i π_b π_s p_b =
      IsBOFeasibleOn B B_tilde_i Θ v i
        (feasibleAllocations (constrainedBidDomains B i B_tilde_i)) w_i π_b π_s p_b := by rfl

/-- Optimal objective value $\inf \{\sum_{j \in N} \pi_j + \pi_s\}$ of the restricted `(BO)`
program on $\Gamma_0$. -/
noncomputable def boOptValueOn (B : N → Finset (Finset M)) (B_tilde_i : Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N)
    (Γ₀ : Set (N → Finset M)) : ℝ :=
  sInf {obj : ℝ | ∃ w_i π_b π_s p_b,
    IsBOFeasibleOn B B_tilde_i Θ v i Γ₀ w_i π_b π_s p_b ∧ obj = wd2DualObj π_b π_s}

/-- Definitional equality for `boOptValueOn`. -/
theorem boOptValueOn_def (B : N → Finset (Finset M)) (B_tilde_i : Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N)
    (Γ₀ : Set (N → Finset M)) :
    boOptValueOn B B_tilde_i Θ v i Γ₀ =
      sInf {obj : ℝ | ∃ w_i π_b π_s p_b,
        IsBOFeasibleOn B B_tilde_i Θ v i Γ₀ w_i π_b π_s p_b ∧ obj = wd2DualObj π_b π_s} := by rfl

/-- Optimal objective value of the full `(BO)` mathematical program over
$\Gamma(\widetilde{B}_i, \vec{B}_{-i})$. -/
noncomputable def boOptValue (B : N → Finset (Finset M)) (B_tilde_i : Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N) : ℝ :=
  boOptValueOn B B_tilde_i Θ v i (feasibleAllocations (constrainedBidDomains B i B_tilde_i))

/-- Definitional equality for `boOptValue`. -/
theorem boOptValue_def (B : N → Finset (Finset M)) (B_tilde_i : Finset (Finset M))
    (Θ : Set (N → Finset M → ℝ)) (v : N → Finset M → ℝ) (i : N) :
    boOptValue B B_tilde_i Θ v i =
      boOptValueOn B B_tilde_i Θ v i
        (feasibleAllocations (constrainedBidDomains B i B_tilde_i)) := by rfl

/-- Full `(BO)` feasibility decomposes as `w_i ∈ projectedTypeSpace Θ v i` together with
Bikhchandani–Ostroy dual LP feasibility on `constrainedBidDomains B i B_tilde_i`. -/
theorem isBOFeasible_iff_isWD2DualFeasible {B : N → Finset (Finset M)}
    {B_tilde_i : Finset (Finset M)} {Θ : Set (N → Finset M → ℝ)}
    {v : N → Finset M → ℝ} {i : N}
    {w_i : Finset M → ℝ} {π_b : N → ℝ} {π_s : ℝ} {p_b : N → Finset M → ℝ} :
    IsBOFeasible B B_tilde_i Θ v i w_i π_b π_s p_b ↔
      w_i ∈ projectedTypeSpace Θ v i ∧
        IsWD2DualFeasible (constrainedBidDomains B i B_tilde_i)
          (Function.update v i w_i) p_b π_b π_s := by
  rw [isBOFeasible_def, isBOFeasibleOn_def, isWD2DualFeasible_def]

/-- Equivalence of constrained `(BO)` and `wtPivot (constrainedBidDomains B i B_tilde_i) Θ v i`. -/
theorem boOptValue_eq_wtPivot_constrained {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    (hne : (projectedTypeSpace Θ v i).Nonempty)
    (hnonneg : ∀ w_i ∈ projectedTypeSpace Θ v i, ∀ S ∈ B_tilde_i, 0 ≤ w_i S) :
    boOptValue B B_tilde_i Θ v i = wtPivot (constrainedBidDomains B i B_tilde_i) Θ v i := by
  classical
  let B' := constrainedBidDomains B i B_tilde_i
  have h0' : ∀ j : N, ∅ ∈ B' j := empty_mem_constrainedBidDomains h0 (i := i) h0_tilde
  have hnonneg' : ∀ w_i ∈ projectedTypeSpace Θ v i, ∀ S ∈ B' i, 0 ≤ w_i S := by
    intro w_i hw S hS
    dsimp only [B'] at hS
    rw [constrainedBidDomains_self] at hS
    exact hnonneg w_i hw S hS
  have hbdd_wt : BddBelow ((fun w_i ↦ efficientWelfare B' (Function.update v i w_i)) ''
      projectedTypeSpace Θ v i) :=
    bddBelow_wtPivot_image_of_nonneg h0' hnonneg'
  have hbdd_bo : BddBelow {obj : ℝ | ∃ w_i π_b π_s p_b,
      IsBOFeasibleOn B B_tilde_i Θ v i (feasibleAllocations B') w_i π_b π_s p_b ∧
        obj = wd2DualObj π_b π_s} := by
    obtain ⟨lb, hlb⟩ := hbdd_wt
    refine ⟨lb, ?_⟩
    rintro obj ⟨w_i, π_b, π_s, p_b, hfeas, rfl⟩
    obtain ⟨hw, hdual⟩ := isBOFeasible_iff_isWD2DualFeasible.mp hfeas
    exact (hlb ⟨w_i, hw, rfl⟩).trans (efficientWelfare_le_wd2DualObj h0' hdual)
  obtain ⟨w0, hw0⟩ := hne
  obtain ⟨p0, π_b0, π_s0, hdual0, _⟩ :=
    exists_isWD2DualFeasible_eq_efficientWelfare (B := B') (Function.update v i w0)
  have hne_bo : {obj : ℝ | ∃ w_i π_b π_s p_b,
      IsBOFeasibleOn B B_tilde_i Θ v i (feasibleAllocations B') w_i π_b π_s p_b ∧
        obj = wd2DualObj π_b π_s}.Nonempty :=
    ⟨wd2DualObj π_b0 π_s0, w0, π_b0, π_s0, p0,
      isBOFeasible_iff_isWD2DualFeasible.mpr ⟨hw0, hdual0⟩, rfl⟩
  rw [boOptValue_def, boOptValueOn_def, wtPivot_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨efficientWelfare B' (Function.update v i w0), w0, hw0, rfl⟩ ?_
    rintro _ ⟨w_i, hw, rfl⟩
    obtain ⟨p_b, π_b, π_s, hdual, hobj⟩ :=
      exists_isWD2DualFeasible_eq_efficientWelfare (B := B') (Function.update v i w_i)
    dsimp only
    rw [← hobj]
    exact csInf_le hbdd_bo ⟨w_i, π_b, π_s, p_b,
      isBOFeasible_iff_isWD2DualFeasible.mpr ⟨hw, hdual⟩, rfl⟩
  · refine le_csInf hne_bo ?_
    rintro obj ⟨w_i, π_b, π_s, p_b, hfeas, rfl⟩
    obtain ⟨hw, hdual⟩ := isBOFeasible_iff_isWD2DualFeasible.mp hfeas
    exact (csInf_le hbdd_wt ⟨w_i, hw, rfl⟩).trans (efficientWelfare_le_wd2DualObj h0' hdual)

/-- Equivalence of `(BO)` on constrained bundles $\widetilde{B}_i$ and `wtPivot B Θ v i` whenever
$\emptyset \in \widetilde{B}_i \subseteq B_i$, $\Theta_i(\vec{v}_{-i})$ is nonempty and
non-negative on $B_i$, and $\Theta_i(\vec{v}_{-i})$ is closed under zeroing out bids outside
$\widetilde{B}_i$. -/
theorem boOptValue_eq_wtPivot [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i) (hsub : B_tilde_i ⊆ B i)
    (hne : (projectedTypeSpace Θ v i).Nonempty)
    (hnonneg : ∀ w_i ∈ projectedTypeSpace Θ v i, ∀ S ∈ B i, 0 ≤ w_i S)
    (hzero_out : ∀ w_i ∈ projectedTypeSpace Θ v i,
      (fun S ↦ if S ∈ B_tilde_i then w_i S else 0) ∈ projectedTypeSpace Θ v i) :
    boOptValue B B_tilde_i Θ v i = wtPivot B Θ v i := by
  rw [boOptValue_eq_wtPivot_constrained h0 h0_tilde hne
    (fun w_i hw S hS ↦ hnonneg w_i hw S (hsub hS))]
  exact wtPivot_constrainedBidDomains_eq h0 h0_tilde hsub hne hnonneg hzero_out

/-- BO separation oracle equivalence to winner determination: for a candidate
$(w_i, \vec{\pi}, \pi_s, \vec{p})$ satisfying $w_i \in \Theta_i(\vec{v}_{-i})$ and the bidder
utility inequalities on `constrainedBidDomains B i B_tilde_i`, full `(BO)` feasibility holds if
and only if $\pi_s - w_{(\widetilde{B}_i, \vec{B}_{-i})}(\vec{p}) \ge 0$. -/
theorem bo_separation_oracle_iff {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {w_i : Finset M → ℝ} (hw : w_i ∈ projectedTypeSpace Θ v i)
    {π_b : N → ℝ} {π_s : ℝ} {p_b : N → Finset M → ℝ}
    (hb : ∀ j : N, ∀ S ∈ constrainedBidDomains B i B_tilde_i j,
      Function.update v i w_i j S - p_b j S ≤ π_b j) :
    IsBOFeasible B B_tilde_i Θ v i w_i π_b π_s p_b ↔
      0 ≤ π_s - efficientWelfare (constrainedBidDomains B i B_tilde_i) p_b := by
  have h0' := empty_mem_constrainedBidDomains h0 (i := i) h0_tilde
  rw [isBOFeasible_def, isBOFeasibleOn_def, sub_nonneg]
  refine ⟨fun ⟨_, _, hs⟩ ↦ ?_, fun horacle ↦ ⟨hw, hb, fun S_vec hS_vec ↦ ?_⟩⟩
  · obtain ⟨S_opt, hS_opt⟩ := exists_isEfficientAllocation h0' p_b
    rw [← hS_opt.allocationWelfare_eq, allocationWelfare_def]
    exact hs S_opt hS_opt.mem_feasibleAllocations
  · rw [← allocationWelfare_def]
    exact (allocationWelfare_le_efficientWelfare p_b hS_vec).trans horacle

/-- BO most-violated constraint extraction: if $(w_i, \vec{\pi}, \pi_s, \vec{p})$ is feasible for
the restricted `(BO)` program on $\Gamma_0$ and $\pi_s - w_{(\widetilde{B}_i, \vec{B}_{-i})}
(\vec{p}) < 0$, then any efficient allocation $\widehat{\vec{S}}$ on
$(\widetilde{B}_i, \vec{B}_{-i})$ under the supporting-price profile $\vec{p}$ lies in
$\Gamma(\widetilde{B}_i, \vec{B}_{-i}) \setminus \Gamma_0$ and strictly violates the `(BO)`
seller revenue constraint. -/
theorem bo_violated_constraint_of_lt {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {Γ₀ : Set (N → Finset M)}
    {w_i : Finset M → ℝ} {π_b : N → ℝ} {π_s : ℝ} {p_b : N → Finset M → ℝ}
    (hfeas : IsBOFeasibleOn B B_tilde_i Θ v i Γ₀ w_i π_b π_s p_b)
    (hlt : π_s - efficientWelfare (constrainedBidDomains B i B_tilde_i) p_b < 0) :
    ∃ S_hat : N → Finset M,
      IsEfficientAllocation (constrainedBidDomains B i B_tilde_i) p_b S_hat ∧
      S_hat ∈ feasibleAllocations (constrainedBidDomains B i B_tilde_i) ∧
      S_hat ∉ Γ₀ ∧
      π_s < ∑ j : N, p_b j (S_hat j) := by
  have h0' := empty_mem_constrainedBidDomains h0 (i := i) h0_tilde
  obtain ⟨S_hat, hS_hat⟩ := exists_isEfficientAllocation h0' p_b
  have hgt : π_s < ∑ j : N, p_b j (S_hat j) := by
    rw [← allocationWelfare_def, hS_hat.allocationWelfare_eq]
    linarith
  refine ⟨S_hat, hS_hat, hS_hat.mem_feasibleAllocations, fun hmem ↦ ?_, hgt⟩
  exact not_le_of_gt hgt (hfeas.2.2 S_hat hmem)

/-- Soundness of BO constraint generation termination on constrained domains
$\Gamma(\widetilde{B}_i, \vec{B}_{-i})$. -/
theorem bo_cg_sound_and_terminates_constrained {B : N → Finset (Finset M)}
    (h0 : ∀ j : N, ∅ ∈ B j) {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    (hv_nn : IsNonnegValuationMap v)
    (hnonneg : ∀ w_i ∈ projectedTypeSpace Θ v i, IsNonnegValuation w_i)
    {Γ₀ : Set (N → Finset M)} (hΓ₀_ne : Γ₀.Nonempty)
    (hΓ₀ : Γ₀ ⊆ feasibleAllocations (constrainedBidDomains B i B_tilde_i))
    {w_i : Finset M → ℝ} {π_b : N → ℝ} {π_s : ℝ} {p_b : N → Finset M → ℝ}
    (hfeas : IsBOFeasibleOn B B_tilde_i Θ v i Γ₀ w_i π_b π_s p_b)
    (hopt : wd2DualObj π_b π_s ≤ boOptValueOn B B_tilde_i Θ v i Γ₀)
    (horacle : 0 ≤ π_s - efficientWelfare (constrainedBidDomains B i B_tilde_i) p_b) :
    IsBOFeasible B B_tilde_i Θ v i w_i π_b π_s p_b ∧
      wd2DualObj π_b π_s = wtPivot (constrainedBidDomains B i B_tilde_i) Θ v i := by
  classical
  let B' := constrainedBidDomains B i B_tilde_i
  have h0' : ∀ j : N, ∅ ∈ B' j := empty_mem_constrainedBidDomains h0 (i := i) h0_tilde
  have hfull : IsBOFeasible B B_tilde_i Θ v i w_i π_b π_s p_b :=
    (bo_separation_oracle_iff h0 h0_tilde hfeas.1 hfeas.2.1).mpr horacle
  have hnonneg_B' : ∀ w_i' ∈ projectedTypeSpace Θ v i, ∀ S ∈ B' i, 0 ≤ w_i' S :=
    fun w_i' hw S _ ↦ (hnonneg w_i' hw).nonneg S
  have hbdd_wt : BddBelow ((fun w_i' ↦ efficientWelfare B' (Function.update v i w_i')) ''
      projectedTypeSpace Θ v i) :=
    bddBelow_wtPivot_image_of_nonneg h0' hnonneg_B'
  obtain ⟨S₀, hS₀⟩ := hΓ₀_ne
  have hbdd_on : BddBelow {obj : ℝ | ∃ w_i' π_b' π_s' p_b',
      IsBOFeasibleOn B B_tilde_i Θ v i Γ₀ w_i' π_b' π_s' p_b' ∧ obj = wd2DualObj π_b' π_s'} := by
    refine ⟨0, ?_⟩
    rintro obj ⟨w_i', π_b', π_s', p_b', ⟨hw', hb', hs'⟩, rfl⟩
    have h0_wel : 0 ≤ allocationWelfare (Function.update v i w_i') S₀ := by
      rw [allocationWelfare_def]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj; rw [update_self]; exact (hnonneg w_i' hw').nonneg _
      · rw [update_of_ne hj]; exact (isNonnegValuationMap_iff.mp hv_nn j).nonneg _
    have hle_dual : allocationWelfare (Function.update v i w_i') S₀ ≤ wd2DualObj π_b' π_s' := by
      rw [allocationWelfare_def, wd2DualObj_def]
      have hsum_b : ∑ j : N, (Function.update v i w_i' j (S₀ j) - p_b' j (S₀ j)) ≤
          ∑ j : N, π_b' j :=
        Finset.sum_le_sum fun j _ ↦
          hb' j (S₀ j) ((mem_feasibleAllocations_iff.mp (hΓ₀ hS₀)).mem_bids j)
      rw [Finset.sum_sub_distrib] at hsum_b
      linarith [hs' S₀ hS₀]
    exact h0_wel.trans hle_dual
  refine ⟨hfull, le_antisymm ?_ ?_⟩
  · rw [wtPivot_def]
    refine le_csInf ⟨efficientWelfare B' (Function.update v i w_i), w_i, hfeas.1, rfl⟩ ?_
    rintro _ ⟨w_i', hw', rfl⟩
    obtain ⟨p_b', π_b', π_s', hdual', hobj'⟩ :=
      exists_isWD2DualFeasible_eq_efficientWelfare (B := B') (Function.update v i w_i')
    dsimp only
    rw [← hobj']
    have hfeas' : IsBOFeasibleOn B B_tilde_i Θ v i Γ₀ w_i' π_b' π_s' p_b' :=
      ⟨hw', fun _ _ hS ↦ hdual'.sub_price_le hS,
        fun S_vec hS_vec ↦ hdual'.sum_price_le (hΓ₀ hS_vec)⟩
    exact hopt.trans (csInf_le hbdd_on ⟨w_i', π_b', π_s', p_b', hfeas', rfl⟩)
  · obtain ⟨hw, hdual⟩ := isBOFeasible_iff_isWD2DualFeasible.mp hfull
    exact (wtPivot_le_of_mem_projectedTypeSpace hbdd_wt hw).trans
      (efficientWelfare_le_wd2DualObj h0' hdual)

/-- Soundness of BO constraint generation termination yielding `wtPivot B Θ v i` under
zeroing-out closure on $\widetilde{B}_i \subseteq B_i$. -/
theorem bo_cg_sound_and_terminates [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i) (hsub : B_tilde_i ⊆ B i)
    (hv_nn : IsNonnegValuationMap v)
    (hnonneg : ∀ w_i ∈ projectedTypeSpace Θ v i, IsNonnegValuation w_i)
    (hzero_out : ∀ w_i ∈ projectedTypeSpace Θ v i,
      (fun S ↦ if S ∈ B_tilde_i then w_i S else 0) ∈ projectedTypeSpace Θ v i)
    {Γ₀ : Set (N → Finset M)} (hΓ₀_ne : Γ₀.Nonempty)
    (hΓ₀ : Γ₀ ⊆ feasibleAllocations (constrainedBidDomains B i B_tilde_i))
    {w_i : Finset M → ℝ} {π_b : N → ℝ} {π_s : ℝ} {p_b : N → Finset M → ℝ}
    (hfeas : IsBOFeasibleOn B B_tilde_i Θ v i Γ₀ w_i π_b π_s p_b)
    (hopt : wd2DualObj π_b π_s ≤ boOptValueOn B B_tilde_i Θ v i Γ₀)
    (horacle : 0 ≤ π_s - efficientWelfare (constrainedBidDomains B i B_tilde_i) p_b) :
    IsBOFeasible B B_tilde_i Θ v i w_i π_b π_s p_b ∧
      wd2DualObj π_b π_s = wtPivot B Θ v i := by
  obtain ⟨hfull, hwt'⟩ := bo_cg_sound_and_terminates_constrained h0 h0_tilde hv_nn hnonneg
    hΓ₀_ne hΓ₀ hfeas hopt horacle
  refine ⟨hfull, hwt'.trans ?_⟩
  exact wtPivot_constrainedBidDomains_eq h0 h0_tilde hsub ⟨w_i, hfeas.1⟩
    (fun w' hw' S _ ↦ (hnonneg w' hw').nonneg S) hzero_out

/-- Inductive multi-step termination of `(BO)` constraint generation: starting from any nonempty
initial allocation subset $\Gamma_0 \subseteq \Gamma(\widetilde{B}_i, \vec{B}_{-i})$, iteratively
solving the restricted `(BO)` program and adding a violated supporting-price allocation terminates
in $k \le |\Gamma(\widetilde{B}_i, \vec{B}_{-i})| - |\Gamma_0|$ steps with an optimal `(BO)`
solution attaining `wtPivot B Θ v i`. -/
theorem exists_bo_cg_termination [DecidableEq M]
    {B : N → Finset (Finset M)} (h0 : ∀ j : N, ∅ ∈ B j)
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {B_tilde_i : Finset (Finset M)} (h0_tilde : ∅ ∈ B_tilde_i) (hsub : B_tilde_i ⊆ B i)
    (hv_nn : IsNonnegValuationMap v)
    (hnonneg : ∀ w_i ∈ projectedTypeSpace Θ v i, IsNonnegValuation w_i)
    (hzero_out : ∀ w_i ∈ projectedTypeSpace Θ v i,
      (fun S ↦ if S ∈ B_tilde_i then w_i S else 0) ∈ projectedTypeSpace Θ v i)
    (solveBO : Finset (N → Finset M) →
      (Finset M → ℝ) × (N → ℝ) × ℝ × (N → Finset M → ℝ))
    (hsolve : ∀ Γ : Finset (N → Finset M), Γ.Nonempty →
      (Γ : Set (N → Finset M)) ⊆ feasibleAllocations (constrainedBidDomains B i B_tilde_i) →
      let sol := solveBO Γ
      IsBOFeasibleOn B B_tilde_i Θ v i Γ sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 ∧
        wd2DualObj sol.2.1 sol.2.2.1 ≤ boOptValueOn B B_tilde_i Θ v i Γ)
    (Γ₀ : Finset (N → Finset M)) (hΓ₀_ne : Γ₀.Nonempty)
    (hΓ₀ : (Γ₀ : Set (N → Finset M)) ⊆ feasibleAllocations (constrainedBidDomains B i B_tilde_i)) :
    let U_all := (finite_feasibleAllocations (constrainedBidDomains B i B_tilde_i)).toFinset
    ∃ k ≤ U_all.card - Γ₀.card, ∃ Γ : ℕ → Finset (N → Finset M),
      Γ 0 = Γ₀ ∧
      (∀ t < k, let sol := solveBO (Γ t)
        ∃ S_t ∈ U_all, S_t ∉ Γ t ∧
          IsEfficientAllocation (constrainedBidDomains B i B_tilde_i) sol.2.2.2 S_t ∧
          sol.2.2.1 < ∑ j : N, sol.2.2.2 j (S_t j) ∧
          Γ (t + 1) = insert S_t (Γ t)) ∧
      Γ k ⊆ U_all ∧
      let sol := solveBO (Γ k)
      IsBOFeasible B B_tilde_i Θ v i sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 ∧
        wd2DualObj sol.2.1 sol.2.2.1 = wtPivot B Θ v i := by
  classical
  let B' := constrainedBidDomains B i B_tilde_i
  let U_all := (finite_feasibleAllocations B').toFinset
  have hU_mem : ∀ S_vec : N → Finset M,
      S_vec ∈ U_all ↔ S_vec ∈ feasibleAllocations B' := fun S_vec ↦
    Set.Finite.mem_toFinset (finite_feasibleAllocations B')
  have h0' : ∀ j : N, ∅ ∈ B' j := empty_mem_constrainedBidDomains h0 (i := i) h0_tilde
  let step : Finset (N → Finset M) → Option (N → Finset M) := fun Γ ↦
    let sol := solveBO Γ
    if hlt : sol.2.2.1 - efficientWelfare B' sol.2.2.2 < 0 then
      some (Classical.choose (exists_isEfficientAllocation h0' sol.2.2.2))
    else none
  let P : Finset (N → Finset M) → Prop := fun Γ ↦
    Γ.Nonempty →
      let sol := solveBO Γ
      IsBOFeasible B B_tilde_i Θ v i sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 ∧
        wd2DualObj sol.2.1 sol.2.2.1 = wtPivot B Θ v i
  have hstep_some : ∀ Γ S_hat, Γ ⊆ U_all → step Γ = some S_hat →
      S_hat ∈ U_all ∧ S_hat ∉ Γ := by
    intro Γ S_hat hΓU hstep
    dsimp [step] at hstep
    split_ifs at hstep with hlt
    injection hstep with hS_eq
    have hS_eff := Classical.choose_spec
      (exists_isEfficientAllocation h0' (solveBO Γ).2.2.2)
    rw [hS_eq] at hS_eff
    refine ⟨(hU_mem S_hat).mpr hS_eff.mem_feasibleAllocations, fun hmem ↦ ?_⟩
    by_cases hΓne : Γ.Nonempty
    · have hfeas := (hsolve Γ hΓne fun S hS ↦ (hU_mem S).mp (hΓU hS)).1
      have hgt : (solveBO Γ).2.2.1 < ∑ j : N, (solveBO Γ).2.2.2 j (S_hat j) := by
        rw [← allocationWelfare_def, hS_eff.allocationWelfare_eq]; linarith
      exact not_le_of_gt hgt (hfeas.2.2 S_hat hmem)
    · exact hΓne ⟨S_hat, hmem⟩
  have hstep_none : ∀ Γ, Γ ⊆ U_all → step Γ = none → P Γ := by
    intro Γ hΓU hstep hΓne
    dsimp [step] at hstep
    split_ifs at hstep with hlt
    have horacle : 0 ≤ (solveBO Γ).2.2.1 - efficientWelfare B' (solveBO Γ).2.2.2 :=
      not_lt.mp hlt
    have hsol := hsolve Γ hΓne fun S hS ↦ (hU_mem S).mp (hΓU hS)
    exact bo_cg_sound_and_terminates h0 h0_tilde hsub hv_nn hnonneg hzero_out hΓne
      (fun S hS ↦ (hU_mem S).mp (hΓU hS)) hsol.1 hsol.2 horacle
  have hΓ₀U : Γ₀ ⊆ U_all := fun S hS ↦ (hU_mem S).mpr (hΓ₀ hS)
  obtain ⟨k, hk, Γ, hΓ0, hstep_trace, _, hΓkU, hPk⟩ :=
    finite_cg_trace_terminates U_all P step hstep_some hstep_none (U_all.card - Γ₀.card)
      Γ₀ hΓ₀U le_rfl
  have hΓ_ne : ∀ t ≤ k, (Γ t).Nonempty := by
    intro t ht
    induction t with
    | zero => simpa only [hΓ0] using hΓ₀_ne
    | succ t' ih =>
      obtain ⟨S_t, _, _, _, hins⟩ := hstep_trace t' (Nat.lt_of_succ_le ht)
      rw [hins]
      exact Finset.insert_nonempty _ _
  refine ⟨k, hk, Γ, hΓ0, fun t ht ↦ ?_, hΓkU, hPk (hΓ_ne k le_rfl)⟩
  obtain ⟨S_t, hS_tU, hS_tnot, hstep_t, hins⟩ := hstep_trace t ht
  dsimp [step] at hstep_t
  split_ifs at hstep_t with hlt
  injection hstep_t with hS_eq
  have hS_eff := Classical.choose_spec
    (exists_isEfficientAllocation h0' (solveBO (Γ t)).2.2.2)
  rw [hS_eq] at hS_eff
  have hgt : (solveBO (Γ t)).2.2.1 < ∑ j : N, (solveBO (Γ t)).2.2.2 j (S_t j) := by
    rw [← allocationWelfare_def, hS_eff.allocationWelfare_eq]; linarith
  exact ⟨S_t, hS_tU, hS_tnot, hS_eff, hgt, hins⟩

end BOFormulation

/-! ### 4. Finite type-space specialization (Section 5.2, line 305) -/

section FiniteTypeSpace

variable {N M : Type*} [Fintype N] [DecidableEq N]

/-- Finite type-space specialization: if $\Theta_i(\vec{v}_{-i})$ is a finite nonempty set $T$,
then `wtPivot B Θ v i` equals the finite minimum
$\min_{\widetilde{v}_i \in T} w(\widetilde{v}_i, \vec{v}_{-i})$. -/
theorem wtPivot_eq_finset_inf'_of_finite_typeSpace {B : N → Finset (Finset M)}
    {Θ : Set (N → Finset M → ℝ)} {v : N → Finset M → ℝ} {i : N}
    {T : Finset (Finset M → ℝ)} (hT : T.Nonempty)
    (hT_eq : (T : Set (Finset M → ℝ)) = projectedTypeSpace Θ v i) :
    wtPivot B Θ v i =
      T.inf' hT (fun w_i ↦ efficientWelfare B (Function.update v i w_i)) := by
  let f : (Finset M → ℝ) → ℝ := fun w_i ↦ efficientWelfare B (Function.update v i w_i)
  rw [wtPivot_def, ← hT_eq, ← Finset.coe_image]
  refine le_antisymm ?_ ?_
  · obtain ⟨w_min, hw_min, hmin_eq⟩ := T.exists_mem_eq_inf' hT f
    rw [hmin_eq]
    exact csInf_le (T.image f).bddBelow (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hw_min))
  · refine le_csInf ⟨f hT.choose, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hT.choose_spec)⟩ ?_
    rintro _ hy
    obtain ⟨w_i, hw_i, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact Finset.inf'_le f hw_i

end FiniteTypeSpace

end Papers.arxiv_2505_13680
