module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Semih Kara, Yasin Sonmez, Can Kizilkale, Alex Kurzhanskiy, Nuno C. Martins, and Murat Arcak,
"Congestion Reduction in EV Charger Placement Using Traffic Equilibrium Models",
arXiv:2512.12081 (v1), https://arxiv.org/abs/2512.12081. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Atomic Route Assignments, Better-Response Heuristic, and Approximate Equilibrium

Formalizes the atomic driver route-assignment model, single-driver better-response heuristic,
comparison with Rosenthal's atomic congestion potential, and $\alpha$-approximate Nash equilibrium
criterion from Sections III-A,
V-D.1, and VI-D of
`2025_version.tex` (`arXiv:2512.12081v1`).

## Main declarations

- **Route loads, utilized routes, and $\alpha$-approximate atomic equilibrium**:
  - `Papers.arxiv_2512_12081.routeLoad`, `Papers.arxiv_2512_12081.usedRoutes`,
    `Papers.arxiv_2512_12081.mem_usedRoutes`,
    `Papers.arxiv_2512_12081.mem_usedRoutes_iff_exists`,
    `Papers.arxiv_2512_12081.apply_mem_usedRoutes`,
    `Papers.arxiv_2512_12081.usedRoutes_nonempty`,
    `Papers.arxiv_2512_12081.sum_routeLoad`,
    `Papers.arxiv_2512_12081.routeLoad_update_of_ne`,
    `Papers.arxiv_2512_12081.routeLoad_update_new_of_ne`,
    `Papers.arxiv_2512_12081.routeLoad_update_old_of_ne`.
  - `Papers.arxiv_2512_12081.IsApproxAtomicEquilibrium`,
    `Papers.arxiv_2512_12081.isApproxAtomicEquilibrium_iff_sup_le_inf`,
    `Papers.arxiv_2512_12081.isApproxAtomicEquilibrium_iff_sup_sub_inf_le`,
    `Papers.arxiv_2512_12081.isApproxAtomicEquilibrium_zero_iff`,
    `Papers.arxiv_2512_12081.isApproxAtomicEquilibrium_mono_alpha`,
    `Papers.arxiv_2512_12081.isApproxAtomicEquilibrium_of_minimal_delay`.
- **Better-response single-driver shift and Rosenthal's atomic potential**:
  - `Papers.arxiv_2512_12081.exists_highest_delay_agent`,
    `Papers.arxiv_2512_12081.betterResponseAgent`,
    `Papers.arxiv_2512_12081.betterResponseAgent_spec`,
    `Papers.arxiv_2512_12081.betterResponseTarget`,
    `Papers.arxiv_2512_12081.betterResponseTarget_spec`,
    `Papers.arxiv_2512_12081.betterResponseShift`,
    `Papers.arxiv_2512_12081.sum_routeLoad_betterResponseShift`,
    `Papers.arxiv_2512_12081.routeLoad_betterResponseShift_of_strict_improvement`,
    `Papers.arxiv_2512_12081.betterResponseShift_eq_self_iff`.
  - `Papers.arxiv_2512_12081.linkLoad`, `Papers.arxiv_2512_12081.atomicRouteCost`,
    `Papers.arxiv_2512_12081.rosenthalPotential`,
    `Papers.arxiv_2512_12081.rosenthalPotential_update_sub`,
    `Papers.arxiv_2512_12081.rosenthalPotential_lt_of_cost_lt`,
    `Papers.arxiv_2512_12081.rosenthalPotential_sub_ge_of_monotone`.
- **Concrete multi-agent atomic equilibrium witnesses**:
  - `Papers.arxiv_2512_12081.witnessApproxEq_three_agents`,
    `Papers.arxiv_2512_12081.witnessNotZeroEq_three_agents`,
    `Papers.arxiv_2512_12081.witnessBetterResponse_four_agents`.

## Source correspondence

Corresponds to `2025_version.tex` (`arXiv:2512.12081v1`):
- Section III-A (`\label{sec:queue-based-NE}`, lines 569–574) & Section V-D.1
  (`\label{sec:ne-route-assignments}`, lines 754–760): atomic driver route assignments,
  better-response heuristic, and Rosenthal potential comparison.
- Section VI-D (`\label{sec:queue-experiment-results}`, lines 825–829): $\alpha$-approximate Nash
  equilibrium criterion (`IsApproxAtomicEquilibrium`, `isApproxAtomicEquilibrium_iff_sup_le_inf`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12081

/-! ### Section 1: Route Loads, Utilized Routes, and Approximate Equilibrium -/

/-- Number of discrete agents assigned to route `r` under atomic assignment `a : Fin M → Fin R`. -/
def routeLoad {M R : ℕ} (a : Fin M → Fin R) (r : Fin R) : ℕ :=
  (Finset.univ.filter (fun m ↦ a m = r)).card

/-- Set of routes utilized by at least one agent under atomic assignment `a`. -/
def usedRoutes {M R : ℕ} (a : Fin M → Fin R) : Finset (Fin R) :=
  Finset.univ.filter (fun r ↦ 0 < routeLoad a r)

/-- Membership in `usedRoutes a` characterizes routes with positive load. -/
@[simp]
theorem mem_usedRoutes {M R : ℕ} (a : Fin M → Fin R) (r : Fin R) :
    r ∈ usedRoutes a ↔ 0 < routeLoad a r := by
  simp [usedRoutes]

/-- A route is utilized iff at least one agent is assigned to it. -/
theorem mem_usedRoutes_iff_exists {M R : ℕ} (a : Fin M → Fin R) (r : Fin R) :
    r ∈ usedRoutes a ↔ ∃ m : Fin M, a m = r := by
  rw [mem_usedRoutes, routeLoad, Finset.card_pos]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, (Finset.mem_filter.1 hm).2⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, hm⟩⟩⟩

/-- Every agent's assigned route belongs to `usedRoutes a`. -/
theorem apply_mem_usedRoutes {M R : ℕ} (a : Fin M → Fin R) (m : Fin M) :
    a m ∈ usedRoutes a :=
  (mem_usedRoutes_iff_exists a (a m)).2 ⟨m, rfl⟩

/-- When the agent population is nonempty (`[NeZero M]`), `usedRoutes a` is nonempty. -/
theorem usedRoutes_nonempty {M R : ℕ} [NeZero M] (a : Fin M → Fin R) :
    (usedRoutes a).Nonempty :=
  ⟨a ⟨0, NeZero.pos M⟩, apply_mem_usedRoutes a ⟨0, NeZero.pos M⟩⟩

/-- Total agent count across all routes equals `M`. -/
theorem sum_routeLoad {M R : ℕ} (a : Fin M → Fin R) :
    ∑ r : Fin R, routeLoad a r = M := by
  unfold routeLoad
  have hPart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset (Fin R)))
    (f := a) (fun _ _ ↦ Finset.mem_univ _)
  simpa using hPart.symm

private lemma card_filter_update_eq {M R : ℕ} (P : Fin R → Bool) (a : Fin M → Fin R)
    (m : Fin M) (r_new : Fin R) (hIff : P r_new = P (a m)) :
    (Finset.univ.filter (fun i : Fin M ↦ P (Function.update a m r_new i) = true)).card =
      (Finset.univ.filter (fun i : Fin M ↦ P (a i) = true)).card := by
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i = m
  · subst hi; simp [hIff]
  · simp [Function.update_of_ne hi]

private lemma card_filter_update_pos {M R : ℕ} (P : Fin R → Bool) (a : Fin M → Fin R)
    (m : Fin M) (r_new : Fin R) (hNew : P r_new = true) (hOld : P (a m) = false) :
    (Finset.univ.filter (fun i : Fin M ↦ P (Function.update a m r_new i) = true)).card =
      (Finset.univ.filter (fun i : Fin M ↦ P (a i) = true)).card + 1 := by
  have hNotMem : m ∉ Finset.univ.filter (fun i : Fin M ↦ P (a i) = true) := by simp [hOld]
  have hEq : Finset.univ.filter (fun i : Fin M ↦ P (Function.update a m r_new i) = true) =
      insert m (Finset.univ.filter (fun i : Fin M ↦ P (a i) = true)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hi : i = m
    · subst hi; simp [hNew]
    · simp [hi]
  rw [hEq, Finset.card_insert_of_notMem hNotMem]

private lemma card_filter_update_neg {M R : ℕ} (P : Fin R → Bool) (a : Fin M → Fin R)
    (m : Fin M) (r_new : Fin R) (hNew : P r_new = false) (hOld : P (a m) = true) :
    (Finset.univ.filter (fun i : Fin M ↦ P (Function.update a m r_new i) = true)).card + 1 =
      (Finset.univ.filter (fun i : Fin M ↦ P (a i) = true)).card := by
  have hMem : m ∈ Finset.univ.filter (fun i : Fin M ↦ P (a i) = true) := by simp [hOld]
  have hEq : Finset.univ.filter (fun i : Fin M ↦ P (Function.update a m r_new i) = true) =
      (Finset.univ.filter (fun i : Fin M ↦ P (a i) = true)).erase m := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hi : i = m
    · subst hi; simp [hNew]
    · simp [hi]
  rw [hEq, Finset.card_erase_add_one hMem]

/-- Shifting an agent `m` to `r_new` leaves the load of every route `r ∉ {a m, r_new}` unchanged. -/
theorem routeLoad_update_of_ne {M R : ℕ} (a : Fin M → Fin R) (m : Fin M) (r_new r : Fin R)
    (hOld : r ≠ a m) (hNew : r ≠ r_new) :
    routeLoad (Function.update a m r_new) r = routeLoad a r := by
  simpa [routeLoad] using card_filter_update_eq (fun x ↦ decide (x = r)) a m r_new
    (by simp [Ne.symm hNew, Ne.symm hOld])

/-- Shifting an agent `m` to a distinct route `r_new ≠ a m` increments `routeLoad` at `r_new`
by `1`. -/
theorem routeLoad_update_new_of_ne {M R : ℕ} (a : Fin M → Fin R) (m : Fin M) (r_new : Fin R)
    (hNe : r_new ≠ a m) :
    routeLoad (Function.update a m r_new) r_new = routeLoad a r_new + 1 := by
  simpa [routeLoad] using card_filter_update_pos (fun x ↦ decide (x = r_new)) a m r_new
    (by simp) (by simp [Ne.symm hNe])

/-- Shifting an agent `m` to a distinct route `r_new ≠ a m` decrements `routeLoad` at `a m`
by `1`. -/
theorem routeLoad_update_old_of_ne {M R : ℕ} (a : Fin M → Fin R) (m : Fin M) (r_new : Fin R)
    (hNe : r_new ≠ a m) :
    routeLoad (Function.update a m r_new) (a m) + 1 = routeLoad a (a m) := by
  simpa [routeLoad] using card_filter_update_neg (fun x ↦ decide (x = a m)) a m r_new
    (by simp [hNe]) (by simp)

/-- Approximate Nash equilibrium condition for atomic route assignments (Section VI-D, Eq. on
line 827 of `2512.12081v1`): the delay discrepancy between any two utilized routes is at most
`α` times the delay of every available route. -/
def IsApproxAtomicEquilibrium {M R : ℕ} (routeDelay : (Fin M → Fin R) → Fin R → ℝ)
    (α : ℝ) (a : Fin M → Fin R) : Prop :=
  ∀ r₁ ∈ usedRoutes a, ∀ r₂ ∈ usedRoutes a, ∀ r₃ : Fin R,
    |routeDelay a r₁ - routeDelay a r₂| ≤ α * routeDelay a r₃

/-- Equivalence of `IsApproxAtomicEquilibrium` with the explicit `Finset.sup'` / `Finset.inf'`
formulation $\max_{s,\tilde{s} \in R} |d_s - d_{\tilde{s}}| \le \alpha \min_{s \in S} d_s$. -/
theorem isApproxAtomicEquilibrium_iff_sup_le_inf {M R : ℕ} [NeZero R]
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (a : Fin M → Fin R) (hUsed : (usedRoutes a).Nonempty) :
    IsApproxAtomicEquilibrium routeDelay α a ↔
      (usedRoutes a ×ˢ usedRoutes a).sup' (hUsed.product hUsed)
        (fun p ↦ |routeDelay a p.1 - routeDelay a p.2|) ≤
          α * Finset.univ.inf' Finset.univ_nonempty (routeDelay a) := by
  constructor
  · intro hEq
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    rcases Finset.mem_product.1 hp with ⟨hr₁, hr₂⟩
    obtain ⟨r₃, _, hr₃⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (routeDelay a)
    rw [hr₃]; exact hEq p.1 hr₁ p.2 hr₂ r₃
  · intro hSup r₁ hr₁ r₂ hr₂ r₃
    have hp : (r₁, r₂) ∈ usedRoutes a ×ˢ usedRoutes a := Finset.mem_product.2 ⟨hr₁, hr₂⟩
    have hPair := Finset.le_sup' (fun p : Fin R × Fin R ↦ |routeDelay a p.1 - routeDelay a p.2|) hp
    have hInf := Finset.inf'_le (f := routeDelay a) (Finset.mem_univ r₃)
    exact hPair.trans (hSup.trans (mul_le_mul_of_nonneg_left hInf hα))

/-- Equivalence of `IsApproxAtomicEquilibrium` with the spread form
$\sup_{r \in R} d_r - \inf_{r \in R} d_r \le \alpha \inf_{r \in S} d_r$. -/
theorem isApproxAtomicEquilibrium_iff_sup_sub_inf_le {M R : ℕ} [NeZero R]
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (α : ℝ) (hα : 0 ≤ α)
    (a : Fin M → Fin R) (hUsed : (usedRoutes a).Nonempty) :
    IsApproxAtomicEquilibrium routeDelay α a ↔
      (usedRoutes a).sup' hUsed (routeDelay a) -
        (usedRoutes a).inf' hUsed (routeDelay a) ≤
          α * Finset.univ.inf' Finset.univ_nonempty (routeDelay a) := by
  rw [isApproxAtomicEquilibrium_iff_sup_le_inf routeDelay α hα a hUsed]
  set B := α * Finset.univ.inf' Finset.univ_nonempty (routeDelay a)
  constructor
  · intro hSup
    have hStep1 : ∀ r₂ ∈ usedRoutes a, (usedRoutes a).sup' hUsed (routeDelay a) - B ≤
        routeDelay a r₂ := by
      intro r₂ hr₂
      have hUp : (usedRoutes a).sup' hUsed (routeDelay a) ≤ B + routeDelay a r₂ := by
        refine Finset.sup'_le _ _ fun r₁ hr₁ ↦ ?_
        have hp : (r₁, r₂) ∈ usedRoutes a ×ˢ usedRoutes a := Finset.mem_product.2 ⟨hr₁, hr₂⟩
        have hP := Finset.le_sup'
          (fun p : Fin R × Fin R ↦ |routeDelay a p.1 - routeDelay a p.2|) hp
        have hSub : routeDelay a r₁ - routeDelay a r₂ ≤ B := (le_abs_self _).trans (hP.trans hSup)
        linarith
      linarith
    have hLow := Finset.le_inf' hUsed _ hStep1
    linarith
  · intro hSpread
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    rcases Finset.mem_product.1 hp with ⟨hr₁, hr₂⟩
    have h1 := Finset.le_sup' (f := routeDelay a) hr₁
    have h2 := Finset.inf'_le (f := routeDelay a) hr₂
    have h3 := Finset.inf'_le (f := routeDelay a) hr₁
    have h4 := Finset.le_sup' (f := routeDelay a) hr₂
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- At `α = 0`, `IsApproxAtomicEquilibrium` holds iff all utilized routes have identical delay. -/
theorem isApproxAtomicEquilibrium_zero_iff {M R : ℕ} [NeZero R]
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (a : Fin M → Fin R) :
    IsApproxAtomicEquilibrium routeDelay 0 a ↔
      ∀ r₁ ∈ usedRoutes a, ∀ r₂ ∈ usedRoutes a, routeDelay a r₁ = routeDelay a r₂ := by
  constructor
  · intro hEq r₁ hr₁ r₂ hr₂
    have h0 := hEq r₁ hr₁ r₂ hr₂ 0
    simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at h0
    exact h0
  · intro hAll r₁ hr₁ r₂ hr₂ r₃
    rw [hAll r₁ hr₁ r₂ hr₂, sub_self, abs_zero, zero_mul]

/-- `IsApproxAtomicEquilibrium` is monotone in `α` whenever route delays are nonnegative. -/
theorem isApproxAtomicEquilibrium_mono_alpha {M R : ℕ}
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (a : Fin M → Fin R)
    (hNonneg : ∀ r : Fin R, 0 ≤ routeDelay a r) {α β : ℝ} (hαβ : α ≤ β) :
    IsApproxAtomicEquilibrium routeDelay α a → IsApproxAtomicEquilibrium routeDelay β a := by
  intro hEq r₁ hr₁ r₂ hr₂ r₃
  exact (hEq r₁ hr₁ r₂ hr₂ r₃).trans (mul_le_mul_of_nonneg_right hαβ (hNonneg r₃))

/-- Any assignment in which every utilized route attains the global minimum delay across all
routes is an `α`-approximate equilibrium for any `0 ≤ α` when route delays are nonnegative. -/
theorem isApproxAtomicEquilibrium_of_minimal_delay {M R : ℕ}
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (a : Fin M → Fin R)
    (hMin : ∀ r₁ ∈ usedRoutes a, ∀ r₃ : Fin R, routeDelay a r₁ ≤ routeDelay a r₃)
    (hNonneg : ∀ r : Fin R, 0 ≤ routeDelay a r) {α : ℝ} (hα : 0 ≤ α) :
    IsApproxAtomicEquilibrium routeDelay α a := by
  intro r₁ hr₁ r₂ hr₂ r₃
  rw [le_antisymm (hMin r₁ hr₁ r₂) (hMin r₂ hr₂ r₁), sub_self, abs_zero]
  exact mul_nonneg hα (hNonneg r₃)

/-! ### Section 2: Better-Response Single-Driver Shift and Rosenthal's Atomic Potential -/

/-- When the agent population is nonempty, there exists an agent assigned to a utilized route
attaining the maximum delay among all utilized routes. -/
theorem exists_highest_delay_agent {M R : ℕ} [NeZero M]
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (a : Fin M → Fin R) :
    ∃ m : Fin M, ∀ r ∈ usedRoutes a, routeDelay a r ≤ routeDelay a (a m) := by
  obtain ⟨r_max, hr_max, hMax⟩ :=
    Finset.exists_max_image (usedRoutes a) (routeDelay a) (usedRoutes_nonempty a)
  obtain ⟨m, hm⟩ := (mem_usedRoutes_iff_exists a r_max).1 hr_max
  exact ⟨m, fun r hr ↦ hm ▸ hMax r hr⟩

/-- Chooses an agent `m : Fin M` currently assigned to a utilized route with maximum delay. -/
noncomputable def betterResponseAgent {M R : ℕ} [NeZero M]
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (a : Fin M → Fin R) : Fin M :=
  Classical.choose (exists_highest_delay_agent routeDelay a)

/-- The route of `betterResponseAgent routeDelay a` maximizes `routeDelay a` over utilized
routes. -/
theorem betterResponseAgent_spec {M R : ℕ} [NeZero M]
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (a : Fin M → Fin R) :
    ∀ r ∈ usedRoutes a,
      routeDelay a r ≤ routeDelay a (a (betterResponseAgent routeDelay a)) :=
  Classical.choose_spec (exists_highest_delay_agent routeDelay a)

/-- Chooses a minimum-delay route `r_min : Fin R`, keeping `a (betterResponseAgent routeDelay a)`
when no strictly lower-delay route exists. -/
noncomputable def betterResponseTarget {M R : ℕ} [NeZero M] [NeZero R]
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (a : Fin M → Fin R) : Fin R :=
  let m := betterResponseAgent routeDelay a
  let r₀ := Classical.choose
    (Finset.exists_min_image Finset.univ (routeDelay a) Finset.univ_nonempty)
  if routeDelay a r₀ < routeDelay a (a m) then r₀ else a m

/-- `betterResponseTarget routeDelay a` attains the global minimum delay across all routes. -/
theorem betterResponseTarget_spec {M R : ℕ} [NeZero M] [NeZero R]
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (a : Fin M → Fin R) :
    ∀ r : Fin R, routeDelay a (betterResponseTarget routeDelay a) ≤ routeDelay a r := by
  dsimp only [betterResponseTarget]
  set m := betterResponseAgent routeDelay a
  have hMin₀ := (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (routeDelay a) Finset.univ_nonempty)).2
  split_ifs with hLt
  · intro r; exact hMin₀ r (Finset.mem_univ r)
  · intro r
    have hLe : routeDelay a (a m) ≤
        routeDelay a (Classical.choose
          (Finset.exists_min_image Finset.univ (routeDelay a) Finset.univ_nonempty)) :=
      not_lt.1 hLt
    exact hLe.trans (hMin₀ r (Finset.mem_univ r))

/-- One iteration of the better-response heuristic (Sections III-A and V-D.1): shifts a single
driver from a highest-delay utilized route to a lowest-delay route. -/
noncomputable def betterResponseShift {M R : ℕ} [NeZero M] [NeZero R]
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (a : Fin M → Fin R) : Fin M → Fin R :=
  Function.update a (betterResponseAgent routeDelay a) (betterResponseTarget routeDelay a)

/-- `betterResponseShift` preserves total agent count `M`. -/
theorem sum_routeLoad_betterResponseShift {M R : ℕ} [NeZero M] [NeZero R]
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (a : Fin M → Fin R) :
    ∑ r : Fin R, routeLoad (betterResponseShift routeDelay a) r = M :=
  sum_routeLoad (betterResponseShift routeDelay a)

/-- When a strictly lower-delay route exists, `betterResponseShift` increments the target route's
load by `1` and decrements the source route's load by `1`. -/
theorem routeLoad_betterResponseShift_of_strict_improvement {M R : ℕ} [NeZero M] [NeZero R]
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (a : Fin M → Fin R)
    (hImp : ∃ r₁ ∈ usedRoutes a, ∃ r₂ : Fin R, routeDelay a r₂ < routeDelay a r₁) :
    let m := betterResponseAgent routeDelay a
    let r_min := betterResponseTarget routeDelay a
    r_min ≠ a m ∧
    routeLoad (betterResponseShift routeDelay a) r_min = routeLoad a r_min + 1 ∧
    routeLoad (betterResponseShift routeDelay a) (a m) + 1 = routeLoad a (a m) := by
  dsimp only
  set m := betterResponseAgent routeDelay a
  set r_min := betterResponseTarget routeDelay a
  rcases hImp with ⟨r₁, hr₁, r₂, hlt⟩
  have h1 := betterResponseTarget_spec routeDelay a r₂
  have h2 := betterResponseAgent_spec routeDelay a r₁ hr₁
  have hStrict : routeDelay a r_min < routeDelay a (a m) :=
    lt_of_le_of_lt h1 (lt_of_lt_of_le hlt h2)
  have hNe : r_min ≠ a m := fun hEq ↦ lt_irrefl _ (hEq ▸ hStrict)
  exact ⟨hNe, routeLoad_update_new_of_ne a m r_min hNe, routeLoad_update_old_of_ne a m r_min hNe⟩

/-- `betterResponseShift` leaves the assignment unchanged iff every utilized route already has
minimal delay across all routes. -/
theorem betterResponseShift_eq_self_iff {M R : ℕ} [NeZero M] [NeZero R]
    (routeDelay : (Fin M → Fin R) → Fin R → ℝ) (a : Fin M → Fin R) :
    betterResponseShift routeDelay a = a ↔
      ∀ r₁ ∈ usedRoutes a, ∀ r₂ : Fin R, routeDelay a r₁ ≤ routeDelay a r₂ := by
  constructor
  · intro hFix r₁ hr₁ r₂
    have hApp : betterResponseShift routeDelay a (betterResponseAgent routeDelay a) =
        a (betterResponseAgent routeDelay a) :=
      congrFun hFix (betterResponseAgent routeDelay a)
    dsimp only [betterResponseShift] at hApp; rw [Function.update_self] at hApp
    have h1 := betterResponseAgent_spec routeDelay a r₁ hr₁
    have h2 : routeDelay a (a (betterResponseAgent routeDelay a)) ≤ routeDelay a r₂ := by
      rw [← hApp]; exact betterResponseTarget_spec routeDelay a r₂
    exact h1.trans h2
  · intro hOpt
    set m := betterResponseAgent routeDelay a
    have hNotLt : ¬ routeDelay a (Classical.choose
        (Finset.exists_min_image Finset.univ (routeDelay a) Finset.univ_nonempty)) <
        routeDelay a (a m) :=
      not_lt.2 (hOpt (a m) (apply_mem_usedRoutes a m) _)
    have hTarget : betterResponseTarget routeDelay a = a m := by
      dsimp only [betterResponseTarget]; split_ifs with hLt
      · exact absurd hLt hNotLt
      · rfl
    dsimp only [betterResponseShift]; rw [hTarget, Function.update_eq_self]

/-- Number of agents whose assigned route traverses link `l`. -/
noncomputable def linkLoad {M R : ℕ} {L : Type*} (routeLinks : Fin R → Finset L)
    (a : Fin M → Fin R) (l : L) : ℕ := by
  classical
  exact (Finset.univ.filter (fun m : Fin M ↦ l ∈ routeLinks (a m))).card

/-- Total delay of route `r` under atomic assignment `a` given link-route incidence `routeLinks`
and integer-load link delay functions `linkDelay`. -/
noncomputable def atomicRouteCost {M R : ℕ} {L : Type*} (routeLinks : Fin R → Finset L)
    (linkDelay : L → ℕ → ℝ) (a : Fin M → Fin R) (r : Fin R) : ℝ :=
  ∑ l ∈ routeLinks r, linkDelay l (linkLoad routeLinks a l)

/-- Rosenthal's atomic congestion potential $\Phi_{\mathrm{atom}}(a) = \sum_l \sum_{k=1}^{n_l(a)}
d_l(k)$ for separable link delays `linkDelay`. -/
noncomputable def rosenthalPotential {M R : ℕ} {L : Type*} [Fintype L]
    (routeLinks : Fin R → Finset L) (linkDelay : L → ℕ → ℝ) (a : Fin M → Fin R) : ℝ :=
  ∑ l : L, ∑ k ∈ Finset.Icc 1 (linkLoad routeLinks a l), linkDelay l k

private lemma sum_Icc_one_succ (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), f k) = (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) := by
  have hEq : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hNotMem : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
  rw [hEq, Finset.sum_insert hNotMem, add_comm]

private lemma linkLoad_eq_card_decide {M R : ℕ} {L : Type*} (routeLinks : Fin R → Finset L)
    (a : Fin M → Fin R) (l : L) [DecidablePred (fun r : Fin R ↦ l ∈ routeLinks r)] :
    linkLoad routeLinks a l =
      (Finset.univ.filter (fun m : Fin M ↦ decide (l ∈ routeLinks (a m)) = true)).card := by
  classical
  unfold linkLoad
  refine congrArg Finset.card (Finset.ext fun m ↦ ?_)
  simp

private lemma linkLoad_update_of_mem_notMem {M R : ℕ} {L : Type*}
    (routeLinks : Fin R → Finset L) (a : Fin M → Fin R) (m : Fin M) (r_new : Fin R) (l : L)
    (hNew : l ∈ routeLinks r_new) (hOld : l ∉ routeLinks (a m)) :
    linkLoad routeLinks (Function.update a m r_new) l = linkLoad routeLinks a l + 1 := by
  classical
  simp only [linkLoad_eq_card_decide]
  exact card_filter_update_pos (fun r ↦ decide (l ∈ routeLinks r)) a m r_new
    (by simp [hNew]) (by simp [hOld])

private lemma linkLoad_update_of_notMem_mem {M R : ℕ} {L : Type*}
    (routeLinks : Fin R → Finset L) (a : Fin M → Fin R) (m : Fin M) (r_new : Fin R) (l : L)
    (hNew : l ∉ routeLinks r_new) (hOld : l ∈ routeLinks (a m)) :
    linkLoad routeLinks (Function.update a m r_new) l + 1 = linkLoad routeLinks a l := by
  classical
  simp only [linkLoad_eq_card_decide]
  exact card_filter_update_neg (fun r ↦ decide (l ∈ routeLinks r)) a m r_new
    (by simp [hNew]) (by simp [hOld])

private lemma linkLoad_update_of_iff {M R : ℕ} {L : Type*}
    (routeLinks : Fin R → Finset L) (a : Fin M → Fin R) (m : Fin M) (r_new : Fin R) (l : L)
    (hIff : l ∈ routeLinks r_new ↔ l ∈ routeLinks (a m)) :
    linkLoad routeLinks (Function.update a m r_new) l = linkLoad routeLinks a l := by
  classical
  simp only [linkLoad_eq_card_decide]
  exact card_filter_update_eq (fun r ↦ decide (l ∈ routeLinks r)) a m r_new (by simp [hIff])

/-- Exact Rosenthal atomic potential difference identity: shifting agent `m` from `a m` to
`r_new` changes $\Phi_{\mathrm{atom}}$ by `routeCost_after(r_new) - routeCost_before(a m)`. -/
theorem rosenthalPotential_update_sub {M R : ℕ} {L : Type*} [Fintype L]
    (routeLinks : Fin R → Finset L) (linkDelay : L → ℕ → ℝ)
    (a : Fin M → Fin R) (m : Fin M) (r_new : Fin R) :
    rosenthalPotential routeLinks linkDelay (Function.update a m r_new) -
      rosenthalPotential routeLinks linkDelay a =
      atomicRouteCost routeLinks linkDelay (Function.update a m r_new) r_new -
        atomicRouteCost routeLinks linkDelay a (a m) := by
  classical
  let a' := Function.update a m r_new
  have hPoint : ∀ l : L,
      ((∑ k ∈ Finset.Icc 1 (linkLoad routeLinks a' l), linkDelay l k) -
        (∑ k ∈ Finset.Icc 1 (linkLoad routeLinks a l), linkDelay l k)) =
      ((if l ∈ routeLinks r_new then linkDelay l (linkLoad routeLinks a' l) else 0) -
        (if l ∈ routeLinks (a m) then linkDelay l (linkLoad routeLinks a l) else 0)) := by
    intro l
    by_cases hNew : l ∈ routeLinks r_new <;> by_cases hOld : l ∈ routeLinks (a m)
    · have hLoad := linkLoad_update_of_iff routeLinks a m r_new l ⟨fun _ ↦ hOld, fun _ ↦ hNew⟩
      simp [a', hLoad, hNew, hOld]
    · have hLoad := linkLoad_update_of_mem_notMem routeLinks a m r_new l hNew hOld
      simp only [a', hLoad, hNew, hOld, ↓reduceIte, sub_zero]; rw [sum_Icc_one_succ]; ring
    · have hLoad := linkLoad_update_of_notMem_mem routeLinks a m r_new l hNew hOld
      simp only [a', ← hLoad, hNew, hOld, ↓reduceIte, zero_sub]; rw [sum_Icc_one_succ]; ring
    · have hLoad := linkLoad_update_of_iff routeLinks a m r_new l
        ⟨fun h ↦ absurd h hNew, fun h ↦ absurd h hOld⟩
      simp [a', hLoad, hNew, hOld]
  unfold rosenthalPotential atomicRouteCost
  rw [← Finset.sum_sub_distrib]
  have hSum : (∑ l : L,
      ((∑ k ∈ Finset.Icc 1 (linkLoad routeLinks a' l), linkDelay l k) -
        (∑ k ∈ Finset.Icc 1 (linkLoad routeLinks a l), linkDelay l k))) =
      ∑ l : L,
        ((if l ∈ routeLinks r_new then linkDelay l (linkLoad routeLinks a' l) else 0) -
          (if l ∈ routeLinks (a m) then linkDelay l (linkLoad routeLinks a l) else 0)) :=
    Finset.sum_congr rfl fun l _ ↦ hPoint l
  rw [hSum, Finset.sum_sub_distrib]
  simp [a', Finset.sum_ite_mem]

/-- Strict potential decrease: whenever `routeCost_after(r_new) < routeCost_before(a m)`,
shifting agent `m` to `r_new` strictly decreases Rosenthal's atomic potential. -/
theorem rosenthalPotential_lt_of_cost_lt {M R : ℕ} {L : Type*} [Fintype L]
    (routeLinks : Fin R → Finset L) (linkDelay : L → ℕ → ℝ)
    (a : Fin M → Fin R) (m : Fin M) (r_new : Fin R)
    (hLt : atomicRouteCost routeLinks linkDelay (Function.update a m r_new) r_new <
      atomicRouteCost routeLinks linkDelay a (a m)) :
    rosenthalPotential routeLinks linkDelay (Function.update a m r_new) <
      rosenthalPotential routeLinks linkDelay a := by
  linarith [rosenthalPotential_update_sub routeLinks linkDelay a m r_new]

/-- Monotonicity comparison: for non-decreasing link delays, the potential change is bounded below
by `routeCost_before(r_new) - routeCost_before(a m)`. -/
theorem rosenthalPotential_sub_ge_of_monotone {M R : ℕ} {L : Type*} [Fintype L]
    (routeLinks : Fin R → Finset L) (linkDelay : L → ℕ → ℝ)
    (hMono : ∀ l : L, Monotone (linkDelay l))
    (a : Fin M → Fin R) (m : Fin M) (r_new : Fin R) :
    atomicRouteCost routeLinks linkDelay a r_new - atomicRouteCost routeLinks linkDelay a (a m) ≤
      rosenthalPotential routeLinks linkDelay (Function.update a m r_new) -
        rosenthalPotential routeLinks linkDelay a := by
  rw [rosenthalPotential_update_sub]
  refine sub_le_sub_right (Finset.sum_le_sum fun l hl ↦ hMono l ?_) _
  by_cases hOld : l ∈ routeLinks (a m)
  · have hEq := linkLoad_update_of_iff routeLinks a m r_new l ⟨fun _ ↦ hOld, fun _ ↦ hl⟩
    omega
  · have hInc := linkLoad_update_of_mem_notMem routeLinks a m r_new l hl hOld
    omega

/-! ### Section 3: Concrete Multi-Agent Atomic Equilibrium Witnesses -/

/-- Two-link singleton-route incidence map for concrete atomic equilibrium witnesses. -/
def witnessRouteLinks (r : Fin 2) : Finset (Fin 2) := {r}

/-- Symmetric linear link delay `100 + n` for concrete atomic equilibrium witnesses. -/
def witnessLinkDelay (_ : Fin 2) (n : ℕ) : ℝ := 100 + (n : ℝ)

/-- Three-agent assignment splitting `2` agents onto route `0` and `1` agent onto route `1`. -/
def witnessAssignThree : Fin 3 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 1

/-- Four-agent assignment placing `3` agents on route `0` and `1` agent on route `1`. -/
def witnessAssignFour : Fin 4 → Fin 2
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1

private lemma witnessLinkLoad_eq_routeLoad {M : ℕ} (a : Fin M → Fin 2) (l : Fin 2) :
    linkLoad witnessRouteLinks a l = routeLoad a l := by
  classical
  unfold linkLoad routeLoad
  refine congrArg Finset.card (Finset.ext fun m ↦ ?_)
  simp [witnessRouteLinks, eq_comm]

private lemma witness_two_link_cost {M : ℕ} (a : Fin M → Fin 2) (r : Fin 2) :
    atomicRouteCost witnessRouteLinks witnessLinkDelay a r = 100 + (routeLoad a r : ℝ) := by
  simp only [atomicRouteCost, witnessRouteLinks, witnessLinkDelay, Finset.sum_singleton]
  rw [witnessLinkLoad_eq_routeLoad]

private lemma witnessRouteLoad_three (r : Fin 2) :
    routeLoad witnessAssignThree r = if r = 0 then 2 else 1 := by
  fin_cases r <;> decide

private lemma witnessAtomicCost_three (r : Fin 2) :
    atomicRouteCost witnessRouteLinks witnessLinkDelay witnessAssignThree r =
      if r = 0 then 102 else 101 := by
  rw [witness_two_link_cost, witnessRouteLoad_three]; fin_cases r <;> norm_num

/-- Three discrete agents split `2`-and-`1` across two symmetric links with free-flow delay `100`
form a `(1 / 100)`-approximate Nash equilibrium (`|102 - 101| = 1 ≤ 0.01 * 101`). -/
theorem witnessApproxEq_three_agents :
    IsApproxAtomicEquilibrium (atomicRouteCost witnessRouteLinks witnessLinkDelay) (1 / 100)
      witnessAssignThree := by
  intro r₁ _ r₂ _ r₃
  rw [witnessAtomicCost_three r₁, witnessAtomicCost_three r₂, witnessAtomicCost_three r₃]
  fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;> norm_num

/-- Because three atomic agents cannot split equally across two routes, the `2`-and-`1` split is
not an exact (`α = 0`) equilibrium, demonstrating why positive `α` is essential. -/
theorem witnessNotZeroEq_three_agents :
    ¬ IsApproxAtomicEquilibrium (atomicRouteCost witnessRouteLinks witnessLinkDelay) 0
      witnessAssignThree := by
  intro hZero
  have hEq := (isApproxAtomicEquilibrium_zero_iff
    (atomicRouteCost witnessRouteLinks witnessLinkDelay) witnessAssignThree).1 hZero
    0 (by simp [usedRoutes, witnessRouteLoad_three])
    1 (by simp [usedRoutes, witnessRouteLoad_three])
  rw [witnessAtomicCost_three 0, witnessAtomicCost_three 1] at hEq
  norm_num at hEq

/-- On four atomic agents starting at `witnessAssignFour`, shifting agent `0` from route `0` to
route `1` strictly decreases `rosenthalPotential` and achieves `(1 / 100)`-approximate Nash
equilibrium. -/
theorem witnessBetterResponse_four_agents :
    let a₁ := Function.update witnessAssignFour 0 1
    ¬ IsApproxAtomicEquilibrium (atomicRouteCost witnessRouteLinks witnessLinkDelay) (1 / 100)
      witnessAssignFour ∧
    rosenthalPotential witnessRouteLinks witnessLinkDelay a₁ <
      rosenthalPotential witnessRouteLinks witnessLinkDelay witnessAssignFour ∧
    IsApproxAtomicEquilibrium (atomicRouteCost witnessRouteLinks witnessLinkDelay)
      (1 / 100) a₁ := by
  dsimp only
  let a₁ := Function.update witnessAssignFour 0 1
  have hRoute₀ : ∀ r : Fin 2, routeLoad witnessAssignFour r = if r = 0 then 3 else 1 := by
    intro r; fin_cases r <;> decide
  have hRoute₁ : ∀ r : Fin 2, routeLoad a₁ r = 2 := by
    intro r; fin_cases r
    · have h0 := routeLoad_update_old_of_ne witnessAssignFour 0 1 (by decide)
      change routeLoad a₁ 0 + 1 = routeLoad witnessAssignFour 0 at h0
      rw [hRoute₀ 0] at h0; simp only [↓reduceIte] at h0
      change routeLoad a₁ 0 = 2; omega
    · dsimp only
      have h1 := routeLoad_update_new_of_ne witnessAssignFour 0 1 (by decide)
      change routeLoad a₁ 1 = routeLoad witnessAssignFour 1 + 1 at h1
      rw [hRoute₀ 1] at h1; norm_num at h1; exact h1
  have hCost₀ : ∀ r : Fin 2,
      atomicRouteCost witnessRouteLinks witnessLinkDelay witnessAssignFour r =
        if r = 0 then 103 else 101 := by
    intro r; rw [witness_two_link_cost, hRoute₀]; fin_cases r <;> norm_num
  have hCost₁ : ∀ r : Fin 2,
      atomicRouteCost witnessRouteLinks witnessLinkDelay a₁ r = 102 := by
    intro r; rw [witness_two_link_cost, hRoute₁]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    have h0Mem : (0 : Fin 2) ∈ usedRoutes witnessAssignFour := by
      simp only [usedRoutes, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hRoute₀ 0]; norm_num
    have h1Mem : (1 : Fin 2) ∈ usedRoutes witnessAssignFour := by
      simp only [usedRoutes, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hRoute₀ 1]; norm_num
    have hIneq := hEq 0 h0Mem 1 h1Mem 1
    rw [hCost₀ 0, hCost₀ 1] at hIneq; norm_num at hIneq
  · apply rosenthalPotential_lt_of_cost_lt
    have ha₀0 : witnessAssignFour 0 = 0 := rfl
    rw [ha₀0, hCost₁ 1, hCost₀ 0]; norm_num
  · intro r₁ _ r₂ _ r₃
    rw [hCost₁ r₁, hCost₁ r₂, hCost₁ r₃]; norm_num

end Papers.arxiv_2512_12081
