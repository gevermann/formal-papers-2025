module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bugra Kilictas, Faruk Alpay, "The
   phi-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a
   Quantitative Application to Sensory Depletion", arXiv:2508.10650,
   https://arxiv.org/abs/2508.10650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.Dynamics.Amenable.BanachDensity
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2508_10650.QuantitativeDepletion
public import Papers.arxiv_2508_10650.SensoryDepletion
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Non-Periodic Depletion Lower Bounds, Nonlinear Comparison, and Finite Witness

Formalization of non-periodic and nonlinear quantitative depletion bounds together with the
two-dimensional finite witness
from Section 5 of Alpay and Kilictas (*The $\Phi$-Process: Operator--Algebraic Embeddings of
Possibilities, Transfinite Stabilization, and a Quantitative Application to Sensory Depletion*,
`arXiv:2508.10650`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_10650.counterexample_lowerBanachDensity_bound_fails`: refutation of the
  $\frac{\rho}{1 - \rho}\underline{D}\,\delta\|v\|$ lower bound on even integers where both
  `ProbabilityTheory.lowerAsymptoticDensity` and `MulAction.lowerBanachDensity` equal $1 / 2$.
- `Papers.arxiv_2508_10650.lowerBanachDensity_pos_exists_boundedGap`,
  `Papers.arxiv_2508_10650.nonperiodic_linearDiffTraj_boundedGap_ge`,
  `Papers.arxiv_2508_10650.nonperiodic_linearDiffTraj_boundedGap_liminf`,
  `Papers.arxiv_2508_10650.nonperiodic_depletion_boundedGap`,
  `Papers.arxiv_2508_10650.nonperiodic_depletion_of_lowerBanachDensity_pos`: uniformly
  bounded-gap lower bound $\frac{\rho^{G+1}}{1 - \rho^{G+1}}\delta\|v\|$ and Banach-density
  bridge.
- `Papers.arxiv_2508_10650.nonlinear_sensoryTraj_sub_cutOff_ge_linearDiffTraj`,
  `Papers.arxiv_2508_10650.nonlinear_depletion_boundedGap_eventually`,
  `Papers.arxiv_2508_10650.nonlinear_depletion_boundedGap`,
  `Papers.arxiv_2508_10650.nonlinear_depletion_kappa_one`,
  `Papers.arxiv_2508_10650.counterexample_nonlinear_delta_scaled_fails`: nonlinear incremental
  comparison recursion with parameter $\kappa \in (0, 1]$, linear divergence at $\kappa = 1$, and
  refutation of the $\kappa\delta$-rescaled formula.
- `Papers.arxiv_2508_10650.finTwoLpToEuclidean`,
  `Papers.arxiv_2508_10650.example_finite_witness`: explicit two-dimensional realization on
  $L^1(\mathrm{Fin}\, 2, \mathrm{count})$ and `EuclideanSpace ℝ (Fin 2)` with $\rho = 4 / 5$.

## Source correspondence

- `\label{prop:nonperiodic}`(A): `counterexample_lowerBanachDensity_bound_fails`,
  `lowerBanachDensity_pos_exists_boundedGap`, `nonperiodic_linearDiffTraj_boundedGap_ge`,
  `nonperiodic_linearDiffTraj_boundedGap_liminf`, `nonperiodic_depletion_boundedGap`,
  `nonperiodic_depletion_of_lowerBanachDensity_pos`.
- `\label{prop:nonperiodic}`(B): `nonlinear_sensoryTraj_sub_cutOff_ge_linearDiffTraj`,
  `nonlinear_depletion_boundedGap_eventually`, `nonlinear_depletion_boundedGap`,
  `nonlinear_depletion_kappa_one`, `counterexample_nonlinear_delta_scaled_fails`.
- `\label{ex:finite}`: `finTwoLpToEuclidean`, `finTwoLpToEuclidean_apply`,
  `finTwoLpToEuclidean_nonneg`, `finTwoLpToEuclidean_inj`, `example_finite_witness`.

## Formalization Notes

- In `\label{prop:nonperiodic}`(A) (`arXiv:2508.10650v1`), the literal lower bound
  $\liminf_{n \to \infty} \|\Delta_n\| \ge \frac{\rho}{1 - \rho}\underline{D}\,\delta\|v\|$ fails
  on the even integers under both `ProbabilityTheory.lowerAsymptoticDensity` and
  `MulAction.lowerBanachDensity` ($\underline{D} = 1 / 2$, $\rho = 1 / 2$:
  $\liminf_n \|\Delta_n\| = 1 / 3 < 1 / 2$; `counterexample_lowerBanachDensity_bound_fails`).
  Positive lower Banach density implies uniformly bounded gaps
  (`lowerBanachDensity_pos_exists_boundedGap`) and therefore a strictly positive bounded-gap
  $\liminf$ (`nonperiodic_depletion_of_lowerBanachDensity_pos`).
- In `\label{prop:nonperiodic}`(B) (`arXiv:2508.10650v1`), the comparison recursion
  $\tilde{\Delta}_{n+1} = \kappa(\tilde{\Delta}_n + d_n)$ replaces the decay factor $\rho$ by
  $\kappa$ for $\kappa \in (0, 1)$ (`nonlinear_depletion_boundedGap`) and diverges linearly when
  $\kappa = 1$ (`nonlinear_depletion_kappa_one`), rather than scaling $\delta$ to $\kappa\delta$
  while keeping $\rho$ unchanged (`counterexample_nonlinear_delta_scaled_fails`).
-/

@[expose] public section

namespace Papers.arxiv_2508_10650

section NonperiodicAndDensity

open Filter MeasureTheory Set
open scoped Topology NNReal

private lemma even_add_one_int (z : ℤ) : Even (1 + z) ↔ ¬ Even z := by
  rw [Int.even_iff, Int.even_iff]
  omega

/-- Erratum counterexample for `\label{prop:nonperiodic}`(A): on the even integers
`A = {t : ℕ | Even t}` (extended to `AZ = {g : Multiplicative ℤ | Even g.toAdd}`), both
`ProbabilityTheory.lowerAsymptoticDensity A = 1 / 2` and
`MulAction.lowerBanachDensity (Multiplicative ℤ) AZ = 1 / 2`, yet with $\rho = 1 / 2$,
$\delta = 1$, $v = 1 \in \mathbb{R}$, we have $\|\Delta_{2q}\| < 1 / 3$ for all $q$ and
$\liminf_{n \to \infty} \|\Delta_n\| \le \frac{1}{3} < \frac{1}{2} =
\frac{\rho}{1 - \rho} \underline{D}\,\delta\|v\|$. -/
theorem counterexample_lowerBanachDensity_bound_fails :
    let μ : Measure (Fin 1) := Measure.count
    let F : Set (Fin 1) := Set.univ
    let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
    let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
    let ρ : ℝ := 1 / 2
    let B : ℝ → ℝ := fun z ↦ ρ * z
    let A : Set ℕ := {t : ℕ | Even t}
    let AZ : Set (Multiplicative ℤ) := {g : Multiplicative ℤ | Even g.toAdd}
    ProbabilityTheory.lowerAsymptoticDensity A = 1 / 2 ∧
    MulAction.lowerBanachDensity (Multiplicative ℤ) AZ = 1 / 2 ∧
    ∃ s : ℕ → Lp ℝ 1 μ,
      (∀ t, 0 ≤ s t) ∧
      (∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u) ∧
      (∀ t ∈ A, 1 ≤ E (s t) - E (cutOffLp F hF (s t))) ∧
      (∀ q : ℕ, ‖sensoryTraj B E s (2 * q) -
          sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) (2 * q)‖ < 1 / 3) ∧
      Filter.liminf (fun n ↦ ‖sensoryTraj B E s n -
          sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n‖) atTop <
        (ρ / (1 - ρ)) * MulAction.lowerBanachDensity (Multiplicative ℤ) AZ * 1 * ‖(1 : ℝ)‖ := by
  let μ : Measure (Fin 1) := Measure.count
  let F : Set (Fin 1) := Set.univ
  let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
  let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
  let ρ : ℝ := 1 / 2
  let B : ℝ → ℝ := fun z ↦ ρ * z
  let A : Set ℕ := {t : ℕ | Even t}
  let AZ : Set (Multiplicative ℤ) := {g : Multiplicative ℤ | Even g.toAdd}
  have hlowA : ProbabilityTheory.lowerAsymptoticDensity A = 1 / 2 :=
    ProbabilityTheory.hasAsymptoticDensity_even.lowerAsymptoticDensity_eq
  have hBanach : MulAction.lowerBanachDensity (Multiplicative ℤ) AZ = 1 / 2 := by
    let x0 : Multiplicative ℤ := Multiplicative.ofAdd 0
    let x1 : Multiplicative ℤ := Multiplicative.ofAdd 1
    have hx_ne : x0 ≠ x1 := by
      intro h
      have h' := congrArg Multiplicative.toAdd h
      simp [x0, x1] at h'
    let F0 : Finset (Multiplicative ℤ) := {x0, x1}
    have hF0_ne : F0.Nonempty := ⟨x0, by simp [F0]⟩
    have hF0_card : F0.card = 2 := Finset.card_pair hx_ne
    have horb_half : ∀ y : Multiplicative ℤ,
        MulAction.orbitDensity (Multiplicative ℤ) AZ F0 y = 1 / 2 := by
      intro y
      rw [MulAction.orbitDensity_def, hF0_card]
      by_cases hy : Even y.toAdd
      · have hset : {g : Multiplicative ℤ | g ∈ F0 ∧ g • y ∈ AZ} = {x0} := by
          ext g
          simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
            Set.mem_singleton_iff, F0, AZ, smul_eq_mul, toAdd_mul]
          constructor
          · rintro ⟨rfl | rfl, hg⟩
            · rfl
            · exfalso
              have hx1_add : x1.toAdd = 1 := rfl
              rw [hx1_add, even_add_one_int] at hg
              exact hg hy
          · rintro rfl
            refine ⟨Or.inl rfl, ?_⟩
            have hx0_add : x0.toAdd = 0 := rfl
            simpa [hx0_add] using hy
        rw [hset, Set.ncard_singleton]
        norm_num
      · have hset : {g : Multiplicative ℤ | g ∈ F0 ∧ g • y ∈ AZ} = {x1} := by
          ext g
          simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
            Set.mem_singleton_iff, F0, AZ, smul_eq_mul, toAdd_mul]
          constructor
          · rintro ⟨rfl | rfl, hg⟩
            · exfalso
              have hx0_add : x0.toAdd = 0 := rfl
              simp only [hx0_add, zero_add] at hg
              exact hy hg
            · rfl
          · rintro rfl
            refine ⟨Or.inr rfl, ?_⟩
            have hx1_add : x1.toAdd = 1 := rfl
            rw [hx1_add, even_add_one_int]
            exact hy
        rw [hset, Set.ncard_singleton]
        norm_num
    have hlbd_F0 : MulAction.lowerBanachDensityOn (Multiplicative ℤ) AZ F0 = 1 / 2 := by
      rw [MulAction.lowerBanachDensityOn_def]
      have hrange : Set.range (MulAction.orbitDensity (Multiplicative ℤ) AZ F0) = {1 / 2} := by
        ext r
        simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ horb_half y, fun hr ↦ ⟨1, hr ▸ horb_half 1⟩⟩
      rw [hrange, csInf_singleton]
    have hle_banach : 1 / 2 ≤ MulAction.lowerBanachDensity (Multiplicative ℤ) AZ :=
      hlbd_F0 ▸ MulAction.lowerBanachDensityOn_le_lowerBanachDensity AZ hF0_ne
    have hbanach_le : MulAction.lowerBanachDensity (Multiplicative ℤ) AZ ≤ 1 / 2 := by
      rw [MulAction.lowerBanachDensity_def]
      refine csSup_le ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩ ?_
      rintro r ⟨F1, hF1, rfl⟩
      classical
      let P : Multiplicative ℤ → Prop := fun g ↦ g ∈ AZ
      have hsum_card : (F1.filter P).card + (F1.filter (fun g ↦ ¬ P g)).card = F1.card := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        calc
          ∑ x ∈ F1, ((if P x then 1 else 0) + if ¬P x then 1 else 0)
              = ∑ _x ∈ F1, 1 := Finset.sum_congr rfl fun g _ ↦ by by_cases hg : P g <;> simp [hg]
          _ = F1.card := by simp
      have hset0 : {g : Multiplicative ℤ | g ∈ F1 ∧ g • (1 : Multiplicative ℤ) ∈ AZ} =
          ((F1.filter P : Finset (Multiplicative ℤ)) : Set (Multiplicative ℤ)) := by
        ext g
        simp [P]
      have hset1 : {g : Multiplicative ℤ | g ∈ F1 ∧ g • x1 ∈ AZ} =
          ((F1.filter (fun g ↦ ¬ P g) : Finset (Multiplicative ℤ)) : Set (Multiplicative ℤ)) := by
        ext g
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, P, AZ, smul_eq_mul,
          toAdd_mul]
        have hx1_add : x1.toAdd = 1 := rfl
        rw [hx1_add, add_comm g.toAdd 1, even_add_one_int]
      have horb_sum : MulAction.orbitDensity (Multiplicative ℤ) AZ F1 1 +
          MulAction.orbitDensity (Multiplicative ℤ) AZ F1 x1 = 1 := by
        rw [MulAction.orbitDensity_def, MulAction.orbitDensity_def, hset0, hset1,
          Set.ncard_coe_finset, Set.ncard_coe_finset, ← add_div, ← Nat.cast_add, hsum_card,
          div_self (by exact_mod_cast hF1.card_pos.ne')]
      have hbdd : BddBelow (Set.range (MulAction.orbitDensity (Multiplicative ℤ) AZ F1)) :=
        ⟨0, fun _ ⟨y, hy⟩ ↦ hy ▸ by
          rw [MulAction.orbitDensity_def]
          exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
      have h1 : MulAction.lowerBanachDensityOn (Multiplicative ℤ) AZ F1 ≤
          MulAction.orbitDensity (Multiplicative ℤ) AZ F1 1 := by
        rw [MulAction.lowerBanachDensityOn_def]
        exact csInf_le hbdd ⟨1, rfl⟩
      have h2 : MulAction.lowerBanachDensityOn (Multiplicative ℤ) AZ F1 ≤
          MulAction.orbitDensity (Multiplicative ℤ) AZ F1 x1 := by
        rw [MulAction.lowerBanachDensityOn_def]
        exact csInf_le hbdd ⟨x1, rfl⟩
      linarith
    exact le_antisymm hbanach_le hle_banach
  refine ⟨hlowA, hBanach, ?_⟩
  have h1_mem : MemLp (fun _ : Fin 1 ↦ (1 : ℝ)) 1 μ := (memLp_top_const (1 : ℝ)).mono_exponent
    le_top
  let oneLp : Lp ℝ 1 μ := h1_mem.toLp (fun _ ↦ 1)
  have hone0 : 0 ≤ oneLp := by
    rw [← Lp.coeFn_nonneg]
    refine Measure.ae_count_iff.mpr fun i ↦ ?_
    rw [Measure.ae_count_iff.mp h1_mem.coeFn_toLp i]
    norm_num
  have hE1 : E oneLp = 1 := by
    change L1.integralCLM' ℝ oneLp = 1
    rw [← L1.integral_eq' ℝ, L1.integral_eq_integral, integral_fintype (L1.integrable_coeFn oneLp)]
    simp [oneLp, μ]
  have hE_pos : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u := fun u hu ↦ by
    change 0 ≤ L1.integralCLM' ℝ u
    rw [← L1.integral_eq' ℝ, L1.integral_eq_integral]
    exact integral_nonneg_of_ae ((Lp.coeFn_nonneg u).mpr hu)
  have hcut_zero : ∀ u : Lp ℝ 1 μ, cutOffLp F hF u = 0 := fun u ↦ by
    refine Lp.ext ?_
    filter_upwards [cutOffLp_ae F hF u, Lp.coeFn_zero ℝ 1 μ] with x hcut hzero
    rw [hcut, hzero]
    simp [F]
  let s : ℕ → Lp ℝ 1 μ := fun t ↦ if Even t then oneLp else 0
  have hs0 : ∀ t, 0 ≤ s t := fun t ↦ by
    dsimp [s]
    split_ifs
    · exact hone0
    · exact le_rfl
  have hd_val : ∀ t, E (s t) - E (cutOffLp F hF (s t)) = if Even t then (1 : ℝ) else 0 :=
    fun t ↦ by
      rw [hcut_zero (s t), map_zero, sub_zero]
      dsimp [s]
      split_ifs
      · exact hE1
      · exact map_zero E
  have hd_ge : ∀ t ∈ A, 1 ≤ E (s t) - E (cutOffLp F hF (s t)) := fun t ht ↦ by
    rw [hd_val t]
    simp only [A, Set.mem_ofPred_eq] at ht
    simp [ht]
  let Δ : ℕ → ℝ := fun n ↦
    sensoryTraj B E s n - sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n
  have hΔ_eq : ∀ n, Δ n = linearDiffTraj ρ (fun t ↦ E (s t) - E (cutOffLp F hF (s t))) n :=
    fun n ↦ sensoryTraj_sub_cutOff_eq_linearDiffTraj F hF ρ E s n
  have hΔ_nn : ∀ n, 0 ≤ Δ n := fun n ↦ by
    rw [hΔ_eq]
    exact linearDiffTraj_nonneg (by norm_num) (fun t ↦ by rw [hd_val]; split_ifs <;> norm_num) n
  have hstep : ∀ n, Δ (n + 1) = (1 / 2 : ℝ) * (Δ n + if Even n then 1 else 0) := fun n ↦ by
    rw [hΔ_eq (n + 1), linearDiffTraj_succ, hΔ_eq n, hd_val n, smul_eq_mul]
  have hclosed : ∀ q : ℕ, Δ (2 * q) = (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ q) := fun q ↦ by
    induction q with
    | zero => simp [Δ]
    | succ q ih =>
      have hev : Even (2 * q) := ⟨q, by ring⟩
      have hodd : ¬ Even (2 * q + 1) := by simp
      have h1 : Δ (2 * q + 1) = (1 / 2 : ℝ) * (Δ (2 * q) + 1) := by
        rw [hstep (2 * q)]
        simp [hev]
      have h2 : Δ (2 * (q + 1)) = (1 / 2 : ℝ) * Δ (2 * q + 1) := by
        rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, hstep (2 * q + 1)]
        simp [hodd]
      rw [h2, h1, ih, pow_succ']
      ring
  have heven_norm_lt : ∀ q : ℕ, ‖Δ (2 * q)‖ < 1 / 3 := fun q ↦ by
    rw [Real.norm_of_nonneg (hΔ_nn (2 * q)), hclosed q]
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ q := by positivity
    linarith
  have hfreq : ∃ᶠ n in atTop, ‖Δ n‖ ≤ 1 / 3 := by
    rw [frequently_atTop]
    intro a
    exact ⟨2 * a, by omega, (heven_norm_lt a).le⟩
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖Δ n‖) :=
    Filter.isBoundedUnder_of ⟨0, fun n ↦ norm_nonneg _⟩
  have hlim_lt : Filter.liminf (fun n ↦ ‖Δ n‖) atTop <
      (ρ / (1 - ρ)) * MulAction.lowerBanachDensity (Multiplicative ℤ) AZ * 1 * ‖(1 : ℝ)‖ := by
    have hle : Filter.liminf (fun n ↦ ‖Δ n‖) atTop ≤ 1 / 3 :=
      Filter.liminf_le_of_frequently_le hfreq hbdd
    rw [hBanach]
    dsimp [ρ]
    norm_num at hle ⊢
    exact hle.trans_lt (by norm_num)
  exact ⟨s, hs0, hE_pos, hd_ge, heven_norm_lt, hlim_lt⟩

/-- If an extension `AZ : Set (Multiplicative ℤ)` has strictly positive lower Banach density
`0 < MulAction.lowerBanachDensity (Multiplicative ℤ) AZ`, then the induced nonnegative event set
`{t : ℕ | Multiplicative.ofAdd (t : ℤ) ∈ AZ}` has uniformly bounded gaps `G : ℕ`. -/
theorem lowerBanachDensity_pos_exists_boundedGap (AZ : Set (Multiplicative ℤ))
    (hpos : 0 < MulAction.lowerBanachDensity (Multiplicative ℤ) AZ) :
    ∃ G : ℕ, ∀ a : ℕ,
      ∃ t ∈ Finset.Ico a (a + (G + 1)), Multiplicative.ofAdd (t : ℤ) ∈ AZ := by
  have hbdd : BddAbove {r : ℝ | ∃ F : Finset (Multiplicative ℤ),
      F.Nonempty ∧ r = MulAction.lowerBanachDensityOn (Multiplicative ℤ) AZ F} :=
    ⟨1, fun _ ⟨_, _, hr⟩ ↦ hr ▸ by
      have _ : Nonempty (Multiplicative ℤ) := ⟨1⟩
      exact MulAction.lowerBanachDensityOn_le_one _ _⟩
  have hne : {r : ℝ | ∃ F : Finset (Multiplicative ℤ),
      F.Nonempty ∧ r = MulAction.lowerBanachDensityOn (Multiplicative ℤ) AZ F}.Nonempty :=
    ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩
  rw [MulAction.lowerBanachDensity_def] at hpos
  obtain ⟨_, ⟨F, hF, rfl⟩, hFpos⟩ := (lt_csSup_iff hbdd hne).mp hpos
  let m : ℤ := F.inf' hF Multiplicative.toAdd
  let M : ℤ := F.sup' hF Multiplicative.toAdd
  have hm_le_M : m ≤ M := by
    obtain ⟨g0, hg0⟩ := hF
    exact (Finset.inf'_le Multiplicative.toAdd hg0).trans
      (Finset.le_sup' Multiplicative.toAdd hg0)
  refine ⟨(M - m).toNat, fun a ↦ ?_⟩
  let y : Multiplicative ℤ := Multiplicative.ofAdd ((a : ℤ) - m)
  have hb_orb : BddBelow (Set.range (MulAction.orbitDensity (Multiplicative ℤ) AZ F)) :=
    ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ by
      rw [MulAction.orbitDensity_def]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  have hy_pos : 0 < MulAction.orbitDensity (Multiplicative ℤ) AZ F y := by
    rw [MulAction.lowerBanachDensityOn_def] at hFpos
    exact hFpos.trans_le (csInf_le hb_orb ⟨y, rfl⟩)
  rw [MulAction.orbitDensity_def] at hy_pos
  have hncard_pos :
      0 < ({g : Multiplicative ℤ | g ∈ F ∧ g • y ∈ AZ} : Set (Multiplicative ℤ)).ncard := by
    by_contra h0
    have hz :
        ({g : Multiplicative ℤ | g ∈ F ∧ g • y ∈ AZ} : Set (Multiplicative ℤ)).ncard = 0 := by
      omega
    rw [hz, Nat.cast_zero, zero_div] at hy_pos
    exact lt_irrefl 0 hy_pos
  obtain ⟨g, hgF, hgy⟩ := Set.nonempty_of_ncard_ne_zero hncard_pos.ne'
  have hgm : m ≤ g.toAdd := Finset.inf'_le Multiplicative.toAdd hgF
  have hgM : g.toAdd ≤ M := Finset.le_sup' Multiplicative.toAdd hgF
  have hadd_ge : (a : ℤ) ≤ (g • y).toAdd := by
    change (a : ℤ) ≤ (g * y).toAdd
    rw [toAdd_mul]
    simp only [y, toAdd_ofAdd]
    omega
  have hadd_le : (g • y).toAdd ≤ (a : ℤ) + (M - m) := by
    change (g * y).toAdd ≤ (a : ℤ) + (M - m)
    rw [toAdd_mul]
    simp only [y, toAdd_ofAdd]
    omega
  let t : ℕ := (g • y).toAdd.toNat
  have ht_coe : (t : ℤ) = (g • y).toAdd := Int.toNat_of_nonneg (by omega)
  have ht_ge : a ≤ t := by omega
  have ht_lt : t < a + ((M - m).toNat + 1) := by omega
  have ht_mem : Multiplicative.ofAdd (t : ℤ) ∈ AZ := by
    rw [ht_coe]
    simpa [smul_eq_mul] using hgy
  exact ⟨t, Finset.mem_Ico.mpr ⟨ht_ge, ht_lt⟩, ht_mem⟩

private lemma geom_shifted_sum_np {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m : ℕ} (hm : 1 ≤ m)
    (r q : ℕ) :
    ∑ k ∈ Finset.range q, ρ ^ (r + k * m) = ρ ^ r * (1 - ρ ^ (q * m)) / (1 - ρ ^ m) := by
  have hρm : ρ ^ m < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hne : ρ ^ m ≠ 1 := hρm.ne
  have hgeom := geom_sum_eq hne q
  have hsum_eq : ∑ k ∈ Finset.range q, ρ ^ (r + k * m) =
      ρ ^ r * ∑ k ∈ Finset.range q, (ρ ^ m) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add, mul_comm k m, pow_mul]
  rw [hsum_eq, hgeom, mul_div_assoc', ← pow_mul, mul_comm m q]
  have h1 : 1 - ρ ^ m ≠ 0 := sub_ne_zero.mpr hne.symm
  have h2 : ρ ^ m - 1 = -(1 - ρ ^ m) := by ring
  have h3 : ρ ^ (q * m) - 1 = -(1 - ρ ^ (q * m)) := by ring
  rw [h2, h3]
  field_simp

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [PartialOrder H] [IsOrderedAddMonoid H] [PosSMulMono ℝ H]

/-- Finite-$n$ quantitative lower bound under bounded inter-event gaps `G`: if every block
`[a, a + G + 1)` contains some time `t` with `δ • v ≤ d t`, then at every step `n : ℕ`,
$\frac{\rho^{G+1}(1 - (\rho^{G+1})^{\lfloor n/(G+1)\rfloor})}{1 - \rho^{G+1}} \delta v \le
\Delta_n$. -/
theorem nonperiodic_linearDiffTraj_boundedGap_ge {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (G : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {v : H} (hv : 0 ≤ v)
    {d : ℕ → H} (hd0 : ∀ t, 0 ≤ d t)
    (hgap : ∀ a : ℕ, ∃ t ∈ Finset.Ico a (a + (G + 1)), δ • v ≤ d t) (n : ℕ) :
    ((ρ ^ (G + 1) * (1 - (ρ ^ (G + 1)) ^ (n / (G + 1))) / (1 - ρ ^ (G + 1))) * δ) • v ≤
      linearDiffTraj ρ d n := by
  let L := G + 1
  have hL : 1 ≤ L := Nat.succ_pos G
  let q := n / L
  have hqL : q * L ≤ n := Nat.div_mul_le_self n L
  let pick : ℕ → ℕ := fun k ↦ Classical.choose (hgap (n - (k + 1) * L))
  have hpick_spec : ∀ k ∈ Finset.range q,
      n - (k + 1) * L ≤ pick k ∧ pick k < n - (k + 1) * L + L ∧ δ • v ≤ d (pick k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hspec := Classical.choose_spec (hgap (n - (k + 1) * L))
    rw [Finset.mem_Ico] at hspec
    exact ⟨hspec.1.1, hspec.1.2, hspec.2⟩
  have hinj : Set.InjOn pick (Finset.range q) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hs1 := hpick_spec k₁ (Finset.mem_range.mpr hk₁)
    have hs2 := hpick_spec k₂ (Finset.mem_range.mpr hk₂)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmul1 : (k₁ + 1) * L ≤ k₂ * L := Nat.mul_le_mul_right L hlt
      have hmul2 : (k₂ + 1) * L ≤ q * L := Nat.mul_le_mul_right L hk₂
      have hk2_add : (k₂ + 1) * L = k₂ * L + L := Nat.add_one_mul k₂ L
      have hk2_ub : k₂ * L + L ≤ n := hk2_add ▸ hmul2.trans hqL
      have h1 : pick k₂ < n - k₂ * L := by omega
      have h2 : n - k₂ * L ≤ n - (k₁ + 1) * L := by omega
      have : pick k₂ < pick k₁ := lt_of_lt_of_le h1 (h2.trans hs1.1)
      omega
    · have hmul1 : (k₂ + 1) * L ≤ k₁ * L := Nat.mul_le_mul_right L hlt
      have hmul2 : (k₁ + 1) * L ≤ q * L := Nat.mul_le_mul_right L hk₁
      have hk1_add : (k₁ + 1) * L = k₁ * L + L := Nat.add_one_mul k₁ L
      have hk1_ub : k₁ * L + L ≤ n := hk1_add ▸ hmul2.trans hqL
      have h1 : pick k₁ < n - k₁ * L := by omega
      have h2 : n - k₁ * L ≤ n - (k₂ + 1) * L := by omega
      have : pick k₁ < pick k₂ := lt_of_lt_of_le h1 (h2.trans hs2.1)
      omega
  let I : Finset ℕ := (Finset.range q).image pick
  have hI_sub : I ⊆ Finset.range n := by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.mem_range] at hk ⊢
    have hs := hpick_spec k (Finset.mem_range.mpr hk)
    have hmul : (k + 1) * L ≤ q * L := Nat.mul_le_mul_right L hk
    have hk_add : (k + 1) * L = k * L + L := Nat.add_one_mul k L
    have hub : k * L + L ≤ n := hk_add ▸ hmul.trans hqL
    omega
  have hsum_le : ∑ k ∈ Finset.range q, ρ ^ (L + k * L) • (δ • v) ≤
      ∑ t ∈ I, ρ ^ (n - t) • d t := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have hs := hpick_spec k hk
    have hmul : (k + 1) * L ≤ q * L := Nat.mul_le_mul_right L hk'
    have hub : (k + 1) * L ≤ n := hmul.trans hqL
    have hexp_le : n - pick k ≤ L + k * L := by
      have : (k + 1) * L = k * L + L := Nat.add_one_mul k L
      omega
    have hpow_le : ρ ^ (L + k * L) ≤ ρ ^ (n - pick k) :=
      pow_le_pow_of_le_one hρ0.le hρ1.le hexp_le
    calc
      ρ ^ (L + k * L) • (δ • v)
          ≤ ρ ^ (n - pick k) • (δ • v) :=
            smul_le_smul_of_nonneg_right hpow_le (smul_nonneg hδ hv)
      _ ≤ ρ ^ (n - pick k) • d (pick k) :=
            smul_le_smul_of_nonneg_left hs.2.2 (pow_nonneg hρ0.le _)
  have hsum_eq : ∑ k ∈ Finset.range q, ρ ^ (L + k * L) • (δ • v) =
      ((ρ ^ L * (1 - (ρ ^ L) ^ q) / (1 - ρ ^ L)) * δ) • v := by
    have hcomb : ∀ k ∈ Finset.range q,
        ρ ^ (L + k * L) • (δ • v) = (ρ ^ (L + k * L) * δ) • v := fun k _ ↦ smul_smul _ _ _
    rw [Finset.sum_congr rfl hcomb, ← Finset.sum_smul, ← Finset.sum_mul,
      geom_shifted_sum_np hρ0 hρ1 hL L q, ← pow_mul, mul_comm L q]
  calc
    ((ρ ^ L * (1 - (ρ ^ L) ^ q) / (1 - ρ ^ L)) * δ) • v
        = ∑ k ∈ Finset.range q, ρ ^ (L + k * L) • (δ • v) := hsum_eq.symm
    _ ≤ ∑ t ∈ I, ρ ^ (n - t) • d t := hsum_le
    _ ≤ linearDiffTraj ρ d n := sum_subset_le_linearDiffTraj hρ0.le hd0 hI_sub

/-- $\varepsilon$-tail norm lower bound under uniformly bounded gaps `G` in an order-detecting
norm space: for every $\varepsilon > 0$, eventually
$\frac{\rho^{G+1}}{1 - \rho^{G+1}} \delta \|v\| - \varepsilon \le \|\Delta_n\|$. -/
theorem nonperiodic_linearDiffTraj_boundedGap_eventually [IsOrderDetectingNorm H]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (G : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {v : H} (hv : 0 ≤ v)
    {d : ℕ → H} (hd0 : ∀ t, 0 ≤ d t)
    (hgap : ∀ a : ℕ, ∃ t ∈ Finset.Ico a (a + (G + 1)), δ • v ≤ d t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (ρ ^ (G + 1) / (1 - ρ ^ (G + 1))) * δ * ‖v‖ - ε ≤ ‖linearDiffTraj ρ d n‖ := by
  let r : ℝ := ρ ^ (G + 1)
  have hr0 : 0 ≤ r := pow_nonneg hρ0.le _
  have hr1 : r < 1 := pow_lt_one₀ hρ0.le hρ1 (Nat.succ_ne_zero G)
  let g : ℕ → ℝ := fun n ↦ (r * (1 - r ^ (n / (G + 1))) / (1 - r)) * δ * ‖v‖
  have hlim_q : Tendsto (fun n : ℕ ↦ n / (G + 1)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * (G + 1), fun n hn ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos G)).mpr hn
  have hpow : Tendsto (fun n : ℕ ↦ r ^ (n / (G + 1))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hlim_q
  have hg_lim : Tendsto g atTop (𝓝 ((r / (1 - r)) * δ * ‖v‖)) := by
    convert ((((tendsto_const_nhds (x := r)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      hpow)).div_const (1 - r)).mul_const δ).mul_const ‖v‖ using 1
    ring
  have hev_lt : ∀ᶠ n in atTop, (r / (1 - r)) * δ * ‖v‖ - ε < g n :=
    hg_lim.eventually (Ioi_mem_nhds (sub_lt_self _ hε))
  filter_upwards [hev_lt] with n hn
  have hord := nonperiodic_linearDiffTraj_boundedGap_ge hρ0 hρ1 G hδ hv hd0 hgap n
  have hcoeff_nn : 0 ≤ (r * (1 - r ^ (n / (G + 1))) / (1 - r)) * δ := by
    have h1 : 0 ≤ 1 - r ^ (n / (G + 1)) := sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)
    have h2 : 0 < 1 - r := sub_pos.mpr hr1
    positivity
  have hnorm_ord := norm_le_norm_of_isOrderDetectingNorm (smul_nonneg hcoeff_nn hv) hord
  rw [norm_smul, Real.norm_of_nonneg hcoeff_nn] at hnorm_ord
  exact hn.le.trans hnorm_ord

/-- Asymptotic $\liminf$ norm bound for `\label{prop:nonperiodic}`(A2) under bounded gaps `G` and
norm-bounded increments:
$\frac{\rho^{G+1}}{1 - \rho^{G+1}}\delta\|v\| \le \liminf_{n \to \infty} \|\Delta_n\|$. -/
theorem nonperiodic_linearDiffTraj_boundedGap_liminf [IsOrderDetectingNorm H]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (G : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {v : H} (hv : 0 ≤ v)
    {d : ℕ → H} (hd0 : ∀ t, 0 ≤ d t)
    (hgap : ∀ a : ℕ, ∃ t ∈ Finset.Ico a (a + (G + 1)), δ • v ≤ d t)
    (hdbdd : ∃ M : ℝ, ∀ t, ‖d t‖ ≤ M) :
    (ρ ^ (G + 1) / (1 - ρ ^ (G + 1))) * δ * ‖v‖ ≤
      Filter.liminf (fun n ↦ ‖linearDiffTraj ρ d n‖) atTop := by
  obtain ⟨M, hM⟩ := hdbdd
  have hcb : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖linearDiffTraj ρ d n‖) :=
    Filter.isCoboundedUnder_ge_of_le atTop (x := (ρ / (1 - ρ)) * M)
      (norm_linearDiffTraj_le hρ0.le hρ1 hM)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := nonperiodic_linearDiffTraj_boundedGap_eventually hρ0 hρ1 G hδ hv hd0 hgap hε
  have hlim := Filter.le_liminf_of_le hcb hev
  linarith

private lemma cutOffDiff_nonneg {S K : Type*} [MeasurableSpace S] {μ : Measure S}
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ) [NormedAddCommGroup K] [NormedSpace ℝ K]
    [PartialOrder K]
    (E : Lp ℝ 1 μ →L[ℝ] K) (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (s : ℕ → Lp ℝ 1 μ) (hs : ∀ t, 0 ≤ s t) (t : ℕ) :
    0 ≤ E (s t) - E (cutOffLp F hF (s t)) := by
  have hdiff : 0 ≤ E (s t - cutOffLp F hF (s t)) :=
    hE (sub_nonneg.mpr (cutOffLp_le_self F hF (hs t)))
  simpa only [map_sub] using hdiff

/-- Non-periodic bounded-gap depletion bound directly on `sensoryTraj` and `cutOffLp` for bounded
nonnegative stimuli $(s_n)$. -/
theorem nonperiodic_depletion_boundedGap {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ) [IsOrderDetectingNorm H]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (G : ℕ)
    (E : Lp ℝ 1 μ →L[ℝ] H) (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (s : ℕ → Lp ℝ 1 μ) (hs : ∀ t, 0 ≤ s t) (hsbdd : ∃ M : ℝ, ∀ t, ‖s t‖ ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ) {v : H} (hv : 0 ≤ v)
    (hgap : ∀ a : ℕ, ∃ t ∈ Finset.Ico a (a + (G + 1)),
      δ • v ≤ E (s t) - E (cutOffLp F hF (s t))) :
    (ρ ^ (G + 1) / (1 - ρ ^ (G + 1))) * δ * ‖v‖ ≤
      Filter.liminf (fun n ↦ ‖sensoryTraj (fun z ↦ ρ • z) E s n -
        sensoryTraj (fun z ↦ ρ • z) E (fun k ↦ cutOffLp F hF (s k)) n‖) atTop := by
  let d : ℕ → H := fun k ↦ E (s k) - E (cutOffLp F hF (s k))
  have hd0 : ∀ t, 0 ≤ d t := cutOffDiff_nonneg F hF E hE s hs
  obtain ⟨M, hM⟩ := hsbdd
  have hdbdd : ∃ M' : ℝ, ∀ t, ‖d t‖ ≤ M' := ⟨2 * ‖E‖ * M, fun t ↦ by
    have hnorm : ‖d t‖ ≤ ‖E (s t)‖ + ‖E (cutOffLp F hF (s t))‖ := norm_sub_le _ _
    have h1 : ‖E (s t)‖ ≤ ‖E‖ * M :=
      (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _))
    have hcut_norm : ‖cutOffLp F hF (s t)‖ ≤ M :=
      ((cutOffLp F hF).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (norm_cutOffLp_le_one F hF)).trans (hM t))
    have h2 : ‖E (cutOffLp F hF (s t))‖ ≤ ‖E‖ * M :=
      (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left hcut_norm (norm_nonneg _))
    linarith⟩
  have hcongr : (fun n ↦ ‖sensoryTraj (fun z ↦ ρ • z) E s n -
      sensoryTraj (fun z ↦ ρ • z) E (fun k ↦ cutOffLp F hF (s k)) n‖) =
      fun n ↦ ‖linearDiffTraj ρ d n‖ := by
    funext n
    rw [sensoryTraj_sub_cutOff_eq_linearDiffTraj]
  rw [hcongr]
  exact nonperiodic_linearDiffTraj_boundedGap_liminf hρ0 hρ1 G hδ hv hd0 hgap hdbdd

/-- Repaired Banach-density depletion lower bound: if the event set induced by
`AZ : Set (Multiplicative ℤ)` has strictly positive lower Banach density
`0 < MulAction.lowerBanachDensity (Multiplicative ℤ) AZ`, `0 < δ`, and `0 < v` in an
order-detecting norm space `H`, then `liminf_{n → ∞} ‖Δ_n‖` is strictly positive and bounded
below by $\frac{\rho^{G+1}}{1 - \rho^{G+1}}\delta\|v\|$ for the bounded gap `G` guaranteed by
positive lower Banach density. -/
theorem nonperiodic_depletion_of_lowerBanachDensity_pos {S : Type*} [MeasurableSpace S]
    {μ : Measure S} (F : Set S) (hF : NullMeasurableSet Fᶜ μ) [IsOrderDetectingNorm H]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (E : Lp ℝ 1 μ →L[ℝ] H) (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (s : ℕ → Lp ℝ 1 μ) (hs : ∀ t, 0 ≤ s t) (hsbdd : ∃ M : ℝ, ∀ t, ‖s t‖ ≤ M)
    {δ : ℝ} (hδ : 0 < δ) {v : H} (hv : 0 < v)
    (AZ : Set (Multiplicative ℤ))
    (hAZ_pos : 0 < MulAction.lowerBanachDensity (Multiplicative ℤ) AZ)
    (hAZ_event : ∀ t : ℕ, Multiplicative.ofAdd (t : ℤ) ∈ AZ →
      δ • v ≤ E (s t) - E (cutOffLp F hF (s t))) :
    ∃ G : ℕ,
      0 < (ρ ^ (G + 1) / (1 - ρ ^ (G + 1))) * δ * ‖v‖ ∧
      (ρ ^ (G + 1) / (1 - ρ ^ (G + 1))) * δ * ‖v‖ ≤
        Filter.liminf (fun n ↦ ‖sensoryTraj (fun z ↦ ρ • z) E s n -
          sensoryTraj (fun z ↦ ρ • z) E (fun k ↦ cutOffLp F hF (s k)) n‖) atTop := by
  obtain ⟨G, hG⟩ := lowerBanachDensity_pos_exists_boundedGap AZ hAZ_pos
  have hgap : ∀ a : ℕ, ∃ t ∈ Finset.Ico a (a + (G + 1)),
      δ • v ≤ E (s t) - E (cutOffLp F hF (s t)) := fun a ↦ by
    obtain ⟨t, ht, hmem⟩ := hG a
    exact ⟨t, ht, hAZ_event t hmem⟩
  have hnorm_v_pos : 0 < ‖v‖ := by
    simpa using norm_lt_norm_of_isOrderDetectingNorm (le_refl (0 : H)) hv
  have hpos_coeff : 0 < (ρ ^ (G + 1) / (1 - ρ ^ (G + 1))) * δ * ‖v‖ := by
    have hpow_pos : 0 < ρ ^ (G + 1) := pow_pos hρ0 _
    have hsub_pos : 0 < 1 - ρ ^ (G + 1) :=
      sub_pos.mpr (pow_lt_one₀ hρ0.le hρ1 (Nat.succ_ne_zero G))
    positivity
  exact ⟨G, hpos_coeff,
    nonperiodic_depletion_boundedGap F hF hρ0 hρ1 G E hE s hs hsbdd hδ.le hv.le hgap⟩

end NonperiodicAndDensity

section NonlinearComparison

open Filter MeasureTheory Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [PartialOrder H] [IsOrderedAddMonoid H] [PosSMulMono ℝ H]

/-- Comparison inequality for `\label{prop:nonperiodic}`(B): if `B` is monotone with incremental
lower bound `κ • w ≤ B (x + w) - B x` for `0 ≤ w` and `0 ≤ κ`, then the nonlinear surgical gap
dominates the linear comparison recursion `linearDiffTraj κ d n` at every time `n`. -/
theorem nonlinear_sensoryTraj_sub_cutOff_ge_linearDiffTraj {S : Type*} [MeasurableSpace S]
    {μ : Measure S} (F : Set S) (hF : NullMeasurableSet Fᶜ μ)
    (B : H → H) (hB : Monotone B) {κ : ℝ} (hκ : 0 ≤ κ)
    (hB_inc : ∀ x : H, ∀ ⦃w : H⦄, 0 ≤ w → κ • w ≤ B (x + w) - B x)
    (E : Lp ℝ 1 μ →L[ℝ] H) (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (s : ℕ → Lp ℝ 1 μ) (hs : ∀ t, 0 ≤ s t) (n : ℕ) :
    linearDiffTraj κ (fun k ↦ E (s k) - E (cutOffLp F hF (s k))) n ≤
      sensoryTraj B E s n - sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [linearDiffTraj_succ, sensoryTraj_succ, sensoryTraj_succ]
    let xc := sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n
    let xi := sensoryTraj B E s n
    let ec := E (cutOffLp F hF (s n))
    let ei := E (s n)
    have hxc_le_xi : xc ≤ xi := sensoryTraj_cutOff_le_intact F hF B hB E hE s hs n
    have hec_le_ei : ec ≤ ei := by
      have hdiff : 0 ≤ E (s n - cutOffLp F hF (s n)) :=
        hE (sub_nonneg.mpr (cutOffLp_le_self F hF (hs n)))
      rw [map_sub] at hdiff
      exact sub_nonneg.mp hdiff
    let w : H := (xi - xc) + (ei - ec)
    have hw_nn : 0 ≤ w := add_nonneg (sub_nonneg.mpr hxc_le_xi) (sub_nonneg.mpr hec_le_ei)
    have hsum_eq : (xc + ec) + w = xi + ei := by dsimp [w]; abel
    have hstep1 : κ • (linearDiffTraj κ (fun k ↦ E (s k) - E (cutOffLp F hF (s k))) n +
        (ei - ec)) ≤ κ • w :=
      smul_le_smul_of_nonneg_left (add_le_add ih le_rfl) hκ
    have hstep2 : κ • w ≤ B (xi + ei) - B (xc + ec) := by
      rw [← hsum_eq]
      exact hB_inc (xc + ec) hw_nn
    exact hstep1.trans hstep2

/-- Tail-eventual nonlinear depletion bound for `\label{prop:nonperiodic}`(B) when `κ ∈ (0, 1)`:
replaces the decay factor $\rho$ by $\kappa$. -/
theorem nonlinear_depletion_boundedGap_eventually {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ) [IsOrderDetectingNorm H]
    (B : H → H) (hB : Monotone B) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hB_inc : ∀ x : H, ∀ ⦃w : H⦄, 0 ≤ w → κ • w ≤ B (x + w) - B x)
    (G : ℕ) (E : Lp ℝ 1 μ →L[ℝ] H) (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (s : ℕ → Lp ℝ 1 μ) (hs : ∀ t, 0 ≤ s t) {δ : ℝ} (hδ : 0 ≤ δ) {v : H} (hv : 0 ≤ v)
    (hgap : ∀ a : ℕ, ∃ t ∈ Finset.Ico a (a + (G + 1)),
      δ • v ≤ E (s t) - E (cutOffLp F hF (s t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (κ ^ (G + 1) / (1 - κ ^ (G + 1))) * δ * ‖v‖ - ε ≤
        ‖sensoryTraj B E s n - sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n‖ := by
  let d : ℕ → H := fun k ↦ E (s k) - E (cutOffLp F hF (s k))
  have hd0 : ∀ t, 0 ≤ d t := cutOffDiff_nonneg F hF E hE s hs
  have hev := nonperiodic_linearDiffTraj_boundedGap_eventually hκ0 hκ1 G hδ hv hd0 hgap hε
  filter_upwards [hev] with n hn
  have hcomp := nonlinear_sensoryTraj_sub_cutOff_ge_linearDiffTraj F hF B hB hκ0.le hB_inc
    E hE s hs n
  have hlin_nn : 0 ≤ linearDiffTraj κ d n := linearDiffTraj_nonneg hκ0.le hd0 n
  have hnorm_le := norm_le_norm_of_isOrderDetectingNorm hlin_nn hcomp
  exact hn.trans hnorm_le

/-- Asymptotic $\liminf$ bound for `\label{prop:nonperiodic}`(B) when `κ ∈ (0, 1)` under
coboundedness of the trajectory gap norms (in particular whenever the forced trajectories remain
bounded). -/
theorem nonlinear_depletion_boundedGap {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ) [IsOrderDetectingNorm H]
    (B : H → H) (hB : Monotone B) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hB_inc : ∀ x : H, ∀ ⦃w : H⦄, 0 ≤ w → κ • w ≤ B (x + w) - B x)
    (G : ℕ) (E : Lp ℝ 1 μ →L[ℝ] H) (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (s : ℕ → Lp ℝ 1 μ) (hs : ∀ t, 0 ≤ s t) {δ : ℝ} (hδ : 0 ≤ δ) {v : H} (hv : 0 ≤ v)
    (hgap : ∀ a : ℕ, ∃ t ∈ Finset.Ico a (a + (G + 1)),
      δ • v ≤ E (s t) - E (cutOffLp F hF (s t)))
    (hcb : Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun n ↦ ‖sensoryTraj B E s n - sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n‖)) :
    (κ ^ (G + 1) / (1 - κ ^ (G + 1))) * δ * ‖v‖ ≤
      Filter.liminf (fun n ↦ ‖sensoryTraj B E s n -
        sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n‖) atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := nonlinear_depletion_boundedGap_eventually F hF B hB hκ0 hκ1 hB_inc G E hE s hs hδ hv
    hgap hε
  have hlim := Filter.le_liminf_of_le hcb hev
  linarith

/-- Limiting case `κ = 1` of `\label{prop:nonperiodic}`(B): under bounded gaps `G`, the surgical
gap grows at least linearly with `n` and diverges to `+∞` in norm when `0 < δ` and `0 < v`. -/
theorem nonlinear_depletion_kappa_one {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (F : Set S) (hF : NullMeasurableSet Fᶜ μ) [IsOrderDetectingNorm H]
    (B : H → H) (hB : Monotone B)
    (hB_inc : ∀ x : H, ∀ ⦃w : H⦄, 0 ≤ w → w ≤ B (x + w) - B x)
    (G : ℕ) (E : Lp ℝ 1 μ →L[ℝ] H) (hE : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u)
    (s : ℕ → Lp ℝ 1 μ) (hs : ∀ t, 0 ≤ s t) {δ : ℝ} (hδ : 0 < δ) {v : H} (hv : 0 < v)
    (hgap : ∀ a : ℕ, ∃ t ∈ Finset.Ico a (a + (G + 1)),
      δ • v ≤ E (s t) - E (cutOffLp F hF (s t))) :
    (∀ n : ℕ, (((n / (G + 1) : ℕ) : ℝ) * δ) • v ≤
      sensoryTraj B E s n - sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n) ∧
    Tendsto (fun n ↦ ‖sensoryTraj B E s n - sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n‖)
      atTop atTop := by
  let d : ℕ → H := fun k ↦ E (s k) - E (cutOffLp F hF (s k))
  have hd0 : ∀ t, 0 ≤ d t := cutOffDiff_nonneg F hF E hE s hs
  have hB1 : ∀ x : H, ∀ ⦃w : H⦄, 0 ≤ w → (1 : ℝ) • w ≤ B (x + w) - B x := fun x w hw ↦ by
    simpa only [one_smul] using hB_inc x hw
  have hord_n : ∀ n : ℕ, (((n / (G + 1) : ℕ) : ℝ) * δ) • v ≤
      sensoryTraj B E s n - sensoryTraj B E (fun k ↦ cutOffLp F hF (s k)) n := by
    intro n
    let L := G + 1
    let q := n / L
    have hqL : q * L ≤ n := Nat.div_mul_le_self n L
    let pick : ℕ → ℕ := fun k ↦ Classical.choose (hgap (k * L))
    have hpick_spec : ∀ k ∈ Finset.range q,
        k * L ≤ pick k ∧ pick k < (k + 1) * L ∧ δ • v ≤ d (pick k) := fun k _ ↦ by
      have hs := Classical.choose_spec (hgap (k * L))
      rw [Finset.mem_Ico] at hs
      refine ⟨hs.1.1, ?_, hs.2⟩
      rw [Nat.add_one_mul]
      exact hs.1.2
    have hinj : Set.InjOn pick (Finset.range q) := by
      intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      have hs1 := hpick_spec k₁ (Finset.mem_range.mpr hk₁)
      have hs2 := hpick_spec k₂ (Finset.mem_range.mpr hk₂)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (k₁ + 1) * L ≤ k₂ * L := Nat.mul_le_mul_right L hlt
        omega
      · have : (k₂ + 1) * L ≤ k₁ * L := Nat.mul_le_mul_right L hlt
        omega
    let I : Finset ℕ := (Finset.range q).image pick
    have hI_sub : I ⊆ Finset.range n := by
      intro t ht
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.mem_range] at hk ⊢
      have hs := hpick_spec k (Finset.mem_range.mpr hk)
      have hmul : (k + 1) * L ≤ q * L := Nat.mul_le_mul_right L hk
      exact hs.2.1.trans_le (hmul.trans hqL)
    have hsum_le : (((q : ℕ) : ℝ) * δ) • v ≤ linearDiffTraj (1 : ℝ) d n := by
      have h1 : (((q : ℕ) : ℝ) * δ) • v =
          ∑ _k ∈ Finset.range q, (1 : ℝ) ^ (n - pick _k) • (δ • v) := by
        simp only [one_pow, one_smul]
        rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ q (δ • v), smul_smul]
      rw [h1]
      refine le_trans ?_ (sum_subset_le_linearDiffTraj zero_le_one hd0 hI_sub)
      rw [Finset.sum_image hinj]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hs := hpick_spec k hk
      simpa only [one_pow, one_smul] using hs.2.2
    exact hsum_le.trans (nonlinear_sensoryTraj_sub_cutOff_ge_linearDiffTraj F hF B hB zero_le_one
      hB1 E hE s hs n)
  refine ⟨hord_n, ?_⟩
  have hnorm_v_pos : 0 < ‖v‖ := by
    simpa using norm_lt_norm_of_isOrderDetectingNorm (le_refl (0 : H)) hv
  have hq_top : Tendsto (fun n : ℕ ↦ ((n / (G + 1) : ℕ) : ℝ) * δ * ‖v‖) atTop atTop := by
    have hdiv : Tendsto (fun n : ℕ ↦ n / (G + 1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b * (G + 1), fun n hn ↦
        (Nat.le_div_iff_mul_le (Nat.succ_pos G)).mpr hn⟩
    exact ((tendsto_natCast_atTop_atTop.comp hdiv).atTop_mul_const hδ).atTop_mul_const hnorm_v_pos
  refine tendsto_atTop_mono (fun n ↦ ?_) hq_top
  have hnn : 0 ≤ (((n / (G + 1) : ℕ) : ℝ) * δ) := by positivity
  have hnorm := norm_le_norm_of_isOrderDetectingNorm (smul_nonneg hnn hv.le) (hord_n n)
  rwa [norm_smul, Real.norm_of_nonneg hnn] at hnorm

/-- Erratum counterexample for the literal phrasing of `\label{prop:nonperiodic}`(B):
with $\rho = 3 / 4$, $\kappa = 1 / 4$, $B(z) = \kappa z$, $G = 0$, $\delta = 1$, and $v = 1$,
$B$ is monotone and satisfies $B(x + w) - B(x) = \kappa w$, yet
$\lim_{n \to \infty} \|\Delta_n\| = \frac{1}{3} < \frac{3}{4} =
\frac{\rho^{G+1}}{1 - \rho^{G+1}} (\kappa \delta) \|v\|$. -/
theorem counterexample_nonlinear_delta_scaled_fails :
    let μ : Measure (Fin 1) := Measure.count
    let F : Set (Fin 1) := Set.univ
    let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
    let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
    let ρ : ℝ := 3 / 4
    let κ : ℝ := 1 / 4
    let B : ℝ → ℝ := fun z ↦ κ * z
    let G : ℕ := 0
    ∃ s : ℕ → Lp ℝ 1 μ,
      Monotone B ∧
      (∀ x : ℝ, ∀ ⦃w : ℝ⦄, 0 ≤ w → κ * w ≤ B (x + w) - B x) ∧
      (∀ t, 0 ≤ s t) ∧
      (∀ a : ℕ, ∃ t ∈ Finset.Ico a (a + (G + 1)), 1 ≤ E (s t) - E (cutOffLp F hF (s t))) ∧
      (∀ n : ℕ, ‖sensoryTraj B E s n - sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n‖ <
        1 / 3) ∧
      Tendsto (fun n ↦ ‖sensoryTraj B E s n -
        sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n‖) atTop (𝓝 (1 / 3)) ∧
      Filter.liminf (fun n ↦ ‖sensoryTraj B E s n -
        sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n‖) atTop <
        (ρ ^ (G + 1) / (1 - ρ ^ (G + 1))) * (κ * 1) * ‖(1 : ℝ)‖ := by
  let μ : Measure (Fin 1) := Measure.count
  let F : Set (Fin 1) := Set.univ
  let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
  let E : Lp ℝ 1 μ →L[ℝ] ℝ := L1.integralCLM' ℝ
  let ρ : ℝ := 3 / 4
  let κ : ℝ := 1 / 4
  let B : ℝ → ℝ := fun z ↦ κ * z
  let G : ℕ := 0
  have h1_mem : MemLp (fun _ : Fin 1 ↦ (1 : ℝ)) 1 μ := (memLp_top_const (1 : ℝ)).mono_exponent
    le_top
  let oneLp : Lp ℝ 1 μ := h1_mem.toLp (fun _ ↦ 1)
  have hone0 : 0 ≤ oneLp := by
    rw [← Lp.coeFn_nonneg]
    refine Measure.ae_count_iff.mpr fun i ↦ ?_
    rw [Measure.ae_count_iff.mp h1_mem.coeFn_toLp i]
    norm_num
  have hE1 : E oneLp = 1 := by
    change L1.integralCLM' ℝ oneLp = 1
    rw [← L1.integral_eq' ℝ, L1.integral_eq_integral, integral_fintype (L1.integrable_coeFn oneLp)]
    simp [oneLp, μ]
  have hcut_zero : ∀ u : Lp ℝ 1 μ, cutOffLp F hF u = 0 := fun u ↦ by
    refine Lp.ext ?_
    filter_upwards [cutOffLp_ae F hF u, Lp.coeFn_zero ℝ 1 μ] with x hcut hzero
    rw [hcut, hzero]
    simp [F]
  let s : ℕ → Lp ℝ 1 μ := fun _ ↦ oneLp
  have hB_mono : Monotone B := fun a b hab ↦ mul_le_mul_of_nonneg_left hab (by norm_num)
  have hB_inc : ∀ x : ℝ, ∀ ⦃w : ℝ⦄, 0 ≤ w → κ * w ≤ B (x + w) - B x := fun x w _ ↦ by
    dsimp [B]
    linarith
  have hd_val : ∀ t, E (s t) - E (cutOffLp F hF (s t)) = 1 := fun t ↦ by
    rw [hcut_zero (s t), map_zero, sub_zero]
    exact hE1
  have hgap : ∀ a : ℕ, ∃ t ∈ Finset.Ico a (a + (G + 1)),
      1 ≤ E (s t) - E (cutOffLp F hF (s t)) := fun a ↦
    ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, (hd_val a).ge⟩
  have hΔ_eq : ∀ n, sensoryTraj B E s n - sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n =
      linearDiffTraj κ (fun _ ↦ (1 : ℝ)) n := fun n ↦ by
    exact sensoryTraj_sub_cutOff_eq_linearDiffTraj F hF κ E s n |>.trans (by simp [hd_val])
  have hstat := periodic_stationary_linearDiffTraj_tendsto (by norm_num : (0 : ℝ) ≤ κ)
    (by norm_num : κ < 1) (1 : ℝ)
  have hnorm_formula : ∀ n : ℕ,
      ‖sensoryTraj B E s n - sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n‖ =
        (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := fun n ↦ by
    rw [hΔ_eq n, hstat.1 n, smul_eq_mul, mul_one]
    have hnn : 0 ≤ κ * (1 - κ ^ n) / (1 - κ) := by
      have h1 : 0 ≤ 1 - κ ^ n := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      positivity
    rw [Real.norm_of_nonneg hnn]
    dsimp [κ]
    ring
  have hlt : ∀ n : ℕ,
      ‖sensoryTraj B E s n - sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n‖ < 1 / 3 := by
    intro n
    rw [hnorm_formula n]
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ n := by positivity
    linarith
  have htend : Tendsto (fun n ↦ ‖sensoryTraj B E s n -
      sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n‖) atTop (𝓝 (1 / 3)) := by
    have hfn : (fun n ↦ ‖sensoryTraj B E s n -
        sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n‖) =
        fun n ↦ (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := funext hnorm_formula
    rw [hfn]
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    convert (tendsto_const_nhds (x := (1 / 3 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow) using 1
    norm_num
  have hlim_lt : Filter.liminf (fun n ↦ ‖sensoryTraj B E s n -
      sensoryTraj B E (fun t ↦ cutOffLp F hF (s t)) n‖) atTop <
      (ρ ^ (G + 1) / (1 - ρ ^ (G + 1))) * (κ * 1) * ‖(1 : ℝ)‖ := by
    rw [htend.liminf_eq]
    dsimp [ρ, κ, G]
    norm_num
  exact ⟨s, hB_mono, hB_inc, fun _ ↦ hone0, hgap, hlt, htend, hlim_lt⟩

end NonlinearComparison

section FiniteDimensionalWitness

open Filter MeasureTheory Set
open scoped Topology NNReal InnerProductSpace

/-- Canonical isometric linear realization $L^1(\mathrm{Fin}\, 2, \mathrm{count}) \to
\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), evaluating each coordinate by singleton integration
over `{i}`. -/
noncomputable def finTwoLpToEuclidean :
    Lp ℝ 1 (Measure.count : Measure (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      Set.setIntegralLp (𝕜 := ℝ) ({i} : Set (Fin 2)) (by simp))

/-- Coordinate evaluation formula for `finTwoLpToEuclidean`. -/
@[simp, grind =]
theorem finTwoLpToEuclidean_apply (u : Lp ℝ 1 (Measure.count : Measure (Fin 2))) (i : Fin 2) :
    finTwoLpToEuclidean u i = (u : Fin 2 → ℝ) i := by
  dsimp [finTwoLpToEuclidean]
  have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun j ↦ Set.setIntegralLp (𝕜 := ℝ) ({j} : Set (Fin 2)) (by simp) u)) i =
      Set.setIntegralLp (𝕜 := ℝ) ({i} : Set (Fin 2)) (by simp) u := rfl
  change ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      (fun j ↦ Set.setIntegralLp (𝕜 := ℝ) ({j} : Set (Fin 2)) (by simp) u)) i =
    (u : Fin 2 → ℝ) i
  rw [h0, Set.setIntegralLp_apply, Measure.restrict_singleton, integral_smul_measure,
    integral_dirac]
  simp

/-- Positivity of `finTwoLpToEuclidean`: `0 ≤ u → 0 ≤ finTwoLpToEuclidean u`. -/
theorem finTwoLpToEuclidean_nonneg {u : Lp ℝ 1 (Measure.count : Measure (Fin 2))} (hu : 0 ≤ u) :
    0 ≤ finTwoLpToEuclidean u := fun i ↦ by
  change (0 : ℝ) ≤ finTwoLpToEuclidean u i
  rw [finTwoLpToEuclidean_apply]
  exact Measure.ae_count_iff.mp ((Lp.coeFn_nonneg u).mpr hu) i

/-- Injectivity of `finTwoLpToEuclidean`. -/
theorem finTwoLpToEuclidean_inj : Function.Injective finTwoLpToEuclidean := by
  intro u v huv
  refine Lp.ext (Measure.ae_count_iff.mpr fun i ↦ ?_)
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) huv
  simpa only [finTwoLpToEuclidean_apply] using hi

/-- Concrete two-dimensional witness on `S = Fin 2`, `μ = Measure.count`,
`F = {1}`, `H = EuclideanSpace ℝ (Fin 2)`, `E = finTwoLpToEuclidean`, `ρ = 4 / 5`, `s = (1, 1/2)`,
and `U(x) = ⟪!₂[1, 1], x⟫_ℝ = x 0 + x 1`: proves `IsFDetectable`, `IsOrderReflecting`,
`IsOrderResponsive`, instantiates `alpay_phi_projection_depletion_limit_lt`, and identifies
$\Phi_{\mathrm{intact}}^{(\infty)}(0) = (4, 2)$, $\Phi_{\mathrm{circ}}^{(\infty)}(0) = (4, 0)$,
their difference $(0, 2)$, and $U$-gap $2$. -/
theorem example_finite_witness :
    let μ : Measure (Fin 2) := Measure.count
    let F : Set (Fin 2) := {1}
    let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
    let E : Lp ℝ 1 μ →L[ℝ] EuclideanSpace ℝ (Fin 2) := finTwoLpToEuclidean
    let ρ : ℝ := 4 / 5
    let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ ρ • z
    let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪!₂[(1 : ℝ), 1], x⟫_ℝ
    ∃ s : Lp ℝ 1 μ,
      0 ≤ s ∧
      cutOffLp F hF s ≠ s ∧
      IsFDetectable F hF E ∧
      IsOrderReflecting U ∧
      IsOrderResponsive B U ∧
      (omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 < omegaLimit (sensoryUpdate B E s) 0 ∧
        ‖omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0‖ <
          ‖omegaLimit (sensoryUpdate B E s) 0‖ ∧
        U (omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0) <
          U (omegaLimit (sensoryUpdate B E s) 0)) ∧
      omegaLimit (sensoryUpdate B E s) 0 = !₂[(4 : ℝ), 2] ∧
      omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 = !₂[(4 : ℝ), 0] ∧
      omegaLimit (sensoryUpdate B E s) 0 -
          omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 = !₂[(0 : ℝ), 2] ∧
      U (omegaLimit (sensoryUpdate B E s) 0) -
          U (omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0) = 2 := by
  let μ : Measure (Fin 2) := Measure.count
  let F : Set (Fin 2) := {1}
  let hF : NullMeasurableSet Fᶜ μ := (MeasurableSet.of_discrete).nullMeasurableSet
  let E : Lp ℝ 1 μ →L[ℝ] EuclideanSpace ℝ (Fin 2) := finTwoLpToEuclidean
  let ρ : ℝ := 4 / 5
  let B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ ρ • z
  let w : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪w, x⟫_ℝ
  let s_fn : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 1 / 2
  have hs_mem : MemLp s_fn 1 μ :=
    (memLp_top_of_bound (Measurable.aestronglyMeasurable (measurable_of_finite s_fn)) 1
      (Eventually.of_forall fun i ↦ by fin_cases i <;> simp [s_fn]; norm_num)).mono_exponent
        le_top
  let s : Lp ℝ 1 μ := hs_mem.toLp s_fn
  have hs_coe : ∀ i : Fin 2, (s : Fin 2 → ℝ) i = s_fn i :=
    Measure.ae_count_iff.mp hs_mem.coeFn_toLp
  have hs0 : 0 ≤ s := by
    rw [← Lp.coeFn_nonneg]
    refine Measure.ae_count_iff.mpr fun i ↦ ?_
    rw [hs_coe i]
    fin_cases i <;> norm_num [s_fn]
  have hcut_ne : cutOffLp F hF s ≠ s := by
    intro heq
    have hae := Measure.ae_count_iff.mp (Lp.ext_iff.mp heq) 1
    have hcut := Measure.ae_count_iff.mp (cutOffLp_ae F hF s) 1
    rw [hcut, hs_coe 1] at hae
    have hnot : (1 : Fin 2) ∉ Fᶜ := by simp [F]
    rw [Set.indicator_of_notMem hnot] at hae
    norm_num [s_fn] at hae
  have hE_pos : ∀ ⦃u : Lp ℝ 1 μ⦄, 0 ≤ u → 0 ≤ E u := fun _ hu ↦ finTwoLpToEuclidean_nonneg hu
  have hDet : IsFDetectable F hF E := isFDetectable_of_pos_injOn F hF E hE_pos fun u _ hu0 hEu ↦ by
    apply hu0
    exact finTwoLpToEuclidean_inj (by rw [hEu, map_zero])
  have hw_pos : ∀ i : Fin 2, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hU : IsOrderReflecting U := (isOrderReflecting_inner_euclidean_iff w).mpr hw_pos
  have hB_mono : Monotone B := fun a b hab ↦ smul_le_smul_of_nonneg_left hab (by norm_num)
  have hB0 : 0 ≤ B 0 := by simp [B]
  have hKB : ContractingWith (4 / 5 : ℝ≥0) B := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist ((4 / 5 : ℝ) • x) ((4 / 5 : ℝ) • y) ≤ (4 / 5 : ℝ) * dist x y
    rw [dist_smul₀, Real.norm_of_nonneg (by norm_num)]
  have hResp : IsOrderResponsive B U := by
    refine ⟨fun x w' hw' ↦ hB_mono (le_add_of_nonneg_right hw'.le), fun x w' hw' ↦ ?_⟩
    have hUw : 0 < U w' := by
      have h0 := hU.2 (le_refl (0 : EuclideanSpace ℝ (Fin 2))) hw'
      simpa [U] using h0
    have hlin : U (B (x + w')) = ρ * U x + ρ * U w' := by
      dsimp [U, B]
      rw [inner_smul_right, inner_add_right, mul_add]
    have hlin0 : U (B x) = ρ * U x := by
      dsimp [U, B]
      rw [inner_smul_right]
    have hρ_pos : 0 < ρ := by norm_num
    have hprod_pos : 0 < ρ * U w' := mul_pos hρ_pos hUw
    linarith
  have hstrict : omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 <
      omegaLimit (sensoryUpdate B E s) 0 ∧
      ‖omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0‖ <
        ‖omegaLimit (sensoryUpdate B E s) 0‖ ∧
      U (omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0) <
        U (omegaLimit (sensoryUpdate B E s) 0) :=
    alpay_phi_projection_depletion_limit_lt F hF B hB_mono hB0 E hE_pos hDet
      U hU hResp s hs0 hcut_ne (4 / 5 : ℝ≥0) hKB
  have hEs : E s = !₂[(1 : ℝ), 1 / 2] := by
    ext i
    rw [finTwoLpToEuclidean_apply, hs_coe i]
    fin_cases i <;> simp [s_fn]
  have hEcut : E (cutOffLp F hF s) = !₂[(1 : ℝ), 0] := by
    ext i
    rw [finTwoLpToEuclidean_apply, Measure.ae_count_iff.mp (cutOffLp_ae F hF s) i]
    fin_cases i
    · dsimp
      have h0 : (0 : Fin 2) ∈ Fᶜ := by simp [F]
      rw [Set.indicator_of_mem h0, hs_coe 0]
      simp [s_fn]
    · dsimp
      have h1 : (1 : Fin 2) ∉ Fᶜ := by simp [F]
      rw [Set.indicator_of_notMem h1]
  have hlim_eq : ∀ u : EuclideanSpace ℝ (Fin 2),
      omegaLimit (fun x ↦ ρ • (x + u)) 0 = (4 : ℝ) • u := fun u ↦ by
    have hlc : IsLogicallyContractive (fun x : EuclideanSpace ℝ (Fin 2) ↦ ρ • (x + u)) := by
      refine ContractingWith.isLogicallyContractive
        ⟨hKB.1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      simpa [B] using hKB.dist_le_mul (x + u) (y + u)
    obtain ⟨xStar, hx_spec, _⟩ := existsUnique_fixedPt_and_tendsto_of_isLogicallyContractive hlc
    obtain ⟨yStar, hy_fix, hy_uniq⟩ := existsUnique_fixedPt_of_isLogicallyContractive hlc
    have hfix : Function.IsFixedPt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ρ • (x + u))
        ((4 : ℝ) • u) := by
      change ρ • ((4 : ℝ) • u + u) = (4 : ℝ) • u
      dsimp [ρ]
      nth_rw 2 [← one_smul ℝ u]
      rw [← add_smul, smul_smul]
      congr 1
      norm_num
    have hx_eq_y : xStar = yStar := hy_uniq xStar hx_spec.1
    have h4_eq_y : (4 : ℝ) • u = yStar := hy_uniq ((4 : ℝ) • u) hfix
    rw [(hx_spec.2 0).2, hx_eq_y, ← h4_eq_y]
  have hint_eq : omegaLimit (sensoryUpdate B E s) 0 = !₂[(4 : ℝ), 2] := by
    have hfn : sensoryUpdate B E s = fun x ↦ ρ • (x + E s) := rfl
    rw [hfn, hlim_eq (E s), hEs]
    ext i
    fin_cases i
    · simp
    · simp; norm_num
  have hcirc_eq : omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 = !₂[(4 : ℝ), 0] := by
    have hfn : sensoryUpdate B E (cutOffLp F hF s) = fun x ↦ ρ • (x + E (cutOffLp F hF s)) := rfl
    rw [hfn, hlim_eq (E (cutOffLp F hF s)), hEcut]
    ext i
    fin_cases i <;> simp
  have hdiff_eq : omegaLimit (sensoryUpdate B E s) 0 -
      omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0 = !₂[(0 : ℝ), 2] := by
    rw [hint_eq, hcirc_eq]
    ext i
    fin_cases i <;> simp
  have hUdiff : U (omegaLimit (sensoryUpdate B E s) 0) -
      U (omegaLimit (sensoryUpdate B E (cutOffLp F hF s)) 0) = 2 := by
    rw [hint_eq, hcirc_eq]
    dsimp [U, w]
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    norm_num
  exact ⟨s, hs0, hcut_ne, hDet, hU, hResp, hstrict, hint_eq, hcirc_eq, hdiff_eq, hUdiff⟩

end FiniteDimensionalWitness

end Papers.arxiv_2508_10650
