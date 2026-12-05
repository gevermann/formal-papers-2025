module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, Francesca Parise, "Behavioral-feedback SIR epidemic model:
   analysis and control", arXiv:2509.12257 (v1), https://arxiv.org/abs/2509.12257v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2509_12257.Model

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Controlled Behavioral-Feedback SIR ODE: Controls and Piecewise-`C¹` Dynamics

Formalization of admissible piecewise continuous control signals, the controlled
behavioral-feedback SIR (BF-SIR) vector field, and piecewise-$\mathcal{C}^1$ controlled solution
trajectories from Section 4 and the Appendix of Martina Alutto, Leonardo Cianfanelli, Giacomo Como,
Fabio Fagnani, and Francesca Parise, *Behavioral-feedback SIR epidemic model: analysis and
control* (`arXiv:2509.12257v1`).

## Main declarations

* **Piecewise continuous controls**: `IsPiecewiseContinuousControl`,
  `isPiecewiseContinuousControl_const`, `isPiecewiseContinuousControl_of_continuousOn`,
  `isPiecewiseContinuousControl_of_finset`, `isPiecewiseContinuousControl_of_three_pieces`,
  `IsPiecewiseContinuousControl.aestronglyMeasurable_Ici`,
  `IsPiecewiseContinuousControl.intervalIntegrable`.
* **Controlled BF-SIR dynamics**: `controlledBFSIRField`, `controlledBFSIRField_zero_control`,
  `controlledBFSIRField_one_control`, `controlledBFSIRField_eq_reproNum`,
  `IsPiecewiseC1ControlledSol`, `contDiffOn_one_of_hasDerivAt_Ioo`,
  `isPiecewiseC1ControlledSol_of_hasDerivAt_pieces`,
  `isPiecewiseC1ControlledSol_of_hasDerivWithinAt_pieces`,
  `isPiecewiseC1ControlledSol_of_isBFSIRSol`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 4 (`sec:opt`) and Appendix (`sec:proof-well-posedness-control`).
* Controlled BF-SIR vector field, admissible piecewise continuous control signals, and
  piecewise-`C^1` controlled trajectory predicates and constructors on `stateSetS`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2509_12257

/-! ### 1. Piecewise Continuous Control Signals -/

section PiecewiseControls

/-- A control signal `u : ℝ → ℝ` is piecewise continuous on `[0, ∞)` if it takes values in
`[0, 1]` on `[0, ∞)` and admits a strictly increasing partition `0 = τ 0 < τ 1 < ...` tending
to `+∞` such that on every open piece `(τ k, τ (k + 1))`, `u` agrees with a continuous
`[0, 1]`-valued function `u_k` defined on `[τ k, τ (k + 1)]`. -/
def IsPiecewiseContinuousControl (u : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), u t ∈ Icc 0 1) ∧
    ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
      ∀ k : ℕ, ∃ u_k : ℝ → ℝ,
        ContinuousOn u_k (Icc (τ k) (τ (k + 1))) ∧
          (∀ t ∈ Icc (τ k) (τ (k + 1)), u_k t ∈ Icc 0 1) ∧
          EqOn u u_k (Ioo (τ k) (τ (k + 1)))

/-- Defining equality for `IsPiecewiseContinuousControl`. -/
theorem isPiecewiseContinuousControl_def (u : ℝ → ℝ) :
    IsPiecewiseContinuousControl u =
      ((∀ t ∈ Ici (0 : ℝ), u t ∈ Icc 0 1) ∧
        ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
          ∀ k : ℕ, ∃ u_k : ℝ → ℝ,
            ContinuousOn u_k (Icc (τ k) (τ (k + 1))) ∧
              (∀ t ∈ Icc (τ k) (τ (k + 1)), u_k t ∈ Icc 0 1) ∧
              EqOn u u_k (Ioo (τ k) (τ (k + 1)))) :=
  rfl

/-- Characterization of `IsPiecewiseContinuousControl`. -/
@[grind =]
theorem isPiecewiseContinuousControl_iff {u : ℝ → ℝ} :
    IsPiecewiseContinuousControl u ↔
      (∀ t ∈ Ici (0 : ℝ), u t ∈ Icc 0 1) ∧
        ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
          ∀ k : ℕ, ∃ u_k : ℝ → ℝ,
            ContinuousOn u_k (Icc (τ k) (τ (k + 1))) ∧
              (∀ t ∈ Icc (τ k) (τ (k + 1)), u_k t ∈ Icc 0 1) ∧
              EqOn u u_k (Ioo (τ k) (τ (k + 1))) :=
  Iff.rfl

/-- Any piecewise continuous control takes values in `[0, 1]` on `[0, ∞)`. -/
theorem IsPiecewiseContinuousControl.mem_Icc {u : ℝ → ℝ} (hu : IsPiecewiseContinuousControl u)
    {t : ℝ} (ht : 0 ≤ t) : u t ∈ Icc 0 1 :=
  hu.1 t ht

/-- A `[0, 1]`-valued function continuous on `[0, ∞)` is a piecewise continuous control. -/
theorem isPiecewiseContinuousControl_of_continuousOn {u : ℝ → ℝ}
    (hu_mem : ∀ t ∈ Ici (0 : ℝ), u t ∈ Icc 0 1) (hu_cont : ContinuousOn u (Ici 0)) :
    IsPiecewiseContinuousControl u := by
  refine ⟨hu_mem, fun k : ℕ ↦ (k : ℝ), Nat.cast_zero, Nat.strictMono_cast,
    tendsto_natCast_atTop_atTop, fun k ↦ ⟨u, hu_cont.mono fun _ ht ↦ ?_, fun _ ht ↦ ?_,
      fun _ _ ↦ rfl⟩⟩
  · exact (Nat.cast_nonneg k).trans ht.1
  · exact hu_mem _ ((Nat.cast_nonneg k).trans ht.1)

/-- Any constant control in `[0, 1]` is piecewise continuous. -/
theorem isPiecewiseContinuousControl_const {c : ℝ} (hc : c ∈ Icc 0 1) :
    IsPiecewiseContinuousControl (fun _ ↦ c) :=
  isPiecewiseContinuousControl_of_continuousOn (fun _ _ ↦ hc) continuousOn_const

/-- The zero control `u ≡ 0` is piecewise continuous. -/
theorem isPiecewiseContinuousControl_zero : IsPiecewiseContinuousControl (0 : ℝ → ℝ) :=
  isPiecewiseContinuousControl_const ⟨le_rfl, zero_le_one⟩

/-- The full-lockdown control `u ≡ 1` is piecewise continuous. -/
theorem isPiecewiseContinuousControl_one : IsPiecewiseContinuousControl (1 : ℝ → ℝ) :=
  isPiecewiseContinuousControl_const ⟨zero_le_one, le_rfl⟩

/-- Finite-partition constructor: if `u` takes values in `[0, 1]` on `[0, ∞)` and on every open
interval `(a, b) ⊆ (0, ∞)` disjoint from a finite set `S` admits a continuous extension to
`[a, b]`, then `u` is a piecewise continuous control. -/
theorem isPiecewiseContinuousControl_of_finset {u : ℝ → ℝ} (S : Finset ℝ)
    (hu_mem : ∀ t ∈ Ici (0 : ℝ), u t ∈ Icc 0 1)
    (hpiece : ∀ a b : ℝ, 0 ≤ a → a < b → Disjoint (Ioo a b) (S : Set ℝ) →
      ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧ EqOn u g (Ioo a b)) :
    IsPiecewiseContinuousControl u := by
  classical
  let P : Finset ℝ := S.filter (fun x : ℝ ↦ 0 < x)
  let m : ℕ := P.card
  let e : Fin m ↪o ℝ := P.orderEmbOfFin rfl
  let cTail : ℝ := if hm : 0 < m then e ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ else 0
  let τ : ℕ → ℝ := fun k ↦
    if k = 0 then 0
    else if hkm : k - 1 < m then e ⟨k - 1, hkm⟩
    else cTail + ((k - m : ℕ) : ℝ)
  have hτ0 : τ 0 = 0 := ite_eq_left rfl
  have hτ_step : ∀ k : ℕ, τ k < τ (k + 1) := by
    intro k
    rcases k with _ | j
    · simp only [τ, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel]
      split_ifs with hm
      · exact (Finset.mem_filter.mp (P.orderEmbOfFin_mem rfl ⟨0, hm⟩)).2
      · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
        simp [cTail, hm0]
    · have hne1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
      have hne2 : j + 1 + 1 ≠ 0 := Nat.succ_ne_zero (j + 1)
      simp only [τ, hne1, hne2, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hjm : j + 1 < m
      · have hj : j < m := Nat.lt_of_succ_lt hjm
        rw [dite_eq_left hj, dite_eq_left hjm]
        exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      · rw [dite_eq_right hjm]
        by_cases hj : j < m
        · have hjm_eq : j + 1 = m := le_antisymm (Nat.succ_le_of_lt hj) (not_lt.mp hjm)
          have hm_pos : 0 < m := hjm_eq ▸ Nat.succ_pos j
          rw [dite_eq_left hj]
          have hc : cTail = e ⟨j, hj⟩ := by
            simp only [cTail, dite_eq_left hm_pos]
            congr 1
            ext
            dsimp
            omega
          refine (lt_add_one (e ⟨j, hj⟩)).trans_eq ?_
          rw [hc]
          have hsub : j + 1 + 1 - m = 1 := by omega
          rw [hsub]
          norm_num
        · rw [dite_eq_right hj]
          have hlt : (j + 1 - m : ℕ) < j + 1 + 1 - m := by omega
          linarith [Nat.cast_lt (α := ℝ).mpr hlt]
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ hτ_step
  have hcTail_nn : 0 ≤ cTail := by
    dsimp [cTail]
    split_ifs with hm
    · exact (Finset.mem_filter.mp (P.orderEmbOfFin_mem rfl ⟨m - 1, _⟩)).2.le
    · exact le_rfl
  have hτ_tend : Tendsto τ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨m + 1 + Nat.ceil (max B 0), fun n hn ↦ ?_⟩
    have hn0 : n ≠ 0 := by omega
    have hn_not : ¬ n - 1 < m := by omega
    have hτn : τ n = cTail + ((n - m : ℕ) : ℝ) := by simp [τ, hn0, hn_not]
    have hcast : max B 0 ≤ ((n - m : ℕ) : ℝ) := by
      calc max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
        _ ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : Nat.ceil (max B 0) ≤ n - m)
    linarith [le_max_left B 0]
  refine ⟨hu_mem, τ, hτ0, hτ_mono, hτ_tend, fun k ↦ ?_⟩
  have hk_nn : 0 ≤ τ k := by simpa only [hτ0] using hτ_mono.monotone (Nat.zero_le k)
  have hk_lt : τ k < τ (k + 1) := hτ_mono (Nat.lt_succ_self k)
  have hdisj : Disjoint (Ioo (τ k) (τ (k + 1))) (S : Set ℝ) := by
    rw [disjoint_left]
    intro x hx hxS
    have hx_pos : 0 < x := hk_nn.trans_lt hx.1
    have hxP : x ∈ P := Finset.mem_filter.mpr ⟨hxS, hx_pos⟩
    have hx_range : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hxP
    obtain ⟨i, rfl⟩ := hx_range
    have hi_eq : τ (i.1 + 1) = e i := by
      have hne : i.1 + 1 ≠ 0 := Nat.succ_ne_zero i.1
      simp only [τ, hne, ↓reduceIte, Nat.add_sub_cancel, dite_eq_left i.2]
    rw [← hi_eq] at hx
    have h1 : k < i.1 + 1 := hτ_mono.lt_iff_lt.mp hx.1
    have h2 : i.1 + 1 < k + 1 := hτ_mono.lt_iff_lt.mp hx.2
    omega
  obtain ⟨g, hg_cont, hg_eq⟩ := hpiece (τ k) (τ (k + 1)) hk_nn hk_lt hdisj
  refine ⟨g, hg_cont, fun t ht ↦ ?_, hg_eq⟩
  have hcl : t ∈ closure (Ioo (τ k) (τ (k + 1))) := by
    rw [closure_Ioo hk_lt.ne]
    exact ht
  have hne : (𝓝[Ioo (τ k) (τ (k + 1))] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Tendsto g (𝓝[Ioo (τ k) (τ (k + 1))] t) (𝓝 (g t)) :=
    (hg_cont t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self)
  refine isClosed_Icc.mem_of_tendsto htend (mem_of_superset self_mem_nhdsWithin fun s hs ↦ ?_)
  change g s ∈ Icc 0 1
  rw [← hg_eq hs]
  exact hu_mem s (hk_nn.trans hs.1.le)

/-- Three-piece constructor for piecewise continuous controls with breakpoints `t₁, t₂`
(for example `0 ≤ t₁ ≤ t₂`), covering pre-threshold, active containment, and post-threshold
phases. Degenerate breakpoints `t₁ = 0` or `t₁ = t₂` are allowed. -/
theorem isPiecewiseContinuousControl_of_three_pieces {u u₀ u₁ u₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hu_mem : ∀ t ∈ Ici (0 : ℝ), u t ∈ Icc 0 1)
    (hu₀_cont : ContinuousOn u₀ (Icc 0 t₁)) (hu₀_eq : EqOn u u₀ (Ioo 0 t₁))
    (hu₁_cont : ContinuousOn u₁ (Icc t₁ t₂)) (hu₁_eq : EqOn u u₁ (Ioo t₁ t₂))
    (hu₂_cont : ContinuousOn u₂ (Ici t₂)) (hu₂_eq : EqOn u u₂ (Ioi t₂)) :
    IsPiecewiseContinuousControl u := by
  refine isPiecewiseContinuousControl_of_finset ({t₁, t₂} : Finset ℝ) hu_mem ?_
  intro a b ha hab hdisj
  rw [Finset.coe_insert, Finset.coe_singleton, disjoint_right] at hdisj
  have ht₁_not : t₁ ∉ Ioo a b := hdisj (by simp)
  have ht₂_not : t₂ ∉ Ioo a b := hdisj (by simp)
  by_cases hb1 : b ≤ t₁
  · exact ⟨u₀, hu₀_cont.mono (Icc_subset_Icc ha hb1),
      fun t ht ↦ hu₀_eq ⟨ha.trans_lt ht.1, ht.2.trans_le hb1⟩⟩
  · have ha1 : t₁ ≤ a := by
      by_contra hlt
      exact ht₁_not ⟨not_le.mp hlt, not_le.mp hb1⟩
    by_cases hb2 : b ≤ t₂
    · exact ⟨u₁, hu₁_cont.mono (Icc_subset_Icc ha1 hb2),
        fun t ht ↦ hu₁_eq ⟨ha1.trans_lt ht.1, ht.2.trans_le hb2⟩⟩
    · have ha2 : t₂ ≤ a := by
        by_contra hlt
        exact ht₂_not ⟨not_le.mp hlt, not_le.mp hb2⟩
      exact ⟨u₂, hu₂_cont.mono fun _ ht ↦ ha2.trans ht.1,
        fun t ht ↦ hu₂_eq (ha2.trans_lt ht.1)⟩

private lemma exists_partition_index {τ : ℕ → ℝ} (hτ0 : τ 0 = 0)
    (hτ_tend : Tendsto τ atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    ∃ k : ℕ, τ k ≤ t ∧ t < τ (k + 1) := by
  classical
  have hex : ∃ n : ℕ, t < τ n := by
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hτ_tend) (t + 1)
    exact ⟨N, by linarith [hN N le_rfl]⟩
  let m : ℕ := Nat.find hex
  have hm_spec : t < τ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [h0, hτ0] at hm_spec
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hnot : ¬ t < τ (m - 1) := Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one)
    exact not_lt.mp hnot
  · rwa [Nat.sub_add_cancel hm_pos]

/-- Every piecewise continuous control is `AEStronglyMeasurable` on `[0, ∞)` with respect to
Lebesgue measure. -/
theorem IsPiecewiseContinuousControl.aestronglyMeasurable_Ici {u : ℝ → ℝ}
    (hu : IsPiecewiseContinuousControl u) :
    AEStronglyMeasurable u (volume.restrict (Ici (0 : ℝ))) := by
  obtain ⟨_, τ, hτ0, hτ_mono, hτ_tend, hu_pieces⟩ := hu
  let U : Set ℝ := ⋃ k : ℕ, Ioo (τ k) (τ (k + 1))
  have hU_sub : U ⊆ Ici (0 : ℝ) := by
    intro t ht
    obtain ⟨k, hk⟩ := mem_iUnion.mp ht
    exact (hτ0 ▸ hτ_mono.monotone (Nat.zero_le k)).trans hk.1.le
  have hdiff_sub : Ici (0 : ℝ) \ U ⊆ range τ := by
    intro t ⟨ht0, htU⟩
    obtain ⟨k, hk_le, hk_lt⟩ := exists_partition_index hτ0 hτ_tend ht0
    rcases eq_or_lt_of_le hk_le with rfl | hgt
    · exact ⟨k, rfl⟩
    · exfalso
      exact htU (mem_iUnion.mpr ⟨k, hgt, hk_lt⟩)
  have hdiff_zero : volume (Ici (0 : ℝ) \ U) = 0 :=
    measure_mono_null hdiff_sub ((Set.countable_range τ).measure_zero volume)
  have hU_diff_zero : volume (U \ Ici (0 : ℝ)) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hU_sub, measure_empty]
  have hae_set : Ici (0 : ℝ) =ᵐ[volume] U :=
    ae_eq_set.mpr ⟨hdiff_zero, hU_diff_zero⟩
  rw [Measure.restrict_congr_set hae_set, aestronglyMeasurable_iUnion_iff]
  intro k
  obtain ⟨u_k, hu_k_cont, -, hu_k_eq⟩ := hu_pieces k
  have hu_cont : ContinuousOn u (Ioo (τ k) (τ (k + 1))) :=
    (hu_k_cont.mono Ioo_subset_Icc_self).congr hu_k_eq
  exact hu_cont.aestronglyMeasurable measurableSet_Ioo

/-- Every piecewise continuous control is interval integrable on any `[c, d] ⊆ [0, ∞)`. -/
theorem IsPiecewiseContinuousControl.intervalIntegrable {u : ℝ → ℝ}
    (hu : IsPiecewiseContinuousControl u) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IntervalIntegrable u volume c d := by
  have hint_on : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntegrableOn u (Ioc a b) volume := by
    intro a b ha hab
    have hu_ae : AEStronglyMeasurable u (volume.restrict (Ioc a b)) :=
      hu.aestronglyMeasurable_Ici.mono_measure
        (Measure.restrict_mono (fun _ (ht : _ ∈ Ioc a b) ↦ ha.trans ht.1.le) le_rfl)
    refine IntegrableOn.of_bound measure_Ioc_lt_top hu_ae 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t (ht : t ∈ Ioc a b)
    have hmem := hu.mem_Icc (ha.trans ht.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
    exact hmem.2
  rcases le_total c d with hcd | hdc
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).2 (hint_on hc hcd)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hdc).2 (hint_on hd hdc)).symm

end PiecewiseControls

/-! ### 2. Controlled BF-SIR Vector Field and Piecewise-`C¹` Solutions -/

section ControlledSystem

/-- The controlled 2D BF-SIR vector field on `ℝ × ℝ`. -/
def controlledBFSIRField (b : ℝ → ℝ) (a γ uVal : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(1 - uVal) * (b p.1 / (1 + a * p.2)) * p.1 * p.2,
    (1 - uVal) * (b p.1 / (1 + a * p.2)) * p.1 * p.2 - γ * p.2)

/-- Defining equality for `controlledBFSIRField`. -/
theorem controlledBFSIRField_def (b : ℝ → ℝ) (a γ uVal : ℝ) :
    controlledBFSIRField b a γ uVal = fun p : ℝ × ℝ ↦
      (-(1 - uVal) * (b p.1 / (1 + a * p.2)) * p.1 * p.2,
        (1 - uVal) * (b p.1 / (1 + a * p.2)) * p.1 * p.2 - γ * p.2) :=
  rfl

/-- Componentwise evaluation of `controlledBFSIRField`. -/
@[simp, grind =]
theorem controlledBFSIRField_apply (b : ℝ → ℝ) (a γ uVal x y : ℝ) :
    controlledBFSIRField b a γ uVal (x, y) =
      (-(1 - uVal) * (b x / (1 + a * y)) * x * y,
        (1 - uVal) * (b x / (1 + a * y)) * x * y - γ * y) :=
  rfl

/-- At `uVal = 0`, `controlledBFSIRField` reduces to the uncontrolled `bfSirField`. -/
@[simp]
theorem controlledBFSIRField_zero_control (b : ℝ → ℝ) (a γ : ℝ) (p : ℝ × ℝ) :
    controlledBFSIRField b a γ 0 p = bfSirField b a γ p := by
  rcases p with ⟨x, y⟩
  simp only [controlledBFSIRField_apply, bfSirField_apply]
  ext <;> dsimp <;> ring

/-- At `uVal = 1`, `controlledBFSIRField` reduces to pure recovery `(0, -γ * p.2)`. -/
@[simp]
theorem controlledBFSIRField_one_control (b : ℝ → ℝ) (a γ : ℝ) (p : ℝ × ℝ) :
    controlledBFSIRField b a γ 1 p = (0, -γ * p.2) := by
  rcases p with ⟨x, y⟩
  simp only [controlledBFSIRField_apply]
  ext <;> dsimp <;> ring

/-- Controlled BF-SIR vector field expressed in terms of `reproNum`. -/
theorem controlledBFSIRField_eq_reproNum {b : ℝ → ℝ} {a γ uVal : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    {p : ℝ × ℝ} (hy : 0 ≤ p.2) :
    controlledBFSIRField b a γ uVal p =
      (-(1 - uVal) * reproNum b a γ p * γ * p.2,
        ((1 - uVal) * reproNum b a γ p - 1) * γ * p.2) := by
  rcases p with ⟨x, y⟩
  have h1 : 1 + a * y ≠ 0 := by linarith [mul_nonneg ha hy]
  simp only [controlledBFSIRField_apply, reproNum_apply]
  ext <;> dsimp <;> field_simp [hγ.ne', h1]

/-- A curve `sol : ℝ → ℝ × ℝ` is a global piecewise-`C¹` solution of the controlled BF-SIR ODE
on `stateSetS` starting from `p₀` under control `u` if `sol 0 = p₀`, `sol` is continuous on
`[0, ∞)`, `sol t ∈ stateSetS` for all `t ≥ 0`, and there is a partition `0 = τ 0 < τ 1 < ...`
tending to `+∞` such that on each open piece `(τ k, τ (k + 1))`, `sol` is `C¹` and satisfies
`sol'(t) = controlledBFSIRField b a γ (u t) (sol t)`. -/
def IsPiecewiseC1ControlledSol (b : ℝ → ℝ) (a γ : ℝ) (u : ℝ → ℝ) (p₀ : ℝ × ℝ)
    (sol : ℝ → ℝ × ℝ) : Prop :=
  sol 0 = p₀ ∧
    ContinuousOn sol (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), sol t ∈ stateSetS) ∧
    ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
      ∀ k : ℕ, ContDiffOn ℝ 1 sol (Ioo (τ k) (τ (k + 1))) ∧
        ∀ t ∈ Ioo (τ k) (τ (k + 1)),
          HasDerivAt sol (controlledBFSIRField b a γ (u t) (sol t)) t

/-- Defining equality for `IsPiecewiseC1ControlledSol`. -/
theorem isPiecewiseC1ControlledSol_def (b : ℝ → ℝ) (a γ : ℝ) (u : ℝ → ℝ) (p₀ : ℝ × ℝ)
    (sol : ℝ → ℝ × ℝ) :
    IsPiecewiseC1ControlledSol b a γ u p₀ sol =
      (sol 0 = p₀ ∧
        ContinuousOn sol (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), sol t ∈ stateSetS) ∧
        ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
          ∀ k : ℕ, ContDiffOn ℝ 1 sol (Ioo (τ k) (τ (k + 1))) ∧
            ∀ t ∈ Ioo (τ k) (τ (k + 1)),
              HasDerivAt sol (controlledBFSIRField b a γ (u t) (sol t)) t) :=
  rfl

/-- Characterization of `IsPiecewiseC1ControlledSol`. -/
@[grind =]
theorem isPiecewiseC1ControlledSol_iff {b : ℝ → ℝ} {a γ : ℝ} {u : ℝ → ℝ} {p₀ : ℝ × ℝ}
    {sol : ℝ → ℝ × ℝ} :
    IsPiecewiseC1ControlledSol b a γ u p₀ sol ↔
      sol 0 = p₀ ∧
        ContinuousOn sol (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), sol t ∈ stateSetS) ∧
        ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop atTop ∧
          ∀ k : ℕ, ContDiffOn ℝ 1 sol (Ioo (τ k) (τ (k + 1))) ∧
            ∀ t ∈ Ioo (τ k) (τ (k + 1)),
              HasDerivAt sol (controlledBFSIRField b a γ (u t) (sol t)) t :=
  Iff.rfl

/-- Initial condition of a piecewise-`C¹` controlled solution. -/
theorem IsPiecewiseC1ControlledSol.apply_zero {b : ℝ → ℝ} {a γ : ℝ} {u : ℝ → ℝ} {p₀ : ℝ × ℝ}
    {sol : ℝ → ℝ × ℝ} (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol) : sol 0 = p₀ :=
  hsol.1

/-- Continuity on `[0, ∞)` of a piecewise-`C¹` controlled solution. -/
theorem IsPiecewiseC1ControlledSol.continuousOn {b : ℝ → ℝ} {a γ : ℝ} {u : ℝ → ℝ} {p₀ : ℝ × ℝ}
    {sol : ℝ → ℝ × ℝ} (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol) :
    ContinuousOn sol (Ici 0) :=
  hsol.2.1

/-- State-space invariance on `[0, ∞)` of a piecewise-`C¹` controlled solution. -/
theorem IsPiecewiseC1ControlledSol.mem_domain {b : ℝ → ℝ} {a γ : ℝ} {u : ℝ → ℝ} {p₀ : ℝ × ℝ}
    {sol : ℝ → ℝ × ℝ} (hsol : IsPiecewiseC1ControlledSol b a γ u p₀ sol)
    {t : ℝ} (ht : 0 ≤ t) : sol t ∈ stateSetS :=
  hsol.2.2.1 t ht

/-- A function differentiable on `(t₀, t₁)` with a continuous derivative `g` on `(t₀, t₁)` is
`C¹` on `(t₀, t₁)`. -/
theorem contDiffOn_one_of_hasDerivAt_Ioo {f g : ℝ → ℝ × ℝ} {t₀ t₁ : ℝ}
    (hd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt f (g t) t) (hg : ContinuousOn g (Ioo t₀ t₁)) :
    ContDiffOn ℝ 1 f (Ioo t₀ t₁) := by
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt,
    fun h0 ↦ absurd h0 (by decide), ?_⟩
  rw [contDiffOn_zero]
  exact hg.congr fun t ht ↦ (hd t ht).deriv

private lemma continuousOn_controlledBFSIRField_piece {b : ℝ → ℝ} {a γ : ℝ} {u_k : ℝ → ℝ}
    {sol : ℝ → ℝ × ℝ} {s : Set ℝ} (ha : 0 ≤ a) (hb_cont : ContinuousOn b (Icc 0 1))
    (hu_cont : ContinuousOn u_k s) (hsol_cont : ContinuousOn sol s)
    (hsol_mem : ∀ t ∈ s, sol t ∈ stateSetS) :
    ContinuousOn (fun t ↦ controlledBFSIRField b a γ (u_k t) (sol t)) s := by
  have hx_cont : ContinuousOn (fun t ↦ (sol t).1) s := continuous_fst.comp_continuousOn hsol_cont
  have hy_cont : ContinuousOn (fun t ↦ (sol t).2) s := continuous_snd.comp_continuousOn hsol_cont
  have hb_comp : ContinuousOn (fun t ↦ b (sol t).1) s :=
    hb_cont.comp hx_cont fun t ht ↦ (mem_Icc_of_mem_stateSetS (hsol_mem t ht)).1
  have hden_cont : ContinuousOn (fun t ↦ 1 + a * (sol t).2) s :=
    continuousOn_const.add (continuousOn_const.mul hy_cont)
  have hden_ne : ∀ t ∈ s, 1 + a * (sol t).2 ≠ 0 := fun t ht ↦ by
    linarith [mul_nonneg ha (mem_Icc_of_mem_stateSetS (hsol_mem t ht)).2.1]
  have hfrac : ContinuousOn (fun t ↦ b (sol t).1 / (1 + a * (sol t).2)) s :=
    hb_comp.div hden_cont hden_ne
  have hctrl : ContinuousOn (fun t ↦ 1 - u_k t) s := continuousOn_const.sub hu_cont
  have hmain : ContinuousOn
      (fun t ↦ (1 - u_k t) * (b (sol t).1 / (1 + a * (sol t).2)) * (sol t).1 * (sol t).2) s :=
    ((hctrl.mul hfrac).mul hx_cont).mul hy_cont
  have hfst : ContinuousOn
      (fun t ↦ -(1 - u_k t) * (b (sol t).1 / (1 + a * (sol t).2)) * (sol t).1 * (sol t).2) s := by
    have hneg : ContinuousOn
        (fun t ↦ -((1 - u_k t) * (b (sol t).1 / (1 + a * (sol t).2)) * (sol t).1 * (sol t).2))
        s := hmain.neg
    refine hneg.congr fun t _ ↦ ?_
    dsimp only [Pi.neg_apply]
    ring
  have hsnd : ContinuousOn
      (fun t ↦ (1 - u_k t) * (b (sol t).1 / (1 + a * (sol t).2)) * (sol t).1 * (sol t).2 -
        γ * (sol t).2) s :=
    hmain.sub (continuousOn_const.mul hy_cont)
  exact (hfst.prodMk hsnd).congr fun t _ ↦ by
    rw [controlledBFSIRField_def]

/-- Construct `IsPiecewiseC1ControlledSol` from open-interval `HasDerivAt` equations on pieces
where `u` matches continuous representatives `u_k`. -/
theorem isPiecewiseC1ControlledSol_of_hasDerivAt_pieces {b : ℝ → ℝ} {a γ : ℝ} {u : ℝ → ℝ}
    {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ} (ha : 0 ≤ a) (hb_cont : ContinuousOn b (Icc 0 1))
    (h0 : sol 0 = p₀) (hcont : ContinuousOn sol (Ici 0))
    (hmem : ∀ t ∈ Ici (0 : ℝ), sol t ∈ stateSetS) (τ : ℕ → ℝ) (hτ0 : τ 0 = 0)
    (hτ_mono : StrictMono τ) (hτ_tend : Tendsto τ atTop atTop)
    (hpieces : ∀ k : ℕ, ∃ u_k : ℝ → ℝ,
      ContinuousOn u_k (Ioo (τ k) (τ (k + 1))) ∧
        EqOn u u_k (Ioo (τ k) (τ (k + 1))) ∧
        ∀ t ∈ Ioo (τ k) (τ (k + 1)),
          HasDerivAt sol (controlledBFSIRField b a γ (u t) (sol t)) t) :
    IsPiecewiseC1ControlledSol b a γ u p₀ sol := by
  refine ⟨h0, hcont, hmem, τ, hτ0, hτ_mono, hτ_tend, fun k ↦ ?_⟩
  obtain ⟨u_k, hu_k_cont, hu_k_eq, hderiv⟩ := hpieces k
  have hk_nn : 0 ≤ τ k := by simpa only [hτ0] using hτ_mono.monotone (Nat.zero_le k)
  have hsub : Ioo (τ k) (τ (k + 1)) ⊆ Ici (0 : ℝ) := fun _ ht ↦ hk_nn.trans ht.1.le
  have hg_cont : ContinuousOn (fun t ↦ controlledBFSIRField b a γ (u t) (sol t))
      (Ioo (τ k) (τ (k + 1))) := by
    have hcont_k := continuousOn_controlledBFSIRField_piece (γ := γ) ha hb_cont hu_k_cont
      (hcont.mono hsub) (fun t ht ↦ hmem t (hsub ht))
    refine hcont_k.congr fun t ht ↦ ?_
    rw [hu_k_eq ht]
  exact ⟨contDiffOn_one_of_hasDerivAt_Ioo hderiv hg_cont, hderiv⟩

/-- Construct `IsPiecewiseC1ControlledSol` from closed-interval `HasDerivWithinAt` equations on
pieces `[τ k, τ (k + 1)]` with continuous `[0, 1]`-valued control pieces `u_k`. -/
theorem isPiecewiseC1ControlledSol_of_hasDerivWithinAt_pieces {b : ℝ → ℝ} {a γ : ℝ} {u : ℝ → ℝ}
    {p₀ : ℝ × ℝ} {sol : ℝ → ℝ × ℝ} (ha : 0 ≤ a) (hb_cont : ContinuousOn b (Icc 0 1))
    (h0 : sol 0 = p₀) (hcont : ContinuousOn sol (Ici 0))
    (hmem : ∀ t ∈ Ici (0 : ℝ), sol t ∈ stateSetS) (τ : ℕ → ℝ) (hτ0 : τ 0 = 0)
    (hτ_mono : StrictMono τ) (hτ_tend : Tendsto τ atTop atTop)
    (hpieces : ∀ k : ℕ, ∃ u_k : ℝ → ℝ,
      ContinuousOn u_k (Icc (τ k) (τ (k + 1))) ∧
        EqOn u u_k (Ioo (τ k) (τ (k + 1))) ∧
        ∀ t ∈ Icc (τ k) (τ (k + 1)),
          HasDerivWithinAt sol (controlledBFSIRField b a γ (u_k t) (sol t))
            (Icc (τ k) (τ (k + 1))) t) :
    IsPiecewiseC1ControlledSol b a γ u p₀ sol := by
  refine isPiecewiseC1ControlledSol_of_hasDerivAt_pieces ha hb_cont h0 hcont hmem τ hτ0
    hτ_mono hτ_tend fun k ↦ ?_
  obtain ⟨u_k, hu_k_cont, hu_k_eq, hderiv⟩ := hpieces k
  refine ⟨u_k, hu_k_cont.mono Ioo_subset_Icc_self, hu_k_eq, fun t ht ↦ ?_⟩
  have hd := (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rwa [← hu_k_eq ht] at hd

/-- Any uncontrolled global BF-SIR solution from `Model.lean` is a piecewise-`C¹` controlled
solution under the zero control `u ≡ 0`. -/
theorem isPiecewiseC1ControlledSol_of_isBFSIRSol {b : ℝ → ℝ} {a γ : ℝ} {p₀ : ℝ × ℝ}
    {sol : ℝ → ℝ × ℝ} (ha : 0 ≤ a) (hb_cont : ContinuousOn b (Icc 0 1))
    (hsol : IsBFSIRSol b a γ p₀ sol) :
    IsPiecewiseC1ControlledSol b a γ 0 p₀ sol := by
  refine isPiecewiseC1ControlledSol_of_hasDerivAt_pieces ha hb_cont hsol.apply_zero
    hsol.continuousOn (fun t ht ↦ hsol.mem_domain ht) (fun k : ℕ ↦ (k : ℝ)) Nat.cast_zero
    Nat.strictMono_cast tendsto_natCast_atTop_atTop fun k ↦
      ⟨0, continuousOn_const, fun _ _ ↦ rfl, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := (Nat.cast_nonneg k).trans_lt ht.1
  simpa only [Pi.zero_apply, controlledBFSIRField_zero_control] using hsol.hasDerivAt ht_pos

end ControlledSystem

end Papers.arxiv_2509_12257
