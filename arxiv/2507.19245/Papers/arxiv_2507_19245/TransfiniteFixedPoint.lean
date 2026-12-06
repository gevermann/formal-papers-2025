module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, Taylan Alpay,
   "Transfinite Fixed Points in Alpay Algebra as Ordinal Game Equilibria in Dependent Type
   Theory", arXiv:2507.19245, https://arxiv.org/abs/2507.19245. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19245.Defs
public import Mathlib.Order.FixedPoints
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.SetTheory.Cardinal.EventuallyConst

/-!
# Transfinite Fixed-Point Theorems and Formalization Counterexamples

This module formalizes Section 2.2 and Section 4 of `arXiv:2507.19245` (`main.tex`), including:

* Constructive well-foundedness of Brouwer / Church inductive tree ordinals `TreeOrd` and their
  strictly order-preserving embedding into Mathlib's `Ordinal.{0}` (`main.tex:212`).
* The accumulation technique `IsStableIter` (`main.tex:221`), showing equivalence between
  eventual stabilization of an ordinal iteration and reaching a fixed point.
* Theorem 4.1 (`Formal Transfinite Fixed Point`, `main.tex:236-238`):
  1. Existence of a stabilized fixed point (`formal_transfinite_fixed_point_exists`) under
     well-founded progressivity (`IsProgressive`) from any initial state `x₀ : State`, together
     with the sharp observation that strict well-founded descent stabilizes at a finite stage
     `Ω < Ordinal.omega0`.
  2. Public standard-Lean-axioms counterexamples showing that literal hypotheses (i)–(ii) of
     Theorem 4.1 do **not** imply uniqueness of the fixed point
     (`formal_transfinite_fixed_point_uniqueness_counterexample`,
     `completeLattice_uniqueness_counterexample`) and that nonemptiness of `State` is necessary
     (`empty_state_counterexample`).
  3. Sharp repaired existence-and-uniqueness theorems under well-founded pairwise contractiveness
     (`formal_transfinite_fixed_point_unique_of_pairwiseContractive`) and complete metric Banach
     contraction converging at limit ordinal `ω`
     (`formal_transfinite_fixed_point_unique_of_contracting`).
* Order-theoretic transfinite fixed-point theorems connecting Section 2 (`main.tex:91, 103-105`)
  to Mathlib's `OrderHom.lfp` (Knaster–Tarski) and `ChainCompletePartialOrder` (Bourbaki–Witt)
  via `Ordinal.eventuallyConst_of_monotone`.
-/

public section

namespace Papers.arxiv_2507_19245

universe u v

section TreeOrdinals

/-- Direct structural accessibility of every Brouwer tree ordinal under `TreeOrd.Step`. -/
theorem TreeOrd.wf_step : WellFounded TreeOrd.Step := by
  refine ⟨fun a ↦ ?_⟩
  induction a with
  | zero =>
    refine Acc.intro zero (fun y hy ↦ ?_)
    cases hy
  | succ a ih =>
    refine Acc.intro (succ a) (fun y hy ↦ ?_)
    cases hy
    exact ih
  | lim f ih =>
    refine Acc.intro (lim f) (fun y hy ↦ ?_)
    cases hy with
    | lim _ n => exact ih n

/-- The transitive subterm order `TreeOrd.LT` is constructively well-founded (`main.tex:212`). -/
theorem TreeOrd.wf_lt : WellFounded TreeOrd.LT := by
  rw [TreeOrd.lt_eq]
  exact TreeOrd.wf_step.transGen

/-- `TreeOrd.toOrdinal` strictly preserves one-step subterms. -/
theorem TreeOrd.toOrdinal_lt_of_step {a b : TreeOrd} (h : TreeOrd.Step a b) :
    a.toOrdinal < b.toOrdinal := by
  cases h with
  | succ a =>
    simp [toOrdinal_succ]
  | lim f n =>
    simpa [toOrdinal_lim] using Ordinal.lt_iSup_add_one (fun k ↦ (f k).toOrdinal) n

/-- `TreeOrd.toOrdinal` strictly preserves `TreeOrd.LT`. -/
theorem TreeOrd.toOrdinal_lt_of_lt {a b : TreeOrd} (h : TreeOrd.LT a b) :
    a.toOrdinal < b.toOrdinal := by
  rw [TreeOrd.lt_iff] at h
  induction h with
  | single hstep => exact toOrdinal_lt_of_step hstep
  | tail _ hstep ih => exact lt_trans ih (toOrdinal_lt_of_step hstep)

/-- The canonical tree ordinal `TreeOrd.omega` denotes `Ordinal.omega0`. -/
theorem TreeOrd.toOrdinal_omega : TreeOrd.omega.toOrdinal = Ordinal.omega0 := by
  have h1 : TreeOrd.omega.toOrdinal = ⨆ n : ℕ, ((n : Ordinal.{0}) + 1) := by
    rw [TreeOrd.toOrdinal_omega_eq_iSup]
    simp only [toOrdinal_ofNat]
  rw [h1]
  apply le_antisymm
  · exact Ordinal.iSup_le fun n ↦ by
      simp [Ordinal.natCast_lt_omega0]
  · rw [Ordinal.omega0_le]
    intro n
    exact le_trans (le_of_lt (Order.lt_succ (n : Ordinal.{0})))
      (Ordinal.le_iSup (fun k : ℕ ↦ (k : Ordinal.{0}) + 1) n)

end TreeOrdinals

section AccumulationAndProgressivity

variable {State : Type u} {M : Type v}

/-- Accumulation technique (`main.tex:221`): if an ordinal iteration `X` of `phi` is eventually
constant equal to `x`, then `x` is a fixed point of `phi` (and a semantic equilibrium). -/
theorem isFixedPt_of_isStableIter {phi : State → State} {x₀ : State}
    {X : Ordinal.{u} → State} (hIter : IsOrdinalIter phi x₀ X) {x : State}
    (hStab : IsStableIter X x) : Function.IsFixedPt phi x := by
  obtain ⟨Ω, hΩ⟩ := isStableIter_iff.mp hStab
  have h0 : X Ω = x := hΩ Ω le_rfl
  have h1 : X (Ω + 1) = x := hΩ (Ω + 1) (Order.le_succ Ω)
  change phi x = x
  calc
    phi x = phi (X Ω) := by rw [h0]
    _ = X (Ω + 1) := (hIter.add_one Ω).symm
    _ = x := h1

/-- Once `discreteTransfiniteIter` reaches a fixed point at ordinal `Ω`, it remains constant at
that fixed point for all ordinals `β ≥ Ω`. -/
theorem discreteTransfiniteIter_eq_of_isFixedPt {phi : State → State} (x₀ : State)
    {Ω : Ordinal.{u}} (hfix : Function.IsFixedPt phi (discreteTransfiniteIter.{u} phi x₀ Ω)) :
    ∀ β : Ordinal.{u}, Ω ≤ β →
      discreteTransfiniteIter.{u} phi x₀ β = discreteTransfiniteIter.{u} phi x₀ Ω := by
  intro β
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro hle
    have hΩ0 : Ω = 0 := le_antisymm hle bot_le
    rw [hΩ0]
  | add_one γ ih =>
    intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hΩγ : Ω ≤ γ := Order.le_of_lt_succ hlt
      rw [discreteTransfiniteIter_add_one, ih hΩγ]
      exact hfix.eq
  | limit o ho ih =>
    intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exact (discreteTransfiniteIter_isEventualLimitAt phi x₀ ho).eq
        ⟨Ω, hlt, fun γ hΩγ hγo ↦ ih γ hγo hΩγ⟩

/-- Stabilization of `discreteTransfiniteIter` at `x` is equivalent to reaching `x` as a fixed
point at some ordinal stage `Ω` (`main.tex:221`). -/
theorem isStableIter_discreteTransfiniteIter_iff {phi : State → State} (x₀ x : State) :
    IsStableIter (discreteTransfiniteIter.{u} phi x₀) x ↔
      ∃ Ω : Ordinal.{u}, discreteTransfiniteIter.{u} phi x₀ Ω = x ∧ Function.IsFixedPt phi x := by
  constructor
  · intro hStab
    have hfix : Function.IsFixedPt phi x :=
      isFixedPt_of_isStableIter (discreteTransfiniteIter_isOrdinalIter phi x₀) hStab
    obtain ⟨Ω, hΩ⟩ := isStableIter_iff.mp hStab
    exact ⟨Ω, hΩ Ω le_rfl, hfix⟩
  · rintro ⟨Ω, hΩ, hfix⟩
    rw [isStableIter_iff]
    refine ⟨Ω, fun β hle ↦ ?_⟩
    rw [discreteTransfiniteIter_eq_of_isFixedPt x₀ (hΩ.symm ▸ hfix) β hle, hΩ]

/-- Core well-founded recursion step: any progressive transformation with respect to a
well-founded relation `r` reaches a fixed point in finitely many iterations from every initial
state `x₀`. -/
theorem exists_iterate_isFixedPt_of_isProgressive {phi : State → State} {r : M → M → Prop}
    {μ : State → M} (hr : WellFounded r) (hProg : IsProgressive phi r μ) (x₀ : State) :
    ∃ n : ℕ, Function.IsFixedPt phi (phi^[n] x₀) := by
  have haux : ∀ m : M, ∀ x : State, μ x = m → ∃ n : ℕ, Function.IsFixedPt phi (phi^[n] x) := by
    intro m
    induction m using hr.induction with
    | h m ih =>
      intro x hx
      by_cases hfix : phi x = x
      · exact ⟨0, hfix⟩
      · have hlt : r (μ (phi x)) m := hx ▸ hProg.step hfix
        obtain ⟨n, hn⟩ := ih (μ (phi x)) hlt (phi x) rfl
        exact ⟨n + 1, by simpa [Function.iterate_succ_apply] using hn⟩
  exact haux (μ x₀) x₀ rfl

/-- **Theorem 4.1 (`Formal Transfinite Fixed Point`, `main.tex:236-238`, existence part)**:
Given an initial state `x₀ : State` and a transformation `phi : State → State` that is progressive
with respect to a well-founded relation `r` and measure `μ`, the transfinite iteration
`discreteTransfiniteIter phi x₀` stabilizes at an ordinal `Ω < Ordinal.omega0` to a fixed point
`x_infty` (equivalently a semantic equilibrium `IsSemanticEquilibrium phi x_infty`). -/
theorem formal_transfinite_fixed_point_exists {phi : State → State} {r : M → M → Prop}
    {μ : State → M} (hr : WellFounded r) (hProg : IsProgressive phi r μ) (x₀ : State) :
    ∃ Ω : Ordinal.{u}, Ω < Ordinal.omega0 ∧
      let x_infty := discreteTransfiniteIter.{u} phi x₀ Ω
      Function.IsFixedPt phi x_infty ∧
        IsSemanticEquilibrium phi x_infty ∧
        IsStableIter (discreteTransfiniteIter.{u} phi x₀) x_infty := by
  obtain ⟨n, hn⟩ := exists_iterate_isFixedPt_of_isProgressive hr hProg x₀
  refine ⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n, ?_⟩
  have hfix : Function.IsFixedPt phi (discreteTransfiniteIter.{u} phi x₀ (n : Ordinal.{u})) := by
    simpa [discreteTransfiniteIter_natCast] using hn
  refine ⟨hfix, isSemanticEquilibrium_iff.mpr hfix, ?_⟩
  rw [isStableIter_iff]
  exact ⟨(n : Ordinal.{u}), fun β hle ↦ discreteTransfiniteIter_eq_of_isFixedPt x₀ hfix β hle⟩

/-- **Theorem 4.1 (`Formal Transfinite Fixed Point`, `main.tex:236-238`, sharp repaired
existence and uniqueness)**:
Replacing unary progressivity by well-founded pairwise contractiveness (`IsPairwiseContractive`)
recovers **both** existence and global uniqueness of the fixed point `x_infty`, and guarantees
that the discrete transfinite iteration from **every** initial state `x₀` stabilizes at `x_infty`
at some stage `Ω < Ordinal.omega0`. -/
theorem formal_transfinite_fixed_point_unique_of_pairwiseContractive {phi : State → State}
    {r : M → M → Prop} {d : State → State → M} (hr : WellFounded r)
    (hContr : IsPairwiseContractive phi r d) [Nonempty State] :
    ∃! x_infty : State, Function.IsFixedPt phi x_infty ∧
      IsSemanticEquilibrium phi x_infty ∧
      ∀ x₀ : State, ∃ Ω : Ordinal.{u}, Ω < Ordinal.omega0 ∧
        discreteTransfiniteIter.{u} phi x₀ Ω = x_infty ∧
        IsStableIter (discreteTransfiniteIter.{u} phi x₀) x_infty := by
  have hirr : Std.Irrefl r := ⟨fun a ha ↦ hr.asymmetric a a ha ha⟩
  obtain ⟨xbase⟩ := ‹Nonempty State›
  obtain ⟨Ω₀, _, hfix₀, _, _⟩ :=
    formal_transfinite_fixed_point_exists.{u} hr hContr.isProgressive xbase
  let x_infty := discreteTransfiniteIter.{u} phi xbase Ω₀
  refine ⟨x_infty, ⟨hfix₀, isSemanticEquilibrium_iff.mpr hfix₀, ?_⟩, ?_⟩
  · intro x₀
    obtain ⟨Ω, hΩlt, hfix, _, hStab⟩ :=
      formal_transfinite_fixed_point_exists.{u} hr hContr.isProgressive x₀
    have heq : discreteTransfiniteIter.{u} phi x₀ Ω = x_infty :=
      hContr.fixedPoint_unique hirr hfix hfix₀
    exact ⟨Ω, hΩlt, heq, heq ▸ hStab⟩
  · rintro y ⟨hy, _, _⟩
    exact hContr.fixedPoint_unique hirr hy hfix₀

/-- Well-foundedness of `TreeOrd.LT` immediately instantiates Theorem 4.1 whenever `phi` is
progressive with a `TreeOrd`-valued measure (`main.tex:212, 237`). -/
theorem formal_transfinite_fixed_point_exists_treeOrd {phi : State → State}
    {μ : State → TreeOrd} (hProg : IsProgressive phi TreeOrd.LT μ) (x₀ : State) :
    ∃ x_infty : State, Function.IsFixedPt phi x_infty ∧
      IsStableIter (discreteTransfiniteIter.{u} phi x₀) x_infty := by
  obtain ⟨Ω, _, hfix, _, hStab⟩ :=
    formal_transfinite_fixed_point_exists.{u} TreeOrd.wf_lt hProg x₀
  exact ⟨discreteTransfiniteIter.{u} phi x₀ Ω, hfix, hStab⟩

/-- The least ordinal stage at which an ordinal-indexed sequence `X` reaches a fixed point of
`phi`, capturing the canonical stabilization ordinal `Ω` in `φ^∞ = φ^Ω` (`main.tex:103`). -/
@[nolint defsWithUnderscore]
noncomputable def leastStabilizingOrdinal (phi : State → State) (X : Ordinal.{u} → State) :
    Ordinal.{u} :=
  sInf { Ω : Ordinal.{u} | Function.IsFixedPt phi (X Ω) }

/-- Whenever an ordinal iteration `X` reaches a fixed point of `phi` at some stage, it reaches a
fixed point at `leastStabilizingOrdinal phi X`. -/
theorem leastStabilizingOrdinal_isFixedPt {phi : State → State} {X : Ordinal.{u} → State}
    (hEx : ∃ Ω : Ordinal.{u}, Function.IsFixedPt phi (X Ω)) :
    Function.IsFixedPt phi (X (leastStabilizingOrdinal phi X)) :=
  csInf_mem (s := { Ω : Ordinal.{u} | Function.IsFixedPt phi (X Ω) }) hEx

/-- `leastStabilizingOrdinal phi X` is minimal among all ordinal stages where `X` hits a fixed
point of `phi`. -/
theorem leastStabilizingOrdinal_le {phi : State → State} {X : Ordinal.{u} → State}
    {Ω : Ordinal.{u}} (hΩ : Function.IsFixedPt phi (X Ω)) :
    leastStabilizingOrdinal phi X ≤ Ω :=
  csInf_le' hΩ

end AccumulationAndProgressivity

section Counterexamples

/-- Helper map on `ℕ` for the counterexample to Theorem 4.1 uniqueness: fixes `0` and `1` and
decrements every `n ≥ 2` by `1`. -/
@[nolint defsWithUnderscore]
def clampOneStep : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => n + 1

/-- Value of `clampOneStep` at `0`. -/
@[simp]
theorem clampOneStep_zero : clampOneStep 0 = 0 := by rfl

/-- Value of `clampOneStep` at `1`. -/
@[simp]
theorem clampOneStep_one : clampOneStep 1 = 1 := by rfl

/-- Value of `clampOneStep` at `n + 2`. -/
@[simp]
theorem clampOneStep_add_two (n : ℕ) : clampOneStep (n + 2) = n + 1 := by rfl

/-- `clampOneStep` is strictly progressive with respect to `(· < ·)` and `id : ℕ → ℕ`. -/
theorem clampOneStep_isProgressive : IsProgressive clampOneStep (· < ·) id := by
  rw [isProgressive_iff]
  intro n hn
  match n with
  | 0 => exact absurd rfl hn
  | 1 => exact absurd rfl hn
  | k + 2 => exact Nat.lt_succ_self (k + 1)

/-- `clampOneStep` is monotone on `ℕ`. -/
theorem clampOneStep_monotone : Monotone clampOneStep := by
  intro a b hab
  match a, b with
  | 0, _ => exact Nat.zero_le _
  | 1, 0 => omega
  | 1, 1 => exact le_rfl
  | 1, _ + 2 => exact Nat.succ_le_succ (Nat.zero_le _)
  | _ + 2, 0 => omega
  | _ + 2, 1 => omega
  | _ + 2, _ + 2 => exact Nat.succ_le_succ (Nat.le_of_add_le_add_right hab)

/-- **Counterexample to uniqueness in Theorem 4.1 (`main.tex:236-238`)**:
On the infinite nonempty state space `ℕ`, the monotone transformation `clampOneStep` is
progressive with respect to the well-founded order `(ℕ, <)` and has a stabilizing ordinal
iteration from every initial state, yet admits two distinct fixed points `0 ≠ 1`. -/
theorem formal_transfinite_fixed_point_uniqueness_counterexample :
    ∃ phi : ℕ → ℕ,
      WellFounded ((· < ·) : ℕ → ℕ → Prop) ∧
      IsProgressive phi (· < ·) id ∧
      Monotone phi ∧
      (∀ x₀ : ℕ, ∃ x_infty : ℕ,
        IsStableIter (discreteTransfiniteIter.{0} phi x₀) x_infty ∧
        Function.IsFixedPt phi x_infty) ∧
      Function.IsFixedPt phi 0 ∧
      Function.IsFixedPt phi 1 ∧
      (0 : ℕ) ≠ 1 ∧
      ¬ ∃! x : ℕ, Function.IsFixedPt phi x := by
  refine ⟨clampOneStep, wellFounded_lt, clampOneStep_isProgressive, clampOneStep_monotone, ?_,
    rfl, rfl, Nat.zero_ne_one, ?_⟩
  · intro x₀
    obtain ⟨Ω, _, hfix, _, hStab⟩ :=
      formal_transfinite_fixed_point_exists.{0} wellFounded_lt clampOneStep_isProgressive x₀
    exact ⟨discreteTransfiniteIter.{0} clampOneStep x₀ Ω, hStab, hfix⟩
  · rintro ⟨x, -, hx⟩
    have h0 : (0 : ℕ) = x := hx 0 rfl
    have h1 : (1 : ℕ) = x := hx 1 rfl
    exact Nat.zero_ne_one (h0.trans h1.symm)

/-- **Complete-lattice / CPO counterexample to uniqueness (`main.tex:105, 227, 236-238`)**:
Even on the finite `CompleteLattice` `Fin 3`, a monotone, inflationary, idempotent, and
well-founded progressive map can admit two distinct fixed points (`1 ≠ 2`). -/
theorem completeLattice_uniqueness_counterexample :
    ∃ phi : Fin 3 → Fin 3,
      Monotone phi ∧
      (∀ x : Fin 3, x ≤ phi x) ∧
      (∀ x : Fin 3, phi (phi x) = phi x) ∧
      IsProgressive phi (· < ·) (fun x : Fin 3 ↦ 2 - x.val) ∧
      Function.IsFixedPt phi (1 : Fin 3) ∧
      Function.IsFixedPt phi (2 : Fin 3) ∧
      (1 : Fin 3) ≠ 2 ∧
      ¬ ∃! x : Fin 3, Function.IsFixedPt phi x := by
  let phi : Fin 3 → Fin 3 := fun x ↦ if x = 0 then 1 else x
  refine ⟨phi, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · change ∀ a b : Fin 3, a ≤ b → phi a ≤ phi b
    decide
  · decide
  · decide
  · rw [isProgressive_iff]
    decide
  · decide
  · decide
  · rintro ⟨x, -, hx⟩
    have h1 : (1 : Fin 3) = x := hx 1 (by decide)
    have h2 : (2 : Fin 3) = x := hx 2 (by decide)
    exact (by decide : (1 : Fin 3) ≠ 2) (h1.trans h2.symm)

/-- **Nonemptiness necessity for Theorem 4.1 (`main.tex:216, 236-238`)**:
On the empty type `PEmpty`, `id` vacuously satisfies both progressivity and pairwise
contractiveness, yet no fixed point exists; an initial state `x₀ : State` (as in `main.tex:216`)
is therefore required. -/
theorem empty_state_counterexample :
    IsProgressive (id : PEmpty → PEmpty) ((· < ·) : ℕ → ℕ → Prop) PEmpty.elim ∧
      IsPairwiseContractive (id : PEmpty → PEmpty) ((· < ·) : ℕ → ℕ → Prop)
        (fun x _ ↦ PEmpty.elim x) ∧
      ¬ ∃ x : PEmpty, Function.IsFixedPt id x :=
  ⟨isProgressive_iff.mpr fun x ↦ PEmpty.elim x,
    isPairwiseContractive_iff.mpr fun x ↦ PEmpty.elim x,
    fun ⟨x, _⟩ ↦ PEmpty.elim x⟩

end Counterexamples

section MetricAndTopologicalConvergence

variable {State : Type u}

/-- Once `topologicalTransfiniteIter` reaches a fixed point at ordinal `Ω` in a Hausdorff space,
it remains constant at that fixed point for every ordinal `β ≥ Ω`. -/
theorem topologicalTransfiniteIter_eq_of_isFixedPt [TopologicalSpace State] [T2Space State]
    {phi : State → State} (x₀ : State) {Ω : Ordinal.{u}}
    (hfix : Function.IsFixedPt phi (topologicalTransfiniteIter.{u} phi x₀ Ω)) :
    ∀ β : Ordinal.{u}, Ω ≤ β →
      topologicalTransfiniteIter.{u} phi x₀ β = topologicalTransfiniteIter.{u} phi x₀ Ω := by
  intro β
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro hle
    have hΩ0 : Ω = 0 := le_antisymm hle bot_le
    rw [hΩ0]
  | add_one γ ih =>
    intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hΩγ : Ω ≤ γ := Order.le_of_lt_succ hlt
      rw [topologicalTransfiniteIter_add_one, ih hΩγ]
      exact hfix.eq
  | limit o ho ih =>
    intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · refine topologicalTransfiniteIter_limit_eq phi x₀ ho ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.Ici_mem_atTop (⟨Ω, hlt⟩ : Set.Iio o)] with γ hγ
      exact (ih γ.1 γ.2 hγ).symm

/-- If the finite iterate sequence `n ↦ phi^[n] x₀` converges to `l` in a Hausdorff space, then
`topologicalTransfiniteIter phi x₀ Ordinal.omega0 = l`. -/
theorem topologicalTransfiniteIter_omega0_eq_of_tendsto [TopologicalSpace State] [T2Space State]
    {phi : State → State} {x₀ l : State}
    (hl : Filter.Tendsto (fun n : ℕ ↦ phi^[n] x₀) Filter.atTop (nhds l)) :
    topologicalTransfiniteIter.{u} phi x₀ Ordinal.omega0 = l := by
  refine topologicalTransfiniteIter_limit_eq phi x₀ Ordinal.isSuccLimit_omega0 ?_
  have : Nonempty (Set.Iio (Ordinal.omega0 : Ordinal.{u})) := ⟨⟨0, Ordinal.omega0_pos⟩⟩
  rw [Filter.tendsto_atTop'] at hl ⊢
  intro s hs
  obtain ⟨N, hN⟩ := hl s hs
  refine ⟨⟨(N : Ordinal.{u}), Ordinal.natCast_lt_omega0 N⟩, fun β hβ ↦ ?_⟩
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp β.2
  have hNn : N ≤ n := by
    have hle : (N : Ordinal.{u}) ≤ (n : Ordinal.{u}) := hn ▸ hβ
    exact Nat.cast_le.mp hle
  have hval : topologicalTransfiniteIter.{u} phi x₀ β.1 = phi^[n] x₀ := by
    rw [hn, topologicalTransfiniteIter_natCast]
  rw [hval]
  exact hN n hNn

/-- **Banach transfinite stabilization at `ω` (`main.tex:89, 103, 127, 236-238`)**:
For any Banach contraction `ContractingWith K phi` on a nonempty complete metric space `State`,
the topological transfinite iteration `topologicalTransfiniteIter phi x₀` reaches the unique
fixed point `hf.fixedPoint phi` at the first limit ordinal `Ordinal.omega0`, remains constant at
it for all `β ≥ Ordinal.omega0`, and provides the unique semantic equilibrium of `phi`. -/
theorem formal_transfinite_fixed_point_unique_of_contracting [MetricSpace State]
    [CompleteSpace State] [Nonempty State] {K : NNReal} {phi : State → State}
    (hf : ContractingWith K phi) (x₀ : State) :
    topologicalTransfiniteIter.{u} phi x₀ Ordinal.omega0 = hf.fixedPoint phi ∧
      (∀ β : Ordinal.{u}, Ordinal.omega0 ≤ β →
        topologicalTransfiniteIter.{u} phi x₀ β = hf.fixedPoint phi) ∧
      IsStableIter (topologicalTransfiniteIter.{u} phi x₀) (hf.fixedPoint phi) ∧
      Function.IsFixedPt phi (hf.fixedPoint phi) ∧
      IsSemanticEquilibrium phi (hf.fixedPoint phi) ∧
      (∀ y : State, Function.IsFixedPt phi y → y = hf.fixedPoint phi) := by
  have hω : topologicalTransfiniteIter.{u} phi x₀ Ordinal.omega0 = hf.fixedPoint phi :=
    topologicalTransfiniteIter_omega0_eq_of_tendsto (hf.tendsto_iterate_fixedPoint x₀)
  have hfix : Function.IsFixedPt phi (hf.fixedPoint phi) := hf.fixedPoint_isFixedPt
  have hconst : ∀ β : Ordinal.{u}, Ordinal.omega0 ≤ β →
      topologicalTransfiniteIter.{u} phi x₀ β = hf.fixedPoint phi := by
    intro β hβ
    rw [← hω]
    exact topologicalTransfiniteIter_eq_of_isFixedPt x₀ (hω.symm ▸ hfix) β hβ
  exact ⟨hω, hconst, isStableIter_iff.mpr ⟨Ordinal.omega0, hconst⟩, hfix,
    isSemanticEquilibrium_iff.mpr hfix, fun y hy ↦ hf.fixedPoint_unique hy⟩

end MetricAndTopologicalConvergence

section OrderTheoreticTransfiniteStabilization

variable {State : Type u}

/-- Transfinite iteration of a monotone endomorphism `f : State →o State` on a `CompleteLattice`
starting from `⊥` is monotone on `Ordinal.{u}` (`main.tex:91, 103-105`). -/
theorem latticeTransfiniteIter_monotone [CompleteLattice State] (f : State →o State) :
    Monotone (latticeTransfiniteIter.{u} f ⊥) := by
  have hboth : ∀ β : Ordinal.{u},
      (∀ α : Ordinal.{u}, α ≤ β →
        latticeTransfiniteIter.{u} f ⊥ α ≤ latticeTransfiniteIter.{u} f ⊥ β) ∧
      latticeTransfiniteIter.{u} f ⊥ β ≤ f (latticeTransfiniteIter.{u} f ⊥ β) := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero =>
      refine ⟨fun α hα ↦ ?_, by simp⟩
      have hα0 : α = 0 := le_antisymm hα bot_le
      rw [hα0]
    | add_one γ ih =>
      refine ⟨fun α hα ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le hα with rfl | hlt
        · exact le_rfl
        · have hαγ : α ≤ γ := Order.le_of_lt_succ hlt
          rw [latticeTransfiniteIter_add_one]
          exact le_trans (ih.1 α hαγ) ih.2
      · rw [latticeTransfiniteIter_add_one]
        exact f.monotone ih.2
    | limit o ho ih =>
      have hle : ∀ α : Ordinal.{u}, α ≤ o →
          latticeTransfiniteIter.{u} f ⊥ α ≤ latticeTransfiniteIter.{u} f ⊥ o := by
        intro α hα
        rcases eq_or_lt_of_le hα with rfl | hlt
        · exact le_rfl
        · rw [latticeTransfiniteIter_limit f ⊥ ho]
          exact le_iSup (fun δ : Set.Iio o ↦ latticeTransfiniteIter.{u} f ⊥ δ.1) ⟨α, hlt⟩
      refine ⟨hle, ?_⟩
      rw [latticeTransfiniteIter_limit f ⊥ ho]
      refine iSup_le fun δ ↦ ?_
      have hδ : latticeTransfiniteIter.{u} f ⊥ δ.1 ≤
          ⨆ β : Set.Iio o, latticeTransfiniteIter.{u} f ⊥ β.1 :=
        le_iSup (fun β : Set.Iio o ↦ latticeTransfiniteIter.{u} f ⊥ β.1) δ
      exact le_trans (ih δ.1 δ.2).2 (f.monotone hδ)
  intro α β hαβ
  exact (hboth β).1 α hαβ

/-- Every transfinite approximant of a monotone map `f : State →o State` from `⊥` lies below its
Knaster–Tarski least fixed point `f.lfp`. -/
theorem latticeTransfiniteIter_le_lfp [CompleteLattice State] (f : State →o State)
    (α : Ordinal.{u}) : latticeTransfiniteIter.{u} f ⊥ α ≤ f.lfp := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    simp
  | add_one γ ih =>
    rw [latticeTransfiniteIter_add_one, ← f.map_lfp]
    exact f.monotone ih
  | limit o ho ih =>
    rw [latticeTransfiniteIter_limit f ⊥ ho]
    exact iSup_le fun δ ↦ ih δ.1 δ.2

/-- **Transfinite Knaster–Tarski stabilization (`main.tex:91, 103-105`)**:
For any monotone operator `f : State →o State` on a `CompleteLattice State`, the transfinite
iteration `latticeTransfiniteIter f ⊥` stabilizes at some ordinal `Ω : Ordinal.{u}` to the exact
Knaster–Tarski least fixed point `f.lfp`. -/
theorem latticeTransfiniteIter_stabilizes_at_lfp [CompleteLattice State] (f : State →o State) :
    ∃ Ω : Ordinal.{u},
      latticeTransfiniteIter.{u} f ⊥ Ω = f.lfp ∧
      (∀ β : Ordinal.{u}, Ω ≤ β → latticeTransfiniteIter.{u} f ⊥ β = f.lfp) ∧
      IsStableIter (latticeTransfiniteIter.{u} f ⊥) f.lfp ∧
      Function.IsFixedPt f (latticeTransfiniteIter.{u} f ⊥ Ω) := by
  have hev : Filter.atTop.EventuallyConst (latticeTransfiniteIter.{u} f ⊥) :=
    Ordinal.eventuallyConst_of_monotone (latticeTransfiniteIter_monotone f)
  rw [Filter.eventuallyConst_atTop] at hev
  obtain ⟨Ω, hΩ⟩ := hev
  have hfix : Function.IsFixedPt f (latticeTransfiniteIter.{u} f ⊥ Ω) := by
    change f (latticeTransfiniteIter.{u} f ⊥ Ω) = latticeTransfiniteIter.{u} f ⊥ Ω
    rw [← latticeTransfiniteIter_add_one (⇑f) ⊥ Ω]
    exact hΩ (Ω + 1) (Order.le_succ Ω)
  have heq : latticeTransfiniteIter.{u} f ⊥ Ω = f.lfp :=
    le_antisymm (latticeTransfiniteIter_le_lfp f Ω) (f.lfp_le_fixed hfix.eq)
  have hconst : ∀ β : Ordinal.{u}, Ω ≤ β → latticeTransfiniteIter.{u} f ⊥ β = f.lfp := by
    intro β hβ
    rw [hΩ β hβ, heq]
  exact ⟨Ω, heq, hconst, isStableIter_iff.mpr ⟨Ω, hconst⟩, hfix⟩

/-- Transfinite iteration of an inflationary operator (`∀ x, x ≤ phi x`) on a
`ChainCompletePartialOrder` is monotone on `Ordinal.{u}` (`main.tex:105`). -/
theorem cpoTransfiniteIter_monotone_of_inflationary [ChainCompletePartialOrder State]
    {phi : State → State} (h_infl : ∀ x : State, x ≤ phi x) (x₀ : State) :
    Monotone (cpoTransfiniteIter.{u} phi x₀) := by
  have hle : ∀ β : Ordinal.{u}, ∀ α : Ordinal.{u}, α ≤ β →
      cpoTransfiniteIter.{u} phi x₀ α ≤ cpoTransfiniteIter.{u} phi x₀ β := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero =>
      intro α hα
      have hα0 : α = 0 := le_antisymm hα bot_le
      rw [hα0]
    | add_one γ ih =>
      intro α hα
      rcases eq_or_lt_of_le hα with rfl | hlt
      · exact le_rfl
      · have hαγ : α ≤ γ := Order.le_of_lt_succ hlt
        rw [cpoTransfiniteIter_add_one]
        exact le_trans (ih α hαγ) (h_infl _)
    | limit o ho ih =>
      have hne : (Set.range (fun δ : Set.Iio o ↦ cpoTransfiniteIter.{u} phi x₀ δ.1)).Nonempty :=
        ⟨cpoTransfiniteIter.{u} phi x₀ 0, ⟨⟨0, ho.bot_lt⟩, rfl⟩⟩
      have hch : IsChain (· ≤ ·)
          (Set.range (fun δ : Set.Iio o ↦ cpoTransfiniteIter.{u} phi x₀ δ.1)) := by
        rintro _ ⟨δ₁, rfl⟩ _ ⟨δ₂, rfl⟩ _
        rcases le_total δ₁.1 δ₂.1 with h12 | h21
        · exact Or.inl (ih δ₂.1 δ₂.2 δ₁.1 h12)
        · exact Or.inr (ih δ₁.1 δ₁.2 δ₂.1 h21)
      intro α hα
      rcases eq_or_lt_of_le hα with rfl | hlt
      · exact le_rfl
      · rw [cpoTransfiniteIter_limit phi x₀ ho hne hch]
        exact ChainCompletePartialOrder.le_cSup
          ⟨Set.range (fun δ : Set.Iio o ↦ cpoTransfiniteIter.{u} phi x₀ δ.1), hne, hch⟩
          (cpoTransfiniteIter.{u} phi x₀ α) ⟨⟨α, hlt⟩, rfl⟩
  intro α β hαβ
  exact hle β α hαβ

/-- **Transfinite Bourbaki–Witt stabilization (`main.tex:103-105`)**:
For any inflationary map `phi : State → State` on a `ChainCompletePartialOrder`, the transfinite
iteration `cpoTransfiniteIter phi x₀` stabilizes at some ordinal `Ω : Ordinal.{u}` to a fixed
point `x_infty ≥ x₀`. -/
theorem cpoTransfiniteIter_stabilizes_of_inflationary [ChainCompletePartialOrder State]
    {phi : State → State} (h_infl : ∀ x : State, x ≤ phi x) (x₀ : State) :
    ∃ Ω : Ordinal.{u},
      let x_infty := cpoTransfiniteIter.{u} phi x₀ Ω
      x₀ ≤ x_infty ∧
        Function.IsFixedPt phi x_infty ∧
        IsSemanticEquilibrium phi x_infty ∧
        IsStableIter (cpoTransfiniteIter.{u} phi x₀) x_infty := by
  have hmono := cpoTransfiniteIter_monotone_of_inflationary.{u} h_infl x₀
  have hev : Filter.atTop.EventuallyConst (cpoTransfiniteIter.{u} phi x₀) :=
    Ordinal.eventuallyConst_of_monotone hmono
  rw [Filter.eventuallyConst_atTop] at hev
  obtain ⟨Ω, hΩ⟩ := hev
  have hfix : Function.IsFixedPt phi (cpoTransfiniteIter.{u} phi x₀ Ω) := by
    change phi (cpoTransfiniteIter.{u} phi x₀ Ω) = cpoTransfiniteIter.{u} phi x₀ Ω
    rw [← cpoTransfiniteIter_add_one phi x₀ Ω]
    exact hΩ (Ω + 1) (Order.le_succ Ω)
  have hle0 : x₀ ≤ cpoTransfiniteIter.{u} phi x₀ Ω := by
    simpa [cpoTransfiniteIter_zero] using hmono bot_le
  exact ⟨Ω, hle0, hfix, isSemanticEquilibrium_iff.mpr hfix, isStableIter_iff.mpr ⟨Ω, hΩ⟩⟩

end OrderTheoreticTransfiniteStabilization

end Papers.arxiv_2507_19245
