module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Jaehn, Niklas Jost, "Approximation
   guarantees for Hub Covering Problems", arXiv:2503.02566, https://arxiv.org/abs/2503.02566.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_02566/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Real-Valued Metric Model and 0–1 ILP Equivalences for Hub Covering Problems

Formalizes the real-valued metric-space formulation of Hub Covering Problems from Section 2
(`main.tex`, lines 188–351) of *Approximation guarantees for Hub
Covering Problems* (`arXiv:2503.02566`), including:

* the exact 0–1 ILP formulations of MA 1 and SA 1 (`MA1ILPFeasible`, `SA1ILPFeasible`) and their
  equivalence with combinatorial hub-set and assignment feasibility (`ma1_ilp_iff_comb`,
  `sa1_ilp_iff_comb`);
* the inclusion `SA 1 → MA 1` (`sa1_implies_ma1`);
* the genuine `MetricSpace (B ⊕ H)` induced by a Variant 2 graph with edge weights `{1, 2}`
  (`variant2MetricSpace`), the 4-case path-length characterization for `α = 0.5`, `φ = 2.75`
  (`variant2Dist_tour_iff`), and strict containment `Variant 2 ⊊ Variant 1`
  (`exists_variant1_not_variant2`, `main.tex:670`).
-/

public section

namespace Papers.arxiv_2503_02566

/-- A real-valued metric Hub Covering Problem instance on finite branch set `B` and hub set `H`
with a pseudometric `metric : PseudoMetricSpace (B ⊕ H)` (allowing
`metric.dist (Sum.inl b) (Sum.inr h) = 0` when a branch may be upgraded to a hub, per Section 2,
`main.tex:192`). -/
structure MetricHCPInstance (B H : Type*) where
  /-- Pseudometric distance structure on the disjoint union `B ⊕ H`. -/
  metric : PseudoMetricSpace (B ⊕ H)
  /-- Setup cost `c_h ≥ 0` for opening each hub `h`. -/
  cost : H → ℝ
  /-- Nonnegativity of hub setup costs. -/
  cost_nonneg : ∀ h, 0 ≤ cost h
  /-- Set of delivery tasks `τ ⊆ B × B`. -/
  tasks : Finset (B × B)
  /-- Hub-to-hub discount factor `α ∈ [0, 1]`. -/
  alpha : ℝ
  /-- Lower bound `0 ≤ α`. -/
  alpha_nonneg : 0 ≤ alpha
  /-- Upper bound `α ≤ 1`. -/
  alpha_le_one : alpha ≤ 1
  /-- Distance threshold `φ ≥ 0`. -/
  phi : ℝ
  /-- Nonnegativity of `φ`. -/
  phi_nonneg : 0 ≤ phi

namespace MetricHCPInstance

variable {B H : Type*}

/-- Length `d(b, h) + α · d(h, h') + d(h', b')` of the tour `b → h → h' → b'`. -/
@[expose] noncomputable def tourLength (I : MetricHCPInstance B H) (b b' : B) (h h' : H) : ℝ :=
  I.metric.dist (Sum.inl b) (Sum.inr h) +
    I.alpha * I.metric.dist (Sum.inr h) (Sum.inr h') +
    I.metric.dist (Sum.inr h') (Sum.inl b')

/-- A Variant 1 tour `(b, h, h', b')` is valid when its length does not exceed `φ`. -/
@[expose] def ValidTour (I : MetricHCPInstance B H) (b b' : B) (h h' : H) : Prop :=
  I.tourLength b b' h h' ≤ I.phi

/-- Combinatorial MA 1 feasibility for an open hub set `Y : Finset H`: every task `(b, b') ∈ τ`
admits a valid tour using open hubs `h, h' ∈ Y`. -/
@[expose] def MA1CombFeasible (I : MetricHCPInstance B H) (Y : Finset H) : Prop :=
  ∀ p ∈ I.tasks, ∃ h ∈ Y, ∃ h' ∈ Y, I.ValidTour p.1 p.2 h h'

/-- Combinatorial SA 1 feasibility for an open hub set `Y : Finset H` and branch assignment
`a : B → H`: every branch is assigned to an open hub and every task tour is valid. -/
@[expose] def SA1CombFeasible (I : MetricHCPInstance B H) (Y : Finset H) (a : B → H) : Prop :=
  (∀ b, a b ∈ Y) ∧ ∀ p ∈ I.tasks, I.ValidTour p.1 p.2 (a p.1) (a p.2)

/-- Objective value `∑ h ∈ Y, c_h` of opening hub set `Y`. -/
@[expose] noncomputable def openCost (I : MetricHCPInstance B H) (Y : Finset H) : ℝ :=
  ∑ h ∈ Y, I.cost h

/-- Opening no hubs has zero cost. -/
@[simp] theorem openCost_empty (I : MetricHCPInstance B H) : I.openCost ∅ = 0 := by
  simp [openCost]

/-- Opening two distinct hubs costs the sum of their opening costs. -/
theorem openCost_pair [DecidableEq H] (I : MetricHCPInstance B H) {h h' : H} (hne : h ≠ h') :
    I.openCost {h, h'} = I.cost h + I.cost h' := by
  simp [openCost, Finset.sum_pair hne]

/-- Opening `{h, h'}` costs at most `I.cost h + I.cost h'` (even if `h = h'`). -/
theorem openCost_pair_le [DecidableEq H] (I : MetricHCPInstance B H) (h h' : H) :
    I.openCost {h, h'} ≤ I.cost h + I.cost h' := by
  by_cases heq : h = h'
  · subst heq
    have hnn := I.cost_nonneg h
    simp only [Finset.pair_eq_singleton, openCost, Finset.sum_singleton]
    linarith
  · rw [I.openCost_pair heq]

/-- Opening a hub set has nonnegative cost. -/
theorem openCost_nonneg (I : MetricHCPInstance B H) (Y : Finset H) :
    0 ≤ I.openCost Y :=
  Finset.sum_nonneg fun h _ => I.cost_nonneg h

/-- Opening a finite union of hub sets costs at most the sum of their individual opening costs. -/
theorem openCost_biUnion_le {ι : Type*} [DecidableEq H] (I : MetricHCPInstance B H)
    (S : Finset ι) (f : ι → Finset H) :
    I.openCost (S.biUnion f) ≤ ∑ x ∈ S, I.openCost (f x) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : I.openCost (f a ∪ s.biUnion f) ≤ I.openCost (f a) + I.openCost (s.biUnion f) := by
      simp only [openCost]
      have h := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := I.cost)
      have hnn : 0 ≤ ∑ x ∈ f a ∩ s.biUnion f, I.cost x :=
        Finset.sum_nonneg fun x _ => I.cost_nonneg x
      linarith
    linarith

/-- When all hub costs equal `1`, `openCost Y` equals the cardinality of `Y`. -/
theorem openCost_eq_card_of_const_one (I : MetricHCPInstance B H) (h1 : ∀ h, I.cost h = 1)
    (Y : Finset H) : I.openCost Y = (Y.card : ℝ) := by
  simp [openCost, h1]

/-- Monotonicity of `openCost` under subset inclusion. -/
theorem openCost_mono (I : MetricHCPInstance B H) {Y₁ Y₂ : Finset H} (hsub : Y₁ ⊆ Y₂) :
    I.openCost Y₁ ≤ I.openCost Y₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => I.cost_nonneg h

/-- Exact 0–1 ILP formulation of MA 1 (Equations (1)–(6) and Variant 1 constraint,
`main.tex:220–228, 285`). -/
@[expose] def MA1ILPFeasible [Fintype H] (I : MetricHCPInstance B H) (Y : H → ℕ)
    (X : B → H → H → B → ℕ) : Prop :=
  (∀ h, Y h = 0 ∨ Y h = 1) ∧
  (∀ b b' h h', X b h h' b' = 0 ∨ X b h h' b' = 1) ∧
  (∀ p ∈ I.tasks, 1 ≤ ∑ h : H, ∑ h' : H, X p.1 h h' p.2) ∧
  (∀ b b' h h', X b h h' b' ≤ Y h) ∧
  (∀ b b' h h', X b h h' b' ≤ Y h') ∧
  (∀ b b' h h', I.tourLength b b' h h' * (X b h h' b' : ℝ) ≤ I.phi)

/-- Exact 0–1 ILP formulation of SA 1 (`main.tex:255–260, 288`, with `X_{b'h'}` on tasks). -/
@[expose] def SA1ILPFeasible [Fintype H] (I : MetricHCPInstance B H) (Y : H → ℕ)
    (X : B → H → ℕ) : Prop :=
  (∀ h, Y h = 0 ∨ Y h = 1) ∧
  (∀ b h, X b h = 0 ∨ X b h = 1) ∧
  (∀ b, ∑ h : H, X b h = 1) ∧
  (∀ b h, X b h ≤ Y h) ∧
  (∀ p ∈ I.tasks, ∀ h h',
    I.tourLength p.1 p.2 h h' * (X p.1 h : ℝ) * (X p.2 h' : ℝ) ≤ I.phi)

/-- ILP objective value `∑ h, Y_h · c_h`. -/
@[expose] noncomputable def ilpObjective [Fintype H] (I : MetricHCPInstance B H) (Y : H → ℕ) : ℝ :=
  ∑ h : H, (Y h : ℝ) * I.cost h

/-- Equivalence between the MA 1 0–1 ILP and combinatorial hub-set feasibility with identical
objective value (`main.tex:220–228, 285`). -/
theorem ma1_ilp_iff_comb [Fintype H] [DecidableEq H]
    (I : MetricHCPInstance B H) (Y : Finset H) :
    (∃ X, I.MA1ILPFeasible (fun h => if h ∈ Y then 1 else 0) X) ↔ I.MA1CombFeasible Y := by
  classical
  constructor
  · rintro ⟨X, _, hX01, hcov, hle1, hle2, htour⟩ p hp
    have hsum := hcov p hp
    have hex : ∃ h : H, ∃ h' : H, X p.1 h h' p.2 = 1 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ h : H, ∑ h' : H, X p.1 h h' p.2 = 0 := by
        apply Finset.sum_eq_zero
        intro h _
        apply Finset.sum_eq_zero
        intro h' _
        rcases hX01 p.1 p.2 h h' with h0 | h1
        · exact h0
        · exact absurd h1 (hall h h')
      omega
    obtain ⟨h, h', h1⟩ := hex
    have hhY : h ∈ Y := by
      have := hle1 p.1 p.2 h h'
      rw [h1] at this
      by_contra hnot
      simp [hnot] at this
    have hh'Y : h' ∈ Y := by
      have := hle2 p.1 p.2 h h'
      rw [h1] at this
      by_contra hnot
      simp [hnot] at this
    have hlen := htour p.1 p.2 h h'
    rw [h1, Nat.cast_one, mul_one] at hlen
    exact ⟨h, hhY, h', hh'Y, hlen⟩
  · intro hcomb
    let pickH (p : B × B) : Option (H × H) :=
      if hp : p ∈ I.tasks then
        let h := (hcomb p hp).choose
        let h' := (hcomb p hp).choose_spec.2.choose
        some (h, h')
      else none
    refine ⟨fun b h h' b' => if pickH (b, b') = some (h, h') then 1 else 0,
      fun h => by by_cases hmem : h ∈ Y <;> simp [hmem],
      fun b b' h h' => by by_cases hp : pickH (b, b') = some (h, h') <;> simp [hp],
      ?_, ?_, ?_, ?_⟩
    · intro p hp
      let h₀ := (hcomb p hp).choose
      let h'₀ := (hcomb p hp).choose_spec.2.choose
      have hpick : pickH (p.1, p.2) = some (h₀, h'₀) := by
        simp [pickH, hp, h₀, h'₀]
      have hterm : (if pickH (p.1, p.2) = some (h₀, h'₀) then 1 else 0) = 1 := by
        simp [hpick]
      calc 1 = (if pickH (p.1, p.2) = some (h₀, h'₀) then 1 else 0) := hterm.symm
        _ ≤ ∑ h' : H, (if pickH (p.1, p.2) = some (h₀, h') then 1 else 0) :=
            Finset.single_le_sum (f := fun h' => if pickH (p.1, p.2) = some (h₀, h') then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ h'₀)
        _ ≤ ∑ h : H, ∑ h' : H, (if pickH (p.1, p.2) = some (h, h') then 1 else 0) :=
            Finset.single_le_sum (f := fun h => ∑ h' : H,
              if pickH (p.1, p.2) = some (h, h') then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ h₀)
    · intro b b' h h'
      dsimp only
      by_cases hp : pickH (b, b') = some (h, h')
      · rw [ite_eq_left hp]
        by_cases hmem : (b, b') ∈ I.tasks
        · simp only [pickH, hmem, dite_true, Option.some.injEq, Prod.mk.injEq] at hp
          have hhY : h ∈ Y := hp.1 ▸ (hcomb (b, b') hmem).choose_spec.1
          simp [hhY]
        · simp [pickH, hmem] at hp
      · rw [ite_eq_right hp]
        exact Nat.zero_le _
    · intro b b' h h'
      dsimp only
      by_cases hp : pickH (b, b') = some (h, h')
      · rw [ite_eq_left hp]
        by_cases hmem : (b, b') ∈ I.tasks
        · simp only [pickH, hmem, dite_true, Option.some.injEq, Prod.mk.injEq] at hp
          have hh'Y : h' ∈ Y := hp.2 ▸ (hcomb (b, b') hmem).choose_spec.2.choose_spec.1
          simp [hh'Y]
        · simp [pickH, hmem] at hp
      · rw [ite_eq_right hp]
        exact Nat.zero_le _
    · intro b b' h h'
      dsimp only
      by_cases hp : pickH (b, b') = some (h, h')
      · rw [ite_eq_left hp, Nat.cast_one, mul_one]
        by_cases hmem : (b, b') ∈ I.tasks
        · simp only [pickH, hmem, dite_true, Option.some.injEq, Prod.mk.injEq] at hp
          have hvt : I.ValidTour b b' h h' :=
            hp.1 ▸ hp.2 ▸ (hcomb (b, b') hmem).choose_spec.2.choose_spec.2
          exact hvt
        · simp [pickH, hmem] at hp
      · rw [ite_eq_right hp, Nat.cast_zero, mul_zero]
        exact I.phi_nonneg

/-- Equivalence between the SA 1 0–1 ILP and combinatorial single-allocation feasibility
(`main.tex:255–260, 288`). -/
theorem sa1_ilp_iff_comb [Fintype H] [DecidableEq H]
    (I : MetricHCPInstance B H) (Y : Finset H) :
    (∃ X, I.SA1ILPFeasible (fun h => if h ∈ Y then 1 else 0) X) ↔
      ∃ a : B → H, I.SA1CombFeasible Y a := by
  classical
  constructor
  · rintro ⟨X, _, hX01, hsum1, hleY, htour⟩
    have hex : ∀ b : B, ∃ h : H, X b h = 1 := fun b => by
      by_contra hall
      push Not at hall
      have hz : ∑ h : H, X b h = 0 := by
        apply Finset.sum_eq_zero
        intro h _
        rcases hX01 b h with h0 | h1
        · exact h0
        · exact absurd h1 (hall h)
      have := hsum1 b
      omega
    refine ⟨fun b => (hex b).choose, fun b => ?_, fun p hp => ?_⟩
    · have hle := hleY b (hex b).choose
      rw [(hex b).choose_spec] at hle
      by_contra hnot
      simp [hnot] at hle
    · have hlen := htour p hp (hex p.1).choose (hex p.2).choose
      rw [(hex p.1).choose_spec, (hex p.2).choose_spec] at hlen
      simpa [ValidTour] using hlen
  · rintro ⟨a, haY, hatour⟩
    refine ⟨fun b h => if a b = h then 1 else 0,
      fun h => by by_cases hmem : h ∈ Y <;> simp [hmem],
      fun b h => by by_cases heq : a b = h <;> simp [heq],
      fun b => by simp [Finset.sum_ite_eq],
      fun b h => by
        dsimp only
        by_cases heq : a b = h
        · rw [ite_eq_left heq]; subst heq; simp [haY b]
        · rw [ite_eq_right heq]; exact Nat.zero_le _,
      fun p hp h h' => by
        dsimp only
        by_cases h1 : a p.1 = h
        · by_cases h2 : a p.2 = h'
          · rw [ite_eq_left h1, ite_eq_left h2, Nat.cast_one, mul_one, mul_one]
            subst h1; subst h2; exact hatour p hp
          · rw [ite_eq_left h1, ite_eq_right h2, Nat.cast_zero, mul_zero]; exact I.phi_nonneg
        · rw [ite_eq_right h1, Nat.cast_zero, mul_zero, zero_mul]; exact I.phi_nonneg⟩

/-- The 0–1 ILP objective coincides with `openCost`. -/
theorem ilpObjective_indicator [Fintype H] [DecidableEq H]
    (I : MetricHCPInstance B H) (Y : Finset H) :
    I.ilpObjective (fun h => if h ∈ Y then 1 else 0) = I.openCost Y := by
  simp [ilpObjective, openCost]

/-- Every SA 1 solution is also a valid MA 1 solution with the same open hub set and cost. -/
theorem sa1_implies_ma1 (I : MetricHCPInstance B H) {Y : Finset H} {a : B → H}
    (h : I.SA1CombFeasible Y a) : I.MA1CombFeasible Y :=
  fun p hp => ⟨a p.1, h.1 p.1, a p.2, h.1 p.2, h.2 p hp⟩

end MetricHCPInstance

/-! ### Abstract Variant 2 → Metric Variant 1 construction and strictness (`main.tex:426, 670`) -/

/-- Distance function `d ∈ {0, 1, 2}` induced on `B ⊕ H` by branch-to-hub adjacency `bhAdj` and
symmetric hub-to-hub adjacency `hhAdj` (Lemma 2 / `\label{lem4}`, `main.tex:426–434`). -/
@[expose] def variant2Dist {B H : Type*} [DecidableEq B] [DecidableEq H]
    (bhAdj : B → H → Bool) (hhAdj : H → H → Bool) : B ⊕ H → B ⊕ H → ℝ
  | Sum.inl b, Sum.inl b' => if b = b' then 0 else 2
  | Sum.inl b, Sum.inr h => if bhAdj b h then 1 else 2
  | Sum.inr h, Sum.inl b => if bhAdj b h then 1 else 2
  | Sum.inr h, Sum.inr h' => if h = h' then 0 else if hhAdj h h' then 1 else 2

/-- For any symmetric `hhAdj`, `variant2Dist` defines a genuine `MetricSpace` on `B ⊕ H`
(`main.tex:426`: "Since only edges of weight 1 and 2 exist, the triangle inequality holds and the
distances form a metric"). -/
@[expose, instance_reducible]
noncomputable def variant2MetricSpace {B H : Type*} [DecidableEq B] [DecidableEq H]
    (bhAdj : B → H → Bool) (hhAdj : H → H → Bool)
    (hsym : ∀ h h', hhAdj h h' = hhAdj h' h) : MetricSpace (B ⊕ H) where
  dist := variant2Dist bhAdj hhAdj
  dist_self x := by cases x <;> simp [variant2Dist]
  dist_comm x y := by
    rcases x with b | h <;> rcases y with b' | h' <;> simp only [variant2Dist]
    · by_cases heq : b = b' <;> simp [heq, eq_comm]
    · by_cases heq : h = h'
      · subst heq; simp
      · simp [heq, Ne.symm heq, hsym]
  dist_triangle x y z := by
    by_cases hxy : x = y
    · subst hxy; have h0 : variant2Dist bhAdj hhAdj x x = 0 := by cases x <;> simp [variant2Dist]
      linarith
    · by_cases hyz : y = z
      · subst hyz; have h0 : variant2Dist bhAdj hhAdj y y = 0 := by cases y <;> simp [variant2Dist]
        linarith
      · by_cases hxz : x = z
        · subst hxz
          have h1 : 0 ≤ variant2Dist bhAdj hhAdj x y := by
            cases x <;> cases y <;> dsimp [variant2Dist] <;> split_ifs <;> norm_num
          have h2 : 0 ≤ variant2Dist bhAdj hhAdj y x := by
            cases x <;> cases y <;> dsimp [variant2Dist] <;> split_ifs <;> norm_num
          have h0 : variant2Dist bhAdj hhAdj x x = 0 := by cases x <;> simp [variant2Dist]
          linarith
        · have hle2 : variant2Dist bhAdj hhAdj x z ≤ 2 := by
            cases x <;> cases z <;> dsimp [variant2Dist] <;> split_ifs <;> norm_num
          have hge1_xy : 1 ≤ variant2Dist bhAdj hhAdj x y := by
            cases x <;> cases y <;> dsimp [variant2Dist] at hxy ⊢
            · have hne : _ ≠ _ := fun h => hxy (congrArg Sum.inl h)
              simp [hne]
            · split_ifs <;> norm_num
            · split_ifs <;> norm_num
            · have hne : _ ≠ _ := fun h => hxy (congrArg Sum.inr h)
              simp [hne]; split_ifs <;> norm_num
          have hge1_yz : 1 ≤ variant2Dist bhAdj hhAdj y z := by
            cases y <;> cases z <;> dsimp [variant2Dist] at hyz ⊢
            · have hne : _ ≠ _ := fun h => hyz (congrArg Sum.inl h)
              simp [hne]
            · split_ifs <;> norm_num
            · split_ifs <;> norm_num
            · have hne : _ ≠ _ := fun h => hyz (congrArg Sum.inr h)
              simp [hne]; split_ifs <;> norm_num
          linarith
  eq_of_dist_eq_zero {x y} hxy := by
    cases x <;> cases y <;> simp only [variant2Dist] at hxy
    · split_ifs at hxy with h
      · exact congrArg Sum.inl h
      · norm_num at hxy
    · split_ifs at hxy <;> norm_num at hxy
    · split_ifs at hxy <;> norm_num at hxy
    · split_ifs at hxy with h
      · exact congrArg Sum.inr h
      · norm_num at hxy
      · norm_num at hxy

/-- The exact 4-case tour-length characterization for `α = 1/2`, `φ = 11/4` (`main.tex:661–666`):
a tour `(b, h, h', b')` has length `≤ 2.75` iff `(b, h)` and `(b', h')` are edges and either
`h = h'` or `(h, h')` is an edge. -/
theorem variant2Dist_tour_iff {B H : Type*} [DecidableEq B] [DecidableEq H]
    (bhAdj : B → H → Bool) (hhAdj : H → H → Bool) (b b' : B) (h h' : H) :
    variant2Dist bhAdj hhAdj (Sum.inl b) (Sum.inr h) +
      (1 / 2 : ℝ) * variant2Dist bhAdj hhAdj (Sum.inr h) (Sum.inr h') +
      variant2Dist bhAdj hhAdj (Sum.inr h') (Sum.inl b') ≤ 11 / 4 ↔
    bhAdj b h = true ∧ bhAdj b' h' = true ∧ (h = h' ∨ hhAdj h h' = true) := by
  simp only [variant2Dist]
  cases h1 : bhAdj b h <;> cases h2 : bhAdj b' h' <;>
    by_cases heq : h = h' <;> cases h3 : hhAdj h h' <;>
    simp [heq] <;> norm_num

/-- Strictness of Variant 2 ⊊ Variant 1 (`main.tex:670`): there exists a finite metric Variant 1
instance (3 branches and 2 hubs on the real line, `α = 1`, `φ = 5`) whose valid-tour relation
cannot be represented by any Variant 2 graph on the same branch and hub sets. -/
theorem exists_variant1_not_variant2 :
    ∃ (pos : Fin 3 ⊕ Fin 2 → ℝ),
      ¬ ∃ (bhAdj : Fin 3 → Fin 2 → Prop) (hhAdj : Fin 2 → Fin 2 → Prop),
        ∀ (b b' : Fin 3) (h h' : Fin 2),
          (|pos (Sum.inl b) - pos (Sum.inr h)| + |pos (Sum.inr h) - pos (Sum.inr h')| +
              |pos (Sum.inr h') - pos (Sum.inl b')| ≤ (5 : ℝ)) ↔
            (bhAdj b h ∧ bhAdj b' h' ∧ (h = h' ∨ hhAdj h h')) := by
  let pos : Fin 3 ⊕ Fin 2 → ℝ
    | Sum.inl 0 => 0
    | Sum.inl 1 => 6
    | Sum.inl 2 => 3
    | Sum.inr 0 => 2
    | Sum.inr 1 => 4
  refine ⟨pos, ?_⟩
  rintro ⟨bhAdj, hhAdj, hiff⟩
  have h_b0h0 : bhAdj 0 0 := ((hiff 0 0 0 0).mp (by norm_num [pos])).1
  have h_b1h1 : bhAdj 1 1 := ((hiff 1 1 1 1).mp (by norm_num [pos])).1
  have h_h0h1 : hhAdj 0 1 := by
    have h := ((hiff 2 2 0 1).mp (by norm_num [pos])).2.2
    rcases h with h01 | h01
    · exact absurd h01 (by decide)
    · exact h01
  have hvalid : |pos (Sum.inl 0) - pos (Sum.inr 0)| + |pos (Sum.inr 0) - pos (Sum.inr 1)| +
      |pos (Sum.inr 1) - pos (Sum.inl 1)| ≤ (5 : ℝ) :=
    (hiff 0 1 0 1).mpr ⟨h_b0h0, h_b1h1, Or.inr h_h0h1⟩
  norm_num [pos] at hvalid

end Papers.arxiv_2503_02566
