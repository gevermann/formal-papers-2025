module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Papers.arxiv_2512_08601.DDPAndKarpHeld
public import Papers.arxiv_2512_08601.UndiscountedMDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Translation of Finite Combinatorial Optimization Problems to Undiscounted MDPs

Formalization of Section 3.2 (and Appendix A.1 proofs for Section 3.2) of
Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`):

- Deterministic transition kernel `detTrans` (`rem:sdp_mdp`) and Assumptions 3–4
  (`HasBoundedObjectiveExtension`, `PreservesStateInfty`).
- Theorem `thm_tseng_conditions` (`thm:tseng_conditions`): exact layered partition
  `khLayeredStructure` proving `IsAbsorbingState` and `AllPoliciesProper`.
- Penalty-modified incremental reward `modifiedReward` (`eq:reward_modified`), optimal cost-to-go
  `coOptValue` (`eq:optimal_value_function_general`), Proposition `prop_VStar_co_problem`
  (`prop:V^*_co_problem`), Proposition `prop_VStar_functional_equations`
  (`prop:V^*_functional_equations`), and Corollary `coro_co_mdp_equiv` (`coro:co_mdp_equiv`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2512_08601

/-! ### 1. Deterministic Transitions and Assumptions 3 & 4 (§3.2) -/

section DetMDPAndAssumptions

/-- Deterministic transition PMF `p(s' | s, a) = δ_{s' = λ(s, a)}` induced by an SDP transition
map `λ : S → A → S` (`rem:sdp_mdp`, L448). -/
@[expose] noncomputable def detTrans {S A : Type*} (step : S → A → S) (s : S) (a : A) : PMF S :=
  PMF.pure (step s a)

theorem detTrans_apply_toReal_pos_iff {S A : Type*} (step : S → A → S) (s : S) (a : A)
    (s' : S) : 0 < (detTrans step s a s').toReal ↔ s' = step s a := by
  classical
  rw [detTrans, PMF.pure_apply]
  by_cases h : s' = step s a <;> simp [h]

theorem detBellmanActionVal_eq {S A : Type*} [Fintype S] (step : S → A → S) (r : S → A → ℝ)
    (V : S → ℝ) (s : S) (a : A) :
    bellmanActionVal (detTrans step) r 1 V s a = r s a + V (step s a) := by
  classical
  rw [bellmanActionVal_def, one_mul]
  simp only [detTrans, PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one,
    ENNReal.toReal_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (step s a) (fun _ _ hx ↦ by simp [hx])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp

theorem detUndiscBellman_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (step : S → A → S) (r : S → A → ℝ) (V : S → ℝ) (s : S) :
    undiscBellman (detTrans step) r V s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ r s a + V (step s a)) := by
  rw [undiscBellman_apply]
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun a ↦ ?_)
  have h := detBellmanActionVal_eq step r V s a
  rw [bellmanActionVal_def, one_mul] at h
  exact h

/-- **Assumption 3 (`assum:x_extension`, L463–466)**: every feasible word `x ∈ Π` extends to a
feasible word `x ++ u ∈ Π` of maximal length `d_Π` without lowering `g(·; c)`. -/
@[expose] def HasBoundedObjectiveExtension {C A : Type*} (P : DDP C A) (hfin : P.IsFinite) :
    Prop :=
  ∀ x ∈ P.feasible, ∃ u : List A,
    x ++ u ∈ P.feasible ∧ (x ++ u).length = P.depth hfin ∧ ∀ c : C, P.obj x c ≤ P.obj (x ++ u) c

/-- **Assumption 4 (`assum:s_infinity`, L468–471)**: `r` does not refine `P.stateInfty`, so all
dead-end strings lie in a single equivalence class `s_∞`. -/
@[expose] def PreservesStateInfty {C A : Type*} (P : DDP C A) (r : List A → List A → Prop) : Prop :=
  ∀ x ∈ P.stateInfty, ∀ y ∈ P.stateInfty, r x y

theorem preservesStateInfty_iff_class {C A : Type*} {P : DDP C A} {r : List A → List A → Prop}
    (href : RelRefines r P.simPi) :
    PreservesStateInfty P r ↔ ∀ x ∈ P.stateInfty, ∀ y : List A, r x y ↔ y ∈ P.stateInfty :=
  ⟨fun h x hx y ↦ ⟨fun hxy ↦ (P.simPi_mem_stateInfty_iff (href x y hxy)).mp hx,
      fun hy ↦ h x hx y hy⟩,
    fun h x hx y hy ↦ (h x hx y).mpr hy⟩

end DetMDPAndAssumptions

/-! ### 2. Theorem `thm:tseng_conditions` and Layered Structure of `khSDP` -/

section TsengConditions

variable {C A : Type*} (P : DDP C A) (r : List A → List A → Prop)

private lemma quot_mk_eq_of_mem_stateInfty {r : List A → List A → Prop}
    (hs_inf : PreservesStateInfty P r) {x y : List A}
    (hx : x ∈ P.stateInfty) (hy : y ∈ P.stateInfty) :
    Quot.mk r x = Quot.mk r y :=
  Quot.sound (hs_inf x hx y hy)

/-- Distinguished absorbing state `s_∞ : Quot r` of the Karp–Held quotient MDP when `A` is
nonempty and `P` is finite. -/
@[expose] noncomputable def khStateInfty [Nonempty A] (hfin : P.IsFinite) : Quot r :=
  Quot.mk r (List.replicate (P.depth hfin + 1) (Classical.arbitrary A))

theorem khStateInfty_eq_mk [Nonempty A] (hfin : P.IsFinite) (hs_inf : PreservesStateInfty P r)
    {x : List A} (hx : x ∈ P.stateInfty) :
    khStateInfty P r hfin = Quot.mk r x := by
  refine quot_mk_eq_of_mem_stateInfty P hs_inf ?_ hx
  exact P.mem_stateInfty_of_depth_lt hfin (by simp)

theorem eq_khStateInfty_iff [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (x : List A) :
    Quot.mk r x = khStateInfty P r hfin ↔ x ∈ P.stateInfty := by
  constructor
  · intro hq
    have hq' : Quot.mk r x =
        Quot.mk r (List.replicate (P.depth hfin + 1) (Classical.arbitrary A)) := hq
    have hrel : r x (List.replicate (P.depth hfin + 1) (Classical.arbitrary A)) :=
      @Quotient.exact _ ⟨r, hKH.1.1.1⟩ _ _ hq'
    have hsim : P.simPi x (List.replicate (P.depth hfin + 1) (Classical.arbitrary A)) :=
      hKH.1.2.2 _ _ hrel
    exact (P.simPi_mem_stateInfty_iff hsim).mpr (P.mem_stateInfty_of_depth_lt hfin (by simp))
  · intro hx
    exact (khStateInfty_eq_mk P r hfin hs_inf hx).symm

private lemma max_ext_len_eq_depth_sub (hfin : P.IsFinite)
    (hext : HasBoundedObjectiveExtension P hfin) {x y : List A} (hsim : P.simPi x y)
    (hx : x ∉ P.stateInfty) : x.length = y.length := by
  have hy : y ∉ P.stateInfty := fun hy_inf ↦ hx ((P.simPi_mem_stateInfty_iff hsim).mpr hy_inf)
  have hex_x : ∃ u : List A, x ++ u ∈ P.feasible ∧ x.length + u.length = P.depth hfin := by
    simp only [DDP.mem_stateInfty_iff, not_not] at hx
    obtain ⟨w, hw⟩ := hx
    obtain ⟨u', hu', hlen, _⟩ := hext (x ++ w) hw
    refine ⟨w ++ u', ?_, ?_⟩
    · simpa [List.append_assoc] using hu'
    · simpa [List.length_append, Nat.add_assoc] using hlen
  have hex_y : ∃ u : List A, y ++ u ∈ P.feasible ∧ y.length + u.length = P.depth hfin := by
    simp only [DDP.mem_stateInfty_iff, not_not] at hy
    obtain ⟨w, hw⟩ := hy
    obtain ⟨u', hu', hlen, _⟩ := hext (y ++ w) hw
    refine ⟨w ++ u', ?_, ?_⟩
    · simpa [List.append_assoc] using hu'
    · simpa [List.length_append, Nat.add_assoc] using hlen
  obtain ⟨ux, hux_fea, hux_len⟩ := hex_x
  obtain ⟨uy, huy_fea, huy_len⟩ := hex_y
  have hyux : y ++ ux ∈ P.feasible := (P.simPi_iff_forall.mp hsim ux).mp hux_fea
  have hxuy : x ++ uy ∈ P.feasible := (P.simPi_iff_forall.mp hsim uy).mpr huy_fea
  have h1 := P.length_le_depth hfin hyux
  have h2 := P.length_le_depth hfin hxuy
  rw [List.length_append] at h1 h2
  omega

/-- Well-defined layer map `Quot r → Fin (d_Π + 2)` assigning `[x]` (`x ∉ s_∞`) to `x.length`
and `s_∞` to `d_Π + 1` (`eq:A_filtration`, L1480–1484). -/
@[expose] noncomputable def khLayer (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hext : HasBoundedObjectiveExtension P hfin) : Quot r → Fin (P.depth hfin + 2) :=
  Quot.lift
    (fun x ↦
      @dite (Fin (P.depth hfin + 2)) (x ∈ P.stateInfty) (Classical.propDecidable _)
        (fun _ ↦ Fin.last (P.depth hfin + 1))
        (fun hx ↦ ⟨x.length, by
          have hle : x.length ≤ P.depth hfin := by
            by_contra hlt
            exact hx (P.mem_stateInfty_of_depth_lt hfin (Nat.lt_of_not_ge hlt))
          omega⟩))
    (fun x y hxy ↦ by
      have hsim : P.simPi x y := hKH.1.2.2 x y hxy
      by_cases hx : x ∈ P.stateInfty
      · have hy : y ∈ P.stateInfty := (P.simPi_mem_stateInfty_iff hsim).mp hx
        simp only [dite_eq_left hx, dite_eq_left hy]
      · have hy : y ∉ P.stateInfty := fun hy ↦ hx ((P.simPi_mem_stateInfty_iff hsim).mpr hy)
        have hlen := max_ext_len_eq_depth_sub P hfin hext hsim hx
        simp only [dite_eq_right hx, dite_eq_right hy]
        exact Fin.ext hlen)

theorem khLayer_mk_of_mem_stateInfty (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hext : HasBoundedObjectiveExtension P hfin) {x : List A} (hx : x ∈ P.stateInfty) :
    khLayer P r hfin hKH hext (Quot.mk r x) = Fin.last (P.depth hfin + 1) := by
  change @dite (Fin (P.depth hfin + 2)) (x ∈ P.stateInfty) (Classical.propDecidable _) _ _ = _
  rw [dite_eq_left hx]

theorem khLayer_mk_of_not_mem_stateInfty (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hext : HasBoundedObjectiveExtension P hfin) {x : List A} (hx : x ∉ P.stateInfty) :
    (khLayer P r hfin hKH hext (Quot.mk r x) : ℕ) = x.length := by
  change (@dite (Fin (P.depth hfin + 2)) (x ∈ P.stateInfty) (Classical.propDecidable _) _ _ : ℕ) =
    _
  rw [dite_eq_right hx]

/-- Canonical `LayeredStructure` of the Karp–Held quotient MDP (`eq:A_filtration`, L1480–1484). -/
@[expose] noncomputable def khLayeredStructure [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hext : HasBoundedObjectiveExtension P hfin)
    (hs_inf : PreservesStateInfty P r) :
    LayeredStructure (detTrans (khSDP P r hKH).step) (khStateInfty P r hfin) (P.depth hfin) where
  layer := khLayer P r hfin hKH hext
  layer_eq_last_iff s := by
    refine Quot.inductionOn s fun x ↦ ?_
    rw [eq_khStateInfty_iff P r hfin hKH hs_inf x]
    by_cases hx : x ∈ P.stateInfty
    · simp [khLayer_mk_of_mem_stateInfty P r hfin hKH hext hx, hx]
    · simp only [hx, iff_false]
      intro heq
      have hv : (khLayer P r hfin hKH hext (Quot.mk r x) : ℕ) = P.depth hfin + 1 := by
        rw [heq]; simp
      rw [khLayer_mk_of_not_mem_stateInfty P r hfin hKH hext hx] at hv
      have hle : x.length ≤ P.depth hfin := by
        by_contra hlt
        exact hx (P.mem_stateInfty_of_depth_lt hfin (Nat.lt_of_not_ge hlt))
      omega
  step_strict_layer s a s' hs hpos := by
    rw [detTrans_apply_toReal_pos_iff] at hpos
    subst hpos
    revert hs
    refine Quot.inductionOn s fun x hs ↦ ?_
    have hnx : x ∉ P.stateInfty := fun hx ↦
      hs ((eq_khStateInfty_iff P r hfin hKH hs_inf x).mpr hx)
    rw [khSDP_step_mk, Fin.lt_def, khLayer_mk_of_not_mem_stateInfty P r hfin hKH hext hnx]
    by_cases hxa : x ++ [a] ∈ P.stateInfty
    · rw [khLayer_mk_of_mem_stateInfty P r hfin hKH hext hxa, Fin.val_last]
      have hle : x.length ≤ P.depth hfin := by
        by_contra hlt
        exact hnx (P.mem_stateInfty_of_depth_lt hfin (Nat.lt_of_not_ge hlt))
      omega
    · rw [khLayer_mk_of_not_mem_stateInfty P r hfin hKH hext hxa, List.length_append,
        List.length_singleton]
      omega

/-- Exact-layer transition property (`L823`, `L1690`): any deterministic transition from
`s ≠ s_∞` lands either at `layer s + 1` or at `s_∞`. -/
theorem khStep_layer_eq_succ_or_stateInfty [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hext : HasBoundedObjectiveExtension P hfin)
    (hs_inf : PreservesStateInfty P r) {s : Quot r} (hs : s ≠ khStateInfty P r hfin) (a : A) :
    ((khLayer P r hfin hKH hext ((khSDP P r hKH).step s a) : ℕ) =
        (khLayer P r hfin hKH hext s : ℕ) + 1) ∨
      (khSDP P r hKH).step s a = khStateInfty P r hfin := by
  revert hs
  refine Quot.inductionOn s fun x hs ↦ ?_
  have hnx : x ∉ P.stateInfty := fun hx ↦
    hs ((eq_khStateInfty_iff P r hfin hKH hs_inf x).mpr hx)
  rw [khSDP_step_mk]
  by_cases hxa : x ++ [a] ∈ P.stateInfty
  · exact Or.inr ((eq_khStateInfty_iff P r hfin hKH hs_inf _).mpr hxa)
  · left
    rw [khLayer_mk_of_not_mem_stateInfty P r hfin hKH hext hxa,
      khLayer_mk_of_not_mem_stateInfty P r hfin hKH hext hnx,
      List.length_append, List.length_singleton]

theorem khIncrReward_isAbsorbingState [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (c : C) :
    IsAbsorbingState (detTrans (khSDP P r hKH).step)
      (fun s a ↦ khIncrReward P r hKH s a c) (khStateInfty P r hfin) := by
  intro a
  set x_inf := List.replicate (P.depth hfin + 1) (Classical.arbitrary A)
  have hx_inf : x_inf ∈ P.stateInfty := P.mem_stateInfty_of_depth_lt hfin (by simp [x_inf])
  have hxa : x_inf ++ [a] ∈ P.stateInfty := P.append_mem_stateInfty hx_inf [a]
  refine ⟨?_, ?_⟩
  · change PMF.pure ((khSDP P r hKH).step (Quot.mk r x_inf) a) = PMF.pure (Quot.mk r x_inf)
    rw [khSDP_step_mk, quot_mk_eq_of_mem_stateInfty P hs_inf hxa hx_inf]
  · exact khIncrReward_eq_zero_of_mem_stateInfty P r hKH a hxa c

/-- **Theorem `thm:tseng_conditions` (L474–477, Appendix A.1 L1466–1489)**:
Under Assumptions 3 (`HasBoundedObjectiveExtension`) and 4 (`PreservesStateInfty`), the
Karp–Held quotient SDP satisfies Assumptions 1 (`IsAbsorbingState`) and 2 (`AllPoliciesProper`)
as a deterministic undiscounted MDP (`Remark rem:sdp_mdp`). -/
theorem thm_tseng_conditions [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hext : HasBoundedObjectiveExtension P hfin) (hs_inf : PreservesStateInfty P r) (c : C) :
    IsAbsorbingState (detTrans (khSDP P r hKH).step)
        (fun s a ↦ khIncrReward P r hKH s a c) (khStateInfty P r hfin) ∧
      @AllPoliciesProper (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1)
        (Classical.decEq _) (detTrans (khSDP P r hKH).step) (khStateInfty P r hfin) := by
  have habs := khIncrReward_isAbsorbingState P r hfin hKH hs_inf c
  have hprop := @allPoliciesProper_of_layeredStructure (Quot r) A
    (@Fintype.ofFinite _ hKH.1.2.1) (Classical.decEq _)
    (detTrans (khSDP P r hKH).step) (fun s a ↦ khIncrReward P r hKH s a c)
    (khStateInfty P r hfin) (P.depth hfin) habs (khLayeredStructure P r hfin hKH hext hs_inf)
  exact ⟨habs, hprop⟩

end TsengConditions

/-! ### 3. Modified Reward, Optimal Value Function `V*`, DP Equations & Equivalence (§3.2) -/

section COToMDPEquivalence

variable {C A : Type*} (P : DDP C A) (r : List A → List A → Prop)

/-- Penalty-modified immediate reward `r(s, a; c)` (`eq:reward_modified`, L482–489): equals `-M`
when transitioning into `s_∞` from `s ∉ F ⊔ {s_∞}`, and `ι(s, a; c)` otherwise. -/
@[expose] noncomputable def modifiedReward [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (M : ℝ) (s : Quot r) (a : A) (c : C) : ℝ :=
  @ite ℝ (s ∉ (khSDP P r hKH).final ∧ s ≠ khStateInfty P r hfin ∧
      (khSDP P r hKH).step s a = khStateInfty P r hfin)
    (Classical.propDecidable _) (-M) (khIncrReward P r hKH s a c)

/-- Penalty-modified Karp–Held SDP with `rewardStep ξ s a c = ξ + modifiedReward ... M s a c`. -/
@[expose] noncomputable def modifiedKHSDP [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (M : ℝ) : SDP C A (Quot r) where
  fintypeA := P.fintypeA
  fintypeS := @Fintype.ofFinite _ hKH.1.2.1
  s0 := (khSDP P r hKH).s0
  final := (khSDP P r hKH).final
  step := (khSDP P r hKH).step
  rewardStep ξ s a c := ξ + modifiedReward P r hfin hKH M s a c

theorem modifiedKHSDP_isAdditive [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (M : ℝ) :
    (modifiedKHSDP P r hfin hKH M).IsAdditive (modifiedReward P r hfin hKH M) :=
  fun _ _ _ _ ↦ rfl

theorem modifiedReward_isAbsorbingState [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (M : ℝ) (c : C) :
    IsAbsorbingState (detTrans (khSDP P r hKH).step)
      (fun s a ↦ modifiedReward P r hfin hKH M s a c) (khStateInfty P r hfin) := by
  have habs := khIncrReward_isAbsorbingState P r hfin hKH hs_inf c
  intro a
  refine ⟨(habs a).1, ?_⟩
  have hcond : ¬ (khStateInfty P r hfin ∉ (khSDP P r hKH).final ∧
      khStateInfty P r hfin ≠ khStateInfty P r hfin ∧
      (khSDP P r hKH).step (khStateInfty P r hfin) a = khStateInfty P r hfin) := by
    intro h; exact h.2.1 rfl
  simp only [modifiedReward, ite_eq_right hcond]
  exact (habs a).2

theorem modifiedReward_eq_khIncrReward_of_step_ne [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (M : ℝ) {s : Quot r} {a : A}
    (hstep : (khSDP P r hKH).step s a ≠ khStateInfty P r hfin) (c : C) :
    modifiedReward P r hfin hKH M s a c = khIncrReward P r hKH s a c := by
  have hcond : ¬ (s ∉ (khSDP P r hKH).final ∧ s ≠ khStateInfty P r hfin ∧
      (khSDP P r hKH).step s a = khStateInfty P r hfin) := fun h ↦ hstep h.2.2
  simp only [modifiedReward, ite_eq_right hcond]

theorem modifiedReward_eq_khIncrReward_of_final [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (M : ℝ) {s : Quot r} (hs : s ∈ (khSDP P r hKH).final)
    (a : A) (c : C) :
    modifiedReward P r hfin hKH M s a c = khIncrReward P r hKH s a c := by
  have hcond : ¬ (s ∉ (khSDP P r hKH).final ∧ s ≠ khStateInfty P r hfin ∧
      (khSDP P r hKH).step s a = khStateInfty P r hfin) := fun h ↦ h.1 hs
  simp only [modifiedReward, ite_eq_right hcond]

theorem modifiedReward_of_not_final_hit [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (M : ℝ) {s : Quot r} (hsf : s ∉ (khSDP P r hKH).final)
    (hne : s ≠ khStateInfty P r hfin) {a : A}
    (hstep : (khSDP P r hKH).step s a = khStateInfty P r hfin) (c : C) :
    modifiedReward P r hfin hKH M s a c = -M := by
  rw [modifiedReward]
  split_ifs with h
  · rfl
  · exact absurd ⟨hsf, hne, hstep⟩ h

private theorem modifiedReward_absorbing_step_zero [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r) (M : ℝ) (a : A) (c : C) :
    modifiedReward P r hfin hKH M (khStateInfty P r hfin) a c = 0 :=
  (modifiedReward_isAbsorbingState P r hfin hKH hs_inf M c a).2

private theorem khSDP_step_absorbing [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r) (a : A) :
    (khSDP P r hKH).step (khStateInfty P r hfin) a = khStateInfty P r hfin := by
  set x_inf := List.replicate (P.depth hfin + 1) (Classical.arbitrary A)
  have hx : x_inf ∈ P.stateInfty := P.mem_stateInfty_of_depth_lt hfin (by simp [x_inf])
  have hxa : x_inf ++ [a] ∈ P.stateInfty := P.append_mem_stateInfty hx [a]
  change (khSDP P r hKH).step (Quot.mk r x_inf) a = Quot.mk r x_inf
  rw [khSDP_step_mk]
  exact quot_mk_eq_of_mem_stateInfty P hs_inf hxa hx

private theorem khSDP_transStar_absorbing [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r) (x : List A) :
    (khSDP P r hKH).transStar (khStateInfty P r hfin) x = khStateInfty P r hfin := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [SDP.transStar_cons, khSDP_step_absorbing P r hfin hKH hs_inf a, ih]

private theorem modifiedRewardStar_absorbing [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r) (M : ℝ) (ξ : ℝ)
    (x : List A) (c : C) :
    (modifiedKHSDP P r hfin hKH M).rewardStar ξ (khStateInfty P r hfin) x c = ξ := by
  induction x generalizing ξ with
  | nil => simp
  | cons a x ih =>
    rw [SDP.rewardStar_cons]
    change (modifiedKHSDP P r hfin hKH M).rewardStar
      (ξ + modifiedReward P r hfin hKH M (khStateInfty P r hfin) a c)
      ((khSDP P r hKH).step (khStateInfty P r hfin) a) x c = ξ
    rw [khSDP_step_absorbing P r hfin hKH hs_inf a,
      modifiedReward_absorbing_step_zero P r hfin hKH hs_inf M a c, add_zero, ih]

private theorem khExtension_eq_obj_of_mem {P : DDP C A} {r : List A → List A → Prop}
    (hKH : IsKHCompatible P r) (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0)
    {x : List A} (hx : x ∈ P.feasible) (c : C) :
    khExtension P r hKH x c = P.obj x c := by
  rw [← khSDP_rewardStar_s0 P r hKH h_nil x c, ← (khSDP_represents P r hKH h_nil).2 x hx c]

private theorem transStar_ne_of_append_ne [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r) (s : Quot r)
    (p₁ p₂ : List A) (hne : (khSDP P r hKH).transStar s (p₁ ++ p₂) ≠ khStateInfty P r hfin) :
    (khSDP P r hKH).transStar s p₁ ≠ khStateInfty P r hfin := by
  intro hhit
  apply hne
  rw [SDP.transStar_append, hhit, khSDP_transStar_absorbing P r hfin hKH hs_inf]

private theorem modifiedRewardStar_eq_khRewardStar_of_ne [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r) (M : ℝ) (s : Quot r)
    (p : List A) (hne : (khSDP P r hKH).transStar s p ≠ khStateInfty P r hfin) (c : C) :
    (modifiedKHSDP P r hfin hKH M).rewardStar 0 s p c = (khSDP P r hKH).rewardStar 0 s p c := by
  induction p generalizing s with
  | nil => simp
  | cons b p ih =>
    have hs_ne : s ≠ khStateInfty P r hfin := by
      intro hs
      apply hne
      rw [hs, SDP.transStar_cons, khSDP_step_absorbing P r hfin hKH hs_inf b,
        khSDP_transStar_absorbing P r hfin hKH hs_inf]
    have hsb_ne : (khSDP P r hKH).step s b ≠ khStateInfty P r hfin := by
      have h1 := transStar_ne_of_append_ne P r hfin hKH hs_inf s [b] p (by simpa using hne)
      simpa using h1
    rw [(modifiedKHSDP P r hfin hKH M).lem_recursive_additivity
        (modifiedKHSDP_isAdditive P r hfin hKH M),
      (khSDP P r hKH).lem_recursive_additivity (khSDP_isAdditive P r hKH)]
    change 0 + modifiedReward P r hfin hKH M s b c +
        (modifiedKHSDP P r hfin hKH M).rewardStar 0 ((khSDP P r hKH).step s b) p c =
      0 + khIncrReward P r hKH s b c + (khSDP P r hKH).rewardStar 0 ((khSDP P r hKH).step s b) p c
    rw [modifiedReward_eq_khIncrReward_of_step_ne P r hfin hKH M hsb_ne c,
      ih ((khSDP P r hKH).step s b) (by simpa [SDP.transStar_cons] using hne)]

private theorem first_hit_decomposition [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r)
    (hext : HasBoundedObjectiveExtension P hfin) (s : Quot r) (hne_s : s ≠ khStateInfty P r hfin)
    (x : List A) (hreach : (khSDP P r hKH).transStar s x = khStateInfty P r hfin) :
    ∃ (p : List A) (a_hit : A) (suff : List A), x = p ++ [a_hit] ++ suff ∧
      (khSDP P r hKH).transStar s p ≠ khStateInfty P r hfin ∧
      (khSDP P r hKH).step ((khSDP P r hKH).transStar s p) a_hit = khStateInfty P r hfin ∧
      p.length ≤ P.depth hfin := by
  induction x generalizing s with
  | nil =>
    simp only [SDP.transStar_nil] at hreach
    exact False.elim (hne_s hreach)
  | cons a x ih =>
    by_cases hsa : (khSDP P r hKH).step s a = khStateInfty P r hfin
    · exact ⟨[], a, x, by simp, by simpa using hne_s, by simpa using hsa, Nat.zero_le _⟩
    · have hreach' : (khSDP P r hKH).transStar ((khSDP P r hKH).step s a) x =
          khStateInfty P r hfin := by
        simpa [SDP.transStar_cons] using hreach
      obtain ⟨p, a_hit, suff, hxeq, hp_ne, hhit, _⟩ :=
        ih ((khSDP P r hKH).step s a) hsa hreach'
      have hap_ne : (khSDP P r hKH).transStar s (a :: p) ≠ khStateInfty P r hfin := by
        simpa [SDP.transStar_cons] using hp_ne
      have hap_len : (a :: p).length ≤ P.depth hfin := by
        -- bound length via layer monotonicity on `Quot r`
        let hL := khLayeredStructure P r hfin hKH hext hs_inf
        have hlayer_mono : ∀ {u : Quot r} {w : List A},
            (khSDP P r hKH).transStar u w ≠ khStateInfty P r hfin →
            (hL.layer u : ℕ) + w.length ≤ (hL.layer ((khSDP P r hKH).transStar u w) : ℕ) := by
          intro u w hw
          induction w generalizing u with
          | nil => simp
          | cons b w ihw =>
            have hu_ne : u ≠ khStateInfty P r hfin :=
              transStar_ne_of_append_ne P r hfin hKH hs_inf u [] (b :: w) (by simpa using hw)
            have hstep_ne : (khSDP P r hKH).step u b ≠ khStateInfty P r hfin :=
              transStar_ne_of_append_ne P r hfin hKH hs_inf u [b] w (by simpa using hw)
            have hstep_layer := khStep_layer_eq_succ_or_stateInfty P r hfin hKH hext hs_inf hu_ne b
            have hlt : (hL.layer ((khSDP P r hKH).step u b) : ℕ) = (hL.layer u : ℕ) + 1 := by
              rcases hstep_layer with h1 | h2
              · exact h1
              · exact False.elim (hstep_ne h2)
            have ihw' := ihw (u := (khSDP P r hKH).step u b)
              (by simpa [SDP.transStar_cons] using hw)
            rw [SDP.transStar_cons, List.length_cons]
            omega
        have hm := hlayer_mono hap_ne
        have hlast : (hL.layer ((khSDP P r hKH).transStar s (a :: p)) : ℕ) ≤ P.depth hfin := by
          have hne_last : hL.layer ((khSDP P r hKH).transStar s (a :: p)) ≠
              Fin.last (P.depth hfin + 1) := by
            intro heq
            exact hap_ne ((hL.layer_eq_last_iff _).mp heq)
          have hlt := lt_of_le_of_ne (Fin.le_last _) hne_last
          rw [Fin.lt_def, Fin.val_last] at hlt
          omega
        omega
      refine ⟨a :: p, a_hit, suff, ?_, hap_ne, by simpa [SDP.transStar_cons] using hhit, hap_len⟩
      rw [hxeq]; simp [List.cons_append]

private noncomputable def wordsUpTo {A : Type*} [DecidableEq A] (fA : Fintype A) :
    ℕ → Finset (List A)
  | 0 => {[]}
  | n + 1 =>
    insert [] ((@Finset.univ A fA).biUnion fun a ↦ (wordsUpTo fA n).image (a :: ·))

private theorem mem_wordsUpTo {A : Type*} [DecidableEq A] (fA : Fintype A) (n : ℕ)
    (x : List A) :
    x ∈ wordsUpTo fA n ↔ x.length ≤ n := by
  induction n generalizing x with
  | zero => simp [wordsUpTo, List.length_eq_zero_iff]
  | succ n ih =>
    cases x with
    | nil => simp [wordsUpTo]
    | cons a xs =>
      simp only [wordsUpTo, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image,
        List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff, false_or, reduceCtorEq]
      constructor
      · rintro ⟨b, _, y, hy, _, rfl⟩
        exact (ih y).mp hy
      · intro hlen
        exact ⟨a, @Finset.mem_univ A fA a, xs, (ih xs).mpr hlen, rfl, rfl⟩

private noncomputable def boundedAbsorbingWords [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (s : Quot r) : Finset (List A) := by
  classical
  exact (@wordsUpTo A (Classical.decEq A) P.fintypeA (P.depth hfin + 1)).filter
    fun x ↦ (khSDP P r hKH).transStar s x = khStateInfty P r hfin

private theorem mem_boundedAbsorbingWords [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (s : Quot r) (x : List A) :
    x ∈ boundedAbsorbingWords P r hfin hKH s ↔
      x.length ≤ P.depth hfin + 1 ∧ (khSDP P r hKH).transStar s x = khStateInfty P r hfin := by
  classical
  simp only [boundedAbsorbingWords, Finset.mem_filter, @mem_wordsUpTo A (Classical.decEq A)]

private theorem boundedAbsorbingWords_nonempty [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r) (s : Quot r) :
    (boundedAbsorbingWords P r hfin hKH s).Nonempty := by
  refine ⟨List.replicate (P.depth hfin + 1) (Classical.arbitrary A), ?_⟩
  rw [mem_boundedAbsorbingWords]
  refine ⟨by simp, ?_⟩
  refine Quot.inductionOn s fun y ↦ ?_
  rw [khSDP_transStar, eq_khStateInfty_iff P r hfin hKH hs_inf]
  refine P.mem_stateInfty_of_depth_lt hfin ?_
  simp only [List.length_append, List.length_replicate]
  omega

/-- Optimal cost-to-go value function `V*(s; c) = max_{x : λ*(s, x) = s_∞} h(0, s, x; c)` for the
penalty-modified CO MDP (`eq:optimal_value_function_general`, L494). -/
@[expose] noncomputable def coOptValue [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (M : ℝ) (s : Quot r) (c : C) : ℝ :=
  sSup {v : ℝ | ∃ x : List A,
    (khSDP P r hKH).transStar s x = khStateInfty P r hfin ∧
      v = (modifiedKHSDP P r hfin hKH M).rewardStar 0 s x c}

private theorem absorbingRewardSet_eq_bounded [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r)
    (hext : HasBoundedObjectiveExtension P hfin) (M : ℝ) (s : Quot r) (c : C) :
    {v : ℝ | ∃ x : List A,
        (khSDP P r hKH).transStar s x = khStateInfty P r hfin ∧
          v = (modifiedKHSDP P r hfin hKH M).rewardStar 0 s x c} =
      ((boundedAbsorbingWords P r hfin hKH s).image
        (fun x ↦ (modifiedKHSDP P r hfin hKH M).rewardStar 0 s x c) : Set ℝ) := by
  ext v
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_boundedAbsorbingWords,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hreach, rfl⟩
    by_cases hs : s = khStateInfty P r hfin
    · refine ⟨[], ⟨Nat.zero_le _, ?_⟩, ?_⟩
      · simp [hs]
      · rw [hs]
        simp [modifiedRewardStar_absorbing P r hfin hKH hs_inf M]
    · obtain ⟨p, a_hit, suff, hxeq, hp_ne, hhit, hlen⟩ :=
        first_hit_decomposition P r hfin hKH hs_inf hext s hs x hreach
      refine ⟨p ++ [a_hit], ⟨by simp; omega, ?_⟩, ?_⟩
      · rw [SDP.transStar_append, SDP.transStar_singleton, hhit]
      · have hmod_add := modifiedKHSDP_isAdditive P r hfin hKH M
        have hstep_hit : (khSDP P r hKH).transStar s (p ++ [a_hit]) =
            khStateInfty P r hfin := by
          rw [SDP.transStar_append, SDP.transStar_singleton, hhit]
        have htr_eq : (modifiedKHSDP P r hfin hKH M).transStar s (p ++ [a_hit]) =
            (khSDP P r hKH).transStar s (p ++ [a_hit]) := rfl
        have htail : (modifiedKHSDP P r hfin hKH M).rewardStar 0 s x c =
            (modifiedKHSDP P r hfin hKH M).rewardStar 0 s (p ++ [a_hit]) c := by
          rw [hxeq, (modifiedKHSDP P r hfin hKH M).rewardStar_append hmod_add, htr_eq, hstep_hit,
            modifiedRewardStar_absorbing P r hfin hKH hs_inf M, add_zero]
        exact htail.symm
  · rintro ⟨x, ⟨_, hreach⟩, rfl⟩
    exact ⟨x, hreach, rfl⟩

private theorem coOptValue_eq_sup' [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
    (M : ℝ) (s : Quot r) (c : C) :
    coOptValue P r hfin hKH M s c =
      (boundedAbsorbingWords P r hfin hKH s).sup'
        (boundedAbsorbingWords_nonempty P r hfin hKH hs_inf s)
        (fun x ↦ (modifiedKHSDP P r hfin hKH M).rewardStar 0 s x c) := by
  rw [coOptValue, absorbingRewardSet_eq_bounded P r hfin hKH hs_inf hext M s c]
  have hne : ((boundedAbsorbingWords P r hfin hKH s).image
      (fun x ↦ (modifiedKHSDP P r hfin hKH M).rewardStar 0 s x c)).Nonempty :=
    (boundedAbsorbingWords_nonempty P r hfin hKH hs_inf s).image _
  rw [Finset.coe_image]
  have hcs : sSup (((boundedAbsorbingWords P r hfin hKH s).image
      (fun x ↦ (modifiedKHSDP P r hfin hKH M).rewardStar 0 s x c) : Finset ℝ) : Set ℝ) =
      ((boundedAbsorbingWords P r hfin hKH s).image
        (fun x ↦ (modifiedKHSDP P r hfin hKH M).rewardStar 0 s x c)).max' hne :=
    IsGreatest.csSup_eq ⟨Finset.max'_mem _ hne, fun _ hy ↦ Finset.le_max' _ _ hy⟩
  simp only [Finset.coe_image] at hcs
  rw [hcs, Finset.max'_eq_sup', Finset.sup'_image]
  rfl

theorem rewardStar_le_coOptValue [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
    (M : ℝ) (s : Quot r) {x : List A}
    (hreach : (khSDP P r hKH).transStar s x = khStateInfty P r hfin) (c : C) :
    (modifiedKHSDP P r hfin hKH M).rewardStar 0 s x c ≤ coOptValue P r hfin hKH M s c := by
  rw [coOptValue]
  refine le_csSup ?_ ⟨x, hreach, rfl⟩
  rw [absorbingRewardSet_eq_bounded P r hfin hKH hs_inf hext M s c]
  exact Finset.bddAbove _

theorem exists_attaining_coOptValue [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
    (M : ℝ) (s : Quot r) (c : C) :
    ∃ x : List A, (khSDP P r hKH).transStar s x = khStateInfty P r hfin ∧
      (modifiedKHSDP P r hfin hKH M).rewardStar 0 s x c = coOptValue P r hfin hKH M s c := by
  rw [coOptValue_eq_sup' P r hfin hKH hs_inf hext M s c]
  obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup'
    (boundedAbsorbingWords_nonempty P r hfin hKH hs_inf s)
    (fun w ↦ (modifiedKHSDP P r hfin hKH M).rewardStar 0 s w c)
  exact ⟨x, ((mem_boundedAbsorbingWords P r hfin hKH s x).mp hx).2, hmax.symm⟩

theorem coOptValue_stateInfty [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
    (M : ℝ) (c : C) :
    coOptValue P r hfin hKH M (khStateInfty P r hfin) c = 0 := by
  apply le_antisymm
  · obtain ⟨x, _, hxeq⟩ :=
      exists_attaining_coOptValue P r hfin hKH hs_inf hext M (khStateInfty P r hfin) c
    rw [← hxeq, modifiedRewardStar_absorbing P r hfin hKH hs_inf M]
  · have h := rewardStar_le_coOptValue P r hfin hKH hs_inf hext M (khStateInfty P r hfin) (x := [])
      rfl c
    simpa using h

/-- **Proposition `prop:V^*_functional_equations` (L515–525, App. A.1 L1553–1575)**:
`V*(s_∞; c) = 0`, and for `s ≠ s_∞`, `V*(s; c) = max_{a ∈ A} {r(s, a; c) + V*(λ(s, a); c)}`. -/
theorem prop_VStar_functional_equations [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r)
    (hext : HasBoundedObjectiveExtension P hfin) (M : ℝ) (c : C) (s : Quot r) :
    coOptValue P r hfin hKH M s c =
      @ite ℝ (s = khStateInfty P r hfin) (Classical.propDecidable _) 0
        ((@Finset.univ A P.fintypeA).sup' (@Finset.univ_nonempty A P.fintypeA _)
          (fun a ↦ modifiedReward P r hfin hKH M s a c +
            coOptValue P r hfin hKH M ((khSDP P r hKH).step s a) c)) := by
  by_cases hs : s = khStateInfty P r hfin
  · rw [ite_eq_left hs, hs, coOptValue_stateInfty P r hfin hKH hs_inf hext M c]
  · rw [ite_eq_right hs]
    apply le_antisymm
    · obtain ⟨x, hreach, hxeq⟩ := exists_attaining_coOptValue P r hfin hKH hs_inf hext M s c
      rw [← hxeq]
      cases x with
      | nil =>
        simp only [SDP.transStar_nil] at hreach
        exact False.elim (hs hreach)
      | cons a y =>
        rw [(modifiedKHSDP P r hfin hKH M).lem_recursive_additivity
          (modifiedKHSDP_isAdditive P r hfin hKH M), zero_add]
        have hy : (khSDP P r hKH).transStar ((khSDP P r hKH).step s a) y =
            khStateInfty P r hfin := by
          simpa [SDP.transStar_cons] using hreach
        have hle1 : (modifiedKHSDP P r hfin hKH M).rewardStar 0 ((khSDP P r hKH).step s a) y c ≤
            coOptValue P r hfin hKH M ((khSDP P r hKH).step s a) c :=
          rewardStar_le_coOptValue P r hfin hKH hs_inf hext M ((khSDP P r hKH).step s a) hy c
        have hle2 : modifiedReward P r hfin hKH M s a c +
              (modifiedKHSDP P r hfin hKH M).rewardStar 0 ((khSDP P r hKH).step s a) y c ≤
            modifiedReward P r hfin hKH M s a c +
              coOptValue P r hfin hKH M ((khSDP P r hKH).step s a) c :=
          add_le_add_right hle1 _
        exact hle2.trans (Finset.le_sup' (f := fun b ↦ modifiedReward P r hfin hKH M s b c +
          coOptValue P r hfin hKH M ((khSDP P r hKH).step s b) c) (@Finset.mem_univ A P.fintypeA a))
    · refine Finset.sup'_le (@Finset.univ_nonempty A P.fintypeA _) _ fun a _ ↦ ?_
      obtain ⟨y, hy_reach, hy_eq⟩ :=
        exists_attaining_coOptValue P r hfin hKH hs_inf hext M ((khSDP P r hKH).step s a) c
      rw [← hy_eq]
      have hjoin : (modifiedKHSDP P r hfin hKH M).rewardStar 0 s (a :: y) c =
          modifiedReward P r hfin hKH M s a c +
            (modifiedKHSDP P r hfin hKH M).rewardStar 0 ((khSDP P r hKH).step s a) y c := by
        rw [(modifiedKHSDP P r hfin hKH M).lem_recursive_additivity
          (modifiedKHSDP_isAdditive P r hfin hKH M), zero_add]
        rfl
      rw [← hjoin]
      exact rewardStar_le_coOptValue P r hfin hKH hs_inf hext M s
        (by simpa [SDP.transStar_cons] using hy_reach) c

/-- Fixed-point characterization of `coOptValue` under the undiscounted Bellman operator
`undiscBellman` (`eq:co_bellman`, L531–533). -/
theorem undiscBellman_coOptValue [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
    (M : ℝ) (c : C) :
    @undiscBellman (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA _
        (detTrans (khSDP P r hKH).step) (fun s a ↦ modifiedReward P r hfin hKH M s a c)
        (fun s ↦ coOptValue P r hfin hKH M s c) =
      (fun s ↦ coOptValue P r hfin hKH M s c) := by
  ext s
  rw [@detUndiscBellman_apply (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA _]
  have hfe := prop_VStar_functional_equations P r hfin hKH hs_inf hext M c s
  by_cases hs : s = khStateInfty P r hfin
  · rw [ite_eq_left hs] at hfe
    have hconst : ∀ a : A, modifiedReward P r hfin hKH M s a c +
        coOptValue P r hfin hKH M ((khSDP P r hKH).step s a) c = 0 := fun a ↦ by
      rw [hs, modifiedReward_absorbing_step_zero P r hfin hKH hs_inf M a c,
        khSDP_step_absorbing P r hfin hKH hs_inf a,
        coOptValue_stateInfty P r hfin hKH hs_inf hext M c, add_zero]
    simp_rw [hconst]
    rw [Finset.sup'_const (@Finset.univ_nonempty A P.fintypeA _) 0, hfe]
  · rw [ite_eq_right hs] at hfe
    exact hfe.symm

/-- **Corollary `coro:co_mdp_equiv` (L536–543)**:
`coOptValue` equals the unique Banach fixed point `undiscOptValue`, and undiscounted value iteration
`B^t V₀` converges to `coOptValue` in `‖·‖_{τ, ∞}` (and hence pointwise) for every `V₀ ∈ V_S^0`. -/
theorem coOptValue_eq_undiscOptValue [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
    (M : ℝ) (c : C) {τ_seq : Fin (P.depth hfin + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq)
    (hanti : StrictAnti τ_seq) :
    (fun s ↦ coOptValue P r hfin hKH M s c) =
      @undiscOptValue (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA _
        (detTrans (khSDP P r hKH).step) (fun s a ↦ modifiedReward P r hfin hKH M s a c)
        (khStateInfty P r hfin) (P.depth hfin)
        (modifiedReward_isAbsorbingState P r hfin hKH hs_inf M c)
        (khLayeredStructure P r hfin hKH hext hs_inf) τ_seq hτ hanti := by
  refine @undiscOptValue_unique (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA _
    (detTrans (khSDP P r hKH).step) (fun s a ↦ modifiedReward P r hfin hKH M s a c)
    (khStateInfty P r hfin) (P.depth hfin)
    (modifiedReward_isAbsorbingState P r hfin hKH hs_inf M c)
    (khLayeredStructure P r hfin hKH hext hs_inf) τ_seq hτ hanti _
    (coOptValue_stateInfty P r hfin hKH hs_inf hext M c)
    (undiscBellman_coOptValue P r hfin hKH hs_inf hext M c)

/-- **Corollary `coro:co_mdp_equiv` (part ii, L540–543)**:
Undiscounted value iteration `B^n V₀` converges to `coOptValue` in `‖·‖_{τ, ∞}` for every initial
`V₀` vanishing at `s_∞`. -/
theorem tendsto_vi_coOptValue [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
    (M : ℝ) (c : C) {τ_seq : Fin (P.depth hfin + 2) → ℝ} (hτ : IsValidWeightSeq τ_seq)
    (hanti : StrictAnti τ_seq) {V0 : Quot r → ℝ} (hV0 : V0 (khStateInfty P r hfin) = 0) :
    Tendsto (fun n : ℕ ↦ @tauNorm (Quot r) (@Fintype.ofFinite _ hKH.1.2.1)
        (tauFn (khLayer P r hfin hKH hext) τ_seq)
        ((@undiscBellman (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA _
          (detTrans (khSDP P r hKH).step) (fun s a ↦ modifiedReward P r hfin hKH M s a c))^[n] V0 -
          fun s ↦ coOptValue P r hfin hKH M s c))
      atTop (𝓝 0) := by
  rw [coOptValue_eq_undiscOptValue P r hfin hKH hs_inf hext M c hτ hanti]
  exact @tendsto_undiscVI (Quot r) A (@Fintype.ofFinite _ hKH.1.2.1) P.fintypeA _
    (detTrans (khSDP P r hKH).step) (fun s a ↦ modifiedReward P r hfin hKH M s a c)
    (khStateInfty P r hfin) (P.depth hfin)
    (modifiedReward_isAbsorbingState P r hfin hKH hs_inf M c)
    (khLayeredStructure P r hfin hKH hext hs_inf) τ_seq hτ hanti V0 hV0

private theorem modifiedRewardStar_s0_of_first_hit [Nonempty A] (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (hs_inf : PreservesStateInfty P r)
    (hext : HasBoundedObjectiveExtension P hfin)
    (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0)
    (M : ℝ) (c : C) (x : List A)
    (hreach : (khSDP P r hKH).transStar (khSDP P r hKH).s0 x = khStateInfty P r hfin) :
    ∃ p : List A, p ∉ P.stateInfty ∧
      (p ∈ P.feasible ∧ (modifiedKHSDP P r hfin hKH M).rewardStar 0 (khSDP P r hKH).s0 x c =
          P.obj p c ∨
        p ∉ P.feasible ∧ (modifiedKHSDP P r hfin hKH M).rewardStar 0 (khSDP P r hKH).s0 x c =
          khExtension P r hKH p c - M) := by
  have hs0_ne : (khSDP P r hKH).s0 ≠ khStateInfty P r hfin := by
    change Quot.mk r [] ≠ khStateInfty P r hfin
    rw [ne_eq, eq_khStateInfty_iff P r hfin hKH hs_inf]
    exact P.nil_not_mem_stateInfty
  obtain ⟨p, a_hit, suff, hxeq, hp_ne, hhit, _⟩ :=
    first_hit_decomposition P r hfin hKH hs_inf hext (khSDP P r hKH).s0 hs0_ne x hreach
  have hp_not_inf : p ∉ P.stateInfty := by
    intro hpinf
    apply hp_ne
    rw [khSDP_transStar_s0, eq_khStateInfty_iff P r hfin hKH hs_inf]
    exact hpinf
  have hp_hit_inf : p ++ [a_hit] ∈ P.stateInfty := by
    rw [← eq_khStateInfty_iff P r hfin hKH hs_inf, ← khSDP_step_mk, ← khSDP_transStar_s0]
    exact hhit
  have hmod_add := modifiedKHSDP_isAdditive P r hfin hKH M
  have hrew : (modifiedKHSDP P r hfin hKH M).rewardStar 0 (khSDP P r hKH).s0 x c =
      (khSDP P r hKH).rewardStar 0 (khSDP P r hKH).s0 p c +
        modifiedReward P r hfin hKH M ((khSDP P r hKH).transStar (khSDP P r hKH).s0 p) a_hit c := by
    rw [hxeq, (modifiedKHSDP P r hfin hKH M).rewardStar_append hmod_add,
      (modifiedKHSDP P r hfin hKH M).rewardStar_append hmod_add]
    have hstep_hit : (khSDP P r hKH).transStar (khSDP P r hKH).s0 (p ++ [a_hit]) =
        khStateInfty P r hfin := by
      rw [SDP.transStar_append, SDP.transStar_singleton, hhit]
    change (modifiedKHSDP P r hfin hKH M).rewardStar 0 (khSDP P r hKH).s0 p c +
        (modifiedKHSDP P r hfin hKH M).rewardStar 0
          ((khSDP P r hKH).transStar (khSDP P r hKH).s0 p) [a_hit] c +
        (modifiedKHSDP P r hfin hKH M).rewardStar 0
          ((khSDP P r hKH).transStar (khSDP P r hKH).s0 (p ++ [a_hit])) suff c = _
    rw [hstep_hit, modifiedRewardStar_absorbing P r hfin hKH hs_inf M, add_zero,
      modifiedRewardStar_eq_khRewardStar_of_ne P r hfin hKH hs_inf M (khSDP P r hKH).s0 p hp_ne c]
    simp [modifiedKHSDP]
  refine ⟨p, hp_not_inf, ?_⟩
  by_cases hp_fea : p ∈ P.feasible
  · left
    have hfin_mem : (khSDP P r hKH).transStar (khSDP P r hKH).s0 p ∈ (khSDP P r hKH).final :=
      ((khSDP_represents P r hKH h_nil).1 p).mp hp_fea
    rw [hrew, modifiedReward_eq_khIncrReward_of_final P r hfin hKH M hfin_mem a_hit c,
      khSDP_transStar_s0, khIncrReward_eq_zero_of_mem_stateInfty P r hKH a_hit hp_hit_inf c,
      add_zero, ← (khSDP_represents P r hKH h_nil).2 p hp_fea c]
    exact ⟨hp_fea, rfl⟩
  · right
    have hfin_not : (khSDP P r hKH).transStar (khSDP P r hKH).s0 p ∉ (khSDP P r hKH).final := by
      intro hm
      exact hp_fea (((khSDP_represents P r hKH h_nil).1 p).mpr hm)
    rw [hrew, modifiedReward_of_not_final_hit P r hfin hKH M hfin_not hp_ne hhit c,
      khSDP_rewardStar_s0 P r hKH h_nil p c, sub_eq_add_neg]
    exact ⟨hp_fea, rfl⟩

/-- **Proposition `prop:V^*_co_problem` (L504–511, App. A.1 L1513–1540)**:
Whenever `M` is large enough that non-final dead-end terminations do not beat `P.optVal hfin c`,
`V*(s_e; c) = max_{x ∈ Π} g(x; c)`. -/
theorem prop_VStar_co_problem [Nonempty A] (hfin : P.IsFinite) (hKH : IsKHCompatible P r)
    (hs_inf : PreservesStateInfty P r) (hext : HasBoundedObjectiveExtension P hfin)
    (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0)
    (M : ℝ) (c : C)
    (hM : ∀ z ∉ P.stateInfty, khExtension P r hKH z c - M ≤ P.optVal hfin c) :
    coOptValue P r hfin hKH M (khSDP P r hKH).s0 c = P.optVal hfin c := by
  apply le_antisymm
  · obtain ⟨x, hreach, hxeq⟩ :=
      exists_attaining_coOptValue P r hfin hKH hs_inf hext M (khSDP P r hKH).s0 c
    rw [← hxeq]
    obtain ⟨p, hp_ni, hcase⟩ :=
      modifiedRewardStar_s0_of_first_hit P r hfin hKH hs_inf hext h_nil M c x hreach
    rcases hcase with ⟨hp_fea, hval⟩ | ⟨_, hval⟩
    · rw [hval]; exact P.obj_le_optVal hfin hp_fea c
    · rw [hval]; exact hM p hp_ni
  · obtain ⟨x, hx_fea, hx_opt⟩ := P.exists_optVal_mem hfin c
    obtain ⟨u, hxu_fea, hxu_len, hxu_obj⟩ := hext x hx_fea
    let a0 : A := Classical.arbitrary A
    have hinf_step : (x ++ u) ++ [a0] ∈ P.stateInfty := by
      refine P.mem_stateInfty_of_depth_lt hfin ?_
      rw [List.length_append, List.length_singleton, hxu_len]
      omega
    have hreach : (khSDP P r hKH).transStar (khSDP P r hKH).s0 ((x ++ u) ++ [a0]) =
        khStateInfty P r hfin := by
      rw [khSDP_transStar_s0, eq_khStateInfty_iff P r hfin hKH hs_inf]
      exact hinf_step
    have hxu_not_inf : x ++ u ∉ P.stateInfty := P.not_mem_stateInfty_of_mem hxu_fea
    have hxu_ne : (khSDP P r hKH).transStar (khSDP P r hKH).s0 (x ++ u) ≠
        khStateInfty P r hfin := by
      rw [khSDP_transStar_s0, ne_eq, eq_khStateInfty_iff P r hfin hKH hs_inf]
      exact hxu_not_inf
    have hfin_mem : (khSDP P r hKH).transStar (khSDP P r hKH).s0 (x ++ u) ∈
        (khSDP P r hKH).final :=
      ((khSDP_represents P r hKH h_nil).1 (x ++ u)).mp hxu_fea
    have hrew : (modifiedKHSDP P r hfin hKH M).rewardStar 0 (khSDP P r hKH).s0
          ((x ++ u) ++ [a0]) c = P.obj (x ++ u) c := by
      rw [(modifiedKHSDP P r hfin hKH M).rewardStar_append
        (modifiedKHSDP_isAdditive P r hfin hKH M)]
      change (modifiedKHSDP P r hfin hKH M).rewardStar 0 (khSDP P r hKH).s0 (x ++ u) c +
          (modifiedKHSDP P r hfin hKH M).rewardStar 0
            ((khSDP P r hKH).transStar (khSDP P r hKH).s0 (x ++ u)) [a0] c = _
      rw [modifiedRewardStar_eq_khRewardStar_of_ne P r hfin hKH hs_inf M _ _ hxu_ne c,
        ← (khSDP_represents P r hKH h_nil).2 _ hxu_fea c]
      simp only [SDP.rewardStar_singleton, modifiedKHSDP]
      rw [modifiedReward_eq_khIncrReward_of_final P r hfin hKH M hfin_mem a0 c,
        khSDP_transStar_s0, khIncrReward_eq_zero_of_mem_stateInfty P r hKH a0 hinf_step c,
        add_zero, add_zero]
    have hle := rewardStar_le_coOptValue P r hfin hKH hs_inf hext M (khSDP P r hKH).s0 hreach c
    rw [hrew] at hle
    exact (hx_opt.symm.trans_le (hxu_obj c)).trans hle

/-- Existence of a positive penalty threshold `M₀ > 0` satisfying the hypothesis of
`prop_VStar_co_problem` on any finite Karp–Held DDP. -/
theorem exists_penalty_prop_VStar_co_problem (hfin : P.IsFinite)
    (hKH : IsKHCompatible P r) (c : C) :
    ∃ M0 > (0 : ℝ), ∀ M ≥ M0,
      ∀ z ∉ P.stateInfty, khExtension P r hKH z c - M ≤ P.optVal hfin c := by
  classical
  let words := @wordsUpTo A (Classical.decEq A) P.fintypeA (P.depth hfin)
  have hne : words.Nonempty :=
    ⟨[], (@mem_wordsUpTo A (Classical.decEq A) P.fintypeA (P.depth hfin) []).mpr (by simp)⟩
  have hmem_words : ∀ z ∉ P.stateInfty, z ∈ words := fun z hz ↦ by
    have hlen : z.length ≤ P.depth hfin := by
      by_contra hlt
      exact hz (P.mem_stateInfty_of_depth_lt hfin (Nat.lt_of_not_ge hlt))
    exact (@mem_wordsUpTo A (Classical.decEq A) P.fintypeA (P.depth hfin) z).mpr hlen
  let M0 : ℝ := max 1 (words.sup' hne (fun z ↦ ‖khExtension P r hKH z c - P.optVal hfin c‖))
  refine ⟨M0, by positivity, fun M hM z hz ↦ ?_⟩
  have h1 : khExtension P r hKH z c - P.optVal hfin c ≤
      ‖khExtension P r hKH z c - P.optVal hfin c‖ := by
    rw [Real.norm_eq_abs]; exact le_abs_self _
  have h2 : ‖khExtension P r hKH z c - P.optVal hfin c‖ ≤ M0 :=
    (Finset.le_sup' (fun w ↦ ‖khExtension P r hKH w c - P.optVal hfin c‖)
      (hmem_words z hz)).trans (le_max_right _ _)
  linarith

end COToMDPEquivalence

end Papers.arxiv_2512_08601
