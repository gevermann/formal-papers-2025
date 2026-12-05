module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "Automating the Analysis of Quantitative Automata with QuAK",
   arXiv:2501.16088, https://arxiv.org/abs/2501.16088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16088.BuchiReductions
import Mathlib.Tactic

/-!
# Problem Reductions for Quantitative Automata (Figure 2)

This module formalizes the reduction trees in Figure 2 (`fig:reductions`, `main.tex:454-532`) for
nondeterministic and deterministic quantitative automata:

* **Inclusion-rooted reductions**: equivalence to inclusion, universality to inclusion against a
  constant automaton, nondeterministic basic bottom value (`Inf`, `Sup`, `LimInf`, `LimSup`) to
  universality (with ultimately periodic attainment), constant-function to universality at the top
  value, liveness to constancy of the safety closure, and basic safety (`Sup`, `LimInf`, `LimSup`)
  to inclusion of the safety closure in `A` (with ultimately periodic witnesses).
* **Top-value-rooted reductions for deterministic automata**: bottom value and constant-function
  via the weight-negated automaton `negAut A` for all seven value functions, and deterministic
  limit-average inclusion (`LimInfAvg`, `LimSupAvg`) via the product difference automaton
  `diffAut A B` and Karp's maximum-mean cycle theorem (with ultimately periodic counterexample
  witnesses).

Limit-average nondeterministic constant-function and safety reductions (Bellman–Ford potential
reweighting to `LimInf` universality and subset-shifted constancy) live in
`Papers.arxiv_2501_16088.LimitAvgReductions`.
-/

public section

namespace Papers.arxiv_2501_16088

open Cslib Cslib.ωSequence Filter

variable {Sym Q Q₁ Q₂ : Type*}

section InclusionTreeReductions

/-- Equivalence reduces to mutual inclusion (`fig:reductions`, `main.tex:467`). -/
theorem isEquiv_iff_isIncluded (A : QuantAutomaton Sym Q₁) (B : QuantAutomaton Sym Q₂)
    (f : ωSequence ℚ → ℝ) :
    A.IsEquiv f B ↔ A.IsIncluded f B ∧ B.IsIncluded f A := by
  rw [A.isEquiv_iff, A.isIncluded_iff, B.isIncluded_iff]
  constructor
  · intro h
    exact ⟨fun w ↦ le_of_eq (h w), fun w ↦ le_of_eq (h w).symm⟩
  · rintro ⟨h1, h2⟩ w
    exact le_antisymm (h1 w) (h2 w)

/-- Universality reduces to inclusion against the one-state constant automaton `constAut Sym v`
for all six non-discounted value functions (`fig:reductions`, `main.tex:470`). -/
theorem isUniversal_iff_const_isIncluded_six (A : QuantAutomaton Sym Q) (v : ℚ) :
    (A.IsUniversal valInf v ↔ (constAut Sym v).IsIncluded valInf A) ∧
    (A.IsUniversal valSup v ↔ (constAut Sym v).IsIncluded valSup A) ∧
    (A.IsUniversal valLimInf v ↔ (constAut Sym v).IsIncluded valLimInf A) ∧
    (A.IsUniversal valLimSup v ↔ (constAut Sym v).IsIncluded valLimSup A) ∧
    (A.IsUniversal valLimInfAvg v ↔ (constAut Sym v).IsIncluded valLimInfAvg A) ∧
    (A.IsUniversal valLimSupAvg v ↔ (constAut Sym v).IsIncluded valLimSupAvg A) := by
  have haux : ∀ (f : ωSequence ℚ → ℝ), f (ωSequence.const v) = (v : ℝ) →
      (A.IsUniversal f v ↔ (constAut Sym v).IsIncluded f A) := fun f hf ↦ by
    rw [A.isUniversal_iff, (constAut Sym v).isIncluded_iff]
    refine forall_congr' fun w ↦ ?_
    rw [constAut_val_eq, hf]
  exact ⟨haux valInf (valInf_const v), haux valSup (valSup_const v),
    haux valLimInf (valLimInf_const v), haux valLimSup (valLimSup_const v),
    haux valLimInfAvg (valLimInfAvg_const v), haux valLimSupAvg (valLimSupAvg_const v)⟩

/-- Universality for `DSum_λ` reduces to inclusion against `constAut Sym ((1 - lam) * v)`. -/
theorem isUniversal_iff_const_isIncluded_dsum (A : QuantAutomaton Sym Q) {lam : ℚ}
    (h0 : 0 < lam) (h1 : lam < 1) (v : ℚ) :
    A.IsUniversal (valDSum lam) v ↔
      (constAut Sym ((1 - lam) * v)).IsIncluded (valDSum lam) A := by
  have h1m : (1 : ℝ) - (lam : ℝ) ≠ 0 := by
    have : (lam : ℝ) < 1 := by exact_mod_cast h1
    linarith
  rw [A.isUniversal_iff, (constAut Sym ((1 - lam) * v)).isIncluded_iff]
  refine forall_congr' fun w ↦ ?_
  rw [constAut_val_eq, valDSum_const h0 h1]
  push_cast
  rw [mul_div_cancel_left₀ (v : ℝ) h1m]

/-- For nondeterministic basic quantitative automata (`Inf`, `Sup`, `LimInf`, `LimSup`), the bottom
value is attained in `A.weightSet` and equals the maximum rational threshold `r ∈ A.weightSet` for
which `A` is universal (`fig:reductions`, `main.tex:472`). -/
theorem botVal_eq_max_universal_basic [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hf : f ∈ ({valInf, valSup, valLimInf, valLimSup} : Set _)) :
    ∃ r ∈ A.weightSet, A.botVal f = (r : ℝ) ∧ A.IsUniversal f r ∧
      ∀ v ∈ A.weightSet, A.IsUniversal f v → v ≤ r := by
  have hmem_wt : ∀ w : ωSequence Sym, ∃ r ∈ A.weightSet, A.val f w = (r : ℝ) := fun w ↦ by
    have hatt := val_attained_basic A w
    rcases hf with rfl | rfl | rfl | rfl
    · rcases hatt.1 with ⟨_, h1, r, hr, h2⟩; exact ⟨r, hr, h1.symm.trans h2⟩
    · rcases hatt.2.1 with ⟨_, h1, r, hr, h2⟩; exact ⟨r, hr, h1.symm.trans h2⟩
    · rcases hatt.2.2.1 with ⟨_, h1, r, hr, h2⟩; exact ⟨r, hr, h1.symm.trans h2⟩
    · rcases hatt.2.2.2 with ⟨_, h1, r, hr, h2⟩; exact ⟨r, hr, h1.symm.trans h2⟩
  have hb : ValBoundedOn A f A.minWeight A.maxWeight := by
    have h6 := valBoundedOn_six A
    rcases hf with rfl | rfl | rfl | rfl
    · exact h6.1
    · exact h6.2.1
    · exact h6.2.2.1
    · exact h6.2.2.2.1
  let S : Set ℝ := Set.range (A.val f)
  have hSne : S.Nonempty := ⟨A.val f (ωSequence.const (Classical.arbitrary Sym)),
    ωSequence.const (Classical.arbitrary Sym), rfl⟩
  have hfin_img : ((A.weightSet : Set ℚ).image ((↑) : ℚ → ℝ)).Finite :=
    (A.weightSet.finite_toSet).image _
  have hSsub : S ⊆ ((A.weightSet : Set ℚ).image ((↑) : ℚ → ℝ)) := by
    rintro y ⟨w, rfl⟩
    obtain ⟨r, hr, hreq⟩ := hmem_wt w
    exact ⟨r, hr, hreq.symm⟩
  have hSfin : S.Finite := hfin_img.subset hSsub
  have hinf_mem : sInf S ∈ S := hSfin.isClosed.csInf_mem hSne hSfin.bddBelow
  rcases hinf_mem with ⟨w0, hw0⟩
  rw [← QuantAutomaton.botVal_eq_sInf] at hw0
  obtain ⟨r, hr, hreq⟩ := hmem_wt w0
  have hbot : A.botVal f = (r : ℝ) := hw0.symm.trans hreq
  refine ⟨r, hr, hbot, ?_, ?_⟩
  · rw [A.isUniversal_iff]
    intro w
    rw [← hbot]
    exact (A.botVal_le_val_le_topVal hb w).1
  · intro v _ hv
    have hv0 : (v : ℝ) ≤ A.val f w0 := (A.isUniversal_iff f v).1 hv w0
    rw [hreq] at hv0
    exact_mod_cast hv0

/-- For every basic quantitative automaton (`Inf`, `Sup`, `LimInf`, `LimSup`), `A.botVal f` is
attained on an ultimately periodic word. -/
theorem exists_ultimatelyPeriodic_botVal_basic [Finite Sym] [Finite Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hf : f ∈ ({valInf, valSup, valLimInf, valLimSup} : Set _)) :
    ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧ A.val f w = A.botVal f := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨r, hr, hbot, huniv, hmax⟩ := botVal_eq_max_universal_basic A hf
  have hmem_wt : ∀ w : ωSequence Sym, ∃ q ∈ A.weightSet, A.val f w = (q : ℝ) := fun w ↦ by
    have hatt := val_attained_basic A w
    rcases hf with rfl | rfl | rfl | rfl
    · rcases hatt.1 with ⟨_, h1, q, hq, h2⟩; exact ⟨q, hq, h1.symm.trans h2⟩
    · rcases hatt.2.1 with ⟨_, h1, q, hq, h2⟩; exact ⟨q, hq, h1.symm.trans h2⟩
    · rcases hatt.2.2.1 with ⟨_, h1, q, hq, h2⟩; exact ⟨q, hq, h1.symm.trans h2⟩
    · rcases hatt.2.2.2 with ⟨_, h1, q, hq, h2⟩; exact ⟨q, hq, h1.symm.trans h2⟩
  let T : Finset ℚ := A.weightSet.filter fun x ↦ r < x
  by_cases hT : T.Nonempty
  · let v : ℚ := T.min' hT
    have hv_mem : v ∈ A.weightSet ∧ r < v := Finset.mem_filter.1 (Finset.min'_mem T hT)
    have hnot_u : ¬ A.IsUniversal f v := fun hu ↦ not_lt_of_ge (hmax v hv_mem.1 hu) hv_mem.2
    obtain ⟨w, hup, hlt⟩ := exists_ultimatelyPeriodic_not_universal_basic A hf v hnot_u
    obtain ⟨x, hx, hwx⟩ := hmem_wt w
    have hrx : r ≤ x := by
      have := (A.isUniversal_iff f r).1 huniv w
      rw [hwx] at this; exact_mod_cast this
    have hxv : x < v := by rw [hwx] at hlt; exact_mod_cast hlt
    have hxr : x = r := by
      by_contra hne
      have hgt : r < x := lt_of_le_of_ne hrx (Ne.symm hne)
      have hvle : v ≤ x := Finset.min'_le T x (Finset.mem_filter.2 ⟨hx, hgt⟩)
      exact not_lt_of_ge hvle hxv
    exact ⟨w, hup, by rw [hwx, hxr, hbot]⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    let a := Classical.arbitrary Sym
    let w := ωSequence.const a
    have hup : IsUltimatelyPeriodic w := by
      rw [isUltimatelyPeriodic_iff]
      refine ⟨[], [a], List.cons_ne_nil _ _, DFunLike.ext _ _ fun k ↦ ?_⟩
      simp [w, periodicWord_apply]
    obtain ⟨x, hx, hwx⟩ := hmem_wt w
    have hrx : r ≤ x := by
      have := (A.isUniversal_iff f r).1 huniv w
      rw [hwx] at this; exact_mod_cast this
    have hxr : x ≤ r := by
      by_contra hgt
      push Not at hgt
      have : x ∈ T := Finset.mem_filter.2 ⟨hx, hgt⟩
      rw [hT] at this
      exact Finset.notMem_empty x this
    exact ⟨w, hup, by rw [hwx, le_antisymm hxr hrx, hbot]⟩

/-- Constant-function reduces to universality at the rational top value `topA`
(`fig:reductions`, `main.tex:475`). -/
theorem isConstant_iff_universal_topVal [Nonempty Sym] (A : QuantAutomaton Sym Q)
    {f : ωSequence ℚ → ℝ} {L U : ℝ} (hb : ValBoundedOn A f L U)
    {topA : ℚ} (htop : (topA : ℝ) = A.topVal f) :
    A.IsConstant f ↔ A.IsUniversal f topA := by
  rw [A.isConstant_iff, A.isUniversal_iff]
  constructor
  · rintro ⟨c, hc⟩ w
    have htc : A.topVal f = c := by
      rw [QuantAutomaton.topVal_eq_sSup]
      have hset : Set.range (A.val f) = {c} := by
        ext y
        simp only [Set.mem_range, Set.mem_singleton_iff, hc]
        exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨ωSequence.const (Classical.arbitrary Sym), h.symm⟩⟩
      rw [hset, csSup_singleton]
    rw [htop, htc, hc w]
  · intro hu
    refine ⟨(topA : ℝ), fun w ↦ le_antisymm ?_ (hu w)⟩
    rw [htop]
    exact (A.botVal_le_val_le_topVal hb w).2

/-- Liveness reduces to the constant-function property of any safety-closure automaton `B`
(`fig:reductions`, `main.tex:447,477`) whenever every prefix supremum is attained. -/
theorem isLive_iff_safetyClosureAut_isConstant_prefixIndep [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ} (topQ : Q → ℚ)
    (hSC_eq : ∀ w, (safetyClosureAut A topQ).val f w = realSafetyClosure (A.val f) w)
    (hatt : ∀ u : List Sym, ∃ w' : ωSequence Sym,
      A.val f (u ++ω w') = ⨆ w'' : ωSequence Sym, A.val f (u ++ω w''))
    (hbA : ValBoundedOn A f A.minWeight A.maxWeight) :
    IsLive (A.toProperty f hbA) ↔ (safetyClosureAut A topQ).IsConstant f := by
  rw [isLive_automaton_iff_of_prefix_attained A hbA hatt, (safetyClosureAut A topQ).isConstant_iff]
  constructor
  · intro h
    exact ⟨A.topVal f, fun w ↦ by rw [hSC_eq w, h w]⟩
  · rintro ⟨c, hc⟩ w
    -- Find a word attaining `A.topVal f` via `hatt []`
    obtain ⟨wTop, hwTop⟩ := hatt []
    have hsup_top : (⨆ w'' : ωSequence Sym, A.val f ([] ++ω w'')) = A.topVal f := by
      rw [QuantAutomaton.topVal_eq_sSup, iSup]
      congr 1
    have htop_att : A.val f wTop = A.topVal f := by
      have : [] ++ω wTop = wTop := DFunLike.ext _ _ fun _ ↦ rfl
      rw [← this, hwTop, hsup_top]
    have hsc_top : realSafetyClosure (A.val f) wTop = A.topVal f := by
      apply le_antisymm
      · rw [realSafetyClosure_eq_iInf_iSup]
        refine ciInf_le_of_le ⟨(A.minWeight : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩ 0 ?_
        · have hbdd : BddAbove (Set.range fun w' : ωSequence Sym ↦ A.val f (wTop.take k ++ω w')) :=
            ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (A.val_mem_Icc hbA _).2⟩
          exact le_trans (A.val_mem_Icc hbA _).1 (le_ciSup hbdd wTop)
        · rw [iSup]
          refine csSup_le ⟨_, ωSequence.const (Classical.arbitrary Sym), rfl⟩ ?_
          rintro _ ⟨w', rfl⟩
          exact (A.botVal_le_val_le_topVal hbA _).2
      · have hle := le_safetyClosure (A.toProperty f hbA) wTop
        have hcoe : (A.toProperty f hbA wTop).1 ≤ (safetyClosure (A.toProperty f hbA) wTop).1 := hle
        rw [A.coe_toProperty, coe_safetyClosure_toProperty] at hcoe
        have := EReal.coe_le_coe_iff.1 hcoe
        rwa [htop_att] at this
    have hc_eq : c = A.topVal f := by
      have h1 := hc wTop
      rw [hSC_eq wTop, hsc_top] at h1
      exact h1.symm
    rw [← hSC_eq w, hc w, hc_eq]

/-- Liveness of a `Sup`-automaton reduces to constancy of its `Inf`-automaton safety closure
`supSafetyClosureAut` (`fig:reductions`, `main.tex:447,477`). -/
theorem isLive_iff_supSafetyClosureAut_isConstant [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q)
    (topQ : Q → ℚ) (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valSup) :
    IsLive (A.toProperty valSup (valBoundedOn_six A).2.1) ↔
      (supSafetyClosureAut A topQ).IsConstant valInf := by
  classical
  have hbA := (valBoundedOn_six A).2.1
  rw [(isLive_automaton_iff_six A).2.1, (supSafetyClosureAut A topQ).isConstant_iff]
  constructor
  · intro h
    exact ⟨A.topVal valSup, fun w ↦ by rw [supSafetyClosureAut_val_eq A topQ htopQ w, h w]⟩
  · rintro ⟨c, hc⟩ w
    obtain ⟨wTop, _, hwTop⟩ := exists_ultimatelyPeriodic_topVal_valSup A
    have hsc_top : realSafetyClosure (A.val valSup) wTop = A.topVal valSup := by
      apply le_antisymm
      · rw [realSafetyClosure_eq_iInf_iSup]
        refine ciInf_le_of_le ⟨(A.minWeight : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩ 0 ?_
        · have hbdd : BddAbove (Set.range fun w' : ωSequence Sym ↦
              A.val valSup (wTop.take k ++ω w')) :=
            ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (A.val_mem_Icc hbA _).2⟩
          exact le_trans (A.val_mem_Icc hbA _).1 (le_ciSup hbdd wTop)
        · rw [iSup]
          refine csSup_le ⟨_, ωSequence.const (Classical.arbitrary Sym), rfl⟩ ?_
          rintro _ ⟨w', rfl⟩
          exact (A.botVal_le_val_le_topVal hbA _).2
      · have hle := le_safetyClosure (A.toProperty valSup hbA) wTop
        have hcoe : (A.toProperty valSup hbA wTop).1 ≤
            (safetyClosure (A.toProperty valSup hbA) wTop).1 := hle
        rw [A.coe_toProperty, coe_safetyClosure_toProperty] at hcoe
        have := EReal.coe_le_coe_iff.1 hcoe
        rwa [hwTop] at this
    have hc_eq : c = A.topVal valSup := by
      have h1 := hc wTop
      rw [supSafetyClosureAut_val_eq A topQ htopQ wTop, hsc_top] at h1
      exact h1.symm
    rw [← supSafetyClosureAut_val_eq A topQ htopQ w, hc w, hc_eq]

/-- Liveness of an `Inf`-automaton reduces directly to its own constancy (since `Safe(A) = A`). -/
theorem isLive_iff_isConstant_valInf [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    IsLive (A.toProperty valInf (valBoundedOn_six A).1) ↔ A.IsConstant valInf := by
  have hbA := (valBoundedOn_six A).1
  rw [(isLive_automaton_iff_six A).1, A.isConstant_iff]
  constructor
  · intro h
    exact ⟨A.topVal valInf, fun w ↦ by rw [← safetyClosure_eq_self_valInf A w, h w]⟩
  · rintro ⟨c, hc⟩ w
    obtain ⟨wTop, _, hwTop⟩ := exists_ultimatelyPeriodic_topVal_valInf A
    have hc_eq : c = A.topVal valInf := (hc wTop).symm.trans hwTop
    rw [safetyClosure_eq_self_valInf, hc w, hc_eq]

/-- Liveness of a `DSum_λ`-automaton reduces directly to its own constancy (since `Safe(A) = A`). -/
theorem isLive_iff_isConstant_valDSum [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) :
    IsLive (A.toProperty (valDSum lam) (valBoundedOn_dsum A h0 h1)) ↔
      A.IsConstant (valDSum lam) := by
  rw [isLive_automaton_iff_dsum A h0 h1, A.isConstant_iff]
  constructor
  · intro h
    exact ⟨A.topVal (valDSum lam), fun w ↦ by
      rw [← safetyClosure_eq_self_valDSum A h0 h1 w, h w]⟩
  · rintro ⟨c, hc⟩ w
    obtain ⟨wTop, _, hwTop, _, _⟩ := exists_ultimatelyPeriodic_topVal_valDSum A h0 h1
    have hc_eq : c = A.topVal (valDSum lam) := (hc wTop).symm.trans hwTop
    rw [safetyClosure_eq_self_valDSum A h0 h1, hc w, hc_eq]

/-- Safety of an automaton reduces to inclusion of any safety-closure automaton `B` (evaluated
under `fB`) in `A` (evaluated under `f`) (`fig:reductions`, `main.tex:440,485`). -/
theorem isSafe_iff_safetyClosure_le [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f fB : ωSequence ℚ → ℝ} {QSC : Type*}
    (B : QuantAutomaton Sym QSC) (hbA : ValBoundedOn A f A.minWeight A.maxWeight)
    (hB : ∀ w, B.val fB w = realSafetyClosure (A.val f) w) :
    IsSafe (A.toProperty f hbA) ↔ ∀ w, B.val fB w ≤ A.val f w := by
  rw [isSafe_iff_eq_safetyClosure]
  constructor
  · intro h w
    have hw := congrArg Subtype.val (h w)
    rw [A.coe_toProperty, coe_safetyClosure_toProperty] at hw
    have heq := EReal.coe_eq_coe_iff.1 hw
    rw [hB w, ← heq]
  · intro h w
    apply Subtype.ext
    rw [A.coe_toProperty, coe_safetyClosure_toProperty, EReal.coe_eq_coe_iff]
    have hle : A.val f w ≤ realSafetyClosure (A.val f) w := by
      have h1 := le_safetyClosure (A.toProperty f hbA) w
      have hcoe : (A.toProperty f hbA w).1 ≤ (safetyClosure (A.toProperty f hbA) w).1 := h1
      rw [A.coe_toProperty, coe_safetyClosure_toProperty] at hcoe
      exact EReal.coe_le_coe_iff.1 hcoe
    exact le_antisymm hle (hB w ▸ h w)

/-- Safety of `LimInf`/`LimSup` automata reduces to same-function inclusion `B.IsIncluded f A`. -/
theorem isSafe_basic_iff_safetyClosure_included [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ} {QSC : Type*}
    (B : QuantAutomaton Sym QSC) (hbA : ValBoundedOn A f A.minWeight A.maxWeight)
    (hB : ∀ w, B.val f w = realSafetyClosure (A.val f) w) :
    IsSafe (A.toProperty f hbA) ↔ B.IsIncluded f A := by
  rw [B.isIncluded_iff]
  exact isSafe_iff_safetyClosure_le A B hbA hB

/-- Every non-safe basic quantitative automaton (`Sup`, `LimInf`, `LimSup`) admits an ultimately
periodic word `w` with `A.val f w < realSafetyClosure (A.val f) w` (`main.tex:544-547`). -/
theorem exists_ultimatelyPeriodic_not_safe_basic [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    (¬ IsSafe (A.toProperty valSup (valBoundedOn_six A).2.1) →
      ∃ w, IsUltimatelyPeriodic w ∧ A.val valSup w < realSafetyClosure (A.val valSup) w) ∧
    (¬ IsSafe (A.toProperty valLimInf (valBoundedOn_six A).2.2.1) →
      ∃ w, IsUltimatelyPeriodic w ∧ A.val valLimInf w < realSafetyClosure (A.val valLimInf) w) ∧
    (¬ IsSafe (A.toProperty valLimSup (valBoundedOn_six A).2.2.2.1) →
      ∃ w, IsUltimatelyPeriodic w ∧ A.val valLimSup w < realSafetyClosure (A.val valLimSup) w) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro hnot
    let topQ : Q → ℚ := fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.1.choose
    have htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valSup :=
      fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.1.choose_spec.symm
    let B := supSafetyClosureAut A topQ
    have hB := supSafetyClosureAut_val_eq A topQ htopQ
    have hni : ¬ ∀ w, B.val valInf w ≤ A.val valSup w := fun hi ↦
      hnot ((isSafe_iff_safetyClosure_le A B (valBoundedOn_six A).2.1 hB).2 hi)
    push Not at hni
    rcases hni with ⟨w0, hw0⟩
    obtain ⟨_, h1, v, _, hv⟩ := (val_attained_basic B w0).1
    have hBv : B.val valInf w0 = (v : ℝ) := h1.symm.trans hv
    let eSym : Sym ≃ Fin (Fintype.card Sym) := Fintype.equivFin Sym
    let _ : Inhabited (Fin (Fintype.card Sym)) := ⟨⟨0, Fintype.card_pos⟩⟩
    let BFin := B.reindex eSym (Equiv.refl _)
    let AFin := A.reindex eSym (Equiv.refl Q)
    have hLreg : (thresholdLang BFin valInf v ⊓ (thresholdLang AFin valSup v)ᶜ).IsRegular :=
      (thresholdLang_isRegular_basic BFin v).1.inf (thresholdLang_isRegular_basic AFin v).2.1.compl
    have hLne : ∃ w, w ∈ thresholdLang BFin valInf v ⊓ (thresholdLang AFin valSup v)ᶜ := by
      refine ⟨w0.map eSym, ?_⟩
      rw [Cslib.ωLanguage.mem_inf, Cslib.ωLanguage.mem_compl, mem_thresholdLang, mem_thresholdLang,
        B.reindex_val, A.reindex_val, hBv]
      exact ⟨le_rfl, not_le_of_gt (hBv ▸ hw0)⟩
    obtain ⟨wFin, hupFin, hwFin⟩ := exists_ultimatelyPeriodic_of_isRegular_nonempty hLreg hLne
    rw [Cslib.ωLanguage.mem_inf, Cslib.ωLanguage.mem_compl, mem_thresholdLang,
      mem_thresholdLang] at hwFin
    let w : ωSequence Sym := wFin.map eSym.symm
    have hmap : w.map eSym = wFin := DFunLike.ext _ _ fun k ↦ eSym.apply_symm_apply (wFin k)
    refine ⟨w, isUltimatelyPeriodic_map hupFin, ?_⟩
    have hBw : (v : ℝ) ≤ B.val valInf w := by
      rw [← B.reindex_val eSym (Equiv.refl _) valInf w, hmap]; exact hwFin.1
    have hAw : A.val valSup w < (v : ℝ) := by
      rw [← A.reindex_val eSym (Equiv.refl Q) valSup w, hmap]; exact lt_of_not_ge hwFin.2
    rw [← hB w]
    exact lt_of_lt_of_le hAw hBw
  · intro hnot
    let topQ : Q → ℚ := fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.2.1.choose
    have htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimInf :=
      fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.2.1.choose_spec.symm
    let B := safetyClosureAut A topQ
    have hB : ∀ w, B.val valLimInf w = realSafetyClosure (A.val valLimInf) w := fun w ↦
      (safetyClosureAut_val_eq A (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.1)
        isPrefixIndep_valLimInf topQ htopQ w).2.1
    have hni : ¬ B.IsIncluded valLimInf A := fun hi ↦
      hnot ((isSafe_basic_iff_safetyClosure_included A B (valBoundedOn_six A).2.2.1 hB).2 hi)
    obtain ⟨w, hup, hlt⟩ := exists_ultimatelyPeriodic_inclusion_witness_basic B A
      (Or.inr (Or.inr (Or.inl rfl))) hni
    exact ⟨w, hup, by rwa [hB w] at hlt⟩
  · intro hnot
    let topQ : Q → ℚ := fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.2.2.1.choose
    have htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal valLimSup :=
      fun q ↦ (exists_rat_topVal_six (A.withInit q)).2.2.2.1.choose_spec.symm
    let B := safetyClosureAut A topQ
    have hB : ∀ w, B.val valLimSup w = realSafetyClosure (A.val valLimSup) w := fun w ↦
      (safetyClosureAut_val_eq A (fun q ↦ (valBoundedOn_six (A.withInit q)).2.2.2.1)
        isPrefixIndep_valLimSup topQ htopQ w).2.2.1
    have hni : ¬ B.IsIncluded valLimSup A := fun hi ↦
      hnot ((isSafe_basic_iff_safetyClosure_included A B (valBoundedOn_six A).2.2.2.1 hB).2 hi)
    obtain ⟨w, hup, hlt⟩ := exists_ultimatelyPeriodic_inclusion_witness_basic B A
      (Or.inr (Or.inr (Or.inr rfl))) hni
    exact ⟨w, hup, by rwa [hB w] at hlt⟩

end InclusionTreeReductions

section DeterministicTopValueReductions

/-- Weight-negated automaton `-A` replacing every transition weight `x` by `-x`. -/
noncomputable def negAut (A : QuantAutomaton Sym Q) : QuantAutomaton Sym Q where
  init := A.init
  trans q a := by
    classical
    exact (A.trans q a).image fun p ↦ (-p.1, p.2)
  total q a := by
    classical
    obtain ⟨p, hp⟩ := A.total q a
    exact ⟨(-p.1, p.2), Finset.mem_image.2 ⟨p, hp, rfl⟩⟩

/-- Initial state of `negAut A` is `A.init`. -/
@[simp]
theorem negAut_init (A : QuantAutomaton Sym Q) : (negAut A).init = A.init := by
  unfold negAut; rfl

/-- Transition membership of `negAut A`. -/
theorem mem_negAut_trans (A : QuantAutomaton Sym Q) (q : Q) (a : Sym) (x : ℚ) (q' : Q) :
    (x, q') ∈ (negAut A).trans q a ↔ (-x, q') ∈ A.trans q a := by
  classical
  unfold negAut
  simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨y, r, htr, rfl, rfl⟩
    simpa using htr
  · intro htr
    exact ⟨-x, q', htr, neg_neg x, rfl⟩

/-- `negAut A` is deterministic whenever `A` is deterministic. -/
theorem negAut_isDeterministic {A : QuantAutomaton Sym Q} (hdet : A.IsDeterministic) :
    (negAut A).IsDeterministic := by
  classical
  rw [QuantAutomaton.isDeterministic_iff] at hdet ⊢
  intro q a
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (hdet q a)
  unfold negAut
  simp only [hp, Finset.image_singleton, Finset.card_singleton]

/-- On a deterministic automaton `A`, `negAut A` negates the dual value function on every word
for all seven value functions. -/
theorem negAut_val_of_det [Finite Sym] [Finite Q] [Nonempty Sym]
    {A : QuantAutomaton Sym Q} (hdet : A.IsDeterministic) (w : ωSequence Sym) :
    ((negAut A).val valSup w = -A.val valInf w) ∧
    ((negAut A).val valInf w = -A.val valSup w) ∧
    ((negAut A).val valLimSup w = -A.val valLimInf w) ∧
    ((negAut A).val valLimInf w = -A.val valLimSup w) ∧
    ((negAut A).val valLimSupAvg w = -A.val valLimInfAvg w) ∧
    ((negAut A).val valLimInfAvg w = -A.val valLimSupAvg w) ∧
    (∀ {lam : ℚ}, 0 < lam → lam < 1 →
      (negAut A).val (valDSum lam) w = -A.val (valDSum lam) w) := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨ρ⟩ := A.nonempty_run w
  let ρNeg : Run (negAut A) w :=
    ⟨ρ.states, ρ.weights.map (-·), by rw [negAut_init]; exact ρ.init_eq, fun i ↦ by
      change (-(ρ.weights i), ρ.states (i + 1)) ∈ (negAut A).trans (ρ.states i) (w i)
      rw [mem_negAut_trans, neg_neg]
      exact ρ.step i⟩
  have hdetN := negAut_isDeterministic hdet
  have hbd := fun i ↦ ρ.weight_bounds i
  have hm : ∀ i, (A.minWeight : ℝ) ≤ (ρ.weights i : ℝ) := fun i ↦ (hbd i).1
  have hM : ∀ i, (ρ.weights i : ℝ) ≤ (A.maxWeight : ℝ) := fun i ↦ (hbd i).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [A.val_eq_of_isDeterministic hdet valInf ρ,
      (negAut A).val_eq_of_isDeterministic hdetN valSup ρNeg]
    exact valSup_neg hm
  · rw [A.val_eq_of_isDeterministic hdet valSup ρ,
      (negAut A).val_eq_of_isDeterministic hdetN valInf ρNeg]
    exact valInf_neg hM
  · rw [A.val_eq_of_isDeterministic hdet valLimInf ρ,
      (negAut A).val_eq_of_isDeterministic hdetN valLimSup ρNeg]
    exact valLimSup_neg hm hM
  · rw [A.val_eq_of_isDeterministic hdet valLimSup ρ,
      (negAut A).val_eq_of_isDeterministic hdetN valLimInf ρNeg]
    exact valLimInf_neg hm hM
  · rw [A.val_eq_of_isDeterministic hdet valLimInfAvg ρ,
      (negAut A).val_eq_of_isDeterministic hdetN valLimSupAvg ρNeg]
    exact valLimSupAvg_neg hm hM
  · rw [A.val_eq_of_isDeterministic hdet valLimSupAvg ρ,
      (negAut A).val_eq_of_isDeterministic hdetN valLimInfAvg ρNeg]
    exact valLimInfAvg_neg hm hM
  · intro lam _ _
    rw [A.val_eq_of_isDeterministic hdet (valDSum lam) ρ,
      (negAut A).val_eq_of_isDeterministic hdetN (valDSum lam) ρNeg]
    exact valDSum_neg lam ρ.weights

open scoped Pointwise in
private theorem sInf_range_eq_neg_sSup_range {g h : ωSequence Sym → ℝ}
    (hneg : ∀ w, h w = -g w) :
    sInf (Set.range g) = -sSup (Set.range h) := by
  have hset : Set.range h = -Set.range g := by
    ext y
    simp only [Set.mem_range, Set.mem_neg, hneg]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨w, by ring⟩
    · rintro ⟨w, hw⟩; exact ⟨w, by linarith⟩
  rw [hset, Real.sSup_neg, neg_neg]

/-- Deterministic bottom value reduces to top value via `negAut A` for all seven value functions
(`fig:reductions`, `main.tex:512`). -/
theorem det_botVal_eq_neg_topVal [Finite Sym] [Finite Q] [Nonempty Sym]
    {A : QuantAutomaton Sym Q} (hdet : A.IsDeterministic) :
    (A.botVal valInf = -(negAut A).topVal valSup) ∧
    (A.botVal valSup = -(negAut A).topVal valInf) ∧
    (A.botVal valLimInf = -(negAut A).topVal valLimSup) ∧
    (A.botVal valLimSup = -(negAut A).topVal valLimInf) ∧
    (A.botVal valLimInfAvg = -(negAut A).topVal valLimSupAvg) ∧
    (A.botVal valLimSupAvg = -(negAut A).topVal valLimInfAvg) ∧
    (∀ {lam : ℚ}, 0 < lam → lam < 1 →
      A.botVal (valDSum lam) = -(negAut A).topVal (valDSum lam)) := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [QuantAutomaton.botVal_eq_sInf, QuantAutomaton.topVal_eq_sSup]
    exact sInf_range_eq_neg_sSup_range fun w ↦ (negAut_val_of_det hdet w).1
  · rw [QuantAutomaton.botVal_eq_sInf, QuantAutomaton.topVal_eq_sSup]
    exact sInf_range_eq_neg_sSup_range fun w ↦ (negAut_val_of_det hdet w).2.1
  · rw [QuantAutomaton.botVal_eq_sInf, QuantAutomaton.topVal_eq_sSup]
    exact sInf_range_eq_neg_sSup_range fun w ↦ (negAut_val_of_det hdet w).2.2.1
  · rw [QuantAutomaton.botVal_eq_sInf, QuantAutomaton.topVal_eq_sSup]
    exact sInf_range_eq_neg_sSup_range fun w ↦ (negAut_val_of_det hdet w).2.2.2.1
  · rw [QuantAutomaton.botVal_eq_sInf, QuantAutomaton.topVal_eq_sSup]
    exact sInf_range_eq_neg_sSup_range fun w ↦ (negAut_val_of_det hdet w).2.2.2.2.1
  · rw [QuantAutomaton.botVal_eq_sInf, QuantAutomaton.topVal_eq_sSup]
    exact sInf_range_eq_neg_sSup_range fun w ↦ (negAut_val_of_det hdet w).2.2.2.2.2.1
  · intro lam h0 h1
    rw [QuantAutomaton.botVal_eq_sInf, QuantAutomaton.topVal_eq_sSup]
    exact sInf_range_eq_neg_sSup_range fun w ↦ (negAut_val_of_det hdet w).2.2.2.2.2.2 h0 h1

private theorem isConstant_iff_botVal_eq_topVal [Nonempty Sym] (A : QuantAutomaton Sym Q)
    {f : ωSequence ℚ → ℝ} {L U : ℝ} (hb : ValBoundedOn A f L U) :
    A.IsConstant f ↔ A.botVal f = A.topVal f := by
  rw [A.isConstant_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hset : Set.range (A.val f) = {c} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff, hc]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨ωSequence.const (Classical.arbitrary Sym), h.symm⟩⟩
    rw [QuantAutomaton.botVal_eq_sInf, QuantAutomaton.topVal_eq_sSup, hset, csInf_singleton,
      csSup_singleton]
  · intro heq
    refine ⟨A.topVal f, fun w ↦ ?_⟩
    have h := A.botVal_le_val_le_topVal hb w
    linarith

/-- Deterministic constant-function reduces to two top-value computations (`A.topVal f +
(negAut A).topVal fDual = 0`) for all seven value functions (`fig:reductions`, `main.tex:520`). -/
theorem det_isConstant_iff_topVal_add_neg [Finite Sym] [Finite Q] [Nonempty Sym]
    {A : QuantAutomaton Sym Q} (hdet : A.IsDeterministic) :
    (A.IsConstant valInf ↔ A.topVal valInf + (negAut A).topVal valSup = 0) ∧
    (A.IsConstant valSup ↔ A.topVal valSup + (negAut A).topVal valInf = 0) ∧
    (A.IsConstant valLimInf ↔ A.topVal valLimInf + (negAut A).topVal valLimSup = 0) ∧
    (A.IsConstant valLimSup ↔ A.topVal valLimSup + (negAut A).topVal valLimInf = 0) ∧
    (A.IsConstant valLimInfAvg ↔ A.topVal valLimInfAvg + (negAut A).topVal valLimSupAvg = 0) ∧
    (A.IsConstant valLimSupAvg ↔ A.topVal valLimSupAvg + (negAut A).topVal valLimInfAvg = 0) ∧
    (∀ {lam : ℚ}, 0 < lam → lam < 1 →
      (A.IsConstant (valDSum lam) ↔
        A.topVal (valDSum lam) + (negAut A).topVal (valDSum lam) = 0)) := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  have h6 := valBoundedOn_six A
  have hbot := det_botVal_eq_neg_topVal hdet
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isConstant_iff_botVal_eq_topVal A h6.1, hbot.1]; constructor <;> intro h <;> linarith
  · rw [isConstant_iff_botVal_eq_topVal A h6.2.1, hbot.2.1]; constructor <;> intro h <;> linarith
  · rw [isConstant_iff_botVal_eq_topVal A h6.2.2.1, hbot.2.2.1]
    constructor <;> intro h <;> linarith
  · rw [isConstant_iff_botVal_eq_topVal A h6.2.2.2.1, hbot.2.2.2.1]
    constructor <;> intro h <;> linarith
  · rw [isConstant_iff_botVal_eq_topVal A h6.2.2.2.2.1, hbot.2.2.2.2.1]
    constructor <;> intro h <;> linarith
  · rw [isConstant_iff_botVal_eq_topVal A h6.2.2.2.2.2, hbot.2.2.2.2.2.1]
    constructor <;> intro h <;> linarith
  · intro lam h0 h1
    rw [isConstant_iff_botVal_eq_topVal A (valBoundedOn_dsum A h0 h1), hbot.2.2.2.2.2.2 h0 h1]
    constructor <;> intro h <;> linarith

/-- Product difference automaton `A - B` on `Q₁ × Q₂`, emitting transition weight `x - y`. -/
noncomputable def diffAut (A : QuantAutomaton Sym Q₁) (B : QuantAutomaton Sym Q₂) :
    QuantAutomaton Sym (Q₁ × Q₂) where
  init := (A.init, B.init)
  trans q a := by
    classical
    exact ((A.trans q.1 a) ×ˢ (B.trans q.2 a)).image fun p ↦ (p.1.1 - p.2.1, (p.1.2, p.2.2))
  total q a := by
    classical
    obtain ⟨p1, hp1⟩ := A.total q.1 a
    obtain ⟨p2, hp2⟩ := B.total q.2 a
    exact ⟨(p1.1 - p2.1, (p1.2, p2.2)),
      Finset.mem_image.2 ⟨(p1, p2), Finset.mem_product.2 ⟨hp1, hp2⟩, rfl⟩⟩

/-- Initial state of `diffAut A B`. -/
@[simp]
theorem diffAut_init (A : QuantAutomaton Sym Q₁) (B : QuantAutomaton Sym Q₂) :
    (diffAut A B).init = (A.init, B.init) := by
  unfold diffAut; rfl

/-- Transition membership of `diffAut A B`. -/
theorem mem_diffAut_trans (A : QuantAutomaton Sym Q₁) (B : QuantAutomaton Sym Q₂)
    (q : Q₁ × Q₂) (a : Sym) (z : ℚ) (q' : Q₁ × Q₂) :
    (z, q') ∈ (diffAut A B).trans q a ↔
      ∃ x y : ℚ, (x, q'.1) ∈ A.trans q.1 a ∧ (y, q'.2) ∈ B.trans q.2 a ∧ z = x - y := by
  classical
  rcases q' with ⟨r1, r2⟩
  unfold diffAut
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, s1, y, s2, ⟨h1, h2⟩, rfl, rfl, rfl⟩
    exact ⟨x, y, h1, h2, rfl⟩
  · rintro ⟨x, y, h1, h2, rfl⟩
    exact ⟨x, r1, y, r2, ⟨h1, h2⟩, rfl, rfl, rfl⟩

/-- `diffAut A B` is deterministic whenever `A` and `B` are deterministic. -/
theorem diffAut_isDeterministic {A : QuantAutomaton Sym Q₁} {B : QuantAutomaton Sym Q₂}
    (hA : A.IsDeterministic) (hB : B.IsDeterministic) : (diffAut A B).IsDeterministic := by
  classical
  rw [QuantAutomaton.isDeterministic_iff] at hA hB ⊢
  intro q a
  obtain ⟨p1, hp1⟩ := Finset.card_eq_one.1 (hA q.1 a)
  obtain ⟨p2, hp2⟩ := Finset.card_eq_one.1 (hB q.2 a)
  unfold diffAut
  simp only [hp1, hp2, Finset.singleton_product_singleton, Finset.image_singleton,
    Finset.card_singleton]

private theorem prefixAvg_sub (x y : ωSequence ℚ) (n : ℕ) :
    prefixAvg ⟨fun i ↦ x i - y i⟩ n = prefixAvg x n - prefixAvg y n := by
  rw [prefixAvg_eq, prefixAvg_eq, prefixAvg_eq, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ((x i - y i : ℚ) : ℝ) = (x i : ℝ) - (y i : ℝ)
  push_cast
  rfl

private theorem path_nil_length (M : QuantAutomaton Sym Q) (q : Q) :
    (Path.nil M q).length = 0 := by
  rw [← (Path.nil M q).word_length, Path.nil_word]; rfl

private theorem path_nil_totalWeight (M : QuantAutomaton Sym Q) (q : Q) :
    (Path.nil M q).totalWeight = 0 := by
  rw [Path.totalWeight_eq_sum]
  have hlen0 : (Path.nil M q).weights.length = 0 := by
    rw [Path.weights_length, path_nil_length]
  rw [List.eq_nil_of_length_eq_zero hlen0]; rfl

/-- Deterministic limit-average inclusion reduces to checking
`(diffAut A B).topVal valLimSupAvg ≤ 0`, for BOTH `LimInfAvg` and `LimSupAvg`, and every negative
instance admits an ultimately periodic counterexample witness (`fig:reductions`,
`main.tex:509,544-548`). -/
theorem det_isIncluded_limitAvg_iff_diff_topVal_le_zero [Finite Sym] [Finite Q₁] [Finite Q₂]
    [Nonempty Sym] {A : QuantAutomaton Sym Q₁} {B : QuantAutomaton Sym Q₂}
    (hA : A.IsDeterministic) (hB : B.IsDeterministic) :
    (A.IsIncluded valLimInfAvg B ↔ (diffAut A B).topVal valLimSupAvg ≤ 0) ∧
    (A.IsIncluded valLimSupAvg B ↔ (diffAut A B).topVal valLimSupAvg ≤ 0) ∧
    (0 < (diffAut A B).topVal valLimSupAvg →
      ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧
        B.val valLimInfAvg w < A.val valLimInfAvg w ∧
        B.val valLimSupAvg w < A.val valLimSupAvg w) := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q₁ := Fintype.ofFinite Q₁
  let _ : Fintype Q₂ := Fintype.ofFinite Q₂
  have hdetD := diffAut_isDeterministic hA hB
  -- Forward direction from `topVal ≤ 0` to inclusion for both `LimInfAvg` and `LimSupAvg`
  have hle_imp : (diffAut A B).topVal valLimSupAvg ≤ 0 →
      A.IsIncluded valLimInfAvg B ∧ A.IsIncluded valLimSupAvg B := by
    intro htop
    rw [A.isIncluded_iff, A.isIncluded_iff]
    have hword : ∀ w : ωSequence Sym,
        A.val valLimInfAvg w ≤ B.val valLimInfAvg w ∧
        A.val valLimSupAvg w ≤ B.val valLimSupAvg w := fun w ↦ by
      obtain ⟨ρA⟩ := A.nonempty_run w
      obtain ⟨ρB⟩ := B.nonempty_run w
      let ρD : Run (diffAut A B) w :=
        ⟨⟨fun i ↦ (ρA.states i, ρB.states i)⟩, ⟨fun i ↦ ρA.weights i - ρB.weights i⟩,
          by change (ρA.states 0, ρB.states 0) = (A.init, B.init); rw [ρA.init_eq, ρB.init_eq],
          fun i ↦ (mem_diffAut_trans A B _ _ _ _).2
            ⟨ρA.weights i, ρB.weights i, ρA.step i, ρB.step i, rfl⟩⟩
      rw [A.val_eq_of_isDeterministic hA valLimInfAvg ρA,
        B.val_eq_of_isDeterministic hB valLimInfAvg ρB,
        A.val_eq_of_isDeterministic hA valLimSupAvg ρA,
        B.val_eq_of_isDeterministic hB valLimSupAvg ρB]
      have hD_le : valLimSupAvg ρD.weights ≤ 0 := by
        rw [← (diffAut A B).val_eq_of_isDeterministic hdetD valLimSupAvg ρD]
        exact le_trans ((diffAut A B).botVal_le_val_le_topVal
          (valBoundedOn_six (diffAut A B)).2.2.2.2.2 w).2 htop
      have hbdA := isBoundedUnder_prefixAvg (fun i ↦ (ρA.weight_bounds i).1)
        (fun i ↦ (ρA.weight_bounds i).2)
      have hbdB := isBoundedUnder_prefixAvg (fun i ↦ (ρB.weight_bounds i).1)
        (fun i ↦ (ρB.weight_bounds i).2)
      have hbdD := isBoundedUnder_prefixAvg (fun i ↦ (ρD.weight_bounds i).1)
        (fun i ↦ (ρD.weight_bounds i).2)
      have heps : ∀ ε : ℝ, 0 < ε →
          valLimInfAvg ρA.weights ≤ valLimInfAvg ρB.weights + ε ∧
          valLimSupAvg ρA.weights ≤ valLimSupAvg ρB.weights + ε := fun ε hε ↦ by
        have hlt : limsup (prefixAvg ρD.weights) atTop < ε := by
          rw [← valLimSupAvg_eq]; linarith
        have hev : ∀ᶠ n in atTop, prefixAvg ρA.weights n ≤ prefixAvg ρB.weights n + ε := by
          refine (eventually_lt_of_limsup_lt hlt hbdD.1).mono fun n hn ↦ ?_
          have hsub : prefixAvg ρD.weights n = prefixAvg ρA.weights n - prefixAvg ρB.weights n :=
            prefixAvg_sub ρA.weights ρB.weights n
          linarith
        rw [valLimInfAvg_eq, valLimInfAvg_eq, valLimSupAvg_eq, valLimSupAvg_eq]
        refine ⟨?_, ?_⟩
        · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
          have hfreqB : ∃ᶠ n in atTop, prefixAvg ρB.weights n <
              liminf (prefixAvg ρB.weights) atTop + δ :=
            frequently_lt_of_liminf_lt hbdB.1.isCoboundedUnder_ge (by linarith)
          have hfreqA : ∃ᶠ n in atTop, prefixAvg ρA.weights n ≤
              liminf (prefixAvg ρB.weights) atTop + ε + δ :=
            (hfreqB.and_eventually hev).mono fun n ⟨h1, h2⟩ ↦ by linarith
          exact liminf_le_of_frequently_le hfreqA hbdA.2
        · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
          have hevB : ∀ᶠ n in atTop, prefixAvg ρB.weights n <
              limsup (prefixAvg ρB.weights) atTop + δ :=
            eventually_lt_of_limsup_lt (by linarith) hbdB.1
          have hevA : ∀ᶠ n in atTop, prefixAvg ρA.weights n ≤
              limsup (prefixAvg ρB.weights) atTop + ε + δ :=
            (hevB.and hev).mono fun n ⟨h1, h2⟩ ↦ by linarith
          exact limsup_le_of_le hbdA.2.isCoboundedUnder_le hevA
      exact ⟨le_of_forall_pos_le_add fun ε hε ↦ (heps ε hε).1,
        le_of_forall_pos_le_add fun ε hε ↦ (heps ε hε).2⟩
    exact ⟨fun w ↦ (hword w).1, fun w ↦ (hword w).2⟩
  -- Witness construction when `(diffAut A B).topVal valLimSupAvg > 0`
  have hwit : 0 < (diffAut A B).topVal valLimSupAvg →
      ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧
        B.val valLimInfAvg w < A.val valLimInfAvg w ∧
        B.val valLimSupAvg w < A.val valLimSupAvg w := by
    intro hpos
    obtain ⟨_, hsup_eq, stem, cyc, hinit, hjoin, hclosed, hcyc_pos, hmean⟩ :=
      topVal_limitAvg_eq_maxMeanCycle (diffAut A B)
    have hmean_pos : (0 : ℝ) < (cyc.totalWeight : ℝ) / (cyc.length : ℝ) := by
      rw [hsup_eq] at hpos
      have hmR : ((cyc.totalWeight : ℝ) / (cyc.length : ℝ)) = ((diffAut A B).maxMeanCycle : ℝ) := by
        exact_mod_cast hmean
      linarith
    have hcyc_ne : cyc.word ≠ [] := fun h ↦ by
      have := congrArg List.length h; rw [cyc.word_length] at this; exact Nat.ne_of_gt hcyc_pos this
    let w : ωSequence Sym := stem.word ++ω periodicWord cyc.word hcyc_ne
    have hup : IsUltimatelyPeriodic w :=
      (isUltimatelyPeriodic_iff w).2 ⟨stem.word, cyc.word, hcyc_ne, rfl⟩
    -- Project a path of `diffAut A B` to paths of `A` and `B`
    have hproj : ∀ (p : Path (diffAut A B)),
        ∃ (pA : Path A) (pB : Path B),
          pA.start = p.start.1 ∧ pA.finish = p.finish.1 ∧ pA.word = p.word ∧
          pA.length = p.length ∧
          pB.start = p.start.2 ∧ pB.finish = p.finish.2 ∧ pB.word = p.word ∧
          pB.length = p.length ∧
          p.totalWeight = pA.totalWeight - pB.totalWeight := by
      intro p
      have hsteps : ∀ i (hi : i < p.length),
          ∃ x y : ℚ,
            (x, (p.stateAt (i + 1) hi).1) ∈ A.trans (p.stateAt i (le_of_lt hi)).1
              (p.word[i]'(by rw [p.word_length]; exact hi)) ∧
            (y, (p.stateAt (i + 1) hi).2) ∈ B.trans (p.stateAt i (le_of_lt hi)).2
              (p.word[i]'(by rw [p.word_length]; exact hi)) ∧
            p.weights[i]'(by rw [p.weights_length]; exact hi) = x - y := fun i hi ↦
        (mem_diffAut_trans A B _ _ _ _).1 (p.step_at hi)
      have hbuild : ∀ n (hn : n ≤ p.length),
          ∃ (pA : Path A) (pB : Path B),
            pA.start = p.start.1 ∧ pA.finish = (p.stateAt n hn).1 ∧
            pA.word = p.word.take n ∧ pA.length = n ∧
            pB.start = p.start.2 ∧ pB.finish = (p.stateAt n hn).2 ∧
            pB.word = p.word.take n ∧ pB.length = n ∧
            (p.weights.take n).sum = pA.totalWeight - pB.totalWeight := by
        intro n
        induction n with
        | zero =>
          intro hn
          refine ⟨Path.nil A p.start.1, Path.nil B p.start.2,
            Path.nil_start A _, by rw [Path.nil_finish, Path.stateAt_zero],
            by rw [Path.nil_word, List.take_zero], path_nil_length A _,
            Path.nil_start B _, by rw [Path.nil_finish, Path.stateAt_zero],
            by rw [Path.nil_word, List.take_zero], path_nil_length B _, ?_⟩
          rw [List.take_zero, List.sum_nil, path_nil_totalWeight, path_nil_totalWeight, sub_self]
        | succ k ih =>
          intro hk
          obtain ⟨pA, pB, hAs, hAf, hAw, hAl, hBs, hBf, hBw, hBl, htot⟩ := ih (Nat.le_of_succ_le hk)
          obtain ⟨x, y, hx, hy, hxy⟩ := hsteps k hk
          let sA := Path.single A hx
          let sB := Path.single B hy
          let pA' := pA.append sA (by simpa [sA] using hAf)
          let pB' := pB.append sB (by simpa [sB] using hBf)
          have htake_w : p.word.take (k + 1) = p.word.take k ++
              [p.word[k]'(by rw [p.word_length]; exact hk)] :=
            List.take_succ_eq_append_getElem (by rw [p.word_length]; exact hk)
          have htake_wt : (p.weights.take (k + 1)).sum =
              (p.weights.take k).sum + p.weights[k]'(by rw [p.weights_length]; exact hk) := by
            rw [List.take_succ_eq_append_getElem (by rw [p.weights_length]; exact hk),
              List.sum_append, List.sum_singleton]
          have hA_start : pA'.start = p.start.1 := by rw [Path.append_start, hAs]
          have hA_fin : pA'.finish = (p.stateAt (k + 1) hk).1 := by
            rw [Path.append_finish, Path.single_finish]
          have hA_word : pA'.word = p.word.take (k + 1) := by
            rw [Path.append_word, hAw, Path.single_word, htake_w]
          have hA_len : pA'.length = k + 1 := by
            rw [Path.append_length, hAl, Path.single_length]
          have hB_start : pB'.start = p.start.2 := by rw [Path.append_start, hBs]
          have hB_fin : pB'.finish = (p.stateAt (k + 1) hk).2 := by
            rw [Path.append_finish, Path.single_finish]
          have hB_word : pB'.word = p.word.take (k + 1) := by
            rw [Path.append_word, hBw, Path.single_word, htake_w]
          have hB_len : pB'.length = k + 1 := by
            rw [Path.append_length, hBl, Path.single_length]
          refine ⟨pA', pB', hA_start, hA_fin, hA_word, hA_len,
            hB_start, hB_fin, hB_word, hB_len, ?_⟩
          rw [htake_wt, htot, hxy, Path.append_totalWeight, Path.append_totalWeight]
          have hx_tot : sA.totalWeight = x := by
            rw [Path.totalWeight_eq_sum, Path.single_weights, List.sum_singleton]
          have hy_tot : sB.totalWeight = y := by
            rw [Path.totalWeight_eq_sum, Path.single_weights, List.sum_singleton]
          rw [hx_tot, hy_tot]
          ring
      obtain ⟨pA, pB, hAs, hAf, hAw, hAl, hBs, hBf, hBw, hBl, htot⟩ := hbuild p.length le_rfl
      have htake_w : p.word.take p.length = p.word := by
        rw [← p.word_length]; exact List.take_length
      have htake_wt : (p.weights.take p.length).sum = p.totalWeight := by
        rw [Path.totalWeight_eq_sum, ← p.weights_length, List.take_length]
      exact ⟨pA, pB, hAs, by simpa [Path.stateAt_length] using hAf, hAw.trans htake_w, hAl,
        hBs, by simpa [Path.stateAt_length] using hBf, hBw.trans htake_w, hBl,
        htake_wt.symm.trans htot⟩
    obtain ⟨stemA, stemB, hAs, hAf, hAw, _, hBs, hBf, hBw, _, _⟩ := hproj stem
    obtain ⟨cycA, cycB, hcAs, hcAf, hcAw, hcAl, hcBs, hcBf, hcBw, hcBl, hctot⟩ := hproj cyc
    have hAs_init : stemA.start = A.init := by rw [hAs, hinit, diffAut_init]
    have hBs_init : stemB.start = B.init := by rw [hBs, hinit, diffAut_init]
    have hA_join : stemA.finish = cycA.start := by rw [hAf, hcAs, hjoin]
    have hB_join : stemB.finish = cycB.start := by rw [hBf, hcBs, hjoin]
    have hA_closed : cycA.finish = cycA.start := by rw [hcAf, hcAs, hclosed]
    have hB_closed : cycB.finish = cycB.start := by rw [hcBf, hcBs, hclosed]
    have hA_pos : 0 < cycA.length := hcAl.symm ▸ hcyc_pos
    have hB_pos : 0 < cycB.length := hcBl.symm ▸ hcyc_pos
    let ρLA := lassoRun stemA cycA hAs_init hA_join hA_closed hA_pos
    let ρLB := lassoRun stemB cycB hBs_init hB_join hB_closed hB_pos
    have hwA : stemA.word ++ω periodicWord cycA.word (by
        intro h; have := congrArg List.length h
        rw [cycA.word_length] at this; exact Nat.ne_of_gt hA_pos this) = w := by
      refine DFunLike.ext _ _ fun k ↦ ?_
      change (stemA.word ++ω periodicWord cycA.word _) k =
        (stem.word ++ω periodicWord cyc.word hcyc_ne) k
      simp only [hAw, hcAw]
    have hwB : stemB.word ++ω periodicWord cycB.word (by
        intro h; have := congrArg List.length h
        rw [cycB.word_length] at this; exact Nat.ne_of_gt hB_pos this) = w := by
      refine DFunLike.ext _ _ fun k ↦ ?_
      change (stemB.word ++ω periodicWord cycB.word _) k =
        (stem.word ++ω periodicWord cyc.word hcyc_ne) k
      simp only [hBw, hcBw]
    let ρA : Run A w := ⟨ρLA.states, ρLA.weights, ρLA.init_eq, fun i ↦ by
      have h := ρLA.step i
      rwa [show (stemA.word ++ω periodicWord cycA.word _) i =
        w i from congrArg (fun s ↦ s i) hwA] at h⟩
    let ρB : Run B w := ⟨ρLB.states, ρLB.weights, ρLB.init_eq, fun i ↦ by
      have h := ρLB.step i
      rwa [show (stemB.word ++ω periodicWord cycB.word _) i =
        w i from congrArg (fun s ↦ s i) hwB] at h⟩
    have hvalA := lassoRun_valLimAvg stemA cycA hAs_init hA_join hA_closed hA_pos
    have hvalB := lassoRun_valLimAvg stemB cycB hBs_init hB_join hB_closed hB_pos
    have hA_inf : A.val valLimInfAvg w = (cycA.totalWeight : ℝ) / (cyc.length : ℝ) := by
      rw [A.val_eq_of_isDeterministic hA valLimInfAvg ρA, show ρA.weights = ρLA.weights from rfl,
        hvalA.1, hcAl]
    have hA_sup : A.val valLimSupAvg w = (cycA.totalWeight : ℝ) / (cyc.length : ℝ) := by
      rw [A.val_eq_of_isDeterministic hA valLimSupAvg ρA, show ρA.weights = ρLA.weights from rfl,
        hvalA.2, hcAl]
    have hB_inf : B.val valLimInfAvg w = (cycB.totalWeight : ℝ) / (cyc.length : ℝ) := by
      rw [B.val_eq_of_isDeterministic hB valLimInfAvg ρB, show ρB.weights = ρLB.weights from rfl,
        hvalB.1, hcBl]
    have hB_sup : B.val valLimSupAvg w = (cycB.totalWeight : ℝ) / (cyc.length : ℝ) := by
      rw [B.val_eq_of_isDeterministic hB valLimSupAvg ρB, show ρB.weights = ρLB.weights from rfl,
        hvalB.2, hcBl]
    have hdiff_val : (cycA.totalWeight : ℝ) / (cyc.length : ℝ) -
        (cycB.totalWeight : ℝ) / (cyc.length : ℝ) = (cyc.totalWeight : ℝ) / (cyc.length : ℝ) := by
      rw [← sub_div, hctot]; push_cast; rfl
    refine ⟨w, hup, ?_, ?_⟩
    · rw [hA_inf, hB_inf]; linarith
    · rw [hA_sup, hB_sup]; linarith
  refine ⟨⟨fun hinc ↦ ?_, fun hle ↦ (hle_imp hle).1⟩,
    ⟨fun hinc ↦ ?_, fun hle ↦ (hle_imp hle).2⟩, hwit⟩
  · by_contra hgt
    push Not at hgt
    obtain ⟨w, _, hlt, _⟩ := hwit hgt
    exact not_le_of_gt hlt ((A.isIncluded_iff valLimInfAvg B).1 hinc w)
  · by_contra hgt
    push Not at hgt
    obtain ⟨w, _, _, hlt⟩ := hwit hgt
    exact not_le_of_gt hlt ((A.isIncluded_iff valLimSupAvg B).1 hinc w)

end DeterministicTopValueReductions

end Papers.arxiv_2501_16088
