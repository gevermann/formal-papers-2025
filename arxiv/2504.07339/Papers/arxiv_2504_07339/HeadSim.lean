module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio T. Principato, Javier Esparza,
   Philipp Czerner, "Undecidability of the Emptiness Problem for Weak Models of Distributed
   Computing", arXiv:2504.07339, https://arxiv.org/abs/2504.07339. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07339.HeadSimCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Turing Machine Head Simulation Automata (`headAutNQLG`, `headAutNLG`, `headAutSFNLG`)

This module proves the 1D path specification `headMachine_path_spec` for `headMachine T` and
packages it into three restricted head-simulation automata (`main.tex:283, 309`):
- `headAutNQLG T`: `da$f` (hence `dA$f`) on `IsNQLG`,
- `headAutNLG T`: `DA$f` on `IsNLG`,
- `headAutSFNLG T`: `Da$f` on `IsSFNLG`.

## Main definitions

- `Papers.arxiv_2504_07339.RestrictedAutomaton.restrictSubset`: domain-subset restriction.
- `Papers.arxiv_2504_07339.headAutNQLG`, `headAutNLG`, `headAutSFNLG`: restricted head-simulation
  automata on `NQLG`, `NLG`, and `SFNLG`.

## Main results

- `Papers.arxiv_2504_07339.headAutNQLG_spec`: `headAutNQLG T` accepts an `m`-layer NQLG iff
  `T.HaltsWithinCells m`.
- `Papers.arxiv_2504_07339.headAutNLG_spec`: `headAutNLG T` accepts an `m`-node NLG iff
  `T.HaltsWithinCells m`.
- `Papers.arxiv_2504_07339.headAutSFNLG_spec`: `headAutSFNLG T` accepts an `m`-node SFNLG iff
  `T.HaltsWithinCells m`.
-/

namespace Papers.arxiv_2504_07339

public section

universe u uQ uΓ

/-! ### 1D Path Correctness Proof -/

/-- One synchronous step on `headPathGraph m hm` indexed directly by `i : Fin m`. -/
private theorem hp_succ (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (i : Fin m) :
    syncRun (headMachine T) (headPathGraph m hm) (t + 1) i =
      (headMachine T).delta (syncRun (headMachine T) (headPathGraph m hm) t i)
        (nbhdCount (headMachine T) (headPathGraph m hm)
          (syncRun (headMachine T) (headPathGraph m hm) t) i) :=
  syncRun_succ (headMachine T) (headPathGraph m hm) t (headPathV hm i)

private theorem hp_succ_eq (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m) {t : ℕ}
    {C : (headPathGraph m hm).V → HeadState T}
    (hC : C = syncRun (headMachine T) (headPathGraph m hm) t) (i : Fin m) :
    syncRun (headMachine T) (headPathGraph m hm) (t + 1) i =
      (headMachine T).delta (C i) (nbhdCount (headMachine T) (headPathGraph m hm) C i) := by
  subst hC; exact hp_succ T hm t i

/-- Faithful simulation of `T.run k = some c` on `headPathGraph m hm` at time `1 + k` with
counter weight `k`. -/
private def IsFaithfulAt (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m)
    (k : ℕ) (c : TMCfg T) : Prop :=
  T.run k = some c ∧ c.head < m ∧
  (∀ i : Fin m, ∃ d car,
    syncRun (headMachine T) (headPathGraph m hm) (1 + k) i =
      .tape (i.val : ZMod 3) (c.tape i.val) (if i.val = c.head then some c.state else none)
        d car) ∧
  headWeight T (fun i : Fin m ↦ syncRun (headMachine T) (headPathGraph m hm) (1 + k) i) = k

private theorem isFaithfulAt_step (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m)
    {k : ℕ} {c c' : TMCfg T} (hf : IsFaithfulAt T hm k c)
    (hstep : T.step c = some c') (hhead' : c'.head < m)
    (hno_ov : ∀ n s h d car,
      syncRun (headMachine T) (headPathGraph m hm) (1 + k) ⟨m - 1, by omega⟩ =
        .tape n s h d car → car = false) :
    IsFaithfulAt T hm (k + 1) c' := by
  obtain ⟨hrun, hhead, hcell, hwt⟩ := hf
  have hrun' : T.run (k + 1) = some c' := by rw [TuringMachine.run_succ, hrun]; exact hstep
  let dig (j : Fin m) : Fin (headBase T) := (hcell j).choose
  let car (j : Fin m) : Bool := (hcell j).choose_spec.choose
  have hcell_eq : ∀ j : Fin m,
      syncRun (headMachine T) (headPathGraph m hm) (1 + k) j =
        .tape (j.val : ZMod 3) (c.tape j.val)
          (if j.val = c.head then some c.state else none) (dig j) (car j) :=
    fun j ↦ (hcell j).choose_spec.choose_spec
  have hnum : ∀ j : Fin m, ∀ nu s h d cr,
      syncRun (headMachine T) (headPathGraph m hm) (1 + k) j = .tape nu s h d cr →
      nu = (j.val : ZMod 3) := by
    intro j nu s h d cr hj; rw [hcell_eq j] at hj; exact (HeadState.tape.inj hj).1.symm
  have hcar_last : car ⟨m - 1, by omega⟩ = false :=
    hno_ov _ _ _ _ _ (hcell_eq ⟨m - 1, by omega⟩)
  have hnext_eq : ∀ i : Fin m,
      syncRun (headMachine T) (headPathGraph m hm) (1 + (k + 1)) i =
        let inc : Bool := if _h : i.val = 0 then true else car ⟨i.val - 1, by omega⟩
        let dc := headTickDigit T (dig i) inc
        .tape (i.val : ZMod 3) (c'.tape i.val)
          (if i.val = c'.head then some c'.state else none) dc.1 dc.2 := by
    intro i
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, hp_succ]
    refine headPath_tm_cell_step T hm (le_refl m)
      (syncRun (headMachine T) (headPathGraph m hm) (1 + k)) c c' hstep hhead hnum dig car
      (fun j _ ↦ hcell_eq j) i i.isLt ?_ ?_ ?_
    · intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
      rw [hcell_eq w] at hw; cases hw
    · intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
      rw [hcell_eq w] at hw; cases hw
    · by_cases hlt : i.val + 1 < m
      · exact Or.inl hlt
      · have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only []; omega)
        exact Or.inr ⟨rfl, by rw [hieq], hhead', by rw [hieq]; exact hcar_last⟩
  refine ⟨hrun', hhead', fun i ↦ ⟨_, _, hnext_eq i⟩, ?_⟩
  rw [headWeight_eq]
  have hterm : ∀ i : Fin m,
      headContrib T (syncRun (headMachine T) (headPathGraph m hm) (1 + (k + 1)) i) *
        (headBase T) ^ i.val =
      (dig i).val * (headBase T) ^ i.val +
        (if _h : i.val = 0 then 1 else (car ⟨i.val - 1, by omega⟩).toNat) *
          (headBase T) ^ i.val := by
    intro i; rw [hnext_eq i, headContrib_tape, headTickDigit_val T (dig i)]
    by_cases hi0 : i.val = 0 <;> simp only [hi0, ↓reduceDIte, Bool.toNat_true, Nat.add_mul]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib,
    sum_carry_shift (headBase T) hm (fun j ↦ (car j).toNat) (by rw [hcar_last]; rfl)]
  have hprev_w :
      headWeight T (fun i : Fin m ↦ syncRun (headMachine T) (headPathGraph m hm) (1 + k) i) =
      (∑ i : Fin m, (dig i).val * (headBase T) ^ i.val) +
      (∑ i : Fin m, headBase T * (car i).toNat * (headBase T) ^ i.val) := by
    rw [headWeight_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcell_eq i, headContrib_tape, Nat.add_mul]
  omega

/-- Main 1D path specification: `headMachine T` accepts `headPathGraph m hm` iff
`T.HaltsWithinCells m`, and otherwise rejects it. -/
theorem headMachine_path_spec (T : TuringMachine.{uQ, uΓ}) {m : ℕ} (hm : 1 ≤ m) :
    (T.HaltsWithinCells m →
      IsAcceptingRun (headMachine T) (syncRun (headMachine T) (headPathGraph m hm))) ∧
    (¬ T.HaltsWithinCells m →
      IsRejectingRun (headMachine T) (syncRun (headMachine T) (headPathGraph m hm))) := by
  classical
  have hf0 : IsFaithfulAt T hm 0 T.initCfg := by
    refine ⟨rfl, hm, fun i ↦ ⟨⟨0, by have := headBase_ge_six T; omega⟩, false,
      headPath_step1 T hm i⟩, ?_⟩
    rw [headWeight_eq]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show syncRun (headMachine T) (headPathGraph m hm) (1 + 0) i =
      syncRun (headMachine T) (headPathGraph m hm) 1 (headPathV hm i) from rfl,
      headPath_step1 T hm i, headContrib_tape]
    simp
  constructor
  · -- Case 1: `T.HaltsWithinCells m`.
    intro hhalts
    obtain ⟨n, hn_lt, hhalt_n, hbound⟩ := T.haltsWithinCells_step_bound hhalts
    obtain ⟨c_n, hrun_n, hstep_n⟩ := (T.haltsAt_iff n).mp hhalt_n
    have hbm : n + m < (headBase T) ^ m := by
      have := haltsWithinCells_add_lt_headBase_pow T hm; omega
    have hfaith : ∀ k ≤ n, ∃ c, IsFaithfulAt T hm k c := by
      intro k; induction k with
      | zero => intro _; exact ⟨T.initCfg, hf0⟩
      | succ k ih =>
        intro hk; obtain ⟨c, hfc⟩ := ih (by omega)
        obtain ⟨c', hrc'⟩ := T.run_some_of_le hk hrun_n
        have hsc : T.step c = some c' := by rw [TuringMachine.run_succ, hfc.1] at hrc'; exact hrc'
        have hno_ov : ∀ nu s h d car,
            syncRun (headMachine T) (headPathGraph m hm) (1 + k) ⟨m - 1, by omega⟩ =
              .tape nu s h d car → car = false := by
          intro nu s h d car hst; cases car with
          | false => rfl
          | true =>
            have hge := headBase_pow_le_of_last_carry T hm
              (fun j : Fin m ↦ syncRun (headMachine T) (headPathGraph m hm) (1 + k) j) hst
            rw [hfc.2.2.2] at hge; omega
        exact ⟨c', isFaithfulAt_step T hm hfc hsc (hbound (k + 1) hk c' hrc') hno_ov⟩
    obtain ⟨c, hfc⟩ := hfaith n (le_refl n)
    have hceq : c = c_n := Option.some.inj (hfc.1.symm.trans hrun_n)
    subst hceq
    have hdel_none : T.delta c.state (c.tape c.head) = none := by
      rw [TuringMachine.step_eq] at hstep_n
      cases hd : T.delta c.state (c.tape c.head) with
      | none => rfl
      | some _ => rw [hd] at hstep_n; cases hstep_n
    let dig0 (j : Fin m) : Fin (headBase T) := (hfc.2.2.1 j).choose
    let car0 (j : Fin m) : Bool := (hfc.2.2.1 j).choose_spec.choose
    have hcell0 : ∀ j : Fin m,
        syncRun (headMachine T) (headPathGraph m hm) (1 + n) j =
          .tape (j.val : ZMod 3) (c.tape j.val)
            (if j.val = c.head then some c.state else none) (dig0 j) (car0 j) :=
      fun j ↦ (hfc.2.2.1 j).choose_spec.choose_spec
    have hnum0 : ∀ j : Fin m, ∀ nu s h d car,
        syncRun (headMachine T) (headPathGraph m hm) (1 + n) j = .tape nu s h d car →
        nu = (j.val : ZMod 3) := by
      intro j nu s h d car hj; rw [hcell0 j] at hj; exact (HeadState.tape.inj hj).1.symm
    have hcar0_last : car0 ⟨m - 1, by omega⟩ = false := by
      cases hc : car0 ⟨m - 1, by omega⟩ with
      | false => rfl
      | true =>
        have hge := headBase_pow_le_of_last_carry T hm
          (fun j : Fin m ↦ syncRun (headMachine T) (headPathGraph m hm) (1 + n) j)
          (by rw [hcell0, hc])
        rw [hfc.2.2.2] at hge; omega
    have hprop : ∀ r < m,
        (∀ i : Fin m, syncRun (headMachine T) (headPathGraph m hm) (1 + n + 1 + r) i = .accept ∨
          ∃ s d car, syncRun (headMachine T) (headPathGraph m hm) (1 + n + 1 + r) i =
            .tape (i.val : ZMod 3) s none d car) ∧
        headWeight T (fun i : Fin m ↦ syncRun (headMachine T) (headPathGraph m hm)
          (1 + n + 1 + r) i) ≤ n + 1 + r ∧
        (∀ i : Fin m, (i.val ≤ c.head + r ∧ c.head ≤ i.val + r) →
          syncRun (headMachine T) (headPathGraph m hm) (1 + n + 1 + r) i = .accept) := by
      intro r; induction r with
      | zero =>
        intro _; rw [Nat.add_zero]
        have hstep1 : ∀ i : Fin m,
            syncRun (headMachine T) (headPathGraph m hm) (1 + n + 1) i =
              if i.val = c.head then .accept
              else
                let inc : Bool := if _h : i.val = 0 then true else car0 ⟨i.val - 1, by omega⟩
                let dc := headTickDigit T (dig0 i) inc
                .tape (i.val : ZMod 3) (c.tape i.val) none dc.1 dc.2 := by
          intro i; rw [hp_succ, hcell0 i, headMachine_delta_tape]
          have hna : ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm)
              (syncRun (headMachine T) (headPathGraph m hm) (1 + n)) i .accept).val := by
            intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
            rw [hcell0 w] at hw; cases hw
          have hnr : ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm)
              (syncRun (headMachine T) (headPathGraph m hm) (1 + n)) i .reject).val := by
            intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
            rw [hcell0 w] at hw; cases hw
          have hprev_iff : headHasPrevTape T (nbhdCount (headMachine T) (headPathGraph m hm)
              (syncRun (headMachine T) (headPathGraph m hm) (1 + n)) i) (i.val : ZMod 3) ↔
              0 < i.val := by
            rw [headPath_hasPrev_iff T hm _ hnum0 i]
            exact ⟨fun ⟨hi, _⟩ ↦ hi, fun hi ↦ ⟨hi, _, _, _, _, hcell0 ⟨i.val - 1, by omega⟩⟩⟩
          have hnext_iff : headHasNextTape T (nbhdCount (headMachine T) (headPathGraph m hm)
              (syncRun (headMachine T) (headPathGraph m hm) (1 + n)) i) (i.val : ZMod 3) ↔
              i.val + 1 < m := by
            rw [headPath_hasNext_iff T hm _ hnum0 i]
            exact ⟨fun ⟨hi, _⟩ ↦ hi, fun hi ↦ ⟨hi, _, _, _, _, hcell0 ⟨i.val + 1, hi⟩⟩⟩
          have hnot_ov : ¬ (car0 i = true ∧ ¬ headHasNextTape T
              (nbhdCount (headMachine T) (headPathGraph m hm)
                (syncRun (headMachine T) (headPathGraph m hm) (1 + n)) i) (i.val : ZMod 3)) := by
            rintro ⟨hc, hnn⟩; rw [hnext_iff] at hnn
            have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only []; omega)
            rw [hieq, hcar0_last] at hc; cases hc
          simp only [hna, hnr, hnot_ov, ↓reduceIte]
          by_cases hih : i.val = c.head
          · simp only [hih, ↓reduceIte, hdel_none]
          · have hnoL : ¬ ∃ q', headIncomingLeft T (nbhdCount (headMachine T) (headPathGraph m hm)
                (syncRun (headMachine T) (headPathGraph m hm) (1 + n)) i) (i.val : ZMod 3) q' := by
              rintro ⟨q', hL⟩
              obtain ⟨hi, s, q, d, car, γ', hw, hd⟩ :=
                (headPath_incomingLeft_iff T hm _ hnum0 i q').mp hL
              rw [hcell0 ⟨i.val - 1, by omega⟩] at hw
              obtain ⟨_, hs, hq, _, _⟩ := HeadState.tape.inj hw
              by_cases he : i.val - 1 = c.head
              · simp only [he, ↓reduceIte, Option.some.injEq] at hq
                subst hs; subst hq; dsimp only [] at hd; rw [he, hdel_none] at hd; cases hd
              · simp only [he, ↓reduceIte] at hq; cases hq
            have hnoR : ¬ ∃ q', headIncomingRight T (nbhdCount (headMachine T) (headPathGraph m hm)
                (syncRun (headMachine T) (headPathGraph m hm) (1 + n)) i) (i.val : ZMod 3) q' := by
              rintro ⟨q', hR⟩
              obtain ⟨hi, s, q, d, car, γ', hw, hd⟩ :=
                (headPath_incomingRight_iff T hm _ hnum0 i q').mp hR
              rw [hcell0 ⟨i.val + 1, hi⟩] at hw
              obtain ⟨_, hs, hq, _, _⟩ := HeadState.tape.inj hw
              by_cases he : i.val + 1 = c.head
              · simp only [he, ↓reduceIte, Option.some.injEq] at hq
                subst hs; subst hq; dsimp only [] at hd; rw [he, hdel_none] at hd; cases hd
              · simp only [he, ↓reduceIte] at hq; cases hq
            have hinc_eq :
                decide (¬ headHasPrevTape T (nbhdCount (headMachine T) (headPathGraph m hm)
                  (syncRun (headMachine T) (headPathGraph m hm) (1 + n)) i) (i.val : ZMod 3) ∨
                  headPrevCarry T (nbhdCount (headMachine T) (headPathGraph m hm)
                  (syncRun (headMachine T) (headPathGraph m hm) (1 + n)) i) (i.val : ZMod 3)) =
                (if h : i.val = 0 then true else car0 ⟨i.val - 1, by omega⟩) := by
              have hpcar : headPrevCarry T (nbhdCount (headMachine T) (headPathGraph m hm)
                  (syncRun (headMachine T) (headPathGraph m hm) (1 + n)) i) (i.val : ZMod 3) ↔
                  ∃ hi : 0 < i.val, car0 ⟨i.val - 1, by omega⟩ = true := by
                rw [headPath_prevCarry_iff T hm _ hnum0 i]; constructor
                · rintro ⟨hi, s, h, d, hw⟩; rw [hcell0 ⟨i.val - 1, by omega⟩] at hw
                  exact ⟨hi, (HeadState.tape.inj hw).2.2.2.2⟩
                · rintro ⟨hi, hc⟩
                  exact ⟨hi, _, _, _, by rw [hcell0 ⟨i.val - 1, by omega⟩, hc]⟩
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte]
                rw [decide_eq_true_iff]; exact Or.inl (by rw [← hi0, hprev_iff, hi0]; omega)
              · have hipos : 0 < i.val := by omega
                simp only [hi0, ↓reduceDIte]
                cases hc : car0 ⟨i.val - 1, by omega⟩ with
                | true =>
                  rw [decide_eq_true_iff]; exact Or.inr (hpcar.mpr ⟨hipos, hc⟩)
                | false =>
                  rw [decide_eq_false_iff_not]
                  rintro (hnp | hpc)
                  · exact hnp (hprev_iff.mpr hipos)
                  · obtain ⟨_, hct⟩ := hpcar.mp hpc; rw [hc] at hct; cases hct
            simp only [hih, hnoL, hnoR, hinc_eq, ↓reduceIte, ↓reduceDIte]
        refine ⟨fun i ↦ ?_, ?_, fun i hi ↦ ?_⟩
        · rw [hstep1 i]
          by_cases hih : i.val = c.head
          · simp only [hih, ↓reduceIte]; exact Or.inl trivial
          · simp only [hih, ↓reduceIte]; exact Or.inr ⟨_, _, _, rfl⟩
        · rw [headWeight_eq]
          have hle_term : ∀ i : Fin m,
              headContrib T (syncRun (headMachine T) (headPathGraph m hm) (1 + n + 1) i) *
                (headBase T) ^ i.val ≤
              ((dig0 i).val + if _h : i.val = 0 then 1 else (car0 ⟨i.val - 1, by omega⟩).toNat) *
                (headBase T) ^ i.val := by
            intro i; rw [hstep1 i]
            by_cases hih : i.val = c.head
            · simp only [hih, ↓reduceIte, headContrib_accept, Nat.zero_mul, Nat.zero_le]
            · simp only [hih, ↓reduceIte, headContrib_tape, headTickDigit_val]
              by_cases hi0 : i.val = 0 <;> simp only [hi0, ↓reduceDIte, Bool.toNat_true, le_refl]
          have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle_term i
          simp_rw [Nat.add_mul] at hsum
          rw [Finset.sum_add_distrib,
            sum_carry_shift (headBase T) hm (fun j ↦ (car0 j).toNat) (by rw [hcar0_last]; rfl)]
            at hsum
          have hprev_w : headWeight T (fun i : Fin m ↦
              syncRun (headMachine T) (headPathGraph m hm) (1 + n) i) =
              (∑ i : Fin m, (dig0 i).val * (headBase T) ^ i.val) +
              (∑ i : Fin m, headBase T * (car0 i).toNat * (headBase T) ^ i.val) := by
            rw [headWeight_eq, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hcell0 i, headContrib_tape, Nat.add_mul]
          have := hfc.2.2.2; omega
        · have heq : i.val = c.head := by omega
          rw [hstep1 i]; simp only [heq, ↓reduceIte]
      | succ r ihr =>
        intro hr; obtain ⟨ih_st, ih_wt, ih_acc⟩ := ihr (by omega)
        rw [show 1 + n + 1 + (r + 1) = (1 + n + 1 + r) + 1 by omega]
        set prev := syncRun (headMachine T) (headPathGraph m hm) (1 + n + 1 + r)
        have hnum_r : ∀ j : Fin m, ∀ nu s h d car, prev j = .tape nu s h d car →
            nu = (j.val : ZMod 3) := by
          intro j nu s h d car hj
          rcases ih_st j with ha | ⟨_, _, _, ht⟩
          · rw [ha] at hj; cases hj
          · rw [ht] at hj; exact (HeadState.tape.inj hj).1.symm
        let dig_r (j : Fin m) : ℕ := match prev j with | .tape _ _ _ d _ => d.val | _ => 0
        let car_r (j : Fin m) : ℕ := match prev j with | .tape _ _ _ _ c => c.toNat | _ => 0
        have hcar_r_last : car_r ⟨m - 1, by omega⟩ = 0 := by
          dsimp only [car_r]
          rcases ih_st ⟨m - 1, by omega⟩ with ha | ⟨s, d, car, ht⟩
          · rw [ha]
          · rw [ht]; cases car with
            | false => rfl
            | true =>
              have hge := headBase_pow_le_of_last_carry T hm (fun j : Fin m ↦ prev j) ht; omega
        have hstep_r : ∀ i : Fin m,
            (syncRun (headMachine T) (headPathGraph m hm) ((1 + n + 1 + r) + 1) i = .accept ∨
              ∃ s d car, syncRun (headMachine T) (headPathGraph m hm) ((1 + n + 1 + r) + 1) i =
                .tape (i.val : ZMod 3) s none d car) ∧
            headContrib T (syncRun (headMachine T) (headPathGraph m hm) ((1 + n + 1 + r) + 1) i) ≤
              dig_r i + if _h : i.val = 0 then 1 else car_r ⟨i.val - 1, by omega⟩ := by
          intro i
          rcases ih_st i with ha | ⟨s, d, car, ht⟩
          · have hacc' : syncRun (headMachine T) (headPathGraph m hm) ((1 + n + 1 + r) + 1) i =
                .accept := headMachine_accept_stay T _ ha _ (by omega)
            rw [hacc', headContrib_accept]; exact ⟨Or.inl rfl, Nat.zero_le _⟩
          · rw [hp_succ_eq T hm (rfl : prev = _), ht, headMachine_delta_tape]
            have hnr : ¬ 0 < (nbhdCount (headMachine T)
                (headPathGraph m hm) prev i .reject).val := by
              intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
              rcases ih_st w with ha | ⟨_, _, _, ht'⟩
              · rw [ha] at hw; cases hw
              · rw [ht'] at hw; cases hw
            by_cases hacc_nb :
                0 < (nbhdCount (headMachine T) (headPathGraph m hm) prev i .accept).val
            · simp only [hacc_nb, ↓reduceIte, headContrib_accept]
              exact ⟨Or.inl trivial, Nat.zero_le _⟩
            · have hno_ov : ¬ (car = true ∧ ¬ headHasNextTape T
                  (nbhdCount (headMachine T) (headPathGraph m hm) prev i) (i.val : ZMod 3)) := by
                rintro ⟨hc, hnn⟩; rw [headPath_hasNext_iff T hm prev hnum_r i] at hnn
                by_cases hlt : i.val + 1 < m
                · rcases ih_st ⟨i.val + 1, hlt⟩ with ha | ⟨s', d', c', ht'⟩
                  · exact hacc_nb ((nbhdCount_pos_iff _ _ _ _ _).mpr
                      ⟨⟨i.val + 1, hlt⟩, Or.inl rfl, ha⟩)
                  · exact hnn ⟨hlt, s', none, d', c', ht'⟩
                · have hieq : i = ⟨m - 1, by omega⟩ :=
                    Fin.ext (by have := i.isLt; dsimp only []; omega)
                  have : car_r ⟨m - 1, by omega⟩ = 1 := by
                    dsimp only [car_r]; rw [← hieq, ht, hc]; rfl
                  omega
              have hnoL : ¬ ∃ q', headIncomingLeft T
                  (nbhdCount (headMachine T) (headPathGraph m hm) prev i) (i.val : ZMod 3) q' := by
                rintro ⟨q', hL⟩
                obtain ⟨_, _, _, _, _, _, hw, _⟩ :=
                  (headPath_incomingLeft_iff T hm prev hnum_r i q').mp hL
                rcases ih_st ⟨i.val - 1, by omega⟩ with ha | ⟨_, _, _, ht'⟩
                · rw [ha] at hw; cases hw
                · rw [ht'] at hw; cases (HeadState.tape.inj hw).2.2.1
              have hnoR : ¬ ∃ q', headIncomingRight T
                  (nbhdCount (headMachine T) (headPathGraph m hm) prev i) (i.val : ZMod 3) q' := by
                rintro ⟨q', hR⟩
                obtain ⟨hi, _, _, _, _, _, hw, _⟩ :=
                  (headPath_incomingRight_iff T hm prev hnum_r i q').mp hR
                rcases ih_st ⟨i.val + 1, hi⟩ with ha | ⟨_, _, _, ht'⟩
                · rw [ha] at hw; cases hw
                · rw [ht'] at hw; cases (HeadState.tape.inj hw).2.2.1
              simp only [hacc_nb, hnr, hno_ov, hnoL, hnoR, ↓reduceIte, ↓reduceDIte]
              refine ⟨Or.inr ⟨_, _, _, rfl⟩, ?_⟩
              rw [headContrib_tape, headTickDigit_val]
              have hdig : dig_r i = d.val := by dsimp only [dig_r]; rw [ht]
              rw [hdig]; apply Nat.add_le_add_left
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte]
                exact Bool.toNat_le _
              · simp only [hi0, ↓reduceDIte]
                have hprev_tape : headHasPrevTape T
                    (nbhdCount (headMachine T) (headPathGraph m hm) prev i) (i.val : ZMod 3) := by
                  rw [headPath_hasPrev_iff T hm prev hnum_r i]
                  rcases ih_st ⟨i.val - 1, by omega⟩ with ha | ⟨s', d', c', ht'⟩
                  · exfalso; exact hacc_nb ((nbhdCount_pos_iff _ _ _ _ _).mpr
                      ⟨⟨i.val - 1, by omega⟩, Or.inr (by dsimp only []; omega), ha⟩)
                  · exact ⟨by omega, s', none, d', c', ht'⟩
                by_cases hpc : headPrevCarry T
                    (nbhdCount (headMachine T) (headPathGraph m hm) prev i) (i.val : ZMod 3)
                · obtain ⟨_, _, _, _, hw⟩ := (headPath_prevCarry_iff T hm prev hnum_r i).mp hpc
                  have h1 : car_r ⟨i.val - 1, by omega⟩ = 1 := by
                    dsimp only [car_r]; rw [hw]; rfl
                  rw [h1]; exact Bool.toNat_le _
                · have hdec : decide (¬ headHasPrevTape T
                      (nbhdCount (headMachine T) (headPathGraph m hm) prev i) (i.val : ZMod 3) ∨
                      headPrevCarry T (nbhdCount (headMachine T) (headPathGraph m hm) prev i)
                      (i.val : ZMod 3)) = false := by
                    rw [decide_eq_false_iff_not]
                    rintro (hnp | hp)
                    · exact hnp hprev_tape
                    · exact hpc hp
                  rw [hdec]; simp
        refine ⟨fun i ↦ (hstep_r i).1, ?_, fun i hi ↦ ?_⟩
        · rw [headWeight_eq]
          have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
            Nat.mul_le_mul_right ((headBase T) ^ i.val) (hstep_r i).2
          simp_rw [Nat.add_mul] at hsum
          rw [Finset.sum_add_distrib, sum_carry_shift (headBase T) hm car_r hcar_r_last] at hsum
          have hprev_w : headWeight T (fun i : Fin m ↦ prev i) =
              (∑ i : Fin m, dig_r i * (headBase T) ^ i.val) +
              (∑ i : Fin m, headBase T * car_r i * (headBase T) ^ i.val) := by
            rw [headWeight_eq, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            cases hi : prev i
            · simp only [dig_r, car_r, hi, headContrib_init, Nat.zero_mul, Nat.mul_zero,
                Nat.add_zero]
            · simp only [dig_r, car_r, hi, headContrib_tape, Nat.add_mul]
            · simp only [dig_r, car_r, hi, headContrib_accept, Nat.zero_mul, Nat.mul_zero,
                Nat.add_zero]
            · simp only [dig_r, car_r, hi, headContrib_reject, Nat.zero_mul, Nat.mul_zero,
                Nat.add_zero]
          omega
        · by_cases hold : i.val ≤ c.head + r ∧ c.head ≤ i.val + r
          · exact headMachine_accept_stay T _ (ih_acc i hold) _ (by omega)
          · rcases ih_st i with ha | ⟨s, d, car, ht⟩
            · exact headMachine_accept_stay T _ ha _ (by omega)
            · rw [hp_succ_eq T hm (rfl : prev = _), ht, headMachine_delta_tape]
              have hacc_nb :
                  0 < (nbhdCount (headMachine T) (headPathGraph m hm) prev i .accept).val := by
                refine (nbhdCount_pos_iff _ _ _ (headPathV hm i) _).mpr ?_
                have hcm := hfc.2.1
                by_cases hlt : i.val < c.head
                · exact ⟨⟨i.val + 1, by omega⟩, Or.inl rfl,
                    ih_acc ⟨i.val + 1, by omega⟩ (by dsimp only []; omega)⟩
                · exact ⟨headPathV hm ⟨i.val - 1, by omega⟩,
                    (headPathGraph_adj_iff hm i ⟨i.val - 1, by omega⟩).mpr
                      (Or.inr (by dsimp only []; omega)),
                    ih_acc ⟨i.val - 1, by omega⟩ (by dsimp only []; omega)⟩
              simp only [hacc_nb, ↓reduceIte]
    have hall := (hprop (m - 1) (by omega)).2.2
    rw [isAcceptingRun_iff]
    refine ⟨1 + n + 1 + (m - 1), fun t ht i ↦ ?_⟩
    rw [headMachine_mem_accept_iff]
    exact headMachine_accept_stay T _ (hall i (by have := i.isLt; have := hfc.2.1; omega)) t ht
  · -- Case 2: `¬ T.HaltsWithinCells m`.
    intro hnohalt
    have hex_stop : ∃ k : ℕ, ¬ ∃ c, IsFaithfulAt T hm k c := by
      by_contra hall; push Not at hall
      obtain ⟨c1, hfc1⟩ := hall (2 * (headBase T) ^ m)
      obtain ⟨c2, hfc2⟩ := hall (2 * (headBase T) ^ m + 1)
      have hcar_true : ∃ d, syncRun (headMachine T) (headPathGraph m hm)
          (1 + 2 * (headBase T) ^ m) ⟨m - 1, by omega⟩ =
          .tape (((m - 1 : ℕ) : ZMod 3)) (c1.tape (m - 1))
            (if m - 1 = c1.head then some c1.state else none) d true := by
        obtain ⟨d, car, hst⟩ := hfc1.2.2.1 ⟨m - 1, by omega⟩
        cases car with
        | true => exact ⟨d, hst⟩
        | false =>
          have hlt := headWeight_lt_two_mul_pow T hm
            (fun j : Fin m ↦ syncRun (headMachine T) (headPathGraph m hm)
              (1 + 2 * (headBase T) ^ m) j)
            (fun nu s h d' c' h' ↦ by rw [hst] at h'; exact (HeadState.tape.inj h').2.2.2.2.symm)
          rw [hfc1.2.2.2] at hlt; omega
      obtain ⟨d, hst⟩ := hcar_true
      have hnum1 : ∀ j : Fin m, ∀ nu s h d' car',
          syncRun (headMachine T) (headPathGraph m hm) (1 + 2 * (headBase T) ^ m) j =
            .tape nu s h d' car' → nu = (j.val : ZMod 3) := by
        intro j nu s h d' car' hj
        obtain ⟨_, _, hj0⟩ := hfc1.2.2.1 j; rw [hj0] at hj; exact (HeadState.tape.inj hj).1.symm
      have hrej : syncRun (headMachine T) (headPathGraph m hm)
          (1 + (2 * (headBase T) ^ m + 1)) ⟨m - 1, by omega⟩ = .reject := by
        rw [show 1 + (2 * (headBase T) ^ m + 1) = (1 + 2 * (headBase T) ^ m) + 1 by omega,
          hp_succ, hst, headMachine_delta_tape]
        have hna : ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm)
            (syncRun (headMachine T) (headPathGraph m hm) (1 + 2 * (headBase T) ^ m))
            ⟨m - 1, by omega⟩ .accept).val := by
          intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
          obtain ⟨_, _, hw0⟩ := hfc1.2.2.1 w; rw [hw0] at hw; cases hw
        have hnr : ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm)
            (syncRun (headMachine T) (headPathGraph m hm) (1 + 2 * (headBase T) ^ m))
            ⟨m - 1, by omega⟩ .reject).val := by
          intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
          obtain ⟨_, _, hw0⟩ := hfc1.2.2.1 w; rw [hw0] at hw; cases hw
        have hnn : ¬ headHasNextTape T (nbhdCount (headMachine T) (headPathGraph m hm)
            (syncRun (headMachine T) (headPathGraph m hm) (1 + 2 * (headBase T) ^ m))
            ⟨m - 1, by omega⟩) (((m - 1 : ℕ) : ZMod 3)) := by
          rw [headPath_hasNext_iff T hm _ hnum1 ⟨m - 1, by omega⟩]
          rintro ⟨hlt, _⟩; dsimp only [] at hlt; omega
        simp only [hna, hnr, hnn, not_false_eq_true, and_self, ↓reduceIte]
      obtain ⟨_, _, h2t⟩ := hfc2.2.2.1 ⟨m - 1, by omega⟩
      rw [hrej] at h2t; cases h2t
    let k_stop := @Nat.find (fun k ↦ ¬ ∃ c, IsFaithfulAt T hm k c) (Classical.decPred _) hex_stop
    have hk_stop_not : ¬ ∃ c, IsFaithfulAt T hm k_stop c :=
      @Nat.find_spec (fun k ↦ ¬ ∃ c, IsFaithfulAt T hm k c) (Classical.decPred _) hex_stop
    have hk_stop_pos : 1 ≤ k_stop := by
      by_contra hlt; have hk0 : k_stop = 0 := by omega
      rw [hk0] at hk_stop_not; exact hk_stop_not ⟨T.initCfg, hf0⟩
    set k₀ : ℕ := k_stop - 1
    have hk_eq : k_stop = k₀ + 1 := by omega
    have hfaith_le : ∀ j ≤ k₀, ∃ c, IsFaithfulAt T hm j c := by
      intro j hj; by_contra hnot
      exact @Nat.find_min (fun k ↦ ¬ ∃ c, IsFaithfulAt T hm k c)
        (Classical.decPred _) hex_stop j (by omega) hnot
    obtain ⟨c₀, hfc₀⟩ := hfaith_le k₀ (le_refl k₀)
    have hbound_k₀ : ∀ j ≤ k₀, ∀ c, T.run j = some c → c.head < m := by
      intro j hj c hrc; obtain ⟨cj, hfcj⟩ := hfaith_le j hj
      have : c = cj := Option.some.inj (hrc.symm.trans hfcj.1); subst this; exact hfcj.2.1
    have hstep₀ : ∃ c₁, T.step c₀ = some c₁ := by
      cases hs : T.step c₀ with
      | some c₁ => exact ⟨c₁, rfl⟩
      | none =>
        exfalso
        exact hnohalt ((T.haltsWithinCells_iff m).mpr
          ⟨k₀, (T.haltsAt_iff k₀).mpr ⟨c₀, hfc₀.1, hs⟩, hbound_k₀⟩)
    obtain ⟨c₁, hc₁⟩ := hstep₀
    set t_rej : ℕ := 1 + k₀ + 1
    have hwave : ∀ r < m,
        (∀ i : Fin m, m - 1 - r ≤ i.val →
          syncRun (headMachine T) (headPathGraph m hm) (t_rej + r) i = .reject) ∧
        (∀ i : Fin m, i.val < m - 1 - r →
          ∃ s h d car, syncRun (headMachine T) (headPathGraph m hm) (t_rej + r) i =
            .tape (i.val : ZMod 3) s h d car) ∧
        ((∀ i : Fin m, i.val < m - 1 - r → ∀ nu s h d car,
            syncRun (headMachine T) (headPathGraph m hm) (t_rej + r) i = .tape nu s h d car →
            h = none) ∨
          ∃ c, T.run (k₀ + 1 + r) = some c ∧
            (∀ j ≤ k₀ + 1 + r, ∀ c', T.run j = some c' → c'.head < m) ∧
            c.head < m - 1 - r ∧
            ∀ i : Fin m, i.val < m - 1 - r →
              ∃ d car, syncRun (headMachine T) (headPathGraph m hm) (t_rej + r) i =
                .tape (i.val : ZMod 3) (c.tape i.val)
                  (if i.val = c.head then some c.state else none) d car) := by
      intro r; induction r with
      | zero =>
        intro _; rw [Nat.add_zero, Nat.sub_zero]
        let dig0 (j : Fin m) : Fin (headBase T) := (hfc₀.2.2.1 j).choose
        let car0 (j : Fin m) : Bool := (hfc₀.2.2.1 j).choose_spec.choose
        have hcell0 : ∀ j : Fin m,
            syncRun (headMachine T) (headPathGraph m hm) (1 + k₀) j =
              .tape (j.val : ZMod 3) (c₀.tape j.val)
                (if j.val = c₀.head then some c₀.state else none) (dig0 j) (car0 j) :=
          fun j ↦ (hfc₀.2.2.1 j).choose_spec.choose_spec
        have hnum0 : ∀ j : Fin m, ∀ nu s h d car,
            syncRun (headMachine T) (headPathGraph m hm) (1 + k₀) j = .tape nu s h d car →
            nu = (j.val : ZMod 3) := by
          intro j nu s h d car hj; rw [hcell0 j] at hj; exact (HeadState.tape.inj hj).1.symm
        have hlast_rej : syncRun (headMachine T) (headPathGraph m hm) t_rej
            ⟨m - 1, by omega⟩ = .reject := by
          have hreason : m ≤ c₁.head ∨ car0 ⟨m - 1, by omega⟩ = true := by
            by_contra hne; push Not at hne
            have hno_ov : ∀ nu s h d car,
                syncRun (headMachine T) (headPathGraph m hm) (1 + k₀) ⟨m - 1, by omega⟩ =
                  .tape nu s h d car → car = false := by
              intro nu s h d car hst; rw [hcell0 ⟨m - 1, by omega⟩] at hst
              have hc := (HeadState.tape.inj hst).2.2.2.2
              cases car with
              | false => rfl
              | true => exact (hne.2 hc).elim
            exact hk_stop_not
              ⟨c₁, by rw [hk_eq]; exact isFaithfulAt_step T hm hfc₀ hc₁ hne.1 hno_ov⟩
          rw [show t_rej = (1 + k₀) + 1 from rfl, hp_succ,
            hcell0 ⟨m - 1, by omega⟩, headMachine_delta_tape]
          have hna : ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm)
              (syncRun (headMachine T) (headPathGraph m hm) (1 + k₀))
              ⟨m - 1, by omega⟩ .accept).val := by
            intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
            rw [hcell0 w] at hw; cases hw
          have hnr : ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm)
              (syncRun (headMachine T) (headPathGraph m hm) (1 + k₀))
              ⟨m - 1, by omega⟩ .reject).val := by
            intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
            rw [hcell0 w] at hw; cases hw
          have hnn : ¬ headHasNextTape T (nbhdCount (headMachine T) (headPathGraph m hm)
              (syncRun (headMachine T) (headPathGraph m hm) (1 + k₀))
              ⟨m - 1, by omega⟩) (((m - 1 : ℕ) : ZMod 3)) := by
            rw [headPath_hasNext_iff T hm _ hnum0 ⟨m - 1, by omega⟩]
            rintro ⟨hlt, _⟩; dsimp only [] at hlt; omega
          simp only [hna, hnr, hnn, not_false_eq_true, and_true, ↓reduceIte]
          rcases hreason with hge | hcar
          · by_cases hct : car0 ⟨m - 1, by omega⟩ = true
            · simp only [hct, ↓reduceIte]
            · have hc₁' := hc₁; rw [TuringMachine.step_eq] at hc₁'
              cases hdel : T.delta c₀.state (c₀.tape c₀.head) with
              | none => rw [hdel] at hc₁'; cases hc₁'
              | some res =>
                rcases res with ⟨q', γ', dir⟩; rw [hdel, Option.some.injEq] at hc₁'
                have hhd_last : m - 1 = c₀.head ∧ dir = .right := by
                  rw [← hc₁'] at hge; cases dir with
                  | left => dsimp only [] at hge; have := hfc₀.2.1; omega
                  | right => dsimp only [] at hge; have := hfc₀.2.1; exact ⟨by omega, rfl⟩
                simp only [hhd_last.1, hhd_last.2, hdel, ↓reduceIte, ite_self]
          · simp only [hcar, ↓reduceIte]
        have hlt_step : ∀ i : Fin m, i.val < m - 1 →
            ∃ d car, syncRun (headMachine T) (headPathGraph m hm) t_rej i =
              .tape (i.val : ZMod 3) (c₁.tape i.val)
                (if i.val = c₁.head then some c₁.state else none) d car := by
          intro i hilt; rw [show t_rej = (1 + k₀) + 1 from rfl, hp_succ]
          refine ⟨_, _, headPath_tm_cell_step T hm (le_refl m)
            (syncRun (headMachine T) (headPathGraph m hm) (1 + k₀)) c₀ c₁ hc₁ hfc₀.2.1 hnum0 dig0
            car0 (fun j _ ↦ hcell0 j) i i.isLt ?_ ?_ (Or.inl (by omega))⟩
          · intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
            rw [hcell0 w] at hw; cases hw
          · intro h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
            rw [hcell0 w] at hw; cases hw
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ let ⟨d, car, hst⟩ := hlt_step i hi; ⟨_, _, d, car, hst⟩,
          ?_⟩
        · have hieq : i = ⟨m - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only []; omega)
          rw [hieq]; exact hlast_rej
        · by_cases hhd1 : c₁.head < m - 1
          · right
            have hrun1 : T.run (k₀ + 1) = some c₁ := by
              rw [TuringMachine.run_succ, hfc₀.1]; exact hc₁
            refine ⟨c₁, hrun1, fun j hj c' hrc' ↦ ?_, hhd1, hlt_step⟩
            by_cases hjk : j ≤ k₀
            · exact hbound_k₀ j hjk c' hrc'
            · have hjeq : j = k₀ + 1 := by omega
              rw [hjeq, hrun1, Option.some.injEq] at hrc'; rw [← hrc']; omega
          · left; intro i hi nu s h d car hst
            obtain ⟨_, _, hst0⟩ := hlt_step i hi; rw [hst0] at hst
            have hh := (HeadState.tape.inj hst).2.2.1
            have hne : i.val ≠ c₁.head := by omega
            simp only [hne, ↓reduceIte] at hh; exact hh.symm
      | succ r ihr =>
        intro hr; obtain ⟨ih_rej, ih_tape, ih_mode⟩ := ihr (by omega)
        rw [show t_rej + (r + 1) = (t_rej + r) + 1 by omega]
        set prev := syncRun (headMachine T) (headPathGraph m hm) (t_rej + r)
        have hnum_r : ∀ j : Fin m, ∀ nu s h d car, prev j = .tape nu s h d car →
            nu = (j.val : ZMod 3) := by
          intro j nu s h d car hj
          by_cases hge : m - 1 - r ≤ j.val
          · rw [ih_rej j hge] at hj; cases hj
          · obtain ⟨_, _, _, _, ht⟩ := ih_tape j (by omega)
            rw [ht] at hj; exact (HeadState.tape.inj hj).1.symm
        have hna_all : ∀ i : Fin m,
            ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm) prev i .accept).val := by
          intro i h; obtain ⟨w, _, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
          by_cases hge : m - 1 - r ≤ w.val
          · rw [ih_rej w hge] at hw; cases hw
          · obtain ⟨_, _, _, _, ht⟩ := ih_tape w (by omega)
            rw [ht] at hw; cases hw
        have hrej_new : ∀ i : Fin m, m - 1 - (r + 1) ≤ i.val →
            syncRun (headMachine T) (headPathGraph m hm) ((t_rej + r) + 1) i = .reject := by
          intro i hi
          by_cases hge : m - 1 - r ≤ i.val
          · exact headMachine_reject_stay T _ (ih_rej i hge) _ (by omega)
          · obtain ⟨s, h, d, car, ht⟩ := ih_tape i (by omega)
            rw [hp_succ_eq T hm (rfl : prev = _), ht, headMachine_delta_tape]
            have hnr : 0 < (nbhdCount (headMachine T) (headPathGraph m hm) prev i .reject).val :=
              (nbhdCount_pos_iff _ _ _ _ _).mpr
                ⟨⟨i.val + 1, by omega⟩, Or.inl rfl,
                  ih_rej ⟨i.val + 1, by omega⟩ (by dsimp only []; omega)⟩
            simp only [hna_all i, hnr, ↓reduceIte]
        have hnr_lt : ∀ i : Fin m, i.val < m - 1 - (r + 1) →
            ¬ 0 < (nbhdCount (headMachine T) (headPathGraph m hm) prev i .reject).val := by
          intro i hi h; obtain ⟨w, ha, hw⟩ := (nbhdCount_pos_iff _ _ _ _ _).mp h
          have hwlt : w.val < m - 1 - r := by rcases ha with h1 | h1 <;> omega
          obtain ⟨_, _, _, _, ht⟩ := ih_tape w hwlt
          rw [ht] at hw; cases hw
        rcases ih_mode with hgone | ⟨c, hrun_c, hbound_c, hhd_c, hcell_c⟩
        · have hstay_gone : ∀ i : Fin m, i.val < m - 1 - (r + 1) →
              ∃ s d car, syncRun (headMachine T) (headPathGraph m hm) ((t_rej + r) + 1) i =
                .tape (i.val : ZMod 3) s none d car := by
            intro i hi; obtain ⟨s, h, d, car, ht⟩ := ih_tape i (by omega)
            have hh : h = none := hgone i (by omega) _ s h d car ht; subst hh
            rw [hp_succ_eq T hm (rfl : prev = _), ht, headMachine_delta_tape]
            have hnext_t : headHasNextTape T
                (nbhdCount (headMachine T) (headPathGraph m hm) prev i) (i.val : ZMod 3) := by
              rw [headPath_hasNext_iff T hm prev hnum_r i]
              obtain ⟨s', h', d', c', ht'⟩ :=
                ih_tape ⟨i.val + 1, by omega⟩ (by dsimp only []; omega)
              exact ⟨by omega, s', h', d', c', ht'⟩
            have hnoL : ¬ ∃ q', headIncomingLeft T
                (nbhdCount (headMachine T) (headPathGraph m hm) prev i) (i.val : ZMod 3) q' := by
              rintro ⟨q', hL⟩
              obtain ⟨_, s', q', d', c', _, hw, _⟩ :=
                (headPath_incomingLeft_iff T hm prev hnum_r i q').mp hL
              have hcontra := hgone ⟨i.val - 1, by omega⟩ (by dsimp only []; omega)
                _ s' (some q') d' c' hw
              cases hcontra
            have hnoR : ¬ ∃ q', headIncomingRight T
                (nbhdCount (headMachine T) (headPathGraph m hm) prev i) (i.val : ZMod 3) q' := by
              rintro ⟨q', hR⟩
              obtain ⟨hin, s', q', d', c', _, hw, _⟩ :=
                (headPath_incomingRight_iff T hm prev hnum_r i q').mp hR
              have hcontra := hgone ⟨i.val + 1, hin⟩ (by dsimp only []; omega)
                _ s' (some q') d' c' hw
              cases hcontra
            simp only [hna_all i, hnr_lt i hi, hnext_t, not_true_eq_false, and_false, hnoL, hnoR,
              ↓reduceIte, ↓reduceDIte]
            exact ⟨_, _, _, rfl⟩
          refine ⟨hrej_new, fun i hi ↦ let ⟨s, d, car, h⟩ := hstay_gone i hi; ⟨s, none, d, car, h⟩,
            Or.inl fun i hi nu s h d car hst ↦ ?_⟩
          obtain ⟨_, _, _, h0⟩ := hstay_gone i hi; rw [h0] at hst
          exact (HeadState.tape.inj hst).2.2.1.symm
        · have hstep_c : ∃ c', T.step c = some c' := by
            cases hs : T.step c with
            | some c' => exact ⟨c', rfl⟩
            | none =>
              exfalso
              exact hnohalt ((T.haltsWithinCells_iff m).mpr
                ⟨k₀ + 1 + r, (T.haltsAt_iff _).mpr ⟨c, hrun_c, hs⟩, hbound_c⟩)
          obtain ⟨c', hc'⟩ := hstep_c
          let dig_c (j : Fin m) : Fin (headBase T) :=
            if hj : j.val < m - 1 - r then (hcell_c j hj).choose
            else ⟨0, by have := headBase_ge_six T; omega⟩
          let car_c (j : Fin m) : Bool :=
            if hj : j.val < m - 1 - r then (hcell_c j hj).choose_spec.choose else false
          have hpref_c : ∀ j : Fin m, j.val < m - 1 - r →
              prev j = .tape (j.val : ZMod 3) (c.tape j.val)
                (if j.val = c.head then some c.state else none) (dig_c j) (car_c j) := by
            intro j hj; simp only [dig_c, car_c, hj, ↓reduceDIte]
            exact (hcell_c j hj).choose_spec.choose_spec
          have hlt_step : ∀ i : Fin m, i.val < m - 1 - (r + 1) →
              ∃ d car, syncRun (headMachine T) (headPathGraph m hm) ((t_rej + r) + 1) i =
                .tape (i.val : ZMod 3) (c'.tape i.val)
                  (if i.val = c'.head then some c'.state else none) d car := by
            intro i hi; rw [hp_succ]
            exact ⟨_, _, headPath_tm_cell_step T hm (by omega : m - 1 - r ≤ m) prev c c' hc'
              hhd_c hnum_r dig_c car_c hpref_c i (by omega) (hna_all i) (hnr_lt i hi)
              (Or.inl (by omega))⟩
          refine ⟨hrej_new, fun i hi ↦ let ⟨d, car, h⟩ := hlt_step i hi; ⟨_, _, d, car, h⟩, ?_⟩
          by_cases hhd' : c'.head < m - 1 - (r + 1)
          · right
            have hrun' : T.run (k₀ + 1 + (r + 1)) = some c' := by
              rw [show k₀ + 1 + (r + 1) = (k₀ + 1 + r) + 1 by omega,
                TuringMachine.run_succ, hrun_c]
              exact hc'
            refine ⟨c', hrun', fun j hj c'' hrc'' ↦ ?_, hhd', hlt_step⟩
            by_cases hjold : j ≤ k₀ + 1 + r
            · exact hbound_c j hjold c'' hrc''
            · have hjeq : j = k₀ + 1 + (r + 1) := by omega
              rw [hjeq, hrun', Option.some.injEq] at hrc''; rw [← hrc'']; omega
          · left; intro i hi nu s h d car hst
            obtain ⟨_, _, h0⟩ := hlt_step i hi; rw [h0] at hst
            have hh := (HeadState.tape.inj hst).2.2.1
            have hne : i.val ≠ c'.head := by omega
            simp only [hne, ↓reduceIte] at hh; exact hh.symm
    have hall := (hwave (m - 1) (by omega)).1
    rw [isRejectingRun_iff]
    refine ⟨t_rej + (m - 1), fun t ht i ↦ ?_⟩
    rw [headMachine_mem_reject_iff]
    exact headMachine_reject_stay T _ (hall i (by omega)) t ht

/-! ### Exported Restricted Head-Simulation Automata -/

/-- Restrict a restricted automaton to a subclass `C' ⊆ C`. -/
def RestrictedAutomaton.restrictSubset {Λ : Type*} {C C' : Set (LabelledGraph.{u} Λ)}
    (A : RestrictedAutomaton.{u} Λ C) (hsub : C' ⊆ C) : RestrictedAutomaton.{u} Λ C' where
  Q := A.Q
  machine := A.machine
  scheduler := A.scheduler
  consistent := (isConsistentOn_iff _ _ _).mpr fun G hG ↦
    (isConsistentOn_iff _ _ _).mp A.consistent G (hsub hG)

/-- `restrictSubset` preserves the automaton class. -/
theorem RestrictedAutomaton.restrictSubset_inClass {Λ : Type*} {C C' : Set (LabelledGraph.{u} Λ)}
    (A : RestrictedAutomaton.{u} Λ C) (hsub : C' ⊆ C) {cls : AutomatonClass}
    (h : A.InClass cls) : (A.restrictSubset hsub).InClass cls := by
  rw [RestrictedAutomaton.inClass_iff] at h ⊢; exact h

/-- Language of `restrictSubset` is `C' ∩ A.language`. -/
theorem RestrictedAutomaton.restrictSubset_language {Λ : Type*} {C C' : Set (LabelledGraph.{u} Λ)}
    (A : RestrictedAutomaton.{u} Λ C) (hsub : C' ⊆ C) :
    (A.restrictSubset hsub).language = C' ∩ A.language := by
  ext G
  simp only [Set.mem_inter_iff, RestrictedAutomaton.mem_language_iff,
    RestrictedAutomaton.accepts_iff, RestrictedAutomaton.restrictSubset]
  exact ⟨fun ⟨hC', h⟩ ↦ ⟨hC', hsub hC', h⟩, fun ⟨hC', _, h⟩ ↦ ⟨hC', h⟩⟩

/-- `da$f` restricted automaton simulating `T` on all `NQLG` graphs (`main.tex:283, 309`). -/
noncomputable def headAutNQLG (T : TuringMachine.{uQ, uΓ}) :
    RestrictedAutomaton.{u} (ZMod 3) { G | IsNQLG G } where
  Q := ULift.{u} (HeadState T.toFin)
  machine := (headMachine T.toFin).uliftQ.{0, u, 0}
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G hG
    rcases (isNQLG_iff G).mp hG with ⟨m, hm, layer, hlab, hedge, hpred, hsucc⟩
    have hbisim := headMachine_nqlg_bisim T.toFin hm layer hlab hedge hpred hsucc
    rw [syncRun_eq_inducedRun, DistributedMachine.uliftQ_isAcceptingRun_iff,
      DistributedMachine.uliftQ_isRejectingRun_iff, ← syncRun_eq_inducedRun]
    by_cases hh : T.toFin.HaltsWithinCells m
    · left
      rcases (isAcceptingRun_iff _ _).mp ((headMachine_path_spec T.toFin hm).1 hh) with ⟨I, hI⟩
      exact (isAcceptingRun_iff _ _).mpr
        ⟨I, fun t ht v ↦ by rw [hbisim t v]; exact hI t ht (headPathV hm (layer v))⟩
    · right
      rcases (isRejectingRun_iff _ _).mp ((headMachine_path_spec T.toFin hm).2 hh) with ⟨I, hI⟩
      exact (isRejectingRun_iff _ _).mpr
        ⟨I, fun t ht v ↦ by rw [hbisim t v]; exact hI t ht (headPathV hm (layer v))⟩

/-- `headAutNQLG T` belongs to `da$f` (hence also `dA$f`) and accepts an `m`-layer NQLG iff
`T.HaltsWithinCells m`. -/
theorem headAutNQLG_spec (T : TuringMachine.{uQ, uΓ}) :
    (headAutNQLG.{u} T).InClass ⟨.exist, .halt, .sync, .weak⟩ ∧
    (∀ (G : LabelledGraph.{u} (ZMod 3)) (m : ℕ) (_ : 1 ≤ m) (layer : G.V → Fin m),
      (∀ v : G.V, G.label v = ((layer v).val : ZMod 3)) →
      (∀ u w : G.V, G.graph.Adj u w →
        (layer u).val + 1 = (layer w).val ∨ (layer w).val + 1 = (layer u).val) →
      (∀ v : G.V, 0 < (layer v).val →
        ∃ u : G.V, G.graph.Adj v u ∧ (layer u).val + 1 = (layer v).val) →
      (∀ v : G.V, (layer v).val + 1 < m →
        ∃ w : G.V, G.graph.Adj v w ∧ (layer v).val + 1 = (layer w).val) →
      (G ∈ (headAutNQLG.{u} T).language ↔ T.HaltsWithinCells m)) := by
  refine ⟨?_, ?_⟩
  · rw [RestrictedAutomaton.inClass_iff]
    dsimp only [headAutNQLG]
    rw [DistributedMachine.uliftQ_matchesClass_iff]
    exact ⟨headMachine_matchesClass T.toFin, rfl⟩
  · intro G m hm layer hlab hedge hpred hsucc
    have hG : IsNQLG G := (isNQLG_iff G).mpr ⟨m, hm, layer, hlab, hedge, hpred, hsucc⟩
    have hbisim := headMachine_nqlg_bisim T.toFin hm layer hlab hedge hpred hsucc
    rw [RestrictedAutomaton.mem_language_iff,
      RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) rfl]
    simp only [Set.mem_ofPred_eq, hG, true_and, headAutNQLG]
    rw [syncRun_eq_inducedRun, DistributedMachine.uliftQ_isAcceptingRun_iff,
      ← syncRun_eq_inducedRun, ← T.toFin_haltsWithinCells_iff m]
    constructor
    · intro hacc; by_contra hno
      have hrej := (headMachine_path_spec T.toFin hm).2 hno
      rcases (isAcceptingRun_iff _ _).mp hacc with ⟨I₁, hI₁⟩
      rcases (isRejectingRun_iff _ _).mp hrej with ⟨I₂, hI₂⟩
      obtain ⟨v⟩ := G.connected.nonempty
      have h1 := hI₁ (max I₁ I₂) (le_max_left _ _) v
      have h2 := hI₂ (max I₁ I₂) (le_max_right _ _) (headPathV hm (layer v))
      rw [hbisim] at h1
      exact Set.disjoint_left.mp (headMachine T.toFin).disjoint_accept_reject h1 h2
    · intro hh
      rcases (isAcceptingRun_iff _ _).mp ((headMachine_path_spec T.toFin hm).1 hh) with ⟨I, hI⟩
      exact (isAcceptingRun_iff _ _).mpr
        ⟨I, fun t ht v ↦ by rw [hbisim t v]; exact hI t ht (headPathV hm (layer v))⟩

private theorem isNLG_subset_isNQLG :
    { G : LabelledGraph.{u} (ZMod 3) | IsNLG G } ⊆ { G | IsNQLG G } :=
  fun _ h ↦ h.isNQLG

/-- `DA$f` restricted automaton simulating `T` on all `NLG` graphs. -/
noncomputable def headAutNLG (T : TuringMachine.{uQ, uΓ}) :
    RestrictedAutomaton.{u} (ZMod 3) { G | IsNLG G } :=
  ((headAutNQLG.{u} T).restrictSubset isNLG_subset_isNQLG).existToCount
    ((headAutNQLG.{u} T).restrictSubset_inClass isNLG_subset_isNQLG (headAutNQLG_spec.{u} T).1)

/-- `headAutNLG T` belongs to `DA$f` and accepts an `m`-node NLG iff `T.HaltsWithinCells m`. -/
theorem headAutNLG_spec (T : TuringMachine.{uQ, uΓ}) :
    (headAutNLG.{u} T).InClass ⟨.count, .stable, .sync, .weak⟩ ∧
    (∀ (G : LabelledGraph.{u} (ZMod 3)) (m : ℕ) (_ : 1 ≤ m) (e : Fin m ≃ G.V),
      (∀ i j : Fin m, G.graph.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      (∀ i : Fin m, G.label (e i) = (i.val : ZMod 3)) →
      (G ∈ (headAutNLG.{u} T).language ↔ T.HaltsWithinCells m)) := by
  refine ⟨RestrictedAutomaton.haltToStable_inClass _
      (RestrictedAutomaton.existToCount_inClass _ _), ?_⟩
  intro G m hm e hadj hlab
  have hNLG : IsNLG G := (isNLG_iff G).mpr ⟨m, hm, e, hadj, hlab⟩
  rw [headAutNLG, RestrictedAutomaton.existToCount_language,
    RestrictedAutomaton.restrictSubset_language, Set.mem_inter_iff]
  simp only [Set.mem_ofPred_eq, hNLG, true_and]
  refine (headAutNQLG_spec.{u} T).2 G m hm e.symm ?_ ?_ ?_ ?_
  · intro v; simpa only [Equiv.apply_symm_apply] using hlab (e.symm v)
  · intro u w hwu
    exact (hadj (e.symm u) (e.symm w)).mp (by simpa only [Equiv.apply_symm_apply] using hwu)
  · intro v hv
    refine ⟨e ⟨(e.symm v).val - 1, by omega⟩, ?_, by simp only [Equiv.symm_apply_apply]; omega⟩
    have h1 := (hadj (e.symm v) ⟨(e.symm v).val - 1, by omega⟩).mpr
      (Or.inr (by dsimp only []; omega))
    simpa only [Equiv.apply_symm_apply] using h1
  · intro v hv
    refine ⟨e ⟨(e.symm v).val + 1, hv⟩, ?_, by simp only [Equiv.symm_apply_apply]⟩
    have h1 := (hadj (e.symm v) ⟨(e.symm v).val + 1, hv⟩).mpr (Or.inl rfl)
    simpa only [Equiv.apply_symm_apply] using h1

/-- Counting-bound-`2` label-pulled-back copy of `headMachine T` on `SFLabel`. -/
private noncomputable def headMachineSF (T : TuringMachine.{uQ, uΓ}) :
    DistributedMachine SFLabel (HeadState T) where
  beta := 2
  beta_pos := by omega
  finiteQ := headState_finite T
  init l := (headMachine T).init l.1
  delta q N := (headMachine T).delta q fun q' ↦
    ⟨min (N q').val (headMachine T).beta, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  accept := (headMachine T).accept
  reject := (headMachine T).reject
  disjoint_accept_reject := (headMachine T).disjoint_accept_reject

private theorem headMachineSF_syncRun (T : TuringMachine.{uQ, uΓ})
    (G : LabelledGraph.{u} SFLabel) (t : ℕ) (v : G.V) :
    syncRun (headMachineSF T) G t v = syncRun (headMachine T) (G.mapLabel Prod.fst) t v := by
  have hβ1 : (headMachine T).beta = 1 :=
    (machineMatchesDet_exist_iff _).mp
      ((machineMatchesClass_iff _ _ _).mp (headMachine_matchesClass T)).1
  induction t generalizing v with
  | zero =>
    rw [syncRun_zero]
    have h0 : syncRun (headMachine T) (G.mapLabel Prod.fst) 0 v =
        (headMachine T).init ((G.mapLabel Prod.fst).label v) :=
      syncRun_zero (headMachine T) (G.mapLabel Prod.fst) v
    rw [h0]; rfl
  | succ t ih =>
    have hstep1 : syncRun (headMachineSF T) G (t + 1) v =
        (headMachineSF T).delta (syncRun (headMachineSF T) G t v)
          (nbhdCount (headMachineSF T) G (syncRun (headMachineSF T) G t) v) :=
      syncRun_succ (headMachineSF T) G t v
    have hstep2 : syncRun (headMachine T) (G.mapLabel Prod.fst) (t + 1) v =
        (headMachine T).delta (syncRun (headMachine T) (G.mapLabel Prod.fst) t v)
          (nbhdCount (headMachine T) (G.mapLabel Prod.fst)
            (syncRun (headMachine T) (G.mapLabel Prod.fst) t) v) :=
      syncRun_succ (headMachine T) (G.mapLabel Prod.fst) t v
    rw [hstep1, hstep2, ih v]
    change (headMachine T).delta _ _ = (headMachine T).delta _ _
    congr 1; funext q'; apply Fin.ext
    have hnb2 : (nbhdCount (headMachine T) (G.mapLabel Prod.fst)
        (syncRun (headMachine T) (G.mapLabel Prod.fst) t) v q').val =
        min (Nat.card { w : (G.mapLabel Prod.fst).V //
          (G.mapLabel Prod.fst).graph.Adj v w ∧
            syncRun (headMachine T) (G.mapLabel Prod.fst) t w = q' }) (headMachine T).beta :=
      nbhdCount_val (headMachine T) (G.mapLabel Prod.fst) _ v q'
    simp only [nbhdCount_val, hnb2]
    have hcard : Nat.card { w : G.V // G.graph.Adj v w ∧ syncRun (headMachineSF T) G t w = q' } =
        Nat.card { w : (G.mapLabel Prod.fst).V //
          (G.mapLabel Prod.fst).graph.Adj v w ∧
            syncRun (headMachine T) (G.mapLabel Prod.fst) t w = q' } := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ ?_)
      rw [LabelledGraph.mapLabel_adj, ih w]
    change min (min _ 2) (headMachine T).beta = min _ (headMachine T).beta
    rw [hcard, min_assoc, min_eq_right (by omega : (headMachine T).beta ≤ 2)]

/-- `Da$f` restricted automaton simulating `T` on all `SFNLG` graphs. -/
noncomputable def headAutSFNLG (T : TuringMachine.{uQ, uΓ}) :
    RestrictedAutomaton.{u} SFLabel { G | IsSFNLG G } where
  Q := ULift.{u} (HeadState T.toFin)
  machine := (headMachineSF T.toFin).uliftQ.{0, u, 0}
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G hG
    rw [syncRun_eq_inducedRun, DistributedMachine.uliftQ_isAcceptingRun_iff,
      DistributedMachine.uliftQ_isRejectingRun_iff, ← syncRun_eq_inducedRun]
    have hrun : ∀ t v, syncRun (headMachineSF T.toFin) G t v =
        syncRun (headMachine T.toFin) (G.mapLabel Prod.fst) t v :=
      headMachineSF_syncRun T.toFin G
    have hNQLG : IsNQLG (G.mapLabel Prod.fst) := ((isSFNLG_iff G).mp hG).isNQLG
    rcases (isNQLG_iff _).mp hNQLG with ⟨m, hm, layer, hlab, hedge, hpred, hsucc⟩
    have hbisim := headMachine_nqlg_bisim T.toFin hm layer hlab hedge hpred hsucc
    by_cases hh : T.toFin.HaltsWithinCells m
    · left
      rcases (isAcceptingRun_iff _ _).mp ((headMachine_path_spec T.toFin hm).1 hh) with ⟨I, hI⟩
      exact (isAcceptingRun_iff _ _).mpr
        ⟨I, fun t ht v ↦ by rw [hrun t v, hbisim t v]; exact hI t ht (headPathV hm (layer v))⟩
    · right
      rcases (isRejectingRun_iff _ _).mp ((headMachine_path_spec T.toFin hm).2 hh) with ⟨I, hI⟩
      exact (isRejectingRun_iff _ _).mpr
        ⟨I, fun t ht v ↦ by rw [hrun t v, hbisim t v]; exact hI t ht (headPathV hm (layer v))⟩

/-- `headAutSFNLG T` belongs to `Da$f` and accepts an `m`-node SFNLG iff `T.HaltsWithinCells m`. -/
theorem headAutSFNLG_spec (T : TuringMachine.{uQ, uΓ}) :
    (headAutSFNLG.{u} T).InClass ⟨.count, .halt, .sync, .weak⟩ ∧
    (∀ (G : LabelledGraph.{u} SFLabel) (m : ℕ) (_ : 1 ≤ m) (e : Fin m ≃ G.V),
      (∀ i j : Fin m, G.graph.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      (∀ i : Fin m, (G.label (e i)).1 = (i.val : ZMod 3)) →
      (G ∈ (headAutSFNLG.{u} T).language ↔ T.HaltsWithinCells m)) := by
  refine ⟨?_, ?_⟩
  · rw [RestrictedAutomaton.inClass_iff]
    dsimp only [headAutSFNLG]
    rw [DistributedMachine.uliftQ_matchesClass_iff, machineMatchesClass_iff,
      machineMatchesDet_count_iff, machineMatchesAcc_halt_iff]
    refine ⟨⟨by change 1 < 2; omega, fun q hq N ↦ ?_⟩, rfl⟩
    exact (machineMatchesAcc_halt_iff _).mp
      ((machineMatchesClass_iff _ _ _).mp (headMachine_matchesClass T.toFin)).2 q hq _
  · intro G m hm e hadj hlab
    have hSF : IsSFNLG G := (isSFNLG_iff G).mpr ((isNLG_iff _).mpr ⟨m, hm, e, hadj, hlab⟩)
    rw [RestrictedAutomaton.mem_language_iff,
      RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) rfl]
    simp only [Set.mem_ofPred_eq, hSF, true_and, headAutSFNLG]
    rw [syncRun_eq_inducedRun (headMachineSF T.toFin).uliftQ,
      DistributedMachine.uliftQ_isAcceptingRun_iff, ← syncRun_eq_inducedRun]
    have hmem : G.mapLabel Prod.fst ∈ (headAutNLG.{u} T).language ↔ T.HaltsWithinCells m :=
      (headAutNLG_spec.{u} T).2 (G.mapLabel Prod.fst) m hm e hadj hlab
    rw [← hmem, headAutNLG, RestrictedAutomaton.existToCount_language,
      RestrictedAutomaton.restrictSubset_language, Set.mem_inter_iff]
    simp only [Set.mem_ofPred_eq, (isSFNLG_iff G).mp hSF, true_and]
    rw [RestrictedAutomaton.mem_language_iff,
      RestrictedAutomaton.accepts_iff_of_sync (fair := .weak) rfl]
    simp only [Set.mem_ofPred_eq, ((isSFNLG_iff G).mp hSF).isNQLG, true_and, headAutNQLG]
    rw [syncRun_eq_inducedRun (headMachine T.toFin).uliftQ,
      DistributedMachine.uliftQ_isAcceptingRun_iff, ← syncRun_eq_inducedRun]
    simp only [isAcceptingRun_iff]
    constructor <;> rintro ⟨I, hI⟩ <;> refine ⟨I, fun t ht v ↦ ?_⟩
    · have h1 := hI t ht (v : G.V)
      rw [headMachineSF_syncRun T.toFin G t (v : G.V)] at h1
      exact h1
    · rw [headMachineSF_syncRun T.toFin G t v]; exact hI t ht v

end

end Papers.arxiv_2504_07339
