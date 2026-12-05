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

public import Papers.arxiv_2501_16088.Decomposition
public import Papers.arxiv_2501_16088.Reductions
import Mathlib.Tactic

/-!
# Limit-Average Constancy and Safety Reductions (Figure 2)

This module formalizes the two deep limit-average reductions in Figure 2 (`fig:reductions`,
`main.tex:442,480,529`):

1. **Limit-average constant-function $\to$ `LimInf` universality (`main.tex:529`)**:
   Using Bellman–Ford potential reweighting on the reachable sub-automaton `reachAut A` after
   subtracting `μ = A.maxMeanCycle`, we construct `potReweightAut A` whose transition weights are
   all `≤ 0` and prove `A.IsConstant f ↔ (potReweightAut A).IsUniversal valLimInf 0` for both
   `f = valLimInfAvg` and `f = valLimSupAvg`, together with an ultimately periodic witness
   whenever `A` is not constant.
2. **Limit-average safety $\to$ limit-average constant-function (`main.tex:442,480,529`)**:
   Using the subset-shifted automaton `safeDiffAut A topQ` on `Finset Q × Q` whose weights subtract
   the current safety-closure upper bound `maxTopOf topQ (topQ A.init) S`, we prove
   `IsSafe (A.toProperty f hb) ↔ (safeDiffAut A topQ).IsConstant f` for both `valLimInfAvg` and
   `valLimSupAvg`, together with an ultimately periodic non-safety witness (`main.tex:558,569`).
-/

public section

namespace Papers.arxiv_2501_16088

open Cslib Cslib.ωSequence Filter

variable {Sym Q : Type*}

section ReachableSubautomaton

/-- State space of reachable states of `A`. -/
abbrev ReachState (A : QuantAutomaton Sym Q) := { q : Q // A.Reachable q }

private theorem reachable_step {A : QuantAutomaton Sym Q} {q q' : Q} {a : Sym} {x : ℚ}
    (hq : A.Reachable q) (h : (x, q') ∈ A.trans q a) : A.Reachable q' :=
  Path.single_finish A h ▸ hq.append (Path.single A h) (Path.single_start A h)

/-- Restriction of `A` to its reachable states. -/
noncomputable def reachAut (A : QuantAutomaton Sym Q) : QuantAutomaton Sym (ReachState A) where
  init := ⟨A.init, A.reachable_init⟩
  trans q a := by
    classical
    exact (A.trans q.1 a).attach.image fun p ↦ (p.1.1, ⟨p.1.2, reachable_step q.2 p.2⟩)
  total q a := by
    classical
    obtain ⟨p, hp⟩ := A.total q.1 a
    exact ⟨(p.1, ⟨p.2, reachable_step q.2 hp⟩),
      Finset.mem_image.2 ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩

/-- Initial state of `reachAut A`. -/
@[simp]
theorem reachAut_init (A : QuantAutomaton Sym Q) :
    (reachAut A).init = ⟨A.init, A.reachable_init⟩ := by
  unfold reachAut; rfl

/-- Transition membership of `reachAut A`. -/
theorem mem_reachAut_trans (A : QuantAutomaton Sym Q) (q : ReachState A) (a : Sym) (x : ℚ)
    (q' : ReachState A) :
    (x, q') ∈ (reachAut A).trans q a ↔ (x, q'.1) ∈ A.trans q.1 a := by
  classical
  unfold reachAut
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨y, r, htr, rfl, hst⟩
    have hr : r = q'.1 := congrArg Subtype.val hst
    rwa [← hr]
  · intro htr
    exact ⟨x, q'.1, htr, rfl, Subtype.ext rfl⟩

/-- `reachAut A` has the exact same value as `A` on every word and value function. -/
theorem reachAut_val (A : QuantAutomaton Sym Q) (f : ωSequence ℚ → ℝ) (w : ωSequence Sym) :
    (reachAut A).val f w = A.val f w := by
  have hlift : ∀ ρ : Run A w, ∃ ρR : Run (reachAut A) w, ρR.weights = ρ.weights := by
    intro ρ
    have hreach : ∀ k, A.Reachable (ρ.states k) := fun k ↦ by
      induction k with
      | zero => rw [ρ.init_eq]; exact A.reachable_init
      | succ t ih => exact reachable_step ih (ρ.step t)
    exact ⟨⟨⟨fun k ↦ ⟨ρ.states k, hreach k⟩⟩, ρ.weights,
      by rw [reachAut_init]; exact Subtype.ext ρ.init_eq,
      fun i ↦ (mem_reachAut_trans A _ _ _ _).2 (ρ.step i)⟩, rfl⟩
  have hproj : ∀ ρR : Run (reachAut A) w, ∃ ρ : Run A w, ρ.weights = ρR.weights := fun ρR ↦
    ⟨⟨ρR.states.map Subtype.val, ρR.weights,
      by change (ρR.states 0).1 = A.init; rw [ρR.init_eq, reachAut_init],
      fun i ↦ (mem_reachAut_trans A _ _ _ _).1 (ρR.step i)⟩, rfl⟩
  rw [QuantAutomaton.val_eq_sSup, QuantAutomaton.val_eq_sSup]
  congr 1; ext y
  constructor
  · rintro ⟨ρR, rfl⟩; obtain ⟨ρ, hρ⟩ := hproj ρR; exact ⟨ρ, hρ.symm ▸ rfl⟩
  · rintro ⟨ρ, rfl⟩; obtain ⟨ρR, hρR⟩ := hlift ρ; exact ⟨ρR, hρR ▸ rfl⟩

end ReachableSubautomaton

section BellmanFordPotential

private def addBot : WithBot ℚ → ℚ → WithBot ℚ
  | ⊥, _ => ⊥
  | some x, y => some (x + y)

private theorem addBot_coe (x y : ℚ) :
    addBot (x : WithBot ℚ) y = ((x + y : ℚ) : WithBot ℚ) := rfl

private theorem addBot_mono {a b : WithBot ℚ} (h : a ≤ b) (y : ℚ) :
    addBot a y ≤ addBot b y := by
  cases a with
  | bot => exact bot_le
  | coe x =>
    cases b with
    | bot => exact absurd h (not_le_of_gt (WithBot.bot_lt_coe x))
    | coe z =>
      have hxz : x ≤ z := WithBot.coe_le_coe.1 h
      exact WithBot.coe_le_coe.2 (by linarith)

private theorem exists_mem_of_finset_sup_eq_coe {α : Type*}
    (s : Finset α) (g : α → WithBot ℚ) {r : ℚ} (h : s.sup g = (r : WithBot ℚ)) :
    ∃ x ∈ s, g x = (r : WithBot ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty] at h
    exact absurd h (WithBot.bot_ne_coe)
  | @insert a t ha ih =>
    rw [Finset.sup_insert] at h
    rcases le_total (g a) (t.sup g) with hle | hge
    · rw [sup_eq_right.2 hle] at h
      obtain ⟨x, hx, hgx⟩ := ih h
      exact ⟨x, Finset.mem_insert_of_mem hx, hgx⟩
    · rw [sup_eq_left.2 hge] at h
      exact ⟨a, Finset.mem_insert_self a t, h⟩

private theorem path_nil_len_reach (A : QuantAutomaton Sym Q) (q : ReachState A) :
    (Path.nil (reachAut A) q).length = 0 := by
  rw [← (Path.nil (reachAut A) q).word_length, Path.nil_word]; rfl

private theorem path_nil_tot_reach (A : QuantAutomaton Sym Q) (q : ReachState A) :
    (Path.nil (reachAut A) q).totalWeight = 0 := by
  rw [Path.totalWeight_eq_sum]
  have h0 : (Path.nil (reachAut A) q).weights.length = 0 := by
    rw [Path.weights_length, path_nil_len_reach]
  rw [List.eq_nil_of_length_eq_zero h0]; rfl

/-- Project a path of `reachAut A` to a path of `A` with identical length and total weight. -/
private theorem project_reachPath (A : QuantAutomaton Sym Q) (p : Path (reachAut A)) :
    ∃ pA : Path A, pA.start = p.start.1 ∧ pA.finish = p.finish.1 ∧
      pA.length = p.length ∧ pA.totalWeight = p.totalWeight := by
  have hnil_len : ∀ q : Q, (Path.nil A q).length = 0 := fun q ↦ by
    rw [← (Path.nil A q).word_length, Path.nil_word]; rfl
  have hnil_tot : ∀ q : Q, (Path.nil A q).totalWeight = 0 := fun q ↦ by
    rw [Path.totalWeight_eq_sum]
    have h0 : (Path.nil A q).weights.length = 0 := by rw [Path.weights_length, hnil_len]
    rw [List.eq_nil_of_length_eq_zero h0]; rfl
  have hbuild : ∀ n (hn : n ≤ p.length),
      ∃ pA : Path A, pA.start = p.start.1 ∧ pA.finish = (p.stateAt n hn).1 ∧
        pA.length = n ∧ pA.totalWeight = (p.weights.take n).sum := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨Path.nil A p.start.1, Path.nil_start A _, by rw [Path.nil_finish, Path.stateAt_zero],
        hnil_len _, by rw [hnil_tot, List.take_zero, List.sum_nil]⟩
    | succ k ih =>
      intro hk
      obtain ⟨pA, hAs, hAf, hAl, hAt⟩ := ih (Nat.le_of_succ_le hk)
      have hstep := (mem_reachAut_trans A _ _ _ _).1 (p.step_at hk)
      let sA := Path.single A hstep
      let pA' := pA.append sA (by rw [hAf, Path.single_start])
      refine ⟨pA', by rw [Path.append_start, hAs], by rw [Path.append_finish, Path.single_finish],
        by rw [Path.append_length, hAl, Path.single_length], ?_⟩
      rw [Path.append_totalWeight, hAt, Path.totalWeight_eq_sum, Path.single_weights,
        List.sum_singleton, List.take_succ_eq_append_getElem (by rw [p.weights_length]; exact hk),
        List.sum_append, List.sum_singleton]
  obtain ⟨pA, hAs, hAf, hAl, hAt⟩ := hbuild p.length le_rfl
  refine ⟨pA, hAs, by simpa [Path.stateAt_length] using hAf, hAl, ?_⟩
  rw [hAt, Path.totalWeight_eq_sum, ← p.weights_length, List.take_length]

/-- Lift a path of `A` starting at a reachable state `q.1` to a path of `reachAut A`. -/
private theorem lift_reachPath (A : QuantAutomaton Sym Q) (q : ReachState A) (p : Path A)
    (hstart : p.start = q.1) :
    ∃ pR : Path (reachAut A), pR.start = q ∧ pR.finish.1 = p.finish ∧
      pR.length = p.length ∧ pR.totalWeight = p.totalWeight := by
  have hbuild : ∀ n (hn : n ≤ p.length),
      ∃ pR : Path (reachAut A), pR.start = q ∧ pR.finish.1 = p.stateAt n hn ∧
        pR.length = n ∧ pR.totalWeight = (p.weights.take n).sum := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨Path.nil (reachAut A) q, Path.nil_start _ _,
        by rw [Path.nil_finish, Path.stateAt_zero, hstart], path_nil_len_reach A q,
        by rw [path_nil_tot_reach, List.take_zero, List.sum_nil]⟩
    | succ k ih =>
      intro hk
      obtain ⟨pR, hRs, hRf, hRl, hRt⟩ := ih (Nat.le_of_succ_le hk)
      have hstepA := p.step_at hk
      rw [← hRf] at hstepA
      let nxt : ReachState A := ⟨p.stateAt (k + 1) hk, reachable_step pR.finish.2 hstepA⟩
      have hstepR : (p.weights[k]'(by rw [p.weights_length]; exact hk), nxt) ∈
          (reachAut A).trans pR.finish (p.word[k]'(by rw [p.word_length]; exact hk)) :=
        (mem_reachAut_trans A _ _ _ _).2 hstepA
      let sR := Path.single (reachAut A) hstepR
      let pR' := pR.append sR (by rw [Path.single_start])
      refine ⟨pR', by rw [Path.append_start, hRs], by rw [Path.append_finish, Path.single_finish],
        by rw [Path.append_length, hRl, Path.single_length], ?_⟩
      rw [Path.append_totalWeight, hRt, Path.totalWeight_eq_sum, Path.single_weights,
        List.sum_singleton, List.take_succ_eq_append_getElem (by rw [p.weights_length]; exact hk),
        List.sum_append, List.sum_singleton]
  obtain ⟨pR, hRs, hRf, hRl, hRt⟩ := hbuild p.length le_rfl
  refine ⟨pR, hRs, by simpa [Path.stateAt_length] using hRf, hRl, ?_⟩
  rw [hRt, Path.totalWeight_eq_sum, ← p.weights_length, List.take_length]

/-- Every positive-length cycle in `reachAut A` has shifted total weight `≤ 0` relative to
`μ = A.maxMeanCycle`. -/
private theorem reachAut_cycle_shift_le_zero [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (cyc : Path (reachAut A)) (hclosed : cyc.finish = cyc.start)
    (hpos : 0 < cyc.length) :
    cyc.totalWeight - (cyc.length : ℚ) * A.maxMeanCycle ≤ 0 := by
  obtain ⟨cycA, hcs, hcf, hcl, hct⟩ := project_reachPath A cyc
  rcases (A.reachable_iff _).1 cyc.start.2 with ⟨stemA, hinitA, hfinA⟩
  have hjoinA : stemA.finish = cycA.start := hfinA.trans hcs.symm
  have hclosedA : cycA.finish = cycA.start := by rw [hcf, hclosed, hcs]
  have hposA : 0 < cycA.length := hcl.symm ▸ hpos
  let ρL := lassoRun stemA cycA hinitA hjoinA hclosedA hposA
  have hvalL := (lassoRun_valLimAvg stemA cycA hinitA hjoinA hclosedA hposA).2
  have hle_top : valLimSupAvg ρL.weights ≤ A.topVal valLimSupAvg :=
    le_trans (A.le_val_of_run (valBoundedOn_six A).2.2.2.2.2 ρL)
      (A.botVal_le_val_le_topVal (valBoundedOn_six A).2.2.2.2.2 _).2
  rw [hvalL, (topVal_limitAvg_eq_maxMeanCycle A).2.1] at hle_top
  have hlenR : (0 : ℝ) < (cycA.length : ℝ) := Nat.cast_pos.2 hposA
  have hmul : (cycA.totalWeight : ℝ) ≤ (cycA.length : ℝ) * (A.maxMeanCycle : ℝ) := by
    rwa [div_le_iff₀ hlenR, mul_comm] at hle_top
  have hmulQ : cycA.totalWeight ≤ (cycA.length : ℚ) * A.maxMeanCycle := by
    exact_mod_cast hmul
  rw [hcl, hct] at hmulQ
  linarith

/-- Any path `p` in `reachAut A` can be shortened by cycle erasure to length `< |Q|`
without decreasing `totalWeight - length * μ`. -/
private theorem shorten_reachPath [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (p : Path (reachAut A)) :
    ∃ p' : Path (reachAut A), p'.start = p.start ∧ p'.finish = p.finish ∧
      p'.length < Fintype.card Q ∧
      p.totalWeight - (p.length : ℚ) * A.maxMeanCycle ≤
        p'.totalWeight - (p'.length : ℚ) * A.maxMeanCycle := by
  let μ := A.maxMeanCycle
  suffices h : ∀ n (p : Path (reachAut A)), p.length = n →
      ∃ p' : Path (reachAut A), p'.start = p.start ∧ p'.finish = p.finish ∧
        p'.length < Fintype.card Q ∧
        p.totalWeight - (p.length : ℚ) * μ ≤ p'.totalWeight - (p'.length : ℚ) * μ from
    h p.length p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp
    by_cases hlt : p.length < Fintype.card Q
    · exact ⟨p, rfl, rfl, hlt, le_rfl⟩
    · push Not at hlt
      have hcard : Fintype.card Q < Fintype.card (Fin (p.length + 1)) := by
        simp; omega
      obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (p.length + 1) ↦ (p.stateAt k.1 (Nat.lt_succ_iff.1 k.2)).1) hcard
      have hij_eq' : p.stateAt i.1 (Nat.lt_succ_iff.1 i.2) =
          p.stateAt j.1 (Nat.lt_succ_iff.1 j.2) := Subtype.ext hij_eq
      have hlt_ij : ∃ (a b : ℕ) (hab : a < b) (hb : b ≤ p.length),
          p.stateAt a (by omega) = p.stateAt b hb := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with h1 | h2
        · exact ⟨i.1, j.1, h1, Nat.lt_succ_iff.1 j.2, hij_eq'⟩
        · exact ⟨j.1, i.1, h2, Nat.lt_succ_iff.1 i.2, hij_eq'.symm⟩
      rcases hlt_ij with ⟨a, b, hab, hb, hst_eq⟩
      let p1 := p.take a (by omega)
      let pd := p.drop a (by omega)
      have hba : b - a ≤ pd.length := by rw [Path.drop_length]; omega
      let cyc := pd.take (b - a) hba
      let p2 := pd.drop (b - a) hba
      have hcyc_start : cyc.start = p.stateAt a (by omega) := by
        rw [Path.take_start, Path.drop_start]
      have hcyc_fin : cyc.finish = p.stateAt b hb := by
        rw [Path.take_finish, Path.stateAt_drop]
        exact p.stateAt_congr _ hb (by omega)
      have hcyc_closed : cyc.finish = cyc.start := by rw [hcyc_fin, hcyc_start, hst_eq]
      have hcyc_pos : 0 < cyc.length := by rw [Path.take_length]; omega
      have hcyc_le : cyc.totalWeight - (cyc.length : ℚ) * μ ≤ 0 :=
        reachAut_cycle_shift_le_zero A cyc hcyc_closed hcyc_pos
      have hp_eq1 : p1.append pd (by simp [p1, pd]) = p := p.take_append_drop a (by omega)
      have hpd_eq : cyc.append p2 (by simp [cyc, p2]) = pd := pd.take_append_drop (b - a) hba
      have htot_p : p.totalWeight = p1.totalWeight + cyc.totalWeight + p2.totalWeight := by
        rw [← hp_eq1, Path.append_totalWeight, ← hpd_eq, Path.append_totalWeight]; ring
      have hlen_p : p.length = p1.length + cyc.length + p2.length := by
        rw [← hp_eq1, Path.append_length, ← hpd_eq, Path.append_length]; omega
      have hp2_start : p2.start = p1.finish := by
        rw [Path.drop_start, Path.stateAt_drop, Path.take_finish]
        exact (p.stateAt_congr _ hb (by omega)).trans hst_eq.symm
      let p_short := p1.append p2 hp2_start.symm
      have hsh_len : p_short.length < n := by
        rw [Path.append_length]; omega
      have hsh_wt : p.totalWeight - (p.length : ℚ) * μ ≤
          p_short.totalWeight - (p_short.length : ℚ) * μ := by
        rw [htot_p, hlen_p, Path.append_totalWeight, Path.append_length]
        push_cast
        linarith
      obtain ⟨p', hs', hf', hl', hw'⟩ := ih p_short.length hsh_len p_short rfl
      refine ⟨p', ?_, ?_, hl', le_trans hsh_wt hw'⟩
      · rw [hs', Path.append_start, Path.take_start]
      · rw [hf', Path.append_finish, Path.drop_finish, Path.drop_finish]

/-- Bellman–Ford DP table on `reachAut A` for shifted weights `x - μ`. -/
noncomputable def bfVal [Fintype Sym] [Fintype Q] [Nonempty Sym] (A : QuantAutomaton Sym Q)
    (μ : ℚ) : ℕ → ReachState A → WithBot ℚ
  | 0, q => by
    classical
    exact if q.1 = A.init then ((0 : ℚ) : WithBot ℚ) else ⊥
  | k + 1, q' => by
    classical
    exact max (bfVal A μ k q') (Finset.univ.sup fun q : ReachState A ↦ Finset.univ.sup fun a : Sym ↦
      ((reachAut A).trans q a).sup fun p ↦
        if p.2 = q' then addBot (bfVal A μ k q) (p.1 - μ) else ⊥)

private theorem bfVal_ge_of_path [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (μ : ℚ) :
    ∀ k (p : Path (reachAut A)), p.start = (reachAut A).init → p.length ≤ k →
      ((p.totalWeight - (p.length : ℚ) * μ : ℚ) : WithBot ℚ) ≤ bfVal A μ k p.finish := by
  classical
  intro k
  induction k with
  | zero =>
    intro p hstart hlen
    have hlen0 : p.length = 0 := Nat.eq_zero_of_le_zero hlen
    have hfin : p.finish = (reachAut A).init := by
      rw [← p.stateAt_length, p.stateAt_congr le_rfl (Nat.zero_le _) hlen0, p.stateAt_zero, hstart]
    have htot0 : p.totalWeight = 0 := by
      rw [Path.totalWeight_eq_sum]
      have hw0 : p.weights.length = 0 := by rw [p.weights_length, hlen0]
      rw [List.eq_nil_of_length_eq_zero hw0]; rfl
    rw [hfin, hlen0, htot0]
    simp [bfVal]
  | succ k ih =>
    intro p hstart hlen
    by_cases hle : p.length ≤ k
    · exact le_trans (ih p hstart hle) (le_max_left _ _)
    · have hlen_eq : p.length = k + 1 := by omega
      have hk_le : k ≤ p.length := by omega
      let p0 := p.take k hk_le
      let d := p.drop k hk_le
      have hp0_start : p0.start = (reachAut A).init := by rw [Path.take_start, hstart]
      have hp0_len : p0.length ≤ k := by rw [Path.take_length]
      have ih0 := ih p0 hp0_start hp0_len
      have hd_len : d.length = 1 := by rw [Path.drop_length]; omega
      have hd_pos : 0 < d.length := by omega
      have hstep := d.step_at (i := 0) hd_pos
      let x := d.weights[0]'(by rw [d.weights_length]; exact hd_pos)
      let a := d.word[0]'(by rw [d.word_length]; exact hd_pos)
      have hd_st0 : d.stateAt 0 (le_of_lt hd_pos) = p0.finish := by
        rw [Path.stateAt_zero, Path.drop_start, Path.take_finish]
      have hd_st1 : d.stateAt 1 hd_pos = p.finish := by
        rw [d.stateAt_congr hd_pos le_rfl hd_len.symm, Path.stateAt_length, Path.drop_finish]
      rw [hd_st0, hd_st1] at hstep
      have htot_eq : p.totalWeight = p0.totalWeight + x := by
        have hdrop := p.take_append_drop k hk_le
        have hd_tot : d.totalWeight = x := by
          rw [Path.totalWeight_eq_sum]
          have hdl : d.weights.length = 1 := by rw [d.weights_length, hd_len]
          have hdw : d.weights = [x] := by
            apply List.ext_getElem
            · simp [hdl]
            · intro j hj1 _
              have hj0 : j = 0 := by omega
              subst hj0; rfl
          rw [hdw, List.sum_singleton]
        rw [← hdrop, Path.append_totalWeight]
        exact congrArg (p0.totalWeight + ·) hd_tot
      have hshift_eq : p.totalWeight - (p.length : ℚ) * μ =
          (p0.totalWeight - (p0.length : ℚ) * μ) + (x - μ) := by
        rw [htot_eq, hlen_eq, Path.take_length]; push_cast; ring
      have h1 : ((p.totalWeight - (p.length : ℚ) * μ : ℚ) : WithBot ℚ) ≤
          addBot (bfVal A μ k p0.finish) (x - μ) := by
        rw [hshift_eq, ← addBot_coe]
        exact addBot_mono ih0 (x - μ)
      refine le_trans h1 (le_trans ?_ (le_max_right _ _))
      refine le_trans ?_ (Finset.le_sup (f := fun q : ReachState A ↦
        Finset.univ.sup fun a : Sym ↦ ((reachAut A).trans q a).sup fun tr ↦
          if tr.2 = p.finish then addBot (bfVal A μ k q) (tr.1 - μ) else ⊥)
        (Finset.mem_univ p0.finish))
      refine le_trans ?_ (Finset.le_sup (f := fun a : Sym ↦
        ((reachAut A).trans p0.finish a).sup fun tr ↦
          if tr.2 = p.finish then addBot (bfVal A μ k p0.finish) (tr.1 - μ) else ⊥)
        (Finset.mem_univ a))
      have hle_tr := Finset.le_sup (f := fun tr : ℚ × ReachState A ↦
        if tr.2 = p.finish then addBot (bfVal A μ k p0.finish) (tr.1 - μ) else ⊥) hstep
      simpa using hle_tr

private theorem bfVal_witness [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (μ : ℚ) :
    ∀ k (q : ReachState A) (r : ℚ), bfVal A μ k q = (r : WithBot ℚ) →
      ∃ p : Path (reachAut A), p.start = (reachAut A).init ∧ p.finish = q ∧
        p.length ≤ k ∧ p.totalWeight - (p.length : ℚ) * μ = r := by
  classical
  intro k
  induction k with
  | zero =>
    intro q r h
    dsimp [bfVal] at h
    split_ifs at h with hq
    · have hr0 : (0 : ℚ) = r := WithBot.coe_inj.1 h
      have hq_eq : q = (reachAut A).init := Subtype.ext hq
      subst hq_eq
      refine ⟨Path.nil (reachAut A) (reachAut A).init, Path.nil_start _ _, Path.nil_finish _ _,
        by rw [path_nil_len_reach], ?_⟩
      rw [path_nil_tot_reach, path_nil_len_reach, ← hr0]; simp
    · exact absurd h WithBot.bot_ne_coe
  | succ k ih =>
    intro q' r h
    dsimp [bfVal] at h
    rcases le_total (bfVal A μ k q') _ with hle | hge
    · rw [max_eq_right hle] at h
      obtain ⟨q, _, hq⟩ := exists_mem_of_finset_sup_eq_coe Finset.univ _ h
      obtain ⟨a, _, ha⟩ := exists_mem_of_finset_sup_eq_coe Finset.univ _ hq
      obtain ⟨tr, htr, hval⟩ := exists_mem_of_finset_sup_eq_coe ((reachAut A).trans q a) _ ha
      split_ifs at hval with htr2
      · cases hbf : bfVal A μ k q with
        | bot => rw [hbf] at hval; exact absurd hval WithBot.bot_ne_coe
        | coe r0 =>
          rw [hbf, addBot_coe] at hval
          have hr_eq : r0 + (tr.1 - μ) = r := WithBot.coe_inj.1 hval
          obtain ⟨p0, h0s, h0f, h0l, h0t⟩ := ih q r0 hbf
          have hstep : (tr.1, q') ∈ (reachAut A).trans q a := htr2 ▸ htr
          let s := Path.single (reachAut A) hstep
          let p := p0.append s (by rw [h0f, Path.single_start])
          refine ⟨p, by rw [Path.append_start, h0s], by rw [Path.append_finish, Path.single_finish],
            by rw [Path.append_length, Path.single_length]; omega, ?_⟩
          rw [Path.append_totalWeight, Path.append_length, Path.single_length]
          have hs_tot : s.totalWeight = tr.1 := by
            rw [Path.totalWeight_eq_sum, Path.single_weights, List.sum_singleton]
          rw [hs_tot]; push_cast; linarith
      · exact absurd hval WithBot.bot_ne_coe
    · rw [max_eq_left hge] at h
      obtain ⟨p, hs, hf, hl, ht⟩ := ih q' r h
      exact ⟨p, hs, hf, Nat.le_succ_of_le hl, ht⟩

/-- Bellman–Ford potential on `ReachState A` making all shifted weights `≤ 0`. -/
noncomputable def bfPotential [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (q : ReachState A) : ℚ :=
  (bfVal A A.maxMeanCycle (Fintype.card Q - 1) q).unbotD 0

/-- Fundamental Bellman–Ford potential inequality: on every reachable transition `(x, q')` of
`reachAut A`, `x - A.maxMeanCycle + bfPotential A q - bfPotential A q' ≤ 0`. -/
theorem bfPotential_step_le [Fintype Sym] [Fintype Q] [Nonempty Sym] (A : QuantAutomaton Sym Q)
    {q q' : ReachState A} {a : Sym} {x : ℚ} (htr : (x, q') ∈ (reachAut A).trans q a) :
    x - A.maxMeanCycle + bfPotential A q - bfPotential A q' ≤ 0 := by
  let N := Fintype.card Q - 1
  have hcard_pos : 0 < Fintype.card Q := Fintype.card_pos_iff.2 ⟨A.init⟩
  have hne : ∀ s : ReachState A, bfVal A A.maxMeanCycle N s ≠ ⊥ := fun s ↦ by
    rcases (A.reachable_iff _).1 s.2 with ⟨pA, hinitA, hfinA⟩
    obtain ⟨pR, hRs, hRf, _, _⟩ := lift_reachPath A (reachAut A).init pA hinitA
    have hRf_eq : pR.finish = s := Subtype.ext (hRf.trans hfinA)
    obtain ⟨p', hs', hf', hl', _⟩ := shorten_reachPath A pR
    have hle := bfVal_ge_of_path A A.maxMeanCycle N p' (hs'.trans hRs) (by omega)
    rw [hf', hRf_eq] at hle
    intro hbot
    rw [hbot] at hle
    exact not_le_of_gt (WithBot.bot_lt_coe _) hle
  have hcoe_q : bfVal A A.maxMeanCycle N q = ((bfPotential A q : ℚ) : WithBot ℚ) := by
    cases hq : bfVal A A.maxMeanCycle N q with
    | bot => exact absurd hq (hne q)
    | coe r => unfold bfPotential; simp [N, hq]
  have hcoe_q' : bfVal A A.maxMeanCycle N q' = ((bfPotential A q' : ℚ) : WithBot ℚ) := by
    cases hq' : bfVal A A.maxMeanCycle N q' with
    | bot => exact absurd hq' (hne q')
    | coe r => unfold bfPotential; simp [N, hq']
  obtain ⟨p, hps, hpf, _, hpt⟩ := bfVal_witness A A.maxMeanCycle N q (bfPotential A q) hcoe_q
  let s := Path.single (reachAut A) htr
  let p1 := p.append s (by rw [hpf, Path.single_start])
  obtain ⟨p2, h2s, h2f, h2l, h2t⟩ := shorten_reachPath A p1
  have h2le := bfVal_ge_of_path A A.maxMeanCycle N p2
    (by rw [h2s, Path.append_start, hps]) (by omega)
  rw [h2f, Path.append_finish, Path.single_finish, hcoe_q'] at h2le
  have h2leQ : p2.totalWeight - (p2.length : ℚ) * A.maxMeanCycle ≤ bfPotential A q' :=
    WithBot.coe_le_coe.1 h2le
  have hp1_tot : p1.totalWeight - (p1.length : ℚ) * A.maxMeanCycle =
      bfPotential A q + (x - A.maxMeanCycle) := by
    rw [Path.append_totalWeight, Path.append_length, Path.single_length]
    have hs_tot : s.totalWeight = x := by
      rw [Path.totalWeight_eq_sum, Path.single_weights, List.sum_singleton]
    rw [hs_tot]; push_cast; linarith
  linarith

/-- Potential-reweighted reachable automaton (`main.tex:529`), whose transition weights are all
nonpositive (`x - μ + pot q - pot q' ≤ 0`). -/
noncomputable def potReweightAut [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) : QuantAutomaton Sym (ReachState A) where
  init := (reachAut A).init
  trans q a := by
    classical
    exact ((reachAut A).trans q a).image fun p ↦
      (p.1 - A.maxMeanCycle + bfPotential A q - bfPotential A p.2, p.2)
  total q a := by
    classical
    obtain ⟨p, hp⟩ := (reachAut A).total q a
    exact ⟨(p.1 - A.maxMeanCycle + bfPotential A q - bfPotential A p.2, p.2),
      Finset.mem_image.2 ⟨p, hp, rfl⟩⟩

/-- Initial state of `potReweightAut A`. -/
@[simp]
theorem potReweightAut_init [Fintype Sym] [Fintype Q] [Nonempty Sym] (A : QuantAutomaton Sym Q) :
    (potReweightAut A).init = (reachAut A).init := by
  unfold potReweightAut; rfl

/-- Transition membership of `potReweightAut A`. -/
theorem mem_potReweightAut_trans [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (q : ReachState A) (a : Sym) (y : ℚ) (q' : ReachState A) :
    (y, q') ∈ (potReweightAut A).trans q a ↔
      ∃ x : ℚ, (x, q') ∈ (reachAut A).trans q a ∧
        y = x - A.maxMeanCycle + bfPotential A q - bfPotential A q' := by
  classical
  unfold potReweightAut
  simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, r, htr, rfl, rfl⟩; exact ⟨x, htr, rfl⟩
  · rintro ⟨x, htr, rfl⟩; exact ⟨x, q', htr, rfl, rfl⟩

/-- Every transition weight of `potReweightAut A` is `≤ 0`. -/
theorem potReweightAut_weight_le_zero [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) {q q' : ReachState A} {a : Sym} {y : ℚ}
    (htr : (y, q') ∈ (potReweightAut A).trans q a) : y ≤ 0 := by
  rcases (mem_potReweightAut_trans A q a y q').1 htr with ⟨x, htrR, rfl⟩
  exact bfPotential_step_le A htrR

private theorem telescope_sum_reweight [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) (st : ℕ → ReachState A) (x y : ℕ → ℚ)
    (hrel : ∀ i, y i = x i - A.maxMeanCycle + bfPotential A (st i) - bfPotential A (st (i + 1)))
    (n : ℕ) :
    ∑ i ∈ Finset.range n, (y i : ℝ) =
      (∑ i ∈ Finset.range n, ((x i : ℝ) - (A.maxMeanCycle : ℝ))) +
        (bfPotential A (st 0) : ℝ) - (bfPotential A (st n) : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hk : (y k : ℝ) = (x k : ℝ) - (A.maxMeanCycle : ℝ) +
        (bfPotential A (st k) : ℝ) - (bfPotential A (st (k + 1)) : ℝ) := by
      exact_mod_cast hrel k
    linarith

/-- Limit-average constant-function reduces to `LimInf` universality at threshold `0` of the
potential-reweighted automaton `potReweightAut A` (`fig:reductions`, `main.tex:529`), for BOTH
`LimInfAvg` and `LimSupAvg`, and every negative instance admits an ultimately periodic witness. -/
theorem isConstant_limitAvg_iff_limInf_universal [Fintype Sym] [Fintype Q] [Nonempty Sym]
    (A : QuantAutomaton Sym Q) :
    (A.IsConstant valLimInfAvg ↔ (potReweightAut A).IsUniversal valLimInf 0) ∧
    (A.IsConstant valLimSupAvg ↔ (potReweightAut A).IsUniversal valLimInf 0) ∧
    (¬ (potReweightAut A).IsUniversal valLimInf 0 →
      ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧
        A.val valLimInfAvg w < A.topVal valLimInfAvg ∧
        A.val valLimSupAvg w < A.topVal valLimSupAvg) := by
  classical
  let _ : Fintype (ReachState A) := Fintype.ofFinite _
  let μ := A.maxMeanCycle
  have htop_inf : A.topVal valLimInfAvg = (μ : ℝ) := (topVal_limitAvg_eq_maxMeanCycle A).1
  have htop_sup : A.topVal valLimSupAvg = (μ : ℝ) := (topVal_limitAvg_eq_maxMeanCycle A).2.1
  have hpot_bd : ∃ P : ℝ, 0 ≤ P ∧ ∀ q : ReachState A, |(bfPotential A q : ℝ)| ≤ P := by
    let S : Finset ℝ := Finset.univ.image fun q : ReachState A ↦ |(bfPotential A q : ℝ)|
    have hSne : S.Nonempty := ⟨|(bfPotential A (reachAut A).init : ℝ)|,
      Finset.mem_image.2 ⟨(reachAut A).init, Finset.mem_univ _, rfl⟩⟩
    exact ⟨S.max' hSne, le_trans (abs_nonneg _)
      (Finset.le_max' S _ (Finset.mem_image.2 ⟨(reachAut A).init, Finset.mem_univ _, rfl⟩)),
      fun q ↦ Finset.le_max' S _ (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩)⟩
  rcases hpot_bd with ⟨P, hP0, hP⟩
  -- Direction 1: `(potReweightAut A).IsUniversal valLimInf 0` implies `A` is constant (`= μ`)
  have huniv_imp : (potReweightAut A).IsUniversal valLimInf 0 →
      A.IsConstant valLimInfAvg ∧ A.IsConstant valLimSupAvg := by
    intro hu
    have hval_mu : ∀ w : ωSequence Sym,
        A.val valLimInfAvg w = (μ : ℝ) ∧ A.val valLimSupAvg w = (μ : ℝ) := fun w ↦ by
      have h0 : ((0 : ℚ) : ℝ) ≤ (potReweightAut A).val valLimInf w :=
        (QuantAutomaton.isUniversal_iff _ _ _).1 hu w
      obtain ⟨ρT, hρT⟩ := (le_val_iff_exists_run_basic (potReweightAut A) w 0).2.2.1.1 h0
      have hnonneg : ∃ N, ∀ k ≥ N, 0 ≤ ρT.weights k := by
        obtain ⟨r, _, hreq, _, hev⟩ := valLimInf_mem_finset
          (fun k ↦ (potReweightAut A).mem_weightSet_of_trans (ρT.step k))
        have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast (hreq ▸ hρT : ((0 : ℚ) : ℝ) ≤ (r : ℝ))
        rcases eventually_atTop.1 hev with ⟨N, hN⟩
        exact ⟨N, fun k hk ↦ le_trans hr0 (hN k hk)⟩
      rcases hnonneg with ⟨N, hN⟩
      have hzero : ∀ k ≥ N, ρT.weights k = 0 := fun k hk ↦
        le_antisymm (potReweightAut_weight_le_zero A (ρT.step k)) (hN k hk)
      have hstep_ex : ∀ k, ∃ x : ℚ, (x, ρT.states (k +
        1)) ∈ (reachAut A).trans (ρT.states k) (w k) ∧
          ρT.weights k = x - μ + bfPotential A (ρT.states k) - bfPotential A (ρT.states (k + 1)) :=
        fun k ↦ (mem_potReweightAut_trans A _ _ _ _).1 (ρT.step k)
      let x : ℕ → ℚ := fun k ↦ (hstep_ex k).choose
      let ρA : Run A w :=
        ⟨ρT.states.map Subtype.val, ⟨x⟩, by
            change (ρT.states 0).1 = A.init; rw [ρT.init_eq]; rfl,
          fun k ↦ (mem_reachAut_trans A _ _ _ _).1 (hstep_ex k).choose_spec.1⟩
      let C0 : ℝ := ∑ i ∈ Finset.range N, (ρT.weights i : ℝ)
      have hsum_const : ∀ n ≥ N, ∑ i ∈ Finset.range n, (ρT.weights i : ℝ) = C0 := fun n hn ↦ by
        have hsplit : ∑ i ∈ Finset.range n, (ρT.weights i : ℝ) =
            (∑ i ∈ Finset.range N, (ρT.weights i : ℝ)) +
              ∑ j ∈ Finset.range (n - N), (ρT.weights (N + j) : ℝ) := by
          conv_lhs => rw [show n = N + (n - N) from by omega]
          exact Finset.sum_range_add _ N (n - N)
        rw [hsplit]
        have hz : ∑ j ∈ Finset.range (n - N), (ρT.weights (N + j) : ℝ) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hzero (N + j) (by omega)]; simp
        rw [hz, add_zero]
      have hbound : ∀ n ≥ max N 1, |prefixAvg ρA.weights n - (μ : ℝ)| ≤ (|C0| + 2 * P) / (n : ℝ) :=
        fun n hn ↦ by
        have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
        have htel := telescope_sum_reweight A (fun i ↦ ρT.states i) x (fun i ↦ ρT.weights i)
          (fun i ↦ (hstep_ex i).choose_spec.2) n
        rw [hsum_const n (le_trans (le_max_left N 1) hn)] at htel
        have hdiff : prefixAvg ρA.weights n - (μ : ℝ) =
            (C0 - (bfPotential A (ρT.states 0) : ℝ) +
              (bfPotential A (ρT.states n) : ℝ)) / (n : ℝ) := by
          rw [prefixAvg_eq]
          have hsub : ∑ i ∈ Finset.range n, ((x i : ℝ) - (μ : ℝ)) =
              (∑ i ∈ Finset.range n, (x i : ℝ)) - (n : ℝ) * (μ : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hxn : ∑ i ∈ Finset.range n, (ρA.weights i : ℝ) = ∑ i ∈ Finset.range n, (x i : ℝ) :=
            rfl
          rw [hxn]
          have hne0 : (n : ℝ) ≠ 0 := ne_of_gt hn0
          field_simp
          linarith
        rw [hdiff, abs_div, abs_of_pos hn0]
        gcongr
        have h1 := abs_add_le (C0 -
          (bfPotential A (ρT.states 0) : ℝ)) (bfPotential A (ρT.states n) : ℝ)
        have h2 := abs_sub C0 (bfPotential A (ρT.states 0) : ℝ)
        linarith [hP (ρT.states 0), hP (ρT.states n)]
      have hzero_lim : Tendsto (fun n : ℕ ↦ (|C0| + 2 * P) / (n : ℝ)) atTop (nhds 0) := by
        have h1 := (tendsto_const_nhds (x := |C0| + 2 * P)).mul tendsto_one_div_atTop_nhds_zero_nat
        have heq : (fun n : ℕ ↦ (|C0| + 2 * P) * (1 / (n : ℝ))) =
            fun n : ℕ ↦ (|C0| + 2 * P) / (n : ℝ) := by ext n; rw [mul_one_div]
        rw [heq, mul_zero] at h1; exact h1
      have hconv : Tendsto (prefixAvg ρA.weights) atTop (nhds (μ : ℝ)) := by
        have hsub0 : Tendsto (fun n ↦ prefixAvg ρA.weights n - (μ : ℝ)) atTop (nhds 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hzero_lim.neg) hzero_lim
            (eventually_atTop.2 ⟨max N 1, fun n hn ↦ (abs_le.1 (hbound n hn)).1⟩)
            (eventually_atTop.2 ⟨max N 1, fun n hn ↦ (abs_le.1 (hbound n hn)).2⟩)
        simpa using hsub0.add_const (μ : ℝ)
      have hinfA : valLimInfAvg ρA.weights = (μ : ℝ) := by
        rw [valLimInfAvg_eq]; exact hconv.liminf_eq
      have hsupA : valLimSupAvg ρA.weights = (μ : ℝ) := by
        rw [valLimSupAvg_eq]; exact hconv.limsup_eq
      exact ⟨le_antisymm (htop_inf ▸ (A.botVal_le_val_le_topVal (valBoundedOn_six A).2.2.2.2.1 w).2)
          (hinfA ▸ A.le_val_of_run (valBoundedOn_six A).2.2.2.2.1 ρA),
        le_antisymm (htop_sup ▸ (A.botVal_le_val_le_topVal (valBoundedOn_six A).2.2.2.2.2 w).2)
          (hsupA ▸ A.le_val_of_run (valBoundedOn_six A).2.2.2.2.2 ρA)⟩
    exact ⟨(A.isConstant_iff _).2 ⟨(μ : ℝ), fun w ↦ (hval_mu w).1⟩,
      (A.isConstant_iff _).2 ⟨(μ : ℝ), fun w ↦ (hval_mu w).2⟩⟩
  -- Direction 2: `¬ IsUniversal valLimInf 0` yields an ultimately periodic witness `w`
  have hwit : ¬ (potReweightAut A).IsUniversal valLimInf 0 →
      ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧
        A.val valLimInfAvg w < A.topVal valLimInfAvg ∧
        A.val valLimSupAvg w < A.topVal valLimSupAvg := by
    intro hnot
    obtain ⟨w, hup, hw_lt⟩ := exists_ultimatelyPeriodic_not_universal_basic (potReweightAut A)
      (Or.inr (Or.inr (Or.inl rfl))) 0 hnot
    have hup' := (isUltimatelyPeriodic_iff w).1 hup
    rcases hup' with ⟨u, v, hv, hw_eq⟩
    let M := Fintype.card (ReachState A)
    have hM_pos : 0 < M := Fintype.card_pos_iff.2 ⟨(reachAut A).init⟩
    let L := v.length
    have hL_pos : 0 < L := List.length_pos_iff.2 hv
    let B := M * L
    have hB_pos : 0 < B := Nat.mul_pos hM_pos hL_pos
    -- Minimal positive penalty `ε` among all negative weights of `potReweightAut A`
    let Sneg : Finset ℚ := (potReweightAut A).weightSet.filter (· < 0)
    have hSneg_ne : Sneg.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨ρ0⟩ := (potReweightAut A).nonempty_run w
      have hge0 : ∀ k, (0 : ℝ) ≤ (ρ0.weights k : ℝ) := fun k ↦ by
        have hm := (potReweightAut A).mem_weightSet_of_trans (ρ0.step k)
        by_contra hlt
        push Not at hlt
        have hltQ : ρ0.weights k < 0 := by exact_mod_cast hlt
        have : ρ0.weights k ∈ Sneg := Finset.mem_filter.2 ⟨hm, hltQ⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      have hle0 : (0 : ℝ) ≤ valLimInf ρ0.weights := by
        rw [valLimInf_eq]
        have hb := isBoundedUnder_of_bounds hge0 (fun k ↦ (ρ0.weight_bounds k).2)
        exact le_liminf_of_le hb.1.isCoboundedUnder_ge (Eventually.of_forall hge0)
      have hval_ge : (0 : ℝ) ≤ (potReweightAut A).val valLimInf w :=
        le_trans hle0 ((potReweightAut A).le_val_of_run (valBoundedOn_six _).2.2.1 ρ0)
      have hw_lt0 : (potReweightAut A).val valLimInf w < 0 := by simpa using hw_lt
      linarith
    let ε : ℚ := (Sneg.image fun y ↦ -y).min' (hSneg_ne.image _)
    have hε_pos : 0 < ε := by
      rcases Finset.mem_image.1 (Finset.min'_mem (Sneg.image fun y ↦ -y) (hSneg_ne.image _)) with
        ⟨y, hy, hy_eq⟩
      have hylt : y < 0 := (Finset.mem_filter.1 hy).2
      linarith
    have hwt_dichot : ∀ (q q' : ReachState A) (a : Sym) (y : ℚ),
        (y, q') ∈ (potReweightAut A).trans q a → y = 0 ∨ y ≤ -ε := by
      intro q q' a y htr
      have hle0 := potReweightAut_weight_le_zero A htr
      rcases eq_or_lt_of_le hle0 with rfl | hlt
      · exact Or.inl rfl
      · right
        have hmem : y ∈ Sneg :=
          Finset.mem_filter.2 ⟨(potReweightAut A).mem_weightSet_of_trans htr, hlt⟩
        have hle := Finset.min'_le (Sneg.image fun z ↦ -z) (-y) (Finset.mem_image.2 ⟨y, hmem, rfl⟩)
        linarith
    -- Every block of length `B = M * L` starting at `t ≥ u.length` in any run of `potReweightAut A`
    -- on `w` contains a weight `≤ -ε`.
    have hblock_neg : ∀ (ρT : Run (potReweightAut A) w) (t : ℕ), u.length ≤ t →
        ∃ k, t ≤ k ∧ k < t + B ∧ ρT.weights k ≤ -ε := by
      intro ρT t ht
      by_contra hnone
      push Not at hnone
      have hall0 : ∀ k, t ≤ k → k < t + B → ρT.weights k = 0 := fun k h1 h2 ↦
        (hwt_dichot _ _ _ _ (ρT.step k)).resolve_right (not_le_of_gt (hnone k h1 h2))
      have hcard : Fintype.card (ReachState A) < Fintype.card (Fin (M + 1)) := by simp [M]
      obtain ⟨j1, j2, hjne, hjeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun j : Fin (M + 1) ↦ ρT.states (t + j.1 * L)) hcard
      have hpair : ∃ a b : ℕ, a < b ∧ b ≤ M ∧ ρT.states (t + a * L) = ρT.states (t + b * L) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with h1 | h2
        · exact ⟨j1.1, j2.1, h1, Nat.lt_succ_iff.1 j2.2, hjeq⟩
        · exact ⟨j2.1, j1.1, h2, Nat.lt_succ_iff.1 j1.2, hjeq.symm⟩
      rcases hpair with ⟨a, b, hab, hb, hst_eq⟩
      let t1 := t + a * L
      let d := (b - a) * L
      have hd_pos : 0 < d := Nat.mul_pos (by omega) hL_pos
      have ht1_d : t1 + d = t + b * L := by
        dsimp [t1, d]
        have : a * L + (b - a) * L = b * L := by rw [← Nat.add_mul]; congr 1; omega
        omega
      have ht1_B : t1 + d ≤ t + B := by
        rw [ht1_d]; exact Nat.add_le_add_left (Nat.mul_le_mul_right L hb) t
      let idx : ℕ → ℕ := fun i ↦ if i < t1 then i else t1 + (i - t1) % d
      have hidx_w : ∀ i, w (idx i) = w i := fun i ↦ by
        dsimp [idx]
        split_ifs with hi
        · rfl
        · push Not at hi
          have hi_u : u.length ≤ i := by omega
          have h1_u : u.length ≤ t1 + (i - t1) % d := by omega
          rw [hw_eq, appendωSequence_get_ge u _ h1_u, appendωSequence_get_ge u _ hi_u,
            periodicWord_apply, periodicWord_apply]
          congr 1
          have hLd : L ∣ d := ⟨b - a, by dsimp [d]; ring⟩
          have hmod_d : ((i - t1) % d) % L = (i - t1) % L := Nat.mod_mod_of_dvd _ hLd
          have hsub : t1 + (i - t1) % d - u.length = (t1 - u.length) + (i - t1) % d := by omega
          have hsub2 : i - u.length = (t1 - u.length) + (i - t1) := by omega
          rw [hsub, hsub2, Nat.add_mod, hmod_d, ← Nat.add_mod]
      have hidx_step : ∀ i, idx (i + 1) = idx i + 1 ∨
          (idx i + 1 = t1 + d ∧ idx (i + 1) = t1) := fun i ↦ by
        dsimp [idx]
        by_cases h1 : i + 1 < t1
        · left; simp [h1, show i < t1 by omega]
        · by_cases h2 : i < t1
          · left
            have hi1 : i + 1 = t1 := by omega
            simp [h2, hi1]
          · simp only [h1, h2, ↓reduceIte]
            have hm_lt : (i - t1) % d < d := Nat.mod_lt _ hd_pos
            have hsub1 : i + 1 - t1 = (i - t1) + 1 := by omega
            rw [hsub1]
            by_cases hwrap : (i - t1) % d + 1 < d
            · left
              have hmod : ((i - t1) + 1) % d = (i - t1) % d + 1 := by
                have h1lt : 1 < d := by omega
                rw [Nat.add_mod, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hwrap]
              rw [hmod]; omega
            · right
              have hlast : (i - t1) % d + 1 = d := by omega
              have hmod0 : ((i - t1) + 1) % d = 0 := by
                have hdiv := Nat.div_add_mod (i - t1) d
                have hmul : d * ((i - t1) / d + 1) = d * ((i - t1) / d) + d := by
                  rw [Nat.mul_add, Nat.mul_one]
                exact Nat.mod_eq_zero_of_dvd ⟨(i - t1) / d + 1, by omega⟩
              rw [hmod0]; omega
      let ρZ : Run (potReweightAut A) w :=
        ⟨⟨fun i ↦ ρT.states (idx i)⟩, ⟨fun i ↦ ρT.weights (idx i)⟩, by
            change ρT.states (idx 0) = (potReweightAut A).init
            by_cases h0 : 0 < t1
            · simp [idx, h0, ρT.init_eq]
            · have ht10 : t1 = 0 := by omega
              simp [idx, ht10, ρT.init_eq],
          fun i ↦ by
            change (ρT.weights (idx i), ρT.states (idx (i + 1))) ∈
              (potReweightAut A).trans (ρT.states (idx i)) (w i)
            rw [← hidx_w i]
            rcases hidx_step i with heq | ⟨hend, hreset⟩
            · rw [heq]; exact ρT.step (idx i)
            · rw [hreset, show ρT.states t1 = ρT.states (t1 + d) from by rw [ht1_d]; exact hst_eq,
                ← hend]
              exact ρT.step (idx i)⟩
      have hzeroZ : ∀ i ≥ t1, ρZ.weights i = 0 := fun i hi ↦ by
        change ρT.weights (idx i) = 0
        have h1 : t ≤ idx i := by
          dsimp [idx]; simp only [not_lt_of_ge hi, ↓reduceIte]; omega
        have h2 : idx i < t + B := by
          dsimp [idx]; simp only [not_lt_of_ge hi, ↓reduceIte]
          have := Nat.mod_lt (i - t1) hd_pos
          omega
        exact hall0 (idx i) h1 h2
      have hdropZ : ρZ.weights.drop t1 = ωSequence.const 0 := DFunLike.ext _ _ fun k ↦
        hzeroZ (k + t1) (Nat.le_add_left t1 k)
      have hvalZ : valLimInf ρZ.weights = 0 := by
        rw [← valLimInf_drop ρZ.weights t1, hdropZ, valLimInf_const]; simp
      have hle_val := (potReweightAut A).le_val_of_run (valBoundedOn_six _).2.2.1 ρZ
      rw [hvalZ] at hle_val
      have hw_lt0 : (potReweightAut A).val valLimInf w < 0 := by simpa using hw_lt
      linarith
    -- Now bound `A.val valLimSupAvg w ≤ μ - ε / B` uniformly over all runs `ρ` of `A` on `w`
    have hrun_ub : ∀ ρ : Run A w, valLimSupAvg ρ.weights ≤ (μ : ℝ) - (ε : ℝ) / (B : ℝ) := by
      intro ρ
      have hreach : ∀ k, A.Reachable (ρ.states k) := fun k ↦ by
        induction k with
        | zero => rw [ρ.init_eq]; exact A.reachable_init
        | succ t ih => exact reachable_step ih (ρ.step t)
      let st : ℕ → ReachState A := fun k ↦ ⟨ρ.states k, hreach k⟩
      let y : ℕ → ℚ := fun k ↦ ρ.weights k - μ + bfPotential A (st k) - bfPotential A (st (k + 1))
      let ρT : Run (potReweightAut A) w :=
        ⟨⟨st⟩, ⟨y⟩, Subtype.ext ρ.init_eq, fun k ↦
          (mem_potReweightAut_trans A _ _ _ _).2
            ⟨ρ.weights k, (mem_reachAut_trans A _ _ _ _).2 (ρ.step k), rfl⟩⟩
      have hy_le0 : ∀ k, (y k : ℝ) ≤ 0 := fun k ↦ by
        exact_mod_cast potReweightAut_weight_le_zero A (ρT.step k)
      have hblock_sum : ∀ b : ℕ,
          ∑ j ∈ Finset.range B, (y (u.length + b * B + j) : ℝ) ≤ -(ε : ℝ) := fun b ↦ by
        obtain ⟨k, hk1, hk2, hky⟩ := hblock_neg ρT (u.length + b * B) (Nat.le_add_right _ _)
        let j0 := k - (u.length + b * B)
        have hj0 : j0 ∈ Finset.range B := Finset.mem_range.2 (by omega)
        have hsum_le : ∑ j ∈ Finset.range B, (y (u.length + b * B + j) : ℝ) ≤
            (y (u.length + b * B + j0) : ℝ) := by
          rw [← Finset.add_sum_erase _ _ hj0]
          have hrest : ∑ j ∈ (Finset.range B).erase j0, (y (u.length + b * B + j) : ℝ) ≤ 0 :=
            Finset.sum_nonpos fun j _ ↦ hy_le0 _
          linarith
        have hkj0 : u.length + b * B + j0 = k := by omega
        rw [hkj0] at hsum_le
        exact le_trans hsum_le (by exact_mod_cast hky)
      have hprefix_ub : ∀ n ≥ u.length + B,
          prefixAvg ρ.weights n ≤
            (μ : ℝ) - (ε : ℝ) / (B : ℝ) + ((u.length + B : ℝ) * (ε : ℝ) / (B : ℝ) +
              2 * P) / (n : ℝ) := by
        intro n hn
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
        have hB0 : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB_pos
        set q := (n - u.length) / B
        have hqB : u.length + q * B ≤ n := by
          have h1 : q * B ≤ n - u.length := Nat.div_mul_le_self (n - u.length) B
          omega
        have hqB_ge : n ≤ u.length + (q + 1) * B := by
          have h1 : B * q + (n - u.length) % B = n - u.length := Nat.div_add_mod (n - u.length) B
          have h2 : (n - u.length) % B < B := Nat.mod_lt (n - u.length) hB_pos
          have hmul : (q + 1) * B = B * q + B := by ring
          omega
        have hsum_q : ∑ b ∈ Finset.range q,
            ∑ j ∈ Finset.range B, (y (u.length + b * B + j) : ℝ) ≤ -(q : ℝ) * (ε : ℝ) := by
          calc ∑ b ∈ Finset.range q, ∑ j ∈ Finset.range B, (y (u.length + b * B + j) : ℝ)
              ≤ ∑ _b ∈ Finset.range q, -(ε : ℝ) := Finset.sum_le_sum fun b _ ↦ hblock_sum b
            _ = -(q : ℝ) * (ε : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hsum_blocks : ∑ i ∈ Finset.range (q * B), (y (u.length + i) : ℝ) =
            ∑ b ∈ Finset.range q, ∑ j ∈ Finset.range B, (y (u.length + b * B + j) : ℝ) := by
          clear hqB hqB_ge hsum_q
          induction q with
          | zero => simp
          | succ m ih =>
            rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 2; exact (Nat.add_assoc _ _ _).symm
        have hsum_y_le : ∑ i ∈ Finset.range n, (y i : ℝ) ≤ -(q : ℝ) * (ε : ℝ) := by
          have hs1 : ∑ i ∈ Finset.range n, (y i : ℝ) =
              (∑ i ∈ Finset.range (u.length + q * B), (y i : ℝ)) +
                ∑ j ∈ Finset.range (n - (u.length + q * B)), (y (u.length + q * B + j) : ℝ) := by
            conv_lhs => rw [show n = (u.length + q * B) + (n - (u.length + q * B)) from by omega]
            exact Finset.sum_range_add _ _ _
          have hs2 : ∑ i ∈ Finset.range (u.length + q * B), (y i : ℝ) =
              (∑ i ∈ Finset.range u.length, (y i : ℝ)) +
                ∑ i ∈ Finset.range (q * B), (y (u.length + i) : ℝ) :=
            Finset.sum_range_add _ _ _
          have hle1 : ∑ i ∈ Finset.range u.length, (y i : ℝ) ≤ 0 :=
            Finset.sum_nonpos fun i _ ↦ hy_le0 i
          have hle2 : ∑ j ∈ Finset.range (n - (u.length + q * B)),
              (y (u.length + q * B + j) : ℝ) ≤ 0 := Finset.sum_nonpos fun j _ ↦ hy_le0 _
          linarith
        have htel := telescope_sum_reweight A st (fun i ↦ ρ.weights i) y (fun _ ↦ rfl) n
        have hsum_x : ∑ i ∈ Finset.range n, (ρ.weights i : ℝ) ≤
            (n : ℝ) * (μ : ℝ) - (q : ℝ) * (ε : ℝ) + 2 * P := by
          have hsub : ∑ i ∈ Finset.range n, ((ρ.weights i : ℝ) - (μ : ℝ)) =
              (∑ i ∈ Finset.range n, (ρ.weights i : ℝ)) - (n : ℝ) * (μ : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hp0 := (abs_le.1 (hP (st 0))).2
          have hpn := (abs_le.1 (hP (st n))).2
          have hp0' := (abs_le.1 (hP (st 0))).1
          have hpn' := (abs_le.1 (hP (st n))).1
          linarith
        have hq_lb : ((n : ℝ) - ((u.length : ℝ) + (B : ℝ))) / (B : ℝ) ≤ (q : ℝ) := by
          rw [div_le_iff₀ hB0]
          have hcast : (n : ℝ) ≤ (u.length : ℝ) + ((q : ℝ) + 1) * (B : ℝ) := by
            exact_mod_cast hqB_ge
          linarith
        have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε_pos
        have hqε : ((n : ℝ) - ((u.length : ℝ) + (B : ℝ))) / (B : ℝ) * (ε : ℝ) ≤ (q : ℝ) * (ε : ℝ) :=
          mul_le_mul_of_nonneg_right hq_lb (le_of_lt hεR)
        rw [prefixAvg_eq, div_le_iff₀ hn0]
        have hneB : (B : ℝ) ≠ 0 := ne_of_gt hB0
        have hnen : (n : ℝ) ≠ 0 := ne_of_gt hn0
        field_simp at hqε ⊢
        nlinarith
      let K : ℝ := ((u.length + B : ℝ) * (ε : ℝ) / (B : ℝ) + 2 * P)
      have hK_lim : Tendsto (fun n : ℕ ↦ (μ : ℝ) - (ε : ℝ) / (B : ℝ) + K / (n : ℝ)) atTop
          (nhds ((μ : ℝ) - (ε : ℝ) / (B : ℝ))) := by
        have h1 := (tendsto_const_nhds (x := K)).mul tendsto_one_div_atTop_nhds_zero_nat
        have heq : (fun n : ℕ ↦ K * (1 / (n : ℝ))) = fun n : ℕ ↦ K / (n : ℝ) := by
          ext n; rw [mul_one_div]
        rw [heq, mul_zero] at h1
        simpa using h1.const_add ((μ : ℝ) - (ε : ℝ) / (B : ℝ))
      rw [valLimSupAvg_eq]
      have hbd := isBoundedUnder_prefixAvg (fun i ↦ (ρ.weight_bounds i).1)
        (fun i ↦ (ρ.weight_bounds i).2)
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hev1 : ∀ᶠ n : ℕ in atTop,
          (μ : ℝ) - (ε : ℝ) / (B : ℝ) + K / (n : ℝ) < (μ : ℝ) - (ε : ℝ) / (B : ℝ) + δ :=
        hK_lim.eventually (gt_mem_nhds (by linarith))
      have hev2 : ∀ᶠ n in atTop, prefixAvg ρ.weights n ≤ (μ : ℝ) - (ε : ℝ) / (B : ℝ) + δ :=
        ((eventually_ge_atTop (u.length + B)).and hev1).mono fun n ⟨hn1, hn2⟩ ↦
          le_trans (hprefix_ub n hn1) (le_of_lt hn2)
      exact limsup_le_of_le hbd.2.isCoboundedUnder_le hev2
    have hsup_le : A.val valLimSupAvg w ≤ (μ : ℝ) - (ε : ℝ) / (B : ℝ) :=
      A.val_le_of_forall_run hrun_ub
    have hinf_le : A.val valLimInfAvg w ≤ A.val valLimSupAvg w :=
      A.val_le_of_forall_run fun ρ ↦
        le_trans (valLimInfAvg_le_valLimSupAvg (fun i ↦ (ρ.weight_bounds i).1)
          (fun i ↦ (ρ.weight_bounds i).2)) (A.le_val_of_run (valBoundedOn_six A).2.2.2.2.2 ρ)
    have hpos_gap : (0 : ℝ) < (ε : ℝ) / (B : ℝ) :=
      div_pos (by exact_mod_cast hε_pos) (Nat.cast_pos.2 hB_pos)
    refine ⟨w, hup, ?_, ?_⟩
    · rw [htop_inf]; linarith
    · rw [htop_sup]; linarith
  refine ⟨⟨fun hc ↦ ?_, fun hu ↦ (huniv_imp hu).1⟩,
    ⟨fun hc ↦ ?_, fun hu ↦ (huniv_imp hu).2⟩, hwit⟩
  · by_contra hnot
    obtain ⟨w, _, hlt, _⟩ := hwit hnot
    have hu := (isConstant_iff_universal_topVal A (valBoundedOn_six A).2.2.2.2.1 htop_inf.symm).1 hc
    have hge := (A.isUniversal_iff valLimInfAvg μ).1 hu w
    rw [htop_inf] at hlt; linarith
  · by_contra hnot
    obtain ⟨w, _, _, hlt⟩ := hwit hnot
    have hu := (isConstant_iff_universal_topVal A (valBoundedOn_six A).2.2.2.2.2 htop_sup.symm).1 hc
    have hge := (A.isUniversal_iff valLimSupAvg μ).1 hu w
    rw [htop_sup] at hlt; linarith

end BellmanFordPotential

section LimitAvgSafetyReduction

/-- Subset-shifted automaton `safeDiffAut A topQ` on `Finset Q × Q` subtracting the safety-closure
bound `maxTopOf topQ (topQ A.init) S` at every step (`fig:reductions`, `main.tex:442,480,529`). -/
noncomputable def safeDiffAut [DecidableEq Q] (A : QuantAutomaton Sym Q) (topQ : Q → ℚ) :
    QuantAutomaton Sym (Finset Q × Q) where
  init := ({A.init}, A.init)
  trans st a :=
    let m := maxTopOf topQ (topQ A.init) st.1
    let S' := stepSet A st.1 a
    (A.trans st.2 a).image fun p ↦ (p.1 - m, (S', p.2))
  total st a := by
    obtain ⟨p, hp⟩ := A.total st.2 a
    exact ⟨(p.1 - maxTopOf topQ (topQ A.init) st.1, (stepSet A st.1 a, p.2)),
      Finset.mem_image.2 ⟨p, hp, rfl⟩⟩

/-- Initial state of `safeDiffAut A topQ`. -/
@[simp]
theorem safeDiffAut_init [DecidableEq Q] (A : QuantAutomaton Sym Q) (topQ : Q → ℚ) :
    (safeDiffAut A topQ).init = ({A.init}, A.init) := by
  unfold safeDiffAut; rfl

/-- Transition membership of `safeDiffAut A topQ`. -/
theorem mem_safeDiffAut_trans [DecidableEq Q] (A : QuantAutomaton Sym Q) (topQ : Q → ℚ)
    (st : Finset Q × Q) (a : Sym) (y : ℚ) (st' : Finset Q × Q) :
    (y, st') ∈ (safeDiffAut A topQ).trans st a ↔
      st'.1 = stepSet A st.1 a ∧
      ∃ x : ℚ, (x, st'.2) ∈ A.trans st.2 a ∧ y = x - maxTopOf topQ (topQ A.init) st.1 := by
  rcases st' with ⟨S', q'⟩
  unfold safeDiffAut
  simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, r, htr, rfl, rfl, rfl⟩; exact ⟨rfl, x, htr, rfl⟩
  · rintro ⟨rfl, x, htr, rfl⟩; exact ⟨x, q', htr, rfl, rfl, rfl⟩

private theorem valLimAvg_sub_const {x : ωSequence ℚ} {m M : ℝ} (hm : ∀ i, m ≤ (x i : ℝ))
    (hM : ∀ i, (x i : ℝ) ≤ M) (c : ℚ) :
    valLimInfAvg ⟨fun i ↦ x i - c⟩ = valLimInfAvg x - (c : ℝ) ∧
    valLimSupAvg ⟨fun i ↦ x i - c⟩ = valLimSupAvg x - (c : ℝ) := by
  have hsub : ∀ n ≥ 1, prefixAvg ⟨fun i ↦ x i - c⟩ n = prefixAvg x n - (c : ℝ) := fun n hn ↦ by
    rw [prefixAvg_eq, prefixAvg_eq]
    have hsum : ∑ i ∈ Finset.range n, (((x i - c : ℚ) : ℝ)) =
        (∑ i ∈ Finset.range n, (x i : ℝ)) - (n : ℝ) * (c : ℝ) := by
      have : ∀ i, ((x i - c : ℚ) : ℝ) = (x i : ℝ) - (c : ℝ) := fun i ↦ by push_cast; rfl
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change (∑ i ∈ Finset.range n, ((x i - c : ℚ) : ℝ)) / (n : ℝ) = _
    rw [hsum, sub_div, mul_div_cancel_left₀ (c : ℝ) (Nat.cast_ne_zero.2 (by omega))]
  have hbdX := isBoundedUnder_prefixAvg hm hM
  have hbdY := isBoundedUnder_prefixAvg (x := ⟨fun i ↦ x i - c⟩) (m := m - (c : ℝ))
    (M := M - (c : ℝ))
    (fun i ↦ by change m - (c : ℝ) ≤ ((x i - c : ℚ) : ℝ); push_cast; linarith [hm i])
    (fun i ↦ by change ((x i - c : ℚ) : ℝ) ≤ M - (c : ℝ); push_cast; linarith [hM i])
  rw [valLimInfAvg_eq, valLimInfAvg_eq, valLimSupAvg_eq, valLimSupAvg_eq]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hfreq := frequently_lt_of_liminf_lt hbdX.1.isCoboundedUnder_ge
      (by linarith : liminf (prefixAvg x) atTop < liminf (prefixAvg x) atTop + δ)
    have hf2 : ∃ᶠ n in atTop,
        prefixAvg ⟨fun i ↦ x i - c⟩ n ≤ liminf (prefixAvg x) atTop - (c : ℝ) + δ :=
      (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨h1, h2⟩ ↦ by
        rw [hsub n h2]; linarith
    exact liminf_le_of_frequently_le hf2 hbdY.2
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hfreq := frequently_lt_of_liminf_lt hbdY.1.isCoboundedUnder_ge
      (by linarith : liminf (prefixAvg ⟨fun i ↦ x i - c⟩) atTop <
        liminf (prefixAvg ⟨fun i ↦ x i - c⟩) atTop + δ)
    have hf2 : ∃ᶠ n in atTop,
        prefixAvg x n ≤ liminf (prefixAvg ⟨fun i ↦ x i - c⟩) atTop + (c : ℝ) + δ :=
      (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨h1, h2⟩ ↦ by
        rw [hsub n h2] at h1; linarith
    have := liminf_le_of_frequently_le hf2 hbdX.2
    linarith
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hev := eventually_lt_of_limsup_lt
      (by linarith : limsup (prefixAvg x) atTop < limsup (prefixAvg x) atTop + δ) hbdX.1
    have hev2 : ∀ᶠ n in atTop,
        prefixAvg ⟨fun i ↦ x i - c⟩ n ≤ limsup (prefixAvg x) atTop - (c : ℝ) + δ :=
      (hev.and (eventually_ge_atTop 1)).mono fun n ⟨h1, h2⟩ ↦ by rw [hsub n h2]; linarith
    exact limsup_le_of_le hbdY.2.isCoboundedUnder_le hev2
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hev := eventually_lt_of_limsup_lt
      (by linarith : limsup (prefixAvg ⟨fun i ↦ x i - c⟩) atTop <
        limsup (prefixAvg ⟨fun i ↦ x i - c⟩) atTop + δ) hbdY.1
    have hev2 : ∀ᶠ n in atTop,
        prefixAvg x n ≤ limsup (prefixAvg ⟨fun i ↦ x i - c⟩) atTop + (c : ℝ) + δ :=
      (hev.and (eventually_ge_atTop 1)).mono fun n ⟨h1, h2⟩ ↦ by rw [hsub n h2] at h1; linarith
    have := limsup_le_of_le hbdX.2.isCoboundedUnder_le hev2
    linarith

/-- Pointwise value of `safeDiffAut A topQ` equals `A.val f w - realSafetyClosure (A.val f) w`
for both `valLimInfAvg` and `valLimSupAvg`. -/
theorem safeDiffAut_val_eq [Finite Sym] [Finite Q] [Nonempty Sym] [DecidableEq Q]
    (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hf : f = valLimInfAvg ∨ f = valLimSupAvg)
    (topQ : Q → ℚ) (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal f) (w : ωSequence Sym) :
    (safeDiffAut A topQ).val f w = A.val f w - realSafetyClosure (A.val f) w := by
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let _ : Fintype Q := Fintype.ofFinite Q
  have hb : ∀ q, ValBoundedOn (A.withInit q) f (A.withInit q).minWeight (A.withInit q).maxWeight :=
    fun q ↦ by
      rcases hf with rfl | rfl
      · exact (valBoundedOn_six _).2.2.2.2.1
      · exact (valBoundedOn_six _).2.2.2.2.2
  have hpi : IsPrefixIndep f := by
    rcases hf with rfl | rfl
    · exact isPrefixIndep_valLimInfAvg
    · exact isPrefixIndep_valLimSupAvg
  have hbA : ValBoundedOn A f A.minWeight A.maxWeight := by
    rcases hf with rfl | rfl
    · exact (valBoundedOn_six A).2.2.2.2.1
    · exact (valBoundedOn_six A).2.2.2.2.2
  have hS_anti : Antitone fun n ↦ maxTopOf topQ (topQ A.init) (reachStates A (w.take n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hne1 := reachStates_nonempty A (w.take n)
    have hne2 := reachStates_nonempty A (w.take (n + 1))
    rw [maxTopOf_eq_max' topQ (topQ A.init) hne1, maxTopOf_eq_max' topQ (topQ A.init) hne2]
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_image.1 hy with ⟨q', hq', rfl⟩
    rw [take_succ_eq_append, reachStates_concat, mem_stepSet_iff] at hq'
    rcases hq' with ⟨q, hq, x, htr⟩
    have hle := topVal_le_of_trans A hb hpi htr
    rw [← htopQ, ← htopQ] at hle
    exact le_trans (by exact_mod_cast hle)
      (Finset.le_max' _ _ (Finset.mem_image.2 ⟨q, hq, rfl⟩))
  have hmem_img : ∀ n, maxTopOf topQ (topQ A.init) (reachStates A (w.take n)) ∈
      Finset.univ.image topQ := fun n ↦ by
    have hne := reachStates_nonempty A (w.take n)
    rw [maxTopOf_eq_max' topQ (topQ A.init) hne]
    rcases Finset.mem_image.1 (Finset.max'_mem _ (hne.image topQ)) with ⟨q, _, hq⟩
    exact hq ▸ Finset.mem_image.2 ⟨q, Finset.mem_univ q, rfl⟩
  let mSeq : ωSequence ℚ := ⟨fun n ↦ maxTopOf topQ (topQ A.init) (reachStates A (w.take n))⟩
  have hS_step : ∀ n, mSeq (n + 1) ≤ mSeq n := fun n ↦ hS_anti (Nat.le_succ n)
  obtain ⟨N, c, hc_ev0, _⟩ := antitone_finset_eventually_const (x := mSeq) hmem_img hS_step
  have hc_ev : ∀ n ≥ N, maxTopOf topQ (topQ A.init) (reachStates A (w.take n)) = c := hc_ev0
  have hc_eq_SC : (c : ℝ) = realSafetyClosure (A.val f) w := by
    rw [realSafetyClosure_eq_iInf_iSup]
    have hsup : ∀ k, (⨆ w' : ωSequence Sym, A.val f (w.take k ++ω w')) =
        (maxTopOf topQ (topQ A.init) (reachStates A (w.take k)) : ℝ) := fun k ↦ by
      rw [iSup_val_append_eq_max_topVal A hb hpi topQ htopQ (w.take k),
        maxTopOf_eq_max' topQ (topQ A.init) (reachStates_nonempty A (w.take k))]
    simp_rw [hsup]
    apply le_antisymm
    · refine le_ciInf fun k ↦ ?_
      have hle : maxTopOf topQ (topQ A.init) (reachStates A (w.take (max k N))) ≤
          maxTopOf topQ (topQ A.init) (reachStates A (w.take k)) := hS_anti (le_max_left k N)
      rw [hc_ev (max k N) (le_max_right k N)] at hle
      exact_mod_cast hle
    · have hbdd : BddBelow (Set.range fun k ↦
          (maxTopOf topQ (topQ A.init) (reachStates A (w.take k)) : ℝ)) :=
        ⟨(A.minWeight : ℝ), Set.forall_mem_range.2 fun k ↦ by
          rw [← hsup k]
          have hb1 : BddAbove (Set.range fun w' : ωSequence Sym ↦ A.val f (w.take k ++ω w')) :=
            ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (A.val_mem_Icc hbA _).2⟩
          exact le_trans (A.val_mem_Icc hbA _).1 (le_ciSup hb1 w)⟩
      exact le_trans (ciInf_le hbdd N) (by rw [hc_ev N le_rfl])
  -- Correspondence between runs of `safeDiffAut A topQ` and runs of `A` on `w`
  have hshift_val : ∀ (ρA : Run A w) (ρS : Run (safeDiffAut A topQ) w),
      (∀ k, ρS.weights k = ρA.weights k - maxTopOf topQ (topQ A.init) (reachStates A (w.take k))) →
      f ρS.weights = f ρA.weights - (c : ℝ) := by
    intro ρA ρS hwt
    have hdrop_eq : ρS.weights.drop N = ⟨fun i ↦ (ρA.weights.drop N) i - c⟩ :=
      DFunLike.ext _ _ fun k ↦ by
        change ρS.weights (k + N) = ρA.weights (k + N) - c
        rw [hwt (k + N), hc_ev (k + N) (Nat.le_add_left N k)]
    have h1 := hpi.drop_eq ρS.weights _ _ (fun i ↦ (ρS.weight_bounds i).1)
      (fun i ↦ (ρS.weight_bounds i).2) N
    have h2 := hpi.drop_eq ρA.weights _ _ (fun i ↦ (ρA.weight_bounds i).1)
      (fun i ↦ (ρA.weight_bounds i).2) N
    rw [← h1, ← h2, hdrop_eq]
    have hsub := valLimAvg_sub_const (x := ρA.weights.drop N)
      (fun i ↦ (ρA.weight_bounds (i + N)).1) (fun i ↦ (ρA.weight_bounds (i + N)).2) c
    rcases hf with rfl | rfl
    · exact hsub.1
    · exact hsub.2
  have hlift : ∀ ρA : Run A w, ∃ ρS : Run (safeDiffAut A topQ) w,
      f ρS.weights = f ρA.weights - (c : ℝ) := fun ρA ↦ by
    let ρS : Run (safeDiffAut A topQ) w :=
      ⟨⟨fun k ↦ (reachStates A (w.take k), ρA.states k)⟩,
        ⟨fun k ↦ ρA.weights k - maxTopOf topQ (topQ A.init) (reachStates A (w.take k))⟩,
        by change (reachStates A [], ρA.states 0) = ({A.init}, A.init); simp [ρA.init_eq],
        fun k ↦ (mem_safeDiffAut_trans A topQ _ _ _ _).2
          ⟨by
              change reachStates A (w.take (k + 1)) = stepSet A (reachStates A (w.take k)) (w k)
              rw [take_succ_eq_append, reachStates_concat],
            ρA.weights k, ρA.step k, rfl⟩⟩
    exact ⟨ρS, hshift_val ρA ρS (fun _ ↦ rfl)⟩
  have hproj : ∀ ρS : Run (safeDiffAut A topQ) w, ∃ ρA : Run A w,
      f ρS.weights = f ρA.weights - (c : ℝ) := fun ρS ↦ by
    have hfst : ∀ k, (ρS.states k).1 = reachStates A (w.take k) := fun k ↦ by
      induction k with
      | zero => rw [ρS.init_eq, safeDiffAut_init]; simp
      | succ t ih =>
        have htr := (mem_safeDiffAut_trans A topQ _ _ _ _).1 (ρS.step t)
        rw [htr.1, ih, take_succ_eq_append, reachStates_concat]
    have hstep_ex : ∀ k, ∃ x : ℚ, (x, (ρS.states (k + 1)).2) ∈ A.trans (ρS.states k).2 (w k) ∧
        ρS.weights k = x - maxTopOf topQ (topQ A.init) (reachStates A (w.take k)) := fun k ↦ by
      have htr := (mem_safeDiffAut_trans A topQ _ _ _ _).1 (ρS.step k)
      rw [hfst k] at htr
      exact htr.2
    let ρA : Run A w :=
      ⟨ρS.states.map Prod.snd, ⟨fun k ↦ (hstep_ex k).choose⟩,
        by change (ρS.states 0).2 = A.init; rw [ρS.init_eq, safeDiffAut_init],
        fun k ↦ (hstep_ex k).choose_spec.1⟩
    exact ⟨ρA, hshift_val ρA ρS (fun k ↦ (hstep_ex k).choose_spec.2)⟩
  have hbS : ValBoundedOn (safeDiffAut A topQ) f (safeDiffAut A topQ).minWeight
      (safeDiffAut A topQ).maxWeight := by
    rcases hf with rfl | rfl
    · exact (valBoundedOn_six _).2.2.2.2.1
    · exact (valBoundedOn_six _).2.2.2.2.2
  rw [← hc_eq_SC]
  apply le_antisymm
  · refine (safeDiffAut A topQ).val_le_of_forall_run fun ρS ↦ ?_
    obtain ⟨ρA, hρ⟩ := hproj ρS
    rw [hρ]
    linarith [A.le_val_of_run hbA ρA]
  · rw [sub_le_iff_le_add]
    refine A.val_le_of_forall_run fun ρA ↦ ?_
    obtain ⟨ρS, hρ⟩ := hlift ρA
    have hle := (safeDiffAut A topQ).le_val_of_run hbS ρS
    linarith

/-- Limit-average safety reduces to the constant-function property of `safeDiffAut A topQ`
(`fig:reductions`, `main.tex:442,480,529`), and every non-safe limit-average automaton admits an
ultimately periodic witness (`main.tex:558,569`). -/
theorem isSafe_limitAvg_iff_shifted_isConstant [Fintype Sym] [Fintype Q] [Nonempty Sym]
    [DecidableEq Q] (A : QuantAutomaton Sym Q) {f : ωSequence ℚ → ℝ}
    (hf : f = valLimInfAvg ∨ f = valLimSupAvg)
    (topQ : Q → ℚ) (htopQ : ∀ q, (topQ q : ℝ) = (A.withInit q).topVal f)
    (hbA : ValBoundedOn A f A.minWeight A.maxWeight) :
    (IsSafe (A.toProperty f hbA) ↔ (safeDiffAut A topQ).IsConstant f) ∧
    (¬ IsSafe (A.toProperty f hbA) →
      ∃ w : ωSequence Sym, IsUltimatelyPeriodic w ∧ A.val f w < realSafetyClosure (A.val f) w) := by
  have hval := safeDiffAut_val_eq A hf topQ htopQ
  have hle_zero : ∀ w, (safeDiffAut A topQ).val f w ≤ 0 := fun w ↦ by
    rw [hval w]
    have h1 := le_safetyClosure (A.toProperty f hbA) w
    have hcoe : (A.toProperty f hbA w).1 ≤ (safetyClosure (A.toProperty f hbA) w).1 := h1
    rw [A.coe_toProperty, coe_safetyClosure_toProperty] at hcoe
    linarith [EReal.coe_le_coe_iff.1 hcoe]
  obtain ⟨wTop, _, hwTop⟩ : ∃ wTop : ωSequence Sym, IsUltimatelyPeriodic wTop ∧
      A.val f wTop = A.topVal f := by
    rcases hf with rfl | rfl
    · exact exists_ultimatelyPeriodic_topVal_valLimInfAvg A
    · exact exists_ultimatelyPeriodic_topVal_valLimSupAvg A
  have hsc_top : realSafetyClosure (A.val f) wTop = A.topVal f := by
    apply le_antisymm
    · rw [realSafetyClosure_eq_iInf_iSup]
      refine ciInf_le_of_le ⟨(A.minWeight : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩ 0 ?_
      · have hbdd : BddAbove (Set.range fun w' : ωSequence Sym ↦ A.val f (wTop.take k ++ω w')) :=
          ⟨(A.maxWeight : ℝ), Set.forall_mem_range.2 fun w' ↦ (A.val_mem_Icc hbA _).2⟩
        exact le_trans (A.val_mem_Icc hbA _).1 (le_ciSup hbdd wTop)
      · rw [iSup]
        refine csSup_le ⟨_, ωSequence.const (Classical.arbitrary Sym), rfl⟩ ?_
        rintro _ ⟨w', rfl⟩; exact (A.botVal_le_val_le_topVal hbA _).2
    · have h1 := le_safetyClosure (A.toProperty f hbA) wTop
      have hcoe : (A.toProperty f hbA wTop).1 ≤ (safetyClosure (A.toProperty f hbA) wTop).1 := h1
      rw [A.coe_toProperty, coe_safetyClosure_toProperty] at hcoe
      have := EReal.coe_le_coe_iff.1 hcoe
      rwa [hwTop] at this
  have hzero_top : (safeDiffAut A topQ).val f wTop = 0 := by
    rw [hval wTop, hwTop, hsc_top, sub_self]
  have hS_top : (safeDiffAut A topQ).topVal f = 0 := by
    have hbS : ValBoundedOn (safeDiffAut A topQ) f (safeDiffAut A topQ).minWeight
        (safeDiffAut A topQ).maxWeight := by
      rcases hf with rfl | rfl
      · exact (valBoundedOn_six _).2.2.2.2.1
      · exact (valBoundedOn_six _).2.2.2.2.2
    apply le_antisymm
    · rw [QuantAutomaton.topVal_eq_sSup]
      exact csSup_le ⟨_, wTop, rfl⟩ (by rintro _ ⟨w, rfl⟩; exact hle_zero w)
    · rw [← hzero_top]
      exact ((safeDiffAut A topQ).botVal_le_val_le_topVal hbS wTop).2
  have hiff : IsSafe (A.toProperty f hbA) ↔ (safeDiffAut A topQ).IsConstant f := by
    rw [isSafe_iff_eq_safetyClosure, (safeDiffAut A topQ).isConstant_iff]
    constructor
    · intro hs
      refine ⟨0, fun w ↦ ?_⟩
      have hw := congrArg Subtype.val (hs w)
      rw [A.coe_toProperty, coe_safetyClosure_toProperty, EReal.coe_eq_coe_iff] at hw
      rw [hval w, hw, sub_self]
    · rintro ⟨c, hc⟩ w
      have hc0 : c = 0 := (hc wTop).symm.trans hzero_top
      have hw0 : (safeDiffAut A topQ).val f w = 0 := (hc w).trans hc0
      rw [hval w] at hw0
      apply Subtype.ext
      rw [A.coe_toProperty, coe_safetyClosure_toProperty, EReal.coe_eq_coe_iff]
      linarith
  refine ⟨hiff, fun hnot ↦ ?_⟩
  have hnc : ¬ (safeDiffAut A topQ).IsConstant f := fun hc ↦ hnot (hiff.2 hc)
  have hred := isConstant_limitAvg_iff_limInf_universal (safeDiffAut A topQ)
  have hnu : ¬ (potReweightAut (safeDiffAut A topQ)).IsUniversal valLimInf 0 := fun hu ↦ by
    rcases hf with rfl | rfl
    · exact hnc (hred.1.2 hu)
    · exact hnc (hred.2.1.2 hu)
  obtain ⟨w, hup, hlt1, hlt2⟩ := hred.2.2 hnu
  refine ⟨w, hup, ?_⟩
  have hlt : (safeDiffAut A topQ).val f w < 0 := by
    rcases hf with rfl | rfl
    · rwa [hS_top] at hlt1
    · rwa [hS_top] at hlt2
  rw [hval w] at hlt
  linarith

end LimitAvgSafetyReduction

end Papers.arxiv_2501_16088
