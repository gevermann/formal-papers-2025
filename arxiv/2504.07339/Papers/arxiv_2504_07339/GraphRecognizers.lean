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

public import Papers.arxiv_2504_07339.GraphFamilies
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Card

/-!
# Synchronous Recognizers for `NQLG` (`dA$f`) and `NLG` (`DA$f`)

This module constructs the existence-detection wave machine `waveMachine` (`β = 1`, stable
consensus `A`), proves its exact depth-layering characterization `waveMachine_accepts_iff`, and
combines forward and backward waves with `localMod3CountAut` via `intersectAutomaton` to obtain
synchronous distributed automata recognizing `NQLG` in `dA$f` and `NLG` in `DA$f`.

## Main definitions

* `WaveState`, `waveMachine`: existence-detection wave machine (`β = 1`, stable consensus `A`).
* `forwardWaveAut`, `backwardWaveAut`: forward and backward `dA$f` wave automata.
* `nqlgAut`: `dA$f` distributed automaton recognizing `NQLG`.
* `nlgAut`: `DA$f` distributed automaton recognizing `NLG`.

## Main results

* `waveMachine_consistent`: `waveMachine` is consistent on all finite connected `ZMod 3`-graphs.
* `waveMachine_accepts_iff`: exact depth-layering characterization of accepted graphs.
* `nqlgAut_spec`: `nqlgAut` is a `dA$f`-automaton with `L(nqlgAut) = {G | IsNQLG G}`.
* `nlgAut_spec`: `nlgAut` is a `DA$f`-automaton with `L(nlgAut) = {G | IsNLG G}`.
-/

public section

namespace Papers.arxiv_2504_07339

universe u

/-! ### `dA$f` Wave Recognizer for `NQLG` -/

/-- State type of the existence-detection wave machine (`β = 1`, stable consensus `A`). -/
inductive WaveState : Type
  /-- Initial state holding the node's `ZMod 3` label. -/
  | init (n : ZMod 3)
  /-- Waiting for the wave to arrive from the preceding layer. -/
  | waiting (n : ZMod 3)
  /-- Currently holding the wave pulse (1 round). -/
  | pulse (n : ZMod 3)
  /-- Already visited by the wave exactly once. -/
  | done (n : ZMod 3)
  /-- Absorbing propagating error state. -/
  | err
  deriving DecidableEq, Repr

private instance : Finite WaveState := by
  let f : (ZMod 3 ⊕ ZMod 3) ⊕ (ZMod 3 ⊕ ZMod 3) ⊕ Unit → WaveState
    | .inl (.inl n) => .init n
    | .inl (.inr n) => .waiting n
    | .inr (.inl (.inl n)) => .pulse n
    | .inr (.inl (.inr n)) => .done n
    | .inr (.inr ()) => .err
  refine Finite.of_surjective f ?_
  rintro (n | n | n | n | _)
  · exact ⟨.inl (.inl n), rfl⟩
  · exact ⟨.inl (.inr n), rfl⟩
  · exact ⟨.inr (.inl (.inl n)), rfl⟩
  · exact ⟨.inr (.inl (.inr n)), rfl⟩
  · exact ⟨.inr (.inr ()), rfl⟩

/-- Parameterized `dA$f` wave machine:
* `dir = .right, reqZero = true`: forward wave from origin nodes (`n = 0`, no `n - 1` neighbour)
  moving in direction `+1`.
* `dir = .left, reqZero = false`: backward wave from sink nodes (no `n + 1` neighbour) moving in
  direction `-1`. -/
def waveMachine (dir : Dir) (reqZero : Bool) : DistributedMachine (ZMod 3) WaveState where
  beta := 1
  beta_pos := Nat.one_pos
  finiteQ := inferInstance
  init n := .init n
  delta s N :=
    let prev : ZMod 3 := -dir.toZMod3
    match s with
    | .err => .err
    | .init n =>
      if 0 < (N (.init n)).val then .err
      else if reqZero then
        if (N (.init (n + prev))).val = 0 then
          if n = 0 then .pulse 0 else .err
        else .waiting n
      else
        if (N (.init (n + prev))).val = 0 then .pulse n else .waiting n
    | .pulse n =>
      if 0 < (N .err).val ∨ 0 < (N (.pulse (n + prev))).val ∨
          0 < (N (.waiting (n + prev))).val then .err
      else .done n
    | .waiting n =>
      if 0 < (N .err).val then .err
      else if 0 < (N (.pulse (n + prev))).val then
        if 0 < (N (.waiting (n + prev))).val ∨ 0 < (N (.done (n + prev))).val then .err
        else .pulse n
      else .waiting n
    | .done n =>
      if 0 < (N .err).val ∨ 0 < (N (.pulse (n + prev))).val then .err
      else .done n
  accept := { s | ∃ n, s = .pulse n ∨ s = .done n }
  reject := { s | (∃ n, s = .init n ∨ s = .waiting n) ∨ s = .err }
  disjoint_accept_reject := by
    rw [Set.disjoint_left]
    rintro s ⟨n, rfl | rfl⟩ (⟨m, h | h⟩ | h) <;> cases h

private theorem waveMachine_init (dir : Dir) (reqZero : Bool) (n : ZMod 3) :
    (waveMachine dir reqZero).init n = .init n := rfl

private theorem waveMachine_delta_err (dir : Dir) (reqZero : Bool) (N) :
    (waveMachine dir reqZero).delta .err N = .err := rfl

private theorem waveMachine_delta_init (dir : Dir) (reqZero : Bool) (n : ZMod 3) (N) :
    (waveMachine dir reqZero).delta (.init n) N =
      if 0 < (N (.init n)).val then .err
      else if reqZero then
        if (N (.init (n + (-dir.toZMod3)))).val = 0 then
          if n = 0 then .pulse 0 else .err
        else .waiting n
      else
        if (N (.init (n + (-dir.toZMod3)))).val = 0 then .pulse n else .waiting n := rfl

private theorem waveMachine_delta_pulse (dir : Dir) (reqZero : Bool) (n : ZMod 3) (N) :
    (waveMachine dir reqZero).delta (.pulse n) N =
      if 0 < (N .err).val ∨ 0 < (N (.pulse (n + (-dir.toZMod3)))).val ∨
          0 < (N (.waiting (n + (-dir.toZMod3)))).val then .err
      else .done n := rfl

private theorem waveMachine_delta_waiting (dir : Dir) (reqZero : Bool) (n : ZMod 3) (N) :
    (waveMachine dir reqZero).delta (.waiting n) N =
      if 0 < (N .err).val then .err
      else if 0 < (N (.pulse (n + (-dir.toZMod3)))).val then
        if 0 < (N (.waiting (n + (-dir.toZMod3)))).val ∨
            0 < (N (.done (n + (-dir.toZMod3)))).val then .err
        else .pulse n
      else .waiting n := rfl

private theorem waveMachine_delta_done (dir : Dir) (reqZero : Bool) (n : ZMod 3) (N) :
    (waveMachine dir reqZero).delta (.done n) N =
      if 0 < (N .err).val ∨ 0 < (N (.pulse (n + (-dir.toZMod3)))).val then .err
      else .done n := rfl

private theorem waveMachine_err_propagate (dir : Dir) (reqZero : Bool)
    (G : LabelledGraph.{u} (ZMod 3)) {i₀ : ℕ} {v₀ : G.V}
    (herr : syncRun (waveMachine dir reqZero) G i₀ v₀ = .err) :
    IsRejectingRun (waveMachine dir reqZero) (syncRun (waveMachine dir reqZero) G) := by
  have herr_stay : ∀ (v : G.V) (t : ℕ), syncRun (waveMachine dir reqZero) G t v = .err →
      ∀ j ≥ t, syncRun (waveMachine dir reqZero) G j v = .err := by
    intro v t ht j hjt
    induction j, hjt using Nat.le_induction with
    | base => exact ht
    | succ k _ ih => rw [syncRun_succ, ih, waveMachine_delta_err]
  have hnot_init : ∀ x, ∀ k ≥ 1,
      ∀ m, syncRun (waveMachine dir reqZero) G k x ≠ .init m := by
    intro x k hk m
    cases k with
    | zero => omega
    | succ k' =>
      rw [syncRun_succ]
      cases syncRun (waveMachine dir reqZero) G k' x with
      | init n => rw [waveMachine_delta_init]; split_ifs <;> simp
      | waiting n => rw [waveMachine_delta_waiting]; split_ifs <;> simp
      | pulse n => rw [waveMachine_delta_pulse]; split_ifs <;> simp
      | done n => rw [waveMachine_delta_done]; split_ifs <;> simp
      | err => rw [waveMachine_delta_err]; simp
  have herr_step : ∀ {u w : G.V} {t : ℕ}, 1 ≤ t → G.graph.Adj u w →
      syncRun (waveMachine dir reqZero) G t w = .err →
      syncRun (waveMachine dir reqZero) G (t + 1) u = .err := by
    intro u w t ht hadj htw
    have hpos : 0 < (nbhdCount (waveMachine dir reqZero) G
        (syncRun (waveMachine dir reqZero) G t) u WaveState.err).val :=
      (nbhdCount_pos_iff _ G _ u WaveState.err).mpr ⟨w, hadj, htw⟩
    rw [syncRun_succ]
    cases hu : syncRun (waveMachine dir reqZero) G t u with
    | init m => exact (hnot_init u t ht m hu).elim
    | err => rw [waveMachine_delta_err]
    | pulse m => rw [waveMachine_delta_pulse]; simp only [hpos, true_or, ↓reduceIte]
    | waiting m => rw [waveMachine_delta_waiting]; simp only [hpos, ↓reduceIte]
    | done m => rw [waveMachine_delta_done]; simp only [hpos, true_or, ↓reduceIte]
  have hi₀_pos : 1 ≤ i₀ := by
    cases i₀ with
    | zero =>
      rw [syncRun_zero, waveMachine_init] at herr
      cases herr
    | succ _ => omega
  have hwalk : ∀ {a b : G.V} (p : G.graph.Walk a b),
      syncRun (waveMachine dir reqZero) G i₀ b = .err →
      syncRun (waveMachine dir reqZero) G (i₀ + p.length) a = .err := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy p' ih =>
      intro hb
      rw [SimpleGraph.Walk.length_cons, ← Nat.add_assoc]
      exact herr_step (by omega) hxy (ih hb)
  have := G.finiteV
  let _ : Fintype G.V := Fintype.ofFinite G.V
  have hreach : ∀ v : G.V, ∃ t, ∀ j ≥ t, syncRun (waveMachine dir reqZero) G j v = .err := by
    intro v
    obtain ⟨p⟩ := G.connected v v₀
    exact ⟨i₀ + p.length, fun j hj ↦ herr_stay v (i₀ + p.length) (hwalk p herr) j hj⟩
  let I := Finset.univ.sup fun v : G.V ↦ (hreach v).choose
  rw [isRejectingRun_iff]
  refine ⟨I, fun j hj v ↦ Or.inr ?_⟩
  exact (hreach v).choose_spec j
    (le_trans (Finset.le_sup (f := fun v ↦ (hreach v).choose) (Finset.mem_univ v)) hj)

private theorem waveMachine_no_err_structure (dir : Dir) (reqZero : Bool)
    (G : LabelledGraph.{u} (ZMod 3))
    (hno_err : ∀ i v, syncRun (waveMachine dir reqZero) G i v ≠ .err) :
    (∀ u w, G.graph.Adj u w → G.label u ≠ G.label w) ∧
    (∀ i ≥ 1, ∀ v,
      syncRun (waveMachine dir reqZero) G i v = .waiting (G.label v) ∨
      syncRun (waveMachine dir reqZero) G i v = .pulse (G.label v) ∨
      syncRun (waveMachine dir reqZero) G i v = .done (G.label v)) ∧
    (∀ i ≥ 1, ∀ v,
      (syncRun (waveMachine dir reqZero) G i v = .pulse (G.label v) →
        syncRun (waveMachine dir reqZero) G (i + 1) v = .done (G.label v)) ∧
      (syncRun (waveMachine dir reqZero) G i v = .done (G.label v) →
        syncRun (waveMachine dir reqZero) G (i + 1) v = .done (G.label v))) := by
  have hno_eq : ∀ u w, G.graph.Adj u w → G.label u ≠ G.label w := by
    intro u w hadj heq
    have hne := hno_err 1 u
    rw [syncRun_succ, syncRun_zero, waveMachine_init, waveMachine_delta_init] at hne
    have hpos : 0 < (nbhdCount (waveMachine dir reqZero) G
        (syncRun (waveMachine dir reqZero) G 0) u (.init (G.label u))).val :=
      (nbhdCount_pos_iff _ G _ u _).mpr
        ⟨w, hadj, by rw [syncRun_zero, waveMachine_init, heq]⟩
    simp only [hpos, ↓reduceIte] at hne
    exact hne rfl
  have hstates : ∀ i ≥ 1, ∀ v,
      syncRun (waveMachine dir reqZero) G i v = .waiting (G.label v) ∨
      syncRun (waveMachine dir reqZero) G i v = .pulse (G.label v) ∨
      syncRun (waveMachine dir reqZero) G i v = .done (G.label v) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro v
      have hne := hno_err 1 v
      rw [syncRun_succ, syncRun_zero, waveMachine_init, waveMachine_delta_init] at hne ⊢
      split_ifs at hne ⊢ with h1 h2 h3 h4
      · exact (hne rfl).elim
      · exact Or.inr (Or.inl (by rw [h4]))
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    | succ k _ ih =>
      intro v
      have hne := hno_err (k + 1) v
      rw [syncRun_succ] at hne ⊢
      rcases ih v with hw | hp | hd
      · rw [hw, waveMachine_delta_waiting] at hne ⊢
        split_ifs at hne ⊢
        · exact (hne rfl).elim
        · exact (hne rfl).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rw [hp, waveMachine_delta_pulse] at hne ⊢
        split_ifs at hne ⊢
        · exact (hne rfl).elim
        · exact Or.inr (Or.inr rfl)
      · rw [hd, waveMachine_delta_done] at hne ⊢
        split_ifs at hne ⊢
        · exact (hne rfl).elim
        · exact Or.inr (Or.inr rfl)
  refine ⟨hno_eq, hstates, fun i _ v ↦ ⟨?_, ?_⟩⟩
  · intro hp
    have hne := hno_err (i + 1) v
    rw [syncRun_succ, hp, waveMachine_delta_pulse] at hne ⊢
    split_ifs at hne ⊢
    · exact (hne rfl).elim
    · rfl
  · intro hd
    have hne := hno_err (i + 1) v
    rw [syncRun_succ, hd, waveMachine_delta_done] at hne ⊢
    split_ifs at hne ⊢
    · exact (hne rfl).elim
    · rfl

private theorem waveMachine_pulse_edge (dir : Dir) (reqZero : Bool)
    (G : LabelledGraph.{u} (ZMod 3))
    (hno_err : ∀ i v, syncRun (waveMachine dir reqZero) G i v ≠ .err)
    {u w : G.V} (hadj : G.graph.Adj u w) (hdir : G.label u = G.label w + (-dir.toZMod3)) :
    (∀ t ≥ 1, syncRun (waveMachine dir reqZero) G t u = .pulse (G.label u) →
      syncRun (waveMachine dir reqZero) G (t + 1) w = .pulse (G.label w)) ∧
    (∀ t ≥ 1, syncRun (waveMachine dir reqZero) G t w = .pulse (G.label w) →
      2 ≤ t ∧ syncRun (waveMachine dir reqZero) G (t - 1) u = .pulse (G.label u)) := by
  obtain ⟨_, hstates, hmono⟩ := waveMachine_no_err_structure dir reqZero G hno_err
  constructor
  · intro t ht hpu
    have hpos : 0 < (nbhdCount (waveMachine dir reqZero) G
        (syncRun (waveMachine dir reqZero) G t) w (.pulse (G.label w + (-dir.toZMod3)))).val :=
      (nbhdCount_pos_iff _ G _ w _).mpr ⟨u, hadj.symm, by rw [hpu, hdir]⟩
    have hne := hno_err (t + 1) w
    rcases hstates t ht w with hw | hp | hd
    · rw [syncRun_succ, hw, waveMachine_delta_waiting] at hne ⊢
      simp only [hpos, ↓reduceIte] at hne ⊢
      split_ifs at hne ⊢
      · exact (hne rfl).elim
      · exact (hne rfl).elim
      · rfl
    · rw [syncRun_succ, hp, waveMachine_delta_pulse] at hne
      have hdisj : 0 < (nbhdCount (waveMachine dir reqZero) G
          (syncRun (waveMachine dir reqZero) G t) w .err).val ∨
          0 < (nbhdCount (waveMachine dir reqZero) G
            (syncRun (waveMachine dir reqZero) G t) w (.pulse (G.label w + (-dir.toZMod3)))).val ∨
          0 < (nbhdCount (waveMachine dir reqZero) G
            (syncRun (waveMachine dir reqZero) G t) w
              (.waiting (G.label w + (-dir.toZMod3)))).val := Or.inr (Or.inl hpos)
      simp only [hdisj, ↓reduceIte] at hne
      exact (hne rfl).elim
    · rw [syncRun_succ, hd, waveMachine_delta_done] at hne
      have hdisj : 0 < (nbhdCount (waveMachine dir reqZero) G
          (syncRun (waveMachine dir reqZero) G t) w .err).val ∨
          0 < (nbhdCount (waveMachine dir reqZero) G
            (syncRun (waveMachine dir reqZero) G t) w
              (.pulse (G.label w + (-dir.toZMod3)))).val := Or.inr hpos
      simp only [hdisj, ↓reduceIte] at hne
      exact (hne rfl).elim
  · intro t ht hpw
    cases t with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        exfalso
        have hpos : 0 < (nbhdCount (waveMachine dir reqZero) G
            (syncRun (waveMachine dir reqZero) G 0) w (.init (G.label w + (-dir.toZMod3)))).val :=
          (nbhdCount_pos_iff _ G _ w _).mpr
            ⟨u, hadj.symm, by rw [syncRun_zero, waveMachine_init, hdir]⟩
        have hne0 : (nbhdCount (waveMachine dir reqZero) G
            (syncRun (waveMachine dir reqZero) G 0) w (.init (G.label w + (-dir.toZMod3)))).val ≠
            0 := by omega
        rw [syncRun_succ, syncRun_zero, waveMachine_init, waveMachine_delta_init] at hpw
        simp only [hne0, ↓reduceIte] at hpw
        split_ifs at hpw
      | succ k' =>
        have hk : 1 ≤ k' + 1 := by omega
        refine ⟨by omega, ?_⟩
        have hkw : syncRun (waveMachine dir reqZero) G (k' + 1) w = .waiting (G.label w) := by
          rcases hstates (k' + 1) hk w with hw | hp | hd
          · exact hw
          · have h1 := (hmono (k' + 1) hk w).1 hp
            rw [hpw] at h1; cases h1
          · have h1 := (hmono (k' + 1) hk w).2 hd
            rw [hpw] at h1; cases h1
        rw [syncRun_succ, hkw, waveMachine_delta_waiting] at hpw
        have hno_wd : ¬ (0 < (nbhdCount (waveMachine dir reqZero) G
            (syncRun (waveMachine dir reqZero) G (k' + 1)) w
              (.waiting (G.label w + (-dir.toZMod3)))).val ∨
            0 < (nbhdCount (waveMachine dir reqZero) G
              (syncRun (waveMachine dir reqZero) G (k' + 1)) w
                (.done (G.label w + (-dir.toZMod3)))).val) := by
          split_ifs at hpw with h1 h2 h3
          exact h3
        rcases hstates (k' + 1) hk u with hwu | hpu | hdu
        · exfalso
          apply hno_wd
          left
          exact (nbhdCount_pos_iff _ G _ w _).mpr ⟨u, hadj.symm, by rw [hwu, hdir]⟩
        · exact hpu
        · exfalso
          apply hno_wd
          right
          exact (nbhdCount_pos_iff _ G _ w _).mpr ⟨u, hadj.symm, by rw [hdu, hdir]⟩

/-- Exact consistency of `waveMachine` on all finite connected `ZMod 3`-labelled graphs. -/
theorem waveMachine_consistent (dir : Dir) (reqZero : Bool) :
    IsConsistentOn (waveMachine dir reqZero) (stdScheduler.{u} .sync .weak) Set.univ := by
  rw [isConsistentOn_sync_iff]
  intro G _
  by_cases herr : ∃ i v, syncRun (waveMachine dir reqZero) G i v = .err
  · rcases herr with ⟨i₀, v₀, h⟩
    exact Or.inr (waveMachine_err_propagate dir reqZero G h)
  · push Not at herr
    obtain ⟨hno_eq, hstates, hmono⟩ := waveMachine_no_err_structure dir reqZero G herr
    have hdone_stay : ∀ v i, 1 ≤ i →
        syncRun (waveMachine dir reqZero) G i v = .done (G.label v) →
        ∀ j ≥ i, syncRun (waveMachine dir reqZero) G j v = .done (G.label v) := by
      intro v i hi hd j hji
      induction j, hji using Nat.le_induction with
      | base => exact hd
      | succ k hk ih => exact (hmono k (le_trans hi hk) v).2 ih
    by_cases hp : ∃ v, ∃ i ≥ 1, syncRun (waveMachine dir reqZero) G i v = .pulse (G.label v)
    · rcases hp with ⟨v₀, i₀, hi₀, hv₀⟩
      have hall_pulse : ∀ v : G.V,
          ∃ t ≥ 1, syncRun (waveMachine dir reqZero) G t v = .pulse (G.label v) := by
        intro v
        obtain ⟨p⟩ := G.connected v₀ v
        have hwalk : ∀ {a b : G.V}, G.graph.Walk a b →
            (∃ t ≥ 1, syncRun (waveMachine dir reqZero) G t a = .pulse (G.label a)) →
            ∃ t ≥ 1, syncRun (waveMachine dir reqZero) G t b = .pulse (G.label b) := by
          intro a b p
          induction p with
          | nil => exact id
          | @cons x y z hxy _ ih =>
            rintro ⟨t, ht, hpx⟩
            apply ih
            rcases (zmod3_ne_iff_dir dir (G.label x) (G.label y)).mp (hno_eq x y hxy) with
              hxy_dir | hyx_dir
            · exact ⟨t + 1, by omega,
                (waveMachine_pulse_edge dir reqZero G herr hxy hxy_dir).1 t ht hpx⟩
            · obtain ⟨ht2, hpy⟩ :=
                (waveMachine_pulse_edge dir reqZero G herr hxy.symm hyx_dir).2 t ht hpx
              exact ⟨t - 1, by omega, hpy⟩
        exact hwalk p ⟨i₀, hi₀, hv₀⟩
      have := G.finiteV
      let _ : Fintype G.V := Fintype.ofFinite G.V
      let T : ℕ := (Finset.univ.sup fun v : G.V ↦ (hall_pulse v).choose) + 1
      left
      rw [isAcceptingRun_iff]
      refine ⟨T, fun j hj v ↦ ⟨G.label v, Or.inr ?_⟩⟩
      obtain ⟨htv, hpv⟩ := (hall_pulse v).choose_spec
      have hle : (hall_pulse v).choose + 1 ≤ T :=
        Nat.add_le_add_right
          (Finset.le_sup (f := fun v ↦ (hall_pulse v).choose) (Finset.mem_univ v)) 1
      exact hdone_stay v ((hall_pulse v).choose + 1) (by omega)
        ((hmono _ htv v).1 hpv) j (le_trans hle hj)
    · push Not at hp
      right
      rw [isRejectingRun_iff]
      refine ⟨1, fun i hi v ↦ Or.inl ⟨G.label v, Or.inr ?_⟩⟩
      rcases hstates i hi v with hw | hpu | hd
      · exact hw
      · exact (hp v i hi hpu).elim
      · exfalso
        have hdone_from_pulse : ∀ k ≥ 1,
            syncRun (waveMachine dir reqZero) G k v = .done (G.label v) →
            ∃ j ≥ 1, syncRun (waveMachine dir reqZero) G j v = .pulse (G.label v) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base =>
            intro hd1
            rw [syncRun_succ, syncRun_zero, waveMachine_init, waveMachine_delta_init] at hd1
            split_ifs at hd1
          | succ k hk ih =>
            intro hdk
            rcases hstates k hk v with hwk | hpk | hdk'
            · rw [syncRun_succ, hwk, waveMachine_delta_waiting] at hdk
              split_ifs at hdk
            · exact ⟨k, hk, hpk⟩
            · exact ih hdk'
        obtain ⟨j, hj, hpj⟩ := hdone_from_pulse i hi hd
        exact hp v j hj hpj

/-- Exact depth-layering characterization of graphs accepted by `waveMachine dir reqZero`. -/
theorem waveMachine_accepts_iff (dir : Dir) (reqZero : Bool)
    (G : LabelledGraph.{u} (ZMod 3)) :
    IsAcceptingRun (waveMachine dir reqZero) (syncRun (waveMachine dir reqZero) G) ↔
      ∃ depth : G.V → ℕ,
        (reqZero = true → ∀ v, depth v = 0 → G.label v = 0) ∧
        (∀ u w, G.graph.Adj u w →
          (G.label u = G.label w + (-dir.toZMod3) ∧ depth u + 1 = depth w) ∨
          (G.label w = G.label u + (-dir.toZMod3) ∧ depth w + 1 = depth u)) ∧
        (∀ v, 0 < depth v →
          ∃ u, G.graph.Adj v u ∧ G.label u = G.label v + (-dir.toZMod3)) := by
  constructor
  · intro hacc
    have hno_err : ∀ i v, syncRun (waveMachine dir reqZero) G i v ≠ .err := by
      intro i v heq
      exact not_acceptingRun_and_rejectingRun _ hacc (waveMachine_err_propagate dir reqZero G heq)
    obtain ⟨hno_eq, hstates, hmono⟩ := waveMachine_no_err_structure dir reqZero G hno_err
    have hdone_stay : ∀ v i, 1 ≤ i →
        syncRun (waveMachine dir reqZero) G i v = .done (G.label v) →
        ∀ j ≥ i, syncRun (waveMachine dir reqZero) G j v = .done (G.label v) := by
      intro v i hi hd j hji
      induction j, hji using Nat.le_induction with
      | base => exact hd
      | succ k hk ih => exact (hmono k (le_trans hi hk) v).2 ih
    have hpulse_unique : ∀ v i j, 1 ≤ i → 1 ≤ j →
        syncRun (waveMachine dir reqZero) G i v = .pulse (G.label v) →
        syncRun (waveMachine dir reqZero) G j v = .pulse (G.label v) → i = j := by
      intro v i j hi hj hpi hpj
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hd := hdone_stay v (i + 1) (by omega) ((hmono i hi v).1 hpi) j hlt
        rw [hpj] at hd; cases hd
      · have hd := hdone_stay v (j + 1) (by omega) ((hmono j hj v).1 hpj) i hgt
        rw [hpi] at hd; cases hd
    have hdone_from_pulse : ∀ v k, 1 ≤ k →
        syncRun (waveMachine dir reqZero) G k v = .done (G.label v) →
        ∃ j ≥ 1, syncRun (waveMachine dir reqZero) G j v = .pulse (G.label v) := by
      intro v k hk
      induction k, hk using Nat.le_induction with
      | base =>
        intro hd1
        rw [syncRun_succ, syncRun_zero, waveMachine_init, waveMachine_delta_init] at hd1
        split_ifs at hd1
      | succ k hk ih =>
        intro hdk
        rcases hstates k hk v with hwk | hpk | hdk'
        · rw [syncRun_succ, hwk, waveMachine_delta_waiting] at hdk
          split_ifs at hdk
        · exact ⟨k, hk, hpk⟩
        · exact ih hdk'
    have hall_pulse : ∀ v : G.V,
        ∃ t ≥ 1, syncRun (waveMachine dir reqZero) G t v = .pulse (G.label v) := by
      intro v
      rcases (isAcceptingRun_iff _ _).mp hacc with ⟨I, hI⟩
      have hIv := hI (max I 1) (le_max_left _ _) v
      rcases hIv with ⟨n, hp | hd⟩
      · rcases hstates (max I 1) (le_max_right _ _) v with hw | hp' | hd'
        · rw [hw] at hp; cases hp
        · exact ⟨max I 1, le_max_right _ _, hp'⟩
        · rw [hd'] at hp; cases hp
      · rcases hstates (max I 1) (le_max_right _ _) v with hw | hp' | hd'
        · rw [hw] at hd; cases hd
        · exact ⟨max I 1, le_max_right _ _, hp'⟩
        · exact hdone_from_pulse v (max I 1) (le_max_right _ _) hd'
    let time : G.V → ℕ := fun v ↦ (hall_pulse v).choose
    have htime_pos : ∀ v, 1 ≤ time v := fun v ↦ (hall_pulse v).choose_spec.1
    have htime_pulse : ∀ v, syncRun (waveMachine dir reqZero) G (time v) v = .pulse (G.label v) :=
      fun v ↦ (hall_pulse v).choose_spec.2
    refine ⟨fun v ↦ time v - 1, ?_, ?_, ?_⟩
    · intro hreq v hv0
      dsimp only [] at hv0
      have ht1 : time v = 1 := by have := htime_pos v; omega
      have hp1 := htime_pulse v
      rw [ht1, syncRun_succ, syncRun_zero, waveMachine_init, waveMachine_delta_init] at hp1
      simp only [hreq, ↓reduceIte] at hp1
      split_ifs at hp1 with h1 h2 h3
      exact h3
    · intro u w hadj
      dsimp only []
      rcases (zmod3_ne_iff_dir dir (G.label u) (G.label w)).mp (hno_eq u w hadj) with hdir | hdir
      · left
        have hpw := (waveMachine_pulse_edge dir reqZero G hno_err hadj hdir).1
          (time u) (htime_pos u) (htime_pulse u)
        have hteq := hpulse_unique w (time u + 1) (time w) (by omega) (htime_pos w) hpw
          (htime_pulse w)
        exact ⟨hdir, by have := htime_pos u; have := htime_pos w; omega⟩
      · right
        have hpu := (waveMachine_pulse_edge dir reqZero G hno_err hadj.symm hdir).1
          (time w) (htime_pos w) (htime_pulse w)
        have hteq := hpulse_unique u (time w + 1) (time u) (by omega) (htime_pos u) hpu
          (htime_pulse u)
        exact ⟨hdir, by have := htime_pos u; have := htime_pos w; omega⟩
    · intro v hvpos
      dsimp only [] at hvpos
      have ht2 : 2 ≤ time v := by have := htime_pos v; omega
      let k := time v - 1
      have hk1 : 1 ≤ k := by omega
      have htk : time v = k + 1 := by omega
      have hpv := htime_pulse v
      rw [htk] at hpv
      have hkw : syncRun (waveMachine dir reqZero) G k v = .waiting (G.label v) := by
        rcases hstates k hk1 v with hw | hp | hd
        · exact hw
        · have := (hmono k hk1 v).1 hp; rw [hpv] at this; cases this
        · have := (hmono k hk1 v).2 hd; rw [hpv] at this; cases this
      rw [syncRun_succ, hkw, waveMachine_delta_waiting] at hpv
      have hpos : 0 < (nbhdCount (waveMachine dir reqZero) G
          (syncRun (waveMachine dir reqZero) G k) v (.pulse (G.label v + (-dir.toZMod3)))).val := by
        split_ifs at hpv with h1 h2 h3
        exact h2
      obtain ⟨u, hadj, hpu⟩ := (nbhdCount_pos_iff _ G _ v _).mp hpos
      rcases hstates k hk1 u with hwu | hpu' | hdu
      · rw [hwu] at hpu; cases hpu
      · rw [hpu'] at hpu
        exact ⟨u, hadj, WaveState.pulse.inj hpu⟩
      · rw [hdu] at hpu; cases hpu
  · rintro ⟨depth, hreq, hedge, hpred⟩
    have hno_eq : ∀ u w, G.graph.Adj u w → G.label u ≠ G.label w := by
      intro u w hadj heq
      rcases hedge u w hadj with ⟨h, _⟩ | ⟨h, _⟩
      · rw [heq] at h; exact zmod3_add_neg_dir_ne_self dir (G.label w) h.symm
      · rw [heq] at h; exact zmod3_add_neg_dir_ne_self dir (G.label w) h.symm
    have hpred_depth : ∀ {v u : G.V}, G.graph.Adj v u →
        G.label u = G.label v + (-dir.toZMod3) → depth u + 1 = depth v := by
      intro v u hadj hlab
      rcases hedge v u hadj with ⟨h, _⟩ | ⟨_, hd⟩
      · exfalso
        have h1 : G.label v = G.label v + (-dir.toZMod3) + (-dir.toZMod3) := by
          rw [← hlab]; exact h
        have h2 : ∀ (d : Dir) (x : ZMod 3), x + (-d.toZMod3) + (-d.toZMod3) ≠ x := by decide
        exact h2 dir (G.label v) h1.symm
      · exact hd
    have hrun : ∀ t ≥ 1, ∀ v : G.V,
        syncRun (waveMachine dir reqZero) G t v =
          if t < depth v + 1 then .waiting (G.label v)
          else if t = depth v + 1 then .pulse (G.label v)
          else .done (G.label v) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        intro v
        rw [syncRun_succ, syncRun_zero, waveMachine_init, waveMachine_delta_init]
        have hneq0 : ¬ 0 < (nbhdCount (waveMachine dir reqZero) G
            (syncRun (waveMachine dir reqZero) G 0) v (.init (G.label v))).val := by
          intro hpos
          obtain ⟨w, hadj, hw⟩ := (nbhdCount_pos_iff _ G _ v _).mp hpos
          rw [syncRun_zero, waveMachine_init] at hw
          exact hno_eq v w hadj (WaveState.init.inj hw).symm
        simp only [hneq0, ↓reduceIte]
        by_cases hd0 : depth v = 0
        · have hnoprev : (nbhdCount (waveMachine dir reqZero) G
              (syncRun (waveMachine dir reqZero) G 0) v
                (.init (G.label v + (-dir.toZMod3)))).val = 0 := by
            rw [nbhdCount_eq_zero_iff]
            intro u hadj hu
            rw [syncRun_zero, waveMachine_init] at hu
            have hdu := hpred_depth hadj (WaveState.init.inj hu)
            omega
          simp only [hd0, Nat.zero_add, lt_self_iff_false, ↓reduceIte, hnoprev]
          by_cases hr : reqZero = true
          · simp only [hr, ↓reduceIte, hreq hr v hd0]
          · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        · have hposprev : (nbhdCount (waveMachine dir reqZero) G
              (syncRun (waveMachine dir reqZero) G 0) v
                (.init (G.label v + (-dir.toZMod3)))).val ≠ 0 := by
            obtain ⟨u, hadj, hlu⟩ := hpred v (by omega)
            have hpos : 0 < (nbhdCount (waveMachine dir reqZero) G
                (syncRun (waveMachine dir reqZero) G 0) v
                  (.init (G.label v + (-dir.toZMod3)))).val :=
              (nbhdCount_pos_iff _ G _ v _).mpr
                ⟨u, hadj, by rw [syncRun_zero, waveMachine_init, hlu]⟩
            omega
          have hlt : 1 < depth v + 1 := by omega
          simp only [hlt, ↓reduceIte, hposprev]
          split_ifs <;> rfl
      | succ k hk ih =>
        intro v
        have hno_err_k : ¬ 0 < (nbhdCount (waveMachine dir reqZero) G
            (syncRun (waveMachine dir reqZero) G k) v .err).val := by
          intro hpos
          obtain ⟨u, _, hu⟩ := (nbhdCount_pos_iff _ G _ v _).mp hpos
          rw [ih u] at hu
          split_ifs at hu
        have hprev_eq : ∀ {u : G.V}, G.graph.Adj v u →
            G.label u = G.label v + (-dir.toZMod3) →
            syncRun (waveMachine dir reqZero) G k u =
              if k < depth v then .waiting (G.label v + (-dir.toZMod3))
              else if k = depth v then .pulse (G.label v + (-dir.toZMod3))
              else .done (G.label v + (-dir.toZMod3)) := by
          intro u hadj hlu
          have hdu := hpred_depth hadj hlu
          rw [ih u, hlu, hdu]
        have hlabel_of_state : ∀ {u : G.V} {s : WaveState},
            syncRun (waveMachine dir reqZero) G k u = s →
            ∀ m, (s = .waiting m ∨ s = .pulse m ∨ s = .done m) → G.label u = m := by
          intro u s hsu m hm
          rw [ih u] at hsu
          split_ifs at hsu <;> rcases hm with h | h | h <;> rw [← hsu] at h <;> cases h <;> rfl
        rw [syncRun_succ, ih v]
        by_cases hlt : k < depth v + 1
        · simp only [hlt, ↓reduceIte, waveMachine_delta_waiting, hno_err_k]
          by_cases hkeq : k = depth v
          · have heq' : k + 1 = depth v + 1 := by omega
            simp only [heq', lt_self_iff_false, ↓reduceIte]
            obtain ⟨u₀, hadj₀, hlu₀⟩ := hpred v (by omega)
            have hp0 : 0 < (nbhdCount (waveMachine dir reqZero) G
                (syncRun (waveMachine dir reqZero) G k) v
                  (.pulse (G.label v + (-dir.toZMod3)))).val := by
              refine (nbhdCount_pos_iff _ G _ v _).mpr ⟨u₀, hadj₀, ?_⟩
              rw [hprev_eq hadj₀ hlu₀]
              simp [hkeq]
            have hnowd : ¬ (0 < (nbhdCount (waveMachine dir reqZero) G
                (syncRun (waveMachine dir reqZero) G k) v
                  (.waiting (G.label v + (-dir.toZMod3)))).val ∨
                0 < (nbhdCount (waveMachine dir reqZero) G
                  (syncRun (waveMachine dir reqZero) G k) v
                    (.done (G.label v + (-dir.toZMod3)))).val) := by
              rintro (h | h)
              · obtain ⟨u, hadj, hu⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
                have hlu := hlabel_of_state hu _ (Or.inl rfl)
                rw [hprev_eq hadj hlu] at hu
                simp [hkeq] at hu
              · obtain ⟨u, hadj, hu⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
                have hlu := hlabel_of_state hu _ (Or.inr (Or.inr rfl))
                rw [hprev_eq hadj hlu] at hu
                simp [hkeq] at hu
            simp only [hp0, hnowd, ↓reduceIte]
          · have hklt : k < depth v := by omega
            have hlt' : k + 1 < depth v + 1 := by omega
            simp only [hlt', ↓reduceIte]
            have hnop : ¬ 0 < (nbhdCount (waveMachine dir reqZero) G
                (syncRun (waveMachine dir reqZero) G k) v
                  (.pulse (G.label v + (-dir.toZMod3)))).val := by
              intro hpos
              obtain ⟨u, hadj, hu⟩ := (nbhdCount_pos_iff _ G _ v _).mp hpos
              have hlu := hlabel_of_state hu _ (Or.inr (Or.inl rfl))
              rw [hprev_eq hadj hlu] at hu
              simp [hklt] at hu
            simp only [hnop, ↓reduceIte]
        · by_cases hkeq : k = depth v + 1
          · have hlt' : ¬ (depth v + 1) + 1 < depth v + 1 := by omega
            have heq' : ¬ (depth v + 1) + 1 = depth v + 1 := by omega
            simp only [hlt, ↓reduceIte]
            simp only [hkeq, ↓reduceIte, waveMachine_delta_pulse, hlt', heq']
            have hnopw : ¬ (0 < (nbhdCount (waveMachine dir reqZero) G
                (syncRun (waveMachine dir reqZero) G k) v .err).val ∨
                0 < (nbhdCount (waveMachine dir reqZero) G
                  (syncRun (waveMachine dir reqZero) G k) v
                    (.pulse (G.label v + (-dir.toZMod3)))).val ∨
                0 < (nbhdCount (waveMachine dir reqZero) G
                  (syncRun (waveMachine dir reqZero) G k) v
                    (.waiting (G.label v + (-dir.toZMod3)))).val) := by
              rintro (h | h | h)
              · exact hno_err_k h
              · obtain ⟨u, hadj, hu⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
                have hlu := hlabel_of_state hu _ (Or.inr (Or.inl rfl))
                rw [hprev_eq hadj hlu] at hu
                have h1 : ¬ k < depth v := by omega
                have h2 : ¬ k = depth v := by omega
                simp [h1, h2] at hu
              · obtain ⟨u, hadj, hu⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
                have hlu := hlabel_of_state hu _ (Or.inl rfl)
                rw [hprev_eq hadj hlu] at hu
                have h1 : ¬ k < depth v := by omega
                have h2 : ¬ k = depth v := by omega
                simp [h1, h2] at hu
            simp only [hkeq] at hnopw
            simp only [hnopw, ↓reduceIte]
          · have hlt' : ¬ k + 1 < depth v + 1 := by omega
            have heq' : ¬ k + 1 = depth v + 1 := by omega
            simp only [hlt, hkeq, ↓reduceIte, waveMachine_delta_done]
            simp only [hlt', heq', ↓reduceIte]
            have hnop : ¬ (0 < (nbhdCount (waveMachine dir reqZero) G
                (syncRun (waveMachine dir reqZero) G k) v .err).val ∨
                0 < (nbhdCount (waveMachine dir reqZero) G
                  (syncRun (waveMachine dir reqZero) G k) v
                    (.pulse (G.label v + (-dir.toZMod3)))).val) := by
              rintro (h | h)
              · exact hno_err_k h
              · obtain ⟨u, hadj, hu⟩ := (nbhdCount_pos_iff _ G _ v _).mp h
                have hlu := hlabel_of_state hu _ (Or.inr (Or.inl rfl))
                rw [hprev_eq hadj hlu] at hu
                have h1 : ¬ k < depth v := by omega
                have h2 : ¬ k = depth v := by omega
                simp [h1, h2] at hu
            simp only [hnop, ↓reduceIte]
    have := G.finiteV
    let _ : Fintype G.V := Fintype.ofFinite G.V
    let T : ℕ := (Finset.univ.sup depth) + 2
    rw [isAcceptingRun_iff]
    refine ⟨T, fun i hi v ↦ ⟨G.label v, Or.inr ?_⟩⟩
    have hle : depth v ≤ Finset.univ.sup depth :=
      Finset.le_sup (f := depth) (Finset.mem_univ v)
    rw [hrun i (by omega) v]
    have h1 : ¬ i < depth v + 1 := by omega
    have h2 : ¬ i = depth v + 1 := by omega
    simp [h1, h2]

/-- Forward `dA$f` wave automaton (`dir = .right`, origins must carry label `0`). -/
def forwardWaveAut : DistributedAutomaton.{u} (ZMod 3) where
  Q := ULift.{u} WaveState
  machine := (waveMachine .right true).uliftQ.{0, u, 0}
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G hG
    rw [syncRun_eq_inducedRun, DistributedMachine.uliftQ_isAcceptingRun_iff,
      DistributedMachine.uliftQ_isRejectingRun_iff, ← syncRun_eq_inducedRun]
    exact (isConsistentOn_sync_iff _ _ _).mp (waveMachine_consistent .right true) G hG

theorem forwardWaveAut_inClass :
    forwardWaveAut.{u}.InClass ⟨.exist, .stable, .sync, .weak⟩ := by
  rw [RestrictedAutomaton.inClass_iff]
  dsimp only [forwardWaveAut]
  rw [DistributedMachine.uliftQ_matchesClass_iff, machineMatchesClass_iff,
    machineMatchesDet_exist_iff]
  exact ⟨⟨rfl, machineMatchesAcc_stable _⟩, rfl⟩

theorem forwardWaveAut_mem_language_iff (G : LabelledGraph.{u} (ZMod 3)) :
    G ∈ forwardWaveAut.{u}.language ↔
      ∃ depth : G.V → ℕ,
        (∀ v, depth v = 0 → G.label v = 0) ∧
        (∀ u w, G.graph.Adj u w →
          (G.label w = G.label u + 1 ∧ depth u + 1 = depth w) ∨
          (G.label u = G.label w + 1 ∧ depth w + 1 = depth u)) ∧
        (∀ v, 0 < depth v → ∃ u, G.graph.Adj v u ∧ G.label u = G.label v - 1) := by
  rw [RestrictedAutomaton.mem_language_iff, RestrictedAutomaton.accepts_iff]
  have hsync : (∀ σ ∈ (stdScheduler .sync .weak).fair G,
      IsAcceptingRun forwardWaveAut.{u}.machine (inducedRun forwardWaveAut.{u}.machine G σ)) ↔
      IsAcceptingRun (waveMachine .right true) (syncRun (waveMachine .right true) G) := by
    constructor
    · intro h
      rw [syncRun_eq_inducedRun]
      have h1 := h (syncSchedule G) (syncSchedule_mem_fair .weak G)
      exact (DistributedMachine.uliftQ_isAcceptingRun_iff _ G _).mp h1
    · intro h σ hσ
      dsimp only [forwardWaveAut]
      rw [sync_fair_eq_syncSchedule .weak G hσ, DistributedMachine.uliftQ_isAcceptingRun_iff,
        ← syncRun_eq_inducedRun]
      exact h
  have hsched : forwardWaveAut.{u}.scheduler = stdScheduler .sync .weak := rfl
  rw [hsched, hsync, waveMachine_accepts_iff]
  simp only [Set.mem_univ, true_and, true_implies, Dir.toZMod3_right]
  constructor <;> rintro ⟨depth, h0, hedge, hpred⟩ <;> refine ⟨depth, h0, ?_, ?_⟩
  · intro u w hadj
    rcases hedge u w hadj with ⟨h, hd⟩ | ⟨h, hd⟩
    · left; exact ⟨by rw [h, neg_add_cancel_right], hd⟩
    · right; exact ⟨by rw [h, neg_add_cancel_right], hd⟩
  · intro v hv
    obtain ⟨u, hadj, hlu⟩ := hpred v hv
    exact ⟨u, hadj, by simpa [sub_eq_add_neg] using hlu⟩
  · intro u w hadj
    rcases hedge u w hadj with ⟨h, hd⟩ | ⟨h, hd⟩
    · left; exact ⟨by rw [h, add_neg_cancel_right], hd⟩
    · right; exact ⟨by rw [h, add_neg_cancel_right], hd⟩
  · intro v hv
    obtain ⟨u, hadj, hlu⟩ := hpred v hv
    exact ⟨u, hadj, by simpa [sub_eq_add_neg] using hlu⟩

/-- Backward `dA$f` wave automaton (`dir = .left`, sinks may carry any label). -/
def backwardWaveAut : DistributedAutomaton.{u} (ZMod 3) where
  Q := ULift.{u} WaveState
  machine := (waveMachine .left false).uliftQ.{0, u, 0}
  scheduler := stdScheduler .sync .weak
  consistent := by
    rw [isConsistentOn_sync_iff]
    intro G hG
    rw [syncRun_eq_inducedRun, DistributedMachine.uliftQ_isAcceptingRun_iff,
      DistributedMachine.uliftQ_isRejectingRun_iff, ← syncRun_eq_inducedRun]
    exact (isConsistentOn_sync_iff _ _ _).mp (waveMachine_consistent .left false) G hG

theorem backwardWaveAut_inClass :
    backwardWaveAut.{u}.InClass ⟨.exist, .stable, .sync, .weak⟩ := by
  rw [RestrictedAutomaton.inClass_iff]
  dsimp only [backwardWaveAut]
  rw [DistributedMachine.uliftQ_matchesClass_iff, machineMatchesClass_iff,
    machineMatchesDet_exist_iff]
  exact ⟨⟨rfl, machineMatchesAcc_stable _⟩, rfl⟩

theorem backwardWaveAut_mem_language_iff (G : LabelledGraph.{u} (ZMod 3)) :
    G ∈ backwardWaveAut.{u}.language ↔
      ∃ codepth : G.V → ℕ,
        (∀ u w, G.graph.Adj u w →
          (G.label u = G.label w + 1 ∧ codepth u + 1 = codepth w) ∨
          (G.label w = G.label u + 1 ∧ codepth w + 1 = codepth u)) ∧
        (∀ v, 0 < codepth v → ∃ w, G.graph.Adj v w ∧ G.label w = G.label v + 1) := by
  rw [RestrictedAutomaton.mem_language_iff, RestrictedAutomaton.accepts_iff]
  have hsync : (∀ σ ∈ (stdScheduler .sync .weak).fair G,
      IsAcceptingRun backwardWaveAut.{u}.machine (inducedRun backwardWaveAut.{u}.machine G σ)) ↔
      IsAcceptingRun (waveMachine .left false) (syncRun (waveMachine .left false) G) := by
    constructor
    · intro h
      rw [syncRun_eq_inducedRun]
      have h1 := h (syncSchedule G) (syncSchedule_mem_fair .weak G)
      exact (DistributedMachine.uliftQ_isAcceptingRun_iff _ G _).mp h1
    · intro h σ hσ
      dsimp only [backwardWaveAut]
      rw [sync_fair_eq_syncSchedule .weak G hσ, DistributedMachine.uliftQ_isAcceptingRun_iff,
        ← syncRun_eq_inducedRun]
      exact h
  have hsched : backwardWaveAut.{u}.scheduler = stdScheduler .sync .weak := rfl
  rw [hsched, hsync, waveMachine_accepts_iff]
  simp only [Set.mem_univ, true_and, Bool.false_eq_true, false_implies, Dir.toZMod3_left, neg_neg]

/-- `dA$f` distributed automaton recognizing the class `NQLG` of numbered quasi-linear graphs. -/
noncomputable def nqlgAut : DistributedAutomaton.{u} (ZMod 3) :=
  intersectAutomaton forwardWaveAut.{u} (backwardWaveAut.{u}.restrict forwardWaveAut.{u}.language)
    forwardWaveAut_inClass
    (backwardWaveAut.{u}.restrict_inClass _ backwardWaveAut_inClass)

/-- `nqlgAut` is a `dA$f`-automaton whose language is exactly `NQLG`. -/
theorem nqlgAut_spec :
    nqlgAut.{u}.InClass ⟨.exist, .stable, .sync, .weak⟩ ∧
    nqlgAut.{u}.language = { G | IsNQLG G } := by
  have hinter := lem_intersection forwardWaveAut.{u}
    (backwardWaveAut.{u}.restrict forwardWaveAut.{u}.language)
    forwardWaveAut_inClass
    (backwardWaveAut.{u}.restrict_inClass _ backwardWaveAut_inClass)
  refine ⟨hinter.1, ?_⟩
  ext G
  change G ∈ (intersectAutomaton forwardWaveAut.{u}
    (backwardWaveAut.{u}.restrict forwardWaveAut.{u}.language)
    forwardWaveAut_inClass
    (backwardWaveAut.{u}.restrict_inClass _ backwardWaveAut_inClass)).language ↔ IsNQLG G
  rw [hinter.2, backwardWaveAut.{u}.restrict_language]
  simp only [Set.mem_inter_iff, and_self_left, forwardWaveAut_mem_language_iff,
    backwardWaveAut_mem_language_iff, isNQLG_iff]
  constructor
  · rintro ⟨⟨depth, h0, hf_edge, hf_pred⟩, ⟨codepth, hb_edge, hb_pred⟩⟩
    have hlab : ∀ n : ℕ, ∀ v : G.V, depth v = n → G.label v = (n : ZMod 3) := by
      intro n
      induction n with
      | zero => intro v hv; simpa using h0 v hv
      | succ n ih =>
        intro v hv
        obtain ⟨u, hadj, hlu⟩ := hf_pred v (by omega)
        have hdu : depth u = n := by
          rcases hf_edge v u hadj with ⟨h, _⟩ | ⟨_, hd⟩
          · exfalso
            exact zmod3_add_one_ne_sub_one (G.label v) (h.symm.trans hlu)
          · omega
        have h1 := ih u hdu
        rw [h1] at hlu
        have := congrArg (fun x : ZMod 3 ↦ x + 1) hlu
        simpa [sub_add_cancel] using this.symm
    have hbad2 : ∀ x : ZMod 3, x + (1 + 1) ≠ x := by decide
    have hsum_adj : ∀ {u w : G.V}, G.graph.Adj u w →
        depth u + codepth u = depth w + codepth w := by
      intro u w hadj
      rcases hf_edge u w hadj with ⟨hl, hdf⟩ | ⟨hl, hdf⟩
      · rcases hb_edge u w hadj with ⟨hl', _⟩ | ⟨_, hdb⟩
        · exfalso
          have h1 : G.label w = G.label w + (1 + 1) := by
            rw [← add_assoc, ← hl']; exact hl
          exact hbad2 (G.label w) h1.symm
        · omega
      · rcases hb_edge u w hadj with ⟨_, hdb⟩ | ⟨hl', _⟩
        · omega
        · exfalso
          have h1 : G.label u = G.label u + (1 + 1) := by
            rw [← add_assoc, ← hl']; exact hl
          exact hbad2 (G.label u) h1.symm
    obtain ⟨v₀⟩ := G.connected.nonempty
    let M : ℕ := depth v₀ + codepth v₀
    have hsum_const : ∀ v : G.V, depth v + codepth v = M := by
      intro v
      obtain ⟨p⟩ := G.connected v v₀
      have hwalk : ∀ {a b : G.V}, G.graph.Walk a b →
          depth a + codepth a = depth b + codepth b := by
        intro a b p
        induction p with
        | nil => rfl
        | @cons x y z hxy _ ih => exact (hsum_adj hxy).trans ih
      exact hwalk p
    refine ⟨M + 1, by omega, fun v ↦ ⟨depth v, by have := hsum_const v; omega⟩, ?_, ?_, ?_, ?_⟩
    · intro v; exact hlab (depth v) v rfl
    · intro u w hadj
      rcases hf_edge u w hadj with ⟨_, hd⟩ | ⟨_, hd⟩
      · exact Or.inl hd
      · exact Or.inr hd
    · intro v hv
      obtain ⟨u, hadj, hlu⟩ := hf_pred v hv
      refine ⟨u, hadj, ?_⟩
      rcases hf_edge v u hadj with ⟨h, _⟩ | ⟨_, hd⟩
      · exfalso
        exact zmod3_add_one_ne_sub_one (G.label v) (h.symm.trans hlu)
      · exact hd
    · intro v hv
      dsimp only [] at hv
      have hco : 0 < codepth v := by have := hsum_const v; omega
      obtain ⟨w, hadj, hlw⟩ := hb_pred v hco
      refine ⟨w, hadj, ?_⟩
      rcases hf_edge v w hadj with ⟨_, hd⟩ | ⟨h, _⟩
      · exact hd
      · exfalso
        have h1 : G.label v = G.label v + (1 + 1) := by
          rw [← add_assoc, ← hlw]; exact h
        exact hbad2 (G.label v) h1.symm
  · rintro ⟨m, hm, layer, hlab, hedge, hpred, hsucc⟩
    refine ⟨⟨fun v ↦ (layer v).val, ?_, ?_, ?_⟩, ⟨fun v ↦ (m - 1) - (layer v).val, ?_, ?_⟩⟩
    · intro v hv
      dsimp only [] at hv
      rw [hlab v, hv]
      rfl
    · intro u w hadj
      rcases hedge u w hadj with hd | hd
      · left; exact ⟨by rw [hlab w, hlab u, ← hd]; push_cast; rfl, hd⟩
      · right; exact ⟨by rw [hlab u, hlab w, ← hd]; push_cast; rfl, hd⟩
    · intro v hv
      obtain ⟨u, hadj, hdu⟩ := hpred v hv
      refine ⟨u, hadj, ?_⟩
      have h1 : G.label v = G.label u + 1 := by rw [hlab v, hlab u, ← hdu]; push_cast; rfl
      rw [h1, add_sub_cancel_right]
    · intro u w hadj
      dsimp only []
      have hu := (layer u).isLt
      have hw := (layer w).isLt
      rcases hedge u w hadj with hd | hd
      · right; exact ⟨by rw [hlab w, hlab u, ← hd]; push_cast; rfl, by omega⟩
      · left; exact ⟨by rw [hlab u, hlab w, ← hd]; push_cast; rfl, by omega⟩
    · intro v hv
      dsimp only [] at hv
      have hvlt : (layer v).val + 1 < m := by omega
      obtain ⟨w, hadj, hdw⟩ := hsucc v hvlt
      exact ⟨w, hadj, by rw [hlab w, hlab v, ← hdw]; push_cast; rfl⟩

/-! ### `DA$f` Recognizer for `NLG` -/

/-- `DA$f` distributed automaton recognizing the class `NLG` of numbered linear graphs. -/
noncomputable def nlgAut : DistributedAutomaton.{u} (ZMod 3) :=
  intersectAutomaton localMod3CountAut.{u}
    (DistributedAutomaton.restrict
      (forwardWaveAut.{u}.existToCount forwardWaveAut_inClass)
      localMod3CountAut.{u}.language)
    localMod3CountAut_spec.1
    (DistributedAutomaton.restrict_inClass
      (forwardWaveAut.{u}.existToCount forwardWaveAut_inClass)
      localMod3CountAut.{u}.language
      (forwardWaveAut.{u}.existToCount_inClass forwardWaveAut_inClass))

/-- `nlgAut` is a `DA$f`-automaton whose language is exactly `NLG`. -/
theorem nlgAut_spec :
    nlgAut.{u}.InClass ⟨.count, .stable, .sync, .weak⟩ ∧
    nlgAut.{u}.language = { G | IsNLG G } := by
  have hinter := lem_intersection localMod3CountAut.{u}
    (DistributedAutomaton.restrict
      (forwardWaveAut.{u}.existToCount forwardWaveAut_inClass)
      localMod3CountAut.{u}.language)
    localMod3CountAut_spec.1
    (DistributedAutomaton.restrict_inClass
      (forwardWaveAut.{u}.existToCount forwardWaveAut_inClass)
      localMod3CountAut.{u}.language
      (forwardWaveAut.{u}.existToCount_inClass forwardWaveAut_inClass))
  refine ⟨hinter.1, ?_⟩
  ext G
  change G ∈ (intersectAutomaton localMod3CountAut.{u}
    (DistributedAutomaton.restrict
      (forwardWaveAut.{u}.existToCount forwardWaveAut_inClass)
      localMod3CountAut.{u}.language)
    localMod3CountAut_spec.1
    (DistributedAutomaton.restrict_inClass
      (forwardWaveAut.{u}.existToCount forwardWaveAut_inClass)
      localMod3CountAut.{u}.language
      (forwardWaveAut.{u}.existToCount_inClass forwardWaveAut_inClass))).language ↔ IsNLG G
  rw [hinter.2, DistributedAutomaton.restrict_language,
    RestrictedAutomaton.existToCount_language, localMod3CountAut_spec.2]
  simp only [Set.mem_inter_iff, and_self_left, Set.mem_ofPred_eq, forwardWaveAut_mem_language_iff]
  constructor
  · rintro ⟨hvalid, ⟨depth, h0, hedge, hpred⟩⟩
    obtain ⟨v_start⟩ := G.connected.nonempty
    have hex0 : ∃ v₀ : G.V, depth v₀ = 0 := by
      have hdesc : ∀ k : ℕ, ∀ v : G.V, depth v = k → ∃ v₀ : G.V, depth v₀ = 0 := by
        intro k
        induction k with
        | zero => intro v hv; exact ⟨v, hv⟩
        | succ k ih =>
          intro v hv
          obtain ⟨u, hadj, hlu⟩ := hpred v (by omega)
          have hdu : depth u = k := by
            rcases hedge v u hadj with ⟨h, _⟩ | ⟨_, hd⟩
            · exfalso
              exact zmod3_add_one_ne_sub_one (G.label v) (h.symm.trans hlu)
            · omega
          exact ih u hdu
      exact hdesc (depth v_start) v_start rfl
    rcases hex0 with ⟨v₀, hv₀⟩
    refine isNLG_of_locallyMod3Valid_of_origin hvalid ⟨v₀, h0 v₀ hv₀, ?_⟩
    intro w hadj hlabw
    rcases hedge v₀ w hadj with ⟨h, _⟩ | ⟨_, hd⟩
    · rw [h0 v₀ hv₀, zero_add] at h
      rw [h] at hlabw
      exact absurd hlabw (by decide)
    · omega
  · intro hnlg
    refine ⟨?_, ?_⟩
    · rcases (isNLG_iff G).mp hnlg with ⟨m, hm, e, hadj, hlab⟩
      rw [isLocallyMod3Valid_iff]
      refine ⟨?_, ?_⟩
      · intro u w hwu
        have h1 := (hadj (e.symm u) (e.symm w)).mp
          (by simpa only [Equiv.apply_symm_apply] using hwu)
        have hu : G.label u = ((e.symm u).val : ZMod 3) := by
          have := hlab (e.symm u); simpa only [Equiv.apply_symm_apply] using this
        have hw : G.label w = ((e.symm w).val : ZMod 3) := by
          have := hlab (e.symm w); simpa only [Equiv.apply_symm_apply] using this
        rw [hu, hw]
        rcases h1 with h | h
        · rw [← h]; push_cast; exact zmod3_ne_add_one _
        · rw [← h]; push_cast; exact (zmod3_ne_add_one _).symm
      · intro v w₁ w₂ h1 h2 hleq
        have ha₁ := (hadj (e.symm v) (e.symm w₁)).mp
          (by simpa only [Equiv.apply_symm_apply] using h1)
        have ha₂ := (hadj (e.symm v) (e.symm w₂)).mp
          (by simpa only [Equiv.apply_symm_apply] using h2)
        have hl₁ : G.label w₁ = ((e.symm w₁).val : ZMod 3) := by
          have := hlab (e.symm w₁); simpa only [Equiv.apply_symm_apply] using this
        have hl₂ : G.label w₂ = ((e.symm w₂).val : ZMod 3) := by
          have := hlab (e.symm w₂); simpa only [Equiv.apply_symm_apply] using this
        rw [hl₁, hl₂] at hleq
        have hbad : ∀ x : ZMod 3, (x + 1) + 1 ≠ x := by decide
        rcases ha₁ with h1' | h1' <;> rcases ha₂ with h2' | h2'
        · exact e.symm.injective (Fin.ext (by omega))
        · exfalso
          have he1 : ((e.symm w₁).val : ZMod 3) = ((e.symm v).val : ZMod 3) + 1 := by
            rw [← h1']; push_cast; rfl
          have he2 : ((e.symm v).val : ZMod 3) = ((e.symm w₂).val : ZMod 3) + 1 := by
            rw [← h2']; push_cast; rfl
          exact hbad _ (by rw [← he2, ← he1, hleq])
        · exfalso
          have he1 : ((e.symm w₂).val : ZMod 3) = ((e.symm v).val : ZMod 3) + 1 := by
            rw [← h2']; push_cast; rfl
          have he2 : ((e.symm v).val : ZMod 3) = ((e.symm w₁).val : ZMod 3) + 1 := by
            rw [← h1']; push_cast; rfl
          exact hbad _ (by rw [← he2, ← he1, ← hleq])
        · exact e.symm.injective (Fin.ext (by omega))
    · have hnq := hnlg.isNQLG
      rcases (isNQLG_iff G).mp hnq with ⟨m, hm, layer, hlab, hedge, hpred, _⟩
      refine ⟨fun v ↦ (layer v).val, ?_, ?_, ?_⟩
      · intro v hv; dsimp only [] at hv; rw [hlab v, hv]; rfl
      · intro u w hadj
        rcases hedge u w hadj with hd | hd
        · left; exact ⟨by rw [hlab w, hlab u, ← hd]; push_cast; rfl, hd⟩
        · right; exact ⟨by rw [hlab u, hlab w, ← hd]; push_cast; rfl, hd⟩
      · intro v hv
        obtain ⟨u, hadj, hdu⟩ := hpred v hv
        refine ⟨u, hadj, ?_⟩
        have h1 : G.label v = G.label u + 1 := by rw [hlab v, hlab u, ← hdu]; push_cast; rfl
        rw [h1, add_sub_cancel_right]

end Papers.arxiv_2504_07339
