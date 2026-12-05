module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.Encoding
public import Papers.arxiv_2509_14091.MaxGenReachPromiseSing
public import Papers.arxiv_2509_14091.PSPACEUpper
public import Papers.arxiv_2509_14091.QBFHardness
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Complexity.Problems.MaxTwoSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Theorem 6: One-Player Eve Maximum Generalised Reachability

This module formalizes Section 5.1 of the paper (`thm:maxgrev`, `main.tex:655–675`) together with
the remark on `MaxGenReachPromise` with targets of size 2 (`main.tex:798, 818`) and the DAG /
pathwidth-2 strengthening noted in the Discussion (`main.tex:811`):

* **Theorem 6(1)**: `eveMaxGenReachSingleton_mem_P` (`EveMaxGenReachSingleton ∈ P`), derived from
  Theorem 10(1) (`maxGenReachPromiseSingleton_mem_P`) via the one-player Eve equivalence
  `evWinsMaxGenReach_iff_promise_of_isEveOnly`.
* **Theorem 6(2) Upper Bound**: `eveMaxGenReach_mem_NP` (`EveMaxGenReach ∈ NP`), via a bounded
  path verifier of length `|F| · |V|` backed by `evWinsMaxGenReach_iff_winMaxInSteps`.
* **Theorem 6(2) Lower Bound & Completeness**: `eveMaxGenReachSizeTwoDAGPW2_npHard`,
  `eveMaxGenReachSizeTwo_npHard`, `eveMaxGenReach_npHard`, `eveMaxGenReach_npComplete`,
  `eveMaxGenReachSizeTwo_npComplete`, and `maxGenReachPromiseSizeTwo_npHard` via `MaxTwoSAT_npHard`
  and `qbfExpandedGame 2`.
-/

public section

namespace Papers.arxiv_2509_14091

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Theorem 6(1): `EveMaxGenReachSingleton ∈ P` -/

/-- **Theorem 6(1) (`thm:maxgrev`, `main.tex:662`)**: one-player Eve `MaxGenReach` with singleton
target sets is in `P`. -/
theorem eveMaxGenReachSingleton_mem_P : EveMaxGenReachSingleton ∈ P encMaxGenReach := by
  obtain ⟨dec, hdec_poly, hdec_iff⟩ := maxGenReachPromiseSingleton_mem_P
  refine ⟨fun x => isEveOnlyBool x.game && dec x, ?_, fun x => ?_⟩
  · exact bool_and.comp
      ((computableInPolyTime_isEveOnlyBool.comp computableInPolyTime_maxGenReach_game).prod
        hdec_poly)
  · simp only [mem_EveMaxGenReachSingleton_iff, Bool.and_eq_true,
      isEveOnlyBool_eq_true_iff, ← hdec_iff, mem_MaxGenReachPromiseSingleton_iff]
    constructor
    · rintro ⟨hEve, hSing, hWin⟩
      exact ⟨hEve, hSing, (x.game.evWinsMaxGenReach_iff_promise_of_isEveOnly hEve x.game.start
        x.threshold).mp hWin⟩
    · rintro ⟨hEve, hSing, hProm⟩
      exact ⟨hEve, hSing, (x.game.evWinsMaxGenReach_iff_promise_of_isEveOnly hEve x.game.start
        x.threshold).mpr hProm⟩

/-! ### Theorem 6(2) Upper Bound: `EveMaxGenReach ∈ NP` -/

/-- Replay state for the `EveMaxGenReach` path verifier: `(ok, currentVertex, visitedBits)`. -/
private abbrev EvePathState : Type := Bool × ℕ × List Bool

/-- Encoding of `EvePathState`. -/
private abbrev encEvePathState : EvePathState ↪ List Bool :=
  encPair encBool (encPair encUnary encBits)

/-- Split certificate bits `w` into `R` consecutive blocks of length `B`. -/
private def evePathBlocks (B R : ℕ) (w : List Bool) : List (List Bool) :=
  (List.range R).map fun r => (w.drop (B * r)).take B

/-- One step of path replay: decode the next vertex as `blk.idxOf true`, verify adjacency, and
update the visited-target bitvector. -/
private def evePathStep (G : GenReachGame) (st : EvePathState) (blk : List Bool) : EvePathState :=
  let v := blk.idxOf true
  if st.1 && decide (v < G.numVerts) && adjAt G st.2.1 v then
    (true, v, updateVisBits G st.2.2 v)
  else
    (false, st.2.1, st.2.2)

/-- Polynomial-time verifier for `EveMaxGenReach`. -/
private def evePathVerifier (x : MaxGenReachInstance × List Bool) : Bool :=
  let G := x.1.game
  let k := x.1.threshold
  if isEveOnlyBool G && decide (k ≤ G.numTargets) then
    let init : EvePathState := (true, G.start.val, hitBits G G.start.val)
    let fin := (evePathBlocks G.numVerts (G.numTargets * G.numVerts) x.2).foldl
      (evePathStep G) init
    fin.1 && decide (k ≤ countDistinctVis G fin.2.2)
  else false

/-- Left-associative union accumulation for `hitAt` along a walk. -/
private theorem union_foldl_hitAt (G : GenReachGame)
    (A : Finset (Finset (Fin G.numVerts))) (ls : List (Fin G.numVerts)) :
    A ∪ ls.foldl (fun acc w => acc ∪ hitAt G w) ∅ =
      ls.foldl (fun acc w => acc ∪ hitAt G w) A := by
  induction ls generalizing A with
  | nil => simp
  | cons w ws ihws =>
    simp only [List.foldl_cons, Finset.empty_union]
    rw [← ihws (A ∪ hitAt G w), ← ihws (hitAt G w), Finset.union_assoc]

/-- Extract a concrete winning finite walk of length `t` from `WinMaxInSteps` on an Eve-only
game. -/
private theorem exists_walk_of_winMaxInSteps_of_isEveOnly (G : GenReachGame) (k : ℕ)
    (hEve : G.IsEveOnly) :
    ∀ (t : ℕ) (u : Fin G.numVerts) (S : Finset (Finset (Fin G.numVerts))),
      WinMaxInSteps G k t u S →
      ∃ vs : List (Fin G.numVerts), vs.length = t ∧
        (∀ i (hi : i < vs.length),
          G.adj (if _ : i = 0 then u else vs[i - 1]'(by omega)) (vs[i]'hi) = true) ∧
        k ≤ (S ∪ vs.foldl (fun acc v => acc ∪ hitAt G v) ∅).card := by
  intro t
  induction t with
  | zero =>
    intro u S hwin
    refine ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    simpa [winMaxInSteps_zero] using hwin
  | succ t ih =>
    intro u S hwin
    by_cases hk : k ≤ S.card
    · -- Already won: extend arbitrarily for `t + 1` steps via `deadlockFree`
      have hwalk : ∀ (m : ℕ) (w : Fin G.numVerts),
          ∃ vs : List (Fin G.numVerts), vs.length = m ∧
            ∀ i (hi : i < vs.length),
              G.adj (if _ : i = 0 then w else vs[i - 1]'(by omega)) (vs[i]'hi) = true := by
        intro m
        induction m with
        | zero => intro _; exact ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
        | succ m ihm =>
          intro w
          obtain ⟨v, hv⟩ := G.deadlockFree w
          obtain ⟨rest, hlen, hadj⟩ := ihm v
          refine ⟨v :: rest, by simp [hlen], fun i hi => ?_⟩
          cases i with
          | zero => simpa using hv
          | succ j =>
            cases j with
            | zero =>
              have h0 := hadj 0 (by simp only [List.length_cons] at hi; omega)
              simpa using h0
            | succ j' =>
              have hj := hadj (j' + 1) (by simp only [List.length_cons] at hi; omega)
              simpa using hj
      obtain ⟨vs, hlen, hadj⟩ := hwalk (t + 1) u
      exact ⟨vs, hlen, hadj, hk.trans (Finset.card_le_card Finset.subset_union_left)⟩
    · simp only [winMaxInSteps_succ, hk, hEve u, ↓reduceIte] at hwin
      obtain ⟨v, huv, hvwin⟩ := hwin
      obtain ⟨rest, hlen, hadj, hcard⟩ := ih v (S ∪ hitAt G v) hvwin
      refine ⟨v :: rest, by simp [hlen], fun i hi => ?_, ?_⟩
      · cases i with
        | zero => simpa using huv
        | succ j =>
          cases j with
          | zero =>
            have h0 := hadj 0 (by simp only [List.length_cons] at hi; omega)
            simpa using h0
          | succ j' =>
            have hj := hadj (j' + 1) (by simp only [List.length_cons] at hi; omega)
            simpa using hj
      · have h1 : S ∪ hitAt G v ∪ rest.foldl (fun acc w => acc ∪ hitAt G w) ∅ =
            S ∪ (v :: rest).foldl (fun acc w => acc ∪ hitAt G w) ∅ := by
          simp only [List.foldl_cons, Finset.empty_union]
          rw [← union_foldl_hitAt G (hitAt G v) rest, Finset.union_assoc]
        rwa [← h1]

/-- Encode a single vertex `v : Fin B` as a `B`-bit indicator block whose `idxOf true` is `v`. -/
private def vertBlock (B : ℕ) (v : Fin B) : List Bool :=
  List.replicate v.val false ++ true :: List.replicate (B - v.val - 1) false

private theorem length_vertBlock (B : ℕ) (v : Fin B) : (vertBlock B v).length = B := by
  simp only [vertBlock, List.length_append, List.length_replicate, List.length_cons]
  omega

private theorem idxOf_vertBlock (B : ℕ) (v : Fin B) : (vertBlock B v).idxOf true = v.val := by
  rw [vertBlock, List.idxOf_append_of_notMem (by simp), List.idxOf_cons_self]
  simp

private theorem evePathBlocks_flatMap_vertBlock (B : ℕ) :
    ∀ (vs : List (Fin B)) (pad : List Bool),
      evePathBlocks B vs.length (vs.flatMap (vertBlock B) ++ pad) =
        vs.map (vertBlock B) := by
  intro vs pad
  refine List.ext_getElem (by simp [evePathBlocks]) fun r hr _ => ?_
  simp only [evePathBlocks, List.length_map, List.length_range] at hr
  simp only [evePathBlocks, List.getElem_map, List.getElem_range]
  -- Drop `B * r` bits from `vs.flatMap (vertBlock B) ++ pad` leaves `vertBlock B vs[r]` at front
  have hlen_take : ((vs.take r).flatMap (vertBlock B)).length = B * r := by
    rw [List.length_flatMap]
    have hmap : ((vs.take r).map fun v => (vertBlock B v).length) =
        List.replicate (vs.take r).length B := by
      refine List.ext_getElem (by simp) fun j hj _ => ?_
      simp only [List.length_map] at hj
      simp only [List.getElem_map, List.getElem_replicate]
      exact length_vertBlock B _
    rw [hmap, List.sum_replicate, smul_eq_mul, List.length_take, Nat.min_eq_left (by omega),
      Nat.mul_comm]
  have hsplit : vs = vs.take r ++ vs[r] :: vs.drop (r + 1) := by
    conv_lhs => rw [← List.take_append_drop r vs]
    congr 1
    exact List.drop_eq_getElem_cons hr
  conv_lhs => rw [hsplit]
  rw [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc,
    List.drop_append_of_le_length hlen_take.ge, ← hlen_take, List.drop_length, List.nil_append,
    List.take_append_of_le_length (length_vertBlock B _).ge,
    List.take_of_length_le (length_vertBlock B _).le]

/-- Replaying `evePathStep` over any list of blocks yields a valid finite walk when `fin.1 = true`.
-/
private theorem foldl_evePathStep_sound (G : GenReachGame) :
    ∀ (bs : List (List Bool)) (u : Fin G.numVerts)
      (S : Finset (Finset (Fin G.numVerts))) (vis : List Bool),
      VisRepresents G vis S →
      (bs.foldl (evePathStep G) (true, u.val, vis)).1 = true →
      ∃ (v : Fin G.numVerts) (S' : Finset (Finset (Fin G.numVerts)))
        (walk : List (Fin G.numVerts)),
        (bs.foldl (evePathStep G) (true, u.val, vis)).2.1 = v.val ∧
        VisRepresents G (bs.foldl (evePathStep G) (true, u.val, vis)).2.2 S' ∧
        walk.length = bs.length ∧
        (∀ i (hi : i < walk.length),
          G.adj (if _ : i = 0 then u else walk[i - 1]'(by omega)) (walk[i]'hi) = true) ∧
        S' = S ∪ walk.foldl (fun acc w => acc ∪ hitAt G w) ∅ := by
  intro bs
  induction bs with
  | nil =>
    intro u S vis hrep _
    exact ⟨u, S, [], rfl, hrep, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), by simp⟩
  | cons b bs ih =>
    intro u S vis hrep hok
    have hfalse_stay : ∀ (ls : List (List Bool)) (x : ℕ) (vs : List Bool),
        (ls.foldl (evePathStep G) (false, x, vs)).1 = false := by
      intro ls
      induction ls with
      | nil => intro _ _; rfl
      | cons _ ts ihts =>
        intro x vs
        rw [List.foldl_cons]
        simp only [evePathStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ihts x vs
    rw [List.foldl_cons] at hok
    by_cases hcond : (decide (b.idxOf true < G.numVerts) && adjAt G u.val (b.idxOf true)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hlt, hadj⟩ := hcond
      let v : Fin G.numVerts := ⟨b.idxOf true, hlt⟩
      have hadj' : G.adj u v = true := by rwa [adjAt_eq G u v] at hadj
      have hstep : evePathStep G (true, u.val, vis) b =
          (true, v.val, updateVisBits G vis v.val) := by
        dsimp only [evePathStep]
        have hc : (true && decide (b.idxOf true < G.numVerts) && adjAt G u.val (b.idxOf true)) =
            true := by simp [hlt, hadj]
        simp only [hc, ↓reduceIte]; rfl
      rw [hstep] at hok
      obtain ⟨v', S', rest, hv', hrep', hlen', hadj_rest, hS'⟩ :=
        ih v (S ∪ hitAt G v) (updateVisBits G vis v.val) (visRepresents_update hrep v) hok
      refine ⟨v', S', v :: rest, ?_, ?_, by simp [hlen'], fun i hi => ?_, ?_⟩
      · simpa only [List.foldl_cons, hstep] using hv'
      · simpa only [List.foldl_cons, hstep] using hrep'
      · cases i with
        | zero => simpa using hadj'
        | succ j =>
          cases j with
          | zero =>
            have h0 := hadj_rest 0 (by simp only [List.length_cons] at hi; omega)
            simpa using h0
          | succ j' =>
            have hj := hadj_rest (j' + 1) (by simp only [List.length_cons] at hi; omega)
            simpa using hj
      · rw [hS']
        simp only [List.foldl_cons, Finset.empty_union]
        rw [← union_foldl_hitAt G (hitAt G v) rest, Finset.union_assoc]
    · have hstep : evePathStep G (true, u.val, vis) b = (false, u.val, vis) := by
        dsimp only [evePathStep]
        have hc : (true && decide (b.idxOf true < G.numVerts) &&
            adjAt G u.val (b.idxOf true)) = false := by
          rw [Bool.true_and]
          exact Bool.eq_false_iff.mpr hcond
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [hstep, hfalse_stay] at hok
      exact absurd hok Bool.false_ne_true

/-- Replaying `evePathStep` over the indicator blocks of a valid walk succeeds and tracks visited
targets accurately. -/
private theorem foldl_evePathStep_complete (G : GenReachGame) :
    ∀ (vs : List (Fin G.numVerts)) (u : Fin G.numVerts)
      (S : Finset (Finset (Fin G.numVerts))) (vis : List Bool),
      VisRepresents G vis S →
      (∀ i (hi : i < vs.length),
        G.adj (if _ : i = 0 then u else vs[i - 1]'(by omega)) (vs[i]'hi) = true) →
      ((vs.map (vertBlock G.numVerts)).foldl (evePathStep G) (true, u.val, vis)).1 = true ∧
        VisRepresents G
          ((vs.map (vertBlock G.numVerts)).foldl (evePathStep G) (true, u.val, vis)).2.2
          (S ∪ vs.foldl (fun acc w => acc ∪ hitAt G w) ∅) := by
  intro vs
  induction vs with
  | nil =>
    intro u S vis hrep _
    simpa using hrep
  | cons v rest ih =>
    intro u S vis hrep hadj
    have huv : G.adj u v = true := by
      have h0 := hadj 0 (by simp)
      simp only [↓reduceDIte, List.getElem_cons_zero] at h0
      exact h0
    have hstep : evePathStep G (true, u.val, vis) (vertBlock G.numVerts v) =
        (true, v.val, updateVisBits G vis v.val) := by
      dsimp only [evePathStep]
      rw [idxOf_vertBlock G.numVerts v]
      have hc : (true && decide (v.val < G.numVerts) && adjAt G u.val v.val) = true := by
        rw [adjAt_eq G u v, huv, decide_eq_true v.isLt]; rfl
      simp only [hc, ↓reduceIte]
    have hadj_rest : ∀ i (hi : i < rest.length),
        G.adj (if _ : i = 0 then v else rest[i - 1]'(by omega)) (rest[i]'hi) = true := by
      intro i hi
      cases i with
      | zero =>
        have h1 := hadj 1 (by simp; omega)
        simp only [Nat.one_ne_zero, ↓reduceDIte, Nat.sub_self, List.getElem_cons_zero,
          List.getElem_cons_succ] at h1
        exact h1
      | succ j =>
        have h2 := hadj (j + 2) (by simp; omega)
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceDIte,
          List.getElem_cons_succ] at h2
        exact h2
    have hih := ih v (S ∪ hitAt G v) (updateVisBits G vis v.val) (visRepresents_update hrep v)
      hadj_rest
    have hset : S ∪ (v :: rest).foldl (fun acc w => acc ∪ hitAt G w) ∅ =
        S ∪ hitAt G v ∪ rest.foldl (fun acc w => acc ∪ hitAt G w) ∅ := by
      simp only [List.foldl_cons, Finset.empty_union]
      rw [← union_foldl_hitAt G (hitAt G v) rest, Finset.union_assoc]
    rw [List.map_cons, List.foldl_cons, hstep, hset]
    exact hih

/-- Extend a finite valid walk from `u` to an infinite valid path `π : ℕ → Fin G.numVerts`. -/
private noncomputable def extendWalk (G : GenReachGame) (u : Fin G.numVerts)
    (walk : List (Fin G.numVerts)) : ℕ → Fin G.numVerts
  | 0 => u
  | n + 1 =>
    if h : n < walk.length then walk[n]'h
    else (G.deadlockFree (extendWalk G u walk n)).choose

private theorem isPathFrom_extendWalk (G : GenReachGame) (u : Fin G.numVerts)
    (walk : List (Fin G.numVerts))
    (hadj : ∀ i (hi : i < walk.length),
      G.adj (if _ : i = 0 then u else walk[i - 1]'(by omega)) (walk[i]'hi) = true) :
    G.IsPathFrom u (extendWalk G u walk) := by
  refine ⟨rfl, fun n => ?_⟩
  cases n with
  | zero =>
    dsimp only [extendWalk]
    split_ifs with h0
    · simpa using hadj 0 h0
    · exact (G.deadlockFree u).choose_spec
  | succ m =>
    dsimp only [extendWalk]
    split_ifs with hm1 hm2
    · simpa using hadj (m + 1) hm2
    · exact (G.deadlockFree _).choose_spec
    · omega
    · exact (G.deadlockFree _).choose_spec

private theorem isVerifier_evePathVerifier :
    IsVerifier encMaxGenReach (Polynomial.X ^ 3) evePathVerifier EveMaxGenReach := by
  refine IsVerifier.of_padding (fun x w _ hV => ?_) (fun x hx => ?_)
  · obtain ⟨G, k⟩ := x
    simp only [evePathVerifier] at hV
    split_ifs at hV with hguard
    · simp only [Bool.and_eq_true, isEveOnlyBool_eq_true_iff, decide_eq_true_eq] at hguard hV
      obtain ⟨hEve, hk⟩ := hguard
      obtain ⟨hok, hcnt⟩ := hV
      obtain ⟨_, S', walk, -, hrep', _, hadj_walk, hS'⟩ :=
        foldl_evePathStep_sound G (evePathBlocks G.numVerts (G.numTargets * G.numVerts) w)
          G.start (hitAt G G.start) (hitBits G G.start.val) (visRepresents_hitAt G G.start) hok
      rw [countDistinctVis_eq_card hrep'] at hcnt
      refine ⟨hEve, (G.evWinsMaxGenReach_iff_exists_path_of_isEveOnly hEve G.start k).mpr
        ⟨extendWalk G G.start walk, isPathFrom_extendWalk G G.start walk hadj_walk, ?_⟩⟩
      have hsub : S' ⊆ G.visitedTargets (extendWalk G G.start walk) := by
        rw [hS']
        have hstep_sub : ∀ (A : Finset (Finset (Fin G.numVerts))) (ls : List (Fin G.numVerts)),
            A ⊆ G.visitedTargets (extendWalk G G.start walk) →
            (∀ w ∈ ls, hitAt G w ⊆ G.visitedTargets (extendWalk G G.start walk)) →
            ls.foldl (fun acc w => acc ∪ hitAt G w) A ⊆
              G.visitedTargets (extendWalk G G.start walk) := by
          intro A ls
          induction ls generalizing A with
          | nil => intro hA _; exact hA
          | cons a as ihas =>
            intro hA hall
            exact ihas (A ∪ hitAt G a)
              (Finset.union_subset hA (hall a (List.mem_cons_self ..)))
              (fun w hw => hall w (List.mem_cons_of_mem _ hw))
        refine Finset.union_subset ?_ (hstep_sub ∅ walk (Finset.empty_subset _) fun w hw => ?_)
        · have h0 : extendWalk G G.start walk 0 = G.start := rfl
          rw [← h0]; exact hitAt_subset_visitedTargets G _ 0
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
          have hi1 : extendWalk G G.start walk (i + 1) = walk[i]'hi := by
            simp [extendWalk, hi]
          rw [← hi1]; exact hitAt_subset_visitedTargets G _ (i + 1)
      exact hcnt.trans (Finset.card_le_card hsub)
  · obtain ⟨G, k⟩ := x
    obtain ⟨hEve, hWin⟩ := hx
    have hk : k ≤ G.numTargets := by
      obtain ⟨σ, hσ⟩ := hWin
      have h1 := hσ G.defaultAdamStrategy
      dsimp only at h1
      have h2 : (G.visitedTargets (G.play σ G.defaultAdamStrategy G.start)).card ≤
          G.targetFamily.card :=
        Finset.card_le_card fun F hF => (G.mem_visitedTargets.mp hF).1
      have h3 := G.targetFamily_card_le
      omega
    have hw_steps := (evWinsMaxGenReach_iff_winMaxInSteps G hk).mp hWin
    obtain ⟨vs, hlen, hadj, hcard⟩ :=
      exists_walk_of_winMaxInSteps_of_isEveOnly G k hEve (G.numTargets * G.numVerts) G.start
        (hitAt G G.start) hw_steps
    let u := vs.flatMap (vertBlock G.numVerts)
    have hu_len : u.length = G.numTargets * G.numVerts * G.numVerts := by
      simp only [u, List.length_flatMap]
      have hmap : (vs.map fun v => (vertBlock G.numVerts v).length) =
          List.replicate vs.length G.numVerts := by
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        simp only [List.length_map] at hj
        simp only [List.getElem_map, List.getElem_replicate]
        exact length_vertBlock G.numVerts _
      rw [hmap, List.sum_replicate, smul_eq_mul, hlen]
    have hG_le : (encGame G).length ≤ (encMaxGenReach ⟨G, k⟩).length := by
      have := length_le_encPair_left encGame encNat (G, k)
      simpa using this
    have hV_le : G.numVerts ≤ (encMaxGenReach ⟨G, k⟩).length :=
      G.numVerts_le_length_encode.trans hG_le
    have hT_le : G.numTargets ≤ (encMaxGenReach ⟨G, k⟩).length :=
      G.numTargets_le_length_encode.trans hG_le
    refine ⟨u, ?_, fun pad => ?_⟩
    · simp only [Polynomial.eval_pow, Polynomial.eval_X, hu_len]
      calc G.numTargets * G.numVerts * G.numVerts
          ≤ (encMaxGenReach ⟨G, k⟩).length * (encMaxGenReach ⟨G, k⟩).length *
              (encMaxGenReach ⟨G, k⟩).length :=
            Nat.mul_le_mul (Nat.mul_le_mul hT_le hV_le) hV_le
        _ = (encMaxGenReach ⟨G, k⟩).length ^ 3 := by ring
    · simp only [evePathVerifier]
      have hguard : (isEveOnlyBool G && decide (k ≤ G.numTargets)) = true := by
        rw [Bool.and_eq_true, isEveOnlyBool_eq_true_iff, decide_eq_true_eq]
        exact ⟨hEve, hk⟩
      simp only [hguard, ↓reduceIte]
      have hblks : evePathBlocks G.numVerts (G.numTargets * G.numVerts)
            (u ++ List.replicate pad false) = vs.map (vertBlock G.numVerts) := by
        rw [← hlen]; exact evePathBlocks_flatMap_vertBlock G.numVerts vs _
      rw [hblks]
      obtain ⟨hok, hrep⟩ := foldl_evePathStep_complete G vs G.start (hitAt G G.start)
        (hitBits G G.start.val) (visRepresents_hitAt G G.start) (by simpa [hlen] using hadj)
      rw [Bool.and_eq_true, decide_eq_true_eq, countDistinctVis_eq_card hrep]
      exact ⟨hok, hcard⟩

private theorem length_encEvePathState_step_le (G : GenReachGame) (st : EvePathState)
    (blk : List Bool) :
    (encEvePathState (evePathStep G st blk)).length ≤
      (encEvePathState st).length + 6 * (encGame G).length + 20 := by
  obtain ⟨ok, u, vis⟩ := st
  dsimp only [evePathStep]
  set v := blk.idxOf true
  split_ifs with hcond
  · have hlt : v < G.numVerts := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1.2
    have hlen_vis : (updateVisBits G vis v).length = G.numTargets := length_updateVisBits G vis v
    have hV : G.numVerts ≤ (encGame G).length := G.numVerts_le_length_encode
    have hT : G.numTargets ≤ (encGame G).length := G.numTargets_le_length_encode
    enc_len [encEvePathState]
  · enc_len [encEvePathState]

private theorem computableInPolyTime_evePathVerifier :
    ComputableInPolyTime evePathVerifier (encPair encMaxGenReach encBits) encBool := by
  let encIn := encPair encMaxGenReach encBits
  have hx := fst encMaxGenReach encBits
  have hw := snd encMaxGenReach encBits
  have hG := computableInPolyTime_maxGenReach_game.comp hx
  have hk := computableInPolyTime_maxGenReach_threshold.comp hx
  have hB := computableInPolyTime_numVerts.comp hG
  have hT := computableInPolyTime_numTargets.comp hG
  have hR := unary_mul.comp (hT.prod hB)
  have hblocks : ComputableInPolyTime
      (fun p : MaxGenReachInstance × List Bool =>
        evePathBlocks p.1.game.numVerts (p.1.game.numTargets * p.1.game.numVerts) p.2)
      encIn (encList encBits) := by
    unfold evePathBlocks
    exact mapWithInput (range.comp hR)
      (bitsTakeWithInput
        (bitsDropWithInput (hw.comp (fst encIn encUnary))
          (unary_mul.comp ((hB.comp (fst encIn encUnary)).prod (snd encIn encUnary))))
        (hB.comp (fst encIn encUnary)))
  have hinit : ComputableInPolyTime
      (fun p : MaxGenReachInstance × List Bool =>
        ((true, p.1.game.start.val, hitBits p.1.game p.1.game.start.val) : EvePathState))
      encIn encEvePathState := by
    have hs := computableInPolyTime_startVal.comp hG
    exact (const true).prod (hs.prod (computableInPolyTime_hitBits.comp (hG.prod hs)))
  let encStep := encPair (encPair encIn encEvePathState) encBits
  have hstep : ComputableInPolyTime
      (fun q : ((MaxGenReachInstance × List Bool) × EvePathState) × List Bool =>
        evePathStep q.1.1.1.game q.1.2 q.2)
      encStep encEvePathState := by
    have hX := (fst encIn encEvePathState).comp (fst (encPair encIn encEvePathState) encBits)
    have hst := (snd encIn encEvePathState).comp (fst (encPair encIn encEvePathState) encBits)
    have hblk := snd (encPair encIn encEvePathState) encBits
    have hGs := hG.comp hX
    have hBs := hB.comp hX
    have hok := (fst encBool (encPair encUnary encBits)).comp hst
    have hrest := (snd encBool (encPair encUnary encBits)).comp hst
    have hu := (fst encUnary encBits).comp hrest
    have hvis := (snd encUnary encBits).comp hrest
    have hv := idxOfWithInput (bitsToList.comp hblk) (const true)
    have hcond := bool_and.comp
      ((bool_and.comp (hok.prod (unary_lt' hv hBs))).prod
        (computableInPolyTime_adjAt.comp ((hGs.prod hu).prod hv)))
    have hvis' := computableInPolyTime_updateVisBits.comp ((hGs.prod hvis).prod hv)
    exact ite hcond ((const true).prod (hv.prod hvis')) ((const false).prod (hu.prod hvis))
  have hfold := foldlWithInput_of_bounded_growth (encA := encBits) (encL := encList encBits)
    (step := fun x : MaxGenReachInstance × List Bool => evePathStep x.1.game)
    hinit ⟨hblocks, hstep, inferInstance, inferInstance⟩
    (growth := fun x => 6 * (encIn x).length + 20)
    ⟨((PolyBounded.const 6).mul .self).add (.const 20),
      fun x st b _ => (length_encEvePathState_step_le x.1.game st b).trans (by
        have h1 := length_le_encPair_left encMaxGenReach encBits x
        have h2 := length_le_encPair_left encGame encNat (x.1.game, x.1.threshold)
        dsimp only at h2
        have h3 : (encMaxGenReach x.1).length =
            (encPair encGame encNat (x.1.game, x.1.threshold)).length := rfl
        have h4 : (encIn x).length = (encPair encMaxGenReach encBits x).length := rfl
        omega)⟩
  have hfin_ok := (fst encBool (encPair encUnary encBits)).comp hfold
  have hfin_vis := (snd encUnary encBits).comp ((snd encBool (encPair encUnary encBits)).comp hfold)
  have hcnt := computableInPolyTime_countDistinctVis.comp (hG.prod hfin_vis)
  have hres := bool_and.comp (hfin_ok.prod (binary_le' hk (unary_to_binary.comp hcnt)))
  have hguard := bool_and.comp
    ((computableInPolyTime_isEveOnlyBool.comp hG).prod (binary_le' hk (unary_to_binary.comp hT)))
  exact ite hguard hres (const false)

/-- **Theorem 6(2) Upper Bound (`thm:maxgrev`, `main.tex:663, 674`)**:
`EveMaxGenReach ∈ NP`. -/
theorem eveMaxGenReach_mem_NP : EveMaxGenReach ∈ NP encMaxGenReach :=
  ⟨Polynomial.X ^ 3, evePathVerifier, computableInPolyTime_evePathVerifier,
    isVerifier_evePathVerifier⟩

/-! ### Theorem 6(2) Lower Bound, Completeness, and `MaxGenReachPromiseSizeTwo` NP-Hardness -/

/-- Two-player `MaxGenReachPromise` restricted to target sets of size `2` (`main.tex:798, 818`). -/
@[expose]
def MaxGenReachPromiseSizeTwo : Set MaxGenReachInstance :=
  {x | x.game.AllTargetsCard 2 ∧ x.game.EvWinsMaxGenReachPromise x.threshold}

/-- One-player Eve `MaxGenReach` restricted to target sets of size `2` on DAGs of pathwidth `≤ 2`
(`main.tex:663, 811`). -/
@[expose]
def EveMaxGenReachSizeTwoDAGPW2 : Set MaxGenReachInstance :=
  {x | x.game.IsEveOnly ∧ x.game.IsDAGWithSinkLoops ∧ x.game.simpleGraph.pathwidth ≤ 2 ∧
    x.game.AllTargetsCard 2 ∧ x.game.EvWinsMaxGenReach x.threshold}

private theorem getD_map_true_fst (vs : List ℕ) (i : ℕ) :
    ((vs.map fun v => (true, v)).getD i (true, 0)).1 = true := by
  by_cases hlt : i < (vs.map fun v => (true, v)).length
  · rw [List.getD_eq_getElem _ _ hlt, List.getElem_map]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]

/-- `qbfExpandedGame w` with all-existential quantifiers is a one-player Eve game. -/
theorem qbfExpandedGame_isEveOnly (w : ℕ) (vs : List ℕ) (ψ : CNF ℕ) :
    (qbfExpandedGame w (vs.map fun v => (true, v)) ψ).IsEveOnly := by
  intro u
  change (if _ : _ then ((vs.map fun v => (true, v)).getD _ (true, 0)).1 else true) = true
  split_ifs
  · exact getD_map_true_fst vs _
  · rfl

private theorem noInstGenReach_isEveOnly (w : ℕ) (hw : 0 < w) :
    (noInstGenReach w hw).IsEveOnly := fun _ => rfl

/-- Karp reduction from `MaxTwoSAT` to `EveMaxGenReachSizeTwoDAGPW2`. -/
@[expose]
def max2SATToEveMaxGR (x : MaxTwoSATInstance) : MaxGenReachInstance :=
  if x.formula.all fun c => decide (c.length ≤ 2) then
    ⟨qbfExpandedGame 2 (x.formula.vars.map fun v => (true, v)) x.formula, x.target⟩
  else
    ⟨noInstGenReach 2 (by decide), 1⟩

private theorem mem_vars_of_mem_clause {φ : CNF ℕ} {c : Clause ℕ} {l : Literal ℕ}
    (hc : c ∈ φ) (hl : l ∈ c) : l.1 ∈ φ.vars :=
  CNF.mem_vars.2 ⟨c, hc, l.2, by simpa using hl⟩

private theorem max2SATToEveMaxGR_props (x : MaxTwoSATInstance) :
    (max2SATToEveMaxGR x).game.IsEveOnly ∧
    (max2SATToEveMaxGR x).game.IsDAGWithSinkLoops ∧
    (max2SATToEveMaxGR x).game.simpleGraph.pathwidth ≤ 2 ∧
    (max2SATToEveMaxGR x).game.AllTargetsCard 2 ∧
    ((max2SATToEveMaxGR x).game.EvWinsMaxGenReach (max2SATToEveMaxGR x).threshold ↔
      x ∈ MaxTwoSAT) := by
  by_cases hlen : (x.formula.all fun c => decide (c.length ≤ 2)) = true
  · have hEq : max2SATToEveMaxGR x =
        ⟨qbfExpandedGame 2 (x.formula.vars.map fun v => (true, v)) x.formula, x.target⟩ := by
      simp [max2SATToEveMaxGR, hlen]
    rw [hEq]
    have hlen' : ∀ c ∈ x.formula, c.length ≤ 2 := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hlen
    have hclosed : ∀ c ∈ x.formula, ∀ l ∈ c,
        l.1 ∈ (x.formula.vars.map fun v => (true, v)).map Prod.snd := by
      intro c hc l hl
      rw [List.map_map]
      simpa using mem_vars_of_mem_clause hc hl
    refine ⟨qbfExpandedGame_isEveOnly 2 x.formula.vars x.formula,
      qbfExpandedGame_isDAGWithSinkLoops 2 _ _,
      qbfExpandedGame_pathwidth_le_two 2 _ _,
      qbfExpandedGame_allTargetsCard 2 _ _, ?_⟩
    rw [evWinsMaxGenReach_qbfExpandedGame_iff (by decide : 0 < 2) _ x.formula hlen' hclosed
      x.target, qbfGameEval_exists_vars]
    change (∃ τ, (∀ v ∉ x.formula.vars, τ v = false) ∧
        x.target ≤ x.formula.countP (Clause.eval τ)) ↔
      (∀ c ∈ x.formula, c.length ≤ 2) ∧ ∃ σ, x.target ≤ x.formula.countP (Clause.eval σ)
    constructor
    · rintro ⟨τ, -, hτ⟩; exact ⟨hlen', τ, hτ⟩
    · rintro ⟨-, σ, hσ⟩
      refine ⟨fun v => if v ∈ x.formula.vars then σ v else false,
        fun v hv => by simp [hv], ?_⟩
      have hcongr : x.formula.countP
            (Clause.eval fun v => if v ∈ x.formula.vars then σ v else false) =
          x.formula.countP (Clause.eval σ) :=
        CNF.countP_eval_congr fun v hv => by simp [hv]
      rwa [hcongr]
  · have hEq : max2SATToEveMaxGR x = ⟨noInstGenReach 2 (by decide), 1⟩ := by
      simp [max2SATToEveMaxGR, hlen]
    rw [hEq]
    refine ⟨noInstGenReach_isEveOnly 2 (by decide),
      noInstGenReach_isDAGWithSinkLoops 2 (by decide),
      noInstGenReach_pathwidth_le_two 2 (by decide),
      noInstGenReach_allTargetsCard 2 (by decide), ?_⟩
    have hno := noInstGenReach_not_evWinsMaxGenReach 2 (by decide) (le_refl 1)
    change (noInstGenReach 2 (by decide)).EvWinsMaxGenReach 1 ↔
      (∀ c ∈ x.formula, c.length ≤ 2) ∧ ∃ σ, x.target ≤ x.formula.countP (Clause.eval σ)
    refine ⟨fun h => absurd h hno, fun h => ?_⟩
    exfalso
    apply hlen
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact h.1

private theorem computableInPolyTime_max2SATToEveMaxGR :
    ComputableInPolyTime max2SATToEveMaxGR encMaxTwoSAT encMaxGenReach := by
  have hφ : ComputableInPolyTime (fun x : MaxTwoSATInstance => x.formula) encMaxTwoSAT encCNF :=
    encMaxTwoSAT_formula_polyTime (id' (encIn := encMaxTwoSAT))
  have hk : ComputableInPolyTime (fun x : MaxTwoSATInstance => x.target) encMaxTwoSAT encNat :=
    encMaxTwoSAT_target_polyTime (id' (encIn := encMaxTwoSAT))
  have hcond : ComputableInPolyTime
      (fun x : MaxTwoSATInstance => x.formula.all fun c => decide (c.length ≤ 2))
      encMaxTwoSAT encBool := by
    refine allWithInput hφ ?_
    exact unary_le' ((length_list (encPair encNat encBool)).comp (snd encMaxTwoSAT _)) (const 2)
  have hvars : ComputableInPolyTime (fun x : MaxTwoSATInstance => x.formula.vars)
      encMaxTwoSAT (encList encNat) :=
    SAT.computableInPolyTime_vars.comp hφ
  have hqs : ComputableInPolyTime
      (fun x : MaxTwoSATInstance => x.formula.vars.map fun v => (true, v))
      encMaxTwoSAT (encList (encPair encBool encNat)) :=
    mapWithInput hvars ((const true).prod (snd encMaxTwoSAT encNat))
  have hgame := (computableInPolyTime_qbfExpandedGame 2).comp (hqs.prod hφ)
  have hmain := computableInPolyTime_maxGenReach_mk hgame hk
  exact ite hcond hmain (const (encOut := encMaxGenReach) ⟨noInstGenReach 2 (by decide), 1⟩)

/-- **Theorem 6(2) DAG + Pathwidth-2 Strengthening (`main.tex:663, 811`)**:
`EveMaxGenReachSizeTwoDAGPW2` is `NP`-hard. -/
theorem eveMaxGenReachSizeTwoDAGPW2_npHard :
    NPHard encMaxGenReach EveMaxGenReachSizeTwoDAGPW2 := by
  refine MaxTwoSAT_npHard.trans ⟨max2SATToEveMaxGR, computableInPolyTime_max2SATToEveMaxGR,
    fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := max2SATToEveMaxGR_props x
  simp only [EveMaxGenReachSizeTwoDAGPW2, Set.mem_ofPred_eq, h1, h2, h3, h4, true_and, h5]

/-- **Theorem 6(2) (`thm:maxgrev`, `main.tex:663`)**: `EveMaxGenReachSizeTwo` is `NP`-hard. -/
theorem eveMaxGenReachSizeTwo_npHard : NPHard encMaxGenReach EveMaxGenReachSizeTwo := by
  refine MaxTwoSAT_npHard.trans ⟨max2SATToEveMaxGR, computableInPolyTime_max2SATToEveMaxGR,
    fun x => ?_⟩
  obtain ⟨h1, _, _, h4, h5⟩ := max2SATToEveMaxGR_props x
  simp only [mem_EveMaxGenReachSizeTwo_iff, h1, h4, true_and, h5]

/-- **Theorem 6(2) (`thm:maxgrev`, `main.tex:663`)**: `EveMaxGenReach` is `NP`-hard. -/
theorem eveMaxGenReach_npHard : NPHard encMaxGenReach EveMaxGenReach := by
  refine MaxTwoSAT_npHard.trans ⟨max2SATToEveMaxGR, computableInPolyTime_max2SATToEveMaxGR,
    fun x => ?_⟩
  obtain ⟨h1, _, _, _, h5⟩ := max2SATToEveMaxGR_props x
  simp only [mem_EveMaxGenReach_iff, h1, true_and, h5]

/-- **Theorem 6(2) (`thm:maxgrev`, `main.tex:663`)**: `EveMaxGenReach` is `NP`-complete. -/
theorem eveMaxGenReach_npComplete : NPComplete encMaxGenReach EveMaxGenReach :=
  ⟨eveMaxGenReach_mem_NP, eveMaxGenReach_npHard⟩

/-- **Theorem 6(2) (`thm:maxgrev`, `main.tex:663`)**: `EveMaxGenReachSizeTwo` is `NP`-complete. -/
theorem eveMaxGenReachSizeTwo_npComplete : NPComplete encMaxGenReach EveMaxGenReachSizeTwo := by
  refine ⟨?_, eveMaxGenReachSizeTwo_npHard⟩
  obtain ⟨p, V, hV_poly, hV_ver⟩ := eveMaxGenReach_mem_NP
  refine ⟨p, fun x => allTargetsCardBool 2 x.1.game && V x, ?_, ?_⟩
  · exact bool_and.comp
      (((computableInPolyTime_allTargetsCardBool 2).comp
        (computableInPolyTime_maxGenReach_game.comp (fst encMaxGenReach encBits))).prod hV_poly)
  · have hguard := hV_ver.guard (c := fun x : MaxGenReachInstance => allTargetsCardBool 2 x.game)
    have heq : {x : MaxGenReachInstance |
        allTargetsCardBool 2 x.game = true ∧ x ∈ EveMaxGenReach} = EveMaxGenReachSizeTwo := by
      ext x
      simp only [Set.mem_ofPred_eq, allTargetsCardBool_eq_true_iff, mem_EveMaxGenReach_iff,
        mem_EveMaxGenReachSizeTwo_iff]
      tauto
    rwa [heq] at hguard

/-- **Remark (`main.tex:798, 818`)**: two-player `MaxGenReachPromise` with target sets of size `2`
is `NP`-hard (already when Eve is the only player). -/
theorem maxGenReachPromiseSizeTwo_npHard : NPHard encMaxGenReach MaxGenReachPromiseSizeTwo := by
  refine MaxTwoSAT_npHard.trans ⟨max2SATToEveMaxGR, computableInPolyTime_max2SATToEveMaxGR,
    fun x => ?_⟩
  obtain ⟨h1, _, _, h4, h5⟩ := max2SATToEveMaxGR_props x
  simp only [MaxGenReachPromiseSizeTwo, Set.mem_ofPred_eq, h4, true_and]
  exact h5.symm.trans ((max2SATToEveMaxGR x).game.evWinsMaxGenReach_iff_promise_of_isEveOnly h1
    (max2SATToEveMaxGR x).game.start (max2SATToEveMaxGR x).threshold)

end Papers.arxiv_2509_14091
