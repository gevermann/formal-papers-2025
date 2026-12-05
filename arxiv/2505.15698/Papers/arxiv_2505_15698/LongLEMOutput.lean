module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Sanaullah, Degui Zhi, Shaojie Zhang,
   "An Efficient Data Structure and Algorithm for Long-Match Query in Run-Length Compressed
   BWT", arXiv:2505.15698, https://arxiv.org/abs/2505.15698. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15698.LongLEMCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith

/-!
# Phase 1 Output Routines for Long `sa_lcp`-Interval Advancement

Implements and verifies Phase 1 of Section 3.2.2 of `arXiv:2505.15698` (`main.tex:279, 288`):

* `outputMatchesUp` / `outputMatchesUp_spec`: outputs `z` matches upward via `F(I_{φ, PLCP})`
  in `≤ 5 * z` primitive steps, `z` queries, and `z` deletes.
* `outputMatchesDown` / `outputMatchesDown_spec`: outputs `z` matches downward via
  `F(I_{φ⁻¹, PLCP})` in `≤ 5 * z` primitive steps, `z` queries, and `z` deletes.
* `outputMiddleIntervals` / `outputMiddleIntervals_spec`: skips `P[f]`-runs via `ND` in `O(1)`
  per run and outputs non-`P[f]` intervals via `outputMatchesDown`.
* `outputLongLEMsAt` / `outputLongLEMsAt_spec`: outputs all `occ_{start, f+1}` long LEMs
  starting at `f + 1` in `≤ 7 * nonMatchCount + 7` primitive steps.
* `outputAllAtZero` / `outputAllAtZero_spec`: final flush at `f = 0`, emptying the dictionary.
-/

public section

namespace Papers.arxiv_2505_15698

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Finset

section Phase1

variable {α : Type*} [LinearOrder α] {T : List α} {hT : IsSentinelTerminated T}

/-- **`outputMatchesUp(s, ι, z)`** (`main.tex:279`): outputs `z` matches directly above `s` in `SA`
(including `s`), querying and deleting each key from `dict` and stepping upward via `F(I_{φ, PLCP})`
in `O(z)` time (`≤ 5 * z` primitive steps, `z` queries, `z` deletes). -/
def outputMatchesUp (idx : OptBWTRL T hT) (P : List α) (f : ℕ) (hf : f ≤ P.length) :
    (z : ℕ) → (s : ℕ) → (ι : Fin idx.phiDS.base.seq.k) →
    (dict : Dictionary.State (P.length + T.length)) → OutputRes (P.length + T.length)
  | 0, _, _, dict => ⟨[], dict, [], 0⟩
  | z + 1, s, ι, dict =>
    if hs : s < T.length then
      let key := diagKey P.length T.length s f hs hf
      let endP := (dict key).getD f
      let dict' := Function.update dict key none
      let triple := (f, s, endP - f)
      let opsHere : List (Dynamic.Op (P.length + T.length)) := [.query key, .delete key]
      match z with
      | 0 => ⟨[triple], dict', opsHere, 1⟩
      | z' + 1 =>
        let (s', ι', _, st) := idx.phiDS.queryWithSteps s ι
        let rest := outputMatchesUp idx P f hf (z' + 1) s' ι' dict'
        ⟨triple :: rest.matchesOut, rest.dict, opsHere ++ rest.ops, st + 1 + rest.steps⟩
    else ⟨[], dict, [], 1⟩

/-- **`outputMatchesDown(s, ι, z)`** (`main.tex:279`): outputs `z` matches directly below `s` in
`SA` (including `s`), querying and deleting each key from `dict` and stepping downward via
`F(I_{φ⁻¹, PLCP})` in `O(z)` time (`≤ 5 * z` primitive steps, `z` queries, `z` deletes). -/
def outputMatchesDown (idx : OptBWTRL T hT) (P : List α) (f : ℕ) (hf : f ≤ P.length) :
    (z : ℕ) → (s : ℕ) → (ι : Fin idx.phiInvDS.base.seq.k) →
    (dict : Dictionary.State (P.length + T.length)) → OutputRes (P.length + T.length)
  | 0, _, _, dict => ⟨[], dict, [], 0⟩
  | z + 1, s, ι, dict =>
    if hs : s < T.length then
      let key := diagKey P.length T.length s f hs hf
      let endP := (dict key).getD f
      let dict' := Function.update dict key none
      let triple := (f, s, endP - f)
      let opsHere : List (Dynamic.Op (P.length + T.length)) := [.query key, .delete key]
      match z with
      | 0 => ⟨[triple], dict', opsHere, 1⟩
      | z' + 1 =>
        let (s', ι', _, st) := idx.phiInvDS.queryWithSteps s ι
        let rest := outputMatchesDown idx P f hf (z' + 1) s' ι' dict'
        ⟨triple :: rest.matchesOut, rest.dict, opsHere ++ rest.ops, st + 1 + rest.steps⟩
    else ⟨[], dict, [], 1⟩

/-- Exact specification of `outputMatchesUp`: removes `[r - (z - 1), r]` from `R`, outputs the
exact `z` triples with `Nodup`, runs `0` inserts / `z` queries / `z` deletes, matches
`Dynamic.spec.run`, and uses at most `5 * z` primitive steps. -/
theorem outputMatchesUp_spec (idx : OptBWTRL T hT) (P : List α) {f : ℕ} (hf : f ≤ P.length)
    (V n_max : ℕ) :
    ∀ (z r : ℕ) (s : ℕ) (ι : Fin idx.phiDS.base.seq.k) (R : ℕ → Prop)
      (dict : Dictionary.State (P.length + T.length)),
      (0 < z → z ≤ r + 1 ∧ r < T.length) →
      (0 < z → s = saVal T r) →
      (0 < z → idx.phiDS.base.seq.p ι ≤ s ∧ s < idx.phiDS.base.seq.pEnd ι) →
      (∀ t, r + 1 - z ≤ t → t ≤ r → R t) →
      DictInvOn P T f hf R dict →
      let res := outputMatchesUp idx P f hf z s ι dict
      DictInvOn P T f hf (fun t => R t ∧ ¬ (r + 1 - z ≤ t ∧ t ≤ r)) res.dict ∧
        res.matchesOut.Nodup ∧
        (∀ x, x ∈ res.matchesOut ↔ ∃ t, r + 1 - z ≤ t ∧ t ≤ r ∧
          x = (f, saVal T t, List.lcpLen (P.drop f) (T.drop (saVal T t)))) ∧
        ((Dynamic.spec (P.length + T.length) V n_max).run dict res.ops).1 = res.dict ∧
        (Dynamic.spec (P.length + T.length) V n_max).ValidHistory dict res.ops ∧
        countInserts res.ops = 0 ∧
        countQueries res.ops = z ∧
        countDeletes res.ops = z ∧
        res.steps ≤ 5 * z := by
  intro z
  induction z with
  | zero =>
    intro r s ι R dict _ _ _ _ hinv
    dsimp only [outputMatchesUp]
    refine ⟨dictInvOn_congr hinv
        (fun t _ => ⟨fun h => ⟨h, by omega⟩, And.left⟩),
      List.nodup_nil, fun x => by simp; omega, rfl, trivial, countInserts_nil, countQueries_nil,
      countDeletes_nil, by omega⟩
  | succ z ih =>
    intro r s ι R dict hzr hs_eq hι_mem hRin hinv
    obtain ⟨hz_le, hr_lt⟩ := hzr (Nat.succ_pos z)
    have hs_eq' : s = saVal T r := hs_eq (Nat.succ_pos z)
    have hs_lt : s < T.length := hs_eq' ▸ saVal_lt T hr_lt
    have hι := hι_mem (Nat.succ_pos z)
    let key := diagKey P.length T.length s f hs_lt hf
    have hkey_eq : key = diagKey P.length T.length (saVal T r) f (saVal_lt T hr_lt) hf := by
      ext; simp only [key, diagKey_val, hs_eq']
    have hR_r : R r := hRin r (by omega) le_rfl
    have hdict_key : dict key = some (f + List.lcpLen (P.drop f) (T.drop s)) := by
      have := ((dictInvOn_iff P T f hf R dict).mp hinv key).1 r hr_lt hR_r hkey_eq
      simpa only [hs_eq'] using this
    let dict' := Function.update dict key none
    have hinv' : DictInvOn P T f hf (fun t => R t ∧ t ≠ r) dict' := by
      have h := dictInvOn_delete hinv hr_lt
      rwa [← hkey_eq] at h
    have htriple : (f, s, (dict key).getD f - f) =
        (f, saVal T r, List.lcpLen (P.drop f) (T.drop (saVal T r))) := by
      rw [hdict_key, Option.getD_some, Nat.add_sub_cancel_left, hs_eq']
    have hrun_here : ((Dynamic.spec (P.length + T.length) V n_max).run dict
        [.query key, .delete key]).1 = dict' := by
      simp [Dynamic.spec, StateTransitionSpec.run, dict']
    have hvh_here : (Dynamic.spec (P.length + T.length) V n_max).ValidHistory dict
        [.query key, .delete key] := by
      simp [StateTransitionSpec.ValidHistory, Dynamic.valid]
    cases z with
    | zero =>
      dsimp only [outputMatchesUp]
      simp only [hs_lt, ↓reduceDIte]
      refine ⟨dictInvOn_congr hinv'
          (fun t _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩),
        List.nodup_singleton _, fun x => ?_, hrun_here, hvh_here,
        by rw [countInserts_cons_query, countInserts_cons_delete, countInserts_nil],
        by rw [countQueries_cons_query, countQueries_cons_delete, countQueries_nil],
        by rw [countDeletes_cons_query, countDeletes_cons_delete, countDeletes_nil],
        by omega⟩
      rw [List.mem_singleton, htriple]
      constructor
      · rintro rfl; exact ⟨r, by omega, le_rfl, rfl⟩
      · rintro ⟨t, h1, h2, hx⟩
        have htr : t = r := by omega
        subst htr; exact hx
    | succ z' =>
      dsimp only [outputMatchesUp]
      simp only [hs_lt, ↓reduceDIte]
      have hmq := idx.phiDS.base.moveQuery_correct hι.1 hι.2
      have hst := idx.phiDS.queryWithSteps_steps_lt hι.1 hι.2
      set qres := idx.phiDS.queryWithSteps s ι
      have hs'_eq : qres.1 = saVal T (r - 1) := by
        rw [AugmentedMoveDS.queryWithSteps_fst, hmq.1, idx.phi_represents.eval_eq hs_lt,
          hs_eq', phi_saVal T hr_lt]
        have hrne : r ≠ 0 := by omega
        simp only [hrne, ↓reduceIte]
      have hι'_mem : idx.phiDS.base.seq.p qres.2.1 ≤ qres.1 ∧
          qres.1 < idx.phiDS.base.seq.pEnd qres.2.1 := by
        rw [AugmentedMoveDS.queryWithSteps_fst, AugmentedMoveDS.queryWithSteps_snd_fst]
        exact ⟨hmq.2.1, hmq.2.2⟩
      obtain ⟨hinv_r, hnd_r, hmem_r, hrun_r, hvh_r, hins_r, hqry_r, hdel_r, hsteps_r⟩ :=
        ih (r - 1) qres.1 qres.2.1 (fun t => R t ∧ t ≠ r) dict'
          (fun _ => ⟨by omega, by omega⟩) (fun _ => hs'_eq) (fun _ => hι'_mem)
          (fun t h1 h2 => ⟨hRin t (by omega) (by omega), by omega⟩) hinv'
      have hnot_mem : (f, saVal T r, List.lcpLen (P.drop f) (T.drop (saVal T r))) ∉
          (outputMatchesUp idx P f hf (z' + 1) qres.1 qres.2.1 dict').matchesOut := by
        intro hm
        obtain ⟨t, ht1, ht2, heq⟩ := (hmem_r _).mp hm
        have hsa_eq : saVal T r = saVal T t := congrArg (fun x => x.2.1) heq
        have := saVal_inj T hr_lt (by omega) hsa_eq
        omega
      refine ⟨dictInvOn_congr hinv_r (fun t _ =>
          ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, by omega⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, by omega⟩, by omega⟩⟩),
        ?_, fun x => ?_, ?_, ?_,
        by rw [countInserts_append, countInserts_cons_query, countInserts_cons_delete,
          countInserts_nil, hins_r],
        by rw [countQueries_append, countQueries_cons_query, countQueries_cons_delete,
          countQueries_nil, hqry_r]; omega,
        by rw [countDeletes_append, countDeletes_cons_query, countDeletes_cons_delete,
          countDeletes_nil, hdel_r]; omega,
        ?_⟩
      · rw [List.nodup_cons, htriple]
        exact ⟨hnot_mem, hnd_r⟩
      · rw [List.mem_cons, htriple, hmem_r]
        constructor
        · rintro (rfl | ⟨t, h1, h2, rfl⟩)
          · exact ⟨r, by omega, le_rfl, rfl⟩
          · exact ⟨t, by omega, by omega, rfl⟩
        · rintro ⟨t, h1, h2, rfl⟩
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨t, by omega, by omega, rfl⟩
      · rw [StateTransitionSpec.run_append, hrun_here, hrun_r]
      · rw [StateTransitionSpec.validHistory_append, hrun_here]
        exact ⟨hvh_here, hvh_r⟩
      · change qres.2.2.2 + 1 +
            (outputMatchesUp idx P f hf (z' + 1) qres.1 qres.2.1 dict').steps ≤
          5 * (z' + 1 + 1)
        omega

/-- Exact specification of `outputMatchesDown`: removes `[r, r + z - 1]` from `R`, outputs the
exact `z` triples with `Nodup`, runs `0` inserts / `z` queries / `z` deletes, matches
`Dynamic.spec.run`, and uses at most `5 * z` primitive steps. -/
theorem outputMatchesDown_spec (idx : OptBWTRL T hT) (P : List α) {f : ℕ} (hf : f ≤ P.length)
    (V n_max : ℕ) :
    ∀ (z r : ℕ) (s : ℕ) (ι : Fin idx.phiInvDS.base.seq.k) (R : ℕ → Prop)
      (dict : Dictionary.State (P.length + T.length)),
      (0 < z → r + z ≤ T.length) →
      (0 < z → s = saVal T r) →
      (0 < z → idx.phiInvDS.base.seq.p ι ≤ s ∧ s < idx.phiInvDS.base.seq.pEnd ι) →
      (∀ t, r ≤ t → t < r + z → R t) →
      DictInvOn P T f hf R dict →
      let res := outputMatchesDown idx P f hf z s ι dict
      DictInvOn P T f hf (fun t => R t ∧ ¬ (r ≤ t ∧ t < r + z)) res.dict ∧
        res.matchesOut.Nodup ∧
        (∀ x, x ∈ res.matchesOut ↔ ∃ t, r ≤ t ∧ t < r + z ∧
          x = (f, saVal T t, List.lcpLen (P.drop f) (T.drop (saVal T t)))) ∧
        ((Dynamic.spec (P.length + T.length) V n_max).run dict res.ops).1 = res.dict ∧
        (Dynamic.spec (P.length + T.length) V n_max).ValidHistory dict res.ops ∧
        countInserts res.ops = 0 ∧
        countQueries res.ops = z ∧
        countDeletes res.ops = z ∧
        res.steps ≤ 5 * z := by
  intro z
  induction z with
  | zero =>
    intro r s ι R dict _ _ _ _ hinv
    dsimp only [outputMatchesDown]
    refine ⟨dictInvOn_congr hinv
        (fun t _ => ⟨fun h => ⟨h, by omega⟩, And.left⟩),
      List.nodup_nil, fun x => by simp; omega, rfl, trivial, countInserts_nil, countQueries_nil,
      countDeletes_nil, by omega⟩
  | succ z ih =>
    intro r s ι R dict hzr hs_eq hι_mem hRin hinv
    have hr_lt : r < T.length := by have := hzr (Nat.succ_pos z); omega
    have hs_eq' : s = saVal T r := hs_eq (Nat.succ_pos z)
    have hs_lt : s < T.length := hs_eq' ▸ saVal_lt T hr_lt
    have hι := hι_mem (Nat.succ_pos z)
    let key := diagKey P.length T.length s f hs_lt hf
    have hkey_eq : key = diagKey P.length T.length (saVal T r) f (saVal_lt T hr_lt) hf := by
      ext; simp only [key, diagKey_val, hs_eq']
    have hR_r : R r := hRin r le_rfl (by omega)
    have hdict_key : dict key = some (f + List.lcpLen (P.drop f) (T.drop s)) := by
      have := ((dictInvOn_iff P T f hf R dict).mp hinv key).1 r hr_lt hR_r hkey_eq
      simpa only [hs_eq'] using this
    let dict' := Function.update dict key none
    have hinv' : DictInvOn P T f hf (fun t => R t ∧ t ≠ r) dict' := by
      have h := dictInvOn_delete hinv hr_lt
      rwa [← hkey_eq] at h
    have htriple : (f, s, (dict key).getD f - f) =
        (f, saVal T r, List.lcpLen (P.drop f) (T.drop (saVal T r))) := by
      rw [hdict_key, Option.getD_some, Nat.add_sub_cancel_left, hs_eq']
    have hrun_here : ((Dynamic.spec (P.length + T.length) V n_max).run dict
        [.query key, .delete key]).1 = dict' := by
      simp [Dynamic.spec, StateTransitionSpec.run, dict']
    have hvh_here : (Dynamic.spec (P.length + T.length) V n_max).ValidHistory dict
        [.query key, .delete key] := by
      simp [StateTransitionSpec.ValidHistory, Dynamic.valid]
    cases z with
    | zero =>
      dsimp only [outputMatchesDown]
      simp only [hs_lt, ↓reduceDIte]
      refine ⟨dictInvOn_congr hinv'
          (fun t _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩),
        List.nodup_singleton _, fun x => ?_, hrun_here, hvh_here,
        by rw [countInserts_cons_query, countInserts_cons_delete, countInserts_nil],
        by rw [countQueries_cons_query, countQueries_cons_delete, countQueries_nil],
        by rw [countDeletes_cons_query, countDeletes_cons_delete, countDeletes_nil],
        by omega⟩
      rw [List.mem_singleton, htriple]
      constructor
      · rintro rfl; exact ⟨r, le_rfl, by omega, rfl⟩
      · rintro ⟨t, h1, h2, hx⟩
        have htr : t = r := by omega
        subst htr; exact hx
    | succ z' =>
      dsimp only [outputMatchesDown]
      simp only [hs_lt, ↓reduceDIte]
      have hmq := idx.phiInvDS.base.moveQuery_correct hι.1 hι.2
      have hst := idx.phiInvDS.queryWithSteps_steps_lt hι.1 hι.2
      set qres := idx.phiInvDS.queryWithSteps s ι
      have hr1_lt : r + 1 < T.length := by have := hzr (Nat.succ_pos (z' + 1)); omega
      have hs'_eq : qres.1 = saVal T (r + 1) := by
        rw [AugmentedMoveDS.queryWithSteps_fst, hmq.1, idx.phiInv_represents.eval_eq hs_lt,
          hs_eq', phiInv_saVal T hr_lt]
        have hne : r + 1 ≠ T.length := by omega
        simp only [hne, ↓reduceIte]
      have hι'_mem : idx.phiInvDS.base.seq.p qres.2.1 ≤ qres.1 ∧
          qres.1 < idx.phiInvDS.base.seq.pEnd qres.2.1 := by
        rw [AugmentedMoveDS.queryWithSteps_fst, AugmentedMoveDS.queryWithSteps_snd_fst]
        exact ⟨hmq.2.1, hmq.2.2⟩
      obtain ⟨hinv_r, hnd_r, hmem_r, hrun_r, hvh_r, hins_r, hqry_r, hdel_r, hsteps_r⟩ :=
        ih (r + 1) qres.1 qres.2.1 (fun t => R t ∧ t ≠ r) dict'
          (fun _ => by have := hzr (Nat.succ_pos (z' + 1)); omega)
          (fun _ => hs'_eq) (fun _ => hι'_mem)
          (fun t h1 h2 => ⟨hRin t (by omega) (by omega), by omega⟩) hinv'
      have hnot_mem : (f, saVal T r, List.lcpLen (P.drop f) (T.drop (saVal T r))) ∉
          (outputMatchesDown idx P f hf (z' + 1) qres.1 qres.2.1 dict').matchesOut := by
        intro hm
        obtain ⟨t, ht1, ht2, heq⟩ := (hmem_r _).mp hm
        have hsa_eq : saVal T r = saVal T t := congrArg (fun x => x.2.1) heq
        have := saVal_inj T hr_lt (by have := hzr (Nat.succ_pos (z' + 1)); omega) hsa_eq
        omega
      refine ⟨dictInvOn_congr hinv_r (fun t _ =>
          ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, by omega⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, by omega⟩, by omega⟩⟩),
        ?_, fun x => ?_, ?_, ?_,
        by rw [countInserts_append, countInserts_cons_query, countInserts_cons_delete,
          countInserts_nil, hins_r],
        by rw [countQueries_append, countQueries_cons_query, countQueries_cons_delete,
          countQueries_nil, hqry_r]; omega,
        by rw [countDeletes_append, countDeletes_cons_query, countDeletes_cons_delete,
          countDeletes_nil, hdel_r]; omega,
        ?_⟩
      · rw [List.nodup_cons, htriple]
        exact ⟨hnot_mem, hnd_r⟩
      · rw [List.mem_cons, htriple, hmem_r]
        constructor
        · rintro (rfl | ⟨t, h1, h2, rfl⟩)
          · exact ⟨r, le_rfl, by omega, rfl⟩
          · exact ⟨t, by omega, by omega, rfl⟩
        · rintro ⟨t, h1, h2, rfl⟩
          rcases eq_or_lt_of_le h1 with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨t, by omega, by omega, rfl⟩
      · rw [StateTransitionSpec.run_append, hrun_here, hrun_r]
      · rw [StateTransitionSpec.validHistory_append, hrun_here]
        exact ⟨hvh_here, hvh_r⟩
      · change qres.2.2.2 + 1 +
            (outputMatchesDown idx P f hf (z' + 1) qres.1 qres.2.1 dict').steps ≤
          5 * (z' + 1 + 1)
        omega

/-- Middle-interval loop for `outputLongLEMsAt` (`main.tex:279`): iterates `o` from `o0` up to
`k - 1`, skipping `c`-runs in `O(1)` time via `ND` and outputting non-`c` intervals via
`outputMatchesDown`. -/
def outputMiddleIntervals (idx : OptBWTRL T hT) (P : List α) (f1 : ℕ) (hf1 : f1 ≤ P.length)
    (c : α) (o k : Fin idx.lfDS.seq.k) (dict : Dictionary.State (P.length + T.length)) :
    OutputRes (P.length + T.length) :=
  if ho : o.1 < k.1 then
    if idx.lFirst o = c then
      let nxt := idx.nd o
      if hnxt : nxt < k.1 then
        have hdec : k.1 - nxt < k.1 - o.1 := by
          have := ((isValidND_iff _ _).mp idx.nd_valid o).1; omega
        let rest := outputMiddleIntervals idx P f1 hf1 c ⟨nxt, lt_trans hnxt k.2⟩ k dict
        ⟨rest.matchesOut, rest.dict, rest.ops, rest.steps + 1⟩
      else ⟨[], dict, [], 1⟩
    else
      let res1 := outputMatchesDown idx P f1 hf1 (idx.lfDS.seq.len o) (idx.saPlus o)
        (idx.saPlusIdx o) dict
      let rest := outputMiddleIntervals idx P f1 hf1 c ⟨o.1 + 1, by omega⟩ k res1.dict
      ⟨res1.matchesOut ++ rest.matchesOut, rest.dict, res1.ops ++ rest.ops,
        res1.steps + 1 + rest.steps⟩
  else ⟨[], dict, [], 0⟩
termination_by k.1 - o.1

/-- Helper lemma: cardinality of a `Nodup` list of `(f, SA[t], lcp)` over `t ∈ [a, b)` equals
`b - a`. -/
private theorem nodup_length_eq_card_Ico {P : List α} {L : List (ℕ × ℕ × ℕ)} (hnd : L.Nodup)
    {f a b : ℕ} (hb : b ≤ T.length)
    (hmem : ∀ x, x ∈ L ↔ ∃ t, a ≤ t ∧ t < b ∧
      x = (f, saVal T t, List.lcpLen (P.drop f) (T.drop (saVal T t)))) :
    L.length = b - a := by
  classical
  have hcard : L.toFinset.card = b - a := by
    refine (Finset.card_bij
      (fun (t : ℕ) _ => (f, saVal T t, List.lcpLen (P.drop f) (T.drop (saVal T t))))
      ?_ ?_ ?_).symm.trans (Nat.card_Ico a b)
    · intro t ht; rw [List.mem_toFinset]
      exact (hmem _).mpr ⟨t, (Finset.mem_Ico.mp ht).1, (Finset.mem_Ico.mp ht).2, rfl⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := congrArg (fun p => p.2.1) heq; dsimp only at h1
      exact saVal_inj T (lt_of_lt_of_le (Finset.mem_Ico.mp ht₁).2 hb)
        (lt_of_lt_of_le (Finset.mem_Ico.mp ht₂).2 hb) h1
    · intro x hx
      rw [List.mem_toFinset] at hx
      obtain ⟨t, h1, h2, rfl⟩ := (hmem x).mp hx
      exact ⟨t, Finset.mem_Ico.mpr ⟨h1, h2⟩, rfl⟩
  rwa [List.toFinset_card_of_nodup hnd] at hcard

/-- Specification of `outputMiddleIntervals`: outputs every non-`c` row in `[p o, p k)`, removes
them from `dict`, and uses at most `7 * count + 1` primitive steps (since two `c`-skips never
occur consecutively). -/
theorem outputMiddleIntervals_spec (idx : OptBWTRL T hT) (P : List α) {f1 : ℕ} (hf1 : f1 ≤ P.length)
    (V n_max : ℕ) (c : α) (o k : Fin idx.lfDS.seq.k) (R : ℕ → Prop)
    (dict : Dictionary.State (P.length + T.length))
    (hRin : ∀ t, idx.lfDS.seq.p o ≤ t → t < idx.lfDS.seq.p k → R t)
    (hinv : DictInvOn P T f1 hf1 R dict) :
    let res := outputMiddleIntervals idx P f1 hf1 c o k dict
    let M : ℕ → Prop := fun t => idx.lfDS.seq.p o ≤ t ∧ t < idx.lfDS.seq.p k ∧
      ∃ ht : t < T.length, (bwtLast T)[t]'(by rw [length_bwtLast]; exact ht) ≠ c
    DictInvOn P T f1 hf1 (fun t => R t ∧ ¬ M t) res.dict ∧
      res.matchesOut.Nodup ∧
      (∀ x, x ∈ res.matchesOut ↔ ∃ t, M t ∧
        x = (f1, saVal T t, List.lcpLen (P.drop f1) (T.drop (saVal T t)))) ∧
      ((Dynamic.spec (P.length + T.length) V n_max).run dict res.ops).1 = res.dict ∧
      (Dynamic.spec (P.length + T.length) V n_max).ValidHistory dict res.ops ∧
      countInserts res.ops = 0 ∧
      countQueries res.ops = res.matchesOut.length ∧
      countDeletes res.ops = res.matchesOut.length ∧
      res.steps ≤ 7 * res.matchesOut.length + (if o.1 < k.1 ∧ idx.lFirst o = c then 1 else 0) := by
  fun_induction outputMiddleIntervals idx P f1 hf1 c o k dict generalizing R with
  | case1 o dict ho heq nxt hnxt _ rest ih =>
    have hnd := (isValidND_iff _ _).mp idx.nd_valid o
    have hnxt_gt : o.1 < nxt := hnd.1
    have hnxt_diff : idx.lFirst ⟨nxt, lt_trans hnxt k.2⟩ ≠ c := by
      rw [← heq]; exact hnd.2.2.2 (lt_trans hnxt k.2)
    have hpo_le_pnxt : idx.lfDS.seq.p o ≤ idx.lfDS.seq.p ⟨nxt, lt_trans hnxt k.2⟩ :=
      idx.lfDS.seq.p_strictMono.monotone (le_of_lt hnxt_gt)
    have hno_c_mid : ∀ t (ht : t < T.length), idx.lfDS.seq.p o ≤ t →
        t < idx.lfDS.seq.p ⟨nxt, lt_trans hnxt k.2⟩ →
        (bwtLast T)[t]'(by rw [length_bwtLast]; exact ht) = c := by
      intro t ht ht1 ht2
      set u := idx.lfDS.seq.inputIdx t
      obtain ⟨hu1, hu2⟩ := idx.lfDS.seq.inputIdx_spec ht
      have hou : o.1 ≤ u.1 := by
        rw [← idx.lfDS.seq.inputIdx_eq_of_mem le_rfl (idx.lfDS.seq.p_lt_pEnd o)]
        exact idx.lfDS.seq.inputIdx_mono ht1 ht
      have hunxt : u.1 < nxt := by
        by_contra hge
        have hle_fin : (⟨nxt, lt_trans hnxt k.2⟩ : Fin idx.lfDS.seq.k) ≤ u :=
          Fin.mk_le_mk.mpr (not_lt.mp hge)
        have := idx.lfDS.seq.p_strictMono.monotone hle_fin
        change idx.lfDS.seq.p ⟨nxt, lt_trans hnxt k.2⟩ ≤ idx.lfDS.seq.p u at this
        change idx.lfDS.seq.p u ≤ t at hu1; omega
      rw [idx.lFirst_spec u t hu1 hu2, hnd.2.2.1 u hou hunxt, heq]
    obtain ⟨hinv', hnd', hmem', hrun', hvh', hins', hqry', hdel', hsteps'⟩ :=
      ih R (fun t h1 h2 => hRin t (le_trans hpo_le_pnxt h1) h2) hinv
    have hM_iff : ∀ t, (idx.lfDS.seq.p o ≤ t ∧ t < idx.lfDS.seq.p k ∧
        ∃ ht : t < T.length, (bwtLast T)[t]'(by rw [length_bwtLast]; exact ht) ≠ c) ↔
        (idx.lfDS.seq.p ⟨nxt, lt_trans hnxt k.2⟩ ≤ t ∧ t < idx.lfDS.seq.p k ∧
          ∃ ht : t < T.length, (bwtLast T)[t]'(by rw [length_bwtLast]; exact ht) ≠ c) := by
      intro t
      constructor
      · rintro ⟨h1, h2, ht, hne⟩
        refine ⟨?_, h2, ht, hne⟩
        by_contra hlt; exact hne (hno_c_mid t ht h1 (not_le.mp hlt))
      · rintro ⟨h1, h2, ht, hne⟩
        exact ⟨le_trans hpo_le_pnxt h1, h2, ht, hne⟩
    simp only [hnxt_diff, and_false, ↓reduceIte] at hsteps'
    simp only [ho, heq, and_self, ↓reduceIte]
    dsimp only [rest] at hinv' hnd' hmem' hrun' hvh' hins' hqry' hdel' hsteps' ⊢
    refine ⟨dictInvOn_congr hinv' (fun t _ => by simp only [hM_iff]),
      hnd', fun x => (hmem' x).trans (by simp only [hM_iff]),
      hrun', hvh', hins', hqry', hdel', by omega⟩
  | case2 o dict ho heq nxt hnxt =>
    have hnd := (isValidND_iff _ _).mp idx.nd_valid o
    have hno_c : ∀ t (ht : t < T.length), idx.lfDS.seq.p o ≤ t → t < idx.lfDS.seq.p k →
        (bwtLast T)[t]'(by rw [length_bwtLast]; exact ht) = c := by
      intro t ht ht1 ht2
      set u := idx.lfDS.seq.inputIdx t
      obtain ⟨hu1, hu2⟩ := idx.lfDS.seq.inputIdx_spec ht
      have hou : o.1 ≤ u.1 := by
        rw [← idx.lfDS.seq.inputIdx_eq_of_mem le_rfl (idx.lfDS.seq.p_lt_pEnd o)]
        exact idx.lfDS.seq.inputIdx_mono ht1 ht
      have huk : u.1 < k.1 := by
        by_contra hge
        have := idx.lfDS.seq.p_strictMono.monotone (not_lt.mp hge)
        change idx.lfDS.seq.p k ≤ idx.lfDS.seq.p u at this
        change idx.lfDS.seq.p u ≤ t at hu1; omega
      rw [idx.lFirst_spec u t hu1 hu2, hnd.2.2.1 u hou (by omega), heq]
    simp only [ho, heq, and_self, ↓reduceIte]
    refine ⟨dictInvOn_congr hinv (fun t ht => ⟨fun hR =>
        ⟨hR, fun ⟨h1, h2, _, hne⟩ => hne (hno_c t ht h1 h2)⟩, And.left⟩),
      List.nodup_nil, fun x => ?_, rfl, trivial, countInserts_nil, countQueries_nil,
      countDeletes_nil, by omega⟩
    simp only [List.not_mem_nil, false_iff, not_exists]
    rintro t ⟨⟨h1, h2, ht, hne⟩, _⟩
    exact hne (hno_c t ht h1 h2)
  | case3 o dict ho hne res1 rest ih =>
    have hlen_pos : 0 < idx.lfDS.seq.len o := idx.lfDS.seq.len_pos o
    have hadd_len : idx.lfDS.seq.p o + idx.lfDS.seq.len o = idx.lfDS.seq.pEnd o :=
      idx.lfDS.seq.p_add_len o
    have ho1 : o.1 + 1 < idx.lfDS.seq.k := by omega
    have hpEnd_eq : idx.lfDS.seq.pEnd o = idx.lfDS.seq.p ⟨o.1 + 1, ho1⟩ :=
      idx.lfDS.seq.pEnd_of_lt ho1
    have hpEnd_le_pk : idx.lfDS.seq.pEnd o ≤ idx.lfDS.seq.p k :=
      idx.lfDS.seq.pEnd_le_p_of_lt ho
    have hd_spec := outputMatchesDown_spec idx P hf1 V n_max (idx.lfDS.seq.len o)
      (idx.lfDS.seq.p o) (idx.saPlus o) (idx.saPlusIdx o) R dict
      (fun _ => by have := idx.lfDS.seq.pEnd_le o; omega)
      (fun _ => idx.saPlus_eq o) (fun _ => idx.saPlusIdx_spec o)
      (fun t h1 h2 => hRin t h1 (by omega)) hinv
    dsimp only at hd_spec
    obtain ⟨hinv1, hnd1, hmem1, hrun1, hvh1, hins1, hqry1, hdel1, hst1⟩ := hd_spec
    have hlen_out1 : res1.matchesOut.length = idx.lfDS.seq.len o := by
      have h := nodup_length_eq_card_Ico hnd1 (by have := idx.lfDS.seq.pEnd_le o; omega) hmem1
      dsimp only [res1]
      omega
    obtain ⟨hinv2, hnd2, hmem2, hrun2, hvh2, hins2, hqry2, hdel2, hst2⟩ :=
      ih (fun t => R t ∧ ¬ (idx.lfDS.seq.p o ≤ t ∧ t < idx.lfDS.seq.p o + idx.lfDS.seq.len o))
        (fun t h1 h2 => ⟨hRin t (by omega) h2, by omega⟩) hinv1
    dsimp only [res1, rest] at hlen_out1 hinv1 hnd1 hmem1 hrun1 hvh1 hins1 hqry1 hdel1 hst1 ⊢
    dsimp only [res1, rest] at hinv2 hnd2 hmem2 hrun2 hvh2 hins2 hqry2 hdel2 hst2
    have hM_split : ∀ t, (idx.lfDS.seq.p o ≤ t ∧ t < idx.lfDS.seq.p k ∧
        ∃ ht : t < T.length, (bwtLast T)[t]'(by rw [length_bwtLast]; exact ht) ≠ c) ↔
        (idx.lfDS.seq.p o ≤ t ∧ t < idx.lfDS.seq.p o + idx.lfDS.seq.len o) ∨
        (idx.lfDS.seq.p ⟨o.1 + 1, ho1⟩ ≤ t ∧ t < idx.lfDS.seq.p k ∧
          ∃ ht : t < T.length, (bwtLast T)[t]'(by rw [length_bwtLast]; exact ht) ≠ c) := by
      intro t
      constructor
      · rintro ⟨h1, h2, ht, hnec⟩
        by_cases hlt : t < idx.lfDS.seq.pEnd o
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨by omega, h2, ht, hnec⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, ht, hnec⟩)
        · have ht : t < T.length := by have := idx.lfDS.seq.pEnd_le o; omega
          refine ⟨h1, by omega, ht, ?_⟩
          rw [idx.lFirst_spec o t h1 (by omega)]
          exact hne
        · exact ⟨by omega, h2, ht, hnec⟩
    have hdisj : ∀ x ∈ res1.matchesOut, ∀ y ∈ rest.matchesOut, x ≠ y := by
      intro x hx1 y hy2 hxy; subst hxy
      obtain ⟨t₁, ht1a, ht1b, rfl⟩ := (hmem1 x).mp hx1
      obtain ⟨t₂, ⟨ht2a, ht2b, ht2_lt, _⟩, heq⟩ := (hmem2 _).mp hy2
      have h1 := congrArg (fun p => p.2.1) heq
      dsimp only at h1
      have := idx.lfDS.seq.pEnd_le o
      have := saVal_inj T (by omega) ht2_lt h1
      omega
    simp only [hne, and_false, ↓reduceIte]
    have hst2_bound : rest.steps ≤ 7 * rest.matchesOut.length + 1 := by
      dsimp only [res1, rest]
      split_ifs at hst2 <;> omega
    refine ⟨dictInvOn_congr hinv2 (fun t _ => by rw [hM_split]; tauto),
      List.nodup_append.mpr ⟨hnd1, hnd2, hdisj⟩, fun x => ?_,
      by rw [StateTransitionSpec.run_append, hrun1, hrun2],
      by rw [StateTransitionSpec.validHistory_append, hrun1]; exact ⟨hvh1, hvh2⟩,
      by rw [countInserts_append, hins1, hins2],
      by rw [countQueries_append, hqry1, hqry2, List.length_append, hlen_out1],
      by rw [countDeletes_append, hdel1, hdel2, List.length_append, hlen_out1],
      by dsimp only [res1, rest] at hst2_bound ⊢
         rw [List.length_append, hlen_out1]; omega⟩
    rw [List.mem_append, hmem1, hmem2]
    constructor
    · rintro (⟨t, h1, h2, rfl⟩ | ⟨t, hM2, rfl⟩)
      · exact ⟨t, (hM_split t).mpr (Or.inl ⟨h1, h2⟩), rfl⟩
      · exact ⟨t, (hM_split t).mpr (Or.inr hM2), rfl⟩
    · rintro ⟨t, hM, rfl⟩
      rcases (hM_split t).mp hM with h1 | h2
      · exact Or.inl ⟨t, h1.1, h1.2, rfl⟩
      · exact Or.inr ⟨t, h2, rfl⟩
  | case4 o dict hnot =>
    simp only [hnot, false_and, ↓reduceIte]
    have hge : idx.lfDS.seq.p k ≤ idx.lfDS.seq.p o :=
      idx.lfDS.seq.p_strictMono.monotone (not_lt.mp hnot)
    refine ⟨dictInvOn_congr hinv (fun t _ => ⟨fun hR => ⟨hR, by omega⟩, And.left⟩),
      List.nodup_nil,
      fun x => by
        simp only [List.not_mem_nil, false_iff, not_exists]
        rintro t ⟨⟨h1, h2, _, _⟩, _⟩; omega,
      rfl, trivial, countInserts_nil, countQueries_nil, countDeletes_nil, by omega⟩

/-- **Phase 1: Output all `L`-long LEMs starting at `f1` (with left character `c`)**
(`main.tex:279`): handles both the single-interval case `i = k` and the multi-interval case
`i < k` using `outputMatchesUp`, `outputMatchesDown`, and `ND`-skipping middle intervals. -/
def outputLongLEMsAt (idx : OptBWTRL T hT) (P : List α) (f1 : ℕ) (hf1 : f1 ≤ P.length)
    (c : α) (iv : SaLcpInterval idx) (dict : Dictionary.State (P.length + T.length)) :
    OutputRes (P.length + T.length) :=
  if iv.i = iv.k then
    if idx.lFirst iv.i = c then ⟨[], dict, [], 1⟩
    else
      let resUp := outputMatchesUp idx P f1 hf1 (iv.d - iv.b + 1) iv.saD iv.w dict
      if iv.d < iv.e then
        let (saD1, x1, _, st1) := idx.phiInvDS.queryWithSteps iv.saD iv.x
        let resDn := outputMatchesDown idx P f1 hf1 (iv.e - iv.d) saD1 x1 resUp.dict
        ⟨resUp.matchesOut ++ resDn.matchesOut, resDn.dict, resUp.ops ++ resDn.ops,
          resUp.steps + st1 + 1 + resDn.steps⟩
      else ⟨resUp.matchesOut, resUp.dict, resUp.ops, resUp.steps + 1⟩
  else
    let resTop :=
      if idx.lFirst iv.i = c then ⟨[], dict, [], 1⟩
      else outputMatchesUp idx P f1 hf1 (idx.lfDS.seq.pEnd iv.i - iv.b)
        (idx.saMinus iv.i) (idx.saMinusPhi iv.i) dict
    let resMid :=
      if hi1 : iv.i.1 + 1 < idx.lfDS.seq.k then
        outputMiddleIntervals idx P f1 hf1 c ⟨iv.i.1 + 1, hi1⟩ iv.k resTop.dict
      else ⟨[], resTop.dict, [], 0⟩
    let resBot :=
      if idx.lFirst iv.k = c then ⟨[], resMid.dict, [], 1⟩
      else outputMatchesDown idx P f1 hf1 (iv.e - idx.lfDS.seq.p iv.k + 1)
        (idx.saPlus iv.k) (idx.saPlusIdx iv.k) resMid.dict
    ⟨resTop.matchesOut ++ resMid.matchesOut ++ resBot.matchesOut,
      resBot.dict,
      resTop.ops ++ resMid.ops ++ resBot.ops,
      resTop.steps + resMid.steps + resBot.steps + 1⟩

/-- Final flush at `f = 0` (`main.tex:288`): outputs every suffix in `[iv.b, iv.e]` (all are
left-maximal at `i = 0`) and empties `dict`. -/
def outputAllAtZero (idx : OptBWTRL T hT) (P : List α)
    (iv : SaLcpInterval idx) (dict : Dictionary.State (P.length + T.length)) :
    OutputRes (P.length + T.length) :=
  let resUp := outputMatchesUp idx P 0 (Nat.zero_le _) (iv.d - iv.b + 1) iv.saD iv.w dict
  if iv.d < iv.e then
    let (saD1, x1, _, st1) := idx.phiInvDS.queryWithSteps iv.saD iv.x
    let resDn := outputMatchesDown idx P 0 (Nat.zero_le _) (iv.e - iv.d) saD1 x1 resUp.dict
    ⟨resUp.matchesOut ++ resDn.matchesOut, resDn.dict, resUp.ops ++ resDn.ops,
      resUp.steps + st1 + 1 + resDn.steps⟩
  else ⟨resUp.matchesOut, resUp.dict, resUp.ops, resUp.steps + 1⟩

/-- Exact specification of `outputAllAtZero`: empties `dict`, outputs all rows in `[iv.b, iv.e]`,
and uses at most `5 * (iv.e - iv.b + 1) + 5` primitive steps. -/
theorem outputAllAtZero_spec (idx : OptBWTRL T hT) (P : List α) (V n_max : ℕ)
    {Q : List α} {iv : SaLcpInterval idx} (h : iv.Valid idx Q)
    (dict : Dictionary.State (P.length + T.length))
    (hinv : DictInvOn P T 0 (Nat.zero_le _) (fun r => iv.b ≤ r ∧ r ≤ iv.e) dict) :
    let res := outputAllAtZero idx P iv dict
    res.dict = Dictionary.empty (P.length + T.length) ∧
      res.matchesOut.Nodup ∧
      (∀ x, x ∈ res.matchesOut ↔ ∃ r, iv.b ≤ r ∧ r ≤ iv.e ∧
        x = (0, saVal T r, List.lcpLen P (T.drop (saVal T r)))) ∧
      ((Dynamic.spec (P.length + T.length) V n_max).run dict res.ops).1 = res.dict ∧
      (Dynamic.spec (P.length + T.length) V n_max).ValidHistory dict res.ops ∧
      countInserts res.ops = 0 ∧
      countQueries res.ops = iv.e - iv.b + 1 ∧
      countDeletes res.ops = iv.e - iv.b + 1 ∧
      res.steps ≤ 5 * (iv.e - iv.b + 1) + 5 := by
  have hbd := h.b_le_d; have hde := h.d_le_e; have he := h.e_lt
  have hup := outputMatchesUp_spec idx P (Nat.zero_le _) V n_max (iv.d - iv.b + 1) iv.d
    iv.saD iv.w (fun r => iv.b ≤ r ∧ r ≤ iv.e) dict
    (fun _ => ⟨by omega, by omega⟩) (fun _ => h.saD_eq) (fun _ => h.w_mem)
    (fun t h1 h2 => ⟨by omega, by omega⟩) hinv
  dsimp only at hup
  obtain ⟨hinv1, hnd1, hmem1, hrun1, hvh1, hins1, hqry1, hdel1, hst1⟩ := hup
  set resUp := outputMatchesUp idx P 0 (Nat.zero_le _) (iv.d - iv.b + 1) iv.saD iv.w dict
  dsimp only [outputAllAtZero]
  by_cases hlt : iv.d < iv.e
  · simp only [hlt, ↓reduceIte]
    have hmq := idx.phiInvDS.base.moveQuery_correct h.x_mem.1 h.x_mem.2
    have hst := idx.phiInvDS.queryWithSteps_steps_lt h.x_mem.1 h.x_mem.2
    have hd_lt : iv.d < T.length := by omega
    have hsaD_lt : iv.saD < T.length := h.saD_eq ▸ saVal_lt T hd_lt
    set qres := idx.phiInvDS.queryWithSteps iv.saD iv.x
    have hs'_eq : qres.1 = saVal T (iv.d + 1) := by
      rw [AugmentedMoveDS.queryWithSteps_fst, hmq.1, idx.phiInv_represents.eval_eq hsaD_lt,
        h.saD_eq, phiInv_saVal T hd_lt]
      have hne : iv.d + 1 ≠ T.length := by omega
      simp only [hne, ↓reduceIte]
    have hx'_mem : idx.phiInvDS.base.seq.p qres.2.1 ≤ qres.1 ∧
        qres.1 < idx.phiInvDS.base.seq.pEnd qres.2.1 := by
      rw [AugmentedMoveDS.queryWithSteps_fst, AugmentedMoveDS.queryWithSteps_snd_fst]
      exact ⟨hmq.2.1, hmq.2.2⟩
    have hdn := outputMatchesDown_spec idx P (Nat.zero_le _) V n_max (iv.e - iv.d) (iv.d + 1)
      qres.1 qres.2.1
      (fun t => (iv.b ≤ t ∧ t ≤ iv.e) ∧ ¬ (iv.d + 1 - (iv.d - iv.b + 1) ≤ t ∧ t ≤ iv.d))
      resUp.dict
      (fun _ => by omega) (fun _ => hs'_eq) (fun _ => hx'_mem)
      (fun t h1 h2 => ⟨⟨by omega, by omega⟩, by omega⟩) hinv1
    dsimp only at hdn
    obtain ⟨hinv2, hnd2, hmem2, hrun2, hvh2, hins2, hqry2, hdel2, hst2⟩ := hdn
    set resDn := outputMatchesDown idx P 0 (Nat.zero_le _) (iv.e - iv.d) qres.1 qres.2.1 resUp.dict
    have hemp : resDn.dict = Dictionary.empty (P.length + T.length) :=
      dictInvOn_eq_empty_of_false hinv2 (fun t _ hcond => by omega)
    have hdisj : ∀ x ∈ resUp.matchesOut, ∀ y ∈ resDn.matchesOut, x ≠ y := by
      intro x hx1 y hy2 hxy; subst hxy
      obtain ⟨t₁, h1a, h1b, rfl⟩ := (hmem1 x).mp hx1
      obtain ⟨t₂, h2a, h2b, heq⟩ := (hmem2 _).mp hy2
      have h1 := congrArg (fun p => p.2.1) heq; dsimp only at h1
      have := saVal_inj T (by omega) (by omega) h1
      omega
    refine ⟨hemp, List.nodup_append.mpr ⟨hnd1, hnd2, hdisj⟩, fun x => ?_,
      by rw [StateTransitionSpec.run_append, hrun1, hrun2],
      by rw [StateTransitionSpec.validHistory_append, hrun1]; exact ⟨hvh1, hvh2⟩,
      by rw [countInserts_append, hins1, hins2],
      by rw [countQueries_append, hqry1, hqry2]; omega,
      by rw [countDeletes_append, hdel1, hdel2]; omega,
      by change resUp.steps + qres.2.2.2 + 1 + resDn.steps ≤ 5 * (iv.e - iv.b + 1) + 5; omega⟩
    rw [List.mem_append, hmem1, hmem2]
    constructor
    · rintro (⟨r, h1, h2, rfl⟩ | ⟨r, h1, h2, rfl⟩)
      · exact ⟨r, by omega, by omega, by simp⟩
      · exact ⟨r, by omega, by omega, by simp⟩
    · rintro ⟨r, h1, h2, rfl⟩
      by_cases hrd : r ≤ iv.d
      · exact Or.inl ⟨r, by omega, hrd, by simp⟩
      · exact Or.inr ⟨r, by omega, by omega, by simp⟩
  · simp only [hlt, ↓reduceIte]
    have hemp : resUp.dict = Dictionary.empty (P.length + T.length) :=
      dictInvOn_eq_empty_of_false hinv1 (fun t _ hcond => by omega)
    refine ⟨hemp, hnd1, fun x => ?_, hrun1, hvh1, hins1, by rw [hqry1]; omega,
      by rw [hdel1]; omega,
      by change resUp.steps + 1 ≤ 5 * (iv.e - iv.b + 1) + 5; omega⟩
    rw [hmem1]
    constructor
    · rintro ⟨r, h1, h2, rfl⟩; exact ⟨r, by omega, by omega, by simp⟩
    · rintro ⟨r, h1, h2, rfl⟩; exact ⟨r, by omega, by omega, by simp⟩

/-- **Exact specification of `outputLongLEMsAt`** (`main.tex:279`):
outputs all rows `r ∈ [iv.b, iv.e]` with `(bwtLast T)[r] ≠ c` with `Nodup`, removes exactly those
keys from `dict`, performs `0` inserts / `z` queries / `z` deletes (`z = nonMatchCount`), and uses
at most `7 * z + 7` primitive steps. -/
theorem outputLongLEMsAt_spec (idx : OptBWTRL T hT) (P : List α) {f1 : ℕ} (hf1 : f1 ≤ P.length)
    (V n_max : ℕ) (c : α) {Q : List α} {iv : SaLcpInterval idx} (h : iv.Valid idx Q)
    (dict : Dictionary.State (P.length + T.length))
    (hinv : DictInvOn P T f1 hf1 (fun r => iv.b ≤ r ∧ r ≤ iv.e) dict) :
    let res := outputLongLEMsAt idx P f1 hf1 c iv dict
    let M : ℕ → Prop := fun r => iv.b ≤ r ∧ r ≤ iv.e ∧
      ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c
    DictInvOn P T f1 hf1 (fun r => iv.b ≤ r ∧ r ≤ iv.e ∧
      ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) = c) res.dict ∧
      res.matchesOut.Nodup ∧
      (∀ x, x ∈ res.matchesOut ↔ ∃ r, M r ∧
        x = (f1, saVal T r, List.lcpLen (P.drop f1) (T.drop (saVal T r)))) ∧
      ((Dynamic.spec (P.length + T.length) V n_max).run dict res.ops).1 = res.dict ∧
      (Dynamic.spec (P.length + T.length) V n_max).ValidHistory dict res.ops ∧
      countInserts res.ops = 0 ∧
      countQueries res.ops = nonMatchCount T iv.b iv.e c ∧
      countDeletes res.ops = nonMatchCount T iv.b iv.e c ∧
      res.steps ≤ 7 * nonMatchCount T iv.b iv.e c + 7 := by
  have hbd := h.b_le_d; have hde := h.d_le_e; have he := h.e_lt
  have hik : iv.i.1 ≤ iv.k.1 := h.i_le_k
  have hlen_eq_nm : ∀ (L : List (ℕ × ℕ × ℕ)), L.Nodup →
      (∀ x, x ∈ L ↔ ∃ r, (iv.b ≤ r ∧ r ≤ iv.e ∧
        ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c) ∧
        x = (f1, saVal T r, List.lcpLen (P.drop f1) (T.drop (saVal T r)))) →
      L.length = nonMatchCount T iv.b iv.e c := by
    intro L hnd hmem
    classical
    rw [nonMatchCount_eq]
    have hcard : L.toFinset.card = ((Finset.Icc iv.b iv.e).filter fun r =>
        if hr : r < T.length then (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c
        else False).card := by
      refine (Finset.card_bij
        (fun (r : ℕ) _ => (f1, saVal T r, List.lcpLen (P.drop f1) (T.drop (saVal T r))))
        ?_ ?_ ?_).symm
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_Icc] at hr
        have hr_lt : r < T.length := lt_of_le_of_lt hr.1.2 he
        simp only [hr_lt, ↓reduceDIte] at hr
        rw [List.mem_toFinset]
        exact (hmem _).mpr ⟨r, ⟨hr.1.1, hr.1.2, hr_lt, hr.2⟩, rfl⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
        have h1 := congrArg (fun p => p.2.1) heq; dsimp only at h1
        exact saVal_inj T (lt_of_le_of_lt hr₁.1.2 he) (lt_of_le_of_lt hr₂.1.2 he) h1
      · intro x hx
        rw [List.mem_toFinset] at hx
        obtain ⟨r, ⟨h1, h2, hr_lt, hne⟩, rfl⟩ := (hmem x).mp hx
        refine ⟨r, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_Icc, hr_lt, ↓reduceDIte]
        exact ⟨⟨h1, h2⟩, hne⟩
    rwa [List.toFinset_card_of_nodup hnd] at hcard
  have hkeep_iff : ∀ r, ((iv.b ≤ r ∧ r ≤ iv.e) ∧
      ¬ (iv.b ≤ r ∧ r ≤ iv.e ∧
        ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c)) ↔
      (iv.b ≤ r ∧ r ≤ iv.e ∧
        ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) = c) := by
    intro r
    constructor
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      have hr_lt : r < T.length := lt_of_le_of_lt h2 he
      refine ⟨h1, h2, hr_lt, ?_⟩
      by_contra hne; exact hnot ⟨h1, h2, hr_lt, hne⟩
    · rintro ⟨h1, h2, hr_lt, heq⟩
      exact ⟨⟨h1, h2⟩, fun ⟨_, _, _, hne⟩ => hne heq⟩
  dsimp only [outputLongLEMsAt]
  by_cases heq_ik : iv.i = iv.k
  · rw [ite_eq_left_iff.mpr fun h => (h heq_ik).elim]
    have hall_char : ∀ r (_ : iv.b ≤ r) (h2 : r ≤ iv.e),
        (bwtLast T)[r]'(by rw [length_bwtLast]; exact lt_of_le_of_lt h2 he) = idx.lFirst iv.i := by
      intro r h1 h2
      have hk_mem := h.k_mem
      rw [← heq_ik] at hk_mem
      exact idx.lFirst_spec iv.i r (le_trans h.i_mem.1 h1) (lt_of_le_of_lt h2 hk_mem.2)
    by_cases hic : idx.lFirst iv.i = c
    · rw [ite_eq_left_iff.mpr fun h => (h hic).elim]
      dsimp only
      have hnm0 : nonMatchCount T iv.b iv.e c = 0 := by
        rw [nonMatchCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r hr
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
        have hr_lt : r < T.length := lt_of_le_of_lt h2 he
        simp only [hr_lt, ↓reduceDIte, not_not]
        exact (hall_char r h1 h2).trans hic
      refine ⟨dictInvOn_congr hinv (fun r hr =>
          ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hr, (hall_char r h1 h2).trans hic⟩,
           fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩),
        List.nodup_nil, fun x => ?_, rfl, trivial, countInserts_nil,
        by rw [countQueries_nil, hnm0], by rw [countDeletes_nil, hnm0], by omega⟩
      simp only [List.not_mem_nil, false_iff, not_exists]
      rintro r ⟨⟨h1, h2, _, hne⟩, _⟩
      exact hne ((hall_char r h1 h2).trans hic)
    · rw [ite_eq_right_iff.mpr fun h => (hic h).elim]
      have hup := outputMatchesUp_spec idx P hf1 V n_max (iv.d - iv.b + 1) iv.d
        iv.saD iv.w (fun r => iv.b ≤ r ∧ r ≤ iv.e) dict
        (fun _ => ⟨by omega, by omega⟩) (fun _ => h.saD_eq) (fun _ => h.w_mem)
        (fun t h1 h2 => ⟨by omega, by omega⟩) hinv
      dsimp only at hup
      obtain ⟨hinv1, hnd1, hmem1, hrun1, hvh1, hins1, hqry1, hdel1, hst1⟩ := hup
      set resUp := outputMatchesUp idx P f1 hf1 (iv.d - iv.b + 1) iv.saD iv.w dict
      by_cases hlt : iv.d < iv.e
      · simp only [hlt, ↓reduceIte]
        have hmq := idx.phiInvDS.base.moveQuery_correct h.x_mem.1 h.x_mem.2
        have hst := idx.phiInvDS.queryWithSteps_steps_lt h.x_mem.1 h.x_mem.2
        have hd_lt : iv.d < T.length := by omega
        have hsaD_lt : iv.saD < T.length := h.saD_eq ▸ saVal_lt T hd_lt
        set qres := idx.phiInvDS.queryWithSteps iv.saD iv.x
        have hs'_eq : qres.1 = saVal T (iv.d + 1) := by
          rw [AugmentedMoveDS.queryWithSteps_fst, hmq.1, idx.phiInv_represents.eval_eq hsaD_lt,
            h.saD_eq, phiInv_saVal T hd_lt]
          have hne : iv.d + 1 ≠ T.length := by omega
          simp only [hne, ↓reduceIte]
        have hx'_mem : idx.phiInvDS.base.seq.p qres.2.1 ≤ qres.1 ∧
            qres.1 < idx.phiInvDS.base.seq.pEnd qres.2.1 := by
          rw [AugmentedMoveDS.queryWithSteps_fst, AugmentedMoveDS.queryWithSteps_snd_fst]
          exact ⟨hmq.2.1, hmq.2.2⟩
        have hdn := outputMatchesDown_spec idx P hf1 V n_max (iv.e - iv.d) (iv.d + 1)
          qres.1 qres.2.1
          (fun t => (iv.b ≤ t ∧ t ≤ iv.e) ∧ ¬ (iv.d + 1 - (iv.d - iv.b + 1) ≤ t ∧ t ≤ iv.d))
          resUp.dict
          (fun _ => by omega) (fun _ => hs'_eq) (fun _ => hx'_mem)
          (fun t h1 h2 => ⟨⟨by omega, by omega⟩, by omega⟩) hinv1
        dsimp only at hdn
        obtain ⟨hinv2, hnd2, hmem2, hrun2, hvh2, hins2, hqry2, hdel2, hst2⟩ := hdn
        set resDn := outputMatchesDown idx P f1 hf1 (iv.e - iv.d) qres.1 qres.2.1 resUp.dict
        have hdisj : ∀ x ∈ resUp.matchesOut, ∀ y ∈ resDn.matchesOut, x ≠ y := by
          intro x hx1 y hy2 hxy; subst hxy
          obtain ⟨t₁, h1a, h1b, rfl⟩ := (hmem1 x).mp hx1
          obtain ⟨t₂, h2a, h2b, heq⟩ := (hmem2 _).mp hy2
          have h1 := congrArg (fun p => p.2.1) heq; dsimp only at h1
          have := saVal_inj T (by omega) (by omega) h1
          omega
        have hnd_all := List.nodup_append.mpr ⟨hnd1, hnd2, hdisj⟩
        have hmem_all : ∀ x, x ∈ resUp.matchesOut ++ resDn.matchesOut ↔
            ∃ r, (iv.b ≤ r ∧ r ≤ iv.e ∧
              ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c) ∧
              x = (f1, saVal T r, List.lcpLen (P.drop f1) (T.drop (saVal T r))) := by
          intro x
          rw [List.mem_append, hmem1, hmem2]
          constructor
          · rintro (⟨r, h1, h2, rfl⟩ | ⟨r, h1, h2, rfl⟩)
            · exact ⟨r, ⟨by omega, by omega, by omega,
                by rw [hall_char r (by omega) (by omega)]; exact hic⟩, rfl⟩
            · exact ⟨r, ⟨by omega, by omega, by omega,
                by rw [hall_char r (by omega) (by omega)]; exact hic⟩, rfl⟩
          · rintro ⟨r, ⟨h1, h2, _, _⟩, rfl⟩
            by_cases hrd : r ≤ iv.d
            · exact Or.inl ⟨r, by omega, hrd, rfl⟩
            · exact Or.inr ⟨r, by omega, by omega, rfl⟩
        have hnm_eq : iv.e - iv.b + 1 = nonMatchCount T iv.b iv.e c := by
          have hl1 := nodup_length_eq_card_Ico hnd1 (a := iv.b) (by omega : iv.d + 1 ≤ T.length)
            (fun x => (hmem1 x).trans
              ⟨fun ⟨t, h1, h2, hx⟩ => ⟨t, by omega, by omega, hx⟩,
               fun ⟨t, h1, h2, hx⟩ => ⟨t, by omega, by omega, hx⟩⟩)
          have hl2 := nodup_length_eq_card_Ico hnd2 (a := iv.d + 1) (by omega : iv.e + 1 ≤ T.length)
            (fun x => (hmem2 x).trans
              ⟨fun ⟨t, h1, h2, hx⟩ => ⟨t, by omega, by omega, hx⟩,
               fun ⟨t, h1, h2, hx⟩ => ⟨t, by omega, by omega, hx⟩⟩)
          have htot := hlen_eq_nm _ hnd_all hmem_all
          rw [List.length_append, hl1, hl2] at htot
          omega
        refine ⟨dictInvOn_congr hinv2 (fun r _ =>
            ⟨fun hcond => by omega,
             fun ⟨h1, h2, _, heq⟩ => (hic ((hall_char r h1 h2).symm.trans heq)).elim⟩),
          hnd_all, hmem_all,
          by rw [StateTransitionSpec.run_append, hrun1, hrun2],
          by rw [StateTransitionSpec.validHistory_append, hrun1]; exact ⟨hvh1, hvh2⟩,
          by rw [countInserts_append, hins1, hins2],
          by rw [countQueries_append, hqry1, hqry2]; omega,
          by rw [countDeletes_append, hdel1, hdel2]; omega,
          by change resUp.steps + qres.2.2.2 + 1 + resDn.steps ≤
               7 * nonMatchCount T iv.b iv.e c + 7
             omega⟩
      · simp only [hlt, ↓reduceIte]
        have hmem_all : ∀ x, x ∈ resUp.matchesOut ↔
            ∃ r, (iv.b ≤ r ∧ r ≤ iv.e ∧
              ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c) ∧
              x = (f1, saVal T r, List.lcpLen (P.drop f1) (T.drop (saVal T r))) := by
          intro x
          rw [hmem1]
          constructor
          · rintro ⟨r, h1, h2, rfl⟩
            exact ⟨r, ⟨by omega, by omega, by omega,
              by rw [hall_char r (by omega) (by omega)]; exact hic⟩, rfl⟩
          · rintro ⟨r, ⟨h1, h2, _, _⟩, rfl⟩
            exact ⟨r, by omega, by omega, rfl⟩
        have hnm_eq : iv.d - iv.b + 1 = nonMatchCount T iv.b iv.e c := by
          have hl1 := nodup_length_eq_card_Ico hnd1 (a := iv.b) (by omega : iv.d + 1 ≤ T.length)
            (fun x => (hmem1 x).trans
              ⟨fun ⟨t, h1, h2, hx⟩ => ⟨t, by omega, by omega, hx⟩,
               fun ⟨t, h1, h2, hx⟩ => ⟨t, by omega, by omega, hx⟩⟩)
          have htot := hlen_eq_nm _ hnd1 hmem_all
          omega
        refine ⟨dictInvOn_congr hinv1 (fun r _ =>
            ⟨fun hcond => by omega,
             fun ⟨h1, h2, _, heq⟩ => (hic ((hall_char r h1 h2).symm.trans heq)).elim⟩),
          hnd1, hmem_all, hrun1, hvh1, hins1, by omega, by omega, by omega⟩
  · -- Multi-interval case `iv.i < iv.k`.
    simp only [heq_ik, ↓reduceIte]
    have hik_lt : iv.i.1 < iv.k.1 := lt_of_le_of_ne hik (fun h => heq_ik (Fin.ext h))
    have hi1 : iv.i.1 + 1 < idx.lfDS.seq.k := lt_of_le_of_lt (Nat.succ_le_of_lt hik_lt) iv.k.2
    simp only [hi1, ↓reduceDIte]
    have hpEnd_i : idx.lfDS.seq.pEnd iv.i = idx.lfDS.seq.p ⟨iv.i.1 + 1, hi1⟩ :=
      idx.lfDS.seq.pEnd_of_lt hi1
    have hpEnd_i_le_pk : idx.lfDS.seq.pEnd iv.i ≤ idx.lfDS.seq.p iv.k :=
      idx.lfDS.seq.pEnd_le_p_of_lt hik_lt
    let R0 : ℕ → Prop := fun r => iv.b ≤ r ∧ r ≤ iv.e
    let Mtop : ℕ → Prop := fun r => iv.b ≤ r ∧ r < idx.lfDS.seq.pEnd iv.i ∧
      ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c
    let resTop :=
      if idx.lFirst iv.i = c then ⟨[], dict, [], 1⟩
      else outputMatchesUp idx P f1 hf1 (idx.lfDS.seq.pEnd iv.i - iv.b)
        (idx.saMinus iv.i) (idx.saMinusPhi iv.i) dict
    have htop : DictInvOn P T f1 hf1 (fun r => R0 r ∧ ¬ Mtop r) resTop.dict ∧
        resTop.matchesOut.Nodup ∧
        (∀ x, x ∈ resTop.matchesOut ↔ ∃ r, Mtop r ∧
          x = (f1, saVal T r, List.lcpLen (P.drop f1) (T.drop (saVal T r)))) ∧
        ((Dynamic.spec (P.length + T.length) V n_max).run dict resTop.ops).1 = resTop.dict ∧
        (Dynamic.spec (P.length + T.length) V n_max).ValidHistory dict resTop.ops ∧
        countInserts resTop.ops = 0 ∧
        countQueries resTop.ops = resTop.matchesOut.length ∧
        countDeletes resTop.ops = resTop.matchesOut.length ∧
        resTop.steps ≤ 5 * resTop.matchesOut.length + 1 := by
      by_cases hic : idx.lFirst iv.i = c
      · simp only [resTop, hic, ↓reduceIte]
        refine ⟨dictInvOn_congr hinv (fun r _ =>
            ⟨fun hR0 => ⟨hR0, fun ⟨h1, h2, _, hne⟩ =>
              hne ((idx.lFirst_spec iv.i r (le_trans h.i_mem.1 h1) h2).trans hic)⟩, And.left⟩),
          List.nodup_nil, fun x => ?_, rfl, trivial, countInserts_nil, countQueries_nil,
          countDeletes_nil, by omega⟩
        simp only [List.not_mem_nil, false_iff, not_exists]
        rintro r ⟨⟨h1, h2, _, hne⟩, _⟩
        exact hne ((idx.lFirst_spec iv.i r (le_trans h.i_mem.1 h1) h2).trans hic)
      · simp only [resTop, hic, ↓reduceIte]
        have hup := outputMatchesUp_spec idx P hf1 V n_max (idx.lfDS.seq.pEnd iv.i - iv.b)
          (idx.lfDS.seq.pEnd iv.i - 1) (idx.saMinus iv.i) (idx.saMinusPhi iv.i) R0 dict
          (fun _ => ⟨by have := h.i_mem.2; omega, by have := idx.lfDS.seq.pEnd_le iv.i; omega⟩)
          (fun _ => idx.saMinus_eq iv.i) (fun _ => idx.saMinusPhi_spec iv.i)
          (fun t h1 h2 => ⟨by have := h.i_mem.2; omega, by have := h.k_mem.1; omega⟩) hinv
        dsimp only at hup
        obtain ⟨hi1', hnd1', hmem1', hrun1', hvh1', hins1', hqry1', hdel1', hst1'⟩ := hup
        have hMtop_iff : ∀ r, Mtop r ↔
            (idx.lfDS.seq.pEnd iv.i - 1 + 1 - (idx.lfDS.seq.pEnd iv.i - iv.b) ≤ r ∧
              r ≤ idx.lfDS.seq.pEnd iv.i - 1) := by
          intro r; have := h.i_mem.2; have := idx.lfDS.seq.pEnd_le iv.i
          constructor
          · rintro ⟨h1, h2, _, _⟩; omega
          · rintro ⟨h1, h2⟩
            refine ⟨by omega, by omega, by omega, ?_⟩
            rw [idx.lFirst_spec iv.i r (by have := h.i_mem.1; omega) (by omega)]; exact hic
        have hlen1' : (outputMatchesUp idx P f1 hf1 (idx.lfDS.seq.pEnd iv.i - iv.b)
            (idx.saMinus iv.i) (idx.saMinusPhi iv.i) dict).matchesOut.length =
            idx.lfDS.seq.pEnd iv.i - iv.b := by
          have := h.i_mem.2; have := idx.lfDS.seq.pEnd_le iv.i
          exact nodup_length_eq_card_Ico hnd1' (a := iv.b)
            (by omega : idx.lfDS.seq.pEnd iv.i ≤ T.length)
            (fun x => (hmem1' x).trans
              ⟨fun ⟨t, h1, h2, hx⟩ => ⟨t, by omega, by omega, hx⟩,
               fun ⟨t, h1, h2, hx⟩ => ⟨t, by omega, by omega, hx⟩⟩)
        refine ⟨dictInvOn_congr hi1' (fun r _ => by simp only [hMtop_iff]),
          hnd1', fun x => (hmem1' x).trans (by simp only [hMtop_iff, and_assoc]),
          hrun1', hvh1', hins1', by omega, by omega, by omega⟩
    let Mmid : ℕ → Prop := fun r => idx.lfDS.seq.p ⟨iv.i.1 + 1, hi1⟩ ≤ r ∧
      r < idx.lfDS.seq.p iv.k ∧
      ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c
    have hmid := outputMiddleIntervals_spec idx P hf1 V n_max c ⟨iv.i.1 + 1, hi1⟩ iv.k
      (fun r => R0 r ∧ ¬ Mtop r) resTop.dict
      (fun t h1 h2 => ⟨⟨by have := h.i_mem.2; omega, by have := h.k_mem.1; omega⟩,
        fun ⟨_, hlt, _, _⟩ => by omega⟩) htop.1
    dsimp only at hmid
    set resMid := outputMiddleIntervals idx P f1 hf1 c ⟨iv.i.1 + 1, hi1⟩ iv.k resTop.dict
    let Mbot : ℕ → Prop := fun r => idx.lfDS.seq.p iv.k ≤ r ∧ r ≤ iv.e ∧
      ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c
    let resBot :=
      if idx.lFirst iv.k = c then ⟨[], resMid.dict, [], 1⟩
      else outputMatchesDown idx P f1 hf1 (iv.e - idx.lfDS.seq.p iv.k + 1)
        (idx.saPlus iv.k) (idx.saPlusIdx iv.k) resMid.dict
    have hbot : DictInvOn P T f1 hf1
          (fun r => R0 r ∧ ¬ Mtop r ∧ ¬ Mmid r ∧ ¬ Mbot r) resBot.dict ∧
        resBot.matchesOut.Nodup ∧
        (∀ x, x ∈ resBot.matchesOut ↔ ∃ r, Mbot r ∧
          x = (f1, saVal T r, List.lcpLen (P.drop f1) (T.drop (saVal T r)))) ∧
        ((Dynamic.spec (P.length + T.length) V n_max).run resMid.dict resBot.ops).1 = resBot.dict ∧
        (Dynamic.spec (P.length + T.length) V n_max).ValidHistory resMid.dict resBot.ops ∧
        countInserts resBot.ops = 0 ∧
        countQueries resBot.ops = resBot.matchesOut.length ∧
        countDeletes resBot.ops = resBot.matchesOut.length ∧
        resBot.steps ≤ 5 * resBot.matchesOut.length + 1 := by
      by_cases hkc : idx.lFirst iv.k = c
      · simp only [resBot, hkc, ↓reduceIte]
        refine ⟨dictInvOn_congr hmid.1 (fun r _ =>
            ⟨fun ⟨⟨hR0, hnt⟩, hnm⟩ => ⟨hR0, hnt, hnm, fun ⟨h1, h2, _, hne⟩ =>
              hne ((idx.lFirst_spec iv.k r h1 (lt_of_le_of_lt h2 h.k_mem.2)).trans hkc)⟩,
             fun ⟨hR0, hnt, hnm, _⟩ => ⟨⟨hR0, hnt⟩, hnm⟩⟩),
          List.nodup_nil, fun x => ?_, rfl, trivial, countInserts_nil, countQueries_nil,
          countDeletes_nil, by omega⟩
        simp only [List.not_mem_nil, false_iff, not_exists]
        rintro r ⟨⟨h1, h2, _, hne⟩, _⟩
        exact hne ((idx.lFirst_spec iv.k r h1 (lt_of_le_of_lt h2 h.k_mem.2)).trans hkc)
      · simp only [resBot, hkc, ↓reduceIte]
        have hdn := outputMatchesDown_spec idx P hf1 V n_max (iv.e - idx.lfDS.seq.p iv.k + 1)
          (idx.lfDS.seq.p iv.k) (idx.saPlus iv.k) (idx.saPlusIdx iv.k)
          (fun r => (R0 r ∧ ¬ Mtop r) ∧ ¬ Mmid r) resMid.dict
          (fun _ => by have := h.k_mem.1; omega)
          (fun _ => idx.saPlus_eq iv.k) (fun _ => idx.saPlusIdx_spec iv.k)
          (fun t h1 h2 => ⟨⟨⟨by have := h.i_mem.2; omega, by have := h.k_mem.1; omega⟩,
            fun ⟨_, hlt, _, _⟩ => by omega⟩, fun ⟨_, hlt, _, _⟩ => by omega⟩) hmid.1
        dsimp only at hdn
        obtain ⟨hi3, hnd3, hmem3, hrun3, hvh3, hins3, hqry3, hdel3, hst3⟩ := hdn
        have hMbot_iff : ∀ r, Mbot r ↔
            (idx.lfDS.seq.p iv.k ≤ r ∧
              r < idx.lfDS.seq.p iv.k + (iv.e - idx.lfDS.seq.p iv.k + 1)) := by
          intro r; have := h.k_mem.1; have := h.k_mem.2
          constructor
          · rintro ⟨h1, h2, _, _⟩; omega
          · rintro ⟨h1, h2⟩
            refine ⟨h1, by omega, by omega, ?_⟩
            rw [idx.lFirst_spec iv.k r h1 (by omega)]; exact hkc
        have hlen3 : (outputMatchesDown idx P f1 hf1 (iv.e - idx.lfDS.seq.p iv.k + 1)
            (idx.saPlus iv.k) (idx.saPlusIdx iv.k) resMid.dict).matchesOut.length =
            iv.e - idx.lfDS.seq.p iv.k + 1 := by
          have := h.k_mem.1
          have hcard := nodup_length_eq_card_Ico hnd3 (a := idx.lfDS.seq.p iv.k)
            (by omega : iv.e + 1 ≤ T.length)
            (fun x => (hmem3 x).trans
              ⟨fun ⟨t, h1, h2, hx⟩ => ⟨t, by omega, by omega, hx⟩,
               fun ⟨t, h1, h2, hx⟩ => ⟨t, by omega, by omega, hx⟩⟩)
          omega
        refine ⟨dictInvOn_congr hi3 (fun r _ => by rw [← hMbot_iff]; tauto),
          hnd3, fun x => (hmem3 x).trans (by simp only [hMbot_iff, and_assoc]),
          hrun3, hvh3, hins3, by omega, by omega, by omega⟩
    have hM_union : ∀ r, (iv.b ≤ r ∧ r ≤ iv.e ∧
        ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c) ↔
        Mtop r ∨ Mmid r ∨ Mbot r := by
      intro r
      constructor
      · rintro ⟨h1, h2, hr, hne⟩
        by_cases ht : r < idx.lfDS.seq.pEnd iv.i
        · exact Or.inl ⟨h1, ht, hr, hne⟩
        · by_cases hm : r < idx.lfDS.seq.p iv.k
          · exact Or.inr (Or.inl ⟨by omega, hm, hr, hne⟩)
          · exact Or.inr (Or.inr ⟨by omega, h2, hr, hne⟩)
      · rintro (⟨h1, h2, hr, hne⟩ | ⟨h1, h2, hr, hne⟩ | ⟨h1, h2, hr, hne⟩)
        · exact ⟨h1, by have := h.k_mem.1; omega, hr, hne⟩
        · exact ⟨by have := h.i_mem.2; omega, by have := h.k_mem.1; omega, hr, hne⟩
        · exact ⟨by have := h.i_mem.2; omega, h2, hr, hne⟩
    have hdisj_tm : ∀ x ∈ resTop.matchesOut, ∀ y ∈ resMid.matchesOut, x ≠ y := by
      intro x hx1 y hy2 hxy; subst hxy
      obtain ⟨r₁, ⟨_, h1b, hr1, _⟩, rfl⟩ := htop.2.2.1 x |>.mp hx1
      obtain ⟨r₂, ⟨h2a, _, hr2, _⟩, heq⟩ := hmid.2.2.1 _ |>.mp hy2
      have h1 := congrArg (fun p => p.2.1) heq; dsimp only at h1
      have := saVal_inj T hr1 hr2 h1; omega
    have hdisj_tmb : ∀ x ∈ resTop.matchesOut ++ resMid.matchesOut,
        ∀ y ∈ resBot.matchesOut, x ≠ y := by
      intro x hx1 y hy2 hxy; subst hxy
      obtain ⟨r₂, ⟨h2a, _, hr2, _⟩, heq⟩ := hbot.2.2.1 x |>.mp hy2
      rcases List.mem_append.mp hx1 with ht | hm
      · obtain ⟨r₁, ⟨_, h1b, hr1, _⟩, heq1⟩ := htop.2.2.1 x |>.mp ht
        have h1 := congrArg (fun p => p.2.1) (heq1.symm.trans heq); dsimp only at h1
        have := saVal_inj T hr1 hr2 h1; omega
      · obtain ⟨r₁, ⟨_, h1b, hr1, _⟩, heq1⟩ := hmid.2.2.1 x |>.mp hm
        have h1 := congrArg (fun p => p.2.1) (heq1.symm.trans heq); dsimp only at h1
        have := saVal_inj T hr1 hr2 h1; omega
    have hnd_all : (resTop.matchesOut ++ resMid.matchesOut ++ resBot.matchesOut).Nodup :=
      List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨htop.2.1, hmid.2.1, hdisj_tm⟩,
        hbot.2.1, hdisj_tmb⟩
    have hmem_all : ∀ x, x ∈ resTop.matchesOut ++ resMid.matchesOut ++ resBot.matchesOut ↔
        ∃ r, (iv.b ≤ r ∧ r ≤ iv.e ∧
          ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) ≠ c) ∧
          x = (f1, saVal T r, List.lcpLen (P.drop f1) (T.drop (saVal T r))) := by
      intro x
      simp only [List.mem_append, htop.2.2.1, hmid.2.2.1, hbot.2.2.1]
      constructor
      · rintro ((⟨r, h1, rfl⟩ | ⟨r, h1, rfl⟩) | ⟨r, h1, rfl⟩)
        · exact ⟨r, (hM_union r).mpr (Or.inl h1), rfl⟩
        · exact ⟨r, (hM_union r).mpr (Or.inr (Or.inl h1)), rfl⟩
        · exact ⟨r, (hM_union r).mpr (Or.inr (Or.inr h1)), rfl⟩
      · rintro ⟨r, hM, rfl⟩
        rcases (hM_union r).mp hM with h1 | h2 | h3
        · exact Or.inl (Or.inl ⟨r, h1, rfl⟩)
        · exact Or.inl (Or.inr ⟨r, h2, rfl⟩)
        · exact Or.inr ⟨r, h3, rfl⟩
    have hnm_eq := hlen_eq_nm _ hnd_all hmem_all
    rw [List.length_append, List.length_append] at hnm_eq
    have hst_mid : resMid.steps ≤ 7 * resMid.matchesOut.length + 1 := by
      have := hmid.2.2.2.2.2.2.2.2
      split_ifs at this <;> omega
    have hst_top : resTop.steps ≤ 5 * resTop.matchesOut.length + 1 := htop.2.2.2.2.2.2.2.2
    have hst_bot : resBot.steps ≤ 5 * resBot.matchesOut.length + 1 := hbot.2.2.2.2.2.2.2.2
    have hq_top : countQueries resTop.ops = resTop.matchesOut.length := htop.2.2.2.2.2.2.1
    have hq_mid : countQueries resMid.ops = resMid.matchesOut.length := hmid.2.2.2.2.2.2.1
    have hq_bot : countQueries resBot.ops = resBot.matchesOut.length := hbot.2.2.2.2.2.2.1
    have hd_top : countDeletes resTop.ops = resTop.matchesOut.length := htop.2.2.2.2.2.2.2.1
    have hd_mid : countDeletes resMid.ops = resMid.matchesOut.length := hmid.2.2.2.2.2.2.2.1
    have hd_bot : countDeletes resBot.ops = resBot.matchesOut.length := hbot.2.2.2.2.2.2.2.1
    have hfinal_inv : DictInvOn P T f1 hf1 (fun r => iv.b ≤ r ∧ r ≤ iv.e ∧
        ∃ hr : r < T.length, (bwtLast T)[r]'(by rw [length_bwtLast]; exact hr) = c) resBot.dict :=
      dictInvOn_congr hbot.1 fun r _ => by
        rw [← hkeep_iff r]
        constructor
        · rintro ⟨hR0, hnt, hnm, hnb⟩
          refine ⟨hR0, fun hM => ?_⟩
          rcases (hM_union r).mp hM with h1 | h2 | h3
          · exact hnt h1
          · exact hnm h2
          · exact hnb h3
        · rintro ⟨hR0, hnotM⟩
          exact ⟨hR0, fun h1 => hnotM ((hM_union r).mpr (Or.inl h1)),
            fun h2 => hnotM ((hM_union r).mpr (Or.inr (Or.inl h2))),
            fun h3 => hnotM ((hM_union r).mpr (Or.inr (Or.inr h3)))⟩
    refine ⟨hfinal_inv,
      hnd_all, hmem_all,
      by change ((Dynamic.spec (P.length + T.length) V n_max).run dict
           (resTop.ops ++ resMid.ops ++ resBot.ops)).1 = resBot.dict
         rw [StateTransitionSpec.run_append, StateTransitionSpec.run_append,
           htop.2.2.2.1, hmid.2.2.2.1, hbot.2.2.2.1],
      by change (Dynamic.spec (P.length + T.length) V n_max).ValidHistory dict
           (resTop.ops ++ resMid.ops ++ resBot.ops)
         rw [StateTransitionSpec.validHistory_append, StateTransitionSpec.validHistory_append,
           StateTransitionSpec.run_append, htop.2.2.2.1, hmid.2.2.2.1]
         exact ⟨⟨htop.2.2.2.2.1, hmid.2.2.2.2.1⟩, hbot.2.2.2.2.1⟩,
      by change countInserts (resTop.ops ++ resMid.ops ++ resBot.ops) = 0
         rw [countInserts_append, countInserts_append,
           htop.2.2.2.2.2.1, hmid.2.2.2.2.2.1, hbot.2.2.2.2.2.1],
      by change countQueries (resTop.ops ++ resMid.ops ++ resBot.ops) =
           nonMatchCount T iv.b iv.e c
         rw [countQueries_append, countQueries_append, hq_top, hq_mid, hq_bot]; omega,
      by change countDeletes (resTop.ops ++ resMid.ops ++ resBot.ops) =
           nonMatchCount T iv.b iv.e c
         rw [countDeletes_append, countDeletes_append, hd_top, hd_mid, hd_bot]; omega,
      by change resTop.steps + resMid.steps + resBot.steps + 1 ≤
           7 * nonMatchCount T iv.b iv.e c + 7
         omega⟩

end Phase1

end Papers.arxiv_2505_15698
