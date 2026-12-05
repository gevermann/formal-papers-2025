module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2505_02373.BATCAltitudeSlice

import Mathlib.Tactic.Linarith

/-!
# Altitude Optimization for Bijective Altitude Terrain Cover (Lemma 21, Theorem 5)

This file completes Section 4.2 of Kang–Kim–Ahn (`arXiv:2505.02373`, `main.tex:1188-1230`):

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.computeBATCStage1M`: $O(n)$-time construction of the stage-1
  altitude intervals $I_{1, 1}, \dots, I_{1, m}$ and greedy reach indices $s_{1, 1}, \dots,
  s_{1, m}$ from **Lemma 19**.
- `Papers.arxiv_2505_02373.Terrain.computeBATCNextIntervalsM`: **Lemma 21**
  (`lem:BATC.computing_indices_recursively`, `main.tex:1188-1214`), advancing stage `i` intervals to
  stage `i + 1` in $O(n)$ time via Pass 1 (`buildPosSlicesM`) and Pass 2 left-to-right negative-edge
  sweep.
- `Papers.arxiv_2505_02373.Terrain.solveBATCAltitudeM`: **Theorem 5** (`thm:BATC_(2)_3_main`,
  `main.tex:1227-1230`), computing the minimum feasible altitude $h^*$ and an optimal $k$-guard BATC
  vertex partition on $L(h^*)$ in $O(kn)$ time.

## Main results

- `Papers.arxiv_2505_02373.Terrain.computeBATCStage1M_time`, `computeBATCStage1M_spec`:
  $O(n)$ time and `ValidBATCStage 1` specification for stage 1.
- `Papers.arxiv_2505_02373.Terrain.computeBATCNextIntervalsM_time`,
  `computeBATCNextIntervalsM_spec`: $O(n)$ time (`≤ 58 * T.n`) and exact `ValidBATCStage (i + 1)`
  transition (**Lemma 21**).
- `Papers.arxiv_2505_02373.Terrain.solveBATCAltitudeM_time`, `solveBATCAltitudeM_spec`:
  $O(kn)$ time (`≤ 155 * k * T.n`) and exact `IsOptimalBATCAltitude` optimality (**Theorem 5**).
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ### Timed list helpers and interval coalescing -/

/-- Timed list length in `TimeM ℕ`. -/
private def batcListLengthM {α : Type*} : List α → TimeM ℕ ℕ
  | [] => pure 0
  | _ :: xs => do
    ✓
    let m ← batcListLengthM xs
    pure (m + 1)

private lemma batcListLengthM_ret {α : Type*} (xs : List α) :
    ⟪batcListLengthM xs⟫ = xs.length := by
  induction xs with
  | nil => simp [batcListLengthM]
  | cons _ xs ih => simp [batcListLengthM, ih]

private lemma batcListLengthM_time {α : Type*} (xs : List α) :
    (batcListLengthM xs).time = xs.length := by
  induction xs with
  | nil => simp [batcListLengthM]
  | cons _ xs ih =>
    simp only [batcListLengthM, time_bind, time_tick, time_pure, ih, List.length_cons]
    omega

/-- Timed list replication in `TimeM ℕ`. -/
private def batcListReplicateM {α : Type*} (x : α) : ℕ → TimeM ℕ (List α)
  | 0 => pure []
  | m + 1 => do
    ✓
    let rest ← batcListReplicateM x m
    pure (x :: rest)

private lemma batcListReplicateM_ret {α : Type*} (x : α) (m : ℕ) :
    ⟪batcListReplicateM x m⟫ = List.replicate m x := by
  induction m with
  | zero => simp [batcListReplicateM]
  | succ m ih => simp [batcListReplicateM, ih, List.replicate_succ]

private lemma batcListReplicateM_time {α : Type*} (x : α) (m : ℕ) :
    (batcListReplicateM x m).time = m := by
  induction m with
  | zero => simp [batcListReplicateM]
  | succ m ih =>
    simp only [batcListReplicateM, time_bind, time_tick, time_pure, ih]
    omega

/-- Timed last-element extraction with default fallback in `TimeM ℕ`. -/
private def batcListLastOrM {α : Type*} (d : α) : List α → TimeM ℕ α
  | [] => pure d
  | [x] => do
    ✓
    pure x
  | _ :: y :: rest => do
    ✓
    batcListLastOrM d (y :: rest)

private lemma batcListLastOrM_ret {α : Type*} (d : α) (xs : List α) (hne : xs ≠ []) :
    ⟪batcListLastOrM d xs⟫ = xs.getLast hne := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons x rest ih =>
    cases rest with
    | nil => simp [batcListLastOrM]
    | cons y ys =>
      simp only [batcListLastOrM, ret_bind]
      exact (ih (List.cons_ne_nil _ _)).trans (List.getLast_cons (List.cons_ne_nil _ _)).symm

private lemma batcListLastOrM_time {α : Type*} (d : α) (xs : List α) :
    (batcListLastOrM d xs).time ≤ xs.length := by
  induction xs with
  | nil => simp [batcListLastOrM]
  | cons x rest ih =>
    cases rest with
    | nil => simp [batcListLastOrM]
    | cons y ys =>
      simp only [batcListLastOrM, time_bind, time_tick, List.length_cons] at ih ⊢
      omega

/-- Push a new stage interval `seg` onto a reverse-ordered accumulator, merging it with the
previous interval whenever both share the same `reach` index. -/
def pushBATCInterval (seg : BATCInterval) : List BATCInterval → List BATCInterval
  | [] => [seg]
  | prev :: rest =>
    if prev.reach = seg.reach then
      ⟨prev.lo, seg.hi, prev.reach⟩ :: rest
    else
      seg :: prev :: rest

private lemma pushBATCInterval_length_le (seg : BATCInterval) (acc : List BATCInterval) :
    (pushBATCInterval seg acc).length ≤ acc.length + 1 := by
  cases acc with
  | nil => simp [pushBATCInterval]
  | cons prev rest =>
    simp only [pushBATCInterval]
    split_ifs <;> simp

namespace Terrain

variable (T : Terrain)

/-! ### Stage 1 construction (`computeBATCStage1M`, $O(n)$) -/

/-- Scan `[w(0, 1), ..., w(0, n - 1)]` in linear time, emitting maximal altitude intervals with
constant 1-guard greedy reach (in reverse order). -/
noncomputable def groupStage1AuxM (curLo : ℝ) (curReach : ℕ) :
    List (ℝ × ℝ) → List BATCInterval → TimeM ℕ (List BATCInterval)
  | [], acc => do
    ✓
    pure (⟨curLo, ⊤, curReach⟩ :: acc)
  | w :: rest, acc => do
    ✓
    if curLo < w.2 then
      groupStage1AuxM w.2 (curReach + 1) rest (⟨curLo, (w.2 : WithTop ℝ), curReach⟩ :: acc)
    else
      groupStage1AuxM curLo (curReach + 1) rest acc

/-- Compute the stage-1 altitude partition $I_{1, 1}, \dots, I_{1, m}$ and reaches
$s_{1, 1}, \dots, s_{1, m}$ in $O(n)$ time via **Lemma 19**. -/
noncomputable def computeBATCStage1M : TimeM ℕ (List BATCInterval) := do
  let ws ← T.computeLowestVerticesM 0 (T.n - 1) (by have := T.hn; omega) (by have := T.hn; omega)
  let rev ← groupStage1AuxM T.maxY 0 ws []
  listReverseM rev

private lemma groupStage1AuxM_time_len (curLo : ℝ) (curReach : ℕ)
    (ws : List (ℝ × ℝ)) (acc : List BATCInterval) :
    (groupStage1AuxM curLo curReach ws acc).time ≤ ws.length + 1 ∧
    ⟪groupStage1AuxM curLo curReach ws acc⟫.length ≤ acc.length + ws.length + 1 := by
  induction ws generalizing curLo curReach acc with
  | nil =>
    simp only [groupStage1AuxM, time_bind, time_tick, time_pure, ret_bind, ret_pure,
      List.length_nil, List.length_cons]
    omega
  | cons w rest ih =>
    simp only [groupStage1AuxM, time_bind, time_tick, ret_bind, List.length_cons]
    split_ifs
    · have ⟨ht, hl⟩ := ih w.2 (curReach + 1) (⟨curLo, (w.2 : WithTop ℝ), curReach⟩ :: acc)
      simp only [List.length_cons] at hl
      omega
    · have ⟨ht, hl⟩ := ih curLo (curReach + 1) acc
      omega

/-- Running time of `computeBATCStage1M`: at most `40 * T.n + 18` ticks ($O(n)$). -/
theorem computeBATCStage1M_time :
    (T.computeBATCStage1M).time ≤ 40 * T.n + 18 := by
  unfold computeBATCStage1M
  simp only [time_bind, listReverseM_time]
  have h1 := T.computeLowestVerticesM_time 0 (T.n - 1)
    (by have := T.hn; omega) (by have := T.hn; omega)
  have ⟨hlen, _⟩ := T.computeLowestVerticesM_spec (i := 0) (j := T.n - 1)
    (by have := T.hn; omega) (by have := T.hn; omega)
  set ws := ⟪T.computeLowestVerticesM 0 (T.n - 1) (by have := T.hn; omega)
    (by have := T.hn; omega)⟫
  have ⟨ht2, hl2⟩ := groupStage1AuxM_time_len T.maxY 0 ws []
  simp only [List.length_nil, zero_add] at hl2
  have hn := T.hn
  omega

/-- Reverse-accumulator invariant for constructing a `ValidBATCStage i` partition up to `hiCur`. -/
private def RevStageInv (i : ℕ) (hiCur : WithTop ℝ) (acc : List BATCInterval) : Prop :=
  (acc = [] → hiCur = (T.maxY : WithTop ℝ)) ∧
  (∀ top rest, acc = top :: rest → top.hi = hiCur) ∧
  (∀ hne : acc ≠ [],
    (acc.reverse[0]'(by rw [List.length_reverse]; exact List.length_pos_of_ne_nil hne)).lo =
      T.maxY) ∧
  (∀ t (ht : t + 1 < acc.reverse.length),
    acc.reverse[t].hi = (acc.reverse[t + 1].lo : WithTop ℝ)) ∧
  (∀ seg ∈ acc, (seg.lo : WithTop ℝ) < seg.hi ∧ seg.reach < T.n) ∧
  acc.reverse.Pairwise (fun a b => a.reach < b.reach) ∧
  (∀ seg ∈ acc, ∀ h : ℝ, seg.lo ≤ h → (h : WithTop ℝ) < seg.hi →
    (T.batcGreedyReach i h).val = seg.reach)

private lemma revStageInv_empty (i : ℕ) :
    T.RevStageInv i (T.maxY : WithTop ℝ) [] :=
  ⟨fun _ => rfl, fun _ _ h => (by cases h), fun h => (h rfl).elim,
    fun _ ht => by simp at ht, fun _ h => (List.not_mem_nil h).elim,
    by simp, fun _ h => (List.not_mem_nil h).elim⟩

private lemma revStageInv_to_valid {i : ℕ} {acc : List BATCInterval} (hne : acc ≠ [])
    (hinv : T.RevStageInv i ⊤ acc) :
    T.ValidBATCStage i acc.reverse := by
  obtain ⟨_, htop, h0, habut, hbounds, hpw, hexact⟩ := hinv
  have hne_rev : acc.reverse ≠ [] := by simpa using hne
  obtain ⟨top, rest, hacc⟩ := List.exists_cons_of_ne_nil hne
  have hlast : acc.reverse.getLast hne_rev = top := by
    simp [hacc]
  rw [T.validBATCStage_iff]
  refine ⟨hne_rev, h0 hne, by rw [hlast]; exact htop top rest hacc, habut,
    fun seg hseg => hbounds seg (List.mem_reverse.mp hseg), hpw,
    fun seg hseg => hexact seg (List.mem_reverse.mp hseg)⟩

private lemma revStageInv_push {i : ℕ} {curLo : ℝ} {nextHi : WithTop ℝ} {r : ℕ}
    {acc : List BATCInterval} (hinv : T.RevStageInv i (curLo : WithTop ℝ) acc)
    (hlohi : (curLo : WithTop ℝ) < nextHi) (hrn : r < T.n)
    (hex : ∀ h : ℝ, curLo ≤ h → (h : WithTop ℝ) < nextHi → (T.batcGreedyReach i h).val = r) :
    T.RevStageInv i nextHi (pushBATCInterval ⟨curLo, nextHi, r⟩ acc) := by
  obtain ⟨hnil, htop, h0, habut, hbounds, hpw, hexact⟩ := hinv
  cases hacc : acc with
  | nil =>
    have hcur : curLo = T.maxY := WithTop.coe_inj.mp (hnil hacc)
    simp only [pushBATCInterval]
    refine ⟨fun h => (by cases h), fun top _ heq => by injection heq with h1 _; rw [← h1],
      fun _ => by simp [hcur], fun _ ht => by simp at ht,
      fun seg hseg => by rw [List.mem_singleton.mp hseg]; exact ⟨hlohi, hrn⟩,
      by simp, fun seg hseg => by rw [List.mem_singleton.mp hseg]; exact hex⟩
  | cons prev rest =>
    have hprev_hi : prev.hi = (curLo : WithTop ℝ) := htop prev rest hacc
    have ⟨hprev_lohi, hprev_rn⟩ := hbounds prev (hacc ▸ List.mem_cons_self)
    have hprev_lt_cur : prev.lo < curLo := WithTop.coe_lt_coe.mp (hprev_hi ▸ hprev_lohi)
    have hprev_le_r : prev.reach ≤ r := by
      have h1 := hexact prev (hacc ▸ List.mem_cons_self) prev.lo le_rfl hprev_lohi
      have h2 := hex curLo le_rfl hlohi
      have hmono := T.batcGreedyReach_mono_h i hprev_lt_cur.le
      change (T.batcGreedyReach i prev.lo).val ≤ (T.batcGreedyReach i curLo).val at hmono
      omega
    have hrev_eq : acc.reverse = rest.reverse ++ [prev] := by rw [hacc]; simp
    simp only [pushBATCInterval]
    by_cases hmerge : prev.reach = r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hmerge)]
      set merged : BATCInterval := ⟨prev.lo, nextHi, prev.reach⟩
      have hrev_new : (merged :: rest).reverse = rest.reverse ++ [merged] := by simp
      have hlen_m : (merged :: rest).reverse.length = rest.reverse.length + 1 := by
        rw [hrev_new, List.length_append, List.length_singleton]
      have hlen_p : (rest.reverse ++ [prev]).length = rest.reverse.length + 1 := by
        rw [List.length_append, List.length_singleton]
      refine ⟨fun h => (by cases h),
        fun top _ heq => by injection heq with h1 _; rw [← h1],
        fun _ => ?_, ?_, ?_, ?_, ?_⟩
      · cases hrest : rest.reverse with
        | nil =>
          have h0' := h0 (hacc ▸ List.cons_ne_nil _ _)
          simp only [hrev_eq, hrest, List.nil_append, List.getElem_cons_zero] at h0'
          simp [hrest, merged, h0']
        | cons u us =>
          have h0' := h0 (hacc ▸ List.cons_ne_nil _ _)
          simp only [hrev_eq, hrest, List.cons_append, List.getElem_cons_zero] at h0'
          simp [hrest, h0']
      · intro t ht
        rw [hlen_m] at ht
        have hab' := habut t (by rw [hrev_eq, hlen_p]; omega)
        simp only [hrev_eq] at hab'
        rcases (Nat.lt_succ_iff.mp ht).eq_or_lt with hteq | htlt
        · have ht1 : t < rest.reverse.length := by omega
          have hL : (merged :: rest).reverse[t]'(by omega) = rest.reverse[t]'ht1 := by
            simp only [hrev_new]; exact List.getElem_append_left ht1
          have hR : (merged :: rest).reverse[t + 1]'(by omega) = merged := by
            simp only [hrev_new]; rw [List.getElem_append_right (by omega)]; simp [hteq]
          have hL0 : (rest.reverse ++ [prev])[t]'(by omega) = rest.reverse[t]'ht1 :=
            List.getElem_append_left ht1
          have hR0 : (rest.reverse ++ [prev])[t + 1]'(by omega) = prev := by
            rw [List.getElem_append_right (by omega)]; simp [hteq]
          rw [hL, hR]; rw [hL0, hR0] at hab'; exact hab'
        · have ht1 : t < rest.reverse.length := by omega
          have hL : (merged :: rest).reverse[t]'(by omega) = rest.reverse[t]'ht1 := by
            simp only [hrev_new]; exact List.getElem_append_left ht1
          have hR : (merged :: rest).reverse[t + 1]'(by omega) = rest.reverse[t + 1]'htlt := by
            simp only [hrev_new]; exact List.getElem_append_left htlt
          have hL0 : (rest.reverse ++ [prev])[t]'(by omega) = rest.reverse[t]'ht1 :=
            List.getElem_append_left ht1
          have hR0 : (rest.reverse ++ [prev])[t + 1]'(by omega) = rest.reverse[t + 1]'htlt :=
            List.getElem_append_left htlt
          rw [hL, hR]; rw [hL0, hR0] at hab'; exact hab'
      · intro seg hseg
        rcases List.mem_cons.mp hseg with rfl | hseg'
        · exact ⟨(WithTop.coe_lt_coe.mpr hprev_lt_cur).trans hlohi, hprev_rn⟩
        · exact hbounds seg (hacc ▸ List.mem_cons_of_mem _ hseg')
      · rw [hrev_new]
        rw [hrev_eq, List.pairwise_append] at hpw
        exact List.pairwise_append.mpr ⟨hpw.1, List.pairwise_singleton _ _,
          fun u hu v hv => by
            rw [List.mem_singleton.mp hv]
            exact hpw.2.2 u hu prev List.mem_cons_self⟩
      · intro seg hseg h h1 h2
        rcases List.mem_cons.mp hseg with rfl | hseg'
        · rcases lt_or_ge h curLo with hlt | hge
          · exact hexact prev (hacc ▸ List.mem_cons_self) h h1
              (hprev_hi ▸ WithTop.coe_lt_coe.mpr hlt)
          · exact (hex h hge h2).trans hmerge.symm
        · exact hexact seg (hacc ▸ List.mem_cons_of_mem _ hseg') h h1 h2
    · simp only [hmerge, ↓reduceIte]
      have hprev_lt_r : prev.reach < r := lt_of_le_of_ne hprev_le_r hmerge
      set segN : BATCInterval := ⟨curLo, nextHi, r⟩
      have hrev_new : (segN :: prev :: rest).reverse = acc.reverse ++ [segN] := by
        rw [hacc]; simp [List.append_assoc]
      have hlen_new : (segN :: prev :: rest).reverse.length = acc.reverse.length + 1 := by
        rw [hrev_new, List.length_append, List.length_singleton]
      refine ⟨fun h => (by cases h),
        fun top _ heq => by injection heq with h1 _; rw [← h1],
        fun _ => ?_, ?_, ?_, ?_, ?_⟩
      · have hne_a : acc ≠ [] := hacc ▸ List.cons_ne_nil _ _
        have h0' := h0 hne_a
        have hpos : 0 < acc.reverse.length := by
          rw [List.length_reverse]; exact List.length_pos_of_ne_nil hne_a
        have hget0 : (segN :: prev :: rest).reverse[0]'(by omega) = acc.reverse[0]'hpos := by
          simp only [hrev_new]; exact List.getElem_append_left hpos
        rw [hget0]; exact h0'
      · intro t ht
        rw [hlen_new] at ht
        rcases (Nat.lt_succ_iff.mp ht).eq_or_lt with hteq | htlt
        · have ht1 : t < acc.reverse.length := by omega
          have hL : (segN :: prev :: rest).reverse[t]'(by omega) = acc.reverse[t]'ht1 := by
            simp only [hrev_new]; exact List.getElem_append_left ht1
          have hR : (segN :: prev :: rest).reverse[t + 1]'(by omega) = segN := by
            simp only [hrev_new]; rw [List.getElem_append_right (by omega)]; simp [hteq]
          have hlast_eq : acc.reverse[t]'ht1 = prev := by
            have h1 : acc.reverse[acc.reverse.length - 1]'(by omega) =
                acc.reverse.getLast (by simp [hacc]) := (List.getLast_eq_getElem _).symm
            have h2 : acc.reverse.getLast (by simp [hacc]) = prev := by simp [hacc]
            have ht_eq : t = acc.reverse.length - 1 := by omega
            simpa [ht_eq] using h1.trans h2
          rw [hL, hR, hlast_eq]; exact hprev_hi
        · have ht1 : t < acc.reverse.length := by omega
          have hL : (segN :: prev :: rest).reverse[t]'(by omega) = acc.reverse[t]'ht1 := by
            simp only [hrev_new]; exact List.getElem_append_left ht1
          have hR : (segN :: prev :: rest).reverse[t + 1]'(by omega) =
              acc.reverse[t + 1]'htlt := by
            simp only [hrev_new]; exact List.getElem_append_left htlt
          rw [hL, hR]; exact habut t htlt
      · intro seg hseg
        rcases List.mem_cons.mp hseg with rfl | hseg'
        · exact ⟨hlohi, hrn⟩
        · exact hbounds seg (hacc ▸ hseg')
      · rw [hrev_new]
        refine List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, fun u hu v hv => ?_⟩
        rw [List.mem_singleton.mp hv]
        rw [hrev_eq] at hu
        rcases List.mem_append.mp hu with hu1 | hu2
        · rw [hrev_eq, List.pairwise_append] at hpw
          exact (hpw.2.2 u hu1 prev List.mem_cons_self).trans hprev_lt_r
        · rw [List.mem_singleton.mp hu2]; exact hprev_lt_r
      · intro seg hseg h h1 h2
        rcases List.mem_cons.mp hseg with rfl | hseg'
        · exact hex h h1 h2
        · exact hexact seg (hacc ▸ hseg') h h1 h2

/-- Helper: `w(0, 1).2 = T.maxY` because `(x(v_0), T.maxY) ∈ E(0, 1)`. -/
private lemma isSubchainLowestVert_one_y {w : ℝ × ℝ}
    (hw : T.IsSubchainLowestVert 0 1 (by have := T.hn; omega) w) :
    w.2 = T.maxY := by
  have hw' := (T.isSubchainLowestVert_iff _ _ _ _).mp hw
  have hmem : ((T.verts ⟨0, by have := T.hn; omega⟩).1, T.maxY) ∈ T.subchainRegion 0 1 := by
    rw [T.mem_subchainRegion_iff]
    intro e _ he1
    have he0 : e.val = 0 := by omega
    have hL : (T.leftVert e).1 = (T.verts ⟨0, by have := T.hn; omega⟩).1 := by
      rw [T.leftVert_eq]; congr 2; exact Fin.ext he0
    rw [T.mem_edgeUpperHalfPlane_iff, ← hL, T.edgeLine_left]
    exact T.point_y_le_maxY (T.leftVert_mem_graph e)
  exact le_antisymm (hw'.2.2.2 _ le_rfl hmem).1 hw'.1

/-- Exact specification of `computeBATCStage1M`: produces a valid stage-1 partition of
`[T.maxY, ∞)` with strictly increasing reaches and exact 1-guard greedy reach on every interval. -/
theorem computeBATCStage1M_spec :
    T.ValidBATCStage 1 ⟪T.computeBATCStage1M⟫ := by
  have h0 : 0 < T.n := by have := T.hn; omega
  have hlast : T.n - 1 < T.n := by have := T.hn; omega
  have ⟨hlen, hws_spec⟩ := T.computeLowestVerticesM_spec (i := 0) (j := T.n - 1) h0 hlast
  set ws := ⟪T.computeLowestVerticesM 0 (T.n - 1) h0 hlast⟫
  have hreach_eq : ∀ (r : ℕ) (hr : 1 ≤ r) (hrn : r < T.n) (h : ℝ), T.maxY ≤ h →
      (ws[r - 1]'(by omega)).2 ≤ h →
      (∀ (hr' : r < T.n - 1), h < (ws[r]'(by omega)).2) →
      (T.batcGreedyReach 1 h).val = r := by
    intro r hr hrn h hh hle hgt
    rw [T.batcGreedyReach_succ, T.batcGreedyReach_zero]
    have hw_r := hws_spec (r - 1) (by omega)
    rw [show 0 + 1 + (r - 1) = r by omega] at hw_r
    have hfeas_r : ∃ x : ℝ, (x, h) ∈ T.subchainRegion 0 r :=
      (T.exists_mem_subchainRegion_iff_lowestVert_y_le hw_r hh).mpr hle
    have hge_r : r ≤ (T.batcMaxReach ⟨0, h0⟩ h).val :=
      (T.batcMaxReach_spec ⟨0, h0⟩ h).2.2 ⟨r, hrn⟩ (Nat.zero_le _) hfeas_r
    by_contra hne_r
    have hgt_r : r + 1 ≤ (T.batcMaxReach ⟨0, h0⟩ h).val := by omega
    have hlt_last : r < T.n - 1 := by
      have := (T.batcMaxReach ⟨0, h0⟩ h).isLt; omega
    have ⟨_, ⟨x, hx⟩, _⟩ := T.batcMaxReach_spec ⟨0, h0⟩ h
    have hx_next : (x, h) ∈ T.subchainRegion 0 (r + 1) :=
      T.subchainRegion_mono le_rfl hgt_r hx
    have hw_next := hws_spec r (by omega)
    rw [show 0 + 1 + r = r + 1 by omega] at hw_next
    have hle_next := (T.exists_mem_subchainRegion_iff_lowestVert_y_le hw_next hh).mp ⟨x, hx_next⟩
    linarith [hgt hlt_last]
  have hgen : ∀ (rem : List (ℝ × ℝ)) (curLo : ℝ) (curReach : ℕ) (acc : List BATCInterval),
      rem = ws.drop curReach →
      (hrn : curReach < T.n) →
      T.maxY ≤ curLo →
      (∀ (hr1 : 1 ≤ curReach), (ws[curReach - 1]'(by rw [hlen]; omega)).2 ≤ curLo) →
      (curReach = 0 → curLo = T.maxY ∧ acc = []) →
      (∀ p ∈ acc, p.reach < curReach) →
      T.RevStageInv 1 (curLo : WithTop ℝ) acc →
      (∀ w ∈ rem, curLo ≤ w.2) →
      let out := ⟪groupStage1AuxM curLo curReach rem acc⟫
      out ≠ [] ∧ T.RevStageInv 1 ⊤ out := by
    intro rem
    induction rem with
    | nil =>
      intro curLo curReach acc hrem hrn hmax hprev _ hacc_lt hinv _
      have hcur_eq : curReach = T.n - 1 := by
        have := congrArg List.length hrem
        simp only [List.length_nil, List.length_drop, hlen] at this; omega
      have hr_pos : 1 ≤ curReach := by have := T.hn; omega
      simp only [groupStage1AuxM, ret_bind, ret_pure]
      have hpush := T.revStageInv_push (r := curReach) (nextHi := ⊤) hinv
        (WithTop.coe_lt_top _) hrn (fun h h1 _ =>
          hreach_eq curReach hr_pos hrn h (hmax.trans h1) ((hprev hr_pos).trans h1)
            (fun hlt => by omega))
      have hcons_eq : pushBATCInterval ⟨curLo, ⊤, curReach⟩ acc = ⟨curLo, ⊤, curReach⟩ :: acc := by
        cases hacc : acc with
        | nil => rfl
        | cons p ps =>
          have hp_lt : p.reach < curReach := hacc_lt p (hacc ▸ List.mem_cons_self)
          simp [pushBATCInterval, hp_lt.ne]
      rw [hcons_eq] at hpush
      exact ⟨List.cons_ne_nil _ _, hpush⟩
    | cons w rest ih =>
      intro curLo curReach acc hrem hrn hmax hprev hzero hacc_lt hinv hge_rem
      have hcur_lt : curReach < ws.length := by
        by_contra hge; rw [List.drop_eq_nil_of_le (not_lt.mp hge)] at hrem; cases hrem
      have hw_eq : w = ws[curReach]'hcur_lt := by
        have := List.cons_getElem_drop_succ (l := ws) (n := curReach) (h := hcur_lt)
        rw [← hrem] at this; exact (List.cons.inj this).1.symm
      have hrest_eq : rest = ws.drop (curReach + 1) := by
        have := List.cons_getElem_drop_succ (l := ws) (n := curReach) (h := hcur_lt)
        rw [← hrem] at this; exact (List.cons.inj this).2.symm
      have hmono_rem : ∀ u ∈ rest, w.2 ≤ u.2 := by
        intro u hu
        rw [hrest_eq] at hu
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
        rw [List.getElem_drop, hw_eq]
        have hw1 := (T.isSubchainLowestVert_iff _ _ _ _).mp (hws_spec curReach hcur_lt)
        have hw2 := (T.isSubchainLowestVert_iff _ _ _ _).mp
          (hws_spec (curReach + 1 + k) (by simp at hk; omega))
        exact (hw1.2.2.2 _ hw2.1 (T.subchainRegion_mono le_rfl (by omega) hw2.2.2.1)).1
      simp only [groupStage1AuxM, ret_bind]
      by_cases hjump : curLo < w.2
      · simp only [hjump, ↓reduceIte]
        have hr_pos : 1 ≤ curReach := by
          by_contra h0'; push Not at h0'
          have hc0 : curReach = 0 := by omega
          have ⟨hcl, _⟩ := hzero hc0
          have hw0 := T.isSubchainLowestVert_one_y (by
            simpa [hc0] using hws_spec curReach hcur_lt)
          rw [hw_eq] at hjump; simp only [hc0] at hjump; linarith
        have hpush := T.revStageInv_push (r := curReach) (nextHi := (w.2 : WithTop ℝ)) hinv
          (WithTop.coe_lt_coe.mpr hjump) hrn (fun h h1 h2 =>
            hreach_eq curReach hr_pos hrn h (hmax.trans h1) ((hprev hr_pos).trans h1)
              (fun _ => by rw [← hw_eq]; exact WithTop.coe_lt_coe.mp h2))
        have hcons_eq : pushBATCInterval ⟨curLo, (w.2 : WithTop ℝ), curReach⟩ acc =
            ⟨curLo, (w.2 : WithTop ℝ), curReach⟩ :: acc := by
          cases hacc : acc with
          | nil => rfl
          | cons p ps =>
            have hp_lt : p.reach < curReach := hacc_lt p (hacc ▸ List.mem_cons_self)
            simp [pushBATCInterval, hp_lt.ne]
        rw [hcons_eq] at hpush
        exact ih w.2 (curReach + 1) (⟨curLo, (w.2 : WithTop ℝ), curReach⟩ :: acc)
          hrest_eq (by omega) (hmax.trans hjump.le)
          (fun _ => by simp only [Nat.add_sub_cancel]; rw [← hw_eq])
          (fun h => by omega)
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · dsimp only; omega
            · exact (hacc_lt p hp').trans (Nat.lt_succ_self _))
          hpush hmono_rem
      · simp only [hjump, ↓reduceIte]
        have hw_le : w.2 ≤ curLo := not_lt.mp hjump
        exact ih curLo (curReach + 1) acc hrest_eq (by omega) hmax
          (fun _ => by simp only [Nat.add_sub_cancel]; rw [← hw_eq]; exact hw_le)
          (fun h => by omega)
          (fun p hp => (hacc_lt p hp).trans (Nat.lt_succ_self _))
          hinv (fun u hu => hge_rem u (List.mem_cons_of_mem _ hu))
  unfold computeBATCStage1M
  simp only [ret_bind, listReverseM_ret]
  have ⟨hne, hinv⟩ := hgen ws T.maxY 0 [] (by simp) h0 le_rfl (fun h => by omega)
    (fun _ => ⟨rfl, rfl⟩) (fun _ h => (List.not_mem_nil h).elim) (T.revStageInv_empty 1)
    (fun w hw => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      exact ((T.isSubchainLowestVert_iff _ _ _ _).mp (hws_spec k hk)).1)
  exact T.revStageInv_to_valid hne hinv

/-! ### Pass 2 left-to-right negative-edge sweep (**Lemma 21**, `main.tex:1188-1214`) -/

/-- Advance a nonempty positive-envelope slice suffix `(cur, rest)` while the next knot `(h₁, f₁)`
still lies strictly below `negL`. Returns the active piece `(cur', rest')`. -/
noncomputable def advanceNegOnSliceM (negL : AffineLine) :
    (ℝ × AffineLine) → List (ℝ × AffineLine) → TimeM ℕ ((ℝ × AffineLine) × List (ℝ × AffineLine))
  | cur, [] => do
    ✓
    pure (cur, [])
  | cur, nxt :: rest => do
    ✓
    if nxt.2.eval nxt.1 < negL.eval nxt.1 then
      advanceNegOnSliceM negL nxt rest
    else
      pure (cur, nxt :: rest)

private lemma advanceNegOnSliceM_time (negL : AffineLine) (cur : ℝ × AffineLine)
    (rest : List (ℝ × AffineLine)) :
    (advanceNegOnSliceM negL cur rest).time + ⟪advanceNegOnSliceM negL cur rest⟫.2.length ≤
      rest.length + 1 := by
  induction rest generalizing cur with
  | nil =>
    simp only [advanceNegOnSliceM, time_bind, time_tick, time_pure, ret_bind, ret_pure,
      List.length_nil]
    omega
  | cons nxt r ih =>
    simp only [advanceNegOnSliceM, time_bind, time_tick, ret_bind, List.length_cons]
    split_ifs
    · have h := ih nxt
      omega
    · simp only [time_pure, ret_pure, List.length_cons]
      omega

/-- Exact specification of `advanceNegOnSliceM` on a suffix of a valid positive slice. -/
private lemma advanceNegOnSliceM_spec {s : ℕ} {lo : ℝ} {hi : WithTop ℝ}
    {slice : List (ℝ × AffineLine)} (hslice : T.ValidPosSlice s lo hi slice)
    {negL : AffineLine} (hneg_a : negL.a < 0)
    (k : ℕ) (hk : k < slice.length) (cur : ℝ × AffineLine) (rest : List (ℝ × AffineLine))
    (hdrop : slice.drop k = cur :: rest)
    (hCur : ℝ)
    (hCur_le_nxt : ∀ nxt r, rest = nxt :: r → hCur ≤ nxt.1)
    (hStrict : cur.2.eval (max hCur cur.1) < negL.eval (max hCur cur.1)) :
    let out := ⟪advanceNegOnSliceM negL cur rest⟫
    let hHit := lineInterX negL out.1.2
    ∃ k' : ℕ, k ≤ k' ∧ k' < slice.length ∧ slice.drop k' = out.1 :: out.2 ∧
      hCur < hHit ∧ out.1.1 < hHit ∧
      (∀ nxt' r', out.2 = nxt' :: r' → hHit ≤ nxt'.1) ∧
      (∀ h : ℝ, hCur ≤ h → (h : WithTop ℝ) < hi → h < hHit →
        T.posXUpper s h < (negL.eval h : WithTop ℝ)) ∧
      ((hHit : WithTop ℝ) < hi → T.posXUpper s hHit = (negL.eval hHit : WithTop ℝ)) := by
  have hne_s : slice ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hpos_all, _, hst, hev⟩ := ((T.validPosSlice_iff s lo hi slice).mp hslice).2 hne_s
  induction rest generalizing k cur with
  | nil =>
    simp only [advanceNegOnSliceM, ret_bind, ret_pure]
    have hcur_eq : cur = slice[k]'hk := by
      have h1 := List.cons_getElem_drop_succ (l := slice) (n := k) (h := hk)
      rw [hdrop] at h1; exact (List.cons.inj h1).1.symm
    have hcur_pos : 0 < cur.2.a := (hpos_all cur (hcur_eq ▸ List.getElem_mem hk)).1
    have hlt_a : negL.a < cur.2.a := hneg_a.trans hcur_pos
    have hmax_lt : max hCur cur.1 < lineInterX negL cur.2 :=
      (lineInterX_gt_iff hlt_a (max hCur cur.1)).mp hStrict
    have hlast_k : ¬ k + 1 < slice.length := by
      have := congrArg List.length hdrop
      simp only [List.length_drop, List.length_singleton] at this; omega
    refine ⟨k, le_rfl, hk, hdrop, (le_max_left _ _).trans_lt hmax_lt,
      (le_max_right _ _).trans_lt hmax_lt, fun _ _ h => (by cases h), ?_, ?_⟩
    · intro h hh1 hh2 hh3
      rcases le_or_gt cur.1 h with hge | hlt
      · have hev_h := hev k hk h (by rw [← hcur_eq]; exact hge) (by simp [hlast_k, hh2])
        rw [hev_h, ← hcur_eq, WithTop.coe_lt_coe]
        exact (lineInterX_gt_iff hlt_a h).mpr hh3
      · have hmax_eq : max hCur cur.1 = cur.1 := max_eq_right (hh1.trans_lt hlt).le
        have hcur_hi : (cur.1 : WithTop ℝ) < hi := (hpos_all cur (hcur_eq ▸ List.getElem_mem hk)).2
        have hev_c := hev k hk cur.1 (by rw [← hcur_eq]) (by simp [hlast_k, hcur_hi])
        rw [← hcur_eq] at hev_c
        have hmono_pos : T.posXUpper s h ≤ T.posXUpper s cur.1 := T.posXUpper_mono_h s hlt.le
        have hanti_neg : negL.eval cur.1 < negL.eval h := by
          rw [AffineLine.eval_eq, AffineLine.eval_eq]; nlinarith
        rw [hmax_eq] at hStrict
        exact hmono_pos.trans_lt (by rw [hev_c, WithTop.coe_lt_coe]; linarith)
    · intro hhit_hi
      have hev_hit := hev k hk (lineInterX negL cur.2)
        (by rw [← hcur_eq]; exact ((le_max_right _ _).trans_lt hmax_lt).le)
        (by simp [hlast_k, hhit_hi])
      rw [hev_hit, ← hcur_eq, ← eval_lineInterX hlt_a]
  | cons nxt r ih =>
    have hcur_eq : cur = slice[k]'hk := by
      have h1 := List.cons_getElem_drop_succ (l := slice) (n := k) (h := hk)
      rw [hdrop] at h1; exact (List.cons.inj h1).1.symm
    have hdrop1 : slice.drop (k + 1) = nxt :: r := by
      have h1 := List.cons_getElem_drop_succ (l := slice) (n := k) (h := hk)
      rw [hdrop] at h1; exact (List.cons.inj h1).2
    have hk1 : k + 1 < slice.length := by
      by_contra hge; rw [List.drop_eq_nil_of_le (not_lt.mp hge)] at hdrop1; cases hdrop1
    have hnxt_eq : nxt = slice[k + 1]'hk1 := by
      have h1 := List.cons_getElem_drop_succ (l := slice) (n := k + 1) (h := hk1)
      rw [hdrop1] at h1; exact (List.cons.inj h1).1.symm
    have ⟨hknot_lt, hknot_ev⟩ := hst k hk1
    rw [← hcur_eq, ← hnxt_eq] at hknot_lt hknot_ev
    simp only [advanceNegOnSliceM, ret_bind]
    by_cases hpop : nxt.2.eval nxt.1 < negL.eval nxt.1
    · simp only [hpop, ↓reduceIte]
      have hCur_le_nxt1 : hCur ≤ nxt.1 := hCur_le_nxt nxt r rfl
      have hmax_nxt : max hCur nxt.1 = nxt.1 := max_eq_right hCur_le_nxt1
      have hnext_le : ∀ nxt2 r2, r = nxt2 :: r2 → hCur ≤ nxt2.1 := by
        intro nxt2 r2 hr_eq
        have hdrop2 : slice.drop (k + 2) = nxt2 :: r2 := by
          have h1 := List.cons_getElem_drop_succ (l := slice) (n := k + 1) (h := hk1)
          rw [hdrop1, hr_eq] at h1; exact (List.cons.inj h1).2
        have hk2 : k + 2 < slice.length := by
          by_contra hge; rw [List.drop_eq_nil_of_le (not_lt.mp hge)] at hdrop2; cases hdrop2
        have hnxt2_eq : nxt2 = slice[k + 2]'hk2 := by
          have h1 := List.cons_getElem_drop_succ (l := slice) (n := k + 2) (h := hk2)
          rw [hdrop2] at h1; exact (List.cons.inj h1).1.symm
        have h12 := (hst (k + 1) hk2).1
        rw [← hnxt_eq, ← hnxt2_eq] at h12
        exact hCur_le_nxt1.trans h12.le
      obtain ⟨k', hk'ge, hk'lt, hk'drop, h1, h2, h3, h4, h5⟩ :=
        ih (k + 1) hk1 nxt hdrop1 hnext_le (by rw [hmax_nxt]; exact hpop)
      exact ⟨k', by omega, hk'lt, hk'drop, h1, h2, h3, h4, h5⟩
    · simp only [hpop, ↓reduceIte, ret_pure]
      have hcur_pos : 0 < cur.2.a := (hpos_all cur (hcur_eq ▸ List.getElem_mem hk)).1
      have hlt_a : negL.a < cur.2.a := hneg_a.trans hcur_pos
      have hmax_lt : max hCur cur.1 < lineInterX negL cur.2 :=
        (lineInterX_gt_iff hlt_a (max hCur cur.1)).mp hStrict
      have hhit_le_nxt : lineInterX negL cur.2 ≤ nxt.1 := by
        rw [← lineInterX_le_iff hlt_a nxt.1, hknot_ev]
        exact not_lt.mp hpop
      refine ⟨k, le_rfl, hk, hdrop, (le_max_left _ _).trans_lt hmax_lt,
        (le_max_right _ _).trans_lt hmax_lt,
        fun nxt' _ heq => by injection heq with h1 _; rw [← h1]; exact hhit_le_nxt, ?_, ?_⟩
      · intro h hh1 _ hh3
        rcases le_or_gt cur.1 h with hge | hlt
        · have hev_h := hev k hk h (by rw [← hcur_eq]; exact hge)
            (by simp only [hk1, ↓reduceDIte, ← hnxt_eq]; exact hh3.le.trans hhit_le_nxt)
          rw [hev_h, ← hcur_eq, WithTop.coe_lt_coe]
          exact (lineInterX_gt_iff hlt_a h).mpr hh3
        · have hmax_eq : max hCur cur.1 = cur.1 := max_eq_right (hh1.trans_lt hlt).le
          have hev_c := hev k hk cur.1 (by rw [← hcur_eq])
            (by simp [hk1, ← hnxt_eq, hknot_lt.le])
          rw [← hcur_eq] at hev_c
          have hmono_pos : T.posXUpper s h ≤ T.posXUpper s cur.1 := T.posXUpper_mono_h s hlt.le
          have hanti_neg : negL.eval cur.1 < negL.eval h := by
            rw [AffineLine.eval_eq, AffineLine.eval_eq]; nlinarith
          rw [hmax_eq] at hStrict
          exact hmono_pos.trans_lt (by rw [hev_c, WithTop.coe_lt_coe]; linarith)
      · intro _
        have hev_hit := hev k hk (lineInterX negL cur.2)
          (by rw [← hcur_eq]; exact ((le_max_right _ _).trans_lt hmax_lt).le)
          (by simp [hk1, ← hnxt_eq, hhit_le_nxt])
        rw [hev_hit, ← hcur_eq, ← eval_lineInterX hlt_a]

/-- Sweep terrain edges from `ℓ` across a single stage-`i` interval `[lo, hi)` starting at `hCur`
with active positive-envelope slice suffix `cur :: rest`. -/
noncomputable def sweepIntervalAuxM (hi : WithTop ℝ) (ℓ : ℕ) (hCur : ℝ)
    (cur : ℝ × AffineLine) (rest : List (ℝ × AffineLine))
    (acc : List BATCInterval) : TimeM ℕ (ℕ × List BATCInterval) :=
  if hlt : ℓ < T.numEdges then do
    ✓
    let e : Fin T.numEdges := ⟨ℓ, hlt⟩
    if T.edgeSlope e < 0 then
      let negL := T.negEdgeInvLine e
      if negL.eval hCur ≤ cur.2.eval hCur then
        sweepIntervalAuxM hi (ℓ + 1) hCur cur rest acc
      else do
        let (cur', rest') ← advanceNegOnSliceM negL cur rest
        let hHit := lineInterX negL cur'.2
        if (hHit : WithTop ℝ) < hi then
          sweepIntervalAuxM hi (ℓ + 1) hHit cur' rest'
            (pushBATCInterval ⟨hCur, (hHit : WithTop ℝ), ℓ⟩ acc)
        else
          pure (ℓ, pushBATCInterval ⟨hCur, hi, ℓ⟩ acc)
    else
      sweepIntervalAuxM hi (ℓ + 1) hCur cur rest acc
  else do
    ✓
    pure (T.n - 1, pushBATCInterval ⟨hCur, hi, T.n - 1⟩ acc)
termination_by T.numEdges - ℓ

private lemma sweepIntervalAuxM_time_len (hi : WithTop ℝ) (ℓ : ℕ) (hCur : ℝ)
    (cur : ℝ × AffineLine) (rest : List (ℝ × AffineLine)) (acc : List BATCInterval) :
    let res := ⟪T.sweepIntervalAuxM hi ℓ hCur cur rest acc⟫
    (T.sweepIntervalAuxM hi ℓ hCur cur rest acc).time + 2 * (T.numEdges - res.1) ≤
      2 * (T.numEdges - ℓ) + rest.length + 2 ∧
    res.2.length + (T.numEdges - res.1) ≤ acc.length + (T.numEdges - ℓ) + 1 := by
  induction hrem : T.numEdges - ℓ generalizing ℓ hCur cur rest acc with
  | zero =>
    rw [sweepIntervalAuxM]
    simp only [show ¬ ℓ < T.numEdges by omega, ↓reduceDIte, time_bind, time_tick, time_pure,
      ret_bind, ret_pure]
    have hp := pushBATCInterval_length_le ⟨hCur, hi, T.n - 1⟩ acc
    have hnum : T.numEdges = T.n - 1 := rfl
    omega
  | succ r ih =>
    have hlt : ℓ < T.numEdges := by omega
    rw [sweepIntervalAuxM]
    simp only [hlt, ↓reduceDIte, time_bind, time_tick, ret_bind]
    set e : Fin T.numEdges := ⟨ℓ, hlt⟩
    by_cases hneg : T.edgeSlope e < 0
    · simp only [hneg, ↓reduceIte]
      by_cases hle : (T.negEdgeInvLine e).eval hCur ≤ cur.2.eval hCur
      · simp only [hle, ↓reduceIte]
        have ⟨ht, hl⟩ := ih (ℓ + 1) hCur cur rest acc (by omega)
        omega
      · simp only [hle, ↓reduceIte, time_bind, ret_bind]
        have hadv := advanceNegOnSliceM_time (T.negEdgeInvLine e) cur rest
        set adv := ⟪advanceNegOnSliceM (T.negEdgeInvLine e) cur rest⟫
        by_cases hhit : (lineInterX (T.negEdgeInvLine e) adv.1.2 : WithTop ℝ) < hi
        · simp only [hhit, ↓reduceIte]
          have ⟨ht, hl⟩ := ih (ℓ + 1) (lineInterX (T.negEdgeInvLine e) adv.1.2) adv.1 adv.2
            (pushBATCInterval ⟨hCur, (lineInterX (T.negEdgeInvLine e) adv.1.2 : WithTop ℝ), ℓ⟩
              acc) (by omega)
          have hp := pushBATCInterval_length_le
            ⟨hCur, (lineInterX (T.negEdgeInvLine e) adv.1.2 : WithTop ℝ), ℓ⟩ acc
          omega
        · simp only [hhit, ↓reduceIte, time_pure, ret_pure]
          have hp := pushBATCInterval_length_le ⟨hCur, hi, ℓ⟩ acc
          omega
    · simp only [hneg, ↓reduceIte]
      have ⟨ht, hl⟩ := ih (ℓ + 1) hCur cur rest acc (by omega)
      omega

/-- Exact specification of `sweepIntervalAuxM` on a stage-`i` interval `seg` with slice `slice`. -/
private lemma sweepIntervalAuxM_spec {i s : ℕ} (hs_lt : s < T.n) {lo : ℝ} {hi : WithTop ℝ}
    (hlo_max : T.maxY ≤ lo) {slice : List (ℝ × AffineLine)}
    (hslice : T.ValidPosSlice s lo hi slice)
    (hstage_i : ∀ h : ℝ, lo ≤ h → (h : WithTop ℝ) < hi → (T.batcGreedyReach i h).val = s)
    (ℓ : ℕ) (hℓ_ge : s ≤ ℓ) (hℓ_le : ℓ < T.n)
    (hCur : ℝ) (hlo_Cur : lo ≤ hCur) (hCur_hi : (hCur : WithTop ℝ) < hi)
    (hℓ_reach : ℓ ≤ (T.batcMaxReach ⟨s, hs_lt⟩ hCur).val)
    (k : ℕ) (hk : k < slice.length) (cur : ℝ × AffineLine) (rest : List (ℝ × AffineLine))
    (hdrop : slice.drop k = cur :: rest)
    (hcur_le_h : cur.1 ≤ hCur)
    (hh_le_nxt : ∀ nxt r, rest = nxt :: r → hCur ≤ nxt.1)
    (acc : List BATCInterval)
    (hinv : T.RevStageInv (i + 1) (hCur : WithTop ℝ) acc) :
    let res := ⟪T.sweepIntervalAuxM hi ℓ hCur cur rest acc⟫
    res.2 ≠ [] ∧ T.RevStageInv (i + 1) hi res.2 ∧
    res.1 < T.n ∧
    ∃ hW : ℝ, lo ≤ hW ∧ (hW : WithTop ℝ) < hi ∧ res.1 ≤ (T.batcMaxReach ⟨s, hs_lt⟩ hW).val := by
  have hne_s : slice ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨_, _, _, hev⟩ := ((T.validPosSlice_iff s lo hi slice).mp hslice).2 hne_s
  have hcur_eval : ∀ {k₀ : ℕ} (hk₀ : k₀ < slice.length) {c : ℝ × AffineLine}
      {r₀ : List (ℝ × AffineLine)}, slice.drop k₀ = c :: r₀ →
      ∀ {h : ℝ}, c.1 ≤ h → (h : WithTop ℝ) < hi → (∀ nxt r', r₀ = nxt :: r' → h ≤ nxt.1) →
      T.posXUpper s h = (c.2.eval h : WithTop ℝ) := by
    intro k₀ hk₀ c r₀ hd₀ h hc1 hc2 hc3
    have hc_eq : c = slice[k₀]'hk₀ := by
      have h1 := List.cons_getElem_drop_succ (l := slice) (n := k₀) (h := hk₀)
      rw [hd₀] at h1; exact (List.cons.inj h1).1.symm
    have hcond : if hnext : k₀ + 1 < slice.length then h ≤ slice[k₀ + 1].1 else
        (h : WithTop ℝ) < hi := by
      split_ifs with hnext
      · have h1 := List.cons_getElem_drop_succ (l := slice) (n := k₀) (h := hk₀)
        rw [hd₀] at h1
        have h2 := List.cons_getElem_drop_succ (l := slice) (n := k₀ + 1) (h := hnext)
        rw [(List.cons.inj h1).2] at h2
        exact hc3 slice[k₀ + 1] (slice.drop (k₀ + 2)) h2.symm
      · exact hc2
    simpa [← hc_eq] using hev k₀ hk₀ h (hc_eq ▸ hc1) hcond
  have hneg_all_ok : ∀ {ℓ₀ : ℕ} (hℓ₀_ge : s ≤ ℓ₀) (hℓ₀ : ℓ₀ < T.n) {h : ℝ}, T.maxY ≤ h →
      ℓ₀ ≤ (T.batcMaxReach ⟨s, hs_lt⟩ h).val →
      ∀ e : Fin T.numEdges, s ≤ e.val → e.val < ℓ₀ → T.edgeSlope e < 0 →
        ((T.negEdgeInvLine e).eval h : WithTop ℝ) ≤ T.posXUpper s h := by
    intro ℓ₀ hℓ₀_ge hℓ₀ h hh hle_r
    have ⟨_, ⟨x, hx⟩, _⟩ := T.batcMaxReach_spec ⟨s, hs_lt⟩ h
    have hfeas : ∃ x : ℝ, (x, h) ∈ T.subchainRegion s ℓ₀ :=
      ⟨x, T.subchainRegion_mono le_rfl hle_r hx⟩
    exact (T.exists_mem_subchainRegion_iff_neg_le_posXUpper hs_lt hℓ₀
      hℓ₀_ge hh).mp hfeas
  have hreach_step : ∀ {ℓ₀ : ℕ} (hℓ₀_ge : s ≤ ℓ₀) (hℓ₀_lt : ℓ₀ < T.numEdges) {h : ℝ},
      T.maxY ≤ h → ℓ₀ ≤ (T.batcMaxReach ⟨s, hs_lt⟩ h).val →
      (T.edgeSlope ⟨ℓ₀, hℓ₀_lt⟩ < 0 →
        ((T.negEdgeInvLine ⟨ℓ₀, hℓ₀_lt⟩).eval h : WithTop ℝ) ≤ T.posXUpper s h) →
      ℓ₀ + 1 ≤ (T.batcMaxReach ⟨s, hs_lt⟩ h).val := by
    intro ℓ₀ hℓ₀_ge hℓ₀_lt h hh hle_r hnew
    have hℓ1_n : ℓ₀ + 1 < T.n := by change ℓ₀ < T.n - 1 at hℓ₀_lt; omega
    have hall : ∀ e : Fin T.numEdges, s ≤ e.val → e.val < ℓ₀ + 1 → T.edgeSlope e < 0 →
        ((T.negEdgeInvLine e).eval h : WithTop ℝ) ≤ T.posXUpper s h := by
      intro e he1 he2 heneg
      rcases (Nat.lt_succ_iff.mp he2).eq_or_lt with heq | hlt_e
      · have : e = ⟨ℓ₀, hℓ₀_lt⟩ := Fin.ext heq
        subst this; exact hnew heneg
      · exact hneg_all_ok hℓ₀_ge (by omega) hh hle_r e he1 hlt_e heneg
    have hfeas := (T.exists_mem_subchainRegion_iff_neg_le_posXUpper hs_lt hℓ1_n
      (by omega) hh).mpr hall
    exact (T.batcMaxReach_spec ⟨s, hs_lt⟩ h).2.2 ⟨ℓ₀ + 1, hℓ1_n⟩ (by change s ≤ ℓ₀ + 1; omega) hfeas
  have hreach_exact_of_block : ∀ {ℓ₀ : ℕ} (hℓ₀_ge : s ≤ ℓ₀) (hℓ₀_lt : ℓ₀ < T.numEdges) {h : ℝ},
      lo ≤ h → (h : WithTop ℝ) < hi →
      ℓ₀ ≤ (T.batcMaxReach ⟨s, hs_lt⟩ h).val →
      T.edgeSlope ⟨ℓ₀, hℓ₀_lt⟩ < 0 →
      T.posXUpper s h < ((T.negEdgeInvLine ⟨ℓ₀, hℓ₀_lt⟩).eval h : WithTop ℝ) →
      (T.batcGreedyReach (i + 1) h).val = ℓ₀ := by
    intro ℓ₀ hℓ₀_ge hℓ₀_lt h hh1 hh2 hle_r hneg hlt_pos
    rw [T.batcGreedyReach_succ]
    have hsi : T.batcGreedyReach i h = ⟨s, hs_lt⟩ := Fin.ext (hstage_i h hh1 hh2)
    rw [hsi]
    by_contra hne_r
    have hgt_r : ℓ₀ + 1 ≤ (T.batcMaxReach ⟨s, hs_lt⟩ h).val := by omega
    have hle_neg := hneg_all_ok (T.batcMaxReach_spec ⟨s, hs_lt⟩ h).1
      (T.batcMaxReach ⟨s, hs_lt⟩ h).isLt (hlo_max.trans hh1) le_rfl
      ⟨ℓ₀, hℓ₀_lt⟩ hℓ₀_ge hgt_r hneg
    exact not_lt_of_ge hle_neg hlt_pos
  induction hrem : T.numEdges - ℓ generalizing ℓ hCur k cur rest acc with
  | zero =>
    have hℓ_eq : ℓ = T.n - 1 := by change T.n - 1 - ℓ = 0 at hrem; omega
    rw [sweepIntervalAuxM]
    simp only [show ¬ ℓ < T.numEdges by omega, ↓reduceDIte, ret_bind, ret_pure]
    have hex_end : ∀ h : ℝ, hCur ≤ h → (h : WithTop ℝ) < hi →
        (T.batcGreedyReach (i + 1) h).val = T.n - 1 := by
      intro h hh1 hh2
      rw [T.batcGreedyReach_succ, show T.batcGreedyReach i h = ⟨s, hs_lt⟩ from
        Fin.ext (hstage_i h (hlo_Cur.trans hh1) hh2)]
      have hmono := T.batcMaxReach_mono (i₁ := ⟨s, hs_lt⟩) (i₂ := ⟨s, hs_lt⟩) le_rfl hh1
      change (T.batcMaxReach ⟨s, hs_lt⟩ hCur).val ≤ (T.batcMaxReach ⟨s, hs_lt⟩ h).val at hmono
      have hlt_n := (T.batcMaxReach ⟨s, hs_lt⟩ h).isLt
      omega
    have hpush := T.revStageInv_push hinv hCur_hi (by have := T.hn; omega) hex_end
    refine ⟨by cases acc <;> simp [pushBATCInterval]; split_ifs <;> simp, hpush,
      by have := T.hn; omega, hCur, hlo_Cur, hCur_hi, by omega⟩
  | succ r_ind ih =>
    have hlt_e : ℓ < T.numEdges := by omega
    rw [sweepIntervalAuxM]
    simp only [hlt_e, ↓reduceDIte, ret_bind]
    set e : Fin T.numEdges := ⟨ℓ, hlt_e⟩
    have hℓ1_n : ℓ + 1 < T.n := by change ℓ < T.n - 1 at hlt_e; omega
    by_cases hneg : T.edgeSlope e < 0
    · simp only [hneg, ↓reduceIte]
      set negL := T.negEdgeInvLine e
      by_cases hle : negL.eval hCur ≤ cur.2.eval hCur
      · simp only [hle, ↓reduceIte]
        have hpos_eq := hcur_eval hk hdrop hcur_le_h hCur_hi hh_le_nxt
        have hreach' := hreach_step hℓ_ge hlt_e (hlo_max.trans hlo_Cur) hℓ_reach
          (fun _ => by rw [hpos_eq, WithTop.coe_le_coe]; exact hle)
        exact ih (ℓ + 1) (by omega) hℓ1_n hCur hlo_Cur hCur_hi hreach' k hk cur rest hdrop
          hcur_le_h hh_le_nxt acc hinv (by omega)
      · simp only [hle, ↓reduceIte, ret_bind]
        have hneg_a : negL.a < 0 := by
          rw [T.negEdgeInvLine_a]; exact inv_lt_zero.mpr hneg
        have hmax_eq : max hCur cur.1 = hCur := max_eq_left hcur_le_h
        obtain ⟨k', _, hk'lt, hk'drop, hhCur_lt, hcur'_lt, hhit_le_nxt, hblock, hhit_eq⟩ :=
          T.advanceNegOnSliceM_spec hslice hneg_a k hk cur rest hdrop hCur hh_le_nxt
            (by rw [hmax_eq]; exact not_le.mp hle)
        set adv := ⟪advanceNegOnSliceM negL cur rest⟫
        set hHit := lineInterX negL adv.1.2
        by_cases hhit_hi : (hHit : WithTop ℝ) < hi
        · simp only [hhit_hi, ↓reduceIte]
          have hex_seg : ∀ h : ℝ, hCur ≤ h → (h : WithTop ℝ) < (hHit : WithTop ℝ) →
              (T.batcGreedyReach (i + 1) h).val = ℓ := by
            intro h hh1 hh2
            have hh_hi : (h : WithTop ℝ) < hi := hh2.trans hhit_hi
            have hmono := T.batcMaxReach_mono (i₁ := ⟨s, hs_lt⟩) (i₂ := ⟨s, hs_lt⟩) le_rfl hh1
            change (T.batcMaxReach ⟨s, hs_lt⟩ hCur).val ≤ (T.batcMaxReach ⟨s, hs_lt⟩ h).val at hmono
            exact hreach_exact_of_block hℓ_ge hlt_e (hlo_Cur.trans hh1) hh_hi
              (hℓ_reach.trans hmono) hneg (hblock h hh1 hh_hi (WithTop.coe_lt_coe.mp hh2))
          have hpush := T.revStageInv_push hinv (WithTop.coe_lt_coe.mpr hhCur_lt) hℓ_le hex_seg
          have hreach_hit : ℓ + 1 ≤ (T.batcMaxReach ⟨s, hs_lt⟩ hHit).val := by
            have hmono := T.batcMaxReach_mono (i₁ := ⟨s, hs_lt⟩) (i₂ := ⟨s, hs_lt⟩)
              le_rfl hhCur_lt.le
            change (T.batcMaxReach ⟨s, hs_lt⟩ hCur).val ≤
              (T.batcMaxReach ⟨s, hs_lt⟩ hHit).val at hmono
            exact hreach_step hℓ_ge hlt_e (hlo_max.trans (hlo_Cur.trans hhCur_lt.le))
              (hℓ_reach.trans hmono) (fun _ => by rw [hhit_eq hhit_hi])
          exact ih (ℓ + 1) (by omega) hℓ1_n hHit (hlo_Cur.trans hhCur_lt.le) hhit_hi hreach_hit
            k' hk'lt adv.1 adv.2 hk'drop hcur'_lt.le hhit_le_nxt
            (pushBATCInterval ⟨hCur, (hHit : WithTop ℝ), ℓ⟩ acc) hpush (by omega)
        · simp only [hhit_hi, ↓reduceIte, ret_pure]
          have hhi_le_hit : hi ≤ (hHit : WithTop ℝ) := not_lt.mp hhit_hi
          have hex_seg : ∀ h : ℝ, hCur ≤ h → (h : WithTop ℝ) < hi →
              (T.batcGreedyReach (i + 1) h).val = ℓ := by
            intro h hh1 hh2
            have hmono := T.batcMaxReach_mono (i₁ := ⟨s, hs_lt⟩) (i₂ := ⟨s, hs_lt⟩) le_rfl hh1
            change (T.batcMaxReach ⟨s, hs_lt⟩ hCur).val ≤ (T.batcMaxReach ⟨s, hs_lt⟩ h).val at hmono
            exact hreach_exact_of_block hℓ_ge hlt_e (hlo_Cur.trans hh1) hh2
              (hℓ_reach.trans hmono) hneg
              (hblock h hh1 hh2 (WithTop.coe_lt_coe.mp (hh2.trans_le hhi_le_hit)))
          have hpush := T.revStageInv_push hinv hCur_hi hℓ_le hex_seg
          refine ⟨by cases acc <;> simp [pushBATCInterval]; split_ifs <;> simp, hpush, hℓ_le,
            hCur, hlo_Cur, hCur_hi, hℓ_reach⟩
    · simp only [hneg, ↓reduceIte]
      have hreach' := hreach_step hℓ_ge hlt_e (hlo_max.trans hlo_Cur) hℓ_reach
        (fun h => (hneg h).elim)
      exact ih (ℓ + 1) (by omega) hℓ1_n hCur hlo_Cur hCur_hi hreach' k hk cur rest hdrop
        hcur_le_h hh_le_nxt acc hinv (by omega)

/-- Outer Pass 2 loop sweeping all `(seg, slice)` pairs from left to right with a single
monotone edge pointer `ℓ`. -/
noncomputable def sweepAllIntervalsM (ℓ : ℕ) (acc : List BATCInterval) :
    List (BATCInterval × List (ℝ × AffineLine)) → TimeM ℕ (List BATCInterval)
  | [] => pure acc
  | (seg, slice) :: rest => do
    ✓
    let ℓ0 := max ℓ seg.reach
    match slice with
    | [] =>
      sweepAllIntervalsM (T.n - 1) (pushBATCInterval ⟨seg.lo, seg.hi, T.n - 1⟩ acc) rest
    | cur :: tail => do
      let (ℓ', acc') ← T.sweepIntervalAuxM seg.hi ℓ0 seg.lo cur tail acc
      sweepAllIntervalsM ℓ' acc' rest

private lemma sweepAllIntervalsM_time_len (ℓ : ℕ) (acc : List BATCInterval)
    (pairs : List (BATCInterval × List (ℝ × AffineLine))) :
    (T.sweepAllIntervalsM ℓ acc pairs).time ≤
      2 * (T.numEdges - ℓ) + totalSliceLen pairs + 3 * pairs.length ∧
    ⟪T.sweepAllIntervalsM ℓ acc pairs⟫.length ≤
      acc.length + (T.numEdges - ℓ) + pairs.length := by
  induction pairs generalizing ℓ acc with
  | nil =>
    simp only [sweepAllIntervalsM, time_pure, ret_pure, List.length_nil]
    omega
  | cons pr rest ih =>
    obtain ⟨seg, slice⟩ := pr
    simp only [sweepAllIntervalsM, time_bind, time_tick, ret_bind, List.length_cons]
    rw [totalSliceLen_cons]
    cases slice with
    | nil =>
      have ⟨ht, hl⟩ := ih (T.n - 1) (pushBATCInterval ⟨seg.lo, seg.hi, T.n - 1⟩ acc)
      have hp := pushBATCInterval_length_le ⟨seg.lo, seg.hi, T.n - 1⟩ acc
      have hnum : T.numEdges = T.n - 1 := rfl
      simp only [List.length_nil]
      omega
    | cons cur tail =>
      simp only [time_bind, ret_bind, List.length_cons]
      have ⟨ht1, hl1⟩ := T.sweepIntervalAuxM_time_len seg.hi (max ℓ seg.reach) seg.lo cur tail acc
      set res := ⟪T.sweepIntervalAuxM seg.hi (max ℓ seg.reach) seg.lo cur tail acc⟫
      have ⟨ht2, hl2⟩ := ih res.1 res.2
      have hmax_le : T.numEdges - max ℓ seg.reach ≤ T.numEdges - ℓ := by omega
      omega

/-- **Lemma 21** (`lem:BATC.computing_indices_recursively`, `main.tex:1188-1214`):
given the stage-`i` altitude partition `segs`, computes the stage-`i + 1` altitude partition in
$O(n)$ time via Pass 1 (`buildPosSlicesM`) and Pass 2 (`sweepAllIntervalsM`). -/
noncomputable def computeBATCNextIntervalsM (segs : List BATCInterval) :
    TimeM ℕ (List BATCInterval) := do
  let pairs ← T.buildPosSlicesM segs
  let rev ← T.sweepAllIntervalsM 0 [] pairs
  listReverseM rev

/-- Running time of `computeBATCNextIntervalsM` (**Lemma 21**, `main.tex:1196`):
for any valid stage-`i` partition `segs`, takes at most `58 * T.n` ticks ($O(n)$). -/
theorem computeBATCNextIntervalsM_time {i : ℕ} {segs : List BATCInterval}
    (hval : T.ValidBATCStage i segs) :
    (T.computeBATCNextIntervalsM segs).time ≤ 58 * T.n := by
  unfold computeBATCNextIntervalsM
  simp only [time_bind, listReverseM_time]
  have h1 := T.buildPosSlicesM_time_size segs
  have hplen := T.buildPosSlicesM_length segs
  have hslen := T.validBATCStage_length_le hval
  set pairs := ⟪T.buildPosSlicesM segs⟫
  have ⟨h2, hlen2⟩ := T.sweepAllIntervalsM_time_len 0 [] pairs
  simp only [List.length_nil, zero_add] at hlen2
  have hnum : T.numEdges ≤ T.n := by change T.n - 1 ≤ T.n; omega
  omega

/-- Exact specification of `computeBATCNextIntervalsM` (**Lemma 21**, `main.tex:1188-1214`):
if `segs` is a valid stage-`i` altitude partition, `computeBATCNextIntervalsM segs` returns a valid
stage-`i + 1` altitude partition. -/
theorem computeBATCNextIntervalsM_spec {i : ℕ} {segs : List BATCInterval}
    (hval : T.ValidBATCStage i segs) :
    T.ValidBATCStage (i + 1) ⟪T.computeBATCNextIntervalsM segs⟫ := by
  obtain ⟨hne, h0, hlast, habut, hbounds, hpw, hexact⟩ := (T.validBATCStage_iff i segs).mp hval
  have hlo_ge := T.validBATCStage_lo_ge_maxY hval
  have ⟨hmap, hslices⟩ := T.buildPosSlicesM_spec hval
  set pairs := ⟪T.buildPosSlicesM segs⟫
  have hgen : ∀ (rem : List (BATCInterval × List (ℝ × AffineLine))) (t : ℕ)
      (hrem : rem.map Prod.fst = segs.drop t) (ht_lt : t < segs.length)
      (ℓ : ℕ) (acc : List BATCInterval),
      (∀ p ∈ rem, T.ValidPosSlice p.1.reach p.1.lo p.1.hi p.2) →
      ℓ ≤ (T.batcMaxReach ⟨(segs[t]'ht_lt).reach,
        (hbounds _ (List.getElem_mem ht_lt)).2⟩ (segs[t]'ht_lt).lo).val →
      T.RevStageInv (i + 1) ((segs[t]'ht_lt).lo : WithTop ℝ) acc →
      let out := ⟪T.sweepAllIntervalsM ℓ acc rem⟫
      out ≠ [] ∧ T.RevStageInv (i + 1) ⊤ out := by
    intro rem
    induction rem with
    | nil =>
      intro t hrem ht_lt _ _ _ _ _
      have := congrArg List.length hrem
      simp only [List.map_nil, List.length_nil, List.length_drop] at this
      omega
    | cons pr rest ih =>
      intro t hrem ht_lt ℓ acc hrem_sl hℓ_le hinv
      obtain ⟨seg, slice⟩ := pr
      have hseg_eq : seg = segs[t]'ht_lt := by
        have h1 := List.cons_getElem_drop_succ (l := segs) (n := t) (h := ht_lt)
        simp only [List.map_cons] at hrem
        rw [← hrem] at h1; exact (List.cons.inj h1).1.symm
      have hrest_map : rest.map Prod.fst = segs.drop (t + 1) := by
        have h1 := List.cons_getElem_drop_succ (l := segs) (n := t) (h := ht_lt)
        simp only [List.map_cons] at hrem
        rw [← hrem] at h1; exact (List.cons.inj h1).2.symm
      have hseg_mem : seg ∈ segs := hseg_eq ▸ List.getElem_mem ht_lt
      have ⟨hseg_lohi, hseg_rn⟩ := hbounds seg hseg_mem
      have hseg_max : T.maxY ≤ seg.lo := hseg_eq ▸ (hlo_ge t ht_lt).1
      have hsl : T.ValidPosSlice seg.reach seg.lo seg.hi slice := hrem_sl (seg, slice)
        List.mem_cons_self
      have hℓ_le' : ℓ ≤ (T.batcMaxReach ⟨seg.reach, hseg_rn⟩ seg.lo).val := by
        simpa [hseg_eq] using hℓ_le
      have hinv' : T.RevStageInv (i + 1) (seg.lo : WithTop ℝ) acc := by
        simpa [hseg_eq] using hinv
      have hℓ0_le : max ℓ seg.reach ≤ (T.batcMaxReach ⟨seg.reach, hseg_rn⟩ seg.lo).val :=
        max_le hℓ_le' (T.batcMaxReach_spec ⟨seg.reach, hseg_rn⟩ seg.lo).1
      have hℓ0_n : max ℓ seg.reach < T.n :=
        lt_of_le_of_lt hℓ0_le (T.batcMaxReach ⟨seg.reach, hseg_rn⟩ seg.lo).isLt
      simp only [sweepAllIntervalsM, ret_bind]
      have hstep : ∃ ℓ' acc',
          ⟪match slice with
            | [] =>
              T.sweepAllIntervalsM (T.n - 1) (pushBATCInterval ⟨seg.lo, seg.hi, T.n - 1⟩ acc) rest
            | cur :: tail => do
              let (ℓ', acc') ← T.sweepIntervalAuxM seg.hi (max ℓ seg.reach) seg.lo cur tail acc
              T.sweepAllIntervalsM ℓ' acc' rest⟫ =
            ⟪T.sweepAllIntervalsM ℓ' acc' rest⟫ ∧
          acc' ≠ [] ∧ T.RevStageInv (i + 1) seg.hi acc' ∧
          ∃ hW : ℝ, seg.lo ≤ hW ∧ (hW : WithTop ℝ) < seg.hi ∧
            ℓ' ≤ (T.batcMaxReach ⟨seg.reach, hseg_rn⟩ hW).val := by
        cases hslice_eq : slice with
        | nil =>
          have htop_all := ((T.validPosSlice_iff _ _ _ _).mp (hslice_eq ▸ hsl)).1 rfl
          have hex_top : ∀ h : ℝ, seg.lo ≤ h → (h : WithTop ℝ) < seg.hi →
              (T.batcGreedyReach (i + 1) h).val = T.n - 1 := by
            intro h hh1 hh2
            rw [T.batcGreedyReach_succ, show T.batcGreedyReach i h = ⟨seg.reach, hseg_rn⟩ from
              Fin.ext (hexact seg hseg_mem h hh1 hh2)]
            have hfeas := (T.exists_mem_subchainRegion_iff_neg_le_posXUpper (j := T.n - 1) hseg_rn
              (by have := T.hn; omega) (by omega) (hseg_max.trans hh1)).mpr
              (fun e _ _ _ => by rw [htop_all h hh1 hh2]; exact le_top)
            have hge := (T.batcMaxReach_spec ⟨seg.reach, hseg_rn⟩ h).2.2
              ⟨T.n - 1, by have := T.hn; omega⟩ (by change seg.reach ≤ T.n - 1; omega) hfeas
            have hlt_n := (T.batcMaxReach ⟨seg.reach, hseg_rn⟩ h).isLt
            change T.n - 1 ≤ (T.batcMaxReach ⟨seg.reach, hseg_rn⟩ h).val at hge
            omega
          have hpush := T.revStageInv_push hinv' hseg_lohi (by have := T.hn; omega) hex_top
          refine ⟨T.n - 1, pushBATCInterval ⟨seg.lo, seg.hi, T.n - 1⟩ acc, rfl,
            by cases acc <;> simp [pushBATCInterval]; split_ifs <;> simp, hpush,
            seg.lo, le_rfl, hseg_lohi, ?_⟩
          have h1 := hex_top seg.lo le_rfl hseg_lohi
          rw [T.batcGreedyReach_succ, show T.batcGreedyReach i seg.lo = ⟨seg.reach, hseg_rn⟩ from
            Fin.ext (hexact seg hseg_mem seg.lo le_rfl hseg_lohi)] at h1
          omega
        | cons cur tail =>
          have hsl' : T.ValidPosSlice seg.reach seg.lo seg.hi (cur :: tail) := hslice_eq ▸ hsl
          have hcur0_lo : cur.1 = seg.lo :=
            (((T.validPosSlice_iff _ _ _ _).mp hsl').2 (List.cons_ne_nil _ _)).2.1 cur tail rfl
          have hh_nxt : ∀ nxt r, tail = nxt :: r → seg.lo ≤ nxt.1 := by
            intro nxt r htail
            have hst0 := (((T.validPosSlice_iff _ _ _ _).mp hsl').2 (List.cons_ne_nil _ _)).2.2.1
              0 (by simp [htail])
            simp only [htail, List.getElem_cons_zero, List.getElem_cons_succ, hcur0_lo] at hst0
            exact hst0.1.le
          have ⟨hne_a, hinv_a, _, hW, hW1, hW2, hW3⟩ :=
            T.sweepIntervalAuxM_spec hseg_rn hseg_max hsl' (hexact seg hseg_mem)
              (max ℓ seg.reach) (le_max_right _ _) hℓ0_n seg.lo le_rfl hseg_lohi hℓ0_le
              0 (by simp) cur tail (by simp) hcur0_lo.le hh_nxt acc hinv'
          set res := ⟪T.sweepIntervalAuxM seg.hi (max ℓ seg.reach) seg.lo cur tail acc⟫
          exact ⟨res.1, res.2, by simp only [ret_bind, res], hne_a, hinv_a, hW, hW1, hW2, hW3⟩
      obtain ⟨ℓ', acc', heq_ret, hne_a, hinv_a, hW, _, hW_lt, hW_reach⟩ := hstep
      rw [heq_ret]
      cases hrest_eq : rest with
      | nil =>
        have ht_last : t + 1 = segs.length := by
          have := congrArg List.length hrest_map
          rw [hrest_eq] at this; simp only [List.map_nil, List.length_nil, List.length_drop] at this
          omega
        have hhi_top : seg.hi = ⊤ := by
          have h1 : segs[t]'ht_lt = segs.getLast hne := by
            have := List.getLast_eq_getElem hne
            simpa [show segs.length - 1 = t by omega] using this.symm
          rw [hseg_eq, h1, hlast]
        simp only [sweepAllIntervalsM, ret_pure]
        exact ⟨hne_a, hhi_top ▸ hinv_a⟩
      | cons prNext rest' =>
        have ht1_lt : t + 1 < segs.length := by
          have := congrArg List.length hrest_map
          rw [hrest_eq] at this
          simp only [List.map_cons, List.length_cons, List.length_drop] at this
          omega
        have hab_next : seg.hi = ((segs[t + 1]'ht1_lt).lo : WithTop ℝ) := by
          rw [hseg_eq]; exact habut t ht1_lt
        have hW_le_next : hW ≤ (segs[t + 1]'ht1_lt).lo :=
          (WithTop.coe_lt_coe.mp (hab_next ▸ hW_lt)).le
        have hs_le_next : seg.reach ≤ (segs[t + 1]'ht1_lt).reach := by
          rw [hseg_eq]
          exact (List.pairwise_iff_getElem.mp hpw t (t + 1) ht_lt ht1_lt (Nat.lt_succ_self t)).le
        have hℓ'_next : ℓ' ≤ (T.batcMaxReach ⟨(segs[t + 1]'ht1_lt).reach,
            (hbounds _ (List.getElem_mem ht1_lt)).2⟩ (segs[t + 1]'ht1_lt).lo).val := by
          have hmono := T.batcMaxReach_mono (i₁ := ⟨seg.reach, hseg_rn⟩)
            (i₂ := ⟨(segs[t + 1]'ht1_lt).reach, (hbounds _ (List.getElem_mem ht1_lt)).2⟩)
            hs_le_next hW_le_next
          exact hW_reach.trans hmono
        rw [← hrest_eq]
        exact ih (t + 1) hrest_map ht1_lt ℓ' acc'
          (fun p hp => hrem_sl p (List.mem_cons_of_mem _ hp)) hℓ'_next (hab_next ▸ hinv_a)
  unfold computeBATCNextIntervalsM
  simp only [ret_bind, listReverseM_ret]
  have hlen_pos : 0 < segs.length := List.length_pos_of_ne_nil hne
  have ⟨hne_out, hinv_out⟩ := hgen pairs 0 (by simpa using hmap) hlen_pos 0 [] hslices
    (Nat.zero_le _) (by rw [h0]; exact T.revStageInv_empty (i + 1))
  exact T.revStageInv_to_valid hne_out hinv_out

/-! ### Stage iteration and Theorem 5 (`solveBATCAltitudeM`, $O(kn)$) -/

/-- Compute stage `m + 1` altitude intervals by iterating `computeBATCNextIntervalsM` `m` times
starting from stage 1. -/
noncomputable def computeBATCStageAuxM : ℕ → TimeM ℕ (List BATCInterval)
  | 0 => T.computeBATCStage1M
  | m + 1 => do
    let prev ← computeBATCStageAuxM m
    T.computeBATCNextIntervalsM prev

/-- Compute the stage-`k` altitude partition for any `k ≥ 1` in $O(kn)$ time. -/
noncomputable def computeBATCStageM (k : ℕ) (_hk : 1 ≤ k) : TimeM ℕ (List BATCInterval) :=
  T.computeBATCStageAuxM (k - 1)

private lemma computeBATCStageAuxM_spec (m : ℕ) :
    T.ValidBATCStage (m + 1) ⟪T.computeBATCStageAuxM m⟫ ∧
    (T.computeBATCStageAuxM m).time ≤ 58 * (m + 1) * T.n := by
  induction m with
  | zero =>
    refine ⟨T.computeBATCStage1M_spec, ?_⟩
    have h1 := T.computeBATCStage1M_time
    have hn := T.hn
    simp only [computeBATCStageAuxM]
    omega
  | succ m ih =>
    simp only [computeBATCStageAuxM, ret_bind, time_bind]
    have hspec := T.computeBATCNextIntervalsM_spec ih.1
    have htime := T.computeBATCNextIntervalsM_time ih.1
    refine ⟨hspec, ?_⟩
    have := ih.2
    have hmul : 58 * (m + 1 + 1) * T.n = 58 * (m + 1) * T.n + 58 * T.n := by ring
    omega

/-- **Theorem 5** (`thm:BATC_(2)_3_main`, `main.tex:1227-1230`):
given a terrain $T$ with $n$ vertices and a guard budget `k ≥ 1`, computes the minimum feasible
altitude $h^* \ge y(T)$ and a list of `k` `(splitVertex, guardX)` pairs defining an optimal
$k$-guard vertex partition on $L(h^*)$ in $O(kn)$ time. -/
noncomputable def solveBATCAltitudeM (k : ℕ) (hk : 1 ≤ k) :
    TimeM ℕ (ℝ × List (Fin T.n × ℝ)) := do
  let segs ← T.computeBATCStageM k hk
  let lastSeg ← batcListLastOrM ⟨T.maxY, ⊤, T.n - 1⟩ segs
  let hStar := lastSeg.lo
  let raw ← T.solveBATCGuardsM hStar
  let rawLen ← batcListLengthM raw
  let pad ← batcListReplicateM (⟨T.n - 1, by have := T.hn; omega⟩, T.xMax) (k - rawLen)
  let out ← listAppendM raw pad
  pure (hStar, out)

/-- At sufficiently large altitude `H ≥ T.maxY`, `k ≥ 1` greedy guards cover the entire terrain. -/
private lemma exists_large_altitude_batcGreedyReach_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ H : ℝ, T.maxY ≤ H ∧ (T.batcGreedyReach k H).val = T.n - 1 := by
  have hne_e : (Finset.univ : Finset (Fin T.numEdges)).Nonempty :=
    ⟨⟨0, by change 0 < T.n - 1; have := T.hn; omega⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne_e (fun e : Fin T.numEdges => T.edgeLine e T.xMin)
  let H : ℝ := max T.maxY M
  have hH_max : T.maxY ≤ H := le_max_left _ _
  have hfeas : ∃ x : ℝ, (x, H) ∈ T.subchainRegion 0 (T.n - 1) := by
    refine ⟨T.xMin, (T.mem_subchainRegion_iff 0 (T.n - 1) _).mpr fun e _ _ => ?_⟩
    rw [T.mem_edgeUpperHalfPlane_iff]
    exact (Finset.le_sup' (fun e : Fin T.numEdges => T.edgeLine e T.xMin)
      (Finset.mem_univ e)).trans (le_max_right _ _)
  have h1 : (T.batcGreedyReach 1 H).val = T.n - 1 := by
    rw [T.batcGreedyReach_succ, T.batcGreedyReach_zero]
    have hge := (T.batcMaxReach_spec ⟨0, by have := T.hn; omega⟩ H).2.2
      ⟨T.n - 1, by have := T.hn; omega⟩ (Nat.zero_le _) hfeas
    have hlt := (T.batcMaxReach ⟨0, by have := T.hn; omega⟩ H).isLt
    change T.n - 1 ≤ (T.batcMaxReach ⟨0, by have := T.hn; omega⟩ H).val at hge
    omega
  have hmono := T.batcGreedyReach_mono_k hk H
  change (T.batcGreedyReach 1 H).val ≤ (T.batcGreedyReach k H).val at hmono
  have hlt := (T.batcGreedyReach k H).isLt
  exact ⟨H, hH_max, by omega⟩

/-- Every altitude `h ≥ T.maxY` belongs to some interval of a valid stage-`k` partition. -/
private lemma validBATCStage_mem_interval {k : ℕ} {segs : List BATCInterval}
    (hval : T.ValidBATCStage k segs) {h : ℝ} (hh : T.maxY ≤ h) :
    ∃ t : ℕ, ∃ ht : t < segs.length, (segs[t]'ht).lo ≤ h ∧ (h : WithTop ℝ) < (segs[t]'ht).hi := by
  obtain ⟨hne, h0, hlast, habut, _, _, _⟩ := (T.validBATCStage_iff k segs).mp hval
  have hwalk : ∀ t : ℕ, (ht : t < segs.length) → (segs[t]'ht).lo ≤ h →
      ∃ j : ℕ, ∃ hj : j < segs.length, (segs[j]'hj).lo ≤ h ∧ (h : WithTop ℝ) < (segs[j]'hj).hi := by
    intro t
    induction hrem : segs.length - 1 - t generalizing t with
    | zero =>
      intro ht hlo
      have hlast_eq : segs[t]'ht = segs.getLast hne := by
        simpa [show segs.length - 1 = t by omega] using (List.getLast_eq_getElem hne).symm
      exact ⟨t, ht, hlo, by rw [hlast_eq, hlast]; exact WithTop.coe_lt_top h⟩
    | succ r ih =>
      intro ht hlo
      by_cases hlt : (h : WithTop ℝ) < (segs[t]'ht).hi
      · exact ⟨t, ht, hlo, hlt⟩
      · have ht1 : t + 1 < segs.length := by omega
        have hab := habut t ht1
        have hlo1 : (segs[t + 1]'ht1).lo ≤ h := by
          have hge := not_lt.mp hlt
          rw [hab, WithTop.coe_le_coe] at hge
          exact hge
        exact ih (t + 1) (by omega) ht1 hlo1
  exact hwalk 0 (List.length_pos_of_ne_nil hne) (by rw [h0]; exact hh)

/-- The last interval of a valid stage-`k` (`k ≥ 1`) partition reaches `T.n - 1`, and its lower
endpoint `hStar` is the exact minimum feasible altitude for `k`-guard BATC. -/
private lemma validBATCStage_last_opt {k : ℕ} (hk : 1 ≤ k) {segs : List BATCInterval}
    (hval : T.ValidBATCStage k segs) (hne : segs ≠ []) :
    let hStar := (segs.getLast hne).lo
    T.maxY ≤ hStar ∧ T.BATCFeasible k hStar ∧ ∀ h' : ℝ, T.BATCFeasible k h' → hStar ≤ h' := by
  obtain ⟨_, _, hlast, _, _, hpw, hexact⟩ := (T.validBATCStage_iff k segs).mp hval
  have hlo_ge := T.validBATCStage_lo_ge_maxY hval
  set hStar := (segs.getLast hne).lo
  have hlast_idx : segs.getLast hne = segs[segs.length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil hne) Nat.one_pos) := List.getLast_eq_getElem hne
  have hmax : T.maxY ≤ hStar := by
    dsimp only [hStar]; rw [hlast_idx]; exact (hlo_ge _ _).1
  have hreach_last : (segs.getLast hne).reach = T.n - 1 := by
    obtain ⟨H, _, hH⟩ := T.exists_large_altitude_batcGreedyReach_eq hk
    let H' := max H hStar
    have h1 := hexact (segs.getLast hne) (List.getLast_mem hne) H' (le_max_right _ _)
      (by rw [hlast]; exact WithTop.coe_lt_top _)
    have hmono := T.batcGreedyReach_mono_h k (le_max_left H hStar)
    change (T.batcGreedyReach k H).val ≤ (T.batcGreedyReach k H').val at hmono
    have hlt := (T.batcGreedyReach k H').isLt
    omega
  have hfeas : T.BATCFeasible k hStar := by
    rw [T.batcFeasible_iff_batcGreedyReach_eq k hmax]
    rw [hexact (segs.getLast hne) (List.getLast_mem hne) hStar le_rfl
      (by rw [hlast]; exact WithTop.coe_lt_top _)]
    exact hreach_last
  refine ⟨hmax, hfeas, fun h' hh' => ?_⟩
  have hh'_max : T.maxY ≤ h' := ((T.batcFeasible_iff k h').mp hh').1
  have hh'_reach : (T.batcGreedyReach k h').val = T.n - 1 :=
    (T.batcFeasible_iff_batcGreedyReach_eq k hh'_max).mp hh'
  by_contra hlt_star
  push Not at hlt_star
  obtain ⟨t, ht, hlo_t, hhi_t⟩ := T.validBATCStage_mem_interval hval hh'_max
  have ht_lt_last : t < segs.length - 1 := by
    by_contra hge
    have ht_eq : t = segs.length - 1 := by omega
    have hseg_last : segs[t]'ht = segs.getLast hne := by simpa [ht_eq] using hlast_idx.symm
    rw [hseg_last] at hlo_t
    linarith
  have hr_lt : (segs[t]'ht).reach < (segs.getLast hne).reach := by
    rw [hlast_idx]
    exact List.pairwise_iff_getElem.mp hpw t (segs.length - 1) ht
      (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) ht_lt_last
  have ht_reach := hexact (segs[t]'ht) (List.getElem_mem ht) h' hlo_t hhi_t
  omega

/-- Exact optimality specification of `solveBATCAltitudeM` (**Theorem 5**, `main.tex:1227-1230`):
for any `k ≥ 1`, returns `(h*, out)` with `out.length = k` and an explicit optimal `k`-guard
vertex partition `P : T.BATCPartition k h*` satisfying `T.IsOptimalBATCAltitude k h* P`,
`P.IsVertexPartition`, and exact split/guard correspondence with `out`. -/
theorem solveBATCAltitudeM_spec {k : ℕ} (hk : 1 ≤ k) :
    let res := ⟪T.solveBATCAltitudeM k hk⟫
    ∃ hlen : res.2.length = k,
    ∃ P : T.BATCPartition k res.1,
      T.IsOptimalBATCAltitude k res.1 P ∧ P.IsVertexPartition ∧
      (∀ r : Fin k, P.splits r.succ = (T.verts (res.2[r.val]'(by omega)).1).1) ∧
      (∀ r : Fin k, P.guards r = ((res.2[r.val]'(by omega)).2, res.1)) := by
  have ⟨hstage, _⟩ := T.computeBATCStageAuxM_spec (k - 1)
  rw [show k - 1 + 1 = k by omega] at hstage
  set segs := ⟪T.computeBATCStageM k hk⟫
  have hstage' : T.ValidBATCStage k segs := hstage
  have hne : segs ≠ [] := ((T.validBATCStage_iff k segs).mp hstage').1
  have ⟨hmax, hfeas, hmin⟩ := T.validBATCStage_last_opt hk hstage' hne
  set hStar := (segs.getLast hne).lo
  have hlast_ret : ⟪batcListLastOrM ⟨T.maxY, ⊤, T.n - 1⟩ segs⟫ = segs.getLast hne :=
    batcListLastOrM_ret _ segs hne
  set raw := ⟪T.solveBATCGuardsM hStar⟫
  have hraw_spec : ∃ P : T.BATCPartition raw.length hStar,
      T.IsOptimalBATCGuards hStar raw.length P ∧ P.IsVertexPartition ∧
      (∀ r : Fin raw.length, P.splits r.succ = (T.verts (raw[r.val]'r.isLt).1).1) ∧
      (∀ r : Fin raw.length, P.guards r = ((raw[r.val]'r.isLt).2, hStar)) :=
    T.solveBATCGuardsM_spec hmax
  obtain ⟨P0, hopt0, hvp0, hsp0, hgd0⟩ := hraw_spec
  have hraw_le : raw.length ≤ k :=
    ((T.isOptimalBATCGuards_iff hStar raw.length P0).mp hopt0).2 k hfeas
  have hres_eq : ⟪T.solveBATCAltitudeM k hk⟫ =
      (hStar, raw ++ List.replicate (k - raw.length)
        (⟨T.n - 1, by have := T.hn; omega⟩, T.xMax)) := by
    unfold solveBATCAltitudeM
    simp only [ret_bind, ret_pure, batcListLengthM_ret, batcListReplicateM_ret, listAppendM_ret]
    change ((⟪batcListLastOrM ⟨T.maxY, ⊤, T.n - 1⟩ segs⟫).lo, _) = _
    rw [hlast_ret]
  set out := raw ++ List.replicate (k - raw.length) (⟨T.n - 1, by have := T.hn; omega⟩, T.xMax)
  have hout_len : out.length = k := by simp [out]; omega
  let splits : Fin (k + 1) → ℝ := fun r =>
    if hr : r.val ≤ raw.length then P0.splits ⟨r.val, by omega⟩ else T.xMax
  let guards : Fin k → ℝ × ℝ := fun r =>
    if hr : r.val < raw.length then P0.guards ⟨r.val, hr⟩ else (T.xMax, hStar)
  have hsp_le_max : ∀ r : Fin (raw.length + 1), P0.splits r ≤ T.xMax := fun r => by
    have h1 := P0.splits_mono (show r ≤ Fin.last raw.length from Fin.le_last r)
    rwa [P0.splits_last] at h1
  have hsp_mono : Monotone splits := by
    intro a b hab
    dsimp only [splits]
    split_ifs with ha hb hb
    · exact P0.splits_mono hab
    · exact hsp_le_max ⟨a.val, by omega⟩
    · exfalso; change a.val ≤ b.val at hab; omega
    · exact le_rfl
  have hcov : ∀ r : Fin k,
      T.FullyVisible (T.subchain (splits r.castSucc) (splits r.succ)) (guards r) := by
    intro r
    dsimp only [splits, guards]
    by_cases hr : r.val < raw.length
    · have hr1 : r.val ≤ raw.length := hr.le
      have hr2 : r.val + 1 ≤ raw.length := hr
      simp only [Fin.val_castSucc, Fin.val_succ, hr, hr1, hr2, ↓reduceDIte]
      exact P0.guards_cover ⟨r.val, hr⟩
    · have hr2 : ¬ r.val + 1 ≤ raw.length := by omega
      simp only [Fin.val_castSucc, Fin.val_succ, hr, hr2, ↓reduceDIte]
      have hleft_eq : (if h : r.val ≤ raw.length then P0.splits ⟨r.val, by omega⟩ else T.xMax) =
          T.xMax := by
        split_ifs with h1
        · have heq : (⟨r.val, by omega⟩ : Fin (raw.length + 1)) = Fin.last raw.length :=
            Fin.ext (by simp [Fin.last]; omega)
          rw [heq, P0.splits_last]
        · rfl
      rw [hleft_eq, T.fullyVisible_iff]
      intro p hp
      have hp' := (T.mem_subchain_iff _ _ _).mp hp
      have hpx : p.1 = T.xMax := le_antisymm hp'.2.2 hp'.2.1
      rw [← hpx]; exact T.visible_vertical_of_maxY hmax hp'.1
  let P : T.BATCPartition k hStar :=
    ⟨splits, by simp [splits, P0.splits_zero],
      by
        dsimp only [splits, Fin.val_last]
        split_ifs with h1
        · have heq : (⟨k, by omega⟩ : Fin (raw.length + 1)) = Fin.last raw.length :=
            Fin.ext (by simp [Fin.last]; omega)
          rw [heq, P0.splits_last]
        · rfl,
      hsp_mono, guards,
      fun r => by
        dsimp only [guards]
        split_ifs with hr
        · exact P0.guards_on_line ⟨r.val, hr⟩
        · exact (mem_altitudeLine_iff hStar _).mpr rfl,
      hcov⟩
  have hmain : ∀ res : ℝ × List (Fin T.n × ℝ), res = (hStar, out) →
      ∃ hlen : res.2.length = k,
      ∃ P' : T.BATCPartition k res.1,
        T.IsOptimalBATCAltitude k res.1 P' ∧ P'.IsVertexPartition ∧
        (∀ r : Fin k, P'.splits r.succ = (T.verts (res.2[r.val]'(by omega)).1).1) ∧
        (∀ r : Fin k, P'.guards r = ((res.2[r.val]'(by omega)).2, res.1)) := by
    rintro _ rfl
    refine ⟨hout_len, P, (T.isOptimalBATCAltitude_iff k hStar P).mpr ⟨hmax, hmin⟩, ?_, ?_, ?_⟩
    · rw [T.isVertexPartition_iff]
      intro r
      dsimp only [P, splits]
      split_ifs with hr
      · exact (T.isVertexPartition_iff P0).mp hvp0 ⟨r.val, by omega⟩
      · exact ⟨⟨T.n - 1, by have := T.hn; omega⟩, by rw [T.xMax_eq, T.lastVert_eq]⟩
    · intro r
      dsimp only [P, splits, Fin.val_succ]
      by_cases hr : r.val < raw.length
      · have hr1 : r.val + 1 ≤ raw.length := hr
        simp only [hr1, ↓reduceDIte]
        have hget : out[r.val]'(by omega) = raw[r.val]'hr := List.getElem_append_left hr
        rw [hget]
        exact hsp0 ⟨r.val, hr⟩
      · have hr1 : ¬ r.val + 1 ≤ raw.length := by omega
        simp only [hr1, ↓reduceDIte]
        have hget : out[r.val]'(by omega) = (⟨T.n - 1, by have := T.hn; omega⟩, T.xMax) := by
          dsimp only [out]
          rw [List.getElem_append_right (not_lt.mp hr)]
          simp
        rw [hget, T.xMax_eq, T.lastVert_eq]
    · intro r
      dsimp only [P, guards]
      by_cases hr : r.val < raw.length
      · simp only [hr, ↓reduceDIte]
        have hget : out[r.val]'(by omega) = raw[r.val]'hr := List.getElem_append_left hr
        rw [hget]
        exact hgd0 ⟨r.val, hr⟩
      · simp only [hr, ↓reduceDIte]
        have hget : out[r.val]'(by omega) = (⟨T.n - 1, by have := T.hn; omega⟩, T.xMax) := by
          dsimp only [out]
          rw [List.getElem_append_right (not_lt.mp hr)]
          simp
        rw [hget]
  exact hmain _ hres_eq

/-- Running time of `solveBATCAltitudeM` (**Theorem 5**, `main.tex:1227-1230`):
at most `155 * k * T.n` ticks, i.e., $O(kn)$ time for every `k ≥ 1`. -/
theorem solveBATCAltitudeM_time {k : ℕ} (hk : 1 ≤ k) :
    (T.solveBATCAltitudeM k hk).time ≤ 155 * k * T.n := by
  have ⟨hstage, hst_time⟩ := T.computeBATCStageAuxM_spec (k - 1)
  rw [show k - 1 + 1 = k by omega] at hstage hst_time
  set segs := ⟪T.computeBATCStageM k hk⟫
  have hstage' : T.ValidBATCStage k segs := hstage
  have hne : segs ≠ [] := ((T.validBATCStage_iff k segs).mp hstage').1
  have hslen := T.validBATCStage_length_le hstage'
  have ⟨hmax, hfeas, _⟩ := T.validBATCStage_last_opt hk hstage' hne
  have hlast_ret : ⟪batcListLastOrM ⟨T.maxY, ⊤, T.n - 1⟩ segs⟫ = segs.getLast hne :=
    batcListLastOrM_ret _ segs hne
  have hlast_t := batcListLastOrM_time ⟨T.maxY, ⊤, T.n - 1⟩ segs
  set hStar := (segs.getLast hne).lo
  have hguards_t := T.solveBATCGuardsM_time hmax
  set raw := ⟪T.solveBATCGuardsM hStar⟫
  obtain ⟨P0, hopt0, _, _, _⟩ := T.solveBATCGuardsM_spec hmax
  have hraw_le : raw.length ≤ k :=
    ((T.isOptimalBATCGuards_iff hStar raw.length P0).mp hopt0).2 k hfeas
  unfold solveBATCAltitudeM
  simp only [time_bind, time_pure, batcListLengthM_time, batcListLengthM_ret,
    batcListReplicateM_time, listAppendM_time]
  change (T.computeBATCStageM k hk).time +
      ((batcListLastOrM ⟨T.maxY, ⊤, T.n - 1⟩ segs).time +
      ((T.solveBATCGuardsM ⟪batcListLastOrM ⟨T.maxY, ⊤, T.n - 1⟩ segs⟫.lo).time +
      (⟪T.solveBATCGuardsM ⟪batcListLastOrM ⟨T.maxY, ⊤, T.n - 1⟩ segs⟫.lo⟫.length +
      ((k - ⟪T.solveBATCGuardsM ⟪batcListLastOrM ⟨T.maxY, ⊤, T.n - 1⟩ segs⟫.lo⟫.length) +
      (⟪T.solveBATCGuardsM ⟪batcListLastOrM ⟨T.maxY, ⊤, T.n - 1⟩ segs⟫.lo⟫.length + 0))))) ≤ _
  rw [hlast_ret]
  change (T.computeBATCStageM k hk).time +
      ((batcListLastOrM ⟨T.maxY, ⊤, T.n - 1⟩ segs).time +
      ((T.solveBATCGuardsM hStar).time +
      (raw.length + ((k - raw.length) + (raw.length + 0))))) ≤ _
  have hst_t' : (T.computeBATCStageM k hk).time ≤ 58 * (k * T.n) := by
    calc (T.computeBATCStageM k hk).time ≤ 58 * k * T.n := hst_time
      _ = 58 * (k * T.n) := by ring
  have hgoal_eq : 155 * k * T.n = 155 * (k * T.n) := by ring
  rw [hgoal_eq]
  have hkn1 : T.n ≤ k * T.n := Nat.le_mul_of_pos_left T.n (by omega)
  have hkn2 : k ≤ k * T.n := Nat.le_mul_of_pos_right k (by have := T.hn; omega)
  omega

end Terrain

end Papers.arxiv_2505_02373
