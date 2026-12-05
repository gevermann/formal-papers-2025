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
public import Papers.arxiv_2505_02373.BATCAltitudeEnv

import Mathlib.Tactic.Linarith

/-!
# BATC Altitude Optimization Pass 1: Sorted Positive-Envelope Slices $P_{i, j}$

This module implements Pass 1 of **Lemma 21** (`lem:BATC.computing_indices_recursively`,
`main.tex:1199-1204`): given a stage-`i` altitude partition `I_{i, 1}, ..., I_{i, m}` with
strictly increasing greedy reaches `s_{i, 1} < ... < s_{i, m}`, `buildPosSlicesM` computes the
sorted positive-envelope slices $P_{i+1, j}$ representing $\mathcal{E}^+(s_{i, j}, n)$ restricted
to $I_{i, j}$ for all $j = 1, \ldots, m$ in $O(n)$ total time and $O(n)$ total slice complexity.

## Main definitions

- `Papers.arxiv_2505_02373.BATCInterval`: a half-open altitude interval `[lo, hi)` paired with
  its greedy vertex reach `reach`.
- `Papers.arxiv_2505_02373.Terrain.ValidBATCStage`: invariant certifying an exact stage-`i`
  altitude partition of `[T.maxY, ∞)`.
- `Papers.arxiv_2505_02373.Terrain.ValidPosSlice`: invariant certifying a sorted slice
  $P_{i+1, j}$ of `T.posXUpper s` on `[lo, hi)`.
- `Papers.arxiv_2505_02373.trimFrontPosInvM`: top-trimming of the Pass 1 deque at `lo`.
- `Papers.arxiv_2505_02373.Terrain.buildPosSlicesM`: complete $O(n)$-time Pass 1 driver.

## Main results

- `Papers.arxiv_2505_02373.Terrain.validBATCStage_length_le`: every valid stage has at most
  `T.n` intervals.
- `Papers.arxiv_2505_02373.Terrain.trimFrontPosInvM_spec`, `trimFrontPosInvM_pot`: exactness
  and amortized potential bound for Pass 1 top-trimming.
- `Papers.arxiv_2505_02373.Terrain.buildPosSlicesM_time_size`, `buildPosSlicesM_spec`: $O(n)$
  total time, $O(n)$ total slice size, and exact slice validity for Pass 1.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

/-! ### Stage altitude-interval representation -/

/-- A half-open altitude interval `[lo, hi)` paired with its greedy vertex reach index `reach`
(`main.tex:1155-1166`). -/
@[ext]
structure BATCInterval where
  /-- Lower endpoint of the half-open altitude interval `[lo, hi)`. -/
  lo : ℝ
  /-- Upper endpoint of the half-open altitude interval `[lo, hi)`. -/
  hi : WithTop ℝ
  /-- Greedy vertex reach index valid throughout `[lo, hi)`. -/
  reach : ℕ

namespace Terrain

variable (T : Terrain)

/-- Invariant certifying that `segs` is an exact stage-`i` altitude partition of `[T.maxY, ∞)`
with abutting half-open intervals and strictly increasing greedy reaches (`main.tex:1155-1166`). -/
def ValidBATCStage (i : ℕ) (segs : List BATCInterval) : Prop :=
  ∃ hne : segs ≠ [],
    (segs[0]'(List.length_pos_of_ne_nil hne)).lo = T.maxY ∧
    (segs.getLast hne).hi = ⊤ ∧
    (∀ t (ht : t + 1 < segs.length), segs[t].hi = (segs[t + 1].lo : WithTop ℝ)) ∧
    (∀ seg ∈ segs, (seg.lo : WithTop ℝ) < seg.hi ∧ seg.reach < T.n) ∧
    segs.Pairwise (fun a b => a.reach < b.reach) ∧
    (∀ seg ∈ segs, ∀ h : ℝ, seg.lo ≤ h → (h : WithTop ℝ) < seg.hi →
      (T.batcGreedyReach i h).val = seg.reach)

/-- Characterization of `ValidBATCStage`. -/
theorem validBATCStage_iff (i : ℕ) (segs : List BATCInterval) :
    T.ValidBATCStage i segs ↔
      ∃ hne : segs ≠ [],
        (segs[0]'(List.length_pos_of_ne_nil hne)).lo = T.maxY ∧
        (segs.getLast hne).hi = ⊤ ∧
        (∀ t (ht : t + 1 < segs.length), segs[t].hi = (segs[t + 1].lo : WithTop ℝ)) ∧
        (∀ seg ∈ segs, (seg.lo : WithTop ℝ) < seg.hi ∧ seg.reach < T.n) ∧
        segs.Pairwise (fun a b => a.reach < b.reach) ∧
        (∀ seg ∈ segs, ∀ h : ℝ, seg.lo ≤ h → (h : WithTop ℝ) < seg.hi →
          (T.batcGreedyReach i h).val = seg.reach) := Iff.rfl

/-- Every valid stage has at most `T.n` intervals (strictly increasing reaches in `0..T.n-1`). -/
theorem validBATCStage_length_le {i : ℕ} {segs : List BATCInterval} (h : T.ValidBATCStage i segs) :
    segs.length ≤ T.n := by
  obtain ⟨_, _, _, _, hbounds, hpw, _⟩ := h
  have hnodup : (segs.map (·.reach)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hpw.imp (fun hlt => Nat.ne_of_lt hlt)
  have hsub : (segs.map (·.reach)).toFinset ⊆ Finset.range T.n := by
    intro r hr
    obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    exact Finset.mem_range.mpr (hbounds seg hseg).2
  calc segs.length = (segs.map (·.reach)).length := (List.length_map _).symm
    _ = (segs.map (·.reach)).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.range T.n).card := Finset.card_le_card hsub
    _ = T.n := Finset.card_range T.n

/-- Every interval `seg` in a valid stage has `T.maxY ≤ seg.lo` (and `T.maxY < seg.lo` whenever
it is not the first interval). -/
theorem validBATCStage_lo_ge_maxY {i : ℕ} {segs : List BATCInterval}
    (h : T.ValidBATCStage i segs) :
    ∀ (t : ℕ) (ht : t < segs.length),
      T.maxY ≤ (segs[t]'ht).lo ∧ (0 < t → T.maxY < (segs[t]'ht).lo) := by
  obtain ⟨hne, h0, _, habut, hbounds, _, _⟩ := h
  intro t
  induction t with
  | zero =>
    intro ht; exact ⟨by rw [h0], fun h0' => (Nat.lt_irrefl 0 h0').elim⟩
  | succ t ih =>
    intro ht
    have ⟨hge, _⟩ := ih (by omega)
    have hlt := (hbounds _ (List.getElem_mem (by omega : t < segs.length))).1
    rw [habut t ht, WithTop.coe_lt_coe] at hlt
    exact ⟨hge.trans hlt.le, fun _ => hge.trans_lt hlt⟩

/-! ### Top-trimming the Pass 1 deque into a sorted altitude slice `P_j` -/

/-- Valid sorted altitude slice of `T.posXUpper s` on `[lo, hi)`:
either `slice = []` (meaning `posXUpper s h = ⊤` on `[lo, hi)`), or `slice` is a nonempty list of
`(startH, line)` pieces with strictly increasing `startH` (`startH_0 = lo < startH_1 < ... < hi`),
strictly positive slopes, continuous junctions, and exact agreement with `posXUpper s` on each
closed piece subinterval `[startH_t, nextH_t] ∩ [lo, hi)`. -/
def ValidPosSlice (s : ℕ) (lo : ℝ) (hi : WithTop ℝ) (slice : List (ℝ × AffineLine)) : Prop :=
  (slice = [] → ∀ h : ℝ, lo ≤ h → (h : WithTop ℝ) < hi → T.posXUpper s h = ⊤) ∧
  (slice ≠ [] →
    (∀ p ∈ slice, 0 < p.2.a ∧ (p.1 : WithTop ℝ) < hi) ∧
    (∀ p0 rest, slice = p0 :: rest → p0.1 = lo) ∧
    (∀ t (ht : t + 1 < slice.length), slice[t].1 < slice[t + 1].1 ∧
      slice[t].2.eval slice[t + 1].1 = slice[t + 1].2.eval slice[t + 1].1) ∧
    (∀ (t : ℕ) (ht : t < slice.length) (h : ℝ),
      slice[t].1 ≤ h →
      (if hnext : t + 1 < slice.length then h ≤ slice[t + 1].1 else (h : WithTop ℝ) < hi) →
      T.posXUpper s h = (slice[t].2.eval h : WithTop ℝ)))

/-- Characterization of `ValidPosSlice`. -/
theorem validPosSlice_iff (s : ℕ) (lo : ℝ) (hi : WithTop ℝ) (slice : List (ℝ × AffineLine)) :
    T.ValidPosSlice s lo hi slice ↔
      (slice = [] → ∀ h : ℝ, lo ≤ h → (h : WithTop ℝ) < hi → T.posXUpper s h = ⊤) ∧
      (slice ≠ [] →
        (∀ p ∈ slice, 0 < p.2.a ∧ (p.1 : WithTop ℝ) < hi) ∧
        (∀ p0 rest, slice = p0 :: rest → p0.1 = lo) ∧
        (∀ t (ht : t + 1 < slice.length), slice[t].1 < slice[t + 1].1 ∧
          slice[t].2.eval slice[t + 1].1 = slice[t + 1].2.eval slice[t + 1].1) ∧
        (∀ (t : ℕ) (ht : t < slice.length) (h : ℝ),
          slice[t].1 ≤ h →
          (if hnext : t + 1 < slice.length then h ≤ slice[t + 1].1 else (h : WithTop ℝ) < hi) →
          T.posXUpper s h = (slice[t].2.eval h : WithTop ℝ))) := Iff.rfl

end Terrain

/-- Pop from `front` of the Pass 1 deque all pieces whose lower breakpoint is `> lo`, collecting
them into `acc` in strictly increasing `h` order, and finally prepend the straddling `front` piece
at `lo` (popping it from the returned deque iff its lower breakpoint equals `lo`). -/
noncomputable def trimFrontPosInvAuxM :
    ℕ → ℝ → Deque AffineLine → List (ℝ × AffineLine) →
      TimeM ℕ (Deque AffineLine × List (ℝ × AffineLine))
  | 0, _, d, acc => pure (d, acc)
  | fuel + 1, lo, d, acc => do
    let (p2, d1) ← d.peekFront2M
    match p2 with
    | some (a, b) =>
      let bp := Terrain.lineInterX a b
      if lo < bp then
        let d2 ← d1.popFrontM
        trimFrontPosInvAuxM fuel lo d2 ((bp, a) :: acc)
      else if lo = bp then
        let d2 ← d1.popFrontM
        pure (d2, (lo, a) :: acc)
      else
        pure (d1, (lo, a) :: acc)
    | none =>
      let (p1, d2) ← d1.peekFrontM
      match p1 with
      | some a => pure (d2, (lo, a) :: acc)
      | none => pure (d2, acc)

/-- Top-level Pass 1 top-trimming at `lo`. -/
noncomputable def trimFrontPosInvM (lo : ℝ) (d : Deque AffineLine) :
    TimeM ℕ (Deque AffineLine × List (ℝ × AffineLine)) :=
  trimFrontPosInvAuxM (d.fLen + d.bLen + 1) lo d []

/-- Combined amortized potential and output-length bound for `trimFrontPosInvAuxM`. -/
private lemma trimFrontPosInvAuxM_pot (fuel : ℕ) (lo : ℝ) {d : Deque AffineLine} (hv : d.Valid)
    (acc : List (ℝ × AffineLine)) :
    let res := ⟪trimFrontPosInvAuxM fuel lo d acc⟫
    (trimFrontPosInvAuxM fuel lo d acc).time + res.1.pot + res.2.length ≤
      d.pot + acc.length + 14 ∧
    res.1.Valid := by
  induction fuel generalizing d acc with
  | zero =>
    simp only [trimFrontPosInvAuxM, time_pure, ret_pure]
    exact ⟨by omega, hv⟩
  | succ fuel ih =>
    unfold trimFrontPosInvAuxM; simp only [time_bind, ret_bind]
    have ⟨hv1, hl1, hp2⟩ := d.peekFront2M_spec hv
    have hpot1 := d.peekFront2M_pot hv
    set d1 := ⟪d.peekFront2M⟫.2
    cases hmatch : ⟪d.peekFront2M⟫.1 with
    | some pr =>
      obtain ⟨a, b⟩ := pr
      by_cases hpop : lo < Terrain.lineInterX a b
      · simp only [hpop, ↓reduceIte, time_bind, ret_bind]
        have hne1 : d1.toList ≠ [] := by
          rw [hl1]; intro hnil; rw [hnil] at hp2; simp [hmatch] at hp2
        have ⟨hv2, _⟩ := d1.popFrontM_spec hv1
        have hpot2 := d1.popFrontM_pot hv1 hne1
        have ⟨hpot3, hv3⟩ := ih hv2 ((Terrain.lineInterX a b, a) :: acc)
        simp only [List.length_cons] at hpot3
        exact ⟨by omega, hv3⟩
      · simp only [hpop, ↓reduceIte]
        by_cases heq : lo = Terrain.lineInterX a b
        · simp only [heq, ↓reduceIte, time_bind, ret_bind, time_pure, ret_pure, List.length_cons]
          have hne1 : d1.toList ≠ [] := by
            rw [hl1]; intro hnil; rw [hnil] at hp2; simp [hmatch] at hp2
          have ⟨hv2, _⟩ := d1.popFrontM_spec hv1
          have hpot2 := d1.popFrontM_pot hv1 hne1
          exact ⟨by omega, hv2⟩
        · simp only [heq, ↓reduceIte, time_pure, ret_pure, List.length_cons]
          exact ⟨by omega, hv1⟩
    | none =>
      simp only [time_bind, ret_bind]
      have ⟨hv2, _, _⟩ := d1.peekFrontM_spec hv1
      have hpot2 := d1.peekFrontM_pot hv1
      cases hm1 : ⟪d1.peekFrontM⟫.1 with
      | some a =>
        simp only [time_pure, ret_pure, List.length_cons]
        exact ⟨by omega, hv2⟩
      | none =>
        simp only [time_pure, ret_pure]
        exact ⟨by omega, hv2⟩

/-- Potential and slice-length bound for `trimFrontPosInvM`. -/
theorem trimFrontPosInvM_pot (lo : ℝ) {d : Deque AffineLine} (hv : d.Valid) :
    let res := ⟪trimFrontPosInvM lo d⟫
    (trimFrontPosInvM lo d).time + res.1.pot + res.2.length ≤ d.pot + 14 ∧
    res.1.Valid := by
  simpa [trimFrontPosInvM] using trimFrontPosInvAuxM_pot (d.fLen + d.bLen + 1) lo hv []

namespace Terrain

variable (T : Terrain)

/-- Head of a valid `PosInvEnvInv` list attains `posXUpper s h` for all `h` above its first
breakpoint (or all `h ∈ [T.maxY, hi)` if singleton). -/
private lemma posInvEnv_head_eval {s : ℕ} {hi : WithTop ℝ} {L : List AffineLine}
    (hinv : T.PosInvEnvInv s hi L) {a : AffineLine} {rest : List AffineLine} (hL : L = a :: rest)
    {h : ℝ} (h1 : T.maxY ≤ h) (h2 : (h : WithTop ℝ) < hi)
    (h3 : ∀ b tl, rest = b :: tl → lineInterX a b ≤ h) :
    T.posXUpper s h = (a.eval h : WithTop ℝ) := by
  have hinv' := (T.posInvEnvInv_iff s hi L).mp hinv
  apply le_antisymm ((T.posInvEnv_mem_bounds hinv (hL ▸ List.mem_cons_self)).2 h)
  obtain ⟨f, hf, hfeq⟩ := hinv'.2.2.2.2.2.2 (hL ▸ List.cons_ne_nil _ _) h h1 h2
  rw [hfeq, WithTop.coe_le_coe]
  rw [hL] at hf
  have hmin : ∀ (xs : List AffineLine) (u : AffineLine),
      (u :: xs).Pairwise (fun p q => p.a < q.a) →
      (∀ l₁ p q r l₂, u :: xs = l₁ ++ p :: q :: r :: l₂ → lineInterX q r < lineInterX p q) →
      (∀ v tl, xs = v :: tl → lineInterX u v ≤ h) →
      ∀ f ∈ u :: xs, u.eval h ≤ f.eval h := by
    intro xs
    induction xs with
    | nil => intro u _ _ _ f hf; rw [List.mem_singleton.mp hf]
    | cons v tl ih =>
      intro u hpw hbp hge f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact le_rfl
      · have huv : u.a < v.a := (List.pairwise_cons.mp hpw).1 v List.mem_cons_self
        have huv_ge : lineInterX u v ≤ h := hge v tl rfl
        have huv_le : u.eval h ≤ v.eval h := (lineInterX_le_iff huv h).mpr huv_ge
        have htl_ge : ∀ w ws, tl = w :: ws → lineInterX v w ≤ h := by
          intro w ws htl
          subst htl
          exact (hbp [] u v w ws rfl).le.trans huv_ge
        exact huv_le.trans (ih v (List.pairwise_cons.mp hpw).2
          (fun l₁ p q r l₂ heq => hbp (u :: l₁) p q r l₂ (by rw [heq]; rfl)) htl_ge f hf')
  exact hmin rest a (hL ▸ hinv'.1) (fun l₁ p q r l₂ heq => hinv'.2.2.2.1 l₁ p q r l₂ (hL ▸ heq))
    h3 f hf

/-- Every adjacent breakpoint in a valid `PosInvEnvInv` list strictly exceeds `T.maxY`. -/
private lemma posInvEnv_bp_gt_maxY {s : ℕ} {hi : WithTop ℝ} {L : List AffineLine}
    (hinv : T.PosInvEnvInv s hi L) {pre : List AffineLine} {a b : AffineLine}
    {suf : List AffineLine} (heq : L = pre ++ a :: b :: suf) :
    T.maxY < lineInterX a b := by
  have hinv' := (T.posInvEnvInv_iff s hi L).mp hinv
  induction suf generalizing pre a b with
  | nil => exact hinv'.2.2.2.2.1 pre a b heq
  | cons c cs ih =>
    have h1 := hinv'.2.2.2.1 pre a b c cs heq
    have h2 := ih (pre := pre ++ [a]) (a := b) (b := c) (by simpa [List.append_assoc] using heq)
    exact h2.trans h1

/-- Popping the front line `a` of `a :: b :: rest` yields a valid `PosInvEnvInv` on
`[T.maxY, lineInterX a b)`. -/
private lemma posInvEnv_popFront {s : ℕ} {hi : WithTop ℝ} {a b : AffineLine}
    {rest : List AffineLine} (hinv : T.PosInvEnvInv s hi (a :: b :: rest)) :
    T.PosInvEnvInv s (lineInterX a b : WithTop ℝ) (b :: rest) := by
  have hinv' := (T.posInvEnvInv_iff s hi (a :: b :: rest)).mp hinv
  have hab : a.a < b.a := (List.pairwise_cons.mp hinv'.1).1 b List.mem_cons_self
  have hbp_lt : (lineInterX a b : WithTop ℝ) < hi := hinv'.2.2.1 a b rest rfl
  rw [T.posInvEnvInv_iff]
  refine ⟨(List.pairwise_cons.mp hinv'.1).2,
    fun f hf => hinv'.2.1 f (List.mem_cons_of_mem _ hf),
    fun u v r' heq => by
      injection heq with h1 h2; subst h1
      exact WithTop.coe_lt_coe.mpr (hinv'.2.2.2.1 [] a b v r' (by rw [← h2]; rfl)),
    fun l₁ u v w l₂ heq => hinv'.2.2.2.1 (a :: l₁) u v w l₂ (by rw [heq]; rfl),
    fun pre u v heq => hinv'.2.2.2.2.1 (a :: pre) u v (by rw [heq]; rfl),
    fun h => (List.cons_ne_nil _ _ h).elim,
    fun _ h h1 h2 => ?_⟩
  obtain ⟨f, hf, hfeq⟩ := hinv'.2.2.2.2.2.2 (List.cons_ne_nil _ _) h h1 (h2.trans hbp_lt)
  rcases List.mem_cons.mp hf with rfl | hf'
  · have hlt_ba : b.eval h < f.eval h := (lineInterX_gt_iff hab h).mpr (WithTop.coe_lt_coe.mp h2)
    have hle_b := (T.posInvEnv_mem_bounds hinv (List.mem_cons_of_mem _ List.mem_cons_self)).2 h
    rw [hfeq, WithTop.coe_le_coe] at hle_b
    linarith
  · exact ⟨f, hf', hfeq⟩

/-- Extending `a.eval = posXUpper s` to the closed upper endpoint `curHi` when `acc` is nonempty
and agrees with `a` at `p0.1`. -/
private lemma posInvEnv_head_eval_closed {s : ℕ} {curHi hi : WithTop ℝ}
    {a : AffineLine} {rest : List AffineLine} {acc : List (ℝ × AffineLine)}
    (hinv : T.PosInvEnvInv s curHi (a :: rest))
    (hacc_hd : ∀ p0 r, acc = p0 :: r →
      curHi = (p0.1 : WithTop ℝ) ∧ a.eval p0.1 = p0.2.eval p0.1)
    (hacc_ev0 : ∀ p0 r, acc = p0 :: r → T.posXUpper s p0.1 = (p0.2.eval p0.1 : WithTop ℝ))
    {h : ℝ} (h1 : T.maxY ≤ h)
    (h2 : ∀ b tl, rest = b :: tl → lineInterX a b ≤ h)
    (h3nil : acc = [] → (h : WithTop ℝ) < hi)
    (h3cons : ∀ p0 r, acc = p0 :: r → h ≤ p0.1)
    (hcur_eq : acc = [] → curHi = hi) :
    T.posXUpper s h = (a.eval h : WithTop ℝ) := by
  cases hacc : acc with
  | nil =>
    exact T.posInvEnv_head_eval hinv rfl h1 (hcur_eq hacc ▸ h3nil hacc) h2
  | cons p0 r =>
    have ⟨hcur_p0, ha_p0⟩ := hacc_hd p0 r hacc
    rcases (h3cons p0 r hacc).eq_or_lt with rfl | hlt
    · rw [hacc_ev0 p0 r hacc, ← ha_p0]
    · exact T.posInvEnv_head_eval hinv rfl h1 (hcur_p0 ▸ WithTop.coe_lt_coe.mpr hlt) h2

/-- Exact correctness of `trimFrontPosInvM`:
1. The emitted slice `res.2` satisfies `T.ValidPosSlice s lo hi res.2`.
2. Whenever `T.maxY < lo`, `res.1` satisfies `T.PosInvEnvInv s lo res.1.toList`. -/
theorem trimFrontPosInvM_spec {s : ℕ} {lo : ℝ} {hi : WithTop ℝ}
    (hlo_max : T.maxY ≤ lo) (hlo_hi : (lo : WithTop ℝ) < hi)
    {d : Deque AffineLine} (hv : d.Valid) (hinv : T.PosInvEnvInv s hi d.toList) :
    let res := ⟪trimFrontPosInvM lo d⟫
    res.1.Valid ∧
    T.ValidPosSlice s lo hi res.2 ∧
    (T.maxY < lo → T.PosInvEnvInv s (lo : WithTop ℝ) res.1.toList) := by
  have hgen : ∀ (fuel : ℕ) (curHi : WithTop ℝ) (d : Deque AffineLine)
      (acc : List (ℝ × AffineLine)),
      d.Valid → d.toList.length < fuel →
      (lo : WithTop ℝ) < curHi → curHi ≤ hi → (acc = [] → curHi = hi) →
      T.PosInvEnvInv s curHi d.toList →
      (acc ≠ [] → d.toList ≠ []) →
      (∀ p ∈ acc, 0 < p.2.a ∧ (p.1 : WithTop ℝ) < hi) →
      (∀ p0 rest, acc = p0 :: rest →
        curHi = (p0.1 : WithTop ℝ) ∧
        (∀ a tl, d.toList = a :: tl → a.eval p0.1 = p0.2.eval p0.1)) →
      (∀ t (ht : t + 1 < acc.length), acc[t].1 < acc[t + 1].1 ∧
        acc[t].2.eval acc[t + 1].1 = acc[t + 1].2.eval acc[t + 1].1) →
      (∀ (t : ℕ) (ht : t < acc.length) (h : ℝ), acc[t].1 ≤ h →
        (if hnext : t + 1 < acc.length then h ≤ acc[t + 1].1 else (h : WithTop ℝ) < hi) →
        T.posXUpper s h = (acc[t].2.eval h : WithTop ℝ)) →
      let res := ⟪trimFrontPosInvAuxM fuel lo d acc⟫
      res.1.Valid ∧ T.ValidPosSlice s lo hi res.2 ∧
      (T.maxY < lo → T.PosInvEnvInv s (lo : WithTop ℝ) res.1.toList) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ hlt; omega
    | succ fuel ih =>
      intro curHi d acc hv hlt hlo_cur hcur_hi hcur_nil hinv hacc_ne hacc_pos hacc_hd
        hacc_st hacc_ev
      have hinv' := (T.posInvEnvInv_iff s curHi d.toList).mp hinv
      have hfinish : ∀ {a : AffineLine} {tl : List AffineLine}
          (hdl : d.toList = a :: tl)
          (hbp_le : ∀ b tail, tl = b :: tail → lineInterX a b ≤ lo),
          T.ValidPosSlice s lo hi ((lo, a) :: acc) := by
        intro a tl hdl hbp_le
        have ha_pos : 0 < a.a := (T.posInvEnv_mem_bounds hinv (hdl ▸ List.mem_cons_self)).1
        refine ⟨fun h => (List.cons_ne_nil _ _ h).elim, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨ha_pos, hlo_hi⟩
          · exact hacc_pos p hp'
        · intro p0 rest heq; injection heq with h1 _; rw [← h1]
        · intro t ht
          cases t with
          | zero =>
            have hacc_ne0 : acc ≠ [] := by
              intro hnil; rw [hnil] at ht; simp at ht
            obtain ⟨p0, r, hacc⟩ := List.exists_cons_of_ne_nil hacc_ne0
            simp only [hacc, List.getElem_cons_zero, List.getElem_cons_succ]
            have ⟨hcur_p0, ha_p0⟩ := hacc_hd p0 r hacc
            exact ⟨WithTop.coe_lt_coe.mp (hcur_p0 ▸ hlo_cur), ha_p0 a tl hdl⟩
          | succ t' =>
            simp only [List.getElem_cons_succ]
            exact hacc_st t' (by simpa using ht)
        · intro t ht h h1 h2
          cases t with
          | zero =>
            simp only [List.getElem_cons_zero] at h1 ⊢
            exact T.posInvEnv_head_eval_closed (hdl ▸ hinv)
              (fun p0 r ha => ⟨(hacc_hd p0 r ha).1, (hacc_hd p0 r ha).2 a tl hdl⟩)
              (fun p0 r ha => by
                have h0 := hacc_ev 0 (by rw [ha]; simp) p0.1 (by simp [ha])
                cases hr : r with
                | nil =>
                  have hlt_p := (hacc_pos p0 (ha ▸ List.mem_cons_self)).2
                  simpa [ha, hr] using h0 (by simpa [ha, hr] using hlt_p)
                | cons p1 r' =>
                  have hlt_p := (hacc_st 0 (by rw [ha, hr]; simp)).1
                  simp only [ha, hr, List.getElem_cons_zero, List.getElem_cons_succ] at hlt_p
                  simpa [ha, hr] using h0 (by simpa [ha, hr] using hlt_p.le))
              (hlo_max.trans h1)
              (fun b tail htl => (hbp_le b tail htl).trans h1)
              (fun hnil => by simpa [hnil] using h2)
              (fun p0 r hcons => by simpa [hcons] using h2)
              hcur_nil
          | succ t' =>
            simp only [List.getElem_cons_succ] at h1 h2 ⊢
            exact hacc_ev t' (by simpa using ht) h h1 (by simpa using h2)
      unfold trimFrontPosInvAuxM; simp only [ret_bind]
      have ⟨hv1, hl1, hp2⟩ := d.peekFront2M_spec hv
      set d1 := ⟪d.peekFront2M⟫.2
      cases hmatch : ⟪d.peekFront2M⟫.1 with
      | some pr =>
        obtain ⟨a, b⟩ := pr
        rw [hmatch] at hp2
        cases hdl : d.toList with
        | nil => rw [hdl] at hp2; simp at hp2
        | cons a' tl =>
          cases tl with
          | nil => rw [hdl] at hp2; simp at hp2
          | cons b' rest =>
            rw [hdl] at hp2
            have hpair : a = a' ∧ b = b' := Prod.mk.inj (Option.some.inj hp2)
            rcases hpair with ⟨rfl, rfl⟩
            have hab : a.a < b.a := (List.pairwise_cons.mp (hdl ▸ hinv'.1)).1 b List.mem_cons_self
            have hbp_lt : (lineInterX a b : WithTop ℝ) < curHi := hinv'.2.2.1 a b rest hdl
            have ha_pos : 0 < a.a := (T.posInvEnv_mem_bounds hinv (hdl ▸ List.mem_cons_self)).1
            have hbp_max : T.maxY < lineInterX a b := T.posInvEnv_bp_gt_maxY hinv (pre := []) hdl
            by_cases hpop : lo < lineInterX a b
            · simp only [hpop, ↓reduceIte, ret_bind]
              have ⟨hv2, hl2⟩ := d1.popFrontM_spec hv1
              set d2 := ⟪d1.popFrontM⟫
              have hL2 : d2.toList = b :: rest := by rw [hl2, hl1, hdl]; rfl
              have hlen2 : d2.toList.length < fuel := by
                rw [hdl] at hlt; rw [hL2]; simp at hlt ⊢; omega
              have hinv2 : T.PosInvEnvInv s (lineInterX a b : WithTop ℝ) d2.toList := by
                rw [hL2]; exact T.posInvEnv_popFront (hdl ▸ hinv)
              apply ih (lineInterX a b : WithTop ℝ) d2 ((lineInterX a b, a) :: acc) hv2 hlen2
                (WithTop.coe_lt_coe.mpr hpop) (hbp_lt.le.trans hcur_hi) (fun h => by cases h) hinv2
                (fun _ => by rw [hL2]; simp)
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact ⟨ha_pos, hbp_lt.trans_le hcur_hi⟩
                · exact hacc_pos p hp'
              · intro p0 r heq
                injection heq with h1 h2; subst h1; subst h2
                refine ⟨rfl, fun u tl' hu => ?_⟩
                rw [hL2] at hu; injection hu with hu1 _; subst hu1
                exact (eval_lineInterX hab).symm
              · intro t ht
                cases t with
                | zero =>
                  have hacc_ne0 : acc ≠ [] := by
                    intro hnil; rw [hnil] at ht; simp at ht
                  obtain ⟨p0, r, hacc⟩ := List.exists_cons_of_ne_nil hacc_ne0
                  simp only [hacc, List.getElem_cons_zero, List.getElem_cons_succ]
                  have ⟨hcur_p0, ha_p0⟩ := hacc_hd p0 r hacc
                  exact ⟨WithTop.coe_lt_coe.mp (hcur_p0 ▸ hbp_lt), ha_p0 a (b :: rest) hdl⟩
                | succ t' =>
                  simp only [List.getElem_cons_succ]
                  exact hacc_st t' (by simpa using ht)
              · intro t ht h h1 h2
                cases t with
                | zero =>
                  simp only [List.getElem_cons_zero] at h1 ⊢
                  exact T.posInvEnv_head_eval_closed (hdl ▸ hinv)
                    (fun p0 r ha => ⟨(hacc_hd p0 r ha).1, (hacc_hd p0 r ha).2 a (b :: rest) hdl⟩)
                    (fun p0 r ha => by
                      have h0 := hacc_ev 0 (by rw [ha]; simp) p0.1 (by simp [ha])
                      cases hr : r with
                      | nil =>
                        have hlt_p := (hacc_pos p0 (ha ▸ List.mem_cons_self)).2
                        simpa [ha, hr] using h0 (by simpa [ha, hr] using hlt_p)
                      | cons p1 r' =>
                        have hlt_p := (hacc_st 0 (by rw [ha, hr]; simp)).1
                        simp only [ha, hr, List.getElem_cons_zero, List.getElem_cons_succ] at hlt_p
                        simpa [ha, hr] using h0 (by simpa [ha, hr] using hlt_p.le))
                    (hbp_max.le.trans h1)
                    (fun b' tail heq => by injection heq with hb' _; rw [← hb']; exact h1)
                    (fun hnil => by simpa [hnil] using h2)
                    (fun p0 r hcons => by simpa [hcons] using h2)
                    hcur_nil
                | succ t' =>
                  simp only [List.getElem_cons_succ] at h1 h2 ⊢
                  exact hacc_ev t' (by simpa using ht) h h1 (by simpa using h2)
            · simp only [hpop, ↓reduceIte]
              by_cases heq : lo = lineInterX a b
              · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
                simp only [ret_bind, ret_pure]
                have ⟨hv2, hl2⟩ := d1.popFrontM_spec hv1
                refine ⟨hv2, hfinish hdl (fun b' _ h' => by
                  injection h' with hb' _; rw [← hb']; exact heq.ge), fun _ => ?_⟩
                rw [hl2, hl1, hdl, heq]
                exact T.posInvEnv_popFront (hdl ▸ hinv)
              · simp only [heq, ↓reduceIte, ret_pure]
                have hlt_bp : lineInterX a b < lo := lt_of_le_of_ne (not_lt.mp hpop) (Ne.symm heq)
                refine ⟨hv1, hfinish hdl (fun b' _ h' => by
                  injection h' with hb' _; rw [← hb']; exact hlt_bp.le), fun _ => ?_⟩
                rw [hl1, hdl, T.posInvEnvInv_iff]
                refine ⟨hdl ▸ hinv'.1, fun f hf => hinv'.2.1 f (hdl.symm ▸ hf),
                  fun u v r' h' => by
                    injection h' with h1 h2; injection h2 with h2a _; subst h1; subst h2a
                    exact WithTop.coe_lt_coe.mpr hlt_bp,
                  fun l₁ u v w l₂ h' => hinv'.2.2.2.1 l₁ u v w l₂ (hdl.symm ▸ h'),
                  fun pre u v h' => hinv'.2.2.2.2.1 pre u v (hdl.symm ▸ h'),
                  fun h => (List.cons_ne_nil _ _ h).elim,
                  fun _ h h1 h2 => hdl ▸ hinv'.2.2.2.2.2.2 (hdl ▸ List.cons_ne_nil _ _) h h1
                    (h2.trans hlo_cur)⟩
      | none =>
        rw [hmatch] at hp2
        have hlen1 : d.toList.length ≤ 1 := by
          cases hdl : d.toList with
          | nil => simp
          | cons _ tl =>
            cases tl with
            | nil => simp
            | cons _ _ => rw [hdl] at hp2; simp at hp2
        have ⟨hv2, hl2, hp1⟩ := d1.peekFrontM_spec hv1
        set d2 := ⟪d1.peekFrontM⟫.2
        simp only [ret_bind]
        cases hm1 : ⟪d1.peekFrontM⟫.1 with
        | some a =>
          simp only [ret_pure]
          rw [hm1, hl1] at hp1
          have hdl : d.toList = [a] := by
            cases hL : d.toList with
            | nil => rw [hL] at hp1; simp at hp1
            | cons u tl =>
              cases tl with
              | nil => rw [hL] at hp1; injection hp1 with hu; rw [hu]
              | cons _ _ => rw [hL] at hlen1; simp at hlen1
          refine ⟨hv2, hfinish hdl (fun _ _ h => by cases h), fun _ => ?_⟩
          rw [hl2, hl1, hdl, T.posInvEnvInv_iff]
          refine ⟨List.pairwise_singleton _ _, fun f hf => hinv'.2.1 f (hdl.symm ▸ hf),
            fun _ _ _ h => (by cases h), fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h),
            fun pre _ _ h => (by cases pre <;> simp at h),
            fun h => (List.cons_ne_nil _ _ h).elim,
            fun _ h h1 h2 => hdl ▸ hinv'.2.2.2.2.2.2 (hdl ▸ List.cons_ne_nil _ _) h h1
              (h2.trans hlo_cur)⟩
        | none =>
          simp only [ret_pure]
          rw [hm1, hl1] at hp1
          have hnil : d.toList = [] := List.head?_eq_none_iff.mp hp1.symm
          have hacc_nil : acc = [] := by
            by_contra hne; exact hacc_ne hne hnil
          rw [hacc_nil]
          refine ⟨hv2, ⟨fun _ h _ _ => hinv'.2.2.2.2.2.1 hnil h, fun h => (h rfl).elim⟩,
            fun _ => ?_⟩
          rw [hl2, hl1, hnil, T.posInvEnvInv_iff]
          exact ⟨List.Pairwise.nil, fun _ h => (List.not_mem_nil h).elim,
            fun _ _ _ h => (by cases h), fun l₁ _ _ _ _ h => (by cases l₁ <;> simp at h),
            fun pre _ _ h => (by cases pre <;> simp at h),
            fun _ h => hinv'.2.2.2.2.2.1 hnil h, fun h => (h rfl).elim⟩
  exact hgen (d.fLen + d.bLen + 1) hi d [] hv (by rw [d.toList_length hv]; omega) hlo_hi le_rfl
    (fun _ => rfl) hinv (fun h => (h rfl).elim) (fun _ h => (List.not_mem_nil h).elim)
    (fun _ _ h => by cases h) (fun _ ht => by simp at ht) (fun _ ht => by simp at ht)

/-! ### Complete Pass 1 driver (`buildPosSlicesM`, `main.tex:1199-1204`) -/

/-- Insert all edges in `[loEdge, curEdge)` from right to left into the Pass 1 deque on
`[T.maxY, hi)`. -/
noncomputable def insertPosRangeM (hi : WithTop ℝ) (loEdge curEdge : ℕ)
    (hcur : curEdge ≤ T.numEdges) (d : Deque AffineLine) : TimeM ℕ (Deque AffineLine) :=
  if hlt : loEdge < curEdge then do
    let e : Fin T.numEdges := ⟨curEdge - 1, by omega⟩
    let d1 ← T.insertPosInvEdgeM hi e d
    insertPosRangeM hi loEdge (curEdge - 1) (by omega) d1
  else
    pure d
termination_by curEdge - loEdge

/-- Amortized potential bound for `insertPosRangeM`: at most `d.pot + 36 * (curEdge - loEdge)`. -/
private lemma insertPosRangeM_pot (hi : WithTop ℝ) (loEdge curEdge : ℕ)
    (hcur : curEdge ≤ T.numEdges) {d : Deque AffineLine} (hv : d.Valid) :
    (T.insertPosRangeM hi loEdge curEdge hcur d).time +
      ⟪T.insertPosRangeM hi loEdge curEdge hcur d⟫.pot ≤ d.pot + 36 * (curEdge - loEdge) ∧
    ⟪T.insertPosRangeM hi loEdge curEdge hcur d⟫.Valid := by
  induction hrem : curEdge - loEdge generalizing curEdge d with
  | zero =>
    rw [insertPosRangeM]; simp only [show ¬ loEdge < curEdge by omega, ↓reduceDIte, time_pure,
      ret_pure]
    exact ⟨by omega, hv⟩
  | succ r ih =>
    have hlt : loEdge < curEdge := by omega
    rw [insertPosRangeM]; simp only [hlt, ↓reduceDIte, time_bind, ret_bind]
    set e : Fin T.numEdges := ⟨curEdge - 1, by omega⟩
    have ⟨hp1, hv1⟩ := T.insertPosInvEdgeM_pot hi e hv
    have ⟨hp2, hv2⟩ := ih (curEdge - 1) (by omega) hv1 (by omega)
    exact ⟨by omega, hv2⟩

/-- Exactness of `insertPosRangeM`: steps `PosInvEnvInv` from `curEdge` down to `loEdge`. -/
private lemma insertPosRangeM_spec {hi : WithTop ℝ} (hy_hi : (T.maxY : WithTop ℝ) < hi)
    (loEdge curEdge : ℕ) (hle : loEdge ≤ curEdge) (hcur : curEdge ≤ T.numEdges)
    {d : Deque AffineLine} (hv : d.Valid) (hinv : T.PosInvEnvInv curEdge hi d.toList) :
    let d' := ⟪T.insertPosRangeM hi loEdge curEdge hcur d⟫
    d'.Valid ∧ T.PosInvEnvInv loEdge hi d'.toList := by
  induction hrem : curEdge - loEdge generalizing curEdge d with
  | zero =>
    have heq : curEdge = loEdge := by omega
    rw [insertPosRangeM]; simp only [show ¬ loEdge < curEdge by omega, ↓reduceDIte, ret_pure]
    exact ⟨hv, heq ▸ hinv⟩
  | succ r ih =>
    have hlt : loEdge < curEdge := by omega
    rw [insertPosRangeM]; simp only [hlt, ↓reduceDIte, ret_bind]
    set e : Fin T.numEdges := ⟨curEdge - 1, by omega⟩
    have hinv' : T.PosInvEnvInv (e.val + 1) hi d.toList := by
      have : e.val + 1 = curEdge := by dsimp [e]; omega
      rwa [this]
    have ⟨hv1, hinv1⟩ := T.insertPosInvEdgeM_spec hy_hi e hv hinv'
    exact ih (curEdge - 1) (by omega) (by omega) hv1 hinv1 (by omega)

/-- Auxiliary Pass 1 loop processing reversed stage intervals `j = m - 1, ..., 0`, building the
forward-ordered list of `(seg_j, P_j)` pairs. -/
noncomputable def buildPosSlicesAuxM (curEdge : ℕ) (hcur : curEdge ≤ T.numEdges)
    (d : Deque AffineLine) :
    List BATCInterval → List (BATCInterval × List (ℝ × AffineLine)) →
      TimeM ℕ (List (BATCInterval × List (ℝ × AffineLine)))
  | [], acc => pure acc
  | seg :: rest, acc => do
    let s := min seg.reach curEdge
    let d1 ← T.insertPosRangeM seg.hi s curEdge hcur d
    let (d2, slice) ← trimFrontPosInvM seg.lo d1
    buildPosSlicesAuxM s (by omega) d2 rest ((seg, slice) :: acc)

/-- Complete $O(n)$-time Pass 1 of **Lemma 21** (`main.tex:1199-1204`): given stage intervals
`segs`, computes `[(seg_0, P_0), ..., (seg_{m-1}, P_{m-1})]` where `P_j` is the sorted slice of
`T.posXUpper seg_j.reach` on `[seg_j.lo, seg_j.hi)`. -/
noncomputable def buildPosSlicesM (segs : List BATCInterval) :
    TimeM ℕ (List (BATCInterval × List (ℝ × AffineLine))) := do
  let rev ← listReverseM segs
  T.buildPosSlicesAuxM T.numEdges le_rfl Deque.empty rev []

/-- Sum of slice lengths across a list of `(seg, slice)` pairs. -/
def totalSliceLen (ps : List (BATCInterval × List (ℝ × AffineLine))) : ℕ :=
  (ps.map (fun p => p.2.length)).sum

/-- `totalSliceLen` of an empty list is `0`. -/
theorem totalSliceLen_nil : totalSliceLen [] = 0 := by rfl

/-- `totalSliceLen` distributes over `cons`. -/
theorem totalSliceLen_cons (p : BATCInterval × List (ℝ × AffineLine))
    (ps : List (BATCInterval × List (ℝ × AffineLine))) :
    totalSliceLen (p :: ps) = p.2.length + totalSliceLen ps := by rfl

/-- Length of `buildPosSlicesM segs` equals `segs.length`. -/
theorem buildPosSlicesM_length (segs : List BATCInterval) :
    ⟪T.buildPosSlicesM segs⟫.length = segs.length := by
  have haux : ∀ (rev : List BATCInterval) (curEdge : ℕ) (hcur : curEdge ≤ T.numEdges)
      (d : Deque AffineLine) (acc : List (BATCInterval × List (ℝ × AffineLine))),
      ⟪T.buildPosSlicesAuxM curEdge hcur d rev acc⟫.length = rev.length + acc.length := by
    intro rev
    induction rev with
    | nil => intro _ _ _ _; simp [buildPosSlicesAuxM]
    | cons seg rest ih =>
      intro curEdge hcur d acc
      simp only [buildPosSlicesAuxM, ret_bind, List.length_cons]
      rw [ih]; simp only [List.length_cons]; omega
  unfold buildPosSlicesM
  simp only [ret_bind, listReverseM_ret]
  rw [haux]; simp

/-- Total time and total slice length of `buildPosSlicesM` are $O(n)$:
`time + totalSliceLen ≤ 36 * T.n + 15 * segs.length`. -/
theorem buildPosSlicesM_time_size (segs : List BATCInterval) :
    let out := ⟪T.buildPosSlicesM segs⟫
    (T.buildPosSlicesM segs).time + totalSliceLen out ≤
      36 * T.n + 15 * segs.length := by
  have haux : ∀ (rev : List BATCInterval) (curEdge : ℕ) (hcur : curEdge ≤ T.numEdges)
      (d : Deque AffineLine) (acc : List (BATCInterval × List (ℝ × AffineLine))),
      d.Valid →
      let out := ⟪T.buildPosSlicesAuxM curEdge hcur d rev acc⟫
      (T.buildPosSlicesAuxM curEdge hcur d rev acc).time + totalSliceLen out ≤
        d.pot + totalSliceLen acc + 36 * curEdge + 14 * rev.length := by
    intro rev
    induction rev with
    | nil =>
      intro curEdge hcur d acc _
      simp only [buildPosSlicesAuxM, time_pure, ret_pure, List.length_nil]
      omega
    | cons seg rest ih =>
      intro curEdge hcur d acc hv
      simp only [buildPosSlicesAuxM, time_bind, ret_bind]
      have ⟨hp1, hv1⟩ := T.insertPosRangeM_pot seg.hi (min seg.reach curEdge) curEdge hcur hv
      set d1 := ⟪T.insertPosRangeM seg.hi (min seg.reach curEdge) curEdge hcur d⟫
      have ⟨hp2, hv2⟩ := trimFrontPosInvM_pot seg.lo hv1
      set res2 := ⟪trimFrontPosInvM seg.lo d1⟫
      have hrec := ih (min seg.reach curEdge) (by omega) res2.1 ((seg, res2.2) :: acc) hv2
      have htot : totalSliceLen ((seg, res2.2) :: acc) = res2.2.length + totalSliceLen acc := by
        simp [totalSliceLen]
      rw [htot] at hrec
      simp only [List.length_cons]
      have hs_le : min seg.reach curEdge ≤ curEdge := Nat.min_le_right _ _
      omega
  unfold buildPosSlicesM
  simp only [time_bind, ret_bind, listReverseM_time, listReverseM_ret]
  have h := haux segs.reverse T.numEdges le_rfl Deque.empty [] Deque.empty_valid
  rw [Deque.empty_pot, List.length_reverse] at h
  have h0 : totalSliceLen [] = 0 := by simp [totalSliceLen]
  rw [h0] at h
  have hnum : T.numEdges ≤ T.n := by change T.n - 1 ≤ T.n; omega
  omega

/-- Exact specification of `buildPosSlicesM` (Pass 1 of **Lemma 21**, `main.tex:1199-1204`):
for any `ValidBATCStage i segs`, returns pairs matching `segs` 1:1 with every slice satisfying
`T.ValidPosSlice seg.reach seg.lo seg.hi slice`. -/
theorem buildPosSlicesM_spec {i : ℕ} {segs : List BATCInterval} (hval : T.ValidBATCStage i segs) :
    let out := ⟪T.buildPosSlicesM segs⟫
    out.map Prod.fst = segs ∧
    ∀ p ∈ out, T.ValidPosSlice p.1.reach p.1.lo p.1.hi p.2 := by
  obtain ⟨hne, hlo0, hhi_last, habut, hbounds, hpw, _⟩ := (T.validBATCStage_iff i segs).mp hval
  have hlo_ge := T.validBATCStage_lo_ge_maxY hval
  have hgen : ∀ (rev : List BATCInterval) (k : ℕ) (hk : k = rev.length)
      (hpref : rev = (segs.take k).reverse)
      (curEdge : ℕ) (hcur : curEdge ≤ T.numEdges)
      (d : Deque AffineLine) (acc : List (BATCInterval × List (ℝ × AffineLine))),
      d.Valid →
      (∀ seg ∈ rev, seg.reach ≤ curEdge) →
      (∀ seg0 tail, rev = seg0 :: tail → T.PosInvEnvInv curEdge seg0.hi d.toList) →
      acc.map Prod.fst = segs.drop k →
      (∀ p ∈ acc, T.ValidPosSlice p.1.reach p.1.lo p.1.hi p.2) →
      let out := ⟪T.buildPosSlicesAuxM curEdge hcur d rev acc⟫
      out.map Prod.fst = segs ∧
      ∀ p ∈ out, T.ValidPosSlice p.1.reach p.1.lo p.1.hi p.2 := by
    intro rev
    induction rev with
    | nil =>
      intro k hk _ curEdge hcur d acc _ _ _ hmap hacc
      have hk0 : k = 0 := by simpa using hk
      simp only [buildPosSlicesAuxM, ret_pure]
      exact ⟨by simpa [hk0] using hmap, hacc⟩
    | cons seg rest ih =>
      intro k hk hpref curEdge hcur d acc hv hle_cur hinv_d hmap hacc
      simp only [List.length_cons] at hk
      have hk_pos : 1 ≤ k := by omega
      have hk_le : k ≤ segs.length := by
        have h1 := congrArg List.length hpref
        simp only [List.length_cons, List.length_reverse, List.length_take] at h1
        omega
      have hseg_idx : seg = segs[k - 1]'(by omega) := by
        have htake : segs.take k = segs.take (k - 1) ++ [segs[k - 1]'(by omega)] := by
          have := List.take_succ_eq_append_getElem (l := segs) (i := k - 1) (by omega)
          rwa [show k - 1 + 1 = k by omega] at this
        rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append] at hpref
        exact (List.cons.inj hpref).1
      have hrest_pref : rest = (segs.take (k - 1)).reverse := by
        have htake : segs.take k = segs.take (k - 1) ++ [segs[k - 1]'(by omega)] := by
          have := List.take_succ_eq_append_getElem (l := segs) (i := k - 1) (by omega)
          rwa [show k - 1 + 1 = k by omega] at this
        rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append] at hpref
        exact (List.cons.inj hpref).2
      have hseg_mem : seg ∈ segs := hseg_idx ▸ List.getElem_mem (by omega)
      have ⟨hseg_lohi, hseg_rn⟩ := hbounds seg hseg_mem
      have ⟨hseg_max, hseg_max_gt⟩ := hlo_ge (k - 1) (by omega)
      rw [← hseg_idx] at hseg_max hseg_max_gt
      have hreach_le : seg.reach ≤ curEdge := hle_cur seg List.mem_cons_self
      have hs_eq : min seg.reach curEdge = seg.reach := Nat.min_eq_left hreach_le
      simp only [buildPosSlicesAuxM, ret_bind]
      have hy_hi : (T.maxY : WithTop ℝ) < seg.hi :=
        (WithTop.coe_le_coe.mpr hseg_max).trans_lt hseg_lohi
      have hinv0 : T.PosInvEnvInv curEdge seg.hi d.toList := hinv_d seg rest rfl
      have ⟨hv1, hinv1⟩ := T.insertPosRangeM_spec hy_hi (min seg.reach curEdge) curEdge
        (Nat.min_le_right _ _) hcur hv hinv0
      set d1 := ⟪T.insertPosRangeM seg.hi (min seg.reach curEdge) curEdge hcur d⟫
      have ⟨hv2, hslice, hinv2⟩ := T.trimFrontPosInvM_spec hseg_max hseg_lohi hv1 hinv1
      set res2 := ⟪trimFrontPosInvM seg.lo d1⟫
      have hslice' : T.ValidPosSlice seg.reach seg.lo seg.hi res2.2 := hs_eq ▸ hslice
      apply ih (k - 1) (by omega) hrest_pref (min seg.reach curEdge) (by omega)
        res2.1 ((seg, res2.2) :: acc) hv2
      · intro seg' hseg'
        rw [hs_eq]
        rw [hrest_pref, List.mem_reverse] at hseg'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hseg'
        have hj_lt : j < k - 1 := by simp only [List.length_take] at hj; omega
        have hget : (segs.take (k - 1))[j]'hj = segs[j]'(by omega) := List.getElem_take
        rw [hget, hseg_idx]
        exact (List.pairwise_iff_getElem.mp hpw j (k - 1) (by omega) (by omega) hj_lt).le
      · intro segPrev rest' hrest_eq
        have hk2 : 2 ≤ k := by
          have := congrArg List.length hrest_pref; rw [hrest_eq] at this
          simp only [List.length_cons, List.length_reverse, List.length_take] at this; omega
        have hprev_idx : segPrev = segs[k - 2]'(by omega) := by
          have htake : segs.take (k - 1) = segs.take (k - 2) ++ [segs[k - 2]'(by omega)] := by
            have := List.take_succ_eq_append_getElem (l := segs) (i := k - 2) (by omega)
            rwa [show k - 2 + 1 = k - 1 by omega] at this
          rw [hrest_eq, htake, List.reverse_append, List.reverse_singleton,
            List.singleton_append] at hrest_pref
          exact (List.cons.inj hrest_pref).1
        have hab : segPrev.hi = (seg.lo : WithTop ℝ) := by
          rw [hprev_idx, hseg_idx]
          simpa [show k - 2 + 1 = k - 1 by omega] using habut (k - 2) (by omega)
        rw [hab]
        exact hinv2 (hseg_max_gt (by omega))
      · simp only [List.map_cons, hmap]
        rw [hseg_idx]
        have := List.cons_getElem_drop_succ (l := segs) (n := k - 1) (h := by omega)
        rw [show k - 1 + 1 = k by omega] at this
        exact this
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hslice'
        · exact hacc p hp'
  unfold buildPosSlicesM
  simp only [ret_bind, listReverseM_ret]
  apply hgen segs.reverse segs.length List.length_reverse.symm (by simp) T.numEdges le_rfl
    Deque.empty [] Deque.empty_valid
  · intro seg hseg
    have hlt := (hbounds seg (List.mem_reverse.mp hseg)).2
    change seg.reach ≤ T.n - 1; omega
  · intro segL rest hrev
    have hhd : segs.reverse.head? = some (segs.getLast hne) := by
      rw [List.head?_reverse, List.getLast?_eq_some_getLast hne]
    rw [hrev] at hhd
    have hsegL : segL = segs.getLast hne := Option.some.inj hhd
    rw [hsegL, hhi_last, Deque.empty_toList]
    exact T.posInvEnvInv_empty
  · simp
  · intro _ h; exact (List.not_mem_nil h).elim

end Terrain

end Papers.arxiv_2505_02373
