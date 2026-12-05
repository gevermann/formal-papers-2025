module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Andreas Wiese, "A simpler
   QPTAS for scheduling jobs with precedence constraints", arXiv:2501.09091,
   https://arxiv.org/abs/2501.09091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09091.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Interval Partitions and Precedence-Induced Job Classification (`arXiv:2501.09091`)

This module formalizes discrete interval partitions and the Section 2 classification of jobs
into guessed, bottom, and top jobs together with artificial release dates and deadlines from
Syamantak Das and Andreas Wiese, *"A simpler QPTAS for scheduling jobs with precedence
constraints"* (`arXiv:2501.09091`, Section 2, `main.tex:285-335`).

## Main definitions

* `IntervalPartition`: partition of a half-open interval `[lo, hi)` into consecutive (possibly
  empty) subintervals represented by a non-decreasing endpoint list `pts`.
* `earliestSlot`, `latestSlot`, `isForcedInto`: precedence bounds imposed by guessed jobs
  `(G, σ)` on a job `j`.
* `bottomJobsIn`, `bottomJobs`, `topJobs`: partition of `Jbar \ G` into bottom and top jobs.
* `IsValidGuess`: feasibility of `(G, σ)` with nonempty windows `earliestSlot < latestSlot`.
* `fixedSegIdx`, `releaseDate`, `deadline`: segment assignment on `G ∪ bottomJobs` and
  artificial release dates `r_j` / deadlines `d_j` for top jobs.

## Main results

* `IntervalPartition.existsUnique_seg_contains`, `IntervalPartition.seg_findSeg_contains`,
  `IntervalPartition.sum_seg_len`: partition structure and uniform partitions.
* `forced_seg_unique`, `fixedSegIdx_le_of_prec`: uniqueness and precedence monotonicity of
  forced subinterval assignments.
* `releaseDate_mem_pts`, `deadline_mem_pts`, `releaseDate_mono_prec`, `deadline_mono_prec`,
  `releaseDate_le_deadline`: structural properties of artificial release dates and deadlines.
-/

public section

namespace Papers.arxiv_2501_09091

open Finset

/-! ### Interval partitions -/

/-- A partition of a time interval `I = [lo, hi)` into `k = pts.length - 1` consecutive
(possibly empty) half-open subintervals `[pts[i], pts[i + 1])`. -/
@[ext]
structure IntervalPartition (I : TimeInterval) where
  /-- Non-decreasing list of boundary points starting at `I.lo` and ending at `I.hi`. -/
  pts : List ℕ
  /-- At least two boundary points (at least one subinterval). -/
  len_ge : 2 ≤ pts.length
  /-- First endpoint equals `I.lo`. -/
  head_eq : pts[0]'(by omega) = I.lo
  /-- Last endpoint equals `I.hi`. -/
  last_eq : pts[pts.length - 1]'(by omega) = I.hi
  /-- Endpoints are non-decreasing. -/
  mono : pts.Pairwise (· ≤ ·)

namespace IntervalPartition

/-- Number of subintervals in the partition. -/
@[expose] def numSegs {I : TimeInterval} (P : IntervalPartition I) : ℕ := P.pts.length - 1

/-- `P.numSegs + 1 = P.pts.length`. -/
theorem numSegs_add_one {I : TimeInterval} (P : IntervalPartition I) :
    P.numSegs + 1 = P.pts.length := by
  unfold numSegs; have := P.len_ge; omega

/-- The `i`-th subinterval `[pts[i], pts[i + 1])`. -/
@[expose] def seg {I : TimeInterval} (P : IntervalPartition I) (i : Fin P.numSegs) :
    TimeInterval :=
  ⟨P.pts[i.val]'(by have := P.len_ge; have := i.isLt; unfold numSegs at *; omega),
   P.pts[i.val + 1]'(by have := P.len_ge; have := i.isLt; unfold numSegs at *; omega)⟩

/-- Left endpoint of `P.seg i`. -/
theorem seg_lo {I : TimeInterval} (P : IntervalPartition I) (i : Fin P.numSegs) :
    (P.seg i).lo = P.pts[i.val]'(by have := P.numSegs_add_one; have := i.isLt; omega) := rfl

/-- Right endpoint of `P.seg i`. -/
theorem seg_hi {I : TimeInterval} (P : IntervalPartition I) (i : Fin P.numSegs) :
    (P.seg i).hi = P.pts[i.val + 1]'(by have := P.numSegs_add_one; have := i.isLt; omega) := rfl

/-- Monotonicity of endpoints by index. -/
theorem pts_mono {I : TimeInterval} (P : IntervalPartition I) {a b : ℕ}
    (ha : a < P.pts.length) (hb : b < P.pts.length) (hab : a ≤ b) :
    P.pts[a] ≤ P.pts[b] := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp P.mono a b ha hb hlt

/-- Every endpoint lies in `[I.lo, I.hi]`. -/
theorem pts_bounds {I : TimeInterval} (P : IntervalPartition I) {a : ℕ} (ha : a < P.pts.length) :
    I.lo ≤ P.pts[a] ∧ P.pts[a] ≤ I.hi := by
  have h1 : P.pts[0]'(by have := P.len_ge; omega) ≤ P.pts[a] :=
    P.pts_mono (by have := P.len_ge; omega) ha (Nat.zero_le a)
  have h2 : P.pts[a] ≤ P.pts[P.pts.length - 1]'(by have := P.len_ge; omega) :=
    P.pts_mono ha (by have := P.len_ge; omega) (by omega)
  exact ⟨P.head_eq ▸ h1, P.last_eq ▸ h2⟩

/-- Every subinterval satisfies `seg.lo ≤ seg.hi`. -/
theorem seg_lo_le_hi {I : TimeInterval} (P : IntervalPartition I) (i : Fin P.numSegs) :
    (P.seg i).lo ≤ (P.seg i).hi :=
  P.pts_mono _ _ (Nat.le_succ i.val)

/-- Every subinterval lies inside `[I.lo, I.hi]`. -/
theorem seg_bounds {I : TimeInterval} (P : IntervalPartition I) (i : Fin P.numSegs) :
    I.lo ≤ (P.seg i).lo ∧ (P.seg i).hi ≤ I.hi :=
  ⟨(P.pts_bounds _).1, (P.pts_bounds _).2⟩

/-- Earlier segments end before or at where later segments begin. -/
theorem seg_hi_le_seg_lo {I : TimeInterval} (P : IntervalPartition I) {i j : Fin P.numSegs}
    (hij : i.val < j.val) :
    (P.seg i).hi ≤ (P.seg j).lo :=
  P.pts_mono _ _ hij

/-- Every slot `t ∈ I` belongs to a unique subinterval `P.seg i`. -/
theorem existsUnique_seg_contains {I : TimeInterval} (P : IntervalPartition I) {t : ℕ}
    (ht : I.contains t) :
    ∃! i : Fin P.numSegs, (P.seg i).contains t := by
  have hlo : P.pts[0]'(by have := P.len_ge; omega) ≤ t := P.head_eq.symm ▸ ht.1
  have hhi : t < P.pts[P.pts.length - 1]'(by have := P.len_ge; omega) := P.last_eq.symm ▸ ht.2
  let S : Finset ℕ := (Finset.range P.pts.length).filter fun a =>
    if ha : a < P.pts.length then P.pts[a] ≤ t else False
  have hS0 : 0 ∈ S := by
    have h0lt : 0 < P.pts.length := by have := P.len_ge; omega
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨h0lt, by simp [h0lt, hlo]⟩
  let idx := S.max' ⟨0, hS0⟩
  have hidx_mem : idx ∈ S := Finset.max'_mem S ⟨0, hS0⟩
  have hidx_lt : idx < P.pts.length := Finset.mem_range.mp (Finset.mem_filter.mp hidx_mem).1
  have hidx_le : P.pts[idx] ≤ t := by
    have h2 := (Finset.mem_filter.mp hidx_mem).2
    simpa [hidx_lt] using h2
  have hidx_ne_last : idx ≠ P.pts.length - 1 := by
    intro heq
    have : P.pts[idx] = P.pts[P.pts.length - 1]'(by have := P.len_ge; omega) := by
      congr 1
    omega
  have hidx_num : idx < P.numSegs := by unfold numSegs; omega
  have hnext_gt : t < P.pts[idx + 1]'(by unfold numSegs at hidx_num; omega) := by
    by_contra hle
    push Not at hle
    have hmem : idx + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by unfold numSegs at hidx_num; omega, ?_⟩
      simp [show idx + 1 < P.pts.length by unfold numSegs at hidx_num; omega, hle]
    have hmax := Finset.le_max' S (idx + 1) hmem
    omega
  refine ⟨⟨idx, hidx_num⟩, ⟨hidx_le, hnext_gt⟩, ?_⟩
  intro j hj
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := P.seg_hi_le_seg_lo (i := j) (j := ⟨idx, hidx_num⟩) hlt
    exact absurd hj.2 (by dsimp [seg] at this ⊢; omega)
  · have := P.seg_hi_le_seg_lo (i := ⟨idx, hidx_num⟩) (j := j) hgt
    exact absurd hj.1 (by dsimp [seg] at this ⊢; omega)

/-- Computable index of the subinterval containing `t` (returns `0` if `t ∉ I`). -/
def findSeg {I : TimeInterval} (P : IntervalPartition I) (t : ℕ) : Fin P.numSegs :=
  let rec go (i : ℕ) : Fin P.numSegs :=
    if hi : i < P.numSegs then
      if (P.seg ⟨i, hi⟩).contains t then ⟨i, hi⟩ else go (i + 1)
    else ⟨0, by have := P.len_ge; unfold numSegs; omega⟩
  termination_by P.numSegs - i
  go 0

private theorem findSeg_go_eq {I : TimeInterval} (P : IntervalPartition I) {t : ℕ}
    {j : Fin P.numSegs} (hj : (P.seg j).contains t) :
    ∀ (i : ℕ), i ≤ j.val → findSeg.go P t i = j := by
  intro i hi
  unfold findSeg.go
  have hlt : i < P.numSegs := lt_of_le_of_lt hi j.isLt
  simp only [hlt, ↓reduceDIte]
  split_ifs with hcont
  · have hu := P.existsUnique_seg_contains ⟨(P.seg_bounds j).1.trans hj.1,
      lt_of_lt_of_le hj.2 (P.seg_bounds j).2⟩
    exact hu.unique hcont hj
  · rcases eq_or_lt_of_le hi with rfl | hstrict
    · exact absurd hj hcont
    · exact findSeg_go_eq P hj (i + 1) hstrict
termination_by i => P.numSegs - i

/-- For every `t` in `P.seg j`, `P.findSeg t = j`. -/
theorem findSeg_eq_of_contains {I : TimeInterval} (P : IntervalPartition I) {t : ℕ}
    {j : Fin P.numSegs} (hj : (P.seg j).contains t) :
    P.findSeg t = j :=
  findSeg_go_eq P hj 0 (Nat.zero_le _)

/-- For every `t ∈ I`, `P.seg (P.findSeg t)` contains `t`. -/
theorem seg_findSeg_contains {I : TimeInterval} (P : IntervalPartition I) {t : ℕ}
    (ht : I.contains t) :
    (P.seg (P.findSeg t)).contains t := by
  obtain ⟨j, hj, _⟩ := P.existsUnique_seg_contains ht
  rw [P.findSeg_eq_of_contains hj]
  exact hj

/-- Uniform partition of `[lo, lo + B * lam)` into `B` intervals of length `lam` (with `B > 0`). -/
def uniform (lo B lam : ℕ) (hB : 0 < B) : IntervalPartition ⟨lo, lo + B * lam⟩ where
  pts := List.ofFn fun i : Fin (B + 1) => lo + i.val * lam
  len_ge := by simp only [List.length_ofFn]; omega
  head_eq := by simp only [List.getElem_ofFn, Nat.zero_mul, Nat.add_zero]
  last_eq := by simp only [List.length_ofFn, Nat.add_sub_cancel, List.getElem_ofFn]
  mono := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_ofFn] at ha hb
    simp only [List.getElem_ofFn]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right lam hab.le) lo

/-- Number of subintervals in a uniform partition. -/
@[simp] theorem numSegs_uniform (lo B lam : ℕ) (hB : 0 < B) :
    (uniform lo B lam hB).numSegs = B := by
  simp only [numSegs, uniform, List.length_ofFn, Nat.add_sub_cancel]

/-- Subinterval `i` of a uniform partition is `[lo + i * lam, lo + (i + 1) * lam)`. -/
@[simp] theorem seg_uniform (lo B lam : ℕ) (hB : 0 < B)
    (i : Fin (uniform lo B lam hB).numSegs) :
    (uniform lo B lam hB).seg i = ⟨lo + i.val * lam, lo + (i.val + 1) * lam⟩ := by
  ext <;> simp only [seg, uniform, List.getElem_ofFn]

/-- Membership in the endpoints of a uniform partition. -/
theorem mem_pts_uniform_iff {lo B lam : ℕ} {hB : 0 < B} {t : ℕ} :
    t ∈ (uniform lo B lam hB).pts ↔ ∃ i ≤ B, t = lo + i * lam := by
  simp only [uniform, List.mem_ofFn]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, by omega⟩, rfl⟩

/-- Sum of subinterval lengths equals `I.len`. -/
theorem sum_seg_len {I : TimeInterval} (P : IntervalPartition I) :
    ∑ i : Fin P.numSegs, (P.seg i).len = I.len := by
  let f : ℕ → ℕ := fun i =>
    if h : i + 1 < P.pts.length then P.pts[i + 1]'h - P.pts[i]'(by omega) else 0
  have haux : ∀ n (hn : n < P.pts.length),
      ∑ i ∈ Finset.range n, f i =
        P.pts[n]'hn - P.pts[0]'(by have := P.len_ge; omega) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega)]
      have hf : f n = P.pts[n + 1]'hn - P.pts[n]'(by omega) := by simp [f, hn]
      rw [hf]
      have h1 := P.pts_mono (by have := P.len_ge; omega) (by omega : n < P.pts.length)
        (Nat.zero_le n)
      have h2 := P.pts_mono (by omega : n < P.pts.length) hn (Nat.le_succ n)
      omega
  have hnum : P.numSegs < P.pts.length := by unfold numSegs; have := P.len_ge; omega
  have hsum := haux P.numSegs hnum
  have hconv : ∑ i : Fin P.numSegs, (P.seg i).len = ∑ i ∈ Finset.range P.numSegs, f i := by
    rw [← Fin.sum_univ_eq_sum_range f P.numSegs]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt1 : i.val + 1 < P.pts.length := by have := i.isLt; unfold numSegs at *; omega
    simp [hlt1, f, seg, TimeInterval.len_mk]
  rw [hconv, hsum]
  have hlast : P.pts[P.numSegs]'hnum = I.hi := by
    have : P.numSegs = P.pts.length - 1 := rfl
    simpa [this] using P.last_eq
  rw [hlast, P.head_eq]
  rfl

end IntervalPartition

/-! ### Precedence-induced job classification (Section 2, `main.tex:293-335`) -/

section Classification

/-- Earliest slot in `I` allowed for job `j` by guessed jobs `(G, σ)`. -/
def earliestSlot {J : Type*} (prec : J → J → Prop) [DecidableRel prec]
    (I : TimeInterval) (G : Finset J) (σ : J → ℕ) (j : J) : ℕ :=
  max I.lo ((G.filter fun g => prec g j).sup fun g => σ g + 1)

/-- Latest exclusive completion bound in `I` allowed for job `j` by guessed jobs `(G, σ)`. -/
def latestSlot {J : Type*} (prec : J → J → Prop) [DecidableRel prec]
    (I : TimeInterval) (G : Finset J) (σ : J → ℕ) (j : J) : ℕ :=
  (G.filter fun g => prec j g).fold min I.hi σ

/-- Lower bound characterization of `earliestSlot`. -/
theorem le_earliestSlot_iff {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {G : Finset J} {σ : J → ℕ} {j : J} {t : ℕ} :
    t ≤ earliestSlot prec I G σ j ↔
      t ≤ I.lo ∨ ∃ g ∈ G, prec g j ∧ t ≤ σ g + 1 := by
  unfold earliestSlot
  rw [le_max_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hempty : (G.filter fun g => prec g j) = ∅
      · rw [hempty, Finset.sup_empty, Nat.bot_eq_zero] at h
        exact Or.inl (by omega)
      · obtain ⟨g, hg, hmax⟩ := Finset.exists_mem_eq_sup _
          (Finset.nonempty_iff_ne_empty.mpr hempty) (fun g => σ g + 1)
        rw [Finset.mem_filter] at hg
        exact Or.inr ⟨g, hg.1, hg.2, by rw [← hmax]; exact h⟩
  · rintro (h | ⟨g, hg, hprec, hle⟩)
    · exact Or.inl h
    · exact Or.inr (hle.trans (Finset.le_sup (f := fun x => σ x + 1)
        (Finset.mem_filter.mpr ⟨hg, hprec⟩)))

/-- Upper bound characterization of `earliestSlot`. -/
theorem earliestSlot_le_iff {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {G : Finset J} {σ : J → ℕ} {j : J} {t : ℕ} :
    earliestSlot prec I G σ j ≤ t ↔
      I.lo ≤ t ∧ ∀ g ∈ G, prec g j → σ g + 1 ≤ t := by
  unfold earliestSlot
  simp only [max_le_iff, Finset.sup_le_iff, Finset.mem_filter, and_imp]

/-- Lower bound characterization of `latestSlot`. -/
theorem le_latestSlot_iff {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {G : Finset J} {σ : J → ℕ} {j : J} {t : ℕ} :
    t ≤ latestSlot prec I G σ j ↔
      t ≤ I.hi ∧ ∀ g ∈ G, prec j g → t ≤ σ g := by
  classical
  unfold latestSlot
  set S := G.filter fun g => prec j g
  have hfold : ∀ (A : Finset J), t ≤ A.fold min I.hi σ ↔ t ≤ I.hi ∧ ∀ g ∈ A, t ≤ σ g := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.fold_insert ha, le_min_iff, ih]
      simp only [Finset.mem_insert, forall_eq_or_imp]
      tauto
  rw [hfold S]
  simp [S]

/-- Upper bound characterization of `latestSlot`. -/
theorem latestSlot_le_iff {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {G : Finset J} {σ : J → ℕ} {j : J} {t : ℕ} :
    latestSlot prec I G σ j ≤ t ↔
      I.hi ≤ t ∨ ∃ g ∈ G, prec j g ∧ σ g ≤ t := by
  classical
  unfold latestSlot
  set S := G.filter fun g => prec j g
  have hfold : ∀ (A : Finset J), A.fold min I.hi σ ≤ t ↔ I.hi ≤ t ∨ ∃ g ∈ A, σ g ≤ t := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.fold_insert ha, min_le_iff, ih]
      simp only [Finset.mem_insert, exists_eq_or_imp]
      tauto
  rw [hfold S]
  simp only [S, Finset.mem_filter]
  constructor
  · rintro (h | ⟨g, ⟨hg, hprec⟩, hle⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hg, hprec, hle⟩
  · rintro (h | ⟨g, hg, hprec, hle⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, ⟨hg, hprec⟩, hle⟩

/-- `earliestSlot` is monotone in `prec` (when `prec` is transitive). -/
theorem earliestSlot_mono_prec {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    (htrans : IsTrans J prec) {I : TimeInterval} {G : Finset J} {σ : J → ℕ} {u v : J}
    (huv : prec u v) :
    earliestSlot prec I G σ u ≤ earliestSlot prec I G σ v := by
  rw [earliestSlot_le_iff]
  have hv := earliestSlot_le_iff.mp (le_rfl : earliestSlot prec I G σ v ≤ _)
  exact ⟨hv.1, fun g hg hgu => hv.2 g hg (htrans.trans g u v hgu huv)⟩

/-- `latestSlot` is monotone in `prec` (when `prec` is transitive). -/
theorem latestSlot_mono_prec {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    (htrans : IsTrans J prec) {I : TimeInterval} {G : Finset J} {σ : J → ℕ} {u v : J}
    (huv : prec u v) :
    latestSlot prec I G σ u ≤ latestSlot prec I G σ v := by
  rw [le_latestSlot_iff]
  have hu := le_latestSlot_iff.mp (le_rfl : latestSlot prec I G σ u ≤ _)
  exact ⟨hu.1, fun g hg hvg => hu.2 g hg (htrans.trans u v g huv hvg)⟩

/-- Any schedule `s` on `I` agreeing with `σ` on `G` places `j` in `[earliestSlot, latestSlot)`. -/
theorem earliestSlot_le_and_lt_latestSlot {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    {m : ℕ} {I : TimeInterval} {S G : Finset J} {s σ : J → ℕ}
    (hf : IsFeasibleOn m prec I S s) (hGS : G ⊆ S) (hσ : ∀ g ∈ G, s g = σ g)
    {j : J} (hj : j ∈ S) :
    earliestSlot prec I G σ j ≤ s j ∧ s j < latestSlot prec I G σ j := by
  have hjI := hf.slot_mem j hj
  rw [TimeInterval.contains_iff] at hjI
  constructor
  · rw [earliestSlot_le_iff]
    refine ⟨hjI.1, fun g hg hgj => ?_⟩
    rw [← hσ g hg]
    exact hf.prec_le g (hGS hg) j hj hgj
  · suffices s j + 1 ≤ latestSlot prec I G σ j by omega
    rw [le_latestSlot_iff]
    refine ⟨by omega, fun g hg hjg => ?_⟩
    rw [← hσ g hg]
    exact hf.prec_le j hj g (hGS hg) hjg

/-- Job `j` is forced by `(G, σ)` into a nonempty subinterval `seg`. -/
@[expose] def isForcedInto {J : Type*} (prec : J → J → Prop) [DecidableRel prec]
    (I : TimeInterval) (G : Finset J) (σ : J → ℕ) (j : J) (seg : TimeInterval) : Prop :=
  seg.lo < seg.hi ∧ seg.lo ≤ earliestSlot prec I G σ j ∧ latestSlot prec I G σ j ≤ seg.hi

instance {J : Type*} (prec : J → J → Prop) [DecidableRel prec]
    (I : TimeInterval) (G : Finset J) (σ : J → ℕ) (j : J) (seg : TimeInterval) :
    Decidable (isForcedInto prec I G σ j seg) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Bottom jobs forced into the `i`-th segment of partition `P`. -/
def bottomJobsIn {J : Type*} [DecidableEq J] (prec : J → J → Prop) [DecidableRel prec]
    {I : TimeInterval} (P : IntervalPartition I) (G : Finset J) (σ : J → ℕ)
    (Jbar : Finset J) (i : Fin P.numSegs) : Finset J :=
  (Jbar \ G).filter fun j => isForcedInto prec I G σ j (P.seg i)

/-- All bottom jobs in `Jbar \ G` forced into some segment of `P`. -/
def bottomJobs {J : Type*} [DecidableEq J] (prec : J → J → Prop) [DecidableRel prec]
    {I : TimeInterval} (P : IntervalPartition I) (G : Finset J) (σ : J → ℕ)
    (Jbar : Finset J) : Finset J :=
  (Jbar \ G).filter fun j => ∃ i : Fin P.numSegs, isForcedInto prec I G σ j (P.seg i)

/-- Top jobs in `Jbar \ G`: those not forced into any single segment of `P`. -/
def topJobs {J : Type*} [DecidableEq J] (prec : J → J → Prop) [DecidableRel prec]
    {I : TimeInterval} (P : IntervalPartition I) (G : Finset J) (σ : J → ℕ)
    (Jbar : Finset J) : Finset J :=
  (Jbar \ G) \ bottomJobs prec P G σ Jbar

/-- No job can be forced into an empty interval `K.hi ≤ K.lo`. -/
theorem not_isForcedInto_empty {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    {I K : TimeInterval} (hK : K.hi ≤ K.lo) {G : Finset J} {σ : J → ℕ} {j : J} :
    ¬ isForcedInto prec I G σ j K := by
  intro hf
  have := hf.1
  omega

/-- Membership characterization for `bottomJobsIn`. -/
theorem mem_bottomJobsIn {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ : J → ℕ}
    {i : Fin P.numSegs} {j : J} :
    j ∈ bottomJobsIn prec P G σ Jbar i ↔
      j ∈ Jbar \ G ∧ isForcedInto prec I G σ j (P.seg i) := by
  simp [bottomJobsIn]

/-- Membership characterization for `bottomJobs`. -/
theorem mem_bottomJobs {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ : J → ℕ} {j : J} :
    j ∈ bottomJobs prec P G σ Jbar ↔
      j ∈ Jbar \ G ∧ ∃ i : Fin P.numSegs, isForcedInto prec I G σ j (P.seg i) := by
  simp [bottomJobs]

/-- Membership characterization for `topJobs`. -/
theorem mem_topJobs {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ : J → ℕ} {j : J} :
    j ∈ topJobs prec P G σ Jbar ↔
      j ∈ Jbar \ G ∧ j ∉ bottomJobs prec P G σ Jbar := by
  simp [topJobs]

/-- Validity of a candidate guess `(G, σ)` on interval `I` for job set `Jbar`:
`σ` is feasible on `G` inside `I`, and every job `j ∈ Jbar \ G` has a nonempty window
`earliestSlot < latestSlot`. -/
structure IsValidGuess {J : Type*} [DecidableEq J] (m : ℕ) (prec : J → J → Prop)
    [DecidableRel prec] (I : TimeInterval) (G : Finset J) (σ : J → ℕ) (Jbar : Finset J) : Prop
  where
  /-- `σ` is feasible on `G` inside `I`. -/
  guess_feasible : IsFeasibleOn m prec I G σ
  /-- Every non-guessed job has a nonempty precedence window inside `I`. -/
  window_nonempty : ∀ j ∈ Jbar \ G,
    earliestSlot prec I G σ j < latestSlot prec I G σ j

/-- Under a valid guess, a job `j ∈ Jbar \ G` can be forced into at most one segment of `P`. -/
theorem forced_seg_unique {J : Type*} [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J}
    {σ : J → ℕ} (hv : IsValidGuess m prec I G σ Jbar) {j : J} (hj : j ∈ Jbar \ G)
    {i₁ i₂ : Fin P.numSegs}
    (h₁ : isForcedInto prec I G σ j (P.seg i₁))
    (h₂ : isForcedInto prec I G σ j (P.seg i₂)) :
    i₁ = i₂ := by
  have hw := hv.window_nonempty j hj
  simp only [isForcedInto] at h₁ h₂
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := P.seg_hi_le_seg_lo hlt
    omega
  · have := P.seg_hi_le_seg_lo hgt
    omega

/-- Computable segment index assigned to a job `u ∈ G ∪ bottomJobs`: uses `P.findSeg (σ u)`
for `u ∈ G` and the unique forced segment for `u ∈ bottomJobs`. -/
def fixedSegIdx {J : Type*} [DecidableEq J] (prec : J → J → Prop) [DecidableRel prec]
    {I : TimeInterval} (P : IntervalPartition I) (G : Finset J) (σ : J → ℕ) (u : J) :
    Fin P.numSegs :=
  if u ∈ G then P.findSeg (σ u)
  else
    let rec go (i : ℕ) : Fin P.numSegs :=
      if hi : i < P.numSegs then
        if isForcedInto prec I G σ u (P.seg ⟨i, hi⟩) then ⟨i, hi⟩ else go (i + 1)
      else ⟨0, by have := P.len_ge; unfold IntervalPartition.numSegs; omega⟩
    termination_by P.numSegs - i
    go 0

private theorem fixedSegIdx_go_eq {J : Type*} [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J}
    {σ : J → ℕ} (hv : IsValidGuess m prec I G σ Jbar) {u : J} (hu : u ∈ Jbar \ G)
    {k : Fin P.numSegs} (hk : isForcedInto prec I G σ u (P.seg k)) :
    ∀ (i : ℕ), i ≤ k.val → fixedSegIdx.go prec P G σ u i = k := by
  intro i hi
  unfold fixedSegIdx.go
  have hlt : i < P.numSegs := lt_of_le_of_lt hi k.isLt
  simp only [hlt, ↓reduceDIte]
  split_ifs with hf
  · exact forced_seg_unique hv hu hf hk
  · rcases eq_or_lt_of_le hi with rfl | hstrict
    · exact absurd hk hf
    · exact fixedSegIdx_go_eq hv hu hk (i + 1) hstrict
termination_by i => P.numSegs - i

/-- For `u ∈ G`, `fixedSegIdx` returns `P.findSeg (σ u)`. -/
theorem fixedSegIdx_of_mem_guess {J : Type*} [DecidableEq J] {prec : J → J → Prop}
    [DecidableRel prec] {I : TimeInterval} {P : IntervalPartition I} {G : Finset J} {σ : J → ℕ}
    {u : J} (hu : u ∈ G) :
    fixedSegIdx prec P G σ u = P.findSeg (σ u) := by
  simp [fixedSegIdx, hu]

/-- For `u ∈ bottomJobsIn i` under a valid guess, `fixedSegIdx` returns `i`. -/
theorem fixedSegIdx_of_mem_bottomIn {J : Type*} [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J}
    {σ : J → ℕ} (hv : IsValidGuess m prec I G σ Jbar) {i : Fin P.numSegs}
    {u : J} (hu : u ∈ bottomJobsIn prec P G σ Jbar i) :
    fixedSegIdx prec P G σ u = i := by
  rw [bottomJobsIn, Finset.mem_filter] at hu
  have hnotG : u ∉ G := (Finset.mem_sdiff.mp hu.1).2
  simp only [fixedSegIdx, hnotG, ↓reduceIte]
  exact fixedSegIdx_go_eq hv hu.1 hu.2 0 (Nat.zero_le _)

/-- Precedence monotonicity of `fixedSegIdx` on `G ∪ bottomJobs` under a valid guess. -/
theorem fixedSegIdx_le_of_prec {J : Type*} [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] (htrans : IsTrans J prec)
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ : J → ℕ}
    (hv : IsValidGuess m prec I G σ Jbar)
    {u v : J}
    (hu : u ∈ G ∪ bottomJobs prec P G σ Jbar)
    (hvmem : v ∈ G ∪ bottomJobs prec P G σ Jbar)
    (huv : prec u v) :
    (fixedSegIdx prec P G σ u).val ≤ (fixedSegIdx prec P G σ v).val := by
  by_contra hlt
  push Not at hlt
  have hseg : (P.seg (fixedSegIdx prec P G σ v)).hi ≤ (P.seg (fixedSegIdx prec P G σ u)).lo :=
    P.seg_hi_le_seg_lo hlt
  rcases Finset.mem_union.mp hu with huG | huB <;>
    rcases Finset.mem_union.mp hvmem with hvG | hvB
  · have h1 := hv.guess_feasible.prec_le u huG v hvG huv
    have hu_cont := P.seg_findSeg_contains (hv.guess_feasible.slot_mem u huG)
    have hv_cont := P.seg_findSeg_contains (hv.guess_feasible.slot_mem v hvG)
    simp only [TimeInterval.contains_iff] at hu_cont hv_cont
    rw [fixedSegIdx_of_mem_guess huG, fixedSegIdx_of_mem_guess hvG] at hseg
    omega
  · rw [bottomJobs, Finset.mem_filter] at hvB
    obtain ⟨iv, hiv⟩ := hvB.2
    have hiv_eq : fixedSegIdx prec P G σ v = iv :=
      fixedSegIdx_of_mem_bottomIn hv (Finset.mem_filter.mpr ⟨hvB.1, hiv⟩)
    rw [fixedSegIdx_of_mem_guess huG, hiv_eq] at hseg
    have hu_cont := P.seg_findSeg_contains (hv.guess_feasible.slot_mem u huG)
    rw [TimeInterval.contains_iff] at hu_cont
    simp only [isForcedInto] at hiv
    have hlo_v : σ u + 1 ≤ earliestSlot prec I G σ v :=
      le_earliestSlot_iff.mpr (Or.inr ⟨u, huG, huv, le_rfl⟩)
    have hw_v := hv.window_nonempty v hvB.1
    omega
  · rw [bottomJobs, Finset.mem_filter] at huB
    obtain ⟨iu, hiu⟩ := huB.2
    have hiu_eq : fixedSegIdx prec P G σ u = iu :=
      fixedSegIdx_of_mem_bottomIn hv (Finset.mem_filter.mpr ⟨huB.1, hiu⟩)
    rw [hiu_eq, fixedSegIdx_of_mem_guess hvG] at hseg
    have hv_cont := P.seg_findSeg_contains (hv.guess_feasible.slot_mem v hvG)
    rw [TimeInterval.contains_iff] at hv_cont
    simp only [isForcedInto] at hiu
    have hhi_u : latestSlot prec I G σ u ≤ σ v :=
      latestSlot_le_iff.mpr (Or.inr ⟨v, hvG, huv, le_rfl⟩)
    have hw_u := hv.window_nonempty u huB.1
    omega
  · rw [bottomJobs, Finset.mem_filter] at huB hvB
    obtain ⟨iu, hiu⟩ := huB.2
    obtain ⟨iv, hiv⟩ := hvB.2
    have hiu_eq : fixedSegIdx prec P G σ u = iu :=
      fixedSegIdx_of_mem_bottomIn hv (Finset.mem_filter.mpr ⟨huB.1, hiu⟩)
    have hiv_eq : fixedSegIdx prec P G σ v = iv :=
      fixedSegIdx_of_mem_bottomIn hv (Finset.mem_filter.mpr ⟨hvB.1, hiv⟩)
    rw [hiu_eq, hiv_eq] at hseg
    simp only [isForcedInto] at hiu hiv
    have hlo := earliestSlot_mono_prec htrans (I := I) (G := G) (σ := σ) huv
    have hw_v := hv.window_nonempty v hvB.1
    omega

/-- Artificial release date `r_j` of a top job `j`: earliest endpoint `P.seg i .hi` after all
predecessors of `j` in `G ∪ bottomJobs` (or `I.lo` if none; `main.tex:328-332`). -/
def releaseDate {J : Type*} [DecidableEq J] (prec : J → J → Prop) [DecidableRel prec]
    {I : TimeInterval} (P : IntervalPartition I) (G : Finset J) (σ : J → ℕ)
    (Jbar : Finset J) (j : J) : ℕ :=
  max I.lo (((G ∪ bottomJobs prec P G σ Jbar).filter fun u => prec u j).sup
    fun u => (P.seg (fixedSegIdx prec P G σ u)).hi)

/-- Artificial deadline `d_j` of a top job `j`: latest endpoint `P.seg i .lo` before all
successors of `j` in `G ∪ bottomJobs` (or `I.hi` if none; `main.tex:332-335`). -/
def deadline {J : Type*} [DecidableEq J] (prec : J → J → Prop) [DecidableRel prec]
    {I : TimeInterval} (P : IntervalPartition I) (G : Finset J) (σ : J → ℕ)
    (Jbar : Finset J) (j : J) : ℕ :=
  ((G ∪ bottomJobs prec P G σ Jbar).filter fun w => prec j w).fold min I.hi
    fun w => (P.seg (fixedSegIdx prec P G σ w)).lo

/-- `releaseDate j` equals an endpoint in `P.pts`. -/
theorem releaseDate_mem_pts {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} (P : IntervalPartition I) (G Jbar : Finset J) (σ : J → ℕ) (j : J) :
    releaseDate prec P G σ Jbar j ∈ P.pts := by
  unfold releaseDate
  set F := G ∪ bottomJobs prec P G σ Jbar
  by_cases h : (F.filter fun u => prec u j) = ∅
  · rw [h, Finset.sup_empty, Nat.bot_eq_zero, max_eq_left (Nat.zero_le _)]
    have h0 : P.pts[0]'(by have := P.len_ge; omega) = I.lo := P.head_eq
    rw [← h0]
    exact List.getElem_mem _
  · obtain ⟨u, _, hmax⟩ := Finset.exists_mem_eq_sup _
      (Finset.nonempty_iff_ne_empty.mpr h) (fun u => (P.seg (fixedSegIdx prec P G σ u)).hi)
    rw [hmax]
    have hlo := (P.seg_bounds (fixedSegIdx prec P G σ u)).1
    have hle := P.seg_lo_le_hi (fixedSegIdx prec P G σ u)
    rw [max_eq_right (hlo.trans hle)]
    exact List.getElem_mem _

/-- `deadline j` equals an endpoint in `P.pts`. -/
theorem deadline_mem_pts {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} (P : IntervalPartition I) (G Jbar : Finset J) (σ : J → ℕ) (j : J) :
    deadline prec P G σ Jbar j ∈ P.pts := by
  unfold deadline
  set F := G ∪ bottomJobs prec P G σ Jbar
  set S := F.filter fun w => prec j w
  have hfold : ∀ (A : Finset J),
      A.fold min I.hi (fun w => (P.seg (fixedSegIdx prec P G σ w)).lo) ∈ P.pts := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      rw [Finset.fold_empty]
      have hl : P.pts[P.pts.length - 1]'(by have := P.len_ge; omega) = I.hi := P.last_eq
      rw [← hl]
      exact List.getElem_mem _
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases min_cases (P.seg (fixedSegIdx prec P G σ a)).lo
        (s.fold min I.hi fun w => (P.seg (fixedSegIdx prec P G σ w)).lo) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; exact List.getElem_mem _
      · rw [heq]; exact ih
  exact hfold S

/-- `releaseDate` bounds. -/
theorem releaseDate_bounds {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} (P : IntervalPartition I) (G Jbar : Finset J) (σ : J → ℕ) (j : J) :
    I.lo ≤ releaseDate prec P G σ Jbar j ∧ releaseDate prec P G σ Jbar j ≤ I.hi := by
  obtain ⟨a, ha, hmem⟩ := List.getElem_of_mem (releaseDate_mem_pts (prec := prec) P G Jbar σ j)
  rw [← hmem]
  exact P.pts_bounds ha

/-- `deadline` bounds. -/
theorem deadline_bounds {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} (P : IntervalPartition I) (G Jbar : Finset J) (σ : J → ℕ) (j : J) :
    I.lo ≤ deadline prec P G σ Jbar j ∧ deadline prec P G σ Jbar j ≤ I.hi := by
  obtain ⟨a, ha, hmem⟩ := List.getElem_of_mem (deadline_mem_pts (prec := prec) P G Jbar σ j)
  rw [← hmem]
  exact P.pts_bounds ha

/-- Upper bound characterization of `releaseDate`. -/
theorem releaseDate_le_iff {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ : J → ℕ}
    {j : J} {t : ℕ} :
    releaseDate prec P G σ Jbar j ≤ t ↔
      I.lo ≤ t ∧ ∀ u ∈ G ∪ bottomJobs prec P G σ Jbar, prec u j →
        (P.seg (fixedSegIdx prec P G σ u)).hi ≤ t := by
  unfold releaseDate
  simp only [max_le_iff, Finset.sup_le_iff, Finset.mem_filter, and_imp]

/-- Lower bound characterization of `deadline`. -/
theorem le_deadline_iff {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ : J → ℕ}
    {j : J} {t : ℕ} :
    t ≤ deadline prec P G σ Jbar j ↔
      t ≤ I.hi ∧ ∀ w ∈ G ∪ bottomJobs prec P G σ Jbar, prec j w →
        t ≤ (P.seg (fixedSegIdx prec P G σ w)).lo := by
  unfold deadline
  set F := G ∪ bottomJobs prec P G σ Jbar
  set S := F.filter fun w => prec j w
  have hfold : ∀ (A : Finset J),
      t ≤ A.fold min I.hi (fun w => (P.seg (fixedSegIdx prec P G σ w)).lo) ↔
        t ≤ I.hi ∧ ∀ w ∈ A, t ≤ (P.seg (fixedSegIdx prec P G σ w)).lo := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.fold_insert ha, le_min_iff, ih]
      simp only [Finset.mem_insert, forall_eq_or_imp]
      tauto
  rw [hfold S]
  simp [S]

/-- Lower bound witness for `releaseDate`. -/
theorem exists_pred_of_lo_lt_releaseDate {J : Type*} [DecidableEq J] {prec : J → J → Prop}
    [DecidableRel prec] {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J}
    {σ : J → ℕ} {j : J} (hlt : I.lo < releaseDate prec P G σ Jbar j) :
    ∃ u ∈ G ∪ bottomJobs prec P G σ Jbar, prec u j ∧
      (P.seg (fixedSegIdx prec P G σ u)).hi = releaseDate prec P G σ Jbar j := by
  unfold releaseDate at hlt ⊢
  set F := G ∪ bottomJobs prec P G σ Jbar
  by_cases h : (F.filter fun u => prec u j) = ∅
  · rw [h, Finset.sup_empty, Nat.bot_eq_zero, max_eq_left (Nat.zero_le _)] at hlt
    omega
  · obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup _
      (Finset.nonempty_iff_ne_empty.mpr h) (fun u => (P.seg (fixedSegIdx prec P G σ u)).hi)
    have hgt : I.lo < (P.seg (fixedSegIdx prec P G σ u)).hi := by
      have : max I.lo ((F.filter fun u => prec u j).sup fun u =>
          (P.seg (fixedSegIdx prec P G σ u)).hi) =
          max I.lo (P.seg (fixedSegIdx prec P G σ u)).hi := by rw [hmax]
      omega
    have hEq : max I.lo ((F.filter fun u => prec u j).sup fun u =>
        (P.seg (fixedSegIdx prec P G σ u)).hi) = (P.seg (fixedSegIdx prec P G σ u)).hi := by
      rw [hmax, max_eq_right hgt.le]
    rw [Finset.mem_filter] at hu
    exact ⟨u, hu.1, hu.2, hEq.symm⟩

/-- Upper bound witness for `deadline`. -/
theorem exists_succ_of_deadline_lt_hi {J : Type*} [DecidableEq J] {prec : J → J → Prop}
    [DecidableRel prec] {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J}
    {σ : J → ℕ} {j : J} (hlt : deadline prec P G σ Jbar j < I.hi) :
    ∃ w ∈ G ∪ bottomJobs prec P G σ Jbar, prec j w ∧
      (P.seg (fixedSegIdx prec P G σ w)).lo = deadline prec P G σ Jbar j := by
  unfold deadline at hlt ⊢
  set F := G ∪ bottomJobs prec P G σ Jbar
  set S := F.filter fun w => prec j w
  have hfold : ∀ (A : Finset J),
      A.fold min I.hi (fun w => (P.seg (fixedSegIdx prec P G σ w)).lo) < I.hi →
      ∃ w ∈ A, (P.seg (fixedSegIdx prec P G σ w)).lo =
        A.fold min I.hi (fun w => (P.seg (fixedSegIdx prec P G σ w)).lo) := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro h; rw [Finset.fold_empty] at h; omega
    | insert a s ha ih =>
      intro h
      rw [Finset.fold_insert ha] at h ⊢
      rcases min_cases (P.seg (fixedSegIdx prec P G σ a)).lo
        (s.fold min I.hi fun w => (P.seg (fixedSegIdx prec P G σ w)).lo) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]
        exact ⟨a, Finset.mem_insert_self a s, rfl⟩
      · rw [heq] at h ⊢
        obtain ⟨w, hw, hweq⟩ := ih h
        exact ⟨w, Finset.mem_insert_of_mem hw, hweq⟩
  obtain ⟨w, hw, hweq⟩ := hfold S hlt
  rw [Finset.mem_filter] at hw
  exact ⟨w, hw.1, hw.2, hweq⟩

/-- Monotonicity of `releaseDate` along `prec`. -/
theorem releaseDate_mono_prec {J : Type*} [DecidableEq J] {prec : J → J → Prop}
    [DecidableRel prec] (htrans : IsTrans J prec)
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ : J → ℕ}
    {u v : J} (huv : prec u v) :
    releaseDate prec P G σ Jbar u ≤ releaseDate prec P G σ Jbar v := by
  rw [releaseDate_le_iff]
  have hv := releaseDate_le_iff.mp (le_rfl : releaseDate prec P G σ Jbar v ≤ _)
  exact ⟨hv.1, fun x hx hxu => hv.2 x hx (htrans.trans x u v hxu huv)⟩

/-- Monotonicity of `deadline` along `prec`. -/
theorem deadline_mono_prec {J : Type*} [DecidableEq J] {prec : J → J → Prop}
    [DecidableRel prec] (htrans : IsTrans J prec)
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ : J → ℕ}
    {u v : J} (huv : prec u v) :
    deadline prec P G σ Jbar u ≤ deadline prec P G σ Jbar v := by
  rw [le_deadline_iff]
  have hu := le_deadline_iff.mp (le_rfl : deadline prec P G σ Jbar u ≤ _)
  exact ⟨hu.1, fun x hx hvx => hu.2 x hx (htrans.trans u v x huv hvx)⟩

/-- Every top job `j ∈ topJobs` under a valid guess satisfies `r_j ≤ d_j`. -/
theorem releaseDate_le_deadline {J : Type*} [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] (htrans : IsTrans J prec)
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ : J → ℕ}
    (hv : IsValidGuess m prec I G σ Jbar)
    {j : J} (hj : j ∈ topJobs prec P G σ Jbar) :
    releaseDate prec P G σ Jbar j ≤ deadline prec P G σ Jbar j := by
  rw [releaseDate_le_iff]
  refine ⟨(deadline_bounds (prec := prec) P G Jbar σ j).1, fun u hu huj => ?_⟩
  rw [le_deadline_iff]
  refine ⟨(P.seg_bounds (fixedSegIdx prec P G σ u)).2, fun w hw hjw => ?_⟩
  have huw : prec u w := htrans.trans u j w huj hjw
  have hle := fixedSegIdx_le_of_prec htrans hv hu hw huw
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso
    have hj_sdiff : j ∈ Jbar \ G := (Finset.mem_sdiff.mp hj).1
    have hj_notB : j ∉ bottomJobs prec P G σ Jbar := (Finset.mem_sdiff.mp hj).2
    set idx := fixedSegIdx prec P G σ u
    have hidx_w : fixedSegIdx prec P G σ w = idx := Fin.ext heq.symm
    have hlo_j : (P.seg idx).lo ≤ earliestSlot prec I G σ j := by
      rcases Finset.mem_union.mp hu with huG | huB
      · have hcont := P.seg_findSeg_contains (hv.guess_feasible.slot_mem u huG)
        rw [← fixedSegIdx_of_mem_guess (prec := prec) huG] at hcont
        exact hcont.1.trans (Nat.le_succ _ |>.trans (le_earliestSlot_iff.mpr
          (Or.inr ⟨u, huG, huj, le_rfl⟩)))
      · rw [bottomJobs, Finset.mem_filter] at huB
        obtain ⟨iu, hiu⟩ := huB.2
        have hiu_eq : idx = iu :=
          fixedSegIdx_of_mem_bottomIn hv (Finset.mem_filter.mpr ⟨huB.1, hiu⟩)
        rw [hiu_eq]
        exact hiu.2.1.trans (earliestSlot_mono_prec (prec := prec) htrans huj)
    have hhi_j : latestSlot prec I G σ j ≤ (P.seg idx).hi := by
      rcases Finset.mem_union.mp hw with hwG | hwB
      · have hcont := P.seg_findSeg_contains (hv.guess_feasible.slot_mem w hwG)
        rw [← fixedSegIdx_of_mem_guess (prec := prec) hwG, hidx_w] at hcont
        exact (latestSlot_le_iff.mpr (Or.inr ⟨w, hwG, hjw, le_rfl⟩)).trans hcont.2.le
      · rw [bottomJobs, Finset.mem_filter] at hwB
        obtain ⟨iw, hiw⟩ := hwB.2
        have hiw_eq : idx = iw :=
          hidx_w.symm.trans (fixedSegIdx_of_mem_bottomIn hv (Finset.mem_filter.mpr ⟨hwB.1, hiw⟩))
        rw [hiw_eq]
        exact (latestSlot_mono_prec (prec := prec) htrans hjw).trans hiw.2.2
    have hw_j := hv.window_nonempty j hj_sdiff
    have hforced : isForcedInto prec I G σ j (P.seg idx) := ⟨by omega, hlo_j, hhi_j⟩
    exact hj_notB (Finset.mem_filter.mpr ⟨hj_sdiff, idx, hforced⟩)
  · exact P.seg_hi_le_seg_lo hlt

/-- `earliestSlot` only depends on `σ` evaluated on `G`. -/
theorem earliestSlot_congr {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {G : Finset J} {σ₁ σ₂ : J → ℕ}
    (hσ : ∀ g ∈ G, σ₁ g = σ₂ g) (j : J) :
    earliestSlot prec I G σ₁ j = earliestSlot prec I G σ₂ j := by
  unfold earliestSlot
  congr 1
  exact Finset.sup_congr rfl fun g hg => by rw [hσ g (Finset.mem_filter.mp hg).1]

/-- `latestSlot` only depends on `σ` evaluated on `G`. -/
theorem latestSlot_congr {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {G : Finset J} {σ₁ σ₂ : J → ℕ}
    (hσ : ∀ g ∈ G, σ₁ g = σ₂ g) (j : J) :
    latestSlot prec I G σ₁ j = latestSlot prec I G σ₂ j := by
  have hle : ∀ {τ₁ τ₂ : J → ℕ}, (∀ g ∈ G, τ₁ g = τ₂ g) →
      latestSlot prec I G τ₁ j ≤ latestSlot prec I G τ₂ j := by
    intro τ₁ τ₂ hτ
    rw [le_latestSlot_iff]
    have hr := (le_latestSlot_iff (prec := prec) (I := I) (G := G) (σ := τ₁) (j := j)).mp le_rfl
    exact ⟨hr.1, fun g hg hjg => by rw [← hτ g hg]; exact hr.2 g hg hjg⟩
  exact le_antisymm (hle hσ) (hle fun g hg => (hσ g hg).symm)

/-- `isForcedInto` only depends on `σ` evaluated on `G`. -/
theorem isForcedInto_congr {J : Type*} {prec : J → J → Prop} [DecidableRel prec]
    {I seg : TimeInterval} {G : Finset J} {σ₁ σ₂ : J → ℕ}
    (hσ : ∀ g ∈ G, σ₁ g = σ₂ g) (j : J) :
    isForcedInto prec I G σ₁ j seg ↔ isForcedInto prec I G σ₂ j seg := by
  simp only [isForcedInto, earliestSlot_congr hσ, latestSlot_congr hσ]

/-- `IsValidGuess` only depends on `σ` evaluated on `G`. -/
theorem isValidGuess_congr {J : Type*} [DecidableEq J] {m : ℕ} {prec : J → J → Prop}
    [DecidableRel prec] {I : TimeInterval} {G Jbar : Finset J} {σ₁ σ₂ : J → ℕ}
    (hσ : ∀ g ∈ G, σ₁ g = σ₂ g) :
    IsValidGuess m prec I G σ₁ Jbar ↔ IsValidGuess m prec I G σ₂ Jbar := by
  constructor <;> intro hv
  · refine ⟨⟨fun g hg => by rw [← hσ g hg]; exact hv.guess_feasible.slot_mem g hg,
      fun u hu v hv' huv => by
        rw [← hσ u hu, ← hσ v hv']; exact hv.guess_feasible.prec_le u hu v hv' huv,
      fun t => by
        have : (G.filter fun g => σ₂ g = t) = (G.filter fun g => σ₁ g = t) :=
          Finset.filter_congr fun g hg => by rw [hσ g hg]
        rw [this]; exact hv.guess_feasible.card_le t⟩,
      fun j hj => by
        rw [← earliestSlot_congr hσ, ← latestSlot_congr hσ]
        exact hv.window_nonempty j hj⟩
  · have hσ' : ∀ g ∈ G, σ₂ g = σ₁ g := fun g hg => (hσ g hg).symm
    refine ⟨⟨fun g hg => by rw [← hσ' g hg]; exact hv.guess_feasible.slot_mem g hg,
      fun u hu v hv' huv => by
        rw [← hσ' u hu, ← hσ' v hv']; exact hv.guess_feasible.prec_le u hu v hv' huv,
      fun t => by
        have : (G.filter fun g => σ₁ g = t) = (G.filter fun g => σ₂ g = t) :=
          Finset.filter_congr fun g hg => by rw [hσ' g hg]
        rw [this]; exact hv.guess_feasible.card_le t⟩,
      fun j hj => by
        rw [earliestSlot_congr hσ, latestSlot_congr hσ]
        exact hv.window_nonempty j hj⟩

/-- `bottomJobsIn` only depends on `σ` evaluated on `G`. -/
theorem bottomJobsIn_congr {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ₁ σ₂ : J → ℕ}
    (hσ : ∀ g ∈ G, σ₁ g = σ₂ g) (i : Fin P.numSegs) :
    bottomJobsIn prec P G σ₁ Jbar i = bottomJobsIn prec P G σ₂ Jbar i := by
  ext j
  simp only [mem_bottomJobsIn, isForcedInto_congr hσ]

/-- `bottomJobs` only depends on `σ` evaluated on `G`. -/
theorem bottomJobs_congr {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ₁ σ₂ : J → ℕ}
    (hσ : ∀ g ∈ G, σ₁ g = σ₂ g) :
    bottomJobs prec P G σ₁ Jbar = bottomJobs prec P G σ₂ Jbar := by
  ext j
  simp only [mem_bottomJobs, isForcedInto_congr hσ]

/-- `topJobs` only depends on `σ` evaluated on `G`. -/
theorem topJobs_congr {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ₁ σ₂ : J → ℕ}
    (hσ : ∀ g ∈ G, σ₁ g = σ₂ g) :
    topJobs prec P G σ₁ Jbar = topJobs prec P G σ₂ Jbar := by
  simp only [topJobs, bottomJobs_congr hσ]

/-- `fixedSegIdx` only depends on `σ` evaluated on `G`. -/
theorem fixedSegIdx_congr {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G : Finset J} {σ₁ σ₂ : J → ℕ}
    (hσ : ∀ g ∈ G, σ₁ g = σ₂ g) (u : J) :
    fixedSegIdx prec P G σ₁ u = fixedSegIdx prec P G σ₂ u := by
  by_cases hu : u ∈ G
  · simp [fixedSegIdx, hu, hσ u hu]
  · simp only [fixedSegIdx, hu, ↓reduceIte]
    have hgo : ∀ i, fixedSegIdx.go prec P G σ₁ u i = fixedSegIdx.go prec P G σ₂ u i := by
      intro i
      induction hk : P.numSegs - i generalizing i with
      | zero =>
        unfold fixedSegIdx.go
        have : ¬ i < P.numSegs := by omega
        simp [this]
      | succ d ih =>
        unfold fixedSegIdx.go
        have hi : i < P.numSegs := by omega
        simp only [hi, ↓reduceDIte, isForcedInto_congr hσ]
        split_ifs
        · rfl
        · exact ih (i + 1) (by omega)
    exact hgo 0

/-- `releaseDate` only depends on `σ` evaluated on `G`. -/
theorem releaseDate_congr {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ₁ σ₂ : J → ℕ}
    (hσ : ∀ g ∈ G, σ₁ g = σ₂ g) (j : J) :
    releaseDate prec P G σ₁ Jbar j = releaseDate prec P G σ₂ Jbar j := by
  unfold releaseDate
  rw [bottomJobs_congr hσ]
  congr 1
  exact Finset.sup_congr rfl fun u _ => by rw [fixedSegIdx_congr hσ]

/-- `deadline` only depends on `σ` evaluated on `G`. -/
theorem deadline_congr {J : Type*} [DecidableEq J] {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ₁ σ₂ : J → ℕ}
    (hσ : ∀ g ∈ G, σ₁ g = σ₂ g) (j : J) :
    deadline prec P G σ₁ Jbar j = deadline prec P G σ₂ Jbar j := by
  have hle : ∀ {τ₁ τ₂ : J → ℕ}, (∀ g ∈ G, τ₁ g = τ₂ g) →
      deadline prec P G τ₁ Jbar j ≤ deadline prec P G τ₂ Jbar j := by
    intro τ₁ τ₂ hτ
    rw [le_deadline_iff]
    have hr := (le_deadline_iff (prec := prec) (P := P) (G := G) (Jbar := Jbar)
      (σ := τ₁) (j := j)).mp le_rfl
    refine ⟨hr.1, fun w hw hjw => ?_⟩
    rw [← bottomJobs_congr hτ] at hw
    rw [← fixedSegIdx_congr hτ]
    exact hr.2 w hw hjw
  exact le_antisymm (hle hσ) (hle fun g hg => (hσ g hg).symm)

end Classification

end Papers.arxiv_2501_09091
