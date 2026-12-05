module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.PersArenaOps

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shortest-Segment Dominance Reduction and Persistent Sweep (`arXiv:2502.17600`, Section 4)

This module proves the combinatorial dominance reduction and partially persistent sweep-line
invariants underlying **Lemma `lemshortest`** (`main.tex:920-933`), extending Xue et al.
(DCG 2022, Section 3) to arbitrary dimension `d ≥ 1` without general-position assumptions:

1. **Geometric segment predicates**: `segLeft`, `segRight`, `segLen`, `segInSlab`, `segEndpointsIn`.
2. **Dominance reduction**: Given segments sorted by non-decreasing length with endpoint arrays
   `l r : Fin k → ℝ`, the active intervals `(domPrevMax l r i, l i]` induce strictly decreasing
   right endpoints at every query `a` (`domActive_right_strictAnti`), reducing the shortest-segment
   query to a 1D predecessor query (`domActive_min_index`, `domActive_opt_of_pred`).
3. **Partially persistent sweep**: Sweeping across `sweepXs l r` (`length ≤ 2k`) executes at most
   `2k` deletions/insertions (`sweepPrefixOps_length_le`), allocating at most `14k` physical nodes
   in the Sarnak–Tarjan node-copying arena (`sweepFinal_arena_size_le`), with every historical
   snapshot preserved verbatim in the final arena (`sweepState_agree_final`).
-/

public section

namespace Papers.arxiv_2502_17600

/-! ### Part 1: Geometric segment predicates -/

/-- Leftmost first coordinate of a line segment `s(p, q)`. -/
@[expose] def segLeft {d : ℕ} (hd : 0 < d) (e : Sym2 (Point d)) : ℝ :=
  e.lift ⟨fun p q ↦ min (firstCoord hd p) (firstCoord hd q), fun _ _ ↦ min_comm _ _⟩

/-- Rightmost first coordinate of a line segment `s(p, q)`. -/
@[expose] def segRight {d : ℕ} (hd : 0 < d) (e : Sym2 (Point d)) : ℝ :=
  e.lift ⟨fun p q ↦ max (firstCoord hd p) (firstCoord hd q), fun _ _ ↦ max_comm _ _⟩

/-- Euclidean length `‖p - q‖` of a line segment `s(p, q)`. -/
@[expose] noncomputable def segLen {d : ℕ} (e : Sym2 (Point d)) : ℝ :=
  e.lift ⟨fun p q ↦ dist p q, fun p q ↦ dist_comm p q⟩

/-- A line segment lies completely inside the closed vertical slab `⟦H_a, H_b⟧` iff both endpoints
do, equivalently `a ≤ segLeft hd e` and `segRight hd e ≤ b`. -/
@[expose] def segInSlab {d : ℕ} (hd : 0 < d) (e : Sym2 (Point d)) (a b : ℝ) : Prop :=
  a ≤ segLeft hd e ∧ segRight hd e ≤ b

/-- Both endpoints of segment `e` belong to `S`. -/
@[expose] def segEndpointsIn {d : ℕ} (e : Sym2 (Point d)) (S : Finset (Point d)) : Prop :=
  ∀ p ∈ e, p ∈ S

theorem segLeft_mk {d : ℕ} (hd : 0 < d) (p q : Point d) :
    segLeft hd s(p, q) = min (firstCoord hd p) (firstCoord hd q) := rfl

theorem segRight_mk {d : ℕ} (hd : 0 < d) (p q : Point d) :
    segRight hd s(p, q) = max (firstCoord hd p) (firstCoord hd q) := rfl

theorem segLen_mk {d : ℕ} (p q : Point d) : segLen s(p, q) = dist p q := rfl

theorem segInSlab_mk_iff {d : ℕ} (hd : 0 < d) (p q : Point d) (a b : ℝ) :
    segInSlab hd s(p, q) a b ↔ p ∈ verticalSlab hd a b ∧ q ∈ verticalSlab hd a b := by
  simp only [segInSlab, segLeft_mk, segRight_mk, mem_verticalSlab_iff,
    le_min_iff, max_le_iff]
  tauto

/-! ### Part 2: Dominance reduction for sorted segments -/

section Dominance

variable {k : ℕ} (l r : Fin k → ℝ)

/-- Maximum left endpoint among shorter segments `t < i` whose right endpoint satisfies
`r t ≤ r i`. -/
private noncomputable def domPrevMax (i : Fin k) : WithBot ℝ := by
  classical
  exact (Finset.univ.filter fun t : Fin k ↦ t.val < i.val ∧ r t ≤ r i).sup
    fun t ↦ (l t : WithBot ℝ)

/-- Segment `i` is active at left query coordinate `a` iff `a ∈ (domPrevMax l r i, l i]`. -/
def DomActive (a : ℝ) (i : Fin k) : Prop :=
  domPrevMax l r i < (a : WithBot ℝ) ∧ a ≤ l i

/-- Key dominance property: among segments active at `a`, right endpoints are strictly decreasing
in index `i` (hence pairwise distinct even when segments share endpoints). -/
private theorem domActive_right_strictAnti {a : ℝ} {j i : Fin k}
    (hj : DomActive l r a j) (hi : DomActive l r a i) (hlt : j.val < i.val) :
    r i < r j := by
  classical
  by_contra hnot
  have hle : r j ≤ r i := not_lt.mp hnot
  have hmem : j ∈ Finset.univ.filter (fun t : Fin k ↦ t.val < i.val ∧ r t ≤ r i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt, hle⟩
  have hsup : (l j : WithBot ℝ) ≤ domPrevMax l r i := by
    dsimp only [domPrevMax]
    exact Finset.le_sup (f := fun t : Fin k ↦ (l t : WithBot ℝ)) hmem
  have hlt' : (l j : WithBot ℝ) < (a : WithBot ℝ) := lt_of_le_of_lt hsup hi.1
  have hlj : l j < a := WithBot.coe_lt_coe.mp hlt'
  linarith [hj.2]

private theorem domActive_right_inj {a : ℝ} {i j : Fin k}
    (hi : DomActive l r a i) (hj : DomActive l r a j) (heq : r i = r j) : i = j := by
  rcases lt_trichotomy i.val j.val with hlt | heq' | hgt
  · exact absurd heq (ne_of_gt (domActive_right_strictAnti l r hi hj hlt))
  · exact Fin.ext heq'
  · exact absurd heq (ne_of_lt (domActive_right_strictAnti l r hj hi hgt))

/-- Master dominance theorem: the minimum-index segment inside `[a, b]` is active at `a` and
equals the unique active segment maximizing `r i ≤ b`. -/
theorem domActive_min_index {a b : ℝ} (hex : ∃ t : Fin k, a ≤ l t ∧ r t ≤ b) :
    ∃ t₀ : Fin k,
      DomActive l r a t₀ ∧ r t₀ ≤ b ∧
      (∀ t : Fin k, a ≤ l t → r t ≤ b → t₀.val ≤ t.val) ∧
      (∀ i : Fin k, DomActive l r a i → r i ≤ b → r i ≤ r t₀) := by
  classical
  have hexNat : ∃ n : ℕ, ∃ h : n < k, a ≤ l ⟨n, h⟩ ∧ r ⟨n, h⟩ ≤ b := by
    rcases hex with ⟨t, hl, hr⟩; exact ⟨t.val, t.isLt, hl, hr⟩
  set n₀ := Nat.find hexNat
  rcases Nat.find_spec hexNat with ⟨hn₀, hl₀, hr₀⟩
  let t₀ : Fin k := ⟨n₀, hn₀⟩
  have hmin : ∀ t : Fin k, a ≤ l t → r t ≤ b → t₀.val ≤ t.val := fun t hl hr ↦
    Nat.find_min' hexNat ⟨t.isLt, hl, hr⟩
  have hact₀ : DomActive l r a t₀ := by
    refine ⟨?_, hl₀⟩
    dsimp only [domPrevMax]
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe a)]
    intro s hs
    rcases (Finset.mem_filter.mp hs).2 with ⟨hslt, hsr⟩
    have hrs : r s ≤ b := le_trans hsr hr₀
    have hnot_le : ¬ a ≤ l s := fun hla ↦ by
      have := hmin s hla hrs; exact absurd this (not_le.mpr hslt)
    exact WithBot.coe_lt_coe.mpr (lt_of_not_ge hnot_le)
  refine ⟨t₀, hact₀, hr₀, hmin, fun i hi hir ↦ ?_⟩
  have hle_idx : t₀.val ≤ i.val := hmin i hi.2 hir
  rcases eq_or_lt_of_le hle_idx with heq | hlt
  · have : i = t₀ := Fin.ext heq.symm; rw [this]
  · exact le_of_lt (domActive_right_strictAnti l r hact₀ hi hlt)

/-- Converse uniqueness: any active segment `i` maximizing `r i ≤ b` achieves the minimum index
among all segments in `[a, b]`. -/
theorem domActive_opt_of_pred {a b : ℝ} {i : Fin k}
    (hi : DomActive l r a i) (hir : r i ≤ b)
    (hmax : ∀ j : Fin k, DomActive l r a j → r j ≤ b → r j ≤ r i) :
    a ≤ l i ∧ r i ≤ b ∧ ∀ t : Fin k, a ≤ l t → r t ≤ b → i.val ≤ t.val := by
  rcases domActive_min_index l r ⟨i, hi.2, hir⟩ with ⟨t₀, ht₀, hr₀, hmin, hmax₀⟩
  have heq_r : r i = r t₀ := le_antisymm (hmax₀ i hi hir) (hmax t₀ ht₀ hr₀)
  have heq : i = t₀ := domActive_right_inj l r hi ht₀ heq_r
  subst heq
  exact ⟨hi.2, hir, hmin⟩

end Dominance

/-! ### Part 3: Partially persistent sweep-line over sorted endpoints -/

section Sweep

variable {k : ℕ} (l r : Fin k → ℝ)

/-- Indices with non-empty active interval `(domPrevMax l r i, l i]`. -/
private noncomputable def activeIndices : List (Fin k) := by
  classical
  exact (List.finRange k).filter fun i ↦ decide (domPrevMax l r i < (l i : WithBot ℝ))

private theorem mem_activeIndices {i : Fin k} :
    i ∈ activeIndices l r ↔ domPrevMax l r i < (l i : WithBot ℝ) := by
  classical
  simp [activeIndices, List.mem_finRange]

private theorem activeIndices_nodup : (activeIndices l r).Nodup := by
  classical
  exact (List.nodup_finRange k).filter _

private theorem activeIndices_length_le : (activeIndices l r).length ≤ k := by
  classical
  have h := List.length_filter_le
    (fun i : Fin k ↦ decide (domPrevMax l r i < (l i : WithBot ℝ))) (List.finRange k)
  simpa [activeIndices] using h

/-- Raw multiset of finite endpoints of all non-empty active intervals. -/
private noncomputable def rawEndpoints : List ℝ :=
  (activeIndices l r).flatMap fun i ↦
    match domPrevMax l r i with
    | ⊥ => [l i]
    | (p : ℝ) => [p, l i]

private theorem rawEndpoints_length_le : (rawEndpoints l r).length ≤ 2 * k := by
  have h1 : ∀ i ∈ activeIndices l r,
      (match domPrevMax l r i with | ⊥ => [l i] | (p : ℝ) => [p, l i]).length ≤ 2 := by
    intro i _
    cases domPrevMax l r i <;> simp
  have hsum : (rawEndpoints l r).length ≤ 2 * (activeIndices l r).length := by
    dsimp only [rawEndpoints]
    rw [List.length_flatMap]
    have hmap : ∀ L : List (Fin k),
        (∀ i ∈ L,
          (match domPrevMax l r i with | ⊥ => [l i] | (p : ℝ) => [p, l i]).length ≤ 2) →
        (L.map fun i ↦ (match domPrevMax l r i with
          | ⊥ => [l i] | (p : ℝ) => [p, l i]).length).sum ≤ 2 * L.length := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a rest ih =>
        intro h
        have ha := h a (by simp)
        have hr := ih fun x hx ↦ h x (by simp [hx])
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    exact hmap _ h1
  have hlen := activeIndices_length_le l r
  omega

/-- Strictly increasing list of distinct finite active-interval endpoints (`length ≤ 2k`). -/
noncomputable def sweepXs : List ℝ := by
  classical
  exact (rawEndpoints l r).toFinset.sort (· ≤ ·)

theorem sweepXs_pairwise_lt : (sweepXs l r).Pairwise (· < ·) := by
  classical
  have hle : (sweepXs l r).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : (sweepXs l r).Nodup := Finset.sort_nodup _ _
  exact hle.imp_of_mem (by
    intro a b _ _ hab
    exact hab) |>.and hnd |>.imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

private theorem mem_sweepXs {x : ℝ} : x ∈ sweepXs l r ↔ x ∈ rawEndpoints l r := by
  classical
  simp [sweepXs]

theorem sweepXs_length_le : (sweepXs l r).length ≤ 2 * k := by
  classical
  calc (sweepXs l r).length = (rawEndpoints l r).toFinset.card := Finset.length_sort _
    _ ≤ (rawEndpoints l r).length := List.toFinset_card_le _
    _ ≤ 2 * k := rawEndpoints_length_le l r

private theorem left_mem_sweepXs {i : Fin k} (hi : domPrevMax l r i < (l i : WithBot ℝ)) :
    l i ∈ sweepXs l r := by
  rw [mem_sweepXs]
  refine List.mem_flatMap.mpr ⟨i, (mem_activeIndices l r).mpr hi, ?_⟩
  cases domPrevMax l r i <;> simp

private theorem prevMax_mem_sweepXs {i : Fin k} {p : ℝ}
    (hi : domPrevMax l r i < (l i : WithBot ℝ)) (hp : domPrevMax l r i = (p : WithBot ℝ)) :
    p ∈ sweepXs l r := by
  rw [mem_sweepXs]
  refine List.mem_flatMap.mpr ⟨i, (mem_activeIndices l r).mpr hi, ?_⟩
  rw [hp]; simp

/-- Representative query point for sweep region `t ∈ [0, (sweepXs l r).length]`. -/
noncomputable def repA (t : ℕ) : ℝ :=
  if h : t < (sweepXs l r).length then (sweepXs l r)[t]'h
  else if h0 : 0 < (sweepXs l r).length then
    (sweepXs l r)[(sweepXs l r).length - 1]'(by omega) + 1
  else 0

/-- Any query `a` landing in binary-search bucket `t` has the exact same active set as `repA t`. -/
theorem domActive_iff_repA {a : ℝ} {t : ℕ}
    (ht : t ≤ (sweepXs l r).length)
    (hleft : ∀ j (hj : j < t), (sweepXs l r)[j]'(lt_of_lt_of_le hj ht) < a)
    (hright : ∀ j (hj : j < (sweepXs l r).length), t ≤ j → a ≤ (sweepXs l r)[j]'hj)
    (i : Fin k) :
    DomActive l r a i ↔ DomActive l r (repA l r t) i := by
  set xs := sweepXs l r
  have hpw := List.pairwise_iff_getElem.mp (sweepXs_pairwise_lt l r)
  have hcompare : ∀ x ∈ xs, (x < a ↔ x < repA l r t) ∧ (a ≤ x ↔ repA l r t ≤ x) := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
    by_cases hjt : j < t
    · have h1 : xs[j]'hj < a := hleft j hjt
      have h2 : xs[j]'hj < repA l r t := by
        dsimp only [repA]
        split_ifs with hlt h0
        · exact hpw j t hj hlt hjt
        · have hjle : j ≤ xs.length - 1 := by omega
          have hxm : xs.length - 1 < xs.length := by dsimp [xs] at *; omega
          rcases eq_or_lt_of_le hjle with heq | hlt'
          · subst heq; linarith
          · linarith [hpw j (xs.length - 1) hj hxm hlt']
        · omega
      exact ⟨⟨fun _ ↦ h2, fun _ ↦ h1⟩,
        ⟨fun ha ↦ absurd ha (not_le.mpr h1), fun hr' ↦ absurd hr' (not_le.mpr h2)⟩⟩
    · have h1 : a ≤ xs[j]'hj := hright j hj (not_lt.mp hjt)
      have hlt : t < xs.length := by omega
      have hrep : repA l r t = xs[t]'hlt := by dsimp only [repA]; rw [dite_eq_left hlt]
      have h2 : repA l r t ≤ xs[j]'hj := by
        rw [hrep]
        rcases eq_or_lt_of_le (not_lt.mp hjt) with heq | hlt'
        · subst heq; exact le_rfl
        · exact le_of_lt (hpw t j hlt hj hlt')
      exact ⟨⟨fun ha ↦ absurd ha (not_lt.mpr h1), fun hr' ↦ absurd hr' (not_lt.mpr h2)⟩,
        ⟨fun _ ↦ h2, fun _ ↦ h1⟩⟩
  by_cases hnonempty : domPrevMax l r i < (l i : WithBot ℝ)
  · have hli := hcompare (l i) (left_mem_sweepXs l r hnonempty)
    cases hpm : domPrevMax l r i with
    | bot =>
      simp only [DomActive, hpm, WithBot.bot_lt_coe, true_and]
      exact hli.2
    | coe p =>
      have hp := hcompare p (prevMax_mem_sweepXs l r hnonempty hpm)
      simp only [DomActive, hpm, WithBot.coe_lt_coe]
      exact and_congr hp.1 hli.2
  · constructor
    · intro ⟨h1, h2⟩
      exact absurd (lt_of_lt_of_le h1 (WithBot.coe_le_coe.mpr h2)) hnonempty
    · intro ⟨h1, h2⟩
      exact absurd (lt_of_lt_of_le h1 (WithBot.coe_le_coe.mpr h2)) hnonempty

/-- Active set at sweep region `t` as a `Finset (Fin k)`. -/
noncomputable def activeSet (t : ℕ) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i ↦ DomActive l r (repA l r t) i

theorem mem_activeSet {t : ℕ} {i : Fin k} :
    i ∈ activeSet l r t ↔ DomActive l r (repA l r t) i := by
  classical
  simp [activeSet]

/-- Initial insertion batch for segments with `domPrevMax = ⊥`. -/
private noncomputable def initInsIndices : List (Fin k) := by
  classical
  exact (activeIndices l r).filter fun i ↦ decide (domPrevMax l r i = ⊥)

/-- Segments leaving immediately after endpoint `xs[j]` (`l i = xs[j]`). -/
private noncomputable def delIndices (j : Fin (sweepXs l r).length) : List (Fin k) := by
  classical
  exact (activeIndices l r).filter fun i ↦ decide (l i = (sweepXs l r)[j.val]'j.isLt)

/-- Segments entering immediately after endpoint `xs[j]` (`domPrevMax i = ↑xs[j]`). -/
private noncomputable def insIndices (j : Fin (sweepXs l r).length) : List (Fin k) := by
  classical
  exact (activeIndices l r).filter fun i ↦
    decide (domPrevMax l r i = ((sweepXs l r)[j.val]'j.isLt : WithBot ℝ))

private noncomputable def initOps : List PersTreeOp :=
  (initInsIndices l r).map fun i ↦ .insert (r i) i.val

private noncomputable def stepOps (j : Fin (sweepXs l r).length) : List PersTreeOp :=
  ((delIndices l r j).map fun i ↦ .delete (r i)) ++
  ((insIndices l r j).map fun i ↦ .insert (r i) i.val)

/-- Prefix of sweep operations up to and including region `t`. -/
noncomputable def sweepPrefixOps : ℕ → List PersTreeOp
  | 0 => initOps l r
  | t + 1 =>
    sweepPrefixOps t ++
      (if h : t < (sweepXs l r).length then stepOps l r ⟨t, h⟩ else [])

/-- Persistent tree state representing sweep region `t`. -/
noncomputable def sweepState (t : ℕ) : PersTreeState :=
  PersTreeState.empty.applyOps (sweepPrefixOps l r t)

/-- State-to-finset matching predicate for `PersTreeState`. -/
@[expose] def LiveMatches (st : PersTreeState) (A : Finset (Fin k)) : Prop :=
  ∀ (key : ℝ) (val : ℕ),
    (∃ lid, (lid, key, val) ∈ liveLeaves st.tree?) ↔ ∃ i ∈ A, r i = key ∧ i.val = val

private theorem applyOps_delBatch {st : PersTreeState} {A : Finset (Fin k)} {ds : List (Fin k)}
    (hst : PersStateWF st) (hlm : LiveMatches r st A)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, r a = r b → a = b)
    (hnd : ds.Nodup) (hsub : ∀ i ∈ ds, i ∈ A) :
    st.ValidOps (ds.map fun i ↦ .delete (r i)) ∧
    PersStateWF (st.applyOps (ds.map fun i ↦ .delete (r i))) ∧
    LiveMatches r (st.applyOps (ds.map fun i ↦ .delete (r i)))
      (A.filter fun i ↦ i ∉ ds) := by
  classical
  induction ds generalizing st A with
  | nil =>
    refine ⟨trivial, hst, ?_⟩
    simpa using hlm
  | cons d rest ih =>
    rw [List.nodup_cons] at hnd
    have hdA : d ∈ A := hsub d (by simp)
    have hval1 : st.ValidOp (.delete (r d)) := by
      rcases (hlm (r d) d.val).mpr ⟨d, hdA, rfl, rfl⟩ with ⟨lid, hlid⟩
      exact ⟨(lid, r d, d.val), hlid, rfl⟩
    have hstep := st.delete_spec hst hval1
    let st1 := st.delete (r d)
    have hlm1 : LiveMatches r st1 (A.erase d) := by
      intro key val
      constructor
      · rintro ⟨lid, hlid⟩
        have hlid' : (lid, key, val) ∈ removeLeafByKey (r d) (liveLeaves st.tree?) :=
          hstep.2.2.2.1 ▸ hlid
        rcases (mem_removeLeafByKey_iff hst.liveLeaves_pairwise_lt).mp hlid' with ⟨hmem, hne⟩
        rcases (hlm key val).mp ⟨lid, hmem⟩ with ⟨i, hiA, hri, hiv⟩
        refine ⟨i, Finset.mem_erase.mpr ⟨?_, hiA⟩, hri, hiv⟩
        intro heq; subst heq; exact hne hri.symm
      · rintro ⟨i, hiE, hri, hiv⟩
        rcases Finset.mem_erase.mp hiE with ⟨hne, hiA⟩
        rcases (hlm key val).mpr ⟨i, hiA, hri, hiv⟩ with ⟨lid, hlid⟩
        have hne_r : r i ≠ r d := fun h ↦ hne (hinj i hiA d hdA h)
        refine ⟨lid, hstep.2.2.2.1.symm ▸ (mem_removeLeafByKey_iff hst.liveLeaves_pairwise_lt).mpr
          ⟨hlid, hri.symm ▸ hne_r⟩⟩
    have hsub1 : ∀ i ∈ rest, i ∈ A.erase d := fun i hi ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hnd.1 (h ▸ hi), hsub i (by simp [hi])⟩
    have hinj1 : ∀ a ∈ A.erase d, ∀ b ∈ A.erase d, r a = r b → a = b := fun a ha b hb ↦
      hinj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    rcases ih hstep.1 hlm1 hinj1 hnd.2 hsub1 with ⟨hvRest, hwfRest, hlmRest⟩
    refine ⟨⟨hval1, hvRest⟩, hwfRest, ?_⟩
    have hset : (A.erase d).filter (fun i ↦ i ∉ rest) = A.filter (fun i ↦ i ∉ d :: rest) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]; tauto
    rw [← hset]
    exact hlmRest

private theorem applyOps_insBatch {st : PersTreeState} {A : Finset (Fin k)} {is : List (Fin k)}
    (hst : PersStateWF st) (hlm : LiveMatches r st A)
    (hnd : is.Nodup)
    (hdisj : ∀ i ∈ is, i ∉ A)
    (hinj : ∀ a ∈ A ∪ is.toFinset, ∀ b ∈ A ∪ is.toFinset, r a = r b → a = b) :
    st.ValidOps (is.map fun i ↦ .insert (r i) i.val) ∧
    PersStateWF (st.applyOps (is.map fun i ↦ .insert (r i) i.val)) ∧
    LiveMatches r (st.applyOps (is.map fun i ↦ .insert (r i) i.val))
      (A ∪ is.toFinset) := by
  classical
  induction is generalizing st A with
  | nil =>
    refine ⟨trivial, hst, ?_⟩
    simpa using hlm
  | cons d rest ih =>
    rw [List.nodup_cons] at hnd
    have hdNotA : d ∉ A := hdisj d (by simp)
    have hdU : d ∈ A ∪ (d :: rest).toFinset := by simp
    have hval1 : st.ValidOp (.insert (r d) d.val) := by
      intro ⟨lid, key, val⟩ hlid heq
      dsimp only at heq
      rcases (hlm key val).mp ⟨lid, hlid⟩ with ⟨i, hiA, hri, _⟩
      have hiU : i ∈ A ∪ (d :: rest).toFinset := Finset.mem_union_left _ hiA
      have hEq : i = d := hinj i hiU d hdU (hri.trans heq)
      exact hdNotA (hEq ▸ hiA)
    have hstep := st.insert_spec (val := d.val) hst hval1
    let st1 := st.insert (r d) d.val
    have hlm1 : LiveMatches r st1 (insert d A) := by
      intro key val
      constructor
      · rintro ⟨lid, hlid⟩
        have hlid' : (lid, key, val) ∈ insertLeafSorted (st.nextId, r d, d.val)
            (liveLeaves st.tree?) := hstep.2.2.2.1 ▸ hlid
        rcases mem_insertLeafSorted_iff.mp hlid' with heq | hmem
        · rcases Prod.mk.inj heq with ⟨_, heq2⟩
          rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          exact ⟨d, Finset.mem_insert_self d A, rfl, rfl⟩
        · rcases (hlm key val).mp ⟨lid, hmem⟩ with ⟨i, hiA, hri, hiv⟩
          exact ⟨i, Finset.mem_insert_of_mem hiA, hri, hiv⟩
      · rintro ⟨i, hiI, hri, hiv⟩
        rcases Finset.mem_insert.mp hiI with rfl | hiA
        · refine ⟨st.nextId, hstep.2.2.2.1.symm ▸ mem_insertLeafSorted_iff.mpr ?_⟩
          exact Or.inl (by rw [hri, hiv])
        · rcases (hlm key val).mpr ⟨i, hiA, hri, hiv⟩ with ⟨lid, hlid⟩
          exact ⟨lid, hstep.2.2.2.1.symm ▸ mem_insertLeafSorted_iff.mpr (Or.inr hlid)⟩
    have hunion : insert d A ∪ rest.toFinset = A ∪ (d :: rest).toFinset := by
      ext i; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    have hdisj1 : ∀ i ∈ rest, i ∉ insert d A := fun i hi hm ↦ by
      rcases Finset.mem_insert.mp hm with rfl | hiA
      · exact hnd.1 hi
      · exact hdisj i (by simp [hi]) hiA
    rcases ih hstep.1 hlm1 hnd.2 hdisj1 (hunion.symm ▸ hinj) with ⟨hvRest, hwfRest, hlmRest⟩
    refine ⟨⟨hval1, hvRest⟩, hwfRest, ?_⟩
    rw [← hunion]
    exact hlmRest

/-- Inductive correctness of the sweep: for every `t ≤ (sweepXs l r).length`, the sweep operations
are valid, the state is well-formed, and its live leaves match `activeSet l r t`. -/
theorem sweepState_spec (t : ℕ) (ht : t ≤ (sweepXs l r).length) :
    PersTreeState.empty.ValidOps (sweepPrefixOps l r t) ∧
    PersStateWF (sweepState l r t) ∧
    LiveMatches r (sweepState l r t) (activeSet l r t) := by
  classical
  set xs := sweepXs l r
  have hpw := List.pairwise_iff_getElem.mp (sweepXs_pairwise_lt l r)
  induction t with
  | zero =>
    have hset0 : (∅ : Finset (Fin k)) ∪ (initInsIndices l r).toFinset = activeSet l r 0 := by
      ext i
      simp only [Finset.empty_union, List.mem_toFinset, initInsIndices, List.mem_filter,
        mem_activeIndices, decide_eq_true_eq, mem_activeSet, DomActive]
      constructor
      · rintro ⟨hlt, hbot⟩
        refine ⟨by rw [hbot]; exact WithBot.bot_lt_coe _, ?_⟩
        have hli_mem : l i ∈ xs := left_mem_sweepXs l r hlt
        rcases List.getElem_of_mem hli_mem with ⟨j, hj, hjEq⟩
        have h0 : 0 < xs.length := by omega
        have hrep : repA l r 0 = xs[0]'h0 := by dsimp only [repA]; rw [dite_eq_left h0]
        rw [hrep, ← hjEq]
        cases j with
        | zero => exact le_rfl
        | succ j' => exact le_of_lt (hpw 0 (j' + 1) h0 hj (by omega))
      · rintro ⟨hpm, hle⟩
        refine ⟨lt_of_lt_of_le hpm (WithBot.coe_le_coe.mpr hle), ?_⟩
        cases hpm_eq : domPrevMax l r i with
        | bot => rfl
        | coe p =>
          exfalso
          have hpm_lt : domPrevMax l r i < (l i : WithBot ℝ) :=
            lt_of_lt_of_le hpm (WithBot.coe_le_coe.mpr hle)
          have hp_mem : p ∈ xs := prevMax_mem_sweepXs l r hpm_lt hpm_eq
          rcases List.getElem_of_mem hp_mem with ⟨j, hj, hjEq⟩
          have h0 : 0 < xs.length := by omega
          have hrep : repA l r 0 = xs[0]'h0 := by dsimp only [repA]; rw [dite_eq_left h0]
          rw [hpm_eq, hrep, WithBot.coe_lt_coe, ← hjEq] at hpm
          cases j with
          | zero => exact lt_irrefl _ hpm
          | succ j' => exact lt_asymm hpm (hpw 0 (j' + 1) h0 hj (by omega))
    have hlm0 : LiveMatches r PersTreeState.empty ∅ := by
      intro key val; simp
    have hinj0 : ∀ a ∈ (∅ : Finset (Fin k)) ∪ (initInsIndices l r).toFinset,
        ∀ b ∈ (∅ : Finset (Fin k)) ∪ (initInsIndices l r).toFinset, r a = r b → a = b := by
      rw [hset0]
      intro a ha b hb
      exact domActive_right_inj l r ((mem_activeSet l r).mp ha) ((mem_activeSet l r).mp hb)
    have hnd0 : (initInsIndices l r).Nodup := (activeIndices_nodup l r).filter _
    have hb := applyOps_insBatch r PersTreeState.wf_empty hlm0 hnd0 (fun _ _ h ↦ by simp at h) hinj0
    rw [hset0] at hb
    exact hb
  | succ t' ih =>
    have ht'_lt : t' < xs.length := by omega
    rcases ih (by omega) with ⟨hv0, hwf0, hlm0⟩
    let j : Fin xs.length := ⟨t', ht'_lt⟩
    have hrep_t' : repA l r t' = xs[t']'ht'_lt := by
      dsimp only [repA]; rw [dite_eq_left ht'_lt]
    -- Step 1: deletions at `xs[t']`.
    have hdel_sub : ∀ i ∈ delIndices l r j, i ∈ activeSet l r t' := by
      intro i hi
      simp only [delIndices, List.mem_filter, mem_activeIndices, decide_eq_true_eq] at hi
      rw [mem_activeSet]
      exact ⟨by rw [hrep_t', ← hi.2]; exact hi.1, by rw [hrep_t', hi.2]⟩
    have hinj_t' : ∀ a ∈ activeSet l r t', ∀ b ∈ activeSet l r t', r a = r b → a = b :=
      fun a ha b hb ↦
        domActive_right_inj l r ((mem_activeSet l r).mp ha) ((mem_activeSet l r).mp hb)
    have hdel :=
      applyOps_delBatch r hwf0 hlm0 hinj_t' ((activeIndices_nodup l r).filter _) hdel_sub
    set A_mid := (activeSet l r t').filter fun i ↦ i ∉ delIndices l r j
    -- Step 2: insertions at `xs[t']`.
    have hrep_next_gt : xs[t']'ht'_lt < repA l r (t' + 1) := by
      dsimp only [repA]
      split_ifs with hlt h0
      · exact hpw t' (t' + 1) ht'_lt hlt (by omega)
      · have hEq : t' = xs.length - 1 := by dsimp [xs] at *; omega
        subst hEq; linarith
      · exfalso; dsimp [xs] at *; omega
    have hrep_next_le : ∀ u (hu : u < xs.length), t' + 1 ≤ u → repA l r (t' + 1) ≤ xs[u]'hu := by
      intro u hu htu
      have hlt : t' + 1 < xs.length := by omega
      dsimp only [repA]; rw [dite_eq_left hlt]
      rcases eq_or_lt_of_le htu with rfl | hlt'
      · exact le_rfl
      · exact le_of_lt (hpw (t' + 1) u hlt hu hlt')
    have hins_disj : ∀ i ∈ insIndices l r j, i ∉ A_mid := by
      intro i hi hmem
      simp only [insIndices, List.mem_filter, mem_activeIndices, decide_eq_true_eq] at hi
      have hact := (mem_activeSet l r).mp (Finset.mem_filter.mp hmem).1
      dsimp only [DomActive] at hact
      rw [hi.2, hrep_t', WithBot.coe_lt_coe] at hact
      exact lt_irrefl _ hact.1
    have hset_eq : A_mid ∪ (insIndices l r j).toFinset = activeSet l r (t' + 1) := by
      ext i
      simp only [A_mid, Finset.mem_union, Finset.mem_filter, mem_activeSet, List.mem_toFinset,
        delIndices, insIndices, List.mem_filter, mem_activeIndices, decide_eq_true_eq]
      constructor
      · rintro (⟨hact, hnotdel⟩ | ⟨hlt, hpm⟩)
        · have hne : l i ≠ xs[t']'ht'_lt := fun heq ↦
            hnotdel ⟨lt_of_lt_of_le hact.1 (WithBot.coe_le_coe.mpr hact.2), heq⟩
          have hli_gt : xs[t']'ht'_lt < l i := lt_of_le_of_ne (hrep_t' ▸ hact.2) hne.symm
          have hli_mem : l i ∈ xs :=
            left_mem_sweepXs l r (lt_of_lt_of_le hact.1 (WithBot.coe_le_coe.mpr hact.2))
          rcases List.getElem_of_mem hli_mem with ⟨u, hu, huEq⟩
          have hu_gt : t' + 1 ≤ u := by
            by_contra hlt_u
            rcases eq_or_lt_of_le (by omega : u ≤ t') with rfl | hlt'
            · rw [huEq] at hli_gt; exact lt_irrefl _ hli_gt
            · rw [← huEq] at hli_gt; exact lt_asymm hli_gt (hpw u t' hu ht'_lt hlt')
          exact ⟨lt_trans hact.1 (WithBot.coe_lt_coe.mpr (hrep_t'.symm ▸ hrep_next_gt)),
            huEq ▸ hrep_next_le u hu hu_gt⟩
        · have hli_mem : l i ∈ xs := left_mem_sweepXs l r hlt
          rcases List.getElem_of_mem hli_mem with ⟨u, hu, huEq⟩
          have hli_gt : xs[t']'ht'_lt < l i := by
            rw [hpm, WithBot.coe_lt_coe] at hlt; exact hlt
          have hu_gt : t' + 1 ≤ u := by
            by_contra hlt_u
            rcases eq_or_lt_of_le (by omega : u ≤ t') with rfl | hlt'
            · rw [huEq] at hli_gt; exact lt_irrefl _ hli_gt
            · rw [← huEq] at hli_gt; exact lt_asymm hli_gt (hpw u t' hu ht'_lt hlt')
          exact ⟨by rw [hpm]; exact WithBot.coe_lt_coe.mpr hrep_next_gt,
            huEq ▸ hrep_next_le u hu hu_gt⟩
      · intro hact
        have hlt : domPrevMax l r i < (l i : WithBot ℝ) :=
          lt_of_lt_of_le hact.1 (WithBot.coe_le_coe.mpr hact.2)
        have hli_gt : xs[t']'ht'_lt < l i := lt_of_lt_of_le hrep_next_gt hact.2
        cases hpm : domPrevMax l r i with
        | bot =>
          left
          refine ⟨⟨by rw [hpm]; exact WithBot.bot_lt_coe _, le_of_lt (hrep_t'.symm ▸ hli_gt)⟩,
            fun ⟨_, heq⟩ ↦ ne_of_gt hli_gt heq⟩
        | coe p =>
          have hp_mem : p ∈ xs := prevMax_mem_sweepXs l r hlt hpm
          rcases List.getElem_of_mem hp_mem with ⟨u, hu, huEq⟩
          have hu_le : u ≤ t' := by
            by_contra hgt_u
            have hle_u := hrep_next_le u hu (by omega)
            rw [huEq] at hle_u
            dsimp only [DomActive] at hact
            rw [hpm, WithBot.coe_lt_coe] at hact
            linarith [hact.1]
          rcases eq_or_lt_of_le hu_le with rfl | hlt_u
          · exact Or.inr ⟨hpm ▸ hlt, by rw [huEq]⟩
          · left
            refine ⟨⟨by
                rw [hpm, hrep_t', WithBot.coe_lt_coe, ← huEq]; exact hpw u t' hu ht'_lt hlt_u,
              le_of_lt (hrep_t'.symm ▸ hli_gt)⟩, fun ⟨_, heq⟩ ↦ ne_of_gt hli_gt heq⟩
    have hinj_next : ∀ a ∈ A_mid ∪ (insIndices l r j).toFinset,
        ∀ b ∈ A_mid ∪ (insIndices l r j).toFinset, r a = r b → a = b := by
      rw [hset_eq]
      intro a ha b hb
      exact domActive_right_inj l r ((mem_activeSet l r).mp ha) ((mem_activeSet l r).mp hb)
    have hins := applyOps_insBatch r hdel.2.1 hdel.2.2 ((activeIndices_nodup l r).filter _)
      hins_disj hinj_next
    have hlm_next : LiveMatches r
        (((sweepState l r t').applyOps ((delIndices l r j).map fun i ↦ .delete (r i))).applyOps
          ((insIndices l r j).map fun i ↦ .insert (r i) i.val))
        (activeSet l r (t' + 1)) := by
      have h := hins.2.2
      change LiveMatches r _ (A_mid ∪ (insIndices l r j).toFinset) at h
      rwa [hset_eq] at h
    have hstep_eq : sweepPrefixOps l r (t' + 1) =
        sweepPrefixOps l r t' ++
          ((delIndices l r j).map fun i ↦ .delete (r i)) ++
          ((insIndices l r j).map fun i ↦ .insert (r i) i.val) := by
      have ht'_lt' : t' < (sweepXs l r).length := ht'_lt
      rw [sweepPrefixOps, dite_eq_left ht'_lt', stepOps, ← List.append_assoc]
    have hvalid_all : PersTreeState.empty.ValidOps (sweepPrefixOps l r (t' + 1)) := by
      rw [hstep_eq, PersTreeState.validOps_append, PersTreeState.validOps_append]
      exact ⟨⟨hv0, hdel.1⟩, by rw [PersTreeState.applyOps_append]; exact hins.1⟩
    have hstate_eq : sweepState l r (t' + 1) =
        ((sweepState l r t').applyOps ((delIndices l r j).map fun i ↦ .delete (r i))).applyOps
          ((insIndices l r j).map fun i ↦ .insert (r i) i.val) := by
      simp only [sweepState, hstep_eq, PersTreeState.applyOps_append]
    exact ⟨hvalid_all, hstate_eq ▸ hins.2.1, hstate_eq ▸ hlm_next⟩

/-- Total number of persistent-tree operations across the entire sweep is at most `2k`. -/
private theorem sweepPrefixOps_length_le :
    (sweepPrefixOps l r (sweepXs l r).length).length ≤ 2 * k := by
  classical
  set xs := sweepXs l r
  have hpw := List.pairwise_iff_getElem.mp (sweepXs_pairwise_lt l r)
  have hxs_inj :
      ∀ (j₁ j₂ : Fin xs.length), xs[j₁.val]'j₁.isLt = xs[j₂.val]'j₂.isLt → j₁ = j₂ := by
    intro j₁ j₂ heq
    rcases lt_trichotomy j₁.val j₂.val with hlt | heq' | hgt
    · exact absurd heq (ne_of_lt (hpw j₁.val j₂.val j₁.isLt j₂.isLt hlt))
    · exact Fin.ext heq'
    · exact absurd heq (ne_of_gt (hpw j₂.val j₁.val j₂.isLt j₁.isLt hgt))
  have hlen_rec : ∀ t (ht : t ≤ xs.length),
      (sweepPrefixOps l r t).length =
        (initInsIndices l r).length +
        ∑ j ∈ (Finset.univ : Finset (Fin xs.length)).filter (fun j ↦ j.val < t),
          ((delIndices l r j).length + (insIndices l r j).length) := by
    intro t ht
    induction t with
    | zero => simp [sweepPrefixOps, initOps]
    | succ t' ih =>
      have ht'_lt : t' < xs.length := by omega
      have hfilt :
          ((Finset.univ : Finset (Fin xs.length)).filter fun j ↦ j.val < t' + 1) =
          insert ⟨t', ht'_lt⟩
            ((Finset.univ : Finset (Fin xs.length)).filter fun j ↦ j.val < t') := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp)]
      have ht'_lt' : t' < (sweepXs l r).length := ht'_lt
      rw [sweepPrefixOps, dite_eq_left ht'_lt', List.length_append, stepOps, List.length_append,
        List.length_map, List.length_map, ih (by omega)]
      omega
  have hfull := hlen_rec xs.length le_rfl
  have huniv : ((Finset.univ : Finset (Fin xs.length)).filter fun j ↦ j.val < xs.length) =
      Finset.univ := by ext j; simp
  rw [huniv, Finset.sum_add_distrib] at hfull
  have hdel_sum :
      (∑ j : Fin xs.length, (delIndices l r j).length) ≤ (activeIndices l r).length := by
    have hcard_each : ∀ j : Fin xs.length,
        (delIndices l r j).length =
          ((activeIndices l r).toFinset.filter fun i ↦ l i = xs[j.val]'j.isLt).card := by
      intro j
      dsimp only [delIndices]
      rw [← List.toFinset_card_of_nodup ((activeIndices_nodup l r).filter _)]
      congr 1; ext i; simp [xs]
    simp_rw [hcard_each]
    rw [← Finset.card_biUnion]
    · calc (Finset.univ.biUnion fun j : Fin xs.length ↦
            (activeIndices l r).toFinset.filter fun i ↦ l i = xs[j.val]'j.isLt).card
          ≤ (activeIndices l r).toFinset.card := Finset.card_le_card (by
            intro i hi
            rcases Finset.mem_biUnion.mp hi with ⟨j, _, hj⟩
            exact (Finset.mem_filter.mp hj).1)
        _ ≤ (activeIndices l r).length := List.toFinset_card_le _
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      exact hne (hxs_inj j₁ j₂ (h1.symm.trans h2))
  have hins_sum :
      (initInsIndices l r).length + (∑ j : Fin xs.length, (insIndices l r j).length) ≤
        (activeIndices l r).length := by
    let S0 : Finset (Fin k) := (activeIndices l r).toFinset.filter fun i ↦ domPrevMax l r i = ⊥
    let Sj (j : Fin xs.length) : Finset (Fin k) :=
      (activeIndices l r).toFinset.filter fun i ↦
        domPrevMax l r i = (xs[j.val]'j.isLt : WithBot ℝ)
    have h0 : (initInsIndices l r).length = S0.card := by
      dsimp only [initInsIndices]
      rw [← List.toFinset_card_of_nodup ((activeIndices_nodup l r).filter _)]
      congr 1; ext i; simp [S0]
    have hj_eq : ∀ j : Fin xs.length, (insIndices l r j).length = (Sj j).card := by
      intro j
      dsimp only [insIndices]
      rw [← List.toFinset_card_of_nodup ((activeIndices_nodup l r).filter _)]
      congr 1; ext i; simp [Sj, xs]
    rw [h0]; simp_rw [hj_eq]
    have hdisj_j :
        ((Finset.univ : Finset (Fin xs.length)) : Set (Fin xs.length)).PairwiseDisjoint Sj := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      exact hne (hxs_inj j₁ j₂ (WithBot.coe_inj.mp (h1.symm.trans h2)))
    rw [← Finset.card_biUnion hdisj_j]
    have hdisj0 : Disjoint S0 (Finset.univ.biUnion Sj) := by
      rw [Finset.disjoint_left]
      intro i hi0 hiU
      have h1 := (Finset.mem_filter.mp hi0).2
      rcases Finset.mem_biUnion.mp hiU with ⟨j, _, hj⟩
      have h2 := (Finset.mem_filter.mp hj).2
      rw [h1] at h2; cases h2
    rw [← Finset.card_union_of_disjoint hdisj0]
    calc (S0 ∪ Finset.univ.biUnion Sj).card
        ≤ (activeIndices l r).toFinset.card := Finset.card_le_card (by
          intro i hi
          rcases Finset.mem_union.mp hi with hi0 | hiU
          · exact (Finset.mem_filter.mp hi0).1
          · rcases Finset.mem_biUnion.mp hiU with ⟨j, _, hj⟩
            exact (Finset.mem_filter.mp hj).1)
      _ ≤ (activeIndices l r).length := List.toFinset_card_le _
  have hact_le := activeIndices_length_le l r
  omega

/-- The final persistent arena allocates at most `14 * k` physical nodes (`7 * 2k`). -/
theorem sweepFinal_arena_size_le :
    (sweepState l r (sweepXs l r).length).arena.size ≤ 14 * k := by
  have hspec := PersTreeState.applyOps_spec PersTreeState.wf_empty
    (sweepState_spec l r (sweepXs l r).length le_rfl).1
  have hlen := sweepPrefixOps_length_le l r
  have hpot := hspec.2.2.2.2
  have h0 : PersTreeState.empty.arena.size = 0 := rfl
  have h1 : arenaPot PersTreeState.empty.tree? PersTreeState.empty.arena
      PersTreeState.empty.physOf = 0 := rfl
  have h2 : treePot PersTreeState.empty.tree? = 0 := rfl
  dsimp only [sweepState]
  omega

/-- Every intermediate sweep snapshot `t ≤ m` agrees with `finalState` on `readPayload curVer`. -/
theorem sweepState_agree_final (t : ℕ) (ht : t ≤ (sweepXs l r).length) :
    (sweepState l r t).arena.size ≤ (sweepState l r (sweepXs l r).length).arena.size ∧
    ∀ p < (sweepState l r t).arena.size,
      ((sweepState l r (sweepXs l r).length).arena.node p).readPayload
        (sweepState l r t).curVer =
      ((sweepState l r t).arena.node p).readPayload (sweepState l r t).curVer := by
  have hprefix : ∃ suff : List PersTreeOp,
      sweepPrefixOps l r (sweepXs l r).length = sweepPrefixOps l r t ++ suff := by
    have haux : ∀ n : ℕ, ∃ suff : List PersTreeOp,
        sweepPrefixOps l r (t + n) = sweepPrefixOps l r t ++ suff := by
      intro n
      induction n with
      | zero => exact ⟨[], by simp⟩
      | succ n' ih =>
        rcases ih with ⟨suff, hsuff⟩
        refine ⟨suff ++ (if h : t + n' < (sweepXs l r).length
          then stepOps l r ⟨t + n', h⟩ else []), ?_⟩
        rw [show t + (n' + 1) = (t + n') + 1 by omega, sweepPrefixOps, hsuff, List.append_assoc]
    simpa [Nat.add_sub_cancel' ht] using haux ((sweepXs l r).length - t)
  rcases hprefix with ⟨suff, hsuff⟩
  have hval_all := (sweepState_spec l r (sweepXs l r).length le_rfl).1
  rw [hsuff, PersTreeState.validOps_append] at hval_all
  have hwf_t := (sweepState_spec l r t ht).2.1
  have hspec := PersTreeState.applyOps_spec hwf_t hval_all.2
  have hfin_eq : sweepState l r (sweepXs l r).length = (sweepState l r t).applyOps suff := by
    simp only [sweepState, hsuff, PersTreeState.applyOps_append]
  rw [hfin_eq]
  exact ⟨hspec.2.2.1, fun p hp ↦ hspec.2.2.2.1 p hp _ le_rfl⟩

end Sweep

end Papers.arxiv_2502_17600
