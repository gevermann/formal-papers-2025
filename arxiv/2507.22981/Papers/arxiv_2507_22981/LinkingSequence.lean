module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Keppeler, Malin Sjodahl, Bernanda
   Telalovic, "An $N$-independent tensor decomposition for SU($N$)", arXiv:2507.22981 (v1),
   https://arxiv.org/abs/2507.22981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22981.FixedPair
public import Papers.arxiv_2507_22981.AppendixC

/-!
# Linking Sequence and Purple-Row Rank Shift

This module formalizes Appendix D, Figure 1, and
Steps 3–4 of Algorithm 5 of *An $N$-independent tensor
decomposition for $\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by Stefan Keppeler, Malin Sjodahl,
and Bernanda Telalovic under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.linkingMinShift` and `linkingMinShiftOn`: minimum number of `0`s
  needed at the separating bar of a linking sequence `(L | R)`.
* `Papers.arxiv_2507_22981.dominates_append_replicate_zero_iff` and
  `dominates_append_replicate_iff`: exact admissibility characterization for inserting purple
  rows at the separating bar.
* `Papers.arxiv_2507_22981.transBarHeight`, `transOrdHeight`, `transMinRank`, `linkBarRow`,
  `linkOrdRow`, `linkingLeft`, `linkingRight`, `linkingSeq`: row-wise linking sequence of a
  transition `(P_prev, P_mid, P_after1)`.
* `Papers.arxiv_2507_22981.flatMap_col_reverse_row_eq_of_antitone`: antitone row-to-column
  reordering identity.
* `Papers.arxiv_2507_22981.rowCount_bound_of_dominates_twoStepColWord` and
  `rowCount_bound_of_dominates_linkingSeq`: row-count bound `r_b + r_o ≤ N` at the transition.
* Concrete benchmarks for Appendix D eqs. (D.1)–(D.3).

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`):
  - Section 6, Algorithm 5, Steps 3–4.
  - Appendix D, Figure 1, and eqs. (D.1)–(D.3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22981

open Finset TauCeti

/-! ### Purple-row shift and `linkingMinShift` -/

/-- Minimum number of additional `x` letters needed between `L` and `R` so that
`Dominates x y (L ++ List.replicate k x ++ R)` holds when `Dominates x y L` and `x ≠ y`. -/
def linkingMinShiftOn {α : Type*} [DecidableEq α] (x y : α) (L R : List α) : ℕ :=
  ((List.range (R.length + 1)).map fun n ↦
    (R.take n).count y - (R.take n).count x - (L.count x - L.count y)).foldr max 0

theorem linkingMinShiftOn_def {α : Type*} [DecidableEq α] (x y : α) (L R : List α) :
    linkingMinShiftOn x y L R = ((List.range (R.length + 1)).map fun n ↦
      (R.take n).count y - (R.take n).count x - (L.count x - L.count y)).foldr max 0 := by
  rfl

/-- Minimum number of additional `0`s needed at the separating bar of `(L | R)` so that
`Dominates 0 1 (L ++ List.replicate k 0 ++ R)` holds. -/
def linkingMinShift (L R : List ℕ) : ℕ :=
  ((List.range (R.length + 1)).map fun n ↦
    (R.take n).count 1 - (R.take n).count 0 - (L.count 0 - L.count 1)).foldr max 0

theorem linkingMinShift_def (L R : List ℕ) :
    linkingMinShift L R = ((List.range (R.length + 1)).map fun n ↦
      (R.take n).count 1 - (R.take n).count 0 - (L.count 0 - L.count 1)).foldr max 0 := by
  rfl

theorem linkingMinShift_eq_on (L R : List ℕ) :
    linkingMinShift L R = linkingMinShiftOn (0 : ℕ) 1 L R := by rfl

private theorem foldr_max_zero_le_iff {l : List ℕ} {k : ℕ} :
    l.foldr max 0 ≤ k ↔ ∀ a ∈ l, a ≤ k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

private theorem prefix_append_iff {α : Type*} {A B p : List α} :
    p <+: A ++ B ↔ p <+: A ∨ ∃ r, r <+: B ∧ p = A ++ r := by
  constructor
  · intro hp
    rcases le_or_gt p.length A.length with hle | hlt
    · left
      have htake := List.prefix_iff_eq_take.mp hp
      rw [List.take_append, Nat.sub_eq_zero_of_le hle, List.take_zero, List.append_nil] at htake
      exact htake ▸ List.take_prefix p.length A
    · right
      refine ⟨B.take (p.length - A.length), List.take_prefix _ B, ?_⟩
      have htake := List.prefix_iff_eq_take.mp hp
      rwa [List.take_append, List.take_of_length_le hlt.le] at htake
  · rintro (hp | ⟨r, ⟨s, rfl⟩, rfl⟩)
    · exact hp.trans (List.prefix_append A B)
    · exact ⟨s, by simp⟩

/-- Generalized bar-insertion dominance equivalence for distinct letters `x ≠ y` on arbitrary
lists `L R : List α`. -/
theorem dominates_append_replicate_iff {α : Type*} [DecidableEq α] {x y : α} (hne : x ≠ y)
    (L R : List α) (k : ℕ) :
    Dominates x y (L ++ List.replicate k x ++ R) ↔
      Dominates x y L ∧ linkingMinShiftOn x y L R ≤ k := by
  rw [dominates_iff, dominates_iff, linkingMinShiftOn_def, foldr_max_zero_le_iff]
  have hrep_y : (List.replicate k x).count y = 0 :=
    List.count_eq_zero_of_not_mem fun hy ↦ hne (List.eq_of_mem_replicate hy).symm
  have hrep_x : (List.replicate k x).count x = k := by simp
  constructor
  · intro h
    have hL : ∀ p : List α, p <+: L → p.count y ≤ p.count x := fun p hp ↦
      h p ((hp.trans (List.prefix_append L _)).trans (List.prefix_append _ R))
    refine ⟨hL, ?_⟩
    have hL_end : L.count y ≤ L.count x := hL L (List.prefix_refl L)
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨n, _, rfl⟩ := ha
    have hp : L ++ List.replicate k x ++ R.take n <+: L ++ List.replicate k x ++ R :=
      ⟨R.drop n, by rw [List.append_assoc, List.take_append_drop]⟩
    have hc := h _ hp
    simp only [List.count_append, hrep_y, hrep_x, add_zero] at hc
    omega
  · intro ⟨hL, hshift⟩ p hp
    have hL_end : L.count y ≤ L.count x := hL L (List.prefix_refl L)
    rcases prefix_append_iff.mp hp with hpLA | ⟨r, hrR, rfl⟩
    · rcases prefix_append_iff.mp hpLA with hpL | ⟨r, hr_rep, rfl⟩
      · exact hL p hpL
      · have hry : r.count y = 0 := List.count_eq_zero_of_not_mem fun hy ↦
          hne (List.eq_of_mem_replicate (hr_rep.subset hy)).symm
        simp only [List.count_append, hry, add_zero]
        omega
    · have hn : r.length ∈ List.range (R.length + 1) :=
        List.mem_range.mpr (Nat.lt_succ_of_le hrR.length_le)
      have hbound := hshift _ (List.mem_map.mpr ⟨r.length, hn, rfl⟩)
      rw [← List.prefix_iff_eq_take.mp hrR] at hbound
      simp only [List.count_append, hrep_y, hrep_x, add_zero] at hbound ⊢
      omega

/-- Exact bar-insertion dominance equivalence for linking sequences `(L | R)` over `ℕ`. -/
theorem dominates_append_replicate_zero_iff (L R : List ℕ) (k : ℕ) :
    Dominates 0 1 (L ++ List.replicate k 0 ++ R) ↔ Dominates 0 1 L ∧ linkingMinShift L R ≤ k :=
  dominates_append_replicate_iff (by omega) L R k

theorem dominates_append_zero_iff (L R : List ℕ) :
    Dominates 0 1 (L ++ R) ↔ Dominates 0 1 L ∧ linkingMinShift L R = 0 := by
  simpa using dominates_append_replicate_zero_iff L R 0

theorem linkingMinShift_optimal {L R : List ℕ} (hL : Dominates 0 1 L) :
    Dominates 0 1 (L ++ List.replicate (linkingMinShift L R) 0 ++ R) ∧
      ∀ k < linkingMinShift L R, ¬ Dominates 0 1 (L ++ List.replicate k 0 ++ R) := by
  refine ⟨(dominates_append_replicate_zero_iff L R _).mpr ⟨hL, le_rfl⟩, fun k hk hdom ↦ ?_⟩
  have := ((dominates_append_replicate_zero_iff L R k).mp hdom).2
  omega

/-! ### Row-wise linking sequence of a pair transition -/

/-- Barred row height of the intermediate diagram `P_mid` in a transition
`(P_prev, P_mid, P_after1)`. -/
def transBarHeight (P_mid : YoungDiagramPair) : ℕ :=
  P_mid.barred.colLen 0

theorem transBarHeight_def (P_mid : YoungDiagramPair) :
    transBarHeight P_mid = P_mid.barred.colLen 0 := by rfl

/-- Ordinary row height spanned by `P_prev` and `P_after1` across a transition
`(P_prev, P_mid, P_after1)`. -/
def transOrdHeight (P_prev P_after1 : YoungDiagramPair) : ℕ :=
  max (P_prev.ordinary.colLen 0) (P_after1.ordinary.colLen 0)

theorem transOrdHeight_def (P_prev P_after1 : YoungDiagramPair) :
    transOrdHeight P_prev P_after1 =
      max (P_prev.ordinary.colLen 0) (P_after1.ordinary.colLen 0) := by rfl

/-- Intrinsic minimum rank `transBarHeight P_mid + transOrdHeight P_prev P_after1` of a
transition `(P_prev, P_mid, P_after1)`. -/
def transMinRank (P_prev P_mid P_after1 : YoungDiagramPair) : ℕ :=
  transBarHeight P_mid + transOrdHeight P_prev P_after1

theorem transMinRank_def (P_prev P_mid P_after1 : YoungDiagramPair) :
    transMinRank P_prev P_mid P_after1 =
      transBarHeight P_mid + transOrdHeight P_prev P_after1 := by rfl

/-- Contribution of barred row `r` to the linking sequence: `[1]` for `\delsplitbox{1}{1}`,
`[0]` when neither `\overline{1}` nor `1` occurs, and `[]` otherwise. -/
def linkBarRow (P_prev P_mid P_after1 : YoungDiagramPair) (r : ℕ) : List ℕ :=
  let hasBar1 := P_prev.barred.rowLen r < P_mid.barred.rowLen r
  let hasOne := P_after1.barred.rowLen r < P_mid.barred.rowLen r
  if hasBar1 ∧ hasOne then [1]
  else if ¬ hasBar1 ∧ ¬ hasOne then [0]
  else []

theorem linkBarRow_def (P_prev P_mid P_after1 : YoungDiagramPair) (r : ℕ) :
    linkBarRow P_prev P_mid P_after1 r =
      let hasBar1 := P_prev.barred.rowLen r < P_mid.barred.rowLen r
      let hasOne := P_after1.barred.rowLen r < P_mid.barred.rowLen r
      if hasBar1 ∧ hasOne then [1]
      else if ¬ hasBar1 ∧ ¬ hasOne then [0]
      else [] := by rfl

/-- Contribution of ordinary row `i` to the linking sequence: `[1]` for `\splitbox{1}{1}`, `[0]`
when neither `\overline{1}` nor `1` occurs, and `[]` otherwise. -/
def linkOrdRow (P_prev P_mid P_after1 : YoungDiagramPair) (i : ℕ) : List ℕ :=
  let hasBar1 := P_mid.ordinary.rowLen i < P_prev.ordinary.rowLen i
  let hasOne := P_mid.ordinary.rowLen i < P_after1.ordinary.rowLen i
  if hasBar1 ∧ hasOne then [1]
  else if ¬ hasBar1 ∧ ¬ hasOne then [0]
  else []

theorem linkOrdRow_def (P_prev P_mid P_after1 : YoungDiagramPair) (i : ℕ) :
    linkOrdRow P_prev P_mid P_after1 i =
      let hasBar1 := P_mid.ordinary.rowLen i < P_prev.ordinary.rowLen i
      let hasOne := P_mid.ordinary.rowLen i < P_after1.ordinary.rowLen i
      if hasBar1 ∧ hasOne then [1]
      else if ¬ hasBar1 ∧ ¬ hasOne then [0]
      else [] := by rfl

/-- Left segment of the linking sequence (before the separating bar). -/
def linkingLeft (P_prev P_mid P_after1 : YoungDiagramPair) : List ℕ :=
  (List.range (transBarHeight P_mid)).flatMap (linkBarRow P_prev P_mid P_after1)

theorem linkingLeft_def (P_prev P_mid P_after1 : YoungDiagramPair) :
    linkingLeft P_prev P_mid P_after1 =
      (List.range (transBarHeight P_mid)).flatMap (linkBarRow P_prev P_mid P_after1) := by rfl

/-- Right segment of the linking sequence (after the separating bar). -/
def linkingRight (P_prev P_mid P_after1 : YoungDiagramPair) : List ℕ :=
  (List.range (transOrdHeight P_prev P_after1)).reverse.flatMap
    (linkOrdRow P_prev P_mid P_after1)

theorem linkingRight_def (P_prev P_mid P_after1 : YoungDiagramPair) :
    linkingRight P_prev P_mid P_after1 =
      (List.range (transOrdHeight P_prev P_after1)).reverse.flatMap
        (linkOrdRow P_prev P_mid P_after1) := by rfl

/-- Full rank-`N` linking sequence with `N - transMinRank P_prev P_mid P_after1` purple-row zeros
inserted at the separating bar. -/
def linkingSeq (P_prev P_mid P_after1 : YoungDiagramPair) (N : ℕ) : List ℕ :=
  linkingLeft P_prev P_mid P_after1 ++
    List.replicate (N - transMinRank P_prev P_mid P_after1) 0 ++
    linkingRight P_prev P_mid P_after1

theorem linkingSeq_def (P_prev P_mid P_after1 : YoungDiagramPair) (N : ℕ) :
    linkingSeq P_prev P_mid P_after1 N =
      linkingLeft P_prev P_mid P_after1 ++
        List.replicate (N - transMinRank P_prev P_mid P_after1) 0 ++
        linkingRight P_prev P_mid P_after1 := by rfl

theorem mem_linkingLeft_zero_or_one {P_prev P_mid P_after1 : YoungDiagramPair} {z : ℕ}
    (hz : z ∈ linkingLeft P_prev P_mid P_after1) : z = 0 ∨ z = 1 := by
  rw [linkingLeft_def, List.mem_flatMap] at hz
  obtain ⟨r, _, hr⟩ := hz
  rw [linkBarRow_def] at hr
  dsimp only at hr
  split_ifs at hr <;> simp at hr <;> simp [hr]

theorem mem_linkingRight_zero_or_one {P_prev P_mid P_after1 : YoungDiagramPair} {z : ℕ}
    (hz : z ∈ linkingRight P_prev P_mid P_after1) : z = 0 ∨ z = 1 := by
  rw [linkingRight_def, List.mem_flatMap] at hz
  obtain ⟨i, _, hi⟩ := hz
  rw [linkOrdRow_def] at hi
  dsimp only at hi
  split_ifs at hi <;> simp at hi <;> simp [hi]

theorem mem_linkingSeq_zero_or_one {P_prev P_mid P_after1 : YoungDiagramPair} {N z : ℕ}
    (hz : z ∈ linkingSeq P_prev P_mid P_after1 N) : z = 0 ∨ z = 1 := by
  rw [linkingSeq_def, List.mem_append, List.mem_append] at hz
  rcases hz with (hz | hz) | hz
  · exact mem_linkingLeft_zero_or_one hz
  · exact Or.inl (List.eq_of_mem_replicate hz)
  · exact mem_linkingRight_zero_or_one hz

theorem dominates_linkingSeq_iff {P_prev P_mid P_after1 : YoungDiagramPair} {N : ℕ}
    (hN : transMinRank P_prev P_mid P_after1 ≤ N) :
    Dominates 0 1 (linkingSeq P_prev P_mid P_after1 N) ↔
      Dominates 0 1 (linkingLeft P_prev P_mid P_after1) ∧
        transMinRank P_prev P_mid P_after1 +
          linkingMinShift (linkingLeft P_prev P_mid P_after1)
            (linkingRight P_prev P_mid P_after1) ≤ N := by
  rw [linkingSeq_def, dominates_append_replicate_zero_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

theorem minRank_le_transMinRank {P_prev P_mid P_after1 : YoungDiagramPair}
    (hb1 : P_mid.barred.IsVerticalStrip P_prev.barred)
    (ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary)
    (hb2 : P_mid.barred.IsVerticalStrip P_after1.barred) :
    P_prev.minRank ≤ transMinRank P_prev P_mid P_after1 ∧
      P_mid.minRank ≤ transMinRank P_prev P_mid P_after1 ∧
      P_after1.minRank ≤ transMinRank P_prev P_mid P_after1 := by
  have hb_prev := YoungDiagram.colLen_le_of_le hb1.le 0
  have hb_after := YoungDiagram.colLen_le_of_le hb2.le 0
  have ho_mid := YoungDiagram.colLen_le_of_le ho1.le 0
  simp only [YoungDiagramPair.minRank_def, transMinRank_def, transBarHeight_def,
    transOrdHeight_def]
  omega

/-! ### Antitone row-to-column reordering and fixed-`N` vertical strips -/

/-- **Antitone Row-to-Column Reordering Lemma**: when `col` is antitone on `0..N-1` and maps
every emitting row (`emit i ≠ []`) below `W`, reading columns left-to-right and rows
bottom-to-top matches reading rows bottom-to-top directly. -/
theorem flatMap_col_reverse_row_eq_of_antitone {L : Type*} (N W : ℕ) (col : ℕ → ℕ)
    (emit : ℕ → List L)
    (hanti : ∀ i j, i ≤ j → j < N → col j ≤ col i)
    (hbound : ∀ i < N, emit i ≠ [] → col i < W) :
    (List.range W).flatMap (fun c ↦
      (List.range N).reverse.flatMap fun i ↦ if c = col i then emit i else []) =
      (List.range N).reverse.flatMap emit := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN := ih (fun i j hij hj ↦ hanti i j hij (Nat.lt_succ_of_lt hj))
      (fun i hi ↦ hbound i (Nat.lt_succ_of_lt hi))
    have hrev : (List.range (N + 1)).reverse = N :: (List.range N).reverse := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [hrev, List.flatMap_cons]
    simp only [List.flatMap_cons]
    by_cases hnil : emit N = []
    · simp only [hnil, ite_self, List.nil_append]
      exact hN
    · have hc₀ : col N < W := hbound N (Nat.lt_succ_self N) hnil
      have hW_eq : W = col N + 1 + (W - col N - 1) := by omega
      conv_lhs => rw [hW_eq, List.range_add, List.range_succ, List.flatMap_append,
        List.flatMap_append, List.flatMap_singleton]
      have hN_split := hN
      conv_lhs at hN_split => rw [hW_eq, List.range_add, List.range_succ, List.flatMap_append,
        List.flatMap_append, List.flatMap_singleton]
      have hlow1 : ((List.range (col N)).flatMap fun c ↦
          (if c = col N then emit N else []) ++
            (List.range N).reverse.flatMap fun i ↦ if c = col i then emit i else []) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro c hc
        have hcn : c < col N := List.mem_range.mp hc
        have h1 : (if c = col N then emit N else []) = [] :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hcn.ne
        have h2 : ((List.range N).reverse.flatMap fun i ↦
            if c = col i then emit i else []) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro i hi
          have hiN : i < N := List.mem_range.mp (List.mem_reverse.mp hi)
          have hle := hanti i N hiN.le (Nat.lt_succ_self N)
          exact ite_eq_right_iff.mpr fun h ↦ by omega
        rw [h1, h2, List.nil_append]
      have hlow2 : ((List.range (col N)).flatMap fun c ↦
          (List.range N).reverse.flatMap fun i ↦ if c = col i then emit i else []) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro c hc
        have hcn : c < col N := List.mem_range.mp hc
        rw [List.flatMap_eq_nil_iff]; intro i hi
        have hiN : i < N := List.mem_range.mp (List.mem_reverse.mp hi)
        have hle := hanti i N hiN.le (Nat.lt_succ_self N)
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      have hhi : ((List.range (W - col N - 1)).map (col N + 1 + ·)).flatMap (fun c ↦
          (if c = col N then emit N else []) ++
            (List.range N).reverse.flatMap fun i ↦ if c = col i then emit i else []) =
          ((List.range (W - col N - 1)).map (col N + 1 + ·)).flatMap fun c ↦
            (List.range N).reverse.flatMap fun i ↦ if c = col i then emit i else [] := by
        refine List.flatMap_congr fun c hc ↦ ?_
        rw [List.mem_map] at hc
        obtain ⟨k, _, rfl⟩ := hc
        have hne : col N + 1 + k ≠ col N := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), List.nil_append]
      rw [hlow2, List.nil_append] at hN_split
      rw [hlow1, List.nil_append, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hhi, ← hN_split,
        List.append_assoc]

theorem isVerticalStrip_fixedPairDiagram_left {P_prev P_mid P_after1 : YoungDiagramPair}
    {N W_prev : ℕ}
    (hb1 : P_mid.barred.IsVerticalStrip P_prev.barred)
    (ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary)
    (hN : transMinRank P_prev P_mid P_after1 ≤ N)
    (hWp : P_prev.barred.rowLen 0 ≤ W_prev) :
    (fixedPairDiagram N (W_prev + 1) P_mid).IsVerticalStrip
      (fixedPairDiagram N W_prev P_prev) := by
  refine YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ ?_
  by_cases hi : i < N
  · rw [rowLen_fixedPairDiagram_of_lt _ hi, rowLen_fixedPairDiagram_of_lt _ hi]
    have hbp : P_prev.barred.rowLen (N - 1 - i) ≤ W_prev :=
      (P_prev.barred.rowLen_anti 0 _ (Nat.zero_le _)).trans hWp
    have hb_le := hb1.rowLen_le (N - 1 - i)
    have hb_succ := hb1.rowLen_le_succ (N - 1 - i)
    have ho_le := ho1.rowLen_le i
    have ho_succ := ho1.rowLen_le_succ i
    by_cases hbm : P_mid.barred.rowLen (N - 1 - i) = 0
    · have hbp0 : P_prev.barred.rowLen (N - 1 - i) = 0 := by omega
      rw [hbm, hbp0]; omega
    · have hlt_bar : N - 1 - i < P_mid.barred.colLen 0 :=
        YoungDiagram.lt_colLen_zero_of_mem
          (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hbm))
      have hord_le : P_prev.ordinary.colLen 0 ≤ i := by
        simp only [transMinRank_def, transBarHeight_def, transOrdHeight_def] at hN; omega
      have ho_p0 : P_prev.ordinary.rowLen i = 0 :=
        P_prev.ordinary.rowLen_eq_zero_of_colLen_le hord_le
      have ho_m0 : P_mid.ordinary.rowLen i = 0 := by omega
      rw [ho_p0, ho_m0]; omega
  · rw [rowLen_fixedPairDiagram_of_le _ (not_lt.mp hi),
      rowLen_fixedPairDiagram_of_le _ (not_lt.mp hi)]; simp

theorem isVerticalStrip_fixedPairDiagram_right {P_prev P_mid P_after1 : YoungDiagramPair}
    {N W_prev : ℕ}
    (hb1 : P_mid.barred.IsVerticalStrip P_prev.barred)
    (hb2 : P_mid.barred.IsVerticalStrip P_after1.barred)
    (ho2 : P_after1.ordinary.IsVerticalStrip P_mid.ordinary)
    (hN : transMinRank P_prev P_mid P_after1 ≤ N)
    (hWp : P_prev.barred.rowLen 0 ≤ W_prev) :
    (fixedPairDiagram N (W_prev + 1) P_after1).IsVerticalStrip
      (fixedPairDiagram N (W_prev + 1) P_mid) := by
  refine YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ ?_
  by_cases hi : i < N
  · rw [rowLen_fixedPairDiagram_of_lt _ hi, rowLen_fixedPairDiagram_of_lt _ hi]
    have hbm_le_succ : P_mid.barred.rowLen 0 ≤ P_prev.barred.rowLen 0 + 1 := hb1.rowLen_le_succ 0
    have hbm : P_mid.barred.rowLen (N - 1 - i) ≤ W_prev + 1 :=
      (P_mid.barred.rowLen_anti 0 _ (Nat.zero_le _)).trans (hbm_le_succ.trans (by omega))
    have hb_le := hb2.rowLen_le (N - 1 - i)
    have hb_succ := hb2.rowLen_le_succ (N - 1 - i)
    have ho_le := ho2.rowLen_le i
    have ho_succ := ho2.rowLen_le_succ i
    by_cases hbm0 : P_mid.barred.rowLen (N - 1 - i) = 0
    · have hba0 : P_after1.barred.rowLen (N - 1 - i) = 0 := by omega
      rw [hbm0, hba0]; omega
    · have hlt_bar : N - 1 - i < P_mid.barred.colLen 0 :=
        YoungDiagram.lt_colLen_zero_of_mem
          (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hbm0))
      have hord_le : P_after1.ordinary.colLen 0 ≤ i := by
        simp only [transMinRank_def, transBarHeight_def, transOrdHeight_def] at hN; omega
      have ho_a0 : P_after1.ordinary.rowLen i = 0 :=
        P_after1.ordinary.rowLen_eq_zero_of_colLen_le hord_le
      have ho_m0 : P_mid.ordinary.rowLen i = 0 := by omega
      rw [ho_a0, ho_m0]; omega
  · rw [rowLen_fixedPairDiagram_of_le _ (not_lt.mp hi),
      rowLen_fixedPairDiagram_of_le _ (not_lt.mp hi)]; simp

/-! ### Row-count bound (`r_b + r_o ≤ N`) -/

theorem count_twoStepColWord_left {L : Type*} [DecidableEq L] {x y : L} (hne : x ≠ y)
    {α β γ : YoungDiagram} (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    (twoStepColWord x y α β γ).count x = β.card - α.card := by
  rw [twoStepColWord_eq_pad x y α β γ le_rfl le_rfl hαβ hβγ,
    List.count_flatMap, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have hrow_sum : ∀ c : ℕ, ((List.range (γ.colLen 0)).reverse.flatMap fun i ↦
      if α.rowLen i ≤ c ∧ c < β.rowLen i then [x]
      else if β.rowLen i ≤ c ∧ c < γ.rowLen i then [y] else []).count x =
      ∑ i ∈ Finset.range (γ.colLen 0),
        if α.rowLen i ≤ c ∧ c < β.rowLen i then 1 else 0 := fun c ↦ by
    rw [List.count_flatMap, ← List.sum_toFinset _ (List.nodup_reverse.mpr List.nodup_range),
      List.toFinset_reverse, List.toFinset_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : α.rowLen i ≤ c ∧ c < β.rowLen i
    · simp [h1]
    · by_cases h2 : β.rowLen i ≤ c ∧ c < γ.rowLen i
      · simp [h1, h2, hne.symm]
      · simp [h1, h2]
  simp_rw [Function.comp_apply, hrow_sum]
  rw [Finset.sum_comm]
  have hcol_sum : ∀ i ∈ Finset.range (γ.colLen 0),
      (∑ c ∈ Finset.range (γ.rowLen 0), if α.rowLen i ≤ c ∧ c < β.rowLen i then 1 else 0) =
        β.rowLen i - α.rowLen i := fun i _ ↦ by
    have hβγ_i : β.rowLen i ≤ γ.rowLen 0 :=
      (YoungDiagram.rowLen_le_of_le hβγ i).trans (γ.rowLen_anti 0 i (Nat.zero_le i))
    have hfilter : (∑ c ∈ Finset.range (γ.rowLen 0),
        if α.rowLen i ≤ c ∧ c < β.rowLen i then 1 else 0) =
        ((Finset.range (γ.rowLen 0)).filter fun c ↦ α.rowLen i ≤ c ∧ c < β.rowLen i).card := by
      simp
    rw [hfilter]
    have hset : ((Finset.range (γ.rowLen 0)).filter fun c ↦ α.rowLen i ≤ c ∧ c < β.rowLen i) =
        Finset.Ico (α.rowLen i) (β.rowLen i) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hset, Nat.card_Ico]
  rw [Finset.sum_congr rfl hcol_sum, Finset.sum_tsub_distrib _
      (fun i _ ↦ YoungDiagram.rowLen_le_of_le hαβ i),
    ← β.card_eq_sum_range_rowLen (YoungDiagram.colLen_le_of_le hβγ 0),
    ← α.card_eq_sum_range_rowLen (YoungDiagram.colLen_le_of_le (hαβ.trans hβγ) 0)]

theorem count_twoStepColWord_right {L : Type*} [DecidableEq L] {x y : L} (hne : x ≠ y)
    {α β γ : YoungDiagram} (hαβ : α ≤ β) (hβγ : β ≤ γ) :
    (twoStepColWord x y α β γ).count y = γ.card - β.card := by
  rw [twoStepColWord_eq_pad x y α β γ le_rfl le_rfl hαβ hβγ,
    List.count_flatMap, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have hrow_sum : ∀ c : ℕ, ((List.range (γ.colLen 0)).reverse.flatMap fun i ↦
      if α.rowLen i ≤ c ∧ c < β.rowLen i then [x]
      else if β.rowLen i ≤ c ∧ c < γ.rowLen i then [y] else []).count y =
      ∑ i ∈ Finset.range (γ.colLen 0),
        if β.rowLen i ≤ c ∧ c < γ.rowLen i then 1 else 0 := fun c ↦ by
    rw [List.count_flatMap, ← List.sum_toFinset _ (List.nodup_reverse.mpr List.nodup_range),
      List.toFinset_reverse, List.toFinset_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hαβ_i : α.rowLen i ≤ β.rowLen i := YoungDiagram.rowLen_le_of_le hαβ i
    by_cases h1 : α.rowLen i ≤ c ∧ c < β.rowLen i
    · have h2 : ¬ (β.rowLen i ≤ c ∧ c < γ.rowLen i) := by omega
      simp [h1, h2, hne]
    · by_cases h2 : β.rowLen i ≤ c ∧ c < γ.rowLen i
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [Function.comp_apply, hrow_sum]
  rw [Finset.sum_comm]
  have hcol_sum : ∀ i ∈ Finset.range (γ.colLen 0),
      (∑ c ∈ Finset.range (γ.rowLen 0), if β.rowLen i ≤ c ∧ c < γ.rowLen i then 1 else 0) =
        γ.rowLen i - β.rowLen i := fun i _ ↦ by
    have hγ_i : γ.rowLen i ≤ γ.rowLen 0 := γ.rowLen_anti 0 i (Nat.zero_le i)
    have hfilter : (∑ c ∈ Finset.range (γ.rowLen 0),
        if β.rowLen i ≤ c ∧ c < γ.rowLen i then 1 else 0) =
        ((Finset.range (γ.rowLen 0)).filter fun c ↦ β.rowLen i ≤ c ∧ c < γ.rowLen i).card := by
      simp
    rw [hfilter]
    have hset : ((Finset.range (γ.rowLen 0)).filter fun c ↦ β.rowLen i ≤ c ∧ c < γ.rowLen i) =
        Finset.Ico (β.rowLen i) (γ.rowLen i) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hset, Nat.card_Ico]
  rw [Finset.sum_congr rfl hcol_sum, Finset.sum_tsub_distrib _
      (fun i _ ↦ YoungDiagram.rowLen_le_of_le hβγ i),
    ← γ.card_eq_sum_range_rowLen le_rfl,
    ← β.card_eq_sum_range_rowLen (YoungDiagram.colLen_le_of_le hβγ 0)]

/-- **Transition Row-Count Bound** from `Dominates x y (twoStepColWord x y α_N β_N γ_N)`:
the total number of boxes moved across the final barred column and first ordinary column is at
most `N` (`r_b + r_o ≤ N`). -/
theorem rowCount_bound_of_dominates_twoStepColWord {L : Type*} [DecidableEq L] {x y : L}
    (hne : x ≠ y) {P_prev P_mid P_after1 : YoungDiagramPair} {N W_prev : ℕ}
    (hb1 : P_mid.barred.IsVerticalStrip P_prev.barred)
    (ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary)
    (hb2 : P_mid.barred.IsVerticalStrip P_after1.barred)
    (ho2 : P_after1.ordinary.IsVerticalStrip P_mid.ordinary)
    (hN : transMinRank P_prev P_mid P_after1 ≤ N)
    (hWp : P_prev.barred.rowLen 0 ≤ W_prev)
    (hdom : Dominates x y (twoStepColWord x y (fixedPairDiagram N W_prev P_prev)
      (fixedPairDiagram N (W_prev + 1) P_mid) (fixedPairDiagram N (W_prev + 1) P_after1))) :
    (P_mid.barred.card - P_prev.barred.card + P_prev.ordinary.card - P_mid.ordinary.card) +
      (P_after1.ordinary.card - P_mid.ordinary.card + P_mid.barred.card - P_after1.barred.card) ≤
        N := by
  have hαβ := isVerticalStrip_fixedPairDiagram_left hb1 ho1 hN hWp
  have hβγ := isVerticalStrip_fixedPairDiagram_right hb1 hb2 ho2 hN hWp
  have hle_total := dominates_iff.mp hdom _ (List.prefix_refl _)
  rw [count_twoStepColWord_left hne hαβ.le hβγ.le,
    count_twoStepColWord_right hne hαβ.le hβγ.le] at hle_total
  have hcard_αβ : (fixedPairDiagram N W_prev P_prev).card ≤
      (fixedPairDiagram N (W_prev + 1) P_mid).card := Finset.card_le_card hαβ.le
  have hcard_βγ : (fixedPairDiagram N (W_prev + 1) P_mid).card ≤
      (fixedPairDiagram N (W_prev + 1) P_after1).card := Finset.card_le_card hβγ.le
  obtain ⟨hmin_p, hmin_m, hmin_a⟩ := minRank_le_transMinRank hb1 ho1 hb2
  have hWm : P_mid.barred.rowLen 0 ≤ W_prev + 1 := (hb1.rowLen_le_succ 0).trans (by omega)
  have hWa : P_after1.barred.rowLen 0 ≤ W_prev + 1 := (hb2.rowLen_le 0).trans hWm
  have hcα := card_fixedPairDiagram (hmin_p.trans hN) hWp
  have hcβ := card_fixedPairDiagram (hmin_m.trans hN) hWm
  have hcγ := card_fixedPairDiagram (hmin_a.trans hN) hWa
  have hmul : N * (W_prev + 1) = N * W_prev + N := by ring
  rw [hmul] at hcβ hcγ
  clear hmul
  have hcb1 : P_prev.barred.card ≤ P_mid.barred.card := Finset.card_le_card hb1.le
  have hco1 : P_mid.ordinary.card ≤ P_prev.ordinary.card := Finset.card_le_card ho1.le
  have hcb2 : P_after1.barred.card ≤ P_mid.barred.card := Finset.card_le_card hb2.le
  have hco2 : P_mid.ordinary.card ≤ P_after1.ordinary.card := Finset.card_le_card ho2.le
  omega

/-- Balance identity for `linkingSeq`: `count 0 + (r_b + r_o) = N + count 1`. -/
theorem count_zero_add_rowCount_eq_add_count_one {P_prev P_mid P_after1 : YoungDiagramPair}
    {N : ℕ} (hb1 : P_mid.barred.IsVerticalStrip P_prev.barred)
    (ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary)
    (hb2 : P_mid.barred.IsVerticalStrip P_after1.barred)
    (ho2 : P_after1.ordinary.IsVerticalStrip P_mid.ordinary)
    (hN : transMinRank P_prev P_mid P_after1 ≤ N) :
    (linkingSeq P_prev P_mid P_after1 N).count 0 +
      ((P_mid.barred.card - P_prev.barred.card + P_prev.ordinary.card - P_mid.ordinary.card) +
        (P_after1.ordinary.card - P_mid.ordinary.card +
          P_mid.barred.card - P_after1.barred.card)) =
      N + (linkingSeq P_prev P_mid P_after1 N).count 1 := by
  set Hb := transBarHeight P_mid
  set Ho := transOrdHeight P_prev P_after1
  have hHb : P_mid.barred.colLen 0 = Hb := rfl
  have hb_card1 : P_mid.barred.card - P_prev.barred.card =
      ∑ r ∈ Finset.range Hb, (P_mid.barred.rowLen r - P_prev.barred.rowLen r) := by
    rw [P_mid.barred.card_eq_sum_range_rowLen le_rfl,
      P_prev.barred.card_eq_sum_range_rowLen (YoungDiagram.colLen_le_of_le hb1.le 0),
      Finset.sum_tsub_distrib _ fun r _ ↦ hb1.rowLen_le r, hHb]
  have hb_card2 : P_mid.barred.card - P_after1.barred.card =
      ∑ r ∈ Finset.range Hb, (P_mid.barred.rowLen r - P_after1.barred.rowLen r) := by
    rw [P_mid.barred.card_eq_sum_range_rowLen le_rfl,
      P_after1.barred.card_eq_sum_range_rowLen (YoungDiagram.colLen_le_of_le hb2.le 0),
      Finset.sum_tsub_distrib _ fun r _ ↦ hb2.rowLen_le r, hHb]
  have ho_card1 : P_prev.ordinary.card - P_mid.ordinary.card =
      ∑ i ∈ Finset.range Ho, (P_prev.ordinary.rowLen i - P_mid.ordinary.rowLen i) := by
    have h1 : P_prev.ordinary.colLen 0 ≤ Ho := le_max_left _ _
    have h2 : P_mid.ordinary.colLen 0 ≤ Ho :=
      (YoungDiagram.colLen_le_of_le ho1.le 0).trans h1
    rw [P_prev.ordinary.card_eq_sum_range_rowLen h1,
      P_mid.ordinary.card_eq_sum_range_rowLen h2,
      Finset.sum_tsub_distrib _ fun i _ ↦ ho1.rowLen_le i]
  have ho_card2 : P_after1.ordinary.card - P_mid.ordinary.card =
      ∑ i ∈ Finset.range Ho, (P_after1.ordinary.rowLen i - P_mid.ordinary.rowLen i) := by
    have h1 : P_after1.ordinary.colLen 0 ≤ Ho := le_max_right _ _
    have h2 : P_mid.ordinary.colLen 0 ≤ Ho :=
      (YoungDiagram.colLen_le_of_le ho2.le 0).trans h1
    rw [P_after1.ordinary.card_eq_sum_range_rowLen h1,
      P_mid.ordinary.card_eq_sum_range_rowLen h2,
      Finset.sum_tsub_distrib _ fun i _ ↦ ho2.rowLen_le i]
  have hL0 : (linkingLeft P_prev P_mid P_after1).count 0 =
      ∑ r ∈ Finset.range Hb, (linkBarRow P_prev P_mid P_after1 r).count 0 := by
    rw [linkingLeft_def, List.count_flatMap, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    rfl
  have hL1 : (linkingLeft P_prev P_mid P_after1).count 1 =
      ∑ r ∈ Finset.range Hb, (linkBarRow P_prev P_mid P_after1 r).count 1 := by
    rw [linkingLeft_def, List.count_flatMap, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    rfl
  have hR0 : (linkingRight P_prev P_mid P_after1).count 0 =
      ∑ i ∈ Finset.range Ho, (linkOrdRow P_prev P_mid P_after1 i).count 0 := by
    rw [linkingRight_def, List.count_flatMap,
      ← List.sum_toFinset _ (List.nodup_reverse.mpr List.nodup_range), List.toFinset_reverse,
      List.toFinset_range]
    rfl
  have hR1 : (linkingRight P_prev P_mid P_after1).count 1 =
      ∑ i ∈ Finset.range Ho, (linkOrdRow P_prev P_mid P_after1 i).count 1 := by
    rw [linkingRight_def, List.count_flatMap,
      ← List.sum_toFinset _ (List.nodup_reverse.mpr List.nodup_range), List.toFinset_reverse,
      List.toFinset_range]
    rfl
  have hbar_row : ∀ r ∈ Finset.range Hb,
      (linkBarRow P_prev P_mid P_after1 r).count 0 +
        ((P_mid.barred.rowLen r - P_prev.barred.rowLen r) +
          (P_mid.barred.rowLen r - P_after1.barred.rowLen r)) =
        1 + (linkBarRow P_prev P_mid P_after1 r).count 1 := fun r _ ↦ by
    have h1 := hb1.rowLen_le r; have h1s := hb1.rowLen_le_succ r
    have h2 := hb2.rowLen_le r; have h2s := hb2.rowLen_le_succ r
    rw [linkBarRow_def]; dsimp only; split_ifs <;> simp <;> omega
  have hord_row : ∀ i ∈ Finset.range Ho,
      (linkOrdRow P_prev P_mid P_after1 i).count 0 +
        ((P_prev.ordinary.rowLen i - P_mid.ordinary.rowLen i) +
          (P_after1.ordinary.rowLen i - P_mid.ordinary.rowLen i)) =
        1 + (linkOrdRow P_prev P_mid P_after1 i).count 1 := fun i _ ↦ by
    have h1 := ho1.rowLen_le i; have h1s := ho1.rowLen_le_succ i
    have h2 := ho2.rowLen_le i; have h2s := ho2.rowLen_le_succ i
    rw [linkOrdRow_def]; dsimp only; split_ifs <;> simp <;> omega
  have hbar_sum := Finset.sum_congr rfl hbar_row
  have hord_sum := Finset.sum_congr rfl hord_row
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    at hbar_sum hord_sum
  have hcb1 : P_prev.barred.card ≤ P_mid.barred.card := Finset.card_le_card hb1.le
  have hco1 : P_mid.ordinary.card ≤ P_prev.ordinary.card := Finset.card_le_card ho1.le
  have hcb2 : P_after1.barred.card ≤ P_mid.barred.card := Finset.card_le_card hb2.le
  have hco2 : P_mid.ordinary.card ≤ P_after1.ordinary.card := Finset.card_le_card ho2.le
  have hrep0 : (List.replicate (N - transMinRank P_prev P_mid P_after1) 0).count 0 =
      N - transMinRank P_prev P_mid P_after1 := by simp
  have hrep1 : (List.replicate (N - transMinRank P_prev P_mid P_after1) 0).count 1 = 0 := by
    rw [List.count_eq_zero_of_not_mem]; intro h
    have := List.eq_of_mem_replicate h; omega
  rw [linkingSeq_def, List.count_append, List.count_append, List.count_append,
    List.count_append, hL0, hL1, hR0, hR1, hrep0, hrep1]
  rw [transMinRank_def] at hN ⊢
  omega

/-- **Transition Row-Count Bound** from `Dominates 0 1 (linkingSeq P_prev P_mid P_after1 N)`. -/
theorem rowCount_bound_of_dominates_linkingSeq {P_prev P_mid P_after1 : YoungDiagramPair} {N : ℕ}
    (hb1 : P_mid.barred.IsVerticalStrip P_prev.barred)
    (ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary)
    (hb2 : P_mid.barred.IsVerticalStrip P_after1.barred)
    (ho2 : P_after1.ordinary.IsVerticalStrip P_mid.ordinary)
    (hN : transMinRank P_prev P_mid P_after1 ≤ N)
    (hdom : Dominates 0 1 (linkingSeq P_prev P_mid P_after1 N)) :
    (P_mid.barred.card - P_prev.barred.card + P_prev.ordinary.card - P_mid.ordinary.card) +
      (P_after1.ordinary.card - P_mid.ordinary.card + P_mid.barred.card - P_after1.barred.card) ≤
        N := by
  have hbal := count_zero_add_rowCount_eq_add_count_one hb1 ho1 hb2 ho2 hN
  have hle := dominates_iff.mp hdom _ (List.prefix_refl _)
  omega

/-! ### Appendix D concrete benchmarks (eqs. D.1–D.3) -/

private theorem ofPartList_rowLen_eq {w : List ℕ} (hw : IsPartList w) (i : ℕ) :
    (ofPartList w).rowLen i = w.getD i 0 := rowLen_ofPartList hw i

private theorem ofPartList_colLen_zero {w : List ℕ} (hw : IsPartList w) :
    (ofPartList w).colLen 0 = w.length := by
  rw [colLen_eq_length_filter_rowLens, rowLens_ofPartList hw]
  have hfilt : w.filter (fun x ↦ decide (0 < x)) = w :=
    List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hw.2 x hx)
  rw [hfilt]

private theorem isVertStrip_ofPartList {a b : List ℕ} (ha : IsPartList a) (hb : IsPartList b)
    (h : (List.range (max a.length b.length)).all
      (fun i ↦ decide (b.getD i 0 ≤ a.getD i 0 ∧ a.getD i 0 ≤ b.getD i 0 + 1)) = true) :
    (ofPartList a).IsVerticalStrip (ofPartList b) := by
  rw [List.all_eq_true] at h
  refine YoungDiagram.isVerticalStrip_iff.mpr fun i ↦ ?_
  rw [rowLen_ofPartList ha, rowLen_ofPartList hb]
  by_cases hi : i < max a.length b.length
  · simpa using h i (List.mem_range.mpr hi)
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; simp

private theorem twoStepColWord_fixed_eq_eval {P_prev P_mid P_after1 : YoungDiagramPair}
    {N W_prev W : ℕ} {l_p l_m l_a : List ℕ}
    (hb1 : P_mid.barred.IsVerticalStrip P_prev.barred)
    (ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary)
    (hb2 : P_mid.barred.IsVerticalStrip P_after1.barred)
    (ho2 : P_after1.ordinary.IsVerticalStrip P_mid.ordinary)
    (hN : transMinRank P_prev P_mid P_after1 ≤ N)
    (hWp : P_prev.barred.rowLen 0 ≤ W_prev)
    (hW : (fixedPairDiagram N (W_prev + 1) P_after1).rowLen 0 ≤ W)
    (hp : ∀ i < N, (fixedPairDiagram N W_prev P_prev).rowLen i = l_p.getD i 0)
    (hm : ∀ i < N, (fixedPairDiagram N (W_prev + 1) P_mid).rowLen i = l_m.getD i 0)
    (ha : ∀ i < N, (fixedPairDiagram N (W_prev + 1) P_after1).rowLen i = l_a.getD i 0) :
    twoStepColWord (0 : ℕ) 1 (fixedPairDiagram N W_prev P_prev)
      (fixedPairDiagram N (W_prev + 1) P_mid) (fixedPairDiagram N (W_prev + 1) P_after1) =
      (List.range W).flatMap fun c ↦ (List.range N).reverse.flatMap fun i ↦
        if l_p.getD i 0 ≤ c ∧ c < l_m.getD i 0 then [0]
        else if l_m.getD i 0 ≤ c ∧ c < l_a.getD i 0 then [1] else [] := by
  have hαβ := isVerticalStrip_fixedPairDiagram_left hb1 ho1 hN hWp
  have hβγ := isVerticalStrip_fixedPairDiagram_right hb1 hb2 ho2 hN hWp
  rw [twoStepColWord_eq_pad 0 1 _ _ _ hW (colLen_zero_fixedPairDiagram_le _ _ _) hαβ.le hβγ.le]
  refine List.flatMap_congr fun c _ ↦ List.flatMap_congr fun i hi ↦ ?_
  have hiN : i < N := List.mem_range.mp (List.mem_reverse.mp hi)
  rw [hp i hiN, hm i hiN, ha i hiN]

/-- Concrete check of Appendix D, eq. (D.1): linking sequence `(0, 1 | 0, 1)`, admissible for all
`N ≥ 6`, verified against `twoStepColWord` at `N = 6`. -/
theorem appendixD_example_one :
    let P_prev : YoungDiagramPair := ⟨ofPartList [2, 1], ofPartList [2, 1]⟩
    let P_mid : YoungDiagramPair := ⟨ofPartList [2, 2, 1], ofPartList [1, 1]⟩
    let P_after1 : YoungDiagramPair := ⟨ofPartList [2, 2], ofPartList [2, 1, 1]⟩
    transMinRank P_prev P_mid P_after1 = 6 ∧
      linkingLeft P_prev P_mid P_after1 = [0, 1] ∧
      linkingRight P_prev P_mid P_after1 = [0, 1] ∧
      Dominates 0 1 (linkingLeft P_prev P_mid P_after1) ∧
      linkingMinShift (linkingLeft P_prev P_mid P_after1)
        (linkingRight P_prev P_mid P_after1) = 0 ∧
      (∀ N ≥ 6, Dominates 0 1 (linkingSeq P_prev P_mid P_after1 N)) ∧
      twoStepColWord (0 : ℕ) 1 (fixedPairDiagram 6 3 P_prev)
        (fixedPairDiagram 6 4 P_mid) (fixedPairDiagram 6 4 P_after1) = [0, 1, 0, 1, 0, 1] ∧
      Dominates 0 1 (twoStepColWord (0 : ℕ) 1 (fixedPairDiagram 6 3 P_prev)
        (fixedPairDiagram 6 4 P_mid) (fixedPairDiagram 6 4 P_after1)) := by
  dsimp only
  set P_prev : YoungDiagramPair := ⟨ofPartList [2, 1], ofPartList [2, 1]⟩
  set P_mid : YoungDiagramPair := ⟨ofPartList [2, 2, 1], ofPartList [1, 1]⟩
  set P_after1 : YoungDiagramPair := ⟨ofPartList [2, 2], ofPartList [2, 1, 1]⟩
  have hp1 : IsPartList [2, 1] := by decide
  have hp2 : IsPartList [2, 2, 1] := by decide
  have hp3 : IsPartList [1, 1] := by decide
  have hp4 : IsPartList [2, 2] := by decide
  have hp5 : IsPartList [2, 1, 1] := by decide
  have hcol_mid : P_mid.barred.colLen 0 = 3 := ofPartList_colLen_zero hp2
  have hcol_p : P_prev.ordinary.colLen 0 = 2 := ofPartList_colLen_zero hp1
  have hcol_a : P_after1.ordinary.colLen 0 = 3 := ofPartList_colLen_zero hp5
  have hmin : transMinRank P_prev P_mid P_after1 = 6 := by
    simp [transMinRank_def, transBarHeight_def, transOrdHeight_def, hcol_mid, hcol_p, hcol_a]
  have hL : linkingLeft P_prev P_mid P_after1 = [0, 1] := by
    rw [linkingLeft_def, transBarHeight_def, hcol_mid]
    dsimp only [P_prev, P_mid, P_after1]
    simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_singleton,
      List.nil_append, linkBarRow_def]
    simp_rw [ofPartList_rowLen_eq hp1, ofPartList_rowLen_eq hp2, ofPartList_rowLen_eq hp4]
    decide
  have hR : linkingRight P_prev P_mid P_after1 = [0, 1] := by
    rw [linkingRight_def, transOrdHeight_def, hcol_p, hcol_a, show max 2 3 = 3 from rfl]
    dsimp only [P_prev, P_mid, P_after1]
    rw [show (List.range 3).reverse = [2, 1, 0] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, linkOrdRow_def]
    simp_rw [ofPartList_rowLen_eq hp1, ofPartList_rowLen_eq hp3, ofPartList_rowLen_eq hp5]
    decide
  have hdomL : Dominates 0 1 (linkingLeft P_prev P_mid P_after1) := by rw [hL]; decide
  have hshift : linkingMinShift (linkingLeft P_prev P_mid P_after1)
      (linkingRight P_prev P_mid P_after1) = 0 := by rw [hL, hR]; decide
  have hword : twoStepColWord (0 : ℕ) 1 (fixedPairDiagram 6 3 P_prev)
      (fixedPairDiagram 6 4 P_mid) (fixedPairDiagram 6 4 P_after1) = [0, 1, 0, 1, 0, 1] := by
    have hb1 : P_mid.barred.IsVerticalStrip P_prev.barred :=
      isVertStrip_ofPartList hp2 hp1 (by decide)
    have ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary :=
      isVertStrip_ofPartList hp1 hp3 (by decide)
    have hb2 : P_mid.barred.IsVerticalStrip P_after1.barred :=
      isVertStrip_ofPartList hp2 hp4 (by decide)
    have ho2 : P_after1.ordinary.IsVerticalStrip P_mid.ordinary :=
      isVertStrip_ofPartList hp5 hp3 (by decide)
    have hWp : P_prev.barred.rowLen 0 ≤ 3 := by
      dsimp only [P_prev]; rw [ofPartList_rowLen_eq hp1]; simp
    have hW6 : (fixedPairDiagram 6 4 P_after1).rowLen 0 ≤ 6 := by
      rw [rowLen_fixedPairDiagram_of_lt _ (by omega)]
      dsimp only [P_after1]; rw [ofPartList_rowLen_eq hp4, ofPartList_rowLen_eq hp5]; simp
    rw [twoStepColWord_fixed_eq_eval (W := 6) (l_p := [5, 4, 3, 3, 2, 1])
      (l_m := [5, 5, 4, 3, 2, 2]) (l_a := [6, 5, 5, 4, 2, 2])
      hb1 ho1 hb2 ho2 (by omega) hWp hW6
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]
        dsimp only [P_prev]; simp_rw [ofPartList_rowLen_eq hp1]; interval_cases i <;> simp)
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]
        dsimp only [P_mid]; simp_rw [ofPartList_rowLen_eq hp2, ofPartList_rowLen_eq hp3]
        interval_cases i <;> simp)
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]
        dsimp only [P_after1]; simp_rw [ofPartList_rowLen_eq hp4, ofPartList_rowLen_eq hp5]
        interval_cases i <;> simp)]
    decide
  refine ⟨hmin, hL, hR, hdomL, hshift, fun N hN6 ↦ ?_, hword, by rw [hword]; decide⟩
  exact (dominates_linkingSeq_iff (by omega)).mpr ⟨hdomL, by omega⟩

/-- Concrete check of Appendix D, eq. (D.2): linking sequence `(1 | 1)` fails at the left of the
bar and remains inadmissible for all `N` (verified at `N = 5` and `N = 6` including
`twoStepColWord`). -/
theorem appendixD_example_two :
    let P_prev : YoungDiagramPair := ⟨ofPartList [1, 1], ofPartList [2]⟩
    let P_mid : YoungDiagramPair := ⟨ofPartList [2, 2, 1], ofPartList [1]⟩
    let P_after1 : YoungDiagramPair := ⟨ofPartList [2, 2], ofPartList [2, 1]⟩
    transMinRank P_prev P_mid P_after1 = 5 ∧
      linkingLeft P_prev P_mid P_after1 = [1] ∧
      linkingRight P_prev P_mid P_after1 = [1] ∧
      ¬ Dominates 0 1 (linkingLeft P_prev P_mid P_after1) ∧
      (∀ N ≥ 5, ¬ Dominates 0 1 (linkingSeq P_prev P_mid P_after1 N)) ∧
      ¬ Dominates 0 1 (twoStepColWord (0 : ℕ) 1 (fixedPairDiagram 5 2 P_prev)
        (fixedPairDiagram 5 3 P_mid) (fixedPairDiagram 5 3 P_after1)) ∧
      ¬ Dominates 0 1 (twoStepColWord (0 : ℕ) 1 (fixedPairDiagram 6 2 P_prev)
        (fixedPairDiagram 6 3 P_mid) (fixedPairDiagram 6 3 P_after1)) := by
  dsimp only
  set P_prev : YoungDiagramPair := ⟨ofPartList [1, 1], ofPartList [2]⟩
  set P_mid : YoungDiagramPair := ⟨ofPartList [2, 2, 1], ofPartList [1]⟩
  set P_after1 : YoungDiagramPair := ⟨ofPartList [2, 2], ofPartList [2, 1]⟩
  have hp1 : IsPartList [1, 1] := by decide
  have hp2 : IsPartList [2] := by decide
  have hp3 : IsPartList [2, 2, 1] := by decide
  have hp4 : IsPartList [1] := by decide
  have hp5 : IsPartList [2, 2] := by decide
  have hp6 : IsPartList [2, 1] := by decide
  have hcol_mid : P_mid.barred.colLen 0 = 3 := ofPartList_colLen_zero hp3
  have hcol_p : P_prev.ordinary.colLen 0 = 1 := ofPartList_colLen_zero hp2
  have hcol_a : P_after1.ordinary.colLen 0 = 2 := ofPartList_colLen_zero hp6
  have hmin : transMinRank P_prev P_mid P_after1 = 5 := by
    simp [transMinRank_def, transBarHeight_def, transOrdHeight_def, hcol_mid, hcol_p, hcol_a]
  have hL : linkingLeft P_prev P_mid P_after1 = [1] := by
    rw [linkingLeft_def, transBarHeight_def, hcol_mid]
    dsimp only [P_prev, P_mid, P_after1]
    simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_singleton,
      List.nil_append, linkBarRow_def]
    simp_rw [ofPartList_rowLen_eq hp1, ofPartList_rowLen_eq hp3, ofPartList_rowLen_eq hp5]
    decide
  have hR : linkingRight P_prev P_mid P_after1 = [1] := by
    rw [linkingRight_def, transOrdHeight_def, hcol_p, hcol_a, show max 1 2 = 2 from rfl]
    dsimp only [P_prev, P_mid, P_after1]
    rw [show (List.range 2).reverse = [1, 0] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, linkOrdRow_def]
    simp_rw [ofPartList_rowLen_eq hp2, ofPartList_rowLen_eq hp4, ofPartList_rowLen_eq hp6]
    decide
  have hndomL : ¬ Dominates 0 1 (linkingLeft P_prev P_mid P_after1) := by rw [hL]; decide
  have hb1 : P_mid.barred.IsVerticalStrip P_prev.barred :=
    isVertStrip_ofPartList hp3 hp1 (by decide)
  have ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary :=
    isVertStrip_ofPartList hp2 hp4 (by decide)
  have hb2 : P_mid.barred.IsVerticalStrip P_after1.barred :=
    isVertStrip_ofPartList hp3 hp5 (by decide)
  have ho2 : P_after1.ordinary.IsVerticalStrip P_mid.ordinary :=
    isVertStrip_ofPartList hp6 hp4 (by decide)
  have hWp : P_prev.barred.rowLen 0 ≤ 2 := by
    dsimp only [P_prev]; rw [ofPartList_rowLen_eq hp1]; simp
  have hword5 : twoStepColWord (0 : ℕ) 1 (fixedPairDiagram 5 2 P_prev)
      (fixedPairDiagram 5 3 P_mid) (fixedPairDiagram 5 3 P_after1) = [1, 0, 1, 1] := by
    have hW5 : (fixedPairDiagram 5 3 P_after1).rowLen 0 ≤ 5 := by
      rw [rowLen_fixedPairDiagram_of_lt _ (by omega)]
      dsimp only [P_after1]; rw [ofPartList_rowLen_eq hp5, ofPartList_rowLen_eq hp6]; simp
    rw [twoStepColWord_fixed_eq_eval (W := 5) (l_p := [4, 2, 2, 1, 1])
      (l_m := [4, 3, 2, 1, 1]) (l_a := [5, 4, 3, 1, 1])
      hb1 ho1 hb2 ho2 (by omega) hWp hW5
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]; dsimp only [P_prev]
        simp_rw [ofPartList_rowLen_eq hp1, ofPartList_rowLen_eq hp2]; interval_cases i <;> simp)
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]; dsimp only [P_mid]
        simp_rw [ofPartList_rowLen_eq hp3, ofPartList_rowLen_eq hp4]; interval_cases i <;> simp)
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]; dsimp only [P_after1]
        simp_rw [ofPartList_rowLen_eq hp5, ofPartList_rowLen_eq hp6]; interval_cases i <;> simp)]
    decide
  have hword6 : twoStepColWord (0 : ℕ) 1 (fixedPairDiagram 6 2 P_prev)
      (fixedPairDiagram 6 3 P_mid) (fixedPairDiagram 6 3 P_after1) = [1, 0, 0, 1, 1] := by
    have hW6 : (fixedPairDiagram 6 3 P_after1).rowLen 0 ≤ 5 := by
      rw [rowLen_fixedPairDiagram_of_lt _ (by omega)]
      dsimp only [P_after1]; rw [ofPartList_rowLen_eq hp5, ofPartList_rowLen_eq hp6]; simp
    rw [twoStepColWord_fixed_eq_eval (W := 5) (l_p := [4, 2, 2, 2, 1, 1])
      (l_m := [4, 3, 3, 2, 1, 1]) (l_a := [5, 4, 3, 3, 1, 1])
      hb1 ho1 hb2 ho2 (by omega) hWp hW6
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]; dsimp only [P_prev]
        simp_rw [ofPartList_rowLen_eq hp1, ofPartList_rowLen_eq hp2]; interval_cases i <;> simp)
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]; dsimp only [P_mid]
        simp_rw [ofPartList_rowLen_eq hp3, ofPartList_rowLen_eq hp4]; interval_cases i <;> simp)
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]; dsimp only [P_after1]
        simp_rw [ofPartList_rowLen_eq hp5, ofPartList_rowLen_eq hp6]; interval_cases i <;> simp)]
    decide
  refine ⟨hmin, hL, hR, hndomL, fun N hN5 hdom ↦ ?_,
    by rw [hword5]; decide, by rw [hword6]; decide⟩
  exact hndomL ((dominates_linkingSeq_iff (by omega)).mp hdom).1

/-- Concrete check of Appendix D, eq. (D.3): linking sequence `(0, 1 | 1)` has
`linkingMinShift = 1`, is inadmissible at `N = 5`, and becomes admissible for all `N ≥ 6`
(verified against `twoStepColWord` at `N = 5` and `N = 6`). -/
theorem appendixD_example_three :
    let P_prev : YoungDiagramPair := ⟨ofPartList [1], ofPartList [2]⟩
    let P_mid : YoungDiagramPair := ⟨ofPartList [1, 1, 1], ofPartList [1]⟩
    let P_after1 : YoungDiagramPair := ⟨ofPartList [1, 1], ofPartList [2, 1]⟩
    transMinRank P_prev P_mid P_after1 = 5 ∧
      linkingLeft P_prev P_mid P_after1 = [0, 1] ∧
      linkingRight P_prev P_mid P_after1 = [1] ∧
      Dominates 0 1 (linkingLeft P_prev P_mid P_after1) ∧
      linkingMinShift (linkingLeft P_prev P_mid P_after1)
        (linkingRight P_prev P_mid P_after1) = 1 ∧
      (∀ N ≥ 5, Dominates 0 1 (linkingSeq P_prev P_mid P_after1 N) ↔ 6 ≤ N) ∧
      ¬ Dominates 0 1 (twoStepColWord (0 : ℕ) 1 (fixedPairDiagram 5 1 P_prev)
        (fixedPairDiagram 5 2 P_mid) (fixedPairDiagram 5 2 P_after1)) ∧
      Dominates 0 1 (twoStepColWord (0 : ℕ) 1 (fixedPairDiagram 6 1 P_prev)
        (fixedPairDiagram 6 2 P_mid) (fixedPairDiagram 6 2 P_after1)) := by
  dsimp only
  set P_prev : YoungDiagramPair := ⟨ofPartList [1], ofPartList [2]⟩
  set P_mid : YoungDiagramPair := ⟨ofPartList [1, 1, 1], ofPartList [1]⟩
  set P_after1 : YoungDiagramPair := ⟨ofPartList [1, 1], ofPartList [2, 1]⟩
  have hp1 : IsPartList [1] := by decide
  have hp2 : IsPartList [2] := by decide
  have hp3 : IsPartList [1, 1, 1] := by decide
  have hp4 : IsPartList [1, 1] := by decide
  have hp5 : IsPartList [2, 1] := by decide
  have hcol_mid : P_mid.barred.colLen 0 = 3 := ofPartList_colLen_zero hp3
  have hcol_p : P_prev.ordinary.colLen 0 = 1 := ofPartList_colLen_zero hp2
  have hcol_a : P_after1.ordinary.colLen 0 = 2 := ofPartList_colLen_zero hp5
  have hmin : transMinRank P_prev P_mid P_after1 = 5 := by
    simp [transMinRank_def, transBarHeight_def, transOrdHeight_def, hcol_mid, hcol_p, hcol_a]
  have hL : linkingLeft P_prev P_mid P_after1 = [0, 1] := by
    rw [linkingLeft_def, transBarHeight_def, hcol_mid]
    dsimp only [P_prev, P_mid, P_after1]
    simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_singleton,
      List.nil_append, linkBarRow_def]
    simp_rw [ofPartList_rowLen_eq hp1, ofPartList_rowLen_eq hp3, ofPartList_rowLen_eq hp4]
    decide
  have hR : linkingRight P_prev P_mid P_after1 = [1] := by
    rw [linkingRight_def, transOrdHeight_def, hcol_p, hcol_a, show max 1 2 = 2 from rfl]
    dsimp only [P_prev, P_mid, P_after1]
    rw [show (List.range 2).reverse = [1, 0] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, linkOrdRow_def]
    simp_rw [ofPartList_rowLen_eq hp2, ofPartList_rowLen_eq hp1, ofPartList_rowLen_eq hp5]
    decide
  have hdomL : Dominates 0 1 (linkingLeft P_prev P_mid P_after1) := by rw [hL]; decide
  have hshift : linkingMinShift (linkingLeft P_prev P_mid P_after1)
      (linkingRight P_prev P_mid P_after1) = 1 := by rw [hL, hR]; decide
  have hb1 : P_mid.barred.IsVerticalStrip P_prev.barred :=
    isVertStrip_ofPartList hp3 hp1 (by decide)
  have ho1 : P_prev.ordinary.IsVerticalStrip P_mid.ordinary :=
    isVertStrip_ofPartList hp2 hp1 (by decide)
  have hb2 : P_mid.barred.IsVerticalStrip P_after1.barred :=
    isVertStrip_ofPartList hp3 hp4 (by decide)
  have ho2 : P_after1.ordinary.IsVerticalStrip P_mid.ordinary :=
    isVertStrip_ofPartList hp5 hp1 (by decide)
  have hWp : P_prev.barred.rowLen 0 ≤ 1 := by
    dsimp only [P_prev]; rw [ofPartList_rowLen_eq hp1]; simp
  have hword5 : twoStepColWord (0 : ℕ) 1 (fixedPairDiagram 5 1 P_prev)
      (fixedPairDiagram 5 2 P_mid) (fixedPairDiagram 5 2 P_after1) = [0, 1, 0, 1, 1] := by
    have hW5 : (fixedPairDiagram 5 2 P_after1).rowLen 0 ≤ 4 := by
      rw [rowLen_fixedPairDiagram_of_lt _ (by omega)]
      dsimp only [P_after1]; rw [ofPartList_rowLen_eq hp4, ofPartList_rowLen_eq hp5]; simp
    rw [twoStepColWord_fixed_eq_eval (W := 4) (l_p := [3, 1, 1, 1, 0])
      (l_m := [3, 2, 1, 1, 1]) (l_a := [4, 3, 2, 1, 1])
      hb1 ho1 hb2 ho2 (by omega) hWp hW5
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]; dsimp only [P_prev]
        simp_rw [ofPartList_rowLen_eq hp1, ofPartList_rowLen_eq hp2]; interval_cases i <;> simp)
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]; dsimp only [P_mid]
        simp_rw [ofPartList_rowLen_eq hp3, ofPartList_rowLen_eq hp1]; interval_cases i <;> simp)
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]; dsimp only [P_after1]
        simp_rw [ofPartList_rowLen_eq hp4, ofPartList_rowLen_eq hp5]; interval_cases i <;> simp)]
    decide
  have hword6 : twoStepColWord (0 : ℕ) 1 (fixedPairDiagram 6 1 P_prev)
      (fixedPairDiagram 6 2 P_mid) (fixedPairDiagram 6 2 P_after1) = [0, 1, 0, 0, 1, 1] := by
    have hW6 : (fixedPairDiagram 6 2 P_after1).rowLen 0 ≤ 4 := by
      rw [rowLen_fixedPairDiagram_of_lt _ (by omega)]
      dsimp only [P_after1]; rw [ofPartList_rowLen_eq hp4, ofPartList_rowLen_eq hp5]; simp
    rw [twoStepColWord_fixed_eq_eval (W := 4) (l_p := [3, 1, 1, 1, 1, 0])
      (l_m := [3, 2, 2, 1, 1, 1]) (l_a := [4, 3, 2, 2, 1, 1])
      hb1 ho1 hb2 ho2 (by omega) hWp hW6
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]; dsimp only [P_prev]
        simp_rw [ofPartList_rowLen_eq hp1, ofPartList_rowLen_eq hp2]; interval_cases i <;> simp)
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]; dsimp only [P_mid]
        simp_rw [ofPartList_rowLen_eq hp3, ofPartList_rowLen_eq hp1]; interval_cases i <;> simp)
      (fun i hi ↦ by
        rw [rowLen_fixedPairDiagram_of_lt _ hi]; dsimp only [P_after1]
        simp_rw [ofPartList_rowLen_eq hp4, ofPartList_rowLen_eq hp5]; interval_cases i <;> simp)]
    decide
  refine ⟨hmin, hL, hR, hdomL, hshift, fun N hN5 ↦ ?_,
    by rw [hword5]; decide, by rw [hword6]; decide⟩
  rw [dominates_linkingSeq_iff (by omega), hmin, hshift]
  exact ⟨fun h ↦ by omega, fun h ↦ ⟨hdomL, by omega⟩⟩

end Papers.arxiv_2507_22981
