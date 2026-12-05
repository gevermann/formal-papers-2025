module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Diophantine approximation of
   multiple zeta-star values", arXiv:2503.23286, https://arxiv.org/abs/2503.23286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.EulerSum

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Admissible Index Spaces, Total Order, and Nested Unit Harmonic Bounds

This module formalizes, under standard Lean axioms, the admissible index spaces $\mathcal{S}$,
$\mathcal{S}_r$, $\mathcal{T}$, the value set $\mathcal{Z}^\star = \zeta^\star(\mathcal{S})$, the
strict total order $\succ$ on $\mathcal{S}$ and $\mathcal{T}$, and Lemma `\label{one}` on nested
finite unit harmonic star sums from Sections 1 and 2 of Jiangtao Li, *Diophantine approximation of
multiple zeta-star values*
(`Diophantine_approximation_of_multiple_zeta-star_values.tex`,
`arXiv:2503.23286`).

## Main declarations

- `Papers.arxiv_2503_23286.IsAdmissibleIndex`,
  `Papers.arxiv_2503_23286.AdmissibleIndex`,
  `Papers.arxiv_2503_23286.AdmissibleIndexOfLen`,
  `Papers.arxiv_2503_23286.multipleZetaStarSet`: admissible finite tuples $\mathcal{S}$,
  depth-$r$ slice $\mathcal{S}_r$, and multiple zeta-star value set $\mathcal{Z}^\star$.
- `Papers.arxiv_2503_23286.IsAdmissibleInfSeq`,
  `Papers.arxiv_2503_23286.AdmissibleInfSeq`,
  `Papers.arxiv_2503_23286.prefixList`,
  `Papers.arxiv_2503_23286.seqOfAdmissibleIndex`: admissible infinite index sequences
  $\mathcal{T}$, finite prefixes, and canonical sequence lifts from $\mathcal{S}$.
- `Papers.arxiv_2503_23286.IndexGt`,
  `Papers.arxiv_2503_23286.InfSeqGt`: strict total order $\succ$ on finite tuples and infinite
  sequences, with irreflexivity, transitivity, and trichotomy.
- `Papers.arxiv_2503_23286.unsignedHarmonicStar_replicate_one_le`,
  `Papers.arxiv_2503_23286.unsignedHarmonicStar_replicate_one_lt`,
  `Papers.arxiv_2503_23286.tendsto_unsignedHarmonicStar_replicate_one`: nested unit harmonic
  bounds proving $\sum_{m \ge n_1 \ge \cdots \ge n_r \ge 1} \frac{1}{n_1 \cdots n_r} < m$ for
  $m \ge 2, r \ge 1$ and convergence to $m$ as $r \to +\infty$.
- `Papers.arxiv_2503_23286.hasSum_one_div_add_mul_add_one`: telescoping identity
  $\sum_{k=0}^\infty \frac{1}{(k + x)(k + x + 1)} = \frac{1}{x}$ for $x > 0$.

## Source correspondence

Corresponds to Section 1 (`lines 85–88, 124–127`) and Section 2 (`lines 233–315`) of
`Diophantine_approximation_of_multiple_zeta-star_values.tex`:
- **Section 1 (`lines 85–88, 124–127`)**: `IsAdmissibleIndex`, `multipleZetaStarSet`,
  `IsAdmissibleInfSeq`.
- **Section 2 (`lines 235–247`)**: `IndexGt`, `indexGt_append_singleton`, `indexGt_irrefl`,
  `indexGt_trans`, `indexGt_trichotomy`, `InfSeqGt`, `infSeqGt_irrefl`, `infSeqGt_trans`,
  `infSeqGt_trichotomy`.
- **Lemma `\label{one}` (`lines 259–314`)**: `unsignedHarmonicStar_replicate_one_lt` and
  `tendsto_unsignedHarmonicStar_replicate_one`.

## Formalization Notes

None for Sections 1–2.
-/

@[expose] public section

namespace Papers.arxiv_2503_23286

open Filter Finset
open scoped Topology

/-! ### Admissible Index Spaces and Value Set -/

section IndexSpaces

/-- Admissibility predicate for finite multiple zeta-star index tuples $(k_1, \dots, k_r)$:
$r \ge 1$, $k_1 \ge 2$, and $k_2, \dots, k_r \ge 1$. -/
def IsAdmissibleIndex (s : List ℕ) : Prop :=
  ∃ c cs, s = c :: cs ∧ 2 ≤ c ∧ ∀ x ∈ cs, 1 ≤ x

/-- Explicit unfolding of `IsAdmissibleIndex`. -/
theorem isAdmissibleIndex_def (s : List ℕ) :
    IsAdmissibleIndex s ↔ ∃ c cs, s = c :: cs ∧ 2 ≤ c ∧ ∀ x ∈ cs, 1 ≤ x :=
  Iff.rfl

/-- Characterization of `IsAdmissibleIndex` on `c :: cs`. -/
@[simp, grind =]
theorem isAdmissibleIndex_cons_iff (c : ℕ) (cs : List ℕ) :
    IsAdmissibleIndex (c :: cs) ↔ 2 ≤ c ∧ ∀ x ∈ cs, 1 ≤ x := by
  constructor
  · rintro ⟨c', cs', h, hc, hcs⟩
    injection h with h1 h2
    subst h1 h2
    exact ⟨hc, hcs⟩
  · rintro ⟨hc, hcs⟩
    exact ⟨c, cs, rfl, hc, hcs⟩

/-- Every admissible index tuple is nonempty. -/
theorem IsAdmissibleIndex.ne_nil {s : List ℕ} (hs : IsAdmissibleIndex s) : s ≠ [] := by
  rcases hs with ⟨c, cs, rfl, _, _⟩
  exact List.cons_ne_nil c cs

/-- Every admissible index tuple has length at least $1$. -/
theorem IsAdmissibleIndex.one_le_length {s : List ℕ} (hs : IsAdmissibleIndex s) : 1 ≤ s.length :=
  List.length_pos_of_ne_nil hs.ne_nil

/-- The leading entry of an admissible index tuple is at least $2$. -/
theorem IsAdmissibleIndex.two_le_head {s : List ℕ} (hs : IsAdmissibleIndex s) (hne : s ≠ []) :
    2 ≤ s.head hne := by
  rcases hs with ⟨c, cs, rfl, hc, _⟩
  exact hc

/-- Every entry of an admissible index tuple is at least $1$. -/
theorem IsAdmissibleIndex.one_le_mem {s : List ℕ} (hs : IsAdmissibleIndex s) {x : ℕ}
    (hx : x ∈ s) : 1 ≤ x := by
  rcases hs with ⟨c, cs, rfl, hc, hcs⟩
  rcases List.mem_cons.mp hx with rfl | hx'
  · omega
  · exact hcs x hx'

/-- Appending $k \ge 1$ to an admissible index tuple yields an admissible index tuple. -/
theorem IsAdmissibleIndex.append_singleton {s : List ℕ} (hs : IsAdmissibleIndex s) {k : ℕ}
    (hk : 1 ≤ k) : IsAdmissibleIndex (s ++ [k]) := by
  rcases hs with ⟨c, cs, rfl, hc, hcs⟩
  refine ⟨c, cs ++ [k], rfl, hc, fun x hx ↦ ?_⟩
  rcases List.mem_append.mp hx with hx' | hx'
  · exact hcs x hx'
  · rw [List.mem_singleton.mp hx']
    exact hk

/-- Any nonempty prefix of an admissible index tuple is admissible. -/
theorem IsAdmissibleIndex.take {s : List ℕ} (hs : IsAdmissibleIndex s) {r : ℕ} (hr : 1 ≤ r) :
    IsAdmissibleIndex (s.take r) := by
  rcases hs with ⟨c, cs, rfl, hc, hcs⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  refine ⟨c, cs.take r', rfl, hc, fun x hx ↦ hcs x (List.mem_of_mem_take hx)⟩

/-- For $c \ge 2$ and $r \in \mathbb{N}$, `c :: List.replicate r 1` is admissible. -/
theorem isAdmissibleIndex_cons_replicate_one {c : ℕ} (hc : 2 ≤ c) (r : ℕ) :
    IsAdmissibleIndex (c :: List.replicate r 1) :=
  ⟨c, List.replicate r 1, rfl, hc, fun x hx ↦ by rw [List.eq_of_mem_replicate hx]⟩

/-- The set $\mathcal{S}$ of admissible finite index tuples. -/
abbrev AdmissibleIndex : Type :=
  {s : List ℕ // IsAdmissibleIndex s}

/-- The set $\mathcal{S}_r$ of admissible finite index tuples of depth $r$. -/
abbrev AdmissibleIndexOfLen (r : ℕ) : Type :=
  {s : List ℕ // s.length = r ∧ IsAdmissibleIndex s}

/-- `AdmissibleIndex` is nonempty, witnessed by `[2]`. -/
instance instInhabitedAdmissibleIndex : Inhabited AdmissibleIndex :=
  ⟨⟨[2], ⟨2, [], rfl, le_rfl, fun _ h ↦ nomatch h⟩⟩⟩

/-- The set $\mathcal{Z}^\star =
\{\zeta^\star(k_1, \dots, k_r) \mid (k_1, \dots, k_r) \in \mathcal{S}\}$
of multiple zeta-star values. -/
noncomputable def multipleZetaStarSet : Set ℝ :=
  Set.range (fun s : AdmissibleIndex ↦ MultipleZeta.multipleZetaStar s.1)

/-- Explicit membership characterization of `multipleZetaStarSet`. -/
theorem mem_multipleZetaStarSet_iff {α : ℝ} :
    α ∈ multipleZetaStarSet ↔
      ∃ s : List ℕ, IsAdmissibleIndex s ∧ MultipleZeta.multipleZetaStar s = α := by
  simp only [multipleZetaStarSet, Set.mem_range, Subtype.exists, exists_prop]

/-- Admissibility predicate for infinite sequences $k : \mathbb{N} \to \mathbb{N}$ in $\mathcal{T}$
($0$-indexed, so $k(0) = k_1$): $k(0) \ge 2$, $k(i) \ge 1$ for all $i \ge 1$, and if $k(0) = 2$ then
$k(s) \ge 2$ for some $s \ge 1$. -/
def IsAdmissibleInfSeq (k : ℕ → ℕ) : Prop :=
  2 ≤ k 0 ∧ (∀ i : ℕ, 1 ≤ i → 1 ≤ k i) ∧ (k 0 = 2 → ∃ s : ℕ, 1 ≤ s ∧ 2 ≤ k s)

/-- Explicit unfolding of `IsAdmissibleInfSeq`. -/
theorem isAdmissibleInfSeq_def (k : ℕ → ℕ) :
    IsAdmissibleInfSeq k ↔
      2 ≤ k 0 ∧ (∀ i : ℕ, 1 ≤ i → 1 ≤ k i) ∧ (k 0 = 2 → ∃ s : ℕ, 1 ≤ s ∧ 2 ≤ k s) :=
  Iff.rfl

/-- Every entry of an admissible infinite sequence is at least $1$. -/
theorem IsAdmissibleInfSeq.one_le {k : ℕ → ℕ} (hk : IsAdmissibleInfSeq k) (i : ℕ) : 1 ≤ k i := by
  rcases i with _ | i
  · exact le_trans (by decide) hk.1
  · exact hk.2.1 (i + 1) (Nat.succ_pos i)

/-- The space $\mathcal{T}$ of admissible infinite index sequences. -/
abbrev AdmissibleInfSeq : Type :=
  {k : ℕ → ℕ // IsAdmissibleInfSeq k}

/-- `AdmissibleInfSeq` is nonempty, witnessed by the constant-$2$ sequence. -/
instance instInhabitedAdmissibleInfSeq : Inhabited AdmissibleInfSeq :=
  ⟨⟨fun _ ↦ 2, ⟨le_rfl, fun _ _ ↦ Nat.le_succ 1, fun _ ↦ ⟨1, le_rfl, le_rfl⟩⟩⟩⟩

/-- The length-$r$ prefix list $[k(0), \dots, k(r - 1)]$ of a sequence
$k : \mathbb{N} \to \mathbb{N}$. -/
def prefixList (k : ℕ → ℕ) (r : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin r ↦ k i)

/-- Explicit definition of `prefixList`. -/
theorem prefixList_def (k : ℕ → ℕ) (r : ℕ) :
    prefixList k r = List.ofFn (fun i : Fin r ↦ k i) :=
  rfl

/-- `prefixList k r` has length $r$. -/
@[simp, grind =]
theorem length_prefixList (k : ℕ → ℕ) (r : ℕ) : (prefixList k r).length = r := by
  simp only [prefixList, List.length_ofFn]

/-- `prefixList k 0` is the empty list. -/
@[simp, grind =]
theorem prefixList_zero (k : ℕ → ℕ) : prefixList k 0 = [] := by
  simp only [prefixList, List.ofFn_zero]

/-- `prefixList k (r + 1)` appends `k r` to `prefixList k r`. -/
@[simp]
theorem prefixList_succ (k : ℕ → ℕ) (r : ℕ) :
    prefixList k (r + 1) = prefixList k r ++ [k r] := by
  induction r generalizing k with
  | zero => simp [prefixList]
  | succ r ih =>
    rw [prefixList, List.ofFn_succ]
    conv_rhs => rw [prefixList, List.ofFn_succ, List.cons_append]
    congr 1
    simpa [prefixList, Fin.val_succ] using ih (fun i ↦ k (i + 1))

/-- Every nonempty prefix `prefixList k (r + 1)` of an admissible infinite sequence is
admissible. -/
theorem IsAdmissibleInfSeq.isAdmissibleIndex_prefixList {k : ℕ → ℕ} (hk : IsAdmissibleInfSeq k)
    (r : ℕ) : IsAdmissibleIndex (prefixList k (r + 1)) := by
  induction r with
  | zero =>
    rw [prefixList_succ, prefixList_zero, List.nil_append]
    exact ⟨k 0, [], rfl, hk.1, fun _ h ↦ nomatch h⟩
  | succ r ih =>
    rw [prefixList_succ]
    exact ih.append_singleton (hk.one_le (r + 1))

/-- Canonical infinite sequence in $\mathcal{T}$ associated to an admissible finite tuple $s$:
for $[c]$ ($c \ge 2$) it yields $(c + 1, 1, 1, \dots)$, and for $(s_1, \dots, s_{r-1}, s_r)$
($r \ge 2$) it yields $(s_1, \dots, s_{r-1}, s_r + 1, 1, 1, \dots)$. -/
def seqOfAdmissibleIndex (s : List ℕ) (hs : IsAdmissibleIndex s) : AdmissibleInfSeq where
  val i :=
    if h1 : i + 1 < s.length then s[i]'(Nat.lt_of_succ_lt h1)
    else if h2 : i + 1 = s.length then s[i]'(by omega) + 1
    else 1
  property := by
    have hlen : 1 ≤ s.length := hs.one_le_length
    have hne : s ≠ [] := hs.ne_nil
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      split_ifs with h1 h2
      · rw [← List.head_eq_getElem_zero hne]
        exact hs.two_le_head hne
      · have h0 : 0 < s.length := by omega
        have hle : 2 ≤ s[0]'h0 := by
          rw [← List.head_eq_getElem_zero hne]
          exact hs.two_le_head hne
        omega
      · omega
    · intro i _
      dsimp only
      split_ifs with h1 h2
      · exact hs.one_le_mem (List.getElem_mem _)
      · omega
      · exact le_rfl
    · intro h0
      dsimp only at h0
      split_ifs at h0 with h1 h2
      · refine ⟨s.length - 1, by omega, ?_⟩
        dsimp only
        simp only [Nat.sub_add_cancel hlen, lt_irrefl, ↓reduceDIte]
        have hmem : 1 ≤ s[s.length - 1]'(by omega) := hs.one_le_mem (List.getElem_mem _)
        omega
      · have h0' : 0 < s.length := by omega
        have hle : 2 ≤ s[0]'h0' := by
          rw [← List.head_eq_getElem_zero hne]
          exact hs.two_le_head hne
        omega
      · omega

/-- For $i + 1 < s.\mathrm{length}$, `seqOfAdmissibleIndex s hs` agrees with $s[i]$. -/
@[simp]
theorem seqOfAdmissibleIndex_apply_of_succ_lt (s : List ℕ) (hs : IsAdmissibleIndex s) {i : ℕ}
    (hi : i + 1 < s.length) :
    (seqOfAdmissibleIndex s hs).1 i = s[i]'(Nat.lt_of_succ_lt hi) := by
  simp [seqOfAdmissibleIndex, hi]

/-- At the last index $s.\mathrm{length} - 1$, `seqOfAdmissibleIndex s hs` equals
$s[s.\mathrm{length} - 1] + 1$. -/
@[simp]
theorem seqOfAdmissibleIndex_apply_last (s : List ℕ) (hs : IsAdmissibleIndex s) :
    (seqOfAdmissibleIndex s hs).1 (s.length - 1) =
      s[s.length - 1]'(Nat.sub_lt hs.one_le_length zero_lt_one) + 1 := by
  have hlen : 1 ≤ s.length := hs.one_le_length
  have h2 : (s.length - 1) + 1 = s.length := by omega
  simp [seqOfAdmissibleIndex, h2]

/-- Beyond `s.length`, `seqOfAdmissibleIndex s hs` equals $1$. -/
@[simp]
theorem seqOfAdmissibleIndex_apply_of_ge (s : List ℕ) (hs : IsAdmissibleIndex s) {i : ℕ}
    (hi : s.length ≤ i) : (seqOfAdmissibleIndex s hs).1 i = 1 := by
  have h1 : ¬ (i + 1 < s.length) := by omega
  have h2 : ¬ (i + 1 = s.length) := by omega
  simp only [seqOfAdmissibleIndex, h1, h2, ↓reduceDIte]

end IndexSpaces

/-! ### Strict Total Order on Finite and Infinite Index Spaces -/

section OrderRelation

/-- Strict total order $\succ$ on finite index tuples (`IndexGt s t` means $s \succ t$): either $t$
is a strict prefix of $s$, or $s$ and $t$ agree on the first $j$ entries and $s_j < t_j$. -/
def IndexGt (s t : List ℕ) : Prop :=
  (∃ h : t.length < s.length, ∀ (i : ℕ) (hi : i < t.length),
      s[i]'(Nat.lt_trans hi h) = t[i]) ∨
    ∃ (j : ℕ) (hjs : j < s.length) (hjt : j < t.length),
      (∀ (i : ℕ) (hij : i < j),
        s[i]'(Nat.lt_trans hij hjs) = t[i]'(Nat.lt_trans hij hjt)) ∧
      s[j]'hjs < t[j]'hjt

/-- Appending an entry $k$ gives $(s ++ [k]) \succ s$. -/
theorem indexGt_append_singleton (s : List ℕ) (k : ℕ) : IndexGt (s ++ [k]) s := by
  left
  refine ⟨by simp, fun i hi ↦ ?_⟩
  rw [List.getElem_append_left hi]

/-- `IndexGt` is irreflexive. -/
theorem indexGt_irrefl (s : List ℕ) : ¬ IndexGt s s := by
  rintro (⟨hlt, _⟩ | ⟨j, hjs, _, _, hlt⟩)
  · exact Nat.lt_irrefl _ hlt
  · exact Nat.lt_irrefl _ hlt

/-- `IndexGt` is transitive. -/
theorem indexGt_trans {s t u : List ℕ} (hst : IndexGt s t) (htu : IndexGt t u) :
    IndexGt s u := by
  rcases hst with ⟨h1, hp1⟩ | ⟨j1, h1s, h1t, heq1, hlt1⟩
  · rcases htu with ⟨h2, hp2⟩ | ⟨j2, h2t, h2u, heq2, hlt2⟩
    · left
      refine ⟨h2.trans h1, fun i hi ↦ ?_⟩
      rw [hp1 i (hi.trans h2), hp2 i hi]
    · right
      refine ⟨j2, h2t.trans h1, h2u, fun i hij ↦ ?_, ?_⟩
      · rw [hp1 i (hij.trans h2t), heq2 i hij]
      · rw [hp1 j2 h2t]
        exact hlt2
  · rcases htu with ⟨h2, hp2⟩ | ⟨j2, h2t, h2u, heq2, hlt2⟩
    · by_cases hj : j1 < u.length
      · right
        refine ⟨j1, h1s, hj, fun i hij ↦ ?_, ?_⟩
        · rw [heq1 i hij, hp2 i (hij.trans hj)]
        · rw [← hp2 j1 hj]
          exact hlt1
      · left
        refine ⟨Nat.lt_of_le_of_lt (Nat.not_lt.mp hj) h1s, fun i hi ↦ ?_⟩
        have hiu : i < j1 := Nat.lt_of_lt_of_le hi (Nat.not_lt.mp hj)
        rw [heq1 i hiu, hp2 i hi]
    · by_cases h12 : j1 < j2
      · right
        refine ⟨j1, h1s, h12.trans h2u, fun i hij ↦ ?_, ?_⟩
        · rw [heq1 i hij, heq2 i (hij.trans h12)]
        · rw [← heq2 j1 h12]
          exact hlt1
      · by_cases h21 : j2 < j1
        · right
          refine ⟨j2, h21.trans h1s, h2u, fun i hij ↦ ?_, ?_⟩
          · rw [heq1 i (hij.trans h21), heq2 i hij]
          · rw [heq1 j2 h21]
            exact hlt2
        · have heqj : j1 = j2 := by omega
          subst heqj
          right
          refine ⟨j1, h1s, h2u, fun i hij ↦ (heq1 i hij).trans (heq2 i hij),
            Nat.lt_trans hlt1 hlt2⟩

/-- First differing index of two distinct lists of equal length. -/
theorem exists_first_diff_of_ne {s t : List ℕ} (hne : s ≠ t)
    (hlen : s.length = t.length) :
    ∃ (j : ℕ) (hjs : j < s.length) (hjt : j < t.length),
      (∀ (i : ℕ) (hij : i < j),
        s[i]'(Nat.lt_trans hij hjs) = t[i]'(Nat.lt_trans hij hjt)) ∧
      s[j]'hjs ≠ t[j]'hjt := by
  classical
  have hex : ∃ j : ℕ, ∃ h : j < s.length, s[j]'h ≠ t[j]'(hlen ▸ h) := by
    by_contra hall
    push Not at hall
    exact hne (List.ext_getElem hlen fun i h1 h2 ↦ hall i h1)
  let j := Nat.find hex
  have hj_spec := Nat.find_spec hex
  rcases hj_spec with ⟨hjs, hdiff⟩
  refine ⟨j, hjs, hlen ▸ hjs, fun i hij ↦ ?_, hdiff⟩
  by_contra hne_i
  exact Nat.find_min hex hij ⟨Nat.lt_trans hij hjs, hne_i⟩

private lemma indexGt_of_lt_length {s t : List ℕ} (hlt_len : s.length < t.length) :
    IndexGt s t ∨ IndexGt t s := by
  classical
  by_cases hpref : ∀ (i : ℕ) (hi : i < s.length),
      t[i]'(Nat.lt_trans hi hlt_len) = s[i]
  · exact Or.inr (Or.inl ⟨hlt_len, hpref⟩)
  · push Not at hpref
    let j := Nat.find hpref
    have hj_spec := Nat.find_spec hpref
    rcases hj_spec with ⟨hjs, hdiff⟩
    have heq : ∀ (i : ℕ) (hij : i < j),
        s[i]'(Nat.lt_trans hij hjs) = t[i]'(Nat.lt_trans hij (Nat.lt_trans hjs hlt_len)) := by
      intro i hij
      by_contra hne_i
      exact Nat.find_min hpref hij ⟨Nat.lt_trans hij hjs, Ne.symm hne_i⟩
    rcases Nat.lt_or_gt_of_ne (Ne.symm hdiff) with hlt | hgt
    · exact Or.inl (Or.inr ⟨j, hjs, Nat.lt_trans hjs hlt_len, heq, hlt⟩)
    · exact Or.inr (Or.inr ⟨j, Nat.lt_trans hjs hlt_len, hjs,
        fun i hij ↦ (heq i hij).symm, hgt⟩)

/-- Trichotomy of `IndexGt` on finite lists of natural numbers. -/
theorem indexGt_trichotomy (s t : List ℕ) : IndexGt s t ∨ s = t ∨ IndexGt t s := by
  by_cases hst : s = t
  · exact Or.inr (Or.inl hst)
  by_cases hlen : s.length = t.length
  · rcases exists_first_diff_of_ne hst hlen with ⟨j, hjs, hjt, heq, hdiff⟩
    rcases Nat.lt_or_gt_of_ne hdiff with hlt | hgt
    · exact Or.inl (Or.inr ⟨j, hjs, hjt, heq, hlt⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨j, hjt, hjs, fun i hij ↦ (heq i hij).symm, hgt⟩))
  rcases Nat.lt_or_gt_of_ne hlen with hlt_len | hgt_len
  · rcases indexGt_of_lt_length hlt_len with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  · rcases indexGt_of_lt_length hgt_len with h1 | h2
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h2

/-- Strict total order $\succ$ on infinite sequences $k, m : \mathbb{N} \to \mathbb{N}$:
$k \succ m$ iff $k$ and $m$ agree on $0, \dots, j - 1$ and $k(j) < m(j)$ for some $j \ge 0$. -/
def InfSeqGt (k m : ℕ → ℕ) : Prop :=
  ∃ j : ℕ, (∀ i < j, k i = m i) ∧ k j < m j

/-- `InfSeqGt` is irreflexive. -/
theorem infSeqGt_irrefl (k : ℕ → ℕ) : ¬ InfSeqGt k k := by
  rintro ⟨j, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

/-- `InfSeqGt` is transitive. -/
theorem infSeqGt_trans {k m n : ℕ → ℕ} (hkm : InfSeqGt k m) (hmn : InfSeqGt m n) :
    InfSeqGt k n := by
  rcases hkm with ⟨j1, heq1, hlt1⟩
  rcases hmn with ⟨j2, heq2, hlt2⟩
  by_cases h12 : j1 < j2
  · refine ⟨j1, fun i hij ↦ (heq1 i hij).trans (heq2 i (Nat.lt_trans hij h12)), ?_⟩
    rw [← heq2 j1 h12]
    exact hlt1
  · by_cases h21 : j2 < j1
    · refine ⟨j2, fun i hij ↦ (heq1 i (Nat.lt_trans hij h21)).trans (heq2 i hij), ?_⟩
      rw [heq1 j2 h21]
      exact hlt2
    · have heq : j1 = j2 := by omega
      subst heq
      exact ⟨j1, fun i hij ↦ (heq1 i hij).trans (heq2 i hij), Nat.lt_trans hlt1 hlt2⟩

/-- Trichotomy of `InfSeqGt` on `ℕ → ℕ`. -/
theorem infSeqGt_trichotomy (k m : ℕ → ℕ) : InfSeqGt k m ∨ k = m ∨ InfSeqGt m k := by
  classical
  by_cases hkm : k = m
  · exact Or.inr (Or.inl hkm)
  have hex : ∃ j : ℕ, k j ≠ m j := by
    by_contra hall
    push Not at hall
    exact hkm (funext hall)
  let j := Nat.find hex
  have hdiff : k j ≠ m j := Nat.find_spec hex
  have heq : ∀ i < j, k i = m i := by
    intro i hij
    by_contra hne_i
    exact Nat.find_min hex hij hne_i
  rcases Nat.lt_or_gt_of_ne hdiff with hlt | hgt
  · exact Or.inl ⟨j, heq, hlt⟩
  · exact Or.inr (Or.inr ⟨j, fun i hij ↦ (heq i hij).symm, hgt⟩)

end OrderRelation

/-! ### Nested Finite Unit Harmonic Sums (Lemma `\label{one}`) and Telescoping -/

section UnitHarmonicBounds

private lemma unsignedHarmonicStar_replicate_one_eq_sum {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    MultipleZeta.unsignedHarmonicStar m (List.replicate r 1) =
      ∑ k ∈ Finset.range (r + 1),
        (1 / (m : ℝ) ^ k) *
          MultipleZeta.unsignedHarmonicStar (m - 1) (List.replicate (r - k) 1) := by
  induction r with
  | zero =>
    simp [MultipleZeta.unsignedHarmonicStar_nil]
  | succ r ih =>
    have hm1 : 1 ≤ m := by omega
    rw [List.replicate_succ, MultipleZeta.unsignedHarmonicStar_cons hm1 1 (List.replicate r 1),
      ← List.replicate_succ, ih, Finset.mul_sum, Finset.sum_range_succ' _ (r + 1), pow_zero,
      div_one, one_mul, Nat.sub_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, one_div_mul_one_div, pow_one, ← pow_succ', Nat.succ_sub_succ]

private lemma geom_sum_one_div_mul_pred_lt {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ((m - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (n + 1), (1 / (m : ℝ)) ^ k < (m : ℝ) := by
  have hne : (1 / (m : ℝ)) ≠ 1 := by
    apply ne_of_lt
    rw [div_lt_one (by positivity)]
    exact Nat.one_lt_cast.mpr (by omega)
  rw [geom_sum_eq hne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hsub : (1 : ℝ) - 1 / (m : ℝ) = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa only [Nat.cast_one] using Nat.cast_sub (by omega : 1 ≤ m)
    rw [hcast]
    field_simp [hm_ne]
  rw [hsub]
  have hnum : (1 : ℝ) - (1 / (m : ℝ)) ^ (n + 1) < 1 := by
    have : (0 : ℝ) < (1 / (m : ℝ)) ^ (n + 1) := by positivity
    linarith
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
  have hdiv : ((1 : ℝ) - (1 / (m : ℝ)) ^ (n + 1)) / (((m - 1 : ℕ) : ℝ) / (m : ℝ)) <
      1 / (((m - 1 : ℕ) : ℝ) / (m : ℝ)) :=
    div_lt_div_of_pos_right hnum hden_pos
  have hinv : 1 / (((m - 1 : ℕ) : ℝ) / (m : ℝ)) = (m : ℝ) / ((m - 1 : ℕ) : ℝ) := by
    rw [one_div, inv_div]
  rw [hinv] at hdiv
  calc
    ((m - 1 : ℕ) : ℝ) * (((1 : ℝ) - (1 / (m : ℝ)) ^ (n + 1)) /
        (((m - 1 : ℕ) : ℝ) / (m : ℝ))) <
        ((m - 1 : ℕ) : ℝ) * ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) :=
      mul_lt_mul_of_pos_left hdiv hm1_pos
    _ = (m : ℝ) := mul_div_cancel₀ _ hm1_pos.ne'

/-- For $m \ge 1$ and $r \in \mathbb{N}$, the finite unit harmonic star sum
$H_m^\star(\{1\}^r)$ is bounded above by $m$. -/
theorem unsignedHarmonicStar_replicate_one_le (m r : ℕ) (hm : 1 ≤ m) :
    MultipleZeta.unsignedHarmonicStar m (List.replicate r 1) ≤ (m : ℝ) := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp only [Nat.zero_add, MultipleZeta.unsignedHarmonicStar_one, Nat.cast_one, le_rfl]
    · have hm2 : 2 ≤ m + 2 := by omega
      have hm1 : 1 ≤ m + 1 := by omega
      rw [unsignedHarmonicStar_replicate_one_eq_sum hm2 r]
      have hterm : ∀ k ∈ Finset.range (r + 1),
          (1 / ((m + 2 : ℕ) : ℝ) ^ k) *
            MultipleZeta.unsignedHarmonicStar (m + 1) (List.replicate (r - k) 1) ≤
          ((m + 1 : ℕ) : ℝ) * (1 / ((m + 2 : ℕ) : ℝ)) ^ k := by
        intro k _
        rw [one_div_pow, mul_comm ((m + 1 : ℕ) : ℝ)]
        exact mul_le_mul_of_nonneg_left (ih (r - k) hm1) (by positivity)
      calc
        ∑ k ∈ Finset.range (r + 1),
            (1 / ((m + 2 : ℕ) : ℝ) ^ k) *
              MultipleZeta.unsignedHarmonicStar (m + 1) (List.replicate (r - k) 1) ≤
            ∑ k ∈ Finset.range (r + 1),
              ((m + 1 : ℕ) : ℝ) * (1 / ((m + 2 : ℕ) : ℝ)) ^ k :=
          Finset.sum_le_sum hterm
        _ = ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (r + 1), (1 / ((m + 2 : ℕ) : ℝ)) ^ k := by
          rw [← Finset.mul_sum]
        _ ≤ ((m + 2 : ℕ) : ℝ) :=
          (geom_sum_one_div_mul_pred_lt hm2 r).le

/-- For $r \ge 1$ and $m \ge 2$, the nested unit harmonic star sum satisfies the strict upper bound
$\sum_{m \ge n_1 \ge \cdots \ge n_r \ge 1} \frac{1}{n_1 \cdots n_r} < m$. -/
theorem unsignedHarmonicStar_replicate_one_lt {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    MultipleZeta.unsignedHarmonicStar m (List.replicate r 1) < (m : ℝ) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  rw [unsignedHarmonicStar_replicate_one_eq_sum hm (r' + 1)]
  have hm1 : 1 ≤ m - 1 := by omega
  calc
    (∑ k ∈ Finset.range (r' + 2),
        (1 / (m : ℝ) ^ k) *
          MultipleZeta.unsignedHarmonicStar (m - 1) (List.replicate (r' + 1 - k) 1)) ≤
        ∑ k ∈ Finset.range (r' + 2), ((m - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) ^ k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [one_div_pow, mul_comm ((m - 1 : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (unsignedHarmonicStar_replicate_one_le (m - 1) (r' + 1 - k) hm1) (by positivity)
    _ = ((m - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (r' + 2), (1 / (m : ℝ)) ^ k := by
      rw [← Finset.mul_sum]
    _ < (m : ℝ) := geom_sum_one_div_mul_pred_lt hm (r' + 1)

/-- For any fixed integer $m \ge 1$ (and in particular $m \ge 2$),
$\lim_{r \to +\infty} \sum_{m \ge n_1 \ge \cdots \ge n_r \ge 1} \frac{1}{n_1 \cdots n_r} = m$. -/
theorem tendsto_unsignedHarmonicStar_replicate_one {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun r : ℕ ↦ MultipleZeta.unsignedHarmonicStar m (List.replicate r 1))
      atTop (𝓝 (m : ℝ)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp only [Nat.zero_add, MultipleZeta.unsignedHarmonicStar_one, Nat.cast_one]
      exact tendsto_const_nhds
    · have hm2 : 2 ≤ m + 2 := by omega
      have hm1 : 1 ≤ m + 1 := by omega
      have hrew : (fun r : ℕ ↦ MultipleZeta.unsignedHarmonicStar (m + 2) (List.replicate r 1)) =
          fun r : ℕ ↦ ∑' k : ℕ,
            if k ≤ r then
              (1 / ((m + 2 : ℕ) : ℝ) ^ k) *
                MultipleZeta.unsignedHarmonicStar (m + 1) (List.replicate (r - k) 1)
            else 0 := by
        ext r
        rw [unsignedHarmonicStar_replicate_one_eq_sum hm2 r,
          tsum_eq_sum (s := Finset.range (r + 1))]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp [hkr]
        · intro k hk
          have hkr : ¬ k ≤ r := by
            rw [Finset.mem_range, Nat.lt_succ_iff] at hk
            exact hk
          simp [hkr]
      rw [hrew]
      have hgeom_lt : (1 / ((m + 2 : ℕ) : ℝ)) < 1 := by
        rw [div_lt_one (by positivity)]
        exact Nat.one_lt_cast.mpr (by omega)
      have hbound_sum : Summable (fun k : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (1 / ((m + 2 : ℕ) : ℝ)) ^ k) :=
        Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) hgeom_lt)
      have hpt : ∀ k : ℕ, Tendsto
          (fun r : ℕ ↦ if k ≤ r then
            (1 / ((m + 2 : ℕ) : ℝ) ^ k) *
              MultipleZeta.unsignedHarmonicStar (m + 1) (List.replicate (r - k) 1)
          else 0)
          atTop (𝓝 ((1 / ((m + 2 : ℕ) : ℝ) ^ k) * ((m + 1 : ℕ) : ℝ))) := by
        intro k
        have hshift : Tendsto
            (fun r : ℕ ↦ (1 / ((m + 2 : ℕ) : ℝ) ^ k) *
              MultipleZeta.unsignedHarmonicStar (m + 1) (List.replicate (r - k) 1))
            atTop (𝓝 ((1 / ((m + 2 : ℕ) : ℝ) ^ k) * ((m + 1 : ℕ) : ℝ))) :=
          Tendsto.const_mul _ ((ih hm1).comp (tendsto_sub_atTop_nat k))
        refine hshift.congr' ?_
        filter_upwards [eventually_ge_atTop k] with r hr
        simp [hr]
      have hdom : ∀ᶠ r : ℕ in atTop, ∀ k : ℕ,
          ‖if k ≤ r then
            (1 / ((m + 2 : ℕ) : ℝ) ^ k) *
              MultipleZeta.unsignedHarmonicStar (m + 1) (List.replicate (r - k) 1)
          else 0‖ ≤ ((m + 1 : ℕ) : ℝ) * (1 / ((m + 2 : ℕ) : ℝ)) ^ k := by
        refine Filter.Eventually.of_forall fun r k ↦ ?_
        split_ifs with hkr
        · rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
              (MultipleZeta.unsignedHarmonicStar_nonneg _ _)), one_div_pow,
            mul_comm ((m + 1 : ℕ) : ℝ)]
          exact mul_le_mul_of_nonneg_left
            (unsignedHarmonicStar_replicate_one_le (m + 1) (r - k) hm1) (by positivity)
        · rw [norm_zero]
          positivity
      have hlim := tendsto_tsum_of_dominated_convergence hbound_sum hpt hdom
      have htsum : (∑' k : ℕ, (1 / ((m + 2 : ℕ) : ℝ) ^ k) * ((m + 1 : ℕ) : ℝ)) =
          ((m + 2 : ℕ) : ℝ) := by
        have heq : (fun k : ℕ ↦ (1 / ((m + 2 : ℕ) : ℝ) ^ k) * ((m + 1 : ℕ) : ℝ)) =
            fun k : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (1 / ((m + 2 : ℕ) : ℝ)) ^ k := by
          ext k
          rw [one_div_pow, mul_comm]
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hgeom_lt]
        have hsub : (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ) =
            ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
          have hpos : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
          push_cast
          ring
        rw [hsub, inv_div]
        have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        exact mul_div_cancel₀ _ hpos
      rwa [htsum] at hlim

/-- Telescoping series $\sum_{k=0}^\infty \frac{1}{(k + x)(k + x + 1)} = \frac{1}{x}$
for $x > 0$. -/
theorem hasSum_one_div_add_mul_add_one {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + x) * ((k : ℝ) + x + 1))) (1 / x) := by
  have hc_pos : 0 < min 1 x := lt_min zero_lt_one hx
  have hsum2 : Summable (fun k : ℕ ↦ (1 / (min 1 x) ^ 2) * (1 / ((k + 1 : ℝ) ^ 2))) := by
    refine Summable.mul_left _ ?_
    have h := ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).comp_injective
      (add_left_injective 1)
    simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using h
  have hsummable : Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + x) * ((k : ℝ) + x + 1))) := by
    refine hsum2.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmin_le : min 1 x * ((k : ℝ) + 1) ≤ (k : ℝ) + x := by
      by_cases hx1 : 1 ≤ x
      · rw [min_eq_left hx1, one_mul]
        linarith
      · push Not at hx1
        rw [min_eq_right hx1.le]
        nlinarith
    have hmin_le' : min 1 x * ((k : ℝ) + 1) ≤ (k : ℝ) + x + 1 := by linarith
    have hprod_le : (min 1 x * ((k : ℝ) + 1)) ^ 2 ≤ ((k : ℝ) + x) * ((k : ℝ) + x + 1) := by
      rw [sq]
      exact mul_le_mul hmin_le hmin_le' (by positivity) (by positivity)
    calc
      1 / (((k : ℝ) + x) * ((k : ℝ) + x + 1)) ≤ 1 / ((min 1 x * ((k : ℝ) + 1)) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hprod_le
      _ = (1 / (min 1 x) ^ 2) * (1 / ((k + 1 : ℝ) ^ 2)) := by
        rw [mul_pow, one_div_mul_one_div]
  rw [hsummable.hasSum_iff_tendsto_nat]
  have hpart : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, 1 / (((k : ℝ) + x) * ((k : ℝ) + x + 1))) =
        1 / x - 1 / ((n : ℝ) + x) := by
    intro n
    have hterm : ∀ k : ℕ, 1 / (((k : ℝ) + x) * ((k : ℝ) + x + 1)) =
        1 / ((k : ℝ) + x) - 1 / (((k + 1 : ℕ) : ℝ) + x) := by
      intro k
      have h1 : (k : ℝ) + x ≠ 0 := by positivity
      have h2 : ((k + 1 : ℕ) : ℝ) + x ≠ 0 := by positivity
      push_cast
      field_simp [h1, h2]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + x)) n]
    simp
  simp_rw [hpart]
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub hlim

/-- `tsum` corollary of `hasSum_one_div_add_mul_add_one`. -/
theorem tsum_one_div_add_mul_add_one {x : ℝ} (hx : 0 < x) :
    (∑' k : ℕ, 1 / (((k : ℝ) + x) * ((k : ℝ) + x + 1))) = 1 / x :=
  (hasSum_one_div_add_mul_add_one hx).tsum_eq

end UnitHarmonicBounds

end Papers.arxiv_2503_23286
