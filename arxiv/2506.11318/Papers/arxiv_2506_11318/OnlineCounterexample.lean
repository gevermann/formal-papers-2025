module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Monteiro, Vinicius dos Santos,
   "String Matching with a Dynamic Pattern", arXiv:2506.11318, https://arxiv.org/abs/2506.11318.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11318.OnlineText
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample to Section 7's Amortized Bound Under Substring Copy (`th:online`)

Constructs compiling, zero-sorry disproofs on standard Lean axioms for the `copySub` case of
Section 7 (`main.tex:587, 603-621`) of Monteiro & dos Santos, *"String Matching with a Dynamic
Pattern"* (`arXiv:2506.11318`):

* `online_copy_piece_increase_unbounded`: starting from a maximal initial state
  (`T₀ = 2^{2N+3}`, `P₀ = 1 :: 0^N`, `|P₀| < |T₀|`) and performing `N` left text extensions with
  `0`, a single admissible `copySub 1 (N + 1) 0` increases the pre-merge piece count by `N`
  (from `N + 1` to `2 * N + 1`) and triggers `N - 1` `frontMerge` concatenations, refuting the
  proof claim *"Every operation increases the number of elements by a constant"* (`main.tex:610`).
* `online_copy_refutes_amortized_log`: repeating the 2-operation cycle
  `(copySub 1 (N + 1) 0, deleteSub 0 N)` `R` times on fixed text of length `3 * N + 3` maintains
  `|P| < |T|` at every step while executing `R * (N - 1)` `frontMerge` concatenations, refuting
  any `O(log |T|)` amortized bound (`th:online`, `main.tex:603-621`) when `copySub` is included.
-/

public section

namespace Papers.arxiv_2506_11318

section CopySubCounterexample

/-- Helper: `1` does not occur in `List.replicate k 0 ++ List.replicate m 2`. -/
private theorem not_occurs_one_in_zeros_twos (k m : ℕ) (Q : List ℕ) (h1 : 1 ∈ Q) :
    ¬ Occurs Q (List.replicate k 0 ++ List.replicate m 2) := by
  intro hocc
  obtain ⟨i, _, hpre⟩ := occurs_iff.mp hocc
  have hmem : 1 ∈ List.replicate k 0 ++ List.replicate m 2 :=
    List.mem_of_mem_drop (hpre.subset h1)
  simp only [List.mem_append, List.mem_replicate] at hmem
  rcases hmem with ⟨_, h0⟩ | ⟨_, h2⟩ <;> omega

/-- Helper: `0` does not occur in `List.replicate m 2`. -/
private theorem not_occurs_zero_in_twos (m : ℕ) (Q : List ℕ) (h0 : 0 ∈ Q) :
    ¬ Occurs Q (List.replicate m 2) := by
  intro hocc
  obtain ⟨i, _, hpre⟩ := occurs_iff.mp hocc
  have hmem : 0 ∈ List.replicate m 2 := List.mem_of_mem_drop (hpre.subset h0)
  simp only [List.mem_replicate] at hmem
  omega

/-- Helper: `List.replicate a 0` occurs at index `0` of
`List.replicate N 0 ++ List.replicate m 2` whenever `a ≤ N`. -/
private theorem occurs_zeros_prefix {a N m : ℕ} (ha : a ≤ N) (hm : 0 < m) :
    Occurs (List.replicate a 0) (List.replicate N 0 ++ List.replicate m 2) := by
  refine occurs_iff.mpr ⟨0, by simp; omega, ?_⟩
  rw [List.drop_zero]
  have hsplit : List.replicate N 0 = List.replicate a 0 ++ List.replicate (N - a) 0 := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hsplit, List.append_assoc]
  exact List.prefix_append _ _

private theorem flatten_replicate_singleton (n : ℕ) :
    (List.replicate n ([0] : List ℕ)).flatten = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- Helper: `frontMerge` on a tree whose entries start with `([1], sr₁) :: ([0], sr₂)`
performs `0` merges when `1` does not occur in `T`. -/
private theorem frontMerge_stops_at_one {T : List ℕ} {t : PartTree ℕ} {sr₁ sr₂ : ℕ × ℕ}
    {rest : List (List ℕ × (ℕ × ℕ))}
    (havl : t.IsAVL) (hT1 : ∀ Q, 1 ∈ Q → ¬ Occurs Q T)
    (hent : t.toEntries = ([1], sr₁) :: ([0], sr₂) :: rest)
    (hr₁ : sr₁ = suffixRange T [1]) (hr₂ : sr₂ = suffixRange T [0]) :
    (frontMerge T t).1 = t ∧ (frontMerge T t).2.2 = 0 := by
  have hnp : 2 ≤ t.numPieces := by rw [havl.numPieces_eq, hent]; simp
  have hne : t ≠ .nil := by intro h; rw [h, PartTree.toEntries_nil] at hent; cases hent
  obtain ⟨t₁, e₁, s₁, hpop1, ht₁_avl, ht_ent, _, _, _⟩ := PartTree.popMin_spec havl hne
  have heq1 : e₁ = ([1], sr₁) ∧ t₁.toEntries = ([0], sr₂) :: rest :=
    List.cons.inj (ht_ent.symm.trans hent)
  have ht₁ne : t₁ ≠ .nil := by
    intro h; rw [h, PartTree.toEntries_nil] at heq1; cases heq1.2
  obtain ⟨t₂, e₂, s₂, hpop2, _, ht₁_ent, _, _, _⟩ := PartTree.popMin_spec ht₁_avl ht₁ne
  have heq2 : e₂ = ([0], sr₂) ∧ t₂.toEntries = rest :=
    List.cons.inj (ht₁_ent.symm.trans heq1.2)
  have hsr : concatRangeFull T 1 1 sr₁ sr₂ = suffixRange T [1, 0] := by
    rw [hr₁, hr₂]; exact concatRangeFull_eq_suffixRange T [1] [0]
  have hnot : ¬ (concatRangeFull T 1 1 sr₁ sr₂).1 < (concatRangeFull T 1 1 sr₁ sr₂).2 := by
    rw [hsr]
    intro hlt
    exact hT1 [1, 0] (by simp) ((occurs_iff_suffixRange_lt T [1, 0]).mpr hlt)
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t.numPieces ≠ 0) with ⟨f, hf⟩
  rw [frontMerge_eq_aux, hf]
  rw [heq1.1] at hpop1
  rw [heq2.1] at hpop2
  rw [frontMergeAux_succ_of_popMin f hpop1 hpop2]
  simp only [List.length_singleton]
  rw [ite_eq_right hnot]
  exact ⟨rfl, rfl⟩

/-- Helper: running `frontMergeAux` on a tree whose entries are
`(replicate a 0, sr_a) :: replicate k ([0], sr_0) ++ ([1], sr_1) :: rest`
(with `a + k = N`, `a ≥ 1`, `T = replicate N 0 ++ replicate (2*N + 3) 2`) performs EXACTLY `k`
merges and leaves `(replicate N 0, suffixRange T (replicate N 0)) :: ([1], sr_1) :: rest`. -/
private theorem frontMergeAux_merges_zeros (N : ℕ) (k a fuel : ℕ)
    {t : PartTree ℕ} {rest : List (List ℕ × (ℕ × ℕ))}
    (ha : 1 ≤ a) (hak : a + k = N) (hfuel : t.numPieces ≤ fuel)
    (havl : t.IsAVL)
    (hent : t.toEntries =
      (List.replicate a 0, suffixRange (List.replicate N 0 ++ List.replicate (2 * N + 3) 2)
        (List.replicate a 0)) ::
      List.replicate k
        ([0], suffixRange (List.replicate N 0 ++ List.replicate (2 * N + 3) 2) [0]) ++
      ([1], suffixRange (List.replicate N 0 ++ List.replicate (2 * N + 3) 2) [1]) :: rest) :
    let T := List.replicate N 0 ++ List.replicate (2 * N + 3) 2
    let res := frontMergeAux fuel T t
    res.1.IsAVL ∧
      res.1.toEntries =
        (List.replicate N 0, suffixRange T (List.replicate N 0)) ::
        ([1], suffixRange T [1]) :: rest ∧
      res.2.2 = k := by
  induction k generalizing a fuel t with
  | zero =>
    have haN : a = N := by omega
    subst a
    set T := List.replicate N 0 ++ List.replicate (2 * N + 3) 2
    have hnp : 2 ≤ t.numPieces := by rw [havl.numPieces_eq, hent]; simp
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0) with ⟨fuel', rfl⟩
    have hne : t ≠ .nil := by intro h; rw [h, PartTree.toEntries_nil] at hent; cases hent
    obtain ⟨t₁, e₁, s₁, hpop1, ht₁_avl, ht_ent, _, _, _⟩ := PartTree.popMin_spec havl hne
    have hent' : t.toEntries =
        (List.replicate N 0, suffixRange T (List.replicate N 0)) ::
        ([1], suffixRange T [1]) :: rest := by simpa [T] using hent
    have heq1 : e₁ = (List.replicate N 0, suffixRange T (List.replicate N 0)) ∧
        t₁.toEntries = ([1], suffixRange T [1]) :: rest :=
      List.cons.inj (ht_ent.symm.trans hent')
    have ht₁ne : t₁ ≠ .nil := by
      intro h; rw [h, PartTree.toEntries_nil] at heq1; cases heq1.2
    obtain ⟨t₂, e₂, s₂, hpop2, _, ht₁_ent, _, _, _⟩ := PartTree.popMin_spec ht₁_avl ht₁ne
    have heq2 : e₂ = ([1], suffixRange T [1]) ∧ t₂.toEntries = rest :=
      List.cons.inj (ht₁_ent.symm.trans heq1.2)
    have hsr : concatRangeFull T (List.replicate N 0).length 1
        (suffixRange T (List.replicate N 0)) (suffixRange T [1]) =
        suffixRange T (List.replicate N 0 ++ [1]) :=
      concatRangeFull_eq_suffixRange T (List.replicate N 0) [1]
    have hnot : ¬ (concatRangeFull T (List.replicate N 0).length 1
        (suffixRange T (List.replicate N 0)) (suffixRange T [1])).1 <
        (concatRangeFull T (List.replicate N 0).length 1
        (suffixRange T (List.replicate N 0)) (suffixRange T [1])).2 := by
      rw [hsr]
      intro hlt
      exact not_occurs_one_in_zeros_twos N (2 * N + 3) (List.replicate N 0 ++ [1]) (by simp)
        ((occurs_iff_suffixRange_lt T _).mpr hlt)
    rw [heq1.1] at hpop1
    rw [heq2.1] at hpop2
    dsimp only
    rw [frontMergeAux_succ_of_popMin fuel' hpop1 hpop2]
    simp only [List.length_singleton]
    rw [ite_eq_right hnot]
    exact ⟨havl, hent', rfl⟩
  | succ k' ih =>
    set T := List.replicate N 0 ++ List.replicate (2 * N + 3) 2
    have hnp : 2 ≤ t.numPieces := by rw [havl.numPieces_eq, hent]; simp; omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0) with ⟨fuel', rfl⟩
    have hne : t ≠ .nil := by intro h; rw [h, PartTree.toEntries_nil] at hent; cases hent
    obtain ⟨t₁, e₁, s₁, hpop1, ht₁_avl, ht_ent, _, _, _⟩ := PartTree.popMin_spec havl hne
    have hent' : t.toEntries =
        (List.replicate a 0, suffixRange T (List.replicate a 0)) ::
        ([0], suffixRange T [0]) ::
        (List.replicate k' ([0], suffixRange T [0]) ++
          ([1], suffixRange T [1]) :: rest) := by
      simpa [T, List.replicate_succ] using hent
    have heq1 : e₁ = (List.replicate a 0, suffixRange T (List.replicate a 0)) ∧
        t₁.toEntries = ([0], suffixRange T [0]) ::
          (List.replicate k' ([0], suffixRange T [0]) ++ ([1], suffixRange T [1]) :: rest) :=
      List.cons.inj (ht_ent.symm.trans hent')
    have ht₁ne : t₁ ≠ .nil := by
      intro h; rw [h, PartTree.toEntries_nil] at heq1; cases heq1.2
    obtain ⟨t₂, e₂, s₂, hpop2, ht₂_avl, ht₁_ent, _, _, _⟩ := PartTree.popMin_spec ht₁_avl ht₁ne
    have heq2 : e₂ = ([0], suffixRange T [0]) ∧
        t₂.toEntries = List.replicate k' ([0], suffixRange T [0]) ++
          ([1], suffixRange T [1]) :: rest :=
      List.cons.inj (ht₁_ent.symm.trans heq1.2)
    have hrep_app : List.replicate a 0 ++ [0] = List.replicate (a + 1) 0 := by
      rw [List.replicate_succ']
    have hsr : concatRangeFull T (List.replicate a 0).length 1
        (suffixRange T (List.replicate a 0)) (suffixRange T [0]) =
        suffixRange T (List.replicate (a + 1) 0) := by
      rw [← hrep_app]
      exact concatRangeFull_eq_suffixRange T (List.replicate a 0) [0]
    have hlt : (concatRangeFull T (List.replicate a 0).length 1
        (suffixRange T (List.replicate a 0)) (suffixRange T [0])).1 <
        (concatRangeFull T (List.replicate a 0).length 1
        (suffixRange T (List.replicate a 0)) (suffixRange T [0])).2 := by
      rw [hsr]
      exact (occurs_iff_suffixRange_lt T _).mp (occurs_zeros_prefix (by omega) (by omega))
    rw [heq1.1] at hpop1
    rw [heq2.1] at hpop2
    dsimp only
    rw [frontMergeAux_succ_of_popMin fuel' hpop1 hpop2]
    simp only [List.length_singleton]
    rw [ite_eq_left hlt]
    obtain ⟨hj_avl, hj_ent, _, _, _⟩ :=
      PartTree.joinWith_spec (Q := List.replicate a 0 ++ [0])
        (sr := concatRangeFull T (List.replicate a 0).length 1
          (suffixRange T (List.replicate a 0)) (suffixRange T [0]))
        PartTree.isAVL_nil ht₂_avl
    have hj_ent' :
        (PartTree.joinWith (List.replicate a 0 ++ [0])
          (concatRangeFull T (List.replicate a 0).length 1
            (suffixRange T (List.replicate a 0)) (suffixRange T [0])) .nil t₂).1.toEntries =
        (List.replicate (a + 1) 0, suffixRange T (List.replicate (a + 1) 0)) ::
        List.replicate k' ([0], suffixRange T [0]) ++ ([1], suffixRange T [1]) :: rest := by
      rw [hj_ent, PartTree.toEntries_nil, List.nil_append, hrep_app, hsr, heq2.2]; rfl
    have hj_np :
        (PartTree.joinWith (List.replicate a 0 ++ [0])
          (concatRangeFull T (List.replicate a 0).length 1
            (suffixRange T (List.replicate a 0)) (suffixRange T [0])) .nil t₂).1.numPieces + 1 =
          t.numPieces := by
      rw [hj_avl.numPieces_eq, havl.numPieces_eq, hj_ent', hent']
      simp
    obtain ⟨h1, h2, h3⟩ := ih (a + 1) fuel' (by omega) (by omega) (by omega) hj_avl hj_ent'
    exact ⟨h1, h2, by dsimp only; omega⟩

/-- Initial maximal state for the `copySub` counterexample of parameter `N`:
`T₀ = replicate (2 * N + 3) 2`, `P₀ = 1 :: replicate N 0`, maximal partition
`([1], (0, 0)) :: replicate N ([0], (0, 0))`. -/
def counterInitState (N : ℕ) : OnlineState ℕ :=
  let T₀ := List.replicate (2 * N + 3) 2
  let entries := ([1], suffixRange T₀ [1]) :: List.replicate N ([0], suffixRange T₀ [0])
  ⟨T₀, PartTree.ofEntries entries⟩

/-- Base state entries after `N` left text extensions with `0`. -/
private def counterBaseEntries (N : ℕ) : List (List ℕ × (ℕ × ℕ)) :=
  let T := List.replicate N 0 ++ List.replicate (2 * N + 3) 2
  ([1], suffixRange T [1]) :: List.replicate N ([0], suffixRange T [0])

/-- The initial counterexample state `counterInitState N` is valid, maximal (`PartTree.Valid`),
has nonempty text, and satisfies `|P₀| ≤ |T₀|`. -/
theorem counterInitState_valid (N : ℕ) :
    (counterInitState N).text ≠ [] ∧
      PartTree.Valid (counterInitState N).text (1 :: List.replicate N 0)
        (counterInitState N).tree ∧
      OnlineValid (counterInitState N) ∧
      (counterInitState N).tree.pattern.length ≤ (counterInitState N).text.length := by
  dsimp only [counterInitState]
  set T₀ := List.replicate (2 * N + 3) 2
  set entries := ([1], suffixRange T₀ [1]) :: List.replicate N ([0], suffixRange T₀ [0])
  obtain ⟨havl, hent, _⟩ := PartTree.ofEntries_spec entries
  have hmap : entries.map Prod.fst = [1] :: List.replicate N [0] := by simp [entries]
  have hflat : (entries.map Prod.fst).flatten = 1 :: List.replicate N 0 := by
    rw [hmap, List.flatten_cons, flatten_replicate_singleton]; rfl
  have hpart : IsOccurrencePartition T₀ (1 :: List.replicate N 0) (entries.map Prod.fst) :=
    { nonempty := fun Q hQ => by
        rw [hmap, List.mem_cons, List.mem_replicate] at hQ
        rcases hQ with rfl | ⟨_, rfl⟩ <;> simp
      flatten_eq := hflat
      occurs_or_single := fun Q hQ => by
        rw [hmap, List.mem_cons, List.mem_replicate] at hQ
        rcases hQ with rfl | ⟨_, rfl⟩
        · exact Or.inr ⟨rfl, not_occurs_one_in_zeros_twos 0 (2 * N + 3) [1] (by simp)⟩
        · exact Or.inr ⟨rfl, not_occurs_zero_in_twos (2 * N + 3) [0] (by simp)⟩
      maximal := fun i hi => by
        simp only [hmap] at hi ⊢
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_replicate]
          exact not_occurs_one_in_zeros_twos 0 (2 * N + 3) [1, 0] (by simp)
        | succ j =>
          simp only [List.getElem_cons_succ, List.getElem_replicate]
          exact not_occurs_zero_in_twos (2 * N + 3) [0, 0] (by simp) }
  have hranges : ∀ e ∈ entries, e.2 = suffixRange T₀ e.1 := fun e he => by
    simp only [entries, List.mem_cons, List.mem_replicate] at he
    rcases he with rfl | ⟨_, rfl⟩ <;> rfl
  have hvalid : PartTree.Valid T₀ (1 :: List.replicate N 0) (PartTree.ofEntries entries) :=
    ⟨havl, by rw [hent]; exact ⟨hpart, hranges⟩⟩
  have hpat := hvalid.pattern_eq
  have hweak : PartTree.ValidWeak T₀ (PartTree.ofEntries entries).pattern
      (PartTree.ofEntries entries) := by rw [hpat]; exact hvalid.toWeak
  have hov : OnlineValid ⟨T₀, PartTree.ofEntries entries⟩ :=
    ⟨hweak, fun hlen => by
      simp only [PartTree.toPieces_eq_map] at hlen ⊢
      exact hvalid.part.partition.maximal 0 hlen⟩
  refine ⟨by simp [T₀], hvalid, hov, ?_⟩
  rw [hpat]
  simp [T₀]; omega

/-- General lemma: `k` left text extensions with `0` from any state with text
`replicate j 0 ++ replicate (2 * N + 3) 2` and entries `[1] :: replicate N [0]` (`N ≥ 1`)
perform `0` merges and preserve `OnlineValid` and `|P| ≤ |T|`. -/
private theorem extend_zeros_from (N : ℕ) (hN : 1 ≤ N) :
    ∀ k j (s : OnlineState ℕ),
      s.text = List.replicate j 0 ++ List.replicate (2 * N + 3) 2 →
      s.tree.IsAVL →
      s.tree.toEntries =
        ([1], suffixRange s.text [1]) :: List.replicate N ([0], suffixRange s.text [0]) →
      OnlineValid s →
      let res := runOnlineOps s (List.replicate k (.extendTextLeft 0))
      let Tfinal := List.replicate (k + j) 0 ++ List.replicate (2 * N + 3) 2
      res.1.text = Tfinal ∧
        res.1.tree.IsAVL ∧
        res.1.tree.toEntries =
          ([1], suffixRange Tfinal [1]) :: List.replicate N ([0], suffixRange Tfinal [0]) ∧
        OnlineValid res.1 ∧
        AdmissibleTrace s (List.replicate k (.extendTextLeft 0)) := by
  intro k
  induction k with
  | zero =>
    intro j s hT havl hent hov
    have hpat : s.tree.pattern = 1 :: List.replicate N 0 := by
      rw [PartTree.pattern_eq_flatten, hent]
      simp only [List.map_cons, List.map_replicate, List.flatten_cons, flatten_replicate_singleton]
      rfl
    have hT0 : s.text = List.replicate (0 + j) 0 ++ List.replicate (2 * N + 3) 2 := by
      simpa using hT
    dsimp only
    rw [List.replicate_zero, runOnlineOps_nil, admissibleTrace_nil]
    refine ⟨hT0, havl, hT0 ▸ hent, hov, ?_⟩
    rw [hpat, hT]
    simp only [List.length_cons, List.length_append, List.length_replicate]
    omega
  | succ k' ih =>
    intro j s hT havl hent hov
    have hpat : s.tree.pattern = 1 :: List.replicate N 0 := by
      rw [PartTree.pattern_eq_flatten, hent]
      simp only [List.map_cons, List.map_replicate, List.flatten_cons, flatten_replicate_singleton]
      rfl
    have hTne : s.text ≠ [] := by rw [hT]; simp
    have hstep := stepOnline_spec (op := .extendTextLeft 0) hTne hov
      (by rw [OnlineOp.valid_extendTextLeft]; trivial)
    set s₁ := (stepOnline s (.extendTextLeft 0)).state
    have hs₁_T_raw : s₁.text = 0 :: s.text := by
      dsimp only [s₁]; rw [stepOnline_extendTextLeft_eq]
    have hs₁_T : s₁.text = List.replicate (j + 1) 0 ++ List.replicate (2 * N + 3) 2 := by
      rw [hs₁_T_raw, hT, List.replicate_succ]; rfl
    have href_ent : (s.tree.refreshRanges (0 :: s.text)).toEntries =
        ([1], suffixRange (0 :: s.text) [1]) ::
          List.replicate N ([0], suffixRange (0 :: s.text) [0]) := by
      rw [PartTree.toEntries_refreshRanges, hent]
      simp
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨N', hN'⟩
    have hfm := frontMerge_stops_at_one
      (T := 0 :: s.text) (t := s.tree.refreshRanges (0 :: s.text))
      (sr₁ := suffixRange (0 :: s.text) [1]) (sr₂ := suffixRange (0 :: s.text) [0])
      (rest := List.replicate N' ([0], suffixRange (0 :: s.text) [0]))
      (PartTree.isAVL_refreshRanges _ havl)
      (fun Q hQ => by
        rw [← hs₁_T_raw, hs₁_T]
        exact not_occurs_one_in_zeros_twos (j + 1) (2 * N + 3) Q hQ)
      (by rw [href_ent, hN', List.replicate_succ]) rfl rfl
    have hs₁_tree : s₁.tree = s.tree.refreshRanges (0 :: s.text) := by
      dsimp only [s₁]; rw [stepOnline_extendTextLeft_eq]; exact hfm.1
    have hs₁_avl : s₁.tree.IsAVL := hs₁_tree ▸ PartTree.isAVL_refreshRanges _ havl
    have hs₁_ent : s₁.tree.toEntries =
        ([1], suffixRange s₁.text [1]) :: List.replicate N ([0], suffixRange s₁.text [0]) := by
      rw [hs₁_tree, hs₁_T_raw]; exact href_ent
    have hrec := ih (j + 1) s₁ hs₁_T hs₁_avl hs₁_ent hstep.1
    have hadd : k' + (j + 1) = k' + 1 + j := by omega
    rw [hadd] at hrec
    dsimp only
    rw [List.replicate_succ, runOnlineOps_cons, admissibleTrace_cons]
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
      by rw [hpat, hT]; simp; omega, by rw [OnlineOp.valid_extendTextLeft]; trivial,
      hrec.2.2.2.2⟩

/-- Helper: splitting any AVL tree with entries `(e :: rest)` at character index `e.1.length`
leaves `left.toEntries = [e]` and `right.toEntries = rest`. -/
private theorem splitAtCharRaw_at_head {α : Type*} [LinearOrder α] {T : List α} {t : PartTree α}
    {e : List α × (ℕ × ℕ)} {rest : List (List α × (ℕ × ℕ))}
    (havl : t.IsAVL) (hne : ∀ x ∈ t.toEntries, x.1 ≠ [])
    (hent : t.toEntries = e :: rest) :
    (PartTree.splitAtCharRaw T t e.1.length).left.toEntries = [e] ∧
      (PartTree.splitAtCharRaw T t e.1.length).right.toEntries = rest := by
  have hle : e.1.length ≤ t.totalLen := by
    rw [havl.totalLen_eq, PartTree.pattern_eq_flatten, hent]; simp
  obtain ⟨hraw, _, _, _⟩ := PartTree.splitAtCharRaw_spec T t e.1.length havl hle
  have hLlen : (PartTree.splitAtCharRaw T t e.1.length).left.pattern.length = e.1.length := by
    rw [← hraw.left_avl.totalLen_eq, hraw.left_totalLen]
  have hspec := hraw.entries_spec
  cases hdid : (PartTree.splitAtCharRaw T t e.1.length).didSplitPiece
  · simp only [hdid, Bool.false_eq_true, ↓reduceIte] at hspec
    rw [hent] at hspec
    cases hL : (PartTree.splitAtCharRaw T t e.1.length).left.toEntries with
    | nil =>
      have h0 : e.1.length = 0 := by
        rw [PartTree.pattern_eq_flatten, hL] at hLlen; simpa using hLlen.symm
      exact (hne e (by rw [hent]; simp) (List.eq_nil_of_length_eq_zero h0)).elim
    | cons x xs =>
      rw [hL, List.cons_append] at hspec
      obtain ⟨rfl, htail⟩ := List.cons.inj hspec
      cases xs with
      | nil => exact ⟨rfl, htail.symm⟩
      | cons y ys =>
        have hyne : y.1 ≠ [] := hne y (by rw [hent, htail]; simp)
        have hypos : 0 < y.1.length := List.length_pos_of_ne_nil hyne
        rw [PartTree.pattern_eq_flatten, hL] at hLlen
        simp only [List.map_cons, List.flatten_cons, List.length_append] at hLlen
        omega
  · simp only [hdid, ↓reduceIte] at hspec
    obtain ⟨L₀, R₀, Q, sr, off, h0, hoff, ht, hL, _⟩ := hspec
    cases L₀ with
    | nil =>
      rw [List.nil_append] at ht hL
      have hQe : (Q, sr) = e := (List.cons.inj (ht.symm.trans hent)).1
      rw [PartTree.pattern_eq_flatten, hL] at hLlen
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.length_take_of_le hoff.le] at hLlen
      have hQlen : Q.length = e.1.length := congrArg (fun p => p.1.length) hQe
      omega
    | cons x xs =>
      rw [List.cons_append] at ht hL
      have hxe : x = e := (List.cons.inj (ht.symm.trans hent)).1
      rw [PartTree.pattern_eq_flatten, hL] at hLlen
      simp only [List.map_cons, List.map_append, List.flatten_cons, List.flatten_append,
        List.length_append, List.length_take_of_le hoff.le, hxe] at hLlen
      omega

/-- Helper: splitting at `pos = 0` gives `left.toEntries = []` and
`right.toEntries = t.toEntries`. -/
private theorem splitAtCharRaw_at_zero {α : Type*} [LinearOrder α] {T : List α} {t : PartTree α}
    (havl : t.IsAVL) (hne : ∀ x ∈ t.toEntries, x.1 ≠ []) :
    (PartTree.splitAtCharRaw T t 0).left.toEntries = [] ∧
      (PartTree.splitAtCharRaw T t 0).right.toEntries = t.toEntries := by
  obtain ⟨hraw, _, _, _⟩ := PartTree.splitAtCharRaw_spec T t 0 havl (Nat.zero_le _)
  have hLlen : (PartTree.splitAtCharRaw T t 0).left.pattern.length = 0 := by
    rw [← hraw.left_avl.totalLen_eq, hraw.left_totalLen]
  have hspec := hraw.entries_spec
  cases hdid : (PartTree.splitAtCharRaw T t 0).didSplitPiece
  · simp only [hdid, Bool.false_eq_true, ↓reduceIte] at hspec
    cases hL : (PartTree.splitAtCharRaw T t 0).left.toEntries with
    | nil => rw [hL, List.nil_append] at hspec; exact ⟨rfl, hspec.symm⟩
    | cons x xs =>
      have hxne : x.1 ≠ [] := hne x (by rw [hspec, hL]; simp)
      have hxpos : 0 < x.1.length := List.length_pos_of_ne_nil hxne
      rw [PartTree.pattern_eq_flatten, hL] at hLlen
      simp only [List.map_cons, List.flatten_cons, List.length_append] at hLlen
      omega
  · simp only [hdid, ↓reduceIte] at hspec
    obtain ⟨L₀, _, Q, _, off, h0, hoff, _, hL, _⟩ := hspec
    rw [PartTree.pattern_eq_flatten, hL] at hLlen
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      List.length_take_of_le hoff.le] at hLlen
    omega

/-- Helper: splitting at `pos = t.totalLen` gives `left.toEntries = t.toEntries` and
`right.toEntries = []`. -/
private theorem splitAtCharRaw_at_end {α : Type*} [LinearOrder α] {T : List α} {t : PartTree α}
    (havl : t.IsAVL) (hne : ∀ x ∈ t.toEntries, x.1 ≠ []) :
    (PartTree.splitAtCharRaw T t t.totalLen).left.toEntries = t.toEntries ∧
      (PartTree.splitAtCharRaw T t t.totalLen).right.toEntries = [] := by
  obtain ⟨hraw, _, _, _⟩ := PartTree.splitAtCharRaw_spec T t t.totalLen havl le_rfl
  have hRlen : (PartTree.splitAtCharRaw T t t.totalLen).right.pattern.length = 0 := by
    rw [hraw.right_pattern, List.length_drop, havl.totalLen_eq]; omega
  have hspec := hraw.entries_spec
  cases hdid : (PartTree.splitAtCharRaw T t t.totalLen).didSplitPiece
  · simp only [hdid, Bool.false_eq_true, ↓reduceIte] at hspec
    cases hR : (PartTree.splitAtCharRaw T t t.totalLen).right.toEntries with
    | nil => rw [hR, List.append_nil] at hspec; exact ⟨hspec.symm, rfl⟩
    | cons x xs =>
      have hxne : x.1 ≠ [] := hne x (by rw [hspec, hR]; simp)
      have hxpos : 0 < x.1.length := List.length_pos_of_ne_nil hxne
      rw [PartTree.pattern_eq_flatten, hR] at hRlen
      simp only [List.map_cons, List.flatten_cons, List.length_append] at hRlen
      omega
  · simp only [hdid, ↓reduceIte] at hspec
    obtain ⟨_, _, Q, _, off, _, hoff, _, _, hR⟩ := hspec
    rw [PartTree.pattern_eq_flatten, hR] at hRlen
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_drop] at hRlen
    omega

/-- One `(copySub 1 (N + 1) 0, deleteSub 0 N)` cycle on any base state (`T = 0^N 2^{2N+3}`,
entries `[1] :: replicate N [0]`, `N ≥ 2`):
1. `copySub` jumps `preMergePieces` from `N + 1` to `2 * N + 1` (an increase of `+N`),
2. `frontMerge` performs **exactly `N - 1`** concatenations,
3. `deleteSub 0 N` restores the exact base entries `[1] :: replicate N [0]`,
4. `|P| ≤ |T|` holds at every step. -/
private theorem copy_delete_cycle (N : ℕ) (hN : 2 ≤ N) (s : OnlineState ℕ)
    (hT : s.text = List.replicate N 0 ++ List.replicate (2 * N + 3) 2)
    (havl : s.tree.IsAVL) (hent : s.tree.toEntries = counterBaseEntries N)
    (hov : OnlineValid s) :
    let r1 := stepOnline s (.pattern (.copySub 1 (N + 1) 0))
    let r2 := stepOnline r1.state (.pattern (.deleteSub 0 N))
    r1.preMergePieces = 2 * N + 1 ∧
      r1.merges = N - 1 ∧
      r2.state.text = List.replicate N 0 ++ List.replicate (2 * N + 3) 2 ∧
      r2.state.tree.IsAVL ∧
      r2.state.tree.toEntries = counterBaseEntries N ∧
      OnlineValid r2.state ∧
      AdmissibleTrace s [.pattern (.copySub 1 (N + 1) 0), .pattern (.deleteSub 0 N)] := by
  set T := List.replicate N 0 ++ List.replicate (2 * N + 3) 2
  have hpat : s.tree.pattern = 1 :: List.replicate N 0 := by
    rw [PartTree.pattern_eq_flatten, hent]
    simp [counterBaseEntries]
  have hne : ∀ x ∈ s.tree.toEntries, x.1 ≠ [] := fun x hx => by
    rw [hent] at hx
    simp only [counterBaseEntries, List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩ <;> simp
  have hTne : s.text ≠ [] := by rw [hT]; simp [T]
  have hop1 : (OnlineOp.pattern (.copySub 1 (N + 1) 0)).Valid (s.text, s.tree.pattern) := by
    rw [OnlineOp.valid_pattern, PatternOp.valid_copySub, hpat]
    simp only [List.length_cons, List.length_replicate]
    omega
  have hs1_spec := stepOnline_spec hTne hov hop1
  have hsp1 := splitAtCharRaw_at_head (T := s.text) havl hne (e := ([1], suffixRange T [1]))
    (rest := List.replicate N ([0], suffixRange T [0])) hent
  simp only [List.length_singleton] at hsp1
  have hsp1_spec := PartTree.splitAtCharRaw_spec s.text s.tree 1 havl
    (by rw [havl.totalLen_eq, hpat]; simp)
  have hsp1_R_len : (PartTree.splitAtCharRaw s.text s.tree 1).right.totalLen = N := by
    rw [hsp1_spec.1.right_avl.totalLen_eq, PartTree.pattern_eq_flatten, hsp1.2]
    simp
  have hsp1_R_ne : ∀ x ∈ (PartTree.splitAtCharRaw s.text s.tree 1).right.toEntries, x.1 ≠ [] := by
    intro x hx; rw [hsp1.2] at hx
    simp only [List.mem_replicate] at hx; rw [hx.2]; simp
  have hsp2 := splitAtCharRaw_at_end (T := s.text) hsp1_spec.1.right_avl hsp1_R_ne
  rw [hsp1_R_len, hsp1.2] at hsp2
  have hsp3 := splitAtCharRaw_at_zero (T := s.text) havl hne
  have hsp2_spec := PartTree.splitAtCharRaw_spec s.text
    (PartTree.splitAtCharRaw s.text s.tree 1).right N hsp1_spec.1.right_avl (by omega)
  have hsp3_spec := PartTree.splitAtCharRaw_spec s.text s.tree 0 havl (Nat.zero_le _)
  have hj1 := PartTree.join_spec hsp3_spec.1.left_avl hsp2_spec.1.left_avl
  have hj2 := PartTree.join_spec hj1.1 hsp3_spec.1.right_avl
  have hsub1 : N + 1 - 1 = N := by omega
  have hw_avl : (weakCopySub s.text s.tree 1 (N + 1) 0).1.IsAVL := by
    rw [weakCopySub_tree_eq, hsub1]; exact hj2.1
  have hw_ent : (weakCopySub s.text s.tree 1 (N + 1) 0).1.toEntries =
      List.replicate N ([0], suffixRange T [0]) ++ counterBaseEntries N := by
    rw [weakCopySub_tree_eq, hsub1, hj2.2.1, hj1.2.1, hsp3.1, hsp2.1, hsp3.2, hent, List.nil_append]
  have hw_np : (weakCopySub s.text s.tree 1 (N + 1) 0).1.numPieces = 2 * N + 1 := by
    rw [hw_avl.numPieces_eq, hw_ent, List.length_append]
    simp [counterBaseEntries]; omega
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨N', hN'⟩
  have hrep_split' : List.replicate N ([0], suffixRange T [0]) =
      ([0], suffixRange T [0]) :: List.replicate N' ([0], suffixRange T [0]) := by
    conv_lhs => rw [hN', List.replicate_succ]
  have hw_ent_fm : (weakCopySub s.text s.tree 1 (N + 1) 0).1.toEntries =
      (List.replicate 1 0, suffixRange T (List.replicate 1 0)) ::
      List.replicate (N - 1) ([0], suffixRange T [0]) ++
      ([1], suffixRange T [1]) :: List.replicate N ([0], suffixRange T [0]) := by
    have hN'sub : N - 1 = N' := by omega
    rw [hw_ent, hN'sub]
    dsimp only [counterBaseEntries]
    conv_lhs => arg 1; rw [hrep_split']
    rfl
  have hfm := frontMergeAux_merges_zeros N (N - 1) 1
    (weakCopySub s.text s.tree 1 (N + 1) 0).1.numPieces
    le_rfl (by omega) le_rfl hw_avl hw_ent_fm
  have hfm_eq :
      frontMerge s.text (weakCopySub s.text s.tree 1 (N + 1) 0).1 =
        frontMergeAux (weakCopySub s.text s.tree 1 (N + 1) 0).1.numPieces
          T (weakCopySub s.text s.tree 1 (N + 1) 0).1 := by
    rw [frontMerge_eq_aux]
    exact congrArg (fun X => frontMergeAux _ X _) hT
  set r1 := stepOnline s (.pattern (.copySub 1 (N + 1) 0))
  have hr1_eq := stepOnline_copySub_eq s 1 (N + 1) 0
  have hr1_pre : r1.preMergePieces = 2 * N + 1 := by
    dsimp only [r1]; rw [hr1_eq]; exact hw_np
  have hr1_merges : r1.merges = N - 1 := by
    dsimp only [r1]; rw [hr1_eq]; dsimp only; rw [hfm_eq]; exact hfm.2.2
  have hr1_avl : r1.state.tree.IsAVL := by
    dsimp only [r1]; rw [hr1_eq]; dsimp only; rw [hfm_eq]; exact hfm.1
  have hr1_ent : r1.state.tree.toEntries =
      (List.replicate N 0, suffixRange T (List.replicate N 0)) ::
      ([1], suffixRange T [1]) :: List.replicate N ([0], suffixRange T [0]) := by
    dsimp only [r1]; rw [hr1_eq]; dsimp only; rw [hfm_eq]; exact hfm.2.1
  have hr1_pat : r1.state.tree.pattern = List.replicate N 0 ++ 1 :: List.replicate N 0 := by
    rw [PartTree.pattern_eq_flatten, hr1_ent]
    simp
  have hr1_T : r1.state.text = T := by
    dsimp only [r1]; rw [hr1_eq]; exact hT
  have hop2 : (OnlineOp.pattern (.deleteSub 0 N)).Valid (r1.state.text, r1.state.tree.pattern) := by
    rw [OnlineOp.valid_pattern, PatternOp.valid_deleteSub, hr1_pat]
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  have hs2_spec := stepOnline_spec (by rw [hr1_T]; simp [T]) hs1_spec.1 hop2
  have hr1_ne : ∀ x ∈ r1.state.tree.toEntries, x.1 ≠ [] := fun x hx => by
    rw [hr1_ent] at hx
    simp only [List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | rfl | ⟨_, rfl⟩
    · simp; omega
    · simp
    · simp
  have hd_sp1 := splitAtCharRaw_at_zero (T := r1.state.text) hr1_avl hr1_ne
  have hd_sp1_spec := PartTree.splitAtCharRaw_spec r1.state.text r1.state.tree 0 hr1_avl
    (Nat.zero_le _)
  have hd_sp1_R_ne :
      ∀ x ∈ (PartTree.splitAtCharRaw r1.state.text r1.state.tree 0).right.toEntries, x.1 ≠ [] := by
    intro x hx; rw [hd_sp1.2] at hx; exact hr1_ne x hx
  have hd_sp2 := splitAtCharRaw_at_head (T := r1.state.text) hd_sp1_spec.1.right_avl hd_sp1_R_ne
    (e := (List.replicate N 0, suffixRange T (List.replicate N 0)))
    (rest := ([1], suffixRange T [1]) :: List.replicate N ([0], suffixRange T [0]))
    (hd_sp1.2.trans hr1_ent)
  have hd_sp2_spec := PartTree.splitAtCharRaw_spec r1.state.text
    (PartTree.splitAtCharRaw r1.state.text r1.state.tree 0).right N hd_sp1_spec.1.right_avl
    (by rw [hd_sp1_spec.1.right_avl.totalLen_eq, PartTree.pattern_eq_flatten, hd_sp1.2, hr1_ent]
        simp)
  have hd_j := PartTree.join_spec hd_sp1_spec.1.left_avl hd_sp2_spec.1.right_avl
  have hwd_avl : (weakDeleteSub r1.state.text r1.state.tree 0 N).1.IsAVL := by
    rw [weakDeleteSub_tree_eq, Nat.sub_zero]; exact hd_j.1
  have hwd_ent : (weakDeleteSub r1.state.text r1.state.tree 0 N).1.toEntries =
      counterBaseEntries N := by
    rw [weakDeleteSub_tree_eq, Nat.sub_zero, hd_j.2.1, hd_sp1.1, List.nil_append]
    dsimp only [counterBaseEntries]
    simpa only [List.length_replicate] using hd_sp2.2
  have hfm2 := frontMerge_stops_at_one (T := r1.state.text)
    (t := (weakDeleteSub r1.state.text r1.state.tree 0 N).1)
    (sr₁ := suffixRange T [1]) (sr₂ := suffixRange T [0])
    (rest := List.replicate N' ([0], suffixRange T [0]))
    hwd_avl (fun Q hQ => by rw [hr1_T]; exact not_occurs_one_in_zeros_twos N (2 * N + 3) Q hQ)
    (by rw [hwd_ent]; dsimp only [counterBaseEntries]; rw [hrep_split'])
    (by rw [hr1_T]) (by rw [hr1_T])
  set r2 := stepOnline r1.state (.pattern (.deleteSub 0 N))
  have hr2_eq := stepOnline_deleteSub_eq r1.state 0 N
  have hr2_T : r2.state.text = T := by dsimp only [r2]; rw [hr2_eq]; exact hr1_T
  have hr2_tree : r2.state.tree = (weakDeleteSub r1.state.text r1.state.tree 0 N).1 := by
    dsimp only [r2]; rw [hr2_eq]; exact hfm2.1
  have hr2_pat : r2.state.tree.pattern = 1 :: List.replicate N 0 := by
    rw [PartTree.pattern_eq_flatten, hr2_tree, hwd_ent]
    simp [counterBaseEntries]
  refine ⟨hr1_pre, hr1_merges, hr2_T, hr2_tree ▸ hwd_avl, hr2_tree ▸ hwd_ent, hs2_spec.1, ?_⟩
  rw [admissibleTrace_cons, admissibleTrace_cons, admissibleTrace_nil]
  refine ⟨by rw [hpat, hT]; simp only [T, List.length_cons, List.length_append,
      List.length_replicate]; omega,
    hop1,
    by rw [hr1_pat, hr1_T]; simp only [T, List.length_cons, List.length_append,
      List.length_replicate]; omega,
    hop2,
    by rw [hr2_pat, hr2_T]; simp only [T, List.length_cons, List.length_append,
      List.length_replicate]; omega⟩

/-- Repeating the 2-op `(copySub 1 (N + 1) 0, deleteSub 0 N)` cycle `R` times accumulates at
least `R * (N - 1)` `frontMerge` concatenations while maintaining `|P| ≤ |T|` throughout. -/
private theorem repeat_copy_delete_cycles (N : ℕ) (hN : 2 ≤ N) (R : ℕ) :
    ∀ s : OnlineState ℕ,
      s.text = List.replicate N 0 ++ List.replicate (2 * N + 3) 2 →
      s.tree.IsAVL →
      s.tree.toEntries = counterBaseEntries N →
      OnlineValid s →
      let cyc := (List.replicate R
        [OnlineOp.pattern (.copySub 1 (N + 1) 0), .pattern (.deleteSub 0 N)]).flatten
      let res := runOnlineOps s cyc
      res.1.text = List.replicate N 0 ++ List.replicate (2 * N + 3) 2 ∧
        res.2.2 ≥ R * (N - 1) ∧
        AdmissibleTrace s cyc := by
  induction R with
  | zero =>
    intro s hT havl hent _
    have hpat : s.tree.pattern = 1 :: List.replicate N 0 := by
      rw [PartTree.pattern_eq_flatten, hent]
      simp [counterBaseEntries]
    dsimp only
    rw [List.replicate_zero, List.flatten_nil, runOnlineOps_nil, admissibleTrace_nil]
    refine ⟨hT, by simp, ?_⟩
    rw [hpat, hT]
    simp only [List.length_cons, List.length_append, List.length_replicate]
    omega
  | succ R' ih =>
    intro s hT havl hent hov
    have hcyc := copy_delete_cycle N hN s hT havl hent hov
    set r1 := stepOnline s (.pattern (.copySub 1 (N + 1) 0))
    set r2 := stepOnline r1.state (.pattern (.deleteSub 0 N))
    have hrec := ih r2.state hcyc.2.2.1 hcyc.2.2.2.1 hcyc.2.2.2.2.1 hcyc.2.2.2.2.2.1
    dsimp only
    rw [List.replicate_succ, List.flatten_cons]
    have happ := runOnlineOps_append s
      [OnlineOp.pattern (.copySub 1 (N + 1) 0), .pattern (.deleteSub 0 N)]
      (List.replicate R'
        [OnlineOp.pattern (.copySub 1 (N + 1) 0), .pattern (.deleteSub 0 N)]).flatten
    rw [happ]
    have h2 : runOnlineOps s [OnlineOp.pattern (.copySub 1 (N + 1) 0), .pattern (.deleteSub 0 N)] =
        (r2.state, r1.cost + (r2.cost + 0), r1.merges + (r2.merges + 0)) := by
      rw [runOnlineOps_cons]; dsimp only
      rw [runOnlineOps_cons]; dsimp only
      rw [runOnlineOps_nil]
    rw [h2]
    dsimp only
    refine ⟨hrec.1, ?_, admissibleTrace_append hcyc.2.2.2.2.2.2 (by rw [h2]; exact hrec.2.2)⟩
    rw [hcyc.2.1, Nat.succ_mul]
    omega

/-- **Refutation 1 of Section 7's proof (`main.tex:610`)**:
for every `N ≥ 2`, starting from the maximal initial state `counterInitState N` and performing
`N` left text extensions reaches an `OnlineValid` state `s` with `|P| < |T|` on which a single
admissible `copySub` increases the piece count by `N` (from `N + 1` to `2 * N + 1`) and
triggers `N - 1` `frontMerge` concatenations, refuting *"Every operation increases the number of
elements by a constant"* (`main.tex:610`). -/
theorem online_copy_piece_increase_unbounded (N : ℕ) (hN : 2 ≤ N) :
    let init := counterInitState N
    let s := (runOnlineOps init (List.replicate N (.extendTextLeft 0))).1
    let res := stepOnline s (.pattern (.copySub 1 (N + 1) 0))
    OnlineValid s ∧
      s.tree.pattern.length < s.text.length ∧
      s.tree.numPieces = N + 1 ∧
      res.preMergePieces = s.tree.numPieces + N ∧
      res.merges = N - 1 := by
  obtain ⟨_, _, hov0, _⟩ := counterInitState_valid N
  obtain ⟨havl0, hent0, _⟩ := PartTree.ofEntries_spec
    (([1], suffixRange (List.replicate (2 * N + 3) 2) [1]) ::
      List.replicate N ([0], suffixRange (List.replicate (2 * N + 3) 2) [0]))
  have hext := extend_zeros_from N (by omega) N 0 (counterInitState N)
    rfl havl0 hent0 hov0
  set s := (runOnlineOps (counterInitState N) (List.replicate N (.extendTextLeft 0))).1
  have hs_T : s.text = List.replicate N 0 ++ List.replicate (2 * N + 3) 2 := by
    simpa using hext.1
  have hs_ent : s.tree.toEntries = counterBaseEntries N := by
    have h := hext.2.2.1
    simpa [counterBaseEntries] using h
  have hs_np : s.tree.numPieces = N + 1 := by
    rw [hext.2.1.numPieces_eq, hs_ent]; simp [counterBaseEntries]
  have hs_pat : s.tree.pattern = 1 :: List.replicate N 0 := by
    rw [PartTree.pattern_eq_flatten, hs_ent]
    simp [counterBaseEntries]
  have hcyc := copy_delete_cycle N hN s hs_T hext.2.1 hs_ent hext.2.2.2.1
  refine ⟨hext.2.2.2.1, ?_, hs_np, ?_, hcyc.2.1⟩
  · rw [hs_pat, hs_T]
    simp only [List.length_cons, List.length_append, List.length_replicate]
    omega
  · rw [hcyc.1, hs_np]; omega

private theorem two_mul_sq_lt_pow_two : ∀ m : ℕ, 8 ≤ m → 2 * m * m < 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    have h4 : 4 * k + 2 ≤ 2 * k * k := by nlinarith
    nlinarith

/-- **Refutation 2 of Section 7's amortized bound under `copySub` (`th:online`,
`main.tex:587, 603-621`)**:
for every constant `C : ℕ`, there exist a valid maximal initial state `s₀` (with nonempty text
and `|P₀| ≤ |T₀|`) and an admissible `OnlineOp` sequence `ops` maintaining `|P| ≤ |T|` at every
step, such that the total number of `frontMerge` concatenations performed by Section 7's online
algorithm exceeds `C * (ops.length * (Nat.log 2 (|T_final| + 1) + 1) + |T_final|)`. -/
theorem online_copy_refutes_amortized_log (C : ℕ) :
    ∃ (s₀ : OnlineState ℕ) (ops : List (OnlineOp ℕ)),
      s₀.text ≠ [] ∧
      PartTree.Valid s₀.text s₀.tree.pattern s₀.tree ∧
      OnlineValid s₀ ∧
      AdmissibleTrace s₀ ops ∧
      let res := runOnlineOps s₀ ops
      C * (ops.length * (Nat.log 2 (res.1.text.length + 1) + 1) + res.1.text.length) < res.2.2 := by
  let m := 12 * C + 8
  let N := 2 ^ m
  have hm8 : 8 ≤ m := by omega
  have hN_gt : 2 * m * m < N := two_mul_sq_lt_pow_two m hm8
  have hN2 : 2 ≤ N := by
    have : 2 * 8 * 8 ≤ 2 * m * m := by nlinarith
    omega
  have hlog : Nat.log 2 (3 * N + 4) ≤ m + 2 := by
    have hpow : 3 * N + 4 < 2 ^ (m + 3) := by
      have : 2 ^ (m + 3) = 8 * N := by
        dsimp only [N]; rw [Nat.pow_add]; ring
      omega
    have hlt := Nat.log_lt_of_lt_pow (by omega) hpow
    omega
  have hN_big : 3 * C * (Nat.log 2 (3 * N + 4) + 1) + 1 ≤ N - 1 := by
    have hm_eq : m = 12 * C + 8 := rfl
    have h1 : 3 * C * (m + 3) + 2 ≤ 2 * m * m := by nlinarith
    have h2 : 3 * C * (Nat.log 2 (3 * N + 4) + 1) ≤ 3 * C * (m + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  let L := Nat.log 2 (3 * N + 4) + 1
  let R := C * (N * L + (3 * N + 3)) + 1
  let ops₁ := List.replicate N (OnlineOp.extendTextLeft 0)
  let ops₂ : List (OnlineOp ℕ) := (List.replicate R
    [OnlineOp.pattern (.copySub 1 (N + 1) 0), .pattern (.deleteSub 0 N)]).flatten
  refine ⟨counterInitState N, ops₁ ++ ops₂, ?_⟩
  obtain ⟨hT0, hv0, hov0, _⟩ := counterInitState_valid N
  have hpat0 : (counterInitState N).tree.pattern = 1 :: List.replicate N 0 := hv0.pattern_eq
  obtain ⟨havl0, hent0, _⟩ := PartTree.ofEntries_spec
    (([1], suffixRange (List.replicate (2 * N + 3) 2) [1]) ::
      List.replicate N ([0], suffixRange (List.replicate (2 * N + 3) 2) [0]))
  have hext := extend_zeros_from N (by omega) N 0 (counterInitState N)
    rfl havl0 hent0 hov0
  set s1 := (runOnlineOps (counterInitState N) ops₁).1
  have hs1_T : s1.text = List.replicate N 0 ++ List.replicate (2 * N + 3) 2 := by
    simpa [s1, ops₁] using hext.1
  have hs1_ent : s1.tree.toEntries = counterBaseEntries N := by
    simpa [s1, ops₁, counterBaseEntries] using hext.2.2.1
  have hcyc := repeat_copy_delete_cycles N hN2 R s1 hs1_T hext.2.1 hs1_ent hext.2.2.2.1
  have happ := runOnlineOps_append (counterInitState N) ops₁ ops₂
  have hTfinal_len :
      (runOnlineOps (counterInitState N) (ops₁ ++ ops₂)).1.text.length = 3 * N + 3 := by
    rw [happ]
    dsimp only
    rw [hcyc.1]
    simp; omega
  have hlen_ops : (ops₁ ++ ops₂).length = N + 2 * R := by
    have hlen2 : ops₂.length = 2 * R := by
      dsimp only [ops₂]
      induction R with
      | zero => rfl
      | succ k ihk => simp [List.replicate_succ, ihk]; omega
    simp [ops₁, hlen2]
  have hmerges : R * (N - 1) ≤ (runOnlineOps (counterInitState N) (ops₁ ++ ops₂)).2.2 := by
    rw [happ]; dsimp only
    have h2 : R * (N - 1) ≤ (runOnlineOps (runOnlineOps (counterInitState N) ops₁).1 ops₂).2.2 :=
      hcyc.2.1
    omega
  have hv0' : PartTree.Valid (counterInitState N).text (counterInitState N).tree.pattern
      (counterInitState N).tree := by rw [hpat0]; exact hv0
  refine ⟨hT0, hv0', hov0, admissibleTrace_append hext.2.2.2.2 hcyc.2.2, ?_⟩
  dsimp only
  rw [hTfinal_len, hlen_ops]
  have h34 : 3 * N + 3 + 1 = 3 * N + 4 := by omega
  rw [h34]
  change C * ((N + 2 * R) * L + (3 * N + 3)) < _
  have hstep1 : (3 * C * L + 1) * R ≤ R * (N - 1) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left R hN_big
  have hstep2 : C * ((N + 2 * R) * L + (3 * N + 3)) < (3 * C * L + 1) * R := by
    have h_lhs : C * ((N + 2 * R) * L + (3 * N + 3)) =
        2 * C * L * R + C * (N * L + (3 * N + 3)) := by ring
    have h_rhs : (3 * C * L + 1) * R = 2 * C * L * R + C * L * R + R := by ring
    rw [h_lhs, h_rhs]
    dsimp only [R]
    omega
  omega

end CopySubCounterexample

end Papers.arxiv_2506_11318

end
