module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Barrese, Jennifer Elder, Pamela E.
   Harris, Anthony Simpson, "Enumerating Flat Fubini Rankings", arXiv:2504.06466,
   https://arxiv.org/abs/2504.06466. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06466.Content

import PaperLib.Combinatorics.Words.Standardization
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Weakly Monotone, Single-Run, and Distinct-Value Run Bounds

Enumerative and structural results on weakly monotone and single-run Fubini rankings for
*Enumerating Flat Fubini Rankings* (`arXiv:2504.06466`, Section 2 and Section 5.2):

- **Weakly monotone Fubini rankings (`weakIncFR`, `weakDecFR`)**: `|\mathrm{FR}_n^\uparrow| =
  |\mathrm{FR}_n^\downarrow| = 2^{n-1}` (`card_weakIncFR`, `card_weakDecFR`).
- **Single-run Fubini rankings**: `|\wflatwruns_1(\FR_n)| = |\flatwruns_1(\FR_n)| = 2^{n-1}` for
  `n ≥ 1` (`card_weakFlatWeakRunsFRk_one`, `card_flatWeakRunsFRk_one`).
- **Fixed-content single-run uniqueness (`card_flatWeakRunsFRk_one_content`)**:
  `|\flatwruns_1(\FR_n; \mathbf{a})| = 1` for every valid Fubini content `a` of length `n ≥ 1`.
- **Distinct-value upper bound (`lt_max_two_of_mem_flatWeakRunsFRk`)**: every `k`-run flattened
  weak-ascent Fubini ranking whose reduced content has `m` parts satisfies `k < max m 2`.

## Main declarations

- `Papers.«arxiv-2504.06466».weakIncFR`, `Papers.«arxiv-2504.06466».weakDecFR`,
  `Papers.«arxiv-2504.06466».card_weakIncFR`, `Papers.«arxiv-2504.06466».card_weakDecFR`,
  `Papers.«arxiv-2504.06466».card_weakFlatWeakRunsFRk_one`,
  `Papers.«arxiv-2504.06466».card_flatWeakRunsFRk_one`,
  `Papers.«arxiv-2504.06466».card_flatWeakRunsFRk_one_content`,
  `Papers.«arxiv-2504.06466».lt_max_two_of_mem_flatWeakRunsFRk`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2504.06466`):
- Section 2 (`\ref{lem:Fib}` and single-run Corollary): `card_weakIncFR`, `card_weakDecFR`,
  `card_weakFlatWeakRunsFRk_one`, `card_flatWeakRunsFRk_one`.
- Section 5.2 (Lemmas `\ref{singlerun}` and `\ref{lem:max_runs_flatwruns}`):
  `card_flatWeakRunsFRk_one_content`, `lt_max_two_of_mem_flatWeakRunsFRk`.

-/

public section

namespace Papers.arxiv_2504_06466

/-! ### Weakly monotone and single-run Fubini rankings -/

section SingleRun

/-- Weakly increasing Fubini rankings $\mathrm{FR}_n^\uparrow$. -/
def weakIncFR (n : ℕ) : Finset (Fin n → Fin n) :=
  (fubiniRankings n).filter Monotone

@[simp]
theorem mem_weakIncFR {n : ℕ} {r : Fin n → Fin n} :
    r ∈ weakIncFR n ↔ IsFubiniRanking r ∧ Monotone r := by
  unfold weakIncFR; simp

/-- Weakly decreasing Fubini rankings $\mathrm{FR}_n^\downarrow$. -/
def weakDecFR (n : ℕ) : Finset (Fin n → Fin n) :=
  (fubiniRankings n).filter Antitone

@[simp]
theorem mem_weakDecFR {n : ℕ} {r : Fin n → Fin n} :
    r ∈ weakDecFR n ↔ IsFubiniRanking r ∧ Antitone r := by
  unfold weakDecFR; simp

private theorem monotone_iff_pairwise_le_toWord {n : ℕ} (r : Fin n → Fin n) :
    Monotone r ↔ (toWord r).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro hm i j hi hj hij
    rw [getElem_toWord, getElem_toWord]
    exact Nat.add_le_add_right (hm (Fin.le_def.mpr hij.le)) 1
  · intro hp i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hi : i.1 < (toWord r).length := by rw [length_toWord]; exact i.isLt
      have hj : j.1 < (toWord r).length := by rw [length_toWord]; exact j.isLt
      have hp' := hp i.1 j.1 hi hj (Fin.lt_def.mp hlt)
      rw [getElem_toWord, getElem_toWord] at hp'
      have hri : (⟨i.1, by simp⟩ : Fin n) = i := rfl
      have hrj : (⟨j.1, by simp⟩ : Fin n) = j := rfl
      rw [hri, hrj] at hp'
      exact Fin.le_def.mpr (by omega)

private theorem toWord_eq_canonicalFubiniWord_of_pairwise {n : ℕ} {r : Fin n → Fin n}
    (hr : IsFubiniRanking r) (hp : (toWord r).Pairwise (· ≤ ·)) :
    toWord r = canonicalFubiniWord (reducedContent r) := by
  have ha_pos : ∀ k ∈ reducedContent r, 1 ≤ k := by
    intro k hk
    rw [reducedContent_def, List.mem_filter] at hk
    have hk' : 0 < k := by simpa using hk.2
    omega
  have hperm : (toWord r).Perm (canonicalFubiniWord (reducedContent r)) := by
    have hc := content_eq_wordContent r
    rw [← expandReducedContent_reducedContent hr] at hc
    have hsum : (reducedContent r).sum = n :=
      (Combinatorics.mem_posCompositions_iff.mp (mem_posCompositions_reducedContent r)).2
    have hwc := wordContent_canonicalFubiniWord ha_pos
    rw [hsum] at hwc
    have hcnt :
        wordContent n (toWord r) = wordContent n (canonicalFubiniWord (reducedContent r)) := by
      rw [← hc, hwc]
    rw [List.perm_iff_count]
    intro x
    by_cases hx1 : 1 ≤ x ∧ x ≤ n
    · have hi : x - 1 < n := by omega
      have hx' : (x - 1) + 1 = x := by omega
      have h1 := congrArg (fun l : List ℕ ↦ l[x - 1]?) hcnt
      simp only [wordContent_def, List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq,
        hx'] at h1
      exact h1
    · have h1 : (toWord r).count x = 0 := by
        rw [List.count_eq_zero, mem_toWord_iff]
        rintro ⟨p, rfl⟩
        have := (r p).isLt
        omega
      have h2 : (canonicalFubiniWord (reducedContent r)).count x = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rw [canonicalFubiniWord_def] at hmem
        have hb := bounds_canonicalFubiniWordAux 0 ha_pos x hmem
        omega
      rw [h1, h2]
  have h1 := (List.lexNormalForm_eq_self_iff (w := toWord r)).mpr hp
  have h2 := (List.lexNormalForm_eq_self_iff (w := canonicalFubiniWord (reducedContent r))).mpr
    (pairwise_le_canonicalFubiniWord ha_pos)
  rw [← h1, ← h2, List.lexNormalForm_eq_iff_perm]
  exact hperm

/-- **Lemma `\ref{lem:Fib}` (increasing part)**: $|\mathrm{FR}_n^\uparrow| = 2^{n-1}$. -/
theorem card_weakIncFR (n : ℕ) : (weakIncFR n).card = 2 ^ (n - 1) := by
  rw [← Combinatorics.card_posCompositions n]
  refine Finset.card_bij (fun r _ ↦ reducedContent r) ?_ ?_ ?_
  · intro r _
    exact mem_posCompositions_reducedContent r
  · intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨hf1, hm1⟩ := mem_weakIncFR.mp hr₁
    obtain ⟨hf2, hm2⟩ := mem_weakIncFR.mp hr₂
    apply toWord_injective
    rw [toWord_eq_canonicalFubiniWord_of_pairwise hf1 ((monotone_iff_pairwise_le_toWord r₁).mp hm1),
      toWord_eq_canonicalFubiniWord_of_pairwise hf2 ((monotone_iff_pairwise_le_toWord r₂).mp hm2),
      heq]
  · intro a ha
    rw [Combinatorics.mem_posCompositions_iff] at ha
    obtain ⟨hpos, hsum⟩ := ha
    have hw := isFubiniWord_canonicalFubiniWord hpos
    have hlen : (canonicalFubiniWord a).length = n := by rw [length_canonicalFubiniWord, hsum]
    let w := canonicalFubiniWord a
    have hbounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦
      ⟨((isFubiniWord_def w).mp hw x hx).1, ((isFubiniWord_def w).mp hw x hx).2.1⟩
    let r₀ : Fin w.length → Fin w.length := ofWord w hbounds
    let r : Fin n → Fin n := Fin.cast hlen ∘ r₀ ∘ Fin.cast hlen.symm
    have hto : toWord r = w := by
      apply List.ext_getElem
      · rw [length_toWord]; exact hlen.symm
      · intro i hi1 hi2
        rw [getElem_toWord]
        have hmem := hbounds w[i] (List.getElem_mem hi2)
        simp only [r, r₀, Function.comp_apply, Fin.val_cast, ofWord_apply]
        omega
    have hwf : IsFubiniRanking r := by
      rw [isFubiniRanking_iff_isFubiniWord_toWord, hto]
      exact hw
    have hm : Monotone r := (monotone_iff_pairwise_le_toWord r).mpr (by
      rw [hto]; exact pairwise_le_canonicalFubiniWord hpos)
    refine ⟨r, mem_weakIncFR.mpr ⟨hwf, hm⟩, ?_⟩
    rw [reducedContent_eq_wordReducedContent, hto, ← hsum]
    exact wordReducedContent_canonicalFubiniWord hpos

/-- **Lemma `\ref{lem:Fib}` (decreasing part)**: $|\mathrm{FR}_n^\downarrow| = 2^{n-1}$. -/
theorem card_weakDecFR (n : ℕ) : (weakDecFR n).card = 2 ^ (n - 1) := by
  rw [← card_weakIncFR n]
  refine Finset.card_bij (fun r _ ↦ fun i ↦ r i.rev) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hf, hm⟩ := mem_weakDecFR.mp hr
    refine mem_weakIncFR.mpr ⟨?_, fun i j hij ↦ hm (Fin.rev_le_rev.mpr hij)⟩
    rw [isFubiniRanking_iff_isFubiniWord_toWord]
    have hperm : (toWord fun i : Fin n ↦ r i.rev).Perm (toWord r) := by
      have hrev : (toWord fun i : Fin n ↦ r i.rev) = (toWord r).reverse := by
        apply List.ext_getElem
        · simp [length_toWord]
        · intro i hi1 hi2
          rw [getElem_toWord, List.getElem_reverse, getElem_toWord]
          refine congrArg (· + 1) (congrArg (fun p : Fin n ↦ (r p : ℕ)) (Fin.ext ?_))
          simp only [Fin.val_rev, length_toWord]
          omega
      rw [hrev]
      exact List.reverse_perm _
    exact ((isFubiniRanking_iff_isFubiniWord_toWord r).mp hf).perm hperm.symm
  · intro r₁ _ r₂ _ heq
    funext i
    simpa [Fin.rev_rev] using congrFun heq i.rev
  · intro s hs
    obtain ⟨hf, hm⟩ := mem_weakIncFR.mp hs
    refine ⟨fun i ↦ s i.rev, mem_weakDecFR.mpr ⟨?_, fun i j hij ↦ hm (Fin.rev_le_rev.mpr hij)⟩,
      ?_⟩
    · rw [isFubiniRanking_iff_isFubiniWord_toWord]
      have hrev : (toWord fun i : Fin n ↦ s i.rev) = (toWord s).reverse := by
        apply List.ext_getElem
        · simp [length_toWord]
        · intro i hi1 hi2
          rw [getElem_toWord, List.getElem_reverse, getElem_toWord]
          refine congrArg (· + 1) (congrArg (fun p : Fin n ↦ (s p : ℕ)) (Fin.ext ?_))
          simp only [Fin.val_rev, length_toWord]
          omega
      rw [hrev]
      exact ((isFubiniRanking_iff_isFubiniWord_toWord s).mp hf).perm (List.reverse_perm _).symm
    · funext i
      simp [Fin.rev_rev]

/-- Single-run Corollary (`article.tex:340-347`): for `n ≥ 1`,
`|\wflatwruns_1(\FR_n)| = 2^{n-1}`. -/
theorem card_weakFlatWeakRunsFRk_one {n : ℕ} (hn : 1 ≤ n) :
    (weakFlatWeakRunsFRk n 1).card = 2 ^ (n - 1) := by
  have heq : weakFlatWeakRunsFRk n 1 = weakIncFR n := by
    ext r
    have hne : toWord r ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [length_toWord] at this
      omega
    rw [mem_weakFlatWeakRunsFRk, mem_weakIncFR, weakAscentRunCount_eq_one_iff_pairwise_le hne,
      ← monotone_iff_pairwise_le_toWord]
    constructor
    · rintro ⟨hf, _, hm⟩
      exact ⟨hf, hm⟩
    · rintro ⟨hf, hm⟩
      have hcnt : weakAscentRunCount (toWord r) = 1 :=
        (weakAscentRunCount_eq_one_iff_pairwise_le hne).mpr
          ((monotone_iff_pairwise_le_toWord r).mp hm)
      exact ⟨hf, (isFlattenedWeakAscent_of_weakAscentRunCount_le_one
        (le_of_eq hcnt)).isWeaklyFlattenedWeakAscent, hm⟩
  rw [heq, card_weakIncFR]

/-- Single-run Corollary (`article.tex:340-347`): for `n ≥ 1`,
`|\flatwruns_1(\FR_n)| = 2^{n-1}`. -/
theorem card_flatWeakRunsFRk_one {n : ℕ} (hn : 1 ≤ n) :
    (flatWeakRunsFRk n 1).card = 2 ^ (n - 1) := by
  have heq : flatWeakRunsFRk n 1 = weakIncFR n := by
    ext r
    have hne : toWord r ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [length_toWord] at this
      omega
    rw [mem_flatWeakRunsFRk, mem_weakIncFR, weakAscentRunCount_eq_one_iff_pairwise_le hne,
      ← monotone_iff_pairwise_le_toWord]
    constructor
    · rintro ⟨hf, _, hm⟩
      exact ⟨hf, hm⟩
    · rintro ⟨hf, hm⟩
      have hcnt : weakAscentRunCount (toWord r) = 1 :=
        (weakAscentRunCount_eq_one_iff_pairwise_le hne).mpr
          ((monotone_iff_pairwise_le_toWord r).mp hm)
      exact ⟨hf, isFlattenedWeakAscent_of_weakAscentRunCount_le_one (le_of_eq hcnt), hm⟩
  rw [heq, card_weakIncFR]

/-- **Lemma `\ref{singlerun}`**: for `n ≥ 1` and any valid Fubini content `a` of length `n`,
there is a unique flattened Fubini ranking with 1 run of weak ascents and content `a`. -/
theorem card_flatWeakRunsFRk_one_content {n : ℕ} (hn : 1 ≤ n) {a : List ℕ}
    (ha : IsFubiniContent a) (hlen : a.length = n) :
    ((flatWeakRunsFRk n 1).filter fun r ↦ content r = a).card = 1 := by
  let b := a.filter fun x ↦ decide (0 < x)
  have hb_pos : ∀ k ∈ b, 1 ≤ k := by
    intro k hk
    rw [List.mem_filter] at hk
    have hk' : 0 < k := by simpa using hk.2
    omega
  have hsum : b.sum = n := by
    dsimp [b]
    rw [sum_filter_pos_eq_sum, ((isFubiniContent_def a).mp ha).1, hlen]
  have hw := isFubiniWord_canonicalFubiniWord hb_pos
  have hwlen : (canonicalFubiniWord b).length = n := by rw [length_canonicalFubiniWord, hsum]
  let w := canonicalFubiniWord b
  have hbounds : ∀ x ∈ w, 1 ≤ x ∧ x ≤ w.length := fun x hx ↦
    ⟨((isFubiniWord_def w).mp hw x hx).1, ((isFubiniWord_def w).mp hw x hx).2.1⟩
  let r₀ : Fin w.length → Fin w.length := ofWord w hbounds
  let rstar : Fin n → Fin n := Fin.cast hwlen ∘ r₀ ∘ Fin.cast hwlen.symm
  have hto : toWord rstar = w := by
    apply List.ext_getElem
    · rw [length_toWord]; exact hwlen.symm
    · intro i hi1 hi2
      rw [getElem_toWord]
      have hmem := hbounds w[i] (List.getElem_mem hi2)
      simp only [rstar, r₀, Function.comp_apply, Fin.val_cast, ofWord_apply]
      omega
  have hrstar_mem : rstar ∈ (flatWeakRunsFRk n 1).filter fun r ↦ content r = a := by
    have hfub : IsFubiniRanking rstar := by
      rw [isFubiniRanking_iff_isFubiniWord_toWord, hto]
      exact hw
    have hcnt : weakAscentRunCount (toWord rstar) = 1 := by
      have hne : toWord rstar ≠ [] := by
        intro h
        have := congrArg List.length h
        simp [length_toWord] at this
        omega
      rw [weakAscentRunCount_eq_one_iff_pairwise_le hne, hto]
      exact pairwise_le_canonicalFubiniWord hb_pos
    have hcont : content rstar = a := by
      rw [content_eq_wordContent, hto, ← hsum, wordContent_canonicalFubiniWord hb_pos]
      exact expandReducedContent_filter_pos ha
    exact Finset.mem_filter.mpr ⟨mem_flatWeakRunsFRk.mpr
      ⟨hfub, isFlattenedWeakAscent_of_weakAscentRunCount_le_one (le_of_eq hcnt), hcnt⟩, hcont⟩
  have huniq : ∀ r ∈ (flatWeakRunsFRk n 1).filter fun r ↦ content r = a, r = rstar := by
    intro r hr
    rw [Finset.mem_filter, mem_flatWeakRunsFRk] at hr
    obtain ⟨⟨hfub, _, hcnt⟩, hcont⟩ := hr
    have hne : toWord r ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [length_toWord] at this
      omega
    have hpw := (weakAscentRunCount_eq_one_iff_pairwise_le hne).mp hcnt
    apply toWord_injective
    rw [toWord_eq_canonicalFubiniWord_of_pairwise hfub hpw, hto]
    congr 1
    rw [reducedContent_def, hcont]
  rw [Finset.card_eq_one]
  refine ⟨rstar, Finset.eq_singleton_iff_unique_mem.mpr ⟨hrstar_mem, huniq⟩⟩

private theorem length_filter_ofFn {n : ℕ} (f : Fin n → ℕ) (p : ℕ → Bool) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter fun i ↦ p (f i)).card := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.filter_cons, Fin.card_filter_univ_succ]
    cases hp : p (f 0) <;> simp [ih (fun i ↦ f i.succ), add_comm]

theorem card_toFinset_toWord_eq_length_reducedContent {n : ℕ} (r : Fin n → Fin n) :
    (toWord r).toFinset.card = (reducedContent r).length := by
  have h1 : (reducedContent r).length =
      (Finset.univ.filter fun i : Fin n ↦ 0 < rankMultiplicity r i).card := by
    rw [reducedContent_def, content_def]
    simpa using length_filter_ofFn (fun i : Fin n ↦ rankMultiplicity r i) (fun x ↦ decide (0 < x))
  rw [h1]
  symm
  refine Finset.card_bij (fun i _ ↦ (i : ℕ) + 1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rankMultiplicity_pos_iff] at hi
    rw [List.mem_toFinset, mem_toWord_iff]
    obtain ⟨p, hp⟩ := hi
    exact ⟨p, by simp [hp]⟩
  · intro i _ j _ hij
    exact Fin.ext (by omega)
  · intro x hx
    rw [List.mem_toFinset, mem_toWord_iff] at hx
    obtain ⟨p, hp⟩ := hx
    refine ⟨r p, ?_, hp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rankMultiplicity_pos_iff]
    exact ⟨p, rfl⟩

/-- **Lemma `\ref{lem:max_runs_flatwruns}`**: if `r ∈ \flatwruns_k(\FR_n)` has reduced content of
length `m`, then `k < max m 2`. -/
theorem lt_max_two_of_mem_flatWeakRunsFRk {n k : ℕ} {r : Fin n → Fin n}
    (hr : r ∈ flatWeakRunsFRk n k) :
    k < max (reducedContent r).length 2 := by
  rw [mem_flatWeakRunsFRk] at hr
  obtain ⟨_, hflat, hcnt⟩ := hr
  set m := (reducedContent r).length
  have hcard : (toWord r).toFinset.card = m := card_toFinset_toWord_eq_length_reducedContent r
  by_cases hm1 : m ≤ 1
  · have hpw : (toWord r).Pairwise (· ≤ ·) := by
      have hcard1 : (toWord r).toFinset.card ≤ 1 := by omega
      exact List.pairwise_iff_get.mpr fun i j _ ↦ by
        have hi : (toWord r).get i ∈ (toWord r).toFinset := List.mem_toFinset.mpr (List.get_mem _ _)
        have hj : (toWord r).get j ∈ (toWord r).toFinset := List.mem_toFinset.mpr (List.get_mem _ _)
        rw [Finset.card_le_one.mp hcard1 _ hi _ hj]
    have hk1 : k ≤ 1 := by
      rw [← hcnt, weakAscentRunCount_le_one_iff_pairwise_le]
      exact hpw
    omega
  · have hm2 : 2 ≤ m := by omega
    have hne_finset : (toWord r).toFinset.Nonempty := by
      rw [← Finset.card_pos]
      omega
    let M := (toWord r).toFinset.max' hne_finset
    have hM_mem : M ∈ toWord r := List.mem_toFinset.mp (Finset.max'_mem _ hne_finset)
    let lts := weakAscentLeadingTerms (toWord r)
    have hlt_len : lts.length = k := by
      simpa [lts, weakAscentLeadingTerms_def, weakAscentRunCount_def, weakAscentRuns_def] using hcnt
    have hM_not_mem : M ∉ lts := by
      intro hmem
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
      cases idx with
      | zero =>
        by_cases hk1 : lts.length = 1
        · have hrc1 : weakAscentRunCount (toWord r) = 1 := by
            rw [← hk1]
            simp [lts, weakAscentLeadingTerms_def, weakAscentRunCount_def, weakAscentRuns_def]
          have hpw : (toWord r).Pairwise (· ≤ ·) :=
            (weakAscentRunCount_le_one_iff_pairwise_le (toWord r)).mp (le_of_eq hrc1)
          have hne_w : toWord r ≠ [] := by
            intro h
            have : (toWord r).toFinset = ∅ := by simp [h]
            rw [this] at hne_finset
            exact (Finset.not_nonempty_empty hne_finset).elim
          obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil hne_w
          obtain ⟨ltTail, hlt_eq⟩ := leadingTermsByRel_cons_eq (· ≤ ·) a as
          have ha_eq_M : a = M := by
            have : lts[0] = a := by
              simp only [lts, weakAscentLeadingTerms_def, ha, hlt_eq]
              rfl
            rw [← this, hget]
          have hall : ∀ x ∈ toWord r, x = M := by
            intro x hx
            have hle_M : x ≤ M := Finset.le_max' _ _ (List.mem_toFinset.mpr hx)
            have hM_le : M ≤ x := by
              rw [ha] at hpw hx
              rw [List.pairwise_cons] at hpw
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact le_of_eq ha_eq_M.symm
              · exact ha_eq_M ▸ hpw.1 x hx'
            omega
          have hcard1 : (toWord r).toFinset.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro x hx y hy
            rw [List.mem_toFinset] at hx hy
            rw [hall x hx, hall y hy]
          omega
        · have h1lt : 1 < lts.length := by omega
          have hpw_lt : lts.Pairwise (· < ·) := (isFlattenedWeakAscent_iff _).mp hflat
          have hlt01 : lts[0] < lts[1] :=
            (List.pairwise_iff_getElem.mp hpw_lt) 0 1 (by omega) h1lt (by omega)
          have hl1_mem : lts[1] ∈ toWord r := by
            have hm1' : lts[1] ∈ leadingTermsByRel (· ≤ ·) (toWord r) := by
              dsimp only [lts]
              rw [← weakAscentLeadingTerms_def]
              exact List.getElem_mem h1lt
            exact mem_of_mem_leadingTermsByRel (· ≤ ·) hm1'
          have hl1_le : lts[1] ≤ M := Finset.le_max' _ _ (List.mem_toFinset.mpr hl1_mem)
          rw [hget] at hlt01
          omega
      | succ j =>
        let rs := splitByRel (· ≤ ·) (toWord r)
        have hlen_rs : lts.length = rs.length := by
          simp [lts, weakAscentLeadingTerms_def, rs]
        have hj1 : j + 1 < rs.length := by omega
        have hj : j < rs.length := by omega
        have hsep := isChain_adj_not_rel_splitByRel (· ≤ ·) (toWord r)
        have hadj := (List.isChain_iff_getElem.mp hsep) j hj1
        obtain ⟨hu, hv, hnot⟩ := hadj
        have hlt_j1 : lts[j + 1] = rs[j + 1].head hv := by
          simp only [lts, weakAscentLeadingTerms_def, leadingTermsByRel_def]
          have hget_fm : ∀ (ls : List (List ℕ)) (m : ℕ) (hm : m < ls.length)
              (hne : ∀ u ∈ ls, u ≠ []),
              ∃ hm' : m < (ls.filterMap List.head?).length,
                (ls.filterMap List.head?)[m]'hm' =
                  (ls[m]).head (hne ls[m] (List.getElem_mem hm)) := by
            intro ls
            induction ls with
            | nil => intro m hm; simp at hm
            | cons u us ihls =>
              intro m hm hne
              have hu' : u ≠ [] := hne u (List.mem_cons_self ..)
              obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hu'
              cases m with
              | zero => exact ⟨by simp, by simp⟩
              | succ m' =>
                obtain ⟨hm', hres⟩ := ihls m' (by simpa using hm)
                  (fun v hv' ↦ hne v (List.mem_cons_of_mem _ hv'))
                exact ⟨by simpa using hm', by simpa using hres⟩
          exact (hget_fm rs (j + 1) hj1 (fun _ hu' ↦ ne_nil_of_mem_splitByRel (· ≤ ·) hu')).2
        have hlast_mem : rs[j].getLast hu ∈ toWord r := by
          rw [← flatten_splitByRel (· ≤ ·) (toWord r)]
          exact List.mem_flatten.mpr ⟨rs[j], List.getElem_mem hj, List.getLast_mem hu⟩
        have hlast_le : rs[j].getLast hu ≤ M := Finset.le_max' _ _ (List.mem_toFinset.mpr hlast_mem)
        rw [← hlt_j1, hget] at hnot
        exact hnot hlast_le
    have hpw : lts.Pairwise (· < ·) := (isFlattenedWeakAscent_iff _).mp hflat
    have hnd : lts.Nodup := hpw.nodup
    have hsub_set : lts.toFinset ⊆ (toWord r).toFinset.erase M := by
      intro x hx
      rw [List.mem_toFinset] at hx
      refine Finset.mem_erase.mpr
        ⟨?_, List.mem_toFinset.mpr (by
          have hx' : x ∈ leadingTermsByRel (· ≤ ·) (toWord r) := by
            dsimp only [lts] at hx
            rwa [← weakAscentLeadingTerms_def]
          exact mem_of_mem_leadingTermsByRel (· ≤ ·) hx')⟩
      intro rfl
      exact hM_not_mem hx
    have hcard_le := Finset.card_le_card hsub_set
    rw [List.toFinset_card_of_nodup hnd, hlt_len, Finset.card_erase_of_mem
      (List.mem_toFinset.mpr hM_mem), hcard] at hcard_le
    omega

end SingleRun

end Papers.arxiv_2504_06466
