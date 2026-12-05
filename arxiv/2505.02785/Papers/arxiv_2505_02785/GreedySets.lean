module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom-Lukas Breitkopf, Julien Dallot, Antoine
   El-Hayek, Stefan Schmid, "Brief Announcement: Minimizing Energy Solves Relative Majority with
   a Cubic Number of States in Population Protocols", arXiv:2505.02785,
   https://arxiv.org/abs/2505.02785. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02785.Protocol
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.FinsetOps

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Count

/-!
# Greedy Independent Sets, Majority Color, and Circle Bra-ket Sets

This module formalizes Definitions `def:greedy_independent_sets` and `def:braketsets` and
Lemma `lemma:majority_color` from Breitkopf, Dallot, El-Hayek, and Schmid
(`arXiv:2505.02785`, Section 3, `main.tex:234-252, 288-290`).

## Main definitions

* `Papers.arxiv_2505_02785.inputColors`: the multiset of initial input colors of a population.
* `Papers.arxiv_2505_02785.IsUniqueMajority`: predicate stating that `μ` is the unique color in
  strict relative majority in a multiset of input colors (`main.tex:143, 243`).
* `Papers.arxiv_2505_02785.greedyIndependentSets`: the greedy independent set decomposition
  `G_1, ..., G_q` (`main.tex:234-238`, Definition `def:greedy_independent_sets`).
* `Papers.arxiv_2505_02785.circleBraketSet`: the circle bra-ket set `f(G)` of a color set `G`
  (`main.tex:288-290`, Definition `def:braketsets`).
* `Papers.arxiv_2505_02785.circleBraketUnion`: the multiset union `⋃_{p=1..q} f(G_p)`
  (`main.tex:294`).

## Main results

* `Papers.arxiv_2505_02785.majority_color`: Lemma `lemma:majority_color` (`main.tex:240-252`):
  under a unique relative majority color `μ`, `G_q = {μ}` and no `G_p` equals `{j}` for `j ≠ μ`.
* `Papers.arxiv_2505_02785.mem_circleBraketSet_diag_iff`: `⟨j|j⟩ ∈ f(G)` iff `G = {j}`.
* `Papers.arxiv_2505_02785.circleBraketSet_gap_free`: consecutive elements in the sorted order
  of `G` contain no other element of `G` in their open modulo-`k` range.
-/

public section

namespace Papers.arxiv_2505_02785

/-! ### Input Colors and Unique Relative Majority -/

/-- The multiset of input colors assigned to a finite population. -/
def inputColors {ι : Type*} [Fintype ι] {k : ℕ} (init : ι → Fin k) : Multiset (Fin k) :=
  Finset.univ.val.map init

/-- `inputColors` maps `init` over `Finset.univ.val`. -/
theorem inputColors_eq_map {ι : Type*} [Fintype ι] {k : ℕ} (init : ι → Fin k) :
    inputColors init = Finset.univ.val.map init := by
  simp [inputColors]

/-- Cardinality of `inputColors` equals the population size. -/
@[simp]
theorem card_inputColors {ι : Type*} [Fintype ι] {k : ℕ} (init : ι → Fin k) :
    (inputColors init).card = Fintype.card ι := by
  simp [inputColors]

/-- A color `μ` is the unique color in relative majority in a multiset `M` of input colors if it
appears at least once and strictly more often than every other color (`main.tex:143, 243`). -/
def IsUniqueMajority {k : ℕ} (M : Multiset (Fin k)) (μ : Fin k) : Prop :=
  0 < M.count μ ∧ ∀ c : Fin k, c ≠ μ → M.count c < M.count μ

/-- Characterization of `IsUniqueMajority`. -/
theorem isUniqueMajority_iff {k : ℕ} (M : Multiset (Fin k)) (μ : Fin k) :
    IsUniqueMajority M μ ↔
      0 < M.count μ ∧ ∀ c : Fin k, c ≠ μ → M.count c < M.count μ :=
  Iff.rfl

/-- In a nonempty population, having strictly greater support than every other color automatically
implies positive support, hence `IsUniqueMajority`. -/
theorem isUniqueMajority_of_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ}
    {init : ι → Fin k} {μ : Fin k}
    (hstrict : ∀ c : Fin k, c ≠ μ → (inputColors init).count c < (inputColors init).count μ) :
    IsUniqueMajority (inputColors init) μ := by
  refine ⟨?_, hstrict⟩
  obtain ⟨a⟩ := ‹Nonempty ι›
  have hmem : init a ∈ inputColors init := by
    simp [inputColors]
  have hpos : 0 < (inputColors init).count (init a) := Multiset.count_pos.mpr hmem
  by_cases heq : init a = μ
  · simpa [heq] using hpos
  · exact lt_trans hpos (hstrict (init a) heq)

/-! ### Greedy Independent Sets (`main.tex:234-238`) -/

private theorem toFinset_val_le {α : Type*} [DecidableEq α] (M : Multiset α) :
    M.toFinset.val ≤ M := by
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ M
  · have hmem : x ∈ M.toFinset := Multiset.mem_toFinset.mpr hx
    have hcnt : Multiset.count x M.toFinset.val = 1 :=
      Multiset.count_eq_one_of_mem M.toFinset.nodup hmem
    rw [hcnt]
    exact Nat.succ_le_of_lt (Multiset.count_pos.mpr hx)
  · have hnot : x ∉ M.toFinset := by simpa [Multiset.mem_toFinset] using hx
    have hcnt : Multiset.count x M.toFinset.val = 0 :=
      Multiset.count_eq_zero.mpr hnot
    rw [hcnt]
    exact Nat.zero_le _

private theorem count_sub_toFinset {α : Type*} [DecidableEq α] (M : Multiset α) (x : α) :
    (M - M.toFinset.val).count x = M.count x - 1 := by
  rw [Multiset.count_sub]
  by_cases hx : x ∈ M
  · have hmem : x ∈ M.toFinset := Multiset.mem_toFinset.mpr hx
    rw [Multiset.count_eq_one_of_mem M.toFinset.nodup hmem]
  · have hnot : x ∉ M.toFinset := by simpa [Multiset.mem_toFinset] using hx
    rw [Multiset.count_eq_zero.mpr hnot, Multiset.count_eq_zero.mpr hx]

private theorem card_sub_toFinset_lt {α : Type*} [DecidableEq α] {M : Multiset α} (hM : M ≠ 0) :
    (M - M.toFinset.val).card < M.card := by
  have hle := toFinset_val_le M
  rw [Multiset.card_sub hle]
  have hne : M.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hM
    exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
  have hpos : 0 < M.toFinset.val.card := hne.card_pos
  have hcardle : M.toFinset.val.card ≤ M.card := Multiset.card_le_card hle
  omega

/-- The greedy independent set decomposition `G_1, G_2, ..., G_q` of a multiset of colors
(`main.tex:234-238`, Definition `def:greedy_independent_sets`): repeatedly peel off the set of all
distinct colors currently remaining in the multiset. -/
def greedyIndependentSets {k : ℕ} (M : Multiset (Fin k)) : List (Finset (Fin k)) :=
  if M = 0 then []
  else M.toFinset :: greedyIndependentSets (M - M.toFinset.val)
termination_by M.card
decreasing_by exact card_sub_toFinset_lt (by assumption)

/-- The greedy decomposition of the empty multiset is empty. -/
@[simp]
theorem greedyIndependentSets_zero {k : ℕ} :
    greedyIndependentSets (0 : Multiset (Fin k)) = [] := by
  rw [greedyIndependentSets]
  simp

/-- Recursive unfolding of `greedyIndependentSets` on a nonempty multiset. -/
theorem greedyIndependentSets_of_ne_zero {k : ℕ} {M : Multiset (Fin k)} (hM : M ≠ 0) :
    greedyIndependentSets M = M.toFinset :: greedyIndependentSets (M - M.toFinset.val) := by
  rw [greedyIndependentSets]
  simp [hM]

/-- Maximum multiplicity of any color in a multiset `M`. -/
def maxColorCount {k : ℕ} (M : Multiset (Fin k)) : ℕ :=
  M.toFinset.sup (fun c ↦ M.count c)

/-- `M.count c ≤ maxColorCount M` for every color `c`. -/
theorem count_le_maxColorCount {k : ℕ} (M : Multiset (Fin k)) (c : Fin k) :
    M.count c ≤ maxColorCount M := by
  by_cases hc : c ∈ M
  · exact Finset.le_sup (f := fun c ↦ M.count c) (Multiset.mem_toFinset.mpr hc)
  · rw [Multiset.count_eq_zero.mpr hc]
    exact Nat.zero_le _

/-- `maxColorCount M = 0` iff `M = 0`. -/
theorem maxColorCount_eq_zero_iff {k : ℕ} (M : Multiset (Fin k)) :
    maxColorCount M = 0 ↔ M = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos : 0 < M.count c := Multiset.count_pos.mpr hc
    have hle := count_le_maxColorCount M c
    omega
  · rintro rfl
    simp [maxColorCount]

private theorem maxColorCount_sub_toFinset {k : ℕ} (M : Multiset (Fin k)) :
    maxColorCount (M - M.toFinset.val) = maxColorCount M - 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun c _ ↦ ?_
    rw [count_sub_toFinset]
    exact Nat.sub_le_sub_right (count_le_maxColorCount M c) 1
  · by_cases hM : M = 0
    · subst hM; simp [maxColorCount]
    · have hne : M.toFinset.Nonempty := by
        obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hM
        exact ⟨c, Multiset.mem_toFinset.mpr hc⟩
      obtain ⟨c, _, hsup⟩ := Finset.exists_mem_eq_sup M.toFinset hne (fun c ↦ M.count c)
      change maxColorCount M = M.count c at hsup
      rw [hsup, ← count_sub_toFinset M c]
      exact count_le_maxColorCount (M - M.toFinset.val) c

/-- The number `q` of greedy independent sets equals the maximum color multiplicity in `M`. -/
theorem length_greedyIndependentSets {k : ℕ} (M : Multiset (Fin k)) :
    (greedyIndependentSets M).length = maxColorCount M := by
  induction hn : M.card using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases hM : M = 0
    · subst hM
      simp [maxColorCount]
    · rw [greedyIndependentSets_of_ne_zero hM, List.length_cons]
      have hlt : (M - M.toFinset.val).card < n := hn ▸ card_sub_toFinset_lt hM
      rw [ih _ hlt _ rfl, maxColorCount_sub_toFinset]
      have hpos : 0 < maxColorCount M :=
        Nat.pos_of_ne_zero (mt (maxColorCount_eq_zero_iff M).mp hM)
      omega

/-- Color `c` belongs to the `p`-th greedy independent set (0-indexed, corresponding to `G_{p+1}`)
iff `p + 1 ≤ M.count c`. -/
theorem mem_greedyIndependentSets_iff {k : ℕ} (M : Multiset (Fin k))
    (p : ℕ) (hp : p < (greedyIndependentSets M).length) (c : Fin k) :
    c ∈ (greedyIndependentSets M)[p] ↔ p + 1 ≤ M.count c := by
  induction hn : M.card using Nat.strong_induction_on generalizing M p with
  | ind n ih =>
    have hM : M ≠ 0 := by
      rintro rfl
      simp at hp
    have hlt : (M - M.toFinset.val).card < n := hn ▸ card_sub_toFinset_lt hM
    cases p with
    | zero =>
      simp only [greedyIndependentSets_of_ne_zero hM, List.getElem_cons_zero,
        Multiset.mem_toFinset, Nat.zero_add]
      rw [← Multiset.count_pos]
      exact Nat.succ_le_iff.symm
    | succ p' =>
      have hp' : p' < (greedyIndependentSets (M - M.toFinset.val)).length := by
        simpa [greedyIndependentSets_of_ne_zero hM] using hp
      have heq : (greedyIndependentSets M)[p' + 1] =
          (greedyIndependentSets (M - M.toFinset.val))[p'] := by
        simp [greedyIndependentSets_of_ne_zero hM]
      rw [heq, ih _ hlt _ p' hp' rfl, count_sub_toFinset]
      omega

/-- Every greedy independent set is nonempty. -/
theorem greedyIndependentSets_nonempty {k : ℕ} (M : Multiset (Fin k))
    (p : ℕ) (hp : p < (greedyIndependentSets M).length) :
    ((greedyIndependentSets M)[p]).Nonempty := by
  have hM : M ≠ 0 := by
    rintro rfl
    simp at hp
  have hne : M.toFinset.Nonempty := by
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hM
    exact ⟨c, Multiset.mem_toFinset.mpr hc⟩
  obtain ⟨c, _, hsup⟩ := Finset.exists_mem_eq_sup M.toFinset hne (fun c ↦ M.count c)
  refine ⟨c, (mem_greedyIndependentSets_iff M p hp c).mpr ?_⟩
  rw [length_greedyIndependentSets] at hp
  change maxColorCount M = M.count c at hsup
  omega

/-- The greedy independent sets partition the input multiset `M`. -/
theorem sum_greedyIndependentSets {k : ℕ} (M : Multiset (Fin k)) :
    ((greedyIndependentSets M).map Finset.val).sum = M := by
  induction hn : M.card using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases hM : M = 0
    · subst hM; simp
    · rw [greedyIndependentSets_of_ne_zero hM, List.map_cons, List.sum_cons]
      have hlt : (M - M.toFinset.val).card < n := hn ▸ card_sub_toFinset_lt hM
      rw [ih _ hlt _ rfl]
      exact add_tsub_cancel_of_le (toFinset_val_le M)

/-- The multiplicity of `c` in the first `r` greedy independent sets equals `min r (M.count c)`. -/
theorem count_take_greedyIndependentSets {k : ℕ} (M : Multiset (Fin k))
    (r : ℕ) (hr : r ≤ (greedyIndependentSets M).length) (c : Fin k) :
    ((((greedyIndependentSets M).take r).map Finset.val).sum).count c =
      min r (M.count c) := by
  induction r with
  | zero => simp
  | succ r' ih =>
    have hr' : r' < (greedyIndependentSets M).length := Nat.lt_of_succ_le hr
    rw [List.take_succ_eq_append_getElem hr', List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, Multiset.count_add, ih (le_of_lt hr')]
    by_cases hmem : c ∈ (greedyIndependentSets M)[r']
    · have hle : r' + 1 ≤ M.count c := (mem_greedyIndependentSets_iff M r' hr' c).mp hmem
      have hcnt : ((greedyIndependentSets M)[r']).val.count c = 1 :=
        Multiset.count_eq_one_of_mem ((greedyIndependentSets M)[r']).nodup hmem
      rw [hcnt]
      omega
    · have hgt : ¬ r' + 1 ≤ M.count c := mt (mem_greedyIndependentSets_iff M r' hr' c).mpr hmem
      have hcnt : ((greedyIndependentSets M)[r']).val.count c = 0 :=
        Multiset.count_eq_zero.mpr hmem
      rw [hcnt]
      omega

/-! ### Lemma 1: Majority Color (`main.tex:240-252`) -/

/-- **Lemma 1 (Majority Color)** (`main.tex:240-252`, `lemma:majority_color`):
If `μ` is the unique color in relative majority in the input multiset `M`, then the last greedy
independent set equals `{μ}` (`G_q = {μ}`), and no greedy independent set equals `{j}` for any
`j ≠ μ`. -/
theorem majority_color {k : ℕ} {M : Multiset (Fin k)} {μ : Fin k}
    (hmaj : IsUniqueMajority M μ) :
    ∃ hq : 0 < (greedyIndependentSets M).length,
      (greedyIndependentSets M)[(greedyIndependentSets M).length - 1] = {μ} ∧
      ∀ (j : Fin k), j ≠ μ → ∀ (p : ℕ) (hp : p < (greedyIndependentSets M).length),
        (greedyIndependentSets M)[p] ≠ {j} := by
  obtain ⟨hpos, hstrict⟩ := hmaj
  have hmax : maxColorCount M = M.count μ := by
    apply le_antisymm
    · refine Finset.sup_le fun c _ ↦ ?_
      by_cases h : c = μ
      · subst h; exact le_rfl
      · exact le_of_lt (hstrict c h)
    · exact count_le_maxColorCount M μ
  have hlen : (greedyIndependentSets M).length = M.count μ := by
    rw [length_greedyIndependentSets, hmax]
  have hq : 0 < (greedyIndependentSets M).length := by omega
  refine ⟨hq, ?_, ?_⟩
  · ext c
    rw [mem_greedyIndependentSets_iff M ((greedyIndependentSets M).length - 1) (by omega) c,
      Finset.mem_singleton]
    have hidx : (greedyIndependentSets M).length - 1 + 1 = M.count μ := by omega
    rw [hidx]
    constructor
    · intro hle
      by_contra hne
      have := hstrict c hne
      omega
    · rintro rfl
      exact le_rfl
  · intro j hj p hp heq
    have hμmem : μ ∈ (greedyIndependentSets M)[p] := by
      rw [mem_greedyIndependentSets_iff M p hp μ]
      omega
    rw [heq, Finset.mem_singleton] at hμmem
    exact hj hμmem.symm

/-! ### Circle Bra-ket Sets (`main.tex:288-290`) -/

/-- The circle bra-ket set `f(G) = {⟨g_0|g_1⟩, ⟨g_1|g_2⟩, ..., ⟨g_m|g_0⟩}` of a color set `G`
(`main.tex:288-290`, Definition `def:braketsets`), where `g_0 < g_1 < ... < g_m` are the elements
of `G` sorted in increasing order. -/
def circleBraketSet {k : ℕ} (G : Finset (Fin k)) : Finset (Braket k) :=
  let L := G.sort (· ≤ ·)
  Finset.univ.image fun i : Fin L.length ↦
    ⟨L[i.val], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      have := i.isLt; omega)))⟩

/-- Membership characterization for `circleBraketSet G`. -/
theorem mem_circleBraketSet_iff {k : ℕ} {G : Finset (Fin k)} {bk : Braket k} :
    bk ∈ circleBraketSet G ↔
      ∃ i : Fin (G.sort (· ≤ ·)).length,
        bk = ⟨(G.sort (· ≤ ·))[i.val],
          (G.sort (· ≤ ·))[(i.val + 1) % (G.sort (· ≤ ·)).length]'(Nat.mod_lt _
            (Nat.pos_of_ne_zero (by have := i.isLt; omega)))⟩ := by
  unfold circleBraketSet
  simp only [Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- The multiset union `⋃_{p=1..q} f(G_p)` of the circle bra-ket sets of the greedy independent
sets of `M` (`main.tex:294`). -/
def circleBraketUnion {k : ℕ} (M : Multiset (Fin k)) : Multiset (Braket k) :=
  ((greedyIndependentSets M).map (fun G ↦ (circleBraketSet G).val)).sum

/-- Partial multiset union `⋃_{p=1..r} f(G_p)` for the first `r` greedy independent sets
(`main.tex:302`). -/
def circleBraketPrefix {k : ℕ} (M : Multiset (Fin k)) (r : ℕ) : Multiset (Braket k) :=
  (((greedyIndependentSets M).take r).map (fun G ↦ (circleBraketSet G).val)).sum

/-- `circleBraketPrefix M 0 = 0`. -/
@[simp]
theorem circleBraketPrefix_zero {k : ℕ} (M : Multiset (Fin k)) :
    circleBraketPrefix M 0 = 0 := by
  simp [circleBraketPrefix]

/-- `circleBraketPrefix M q = circleBraketUnion M` when `q = (greedyIndependentSets M).length`. -/
theorem circleBraketPrefix_length {k : ℕ} (M : Multiset (Fin k)) :
    circleBraketPrefix M (greedyIndependentSets M).length = circleBraketUnion M := by
  simp [circleBraketPrefix, circleBraketUnion]

/-- Step relation for `circleBraketPrefix`. -/
theorem circleBraketPrefix_succ {k : ℕ} (M : Multiset (Fin k)) {r : ℕ}
    (hr : r < (greedyIndependentSets M).length) :
    circleBraketPrefix M (r + 1) =
      circleBraketPrefix M r + (circleBraketSet (greedyIndependentSets M)[r]).val := by
  unfold circleBraketPrefix
  rw [List.take_succ_eq_append_getElem hr, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

/-- The circle bra-ket set of a singleton `{i}` is `{⟨i|i⟩}` (`main.tex:315`). -/
theorem circleBraketSet_singleton {k : ℕ} (i : Fin k) :
    circleBraketSet ({i} : Finset (Fin k)) = {⟨i, i⟩} := by
  unfold circleBraketSet
  have hsort : ({i} : Finset (Fin k)).sort (· ≤ ·) = [i] := by
    simp [Finset.sort_singleton]
  ext bk
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨idx, hidx⟩, rfl⟩
    have hidx0 : idx = 0 := by rw [hsort] at hidx; simp at hidx; omega
    subst hidx0
    simp [hsort]
  · rintro rfl
    refine ⟨⟨0, by simp [hsort]⟩, ?_⟩
    simp [hsort]

private theorem sort_strictMono {k : ℕ} (G : Finset (Fin k)) :
    StrictMono (fun i : Fin (G.sort (· ≤ ·)).length ↦ (G.sort (· ≤ ·))[i.val]) := by
  intro i j hij
  have hpw : (G.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((G.pairwise_sort (· ≤ ·)).and (G.sort_nodup (· ≤ ·))).imp fun ⟨hle, hne⟩ ↦
      lt_of_le_of_ne hle hne
  exact List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hij

private theorem sort_getElem_injective {k : ℕ} (G : Finset (Fin k)) :
    Function.Injective (fun i : Fin (G.sort (· ≤ ·)).length ↦ (G.sort (· ≤ ·))[i.val]) := by
  have hnd : (G.sort (· ≤ ·)).Nodup := G.sort_nodup (· ≤ ·)
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)

private theorem map_univ_sort_getElem {k : ℕ} (G : Finset (Fin k)) :
    Finset.univ.val.map (fun i : Fin (G.sort (· ≤ ·)).length ↦ (G.sort (· ≤ ·))[i.val]) =
      G.val := by
  set L := G.sort (· ≤ ·)
  have himg : (Finset.univ.image (fun i : Fin L.length ↦ L[i.val])).val =
      Finset.univ.val.map (fun i : Fin L.length ↦ L[i.val]) :=
    Finset.image_val_of_injOn (fun a _ b _ h ↦ sort_getElem_injective G h)
  rw [← himg]
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [← Finset.mem_sort (r := (· ≤ ·)), List.mem_iff_getElem]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, i.isLt, rfl⟩
  · rintro ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, hidx⟩, rfl⟩

/-- Cardinality of `circleBraketSet G` equals `G.card`. -/
@[simp]
theorem card_circleBraketSet {k : ℕ} (G : Finset (Fin k)) :
    (circleBraketSet G).card = G.card := by
  unfold circleBraketSet
  rw [Finset.card_image_of_injective]
  · simp [Finset.length_sort]
  · intro i j hij
    have hbra : (G.sort (· ≤ ·))[i.val] = (G.sort (· ≤ ·))[j.val] :=
      congrArg Braket.bra hij
    exact sort_getElem_injective G hbra

/-- The multiset of bras in `circleBraketSet G` equals `G.val`. -/
theorem map_bra_circleBraketSet {k : ℕ} (G : Finset (Fin k)) :
    (circleBraketSet G).val.map Braket.bra = G.val := by
  unfold circleBraketSet
  set L := G.sort (· ≤ ·)
  have hinj : Function.Injective (fun i : Fin L.length ↦
      (⟨L[i.val], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        have := i.isLt; omega)))⟩ : Braket k)) := by
    intro i j hij
    exact sort_getElem_injective G (congrArg Braket.bra hij)
  have himg : (Finset.univ.image fun i : Fin L.length ↦
      (⟨L[i.val], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        have := i.isLt; omega)))⟩ : Braket k)).val =
      Finset.univ.val.map fun i : Fin L.length ↦
        (⟨L[i.val], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by
          have := i.isLt; omega)))⟩ : Braket k) :=
    Finset.image_val_of_injOn (fun a _ b _ h ↦ hinj h)
  rw [himg, Multiset.map_map]
  exact map_univ_sort_getElem G

/-- The multiset of kets in `circleBraketSet G` equals `G.val`. -/
theorem map_ket_circleBraketSet {k : ℕ} (G : Finset (Fin k)) :
    (circleBraketSet G).val.map Braket.ket = G.val := by
  unfold circleBraketSet
  set L := G.sort (· ≤ ·)
  have hinj : Function.Injective (fun i : Fin L.length ↦
      (⟨L[i.val], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        have := i.isLt; omega)))⟩ : Braket k)) := by
    intro i j hij
    exact sort_getElem_injective G (congrArg Braket.bra hij)
  have himg : (Finset.univ.image fun i : Fin L.length ↦
      (⟨L[i.val], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        have := i.isLt; omega)))⟩ : Braket k)).val =
      Finset.univ.val.map fun i : Fin L.length ↦
        (⟨L[i.val], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by
          have := i.isLt; omega)))⟩ : Braket k) :=
    Finset.image_val_of_injOn (fun a _ b _ h ↦ hinj h)
  rw [himg, Multiset.map_map]
  let succMod : Fin L.length ≃ Fin L.length :=
    { toFun := fun i ↦ ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by have := i.isLt; omega)⟩
      invFun := fun j ↦ ⟨(j.val + L.length - 1) % L.length,
        Nat.mod_lt _ (by have := j.isLt; omega)⟩
      left_inv := fun i ↦ by
        apply Fin.ext
        dsimp only
        have hi := i.isLt
        by_cases h : i.val + 1 = L.length
        · rw [h, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hlt : i.val + 1 < L.length := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have heq : i.val + 1 + L.length - 1 = i.val + L.length := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun j ↦ by
        apply Fin.ext
        dsimp only
        have hj := j.isLt
        by_cases h : j.val = 0
        · rw [h, Nat.zero_add]
          have hlt : L.length - 1 < L.length := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have heq : L.length - 1 + 1 = L.length := by omega
          rw [heq, Nat.mod_self]
        · have heq : j.val + L.length - 1 = (j.val - 1) + L.length := by omega
          have hlt1 : j.val - 1 < L.length := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
          have heq2 : j.val - 1 + 1 = j.val := by omega
          rw [heq2, Nat.mod_eq_of_lt hj] }
  have hperm : Finset.univ.val.map (fun i : Fin L.length ↦ L[(succMod i).val]) =
      Finset.univ.val.map (fun j : Fin L.length ↦ L[j.val]) := by
    have hmap : Finset.univ.val.map (fun i : Fin L.length ↦ L[(succMod i).val]) =
        (Finset.univ.val.map succMod).map (fun j : Fin L.length ↦ L[j.val]) := by
      rw [Multiset.map_map]; rfl
    rw [hmap]
    congr 1
    have hset : (Finset.univ.image succMod) = Finset.univ := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨succMod.symm j, succMod.apply_symm_apply j⟩
    rw [← Finset.image_val_of_injOn (fun a _ b _ h ↦ succMod.injective h), hset]
  change Finset.univ.val.map (fun i : Fin L.length ↦ L[(succMod i).val]) = G.val
  rw [hperm]
  exact map_univ_sort_getElem G

/-- Total cardinality of `circleBraketUnion M` equals `M.card`. -/
theorem card_circleBraketUnion {k : ℕ} (M : Multiset (Fin k)) :
    (circleBraketUnion M).card = M.card := by
  unfold circleBraketUnion
  have hcard : ∀ (gs : List (Finset (Fin k))),
      (gs.map (fun G ↦ (circleBraketSet G).val)).sum.card =
        (gs.map Finset.val).sum.card := by
    intro gs
    induction gs with
    | nil => simp
    | cons G rest ih =>
      simp only [List.map_cons, List.sum_cons, Multiset.card_add, ih]
      change (circleBraketSet G).card + _ = G.card + _
      rw [card_circleBraketSet]
  rw [hcard, sum_greedyIndependentSets]

/-- The multiset of bras in `circleBraketPrefix M r` has count `min r (M.count c)` for every `c`. -/
theorem count_map_bra_circleBraketPrefix {k : ℕ} (M : Multiset (Fin k))
    (r : ℕ) (hr : r ≤ (greedyIndependentSets M).length) (c : Fin k) :
    ((circleBraketPrefix M r).map Braket.bra).count c = min r (M.count c) := by
  have hmap : (circleBraketPrefix M r).map Braket.bra =
      (((greedyIndependentSets M).take r).map Finset.val).sum := by
    unfold circleBraketPrefix
    have hgen : ∀ (gs : List (Finset (Fin k))),
        (gs.map (fun G ↦ (circleBraketSet G).val)).sum.map Braket.bra =
          (gs.map Finset.val).sum := by
      intro gs
      induction gs with
      | nil => simp
      | cons G rest ih =>
        simp only [List.map_cons, List.sum_cons, Multiset.map_add, map_bra_circleBraketSet, ih]
    exact hgen _
  rw [hmap, count_take_greedyIndependentSets M r hr c]

/-- The multiset of kets in `circleBraketPrefix M r` has count `min r (M.count c)` for every `c`. -/
theorem count_map_ket_circleBraketPrefix {k : ℕ} (M : Multiset (Fin k))
    (r : ℕ) (hr : r ≤ (greedyIndependentSets M).length) (c : Fin k) :
    ((circleBraketPrefix M r).map Braket.ket).count c = min r (M.count c) := by
  have hmap : (circleBraketPrefix M r).map Braket.ket =
      (((greedyIndependentSets M).take r).map Finset.val).sum := by
    unfold circleBraketPrefix
    have hgen : ∀ (gs : List (Finset (Fin k))),
        (gs.map (fun G ↦ (circleBraketSet G).val)).sum.map Braket.ket =
          (gs.map Finset.val).sum := by
      intro gs
      induction gs with
      | nil => simp
      | cons G rest ih =>
        simp only [List.map_cons, List.sum_cons, Multiset.map_add, map_ket_circleBraketSet, ih]
    exact hgen _
  rw [hmap, count_take_greedyIndependentSets M r hr c]

/-- A diagonal bra-ket `⟨j|j⟩` belongs to `circleBraketSet G` iff `G = {j}`. -/
theorem mem_circleBraketSet_diag_iff {k : ℕ} (G : Finset (Fin k)) (j : Fin k) :
    (⟨j, j⟩ : Braket k) ∈ circleBraketSet G ↔ G = {j} := by
  constructor
  · intro hmem
    unfold circleBraketSet at hmem
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hmod : (i.val + 1) % (G.sort (· ≤ ·)).length < (G.sort (· ≤ ·)).length :=
      Nat.mod_lt _ (by have := i.isLt; omega)
    have hbra : (G.sort (· ≤ ·))[i.val] = j := congrArg Braket.bra hi
    have hket : (G.sort (· ≤ ·))[(i.val + 1) % (G.sort (· ≤ ·)).length]'hmod = j :=
      congrArg Braket.ket hi
    have hidx : (⟨(i.val + 1) % (G.sort (· ≤ ·)).length, hmod⟩ :
        Fin (G.sort (· ≤ ·)).length) = i :=
      sort_getElem_injective G (hket.trans hbra.symm)
    have hval : (i.val + 1) % (G.sort (· ≤ ·)).length = i.val := congrArg Fin.val hidx
    have hlen1 : (G.sort (· ≤ ·)).length = 1 := by
      have hiLt := i.isLt
      by_cases h : i.val + 1 < (G.sort (· ≤ ·)).length
      · rw [Nat.mod_eq_of_lt h] at hval; omega
      · have hEq : i.val + 1 = (G.sort (· ≤ ·)).length := by omega
        rw [hEq, Nat.mod_self] at hval
        omega
    have hcard1 : G.card = 1 := by simpa [Finset.length_sort] using hlen1
    have hjmem : j ∈ G := by
      rw [← Finset.mem_sort (r := (· ≤ ·)), ← hbra]
      exact List.getElem_mem _
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hjmem, fun x hx ↦ by
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
      rw [hy, Finset.mem_singleton] at hjmem hx
      exact hx.trans hjmem.symm⟩
  · rintro rfl
    rw [circleBraketSet_singleton]
    exact Finset.mem_singleton_self _

/-- For any element `⟨g_l|g_{l+1}⟩` of `circleBraketSet G` when `2 ≤ G.card`, the bra and ket are
distinct and no color `x ∈ G` lies in the open modulo-`k` range `(g_l, g_{l+1})_k`. -/
theorem circleBraketSet_gap_free {k : ℕ} {G : Finset (Fin k)} (hcard : 2 ≤ G.card)
    {bk : Braket k} (hbk : bk ∈ circleBraketSet G) :
    bk.bra ∈ G ∧ bk.ket ∈ G ∧ bk.bra ≠ bk.ket ∧
      ∀ x ∈ G, x.val ∉ modOpenRange bk.bra.val bk.ket.val k := by
  unfold circleBraketSet at hbk
  set L := G.sort (· ≤ ·)
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hbk
  obtain ⟨i, rfl⟩ := hbk
  dsimp only
  have hlen : L.length = G.card := G.length_sort (· ≤ ·)
  have hmono : StrictMono (fun t : Fin L.length ↦ L[t.val]) := sort_strictMono G
  let j : Fin L.length := ⟨(i.val + 1) % L.length, Nat.mod_lt _ (by have := i.isLt; omega)⟩
  have hiLt : i.val < L.length := i.isLt
  have hmem_bra : L[i.val] ∈ G := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
  have hmem_ket : L[j.val] ∈ G := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
  have hij_ne : i ≠ j := by
    intro h
    have hv : i.val = (i.val + 1) % L.length := congrArg Fin.val h
    by_cases hlt : i.val + 1 < L.length
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have heq : i.val + 1 = L.length := by omega
      rw [heq, Nat.mod_self] at hv
      omega
  have hne : L[i.val] ≠ L[j.val] := fun h ↦ hij_ne (sort_getElem_injective G h)
  refine ⟨hmem_bra, hmem_ket, hne, ?_⟩
  intro x hx hrange
  have hxL : x ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr hx
  obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hxL
  let t : Fin L.length := ⟨idx, hidx_lt⟩
  by_cases hlt : i.val + 1 < L.length
  · have hjval : j.val = i.val + 1 := Nat.mod_eq_of_lt hlt
    have hij_lt : i < j := by
      change i.val < j.val
      omega
    have hlt_val : L[i.val] < L[j.val] := hmono hij_lt
    have ⟨h₁, h₂⟩ := (mem_modOpenRange_fin_of_lt hlt_val).mp hrange
    have ht₁ : i.val < t.val := hmono.lt_iff_lt.mp h₁
    have ht₂ : t.val < j.val := hmono.lt_iff_lt.mp h₂
    omega
  · have heq : i.val + 1 = L.length := by omega
    have hjval : j.val = 0 := by
      change (i.val + 1) % L.length = 0
      rw [heq, Nat.mod_self]
    have hji_lt : j < i := by
      change j.val < i.val
      omega
    have hgt_val : L[j.val] < L[i.val] := hmono hji_lt
    have hcases := (mem_modOpenRange_fin_of_gt hgt_val).mp hrange
    rcases hcases with h₁ | h₂
    · have ht₁ : i.val < t.val := hmono.lt_iff_lt.mp h₁
      have : t.val < L.length := t.isLt
      omega
    · have ht₂ : t.val < j.val := hmono.lt_iff_lt.mp h₂
      omega

private theorem mem_list_sum_multiset_iff {α : Type*} {l : List (Multiset α)} {x : α} :
    x ∈ l.sum ↔ ∃ s ∈ l, x ∈ s := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, Multiset.mem_add, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨s, hs, hx⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨s, Or.inr hs, hx⟩
    · rintro ⟨s, rfl | hs, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨s, hs, hx⟩

/-- Membership in `circleBraketUnion M` holds iff `bk` lies in `circleBraketSet G_p` for some
greedy independent set `G_p` of `M`. -/
theorem mem_circleBraketUnion_iff {k : ℕ} {M : Multiset (Fin k)} {bk : Braket k} :
    bk ∈ circleBraketUnion M ↔
      ∃ (p : ℕ) (hp : p < (greedyIndependentSets M).length),
        bk ∈ circleBraketSet (greedyIndependentSets M)[p] := by
  unfold circleBraketUnion
  rw [mem_list_sum_multiset_iff]
  simp only [List.mem_map]
  constructor
  · rintro ⟨s, ⟨G, hG, rfl⟩, hmem⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hG
    exact ⟨p, hp, hmem⟩
  · rintro ⟨p, hp, hmem⟩
    exact ⟨(circleBraketSet (greedyIndependentSets M)[p]).val,
      ⟨(greedyIndependentSets M)[p], List.getElem_mem hp, rfl⟩, hmem⟩

end Papers.arxiv_2505_02785
