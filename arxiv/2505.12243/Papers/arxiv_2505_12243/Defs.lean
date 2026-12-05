module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilan Adler, Richard M. Karp, Sheldon M.
   Ross, "Improved Bounds on the Probability of a Union and on the Number of Events that Occur",
   arXiv:2505.12243 (v1), https://arxiv.org/abs/2505.12243v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Data.Fintype.OrderStatistic
public import PaperLib.Statistics.Nonparametric.Regression
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset

/-!
# Canonical Definitions and Combinatorial Primitives for `arXiv:2505.12243v1`

Canonical definitions and basic API lemmas for the formalization of Ilan Adler, Richard M. Karp,
and Sheldon M. Ross, *Improved Bounds on the Probability of a Union and on the Number of Events that
Occur* (`arXiv:2505.12243v1`, Sections 1–3):

- `Papers.arxiv_2505_12243.intChoose`: the integer binomial convention $\binom{t}{s}$ returning
  $0$ whenever $\min(s, t) < 0$ or $s > t$.
- `Papers.arxiv_2505_12243.sumInterProb`: the $j$-th Bonferroni sum $S_j$ of probabilities of
  all $j$-way intersections of $n$ events $A_0, \ldots, A_{n-1}$, defined on canonical `Measure Ω`
  and `Finset.powersetCard`.
- `Papers.arxiv_2505_12243.bonferroniPartialSum`: the truncated inclusion-exclusion sum
  $\sum_{j=r}^k (-1)^{r+j} \binom{j-1}{r-1} S_j$.
- `Papers.arxiv_2505_12243.tailTuples` and `Papers.arxiv_2505_12243.tailMaxInterSum`: the
  tail index sets $T(r_1, \ldots, r_{k+1-i})$ and the sum of maximal intersection probabilities over
  strictly increasing prefixes.
- `Papers.arxiv_2505_12243.kthLargestTailInterProb` and
  `Papers.arxiv_2505_12243.avgPermTailBound`: the $s$-th largest intersection probability
  $W_s(R)$ defined via `Fintype.orderStatistic` on the complement $R^c$, and the random-permutation
  weighted lower bound.

## Main declarations

- `Papers.arxiv_2505_12243.intChoose`, `intChoose_def`, `intChoose_of_natCast`,
  `intChoose_of_neg_left`, `intChoose_of_neg_right`, `intChoose_of_lt`, `intChoose_zero_right`,
  `intChoose_self`, `intChoose_sub_eq_natChoose`, `intChoose_succ_succ`.
- `Papers.arxiv_2505_12243.sumInterProb`, `sumInterProb_def`, `sumInterProb_zero`,
  `sumInterProb_of_gt`, `sumInterProb_nonneg`, `sumInterProb_comp_perm`.
- `Papers.arxiv_2505_12243.bonferroniPartialSum`, `bonferroniPartialSum_def`.
- `Papers.arxiv_2505_12243.tailTuples`, `tailTuples_def`, `mem_tailTuples_iff`,
  `disjoint_of_mem_tailTuples`, `tailMaxInterProb`, `tailMaxInterProb_def`,
  `tailMaxInterProb_nonneg`, `tailMaxInterProb_of_not_nonempty`,
  `measureReal_iInter_le_tailMaxInterProb`, `tailMaxInterSum`, `tailMaxInterSum_def`,
  `tailMaxInterSum_nonneg`.
- `Papers.arxiv_2505_12243.kthLargestTailInterProb`, `kthLargestTailInterProb_def`,
  `kthLargestTailInterProb_nonneg`, `kthLargestTailInterProb_antitone`,
  `avgPermTailBound`, `avgPermTailBound_def`, `avgPermTailBound_nonneg`.

## Source correspondence

- Source file: `main.tex` (lines 42–65, 178–193, 231–262;
  `arXiv:2505.12243`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2505_12243

section IntChoose

/-- The integer binomial coefficient $\binom{t}{s}$ from the paper's notational conventions:
equals $0$ if $\min(s, t) < 0$ or $s > t$, and $t! / (s!(t - s)!)$ otherwise. -/
def intChoose (t s : ℤ) : ℕ :=
  if 0 ≤ t ∧ 0 ≤ s ∧ s ≤ t then Nat.choose t.toNat s.toNat else 0

/-- Definitional equation for `intChoose`. -/
theorem intChoose_def (t s : ℤ) :
    intChoose t s = if 0 ≤ t ∧ 0 ≤ s ∧ s ≤ t then Nat.choose t.toNat s.toNat else 0 :=
  rfl

/-- On nonnegative integers, `intChoose` coincides with `Nat.choose`. -/
@[simp]
theorem intChoose_of_natCast (t s : ℕ) : intChoose (t : ℤ) (s : ℤ) = Nat.choose t s := by
  rw [intChoose_def]
  split_ifs with h
  · rfl
  · have hlt : t < s := by omega
    exact (Nat.choose_eq_zero_of_lt hlt).symm

/-- `intChoose t s` vanishes when `t < 0`. -/
@[simp]
theorem intChoose_of_neg_left {t : ℤ} (ht : t < 0) (s : ℤ) : intChoose t s = 0 := by
  rw [intChoose_def, ite_eq_right (fun h ↦ absurd ht (not_lt.mpr h.1))]

/-- `intChoose t s` vanishes when `s < 0`. -/
@[simp]
theorem intChoose_of_neg_right (t : ℤ) {s : ℤ} (hs : s < 0) : intChoose t s = 0 := by
  rw [intChoose_def, ite_eq_right (fun h ↦ absurd hs (not_lt.mpr h.2.1))]

/-- `intChoose t s` vanishes when `t < s`. -/
@[simp]
theorem intChoose_of_lt {t s : ℤ} (hts : t < s) : intChoose t s = 0 := by
  rw [intChoose_def, ite_eq_right (fun h ↦ absurd hts (not_lt.mpr h.2.2))]

/-- `intChoose t 0` equals `1` for `0 ≤ t` and `0` otherwise. -/
@[simp]
theorem intChoose_zero_right (t : ℤ) : intChoose t 0 = if 0 ≤ t then 1 else 0 := by
  rw [intChoose_def]
  by_cases ht : 0 ≤ t
  · simp [ht]
  · simp [ht]

/-- `intChoose t t` equals `1` for `0 ≤ t` and `0` otherwise. -/
@[simp]
theorem intChoose_self (t : ℤ) : intChoose t t = if 0 ≤ t then 1 else 0 := by
  rw [intChoose_def]
  by_cases ht : 0 ≤ t
  · simp [ht]
  · simp [ht]

/-- When `i < k`, the truncated natural binomial coefficient `Nat.choose (m - i) (k - i)` agrees
with `intChoose ((m : ℤ) - i) ((k : ℤ) - i)` for every `m : ℕ`. -/
theorem intChoose_sub_eq_natChoose (m i k : ℕ) (hik : i < k) :
    intChoose ((m : ℤ) - (i : ℤ)) ((k : ℤ) - (i : ℤ)) = Nat.choose (m - i) (k - i) := by
  by_cases hmi : i ≤ m
  · rw [show (m : ℤ) - (i : ℤ) = ((m - i : ℕ) : ℤ) by omega,
      show (k : ℤ) - (i : ℤ) = ((k - i : ℕ) : ℤ) by omega, intChoose_of_natCast]
  · have hm : m < i := Nat.lt_of_not_ge hmi
    rw [intChoose_of_neg_left (by omega), Nat.sub_eq_zero_of_le hm.le,
      Nat.choose_eq_zero_of_lt (by omega)]

/-- Pascal's identity holds for `intChoose t s` whenever `t ≠ -1` (and in particular for all
`0 ≤ t`). -/
theorem intChoose_succ_succ {t s : ℤ} (htne : t ≠ -1) :
    intChoose (t + 1) (s + 1) = intChoose t s + intChoose t (s + 1) := by
  by_cases ht : t < -1
  · rw [intChoose_of_neg_left (show t + 1 < 0 by omega),
      intChoose_of_neg_left (show t < 0 by omega), intChoose_of_neg_left (show t < 0 by omega)]
  · have ht0 : 0 ≤ t := by omega
    by_cases hs : s < -1
    · rw [intChoose_of_neg_right _ (show s + 1 < 0 by omega),
        intChoose_of_neg_right _ (show s < 0 by omega),
        intChoose_of_neg_right _ (show s + 1 < 0 by omega)]
    · by_cases hsm1 : s = -1
      · subst hsm1; simp [ht0, show 0 ≤ t + 1 by omega]
      · have hs0 : 0 ≤ s := by omega
        lift t to ℕ using ht0
        lift s to ℕ using hs0
        rw [show (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by rfl,
          show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) by rfl]
        simp only [intChoose_of_natCast]
        exact Nat.choose_succ_succ t s

end IntChoose

section BonferroniSums

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For a family of $n$ events $A : \mathrm{Fin}\,n \to \mathrm{Set}\,\Omega$ in a measure space
$(\Omega, P)$, `sumInterProb P A j` denotes $S_j$, the sum of the probabilities $P(\bigcap_{a \in t}
A_a)$ over all $j$-element subsets $t \subseteq \mathrm{Fin}\,n$. -/
noncomputable def sumInterProb (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω) (j : ℕ) : ℝ :=
  ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard j, P.real (⋂ a ∈ t, A a)

/-- Definitional equation for `sumInterProb`. -/
theorem sumInterProb_def (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω) (j : ℕ) :
    sumInterProb P A j =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard j, P.real (⋂ a ∈ t, A a) :=
  rfl

/-- At `j = 0`, `sumInterProb P A 0` equals `P.real Set.univ` (hence `1` for probability
measures). -/
@[simp]
theorem sumInterProb_zero (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω) :
    sumInterProb P A 0 = P.real Set.univ := by
  simp [sumInterProb_def]

/-- For `n < j`, there are no `j`-element subsets of `Fin n`, so `sumInterProb P A j = 0`. -/
@[simp]
theorem sumInterProb_of_gt {P : Measure Ω} {n j : ℕ} (A : Fin n → Set Ω) (hj : n < j) :
    sumInterProb P A j = 0 := by
  rw [sumInterProb_def, Finset.powersetCard_eq_empty.mpr (by simpa using hj), Finset.sum_empty]

/-- `sumInterProb P A j` is always nonnegative. -/
theorem sumInterProb_nonneg (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω) (j : ℕ) :
    0 ≤ sumInterProb P A j :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- Reindexing the $n$ events by a permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$ leaves
`sumInterProb` invariant. -/
theorem sumInterProb_comp_perm (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    (σ : Equiv.Perm (Fin n)) (j : ℕ) :
    sumInterProb P (A ∘ σ) j = sumInterProb P A j := by
  rw [sumInterProb_def, sumInterProb_def]
  refine Finset.sum_bij (fun t _ ↦ t.image σ) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_powersetCard] at ht ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ σ.injective, ht.2]⟩
  · intro t₁ _ t₂ _ h
    exact Finset.image_injective σ.injective h
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    refine ⟨s.image σ.symm, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ σ.symm.injective, hs.2]
    · ext a
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
        simpa using hc
      · intro ha
        exact ⟨σ.symm a, ⟨a, ha, rfl⟩, by simp⟩
  · intro t _
    congr 1
    ext ω
    simp only [Set.mem_iInter, Finset.mem_image, Function.comp_apply]
    exact ⟨fun h b ⟨a, ha, hab⟩ ↦ hab ▸ h a ha, fun h a ha ↦ h (σ a) ⟨a, ha, rfl⟩⟩

/-- The truncated inclusion-exclusion alternating sum
$\sum_{j=r}^k (-1)^{r+j} \binom{j-1}{r-1} S_j$. -/
noncomputable def bonferroniPartialSum (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    (r k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc r k,
    (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) * sumInterProb P A j

/-- Definitional equation for `bonferroniPartialSum`. -/
theorem bonferroniPartialSum_def (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω) (r k : ℕ) :
    bonferroniPartialSum P A r k =
      ∑ j ∈ Finset.Icc r k,
        (-1 : ℝ) ^ (r + j) * ((j - 1).choose (r - 1) : ℝ) * sumInterProb P A j :=
  rfl

end BonferroniSums

section TailTuplesAndMax

/-- Given a nonempty $R \subseteq \mathrm{Fin}\,n$ (representing $r_1 < \cdots < r_{k+1-i}$) and
$i : \mathbb{N}$, `tailTuples R i` is the finset of $i$-element subsets
$T \subseteq \mathrm{Fin}\,n$ all of whose elements strictly exceed every element of $R$
(equivalently $\max R < t$ for every $t \in T$ when $R$ is nonempty), representing
$T(r_1, \ldots, r_{k+1-i})$. -/
def tailTuples {n : ℕ} (R : Finset (Fin n)) (i : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.filter fun t : Fin n ↦ ∀ r ∈ R, r < t).powersetCard i

/-- Definitional equation for `tailTuples`. -/
theorem tailTuples_def {n : ℕ} (R : Finset (Fin n)) (i : ℕ) :
    tailTuples R i = (Finset.univ.filter fun t : Fin n ↦ ∀ r ∈ R, r < t).powersetCard i :=
  rfl

/-- Membership characterization for `tailTuples R i`. -/
@[simp]
theorem mem_tailTuples_iff {n : ℕ} {R T : Finset (Fin n)} {i : ℕ} :
    T ∈ tailTuples R i ↔ (∀ t ∈ T, ∀ r ∈ R, r < t) ∧ T.card = i := by
  simp [tailTuples_def, Finset.mem_powersetCard, Finset.subset_iff]

/-- Every member of `tailTuples R i` is disjoint from `R`. -/
theorem disjoint_of_mem_tailTuples {n : ℕ} {R T : Finset (Fin n)} {i : ℕ}
    (hT : T ∈ tailTuples R i) : Disjoint R T := by
  rw [Finset.disjoint_left]
  intro r hr hrt
  exact lt_irrefl r ((mem_tailTuples_iff.mp hT).1 r hrt r hr)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The maximum probability $\max_{T \in T(R)} P\bigl(\bigcap_{a \in R \cup T} A_a\bigr)$
for a fixed prefix $R \subseteq \mathrm{Fin}\,n$, returning $0$ when $T(R)$ is empty. -/
noncomputable def tailMaxInterProb (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    (R : Finset (Fin n)) (i : ℕ) : ℝ :=
  if h : (tailTuples R i).Nonempty then
    (tailTuples R i).sup' h fun T ↦ P.real (⋂ a ∈ R ∪ T, A a)
  else 0

/-- Definitional equation for `tailMaxInterProb`. -/
theorem tailMaxInterProb_def (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    (R : Finset (Fin n)) (i : ℕ) :
    tailMaxInterProb P A R i =
      if h : (tailTuples R i).Nonempty then
        (tailTuples R i).sup' h fun T ↦ P.real (⋂ a ∈ R ∪ T, A a)
      else 0 :=
  rfl

/-- `tailMaxInterProb` is always nonnegative. -/
theorem tailMaxInterProb_nonneg (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    (R : Finset (Fin n)) (i : ℕ) : 0 ≤ tailMaxInterProb P A R i := by
  rw [tailMaxInterProb_def]
  split_ifs with h
  · obtain ⟨T, hT⟩ := h
    exact le_trans measureReal_nonneg (Finset.le_sup' (fun T ↦ P.real (⋂ a ∈ R ∪ T, A a)) hT)
  · exact le_rfl

/-- `tailMaxInterProb` vanishes when `tailTuples R i` is empty. -/
theorem tailMaxInterProb_of_not_nonempty (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    {R : Finset (Fin n)} {i : ℕ} (h : ¬ (tailTuples R i).Nonempty) :
    tailMaxInterProb P A R i = 0 := by
  rw [tailMaxInterProb_def, dite_eq_right_iff]
  exact fun hne ↦ absurd hne h

/-- For every $T \in T(R)$,
$P(\bigcap_{a \in R \cup T} A_a) \le \mathrm{tailMaxInterProb}\,P\,A\,R\,i$. -/
theorem measureReal_iInter_le_tailMaxInterProb (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    {R T : Finset (Fin n)} {i : ℕ} (hT : T ∈ tailTuples R i) :
    P.real (⋂ a ∈ R ∪ T, A a) ≤ tailMaxInterProb P A R i := by
  rw [tailMaxInterProb_def]
  split_ifs with hne
  · exact Finset.le_sup' (fun T ↦ P.real (⋂ a ∈ R ∪ T, A a)) hT
  · exact absurd ⟨T, hT⟩ hne

/-- The sum $\sum_{|R| = k + 1 - i} \max_{T \in T(R)} P(\bigcap_{a \in R \cup T} A_a)$ appearing in
the refined intersection-level Bonferroni bounds. -/
noncomputable def tailMaxInterSum (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    (k i : ℕ) : ℝ :=
  ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1 - i),
    tailMaxInterProb P A R i

/-- Definitional equation for `tailMaxInterSum`. -/
theorem tailMaxInterSum_def (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω) (k i : ℕ) :
    tailMaxInterSum P A k i =
      ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1 - i),
        tailMaxInterProb P A R i :=
  rfl

/-- `tailMaxInterSum` is always nonnegative. -/
theorem tailMaxInterSum_nonneg (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω) (k i : ℕ) :
    0 ≤ tailMaxInterSum P A k i :=
  Finset.sum_nonneg fun _ _ ↦ tailMaxInterProb_nonneg P A _ i

end TailTuplesAndMax

section OrderStatAndPermBound

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Given a subset $R \subseteq \mathrm{Fin}\,n$ and rank $s \in \mathrm{Fin}\,(n - |R|)$
(indexed from $0$, so $s$ corresponds to the $(s+1)$-th largest value),
`kthLargestTailInterProb P A R s` is $W_{s+1}(R)$, the $(s+1)$-th largest of the $|R^c|$ values
$P((\bigcap_{r \in R} A_r) \cap A_j)$ for $j \notin R$, defined via `Fintype.orderStatistic` on
the negated values over the subtype `{j : Fin n // j ∉ R}`. -/
noncomputable def kthLargestTailInterProb (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    (R : Finset (Fin n)) (s : Fin (Fintype.card {j : Fin n // j ∉ R})) : ℝ :=
  -Fintype.orderStatistic s (fun j : {j : Fin n // j ∉ R} ↦ -P.real ((⋂ r ∈ R, A r) ∩ A j.1))

/-- Definitional equation for `kthLargestTailInterProb`. -/
theorem kthLargestTailInterProb_def (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    (R : Finset (Fin n)) (s : Fin (Fintype.card {j : Fin n // j ∉ R})) :
    kthLargestTailInterProb P A R s =
      -Fintype.orderStatistic s (fun j : {j : Fin n // j ∉ R} ↦ -P.real ((⋂ r ∈ R, A r) ∩ A j.1)) :=
  rfl

/-- `kthLargestTailInterProb` is always nonnegative. -/
theorem kthLargestTailInterProb_nonneg (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    (R : Finset (Fin n)) (s : Fin (Fintype.card {j : Fin n // j ∉ R})) :
    0 ≤ kthLargestTailInterProb P A R s := by
  rw [kthLargestTailInterProb_def, neg_nonneg]
  exact Fintype.orderStatistic_le_of_forall_le s fun _ ↦ neg_nonpos.mpr measureReal_nonneg

/-- `kthLargestTailInterProb` is antitone in the rank index `s` ($W_1 \ge W_2 \ge \cdots$). -/
theorem kthLargestTailInterProb_antitone (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω)
    (R : Finset (Fin n)) : Antitone (kthLargestTailInterProb P A R) := by
  intro s₁ s₂ hle
  simp only [kthLargestTailInterProb_def, neg_le_neg_iff]
  exact Fintype.orderStatistic_mono _ hle

/-- The random-permutation weighted Bonferroni remainder term for $P(X \ge 1)$:
$\sum_{|R|=k} \sum_{s=1}^{n-k} W_s(R) \frac{k}{(k+s)(k+s-1)}$, indexed with $0 \le s_0 < |R^c|$
where $s = s_0 + 1$. -/
noncomputable def avgPermTailBound (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω) (k : ℕ) : ℝ :=
  ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    ∑ s : Fin (Fintype.card {j : Fin n // j ∉ R}),
      kthLargestTailInterProb P A R s *
        ((k : ℝ) / (((k : ℝ) + ((s : ℕ) + 1)) * ((k : ℝ) + (s : ℕ))))

/-- Definitional equation for `avgPermTailBound`. -/
theorem avgPermTailBound_def (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω) (k : ℕ) :
    avgPermTailBound P A k =
      ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ s : Fin (Fintype.card {j : Fin n // j ∉ R}),
          kthLargestTailInterProb P A R s *
            ((k : ℝ) / (((k : ℝ) + ((s : ℕ) + 1)) * ((k : ℝ) + (s : ℕ)))) :=
  rfl

/-- `avgPermTailBound` is always nonnegative. -/
theorem avgPermTailBound_nonneg (P : Measure Ω) {n : ℕ} (A : Fin n → Set Ω) (k : ℕ) :
    0 ≤ avgPermTailBound P A k := by
  refine Finset.sum_nonneg fun R _ ↦ Finset.sum_nonneg fun s _ ↦ mul_nonneg ?_ ?_
  · exact kthLargestTailInterProb_nonneg P A R s
  · positivity

end OrderStatAndPermBound

end Papers.arxiv_2505_12243
