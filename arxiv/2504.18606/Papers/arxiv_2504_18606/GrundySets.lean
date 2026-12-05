module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Hikaru Manabe,
   Unchon Lee, "A Variant of Game of Sliding Coins", arXiv:2504.18606 (v1),
   https://arxiv.org/abs/2504.18606v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Candidate Grundy Level Sets and Closed-Form Formula for Sliding Coins

This module formalizes the three families of two-coin position sets $G_{n,1}$, $G_{n,2}$, and
$G_{n,3}$ introduced by Miyadera, Manabe, and Lee (`arXiv:2504.18606v1`, Section 3) for the
single-strap game of two sliding coins with pushing, proves their modulo-6 residue decompositions
and boundary witnesses, and establishes a computable closed-form candidate Grundy function
partitioning the ordered board $\{(x, y) \in \mathbb{N} \times \mathbb{N} : x < y\}$ into pairwise
disjoint level sets $G_n = G_{n,1} \cup G_{n,2} \cup G_{n,3}$ ($n \ge 1$).

## Main declarations

- `Papers.arxiv_2504_18606.slidingCoinGrundySet1`,
  `Papers.arxiv_2504_18606.slidingCoinGrundySet2`,
  `Papers.arxiv_2504_18606.slidingCoinGrundySet3`,
  `Papers.arxiv_2504_18606.slidingCoinGrundySet`: the three component families
  $G_{n,1}$, $G_{n,2}$, $G_{n,3}$ and their union $G_n = G_{n,1} \cup G_{n,2} \cup G_{n,3}$.
- `Papers.arxiv_2504_18606.pos_of_mem_slidingCoinGrundySet`,
  `Papers.arxiv_2504_18606.fst_lt_snd_of_mem_slidingCoinGrundySet`:
  every position in $G_n$ has $0 < n$ and strictly ordered coin coordinates $p.1 < p.2$.
- `Papers.arxiv_2504_18606.slidingCoinGrundySet1_six_mul_add_two` through
  `Papers.arxiv_2504_18606.slidingCoinGrundySet3_six_mul_add_four`: all 18 modulo-6 residue-class
  decompositions of $G_{n,1}$, $G_{n,2}$, and $G_{n,3}$ (with sharp bound
  $(6 : \mathbb{Z}) \cdot t \le 6m - 1$ in the $a = 4t + 1$ branch of $G_{6m+2,2}$ and boundary
  witness `Papers.arxiv_2504_18606.erratum_lemma1_i_set2_counterexample`).
- `Papers.arxiv_2504_18606.mem_slidingCoinGrundySet3_six_mul`,
  `Papers.arxiv_2504_18606.mem_slidingCoinGrundySet3_six_mul_add_one`,
  `Papers.arxiv_2504_18606.mem_slidingCoinGrundySet3_six_mul_add_three`,
  `Papers.arxiv_2504_18606.mem_slidingCoinGrundySet3_six_mul_add_four`: adjacent-pair witnesses in
  $G_{n,3}$ when $n \not\equiv 2 \pmod{3}$.
- `Papers.arxiv_2504_18606.slidingCoinGrundyValue`,
  `Papers.arxiv_2504_18606.slidingCoinGrundyValue_eq_iff_mem`,
  `Papers.arxiv_2504_18606.slidingCoinGrundySet_pairwise_disjoint`,
  `Papers.arxiv_2504_18606.iUnion_slidingCoinGrundySet`:
  computable closed-form formula for the unique index $n$ with $p \in G_n$, pairwise disjointness
  of $(G_n)_{n \in \mathbb{N}}$, and coverage of
  $\{p : \mathbb{N} \times \mathbb{N} \mid p.1 < p.2\}$.

## Source correspondence

- `variantofslide.tex` (`arXiv:2504.18606v1`):
  - `\label{defofgrundy}` (Definition 3.1): `Papers.arxiv_2504_18606.slidingCoinGrundySet1`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet2`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet3`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet`.
  - `\label{lemma1}`, `\label{lemma1i}`, `\label{lemma1ii}` (Lemma 1(i)–(vi)):
    `Papers.arxiv_2504_18606.slidingCoinGrundySet1_six_mul_add_two`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet2_six_mul_add_two`,
    `Papers.arxiv_2504_18606.erratum_lemma1_i_set2_counterexample`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet3_six_mul_add_two`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet1_six_mul_add_five`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet2_six_mul_add_five`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet3_six_mul_add_five`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet1_six_mul`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet2_six_mul`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet3_six_mul`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet1_six_mul_add_one`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet2_six_mul_add_one`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet3_six_mul_add_one`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet1_six_mul_add_three`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet2_six_mul_add_three`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet3_six_mul_add_three`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet1_six_mul_add_four`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet2_six_mul_add_four`,
    `Papers.arxiv_2504_18606.slidingCoinGrundySet3_six_mul_add_four`.
  - `\label{lemmaforg3set}` (Lemma 2(i)–(iv)):
    `Papers.arxiv_2504_18606.mem_slidingCoinGrundySet3_six_mul` (making the paper's standing
    assumption $n = 6m \in \mathbb{N} = \{1, 2, \dots\}$ explicit as `1 ≤ m`),
    `Papers.arxiv_2504_18606.mem_slidingCoinGrundySet3_six_mul_add_one`,
    `Papers.arxiv_2504_18606.mem_slidingCoinGrundySet3_six_mul_add_three`,
    `Papers.arxiv_2504_18606.mem_slidingCoinGrundySet3_six_mul_add_four`.
-/

@[expose] public section

namespace Papers.arxiv_2504_18606

/-! ### 1. Candidate Grundy level sets $G_{n,1}$, $G_{n,2}$, $G_{n,3}$, and $G_n$ -/

/-- First component set $G_{n,1}$ of two-coin positions for Grundy value $n$: empty unless
$n \equiv 2 \pmod{3}$, in which case it consists of all pairs
$(a + 2(n - 2)/3,\; a + 4(n - 2)/3 + 2)$ for $a \in \mathbb{N}$. -/
def slidingCoinGrundySet1 (n : ℕ) : Set (ℕ × ℕ) :=
  if n % 3 = 2 then
    {p | ∃ a : ℕ, p = (a + 2 * (n - 2) / 3, a + 4 * (n - 2) / 3 + 2)}
  else
    ∅

/-- Definitional unfolding of `Papers.arxiv_2504_18606.slidingCoinGrundySet1`. -/
lemma slidingCoinGrundySet1_def (n : ℕ) :
    slidingCoinGrundySet1 n =
      if n % 3 = 2 then
        {p | ∃ a : ℕ, p = (a + 2 * (n - 2) / 3, a + 4 * (n - 2) / 3 + 2)}
      else
        ∅ := rfl

/-- Membership characterization for `Papers.arxiv_2504_18606.slidingCoinGrundySet1`. -/
@[simp, grind =]
theorem mem_slidingCoinGrundySet1_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ slidingCoinGrundySet1 n ↔
      n % 3 = 2 ∧ ∃ a : ℕ, p = (a + 2 * (n - 2) / 3, a + 4 * (n - 2) / 3 + 2) := by
  rw [slidingCoinGrundySet1_def]
  split_ifs with h
  · exact ⟨fun hp ↦ ⟨h, hp⟩, And.right⟩
  · simp only [Set.mem_empty_iff_false, false_iff, not_and]
    exact fun h' ↦ absurd h' h

/-- At $n = 0$, `Papers.arxiv_2504_18606.slidingCoinGrundySet1` is empty. -/
@[simp]
theorem slidingCoinGrundySet1_zero : slidingCoinGrundySet1 0 = ∅ := rfl

/-- Whenever $n \not\equiv 2 \pmod{3}$, `Papers.arxiv_2504_18606.slidingCoinGrundySet1 n` is
empty. -/
theorem slidingCoinGrundySet1_of_mod_ne_two {n : ℕ} (hn : n % 3 ≠ 2) :
    slidingCoinGrundySet1 n = ∅ := by
  rw [slidingCoinGrundySet1_def]
  split_ifs with h
  · exact absurd h hn
  · rfl

/-- Second component set $G_{n,2}$ of two-coin positions for Grundy value $n$, consisting of all
pairs $(a, n + \lfloor (a + 1) / 2 \rfloor)$ with $a + \lfloor (a + 1) / 2 \rfloor + 1 \le n$ and
$\lfloor a / 2 \rfloor \equiv n \pmod{2}$. -/
def slidingCoinGrundySet2 (n : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ a : ℕ, a + (a + 1) / 2 + 1 ≤ n ∧ (a / 2) % 2 = n % 2 ∧ p = (a, n + (a + 1) / 2)}

/-- Definitional unfolding of `Papers.arxiv_2504_18606.slidingCoinGrundySet2`. -/
lemma slidingCoinGrundySet2_def (n : ℕ) :
    slidingCoinGrundySet2 n =
      {p | ∃ a : ℕ,
        a + (a + 1) / 2 + 1 ≤ n ∧ (a / 2) % 2 = n % 2 ∧ p = (a, n + (a + 1) / 2)} := rfl

/-- Membership characterization for `Papers.arxiv_2504_18606.slidingCoinGrundySet2`. -/
@[simp, grind =]
theorem mem_slidingCoinGrundySet2_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ slidingCoinGrundySet2 n ↔
      ∃ a : ℕ, a + (a + 1) / 2 + 1 ≤ n ∧ (a / 2) % 2 = n % 2 ∧ p = (a, n + (a + 1) / 2) :=
  Iff.rfl

/-- At $n = 0$, `Papers.arxiv_2504_18606.slidingCoinGrundySet2` is empty. -/
@[simp]
theorem slidingCoinGrundySet2_zero : slidingCoinGrundySet2 0 = ∅ := by
  ext p
  simp only [mem_slidingCoinGrundySet2_iff, Set.mem_empty_iff_false]
  exact ⟨fun h ↦ by rcases h with ⟨a, ha, -, -⟩; omega, False.elim⟩

/-- Third component set $G_{n,3}$ of two-coin positions for Grundy value $n$, consisting of all
pairs $(a, n - \lfloor (a + 1) / 2 \rfloor)$ with $a + \lfloor (a + 1) / 2 \rfloor + 1 \le n$ and
$\lfloor a / 2 \rfloor \equiv n + 1 \pmod{2}$. -/
def slidingCoinGrundySet3 (n : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ a : ℕ, a + (a + 1) / 2 + 1 ≤ n ∧ (a / 2) % 2 = (n + 1) % 2 ∧ p = (a, n - (a + 1) / 2)}

/-- Definitional unfolding of `Papers.arxiv_2504_18606.slidingCoinGrundySet3`. -/
lemma slidingCoinGrundySet3_def (n : ℕ) :
    slidingCoinGrundySet3 n =
      {p | ∃ a : ℕ,
        a + (a + 1) / 2 + 1 ≤ n ∧ (a / 2) % 2 = (n + 1) % 2 ∧ p = (a, n - (a + 1) / 2)} := rfl

/-- Membership characterization for `Papers.arxiv_2504_18606.slidingCoinGrundySet3`. -/
@[simp, grind =]
theorem mem_slidingCoinGrundySet3_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ slidingCoinGrundySet3 n ↔
      ∃ a : ℕ,
        a + (a + 1) / 2 + 1 ≤ n ∧ (a / 2) % 2 = (n + 1) % 2 ∧ p = (a, n - (a + 1) / 2) :=
  Iff.rfl

/-- At $n = 0$, `Papers.arxiv_2504_18606.slidingCoinGrundySet3` is empty. -/
@[simp]
theorem slidingCoinGrundySet3_zero : slidingCoinGrundySet3 0 = ∅ := by
  ext p
  simp only [mem_slidingCoinGrundySet3_iff, Set.mem_empty_iff_false]
  exact ⟨fun h ↦ by rcases h with ⟨a, ha, -, -⟩; omega, False.elim⟩

/-- Combined level set $G_n = G_{n,1} \cup G_{n,2} \cup G_{n,3}$ of two-coin positions with
Grundy value $n$. -/
def slidingCoinGrundySet (n : ℕ) : Set (ℕ × ℕ) :=
  slidingCoinGrundySet1 n ∪ slidingCoinGrundySet2 n ∪ slidingCoinGrundySet3 n

/-- Definitional unfolding of `Papers.arxiv_2504_18606.slidingCoinGrundySet`. -/
lemma slidingCoinGrundySet_def (n : ℕ) :
    slidingCoinGrundySet n =
      slidingCoinGrundySet1 n ∪ slidingCoinGrundySet2 n ∪ slidingCoinGrundySet3 n := rfl

/-- Membership characterization for `Papers.arxiv_2504_18606.slidingCoinGrundySet`. -/
@[simp, grind =]
theorem mem_slidingCoinGrundySet_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ slidingCoinGrundySet n ↔
      p ∈ slidingCoinGrundySet1 n ∨
        p ∈ slidingCoinGrundySet2 n ∨
        p ∈ slidingCoinGrundySet3 n := by
  rw [slidingCoinGrundySet_def, Set.mem_union, Set.mem_union, or_assoc]

/-- At $n = 0$, `Papers.arxiv_2504_18606.slidingCoinGrundySet` is empty. -/
@[simp]
theorem slidingCoinGrundySet_zero : slidingCoinGrundySet 0 = ∅ := by
  simp only [slidingCoinGrundySet_def, slidingCoinGrundySet1_zero, slidingCoinGrundySet2_zero,
    slidingCoinGrundySet3_zero, Set.union_self]

/-- Every level set containing at least one position has positive index $0 < n$. -/
theorem pos_of_mem_slidingCoinGrundySet {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ slidingCoinGrundySet n) :
    0 < n := by
  rw [mem_slidingCoinGrundySet_iff] at hp
  rcases hp with h1 | h2 | h3
  · rw [mem_slidingCoinGrundySet1_iff] at h1
    omega
  · rw [mem_slidingCoinGrundySet2_iff] at h2
    rcases h2 with ⟨a, ha, -, -⟩
    omega
  · rw [mem_slidingCoinGrundySet3_iff] at h3
    rcases h3 with ⟨a, ha, -, -⟩
    omega

/-- Every pair $p \in G_n$ satisfies $p.1 < p.2$ (the left coin sits strictly to the left of the
right coin). -/
theorem fst_lt_snd_of_mem_slidingCoinGrundySet {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ slidingCoinGrundySet n) : p.1 < p.2 := by
  rw [mem_slidingCoinGrundySet_iff] at hp
  rcases hp with h1 | h2 | h3
  · rw [mem_slidingCoinGrundySet1_iff] at h1
    rcases h1 with ⟨hn, a, rfl⟩
    omega
  · rw [mem_slidingCoinGrundySet2_iff] at h2
    rcases h2 with ⟨a, ha, -, rfl⟩
    omega
  · rw [mem_slidingCoinGrundySet3_iff] at h3
    rcases h3 with ⟨a, ha, -, rfl⟩
    omega

/-! ### 2. Modulo-6 residue decompositions and counterexample witness -/

private lemma decomp_of_half_even {n r : ℕ} {b₀ b₁ : ℤ} {f y₀ y₁ : ℕ → ℕ} (hr : r = 0)
    (h₀ : ∀ t : ℕ, (6 * t + 1 ≤ n ↔ (6 : ℤ) * t ≤ b₀) ∧
      ((6 : ℤ) * t ≤ b₀ → f (4 * t) = y₀ t))
    (h₁ : ∀ t : ℕ, (6 * t + 3 ≤ n ↔ (6 : ℤ) * t ≤ b₁) ∧
      ((6 : ℤ) * t ≤ b₁ → f (4 * t + 1) = y₁ t)) :
    {p : ℕ × ℕ | ∃ a : ℕ, a + (a + 1) / 2 + 1 ≤ n ∧ (a / 2) % 2 = r ∧ p = (a, f a)} =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ b₀ ∧ p = (4 * t, y₀ t)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ b₁ ∧ p = (4 * t + 1, y₁ t)} := by
  subst hr
  ext p
  simp only [Set.mem_ofPred, Set.mem_union]
  constructor
  · rintro ⟨a, hle, hpar, rfl⟩
    obtain ⟨t, rfl | rfl⟩ : ∃ t : ℕ, a = 4 * t ∨ a = 4 * t + 1 := ⟨a / 4, by omega⟩
    · left
      have ht : (6 : ℤ) * t ≤ b₀ := (h₀ t).1.mp (by omega)
      exact ⟨t, ht, by rw [(h₀ t).2 ht]⟩
    · right
      have ht : (6 : ℤ) * t ≤ b₁ := (h₁ t).1.mp (by omega)
      exact ⟨t, ht, by rw [(h₁ t).2 ht]⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · have hle : 6 * t + 1 ≤ n := (h₀ t).1.mpr ht
      exact ⟨4 * t, by omega, by omega, by rw [(h₀ t).2 ht]⟩
    · have hle : 6 * t + 3 ≤ n := (h₁ t).1.mpr ht
      exact ⟨4 * t + 1, by omega, by omega, by rw [(h₁ t).2 ht]⟩

private lemma decomp_of_half_odd {n r : ℕ} {b₀ b₁ : ℤ} {f y₀ y₁ : ℕ → ℕ} (hr : r = 1)
    (h₀ : ∀ t : ℕ, (6 * t + 4 ≤ n ↔ (6 : ℤ) * t ≤ b₀) ∧
      ((6 : ℤ) * t ≤ b₀ → f (4 * t + 2) = y₀ t))
    (h₁ : ∀ t : ℕ, (6 * t + 6 ≤ n ↔ (6 : ℤ) * t ≤ b₁) ∧
      ((6 : ℤ) * t ≤ b₁ → f (4 * t + 3) = y₁ t)) :
    {p : ℕ × ℕ | ∃ a : ℕ, a + (a + 1) / 2 + 1 ≤ n ∧ (a / 2) % 2 = r ∧ p = (a, f a)} =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ b₀ ∧ p = (4 * t + 2, y₀ t)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ b₁ ∧ p = (4 * t + 3, y₁ t)} := by
  subst hr
  ext p
  simp only [Set.mem_ofPred, Set.mem_union]
  constructor
  · rintro ⟨a, hle, hpar, rfl⟩
    obtain ⟨t, rfl | rfl⟩ : ∃ t : ℕ, a = 4 * t + 2 ∨ a = 4 * t + 3 := ⟨a / 4, by omega⟩
    · left
      have ht : (6 : ℤ) * t ≤ b₀ := (h₀ t).1.mp (by omega)
      exact ⟨t, ht, by rw [(h₀ t).2 ht]⟩
    · right
      have ht : (6 : ℤ) * t ≤ b₁ := (h₁ t).1.mp (by omega)
      exact ⟨t, ht, by rw [(h₁ t).2 ht]⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · have hle : 6 * t + 4 ≤ n := (h₀ t).1.mpr ht
      exact ⟨4 * t + 2, by omega, by omega, by rw [(h₀ t).2 ht]⟩
    · have hle : 6 * t + 6 ≤ n := (h₁ t).1.mpr ht
      exact ⟨4 * t + 3, by omega, by omega, by rw [(h₁ t).2 ht]⟩

/-- Explicit parameterization of $G_{6m+2,1}$: pairs $(a + 4m, a + 8m + 2)$ for
$a \in \mathbb{N}$. -/
theorem slidingCoinGrundySet1_six_mul_add_two (m : ℕ) :
    slidingCoinGrundySet1 (6 * m + 2) = {p | ∃ a : ℕ, p = (a + 4 * m, a + 8 * m + 2)} := by
  ext p
  rw [mem_slidingCoinGrundySet1_iff, Set.mem_ofPred]
  exact ⟨fun h ↦ by rcases h with ⟨-, a, hp⟩; exact ⟨a, hp.trans (by rw [Prod.mk.injEq]; omega)⟩,
    fun ⟨a, hp⟩ ↦ ⟨by omega, a, hp.trans (by rw [Prod.mk.injEq]; omega)⟩⟩

/-- Repaired decomposition of $G_{6m+2,2}$ into the residue branches $a = 4t$
($(6 : \mathbb{Z}) \cdot t \le 6m + 4$) and $a = 4t + 1$
($(6 : \mathbb{Z}) \cdot t \le 6m - 1$). -/
theorem slidingCoinGrundySet2_six_mul_add_two (m : ℕ) :
    slidingCoinGrundySet2 (6 * m + 2) =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m + 4 ∧ p = (4 * t, 6 * m + 2 * t + 2)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 1 ∧ p = (4 * t + 1, 6 * m + 2 * t + 3)} :=
  decomp_of_half_even (by omega) (fun t ↦ by omega) (fun t ↦ by omega)

/-- Counterexample to the literal bound $(6 : \mathbb{Z}) \cdot t \le 6m + 2$ in the $a = 4t + 1$
branch of $G_{6m+2,2}$: for every $m \in \mathbb{N}$, $n = 6m + 2$ is positive and $t = m$ satisfies
$(6 : \mathbb{Z}) \cdot m \le 6m + 2$, yet $(4m + 1, 6m + 2m + 3)$ does not belong to $G_{6m+2,2}$
(and instead belongs to $G_{6m+2,1}$, e.g. $(1, 3) \notin G_{2,2}$ while $(1, 3) \in G_{2,1}$ at
$m = 0$). -/
theorem erratum_lemma1_i_set2_counterexample (m : ℕ) :
    0 < 6 * m + 2 ∧
      (6 : ℤ) * m ≤ 6 * m + 2 ∧
      (4 * m + 1, 6 * m + 2 * m + 3) ∉ slidingCoinGrundySet2 (6 * m + 2) ∧
      (4 * m + 1, 6 * m + 2 * m + 3) ∈ slidingCoinGrundySet1 (6 * m + 2) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [mem_slidingCoinGrundySet2_iff]
    rintro ⟨a, ha, -, heq⟩
    have hfst : a = 4 * m + 1 := (Prod.mk.inj heq).1.symm
    omega
  · rw [mem_slidingCoinGrundySet1_iff]
    exact ⟨by omega, 1, by rw [Prod.mk.injEq]; omega⟩

/-- Decomposition of $G_{6m+2,3}$ into the residue branches $a = 4t + 2$ and $a = 4t + 3$. -/
theorem slidingCoinGrundySet3_six_mul_add_two (m : ℕ) :
    slidingCoinGrundySet3 (6 * m + 2) =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 1 ∧ p = (4 * t + 2, 6 * m - 2 * t + 1)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 3 ∧ p = (4 * t + 3, 6 * m - 2 * t)} :=
  decomp_of_half_odd (by omega) (fun t ↦ by omega) (fun t ↦ by omega)

/-- Explicit parameterization of $G_{6m+5,1}$: pairs $(a + 4m + 2, a + 8m + 6)$ for
$a \in \mathbb{N}$. -/
theorem slidingCoinGrundySet1_six_mul_add_five (m : ℕ) :
    slidingCoinGrundySet1 (6 * m + 5) = {p | ∃ a : ℕ, p = (a + 4 * m + 2, a + 8 * m + 6)} := by
  ext p
  rw [mem_slidingCoinGrundySet1_iff, Set.mem_ofPred]
  exact ⟨fun h ↦ by rcases h with ⟨-, a, hp⟩; exact ⟨a, hp.trans (by rw [Prod.mk.injEq]; omega)⟩,
    fun ⟨a, hp⟩ ↦ ⟨by omega, a, hp.trans (by rw [Prod.mk.injEq]; omega)⟩⟩

/-- Decomposition of $G_{6m+5,2}$ into the residue branches $a = 4t + 2$ and $a = 4t + 3$. -/
theorem slidingCoinGrundySet2_six_mul_add_five (m : ℕ) :
    slidingCoinGrundySet2 (6 * m + 5) =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m + 1 ∧ p = (4 * t + 2, 6 * m + 2 * t + 6)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 1 ∧ p = (4 * t + 3, 6 * m + 2 * t + 7)} :=
  decomp_of_half_odd (by omega) (fun t ↦ by omega) (fun t ↦ by omega)

/-- Decomposition of $G_{6m+5,3}$ into the residue branches $a = 4t$ and $a = 4t + 1$. -/
theorem slidingCoinGrundySet3_six_mul_add_five (m : ℕ) :
    slidingCoinGrundySet3 (6 * m + 5) =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m + 4 ∧ p = (4 * t, 6 * m - 2 * t + 5)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m + 2 ∧ p = (4 * t + 1, 6 * m - 2 * t + 4)} :=
  decomp_of_half_even (by omega) (fun t ↦ by omega) (fun t ↦ by omega)

/-- For $n = 6m$, the first component set $G_{6m,1}$ is empty. -/
theorem slidingCoinGrundySet1_six_mul (m : ℕ) :
    slidingCoinGrundySet1 (6 * m) = ∅ :=
  slidingCoinGrundySet1_of_mod_ne_two (by omega)

/-- Decomposition of $G_{6m,2}$ into the residue branches $a = 4t$ and $a = 4t + 1$. -/
theorem slidingCoinGrundySet2_six_mul (m : ℕ) :
    slidingCoinGrundySet2 (6 * m) =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 1 ∧ p = (4 * t, 6 * m + 2 * t)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 3 ∧ p = (4 * t + 1, 6 * m + 2 * t + 1)} :=
  decomp_of_half_even (by omega) (fun t ↦ by omega) (fun t ↦ by omega)

/-- Decomposition of $G_{6m,3}$ into the residue branches $a = 4t + 2$ and $a = 4t + 3$. -/
theorem slidingCoinGrundySet3_six_mul (m : ℕ) :
    slidingCoinGrundySet3 (6 * m) =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 4 ∧ p = (4 * t + 2, 6 * m - 2 * t - 1)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 6 ∧ p = (4 * t + 3, 6 * m - 2 * t - 2)} :=
  decomp_of_half_odd (by omega) (fun t ↦ by omega) (fun t ↦ by omega)

/-- For $n = 6m + 1$, the first component set $G_{6m+1,1}$ is empty. -/
theorem slidingCoinGrundySet1_six_mul_add_one (m : ℕ) :
    slidingCoinGrundySet1 (6 * m + 1) = ∅ :=
  slidingCoinGrundySet1_of_mod_ne_two (by omega)

/-- Decomposition of $G_{6m+1,2}$ into the residue branches $a = 4t + 2$ and $a = 4t + 3$. -/
theorem slidingCoinGrundySet2_six_mul_add_one (m : ℕ) :
    slidingCoinGrundySet2 (6 * m + 1) =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 3 ∧ p = (4 * t + 2, 6 * m + 2 * t + 2)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 5 ∧ p = (4 * t + 3, 6 * m + 2 * t + 3)} :=
  decomp_of_half_odd (by omega) (fun t ↦ by omega) (fun t ↦ by omega)

/-- Decomposition of $G_{6m+1,3}$ into the residue branches $a = 4t$ and $a = 4t + 1$. -/
theorem slidingCoinGrundySet3_six_mul_add_one (m : ℕ) :
    slidingCoinGrundySet3 (6 * m + 1) =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m ∧ p = (4 * t, 6 * m - 2 * t + 1)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 2 ∧ p = (4 * t + 1, 6 * m - 2 * t)} :=
  decomp_of_half_even (by omega) (fun t ↦ by omega) (fun t ↦ by omega)

/-- For $n = 6m + 3$, the first component set $G_{6m+3,1}$ is empty. -/
theorem slidingCoinGrundySet1_six_mul_add_three (m : ℕ) :
    slidingCoinGrundySet1 (6 * m + 3) = ∅ :=
  slidingCoinGrundySet1_of_mod_ne_two (by omega)

/-- Decomposition of $G_{6m+3,2}$ into the residue branches $a = 4t + 2$ and $a = 4t + 3$. -/
theorem slidingCoinGrundySet2_six_mul_add_three (m : ℕ) :
    slidingCoinGrundySet2 (6 * m + 3) =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 1 ∧ p = (4 * t + 2, 6 * m + 2 * t + 4)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 3 ∧ p = (4 * t + 3, 6 * m + 2 * t + 5)} :=
  decomp_of_half_odd (by omega) (fun t ↦ by omega) (fun t ↦ by omega)

/-- Decomposition of $G_{6m+3,3}$ into the residue branches $a = 4t$ and $a = 4t + 1$. -/
theorem slidingCoinGrundySet3_six_mul_add_three (m : ℕ) :
    slidingCoinGrundySet3 (6 * m + 3) =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m + 2 ∧ p = (4 * t, 6 * m - 2 * t + 3)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m ∧ p = (4 * t + 1, 6 * m - 2 * t + 2)} :=
  decomp_of_half_even (by omega) (fun t ↦ by omega) (fun t ↦ by omega)

/-- For $n = 6m + 4$, the first component set $G_{6m+4,1}$ is empty. -/
theorem slidingCoinGrundySet1_six_mul_add_four (m : ℕ) :
    slidingCoinGrundySet1 (6 * m + 4) = ∅ :=
  slidingCoinGrundySet1_of_mod_ne_two (by omega)

/-- Decomposition of $G_{6m+4,2}$ into the residue branches $a = 4t$ and $a = 4t + 1$. -/
theorem slidingCoinGrundySet2_six_mul_add_four (m : ℕ) :
    slidingCoinGrundySet2 (6 * m + 4) =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m + 3 ∧ p = (4 * t, 6 * m + 2 * t + 4)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m + 1 ∧ p = (4 * t + 1, 6 * m + 2 * t + 5)} :=
  decomp_of_half_even (by omega) (fun t ↦ by omega) (fun t ↦ by omega)

/-- Decomposition of $G_{6m+4,3}$ into the residue branches $a = 4t + 2$ and $a = 4t + 3$. -/
theorem slidingCoinGrundySet3_six_mul_add_four (m : ℕ) :
    slidingCoinGrundySet3 (6 * m + 4) =
      {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m ∧ p = (4 * t + 2, 6 * m - 2 * t + 3)} ∪
        {p | ∃ t : ℕ, (6 : ℤ) * t ≤ 6 * m - 2 ∧ p = (4 * t + 3, 6 * m - 2 * t + 2)} :=
  decomp_of_half_odd (by omega) (fun t ↦ by omega) (fun t ↦ by omega)

/-! ### 3. Adjacent-pair witnesses in $G_{n,3}$ for $n \not\equiv 2 \pmod{3}$ -/

/-- For every $m \ge 1$, the adjacent pair $(4m - 1, 4m)$ belongs to $G_{6m,3}$. -/
theorem mem_slidingCoinGrundySet3_six_mul {m : ℕ} (hm : 1 ≤ m) :
    (4 * m - 1, 4 * m) ∈ slidingCoinGrundySet3 (6 * m) :=
  ⟨4 * m - 1, by omega, by omega, by rw [Prod.mk.injEq]; omega⟩

/-- For every $m \in \mathbb{N}$, the adjacent pair $(4m, 4m + 1)$ belongs to $G_{6m+1,3}$. -/
theorem mem_slidingCoinGrundySet3_six_mul_add_one (m : ℕ) :
    (4 * m, 4 * m + 1) ∈ slidingCoinGrundySet3 (6 * m + 1) :=
  ⟨4 * m, by omega, by omega, by rw [Prod.mk.injEq]; omega⟩

/-- For every $m \in \mathbb{N}$, the adjacent pair $(4m + 1, 4m + 2)$ belongs to $G_{6m+3,3}$. -/
theorem mem_slidingCoinGrundySet3_six_mul_add_three (m : ℕ) :
    (4 * m + 1, 4 * m + 2) ∈ slidingCoinGrundySet3 (6 * m + 3) :=
  ⟨4 * m + 1, by omega, by omega, by rw [Prod.mk.injEq]; omega⟩

/-- For every $m \in \mathbb{N}$, the adjacent pair $(4m + 2, 4m + 3)$ belongs to $G_{6m+4,3}$. -/
theorem mem_slidingCoinGrundySet3_six_mul_add_four (m : ℕ) :
    (4 * m + 2, 4 * m + 3) ∈ slidingCoinGrundySet3 (6 * m + 4) :=
  ⟨4 * m + 2, by omega, by omega, by rw [Prod.mk.injEq]; omega⟩

/-! ### 4. Computable closed-form Grundy formula and partition properties -/

/-- Computable closed-form formula returning `0` when $p.2 \le p.1$ and returning the unique
positive index $n$ such that $p \in G_n$ when $p.1 < p.2$. -/
def slidingCoinGrundyValue (p : ℕ × ℕ) : ℕ :=
  if p.2 ≤ p.1 then 0
  else if (p.2 - p.1) % 2 = 0 ∧ p.2 ≤ 2 * p.1 + 2 then
    3 * ((p.2 - p.1 - 2) / 2) + 2
  else if p.1 + 2 * ((p.1 + 1) / 2) + 1 ≤ p.2 ∧
      (p.1 / 2) % 2 = (p.2 - (p.1 + 1) / 2) % 2 then
    p.2 - (p.1 + 1) / 2
  else
    p.2 + (p.1 + 1) / 2

/-- Definitional unfolding of `Papers.arxiv_2504_18606.slidingCoinGrundyValue`. -/
lemma slidingCoinGrundyValue_def (p : ℕ × ℕ) :
    slidingCoinGrundyValue p =
      if p.2 ≤ p.1 then 0
      else if (p.2 - p.1) % 2 = 0 ∧ p.2 ≤ 2 * p.1 + 2 then
        3 * ((p.2 - p.1 - 2) / 2) + 2
      else if p.1 + 2 * ((p.1 + 1) / 2) + 1 ≤ p.2 ∧
          (p.1 / 2) % 2 = (p.2 - (p.1 + 1) / 2) % 2 then
        p.2 - (p.1 + 1) / 2
      else
        p.2 + (p.1 + 1) / 2 := rfl

/-- At $(0, 0)$, `Papers.arxiv_2504_18606.slidingCoinGrundyValue` evaluates to `0`. -/
@[simp]
theorem slidingCoinGrundyValue_zero : slidingCoinGrundyValue (0, 0) = 0 := rfl

/-- `Papers.arxiv_2504_18606.slidingCoinGrundyValue p` is positive if and only if $p.1 < p.2$. -/
theorem slidingCoinGrundyValue_pos_iff {p : ℕ × ℕ} :
    0 < slidingCoinGrundyValue p ↔ p.1 < p.2 := by
  rcases p with ⟨x, y⟩
  rw [slidingCoinGrundyValue_def]
  split_ifs <;> omega

/-- For any strictly ordered coin position $p.1 < p.2$ and positive index $0 < n$, the closed-form
formula `Papers.arxiv_2504_18606.slidingCoinGrundyValue p` equals $n$ if and only if
$p \in G_n$. -/
theorem slidingCoinGrundyValue_eq_iff_mem {p : ℕ × ℕ} {n : ℕ} (hp : p.1 < p.2) (hn : 0 < n) :
    slidingCoinGrundyValue p = n ↔ p ∈ slidingCoinGrundySet n := by
  rcases p with ⟨x, y⟩
  dsimp only at hp
  rw [slidingCoinGrundyValue_def, mem_slidingCoinGrundySet_iff, mem_slidingCoinGrundySet1_iff,
    mem_slidingCoinGrundySet2_iff, mem_slidingCoinGrundySet3_iff]
  dsimp only
  constructor
  · split_ifs with hle h1 h2
    · omega
    · rintro rfl
      left
      exact ⟨by omega, x - 2 * ((y - x - 2) / 2), by rw [Prod.mk.injEq]; omega⟩
    · rintro rfl
      right
      left
      exact ⟨x, by omega, h2.2, by rw [Prod.mk.injEq]; omega⟩
    · rintro rfl
      right
      right
      refine ⟨x, by omega, ?_, by rw [Prod.mk.injEq]; omega⟩
      obtain ⟨q, rfl | rfl | rfl | rfl⟩ :
          ∃ q : ℕ, x = 4 * q ∨ x = 4 * q + 1 ∨ x = 4 * q + 2 ∨ x = 4 * q + 3 := ⟨x / 4, by omega⟩
      all_goals
        rcases not_and_or.mp h1 with h1 | h1 <;> rcases not_and_or.mp h2 with h2 | h2 <;> omega
  · rintro (⟨hmod, a, heq⟩ | ⟨a, ha, hpar, heq⟩ | ⟨a, ha, hpar, heq⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      split_ifs <;> omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      split_ifs <;> omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      split_ifs <;> omega

/-- The level sets $(G_n)_{n \in \mathbb{N}}$ are pairwise disjoint. -/
theorem slidingCoinGrundySet_pairwise_disjoint :
    Pairwise fun m n ↦ Disjoint (slidingCoinGrundySet m) (slidingCoinGrundySet n) := by
  intro m n hmn
  rw [Set.disjoint_left]
  intro p hpm hpn
  have hm : 0 < m := pos_of_mem_slidingCoinGrundySet hpm
  have hn : 0 < n := pos_of_mem_slidingCoinGrundySet hpn
  have hp : p.1 < p.2 := fst_lt_snd_of_mem_slidingCoinGrundySet hpm
  have hvm : slidingCoinGrundyValue p = m := (slidingCoinGrundyValue_eq_iff_mem hp hm).mpr hpm
  have hvn : slidingCoinGrundyValue p = n := (slidingCoinGrundyValue_eq_iff_mem hp hn).mpr hpn
  exact hmn (hvm.symm.trans hvn)

/-- The union $\bigcup_{n \in \mathbb{N}} G_n$ equals the entire set of strictly ordered coin
positions $\{p : \mathbb{N} \times \mathbb{N} \mid p.1 < p.2\}$. -/
theorem iUnion_slidingCoinGrundySet :
    (⋃ n : ℕ, slidingCoinGrundySet n) = {p : ℕ × ℕ | p.1 < p.2} := by
  ext p
  rw [Set.mem_iUnion, Set.mem_ofPred]
  constructor
  · rintro ⟨n, hn⟩
    exact fst_lt_snd_of_mem_slidingCoinGrundySet hn
  · intro hp
    exact ⟨slidingCoinGrundyValue p,
      (slidingCoinGrundyValue_eq_iff_mem hp (slidingCoinGrundyValue_pos_iff.mpr hp)).mp rfl⟩

end Papers.arxiv_2504_18606
