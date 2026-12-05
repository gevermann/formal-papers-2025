module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André F. B. Menezes, Andrew C. Parnell,
   Keefe Murphy, "Finite mixture representations of zero-and-$N$-inflated distributions for
   count-compositional data", arXiv:2501.13879 (v2), https://arxiv.org/abs/2501.13879, DOI:
   https://doi.org/10.1016/j.jmva.2025.105492. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Count Supports, Zero-Inflation Subset Families, and Mixture Weights

This module formalizes the count sample spaces $\bm{\Omega}_{d,N}$ and $\bm{\Omega}_{d,N}^0$, the
index-subset families $\mathfrak{K}$, $\mathfrak{S}_j$, and $\mathfrak{R}_{jh}$, and the
Bernoulli-product mixture weights $\eta_d, \eta_0, \eta_N^{(j)}, \eta_{\mathcal{K}}$ together with
their cardinality and normalization identities from `arXiv:2501.13879v2`, verified under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13879.multinomialSupport` and
  `Papers.arxiv_2501_13879.extendedMultinomialSupport` — $\bm{\Omega}_{d,N}$ and
  $\bm{\Omega}_{d,N}^0 = \bm{\Omega}_{d,N} \cup \{\mathbf{0}_d\}$.
* `Papers.arxiv_2501_13879.zeroInflationSubsets`,
  `Papers.arxiv_2501_13879.marginalZeroSubsets`, and
  `Papers.arxiv_2501_13879.pairZeroSubsets` — $\mathfrak{K}$, $\mathfrak{S}_j$, and
  $\mathfrak{R}_{jh}$ with cardinality formulas $\lvert\mathfrak{K}\rvert + d + 2 = 2^d$ and
  $\lvert\mathfrak{S}_j\rvert + 2 = 2^{d-1}$.
* `Papers.arxiv_2501_13879.etaAllActive`, `Papers.arxiv_2501_13879.etaAllZero`,
  `Papers.arxiv_2501_13879.etaSingleActive`, and `Papers.arxiv_2501_13879.etaSubset` — the
  $2^d$ mixture weights and their full and marginal sum-to-one identities.

## Source correspondence

* Sample spaces $\bm{\Omega}_{d,N}$ and $\bm{\Omega}_{d,N}^0$: `00__main_arXiv.tex` L208,
  unnumbered Remark (L334–337).
* Subset family $\mathfrak{K}$: Definition 1 `\label{def:set_K}` (`00__main_arXiv.tex` L271–274,
  L1247).
* Mixture weights $\bm{\eta}$ and normalization: Definition 2 `\label{def:etas}`
  (`00__main_arXiv.tex` L276–285).
* Marginal subset family $\mathfrak{S}_j$: Definition 5 `\label{def:set_Sj}`
  (`00__main_arXiv.tex` L508–512, L518).
* Pairwise subset family $\mathfrak{R}_{jh}$: Definition 6 (`00__main_arXiv.tex` L619–621).

## Formalization notes

None in the definitions of this module; see `Papers/arxiv_2501_13879/README.md`
(`## Formalization Notes`) for statement discrepancies in downstream closed-form expressions.
-/

public section

namespace Papers.arxiv_2501_13879

open Set

/-! ### Count sample spaces -/

/-- The discrete count simplex $\bm{\Omega}_{d,N} = \{\mathbf{y} \in \mathbb{N}^d :
\sum_{j=1}^d y_j = N\}$. -/
def multinomialSupport (d N : ℕ) : Set (Fin d → ℕ) :=
  {y | ∑ j, y j = N}

/-- Definitional unfolding of `multinomialSupport`. -/
theorem multinomialSupport_def (d N : ℕ) :
    multinomialSupport d N = {y | ∑ j, y j = N} := (rfl)

@[simp, grind =]
theorem mem_multinomialSupport_iff {d N : ℕ} {y : Fin d → ℕ} :
    y ∈ multinomialSupport d N ↔ ∑ j, y j = N := by
  simp [multinomialSupport]

/-- Every coordinate of a count vector in $\bm{\Omega}_{d,N}$ is at most $N$. -/
theorem apply_le_of_mem_multinomialSupport {d N : ℕ} {y : Fin d → ℕ}
    (hy : y ∈ multinomialSupport d N) (j : Fin d) : y j ≤ N := by
  rw [← mem_multinomialSupport_iff.mp hy]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- The zero-augmented count support $\bm{\Omega}_{d,N}^0 = \bm{\Omega}_{d,N} \cup \{\mathbf{0}_d\}$
accounting for simultaneous structural zeros across all categories. -/
def extendedMultinomialSupport (d N : ℕ) : Set (Fin d → ℕ) :=
  multinomialSupport d N ∪ {0}

/-- Definitional unfolding of `extendedMultinomialSupport`. -/
theorem extendedMultinomialSupport_def (d N : ℕ) :
    extendedMultinomialSupport d N = multinomialSupport d N ∪ {0} := (rfl)

@[simp, grind =]
theorem mem_extendedMultinomialSupport_iff {d N : ℕ} {y : Fin d → ℕ} :
    y ∈ extendedMultinomialSupport d N ↔ ∑ j, y j = N ∨ y = 0 := by
  simp [extendedMultinomialSupport, or_comm]

/-- The all-zeros vector $\mathbf{0}_d$ belongs to $\bm{\Omega}_{d,N}^0$. -/
theorem zero_mem_extendedMultinomialSupport (d N : ℕ) :
    (0 : Fin d → ℕ) ∈ extendedMultinomialSupport d N := by
  simp

/-- The simplex $\bm{\Omega}_{d,N}$ is contained in $\bm{\Omega}_{d,N}^0$. -/
theorem multinomialSupport_subset_extendedMultinomialSupport (d N : ℕ) :
    multinomialSupport d N ⊆ extendedMultinomialSupport d N := by
  rw [extendedMultinomialSupport_def]
  exact Set.subset_union_left

/-! ### Index-subset families $\mathfrak{K}$, $\mathfrak{S}_j$, and $\mathfrak{R}_{jh}$ -/

/-- The family $\mathfrak{K}$ of subsets $\mathcal{K} \subseteq \{0, \ldots, d - 1\}$ satisfying
$1 \le \lvert \mathcal{K} \rvert$ and $\lvert \mathcal{K} \rvert + 2 \le d$ (equivalently
$1 \le \lvert \mathcal{K} \rvert \le d - 2$ when $d \ge 2$). -/
def zeroInflationSubsets (d : ℕ) : Finset (Finset (Fin d)) :=
  Finset.univ.filter fun K ↦ 1 ≤ K.card ∧ K.card + 2 ≤ d

/-- Definitional unfolding of `zeroInflationSubsets`. -/
theorem zeroInflationSubsets_def (d : ℕ) :
    zeroInflationSubsets d = Finset.univ.filter fun K ↦ 1 ≤ K.card ∧ K.card + 2 ≤ d := (rfl)

@[simp, grind =]
theorem mem_zeroInflationSubsets_iff {d : ℕ} {K : Finset (Fin d)} :
    K ∈ zeroInflationSubsets d ↔ 1 ≤ K.card ∧ K.card + 2 ≤ d := by
  simp [zeroInflationSubsets]

/-- For $d \ge 2$, membership in $\mathfrak{K}$ is equivalent to $1 \le \lvert\mathcal{K}\rvert \le
d - 2$. -/
theorem mem_zeroInflationSubsets_iff_le_sub {d : ℕ} (hd : 2 ≤ d) {K : Finset (Fin d)} :
    K ∈ zeroInflationSubsets d ↔ 1 ≤ K.card ∧ K.card ≤ d - 2 := by
  rw [mem_zeroInflationSubsets_iff]
  omega

/-- Every $\mathcal{K} \in \mathfrak{K}$ is nonempty and proper. -/
theorem nonempty_and_ne_univ_of_mem_zeroInflationSubsets {d : ℕ} {K : Finset (Fin d)}
    (hK : K ∈ zeroInflationSubsets d) : K.Nonempty ∧ K ≠ Finset.univ := by
  rcases mem_zeroInflationSubsets_iff.mp hK with ⟨h1, h2⟩
  refine ⟨Finset.card_pos.mp (by omega), fun huniv ↦ ?_⟩
  rw [huniv, Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- When $d \le 2$, the intermediate zero-inflation family $\mathfrak{K}$ is empty. -/
theorem zeroInflationSubsets_eq_empty_of_le_two {d : ℕ} (hd : d ≤ 2) :
    zeroInflationSubsets d = ∅ := by
  ext K
  simp only [mem_zeroInflationSubsets_iff, Finset.notMem_empty, iff_false]
  omega

private lemma univ_subsets_partition {d : ℕ} :
    (Finset.univ : Finset (Finset (Fin d))) =
      insert ∅ (insert Finset.univ
        ((Finset.univ.image fun j : Fin d ↦ ({j} : Finset (Fin d))ᶜ) ∪
          zeroInflationSubsets d)) := by
  ext K
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    mem_zeroInflationSubsets_iff, true_and, true_iff]
  by_cases h0 : K.card = 0
  · exact Or.inl (Finset.card_eq_zero.mp h0)
  by_cases hfull : K.card = d
  · exact Or.inr (Or.inl (Finset.eq_of_subset_of_card_le (Finset.subset_univ K)
      (by simp [hfull])))
  by_cases hm1 : K.card + 1 = d
  · right; right; left
    have hcompl : Kᶜ.card = 1 := by
      have := Finset.card_add_card_compl K
      rw [Fintype.card_fin] at this
      omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl
    exact ⟨j, by rw [← hj, compl_compl]⟩
  · right; right; right
    have hle : K.card ≤ d := by simpa [Fintype.card_fin] using K.card_le_univ
    omega

private lemma empty_notMem_rest {d : ℕ} (hd : 2 ≤ d) :
    (∅ : Finset (Fin d)) ∉
      insert Finset.univ
        ((Finset.univ.image fun j : Fin d ↦ ({j} : Finset (Fin d))ᶜ) ∪
          zeroInflationSubsets d) := by
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    mem_zeroInflationSubsets_iff, Finset.card_empty] at hmem
  rcases hmem with h | ⟨j, h⟩ | ⟨h1, _⟩
  · have hc := congrArg Finset.card h; simp at hc; omega
  · have hc := congrArg Finset.card h
    have hadd := Finset.card_add_card_compl ({j} : Finset (Fin d))
    rw [Finset.card_singleton, Fintype.card_fin, h, Finset.card_empty] at hadd
    omega
  · omega

private lemma univ_notMem_rest {d : ℕ} :
    (Finset.univ : Finset (Fin d)) ∉
      (Finset.univ.image fun j : Fin d ↦ ({j} : Finset (Fin d))ᶜ) ∪
        zeroInflationSubsets d := by
  intro hmem
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    mem_zeroInflationSubsets_iff, Finset.card_univ, Fintype.card_fin] at hmem
  rcases hmem with ⟨j, h⟩ | ⟨_, h2⟩
  · have hc := congrArg Finset.card h
    have hadd := Finset.card_add_card_compl ({j} : Finset (Fin d))
    rw [Finset.card_singleton, Fintype.card_fin, h, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  · omega

private lemma disjoint_compl_singletons_zeroInflationSubsets {d : ℕ} :
    Disjoint
      (Finset.univ.image fun j : Fin d ↦ ({j} : Finset (Fin d))ᶜ)
      (zeroInflationSubsets d) := by
  rw [Finset.disjoint_left]
  rintro K hK1 hK2
  rcases Finset.mem_image.mp hK1 with ⟨j, _, rfl⟩
  rcases mem_zeroInflationSubsets_iff.mp hK2 with ⟨_, h2⟩
  have hadd := Finset.card_add_card_compl ({j} : Finset (Fin d))
  rw [Finset.card_singleton, Fintype.card_fin] at hadd
  omega

private lemma compl_singleton_injective {d : ℕ} :
    Function.Injective (fun j : Fin d ↦ ({j} : Finset (Fin d))ᶜ) := by
  intro i j hij
  exact Finset.singleton_injective (by simpa using compl_inj_iff.mp hij)

/-- For $d \ge 2$, the four subset classes $\emptyset$, `univ`, $\{j\}^c$, and $\mathfrak{K}$
partition the power set of `Fin d`, so $\lvert\mathfrak{K}\rvert + d + 2 = 2^d$. -/
theorem card_zeroInflationSubsets_add {d : ℕ} (hd : 2 ≤ d) :
    (zeroInflationSubsets d).card + d + 2 = 2 ^ d := by
  have hcard_univ : (Finset.univ : Finset (Finset (Fin d))).card = 2 ^ d := by simp
  rw [univ_subsets_partition, Finset.card_insert_of_notMem (empty_notMem_rest hd),
    Finset.card_insert_of_notMem univ_notMem_rest,
    Finset.card_union_of_disjoint disjoint_compl_singletons_zeroInflationSubsets,
    Finset.card_image_of_injective _ compl_singleton_injective,
    Finset.card_univ, Fintype.card_fin] at hcard_univ
  omega

/-- The marginal zero-inflation subset family $\mathfrak{S}_j = \{\mathcal{S} \subseteq
\{0,\ldots,d-1\} \setminus \{j\} : 1 \le \lvert\mathcal{S}\rvert \text{ and }
\lvert\mathcal{S}\rvert + 2 \le d\}$. -/
def marginalZeroSubsets {d : ℕ} (j : Fin d) : Finset (Finset (Fin d)) :=
  (zeroInflationSubsets d).filter fun S ↦ j ∉ S

/-- Definitional unfolding of `marginalZeroSubsets`. -/
theorem marginalZeroSubsets_def {d : ℕ} (j : Fin d) :
    marginalZeroSubsets j = (zeroInflationSubsets d).filter fun S ↦ j ∉ S := (rfl)

@[simp, grind =]
theorem mem_marginalZeroSubsets_iff {d : ℕ} {j : Fin d} {S : Finset (Fin d)} :
    S ∈ marginalZeroSubsets j ↔ 1 ≤ S.card ∧ S.card + 2 ≤ d ∧ j ∉ S := by
  simp [marginalZeroSubsets, and_assoc]

/-- Characterization of $\mathfrak{S}_j$ as subsets of $\{j\}^c$ of cardinality between $1$ and
$d - 2$ when $d \ge 2$. -/
theorem mem_marginalZeroSubsets_iff_subset_erase {d : ℕ} (hd : 2 ≤ d) (j : Fin d)
    {S : Finset (Fin d)} :
    S ∈ marginalZeroSubsets j ↔
      S ⊆ Finset.univ.erase j ∧ 1 ≤ S.card ∧ S.card ≤ d - 2 := by
  rw [mem_marginalZeroSubsets_iff]
  have hsub : S ⊆ Finset.univ.erase j ↔ j ∉ S := by
    constructor
    · intro h hj; exact (Finset.mem_erase.mp (h hj)).1 rfl
    · intro hj x hx; exact Finset.mem_erase.mpr ⟨fun hxj ↦ hj (hxj ▸ hx), Finset.mem_univ x⟩
  rw [hsub]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h3, h1, by omega⟩
  · rintro ⟨h3, h1, h2⟩; exact ⟨h1, by omega, h3⟩

/-- When $d \le 2$, $\mathfrak{S}_j$ is empty. -/
theorem marginalZeroSubsets_eq_empty_of_le_two {d : ℕ} (hd : d ≤ 2) (j : Fin d) :
    marginalZeroSubsets j = ∅ := by
  simp [marginalZeroSubsets, zeroInflationSubsets_eq_empty_of_le_two hd]

/-- For $d \ge 2$, $\lvert\mathfrak{S}_j\rvert = 2^{d - 1} - 2$ (stated addition-first as
$\lvert\mathfrak{S}_j\rvert + 2 = 2^{d - 1}$). -/
theorem card_marginalZeroSubsets_add {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    (marginalZeroSubsets j).card + 2 = 2 ^ (d - 1) := by
  let P : Finset (Finset (Fin d)) := (Finset.univ.erase j).powerset
  have hP_card : P.card = 2 ^ (d - 1) := by
    simp [P, Finset.card_erase_of_mem]
  have hpart : P = insert ∅ (insert (Finset.univ.erase j) (marginalZeroSubsets j)) := by
    ext S
    simp only [P, Finset.mem_powerset, Finset.mem_insert, mem_marginalZeroSubsets_iff]
    have hsub : S ⊆ Finset.univ.erase j ↔ j ∉ S := by
      constructor
      · intro h hj; exact (Finset.mem_erase.mp (h hj)).1 rfl
      · intro hj x hx; exact Finset.mem_erase.mpr ⟨fun hxj ↦ hj (hxj ▸ hx), Finset.mem_univ x⟩
    rw [hsub]
    constructor
    · intro hj
      by_cases h0 : S.card = 0
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      by_cases htop : S.card = d - 1
      · right; left
        apply Finset.eq_of_subset_of_card_le (hsub.mpr hj)
        simp [htop]
      · right; right
        have hle : S.card ≤ d - 1 := by simpa using Finset.card_le_card (hsub.mpr hj)
        exact ⟨by omega, by omega, hj⟩
    · rintro (rfl | rfl | ⟨_, _, hj⟩)
      · simp
      · simp
      · exact hj
  have hemp : (∅ : Finset (Fin d)) ∉ insert (Finset.univ.erase j) (marginalZeroSubsets j) := by
    intro hmem
    simp only [Finset.mem_insert, mem_marginalZeroSubsets_iff, Finset.card_empty] at hmem
    rcases hmem with h | ⟨h1, _⟩
    · have hc := congrArg Finset.card h; simp at hc; omega
    · omega
  have herase : Finset.univ.erase j ∉ marginalZeroSubsets j := by
    simp only [mem_marginalZeroSubsets_iff, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [hpart, Finset.card_insert_of_notMem hemp, Finset.card_insert_of_notMem herase] at hP_card
  omega

/-- The pairwise zero-inflation subset family $\mathfrak{R}_{jh} = \{\mathcal{R} \subseteq
\{0,\ldots,d-1\} \setminus \{j, h\} : 1 \le \lvert\mathcal{R}\rvert \text{ and }
\lvert\mathcal{R}\rvert + 2 \le d\}$. -/
def pairZeroSubsets {d : ℕ} (j h : Fin d) : Finset (Finset (Fin d)) :=
  (zeroInflationSubsets d).filter fun R ↦ j ∉ R ∧ h ∉ R

/-- Definitional unfolding of `pairZeroSubsets`. -/
theorem pairZeroSubsets_def {d : ℕ} (j h : Fin d) :
    pairZeroSubsets j h = (zeroInflationSubsets d).filter fun R ↦ j ∉ R ∧ h ∉ R := (rfl)

@[simp, grind =]
theorem mem_pairZeroSubsets_iff {d : ℕ} {j h : Fin d} {R : Finset (Fin d)} :
    R ∈ pairZeroSubsets j h ↔ 1 ≤ R.card ∧ R.card + 2 ≤ d ∧ j ∉ R ∧ h ∉ R := by
  simp [pairZeroSubsets, and_assoc]

/-- For $j \neq h$, every nonempty subset of $\{0, \ldots, d - 1\} \setminus \{j, h\}$ automatically
has cardinality at most $d - 2$. -/
theorem mem_pairZeroSubsets_iff_subset_compl {d : ℕ} {j h : Fin d} (hjh : j ≠ h)
    {R : Finset (Fin d)} :
    R ∈ pairZeroSubsets j h ↔ R.Nonempty ∧ j ∉ R ∧ h ∉ R := by
  rw [mem_pairZeroSubsets_iff, Finset.card_pos.symm]
  constructor
  · rintro ⟨h1, _, hj, hh⟩
    exact ⟨by omega, hj, hh⟩
  · rintro ⟨hpos, hj, hh⟩
    have hsub : R ⊆ (Finset.univ.erase j).erase h := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun hxh ↦ hh (hxh ▸ hx), ?_⟩
      exact Finset.mem_erase.mpr ⟨fun hxj ↦ hj (hxj ▸ hx), Finset.mem_univ x⟩
    have hcard : R.card ≤ ((Finset.univ.erase j).erase h).card := Finset.card_le_card hsub
    have hcard_er : ((Finset.univ.erase j).erase h).card + 2 = d := by
      have hm : h ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjh.symm, Finset.mem_univ h⟩
      rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
      have hd : 2 ≤ d := by
        by_contra hlt
        have hle1 : Fintype.card (Fin d) ≤ 1 := by simp; omega
        have : Subsingleton (Fin d) := Fintype.card_le_one_iff_subsingleton.mp hle1
        exact hjh (Subsingleton.elim j h)
      omega
    exact ⟨by omega, by omega, hj, hh⟩

/-! ### Mixture weights $\bm{\eta}$ -/

/-- General Bernoulli-product weight $\prod_{k \in S} \zeta_k \prod_{j \notin S} (1 - \zeta_j)$
associated to a zero-inflated category subset $S \subseteq \{0, \ldots, d - 1\}$. -/
def subsetWeight {d : ℕ} (ζ : Fin d → ℝ) (S : Finset (Fin d)) : ℝ :=
  (∏ k ∈ S, ζ k) * (∏ j ∈ Sᶜ, (1 - ζ j))

/-- Definitional unfolding of `subsetWeight`. -/
theorem subsetWeight_def {d : ℕ} (ζ : Fin d → ℝ) (S : Finset (Fin d)) :
    subsetWeight ζ S = (∏ k ∈ S, ζ k) * (∏ j ∈ Sᶜ, (1 - ζ j)) := (rfl)

/-- Mixture weight $\eta_d = \prod_{j=1}^d (1 - \zeta_j)$ of the uninflated full-dimensional
component. -/
def etaAllActive {d : ℕ} (ζ : Fin d → ℝ) : ℝ :=
  ∏ j, (1 - ζ j)

theorem etaAllActive_def {d : ℕ} (ζ : Fin d → ℝ) :
    etaAllActive ζ = ∏ j, (1 - ζ j) := (rfl)

@[simp]
theorem subsetWeight_empty {d : ℕ} (ζ : Fin d → ℝ) :
    subsetWeight ζ ∅ = etaAllActive ζ := by
  simp [subsetWeight, etaAllActive]

/-- Mixture weight $\eta_0 = \prod_{j=1}^d \zeta_j$ of the all-zeros Dirac component
$\delta_{\mathbf{0}_d}$. -/
def etaAllZero {d : ℕ} (ζ : Fin d → ℝ) : ℝ :=
  ∏ j, ζ j

theorem etaAllZero_def {d : ℕ} (ζ : Fin d → ℝ) :
    etaAllZero ζ = ∏ j, ζ j := (rfl)

@[simp]
theorem subsetWeight_univ {d : ℕ} (ζ : Fin d → ℝ) :
    subsetWeight ζ Finset.univ = etaAllZero ζ := by
  simp [subsetWeight, etaAllZero]

/-- Mixture weight $\eta_N^{(j)} = (1 - \zeta_j) \prod_{k \neq j} \zeta_k$ of the $j$-th
$N$-inflated Dirac component $N\mathbf{e}_d^{(j)}$. -/
def etaSingleActive {d : ℕ} (ζ : Fin d → ℝ) (j : Fin d) : ℝ :=
  (1 - ζ j) * ∏ k ∈ Finset.univ.erase j, ζ k

theorem etaSingleActive_def {d : ℕ} (ζ : Fin d → ℝ) (j : Fin d) :
    etaSingleActive ζ j = (1 - ζ j) * ∏ k ∈ Finset.univ.erase j, ζ k := (rfl)

@[simp]
theorem subsetWeight_compl_singleton {d : ℕ} (ζ : Fin d → ℝ) (j : Fin d) :
    subsetWeight ζ ({j} : Finset (Fin d))ᶜ = etaSingleActive ζ j := by
  have hc : (({j} : Finset (Fin d))ᶜ)ᶜ = {j} := compl_compl _
  have he : ({j} : Finset (Fin d))ᶜ = Finset.univ.erase j := by
    ext k; simp [Finset.mem_erase, eq_comm]
  rw [subsetWeight, hc, he, Finset.prod_singleton, mul_comm, ← etaSingleActive_def]

/-- Mixture weight $\eta_{\mathcal{K}} = \prod_{k \in \mathcal{K}} \zeta_k \prod_{j \notin
\mathcal{K}} (1 - \zeta_j)$ of a reduced-dimension component. -/
def etaSubset {d : ℕ} (ζ : Fin d → ℝ) (K : Finset (Fin d)) : ℝ :=
  subsetWeight ζ K

theorem etaSubset_def {d : ℕ} (ζ : Fin d → ℝ) (K : Finset (Fin d)) :
    etaSubset ζ K = (∏ k ∈ K, ζ k) * (∏ j ∈ Kᶜ, (1 - ζ j)) := (rfl)

theorem subsetWeight_nonneg {d : ℕ} {ζ : Fin d → ℝ} (hζ : ∀ j, ζ j ∈ Icc (0 : ℝ) 1)
    (S : Finset (Fin d)) : 0 ≤ subsetWeight ζ S :=
  mul_nonneg (Finset.prod_nonneg fun k _ ↦ (hζ k).1)
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hζ j).2)

theorem etaAllActive_nonneg {d : ℕ} {ζ : Fin d → ℝ} (hζ : ∀ j, ζ j ∈ Icc (0 : ℝ) 1) :
    0 ≤ etaAllActive ζ := by
  rw [← subsetWeight_empty]; exact subsetWeight_nonneg hζ ∅

theorem etaAllZero_nonneg {d : ℕ} {ζ : Fin d → ℝ} (hζ : ∀ j, ζ j ∈ Icc (0 : ℝ) 1) :
    0 ≤ etaAllZero ζ := by
  rw [← subsetWeight_univ]; exact subsetWeight_nonneg hζ Finset.univ

theorem etaSingleActive_nonneg {d : ℕ} {ζ : Fin d → ℝ} (hζ : ∀ j, ζ j ∈ Icc (0 : ℝ) 1)
    (j : Fin d) : 0 ≤ etaSingleActive ζ j := by
  rw [← subsetWeight_compl_singleton]; exact subsetWeight_nonneg hζ _

theorem etaSubset_nonneg {d : ℕ} {ζ : Fin d → ℝ} (hζ : ∀ j, ζ j ∈ Icc (0 : ℝ) 1)
    (K : Finset (Fin d)) : 0 ≤ etaSubset ζ K :=
  subsetWeight_nonneg hζ K

/-- Product-sum identity: the sum of `subsetWeight ζ S` over all $S \subseteq \mathrm{Fin}\,d$
equals $1$. -/
theorem sum_subsetWeight_univ {d : ℕ} (ζ : Fin d → ℝ) :
    ∑ S : Finset (Fin d), subsetWeight ζ S = 1 := by
  have hprod := Fintype.prod_add (fun k : Fin d ↦ ζ k) (fun j : Fin d ↦ 1 - ζ j)
  have h1 : ∏ i : Fin d, (ζ i + (1 - ζ i)) = 1 := by simp
  rw [h1] at hprod
  simpa [subsetWeight, Finset.compl_eq_univ_sdiff] using hprod.symm

/-- For $d \ge 2$, the $2^d$ mixture weights $\eta_d$, $\eta_0$, $\eta_N^{(1)}, \ldots,
\eta_N^{(d)}$, and $\{\eta_{\mathcal{K}}\}_{\mathcal{K} \in \mathfrak{K}}$ sum to $1$. -/
theorem sum_eta_weights_eq_one {d : ℕ} (hd : 2 ≤ d) (ζ : Fin d → ℝ) :
    etaAllActive ζ + etaAllZero ζ + (∑ j : Fin d, etaSingleActive ζ j) +
      (∑ K ∈ zeroInflationSubsets d, etaSubset ζ K) = 1 := by
  have hsum := sum_subsetWeight_univ ζ
  change ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))), subsetWeight ζ S = 1 at hsum
  rw [univ_subsets_partition, Finset.sum_insert (empty_notMem_rest hd),
    Finset.sum_insert univ_notMem_rest,
    Finset.sum_union disjoint_compl_singletons_zeroInflationSubsets,
    Finset.sum_image (fun i _ j _ h ↦ compl_singleton_injective h)] at hsum
  simp only [subsetWeight_empty, subsetWeight_univ, subsetWeight_compl_singleton] at hsum
  have heq : ∑ x ∈ zeroInflationSubsets d, subsetWeight ζ x =
      ∑ x ∈ zeroInflationSubsets d, etaSubset ζ x := rfl
  rw [heq] at hsum
  linarith

/-- Sum of `subsetWeight ζ S` over all subsets containing category $j$ equals $\zeta_j$. -/
theorem sum_subsetWeight_mem_eq {d : ℕ} (ζ : Fin d → ℝ) (j : Fin d) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ j ∈ S), subsetWeight ζ S = ζ j := by
  have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ j ∈ S), subsetWeight ζ S =
      ∑ T ∈ (Finset.univ.erase j).powerset, subsetWeight ζ (insert j T) := by
    refine Finset.sum_bij (fun S _ ↦ S.erase j) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · intro S₁ h₁ S₂ h₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2, heq,
        Finset.insert_erase (Finset.mem_filter.mp h₂).2]
    · intro T hT
      refine ⟨insert j T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j T⟩,
        Finset.erase_insert fun hjT ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hjT)).1 rfl⟩
    · intro S hS
      rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]
  rw [hbij]
  have hterm : ∀ T ∈ (Finset.univ.erase j).powerset,
      subsetWeight ζ (insert j T) =
        ζ j * ((∏ k ∈ T, ζ k) * (∏ i ∈ (Finset.univ.erase j) \ T, (1 - ζ i))) := by
    intro T hT
    have hjT : j ∉ T := fun hj ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hj)).1 rfl
    have hc : (insert j T)ᶜ = (Finset.univ.erase j) \ T := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
    rw [subsetWeight, Finset.prod_insert hjT, hc, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsub : ∑ T ∈ (Finset.univ.erase j).powerset,
      (∏ k ∈ T, ζ k) * (∏ i ∈ (Finset.univ.erase j) \ T, (1 - ζ i)) = 1 := by
    have hprod := Finset.prod_add (fun k ↦ ζ k) (fun i ↦ 1 - ζ i) (Finset.univ.erase j)
    have h1 : ∏ i ∈ Finset.univ.erase j, (ζ i + (1 - ζ i)) = 1 := by simp
    rw [h1] at hprod
    exact hprod.symm
  rw [hsub, mul_one]

/-- Marginal zero-mass identity: for $d \ge 2$, the weights of all components forcing $Y_j = 0$
($\eta_0$, $\eta_N^{(k)}$ for $k \neq j$, and $\eta_{\mathcal{K}}$ for $\mathcal{K} \in
\mathfrak{K}$ with $j \in \mathcal{K}$) sum to $\zeta_j$. -/
theorem etaAllZero_add_sum_etaSingleActive_ne_add_mem_eq {d : ℕ} (ζ : Fin d → ℝ) (j : Fin d) :
    etaAllZero ζ + (∑ k ∈ Finset.univ.erase j, etaSingleActive ζ k) +
      (∑ K ∈ (zeroInflationSubsets d).filter (fun K ↦ j ∈ K), etaSubset ζ K) = ζ j := by
  have hpart : Finset.univ.filter (fun S : Finset (Fin d) ↦ j ∈ S) =
      insert Finset.univ
        (((Finset.univ.erase j).image fun k : Fin d ↦ ({k} : Finset (Fin d))ᶜ) ∪
          (zeroInflationSubsets d).filter (fun K ↦ j ∈ K)) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_erase, ne_eq, mem_zeroInflationSubsets_iff]
    constructor
    · intro hjK
      by_cases hfull : K.card = d
      · exact Or.inl (Finset.eq_of_subset_of_card_le (Finset.subset_univ K) (by simp [hfull]))
      by_cases hm1 : K.card + 1 = d
      · right; left
        have hcompl : Kᶜ.card = 1 := by
          have := Finset.card_add_card_compl K; rw [Fintype.card_fin] at this; omega
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcompl
        have hkj : k ≠ j := by
          intro hkeq
          subst hkeq
          have : k ∈ Kᶜ := by simp [hk]
          exact (Finset.mem_compl.mp this) hjK
        exact ⟨k, ⟨hkj, trivial⟩, by rw [← hk, compl_compl]⟩
      · right; right
        have hpos : 1 ≤ K.card := Finset.one_le_card.mpr ⟨j, hjK⟩
        have hle : K.card ≤ d := by simpa [Fintype.card_fin] using K.card_le_univ
        exact ⟨⟨hpos, by omega⟩, hjK⟩
    · rintro (rfl | ⟨k, ⟨hkj, -⟩, rfl⟩ | ⟨_, hjK⟩)
      · simp
      · exact Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (Ne.symm hkj))
      · exact hjK
  have huniv_not : (Finset.univ : Finset (Fin d)) ∉
      ((Finset.univ.erase j).image fun k : Fin d ↦ ({k} : Finset (Fin d))ᶜ) ∪
        (zeroInflationSubsets d).filter (fun K ↦ j ∈ K) := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨k, _, h⟩
      have hadd := Finset.card_add_card_compl ({k} : Finset (Fin d))
      rw [Finset.card_singleton, Fintype.card_fin, h, Finset.card_univ, Fintype.card_fin] at hadd
      omega
    · rcases mem_zeroInflationSubsets_iff.mp (Finset.mem_filter.mp h2).1 with ⟨_, hcard⟩
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      omega
  have hdisj : Disjoint
      ((Finset.univ.erase j).image fun k : Fin d ↦ ({k} : Finset (Fin d))ᶜ)
      ((zeroInflationSubsets d).filter (fun K ↦ j ∈ K)) := by
    rw [Finset.disjoint_left]
    rintro K h1 h2
    rcases Finset.mem_image.mp h1 with ⟨k, _, rfl⟩
    rcases (mem_zeroInflationSubsets_iff.mp (Finset.mem_filter.mp h2).1) with ⟨_, hcard⟩
    have hadd := Finset.card_add_card_compl ({k} : Finset (Fin d))
    rw [Finset.card_singleton, Fintype.card_fin] at hadd
    omega
  have h := sum_subsetWeight_mem_eq ζ j
  rw [hpart, Finset.sum_insert huniv_not, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab ↦ compl_singleton_injective hab)] at h
  simp only [subsetWeight_univ, subsetWeight_compl_singleton] at h
  have heq : ∑ x ∈ (zeroInflationSubsets d).filter (fun K ↦ j ∈ K), subsetWeight ζ x =
      ∑ x ∈ (zeroInflationSubsets d).filter (fun K ↦ j ∈ K), etaSubset ζ x := rfl
  rw [heq] at h
  linarith

/-- Marginal mixture weight normalization: for $d \ge 2$, $\zeta_j + \eta_N^{(j)} + \eta_d +
\sum_{\mathcal{S}_j \in \mathfrak{S}_j} \eta_{\mathcal{S}_j} = 1$. -/
theorem marginal_weights_sum_eq_one {d : ℕ} (hd : 2 ≤ d) (ζ : Fin d → ℝ) (j : Fin d) :
    ζ j + etaSingleActive ζ j + etaAllActive ζ +
      (∑ S ∈ marginalZeroSubsets j, etaSubset ζ S) = 1 := by
  have htot := sum_eta_weights_eq_one hd ζ
  have hsplitK : ∑ K ∈ zeroInflationSubsets d, etaSubset ζ K =
      (∑ K ∈ (zeroInflationSubsets d).filter (fun K ↦ j ∈ K), etaSubset ζ K) +
        ∑ S ∈ marginalZeroSubsets j, etaSubset ζ S := by
    rw [marginalZeroSubsets_def,
      ← Finset.sum_filter_add_sum_filter_not (zeroInflationSubsets d) (fun K ↦ j ∈ K)]
  have hsplitN : ∑ k : Fin d, etaSingleActive ζ k =
      etaSingleActive ζ j + ∑ k ∈ Finset.univ.erase j, etaSingleActive ζ k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hzj := etaAllZero_add_sum_etaSingleActive_ne_add_mem_eq ζ j
  linarith

end Papers.arxiv_2501_13879
