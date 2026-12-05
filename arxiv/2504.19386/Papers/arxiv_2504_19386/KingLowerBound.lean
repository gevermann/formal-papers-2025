module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Nikhil S. Mande,
   "Hardness of Finding Kings and Strong Kings", arXiv:2504.19386 (v1),
   https://arxiv.org/abs/2504.19386v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19386.Constructions
public import Mathlib.Analysis.Asymptotics.Theta

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Complexity Lower Bounds for King Existence in Digraphs

Formalization of Section 4.1 (and the corresponding main result in Section 1) of Ismaili Alaoui
and Mande (`arXiv:2504.19386v1`), proving that both the randomized and deterministic decision-tree
query complexities of determining whether an $n$-vertex directed graph contains a king are
$\Theta(n^2)$:

1. **Dominating pairs in $\Delta_n$**:
   characterization of all two-element dominating sets in the recursive balanced tournament
   $\Delta_n$ for odd $n > 3$ (`deltaTournament_isDominatingPair_top`,
   `lemma_triangle_domipairs`, `lemma_triangle_domipairs_unordered`).
2. **Adversary digraph constructions $C$ and $C_{i, j}$**:
   the $2n$-vertex digraph `kingConstructC A` built from an $n$-vertex digraph $A$ and a copy of
   $\Delta_n$ with arcs from all of $A$ to vertex $2n - 1$ (having no king for $n \ge 3$,
   `not_isKing_kingConstructC`), and the single-arc perturbations `kingConstructCAdd A i j`
   for $(i, j) \in [n]_0 \times [n - 1]_0$ (in which vertex $i$ is a king whenever $A$ is a
   balanced tournament and $n \ge 3$ is odd, `isKing_kingConstructCAdd`).
3. **Hard distribution $\mu$ and Yao distributional lower bound**:
   the probability distribution `kingHardDist n` (`isProbVec_kingHardDist`) assigning mass $1/2$
   to $C$ and $1 / (2n(n - 1))$ to each $C_{i, j}$ ($A = \Delta_n$), under which every
   deterministic decision tree of depth $< n(n - 1) / 3$ incurs error $> 1/3$
   (`one_third_lt_distError_kingHardDist`), yielding
   $n(n - 1) \le 3\,\mathrm{R}(\mathrm{EXIST\text{-}KING}_{2n})$
   (`le_three_mul_randExistKingComplexity_two_mul`).
4. **General-$n$ padding simulation and $\Theta(n^2)$ complexity**:
   monotonicity `randExistKingComplexity_mono` and `detExistKingComplexity_mono` via coordinate
   simulation, exact $n = 1$ values (`detExistKingComplexity_one`, `randExistKingComplexity_one`),
   the $n = 2$ base bound (`one_le_randExistKingComplexity_two`), the explicit finite-$n$ lower
   bound $(1/64) n^2 \le \mathrm{R}(\mathrm{EXIST\text{-}KING}_n) \le
   \mathrm{D}(\mathrm{EXIST\text{-}KING}_n)$ for all $n \ge 2$ (`existKing_quadratic_lower_bound`,
   `detExistKing_quadratic_lower_bound`), and the asymptotic $\Theta(n^2)$ theorems
   (`theorem_randomised_king_existence`, `theorem_randomised_king_existence_fin`,
   `corollary_deterministic_king_existence`, `corollary_deterministic_king_existence_fin`).

## Main declarations

- `Papers.arxiv_2504_19386.deltaTournament_isDominatingPair_top`,
  `Papers.arxiv_2504_19386.lemma_triangle_domipairs`,
  `Papers.arxiv_2504_19386.lemma_triangle_domipairs_unordered`: classification of dominating
  pairs in $\Delta_n$.
- `Papers.arxiv_2504_19386.kingConstructC`,
  `Papers.arxiv_2504_19386.kingConstructCAdd`,
  `Papers.arxiv_2504_19386.not_isKing_kingConstructC`,
  `Papers.arxiv_2504_19386.isKing_kingConstructCAdd`: adversary digraphs $C$ and $C_{i, j}$
  and their king properties.
- `Papers.arxiv_2504_19386.kingHardDist`,
  `Papers.arxiv_2504_19386.isProbVec_kingHardDist`,
  `Papers.arxiv_2504_19386.one_third_lt_distError_kingHardDist`,
  `Papers.arxiv_2504_19386.le_three_mul_randExistKingComplexity_two_mul`: hard distribution $\mu$
  and Yao distributional lower bound.
- `Papers.arxiv_2504_19386.padDigraphBits`,
  `Papers.arxiv_2504_19386.randExistKingComplexity_mono`,
  `Papers.arxiv_2504_19386.detExistKingComplexity_mono`,
  `Papers.arxiv_2504_19386.existKing_quadratic_lower_bound`,
  `Papers.arxiv_2504_19386.theorem_randomised_king_existence`,
  `Papers.arxiv_2504_19386.theorem_randomised_king_existence_fin`,
  `Papers.arxiv_2504_19386.corollary_deterministic_king_existence`,
  `Papers.arxiv_2504_19386.corollary_deterministic_king_existence_fin`: general-$n$ padding
  monotonicity and $\Theta(n^2)$ query complexity bounds.

## Source correspondence

From `Sections/lower_bounds.tex` and
`Sections/introduction.tex`:

- `\label{lem:triangle-domipairs}`: `deltaTournament_isDominatingPair_top`,
  `lemma_triangle_domipairs`, `lemma_triangle_domipairs_unordered`.
- Section 4.1 adversary constructions $C$, $C_{i, j}$, and distribution $\mu$: `kingConstructC`,
  `kingConstructCAdd`, `not_isKing_kingConstructC`, `isKing_kingConstructCAdd`, `kingHardDist`,
  `isProbVec_kingHardDist`, `one_third_lt_distError_kingHardDist`,
  `le_three_mul_randExistKingComplexity_two_mul`.
- `\label{thm: main1}` and `\label{thm:randomised-king-existence}`:
  `existKing_quadratic_lower_bound`, `theorem_randomised_king_existence`,
  `theorem_randomised_king_existence_fin`.
- `\label{thm:deterministic-king-existence}`: `detExistKing_quadratic_lower_bound`,
  `corollary_deterministic_king_existence`, `corollary_deterministic_king_existence_fin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_19386

/-! ### 1. Dominating Pairs in $\Delta_n$ -/

section TriangleDomipairs

private lemma deltaTournament_step_isDominatingPair_top {m : ℕ} (hm : Odd m) (u : Fin m) :
    IsDominatingPair (deltaTournament (m + 2)) (deltaEmbed m u) (deltaUpperTop m) := by
  rw [isDominatingPair_iff]
  refine ⟨fun h ↦ ?_, fun w hwu hwtop ↦ ?_⟩
  · have hval : (deltaEmbed m u).1 = (deltaUpperTop m).1 := congrArg Fin.val h
    simp only [deltaEmbed_val, deltaUpperTop_val] at hval
    omega
  · rcases eq_deltaEmbed_or_top w with ⟨v, rfl⟩ | rfl | rfl
    · exact .inr (deltaTournament_step_upperTop_adj hm v)
    · exact .inl (deltaTournament_step_adj_lowerTop hm u)
    · exact (hwtop rfl).elim

/-- For any odd $n \ge 3$ and any vertex $i \in [n]_0$ with $i \neq n - 1$, the pair
$\{i, n - 1\}$ is a dominating pair in $\Delta_n$. -/
theorem deltaTournament_isDominatingPair_top {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (i : Fin n) (hi : i.1 ≠ n - 1) :
    IsDominatingPair (deltaTournament n) i ⟨n - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm_odd : m % 2 = 1 := by
    have := Nat.odd_iff.mp hn
    omega
  have hm : Odd m := Nat.odd_iff.mpr hm_odd
  have hi' : i.1 ≠ m + 1 := by simpa using hi
  have htop_eq : (⟨(m + 2) - 1, by omega⟩ : Fin (m + 2)) = deltaUpperTop m :=
    Fin.ext (by simp [deltaUpperTop_val])
  rw [htop_eq]
  have hi_ne_top : i ≠ deltaUpperTop m := by
    intro h
    have hv : i.1 = (deltaUpperTop m).1 := congrArg Fin.val h
    simp only [deltaUpperTop_val] at hv
    omega
  rcases eq_deltaEmbed_or_top i with ⟨u, rfl⟩ | rfl | rfl
  · exact deltaTournament_step_isDominatingPair_top hm u
  · rw [isDominatingPair_iff]
    refine ⟨hi_ne_top, fun w hw_low hw_top ↦ ?_⟩
    rcases eq_deltaEmbed_or_top w with ⟨v, rfl⟩ | rfl | rfl
    · exact .inr (deltaTournament_step_upperTop_adj hm v)
    · exact (hw_low rfl).elim
    · exact (hw_top rfl).elim
  · exact (hi_ne_top rfl).elim

private lemma not_isDominatingPair_deltaEmbed {m : ℕ} (hm : Odd m) (u v : Fin m) :
    ¬ IsDominatingPair (deltaTournament (m + 2)) (deltaEmbed m u) (deltaEmbed m v) := by
  intro hdom
  rw [isDominatingPair_iff] at hdom
  have hne_u : deltaUpperTop m ≠ deltaEmbed m u := by
    intro h
    have hv := congrArg Fin.val h
    simp only [deltaUpperTop_val, deltaEmbed_val] at hv
    omega
  have hne_v : deltaUpperTop m ≠ deltaEmbed m v := by
    intro h
    have hv := congrArg Fin.val h
    simp only [deltaUpperTop_val, deltaEmbed_val] at hv
    omega
  rcases hdom.2 (deltaUpperTop m) hne_u hne_v with hu | hv
  · exact deltaTournament_step_not_adj_upperTop hm u hu
  · exact deltaTournament_step_not_adj_upperTop hm v hv

private lemma not_isDominatingPair_deltaLowerTop {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (u : Fin m) :
    ¬ IsDominatingPair (deltaTournament (m + 2)) (deltaEmbed m u) (deltaLowerTop m) := by
  intro hdom
  rw [isDominatingPair_iff] at hdom
  have hsource : ∀ w : Fin m, w ≠ u → (deltaTournament m).Adj u w := by
    intro w hwu
    have hne_u : deltaEmbed m w ≠ deltaEmbed m u := (deltaEmbed_injective m).ne hwu
    have hne_low : deltaEmbed m w ≠ deltaLowerTop m := by
      intro h
      have hv := congrArg Fin.val h
      simp only [deltaEmbed_val, deltaLowerTop_val] at hv
      omega
    rcases hdom.2 (deltaEmbed m w) hne_u hne_low with hu | hlow
    · exact (deltaTournament_step_induce u w).mp hu
    · exact False.elim (deltaTournament_step_not_lowerTop_adj hm w hlow)
  obtain ⟨k, _, hk_uniq⟩ :=
    (lemma_source_unique_king_iff (deltaTournament_isTournament m)).mpr ⟨u, hsource⟩
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have ha : a = k := hk_uniq a (isKing_deltaTournament hm a)
  have hb : b = k := hk_uniq b (isKing_deltaTournament hm b)
  have hab : a.1 = b.1 := congrArg Fin.val (ha.trans hb.symm)
  simp [a, b] at hab

/-- Characterization of ordered dominating pairs in $\Delta_n$: for odd $n > 3$ and $i < j$ in
$[n]_0$, $\{i, j\}$ is a dominating pair in $\Delta_n$ if and only if $j = n - 1$. -/
theorem lemma_triangle_domipairs {n : ℕ} (hn : Odd n) (hn3 : 3 < n)
    {i j : Fin n} (hij : i < j) :
    IsDominatingPair (deltaTournament n) i j ↔ j.1 = n - 1 := by
  refine ⟨fun hdom ↦ ?_, fun hj ↦ ?_⟩
  · by_contra hj_ne
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm_odd : m % 2 = 1 := by
      have := Nat.odd_iff.mp hn
      omega
    have hm : Odd m := Nat.odd_iff.mpr hm_odd
    have hm3 : 3 ≤ m := by omega
    have hij_val : i.1 < j.1 := hij
    have hj_bound : j.1 < m + 2 := j.2
    have hj_ne' : j.1 ≠ m + 1 := by simpa using hj_ne
    have hi_lt : i.1 < m := by omega
    have hi_eq : i = deltaEmbed m ⟨i.1, hi_lt⟩ := Fin.ext rfl
    rcases eq_deltaEmbed_or_top j with ⟨v, rfl⟩ | rfl | rfl
    · rw [hi_eq] at hdom
      exact not_isDominatingPair_deltaEmbed hm ⟨i.1, hi_lt⟩ v hdom
    · rw [hi_eq] at hdom
      exact not_isDominatingPair_deltaLowerTop hm hm3 ⟨i.1, hi_lt⟩ hdom
    · apply hj_ne'
      simp [deltaUpperTop_val]
  · have hi_ne : i.1 ≠ n - 1 := by
      have hij_val : i.1 < j.1 := hij
      have hj_bound : j.1 < n := j.2
      omega
    have hj_eq : (⟨n - 1, by omega⟩ : Fin n) = j := Fin.ext hj.symm
    rw [← hj_eq]
    exact deltaTournament_isDominatingPair_top hn (by omega) i hi_ne

/-- Unordered characterization of dominating pairs in $\Delta_n$: for odd $n > 3$ and vertices
$i, j \in [n]_0$, $\{i, j\}$ is a dominating pair in $\Delta_n$ if and only if $i \neq j$ and at
least one of $i, j$ equals $n - 1$. -/
theorem lemma_triangle_domipairs_unordered {n : ℕ} (hn : Odd n) (hn3 : 3 < n) (i j : Fin n) :
    IsDominatingPair (deltaTournament n) i j ↔ i ≠ j ∧ (i.1 = n - 1 ∨ j.1 = n - 1) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [lemma_triangle_domipairs hn hn3 hij]
    have hi_ne : i.1 ≠ n - 1 := by
      have hij_val : i.1 < j.1 := hij
      have hj_bound : j.1 < n := j.2
      omega
    simp [hij.ne, hi_ne]
  · simp
  · rw [isDominatingPair_comm, lemma_triangle_domipairs hn hn3 hji]
    have hj_ne : j.1 ≠ n - 1 := by
      have hji_val : j.1 < i.1 := hji
      have hi_bound : i.1 < n := i.2
      omega
    simp [hji.ne', hj_ne]

end TriangleDomipairs

/-! ### 2. Adversary Digraphs $C$ and $C_{i, j}$ -/

section AdversaryDigraphs

/-- The $2n$-vertex adversary digraph $C$ built on $[2n]_0 = A \sqcup A'$, inducing `A` on
`u, v < n`, inducing `deltaTournament n` on `u, v ≥ n`, directing `u → (2 * n - 1)` for every
`u < n`, and having no arcs from `u ≥ n` to `v < n`. -/
def kingConstructC {n : ℕ} (A : Digraph (Fin n)) : Digraph (Fin (2 * n)) where
  Adj u v :=
    if hu : u.1 < n then
      if hv : v.1 < n then A.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
      else v.1 = 2 * n - 1
    else
      if hv : v.1 < n then False
      else (deltaTournament n).Adj ⟨u.1 - n, by omega⟩ ⟨v.1 - n, by omega⟩

/-- Definitional unfolding of `kingConstructC`. -/
lemma kingConstructC_def {n : ℕ} (A : Digraph (Fin n)) :
    kingConstructC A =
      ⟨fun u v ↦
        if hu : u.1 < n then
          if hv : v.1 < n then A.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
          else v.1 = 2 * n - 1
        else
          if hv : v.1 < n then False
          else (deltaTournament n).Adj ⟨u.1 - n, by omega⟩ ⟨v.1 - n, by omega⟩⟩ := rfl

/-- Adjacency characterization of `kingConstructC A`. -/
@[simp, grind =]
theorem kingConstructC_adj {n : ℕ} (A : Digraph (Fin n)) (u v : Fin (2 * n)) :
    (kingConstructC A).Adj u v ↔
      if hu : u.1 < n then
        if hv : v.1 < n then A.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
        else v.1 = 2 * n - 1
      else
        if hv : v.1 < n then False
        else (deltaTournament n).Adj ⟨u.1 - n, by omega⟩ ⟨v.1 - n, by omega⟩ := Iff.rfl

/-- Decidable adjacency instance for `kingConstructC A` when `A.Adj` is decidable. -/
instance instDecidableRelKingConstructCAdj {n : ℕ} (A : Digraph (Fin n))
    [DecidableRel A.Adj] : DecidableRel (kingConstructC A).Adj :=
  fun u v ↦ by
    dsimp only [kingConstructC]
    infer_instance

/-- Adjacency in `kingConstructC A` between two vertices in the lower block `< n`. -/
theorem kingConstructC_adj_of_lt_lt {n : ℕ} (A : Digraph (Fin n)) {u v : Fin (2 * n)}
    (hu : u.1 < n) (hv : v.1 < n) :
    (kingConstructC A).Adj u v ↔ A.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  rw [kingConstructC_adj]
  split_ifs
  rfl

/-- Adjacency in `kingConstructC A` from the lower block `< n` to the upper block `≥ n`. -/
theorem kingConstructC_adj_of_lt_ge {n : ℕ} (A : Digraph (Fin n)) {u v : Fin (2 * n)}
    (hu : u.1 < n) (hv : n ≤ v.1) :
    (kingConstructC A).Adj u v ↔ v.1 = 2 * n - 1 := by
  have hnv : ¬ v.1 < n := not_lt.mpr hv
  rw [kingConstructC_adj]
  split_ifs
  rfl

/-- Adjacency in `kingConstructC A` from the upper block `≥ n` to the lower block `< n`. -/
theorem kingConstructC_adj_of_ge_lt {n : ℕ} (A : Digraph (Fin n)) {u v : Fin (2 * n)}
    (hu : n ≤ u.1) (hv : v.1 < n) :
    ¬ (kingConstructC A).Adj u v := by
  have hnu : ¬ u.1 < n := not_lt.mpr hu
  rw [kingConstructC_adj]
  split_ifs
  exact id

/-- Adjacency in `kingConstructC A` within the upper block `≥ n`. -/
theorem kingConstructC_adj_of_ge_ge {n : ℕ} (A : Digraph (Fin n)) {u v : Fin (2 * n)}
    (hu : n ≤ u.1) (hv : n ≤ v.1) :
    (kingConstructC A).Adj u v ↔
      (deltaTournament n).Adj ⟨u.1 - n, by omega⟩ ⟨v.1 - n, by omega⟩ := by
  have hnu : ¬ u.1 < n := not_lt.mpr hu
  have hnv : ¬ v.1 < n := not_lt.mpr hv
  rw [kingConstructC_adj]
  split_ifs
  rfl

/-- The perturbed $2n$-vertex digraph $C_{i, j}$ obtained from `kingConstructC A` by adding the
single directed arc `⟨i.1, _⟩ → ⟨n + j.1, _⟩` for `i : Fin n` and `j : Fin (n - 1)`. -/
def kingConstructCAdd {n : ℕ} (A : Digraph (Fin n)) (i : Fin n) (j : Fin (n - 1)) :
    Digraph (Fin (2 * n)) where
  Adj u v := (kingConstructC A).Adj u v ∨ (u.1 = i.1 ∧ v.1 = n + j.1)

/-- Definitional unfolding of `kingConstructCAdd`. -/
lemma kingConstructCAdd_def {n : ℕ} (A : Digraph (Fin n)) (i : Fin n) (j : Fin (n - 1)) :
    kingConstructCAdd A i j =
      ⟨fun u v ↦ (kingConstructC A).Adj u v ∨ (u.1 = i.1 ∧ v.1 = n + j.1)⟩ := rfl

/-- Adjacency characterization of `kingConstructCAdd A i j`. -/
@[simp, grind =]
theorem kingConstructCAdd_adj {n : ℕ} (A : Digraph (Fin n)) (i : Fin n) (j : Fin (n - 1))
    (u v : Fin (2 * n)) :
    (kingConstructCAdd A i j).Adj u v ↔
      (kingConstructC A).Adj u v ∨ (u.1 = i.1 ∧ v.1 = n + j.1) := Iff.rfl

/-- Decidable adjacency instance for `kingConstructCAdd A i j` when `A.Adj` is decidable. -/
instance instDecidableRelKingConstructCAddAdj {n : ℕ} (A : Digraph (Fin n))
    (i : Fin n) (j : Fin (n - 1)) [DecidableRel A.Adj] :
    DecidableRel (kingConstructCAdd A i j).Adj :=
  fun u v ↦ by
    dsimp only [kingConstructCAdd]
    infer_instance

/-- Every arc of `kingConstructC A` is present in `kingConstructCAdd A i j`. -/
theorem kingConstructC_le_kingConstructCAdd {n : ℕ} (A : Digraph (Fin n))
    (i : Fin n) (j : Fin (n - 1)) :
    kingConstructC A ≤ kingConstructCAdd A i j :=
  fun _ _ h ↦ .inl h

/-- For $n \ge 3$ and any $n$-vertex digraph $A$, the adversary digraph `kingConstructC A` has
no king. -/
theorem not_isKing_kingConstructC {n : ℕ} (hn3 : 3 ≤ n) (A : Digraph (Fin n))
    (v : Fin (2 * n)) : ¬ (kingConstructC A).IsKing v := by
  intro hv
  by_cases hvn : v.1 < n
  · let w : Fin (2 * n) := ⟨2 * n - 2, by omega⟩
    have hw_ge : n ≤ w.1 := by dsimp [w]; omega
    rcases hv w with heq | hadj | ⟨u, hvu, huw⟩
    · have hval : w.1 = v.1 := congrArg Fin.val heq
      dsimp [w] at hval
      omega
    · rw [kingConstructC_adj_of_lt_ge A hvn hw_ge] at hadj
      dsimp [w] at hadj
      omega
    · by_cases hun : u.1 < n
      · rw [kingConstructC_adj_of_lt_ge A hun hw_ge] at huw
        dsimp [w] at huw
        omega
      · have hu_ge : n ≤ u.1 := not_lt.mp hun
        rw [kingConstructC_adj_of_lt_ge A hvn hu_ge] at hvu
        rw [kingConstructC_adj_of_ge_ge A hu_ge hw_ge] at huw
        let u' : Fin n := ⟨u.1 - n, by omega⟩
        let w' : Fin n := ⟨w.1 - n, by omega⟩
        have hgt : w' < u' := by
          rw [Fin.lt_def]
          dsimp [u', w', w]
          omega
        change (deltaTournament n).Adj u' w' at huw
        rw [deltaTournament_adj_of_gt hgt] at huw
        apply huw
        right
        dsimp [u', w', w]
        omega
  · have hv_ge : n ≤ v.1 := not_lt.mp hvn
    let w : Fin (2 * n) := ⟨0, by omega⟩
    have hw_lt : w.1 < n := by dsimp [w]; omega
    rcases hv w with heq | hadj | ⟨u, hvu, huw⟩
    · have hval : w.1 = v.1 := congrArg Fin.val heq
      dsimp [w] at hval
      omega
    · exact kingConstructC_adj_of_ge_lt A hv_ge hw_lt hadj
    · by_cases hun : u.1 < n
      · exact kingConstructC_adj_of_ge_lt A hv_ge hun hvu
      · exact kingConstructC_adj_of_ge_lt A (not_lt.mp hun) hw_lt huw

/-- For odd $n \ge 3$ and any balanced tournament $A$ on `Fin n`, vertex `⟨i.1, _⟩` is a king in
`kingConstructCAdd A i j`. -/
theorem isKing_kingConstructCAdd {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    {A : Digraph (Fin n)} (hA : IsBalancedTournament A) (i : Fin n) (j : Fin (n - 1)) :
    (kingConstructCAdd A i j).IsKing ⟨i.1, by omega⟩ := by
  let i₀ : Fin (2 * n) := ⟨i.1, by omega⟩
  have hi₀_lt : i₀.1 < n := i.2
  intro w
  by_cases hwn : w.1 < n
  · let w' : Fin n := ⟨w.1, hwn⟩
    rcases hA.isKing i w' with heq | hadj | ⟨u', hiu, huw⟩
    · have hval : w'.1 = i.1 := congrArg Fin.val heq
      exact .inl (Fin.ext hval)
    · refine .inr (.inl (.inl ?_))
      exact (kingConstructC_adj_of_lt_lt A hi₀_lt hwn).mpr hadj
    · let u₀ : Fin (2 * n) := ⟨u'.1, by omega⟩
      have hu₀_lt : u₀.1 < n := u'.2
      refine .inr (.inr ⟨u₀, .inl ?_, .inl ?_⟩)
      · exact (kingConstructC_adj_of_lt_lt A hi₀_lt hu₀_lt).mpr hiu
      · exact (kingConstructC_adj_of_lt_lt A hu₀_lt hwn).mpr huw
  · have hw_ge : n ≤ w.1 := not_lt.mp hwn
    let j' : Fin n := ⟨j.1, by omega⟩
    let top' : Fin n := ⟨n - 1, by omega⟩
    let w' : Fin n := ⟨w.1 - n, by omega⟩
    have hj_ne : j'.1 ≠ n - 1 := by
      dsimp [j']
      omega
    have hdom := deltaTournament_isDominatingPair_top hn hn3 j' hj_ne
    rw [isDominatingPair_iff] at hdom
    by_cases hw_top : w' = top'
    · refine .inr (.inl (.inl ?_))
      rw [kingConstructC_adj_of_lt_ge A hi₀_lt hw_ge]
      have hval : w'.1 = top'.1 := congrArg Fin.val hw_top
      dsimp [w', top'] at hval
      omega
    · by_cases hw_j : w' = j'
      · refine .inr (.inl (.inr ⟨rfl, ?_⟩))
        have hval : w'.1 = j'.1 := congrArg Fin.val hw_j
        dsimp [w', j'] at hval
        omega
      · rcases hdom.2 w' hw_j hw_top with hjw | htopw
        · let u₀ : Fin (2 * n) := ⟨n + j.1, by omega⟩
          have hu₀_ge : n ≤ u₀.1 := by dsimp [u₀]; omega
          refine .inr (.inr ⟨u₀, .inr ⟨rfl, rfl⟩, .inl ?_⟩)
          rw [kingConstructC_adj_of_ge_ge A hu₀_ge hw_ge]
          have hu'_eq : (⟨u₀.1 - n, by omega⟩ : Fin n) = j' := Fin.ext (by dsimp [u₀, j']; omega)
          rw [hu'_eq]
          exact hjw
        · let u₀ : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
          have hu₀_ge : n ≤ u₀.1 := by dsimp [u₀]; omega
          refine .inr (.inr ⟨u₀, .inl ?_, .inl ?_⟩)
          · rw [kingConstructC_adj_of_lt_ge A hi₀_lt hu₀_ge]
          · rw [kingConstructC_adj_of_ge_ge A hu₀_ge hw_ge]
            have hu'_eq : (⟨u₀.1 - n, by omega⟩ : Fin n) = top' :=
              Fin.ext (by dsimp [u₀, top']; omega)
            rw [hu'_eq]
            exact htopw

/-- The added slot `(⟨i.1, _⟩, ⟨n + j.1, _⟩)` is not an arc of `kingConstructC A` for `1 ≤ n`. -/
theorem not_kingConstructC_adj_addSlot {n : ℕ} (hn : 1 ≤ n) (A : Digraph (Fin n))
    (i : Fin n) (j : Fin (n - 1)) :
    ¬ (kingConstructC A).Adj ⟨i.1, by omega⟩ ⟨n + j.1, by omega⟩ := by
  rw [kingConstructC_adj_of_lt_ge A i.2 (by dsimp; omega)]
  dsimp only
  omega

/-- The added slot `(⟨i.1, _⟩, ⟨n + j.1, _⟩)` is an arc of `kingConstructCAdd A i j`. -/
theorem kingConstructCAdd_adj_addSlot {n : ℕ} (A : Digraph (Fin n))
    (i : Fin n) (j : Fin (n - 1)) :
    (kingConstructCAdd A i j).Adj ⟨i.1, by omega⟩ ⟨n + j.1, by omega⟩ :=
  .inr ⟨rfl, rfl⟩

/-- For `1 ≤ n`, the bitstring of `kingConstructC A` differs from that of `kingConstructCAdd A i j`
for every `(i, j) : Fin n × Fin (n - 1)`. -/
theorem bitsOfDigraph_kingConstructC_ne_kingConstructCAdd {n : ℕ} (hn : 1 ≤ n)
    (A : Digraph (Fin n)) (i : Fin n) (j : Fin (n - 1)) :
    bitsOfDigraph (kingConstructC A) ≠ bitsOfDigraph (kingConstructCAdd A i j) := by
  intro h
  let p : Fin (2 * n) × Fin (2 * n) := (⟨i.1, by omega⟩, ⟨n + j.1, by omega⟩)
  have hp : bitsOfDigraph (kingConstructC A) p = bitsOfDigraph (kingConstructCAdd A i j) p :=
    congr_fun h p
  have htrue : bitsOfDigraph (kingConstructCAdd A i j) p = true :=
    (bitsOfDigraph_eq_true_iff _ p.1 p.2).mpr (kingConstructCAdd_adj_addSlot A i j)
  rw [htrue, bitsOfDigraph_eq_true_iff] at hp
  exact not_kingConstructC_adj_addSlot hn A i j hp

/-- For `1 ≤ n`, the bitstrings of `kingConstructCAdd A i j` are pairwise distinct across all
`(i, j) : Fin n × Fin (n - 1)`. -/
theorem bitsOfDigraph_kingConstructCAdd_injective {n : ℕ} (hn : 1 ≤ n) (A : Digraph (Fin n)) :
    Function.Injective
      (fun p : Fin n × Fin (n - 1) ↦ bitsOfDigraph (kingConstructCAdd A p.1 p.2)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  let q : Fin (2 * n) × Fin (2 * n) := (⟨i₁.1, by omega⟩, ⟨n + j₁.1, by omega⟩)
  have hq : bitsOfDigraph (kingConstructCAdd A i₁ j₁) q =
      bitsOfDigraph (kingConstructCAdd A i₂ j₂) q := congr_fun h q
  have htrue : bitsOfDigraph (kingConstructCAdd A i₁ j₁) q = true :=
    (bitsOfDigraph_eq_true_iff _ q.1 q.2).mpr (kingConstructCAdd_adj_addSlot A i₁ j₁)
  rw [htrue, eq_comm, bitsOfDigraph_eq_true_iff, kingConstructCAdd_adj] at hq
  rcases hq with hbase | ⟨hi_eq, hj_eq⟩
  · exact False.elim (not_kingConstructC_adj_addSlot hn A i₁ j₁ hbase)
  · dsimp only [q] at hi_eq hj_eq
    have hi : i₁ = i₂ := Fin.ext hi_eq
    have hj : j₁ = j₂ := Fin.ext (by omega)
    exact Prod.ext hi hj

end AdversaryDigraphs

/-! ### 3. Hard Distribution $\mu$ and Yao Distributional Lower Bound -/

section HardDistribution

/-- The hard input distribution $\mu$ on $2n$-vertex digraph bitstrings, assigning probability
$1/2$ to `kingConstructC (deltaTournament n)`, probability $1 / (2n(n - 1))$ to each
`kingConstructCAdd (deltaTournament n) i j` for `(i, j) : Fin n × Fin (n - 1)`, and $0$ elsewhere.
-/
noncomputable def kingHardDist (n : ℕ) (x : Fin (2 * n) × Fin (2 * n) → Bool) : ℝ := by
  classical
  exact if x = bitsOfDigraph (kingConstructC (deltaTournament n)) then (1 / 2 : ℝ)
    else if ∃ p : Fin n × Fin (n - 1),
        x = bitsOfDigraph (kingConstructCAdd (deltaTournament n) p.1 p.2) then
      1 / (2 * (n : ℝ) * ((n : ℝ) - 1))
    else 0

/-- Definitional unfolding of `kingHardDist`. -/
lemma kingHardDist_def (n : ℕ) (x : Fin (2 * n) × Fin (2 * n) → Bool) :
    kingHardDist n x =
      by
        classical
        exact if x = bitsOfDigraph (kingConstructC (deltaTournament n)) then (1 / 2 : ℝ)
          else if ∃ p : Fin n × Fin (n - 1),
              x = bitsOfDigraph (kingConstructCAdd (deltaTournament n) p.1 p.2) then
            1 / (2 * (n : ℝ) * ((n : ℝ) - 1))
          else 0 := rfl

/-- Every entry of `kingHardDist n` is non-negative for `3 ≤ n`. -/
theorem kingHardDist_nonneg {n : ℕ} (hn3 : 3 ≤ n) (x : Fin (2 * n) × Fin (2 * n) → Bool) :
    0 ≤ kingHardDist n x := by
  classical
  rw [kingHardDist_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  split_ifs
  · norm_num
  · positivity
  · exact le_rfl

/-- `kingHardDist n` assigns probability `1 / 2` to `kingConstructC (deltaTournament n)`. -/
theorem kingHardDist_base (n : ℕ) :
    kingHardDist n (bitsOfDigraph (kingConstructC (deltaTournament n))) = 1 / 2 := by
  classical
  rw [kingHardDist_def]
  simp

/-- For `1 ≤ n`, `kingHardDist n` assigns probability `1 / (2 * n * (n - 1))` to each
`kingConstructCAdd (deltaTournament n) i j`. -/
theorem kingHardDist_add {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (j : Fin (n - 1)) :
    kingHardDist n (bitsOfDigraph (kingConstructCAdd (deltaTournament n) i j)) =
      1 / (2 * (n : ℝ) * ((n : ℝ) - 1)) := by
  classical
  rw [kingHardDist_def]
  have hne : bitsOfDigraph (kingConstructCAdd (deltaTournament n) i j) ≠
      bitsOfDigraph (kingConstructC (deltaTournament n)) :=
    (bitsOfDigraph_kingConstructC_ne_kingConstructCAdd hn (deltaTournament n) i j).symm
  split_ifs with h1 h2
  · exact False.elim (hne h1)
  · rfl
  · exact False.elim (h2 ⟨(i, j), rfl⟩)

/-- `kingHardDist n` assigns `0` outside the support `{C} ∪ {C_{i, j}}`. -/
theorem kingHardDist_eq_zero_of_not_mem (n : ℕ) (x : Fin (2 * n) × Fin (2 * n) → Bool)
    (h0 : x ≠ bitsOfDigraph (kingConstructC (deltaTournament n)))
    (h1 : ¬ ∃ p : Fin n × Fin (n - 1),
      x = bitsOfDigraph (kingConstructCAdd (deltaTournament n) p.1 p.2)) :
    kingHardDist n x = 0 := by
  classical
  rw [kingHardDist_def]
  by_cases h1' : x = bitsOfDigraph (kingConstructC (deltaTournament n))
  · exact False.elim (h0 h1')
  · by_cases h2' : ∃ p : Fin n × Fin (n - 1),
        x = bitsOfDigraph (kingConstructCAdd (deltaTournament n) p.1 p.2)
    · exact False.elim (h1 h2')
    · simp [h1', h2']

/-- For `3 ≤ n`, `kingHardDist n` is a probability weight vector on
`Fin (2 * n) × Fin (2 * n) → Bool`. -/
theorem isProbVec_kingHardDist {n : ℕ} (hn3 : 3 ≤ n) :
    QueryComplexity.IsProbVec (kingHardDist n) := by
  classical
  refine ⟨kingHardDist_nonneg hn3, ?_⟩
  let x₀ : Fin (2 * n) × Fin (2 * n) → Bool :=
    bitsOfDigraph (kingConstructC (deltaTournament n))
  let f : Fin n × Fin (n - 1) → (Fin (2 * n) × Fin (2 * n) → Bool) :=
    fun p ↦ bitsOfDigraph (kingConstructCAdd (deltaTournament n) p.1 p.2)
  let supp : Finset (Fin (2 * n) × Fin (2 * n) → Bool) := insert x₀ (Finset.univ.image f)
  have hsum_supp :
      (∑ x : Fin (2 * n) × Fin (2 * n) → Bool, kingHardDist n x) =
        ∑ x ∈ supp, kingHardDist n x := by
    symm
    refine Finset.sum_subset (Finset.subset_univ supp) fun x _ hx ↦ ?_
    simp only [supp, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or] at hx
    exact kingHardDist_eq_zero_of_not_mem n x hx.1 fun ⟨p, hp⟩ ↦ hx.2 ⟨p, hp.symm⟩
  have hx₀_notMem : x₀ ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨⟨i, j⟩, hij⟩
    exact bitsOfDigraph_kingConstructC_ne_kingConstructCAdd (by omega)
      (deltaTournament n) i j hij.symm
  have hfinj : Function.Injective f :=
    bitsOfDigraph_kingConstructCAdd_injective (by omega) (deltaTournament n)
  rw [hsum_supp, Finset.sum_insert hx₀_notMem, kingHardDist_base n,
    Finset.sum_image (fun _ _ _ _ h ↦ hfinj h)]
  have hterm :
      (∑ p : Fin n × Fin (n - 1), kingHardDist n (f p)) =
        ((n * (n - 1) : ℕ) : ℝ) * (1 / (2 * (n : ℝ) * ((n : ℝ) - 1))) := by
    have hcongr :
        (∑ p : Fin n × Fin (n - 1), kingHardDist n (f p)) =
          ∑ _p : Fin n × Fin (n - 1), (1 / (2 * (n : ℝ) * ((n : ℝ) - 1))) :=
      Finset.sum_congr rfl fun p _ ↦ kingHardDist_add (by omega) p.1 p.2
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hterm, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hn_ne : (n : ℝ) ≠ 0 := by
    have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  field_simp [hn_ne, hn1_ne]
  ring

/-- Distributional lower bound under `kingHardDist n`: for odd $n \ge 3$, every deterministic
decision tree of depth $< n(n - 1) / 3$ incurs error strictly greater than $1/3$ on
`existKingRel (2 * n)` with respect to `kingHardDist n`. -/
theorem one_third_lt_distError_kingHardDist {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (T : QueryComplexity.DTree (Fin (2 * n) × Fin (2 * n)) Bool Bool)
    (hT : 3 * T.depth < n * (n - 1)) :
    (1 / 3 : ℝ) < T.distError (kingHardDist n) (existKingRel (2 * n)) := by
  classical
  let x₀ : Fin (2 * n) × Fin (2 * n) → Bool :=
    bitsOfDigraph (kingConstructC (deltaTournament n))
  let f : Fin n × Fin (n - 1) → (Fin (2 * n) × Fin (2 * n) → Bool) :=
    fun p ↦ bitsOfDigraph (kingConstructCAdd (deltaTournament n) p.1 p.2)
  let errTerm : (Fin (2 * n) × Fin (2 * n) → Bool) → ℝ :=
    fun x ↦ if existKingRel (2 * n) x (T.eval x) then 0 else kingHardDist n x
  have herr_eq : T.distError (kingHardDist n) (existKingRel (2 * n)) = ∑ x, errTerm x :=
    QueryComplexity.DTree.distError_eq_sum_ite T (kingHardDist n) (existKingRel (2 * n))
  have herr_nonneg : ∀ x, 0 ≤ errTerm x := by
    intro x
    dsimp [errTerm]
    split_ifs
    · exact le_rfl
    · exact kingHardDist_nonneg hn3 x
  rw [herr_eq]
  cases hb : T.eval x₀
  · let Q : Finset (Fin (2 * n) × Fin (2 * n)) := T.queriedSet x₀
    let φ : Fin n × Fin (n - 1) → Fin (2 * n) × Fin (2 * n) :=
      fun p ↦ (⟨p.1.1, by omega⟩, ⟨n + p.2.1, by omega⟩)
    have hφ_inj : Function.Injective φ := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      have h1 : (φ (i₁, j₁)).1.1 = (φ (i₂, j₂)).1.1 := congrArg (fun q ↦ q.1.1) h
      have h2 : (φ (i₁, j₁)).2.1 = (φ (i₂, j₂)).2.1 := congrArg (fun q ↦ q.2.1) h
      change i₁.1 = i₂.1 at h1
      change n + j₁.1 = n + j₂.1 at h2
      exact Prod.ext (Fin.ext h1) (Fin.ext (Nat.add_left_cancel h2))
    have hagree : ∀ (p : Fin n × Fin (n - 1)) (q : Fin (2 * n) × Fin (2 * n)),
        q ≠ φ p → f p q = x₀ q := by
      intro p q hq_ne
      apply Bool.eq_iff_iff.mpr
      dsimp only [f, x₀]
      rw [bitsOfDigraph_eq_true_iff, bitsOfDigraph_eq_true_iff, kingConstructCAdd_adj]
      refine ⟨fun h ↦ h.resolve_right ?_, .inl⟩
      rintro ⟨hq1, hq2⟩
      apply hq_ne
      exact Prod.ext (Fin.ext hq1) (Fin.ext hq2)
    let U : Finset (Fin n × Fin (n - 1)) := Finset.univ.filter (fun p ↦ φ p ∉ Q)
    let U' : Finset (Fin n × Fin (n - 1)) := Finset.univ.filter (fun p ↦ φ p ∈ Q)
    have hcard_split : U'.card + U.card = n * (n - 1) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n × Fin (n - 1)))) (fun p ↦ φ p ∈ Q)
      simpa [U', U, Fintype.card_prod] using h
    have hU'_le : U'.card ≤ T.depth := by
      have himg_sub : U'.image φ ⊆ Q := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact (Finset.mem_filter.mp hp).2
      calc
        U'.card = (U'.image φ).card :=
          (Finset.card_image_of_injective U' hφ_inj).symm
        _ ≤ Q.card := Finset.card_le_card himg_sub
        _ ≤ T.depth := T.card_queriedSet_le_depth x₀
    have hU_mul : 2 * (n * (n - 1)) < 3 * U.card := by omega
    have hfinj : Function.Injective f :=
      bitsOfDigraph_kingConstructCAdd_injective (by omega) (deltaTournament n)
    have hsub_le : (∑ x ∈ U.image f, errTerm x) ≤ ∑ x, errTerm x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ herr_nonneg x
    have himg_eq :
        (∑ x ∈ U.image f, errTerm x) =
          (U.card : ℝ) * (1 / (2 * (n : ℝ) * ((n : ℝ) - 1))) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hfinj h)]
      have hcongr :
          (∑ p ∈ U, errTerm (f p)) =
            ∑ _p ∈ U, (1 / (2 * (n : ℝ) * ((n : ℝ) - 1))) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_notMem : φ p ∉ Q := (Finset.mem_filter.mp hp).2
        have heval_p : T.eval (f p) = false := by
          rw [← hb]
          exact T.eval_eq_of_eqOn_queriedSet fun q hq ↦
            hagree p q fun heq ↦ hp_notMem (heq ▸ hq)
        have hnot_rel : ¬ existKingRel (2 * n) (f p) (T.eval (f p)) := by
          rw [heval_p, existKingRel_false_iff, not_not, mem_kingLang_iff_exists_isKing]
          refine ⟨⟨p.1.1, by omega⟩, ?_⟩
          dsimp only [f]
          rw [digraphOfBits_bitsOfDigraph]
          exact isKing_kingConstructCAdd hn hn3 (lemma_triangle_balanced hn) p.1 p.2
        dsimp only [errTerm]
        rw [ite_eq_right (fun h ↦ False.elim (hnot_rel h))]
        exact kingHardDist_add (by omega) p.1 p.2
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hden_pos : (0 : ℝ) < 2 * (n : ℝ) * ((n : ℝ) - 1) := by
      have hn_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have h1 : (0 : ℝ) < (n : ℝ) := by linarith
      have h2 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hprod : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos h1 h2
      linarith
    have hU_real : 2 * ((n : ℝ) * ((n : ℝ) - 1)) < 3 * (U.card : ℝ) := by
      have hcast : ((2 * (n * (n - 1)) : ℕ) : ℝ) < ((3 * U.card : ℕ) : ℝ) := by
        exact_mod_cast hU_mul
      simpa [Nat.cast_sub (by omega : 1 ≤ n)] using hcast
    have hlt_third : (1 / 3 : ℝ) < (U.card : ℝ) * (1 / (2 * (n : ℝ) * ((n : ℝ) - 1))) := by
      rw [mul_one_div, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden_pos]
      linarith
    exact hlt_third.trans_le (himg_eq ▸ hsub_le)
  · have hnot_rel : ¬ existKingRel (2 * n) x₀ (T.eval x₀) := by
      rw [hb, existKingRel_true_iff, mem_kingLang_iff_exists_isKing]
      rintro ⟨v, hv⟩
      dsimp only [x₀] at hv
      rw [digraphOfBits_bitsOfDigraph] at hv
      exact not_isKing_kingConstructC hn3 (deltaTournament n) v hv
    have hx₀_err : errTerm x₀ = 1 / 2 := by
      dsimp only [errTerm]
      rw [ite_eq_right (fun h ↦ False.elim (hnot_rel h))]
      exact kingHardDist_base n
    have hx₀_le : errTerm x₀ ≤ ∑ x, errTerm x :=
      Finset.single_le_sum (fun x _ ↦ herr_nonneg x) (Finset.mem_univ x₀)
    linarith

/-- Specialization of `one_third_lt_distError_kingHardDist` to deterministic decision trees of
depth `< n ^ 2 / 100` for odd $n \ge 3$. -/
theorem one_third_lt_distError_kingHardDist_of_lt_sq_div {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (T : QueryComplexity.DTree (Fin (2 * n) × Fin (2 * n)) Bool Bool)
    (hT : T.depth < n ^ 2 / 100) :
    (1 / 3 : ℝ) < T.distError (kingHardDist n) (existKingRel (2 * n)) := by
  refine one_third_lt_distError_kingHardDist hn hn3 T ?_
  by_cases hn11 : n < 11
  · have hzero : n ^ 2 / 100 = 0 := by
      have hodd : n % 2 = 1 := Nat.odd_iff.mp hn
      have hle : n ≤ 9 := by omega
      have hsq : n ^ 2 < 100 := by
        calc
          n ^ 2 = n * n := sq n
          _ ≤ 9 * 9 := Nat.mul_le_mul hle hle
          _ < 100 := by norm_num
      exact Nat.div_eq_of_lt hsq
    omega
  · have hge : 11 ≤ n := by omega
    have hmul : 3 * T.depth < n * (n - 1) := by
      have hdiv : 100 * (n ^ 2 / 100) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 100
      have hquad : 3 * n ^ 2 < 100 * (n * (n - 1)) := by
        have hsub : n * (n - 1) = n ^ 2 - n := by
          rw [sq, Nat.mul_sub_left_distrib, mul_one]
        rw [hsub]
        zify [show n ≤ n ^ 2 by nlinarith]
        nlinarith
      omega
    exact hmul

/-- Yao distributional lower bound for $2n$-vertex digraphs: for every odd $n \ge 3$,
$n(n - 1) \le 3\,\mathrm{R}(\mathrm{EXIST\text{-}KING}_{2n})$. -/
theorem le_three_mul_randExistKingComplexity_two_mul {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    n * (n - 1) ≤ 3 * randExistKingComplexity (2 * n) := by
  let k : ℕ := (n * (n - 1) + 2) / 3
  have hk_le : k ≤ randExistKingComplexity (2 * n) := by
    rw [randExistKingComplexity_def, randQueryComplexity_def]
    refine lemma_yao_lower_bound_of_distError (by norm_num) (existKingRel_total (2 * n))
      (isProbVec_kingHardDist hn3) fun T hTd ↦ ?_
    exact one_third_lt_distError_kingHardDist hn hn3 T (by dsimp [k] at hTd; omega)
  dsimp [k] at hk_le
  omega

end HardDistribution

/-! ### 4. General-$n$ Padding Simulation, Finite-$n$ Bounds, and $\Theta(n^2)$ Complexity -/

section AsymptoticComplexity

/-- Pads an $m$-vertex digraph bitstring `x : Fin m × Fin m → Bool` to an $N$-vertex digraph
bitstring by keeping `x` on vertices `< m`, directing `u → v` whenever `u < m` and `v ≥ m`,
and placing no arcs out of vertices `≥ m`. -/
def padDigraphBits (m N : ℕ) (x : Fin m × Fin m → Bool) :
    Fin N × Fin N → Bool :=
  fun p ↦
    if hu : p.1.1 < m then
      if hv : p.2.1 < m then x (⟨p.1.1, hu⟩, ⟨p.2.1, hv⟩)
      else true
    else false

/-- Definitional unfolding of `padDigraphBits`. -/
lemma padDigraphBits_def (m N : ℕ) (x : Fin m × Fin m → Bool) :
    padDigraphBits m N x =
      fun p ↦
        if hu : p.1.1 < m then
          if hv : p.2.1 < m then x (⟨p.1.1, hu⟩, ⟨p.2.1, hv⟩)
          else true
        else false := rfl

/-- For `1 ≤ m` and `m ≤ N`, `padDigraphBits m N x` contains a king if and only if `x`
contains a king. -/
theorem padDigraphBits_mem_kingLang_iff {m N : ℕ} (hm : 1 ≤ m) (h : m ≤ N)
    (x : Fin m × Fin m → Bool) :
    padDigraphBits m N x ∈ kingLang N ↔ x ∈ kingLang m := by
  rw [mem_kingLang_iff_exists_isKing, mem_kingLang_iff_exists_isKing]
  constructor
  · rintro ⟨v, hv⟩
    have hvm : v.1 < m := by
      by_contra hv_ge
      have hvm' : m ≤ v.1 := not_lt.mp hv_ge
      let w₀ : Fin N := ⟨0, by omega⟩
      rcases hv w₀ with heq | hadj | ⟨u, hvu, huw⟩
      · have hval : w₀.1 = v.1 := congrArg Fin.val heq
        dsimp [w₀] at hval
        omega
      · rw [digraphOfBits_adj, padDigraphBits_def] at hadj
        simp [hv_ge] at hadj
      · by_cases hum : u.1 < m
        · rw [digraphOfBits_adj, padDigraphBits_def] at hvu
          simp [hv_ge] at hvu
        · rw [digraphOfBits_adj, padDigraphBits_def] at huw
          simp [hum] at huw
    refine ⟨⟨v.1, hvm⟩, fun w₀ ↦ ?_⟩
    let w : Fin N := ⟨w₀.1, by omega⟩
    have hwm : w.1 < m := w₀.2
    rcases hv w with heq | hadj | ⟨u, hvu, huw⟩
    · have hval : w.1 = v.1 := congrArg Fin.val heq
      exact .inl (Fin.ext hval)
    · refine .inr (.inl ?_)
      rw [digraphOfBits_adj]
      rw [digraphOfBits_adj, padDigraphBits_def] at hadj
      simpa [hvm, hwm] using hadj
    · have hum : u.1 < m := by
        by_contra hu_ge
        rw [digraphOfBits_adj, padDigraphBits_def] at huw
        simp [hu_ge] at huw
      refine .inr (.inr ⟨⟨u.1, hum⟩, ?_, ?_⟩)
      · rw [digraphOfBits_adj]
        rw [digraphOfBits_adj, padDigraphBits_def] at hvu
        simpa [hvm, hum] using hvu
      · rw [digraphOfBits_adj]
        rw [digraphOfBits_adj, padDigraphBits_def] at huw
        simpa [hum, hwm] using huw
  · rintro ⟨v₀, hv₀⟩
    let v : Fin N := ⟨v₀.1, by omega⟩
    have hvm : v.1 < m := v₀.2
    refine ⟨v, fun w ↦ ?_⟩
    by_cases hwm : w.1 < m
    · rcases hv₀ ⟨w.1, hwm⟩ with heq | hadj | ⟨u₀, hvu, huw⟩
      · have hval : (⟨w.1, hwm⟩ : Fin m).1 = v₀.1 := congrArg Fin.val heq
        exact .inl (Fin.ext hval)
      · refine .inr (.inl ?_)
        rw [digraphOfBits_adj, padDigraphBits_def]
        simpa [hvm, hwm] using hadj
      · let u : Fin N := ⟨u₀.1, by omega⟩
        have hum : u.1 < m := u₀.2
        refine .inr (.inr ⟨u, ?_, ?_⟩)
        · rw [digraphOfBits_adj, padDigraphBits_def]
          simpa [hvm, hum] using hvu
        · rw [digraphOfBits_adj, padDigraphBits_def]
          simpa [hum, hwm] using huw
    · refine .inr (.inl ?_)
      rw [digraphOfBits_adj, padDigraphBits_def]
      simp [hvm, hwm]

private lemma padDigraphBits_hquery (m N : ℕ) (p : Fin N × Fin N) :
    (∃ i : Fin m × Fin m, ∀ x : Fin m × Fin m → Bool, padDigraphBits m N x p = x i) ∨
      (∃ a : Bool, ∀ x : Fin m × Fin m → Bool, padDigraphBits m N x p = a) := by
  by_cases hu : p.1.1 < m
  · by_cases hv : p.2.1 < m
    · refine .inl ⟨(⟨p.1.1, hu⟩, ⟨p.2.1, hv⟩), fun x ↦ ?_⟩
      simp [padDigraphBits_def, hu, hv]
    · refine .inr ⟨true, fun x ↦ ?_⟩
      simp [padDigraphBits_def, hu, hv]
  · refine .inr ⟨false, fun x ↦ ?_⟩
    simp [padDigraphBits_def, hu]

/-- Monotonicity of `randExistKingComplexity` in the number of vertices for `1 ≤ m ≤ N`. -/
theorem randExistKingComplexity_mono {m N : ℕ} (hm : 1 ≤ m) (h : m ≤ N) :
    randExistKingComplexity m ≤ randExistKingComplexity N := by
  rw [randExistKingComplexity_def, randExistKingComplexity_def,
    randQueryComplexity_def, randQueryComplexity_def]
  exact QueryComplexity.le_relQueryComplexity_of_simulation_of_total (by norm_num)
    (padDigraphBits m N) id
    (fun x b hb ↦ by
      rw [existKingRel_iff, padDigraphBits_mem_kingLang_iff hm h] at hb
      exact hb)
    (padDigraphBits_hquery m N) (existKingRel_total N)

/-- Monotonicity of `detExistKingComplexity` in the number of vertices for `1 ≤ m ≤ N`. -/
theorem detExistKingComplexity_mono {m N : ℕ} (hm : 1 ≤ m) (h : m ≤ N) :
    detExistKingComplexity m ≤ detExistKingComplexity N := by
  rw [detExistKingComplexity_def, detExistKingComplexity_def,
    detQueryComplexity_def, detQueryComplexity_def]
  exact QueryComplexity.DTree.le_relQueryComplexity_of_simulation_of_total
    (padDigraphBits m N) id
    (fun x b hb ↦ by
      rw [existKingRel_iff, padDigraphBits_mem_kingLang_iff hm h] at hb
      exact hb)
    (padDigraphBits_hquery m N) (existKingRel_total N)

/-- On $1$-vertex digraphs, deterministic king-existence query complexity is $0$. -/
theorem detExistKingComplexity_one : detExistKingComplexity 1 = 0 := by
  rw [detExistKingComplexity_def, detQueryComplexity_def]
  refine QueryComplexity.DTree.relQueryComplexity_eq_zero_of_const true fun x ↦ ?_
  rw [existKingRel_true_iff, mem_kingLang_iff_exists_isKing]
  exact ⟨⟨0, by omega⟩, fun w ↦ .inl (Subsingleton.elim w ⟨0, by omega⟩)⟩

/-- On $1$-vertex digraphs, randomized king-existence query complexity is $0$. -/
theorem randExistKingComplexity_one : randExistKingComplexity 1 = 0 := by
  rw [randExistKingComplexity_def, randQueryComplexity_def]
  refine QueryComplexity.RandDTree.relQueryComplexity_eq_zero_of_const (by norm_num) true fun x ↦ ?_
  rw [existKingRel_true_iff, mem_kingLang_iff_exists_isKing]
  exact ⟨⟨0, by omega⟩, fun w ↦ .inl (Subsingleton.elim w ⟨0, by omega⟩)⟩

private def twoVertexKingBits : Fin 2 × Fin 2 → Bool :=
  fun p ↦ decide (p.1.1 = 0 ∧ p.2.1 = 1)

private def twoVertexNoKingBits : Fin 2 × Fin 2 → Bool :=
  fun _ ↦ false

private lemma twoVertexKingBits_mem_kingLang : twoVertexKingBits ∈ kingLang 2 := by
  rw [mem_kingLang_iff_exists_isKing]
  refine ⟨⟨0, by omega⟩, fun w ↦ ?_⟩
  by_cases hw : w.1 = 0
  · exact .inl (Fin.ext hw)
  · refine .inr (.inl ?_)
    rw [digraphOfBits_adj]
    have hw1 : w.1 = 1 := by
      have hw_lt : w.1 < 2 := w.2
      omega
    simp [twoVertexKingBits, hw1]

private lemma twoVertexNoKingBits_notMem_kingLang : twoVertexNoKingBits ∉ kingLang 2 := by
  rw [mem_kingLang_iff_exists_isKing]
  rintro ⟨v, hv⟩
  let w : Fin 2 := ⟨1 - v.1, by omega⟩
  rcases hv w with heq | hadj | ⟨u, hvu, _⟩
  · have hval : w.1 = v.1 := congrArg Fin.val heq
    have hv_lt : v.1 < 2 := v.2
    dsimp [w] at hval
    omega
  · rw [digraphOfBits_adj] at hadj
    simp [twoVertexNoKingBits] at hadj
  · rw [digraphOfBits_adj] at hvu
    simp [twoVertexNoKingBits] at hvu

private lemma twoVertexKingBits_ne_twoVertexNoKingBits :
    twoVertexKingBits ≠ twoVertexNoKingBits := by
  intro h
  have h01 := congr_fun h (⟨0, by omega⟩, ⟨1, by omega⟩)
  simp [twoVertexKingBits, twoVertexNoKingBits] at h01

private noncomputable def twoVertexHardDist (x : Fin 2 × Fin 2 → Bool) : ℝ := by
  classical
  exact if x = twoVertexKingBits ∨ x = twoVertexNoKingBits then (1 / 2 : ℝ) else 0

private lemma isProbVec_twoVertexHardDist : QueryComplexity.IsProbVec twoVertexHardDist := by
  classical
  refine ⟨fun x ↦ ?_, ?_⟩
  · dsimp only [twoVertexHardDist]
    split_ifs <;> norm_num
  · let supp : Finset (Fin 2 × Fin 2 → Bool) := {twoVertexKingBits, twoVertexNoKingBits}
    have hsum :
        (∑ x : Fin 2 × Fin 2 → Bool, twoVertexHardDist x) = ∑ x ∈ supp, twoVertexHardDist x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ supp) fun x _ hx ↦ ?_
      simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      dsimp only [twoVertexHardDist]
      rw [ite_eq_right (fun h ↦ False.elim (h.elim hx.1 hx.2))]
    rw [hsum, Finset.sum_pair twoVertexKingBits_ne_twoVertexNoKingBits]
    dsimp only [twoVertexHardDist]
    simp only [true_or, or_true, ↓reduceIte]
    norm_num

/-- On $2$-vertex digraphs, at least $1$ randomized query is required to decide king existence. -/
theorem one_le_randExistKingComplexity_two : 1 ≤ randExistKingComplexity 2 := by
  classical
  rw [randExistKingComplexity_def, randQueryComplexity_def]
  refine lemma_yao_lower_bound_of_distError (by norm_num) (existKingRel_total 2)
    isProbVec_twoVertexHardDist fun T hT ↦ ?_
  cases T with
  | leaf b =>
    let errTerm : (Fin 2 × Fin 2 → Bool) → ℝ :=
      fun x ↦ if existKingRel 2 x b then 0 else twoVertexHardDist x
    have herr_eq : (QueryComplexity.DTree.leaf b).distError twoVertexHardDist (existKingRel 2) =
        ∑ x, errTerm x :=
      QueryComplexity.DTree.distError_eq_sum_ite _ twoVertexHardDist (existKingRel 2)
    have herr_nonneg : ∀ x, 0 ≤ errTerm x := by
      intro x
      dsimp only [errTerm]
      split_ifs
      · exact le_rfl
      · exact isProbVec_twoVertexHardDist.nonneg x
    rw [herr_eq]
    cases b
    · have hnot : ¬ existKingRel 2 twoVertexKingBits false := by
        rw [existKingRel_false_iff, not_not]
        exact twoVertexKingBits_mem_kingLang
      have hterm : errTerm twoVertexKingBits = 1 / 2 := by
        dsimp only [errTerm, twoVertexHardDist]
        rw [ite_eq_right (fun h ↦ False.elim (hnot h))]
        simp
      have hle : errTerm twoVertexKingBits ≤ ∑ x, errTerm x :=
        Finset.single_le_sum (fun x _ ↦ herr_nonneg x) (Finset.mem_univ twoVertexKingBits)
      linarith
    · have hnot : ¬ existKingRel 2 twoVertexNoKingBits true := by
        rw [existKingRel_true_iff]
        exact twoVertexNoKingBits_notMem_kingLang
      have hterm : errTerm twoVertexNoKingBits = 1 / 2 := by
        dsimp only [errTerm, twoVertexHardDist]
        rw [ite_eq_right (fun h ↦ False.elim (hnot h))]
        simp
      have hle : errTerm twoVertexNoKingBits ≤ ∑ x, errTerm x :=
        Finset.single_le_sum (fun x _ ↦ herr_nonneg x) (Finset.mem_univ twoVertexNoKingBits)
      linarith
  | node i k =>
    rw [QueryComplexity.DTree.depth_node] at hT
    omega

/-- Explicit integer quadratic lower bound $n^2 \le 64\,\mathrm{R}(\mathrm{EXIST\text{-}KING}_n)$
for all $n \ge 2$. -/
theorem sq_le_sixFour_mul_randExistKingComplexity {n : ℕ} (hn : 2 ≤ n) :
    n ^ 2 ≤ 64 * randExistKingComplexity n := by
  by_cases hn6 : n < 6
  · have hmono : 1 ≤ randExistKingComplexity n :=
      one_le_randExistKingComplexity_two.trans (randExistKingComplexity_mono (by omega) hn)
    have hsq : n ^ 2 ≤ 64 := by nlinarith
    omega
  · have hn_ge : 6 ≤ n := not_lt.mp hn6
    let q : ℕ := n / 2
    let m : ℕ := if q % 2 = 1 then q else q - 1
    have hm_odd : Odd m := by
      dsimp only [m]
      split_ifs with hq
      · exact Nat.odd_iff.mpr hq
      · exact Nat.odd_iff.mpr (by dsimp [q]; omega)
    have hm3 : 3 ≤ m := by
      dsimp only [m, q]
      split_ifs <;> omega
    have h2m_le : 2 * m ≤ n := by
      dsimp only [m, q]
      split_ifs <;> omega
    have hn_le_2m : n ≤ 2 * m + 3 := by
      dsimp only [m, q]
      split_ifs <;> omega
    have hcore : m * (m - 1) ≤ 3 * randExistKingComplexity (2 * m) :=
      le_three_mul_randExistKingComplexity_two_mul hm_odd hm3
    have hmono : randExistKingComplexity (2 * m) ≤ randExistKingComplexity n :=
      randExistKingComplexity_mono (by omega) h2m_le
    have hquad : 3 * n ^ 2 ≤ 64 * (m * (m - 1)) := by
      zify [show 1 ≤ m by omega]
      nlinarith
    omega

/-- Explicit real quadratic lower bound
$\frac{1}{64} n^2 \le \mathrm{R}(\mathrm{EXIST\text{-}KING}_n)$ for all $n \ge 2$. -/
theorem existKing_quadratic_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (1 / 64 : ℝ) * (n : ℝ) ^ 2 ≤ (randExistKingComplexity n : ℝ) := by
  have hnat : ((n ^ 2 : ℕ) : ℝ) ≤ ((64 * randExistKingComplexity n : ℕ) : ℝ) := by
    exact_mod_cast sq_le_sixFour_mul_randExistKingComplexity hn
  push_cast at hnat
  linarith

/-- Explicit real quadratic lower bound
$\frac{1}{64} n^2 \le \mathrm{D}(\mathrm{EXIST\text{-}KING}_n)$ for all $n \ge 2$. -/
theorem detExistKing_quadratic_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (1 / 64 : ℝ) * (n : ℝ) ^ 2 ≤ (detExistKingComplexity n : ℝ) :=
  (existKing_quadratic_lower_bound hn).trans
    (Nat.cast_le.mpr (randQueryComplexity_le_det (existKingRel_total n)))

/-- The randomized query complexity of determining whether an $n$-vertex digraph contains a king
is $\Theta(n^2)$. -/
theorem theorem_randomised_king_existence :
    (fun n : ℕ ↦ (randExistKingComplexity n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_),
    Asymptotics.IsBigO.of_bound 64 (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)⟩
  · have hle : ((randExistKingComplexity n : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast randExistKingComplexity_le n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
    simpa using hle
  · have hle : ((n ^ 2 : ℕ) : ℝ) ≤ ((64 * randExistKingComplexity n : ℕ) : ℝ) := by
      exact_mod_cast sq_le_sixFour_mul_randExistKingComplexity hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    simpa [mul_comm] using hle

/-- Reindexed `Fin (n ^ 2)` formulation of `theorem_randomised_king_existence`: the randomized
query complexity of `existKingRelFin n` is $\Theta(n^2)$. -/
theorem theorem_randomised_king_existence_fin :
    (fun n : ℕ ↦ (randQueryComplexity (existKingRelFin n) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  simpa only [← randExistKingComplexity_eq_fin] using theorem_randomised_king_existence

/-- The deterministic query complexity of determining whether an $n$-vertex digraph contains a
king is $\Theta(n^2)$. -/
theorem corollary_deterministic_king_existence :
    (fun n : ℕ ↦ (detExistKingComplexity n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_),
    Asymptotics.IsBigO.of_bound 64 (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)⟩
  · have hle : ((detExistKingComplexity n : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast detExistKingComplexity_le n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
    simpa using hle
  · have hle := detExistKing_quadratic_lower_bound hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith

/-- Reindexed `Fin (n ^ 2)` formulation of `corollary_deterministic_king_existence`: the
deterministic query complexity of `existKingRelFin n` is $\Theta(n^2)$. -/
theorem corollary_deterministic_king_existence_fin :
    (fun n : ℕ ↦ (detQueryComplexity (existKingRelFin n) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  simpa only [← detExistKingComplexity_eq_fin] using corollary_deterministic_king_existence

end AsymptoticComplexity

end Papers.arxiv_2504_19386

end
