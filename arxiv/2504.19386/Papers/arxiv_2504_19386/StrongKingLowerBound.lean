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

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strong-King Lower Bound in Tournaments

Formalization of Section 4.2 and Theorem 1.2 of Ismaili Alaoui and Mande (`arXiv:2504.19386v1`),
proving that finding a strong king in an $n$-vertex tournament has randomized and deterministic
query complexity $\Theta(n^2)$ under standard Lean axioms:

1. **Two-step path-count imbalance in $U_n$**: for odd $n$ and every arc $j \to i$ in $U_n$,
   $\delta(i, j) = \delta(j, i) + 1$ (`lemma_difference_one`, `lemma_difference_one_int`).
2. **Single-edge reversals and sensitive edge sets $D(v)$**: single-edge arc reversal `flipEdge`,
   cyclic-shift conjugation via `universalShiftAut`, sensitive edge sets `sensitiveEdges`
   ($D(v)$), and exact cardinality $|D(v)| = (n^2 - 1)/4$ for odd $n$ (`lemma_size_of_dv`).
3. **Hard distribution $\mu$ and Yao distributional lower bound**: uniform distribution
   `strongKingHardDist` over the $\binom{n}{2}$ single-edge flips of $U_n$, distributional error
   $> 1/3$ for depth $< n(n - 1)/12$, and
   $n(n - 1) \le 12\,\mathrm{R}(\mathrm{STRONG\text{-}KING}_n)$.
4. **Even-$n$ sink reduction and $\Theta(n^2)$ query complexity**: monotonicity under adding a
   universal sink, base values at $n = 1, 2$, quadratic lower bounds, and $\Theta(n^2)$
   asymptotics (`theorem_randomised_strong_king`, `corollary_deterministic_strong_king`).
5. **Source-errata verification**: weight sum $3/2 \ne 1$ in Theorem 4.6
   (`errata_theorem46_weight_sum_ne_one`, `errata_theorem46_rescaled_dtree_error`) and two-step
   path direction slips in Lemma 4.5 (`errata_lemma45_direction_slips`).

## Main declarations

- `Papers.arxiv_2504_19386.lemma_difference_one`,
  `Papers.arxiv_2504_19386.lemma_difference_one_int`: two-step path imbalance in $U_n$.
- `Papers.arxiv_2504_19386.flipEdge`, `Papers.arxiv_2504_19386.flipEdge_isTournament`,
  `Papers.arxiv_2504_19386.flipEdge_tournamentOfBits`, `Papers.arxiv_2504_19386.shiftEdgeSlot`,
  `Papers.arxiv_2504_19386.flipEdgeIsoShift`, `Papers.arxiv_2504_19386.flipEdge_iso_shift`,
  `Papers.arxiv_2504_19386.sensitiveEdges`, `Papers.arxiv_2504_19386.lemma_size_of_dv`,
  `Papers.arxiv_2504_19386.four_mul_card_sensitiveEdges`: single-edge reversals and $|D(v)|$.
- `Papers.arxiv_2504_19386.strongKingHardDist`,
  `Papers.arxiv_2504_19386.isProbVec_strongKingHardDist`,
  `Papers.arxiv_2504_19386.one_third_lt_distError_strongKingHardDist`,
  `Papers.arxiv_2504_19386.mul_randStrongKingComplexity_of_odd`: hard distribution $\mu$ and
  odd-$n$ lower bound.
- `Papers.arxiv_2504_19386.randStrongKingComplexity_le_succ`,
  `Papers.arxiv_2504_19386.detStrongKingComplexity_le_succ`,
  `Papers.arxiv_2504_19386.strongKing_quadratic_lower_bound`,
  `Papers.arxiv_2504_19386.detStrongKing_quadratic_lower_bound`,
  `Papers.arxiv_2504_19386.theorem_randomised_strong_king`,
  `Papers.arxiv_2504_19386.theorem_randomised_strong_king_fin`,
  `Papers.arxiv_2504_19386.corollary_deterministic_strong_king`,
  `Papers.arxiv_2504_19386.corollary_deterministic_strong_king_fin`: $\Theta(n^2)$ bounds.
- `Papers.arxiv_2504_19386.errata_theorem46_weight_sum_ne_one`,
  `Papers.arxiv_2504_19386.errata_theorem46_rescaled_dtree_error`,
  `Papers.arxiv_2504_19386.errata_lemma45_direction_slips`: source-errata counterexamples.

## Source correspondence

From `Sections/lower_bounds.tex` and
`Sections/introduction.tex`: `\label{lem:difference-one}` (`lemma_difference_one`,
`lemma_difference_one_int`), `\label{lem:size-of-dv}` (`flipEdge`, `sensitiveEdges`,
`lemma_size_of_dv`, `four_mul_card_sensitiveEdges`), `\label{thm: main2}` and
`\label{thm:randomised-strong-king}` (`strongKingHardDist`,
`one_third_lt_distError_strongKingHardDist`, `randStrongKingComplexity_le_succ`,
`strongKing_quadratic_lower_bound`, `theorem_randomised_strong_king`,
`theorem_randomised_strong_king_fin`), and Corollary 4.7 (`detStrongKingComplexity_le_succ`,
`corollary_deterministic_strong_king`, `corollary_deterministic_strong_king_fin`).

## Formalization Notes

1. In the proof of Lemma 4.5 (`Sections/lower_bounds.tex`, lines 140 and 146), two two-step
   path-count explanations invert the direction of the affected path: for odd
   $j \in [n]_0 \setminus \{0\}$, the arc in $U_n$ is $j \to n - 1$ rather than $n - 1 \to j$, so
   flipping $\{0, j\}$ destroys $0 \to j \to n - 1$ (decreasing $\delta(0, n - 1)$ by $1$ while
   leaving $\delta(n - 1, 0)$ unchanged); and for even $j > k > 0$, flipping $\{j, k\}$ from
   $j \to k$ to $k \to j$ decreases $\delta(j, 0)$ by $1$ while increasing $\delta(k, 0)$ by $1$
   (the displayed text also prints ``increase by 0''). Verified on $U_5$ by
   `errata_lemma45_direction_slips`.
2. In the proof of Theorem 4.6 (`Sections/lower_bounds.tex`, lines 190–198), the weight function
   assigning $1/2$ to $U_n$ and $1/\binom{n}{2}$ to each single-edge flip $U_n^{i,j}$ sums to
   $3/2 \ne 1$, whereas rescaling the single-edge flips to $1/(2\binom{n}{2})$ yields leaf error
   $1/4 < 1/3$ at $n = 5$. Assigning weight $1/\binom{n}{2}$ uniformly to the $\binom{n}{2}$
   single-edge flips of $U_n$ (`strongKingHardDist`) gives a valid probability distribution and
   makes the distributional error bound valid for all odd $n \ge 3$. Verified by
   `errata_theorem46_weight_sum_ne_one` and `errata_theorem46_rescaled_dtree_error`.
-/

@[expose] public section

namespace Papers.arxiv_2504_19386

/-! ### 1. Two-Step Path-Count Imbalance in $U_n$ -/

section DifferenceOne

private lemma universalTournament_twoStep_forward_iff {n : ℕ} {i j v : Fin n} (hij : i < j)
    (hji : (universalTournament n).Adj j i) :
    ((universalTournament n).Adj i v ∧ (universalTournament n).Adj v j) ↔
      (i < v ∧ v < j ∧ v.1 % 2 ≠ i.1 % 2) := by
  have hpar : j.1 % 2 = i.1 % 2 := by rw [universalTournament_adj_of_gt hij] at hji; omega
  have hij_val : i.1 < j.1 := hij
  rw [universalTournament_adj_iff_parity, universalTournament_adj_iff_parity]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · have : v.1 < i.1 := h1.1; have : j.1 < v.1 := h2.1; omega
    · have : v.1 < i.1 := h1.1; omega
    · have : j.1 < v.1 := h2.1; omega
    · exact ⟨h1.1, h2.1, h1.2⟩
  · rintro ⟨hiv, hvj, hvpar⟩
    exact ⟨.inr ⟨hiv, hvpar⟩, .inr ⟨hvj, by omega⟩⟩

private lemma universalTournament_twoStep_backward_iff {n : ℕ} {i j v : Fin n} (hij : i < j)
    (hji : (universalTournament n).Adj j i) :
    ((universalTournament n).Adj j v ∧ (universalTournament n).Adj v i) ↔
      (i < v ∧ v < j ∧ v.1 % 2 = i.1 % 2) := by
  have hpar : j.1 % 2 = i.1 % 2 := by rw [universalTournament_adj_of_gt hij] at hji; omega
  have hij_val : i.1 < j.1 := hij
  rw [universalTournament_adj_iff_parity, universalTournament_adj_iff_parity]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact ⟨h2.1, h1.1, h2.2.symm⟩
    · have : v.1 < i.1 := h2.1; omega
    · have : j.1 < v.1 := h1.1; omega
    · have : j.1 < v.1 := h1.1; have : v.1 < i.1 := h2.1; omega
  · rintro ⟨hiv, hvj, hvpar⟩
    exact ⟨.inl ⟨hvj, by omega⟩, .inl ⟨hiv, hvpar.symm⟩⟩

private lemma lemma_difference_one_of_lt {n : ℕ} {i j : Fin n} (hij : i < j)
    (hji : (universalTournament n).Adj j i) :
    (universalTournament n).twoStepCount i j = (universalTournament n).twoStepCount j i + 1 := by
  have hpar : j.1 % 2 = i.1 % 2 := by rw [universalTournament_adj_of_gt hij] at hji; omega
  have hij_val : i.1 < j.1 := hij
  rw [Digraph.twoStepCount_eq_card_filter, Digraph.twoStepCount_eq_card_filter]
  let S : Finset (Fin n) :=
    Finset.univ.filter fun v ↦ (universalTournament n).Adj i v ∧ (universalTournament n).Adj v j
  let T : Finset (Fin n) :=
    Finset.univ.filter fun v ↦ (universalTournament n).Adj j v ∧ (universalTournament n).Adj v i
  have hj_notMem : j ∉ T := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    exact fun hjj ↦ ((universalTournament_isTournament n).isLoopless.not_adj_self j hjj).elim
  suffices hcard : S.card = (insert j T).card by
    rwa [Finset.card_insert_of_notMem hj_notMem] at hcard
  refine Finset.card_bij (fun v hv ↦ ⟨v.1 + 1, ?_⟩) ?_ ?_ ?_
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      universalTournament_twoStep_forward_iff hij hji] at hv
    exact Nat.lt_of_le_of_lt hv.2.1 j.2
  · intro v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      universalTournament_twoStep_forward_iff hij hji] at hv
    simp only [T, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      universalTournament_twoStep_backward_iff hij hji]
    by_cases hvj1 : v.1 + 1 = j.1
    · exact .inl (Fin.ext hvj1)
    · have : i.1 < v.1 := hv.1; have : v.1 < j.1 := hv.2.1
      exact .inr ⟨Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega),
        by omega⟩
  · intro v₁ _ v₂ _ heq
    exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
  · intro w hw
    simp only [T, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      universalTournament_twoStep_backward_iff hij hji] at hw
    rcases hw with hw_eq | ⟨hiw, hwj, hwpar⟩
    · subst hw_eq
      refine ⟨⟨w.1 - 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        universalTournament_twoStep_forward_iff hij hji]
      exact ⟨Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega),
        by omega⟩
    · have hiw_val : i.1 < w.1 := hiw; have hwj_val : w.1 < j.1 := hwj
      refine ⟨⟨w.1 - 1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        universalTournament_twoStep_forward_iff hij hji]
      exact ⟨Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega),
        by omega⟩

/-- In the rotational tournament $U_n$ for odd $n$, every arc $j \to i$ satisfies
$\delta(i, j) = \delta(j, i) + 1$. -/
theorem lemma_difference_one {n : ℕ} (hn : Odd n) {i j : Fin n}
    (hji : (universalTournament n).Adj j i) :
    (universalTournament n).twoStepCount i j = (universalTournament n).twoStepCount j i + 1 := by
  rcases lt_trichotomy i j with hij | rfl | hji_lt
  · exact lemma_difference_one_of_lt hij hji
  · exact ((universalTournament_isTournament n).isLoopless.not_adj_self i hji).elim
  · let s : ℤ := -(i.1 : ℤ)
    let i' : Fin n := cyclicShiftPerm n s i
    let j' : Fin n := cyclicShiftPerm n s j
    have hi'_zero : i'.1 = 0 := by
      simp [i', s, cyclicShiftPerm_apply, cyclicShiftFun_val, Int.natMod]
    have hji' : (universalTournament n).Adj j' i' :=
      (universalTournament_adj_shift hn s j i).mpr hji
    have hij'_ne : j' ≠ i' := (universalTournament_isTournament n).isLoopless.ne_of_adj hji'
    have hij'_lt : i' < j' := by
      rw [Fin.lt_def, hi'_zero]
      have hne_val : j'.1 ≠ 0 := fun hz ↦ hij'_ne (Fin.ext (hz.trans hi'_zero.symm))
      omega
    have hcnt := lemma_difference_one_of_lt hij'_lt hji'
    rwa [universalTournament_twoStepCount_shift hn s i j,
      universalTournament_twoStepCount_shift hn s j i] at hcnt

/-- Integer subtraction form of two-step path imbalance in $U_n$: for odd $n$ and every arc
$j \to i$, $\delta(i, j) - \delta(j, i) = 1$ in $\mathbb{Z}$. -/
theorem lemma_difference_one_int {n : ℕ} (hn : Odd n) {i j : Fin n}
    (hji : (universalTournament n).Adj j i) :
    ((universalTournament n).twoStepCount i j : ℤ) -
      ((universalTournament n).twoStepCount j i : ℤ) = 1 := by
  have h := lemma_difference_one hn hji
  omega

end DifferenceOne

/-! ### 2. Single-Edge Reversals and Sensitive Edge Sets $D(v)$ -/

section SensitiveEdges

/-- Digraph obtained from `T` on `Fin n` by reversing the orientation of the unordered edge slot
`e : EdgeSlot n` while preserving all other arcs. -/
def flipEdge {n : ℕ} (T : Digraph (Fin n)) (e : EdgeSlot n) : Digraph (Fin n) where
  Adj u v :=
    if (u = e.1.1 ∧ v = e.1.2) ∨ (u = e.1.2 ∧ v = e.1.1) then T.Adj v u else T.Adj u v

/-- Definitional unfolding of `flipEdge`. -/
lemma flipEdge_def {n : ℕ} (T : Digraph (Fin n)) (e : EdgeSlot n) :
    flipEdge T e =
      ⟨fun u v ↦
        if (u = e.1.1 ∧ v = e.1.2) ∨ (u = e.1.2 ∧ v = e.1.1) then T.Adj v u else T.Adj u v⟩ :=
  rfl

/-- Adjacency characterization of `flipEdge T e`. -/
@[simp, grind =]
theorem flipEdge_adj {n : ℕ} (T : Digraph (Fin n)) (e : EdgeSlot n) (u v : Fin n) :
    (flipEdge T e).Adj u v ↔
      if (u = e.1.1 ∧ v = e.1.2) ∨ (u = e.1.2 ∧ v = e.1.1) then T.Adj v u else T.Adj u v :=
  Iff.rfl

/-- Decidable adjacency instance for `flipEdge T e` when `T` has decidable adjacency. -/
instance instDecidableRelFlipEdgeAdj {n : ℕ} (T : Digraph (Fin n)) [DecidableRel T.Adj]
    (e : EdgeSlot n) : DecidableRel (flipEdge T e).Adj :=
  fun u v ↦ by
    dsimp only [flipEdge]
    infer_instance

private lemma flipEdge_adj_endpoints {n : ℕ} (T : Digraph (Fin n)) (e : EdgeSlot n) :
    (flipEdge T e).Adj e.1.1 e.1.2 ↔ T.Adj e.1.2 e.1.1 := by
  simp [flipEdge]

private lemma flipEdge_adj_endpoints_symm {n : ℕ} (T : Digraph (Fin n)) (e : EdgeSlot n) :
    (flipEdge T e).Adj e.1.2 e.1.1 ↔ T.Adj e.1.1 e.1.2 := by
  simp [flipEdge]

private lemma flipEdge_adj_of_ne {n : ℕ} (T : Digraph (Fin n)) (e : EdgeSlot n) {u v : Fin n}
    (h1 : ¬ (u = e.1.1 ∧ v = e.1.2)) (h2 : ¬ (u = e.1.2 ∧ v = e.1.1)) :
    (flipEdge T e).Adj u v ↔ T.Adj u v := by
  simp [flipEdge, h1, h2]

/-- Reversing a single edge of a tournament yields a tournament. -/
theorem flipEdge_isTournament {n : ℕ} {T : Digraph (Fin n)} (hT : T.IsTournament)
    (e : EdgeSlot n) :
    (flipEdge T e).IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun v hv ↦ ?_, fun u v hne ↦ ?_⟩
  · rw [flipEdge_adj] at hv; split_ifs at hv <;> exact hT.isLoopless.not_adj_self v hv
  · rw [flipEdge_adj, flipEdge_adj]
    by_cases h : (u = e.1.1 ∧ v = e.1.2) ∨ (u = e.1.2 ∧ v = e.1.1)
    · have h' : (v = e.1.1 ∧ u = e.1.2) ∨ (v = e.1.2 ∧ u = e.1.1) := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]
      simp only [h, h', ↓reduceIte]; exact hT.adj_iff_not_adj hne.symm
    · have h' : ¬ ((v = e.1.1 ∧ u = e.1.2) ∨ (v = e.1.2 ∧ u = e.1.1)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [h (.inr ⟨rfl, rfl⟩), h (.inl ⟨rfl, rfl⟩)]
      simp only [h, h', ↓reduceIte]; exact hT.adj_iff_not_adj hne

/-- Reversing edge `e` in `tournamentOfBits n x` corresponds to flipping bit `e` in `x`. -/
theorem flipEdge_tournamentOfBits (n : ℕ) (x : EdgeSlot n → Bool) (e : EdgeSlot n) :
    flipEdge (tournamentOfBits n x) e = tournamentOfBits n (Function.update x e (!x e)) := by
  ext u v
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rw [tournamentOfBits_adj_of_lt _ hlt]
    by_cases he : ⟨(u, v), hlt⟩ = e
    · rw [← he, flipEdge_adj_endpoints, tournamentOfBits_adj_of_gt _ hlt, Function.update_self]
      cases x ⟨(u, v), hlt⟩ <;> simp
    · rw [flipEdge_adj_of_ne _ e (by rintro ⟨rfl, rfl⟩; exact he (Subtype.ext rfl))
          (by rintro ⟨rfl, rfl⟩; exact lt_asymm hlt e.2),
        tournamentOfBits_adj_of_lt _ hlt, Function.update_of_ne he]
  · simp [flipEdge, (tournamentOfBits_isTournament n _).isLoopless.not_adj_self u]
  · rw [tournamentOfBits_adj_of_gt _ hgt]
    by_cases he : ⟨(v, u), hgt⟩ = e
    · rw [← he, flipEdge_adj_endpoints_symm, tournamentOfBits_adj_of_lt _ hgt, Function.update_self]
      cases x ⟨(v, u), hgt⟩ <;> simp
    · rw [flipEdge_adj_of_ne _ e (by rintro ⟨rfl, rfl⟩; exact lt_asymm hgt e.2)
          (by rintro ⟨rfl, rfl⟩; exact he (Subtype.ext rfl)),
        tournamentOfBits_adj_of_gt _ hgt, Function.update_of_ne he]

/-- Cyclic shift of an unordered edge slot in `EdgeSlot n` by integer offset `i`. -/
def shiftEdgeSlot {n : ℕ} (i : ℤ) (e : EdgeSlot n) : EdgeSlot n :=
  if h : cyclicShiftPerm n i e.1.1 < cyclicShiftPerm n i e.1.2 then
    ⟨(cyclicShiftPerm n i e.1.1, cyclicShiftPerm n i e.1.2), h⟩
  else
    ⟨(cyclicShiftPerm n i e.1.2, cyclicShiftPerm n i e.1.1),
      lt_of_le_of_ne (not_lt.mp h) ((cyclicShiftPerm n i).injective.ne e.2.ne.symm)⟩

/-- Definitional unfolding of `shiftEdgeSlot`. -/
lemma shiftEdgeSlot_def {n : ℕ} (i : ℤ) (e : EdgeSlot n) :
    shiftEdgeSlot i e =
      if h : cyclicShiftPerm n i e.1.1 < cyclicShiftPerm n i e.1.2 then
        ⟨(cyclicShiftPerm n i e.1.1, cyclicShiftPerm n i e.1.2), h⟩
      else
        ⟨(cyclicShiftPerm n i e.1.2, cyclicShiftPerm n i e.1.1),
          lt_of_le_of_ne (not_lt.mp h) ((cyclicShiftPerm n i).injective.ne e.2.ne.symm)⟩ :=
  rfl

private lemma shiftEdgeSlot_endpoints {n : ℕ} (i : ℤ) (e : EdgeSlot n) (u v : Fin n) :
    ((cyclicShiftPerm n i u = (shiftEdgeSlot i e).1.1 ∧
        cyclicShiftPerm n i v = (shiftEdgeSlot i e).1.2) ∨
      (cyclicShiftPerm n i u = (shiftEdgeSlot i e).1.2 ∧
        cyclicShiftPerm n i v = (shiftEdgeSlot i e).1.1)) ↔
      ((u = e.1.1 ∧ v = e.1.2) ∨ (u = e.1.2 ∧ v = e.1.1)) := by
  dsimp only [shiftEdgeSlot]
  split_ifs
  · rw [(cyclicShiftPerm n i).injective.eq_iff, (cyclicShiftPerm n i).injective.eq_iff,
      (cyclicShiftPerm n i).injective.eq_iff, (cyclicShiftPerm n i).injective.eq_iff]
  · rw [(cyclicShiftPerm n i).injective.eq_iff, (cyclicShiftPerm n i).injective.eq_iff,
      (cyclicShiftPerm n i).injective.eq_iff, (cyclicShiftPerm n i).injective.eq_iff, or_comm]

private lemma edgeSlot_eq_of_unordered {n : ℕ} {e₁ e₂ : EdgeSlot n}
    (h : (e₁.1.1 = e₂.1.1 ∧ e₁.1.2 = e₂.1.2) ∨ (e₁.1.1 = e₂.1.2 ∧ e₁.1.2 = e₂.1.1)) :
    e₁ = e₂ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · have hlt := e₁.2; rw [h1, h2] at hlt; exact (lt_asymm hlt e₂.2).elim

private lemma shiftEdgeSlot_neg_shiftEdgeSlot {n : ℕ} (i : ℤ) (e : EdgeSlot n) :
    shiftEdgeSlot (-i) (shiftEdgeSlot i e) = e := by
  have h1 := (shiftEdgeSlot_endpoints i e e.1.1 e.1.2).mpr (.inl ⟨rfl, rfl⟩)
  have h2 := (shiftEdgeSlot_endpoints (-i) (shiftEdgeSlot i e)
    (cyclicShiftPerm n i e.1.1) (cyclicShiftPerm n i e.1.2)).mpr h1
  have hinv : ∀ x : Fin n, cyclicShiftPerm n (-i) (cyclicShiftPerm n i x) = x := fun x ↦ by
    rw [← cyclicShiftPerm_add_apply, add_neg_cancel, cyclicShiftPerm_zero, Equiv.refl_apply]
  rw [hinv, hinv] at h2; exact (edgeSlot_eq_of_unordered h2).symm

private lemma shiftEdgeSlot_bijective {n : ℕ} (i : ℤ) :
    Function.Bijective (shiftEdgeSlot (n := n) i) :=
  Function.bijective_iff_has_inverse.mpr ⟨shiftEdgeSlot (-i), shiftEdgeSlot_neg_shiftEdgeSlot i,
    fun e ↦ by simpa using shiftEdgeSlot_neg_shiftEdgeSlot (-i) e⟩

/-- Cyclic shift $\sigma_i$ as a digraph isomorphism from `flipEdge (universalTournament n) e`
to `flipEdge (universalTournament n) (shiftEdgeSlot i e)` for odd `n`. -/
def flipEdgeIsoShift {n : ℕ} (hn : Odd n) (i : ℤ) (e : EdgeSlot n) :
    (flipEdge (universalTournament n) e).Iso
      (flipEdge (universalTournament n) (shiftEdgeSlot i e)) where
  toEquiv := cyclicShiftPerm n i
  map_rel_iff' {u v} := by
    by_cases h1 : (cyclicShiftPerm n i u = (shiftEdgeSlot i e).1.1 ∧
        cyclicShiftPerm n i v = (shiftEdgeSlot i e).1.2) ∨
      (cyclicShiftPerm n i u = (shiftEdgeSlot i e).1.2 ∧
        cyclicShiftPerm n i v = (shiftEdgeSlot i e).1.1)
    · have h2 := (shiftEdgeSlot_endpoints i e u v).mp h1
      simp only [flipEdge_adj, h1, h2, ↓reduceIte]
      exact universalTournament_adj_shift hn i v u
    · have h2 : ¬ ((u = e.1.1 ∧ v = e.1.2) ∨ (u = e.1.2 ∧ v = e.1.1)) :=
        fun h ↦ h1 ((shiftEdgeSlot_endpoints i e u v).mpr h)
      simp only [flipEdge_adj, h1, h2, ↓reduceIte]
      exact universalTournament_adj_shift hn i u v

/-- Cyclic-shift conjugation of a single-edge reversal of $U_n$ via `universalShiftAut`. -/
theorem flipEdge_iso_shift {n : ℕ} (hn : Odd n) (i : ℤ) (e : EdgeSlot n) :
    relabelShift (flipEdge (universalTournament n) e) i =
      flipEdge (universalTournament n) (shiftEdgeSlot i e) := by
  ext u v; rw [relabelShift_adj]
  have hend := shiftEdgeSlot_endpoints (-i) (shiftEdgeSlot i e) u v
  rw [shiftEdgeSlot_neg_shiftEdgeSlot] at hend
  by_cases h1 : (cyclicShiftPerm n (-i) u = e.1.1 ∧ cyclicShiftPerm n (-i) v = e.1.2) ∨
      (cyclicShiftPerm n (-i) u = e.1.2 ∧ cyclicShiftPerm n (-i) v = e.1.1)
  · have h2 := hend.mp h1
    simp only [flipEdge_adj, h1, h2, ↓reduceIte]
    exact universalTournament_adj_shift hn (-i) v u
  · have h2 : ¬ ((u = (shiftEdgeSlot i e).1.1 ∧ v = (shiftEdgeSlot i e).1.2) ∨
        (u = (shiftEdgeSlot i e).1.2 ∧ v = (shiftEdgeSlot i e).1.1)) :=
      fun h ↦ h1 (hend.mpr h)
    simp only [flipEdge_adj, h1, h2, ↓reduceIte]
    exact universalTournament_adj_shift hn (-i) u v

/-- The set $D(v)$ of unordered edge slots in $U_n$ whose single-edge reversal destroys the
strong-king status of vertex $v$. -/
noncomputable def sensitiveEdges (n : ℕ) (v : Fin n) : Finset (EdgeSlot n) := by
  classical exact Finset.univ.filter fun e ↦ ¬ (flipEdge (universalTournament n) e).IsStrongKing v

/-- Definitional unfolding of `sensitiveEdges`. -/
lemma sensitiveEdges_def (n : ℕ) (v : Fin n) :
    sensitiveEdges n v =
      by classical exact Finset.univ.filter fun e ↦
        ¬ (flipEdge (universalTournament n) e).IsStrongKing v := rfl

/-- Membership characterization of `sensitiveEdges`. -/
@[simp, grind =]
theorem mem_sensitiveEdges_iff (n : ℕ) (v : Fin n) (e : EdgeSlot n) :
    e ∈ sensitiveEdges n v ↔ ¬ (flipEdge (universalTournament n) e).IsStrongKing v := by
  classical simp [sensitiveEdges_def]

private lemma universalTournament_adj_zero_iff {n : ℕ} (hn : Odd n) (x : Fin n) :
    (universalTournament n).Adj ⟨0, hn.pos⟩ x ↔ x.1 % 2 = 1 := by
  rw [universalTournament_adj_iff_parity]
  constructor
  · rintro (⟨hlt, _⟩ | ⟨_, hne⟩)
    · exact (Nat.not_lt_zero x.1 hlt).elim
    · dsimp only at hne; omega
  · intro hx; exact .inr ⟨Fin.lt_def.mpr (by dsimp only; omega), by dsimp only; omega⟩

private lemma universalTournament_adj_to_zero_iff {n : ℕ} (hn : Odd n) (x : Fin n) :
    (universalTournament n).Adj x ⟨0, hn.pos⟩ ↔ 0 < x.1 ∧ x.1 % 2 = 0 := by
  rw [universalTournament_adj_iff_parity]
  constructor
  · rintro (⟨hlt, heq⟩ | ⟨hlt, _⟩); · dsimp only at hlt heq; exact ⟨hlt, heq.symm⟩
    · exact (Nat.not_lt_zero x.1 hlt).elim
  · rintro ⟨hx0, hx⟩; exact .inl ⟨Fin.lt_def.mpr hx0, hx.symm⟩

private lemma twoStepCount_le_of_imp {V : Type*} [Fintype V] {D₁ D₂ : Digraph V} {a b : V}
    (h : ∀ w : V, D₁.Adj a w ∧ D₁.Adj w b → D₂.Adj a w ∧ D₂.Adj w b) :
    D₁.twoStepCount a b ≤ D₂.twoStepCount a b := by
  classical
  rw [Digraph.twoStepCount_eq_card_filter, Digraph.twoStepCount_eq_card_filter]
  refine Finset.card_le_card fun w hw ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact h w hw

private lemma twoStepCount_eq_of_iff {V : Type*} [Fintype V] {D₁ D₂ : Digraph V} {a b : V}
    (h : ∀ w : V, (D₁.Adj a w ∧ D₁.Adj w b) ↔ (D₂.Adj a w ∧ D₂.Adj w b)) :
    D₁.twoStepCount a b = D₂.twoStepCount a b :=
  le_antisymm (twoStepCount_le_of_imp fun w hw ↦ (h w).mp hw)
    (twoStepCount_le_of_imp fun w hw ↦ (h w).mpr hw)

private lemma twoStepCount_eq_succ_of_insert {V : Type*} [Fintype V] {D₁ D₂ : Digraph V}
    {a b w₀ : V}
    (h1 : D₁.Adj a w₀ ∧ D₁.Adj w₀ b) (h2 : ¬ (D₂.Adj a w₀ ∧ D₂.Adj w₀ b))
    (hother : ∀ w : V, w ≠ w₀ → ((D₁.Adj a w ∧ D₁.Adj w b) ↔ (D₂.Adj a w ∧ D₂.Adj w b))) :
    D₁.twoStepCount a b = D₂.twoStepCount a b + 1 := by
  classical
  rw [Digraph.twoStepCount_eq_card_filter, Digraph.twoStepCount_eq_card_filter]
  let S₁ : Finset V := Finset.univ.filter fun w ↦ D₁.Adj a w ∧ D₁.Adj w b
  let S₂ : Finset V := Finset.univ.filter fun w ↦ D₂.Adj a w ∧ D₂.Adj w b
  have hw₀_notMem : w₀ ∉ S₂ := by simpa [S₂] using h2
  have hset : S₁ = insert w₀ S₂ := by
    ext w
    simp only [S₁, S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hw : w = w₀
    · subst hw; simp [h1, h2]
    · simp [hw, hother w hw]
  change S₁.card = S₂.card + 1
  rw [hset, Finset.card_insert_of_notMem hw₀_notMem]

private lemma flipEdge_adj_left_of_ne {n : ℕ} (T : Digraph (Fin n)) (e : EdgeSlot n)
    {u : Fin n} (h1 : u ≠ e.1.1) (h2 : u ≠ e.1.2) (w : Fin n) :
    (flipEdge T e).Adj u w ↔ T.Adj u w :=
  flipEdge_adj_of_ne T e (fun h ↦ h1 h.1) (fun h ↦ h2 h.1)

private lemma flipEdge_adj_right_of_ne {n : ℕ} (T : Digraph (Fin n)) (e : EdgeSlot n)
    {v : Fin n} (h1 : v ≠ e.1.1) (h2 : v ≠ e.1.2) (w : Fin n) :
    (flipEdge T e).Adj w v ↔ T.Adj w v :=
  flipEdge_adj_of_ne T e (fun h ↦ h2 h.2) (fun h ↦ h1 h.2)

private lemma isStrongKing_flipEdge_zero_of_bounds {n : ℕ} (hn : Odd n) (e : EdgeSlot n)
    (hadj : ∀ u : Fin n, (flipEdge (universalTournament n) e).Adj u ⟨0, hn.pos⟩ →
      (universalTournament n).Adj u ⟨0, hn.pos⟩)
    (hle1 : ∀ u : Fin n, (universalTournament n).Adj u ⟨0, hn.pos⟩ →
      (flipEdge (universalTournament n) e).twoStepCount u ⟨0, hn.pos⟩ ≤
        (universalTournament n).twoStepCount u ⟨0, hn.pos⟩)
    (hle2 : ∀ u : Fin n, (universalTournament n).Adj u ⟨0, hn.pos⟩ →
      (universalTournament n).twoStepCount ⟨0, hn.pos⟩ u ≤
        (flipEdge (universalTournament n) e).twoStepCount ⟨0, hn.pos⟩ u) :
    (flipEdge (universalTournament n) e).IsStrongKing ⟨0, hn.pos⟩ := by
  rw [(flipEdge_isTournament (universalTournament_isTournament n) e)
    |>.isStrongKing_iff_forall_adj_twoStepCount_lt]
  intro u hu
  have hu_U := hadj u hu
  have := hle1 u hu_U
  have := hle2 u hu_U
  have := lemma_difference_one hn hu_U
  omega

private lemma not_isStrongKing_flipEdge_zero_of_witness {n : ℕ} (hn : Odd n) (e : EdgeSlot n)
    (u₀ : Fin n) (hu₀_T : (flipEdge (universalTournament n) e).Adj u₀ ⟨0, hn.pos⟩)
    (hu₀_U : (universalTournament n).Adj u₀ ⟨0, hn.pos⟩)
    (hle : (flipEdge (universalTournament n) e).twoStepCount ⟨0, hn.pos⟩ u₀ ≤
      (flipEdge (universalTournament n) e).twoStepCount u₀ ⟨0, hn.pos⟩) :
    ¬ (flipEdge (universalTournament n) e).IsStrongKing ⟨0, hn.pos⟩ := by
  intro hsk
  have := hsk.twoStepCount_lt hu₀_T
  have := lemma_difference_one hn hu₀_U
  omega

private lemma flipEdge_adj_of_ne_snd {n : ℕ} (T : Digraph (Fin n)) (e : EdgeSlot n) {x y : Fin n}
    (hx : x ≠ e.1.2) (hy : y ≠ e.1.2) :
    (flipEdge T e).Adj x y ↔ T.Adj x y :=
  flipEdge_adj_of_ne T e (fun h ↦ hy h.2) (fun h ↦ hx h.1)

private lemma not_isStrongKing_flipEdge_zero_of_zero_odd {n : ℕ} (hn : Odd n) (e : EdgeSlot n)
    (ha : e.1.1.1 = 0) (hb : e.1.2.1 % 2 = 1) :
    ¬ (flipEdge (universalTournament n) e).IsStrongKing ⟨0, hn.pos⟩ := by
  let v₀ : Fin n := ⟨0, hn.pos⟩
  have ha_eq : e.1.1 = v₀ := Fin.ext ha
  have hv₀_b : v₀ ≠ e.1.2 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [v₀] at this; have := e.2; omega
  have hn_odd : n % 2 = 1 := Nat.odd_iff.mp hn
  have hbn : e.1.2.1 < n := e.1.2.2
  have hn3 : 3 ≤ n := by omega
  let u₀ : Fin n := ⟨n - 1, by omega⟩
  have hu₀_v₀ : u₀ ≠ v₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [u₀, v₀] at this; omega
  have hu₀_b : u₀ ≠ e.1.2 := fun h ↦ by have := congrArg Fin.val h; dsimp [u₀] at this; omega
  have hu₀_adj_U : (universalTournament n).Adj u₀ v₀ :=
    (universalTournament_adj_to_zero_iff hn u₀).mpr ⟨by dsimp [u₀]; omega, by dsimp [u₀]; omega⟩
  have hv₀_adj_b : (universalTournament n).Adj v₀ e.1.2 :=
    (universalTournament_adj_zero_iff hn e.1.2).mpr hb
  have hb_adj_u₀ : (universalTournament n).Adj e.1.2 u₀ := by
    rw [universalTournament_adj_of_lt (Fin.lt_def.mpr (by dsimp [u₀]; omega))]; dsimp [u₀]; omega
  have hc1 : (universalTournament n).twoStepCount v₀ u₀ =
      (flipEdge (universalTournament n) e).twoStepCount v₀ u₀ + 1 := by
    refine twoStepCount_eq_succ_of_insert (w₀ := e.1.2) ⟨hv₀_adj_b, hb_adj_u₀⟩ (fun h ↦ ?_)
      (fun w hwb ↦ ?_)
    · have h1 := h.1; rw [← ha_eq, flipEdge_adj_endpoints] at h1
      exact (universalTournament_isTournament n).isOriented.not_adj_symm hv₀_adj_b (ha_eq ▸ h1)
    · rw [flipEdge_adj_of_ne_snd _ e hv₀_b hwb, flipEdge_adj_of_ne_snd _ e hwb hu₀_b]
  have hc2 : (flipEdge (universalTournament n) e).twoStepCount u₀ v₀ =
      (universalTournament n).twoStepCount u₀ v₀ := by
    refine twoStepCount_eq_of_iff fun w ↦ ?_
    by_cases hwb : w = e.1.2
    · subst hwb
      rw [flipEdge_adj_left_of_ne _ e (fun h ↦ hu₀_v₀ (h.trans ha_eq)) hu₀_b]
      have hnot := (universalTournament_isTournament n).isOriented.not_adj_symm hb_adj_u₀
      exact ⟨fun h ↦ (hnot h.1).elim, fun h ↦ (hnot h.1).elim⟩
    · rw [flipEdge_adj_of_ne_snd _ e hu₀_b hwb, flipEdge_adj_of_ne_snd _ e hwb hv₀_b]
  dsimp only [v₀] at hc1 hc2 hu₀_adj_U
  refine not_isStrongKing_flipEdge_zero_of_witness hn e u₀ ?_ hu₀_adj_U
    (by have := lemma_difference_one hn hu₀_adj_U; omega)
  rwa [flipEdge_adj_of_ne_snd _ e hu₀_b hv₀_b]

private lemma isStrongKing_flipEdge_zero_of_zero_even {n : ℕ} (hn : Odd n) (e : EdgeSlot n)
    (ha : e.1.1.1 = 0) (hb : e.1.2.1 % 2 = 0) :
    (flipEdge (universalTournament n) e).IsStrongKing ⟨0, hn.pos⟩ := by
  let v₀ : Fin n := ⟨0, hn.pos⟩
  have ha_eq : e.1.1 = v₀ := Fin.ext ha
  have hv₀_b : v₀ ≠ e.1.2 := fun h ↦ by
    have := congrArg Fin.val h; dsimp [v₀] at this; have := e.2; omega
  have hub_of : ∀ u : Fin n, (flipEdge (universalTournament n) e).Adj u v₀ → u ≠ e.1.2 := by
    intro u hu heq; subst heq; rw [← ha_eq, flipEdge_adj_endpoints_symm, ha_eq] at hu
    have := (universalTournament_adj_zero_iff hn e.1.2).mp hu; omega
  refine isStrongKing_flipEdge_zero_of_bounds hn e
    (fun u hu ↦ by rwa [flipEdge_adj_of_ne_snd _ e (hub_of u hu) hv₀_b] at hu)
    (fun u hu_U ↦ twoStepCount_le_of_imp fun w hw ↦ ?_)
    (fun u hu_U ↦ twoStepCount_le_of_imp fun w hw ↦ ?_)
  · by_cases hwb : w = e.1.2
    · subst hwb
      have h2 : (flipEdge (universalTournament n) e).Adj e.1.2 v₀ := hw.2
      rw [← ha_eq, flipEdge_adj_endpoints_symm, ha_eq] at h2
      have := (universalTournament_adj_zero_iff hn e.1.2).mp h2; omega
    · have hwv : w ≠ v₀ := (flipEdge_isTournament (universalTournament_isTournament n) e)
        |>.isLoopless.ne_of_adj hw.2
      rwa [flipEdge_adj_right_of_ne _ e (fun h ↦ hwv (h.trans ha_eq)) hwb u,
        flipEdge_adj_of_ne_snd _ e hwb hv₀_b] at hw
  · by_cases hwb : w = e.1.2
    · subst hwb; have := (universalTournament_adj_zero_iff hn e.1.2).mp hw.1; omega
    · have hwv : w ≠ v₀ := ((universalTournament_isTournament n).isLoopless.ne_of_adj hw.1).symm
      rwa [flipEdge_adj_of_ne_snd _ e hv₀_b hwb,
        flipEdge_adj_left_of_ne _ e (fun h ↦ hwv (h.trans ha_eq)) hwb u]

private lemma isStrongKing_flipEdge_zero_of_odd_odd {n : ℕ} (hn : Odd n) (e : EdgeSlot n)
    (_ha0 : 0 < e.1.1.1) (ha : e.1.1.1 % 2 = 1) (hb : e.1.2.1 % 2 = 1) :
    (flipEdge (universalTournament n) e).IsStrongKing ⟨0, hn.pos⟩ := by
  let v₀ : Fin n := ⟨0, hn.pos⟩
  have hv₀_a : v₀ ≠ e.1.1 := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀] at this; omega
  have hv₀_b : v₀ ≠ e.1.2 := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀] at this; omega
  refine isStrongKing_flipEdge_zero_of_bounds hn e
    (fun u hu ↦ by rwa [flipEdge_adj_right_of_ne _ e hv₀_a hv₀_b] at hu)
    (fun u hu_U ↦ le_of_eq (twoStepCount_eq_of_iff fun w ↦ ?_))
    (fun u hu_U ↦ le_of_eq (twoStepCount_eq_of_iff fun w ↦ ?_).symm)
  · have hu_ev := ((universalTournament_adj_to_zero_iff hn u).mp hu_U).2
    rw [flipEdge_adj_left_of_ne _ e (fun h ↦ by rw [h] at hu_ev; omega)
        (fun h ↦ by rw [h] at hu_ev; omega),
      flipEdge_adj_right_of_ne _ e hv₀_a hv₀_b]
  · have hu_ev := ((universalTournament_adj_to_zero_iff hn u).mp hu_U).2
    rw [flipEdge_adj_left_of_ne _ e hv₀_a hv₀_b,
      flipEdge_adj_right_of_ne _ e (fun h ↦ by rw [h] at hu_ev; omega)
        (fun h ↦ by rw [h] at hu_ev; omega)]

private lemma not_isStrongKing_flipEdge_zero_of_even_even {n : ℕ} (hn : Odd n) (e : EdgeSlot n)
    (ha0 : 0 < e.1.1.1) (ha : e.1.1.1 % 2 = 0) (hb : e.1.2.1 % 2 = 0) :
    ¬ (flipEdge (universalTournament n) e).IsStrongKing ⟨0, hn.pos⟩ := by
  let v₀ : Fin n := ⟨0, hn.pos⟩
  have hv₀_a : v₀ ≠ e.1.1 := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀] at this; omega
  have hv₀_b : v₀ ≠ e.1.2 := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀] at this; omega
  have ha_adj_U : (universalTournament n).Adj e.1.1 v₀ :=
    (universalTournament_adj_to_zero_iff hn e.1.1).mpr ⟨ha0, ha⟩
  have hb_adj_U : (universalTournament n).Adj e.1.2 v₀ :=
    (universalTournament_adj_to_zero_iff hn e.1.2).mpr ⟨lt_trans ha0 e.2, hb⟩
  have hb_adj_a : (universalTournament n).Adj e.1.2 e.1.1 := by
    rw [universalTournament_adj_of_gt e.2]; omega
  have hc1 : (flipEdge (universalTournament n) e).twoStepCount e.1.1 v₀ =
      (universalTournament n).twoStepCount e.1.1 v₀ + 1 := by
    refine twoStepCount_eq_succ_of_insert (w₀ := e.1.2) ⟨?_, ?_⟩ (fun h ↦ ?_) (fun w hwb ↦ ?_)
    · rw [flipEdge_adj_endpoints]; exact hb_adj_a
    · rwa [flipEdge_adj_right_of_ne _ e hv₀_a hv₀_b]
    · exact (universalTournament_isTournament n).isOriented.not_adj_symm hb_adj_a h.1
    · rw [flipEdge_adj_of_ne _ e (fun h ↦ hwb h.2) (fun h ↦ e.2.ne h.1),
        flipEdge_adj_right_of_ne _ e hv₀_a hv₀_b]
  have hc2 : (flipEdge (universalTournament n) e).twoStepCount v₀ e.1.1 =
      (universalTournament n).twoStepCount v₀ e.1.1 := by
    refine twoStepCount_eq_of_iff fun w ↦ ?_
    rw [flipEdge_adj_left_of_ne _ e hv₀_a hv₀_b]
    by_cases hwb : w = e.1.2
    · subst hwb
      have hnot : ¬ (universalTournament n).Adj v₀ e.1.2 := by
        rw [universalTournament_adj_zero_iff hn e.1.2]; omega
      exact ⟨fun h ↦ (hnot h.1).elim, fun h ↦ (hnot h.1).elim⟩
    · rw [flipEdge_adj_of_ne _ e (fun h ↦ e.2.ne h.2) (fun h ↦ hwb h.1)]
  dsimp only [v₀] at hc1 hc2 ha_adj_U
  refine not_isStrongKing_flipEdge_zero_of_witness hn e e.1.1 ?_ ha_adj_U
    (by have := lemma_difference_one hn ha_adj_U; omega)
  rwa [flipEdge_adj_right_of_ne _ e hv₀_a hv₀_b]

private lemma isStrongKing_flipEdge_zero_of_even_odd {n : ℕ} (hn : Odd n) (e : EdgeSlot n)
    (ha0 : 0 < e.1.1.1) (ha : e.1.1.1 % 2 = 0) (hb : e.1.2.1 % 2 = 1) :
    (flipEdge (universalTournament n) e).IsStrongKing ⟨0, hn.pos⟩ := by
  let v₀ : Fin n := ⟨0, hn.pos⟩
  have hv₀_a : v₀ ≠ e.1.1 := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀] at this; omega
  have hv₀_b : v₀ ≠ e.1.2 := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀] at this; omega
  have ha_adj_b : (universalTournament n).Adj e.1.1 e.1.2 := by
    rw [universalTournament_adj_of_lt e.2]; omega
  have hub_U : ∀ u : Fin n, (universalTournament n).Adj u v₀ → u ≠ e.1.2 := by
    intro u hu h; have := ((universalTournament_adj_to_zero_iff hn u).mp hu).2
    rw [h] at this; omega
  refine isStrongKing_flipEdge_zero_of_bounds hn e
    (fun u hu ↦ by rwa [flipEdge_adj_right_of_ne _ e hv₀_a hv₀_b] at hu)
    (fun u hu_U ↦ twoStepCount_le_of_imp fun w hw ↦ ?_)
    (fun u hu_U ↦ twoStepCount_le_of_imp fun w hw ↦ ?_)
  · by_cases hwb : w = e.1.2
    · subst hwb
      by_cases hua : u = e.1.1
      · subst hua; have h1 := hw.1; rw [flipEdge_adj_endpoints] at h1
        exact ((universalTournament_isTournament n).isOriented.not_adj_symm ha_adj_b h1).elim
      · rwa [flipEdge_adj_left_of_ne _ e hua (hub_U u hu_U),
          flipEdge_adj_right_of_ne _ e hv₀_a hv₀_b] at hw
    · rwa [flipEdge_adj_of_ne _ e (fun h ↦ hwb h.2) (fun h ↦ hub_U u hu_U h.1),
        flipEdge_adj_right_of_ne _ e hv₀_a hv₀_b] at hw
  · by_cases hwb : w = e.1.2
    · subst hwb
      by_cases hua : u = e.1.1
      · subst hua
        exact ((universalTournament_isTournament n).isOriented.not_adj_symm ha_adj_b hw.2).elim
      · rwa [flipEdge_adj_left_of_ne _ e hv₀_a hv₀_b,
          flipEdge_adj_right_of_ne _ e hua (hub_U u hu_U)]
    · rwa [flipEdge_adj_left_of_ne _ e hv₀_a hv₀_b,
        flipEdge_adj_of_ne _ e (fun h ↦ hub_U u hu_U h.2) (fun h ↦ hwb h.1)]

private lemma not_isStrongKing_flipEdge_zero_of_odd_even {n : ℕ} (hn : Odd n) (e : EdgeSlot n)
    (ha0 : 0 < e.1.1.1) (ha : e.1.1.1 % 2 = 1) (hb : e.1.2.1 % 2 = 0) :
    ¬ (flipEdge (universalTournament n) e).IsStrongKing ⟨0, hn.pos⟩ := by
  let v₀ : Fin n := ⟨0, hn.pos⟩
  have hv₀_a : v₀ ≠ e.1.1 := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀] at this; omega
  have hv₀_b : v₀ ≠ e.1.2 := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀] at this; omega
  have hv₀_adj_a : (universalTournament n).Adj v₀ e.1.1 :=
    (universalTournament_adj_zero_iff hn e.1.1).mpr ha
  have ha_adj_b : (universalTournament n).Adj e.1.1 e.1.2 := by
    rw [universalTournament_adj_of_lt e.2]; omega
  have hb_adj_U : (universalTournament n).Adj e.1.2 v₀ :=
    (universalTournament_adj_to_zero_iff hn e.1.2).mpr ⟨lt_trans ha0 e.2, hb⟩
  have hc1 : (universalTournament n).twoStepCount v₀ e.1.2 =
      (flipEdge (universalTournament n) e).twoStepCount v₀ e.1.2 + 1 := by
    refine twoStepCount_eq_succ_of_insert (w₀ := e.1.1) ⟨hv₀_adj_a, ha_adj_b⟩ (fun h ↦ ?_)
      (fun w hwa ↦ ?_)
    · have h2 := h.2; rw [flipEdge_adj_endpoints] at h2
      exact (universalTournament_isTournament n).isOriented.not_adj_symm ha_adj_b h2
    · rw [flipEdge_adj_left_of_ne _ e hv₀_a hv₀_b,
        flipEdge_adj_of_ne _ e (fun h ↦ hwa h.1) (fun h ↦ e.2.ne.symm h.2)]
  have hc2 : (flipEdge (universalTournament n) e).twoStepCount e.1.2 v₀ =
      (universalTournament n).twoStepCount e.1.2 v₀ := by
    refine twoStepCount_eq_of_iff fun w ↦ ?_
    rw [flipEdge_adj_right_of_ne _ e hv₀_a hv₀_b]
    by_cases hwa : w = e.1.1
    · subst hwa
      have hnot := (universalTournament_isTournament n).isOriented.not_adj_symm hv₀_adj_a
      exact ⟨fun h ↦ (hnot h.2).elim, fun h ↦ (hnot h.2).elim⟩
    · rw [flipEdge_adj_of_ne _ e (fun h ↦ e.2.ne.symm h.1) (fun h ↦ hwa h.2)]
  dsimp only [v₀] at hc1 hc2 hb_adj_U
  refine not_isStrongKing_flipEdge_zero_of_witness hn e e.1.2 ?_ hb_adj_U
    (by have := lemma_difference_one hn hb_adj_U; omega)
  rwa [flipEdge_adj_right_of_ne _ e hv₀_a hv₀_b]

private lemma mem_sensitiveEdges_zero_iff {n : ℕ} (hn : Odd n) (e : EdgeSlot n) :
    e ∈ sensitiveEdges n ⟨0, hn.pos⟩ ↔
      (e.1.1.1 = 0 ∧ e.1.2.1 % 2 = 1) ∨
        (0 < e.1.1.1 ∧ e.1.1.1 % 2 = 0 ∧ e.1.2.1 % 2 = 0) ∨
        (0 < e.1.1.1 ∧ e.1.1.1 % 2 = 1 ∧ e.1.2.1 % 2 = 0) := by
  rw [mem_sensitiveEdges_iff]
  rcases Nat.eq_zero_or_pos e.1.1.1 with ha0 | hapos
  · rcases Nat.mod_two_eq_zero_or_one e.1.2.1 with hb0 | hb1
    · simp [ha0, hb0, isStrongKing_flipEdge_zero_of_zero_even hn e ha0 hb0]
    · simp [ha0, hb1, not_isStrongKing_flipEdge_zero_of_zero_odd hn e ha0 hb1]
  · rcases Nat.mod_two_eq_zero_or_one e.1.1.1 with ha0 | ha1 <;>
      rcases Nat.mod_two_eq_zero_or_one e.1.2.1 with hb0 | hb1
    · simp [hapos, hapos.ne', ha0, hb0,
        not_isStrongKing_flipEdge_zero_of_even_even hn e hapos ha0 hb0]
    · simp [hapos, hapos.ne', ha0, hb1,
        isStrongKing_flipEdge_zero_of_even_odd hn e hapos ha0 hb1]
    · simp [hapos, hapos.ne', ha1, hb0,
        not_isStrongKing_flipEdge_zero_of_odd_even hn e hapos ha1 hb0]
    · simp [hapos, hapos.ne', ha1, hb1,
        isStrongKing_flipEdge_zero_of_odd_odd hn e hapos ha1 hb1]

private lemma card_sensitiveEdges_zero_part1 {n : ℕ} (hn : Odd n) :
    (Finset.univ.filter fun e : EdgeSlot n ↦ e.1.1.1 = 0 ∧ e.1.2.1 % 2 = 1).card =
      (n - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1 - 1) / 2 = k by omega]
  have hbij : (Finset.univ.filter fun e : EdgeSlot (2 * k + 1) ↦
      e.1.1.1 = 0 ∧ e.1.2.1 % 2 = 1).card = (Finset.univ : Finset (Fin k)).card := by
    symm
    refine Finset.card_bij (fun j _ ↦
        ⟨(⟨0, by omega⟩, ⟨2 * j.1 + 1, by omega⟩), by simp [Fin.lt_def]⟩) ?_ ?_ ?_
    · intro j _; simp
    · intro j₁ _ j₂ _ heq
      have h := congrArg (fun e : EdgeSlot (2 * k + 1) ↦ e.1.2.1) heq
      dsimp only at h; exact Fin.ext (by omega)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      have he2 : e.1.2.1 < 2 * k + 1 := e.1.2.2
      exact ⟨⟨e.1.2.1 / 2, by omega⟩, Finset.mem_univ _,
        Subtype.ext (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  induction n with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ m => simp; ring
    omega

private lemma card_pair_lt_eq (k : ℕ) :
    (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).card = Nat.choose k 2 := by
  have hfilter :
      (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2) =
        Finset.filter (fun p : Fin k × Fin k ↦ p.1 < p.2)
          ((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ) := by ext p; simp
  rw [hfilter, Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin]

private lemma card_sensitiveEdges_zero_part4 {n : ℕ} (hn : Odd n) :
    (Finset.univ.filter fun e : EdgeSlot n ↦
        0 < e.1.1.1 ∧ e.1.1.1 % 2 = 0 ∧ e.1.2.1 % 2 = 0).card =
      Nat.choose ((n - 1) / 2) 2 := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k + 1 - 1) / 2 = k by omega, ← card_pair_lt_eq k]
  symm
  refine Finset.card_bij (fun p hp ↦
      ⟨(⟨2 * p.1.1 + 2, by omega⟩, ⟨2 * p.2.1 + 2, by omega⟩), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp ⊢; omega⟩)
    (fun p _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega) ?_ ?_
  · intro p₁ _ p₂ _ heq
    have h1 := congrArg (fun e : EdgeSlot (2 * k + 1) ↦ e.1.1.1) heq
    have h2 := congrArg (fun e : EdgeSlot (2 * k + 1) ↦ e.1.2.1) heq
    dsimp only at h1 h2; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have he1 : e.1.1.1 < e.1.2.1 := e.2; have he2 : e.1.2.1 < 2 * k + 1 := e.1.2.2
    refine ⟨(⟨(e.1.1.1 - 2) / 2, by omega⟩, ⟨(e.1.2.1 - 2) / 2, by omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
    · exact Subtype.ext (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))

private lemma card_pair_le_eq (k : ℕ) :
    (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≤ p.2).card = k * (k + 1) / 2 := by
  let S_le : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let S_gt : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint S_le S_gt :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2
  have hunion : S_le ∪ S_gt = Finset.univ := by
    ext p; simp only [S_le, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt p.1 p.2⟩
  have hgt_eq : S_gt.card = Nat.choose k 2 := by
    rw [← card_pair_lt_eq k]
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun _ _ _ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      (fun p hp ↦ ⟨(p.2, p.1), by
        simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩)
  have hsum : S_le.card + Nat.choose k 2 = k * k := by
    rw [← hgt_eq, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  have hchoose := two_mul_choose_two k; have hk_le : k ≤ k * k := Nat.le_mul_self k
  have hmul1 : k * (k + 1) = k * k + k := by ring
  have hmul2 : k * (k - 1) + k = k * k := by cases k with | zero => simp | succ m => simp; ring
  change S_le.card = _; omega

private lemma card_sensitiveEdges_zero_part6 {n : ℕ} (hn : Odd n) :
    (Finset.univ.filter fun e : EdgeSlot n ↦
        0 < e.1.1.1 ∧ e.1.1.1 % 2 = 1 ∧ e.1.2.1 % 2 = 0).card =
      (n ^ 2 - 1) / 8 := by
  obtain ⟨k, rfl⟩ := hn
  have hring : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  have hsq : ((2 * k + 1) ^ 2 - 1) / 8 = k * (k + 1) / 2 := by omega
  rw [hsq, ← card_pair_le_eq k]
  symm
  refine Finset.card_bij (fun p hp ↦
      ⟨(⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 2, by omega⟩), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hp ⊢
        rw [Fin.lt_def]; dsimp only; omega⟩)
    (fun p _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega) ?_ ?_
  · intro p₁ _ p₂ _ heq
    have h1 := congrArg (fun e : EdgeSlot (2 * k + 1) ↦ e.1.1.1) heq
    have h2 := congrArg (fun e : EdgeSlot (2 * k + 1) ↦ e.1.2.1) heq
    dsimp only at h1 h2; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have he1 : e.1.1.1 < e.1.2.1 := e.2; have he2 : e.1.2.1 < 2 * k + 1 := e.1.2.2
    refine ⟨(⟨(e.1.1.1 - 1) / 2, by omega⟩, ⟨(e.1.2.1 - 2) / 2, by omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    · exact Subtype.ext (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))

private lemma odd_sensitiveEdges_arith (n : ℕ) (hn : Odd n) :
    (n - 1) / 2 + Nat.choose ((n - 1) / 2) 2 + (n ^ 2 - 1) / 8 = (n ^ 2 - 1) / 4 ∧
      4 * ((n ^ 2 - 1) / 4) = n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hring : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  have hc := two_mul_choose_two k
  have hring2 : k * (k - 1) + 2 * k = k * (k + 1) := by
    cases k with | zero => simp | succ m => simp; ring
  refine ⟨?_, by omega⟩
  rw [show (2 * k + 1 - 1) / 2 = k by omega,
    show ((2 * k + 1) ^ 2 - 1) / 8 = k * (k + 1) / 2 by omega,
    show ((2 * k + 1) ^ 2 - 1) / 4 = k * (k + 1) by omega]
  omega

private lemma card_sensitiveEdges_zero {n : ℕ} (hn : Odd n) :
    (sensitiveEdges n ⟨0, hn.pos⟩).card = (n ^ 2 - 1) / 4 := by
  let S₁ : Finset (EdgeSlot n) := Finset.univ.filter fun e ↦ e.1.1.1 = 0 ∧ e.1.2.1 % 2 = 1
  let S₄ : Finset (EdgeSlot n) :=
    Finset.univ.filter fun e ↦ 0 < e.1.1.1 ∧ e.1.1.1 % 2 = 0 ∧ e.1.2.1 % 2 = 0
  let S₆ : Finset (EdgeSlot n) :=
    Finset.univ.filter fun e ↦ 0 < e.1.1.1 ∧ e.1.1.1 % 2 = 1 ∧ e.1.2.1 % 2 = 0
  have hdisj46 : Disjoint S₄ S₆ := Finset.disjoint_filter.mpr fun _ _ h4 h6 ↦ by omega
  have hdisj1_46 : Disjoint S₁ (S₄ ∪ S₆) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h4 ↦ by omega,
      Finset.disjoint_filter.mpr fun _ _ h1 h6 ↦ by omega⟩
  have hunion : sensitiveEdges n ⟨0, hn.pos⟩ = S₁ ∪ (S₄ ∪ S₆) := by
    ext e; rw [mem_sensitiveEdges_zero_iff hn e]
    simp only [S₁, S₄, S₆, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hunion, Finset.card_union_of_disjoint hdisj1_46, Finset.card_union_of_disjoint hdisj46,
    card_sensitiveEdges_zero_part1 hn, card_sensitiveEdges_zero_part4 hn,
    card_sensitiveEdges_zero_part6 hn, ← add_assoc]
  exact (odd_sensitiveEdges_arith n hn).1

/-- For odd $n$ and every vertex $v$ in $U_n$, the set $D(v)$ of single-edge reversals that
destroy the strong-king status of $v$ has cardinality $(n^2 - 1)/4$. -/
theorem lemma_size_of_dv {n : ℕ} (hn : Odd n) (v : Fin n) :
    (sensitiveEdges n v).card = (n ^ 2 - 1) / 4 := by
  let v₀ : Fin n := ⟨0, hn.pos⟩
  let i : ℤ := (v.1 : ℤ)
  have hv_shift : universalShiftAut hn i v₀ = v := by
    apply Fin.ext; rw [universalShiftAut_apply, cyclicShiftPerm_natCast]
    dsimp [v₀]; rw [zero_add, Nat.mod_eq_of_lt v.2]
  have hcard_eq : (sensitiveEdges n v).card = (sensitiveEdges n v₀).card := by
    symm
    refine Finset.card_bij (fun e _ ↦ shiftEdgeSlot i e)
      (fun e he ↦ ?_) (fun _ _ _ _ h ↦ (shiftEdgeSlot_bijective i).1 h) fun e' he' ↦ ?_
    · rw [mem_sensitiveEdges_iff] at he ⊢
      exact fun hsk ↦ he ((flipEdgeIsoShift hn i e).isStrongKing_iff.mp (hv_shift.symm ▸ hsk))
    · obtain ⟨e, rfl⟩ := (shiftEdgeSlot_bijective i).2 e'
      refine ⟨e, ?_, rfl⟩; rw [mem_sensitiveEdges_iff] at he' ⊢; rw [← hv_shift] at he'
      exact fun hsk ↦ he' ((flipEdgeIsoShift hn i e).isStrongKing_iff.mpr hsk)
  exact hcard_eq.trans (card_sensitiveEdges_zero hn)

/-- Cleared-denominator identity $4 |D(v)| = n^2 - 1$ for odd $n$ and every vertex $v$ of $U_n$. -/
theorem four_mul_card_sensitiveEdges {n : ℕ} (hn : Odd n) (v : Fin n) :
    4 * (sensitiveEdges n v).card = n ^ 2 - 1 := by
  rw [lemma_size_of_dv hn v]; exact (odd_sensitiveEdges_arith n hn).2

end SensitiveEdges

/-! ### 3. Hard Distribution $\mu$ and Yao Distributional Lower Bound -/

section HardDistribution

/-- Orientation bitstring of the single-edge-flipped tournament $U_n^e$. -/
noncomputable def flipBitSlot (n : ℕ) (e : EdgeSlot n) : EdgeSlot n → Bool :=
  Function.update (bitsOfTournament (universalTournament n)) e
    (!bitsOfTournament (universalTournament n) e)

/-- Definitional unfolding of `flipBitSlot`. -/
lemma flipBitSlot_def (n : ℕ) (e : EdgeSlot n) :
    flipBitSlot n e =
      Function.update (bitsOfTournament (universalTournament n)) e
        (!bitsOfTournament (universalTournament n) e) := rfl

private lemma tournamentOfBits_flipBitSlot (n : ℕ) (e : EdgeSlot n) :
    tournamentOfBits n (flipBitSlot n e) = flipEdge (universalTournament n) e := by
  rw [flipBitSlot_def, ← flipEdge_tournamentOfBits,
    tournamentOfBits_bitsOfTournament (universalTournament_isTournament n)]

private lemma flipBitSlot_injective (n : ℕ) : Function.Injective (flipBitSlot n) := by
  intro e₁ e₂ h; by_contra hne; have h1 := congrFun h e₁
  simp only [flipBitSlot_def, Function.update_self, Function.update_of_ne hne] at h1
  cases bitsOfTournament (universalTournament n) e₁ <;> simp at h1

private lemma flipBitSlot_ne_bitsOfTournament (n : ℕ) (e : EdgeSlot n) :
    flipBitSlot n e ≠ bitsOfTournament (universalTournament n) := by
  intro h; have h1 := congrFun h e
  simp only [flipBitSlot_def, Function.update_self] at h1
  cases bitsOfTournament (universalTournament n) e <;> simp at h1

/-- Hard input probability distribution $\mu$ on `EdgeSlot n → Bool`, assigning weight
$\binom{n}{2}^{-1}$ to each of the $\binom{n}{2}$ single-edge reversals of $U_n$ and $0$ elsewhere.
-/
noncomputable def strongKingHardDist (n : ℕ) (x : EdgeSlot n → Bool) : ℝ := by
  classical
  exact if ∃ e : EdgeSlot n, x = flipBitSlot n e then (Nat.choose n 2 : ℝ)⁻¹ else 0

/-- Definitional unfolding of `strongKingHardDist`. -/
lemma strongKingHardDist_def (n : ℕ) (x : EdgeSlot n → Bool) :
    strongKingHardDist n x =
      by classical exact
        if ∃ e : EdgeSlot n, x = flipBitSlot n e then (Nat.choose n 2 : ℝ)⁻¹ else 0 := rfl

/-- Evaluation of `strongKingHardDist n` on a single-edge reversal `flipBitSlot n e`. -/
@[simp, grind =]
theorem strongKingHardDist_flipBitSlot (n : ℕ) (e : EdgeSlot n) :
    strongKingHardDist n (flipBitSlot n e) = (Nat.choose n 2 : ℝ)⁻¹ := by
  classical rw [strongKingHardDist_def]; split_ifs with h; exacts [rfl, (h ⟨e, rfl⟩).elim]

private lemma strongKingHardDist_of_not_exists (n : ℕ) {x : EdgeSlot n → Bool}
    (hx : ¬ ∃ e : EdgeSlot n, x = flipBitSlot n e) : strongKingHardDist n x = 0 := by
  classical rw [strongKingHardDist_def]; split_ifs; rfl

private lemma strongKingHardDist_nonneg (n : ℕ) (x : EdgeSlot n → Bool) :
    0 ≤ strongKingHardDist n x := by
  classical rw [strongKingHardDist_def]; split_ifs <;> positivity

/-- For every $n \ge 2$, `strongKingHardDist n` is a probability weight vector on
`EdgeSlot n → Bool`. -/
theorem isProbVec_strongKingHardDist {n : ℕ} (hn2 : 2 ≤ n) :
    QueryComplexity.IsProbVec (strongKingHardDist n) := by
  classical
  refine ⟨strongKingHardDist_nonneg n, ?_⟩
  let S : Finset (EdgeSlot n → Bool) := Finset.univ.image (flipBitSlot n)
  have hsub :
      ∑ x ∈ S, strongKingHardDist n x = ∑ x : EdgeSlot n → Bool, strongKingHardDist n x := by
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦
      strongKingHardDist_of_not_exists n ?_
    rintro ⟨e, rfl⟩; exact hx (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩)
  rw [← hsub, Finset.sum_image (fun e₁ _ e₂ _ h ↦ flipBitSlot_injective n h)]
  simp only [strongKingHardDist_flipBitSlot, Finset.sum_const, Finset.card_univ, card_edgeSlot,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Nat.choose_pos hn2)).ne'

private lemma mul_pred_le_sq_sub_one (n : ℕ) : n * (n - 1) ≤ n ^ 2 - 1 := by
  cases n with
  | zero => omega
  | succ k =>
    have hsub : k + 1 - 1 = k := by omega
    have hring : (k + 1) * k + (k + 1) = (k + 1) ^ 2 := by ring
    rw [hsub]; omega

/-- Any deterministic decision tree of depth less than $n(n - 1)/12$ incurs distributional error
strictly greater than $1/3$ against `strongKingRel n` under `strongKingHardDist n` for odd
$n \ge 3$. -/
theorem one_third_lt_distError_strongKingHardDist {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    (T : QueryComplexity.DTree (EdgeSlot n) Bool (Fin n))
    (hT : 12 * T.depth < n * (n - 1)) :
    (1 / 3 : ℝ) < T.distError (strongKingHardDist n) (strongKingRel n) := by
  classical
  let x₀ : EdgeSlot n → Bool := bitsOfTournament (universalTournament n)
  let v : Fin n := T.eval x₀
  let Q : Finset (EdgeSlot n) := T.queriedSet x₀
  let E_err : Finset (EdgeSlot n) := sensitiveEdges n v \ Q
  have hQ_le : Q.card ≤ T.depth := T.card_queriedSet_le_depth x₀
  have hsub_union : sensitiveEdges n v ⊆ E_err ∪ Q := fun e he ↦
    if hq : e ∈ Q then Finset.mem_union_right _ hq
    else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hq⟩)
  have hcard_le : (sensitiveEdges n v).card ≤ E_err.card + T.depth := by
    have := (Finset.card_le_card hsub_union).trans (Finset.card_union_le E_err Q); omega
  have herr_eval : ∀ e ∈ E_err, ¬ strongKingRel n (flipBitSlot n e) (T.eval (flipBitSlot n e)) := by
    intro e he; obtain ⟨he_sens, he_notQ⟩ := Finset.mem_sdiff.mp he
    have heval : T.eval (flipBitSlot n e) = v := T.eval_eq_of_eqOn_queriedSet fun e' he' ↦ by
      simp [flipBitSlot_def, x₀, Function.update_of_ne (fun h : e' = e ↦ he_notQ (h ▸ he'))]
    rw [heval, strongKingRel_def, tournamentOfBits_flipBitSlot]
    exact (mem_sensitiveEdges_iff n v e).mp he_sens
  let S_err : Finset (EdgeSlot n → Bool) := E_err.image (flipBitSlot n)
  have hdist_ge :
      (E_err.card : ℝ) * (Nat.choose n 2 : ℝ)⁻¹ ≤
        T.distError (strongKingHardDist n) (strongKingRel n) := by
    rw [QueryComplexity.DTree.distError_eq_sum_ite]
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_err)
      (f := fun x : EdgeSlot n → Bool ↦
        if strongKingRel n x (T.eval x) then 0 else strongKingHardDist n x)
      (fun x _ _ ↦ by split_ifs; exacts [le_rfl, strongKingHardDist_nonneg n x])
    have hsum_eq :
        (∑ x ∈ S_err, if strongKingRel n x (T.eval x) then 0 else strongKingHardDist n x) =
          (E_err.card : ℝ) * (Nat.choose n 2 : ℝ)⁻¹ := by
      rw [Finset.sum_image (fun e₁ _ e₂ _ h ↦ flipBitSlot_injective n h),
        Finset.sum_congr rfl fun e he ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (herr_eval e he h),
            strongKingHardDist_flipBitSlot],
        Finset.sum_const, nsmul_eq_mul]
    exact hsum_eq ▸ hsum_le
  have hchoose_lt : Nat.choose n 2 < 3 * E_err.card := by
    have h4dv := four_mul_card_sensitiveEdges hn v
    have hchoose := two_mul_choose_two n
    have hnsq := mul_pred_le_sq_sub_one n
    omega
  have hchoose_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hfrac_lt : (1 / 3 : ℝ) < (E_err.card : ℝ) * (Nat.choose n 2 : ℝ)⁻¹ := by
    have hcast : (Nat.choose n 2 : ℝ) < 3 * (E_err.card : ℝ) := by exact_mod_cast hchoose_lt
    rw [← div_eq_mul_inv, lt_div_iff₀ hchoose_pos]; linarith
  exact hfrac_lt.trans_le hdist_ge

/-- For every odd $n \ge 3$, $n(n - 1) \le 12\,\mathrm{R}(\mathrm{STRONG\text{-}KING}_n)$. -/
theorem mul_randStrongKingComplexity_of_odd {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    n * (n - 1) ≤ 12 * randStrongKingComplexity n := by
  have hk : (n * (n - 1) + 11) / 12 ≤ randStrongKingComplexity n := by
    rw [randStrongKingComplexity_def, randQueryComplexity_def]
    exact lemma_yao_lower_bound_of_distError (by norm_num) (strongKingRel_total (by omega))
      (isProbVec_strongKingHardDist (by omega)) fun T hTd ↦
        one_third_lt_distError_strongKingHardDist hn hn3 T (by omega)
  omega

end HardDistribution

/-! ### 4. Even-$n$ Sink Reduction and $\Theta(n^2)$ Query Complexity -/

section Asymptotics

private noncomputable def sinkEmbed (m : ℕ) (x : EdgeSlot m → Bool) : EdgeSlot (m + 1) → Bool :=
  fun e' ↦
    if h : e'.1.2.1 < m then x ⟨(⟨e'.1.1.1, lt_trans e'.2 h⟩, ⟨e'.1.2.1, h⟩), e'.2⟩ else true

private def sinkProj {m : ℕ} (hm : 1 ≤ m) (o' : Fin (m + 1)) : Fin m :=
  if h : o'.1 < m then ⟨o'.1, h⟩ else ⟨0, hm⟩

private lemma sinkEmbed_hquery (m : ℕ) (e' : EdgeSlot (m + 1)) :
    (∃ e : EdgeSlot m, ∀ x : EdgeSlot m → Bool, sinkEmbed m x e' = x e) ∨
      (∃ b : Bool, ∀ x : EdgeSlot m → Bool, sinkEmbed m x e' = b) := by
  by_cases h : e'.1.2.1 < m
  · exact .inl ⟨⟨(⟨e'.1.1.1, lt_trans e'.2 h⟩, ⟨e'.1.2.1, h⟩), e'.2⟩,
      fun _ ↦ by dsimp only [sinkEmbed]; split_ifs; rfl⟩
  · exact .inr ⟨true, fun _ ↦ by dsimp only [sinkEmbed]; split_ifs; rfl⟩

private lemma tournamentOfBits_sinkEmbed_castSucc (m : ℕ) (x : EdgeSlot m → Bool) (u v : Fin m) :
    (tournamentOfBits (m + 1) (sinkEmbed m x)).Adj u.castSucc v.castSucc ↔
      (tournamentOfBits m x).Adj u v := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · rw [tournamentOfBits_adj_of_lt _ (Fin.castSucc_lt_castSucc_iff.mpr hlt),
      tournamentOfBits_adj_of_lt _ hlt]
    dsimp only [sinkEmbed]; have hv : (v.castSucc).1 < m := v.2; split_ifs; rfl
  · simp [(tournamentOfBits_isTournament (m + 1) (sinkEmbed m x)).isLoopless.not_adj_self,
      (tournamentOfBits_isTournament m x).isLoopless.not_adj_self]
  · rw [tournamentOfBits_adj_of_gt _ (Fin.castSucc_lt_castSucc_iff.mpr hgt),
      tournamentOfBits_adj_of_gt _ hgt]
    dsimp only [sinkEmbed]; have hu : (u.castSucc).1 < m := u.2; split_ifs; rfl

private lemma tournamentOfBits_sinkEmbed_adj_last (m : ℕ) (x : EdgeSlot m → Bool) (u : Fin m) :
    (tournamentOfBits (m + 1) (sinkEmbed m x)).Adj u.castSucc (Fin.last m) := by
  rw [tournamentOfBits_adj_of_lt _ (Fin.castSucc_lt_last u)]
  dsimp only [sinkEmbed]; have hnot : ¬ (Fin.last m).1 < m := by simp
  split_ifs; rfl

private lemma tournamentOfBits_sinkEmbed_not_last_adj (m : ℕ) (x : EdgeSlot m → Bool)
    (w : Fin (m + 1)) :
    ¬ (tournamentOfBits (m + 1) (sinkEmbed m x)).Adj (Fin.last m) w := by
  by_cases hw : w = Fin.last m
  · subst hw
    exact (tournamentOfBits_isTournament (m + 1) (sinkEmbed m x)).isLoopless.not_adj_self _
  · have hw_lt : w.1 < m := by
      have := w.2; have hne : w.1 ≠ m := fun h ↦ hw (Fin.ext h); omega
    rw [show w = (⟨w.1, hw_lt⟩ : Fin m).castSucc from Fin.ext rfl]
    exact (tournamentOfBits_isTournament (m + 1) (sinkEmbed m x)).isOriented.not_adj_symm
      (tournamentOfBits_sinkEmbed_adj_last m x ⟨w.1, hw_lt⟩)

private lemma tournamentOfBits_sinkEmbed_twoStepCount (m : ℕ) (x : EdgeSlot m → Bool)
    (u v : Fin m) :
    (tournamentOfBits (m + 1) (sinkEmbed m x)).twoStepCount u.castSucc v.castSucc =
      (tournamentOfBits m x).twoStepCount u v := by
  rw [Digraph.twoStepCount_eq_card_filter, Digraph.twoStepCount_eq_card_filter]
  symm
  refine Finset.card_bij (fun w _ ↦ w.castSucc) ?_ (fun _ _ _ _ h ↦ Fin.castSucc_injective m h) ?_
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨(tournamentOfBits_sinkEmbed_castSucc m x u w).mpr hw.1,
      (tournamentOfBits_sinkEmbed_castSucc m x w v).mpr hw.2⟩
  · intro w' hw'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
    have hw'_ne : w' ≠ Fin.last m := fun h ↦
      tournamentOfBits_sinkEmbed_not_last_adj m x v.castSucc (h ▸ hw'.2)
    have hw'_lt : w'.1 < m := by
      have := w'.2; have hne : w'.1 ≠ m := fun h ↦ hw'_ne (Fin.ext h); omega
    let w : Fin m := ⟨w'.1, hw'_lt⟩
    have hw'_eq : w' = w.castSucc := Fin.ext rfl
    refine ⟨w, ?_, hw'_eq.symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hw'_eq] at hw'
    exact ⟨(tournamentOfBits_sinkEmbed_castSucc m x u w).mp hw'.1,
      (tournamentOfBits_sinkEmbed_castSucc m x w v).mp hw'.2⟩

private lemma sinkEmbed_hsim {m : ℕ} (hm : 1 ≤ m) (x : EdgeSlot m → Bool) (o' : Fin (m + 1))
    (ho' : strongKingRel (m + 1) (sinkEmbed m x) o') :
    strongKingRel m x (sinkProj hm o') := by
  rw [strongKingRel_def] at ho'
  have ho'_ne : o' ≠ Fin.last m := by
    intro heq; subst heq
    have hlt := ho'.twoStepCount_lt (tournamentOfBits_sinkEmbed_adj_last m x ⟨0, hm⟩)
    have hzero : (tournamentOfBits (m + 1) (sinkEmbed m x)).twoStepCount
        (Fin.last m) (⟨0, hm⟩ : Fin m).castSucc = 0 := by
      rw [Digraph.twoStepCount_eq_zero_iff]
      exact fun w hw ↦ tournamentOfBits_sinkEmbed_not_last_adj m x w hw.1
    omega
  have ho'_lt : o'.1 < m := by
    have := o'.2; have hne : o'.1 ≠ m := fun h ↦ ho'_ne (Fin.ext h); omega
  have hproj_eq : (sinkProj hm o').castSucc = o' := by
    apply Fin.ext; dsimp only [sinkProj]; split_ifs; rfl
  rw [strongKingRel_iff]
  intro u hu
  have hu' : (tournamentOfBits (m + 1) (sinkEmbed m x)).Adj u.castSucc (sinkProj hm o').castSucc :=
    (tournamentOfBits_sinkEmbed_castSucc m x u (sinkProj hm o')).mpr hu
  rw [hproj_eq] at hu'
  have hlt := ho'.twoStepCount_lt hu'
  rwa [← hproj_eq, tournamentOfBits_sinkEmbed_twoStepCount,
    tournamentOfBits_sinkEmbed_twoStepCount] at hlt

/-- Deterministic strong-king query complexity is monotone in the number of vertices for
$m \ge 1$. -/
theorem detStrongKingComplexity_le_succ {m : ℕ} (hm : 1 ≤ m) :
    detStrongKingComplexity m ≤ detStrongKingComplexity (m + 1) :=
  QueryComplexity.DTree.le_relQueryComplexity_of_simulation_of_total
    (sinkEmbed m) (sinkProj hm) (sinkEmbed_hsim hm) (sinkEmbed_hquery m)
    (strongKingRel_total (by omega))

/-- Randomized strong-king query complexity is monotone in the number of vertices for
$m \ge 1$. -/
theorem randStrongKingComplexity_le_succ {m : ℕ} (hm : 1 ≤ m) :
    randStrongKingComplexity m ≤ randStrongKingComplexity (m + 1) :=
  QueryComplexity.le_relQueryComplexity_of_simulation_of_total (by norm_num)
    (sinkEmbed m) (sinkProj hm) (sinkEmbed_hsim hm) (sinkEmbed_hquery m)
    (strongKingRel_total (by omega))

/-- On a $1$-vertex tournament, deterministic strong-king query complexity is $0$. -/
theorem detStrongKingComplexity_one : detStrongKingComplexity 1 = 0 := by
  refine QueryComplexity.DTree.relQueryComplexity_eq_zero_of_const (0 : Fin 1) fun x ↦ ?_
  rw [strongKingRel_iff]
  exact fun u hu ↦ ((tournamentOfBits_isTournament 1 x).isLoopless.not_adj_self 0
    (Subsingleton.elim u 0 ▸ hu)).elim

/-- On a $1$-vertex tournament, randomized strong-king query complexity is $0$. -/
theorem randStrongKingComplexity_one : randStrongKingComplexity 1 = 0 :=
  Nat.eq_zero_of_le_zero ((randQueryComplexity_le_det (strongKingRel_total le_rfl)).trans_eq
    detStrongKingComplexity_one)

/-- On $2$-vertex tournaments, randomized strong-king query complexity is at least $1$. -/
theorem one_le_randStrongKingComplexity_two : 1 ≤ randStrongKingComplexity 2 := by
  classical
  rw [randStrongKingComplexity_def, randQueryComplexity_def]
  let μ : (EdgeSlot 2 → Bool) → ℝ := fun _ ↦ (Fintype.card (EdgeSlot 2 → Bool) : ℝ)⁻¹
  refine lemma_yao_lower_bound_of_distError (by norm_num) (strongKingRel_total (by omega))
    QueryComplexity.isProbVec_unif fun T hT ↦ ?_
  cases T with
  | leaf v =>
    let x : EdgeSlot 2 → Bool := fun _ ↦ decide (v = 1)
    have hnot : ¬ strongKingRel 2 x v := by
      rw [strongKingRel_iff]; push Not
      fin_cases v
      · refine ⟨1, ?_, by rw [Digraph.twoStepCount_eq_card_filter,
          Digraph.twoStepCount_eq_card_filter]; decide⟩
        change (tournamentOfBits 2 x).Adj 1 0
        rw [tournamentOfBits_adj_of_gt _ (by decide : (0 : Fin 2) < 1)]; simp [x]
      · refine ⟨0, ?_, by rw [Digraph.twoStepCount_eq_card_filter,
          Digraph.twoStepCount_eq_card_filter]; decide⟩
        change (tournamentOfBits 2 x).Adj 0 1
        rw [tournamentOfBits_adj_of_lt _ (by decide : (0 : Fin 2) < 1)]; simp [x]
    have hcard : Fintype.card (EdgeSlot 2 → Bool) = 2 := by
      rw [Fintype.card_fun, Fintype.card_bool, card_edgeSlot]; decide
    have hμ_val : μ x = (1 / 2 : ℝ) := by dsimp [μ]; rw [hcard]; norm_num
    have hle : μ x ≤ (QueryComplexity.DTree.leaf v).distError μ (strongKingRel 2) := by
      rw [QueryComplexity.DTree.distError_eq_sum_ite]
      have hsingle := Finset.single_le_sum (f := fun y : EdgeSlot 2 → Bool ↦
          if strongKingRel 2 y ((QueryComplexity.DTree.leaf v).eval y) then 0 else μ y)
        (fun y _ ↦ by split_ifs; exacts [le_rfl, inv_nonneg.mpr (Nat.cast_nonneg _)])
        (Finset.mem_univ x)
      rwa [QueryComplexity.DTree.eval_leaf,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hsingle
    linarith
  | node _ _ => rw [QueryComplexity.DTree.depth_node] at hT; omega

/-- On $2$-vertex tournaments, deterministic strong-king query complexity is at least $1$. -/
theorem one_le_detStrongKingComplexity_two : 1 ≤ detStrongKingComplexity 2 :=
  one_le_randStrongKingComplexity_two.trans
    (randQueryComplexity_le_det (strongKingRel_total (by omega)))

private lemma nat_sq_le_forty_eight_mul_rand {n : ℕ} (hn : 2 ≤ n) :
    n ^ 2 ≤ 48 * randStrongKingComplexity n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have := one_le_randStrongKingComplexity_two; omega
  · by_cases hodd : Odd n
    · have h12 := mul_randStrongKingComplexity_of_odd hodd hn3
      have hsub : (n - 1) + 1 = n := by omega
      have hnsq : n ^ 2 ≤ 2 * (n * (n - 1)) := by nlinarith
      omega
    · have hn_not_odd : n % 2 ≠ 1 := fun h ↦ hodd (Nat.odd_iff.mpr h)
      let m : ℕ := n - 1
      have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
      have hn_eq : m + 1 = n := by omega
      have hmono : randStrongKingComplexity m ≤ randStrongKingComplexity n := by
        simpa only [hn_eq] using randStrongKingComplexity_le_succ (by omega : 1 ≤ m)
      have h12 := mul_randStrongKingComplexity_of_odd hm_odd (by omega)
      have hnsq : n ^ 2 ≤ 4 * (m * (m - 1)) := by
        obtain ⟨k, hk⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        have hsub : k + 3 - 1 = k + 2 := by omega
        rw [← hn_eq, hk, hsub]; nlinarith
      omega

/-- Explicit quadratic finite-$n$ lower bound $\mathrm{R}(\mathrm{STRONG\text{-}KING}_n) \ge n^2/48$
for all $n \ge 2$. -/
theorem strongKing_quadratic_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (1 / 48 : ℝ) * (n : ℝ) ^ 2 ≤ (randStrongKingComplexity n : ℝ) := by
  have hnat : (n ^ 2 : ℝ) ≤ 48 * (randStrongKingComplexity n : ℝ) := by
    exact_mod_cast nat_sq_le_forty_eight_mul_rand hn
  linarith

/-- Explicit quadratic finite-$n$ lower bound $\mathrm{D}(\mathrm{STRONG\text{-}KING}_n) \ge n^2/48$
for all $n \ge 2$. -/
theorem detStrongKing_quadratic_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    (1 / 48 : ℝ) * (n : ℝ) ^ 2 ≤ (detStrongKingComplexity n : ℝ) :=
  (strongKing_quadratic_lower_bound hn).trans
    (Nat.cast_le.mpr (randQueryComplexity_le_det (strongKingRel_total (by omega))))

private lemma detStrongKingComplexity_le_sq {n : ℕ} (hn : 1 ≤ n) :
    (detStrongKingComplexity n : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hle : detStrongKingComplexity n ≤ n ^ 2 := by
    have := detStrongKingComplexity_le hn; have := two_mul_choose_two n
    have hnsq := mul_pred_le_sq_sub_one n
    omega
  exact_mod_cast hle

private lemma isTheta_sq_of_bounds (f : ℕ → ℕ)
    (hup : ∀ n : ℕ, 2 ≤ n → (f n : ℝ) ≤ (n : ℝ) ^ 2)
    (hlow : ∀ n : ℕ, 2 ≤ n → (1 / 48 : ℝ) * (n : ℝ) ^ 2 ≤ (f n : ℝ)) :
    (fun n : ℕ ↦ (f n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.antisymm
    (Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩))
    (Asymptotics.IsBigO.of_bound 48 (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩))
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _), one_mul]
    exact hup n hn
  · rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have := hlow n hn; linarith

/-- The randomized query complexity of finding a strong king in an $n$-vertex tournament is
$\Theta(n^2)$. -/
theorem theorem_randomised_strong_king :
    (fun n : ℕ ↦ (randStrongKingComplexity n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  isTheta_sq_of_bounds randStrongKingComplexity
    (fun n hn ↦ (Nat.cast_le.mpr (randQueryComplexity_le_det
      (strongKingRel_total (by omega)))).trans (detStrongKingComplexity_le_sq (by omega)))
    fun _ hn ↦ strongKing_quadratic_lower_bound hn

/-- Reindexed `Fin`-input formulation of the $\Theta(n^2)$ randomized query complexity bound for
finding a strong king in an $n$-vertex tournament. -/
theorem theorem_randomised_strong_king_fin :
    (fun n : ℕ ↦ (randQueryComplexity (strongKingRelFin n) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  simpa only [← randStrongKingComplexity_eq_fin] using theorem_randomised_strong_king

/-- The deterministic query complexity of finding a strong king in an $n$-vertex tournament is
$\Theta(n^2)$. -/
theorem corollary_deterministic_strong_king :
    (fun n : ℕ ↦ (detStrongKingComplexity n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  isTheta_sq_of_bounds detStrongKingComplexity
    (fun _ hn ↦ detStrongKingComplexity_le_sq (by omega))
    fun _ hn ↦ detStrongKing_quadratic_lower_bound hn

/-- Reindexed `Fin`-input formulation of the $\Theta(n^2)$ deterministic query complexity bound
for finding a strong king in an $n$-vertex tournament. -/
theorem corollary_deterministic_strong_king_fin :
    (fun n : ℕ ↦ (detQueryComplexity (strongKingRelFin n) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  simpa only [← detStrongKingComplexity_eq_fin] using corollary_deterministic_strong_king

end Asymptotics

/-! ### 5. Source-Errata Counterexamples -/

section Errata

/-- Two-tier weight assignment on `EdgeSlot n → Bool` assigning mass `w₀` to $U_n$, mass `w₁`
to each single-edge reversal $U_n^e$, and `0` elsewhere. -/
noncomputable def paperTwoTierWeight (n : ℕ) (w₀ w₁ : ℝ) (x : EdgeSlot n → Bool) : ℝ := by
  classical
  exact if x = bitsOfTournament (universalTournament n) then w₀
    else if ∃ e : EdgeSlot n, x = flipBitSlot n e then w₁
    else 0

/-- Definitional unfolding of `paperTwoTierWeight`. -/
lemma paperTwoTierWeight_def (n : ℕ) (w₀ w₁ : ℝ) (x : EdgeSlot n → Bool) :
    paperTwoTierWeight n w₀ w₁ x =
      by classical exact
        if x = bitsOfTournament (universalTournament n) then w₀
        else if ∃ e : EdgeSlot n, x = flipBitSlot n e then w₁
        else 0 := rfl

private lemma paperTwoTierWeight_self (n : ℕ) (w₀ w₁ : ℝ) :
    paperTwoTierWeight n w₀ w₁ (bitsOfTournament (universalTournament n)) = w₀ := by
  classical rw [paperTwoTierWeight_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private lemma paperTwoTierWeight_flipBitSlot (n : ℕ) (w₀ w₁ : ℝ) (e : EdgeSlot n) :
    paperTwoTierWeight n w₀ w₁ (flipBitSlot n e) = w₁ := by
  classical rw [paperTwoTierWeight_def]; split_ifs with h1 h2
  exacts [(flipBitSlot_ne_bitsOfTournament n e h1).elim, rfl, (h2 ⟨e, rfl⟩).elim]

private lemma paperTwoTierWeight_of_ne (n : ℕ) (w₀ w₁ : ℝ) {x : EdgeSlot n → Bool}
    (hx1 : x ≠ bitsOfTournament (universalTournament n))
    (hx2 : ¬ ∃ e : EdgeSlot n, x = flipBitSlot n e) :
    paperTwoTierWeight n w₀ w₁ x = 0 := by
  classical rw [paperTwoTierWeight_def, ite_eq_right_iff.mpr fun h ↦ (hx1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hx2 h).elim]

/-- Unnormalized weight assignment on `EdgeSlot n → Bool` assigning mass `1 / 2` to $U_n$ and
`(Nat.choose n 2 : ℝ)⁻¹` to each single-edge reversal $U_n^e$. -/
noncomputable def paperRawWeight (n : ℕ) (x : EdgeSlot n → Bool) : ℝ :=
  paperTwoTierWeight n (1 / 2) (Nat.choose n 2 : ℝ)⁻¹ x

/-- Definitional unfolding of `paperRawWeight`. -/
lemma paperRawWeight_def (n : ℕ) (x : EdgeSlot n → Bool) :
    paperRawWeight n x = paperTwoTierWeight n (1 / 2) (Nat.choose n 2 : ℝ)⁻¹ x := rfl

/-- Rescaled weight assignment on `EdgeSlot n → Bool` assigning mass `1 / 2` to $U_n$ and
`(2 * (Nat.choose n 2 : ℝ))⁻¹` to each single-edge reversal $U_n^e$. -/
noncomputable def paperRescaledWeight (n : ℕ) (x : EdgeSlot n → Bool) : ℝ :=
  paperTwoTierWeight n (1 / 2) (2 * (Nat.choose n 2 : ℝ))⁻¹ x

/-- Definitional unfolding of `paperRescaledWeight`. -/
lemma paperRescaledWeight_def (n : ℕ) (x : EdgeSlot n → Bool) :
    paperRescaledWeight n x = paperTwoTierWeight n (1 / 2) (2 * (Nat.choose n 2 : ℝ))⁻¹ x := rfl

private lemma sum_eq_self_add_sum_flipBitSlot (n : ℕ) (w : (EdgeSlot n → Bool) → ℝ)
    (hw : ∀ x, x ≠ bitsOfTournament (universalTournament n) →
      (¬ ∃ e : EdgeSlot n, x = flipBitSlot n e) → w x = 0) :
    (∑ x : EdgeSlot n → Bool, w x) =
      w (bitsOfTournament (universalTournament n)) + ∑ e : EdgeSlot n, w (flipBitSlot n e) := by
  classical
  let x₀ : EdgeSlot n → Bool := bitsOfTournament (universalTournament n)
  let S_flips : Finset (EdgeSlot n → Bool) := Finset.univ.image (flipBitSlot n)
  let S : Finset (EdgeSlot n → Bool) := insert x₀ S_flips
  have hx₀_notMem : x₀ ∉ S_flips := by
    intro h; obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
    exact flipBitSlot_ne_bitsOfTournament n e he
  have hsub : ∑ x ∈ S, w x = ∑ x : EdgeSlot n → Bool, w x := by
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦
      hw x (fun h1 ↦ hx (h1 ▸ Finset.mem_insert_self x₀ S_flips)) ?_
    rintro ⟨e, rfl⟩
    exact hx (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩))
  rw [← hsub, Finset.sum_insert hx₀_notMem,
    Finset.sum_image (fun e₁ _ e₂ _ h ↦ flipBitSlot_injective n h)]

/-- Total mass of `paperRawWeight n` is `3 / 2` (so it is not a probability vector), while at
$n = 5$ rescaling each single-edge reversal to `1 / (2 * Nat.choose 5 2)` yields leaf error
`1 / 4 < 1 / 3`. -/
theorem errata_theorem46_weight_sum_ne_one {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    (∑ x : EdgeSlot n → Bool, paperRawWeight n x) = 3 / 2 ∧
      ¬ QueryComplexity.IsProbVec (paperRawWeight n) ∧
      (sensitiveEdges n ⟨0, hn.pos⟩).card = (n ^ 2 - 1) / 4 ∧
      (1 / (2 * (Nat.choose 5 2 : ℝ))) * ((((5 ^ 2 - 1) / 4 : ℕ) : ℝ) - 1) = 1 / 4 ∧
      (1 / 4 : ℝ) < 1 / 3 := by
  classical
  have hsum : (∑ x : EdgeSlot n → Bool, paperRawWeight n x) = 3 / 2 := by
    rw [sum_eq_self_add_sum_flipBitSlot n (paperRawWeight n)
      (fun x hx1 hx2 ↦ paperTwoTierWeight_of_ne n _ _ hx1 hx2)]
    simp only [paperRawWeight_def, paperTwoTierWeight_self, paperTwoTierWeight_flipBitSlot,
      Finset.sum_const, Finset.card_univ, card_edgeSlot, nsmul_eq_mul]
    rw [mul_inv_cancel₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne']; norm_num
  refine ⟨hsum, fun hp ↦ by have := hp.sum_eq_one; linarith,
    lemma_size_of_dv hn ⟨0, hn.pos⟩, by rw [show Nat.choose 5 2 = 10 by decide]; norm_num,
    by norm_num⟩

/-- Explicit depth-`1` deterministic decision tree on `n = 5` tournaments achieving distributional
error `1 / 4 < 1 / 3` against `strongKingRel 5` under `paperRescaledWeight 5`. -/
theorem errata_theorem46_rescaled_dtree_error :
    ∃ T : QueryComplexity.DTree (EdgeSlot 5) Bool (Fin 5),
      T.depth ≤ 1 ∧
        T.distError (paperRescaledWeight 5) (strongKingRel 5) = 1 / 4 ∧
        T.distError (paperRescaledWeight 5) (strongKingRel 5) < 1 / 3 := by
  classical
  let e₀ : EdgeSlot 5 := ⟨(0, 1), by decide⟩
  let branch : Bool → QueryComplexity.DTree (EdgeSlot 5) Bool (Fin 5) :=
    fun b ↦ if b then QueryComplexity.DTree.leaf 0 else QueryComplexity.DTree.leaf 1
  let T : QueryComplexity.DTree (EdgeSlot 5) Bool (Fin 5) := QueryComplexity.DTree.node e₀ branch
  have hT_eval : ∀ y : EdgeSlot 5 → Bool, T.eval y = if y e₀ then 0 else 1 := fun y ↦ by
    dsimp only [T]; rw [QueryComplexity.DTree.eval_node]; cases y e₀ <;> rfl
  have hdepth : T.depth ≤ 1 := by
    dsimp only [T]; rw [QueryComplexity.DTree.depth_node]
    have hsup : (Finset.univ.sup fun b : Bool ↦ (branch b).depth) ≤ 0 :=
      Finset.sup_le fun b _ ↦ by cases b <;> simp [branch]
    omega
  have hn5 : Odd 5 := ⟨2, rfl⟩
  let x₀ : EdgeSlot 5 → Bool := bitsOfTournament (universalTournament 5)
  have hx₀_e₀ : x₀ e₀ = true := by
    dsimp [x₀, e₀]
    rw [bitsOfTournament_eq_true_iff, universalTournament_adj_of_lt (by decide : (0 : Fin 5) < 1)]
    decide
  have hsk0_U : strongKingRel 5 x₀ 0 := by
    rw [strongKingRel_def]
    change (tournamentOfBits 5 (bitsOfTournament (universalTournament 5))).IsStrongKing 0
    rw [tournamentOfBits_bitsOfTournament (universalTournament_isTournament 5),
      (universalTournament_isTournament 5).isStrongKing_iff_forall_adj_twoStepCount_lt]
    exact fun u hu ↦
      Nat.lt_of_le_of_lt (Nat.le_refl _) (by have := lemma_difference_one hn5 hu; omega)
  have hsk1_flip : strongKingRel 5 (flipBitSlot 5 e₀) 1 := by
    rw [strongKingRel_def, tournamentOfBits_flipBitSlot,
      (flipEdge_isTournament (universalTournament_isTournament 5) e₀)
        |>.isStrongKing_iff_forall_adj_twoStepCount_lt]
    intro u hu; rw [Digraph.twoStepCount_eq_card_filter, Digraph.twoStepCount_eq_card_filter]
    fin_cases u <;> revert hu <;> decide
  have he₀_mem : e₀ ∈ sensitiveEdges 5 ⟨0, hn5.pos⟩ := by
    rw [mem_sensitiveEdges_zero_iff hn5 e₀]; left; decide
  let E_rem : Finset (EdgeSlot 5) := (sensitiveEdges 5 ⟨0, hn5.pos⟩).erase e₀
  have hE_rem_card : E_rem.card = 5 := by
    rw [Finset.card_erase_of_mem he₀_mem, lemma_size_of_dv hn5 ⟨0, hn5.pos⟩]; norm_num
  have hsum_flips :
      (∑ e : EdgeSlot 5,
          if strongKingRel 5 (flipBitSlot 5 e) (T.eval (flipBitSlot 5 e)) then 0
          else paperRescaledWeight 5 (flipBitSlot 5 e)) =
        (E_rem.card : ℝ) * (2 * (Nat.choose 5 2 : ℝ))⁻¹ := by
    have hcongr :
        (∑ e : EdgeSlot 5,
            if strongKingRel 5 (flipBitSlot 5 e) (T.eval (flipBitSlot 5 e)) then 0
            else paperRescaledWeight 5 (flipBitSlot 5 e)) =
          ∑ e : EdgeSlot 5, if e ∈ E_rem then (2 * (Nat.choose 5 2 : ℝ))⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hee₀ : e = e₀
      · subst hee₀
        have heval : T.eval (flipBitSlot 5 e₀) = 1 := by
          rw [hT_eval, flipBitSlot_def, Function.update_self]
          change (if (!x₀ e₀) = true then 0 else 1) = 1; rw [hx₀_e₀]; rfl
        rw [heval, ite_eq_left_iff.mpr fun h ↦ False.elim (h hsk1_flip),
          ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.notMem_erase e₀ _ h)]
      · have heval : T.eval (flipBitSlot 5 e) = 0 := by
          rw [hT_eval, flipBitSlot_def, Function.update_of_ne (Ne.symm hee₀)]
          change (if x₀ e₀ = true then 0 else 1) = 0; rw [hx₀_e₀]; rfl
        rw [heval, paperRescaledWeight_def, paperTwoTierWeight_flipBitSlot]
        have hiff : strongKingRel 5 (flipBitSlot 5 e) 0 ↔ e ∉ E_rem := by
          rw [strongKingRel_def, tournamentOfBits_flipBitSlot]
          simp [E_rem, Finset.mem_erase, hee₀, mem_sensitiveEdges_iff]
        by_cases hrem : e ∈ E_rem
        · simp [hrem, show ¬ strongKingRel 5 (flipBitSlot 5 e) 0 from fun h ↦ hiff.mp h hrem]
        · simp [hrem, hiff.mpr hrem]
    rw [hcongr, ← Finset.sum_filter,
      show (Finset.univ.filter fun e : EdgeSlot 5 ↦ e ∈ E_rem) = E_rem by ext e; simp,
      Finset.sum_const, nsmul_eq_mul]
  have hx₀_eval : T.eval x₀ = 0 := by rw [hT_eval, hx₀_e₀]; rfl
  have herr_val : T.distError (paperRescaledWeight 5) (strongKingRel 5) = 1 / 4 := by
    rw [QueryComplexity.DTree.distError_eq_sum_ite, sum_eq_self_add_sum_flipBitSlot 5 _
        (fun x hx1 hx2 ↦ by simp [paperRescaledWeight_def, paperTwoTierWeight_of_ne 5 _ _ hx1 hx2]),
      hx₀_eval, ite_eq_left_iff.mpr fun h ↦ False.elim (h hsk0_U), zero_add,
      hsum_flips, hE_rem_card, show Nat.choose 5 2 = 10 by decide]
    norm_num
  exact ⟨T, hdepth, herr_val, by linarith⟩

/-- Verification on $U_5$ of both two-step path-count direction discrepancies for single-edge
flips: (a) for odd $j = 1$, $1 \to 4$ holds in $U_5$ (not $4 \to 1$), and flipping $\{0, 1\}$
leaves $\delta(4, 0) = 1$ unchanged while decreasing $\delta(0, 4)$ from $2$ to $1$; (b) for even
$j = 4 > k = 2 > 0$, flipping $\{2, 4\}$ decreases $\delta(4, 0)$ from $1$ to $0$ while
increasing $\delta(2, 0)$ from $0$ to $1$. -/
theorem errata_lemma45_direction_slips :
    (universalTournament 5).Adj 1 4 ∧ ¬ (universalTournament 5).Adj 4 1 ∧
      (universalTournament 5).twoStepCount 4 0 = 1 ∧ (universalTournament 5).twoStepCount 0 4 = 2 ∧
      (flipEdge (universalTournament 5) ⟨(0, 1), by decide⟩).twoStepCount 4 0 = 1 ∧
      (flipEdge (universalTournament 5) ⟨(0, 1), by decide⟩).twoStepCount 0 4 = 1 ∧
      (universalTournament 5).twoStepCount 2 0 = 0 ∧
      (flipEdge (universalTournament 5) ⟨(2, 4), by decide⟩).twoStepCount 4 0 = 0 ∧
      (flipEdge (universalTournament 5) ⟨(2, 4), by decide⟩).twoStepCount 2 0 = 1 := by
  simp only [Digraph.twoStepCount_eq_card_filter]; decide

end Errata
end Papers.arxiv_2504_19386
end
