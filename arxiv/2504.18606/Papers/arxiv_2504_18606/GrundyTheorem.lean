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

public import Papers.arxiv_2504_18606.GrundySets
public import Papers.arxiv_2504_18606.BoardAndMoves

/-!
# Sprague–Grundy Characterization for Sliding Coins with Pushing

This module completes the formalization of Section 3 of Miyadera, Manabe, and Lee
(`arXiv:2504.18606v1`), proving option-attainment and internal-stability properties for the
candidate level sets $G_{n,1}$, $G_{n,2}$, and $G_{n,3}$
(`Papers.arxiv_2504_18606.slidingCoinGrundySet1`, `Papers.arxiv_2504_18606.slidingCoinGrundySet2`,
`Papers.arxiv_2504_18606.slidingCoinGrundySet3`), identifying the Sprague–Grundy function of the
single-strap and two-direction four-coin sliding coins games with the closed-form formula
`Papers.arxiv_2504_18606.slidingCoinGrundyValue`, and providing concrete winning-strategy
witnesses.

## Main declarations

- `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet3_of_mem_set1`,
  `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet1_of_mem_set1`,
  `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet_of_mem_set1`: option attainment from
  $G_{n,1}$ to $G_{n',3}$ ($n' \not\equiv 2 \pmod{3}$), to $G_{n',1}$ ($n' \equiv 2 \pmod{3}$), and
  to $G_{n'}$ for every $0 < n' < n$.
- `Papers.arxiv_2504_18606.erratum_fromto2_counterexample`,
  `Papers.arxiv_2504_18606.exists_adj_mem_set2_union_set3_of_mem_set2`,
  `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet_of_mem_set2`: counterexample showing
  that moves from $G_{n,2}$ need not stay in $G_{n',2} \cup G_{n',3}$, sharp option attainment into
  $G_{n',2} \cup G_{n',3}$ when $n' \not\equiv 2 \pmod{3}$ or
  $p.1 + \lfloor (p.1 + 1) / 2 \rfloor + 1 \le n'$, and unconditional option attainment into
  $G_{n'} = G_{n',1} \cup G_{n',2} \cup G_{n',3}$ for every $0 < n' < n$.
- `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet_of_mem_set3`: option attainment from
  $G_{n,3}$ into $G_{n'} = G_{n',1} \cup G_{n',2} \cup G_{n',3}$ for every $0 < n' < n$.
- `Papers.arxiv_2504_18606.not_adj_of_mem_set1_of_mem_set2`,
  `Papers.arxiv_2504_18606.not_adj_of_mem_slidingCoinGrundySet`: absence of legal moves from
  $G_{n',1}$ to $G_{n',2}$ and full internal stability of $G_{n'}$.
- `Papers.arxiv_2504_18606.slidingCoinCoordDigraph_grundy_eq`,
  `Papers.arxiv_2504_18606.slidingCoinCoordDigraph_grundy_eq_iff_mem`,
  `Papers.arxiv_2504_18606.slidingCoinCoordDigraph_grundy_levelSet`: coordinate Grundy value
  formula and level-set characterization $G_n = G_{n,1} \cup G_{n,2} \cup G_{n,3}$ ($n \ge 1$).
- `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_grundy_eq_value`,
  `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_grundy_pair`,
  `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_grundy_levelSet`,
  `Papers.arxiv_2504_18606.slidingCoinBoardSet_isPPosition_iff_empty`,
  `Papers.arxiv_2504_18606.rightSlidingCoinBoardDigraph_grundy_eq_value`,
  `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_grundy_eq_value`,
  `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_isPPosition_iff_value`,
  `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_asymmetric_fourCoin_witness`: closed-form
  Grundy and $\mathcal{P}$-position characterizations on the physical left-strap, right-strap, and
  four-coin two-direction board games, together with an asymmetric four-coin winning-move witness.

## Source correspondence

- `variantofslide.tex` (`arXiv:2504.18606v1`):
  - `\label{fromto1}` (Lemma 3(i)–(ii), lines 367–389):
    `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet3_of_mem_set1`,
    `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet1_of_mem_set1`,
    `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet_of_mem_set1`.
  - `\label{fromto2}` (Lemma 4, lines 391–492):
    `Papers.arxiv_2504_18606.erratum_fromto2_counterexample`,
    `Papers.arxiv_2504_18606.exists_adj_mem_set2_union_set3_of_mem_set2`,
    `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet_of_mem_set2`.
  - `\label{fromto3}` (Lemma 5, lines 494–551):
    `Papers.arxiv_2504_18606.exists_adj_mem_slidingCoinGrundySet_of_mem_set3`.
  - `\label{fromto4}` (Lemma 6, lines 562–574):
    `Papers.arxiv_2504_18606.not_adj_of_mem_set1_of_mem_set2`,
    `Papers.arxiv_2504_18606.not_adj_of_mem_slidingCoinGrundySet`.
  - `\label{grundygame1}` (Theorem 2, lines 581–587) and concluding consequences (lines 590–592):
    `Papers.arxiv_2504_18606.slidingCoinCoordDigraph_grundy_eq`,
    `Papers.arxiv_2504_18606.slidingCoinCoordDigraph_grundy_eq_iff_mem`,
    `Papers.arxiv_2504_18606.slidingCoinCoordDigraph_grundy_levelSet`,
    `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_grundy_eq_value`,
    `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_grundy_pair`,
    `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_grundy_levelSet`,
    `Papers.arxiv_2504_18606.slidingCoinBoardSet_isPPosition_iff_empty`,
    `Papers.arxiv_2504_18606.rightSlidingCoinBoardDigraph_grundy_eq_value`,
    `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_grundy_eq_value`,
    `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_isPPosition_iff_value`,
    `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_asymmetric_fourCoin_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2504_18606

open Digraph

/-! ### 1. Option attainment from $G_{n,1}$ -/

private lemma slidingCoinCoordDigraph_adj_succ_of_le_of_lt {x y c : ℕ}
    (hxy : x < y) (hc : c ≤ x) (hy : c + 1 < y) :
    slidingCoinCoordDigraph.Adj (x, y) (c, c + 1) := by
  rw [slidingCoinCoordDigraph_adj_iff]
  refine ⟨hxy, ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hcx
  · exact .inr (.inr (.inl ⟨rfl, Nat.lt_succ_self c, hy⟩))
  · exact .inr (.inr (.inr ⟨hcx, rfl⟩))

private lemma exists_adj_pair_mem_set3_of_mod_ne_two {n' : ℕ} (hn' : 0 < n') (hmod : n' % 3 ≠ 2) :
    ∃ c : ℕ, c + (c + 1) / 2 + 1 = n' ∧ (c, c + 1) ∈ slidingCoinGrundySet3 n' := by
  obtain ⟨m, rfl | rfl | rfl | rfl⟩ :
      ∃ m : ℕ, n' = 6 * m ∨ n' = 6 * m + 1 ∨ n' = 6 * m + 3 ∨ n' = 6 * m + 4 := ⟨n' / 6, by omega⟩
  · have hm : 1 ≤ m := by omega
    refine ⟨4 * m - 1, by omega, ?_⟩
    have heq : 4 * m - 1 + 1 = 4 * m := by omega
    rw [heq]
    exact mem_slidingCoinGrundySet3_six_mul hm
  · exact ⟨4 * m, by omega, mem_slidingCoinGrundySet3_six_mul_add_one m⟩
  · exact ⟨4 * m + 1, by omega, mem_slidingCoinGrundySet3_six_mul_add_three m⟩
  · exact ⟨4 * m + 2, by omega, mem_slidingCoinGrundySet3_six_mul_add_four m⟩

/-- From any position $p \in G_{n,1}$, for every $0 < n' < n$ with $n' \not\equiv 2 \pmod{3}$,
there is a legal coordinate move to a position in $G_{n',3}$. -/
theorem exists_adj_mem_slidingCoinGrundySet3_of_mem_set1 {n n' : ℕ} {p : ℕ × ℕ}
    (hn' : 0 < n') (hnn' : n' < n) (hmod : n' % 3 ≠ 2) (hp : p ∈ slidingCoinGrundySet1 n) :
    ∃ q ∈ slidingCoinGrundySet3 n', slidingCoinCoordDigraph.Adj p q := by
  rw [mem_slidingCoinGrundySet1_iff] at hp
  rcases hp with ⟨hn, a, rfl⟩
  obtain ⟨c, hc_eq, hc_mem⟩ := exists_adj_pair_mem_set3_of_mod_ne_two hn' hmod
  refine ⟨(c, c + 1), hc_mem, ?_⟩
  apply slidingCoinCoordDigraph_adj_succ_of_le_of_lt <;> omega

/-- From any position $p \in G_{n,1}$, for every $n' < n$ with $n' \equiv 2 \pmod{3}$, there is a
legal coordinate move to a position in $G_{n',1}$. -/
theorem exists_adj_mem_slidingCoinGrundySet1_of_mem_set1 {n n' : ℕ} {p : ℕ × ℕ}
    (hnn' : n' < n) (hmod : n' % 3 = 2) (hp : p ∈ slidingCoinGrundySet1 n) :
    ∃ q ∈ slidingCoinGrundySet1 n', slidingCoinCoordDigraph.Adj p q := by
  rw [mem_slidingCoinGrundySet1_iff] at hp
  rcases hp with ⟨hn, a, rfl⟩
  let q : ℕ × ℕ := (a + 2 * (n - 2) / 3, a + 2 * (n - 2) / 3 + 2 * (n' - 2) / 3 + 2)
  refine ⟨q, ?_, ?_⟩
  · rw [mem_slidingCoinGrundySet1_iff]
    refine ⟨hmod, a + 2 * (n - 2) / 3 - 2 * (n' - 2) / 3, ?_⟩
    rw [Prod.mk.injEq]
    omega
  · rw [slidingCoinCoordDigraph_adj_iff]
    dsimp only [q]
    exact ⟨by omega, .inr (.inr (.inl ⟨rfl, by omega, by omega⟩))⟩

/-- From any position $p \in G_{n,1}$, for every $0 < n' < n$, there is a legal coordinate move to
a position in $G_{n'}$. -/
theorem exists_adj_mem_slidingCoinGrundySet_of_mem_set1 {n n' : ℕ} {p : ℕ × ℕ}
    (hn' : 0 < n') (hnn' : n' < n) (hp : p ∈ slidingCoinGrundySet1 n) :
    ∃ q ∈ slidingCoinGrundySet n', slidingCoinCoordDigraph.Adj p q := by
  by_cases hmod : n' % 3 = 2
  · obtain ⟨q, hq, hadj⟩ := exists_adj_mem_slidingCoinGrundySet1_of_mem_set1 hnn' hmod hp
    exact ⟨q, mem_slidingCoinGrundySet_iff.mpr (.inl hq), hadj⟩
  · obtain ⟨q, hq, hadj⟩ := exists_adj_mem_slidingCoinGrundySet3_of_mem_set1 hn' hnn' hmod hp
    exact ⟨q, mem_slidingCoinGrundySet_iff.mpr (.inr (.inr hq)), hadj⟩

/-! ### 2. Option attainment from $G_{n,2}$ and target-set counterexample -/

/-- Counterexample showing that a position in $G_{n,2}$ with $0 < n' < n$ need not have a move into
$G_{n',2} \cup G_{n',3}$ when $n' \equiv 2 \pmod{3}$: the two-coin board $\{1, 5\}$ has coordinate
$(2, 6) \in G_{5,2}$, has no legal move into $G_{2,2} \cup G_{2,3}$ (either in coordinates or on
the physical board), and instead moves legally to $\{1, 3\}$ with coordinate $(2, 4) \in G_{2,1}$.
-/
theorem erratum_fromto2_counterexample :
    ({1, 5} : Finset ℕ) ∈ slidingCoinBoardSet ∧
      ({1, 5} : Finset ℕ).card = 2 ∧
      0 < 2 ∧ 2 < 5 ∧
      slidingCoinBoardToCoord {1, 5} = (2, 6) ∧
      (2, 6) ∈ slidingCoinGrundySet2 5 ∧
      (∀ q : ℕ × ℕ, slidingCoinCoordDigraph.Adj (2, 6) q →
        q ∉ slidingCoinGrundySet2 2 ∪ slidingCoinGrundySet3 2) ∧
      (∀ S' : Finset ℕ, slidingCoinBoardDigraph.Adj {1, 5} S' →
        slidingCoinBoardToCoord S' ∉ slidingCoinGrundySet2 2 ∪ slidingCoinGrundySet3 2) ∧
      slidingCoinBoardDigraph.Adj {1, 5} {1, 3} ∧
      slidingCoinBoardToCoord {1, 3} ∈ slidingCoinGrundySet1 2 := by
  have hcoord15 : slidingCoinBoardToCoord {1, 5} = (2, 6) :=
    slidingCoinBoardToCoord_pair_of_lt (by omega)
  have hno_coord : ∀ q : ℕ × ℕ, slidingCoinCoordDigraph.Adj (2, 6) q →
      q ∉ slidingCoinGrundySet2 2 ∪ slidingCoinGrundySet3 2 := by
    rintro ⟨c, d⟩ hadj hmem
    rw [slidingCoinCoordDigraph_adj_iff] at hadj
    rw [Set.mem_union, mem_slidingCoinGrundySet2_iff, mem_slidingCoinGrundySet3_iff] at hmem
    rcases hmem with ⟨a, ha, hpar, heq⟩ | ⟨a, ha, hpar, heq⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rcases hadj.2 with h0 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · obtain ⟨h01, h02⟩ := Prod.mk.inj h0
        omega
      · dsimp only at h1 h2; omega
      · dsimp only at h1 h2 h3; omega
      · dsimp only at h1 h2; omega
    · omega
  refine ⟨pair_mem_slidingCoinBoardSet 1 5, Finset.card_pair (by omega), by omega, by omega,
    hcoord15, ?_, hno_coord, ?_, ?_, ?_⟩
  · rw [mem_slidingCoinGrundySet2_iff]
    exact ⟨2, by omega, by omega, rfl⟩
  · intro S' hadj
    have hS15 : ({1, 5} : Finset ℕ) ∈ slidingCoinBoardSet := pair_mem_slidingCoinBoardSet 1 5
    have hS' : S' ∈ slidingCoinBoardSet := slidingCoinBoardSet_mem_of_adj hadj
    have hadj_ind :
        (slidingCoinBoardDigraph.induce slidingCoinBoardSet).Adj ⟨{1, 5}, hS15⟩ ⟨S', hS'⟩ :=
      induce_adj.mpr hadj
    have hadj_c :
        slidingCoinCoordDigraph.Adj (slidingCoinBoardToCoord {1, 5})
          (slidingCoinBoardToCoord S') :=
      induce_adj.mp (slidingCoinBoardValidIsoCoord.map_rel_iff.mpr hadj_ind)
    rw [hcoord15] at hadj_c
    exact hno_coord (slidingCoinBoardToCoord S') hadj_c
  · rw [slidingCoinBoardDigraph_adj_iff]
    exact .inr ⟨1, 5, by omega, rfl, .inr (.inl ⟨3, by omega, by omega, rfl⟩)⟩
  · rw [slidingCoinBoardToCoord_pair_of_lt (by omega), mem_slidingCoinGrundySet1_iff]
    exact ⟨by omega, 2, rfl⟩

/-- From any position $p \in G_{n,2}$, for every $0 < n' < n$ satisfying either
$n' \not\equiv 2 \pmod{3}$ or $p.1 + \lfloor (p.1 + 1) / 2 \rfloor + 1 \le n'$, there is a legal
coordinate move to a position in $G_{n',2} \cup G_{n',3}$. -/
theorem exists_adj_mem_set2_union_set3_of_mem_set2 {n n' : ℕ} {p : ℕ × ℕ}
    (hn' : 0 < n') (hnn' : n' < n) (hp : p ∈ slidingCoinGrundySet2 n)
    (hcase : n' % 3 ≠ 2 ∨ p.1 + (p.1 + 1) / 2 + 1 ≤ n') :
    ∃ q ∈ slidingCoinGrundySet2 n' ∪ slidingCoinGrundySet3 n',
      slidingCoinCoordDigraph.Adj p q := by
  rw [mem_slidingCoinGrundySet2_iff] at hp
  rcases hp with ⟨a, ha, hpar, rfl⟩
  by_cases hle : a + (a + 1) / 2 + 1 ≤ n'
  · by_cases hp2 : n' % 2 = n % 2
    · refine ⟨(a, n' + (a + 1) / 2), .inl ?_, ?_⟩
      · rw [mem_slidingCoinGrundySet2_iff]
        exact ⟨a, hle, hpar.trans hp2.symm, rfl⟩
      · rw [slidingCoinCoordDigraph_adj_iff]
        exact ⟨by omega, .inr (.inr (.inl ⟨rfl, by omega, by omega⟩))⟩
    · refine ⟨(a, n' - (a + 1) / 2), .inr ?_, ?_⟩
      · rw [mem_slidingCoinGrundySet3_iff]
        exact ⟨a, hle, by omega, rfl⟩
      · rw [slidingCoinCoordDigraph_adj_iff]
        exact ⟨by omega, .inr (.inr (.inl ⟨rfl, by omega, by omega⟩))⟩
  · have hmod : n' % 3 ≠ 2 := by
      rcases hcase with hm | hle'
      · exact hm
      · exact absurd hle' hle
    obtain ⟨c, hc_eq, hc_mem⟩ := exists_adj_pair_mem_set3_of_mod_ne_two hn' hmod
    refine ⟨(c, c + 1), .inr hc_mem, ?_⟩
    apply slidingCoinCoordDigraph_adj_succ_of_le_of_lt <;> omega

/-- From any position $p \in G_{n,2}$, for every $0 < n' < n$, there is a legal coordinate move to
a position in $G_{n'}$. -/
theorem exists_adj_mem_slidingCoinGrundySet_of_mem_set2 {n n' : ℕ} {p : ℕ × ℕ}
    (hn' : 0 < n') (hnn' : n' < n) (hp : p ∈ slidingCoinGrundySet2 n) :
    ∃ q ∈ slidingCoinGrundySet n', slidingCoinCoordDigraph.Adj p q := by
  by_cases hcase : n' % 3 ≠ 2 ∨ p.1 + (p.1 + 1) / 2 + 1 ≤ n'
  · obtain ⟨q, hq, hadj⟩ := exists_adj_mem_set2_union_set3_of_mem_set2 hn' hnn' hp hcase
    rw [Set.mem_union] at hq
    rcases hq with hq2 | hq3
    · exact ⟨q, mem_slidingCoinGrundySet_iff.mpr (.inr (.inl hq2)), hadj⟩
    · exact ⟨q, mem_slidingCoinGrundySet_iff.mpr (.inr (.inr hq3)), hadj⟩
  · push Not at hcase
    rcases hcase with ⟨hmod, hgt⟩
    rw [mem_slidingCoinGrundySet2_iff] at hp
    rcases hp with ⟨a, ha, hpar, rfl⟩
    dsimp only at hgt
    let q : ℕ × ℕ := (a, a + 2 * (n' - 2) / 3 + 2)
    refine ⟨q, mem_slidingCoinGrundySet_iff.mpr (.inl ?_), ?_⟩
    · rw [mem_slidingCoinGrundySet1_iff]
      refine ⟨hmod, a - 2 * (n' - 2) / 3, ?_⟩
      rw [Prod.mk.injEq]
      omega
    · rw [slidingCoinCoordDigraph_adj_iff]
      dsimp only [q]
      exact ⟨by omega, .inr (.inr (.inl ⟨rfl, by omega, by omega⟩))⟩

/-! ### 3. Option attainment from $G_{n,3}$ -/

private lemma set3_move_of_two_mul_sub_le {n n' a : ℕ}
    (hnn' : n' < n) (ha : a + (a + 1) / 2 + 1 ≤ n) (hpar : (a / 2) % 2 = (n + 1) % 2)
    (h2d : 2 * (n - n') ≤ a) :
    ∃ q ∈ slidingCoinGrundySet n', slidingCoinCoordDigraph.Adj (a, n - (a + 1) / 2) q := by
  let a' := a - 2 * (n - n')
  refine ⟨(a', n - (a + 1) / 2), mem_slidingCoinGrundySet_iff.mpr (.inr (.inr ?_)), ?_⟩
  · rw [mem_slidingCoinGrundySet3_iff]
    refine ⟨a', by omega, by omega, ?_⟩
    rw [Prod.mk.injEq]
    omega
  · rw [slidingCoinCoordDigraph_adj_iff]
    exact ⟨by omega, .inr (.inl ⟨by omega, rfl⟩)⟩

private lemma set3_move_left_to_set2 {n' a y : ℕ} (hn' : 0 < n') (hay : a < y) (hn'y : n' ≤ y)
    (hk : (y - n' = 0 ∧ 1 ≤ a ∧ n' % 2 = 0) ∨
      (1 ≤ y - n' ∧ 2 * (y - n') < a ∧ 3 * (y - n') + 1 ≤ n')) :
    ∃ q ∈ slidingCoinGrundySet n', slidingCoinCoordDigraph.Adj (a, y) q := by
  rcases hk with ⟨hk0, ha1, hn'2⟩ | ⟨hk1, h2k, h3k⟩
  · refine ⟨(0, y), mem_slidingCoinGrundySet_iff.mpr (.inr (.inl ?_)), ?_⟩
    · rw [mem_slidingCoinGrundySet2_iff]
      exact ⟨0, by omega, by omega, by rw [Prod.mk.injEq]; omega⟩
    · rw [slidingCoinCoordDigraph_adj_iff]
      exact ⟨hay, .inr (.inl ⟨by omega, rfl⟩)⟩
  · let k := y - n'
    let x' := if k % 2 = n' % 2 then 2 * k else 2 * k - 1
    refine ⟨(x', y), mem_slidingCoinGrundySet_iff.mpr (.inr (.inl ?_)), ?_⟩
    · rw [mem_slidingCoinGrundySet2_iff]
      refine ⟨x', ?_, ?_, ?_⟩
      · dsimp only [x', k]; split_ifs <;> omega
      · dsimp only [x', k]; split_ifs <;> omega
      · rw [Prod.mk.injEq]
        dsimp only [x', k]
        split_ifs <;> omega
    · rw [slidingCoinCoordDigraph_adj_iff]
      refine ⟨hay, .inr (.inl ⟨?_, rfl⟩)⟩
      dsimp only [x', k]
      split_ifs <;> omega

private lemma set3_move_of_le_n' {n n' a : ℕ} (hnn' : n' < n)
    (ha : a + (a + 1) / 2 + 1 ≤ n) (hpar : (a / 2) % 2 = (n + 1) % 2)
    (hlt2d : a < 2 * (n - n')) (hle : a + (a + 1) / 2 + 1 ≤ n') :
    ∃ q ∈ slidingCoinGrundySet n', slidingCoinCoordDigraph.Adj (a, n - (a + 1) / 2) q := by
  let y := n - (a + 1) / 2
  by_cases hp2 : (a / 2) % 2 = n' % 2
  · by_cases hy : n' + (a + 1) / 2 < y
    · refine ⟨(a, n' + (a + 1) / 2), mem_slidingCoinGrundySet_iff.mpr (.inr (.inl ?_)), ?_⟩
      · rw [mem_slidingCoinGrundySet2_iff]
        exact ⟨a, hle, hp2, rfl⟩
      · rw [slidingCoinCoordDigraph_adj_iff]
        exact ⟨by omega, .inr (.inr (.inl ⟨rfl, by omega, hy⟩))⟩
    · apply set3_move_left_to_set2 (by omega) (by omega) (by omega)
      by_cases hk0 : y - n' = 0
      · exact .inl ⟨hk0, by omega, by omega⟩
      · exact .inr ⟨by omega, by omega, by omega⟩
  · refine ⟨(a, n' - (a + 1) / 2), mem_slidingCoinGrundySet_iff.mpr (.inr (.inr ?_)), ?_⟩
    · rw [mem_slidingCoinGrundySet3_iff]
      exact ⟨a, hle, by omega, rfl⟩
    · rw [slidingCoinCoordDigraph_adj_iff]
      exact ⟨by omega, .inr (.inr (.inl ⟨rfl, by omega, by omega⟩))⟩

private lemma set3_move_of_gt_n'_mod_two {n n' a : ℕ} (hnn' : n' < n)
    (ha : a + (a + 1) / 2 + 1 ≤ n) (hpar : (a / 2) % 2 = (n + 1) % 2)
    (hlt2d : a < 2 * (n - n')) (hgt : n' < a + (a + 1) / 2 + 1) (hmod : n' % 3 = 2) :
    ∃ q ∈ slidingCoinGrundySet n', slidingCoinCoordDigraph.Adj (a, n - (a + 1) / 2) q := by
  let y := n - (a + 1) / 2
  let m' := (n' - 2) / 3
  have hm' : n' = 3 * m' + 2 := by omega
  have ham' : 2 * m' + 1 ≤ a := by omega
  by_cases hylt : y < 4 * m' + 2
  · apply set3_move_left_to_set2 (by omega) (by omega) (by omega)
    by_cases hk0 : y - n' = 0
    · exact .inl ⟨hk0, by omega, by omega⟩
    · exact .inr ⟨by omega, by omega, by omega⟩
  · have hmem_n' : (a, a + 2 * m' + 2) ∈ slidingCoinGrundySet1 n' := by
      rw [mem_slidingCoinGrundySet1_iff]
      refine ⟨hmod, a - 2 * m', ?_⟩
      rw [Prod.mk.injEq]
      omega
    have hmem_n : (a, y) ∈ slidingCoinGrundySet n :=
      mem_slidingCoinGrundySet_iff.mpr (.inr (.inr ⟨a, ha, hpar, rfl⟩))
    have hy_ne : y ≠ a + 2 * m' + 2 := by
      intro hy_eq
      have hmem_both : (a, y) ∈ slidingCoinGrundySet n' := by
        rw [hy_eq]
        exact mem_slidingCoinGrundySet_iff.mpr (.inl hmem_n')
      exact Set.disjoint_left.mp (slidingCoinGrundySet_pairwise_disjoint hnn'.ne) hmem_both hmem_n
    rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt
    · refine ⟨(y - 2 * m' - 2, y), mem_slidingCoinGrundySet_iff.mpr (.inl ?_), ?_⟩
      · rw [mem_slidingCoinGrundySet1_iff]
        refine ⟨hmod, y - 4 * m' - 2, ?_⟩
        rw [Prod.mk.injEq]
        omega
      · rw [slidingCoinCoordDigraph_adj_iff]
        exact ⟨by omega, .inr (.inl ⟨by omega, rfl⟩)⟩
    · refine ⟨(a, a + 2 * m' + 2), mem_slidingCoinGrundySet_iff.mpr (.inl hmem_n'), ?_⟩
      rw [slidingCoinCoordDigraph_adj_iff]
      exact ⟨by omega, .inr (.inr (.inl ⟨rfl, by omega, hy_gt⟩))⟩

/-- From any position $p \in G_{n,3}$, for every $0 < n' < n$, there is a legal coordinate move to
a position in $G_{n'} = G_{n',1} \cup G_{n',2} \cup G_{n',3}$. -/
theorem exists_adj_mem_slidingCoinGrundySet_of_mem_set3 {n n' : ℕ} {p : ℕ × ℕ}
    (hn' : 0 < n') (hnn' : n' < n) (hp : p ∈ slidingCoinGrundySet3 n) :
    ∃ q ∈ slidingCoinGrundySet n', slidingCoinCoordDigraph.Adj p q := by
  rw [mem_slidingCoinGrundySet3_iff] at hp
  rcases hp with ⟨a, ha, hpar, rfl⟩
  by_cases h2d : 2 * (n - n') ≤ a
  · exact set3_move_of_two_mul_sub_le hnn' ha hpar h2d
  · by_cases hle : a + (a + 1) / 2 + 1 ≤ n'
    · exact set3_move_of_le_n' hnn' ha hpar (by omega) hle
    · by_cases hmod : n' % 3 = 2
      · exact set3_move_of_gt_n'_mod_two hnn' ha hpar (by omega) (by omega) hmod
      · obtain ⟨c, hc_eq, hc_mem⟩ := exists_adj_pair_mem_set3_of_mod_ne_two hn' hmod
        refine ⟨(c, c + 1), mem_slidingCoinGrundySet_iff.mpr (.inr (.inr hc_mem)), ?_⟩
        apply slidingCoinCoordDigraph_adj_succ_of_le_of_lt <;> omega

/-! ### 4. Internal stability of $G_{n'}$ -/

private lemma snd_eq_of_mem_slidingCoinGrundySet {n' x y₁ y₂ : ℕ}
    (h₁ : (x, y₁) ∈ slidingCoinGrundySet n') (h₂ : (x, y₂) ∈ slidingCoinGrundySet n') :
    y₁ = y₂ := by
  rw [mem_slidingCoinGrundySet_iff, mem_slidingCoinGrundySet1_iff, mem_slidingCoinGrundySet2_iff,
    mem_slidingCoinGrundySet3_iff] at h₁ h₂
  rcases h₁ with ⟨hm₁, a₁, heq₁⟩ | ⟨a₁, ha₁, hp₁, heq₁⟩ | ⟨a₁, ha₁, hp₁, heq₁⟩ <;>
    rcases h₂ with ⟨hm₂, a₂, heq₂⟩ | ⟨a₂, ha₂, hp₂, heq₂⟩ | ⟨a₂, ha₂, hp₂, heq₂⟩ <;>
    obtain ⟨hx₁, hy₁⟩ := Prod.mk.inj heq₁ <;>
    obtain ⟨hx₂, hy₂⟩ := Prod.mk.inj heq₂ <;>
    omega

private lemma fst_eq_of_mem_slidingCoinGrundySet {n' x₁ x₂ y : ℕ}
    (h₁ : (x₁, y) ∈ slidingCoinGrundySet n') (h₂ : (x₂, y) ∈ slidingCoinGrundySet n') :
    x₁ = x₂ := by
  rw [mem_slidingCoinGrundySet_iff, mem_slidingCoinGrundySet1_iff, mem_slidingCoinGrundySet2_iff,
    mem_slidingCoinGrundySet3_iff] at h₁ h₂
  rcases h₁ with ⟨hm₁, a₁, heq₁⟩ | ⟨a₁, ha₁, hp₁, heq₁⟩ | ⟨a₁, ha₁, hp₁, heq₁⟩ <;>
    rcases h₂ with ⟨hm₂, a₂, heq₂⟩ | ⟨a₂, ha₂, hp₂, heq₂⟩ | ⟨a₂, ha₂, hp₂, heq₂⟩ <;>
    obtain ⟨hx₁, hy₁⟩ := Prod.mk.inj heq₁ <;>
    obtain ⟨hx₂, hy₂⟩ := Prod.mk.inj heq₂ <;>
    omega

private lemma adj_pair_mem_slidingCoinGrundySet_imp {n' c : ℕ}
    (hc : (c, c + 1) ∈ slidingCoinGrundySet n') :
    c + (c + 1) / 2 + 1 = n' ∧ n' % 3 ≠ 2 := by
  rw [mem_slidingCoinGrundySet_iff, mem_slidingCoinGrundySet1_iff, mem_slidingCoinGrundySet2_iff,
    mem_slidingCoinGrundySet3_iff] at hc
  rcases hc with ⟨hm, a, heq⟩ | ⟨a, ha, hp, heq⟩ | ⟨a, ha, hp, heq⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj heq; omega
  · obtain ⟨h1, h2⟩ := Prod.mk.inj heq; omega
  · obtain ⟨h1, h2⟩ := Prod.mk.inj heq; omega

/-- No legal coordinate move leads from a position $p \in G_{n',1}$ to a position
$q \in G_{n',2}$. -/
theorem not_adj_of_mem_set1_of_mem_set2 {n' : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ slidingCoinGrundySet1 n') (hq : q ∈ slidingCoinGrundySet2 n') :
    ¬ slidingCoinCoordDigraph.Adj p q := by
  intro hadj
  have hp' : p ∈ slidingCoinGrundySet n' := mem_slidingCoinGrundySet_iff.mpr (.inl hp)
  have hq' : q ∈ slidingCoinGrundySet n' := mem_slidingCoinGrundySet_iff.mpr (.inr (.inl hq))
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  rw [slidingCoinCoordDigraph_adj_iff] at hadj
  rcases hadj.2 with heq0 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have hlt := fst_lt_snd_of_mem_slidingCoinGrundySet hq'
    rw [heq0] at hlt
    exact Nat.lt_irrefl 0 hlt
  · dsimp only at h1 h2
    subst h2
    have hx := fst_eq_of_mem_slidingCoinGrundySet hp' hq'
    omega
  · dsimp only at h1 h2 h3
    subst h1
    have hy := snd_eq_of_mem_slidingCoinGrundySet hp' hq'
    omega
  · dsimp only at h1 h2
    subst h2
    have hmod : n' % 3 = 2 := (mem_slidingCoinGrundySet1_iff.mp hp).1
    exact (adj_pair_mem_slidingCoinGrundySet_imp hq').2 hmod

/-- The level set $G_{n'} = G_{n',1} \cup G_{n',2} \cup G_{n',3}$ is internally stable in
`slidingCoinCoordDigraph`: no legal coordinate move connects two positions in
$G_{n'}$. -/
theorem not_adj_of_mem_slidingCoinGrundySet {n' : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ slidingCoinGrundySet n') (hq : q ∈ slidingCoinGrundySet n') :
    ¬ slidingCoinCoordDigraph.Adj p q := by
  intro hadj
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  rw [slidingCoinCoordDigraph_adj_iff] at hadj
  rcases hadj.2 with heq0 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have hlt := fst_lt_snd_of_mem_slidingCoinGrundySet hq
    rw [heq0] at hlt
    exact Nat.lt_irrefl 0 hlt
  · dsimp only at h1 h2
    subst h2
    have hx := fst_eq_of_mem_slidingCoinGrundySet hp hq
    omega
  · dsimp only at h1 h2 h3
    subst h1
    have hy := snd_eq_of_mem_slidingCoinGrundySet hp hq
    omega
  · dsimp only at h1 h2
    subst h2
    obtain ⟨hc_eq, hc_mod⟩ := adj_pair_mem_slidingCoinGrundySet_imp hq
    rw [mem_slidingCoinGrundySet_iff, mem_slidingCoinGrundySet1_iff, mem_slidingCoinGrundySet2_iff,
      mem_slidingCoinGrundySet3_iff] at hp
    rcases hp with ⟨hm, -⟩ | ⟨a, ha, -, heq⟩ | ⟨a, ha, -, heq⟩
    · exact hc_mod hm
    · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; omega
    · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; omega

/-! ### 5. Sprague–Grundy theorem and single-strap / four-coin corollaries -/

private lemma slidingCoinGrundyValue_of_not_lt {p : ℕ × ℕ} (hp : ¬ p.1 < p.2) :
    slidingCoinGrundyValue p = 0 := by
  rw [slidingCoinGrundyValue_def, ite_eq_left (Nat.not_lt.mp hp)]

/-- The Sprague–Grundy value of every coordinate pair $p \in \mathbb{N} \times \mathbb{N}$ in
`Papers.arxiv_2504_18606.slidingCoinCoordDigraph` equals
`Papers.arxiv_2504_18606.slidingCoinGrundyValue p`. -/
theorem slidingCoinCoordDigraph_grundy_eq (p : ℕ × ℕ) :
    slidingCoinCoordDigraph.grundy slidingCoinCoordDigraph_wellFounded_flip
        slidingCoinCoordDigraph_isOutLocallyFinite p =
      slidingCoinGrundyValue p := by
  induction p using slidingCoinCoordDigraph_wellFounded_flip.induction with
  | h p ih =>
    refine grundy_eq_iff.mpr ⟨fun q hadj ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ih q hadj]
      have hp : p.1 < p.2 := (slidingCoinCoordDigraph_adj_iff.mp hadj).1
      have hn : 0 < slidingCoinGrundyValue p := slidingCoinGrundyValue_pos_iff.mpr hp
      have hp_mem : p ∈ slidingCoinGrundySet (slidingCoinGrundyValue p) :=
        (slidingCoinGrundyValue_eq_iff_mem hp hn).mp rfl
      intro heq
      have hq_pos : 0 < slidingCoinGrundyValue q := heq.symm ▸ hn
      have hq : q.1 < q.2 := slidingCoinGrundyValue_pos_iff.mp hq_pos
      have hq_mem : q ∈ slidingCoinGrundySet (slidingCoinGrundyValue p) :=
        (slidingCoinGrundyValue_eq_iff_mem hq hn).mp heq
      exact not_adj_of_mem_slidingCoinGrundySet hp_mem hq_mem hadj
    · by_cases hp : p.1 < p.2
      · rcases Nat.eq_zero_or_pos b with rfl | hb_pos
        · have hadj0 : slidingCoinCoordDigraph.Adj p (0, 0) :=
            slidingCoinCoordDigraph_adj_iff.mpr ⟨hp, .inl rfl⟩
          exact ⟨(0, 0), hadj0, (ih (0, 0) hadj0).trans slidingCoinGrundyValue_zero⟩
        · have hn : 0 < slidingCoinGrundyValue p := slidingCoinGrundyValue_pos_iff.mpr hp
          have hp_mem : p ∈ slidingCoinGrundySet (slidingCoinGrundyValue p) :=
            (slidingCoinGrundyValue_eq_iff_mem hp hn).mp rfl
          have ⟨q, hq_mem, hadj⟩ :
              ∃ q ∈ slidingCoinGrundySet b, slidingCoinCoordDigraph.Adj p q := by
            rcases mem_slidingCoinGrundySet_iff.mp hp_mem with h1 | h2 | h3
            · exact exists_adj_mem_slidingCoinGrundySet_of_mem_set1 hb_pos hb h1
            · exact exists_adj_mem_slidingCoinGrundySet_of_mem_set2 hb_pos hb h2
            · exact exists_adj_mem_slidingCoinGrundySet_of_mem_set3 hb_pos hb h3
          have hq_lt : q.1 < q.2 := fst_lt_snd_of_mem_slidingCoinGrundySet hq_mem
          have hval : slidingCoinGrundyValue q = b :=
            (slidingCoinGrundyValue_eq_iff_mem hq_lt hb_pos).mpr hq_mem
          exact ⟨q, hadj, (ih q hadj).trans hval⟩
      · rw [slidingCoinGrundyValue_of_not_lt hp] at hb
        exact (Nat.not_lt_zero b hb).elim

/-- For any positive integer $0 < n$ and coordinate pair $p \in \mathbb{N} \times \mathbb{N}$, the
Grundy value of $p$ in `Papers.arxiv_2504_18606.slidingCoinCoordDigraph` equals $n$ if and only if
$p \in G_n$. -/
theorem slidingCoinCoordDigraph_grundy_eq_iff_mem {p : ℕ × ℕ} {n : ℕ} (hn : 0 < n) :
    slidingCoinCoordDigraph.grundy slidingCoinCoordDigraph_wellFounded_flip
        slidingCoinCoordDigraph_isOutLocallyFinite p = n ↔
      p ∈ slidingCoinGrundySet n := by
  rw [slidingCoinCoordDigraph_grundy_eq]
  by_cases hp : p.1 < p.2
  · exact slidingCoinGrundyValue_eq_iff_mem hp hn
  · refine ⟨fun heq ↦ ?_, fun hmem ↦ (hp (fst_lt_snd_of_mem_slidingCoinGrundySet hmem)).elim⟩
    rw [slidingCoinGrundyValue_of_not_lt hp] at heq
    omega

/-- For every positive integer $0 < n$, the set of coordinate positions of Grundy value $n$ in
`Papers.arxiv_2504_18606.slidingCoinCoordDigraph` equals $G_{n,1} \cup G_{n,2} \cup G_{n,3}$. -/
theorem slidingCoinCoordDigraph_grundy_levelSet {n : ℕ} (hn : 0 < n) :
    {p : ℕ × ℕ | slidingCoinCoordDigraph.grundy slidingCoinCoordDigraph_wellFounded_flip
        slidingCoinCoordDigraph_isOutLocallyFinite p = n} =
      slidingCoinGrundySet1 n ∪ slidingCoinGrundySet2 n ∪ slidingCoinGrundySet3 n := by
  ext p
  rw [Set.mem_ofPred, slidingCoinCoordDigraph_grundy_eq_iff_mem hn, slidingCoinGrundySet_def]

/-- For every valid left-strap board $S \in \text{slidingCoinBoardSet}$, its Grundy value in
`Papers.arxiv_2504_18606.slidingCoinBoardDigraph` is given by
`slidingCoinGrundyValue (slidingCoinBoardToCoord S)`. -/
theorem slidingCoinBoardDigraph_grundy_eq_value {S : Finset ℕ} (hS : S ∈ slidingCoinBoardSet) :
    slidingCoinBoardDigraph.grundy slidingCoinBoardDigraph_wellFounded_flip
        slidingCoinBoardDigraph_isOutLocallyFinite S =
      slidingCoinGrundyValue (slidingCoinBoardToCoord S) :=
  (slidingCoinBoardDigraph_grundy_eq_coord hS).trans (slidingCoinCoordDigraph_grundy_eq _)

/-- For any two occupied squares $u < v$ on the left-directed strap, the Grundy value of $\{u, v\}$
in `Papers.arxiv_2504_18606.slidingCoinBoardDigraph` equals `slidingCoinGrundyValue (u + 1, v + 1)`.
-/
theorem slidingCoinBoardDigraph_grundy_pair {u v : ℕ} (huv : u < v) :
    slidingCoinBoardDigraph.grundy slidingCoinBoardDigraph_wellFounded_flip
        slidingCoinBoardDigraph_isOutLocallyFinite {u, v} =
      slidingCoinGrundyValue (u + 1, v + 1) := by
  rw [slidingCoinBoardDigraph_grundy_eq_value (pair_mem_slidingCoinBoardSet u v),
    slidingCoinBoardToCoord_pair_of_lt huv]

/-- For every positive integer $0 < n$, the valid left-strap boards of Grundy value $n$ in
`Papers.arxiv_2504_18606.slidingCoinBoardDigraph` are precisely those whose coordinate encoding
belongs to $G_n$. -/
theorem slidingCoinBoardDigraph_grundy_levelSet {n : ℕ} (hn : 0 < n) :
    {S : Finset ℕ | S ∈ slidingCoinBoardSet ∧
        slidingCoinBoardDigraph.grundy slidingCoinBoardDigraph_wellFounded_flip
          slidingCoinBoardDigraph_isOutLocallyFinite S = n} =
      {S : Finset ℕ | S ∈ slidingCoinBoardSet ∧
        slidingCoinBoardToCoord S ∈ slidingCoinGrundySet n} := by
  ext S
  simp only [Set.mem_ofPred]
  exact and_congr_right fun hS ↦ by
    rw [slidingCoinBoardDigraph_grundy_eq_coord hS, slidingCoinCoordDigraph_grundy_eq_iff_mem hn]

/-- Among valid left-strap boards $S \in \text{slidingCoinBoardSet}$, $S$ is a
$\mathcal{P}$-position of `Papers.arxiv_2504_18606.slidingCoinBoardDigraph` if and only if
$S = \emptyset$. -/
theorem slidingCoinBoardSet_isPPosition_iff_empty {S : Finset ℕ} (hS : S ∈ slidingCoinBoardSet) :
    slidingCoinBoardDigraph.IsPPosition slidingCoinBoardDigraph_wellFounded_flip S ↔ S = ∅ := by
  refine ⟨fun hP ↦ ?_, fun h ↦ h ▸ isPPosition_of_isSink slidingCoinBoardDigraph_isSink_empty⟩
  by_contra hne
  exact (isNPosition_iff_not_isPPosition.mp
    (slidingCoinBoardDigraph_isNPosition_of_nonempty hS (Finset.nonempty_iff_ne_empty.mpr hne))) hP

/-- For every valid right-strap board $S \in \text{rightSlidingCoinBoardSet}$, its Grundy value in
`Papers.arxiv_2504_18606.rightSlidingCoinBoardDigraph` equals
`slidingCoinGrundyValue (slidingCoinBoardToCoord (rightSlidingCoinToLeft S))`. -/
theorem rightSlidingCoinBoardDigraph_grundy_eq_value {S : Finset ℤ}
    (hS : S ∈ rightSlidingCoinBoardSet) :
    rightSlidingCoinBoardDigraph.grundy rightSlidingCoinBoardDigraph_wellFounded_flip
        rightSlidingCoinBoardDigraph_isOutLocallyFinite S =
      slidingCoinGrundyValue (slidingCoinBoardToCoord (rightSlidingCoinToLeft S)) :=
  (rightSlidingCoinBoardDigraph_grundy_eq_coord hS).trans (slidingCoinCoordDigraph_grundy_eq _)

/-- Closed-form Grundy formula for the four-coin two-direction sliding coins game: the Grundy value
of any board pair $p$ in `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph` is the bitwise
exclusive-or of `slidingCoinGrundyValue (slidingCoinBoardToCoord p.1.1)` and
`slidingCoinGrundyValue (slidingCoinBoardToCoord (rightSlidingCoinToLeft p.2.1))`. -/
theorem twoDirectionSlidingCoinDigraph_grundy_eq_value
    (p : slidingCoinBoardSet × rightSlidingCoinBoardSet) :
    twoDirectionSlidingCoinDigraph.grundy twoDirectionSlidingCoinDigraph_wellFounded_flip
        twoDirectionSlidingCoinDigraph_isOutLocallyFinite p =
      slidingCoinGrundyValue (slidingCoinBoardToCoord p.1.1) ^^^
        slidingCoinGrundyValue (slidingCoinBoardToCoord (rightSlidingCoinToLeft p.2.1)) := by
  rw [twoDirectionSlidingCoinDigraph_grundy_eq_xor p, slidingCoinCoordDigraph_grundy_eq,
    slidingCoinCoordDigraph_grundy_eq]

/-- Closed-form $\mathcal{P}$-position criterion for the four-coin two-direction sliding coins
game: a board pair $p$ is a $\mathcal{P}$-position of
`Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph` if and only if `slidingCoinGrundyValue`
takes equal values on `slidingCoinBoardToCoord p.1.1` and
`slidingCoinBoardToCoord (rightSlidingCoinToLeft p.2.1)`. -/
theorem twoDirectionSlidingCoinDigraph_isPPosition_iff_value
    (p : slidingCoinBoardSet × rightSlidingCoinBoardSet) :
    twoDirectionSlidingCoinDigraph.IsPPosition twoDirectionSlidingCoinDigraph_wellFounded_flip p ↔
      slidingCoinGrundyValue (slidingCoinBoardToCoord p.1.1) =
        slidingCoinGrundyValue (slidingCoinBoardToCoord (rightSlidingCoinToLeft p.2.1)) := by
  rw [twoDirectionSlidingCoinDigraph_isPPosition_iff p, slidingCoinCoordDigraph_grundy_eq,
    slidingCoinCoordDigraph_grundy_eq]

/-- Asymmetric four-coin winning-strategy witness in
`Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph`:
pairing $x = \{1, 5\}$ (two coins, coordinate $(2, 6) \in G_{5,1}$, Grundy value $5$) on the left
strap with $y_{\mathcal{P}} = \{-3, 0\}$ (two coins, mirror $\{0, 3\} \ne \{1, 5\}$, coordinate
$(1, 4) \in G_{5,3}$, Grundy value $5$) on the right strap yields a non-mirror four-coin
$\mathcal{P}$-position of Grundy value $0$, whereas pairing $x$ with $y_{\mathcal{N}} = \{-4, 0\}$
(two coins, mirror $\{0, 4\}$, coordinate $(1, 5) \in G_{4,2}$, Grundy value $4$) yields a
four-coin $\mathcal{N}$-position of Grundy value $1$ with the legal winning move
$(x, y_{\mathcal{N}}) \to (x, y_{\mathcal{P}})$. -/
theorem twoDirectionSlidingCoinDigraph_asymmetric_fourCoin_witness :
    let x : slidingCoinBoardSet := ⟨{1, 5}, pair_mem_slidingCoinBoardSet 1 5⟩
    let yP : rightSlidingCoinBoardSet :=
      ⟨{-3, 0}, by
        rw [mem_rightSlidingCoinBoardSet_iff]
        refine ⟨Finset.card_le_two, fun z hz ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; omega⟩
    let yN : rightSlidingCoinBoardSet :=
      ⟨{-4, 0}, by
        rw [mem_rightSlidingCoinBoardSet_iff]
        refine ⟨Finset.card_le_two, fun z hz ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; omega⟩
    x.1.card = 2 ∧ yP.1.card = 2 ∧ yN.1.card = 2 ∧
      rightSlidingCoinToLeft yP.1 ≠ x.1 ∧
      slidingCoinBoardToCoord x.1 ∈ slidingCoinGrundySet1 5 ∧
      slidingCoinBoardToCoord (rightSlidingCoinToLeft yP.1) ∈ slidingCoinGrundySet3 5 ∧
      slidingCoinBoardToCoord (rightSlidingCoinToLeft yN.1) ∈ slidingCoinGrundySet2 4 ∧
      twoDirectionSlidingCoinDigraph.grundy twoDirectionSlidingCoinDigraph_wellFounded_flip
        twoDirectionSlidingCoinDigraph_isOutLocallyFinite (x, yP) = 0 ∧
      twoDirectionSlidingCoinDigraph.IsPPosition
        twoDirectionSlidingCoinDigraph_wellFounded_flip (x, yP) ∧
      twoDirectionSlidingCoinDigraph.grundy twoDirectionSlidingCoinDigraph_wellFounded_flip
        twoDirectionSlidingCoinDigraph_isOutLocallyFinite (x, yN) = 1 ∧
      twoDirectionSlidingCoinDigraph.IsNPosition
        twoDirectionSlidingCoinDigraph_wellFounded_flip (x, yN) ∧
      twoDirectionSlidingCoinDigraph.Adj (x, yN) (x, yP) := by
  intro x yP yN
  have hx_coord : slidingCoinBoardToCoord x.1 = (2, 6) :=
    slidingCoinBoardToCoord_pair_of_lt (u := 1) (v := 5) (by omega)
  have hyP_left : rightSlidingCoinToLeft yP.1 = {0, 3} := by
    change rightSlidingCoinToLeft {-3, 0} = {0, 3}
    rw [rightSlidingCoinToLeft_pair]
    decide
  have hyN_left : rightSlidingCoinToLeft yN.1 = {0, 4} := by
    change rightSlidingCoinToLeft {-4, 0} = {0, 4}
    rw [rightSlidingCoinToLeft_pair]
    decide
  have hyP_coord : slidingCoinBoardToCoord (rightSlidingCoinToLeft yP.1) = (1, 4) := by
    rw [hyP_left]
    exact slidingCoinBoardToCoord_pair_of_lt (by omega)
  have hyN_coord : slidingCoinBoardToCoord (rightSlidingCoinToLeft yN.1) = (1, 5) := by
    rw [hyN_left]
    exact slidingCoinBoardToCoord_pair_of_lt (by omega)
  have hx_mem : (2, 6) ∈ slidingCoinGrundySet1 5 := by
    rw [mem_slidingCoinGrundySet1_iff]
    exact ⟨by omega, 0, rfl⟩
  have hyP_mem : (1, 4) ∈ slidingCoinGrundySet3 5 := by
    rw [mem_slidingCoinGrundySet3_iff]
    exact ⟨1, by omega, by omega, rfl⟩
  have hyN_mem : (1, 5) ∈ slidingCoinGrundySet2 4 := by
    rw [mem_slidingCoinGrundySet2_iff]
    exact ⟨1, by omega, by omega, rfl⟩
  have hx_val : slidingCoinGrundyValue (2, 6) = 5 :=
    (slidingCoinGrundyValue_eq_iff_mem (by omega) (by omega)).mpr
      (mem_slidingCoinGrundySet_iff.mpr (.inl hx_mem))
  have hyP_val : slidingCoinGrundyValue (1, 4) = 5 :=
    (slidingCoinGrundyValue_eq_iff_mem (by omega) (by omega)).mpr
      (mem_slidingCoinGrundySet_iff.mpr (.inr (.inr hyP_mem)))
  have hyN_val : slidingCoinGrundyValue (1, 5) = 4 :=
    (slidingCoinGrundyValue_eq_iff_mem (by omega) (by omega)).mpr
      (mem_slidingCoinGrundySet_iff.mpr (.inr (.inl hyN_mem)))
  have hgP : twoDirectionSlidingCoinDigraph.grundy twoDirectionSlidingCoinDigraph_wellFounded_flip
      twoDirectionSlidingCoinDigraph_isOutLocallyFinite (x, yP) = 0 := by
    rw [twoDirectionSlidingCoinDigraph_grundy_eq_value, hx_coord, hyP_coord, hx_val, hyP_val]
    decide
  have hgN : twoDirectionSlidingCoinDigraph.grundy twoDirectionSlidingCoinDigraph_wellFounded_flip
      twoDirectionSlidingCoinDigraph_isOutLocallyFinite (x, yN) = 1 := by
    rw [twoDirectionSlidingCoinDigraph_grundy_eq_value, hx_coord, hyN_coord, hx_val, hyN_val]
    decide
  refine ⟨Finset.card_pair (by omega), Finset.card_pair (by omega), Finset.card_pair (by omega),
    ?_, hx_coord ▸ hx_mem, hyP_coord ▸ hyP_mem, hyN_coord ▸ hyN_mem, hgP,
    (grundy_eq_zero_iff_isPPosition (hfin := twoDirectionSlidingCoinDigraph_isOutLocallyFinite)).mp
      hgP,
    hgN,
    (grundy_pos_iff_isNPosition (hfin := twoDirectionSlidingCoinDigraph_isOutLocallyFinite)).mp
      (by omega),
    ?_⟩
  · rw [hyP_left]
    change ({0, 3} : Finset ℕ) ≠ {1, 5}
    decide
  · rw [twoDirectionSlidingCoinDigraph_adj_iff]
    refine .inr ⟨rfl, ?_⟩
    rw [rightSlidingCoinBoardDigraph_adj_iff]
    exact .inr ⟨-4, 0, by omega, by omega, rfl, .inr (.inl ⟨-3, by omega, by omega, rfl⟩)⟩

end Papers.arxiv_2504_18606
