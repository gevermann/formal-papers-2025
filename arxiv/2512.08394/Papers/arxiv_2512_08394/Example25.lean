module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Llorenç Balada Gaggioli, Didier Henrion,
   Milan Korda, "Global optimization of low-rank polynomials", arXiv:2512.08394,
   https://arxiv.org/abs/2512.08394. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08394.Convergence
public import Papers.arxiv_2512_08394.Treewidth
public import Papers.arxiv_2512_08394.Bernstein

/-!
# Worked Example ($r = 2, n = 5$) and Joint Non-Vacuity Witness for LRPOP

This module formalizes Example 3.1 and Figures 1–3 (`fig:X_n`, `fig:X_rn`, `fig:Tree`) from
*Global optimization of low-rank polynomials* (`arXiv:2512.08394`, Section 3, lines 274–418),
together with a joint intended-domain non-vacuity instantiation of Theorem 3.2:

1. **Example 3.1 low-rank polynomial (`r = 2, n = 5`, lines 274–285)**:
   - `example25Factors`: the two rank-one factor tuples
     `(1 + 2 x_1)(-2 + x_2)(-x_3)(3 + x_4)(2 - 3 x_5)` and
     `(-1 + x_1)(2 x_2)(1 + 3 x_3)(-x_4)(1 - x_5)`.
   - `example25Expanded_eq_cpPoly`: exact algebraic identity matching `cpPoly 2 5 example25Factors`
     with its monomial expansion (including the `-3 x_2 x_3 x_4 x_5` term omitted in the
     hand-expanded display of line 280; see `example25PublishedExpanded_ne_cpPoly` and
     `Papers/arxiv-2512.08394/README.md`).
   - `example25_all_pairs_cooccur`: every pair of distinct variables `i ≠ j` in `Fin 5` appears in
     a common nonzero monomial of `example25Expanded`, so the unlifted correlative sparsity graph
     is the complete graph $K_5$ (`Figure 1`).
2. **Clique tree decomposition of $G_{2,5}$ (`Figure 3`, `\label{fig:Tree}`, lines 387–413)**:
   - `example25Bag` and `example25Tree`: the explicit 10-bag clique tree on `LiftedVar 2 5`.
   - `isCorrelativeSparsityDecomp_example25`, `example25Bag_covers_lowRankGraph`, and
     `example25Bag_card_le_four`: verified tree structure, running intersection property, edge
     coverage of `lowRankGraph 2 5`, and maximal bag size `4 = r + 2`.
3. **Joint intended-domain non-vacuity of Theorem 3.2 (`tendsto_lrSOSVal_nonvacuous_witness` and
   `tendsto_lrMomentVal_nonvacuous_witness`)**:
   - Concrete non-constant low-rank polynomial optimization problem (`r = 1, n = 2`,
     `f(x_0, x_1) = (1 + x_0)(2 - x_1)` on `[-1, 1]^2`) with a 2-clique tree decomposition and
     implied variable bounds from Proposition 3.1, verifying every hypothesis of `tendsto_lrSOSVal`
     and `tendsto_lrMomentVal` simultaneously.

## Main declarations

- `Papers.«arxiv-2512.08394».example25Factors`,
  `Papers.«arxiv-2512.08394».example25PublishedExpanded`,
  `Papers.«arxiv-2512.08394».example25Expanded`,
  `Papers.«arxiv-2512.08394».example25Expanded_eq_cpPoly`,
  `Papers.«arxiv-2512.08394».hasCPRankLe_example25Expanded`,
  `Papers.«arxiv-2512.08394».example25PublishedExpanded_ne_cpPoly`,
  `Papers.«arxiv-2512.08394».example25_all_pairs_cooccur`.
- `Papers.«arxiv-2512.08394».example25Bag`,
  `Papers.«arxiv-2512.08394».example25TreeAdj`,
  `Papers.«arxiv-2512.08394».example25Tree`,
  `Papers.«arxiv-2512.08394».isTree_example25Tree`,
  `Papers.«arxiv-2512.08394».isCorrelativeSparsityDecomp_example25`,
  `Papers.«arxiv-2512.08394».example25Bag_covers_lowRankGraph`,
  `Papers.«arxiv-2512.08394».example25Bag_card_le_four`.
- `Papers.«arxiv-2512.08394».witnessFactors`,
  `Papers.«arxiv-2512.08394».witnessBag`,
  `Papers.«arxiv-2512.08394».witnessCliqueIneq`,
  `Papers.«arxiv-2512.08394».witnessCliqueEq`,
  `Papers.«arxiv-2512.08394».witnessCliqueObj`,
  `Papers.«arxiv-2512.08394».tendsto_lrSOSVal_nonvacuous_witness`,
  `Papers.«arxiv-2512.08394».tendsto_lrMomentVal_nonvacuous_witness`.

## Source correspondence

Corresponds to `Full_draft.tex` (`arXiv:2512.08394`):
- Section 3 (`Example 3.1`, `lines 274–317`, `Figure 1` `\label{fig:X_n}`): `example25Factors`,
  `example25PublishedExpanded`, `example25Expanded`, `example25Expanded_eq_cpPoly`,
  `hasCPRankLe_example25Expanded`, `example25PublishedExpanded_ne_cpPoly`,
  `example25_all_pairs_cooccur`.
- Section 3 (`Figures 2–3`, `\label{fig:X_rn}`, `\label{fig:Tree}`, `lines 322–418`):
  `example25Bag`, `example25TreeAdj`, `example25Tree`, `isTree_example25Tree`,
  `isCorrelativeSparsityDecomp_example25`, `example25Bag_covers_lowRankGraph`,
  `example25Bag_card_le_four`.
- Section 3.3 (`Theorem 3.2`, `lines 511–527`): `tendsto_lrSOSVal_nonvacuous_witness`,
  `tendsto_lrMomentVal_nonvacuous_witness`, `isLRMomentFeasible_witness`,
  `exists_isLRSOSFeasible_witness`.

## Formalization notes

See `Papers/arxiv-2512.08394/README.md` (section `Formalization Notes`) for the omitted
`-3 x_2 x_3 x_4 x_5` monomial in the hand-expanded polynomial of Example 3.1
(`Full_draft.tex:280`), witnessed by `example25PublishedExpanded_ne_cpPoly`.
-/

@[expose] public section

open Filter MvPolynomial SimpleGraph Optimization.SumOfSquares

namespace Papers.arxiv_2512_08394

/-! ### Example 3.1: Explicit Rank-2 Polynomial in 5 Variables -/

section Example25Polynomial

/-- Univariate factors for Example 3.1 (`r = 2, n = 5`, `Full_draft.tex:282`):
- Rank 1 (`0`): `(1 + 2 X)(-2 + X)(-X)(3 + X)(2 - 3 X)`
- Rank 2 (`1`): `(-1 + X)(2 X)(1 + 3 X)(-X)(1 - X)` -/
noncomputable def example25Factors : Fin 2 → Fin 5 → Polynomial ℝ
  | 0, 0 => 1 + 2 * Polynomial.X
  | 0, 1 => -2 + Polynomial.X
  | 0, 2 => -Polynomial.X
  | 0, 3 => 3 + Polynomial.X
  | 0, 4 => 2 - 3 * Polynomial.X
  | 1, 0 => -1 + Polynomial.X
  | 1, 1 => 2 * Polynomial.X
  | 1, 2 => 1 + 3 * Polynomial.X
  | 1, 3 => -Polynomial.X
  | 1, 4 => 1 - Polynomial.X

/-- The 19-term expanded polynomial printed in `Full_draft.tex:278-281` (using 0-indexed variables
`X 0, …, X 4` for `x_1, …, x_5`). -/
noncomputable def example25PublishedExpanded : MvPolynomial (Fin 5) ℝ :=
  12 * X 2 + 24 * X 0 * X 2 - 6 * X 1 * X 2 + 4 * X 2 * X 3 + 2 * X 1 * X 3 - 18 * X 2 * X 4 -
    12 * X 0 * X 1 * X 2 + 8 * X 0 * X 2 * X 3 - 2 * X 0 * X 1 * X 3 - 36 * X 0 * X 2 * X 4 +
    4 * X 1 * X 2 * X 3 + 9 * X 1 * X 2 * X 4 - 2 * X 1 * X 3 * X 4 - 6 * X 2 * X 3 * X 4 -
    10 * X 0 * X 1 * X 2 * X 3 + 18 * X 0 * X 1 * X 2 * X 4 + 2 * X 0 * X 1 * X 3 * X 4 -
    12 * X 0 * X 2 * X 3 * X 4 + 12 * X 0 * X 1 * X 2 * X 3 * X 4

/-- The exact expanded polynomial of Example 3.1, restoring the `-3 x_2 x_3 x_4 x_5` term omitted
in `Full_draft.tex:280`. -/
noncomputable def example25Expanded : MvPolynomial (Fin 5) ℝ :=
  example25PublishedExpanded - 3 * X 1 * X 2 * X 3 * X 4

/-- Exact algebraic identity between `example25Expanded` and `cpPoly 2 5 example25Factors`. -/
theorem example25Expanded_eq_cpPoly :
    example25Expanded = cpPoly 2 5 example25Factors := by
  dsimp only [example25Expanded, example25PublishedExpanded]
  rw [cpPoly_def, Fin.sum_univ_two, cpTerm_def, cpTerm_def, Fin.prod_univ_five, Fin.prod_univ_five]
  simp only [example25Factors, univarLift_def, map_add, map_sub, map_neg, map_mul, map_one,
    map_ofNat, Polynomial.aeval_X]
  have hp1 : (1 + 2 * (X 0 : MvPolynomial (Fin 5) ℝ)) * (-2 + X 1) * (-X 2) * (3 + X 3) *
      (2 - 3 * X 4) =
      (6 * X 2 + 12 * X 0 * X 2 - 3 * X 1 * X 2 - 6 * X 0 * X 1 * X 2 + 2 * X 2 * X 3 +
        4 * X 0 * X 2 * X 3 - X 1 * X 2 * X 3 - 2 * X 0 * X 1 * X 2 * X 3) * (2 - 3 * X 4) := by
    ring
  have hp2 : (-1 + (X 0 : MvPolynomial (Fin 5) ℝ)) * (2 * X 1) * (1 + 3 * X 2) * (-X 3) *
      (1 - X 4) =
      (2 * X 1 * X 3 - 2 * X 0 * X 1 * X 3 + 6 * X 1 * X 2 * X 3 - 6 * X 0 * X 1 * X 2 * X 3) *
        (1 - X 4) := by
    ring
  rw [hp1, hp2]
  ring

/-- `example25Expanded` admits a canonical polyadic decomposition of rank at most `2`. -/
theorem hasCPRankLe_example25Expanded :
    HasCPRankLe 2 5 example25Expanded :=
  ⟨example25Factors, example25Expanded_eq_cpPoly⟩

/-- Counterexample witnessing that `example25PublishedExpanded` (`Full_draft.tex:278-281`) omits
`-3 x_2 x_3 x_4 x_5` and therefore differs from `cpPoly 2 5 example25Factors` at `(0, 1, 1, 1, 1)`
(`-1 ≠ -4`). -/
theorem example25PublishedExpanded_ne_cpPoly :
    example25PublishedExpanded ≠ cpPoly 2 5 example25Factors := by
  intro h
  have heval := congrArg (eval (![0, 1, 1, 1, 1] : Fin 5 → ℝ)) h
  rw [← example25Expanded_eq_cpPoly] at heval
  dsimp only [example25Expanded, example25PublishedExpanded] at heval
  simp only [map_sub, map_add, map_mul, map_ofNat, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at heval
  norm_num at heval

/-- **Figure 1 (`fig:X_n`)**: every pair of distinct variables `i ≠ j` in `Fin 5` appears together
in the support of a nonzero monomial of `example25Expanded` (namely `12 x_0 x_1 x_2 x_3 x_4`), so
the correlative sparsity graph of the original unlifted objective is the complete graph $K_5$. -/
theorem example25_all_pairs_cooccur (i j : Fin 5) :
    ∃ s ∈ example25Expanded.support, i ∈ s.support ∧ j ∈ s.support := by
  let sTop : Fin 5 →₀ ℕ :=
    Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 +
      Finsupp.single 3 1 + Finsupp.single 4 1
  have hcoeff : example25Expanded.coeff sTop = 12 := by
    dsimp only [example25Expanded, example25PublishedExpanded]
    have hX : ∀ a : Fin 5, (X a : MvPolynomial (Fin 5) ℝ) = monomial (Finsupp.single a 1) 1 :=
      fun _ ↦ rfl
    have h12 : (12 : MvPolynomial (Fin 5) ℝ) = monomial 0 12 := rfl
    have h24 : (24 : MvPolynomial (Fin 5) ℝ) = monomial 0 24 := rfl
    have h6 : (6 : MvPolynomial (Fin 5) ℝ) = monomial 0 6 := rfl
    have h4 : (4 : MvPolynomial (Fin 5) ℝ) = monomial 0 4 := rfl
    have h2 : (2 : MvPolynomial (Fin 5) ℝ) = monomial 0 2 := rfl
    have h18 : (18 : MvPolynomial (Fin 5) ℝ) = monomial 0 18 := rfl
    have h8 : (8 : MvPolynomial (Fin 5) ℝ) = monomial 0 8 := rfl
    have h36 : (36 : MvPolynomial (Fin 5) ℝ) = monomial 0 36 := rfl
    have h9 : (9 : MvPolynomial (Fin 5) ℝ) = monomial 0 9 := rfl
    have h10 : (10 : MvPolynomial (Fin 5) ℝ) = monomial 0 10 := rfl
    have h3 : (3 : MvPolynomial (Fin 5) ℝ) = monomial 0 3 := rfl
    rw [hX 0, hX 1, hX 2, hX 3, hX 4, h12, h24, h6, h4, h2, h18, h8, h36, h9, h10, h3]
    have hne : ∀ (a b : Fin 5 →₀ ℕ), a 0 ≠ b 0 ∨ a 1 ≠ b 1 ∨ a 2 ≠ b 2 ∨ a 3 ≠ b 3 ∨ a 4 ≠ b 4 →
        a ≠ b := by
      intro a b h hab
      subst hab
      omega
    simp [sTop, hne, C_mul_monomial]
  have hsTop_mem : sTop ∈ example25Expanded.support := by
    rw [mem_support_iff, hcoeff]
    norm_num
  have hmem_sTop : ∀ k : Fin 5, k ∈ sTop.support := fun k ↦ by
    rw [Finsupp.mem_support_iff]
    simp only [sTop, Finsupp.add_apply, Finsupp.single_apply]
    fin_cases k
    · decide
    · decide
    · decide
    · decide
    · decide
  exact ⟨sTop, hsTop_mem, hmem_sTop i, hmem_sTop j⟩

end Example25Polynomial

/-! ### Figure 3: Explicit 10-Bag Clique Tree Decomposition of $G_{2,5}$ -/

section Example25CliqueTree

/-- The 10 bags `C1, …, C10` (indexed `0, …, 9`) of the clique tree decomposition of `G_{2,5}`
depicted in Figure 3 (`\label{fig:Tree}`, `Full_draft.tex:387-400`). -/
def example25Bag : Fin 10 → Finset (LiftedVar 2 5)
  | 0 => {xVar 0, tVar 0 0, tVar 1 0}              -- C1 = {x_1, t_{1,1}, t_{2,1}}
  | 1 => {xVar 1, tVar 0 0, tVar 1 0, tVar 1 1}    -- C2 = {x_2, t_{1,1}, t_{2,1}, t_{2,2}}
  | 2 => {xVar 1, tVar 0 0, tVar 0 1, tVar 1 1}    -- C3 = {x_2, t_{1,1}, t_{1,2}, t_{2,2}}
  | 3 => {xVar 2, tVar 0 1, tVar 1 1, tVar 1 2}    -- C10 = {x_3, t_{1,2}, t_{2,2}, t_{2,3}}
  | 4 => {xVar 2, tVar 0 1, tVar 0 2, tVar 1 2}    -- C9 = {x_3, t_{1,2}, t_{1,3}, t_{2,3}}
  | 5 => {xVar 3, tVar 0 2, tVar 0 3, tVar 1 2}    -- C8 = {x_4, t_{1,3}, t_{1,4}, t_{2,3}}
  | 6 => {xVar 3, tVar 0 3, tVar 1 2, tVar 1 3}    -- C7 = {x_4, t_{1,4}, t_{2,3}, t_{2,4}}
  | 7 => {xVar 4, tVar 0 3, tVar 1 3}              -- C6 = {x_5, t_{1,4}, t_{2,4}}
  | 8 => {xVar 4, tVar 0 3, tVar 0 4}              -- C5 = {x_5, t_{1,4}, t_{1,5}}
  | 9 => {xVar 4, tVar 1 3, tVar 1 4}              -- C4 = {x_5, t_{2,4}, t_{2,5}}

/-- Adjacency relation on `Fin 10` for the clique tree of Figure 3 (`Full_draft.tex:403-412`):
chain `0 - 1 - 2 - 3 - 4 - 5 - 6 - 7` with two leaves `7 - 8` and `7 - 9`. -/
def example25TreeAdj (a b : Fin 10) : Prop :=
  (a.val ≤ 6 ∧ b.val = a.val + 1) ∨ (b.val ≤ 6 ∧ a.val = b.val + 1) ∨
  (a.val = 7 ∧ (b.val = 8 ∨ b.val = 9)) ∨ (b.val = 7 ∧ (a.val = 8 ∨ a.val = 9))

/-- Decidability of adjacency in `example25TreeAdj`. -/
local instance instDecidableRelExample25TreeAdj : DecidableRel example25TreeAdj := fun a b ↦ by
  unfold example25TreeAdj
  infer_instance

/-- Concrete witness: bags `0` (`C1`) and `1` (`C2`) are adjacent in `example25TreeAdj`. -/
theorem example25TreeAdj_zero_one : example25TreeAdj 0 1 := by
  decide

/-- The 10-vertex clique tree `T` of Figure 3 (`\label{fig:Tree}`). -/
def example25Tree : SimpleGraph (Fin 10) where
  Adj := example25TreeAdj
  symm := ⟨fun _ _ h ↦ by
    unfold example25TreeAdj at h ⊢
    tauto⟩
  loopless := ⟨fun a h ↦ by
    unfold example25TreeAdj at h
    omega⟩

/-- Decidability of adjacency in `example25Tree`. -/
local instance instDecidableRelExample25Tree : DecidableRel example25Tree.Adj := fun a b ↦
  show Decidable (example25TreeAdj a b) from inferInstance

private lemma reachable_zero_example25Tree (a : Fin 10) :
    example25Tree.Reachable a 0 := by
  fin_cases a
  · exact Reachable.refl _
  · exact Adj.reachable (by decide : example25Tree.Adj 1 0)
  · exact (Adj.reachable (by decide : example25Tree.Adj 2 1)).trans
      (Adj.reachable (by decide : example25Tree.Adj 1 0))
  · exact (Adj.reachable (by decide : example25Tree.Adj 3 2)).trans
      ((Adj.reachable (by decide : example25Tree.Adj 2 1)).trans
        (Adj.reachable (by decide : example25Tree.Adj 1 0)))
  · exact (Adj.reachable (by decide : example25Tree.Adj 4 3)).trans
      ((Adj.reachable (by decide : example25Tree.Adj 3 2)).trans
        ((Adj.reachable (by decide : example25Tree.Adj 2 1)).trans
          (Adj.reachable (by decide : example25Tree.Adj 1 0))))
  · exact (Adj.reachable (by decide : example25Tree.Adj 5 4)).trans
      ((Adj.reachable (by decide : example25Tree.Adj 4 3)).trans
        ((Adj.reachable (by decide : example25Tree.Adj 3 2)).trans
          ((Adj.reachable (by decide : example25Tree.Adj 2 1)).trans
            (Adj.reachable (by decide : example25Tree.Adj 1 0)))))
  · exact (Adj.reachable (by decide : example25Tree.Adj 6 5)).trans
      ((Adj.reachable (by decide : example25Tree.Adj 5 4)).trans
        ((Adj.reachable (by decide : example25Tree.Adj 4 3)).trans
          ((Adj.reachable (by decide : example25Tree.Adj 3 2)).trans
            ((Adj.reachable (by decide : example25Tree.Adj 2 1)).trans
              (Adj.reachable (by decide : example25Tree.Adj 1 0))))))
  · exact (Adj.reachable (by decide : example25Tree.Adj 7 6)).trans
      ((Adj.reachable (by decide : example25Tree.Adj 6 5)).trans
        ((Adj.reachable (by decide : example25Tree.Adj 5 4)).trans
          ((Adj.reachable (by decide : example25Tree.Adj 4 3)).trans
            ((Adj.reachable (by decide : example25Tree.Adj 3 2)).trans
              ((Adj.reachable (by decide : example25Tree.Adj 2 1)).trans
                (Adj.reachable (by decide : example25Tree.Adj 1 0)))))))
  · exact (Adj.reachable (by decide : example25Tree.Adj 8 7)).trans
      ((Adj.reachable (by decide : example25Tree.Adj 7 6)).trans
        ((Adj.reachable (by decide : example25Tree.Adj 6 5)).trans
          ((Adj.reachable (by decide : example25Tree.Adj 5 4)).trans
            ((Adj.reachable (by decide : example25Tree.Adj 4 3)).trans
              ((Adj.reachable (by decide : example25Tree.Adj 3 2)).trans
                ((Adj.reachable (by decide : example25Tree.Adj 2 1)).trans
                  (Adj.reachable (by decide : example25Tree.Adj 1 0))))))))
  · exact (Adj.reachable (by decide : example25Tree.Adj 9 7)).trans
      ((Adj.reachable (by decide : example25Tree.Adj 7 6)).trans
        ((Adj.reachable (by decide : example25Tree.Adj 6 5)).trans
          ((Adj.reachable (by decide : example25Tree.Adj 5 4)).trans
            ((Adj.reachable (by decide : example25Tree.Adj 4 3)).trans
              ((Adj.reachable (by decide : example25Tree.Adj 3 2)).trans
                ((Adj.reachable (by decide : example25Tree.Adj 2 1)).trans
                  (Adj.reachable (by decide : example25Tree.Adj 1 0))))))))

/-- `example25Tree` is a tree (connected with `9 = 10 - 1` edges). -/
theorem isTree_example25Tree : example25Tree.IsTree := by
  classical
  rw [isTree_iff_connected_and_card]
  refine ⟨{ preconnected := fun a b ↦
              (reachable_zero_example25Tree a).trans (reachable_zero_example25Tree b).symm
            nonempty := ⟨0⟩ }, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

private def example25RootBag : LiftedVar 2 5 → Fin 10
  | .inl 0 => 0
  | .inl 1 => 1
  | .inl 2 => 3
  | .inl 3 => 5
  | .inl 4 => 7
  | .inr (0, 0) => 0
  | .inr (0, 1) => 2
  | .inr (0, 2) => 4
  | .inr (0, 3) => 5
  | .inr (0, 4) => 8
  | .inr (1, 0) => 0
  | .inr (1, 1) => 1
  | .inr (1, 2) => 3
  | .inr (1, 3) => 6
  | .inr (1, 4) => 9

private lemma mem_example25Bag_root :
    ∀ v : LiftedVar 2 5, v ∈ example25Bag (example25RootBag v) := by
  decide

private def example25TreeParent : Fin 10 → Fin 10
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 7
  | 9 => 7

private lemma example25TreeAdj_parent :
    ∀ a : Fin 10, a ≠ 0 → example25TreeAdj a (example25TreeParent a) := by
  decide

private lemma example25TreeParent_lt :
    ∀ a : Fin 10, a ≠ 0 → (example25TreeParent a).val < a.val := by
  decide

private lemma example25RootBag_eq_zero_of_mem_zero :
    ∀ v : LiftedVar 2 5, v ∈ example25Bag 0 → example25RootBag v = 0 := by
  decide

private lemma mem_example25Bag_parent :
    ∀ (v : LiftedVar 2 5) (a : Fin 10),
      v ∈ example25Bag a → a ≠ example25RootBag v →
        v ∈ example25Bag (example25TreeParent a) := by
  decide

private lemma reachable_example25RootBag (v : LiftedVar 2 5) (a : Fin 10)
    (ha : v ∈ example25Bag a) :
    (example25Tree.induce {c : Fin 10 | v ∈ example25Bag c}).Reachable
      ⟨a, ha⟩ ⟨example25RootBag v, mem_example25Bag_root v⟩ := by
  have hwf : ∀ (d : ℕ) (b : Fin 10) (hb : v ∈ example25Bag b), b.val = d →
      (example25Tree.induce {c : Fin 10 | v ∈ example25Bag c}).Reachable
        ⟨b, hb⟩ ⟨example25RootBag v, mem_example25Bag_root v⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro b hb rfl
      by_cases hroot : b = example25RootBag v
      · subst hroot
        exact Reachable.refl _
      · have hb0 : b ≠ 0 := fun h0 ↦ by
          subst h0
          exact hroot (example25RootBag_eq_zero_of_mem_zero v hb).symm
        have hp : v ∈ example25Bag (example25TreeParent b) :=
          mem_example25Bag_parent v b hb hroot
        have hadj : (example25Tree.induce {c : Fin 10 | v ∈ example25Bag c}).Adj
            ⟨b, hb⟩ ⟨example25TreeParent b, hp⟩ :=
          example25TreeAdj_parent b hb0
        exact (Adj.reachable hadj).trans
          (ih (example25TreeParent b).val (example25TreeParent_lt b hb0)
            (example25TreeParent b) hp rfl)
  exact hwf a.val a ha rfl

/-- `(example25Tree, example25Bag)` satisfies all axioms of a correlative sparsity tree
decomposition (`IsCorrelativeSparsityDecomp`) on `LiftedVar 2 5`. -/
theorem isCorrelativeSparsityDecomp_example25 :
    IsCorrelativeSparsityDecomp example25Tree example25Bag := by
  refine ⟨isTree_example25Tree, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact ⟨example25RootBag v, mem_example25Bag_root v⟩
  · intro v ⟨a, ha⟩ ⟨b, hb⟩
    exact (reachable_example25RootBag v a ha).trans (reachable_example25RootBag v b hb).symm

/-- Decidability of adjacency in `lowRankGraph r n`. -/
local instance instDecidableRelLowRankGraph (r n : ℕ) : DecidableRel (lowRankGraph r n).Adj
  | .inl _, .inl _ => isFalse (by simp)
  | .inl i, .inr (_, j) =>
    show Decidable (j.val = i.val ∨ j.val + 1 = i.val) from inferInstance
  | .inr (_, j), .inl i =>
    show Decidable (j.val = i.val ∨ j.val + 1 = i.val) from inferInstance
  | .inr (l, i), .inr (l', j) =>
    show Decidable (l = l' ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) from inferInstance

/-- Every edge of `lowRankGraph 2 5` (`G_{2,5}`) is covered by at least one bag of
`example25Bag`. -/
theorem example25Bag_covers_lowRankGraph (u v : LiftedVar 2 5)
    (hadj : (lowRankGraph 2 5).Adj u v) :
    ∃ a : Fin 10, u ∈ example25Bag a ∧ v ∈ example25Bag a := by
  revert u v hadj
  decide

/-- Every bag in `example25Bag` has cardinality at most `4 = r + 2`, and bag `1` (`C2`) has
cardinality equal to `4`. -/
theorem example25Bag_card_le_four (a : Fin 10) :
    (example25Bag a).card ≤ 4 := by
  revert a
  decide

theorem example25Bag_card_one_eq_four :
    (example25Bag 1).card = 4 := by
  decide

end Example25CliqueTree

/-! ### Joint Intended-Domain Non-Vacuity Witness for Theorem 3.2 -/

section NonVacuousConvergenceWitness

/-- Univariate factors `(1 + X)(2 - X)` for the joint non-vacuity instantiation of Theorem 3.2. -/
noncomputable def witnessFactors : Fin 1 → Fin 2 → Polynomial ℝ
  | 0, 0 => 1 + Polynomial.X
  | 0, 1 => 2 - Polynomial.X

/-- Two-clique cover `I_0 = {x_0, t_{0,0}, t_{0,1}}` and `I_1 = {x_1, t_{0,0}, t_{0,1}}` of
`LiftedVar 1 2`. -/
def witnessBag : Fin 2 → Finset (LiftedVar 1 2)
  | 0 => {xVar 0, tVar 0 0, tVar 0 1}
  | 1 => {xVar 1, tVar 0 0, tVar 0 1}

/-- Clique inequality constraints combining box bounds `1 - x_i^2 ≥ 0` with the implied
Proposition 3.1 bounds `2^2 - t_{0,0}^2 ≥ 0` and `6^2 - t_{0,1}^2 ≥ 0`. -/
noncomputable def witnessCliqueIneq : ∀ a : Fin 2, Fin 3 → MvPolynomial (witnessBag a) ℝ
  | 0, 0 => C (1 ^ 2) - X ⟨xVar 0, by decide⟩ ^ 2
  | 0, 1 => C (2 ^ 2) - X ⟨tVar 0 0, by decide⟩ ^ 2
  | 0, 2 => C (6 ^ 2) - X ⟨tVar 0 1, by decide⟩ ^ 2
  | 1, 0 => C (1 ^ 2) - X ⟨xVar 1, by decide⟩ ^ 2
  | 1, 1 => C (2 ^ 2) - X ⟨tVar 0 0, by decide⟩ ^ 2
  | 1, 2 => C (6 ^ 2) - X ⟨tVar 0 1, by decide⟩ ^ 2

/-- Clique lifting equality constraints `h_{0,0}` on `I_0` and `h_{0,1}` on `I_1`. -/
noncomputable def witnessCliqueEq : ∀ a : Fin 2, Fin 1 → MvPolynomial (witnessBag a) ℝ
  | 0, 0 => X ⟨tVar 0 0, by decide⟩ - (1 + X ⟨xVar 0, by decide⟩)
  | 1, 0 => X ⟨tVar 0 1, by decide⟩ - X ⟨tVar 0 0, by decide⟩ * (2 - X ⟨xVar 1, by decide⟩)

/-- Clique objective decomposition `0 + t_{0,1} = lrLiftedObj 1 2`. -/
noncomputable def witnessCliqueObj : ∀ a : Fin 2, MvPolynomial (witnessBag a) ℝ
  | 0 => 0
  | 1 => X ⟨tVar 0 1, by decide⟩

private lemma isCorrelativeSparsityDecomp_witness :
    IsCorrelativeSparsityDecomp (pathGraph 2) witnessBag := by
  have hcov : ∀ v : LiftedVar 1 2, ∃ a : Fin 2, v ∈ witnessBag a := by
    decide
  refine ⟨isTree_pathGraph_add_one 1, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact hcov v
  · intro v ⟨a, ha⟩ ⟨b, hb⟩
    by_cases hab : a = b
    · subst hab
      exact Reachable.refl _
    · have hadj : (pathGraph 2).Adj a b := by
        fin_cases a
        · fin_cases b
          · exact absurd rfl hab
          · decide
        · fin_cases b
          · decide
          · exact absurd rfl hab
      exact Adj.reachable hadj

private lemma isCliqueArchimedean_witness :
    ∀ a : Fin 2,
      (AddSubmonoid.quadraticModuleClosure
        (Set.range (witnessCliqueIneq a) ∪ Set.range (witnessCliqueEq a) ∪
          Set.range (fun e ↦ -witnessCliqueEq a e))).IsArchimedeanQuadraticModule := by
  have hIneqArch : IsCliqueArchimedean witnessCliqueIneq := by
    refine isCliqueArchimedean_lifted_augmented witnessCliqueIneq fun a v ↦ ?_
    fin_cases a
    · rcases v with ⟨v, hv⟩
      fin_cases v
      · exact ⟨1, by
          have hmem := AddSubmonoid.subset_quadraticModuleClosure
            (Set.range (witnessCliqueIneq 0)) ⟨0, rfl⟩
          simpa [witnessCliqueIneq] using hmem⟩
      · exact absurd hv (by decide)
      · exact ⟨2, by
          have hmem := AddSubmonoid.subset_quadraticModuleClosure
            (Set.range (witnessCliqueIneq 0)) ⟨1, rfl⟩
          simpa [witnessCliqueIneq] using hmem⟩
      · exact ⟨6, by
          have hmem := AddSubmonoid.subset_quadraticModuleClosure
            (Set.range (witnessCliqueIneq 0)) ⟨2, rfl⟩
          simpa [witnessCliqueIneq] using hmem⟩
    · rcases v with ⟨v, hv⟩
      fin_cases v
      · exact absurd hv (by decide)
      · exact ⟨1, by
          have hmem := AddSubmonoid.subset_quadraticModuleClosure
            (Set.range (witnessCliqueIneq 1)) ⟨0, rfl⟩
          simpa [witnessCliqueIneq] using hmem⟩
      · exact ⟨2, by
          have hmem := AddSubmonoid.subset_quadraticModuleClosure
            (Set.range (witnessCliqueIneq 1)) ⟨1, rfl⟩
          simpa [witnessCliqueIneq] using hmem⟩
      · exact ⟨6, by
          have hmem := AddSubmonoid.subset_quadraticModuleClosure
            (Set.range (witnessCliqueIneq 1)) ⟨2, rfl⟩
          simpa [witnessCliqueIneq] using hmem⟩
  intro a
  have hsub : AddSubmonoid.quadraticModuleClosure (Set.range (witnessCliqueIneq a)) ≤
      AddSubmonoid.quadraticModuleClosure
        (Set.range (witnessCliqueIneq a) ∪ Set.range (witnessCliqueEq a) ∪
          Set.range (fun e ↦ -witnessCliqueEq a e)) := by
    rw [AddSubmonoid.quadraticModuleClosure_def, AddSubmonoid.quadraticModuleClosure_def]
    apply AddSubmonoid.closure_mono
    rintro x (hx | ⟨p, s, hs, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨p, s, Set.subset_union_left (Set.subset_union_left hs), rfl⟩
  refine ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, fun f ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hIneqArch a).2 f
  exact ⟨k, hsub hk⟩

private lemma witness_hf_rep :
    ∑ a : Fin 2, cliqueLift witnessBag a (witnessCliqueObj a) = lrLiftedObj 1 2 := by
  rw [Fin.sum_univ_two, lrLiftedObj_of_pos (by omega), Fin.sum_univ_one]
  simp [witnessCliqueObj, cliqueLift_X]

private lemma witness_hfeas_eq :
    sparseEqFeasible witnessBag witnessCliqueIneq witnessCliqueEq =
      liftedFeasible witnessFactors (unitBoxConstraints 2) := by
  ext z
  rw [mem_sparseEqFeasible_iff, liftedFeasible_def]
  change ((∀ (a : Fin 2) (j : Fin 3),
        0 ≤ (eval fun v : witnessBag a ↦ z v.1) (witnessCliqueIneq a j)) ∧
      ∀ (a : Fin 2) (e : Fin 1),
        (eval fun v : witnessBag a ↦ z v.1) (witnessCliqueEq a e) = 0) ↔
    ((fun i ↦ z (xVar i)) ∈ popFeasible (unitBoxConstraints 2) ∧
      ∀ (l : Fin 1) (i : Fin 2), (eval z) (lrLiftEq witnessFactors l i) = 0)
  rw [mem_popFeasible_unitBoxConstraints_iff]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    and_true]
  have hlr0 : lrLiftEq witnessFactors 0 0 = lrLiftEq witnessFactors 0 ⟨0, by omega⟩ := rfl
  have hlr1 : lrLiftEq witnessFactors 0 1 = lrLiftEq witnessFactors 0 ⟨0 + 1, by omega⟩ := rfl
  rw [hlr0, lrLiftEq_zero, hlr1, lrLiftEq_succ]
  simp only [witnessCliqueIneq, witnessCliqueEq, witnessFactors, univarLift_def, map_add,
    map_sub, map_one, map_mul, map_pow, map_ofNat, eval_X, Polynomial.aeval_X, Set.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx0, _, _⟩, ⟨hx1, _, _⟩⟩, ⟨ht0, ht1⟩⟩
    have hx0_abs : |z (xVar 0)| ≤ 1 := by nlinarith [sq_abs (z (xVar 0)), abs_nonneg (z (xVar 0))]
    have hx1_abs : |z (xVar 1)| ≤ 1 := by nlinarith [sq_abs (z (xVar 1)), abs_nonneg (z (xVar 1))]
    exact ⟨⟨abs_le.mp hx0_abs, abs_le.mp hx1_abs⟩, ⟨ht0, ht1⟩⟩
  · rintro ⟨⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩, ⟨ht0, ht1⟩⟩
    have ht0' : z (tVar 0 0) - (1 + z (xVar 0)) = 0 := ht0
    have ht1' : z (tVar 0 1) - z (tVar 0 0) * (2 - z (xVar 1)) = 0 := ht1
    have ht0_eq : z (tVar 0 0) = 1 + z (xVar 0) := by linarith
    have ht1_eq : z (tVar 0 1) = z (tVar 0 0) * (2 - z (xVar 1)) := by linarith
    have hp_nonneg : 0 ≤ (1 + z (xVar 0)) * (2 - z (xVar 1)) := by nlinarith
    have hp_le : (1 + z (xVar 0)) * (2 - z (xVar 1)) ≤ 6 := by nlinarith
    refine ⟨⟨⟨by nlinarith, by nlinarith, ?_⟩, ⟨by nlinarith, by nlinarith, ?_⟩⟩, ⟨ht0, ht1⟩⟩
    · rw [ht1_eq, ht0_eq]
      nlinarith
    · rw [ht1_eq, ht0_eq]
      nlinarith

/-- **Concrete `IsLRMomentFeasible` witness**: point evaluation at `liftPoint witnessFactors (-1)`
is LRPOP moment feasible at order `1` on `(witnessBag, witnessCliqueIneq, witnessCliqueEq)`. -/
theorem isLRMomentFeasible_witness :
    let z := liftPoint witnessFactors (fun _ : Fin 2 ↦ (-1 : ℝ))
    IsLRMomentFeasible 1 witnessBag witnessCliqueIneq witnessCliqueEq
      (fun a ↦ (aeval (fun v : witnessBag a ↦ z v.1)).toLinearMap) := by
  intro z
  have hz : z ∈ sparseEqFeasible witnessBag witnessCliqueIneq witnessCliqueEq := by
    rw [witness_hfeas_eq]
    exact liftPoint_mem_liftedFeasible witnessFactors (negOne_mem_popFeasible_unitBoxConstraints 2)
  refine isLRMomentFeasible_eval (fun a j ↦ ?_) hz
  have hsq : ∀ (R : ℝ) (v : witnessBag a),
      polyHalfDegree (C R - X v ^ 2 : MvPolynomial (witnessBag a) ℝ) ≤ 1 := fun R v ↦ by
    rw [polyHalfDegree_le_iff, sub_eq_add_neg,
      show -(X v ^ 2 : MvPolynomial (witnessBag a) ℝ) = (-1 : ℝ) • X v ^ 2 by simp]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_smul_le _ _).trans (by simp)))
  fin_cases a
  · fin_cases j
    · exact hsq (1 ^ 2) ⟨xVar 0, by decide⟩
    · exact hsq (2 ^ 2) ⟨tVar 0 0, by decide⟩
    · exact hsq (6 ^ 2) ⟨tVar 0 1, by decide⟩
  · fin_cases j
    · exact hsq (1 ^ 2) ⟨xVar 1, by decide⟩
    · exact hsq (2 ^ 2) ⟨tVar 0 0, by decide⟩
    · exact hsq (6 ^ 2) ⟨tVar 0 1, by decide⟩

/-- **Concrete `IsLRSOSFeasible` witness**: the lower bound `-1 < 0 ≤ (1 + x_0)(2 - x_1)` on
`[-1, 1]^2` becomes LRPOP dual SOS feasible on `(witnessBag, witnessCliqueIneq, witnessCliqueEq,
witnessCliqueObj)` for all sufficiently large relaxation orders `k ≥ k₀`. -/
theorem exists_isLRSOSFeasible_witness :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      IsLRSOSFeasible k witnessBag witnessCliqueIneq witnessCliqueEq witnessCliqueObj (-1) := by
  refine exists_isLRSOSFeasible_of_lt_popOptVal isCorrelativeSparsityDecomp_witness
    witnessCliqueIneq witnessCliqueEq witnessCliqueObj isCliqueArchimedean_witness
    witness_hf_rep witness_hfeas_eq ⟨_, negOne_mem_popFeasible_unitBoxConstraints 2⟩ ?_
  have hge0 : (0 : ℝ) ≤ popOptVal (cpPoly 1 2 witnessFactors) (unitBoxConstraints 2) := by
    refine le_popOptVal ⟨_, negOne_mem_popFeasible_unitBoxConstraints 2⟩ fun x hx ↦ ?_
    rw [mem_popFeasible_unitBoxConstraints_iff] at hx
    have hx0 := hx 0
    have hx1 := hx 1
    rw [Set.mem_Icc] at hx0 hx1
    rw [eval_cpPoly, Fin.sum_univ_one, Fin.prod_univ_two]
    simp only [witnessFactors, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    nlinarith
  linarith

/-- **Joint intended-domain non-vacuity witness for Theorem 3.2 (dual SOS convergence)**:
all hypotheses of `tendsto_lrSOSVal` hold simultaneously on the non-constant low-rank polynomial
`(1 + x_0)(2 - x_1)` over `[-1, 1]^2` with implied variable bounds from Proposition 3.1, yielding
`lrSOSVal k → popOptVal`. -/
theorem tendsto_lrSOSVal_nonvacuous_witness :
    Tendsto (fun k : ℕ ↦ lrSOSVal k witnessBag witnessCliqueIneq witnessCliqueEq witnessCliqueObj)
      atTop (nhds (popOptVal (cpPoly 1 2 witnessFactors) (unitBoxConstraints 2))) :=
  tendsto_lrSOSVal isCorrelativeSparsityDecomp_witness witnessCliqueIneq witnessCliqueEq
    witnessCliqueObj isCliqueArchimedean_witness witness_hf_rep witness_hfeas_eq
    ⟨_, negOne_mem_popFeasible_unitBoxConstraints 2⟩

/-- **Joint intended-domain non-vacuity witness for Theorem 3.2 (primal moment convergence)**:
all hypotheses of `tendsto_lrMomentVal` hold simultaneously on `(1 + x_0)(2 - x_1)` over
`[-1, 1]^2`, yielding `lrMomentVal k → popOptVal`. -/
theorem tendsto_lrMomentVal_nonvacuous_witness :
    Tendsto
      (fun k : ℕ ↦ lrMomentVal k witnessBag witnessCliqueIneq witnessCliqueEq witnessCliqueObj)
      atTop (nhds (popOptVal (cpPoly 1 2 witnessFactors) (unitBoxConstraints 2))) :=
  tendsto_lrMomentVal isCorrelativeSparsityDecomp_witness witnessCliqueIneq witnessCliqueEq
    witnessCliqueObj isCliqueArchimedean_witness witness_hf_rep witness_hfeas_eq
    ⟨_, negOne_mem_popFeasible_unitBoxConstraints 2⟩

end NonVacuousConvergenceWitness

end Papers.arxiv_2512_08394
