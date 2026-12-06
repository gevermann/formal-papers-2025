module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, "Explicit
   Baker--Campbell--Hausdorff Radii in Special Banach--Malcev Algebras of Shifts",
   arXiv:2511.06357, https://arxiv.org/abs/2511.06357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06357.ShiftAlgebra
public import Papers.arxiv_2511_06357.CatalanBCH
public import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Papers.arxiv_2511_06357.ShiftModels

/-!
# Sign-Shift Counterexamples and Good-Tree Asymptotics

Formalization of the anticommutative/sign-shift counterexamples and Definition A.9 good-tree
cardinality bounds in Appendix A.3 (`main.tex:1013–1235`) of Nassim Athmouni,
*Explicit Baker–Campbell–Hausdorff Radii in Special Banach–Malcev Algebras of Shifts*
(`arXiv:2511.06357v1`), under standard Lean axioms:

1. **Anticommutative/Malcev obstructions to literal Propositions A.3 & A.6**:
   - On `balancedTree4 = [[•, •], [•, •]]`, every `{x, y}` labeling evaluates to `0` in any
     `MalcevRing`, so in every `NormedMalcevRing` with `B = 1` and `‖x‖ = ‖y‖ = t > 0` the `n = 4`
     tree sum satisfies `≤ 4 * t ^ 4 < catalan 3 * t ^ 4`.
   - For `signStencil` on `ShiftSpace (fun n ↦ α ^ n) hw` (`0 < α`), `shiftBracketConst = 1`, the
     Malcev identity fails on `(S^1, S^2, S^4)`, and `[[a • S^1, b • S^M], a • S^1] =
     -(a ^ 2 * b) • S^(M + 2)` for `M ≥ 2`.
2. **Exact cardinality and vanishing Catalan density of Definition A.9 good trees**:
   - Every pure-`x` good tree is `.nil`, giving `#(goodLabeledTrees k) = 2 ^ k` and
     `#(goodTreeShapes k) = 2 ^ (k - 1)` for all `k ≥ 1`, so both ratios over `catalan k` tend to
     `0` as `k → ∞` (refuting `|G_n| ~ c_0 C_{n-1}` in `main.tex:1214`).

## Main declarations

- `Papers.arxiv_2511_06357.balancedTree4`,
  `Papers.arxiv_2511_06357.evalTreeBracket_balancedTree4_malcev`,
  `Papers.arxiv_2511_06357.sum_norm_evalTreeBracket_lt_catalan_three`,
  `Papers.arxiv_2511_06357.sum_all_norm_evalTreeBracket_lt_catalan_three`,
  `Papers.arxiv_2511_06357.not_exists_malcev_catalan_attained`,
  `Papers.arxiv_2511_06357.exists_special_banachMalcev_unit_bracketConst_pair`
- `Papers.arxiv_2511_06357.signStencil`,
  `Papers.arxiv_2511_06357.shiftBracketConst_signStencil`,
  `Papers.arxiv_2511_06357.signStencil_not_malcev`,
  `Papers.arxiv_2511_06357.evalTreeOp_signStencil_leftComb3_neg`
- `Papers.arxiv_2511_06357.isGoodTree`, `Papers.arxiv_2511_06357.goodLabeledTrees`,
  `Papers.arxiv_2511_06357.goodTreeShapes`, `Papers.arxiv_2511_06357.card_goodLabeledTrees`,
  `Papers.arxiv_2511_06357.card_goodTreeShapes`,
  `Papers.arxiv_2511_06357.tendsto_card_goodLabeledTrees_div_catalan`,
  `Papers.arxiv_2511_06357.tendsto_card_goodTreeShapes_div_catalan`,
  `Papers.arxiv_2511_06357.not_isEquivalent_goodTrees_catalan`
-/

public noncomputable section

open Filter Set SequenceSpace
open scoped BigOperators Topology Asymptotics

namespace Papers.arxiv_2511_06357

/-! ### 1. Counterexamples to literal anticommutative/Malcev Propositions A.3 and A.6 -/

section AnticommutativeCounterexamples

/-- The balanced full binary tree `[[•, •], [•, •]]` with `3` internal nodes and `4` leaves. -/
@[nolint defsWithUnderscore]
def balancedTree4 : BinaryTree Unit :=
  .node () (.node () .nil .nil) (.node () .nil .nil)

/-- Definitional unfolding of `balancedTree4`. -/
theorem balancedTree4_def :
    balancedTree4 = .node () (.node () .nil .nil) (.node () .nil .nil) := by rfl

/-- `balancedTree4` has `3` internal nodes. -/
@[simp, grind =]
theorem numNodes_balancedTree4 : balancedTree4.numNodes = 3 := by rfl

/-- `balancedTree4` has `4` leaves. -/
@[simp, grind =]
theorem numLeaves_balancedTree4 : balancedTree4.numLeaves = 4 := by rfl

/-- `balancedTree4` belongs to `BinaryTree.treesOfNumNodesEq 3`. -/
theorem balancedTree4_mem_treesOfNumNodesEq :
    balancedTree4 ∈ BinaryTree.treesOfNumNodesEq 3 :=
  BinaryTree.mem_treesOfNumNodesEq.mpr numNodes_balancedTree4

private lemma evalTreeBracket_pair_mem_orbit {M : Type*} [AddCommGroup M] [Bracket M M]
    (haddL : ∀ u v z : M, ⁅u + v, z⁆ = ⁅u, z⁆ + ⁅v, z⁆)
    (haddR : ∀ u v z : M, ⁅u, v + z⁆ = ⁅u, v⁆ + ⁅u, z⁆)
    (hself : ∀ u : M, ⁅u, u⁆ = 0) (x y : M)
    (w : Fin (BinaryTree.node () .nil .nil).numLeaves → Bool) :
    evalTreeBracket x y (.node () .nil .nil) w = 0 ∨
      evalTreeBracket x y (.node () .nil .nil) w = ⁅x, y⁆ ∨
      evalTreeBracket x y (.node () .nil .nil) w = -⁅x, y⁆ := by
  have hskew : ∀ a b : M, ⁅a, b⁆ = -⁅b, a⁆ := fun a b ↦ eq_neg_of_add_eq_zero_left <| by
    have h := hself (a + b)
    rw [haddL, haddR, haddR, hself a, hself b, zero_add, add_zero] at h; exact h
  rw [evalTreeBracket_node, evalTreeBracket_nil, evalTreeBracket_nil]
  cases leftLabeling w nilLeafIdx <;> cases rightLabeling w nilLeafIdx
  · exact Or.inl (hself x)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (hskew y x))
  · exact Or.inl (hself y)

private lemma evalTreeBracket_eq_zero_of_eq_balanced {M : Type*} [AddCommGroup M] [Bracket M M]
    (haddL : ∀ u v z : M, ⁅u + v, z⁆ = ⁅u, z⁆ + ⁅v, z⁆)
    (haddR : ∀ u v z : M, ⁅u, v + z⁆ = ⁅u, v⁆ + ⁅u, z⁆)
    (hself : ∀ u : M, ⁅u, u⁆ = 0) (x y : M) {t : BinaryTree Unit}
    (ht : t = .node () (.node () .nil .nil) (.node () .nil .nil))
    (w : Fin t.numLeaves → Bool) :
    evalTreeBracket x y t w = 0 := by
  subst ht
  have hzeroL : ∀ b : M, ⁅(0 : M), b⁆ = 0 := fun b ↦
    add_left_cancel (by rw [← haddL 0 0 b, zero_add, add_zero])
  have hzeroR : ∀ a : M, ⁅a, (0 : M)⁆ = 0 := fun a ↦
    add_left_cancel (by rw [← haddR a 0 0, zero_add, add_zero])
  have hnegL : ∀ a b : M, ⁅-a, b⁆ = -⁅a, b⁆ := fun a b ↦
    eq_neg_of_add_eq_zero_left (by rw [← haddL (-a) a b, neg_add_cancel, hzeroL])
  have hnegR : ∀ a b : M, ⁅a, -b⁆ = -⁅a, b⁆ := fun a b ↦
    eq_neg_of_add_eq_zero_left (by rw [← haddR a (-b) b, neg_add_cancel, hzeroR])
  rw [evalTreeBracket_node]
  rcases evalTreeBracket_pair_mem_orbit haddL haddR hself x y (leftLabeling w) with h | h | h <;>
    rcases evalTreeBracket_pair_mem_orbit haddL haddR hself x y (rightLabeling w) with
      g | g | g <;>
    simp only [h, g, hzeroL, hzeroR, hnegL, hnegR, hself ⁅x, y⁆, neg_zero]

/-- In any additive group with a bi-additive diagonal-zero bracket, `balancedTree4` evaluates to
`0` for every `{x, y}` leaf labeling `w`. -/
theorem evalTreeBracket_balancedTree4_eq_zero {M : Type*} [AddCommGroup M] [Bracket M M]
    (haddL : ∀ u v z : M, ⁅u + v, z⁆ = ⁅u, z⁆ + ⁅v, z⁆)
    (haddR : ∀ u v z : M, ⁅u, v + z⁆ = ⁅u, v⁆ + ⁅u, z⁆)
    (hself : ∀ u : M, ⁅u, u⁆ = 0) (x y : M)
    (w : Fin balancedTree4.numLeaves → Bool) :
    evalTreeBracket x y balancedTree4 w = 0 :=
  evalTreeBracket_eq_zero_of_eq_balanced haddL haddR hself x y balancedTree4_def w

/-- In every `MalcevRing`, `evalTreeBracket x y balancedTree4 w = 0` for all `x, y` and `w`. -/
@[simp]
theorem evalTreeBracket_balancedTree4_malcev {𝔤 : Type*} [MalcevRing 𝔤] (x y : 𝔤)
    (w : Fin balancedTree4.numLeaves → Bool) :
    evalTreeBracket x y balancedTree4 w = 0 :=
  evalTreeBracket_balancedTree4_eq_zero MalcevRing.add_lie MalcevRing.lie_add
    MalcevRing.lie_self x y w

private lemma card_erase_balancedTree4 :
    ((BinaryTree.treesOfNumNodesEq 3).erase balancedTree4).card = 4 := by
  rw [Finset.card_erase_of_mem balancedTree4_mem_treesOfNumNodesEq,
    BinaryTree.treesOfNumNodesEq_card_eq_catalan, catalan_three]

private lemma evalTreeBracket_eq_evalTreeOp {M : Type*} [Bracket M M] (x y : M)
    (T : BinaryTree Unit) (w : Fin T.numLeaves → Bool) :
    evalTreeBracket x y T w = evalTreeOp (fun u v ↦ ⁅u, v⁆) x y T w := by
  induction T with
  | nil => rw [evalTreeBracket_nil, evalTreeOp_nil]
  | node u l r ihl ihr => cases u; rw [evalTreeBracket_node, evalTreeOp_node, ihl, ihr]

/-- **Disproof of literal Proposition A.3 at `n = 4` (single
labeling per tree)**: in any `NormedMalcevRing` with `‖⁅u, v⁆‖ ≤ ‖u‖ * ‖v‖` and `‖x‖ = ‖y‖ = t > 0`,
`∑ T ∈ BinaryTree.treesOfNumNodesEq 3, ‖evalTreeBracket x y T (w_T T)‖ ≤
4 * t ^ 4 < C_3 * t ^ 4`. -/
theorem sum_norm_evalTreeBracket_lt_catalan_three {𝔤 : Type*} [NormedMalcevRing 𝔤]
    (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ ‖u‖ * ‖v‖) {x y : 𝔤} {t : ℝ}
    (hx : ‖x‖ = t) (hy : ‖y‖ = t) (ht : 0 < t)
    (w_T : (T : BinaryTree Unit) → Fin T.numLeaves → Bool) :
    (∑ T ∈ BinaryTree.treesOfNumNodesEq 3, ‖evalTreeBracket x y T (w_T T)‖) ≤ 4 * t ^ 4 ∧
      4 * t ^ 4 < (catalan 3 : ℝ) * t ^ 4 := by
  have hB1 : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v ↦ by simpa only [one_mul] using hB u v
  refine ⟨?_, by rw [catalan_three, Nat.cast_ofNat]; have := pow_pos ht 4; linarith⟩
  rw [← Finset.add_sum_erase _ _ balancedTree4_mem_treesOfNumNodesEq,
    evalTreeBracket_balancedTree4_malcev, norm_zero, zero_add]
  calc (∑ T ∈ (BinaryTree.treesOfNumNodesEq 3).erase balancedTree4,
          ‖evalTreeBracket x y T (w_T T)‖)
      ≤ ∑ _T ∈ (BinaryTree.treesOfNumNodesEq 3).erase balancedTree4, t ^ 4 := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        have hnodes : T.numNodes = 3 :=
          BinaryTree.mem_treesOfNumNodesEq.mp (Finset.mem_of_mem_erase hT)
        have hleaves : T.numLeaves = 4 := by rw [BinaryTree.numLeaves_eq_numNodes_succ, hnodes]
        have hmon := norm_evalTreeBracket_le_monomial zero_le_one hB1 x y T (w_T T)
        rwa [hnodes, one_pow, one_mul, hx, hy, ← pow_add, countX_add_countY, hleaves] at hmon
    _ = 4 * t ^ 4 := by rw [Finset.sum_const, card_erase_balancedTree4, nsmul_eq_mul]; norm_num

/-- **Disproof of literal Proposition A.3 at `n = 4` (summed over all `16` leaf labelings)**: in
any `NormedMalcevRing` with `‖⁅u, v⁆‖ ≤ ‖u‖ * ‖v‖` and `0 < ‖x‖ + ‖y‖`, the full `4`-leaf norm sum
is at most `4 * (‖x‖ + ‖y‖) ^ 4 < C_3 * (‖x‖ + ‖y‖) ^ 4`. -/
theorem sum_all_norm_evalTreeBracket_lt_catalan_three {𝔤 : Type*} [NormedMalcevRing 𝔤]
    (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ ‖u‖ * ‖v‖) {x y : 𝔤} (hxy : 0 < ‖x‖ + ‖y‖) :
    (∑ T ∈ BinaryTree.treesOfNumNodesEq 3,
        ∑ w : Fin T.numLeaves → Bool, ‖evalTreeBracket x y T w‖) ≤ 4 * (‖x‖ + ‖y‖) ^ 4 ∧
      4 * (‖x‖ + ‖y‖) ^ 4 < (catalan 3 : ℝ) * (‖x‖ + ‖y‖) ^ 4 := by
  have hB1 : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v ↦ by simpa only [one_mul] using hB u v
  refine ⟨?_, by rw [catalan_three, Nat.cast_ofNat]; have := pow_pos hxy 4; linarith⟩
  have hbal : (∑ w : Fin balancedTree4.numLeaves → Bool, ‖evalTreeBracket x y balancedTree4 w‖) =
      0 := Finset.sum_eq_zero fun w _ ↦ by rw [evalTreeBracket_balancedTree4_malcev, norm_zero]
  rw [← Finset.add_sum_erase _ _ balancedTree4_mem_treesOfNumNodesEq, hbal, zero_add]
  calc (∑ T ∈ (BinaryTree.treesOfNumNodesEq 3).erase balancedTree4,
          ∑ w : Fin T.numLeaves → Bool, ‖evalTreeBracket x y T w‖)
      ≤ ∑ _T ∈ (BinaryTree.treesOfNumNodesEq 3).erase balancedTree4, (‖x‖ + ‖y‖) ^ 4 := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        have hnodes : T.numNodes = 3 :=
          BinaryTree.mem_treesOfNumNodesEq.mp (Finset.mem_of_mem_erase hT)
        have hleaves : T.numLeaves = 4 := by rw [BinaryTree.numLeaves_eq_numNodes_succ, hnodes]
        simp_rw [evalTreeBracket_eq_evalTreeOp]
        simpa only [hnodes, hleaves, one_pow, one_mul] using
          sum_norm_evalTreeOp_le (fun u v ↦ ⁅u, v⁆) zero_le_one hB1 x y T
    _ = 4 * (‖x‖ + ‖y‖) ^ 4 := by
        rw [Finset.sum_const, card_erase_balancedTree4, nsmul_eq_mul]; norm_num

/-- **Explicit negation of literal Proposition A.3 (`main.tex:1023–1039`)**: for any `t > 0`, no
Banach–Malcev algebra `(𝔤, ‖·‖)` with `‖⁅u, v⁆‖ ≤ ‖u‖ * ‖v‖` admits `x, y : 𝔤` with `‖x‖ = t`,
`‖y‖ = t` attaining `∑ T ∈ treesOfNumNodesEq k, ‖evalTreeBracket x y T (w_T T)‖ = C_k * t ^ (k + 1)`
for all `k`. -/
theorem not_exists_malcev_catalan_attained.{u} {t : ℝ} (ht : 0 < t) :
    ¬ ∃ (𝔤 : Type u) (_ : NormedMalcevRing 𝔤) (_ : NormedMalcevAlgebra ℝ 𝔤)
        (_ : CompleteSpace 𝔤) (x y : 𝔤)
        (w_T : (T : BinaryTree Unit) → Fin T.numLeaves → Bool),
        (∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ ‖u‖ * ‖v‖) ∧ ‖x‖ = t ∧ ‖y‖ = t ∧
        ∀ k : ℕ, (∑ T ∈ BinaryTree.treesOfNumNodesEq k,
            ‖evalTreeBracket x y T (w_T T)‖) = (catalan k : ℝ) * t ^ (k + 1) := by
  rintro ⟨𝔤, _, _, _, x, y, w_T, hB, hx, hy, hall⟩
  obtain ⟨hle, hlt⟩ := sum_norm_evalTreeBracket_lt_catalan_three hB hx hy ht w_T
  have h3 := hall 3
  change _ = (catalan 3 : ℝ) * t ^ 4 at h3
  linarith

/-- **Standing-hypothesis non-vacuity witness for Proposition A.3 (`main.tex:1023–1039`)**: for
every `t > 0`, there exist an infinite-dimensional complete special real Banach–Malcev algebra
`(𝔤, ‖·‖)` (realized by `semidirectShiftNormedMalcevRing` with `α = 2`) and non-commuting elements
`x, y : 𝔤` satisfying `∀ u v, ‖⁅u, v⁆‖ ≤ ‖u‖ * ‖v‖`, `‖x‖ = t`, `‖y‖ = t`, and
`‖⁅x, y⁆‖ = t ^ 2`. -/
theorem exists_special_banachMalcev_unit_bracketConst_pair {t : ℝ} (ht : 0 < t) :
    ∃ (𝔤 : Type) (_ : NormedMalcevRing 𝔤) (_ : NormedMalcevAlgebra ℝ 𝔤)
      (_ : CompleteSpace 𝔤) (x y : 𝔤),
      IsSpecialMalcev ℝ 𝔤 ∧ (∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ ‖u‖ * ‖v‖) ∧
        ‖x‖ = t ∧ ‖y‖ = t ∧ ‖⁅x, y⁆‖ = t ^ 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  let 𝔤 := ShiftSpace (expWeight 2) (expWeight_pos h2)
  let _ : NormedMalcevRing 𝔤 := semidirectShiftNormedMalcevRing h2
  let _ : NormedMalcevAlgebra ℝ 𝔤 := semidirectShiftNormedMalcevAlgebra h2
  let x := t • shiftGen (expWeight 2) (expWeight_pos h2) 0
  let y := (t / 2) • shiftGen (expWeight 2) (expWeight_pos h2) 1
  have hB : BddAbove (Set.range fun p : ℕ × ℕ ↦
      localBracketRatio (expWeight 2) (stdStencil semidirectEps) p.1 p.2) :=
    (shiftBracketConst_le_of_forall (M := 1) fun m n ↦ by
      rw [localBracketRatio_expWeight_stdStencil h2]; exact abs_semidirectEps_le_one m n).1
  have hB1 : shiftBracketConst (expWeight 2) (stdStencil semidirectEps) = 1 :=
    shiftBracketConst_expWeight_semidirectEps h2
  have hbr : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ ‖u‖ * ‖v‖ := fun u v ↦ by
    change ‖shiftBracket (expWeight 2) (expWeight_pos h2) (stdStencil semidirectEps)
      (summable_stdStencil (expWeight 2) semidirectEps) hB u v‖ ≤ ‖u‖ * ‖v‖
    have hle := norm_shiftBracket_le (expWeight 2) (expWeight_pos h2)
      (stdStencil semidirectEps) (summable_stdStencil (expWeight 2) semidirectEps) hB u v
    simpa [hB1] using hle
  have hx : ‖x‖ = t := by
    change ‖t • shiftGen (expWeight 2) (expWeight_pos h2) 0‖ = t
    rw [norm_smul, norm_shiftGen, expWeight_apply, pow_zero, Real.norm_eq_abs,
      abs_of_pos ht, mul_one]
  have hy : ‖y‖ = t := by
    change ‖(t / 2) • shiftGen (expWeight 2) (expWeight_pos h2) 1‖ = t
    rw [norm_smul, norm_shiftGen, expWeight_apply, pow_one, Real.norm_eq_abs,
      abs_of_pos (half_pos ht)]
    ring
  have hsmul : ∀ (r : ℝ) (a : ShiftSpace (expWeight 2) (expWeight_pos h2)) (k : ℕ),
      (r • a) k = r * a k := fun _ _ _ ↦ rfl
  have hxy : ‖⁅x, y⁆‖ = t ^ 2 := by
    have heq : ⁅x, y⁆ = (t ^ 2 / 2) • shiftGen (expWeight 2) (expWeight_pos h2) 1 := by
      ext k
      have hlie := shiftBracket_semidirectEps_apply (expWeight_pos h2) hB x y k
      change (⁅x, y⁆ : 𝔤) k = ((t ^ 2 / 2) • shiftGen (expWeight 2) (expWeight_pos h2) 1) k
      rw [show (⁅x, y⁆ : 𝔤) k = _ from hlie, hsmul]
      change (if k = 0 then 0 else x 0 * y k - y 0 * x k) =
        (t ^ 2 / 2) * shiftGen (expWeight 2) (expWeight_pos h2) 1 k
      simp only [x, y, hsmul]
      by_cases hk0 : k = 0
      · subst hk0; simp [shiftGen_apply]
      · by_cases hk1 : k = 1
        · subst hk1; simp [shiftGen_apply]; ring
        · simp [shiftGen_apply, hk0, hk1]
    rw [heq, norm_smul, norm_shiftGen, expWeight_apply, pow_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    ring
  exact ⟨𝔤, inferInstance, inferInstance, inferInstance, x, y,
    isSpecialMalcev_semidirectShift h2, hbr, hx, hy, hxy⟩

/-- Sign-shift stencil `ε_{m,n} S^{m+n}` from Proposition A.6:
`+1` for `m < n`, `-1` for `n < m`, and `0` otherwise. -/
@[nolint defsWithUnderscore]
def signStencil (m n k : ℕ) : ℝ :=
  if k = m + n then (if m < n then 1 else if n < m then -1 else 0) else 0

/-- Definitional unfolding of `signStencil`. -/
theorem signStencil_def :
    signStencil = fun m n k : ℕ ↦
      if k = m + n then (if m < n then 1 else if n < m then -1 else 0) else 0 := by rfl

/-- Coordinate evaluation of `signStencil`. -/
@[simp, grind =]
theorem signStencil_apply (m n k : ℕ) :
    signStencil m n k =
      if k = m + n then (if m < n then 1 else if n < m then -1 else 0) else 0 := by rfl

/-- Skew-symmetry `signStencil m n k = -signStencil n m k`. -/
theorem signStencil_skew (m n k : ℕ) : signStencil m n k = -signStencil n m k := by
  rw [signStencil_apply, signStencil_apply]; split_ifs <;> norm_num <;> omega

/-- Summability of `k ↦ |signStencil m n k| * α ^ k`. -/
theorem summable_signStencil_mul_pow (α : ℝ) (m n : ℕ) :
    Summable fun k : ℕ ↦ |signStencil m n k| * α ^ k :=
  summable_of_ne_finset_zero (s := {m + n}) fun k hk ↦ by
    simp [signStencil_apply, Finset.notMem_singleton.mp hk]

/-- Local bracket ratio of `signStencil` under exponential weights `w_k = α ^ k` (`0 < α`). -/
theorem localBracketRatio_signStencil {α : ℝ} (hα : 0 < α) (m n : ℕ) :
    localBracketRatio (fun k ↦ α ^ k) signStencil m n = if m = n then 0 else 1 := by
  rw [localBracketRatio_apply, tsum_eq_sum (s := {m + n}) (fun k hk ↦ by
    simp [signStencil_apply, Finset.notMem_singleton.mp hk]), Finset.sum_singleton]
  have hden : α ^ (m + n) ≠ 0 := (pow_pos hα (m + n)).ne'
  rw [← pow_add]
  by_cases hmn : m = n
  · subst hmn; simp [signStencil_apply]
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · simp [hmn, signStencil_apply, hlt, hden]
    · simp [hmn, signStencil_apply, not_lt.mpr hgt.le, hgt, hden]

/-- Boundedness above of `localBracketRatio` for `signStencil` with exponential weights. -/
theorem bddAbove_localBracketRatio_signStencil {α : ℝ} (hα : 0 < α) :
    BddAbove (Set.range fun p : ℕ × ℕ ↦
      localBracketRatio (fun k ↦ α ^ k) signStencil p.1 p.2) :=
  (shiftBracketConst_le_of_forall (M := 1) fun m n ↦ by
    rw [localBracketRatio_signStencil hα]; split_ifs <;> norm_num).1

/-- Exact bracket continuity constant `shiftBracketConst (fun k ↦ α ^ k) signStencil = 1`. -/
theorem shiftBracketConst_signStencil {α : ℝ} (hα : 0 < α) :
    shiftBracketConst (fun k ↦ α ^ k) signStencil = 1 := by
  refine le_antisymm ((shiftBracketConst_le_of_forall fun m n ↦ by
      rw [localBracketRatio_signStencil hα]; split_ifs <;> norm_num).2) ?_
  rw [shiftBracketConst_def]
  have h01 : localBracketRatio (fun k ↦ α ^ k) signStencil 0 1 = 1 := by
    rw [localBracketRatio_signStencil hα]; simp
  exact h01 ▸ le_ciSup (bddAbove_localBracketRatio_signStencil hα) (0, 1)

private lemma shiftBracket_signStencil_shiftGen {α : ℝ} (hα : 0 < α) (hw : ∀ n : ℕ, 0 < α ^ n)
    (m n : ℕ) :
    shiftBracket (fun k ↦ α ^ k) hw signStencil (summable_signStencil_mul_pow α)
        (bddAbove_localBracketRatio_signStencil hα)
        (shiftGen (fun k ↦ α ^ k) hw m) (shiftGen (fun k ↦ α ^ k) hw n) =
      if m < n then shiftGen (fun k ↦ α ^ k) hw (m + n)
      else if n < m then -shiftGen (fun k ↦ α ^ k) hw (m + n) else 0 := by
  ext k
  rw [shiftBracket_shiftGen_apply, signStencil_apply]
  split_ifs <;>
    simp_all [shiftGen_apply, SequenceSpace.WeightedLp.neg_apply,
      SequenceSpace.WeightedLp.zero_apply]

/-- **Sign-shift Malcev failure**: on `ShiftSpace (fun k ↦ α ^ k) hw` (`0 < α`), `signStencil`
violates the Malcev identity on `(S^1, S^2, S^4)` (`+S^8 ≠ -S^8`). -/
theorem signStencil_not_malcev {α : ℝ} (hα : 0 < α) (hw : ∀ n : ℕ, 0 < α ^ n) :
    let br := shiftBracket (fun k ↦ α ^ k) hw signStencil (summable_signStencil_mul_pow α)
      (bddAbove_localBracketRatio_signStencil hα)
    let J := shiftMalcevJacobian (fun k ↦ α ^ k) hw signStencil (summable_signStencil_mul_pow α)
      (bddAbove_localBracketRatio_signStencil hα)
    let S := shiftGen (fun k ↦ α ^ k) hw
    J (S 1) (S 2) (br (S 1) (S 4)) ≠ br (J (S 1) (S 2) (S 4)) (S 1) := by
  intro br J S heq
  have hgen : ∀ m n : ℕ, br (S m) (S n) =
      if m < n then S (m + n) else if n < m then -S (m + n) else 0 :=
    shiftBracket_signStencil_shiftGen hα hw
  have hlt : ∀ {m n : ℕ}, m < n → br (S m) (S n) = S (m + n) := fun h ↦ by
    rw [hgen, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
  have hgt : ∀ {m n : ℕ}, n < m → br (S m) (S n) = -S (m + n) := fun h ↦ by
    rw [hgen, ite_eq_right_iff.mpr fun hm ↦ False.elim ((not_lt.mpr h.le) hm),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
  have hnegL : ∀ u v : ShiftSpace (fun k ↦ α ^ k) hw, br (-u) v = -br u v := fun u v ↦ by
    simpa only [neg_one_smul] using shiftBracket_smul_left (fun k ↦ α ^ k) hw signStencil
      (summable_signStencil_mul_pow α) (bddAbove_localBracketRatio_signStencil hα) (-1 : ℝ) u v
  dsimp only [J] at heq
  rw [shiftMalcevJacobian_apply, shiftMalcevJacobian_apply] at heq
  change br (br (S 1) (S 2)) (br (S 1) (S 4)) + br (br (S 2) (br (S 1) (S 4))) (S 1) +
      br (br (br (S 1) (S 4)) (S 1)) (S 2) =
      br (br (br (S 1) (S 2)) (S 4) + br (br (S 2) (S 4)) (S 1) +
        br (br (S 4) (S 1)) (S 2)) (S 1) at heq
  rw [hlt (by decide : 1 < 2), hlt (by decide : 1 < 4), hlt (by decide : 3 < 5),
    hlt (by decide : 2 < 5), hgt (by decide : 1 < 7), hgt (by decide : 1 < 5), hnegL,
    hgt (by decide : 2 < 6), neg_neg, add_neg_cancel, zero_add,
    hlt (by decide : 3 < 4), hlt (by decide : 2 < 4), hgt (by decide : 1 < 6),
    hgt (by decide : 1 < 4), hnegL, hgt (by decide : 2 < 5), neg_neg,
    add_neg_cancel, zero_add, hgt (by decide : 1 < 7)] at heq
  have hk := congrArg (fun u : ShiftSpace (fun k ↦ α ^ k) hw ↦ u 8) heq
  simp only [S, shiftGen_apply, SequenceSpace.WeightedLp.neg_apply, ↓reduceIte] at hk
  linarith

/-- **Sign reversal in Proposition A.6 (`main.tex:1163–1167`)**: for `M ≥ 2`, `x = a • S^1`, and
`y = b • S^M`, the left-comb 3-leaf tree `[[x, y], x]` under `signStencil` equals
`-(a ^ 2 * b) • S^(M + 2)` because the left root input has degree `M + 1 > 1`. -/
theorem evalTreeOp_signStencil_leftComb3_neg {α : ℝ} (hα : 0 < α) (hw : ∀ n : ℕ, 0 < α ^ n)
    {M : ℕ} (hM : 2 ≤ M) (a b : ℝ) :
    let br := shiftBracket (fun k ↦ α ^ k) hw signStencil (summable_signStencil_mul_pow α)
      (bddAbove_localBracketRatio_signStencil hα)
    let S := shiftGen (fun k ↦ α ^ k) hw
    let t3 : BinaryTree Unit := .node () (.node () .nil .nil) .nil
    let w3 : Fin t3.numLeaves → Bool := fun i ↦ ![false, true, false] ⟨i.1, i.2⟩
    evalTreeOp br (a • S 1) (b • S M) t3 w3 = -(a ^ 2 * b) • S (M + 2) ∧
      (0 < a → 0 < b → evalTreeOp br (a • S 1) (b • S M) t3 w3 (M + 2) < 0) := by
  intro br S t3 w3
  have htree :
      evalTreeOp br (a • S 1) (b • S M) t3 w3 = br (br (a • S 1) (b • S M)) (a • S 1) := by
    simp only [t3, w3, evalTreeOp_node, evalTreeOp_nil]
    simp_rw [leftLabeling_def, rightLabeling_def, nilLeafIdx_def]; rfl
  have h1M : br (S 1) (S M) = S (1 + M) := by
    dsimp only [br, S]; rw [shiftBracket_signStencil_shiftGen hα hw]; simp [show 1 < M by omega]
  have hM1 : br (S (1 + M)) (S 1) = -S (M + 2) := by
    dsimp only [br, S]; rw [shiftBracket_signStencil_shiftGen hα hw]
    rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ by omega,
      show 1 + M + 1 = M + 2 by omega]
  have hL : ∀ (r : ℝ) u v, br (r • u) v = r • br u v :=
    shiftBracket_smul_left (fun k ↦ α ^ k) hw signStencil
      (summable_signStencil_mul_pow α) (bddAbove_localBracketRatio_signStencil hα)
  have hR : ∀ (r : ℝ) u v, br u (r • v) = r • br u v :=
    shiftBracket_smul_right (fun k ↦ α ^ k) hw signStencil
      (summable_signStencil_mul_pow α) (bddAbove_localBracketRatio_signStencil hα)
  have heval : evalTreeOp br (a • S 1) (b • S M) t3 w3 = -(a ^ 2 * b) • S (M + 2) := by
    rw [htree, hL, hR, hL, hR, hL, h1M, hM1, smul_neg, smul_neg, smul_neg]; module
  refine ⟨heval, fun ha hb ↦ ?_⟩
  rw [heval, SequenceSpace.WeightedLp.smul_apply, smul_eq_mul, shiftGen_apply]
  simp only [↓reduceIte, mul_one]; nlinarith [sq_pos_of_pos ha]

end AnticommutativeCounterexamples

/-! ### 2. Exact cardinality and vanishing Catalan density of Definition A.9 good trees -/

section GoodTrees

private lemma eq_nilLeafIdx (i : Fin (BinaryTree.nil (α := Unit)).numLeaves) :
    i = nilLeafIdx := by
  ext; have hi : i.1 < 1 := i.2; rw [nilLeafIdx_val]; omega

/-- Predicate that a leaf labeling `w : Fin n → Bool` has only `x`-leaves (`false`). -/
@[nolint defsWithUnderscore]
def isPureX {n : ℕ} (w : Fin n → Bool) : Prop := ∀ i : Fin n, w i = false

/-- Definitional unfolding of `isPureX`. -/
theorem isPureX_def {n : ℕ} :
    isPureX (n := n) = fun w : Fin n → Bool ↦ ∀ i : Fin n, w i = false := by rfl

/-- Characterization of `isPureX w`. -/
@[simp, grind =]
theorem isPureX_iff {n : ℕ} {w : Fin n → Bool} : isPureX w ↔ ∀ i : Fin n, w i = false := by rfl

/-- Predicate that a leaf labeling `w : Fin n → Bool` contains at least one `y`-leaf (`true`). -/
@[nolint defsWithUnderscore]
def hasY {n : ℕ} (w : Fin n → Bool) : Prop := ∃ i : Fin n, w i = true

/-- Definitional unfolding of `hasY`. -/
theorem hasY_def {n : ℕ} :
    hasY (n := n) = fun w : Fin n → Bool ↦ ∃ i : Fin n, w i = true := by rfl

/-- Characterization of `hasY w`. -/
@[simp, grind =]
theorem hasY_iff {n : ℕ} {w : Fin n → Bool} : hasY w ↔ ∃ i : Fin n, w i = true := by rfl

/-- Complementarity between `isPureX` and `hasY`: `¬ isPureX w ↔ hasY w`. -/
theorem not_isPureX_iff_hasY {n : ℕ} {w : Fin n → Bool} : ¬ isPureX w ↔ hasY w := by
  rw [isPureX_iff, hasY_iff]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ hp ↦ Bool.false_ne_true (hp i ▸ hi)⟩
  by_contra hno
  exact h fun i ↦ by
    cases hwi : w i with
    | false => rfl
    | true => exact False.elim (hno ⟨i, hwi⟩)

/-- **Definition A.9 (`main.tex:1203–1207`)**: a labeled full binary tree `(t, w)` is *good* if at
every internal node, one child-subtree has only `x`-leaves while the other contains at least one
`y`-leaf. -/
@[nolint defsWithUnderscore]
def isGoodTree : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → Prop
  | .nil, _ => True
  | .node () l r, w =>
      ((isPureX (leftLabeling w) ∧ hasY (rightLabeling w)) ∨
        (hasY (leftLabeling w) ∧ isPureX (rightLabeling w))) ∧
        isGoodTree l (leftLabeling w) ∧ isGoodTree r (rightLabeling w)

/-- Every single-leaf tree `.nil` is vacuously good. -/
@[simp, grind =]
theorem isGoodTree_nil (w : Fin (BinaryTree.nil (α := Unit)).numLeaves → Bool) :
    isGoodTree .nil w ↔ True := by rfl

/-- Recursive characterization of `isGoodTree` on `.node () l r`. -/
@[simp, grind =]
theorem isGoodTree_node (l r : BinaryTree Unit)
    (w : Fin (BinaryTree.node () l r).numLeaves → Bool) :
    isGoodTree (.node () l r) w ↔
      ((isPureX (leftLabeling w) ∧ hasY (rightLabeling w)) ∨
        (hasY (leftLabeling w) ∧ isPureX (rightLabeling w))) ∧
        isGoodTree l (leftLabeling w) ∧ isGoodTree r (rightLabeling w) := by rfl

/-- Boolean decision procedure for `isGoodTree`. -/
@[nolint defsWithUnderscore]
def decideGoodTree : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → Bool
  | .nil, _ => true
  | .node () l r, w =>
      ((((List.finRange l.numLeaves).all fun i ↦ !(leftLabeling w i)) &&
          ((List.finRange r.numLeaves).any fun j ↦ rightLabeling w j)) ||
        (((List.finRange l.numLeaves).any fun i ↦ leftLabeling w i) &&
          ((List.finRange r.numLeaves).all fun j ↦ !(rightLabeling w j)))) &&
        decideGoodTree l (leftLabeling w) && decideGoodTree r (rightLabeling w)

/-- Equivalence `decideGoodTree t w = true ↔ isGoodTree t w`. -/
theorem decideGoodTree_eq_true_iff (t : BinaryTree Unit) (w : Fin t.numLeaves → Bool) :
    decideGoodTree t w = true ↔ isGoodTree t w := by
  induction t with
  | nil => simp [decideGoodTree]
  | node u l r ihl ihr =>
    cases u
    simp only [decideGoodTree, isGoodTree_node, Bool.and_eq_true, Bool.or_eq_true,
      List.all_eq_true, List.any_eq_true, List.mem_finRange, true_and, true_implies,
      Bool.not_eq_true', isPureX_iff, hasY_iff, ihl (leftLabeling w), ihr (rightLabeling w),
      and_assoc]

/-- **Caterpillar forcing lemma**: any good tree `(t, w)` whose labeling `w` is pure-`x` must be a
single leaf `t = .nil`. -/
theorem eq_nil_of_isGoodTree_of_isPureX {t : BinaryTree Unit} {w : Fin t.numLeaves → Bool}
    (hgood : isGoodTree t w) (hpure : isPureX w) : t = .nil := by
  cases t with
  | nil => rfl
  | node u l r =>
    cases u
    rw [isGoodTree_node] at hgood
    have hpL : isPureX (leftLabeling w) := fun i ↦ (leftLabeling_apply w i).trans (hpure _)
    have hpR : isPureX (rightLabeling w) := fun j ↦ (rightLabeling_apply w j).trans (hpure _)
    rcases hgood.1 with ⟨_, hyR⟩ | ⟨hyL, _⟩
    · exact False.elim ((not_isPureX_iff_hasY.mpr hyR) hpR)
    · exact False.elim ((not_isPureX_iff_hasY.mpr hyL) hpL)

/-- Every non-leaf good tree `(t, w)` (`t ≠ .nil`) contains at least one `y`-leaf. -/
theorem hasY_of_isGoodTree_of_ne_nil {t : BinaryTree Unit} {w : Fin t.numLeaves → Bool}
    (hgood : isGoodTree t w) (hne : t ≠ .nil) : hasY w :=
  not_isPureX_iff_hasY.mp fun hpure ↦ hne (eq_nil_of_isGoodTree_of_isPureX hgood hpure)

/-- Finite set of good labeled binary trees `⟨t, w⟩` with `k` internal nodes (`k + 1` leaves). -/
@[nolint defsWithUnderscore]
def goodLabeledTrees (k : ℕ) :
    Finset ((t : BinaryTree Unit) × (Fin t.numLeaves → Bool)) :=
  ((BinaryTree.treesOfNumNodesEq k).sigma
    fun t ↦ (Finset.univ : Finset (Fin t.numLeaves → Bool))).filter
    fun p ↦ decideGoodTree p.1 p.2 = true

/-- Membership characterization for `goodLabeledTrees k`. -/
@[simp, grind =]
theorem mem_goodLabeledTrees {k : ℕ}
    {p : (t : BinaryTree Unit) × (Fin t.numLeaves → Bool)} :
    p ∈ goodLabeledTrees k ↔
      p.1 ∈ BinaryTree.treesOfNumNodesEq k ∧ isGoodTree p.1 p.2 := by
  simp [goodLabeledTrees, decideGoodTree_eq_true_iff]

/-- Finite set of good unlabeled tree shapes `t ∈ BinaryTree.treesOfNumNodesEq k` admitting at
least one good leaf labeling `w`. -/
@[nolint defsWithUnderscore]
def goodTreeShapes (k : ℕ) : Finset (BinaryTree Unit) :=
  (goodLabeledTrees k).image Sigma.fst

/-- Membership characterization for `goodTreeShapes k`. -/
@[simp, grind =]
theorem mem_goodTreeShapes {k : ℕ} {t : BinaryTree Unit} :
    t ∈ goodTreeShapes k ↔
      t ∈ BinaryTree.treesOfNumNodesEq k ∧ ∃ w, isGoodTree t w := by
  simp only [goodTreeShapes, Finset.mem_image, mem_goodLabeledTrees, Sigma.exists]
  exact ⟨fun ⟨t', w, ⟨ht', hg⟩, heq⟩ ↦ heq ▸ ⟨ht', w, hg⟩,
    fun ⟨ht, w, hg⟩ ↦ ⟨t, w, ⟨ht, hg⟩, rfl⟩⟩

private def joinLabeling {l r : BinaryTree Unit}
    (wl : Fin l.numLeaves → Bool) (wr : Fin r.numLeaves → Bool) :
    Fin (BinaryTree.node () l r).numLeaves → Bool := Fin.addCases wl wr

private lemma leftLabeling_joinLabeling {l r : BinaryTree Unit}
    (wl : Fin l.numLeaves → Bool) (wr : Fin r.numLeaves → Bool) :
    leftLabeling (joinLabeling wl wr) = wl :=
  funext fun i ↦ (leftLabeling_apply _ i).trans (Fin.addCases_left i)

private lemma rightLabeling_joinLabeling {l r : BinaryTree Unit}
    (wl : Fin l.numLeaves → Bool) (wr : Fin r.numLeaves → Bool) :
    rightLabeling (joinLabeling wl wr) = wr :=
  funext fun j ↦ (rightLabeling_apply _ j).trans (Fin.addCases_right j)

private lemma joinLabeling_left_right {l r : BinaryTree Unit}
    (w : Fin (BinaryTree.node () l r).numLeaves → Bool) :
    joinLabeling (leftLabeling w) (rightLabeling w) = w := by
  ext idx
  refine Fin.addCases (motive := fun idx ↦
      joinLabeling (leftLabeling w) (rightLabeling w) idx = w idx)
    (fun i ↦ ?_) (fun j ↦ ?_) idx
  · dsimp only [joinLabeling]; rw [Fin.addCases_left, leftLabeling_apply]
  · dsimp only [joinLabeling]; rw [Fin.addCases_right, rightLabeling_apply]

private def prependGoodLeaf (p : (t : BinaryTree Unit) × (Fin t.numLeaves → Bool)) :
    (t : BinaryTree Unit) × (Fin t.numLeaves → Bool) :=
  ⟨.node () .nil p.1, joinLabeling (fun _ ↦ false) p.2⟩

private def appendGoodLeaf (p : (t : BinaryTree Unit) × (Fin t.numLeaves → Bool)) :
    (t : BinaryTree Unit) × (Fin t.numLeaves → Bool) :=
  ⟨.node () p.1 .nil, joinLabeling p.2 (fun _ ↦ false)⟩

private lemma injective_prependGoodLeaf : Function.Injective prependGoodLeaf := by
  rintro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ h
  have ht : t₁ = t₂ := by have h1 := congrArg Sigma.fst h; injection h1
  subst ht
  have hw := congrArg rightLabeling (eq_of_heq (Sigma.mk.inj h).2)
  rw [rightLabeling_joinLabeling, rightLabeling_joinLabeling] at hw
  exact Sigma.ext rfl (heq_of_eq hw)

private lemma injective_appendGoodLeaf : Function.Injective appendGoodLeaf := by
  rintro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ h
  have ht : t₁ = t₂ := by have h1 := congrArg Sigma.fst h; injection h1
  subst ht
  have hw := congrArg leftLabeling (eq_of_heq (Sigma.mk.inj h).2)
  rw [leftLabeling_joinLabeling, leftLabeling_joinLabeling] at hw
  exact Sigma.ext rfl (heq_of_eq hw)

private lemma treesOfNumNodesEq_one :
    BinaryTree.treesOfNumNodesEq 1 = {.node () .nil .nil} := by
  ext t; rw [BinaryTree.mem_treesOfNumNodesEq, Finset.mem_singleton]
  cases t with
  | nil => simp [BinaryTree.numNodes]
  | node u l r => cases u; cases l <;> cases r <;> simp [BinaryTree.numNodes]

private lemma goodLabeledTrees_succ {k : ℕ} (hk : 1 ≤ k) :
    goodLabeledTrees (k + 1) =
      (goodLabeledTrees k).image prependGoodLeaf ∪
        (goodLabeledTrees k).image appendGoodLeaf := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, mem_goodLabeledTrees]
  constructor
  · rintro ⟨hx_mem, hx_good⟩
    rw [BinaryTree.mem_treesOfNumNodesEq] at hx_mem
    rcases x with ⟨t, w⟩
    cases t with
    | nil => simp [BinaryTree.numNodes] at hx_mem
    | node u l r =>
      cases u; simp only [BinaryTree.numNodes] at hx_mem; rw [isGoodTree_node] at hx_good
      rcases hx_good with ⟨⟨hpL, _⟩ | ⟨_, hpR⟩, hgoodL, hgoodR⟩
      · have hLnil := eq_nil_of_isGoodTree_of_isPureX hgoodL hpL; subst hLnil
        have hw : joinLabeling (fun _ ↦ false) (rightLabeling w) = w := by
          rw [show (fun _ ↦ false) = leftLabeling w from (funext fun i ↦ hpL i).symm,
            joinLabeling_left_right]
        exact Or.inl ⟨⟨r, rightLabeling w⟩,
          ⟨BinaryTree.mem_treesOfNumNodesEq.mpr (by simp [BinaryTree.numNodes] at hx_mem; omega),
            hgoodR⟩, Sigma.ext rfl (heq_of_eq hw)⟩
      · have hRnil := eq_nil_of_isGoodTree_of_isPureX hgoodR hpR; subst hRnil
        have hw : joinLabeling (leftLabeling w) (fun _ ↦ false) = w := by
          rw [show (fun _ ↦ false) = rightLabeling w from (funext fun i ↦ hpR i).symm,
            joinLabeling_left_right]
        exact Or.inr ⟨⟨l, leftLabeling w⟩,
          ⟨BinaryTree.mem_treesOfNumNodesEq.mpr (by simp [BinaryTree.numNodes] at hx_mem; omega),
            hgoodL⟩, Sigma.ext rfl (heq_of_eq hw)⟩
  · rintro (⟨⟨r, wr⟩, ⟨hr_mem, hr_good⟩, rfl⟩ | ⟨⟨l, wl⟩, ⟨hl_mem, hl_good⟩, rfl⟩)
    · rw [BinaryTree.mem_treesOfNumNodesEq] at hr_mem ⊢
      have hr_ne : r ≠ .nil := by rintro rfl; simp [BinaryTree.numNodes] at hr_mem; omega
      refine ⟨by simp [prependGoodLeaf, BinaryTree.numNodes, hr_mem], ?_⟩
      simp only [prependGoodLeaf, isGoodTree_node, leftLabeling_joinLabeling,
        rightLabeling_joinLabeling]
      exact ⟨Or.inl ⟨fun _ ↦ rfl, hasY_of_isGoodTree_of_ne_nil hr_good hr_ne⟩, trivial, hr_good⟩
    · rw [BinaryTree.mem_treesOfNumNodesEq] at hl_mem ⊢
      have hl_ne : l ≠ .nil := by rintro rfl; simp [BinaryTree.numNodes] at hl_mem; omega
      refine ⟨by simp [appendGoodLeaf, BinaryTree.numNodes, hl_mem], ?_⟩
      simp only [appendGoodLeaf, isGoodTree_node, leftLabeling_joinLabeling,
        rightLabeling_joinLabeling]
      exact ⟨Or.inr ⟨hasY_of_isGoodTree_of_ne_nil hl_good hl_ne, fun _ ↦ rfl⟩, hl_good, trivial⟩

/-- **Exact good labeled tree count**: for every `k ≥ 1` (`n = k + 1 ≥ 2` leaves),
`#(goodLabeledTrees k) = 2 ^ k` (`= 2 ^ (n - 1)`). -/
theorem card_goodLabeledTrees {k : ℕ} (hk : 1 ≤ k) :
    (goodLabeledTrees k).card = 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction m with
  | zero =>
    simp only [Nat.add_zero, pow_one]
    let wFT : Fin (BinaryTree.node () .nil .nil).numLeaves → Bool :=
      joinLabeling (l := .nil) (r := .nil) (fun _ ↦ false) (fun _ ↦ true)
    let wTF : Fin (BinaryTree.node () .nil .nil).numLeaves → Bool :=
      joinLabeling (l := .nil) (r := .nil) (fun _ ↦ true) (fun _ ↦ false)
    have hpair : goodLabeledTrees 1 =
        {⟨.node () .nil .nil, wFT⟩, ⟨.node () .nil .nil, wTF⟩} := by
      ext p
      rw [mem_goodLabeledTrees, treesOfNumNodesEq_one, Finset.mem_singleton, Finset.mem_insert,
        Finset.mem_singleton]
      have hconst : ∀ f : Fin (BinaryTree.nil (α := Unit)).numLeaves → Bool,
          f = fun _ ↦ f nilLeafIdx := fun f ↦ funext fun i ↦ congrArg f (eq_nilLeafIdx i)
      constructor
      · rcases p with ⟨t, w⟩; rintro ⟨rfl, hgood⟩; rw [isGoodTree_node] at hgood
        rcases hgood.1 with ⟨hpL, ⟨j, hj⟩⟩ | ⟨⟨i, hi⟩, hpR⟩
        · exact Or.inl <| Sigma.ext rfl (heq_of_eq <| by
            rw [← joinLabeling_left_right w, funext hpL, hconst (rightLabeling w),
              ← eq_nilLeafIdx j, hj])
        · exact Or.inr <| Sigma.ext rfl (heq_of_eq <| by
            rw [← joinLabeling_left_right w, hconst (leftLabeling w), ← eq_nilLeafIdx i, hi,
              funext hpR])
      · rintro (rfl | rfl)
        · refine ⟨rfl, ?_⟩
          rw [isGoodTree_node]; dsimp only [wFT]
          rw [leftLabeling_joinLabeling, rightLabeling_joinLabeling]
          exact ⟨Or.inl ⟨fun _ ↦ rfl, ⟨nilLeafIdx, rfl⟩⟩, trivial, trivial⟩
        · refine ⟨rfl, ?_⟩
          rw [isGoodTree_node]; dsimp only [wTF]
          rw [leftLabeling_joinLabeling, rightLabeling_joinLabeling]
          exact ⟨Or.inr ⟨⟨nilLeafIdx, rfl⟩, fun _ ↦ rfl⟩, trivial, trivial⟩
    have hne : (⟨.node () .nil .nil, wFT⟩ : (t : BinaryTree Unit) × (Fin t.numLeaves → Bool)) ≠
        ⟨.node () .nil .nil, wTF⟩ := fun h ↦ by
      have hL := congrArg (fun f ↦ leftLabeling f nilLeafIdx) (eq_of_heq (Sigma.mk.inj h).2)
      simp only [wFT, wTF, leftLabeling_joinLabeling] at hL; exact Bool.false_ne_true hL
    rw [hpair, Finset.card_pair hne]
  | succ m ihm =>
    have hk_pos : 1 ≤ 1 + m := Nat.le_add_right 1 m
    have hdisj : Disjoint ((goodLabeledTrees (1 + m)).image prependGoodLeaf)
        ((goodLabeledTrees (1 + m)).image appendGoodLeaf) := by
      rw [Finset.disjoint_left]; intro x hxL hxR
      rcases Finset.mem_image.mp hxL with ⟨⟨r, wr⟩, hmem, rfl⟩
      rcases Finset.mem_image.mp hxR with ⟨⟨l, wl⟩, _, heq⟩
      have hfst := congrArg Sigma.fst heq
      dsimp only [prependGoodLeaf, appendGoodLeaf] at hfst
      have hr_nil : r = .nil := by injection hfst with _ _ h2; exact h2.symm
      subst hr_nil
      have hr_mem := (mem_goodLabeledTrees.mp hmem).1
      rw [BinaryTree.mem_treesOfNumNodesEq] at hr_mem; simp [BinaryTree.numNodes] at hr_mem; omega
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, goodLabeledTrees_succ hk_pos,
      Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ injective_prependGoodLeaf,
      Finset.card_image_of_injective _ injective_appendGoodLeaf, ihm, pow_succ]
    ring

/-- **Exact good tree shape count**: for every `k ≥ 1` (`n = k + 1 ≥ 2` leaves),
`#(goodTreeShapes k) = 2 ^ (k - 1)` (`= 2 ^ (n - 2)`). -/
theorem card_goodTreeShapes {k : ℕ} (hk : 1 ≤ k) :
    (goodTreeShapes k).card = 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction m with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_self, pow_zero]
    have hsingle : goodTreeShapes 1 = {.node () .nil .nil} := by
      ext t; rw [mem_goodTreeShapes, treesOfNumNodesEq_one, Finset.mem_singleton]
      refine ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, ?_⟩⟩; subst ht
      refine ⟨joinLabeling (l := .nil) (r := .nil) (fun _ ↦ false) (fun _ ↦ true), ?_⟩
      rw [isGoodTree_node, leftLabeling_joinLabeling, rightLabeling_joinLabeling]
      exact ⟨Or.inl ⟨fun _ ↦ rfl, ⟨nilLeafIdx, rfl⟩⟩, trivial, trivial⟩
    rw [hsingle, Finset.card_singleton]
  | succ m ihm =>
    have hk_pos : 1 ≤ 1 + m := Nat.le_add_right 1 m
    let fL : BinaryTree Unit → BinaryTree Unit := fun r ↦ .node () .nil r
    let fR : BinaryTree Unit → BinaryTree Unit := fun l ↦ .node () l .nil
    have hdecomp : goodTreeShapes ((1 + m) + 1) =
        (goodTreeShapes (1 + m)).image fL ∪ (goodTreeShapes (1 + m)).image fR := by
      simp only [goodTreeShapes, goodLabeledTrees_succ hk_pos, Finset.image_union,
        Finset.image_image]; rfl
    have hdisj : Disjoint ((goodTreeShapes (1 + m)).image fL)
        ((goodTreeShapes (1 + m)).image fR) := by
      rw [Finset.disjoint_left]; intro t htL htR
      rcases Finset.mem_image.mp htL with ⟨r, hr, rfl⟩
      rcases Finset.mem_image.mp htR with ⟨l, _, heq⟩
      have hr_nil : r = .nil := by injection heq with _ _ h2; exact h2.symm
      subst hr_nil
      have hr_mem := (mem_goodTreeShapes.mp hr).1
      rw [BinaryTree.mem_treesOfNumNodesEq] at hr_mem; simp [BinaryTree.numNodes] at hr_mem; omega
    rw [Nat.add_sub_cancel_left] at ihm
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, show (1 + m) + 1 - 1 = m + 1 by omega,
      hdecomp, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h), ihm, pow_succ]
    ring

/-- **Vanishing Catalan density of good labeled trees (`main.tex:1214` counterexample)**:
`#(goodLabeledTrees k) / catalan k → 0` as `k → ∞`. -/
theorem tendsto_card_goodLabeledTrees_div_catalan :
    Tendsto (fun k : ℕ ↦ ((goodLabeledTrees k).card : ℝ) / (catalan k : ℝ)) atTop (𝓝 0) := by
  have hdom : Tendsto (fun k : ℕ ↦ 6 * ((k : ℝ) ^ 2 / (2 : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).const_mul 6
  refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_ hdom
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [card_goodLabeledTrees hk, Nat.cast_pow, Nat.cast_ofNat]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hpoly_pos : (0 : ℝ) < (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) := by positivity
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  calc (2 : ℝ) ^ k / (catalan k : ℝ)
      ≤ (2 : ℝ) ^ k / ((4 : ℝ) ^ k / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1))) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos (by positivity) hpoly_pos)
          (four_pow_div_poly_le_catalan k)
    _ = ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) / (2 : ℝ) ^ k := by
        rw [h4]; field_simp [h2, hpoly_pos.ne']
    _ ≤ 6 * ((k : ℝ) ^ 2 / (2 : ℝ) ^ k) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- **Vanishing Catalan density of good tree shapes (`main.tex:1214` counterexample)**:
`#(goodTreeShapes k) / catalan k → 0` as `k → ∞`. -/
theorem tendsto_card_goodTreeShapes_div_catalan :
    Tendsto (fun k : ℕ ↦ ((goodTreeShapes k).card : ℝ) / (catalan k : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_
    tendsto_card_goodLabeledTrees_div_catalan
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (by
    rw [card_goodTreeShapes hk, card_goodLabeledTrees hk]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1))

private lemma not_isEquivalent_catalan_of_tendsto_div_zero {f : ℕ → ℝ} {c₀ : ℝ} (hc₀ : c₀ ≠ 0)
    (hf : Tendsto (fun k : ℕ ↦ f k / (catalan k : ℝ)) atTop (𝓝 0)) :
    ¬ (f ~[atTop] fun k : ℕ ↦ c₀ * (catalan k : ℝ)) := by
  intro heq
  have h1 : Tendsto (fun k : ℕ ↦ f k / (c₀ * (catalan k : ℝ))) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp heq
    filter_upwards [Filter.eventually_ge_atTop 1] with k _
    have hpos : (0 : ℝ) < (catalan k : ℝ) :=
      (div_pos (by positivity) (by positivity)).trans_le (four_pow_div_poly_le_catalan k)
    exact mul_ne_zero hc₀ hpos.ne'
  have h0 : Tendsto (fun k : ℕ ↦ f k / (c₀ * (catalan k : ℝ))) atTop (𝓝 0) := by
    have hmul := hf.const_mul c₀⁻¹
    rw [mul_zero] at hmul
    exact hmul.congr fun k ↦ by ring
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- **Refutation of `|G_n| ~ c_0 C_{n-1}` (`c_0 ∈ (0, 1)`, `main.tex:1214`)** alongside
`Nat.isEquivalent_catalan`. -/
theorem not_isEquivalent_goodTrees_catalan {c₀ : ℝ} (hc₀ : c₀ ≠ 0) :
    ((fun k : ℕ ↦ (catalan k : ℝ)) ~[atTop]
        (fun k : ℕ ↦ (4 : ℝ) ^ k / (Real.sqrt Real.pi * (k : ℝ) ^ (3 / 2 : ℝ)))) ∧
      ¬ ((fun k : ℕ ↦ ((goodTreeShapes k).card : ℝ)) ~[atTop]
          (fun k : ℕ ↦ c₀ * (catalan k : ℝ))) ∧
      ¬ ((fun k : ℕ ↦ ((goodLabeledTrees k).card : ℝ)) ~[atTop]
          (fun k : ℕ ↦ c₀ * (catalan k : ℝ))) :=
  ⟨Nat.isEquivalent_catalan,
    not_isEquivalent_catalan_of_tendsto_div_zero hc₀ tendsto_card_goodTreeShapes_div_catalan,
    not_isEquivalent_catalan_of_tendsto_div_zero hc₀ tendsto_card_goodLabeledTrees_div_catalan⟩

end GoodTrees

end Papers.arxiv_2511_06357
