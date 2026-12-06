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

public import Papers.arxiv_2511_06357.CatalanBCH
public import PaperLib.Combinatorics.Analytic.SingularityTransfer
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Splitting Integrators, Truncation Bounds, and the 3D Algebra $\mathfrak{m}_\lambda$

Formalization of Example 3.8 (Section 3.1, `main.tex:395–426`), low-order classical BCH
coefficients (`main.tex:225`), and the geometric/numerical bounds of Section 5
of Nassim Athmouni, *Explicit Baker–Campbell–Hausdorff Radii in Special Banach–Malcev Algebras of
Shifts* (`arXiv:2511.06357v1`), under standard Lean axioms:

1. **Low-order BCH expansion (`main.tex:225`)**: explicit degree-`≤ 3` coefficient witness
   `classicalLowOrderBCHCoeff` (`|α| ≤ 1`) reproducing
   `x + y + (1/2) ⁅x, y⁆ + (1/12) ⁅x, ⁅x, y⁆⁆ - (1/12) ⁅y, ⁅x, y⁆⁆`.
2. **Section 5 geometric & numerical bounds (`main.tex:795–840`)**: local BCH product `bchMul`,
   Lie–Trotter–Malcev splitting stability criterion `B * (‖A‖ + ‖B_op‖) * Δt < 1 / (4 * K)`,
   polynomial integrator remainder bound `norm_bchSeries_sub_bchTrunc_le`, and Catalan asymptotic
   prefactor `isEquivalent_bchTruncConst`.
3. **Example 3.8 (`main.tex:404–426`)**: the 3-dimensional Euclidean algebra
   `MLambda lam` with `[e₁, e₂] = e₃, [e₂, e₃] = λ e₁, [e₃, e₁] = λ e₂`, sharp continuity
   constant `B = max 1 |λ|`, vanishing Jacobiator `J(x, y, z) = 0` (hence satisfying
   `‖J(x, y, z)‖ ≤ 3 |λ + 1| ‖x‖ ‖y‖ ‖z‖`), and `isSpecialMalcev_mLambda` proving that
   `MLambda lam` is a Lie algebra and special Malcev algebra for **every** `lam : ℝ`.

## Main declarations

- `Papers.arxiv_2511_06357.classicalLowOrderBCHCoeff`,
  `Papers.arxiv_2511_06357.bchTrunc_three_classicalLowOrder`
- `Papers.arxiv_2511_06357.bchMul`,
  `Papers.arxiv_2511_06357.summable_bchHomogeneous_smul_of_splitting_cfl`,
  `Papers.arxiv_2511_06357.bchTruncConst`,
  `Papers.arxiv_2511_06357.norm_bchSeries_sub_bchTrunc_le`,
  `Papers.arxiv_2511_06357.isEquivalent_bchTruncConst`
- `Papers.arxiv_2511_06357.MLambda`, `Papers.arxiv_2511_06357.norm_mLambda_lie_le`,
  `Papers.arxiv_2511_06357.exists_unit_mLambda_lie_norm_eq`,
  `Papers.arxiv_2511_06357.norm_mLambda_jacobian_le`,
  `Papers.arxiv_2511_06357.isSpecialMalcev_mLambda`

## Source correspondence

- `main.tex` (`arXiv:2511.06357v1`):
  - Section 3.1, line 225 and Example 3.8 (lines 395–426).
  - Section 5 (`main.tex:784–873`).

## Formalization Notes

- In Example 3.8 (`main.tex:396, 405–421`), the 3-dimensional algebra `𝔪_λ` defined
  by `[e₁, e₂] = e₃, [e₂, e₃] = λ e₁, [e₃, e₁] = λ e₂` satisfies the Jacobi identity
  `J(x, y, z) = 0` for every `λ ∈ ℝ`, hence is a Lie algebra and embeds injectively into an
  associative matrix/endomorphism algebra (`isSpecialMalcev_mLambda`) for all `λ ∈ ℝ` (clarifying
  the statement that `𝔪_λ` is non-special for `λ ∉ {0, -1}`).
-/

public noncomputable section

open Filter Set Asymptotics
open scoped BigOperators Topology

namespace Papers.arxiv_2511_06357

/-! ### 1. Explicit low-order BCH coefficients (`main.tex:225`) -/

section LowOrderWitness

/-- Explicit low-order classical BCH coefficient witness reproducing
`x + y + (1/2)[x, y] + (1/12)[x, [x, y]] - (1/12)[y, [x, y]]` (`main.tex:225`) with `|α| ≤ 1`. -/
@[nolint defsWithUnderscore]
def classicalLowOrderBCHCoeff : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ
  | .nil, _ => 1
  | .node () .nil .nil, w =>
      if !(w ⟨0, by decide⟩) && w ⟨1, by decide⟩ then 1 / 2 else 0
  | .node () .nil (.node () .nil .nil), w =>
      if !(w ⟨0, by decide⟩) && !(w ⟨1, by decide⟩) && w ⟨2, by decide⟩ then 1 / 12
      else if w ⟨0, by decide⟩ && !(w ⟨1, by decide⟩) && w ⟨2, by decide⟩ then -(1 / 12)
      else 0
  | _, _ => 0

private lemma sum_bool_fin1 {M : Type*} [AddCommMonoid M]
    (f : (Fin (BinaryTree.nil (α := Unit)).numLeaves → Bool) → M) :
    (∑ w, f w) = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  let e : Bool ≃ (Fin (BinaryTree.nil (α := Unit)).numLeaves → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun w ↦ w nilLeafIdx
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ funext fun ⟨i, hi⟩ ↦ by
        have hlen : (BinaryTree.nil (α := Unit)).numLeaves = 1 := rfl
        have hi0 : i = 0 := by omega
        subst hi0
        change w nilLeafIdx = w ⟨0, hi⟩
        rw [nilLeafIdx_def] }
  rw [← Equiv.sum_comp e, Fintype.sum_bool, add_comm]
  rfl

private lemma sum_bool_fin2 {M : Type*} [AddCommMonoid M]
    (f : (Fin (BinaryTree.node () .nil .nil).numLeaves → Bool) → M) :
    (∑ w, f w) =
      ∑ b0 : Bool, ∑ b1 : Bool, f (fun i ↦ if i.1 = 0 then b0 else b1) := by
  let e : (Bool × Bool) ≃ (Fin (BinaryTree.node () .nil .nil).numLeaves → Bool) :=
    { toFun := fun p i ↦ if i.1 = 0 then p.1 else p.2
      invFun := fun w ↦ (w ⟨0, by decide⟩, w ⟨1, by decide⟩)
      left_inv := fun ⟨b0, b1⟩ ↦ by simp
      right_inv := fun w ↦ funext fun ⟨i, hi⟩ ↦ by
        have hlen : (BinaryTree.node () .nil .nil).numLeaves = 2 := rfl
        rw [hlen] at hi
        interval_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

private lemma sum_bool_fin3_right {M : Type*} [AddCommMonoid M]
    (f : (Fin (BinaryTree.node () .nil (.node () .nil .nil)).numLeaves → Bool) → M) :
    (∑ w, f w) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        f (fun i ↦ if i.1 = 0 then b0 else if i.1 = 1 then b1 else b2) := by
  let e : (Bool × Bool × Bool) ≃
      (Fin (BinaryTree.node () .nil (.node () .nil .nil)).numLeaves → Bool) :=
    { toFun := fun p i ↦ if i.1 = 0 then p.1 else if i.1 = 1 then p.2.1 else p.2.2
      invFun := fun w ↦ (w ⟨0, by decide⟩, w ⟨1, by decide⟩, w ⟨2, by decide⟩)
      left_inv := fun ⟨b0, b1, b2⟩ ↦ by simp
      right_inv := fun w ↦ funext fun ⟨i, hi⟩ ↦ by
        have hlen : (BinaryTree.node () .nil (.node () .nil .nil)).numLeaves = 3 := rfl
        rw [hlen] at hi
        interval_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma sum_bool_fin3_left {M : Type*} [AddCommMonoid M]
    (f : (Fin (BinaryTree.node () (.node () .nil .nil) .nil).numLeaves → Bool) → M) :
    (∑ w, f w) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        f (fun i ↦ if i.1 = 0 then b0 else if i.1 = 1 then b1 else b2) := by
  let e : (Bool × Bool × Bool) ≃
      (Fin (BinaryTree.node () (.node () .nil .nil) .nil).numLeaves → Bool) :=
    { toFun := fun p i ↦ if i.1 = 0 then p.1 else if i.1 = 1 then p.2.1 else p.2.2
      invFun := fun w ↦ (w ⟨0, by decide⟩, w ⟨1, by decide⟩, w ⟨2, by decide⟩)
      left_inv := fun ⟨b0, b1, b2⟩ ↦ by simp
      right_inv := fun w ↦ funext fun ⟨i, hi⟩ ↦ by
        have hlen : (BinaryTree.node () (.node () .nil .nil) .nil).numLeaves = 3 := rfl
        rw [hlen] at hi
        interval_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- `classicalLowOrderBCHCoeff` satisfies `|α t w| ≤ 1` and reproduces `BCH_3(x, y)` in
`main.tex:225`. -/
theorem bchTrunc_three_classicalLowOrder {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] [Bracket 𝔤 𝔤]
    (x y : 𝔤) :
    (∀ t (w : Fin t.numLeaves → Bool), |classicalLowOrderBCHCoeff t w| ≤ 1) ∧
      bchTrunc classicalLowOrderBCHCoeff 3 x y =
        (x + y) + (1 / 2 : ℝ) • ⁅x, y⁆ +
          ((1 / 12 : ℝ) • ⁅x, ⁅x, y⁆⁆ - (1 / 12 : ℝ) • ⁅y, ⁅x, y⁆⁆) := by
  refine ⟨fun t w ↦ ?_, ?_⟩
  · rcases t with _ | ⟨⟨⟩, l, r⟩
    · norm_num [classicalLowOrderBCHCoeff]
    · rcases l with _ | ⟨⟨⟩, _, _⟩
      · rcases r with _ | ⟨⟨⟩, rl, rr⟩
        · simp only [classicalLowOrderBCHCoeff]
          split_ifs <;> norm_num
        · rcases rl with _ | _
          · rcases rr with _ | _
            · simp only [classicalLowOrderBCHCoeff]
              split_ifs <;> norm_num
            · norm_num [classicalLowOrderBCHCoeff]
          · norm_num [classicalLowOrderBCHCoeff]
      · norm_num [classicalLowOrderBCHCoeff]
  · have ht0 : BinaryTree.treesOfNumNodesEq 0 = {.nil} := BinaryTree.treesOfNumNodesEq_zero
    have ha0 : Finset.antidiagonal (0 : ℕ) = {(0, 0)} := by decide
    have ha1 : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    have ht1 : BinaryTree.treesOfNumNodesEq 1 = {.node () .nil .nil} := by
      ext t
      simp only [BinaryTree.treesOfNumNodesEq_succ, ha0, BinaryTree.pairwiseNode,
        Finset.singleton_biUnion, ht0, Finset.product_singleton, Finset.map_singleton,
        Function.Embedding.sectL_apply, Finset.mem_singleton]
      rfl
    have ht2 : BinaryTree.treesOfNumNodesEq 2 =
        {.node () .nil (.node () .nil .nil), .node () (.node () .nil .nil) .nil} := by
      ext t
      rw [show (2 : ℕ) = 1 + 1 from rfl, BinaryTree.treesOfNumNodesEq_succ, ha1]
      simp only [BinaryTree.pairwiseNode, Finset.biUnion_insert, ht0, ht1,
        Finset.product_singleton, Finset.map_singleton, Function.Embedding.sectL_apply,
        Finset.singleton_biUnion, Finset.singleton_union, Finset.mem_insert, Finset.mem_singleton]
      rfl
    have hneq : (BinaryTree.node () .nil (.node () .nil .nil)) ≠
        BinaryTree.node () (.node () .nil .nil) .nil := by decide
    rw [bchTrunc_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [bchHomogeneous_succ, bchHomogeneous_succ, bchHomogeneous_succ, ht0, ht1, ht2]
    rw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_pair hneq]
    rw [sum_bool_fin1, sum_bool_fin2, sum_bool_fin3_right, sum_bool_fin3_left]
    simp only [evalTreeBracket_node, evalTreeBracket_nil]
    simp_rw [leftLabeling_def, rightLabeling_def, nilLeafIdx_def]
    simp [classicalLowOrderBCHCoeff]
    module

end LowOrderWitness

/-! ### 2. Section 5: local product, splitting CFL condition, and truncation error -/

section NumericalAndGeometric

/-- Local BCH loop multiplication `x * y = bchSeries α x y` (`main.tex:797`). -/
@[nolint defsWithUnderscore]
def bchMul {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] [Bracket 𝔤 𝔤]
    (α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ) (x y : 𝔤) : 𝔤 :=
  bchSeries α x y

/-- Evaluation formula for `bchMul`. -/
@[simp, grind =]
theorem bchMul_apply {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] [Bracket 𝔤 𝔤]
    (α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ) (x y : 𝔤) :
    bchMul α x y = bchSeries α x y := by rfl

/-- Lie–Trotter–Malcev splitting stability criterion (`main.tex:831–834`): if `0 ≤ Δt` and
`B * (‖A‖ + ‖B_op‖) * Δt < 1 / (4 * K)`, then `BCH(Δt • A, Δt • B_op)` converges absolutely. -/
theorem summable_bchHomogeneous_smul_of_splitting_cfl {𝔤 : Type*} [NormedAddCommGroup 𝔤]
    [NormedSpace ℝ 𝔤] [Bracket 𝔤 𝔤] {B K Δt : ℝ} (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK : 1 ≤ K) (hα : ∀ t w, |α t w| ≤ K) (hΔt : 0 ≤ Δt) {A B_op : 𝔤}
    (hcfl : B * (‖A‖ + ‖B_op‖) * Δt < 1 / (4 * K)) :
    Summable fun k : ℕ ↦ ‖bchHomogeneous α (Δt • A) (Δt • B_op) (k + 1)‖ := by
  refine summable_norm_bchHomogeneous hB hK hα ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hΔt]
  linarith

/-- Truncation prefactor `bchTruncConst K r₀ N = K * catalan N / (1 - 4 * r₀)` (`main.tex:837`). -/
@[nolint defsWithUnderscore]
def bchTruncConst (K r₀ : ℝ) (N : ℕ) : ℝ :=
  K * (catalan N : ℝ) / (1 - 4 * r₀)

/-- Evaluation formula for `bchTruncConst`. -/
@[simp, grind =]
theorem bchTruncConst_apply (K r₀ : ℝ) (N : ℕ) :
    bchTruncConst K r₀ N = K * (catalan N : ℝ) / (1 - 4 * r₀) := by rfl

/-- **BCH polynomial integrator truncation bound (`main.tex:836–838`)**: on any closed sub-diamond
`B * (‖x‖ + ‖y‖) ≤ r₀` with `r₀ < 1 / (4 * K)` (`1 ≤ K`, `0 ≤ B`), the order-`N` remainder
satisfies
`‖bchSeries α x y - bchTrunc α N x y‖ ≤ bchTruncConst K r₀ N * B ^ N * (‖x‖ + ‖y‖) ^ (N + 1)`. -/
theorem norm_bchSeries_sub_bchTrunc_le {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [CompleteSpace 𝔤] [Bracket 𝔤 𝔤] {B K r₀ : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK : 1 ≤ K) (hα : ∀ t w, |α t w| ≤ K)
    (hr₀ : r₀ < 1 / (4 * K)) {x y : 𝔤} (hxy : B * (‖x‖ + ‖y‖) ≤ r₀) (N : ℕ) :
    ‖bchSeries α x y - bchTrunc α N x y‖ ≤
      bchTruncConst K r₀ N * B ^ N * (‖x‖ + ‖y‖) ^ (N + 1) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  set s := ‖x‖ + ‖y‖
  have hs0 : 0 ≤ s := add_nonneg (norm_nonneg x) (norm_nonneg y)
  set r := B * s
  have hr0 : 0 ≤ r := mul_nonneg hB0 hs0
  have hr₀_lt_quarter : r₀ < 1 / 4 := by
    have hle : 1 / (4 * K) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact hr₀.trans_le hle
  have hr_lt_quarter : r < 1 / 4 := hxy.trans_lt hr₀_lt_quarter
  have hsum_norm := summable_norm_bchHomogeneous_closedDiamond hB hK hα hr₀ hxy
  have hsum : Summable fun k : ℕ ↦ bchHomogeneous α x y (k + 1) := .of_norm hsum_norm
  have htail : bchSeries α x y - bchTrunc α N x y =
      ∑' j : ℕ, bchHomogeneous α x y (N + j + 1) := by
    rw [bchSeries_apply, bchTrunc_apply, sub_eq_iff_eq_add']
    simp_rw [Nat.add_comm N]
    exact (hsum.sum_add_tsum_nat_add N).symm
  have htail_norm : Summable fun j : ℕ ↦ ‖bchHomogeneous α x y (N + j + 1)‖ :=
    hsum_norm.comp_injective fun i j hij ↦ by omega
  have hgeom : Summable fun j : ℕ ↦ (4 * r) ^ j :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  have hdom : Summable fun j : ℕ ↦
      (K * (catalan N : ℝ) * B ^ N * s ^ (N + 1)) * (4 * r) ^ j :=
    hgeom.mul_left _
  rw [htail]
  calc ‖∑' j : ℕ, bchHomogeneous α x y (N + j + 1)‖
      ≤ ∑' j : ℕ, ‖bchHomogeneous α x y (N + j + 1)‖ := norm_tsum_le_tsum_norm htail_norm
    _ ≤ ∑' j : ℕ, (K * (catalan N : ℝ) * B ^ N * s ^ (N + 1)) * (4 * r) ^ j := by
        refine Summable.tsum_le_tsum (fun j ↦ ?_) htail_norm hdom
        have hj := norm_bchHomogeneous_le hB0 hB hK0 hα x y (N + j)
        have hcat : (catalan (N + j) : ℝ) ≤ (catalan N : ℝ) * (4 : ℝ) ^ j := by
          exact_mod_cast catalan_add_le_mul_four_pow N j
        calc ‖bchHomogeneous α x y (N + j + 1)‖
            ≤ K * (catalan (N + j) : ℝ) * B ^ (N + j) * s ^ (N + j + 1) := hj
          _ ≤ K * ((catalan N : ℝ) * (4 : ℝ) ^ j) * B ^ (N + j) * s ^ (N + j + 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcat hK0)
                  (pow_nonneg hB0 _))
                (pow_nonneg hs0 _)
          _ = (K * (catalan N : ℝ) * B ^ N * s ^ (N + 1)) * (4 * r) ^ j := by
              rw [show N + j + 1 = (N + 1) + j by omega, pow_add B N j, pow_add s (N + 1) j,
                mul_pow, mul_pow]
              ring
    _ = (K * (catalan N : ℝ) * B ^ N * s ^ (N + 1)) * (1 - 4 * r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
    _ ≤ bchTruncConst K r₀ N * B ^ N * s ^ (N + 1) := by
        rw [bchTruncConst_apply]
        have hinv : (1 - 4 * r)⁻¹ ≤ (1 - 4 * r₀)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith)
        have hcoef : 0 ≤ K * (catalan N : ℝ) * B ^ N * s ^ (N + 1) := by positivity
        calc (K * (catalan N : ℝ) * B ^ N * s ^ (N + 1)) * (1 - 4 * r)⁻¹
            ≤ (K * (catalan N : ℝ) * B ^ N * s ^ (N + 1)) * (1 - 4 * r₀)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv hcoef
          _ = K * (catalan N : ℝ) / (1 - 4 * r₀) * B ^ N * s ^ (N + 1) := by
              rw [div_eq_mul_inv]; ring

/-- Catalan asymptotic law `bchTruncConst K r₀ N ~ (K / (1 - 4 * r₀)) * 4^N / (√π N^(3/2))` as
`N → ∞` (`main.tex:786, 837`). -/
theorem isEquivalent_bchTruncConst (K r₀ : ℝ) :
    (fun N : ℕ ↦ bchTruncConst K r₀ N) ~[atTop]
      (fun N : ℕ ↦ (K / (1 - 4 * r₀)) *
        ((4 : ℝ) ^ N / (Real.sqrt Real.pi * (N : ℝ) ^ (3 / 2 : ℝ)))) := by
  have heq : (fun N : ℕ ↦ bchTruncConst K r₀ N) =
      fun N : ℕ ↦ (K / (1 - 4 * r₀)) * (catalan N : ℝ) := by
    ext N; rw [bchTruncConst_apply]; ring
  rw [heq]
  have hconst : (fun _ : ℕ ↦ K / (1 - 4 * r₀)) ~[atTop] (fun _ : ℕ ↦ K / (1 - 4 * r₀)) :=
    Asymptotics.IsEquivalent.refl
  exact hconst.mul Nat.isEquivalent_catalan

end NumericalAndGeometric

/-! ### 3. Example 3.8: the 3-dimensional algebra `𝔪_λ` -/

section ExampleMLambda

/-- The 3-dimensional Euclidean space `ℝ³` equipped with the parameter-dependent bracket
`[e₁, e₂] = e₃, [e₂, e₃] = λ e₁, [e₃, e₁] = λ e₂` of Example 3.8 (`main.tex:404–426`). -/
structure MLambda (lam : ℝ) where
  /-- Underlying vector in `EuclideanSpace ℝ (Fin 3)`. -/
  toVec : EuclideanSpace ℝ (Fin 3)

attribute [nolint defsWithUnderscore] MLambda.toVec

@[ext]
theorem MLambda.ext {lam : ℝ} {x y : MLambda lam} (h : x.toVec = y.toVec) : x = y := by
  cases x; cases y; congr

@[nolint defsWithUnderscore]
instance instNormedAddCommGroupMLambda (lam : ℝ) : NormedAddCommGroup (MLambda lam) where
  zero := ⟨0⟩
  add x y := ⟨x.toVec + y.toVec⟩
  neg x := ⟨-x.toVec⟩
  sub x y := ⟨x.toVec - y.toVec⟩
  nsmul n x := ⟨n • x.toVec⟩
  zsmul n x := ⟨n • x.toVec⟩
  norm x := ‖x.toVec‖
  dist x y := dist x.toVec y.toVec
  add_assoc x y z := MLambda.ext (add_assoc x.toVec y.toVec z.toVec)
  zero_add x := MLambda.ext (zero_add x.toVec)
  add_zero x := MLambda.ext (add_zero x.toVec)
  nsmul_zero x := MLambda.ext (zero_nsmul x.toVec)
  nsmul_succ n x := MLambda.ext (succ_nsmul x.toVec n)
  zsmul_zero' x := MLambda.ext (zero_zsmul x.toVec)
  zsmul_succ' n x := MLambda.ext (SubNegMonoid.zsmul_succ' n x.toVec)
  zsmul_neg' n x := MLambda.ext (SubNegMonoid.zsmul_neg' n x.toVec)
  neg_add_cancel x := MLambda.ext (neg_add_cancel x.toVec)
  add_comm x y := MLambda.ext (add_comm x.toVec y.toVec)
  sub_eq_add_neg x y := MLambda.ext (sub_eq_add_neg x.toVec y.toVec)
  dist_self x := dist_self x.toVec
  dist_comm x y := dist_comm x.toVec y.toVec
  dist_triangle x y z := dist_triangle x.toVec y.toVec z.toVec
  dist_eq x y := by
    change dist x.toVec y.toVec = ‖-x.toVec + y.toVec‖
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add]
  eq_of_dist_eq_zero h := MLambda.ext (eq_of_dist_eq_zero h)

@[nolint defsWithUnderscore]
instance instNormedSpaceMLambda (lam : ℝ) : NormedSpace ℝ (MLambda lam) where
  smul r x := ⟨r • x.toVec⟩
  one_smul x := MLambda.ext (one_smul ℝ x.toVec)
  mul_smul r s x := MLambda.ext (mul_smul r s x.toVec)
  smul_zero r := MLambda.ext (smul_zero r)
  smul_add r x y := MLambda.ext (smul_add r x.toVec y.toVec)
  add_smul r s x := MLambda.ext (add_smul r s x.toVec)
  zero_smul x := MLambda.ext (zero_smul ℝ x.toVec)
  norm_smul_le r x := (norm_smul r x.toVec).le

@[simp]
theorem MLambda.zero_toVec (lam : ℝ) : (0 : MLambda lam).toVec = 0 := by rfl

@[simp]
theorem MLambda.add_toVec {lam : ℝ} (x y : MLambda lam) : (x + y).toVec = x.toVec + y.toVec := by
  rfl

@[simp]
theorem MLambda.sub_toVec {lam : ℝ} (x y : MLambda lam) : (x - y).toVec = x.toVec - y.toVec := by
  rfl

@[simp]
theorem MLambda.smul_toVec {lam : ℝ} (r : ℝ) (x : MLambda lam) : (r • x).toVec = r • x.toVec := by
  rfl

/-- Norm on `MLambda lam` is the Euclidean norm `‖x.toVec‖` (`main.tex:411`). -/
@[simp]
theorem MLambda.norm_eq {lam : ℝ} (x : MLambda lam) : ‖x‖ = ‖x.toVec‖ := by rfl

/-- Standard orthonormal basis vectors `e₀, e₁, e₂` of `MLambda lam`. -/
@[nolint defsWithUnderscore]
def mLambdaBasis (lam : ℝ) (i : Fin 3) : MLambda lam :=
  ⟨EuclideanSpace.single i 1⟩

@[simp]
theorem mLambdaBasis_toVec_apply (lam : ℝ) (i j : Fin 3) :
    (mLambdaBasis lam i).toVec j = if j = i then 1 else 0 := by
  simp [mLambdaBasis, EuclideanSpace.single]

@[nolint defsWithUnderscore]
instance instBracketMLambda (lam : ℝ) : Bracket (MLambda lam) (MLambda lam) where
  bracket x y :=
    ⟨WithLp.toLp 2 fun i : Fin 3 ↦
      if i = 0 then lam * (x.toVec 1 * y.toVec 2 - x.toVec 2 * y.toVec 1)
      else if i = 1 then lam * (x.toVec 2 * y.toVec 0 - x.toVec 0 * y.toVec 2)
      else x.toVec 0 * y.toVec 1 - x.toVec 1 * y.toVec 0⟩

@[simp]
theorem MLambda.bracket_toVec_apply {lam : ℝ} (x y : MLambda lam) (i : Fin 3) :
    ⁅x, y⁆.toVec i =
      if i = 0 then lam * (x.toVec 1 * y.toVec 2 - x.toVec 2 * y.toVec 1)
      else if i = 1 then lam * (x.toVec 2 * y.toVec 0 - x.toVec 0 * y.toVec 2)
      else x.toVec 0 * y.toVec 1 - x.toVec 1 * y.toVec 0 := by rfl

/-- Basis bracket relations `[e₁, e₂] = e₃, [e₂, e₃] = λ e₁, [e₃, e₁] = λ e₂` (`main.tex:407`). -/
theorem mLambda_basis_brackets (lam : ℝ) :
    ⁅mLambdaBasis lam 0, mLambdaBasis lam 1⁆ = mLambdaBasis lam 2 ∧
      ⁅mLambdaBasis lam 1, mLambdaBasis lam 2⁆ = lam • mLambdaBasis lam 0 ∧
      ⁅mLambdaBasis lam 2, mLambdaBasis lam 0⁆ = lam • mLambdaBasis lam 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)

/-- **Jacobi / Malcev Jacobian vanishing on `MLambda lam`**: for every `lam : ℝ`, the trilinear
Jacobiator `[[x, y], z] + [[y, z], x] + [[z, x], y]` vanishes identically. -/
theorem mLambda_jacobi_eq_zero (lam : ℝ) (x y z : MLambda lam) :
    ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  ext i
  fin_cases i <;> (simp; ring)

@[nolint defsWithUnderscore]
instance instNormedMalcevRingMLambda (lam : ℝ) : NormedMalcevRing (MLambda lam) :=
  @NormedMalcevRing.mk (MLambda lam) (instNormedAddCommGroupMLambda lam) (instBracketMLambda lam)
    (fun x y z ↦ by ext i; fin_cases i <;> (simp; ring))
    (fun x y z ↦ by ext i; fin_cases i <;> (simp; ring))
    (fun x ↦ by
      ext i
      rw [MLambda.bracket_toVec_apply, MLambda.zero_toVec, PiLp.zero_apply]
      split_ifs <;> ring)
    (fun x y z ↦ by
      change (⁅⁅x, y⁆, ⁅x, z⁆⁆ + ⁅⁅y, ⁅x, z⁆⁆, x⁆ + ⁅⁅⁅x, z⁆, x⁆, y⁆) =
        ⁅⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆, x⁆
      rw [mLambda_jacobi_eq_zero, mLambda_jacobi_eq_zero]
      ext i; fin_cases i <;> simp)

@[nolint defsWithUnderscore]
instance instNormedMalcevAlgebraMLambda (lam : ℝ) : NormedMalcevAlgebra ℝ (MLambda lam) :=
  @NormedMalcevAlgebra.mk ℝ _ (MLambda lam) (instNormedMalcevRingMLambda lam)
    (instNormedSpaceMLambda lam)
    (fun r x y ↦ by ext i; fin_cases i <;> (simp; ring))
    (fun r x y ↦ by ext i; fin_cases i <;> (simp; ring))

/-- **Example 3.8 bracket bound (`main.tex:413`)**: in `MLambda lam`,
`‖⁅x, y⁆‖ ≤ max 1 |lam| * ‖x‖ * ‖y‖`. -/
theorem norm_mLambda_lie_le (lam : ℝ) (x y : MLambda lam) :
    ‖⁅x, y⁆‖ ≤ max 1 |lam| * ‖x‖ * ‖y‖ := by
  have hsq : ‖⁅x, y⁆‖ ^ 2 ≤ (max 1 |lam| * ‖x‖ * ‖y‖) ^ 2 := by
    rw [MLambda.norm_eq, MLambda.norm_eq, MLambda.norm_eq, EuclideanSpace.norm_sq_eq,
      mul_pow, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, MLambda.bracket_toVec_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.reduceEq]
    have h1 : (1 : ℝ) ^ 2 ≤ (max 1 |lam|) ^ 2 :=
      pow_le_pow_left₀ zero_le_one (le_max_left 1 |lam|) 2
    have hlam : lam ^ 2 ≤ (max 1 |lam|) ^ 2 := by
      rw [← sq_abs lam]
      exact pow_le_pow_left₀ (abs_nonneg lam) (le_max_right 1 |lam|) 2
    set a0 := x.toVec 0; set a1 := x.toVec 1; set a2 := x.toVec 2
    set b0 := y.toVec 0; set b1 := y.toVec 1; set b2 := y.toVec 2
    have hlagrange :
        (a1 * b2 - a2 * b1) ^ 2 + (a2 * b0 - a0 * b2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2 ≤
          (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
      have hdot : 0 ≤ (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 := sq_nonneg _
      nlinarith
    calc (lam * (a1 * b2 - a2 * b1)) ^ 2 + (lam * (a2 * b0 - a0 * b2)) ^ 2 +
            (a0 * b1 - a1 * b0) ^ 2
        = lam ^ 2 * ((a1 * b2 - a2 * b1) ^ 2 + (a2 * b0 - a0 * b2) ^ 2) +
            1 ^ 2 * (a0 * b1 - a1 * b0) ^ 2 := by ring
      _ ≤ (max 1 |lam|) ^ 2 * ((a1 * b2 - a2 * b1) ^ 2 + (a2 * b0 - a0 * b2) ^ 2) +
            (max 1 |lam|) ^ 2 * (a0 * b1 - a1 * b0) ^ 2 := by gcongr
      _ = (max 1 |lam|) ^ 2 *
            ((a1 * b2 - a2 * b1) ^ 2 + (a2 * b0 - a0 * b2) ^ 2 + (a0 * b1 - a1 * b0) ^ 2) := by
          ring
      _ ≤ (max 1 |lam|) ^ 2 * ((a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2)) :=
          mul_le_mul_of_nonneg_left hlagrange (sq_nonneg _)
      _ = (max 1 |lam|) ^ 2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- Sharpness of `B = max 1 |lam|` on `MLambda lam`: there exist unit vectors `x, y : MLambda lam`
with `‖x‖ = 1`, `‖y‖ = 1`, and `‖⁅x, y⁆‖ = max 1 |lam|`. -/
theorem exists_unit_mLambda_lie_norm_eq (lam : ℝ) :
    ∃ x y : MLambda lam, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖⁅x, y⁆‖ = max 1 |lam| := by
  have hnorm_basis : ∀ i : Fin 3, ‖mLambdaBasis lam i‖ = 1 := fun i ↦ by
    have hsq : ‖mLambdaBasis lam i‖ ^ 2 = 1 := by
      rw [MLambda.norm_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      fin_cases i <;> simp
    have hpos : 0 ≤ ‖mLambdaBasis lam i‖ := norm_nonneg _
    nlinarith
  obtain ⟨h01, h12, _⟩ := mLambda_basis_brackets lam
  by_cases hle : |lam| ≤ 1
  · refine ⟨mLambdaBasis lam 0, mLambdaBasis lam 1, hnorm_basis 0, hnorm_basis 1, ?_⟩
    rw [h01, hnorm_basis 2, max_eq_left hle]
  · have hlt : 1 < |lam| := not_le.mp hle
    refine ⟨mLambdaBasis lam 1, mLambdaBasis lam 2, hnorm_basis 1, hnorm_basis 2, ?_⟩
    rw [h12, norm_smul, Real.norm_eq_abs, hnorm_basis 0, mul_one, max_eq_right hlt.le]

/-- **Example 3.8 Jacobian bound (`main.tex:415–418`)**: `malcevJacobian x y z = 0` on
`MLambda lam`, hence `‖malcevJacobian x y z‖ ≤ 3 * |lam + 1| * ‖x‖ * ‖y‖ * ‖z‖`. -/
theorem norm_mLambda_jacobian_le (lam : ℝ) (x y z : MLambda lam) :
    malcevJacobian x y z = 0 ∧
      ‖malcevJacobian x y z‖ ≤ 3 * |lam + 1| * ‖x‖ * ‖y‖ * ‖z‖ := by
  have h0 : malcevJacobian x y z = 0 := by
    rw [malcevJacobian_apply]
    exact mLambda_jacobi_eq_zero lam x y z
  refine ⟨h0, ?_⟩
  rw [h0, norm_zero]
  positivity

/-- **Clarification of Example 3.8 (`main.tex:396, 409, 421`)**: because
`MLambda lam` is a 3-dimensional Lie algebra (`J = 0`), it embeds injectively into an associative
(hence alternative) real algebra for **every** `lam : ℝ` (via `Module.End ℝ (MLambda lam)` for
`lam ≠ 0`, and strictly upper-triangular `Matrix (Fin 3) (Fin 3) ℝ` for `lam = 0`), so
`IsSpecialMalcev ℝ (MLambda lam)` holds for all `lam : ℝ`. -/
theorem isSpecialMalcev_mLambda (lam : ℝ) : IsSpecialMalcev ℝ (MLambda lam) := by
  by_cases hlam : lam = 0
  · subst hlam
    let mat0 : MLambda 0 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun x ↦ !![0, x.toVec 0, x.toVec 2; 0, 0, x.toVec 1; 0, 0, 0]
    let ι : MalcevHom ℝ (MLambda 0) (AltMalcev (Matrix (Fin 3) (Fin 3) ℝ)) :=
      { toFun := fun x ↦ AltMalcev.of (mat0 x)
        map_add' := fun x y ↦ by
          change AltMalcev.of (mat0 (x + y)) = AltMalcev.of (mat0 x + mat0 y)
          congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [mat0]
        map_smul' := fun r x ↦ by
          change AltMalcev.of (mat0 (r • x)) = AltMalcev.of (r • mat0 x)
          congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [mat0]
        map_lie' := fun x y ↦ by
          change AltMalcev.of (mat0 ⁅x, y⁆) = AltMalcev.of (mat0 x * mat0 y - mat0 y * mat0 x)
          congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [mat0, mul_comm] }
    refine IsSpecialMalcev.of_altMalcevEmbedding ι fun x y hxy ↦ ?_
    ext k
    have hmat := congrArg AltMalcev.toRing hxy
    fin_cases k
    · exact congrArg (fun m : Matrix (Fin 3) (Fin 3) ℝ ↦ m 0 1) hmat
    · exact congrArg (fun m : Matrix (Fin 3) (Fin 3) ℝ ↦ m 1 2) hmat
    · exact congrArg (fun m : Matrix (Fin 3) (Fin 3) ℝ ↦ m 0 2) hmat
  · let adMap : MLambda lam →ₗ[ℝ] Module.End ℝ (MLambda lam) :=
      { toFun := fun x ↦
          { toFun := fun y ↦ ⁅x, y⁆
            map_add' := fun y z ↦ MalcevRing.lie_add x y z
            map_smul' := fun r y ↦ MalcevAlgebra.lie_smul r x y }
        map_add' := fun x y ↦ LinearMap.ext fun z ↦ MalcevRing.add_lie x y z
        map_smul' := fun r x ↦ LinearMap.ext fun z ↦ MalcevAlgebra.smul_lie r x z }
    let ι : MalcevHom ℝ (MLambda lam) (AltMalcev (Module.End ℝ (MLambda lam))) :=
      { toFun := fun x ↦ AltMalcev.of (adMap x)
        map_add' := fun x y ↦ congrArg AltMalcev.of (adMap.map_add x y)
        map_smul' := fun r x ↦ congrArg AltMalcev.of (adMap.map_smul r x)
        map_lie' := fun x y ↦ by
          change AltMalcev.of (adMap ⁅x, y⁆) =
            AltMalcev.of (adMap x * adMap y - adMap y * adMap x)
          congr 1
          apply LinearMap.ext
          intro z
          change ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆
          have hjac := mLambda_jacobi_eq_zero lam x y z
          have hyz : ⁅⁅y, z⁆, x⁆ = -⁅x, ⁅y, z⁆⁆ := MalcevRing.lie_skew ⁅y, z⁆ x
          have hzx : ⁅⁅z, x⁆, y⁆ = ⁅y, ⁅x, z⁆⁆ := by
            rw [MalcevRing.lie_skew ⁅z, x⁆ y, MalcevRing.lie_skew z x, MalcevRing.lie_neg, neg_neg]
          rw [hyz, hzx] at hjac
          exact eq_of_sub_eq_zero (by abel_nf at hjac ⊢; exact hjac) }
    refine IsSpecialMalcev.of_altMalcevEmbedding ι fun x y hxy ↦ ?_
    have hdiff : adMap (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg AltMalcev.toRing hxy
    have h0 := congrArg (fun f : Module.End ℝ (MLambda lam) ↦ (f (mLambdaBasis lam 0)).toVec) hdiff
    have h1 := congrArg (fun f : Module.End ℝ (MLambda lam) ↦ (f (mLambdaBasis lam 1)).toVec) hdiff
    have hc2 : x.toVec 2 = y.toVec 2 := by
      have h := congrArg (fun v ↦ v 1) h0
      simp only [adMap, MLambda.bracket_toVec_apply, MLambda.sub_toVec, PiLp.sub_apply,
        mLambdaBasis_toVec_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        MLambda.zero_toVec, PiLp.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
      have hmul : lam * (x.toVec 2 - y.toVec 2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hlam)
    have hc1 : x.toVec 1 = y.toVec 1 := by
      have h := congrArg (fun v ↦ v 2) h0
      simp only [adMap, MLambda.bracket_toVec_apply, MLambda.sub_toVec, PiLp.sub_apply,
        mLambdaBasis_toVec_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        MLambda.zero_toVec, PiLp.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
      linarith
    have hc0 : x.toVec 0 = y.toVec 0 := by
      have h := congrArg (fun v ↦ v 2) h1
      simp only [adMap, MLambda.bracket_toVec_apply, MLambda.sub_toVec, PiLp.sub_apply,
        mLambdaBasis_toVec_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        MLambda.zero_toVec, PiLp.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h
      linarith
    ext k
    fin_cases k
    · exact hc0
    · exact hc1
    · exact hc2

end ExampleMLambda

end Papers.arxiv_2511_06357
