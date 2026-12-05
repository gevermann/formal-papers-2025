module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Arctic Auctions, Linear
   Fisher Markets, and Rational Convex Programs", arXiv:2511.21637,
   https://arxiv.org/abs/2511.21637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21637.ConvexProgram
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Convex Program Theorem and Spanning-Tree Denominator Bounds

Formalizes **Theorem 2** (`thm.RCP`) from Section 3 of Vazirani (arXiv:2511.21637), together with
the spanning-tree denominator bounds for integer-input Arctic Auction equilibria used in the
running-time analysis of Section 5 (`thm.time`):

* `RatArcticAuction.exists_rat_isArcticKKT` and `arcticConvexProgram_isRCP` (**Theorem 2**):
  every non-degenerate rational Arctic Auction admits a rational primal-dual KKT solution to
  convex program `(1)` of polynomial binary encoding length `≤ 1000 * (L + 1) ^ 3`.
* `exists_tree_ratios_of_connected`, `exists_int_equilibrium_price_denom`, and
  `exists_connected_sum_denom`: for integer budgets and integer utilities bounded by `U ≥ 1`,
  every equilibrium price `p*_j` has a positive integer denominator `Δ_j ≤ m * U ^ (m - 1)`, and
  the sum of equilibrium prices on any connected subset of the equality graph has denominator
  at most `m * U ^ (2 * m - 2)`.

## Main results

* `Papers.«arxiv-2511.21637».RatArcticAuction.exists_rat_isArcticKKT`
* `Papers.«arxiv-2511.21637».arcticConvexProgram_isRCP` (Theorem 2)
* `Papers.«arxiv-2511.21637».exists_int_equilibrium_price_denom`
* `Papers.«arxiv-2511.21637».exists_connected_sum_denom`
-/

public section

namespace Papers.arxiv_2511_21637

open Cslib.GameTheory.Market Finset Matrix

/-! ### Theorem 2 (`thm.RCP`): Convex program `(1)` is a Rational Convex Program -/

section TheoremRCP

/-- Rational primal-dual solution tuple `(x, s, p, λ)` for convex program `(1)` (`eq.arctic`). -/
structure ArcticRatSolution (B G : Type*) where
  /-- Rational allocation `x_{ij} ∈ ℚ`. -/
  x : B → G → ℚ
  /-- Rational returned money `s_i ∈ ℚ`. -/
  s : B → ℚ
  /-- Rational prices `p_j ∈ ℚ`. -/
  p : G → ℚ
  /-- Rational multiplier `λ ∈ ℚ`. -/
  lam : ℚ

/-- Real primal-dual solution tuple `(x, s, p, λ)` for convex program `(1)` (`eq.arctic`). -/
structure ArcticRealSolution (B G : Type*) where
  /-- Real allocation `x_{ij} ∈ ℝ`. -/
  x : B → G → ℝ
  /-- Real returned money `s_i ∈ ℝ`. -/
  s : B → ℝ
  /-- Real prices `p_j ∈ ℝ`. -/
  p : G → ℝ
  /-- Real multiplier `λ ∈ ℝ`. -/
  lam : ℝ

/-- Coerce a rational primal-dual solution to a real primal-dual solution. -/
def ArcticRatSolution.toReal {B G : Type*} (r : ArcticRatSolution B G) :
    ArcticRealSolution B G where
  x i j := (r.x i j : ℝ)
  s i := (r.s i : ℝ)
  p j := (r.p j : ℝ)
  lam := (r.lam : ℝ)

/-- Total binary encoding length of a rational primal-dual solution `(x, s, p, λ)`. -/
def ArcticRatSolution.bitSize {B G : Type*} [Fintype B] [Fintype G]
    (r : ArcticRatSolution B G) : ℕ :=
  (∑ i : B, ∑ j : G, ratBitSize (r.x i j)) +
    (∑ i : B, ratBitSize (r.s i)) +
    (∑ j : G, ratBitSize (r.p j)) +
    ratBitSize r.lam

private theorem prod_le_two_pow_sum_size {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, f i ≤ 2 ^ (∑ i ∈ s, (f i).size) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self (f a)).le ih

private theorem mul_prod_erase_le_pow {G : Type*} [Fintype G] [DecidableEq G]
    (q : G → ℚ) (j : G) :
    (q j).num.natAbs * (∏ k ∈ Finset.univ.erase j, (q k).den) ≤
      2 ^ (∑ k : G, ratBitSize (q k)) := by
  have h1 : (q j).num.natAbs ≤ 2 ^ (q j).num.natAbs.size := (Nat.lt_size_self _).le
  have h2 : ∏ k ∈ Finset.univ.erase j, (q k).den ≤
      2 ^ (∑ k ∈ Finset.univ.erase j, (q k).den.size) :=
    prod_le_two_pow_sum_size _ _
  have hexp : (q j).num.natAbs.size + ∑ k ∈ Finset.univ.erase j, (q k).den.size ≤
      ∑ k : G, ratBitSize (q k) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => ratBitSize (q k)) (Finset.mem_univ j)
    have hle_j : (q j).num.natAbs.size ≤ ratBitSize (q j) := by
      rw [ratBitSize_eq]; exact Nat.le_add_right _ _
    have hle_rest : ∑ k ∈ Finset.univ.erase j, (q k).den.size ≤
        ∑ k ∈ Finset.univ.erase j, ratBitSize (q k) :=
      Finset.sum_le_sum fun k _ => by rw [ratBitSize_eq]; exact Nat.le_add_left _ _
    omega
  exact (Nat.mul_le_mul h1 h2).trans
    (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp)

private theorem size_bound_aux {L nV : ℕ} (hnV_le : nV ≤ 5 * L) :
    (nV.factorial * (nV * (2 ^ L) ^ 2 + 1) ^ nV).size ≤ 65 * (L + 1) ^ 2 := by
  have hfac : nV.factorial.size ≤ nV * nV.size + 1 := Nat.size_factorial_le nV
  have hnV_size : nV.size ≤ nV := Nat.size_le_self nV
  have hpow2 : ((2 ^ L) ^ 2).size ≤ 2 * L + 1 := by
    rw [← pow_mul, mul_comm L 2]
    exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  have hbase_le : (nV * (2 ^ L) ^ 2 + 1).size ≤ nV.size + 2 * L + 3 := by
    have h1 := Nat.size_add_le (nV * (2 ^ L) ^ 2) 1
    have h2 := Nat.size_mul_le nV ((2 ^ L) ^ 2)
    have h3 : (1 : ℕ).size = 1 := by decide
    omega
  have hpow : ((nV * (2 ^ L) ^ 2 + 1) ^ nV).size ≤ nV * (7 * L + 3) + 1 := by
    have h1 := Nat.size_pow_le (nV * (2 ^ L) ^ 2 + 1) nV
    have h2 : (nV * (2 ^ L) ^ 2 + 1).size ≤ 7 * L + 3 := by omega
    have h3 := Nat.mul_le_mul_left nV h2
    omega
  have hmul := Nat.size_mul_le nV.factorial ((nV * (2 ^ L) ^ 2 + 1) ^ nV)
  have h1 : nV * nV.size ≤ (5 * L) * (5 * L) :=
    Nat.mul_le_mul hnV_le (hnV_size.trans hnV_le)
  have h2 : nV * (7 * L + 3) ≤ (5 * L) * (7 * L + 3) := Nat.mul_le_mul_right _ hnV_le
  nlinarith

private theorem bitSize_bound_aux {a b c s L : ℕ} (ha : a ≤ L) (hb : b ≤ L) (hc : c ≤ L)
    (hs : s ≤ 65 * (L + 1) ^ 2) :
    a * (2 * s) + b * (2 * s) + c * (2 * s) + 2 ≤ 1000 * (L + 1) ^ 3 := by
  have htot : (a + b + c) * (2 * s) ≤ (3 * L) * (130 * (L + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- Explicit rational KKT existence with polynomial bit-size bound for a single non-degenerate
rational Arctic Auction `M : RatArcticAuction B G`. -/
theorem RatArcticAuction.exists_rat_isArcticKKT {B G : Type*} [Fintype B] [Fintype G]
    (M : RatArcticAuction B G) (hnd : M.toArcticAuction.IsNonDegenerate) :
    ∃ r : ArcticRatSolution B G,
      M.toArcticAuction.IsArcticKKT r.toReal.x r.toReal.s r.toReal.p r.toReal.lam ∧
      r.bitSize ≤ 1000 * (M.inputBitSize + 1) ^ 3 := by
  classical
  set L : ℕ := M.inputBitSize
  set Kbd : ℕ := 2 ^ L
  by_cases hB : Nonempty B
  · obtain ⟨xStar, sStar, pStar, heqStar⟩ := hnd.exists_isEquilibrium
    have hkktStar := heqStar.isArcticKKT hnd.budget_pos
    have hpStar_pos : ∀ j : G, 0 < pStar j := heqStar.price_pos
    let Var := G ⊕ (B × G) ⊕ B ⊕ (B × G) ⊕ B
    let Row := G ⊕ (B × G) ⊕ B ⊕ (B × G) ⊕ B
    let D : B → ℕ := fun i => (M.budget i).den * ∏ j : G, (M.utility i j).den
    have hD_pos : ∀ i : B, 0 < D i := fun i =>
      Nat.mul_pos (M.budget i).pos (Finset.prod_pos fun j _ => (M.utility i j).pos)
    have hD_le : ∀ i : B, D i ≤ Kbd := by
      intro i
      have h1 : (M.budget i).den ≤ 2 ^ (M.budget i).den.size := (Nat.lt_size_self _).le
      have h2 : ∏ j : G, (M.utility i j).den ≤ 2 ^ (∑ j : G, (M.utility i j).den.size) :=
        prod_le_two_pow_sum_size _ _
      have hexp : (M.budget i).den.size + ∑ j : G, (M.utility i j).den.size ≤ L := by
        have hm_le : (M.budget i).den.size ≤ ∑ b : B, ratBitSize (M.budget b) :=
          (by rw [ratBitSize_eq]; exact Nat.le_add_left _ _ : (M.budget i).den.size ≤
            ratBitSize (M.budget i)).trans
            (Finset.single_le_sum (f := fun b => ratBitSize (M.budget b))
              (fun b _ => Nat.zero_le _) (Finset.mem_univ i))
        have hu_le : ∑ j : G, (M.utility i j).den.size ≤
            ∑ b : B, ∑ j : G, ratBitSize (M.utility b j) :=
          (Finset.sum_le_sum fun j _ => by rw [ratBitSize_eq]; exact Nat.le_add_left _ _).trans
            (Finset.single_le_sum (f := fun b => ∑ j : G, ratBitSize (M.utility b j))
              (fun b _ => Nat.zero_le _) (Finset.mem_univ i))
        have hL : L = (∑ b : B, ratBitSize (M.budget b)) +
            ∑ b : B, ∑ j : G, ratBitSize (M.utility b j) := M.inputBitSize_eq
        omega
      exact (Nat.mul_le_mul h1 h2).trans
        (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp)
    let mInt : B → ℤ := fun i => (M.budget i).num * (∏ j : G, (M.utility i j).den : ℕ)
    let uInt : B → G → ℤ := fun i j =>
      ((M.budget i).den : ℤ) * (M.utility i j).num *
        (∏ k ∈ Finset.univ.erase j, (M.utility i k).den : ℕ)
    let muInt : B → G → ℤ := fun i j =>
      (M.budget i).num * (M.utility i j).num *
        (∏ k ∈ Finset.univ.erase j, (M.utility i k).den : ℕ)
    have hmInt_cast : ∀ i : B, (mInt i : ℝ) = (D i : ℝ) * (M.budget i : ℝ) := by
      intro i
      have hQ : (mInt i : ℚ) = (D i : ℚ) * M.budget i := by
        simp only [mInt, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        rw [mul_right_comm, mul_comm ((M.budget i).den : ℚ), Rat.mul_den_eq_num]
      exact_mod_cast hQ
    have hprod_den : ∀ (i : B) (j : G), ((∏ k : G, (M.utility i k).den : ℕ) : ℚ) =
        ((M.utility i j).den : ℚ) *
          ((∏ k ∈ Finset.univ.erase j, (M.utility i k).den : ℕ) : ℚ) := by
      intro i j
      rw [← Finset.mul_prod_erase Finset.univ (fun k => (M.utility i k).den) (Finset.mem_univ j),
        Nat.cast_mul]
    have huInt_cast : ∀ i j, (uInt i j : ℝ) = (D i : ℝ) * (M.utility i j : ℝ) := by
      intro i j
      have hQ : (uInt i j : ℚ) = (D i : ℚ) * M.utility i j := by
        simp only [uInt, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        rw [hprod_den i j]
        have hnum := Rat.mul_den_eq_num (M.utility i j)
        calc ((M.budget i).den : ℚ) * (M.utility i j).num *
              ((∏ k ∈ Finset.univ.erase j, (M.utility i k).den : ℕ) : ℚ)
            = ((M.budget i).den : ℚ) * (M.utility i j * (M.utility i j).den) *
              ((∏ k ∈ Finset.univ.erase j, (M.utility i k).den : ℕ) : ℚ) := by rw [hnum]
          _ = ((M.budget i).den : ℚ) *
              (((M.utility i j).den : ℚ) *
                ((∏ k ∈ Finset.univ.erase j, (M.utility i k).den : ℕ) : ℚ)) *
              M.utility i j := by ring
      exact_mod_cast hQ
    have hmuInt_cast : ∀ i j,
        (muInt i j : ℝ) = (D i : ℝ) * (M.budget i : ℝ) * (M.utility i j : ℝ) := by
      intro i j
      have hQ : (muInt i j : ℚ) = (D i : ℚ) * M.budget i * M.utility i j := by
        simp only [muInt, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        rw [hprod_den i j]
        have hnum1 := Rat.mul_den_eq_num (M.budget i)
        have hnum2 := Rat.mul_den_eq_num (M.utility i j)
        calc ((M.budget i).num : ℚ) * (M.utility i j).num *
              ((∏ k ∈ Finset.univ.erase j, (M.utility i k).den : ℕ) : ℚ)
            = (M.budget i * (M.budget i).den) * (M.utility i j * (M.utility i j).den) *
              ((∏ k ∈ Finset.univ.erase j, (M.utility i k).den : ℕ) : ℚ) := by rw [hnum1, hnum2]
          _ = ((M.budget i).den : ℚ) *
              (((M.utility i j).den : ℚ) *
                ((∏ k ∈ Finset.univ.erase j, (M.utility i k).den : ℕ) : ℚ)) *
              M.budget i * M.utility i j := by ring
      exact_mod_cast hQ
    have hmInt_abs : ∀ i : B, |mInt i| ≤ (Kbd : ℤ) := fun i => by
      have hnat : (mInt i).natAbs ≤ Kbd := by
        have h1 : (M.budget i).num.natAbs ≤ 2 ^ (M.budget i).num.natAbs.size :=
          (Nat.lt_size_self _).le
        have h2 : ∏ j : G, (M.utility i j).den ≤ 2 ^ (∑ j : G, (M.utility i j).den.size) :=
          prod_le_two_pow_sum_size _ _
        have hexp : (M.budget i).num.natAbs.size + ∑ j : G, (M.utility i j).den.size ≤ L := by
          have hm_le : (M.budget i).num.natAbs.size ≤ ∑ b : B, ratBitSize (M.budget b) :=
            (by rw [ratBitSize_eq]; exact Nat.le_add_right _ _ : (M.budget i).num.natAbs.size ≤
              ratBitSize (M.budget i)).trans
              (Finset.single_le_sum (f := fun b => ratBitSize (M.budget b))
                (fun b _ => Nat.zero_le _) (Finset.mem_univ i))
          have hu_le : ∑ j : G, (M.utility i j).den.size ≤
              ∑ b : B, ∑ j : G, ratBitSize (M.utility b j) :=
            (Finset.sum_le_sum fun j _ => by rw [ratBitSize_eq]; exact Nat.le_add_left _ _).trans
              (Finset.single_le_sum (f := fun b => ∑ j : G, ratBitSize (M.utility b j))
                (fun b _ => Nat.zero_le _) (Finset.mem_univ i))
          have hL : L = (∑ b : B, ratBitSize (M.budget b)) +
              ∑ b : B, ∑ j : G, ratBitSize (M.utility b j) := M.inputBitSize_eq
          omega
        rw [show (mInt i).natAbs = (M.budget i).num.natAbs * ∏ j : G, (M.utility i j).den by
          simp [mInt, Int.natAbs_mul]]
        exact (Nat.mul_le_mul h1 h2).trans
          (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp)
      rw [← Int.natCast_natAbs]
      exact_mod_cast hnat
    have huInt_abs : ∀ i j, |uInt i j| ≤ (Kbd : ℤ) := fun i j => by
      have hnat : (uInt i j).natAbs ≤ Kbd := by
        have h1 : (M.budget i).den ≤ 2 ^ (M.budget i).den.size := (Nat.lt_size_self _).le
        have h2 := mul_prod_erase_le_pow (M.utility i) j
        have hexp : (M.budget i).den.size + ∑ k : G, ratBitSize (M.utility i k) ≤ L := by
          have hm_le : (M.budget i).den.size ≤ ∑ b : B, ratBitSize (M.budget b) :=
            (by rw [ratBitSize_eq]; exact Nat.le_add_left _ _ : (M.budget i).den.size ≤
              ratBitSize (M.budget i)).trans
              (Finset.single_le_sum (f := fun b => ratBitSize (M.budget b))
                (fun b _ => Nat.zero_le _) (Finset.mem_univ i))
          have hu_le : ∑ k : G, ratBitSize (M.utility i k) ≤
              ∑ b : B, ∑ k : G, ratBitSize (M.utility b k) :=
            Finset.single_le_sum (f := fun b => ∑ k : G, ratBitSize (M.utility b k))
              (fun b _ => Nat.zero_le _) (Finset.mem_univ i)
          have hL : L = (∑ b : B, ratBitSize (M.budget b)) +
              ∑ b : B, ∑ k : G, ratBitSize (M.utility b k) := M.inputBitSize_eq
          omega
        rw [show (uInt i j).natAbs = (M.budget i).den *
            ((M.utility i j).num.natAbs * ∏ k ∈ Finset.univ.erase j, (M.utility i k).den) by
          simp [uInt, Int.natAbs_mul, mul_assoc]]
        exact (Nat.mul_le_mul h1 h2).trans
          (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp)
      rw [← Int.natCast_natAbs]
      exact_mod_cast hnat
    have hmuInt_abs : ∀ i j, |muInt i j| ≤ (Kbd : ℤ) := fun i j => by
      have hnat : (muInt i j).natAbs ≤ Kbd := by
        have h1 : (M.budget i).num.natAbs ≤ 2 ^ (M.budget i).num.natAbs.size :=
          (Nat.lt_size_self _).le
        have h2 := mul_prod_erase_le_pow (M.utility i) j
        have hexp : (M.budget i).num.natAbs.size + ∑ k : G, ratBitSize (M.utility i k) ≤ L := by
          have hm_le : (M.budget i).num.natAbs.size ≤ ∑ b : B, ratBitSize (M.budget b) :=
            (by rw [ratBitSize_eq]; exact Nat.le_add_right _ _ : (M.budget i).num.natAbs.size ≤
              ratBitSize (M.budget i)).trans
              (Finset.single_le_sum (f := fun b => ratBitSize (M.budget b))
                (fun b _ => Nat.zero_le _) (Finset.mem_univ i))
          have hu_le : ∑ k : G, ratBitSize (M.utility i k) ≤
              ∑ b : B, ∑ k : G, ratBitSize (M.utility b k) :=
            Finset.single_le_sum (f := fun b => ∑ k : G, ratBitSize (M.utility b k))
              (fun b _ => Nat.zero_le _) (Finset.mem_univ i)
          have hL : L = (∑ b : B, ratBitSize (M.budget b)) +
              ∑ b : B, ∑ k : G, ratBitSize (M.utility b k) := M.inputBitSize_eq
          omega
        rw [show (muInt i j).natAbs = (M.budget i).num.natAbs *
            ((M.utility i j).num.natAbs * ∏ k ∈ Finset.univ.erase j, (M.utility i k).den) by
          simp [muInt, Int.natAbs_mul, mul_assoc]]
        exact (Nat.mul_le_mul h1 h2).trans
          (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hexp)
      rw [← Int.natCast_natAbs]
      exact_mod_cast hnat
    let A : Matrix Row Var ℤ := Matrix.of fun r c =>
      match r with
      | .inl j =>
        match c with
        | .inr (.inl (i', j')) => if j' = j then 1 else 0
        | _ => 0
      | .inr (.inl (i, j)) =>
        match c with
        | .inl j' => if j' = j then muInt i j else 0
        | .inr (.inl (i', j')) => if i' = i then -uInt i j' else 0
        | .inr (.inr (.inl i')) => if i' = i then -(D i : ℤ) else 0
        | .inr (.inr (.inr (.inl (i', j')))) =>
            if i' = i ∧ j' = j ∧ xStar i j = 0 then (D i : ℤ) else 0
        | .inr (.inr (.inr (.inr _))) => 0
      | .inr (.inr (.inl i)) =>
        match c with
        | .inl _ => 0
        | .inr (.inl (i', j')) => if i' = i then uInt i j' else 0
        | .inr (.inr (.inl i')) => if i' = i then (D i : ℤ) else 0
        | .inr (.inr (.inr (.inl _))) => 0
        | .inr (.inr (.inr (.inr i'))) => if i' = i ∧ sStar i = 0 then -(D i : ℤ) else 0
      | .inr (.inr (.inr (.inl (i, j)))) =>
        match c with
        | .inr (.inl (i', j')) => if i' = i ∧ j' = j ∧ xStar i j = 0 then 1 else 0
        | _ => 0
      | .inr (.inr (.inr (.inr i))) =>
        match c with
        | .inr (.inr (.inl i')) => if i' = i ∧ sStar i = 0 then 1 else 0
        | _ => 0
    let b : Row → ℤ := fun r =>
      match r with
      | .inl _ => 1
      | .inr (.inl _) => 0
      | .inr (.inr (.inl i)) => mInt i
      | .inr (.inr (.inr (.inl _))) => 0
      | .inr (.inr (.inr (.inr _))) => 0
    have hA_bd : ∀ r c, |A r c| ≤ (Kbd : ℤ) := by
      intro r c
      have h0 : (0 : ℤ) ≤ (Kbd : ℤ) := Nat.cast_nonneg _
      have h1 : (1 : ℤ) ≤ (Kbd : ℤ) := by exact_mod_cast Nat.one_le_two_pow (n := L)
      have hD : ∀ i, |(D i : ℤ)| ≤ (Kbd : ℤ) := fun i => by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hD_le i
      rcases r with j | (⟨i, j⟩ | i | ⟨i, j⟩ | i) <;>
        rcases c with j' | (⟨i', j'⟩ | i' | ⟨i', j'⟩ | i') <;>
        simp only [A, Matrix.of_apply] <;>
        (try split_ifs) <;>
        simp only [abs_zero, abs_one, abs_neg, h0, h1, hD, huInt_abs, hmuInt_abs]
    have hb_bd : ∀ r, |b r| ≤ (Kbd : ℤ) := by
      intro r
      have h0 : (0 : ℤ) ≤ (Kbd : ℤ) := Nat.cast_nonneg _
      have h1 : (1 : ℤ) ≤ (Kbd : ℤ) := by exact_mod_cast Nat.one_le_two_pow (n := L)
      rcases r with _ | (_ | i | _ | _) <;>
        simp only [b, abs_zero, abs_one, h0, h1, hmInt_abs]
    let zStar : Var → ℝ := fun c =>
      match c with
      | .inl j => (pStar j)⁻¹
      | .inr (.inl (i, j)) => xStar i j
      | .inr (.inr (.inl i)) => sStar i
      | .inr (.inr (.inr (.inl (i, j)))) =>
          M.toArcticAuction.totalUtility xStar sStar i -
            (M.budget i : ℝ) * (M.utility i j : ℝ) * (pStar j)⁻¹
      | .inr (.inr (.inr (.inr i))) =>
          M.toArcticAuction.totalUtility xStar sStar i - (M.budget i : ℝ)
    have hzStar_nn : 0 ≤ zStar := by
      intro c
      rcases c with j | (⟨i, j⟩ | i | ⟨i, j⟩ | i)
      · exact inv_nonneg.mpr (hpStar_pos j).le
      · exact hkktStar.primal.1.1 i j
      · exact hkktStar.primal.1.2.1 i
      · dsimp only [zStar, Pi.zero_apply]
        have h5 := hkktStar.stationarity_x i j
        rw [M.toArcticAuction_budget, M.toArcticAuction_utility] at h5
        have hdiv : (M.budget i : ℝ) * (M.utility i j : ℝ) / pStar j ≤
            M.toArcticAuction.totalUtility xStar sStar i :=
          (div_le_iff₀ (hpStar_pos j)).mpr (by linarith)
        rw [div_eq_mul_inv] at hdiv
        linarith
      · dsimp only [zStar, Pi.zero_apply]
        have h := hkktStar.budget_le_totalUtility i
        rw [M.toArcticAuction_budget] at h
        linarith
    have hmul_inl : ∀ (z : Var → ℝ) (j : G),
        (A.map (Int.cast : ℤ → ℝ) *ᵥ z) (.inl j) = ∑ i : B, z (.inr (.inl (i, j))) := by
      intro z j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Var, Fintype.sum_sum_type,
        Fintype.sum_prod_type, A, Matrix.of_apply, Int.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [hj']) (by simp)]
      simp
    have hmul_row2 : ∀ (z : Var → ℝ) (i : B) (j : G),
        (A.map (Int.cast : ℤ → ℝ) *ᵥ z) (.inr (.inl (i, j))) =
          (D i : ℝ) * ((M.budget i : ℝ) * (M.utility i j : ℝ) * z (.inl j) -
            (∑ j' : G, (M.utility i j' : ℝ) * z (.inr (.inl (i, j')))) -
            z (.inr (.inr (.inl i))) +
            if xStar i j = 0 then z (.inr (.inr (.inr (.inl (i, j))))) else 0) := by
      intro z i j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Var, Fintype.sum_sum_type,
        Fintype.sum_prod_type, A, Matrix.of_apply, Int.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      have h1 : ∑ j' : G, ((if j' = j then muInt i j else 0 : ℤ) : ℝ) * z (.inl j') =
          (D i : ℝ) * (M.budget i : ℝ) * (M.utility i j : ℝ) * z (.inl j) := by
        rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [hj']) (by simp)]
        simp [hmuInt_cast]
      have h2 : ∑ i' : B, ∑ j' : G,
          ((if i' = i then -uInt i j' else 0 : ℤ) : ℝ) * z (.inr (.inl (i', j'))) =
          -(D i : ℝ) * ∑ j' : G, (M.utility i j' : ℝ) * z (.inr (.inl (i, j'))) := by
        rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [hi']) (by simp), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        simp [huInt_cast]; ring
      have h3 : ∑ i' : B, ((if i' = i then -(D i : ℤ) else 0 : ℤ) : ℝ) *
          z (.inr (.inr (.inl i'))) = -(D i : ℝ) * z (.inr (.inr (.inl i))) := by
        rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [hi']) (by simp)]
        simp
      have h4 : ∑ i' : B, ∑ j' : G,
          ((if i' = i ∧ j' = j ∧ xStar i j = 0 then (D i : ℤ) else 0 : ℤ) : ℝ) *
            z (.inr (.inr (.inr (.inl (i', j'))))) =
          (D i : ℝ) * (if xStar i j = 0 then z (.inr (.inr (.inr (.inl (i, j))))) else 0) := by
        rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
          Finset.sum_eq_single j (fun j' _ hj' => by simp [hj']) (by simp)]
        by_cases hx : xStar i j = 0 <;> simp [hx]
      rw [h1, h2, h3, h4]
      ring
    have hmul_row3 : ∀ (z : Var → ℝ) (i : B),
        (A.map (Int.cast : ℤ → ℝ) *ᵥ z) (.inr (.inr (.inl i))) =
          (D i : ℝ) * ((∑ j' : G, (M.utility i j' : ℝ) * z (.inr (.inl (i, j')))) +
            z (.inr (.inr (.inl i))) -
            if sStar i = 0 then z (.inr (.inr (.inr (.inr i)))) else 0) := by
      intro z i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Var, Fintype.sum_sum_type,
        Fintype.sum_prod_type, A, Matrix.of_apply, Int.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add]
      have h1 : ∑ i' : B, ∑ j' : G,
          ((if i' = i then uInt i j' else 0 : ℤ) : ℝ) * z (.inr (.inl (i', j'))) =
          (D i : ℝ) * ∑ j' : G, (M.utility i j' : ℝ) * z (.inr (.inl (i, j'))) := by
        rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [hi']) (by simp), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        simp [huInt_cast]; ring
      have h2 : ∑ i' : B, ((if i' = i then (D i : ℤ) else 0 : ℤ) : ℝ) *
          z (.inr (.inr (.inl i'))) = (D i : ℝ) * z (.inr (.inr (.inl i))) := by
        rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [hi']) (by simp)]
        simp
      have h3 : ∑ i' : B, ((if i' = i ∧ sStar i = 0 then -(D i : ℤ) else 0 : ℤ) : ℝ) *
          z (.inr (.inr (.inr (.inr i')))) =
          -(D i : ℝ) * (if sStar i = 0 then z (.inr (.inr (.inr (.inr i)))) else 0) := by
        rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [hi']) (by simp)]
        by_cases hs : sStar i = 0 <;> simp [hs]
      rw [h1, h2, h3]
      ring
    have hmul_row4 : ∀ (z : Var → ℝ) (i : B) (j : G),
        (A.map (Int.cast : ℤ → ℝ) *ᵥ z) (.inr (.inr (.inr (.inl (i, j))))) =
          if xStar i j = 0 then z (.inr (.inl (i, j))) else 0 := by
      intro z i j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Var, Fintype.sum_sum_type,
        Fintype.sum_prod_type, A, Matrix.of_apply, Int.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, add_zero]
      rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [hi']) (by simp),
        Finset.sum_eq_single j (fun j' _ hj' => by simp [hj']) (by simp)]
      by_cases hx : xStar i j = 0 <;> simp [hx]
    have hmul_row5 : ∀ (z : Var → ℝ) (i : B),
        (A.map (Int.cast : ℤ → ℝ) *ᵥ z) (.inr (.inr (.inr (.inr i)))) =
          if sStar i = 0 then z (.inr (.inr (.inl i))) else 0 := by
      intro z i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Var, Fintype.sum_sum_type,
        A, Matrix.of_apply, Int.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, add_zero]
      rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [hi']) (by simp)]
      by_cases hs : sStar i = 0 <;> simp [hs]
    have hAzStar : A.map (Int.cast : ℤ → ℝ) *ᵥ zStar = fun r => (b r : ℝ) := by
      funext r
      rcases r with j | (⟨i, j⟩ | i | ⟨i, j⟩ | i)
      · rw [hmul_inl]
        simpa [zStar, b] using heqStar.goods_clear j
      · rw [hmul_row2]
        simp only [zStar, b, Int.cast_zero]
        split_ifs with hx0
        · simp only [ArcticAuction.totalUtility_eq_sum, M.toArcticAuction_utility]
          ring
        · have hxpos : 0 < xStar i j := lt_of_le_of_ne (hkktStar.primal.1.1 i j) (Ne.symm hx0)
          have h6 := hkktStar.slackness_x i j hxpos
          rw [M.toArcticAuction_budget, M.toArcticAuction_utility] at h6
          have h6' : (M.budget i : ℝ) * (M.utility i j : ℝ) * (pStar j)⁻¹ =
              M.toArcticAuction.totalUtility xStar sStar i := by
            rw [← div_eq_mul_inv, div_eq_iff (hpStar_pos j).ne']
            linarith
          simp only [h6', ArcticAuction.totalUtility_eq_sum, M.toArcticAuction_utility]
          ring
      · rw [hmul_row3]
        simp only [zStar, b, hmInt_cast]
        split_ifs with hs0
        · simp only [ArcticAuction.totalUtility_eq_sum, M.toArcticAuction_utility]
          ring
        · have hspos : 0 < sStar i := lt_of_le_of_ne (hkktStar.primal.1.2.1 i) (Ne.symm hs0)
          have h8 := hkktStar.slackness_s i hspos
          rw [M.toArcticAuction_budget] at h8
          have hU : M.toArcticAuction.totalUtility xStar sStar i = (M.budget i : ℝ) :=
            ((div_eq_one_iff_eq (hkktStar.primal.2 i).ne').mp h8.symm).symm
          have hU' : (∑ j' : G, (M.utility i j' : ℝ) * xStar i j') + sStar i =
              M.toArcticAuction.totalUtility xStar sStar i := by
            simp only [ArcticAuction.totalUtility_eq_sum, M.toArcticAuction_utility]
          rw [hU', hU]
          ring
      · rw [hmul_row4]; simp only [zStar, b, Int.cast_zero]; split_ifs with h <;> simp [h]
      · rw [hmul_row5]; simp only [zStar, b, Int.cast_zero]; split_ifs with h <;> simp [h]
    obtain ⟨d, pint, hd_pos, hpint_nn, hApint, hd_le, hpint_le⟩ :=
      Matrix.exists_int_nonneg_mulVec_eq hA_bd hb_bd hzStar_nn hAzStar
    have hdR_pos : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd_pos
    let zQ : Var → ℚ := fun c => (pint c : ℚ) / (d : ℚ)
    let zR : Var → ℝ := fun c => (zQ c : ℝ)
    have hzR_nn : ∀ c, 0 ≤ zR c := fun c => by
      dsimp only [zR, zQ]
      have hp0 : (0 : ℚ) ≤ (pint c : ℚ) := by exact_mod_cast hpint_nn c
      have hd0 : (0 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd_pos.le
      exact Rat.cast_nonneg.mpr (div_nonneg hp0 hd0)
    have hAzR : A.map (Int.cast : ℤ → ℝ) *ᵥ zR = fun r => (b r : ℝ) := by
      funext r
      have h1 : (A *ᵥ pint) r = d * b r := congrFun hApint r
      have h2 : ((A *ᵥ pint) r : ℝ) = (d : ℝ) * (b r : ℝ) := by exact_mod_cast h1
      have h3 : (d : ℝ) * (A.map (Int.cast : ℤ → ℝ) *ᵥ zR) r = ((A *ᵥ pint) r : ℝ) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
          Finset.mul_sum, zR, zQ, Rat.cast_div, Rat.cast_intCast]
        refine Finset.sum_congr rfl fun c _ => ?_
        field_simp [hdR_pos.ne']
      exact mul_left_cancel₀ hdR_pos.ne' (h3.trans h2)
    let xQ : B → G → ℚ := fun i j => zQ (.inr (.inl (i, j)))
    let sQ : B → ℚ := fun i => zQ (.inr (.inr (.inl i)))
    let qQ : G → ℚ := fun j => zQ (.inl j)
    let xR : B → G → ℝ := fun i j => (xQ i j : ℝ)
    let sR : B → ℝ := fun i => (sQ i : ℝ)
    have hxR_clear : ∀ j : G, ∑ i : B, xR i j = 1 := fun j => by
      have h := congrFun hAzR (.inl j)
      rw [hmul_inl] at h
      simpa [b, xR, xQ, zR] using h
    have hU_ge_m : ∀ i : B, (M.budget i : ℝ) ≤ M.toArcticAuction.totalUtility xR sR i := fun i => by
      have h := congrFun hAzR (.inr (.inr (.inl i)))
      rw [hmul_row3] at h
      simp only [b, hmInt_cast] at h
      have hDne : (D i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_pos i).ne'
      have hcancel : (∑ j' : G, (M.utility i j' : ℝ) * zR (.inr (.inl (i, j')))) +
          zR (.inr (.inr (.inl i))) -
          (if sStar i = 0 then zR (.inr (.inr (.inr (.inr i)))) else 0) = (M.budget i : ℝ) :=
        mul_left_cancel₀ hDne h
      have hslack : 0 ≤ if sStar i = 0 then zR (.inr (.inr (.inr (.inr i)))) else 0 := by
        split_ifs; exacts [hzR_nn _, le_rfl]
      have hU_eq : M.toArcticAuction.totalUtility xR sR i =
          (∑ j' : G, (M.utility i j' : ℝ) * zR (.inr (.inl (i, j')))) +
            zR (.inr (.inr (.inl i))) := by
        simp [ArcticAuction.totalUtility_eq_sum, xR, xQ, sR, sQ, zR]
      linarith
    have hU_pos : ∀ i : B, 0 < M.toArcticAuction.totalUtility xR sR i := fun i => by
      have hm := hnd.budget_pos i
      rw [M.toArcticAuction_budget] at hm
      exact hm.trans_le (hU_ge_m i)
    have hq_pos : ∀ j : G, 0 < (qQ j : ℝ) := by
      intro j
      obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
        (f := fun _ => (0 : ℝ)) (g := fun i => xR i j) (by simp [hxR_clear j])
      have hxStar_ne : xStar i j ≠ 0 := by
        intro hx0
        have h := congrFun hAzR (.inr (.inr (.inr (.inl (i, j)))))
        rw [hmul_row4, ite_eq_left hx0] at h
        have : xR i j = 0 := by simpa [b, xR, xQ, zR] using h
        linarith
      have h := congrFun hAzR (.inr (.inl (i, j)))
      rw [hmul_row2, ite_eq_right hxStar_ne, add_zero] at h
      simp only [b, Int.cast_zero] at h
      have hDne : (D i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_pos i).ne'
      have heq0 : (M.budget i : ℝ) * (M.utility i j : ℝ) * (qQ j : ℝ) -
          M.toArcticAuction.totalUtility xR sR i = 0 := by
        have h1 := (mul_eq_zero.mp h).resolve_left hDne
        simp only [ArcticAuction.totalUtility_eq_sum, M.toArcticAuction_utility, xR, xQ, sR, sQ,
          zR, qQ] at h1 ⊢
        linarith
      have hprod_pos : 0 < ((M.budget i : ℝ) * (M.utility i j : ℝ)) * (qQ j : ℝ) := by
        linarith [hU_pos i]
      have hmu_nn : 0 ≤ (M.budget i : ℝ) * (M.utility i j : ℝ) :=
        mul_nonneg (Rat.cast_nonneg.mpr (M.budget_nonneg i))
          (Rat.cast_nonneg.mpr (M.utility_nonneg i j))
      exact pos_of_mul_pos_right hprod_pos hmu_nn
    have hqQ_ne : ∀ j : G, qQ j ≠ 0 := fun j h => (hq_pos j).ne' (by simp [h])
    let r : ArcticRatSolution B G :=
      { x := xQ
        s := sQ
        p := fun j => (qQ j)⁻¹
        lam := 1 }
    have hkkt_r : M.toArcticAuction.IsArcticKKT r.toReal.x r.toReal.s r.toReal.p r.toReal.lam := by
      refine ⟨⟨⟨fun i j => hzR_nn _, fun i => hzR_nn _, fun j => (hxR_clear j).le⟩, hU_pos⟩,
        fun j => by
          change 0 ≤ (((qQ j)⁻¹ : ℚ) : ℝ)
          rw [Rat.cast_inv]; exact inv_nonneg.mpr (hq_pos j).le,
        fun j _ => hxR_clear j, by simp [r, ArcticRatSolution.toReal],
        fun _ => by simp [r, ArcticRatSolution.toReal], ?_, ?_, ?_, ?_⟩
      · intro i j
        have h := congrFun hAzR (.inr (.inl (i, j)))
        rw [hmul_row2] at h
        simp only [b, Int.cast_zero] at h
        have hDne : (D i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_pos i).ne'
        have h1 := (mul_eq_zero.mp h).resolve_left hDne
        have hslack : 0 ≤ if xStar i j = 0 then zR (.inr (.inr (.inr (.inl (i, j))))) else 0 := by
          split_ifs; exacts [hzR_nn _, le_rfl]
        have hle : (M.budget i : ℝ) * (M.utility i j : ℝ) * (qQ j : ℝ) ≤
            M.toArcticAuction.totalUtility xR sR i := by
          simp only [ArcticAuction.totalUtility_eq_sum, M.toArcticAuction_utility,
            xR, xQ, sR, sQ, zR, qQ] at h1 ⊢
          linarith
        rw [M.toArcticAuction_budget, M.toArcticAuction_utility]
        change (M.budget i : ℝ) * (M.utility i j : ℝ) ≤
          (((qQ j)⁻¹ : ℚ) : ℝ) * M.toArcticAuction.totalUtility xR sR i
        rw [Rat.cast_inv, inv_mul_eq_div, le_div_iff₀ (hq_pos j)]
        exact hle
      · intro i j hxij
        have hxStar_ne : xStar i j ≠ 0 := by
          intro hx0
          have h := congrFun hAzR (.inr (.inr (.inr (.inl (i, j)))))
          rw [hmul_row4, ite_eq_left hx0] at h
          have : r.toReal.x i j = 0 := by simpa [b, r, ArcticRatSolution.toReal, xQ, zR] using h
          linarith
        have h := congrFun hAzR (.inr (.inl (i, j)))
        rw [hmul_row2, ite_eq_right hxStar_ne, add_zero] at h
        simp only [b, Int.cast_zero] at h
        have hDne : (D i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_pos i).ne'
        have h1 := (mul_eq_zero.mp h).resolve_left hDne
        have heq : (M.budget i : ℝ) * (M.utility i j : ℝ) * (qQ j : ℝ) =
            M.toArcticAuction.totalUtility xR sR i := by
          simp only [ArcticAuction.totalUtility_eq_sum, M.toArcticAuction_utility,
            xR, xQ, sR, sQ, zR, qQ] at h1 ⊢
          linarith
        rw [M.toArcticAuction_budget, M.toArcticAuction_utility]
        change (M.budget i : ℝ) * (M.utility i j : ℝ) =
          (((qQ j)⁻¹ : ℚ) : ℝ) * M.toArcticAuction.totalUtility xR sR i
        rw [Rat.cast_inv, inv_mul_eq_div, eq_div_iff (hq_pos j).ne']
        exact heq
      · intro i
        simp only [r, ArcticRatSolution.toReal, Rat.cast_one, M.toArcticAuction_budget]
        exact (div_le_one (hU_pos i)).mpr (hU_ge_m i)
      · intro i hsi
        have hsStar_ne : sStar i ≠ 0 := by
          intro hs0
          have h := congrFun hAzR (.inr (.inr (.inr (.inr i))))
          rw [hmul_row5, ite_eq_left hs0] at h
          have : r.toReal.s i = 0 := by simpa [b, r, ArcticRatSolution.toReal, sQ, zR] using h
          linarith
        have h := congrFun hAzR (.inr (.inr (.inl i)))
        rw [hmul_row3, ite_eq_right hsStar_ne, sub_zero] at h
        simp only [b, hmInt_cast] at h
        have hDne : (D i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_pos i).ne'
        have hUeq : M.toArcticAuction.totalUtility xR sR i = (M.budget i : ℝ) := by
          have h1 := mul_left_cancel₀ hDne h
          simpa [ArcticAuction.totalUtility_eq_sum, M.toArcticAuction_utility,
            xR, xQ, sR, sQ, zR] using h1
        simp only [r, ArcticRatSolution.toReal, Rat.cast_one, M.toArcticAuction_budget]
        have hm := hnd.budget_pos i
        rw [M.toArcticAuction_budget] at hm
        change (1 : ℝ) = (M.budget i : ℝ) / M.toArcticAuction.totalUtility xR sR i
        rw [hUeq, div_self hm.ne']
    set nV : ℕ := Fintype.card Var
    set nR : ℕ := Fintype.card Row
    have hn_le : Fintype.card B ≤ L := M.card_buyers_le_inputBitSize
    have hnm_le : Fintype.card B * Fintype.card G ≤ L := M.card_pairs_le_inputBitSize
    have hm_le : Fintype.card G ≤ L := by
      have hBpos : 1 ≤ Fintype.card B := Fintype.card_pos
      calc Fintype.card G = 1 * Fintype.card G := (one_mul _).symm
        _ ≤ Fintype.card B * Fintype.card G := Nat.mul_le_mul_right _ hBpos
        _ ≤ L := hnm_le
    have hnV_eq : nV = Fintype.card G + 2 * (Fintype.card B * Fintype.card G) +
        2 * Fintype.card B := by
      simp only [nV, Var, Fintype.card_sum, Fintype.card_prod]; ring
    have hnR_eq : nR = nV := by
      simp only [nR, nV, Row, Var]
    have hnV_le : nV ≤ 5 * L := by omega
    set N : ℕ := nV.factorial * (nR * Kbd ^ 2 + 1) ^ nV
    have hN_size : N.size ≤ 65 * (L + 1) ^ 2 := by
      simpa only [N, hnR_eq, Kbd] using size_bound_aux hnV_le
    have hcoord_bd : ∀ c : Var, ratBitSize (zQ c) ≤ 2 * N.size := by
      intro c
      dsimp only [zQ]
      have h1 := ratBitSize_div_le (pint c) d hd_pos.ne'
      have hp_nat : (pint c).natAbs ≤ N := by
        have hnn := hpint_nn c
        have hle := hpint_le c
        have : ((pint c).natAbs : ℤ) = pint c := Int.natAbs_of_nonneg hnn
        omega
      have hd_nat : d.natAbs ≤ N := by
        have : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd_pos.le
        omega
      have hs1 := Nat.size_le_size hp_nat
      have hs2 := Nat.size_le_size hd_nat
      omega
    have hbit : r.bitSize ≤ 1000 * (L + 1) ^ 3 := by
      unfold ArcticRatSolution.bitSize
      have hx_sum : ∑ i : B, ∑ j : G, ratBitSize (r.x i j) ≤
          (Fintype.card B * Fintype.card G) * (2 * N.size) := by
        calc ∑ i : B, ∑ j : G, ratBitSize (r.x i j)
            ≤ ∑ _i : B, ∑ _j : G, (2 * N.size) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcoord_bd _
          _ = (Fintype.card B * Fintype.card G) * (2 * N.size) := by simp [mul_assoc]
      have hs_sum : ∑ i : B, ratBitSize (r.s i) ≤ Fintype.card B * (2 * N.size) := by
        calc ∑ i : B, ratBitSize (r.s i)
            ≤ ∑ _i : B, (2 * N.size) := Finset.sum_le_sum fun i _ => hcoord_bd _
          _ = Fintype.card B * (2 * N.size) := by simp
      have hp_sum : ∑ j : G, ratBitSize (r.p j) ≤ Fintype.card G * (2 * N.size) := by
        calc ∑ j : G, ratBitSize (r.p j)
            ≤ ∑ _j : G, (2 * N.size) :=
              Finset.sum_le_sum fun j _ => by
                change ratBitSize (qQ j)⁻¹ ≤ _
                rw [ratBitSize_inv (hqQ_ne j)]
                exact hcoord_bd _
          _ = Fintype.card G * (2 * N.size) := by simp
      have hlam_bd : ratBitSize r.lam = 2 := ratBitSize_one
      have hbound := bitSize_bound_aux hnm_le hn_le hm_le hN_size
      omega
    exact ⟨r, hkkt_r, hbit⟩
  · have : IsEmpty B := not_nonempty_iff.mp hB
    have : IsEmpty G := ⟨fun j => isEmptyElim (hnd.good_desired j).choose⟩
    refine ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, 1⟩, ?_, ?_⟩
    · exact ⟨⟨⟨isEmptyElim, isEmptyElim, isEmptyElim⟩, isEmptyElim⟩,
        isEmptyElim, isEmptyElim, by simp [ArcticRatSolution.toReal], fun h => by simp at h,
        isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
    · simp only [ArcticRatSolution.bitSize, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
        ratBitSize_one]
      have h1 : 1 ≤ (L + 1) ^ 3 := one_le_pow₀ (by omega)
      omega

/-- **Theorem 2** (`thm.RCP`): Convex program `(1)` (`eq.arctic`) is a Rational Convex Program
(Definition 3, `def.RCP`) over all non-degenerate rational Arctic Auctions on finite buyer/good
types `Fin n` and `Fin m`. -/
theorem arcticConvexProgram_isRCP :
    IsRationalConvexProgram
      (Inst := Σ n m : ℕ, {M : RatArcticAuction (Fin n) (Fin m) //
        M.toArcticAuction.IsNonDegenerate})
      (fun inst => inst.2.2.1.inputBitSize)
      (fun inst => ArcticRealSolution (Fin inst.1) (Fin inst.2.1))
      (fun inst => ArcticRatSolution (Fin inst.1) (Fin inst.2.1))
      (fun _ r => r.toReal)
      (fun _ r => r.bitSize)
      (fun inst v => inst.2.2.1.toArcticAuction.IsArcticKKT v.x v.s v.p v.lam) := by
  refine ⟨1000, 3, fun ⟨n, m, ⟨M, hnd⟩⟩ _ => ?_⟩
  exact M.exists_rat_isArcticKKT hnd

end TheoremRCP

/-! ### Spanning-tree denominator bounds for integer-input Arctic Auction equilibria -/

section IntegerDenominatorBounds

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Growing-tree ratio lemma: on any finite nonempty set `S` rooted at `j₀` where every cut
`(A, S \ A)` with `j₀ ∈ A` crosses a positive integer ratio bounded by `U ≥ 1`, all values
`f j / f j₀` (`j ∈ S`) share a single positive integer common denominator `D ≤ U ^ (|S| - 1)`
with integer numerators `1 ≤ c j ≤ U ^ (|S| - 1)`. -/
theorem exists_tree_ratios_of_connected {G : Type*} [DecidableEq G]
    (S : Finset G) (j₀ : G) (hj₀ : j₀ ∈ S) (f : G → ℝ) (U : ℕ)
    (hconn : ∀ A : Finset G, j₀ ∈ A → A ⊂ S →
      ∃ u ∈ A, ∃ v ∈ S \ A, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ U ∧ 1 ≤ b ∧ b ≤ U ∧
        f v * (b : ℝ) = f u * (a : ℝ)) :
    ∃ (D : ℕ) (c : G → ℕ),
      1 ≤ D ∧ D ≤ U ^ (S.card - 1) ∧
      (∀ j ∈ S, 1 ≤ c j ∧ c j ≤ U ^ (S.card - 1)) ∧
      (∀ j ∈ S, f j * (D : ℝ) = f j₀ * (c j : ℝ)) := by
  have hstep : ∀ k : ℕ, k ≤ S.card - 1 →
      ∃ A : Finset G, j₀ ∈ A ∧ A ⊆ S ∧ A.card = k + 1 ∧
        ∃ (D : ℕ) (c : G → ℕ),
          1 ≤ D ∧ D ≤ U ^ k ∧
          (∀ j ∈ A, 1 ≤ c j ∧ c j ≤ U ^ k) ∧
          (∀ j ∈ A, f j * (D : ℝ) = f j₀ * (c j : ℝ)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨{j₀}, Finset.mem_singleton_self j₀, Finset.singleton_subset_iff.mpr hj₀,
        Finset.card_singleton j₀, 1, fun _ => 1, le_rfl, by simp,
        fun _ _ => ⟨le_rfl, by simp⟩, fun j hj => by rw [Finset.mem_singleton.mp hj]⟩
    | succ k ih =>
      obtain ⟨A, hj₀A, hAS, hcard, D, c, hD1, hDU, hc, hratio⟩ := ih (by omega)
      have hssub : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hAS, fun h => by
        have := congrArg Finset.card h; omega⟩
      obtain ⟨u, huA, v, hvSA, a, b, ha1, haU, hb1, hbU, hfv⟩ := hconn A hj₀A hssub
      obtain ⟨hvS, hvA⟩ := Finset.mem_sdiff.mp hvSA
      refine ⟨insert v A, Finset.mem_insert_of_mem hj₀A, Finset.insert_subset hvS hAS,
        by rw [Finset.card_insert_of_notMem hvA, hcard], D * b,
        fun j => if j = v then c u * a else c j * b,
        Nat.mul_pos hD1 hb1,
        by rw [pow_succ]; exact Nat.mul_le_mul hDU hbU, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with hjv | hjA
        · subst hjv
          simp only [↓reduceIte]
          exact ⟨Nat.mul_pos (hc u huA).1 ha1,
            by rw [pow_succ]; exact Nat.mul_le_mul (hc u huA).2 haU⟩
        · have hne : j ≠ v := fun h => hvA (h ▸ hjA)
          simp only [hne, ↓reduceIte]
          exact ⟨Nat.mul_pos (hc j hjA).1 hb1,
            by rw [pow_succ]; exact Nat.mul_le_mul (hc j hjA).2 hbU⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with hjv | hjA
        · subst hjv
          simp only [↓reduceIte, Nat.cast_mul]
          calc f j * ((D : ℝ) * (b : ℝ))
              = (f j * (b : ℝ)) * (D : ℝ) := by ring
            _ = (f u * (a : ℝ)) * (D : ℝ) := by rw [hfv]
            _ = (f u * (D : ℝ)) * (a : ℝ) := by ring
            _ = (f j₀ * (c u : ℝ)) * (a : ℝ) := by rw [hratio u huA]
            _ = f j₀ * ((c u : ℝ) * (a : ℝ)) := by ring
        · have hne : j ≠ v := fun h => hvA (h ▸ hjA)
          simp only [hne, ↓reduceIte, Nat.cast_mul]
          calc f j * ((D : ℝ) * (b : ℝ))
              = (f j * (D : ℝ)) * (b : ℝ) := by ring
            _ = (f j₀ * (c j : ℝ)) * (b : ℝ) := by rw [hratio j hjA]
            _ = f j₀ * ((c j : ℝ) * (b : ℝ)) := by ring
  obtain ⟨A, -, hAS, hcard, D, c, hD1, hDU, hc, hratio⟩ := hstep (S.card - 1) le_rfl
  have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j₀, hj₀⟩
  have hAeq : A = S := Finset.eq_of_subset_of_card_le hAS (by omega)
  subst hAeq
  exact ⟨D, c, hD1, hDU, hc, hratio⟩

/-- For an integer-input non-degenerate Arctic Auction (`m_i ∈ ℕ`, `u_{ij} ∈ ℕ` with `u_{ij} ≤ U`,
`1 ≤ U`), every equilibrium price `p*_j` is a positive rational number whose denominator is at
most `m * U ^ (m - 1)`. -/
theorem exists_int_equilibrium_price_denom {M : ArcticAuction B G}
    (hnd : M.IsNonDegenerate) {mNat : B → ℕ} {uNat : B → G → ℕ} {U : ℕ} (hU : 1 ≤ U)
    (hm : ∀ i : B, M.budget i = (mNat i : ℝ))
    (hu : ∀ i : B, ∀ j : G, M.utility i j = (uNat i j : ℝ))
    (huU : ∀ i : B, ∀ j : G, uNat i j ≤ U)
    {x : B → G → ℝ} {s : B → ℝ} {p : G → ℝ} (heq : M.IsEquilibrium x s p)
    (j₀ : G) :
    ∃ num den : ℕ, 0 < num ∧ 0 < den ∧
      den ≤ Fintype.card G * U ^ (Fintype.card G - 1) ∧
      p j₀ = (num : ℝ) / (den : ℝ) := by
  classical
  have hfacts := heq.facts hnd.budget_pos
  have hx_nn : ∀ i j, 0 ≤ x i j := fun i => (heq.buyer_opt i).1.1
  have hs_nn : ∀ i, 0 ≤ s i := fun i => (heq.buyer_opt i).1.2.1
  -- Active allocation adjacency on goods: `j₁` and `j₂` share a buyer `i` with `x i j₁ > 0` and
  -- `x i j₂ > 0`.
  let adjG : G → G → Prop := fun j₁ j₂ => ∃ i : B, 0 < x i j₁ ∧ 0 < x i j₂
  let R : G → G → Prop := Relation.ReflTransGen adjG
  let S : Finset G := Finset.univ.filter (fun j => R j₀ j)
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hScard_le : S.card ≤ Fintype.card G := Finset.card_le_univ S
  have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j₀, hj₀S⟩
  have hm_ge1 : 1 ≤ Fintype.card G := hSpos.trans hScard_le
  -- Every positive-allocation edge `(i, j)` has `uNat i j ≥ 1`.
  have hu_pos_of_x : ∀ i j, 0 < x i j → 1 ≤ uNat i j := by
    intro i j hxij
    obtain ⟨hmbpb, -, hge1⟩ := hfacts.1 i j hxij
    have hdiv : 1 ≤ M.utility i j / p j := by
      rw [← M.bangPerBuck_eq, hmbpb]; exact hge1
    have hupos : 0 < (uNat i j : ℝ) := by
      rw [← hu i j]
      have := (le_div_iff₀ (heq.price_pos j)).mp hdiv
      linarith [heq.price_pos j]
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hupos)
  -- Ratio across an `adjG` step.
  have hratio_adj : ∀ {u v : G}, adjG u v →
      ∃ a b : ℕ, 1 ≤ a ∧ a ≤ U ∧ 1 ≤ b ∧ b ≤ U ∧ p v * (b : ℝ) = p u * (a : ℝ) := by
    rintro u v ⟨i, hxu, hxv⟩
    have hu1 := hu_pos_of_x i u hxu
    have hv1 := hu_pos_of_x i v hxv
    have hmu := (hfacts.1 i u hxu).1
    have hmv := (hfacts.1 i v hxv).1
    have heq_bpb : M.utility i u / p u = M.utility i v / p v := by
      rw [← M.bangPerBuck_eq, ← M.bangPerBuck_eq, hmu, hmv]
    rw [hu i u, hu i v, div_eq_div_iff (heq.price_pos u).ne' (heq.price_pos v).ne'] at heq_bpb
    exact ⟨uNat i v, uNat i u, hv1, huU i v, hu1, huU i u, by linarith⟩
  -- `S` is cut-connected under `adjG`.
  have hconn : ∀ A : Finset G, j₀ ∈ A → A ⊂ S →
      ∃ u ∈ A, ∃ v ∈ S \ A, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ U ∧ 1 ≤ b ∧ b ≤ U ∧
        p v * (b : ℝ) = p u * (a : ℝ) := by
    intro A hj₀A hAS
    obtain ⟨w, hwS, hwA⟩ := Finset.exists_of_ssubset hAS
    have hwR : R j₀ w := (Finset.mem_filter.mp hwS).2
    -- Walk along the chain `j₀ →* w` to find the first step exiting `A`.
    suffices ∀ z : G, R j₀ z → z ∉ A →
        ∃ u ∈ A, ∃ v ∈ S \ A, adjG u v by
      obtain ⟨u, huA, v, hvSA, hadj⟩ := this w hwR hwA
      exact ⟨u, huA, v, hvSA, hratio_adj hadj⟩
    intro z hz
    induction hz with
    | refl => intro h; exact absurd hj₀A h
    | @tail y z hR_y hyz ih =>
      intro hzA
      by_cases hyA : y ∈ A
      · refine ⟨y, hyA, z, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hR_y hyz⟩, hzA⟩, hyz⟩
      · exact ih hyA
  obtain ⟨D, c, hD1, hDU, hc, hratio⟩ :=
    exists_tree_ratios_of_connected S j₀ hj₀S p U hconn
  -- Buyers active on `S`.
  let T : Finset B := Finset.univ.filter (fun i => ∃ j ∈ S, 0 < x i j)
  -- Any buyer `i ∈ T` buys ONLY goods in `S`.
  have hT_closed : ∀ i ∈ T, ∀ j : G, 0 < x i j → j ∈ S := by
    intro i hiT j hxij
    obtain ⟨j₁, hj₁S, hxij₁⟩ := (Finset.mem_filter.mp hiT).2
    have hR1 : R j₀ j₁ := (Finset.mem_filter.mp hj₁S).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Relation.ReflTransGen.tail hR1 ⟨i, hxij₁, hxij⟩⟩
  -- Any good `j ∈ S` is bought ONLY by buyers in `T`.
  have hS_closed : ∀ j ∈ S, ∀ i : B, 0 < x i j → i ∈ T := fun j hjS i hxij =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hjS, hxij⟩
  by_cases hret : ∃ i ∈ T, 0 < s i
  · -- Case A: some buyer `i ∈ T` has positive returned money `s i > 0`, so `α_i = 1` and
    -- `p j₁ = uNat i j₁` for a good `j₁ ∈ S` bought by `i`.
    obtain ⟨i, hiT, hsi⟩ := hret
    obtain ⟨j₁, hj₁S, hxij₁⟩ := (Finset.mem_filter.mp hiT).2
    have hα1 : M.mbpb p i = 1 := (hfacts.2.1 i hsi ⟨j₁, hxij₁⟩).1
    have hmbpb1 : M.utility i j₁ / p j₁ = 1 := by
      rw [← M.bangPerBuck_eq, (hfacts.1 i j₁ hxij₁).1, hα1]
    have hpj₁ : p j₁ = (uNat i j₁ : ℝ) := by
      have := (div_eq_one_iff_eq (heq.price_pos j₁).ne').mp hmbpb1
      rw [← this, hu i j₁]
    have hcj₁ : 1 ≤ c j₁ ∧ c j₁ ≤ U ^ (S.card - 1) := hc j₁ hj₁S
    have hr := hratio j₁ hj₁S
    rw [hpj₁] at hr
    have hu1 : 1 ≤ uNat i j₁ := hu_pos_of_x i j₁ hxij₁
    have hden_le : c j₁ ≤ Fintype.card G * U ^ (Fintype.card G - 1) := by
      have hpow : U ^ (S.card - 1) ≤ U ^ (Fintype.card G - 1) :=
        Nat.pow_le_pow_right hU (by omega)
      calc c j₁ ≤ U ^ (S.card - 1) := hcj₁.2
        _ ≤ U ^ (Fintype.card G - 1) := hpow
        _ = 1 * U ^ (Fintype.card G - 1) := (one_mul _).symm
        _ ≤ Fintype.card G * U ^ (Fintype.card G - 1) := Nat.mul_le_mul_right _ hm_ge1
    refine ⟨uNat i j₁ * D, c j₁, Nat.mul_pos hu1 hD1, hcj₁.1, hden_le, ?_⟩
    rw [Nat.cast_mul, eq_div_iff (Nat.cast_ne_zero.mpr (by omega))]
    linarith
  · -- Case B: every buyer `i ∈ T` has `s i = 0`, so `∑_{j ∈ S} p j = ∑_{i ∈ T} mNat i`.
    push Not at hret
    have hs0 : ∀ i ∈ T, s i = 0 := fun i hi => le_antisymm (hret i hi) (hs_nn i)
    have hsum_p : ∑ j ∈ S, p j = ∑ i ∈ T, (mNat i : ℝ) := by
      have hL : ∑ j ∈ S, p j = ∑ j ∈ S, ∑ i ∈ T, p j * x i j := by
        refine Finset.sum_congr rfl fun j hjS => ?_
        have hclear : ∑ i ∈ T, x i j = 1 := by
          rw [← heq.goods_clear j]
          refine Finset.sum_subset (Finset.subset_univ T) fun i _ hiT => ?_
          by_contra hx0
          exact hiT (hS_closed j hjS i (lt_of_le_of_ne (hx_nn i j) (Ne.symm hx0)))
        rw [← Finset.mul_sum, hclear, mul_one]
      have hR : ∑ i ∈ T, (mNat i : ℝ) = ∑ i ∈ T, ∑ j ∈ S, p j * x i j := by
        refine Finset.sum_congr rfl fun i hiT => ?_
        have hmclear := heq.money_clear i
        rw [ArcticAuction.bundleWorth_eq_sum, hs0 i hiT, add_zero, hm i] at hmclear
        rw [← hmclear]
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS => ?_
        have hx0 : x i j = 0 := by
          by_contra hne
          exact hjS (hT_closed i hiT j (lt_of_le_of_ne (hx_nn i j) (Ne.symm hne)))
        simp [hx0]
      rw [hL, hR, Finset.sum_comm]
    set M_T : ℕ := ∑ i ∈ T, mNat i
    set C_S : ℕ := ∑ j ∈ S, c j
    have hC_pos : 0 < C_S :=
      lt_of_lt_of_le (hc j₀ hj₀S).1
        (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hj₀S)
    have hC_le : C_S ≤ Fintype.card G * U ^ (Fintype.card G - 1) := by
      have h1 : C_S ≤ S.card * U ^ (S.card - 1) := by
        calc ∑ j ∈ S, c j ≤ ∑ _j ∈ S, U ^ (S.card - 1) :=
              Finset.sum_le_sum fun j hj => (hc j hj).2
          _ = S.card * U ^ (S.card - 1) := by simp
      exact h1.trans (Nat.mul_le_mul hScard_le (Nat.pow_le_pow_right hU (by omega)))
    have hmul_sum : p j₀ * (C_S : ℝ) = (M_T : ℝ) * (D : ℝ) := by
      have h1 : (∑ j ∈ S, p j) * (D : ℝ) = p j₀ * (C_S : ℝ) := by
        rw [Finset.sum_mul]
        calc ∑ j ∈ S, p j * (D : ℝ)
            = ∑ j ∈ S, p j₀ * (c j : ℝ) := Finset.sum_congr rfl fun j hj => hratio j hj
          _ = p j₀ * ∑ j ∈ S, (c j : ℝ) := (Finset.mul_sum _ _ _).symm
          _ = p j₀ * (C_S : ℝ) := by simp [C_S]
      rw [← h1, hsum_p]
      simp [M_T]
    have hMT_pos : 0 < M_T := by
      have hp_sum_pos : 0 < (M_T : ℝ) * (D : ℝ) := by
        rw [← hmul_sum]
        exact mul_pos (heq.price_pos j₀) (Nat.cast_pos.mpr hC_pos)
      have hMT_Rpos : (0 : ℝ) < (M_T : ℝ) :=
        pos_of_mul_pos_left hp_sum_pos (Nat.cast_nonneg D)
      exact Nat.cast_pos.mp hMT_Rpos
    refine ⟨M_T * D, C_S, Nat.mul_pos hMT_pos hD1, hC_pos, hC_le, ?_⟩
    rw [Nat.cast_mul, eq_div_iff (Nat.cast_ne_zero.mpr hC_pos.ne')]
    exact hmul_sum

/-- For an integer-input non-degenerate Arctic Auction with utilities bounded by `U ≥ 1`,
if a nonempty subset `S ⊆ G` is connected in the equilibrium mbpb graph (adjacent goods share a
buyer for whom both are positive-utility mbpb goods at `p*`), then `∑ j ∈ S, p* j` is a rational
number with positive integer denominator `≤ m * U ^ (2 * m - 2)`. -/
theorem exists_connected_sum_denom [DecidableEq G] {M : ArcticAuction B G}
    (hnd : M.IsNonDegenerate) {mNat : B → ℕ} {uNat : B → G → ℕ} {U : ℕ} (hU : 1 ≤ U)
    (hm : ∀ i : B, M.budget i = (mNat i : ℝ))
    (hu : ∀ i : B, ∀ j : G, M.utility i j = (uNat i j : ℝ))
    (huU : ∀ i : B, ∀ j : G, uNat i j ≤ U)
    {x : B → G → ℝ} {s : B → ℝ} {p : G → ℝ} (heq : M.IsEquilibrium x s p)
    (S : Finset G) (hS : S.Nonempty)
    (hconn : ∀ A : Finset G, A.Nonempty → A ⊂ S →
      ∃ u ∈ A, ∃ v ∈ S \ A, ∃ i : B,
        M.IsMbpbGood p i u ∧ M.IsMbpbGood p i v ∧ 0 < uNat i u ∧ 0 < uNat i v) :
    ∃ num den : ℕ, 0 < den ∧
      den ≤ Fintype.card G * U ^ (2 * (Fintype.card G - 1)) ∧
      ∑ j ∈ S, p j = (num : ℝ) / (den : ℝ) := by
  classical
  obtain ⟨j₀, hj₀S⟩ := hS
  obtain ⟨num₀, den₀, _, hden₀_pos, hden₀_le, hpj₀⟩ :=
    exists_int_equilibrium_price_denom hnd hU hm hu huU heq j₀
  have htree : ∀ A : Finset G, j₀ ∈ A → A ⊂ S →
      ∃ u ∈ A, ∃ v ∈ S \ A, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ U ∧ 1 ≤ b ∧ b ≤ U ∧
        p v * (b : ℝ) = p u * (a : ℝ) := by
    intro A hj₀A hAS
    obtain ⟨u, huA, v, hvSA, i, hmu, hmv, hu_pos, hv_pos⟩ := hconn A ⟨j₀, hj₀A⟩ hAS
    have heq_bpb : M.utility i u / p u = M.utility i v / p v := by
      rw [← M.bangPerBuck_eq, ← M.bangPerBuck_eq, hmu, hmv]
    rw [hu i u, hu i v, div_eq_div_iff (heq.price_pos u).ne' (heq.price_pos v).ne'] at heq_bpb
    exact ⟨u, huA, v, hvSA, uNat i v, uNat i u, hv_pos, huU i v, hu_pos, huU i u, by linarith⟩
  obtain ⟨D, c, hD1, hDU, -, hratio⟩ :=
    exists_tree_ratios_of_connected S j₀ hj₀S p U htree
  have hScard_le : S.card ≤ Fintype.card G := Finset.card_le_univ S
  have hD_le : D ≤ U ^ (Fintype.card G - 1) :=
    hDU.trans (Nat.pow_le_pow_right hU (by omega))
  refine ⟨num₀ * ∑ j ∈ S, c j, den₀ * D, Nat.mul_pos hden₀_pos hD1, ?_, ?_⟩
  · calc den₀ * D
        ≤ (Fintype.card G * U ^ (Fintype.card G - 1)) * U ^ (Fintype.card G - 1) :=
          Nat.mul_le_mul hden₀_le hD_le
      _ = Fintype.card G * U ^ (2 * (Fintype.card G - 1)) := by
          rw [mul_assoc, ← pow_add, two_mul]
  · rw [Nat.cast_mul, Nat.cast_mul, eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr hden₀_pos.ne')
      (Nat.cast_ne_zero.mpr (by omega)))]
    have h1 : (∑ j ∈ S, p j) * (D : ℝ) = p j₀ * ((∑ j ∈ S, c j : ℕ) : ℝ) := by
      rw [Finset.sum_mul, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => hratio j hj
    have h2 : p j₀ * (den₀ : ℝ) = (num₀ : ℝ) := by
      rw [hpj₀, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hden₀_pos.ne')]
    calc (∑ j ∈ S, p j) * ((den₀ : ℝ) * (D : ℝ))
        = ((∑ j ∈ S, p j) * (D : ℝ)) * (den₀ : ℝ) := by ring
      _ = (p j₀ * ((∑ j ∈ S, c j : ℕ) : ℝ)) * (den₀ : ℝ) := by rw [h1]
      _ = (p j₀ * (den₀ : ℝ)) * ((∑ j ∈ S, c j : ℕ) : ℝ) := by ring
      _ = (num₀ : ℝ) * ((∑ j ∈ S, c j : ℕ) : ℝ) := by rw [h2]

end IntegerDenominatorBounds

end Papers.arxiv_2511_21637
