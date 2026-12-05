module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import CslibFrontier.Logics.RealArithmetic.Basic
public import CslibFrontier.Foundations.Data.MvPolynomial.CoeffNorm1
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.PurePower.CoordinateCharacteristicPolynomial
import CslibFrontier.Foundations.Analysis.MvPolynomial.CoordinateCriticalLimit
import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.CoeffNormBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Real-Algebraic Solution Ball Bounds and Game Bit-Size Primitives

This module establishes the unconditional real-algebraic foundation needed for Section 3 of
Asadi, Brice, Chatterjee, and Thejaswini (`arXiv:2508.15356`, `main.tex:606-690`):

* `HasRationalBitSize`: rational bit-size `τ` for stochastic game transition probabilities,
  terminal payoffs, and threshold vectors (`main.tex:567`).
* `exists_solution_abs_le_of_polySystem`: unconditional solution-ball radius bound for any
  satisfiable system of integer polynomial equations and inequalities (formalizing the role of
  Basu–Pollack–Roy Theorem 1.3.5, `lem:radius-of-etr`, `main.tex:684-687`), proved via
  `CslibFrontier`'s coordinate critical-limit grid and Cauchy root bounds.
* `parametricCoordinateCoeffNormExponent_le_doubleExp`: explicit double-exponential upper bound
  on the coordinate characteristic-polynomial norm exponent for degree-5 systems.
-/

public section

namespace Papers.arxiv_2508_15356

open Cslib.Logic.RealArithmetic MvPolynomial

/-- Bit-size bound for a game's stochastic transition probabilities, terminal payoffs, and
threshold vectors (`main.tex:567`). Every rational parameter has numerator and denominator
bounded in absolute value by `2 ^ τ`, with `1 ≤ τ`. -/
@[expose] def HasRationalBitSize {V Pl : Type*} [Fintype V] [DecidableEq V]
    [Fintype Pl] [DecidableEq Pl]
    (G : StochasticGame V Pl) (x y : Pl → ℝ) (τ : ℕ) : Prop :=
  1 ≤ τ ∧
  (∀ v, G.owner v = none → (G.edges v).Nonempty → ∀ w ∈ G.edges v,
    ∃ q : ℚ, (q : ℝ) = G.prob v w ∧ q.num.natAbs ≤ 2 ^ τ ∧ q.den ≤ 2 ^ τ) ∧
  (∀ t ∈ G.terminals, ∀ i : Pl,
    ∃ q : ℚ, (q : ℝ) = G.payoff t i ∧ q.num.natAbs ≤ 2 ^ τ ∧ q.den ≤ 2 ^ τ) ∧
  (∀ i : Pl,
    (∃ qx : ℚ, (qx : ℝ) = x i ∧ qx.num.natAbs ≤ 2 ^ τ ∧ qx.den ≤ 2 ^ τ) ∧
    (∃ qy : ℚ, (qy : ℝ) = y i ∧ qy.num.natAbs ≤ 2 ^ τ ∧ qy.den ≤ 2 ^ τ))

/-- Total number of directed edges `m = |E|` in a finite stochastic game. -/
def StochasticGame.numEdges {V Pl : Type*} [Fintype V] [DecidableEq V]
    [Fintype Pl] [DecidableEq Pl] (G : StochasticGame V Pl) : ℕ :=
  ∑ v : V, (G.edges v).card

theorem StochasticGame.card_edges_le_numEdges {V Pl : Type*} [Fintype V] [DecidableEq V]
    [Fintype Pl] [DecidableEq Pl] (G : StochasticGame V Pl) (v : V) :
    (G.edges v).card ≤ G.numEdges :=
  Finset.single_le_sum (f := fun u => (G.edges u).card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)

theorem StochasticGame.numEdges_le_card_sq {V Pl : Type*} [Fintype V] [DecidableEq V]
    [Fintype Pl] [DecidableEq Pl] (G : StochasticGame V Pl) :
    G.numEdges ≤ Fintype.card V ^ 2 := by
  calc G.numEdges = ∑ v : V, (G.edges v).card := rfl
    _ ≤ ∑ _v : V, Fintype.card V := Finset.sum_le_sum fun v _ => Finset.card_le_univ _
    _ = Fintype.card V ^ 2 := by simp [sq]

/-- Maximum total degree among all atomic polynomials occurring in a real-arithmetic formula. -/
noncomputable def formulaMaxPolyDegree {n : ℕ} : Formula n → ℕ
  | .false => 0
  | .eqZero t => t.toPolynomial.totalDegree
  | .ltZero t => t.toPolynomial.totalDegree
  | .not p => formulaMaxPolyDegree p
  | .and p q => max (formulaMaxPolyDegree p) (formulaMaxPolyDegree q)
  | .or p q => max (formulaMaxPolyDegree p) (formulaMaxPolyDegree q)

theorem formulaMaxPolyDegree_false {n : ℕ} :
    formulaMaxPolyDegree (Formula.false (n := n)) = 0 := by rfl

theorem formulaMaxPolyDegree_eqZero {n : ℕ} (t : Term n) :
    formulaMaxPolyDegree (.eqZero t) = t.toPolynomial.totalDegree := by rfl

theorem formulaMaxPolyDegree_ltZero {n : ℕ} (t : Term n) :
    formulaMaxPolyDegree (.ltZero t) = t.toPolynomial.totalDegree := by rfl

theorem formulaMaxPolyDegree_not {n : ℕ} (p : Formula n) :
    formulaMaxPolyDegree (.not p) = formulaMaxPolyDegree p := by rfl

theorem formulaMaxPolyDegree_and {n : ℕ} (p q : Formula n) :
    formulaMaxPolyDegree (.and p q) = max (formulaMaxPolyDegree p) (formulaMaxPolyDegree q) := by
  rfl

theorem formulaMaxPolyDegree_or {n : ℕ} (p q : Formula n) :
    formulaMaxPolyDegree (.or p q) = max (formulaMaxPolyDegree p) (formulaMaxPolyDegree q) := by
  rfl

theorem totalDegree_sum_le {ι R J : Type*} [CommSemiring R] (s : Finset J)
    (f : J → MvPolynomial ι R) (d : ℕ) (hf : ∀ j ∈ s, (f j).totalDegree ≤ d) :
    (∑ j ∈ s, f j).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem totalDegree_sq_le {ι : Type*} (p : MvPolynomial ι ℤ) {d : ℕ}
    (hp : p.totalDegree ≤ d) : (p ^ 2).totalDegree ≤ 2 * d := by
  rw [sq]
  exact (MvPolynomial.totalDegree_mul p p).trans (by omega)

theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := k)
    omega

private theorem nat_size_le (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem nat_sq_le_five_pow (n : ℕ) : n ^ 2 ≤ 5 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : (m + 2) ^ 2 ≤ 5 * (m + 1) ^ 2 := by
        have h1 : (m + 2) ^ 2 = m * m + 4 * m + 4 := by ring
        have h2 : 5 * (m + 1) ^ 2 = 5 * (m * m) + 10 * m + 5 := by ring
        omega
      calc (m + 2) ^ 2 ≤ 5 * (m + 1) ^ 2 := hm
        _ ≤ 5 * 5 ^ (m + 1) := Nat.mul_le_mul_left 5 ih
        _ = 5 ^ (m + 2) := (pow_succ' 5 (m + 1)).symm

/-- Number of non-terminal vertices is at most `G.numEdges`. -/
theorem card_nonterm_le_numEdges {V Pl : Type*} [Fintype V] [DecidableEq V]
    [Fintype Pl] [DecidableEq Pl] (G : StochasticGame V Pl) :
    (Finset.univ.filter fun v : V => (G.edges v).Nonempty).card ≤ G.numEdges := by
  calc (Finset.univ.filter fun v : V => (G.edges v).Nonempty).card
      = ∑ _v ∈ Finset.univ.filter (fun v : V => (G.edges v).Nonempty), 1 := by simp
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v : V => (G.edges v).Nonempty), (G.edges v).card :=
        Finset.sum_le_sum fun v hv => Finset.card_pos.mpr (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v : V, (G.edges v).card :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = G.numEdges := rfl

/-- Total number of player-controlled directed edges is at most `G.numEdges`. -/
theorem card_playerEdges_le_numEdges {V Pl : Type*} [Fintype V] [DecidableEq V]
    [Fintype Pl] [DecidableEq Pl] (G : StochasticGame V Pl) :
    (Finset.univ.filter fun e : V × V => G.owner e.1 ≠ none ∧ e.2 ∈ G.edges e.1).card ≤
      G.numEdges := by
  classical
  have hsub : (Finset.univ.filter fun e : V × V => G.owner e.1 ≠ none ∧ e.2 ∈ G.edges e.1) ⊆
      Finset.univ.biUnion fun v : V => (G.edges v).image fun w => (v, w) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨e.2, he.2, rfl⟩⟩
  calc _ ≤ (Finset.univ.biUnion fun v : V => (G.edges v).image fun w => (v, w)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v : V, ((G.edges v).image fun w => (v, w)).card := Finset.card_biUnion_le
    _ ≤ ∑ v : V, (G.edges v).card := Finset.sum_le_sum fun v _ => Finset.card_image_le
    _ = G.numEdges := rfl

/-- Unconditional solution-ball bound for a satisfiable system of integer polynomial equations,
non-strict inequalities (`≥ 0`), and strict inequalities (`> 0`). Every coordinate of the
returned solution is bounded in absolute value by `2 ^ (E + 1)` where `E` is the explicit
coordinate characteristic-polynomial coefficient-norm exponent from `CslibFrontier`. -/
theorem exists_solution_abs_le_of_polySystem {k d B : ℕ} (hd : 2 ≤ d)
    (eqs nonnegs gts : List (MvPolynomial (Fin k) ℤ))
    (hdeg_eq : ∀ p ∈ eqs, p.totalDegree ≤ d)
    (hdeg_nn : ∀ p ∈ nonnegs, p.totalDegree ≤ d)
    (hdeg_gt : ∀ p ∈ gts, p.totalDegree ≤ d)
    (hnorm_eq : ∀ p ∈ eqs, p.coeffNorm1 ≤ 2 ^ B)
    (hnorm_nn : ∀ p ∈ nonnegs, p.coeffNorm1 ≤ 2 ^ B)
    (hnorm_gt : ∀ p ∈ gts, p.coeffNorm1 ≤ 2 ^ B)
    (hsat : ∃ x : Fin k → ℝ,
      (∀ p ∈ eqs, MvPolynomial.eval₂ (Int.castRingHom ℝ) x p = 0) ∧
      (∀ p ∈ nonnegs, 0 ≤ MvPolynomial.eval₂ (Int.castRingHom ℝ) x p) ∧
      (∀ p ∈ gts, 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x p)) :
    let N := k + nonnegs.length + 2 * gts.length
    let M := eqs.length + nonnegs.length + 2 * gts.length
    let ell := 2 * d + 1
    let b := M.size + 2 * B + 2
    let E := MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent N ell b + 1
    ∃ x : Fin k → ℝ,
      (∀ p ∈ eqs, MvPolynomial.eval₂ (Int.castRingHom ℝ) x p = 0) ∧
      (∀ p ∈ nonnegs, 0 ≤ MvPolynomial.eval₂ (Int.castRingHom ℝ) x p) ∧
      (∀ p ∈ gts, 0 < MvPolynomial.eval₂ (Int.castRingHom ℝ) x p) ∧
      (∀ i : Fin k, |x i| ≤ (2 : ℝ) ^ E) := by
  intro N M ell b E
  let embX : Fin k → Fin N := fun i => ⟨i.1, by omega⟩
  let embS : Fin nonnegs.length → Fin N := fun j => ⟨k + j.1, by omega⟩
  let embU : Fin gts.length → Fin N := fun j => ⟨k + nonnegs.length + j.1, by omega⟩
  let embV : Fin gts.length → Fin N := fun j => ⟨k + nonnegs.length + gts.length + j.1, by omega⟩
  let fEq : Fin eqs.length → MvPolynomial (Fin N) ℤ := fun i =>
    MvPolynomial.rename embX (eqs.get i)
  let fNn : Fin nonnegs.length → MvPolynomial (Fin N) ℤ := fun j =>
    MvPolynomial.rename embX (nonnegs.get j) - MvPolynomial.X (embS j) ^ 2
  let fGt1 : Fin gts.length → MvPolynomial (Fin N) ℤ := fun j =>
    MvPolynomial.rename embX (gts.get j) - MvPolynomial.X (embU j) ^ 2
  let fGt2 : Fin gts.length → MvPolynomial (Fin N) ℤ := fun j =>
    MvPolynomial.X (embU j) * MvPolynomial.X (embV j) - 1
  let F : MvPolynomial (Fin N) ℤ :=
    (∑ i : Fin eqs.length, (fEq i) ^ 2) +
    (∑ j : Fin nonnegs.length, (fNn j) ^ 2) +
    (∑ j : Fin gts.length, (fGt1 j) ^ 2) +
    (∑ j : Fin gts.length, (fGt2 j) ^ 2)
  have hF_eval : ∀ z : Fin N → ℝ,
      MvPolynomial.eval z (F.map (Int.castRingHom ℝ)) =
        (∑ i : Fin eqs.length, (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fEq i)) ^ 2) +
        (∑ j : Fin nonnegs.length, (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fNn j)) ^ 2) +
        (∑ j : Fin gts.length, (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fGt1 j)) ^ 2) +
        (∑ j : Fin gts.length, (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fGt2 j)) ^ 2) := by
    intro z
    rw [MvPolynomial.eval_map]
    simp only [F, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_pow]
  have hFn : ∀ z : Fin N → ℝ, 0 ≤ MvPolynomial.eval z (F.map (Int.castRingHom ℝ)) := by
    intro z
    rw [hF_eval]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF_zero_iff : ∀ z : Fin N → ℝ,
      MvPolynomial.eval z (F.map (Int.castRingHom ℝ)) = 0 ↔
        (∀ i : Fin eqs.length, MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fEq i) = 0) ∧
        (∀ j : Fin nonnegs.length, MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fNn j) = 0) ∧
        (∀ j : Fin gts.length, MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fGt1 j) = 0) ∧
        (∀ j : Fin gts.length, MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fGt2 j) = 0) := by
    intro z
    rw [hF_eval]
    have hs1 : 0 ≤ ∑ i : Fin eqs.length, (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fEq i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs2 : 0 ≤ ∑ j : Fin nonnegs.length,
        (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fNn j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs3 : 0 ≤ ∑ j : Fin gts.length,
        (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fGt1 j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs4 : 0 ≤ ∑ j : Fin gts.length,
        (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fGt2 j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor
    · intro h0
      have h1 : ∑ i : Fin eqs.length,
          (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fEq i)) ^ 2 = 0 := by linarith
      have h2 : ∑ j : Fin nonnegs.length,
          (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fNn j)) ^ 2 = 0 := by linarith
      have h3 : ∑ j : Fin gts.length,
          (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fGt1 j)) ^ 2 = 0 := by linarith
      have h4 : ∑ j : Fin gts.length,
          (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (fGt2 j)) ^ 2 = 0 := by linarith
      refine ⟨fun i => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
      · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
          h1 i (Finset.mem_univ i))
      · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
          h2 j (Finset.mem_univ j))
      · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
          h3 j (Finset.mem_univ j))
      · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
          h4 j (Finset.mem_univ j))
    · rintro ⟨h1, h2, h3, h4⟩
      simp [h1, h2, h3, h4]
  have hF_deg : F.totalDegree ≤ ell := by
    have hX2 : ∀ a : Fin N, (MvPolynomial.X a ^ 2 : MvPolynomial (Fin N) ℤ).totalDegree ≤ d := by
      intro a; rw [MvPolynomial.totalDegree_X_pow]; exact hd
    have h1 : (∑ i : Fin eqs.length, (fEq i) ^ 2).totalDegree ≤ 2 * d :=
      totalDegree_sum_le _ _ _ fun i _ =>
        totalDegree_sq_le _ ((MvPolynomial.totalDegree_rename_le embX _).trans
          (hdeg_eq _ (List.get_mem _ _)))
    have h2 : (∑ j : Fin nonnegs.length, (fNn j) ^ 2).totalDegree ≤ 2 * d :=
      totalDegree_sum_le _ _ _ fun j _ =>
        totalDegree_sq_le _ ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ((MvPolynomial.totalDegree_rename_le embX _).trans
            (hdeg_nn _ (List.get_mem _ _))) (hX2 _)))
    have h3 : (∑ j : Fin gts.length, (fGt1 j) ^ 2).totalDegree ≤ 2 * d :=
      totalDegree_sum_le _ _ _ fun j _ =>
        totalDegree_sq_le _ ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ((MvPolynomial.totalDegree_rename_le embX _).trans
            (hdeg_gt _ (List.get_mem _ _))) (hX2 _)))
    have h4 : (∑ j : Fin gts.length, (fGt2 j) ^ 2).totalDegree ≤ 2 * d :=
      totalDegree_sum_le _ _ _ fun j _ =>
        totalDegree_sq_le _ ((MvPolynomial.totalDegree_sub _ _).trans (max_le
          ((MvPolynomial.totalDegree_mul _ _).trans (by
            have ha := MvPolynomial.totalDegree_X_le (R := ℤ) (embU j)
            have hb := MvPolynomial.totalDegree_X_le (R := ℤ) (embV j)
            omega))
          (by rw [MvPolynomial.totalDegree_one]; omega)))
    have hall : F.totalDegree ≤ 2 * d :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)) h4)
    omega
  have hF_norm : F.coeffNorm1 ≤ 2 ^ b := by
    have hpow2 : (2 ^ B + 1) ^ 2 ≤ 2 ^ (2 * B + 2) := by
      have h1 : 2 ^ B + 1 ≤ 2 ^ (B + 1) := by
        rw [pow_succ]; have := Nat.one_le_two_pow (n := B); omega
      calc (2 ^ B + 1) ^ 2 ≤ (2 ^ (B + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 2 ^ (2 * B + 2) := by rw [← pow_mul]; ring_nf
    have hnorm_sq_le : ∀ p : MvPolynomial (Fin N) ℤ, p.coeffNorm1 ≤ 2 ^ B + 1 →
        (p ^ 2).coeffNorm1 ≤ 2 ^ (2 * B + 2) := fun p hp =>
      (MvPolynomial.coeffNorm1_pow_le p 2).trans ((Nat.pow_le_pow_left hp 2).trans hpow2)
    have h1 : (∑ i : Fin eqs.length, (fEq i) ^ 2).coeffNorm1 ≤
        eqs.length * 2 ^ (2 * B + 2) := by
      refine (MvPolynomial.coeffNorm1_sum_le _ _).trans ?_
      calc ∑ i : Fin eqs.length, ((fEq i) ^ 2).coeffNorm1
          ≤ ∑ _i : Fin eqs.length, 2 ^ (2 * B + 2) := Finset.sum_le_sum fun i _ =>
            hnorm_sq_le _ ((MvPolynomial.coeffNorm1_rename_le embX _).trans
              ((hnorm_eq _ (List.get_mem _ _)).trans (Nat.le_succ _)))
        _ = eqs.length * 2 ^ (2 * B + 2) := by simp
    have h2 : (∑ j : Fin nonnegs.length, (fNn j) ^ 2).coeffNorm1 ≤
        nonnegs.length * 2 ^ (2 * B + 2) := by
      refine (MvPolynomial.coeffNorm1_sum_le _ _).trans ?_
      calc ∑ j : Fin nonnegs.length, ((fNn j) ^ 2).coeffNorm1
          ≤ ∑ _j : Fin nonnegs.length, 2 ^ (2 * B + 2) := Finset.sum_le_sum fun j _ =>
            hnorm_sq_le _ ((MvPolynomial.coeffNorm1_sub_le _ _).trans (Nat.add_le_add
              ((MvPolynomial.coeffNorm1_rename_le embX _).trans (hnorm_nn _ (List.get_mem _ _)))
              ((MvPolynomial.coeffNorm1_pow_le _ 2).trans (by simp [MvPolynomial.coeffNorm1_X]))))
        _ = nonnegs.length * 2 ^ (2 * B + 2) := by simp
    have h3 : (∑ j : Fin gts.length, (fGt1 j) ^ 2).coeffNorm1 ≤
        gts.length * 2 ^ (2 * B + 2) := by
      refine (MvPolynomial.coeffNorm1_sum_le _ _).trans ?_
      calc ∑ j : Fin gts.length, ((fGt1 j) ^ 2).coeffNorm1
          ≤ ∑ _j : Fin gts.length, 2 ^ (2 * B + 2) := Finset.sum_le_sum fun j _ =>
            hnorm_sq_le _ ((MvPolynomial.coeffNorm1_sub_le _ _).trans (Nat.add_le_add
              ((MvPolynomial.coeffNorm1_rename_le embX _).trans (hnorm_gt _ (List.get_mem _ _)))
              ((MvPolynomial.coeffNorm1_pow_le _ 2).trans (by simp [MvPolynomial.coeffNorm1_X]))))
        _ = gts.length * 2 ^ (2 * B + 2) := by simp
    have h4 : (∑ j : Fin gts.length, (fGt2 j) ^ 2).coeffNorm1 ≤
        gts.length * 2 ^ (2 * B + 2) := by
      refine (MvPolynomial.coeffNorm1_sum_le _ _).trans ?_
      calc ∑ j : Fin gts.length, ((fGt2 j) ^ 2).coeffNorm1
          ≤ ∑ _j : Fin gts.length, 2 ^ (2 * B + 2) := Finset.sum_le_sum fun j _ =>
            hnorm_sq_le _ ((MvPolynomial.coeffNorm1_sub_le _ _).trans (Nat.add_le_add
              ((MvPolynomial.coeffNorm1_mul_le _ _).trans
                (by simp [MvPolynomial.coeffNorm1_X, Nat.one_le_two_pow]))
              (by rw [MvPolynomial.coeffNorm1_one])))
        _ = gts.length * 2 ^ (2 * B + 2) := by simp
    have hsum : F.coeffNorm1 ≤ M * 2 ^ (2 * B + 2) := by
      have ha := MvPolynomial.coeffNorm1_add_le
        ((∑ i : Fin eqs.length, (fEq i) ^ 2) + (∑ j : Fin nonnegs.length, (fNn j) ^ 2) +
          (∑ j : Fin gts.length, (fGt1 j) ^ 2))
        (∑ j : Fin gts.length, (fGt2 j) ^ 2)
      have hb := MvPolynomial.coeffNorm1_add_le
        ((∑ i : Fin eqs.length, (fEq i) ^ 2) + (∑ j : Fin nonnegs.length, (fNn j) ^ 2))
        (∑ j : Fin gts.length, (fGt1 j) ^ 2)
      have hc := MvPolynomial.coeffNorm1_add_le
        (∑ i : Fin eqs.length, (fEq i) ^ 2)
        (∑ j : Fin nonnegs.length, (fNn j) ^ 2)
      have hM : M * 2 ^ (2 * B + 2) =
          eqs.length * 2 ^ (2 * B + 2) + nonnegs.length * 2 ^ (2 * B + 2) +
          gts.length * 2 ^ (2 * B + 2) + gts.length * 2 ^ (2 * B + 2) := by
        dsimp only [M]; ring
      dsimp only [F]
      omega
    refine hsum.trans ?_
    calc M * 2 ^ (2 * B + 2)
        ≤ 2 ^ M.size * 2 ^ (2 * B + 2) := Nat.mul_le_mul_right _ (Nat.lt_size_self M).le
      _ = 2 ^ b := by rw [← pow_add]; congr 1
  obtain ⟨x₀, hx₀_eq, hx₀_nn, hx₀_gt⟩ := hsat
  let z₀ : Fin N → ℝ := fun idx =>
    if h1 : idx.1 < k then x₀ ⟨idx.1, h1⟩
    else if h2 : idx.1 < k + nonnegs.length then
      Real.sqrt (MvPolynomial.eval₂ (Int.castRingHom ℝ) x₀
        (nonnegs.get ⟨idx.1 - k, by omega⟩))
    else if h3 : idx.1 < k + nonnegs.length + gts.length then
      Real.sqrt (MvPolynomial.eval₂ (Int.castRingHom ℝ) x₀
        (gts.get ⟨idx.1 - k - nonnegs.length, by omega⟩))
    else
      (Real.sqrt (MvPolynomial.eval₂ (Int.castRingHom ℝ) x₀
        (gts.get ⟨idx.1 - k - nonnegs.length - gts.length, by omega⟩)))⁻¹
  have hz₀_X : ∀ i : Fin k, z₀ (embX i) = x₀ i := fun i => by
    simp only [z₀, embX, i.2, ↓reduceDIte]
  have hz₀_S : ∀ j : Fin nonnegs.length, z₀ (embS j) =
      Real.sqrt (MvPolynomial.eval₂ (Int.castRingHom ℝ) x₀ (nonnegs.get j)) := fun j => by
    have h1 : ¬ k + j.1 < k := by omega
    have h2 : k + j.1 < k + nonnegs.length := by omega
    simp only [z₀, embS, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hz₀_U : ∀ j : Fin gts.length, z₀ (embU j) =
      Real.sqrt (MvPolynomial.eval₂ (Int.castRingHom ℝ) x₀ (gts.get j)) := fun j => by
    have h1 : ¬ k + nonnegs.length + j.1 < k := by omega
    have h2 : ¬ k + nonnegs.length + j.1 < k + nonnegs.length := by omega
    have h3 : k + nonnegs.length + j.1 < k + nonnegs.length + gts.length := by omega
    have hsub : k + nonnegs.length + j.1 - k - nonnegs.length = j.1 := by omega
    simp only [z₀, embU, h1, h2, h3, ↓reduceDIte, hsub]
  have hz₀_V : ∀ j : Fin gts.length, z₀ (embV j) =
      (Real.sqrt (MvPolynomial.eval₂ (Int.castRingHom ℝ) x₀ (gts.get j)))⁻¹ := fun j => by
    have h1 : ¬ k + nonnegs.length + gts.length + j.1 < k := by omega
    have h2 : ¬ k + nonnegs.length + gts.length + j.1 < k + nonnegs.length := by omega
    have h3 : ¬ k + nonnegs.length + gts.length + j.1 < k + nonnegs.length + gts.length := by omega
    have hsub : k + nonnegs.length + gts.length + j.1 - k - nonnegs.length - gts.length = j.1 := by
      omega
    simp only [z₀, embV, h1, h2, h3, ↓reduceDIte, hsub]
  have hz₀_rename : ∀ p : MvPolynomial (Fin k) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom ℝ) z₀ (MvPolynomial.rename embX p) =
        MvPolynomial.eval₂ (Int.castRingHom ℝ) x₀ p := fun p => by
    rw [MvPolynomial.eval₂_rename]
    have hcomp : z₀ ∘ embX = x₀ := funext hz₀_X
    rw [hcomp]
  have hz₀ : MvPolynomial.eval z₀ (F.map (Int.castRingHom ℝ)) = 0 := by
    rw [hF_zero_iff]
    refine ⟨fun i => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · simp only [fEq, hz₀_rename]
      exact hx₀_eq _ (List.get_mem _ _)
    · simp only [fNn, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
        hz₀_rename, hz₀_S]
      rw [Real.sq_sqrt (hx₀_nn _ (List.get_mem _ _)), sub_self]
    · simp only [fGt1, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
        hz₀_rename, hz₀_U]
      rw [Real.sq_sqrt (hx₀_gt _ (List.get_mem _ _)).le, sub_self]
    · simp only [fGt2, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_one,
        MvPolynomial.eval₂_X, hz₀_U, hz₀_V]
      have hpos : 0 < Real.sqrt (MvPolynomial.eval₂ (Int.castRingHom ℝ) x₀ (gts.get j)) :=
        Real.sqrt_pos.mpr (hx₀_gt _ (List.get_mem _ _))
      rw [mul_inv_cancel₀ hpos.ne', sub_self]
  have hell1 : 1 ≤ ell := by dsimp only [ell]; omega
  have hell2 : 2 ≤ ell := by dsimp only [ell]; omega
  have heven : Even (ell + 1) := ⟨d + 1, by dsimp only [ell]; omega⟩
  obtain ⟨z, -, hz_grid⟩ :=
    MvPolynomial.CriticalSystem.exists_mem_coordinateRootGrid_of_isClopen
      hell1 heven F hF_deg hFn Set.univ isClopen_univ ⟨⟨z₀, hz₀⟩, Set.mem_univ _⟩
  have hz_zero := (hF_zero_iff z.val).mp z.property
  let x : Fin k → ℝ := fun i => z.val (embX i)
  have hz_rename : ∀ p : MvPolynomial (Fin k) ℤ,
      MvPolynomial.eval₂ (Int.castRingHom ℝ) z.val (MvPolynomial.rename embX p) =
        MvPolynomial.eval₂ (Int.castRingHom ℝ) x p := fun p => by
    rw [MvPolynomial.eval₂_rename]; rfl
  refine ⟨x, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun i => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    have := hz_zero.1 i
    rwa [hz_rename] at this
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    have h := hz_zero.2.1 j
    simp only [fNn, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
      hz_rename] at h
    have hsq : MvPolynomial.eval₂ (Int.castRingHom ℝ) x (nonnegs.get j) =
        z.val (embS j) ^ 2 := sub_eq_zero.mp h
    rw [hsq]; exact sq_nonneg _
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hp
    have h1 := hz_zero.2.2.1 j
    have h2 := hz_zero.2.2.2 j
    simp only [fGt1, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
      hz_rename] at h1
    simp only [fGt2, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_one,
      MvPolynomial.eval₂_X] at h2
    have hsq : MvPolynomial.eval₂ (Int.castRingHom ℝ) x (gts.get j) =
        z.val (embU j) ^ 2 := sub_eq_zero.mp h1
    have hne : z.val (embU j) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_sub] at h2
      norm_num at h2
    rw [hsq]; exact sq_pos_of_ne_zero hne
  · have hroot := (MvPolynomial.CriticalSystem.mem_coordinateRootGrid.mp hz_grid) (embX i)
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hroot
    set Q := (Polynomial.Bivariate.swap
      (MvPolynomial.CriticalSystem.parametricCoordinatePolynomial hell1 F hF_deg
        (embX i))).leadingCoeff
    have hQne : Q ≠ 0 :=
      MvPolynomial.CriticalSystem.leadingCoeff_swap_parametricCoordinatePolynomial_ne_zero
        hell1 F hF_deg (embX i)
    have hQbd :=
      (MvPolynomial.CriticalSystem.leadingCoeff_swap_parametricCoordinatePolynomial_bounds
        hell2 F hF_deg hF_norm (embX i)).2
    have hlt := Polynomial.abs_lt_coeffNorm1_add_one_of_eval₂_eq_zero hQne hroot
    have hcast : (Q.coeffNorm1 : ℝ) ≤
        (2 : ℝ) ^ MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent N ell b := by
      exact_mod_cast hQbd
    have h1le : (1 : ℝ) ≤
        (2 : ℝ) ^ MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent N ell b :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hpow : (2 : ℝ) ^ E =
        (2 : ℝ) ^ MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent N ell b *
          2 := by
      dsimp only [E]; rw [pow_succ]
    change |z.val (embX i)| ≤ (2 : ℝ) ^ E
    linarith

/-- Explicit double-exponential upper bound on `parametricCoordinateCoeffNormExponent N 5 b`. -/
theorem parametricCoordinateCoeffNormExponent_le_doubleExp (N b : ℕ) :
    MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent N 5 b + 1 ≤
      (b + 1) * 2 ^ (6 * N + 8) := by
  unfold MvPolynomial.CriticalSystem.parametricCoordinateCoeffNormExponent
    MvPolynomial.PurePower.multiplicationMatrixCharpolyCoeffNormExponent
  dsimp only
  set D := 5 ^ N
  set B := D * 1 + N * (5 - 1)
  have hD_pos : 1 ≤ D := Nat.one_le_pow N 5 (by omega)
  have hB_le : B ≤ 5 * D := by
    have hN : N ≤ D := (Nat.le_self_pow (by omega : 2 ≠ 0) N).trans (nat_sq_le_five_pow N)
    dsimp only [B]; omega
  have hD1_size : (D + 1).size ≤ 3 * N + 2 := by
    rw [Nat.size_le]
    have h5 : 5 ^ N ≤ 8 ^ N := Nat.pow_le_pow_left (by omega) N
    have h8 : 8 ^ N = 2 ^ (3 * N) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    have hpow : 2 ^ (3 * N + 2) = 4 * 2 ^ (3 * N) := by rw [pow_add]; ring
    have h1 : 1 ≤ 2 ^ (3 * N) := Nat.one_le_two_pow
    omega
  have hB1_size : (B + 1).size ≤ 3 * N + 4 := by
    rw [Nat.size_le]
    have h5 : 5 ^ N ≤ 8 ^ N := Nat.pow_le_pow_left (by omega) N
    have h8 : 8 ^ N = 2 ^ (3 * N) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    have hpow : 2 ^ (3 * N + 4) = 16 * 2 ^ (3 * N) := by rw [pow_add]; ring
    have h1 : 1 ≤ 2 ^ (3 * N) := Nat.one_le_two_pow
    omega
  have hN_size : N.size ≤ N := nat_size_le N
  have h5_size : (5 : ℕ).size = 3 := by decide
  have hNsq : N * N ≤ D := by simpa [sq] using nat_sq_le_five_pow N
  have hNleD : N ≤ D := (Nat.le_self_pow (by omega : 2 ≠ 0) N).trans (nat_sq_le_five_pow N)
  have hterm : (B + 1).size * N + (N.size + (5 : ℕ).size + ((5 : ℕ).size + b + 1)) * N +
      ((5 : ℕ).size + b) * B + 0 ≤ (b + 1) * (35 * D) := by
    rw [h5_size]
    have h1 : (B + 1).size * N ≤ (3 * N + 4) * N := Nat.mul_le_mul_right N hB1_size
    have h2 : (N.size + 3 + (3 + b + 1)) * N ≤ (N + 7 + b) * N :=
      Nat.mul_le_mul_right N (by omega)
    have h3 : (3 + b) * B ≤ (3 + b) * (5 * D) := Nat.mul_le_mul_left _ hB_le
    nlinarith
  have hD2 : D * D ≤ 2 ^ (5 * N) := by
    calc D * D = (5 * 5) ^ N := by dsimp only [D]; rw [← mul_pow]
      _ ≤ 32 ^ N := Nat.pow_le_pow_left (by omega) N
      _ = 2 ^ (5 * N) := by rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]
  have hpow6 : 2 ^ (6 * N + 8) = 256 * 2 ^ N * 2 ^ (5 * N) := by
    rw [pow_add, show 6 * N = N + 5 * N by omega, pow_add]; ring
  have h2N : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have h25N : 1 ≤ 2 ^ (5 * N) := Nat.one_le_two_pow
  have hD_le_DD : D ≤ D * D := Nat.le_mul_of_pos_right D hD_pos
  have h1_le_DD : 1 ≤ D * D := hD_pos.trans hD_le_DD
  have hN_le_DD : N ≤ D * D := hNleD.trans hD_le_DD
  have h3N3 : 3 * N + 3 ≤ (b + 1) * (6 * (D * D)) := by nlinarith
  have hmulD : ((B + 1).size * N + (N.size + (5 : ℕ).size + ((5 : ℕ).size + b + 1)) * N +
      ((5 : ℕ).size + b) * B + 0) * D ≤ (b + 1) * (35 * (D * D)) := by
    calc _ ≤ ((b + 1) * (35 * D)) * D := Nat.mul_le_mul_right D hterm
      _ = (b + 1) * (35 * (D * D)) := by ring
  calc (D + 1).size + ((B + 1).size * N + (N.size + (5 : ℕ).size + ((5 : ℕ).size + b + 1)) * N +
        ((5 : ℕ).size + b) * B + 0) * D + 1
      ≤ (3 * N + 3) + (b + 1) * (35 * (D * D)) := by omega
    _ ≤ (b + 1) * (6 * (D * D)) + (b + 1) * (35 * (D * D)) := Nat.add_le_add_right h3N3 _
    _ = (b + 1) * (41 * (D * D)) := by ring
    _ ≤ (b + 1) * (41 * 2 ^ (5 * N)) :=
        Nat.mul_le_mul_left (b + 1) (Nat.mul_le_mul_left 41 hD2)
    _ ≤ (b + 1) * 2 ^ (6 * N + 8) := by
        refine Nat.mul_le_mul_left (b + 1) ?_
        rw [hpow6]; nlinarith

end Papers.arxiv_2508_15356
