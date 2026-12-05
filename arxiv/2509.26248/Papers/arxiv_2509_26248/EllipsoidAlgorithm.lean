module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.PolyTime.Int.Table
import Papers.arxiv_2509_26248.EllipsoidRounding
import CslibFrontier.Foundations.Data.List.DotProduct
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Precision Ellipsoid LP Feasibility Algorithm and Correctness

This module implements Khachiyan's finite-precision central-cut ellipsoid decider
(`lpFeasibleDecider`) for rational linear programming feasibility
(`Cslib.Complexity.LPFeasibility`) and proves its full soundness and completeness
(`lpFeasibleDecider_spec`). The multi-tape Turing machine polynomial-time complexity
certificate (`computableInPolyTime_lpFeasibleDecider`, `lpFeasibility_mem_P`) is proved in
`EllipsoidPolyTime`.

## Main definitions

* `lpFeasibleDecider`: executable finite-precision central-cut ellipsoid decider.

## Main results

* `lpFeasibleDecider_spec`: `lpFeasibleDecider C = true ↔ C ∈ LPFeasibility`.
-/

public section

namespace Papers.arxiv_2509_26248

open Cslib Cslib.Complexity Finset Matrix
open scoped BigOperators Nat

/-! ### Part 1: Explicit Polynomial Parameters and Executable Ellipsoid Decider -/

/-- Maximum row width `n` of a list of linear inequalities. -/
@[expose] def lpNumVars (C : List LinearInequality) : ℕ :=
  C.foldl (fun acc c ↦ max acc c.coeffs.length) 0

/-- Unary list sum for computing bit-size parameters in polynomial time. -/
@[expose] def listUnarySum (l : List ℕ) : ℕ :=
  l.foldl (fun acc x ↦ acc + x) 0

/-- Polynomial-time-computable bit-size upper bound `L ≥ 1` for `C : List LinearInequality`. -/
@[expose] def lpBitSize (C : List LinearInequality) : ℕ :=
  C.length + lpNumVars C +
    listUnarySum (C.map fun c ↦
      c.bound.natAbs.size + listUnarySum (c.coeffs.map fun z ↦ z.natAbs.size)) + 1

/-- Basic-solution / Farkas determinant exponent `E = (3L + 3)(6L)`. -/
@[expose] def lpDetExp (L : ℕ) : ℕ := (3 * L + 3) * (6 * L)

/-- Perturbation exponent `epsExp = E + L + 2` (`ε = 2^{-epsExp}`). -/
@[expose] def lpEpsExp (L : ℕ) : ℕ := lpDetExp L + L + 2

/-- Outer ball radius exponent `RExp = E + L + 2` (`R = 2^{RExp}`). -/
@[expose] def lpRExp (L : ℕ) : ℕ := lpDetExp L + L + 2

/-- Inner ball radius exponent `rExp = E + 3L + 4` (`r = 2^{-rExp}`). -/
@[expose] def lpSmallRExp (L : ℕ) : ℕ := lpDetExp L + 3 * L + 4

/-- Iteration count `N = 4 n (n + 1) (RExp + rExp + 2)`. -/
@[expose] def lpNumSteps (n L : ℕ) : ℕ := 4 * n * (n + 1) * (lpRExp L + lpSmallRExp L + 2)

/-- Half-precision exponent `h = rExp + 2L + 4` (matrix/center scale is `2^{2h}`). -/
@[expose] def lpHalfPrec (L : ℕ) : ℕ := lpSmallRExp L + 2 * L + 4

/-- Square-root precision exponent `p_s = 2h + N + RExp + L + 2`. -/
@[expose] def lpSqrtPrec (n L : ℕ) : ℕ := 2 * lpHalfPrec L + lpNumSteps n L + lpRExp L + L + 2

/-- Unconditional safety cap exponent `K_cap = 2h + 2N + 2 RExp + 2L + 16`. -/
@[expose] def lpCapExp (n L : ℕ) : ℕ :=
  2 * lpHalfPrec L + 2 * lpNumSteps n L + 2 * lpRExp L + 2 * L + 16

/-- Exact integer test for `a ⬝ᵥ (c / 2^{2h}) ≤ b + 2^{-epsExp}` when `epsExp ≤ 2h`:
multiplied by `2^{2h}`, this is `a ⬝ᵥ c ≤ 2^{2h} * b + 2^{2h - epsExp}`. -/
@[expose] def rowViolated (n : ℕ) (twoPowP twoPowSlack : ℤ) (c : List ℤ) (ineq : LinearInequality) :
    Bool :=
  decide (twoPowP * ineq.bound + twoPowSlack <
    Mathlib.Tactic.Matrix.ListMatrix.dotProduct n ineq.coeffs c)

/-- Clamp an integer to `[-M, M]` so arbitrary (possibly infeasible) trajectories remain
polynomially bounded in bit-length. -/
@[expose] def clampInt (M x : ℤ) : ℤ :=
  if M < x then M else if x < -M then -M else x

/-- Parameters packed for `ellipsoidIntStep`. -/
abbrev EllParams :=
  ((List LinearInequality × ℕ) × (ℕ × ℕ)) × ((ℤ × ℤ) × (ℤ × ℤ))

/-- State `(found, P, c)` of the finite-precision integer ellipsoid loop. -/
abbrev EllState := Bool × (List (List ℤ) × List ℤ)

/-- One step of the finite-precision integer central-cut ellipsoid algorithm.
`par = (((C, n), (h, ps)), ((twoPowP, twoPowSlack), (twoPowHPs, M_cap)))` where
`twoPowP = 2^{2h}`, `twoPowSlack = 2^{2h - epsExp}`, `twoPowHPs = 2^{h + ps}`,
`M_cap = 2^{K_cap}`. -/
@[expose] def ellipsoidIntStep (par : EllParams) (st : EllState) : EllState :=
  if st.1 then st
  else
    let C := par.1.1.1
    let n := par.1.1.2
    let ps := par.1.2.2
    let twoPowP := par.2.1.1
    let twoPowSlack := par.2.1.2
    let twoPowHPs := par.2.2.1
    let MCap := par.2.2.2
    let P := st.2.1
    let c := st.2.2
    (C.find? (rowViolated n twoPowP twoPowSlack c)).elim (true, P, c) fun ineq ↦
      let a := (List.range n).map fun j ↦ ineq.coeffs.getD j 0
      let u := (List.range n).map fun i ↦
        Mathlib.Tactic.Matrix.ListMatrix.dotProduct n (P.getD i []) a
      let q := Mathlib.Tactic.Matrix.ListMatrix.dotProduct n a u
      if q ≤ 0 then st
      else
        let sNat : ℕ := Nat.sqrt (q.toNat * (2 ^ (2 * ps)))
        let s : ℤ := (sNat : ℤ)
        if s ≤ 0 then st
        else
          let nZ : ℤ := (n : ℤ)
          let dDelta : ℤ := 4 * nZ * (nZ + 1)
          let cNext := (List.range n).map fun j ↦
            clampInt MCap (c.getD j 0 - (twoPowHPs * u.getD j 0) / ((nZ + 1) * s))
          let PNext :=
            if n ≤ 1 then
              tabulateTable n n fun i j ↦
                let base := ((dDelta + 1) * rowEntry P i j) / (4 * dDelta)
                clampInt MCap (if i = j then base + 4 * nZ else base)
            else
              let numScale : ℤ := (dDelta + 1) * (nZ * nZ)
              let den : ℤ := dDelta * (nZ * nZ - 1) * (nZ + 1) * q
              tabulateTable n n fun i j ↦
                let num := numScale * ((nZ + 1) * q * rowEntry P i j -
                  2 * u.getD i 0 * u.getD j 0)
                let base := num / den
                clampInt MCap (if i = j then base + 4 * nZ else base)
          (false, PNext, cNext)

/-- Build the packed parameter tuple for `C`. -/
@[expose] def mkEllParams (C : List LinearInequality) : EllParams :=
  let n := lpNumVars C
  let L := lpBitSize C
  let h := lpHalfPrec L
  let ps := lpSqrtPrec n L
  let twoPowP : ℤ := (2 : ℤ) ^ (2 * h)
  let twoPowSlack : ℤ := (2 : ℤ) ^ (2 * h - lpEpsExp L)
  let twoPowHPs : ℤ := (2 : ℤ) ^ (h + ps)
  let MCap : ℤ := (2 : ℤ) ^ (lpCapExp n L)
  (((C, n), (h, ps)), ((twoPowP, twoPowSlack), (twoPowHPs, MCap)))

/-- Initial state `(false, 2^{2h + 2 RExp} • I_n, 0)` for the ellipsoid loop. -/
@[expose] def mkEllInit (C : List LinearInequality) : EllState :=
  let n := lpNumVars C
  let L := lpBitSize C
  let diag : ℤ := (2 : ℤ) ^ (2 * lpHalfPrec L + 2 * lpRExp L)
  (false, tabulateTable n n fun i j ↦ if i = j then diag else 0, List.replicate n 0)

/-- Executable polynomial-time decider for rational linear programming feasibility
(`Cslib.Complexity.LPFeasibility`). -/
@[expose] def lpFeasibleDecider (C : List LinearInequality) : Bool :=
  let n := lpNumVars C
  if n = 0 then
    C.all fun c ↦ decide (0 ≤ c.bound)
  else
    let par := mkEllParams C
    let init := mkEllInit C
    let N := lpNumSteps n (lpBitSize C)
    ((ellipsoidIntStep par)^[N + 1] init).1

/-! ### Part 2: Elementary Size Bounds and Perturbed Polytope Sandwich -/

private lemma lpNumVars_ge_length {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C) :
    c.coeffs.length ≤ lpNumVars C := by
  have haux : ∀ (L : List LinearInequality) (acc : ℕ),
      acc ≤ L.foldl (fun a x ↦ max a x.coeffs.length) acc ∧
      ∀ x ∈ L, x.coeffs.length ≤ L.foldl (fun a y ↦ max a y.coeffs.length) acc := fun L ↦ by
    induction L with
    | nil => exact fun _ ↦ ⟨le_rfl, fun _ h ↦ nomatch h⟩
    | cons hd tl ih =>
      intro acc; obtain ⟨h1, h2⟩ := ih (max acc hd.coeffs.length)
      refine ⟨(le_max_left _ _).trans h1, fun x hx ↦ ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  exact (haux C 0).2 c hc

private lemma listUnarySum_eq_sum (l : List ℕ) : listUnarySum l = l.sum := by
  have haux : ∀ (L : List ℕ) (acc : ℕ), L.foldl (fun a x ↦ a + x) acc = acc + L.sum := fun L ↦ by
    induction L with
    | nil => intro acc; simp
    | cons hd tl ih => intro acc; simp [ih, Nat.add_assoc]
  simpa [listUnarySum] using haux l 0

private lemma getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simp [hk])]; simp

private lemma abs_le_two_pow_lpBitSize {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) {z : ℤ} (hz : z ∈ c.coeffs ∨ z = c.bound) :
    |z| ≤ ((2 ^ lpBitSize C : ℕ) : ℤ) := by
  have hsize_le : z.natAbs.size ≤ lpBitSize C := by
    have hmem_term : z.natAbs.size ≤
        c.bound.natAbs.size + listUnarySum (c.coeffs.map fun w ↦ w.natAbs.size) := by
      rcases hz with hz | rfl
      · rw [listUnarySum_eq_sum]
        have h1 : z.natAbs.size ≤ (c.coeffs.map fun w ↦ w.natAbs.size).sum :=
          List.le_sum_of_mem (List.mem_map.2 ⟨z, hz, rfl⟩)
        omega
      · omega
    have hsum : c.bound.natAbs.size + listUnarySum (c.coeffs.map fun w ↦ w.natAbs.size) ≤
        listUnarySum (C.map fun d ↦
          d.bound.natAbs.size + listUnarySum (d.coeffs.map fun w ↦ w.natAbs.size)) := by
      rw [listUnarySum_eq_sum (C.map _)]
      exact List.le_sum_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)
    unfold lpBitSize; omega
  rw [Int.abs_eq_natAbs]
  have hlt : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
  have hpow : 2 ^ z.natAbs.size ≤ 2 ^ lpBitSize C := Nat.pow_le_pow_right (by norm_num) hsize_le
  exact_mod_cast (hlt.trans_le hpow).le

private lemma factorial_mul_pow_le_lpDetExp {k l L B : ℕ} (hk : k ≤ 3 * L) (hl : l ≤ L + 1)
    (hB : B + 1 ≤ 2 ^ (L + 1)) :
    k ! * (l * (B + 1) ^ 2 + 1) ^ k ≤ 2 ^ lpDetExp L := by
  unfold lpDetExp
  set T := 2 ^ (3 * L + 3) with hT
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hkT : k ≤ T := (by omega : k ≤ 3 * L + 3).trans Nat.lt_two_pow_self.le
  have hbase : l * (B + 1) ^ 2 + 1 ≤ T := by
    have h1 : l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := by
      have : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have h2 : l + 1 ≤ 2 ^ (L + 1) := (by omega : l + 1 ≤ L + 2).trans Nat.lt_two_pow_self
    have h3 : (B + 1) ^ 2 ≤ 2 ^ (2 * L + 2) :=
      (Nat.pow_le_pow_left hB 2).trans_eq (by rw [← pow_mul]; ring_nf)
    calc l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := h1
      _ ≤ 2 ^ (L + 1) * 2 ^ (2 * L + 2) := Nat.mul_le_mul h2 h3
      _ = T := by rw [hT, ← pow_add]; ring_nf
  calc k ! * (l * (B + 1) ^ 2 + 1) ^ k ≤ T ^ k * T ^ k :=
        Nat.mul_le_mul ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkT k))
          (Nat.pow_le_pow_left hbase k)
    _ = T ^ (2 * k) := by rw [← pow_add]; ring_nf
    _ ≤ T ^ (6 * L) := Nat.pow_le_pow_right hT1 (by omega)
    _ = 2 ^ ((3 * L + 3) * (6 * L)) := by rw [hT, ← pow_mul]

/-- The perturbed polytope `P_ε(C) = {x ∈ ℝⁿ | ∀ i, (A x)_i ≤ b_i + 2^{-epsExp}}`. -/
private def perturbedPolytope (C : List LinearInequality) : Set (Fin (lpNumVars C) → ℝ) :=
  {x | ∀ i : Fin C.length,
    ((LPFeasibility.matrix C (lpNumVars C)).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
      (LPFeasibility.rhs C i : ℝ) + ((2 : ℝ) ^ lpEpsExp (lpBitSize C))⁻¹}

/-- **Infeasible soundness**: if `C ∉ LPFeasibility`, then `perturbedPolytope C = ∅`. -/
private theorem perturbedPolytope_empty_of_notMem {C : List LinearInequality}
    (hC : C ∉ LPFeasibility) : perturbedPolytope C = ∅ := by
  set n := lpNumVars C
  set L := lpBitSize C
  have hrow : ∀ c ∈ C, c.coeffs.length ≤ n := fun c hc ↦ lpNumVars_ge_length hc
  have hno : ¬ ∃ x : Fin n → ℚ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
        fun i ↦ (LPFeasibility.rhs C i : ℚ) :=
    fun h ↦ hC ((LPFeasibility.mem_iff_exists_mulVec_le hrow).2 h)
  have hA_bd : ∀ i j, |LPFeasibility.matrix C n i j| ≤ ((2 ^ L : ℕ) : ℤ) := fun i j ↦ by
    simp only [LPFeasibility.matrix, Matrix.of_apply]
    by_cases hj : j.1 < C[i.1].coeffs.length
    · exact abs_le_two_pow_lpBitSize (List.getElem_mem i.2) (Or.inl (List.getD_mem 0 hj))
    · rw [List.getD_eq_default _ 0 (not_lt.1 hj), abs_zero]; positivity
  have hb_bd : ∀ i, |LPFeasibility.rhs C i| ≤ ((2 ^ L : ℕ) : ℤ) := fun i ↦
    abs_le_two_pow_lpBitSize (List.getElem_mem i.2) (Or.inr rfl)
  obtain ⟨y, hy0, hyA, hyb, hyN⟩ := exists_int_farkas_certificate hA_bd hb_bd hno
  simp only [Fintype.card_fin] at hyN
  have hmL : C.length ≤ L := by unfold L lpBitSize; omega
  have hnL : n ≤ L := by unfold n L lpBitSize; omega
  have h2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hN : (C.length ! * ((n + 1) * (2 ^ L + 1) ^ 2 + 1) ^ C.length : ℕ) ≤ 2 ^ lpDetExp L :=
    factorial_mul_pow_le_lpDetExp (by omega) (by omega) (by rw [pow_succ]; omega)
  have hyE : ∀ i, (y i : ℝ) ≤ (2 : ℝ) ^ lpDetExp L := fun i ↦ by
    have h1 : y i ≤ ((2 ^ lpDetExp L : ℕ) : ℤ) := (hyN i).trans (by exact_mod_cast hN)
    exact_mod_cast h1
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  -- Take nonnegative linear combination `∑ i, y_i * ((A x)_i ≤ b_i + ε)`.
  have hcomb : ∑ i : Fin C.length,
      (y i : ℝ) * (((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i) ≤
      ∑ i : Fin C.length,
        (y i : ℝ) * ((LPFeasibility.rhs C i : ℝ) + ((2 : ℝ) ^ lpEpsExp L)⁻¹) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hx i) (by exact_mod_cast hy0 i)
  have hlhs : ∑ i : Fin C.length,
      (y i : ℝ) * (((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i) = 0 := by
    have hrew : ∑ i : Fin C.length,
        (y i : ℝ) * (((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i) =
        ((fun i ↦ (y i : ℝ)) ᵥ* (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ)) ⬝ᵥ x := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew]
    have hzero : (fun i ↦ (y i : ℝ)) ᵥ* (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) = 0 := by
      funext j
      have hj := congrFun hyA j
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hj ⊢
      exact_mod_cast hj
    rw [hzero, zero_dotProduct]
  have hyb_le : (∑ i : Fin C.length, (y i : ℝ) * (LPFeasibility.rhs C i : ℝ)) ≤ -1 := by
    have h1 : y ⬝ᵥ LPFeasibility.rhs C ≤ -1 := by omega
    have h2 : ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h1
    simpa [dotProduct] using h2
  have hsum_y : ∑ i : Fin C.length, (y i : ℝ) ≤ (L : ℝ) * (2 : ℝ) ^ lpDetExp L := by
    calc ∑ i : Fin C.length, (y i : ℝ)
        ≤ ∑ _i : Fin C.length, (2 : ℝ) ^ lpDetExp L := Finset.sum_le_sum fun i _ ↦ hyE i
      _ = (C.length : ℝ) * (2 : ℝ) ^ lpDetExp L := by simp
      _ ≤ (L : ℝ) * (2 : ℝ) ^ lpDetExp L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hmL) (by positivity)
  have hL_le : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.lt_two_pow_self.le
  have hslack : (∑ i : Fin C.length, (y i : ℝ)) * ((2 : ℝ) ^ lpEpsExp L)⁻¹ ≤ 1 / 4 := by
    have hpow : (2 : ℝ) ^ lpEpsExp L = (2 : ℝ) ^ lpDetExp L * (2 : ℝ) ^ L * 4 := by
      unfold lpEpsExp; rw [pow_add, pow_add]; norm_num
    rw [hpow, mul_inv, mul_inv]
    have h1 : (∑ i : Fin C.length, (y i : ℝ)) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ lpDetExp L :=
      hsum_y.trans (mul_le_mul_of_nonneg_right hL_le (by positivity))
    have hpos : (0 : ℝ) < (2 : ℝ) ^ lpDetExp L * (2 : ℝ) ^ L := by positivity
    calc (∑ i : Fin C.length, (y i : ℝ)) * (((2 : ℝ) ^ lpDetExp L)⁻¹ * ((2 : ℝ) ^ L)⁻¹ * (4 : ℝ)⁻¹)
        ≤ ((2 : ℝ) ^ L * (2 : ℝ) ^ lpDetExp L) *
            (((2 : ℝ) ^ lpDetExp L)⁻¹ * ((2 : ℝ) ^ L)⁻¹ * (4 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / 4 := by field_simp [(by positivity : (0 : ℝ) < 2 ^ lpDetExp L).ne',
          (by positivity : (0 : ℝ) < 2 ^ L).ne']
  have hrhs : ∑ i : Fin C.length,
      (y i : ℝ) * ((LPFeasibility.rhs C i : ℝ) + ((2 : ℝ) ^ lpEpsExp L)⁻¹) =
      (∑ i : Fin C.length, (y i : ℝ) * (LPFeasibility.rhs C i : ℝ)) +
        (∑ i : Fin C.length, (y i : ℝ)) * ((2 : ℝ) ^ lpEpsExp L)⁻¹ := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hlhs, hrhs] at hcomb
  linarith

/-- **Feasible ball sandwich**: if `C ∈ LPFeasibility`, then there exists `x₀ ∈ ℝⁿ` such that
`B(x₀, 2^{-rExp}) ⊆ perturbedPolytope C ∩ B(0, 2^{RExp})`. -/
private theorem exists_ball_subset_perturbedPolytope {C : List LinearInequality}
    (hC : C ∈ LPFeasibility) :
    ∃ x₀ : Fin (lpNumVars C) → ℝ,
      {x | (x - x₀) ⬝ᵥ (x - x₀) ≤ (((2 : ℝ) ^ lpSmallRExp (lpBitSize C))⁻¹) ^ 2} ⊆
        perturbedPolytope C ∩
          {x | x ⬝ᵥ x ≤ ((2 : ℝ) ^ lpRExp (lpBitSize C)) ^ 2} := by
  set n := lpNumVars C
  set L := lpBitSize C
  have hrow : ∀ c ∈ C, c.coeffs.length ≤ n := fun c hc ↦ lpNumVars_ge_length hc
  obtain ⟨xQ, hxQ⟩ := (LPFeasibility.mem_iff_exists_mulVec_le hrow).1 hC
  have hA_bd : ∀ i j, |LPFeasibility.matrix C n i j| ≤ ((2 ^ L : ℕ) : ℤ) := fun i j ↦ by
    simp only [LPFeasibility.matrix, Matrix.of_apply]
    by_cases hj : j.1 < C[i.1].coeffs.length
    · exact abs_le_two_pow_lpBitSize (List.getElem_mem i.2) (Or.inl (List.getD_mem 0 hj))
    · rw [List.getD_eq_default _ 0 (not_lt.1 hj), abs_zero]; positivity
  have hb_bd : ∀ i, |LPFeasibility.rhs C i| ≤ ((2 ^ L : ℕ) : ℤ) := fun i ↦
    abs_le_two_pow_lpBitSize (List.getElem_mem i.2) (Or.inr rfl)
  obtain ⟨d, p, hd, hAp, hdN, hpN⟩ := exists_int_mulVec_le hA_bd hb_bd hxQ
  simp only [Fintype.card_fin] at hdN hpN
  have hmL : C.length ≤ L := by unfold L lpBitSize; omega
  have hnL : n ≤ L := by unfold n L lpBitSize; omega
  have h2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hN : ((2 * n + C.length)! * (C.length * (2 ^ L + 1) ^ 2 + 1) ^ (2 * n + C.length) : ℕ) ≤
      2 ^ lpDetExp L :=
    factorial_mul_pow_le_lpDetExp (by omega) (by omega) (by rw [pow_succ]; omega)
  let x₀ : Fin n → ℝ := fun j ↦ (p j : ℝ) / (d : ℝ)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hx0_abs : ∀ j : Fin n, |x₀ j| ≤ (2 : ℝ) ^ lpDetExp L := fun j ↦ by
    have hp1 : |p j| ≤ ((2 ^ lpDetExp L : ℕ) : ℤ) := (hpN j).trans (by exact_mod_cast hN)
    have hpR : |(p j : ℝ)| ≤ (2 : ℝ) ^ lpDetExp L := by exact_mod_cast hp1
    simp only [x₀, abs_div, abs_of_pos (by linarith : (0 : ℝ) < d)]
    exact (div_le_self (abs_nonneg _) hdR).trans hpR
  have hx0_feas : ∀ i : Fin C.length,
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x₀) i ≤
        (LPFeasibility.rhs C i : ℝ) := fun i ↦ by
    have hi := hAp i
    have hiR : ((∑ j : Fin n, LPFeasibility.matrix C n i j * p j : ℤ) : ℝ) ≤
        (d : ℝ) * (LPFeasibility.rhs C i : ℝ) := by
      simpa [Matrix.mulVec, dotProduct] using (Int.cast_le (R := ℝ)).2 hi
    have hmul : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x₀) i * (d : ℝ) =
        ((∑ j : Fin n, LPFeasibility.matrix C n i j * p j : ℤ) : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, x₀, Finset.sum_mul, Int.cast_sum,
        Int.cast_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_assoc, div_mul_cancel₀ _ (by linarith : (d : ℝ) ≠ 0)]
    have hle : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x₀) i * (d : ℝ) ≤
        (LPFeasibility.rhs C i : ℝ) * (d : ℝ) := by linarith
    exact le_of_mul_le_mul_right hle (by linarith)
  refine ⟨x₀, fun x hx ↦ ?_⟩
  set r : ℝ := ((2 : ℝ) ^ lpSmallRExp L)⁻¹
  have hr_pos : 0 < r := by positivity
  have hdx_abs : ∀ j : Fin n, |x j - x₀ j| ≤ r := fun j ↦ by
    have hsq : (x j - x₀ j) ^ 2 ≤ (x - x₀) ⬝ᵥ (x - x₀) := by
      have hterm : (x j - x₀ j) ^ 2 = (x - x₀) j * (x - x₀) j := by simp [sq]
      rw [hterm]
      exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
    exact abs_le_of_sq_le_sq (hsq.trans hx) hr_pos.le
  have hn_le_2L : (n : ℝ) ≤ (2 : ℝ) ^ L := (by exact_mod_cast hnL : (n : ℝ) ≤ L).trans
    (by exact_mod_cast Nat.lt_two_pow_self.le)
  refine ⟨fun i ↦ ?_, ?_⟩
  · -- Perturbed inequality `(A x)_i ≤ b_i + 2^{-epsExp}`.
    have hdiff : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i -
        ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x₀) i ≤
        ((2 : ℝ) ^ lpEpsExp L)⁻¹ := by
      have hrew : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i -
          ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x₀) i =
          ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (x j - x₀ j) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [hrew]
      calc ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (x j - x₀ j)
          ≤ ∑ j : Fin n, |(LPFeasibility.matrix C n i j : ℝ) * (x j - x₀ j)| :=
            Finset.sum_le_sum fun j _ ↦ le_abs_self _
        _ ≤ ∑ _j : Fin n, (2 : ℝ) ^ L * r := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast hA_bd i j) (hdx_abs j) (abs_nonneg _)
              (by positivity)
        _ = (n : ℝ) * (2 : ℝ) ^ L * r := by simp; ring
        _ ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ L * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn_le_2L (by positivity))
              hr_pos.le
        _ ≤ ((2 : ℝ) ^ lpEpsExp L)⁻¹ := by
            dsimp only [r]
            have hpow : (2 : ℝ) ^ lpSmallRExp L =
                (2 : ℝ) ^ lpEpsExp L * (2 : ℝ) ^ L * (2 : ℝ) ^ L * 4 := by
              unfold lpSmallRExp lpEpsExp
              rw [show lpDetExp L + 3 * L + 4 = (lpDetExp L + L + 2) + L + L + 2 by omega,
                pow_add, pow_add, pow_add]
              norm_num
            have h2Lpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ lpEpsExp L := by positivity
            rw [hpow, mul_inv, mul_inv, mul_inv]
            have hsimp : (2 : ℝ) ^ L * (2 : ℝ) ^ L *
                (((2 : ℝ) ^ lpEpsExp L)⁻¹ * ((2 : ℝ) ^ L)⁻¹ * ((2 : ℝ) ^ L)⁻¹ * (4 : ℝ)⁻¹) =
                ((2 : ℝ) ^ lpEpsExp L)⁻¹ / 4 := by
              field_simp [h2Lpos.ne', h2pos.ne']
            rw [hsimp]
            linarith [inv_pos.2 h2pos]
    linarith [hx0_feas i]
  · -- Outer ball bound `x ⬝ᵥ x ≤ R²`.
    have hr_le1 : r ≤ 1 := by
      dsimp only [r]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hx_abs : ∀ j : Fin n, |x j| ≤ (2 : ℝ) ^ lpDetExp L + 1 := fun j ↦ by
      have h1 := hdx_abs j
      have h2 := hx0_abs j
      have htri : |x j| ≤ |x j - x₀ j| + |x₀ j| := by
        simpa [sub_add_cancel] using abs_add_le (x j - x₀ j) (x₀ j)
      linarith
    calc x ⬝ᵥ x = ∑ j : Fin n, |x j| ^ 2 := by
            simp_rw [sq_abs, sq]; rfl
      _ ≤ ∑ _j : Fin n, ((2 : ℝ) ^ lpDetExp L + 1) ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hx_abs j) 2
      _ = (n : ℝ) * ((2 : ℝ) ^ lpDetExp L + 1) ^ 2 := by simp
      _ ≤ (2 : ℝ) ^ L * (2 * (2 : ℝ) ^ lpDetExp L) ^ 2 := by
          have h1 : (2 : ℝ) ^ lpDetExp L + 1 ≤ 2 * (2 : ℝ) ^ lpDetExp L := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ lpDetExp L := one_le_pow₀ (by norm_num)
            linarith
          exact mul_le_mul hn_le_2L (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)
            (by positivity)
      _ ≤ ((2 : ℝ) ^ lpRExp L) ^ 2 := by
          unfold lpRExp
          rw [mul_pow, pow_add, pow_add, mul_pow, mul_pow]
          have h2L : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
          have h2E : (0 : ℝ) ≤ ((2 : ℝ) ^ lpDetExp L) ^ 2 := by positivity
          nlinarith [show (2 : ℝ) ^ L ≤ ((2 : ℝ) ^ L) ^ 2 by nlinarith]

/-! ### Part 3: Soundness and Completeness of `lpFeasibleDecider` -/

/-- Interpret an integer row table `P` scaled by `2^{-2h}` as a real `n × n` matrix. -/
private noncomputable def scaledMat (n h : ℕ) (P : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (rowEntry P i.1 j.1 : ℝ) / (2 : ℝ) ^ (2 * h)

/-- Interpret an integer list `c` scaled by `2^{-2h}` as a real vector in `ℝⁿ`. -/
private noncomputable def scaledVec (n h : ℕ) (c : List ℤ) : Fin n → ℝ :=
  fun j ↦ (c.getD j.1 0 : ℝ) / (2 : ℝ) ^ (2 * h)

private lemma dotProduct_list_eq_sum_fin (n : ℕ) (a b : List ℤ) :
    Mathlib.Tactic.Matrix.ListMatrix.dotProduct n a b =
      ∑ j : Fin n, a.getD j.1 0 * b.getD j.1 0 := by
  rw [Mathlib.Tactic.Matrix.ListMatrix.dotProduct_eq_sum_map_range,
    Fin.sum_univ_eq_sum_range (fun i ↦ a.getD i 0 * b.getD i 0)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma rowViolated_eq_false_iff {C : List LinearInequality} {ineq : LinearInequality}
    (_hineq : ineq ∈ C) {c : List ℤ} :
    let n := lpNumVars C
    let L := lpBitSize C
    let h := lpHalfPrec L
    rowViolated n ((2 : ℤ) ^ (2 * h)) ((2 : ℤ) ^ (2 * h - lpEpsExp L)) c ineq = false ↔
      ∑ j : Fin n, (ineq.coeffs.getD j.1 0 : ℝ) * scaledVec n h c j ≤
        (ineq.bound : ℝ) + ((2 : ℝ) ^ lpEpsExp L)⁻¹ := by
  set n := lpNumVars C
  set L := lpBitSize C
  set h := lpHalfPrec L
  have hle : lpEpsExp L ≤ 2 * h := by dsimp only [h]; unfold lpEpsExp lpHalfPrec lpSmallRExp; omega
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * h) := by positivity
  simp only [rowViolated, decide_eq_false_iff_not, not_lt, dotProduct_list_eq_sum_fin]
  have hcast_iff :
      (∑ j : Fin n, ineq.coeffs.getD j.1 0 * c.getD j.1 0 ≤
        (2 : ℤ) ^ (2 * h) * ineq.bound + (2 : ℤ) ^ (2 * h - lpEpsExp L)) ↔
      ((∑ j : Fin n, ineq.coeffs.getD j.1 0 * c.getD j.1 0 : ℤ) : ℝ) ≤
        ((2 : ℝ) ^ (2 * h) * (ineq.bound : ℝ) + (2 : ℝ) ^ (2 * h - lpEpsExp L)) := by
    exact_mod_cast Iff.rfl
  rw [hcast_iff]
  have hmul_lhs : (∑ j : Fin n, (ineq.coeffs.getD j.1 0 : ℝ) * scaledVec n h c j) *
      (2 : ℝ) ^ (2 * h) =
      ((∑ j : Fin n, ineq.coeffs.getD j.1 0 * c.getD j.1 0 : ℤ) : ℝ) := by
    simp only [scaledVec, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_assoc, div_mul_cancel₀ _ h2p_pos.ne']
  have hmul_rhs : ((ineq.bound : ℝ) + ((2 : ℝ) ^ lpEpsExp L)⁻¹) * (2 : ℝ) ^ (2 * h) =
      (2 : ℝ) ^ (2 * h) * (ineq.bound : ℝ) + (2 : ℝ) ^ (2 * h - lpEpsExp L) := by
    rw [add_mul, mul_comm (ineq.bound : ℝ)]
    congr 1
    have hsplit : (2 : ℝ) ^ (2 * h) = (2 : ℝ) ^ lpEpsExp L * (2 : ℝ) ^ (2 * h - lpEpsExp L) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [← hmul_lhs, ← hmul_rhs, mul_le_mul_iff_left₀ h2p_pos]

private lemma clampInt_eq_self {M x : ℤ} (h : |x| ≤ M) : clampInt M x = x := by
  unfold clampInt
  have ⟨h1, h2⟩ := abs_le.1 h
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Integer floor division rounding bound: `|(a / b : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1` for `b > 0`. -/
private lemma abs_ediv_sub_div_le_one {a b : ℤ} (hb : 0 < b) :
    |((a / b : ℤ) : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 := by
  have hmod0 : 0 ≤ a % b := Int.emod_nonneg a hb.ne'
  have hmodlt : a % b < b := Int.emod_lt_of_pos a hb
  have hid : ((a % b : ℤ) : ℝ) + (b : ℝ) * ((a / b : ℤ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv a b
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hrew : ((a / b : ℤ) : ℝ) - (a : ℝ) / (b : ℝ) = -(((a % b : ℤ) : ℝ) / (b : ℝ)) := by
    field_simp [hbR.ne']; linarith
  rw [hrew, abs_neg, abs_of_nonneg (div_nonneg (by exact_mod_cast hmod0) hbR.le),
    div_le_one hbR]
  exact_mod_cast hmodlt.le

private def EllInv (C : List LinearInequality) (t : ℕ) (st : EllState) : Prop :=
  let n := lpNumVars C
  let L := lpBitSize C
  let h := lpHalfPrec L
  let R : ℝ := (2 : ℝ) ^ lpRExp L
  let P_bd : Set (Fin n → ℝ) := perturbedPolytope C ∩ {x | x ⬝ᵥ x ≤ R ^ 2}
  st.1 = false →
    IsTableShape n n st.2.1 ∧
    st.2.2.length = n ∧
    (scaledMat n h st.2.1).PosDef ∧
    P_bd ⊆ ellipsoid (scaledMat n h st.2.1) (scaledVec n h st.2.2) ∧
    (scaledMat n h st.2.1).det ≤
      Real.exp (-(t : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n) ∧
    (scaledMat n h st.2.1).trace ≤ (4 : ℝ) ^ t * ((n : ℝ) * R ^ 2 + 1) - 1 ∧
    ∀ j : Fin n, |scaledVec n h st.2.2 j| ≤
      (t : ℝ) * ((2 : ℝ) ^ t * ((n : ℝ) * R ^ 2 + 1) + 1)

private def ellRawMat (n : ℕ) (P : List (List ℤ)) (uList : List ℤ) (qInt : ℤ) : List (List ℤ) :=
  let dDelta : ℤ := 4 * (n : ℤ) * ((n : ℤ) + 1)
  if n ≤ 1 then
    tabulateTable n n fun i j ↦
      let base := ((dDelta + 1) * rowEntry P i j) / (4 * dDelta)
      if i = j then base + 4 * (n : ℤ) else base
  else
    let numScale : ℤ := (dDelta + 1) * ((n : ℤ) * (n : ℤ))
    let den : ℤ := dDelta * ((n : ℤ) * (n : ℤ) - 1) * ((n : ℤ) + 1) * qInt
    tabulateTable n n fun i j ↦
      let num := numScale * (((n : ℤ) + 1) * qInt * rowEntry P i j -
        2 * uList.getD i 0 * uList.getD j 0)
      let base := num / den
      if i = j then base + 4 * (n : ℤ) else base

private lemma ellRawMat_symm {n h : ℕ} {P : List (List ℤ)} {uList : List ℤ} {qInt : ℤ}
    (hApd : (scaledMat n h P).PosDef) :
    (scaledMat n h (ellRawMat n P uList qInt)).IsSymm := by
  rw [Matrix.IsSymm]; ext i j
  have hPsymm : rowEntry P j.1 i.1 = rowEntry P i.1 j.1 := by
    have h1 := congrFun (congrFun hApd.isHermitian.isSymm.eq i) j
    simp only [scaledMat, Matrix.transpose_apply, Matrix.of_apply] at h1
    have h2 : (rowEntry P j.1 i.1 : ℝ) = (rowEntry P i.1 j.1 : ℝ) :=
      (div_left_inj₀ (by positivity : (2 : ℝ) ^ (2 * h) ≠ 0)).1 h1
    exact_mod_cast h2
  simp only [scaledMat, Matrix.transpose_apply, Matrix.of_apply, ellRawMat]
  split_ifs
  · simp [rowEntry_tabulateTable_of_lt _ j.2 i.2, rowEntry_tabulateTable_of_lt _ i.2 j.2,
      hPsymm, eq_comm]
  · simp only [rowEntry_tabulateTable_of_lt _ j.2 i.2, rowEntry_tabulateTable_of_lt _ i.2 j.2]
    congr 1; congr 1
    rw [hPsymm, mul_right_comm (2 : ℤ) (uList.getD j.1 0) (uList.getD i.1 0)]
    by_cases hij : j.1 = i.1
    · simp [hij]
    · have hji : i.1 ≠ j.1 := Ne.symm hij; simp [hij, hji]

private lemma ellRawMat_err {n h : ℕ} (hn_pos : 0 < n) {P : List (List ℤ)} {uList : List ℤ}
    {aR : Fin n → ℝ} {qInt : ℤ} (hApd : (scaledMat n h P).PosDef) (ha_ne : aR ≠ 0)
    (hu_eq : ∀ i : Fin n, (uList.getD i.1 0 : ℝ) = (2 : ℝ) ^ (2 * h) * (scaledMat n h P *ᵥ aR) i)
    (hq_eq : (qInt : ℝ) = (2 : ℝ) ^ (2 * h) * (aR ⬝ᵥ (scaledMat n h P *ᵥ aR)))
    (hq_pos : 0 < qInt) :
    ∀ i j : Fin n,
      |scaledMat n h (ellRawMat n P uList qInt) i j -
        ((1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) • centralCutShape (scaledMat n h P) aR +
          (4 * (n : ℝ) * ((2 : ℝ) ^ (2 * h))⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤
        ((2 : ℝ) ^ (2 * h))⁻¹ := by
  intro i j
  set A := scaledMat n h P
  set η : ℝ := ((2 : ℝ) ^ (2 * h))⁻¹
  set dDelta : ℤ := 4 * (n : ℤ) * ((n : ℤ) + 1)
  have h2h_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * h) := by positivity
  have hdD_pos : (0 : ℤ) < dDelta := by dsimp only [dDelta]; positivity
  have hdDR : (dDelta : ℝ) = 4 * (n : ℝ) * ((n : ℝ) + 1) := by
    dsimp only [dDelta]; push_cast; ring
  have h1d : 1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) =
      ((dDelta + 1 : ℤ) : ℝ) / (dDelta : ℝ) := by
    rw [← hdDR]; push_cast; field_simp [(by exact_mod_cast hdD_pos.ne' : (dDelta : ℝ) ≠ 0)]
  by_cases hn1 : n ≤ 1
  · have hcard1 : Fintype.card (Fin n) = 1 := by simp; omega
    have hcs := centralCutShape_of_card_eq_one hApd ha_ne hcard1
    have hPRaw_ij : rowEntry (ellRawMat n P uList qInt) i.1 j.1 =
        (if i.1 = j.1 then ((dDelta + 1) * rowEntry P i.1 j.1) / (4 * dDelta) + 4 * (n : ℤ)
         else ((dDelta + 1) * rowEntry P i.1 j.1) / (4 * dDelta)) := by
      simp [ellRawMat, dDelta, hn1, rowEntry_tabulateTable_of_lt _ i.2 j.2]
    have hexact : ((1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) • centralCutShape A aR) i j =
        ((((dDelta + 1) * rowEntry P i.1 j.1 : ℤ) : ℝ) / ((4 * dDelta : ℤ) : ℝ)) /
          (2 : ℝ) ^ (2 * h) := by
      rw [hcs, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, h1d]
      simp only [A, scaledMat, Matrix.of_apply]
      push_cast; field_simp [(by exact_mod_cast hdD_pos.ne' : (dDelta : ℝ) ≠ 0), h2h_pos.ne']
    have hdiff : scaledMat n h (ellRawMat n P uList qInt) i j -
        ((1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) • centralCutShape A aR +
          (4 * (n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j =
        (((((dDelta + 1) * rowEntry P i.1 j.1) / (4 * dDelta) : ℤ) : ℝ) -
          (((dDelta + 1) * rowEntry P i.1 j.1 : ℤ) : ℝ) / ((4 * dDelta : ℤ) : ℝ)) /
          (2 : ℝ) ^ (2 * h) := by
      simp only [scaledMat, Matrix.of_apply, Matrix.add_apply, hexact, hPRaw_ij,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, η]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, mul_one, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_natCast]
        field_simp [h2h_pos.ne']; ring
      · have hij' : i.1 ≠ j.1 := fun h' ↦ hij (Fin.ext h')
        simp only [hij, hij', ↓reduceIte, mul_zero, add_zero]
        field_simp [h2h_pos.ne']
    rw [hdiff, abs_div, abs_of_pos h2h_pos]
    exact (div_le_div_of_nonneg_right
      (abs_ediv_sub_div_le_one (a := (dDelta + 1) * rowEntry P i.1 j.1)
        (b := 4 * dDelta) (by omega)) h2h_pos.le).trans_eq (one_div _)
  · have hn2 : 2 ≤ Fintype.card (Fin n) := by simp; omega
    have hcs := centralCutShape_of_two_le_card A aR hn2
    set numScale : ℤ := (dDelta + 1) * ((n : ℤ) * (n : ℤ))
    set den : ℤ := dDelta * ((n : ℤ) * (n : ℤ) - 1) * ((n : ℤ) + 1) * qInt
    set num : ℤ := numScale * (((n : ℤ) + 1) * qInt * rowEntry P i.1 j.1 -
      2 * uList.getD i.1 0 * uList.getD j.1 0)
    have hden_pos : 0 < den := by
      have hn2Z : (2 : ℤ) ≤ (n : ℤ) := by omega
      have h1 : 0 < (n : ℤ) * (n : ℤ) - 1 := by nlinarith only [hn2Z]
      have h2 : 0 < (n : ℤ) + 1 := by omega
      dsimp only [den]; positivity
    have hPRaw_ij : rowEntry (ellRawMat n P uList qInt) i.1 j.1 =
        if i.1 = j.1 then num / den + 4 * (n : ℤ) else num / den := by
      simp [ellRawMat, dDelta, hn1, rowEntry_tabulateTable_of_lt _ i.2 j.2, num, numScale, den]
    have hexact : ((1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) • centralCutShape A aR) i j =
        ((num : ℝ) / (den : ℝ)) / (2 : ℝ) ^ (2 * h) := by
      rw [hcs, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, h1d]
      simp only [Fintype.card_fin, centralCutDir, Pi.smul_apply, smul_eq_mul]
      have haAa_pos : 0 < aR ⬝ᵥ (A *ᵥ aR) := by simpa using hApd.dotProduct_mulVec_pos ha_ne
      have hdir : ((√(aR ⬝ᵥ (A *ᵥ aR)))⁻¹ * (A *ᵥ aR) i) *
          ((√(aR ⬝ᵥ (A *ᵥ aR)))⁻¹ * (A *ᵥ aR) j) =
          (A *ᵥ aR) i * (A *ᵥ aR) j / (aR ⬝ᵥ (A *ᵥ aR)) := by
        rw [show ((√(aR ⬝ᵥ (A *ᵥ aR)))⁻¹ * (A *ᵥ aR) i) *
            ((√(aR ⬝ᵥ (A *ᵥ aR)))⁻¹ * (A *ᵥ aR) j) =
            ((√(aR ⬝ᵥ (A *ᵥ aR))) ^ 2)⁻¹ * ((A *ᵥ aR) i * (A *ᵥ aR) j) by ring,
          Real.sq_sqrt haAa_pos.le, inv_mul_eq_div]
      rw [hdir]
      have hnumR : (num : ℝ) = ((dDelta : ℝ) + 1) * (n : ℝ) ^ 2 *
          (((n : ℝ) + 1) * (2 : ℝ) ^ (2 * h) * (aR ⬝ᵥ (A *ᵥ aR)) *
              (rowEntry P i.1 j.1 : ℝ) -
            2 * ((2 : ℝ) ^ (2 * h) * (A *ᵥ aR) i) *
              ((2 : ℝ) ^ (2 * h) * (A *ᵥ aR) j)) := by
        simp only [num, numScale, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_one,
          Int.cast_ofNat, Int.cast_natCast, hq_eq, hu_eq i, hu_eq j]
        ring
      have hdenR : (den : ℝ) = (dDelta : ℝ) * ((n : ℝ) ^ 2 - 1) * ((n : ℝ) + 1) *
          ((2 : ℝ) ^ (2 * h) * (aR ⬝ᵥ (A *ᵥ aR))) := by
        simp only [den, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_one,
          Int.cast_natCast, hq_eq]
        ring
      have hAij : A i j = (rowEntry P i.1 j.1 : ℝ) / (2 : ℝ) ^ (2 * h) := rfl
      rw [hAij, hnumR, hdenR]
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hnn : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith only [hn2R]
      have hn1ne : (n : ℝ) + 1 ≠ 0 := by positivity
      have hdDne : (dDelta : ℝ) ≠ 0 := by exact_mod_cast hdD_pos.ne'
      push_cast
      field_simp [hnn, hn1ne, hdDne, haAa_pos.ne', h2h_pos.ne']
    have hdiff : scaledMat n h (ellRawMat n P uList qInt) i j -
        ((1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) • centralCutShape A aR +
          (4 * (n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j =
        (((num / den : ℤ) : ℝ) - (num : ℝ) / (den : ℝ)) / (2 : ℝ) ^ (2 * h) := by
      simp only [scaledMat, Matrix.of_apply, Matrix.add_apply, hexact, hPRaw_ij,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, η]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, mul_one, Int.cast_add, Int.cast_mul,
          Int.cast_ofNat, Int.cast_natCast]
        field_simp [h2h_pos.ne']; ring
      · have hij' : i.1 ≠ j.1 := fun h' ↦ hij (Fin.ext h')
        simp only [hij, hij', ↓reduceIte, mul_zero, add_zero]
        field_simp [h2h_pos.ne']
    rw [hdiff, abs_div, abs_of_pos h2h_pos]
    exact (div_le_div_of_nonneg_right
      (abs_ediv_sub_div_le_one (a := num) hden_pos) h2h_pos.le).trans_eq (one_div _)

private lemma ellRawCen_err {n h ps M : ℕ} {P : List (List ℤ)} {c uList : List ℤ}
    {aR : Fin n → ℝ} {qInt : ℤ} (hApd : (scaledMat n h P).PosDef) (ha_ne : aR ≠ 0)
    (hu_eq : ∀ i : Fin n, (uList.getD i.1 0 : ℝ) = (2 : ℝ) ^ (2 * h) * (scaledMat n h P *ᵥ aR) i)
    (hq_eq : (qInt : ℝ) = (2 : ℝ) ^ (2 * h) * (aR ⬝ᵥ (scaledMat n h P *ᵥ aR)))
    (hq_pos : 0 < qInt)
    (hsqrt_tr : √(scaledMat n h P).trace ≤ (2 : ℝ) ^ M) (hps : 2 * h + M + 1 ≤ ps) :
    ∀ j : Fin n,
      |scaledVec n h ((List.range n).map fun j ↦
          c.getD j 0 - ((2 : ℤ) ^ (h + ps) * uList.getD j 0) /
            (((n : ℤ) + 1) * (Nat.sqrt (qInt.toNat * 2 ^ (2 * ps)) : ℤ))) j -
        centralCutCenter (scaledMat n h P) (scaledVec n h c) aR j| ≤
        2 * ((2 : ℝ) ^ (2 * h))⁻¹ := by
  intro j
  set A := scaledMat n h P
  set cv := scaledVec n h c
  set η : ℝ := ((2 : ℝ) ^ (2 * h))⁻¹
  set sNat : ℕ := Nat.sqrt (qInt.toNat * 2 ^ (2 * ps))
  have hs_ge_2ps : 2 ^ ps ≤ sNat := by
    rw [Nat.le_sqrt, ← pow_add, show ps + ps = 2 * ps by omega]
    exact Nat.le_mul_of_pos_left _ (by omega : 1 ≤ qInt.toNat)
  have hs_pos : (0 : ℤ) < (sNat : ℤ) := by
    have : 0 < 2 ^ ps := by positivity
    omega
  have h2h_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * h) := by positivity
  have hden_pos : (0 : ℤ) < ((n : ℤ) + 1) * (sNat : ℤ) := by positivity
  set stepNum : ℤ := (2 : ℤ) ^ (h + ps) * uList.getD j.1 0
  set stepDen : ℤ := ((n : ℤ) + 1) * (sNat : ℤ)
  have hcRaw_j : ((List.range n).map fun k ↦
      c.getD k 0 - ((2 : ℤ) ^ (h + ps) * uList.getD k 0) /
        (((n : ℤ) + 1) * (sNat : ℤ))).getD j.1 0 =
      c.getD j.1 0 - stepNum / stepDen :=
    getD_map_range _ 0 j.2
  have hdiv_err : |(((stepNum / stepDen : ℤ) : ℝ) - (stepNum : ℝ) / (stepDen : ℝ)) /
      (2 : ℝ) ^ (2 * h)| ≤ η := by
    rw [abs_div, abs_of_pos h2h_pos]
    exact (div_le_div_of_nonneg_right
      (abs_ediv_sub_div_le_one (a := stepNum) hden_pos) h2h_pos.le).trans_eq (one_div _)
  have haAa_pos : 0 < aR ⬝ᵥ (A *ᵥ aR) := by simpa using hApd.dotProduct_mulVec_pos ha_ne
  have hqR_pos : 0 < (qInt : ℝ) := by exact_mod_cast hq_pos
  have hs_le : (sNat : ℝ) ≤ (2 : ℝ) ^ ps * √(qInt : ℝ) := by
    have h1 : sNat ^ 2 ≤ qInt.toNat * 2 ^ (2 * ps) := by
      simpa [sq] using Nat.sqrt_le (qInt.toNat * 2 ^ (2 * ps))
    have h1R : ((sNat : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ ps * √(qInt : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hqR_pos.le, ← pow_mul, mul_comm ps 2]
      have hqNat : ((qInt.toNat : ℕ) : ℝ) = (qInt : ℝ) := by
        have := Int.toNat_of_nonneg hq_pos.le; exact_mod_cast this
      rw [← hqNat, mul_comm]; exact_mod_cast h1
    have h2 := abs_le_of_sq_le_sq h1R (by positivity)
    rwa [abs_of_nonneg (by positivity)] at h2
  have hsqrt_rel : ((stepNum : ℝ) / (stepDen : ℝ)) / (2 : ℝ) ^ (2 * h) -
      ((n : ℝ) + 1)⁻¹ * centralCutDir A aR j =
      ((n : ℝ) + 1)⁻¹ * centralCutDir A aR j *
        (((2 : ℝ) ^ ps * √(qInt : ℝ) - (sNat : ℝ)) / (sNat : ℝ)) := by
    have h2h_sq : √((2 : ℝ) ^ (2 * h)) = (2 : ℝ) ^ h := by
      rw [mul_comm 2 h, pow_mul, Real.sqrt_sq (by positivity)]
    have hsqrt_q : √(qInt : ℝ) = (2 : ℝ) ^ h * √(aR ⬝ᵥ (A *ᵥ aR)) := by
      rw [hq_eq, Real.sqrt_mul (by positivity), h2h_sq]
    simp only [stepNum, stepDen, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_add, Int.cast_one, Int.cast_natCast, hu_eq j, centralCutDir,
      Pi.smul_apply, smul_eq_mul, hsqrt_q]
    have h2h_split : (2 : ℝ) ^ (2 * h) = (2 : ℝ) ^ h * (2 : ℝ) ^ h := by
      rw [← pow_add, two_mul]
    have h2hps : (2 : ℝ) ^ (h + ps) = (2 : ℝ) ^ h * (2 : ℝ) ^ ps := pow_add _ _ _
    rw [h2h_split, h2hps]
    have hsR : (sNat : ℝ) ≠ 0 := by exact_mod_cast hs_pos.ne'
    have hn1ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hsq_ne : √(aR ⬝ᵥ (A *ᵥ aR)) ≠ 0 := (Real.sqrt_pos.2 haAa_pos).ne'
    have h2h_ne : (2 : ℝ) ^ h ≠ 0 := by positivity
    field_simp [hsR, hn1ne, hsq_ne, h2h_ne]
  have hs_gt : (2 : ℝ) ^ ps * √(qInt : ℝ) - 1 < (sNat : ℝ) := by
    have h1 : qInt.toNat * 2 ^ (2 * ps) < (sNat + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (qInt.toNat * 2 ^ (2 * ps))
    have h1R : ((2 : ℝ) ^ ps * √(qInt : ℝ)) ^ 2 < ((sNat : ℝ) + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hqR_pos.le, ← pow_mul, mul_comm ps 2]
      have hqNat : ((qInt.toNat : ℕ) : ℝ) = (qInt : ℝ) := by
        have := Int.toNat_of_nonneg hq_pos.le; exact_mod_cast this
      rw [← hqNat, mul_comm]; exact_mod_cast h1
    nlinarith only [h1R, show (0 : ℝ) ≤ (2 : ℝ) ^ ps * √(qInt : ℝ) by positivity,
      show (0 : ℝ) ≤ (sNat : ℝ) + 1 by positivity]
  have hsqrt_err : |((stepNum : ℝ) / (stepDen : ℝ)) / (2 : ℝ) ^ (2 * h) -
      ((n : ℝ) + 1)⁻¹ * centralCutDir A aR j| ≤ η := by
    have hdiv_nn : 0 ≤ ((2 : ℝ) ^ ps * √(qInt : ℝ) - (sNat : ℝ)) / (sNat : ℝ) :=
      div_nonneg (by linarith only [hs_le]) (by positivity)
    rw [hsqrt_rel, abs_mul, abs_mul,
      abs_of_pos (show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity),
      abs_of_nonneg hdiv_nn]
    have hdir := abs_centralCutDir_le_sqrt_trace hApd ha_ne j
    have hratio : ((2 : ℝ) ^ ps * √(qInt : ℝ) - (sNat : ℝ)) / (sNat : ℝ) ≤
        ((2 : ℝ) ^ ps)⁻¹ := by
      calc ((2 : ℝ) ^ ps * √(qInt : ℝ) - (sNat : ℝ)) / (sNat : ℝ)
          ≤ 1 / (sNat : ℝ) := div_le_div_of_nonneg_right (by linarith only [hs_gt]) (by positivity)
        _ ≤ 1 / (2 : ℝ) ^ ps := one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast hs_ge_2ps)
        _ = ((2 : ℝ) ^ ps)⁻¹ := one_div _
    calc ((n : ℝ) + 1)⁻¹ * |centralCutDir A aR j| *
          (((2 : ℝ) ^ ps * √(qInt : ℝ) - (sNat : ℝ)) / (sNat : ℝ))
        ≤ 1 * √A.trace * ((2 : ℝ) ^ ps)⁻¹ :=
          mul_le_mul (mul_le_mul (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
            hdir (abs_nonneg _) (by norm_num)) hratio (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ ps)⁻¹ := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hsqrt_tr (by positivity)
      _ ≤ (2 : ℝ) ^ M * ((2 : ℝ) ^ (2 * h + M + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
            (pow_le_pow_right₀ (by norm_num) hps)) (by positivity)
      _ ≤ η := by
          dsimp only [η]
          rw [pow_add, pow_add, pow_one, mul_inv, mul_inv]
          have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (2 * h) := by positivity
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
          have heq : (2 : ℝ) ^ M * (((2 : ℝ) ^ (2 * h))⁻¹ * ((2 : ℝ) ^ M)⁻¹ * (2 : ℝ)⁻¹) =
              ((2 : ℝ) ^ (2 * h))⁻¹ / 2 := by
            field_simp [hpos1.ne', hpos2.ne']
          rw [heq]; linarith [inv_pos.2 hpos1]
  have hdecomp : scaledVec n h ((List.range n).map fun k ↦
      c.getD k 0 - ((2 : ℤ) ^ (h + ps) * uList.getD k 0) / (((n : ℤ) + 1) * (sNat : ℤ))) j -
      centralCutCenter A cv aR j =
      (((stepNum : ℝ) / (stepDen : ℝ) - ((stepNum / stepDen : ℤ) : ℝ)) /
        (2 : ℝ) ^ (2 * h)) -
      (((stepNum : ℝ) / (stepDen : ℝ)) / (2 : ℝ) ^ (2 * h) -
        ((n : ℝ) + 1)⁻¹ * centralCutDir A aR j) := by
    simp only [scaledVec, hcRaw_j, Int.cast_sub, centralCutCenter, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Fintype.card_fin, cv]
    ring
  rw [hdecomp]
  have htri := abs_sub_le
    (((stepNum : ℝ) / (stepDen : ℝ) - ((stepNum / stepDen : ℤ) : ℝ)) / (2 : ℝ) ^ (2 * h))
    0 (((stepNum : ℝ) / (stepDen : ℝ)) / (2 : ℝ) ^ (2 * h) -
      ((n : ℝ) + 1)⁻¹ * centralCutDir A aR j)
  simp only [sub_zero, zero_sub, abs_neg] at htri
  have hdiv_err' : |((stepNum : ℝ) / (stepDen : ℝ) - ((stepNum / stepDen : ℤ) : ℝ)) /
      (2 : ℝ) ^ (2 * h)| ≤ η := by
    rw [abs_div, abs_sub_comm, ← abs_div]; exact hdiv_err
  linarith

private theorem ellipsoidIntStep_invariant (C : List LinearInequality) (hn_pos : 0 < lpNumVars C)
    {x₀ : Fin (lpNumVars C) → ℝ}
    (hball : {x | (x - x₀) ⬝ᵥ (x - x₀) ≤ (((2 : ℝ) ^ lpSmallRExp (lpBitSize C))⁻¹) ^ 2} ⊆
      perturbedPolytope C ∩ {x | x ⬝ᵥ x ≤ ((2 : ℝ) ^ lpRExp (lpBitSize C)) ^ 2})
    (hη_r : 5 * (lpNumVars C : ℝ) * ((2 : ℝ) ^ (2 * lpHalfPrec (lpBitSize C)))⁻¹ ≤
      1 / (4 * (lpNumVars C : ℝ) * ((lpNumVars C : ℝ) + 1)) *
        (((2 : ℝ) ^ lpSmallRExp (lpBitSize C))⁻¹) ^ 2)
    (hη_c : 4 * ((2 : ℝ) ^ (2 * lpHalfPrec (lpBitSize C)))⁻¹ ≤
      (1 / (4 * (lpNumVars C : ℝ) * ((lpNumVars C : ℝ) + 1))) ^ 2 /
        (4 * (1 + 1 / (4 * (lpNumVars C : ℝ) * ((lpNumVars C : ℝ) + 1))) *
          (2 + 1 / (4 * (lpNumVars C : ℝ) * ((lpNumVars C : ℝ) + 1)))))
    (hη_tr : 5 * (lpNumVars C : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * lpHalfPrec (lpBitSize C)))⁻¹ ≤ 1)
    (t : ℕ) (ht : t ≤ lpNumSteps (lpNumVars C) (lpBitSize C)) (st : EllState)
    (hst : EllInv C t st) :
    EllInv C (t + 1) (ellipsoidIntStep (mkEllParams C) st) := by
  have hx₀_ex : ∃ x : Fin (lpNumVars C) → ℝ,
      x ∈ perturbedPolytope C ∩ {x | x ⬝ᵥ x ≤ ((2 : ℝ) ^ lpRExp (lpBitSize C)) ^ 2} :=
    ⟨x₀, hball (by simp)⟩
  set n := lpNumVars C
  set L := lpBitSize C
  set h := lpHalfPrec L
  set ps := lpSqrtPrec n L
  set N := lpNumSteps n L
  set par := mkEllParams C
  set r : ℝ := ((2 : ℝ) ^ lpSmallRExp L)⁻¹
  set R : ℝ := (2 : ℝ) ^ lpRExp L
  set η : ℝ := ((2 : ℝ) ^ (2 * h))⁻¹
  set P_bd : Set (Fin n → ℝ) := perturbedPolytope C ∩ {x | x ⬝ᵥ x ≤ R ^ 2}
  have hr_pos : 0 < r := by positivity
  have hR_pos : 0 < R := by positivity
  have hη_pos : 0 < η := by positivity
  have hnL : n ≤ L := by unfold n L lpBitSize; omega
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hn_le_2L : (n : ℝ) ≤ (2 : ℝ) ^ L :=
    (by exact_mod_cast hnL : (n : ℝ) ≤ L).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  intro hfalse
  have hst_false : st.1 = false := by
    cases h1 : st.1
    · rfl
    · exfalso; unfold ellipsoidIntStep at hfalse; simp [h1] at hfalse
  obtain ⟨hPshape, hclen, hApd, hPsub, hdet, htr, hcen_bd⟩ := hst hst_false
  set P := st.2.1
  set c := st.2.2
  set A := scaledMat n h P
  set cv := scaledVec n h c
  rcases hfind : par.1.1.1.find? (rowViolated par.1.1.2 par.2.1.1 par.2.1.2 st.2.2) with
    _ | ineq
  · exfalso
    unfold ellipsoidIntStep at hfalse
    simp only [hst_false, Bool.false_eq_true, ↓reduceIte, hfind, Option.elim_none] at hfalse
    exact Bool.noConfusion hfalse
  · have hineq_mem : ineq ∈ C := List.mem_of_find?_eq_some hfind
    have hineq_viol : rowViolated n ((2 : ℤ) ^ (2 * h))
        ((2 : ℤ) ^ (2 * h - lpEpsExp L)) c ineq = true :=
      List.find?_some hfind
    set aList := (List.range n).map fun j ↦ ineq.coeffs.getD j 0
    set aR : Fin n → ℝ := fun j ↦ (ineq.coeffs.getD j.1 0 : ℝ)
    have ha_sep : ∀ x ∈ P_bd, aR ⬝ᵥ x < aR ⬝ᵥ cv := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hineq_mem
      have hx_le : aR ⬝ᵥ x ≤ (C[i].bound : ℝ) + ((2 : ℝ) ^ lpEpsExp L)⁻¹ := by
        simpa [aR, Matrix.mulVec, dotProduct, LPFeasibility.matrix, LPFeasibility.rhs] using
          hx.1 ⟨i, hi⟩
      have hcv_gt : (C[i].bound : ℝ) + ((2 : ℝ) ^ lpEpsExp L)⁻¹ < aR ⬝ᵥ cv := by
        by_contra hle; push Not at hle
        have := (rowViolated_eq_false_iff hineq_mem (c := c)).2 hle
        rw [this] at hineq_viol; exact Bool.noConfusion hineq_viol
      linarith
    have ha_ne : aR ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ := hx₀_ex
      have h := ha_sep x hx
      simp [h0] at h
    set uList := (List.range n).map fun i ↦
      Mathlib.Tactic.Matrix.ListMatrix.dotProduct n (P.getD i []) aList
    set qInt := Mathlib.Tactic.Matrix.ListMatrix.dotProduct n aList uList
    have haList_get : ∀ j < n, aList.getD j 0 = ineq.coeffs.getD j 0 := fun j hj ↦
      getD_map_range _ 0 hj
    have hu_eq : ∀ i : Fin n, (uList.getD i.1 0 : ℝ) = (2 : ℝ) ^ (2 * h) * (A *ᵥ aR) i := by
      intro i
      dsimp only [uList]
      rw [getD_map_range _ 0 i.2, dotProduct_list_eq_sum_fin]
      simp only [A, scaledMat, Matrix.mulVec, dotProduct, Matrix.of_apply, rowEntry,
        Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [haList_get j.1 j.2]
      dsimp only [aR]
      field_simp [(by positivity : (2 : ℝ) ^ (2 * h) ≠ 0)]
    have hq_eq : (qInt : ℝ) = (2 : ℝ) ^ (2 * h) * (aR ⬝ᵥ (A *ᵥ aR)) := by
      dsimp only [qInt]
      rw [dotProduct_list_eq_sum_fin]
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [haList_get i.1 i.2, hu_eq i]; ring
    have ha_norm_ge : (1 : ℝ) ≤ aR ⬝ᵥ aR := by
      have hex : ∃ j : Fin n, ineq.coeffs.getD j.1 0 ≠ 0 := by
        by_contra hall; push Not at hall
        exact ha_ne (funext fun j ↦ by dsimp only [aR]; rw [hall j]; simp)
      obtain ⟨j₀, hj₀⟩ := hex
      have h1 : (1 : ℝ) ≤ (ineq.coeffs.getD j₀.1 0 : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ ineq.coeffs.getD j₀.1 0 ^ 2 := by
          rcases lt_or_gt_of_ne hj₀ with hlt | hgt <;> nlinarith
        exact_mod_cast this
      calc (1 : ℝ) ≤ aR j₀ * aR j₀ := by simpa [aR, sq] using h1
        _ ≤ ∑ j : Fin n, aR j * aR j :=
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ j₀)
    have hA_ge_r2 := posSemidef_sub_sq_smul_one_of_ball_subset hApd hr_pos (hball.trans hPsub)
    have haAa_ge : r ^ 2 ≤ aR ⬝ᵥ (A *ᵥ aR) := by
      have h1 := dotProduct_mulVec_le_of_posSemidef_sub hA_ge_r2 aR
      simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1
      exact (by nlinarith : r ^ 2 ≤ r ^ 2 * (aR ⬝ᵥ aR)).trans h1
    have hq_ge : (1 : ℝ) ≤ (qInt : ℝ) := by
      rw [hq_eq]
      have h2h_ge : 2 * lpSmallRExp L ≤ 2 * h := by dsimp only [h]; unfold lpHalfPrec; omega
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * h) * r ^ 2 := by
        dsimp only [r]; rw [inv_pow, ← pow_mul, mul_comm (lpSmallRExp L) 2,
          ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) h2h_ge
      exact h1.trans (mul_le_mul_of_nonneg_left haAa_ge (by positivity))
    have hq_pos : 0 < qInt := by exact_mod_cast (by linarith : (0 : ℝ) < (qInt : ℝ))
    have hq_not : ¬ qInt ≤ 0 := not_le.2 hq_pos
    set sNat : ℕ := Nat.sqrt (qInt.toNat * 2 ^ (2 * ps))
    have hs_ge_2ps : 2 ^ ps ≤ sNat := by
      rw [Nat.le_sqrt, ← pow_add, show ps + ps = 2 * ps by omega]
      have hq1 : 1 ≤ qInt.toNat := by omega
      exact Nat.le_mul_of_pos_left _ hq1
    have hs_pos : (0 : ℤ) < (sNat : ℤ) := by
      have : 0 < 2 ^ ps := by positivity
      omega
    have hs_not : ¬ (sNat : ℤ) ≤ 0 := not_le.2 hs_pos
    have hnR2_bound : (n : ℝ) * R ^ 2 + 1 ≤ (2 : ℝ) ^ (2 * lpRExp L + L + 1) := by
      dsimp only [R]
      have h1 : (n : ℝ) * ((2 : ℝ) ^ lpRExp L) ^ 2 + 1 ≤
          2 * (2 : ℝ) ^ L * ((2 : ℝ) ^ lpRExp L) ^ 2 := by
        have h2L : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
        have hR1 : (1 : ℝ) ≤ ((2 : ℝ) ^ lpRExp L) ^ 2 :=
          one_le_pow₀ (one_le_pow₀ (by norm_num))
        nlinarith only [hn_le_2L, h2L, hR1]
      calc (n : ℝ) * ((2 : ℝ) ^ lpRExp L) ^ 2 + 1
          ≤ 2 * (2 : ℝ) ^ L * ((2 : ℝ) ^ lpRExp L) ^ 2 := h1
        _ = (2 : ℝ) ^ (2 * lpRExp L + L + 1) := by
            rw [← pow_mul, mul_comm (lpRExp L) 2, pow_add, pow_add, pow_one]; ring
    have htr_bound : A.trace ≤ (2 : ℝ) ^ (2 * N + 2 * lpRExp L + L + 1) := by
      have h4t : (4 : ℝ) ^ t ≤ (2 : ℝ) ^ (2 * N) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc A.trace ≤ (4 : ℝ) ^ t * ((n : ℝ) * R ^ 2 + 1) := by linarith only [htr]
        _ ≤ (2 : ℝ) ^ (2 * N) * (2 : ℝ) ^ (2 * lpRExp L + L + 1) :=
            mul_le_mul h4t hnR2_bound (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (2 * N + 2 * lpRExp L + L + 1) := by rw [← pow_add]; congr 1; omega
    have hsqrt_tr : √A.trace ≤ (2 : ℝ) ^ (N + lpRExp L + L + 1) := by
      rw [Real.sqrt_le_left (by positivity), ← pow_mul]
      exact htr_bound.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    set dDelta : ℤ := 4 * (n : ℤ) * ((n : ℤ) + 1)
    set cRaw : List ℤ := (List.range n).map fun j ↦
      c.getD j 0 - ((2 : ℤ) ^ (h + ps) * uList.getD j 0) / (((n : ℤ) + 1) * (sNat : ℤ))
    set PRaw : List (List ℤ) := ellRawMat n P uList qInt
    have hARaw_symm : (scaledMat n h PRaw).IsSymm := ellRawMat_symm hApd
    have hmat_err : ∀ i j : Fin n,
        |scaledMat n h PRaw i j -
          ((1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) • centralCutShape A aR +
            (4 * (n : ℝ) * η) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ η :=
      ellRawMat_err hn_pos hApd ha_ne hu_eq hq_eq hq_pos
    have hcen_err : ∀ j : Fin n,
        |scaledVec n h cRaw j - centralCutCenter A cv aR j| ≤ 2 * η :=
      ellRawCen_err hApd ha_ne hu_eq hq_eq hq_pos hsqrt_tr
        (by dsimp only [ps, h]; unfold lpSqrtPrec; omega)
    obtain ⟨hARaw_pd, hPsub_raw, hdet_raw, htr_raw, hcen_shift_raw⟩ :=
      perturbed_centralCut_step hApd hARaw_symm ha_ne hr_pos hη_pos hball hPsub
        (fun x hx ↦ (ha_sep x hx).le) hmat_err hcen_err hη_r hη_c hη_tr
    have htr_next : (scaledMat n h PRaw).trace ≤
        (4 : ℝ) ^ (t + 1) * ((n : ℝ) * R ^ 2 + 1) - 1 := by
      calc (scaledMat n h PRaw).trace ≤ 4 * A.trace + 1 := htr_raw
        _ ≤ 4 * ((4 : ℝ) ^ t * ((n : ℝ) * R ^ 2 + 1) - 1) + 1 := by linarith only [htr]
        _ ≤ (4 : ℝ) ^ (t + 1) * ((n : ℝ) * R ^ 2 + 1) - 1 := by
            rw [pow_succ' (4 : ℝ) t]; linarith
    have htr_next_pow : (scaledMat n h PRaw).trace ≤
        (2 : ℝ) ^ (2 * N + 2 * lpRExp L + L + 3) := by
      have h4t1 : (4 : ℝ) ^ (t + 1) ≤ (2 : ℝ) ^ (2 * N + 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (scaledMat n h PRaw).trace
          ≤ (4 : ℝ) ^ (t + 1) * ((n : ℝ) * R ^ 2 + 1) := by linarith only [htr_next]
        _ ≤ (2 : ℝ) ^ (2 * N + 2) * (2 : ℝ) ^ (2 * lpRExp L + L + 1) :=
            mul_le_mul h4t1 hnR2_bound (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (2 * N + 2 * lpRExp L + L + 3) := by rw [← pow_add]; congr 1; omega
    have hPRaw_clamp : ∀ i j : Fin n,
        |rowEntry PRaw i.1 j.1| ≤ (2 : ℤ) ^ lpCapExp n L := fun i j ↦ by
      have hent := abs_entry_le_trace_of_posDef hARaw_pd i j
      have hle : |(rowEntry PRaw i.1 j.1 : ℝ)| / (2 : ℝ) ^ (2 * h) ≤
          (2 : ℝ) ^ (2 * N + 2 * lpRExp L + L + 3) := by
        have h1 : |(rowEntry PRaw i.1 j.1 : ℝ)| / (2 : ℝ) ^ (2 * h) =
            |scaledMat n h PRaw i j| := by
          simp [scaledMat, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * h))]
        rw [h1]; exact hent.trans htr_next_pow
      have hleR : |(rowEntry PRaw i.1 j.1 : ℝ)| ≤ (2 : ℝ) ^ lpCapExp n L := by
        calc |(rowEntry PRaw i.1 j.1 : ℝ)|
            ≤ (2 : ℝ) ^ (2 * N + 2 * lpRExp L + L + 3) * (2 : ℝ) ^ (2 * h) :=
              (div_le_iff₀ (by positivity)).1 hle
          _ = (2 : ℝ) ^ (2 * h + 2 * N + 2 * lpRExp L + L + 3) := by
              rw [← pow_add]; congr 1; omega
          _ ≤ (2 : ℝ) ^ lpCapExp n L :=
              pow_le_pow_right₀ (by norm_num) (by unfold lpCapExp; omega)
      exact_mod_cast hleR
    have hcen_next_bd : ∀ j : Fin n, |scaledVec n h cRaw j| ≤
        ((t + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (t + 1) * ((n : ℝ) * R ^ 2 + 1) + 1) := fun j ↦ by
      have h1 := hcen_bd j
      have h2 := hcen_shift_raw j
      have htri : |scaledVec n h cRaw j| ≤ |scaledVec n h cRaw j - cv j| + |cv j| := by
        simpa [sub_add_cancel] using abs_add_le (scaledVec n h cRaw j - cv j) (cv j)
      have hsq_le : √A.trace ≤ (2 : ℝ) ^ t * ((n : ℝ) * R ^ 2 + 1) := by
        have hge1 : (1 : ℝ) ≤ (n : ℝ) * R ^ 2 + 1 := by nlinarith only [hnR, sq_nonneg R]
        rw [Real.sqrt_le_left (by positivity), mul_pow, ← pow_mul,
          show (2 : ℝ) ^ (t * 2) = (4 : ℝ) ^ t by rw [mul_comm, pow_mul]; norm_num]
        exact (by linarith only [htr] : A.trace ≤ (4 : ℝ) ^ t * ((n : ℝ) * R ^ 2 + 1)).trans
          (mul_le_mul_of_nonneg_left (by nlinarith only [hge1]) (by positivity))
      have hmono : (2 : ℝ) ^ t * ((n : ℝ) * R ^ 2 + 1) + 1 ≤
          (2 : ℝ) ^ (t + 1) * ((n : ℝ) * R ^ 2 + 1) + 1 := by
        rw [pow_succ' (2 : ℝ) t]
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ t * ((n : ℝ) * R ^ 2 + 1) by positivity]
      have hprev : (t : ℝ) * ((2 : ℝ) ^ t * ((n : ℝ) * R ^ 2 + 1) + 1) ≤
          (t : ℝ) * ((2 : ℝ) ^ (t + 1) * ((n : ℝ) * R ^ 2 + 1) + 1) :=
        mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg t)
      push_cast; linarith
    have hcRaw_clamp : ∀ j : Fin n,
        |cRaw.getD j.1 0| ≤ (2 : ℤ) ^ lpCapExp n L := fun j ↦ by
      have h1 := hcen_next_bd j
      have ht1_le : ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
        have : t + 1 ≤ 2 ^ (N + 1) := (by omega : t + 1 ≤ N + 1).trans Nat.lt_two_pow_self.le
        exact_mod_cast this
      have h2t1 : (2 : ℝ) ^ (t + 1) * ((n : ℝ) * R ^ 2 + 1) + 1 ≤
          (2 : ℝ) ^ (N + 2 * lpRExp L + L + 3) := by
        have h2a : (2 : ℝ) ^ (t + 1) ≤ (2 : ℝ) ^ (N + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc (2 : ℝ) ^ (t + 1) * ((n : ℝ) * R ^ 2 + 1) + 1
            ≤ (2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (2 * lpRExp L + L + 1) + 1 := by
              have := mul_le_mul h2a hnR2_bound (by positivity) (by positivity)
              linarith
          _ = (2 : ℝ) ^ (N + 2 * lpRExp L + L + 2) + 1 := by
              rw [← pow_add, show N + 1 + (2 * lpRExp L + L + 1) = N + 2 * lpRExp L + L + 2 by
                omega]
          _ ≤ 2 * (2 : ℝ) ^ (N + 2 * lpRExp L + L + 2) := by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ (N + 2 * lpRExp L + L + 2) :=
                one_le_pow₀ (by norm_num)
              linarith
          _ = (2 : ℝ) ^ (N + 2 * lpRExp L + L + 3) := by
              rw [show N + 2 * lpRExp L + L + 3 = (N + 2 * lpRExp L + L + 2) + 1 by omega,
                pow_succ' (2 : ℝ) (N + 2 * lpRExp L + L + 2)]
      have hleR : |(cRaw.getD j.1 0 : ℝ)| ≤ (2 : ℝ) ^ lpCapExp n L := by
        have hsc : |(cRaw.getD j.1 0 : ℝ)| / (2 : ℝ) ^ (2 * h) = |scaledVec n h cRaw j| := by
          simp [scaledVec, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * h))]
        have hprod : |scaledVec n h cRaw j| ≤ (2 : ℝ) ^ (2 * N + 2 * lpRExp L + L + 4) := by
          calc |scaledVec n h cRaw j|
              ≤ (2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (N + 2 * lpRExp L + L + 3) :=
                h1.trans (mul_le_mul ht1_le h2t1 (by positivity) (by positivity))
            _ = (2 : ℝ) ^ (2 * N + 2 * lpRExp L + L + 4) := by rw [← pow_add]; congr 1; omega
        calc |(cRaw.getD j.1 0 : ℝ)|
            ≤ (2 : ℝ) ^ (2 * N + 2 * lpRExp L + L + 4) * (2 : ℝ) ^ (2 * h) :=
              (div_le_iff₀ (by positivity)).1 (hsc.symm ▸ hprod)
          _ = (2 : ℝ) ^ (2 * h + 2 * N + 2 * lpRExp L + L + 4) := by
              rw [← pow_add]; congr 1; omega
          _ ≤ (2 : ℝ) ^ lpCapExp n L :=
              pow_le_pow_right₀ (by norm_num) (by unfold lpCapExp; omega)
      exact_mod_cast hleR
    have hPNext_eq :
        (if n ≤ 1 then
          tabulateTable n n fun i j ↦
            clampInt par.2.2.2 (if i = j then
              ((dDelta + 1) * rowEntry P i j) / (4 * dDelta) + 4 * (n : ℤ)
            else ((dDelta + 1) * rowEntry P i j) / (4 * dDelta))
        else
          tabulateTable n n fun i j ↦
            let numScale : ℤ := (dDelta + 1) * ((n : ℤ) * (n : ℤ))
            let den : ℤ := dDelta * ((n : ℤ) * (n : ℤ) - 1) * ((n : ℤ) + 1) * qInt
            let base := (numScale * (((n : ℤ) + 1) * qInt * rowEntry P i j -
              2 * uList.getD i 0 * uList.getD j 0)) / den
            clampInt par.2.2.2 (if i = j then base + 4 * (n : ℤ) else base)) = PRaw := by
      have hPRaw_shape : IsTableShape n n PRaw := by
        dsimp only [PRaw, ellRawMat]; split_ifs <;> exact isTableShape_tabulateTable n n _
      refine eq_of_isTableShape_of_rowEntry_eq
        (by split_ifs <;> exact isTableShape_tabulateTable n n _)
        hPRaw_shape fun i hi j hj ↦ ?_
      have hcl := hPRaw_clamp ⟨i, hi⟩ ⟨j, hj⟩
      dsimp only [PRaw, ellRawMat, par, mkEllParams] at hcl ⊢
      by_cases hn1 : n ≤ 1
      · simp only [hn1, ↓reduceIte] at hcl ⊢
        rw [rowEntry_tabulateTable_of_lt _ hi hj] at hcl ⊢
        rw [rowEntry_tabulateTable_of_lt _ hi hj]
        exact clampInt_eq_self hcl
      · simp only [hn1, ↓reduceIte] at hcl ⊢
        rw [rowEntry_tabulateTable_of_lt _ hi hj] at hcl ⊢
        rw [rowEntry_tabulateTable_of_lt _ hi hj]
        exact clampInt_eq_self hcl
    have hcNext_eq :
        ((List.range n).map fun j ↦
          clampInt par.2.2.2 (c.getD j 0 -
            (par.2.2.1 * uList.getD j 0) / (((n : ℤ) + 1) * (sNat : ℤ)))) = cRaw := by
      refine List.ext_getElem (by simp [cRaw]) fun j hj1 hj2 ↦ ?_
      have hj : j < n := by simpa using hj1
      simp only [cRaw, List.getElem_map, List.getElem_range]
      have hcl := hcRaw_clamp ⟨j, hj⟩
      rw [getD_map_range _ 0 hj] at hcl
      dsimp only [par, mkEllParams]
      exact clampInt_eq_self hcl
    have hPNext_shape : IsTableShape n n PRaw := by
      dsimp only [PRaw, ellRawMat]; split_ifs <;> exact isTableShape_tabulateTable n n _
    have hdet_next : (scaledMat n h PRaw).det ≤
        Real.exp (-((t + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n) := by
      calc (scaledMat n h PRaw).det
          ≤ Real.exp (-1 / (2 * ((n : ℝ) + 1))) * A.det := hdet_raw.le
        _ ≤ Real.exp (-1 / (2 * ((n : ℝ) + 1))) *
            (Real.exp (-(t : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n)) :=
            mul_le_mul_of_nonneg_left hdet (Real.exp_pos _).le
        _ = Real.exp (-((t + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
    have hstep_eq : ellipsoidIntStep par st = (false, PRaw, cRaw) := by
      unfold ellipsoidIntStep
      simp only [hst_false, Bool.false_eq_true, ↓reduceIte, hfind, Option.elim_some]
      rw [ite_eq_right (show ¬ Mathlib.Tactic.Matrix.ListMatrix.dotProduct par.1.1.2
            ((List.range par.1.1.2).map fun j ↦ ineq.coeffs.getD j 0)
            ((List.range par.1.1.2).map fun i ↦
              Mathlib.Tactic.Matrix.ListMatrix.dotProduct par.1.1.2 (st.2.1.getD i [])
                ((List.range par.1.1.2).map fun j ↦ ineq.coeffs.getD j 0)) ≤ 0 from hq_not),
          ite_eq_right (show ¬ ((Nat.sqrt ((Mathlib.Tactic.Matrix.ListMatrix.dotProduct
            par.1.1.2 ((List.range par.1.1.2).map fun j ↦ ineq.coeffs.getD j 0)
            ((List.range par.1.1.2).map fun i ↦
              Mathlib.Tactic.Matrix.ListMatrix.dotProduct par.1.1.2 (st.2.1.getD i [])
                ((List.range par.1.1.2).map fun j ↦ ineq.coeffs.getD j 0))).toNat *
            2 ^ (2 * par.1.2.2)) : ℤ) ≤ 0) from hs_not)]
      exact Prod.ext rfl (Prod.ext hPNext_eq hcNext_eq)
    rw [hstep_eq]
    exact ⟨hPNext_shape, by simp [cRaw, n], hARaw_pd, hPsub_raw, hdet_next, htr_next, hcen_next_bd⟩

/-- **Soundness and completeness of `lpFeasibleDecider`**:
`lpFeasibleDecider C = true ↔ C ∈ LPFeasibility`. -/
theorem lpFeasibleDecider_spec (C : List LinearInequality) :
    lpFeasibleDecider C = true ↔ C ∈ LPFeasibility := by
  unfold lpFeasibleDecider
  set n := lpNumVars C
  by_cases hn0 : n = 0
  · simp only [hn0, ↓reduceIte, List.all_eq_true, decide_eq_true_eq]
    have hrow0 : ∀ c ∈ C, c.coeffs.length = 0 := fun c hc ↦
      Nat.eq_zero_of_le_zero (hn0 ▸ lpNumVars_ge_length hc)
    constructor
    · intro h
      refine ⟨fun _ ↦ 0, fun c hc ↦ ?_⟩
      simpa [hrow0 c hc] using h c hc
    · rintro ⟨x, hx⟩ c hc
      have h1 := hx c hc
      simp only [hrow0 c hc, Finset.range_zero, Finset.sum_empty] at h1
      exact_mod_cast h1
  · simp only [hn0, ↓reduceIte]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    set L := lpBitSize C
    set h := lpHalfPrec L
    set ps := lpSqrtPrec n L
    set N := lpNumSteps n L
    set par := mkEllParams C
    set init := mkEllInit C
    have hL_pos : 0 < L := by unfold L lpBitSize; omega
    have hnL : n ≤ L := by unfold n L lpBitSize; omega
    -- **Direction 1 (Soundness)**: `found = true` implies the current center lies in
    -- `perturbedPolytope C`, which is impossible if `C ∉ LPFeasibility`!
    have hsound : ∀ t : ℕ, ((ellipsoidIntStep par)^[t] init).1 = true → C ∈ LPFeasibility := by
      intro t ht
      by_contra hnot
      have hempty := perturbedPolytope_empty_of_notMem hnot
      -- Induct on `t`: `init.1 = false`, so the first step setting `found = true` had
      -- `C.find? (rowViolated ...) = none`, giving a point in `perturbedPolytope C`!
      have hex : ∀ k : ℕ, ((ellipsoidIntStep par)^[k] init).1 = true →
          ∃ x : Fin n → ℝ, x ∈ perturbedPolytope C := by
        intro k
        induction k with
        | zero => intro h0; simp [init, mkEllInit] at h0
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          intro hk1
          set st := (ellipsoidIntStep par)^[k] init
          cases hst1 : st.1
          · unfold ellipsoidIntStep at hk1
            simp only [hst1, Bool.false_eq_true, ↓reduceIte] at hk1
            cases hfind : par.1.1.1.find? (rowViolated par.1.1.2 par.2.1.1 par.2.1.2 st.2.2) with
            | none =>
              refine ⟨scaledVec n h st.2.2, fun i ↦ ?_⟩
              have hfalse := List.find?_eq_none.1 hfind C[i.1] (List.getElem_mem i.2)
              have hiff := (rowViolated_eq_false_iff (List.getElem_mem i.2) (c := st.2.2)).1
                (Bool.eq_false_iff.2 hfalse)
              simpa [Matrix.mulVec, dotProduct, LPFeasibility.matrix, LPFeasibility.rhs] using hiff
            | some ineq =>
              simp only [hfind, Option.elim_some] at hk1
              split_ifs at hk1 <;> simp [hst1] at hk1
          · exact ih hst1
      obtain ⟨x, hx⟩ := hex t ht
      rw [hempty] at hx
      exact hx
    constructor
    · exact hsound (N + 1)
    · -- **Direction 2 (Completeness)**: if `C ∈ LPFeasibility`, maintain the finite-precision
      -- ellipsoid invariant across `N + 1` steps; if `found` stays `false`, the determinant shrinks
      -- below `r^{2n}`, contradicting `B(x₀, r) ⊆ E(A_N, c_N')`!
      intro hC
      obtain ⟨x₀, hball⟩ := exists_ball_subset_perturbedPolytope hC
      set r : ℝ := ((2 : ℝ) ^ lpSmallRExp L)⁻¹
      set R : ℝ := (2 : ℝ) ^ lpRExp L
      set η : ℝ := ((2 : ℝ) ^ (2 * h))⁻¹
      set P_bd : Set (Fin n → ℝ) :=
        perturbedPolytope C ∩ {x | x ⬝ᵥ x ≤ R ^ 2}
      have hr_pos : 0 < r := by positivity
      have hR_pos : 0 < R := by positivity
      have hη_pos : 0 < η := by positivity
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hn_le_2L : (n : ℝ) ≤ (2 : ℝ) ^ L :=
        (by exact_mod_cast hnL : (n : ℝ) ≤ L).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
      -- Precision inequalities for `perturbed_centralCut_step`.
      have hη_r : 5 * (n : ℝ) * η ≤ 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) * r ^ 2 := by
        dsimp only [η, r]
        rw [inv_pow, ← pow_mul, mul_comm (lpSmallRExp L) 2, one_div,
          mul_comm ((4 * (n : ℝ) * ((n : ℝ) + 1))⁻¹),
          ← div_eq_mul_inv ((2 : ℝ) ^ (2 * lpSmallRExp L))⁻¹,
          le_div_iff₀ (by positivity)]
        have h4n : 4 * (n : ℝ) * ((n : ℝ) + 1) * (5 * (n : ℝ)) ≤ (2 : ℝ) ^ (4 * L + 8) := by
          have hn1 : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ L := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num); linarith
          calc 4 * (n : ℝ) * ((n : ℝ) + 1) * (5 * (n : ℝ))
              ≤ 4 * (2 : ℝ) ^ L * (2 * (2 : ℝ) ^ L) * (5 * (2 : ℝ) ^ L) := by gcongr
            _ = 40 * ((2 : ℝ) ^ L) ^ 3 := by ring
            _ ≤ 256 * ((2 : ℝ) ^ L) ^ 4 := by
                have : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
                nlinarith [pow_pos (by positivity : (0 : ℝ) < 2 ^ L) 3]
            _ = (2 : ℝ) ^ (4 * L + 8) := by
                rw [pow_add, ← pow_mul, mul_comm L 4]; norm_num; ring
        have h2h : 2 * h = 2 * lpSmallRExp L + (4 * L + 8) := by
          dsimp only [h]; unfold lpHalfPrec; omega
        rw [h2h, pow_add, mul_inv]
        have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (2 * lpSmallRExp L) := by positivity
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (4 * L + 8) := by positivity
        calc 5 * (n : ℝ) * (((2 : ℝ) ^ (2 * lpSmallRExp L))⁻¹ * ((2 : ℝ) ^ (4 * L + 8))⁻¹) *
              (4 * (n : ℝ) * ((n : ℝ) + 1))
            = (4 * (n : ℝ) * ((n : ℝ) + 1) * (5 * (n : ℝ))) * ((2 : ℝ) ^ (4 * L + 8))⁻¹ *
              ((2 : ℝ) ^ (2 * lpSmallRExp L))⁻¹ := by ring
          _ ≤ (2 : ℝ) ^ (4 * L + 8) * ((2 : ℝ) ^ (4 * L + 8))⁻¹ *
              ((2 : ℝ) ^ (2 * lpSmallRExp L))⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4n (by positivity))
                (by positivity)
          _ = ((2 : ℝ) ^ (2 * lpSmallRExp L))⁻¹ := by rw [mul_inv_cancel₀ hpos2.ne', one_mul]
      have hη_c : 4 * η ≤ (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) ^ 2 /
          (4 * (1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) *
            (2 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)))) := by
        set δ : ℝ := 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))
        have hδ_pos : 0 < δ := by positivity
        have hδ_le : δ ≤ 1 / 8 := by
          dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hden_le : 4 * (1 + δ) * (2 + δ) ≤ 16 := by nlinarith
        have hδ_ge : ((2 : ℝ) ^ (2 * L + 4))⁻¹ ≤ δ := by
          dsimp only [δ]; rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
          have hn1 : (n : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ L := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num); linarith
          calc 4 * (n : ℝ) * ((n : ℝ) + 1) ≤ 4 * (2 : ℝ) ^ L * (2 * (2 : ℝ) ^ L) := by gcongr
            _ = 8 * ((2 : ℝ) ^ L) ^ 2 := by ring
            _ ≤ 16 * ((2 : ℝ) ^ L) ^ 2 := by nlinarith [sq_nonneg ((2 : ℝ) ^ L)]
            _ = (2 : ℝ) ^ (2 * L + 4) := by rw [pow_add, ← pow_mul, mul_comm L 2]; norm_num; ring
        have h2h_ge : 4 * L + 14 ≤ 2 * h := by
          dsimp only [h]; unfold lpHalfPrec lpSmallRExp lpDetExp; omega
        have h4η : 4 * η ≤ ((2 : ℝ) ^ (4 * L + 12))⁻¹ := by
          dsimp only [η]
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
          have hpow : (2 : ℝ) ^ 2 * (2 : ℝ) ^ (4 * L + 12) ≤ (2 : ℝ) ^ (2 * h) := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          calc (2 : ℝ) ^ 2
              = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (4 * L + 12) * ((2 : ℝ) ^ (4 * L + 12))⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
            _ ≤ (2 : ℝ) ^ (2 * h) * ((2 : ℝ) ^ (4 * L + 12))⁻¹ :=
                mul_le_mul_of_nonneg_right hpow (by positivity)
            _ = ((2 : ℝ) ^ (4 * L + 12))⁻¹ * (2 : ℝ) ^ (2 * h) := mul_comm _ _
        calc 4 * η ≤ ((2 : ℝ) ^ (4 * L + 12))⁻¹ := h4η
          _ = (((2 : ℝ) ^ (2 * L + 4))⁻¹) ^ 2 / 16 := by
              rw [inv_pow, ← pow_mul, div_eq_mul_inv, ← mul_inv,
                show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]
              congr 2; ring
          _ ≤ δ ^ 2 / 16 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hδ_ge 2)
              (by norm_num)
          _ ≤ δ ^ 2 / (4 * (1 + δ) * (2 + δ)) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
      have hη_tr : 5 * (n : ℝ) ^ 2 * η ≤ 1 := by
        have h1 : 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) * r ^ 2 ≤ 1 / (n : ℝ) := by
          have hr1 : r ^ 2 ≤ 1 := pow_le_one₀ hr_pos.le
            (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
          calc 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) * r ^ 2
              ≤ 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) * 1 :=
                mul_le_mul_of_nonneg_left hr1 (by positivity)
            _ ≤ 1 / (n : ℝ) := by
                rw [mul_one, one_div_le_one_div (by positivity) (by positivity)]; nlinarith
        have h2 : (n : ℝ) * (5 * (n : ℝ) * η) ≤ (n : ℝ) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hη_r.trans h1) (by positivity)
        rw [mul_one_div_cancel (by positivity)] at h2
        linarith
      -- Loop invariant for `t ≤ N + 1` whenever `found` is still `false`.
      have hInv0 : EllInv C 0 init := by
        intro _
        have hP0_eq : scaledMat n h init.2.1 = (R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j
          simp only [scaledMat, Matrix.of_apply, init, mkEllInit, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul]
          rw [rowEntry_tabulateTable_of_lt _ i.2 j.2]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, mul_one]
            dsimp only [R, h, L]
            rw [← pow_mul, mul_comm (lpRExp (lpBitSize C)) 2, Int.cast_pow, Int.cast_ofNat,
              pow_add, mul_div_cancel_left₀ _ (by positivity)]
          · have hij' : i.1 ≠ j.1 := fun h' ↦ hij (Fin.ext h')
            simp [hij, hij']
        have hc0_eq : scaledVec n h init.2.2 = 0 := by
          funext j
          simp only [scaledVec, init, mkEllInit, Pi.zero_apply]
          rw [List.getD_eq_getElem _ 0 (by simp [n, j.2])]
          simp
        refine ⟨isTableShape_tabulateTable n n _, by simp [init, mkEllInit], ?_, ?_, ?_, ?_, ?_⟩
        · rw [hP0_eq]; exact PosDef.sq_smul_one hR_pos.ne'
        · rw [hP0_eq, hc0_eq, ellipsoid_sq_smul_one hR_pos.ne']
          intro x hx; simpa using hx.2
        · rw [hP0_eq, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul,
            mul_comm 2 n]
          simp only [R, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, one_mul]
          exact le_rfl
        · rw [hP0_eq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
          simp; linarith
        · intro j; rw [hc0_eq]; simp
      -- Induct up to `N + 1`, then derive a determinant contradiction if `found = false`.
      have hInvAll : ∀ t ≤ N + 1, EllInv C t ((ellipsoidIntStep par)^[t] init) := by
        intro t
        induction t with
        | zero => intro _; simpa using hInv0
        | succ t ih =>
          intro ht
          rw [Function.iterate_succ_apply']
          have htN : t ≤ lpNumSteps (lpNumVars C) (lpBitSize C) := by
            dsimp only [N, n, L] at ht; omega
          exact ellipsoidIntStep_invariant C hn_pos hball hη_r hη_c hη_tr t htN _ (ih (by omega))
      by_contra hnot_true
      have hfalse : ((ellipsoidIntStep par)^[N + 1] init).1 = false :=
        Bool.eq_false_iff.2 hnot_true
      obtain ⟨_, _, hApd, hPsub, hdet, _, _⟩ := hInvAll (N + 1) le_rfl hfalse
      have hA_ge_r2 := posSemidef_sub_sq_smul_one_of_ball_subset hApd hr_pos (hball.trans hPsub)
      have hdet_lb : r ^ (2 * n) ≤
        (scaledMat n h ((ellipsoidIntStep par)^[N + 1] init).2.1).det := by
        have h1 := det_le_det_of_posSemidef_sub (PosDef.sq_smul_one hr_pos.ne') hApd hA_ge_r2
        rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul] at h1
        exact h1
      have hcomb : r ^ (2 * n) ≤
        Real.exp (-((N + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ (2 * n) :=
        hdet_lb.trans hdet
      -- Contradiction: `(R / r)^{2n} = 2^{2n (RExp + rExp)} < exp ((N + 1) / (2(n + 1)))`!
      have hratio : (R / r) ^ (2 * n) < Real.exp (((N + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) := by
        have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
          have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
        have hexp_ge : (2 * n * (lpRExp L + lpSmallRExp L) : ℝ) <
            ((N + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1)) := by
          rw [lt_div_iff₀ (by positivity)]
          dsimp only [N]; unfold lpNumSteps; push_cast; nlinarith
        calc (R / r) ^ (2 * n)
            = (2 : ℝ) ^ (2 * n * (lpRExp L + lpSmallRExp L)) := by
              dsimp only [R, r]; rw [div_inv_eq_mul, ← pow_add, ← pow_mul]
              congr 1; ring
          _ < (Real.exp 1) ^ (2 * n * (lpRExp L + lpSmallRExp L)) :=
              pow_lt_pow_left₀ h2_lt_e (by norm_num) (by
                have : 0 < lpRExp L + lpSmallRExp L := by unfold lpRExp; omega
                positivity)
          _ = Real.exp ((2 * n * (lpRExp L + lpSmallRExp L) : ℕ) : ℝ) := by
              rw [← Real.exp_nat_mul, mul_one]
          _ < Real.exp (((N + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) :=
              Real.exp_lt_exp.2 (by exact_mod_cast hexp_ge)
      have hmul : Real.exp (((N + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) * r ^ (2 * n) ≤
          R ^ (2 * n) := by
        have h1 := mul_le_mul_of_nonneg_left hcomb
          (Real.exp_pos (((N + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1)))).le
        rw [← mul_assoc, ← Real.exp_add, show ((N + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1)) +
          -((N + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1)) = 0 by ring, Real.exp_zero, one_mul] at h1
        exact h1
      rw [div_pow, div_lt_iff₀ (by positivity)] at hratio
      linarith

/-- Clamping an integer to `[-M, M]` bounds its absolute value by `M` when `0 ≤ M`. -/
theorem abs_clampInt_le {M x : ℤ} (hM : 0 ≤ M) : |clampInt M x| ≤ M := by
  unfold clampInt; split_ifs <;> rw [abs_le] <;> omega

/-- Shape and clamped entry-magnitude invariant preserved unconditionally by `ellipsoidIntStep`. -/
@[expose] def EllCapInv (C : List LinearInequality) (st : EllState) : Prop :=
  IsTableShape (lpNumVars C) (lpNumVars C) st.2.1 ∧ st.2.2.length = lpNumVars C ∧
  (∀ row ∈ st.2.1, ∀ z ∈ row, |z| ≤ (2 : ℤ) ^ lpCapExp (lpNumVars C) (lpBitSize C)) ∧
  ∀ z ∈ st.2.2, |z| ≤ (2 : ℤ) ^ lpCapExp (lpNumVars C) (lpBitSize C)

/-- `mkEllInit C` satisfies `EllCapInv C`. -/
theorem mkEllInit_capInv (C : List LinearInequality) : EllCapInv C (mkEllInit C) := by
  refine ⟨isTableShape_tabulateTable _ _ _, by simp [mkEllInit], fun row hrow z hz ↦ ?_,
    fun z hz ↦ by obtain ⟨_, rfl⟩ := List.mem_replicate.1 hz; simp⟩
  obtain ⟨i, j, hi, hj, hzij⟩ := exists_rowEntry_eq_of_mem hrow hz
  have hi' : i < lpNumVars C := by simpa [mkEllInit] using hi
  have hj' : j < lpNumVars C := by
    have := (isTableShape_tabulateTable (lpNumVars C) (lpNumVars C) (fun i j ↦
      if i = j then (2 : ℤ) ^ (2 * lpHalfPrec (lpBitSize C) + 2 * lpRExp (lpBitSize C))
      else 0)).2 row hrow; omega
  rw [← hzij]; dsimp only [mkEllInit]; rw [rowEntry_tabulateTable_of_lt _ hi' hj']
  split_ifs
  · rw [abs_of_pos (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by unfold lpCapExp; omega)
  · simp

/-- `ellipsoidIntStep (mkEllParams C)` unconditionally preserves `EllCapInv C`. -/
theorem ellipsoidIntStep_capInv (C : List LinearInequality) {st : EllState}
    (hst : EllCapInv C st) : EllCapInv C (ellipsoidIntStep (mkEllParams C) st) := by
  unfold ellipsoidIntStep; dsimp only
  cases hst1 : st.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (mkEllParams C).1.1.1.find? (rowViolated (mkEllParams C).1.1.2
        (mkEllParams C).2.1.1 (mkEllParams C).2.1.2 st.2.2) with
    | none => exact hst
    | some ineq =>
      dsimp only [Option.elim_some]; split_ifs
      all_goals first | exact hst | exact ⟨isTableShape_tabulateTable _ _ _,
        by simp [mkEllParams], fun row hrow z hz ↦ by
          dsimp only [mkEllParams] at hrow ⊢
          obtain ⟨i, j, hi, hj, hzij⟩ := exists_rowEntry_eq_of_mem hrow hz
          have hi' : i < lpNumVars C := by simpa using hi
          have hj' : j < lpNumVars C := by
            have := (isTableShape_tabulateTable (lpNumVars C) (lpNumVars C) _).2 row hrow; omega
          rw [← hzij, rowEntry_tabulateTable_of_lt _ hi' hj']
          exact abs_clampInt_le (by positivity),
        fun z hz ↦ by
          dsimp only [mkEllParams] at hz ⊢
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 hz; exact abs_clampInt_le (by positivity)⟩
  · simp only [↓reduceIte]; exact hst

end Papers.arxiv_2509_26248
