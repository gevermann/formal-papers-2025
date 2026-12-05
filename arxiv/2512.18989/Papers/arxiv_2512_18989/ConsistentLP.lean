module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youzhi Zhang, "Co-opetition Equilibrium in
   Adversarial Team Games with Heterogeneous Utilities", arXiv:2512.18989,
   https://arxiv.org/abs/2512.18989. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18989.Consistent
public import CslibFrontier.Algorithms.Lean.Simplex.Minimax
public import CslibFrontier.GameTheory.Bimatrix.FNP
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Simplex Solver and Polynomial-Time LP Reduction (Theorem 7)

Formalizes Theorem 7 (`\label{theorem_polynomial}`, `main.tex:974-978, 1479-1488`):

1. **Executable exact rational solver (`solveConsistentTMCoE`)**: delegates to
   `Cslib.Algorithms.Lean.Simplex.solveGame` on the negated team-total payoff matrix and proves
   that the returned exact rational strategy pair `(x_T, x_n)` forms both a two-player Nash
   equilibrium and a **TMCoE** of any consistent-constraint zero-sum adversarial team game
   (`solveConsistentTMCoE_isTMCoE`).
2. **Polynomial-time reduction to zero-sum bimatrix games and LP feasibility**:
   - Encodes normal-form integer-payoff zero-sum adversarial team games as
     `ConsistentZeroSumCode` and proves polynomial-time (`ComputableInPolyTime`) construction of
     the induced two-player zero-sum `BimatrixCode` (`computableInPolyTime_toZeroSumBimatrix`) and
     of the explicit linear-size primal-dual integer linear inequality system
     `primalDualLPSystem` (`length_primalDualLPSystem`, `computableInPolyTime_primalDualLPSystem`,
     `computableInPolyTime_consistentToLP`).
   - Proves constructive feasibility `primalDualLPSystem A ∈ LPFeasibility`
     (`primalDualLPSystem_mem_LPFeasibility`) and soundness: every rational solution of
     `primalDualLPSystem A` is a two-player Nash equilibrium and **TMCoE**
     (`isTMCoE_of_primalDualLPSystem_solution`).
-/

public section

namespace Papers.arxiv_2512_18989

open Cslib.GameTheory Cslib.Complexity Cslib.Algorithms.Lean.Simplex Finset Function Matrix
  Turing.MultiTapeTM ComputableInPolyTime

universe u v

/-! ### Exact rational simplex solver for consistent zero-sum adversarial team games -/

section Theorem7Solver

variable {T : Type u} {A : T → Type v} {B : Type v}
variable [Fintype T] [DecidableEq T] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [Fintype B]

/-- Exact rational TMCoE solver for finite nonempty zero-sum adversarial team games with consistent
constraints, delegating to the verified Bland-rule simplex zero-sum game solver
`Cslib.Algorithms.Lean.Simplex.solveGame` on the negated team-total payoff matrix. -/
noncomputable def solveConsistentTMCoE
    (M : Matrix (∀ i, A i) B ℚ) :
    ((∀ i, A i) → ℚ) × (B → ℚ) × ℚ :=
  let eA := Fintype.equivFin (∀ i, A i)
  let eB := Fintype.equivFin B
  let L : Fin (Fintype.card (∀ i, A i)) → Fin (Fintype.card B) → ℚ :=
    fun i j ↦ -M (eA.symm i) (eB.symm j)
  let sol := solveGame L
  (fun aT ↦ sol.row (eA aT), fun b ↦ sol.col (eB b), -sol.value)

/-- **Theorem 7 (verified exact rational solver, `main.tex:974-978, 1479-1488`)**: for any finite
nonempty zero-sum adversarial team game `G` satisfying consistent constraints Eq. (4) with rational
team-total payoff matrix `M`, `solveConsistentTMCoE M` produces exact rational mixed strategies
`(x_T, x_n)` forming both a two-player Nash equilibrium and a **TMCoE** of `G`, attaining exact
value `v`. -/
theorem solveConsistentTMCoE_isTMCoE [Nonempty (∀ i, A i)] [Nonempty B]
    {G : AdversarialTeamGame T A B} (hzero : G.IsZeroSum) (hcons : G.HasConsistentConstraints)
    (M : Matrix (∀ i, A i) B ℚ)
    (hM : ∀ aT b, G.teamTotalUtility aT b = (M aT b : ℝ)) :
    let res := solveConsistentTMCoE M
    let xT : (∀ i, A i) → ℝ := fun aT ↦ (res.1 aT : ℝ)
    let xn : B → ℝ := fun b ↦ (res.2.1 b : ℝ)
    G.IsTwoPlayerNash xT xn ∧ G.IsTMCoE xT xn ∧
      G.expectedTeamTotalUtility xT xn = (res.2.2 : ℝ) := by
  dsimp only [solveConsistentTMCoE]
  set eA := Fintype.equivFin (∀ i, A i)
  set eB := Fintype.equivFin B
  have : NeZero (Fintype.card (∀ i, A i)) := ⟨Fintype.card_ne_zero⟩
  have : NeZero (Fintype.card B) := ⟨Fintype.card_ne_zero⟩
  set L : Fin (Fintype.card (∀ i, A i)) → Fin (Fintype.card B) → ℚ :=
    fun i j ↦ -M (eA.symm i) (eB.symm j)
  obtain ⟨hrow0, hrow1, hrow_le, hcol0, hcol1, hcol_ge⟩ := solveGame_spec L
  set sol := solveGame L
  let xT : (∀ i, A i) → ℝ := fun aT ↦ (sol.row (eA aT) : ℝ)
  let xn : B → ℝ := fun b ↦ (sol.col (eB b) : ℝ)
  let v : ℝ := ((-sol.value : ℚ) : ℝ)
  have hxT_mix : IsMixedStrategy xT := by
    rw [isMixedStrategy_iff]
    refine ⟨fun aT ↦ Rat.cast_nonneg.2 (hrow0 (eA aT)), ?_⟩
    have hsum : ∑ aT, xT aT = ((∑ i, sol.row i : ℚ) : ℝ) := by
      rw [Rat.cast_sum, ← eA.sum_comp]
    rw [hsum, hrow1, Rat.cast_one]
  have hxn_mix : IsMixedStrategy xn := by
    rw [isMixedStrategy_iff]
    refine ⟨fun b ↦ Rat.cast_nonneg.2 (hcol0 (eB b)), ?_⟩
    have hsum : ∑ b, xn b = ((∑ j, sol.col j : ℚ) : ℝ) := by
      rw [Rat.cast_sum, ← eB.sum_comp]
    rw [hsum, hcol1, Rat.cast_one]
  have hmaximin : BimatrixGame.IsMaximinFeasible G.toBimatrixGame.A xT v := by
    refine ⟨hxT_mix, fun b ↦ ?_⟩
    have hj := hrow_le (eB b)
    have hjR : (∑ i, (sol.row i : ℝ) * (-(M (eA.symm i) b : ℝ))) ≤ (sol.value : ℝ) := by
      have hcast : ((∑ i, sol.row i * L i (eB b) : ℚ) : ℝ) ≤ (sol.value : ℝ) :=
        Rat.cast_le.2 hj
      simpa only [L, eB.symm_apply_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_neg] using hcast
    have hvec : (xT ᵥ* G.toBimatrixGame.A) b =
        ∑ i, (sol.row i : ℝ) * (M (eA.symm i) b : ℝ) := by
      rw [← AdversarialTeamGame.expectedTeamTotalUtilityPureAdv_eq_vecMul,
        AdversarialTeamGame.expectedTeamTotalUtilityPureAdv_eq, ← eA.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [xT, eA.apply_symm_apply, hM]
    have hneg : ∑ i, (sol.row i : ℝ) * (-(M (eA.symm i) b : ℝ)) =
        -(xT ᵥ* G.toBimatrixGame.A) b := by
      rw [hvec, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hv : v = -(sol.value : ℝ) := by simp [v]
    linarith
  have hminimax : BimatrixGame.IsMinimaxFeasible G.toBimatrixGame.A xn v := by
    refine ⟨hxn_mix, fun aT ↦ ?_⟩
    have hi := hcol_ge (eA aT)
    have hiR : (sol.value : ℝ) ≤ ∑ j, (sol.col j : ℝ) * (-(M aT (eB.symm j) : ℝ)) := by
      have hcast : (sol.value : ℝ) ≤ ((∑ j, sol.col j * L (eA aT) j : ℚ) : ℝ) :=
        Rat.cast_le.2 hi
      simpa only [L, eA.symm_apply_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_neg] using hcast
    have hmv : (G.toBimatrixGame.A *ᵥ xn) aT =
        ∑ j, (sol.col j : ℝ) * (M aT (eB.symm j) : ℝ) := by
      rw [← AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq_mulVec,
        AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq, ← eB.symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [xn, eB.apply_symm_apply, hM]
    have hneg : ∑ j, (sol.col j : ℝ) * (-(M aT (eB.symm j) : ℝ)) =
        -(G.toBimatrixGame.A *ᵥ xn) aT := by
      rw [hmv, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hv : v = -(sol.value : ℝ) := by simp [v]
    linarith
  obtain ⟨hx, hy⟩ :=
    BimatrixGame.isMaximinOptimal_and_isMinimaxOptimal_of_feasible hmaximin hminimax
  obtain ⟨hnash, htm, -, hval, -⟩ := isTMCoE_of_primalDualLP hzero hcons hx hy
  exact ⟨hnash, htm, hval⟩

end Theorem7Solver

/-! ### Polynomial-time reduction to zero-sum bimatrix games and LP feasibility -/

section Theorem7PolyTime

/-- Explicit normal-form encoding of an integer-payoff zero-sum adversarial team game: a list of
`m × n` integer payoff matrices `teamPayoffs`, one per team player `i ∈ T` (rows indexed by joint
team actions `a_T`, columns indexed by adversary actions `a_n`); by zero-sumness, the adversary's
payoff matrix is `-∑_i u_i`. -/
@[ext]
structure ConsistentZeroSumCode where
  /-- List of `m × n` integer payoff matrices `[u_1, ..., u_{|T|}]` for team players. -/
  teamPayoffs : List (List (List ℤ))
deriving DecidableEq, Repr

/-- Canonical binary encoding of `ConsistentZeroSumCode`. -/
enc_structure encConsistentZeroSum : ConsistentZeroSumCode where
  teamPayoffs : (encList (encList (encList encIntBin)))

namespace ConsistentZeroSumCode

/-- Number of joint team actions (`rows`). -/
@[expose] def rows (c : ConsistentZeroSumCode) : ℕ := (c.teamPayoffs.headD []).length

/-- Number of adversary actions (`cols`). -/
@[expose] def cols (c : ConsistentZeroSumCode) : ℕ :=
  ((c.teamPayoffs.headD []).headD []).length

/-- Entrywise sum of team payoffs at `(i, j)` computed directly from `c.teamPayoffs`. -/
@[expose] def teamTotalEntry (c : ConsistentZeroSumCode) (i j : ℕ) : ℤ :=
  (c.teamPayoffs.map fun mat ↦ (mat.getD i []).getD j 0).sum

/-- Team-total integer payoff matrix `u_T` of `c` as a `rows × cols` list of rows. -/
@[expose] def teamTotalMat (c : ConsistentZeroSumCode) : List (List ℤ) :=
  (List.range c.rows).map fun i ↦
    (List.range c.cols).map fun j ↦ c.teamTotalEntry i j

/-- Two-player zero-sum `BimatrixCode` `⟨u_T, -u_T⟩` induced by `c` (`main.tex:1479-1488`). -/
@[expose] def toZeroSumBimatrix (c : ConsistentZeroSumCode) : BimatrixCode :=
  let mat := c.teamTotalMat
  ⟨mat.map (fun r : List ℤ ↦ r.map (Int.cast : ℤ → ℚ)),
   mat.map (fun r : List ℤ ↦ r.map fun z : ℤ ↦ -(Int.cast z : ℚ))⟩

/-- Computing the team-total integer payoff matrix `u_T` from `c` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_teamTotalMat :
    ComputableInPolyTime teamTotalMat encConsistentZeroSum (encList (encList encIntBin)) := by
  unfold teamTotalMat teamTotalEntry rows cols
  fun_prop

/-- **Theorem 7 (polynomial-time reduction to two-player zero-sum bimatrix game)**:
constructing `⟨u_T, -u_T⟩ : BimatrixCode` from `c : ConsistentZeroSumCode` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_toZeroSumBimatrix :
    ComputableInPolyTime toZeroSumBimatrix encConsistentZeroSum encBimatrix := by
  have hrow1 : ComputableInPolyTime (fun r : List ℤ ↦ r.map (Int.cast : ℤ → ℚ))
      (encList encIntBin) (encList encRat) :=
    ComputableInPolyTime.map ComputableInPolyTime.rat_intCast
  have hrow2 : ComputableInPolyTime (fun r : List ℤ ↦ r.map fun z : ℤ ↦ -(Int.cast z : ℚ))
      (encList encIntBin) (encList encRat) :=
    ComputableInPolyTime.map (ComputableInPolyTime.rat_neg.comp ComputableInPolyTime.rat_intCast)
  have hmat1 : ComputableInPolyTime
      (fun mat : List (List ℤ) ↦ mat.map fun r : List ℤ ↦ r.map (Int.cast : ℤ → ℚ))
      (encList (encList encIntBin)) (encList (encList encRat)) :=
    ComputableInPolyTime.map hrow1
  have hmat2 : ComputableInPolyTime
      (fun mat : List (List ℤ) ↦ mat.map fun r : List ℤ ↦ r.map fun z : ℤ ↦ -(Int.cast z : ℚ))
      (encList (encList encIntBin)) (encList (encList encRat)) :=
    ComputableInPolyTime.map hrow2
  have hA := hmat1.comp computableInPolyTime_teamTotalMat
  have hB := hmat2.comp computableInPolyTime_teamTotalMat
  unfold toZeroSumBimatrix
  fun_prop

end ConsistentZeroSumCode

/-! ### Factored primal-dual LP inequality blocks for polynomial-time compilation -/

private def lpXNonneg (A : List (List ℤ)) : List LinearInequality :=
  let m := A.length
  let total := m + (A.headD []).length + 1
  (List.range m).map fun i ↦
    ⟨(List.range total).map fun k ↦ if k = i then -1 else 0, 0⟩

private def lpXSum (A : List (List ℤ)) : List LinearInequality :=
  let m := A.length
  let total := m + (A.headD []).length + 1
  [⟨(List.range total).map fun k ↦ if k < m then 1 else 0, 1⟩,
   ⟨(List.range total).map fun k ↦ if k < m then -1 else 0, -1⟩]

private def lpYNonneg (A : List (List ℤ)) : List LinearInequality :=
  let m := A.length
  let n := (A.headD []).length
  let total := m + n + 1
  (List.range n).map fun j ↦
    ⟨(List.range total).map fun k ↦ if k = m + j then -1 else 0, 0⟩

private def lpYSum (A : List (List ℤ)) : List LinearInequality :=
  let m := A.length
  let n := (A.headD []).length
  let total := m + n + 1
  [⟨(List.range total).map fun k ↦ if m ≤ k ∧ k < m + n then 1 else 0, 1⟩,
   ⟨(List.range total).map fun k ↦ if m ≤ k ∧ k < m + n then -1 else 0, -1⟩]

private def lpPrimalRows (A : List (List ℤ)) : List LinearInequality :=
  let m := A.length
  let n := (A.headD []).length
  let total := m + n + 1
  (List.range n).map fun j ↦
    ⟨(List.range total).map fun k ↦
      if k < m then -((A.getD k []).getD j 0)
      else if k = m + n then 1
      else 0, 0⟩

private def lpDualRows (A : List (List ℤ)) : List LinearInequality :=
  let m := A.length
  let n := (A.headD []).length
  let total := m + n + 1
  (List.range m).map fun i ↦
    ⟨(List.range total).map fun k ↦
      if m ≤ k ∧ k < m + n then (A.getD i []).getD (k - m) 0
      else if k = m + n then -1
      else 0, 0⟩

private theorem pt_lpRow {f : List (List ℤ) × ℕ → ℤ} (t : ℤ)
    (hf : ComputableInPolyTime f (encPair (encList (encList encIntBin)) encUnary) encIntBin) :
    ComputableInPolyTime
      (fun A : List (List ℤ) ↦
        (⟨(List.range (A.length + (A.headD []).length + 1)).map fun k ↦ f (A, k), t⟩ :
          LinearInequality))
      (encList (encList encIntBin)) encLinearInequality := by
  have htot : ComputableInPolyTime (fun A : List (List ℤ) ↦ A.length + (A.headD []).length + 1)
      (encList (encList encIntBin)) encUnary := by fun_prop
  have hcoeffs : ComputableInPolyTime
      (fun A : List (List ℤ) ↦
        (List.range (A.length + (A.headD []).length + 1)).map fun k ↦ f (A, k))
      (encList (encList encIntBin)) (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' htot) hf
  fun_prop

private theorem pt_lpRow2 {r : List (List ℤ) → ℕ} {f : (List (List ℤ) × ℕ) × ℕ → ℤ} (t : ℤ)
    (hr : ComputableInPolyTime r (encList (encList encIntBin)) encUnary)
    (hf : ComputableInPolyTime f
      (encPair (encPair (encList (encList encIntBin)) encUnary) encUnary) encIntBin) :
    ComputableInPolyTime
      (fun A : List (List ℤ) ↦
        (List.range (r A)).map fun i ↦
          (⟨(List.range (A.length + (A.headD []).length + 1)).map fun k ↦ f ((A, i), k), t⟩ :
            LinearInequality))
      (encList (encList encIntBin)) LPFeasibility.encSystem := by
  have htot : ComputableInPolyTime
      (fun p : List (List ℤ) × ℕ ↦ p.1.length + (p.1.headD []).length + 1)
      (encPair (encList (encList encIntBin)) encUnary) encUnary := by fun_prop
  have hcoeffs : ComputableInPolyTime
      (fun p : List (List ℤ) × ℕ ↦
        (List.range (p.1.length + (p.1.headD []).length + 1)).map fun k ↦ f (p, k))
      (encPair (encList (encList encIntBin)) encUnary) (encList encIntBin) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' htot) hf
  have hineq : ComputableInPolyTime
      (fun p : List (List ℤ) × ℕ ↦
        (⟨(List.range (p.1.length + (p.1.headD []).length + 1)).map fun k ↦ f (p, k), t⟩ :
          LinearInequality))
      (encPair (encList (encList encIntBin)) encUnary) encLinearInequality := by fun_prop
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hr) hineq

private theorem pt_lpXNonneg :
    ComputableInPolyTime lpXNonneg (encList (encList encIntBin)) LPFeasibility.encSystem := by
  unfold lpXNonneg
  dsimp only
  exact pt_lpRow2 (r := List.length) (f := fun p ↦ if p.2 = p.1.2 then -1 else 0) 0 (by fun_prop)
    (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop))

private theorem pt_lpXSum :
    ComputableInPolyTime lpXSum (encList (encList encIntBin)) LPFeasibility.encSystem := by
  have h1 := pt_lpRow (f := fun p ↦ if p.2 < p.1.length then 1 else 0) 1
    (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop))
  have h2 := pt_lpRow (f := fun p ↦ if p.2 < p.1.length then -1 else 0) (-1)
    (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop))
  unfold lpXSum LPFeasibility.encSystem
  dsimp only
  exact h1.cons' (h2.cons' (ComputableInPolyTime.const []))

private theorem pt_lpYNonneg :
    ComputableInPolyTime lpYNonneg (encList (encList encIntBin)) LPFeasibility.encSystem := by
  unfold lpYNonneg
  dsimp only
  exact pt_lpRow2 (r := fun A ↦ (A.headD []).length)
    (f := fun p ↦ if p.2 = p.1.1.length + p.1.2 then -1 else 0) 0 (by fun_prop)
    (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop))

private theorem pt_lpYSum :
    ComputableInPolyTime lpYSum (encList (encList encIntBin)) LPFeasibility.encSystem := by
  have h1 := pt_lpRow
    (f := fun p ↦ if p.1.length ≤ p.2 ∧ p.2 < p.1.length + (p.1.headD []).length then 1 else 0) 1
    (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop))
  have h2 := pt_lpRow
    (f := fun p ↦ if p.1.length ≤ p.2 ∧ p.2 < p.1.length + (p.1.headD []).length then -1 else 0)
    (-1) (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop))
  unfold lpYSum LPFeasibility.encSystem
  dsimp only
  exact h1.cons' (h2.cons' (ComputableInPolyTime.const []))

private theorem pt_lpPrimalRows :
    ComputableInPolyTime lpPrimalRows (encList (encList encIntBin)) LPFeasibility.encSystem := by
  unfold lpPrimalRows
  dsimp only
  exact pt_lpRow2 (r := fun A ↦ (A.headD []).length)
    (f := fun p ↦
      if p.2 < p.1.1.length then -((p.1.1.getD p.2 []).getD p.1.2 0)
      else if p.2 = p.1.1.length + (p.1.1.headD []).length then 1 else 0)
    0 (by fun_prop)
    (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop)))

private theorem pt_lpDualRows :
    ComputableInPolyTime lpDualRows (encList (encList encIntBin)) LPFeasibility.encSystem := by
  unfold lpDualRows
  dsimp only
  exact pt_lpRow2 (r := List.length)
    (f := fun p ↦
      if p.1.1.length ≤ p.2 ∧ p.2 < p.1.1.length + (p.1.1.headD []).length then
        (p.1.1.getD p.1.2 []).getD (p.2 - p.1.1.length) 0
      else if p.2 = p.1.1.length + (p.1.1.headD []).length then -1 else 0)
    0 (by fun_prop)
    (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.ite_decide (by fun_prop) (by fun_prop) (by fun_prop)))

/-- Explicit primal-dual linear inequality system (`List LinearInequality`, in
`Cslib.Complexity.LPFeasibility`) for an `m × n` integer zero-sum payoff matrix `A`
(`main.tex:847-858, 1479-1488`):
variables `0, ..., m - 1` represent `x_T`, variables `m, ..., m + n - 1` represent `x_n`, and
variable `m + n` represents the minimax value `v`. -/
def primalDualLPSystem (A : List (List ℤ)) : List LinearInequality :=
  lpXNonneg A ++ lpXSum A ++ lpYNonneg A ++ lpYSum A ++ lpPrimalRows A ++ lpDualRows A

/-- Number of inequalities in `primalDualLPSystem A` is linear (`2 * m + 2 * n + 4`). -/
theorem length_primalDualLPSystem (A : List (List ℤ)) :
    (primalDualLPSystem A).length = 2 * A.length + 2 * (A.headD []).length + 4 := by
  simp [primalDualLPSystem, lpXNonneg, lpXSum, lpYNonneg, lpYSum, lpPrimalRows, lpDualRows]
  omega

/-- **Theorem 7 (polynomial-time LP formulation, `main.tex:974-978, 1479-1488`)**: constructing
the primal-dual LP feasibility system `primalDualLPSystem A` from an integer payoff matrix `A` is
computable in polynomial time (`ComputableInPolyTime`). -/
@[fun_prop]
theorem computableInPolyTime_primalDualLPSystem :
    ComputableInPolyTime primalDualLPSystem (encList (encList encIntBin))
      LPFeasibility.encSystem := by
  unfold primalDualLPSystem
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend'
          (ComputableInPolyTime.listAppend' pt_lpXNonneg pt_lpXSum)
          pt_lpYNonneg)
        pt_lpYSum)
      pt_lpPrimalRows)
    pt_lpDualRows

/-- **Theorem 7 (end-to-end polynomial-time reduction from consistent zero-sum team games to LP
feasibility)**: mapping `c : ConsistentZeroSumCode` to its primal-dual LP system
`primalDualLPSystem c.teamTotalMat` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_consistentToLP :
    ComputableInPolyTime (fun c : ConsistentZeroSumCode ↦ primalDualLPSystem c.teamTotalMat)
      encConsistentZeroSum LPFeasibility.encSystem :=
  computableInPolyTime_primalDualLPSystem.comp
    ConsistentZeroSumCode.computableInPolyTime_teamTotalMat

/-- **Soundness of the LP reduction**: any rational solution `z : ℕ → ℚ` of
`primalDualLPSystem A` yields exact rational mixed strategies `(x_T, x_n)` forming a two-player
Nash equilibrium and **TMCoE** of any consistent-constraint zero-sum adversarial team game whose
team-total payoff matrix is `A`. -/
theorem isTMCoE_of_primalDualLPSystem_solution
    {T : Type u} {A_act : T → Type v} {B : Type v}
    [Fintype T] [DecidableEq T] [∀ i, Fintype (A_act i)] [∀ i, DecidableEq (A_act i)] [Fintype B]
    {G : AdversarialTeamGame T A_act B}
    (hzero : G.IsZeroSum) (hcons : G.HasConsistentConstraints)
    (A : List (List ℤ))
    (eA : (∀ i, A_act i) ≃ Fin A.length) (eB : B ≃ Fin (A.headD []).length)
    (hA : ∀ aT b, G.teamTotalUtility aT b = (((A.getD (eA aT).1 []).getD (eB b).1 0 : ℤ) : ℝ))
    {z : ℕ → ℚ}
    (hz : ∀ c ∈ primalDualLPSystem A,
      ∑ k ∈ Finset.range c.coeffs.length, (c.coeffs.getD k 0 : ℚ) * z k ≤ c.bound) :
    let xT : (∀ i, A_act i) → ℝ := fun aT ↦ (z (eA aT).1 : ℝ)
    let xn : B → ℝ := fun b ↦ (z (A.length + (eB b).1) : ℝ)
    G.IsTwoPlayerNash xT xn ∧ G.IsTMCoE xT xn ∧
      G.expectedTeamTotalUtility xT xn = (z (A.length + (A.headD []).length) : ℝ) := by
  let m := A.length
  let n := (A.headD []).length
  let total := m + n + 1
  have hget : ∀ (f : ℕ → ℤ) (k : ℕ), k < total →
      (((List.range total).map f).getD k 0 : ℚ) = (f k : ℚ) := fun f k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  have hsum_row : ∀ (f : ℕ → ℤ) (t : ℤ),
      ⟨(List.range total).map f, t⟩ ∈ primalDualLPSystem A →
      ∑ k ∈ Finset.range total, (f k : ℚ) * z k ≤ (t : ℚ) := fun f t hmem ↦ by
    have h := hz ⟨(List.range total).map f, t⟩ hmem
    simp only [List.length_map, List.length_range] at h
    refine le_trans ?_ h
    refine le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    rw [hget f k hk]
  have hz_x_nonneg : ∀ i : Fin m, (0 : ℚ) ≤ z i.1 := fun i ↦ by
    have hmem : ⟨(List.range total).map (fun k ↦ if k = i.1 then (-1 : ℤ) else 0), 0⟩ ∈
        primalDualLPSystem A := by
      simp only [primalDualLPSystem, lpXNonneg, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; left; left; exact ⟨i.1, i.2, rfl⟩
    have h := hsum_row _ _ hmem
    have hsimp : ∑ k ∈ Finset.range total,
        ((if k = i.1 then (-1 : ℤ) else 0 : ℤ) : ℚ) * z k = -z i.1 := by
      have : ∀ k ∈ Finset.range total,
          ((if k = i.1 then (-1 : ℤ) else 0 : ℤ) : ℚ) * z k =
            if k = i.1 then -z i.1 else 0 := fun k _ ↦ by
        split_ifs with hki
        · subst hki; simp
        · simp
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Finset.range total) i.1,
        ite_eq_left (Finset.mem_range.2 (by omega))]
    rw [hsimp, Int.cast_zero] at h
    linarith
  have hz_x_sum : ∑ i ∈ Finset.range m, z i = 1 := by
    have hmem1 : ⟨(List.range total).map (fun k ↦ if k < m then (1 : ℤ) else 0), 1⟩ ∈
        primalDualLPSystem A := by
      simp only [primalDualLPSystem, lpXSum, List.mem_append, List.mem_cons]
      left; left; left; left; right; left; rfl
    have hmem2 : ⟨(List.range total).map (fun k ↦ if k < m then (-1 : ℤ) else 0), -1⟩ ∈
        primalDualLPSystem A := by
      simp only [primalDualLPSystem, lpXSum, List.mem_append, List.mem_cons]
      left; left; left; left; right; right; left; rfl
    have h1 := hsum_row _ _ hmem1
    have h2 := hsum_row _ _ hmem2
    have hs1 : ∑ k ∈ Finset.range total, ((if k < m then (1 : ℤ) else 0 : ℤ) : ℚ) * z k =
        ∑ k ∈ Finset.range m, z k := by
      have hterm : ∀ k ∈ Finset.range total,
          ((if k < m then (1 : ℤ) else 0 : ℤ) : ℚ) * z k =
            if k < m then z k else 0 := fun k _ ↦ by split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.range total).filter (fun k ↦ k < m) = Finset.range m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    have hs2 : ∑ k ∈ Finset.range total, ((if k < m then (-1 : ℤ) else 0 : ℤ) : ℚ) * z k =
        -(∑ k ∈ Finset.range m, z k) := by
      rw [← Finset.sum_neg_distrib]
      have hterm : ∀ k ∈ Finset.range total,
          ((if k < m then (-1 : ℤ) else 0 : ℤ) : ℚ) * z k =
            if k < m then -z k else 0 := fun k _ ↦ by split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.range total).filter (fun k ↦ k < m) = Finset.range m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    rw [hs1, Int.cast_one] at h1
    rw [hs2, Int.cast_neg, Int.cast_one] at h2
    linarith
  have hz_y_nonneg : ∀ j : Fin n, (0 : ℚ) ≤ z (m + j.1) := fun j ↦ by
    have hmem : ⟨(List.range total).map (fun k ↦ if k = m + j.1 then (-1 : ℤ) else 0), 0⟩ ∈
        primalDualLPSystem A := by
      simp only [primalDualLPSystem, lpYNonneg, List.mem_append, List.mem_map, List.mem_range]
      left; left; left; right; exact ⟨j.1, j.2, rfl⟩
    have h := hsum_row _ _ hmem
    have hsimp : ∑ k ∈ Finset.range total,
        ((if k = m + j.1 then (-1 : ℤ) else 0 : ℤ) : ℚ) * z k = -z (m + j.1) := by
      have : ∀ k ∈ Finset.range total,
          ((if k = m + j.1 then (-1 : ℤ) else 0 : ℤ) : ℚ) * z k =
            if k = m + j.1 then -z (m + j.1) else 0 := fun k _ ↦ by
        split_ifs with hkj
        · subst hkj; simp
        · simp
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Finset.range total) (m + j.1),
        ite_eq_left (Finset.mem_range.2 (by omega))]
    rw [hsimp, Int.cast_zero] at h
    linarith
  have hz_y_sum : ∑ j ∈ Finset.range n, z (m + j) = 1 := by
    have hmem1 : ⟨(List.range total).map (fun k ↦ if m ≤ k ∧ k < m + n then (1 : ℤ) else 0), 1⟩ ∈
        primalDualLPSystem A := by
      simp only [primalDualLPSystem, lpYSum, List.mem_append, List.mem_cons]
      left; left; right; left; rfl
    have hmem2 : ⟨(List.range total).map (fun k ↦ if m ≤ k ∧ k < m + n then (-1 : ℤ) else 0), -1⟩ ∈
        primalDualLPSystem A := by
      simp only [primalDualLPSystem, lpYSum, List.mem_append, List.mem_cons]
      left; left; right; right; left; rfl
    have h1 := hsum_row _ _ hmem1
    have h2 := hsum_row _ _ hmem2
    have hshift : ∀ (f : ℕ → ℚ),
        ∑ k ∈ Finset.range total, (if m ≤ k ∧ k < m + n then f k else 0) =
          ∑ j ∈ Finset.range n, f (m + j) := fun f ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' (fun k ↦ k - m) (fun j ↦ m + j)
        (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
        (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
        (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk; omega)
        (fun j _ ↦ by omega)
        (fun k hk ↦ by simp only [Finset.mem_filter] at hk; congr 1; omega)
    have hs1 : ∑ k ∈ Finset.range total,
        ((if m ≤ k ∧ k < m + n then (1 : ℤ) else 0 : ℤ) : ℚ) * z k =
        ∑ j ∈ Finset.range n, z (m + j) := by
      rw [← hshift z]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    have hs2 : ∑ k ∈ Finset.range total,
        ((if m ≤ k ∧ k < m + n then (-1 : ℤ) else 0 : ℤ) : ℚ) * z k =
        -(∑ j ∈ Finset.range n, z (m + j)) := by
      rw [← Finset.sum_neg_distrib, ← hshift (fun k ↦ -z k)]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [hs1, Int.cast_one] at h1
    rw [hs2, Int.cast_neg, Int.cast_one] at h2
    linarith
  let xT : (∀ i, A_act i) → ℝ := fun aT ↦ (z (eA aT).1 : ℝ)
  let xn : B → ℝ := fun b ↦ (z (m + (eB b).1) : ℝ)
  let v : ℝ := (z (m + n) : ℝ)
  have hxT_mix : IsMixedStrategy xT := by
    rw [isMixedStrategy_iff]
    refine ⟨fun aT ↦ Rat.cast_nonneg.2 (hz_x_nonneg (eA aT)), ?_⟩
    have hs : ∑ aT, xT aT = ((∑ i ∈ Finset.range m, z i : ℚ) : ℝ) := by
      dsimp only [xT]
      rw [Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
      exact eA.sum_comp fun i : Fin m ↦ (z i.1 : ℝ)
    rw [hs, hz_x_sum, Rat.cast_one]
  have hxn_mix : IsMixedStrategy xn := by
    rw [isMixedStrategy_iff]
    refine ⟨fun b ↦ Rat.cast_nonneg.2 (hz_y_nonneg (eB b)), ?_⟩
    have hs : ∑ b, xn b = ((∑ j ∈ Finset.range n, z (m + j) : ℚ) : ℝ) := by
      dsimp only [xn]
      rw [Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
      exact eB.sum_comp fun j : Fin n ↦ (z (m + j.1) : ℝ)
    rw [hs, hz_y_sum, Rat.cast_one]
  have hmaximin : BimatrixGame.IsMaximinFeasible G.toBimatrixGame.A xT v := by
    refine ⟨hxT_mix, fun b ↦ ?_⟩
    let j := (eB b).1
    have hj : j < n := (eB b).2
    have hmem : ⟨(List.range total).map (fun k ↦
        if k < m then -((A.getD k []).getD j 0)
        else if k = m + n then 1 else 0), 0⟩ ∈ primalDualLPSystem A := by
      simp only [primalDualLPSystem, lpPrimalRows, List.mem_append, List.mem_map, List.mem_range]
      left; right; exact ⟨j, hj, rfl⟩
    have h := hsum_row _ _ hmem
    have hsplit : ∑ k ∈ Finset.range total,
        ((if k < m then -((A.getD k []).getD j 0)
          else if k = m + n then (1 : ℤ) else 0 : ℤ) : ℚ) * z k =
        z (m + n) - ∑ i ∈ Finset.range m, ((A.getD i []).getD j 0 : ℚ) * z i := by
      have hrange : Finset.range total = Finset.range (m + n) ∪ {m + n} := by
        rw [Finset.range_add_one, Finset.union_comm]; rfl
      have hdisj : Disjoint (Finset.range (m + n)) {m + n} := by simp
      rw [hrange, Finset.sum_union hdisj, Finset.sum_singleton]
      have hlast : ((if m + n < m then -((A.getD (m + n) []).getD j 0)
          else if m + n = m + n then (1 : ℤ) else 0 : ℤ) : ℚ) * z (m + n) = z (m + n) := by
        have hnot : ¬(m + n < m) := by omega
        simp [hnot]
      rw [hlast]
      have hfirst : ∑ k ∈ Finset.range (m + n),
          ((if k < m then -((A.getD k []).getD j 0)
            else if k = m + n then (1 : ℤ) else 0 : ℤ) : ℚ) * z k =
          -(∑ i ∈ Finset.range m, ((A.getD i []).getD j 0 : ℚ) * z i) := by
        have hterm : ∀ k ∈ Finset.range (m + n),
            ((if k < m then -((A.getD k []).getD j 0)
              else if k = m + n then (1 : ℤ) else 0 : ℤ) : ℚ) * z k =
            if k < m then -(((A.getD k []).getD j 0 : ℚ) * z k) else 0 := fun k hk ↦ by
          rw [Finset.mem_range] at hk
          have hne : k ≠ m + n := by omega
          by_cases hkm : k < m <;> simp [hkm, hne]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
        have hfilt : (Finset.range (m + n)).filter (fun k ↦ k < m) = Finset.range m := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
      rw [hfirst]; ring
    rw [hsplit, Int.cast_zero] at h
    have hq : z (m + n) ≤ ∑ i ∈ Finset.range m, ((A.getD i []).getD j 0 : ℚ) * z i := by linarith
    have hr : (z (m + n) : ℝ) ≤
        ((∑ i ∈ Finset.range m, ((A.getD i []).getD j 0 : ℚ) * z i : ℚ) : ℝ) :=
      Rat.cast_le.2 hq
    have hvec : (xT ᵥ* G.toBimatrixGame.A) b =
        ((∑ i ∈ Finset.range m, ((A.getD i []).getD j 0 : ℚ) * z i : ℚ) : ℝ) := by
      rw [← AdversarialTeamGame.expectedTeamTotalUtilityPureAdv_eq_vecMul,
        AdversarialTeamGame.expectedTeamTotalUtilityPureAdv_eq, Rat.cast_sum, ← eA.symm.sum_comp,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [xT, j, eA.apply_symm_apply, hA, Rat.cast_mul, Rat.cast_intCast]
      ring
    rwa [← hvec] at hr
  have hminimax : BimatrixGame.IsMinimaxFeasible G.toBimatrixGame.A xn v := by
    refine ⟨hxn_mix, fun aT ↦ ?_⟩
    let i := (eA aT).1
    have hi : i < m := (eA aT).2
    have hmem : ⟨(List.range total).map (fun k ↦
        if m ≤ k ∧ k < m + n then (A.getD i []).getD (k - m) 0
        else if k = m + n then -1 else 0), 0⟩ ∈ primalDualLPSystem A := by
      simp only [primalDualLPSystem, lpDualRows, List.mem_append, List.mem_map, List.mem_range]
      right; exact ⟨i, hi, rfl⟩
    have h := hsum_row _ _ hmem
    have hsplit : ∑ k ∈ Finset.range total,
        ((if m ≤ k ∧ k < m + n then (A.getD i []).getD (k - m) 0
          else if k = m + n then (-1 : ℤ) else 0 : ℤ) : ℚ) * z k =
        (∑ j ∈ Finset.range n, ((A.getD i []).getD j 0 : ℚ) * z (m + j)) - z (m + n) := by
      have hrange : Finset.range total = Finset.range (m + n) ∪ {m + n} := by
        rw [Finset.range_add_one, Finset.union_comm]; rfl
      have hdisj : Disjoint (Finset.range (m + n)) {m + n} := by simp
      rw [hrange, Finset.sum_union hdisj, Finset.sum_singleton]
      have hlast : ((if m ≤ m + n ∧ m + n < m + n then (A.getD i []).getD (m + n - m) 0
          else if m + n = m + n then (-1 : ℤ) else 0 : ℤ) : ℚ) * z (m + n) = -z (m + n) := by
        simp
      rw [hlast]
      have hfirst : ∑ k ∈ Finset.range (m + n),
          ((if m ≤ k ∧ k < m + n then (A.getD i []).getD (k - m) 0
            else if k = m + n then (-1 : ℤ) else 0 : ℤ) : ℚ) * z k =
          ∑ j ∈ Finset.range n, ((A.getD i []).getD j 0 : ℚ) * z (m + j) := by
        have hterm : ∀ k ∈ Finset.range (m + n),
            ((if m ≤ k ∧ k < m + n then (A.getD i []).getD (k - m) 0
              else if k = m + n then (-1 : ℤ) else 0 : ℤ) : ℚ) * z k =
            if m ≤ k ∧ k < m + n then ((A.getD i []).getD (k - m) 0 : ℚ) * z k else 0 :=
          fun k hk ↦ by
            rw [Finset.mem_range] at hk
            have hne : k ≠ m + n := by omega
            by_cases hkm : m ≤ k ∧ k < m + n <;> simp [hkm, hne]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        refine Finset.sum_nbij' (fun k ↦ k - m) (fun j ↦ m + j)
          (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
          (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
          (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk; omega)
          (fun j _ ↦ by omega)
          (fun k hk ↦ by
            simp only [Finset.mem_filter] at hk
            have heq : m + (k - m) = k := by omega
            rw [heq])
      rw [hfirst]; ring
    rw [hsplit, Int.cast_zero] at h
    have hq : ∑ j ∈ Finset.range n, ((A.getD i []).getD j 0 : ℚ) * z (m + j) ≤ z (m + n) := by
      linarith
    have hr : ((∑ j ∈ Finset.range n, ((A.getD i []).getD j 0 : ℚ) * z (m + j) : ℚ) : ℝ) ≤
        (z (m + n) : ℝ) :=
      Rat.cast_le.2 hq
    have hmv : (G.toBimatrixGame.A *ᵥ xn) aT =
        ((∑ j ∈ Finset.range n, ((A.getD i []).getD j 0 : ℚ) * z (m + j) : ℚ) : ℝ) := by
      rw [← AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq_mulVec,
        AdversarialTeamGame.expectedTeamTotalUtilityMixedAdv_eq, Rat.cast_sum, ← eB.symm.sum_comp,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [xn, i, eB.apply_symm_apply, hA, Rat.cast_mul, Rat.cast_intCast]
      ring
    rwa [← hmv] at hr
  obtain ⟨hx, hy⟩ :=
    BimatrixGame.isMaximinOptimal_and_isMinimaxOptimal_of_feasible hmaximin hminimax
  obtain ⟨hnash, htm, -, hval, -⟩ := isTMCoE_of_primalDualLP hzero hcons hx hy
  exact ⟨hnash, htm, hval⟩

/-- **Feasibility of the primal-dual LP system**: for every nonempty integer payoff matrix `A`
(`0 < A.length` and `0 < (A.headD []).length`), `primalDualLPSystem A ∈ LPFeasibility`
(witnessed constructively via `Cslib.Algorithms.Lean.Simplex.solveGame`). -/
theorem primalDualLPSystem_mem_LPFeasibility (A : List (List ℤ))
    (hm : 0 < A.length) (hn : 0 < (A.headD []).length) :
    primalDualLPSystem A ∈ LPFeasibility := by
  let m := A.length
  let n := (A.headD []).length
  let total := m + n + 1
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let L : Fin m → Fin n → ℚ := fun i j ↦ -((A.getD i.1 []).getD j.1 0 : ℚ)
  obtain ⟨hrow0, hrow1, hrow_le, hcol0, hcol1, hcol_ge⟩ := solveGame_spec L
  set sol := solveGame L
  let z : ℕ → ℚ := fun k ↦
    if h1 : k < m then sol.row ⟨k, h1⟩
    else if h2 : k < m + n then sol.col ⟨k - m, by omega⟩
    else if k = m + n then -sol.value
    else 0
  refine ⟨z, fun c hc ↦ ?_⟩
  have hget : ∀ (f : ℕ → ℤ) (k : ℕ), k < total →
      (((List.range total).map f).getD k 0 : ℚ) = (f k : ℚ) := fun f k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  simp only [primalDualLPSystem, lpXNonneg, lpXSum, lpYNonneg, lpYSum, lpPrimalRows, lpDualRows,
    List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (((((⟨i, hi, rfl⟩ | (rfl | rfl)) | ⟨j, hj, rfl⟩) | (rfl | rfl)) |
      ⟨j, hj, rfl⟩) | ⟨i, hi, rfl⟩)
  · simp only [List.length_map, List.length_range, Int.cast_zero]
    have hsum : ∑ k ∈ Finset.range total,
        ((((List.range total).map fun k ↦ if k = i then (-1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
        -sol.row ⟨i, hi⟩ := by
      have hterm : ∀ k ∈ Finset.range total,
          ((((List.range total).map fun k ↦ if k = i then (-1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) *
            z k = if k = i then -sol.row ⟨i, hi⟩ else 0 := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [hget _ k hk]
        by_cases hki : k = i
        · subst hki; simp [z, show k < m from hi]
        · simp [hki]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range total) i,
        ite_eq_left (Finset.mem_range.2 (by omega))]
    rw [hsum]
    linarith [hrow0 ⟨i, hi⟩]
  · simp only [List.length_map, List.length_range, Int.cast_one]
    have hsum : ∑ k ∈ Finset.range total,
        ((((List.range total).map fun k ↦ if k < m then (1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
        ∑ i : Fin m, sol.row i := by
      have hterm : ∀ k ∈ Finset.range total,
          ((((List.range total).map fun k ↦ if k < m then (1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) *
            z k = if k < m then z k else 0 := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [hget _ k hk]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.range total).filter (fun k ↦ k < m) = Finset.range m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [z, i.2]
    rw [hsum, hrow1]
  · simp only [List.length_map, List.length_range, Int.cast_neg, Int.cast_one]
    have hsum : ∑ k ∈ Finset.range total,
        ((((List.range total).map fun k ↦ if k < m then (-1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
        -(∑ i : Fin m, sol.row i) := by
      have hterm : ∀ k ∈ Finset.range total,
          ((((List.range total).map fun k ↦ if k < m then (-1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) *
            z k = if k < m then -z k else 0 := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [hget _ k hk]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
      have hfilt : (Finset.range total).filter (fun k ↦ k < m) = Finset.range m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [z, i.2]
    rw [hsum, hrow1]
  · simp only [List.length_map, List.length_range, Int.cast_zero]
    have hsum : ∑ k ∈ Finset.range total,
        ((((List.range total).map fun k ↦ if k = m + j then (-1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) *
          z k = -sol.col ⟨j, hj⟩ := by
      have hterm : ∀ k ∈ Finset.range total,
          ((((List.range total).map fun k ↦ if k = m + j then (-1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) *
            z k = if k = m + j then -sol.col ⟨j, hj⟩ else 0 := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [hget _ k hk]
        by_cases hkj : k = m + j
        · subst hkj
          have h1 : ¬(m + j < m) := by omega
          have h2 : m + j < m + n := by omega
          simp [z, h1, h2]
        · simp [hkj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range total) (m + j),
        ite_eq_left (Finset.mem_range.2 (by omega))]
    rw [hsum]
    linarith [hcol0 ⟨j, hj⟩]
  · simp only [List.length_map, List.length_range, Int.cast_one]
    have hsum : ∑ k ∈ Finset.range total,
        ((((List.range total).map fun k ↦
          if m ≤ k ∧ k < m + n then (1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
        ∑ j : Fin n, sol.col j := by
      have hterm : ∀ k ∈ Finset.range total,
          ((((List.range total).map fun k ↦
            if m ≤ k ∧ k < m + n then (1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
          if m ≤ k ∧ k < m + n then z k else 0 := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [hget _ k hk]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_nbij'
        (fun k ↦ ⟨(k - m) % n, Nat.mod_lt _ hn⟩)
        (fun j : Fin n ↦ m + j.1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ ↦ by simp only [Finset.mem_filter, Finset.mem_range]; omega)
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          have hmod : (k - m) % n = k - m := Nat.mod_eq_of_lt (by omega)
          dsimp only; rw [hmod]; omega)
        (fun j _ ↦ by
          ext; simp [Nat.mod_eq_of_lt j.2])
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          have h1 : ¬(k < m) := by omega
          have h2 : k < m + n := hk.2.2
          have hmod : (k - m) % n = k - m := Nat.mod_eq_of_lt (by omega)
          simp [z, h1, h2, hmod])
    rw [hsum, hcol1]
  · simp only [List.length_map, List.length_range, Int.cast_neg, Int.cast_one]
    have hsum : ∑ k ∈ Finset.range total,
        ((((List.range total).map fun k ↦
          if m ≤ k ∧ k < m + n then (-1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
        -(∑ j : Fin n, sol.col j) := by
      have hterm : ∀ k ∈ Finset.range total,
          ((((List.range total).map fun k ↦
            if m ≤ k ∧ k < m + n then (-1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
          if m ≤ k ∧ k < m + n then -z k else 0 := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [hget _ k hk]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_nbij'
        (fun k ↦ ⟨(k - m) % n, Nat.mod_lt _ hn⟩)
        (fun j : Fin n ↦ m + j.1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ ↦ by simp only [Finset.mem_filter, Finset.mem_range]; omega)
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          have hmod : (k - m) % n = k - m := Nat.mod_eq_of_lt (by omega)
          dsimp only; rw [hmod]; omega)
        (fun j _ ↦ by ext; simp [Nat.mod_eq_of_lt j.2])
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          have h1 : ¬(k < m) := by omega
          have h2 : k < m + n := hk.2.2
          have hmod : (k - m) % n = k - m := Nat.mod_eq_of_lt (by omega)
          simp [z, h1, h2, hmod])
    rw [hsum, hcol1]
  · simp only [List.length_map, List.length_range, Int.cast_zero]
    have hrange : Finset.range total = Finset.range (m + n) ∪ {m + n} := by
      rw [Finset.range_add_one, Finset.union_comm]; rfl
    have hdisj : Disjoint (Finset.range (m + n)) {m + n} := by simp
    have hsum : ∑ k ∈ Finset.range total,
        ((((List.range total).map fun k ↦
          if k < m then -((A.getD k []).getD j 0)
          else if k = m + n then (1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
        (∑ i : Fin m, sol.row i * L i ⟨j, hj⟩) - sol.value := by
      rw [hrange, Finset.sum_union hdisj, Finset.sum_singleton]
      have hlast : ((((List.range total).map fun k ↦
            if k < m then -((A.getD k []).getD j 0)
            else if k = m + n then (1 : ℤ) else 0).getD (m + n) 0 : ℤ) : ℚ) * z (m + n) =
          -sol.value := by
        rw [hget _ (m + n) (by omega)]
        have h1 : ¬(m + n < m) := by omega
        simp [z, h1]
      rw [hlast]
      have hfirst : ∑ k ∈ Finset.range (m + n),
          ((((List.range total).map fun k ↦
            if k < m then -((A.getD k []).getD j 0)
            else if k = m + n then (1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
          ∑ i : Fin m, sol.row i * L i ⟨j, hj⟩ := by
        have hterm : ∀ k ∈ Finset.range (m + n),
            ((((List.range total).map fun k ↦
              if k < m then -((A.getD k []).getD j 0)
              else if k = m + n then (1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
            if k < m then (-((A.getD k []).getD j 0 : ℚ)) * z k else 0 := fun k hk ↦ by
          rw [Finset.mem_range] at hk
          rw [hget _ k (by omega)]
          have hne : k ≠ m + n := by omega
          by_cases hkm : k < m <;> simp [hkm, hne]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        have hfilt : (Finset.range (m + n)).filter (fun k ↦ k < m) = Finset.range m := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [z, i.2, ↓reduceDIte, L]
        ring
      rw [hfirst]; ring
    rw [hsum]
    linarith [hrow_le ⟨j, hj⟩]
  · simp only [List.length_map, List.length_range, Int.cast_zero]
    have hrange : Finset.range total = Finset.range (m + n) ∪ {m + n} := by
      rw [Finset.range_add_one, Finset.union_comm]; rfl
    have hdisj : Disjoint (Finset.range (m + n)) {m + n} := by simp
    have hsum : ∑ k ∈ Finset.range total,
        ((((List.range total).map fun k ↦
          if m ≤ k ∧ k < m + n then (A.getD i []).getD (k - m) 0
          else if k = m + n then (-1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
        sol.value - ∑ j : Fin n, sol.col j * L ⟨i, hi⟩ j := by
      rw [hrange, Finset.sum_union hdisj, Finset.sum_singleton]
      have hlast : ((((List.range total).map fun k ↦
            if m ≤ k ∧ k < m + n then (A.getD i []).getD (k - m) 0
            else if k = m + n then (-1 : ℤ) else 0).getD (m + n) 0 : ℤ) : ℚ) * z (m + n) =
          sol.value := by
        rw [hget _ (m + n) (by omega)]
        have h1 : ¬(m + n < m) := by omega
        simp [z, h1]
      rw [hlast]
      have hfirst : ∑ k ∈ Finset.range (m + n),
          ((((List.range total).map fun k ↦
            if m ≤ k ∧ k < m + n then (A.getD i []).getD (k - m) 0
            else if k = m + n then (-1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
          -(∑ j : Fin n, sol.col j * L ⟨i, hi⟩ j) := by
        have hterm : ∀ k ∈ Finset.range (m + n),
            ((((List.range total).map fun k ↦
              if m ≤ k ∧ k < m + n then (A.getD i []).getD (k - m) 0
              else if k = m + n then (-1 : ℤ) else 0).getD k 0 : ℤ) : ℚ) * z k =
            if m ≤ k ∧ k < m + n then ((A.getD i []).getD (k - m) 0 : ℚ) * z k else 0 :=
          fun k hk ↦ by
            rw [Finset.mem_range] at hk
            rw [hget _ k (by omega)]
            have hne : k ≠ m + n := by omega
            by_cases hkm : m ≤ k ∧ k < m + n <;> simp [hkm, hne]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_nbij'
          (fun k ↦ ⟨(k - m) % n, Nat.mod_lt _ hn⟩)
          (fun j : Fin n ↦ m + j.1)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j _ ↦ by simp only [Finset.mem_filter, Finset.mem_range]; omega)
          (fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hk
            have hmod : (k - m) % n = k - m := Nat.mod_eq_of_lt (by omega)
            dsimp only; rw [hmod]; omega)
          (fun j _ ↦ by ext; simp [Nat.mod_eq_of_lt j.2])
          (fun k hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_range] at hk
            have h1 : ¬(k < m) := by omega
            have h2 : k < m + n := hk.2.2
            have hmod : (k - m) % n = k - m := Nat.mod_eq_of_lt (by omega)
            simp only [z, h1, h2, ↓reduceDIte, L, hmod]
            ring)
      rw [hfirst]; ring
    rw [hsum]
    linarith [hcol_ge ⟨i, hi⟩]

end Theorem7PolyTime

end Papers.arxiv_2512_18989
