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

public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import Papers.arxiv_2509_26248.ModularHNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.OptionMatch
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Integer Linear System Feasibility

This module implements and certifies `intLinearFeasible`, a polynomial-time decision procedure for
integer linear systems `A *ᵥ x = b` over `ℤ`, combining Bareiss–Jordan rational linear solving
(`Cslib.LinearAlgebra.ratSolve`, `rationalElim`) with the modulo-`D` Hermite Normal Form and
lower-triangular forward substitution of `ModularHNF`.

## Main definitions

* `intLinearFeasible`: executable polynomial-time decider for `∃ x : Fin A.numCols → ℤ, A *ᵥ x = b`.

## Main results

* `intLinearFeasible_spec`: `intLinearFeasible (A, b) = true ↔ ∃ x, A.toMatrix *ᵥ x = bVec`.
* `computableInPolyTime_intLinearFeasible`: multi-tape Turing machine polynomial-time certificate.
-/

public section

namespace Papers.arxiv_2509_26248

open Cslib Cslib.LinearAlgebra Matrix Turing.MultiTapeTM ComputableInPolyTime
open scoped IntTable RatTable RationalElimResult LinearSystemInput LinearSolveResult

/-! ### Part 4: Full Integer Linear System Feasibility Decider and Specification -/

/-- Cast an `IntTable` to a `RatTable`. -/
private def intTableToRat (A : IntTable) : RatTable :=
  ⟨A.numRows, A.numCols, (List.range A.numRows).map fun i ↦
    (List.range A.numCols).map fun j ↦ (A.entry i j : ℚ)⟩

/-- Cast a `List ℤ` to a `List ℚ` padded/truncated to length `m`. -/
private def intListToRat (m : ℕ) (b : List ℤ) : List ℚ :=
  (List.range m).map fun i ↦ (b.getD i 0 : ℚ)

/-- Extract selected rows `R` from `A` as an `r × A.numCols` `RatTable`. -/
private def subRatTableRows (A : IntTable) (R : List ℕ) : RatTable :=
  ⟨R.length, A.numCols, R.map fun i ↦ (List.range A.numCols).map fun j ↦ (A.entry i j : ℚ)⟩

/-- Standard rational basis vector `e_k` of length `r`. -/
private def unitVecRat (r k : ℕ) : List ℚ :=
  (List.range r).map fun i ↦ if i = k then (1 : ℚ) else 0

/-- Compute the positive lattice modulus `D` from rational inverse columns of `subRatTableRows`. -/
private def computeLatticeModulus (A : IntTable) (R : List ℕ) : ℤ :=
  let subRat := subRatTableRows A R
  let r := R.length
  ((List.range r).map fun k ↦
    match (ratSolve ⟨subRat, unitVecRat r k⟩).solution with
    | some x => (x.map fun q ↦ (q.den : ℤ)).prod
    | none => 1).prod

/-- Extract the column list of `A` restricted to rows `R`. -/
private def subColsRows (A : IntTable) (R : List ℕ) : List (List ℤ) :=
  (List.range A.numCols).map fun j ↦ R.map fun i ↦ A.entry i j

/-- Executable polynomial-time decider for integer linear system feasibility:
returns `true` iff `∃ x : Fin A.numCols → ℤ, A.toMatrix *ᵥ x = fun i ↦ b.getD i.1 0`. -/
def intLinearFeasible (sys : IntTable × List ℤ) : Bool :=
  let A := sys.1
  let b := sys.2
  let Arat := intTableToRat A
  let brat := intListToRat A.numRows b
  match (ratSolve ⟨Arat, brat⟩).solution with
  | none => false
  | some _ =>
    let elim := rationalElim Arat
    let R := elim.pivotRows
    let r := R.length
    if r = 0 then true
    else
      let D := computeLatticeModulus A R
      let cols := subColsRows A R
      let H := hnfModD r D cols
      let bR := R.map fun i ↦ b.getD i 0
      triSolveCheck r H bR

private lemma getD_map_range {α : Type*} (f : ℕ → α) (d : α) {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simp [hk])]; simp

private lemma intTableToRat_toMatrix (A : IntTable) (i : Fin A.numRows) (j : Fin A.numCols) :
    (intTableToRat A).toMatrix i j = (A.toMatrix i j : ℚ) := by
  simp only [RowTable.toMatrix_apply, RowTable.entry, intTableToRat]
  rw [getD_map_range _ [] i.2, getD_map_range _ 0 j.2]

private lemma intListToRat_getD (m : ℕ) (b : List ℤ) {i : ℕ} (hi : i < m) :
    (intListToRat m b).getD i 0 = (b.getD i 0 : ℚ) :=
  getD_map_range _ 0 hi

private lemma subRatTableRows_toMatrix (A : IntTable) (R : List ℕ)
    (a : Fin R.length) (j : Fin A.numCols) :
    (subRatTableRows A R).toMatrix a j = (A.entry R[a.1] j.1 : ℚ) := by
  simp only [RowTable.toMatrix_apply, RowTable.entry, subRatTableRows]
  rw [List.getD_eq_getElem _ [] (by simp [a.2]), List.getElem_map, getD_map_range _ 0 j.2]

private lemma computeLatticeModulus_pos (A : IntTable) (R : List ℕ) :
    0 < computeLatticeModulus A R := by
  unfold computeLatticeModulus
  refine List.prod_pos fun z hz ↦ ?_
  simp only [List.mem_map, List.mem_range] at hz
  obtain ⟨k, _, rfl⟩ := hz
  cases (ratSolve ⟨subRatTableRows A R, unitVecRat R.length k⟩).solution with
  | none => norm_num
  | some x =>
    refine List.prod_pos fun d hd ↦ ?_
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hd
    exact_mod_cast q.den_pos

/-- **Correctness of `intLinearFeasible`**: `intLinearFeasible (A, b) = true` iff there exists an
integer solution `x : Fin A.numCols → ℤ` to `A.toMatrix *ᵥ x = fun i ↦ b.getD i.1 0`. -/
theorem intLinearFeasible_spec (A : IntTable) (b : List ℤ) :
    intLinearFeasible (A, b) = true ↔
      ∃ x : Fin A.numCols → ℤ, A.toMatrix *ᵥ x = fun i : Fin A.numRows ↦ b.getD i.1 0 := by
  let Arat := intTableToRat A
  let brat := intListToRat A.numRows b
  have hArat_mat : Arat.toMatrix = A.toMatrix.map (Int.cast : ℤ → ℚ) := by
    ext i j; exact intTableToRat_toMatrix A i j
  have hbrat_vec : (fun i : Fin A.numRows ↦ brat.getD i.1 0) =
      fun i : Fin A.numRows ↦ (b.getD i.1 0 : ℚ) :=
    funext fun i ↦ intListToRat_getD A.numRows b i.2
  have hrat_spec := ratSolve_spec ⟨Arat, brat⟩
  have helim_spec := rationalElim_spec Arat
  unfold intLinearFeasible
  change (match (ratSolve ⟨Arat, brat⟩).solution with
    | none => false
    | some _ =>
      let elim := rationalElim Arat
      let R := elim.pivotRows
      let r := R.length
      if r = 0 then true
      else
        let D := computeLatticeModulus A R
        let cols := subColsRows A R
        let H := hnfModD r D cols
        let bR := R.map fun i ↦ b.getD i 0
        triSolveCheck r H bR) = true ↔ _
  cases hsol : (ratSolve ⟨Arat, brat⟩).solution with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨x, hx⟩
    refine (hrat_spec.2.1 hsol) ⟨fun j ↦ (x j : ℚ), ?_⟩
    funext i
    dsimp only
    rw [intListToRat_getD A.numRows b i.2, hArat_mat]
    have hi := congrFun hx ⟨i.1, i.2⟩
    have hmul : (A.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ fun j ↦ (x j : ℚ)) ⟨i.1, i.2⟩ =
        ((A.toMatrix *ᵥ x) ⟨i.1, i.2⟩ : ℚ) := by
      simp [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact hmul.trans (congrArg Int.cast hi)
  | some xRatList =>
    obtain ⟨_, hxRat⟩ := hrat_spec.1 xRatList hsol
    set xQ : Fin A.numCols → ℚ := fun j ↦ xRatList.getD j.1 0
    have hAxQ : ∀ i : Fin A.numRows, (Arat.toMatrix *ᵥ xQ) i = (b.getD i.1 0 : ℚ) := fun i ↦ by
      have h1 := congrFun hxRat i
      dsimp only at h1
      rwa [intListToRat_getD A.numRows b i.2] at h1
    set R := (rationalElim Arat).pivotRows
    set r := R.length
    have hR_lt : ∀ a : Fin r, R[a.1] < A.numRows := fun a ↦
      (bareissElim_inv (clearDenoms_wellFormed Arat)).row_lt _ (List.getElem_mem a.2)
    have hR_li : LinearIndependent ℚ (fun a : Fin r ↦ Arat.toMatrix ⟨R[a.1], hR_lt a⟩) :=
      helim_spec.2.2.2.2.2.2.2.2.1
    have hR_span : Submodule.span ℚ (Set.range fun a : Fin r ↦ Arat.toMatrix ⟨R[a.1], hR_lt a⟩) =
        Submodule.span ℚ (Set.range Arat.toMatrix) :=
      helim_spec.2.2.2.2.2.2.2.2.2.1
    -- Because `A x = b` is rationally consistent and `R` spans the row space of `A` over `ℚ`,
    -- satisfying the rows `R` over `ℤ` is equivalent to satisfying ALL rows of `A` over `ℤ`!
    have hsub_iff : ∀ x : Fin A.numCols → ℤ,
        (A.toMatrix *ᵥ x = fun i : Fin A.numRows ↦ b.getD i.1 0) ↔
        (∀ a : Fin r, (A.toMatrix *ᵥ x) ⟨R[a.1], hR_lt a⟩ = b.getD R[a.1] 0) := by
      intro x
      refine ⟨fun hx a ↦ congrFun hx ⟨R[a.1], hR_lt a⟩, fun hsub ↦ ?_⟩
      funext i
      have hi_mem : Arat.toMatrix i ∈
          Submodule.span ℚ (Set.range fun a : Fin r ↦ Arat.toMatrix ⟨R[a.1], hR_lt a⟩) := by
        rw [hR_span]; exact Submodule.subset_span ⟨i, rfl⟩
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hi_mem
      obtain ⟨c, hc⟩ := hi_mem
      have hrow_eq : Arat.toMatrix i = ∑ a : Fin r, c a • Arat.toMatrix ⟨R[a.1], hR_lt a⟩ := by
        rw [← hc, Finsupp.sum_fintype]
        intro _; simp
      have hbi : (b.getD i.1 0 : ℚ) = ∑ a : Fin r, c a * (b.getD R[a.1] 0 : ℚ) := by
        calc (b.getD i.1 0 : ℚ) = (Arat.toMatrix *ᵥ xQ) i := (hAxQ i).symm
          _ = Arat.toMatrix i ⬝ᵥ xQ := rfl
          _ = (∑ a : Fin r, c a • Arat.toMatrix ⟨R[a.1], hR_lt a⟩) ⬝ᵥ xQ := by rw [hrow_eq]
          _ = ∑ a : Fin r, c a * (Arat.toMatrix *ᵥ xQ) ⟨R[a.1], hR_lt a⟩ := by
                simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                  Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
          _ = ∑ a : Fin r, c a * (b.getD R[a.1] 0 : ℚ) :=
                Finset.sum_congr rfl fun a _ ↦ congrArg (c a * ·) (hAxQ ⟨R[a.1], hR_lt a⟩)
      have hAxi : ((A.toMatrix *ᵥ x) i : ℚ) = ∑ a : Fin r, c a * (b.getD R[a.1] 0 : ℚ) := by
        have hcast : ((A.toMatrix *ᵥ x) i : ℚ) = Arat.toMatrix i ⬝ᵥ fun j ↦ (x j : ℚ) := by
          rw [hArat_mat]
          simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
          rfl
        rw [hcast, hrow_eq]
        have hsum_dot : (∑ a : Fin r, c a • Arat.toMatrix ⟨R[a.1], hR_lt a⟩) ⬝ᵥ
              (fun j ↦ (x j : ℚ)) =
            ∑ a : Fin r, c a * (Arat.toMatrix ⟨R[a.1], hR_lt a⟩ ⬝ᵥ fun j ↦ (x j : ℚ)) := by
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        rw [hsum_dot]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        have ha := congrArg (Int.cast : ℤ → ℚ) (hsub a)
        have hmul : Arat.toMatrix ⟨R[a.1], hR_lt a⟩ ⬝ᵥ (fun j ↦ (x j : ℚ)) =
            ((A.toMatrix *ᵥ x) ⟨R[a.1], hR_lt a⟩ : ℚ) := by
          rw [hArat_mat]
          simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
          rfl
        exact hmul.trans ha
      exact_mod_cast hAxi.trans hbi.symm
    change (if r = 0 then true
      else triSolveCheck r (hnfModD r (computeLatticeModulus A R) (subColsRows A R))
        (R.map fun i ↦ b.getD i 0)) = true ↔ _
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, true_iff]
      refine ⟨0, (hsub_iff 0).2 fun a ↦ absurd a.2 (by omega)⟩
    · simp only [hr0, ↓reduceIte]
      set D := computeLatticeModulus A R
      set cols := subColsRows A R
      set H := hnfModD r D cols
      set bR := R.map fun i ↦ b.getD i 0
      have hD_pos : 0 < D := computeLatticeModulus_pos A R
      obtain ⟨hH_shape, hH_span⟩ := hnfModD_spec hD_pos cols
      rw [triSolveCheck_spec hH_shape bR, hH_span]
      have hbR_eq : (fun k : Fin r ↦ bR.getD k.1 0) = fun a : Fin r ↦ b.getD R[a.1] 0 := by
        funext a
        rw [List.getD_eq_getElem _ 0 (by simp [bR, r]), List.getElem_map]
      rw [hbR_eq]
      -- Equivalence between `InIntSpan r cols w` and `∃ x, ∀ a, (A *ᵥ x) (R[a]) = w a`.
      have hcols_iff : ∀ w : Fin r → ℤ,
          InIntSpan r cols w ↔ ∃ x : Fin A.numCols → ℤ,
            ∀ a : Fin r, (A.toMatrix *ᵥ x) ⟨R[a.1], hR_lt a⟩ = w a := by
        intro w
        have hlen : cols.length = A.numCols := by simp [cols, subColsRows]
        constructor
        · rintro ⟨c, -, hc⟩
          refine ⟨fun j ↦ c ⟨j.1, hlen.symm ▸ j.2⟩, fun a ↦ ?_⟩
          rw [hc a]
          simp only [Matrix.mulVec, dotProduct, RowTable.toMatrix_apply]
          refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j ↦ ?_
          have hget : (cols[j.1]'(hlen.symm ▸ j.2)).getD a.1 0 = A.entry R[a.1] j.1 := by
            simp only [cols, subColsRows, List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem _ 0 (by simp [r]), List.getElem_map]
          simp only [finCongr_apply, Fin.val_cast, hget, mul_comm]
          rfl
        · rintro ⟨x, hx⟩
          refine ⟨fun j ↦ x ⟨j.1, hlen ▸ j.2⟩, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun a ↦ ?_⟩
          rw [← hx a]
          simp only [Matrix.mulVec, dotProduct, RowTable.toMatrix_apply]
          refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun j ↦ ?_
          have hget : (cols[j.1]'(hlen.symm ▸ j.2)).getD a.1 0 = A.entry R[a.1] j.1 := by
            simp only [cols, subColsRows, List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem _ 0 (by simp [r]), List.getElem_map]
          simp only [finCongr_apply, Fin.val_cast, hget]
          rw [mul_comm]
      -- Crucial Domich–Kannan–Trotter property: every column of `hnfInit r D` lies in
      -- `InIntSpan r cols` because `subRatTableRows A R` has full row rank `r`!
      have hinit_in_cols : ∀ j : Fin (hnfInit r D).length,
          InIntSpan r cols (fun a : Fin r ↦ ((hnfInit r D)[j.1]).getD a.1 0) := by
        intro j
        have hjr : j.1 < r := by
          have h1 := (hnfShape_init (r := r) hD_pos).shape.1
          omega
        have hrow_eq : (subRatTableRows A R).toMatrix =
            fun a : Fin R.length ↦ Arat.toMatrix ⟨R[a.1], hR_lt a⟩ := by
          ext a c
          rw [subRatTableRows_toMatrix A R a c, ← RowTable.toMatrix_apply A ⟨R[a.1], hR_lt a⟩ c,
            ← intTableToRat_toMatrix A ⟨R[a.1], hR_lt a⟩ c]
          rfl
        -- Since the `r` rows of `subRatTableRows A R` are linearly independent over `ℚ`, its
        -- transpose has trivial kernel, so `mulVecLin` is surjective onto `Fin r → ℚ`.
        have hsurj : Function.Surjective (subRatTableRows A R).toMatrix.mulVecLin := by
          set M := (subRatTableRows A R).toMatrix
          have hrank : M.rank = r := by
            rw [Matrix.rank_eq_finrank_span_row, hrow_eq]
            change Module.finrank ℚ
              (Submodule.span ℚ (Set.range fun a : Fin r ↦ Arat.toMatrix ⟨R[a.1], hR_lt a⟩)) = r
            exact (finrank_span_eq_card hR_li).trans (Fintype.card_fin r)
          rw [← LinearMap.range_eq_top]
          refine Submodule.eq_top_of_finrank_eq ?_
          change M.rank = Module.finrank ℚ (Fin R.length → ℚ)
          rw [hrank, Module.finrank_fin_fun]
        obtain ⟨yQ, hyQ⟩ := hsurj (Pi.single ⟨j.1, hjr⟩ (1 : ℚ))
        have hsys_spec := ratSolve_spec ⟨subRatTableRows A R, unitVecRat r j.1⟩
        have hunit : (fun a : Fin R.length ↦ (unitVecRat r j.1).getD a.1 0) =
            Pi.single ⟨j.1, hjr⟩ (1 : ℚ) := by
          funext a
          rw [unitVecRat, getD_map_range _ 0 a.2]
          by_cases ha : a = ⟨j.1, hjr⟩
          · subst ha; simp
          · have hne : a.1 ≠ j.1 := fun h ↦ ha (Fin.ext h)
            simp [ha, hne]
        have hne_none : (ratSolve ⟨subRatTableRows A R, unitVecRat r j.1⟩).solution ≠ none := by
          intro hnone
          exact (hsys_spec.2.1 hnone) ⟨yQ, hyQ.trans hunit.symm⟩
        cases hxk : (ratSolve ⟨subRatTableRows A R, unitVecRat r j.1⟩).solution with
        | none => exact absurd hxk hne_none
        | some xk =>
          obtain ⟨hxk_len, hxk_eq⟩ := hsys_spec.1 xk hxk
          -- `D` is divisible by `(xk.getD c 0).den` for every `c < A.numCols`.
          have hdvd_D : ∀ c : Fin A.numCols, (((xk.getD c.1 0).den : ℕ) : ℤ) ∣ D := by
            intro c
            have hc_mem : xk.getD c.1 0 ∈ xk := List.getD_mem 0 (hxk_len.symm ▸ c.2)
            have hinner : (((xk.getD c.1 0).den : ℕ) : ℤ) ∣
                (xk.map fun q ↦ (q.den : ℤ)).prod :=
              List.dvd_prod (List.mem_map.2 ⟨_, hc_mem, rfl⟩)
            have houter : (xk.map fun q ↦ (q.den : ℤ)).prod ∣ D := by
              dsimp only [D, computeLatticeModulus]
              refine List.dvd_prod ?_
              simp only [List.mem_map, List.mem_range]
              refine ⟨j.1, hjr, ?_⟩
              rw [show unitVecRat R.length j.1 = unitVecRat r j.1 from rfl, hxk]
            exact hinner.trans houter
          -- Construct the integer solution `v_c = num(xk[c]) * (D / den(xk[c]))`.
          rw [hcols_iff]
          refine ⟨fun c ↦ (xk.getD c.1 0).num * (D / ((xk.getD c.1 0).den : ℤ)), fun a ↦ ?_⟩
          have hget_init : ((hnfInit r D)[j.1]).getD a.1 0 = if j.1 = a.1 then D else 0 := by
            have hrow := hnfInit_rowEntry (D := D) hjr a.2
            rw [rowEntry, List.getD_eq_getElem (hnfInit r D) [] j.2] at hrow
            exact hrow
          rw [hget_init]
          apply Int.cast_injective (α := ℚ)
          have ha_eq := congrFun hxk_eq a
          dsimp only at ha_eq
          rw [show (unitVecRat r j.1).getD a.1 0 = (Pi.single ⟨j.1, hjr⟩ (1 : ℚ) : Fin R.length →
            ℚ) a
            from congrFun hunit a] at ha_eq
          have hcast_term : ∀ c : Fin A.numCols,
              (((xk.getD c.1 0).num * (D / ((xk.getD c.1 0).den : ℤ)) : ℤ) : ℚ) =
                (D : ℚ) * xk.getD c.1 0 := fun c ↦ by
            set q := xk.getD c.1 0
            obtain ⟨e, he⟩ := hdvd_D c
            have hden_ne : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_pos.ne'
            have hdiv_eq : D / (q.den : ℤ) = e := by rw [he, Int.mul_ediv_cancel_left e hden_ne]
            rw [hdiv_eq]
            have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
            have hnum : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
            have hDQ : (D : ℚ) = (q.den : ℚ) * (e : ℚ) := by exact_mod_cast he
            push_cast
            rw [hnum, hDQ]
            ring
          have hLHS : (((A.toMatrix *ᵥ
              fun c ↦ (xk.getD c.1 0).num * (D / ((xk.getD c.1 0).den : ℤ)))
              ⟨R[a.1], hR_lt a⟩ : ℤ) : ℚ) =
              (D : ℚ) * ((subRatTableRows A R).toMatrix *ᵥ fun c ↦ xk.getD c.1 0) a := by
            simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Int.cast_mul, hcast_term c, subRatTableRows_toMatrix A R a c,
              RowTable.toMatrix_apply]
            ring
          rw [hLHS, ha_eq]
          by_cases hja : j.1 = a.1
          · simp only [hja, ↓reduceIte]
            rw [Fin.eta, Pi.single_eq_same, mul_one]
          · have ha_ne_j : a ≠ ⟨j.1, hjr⟩ := fun h ↦ hja (congrArg Fin.val h).symm
            simp only [hja, ↓reduceIte]
            rw [Pi.single_eq_of_ne ha_ne_j, mul_zero, Int.cast_zero]
      have hspan_cols : InIntSpan r (hnfInit r D ++ cols) (fun a : Fin r ↦ b.getD R[a.1] 0) ↔
          InIntSpan r cols (fun a : Fin r ↦ b.getD R[a.1] 0) := by
        constructor
        · refine inIntSpan_mono_of_forall fun j ↦ ?_
          by_cases hj : j.1 < (hnfInit r D).length
          · rw [List.getElem_append_left hj]; exact hinit_in_cols ⟨j.1, hj⟩
          · have hj' : j.1 - (hnfInit r D).length < cols.length := by
              have := j.2; simp at this; omega
            rw [List.getElem_append_right (not_lt.1 hj)]
            exact inIntSpan_getElem cols ⟨j.1 - (hnfInit r D).length, hj'⟩
        · exact inIntSpan_append_right
      rw [hspan_cols, hcols_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (hsub_iff x).2 hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, (hsub_iff x).1 hx⟩⟩

/-! ### Part 5: Multi-Tape Turing Machine Polynomial-Time Certificate -/

private lemma length_encIntBin_le_of_natAbs_le {z w : ℤ} (h : z.natAbs ≤ w.natAbs) :
    (encIntBin z).length ≤ (encIntBin w).length := by
  simp only [length_encIntBin]
  exact Nat.add_le_add_right (Nat.size_le_size h) 1

private lemma length_encIntTable_le_of_bounds {r c B : ℕ} {T : List (List ℤ)}
    (hT : IsTableShape r c T) (hB : ∀ row ∈ T, ∀ z ∈ row, (encIntBin z).length ≤ B) :
    (encIntTable T).length ≤ r * (2 * (c * (2 * B + 1)) + 1) := by
  refine (length_encList_le (encList encIntBin) T (b := c * (2 * B + 1)) fun row hrow ↦ ?_).trans
    (by rw [hT.1])
  exact (length_encList_le encIntBin row (b := B) (hB row hrow)).trans (by rw [hT.2 row hrow])

private lemma intBin_decide_eq {α : Type} {encIn : α ↪ List Bool} {f g : α → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin)
    (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x ↦ decide (f x = g x)) encIn encBool := by
  have heq : (fun x ↦ decide (f x = g x)) = fun x ↦ f x == g x := by
    funext x; by_cases h : f x = g x <;> simp [h]
  rw [heq]
  exact ComputableInPolyTime.beq hf hg

private def hnfReduceRowBody (r : ℕ) (D : ℤ) (H : List (List ℤ)) (v : List ℤ) (i : ℕ)
    (bz : ℤ × ℤ × ℤ) : List (List ℤ) × List ℤ :=
  let col := H.getD i []
  let a := col.getD i 0
  let b := v.getD i 0
  if D ≤ 0 then (H, v)
  else if a ≤ 0 then (H, v)
  else if b = 0 then (H, v)
  else
    let g := bz.1
    let s := bz.2.1
    let t := bz.2.2
    let a' := a / g
    let b' := b / g
    let col' := (List.range r).map fun k ↦
      if k < i then 0 else if k = i then g else (s * col.getD k 0 + t * v.getD k 0) % D
    let v' := (List.range r).map fun k ↦
      if k ≤ i then 0 else (-b' * col.getD k 0 + a' * v.getD k 0) % D
    let H' := (List.range r).map fun j ↦ if j = i then col' else H.getD j []
    (H', v')

private theorem hnfReduceRow_eq_body (r : ℕ) (D : ℤ) (st : List (List ℤ) × List ℤ) (i : ℕ) :
    hnfReduceRow r D st i =
      hnfReduceRowBody r D st.1 st.2 i
        (bezoutPos ((st.1.getD i []).getD i 0) (st.2.getD i 0)) := rfl

private theorem hnfReduceRowBody_poly {α : Type} {encIn : α ↪ List Bool}
    {r i : α → ℕ} {D : α → ℤ} {H : α → List (List ℤ)} {v : α → List ℤ} {bz : α → ℤ × ℤ × ℤ}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hD : ComputableInPolyTime D encIn encIntBin)
    (hH : ComputableInPolyTime H encIn encIntTable)
    (hv : ComputableInPolyTime v encIn (encList encIntBin))
    (hi : ComputableInPolyTime i encIn encUnary)
    (hbz : ComputableInPolyTime bz encIn (encPair encIntBin (encPair encIntBin encIntBin))) :
    ComputableInPolyTime
      (fun x ↦ hnfReduceRowBody (r x) (D x) (H x) (v x) (i x) (bz x))
      encIn (encPair encIntTable (encList encIntBin)) := by
  unfold hnfReduceRowBody
  have hst := hH.prod hv
  have hcol := (listGetD (encA := encList encIntBin) []).comp (hH.prod hi)
  have ha := (listGetD (encA := encIntBin) 0).comp (hcol.prod hi)
  have hb := (listGetD (encA := encIntBin) 0).comp (hv.prod hi)
  have hcol' : ComputableInPolyTime
      (fun x ↦
        (List.range (r x)).map fun k ↦
          if k < i x then 0
          else if k = i x then (bz x).1
          else ((bz x).2.1 * ((H x).getD (i x) []).getD k 0 +
            (bz x).2.2 * (v x).getD k 0) % D x)
      encIn (encList encIntBin) := by
    refine mapWithInput (unary_range' hr) ?_
    have hbz' := hbz.comp (fst encIn encUnary)
    have hcol_p := hcol.comp (fst encIn encUnary)
    have hv_p := hv.comp (fst encIn encUnary)
    have hD_p := hD.comp (fst encIn encUnary)
    have hi_p := hi.comp (fst encIn encUnary)
    have hk := snd encIn encUnary
    have hmod := intBin_emod'
      (intBin_add'
        (intBin_mul' hbz'.snd'.fst' ((listGetD (encA := encIntBin) 0).comp (hcol_p.prod hk)))
        (intBin_mul' hbz'.snd'.snd' ((listGetD (encA := encIntBin) 0).comp (hv_p.prod hk))))
      hD_p
    exact (unary_lt' hk hi_p).ite_decide (const 0)
      ((decide_eq' hk hi_p).ite_decide hbz'.fst' hmod)
  have hv' : ComputableInPolyTime
      (fun x ↦
        (List.range (r x)).map fun k ↦
          if k ≤ i x then 0
          else (-(((v x).getD (i x) 0) / (bz x).1) * ((H x).getD (i x) []).getD k 0 +
            ((((H x).getD (i x) []).getD (i x) 0) / (bz x).1) * (v x).getD k 0) % D x)
      encIn (encList encIntBin) := by
    refine mapWithInput (unary_range' hr) ?_
    have hbz' := hbz.comp (fst encIn encUnary)
    have ha_p := ha.comp (fst encIn encUnary)
    have hb_p := hb.comp (fst encIn encUnary)
    have hcol_p := hcol.comp (fst encIn encUnary)
    have hv_p := hv.comp (fst encIn encUnary)
    have hD_p := hD.comp (fst encIn encUnary)
    have hi_p := hi.comp (fst encIn encUnary)
    have hk := snd encIn encUnary
    have ha'_p := intBin_ediv' ha_p hbz'.fst'
    have hb'_p := intBin_ediv' hb_p hbz'.fst'
    have hmod := intBin_emod'
      (intBin_add'
        (intBin_mul' (intBin_neg.comp hb'_p)
          ((listGetD (encA := encIntBin) 0).comp (hcol_p.prod hk)))
        (intBin_mul' ha'_p ((listGetD (encA := encIntBin) 0).comp (hv_p.prod hk))))
      hD_p
    exact (unary_le' hk hi_p).ite_decide (const 0) hmod
  have hH' : ComputableInPolyTime
      (fun x ↦
        (List.range (r x)).map fun j ↦
          if j = i x then
            (List.range (r x)).map fun k ↦
              if k < i x then 0
              else if k = i x then (bz x).1
              else ((bz x).2.1 * ((H x).getD (i x) []).getD k 0 +
                (bz x).2.2 * (v x).getD k 0) % D x
          else (H x).getD j [])
      encIn encIntTable := by
    refine mapWithInput (unary_range' hr) ?_
    have hj := snd encIn encUnary
    have hi_p := hi.comp (fst encIn encUnary)
    have hcol'_p := hcol'.comp (fst encIn encUnary)
    have hH_p := hH.comp (fst encIn encUnary)
    exact (decide_eq' hj hi_p).ite_decide hcol'_p
      ((listGetD (encA := encList encIntBin) []).comp (hH_p.prod hj))
  exact (intBin_le' hD (const 0)).ite_decide hst
    ((intBin_le' ha (const 0)).ite_decide hst
      ((intBin_decide_eq hb (const 0)).ite_decide hst (hH'.prod hv')))

private lemma polyTime_congr_fun {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (h : ∀ x, f x = g x) (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime g encA encB := by
  have heq : f = g := funext h
  rwa [← heq]

private theorem hnfReduceRow_poly_aux {α : Type} {encIn : α ↪ List Bool}
    {r i : α → ℕ} {D : α → ℤ} {H : α → List (List ℤ)} {v : α → List ℤ}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hD : ComputableInPolyTime D encIn encIntBin)
    (hH : ComputableInPolyTime H encIn encIntTable)
    (hv : ComputableInPolyTime v encIn (encList encIntBin))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x ↦ hnfReduceRow (r x) (D x) (H x, v x) (i x))
      encIn (encPair encIntTable (encList encIntBin)) := by
  have hcol := (listGetD (encA := encList encIntBin) []).comp (hH.prod hi)
  have ha := (listGetD (encA := encIntBin) 0).comp (hcol.prod hi)
  have hb := (listGetD (encA := encIntBin) 0).comp (hv.prod hi)
  have hbz := bezoutPos_poly.comp (ha.prod hb)
  have heq : (fun x ↦ hnfReduceRow (r x) (D x) (H x, v x) (i x)) =
      fun x ↦ hnfReduceRowBody (r x) (D x) (H x) (v x) (i x)
        (bezoutPos (((H x).getD (i x) []).getD (i x) 0) ((v x).getD (i x) 0)) :=
    funext fun x ↦ hnfReduceRow_eq_body (r x) (D x) (H x, v x) (i x)
  rw [heq]
  exact hnfReduceRowBody_poly hr hD hH hv hi hbz

private theorem hnfReduceRow_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List (List ℤ) × List ℤ)) × ℕ ↦
        hnfReduceRow p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encIntBin) (encPair encIntTable (encList encIntBin)))
        encUnary)
      (encPair encIntTable (encList encIntBin)) := by
  let encIn := encPair
    (encPair (encPair encUnary encIntBin) (encPair encIntTable (encList encIntBin))) encUnary
  have hr : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List (List ℤ) × List ℤ)) × ℕ ↦ p.1.1.1) encIn encUnary := by fun_prop
  have hD : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List (List ℤ) × List ℤ)) × ℕ ↦ p.1.1.2) encIn encIntBin := by fun_prop
  have hH : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List (List ℤ) × List ℤ)) × ℕ ↦ p.1.2.1) encIn encIntTable := by
    fun_prop
  have hv : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List (List ℤ) × List ℤ)) × ℕ ↦ p.1.2.2) encIn (encList encIntBin) := by
    fun_prop
  have hi : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List (List ℤ) × List ℤ)) × ℕ ↦ p.2) encIn encUnary := by fun_prop
  exact hnfReduceRow_poly_aux hr hD hH hv hi

private theorem hnfInsertCol_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ ↦ hnfInsertCol p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encIntBin) encIntTable) (encList encIntBin))
      encIntTable := by
  let encIn := encPair (encPair (encPair encUnary encIntBin) encIntTable) (encList encIntBin)
  have hr : ComputableInPolyTime (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ ↦ p.1.1.1)
      encIn encUnary := by fun_prop
  have hD : ComputableInPolyTime (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ ↦ p.1.1.2)
      encIn encIntBin := by fun_prop
  have hH : ComputableInPolyTime (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ ↦ p.1.2)
      encIn encIntTable := by fun_prop
  have hv : ComputableInPolyTime (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ ↦ p.2)
      encIn (encList encIntBin) := by fun_prop
  have hv0 : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ ↦
        (List.range p.1.1.1).map fun k ↦ if p.1.1.2 ≤ 0 then 0 else p.2.getD k 0 % p.1.1.2)
      encIn (encList encIntBin) := by
    refine mapWithInput (unary_range' hr) ?_
    have hD_p := hD.comp (fst encIn encUnary)
    have hv_p := hv.comp (fst encIn encUnary)
    have hk := snd encIn encUnary
    exact (intBin_le' hD_p (const 0)).ite_decide (const 0)
      (intBin_emod' ((listGetD (encA := encIntBin) 0).comp (hv_p.prod hk)) hD_p)
  -- For arbitrary (even ill-formed) inputs `p`, each step of `hnfReduceRow` only replaces rows
  -- with entries in `[0, D]` or keeps `H` unchanged, so `max B` over all entries is `max B₀ D`!
  -- Wait: on ill-formed inputs `H` might have `a > D` so `g ≤ a`, `col'[k] % D < D`, `v'[k] % D <
  -- D`.
  -- So every entry of `H'` and `v'` ALWAYS has `natAbs ≤ max (maxEntry H) D.natAbs`!
  let maxLen (p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ) : ℕ :=
    (encIn p).length
  have hbound : PolyBounded (fun p ↦ (encIn p).length)
      (fun p ↦ 2 * (p.1.1.1 * (2 * (p.1.1.1 * (2 * (encIn p).length + 1)) + 1) +
        (encIntTable p.1.2).length) + 1 + p.1.1.1 * (2 * (encIn p).length + 1) +
        (encList encIntBin p.2).length + 4) := by
    have hrB : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ p.1.1.1) := hr.polyBounded
    have hHB : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ (encIntTable p.1.2).length) :=
      hH.polyBounded_length
    have hvB : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ (encList encIntBin p.2).length) :=
      hv.polyBounded_length
    growth_poly
  -- Define a clean structural size invariant that holds unconditionally on ALL inputs `p`!
  let SizeInv (p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ) (st : List (List ℤ) × List ℤ) : Prop :=
    (∀ row ∈ st.1, row ∈ p.1.2 ∨
      (row.length ≤ p.1.1.1 ∧ ∀ z ∈ row, (encIntBin z).length ≤ (encIn p).length)) ∧
    st.1.length ≤ max p.1.2.length p.1.1.1 ∧
    st.2.length = p.1.1.1 ∧
    (∀ z ∈ st.2, (encIntBin z).length ≤ (encIn p).length)
  have hDlen : ∀ p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ,
      (encIntBin p.1.1.2).length ≤ (encIn p).length := fun p ↦ by
    have h1 := length_le_encPair_left (encPair (encPair encUnary encIntBin) encIntTable)
      (encList encIntBin) p
    have h2 := length_le_encPair_left (encPair encUnary encIntBin) encIntTable p.1
    have h3 := length_le_encPair_right encUnary encIntBin p.1.1
    dsimp only [encIn]
    omega
  have hH_elem : ∀ p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ, ∀ row ∈ p.1.2,
      ∀ z ∈ row, (encIntBin z).length ≤ (encIn p).length := fun p row hrow z hz ↦ by
    have h1 := length_le_encPair_left (encPair (encPair encUnary encIntBin) encIntTable)
      (encList encIntBin) p
    have h2 := length_le_encPair_right (encPair encUnary encIntBin) encIntTable p.1
    have h3 := length_le_encList_of_mem (encList encIntBin) hrow
    have h4 := length_le_encList_of_mem encIntBin hz
    dsimp only [encIn, encIntTable] at h1 h2 ⊢
    omega
  have hzero_len : ∀ p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ,
      (encIntBin 0).length ≤ (encIn p).length := fun p ↦ by
    have := hDlen p
    have h0 : (encIntBin 0).length = 1 := by rw [length_encIntBin]; decide
    have hD1 : 1 ≤ (encIntBin p.1.1.2).length := by rw [length_encIntBin]; omega
    omega
  have hstep_inv : ∀ p st i, SizeInv p st → SizeInv p (hnfReduceRow p.1.1.1 p.1.1.2 st i) := by
    intro p ⟨H, v⟩ i ⟨hHrow, hHlen, hvlen, hvz⟩
    have hres := hnfReduceRow_mem_bounds (r := p.1.1.1) (D := p.1.1.2) (H := H) (v := v) (i := i)
      (P := fun row ↦ row ∈ p.1.2 ∨
        (row.length ≤ p.1.1.1 ∧ ∀ z ∈ row, (encIntBin z).length ≤ (encIn p).length))
      (Q := fun z ↦ (encIntBin z).length ≤ (encIn p).length)
      (hzero_len p)
      (fun hDpos x ↦ (length_encIntBin_emod_le_of_ne_zero x hDpos.ne').trans (hDlen p))
      (fun a b ha hQa ↦ (length_encIntBin_le_of_natAbs_le (bezoutPos_fst_natAbs_le ha)).trans hQa)
      (Or.inr ⟨Nat.zero_le _, fun _ h ↦ nomatch h⟩)
      (fun row hlen hQ ↦ Or.inr ⟨hlen, hQ⟩)
      (fun row hP z hz ↦ by
        rcases hP with horig | ⟨_, hnew⟩
        · exact hH_elem p row horig z hz
        · exact hnew z hz)
      hHrow hvlen hvz
    exact ⟨hres.1, hres.2.1.trans (max_le hHlen (le_max_right _ _)), hres.2.2.1, hres.2.2.2⟩
  have hinit_inv : ∀ p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ,
      SizeInv p (p.1.2, (List.range p.1.1.1).map fun k ↦
        if p.1.1.2 ≤ 0 then 0 else p.2.getD k 0 % p.1.1.2) := by
    intro p
    refine ⟨fun _ h ↦ Or.inl h, le_max_left _ _, by simp, fun z hz ↦ ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hz
    split_ifs with hD0
    · exact hzero_len p
    · exact (length_encIntBin_emod_le_of_ne_zero _ (not_le.1 hD0).ne').trans (hDlen p)
  have hsize_of_inv : ∀ p st, SizeInv p st →
      (encPair encIntTable (encList encIntBin) st).length ≤
        2 * ((p.1.2.length + p.1.1.1) *
          (2 * ((encIntTable p.1.2).length + p.1.1.1 * (2 * (encIn p).length + 1)) + 1)) + 1 +
        p.1.1.1 * (2 * (encIn p).length + 1) := by
    intro p ⟨H, v⟩ ⟨hHrow, hHlen, hvlen, hvz⟩
    rw [length_encPair]; dsimp only
    set B_row := (encIntTable p.1.2).length + p.1.1.1 * (2 * (encIn p).length + 1)
    have h1 : (encIntTable H).length ≤ (p.1.2.length + p.1.1.1) * (2 * B_row + 1) := by
      refine (length_encList_le (encList encIntBin) H (b := B_row) fun row hrow ↦ ?_).trans ?_
      · rcases hHrow row hrow with horig | ⟨hrlen, hrz⟩
        · exact (length_le_encList_of_mem (encList encIntBin) horig).trans (Nat.le_add_right _ _)
        · exact ((length_encList_le encIntBin row (b := (encIn p).length) hrz).trans
            (Nat.mul_le_mul_right _ hrlen)).trans (Nat.le_add_left _ _)
      · exact Nat.mul_le_mul_right _ (hHlen.trans (by omega))
    have h2 : (encList encIntBin v).length ≤ p.1.1.1 * (2 * (encIn p).length + 1) :=
      (length_encList_le encIntBin v (b := (encIn p).length) hvz).trans (by rw [hvlen])
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) 1) h2
  have hpolyB : PolyBounded (fun p ↦ (encIn p).length)
      (fun p ↦ 2 * ((p.1.2.length + p.1.1.1) *
        (2 * ((encIntTable p.1.2).length + p.1.1.1 * (2 * (encIn p).length + 1)) + 1)) + 1 +
        p.1.1.1 * (2 * (encIn p).length + 1)) := by
    have hrB : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ p.1.1.1) := hr.polyBounded
    have hHlenB : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ p.1.2.length) :=
      ((ComputableInPolyTime.length_list (encList encIntBin)).comp hH).polyBounded
    have hHB : PolyBounded (fun p ↦ (encIn p).length) (fun p ↦ (encIntTable p.1.2).length) :=
      hH.polyBounded_length
    growth_poly
  have hfold := (foldlWith_spec
    (encP := encPair encUnary encIntBin) (encA := encUnary)
    (encB := encPair encIntTable (encList encIntBin))
    (par := fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ ↦ p.1.1)
    (list := fun p ↦ List.range p.1.1.1)
    (init := fun p ↦ (p.1.2, (List.range p.1.1.1).map fun k ↦
      if p.1.1.2 ≤ 0 then 0 else p.2.getD k 0 % p.1.1.2))
    (step := fun par st i ↦ hnfReduceRow par.1 par.2 st i)
    (hr.prod hD) (unary_range' hr) (hH.prod hv0) hnfReduceRow_poly
    (fun p _ st ↦ SizeInv p st)
    hinit_inv (fun p _ st i _ hst ↦ hstep_inv p st i hst)
    hpolyB (fun p _ st _ hst ↦ hsize_of_inv p st hst)).1
  exact hfold.fst'

private theorem hnfModD_poly {α : Type} {encIn : α ↪ List Bool}
    {r : α → ℕ} {D : α → ℤ} {cols : α → List (List ℤ)}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hD : ComputableInPolyTime D encIn encIntBin)
    (hcols : ComputableInPolyTime cols encIn encIntTable)
    (hDpos : ∀ x, 0 < D x) :
    ComputableInPolyTime (fun x ↦ hnfModD (r x) (D x) (cols x)) encIn encIntTable := by
  have hinit : ComputableInPolyTime (fun x ↦ hnfInit (r x) (D x)) encIn encIntTable :=
    hnfInit_poly hr hD
  have hpolyB : PolyBounded (fun x ↦ (encIn x).length)
      (fun x ↦ r x * (2 * (r x * (2 * (encIntBin (D x)).length + 1)) + 1)) := by
    have hrB : PolyBounded (fun x ↦ (encIn x).length) r := hr.polyBounded
    have hDB : PolyBounded (fun x ↦ (encIn x).length) (fun x ↦ (encIntBin (D x)).length) :=
      hD.polyBounded_length
    growth_poly
  refine (foldlWith_spec
    (encP := encPair encUnary encIntBin) (encA := encList encIntBin) (encB := encIntTable)
    (par := fun x ↦ (r x, D x)) (list := cols)
    (init := fun x ↦ hnfInit (r x) (D x))
    (step := fun par H v ↦ hnfInsertCol par.1 par.2 H v)
    (hr.prod hD) hcols hinit hnfInsertCol_poly
    (fun x _ H ↦ HnfShape (r x) (D x) H ∧
      ∀ k : Fin (r x), InIntSpan (r x) H (fun t : Fin (r x) ↦ if t = k then D x else 0))
    (fun x ↦ ⟨hnfShape_init (hDpos x), fun k ↦ by
      have hlen : (hnfInit (r x) (D x)).length = r x := hnfInit_length (r x) (D x)
      have := inIntSpan_getElem (r := r x) (hnfInit (r x) (D x)) ⟨k.1, hlen.symm ▸ k.2⟩
      convert this using 1
      funext t
      have hget : ((hnfInit (r x) (D x))[k.1]'(hlen.symm ▸ k.2)).getD t.1 0 =
          rowEntry (hnfInit (r x) (D x)) k.1 t.1 := by
        rw [rowEntry, List.getD_eq_getElem (hnfInit (r x) (D x)) [] (hlen.symm ▸ k.2)]
      rw [hget, hnfInit_rowEntry k.2 t.2]
      by_cases htk : t = k
      · subst htk; simp
      · have hne : k.1 ≠ t.1 := fun h ↦ htk (Fin.ext h.symm)
        simp [htk, hne]⟩)
    (fun x _ H v _ ⟨hH, hdiv⟩ ↦
      ⟨(hnfInsertCol_preserves (hDpos x) hH hdiv v).1,
        (hnfInsertCol_preserves (hDpos x) hH hdiv v).2.2⟩)
    hpolyB (fun x _ H _ ⟨hH, _⟩ ↦ by
      refine length_encIntTable_le_of_bounds hH.shape fun row hrow z hz ↦ ?_
      obtain ⟨j, k, hj, hk, hjk⟩ := exists_rowEntry_eq_of_mem hrow hz
      obtain ⟨h0, hle⟩ := hnfShape_entry_bounds hH (hH.shape.1 ▸ hj) (hH.shape.2 row hrow ▸ hk)
      rw [← hjk]
      exact length_encIntBin_le_of_natAbs_le (by omega))).1

private theorem triSolveCheck_poly {α : Type} {encIn : α ↪ List Bool}
    {r : α → ℕ} {H : α → List (List ℤ)} {b : α → List ℤ}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hH : ComputableInPolyTime H encIn encIntTable)
    (hb : ComputableInPolyTime b encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x ↦ triSolveCheck (r x) (H x) (b x)) encIn encBool := by
  have hb0 : ComputableInPolyTime
      (fun x ↦ (List.range (r x)).map fun k ↦ (b x).getD k 0) encIn (encList encIntBin) :=
    mapWithInput (unary_range' hr) (by fun_prop)
  -- Track maximum binary size of entries in `rem`: at each step `|rem'[k]| ≤ |rem[k]| + |rem[i]| *
  -- H_max`,
  -- so bit-length grows by at most `(encIntTable (H x)).length + 2` per step!
  let hStepSize (x : α) : ℕ := (encIntTable (H x)).length + 2
  let b0Size (x : α) : ℕ := (encList encIntBin (b x)).length + 1
  have hH_entry_size : ∀ (x : α) (i k : ℕ),
      (rowEntry (H x) i k).natAbs.size ≤ (encIntTable (H x)).length := fun x i k ↦ by
    unfold rowEntry
    by_cases hi : i < (H x).length
    · have hrow : (H x).getD i [] ∈ H x := List.getD_mem [] hi
      by_cases hk : k < ((H x).getD i []).length
      · have hz : ((H x).getD i []).getD k 0 ∈ (H x).getD i [] := List.getD_mem 0 hk
        have h1 := length_le_encList_of_mem (encList encIntBin) hrow
        have h2 := length_le_encList_of_mem encIntBin hz
        rw [length_encIntBin] at h2
        dsimp only [encIntTable]
        omega
      · rw [List.getD_eq_default _ 0 (not_lt.1 hk)]; simp
    · rw [List.getD_eq_default _ [] (not_lt.1 hi)]; simp
  have hpolyB : PolyBounded (fun x ↦ (encIn x).length)
      (fun x ↦ 3 + r x * (2 * (b0Size x + r x * hStepSize x + 1) + 1)) := by
    have hrB : PolyBounded (fun x ↦ (encIn x).length) r := hr.polyBounded
    have hHB : PolyBounded (fun x ↦ (encIn x).length) (fun x ↦ (encIntTable (H x)).length) :=
      hH.polyBounded_length
    have hbB : PolyBounded (fun x ↦ (encIn x).length) (fun x ↦ (encList encIntBin (b x)).length) :=
      hb.polyBounded_length
    dsimp only [hStepSize, b0Size]
    growth_poly
  refine ((foldlWith_spec
    (encP := encPair encUnary encIntTable) (encA := encUnary)
    (encB := encPair encBool (encList encIntBin))
    (par := fun x ↦ (r x, H x)) (list := fun x ↦ List.range (r x))
    (init := fun x ↦ (true, (List.range (r x)).map fun k ↦ (b x).getD k 0))
    (step := fun par st i ↦ triSolveStep par.1 par.2 st i)
    (hr.prod hH) (unary_range' hr) ((const true).prod hb0) triSolveStep_poly
    (fun x consumed st ↦ st.2.length = r x ∧
      ∀ z ∈ st.2, z.natAbs.size ≤ b0Size x + consumed.length * hStepSize x)
    (fun x ↦ ⟨by simp, fun z hz ↦ by
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hz
      by_cases hk : k < (b x).length
      · have hmem : (b x).getD k 0 ∈ b x := List.getD_mem 0 hk
        have h1 := length_le_encList_of_mem encIntBin hmem
        rw [length_encIntBin] at h1
        dsimp only [b0Size]; omega
      · rw [List.getD_eq_default _ 0 (not_lt.1 hk)]; simp⟩)
    (fun x consumed st i _ ⟨hlen, hsz⟩ ↦ by
      have hstep := triSolveStep_size_le (i := i) hlen hsz (hH_entry_size x)
      refine ⟨hstep.1, fun z hz ↦ (hstep.2 z hz).trans ?_⟩
      simp only [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
      dsimp only [hStepSize]
      omega)
    hpolyB (fun x consumed st hpre ⟨hlen, hsz⟩ ↦ by
      rw [length_encPair]
      have hlen_le : consumed.length ≤ r x := by
        simpa using hpre.length_le
      have hbool : (encBool st.1).length = 1 := by cases st.1 <;> rfl
      have hlist : (encList encIntBin st.2).length ≤
          r x * (2 * (b0Size x + r x * hStepSize x + 1) + 1) := by
        refine (length_encList_le encIntBin st.2
          (b := b0Size x + r x * hStepSize x + 1) fun z hz ↦ ?_).trans (by rw [hlen])
        rw [length_encIntBin]
        have := hsz z hz
        have := Nat.mul_le_mul_right (hStepSize x) hlen_le
        omega
      omega)).1).fst'

private theorem intTable_entry_poly {α : Type} {encIn : α ↪ List Bool}
    {A : α → IntTable} {i j : α → ℕ}
    (hA : ComputableInPolyTime A encIn IntTable.enc)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x ↦ (A x).entry (i x) (j x)) encIn encIntBin := by
  have hrows : ComputableInPolyTime (fun x ↦ (A x).rows) encIn (encList (encList encIntBin)) :=
    (by fun_prop : ComputableInPolyTime RowTable.rows IntTable.enc _).comp hA
  exact (listGetD (encA := encIntBin) 0).comp
    (((listGetD (encA := encList encIntBin) []).comp (hrows.prod hi)).prod hj)

private theorem intTableToRat_poly :
    ComputableInPolyTime intTableToRat IntTable.enc RatTable.enc := by
  unfold intTableToRat
  have hnr : ComputableInPolyTime (fun A : IntTable ↦ A.numRows) IntTable.enc encUnary := by
    fun_prop
  have hnc : ComputableInPolyTime (fun A : IntTable ↦ A.numCols) IntTable.enc encUnary := by
    fun_prop
  have hrows : ComputableInPolyTime
      (fun A : IntTable ↦ (List.range A.numRows).map fun i ↦
        (List.range A.numCols).map fun j ↦ (A.entry i j : ℚ))
      IntTable.enc (encList (encList encRat)) := by
    refine mapWithInput (unary_range' hnr) ?_
    refine mapWithInput (unary_range' (hnc.comp (fst _ _))) ?_
    have hA : ComputableInPolyTime (fun q : (IntTable × ℕ) × ℕ ↦ q.1.1)
        (encPair (encPair IntTable.enc encUnary) encUnary) IntTable.enc := (fst _ _).fst'
    have hi : ComputableInPolyTime (fun q : (IntTable × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair IntTable.enc encUnary) encUnary) encUnary := (fst _ _).snd'
    have hj : ComputableInPolyTime (fun q : (IntTable × ℕ) × ℕ ↦ q.2)
        (encPair (encPair IntTable.enc encUnary) encUnary) encUnary := snd _ _
    exact (by fun_prop : ComputableInPolyTime (Int.cast : ℤ → ℚ) encIntBin encRat).comp
      (intTable_entry_poly hA hi hj)
  fun_prop

private theorem intListToRat_poly :
    ComputableInPolyTime (fun p : ℕ × List ℤ ↦ intListToRat p.1 p.2)
      (encPair encUnary (encList encIntBin)) (encList encRat) := by
  unfold intListToRat
  exact mapWithInput (unary_range' (fst encUnary (encList encIntBin))) (by fun_prop)

private theorem subRatTableRows_poly :
    ComputableInPolyTime (fun p : IntTable × List ℕ ↦ subRatTableRows p.1 p.2)
      (encPair IntTable.enc (encList encUnary)) RatTable.enc := by
  unfold subRatTableRows
  have hnc : ComputableInPolyTime (fun p : IntTable × List ℕ ↦ p.1.numCols)
      (encPair IntTable.enc (encList encUnary)) encUnary := by fun_prop
  have hrows : ComputableInPolyTime
      (fun p : IntTable × List ℕ ↦ p.2.map fun i ↦
        (List.range p.1.numCols).map fun j ↦ (p.1.entry i j : ℚ))
      (encPair IntTable.enc (encList encUnary)) (encList (encList encRat)) := by
    refine mapWithInput (snd _ _) ?_
    refine mapWithInput (unary_range' (hnc.comp (fst _ _))) ?_
    have hA : ComputableInPolyTime (fun q : ((IntTable × List ℕ) × ℕ) × ℕ ↦ q.1.1.1)
        (encPair (encPair (encPair IntTable.enc (encList encUnary)) encUnary) encUnary)
        IntTable.enc := (fst _ _).fst'.fst'
    have hi : ComputableInPolyTime (fun q : ((IntTable × List ℕ) × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair (encPair IntTable.enc (encList encUnary)) encUnary) encUnary)
        encUnary := (fst _ _).snd'
    have hj : ComputableInPolyTime (fun q : ((IntTable × List ℕ) × ℕ) × ℕ ↦ q.2)
        (encPair (encPair (encPair IntTable.enc (encList encUnary)) encUnary) encUnary)
        encUnary := snd _ _
    exact (by fun_prop : ComputableInPolyTime (Int.cast : ℤ → ℚ) encIntBin encRat).comp
      (intTable_entry_poly hA hi hj)
  fun_prop

private theorem unitVecRat_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ unitVecRat p.1 p.2)
      (encPair encUnary encUnary) (encList encRat) := by
  unfold unitVecRat
  refine mapWithInput (unary_range' (fst encUnary encUnary)) ?_
  have hi := snd (encPair encUnary encUnary) encUnary
  have hk := (snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
  exact (decide_eq' hi hk).ite_decide (const (1 : ℚ)) (const (0 : ℚ))

private theorem computeLatticeModulus_poly :
    ComputableInPolyTime (fun p : IntTable × List ℕ ↦ computeLatticeModulus p.1 p.2)
      (encPair IntTable.enc (encList encUnary)) encIntBin := by
  unfold computeLatticeModulus
  option_match_to_elim
  have hmap : ComputableInPolyTime
      (fun p : IntTable × List ℕ ↦ (List.range p.2.length).map fun k ↦
        Option.elim (ratSolve ⟨subRatTableRows p.1 p.2, unitVecRat p.2.length k⟩).solution 1
          fun x ↦ (x.map fun q ↦ (q.den : ℤ)).prod)
      (encPair IntTable.enc (encList encUnary)) (encList encIntBin) := by
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    have hsub : ComputableInPolyTime
        (fun q : (IntTable × List ℕ) × ℕ ↦ subRatTableRows q.1.1 q.1.2)
        (encPair (encPair IntTable.enc (encList encUnary)) encUnary) RatTable.enc :=
      subRatTableRows_poly.comp (fst _ _)
    have hunit : ComputableInPolyTime
        (fun q : (IntTable × List ℕ) × ℕ ↦ unitVecRat q.1.2.length q.2)
        (encPair (encPair IntTable.enc (encList encUnary)) encUnary) (encList encRat) :=
      unitVecRat_poly.comp ((by fun_prop : ComputableInPolyTime
        (fun q : (IntTable × List ℕ) × ℕ ↦ q.1.2.length) _ encUnary).prod (snd _ _))
    have hsys : ComputableInPolyTime
        (fun q : (IntTable × List ℕ) × ℕ ↦
          LinearSystemInput.mk (subRatTableRows q.1.1 q.1.2) (unitVecRat q.1.2.length q.2))
        (encPair (encPair IntTable.enc (encList encUnary)) encUnary) LinearSystemInput.enc := by
      fun_prop
    have hsol : ComputableInPolyTime
        (fun q : (IntTable × List ℕ) × ℕ ↦
          (ratSolve ⟨subRatTableRows q.1.1 q.1.2, unitVecRat q.1.2.length q.2⟩).solution)
        (encPair (encPair IntTable.enc (encList encUnary)) encUnary)
        (encOption (encList encRat)) := by
      have h1 := ratSolve_computableInPolyTime.comp hsys
      exact (by fun_prop : ComputableInPolyTime LinearSolveResult.solution
        LinearSolveResult.enc (encOption (encList encRat))).comp h1
    have hprod : ComputableInPolyTime
        (fun x : ((IntTable × List ℕ) × ℕ) × List ℚ ↦ (x.2.map fun q ↦ (q.den : ℤ)).prod)
        (encPair (encPair (encPair IntTable.enc (encList encUnary)) encUnary) (encList encRat))
        encIntBin :=
      intBin_prod.comp (mapWithInput (snd _ _) (by fun_prop))
    exact optionElimWithInput hsol (const 1) hprod
  exact intBin_prod.comp hmap

private theorem subColsRows_poly :
    ComputableInPolyTime (fun p : IntTable × List ℕ ↦ subColsRows p.1 p.2)
      (encPair IntTable.enc (encList encUnary)) encIntTable := by
  unfold subColsRows
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  refine mapWithInput (by fun_prop) ?_
  have hA : ComputableInPolyTime
      (fun q : ((IntTable × List ℕ) × ℕ) × ℕ ↦ q.1.1.1)
      (encPair (encPair (encPair IntTable.enc (encList encUnary)) encUnary) encUnary)
      IntTable.enc := (fst _ _).fst'.fst'
  have hi : ComputableInPolyTime
      (fun q : ((IntTable × List ℕ) × ℕ) × ℕ ↦ q.2)
      (encPair (encPair (encPair IntTable.enc (encList encUnary)) encUnary) encUnary)
      encUnary := snd _ _
  have hj : ComputableInPolyTime
      (fun q : ((IntTable × List ℕ) × ℕ) × ℕ ↦ q.1.2)
      (encPair (encPair (encPair IntTable.enc (encList encUnary)) encUnary) encUnary)
      encUnary := (fst _ _).snd'
  exact intTable_entry_poly hA hi hj

private def intLinearFeasibleBody (sys : IntTable × List ℤ) (R : List ℕ) : Bool :=
  let r := R.length
  if r = 0 then true
  else
    let D := computeLatticeModulus sys.1 R
    let cols := subColsRows sys.1 R
    let H := hnfModD r D cols
    let bR := R.map fun i ↦ sys.2.getD i 0
    triSolveCheck r H bR

private def intLinearFeasibleCore (r : ℕ) (D : ℤ) (cols : List (List ℤ)) (bR : List ℤ) : Bool :=
  if r = 0 then true else triSolveCheck r (hnfModD r D cols) bR

private lemma polyTime_if_eq_zero_triSolve {α : Type} {encIn : α ↪ List Bool}
    {r : α → ℕ} {H : α → List (List ℤ)} {b : α → List ℤ}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hH : ComputableInPolyTime H encIn encIntTable)
    (hb : ComputableInPolyTime b encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x ↦ if r x = 0 then true else triSolveCheck (r x) (H x) (b x))
      encIn encBool :=
  (decide_eq' hr (const 0)).ite_decide (const true) (triSolveCheck_poly hr hH hb)

private theorem intLinearFeasibleCore_poly {α : Type} {encIn : α ↪ List Bool}
    {r : α → ℕ} {D : α → ℤ} {cols : α → List (List ℤ)} {bR : α → List ℤ}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hD : ComputableInPolyTime D encIn encIntBin)
    (hcols : ComputableInPolyTime cols encIn encIntTable)
    (hbR : ComputableInPolyTime bR encIn (encList encIntBin))
    (hDpos : ∀ x, 0 < D x) :
    ComputableInPolyTime (fun x ↦ intLinearFeasibleCore (r x) (D x) (cols x) (bR x))
      encIn encBool :=
  polyTime_if_eq_zero_triSolve hr (hnfModD_poly hr hD hcols hDpos) hbR

private theorem intLinearFeasibleBody_eq (A : IntTable) (b : List ℤ) (R : List ℕ) :
    intLinearFeasibleBody (A, b) R =
      intLinearFeasibleCore R.length (computeLatticeModulus A R) (subColsRows A R)
        (R.map fun i ↦ b.getD i 0) := rfl

private lemma polyTime_comp_pair {α β γ δ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {encD : δ ↪ List Bool}
    {f₁ : α → β} {f₂ : α → γ} {g : β → γ → δ}
    (hg : ComputableInPolyTime (fun p : β × γ ↦ g p.1 p.2) (encPair encB encC) encD)
    (hf₁ : ComputableInPolyTime f₁ encA encB) (hf₂ : ComputableInPolyTime f₂ encA encC) :
    ComputableInPolyTime (fun x ↦ g (f₁ x) (f₂ x)) encA encD :=
  hg.comp (hf₁.prod hf₂)

private lemma intLinearFeasibleBody_D_poly {α : Type} {encIn : α ↪ List Bool}
    {A : α → IntTable} {R : α → List ℕ}
    (hA : ComputableInPolyTime A encIn IntTable.enc)
    (hR : ComputableInPolyTime R encIn (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ computeLatticeModulus (A x) (R x)) encIn encIntBin :=
  polyTime_comp_pair computeLatticeModulus_poly hA hR

private lemma intLinearFeasibleBody_cols_poly {α : Type} {encIn : α ↪ List Bool}
    {A : α → IntTable} {R : α → List ℕ}
    (hA : ComputableInPolyTime A encIn IntTable.enc)
    (hR : ComputableInPolyTime R encIn (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ subColsRows (A x) (R x)) encIn encIntTable :=
  subColsRows_poly.comp (hA.prod hR)

private lemma intLinearFeasibleBody_bR_poly {α : Type} {encIn : α ↪ List Bool}
    {b : α → List ℤ} {R : α → List ℕ}
    (hb : ComputableInPolyTime b encIn (encList encIntBin))
    (hR : ComputableInPolyTime R encIn (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ (R x).map fun i ↦ (b x).getD i 0) encIn (encList encIntBin) :=
  mapWithInput hR
    ((listGetD (encA := encIntBin) 0).comp ((hb.comp (fst encIn encUnary)).prod
      (snd encIn encUnary)))

private theorem intLinearFeasibleBody_poly {α : Type} {encIn : α ↪ List Bool}
    {A : α → IntTable} {b : α → List ℤ} {R : α → List ℕ}
    (hA : ComputableInPolyTime A encIn IntTable.enc)
    (hb : ComputableInPolyTime b encIn (encList encIntBin))
    (hR : ComputableInPolyTime R encIn (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ intLinearFeasibleBody (A x, b x) (R x)) encIn encBool := by
  have heq : (fun x ↦ intLinearFeasibleBody (A x, b x) (R x)) =
      fun x ↦ intLinearFeasibleCore (R x).length (computeLatticeModulus (A x) (R x))
        (subColsRows (A x) (R x)) ((R x).map fun i ↦ (b x).getD i 0) :=
    funext fun x ↦ intLinearFeasibleBody_eq (A x) (b x) (R x)
  rw [heq]
  exact @intLinearFeasibleCore_poly α encIn
    (fun x ↦ (R x).length) (fun x ↦ computeLatticeModulus (A x) (R x))
    (fun x ↦ subColsRows (A x) (R x)) (fun x ↦ (R x).map fun i ↦ (b x).getD i 0)
    ((ComputableInPolyTime.length_list encUnary).comp hR)
    (intLinearFeasibleBody_D_poly hA hR)
    (intLinearFeasibleBody_cols_poly hA hR)
    (intLinearFeasibleBody_bR_poly hb hR)
    (fun x ↦ computeLatticeModulus_pos (A x) (R x))

/-- **Polynomial-time computability of `intLinearFeasible`** on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_intLinearFeasible :
    ComputableInPolyTime intLinearFeasible (encPair IntTable.enc (encList encIntBin)) encBool := by
  set encSys := encPair IntTable.enc (encList encIntBin)
  let encSome := encPair encSys (encList encRat)
  have hArat : ComputableInPolyTime (fun sys : IntTable × List ℤ ↦ intTableToRat sys.1)
      encSys RatTable.enc := intTableToRat_poly.comp (fst IntTable.enc (encList encIntBin))
  have hbrat : ComputableInPolyTime (fun sys : IntTable × List ℤ ↦ intListToRat sys.1.numRows sys.2)
      encSys (encList encRat) :=
    intListToRat_poly.comp (((by fun_prop : ComputableInPolyTime RowTable.numRows IntTable.enc
      encUnary).comp (fst IntTable.enc (encList encIntBin))).prod
      (snd IntTable.enc (encList encIntBin)))
  have hlinSys : ComputableInPolyTime
      (fun sys : IntTable × List ℤ ↦
        LinearSystemInput.mk (intTableToRat sys.1) (intListToRat sys.1.numRows sys.2))
      encSys LinearSystemInput.enc := by fun_prop
  have hsol : ComputableInPolyTime
      (fun sys : IntTable × List ℤ ↦
        (ratSolve ⟨intTableToRat sys.1, intListToRat sys.1.numRows sys.2⟩).solution)
      encSys (encOption (encList encRat)) :=
    (by fun_prop : ComputableInPolyTime LinearSolveResult.solution
      LinearSolveResult.enc (encOption (encList encRat))).comp
      (ratSolve_computableInPolyTime.comp hlinSys)
  have hA_p : ComputableInPolyTime (fun p : (IntTable × List ℤ) × List ℚ ↦ p.1.1)
      encSome IntTable.enc := (fst encSys (encList encRat)).fst'
  have hb_p : ComputableInPolyTime (fun p : (IntTable × List ℤ) × List ℚ ↦ p.1.2)
      encSome (encList encIntBin) := (fst encSys (encList encRat)).snd'
  have hR : ComputableInPolyTime
      (fun p : (IntTable × List ℤ) × List ℚ ↦ (rationalElim (intTableToRat p.1.1)).pivotRows)
      encSome (encList encUnary) :=
    (by fun_prop : ComputableInPolyTime RationalElimResult.pivotRows
      RationalElimResult.enc (encList encUnary)).comp
      (rationalElim_computableInPolyTime.comp (hArat.comp (fst encSys (encList encRat))))
  have hbody : ComputableInPolyTime
      (fun p : (IntTable × List ℤ) × List ℚ ↦
        intLinearFeasibleBody (p.1.1, p.1.2) (rationalElim (intTableToRat p.1.1)).pivotRows)
      encSome encBool :=
    intLinearFeasibleBody_poly hA_p hb_p hR
  refine polyTime_congr_fun (fun sys ↦ ?_)
    (optionElimWithInput (body := fun sys _ ↦
      intLinearFeasibleBody (sys.1, sys.2) (rationalElim (intTableToRat sys.1)).pivotRows)
      hsol (const false) hbody)
  unfold intLinearFeasible intLinearFeasibleBody
  dsimp only
  cases (ratSolve ⟨intTableToRat sys.1, intListToRat sys.1.numRows sys.2⟩).solution <;> rfl

end Papers.arxiv_2509_26248

