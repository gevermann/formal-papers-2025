module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasper Engelen, Guillermo A. Pérez, Shrisha
   Rao, "Analyzing Value Functions of States in Parametric Markov Chains", arXiv:2504.17020,
   https://arxiv.org/abs/2504.17020, DOI: https://doi.org/10.1007/978-3-031-75775-4_7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Papers.arxiv_2504_17020.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Reductions Between NWR and Monotonicity (Theorems 3 and 4)

This module formalizes Theorems 3 and 4 of Engelen, Pérez, and Rao,
*Analyzing Value Functions of States in Parametric Markov Chains* (`arXiv:2504.17020`, §3),
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Structural pMC operations**: `ParametricMC.prependRow` and `ParametricMC.liftVars`.
* **Encoded pMC instances and `Cslib.Complexity.PolyTimeReducible`**:
  `EncodedPMC`, `encEncodedPMC`, `decodePMC`, `NWRProblem`, `MonotonicityProblem`.
* **Theorem 3 (`thm:nwr2mon`, `main.tex:295–300`)**:
  `thm_nwr2mon_pmc` (semantic pMC reduction), `thm_nwr2mon` (genuine polynomial-time many-one
  reduction via `Cslib.Complexity.PolyTimeReducible`), and `thm_nwr2mon_wellFormed` (well-formed
  variant preserving `IsWellFormed` even when `i = j = sink`).
* **Theorem 4 (`thm:conditional`, `main.tex:355–363`)**:
  `thm_conditional_pmc`, `thm_conditional_posDen_pmc`, `computableInPolyTime_condMap`
  (polynomial-time in the size of `(M', N, β)` alone), and `thm_conditional`
  (`Cslib.Complexity.PolyTimeReducible`).
-/

public section

namespace Papers.arxiv_2504_17020

open MvPolynomial Matrix Turing.MultiTapeTM Cslib.Complexity

/-! ### Structural pMC Operations: Prepending a State and Lifting Variables -/

namespace ParametricMC

/-- Prepend a fresh state `0` to `M : ParametricMC m n` with outgoing transition row `row` into
the shifted states `j.succ` (and `0 → 0` weight `0`). The original `sink` and `target` shift to
`M.sink.succ` and `M.target.succ`. -/
noncomputable def prependRow {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) : ParametricMC m (n + 1) where
  P := Fin.cases (Fin.cases 0 row) (fun i => Fin.cases 0 (M.P i))
  hn := by have := M.hn; omega

theorem prependRow_target {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) : (M.prependRow row).target = M.target.succ := by
  ext; simp only [val_target, Fin.val_succ]; have := M.hn; omega

theorem prependRow_sink {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) : (M.prependRow row).sink = M.sink.succ := by
  ext; simp only [val_sink, Fin.val_succ]; have := M.hn; omega

theorem prependRow_zero_ne_sink {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) : (0 : Fin (n + 1)) ≠ (M.prependRow row).sink := by
  rw [prependRow_sink]; exact (Fin.succ_ne_zero _).symm

theorem prependRow_zero_ne_target {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) : (0 : Fin (n + 1)) ≠ (M.prependRow row).target := by
  rw [prependRow_target]; exact (Fin.succ_ne_zero _).symm

theorem prependRow_P_zero_zero {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) : (M.prependRow row).P 0 0 = 0 := by rfl

theorem prependRow_P_zero_succ {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) (j : Fin n) : (M.prependRow row).P 0 j.succ = row j := by
  rfl

theorem prependRow_P_succ_zero {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) (i : Fin n) : (M.prependRow row).P i.succ 0 = 0 := by
  rfl

theorem prependRow_P_succ_succ {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) (i j : Fin n) :
    (M.prependRow row).P i.succ j.succ = M.P i j := by rfl

/-- Prepending a state with no incoming edges preserves `valueDen = det(I - A)`. -/
theorem prependRow_valueDen {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) :
    (M.prependRow row).valueDen = M.valueDen := by
  rw [valueDen_eq_det, valueDen_eq_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h00 : (M.prependRow row).reachMatrix 0 0 = 1 := by
    rw [reachMatrix_apply]
    simp [prependRow_zero_ne_sink, prependRow_zero_ne_target, prependRow_P_zero_zero]
  have hcol0 : ∀ i : Fin n, (M.prependRow row).reachMatrix i.succ 0 = 0 := fun i => by
    rw [reachMatrix_apply]
    simp [Fin.succ_ne_zero, prependRow_P_succ_zero]
  have hsub : (M.prependRow row).reachMatrix.submatrix Fin.succ Fin.succ =
      M.reachMatrix := by
    ext i j
    simp only [Matrix.submatrix_apply, reachMatrix_apply,
      prependRow_sink, prependRow_target, Fin.succ_inj, prependRow_P_succ_succ]
  simp [h00, hcol0, hsub]

theorem prependRow_det_evalReachMatrix {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) (v : Fin m → ℝ) :
    ((M.prependRow row).evalReachMatrix v).det = (M.evalReachMatrix v).det := by
  rw [← evalReal_valueDen, ← evalReal_valueDen, prependRow_valueDen]

theorem prependRow_valueFunction_succ {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) (i : Fin n) (v : Fin m → ℝ) :
    (M.prependRow row).valueFunction i.succ v = M.valueFunction i v := by
  by_cases hdet : (M.evalReachMatrix v).det = 0
  · have hdet' : ((M.prependRow row).evalReachMatrix v).det = 0 := by
      rw [prependRow_det_evalReachMatrix]; exact hdet
    rw [valueFunction_eq_div, valueFunction_eq_div, evalReal_valueDen, evalReal_valueDen,
      hdet, hdet', div_zero, div_zero]
  · have hdet' : ((M.prependRow row).evalReachMatrix v).det ≠ 0 := by
      rw [prependRow_det_evalReachMatrix]; exact hdet
    let y : Fin (n + 1) → ℝ :=
      Fin.cons (∑ j : Fin n, evalReal (row j) v * M.valueFunction j v)
        (fun r => M.valueFunction r v)
    have hy : (M.prependRow row).evalReachMatrix v *ᵥ y = (M.prependRow row).reachRhs := by
      rw [(M.prependRow row).evalReachMatrix_mulVec_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [prependRow_target]; exact M.valueFunction_target hdet
      · rw [prependRow_sink]; exact M.valueFunction_sink hdet
      · intro s hss hst
        induction s using Fin.cases with
        | zero =>
          simp only [y, Fin.cons_zero, Fin.sum_univ_succ, prependRow_P_zero_zero,
            prependRow_P_zero_succ, evalReal_zero, zero_mul, zero_add, Fin.cons_succ]
        | succ r =>
          have hrs : r ≠ M.sink := fun h => hss (by rw [prependRow_sink, h])
          have hrt : r ≠ M.target := fun h => hst (by rw [prependRow_target, h])
          simp only [y, Fin.cons_succ, Fin.sum_univ_succ, prependRow_P_succ_zero,
            prependRow_P_succ_succ, evalReal_zero, zero_mul, zero_add]
          exact M.valueFunction_eq_sum hdet hrs hrt
    have heq := (M.prependRow row).eq_valueFunction_of_mulVec v hdet' hy
    exact (congrFun heq i.succ).symm

theorem prependRow_valueFunction_zero {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) (v : Fin m → ℝ) :
    (M.prependRow row).valueFunction 0 v =
      ∑ j : Fin n, evalReal (row j) v * M.valueFunction j v := by
  by_cases hdet : (M.evalReachMatrix v).det = 0
  · have hdet' : ((M.prependRow row).evalReachMatrix v).det = 0 := by
      rw [prependRow_det_evalReachMatrix]; exact hdet
    have h0 : ∀ j : Fin n, M.valueFunction j v = 0 := fun j => by
      rw [valueFunction_eq_div, evalReal_valueDen, hdet, div_zero]
    rw [valueFunction_eq_div, evalReal_valueDen, hdet', div_zero]
    simp [h0]
  · have hdet' : ((M.prependRow row).evalReachMatrix v).det ≠ 0 := by
      rw [prependRow_det_evalReachMatrix]; exact hdet
    rw [(M.prependRow row).valueFunction_eq_sum hdet' (prependRow_zero_ne_sink M row)
      (prependRow_zero_ne_target M row), Fin.sum_univ_succ]
    simp only [prependRow_P_zero_zero, prependRow_P_zero_succ, evalReal_zero, zero_mul, zero_add,
      prependRow_valueFunction_succ]

theorem prependRow_isGraphPreserving_iff {m n : ℕ} (M : ParametricMC m n)
    (row : Fin n → MvPolynomial (Fin m) ℚ) (v : Fin m → ℝ) :
    (M.prependRow row).IsGraphPreserving v ↔
      M.IsGraphPreserving v ∧
      (∀ j : Fin n, row j ≠ 0 → 0 < evalReal (row j) v ∧ evalReal (row j) v ≤ 1) ∧
      ∑ j : Fin n, evalReal (row j) v = 1 := by
  constructor
  · intro ⟨hpos, hsum⟩
    refine ⟨⟨fun i j hij => hpos i.succ j.succ hij, fun i => ?_⟩,
      fun j hj => hpos 0 j.succ hj, ?_⟩
    · have hi := hsum i.succ
      simpa [Fin.sum_univ_succ, prependRow_P_succ_zero, prependRow_P_succ_succ] using hi
    · have h0 := hsum 0
      simpa [Fin.sum_univ_succ, prependRow_P_zero_zero, prependRow_P_zero_succ] using h0
  · rintro ⟨⟨hMpos, hMsum⟩, hrpos, hrsum⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' => exact hrpos j' hij
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' => exact hMpos i' j' hij
    · induction i using Fin.cases with
      | zero =>
        simpa [Fin.sum_univ_succ, prependRow_P_zero_zero, prependRow_P_zero_succ] using hrsum
      | succ i' =>
        simpa [Fin.sum_univ_succ, prependRow_P_succ_zero, prependRow_P_succ_succ] using hMsum i'

theorem prependRow_isWellFormed {m n : ℕ} {M : ParametricMC m n} (hwf : M.IsWellFormed)
    (row : Fin n → MvPolynomial (Fin m) ℚ) (hreach : ∃ j : Fin n, row j ≠ 0 ∧ j ≠ M.sink) :
    (M.prependRow row).IsWellFormed := by
  have hlift : ∀ a b : Fin n, M.CanReach a b → (M.prependRow row).CanReach a.succ b.succ := by
    intro a b hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hedge ih => exact ih.tail hedge
  refine ⟨fun j => ?_, fun j => ?_, fun i hi => ?_⟩
  · rw [prependRow_target]
    induction j using Fin.cases with
    | zero => simp [prependRow_P_succ_zero, (Fin.succ_ne_zero _).symm]
    | succ j' => simpa [prependRow_P_succ_succ, Fin.succ_inj] using hwf.1 j'
  · rw [prependRow_sink]
    induction j using Fin.cases with
    | zero => simp [prependRow_P_succ_zero, (Fin.succ_ne_zero _).symm]
    | succ j' => simpa [prependRow_P_succ_succ, Fin.succ_inj] using hwf.2.1 j'
  · rw [prependRow_target]
    induction i using Fin.cases with
    | zero =>
      obtain ⟨j, hjne, hjsink⟩ := hreach
      have hedge0 : (M.prependRow row).HasEdge 0 j.succ := by
        rw [hasEdge_iff, prependRow_P_zero_succ]; exact hjne
      exact Relation.ReflTransGen.head hedge0 (hlift j M.target (hwf.2.2 j hjsink))
    | succ i' =>
      have his : i' ≠ M.sink := fun h => hi (by rw [prependRow_sink, h])
      exact hlift i' M.target (hwf.2.2 i' his)

/-- Lift a pMC from `m` variables to `m + 1` variables by shifting existing variables via
`Fin.succ`, leaving variable `0` fresh. -/
noncomputable def liftVars {m n : ℕ} (M : ParametricMC m n) : ParametricMC (m + 1) n where
  P i j := MvPolynomial.rename Fin.succ (M.P i j)
  hn := M.hn

theorem evalReal_rename_succ {m : ℕ} (p : MvPolynomial (Fin m) ℚ) (v : Fin (m + 1) → ℝ) :
    evalReal (MvPolynomial.rename Fin.succ p) v = evalReal p (v ∘ Fin.succ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp => simp [map_mul, hp, MvPolynomial.rename_X]

theorem liftVars_P_ne_zero_iff {m n : ℕ} (M : ParametricMC m n) (i j : Fin n) :
    M.liftVars.P i j ≠ 0 ↔ M.P i j ≠ 0 := by
  constructor
  · intro h h0; apply h; simp [liftVars, h0]
  · intro h h0; apply h
    exact MvPolynomial.rename_injective Fin.succ (Fin.succ_injective m)
      (by simpa [liftVars] using h0)

theorem liftVars_isGraphPreserving_iff {m n : ℕ} (M : ParametricMC m n) (v : Fin (m + 1) → ℝ) :
    M.liftVars.IsGraphPreserving v ↔ M.IsGraphPreserving (v ∘ Fin.succ) := by
  constructor
  · intro ⟨hpos, hsum⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have h := hpos i j ((M.liftVars_P_ne_zero_iff i j).mpr hij)
      simpa [liftVars, evalReal_rename_succ] using h
    · simpa [liftVars, evalReal_rename_succ] using hsum i
  · intro ⟨hpos, hsum⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have h := hpos i j ((M.liftVars_P_ne_zero_iff i j).mp hij)
      simpa [liftVars, evalReal_rename_succ] using h
    · simpa [liftVars, evalReal_rename_succ] using hsum i

theorem liftVars_evalReachMatrix {m n : ℕ} (M : ParametricMC m n) (v : Fin (m + 1) → ℝ) :
    M.liftVars.evalReachMatrix v = M.evalReachMatrix (v ∘ Fin.succ) := by
  ext i j
  simp only [evalReachMatrix_apply]
  change (if i = j then 1 else 0) -
      (if i = M.sink ∨ i = M.target then 0
        else evalReal (MvPolynomial.rename Fin.succ (M.P i j)) v) = _
  rw [evalReal_rename_succ]

theorem liftVars_valueFunction {m n : ℕ} (M : ParametricMC m n) (i : Fin n) (v : Fin (m + 1) → ℝ) :
    M.liftVars.valueFunction i v = M.valueFunction i (v ∘ Fin.succ) := by
  rw [valueFunction_eq_div, valueFunction_eq_div, evalReal_valueNum, evalReal_valueDen,
    evalReal_valueNum, evalReal_valueDen, liftVars_evalReachMatrix]
  rfl

theorem liftVars_isWellFormed_iff {m n : ℕ} (M : ParametricMC m n) :
    M.liftVars.IsWellFormed ↔ M.IsWellFormed := by
  have hedge : ∀ a b : Fin n, M.liftVars.HasEdge a b ↔ M.HasEdge a b :=
    M.liftVars_P_ne_zero_iff
  have hreach : ∀ a b : Fin n, M.liftVars.CanReach a b ↔ M.CanReach a b := fun a b => by
    constructor <;> intro hr
    · induction hr with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail ((hedge _ _).mp h)
    · induction hr with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail ((hedge _ _).mpr h)
  have ht_eq : M.liftVars.target = M.target := rfl
  have hs_eq : M.liftVars.sink = M.sink := rfl
  constructor
  · intro ⟨ht, hs, hr⟩
    refine ⟨fun j => ?_, fun j => ?_, fun i hi => (hreach i M.target).mp (hr i hi)⟩
    · have h := ht j
      rw [ht_eq] at h
      apply MvPolynomial.rename_injective Fin.succ (Fin.succ_injective m)
      by_cases hj : j = M.target <;> simp_all [liftVars]
    · have h := hs j
      rw [hs_eq] at h
      apply MvPolynomial.rename_injective Fin.succ (Fin.succ_injective m)
      by_cases hj : j = M.sink <;> simp_all [liftVars]
  · intro ⟨ht, hs, hr⟩
    refine ⟨fun j => ?_, fun j => ?_, fun i hi => (hreach i M.target).mpr (hr i hi)⟩
    · rw [ht_eq]; change MvPolynomial.rename Fin.succ (M.P M.target j) = _
      rw [ht j]; split_ifs <;> simp
    · rw [hs_eq]; change MvPolynomial.rename Fin.succ (M.P M.sink j) = _
      rw [hs j]; split_ifs <;> simp

end ParametricMC

/-! ### Encoded pMC Representation and Decision Problems (`main.tex:248–253, 293`) -/

/-- Sum-of-products encoding of a monomial `(c, [k₁, …, k_r])` representing `c · ∏ X_{k_t}` with
binary rational coefficient and unary exponent multiplicity (`main.tex:248–251`). -/
abbrev EncodedMonomial : Type := ℚ × List ℕ

/-- Sum-of-products encoding of a multivariate rational polynomial. -/
abbrev EncodedPoly : Type := List EncodedMonomial

/-- An encoded weighted transition `(src, dst, poly)`. -/
abbrev EncodedEdge : Type := ℕ × ℕ × EncodedPoly

/-- Encoded parametric Markov chain `(numVars, numStates, edges)`. -/
abbrev EncodedPMC : Type := ℕ × ℕ × List EncodedEdge

/-- Encoded NWR decision instance `(M, i, j)`. -/
abbrev NWRInstance : Type := EncodedPMC × ℕ × ℕ

/-- Encoded monotonicity decision instance `(M, i, k)`. -/
abbrev MonInstance : Type := EncodedPMC × ℕ × ℕ

/-- Binary-coefficient, unary-exponent encoding of `EncodedPoly`. -/
@[expose] def encEncodedPoly : EncodedPoly ↪ List Bool :=
  encList (encPair encRat (encList encNat))

/-- Encoding of `EncodedEdge`. -/
@[expose] def encEncodedEdge : EncodedEdge ↪ List Bool :=
  encPair encNat (encPair encNat encEncodedPoly)

/-- Encoding of `EncodedPMC`. -/
@[expose] def encEncodedPMC : EncodedPMC ↪ List Bool :=
  encPair encNat (encPair encNat (encList encEncodedEdge))

/-- Encoding of `NWRInstance`. -/
@[expose] def encNWR : NWRInstance ↪ List Bool :=
  encPair encEncodedPMC (encPair encNat encNat)

/-- Encoding of `MonInstance`. -/
@[expose] def encMon : MonInstance ↪ List Bool :=
  encPair encEncodedPMC (encPair encNat encNat)

/-- Decode an `EncodedMonomial` into `ℚ[x₁, …, xₘ]` (clamping out-of-range variable indices to
`1`). -/
noncomputable def decodeMonomial (m : ℕ) (t : EncodedMonomial) : MvPolynomial (Fin m) ℚ :=
  C t.1 * (t.2.map fun k => if h : k < m then X ⟨k, h⟩ else 1).prod

/-- Decode an `EncodedPoly` into `ℚ[x₁, …, xₘ]`. -/
noncomputable def decodePoly (m : ℕ) (p : EncodedPoly) : MvPolynomial (Fin m) ℚ :=
  (p.map (decodeMonomial m)).sum

/-- Decode an `EncodedPMC` with `n ≥ 2` states into `ParametricMC E.1 E.2.1`, summing parallel
encoded edges sharing the same `(src, dst)` pair. -/
noncomputable def decodePMC (E : EncodedPMC) (hn : 2 ≤ E.2.1) : ParametricMC E.1 E.2.1 where
  P i j :=
    ((E.2.2.filter fun e => decide (e.1 = i.val ∧ e.2.1 = j.val)).map
      fun e => decodePoly E.1 e.2.2).sum
  hn := hn

/-- The NWR decision problem (`main.tex:293`): valid `(E, i, j)` with `i ⊴ j`. -/
@[expose] def NWRProblem : Set NWRInstance :=
  {x | ∃ (hn : 2 ≤ x.1.2.1) (hi : x.2.1 < x.1.2.1) (hj : x.2.2 < x.1.2.1),
    (decodePMC x.1 hn).NeverWorse ⟨x.2.1, hi⟩ ⟨x.2.2, hj⟩}

/-- The monotonicity decision problem (`main.tex:293`): valid `(E, i, k)` with
`M.IsMonotoneInc i k`. -/
@[expose] def MonotonicityProblem : Set MonInstance :=
  {x | ∃ (hn : 2 ≤ x.1.2.1) (hi : x.2.1 < x.1.2.1) (hk : x.2.2 < x.1.1),
    (decodePMC x.1 hn).IsMonotoneInc ⟨x.2.1, hi⟩ ⟨x.2.2, hk⟩}

/-- Well-formed NWR instances (`2 ≤ n`, `i, j < n`, and `decodePMC` is well-formed). -/
abbrev ValidNWRInstance : Type :=
  {x : NWRInstance // ∃ (hn : 2 ≤ x.1.2.1), x.2.1 < x.1.2.1 ∧ x.2.2 < x.1.2.1 ∧
    (decodePMC x.1 hn).IsWellFormed}

/-- Well-formed monotonicity instances (`2 ≤ n`, `i < n`, `k < m`, well-formed). -/
abbrev ValidMonInstance : Type :=
  {x : MonInstance // ∃ (hn : 2 ≤ x.1.2.1), x.2.1 < x.1.2.1 ∧ x.2.2 < x.1.1 ∧
    (decodePMC x.1 hn).IsWellFormed}

/-- Encoding of `ValidNWRInstance` induced by `encNWR`. -/
@[expose] def encValidNWR : ValidNWRInstance ↪ List Bool :=
  ⟨fun x => encNWR x.1, fun _ _ h => Subtype.ext (encNWR.injective h)⟩

/-- Encoding of `ValidMonInstance` induced by `encMon`. -/
@[expose] def encValidMon : ValidMonInstance ↪ List Bool :=
  ⟨fun x => encMon x.1, fun _ _ h => Subtype.ext (encMon.injective h)⟩

/-- NWR decision problem restricted to well-formed pMC instances. -/
@[expose] def ValidNWRProblem : Set ValidNWRInstance :=
  {x | x.1 ∈ NWRProblem}

/-- Monotonicity decision problem restricted to well-formed pMC instances. -/
@[expose] def ValidMonProblem : Set ValidMonInstance :=
  {x | x.1 ∈ MonotonicityProblem}

/-! ### Theorem 3 (`thm:nwr2mon`, `main.tex:295–300`) -/

/-- Semantic pMC construction of Theorem 3 (`main.tex:298–300`): lift existing variables by
`Fin.succ` (leaving `x₀` fresh) and prepend state `0` transitioning to `j.succ` with `x₀` and to
`i.succ` with `1 - x₀`. -/
noncomputable def nwrToMonPMC {m n : ℕ} (M : ParametricMC m n) (i j : Fin n) :
    ParametricMC (m + 1) (n + 1) :=
  M.liftVars.prependRow fun r => (if r = j then X 0 else 0) + (if r = i then 1 - X 0 else 0)

/-- **Theorem 3 (semantic pMC form, `thm:nwr2mon`, `main.tex:295–300`)**:
For any pMC `M` and states `i, j`, `nwrToMonPMC M i j` is monotonically increasing from state `0`
in the fresh parameter `x₀` iff `i ⊴ j` in `M`. Moreover, when `i ≠ j`, simplicity is preserved,
and when `i ≠ sink ∨ j ≠ sink`, well-formedness is preserved. -/
theorem thm_nwr2mon_pmc {m n : ℕ} (M : ParametricMC m n) (i j : Fin n) :
    let M' := nwrToMonPMC M i j
    (M'.IsMonotoneInc 0 0 ↔ M.NeverWorse i j) ∧
    (∀ v : Fin (m + 1) → ℝ,
      M'.valueFunction 0 v =
        v 0 * M.valueFunction j (v ∘ Fin.succ) + (1 - v 0) * M.valueFunction i (v ∘ Fin.succ)) ∧
    (∀ v : Fin (m + 1) → ℝ,
      (M'.evalReachMatrix v).det = (M.evalReachMatrix (v ∘ Fin.succ)).det) ∧
    (M.IsSimple → i ≠ j → M'.IsSimple) ∧
    (M.IsWellFormed → (i ≠ M.sink ∨ j ≠ M.sink) → M'.IsWellFormed) := by
  intro M'
  let row : Fin n → MvPolynomial (Fin (m + 1)) ℚ :=
    fun r => (if r = j then X 0 else 0) + (if r = i then 1 - X 0 else 0)
  have hval0 : ∀ v : Fin (m + 1) → ℝ, M'.valueFunction 0 v =
      v 0 * M.valueFunction j (v ∘ Fin.succ) + (1 - v 0) * M.valueFunction i (v ∘ Fin.succ) := by
    intro v
    dsimp only [M']; rw [nwrToMonPMC, ParametricMC.prependRow_valueFunction_zero]
    simp_rw [ParametricMC.liftVars_valueFunction, evalReal_add, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ r : Fin n, evalReal (if r = j then X (R := ℚ) (0 : Fin (m + 1)) else 0) v *
        M.valueFunction r (v ∘ Fin.succ) = v 0 * M.valueFunction j (v ∘ Fin.succ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h2 : ∑ r : Fin n, evalReal (if r = i then 1 - X (R := ℚ) (0 : Fin (m + 1)) else 0) v *
        M.valueFunction r (v ∘ Fin.succ) = (1 - v 0) * M.valueFunction i (v ∘ Fin.succ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [h1, h2]
  have hdet : ∀ v : Fin (m + 1) → ℝ,
      (M'.evalReachMatrix v).det = (M.evalReachMatrix (v ∘ Fin.succ)).det := fun v => by
    dsimp only [M']; rw [nwrToMonPMC, ParametricMC.prependRow_det_evalReachMatrix,
      ParametricMC.liftVars_evalReachMatrix]
  have hX0_ne : (X (R := ℚ) (0 : Fin (m + 1))) ≠ 0 := MvPolynomial.X_ne_zero 0
  have h1X0_ne : (1 : MvPolynomial (Fin (m + 1)) ℚ) - X 0 ≠ 0 := by
    intro h
    have h0 := congrArg (MvPolynomial.eval (0 : Fin (m + 1) → ℚ)) h
    simp at h0
  have hrow_sum : ∀ v : Fin (m + 1) → ℝ, ∑ r : Fin n, evalReal (row r) v = 1 := fun v => by
    simp only [row, evalReal_add, Finset.sum_add_distrib]
    have h1 : ∑ r : Fin n, evalReal (if r = j then X (R := ℚ) (0 : Fin (m + 1)) else 0) v =
        v 0 := by
      rw [Finset.sum_eq_single j] <;> simp_all
    have h2 : ∑ r : Fin n, evalReal (if r = i then 1 - X (R := ℚ) (0 : Fin (m + 1)) else 0) v =
        1 - v 0 := by
      rw [Finset.sum_eq_single i] <;> simp_all
    rw [h1, h2]; ring
  have hgp_ne : i ≠ j → ∀ v : Fin (m + 1) → ℝ,
      M'.IsGraphPreserving v ↔
        M.IsGraphPreserving (v ∘ Fin.succ) ∧ 0 < v 0 ∧ v 0 < 1 := by
    intro hij v
    dsimp only [M']; rw [nwrToMonPMC, ParametricMC.prependRow_isGraphPreserving_iff,
      ParametricMC.liftVars_isGraphPreserving_iff]
    constructor
    · rintro ⟨hM, hrpos, _⟩
      have hjne : row j ≠ 0 := by simp [row, hij.symm]
      have hine : row i ≠ 0 := by simpa [row, hij] using h1X0_ne
      have hjp := hrpos j hjne
      have hip := hrpos i hine
      simp only [hij.symm, hij, ite_true, ite_false, add_zero, zero_add, evalReal_X,
        evalReal_sub, evalReal_one] at hjp hip
      exact ⟨hM, hjp.1, by linarith⟩
    · rintro ⟨hM, hv0, hv1⟩
      refine ⟨hM, fun r hr => ?_, hrow_sum v⟩
      by_cases hrj : r = j
      · subst hrj; simp only [hij.symm, ite_true, ite_false, add_zero, evalReal_X]
        exact ⟨hv0, hv1.le⟩
      · by_cases hri : r = i
        · subst hri; simp only [hij, ite_true, ite_false, zero_add, evalReal_sub,
            evalReal_one, evalReal_X]
          exact ⟨by linarith, by linarith⟩
        · exfalso; apply hr; simp [hrj, hri]
  have hiff : M'.IsMonotoneInc 0 0 ↔ M.NeverWorse i j := by
    by_cases hij : i = j
    · subst hij
      constructor
      · intro _ v _; exact le_rfl
      · intro _ u v _ _ ⟨ε, _, heq⟩
        rw [hval0 u, hval0 v]
        have hcomp : v ∘ Fin.succ = u ∘ Fin.succ := by
          funext r; simp [heq]
        rw [hcomp]; linarith
    · constructor
      · intro hmon w hw
        let u : Fin (m + 1) → ℝ := Fin.cons (1 / 4 : ℝ) w
        let v : Fin (m + 1) → ℝ := Fin.cons (3 / 4 : ℝ) w
        have hu : M'.IsGraphPreserving u := (hgp_ne hij u).mpr
          ⟨by simpa [u] using hw, by simp only [u, Fin.cons_zero]; norm_num,
            by simp only [u, Fin.cons_zero]; norm_num⟩
        have hv : M'.IsGraphPreserving v := (hgp_ne hij v).mpr
          ⟨by simpa [v] using hw, by simp only [v, Fin.cons_zero]; norm_num,
            by simp only [v, Fin.cons_zero]; norm_num⟩
        have hupd : v = Function.update u 0 (u 0 + 1 / 2) := by
          funext r
          induction r using Fin.cases with
          | zero => simp [u, v]; norm_num
          | succ r' => simp [u, v]
        have hle := hmon u v hu hv ⟨1 / 2, by norm_num, hupd⟩
        rw [hval0 u, hval0 v] at hle
        have huc : u ∘ Fin.succ = w := by funext r; rfl
        have hvc : v ∘ Fin.succ = w := by funext r; rfl
        rw [huc, hvc] at hle
        simp only [u, v, Fin.cons_zero] at hle
        linarith
      · intro hnwr u v hu hv ⟨ε, hε, heq⟩
        have hw : M.IsGraphPreserving (u ∘ Fin.succ) := ((hgp_ne hij u).mp hu).1
        have hcomp : v ∘ Fin.succ = u ∘ Fin.succ := by
          funext r; simp [heq]
        have hv0 : v 0 = u 0 + ε := by simp [heq]
        rw [hval0 u, hval0 v, hcomp, hv0]
        have hle := hnwr (u ∘ Fin.succ) hw
        nlinarith
  refine ⟨hiff, hval0, hdet, ?_, ?_⟩
  · intro hsimple hij v
    rw [hgp_ne hij v, hsimple (v ∘ Fin.succ)]
    constructor
    · rintro ⟨hc, h0, h1⟩ r
      induction r using Fin.cases with
      | zero => exact ⟨h0, h1⟩
      | succ r' => exact hc r'
    · intro hc
      exact ⟨fun r => hc r.succ, (hc 0).1, (hc 0).2⟩
  · intro hwf hne
    refine ParametricMC.prependRow_isWellFormed (M.liftVars_isWellFormed_iff.mpr hwf) row ?_
    by_cases hij : i = j
    · subst hij
      have his : i ≠ M.sink := by rcases hne with h | h <;> exact h
      refine ⟨i, ?_, his⟩
      simp [row]
    · rcases hne with his | hjs
      · refine ⟨i, ?_, his⟩; simpa [row, hij] using h1X0_ne
      · have hji : j ≠ i := Ne.symm hij
        refine ⟨j, ?_, hjs⟩; simp [row, hji]

/-- Polynomial-time computable map for Theorem 3 (`thm:nwr2mon`): shifts states and variables by
`+1` and prepends state `0` with transitions `0 --x₀--> j + 1` and `0 --(1 - x₀)--> i + 1`. -/
@[expose] def nwrToMonMap (x : NWRInstance) : MonInstance :=
  if decide (2 ≤ x.1.2.1 ∧ x.2.1 < x.1.2.1 ∧ x.2.2 < x.1.2.1) then
    let shifted : List EncodedEdge :=
      x.1.2.2.map fun e => (e.1 + 1, e.2.1 + 1, e.2.2.map fun t => (t.1, t.2.map (· + 1)))
    let e1 : EncodedEdge := (0, x.2.2 + 1, [(1, [0])])
    let e2 : EncodedEdge := (0, x.2.1 + 1, [(1, []), (-1, [0])])
    ((x.1.1 + 1, x.1.2.1 + 1, e1 :: e2 :: shifted), 0, 0)
  else
    ((0, 0, []), 0, 0)

private theorem polyMap {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime (List.map f) (encList encA) (encList encB) :=
  ComputableInPolyTime.mapWith (hf.comp (ComputableInPolyTime.snd encBool encA))
    (ComputableInPolyTime.const true) ComputableInPolyTime.id'

private theorem poly_add1 : ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat :=
  ComputableInPolyTime.binary_add' .id' (.const 1)

private theorem poly_shiftEdgeFull :
    ComputableInPolyTime
      (fun e : EncodedEdge => (e.1 + 1, e.2.1 + 1, e.2.2.map fun t => (t.1, t.2.map (· + 1))))
      encEncodedEdge encEncodedEdge := by
  have hmon : ComputableInPolyTime (fun t : EncodedMonomial => (t.1, t.2.map (· + 1)))
      (encPair encRat (encList encNat)) (encPair encRat (encList encNat)) :=
    (ComputableInPolyTime.fst encRat (encList encNat)).prod
      ((polyMap poly_add1).comp (ComputableInPolyTime.snd encRat (encList encNat)))
  have hpoly : ComputableInPolyTime
      (fun p : EncodedPoly => p.map fun t => (t.1, t.2.map (· + 1)))
      encEncodedPoly encEncodedPoly := polyMap hmon
  exact (poly_add1.comp (ComputableInPolyTime.fst encNat _)).prod
    ((poly_add1.comp ((ComputableInPolyTime.fst encNat encEncodedPoly).comp
        (ComputableInPolyTime.snd encNat _))).prod
      (hpoly.comp ((ComputableInPolyTime.snd encNat encEncodedPoly).comp
        (ComputableInPolyTime.snd encNat _))))

theorem computableInPolyTime_nwrToMonMap : ComputableInPolyTime nwrToMonMap encNWR encMon := by
  have hE : ComputableInPolyTime (fun x : NWRInstance => x.1) encNWR encEncodedPMC := .fst _ _
  have hm : ComputableInPolyTime (fun x : NWRInstance => x.1.1) encNWR encNat :=
    (ComputableInPolyTime.fst encNat _).comp hE
  have hn : ComputableInPolyTime (fun x : NWRInstance => x.1.2.1) encNWR encNat :=
    ((ComputableInPolyTime.fst encNat _).comp (ComputableInPolyTime.snd encNat _)).comp hE
  have hedges : ComputableInPolyTime (fun x : NWRInstance => x.1.2.2) encNWR
      (encList encEncodedEdge) :=
    ((ComputableInPolyTime.snd encNat _).comp (ComputableInPolyTime.snd encNat _)).comp hE
  have h2 := ComputableInPolyTime.snd encEncodedPMC (encPair encNat encNat)
  have hi : ComputableInPolyTime (fun x : NWRInstance => x.2.1) encNWR encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp h2
  have hj : ComputableInPolyTime (fun x : NWRInstance => x.2.2) encNWR encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp h2
  have hguard : ComputableInPolyTime
      (fun x : NWRInstance => decide (2 ≤ x.1.2.1 ∧ x.2.1 < x.1.2.1 ∧ x.2.2 < x.1.2.1))
      encNWR encBool :=
    ComputableInPolyTime.decide_and (ComputableInPolyTime.binary_le' (.const 2) hn)
      (ComputableInPolyTime.decide_and (ComputableInPolyTime.binary_lt' hi hn)
        (ComputableInPolyTime.binary_lt' hj hn))
  have hsh := (polyMap poly_shiftEdgeFull).comp hedges
  have he1 : ComputableInPolyTime
      (fun x : NWRInstance => ((0 : ℕ), x.2.2 + 1, ([(1, [0])] : EncodedPoly)))
      encNWR encEncodedEdge := (ComputableInPolyTime.const (0 : ℕ)).prod
    ((poly_add1.comp hj).prod (ComputableInPolyTime.const ([(1, [0])] : EncodedPoly)))
  have he2 : ComputableInPolyTime
      (fun x : NWRInstance => ((0 : ℕ), x.2.1 + 1, ([(1, []), (-1, [0])] : EncodedPoly)))
      encNWR encEncodedEdge := (ComputableInPolyTime.const (0 : ℕ)).prod
    ((poly_add1.comp hi).prod (ComputableInPolyTime.const ([(1, []), (-1, [0])] : EncodedPoly)))
  have hcons := (ComputableInPolyTime.cons encEncodedEdge).comp
    (he1.prod ((ComputableInPolyTime.cons encEncodedEdge).comp (he2.prod hsh)))
  have hbody : ComputableInPolyTime
      (fun x : NWRInstance => ((x.1.1 + 1, x.1.2.1 + 1,
        (0, x.2.2 + 1, [(1, [0])]) :: (0, x.2.1 + 1, [(1, []), (-1, [0])]) ::
          x.1.2.2.map fun e => (e.1 + 1, e.2.1 + 1, e.2.2.map fun t => (t.1, t.2.map (· + 1)))),
        (0 : ℕ), (0 : ℕ))) encNWR encMon :=
    ((poly_add1.comp hm).prod ((poly_add1.comp hn).prod hcons)).prod
      ((ComputableInPolyTime.const (0 : ℕ)).prod (ComputableInPolyTime.const (0 : ℕ)))
  exact (hguard.ite hbody (ComputableInPolyTime.const ((0, 0, []), 0, 0))).of_enc_eq fun x =>
    congrArg encMon (by unfold nwrToMonMap; rfl)

private theorem decodeMonomial_shift (m : ℕ) (t : EncodedMonomial) :
    decodeMonomial (m + 1) (t.1, t.2.map (· + 1)) =
      MvPolynomial.rename Fin.succ (decodeMonomial m t) := by
  simp only [decodeMonomial, map_mul, MvPolynomial.rename_C, List.map_map, Function.comp_def]
  congr 1
  induction t.2 with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    congr 1
    by_cases hk : k < m
    · have hk1 : k + 1 < m + 1 := by omega
      simp [hk, hk1, MvPolynomial.rename_X]
    · have hk1 : ¬ k + 1 < m + 1 := by omega
      simp [hk, hk1]

private theorem decodePoly_shift (m : ℕ) (p : EncodedPoly) :
    decodePoly (m + 1) (p.map fun t => (t.1, t.2.map (· + 1))) =
      MvPolynomial.rename Fin.succ (decodePoly m p) := by
  induction p with
  | nil => simp [decodePoly]
  | cons t ts ih =>
    simp only [decodePoly, List.map_cons, List.sum_cons, map_add]
    rw [decodeMonomial_shift]
    exact congrArg _ ih

private theorem decodePMC_nwrToMon (E : EncodedPMC) (hn : 2 ≤ E.2.1) (i j : ℕ)
    (hi : i < E.2.1) (hj : j < E.2.1) :
    decodePMC (E.1 + 1, E.2.1 + 1,
      (0, j + 1, [(1, [0])]) :: (0, i + 1, [(1, []), (-1, [0])]) ::
        E.2.2.map fun e => (e.1 + 1, e.2.1 + 1, e.2.2.map fun t => (t.1, t.2.map (· + 1))))
      (by dsimp only; omega) = nwrToMonPMC (decodePMC E hn) ⟨i, hi⟩ ⟨j, hj⟩ := by
  let shifted : List EncodedEdge :=
    E.2.2.map fun e => (e.1 + 1, e.2.1 + 1, e.2.2.map fun t => (t.1, t.2.map (· + 1)))
  change decodePMC (E.1 + 1, E.2.1 + 1,
      (0, j + 1, [(1, [0])]) :: (0, i + 1, [(1, []), (-1, [0])]) :: shifted)
      (by dsimp only; omega) = _
  apply ParametricMC.ext
  funext r c
  dsimp only [decodePMC]
  have hsh_zero : ∀ k : ℕ,
      (shifted.filter fun e => decide (e.1 = 0 ∧ e.2.1 = k)) = [] := fun k => by
    rw [List.filter_eq_nil_iff]
    intro e he; simp only [shifted, List.mem_map] at he; obtain ⟨e₀, _, rfl⟩ := he; simp
  have hsh_col0 : ∀ k : ℕ,
      (shifted.filter fun e => decide (e.1 = k ∧ e.2.1 = 0)) = [] := fun k => by
    rw [List.filter_eq_nil_iff]
    intro e he; simp only [shifted, List.mem_map] at he; obtain ⟨e₀, _, rfl⟩ := he; simp
  have hsh_succ : ∀ a b : ℕ,
      ((shifted.filter fun e => decide (e.1 = a + 1 ∧ e.2.1 = b + 1)).map
        fun e => decodePoly (E.1 + 1) e.2.2).sum =
      MvPolynomial.rename Fin.succ
        (((E.2.2.filter fun e => decide (e.1 = a ∧ e.2.1 = b)).map
          fun e => decodePoly E.1 e.2.2).sum) := fun a b => by
    dsimp only [shifted]
    induction E.2.2 with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.filter_cons, Nat.add_right_cancel_iff]
      by_cases h : e.1 = a ∧ e.2.1 = b
      · simp only [h, and_self, decide_true, ite_true, List.map_cons, List.sum_cons, map_add]
        rw [decodePoly_shift, ih]
      · simp only [h, decide_false, Bool.false_eq_true, ite_false, ih]
  have h0 : (0 : Fin (E.2.1 + 1)).val = 0 := rfl
  induction r using Fin.cases with
  | zero =>
    induction c using Fin.cases with
    | zero =>
      rw [h0, List.filter_cons, List.filter_cons, hsh_zero]
      simp [nwrToMonPMC, ParametricMC.prependRow_P_zero_zero]
    | succ c' =>
      have hp1 : decodePoly (E.1 + 1) [(1, [0])] = X (R := ℚ) (0 : Fin (E.1 + 1)) := by
        simp [decodePoly, decodeMonomial]
      have hp2 : decodePoly (E.1 + 1) [(1, []), (-1, [0])] =
          1 - X (R := ℚ) (0 : Fin (E.1 + 1)) := by
        simp [decodePoly, decodeMonomial, sub_eq_add_neg]
      have hcj : (j = c'.val) ↔ (c' = ⟨j, hj⟩) := by simp [Fin.ext_iff, eq_comm]
      have hci : (i = c'.val) ↔ (c' = ⟨i, hi⟩) := by simp [Fin.ext_iff, eq_comm]
      have hsc : c'.succ.val = c'.val + 1 := rfl
      rw [nwrToMonPMC, ParametricMC.prependRow_P_zero_succ, h0, hsc,
        List.filter_cons, List.filter_cons, hsh_zero]
      simp only [← hcj, ← hci]
      by_cases h1 : j = c'.val <;> by_cases h2 : i = c'.val
      · simp [h1, h2, hp1, hp2]
      · simp [h1, h2, hp1]
      · simp [h1, h2, hp2]
      · simp [h1, h2]
  | succ r' =>
    induction c using Fin.cases with
    | zero =>
      have hsr : r'.succ.val = r'.val + 1 := rfl
      rw [h0, hsr, List.filter_cons, List.filter_cons, hsh_col0]
      simp [nwrToMonPMC, ParametricMC.prependRow_P_succ_zero]
    | succ c' =>
      simp only [List.filter_cons, Fin.val_succ, (Nat.succ_ne_zero _).symm, false_and,
        decide_false, Bool.false_eq_true, ite_false, hsh_succ]
      rfl

/-- **Theorem 3 (`thm:nwr2mon`, `main.tex:295–300`)**: There is a polynomial-time many-one
reduction (`Cslib.Complexity.PolyTimeReducible`) from the NWR problem to the monotonicity
problem. -/
theorem thm_nwr2mon :
    PolyTimeReducible encNWR encMon NWRProblem MonotonicityProblem := by
  refine ⟨nwrToMonMap, computableInPolyTime_nwrToMonMap, fun x => ?_⟩
  by_cases hv : 2 ≤ x.1.2.1 ∧ x.2.1 < x.1.2.1 ∧ x.2.2 < x.1.2.1
  · obtain ⟨hn, hi, hj⟩ := hv
    have hdec := decodePMC_nwrToMon x.1 hn x.2.1 x.2.2 hi hj
    have hmap : nwrToMonMap x =
        ((x.1.1 + 1, x.1.2.1 + 1,
          (0, x.2.2 + 1, [(1, [0])]) :: (0, x.2.1 + 1, [(1, []), (-1, [0])]) ::
            x.1.2.2.map fun e => (e.1 + 1, e.2.1 + 1, e.2.2.map fun t => (t.1, t.2.map (· + 1)))),
          0, 0) := by
      simp [nwrToMonMap, hn, hi, hj]
    rw [hmap]
    dsimp only [MonotonicityProblem, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, _, hnwr⟩
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [hdec]
      exact (thm_nwr2mon_pmc (decodePMC x.1 hn) ⟨x.2.1, hi⟩ ⟨x.2.2, hj⟩).1.mpr hnwr
    · rintro ⟨_, _, _, hmon⟩
      refine ⟨hn, hi, hj, ?_⟩
      rw [hdec] at hmon
      exact (thm_nwr2mon_pmc (decodePMC x.1 hn) ⟨x.2.1, hi⟩ ⟨x.2.2, hj⟩).1.mp hmon
  · have hmap : nwrToMonMap x = ((0, 0, []), 0, 0) := by simp [nwrToMonMap, hv]
    constructor
    · rintro ⟨hn, hi, hj, _⟩; exact absurd ⟨hn, hi, hj⟩ hv
    · rintro ⟨hn', _, _, _⟩; simp [hmap] at hn'

private theorem decodePMC_twoState_wf (m : ℕ) :
    (decodePMC (m, 2, [(0, 0, [(1, [])]), (1, 1, [(1, [])])]) le_rfl).IsWellFormed := by
  refine ⟨fun j => ?_, fun j => ?_, fun i hi => ?_⟩
  · fin_cases j <;> simp [decodePMC, decodePoly, decodeMonomial, ParametricMC.target_eq]
  · fin_cases j <;> simp [decodePMC, decodePoly, decodeMonomial, ParametricMC.sink_eq]
  · fin_cases i
    · exact absurd rfl hi
    · exact .refl

/-- Fixed 2-state well-formed simple YES monotonicity instance (`sink = 0`, `target = 1`, 1 variable
`x₀`, state `1` monotonically increasing in `x₀`). -/
@[expose] def trivialYesMonInstance : MonInstance :=
  ((1, 2, [(0, 0, [(1, [])]), (1, 1, [(1, [])])]), 1, 0)

private theorem trivialYesMonInstance_mem : trivialYesMonInstance ∈ MonotonicityProblem := by
  refine ⟨le_rfl, by decide, by decide, fun u v hu hv _ => ?_⟩
  have hwf := decodePMC_twoState_wf 1
  have hdu := hwf.det_evalReachMatrix_ne_zero hu
  have hdv := hwf.det_evalReachMatrix_ne_zero hv
  change (decodePMC (1, 2, [(0, 0, [(1, [])]), (1, 1, [(1, [])])]) le_rfl).valueFunction
      (decodePMC (1, 2, [(0, 0, [(1, [])]), (1, 1, [(1, [])])]) le_rfl).target u ≤
    (decodePMC (1, 2, [(0, 0, [(1, [])]), (1, 1, [(1, [])])]) le_rfl).valueFunction
      (decodePMC (1, 2, [(0, 0, [(1, [])]), (1, 1, [(1, [])])]) le_rfl).target v
  rw [ParametricMC.valueFunction_target _ hdu, ParametricMC.valueFunction_target _ hdv]

/-- **Theorem 3 (well-formed subtype form, `thm:nwr2mon`)**: Polynomial-time many-one reduction from
well-formed NWR instances to well-formed monotonicity instances, handling `i = j` (including
`i = j = sink`) via the fixed 2-state well-formed YES instance. -/
theorem thm_nwr2mon_wellFormed :
    PolyTimeReducible encValidNWR encValidMon ValidNWRProblem ValidMonProblem := by
  let fRaw : NWRInstance → MonInstance := fun x =>
    if decide (x.2.1 = x.2.2) then trivialYesMonInstance else nwrToMonMap x
  have hfRaw_wf : ∀ x : ValidNWRInstance,
      ∃ (hn : 2 ≤ (fRaw x.1).1.2.1), (fRaw x.1).2.1 < (fRaw x.1).1.2.1 ∧
        (fRaw x.1).2.2 < (fRaw x.1).1.1 ∧ (decodePMC (fRaw x.1).1 hn).IsWellFormed := by
    intro ⟨x, hn, hi, hj, hwf⟩
    by_cases hij : x.2.1 = x.2.2
    · have hf_eq : fRaw x = trivialYesMonInstance := by simp [fRaw, hij]
      rw [hf_eq]
      dsimp only [trivialYesMonInstance]
      exact ⟨le_rfl, by decide, by decide, decodePMC_twoState_wf 1⟩
    · have hf_eq : fRaw x = nwrToMonMap x := by simp [fRaw, hij]
      have hmap : nwrToMonMap x =
          ((x.1.1 + 1, x.1.2.1 + 1,
            (0, x.2.2 + 1, [(1, [0])]) :: (0, x.2.1 + 1, [(1, []), (-1, [0])]) ::
              x.1.2.2.map fun e => (e.1 + 1, e.2.1 + 1,
                e.2.2.map fun t => (t.1, t.2.map (· + 1)))),
            0, 0) := by
        simp [nwrToMonMap, hn, hi, hj]
      rw [hf_eq, hmap]; dsimp only
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [decodePMC_nwrToMon x.1 hn x.2.1 x.2.2 hi hj]
      have hne : (⟨x.2.1, hi⟩ : Fin x.1.2.1) ≠ (decodePMC x.1 hn).sink ∨
          (⟨x.2.2, hj⟩ : Fin x.1.2.1) ≠ (decodePMC x.1 hn).sink := by
        by_contra hall; push Not at hall
        exact hij ((congrArg Fin.val hall.1).trans (congrArg Fin.val hall.2).symm)
      exact (thm_nwr2mon_pmc (decodePMC x.1 hn) ⟨x.2.1, hi⟩ ⟨x.2.2, hj⟩).2.2.2.2 hwf hne
  let f : ValidNWRInstance → ValidMonInstance := fun x => ⟨fRaw x.1, hfRaw_wf x⟩
  have hf_poly : ComputableInPolyTime f encValidNWR encValidMon := by
    have hraw : ComputableInPolyTime fRaw encNWR encMon := by
      have hi : ComputableInPolyTime (fun x : NWRInstance => x.2.1) encNWR encNat :=
        (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _)
      have hj : ComputableInPolyTime (fun x : NWRInstance => x.2.2) encNWR encNat :=
        (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)
      exact (ComputableInPolyTime.decide_eq' hi hj).ite
        (ComputableInPolyTime.const trivialYesMonInstance) computableInPolyTime_nwrToMonMap
    have hval : ComputableInPolyTime (Subtype.val : ValidNWRInstance → NWRInstance)
        encValidNWR encNWR :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact (hraw.comp hval).of_enc_eq fun _ => rfl
  refine ⟨f, hf_poly, fun ⟨x, hn, hi, hj, _⟩ => ?_⟩
  change x ∈ NWRProblem ↔ fRaw x ∈ MonotonicityProblem
  dsimp only [fRaw]
  by_cases hij : x.2.1 = x.2.2
  · simp only [hij, decide_true, ite_true]
    exact ⟨fun _ => trivialYesMonInstance_mem,
      fun _ => ⟨hn, hi, hj, fun v _ => by simp [hij]⟩⟩
  · simp only [hij, decide_false, Bool.false_eq_true, ite_false]
    have hmap : nwrToMonMap x =
        ((x.1.1 + 1, x.1.2.1 + 1,
          (0, x.2.2 + 1, [(1, [0])]) :: (0, x.2.1 + 1, [(1, []), (-1, [0])]) ::
            x.1.2.2.map fun e => (e.1 + 1, e.2.1 + 1, e.2.2.map fun t => (t.1, t.2.map (· + 1)))),
          0, 0) := by
      simp [nwrToMonMap, hn, hi, hj]
    rw [hmap]; dsimp only [MonotonicityProblem, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, _, _, hnwr⟩
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [decodePMC_nwrToMon x.1 hn x.2.1 x.2.2 hi hj]
      exact (thm_nwr2mon_pmc (decodePMC x.1 hn) ⟨x.2.1, hi⟩ ⟨x.2.2, hj⟩).1.mpr hnwr
    · rintro ⟨_, _, _, hmon⟩
      refine ⟨hn, hi, hj, ?_⟩
      rw [decodePMC_nwrToMon x.1 hn x.2.1 x.2.2 hi hj] at hmon
      exact (thm_nwr2mon_pmc (decodePMC x.1 hn) ⟨x.2.1, hi⟩ ⟨x.2.2, hj⟩).1.mp hmon

/-! ### Theorem 4 (`thm:conditional`, `main.tex:355–363`) -/

/-- Simple 2-state well-formed pMC (`sink = 0`, `target = 1`) over `m` variables, using `m` dummy
guard transitions when `m > 0` so its graph-preserving set is `(0, 1)^m` (for fixed YES/NO NWR
targets). -/
noncomputable def simpleTrivialPMC (m : ℕ) : ParametricMC m (m + 2) where
  P i j :=
    if hi : i.val < m then
      if j.val = m + 1 then X ⟨i.val, hi⟩
      else if j.val = m then 1 - X ⟨i.val, hi⟩
      else 0
    else if i.val = m then
      if j.val = m then 1 else 0
    else
      if j.val = m + 1 then 1 else 0
  hn := by omega

theorem simpleTrivialPMC_isSimple (m : ℕ) : (simpleTrivialPMC m).IsSimple := by
  intro v
  have hXne : ∀ k : Fin m, (X (R := ℚ) k) ≠ 0 := MvPolynomial.X_ne_zero
  have h1Xne : ∀ k : Fin m, (1 : MvPolynomial (Fin m) ℚ) - X k ≠ 0 := fun k h => by
    have h0 := congrArg (MvPolynomial.eval (0 : Fin m → ℚ)) h; simp at h0
  constructor
  · intro ⟨hpos, _⟩ k
    let ik : Fin (m + 2) := ⟨k.val, by omega⟩
    let it : Fin (m + 2) := ⟨m + 1, by omega⟩
    let is_ : Fin (m + 2) := ⟨m, by omega⟩
    have htne : (simpleTrivialPMC m).P ik it ≠ 0 := by
      simp [simpleTrivialPMC, ik, it, k.isLt, hXne]
    have hsne : (simpleTrivialPMC m).P ik is_ ≠ 0 := by
      simp [simpleTrivialPMC, ik, is_, k.isLt, h1Xne]
    have htp := hpos ik it htne
    have hsp := hpos ik is_ hsne
    simp only [simpleTrivialPMC, ik, it, is_, k.isLt, dite_true, ite_true,
      show m ≠ m + 1 by omega, ite_false, evalReal_X, evalReal_sub, evalReal_one] at htp hsp
    exact ⟨htp.1, by linarith⟩
  · intro hv
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · by_cases hi : i.val < m
      · by_cases hjt : j.val = m + 1
        · simp only [simpleTrivialPMC, hi, dite_true, hjt, ite_true, evalReal_X]
          exact ⟨(hv ⟨i.val, hi⟩).1, (hv ⟨i.val, hi⟩).2.le⟩
        · by_cases hjs : j.val = m
          · simp only [simpleTrivialPMC, hi, dite_true, hjs, show m ≠ m + 1 by omega, ite_false,
              ite_true, evalReal_sub, evalReal_one, evalReal_X]
            exact ⟨by linarith [(hv ⟨i.val, hi⟩).2], by linarith [(hv ⟨i.val, hi⟩).1]⟩
          · exfalso; apply hij; simp [simpleTrivialPMC, hi, hjt, hjs]
      · by_cases his : i.val = m
        · by_cases hjs : j.val = m
          · simp [simpleTrivialPMC, his, hjs]
          · exfalso; apply hij; simp [simpleTrivialPMC, his, hjs]
        · by_cases hjt : j.val = m + 1
          · simp [simpleTrivialPMC, hi, his, hjt]
          · exfalso; apply hij; simp [simpleTrivialPMC, hi, his, hjt]
    · by_cases hi : i.val < m
      · rw [← Finset.sum_subset (s₁ := {⟨m + 1, by omega⟩, ⟨m, by omega⟩}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          simp only [simpleTrivialPMC, hi, dite_true, ite_true, show m ≠ m + 1 by omega, ite_false,
            evalReal_X, evalReal_sub, evalReal_one]; ring
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
          simp [simpleTrivialPMC, hi, hj.1, hj.2]
      · by_cases his : i.val = m
        · rw [Finset.sum_eq_single ⟨m, by omega⟩]
          · simp [simpleTrivialPMC, his]
          · intro j _ hj; simp [simpleTrivialPMC, his, show j.val ≠ m from fun h => hj (Fin.ext h)]
          · exact fun h => absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single ⟨m + 1, by omega⟩]
          · simp [simpleTrivialPMC, hi, his]
          · intro j _ hj
            simp [simpleTrivialPMC, hi, his, show j.val ≠ m + 1 from fun h => hj (Fin.ext h)]
          · exact fun h => absurd (Finset.mem_univ _) h

theorem simpleTrivialPMC_isWellFormed (m : ℕ) : (simpleTrivialPMC m).IsWellFormed := by
  refine ⟨fun j => ?_, fun j => ?_, fun i hi => ?_⟩
  · have h1 : ¬ m + 1 < m := by omega
    simp [simpleTrivialPMC, ParametricMC.target_eq, h1, Fin.ext_iff]
  · simp [simpleTrivialPMC, ParametricMC.sink_eq, Fin.ext_iff]
  · by_cases him : i.val < m
    · apply Relation.ReflTransGen.single
      change (simpleTrivialPMC m).P i (simpleTrivialPMC m).target ≠ 0
      simp [simpleTrivialPMC, ParametricMC.target_eq, him, MvPolynomial.X_ne_zero]
    · have hit : i = (simpleTrivialPMC m).target := by
        ext
        have hne : i.val ≠ m := fun h => hi (Fin.ext (by simp [ParametricMC.val_sink]; omega))
        simp only [ParametricMC.val_target]; omega
      rw [hit]; exact .refl

private theorem prependConstTargetSink_props {m n' : ℕ} (M' : ParametricMC m n')
    (hM's : M'.IsSimple) (hM'wf : M'.IsWellFormed) (q : ℚ) (hq_pos : 0 < q) (hq_lt1 : q < 1) :
    let row : Fin n' → MvPolynomial (Fin m) ℚ := fun r =>
      if r = M'.target then C q else if r = M'.sink then C (1 - q) else 0
    (M'.prependRow row).IsSimple ∧ (M'.prependRow row).IsWellFormed ∧
    ∀ v ∈ ParametricMC.unitCube m, (M'.prependRow row).valueFunction 0 v = (q : ℝ) := by
  intro row
  have h1q_pos : (0 : ℚ) < 1 - q := sub_pos.mpr hq_lt1
  have hq_ne : C (σ := Fin m) q ≠ 0 := fun h =>
    (ne_of_gt hq_pos) (MvPolynomial.C_injective (Fin m) ℚ (by simpa using h))
  have hst : M'.sink ≠ M'.target := M'.sink_ne_target
  have hrow_gp : ∀ v : Fin m → ℝ,
      (∀ r : Fin n', row r ≠ 0 → 0 < evalReal (row r) v ∧ evalReal (row r) v ≤ 1) ∧
      ∑ r : Fin n', evalReal (row r) v = 1 := fun v => by
    refine ⟨fun r hr => ?_, ?_⟩
    · by_cases hrt : r = M'.target
      · simp only [row, hrt, ite_true, evalReal_C]
        exact ⟨by exact_mod_cast hq_pos, by exact_mod_cast hq_lt1.le⟩
      · by_cases hrs : r = M'.sink
        · simp only [row, hrs, hst, ite_false, ite_true, evalReal_C]
          have h1q_le : (1 - q : ℚ) ≤ 1 := by linarith
          exact ⟨by exact_mod_cast h1q_pos, by exact_mod_cast h1q_le⟩
        · exfalso; apply hr; simp [row, hrt, hrs]
    · have hsub : ∑ r : Fin n', evalReal (row r) v =
          evalReal (row M'.target) v + evalReal (row M'.sink) v := by
        rw [← Finset.sum_subset (s₁ := {M'.target, M'.sink}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hst.symm]
        · intro r _ hr
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [row, hr.1, hr.2]
      rw [hsub]
      simp only [row, ite_true, hst, ite_false, evalReal_C]
      push_cast; ring
  refine ⟨fun v => ?_, ParametricMC.prependRow_isWellFormed hM'wf row
      ⟨M'.target, by simp [row, hq_ne], hst.symm⟩, fun v hv => ?_⟩
  · rw [ParametricMC.prependRow_isGraphPreserving_iff, hM's v]
    exact ⟨fun h => h.1, fun hv => ⟨hv, (hrow_gp v).1, (hrow_gp v).2⟩⟩
  · have hM'det := hM'wf.det_evalReachMatrix_ne_zero ((hM's v).mpr hv)
    rw [ParametricMC.prependRow_valueFunction_zero]
    have hsub : ∑ r : Fin n', evalReal (row r) v * M'.valueFunction r v =
        evalReal (row M'.target) v * M'.valueFunction M'.target v +
        evalReal (row M'.sink) v * M'.valueFunction M'.sink v := by
      rw [← Finset.sum_subset (s₁ := {M'.target, M'.sink}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hst.symm]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [row, hr.1, hr.2]
    rw [hsub, M'.valueFunction_target hM'det, M'.valueFunction_sink hM'det]
    simp [row]

/-- **Theorem 4 (generalized positive-denominator pMC form, `thm:conditional`,
`main.tex:355–363`)**:
Given simple well-formed pMCs `M` and `M'` over `m` variables, `N > 0`, `β : ℚ`, and a strictly
positive denominator function `D : (Fin m → ℝ) → ℝ` on `(0, 1)^m` with
`D v * ∂_k g_i(v) = β + N * g'_0(v)` for all `v ∈ (0, 1)^m`, there exists a simple well-formed pMC
`M''` of state count `≤ max (n' + 1) (m + 2)` and two states `u, w` such that
`M.IsMonotoneInc i k ↔ M''.NeverWorse u w`.
(Setting `D := fun _ => 1` recovers the literal equation of `main.tex:356`.) -/
theorem thm_conditional_posDen_pmc {m n n' : ℕ} (M : ParametricMC m n) (M' : ParametricMC m n')
    (hMs : M.IsSimple) (hMwf : M.IsWellFormed) (hM's : M'.IsSimple) (hM'wf : M'.IsWellFormed)
    (i : Fin n) (k : Fin m) (N : ℕ) (hN : 0 < N) (β : ℚ) (D : (Fin m → ℝ) → ℝ)
    (hD : ∀ v ∈ ParametricMC.unitCube m, 0 < D v)
    (heq : ∀ v ∈ ParametricMC.unitCube m,
      D v * M.valuePartialDeriv i k v =
        (β : ℝ) + (N : ℝ) * M'.valueFunction ⟨0, by have := M'.hn; omega⟩ v) :
    ∃ (n'' : ℕ) (M'' : ParametricMC m n'') (u w : Fin n''),
      n'' ≤ max (n' + 1) (m + 2) ∧ M''.IsSimple ∧ M''.IsWellFormed ∧
      (M.IsMonotoneInc i k ↔ M''.NeverWorse u w) := by
  have hMdet : ∀ v ∈ ParametricMC.unitCube m, (M.evalReachMatrix v).det ≠ 0 :=
    fun v hv => hMwf.det_evalReachMatrix_ne_zero ((hMs v).mpr hv)
  have hM'det : ∀ v ∈ ParametricMC.unitCube m, (M'.evalReachMatrix v).det ≠ 0 :=
    fun v hv => hM'wf.det_evalReachMatrix_ne_zero ((hM's v).mpr hv)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNposQ : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hmon_iff : M.IsMonotoneInc i k ↔
      ∀ v ∈ ParametricMC.unitCube m,
        0 ≤ (β : ℝ) + (N : ℝ) * M'.valueFunction ⟨0, by have := M'.hn; omega⟩ v := by
    rw [M.isMonotoneInc_iff_partialDeriv_nonneg hMs hMdet i k]
    refine forall₂_congr fun v hv => ?_
    rw [← heq v hv]
    exact (mul_nonneg_iff_of_pos_left (hD v hv)).symm
  -- Case split on `β / N` matching `main.tex:361`.
  by_cases hge0 : (0 : ℚ) ≤ β
  · -- Case 1: `β / N ≥ 0` ⇒ always monotone (`sink ⊴ target`).
    refine ⟨m + 2, simpleTrivialPMC m, (simpleTrivialPMC m).sink, (simpleTrivialPMC m).target,
      le_max_right _ _, simpleTrivialPMC_isSimple m, simpleTrivialPMC_isWellFormed m, ?_⟩
    rw [hmon_iff]
    constructor
    · intro _ v hv
      have hdt := (simpleTrivialPMC_isWellFormed m).det_evalReachMatrix_ne_zero hv
      rw [(simpleTrivialPMC m).valueFunction_sink hdt,
        (simpleTrivialPMC m).valueFunction_target hdt]
      norm_num
    · intro _ v hv
      have h0 : 0 ≤ M'.valueFunction ⟨0, by have := M'.hn; omega⟩ v :=
        (M'.valueFunction_mem_Icc ((hM's v).mpr hv) (hM'det v hv) _).1
      have hβ : (0 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hge0
      nlinarith
  · push Not at hge0
    by_cases hlt1 : β + (N : ℚ) < 0
    · -- Case 2: `β / N < -1` ⇒ never monotone (`target ⊴ sink` fails at `(1/2, …, 1/2)`).
      refine ⟨m + 2, simpleTrivialPMC m, (simpleTrivialPMC m).target, (simpleTrivialPMC m).sink,
        le_max_right _ _, simpleTrivialPMC_isSimple m, simpleTrivialPMC_isWellFormed m, ?_⟩
      rw [hmon_iff]
      let v0 : Fin m → ℝ := fun _ => 1 / 2
      have hv0 : v0 ∈ ParametricMC.unitCube m := fun _ => ⟨by norm_num, by norm_num⟩
      constructor
      · intro hall
        have h1 := hall v0 hv0
        have hle1 : M'.valueFunction ⟨0, by have := M'.hn; omega⟩ v0 ≤ 1 :=
          (M'.valueFunction_mem_Icc ((hM's v0).mpr hv0) (hM'det v0 hv0) _).2
        have hβN : (β : ℝ) + (N : ℝ) < 0 := by exact_mod_cast hlt1
        nlinarith
      · intro hnwr
        have hgp0 : (simpleTrivialPMC m).IsGraphPreserving v0 :=
          (simpleTrivialPMC_isSimple m v0).mpr hv0
        have hdt := (simpleTrivialPMC_isWellFormed m).det_evalReachMatrix_ne_zero hgp0
        have hle := hnwr v0 hgp0
        rw [(simpleTrivialPMC m).valueFunction_target hdt,
          (simpleTrivialPMC m).valueFunction_sink hdt] at hle
        linarith
    · push Not at hlt1
      by_cases heq1 : β + (N : ℚ) = 0
      · -- Case 3: `β / N = -1` ⇒ `g'_0(v) ≥ 1` iff `M'.target ⊴ 0`.
        refine ⟨n', M', M'.target, ⟨0, by have := M'.hn; omega⟩,
          (Nat.le_succ n').trans (le_max_left _ _), hM's, hM'wf, ?_⟩
        rw [hmon_iff]
        have hβN : (β : ℝ) = -(N : ℝ) := by
          have : (β : ℝ) + (N : ℝ) = 0 := by exact_mod_cast heq1
          linarith
        constructor
        · intro hall v hv
          have hv' : v ∈ ParametricMC.unitCube m := (hM's v).mp hv
          rw [M'.valueFunction_target (hM'det v hv')]
          have h1 := hall v hv'
          rw [hβN] at h1
          nlinarith
        · intro hnwr v hv
          have h1 := hnwr v ((hM's v).mpr hv)
          rw [M'.valueFunction_target (hM'det v hv)] at h1
          rw [hβN]
          nlinarith
      · -- Case 4: `-1 < β / N < 0` ⇒ prepend state `0` with `q = -β / N ∈ (0, 1)`.
        have hgt1 : (0 : ℚ) < β + (N : ℚ) := lt_of_le_of_ne hlt1 (Ne.symm heq1)
        let q : ℚ := (-β) / (N : ℚ)
        have hq_pos : (0 : ℚ) < q := div_pos (neg_pos.mpr hge0) hNposQ
        have hq_lt1 : q < 1 := by dsimp only [q]; rw [div_lt_one hNposQ]; linarith
        let row : Fin n' → MvPolynomial (Fin m) ℚ := fun r =>
          if r = M'.target then C q else if r = M'.sink then C (1 - q) else 0
        obtain ⟨hM''s, hM''wf, hval0⟩ := prependConstTargetSink_props M' hM's hM'wf q hq_pos hq_lt1
        refine ⟨n' + 1, M'.prependRow row, 0, (⟨0, by have := M'.hn; omega⟩ : Fin n').succ,
          le_max_left _ _, hM''s, hM''wf, ?_⟩
        rw [hmon_iff]
        have hqR : (q : ℝ) = -(β : ℝ) / (N : ℝ) := by dsimp only [q]; push_cast; ring
        constructor
        · intro hall v hv
          have hv' : v ∈ ParametricMC.unitCube m := (hM''s v).mp hv
          rw [hval0 v hv', ParametricMC.prependRow_valueFunction_succ, hqR, div_le_iff₀ hNposR]
          linarith [hall v hv']
        · intro hnwr v hv
          have h1 := hnwr v ((hM''s v).mpr hv)
          rw [hval0 v hv, ParametricMC.prependRow_valueFunction_succ, hqR, div_le_iff₀ hNposR] at h1
          linarith

/-- **Theorem 4 (literal pMC form, `thm:conditional`, `main.tex:355–363`)**: Given simple
well-formed pMCs `M` and `M'` over `m` variables with `∂g_i / ∂x_k = β + N g'_0` on `(0, 1)^m`,
there is a simple well-formed pMC `M''` with `M.IsMonotoneInc i k ↔ M''.NeverWorse u w`. -/
theorem thm_conditional_pmc {m n n' : ℕ} (M : ParametricMC m n) (M' : ParametricMC m n')
    (hMs : M.IsSimple) (hMwf : M.IsWellFormed) (hM's : M'.IsSimple) (hM'wf : M'.IsWellFormed)
    (i : Fin n) (k : Fin m) (N : ℕ) (hN : 0 < N) (β : ℚ)
    (heq : ∀ v ∈ ParametricMC.unitCube m,
      M.valuePartialDeriv i k v =
        (β : ℝ) + (N : ℝ) * M'.valueFunction ⟨0, by have := M'.hn; omega⟩ v) :
    ∃ (n'' : ℕ) (M'' : ParametricMC m n'') (u w : Fin n''),
      n'' ≤ max (n' + 1) (m + 2) ∧ M''.IsSimple ∧ M''.IsWellFormed ∧
      (M.IsMonotoneInc i k ↔ M''.NeverWorse u w) :=
  thm_conditional_posDen_pmc M M' hMs hMwf hM's hM'wf i k N hN β (fun _ => 1)
    (fun _ _ => zero_lt_one) (fun v hv => by simpa using heq v hv)

/-- Fixed 2-state well-formed YES NWR instance (`sink = 0 ⊴ target = 1`). -/
@[expose] def trivialYesNWR : NWRInstance :=
  ((0, 2, [(0, 0, [(1, [])]), (1, 1, [(1, [])])]), 0, 1)

/-- Fixed 2-state well-formed NO NWR instance (`target = 1 ⊴ sink = 0`, which is false). -/
@[expose] def trivialNoNWR : NWRInstance :=
  ((0, 2, [(0, 0, [(1, [])]), (1, 1, [(1, [])])]), 1, 0)

/-- Fourth branch of `condMap`: prepends a state reaching target with probability `-β/N`. -/
@[expose] def condBranch4 (p : EncodedPMC × ℕ × ℚ) : NWRInstance :=
  let E' := p.1
  let q : ℚ := (-p.2.2) / (p.2.1 : ℚ)
  let shifted : List EncodedEdge := E'.2.2.map fun e => (e.1 + 1, e.2.1 + 1, e.2.2)
  ((E'.1, E'.2.1 + 1, (0, E'.2.1, [(q, [])]) :: (0, E'.2.1 - 1, [(1 + (-q), [])]) :: shifted), 0, 1)

/-- Polynomial-time map for Theorem 4 (`thm:conditional`, `main.tex:355–363`) taking ONLY the
partial-derivative pMC `(E', N, β)` (hence running in polynomial time strictly in the size of
`(M', N, β)`, independent of `|M|`). -/
@[expose] def condMap (p : EncodedPMC × ℕ × ℚ) : NWRInstance :=
  if decide ((0 : ℚ) ≤ p.2.2) then
    trivialYesNWR
  else if decide (p.2.2 + (p.2.1 : ℚ) < 0) then
    trivialNoNWR
  else if decide (p.2.2 + (p.2.1 : ℚ) = 0) then
    (p.1, p.1.2.1 - 1, 0)
  else
    condBranch4 p

/-- Encoding of the partial-derivative input `(E', N, β)`. -/
@[expose] def encCondAux : EncodedPMC × ℕ × ℚ ↪ List Bool :=
  encPair encEncodedPMC (encPair encNat encRat)

private theorem poly_mkConstPoly :
    ComputableInPolyTime (fun q : ℚ => ([(q, ([] : List ℕ))] : EncodedPoly))
      encRat encEncodedPoly := by
  have h1 : ComputableInPolyTime (fun q : ℚ => (q, ([] : List ℕ)))
      encRat (encPair encRat (encList encNat)) :=
    ComputableInPolyTime.id'.prod (ComputableInPolyTime.const ([] : List ℕ))
  exact ComputableInPolyTime.mapConst [()] (f := fun q _ => (q, ([] : List ℕ)))
    (encB := encPair encRat (encList encNat)) (fun _ _ => h1)

private theorem poly_condQ :
    ComputableInPolyTime (fun p : EncodedPMC × ℕ × ℚ => (-p.2.2) / (p.2.1 : ℚ))
      encCondAux encRat := by
  have h2 : ComputableInPolyTime (fun p : EncodedPMC × ℕ × ℚ => p.2)
      encCondAux (encPair encNat encRat) := .snd _ _
  exact ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_neg' ((ComputableInPolyTime.snd encNat encRat).comp h2))
    (ComputableInPolyTime.rat_natCast.comp ((ComputableInPolyTime.fst encNat encRat).comp h2))

private theorem poly_shiftEdgeSimple :
    ComputableInPolyTime (fun e : EncodedEdge => (e.1 + 1, e.2.1 + 1, e.2.2))
      encEncodedEdge encEncodedEdge :=
  (poly_add1.comp (ComputableInPolyTime.fst encNat _)).prod
    ((poly_add1.comp ((ComputableInPolyTime.fst encNat encEncodedPoly).comp
        (ComputableInPolyTime.snd encNat _))).prod
      ((ComputableInPolyTime.snd encNat encEncodedPoly).comp (ComputableInPolyTime.snd encNat _)))

private theorem poly_condBranch4_edges :
    ComputableInPolyTime (fun p : EncodedPMC × ℕ × ℚ => (condBranch4 p).1.2.2)
      encCondAux (encList encEncodedEdge) := by
  let P := EncodedPMC × ℕ × ℚ
  let eT (p : P) : EncodedEdge := ((0 : ℕ), p.1.2.1, [((-p.2.2) / (p.2.1 : ℚ), [])])
  let eS (p : P) : EncodedEdge := ((0 : ℕ), p.1.2.1 - 1, [(1 + -((-p.2.2) / (p.2.1 : ℚ)), [])])
  have hE : ComputableInPolyTime (fun p : P => p.1) encCondAux encEncodedPMC := .fst _ _
  have hn : ComputableInPolyTime (fun p : P => p.1.2.1) encCondAux encNat :=
    ((ComputableInPolyTime.fst encNat _).comp (ComputableInPolyTime.snd encNat _)).comp hE
  have hedges : ComputableInPolyTime (fun p : P => p.1.2.2) encCondAux (encList encEncodedEdge) :=
    ((ComputableInPolyTime.snd encNat _).comp (ComputableInPolyTime.snd encNat _)).comp hE
  have hnSub1 : ComputableInPolyTime (fun p : P => p.1.2.1 - 1) encCondAux encNat :=
    ComputableInPolyTime.binary_sub' hn (ComputableInPolyTime.const (1 : ℕ))
  have h1q : ComputableInPolyTime (fun p : P => (1 : ℚ) + -((-p.2.2) / (p.2.1 : ℚ)))
      encCondAux encRat :=
    ComputableInPolyTime.rat_add' (ComputableInPolyTime.const (1 : ℚ))
      (ComputableInPolyTime.rat_neg' poly_condQ)
  have hsh : ComputableInPolyTime
      (fun p : P => p.1.2.2.map fun e => (e.1 + 1, e.2.1 + 1, e.2.2))
      encCondAux (encList encEncodedEdge) := (polyMap poly_shiftEdgeSimple).comp hedges
  have heT : ComputableInPolyTime eT encCondAux encEncodedEdge :=
    (ComputableInPolyTime.const (0 : ℕ)).prod (hn.prod (poly_mkConstPoly.comp poly_condQ))
  have heS : ComputableInPolyTime eS encCondAux encEncodedEdge :=
    (ComputableInPolyTime.const (0 : ℕ)).prod (hnSub1.prod (poly_mkConstPoly.comp h1q))
  have h2e : ComputableInPolyTime (fun p : P => [eT p, eS p])
      encCondAux (encList encEncodedEdge) :=
    ComputableInPolyTime.mapConst [true, false] (f := fun p b => if b then eT p else eS p)
      (encB := encEncodedEdge)
      (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl <;> simpa)
  exact ((ComputableInPolyTime.listAppend encEncodedEdge).comp (h2e.prod hsh)).of_enc_eq
    fun _ => congrArg (encList encEncodedEdge) (by unfold condBranch4; rfl)

private theorem poly_condBranch4 : ComputableInPolyTime condBranch4 encCondAux encNWR := by
  let P := EncodedPMC × ℕ × ℚ
  have hE : ComputableInPolyTime (fun p : P => p.1) encCondAux encEncodedPMC := .fst _ _
  have hm : ComputableInPolyTime (fun p : P => p.1.1) encCondAux encNat :=
    (ComputableInPolyTime.fst encNat _).comp hE
  have hn : ComputableInPolyTime (fun p : P => p.1.2.1) encCondAux encNat :=
    ((ComputableInPolyTime.fst encNat _).comp (ComputableInPolyTime.snd encNat _)).comp hE
  have hpmc : ComputableInPolyTime (fun p : P => (p.1.1, p.1.2.1 + 1, (condBranch4 p).1.2.2))
      encCondAux encEncodedPMC := hm.prod ((poly_add1.comp hn).prod poly_condBranch4_edges)
  have hbody : ComputableInPolyTime
      (fun p : P => ((p.1.1, p.1.2.1 + 1, (condBranch4 p).1.2.2), (0 : ℕ), (1 : ℕ)))
      encCondAux encNWR :=
    hpmc.prod ((ComputableInPolyTime.const (0 : ℕ)).prod (ComputableInPolyTime.const (1 : ℕ)))
  exact hbody.of_enc_eq fun _ => congrArg encNWR (by unfold condBranch4; rfl)

/-- `condMap` is computable in polynomial time in the size of `(M', N, β)` alone
(`main.tex:356`). -/
theorem computableInPolyTime_condMap : ComputableInPolyTime condMap encCondAux encNWR := by
  let P := EncodedPMC × ℕ × ℚ
  have hE : ComputableInPolyTime (fun p : P => p.1) encCondAux encEncodedPMC := .fst _ _
  have hn : ComputableInPolyTime (fun p : P => p.1.2.1) encCondAux encNat :=
    ((ComputableInPolyTime.fst encNat _).comp (ComputableInPolyTime.snd encNat _)).comp hE
  have h2 := ComputableInPolyTime.snd encEncodedPMC (encPair encNat encRat)
  have hN : ComputableInPolyTime (fun p : P => p.2.1) encCondAux encNat :=
    (ComputableInPolyTime.fst encNat encRat).comp h2
  have hβ : ComputableInPolyTime (fun p : P => p.2.2) encCondAux encRat :=
    (ComputableInPolyTime.snd encNat encRat).comp h2
  have hβN : ComputableInPolyTime (fun p : P => p.2.2 + (p.2.1 : ℚ)) encCondAux encRat :=
    ComputableInPolyTime.rat_add' hβ (ComputableInPolyTime.rat_natCast.comp hN)
  have hg1 : ComputableInPolyTime (fun p : P => decide ((0 : ℚ) ≤ p.2.2)) encCondAux encBool :=
    ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (0 : ℚ)) hβ
  have hg2 : ComputableInPolyTime (fun p : P => decide (p.2.2 + (p.2.1 : ℚ) < 0))
      encCondAux encBool := ComputableInPolyTime.rat_lt' hβN (ComputableInPolyTime.const (0 : ℚ))
  have hg3 : ComputableInPolyTime (fun p : P => decide (p.2.2 + (p.2.1 : ℚ) = 0))
      encCondAux encBool := ComputableInPolyTime.rat_eq' hβN (ComputableInPolyTime.const (0 : ℚ))
  have hbranch3 : ComputableInPolyTime (fun p : P => (p.1, p.1.2.1 - 1, (0 : ℕ)))
      encCondAux encNWR :=
    hE.prod ((ComputableInPolyTime.binary_sub' hn (ComputableInPolyTime.const (1 : ℕ))).prod
      (ComputableInPolyTime.const (0 : ℕ)))
  exact hg1.ite (ComputableInPolyTime.const trivialYesNWR)
    (hg2.ite (ComputableInPolyTime.const trivialNoNWR) (hg3.ite hbranch3 poly_condBranch4))

private theorem decodePMC_condShift (E' : EncodedPMC) (hn' : 2 ≤ E'.2.1) (q : ℚ) :
    decodePMC (E'.1, E'.2.1 + 1,
      (0, E'.2.1, [(q, [])]) :: (0, E'.2.1 - 1, [(1 + (-q), [])]) ::
        E'.2.2.map fun e => (e.1 + 1, e.2.1 + 1, e.2.2)) (by dsimp only; omega) =
      (decodePMC E' hn').prependRow fun r =>
        if r = (decodePMC E' hn').target then C q
        else if r = (decodePMC E' hn').sink then C (1 - q) else 0 := by
  let shifted : List EncodedEdge := E'.2.2.map fun e => (e.1 + 1, e.2.1 + 1, e.2.2)
  change decodePMC (E'.1, E'.2.1 + 1,
      (0, E'.2.1, [(q, [])]) :: (0, E'.2.1 - 1, [(1 + (-q), [])]) :: shifted)
      (by dsimp only; omega) = _
  apply ParametricMC.ext
  funext r c
  dsimp only [decodePMC]
  have hsh_zero : ∀ k : ℕ, (shifted.filter fun e => decide (e.1 = 0 ∧ e.2.1 = k)) = [] :=
    fun k => by
    rw [List.filter_eq_nil_iff]
    intro e he; simp only [shifted, List.mem_map] at he; obtain ⟨e₀, _, rfl⟩ := he; simp
  have hsh_col0 : ∀ k : ℕ, (shifted.filter fun e => decide (e.1 = k ∧ e.2.1 = 0)) = [] :=
    fun k => by
    rw [List.filter_eq_nil_iff]
    intro e he; simp only [shifted, List.mem_map] at he; obtain ⟨e₀, _, rfl⟩ := he; simp
  have hsh_succ : ∀ a b : ℕ,
      ((shifted.filter fun e => decide (e.1 = a + 1 ∧ e.2.1 = b + 1)).map
        fun e => decodePoly E'.1 e.2.2).sum =
      ((E'.2.2.filter fun e => decide (e.1 = a ∧ e.2.1 = b)).map
        fun e => decodePoly E'.1 e.2.2).sum := fun a b => by
    dsimp only [shifted]
    induction E'.2.2 with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.filter_cons, Nat.add_right_cancel_iff]
      by_cases h : e.1 = a ∧ e.2.1 = b
      · simp only [h, and_self, decide_true, ite_true, List.map_cons, List.sum_cons, ih]
      · simp only [h, decide_false, Bool.false_eq_true, ite_false, ih]
  have h0 : (0 : Fin (E'.2.1 + 1)).val = 0 := rfl
  induction r using Fin.cases with
  | zero =>
    induction c using Fin.cases with
    | zero =>
      have hne1 : E'.2.1 ≠ 0 := by omega
      have hne2 : E'.2.1 - 1 ≠ 0 := by omega
      rw [h0, List.filter_cons, List.filter_cons, hsh_zero]
      simp [hne1, hne2, ParametricMC.prependRow_P_zero_zero]
    | succ c' =>
      have hsc : c'.succ.val = c'.val + 1 := rfl
      rw [ParametricMC.prependRow_P_zero_succ, h0, hsc,
        List.filter_cons, List.filter_cons, hsh_zero]
      have h1 : (E'.2.1 = c'.val + 1) ↔ c' = ⟨E'.2.1 - 1, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      have h2 : (E'.2.1 - 1 = c'.val + 1) ↔ c' = ⟨E'.2.1 - 2, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      have hpq : decodePoly E'.1 [(q, [])] = C q := by simp [decodePoly, decodeMonomial]
      have hp1q : decodePoly E'.1 [(1 + (-q), [])] = C (1 - q) := by
        simp [decodePoly, decodeMonomial, sub_eq_add_neg]
      simp only [ParametricMC.target_eq, ParametricMC.sink_eq, ← h1, ← h2]
      by_cases ht : E'.2.1 = c'.val + 1
      · simp [ht, hpq]
      · by_cases hs : E'.2.1 - 1 = c'.val + 1
        · simp [ht, hs, hp1q]
        · simp [ht, hs]
  | succ r' =>
    induction c using Fin.cases with
    | zero =>
      have hsr : r'.succ.val = r'.val + 1 := rfl
      rw [h0, hsr, List.filter_cons, List.filter_cons, hsh_col0]
      simp [ParametricMC.prependRow_P_succ_zero]
    | succ c' =>
      simp only [List.filter_cons, Fin.val_succ, (Nat.succ_ne_zero _).symm, false_and,
        decide_false, Bool.false_eq_true, ite_false, hsh_succ]
      rfl

private theorem trivialYesNWR_mem : trivialYesNWR ∈ NWRProblem := by
  refine ⟨le_rfl, by decide, by decide, fun v hv => ?_⟩
  let M0 := decodePMC (0, 2, [(0, 0, [(1, [])]), (1, 1, [(1, [])])]) le_rfl
  have hdt := (decodePMC_twoState_wf 0).det_evalReachMatrix_ne_zero hv
  change M0.valueFunction M0.sink v ≤ M0.valueFunction M0.target v
  rw [M0.valueFunction_sink hdt, M0.valueFunction_target hdt]; norm_num

private theorem trivialNoNWR_notMem : trivialNoNWR ∉ NWRProblem := by
  rintro ⟨_, _, _, hnwr⟩
  let M0 := decodePMC (0, 2, [(0, 0, [(1, [])]), (1, 1, [(1, [])])]) le_rfl
  let v0 : Fin 0 → ℝ := Fin.elim0
  have hgp : M0.IsGraphPreserving v0 := by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [M0, decodePMC, decodePoly, decodeMonomial] at hij ⊢
    · fin_cases i <;> simp [M0, Fin.sum_univ_two, decodePMC, decodePoly, decodeMonomial]
  have hdt := (decodePMC_twoState_wf 0).det_evalReachMatrix_ne_zero hgp
  have hle : M0.valueFunction M0.target v0 ≤ M0.valueFunction M0.sink v0 := hnwr v0 hgp
  rw [M0.valueFunction_target hdt, M0.valueFunction_sink hdt] at hle; linarith

/-- Correctness of `condMap` for any simple well-formed pMC `M` paired with a simple well-formed
partial-derivative pMC `(E', N, β)` (up to any strictly positive denominator `D` on `(0, 1)^m`). -/
theorem condMap_correct {m n : ℕ} (M : ParametricMC m n) (hMs : M.IsSimple)
    (hMwf : M.IsWellFormed) (i : Fin n) (k : Fin m) (E' : EncodedPMC) (hm' : E'.1 = m)
    (hn' : 2 ≤ E'.2.1) (N : ℕ) (hN : 0 < N) (β : ℚ) (D : (Fin m → ℝ) → ℝ)
    (hD : ∀ v ∈ ParametricMC.unitCube m, 0 < D v)
    (hM's : (decodePMC E' hn').IsSimple) (hM'wf : (decodePMC E' hn').IsWellFormed)
    (heq : ∀ v ∈ ParametricMC.unitCube m,
      D v * M.valuePartialDeriv i k v =
        (β : ℝ) + (N : ℝ) * (decodePMC E' hn').valueFunction ⟨0, by omega⟩ (v ∘ Fin.cast hm')) :
    M.IsMonotoneInc i k ↔ condMap (E', N, β) ∈ NWRProblem := by
  subst hm'
  let M' := decodePMC E' hn'
  have hMdet : ∀ v ∈ ParametricMC.unitCube E'.1, (M.evalReachMatrix v).det ≠ 0 :=
    fun v hv => hMwf.det_evalReachMatrix_ne_zero ((hMs v).mpr hv)
  have hM'det : ∀ v ∈ ParametricMC.unitCube E'.1, (M'.evalReachMatrix v).det ≠ 0 :=
    fun v hv => hM'wf.det_evalReachMatrix_ne_zero ((hM's v).mpr hv)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNposQ : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have hmon_iff : M.IsMonotoneInc i k ↔
      ∀ v ∈ ParametricMC.unitCube E'.1,
        0 ≤ (β : ℝ) + (N : ℝ) * M'.valueFunction ⟨0, by omega⟩ v := by
    rw [M.isMonotoneInc_iff_partialDeriv_nonneg hMs hMdet i k]
    refine forall₂_congr fun v hv => ?_
    have hv_eq : D v * M.valuePartialDeriv i k v =
        (β : ℝ) + (N : ℝ) * M'.valueFunction ⟨0, by omega⟩ v := heq v hv
    rw [← hv_eq]; exact (mul_nonneg_iff_of_pos_left (hD v hv)).symm
  rw [hmon_iff]; unfold condMap; dsimp only
  by_cases hge0 : (0 : ℚ) ≤ β
  · simp only [hge0, decide_true, ite_true]
    refine ⟨fun _ => trivialYesNWR_mem, fun _ v hv => ?_⟩
    have h0 := (M'.valueFunction_mem_Icc ((hM's v).mpr hv) (hM'det v hv) ⟨0, by omega⟩).1
    have hβ : (0 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hge0
    nlinarith
  · simp only [hge0, decide_false, Bool.false_eq_true, ite_false]; push Not at hge0
    by_cases hlt1 : β + (N : ℚ) < 0
    · simp only [hlt1, decide_true, ite_true]
      refine ⟨fun hall => ?_, fun h => absurd h trivialNoNWR_notMem⟩
      exfalso
      let v0 : Fin E'.1 → ℝ := fun _ => 1 / 2
      have hv0 : v0 ∈ ParametricMC.unitCube E'.1 := fun _ => ⟨by norm_num, by norm_num⟩
      have h1 := hall v0 hv0
      have hle1 := (M'.valueFunction_mem_Icc ((hM's v0).mpr hv0) (hM'det v0 hv0) ⟨0, by omega⟩).2
      have hβN : (β : ℝ) + (N : ℝ) < 0 := by exact_mod_cast hlt1
      nlinarith
    · simp only [hlt1, decide_false, Bool.false_eq_true, ite_false]; push Not at hlt1
      by_cases heq1 : β + (N : ℚ) = 0
      · simp only [heq1, decide_true, ite_true]
        have hβN : (β : ℝ) = -(N : ℝ) := by
          have : (β : ℝ) + (N : ℝ) = 0 := by exact_mod_cast heq1
          linarith
        have ht : (⟨E'.2.1 - 1, by omega⟩ : Fin E'.2.1) = M'.target := rfl
        constructor
        · intro hall; dsimp only [NWRProblem, Set.mem_ofPred_eq]
          refine ⟨hn', by omega, by omega, fun v hv => ?_⟩
          have hv' := (hM's v).mp hv
          rw [ht, M'.valueFunction_target (hM'det v hv')]; have h1 := hall v hv'
          rw [hβN] at h1; nlinarith
        · rintro ⟨_, _, _, hnwr⟩ v hv
          have h1 := hnwr v ((hM's v).mpr hv)
          rw [ht, M'.valueFunction_target (hM'det v hv)] at h1; rw [hβN]; nlinarith
      · simp only [heq1, decide_false, Bool.false_eq_true, ite_false]; dsimp only [condBranch4]
        let q : ℚ := (-β) / (N : ℚ)
        have hgt1 : (0 : ℚ) < β + (N : ℚ) := lt_of_le_of_ne hlt1 (Ne.symm heq1)
        have hq_pos : (0 : ℚ) < q := div_pos (neg_pos.mpr hge0) hNposQ
        have hq_lt1 : q < 1 := by dsimp only [q]; rw [div_lt_one hNposQ]; linarith
        obtain ⟨hM''s, -, hval0⟩ := prependConstTargetSink_props M' hM's hM'wf q hq_pos hq_lt1
        have hdec := decodePMC_condShift E' hn' q
        have hqR : (q : ℝ) = -(β : ℝ) / (N : ℝ) := by dsimp only [q]; push_cast; ring
        have h0eq : (⟨0, by omega⟩ : Fin (E'.2.1 + 1)) = 0 := rfl
        have h1eq : (⟨1, by omega⟩ : Fin (E'.2.1 + 1)) = (⟨0, by omega⟩ : Fin E'.2.1).succ := rfl
        constructor
        · intro hall; dsimp only [NWRProblem, Set.mem_ofPred_eq]
          refine ⟨by omega, by omega, by omega, ?_⟩
          rw [hdec]; intro v hv; have hv' := (hM''s v).mp hv
          rw [h0eq, h1eq, hval0 v hv', ParametricMC.prependRow_valueFunction_succ, hqR,
            div_le_iff₀ hNposR]
          linarith [hall v hv']
        · rintro ⟨_, _, _, hnwr⟩ v hv
          rw [hdec] at hnwr; have h1 := hnwr v ((hM''s v).mpr hv)
          rw [h0eq, h1eq, hval0 v hv, ParametricMC.prependRow_valueFunction_succ, hqR,
            div_le_iff₀ hNposR] at h1; linarith

/-- Paired input for Theorem 4 (`thm:conditional`): a simple well-formed monotonicity instance
`(monInst)` paired with a simple well-formed partial-derivative pMC `(derivInst = (E', N, β))`
satisfying `∂g_i / ∂x_k = β + N g'_0` on `(0, 1)^m`. -/
@[ext] structure CondMonInput where
  /-- Encoded monotonicity instance `(E, i, k)`. -/
  monInst : MonInstance
  /-- Encoded partial-derivative witness `(E', N, β)`. -/
  derivInst : EncodedPMC × ℕ × ℚ
  /-- `M` and `M'` are simple well-formed pMCs satisfying `∂g_i/∂x_k = β + N g'_0` on `(0, 1)^m`. -/
  valid : ∃ (hn : 2 ≤ monInst.1.2.1) (hi : monInst.2.1 < monInst.1.2.1)
      (hk : monInst.2.2 < monInst.1.1) (hm' : derivInst.1.1 = monInst.1.1)
      (hn' : 2 ≤ derivInst.1.2.1),
      0 < derivInst.2.1 ∧
      (decodePMC monInst.1 hn).IsSimple ∧ (decodePMC monInst.1 hn).IsWellFormed ∧
      (decodePMC derivInst.1 hn').IsSimple ∧ (decodePMC derivInst.1 hn').IsWellFormed ∧
      ∀ v ∈ ParametricMC.unitCube monInst.1.1,
        (decodePMC monInst.1 hn).valuePartialDeriv ⟨monInst.2.1, hi⟩ ⟨monInst.2.2, hk⟩ v =
          (derivInst.2.2 : ℝ) + (derivInst.2.1 : ℝ) *
            (decodePMC derivInst.1 hn').valueFunction ⟨0, by omega⟩ (v ∘ Fin.cast hm')

/-- Encoding of `CondMonInput` via `encPair encMon encCondAux`. -/
@[expose] def encCondMonInput : CondMonInput ↪ List Bool :=
  ⟨fun x => encPair encMon encCondAux (x.monInst, x.derivInst), fun a b h => by
    have hp := (encPair encMon encCondAux).injective h
    exact CondMonInput.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

/-- Monotonicity decision problem on `CondMonInput`. -/
@[expose] def CondMonProblem : Set CondMonInput :=
  {x | x.monInst ∈ MonotonicityProblem}

/-- **Theorem 4 (`thm:conditional`, `main.tex:355–363`)**: Polynomial-time many-one reduction
(`Cslib.Complexity.PolyTimeReducible`) from monotonicity on simple well-formed pMCs paired with a
partial-derivative pMC to the NWR problem, running in polynomial time in `(M', N, β)` alone. -/
theorem thm_conditional :
    PolyTimeReducible encCondMonInput encNWR CondMonProblem NWRProblem := by
  let f : CondMonInput → NWRInstance := fun x => condMap x.derivInst
  have hf_poly : ComputableInPolyTime f encCondMonInput encNWR := by
    have hval : ComputableInPolyTime (fun x : CondMonInput => (x.monInst, x.derivInst))
        encCondMonInput (encPair encMon encCondAux) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact computableInPolyTime_condMap.comp hval.snd'
  refine ⟨f, hf_poly, fun ⟨⟨E, i, k⟩, ⟨E', N, β⟩, hn, hi, hk, hm', hn', hN, hMs, hMwf, hM's,
      hM'wf, heq⟩ => ?_⟩
  change (E, i, k) ∈ MonotonicityProblem ↔ condMap (E', N, β) ∈ NWRProblem
  have hmem : (E, i, k) ∈ MonotonicityProblem ↔
      (decodePMC E hn).IsMonotoneInc ⟨i, hi⟩ ⟨k, hk⟩ :=
    ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨hn, hi, hk, h⟩⟩
  rw [hmem]
  exact condMap_correct (decodePMC E hn) hMs hMwf ⟨i, hi⟩ ⟨k, hk⟩ E' hm' hn' N hN β (fun _ => 1)
    (fun _ _ => zero_lt_one) hM's hM'wf (fun v hv => by simpa using heq v hv)

end Papers.arxiv_2504_17020
