module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2502_00680.DescriptiveComplexityESOToQPS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BSS Simulation Clauses in `ESO^0` for Theorem 3

This module constructs the simulation signature `simSig`, structure `simStruct`, and first-order
clauses (`phiIdx`, `phiInit`, `phiStep`, `phiAcc`, `simMatrix`) encoding the accepting computation
table of a polynomial-time oracle-free rational BSS machine over discrete `ℝ`-structures, used in
the reverse direction of Theorem 3 (`satz:dkt-fuer-exr`) of Meer and Wurm (`arXiv:2502.00680`).

## Main definitions

* `Papers.arxiv_2502_00680.simSig` and `simStruct`: simulation signature and structure extending
  `discreteSig` by index, state, head, witness, tape, and register functions.
* `Papers.arxiv_2502_00680.simMatrix` and `wrapSimESO0`: `ESO^0` simulation formula for an
  oracle-free `RationalBSSMachine`.

## Main results

* `Papers.arxiv_2502_00680.eval_phiIdx_iff`: characterization of the index-ranking clause.
* `Papers.arxiv_2502_00680.exists_exp_bound`: polynomial-exponent tuple-size bound.
-/

public section

namespace Papers.arxiv_2502_00680

/-! ### Lifting `FO^0` terms and formulas across real-function extensions -/

/-- Internal simulation component `liftIdxAdd` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def liftIdxAdd {σ : RSignature} {d : ℕ} (k : ℕ) :
    FO0IdxTerm σ d → FO0IdxTerm (σ.addRealFun k) d
  | .var v => .var v
  | .app f args => .app f fun i => liftIdxAdd k (args i)

/-- Internal simulation component `liftNumAdd` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def liftNumAdd {σ : RSignature} {d : ℕ} (k : ℕ) :
    FO0NumTerm σ d → FO0NumTerm (σ.addRealFun k) d
  | .rat q => .rat q
  | .app g args => .app g.castSucc fun i =>
      liftIdxAdd k (args (Fin.cast (Fin.snoc_castSucc (α := fun _ => ℕ) k σ.realFunArity g) i))
  | .add a b => .add (liftNumAdd k a) (liftNumAdd k b)
  | .sub a b => .sub (liftNumAdd k a) (liftNumAdd k b)
  | .mul a b => .mul (liftNumAdd k a) (liftNumAdd k b)
  | .sg a => .sg (liftNumAdd k a)

/-- Internal simulation component `liftFormulaAdd` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def liftFormulaAdd {σ : RSignature} (k : ℕ) :
    {d : ℕ} → FO0Formula σ d → FO0Formula (σ.addRealFun k) d
  | _, .idxEq a b => .idxEq (liftIdxAdd k a) (liftIdxAdd k b)
  | _, .numEq a b => .numEq (liftNumAdd k a) (liftNumAdd k b)
  | _, .numLt a b => .numLt (liftNumAdd k a) (liftNumAdd k b)
  | _, .numLe a b => .numLe (liftNumAdd k a) (liftNumAdd k b)
  | _, .rel r args => .rel r fun i => liftIdxAdd k (args i)
  | _, .not φ => .not (liftFormulaAdd k φ)
  | _, .and φ ψ => .and (liftFormulaAdd k φ) (liftFormulaAdd k ψ)
  | _, .or φ ψ => .or (liftFormulaAdd k φ) (liftFormulaAdd k ψ)
  | _, .existsVar φ => .existsVar (liftFormulaAdd k φ)
  | _, .forallVar φ => .forallVar (liftFormulaAdd k φ)

/-- Internal simulation component `eval_liftIdxAdd` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_liftIdxAdd {σ : RSignature} {d : ℕ} (D : RStructure σ) (k : ℕ)
    (Y : (Fin k → Fin D.size) → ℝ) (ρ : Fin d → Fin D.size) (t : FO0IdxTerm σ d) :
    (liftIdxAdd k t).eval (D.extendRealFun k Y) ρ = t.eval D ρ := by
  induction t with
  | var _ => rfl
  | app f args ih =>
    refine (FO0IdxTerm.eval_app (D.extendRealFun k Y) ρ f _).trans ?_
    refine (congrArg (D.idxFunInterp f) (funext ih)).trans ?_
    exact (FO0IdxTerm.eval_app D ρ f args).symm

/-- Internal simulation component `eval_liftNumAdd` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_liftNumAdd {σ : RSignature} {d : ℕ} (D : RStructure σ) (k : ℕ)
    (Y : (Fin k → Fin D.size) → ℝ) (ρ : Fin d → Fin D.size) (t : FO0NumTerm σ d) :
    (liftNumAdd k t).eval (D.extendRealFun k Y) ρ = t.eval D ρ := by
  induction t with
  | rat _ => rfl
  | app g args =>
    simp only [liftNumAdd, FO0NumTerm.eval_app]
    refine (RStructure.extendRealFun_castSucc D k Y g _).trans ?_
    congr 1; funext i
    simp only [Function.comp_def, eval_liftIdxAdd]
    congr 1
  | add _ _ ih₁ ih₂ =>
    exact (FO0NumTerm.eval_add (D.extendRealFun k Y) ρ _ _).trans
      (by rw [ih₁, ih₂, FO0NumTerm.eval_add])
  | sub _ _ ih₁ ih₂ =>
    exact (FO0NumTerm.eval_sub (D.extendRealFun k Y) ρ _ _).trans
      (by rw [ih₁, ih₂, FO0NumTerm.eval_sub])
  | mul _ _ ih₁ ih₂ =>
    exact (FO0NumTerm.eval_mul (D.extendRealFun k Y) ρ _ _).trans
      (by rw [ih₁, ih₂, FO0NumTerm.eval_mul])
  | sg _ ih =>
    exact (FO0NumTerm.eval_sg (D.extendRealFun k Y) ρ _).trans (by rw [ih, FO0NumTerm.eval_sg])

/-- Internal simulation component `eval_liftFormulaAdd` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_liftFormulaAdd {σ : RSignature} {d : ℕ} (D : RStructure σ) (k : ℕ)
    (Y : (Fin k → Fin D.size) → ℝ) (ρ : Fin d → Fin D.size) (φ : FO0Formula σ d) :
    (liftFormulaAdd k φ).eval (D.extendRealFun k Y) ρ ↔ φ.eval D ρ := by
  induction φ with
  | idxEq a b =>
    exact (FO0Formula.eval_idxEq (D.extendRealFun k Y) ρ _ _).trans
      (by rw [eval_liftIdxAdd, eval_liftIdxAdd, FO0Formula.eval_idxEq]; rfl)
  | numEq a b =>
    exact (FO0Formula.eval_numEq (D.extendRealFun k Y) ρ _ _).trans
      (by rw [eval_liftNumAdd, eval_liftNumAdd, FO0Formula.eval_numEq])
  | numLt a b =>
    exact (FO0Formula.eval_numLt (D.extendRealFun k Y) ρ _ _).trans
      (by rw [eval_liftNumAdd, eval_liftNumAdd, FO0Formula.eval_numLt])
  | numLe a b =>
    exact (FO0Formula.eval_numLe (D.extendRealFun k Y) ρ _ _).trans
      (by rw [eval_liftNumAdd, eval_liftNumAdd, FO0Formula.eval_numLe])
  | rel r args =>
    simp only [liftFormulaAdd, FO0Formula.eval_rel]
    have hfun : (fun i => (liftIdxAdd k (args i)).eval (D.extendRealFun k Y) ρ) =
        (fun i => (args i).eval D ρ) := funext fun i => eval_liftIdxAdd D k Y ρ (args i)
    exact iff_of_eq (congrArg (D.relInterp r) hfun)
  | not _ ih =>
    exact (FO0Formula.eval_not (D.extendRealFun k Y) ρ _).trans (by rw [ih, FO0Formula.eval_not])
  | and _ _ ih₁ ih₂ =>
    exact (FO0Formula.eval_and (D.extendRealFun k Y) ρ _ _).trans
      (by rw [ih₁, ih₂, FO0Formula.eval_and])
  | or _ _ ih₁ ih₂ =>
    exact (FO0Formula.eval_or (D.extendRealFun k Y) ρ _ _).trans
      (by rw [ih₁, ih₂, FO0Formula.eval_or])
  | existsVar _ ih =>
    simp only [liftFormulaAdd, FO0Formula.eval_existsVar]
    exact exists_congr fun a => ih (Fin.snoc ρ a)
  | forallVar _ ih =>
    simp only [liftFormulaAdd, FO0Formula.eval_forallVar]
    exact forall_congr' fun a => ih (Fin.snoc ρ a)

/-- Apply the newly added `k`-ary real function symbol at `Fin.last σ.numRealFuns`. -/
@[expose] def appLastRealFun {σ : RSignature} {d : ℕ} (k : ℕ)
    (args : Fin k → FO0IdxTerm (σ.addRealFun k) d) : FO0NumTerm (σ.addRealFun k) d :=
  .app (Fin.last σ.numRealFuns) fun i =>
    args (Fin.cast (Fin.snoc_last (α := fun _ => ℕ) k σ.realFunArity) i)

private theorem eval_appLastRealFun {σ : RSignature} {d : ℕ} (D : RStructure σ) (k : ℕ)
    (Y : (Fin k → Fin D.size) → ℝ) (ρ : Fin d → Fin D.size)
    (args : Fin k → FO0IdxTerm (σ.addRealFun k) d) :
    (appLastRealFun k args).eval (D.extendRealFun k Y) ρ =
      Y (fun i => (args i).eval (D.extendRealFun k Y) ρ) := by
  simp only [appLastRealFun]
  refine (RStructure.extendRealFun_last D k Y _).trans ?_
  congr 1

/-! ### Iterated extension by `R` register functions of arity `m` -/

/-- Append `R` real-valued register functions of arity `m` to signature `σ`. -/
@[expose] def addRegs (m : ℕ) (σ : RSignature) : ℕ → RSignature
  | 0 => σ
  | R + 1 => addRegs m (σ.addRealFun m) R

/-- Extend an `RStructure` with `R` register functions of arity `m`. -/
@[expose] def extendRegs {σ : RSignature} {m : ℕ} (D : RStructure σ) :
    {R : ℕ} → (Fin R → (Fin m → Fin D.size) → ℝ) → RStructure (addRegs m σ R)
  | 0, _ => D
  | _ + 1, regs => extendRegs (D.extendRealFun m (regs 0)) (fun r => regs r.succ)

private theorem extendRegs_size {m : ℕ} :
    ∀ {σ : RSignature} {R : ℕ} (D : RStructure σ) (regs : Fin R → (Fin m → Fin D.size) → ℝ),
      (extendRegs D regs).size = D.size
  | _, 0, _, _ => rfl
  | _, _ + 1, D, regs => extendRegs_size (D.extendRealFun m (regs 0)) (fun r => regs r.succ)

private theorem addRegs_numRels (m : ℕ) :
    ∀ (σ : RSignature) (R : ℕ), (addRegs m σ R).numRels = σ.numRels
  | _, 0 => rfl
  | σ, R + 1 => addRegs_numRels m (σ.addRealFun m) R

private theorem addRegs_relArity (m : ℕ) :
    ∀ (σ : RSignature) (R : ℕ) (r : Fin (addRegs m σ R).numRels),
      (addRegs m σ R).relArity r = σ.relArity (Fin.cast (addRegs_numRels m σ R) r)
  | _, 0, _ => rfl
  | σ, R + 1, r => addRegs_relArity m (σ.addRealFun m) R r

private theorem extendRegs_relInterp {m : ℕ} :
    ∀ {σ : RSignature} {R : ℕ} (D : RStructure σ) (regs : Fin R → (Fin m → Fin D.size) → ℝ)
      (r : Fin (addRegs m σ R).numRels)
      (args : Fin ((addRegs m σ R).relArity r) → Fin (extendRegs D regs).size),
      (extendRegs D regs).relInterp r args ↔
        D.relInterp (Fin.cast (addRegs_numRels m σ R) r)
          (fun i => Fin.cast (extendRegs_size D regs)
            (args (Fin.cast (addRegs_relArity m σ R r).symm i)))
  | _, 0, _, _, _, _ => Iff.rfl
  | _, _ + 1, D, regs, r, args =>
    extendRegs_relInterp (D.extendRealFun m (regs 0)) (fun r' => regs r'.succ) r args

/-- Lift a numeric term across `R` added register functions of arity `m`. -/
@[expose] def liftNumRegs (m : ℕ) {σ : RSignature} {d : ℕ} :
    (R : ℕ) → FO0NumTerm σ d → FO0NumTerm (addRegs m σ R) d
  | 0, t => t
  | R + 1, t => liftNumRegs m R (liftNumAdd m t)

/-- Lift an `FO^0` formula across `R` added register functions of arity `m`. -/
@[expose] def liftFormulaRegs (m : ℕ) {σ : RSignature} {d : ℕ} :
    (R : ℕ) → FO0Formula σ d → FO0Formula (addRegs m σ R) d
  | 0, φ => φ
  | R + 1, φ => liftFormulaRegs m R (liftFormulaAdd m φ)

private theorem eval_liftNumRegs {m d : ℕ} :
    ∀ {σ : RSignature} {R : ℕ} (D : RStructure σ) (regs : Fin R → (Fin m → Fin D.size) → ℝ)
      (ρ : Fin d → Fin D.size) (t : FO0NumTerm σ d),
      (liftNumRegs m R t).eval (extendRegs D regs)
        (fun i => Fin.cast (extendRegs_size D regs).symm (ρ i)) = t.eval D ρ
  | _, 0, _, _, _, _ => rfl
  | _, _ + 1, D, regs, ρ, t =>
    (eval_liftNumRegs (D.extendRealFun m (regs 0)) (fun r => regs r.succ) ρ
      (liftNumAdd m t)).trans (eval_liftNumAdd D m (regs 0) ρ t)

private theorem eval_liftFormulaRegs {m d : ℕ} :
    ∀ {σ : RSignature} {R : ℕ} (D : RStructure σ) (regs : Fin R → (Fin m → Fin D.size) → ℝ)
      (ρ : Fin d → Fin D.size) (φ : FO0Formula σ d),
      (liftFormulaRegs m R φ).eval (extendRegs D regs)
        (fun i => Fin.cast (extendRegs_size D regs).symm (ρ i)) ↔ φ.eval D ρ
  | _, 0, _, _, _, _ => Iff.rfl
  | _, _ + 1, D, regs, ρ, φ =>
    (eval_liftFormulaRegs (D.extendRealFun m (regs 0)) (fun r => regs r.succ) ρ
      (liftFormulaAdd m φ)).trans (eval_liftFormulaAdd D m (regs 0) ρ φ)

/-- Term accessing the `r`-th register function (`r : Fin R`) applied to `m` variable indices. -/
@[expose] def appRegVar {σ : RSignature} {m d : ℕ} :
    {R : ℕ} → (r : Fin R) → (Fin m → Fin d) → FO0NumTerm (addRegs m σ R) d
  | R + 1, r, vs =>
    Fin.cases
      (liftNumRegs m R (appLastRealFun m fun i => .var (vs i)))
      (fun r0 => appRegVar (σ := σ.addRealFun m) r0 vs)
      r

private theorem eval_appRegVar {m d : ℕ} :
    ∀ {σ : RSignature} {R : ℕ} (D : RStructure σ) (regs : Fin R → (Fin m → Fin D.size) → ℝ)
      (r : Fin R) (vs : Fin m → Fin d) (ρ : Fin d → Fin D.size),
      (appRegVar r vs).eval (extendRegs D regs)
        (fun i => Fin.cast (extendRegs_size D regs).symm (ρ i)) =
        regs r (fun i => ρ (vs i))
  | _, _ + 1, D, regs, r, vs, ρ => by
    refine Fin.cases ?_ (fun r0 => ?_) r
    · exact (eval_liftNumRegs (D.extendRealFun m (regs 0)) (fun r' => regs r'.succ) ρ
        (appLastRealFun m fun i => .var (vs i))).trans
        (eval_appLastRealFun D m (regs 0) ρ fun i => .var (vs i))
    · exact eval_appRegVar (D.extendRealFun m (regs 0)) (fun r' => regs r'.succ) r0 vs ρ

/-- Existentially quantify `R` register functions of arity `m` around a closed `FO^0` formula. -/
@[expose] def wrapExistsRegs (m : ℕ) {σ : RSignature} :
    (R : ℕ) → FO0Formula (addRegs m σ R) 0 → ESO0Formula σ
  | 0, φ => .fo φ
  | R + 1, φ => .existsFun m (wrapExistsRegs m R φ)

private theorem eval_wrapExistsRegs {m : ℕ} :
    ∀ {σ : RSignature} (R : ℕ) (D : RStructure σ) (φ : FO0Formula (addRegs m σ R) 0),
      (wrapExistsRegs m R φ).eval D ↔
        ∃ regs : Fin R → (Fin m → Fin D.size) → ℝ, φ.eval (extendRegs D regs) Fin.elim0
  | _, 0, D, φ => by
    simp only [wrapExistsRegs, extendRegs]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | _, R + 1, D, φ => by
    simp only [wrapExistsRegs, ESO0Formula.eval_existsFun]
    constructor
    · rintro ⟨Y, hY⟩
      obtain ⟨regs', h'⟩ := (eval_wrapExistsRegs R (D.extendRealFun m Y) φ).mp hY
      exact ⟨Fin.cons Y regs', h'⟩
    · rintro ⟨regs, h⟩
      refine ⟨regs 0, (eval_wrapExistsRegs R (D.extendRealFun m (regs 0)) φ).mpr
        ⟨fun r => regs r.succ, h⟩⟩

/-! ### Simulation signature with 5 base real functions + `R` register functions -/

/-- Stage-1 simulation signature extending `discreteSig` with `Idx`. -/
abbrev sig1 (m : ℕ) : RSignature := discreteSig.addRealFun m
/-- Stage-2 simulation signature adding `PC`. -/
abbrev sig2 (m : ℕ) : RSignature := (sig1 m).addRealFun m
/-- Stage-3 simulation signature adding `Head`. -/
abbrev sig3 (m : ℕ) : RSignature := (sig2 m).addRealFun m
/-- Stage-4 simulation signature adding `Wit`. -/
abbrev sig4 (m : ℕ) : RSignature := (sig3 m).addRealFun m
/-- Stage-5 simulation signature adding `Tape`. -/
abbrev sig5 (m : ℕ) : RSignature := (sig4 m).addRealFun (2 * m)
/-- Internal simulation component `simSig` for Theorem 3 (`∃ℝ = ESO^0`). -/
abbrev simSig (m R : ℕ) : RSignature := addRegs m (sig5 m) R

/-- Stage-5 simulation structure adding `Idx`, `PC`, `Head`, `Wit`, and `Tape`. -/
abbrev simStruct5 (w : List Bool) {m : ℕ}
    (Idx PC Head Wit : (Fin m → Fin w.length) → ℝ)
    (Tape : (Fin (2 * m) → Fin w.length) → ℝ) : RStructure (sig5 m) :=
  (((((DiscreteRStructure w).extendRealFun m Idx).extendRealFun m PC
    ).extendRealFun m Head).extendRealFun m Wit).extendRealFun (2 * m) Tape

/-- Internal simulation component `simStruct` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def simStruct (w : List Bool) {m R : ℕ}
    (Idx PC Head Wit : (Fin m → Fin w.length) → ℝ)
    (Tape : (Fin (2 * m) → Fin w.length) → ℝ)
    (Regs : Fin R → (Fin m → Fin w.length) → ℝ) : RStructure (simSig m R) :=
  extendRegs (simStruct5 w Idx PC Head Wit Tape) Regs

/-- Internal simulation component `simStruct_size` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem simStruct_size (w : List Bool) {m R : ℕ}
    (Idx PC Head Wit : (Fin m → Fin w.length) → ℝ)
    (Tape : (Fin (2 * m) → Fin w.length) → ℝ)
    (Regs : Fin R → (Fin m → Fin w.length) → ℝ) :
    (simStruct w Idx PC Head Wit Tape Regs).size = w.length :=
  extendRegs_size (simStruct5 w Idx PC Head Wit Tape) Regs

/-- Internal simulation component `simSig_numRels` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem simSig_numRels (m R : ℕ) : (simSig m R).numRels = 2 :=
  addRegs_numRels m (sig5 m) R

/-- Internal simulation component `simSig_relArity` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem simSig_relArity (m R : ℕ) (r : Fin (simSig m R).numRels) :
    (simSig m R).relArity r = if r.val = 0 then 1 else 2 := by
  rw [addRegs_relArity]
  have hr : r.val = (Fin.cast (addRegs_numRels m (sig5 m) R) r).val := rfl
  rw [hr]
  generalize Fin.cast (addRegs_numRels m (sig5 m) R) r = r'
  fin_cases r' <;> rfl

/-- Internal simulation component `hasStdOrder_simStruct` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem hasStdOrder_simStruct (w : List Bool) {m R : ℕ}
    (Idx PC Head Wit : (Fin m → Fin w.length) → ℝ)
    (Tape : (Fin (2 * m) → Fin w.length) → ℝ)
    (Regs : Fin R → (Fin m → Fin w.length) → ℝ) :
    HasStdOrder (σ := simSig m R) ⟨1, by rw [simSig_numRels]; decide⟩
      (by rw [simSig_relArity]; rfl) (simStruct w Idx PC Head Wit Tape Regs) :=
  fun _ _ => extendRegs_relInterp (simStruct5 w Idx PC Head Wit Tape) Regs
    ⟨1, by rw [simSig_numRels]; decide⟩ _

/-- Internal simulation component `simStruct_rel0` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem simStruct_rel0 (w : List Bool) {m R : ℕ}
    (Idx PC Head Wit : (Fin m → Fin w.length) → ℝ)
    (Tape : (Fin (2 * m) → Fin w.length) → ℝ)
    (Regs : Fin R → (Fin m → Fin w.length) → ℝ)
    (args : Fin ((simSig m R).relArity ⟨0, by rw [simSig_numRels]; decide⟩) →
      Fin (simStruct w Idx PC Head Wit Tape Regs).size) :
    (simStruct w Idx PC Head Wit Tape Regs).relInterp ⟨0, by rw [simSig_numRels]; decide⟩ args ↔
      w[(args ⟨0, by rw [simSig_relArity]; simp⟩).val]'(lt_of_lt_of_eq
        (args ⟨0, by rw [simSig_relArity]; simp⟩).isLt
        (simStruct_size w Idx PC Head Wit Tape Regs)) = true :=
  extendRegs_relInterp (simStruct5 w Idx PC Head Wit Tape) Regs
    ⟨0, by rw [simSig_numRels]; decide⟩ args

/-- Internal simulation component `liftFromDiscrete` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def liftFromDiscrete (m R : ℕ) {d : ℕ} (φ : FO0Formula discreteSig d) :
    FO0Formula (simSig m R) d :=
  liftFormulaRegs m R (liftFormulaAdd (2 * m) (liftFormulaAdd m (liftFormulaAdd m
    (liftFormulaAdd m (liftFormulaAdd m φ)))))

/-- Internal simulation component `eval_liftFromDiscrete` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_liftFromDiscrete (w : List Bool) {m R d : ℕ}
    (Idx PC Head Wit : (Fin m → Fin w.length) → ℝ)
    (Tape : (Fin (2 * m) → Fin w.length) → ℝ)
    (Regs : Fin R → (Fin m → Fin w.length) → ℝ)
    (ρ : Fin d → Fin w.length) (φ : FO0Formula discreteSig d) :
    (liftFromDiscrete m R φ).eval (simStruct w Idx PC Head Wit Tape Regs)
        (fun i => Fin.cast (simStruct_size w Idx PC Head Wit Tape Regs).symm (ρ i)) ↔
      φ.eval (DiscreteRStructure w) ρ := by
  let D1 := (DiscreteRStructure w).extendRealFun m Idx
  let D2 := D1.extendRealFun m PC
  let D3 := D2.extendRealFun m Head
  let D4 := D3.extendRealFun m Wit
  exact (eval_liftFormulaRegs (D4.extendRealFun (2 * m) Tape) Regs ρ _).trans
    ((eval_liftFormulaAdd D4 (2 * m) Tape ρ _).trans
      ((eval_liftFormulaAdd D3 m Wit ρ _).trans
        ((eval_liftFormulaAdd D2 m Head ρ _).trans
          ((eval_liftFormulaAdd D1 m PC ρ _).trans
            (eval_liftFormulaAdd (DiscreteRStructure w) m Idx ρ φ)))))

/-- Wrap a closed `FO^0` formula over `simSig m R` in all `5 + R` existential function
quantifiers. -/
@[expose] def wrapSimESO0 (m R : ℕ) (φ : FO0Formula (simSig m R) 0) : ESO0Formula discreteSig :=
  .existsFun m (.existsFun m (.existsFun m (.existsFun m (.existsFun (2 * m)
    (wrapExistsRegs m R φ)))))

/-- Internal simulation component `eval_wrapSimESO0` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_wrapSimESO0 (w : List Bool) {m R : ℕ} (φ : FO0Formula (simSig m R) 0) :
    (wrapSimESO0 m R φ).eval (DiscreteRStructure w) ↔
      ∃ (Idx PC Head Wit : (Fin m → Fin w.length) → ℝ)
        (Tape : (Fin (2 * m) → Fin w.length) → ℝ)
        (Regs : Fin R → (Fin m → Fin w.length) → ℝ),
        φ.eval (simStruct w Idx PC Head Wit Tape Regs) Fin.elim0 := by
  simp only [wrapSimESO0, ESO0Formula.eval_existsFun, eval_wrapExistsRegs]
  rfl

/-! ### Named term accessors for `Idx`, `PC`, `Head`, `Wit`, `Tape`, and `Reg_r` -/

/-- Internal simulation component `tIdx` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def tIdx {m R d : ℕ} (vs : Fin m → Fin d) : FO0NumTerm (simSig m R) d :=
  liftNumRegs m R (liftNumAdd (2 * m) (liftNumAdd m (liftNumAdd m (liftNumAdd m
    (appLastRealFun m fun i => .var (vs i))))))

/-- Internal simulation component `tPC` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def tPC {m R d : ℕ} (vs : Fin m → Fin d) : FO0NumTerm (simSig m R) d :=
  liftNumRegs m R (liftNumAdd (2 * m) (liftNumAdd m (liftNumAdd m
    (appLastRealFun m fun i => .var (vs i)))))

/-- Internal simulation component `tHead` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def tHead {m R d : ℕ} (vs : Fin m → Fin d) : FO0NumTerm (simSig m R) d :=
  liftNumRegs m R (liftNumAdd (2 * m) (liftNumAdd m
    (appLastRealFun m fun i => .var (vs i))))

/-- Internal simulation component `tWit` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def tWit {m R d : ℕ} (vs : Fin m → Fin d) : FO0NumTerm (simSig m R) d :=
  liftNumRegs m R (liftNumAdd (2 * m)
    (appLastRealFun m fun i => .var (vs i)))

/-- Internal simulation component `tTape` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def tTape {m R d : ℕ} (vt vh : Fin m → Fin d) : FO0NumTerm (simSig m R) d :=
  liftNumRegs m R (appLastRealFun (2 * m) fun i =>
    .var (if h : i.val < m then vt ⟨i.val, h⟩ else vh ⟨i.val - m, by have := i.isLt; omega⟩))

/-- Internal simulation component `tReg` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def tReg {m R d : ℕ} (r : Fin R) (vs : Fin m → Fin d) : FO0NumTerm (simSig m R) d :=
  appRegVar r vs

private abbrev simD1 (w : List Bool) {m : ℕ} (Idx : (Fin m → Fin w.length) → ℝ) :=
  (DiscreteRStructure w).extendRealFun m Idx
private abbrev simD2 (w : List Bool) {m : ℕ} (Idx PC : (Fin m → Fin w.length) → ℝ) :=
  (simD1 w Idx).extendRealFun m PC
private abbrev simD3 (w : List Bool) {m : ℕ} (Idx PC Head : (Fin m → Fin w.length) → ℝ) :=
  (simD2 w Idx PC).extendRealFun m Head
private abbrev simD4 (w : List Bool) {m : ℕ} (Idx PC Head Wit : (Fin m → Fin w.length) → ℝ) :=
  (simD3 w Idx PC Head).extendRealFun m Wit

/-- Internal simulation component `eval_tIdx` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_tIdx {w : List Bool} {m R d : ℕ}
    {Idx PC Head Wit : (Fin m → Fin w.length) → ℝ}
    {Tape : (Fin (2 * m) → Fin w.length) → ℝ}
    {Regs : Fin R → (Fin m → Fin w.length) → ℝ}
    (vs : Fin m → Fin d) (ρ : Fin d → Fin w.length) :
    (tIdx vs).eval (simStruct w Idx PC Head Wit Tape Regs)
        (fun i => Fin.cast (simStruct_size w Idx PC Head Wit Tape Regs).symm (ρ i)) =
      Idx (fun i => ρ (vs i)) :=
  (eval_liftNumRegs (simStruct5 w Idx PC Head Wit Tape) Regs ρ _).trans
    ((eval_liftNumAdd (simD4 w Idx PC Head Wit) (2 * m) Tape ρ _).trans
      ((eval_liftNumAdd (simD3 w Idx PC Head) m Wit ρ _).trans
        ((eval_liftNumAdd (simD2 w Idx PC) m Head ρ _).trans
          ((eval_liftNumAdd (simD1 w Idx) m PC ρ _).trans
            (eval_appLastRealFun (DiscreteRStructure w) m Idx ρ _)))))

/-- Internal simulation component `eval_tPC` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_tPC {w : List Bool} {m R d : ℕ}
    {Idx PC Head Wit : (Fin m → Fin w.length) → ℝ}
    {Tape : (Fin (2 * m) → Fin w.length) → ℝ}
    {Regs : Fin R → (Fin m → Fin w.length) → ℝ}
    (vs : Fin m → Fin d) (ρ : Fin d → Fin w.length) :
    (tPC vs).eval (simStruct w Idx PC Head Wit Tape Regs)
        (fun i => Fin.cast (simStruct_size w Idx PC Head Wit Tape Regs).symm (ρ i)) =
      PC (fun i => ρ (vs i)) :=
  (eval_liftNumRegs (simStruct5 w Idx PC Head Wit Tape) Regs ρ _).trans
    ((eval_liftNumAdd (simD4 w Idx PC Head Wit) (2 * m) Tape ρ _).trans
      ((eval_liftNumAdd (simD3 w Idx PC Head) m Wit ρ _).trans
        ((eval_liftNumAdd (simD2 w Idx PC) m Head ρ _).trans
          (eval_appLastRealFun (simD1 w Idx) m PC ρ _))))

/-- Internal simulation component `eval_tHead` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_tHead {w : List Bool} {m R d : ℕ}
    {Idx PC Head Wit : (Fin m → Fin w.length) → ℝ}
    {Tape : (Fin (2 * m) → Fin w.length) → ℝ}
    {Regs : Fin R → (Fin m → Fin w.length) → ℝ}
    (vs : Fin m → Fin d) (ρ : Fin d → Fin w.length) :
    (tHead vs).eval (simStruct w Idx PC Head Wit Tape Regs)
        (fun i => Fin.cast (simStruct_size w Idx PC Head Wit Tape Regs).symm (ρ i)) =
      Head (fun i => ρ (vs i)) :=
  (eval_liftNumRegs (simStruct5 w Idx PC Head Wit Tape) Regs ρ _).trans
    ((eval_liftNumAdd (simD4 w Idx PC Head Wit) (2 * m) Tape ρ _).trans
      ((eval_liftNumAdd (simD3 w Idx PC Head) m Wit ρ _).trans
        (eval_appLastRealFun (simD2 w Idx PC) m Head ρ _)))

/-- Internal simulation component `eval_tWit` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_tWit {w : List Bool} {m R d : ℕ}
    {Idx PC Head Wit : (Fin m → Fin w.length) → ℝ}
    {Tape : (Fin (2 * m) → Fin w.length) → ℝ}
    {Regs : Fin R → (Fin m → Fin w.length) → ℝ}
    (vs : Fin m → Fin d) (ρ : Fin d → Fin w.length) :
    (tWit vs).eval (simStruct w Idx PC Head Wit Tape Regs)
        (fun i => Fin.cast (simStruct_size w Idx PC Head Wit Tape Regs).symm (ρ i)) =
      Wit (fun i => ρ (vs i)) :=
  (eval_liftNumRegs (simStruct5 w Idx PC Head Wit Tape) Regs ρ _).trans
    ((eval_liftNumAdd (simD4 w Idx PC Head Wit) (2 * m) Tape ρ _).trans
      (eval_appLastRealFun (simD3 w Idx PC Head) m Wit ρ _))

/-- Internal simulation component `eval_tTape` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_tTape {w : List Bool} {m R d : ℕ}
    {Idx PC Head Wit : (Fin m → Fin w.length) → ℝ}
    {Tape : (Fin (2 * m) → Fin w.length) → ℝ}
    {Regs : Fin R → (Fin m → Fin w.length) → ℝ}
    (vt vh : Fin m → Fin d) (ρ : Fin d → Fin w.length) :
    (tTape vt vh).eval (simStruct w Idx PC Head Wit Tape Regs)
        (fun i => Fin.cast (simStruct_size w Idx PC Head Wit Tape Regs).symm (ρ i)) =
      Tape (fun i => if h : i.val < m then ρ (vt ⟨i.val, h⟩)
        else ρ (vh ⟨i.val - m, by have := i.isLt; omega⟩)) := by
  refine (eval_liftNumRegs (simStruct5 w Idx PC Head Wit Tape) Regs ρ _).trans
    ((eval_appLastRealFun (simD4 w Idx PC Head Wit) (2 * m) Tape ρ _).trans ?_)
  congr 1; funext i; split_ifs <;> rfl

/-- Internal simulation component `eval_tReg` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_tReg {w : List Bool} {m R d : ℕ}
    {Idx PC Head Wit : (Fin m → Fin w.length) → ℝ}
    {Tape : (Fin (2 * m) → Fin w.length) → ℝ}
    {Regs : Fin R → (Fin m → Fin w.length) → ℝ}
    (r : Fin R) (vs : Fin m → Fin d) (ρ : Fin d → Fin w.length) :
    (tReg r vs).eval (simStruct w Idx PC Head Wit Tape Regs)
        (fun i => Fin.cast (simStruct_size w Idx PC Head Wit Tape Regs).symm (ρ i)) =
      Regs r (fun i => ρ (vs i)) :=
  eval_appRegVar (simStruct5 w Idx PC Head Wit Tape) Regs r vs ρ

/-! ### Polynomial terms, tuple helpers, and state-code arithmetic -/

/-- Natural-number power of an `FO^0` numeric term. -/
@[expose] def natPowTerm {σ : RSignature} {d : ℕ} (t : FO0NumTerm σ d) : ℕ → FO0NumTerm σ d
  | 0 => .rat 1
  | k + 1 => .mul (natPowTerm t k) t

private theorem eval_natPowTerm {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (t : FO0NumTerm σ d) (k : ℕ) :
    (natPowTerm t k).eval D ρ = (t.eval D ρ) ^ k := by
  induction k with
  | zero => simp [natPowTerm]
  | succ k ih => simp [natPowTerm, ih, pow_succ]

/-- Internal simulation component `polyToNumTerm` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def polyToNumTerm {σ : RSignature} {d : ℕ} (p : Polynomial ℕ)
    (xTerm : FO0NumTerm σ d) : FO0NumTerm σ d :=
  (List.range (p.natDegree + 1)).foldl
    (fun acc k => .add acc (.mul (.rat (p.coeff k : ℚ)) (natPowTerm xTerm k))) (.rat 0)

/-- Internal simulation component `eval_polyToNumTerm` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_polyToNumTerm {σ : RSignature} {d : ℕ} (D : RStructure σ)
    (ρ : Fin d → Fin D.size) (p : Polynomial ℕ) (xTerm : FO0NumTerm σ d) (n : ℕ)
    (hx : xTerm.eval D ρ = (n : ℝ)) :
    (polyToNumTerm p xTerm).eval D ρ = ((p.eval n : ℕ) : ℝ) := by
  have hfold : ∀ (l : List ℕ) (acc : FO0NumTerm σ d),
      (l.foldl (fun a k => .add a (.mul (.rat (p.coeff k : ℚ)) (natPowTerm xTerm k))) acc).eval
          D ρ =
        acc.eval D ρ + (l.map fun k => ((p.coeff k * n ^ k : ℕ) : ℝ)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons k l ih =>
      intro acc
      simp only [List.foldl_cons, ih, FO0NumTerm.eval_add, FO0NumTerm.eval_mul, FO0NumTerm.eval_rat,
        eval_natPowTerm, hx, Rat.cast_natCast, List.map_cons, List.sum_cons, Nat.cast_mul,
        Nat.cast_pow]
      ring
  unfold polyToNumTerm
  rw [hfold]
  simp only [FO0NumTerm.eval_rat, Rat.cast_zero, zero_add]
  have hsum : ((List.range (p.natDegree + 1)).map fun k => ((p.coeff k * n ^ k : ℕ) : ℝ)).sum =
      ((∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * n ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_range]
    clear hfold
    induction p.natDegree + 1 with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Fin.sum_univ_castSucc, ih]
      simp
  rw [hsum, ← Polynomial.eval_eq_sum_range]

/-- Internal simulation component `exists_exp_bound` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem exists_exp_bound (p : Polynomial ℕ) (R : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ n : ℕ, 2 ≤ n → p.eval n + 2 ≤ n ^ m ∧ R + 2 ≤ n ^ m ∧ n + 2 ≤ n ^ m := by
  let C := ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k
  refine ⟨p.natDegree + C + R + 4, by omega, fun n hn => ?_⟩
  have hpow_ge : ∀ e : ℕ, e + 2 ≤ 2 ^ (e + 2) := by
    intro e
    induction e with
    | zero => decide
    | succ e ih =>
      have : 2 ^ (e + 1 + 2) = 2 * 2 ^ (e + 2) := by rw [pow_succ']
      omega
  have hpe : p.eval n ≤ C * n ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    have hterm : ∀ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * n ^ k ≤ p.coeff k * n ^ p.natDegree := fun k hk =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hk)))
    calc ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * n ^ k
        ≤ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * n ^ p.natDegree :=
          Finset.sum_le_sum hterm
      _ = C * n ^ p.natDegree := (Finset.sum_mul _ _ _).symm
  have h1 : 2 ^ (C + R + 4) ≤ n ^ (C + R + 4) := Nat.pow_le_pow_left hn _
  have h2 : C + R + 4 ≤ 2 ^ (C + R + 4) := by simpa [Nat.add_assoc] using hpow_ge (C + R + 2)
  have h3 : (C + R + 4) * n ^ p.natDegree ≤ n ^ (p.natDegree + C + R + 4) := by
    rw [show p.natDegree + C + R + 4 = (C + R + 4) + p.natDegree by omega, pow_add]
    exact Nat.mul_le_mul_right _ (h2.trans h1)
  have hnp : 1 ≤ n ^ p.natDegree := Nat.one_le_pow _ _ (by omega)
  have h4 : p.eval n + 2 ≤ n ^ (p.natDegree + C + R + 4) := by
    have : C * n ^ p.natDegree + 2 ≤ (C + R + 4) * n ^ p.natDegree := by nlinarith
    omega
  have h5 : R + 2 ≤ n ^ (p.natDegree + C + R + 4) := by nlinarith
  have h6 : n + 2 ≤ n ^ (p.natDegree + C + R + 4) := by
    have : n ^ 2 ≤ n ^ (p.natDegree + C + R + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  exact ⟨h4, h5, h6⟩

private theorem tupleVal_singleDigit {n m : ℕ} (hm : 1 ≤ m) (hn : 0 < n) (a : Fin n) :
    tupleVal (fun i : Fin m => if i.val + 1 = m then a else ⟨0, hn⟩) = a.val := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [tupleVal_succ]
    | succ m' =>
      rw [tupleVal_succ]
      have h0 : (if (0 : Fin (m' + 2)).val + 1 = m' + 2 then a else ⟨0, hn⟩).val = 0 := by simp
      have htail : Fin.tail (fun i : Fin (m' + 2) => if i.val + 1 = m' + 2 then a else ⟨0, hn⟩) =
          (fun i : Fin (m' + 1) => if i.val + 1 = m' + 1 then a else ⟨0, hn⟩) := by
        funext i; simp [Fin.tail]
      rw [htail, ih (by omega), h0]; simp

/-- Internal simulation component `tupleOfVal_tupleVal` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem tupleOfVal_tupleVal {n m : ℕ} (hn : 0 < n) (u : Fin m → Fin n) :
    tupleOfVal hn m (tupleVal u) = u :=
  tupleVal_injective (tupleVal_tupleOfVal hn m (tupleVal u) (tupleVal_lt u))

/-- Internal simulation component `stateCode` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def stateCode (C : ℕ) (cfg : BSSConfig) : ℕ :=
  match cfg.halted with
  | some true => C + 1
  | some false => C + 2
  | none => min cfg.pc C

theorem stateCode_of_halted_none {C : ℕ} {cfg : BSSConfig} (h : cfg.halted = none) :
    stateCode C cfg = min cfg.pc C := by unfold stateCode; rw [h]
theorem stateCode_of_halted_true {C : ℕ} {cfg : BSSConfig} (h : cfg.halted = some true) :
    stateCode C cfg = C + 1 := by unfold stateCode; rw [h]
theorem stateCode_of_halted_false {C : ℕ} {cfg : BSSConfig} (h : cfg.halted = some false) :
    stateCode C cfg = C + 2 := by unfold stateCode; rw [h]

/-- Internal simulation component `tupleBlock` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def tupleBlock {d : ℕ} (off m : ℕ) (h : off + m ≤ d) : Fin m → Fin d :=
  fun i => ⟨off + i.val, by have := i.isLt; omega⟩

@[simp] theorem tupleBlock_apply {d : ℕ} (off m : ℕ) (h : off + m ≤ d) (i : Fin m) :
    tupleBlock off m h i = ⟨off + i.val, by have := i.isLt; omega⟩ := rfl

/-- Internal simulation component `tupleTerms` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def tupleTerms {σ : RSignature} {m d : ℕ} (vs : Fin m → Fin d) : Fin m → FO0IdxTerm σ d :=
  fun i => .var (vs i)

@[simp] theorem tupleTerms_apply {σ : RSignature} {m d : ℕ} (vs : Fin m → Fin d) (i : Fin m) :
    tupleTerms (σ := σ) vs i = .var (vs i) := rfl

/-- Internal simulation component `foIsSingleDigit` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def foIsSingleDigit {m R d : ℕ} (u : Fin m → Fin d) (a : Fin d) :
    FO0Formula (simSig m R) d :=
  FO0Formula.bigAnd ((List.finRange m).map fun i =>
    if i.val + 1 = m then .idxEq (.var (u i)) (.var a)
    else foIsMin ⟨1, by rw [simSig_numRels]; decide⟩ (by rw [simSig_relArity]; rfl) (.var (u i)))

/-- Internal simulation component `foIsLastDigit` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def foIsLastDigit {m R d : ℕ} (u : Fin m → Fin d) : FO0Formula (simSig m R) d :=
  FO0Formula.bigAnd ((List.finRange m).map fun i =>
    if i.val + 1 = m then
      foIsMax ⟨1, by rw [simSig_numRels]; decide⟩ (by rw [simSig_relArity]; rfl) (.var (u i))
    else foIsMin ⟨1, by rw [simSig_numRels]; decide⟩ (by rw [simSig_relArity]; rfl) (.var (u i)))

/-- Internal simulation component `eval_foIsSingleDigit` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_foIsSingleDigit {w : List Bool} {m R d : ℕ} (hm : 1 ≤ m) (hn : 0 < w.length)
    {Idx PC Head Wit : (Fin m → Fin w.length) → ℝ}
    {Tape : (Fin (2 * m) → Fin w.length) → ℝ}
    {Regs : Fin R → (Fin m → Fin w.length) → ℝ}
    (u : Fin m → Fin d) (a : Fin d) (ρ : Fin d → Fin w.length) :
    (foIsSingleDigit u a).eval (simStruct w Idx PC Head Wit Tape Regs)
        (fun i => Fin.cast (simStruct_size w Idx PC Head Wit Tape Regs).symm (ρ i)) ↔
      tupleVal (fun i => ρ (u i)) = (ρ a).val := by
  have hOrd := hasStdOrder_simStruct w Idx PC Head Wit Tape Regs
  simp only [foIsSingleDigit, FO0Formula.eval_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h
    have heq : (fun i => ρ (u i)) =
        (fun i : Fin m => if i.val + 1 = m then ρ a else ⟨0, hn⟩) := by
      funext i
      have hi := h i
      split_ifs at hi with hlast
      · simp only [FO0Formula.eval_idxEq, FO0IdxTerm.eval_var] at hi
        simp only [hlast, ↓reduceIte]
        exact Fin.ext (by simpa using congrArg Fin.val hi)
      · rw [evalFO0_foIsMin hOrd] at hi
        simp only [hlast, ↓reduceIte]
        exact Fin.ext (by simpa using hi)
    rw [heq, tupleVal_singleDigit hm hn]
  · intro htv i
    have heq : (fun j => ρ (u j)) =
        (fun j : Fin m => if j.val + 1 = m then ρ a else ⟨0, hn⟩) :=
      tupleVal_injective (by rw [htv, tupleVal_singleDigit hm hn])
    have hi := congrFun heq i
    split_ifs with hlast
    · simp only [FO0Formula.eval_idxEq, FO0IdxTerm.eval_var]
      simp only [hlast, ↓reduceIte] at hi
      exact Fin.ext (by simpa using congrArg Fin.val hi)
    · rw [evalFO0_foIsMin hOrd]
      simp only [hlast, ↓reduceIte] at hi
      simpa using congrArg Fin.val hi

/-- Internal simulation component `eval_foIsLastDigit` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_foIsLastDigit {w : List Bool} {m R d : ℕ} (hm : 1 ≤ m) (hn : 0 < w.length)
    {Idx PC Head Wit : (Fin m → Fin w.length) → ℝ}
    {Tape : (Fin (2 * m) → Fin w.length) → ℝ}
    {Regs : Fin R → (Fin m → Fin w.length) → ℝ}
    (u : Fin m → Fin d) (ρ : Fin d → Fin w.length) :
    (foIsLastDigit u).eval (simStruct w Idx PC Head Wit Tape Regs)
        (fun i => Fin.cast (simStruct_size w Idx PC Head Wit Tape Regs).symm (ρ i)) ↔
      tupleVal (fun i => ρ (u i)) = w.length - 1 := by
  have hOrd := hasStdOrder_simStruct w Idx PC Head Wit Tape Regs
  have hsz := simStruct_size w Idx PC Head Wit Tape Regs
  simp only [foIsLastDigit, FO0Formula.eval_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  let maxFin : Fin w.length := ⟨w.length - 1, by omega⟩
  constructor
  · intro h
    have heq : (fun i => ρ (u i)) =
        (fun i : Fin m => if i.val + 1 = m then maxFin else ⟨0, hn⟩) := by
      funext i
      have hi := h i
      split_ifs at hi with hlast
      · rw [evalFO0_foIsMax hOrd] at hi
        simp only [FO0IdxTerm.eval_var, Fin.val_cast, hsz] at hi
        simp only [hlast, ↓reduceIte]
        exact Fin.ext (by dsimp only [maxFin]; omega)
      · rw [evalFO0_foIsMin hOrd] at hi
        simp only [hlast, ↓reduceIte]
        exact Fin.ext (by simpa using hi)
    rw [heq, tupleVal_singleDigit hm hn]
  · intro htv i
    have heq : (fun j => ρ (u j)) =
        (fun j : Fin m => if j.val + 1 = m then maxFin else ⟨0, hn⟩) :=
      tupleVal_injective (by rw [htv, tupleVal_singleDigit hm hn])
    have hi := congrFun heq i
    split_ifs with hlast
    · rw [evalFO0_foIsMax hOrd]
      simp only [hlast, ↓reduceIte] at hi
      simp only [FO0IdxTerm.eval_var, Fin.val_cast, hsz, congrArg Fin.val hi, maxFin]; omega
    · rw [evalFO0_foIsMin hOrd]
      simp only [hlast, ↓reduceIte] at hi
      simpa using congrArg Fin.val hi

/-! ### `FO^0` simulation clauses for a fixed oracle-free `RationalBSSMachine` -/

section SimFormulas

variable (M : RationalBSSMachine) (p : Polynomial ℕ) (m : ℕ)

/-- Internal simulation component `simLtRel` for Theorem 3 (`∃ℝ = ESO^0`). -/
abbrev simLtRel (R : ℕ) : Fin (simSig m R).numRels :=
  ⟨1, by rw [simSig_numRels]; decide⟩

/-- Internal simulation component `simLtAr` for Theorem 3 (`∃ℝ = ESO^0`). -/
abbrev simLtAr (R : ℕ) : (simSig m R).relArity (simLtRel m R) = 2 := by
  rw [simSig_relArity]; rfl

/-- Internal simulation component `phiIdx` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def phiIdx (R : ℕ) : FO0Formula (simSig m R) 0 :=
  let vU0 : Fin m → Fin (0 + m) := tupleBlock 0 m (by omega)
  let vU1 : Fin m → Fin (0 + m + m) := tupleBlock 0 m (by omega)
  let vV1 : Fin m → Fin (0 + m + m) := tupleBlock m m (by omega)
  .and
    (FO0Formula.forallTuple m
      (.imp (foTupleIsMin (simLtRel m R) (simLtAr m R) (tupleTerms vU0))
        (.numEq (tIdx vU0) (.rat 0))))
    (FO0Formula.forallTuple m (FO0Formula.forallTuple m
      (.imp (foTupleSucc (simLtRel m R) (simLtAr m R) (tupleTerms vU1) (tupleTerms vV1))
        (.numEq (tIdx vV1) (.add (tIdx vU1) (.rat 1))))))

/-- Internal simulation component `phiInit` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def phiInit (R : ℕ) : FO0Formula (simSig m R) 0 :=
  let vt : Fin m → Fin (0 + m) := tupleBlock 0 m (by omega)
  let vtH : Fin m → Fin (0 + m + m) := tupleBlock 0 m (by omega)
  let vhH : Fin m → Fin (0 + m + m) := tupleBlock m m (by omega)
  let vtHU : Fin m → Fin (0 + m + m + m) := tupleBlock 0 m (by omega)
  let vhHU : Fin m → Fin (0 + m + m + m) := tupleBlock m m (by omega)
  let vuHU : Fin m → Fin (0 + m + m + m) := tupleBlock (2 * m) m (by omega)
  let vtI : Fin m → Fin (0 + m + 1 + m + m) := tupleBlock 0 m (by omega)
  let viI : Fin (0 + m + 1 + m + m) := ⟨m, by omega⟩
  let vuI : Fin m → Fin (0 + m + 1 + m + m) := tupleBlock (m + 1) m (by omega)
  let vhI : Fin m → Fin (0 + m + 1 + m + m) := tupleBlock (m + 1 + m) m (by omega)
  FO0Formula.forallTuple m
    (.imp (foTupleIsMin (simLtRel m R) (simLtAr m R) (tupleTerms vt))
      (FO0Formula.bigAnd
        [ .numEq (tPC vt) (.rat 0),
          .numEq (tHead vt) (.rat 0),
          FO0Formula.bigAnd ((List.finRange R).map fun r => .numEq (tReg r vt) (.rat 0)),
          FO0Formula.forallTuple m (FO0Formula.forallTuple m
            (.imp (.and (foTupleIsMin (simLtRel m R) (simLtAr m R) (tupleTerms vhHU))
              (foIsLastDigit vuHU))
              (.numEq (tTape vtHU vhHU) (.add (tIdx vuHU) (.rat 1))))),
          .forallVar (FO0Formula.forallTuple m (FO0Formula.forallTuple m
            (.imp (.and (foIsSingleDigit vuI viI)
                (foTupleSucc (simLtRel m R) (simLtAr m R) (tupleTerms vuI) (tupleTerms vhI)))
              (.and
                (.imp (.rel ⟨0, by rw [simSig_numRels]; decide⟩ fun _ => .var viI)
                  (.numEq (tTape vtI vhI) (.rat 1)))
                (.imp (.not (.rel ⟨0, by rw [simSig_numRels]; decide⟩ fun _ => .var viI))
                  (.numEq (tTape vtI vhI) (.rat 0))))))),
          FO0Formula.forallTuple m (FO0Formula.forallTuple m
            (.imp (.and (foIsLastDigit vuHU) (.numLt (.add (tIdx vuHU) (.rat 1)) (tIdx vhHU)))
              (.numEq (tTape vtHU vhHU) (.rat 0)))) ]))

/-- Internal simulation component `regsUnchanged` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def regsUnchanged (R : ℕ) {d : ℕ} (vt vt' : Fin m → Fin d) :
    FO0Formula (simSig m R) d :=
  FO0Formula.bigAnd ((List.finRange R).map fun r => .numEq (tReg r vt') (tReg r vt))

/-- Internal simulation component `regsUpdate` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def regsUpdate (R : ℕ) {d : ℕ} (vt vt' : Fin m → Fin d) (dst : ℕ)
    (val : FO0NumTerm (simSig m R) d) : FO0Formula (simSig m R) d :=
  FO0Formula.bigAnd ((List.finRange R).map fun r =>
    if r.val = dst then .numEq (tReg r vt') val else .numEq (tReg r vt') (tReg r vt))

/-- Internal simulation component `regsExcept` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def regsExcept (R : ℕ) {d : ℕ} (vt vt' : Fin m → Fin d) (dst : ℕ) :
    FO0Formula (simSig m R) d :=
  FO0Formula.bigAnd ((List.finRange R).map fun r =>
    if r.val = dst then .top else .numEq (tReg r vt') (tReg r vt))

/-- Internal simulation component `tapeUnchanged` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def tapeUnchanged (R : ℕ) {d : ℕ} (vt vt' : Fin m → Fin d) :
    FO0Formula (simSig m R) d :=
  let liftV (v : Fin m → Fin d) : Fin m → Fin (d + m) := fun i => Fin.castAdd m (v i)
  let vh : Fin m → Fin (d + m) := tupleBlock d m le_rfl
  FO0Formula.forallTuple m (.numEq (tTape (liftV vt') vh) (tTape (liftV vt) vh))

/-- Internal simulation component `regTermAt` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def regTermAt (R : ℕ) {d : ℕ} (r : ℕ) (vt : Fin m → Fin d) :
    FO0NumTerm (simSig m R) d :=
  if h : r < R then tReg ⟨r, h⟩ vt else .rat 0

/-- Internal simulation component `instrFormula` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def instrFormula (C R : ℕ) {d : ℕ} (vt vt' : Fin m → Fin d)
    (inst : BSSInstr ℚ) : FO0Formula (simSig m R) d :=
  let liftV (v : Fin m → Fin d) : Fin m → Fin (d + m) := fun i => Fin.castAdd m (v i)
  let vh : Fin m → Fin (d + m) := tupleBlock d m le_rfl
  let keepHd : FO0Formula (simSig m R) d := .numEq (tHead vt') (tHead vt)
  let keepRg := regsUnchanged m R vt vt'
  let keepTp := tapeUnchanged m R vt vt'
  match inst with
  | .const dst c next =>
    FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), keepHd,
      regsUpdate m R vt vt' dst (.rat c), keepTp ]
  | .copy dst src next =>
    FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), keepHd,
      regsUpdate m R vt vt' dst (regTermAt m R src vt), keepTp ]
  | .add dst a b next =>
    FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), keepHd,
      regsUpdate m R vt vt' dst (.add (regTermAt m R a vt) (regTermAt m R b vt)), keepTp ]
  | .sub dst a b next =>
    FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), keepHd,
      regsUpdate m R vt vt' dst (.sub (regTermAt m R a vt) (regTermAt m R b vt)), keepTp ]
  | .mul dst a b next =>
    FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), keepHd,
      regsUpdate m R vt vt' dst (.mul (regTermAt m R a vt) (regTermAt m R b vt)), keepTp ]
  | .div dst a b next =>
    .and
      (.imp (.numEq (regTermAt m R b vt) (.rat 0))
        (FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (C + 2 : ℚ)), keepHd, keepRg, keepTp ]))
      (.imp (.not (.numEq (regTermAt m R b vt) (.rat 0)))
        (FO0Formula.bigAnd
          [ .numEq (tPC vt') (.rat (min next C : ℚ)), keepHd,
            .numEq (.mul (regTermAt m R dst vt') (regTermAt m R b vt)) (regTermAt m R a vt),
            regsExcept m R vt vt' dst, keepTp ]))
  | .load dst next =>
    FO0Formula.bigAnd
      [ .numEq (tPC vt') (.rat (min next C : ℚ)), keepHd, regsExcept m R vt vt' dst,
        FO0Formula.forallTuple m
          (.imp (.numEq (tIdx vh) (tHead (liftV vt)))
            (.numEq (regTermAt m R dst (liftV vt')) (tTape (liftV vt) vh))),
        keepTp ]
  | .loadWitness dst next =>
    FO0Formula.bigAnd
      [ .numEq (tPC vt') (.rat (min next C : ℚ)), keepHd, regsExcept m R vt vt' dst,
        FO0Formula.forallTuple m
          (.imp (.numEq (tIdx vh) (tHead (liftV vt)))
            (.numEq (regTermAt m R dst (liftV vt')) (tWit vh))),
        keepTp ]
  | .store r next =>
    FO0Formula.bigAnd
      [ .numEq (tPC vt') (.rat (min next C : ℚ)), keepHd, keepRg,
        FO0Formula.forallTuple m
          (.and
            (.imp (.numEq (tIdx vh) (tHead (liftV vt)))
              (.numEq (tTape (liftV vt') vh) (regTermAt m R r (liftV vt))))
            (.imp (.not (.numEq (tIdx vh) (tHead (liftV vt))))
              (.numEq (tTape (liftV vt') vh) (tTape (liftV vt) vh)))) ]
  | .moveLeft next =>
    FO0Formula.bigAnd
      [ .numEq (tPC vt') (.rat (min next C : ℚ)),
        .or (.and (.numEq (tHead vt) (.rat 0)) (.numEq (tHead vt') (.rat 0)))
          (.and (.numLt (.rat 0) (tHead vt)) (.numEq (tHead vt') (.sub (tHead vt) (.rat 1)))),
        keepRg, keepTp ]
  | .moveRight next =>
    FO0Formula.bigAnd
      [ .numEq (tPC vt') (.rat (min next C : ℚ)),
        .numEq (tHead vt') (.add (tHead vt) (.rat 1)), keepRg, keepTp ]
  | .branchGe r nextGe nextLt =>
    FO0Formula.bigAnd
      [ .or (.and (.numLe (.rat 0) (regTermAt m R r vt))
              (.numEq (tPC vt') (.rat (min nextGe C : ℚ))))
            (.and (.numLt (regTermAt m R r vt) (.rat 0))
              (.numEq (tPC vt') (.rat (min nextLt C : ℚ)))),
        keepHd, keepRg, keepTp ]
  | .queryClear next | .queryPush _ next =>
    FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), keepHd, keepRg, keepTp ]
  | .queryOracle _ _ => .bot
  | .accept =>
    FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (C + 1 : ℚ)), keepHd, keepRg, keepTp ]
  | .reject =>
    FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (C + 2 : ℚ)), keepHd, keepRg, keepTp ]

/-- Internal simulation component `phiStep` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def phiStep : FO0Formula (simSig m M.numRegs) 0 :=
  let C := M.code.length
  let R := M.numRegs
  let vt : Fin m → Fin (0 + m + m) := tupleBlock 0 m (by omega)
  let vt' : Fin m → Fin (0 + m + m) := tupleBlock m m (by omega)
  let keepHd : FO0Formula (simSig m R) (0 + m + m) := .numEq (tHead vt') (tHead vt)
  let keepRg := regsUnchanged m R vt vt'
  let keepTp := tapeUnchanged m R vt vt'
  FO0Formula.forallTuple m (FO0Formula.forallTuple m
    (.imp (foTupleSucc (simLtRel m R) (simLtAr m R) (tupleTerms vt) (tupleTerms vt'))
      (FO0Formula.bigAnd
        ([ .imp (.numEq (tPC vt) (.rat (C : ℚ)))
            (FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (C + 2 : ℚ)), keepHd, keepRg, keepTp ]),
           .imp (.numEq (tPC vt) (.rat (C + 1 : ℚ)))
            (FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (C + 1 : ℚ)), keepHd, keepRg, keepTp ]),
           .imp (.numEq (tPC vt) (.rat (C + 2 : ℚ)))
            (FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (C + 2 : ℚ)), keepHd, keepRg, keepTp ]) ] ++
         M.code.zipIdx.map fun entry =>
           .imp (.numEq (tPC vt) (.rat (entry.2 : ℚ)))
             (instrFormula m C R vt vt' entry.1)))))

/-- Internal simulation component `phiAcc` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def phiAcc : FO0Formula (simSig m M.numRegs) 0 :=
  let C := M.code.length
  let R := M.numRegs
  let vt : Fin m → Fin (0 + m + m) := tupleBlock 0 m (by omega)
  let vu : Fin m → Fin (0 + m + m) := tupleBlock m m (by omega)
  FO0Formula.forallTuple m (FO0Formula.forallTuple m
    (.imp (.and (foIsLastDigit vu) (.numEq (tIdx vt) (polyToNumTerm p (.add (tIdx vu) (.rat 1)))))
      (.numEq (tPC vt) (.rat (C + 1 : ℚ)))))

/-- Internal simulation component `simMatrix` for Theorem 3 (`∃ℝ = ESO^0`). -/
@[expose] def simMatrix : FO0Formula (simSig m M.numRegs) 0 :=
  FO0Formula.bigAnd [ phiIdx m M.numRegs, phiInit m M.numRegs, phiStep M m, phiAcc M p m ]

end SimFormulas

/-! ### Correctness of `simMatrix` on inputs of length `≥ 2` -/

/-- Internal simulation component `append_cast` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem append_cast {α β : Type*} {d m : ℕ} (f : α → β) (ρ : Fin d → α) (x : Fin m → α) :
    Fin.append (fun i => f (ρ i)) (fun i => f (x i)) = fun i => f (Fin.append ρ x i) := by
  funext i
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Internal simulation component `eval_phiIdx_iff` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_phiIdx_iff {w : List Bool} {m R : ℕ} (hn : 0 < w.length)
    {Idx PC Head Wit : (Fin m → Fin w.length) → ℝ}
    {Tape : (Fin (2 * m) → Fin w.length) → ℝ}
    {Regs : Fin R → (Fin m → Fin w.length) → ℝ} :
    (phiIdx m R).eval (simStruct w Idx PC Head Wit Tape Regs) Fin.elim0 ↔
      ∀ u : Fin m → Fin w.length, Idx u = (tupleVal u : ℝ) := by
  let D := simStruct w Idx PC Head Wit Tape Regs
  have hOrd := hasStdOrder_simStruct w Idx PC Head Wit Tape Regs
  have hsz := simStruct_size w Idx PC Head Wit Tape Regs
  unfold phiIdx
  simp only [FO0Formula.eval_and, FO0Formula.eval_forallTuple, FO0Formula.eval_imp]
  constructor
  · rintro ⟨hmin, hsucc⟩
    have hind : ∀ k : ℕ, k < w.length ^ m → Idx (tupleOfVal hn m k) = (k : ℝ) := by
      intro k hk
      induction k with
      | zero =>
        let u := tupleOfVal hn m 0
        have hu := hmin (fun i => Fin.cast hsz.symm (u i))
        have happ : Fin.append (Fin.elim0 : Fin 0 → Fin D.size) (fun i => Fin.cast hsz.symm (u i)) =
            fun i => Fin.cast hsz.symm (Fin.append Fin.elim0 u i) := by
          funext i; exact (congrFun (append_cast (Fin.cast hsz.symm) Fin.elim0 u) i)
        rw [happ, evalFO0_foTupleIsMin hOrd, FO0Formula.eval_numEq, eval_tIdx,
          FO0NumTerm.eval_rat] at hu
        have htv : tupleVal (fun i => FO0IdxTerm.eval D
            (fun j => Fin.cast hsz.symm (Fin.append Fin.elim0 u j))
            (tupleTerms (tupleBlock 0 m (by omega)) i)) = 0 := by
          have : (fun i => (FO0IdxTerm.eval D
              (fun j => Fin.cast hsz.symm (Fin.append Fin.elim0 u j))
              (tupleTerms (tupleBlock 0 m (by omega)) i)).val) = fun i => (u i).val := by
            funext i; simp
          have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin m → Fin a),
              tupleVal (fun i => Fin.cast hab (f i)) = tupleVal f := by
            intro a b hab f; subst hab; rfl
          have h1 : (fun i => FO0IdxTerm.eval D
              (fun j => Fin.cast hsz.symm (Fin.append Fin.elim0 u j))
              (tupleTerms (tupleBlock 0 m (by omega)) i)) =
              fun i => Fin.cast hsz.symm (u i) := by
            funext i; exact Fin.ext (congrFun this i)
          rw [h1, hcast, tupleVal_tupleOfVal hn m 0 hk]
        have hres := hu htv
        have heq : (fun i => Fin.append Fin.elim0 u (tupleBlock 0 m (by omega) i)) = u := by
          funext i; simp
        rw [heq] at hres
        simpa using hres
      | succ k ih =>
        let u := tupleOfVal hn m k
        let v := tupleOfVal hn m (k + 1)
        have hstep := hsucc (fun i => Fin.cast hsz.symm (u i)) (fun i => Fin.cast hsz.symm (v i))
        have happ : Fin.append (Fin.append (Fin.elim0 : Fin 0 → Fin D.size)
              (fun i => Fin.cast hsz.symm (u i))) (fun i => Fin.cast hsz.symm (v i)) =
            fun i => Fin.cast hsz.symm (Fin.append (Fin.append Fin.elim0 u) v i) := by
          funext i
          refine Fin.addCases (fun i₁ => Fin.addCases (fun i₀ => Fin.elim0 i₀)
            (fun j => by simp) i₁) (fun i₂ => by simp) i
        rw [happ, evalFO0_foTupleSucc hOrd] at hstep
        simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_add, FO0NumTerm.eval_rat, eval_tIdx,
          Rat.cast_one] at hstep
        have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin m → Fin a),
            tupleVal (fun i => Fin.cast hab (f i)) = tupleVal f := by
          intro a b hab f; subst hab; rfl
        have huEq : (fun i => Fin.append (Fin.append Fin.elim0 u) v
            (tupleBlock 0 m (by omega) i)) = u := by
          funext i
          have h1 : tupleBlock (d := 0 + m + m) 0 m (by omega) i =
              Fin.castAdd m (Fin.natAdd 0 i) := by ext; simp
          rw [h1, Fin.append_left, Fin.append_right]
        have hvEq : (fun i => Fin.append (Fin.append Fin.elim0 u) v
            (tupleBlock m m (by omega) i)) = v := by
          funext i
          have h1 : tupleBlock (d := 0 + m + m) m m (by omega) i =
              Fin.natAdd (0 + m) i := by ext; simp
          rw [h1, Fin.append_right]
        have htu : (fun i => FO0IdxTerm.eval D
            (fun j => Fin.cast hsz.symm (Fin.append (Fin.append Fin.elim0 u) v j))
            (tupleTerms (tupleBlock 0 m (by omega)) i)) = fun i => Fin.cast hsz.symm (u i) := by
          funext i; simp only [tupleTerms_apply, FO0IdxTerm.eval_var]
          congr 1; exact congrFun huEq i
        have htv : (fun i => FO0IdxTerm.eval D
            (fun j => Fin.cast hsz.symm (Fin.append (Fin.append Fin.elim0 u) v j))
            (tupleTerms (tupleBlock m m (by omega)) i)) = fun i => Fin.cast hsz.symm (v i) := by
          funext i; simp only [tupleTerms_apply, FO0IdxTerm.eval_var]
          congr 1; exact congrFun hvEq i
        rw [htu, htv, hcast, hcast, tupleVal_tupleOfVal hn m k (by omega),
          tupleVal_tupleOfVal hn m (k + 1) hk, huEq, hvEq] at hstep
        have hres := hstep rfl
        rw [ih (by omega)] at hres
        simpa [Nat.cast_add] using hres
    intro u
    rw [← tupleOfVal_tupleVal hn u, hind (tupleVal u) (tupleVal_lt u),
      tupleVal_tupleOfVal hn m (tupleVal u) (tupleVal_lt u)]
  · intro hIdx
    have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin m → Fin a),
        tupleVal (fun i => Fin.cast hab (f i)) = tupleVal f := by
      intro a b hab f; subst hab; rfl
    constructor
    · intro u hu
      let u' : Fin m → Fin w.length := fun i => Fin.cast hsz (u i)
      have happ : Fin.append (Fin.elim0 : Fin 0 → Fin D.size) u =
          fun i => Fin.cast hsz.symm (Fin.append Fin.elim0 u' i) := by
        funext i; refine Fin.addCases (fun i₁ => Fin.elim0 i₁) (fun i₂ => ?_) i
        simp [u']
      rw [happ, evalFO0_foTupleIsMin hOrd] at hu
      rw [happ, FO0Formula.eval_numEq, eval_tIdx, FO0NumTerm.eval_rat, Rat.cast_zero, hIdx]
      have htu : (fun i => FO0IdxTerm.eval D
          (fun j => Fin.cast hsz.symm (Fin.append Fin.elim0 u' j))
          (tupleTerms (tupleBlock 0 m (by omega)) i)) =
          fun i => Fin.cast hsz.symm (Fin.append Fin.elim0 u' (tupleBlock 0 m (by omega) i)) :=
        funext fun _ => rfl
      rw [htu, hcast] at hu; rw [hu]; simp
    · intro u v huv
      let u' : Fin m → Fin w.length := fun i => Fin.cast hsz (u i)
      let v' : Fin m → Fin w.length := fun i => Fin.cast hsz (v i)
      have happ : Fin.append (Fin.append (Fin.elim0 : Fin 0 → Fin D.size) u) v =
          fun i => Fin.cast hsz.symm (Fin.append (Fin.append Fin.elim0 u') v' i) := by
        funext i
        refine Fin.addCases (fun i₁ => Fin.addCases (fun i₀ => Fin.elim0 i₀)
          (fun j => by simp [u']) i₁) (fun i₂ => by simp [v']) i
      rw [happ, evalFO0_foTupleSucc hOrd] at huv
      rw [happ]
      simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_add, FO0NumTerm.eval_rat, eval_tIdx, hIdx,
        Rat.cast_one]
      have htu : (fun i => FO0IdxTerm.eval D
          (fun j => Fin.cast hsz.symm (Fin.append (Fin.append Fin.elim0 u') v' j))
          (tupleTerms (tupleBlock 0 m (by omega)) i)) =
          fun i => Fin.cast hsz.symm
            (Fin.append (Fin.append Fin.elim0 u') v' (tupleBlock 0 m (by omega) i)) :=
        funext fun _ => rfl
      have htv : (fun i => FO0IdxTerm.eval D
          (fun j => Fin.cast hsz.symm (Fin.append (Fin.append Fin.elim0 u') v' j))
          (tupleTerms (tupleBlock m m (by omega)) i)) =
          fun i => Fin.cast hsz.symm
            (Fin.append (Fin.append Fin.elim0 u') v' (tupleBlock m m (by omega) i)) :=
        funext fun _ => rfl
      rw [htu, htv, hcast, hcast] at huv
      rw [huv]; push_cast; rfl

/-- Internal simulation component `eval_regTermAt` for Theorem 3 (`∃ℝ = ESO^0`). -/
theorem eval_regTermAt {w : List Bool} {m R d : ℕ}
    {Idx PC Head Wit : (Fin m → Fin w.length) → ℝ}
    {Tape : (Fin (2 * m) → Fin w.length) → ℝ}
    {Regs : Fin R → (Fin m → Fin w.length) → ℝ}
    {r : ℕ} (hr : r < R) (vs : Fin m → Fin d) (ρ : Fin d → Fin w.length) :
    (regTermAt m R r vs).eval (simStruct w Idx PC Head Wit Tape Regs)
        (fun i => Fin.cast (simStruct_size w Idx PC Head Wit Tape Regs).symm (ρ i)) =
      Regs ⟨r, hr⟩ (fun i => ρ (vs i)) := by
  simp only [regTermAt, hr, ↓reduceDIte, eval_tReg]

/-- Evaluation characterization of `simMatrix`. -/
theorem eval_simMatrix_iff {M : RationalBSSMachine} {p : Polynomial ℕ} {m : ℕ}
    (D : RStructure (simSig m M.numRegs)) :
    (simMatrix M p m).eval D Fin.elim0 ↔
      (phiIdx m M.numRegs).eval D Fin.elim0 ∧ (phiInit m M.numRegs).eval D Fin.elim0 ∧
      (phiStep M m).eval D Fin.elim0 ∧ (phiAcc M p m).eval D Fin.elim0 := by
  simp only [simMatrix, FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]

/-- Evaluation characterization of `regsUnchanged`. -/
theorem eval_regsUnchanged_iff {m R d : ℕ} (D : RStructure (simSig m R))
    (ρ : Fin d → Fin D.size) (vt vt' : Fin m → Fin d) :
    (regsUnchanged m R vt vt').eval D ρ ↔
      ∀ r : Fin R, (tReg r vt').eval D ρ = (tReg r vt).eval D ρ := by
  simp only [regsUnchanged, FO0Formula.eval_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, FO0Formula.eval_numEq]

/-- Evaluation characterization of `regsUpdate`. -/
theorem eval_regsUpdate_iff {m R d : ℕ} (D : RStructure (simSig m R))
    (ρ : Fin d → Fin D.size) (vt vt' : Fin m → Fin d) (dst : ℕ)
    (val : FO0NumTerm (simSig m R) d) :
    (regsUpdate m R vt vt' dst val).eval D ρ ↔
      ∀ r : Fin R,
        (if r.val = dst then (tReg r vt').eval D ρ = val.eval D ρ
         else (tReg r vt').eval D ρ = (tReg r vt).eval D ρ) := by
  simp only [regsUpdate, FO0Formula.eval_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun r => ?_
  split_ifs <;> simp

/-- Evaluation characterization of `regsExcept`. -/
theorem eval_regsExcept_iff {m R d : ℕ} (D : RStructure (simSig m R))
    (ρ : Fin d → Fin D.size) (vt vt' : Fin m → Fin d) (dst : ℕ) :
    (regsExcept m R vt vt' dst).eval D ρ ↔
      ∀ r : Fin R, r.val ≠ dst → (tReg r vt').eval D ρ = (tReg r vt).eval D ρ := by
  simp only [regsExcept, FO0Formula.eval_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun r => ?_
  by_cases h : r.val = dst
  · simp [h, FO0Formula.eval_top]
  · simp [h]

/-- Evaluation characterization of `tapeUnchanged`. -/
theorem eval_tapeUnchanged_iff {m R d : ℕ} (D : RStructure (simSig m R))
    (ρ : Fin d → Fin D.size) (vt vt' : Fin m → Fin d) :
    (tapeUnchanged m R vt vt').eval D ρ ↔
      ∀ x : Fin m → Fin D.size,
        (tTape (fun i => Fin.castAdd m (vt' i)) (tupleBlock d m le_rfl)).eval D (Fin.append ρ x) =
        (tTape (fun i => Fin.castAdd m (vt i)) (tupleBlock d m le_rfl)).eval D
          (Fin.append ρ x) := by
  simp only [tapeUnchanged, FO0Formula.eval_forallTuple, FO0Formula.eval_numEq]

/-- Evaluation characterization of `phiInit`. -/
theorem eval_phiInit_iff {m R : ℕ} (D : RStructure (simSig m R)) :
    (phiInit m R).eval D Fin.elim0 ↔
      let vt : Fin m → Fin (0 + m) := tupleBlock 0 m (by omega)
      let vtHU : Fin m → Fin (0 + m + m + m) := tupleBlock 0 m (by omega)
      let vhHU : Fin m → Fin (0 + m + m + m) := tupleBlock m m (by omega)
      let vuHU : Fin m → Fin (0 + m + m + m) := tupleBlock (2 * m) m (by omega)
      let vtI : Fin m → Fin (0 + m + 1 + m + m) := tupleBlock 0 m (by omega)
      let viI : Fin (0 + m + 1 + m + m) := ⟨m, by omega⟩
      let vuI : Fin m → Fin (0 + m + 1 + m + m) := tupleBlock (m + 1) m (by omega)
      let vhI : Fin m → Fin (0 + m + 1 + m + m) := tupleBlock (m + 1 + m) m (by omega)
      ∀ x : Fin m → Fin D.size,
        (foTupleIsMin (simLtRel m R) (simLtAr m R) (tupleTerms vt)).eval D
          (Fin.append Fin.elim0 x) →
        (tPC vt).eval D (Fin.append Fin.elim0 x) = 0 ∧
        (tHead vt).eval D (Fin.append Fin.elim0 x) = 0 ∧
        (∀ r : Fin R, (tReg r vt).eval D (Fin.append Fin.elim0 x) = 0) ∧
        (∀ h u : Fin m → Fin D.size,
          let ρ := Fin.append (Fin.append (Fin.append Fin.elim0 x) h) u
          (foTupleIsMin (simLtRel m R) (simLtAr m R) (tupleTerms vhHU)).eval D ρ ∧
            (foIsLastDigit vuHU).eval D ρ →
          (tTape vtHU vhHU).eval D ρ = (tIdx vuHU).eval D ρ + 1) ∧
        (∀ (a : Fin D.size) (u h : Fin m → Fin D.size),
          let ρ := Fin.append (Fin.append (Fin.snoc (Fin.append Fin.elim0 x) a) u) h
          (foIsSingleDigit vuI viI).eval D ρ ∧
            (foTupleSucc (simLtRel m R) (simLtAr m R) (tupleTerms vuI) (tupleTerms vhI)).eval D ρ →
          (D.relInterp ⟨0, by rw [simSig_numRels]; decide⟩ (fun _ => ρ viI) →
            (tTape vtI vhI).eval D ρ = 1) ∧
          (¬D.relInterp ⟨0, by rw [simSig_numRels]; decide⟩ (fun _ => ρ viI) →
            (tTape vtI vhI).eval D ρ = 0)) ∧
        (∀ h u : Fin m → Fin D.size,
          let ρ := Fin.append (Fin.append (Fin.append Fin.elim0 x) h) u
          (foIsLastDigit vuHU).eval D ρ ∧ (tIdx vuHU).eval D ρ + 1 < (tIdx vhHU).eval D ρ →
          (tTape vtHU vhHU).eval D ρ = 0) := by
  unfold phiInit
  simp only [FO0Formula.eval_forallTuple, FO0Formula.eval_forallVar, FO0Formula.eval_imp,
    FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    FO0Formula.eval_numEq, FO0Formula.eval_numLt, FO0Formula.eval_and, FO0Formula.eval_not,
    FO0Formula.eval_rel, FO0NumTerm.eval_rat, FO0NumTerm.eval_add, FO0IdxTerm.eval_var,
    Rat.cast_zero, Rat.cast_one]

/-- Evaluation characterization of `phiStep`. -/
theorem eval_phiStep_iff {M : RationalBSSMachine} {m : ℕ} (D : RStructure (simSig m M.numRegs)) :
    (phiStep M m).eval D Fin.elim0 ↔
      let C := M.code.length; let R := M.numRegs
      let vt : Fin m → Fin (0 + m + m) := tupleBlock 0 m (by omega)
      let vt' : Fin m → Fin (0 + m + m) := tupleBlock m m (by omega)
      ∀ x y : Fin m → Fin D.size,
        let ρ := Fin.append (Fin.append Fin.elim0 x) y
        (foTupleSucc (simLtRel m R) (simLtAr m R) (tupleTerms vt) (tupleTerms vt')).eval D ρ →
        ((tPC vt).eval D ρ = (C : ℝ) →
          (tPC vt').eval D ρ = (C : ℝ) + 2 ∧ (tHead vt').eval D ρ = (tHead vt).eval D ρ ∧
          (regsUnchanged m R vt vt').eval D ρ ∧ (tapeUnchanged m R vt vt').eval D ρ) ∧
        ((tPC vt).eval D ρ = (C : ℝ) + 1 →
          (tPC vt').eval D ρ = (C : ℝ) + 1 ∧ (tHead vt').eval D ρ = (tHead vt).eval D ρ ∧
          (regsUnchanged m R vt vt').eval D ρ ∧ (tapeUnchanged m R vt vt').eval D ρ) ∧
        ((tPC vt).eval D ρ = (C : ℝ) + 2 →
          (tPC vt').eval D ρ = (C : ℝ) + 2 ∧ (tHead vt').eval D ρ = (tHead vt).eval D ρ ∧
          (regsUnchanged m R vt vt').eval D ρ ∧ (tapeUnchanged m R vt vt').eval D ρ) ∧
        (∀ entry ∈ M.code.zipIdx,
          (tPC vt).eval D ρ = (entry.2 : ℝ) →
            (instrFormula m C R vt vt' entry.1).eval D ρ) := by
  unfold phiStep
  simp only [FO0Formula.eval_forallTuple, FO0Formula.eval_imp, FO0Formula.eval_bigAnd,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, or_imp,
    forall_and, forall_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    FO0Formula.eval_numEq, FO0NumTerm.eval_rat, Rat.cast_natCast, Rat.cast_add,
    Rat.cast_one, Rat.cast_ofNat, and_assoc]

/-- Evaluation characterization of `phiAcc`. -/
theorem eval_phiAcc_iff {M : RationalBSSMachine} {p : Polynomial ℕ} {m : ℕ}
    (D : RStructure (simSig m M.numRegs)) :
    (phiAcc M p m).eval D Fin.elim0 ↔
      let vt : Fin m → Fin (0 + m + m) := tupleBlock 0 m (by omega)
      let vu : Fin m → Fin (0 + m + m) := tupleBlock m m (by omega)
      ∀ x y : Fin m → Fin D.size,
        let ρ := Fin.append (Fin.append Fin.elim0 x) y
        (foIsLastDigit vu).eval D ρ ∧
          (tIdx vt).eval D ρ = (polyToNumTerm p (.add (tIdx vu) (.rat 1))).eval D ρ →
        (tPC vt).eval D ρ = (M.code.length : ℝ) + 1 := by
  unfold phiAcc
  simp only [FO0Formula.eval_forallTuple, FO0Formula.eval_imp, FO0Formula.eval_and,
    FO0Formula.eval_numEq, FO0NumTerm.eval_rat, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]

/-- Constructor equations for `instrFormula`. -/
theorem instrFormula_const {m C R d : ℕ} (vt vt' : Fin m → Fin d) (dst : ℕ) (c : ℚ) (next : ℕ) :
    instrFormula m C R vt vt' (.const dst c next) =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), .numEq (tHead vt') (tHead vt),
        regsUpdate m R vt vt' dst (.rat c), tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_copy {m C R d : ℕ} (vt vt' : Fin m → Fin d) (dst src next : ℕ) :
    instrFormula m C R vt vt' (.copy dst src next) =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), .numEq (tHead vt') (tHead vt),
        regsUpdate m R vt vt' dst (regTermAt m R src vt), tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_add {m C R d : ℕ} (vt vt' : Fin m → Fin d) (dst a b next : ℕ) :
    instrFormula m C R vt vt' (.add dst a b next) =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), .numEq (tHead vt') (tHead vt),
        regsUpdate m R vt vt' dst (.add (regTermAt m R a vt) (regTermAt m R b vt)),
        tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_sub {m C R d : ℕ} (vt vt' : Fin m → Fin d) (dst a b next : ℕ) :
    instrFormula m C R vt vt' (.sub dst a b next) =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), .numEq (tHead vt') (tHead vt),
        regsUpdate m R vt vt' dst (.sub (regTermAt m R a vt) (regTermAt m R b vt)),
        tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_mul {m C R d : ℕ} (vt vt' : Fin m → Fin d) (dst a b next : ℕ) :
    instrFormula m C R vt vt' (.mul dst a b next) =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), .numEq (tHead vt') (tHead vt),
        regsUpdate m R vt vt' dst (.mul (regTermAt m R a vt) (regTermAt m R b vt)),
        tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_div {m C R d : ℕ} (vt vt' : Fin m → Fin d) (dst a b next : ℕ) :
    instrFormula m C R vt vt' (.div dst a b next) =
      .and
        (.imp (.numEq (regTermAt m R b vt) (.rat 0))
          (FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (C + 2 : ℚ)), .numEq (tHead vt') (tHead vt),
            regsUnchanged m R vt vt', tapeUnchanged m R vt vt' ]))
        (.imp (.not (.numEq (regTermAt m R b vt) (.rat 0)))
          (FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)),
            .numEq (tHead vt') (tHead vt),
            .numEq (.mul (regTermAt m R dst vt') (regTermAt m R b vt)) (regTermAt m R a vt),
            regsExcept m R vt vt' dst, tapeUnchanged m R vt vt' ])) := rfl
theorem instrFormula_load {m C R d : ℕ} (vt vt' : Fin m → Fin d) (dst next : ℕ) :
    instrFormula m C R vt vt' (.load dst next) =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), .numEq (tHead vt') (tHead vt),
        regsExcept m R vt vt' dst,
        FO0Formula.forallTuple m (.imp
          (.numEq (tIdx (tupleBlock d m le_rfl)) (tHead (fun i => Fin.castAdd m (vt i))))
          (.numEq (regTermAt m R dst (fun i => Fin.castAdd m (vt' i)))
            (tTape (fun i => Fin.castAdd m (vt i)) (tupleBlock d m le_rfl)))),
        tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_loadWitness {m C R d : ℕ} (vt vt' : Fin m → Fin d) (dst next : ℕ) :
    instrFormula m C R vt vt' (.loadWitness dst next) =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), .numEq (tHead vt') (tHead vt),
        regsExcept m R vt vt' dst,
        FO0Formula.forallTuple m (.imp
          (.numEq (tIdx (tupleBlock d m le_rfl)) (tHead (fun i => Fin.castAdd m (vt i))))
          (.numEq (regTermAt m R dst (fun i => Fin.castAdd m (vt' i)))
            (tWit (tupleBlock d m le_rfl)))),
        tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_store {m C R d : ℕ} (vt vt' : Fin m → Fin d) (r next : ℕ) :
    instrFormula m C R vt vt' (.store r next) =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), .numEq (tHead vt') (tHead vt),
        regsUnchanged m R vt vt',
        FO0Formula.forallTuple m (.and
          (.imp (.numEq (tIdx (tupleBlock d m le_rfl)) (tHead (fun i => Fin.castAdd m (vt i))))
            (.numEq (tTape (fun i => Fin.castAdd m (vt' i)) (tupleBlock d m le_rfl))
              (regTermAt m R r (fun i => Fin.castAdd m (vt i)))))
          (.imp (.not (.numEq (tIdx (tupleBlock d m le_rfl))
            (tHead (fun i => Fin.castAdd m (vt i)))))
            (.numEq (tTape (fun i => Fin.castAdd m (vt' i)) (tupleBlock d m le_rfl))
              (tTape (fun i => Fin.castAdd m (vt i)) (tupleBlock d m le_rfl))))) ] := rfl
theorem instrFormula_moveLeft {m C R d : ℕ} (vt vt' : Fin m → Fin d) (next : ℕ) :
    instrFormula m C R vt vt' (.moveLeft next) =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)),
        .or (.and (.numEq (tHead vt) (.rat 0)) (.numEq (tHead vt') (.rat 0)))
          (.and (.numLt (.rat 0) (tHead vt)) (.numEq (tHead vt') (.sub (tHead vt) (.rat 1)))),
        regsUnchanged m R vt vt', tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_moveRight {m C R d : ℕ} (vt vt' : Fin m → Fin d) (next : ℕ) :
    instrFormula m C R vt vt' (.moveRight next) =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)),
        .numEq (tHead vt') (.add (tHead vt) (.rat 1)),
        regsUnchanged m R vt vt', tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_branchGe {m C R d : ℕ} (vt vt' : Fin m → Fin d) (r g l : ℕ) :
    instrFormula m C R vt vt' (.branchGe r g l) =
      FO0Formula.bigAnd [
        .or (.and (.numLe (.rat 0) (regTermAt m R r vt)) (.numEq (tPC vt') (.rat (min g C : ℚ))))
          (.and (.numLt (regTermAt m R r vt) (.rat 0)) (.numEq (tPC vt') (.rat (min l C : ℚ)))),
        .numEq (tHead vt') (tHead vt), regsUnchanged m R vt vt', tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_queryClear {m C R d : ℕ} (vt vt' : Fin m → Fin d) (next : ℕ) :
    instrFormula m C R vt vt' (.queryClear next) =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), .numEq (tHead vt') (tHead vt),
        regsUnchanged m R vt vt', tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_queryPush {m C R d : ℕ} (vt vt' : Fin m → Fin d) (r next : ℕ) :
    instrFormula m C R vt vt' (.queryPush r next) =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (min next C : ℚ)), .numEq (tHead vt') (tHead vt),
        regsUnchanged m R vt vt', tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_queryOracle {m C R d : ℕ} (vt vt' : Fin m → Fin d) (nY nN : ℕ) :
    instrFormula m C R vt vt' (.queryOracle nY nN) = .bot := rfl
theorem instrFormula_accept {m C R d : ℕ} (vt vt' : Fin m → Fin d) :
    instrFormula m C R vt vt' .accept =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (C + 1 : ℚ)), .numEq (tHead vt') (tHead vt),
        regsUnchanged m R vt vt', tapeUnchanged m R vt vt' ] := rfl
theorem instrFormula_reject {m C R d : ℕ} (vt vt' : Fin m → Fin d) :
    instrFormula m C R vt vt' .reject =
      FO0Formula.bigAnd [ .numEq (tPC vt') (.rat (C + 2 : ℚ)), .numEq (tHead vt') (tHead vt),
        regsUnchanged m R vt vt', tapeUnchanged m R vt vt' ] := rfl

end Papers.arxiv_2502_00680
