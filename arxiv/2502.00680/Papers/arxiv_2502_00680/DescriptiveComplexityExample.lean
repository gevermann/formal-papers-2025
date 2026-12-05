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

public import Papers.arxiv_2502_00680.DescriptiveComplexityDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Example: Expressing `QPS⁰` Solvability in `ESO^0`

This module formalizes the Section 3 `QPS⁰` Example of Meer and Wurm (`arXiv:2502.00680`), showing
explicitly how real solvability of an integer-coefficient quadratic polynomial system is expressed
as an `ESO^0` sentence over a discrete `ℝ`-structure via binary coefficient reconstruction `C_ℝ`,
solution vector `Y`, and partial-sum accumulation `Z`.

## Main definitions

* `Papers.arxiv_2502_00680.QPSIntSystem`: integer-coefficient quadratic polynomial system with
  binary-encoded coefficients.
* `Papers.arxiv_2502_00680.qpsDiscreteStructure`: discrete `ℝ`-structure encoding `QPSIntSystem`.
* `Papers.arxiv_2502_00680.qpsExampleESO0`: explicit `ESO^0` sentence expressing `QPS⁰`
  solvability.

## Main results

* `Papers.arxiv_2502_00680.qpsExampleESO0_iff`: `qpsDiscreteStructure sys ⊨ qpsExampleESO0`
  iff `sys.IsSolvable`.
-/

public section

namespace Papers.arxiv_2502_00680

/-! ### Section 3 Example: `QPS⁰` solvability in `ESO^0` -/

/-- Homogeneous-form integer-coefficient quadratic polynomial system for the Section 3 Example:
`m` homogeneous quadratic polynomials `p_k(x) = ∑_{i, j < n} c(i, j, k) * x_i * x_j` (where
affine/linear terms are accommodated by fixing a distinguished coordinate `x_0 = 1` or setting
the constant coordinate) with coefficient magnitudes `< 2^L`. -/
structure QPSIntSystem where
  /-- Number of variables `n ≥ 1`. -/
  numVars : ℕ
  /-- Number of equations `m ≥ 1`. -/
  numEqs : ℕ
  /-- Bit-width bound `L ≥ 1` on coefficient magnitudes. -/
  bitWidth : ℕ
  /-- Sign bit `false` (`-1`) or `true` (`+1`) for monomial `x_i x_j` in `p_k`. -/
  coeffSign : Fin numVars → Fin numVars → Fin numEqs → Bool
  /-- Bit `r` (`2^r`, `0 ≤ r < bitWidth`) of the magnitude of the `(i, j, k)` coefficient. -/
  coeffBit : Fin numVars → Fin numVars → Fin numEqs → Fin bitWidth → Bool

/-- Integer value of the `(i, j, k)` coefficient reconstructed from `coeffSign` and `coeffBit`. -/
@[expose] def QPSIntSystem.coeffMag (sys : QPSIntSystem) (i j : Fin sys.numVars)
    (k : Fin sys.numEqs) : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    if h : sys.bitWidth - (r + 1) < sys.bitWidth then
      2 * sys.coeffMag i j k r + if sys.coeffBit i j k ⟨sys.bitWidth - (r + 1), h⟩ then 1 else 0
    else 0

@[simp] theorem QPSIntSystem.coeffMag_zero (sys : QPSIntSystem) (i j : Fin sys.numVars)
    (k : Fin sys.numEqs) : sys.coeffMag i j k 0 = 0 := rfl

theorem QPSIntSystem.coeffMag_succ (sys : QPSIntSystem) (i j : Fin sys.numVars)
    (k : Fin sys.numEqs) (r : ℕ) :
    sys.coeffMag i j k (r + 1) =
      if h : sys.bitWidth - (r + 1) < sys.bitWidth then
        2 * sys.coeffMag i j k r + if sys.coeffBit i j k ⟨sys.bitWidth - (r + 1), h⟩ then 1 else 0
      else 0 := rfl

/-- Signed real value of the `(i, j, k)` coefficient. -/
@[expose] noncomputable def QPSIntSystem.coeffReal (sys : QPSIntSystem) (i j : Fin sys.numVars)
    (k : Fin sys.numEqs) : ℝ :=
  (if sys.coeffSign i j k then (1 : ℝ) else -1) * (sys.coeffMag i j k sys.bitWidth : ℝ)

/-- Signed real coefficient value when `coeffSign = true`. -/
theorem QPSIntSystem.coeffReal_pos_sign (sys : QPSIntSystem) (i j : Fin sys.numVars)
    (k : Fin sys.numEqs) (hs : sys.coeffSign i j k = true) :
    sys.coeffReal i j k = (sys.coeffMag i j k sys.bitWidth : ℝ) := by
  simp [QPSIntSystem.coeffReal, hs]

/-- Signed real coefficient value when `coeffSign = false`. -/
theorem QPSIntSystem.coeffReal_neg_sign (sys : QPSIntSystem) (i j : Fin sys.numVars)
    (k : Fin sys.numEqs) (hs : sys.coeffSign i j k = false) :
    sys.coeffReal i j k = -(sys.coeffMag i j k sys.bitWidth : ℝ) := by
  simp [QPSIntSystem.coeffReal, hs]

/-- Real solvability of `sys` (with `x_0 = 1` encoding the constant/linear homogenization
coordinate when `numVars > 0`). -/
@[expose] def QPSIntSystem.IsSolvable (sys : QPSIntSystem) : Prop :=
  ∃ x : Fin sys.numVars → ℝ,
    (∀ h : 0 < sys.numVars, x ⟨0, h⟩ = 1) ∧
    ∀ k : Fin sys.numEqs,
      ∑ i : Fin sys.numVars, ∑ j : Fin sys.numVars, sys.coeffReal i j k * x i * x j = 0

/-- Signature for the Section 3 `QPS⁰` Example discrete `ℝ`-structure:
`L_s = {InVar (1), InEq (1), InBit (1), C (4), < (2)}`, `L_f = {real (1)}`. -/
@[expose] def qpsExampleSig : RSignature where
  numRels := 5
  relArity r := match r.val with
    | 0 => 1
    | 1 => 1
    | 2 => 1
    | 3 => 4
    | _ => 2
  numIdxFuns := 0
  idxFunArity := Fin.elim0
  numRealFuns := 1
  realFunArity _ := 1

/-- Discrete `ℝ`-structure encoding `sys : QPSIntSystem` on universe
`A = Fin (max (max sys.numVars sys.numEqs) (sys.bitWidth + 1))`, following the Section 3 Example
(`C(i, j, k, 0)` codes the sign and `C(i, j, k, r + 1)` codes the `r`-th bit). -/
@[expose] def qpsDiscreteStructure (sys : QPSIntSystem) : RStructure qpsExampleSig where
  size := max (max sys.numVars sys.numEqs) (sys.bitWidth + 1)
  relInterp r args :=
    if h0 : r.val = 0 then (args ⟨0, by simp [qpsExampleSig, h0]⟩).val < sys.numVars
    else if h1 : r.val = 1 then (args ⟨0, by simp [qpsExampleSig, h1]⟩).val < sys.numEqs
    else if h2 : r.val = 2 then (args ⟨0, by simp [qpsExampleSig, h2]⟩).val < sys.bitWidth
    else if h3 : r.val = 3 then
      let a0 := (args ⟨0, by simp [qpsExampleSig, h3]⟩).val
      let a1 := (args ⟨1, by simp [qpsExampleSig, h3]⟩).val
      let a2 := (args ⟨2, by simp [qpsExampleSig, h3]⟩).val
      let a3 := (args ⟨3, by simp [qpsExampleSig, h3]⟩).val
      if hi : a0 < sys.numVars then
        if hj : a1 < sys.numVars then
          if hk : a2 < sys.numEqs then
            if a3 = 0 then
              sys.coeffSign ⟨a0, hi⟩ ⟨a1, hj⟩ ⟨a2, hk⟩ = true
            else if hr : a3 - 1 < sys.bitWidth then
              sys.coeffBit ⟨a0, hi⟩ ⟨a1, hj⟩ ⟨a2, hk⟩ ⟨a3 - 1, hr⟩ = true
            else False
          else False
        else False
      else False
    else
      have har : qpsExampleSig.relArity r = 2 := by
        dsimp only [qpsExampleSig]
        rcases r with ⟨_ | _ | _ | _ | _ | _, _⟩ <;> simp_all
      (args ⟨0, by omega⟩).val < (args ⟨1, by omega⟩).val
  idxFunInterp f := Fin.elim0 f
  realFunInterp _ args := if (args ⟨0, by simp [qpsExampleSig]⟩).val = 0 then 0 else 1

/-- Signature extended with the real functions of the Section 3 Example:
`C_ℝ : A^4 → ℝ`, `C_signed : A^3 → ℝ`, `Y : A → ℝ`, `Z : A^3 → ℝ`. -/
abbrev qpsExampleExtSig : RSignature :=
  (((qpsExampleSig.addRealFun 4).addRealFun 3).addRealFun 1).addRealFun 3

/-! ### Top-level atomic syntax builders and evaluation lemmas for `qpsExampleFO0` -/

private def qpsInVar {d : ℕ} (t : FO0IdxTerm qpsExampleExtSig d) :
    FO0Formula qpsExampleExtSig d :=
  .rel ⟨0, by decide⟩ fun _ => t

private def qpsInEq {d : ℕ} (t : FO0IdxTerm qpsExampleExtSig d) :
    FO0Formula qpsExampleExtSig d :=
  .rel ⟨1, by decide⟩ fun _ => t

private def qpsInBit {d : ℕ} (t : FO0IdxTerm qpsExampleExtSig d) :
    FO0Formula qpsExampleExtSig d :=
  .rel ⟨2, by decide⟩ fun _ => t

private def qpsRelC {d : ℕ} (a b c e : FO0IdxTerm qpsExampleExtSig d) :
    FO0Formula qpsExampleExtSig d :=
  .rel ⟨3, by decide⟩ (fun i => ![a, b, c, e] (Fin.cast (by decide) i))

private def qpsFCR {d : ℕ} (a b c e : FO0IdxTerm qpsExampleExtSig d) :
    FO0NumTerm qpsExampleExtSig d :=
  .app ⟨1, by decide⟩ (fun i => ![a, b, c, e] (Fin.cast (by decide) i))

private def qpsFCS {d : ℕ} (a b c : FO0IdxTerm qpsExampleExtSig d) :
    FO0NumTerm qpsExampleExtSig d :=
  .app ⟨2, by decide⟩ (fun i => ![a, b, c] (Fin.cast (by decide) i))

private def qpsFY {d : ℕ} (a : FO0IdxTerm qpsExampleExtSig d) :
    FO0NumTerm qpsExampleExtSig d :=
  .app ⟨3, by decide⟩ (fun i => ![a] (Fin.cast (by decide) i))

private def qpsFZ {d : ℕ} (a b c : FO0IdxTerm qpsExampleExtSig d) :
    FO0NumTerm qpsExampleExtSig d :=
  .app ⟨4, by decide⟩ (fun i => ![a, b, c] (Fin.cast (by decide) i))

private def qpsMkD (sys : QPSIntSystem)
    (CR : (Fin 4 → Fin (qpsDiscreteStructure sys).size) → ℝ)
    (CS : (Fin 3 → Fin (qpsDiscreteStructure sys).size) → ℝ)
    (Y : (Fin 1 → Fin (qpsDiscreteStructure sys).size) → ℝ)
    (Z : (Fin 3 → Fin (qpsDiscreteStructure sys).size) → ℝ) : RStructure qpsExampleExtSig :=
  ((((qpsDiscreteStructure sys).extendRealFun 4 CR).extendRealFun 3 CS).extendRealFun 1 Y
    ).extendRealFun 3 Z

private theorem eval_qpsInVar (sys : QPSIntSystem) (CR CS Y Z) {d : ℕ}
    (ρ : Fin d → Fin (qpsMkD sys CR CS Y Z).size) (t : FO0IdxTerm qpsExampleExtSig d) :
    (qpsInVar t).eval (qpsMkD sys CR CS Y Z) ρ ↔
      (t.eval (qpsMkD sys CR CS Y Z) ρ).val < sys.numVars :=
  Iff.rfl

private theorem eval_qpsInEq (sys : QPSIntSystem) (CR CS Y Z) {d : ℕ}
    (ρ : Fin d → Fin (qpsMkD sys CR CS Y Z).size) (t : FO0IdxTerm qpsExampleExtSig d) :
    (qpsInEq t).eval (qpsMkD sys CR CS Y Z) ρ ↔
      (t.eval (qpsMkD sys CR CS Y Z) ρ).val < sys.numEqs :=
  Iff.rfl

private theorem eval_qpsInBit (sys : QPSIntSystem) (CR CS Y Z) {d : ℕ}
    (ρ : Fin d → Fin (qpsMkD sys CR CS Y Z).size) (t : FO0IdxTerm qpsExampleExtSig d) :
    (qpsInBit t).eval (qpsMkD sys CR CS Y Z) ρ ↔
      (t.eval (qpsMkD sys CR CS Y Z) ρ).val < sys.bitWidth :=
  Iff.rfl

private theorem eval_qpsRelC (sys : QPSIntSystem) (CR CS Y Z) {d : ℕ}
    (ρ : Fin d → Fin (qpsMkD sys CR CS Y Z).size) (a b c e : FO0IdxTerm qpsExampleExtSig d) :
    (qpsRelC a b c e).eval (qpsMkD sys CR CS Y Z) ρ ↔
      if hi : (a.eval (qpsMkD sys CR CS Y Z) ρ).val < sys.numVars then
        if hj : (b.eval (qpsMkD sys CR CS Y Z) ρ).val < sys.numVars then
          if hk : (c.eval (qpsMkD sys CR CS Y Z) ρ).val < sys.numEqs then
            if (e.eval (qpsMkD sys CR CS Y Z) ρ).val = 0 then
              sys.coeffSign ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩ = true
            else if hlt : (e.eval (qpsMkD sys CR CS Y Z) ρ).val - 1 < sys.bitWidth then
              sys.coeffBit ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩ ⟨_, hlt⟩ = true
            else False
          else False
        else False
      else False :=
  Iff.rfl

private theorem eval_qpsFCR (sys : QPSIntSystem) (CR CS Y Z) {d : ℕ}
    (ρ : Fin d → Fin (qpsMkD sys CR CS Y Z).size) (a b c e : FO0IdxTerm qpsExampleExtSig d) :
    (qpsFCR a b c e).eval (qpsMkD sys CR CS Y Z) ρ =
      CR ![a.eval (qpsMkD sys CR CS Y Z) ρ, b.eval (qpsMkD sys CR CS Y Z) ρ,
           c.eval (qpsMkD sys CR CS Y Z) ρ, e.eval (qpsMkD sys CR CS Y Z) ρ] := by
  change CR (fun i : Fin 4 => ((![a, b, c, e] : Fin 4 → _) i).eval (qpsMkD sys CR CS Y Z) ρ) = _
  congr 1; funext i; fin_cases i <;> rfl

private theorem eval_qpsFCS (sys : QPSIntSystem) (CR CS Y Z) {d : ℕ}
    (ρ : Fin d → Fin (qpsMkD sys CR CS Y Z).size) (a b c : FO0IdxTerm qpsExampleExtSig d) :
    (qpsFCS a b c).eval (qpsMkD sys CR CS Y Z) ρ =
      CS ![a.eval (qpsMkD sys CR CS Y Z) ρ, b.eval (qpsMkD sys CR CS Y Z) ρ,
           c.eval (qpsMkD sys CR CS Y Z) ρ] := by
  change CS (fun i : Fin 3 => ((![a, b, c] : Fin 3 → _) i).eval (qpsMkD sys CR CS Y Z) ρ) = _
  congr 1; funext i; fin_cases i <;> rfl

private theorem eval_qpsFY (sys : QPSIntSystem) (CR CS Y Z) {d : ℕ}
    (ρ : Fin d → Fin (qpsMkD sys CR CS Y Z).size) (a : FO0IdxTerm qpsExampleExtSig d) :
    (qpsFY a).eval (qpsMkD sys CR CS Y Z) ρ = Y ![a.eval (qpsMkD sys CR CS Y Z) ρ] := by
  change Y (fun i : Fin 1 => ((![a] : Fin 1 → _) i).eval (qpsMkD sys CR CS Y Z) ρ) = _
  congr 1; funext i; fin_cases i; rfl

private theorem eval_qpsFZ (sys : QPSIntSystem) (CR CS Y Z) {d : ℕ}
    (ρ : Fin d → Fin (qpsMkD sys CR CS Y Z).size) (a b c : FO0IdxTerm qpsExampleExtSig d) :
    (qpsFZ a b c).eval (qpsMkD sys CR CS Y Z) ρ =
      Z ![a.eval (qpsMkD sys CR CS Y Z) ρ, b.eval (qpsMkD sys CR CS Y Z) ρ,
          c.eval (qpsMkD sys CR CS Y Z) ρ] := by
  change Z (fun i : Fin 3 => ((![a, b, c] : Fin 3 → _) i).eval (qpsMkD sys CR CS Y Z) ρ) = _
  congr 1; funext i; fin_cases i <;> rfl

/-- First-order matrix of the Section 3 `QPS⁰` Example sentence over `qpsExampleExtSig`,
describing:
1. Binary reconstruction of `C_ℝ(i, j, k, r)` from `C(i, j, k, r)` and signed value `C_signed`,
2. Homogenization coordinate `Y(0) = 1`,
3. Partial-sum recurrence for `Z(i, j, k)` accumulating `C_signed(i, j, k) * Y(i) * Y(j)` over
   all pairs `(i, j)` in lexicographic order, and final zero check `Z(n - 1, n - 1, k) = 0`. -/
def qpsExampleFO0 : FO0Formula qpsExampleExtSig 0 :=
  let ltRel : Fin qpsExampleExtSig.numRels := ⟨4, by decide⟩
  let hlt : qpsExampleExtSig.relArity ltRel = 2 := rfl
  -- (1) Sign at r = 0: C(i, j, k, 0) ↔ C_ℝ(i, j, k, 0) = 1, ¬C ↔ C_ℝ = -1
  let phiSign : FO0Formula qpsExampleExtSig 0 :=
    .forallVar (.forallVar (.forallVar (.forallVar
      (.imp (foIsMin ltRel hlt (.var 3))
        (.and
          (.imp (qpsRelC (.var 0) (.var 1) (.var 2) (.var 3))
            (.numEq (qpsFCR (.var 0) (.var 1) (.var 2) (.var 3)) (.rat 1)))
          (.imp (.not (qpsRelC (.var 0) (.var 1) (.var 2) (.var 3)))
            (.numEq (qpsFCR (.var 0) (.var 1) (.var 2) (.var 3)) (.rat (-1)))))))))
  -- (2) Highest bit (maximal r with inBit(r), successor r' has r' = r + 1):
  --     C_ℝ(i, j, k, r') = bit(i, j, k, r')
  let phiTopBit : FO0Formula qpsExampleExtSig 0 :=
    .forallVar (.forallVar (.forallVar (.forallVar (.forallVar
      (.imp (.and (.and (qpsInBit (.var 3))
              (.forallVar (.imp (foLt ltRel hlt (.var 3) (.var 5)) (.not (qpsInBit (.var 5))))))
            (foIsSucc ltRel hlt (.var 3) (.var 4)))
        (.and
          (.imp (qpsRelC (.var 0) (.var 1) (.var 2) (.var 4))
            (.numEq (qpsFCR (.var 0) (.var 1) (.var 2) (.var 4)) (.rat 1)))
          (.imp (.not (qpsRelC (.var 0) (.var 1) (.var 2) (.var 4)))
            (.numEq (qpsFCR (.var 0) (.var 1) (.var 2) (.var 4)) (.rat 0)))))))))
  -- (3) Recurrence for 1 ≤ r' < L (i.e. r' = r + 1 with inBit(r') so r' + 1 ≤ L):
  --     C_ℝ(i, j, k, r') = 2 * C_ℝ(i, j, k, r' + 1) + bit(i, j, k, r')
  let phiBitStep : FO0Formula qpsExampleExtSig 0 :=
    .forallVar (.forallVar (.forallVar (.forallVar (.forallVar
      (.imp (.and (.and (qpsInBit (.var 3)) (foIsSucc ltRel hlt (.var 3) (.var 4)))
              (.not (foIsMin ltRel hlt (.var 3))))
        (.and
          (.imp (qpsRelC (.var 0) (.var 1) (.var 2) (.var 3))
            (.numEq (qpsFCR (.var 0) (.var 1) (.var 2) (.var 3))
              (.add (.mul (.rat 2) (qpsFCR (.var 0) (.var 1) (.var 2) (.var 4))) (.rat 1))))
          (.imp (.not (qpsRelC (.var 0) (.var 1) (.var 2) (.var 3)))
            (.numEq (qpsFCR (.var 0) (.var 1) (.var 2) (.var 3))
              (.mul (.rat 2) (qpsFCR (.var 0) (.var 1) (.var 2) (.var 4)))))))))))
  -- (4) Signed coefficient: C_signed(i, j, k) = C_ℝ(i, j, k, 0) * C_ℝ(i, j, k, 1) (when L > 0)
  --     or 0 if no r satisfies inBit(r)
  let phiSigned : FO0Formula qpsExampleExtSig 0 :=
    .forallVar (.forallVar (.forallVar
      (.and
        (.forallVar (.forallVar
          (.imp (.and (foIsMin ltRel hlt (.var 3)) (foIsSucc ltRel hlt (.var 3) (.var 4)))
            (.and
              (.imp (qpsInBit (.var 3))
                (.numEq (qpsFCS (.var 0) (.var 1) (.var 2))
                  (.mul (qpsFCR (.var 0) (.var 1) (.var 2) (.var 3))
                    (qpsFCR (.var 0) (.var 1) (.var 2) (.var 4)))))
              (.imp (.not (qpsInBit (.var 3)))
                (.numEq (qpsFCS (.var 0) (.var 1) (.var 2)) (.rat 0)))))))
        (.imp (.not (.existsVar (qpsInBit (.var 3))))
          (.numEq (qpsFCS (.var 0) (.var 1) (.var 2)) (.rat 0))))))
  -- (5) Y(0) = 1 when 0 is inVar
  let phiY0 : FO0Formula qpsExampleExtSig 0 :=
    .forallVar (.imp (.and (foIsMin ltRel hlt (.var 0)) (qpsInVar (.var 0)))
      (.numEq (qpsFY (.var 0)) (.rat 1)))
  -- (6) Partial-sum base Z(0, 0, k) = C_signed(0, 0, k) * Y(0) * Y(0)
  let phiZBase : FO0Formula qpsExampleExtSig 0 :=
    .forallVar (.forallVar
      (.imp (foIsMin ltRel hlt (.var 0))
        (.numEq (qpsFZ (.var 0) (.var 0) (.var 1))
          (.mul (.mul (qpsFCS (.var 0) (.var 0) (.var 1)) (qpsFY (.var 0))) (qpsFY (.var 0))))))
  -- (7) Partial-sum step on A^2 in lex order:
  --     if (i', j') = succ_2(i, j), then Z(i', j', k) = Z(i, j, k) + term(i', j', k)
  --     where term = C_signed(i', j', k) * Y(i') * Y(j') if inVar(i') ∧ inVar(j'), else 0
  let phiZStep : FO0Formula qpsExampleExtSig 0 :=
    .forallVar (.forallVar (.forallVar (.forallVar (.forallVar
      (.imp (foTupleSucc ltRel hlt ![.var 0, .var 1] ![.var 2, .var 3])
        (.and
          (.imp (.and (qpsInVar (.var 2)) (qpsInVar (.var 3)))
            (.numEq (qpsFZ (.var 2) (.var 3) (.var 4))
              (.add (qpsFZ (.var 0) (.var 1) (.var 4))
                (.mul (.mul (qpsFCS (.var 2) (.var 3) (.var 4)) (qpsFY (.var 2)))
                  (qpsFY (.var 3))))))
          (.imp (.not (.and (qpsInVar (.var 2)) (qpsInVar (.var 3))))
            (.numEq (qpsFZ (.var 2) (.var 3) (.var 4)) (qpsFZ (.var 0) (.var 1) (.var 4))))))))))
  -- (8) Final zero check: for every k with inEq(k), at max element m of A, Z(m, m, k) = 0
  let phiZero : FO0Formula qpsExampleExtSig 0 :=
    .forallVar (.forallVar
      (.imp (.and (foIsMax ltRel hlt (.var 0)) (qpsInEq (.var 1)))
        (.numEq (qpsFZ (.var 0) (.var 0) (.var 1)) (.rat 0))))
  FO0Formula.bigAnd [phiSign, phiTopBit, phiBitStep, phiSigned, phiY0, phiZBase, phiZStep, phiZero]

/-- **Section 3 Example (`ESO^0` sentence for `QPS⁰`)**: existentially quantifies `C_ℝ`, `C_signed`,
`Y`, and `Z` around `qpsExampleFO0`. -/
@[expose] def qpsExampleESO0 : ESO0Formula qpsExampleSig :=
  .existsFun 4 (.existsFun 3 (.existsFun 1 (.existsFun 3 (.fo qpsExampleFO0))))

private theorem snoc_eq_ite {n : ℕ} {α : Type*} (p : Fin n → α) (x : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => α) p x i = if h : i.val < n then p ⟨i.val, h⟩ else x := by
  unfold Fin.snoc
  split_ifs with h
  · rfl
  · rfl

private theorem snoc1_0 {α : Type*} (a : α) : Fin.snoc (α := fun _ => α) Fin.elim0 a 0 = a := rfl

private theorem snoc2_0 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc Fin.elim0 a) b 0 = a := rfl

private theorem snoc2_1 {α : Type*} (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc Fin.elim0 a) b 1 = b := rfl

private theorem snoc4_0 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 0 = a := rfl

private theorem snoc4_1 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 1 = b := rfl

private theorem snoc4_2 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 2 = c := rfl

private theorem snoc4_3 {α : Type*} (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d 3 = d := rfl

private theorem snoc5_0 {α : Type*} (a b c d e : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e 0 =
      a := rfl

private theorem snoc5_1 {α : Type*} (a b c d e : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e 1 =
      b := rfl

private theorem snoc5_2 {α : Type*} (a b c d e : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e 2 =
      c := rfl

private theorem snoc5_3 {α : Type*} (a b c d e : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e 3 =
      d := rfl

private theorem snoc5_4 {α : Type*} (a b c d e : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c) d) e 4 =
      e := rfl

/-- **Correctness of the Section 3 `QPS⁰` `ESO^0` Example**: for every non-degenerate integer
quadratic system (`numVars > 0`), `qpsDiscreteStructure sys ⊨ qpsExampleESO0 ↔ sys.IsSolvable`. -/
theorem qpsExampleESO0_iff (sys : QPSIntSystem) (hn : 0 < sys.numVars) :
    qpsExampleESO0.eval (qpsDiscreteStructure sys) ↔ sys.IsSolvable := by
  set D0 := qpsDiscreteStructure sys
  set N := D0.size
  have hN_vars : sys.numVars ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_eqs : sys.numEqs ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_bits : sys.bitWidth + 1 ≤ N := le_max_right _ _
  have hN_pos : 0 < N := by omega
  have hNN_sub : ∀ k : ℕ, 0 < k → k * k - 1 = (k - 1) * k + (k - 1) := by
    intro k hk; cases k with | zero => omega | succ m => simp [Nat.add_mul, Nat.mul_add]
  have hOrdExt : ∀ CR CS Y Z,
      HasStdOrder (σ := qpsExampleExtSig) ⟨4, by decide⟩ rfl (qpsMkD sys CR CS Y Z) := by
    intro CR CS Y Z a b
    change (if (Fin.cast rfl ⟨0, by decide⟩).val = 0 then a else b).val <
      (if (Fin.cast rfl ⟨1, by decide⟩).val = 0 then a else b).val ↔ a.val < b.val
    simp
  -- Helper: exact double sum as base-`N` partial sum over `Fin (N * N)`.
  let termFn (cs : Fin N → Fin N → Fin N → ℝ) (y : Fin N → ℝ) (k : Fin N) (idx : ℕ) : ℝ :=
    if h : idx < N * N then
      let i := idx / N
      let j := idx % N
      if i < sys.numVars ∧ j < sys.numVars then
        cs ⟨i, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ ⟨j, Nat.mod_lt _ hN_pos⟩ k *
          y ⟨i, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩ *
          y ⟨j, Nat.mod_lt _ hN_pos⟩
      else 0
    else 0
  let psum (cs : Fin N → Fin N → Fin N → ℝ) (y : Fin N → ℝ) (k : Fin N) (idx : ℕ) : ℝ :=
    ∑ t ∈ Finset.range (idx + 1), termFn cs y k t
  have hpsum_total : ∀ (cs : Fin N → Fin N → Fin N → ℝ) (y : Fin N → ℝ) (k : Fin sys.numEqs),
      psum cs y ⟨k.val, lt_of_lt_of_le k.isLt hN_eqs⟩ (N * N - 1) =
        ∑ i : Fin sys.numVars, ∑ j : Fin sys.numVars,
          cs ⟨i.val, lt_of_lt_of_le i.isLt hN_vars⟩ ⟨j.val, lt_of_lt_of_le j.isLt hN_vars⟩
            ⟨k.val, lt_of_lt_of_le k.isLt hN_eqs⟩ *
          y ⟨i.val, lt_of_lt_of_le i.isLt hN_vars⟩ *
          y ⟨j.val, lt_of_lt_of_le j.isLt hN_vars⟩ := by
    intro cs y k
    have hsub1 : N * N - 1 + 1 = N * N := Nat.sub_add_cancel (Nat.mul_pos hN_pos hN_pos)
    dsimp only [psum]
    rw [hsub1, ← Fin.sum_univ_eq_sum_range]
    let e : Fin N × Fin N ≃ Fin (N * N) :=
      { toFun := fun p => ⟨p.1.val * N + p.2.val, by
          have : (p.1.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N p.1.isLt
          linarith [p.2.isLt]⟩
        invFun := fun idx => ⟨⟨idx.val / N, Nat.div_lt_of_lt_mul (by linarith [idx.isLt])⟩,
          ⟨idx.val % N, Nat.mod_lt _ hN_pos⟩⟩
        left_inv := fun p => by
          ext
          · simp only [Nat.mul_comm _ N, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt p.2.isLt,
            add_zero]
          · simp only [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
        right_inv := fun idx => by
          ext; dsimp only; rw [Nat.mul_comm, Nat.div_add_mod] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hsum_filter : ∀ (f : Fin N → ℝ),
        (∑ i : Fin N, if i.val < sys.numVars then f i else 0) =
          ∑ i : Fin sys.numVars, f ⟨i.val, lt_of_lt_of_le i.isLt hN_vars⟩ := by
      intro f
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_nbij (fun i : Fin sys.numVars => ⟨i.val, lt_of_lt_of_le i.isLt hN_vars⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hterm_e (i j : Fin N) :
        termFn cs y ⟨k.val, lt_of_lt_of_le k.isLt hN_eqs⟩ (e (i, j)).val =
          if i.val < sys.numVars then
            if j.val < sys.numVars then
              cs i j ⟨k.val, lt_of_lt_of_le k.isLt hN_eqs⟩ * y i * y j
            else 0
          else 0 := by
      have hdiv : (e (i, j)).val / N = i.val := by
        change (i.val * N + j.val) / N = i.val
        rw [Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (e (i, j)).val % N = j.val := by
        change (i.val * N + j.val) % N = j.val
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      dsimp only [termFn]
      simp only [(e (i, j)).isLt, ↓reduceDIte, hdiv, hmod]
      by_cases hi : i.val < sys.numVars <;> by_cases hj : j.val < sys.numVars <;> simp [hi, hj]
    calc ∑ p : Fin N, ∑ q : Fin N,
          termFn cs y ⟨k.val, lt_of_lt_of_le k.isLt hN_eqs⟩ (e (p, q)).val
        = ∑ p : Fin N, if p.val < sys.numVars then
            ∑ q : Fin N, if q.val < sys.numVars then
              cs p q ⟨k.val, lt_of_lt_of_le k.isLt hN_eqs⟩ * y p * y q else 0 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : p.val < sys.numVars
          · simp only [hp, ↓reduceIte]
            refine Finset.sum_congr rfl fun q _ => by simp [hterm_e, hp]
          · simp only [hp, ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => by simp [hterm_e, hp]
      _ = ∑ p : Fin sys.numVars, ∑ q : Fin N,
            if q.val < sys.numVars then
              cs ⟨p.val, lt_of_lt_of_le p.isLt hN_vars⟩ q
                ⟨k.val, lt_of_lt_of_le k.isLt hN_eqs⟩ *
              y ⟨p.val, lt_of_lt_of_le p.isLt hN_vars⟩ * y q else 0 := hsum_filter _
      _ = _ := Finset.sum_congr rfl fun p _ => hsum_filter _
  have hpsum_succ : ∀ cs y k idx, psum cs y k (idx + 1) =
    psum cs y k idx + termFn cs y k (idx + 1) :=
    fun _ _ _ _ => Finset.sum_range_succ _ _
  -- Bidirectional equivalence
  change (∃ (CR : (Fin 4 → Fin N) → ℝ) (CS : (Fin 3 → Fin N) → ℝ)
      (Y : (Fin 1 → Fin N) → ℝ) (Z : (Fin 3 → Fin N) → ℝ),
      qpsExampleFO0.eval (qpsMkD sys CR CS Y Z) Fin.elim0) ↔ sys.IsSolvable
  constructor
  · rintro ⟨CR, CS, Y, Z, hFO⟩
    set D := qpsMkD sys CR CS Y Z
    have hD_size : D.size = N := rfl
    have eInVar {d : ℕ} (ρ : Fin d → Fin D.size) (t : FO0IdxTerm qpsExampleExtSig d) :
        (qpsInVar t).eval D ρ ↔ (t.eval D ρ).val < sys.numVars :=
      eval_qpsInVar sys CR CS Y Z ρ t
    have eInEq {d : ℕ} (ρ : Fin d → Fin D.size) (t : FO0IdxTerm qpsExampleExtSig d) :
        (qpsInEq t).eval D ρ ↔ (t.eval D ρ).val < sys.numEqs :=
      eval_qpsInEq sys CR CS Y Z ρ t
    have eInBit {d : ℕ} (ρ : Fin d → Fin D.size) (t : FO0IdxTerm qpsExampleExtSig d) :
        (qpsInBit t).eval D ρ ↔ (t.eval D ρ).val < sys.bitWidth :=
      eval_qpsInBit sys CR CS Y Z ρ t
    have eRelC {d : ℕ} (ρ : Fin d → Fin D.size) (a b c e : FO0IdxTerm qpsExampleExtSig d) :
        (qpsRelC a b c e).eval D ρ ↔
          if hi : (a.eval D ρ).val < sys.numVars then
            if hj : (b.eval D ρ).val < sys.numVars then
              if hk : (c.eval D ρ).val < sys.numEqs then
                if (e.eval D ρ).val = 0 then sys.coeffSign ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩ = true
                else if hlt : (e.eval D ρ).val - 1 < sys.bitWidth then
                  sys.coeffBit ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩ ⟨_, hlt⟩ = true
                else False
              else False
            else False
          else False :=
      eval_qpsRelC sys CR CS Y Z ρ a b c e
    have eFCR {d : ℕ} (ρ : Fin d → Fin D.size) (a b c e : FO0IdxTerm qpsExampleExtSig d) :
        (qpsFCR a b c e).eval D ρ = CR ![a.eval D ρ, b.eval D ρ, c.eval D ρ, e.eval D ρ] :=
      eval_qpsFCR sys CR CS Y Z ρ a b c e
    have eFCS {d : ℕ} (ρ : Fin d → Fin D.size) (a b c : FO0IdxTerm qpsExampleExtSig d) :
        (qpsFCS a b c).eval D ρ = CS ![a.eval D ρ, b.eval D ρ, c.eval D ρ] :=
      eval_qpsFCS sys CR CS Y Z ρ a b c
    have eFY {d : ℕ} (ρ : Fin d → Fin D.size) (a : FO0IdxTerm qpsExampleExtSig d) :
        (qpsFY a).eval D ρ = Y ![a.eval D ρ] :=
      eval_qpsFY sys CR CS Y Z ρ a
    have eFZ {d : ℕ} (ρ : Fin d → Fin D.size) (a b c : FO0IdxTerm qpsExampleExtSig d) :
        (qpsFZ a b c).eval D ρ = Z ![a.eval D ρ, b.eval D ρ, c.eval D ρ] :=
      eval_qpsFZ sys CR CS Y Z ρ a b c
    simp only [qpsExampleFO0, FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, FO0Formula.eval_forallVar, FO0Formula.eval_and] at hFO
    obtain ⟨hSign, hTopBit, hBitStep, hSigned, hY0, hZBase, hZStep, hZero⟩ := hFO
    -- Extract Y(0) = 1
    have hx0 : Y ![⟨0, hN_pos⟩] = 1 := by
      have h0 := hY0 (⟨0, hN_pos⟩ : Fin D.size)
      rw [FO0Formula.eval_imp] at h0
      have hpre : (FO0Formula.and (foIsMin ⟨4, by decide⟩ rfl (.var 0))
          (qpsInVar (.var 0))).eval D
          (Fin.snoc Fin.elim0 (⟨0, hN_pos⟩ : Fin D.size)) := by
        refine ⟨(evalFO0_foIsMin (hOrdExt CR CS Y Z) _ _).mpr rfl, ?_⟩
        simpa [eInVar, snoc_eq_ite] using hn
      have hres := h0 hpre
      simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_rat, eFY, FO0IdxTerm.eval_var, snoc_eq_ite,
        Fin.isValue, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Rat.cast_one] at hres
      exact hres
    -- Extract C_signed(i, j, k) = sys.coeffReal i j k for valid i, j, k
    have hCS_eq : ∀ (i j : Fin sys.numVars) (k : Fin sys.numEqs),
        CS ![⟨i.val, lt_of_lt_of_le i.isLt hN_vars⟩, ⟨j.val, lt_of_lt_of_le j.isLt hN_vars⟩,
            ⟨k.val, lt_of_lt_of_le k.isLt hN_eqs⟩] = sys.coeffReal i j k := by
      intro i j k
      let i' : Fin D.size := ⟨i.val, lt_of_lt_of_le i.isLt hN_vars⟩
      let j' : Fin D.size := ⟨j.val, lt_of_lt_of_le j.isLt hN_vars⟩
      let k' : Fin D.size := ⟨k.val, lt_of_lt_of_le k.isLt hN_eqs⟩
      by_cases hL0 : sys.bitWidth = 0
      · have hno := (hSigned i' j' k').2
        rw [FO0Formula.eval_imp] at hno
        have hnotEx : ¬∃ r : Fin D.size,
            (qpsInBit (.var 3)).eval D
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i') j') k') r) := by
          rintro ⟨r, hr⟩
          rw [eInBit] at hr
          simp [snoc_eq_ite] at hr
          omega
        have hcs0 : CS ![i', j', k'] = 0 := by
          have hres := hno hnotEx
          simpa [eFCS, snoc_eq_ite] using hres
        change CS ![i', j', k'] = sys.coeffReal i j k
        rw [hcs0, QPSIntSystem.coeffReal, hL0]; simp [QPSIntSystem.coeffMag]
      · have hLpos : 0 < sys.bitWidth := Nat.pos_of_ne_zero hL0
        -- Sign at r = 0
        have hcr0 : CR ![i', j', k', ⟨0, hN_pos⟩] = if sys.coeffSign i j k then 1 else -1 := by
          have hs := hSign i' j' k' (⟨0, hN_pos⟩ : Fin D.size)
          rw [FO0Formula.eval_imp] at hs
          have hmin : (foIsMin ⟨4, by decide⟩ rfl (.var 3)).eval D
              (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i') j') k')
                (⟨0, hN_pos⟩ : Fin D.size)) :=
            (evalFO0_foIsMin (hOrdExt CR CS Y Z) _ _).mpr rfl
          obtain ⟨hsT, hsF⟩ := hs hmin
          rw [FO0Formula.eval_imp] at hsT hsF
          cases hsg : sys.coeffSign i j k
          · have hnotC : ¬(qpsRelC (.var 0) (.var 1) (.var 2) (.var 3)).eval D
                (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i') j') k')
                  (⟨0, hN_pos⟩ : Fin D.size)) := by
              rw [eRelC]
              simp [snoc_eq_ite, i', j', k', i.isLt, j.isLt, k.isLt, hsg]
            have hres := hsF hnotC
            simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_rat, eFCR, FO0IdxTerm.eval_var,
              snoc_eq_ite, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, lt_self_iff_false,
              ↓reduceDIte, Rat.cast_neg, Rat.cast_one] at hres
            exact hres
          · have hC : (qpsRelC (.var 0) (.var 1) (.var 2) (.var 3)).eval D
                (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i') j') k')
                  (⟨0, hN_pos⟩ : Fin D.size)) := by
              rw [eRelC]
              simp [snoc_eq_ite, i', j', k', i.isLt, j.isLt, k.isLt, hsg]
            have hres := hsT hC
            simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_rat, eFCR, FO0IdxTerm.eval_var,
              snoc_eq_ite, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, lt_self_iff_false,
              ↓reduceDIte, Rat.cast_one] at hres
            exact hres
        -- Downward induction on `d = bitWidth - 1 - t` for `1 ≤ t + 1 ≤ bitWidth`
        have hcr_bit : ∀ d (hd : d < sys.bitWidth),
            CR ![i', j', k', ⟨sys.bitWidth - d, by omega⟩] =
              (sys.coeffMag i j k (d + 1) : ℝ) := by
          intro d
          induction d with
          | zero =>
            intro _
            let ρTop : Fin 5 → Fin D.size :=
              Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i') j') k')
                (⟨sys.bitWidth - 1, by omega⟩ : Fin D.size))
                (⟨sys.bitWidth, by omega⟩ : Fin D.size)
            have htop := hTopBit i' j' k' (⟨sys.bitWidth - 1, by omega⟩ : Fin D.size)
              (⟨sys.bitWidth, by omega⟩ : Fin D.size)
            rw [FO0Formula.eval_imp] at htop
            have hpre : (FO0Formula.and
                (FO0Formula.and (qpsInBit (.var 3))
                  (.forallVar (.imp (foLt ⟨4, by decide⟩ rfl (.var 3) (.var 5))
                    (.not (qpsInBit (.var 5))))))
                (foIsSucc ⟨4, by decide⟩ rfl (.var 3) (.var 4))).eval D ρTop := by
              refine ⟨⟨?_, fun a => ?_⟩,
                (evalFO0_foIsSucc (hOrdExt CR CS Y Z) _ _ _).mpr ?_⟩
              · rw [eInBit]; simp [ρTop, snoc_eq_ite]; omega
              · rw [FO0Formula.eval_imp, evalFO0_foLt (hOrdExt CR CS Y Z)]
                simp [ρTop, eInBit, snoc_eq_ite]; omega
              · simp [ρTop, snoc_eq_ite]; omega
            obtain ⟨hT, hF⟩ := htop hpre
            rw [FO0Formula.eval_imp] at hT hF
            simp only [Nat.sub_zero, QPSIntSystem.coeffMag,
              show sys.bitWidth - 1 < sys.bitWidth by omega, ↓reduceDIte, mul_zero, zero_add]
            cases hb : sys.coeffBit i j k ⟨sys.bitWidth - 1, by omega⟩
            · have hnotC : ¬(qpsRelC (.var 0) (.var 1) (.var 2) (.var 4)).eval D ρTop := by
                rw [eRelC]; dsimp only [ρTop]
                simp only [FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2, snoc5_4]
                simp [i', j', k', i.isLt, j.isLt, k.isLt, show sys.bitWidth ≠ 0 by omega,
                  show sys.bitWidth - 1 < sys.bitWidth by omega, hb]
              have hres := hF hnotC
              simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_rat, eFCR, FO0IdxTerm.eval_var,
                snoc5_0, snoc5_1, snoc5_2, snoc5_4, Rat.cast_zero] at hres
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
              exact hres
            · have hC : (qpsRelC (.var 0) (.var 1) (.var 2) (.var 4)).eval D ρTop := by
                rw [eRelC]; dsimp only [ρTop]
                simp only [FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2, snoc5_4]
                simp [i', j', k', i.isLt, j.isLt, k.isLt, show sys.bitWidth ≠ 0 by omega,
                  show sys.bitWidth - 1 < sys.bitWidth by omega, hb]
              have hres := hT hC
              simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_rat, eFCR, FO0IdxTerm.eval_var,
                snoc5_0, snoc5_1, snoc5_2, snoc5_4, Rat.cast_one] at hres
              simp only [↓reduceIte, Nat.cast_one]
              exact hres
          | succ d ih =>
            intro hd
            let ρStep : Fin 5 → Fin D.size :=
              Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i') j') k')
                (⟨sys.bitWidth - (d + 1), by omega⟩ : Fin D.size))
                (⟨sys.bitWidth - d, by omega⟩ : Fin D.size)
            have hst := hBitStep i' j' k' (⟨sys.bitWidth - (d + 1), by omega⟩ : Fin D.size)
              (⟨sys.bitWidth - d, by omega⟩ : Fin D.size)
            rw [FO0Formula.eval_imp] at hst
            have hpre : (FO0Formula.and
                (FO0Formula.and (qpsInBit (.var 3))
                  (foIsSucc ⟨4, by decide⟩ rfl (.var 3) (.var 4)))
                (.not (foIsMin ⟨4, by decide⟩ rfl (.var 3)))).eval D ρStep := by
              refine ⟨⟨?_, (evalFO0_foIsSucc (hOrdExt CR CS Y Z) _ _ _).mpr ?_⟩, fun hm => ?_⟩
              · rw [eInBit]; simp [ρStep, snoc5_3]; omega
              · simp [ρStep, snoc5_3, snoc5_4]; omega
              · have h := (evalFO0_foIsMin (hOrdExt CR CS Y Z) _ _).mp hm
                simp [ρStep, snoc5_3] at h; omega
            obtain ⟨hT, hF⟩ := hst hpre
            rw [FO0Formula.eval_imp] at hT hF
            have hih := ih (by omega)
            have hidx : sys.bitWidth - (d + 1) - 1 = sys.bitWidth - (d + 1 + 1) := by omega
            have hlt : sys.bitWidth - (d + 1 + 1) < sys.bitWidth := by omega
            have hne0 : sys.bitWidth - (d + 1) ≠ 0 := by omega
            have hfin : (⟨sys.bitWidth - (d + 1) - 1, by omega⟩ : Fin sys.bitWidth) =
                ⟨sys.bitWidth - (d + 1 + 1), hlt⟩ := Fin.ext hidx
            have hcm : sys.coeffMag i j k (d + 1 + 1) =
                2 * sys.coeffMag i j k (d + 1) +
                  if sys.coeffBit i j k ⟨sys.bitWidth - (d + 1 + 1), hlt⟩ then 1 else 0 := by
              rw [QPSIntSystem.coeffMag]; simp only [hlt, ↓reduceDIte]
            rw [hcm]
            cases hb : sys.coeffBit i j k ⟨sys.bitWidth - (d + 1 + 1), hlt⟩
            · have hnotC : ¬(qpsRelC (.var 0) (.var 1) (.var 2) (.var 3)).eval D ρStep := by
                rw [eRelC]; dsimp only [ρStep]
                simp only [FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2, snoc5_3]
                simp [i', j', k', i.isLt, j.isLt, k.isLt, hne0,
                  show sys.bitWidth - (d + 1) - 1 < sys.bitWidth by omega, hfin, hb]
              have hval := hF hnotC
              simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_mul, FO0NumTerm.eval_rat, eFCR,
                FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2, snoc5_3, snoc5_4,
                Rat.cast_ofNat] at hval
              change CR ![i', j', k', ⟨sys.bitWidth - (d + 1), by omega⟩] =
                2 * CR ![i', j', k', ⟨sys.bitWidth - d, by omega⟩] at hval
              rw [hval, hih]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add,
                Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]; ring
            · have hC : (qpsRelC (.var 0) (.var 1) (.var 2) (.var 3)).eval D ρStep := by
                rw [eRelC]; dsimp only [ρStep]
                simp only [FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2, snoc5_3]
                simp [i', j', k', i.isLt, j.isLt, k.isLt, hne0,
                  show sys.bitWidth - (d + 1) - 1 < sys.bitWidth by omega, hfin, hb]
              have hval := hT hC
              simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_add, FO0NumTerm.eval_mul,
                FO0NumTerm.eval_rat, eFCR, FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2,
                snoc5_3, snoc5_4, Rat.cast_ofNat, Rat.cast_one] at hval
              change CR ![i', j', k', ⟨sys.bitWidth - (d + 1), by omega⟩] =
                2 * CR ![i', j', k', ⟨sys.bitWidth - d, by omega⟩] + 1 at hval
              rw [hval, hih]; simp only [↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
                Nat.cast_one]
        have hcr1 := hcr_bit (sys.bitWidth - 1) (by omega)
        have hsub1 : sys.bitWidth - (sys.bitWidth - 1) = 1 := by omega
        have hadd1 : sys.bitWidth - 1 + 1 = sys.bitWidth := by omega
        rw [hadd1] at hcr1
        have hcr1' : CR ![i', j', k', ⟨1, by omega⟩] =
            (sys.coeffMag i j k sys.bitWidth : ℝ) := by
          rw [← hcr1]; congr 1; funext idx; fin_cases idx <;> ext <;> simp [hsub1]
        let ρSgn : Fin 5 → Fin D.size :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 i') j') k')
            (⟨0, hN_pos⟩ : Fin D.size)) (⟨1, by omega⟩ : Fin D.size)
        have hs1 := (hSigned i' j' k').1 (⟨0, hN_pos⟩ : Fin D.size) (⟨1, by omega⟩ : Fin D.size)
        rw [FO0Formula.eval_imp] at hs1
        have hpre1 : (FO0Formula.and (foIsMin ⟨4, by decide⟩ rfl (.var 3))
            (foIsSucc ⟨4, by decide⟩ rfl (.var 3) (.var 4))).eval D ρSgn := by
          rw [FO0Formula.eval_and]
          exact ⟨(evalFO0_foIsMin (hOrdExt CR CS Y Z) _ _).mpr rfl,
            (evalFO0_foIsSucc (hOrdExt CR CS Y Z) _ _ _).mpr rfl⟩
        have hpos1 := (hs1 hpre1).1
        rw [FO0Formula.eval_imp] at hpos1
        have hin0 : (qpsInBit (.var 3)).eval D ρSgn := by
          simpa [ρSgn, eInBit, snoc5_3] using hLpos
        have hcsEq := hpos1 hin0
        simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_mul, eFCS, eFCR, FO0IdxTerm.eval_var,
          snoc5_0, snoc5_1, snoc5_2, snoc5_3, snoc5_4] at hcsEq
        change CS ![i', j', k'] = CR ![i', j', k', ⟨0, hN_pos⟩] * CR ![i', j', k', ⟨1, by omega⟩]
          at hcsEq
        change CS ![i', j', k'] = sys.coeffReal i j k
        rw [hcsEq, hcr0, hcr1', QPSIntSystem.coeffReal]
    -- Show by induction on `idx < N * N` that `Z(idx / N, idx % N, k) = psum ... idx`
    let csFn : Fin N → Fin N → Fin N → ℝ := fun a b c => CS ![a, b, c]
    let yFn : Fin N → ℝ := fun a => Y ![a]
    have hZ_eq : ∀ (k : Fin D.size) (idx : ℕ) (hidx : idx < N * N),
        Z ![⟨idx / N, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
            ⟨idx % N, Nat.mod_lt _ hN_pos⟩, k] = psum csFn yFn k idx := by
      intro k idx
      induction idx with
      | zero =>
        intro _
        have hzb := hZBase (⟨0, hN_pos⟩ : Fin D.size) k
        rw [FO0Formula.eval_imp] at hzb
        have h0 := hzb ((evalFO0_foIsMin (hOrdExt CR CS Y Z) _ _).mpr rfl)
        let z0 : Fin D.size := ⟨0, hN_pos⟩
        have h0' : Z ![z0, z0, k] = CS ![z0, z0, k] * Y ![z0] * Y ![z0] := by
          simpa [eFZ, eFCS, eFY, snoc_eq_ite, z0] using h0
        simp only [Nat.zero_div, Nat.zero_mod, psum, Nat.zero_add, Finset.range_one,
          Finset.sum_singleton, termFn, Nat.mul_pos hN_pos hN_pos, ↓reduceDIte, hn, and_self,
          ↓reduceIte, csFn, yFn]
        exact h0'
      | succ idx ih =>
        intro hidx
        have hprev : idx < N * N := by omega
        let a : Fin D.size := ⟨idx / N, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        let b : Fin D.size := ⟨idx % N, Nat.mod_lt _ hN_pos⟩
        let a' : Fin D.size := ⟨(idx + 1) / N, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        let b' : Fin D.size := ⟨(idx + 1) % N, Nat.mod_lt _ hN_pos⟩
        have hsucc : (foTupleSucc (σ := qpsExampleExtSig) ⟨4, by decide⟩ rfl
            ![.var 0, .var 1] ![.var 2, .var 3]).eval D
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) a') b') k) := by
          rw [evalFO0_foTupleSucc (hOrdExt CR CS Y Z)]
          have hv1 : tupleVal (fun i : Fin 2 =>
              ((![.var 0, .var 1] : Fin 2 → FO0IdxTerm qpsExampleExtSig 5) i).eval D
                (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) a') b') k)) =
              idx := by
            suffices h : idx % N + idx / N * N = idx by
              simpa [tupleVal_succ, tupleVal_zero, Fin.tail, snoc_eq_ite, a, b, hD_size] using h
            rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
          have hv2 : tupleVal (fun i : Fin 2 =>
              ((![.var 2, .var 3] : Fin 2 → FO0IdxTerm qpsExampleExtSig 5) i).eval D
                (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) a') b') k)) =
              idx + 1 := by
            suffices h : (idx + 1) % N + (idx + 1) / N * N = idx + 1 by
              simpa [tupleVal_succ, tupleVal_zero, Fin.tail, snoc_eq_ite, a', b', hD_size] using h
            rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
          rw [hv1, hv2]
        have hst := hZStep a b a' b' k
        rw [FO0Formula.eval_imp] at hst
        obtain ⟨hIn, hOut⟩ := hst hsucc
        rw [FO0Formula.eval_imp] at hIn hOut
        rw [hpsum_succ csFn yFn k idx, ← ih hprev]
        dsimp only [termFn]
        simp only [hidx, ↓reduceDIte]
        let ρZStep : Fin 5 → Fin D.size :=
          Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) a') b') k
        by_cases hvalid : a'.val < sys.numVars ∧ b'.val < sys.numVars
        · have hpre : (FO0Formula.and (qpsInVar (.var 2)) (qpsInVar (.var 3))).eval D ρZStep := by
            simpa [eInVar, ρZStep, snoc5_2, snoc5_3] using hvalid
          have hval := hIn hpre
          have hval' : Z ![a', b', k] = Z ![a, b, k] + CS ![a', b', k] * Y ![a'] * Y ![b'] := by
            simpa [eFZ, eFCS, eFY, snoc_eq_ite] using hval
          simp only [a', b'] at hvalid
          simp only [hvalid, csFn, yFn]
          exact hval'
        · have hpre : ¬(FO0Formula.and (qpsInVar (.var 2)) (qpsInVar (.var 3))).eval D ρZStep := by
            simpa [eInVar, ρZStep, snoc5_2, snoc5_3] using hvalid
          have hval := hOut hpre
          have hval' : Z ![a', b', k] = Z ![a, b, k] := by
            simpa [eFZ, snoc_eq_ite] using hval
          simp only [a', b'] at hvalid
          simp only [hvalid, ↓reduceIte, add_zero]
          exact hval'
    refine ⟨fun i => Y ![⟨i.val, lt_of_lt_of_le i.isLt hN_vars⟩], fun _ => hx0, fun k => ?_⟩
    let k' : Fin D.size := ⟨k.val, lt_of_lt_of_le k.isLt hN_eqs⟩
    have hzMax := hZero (⟨N - 1, by omega⟩ : Fin D.size) k'
    rw [FO0Formula.eval_imp] at hzMax
    have hpre : (FO0Formula.and (foIsMax ⟨4, by decide⟩ rfl (.var 0)) (qpsInEq (.var 1))).eval D
        (Fin.snoc (Fin.snoc Fin.elim0 (⟨N - 1, by omega⟩ : Fin D.size)) k') := by
      refine ⟨(evalFO0_foIsMax (hOrdExt CR CS Y Z) _ _).mpr (by
        have hN1 : N - 1 + 1 = D.size := by rw [hD_size]; omega
        simpa [snoc_eq_ite] using hN1), ?_⟩
      simp [eInEq, snoc_eq_ite, k']
    have hz0 : Z ![⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩, k'] = 0 := by
      have hres := hzMax hpre
      simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_rat, eFZ, FO0IdxTerm.eval_var, snoc_eq_ite,
        Fin.isValue, Fin.val_zero, Fin.val_one, lt_self_iff_false, ↓reduceDIte,
        Rat.cast_zero] at hres
      exact hres
    have hdivMax : (N * N - 1) / N = N - 1 := by
      rw [hNN_sub N hN_pos, Nat.mul_comm (N - 1) N, Nat.mul_add_div hN_pos,
        Nat.div_eq_of_lt (by omega : N - 1 < N), add_zero]
    have hmodMax : (N * N - 1) % N = N - 1 := by
      rw [hNN_sub N hN_pos, Nat.mul_comm (N - 1) N, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : N - 1 < N)]
    have hzm := hZ_eq k' (N * N - 1) (Nat.sub_lt (Nat.mul_pos hN_pos hN_pos) Nat.zero_lt_one)
    have hdivLt : (N * N - 1) / N < N := by rw [hdivMax]; omega
    have hmodLt : (N * N - 1) % N < N := by rw [hmodMax]; omega
    have hzeq : Z ![⟨(N * N - 1) / N, hdivLt⟩, ⟨(N * N - 1) % N, hmodLt⟩, k'] =
        Z ![⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩, k'] := by
      congr 1; funext idx; fin_cases idx <;> ext <;> simp [hdivMax, hmodMax]
    rw [hzeq, hz0] at hzm
    have htot := hpsum_total csFn yFn k
    have h0 : 0 = ∑ i : Fin sys.numVars, ∑ j : Fin sys.numVars,
        csFn ⟨i.val, lt_of_lt_of_le i.isLt hN_vars⟩ ⟨j.val, lt_of_lt_of_le j.isLt hN_vars⟩
          ⟨k.val, lt_of_lt_of_le k.isLt hN_eqs⟩ *
        yFn ⟨i.val, lt_of_lt_of_le i.isLt hN_vars⟩ *
        yFn ⟨j.val, lt_of_lt_of_le j.isLt hN_vars⟩ := hzm.trans htot
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans h0.symm
    simp only [csFn, yFn, hCS_eq i j k]
  · rintro ⟨x, hx0, hsol⟩
    let CR : (Fin 4 → Fin N) → ℝ := fun a =>
      if hi : (a 0).val < sys.numVars then
        if hj : (a 1).val < sys.numVars then
          if hk : (a 2).val < sys.numEqs then
            if (a 3).val = 0 then
              if sys.coeffSign ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩ then 1 else -1
            else if (a 3).val ≤ sys.bitWidth then
              (sys.coeffMag ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩ (sys.bitWidth + 1 - (a 3).val) : ℝ)
            else 0
          else if (a 3).val = 0 then -1 else 0
        else if (a 3).val = 0 then -1 else 0
      else if (a 3).val = 0 then -1 else 0
    let CS : (Fin 3 → Fin N) → ℝ := fun a =>
      if hi : (a 0).val < sys.numVars then
        if hj : (a 1).val < sys.numVars then
          if hk : (a 2).val < sys.numEqs then
            sys.coeffReal ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩
          else 0
        else 0
      else 0
    let Y : (Fin 1 → Fin N) → ℝ := fun a =>
      if h : (a 0).val < sys.numVars then x ⟨_, h⟩ else 0
    let csFn : Fin N → Fin N → Fin N → ℝ := fun a b c => CS ![a, b, c]
    let yFn : Fin N → ℝ := fun a => Y ![a]
    let Z : (Fin 3 → Fin N) → ℝ := fun a => psum csFn yFn (a 2) ((a 0).val * N + (a 1).val)
    refine ⟨CR, CS, Y, Z, ?_⟩
    set D := qpsMkD sys CR CS Y Z
    have hD_size : D.size = N := rfl
    have eInVar {d : ℕ} (ρ : Fin d → Fin D.size) (t : FO0IdxTerm qpsExampleExtSig d) :
        (qpsInVar t).eval D ρ ↔ (t.eval D ρ).val < sys.numVars :=
      eval_qpsInVar sys CR CS Y Z ρ t
    have eInEq {d : ℕ} (ρ : Fin d → Fin D.size) (t : FO0IdxTerm qpsExampleExtSig d) :
        (qpsInEq t).eval D ρ ↔ (t.eval D ρ).val < sys.numEqs :=
      eval_qpsInEq sys CR CS Y Z ρ t
    have eInBit {d : ℕ} (ρ : Fin d → Fin D.size) (t : FO0IdxTerm qpsExampleExtSig d) :
        (qpsInBit t).eval D ρ ↔ (t.eval D ρ).val < sys.bitWidth :=
      eval_qpsInBit sys CR CS Y Z ρ t
    have eRelC {d : ℕ} (ρ : Fin d → Fin D.size) (a b c e : FO0IdxTerm qpsExampleExtSig d) :
        (qpsRelC a b c e).eval D ρ ↔
          if hi : (a.eval D ρ).val < sys.numVars then
            if hj : (b.eval D ρ).val < sys.numVars then
              if hk : (c.eval D ρ).val < sys.numEqs then
                if (e.eval D ρ).val = 0 then sys.coeffSign ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩ = true
                else if hlt : (e.eval D ρ).val - 1 < sys.bitWidth then
                  sys.coeffBit ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩ ⟨_, hlt⟩ = true
                else False
              else False
            else False
          else False :=
      eval_qpsRelC sys CR CS Y Z ρ a b c e
    have eFCR {d : ℕ} (ρ : Fin d → Fin D.size) (a b c e : FO0IdxTerm qpsExampleExtSig d) :
        (qpsFCR a b c e).eval D ρ = CR ![a.eval D ρ, b.eval D ρ, c.eval D ρ, e.eval D ρ] :=
      eval_qpsFCR sys CR CS Y Z ρ a b c e
    have eFCS {d : ℕ} (ρ : Fin d → Fin D.size) (a b c : FO0IdxTerm qpsExampleExtSig d) :
        (qpsFCS a b c).eval D ρ = CS ![a.eval D ρ, b.eval D ρ, c.eval D ρ] :=
      eval_qpsFCS sys CR CS Y Z ρ a b c
    have eFY {d : ℕ} (ρ : Fin d → Fin D.size) (a : FO0IdxTerm qpsExampleExtSig d) :
        (qpsFY a).eval D ρ = Y ![a.eval D ρ] :=
      eval_qpsFY sys CR CS Y Z ρ a
    have eFZ {d : ℕ} (ρ : Fin d → Fin D.size) (a b c : FO0IdxTerm qpsExampleExtSig d) :
        (qpsFZ a b c).eval D ρ = Z ![a.eval D ρ, b.eval D ρ, c.eval D ρ] :=
      eval_qpsFZ sys CR CS Y Z ρ a b c
    have hCR_app (a b c e : Fin D.size) : CR ![a, b, c, e] =
        if hi : a.val < sys.numVars then
          if hj : b.val < sys.numVars then
            if hk : c.val < sys.numEqs then
              if e.val = 0 then
                if sys.coeffSign ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩ then 1 else -1
              else if e.val ≤ sys.bitWidth then
                (sys.coeffMag ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩ (sys.bitWidth + 1 - e.val) : ℝ)
              else 0
            else if e.val = 0 then -1 else 0
          else if e.val = 0 then -1 else 0
        else if e.val = 0 then -1 else 0 := rfl
    have hCS_app (a b c : Fin D.size) : CS ![a, b, c] =
        if hi : a.val < sys.numVars then
          if hj : b.val < sys.numVars then
            if hk : c.val < sys.numEqs then
              sys.coeffReal ⟨_, hi⟩ ⟨_, hj⟩ ⟨_, hk⟩
            else 0
          else 0
        else 0 := rfl
    have hY_app (a : Fin D.size) : Y ![a] = if h : a.val < sys.numVars then x ⟨a.val, h⟩ else 0 :=
      rfl
    have hZ_app (a b c : Fin D.size) : Z ![a, b, c] = psum csFn yFn c (a.val * N + b.val) := rfl
    change qpsExampleFO0.eval D Fin.elim0
    simp only [qpsExampleFO0, FO0Formula.eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- phiSign
      intro i j k r
      rw [FO0Formula.eval_imp]
      intro hmin
      have hr0 : r.val = 0 := by
        have h := (evalFO0_foIsMin (hOrdExt CR CS Y Z) _ _).mp hmin
        simpa [snoc4_3] using h
      refine ⟨?_, ?_⟩ <;> rw [FO0Formula.eval_imp] <;> intro hc
      · rw [eRelC] at hc
        simp only [FO0IdxTerm.eval_var, snoc4_0, snoc4_1, snoc4_2, snoc4_3, hr0, ↓reduceIte] at hc
        simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_rat, eFCR, FO0IdxTerm.eval_var, snoc4_0,
          snoc4_1, snoc4_2, snoc4_3, Rat.cast_one]
        by_cases hi : i.val < sys.numVars
        · by_cases hj : j.val < sys.numVars
          · by_cases hk : k.val < sys.numEqs
            · simp only [hi, hj, hk, ↓reduceDIte] at hc
              simp [CR, hi, hj, hk, hr0, hc]
            · simp only [hi, hj, hk, ↓reduceDIte] at hc
          · simp only [hi, hj, ↓reduceDIte] at hc
        · simp only [hi, ↓reduceDIte] at hc
      · change ¬(qpsRelC (.var 0) (.var 1) (.var 2) (.var 3)).eval D _ at hc
        rw [eRelC] at hc
        simp only [FO0IdxTerm.eval_var, snoc4_0, snoc4_1, snoc4_2, snoc4_3, hr0, ↓reduceIte] at hc
        simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_rat, eFCR, FO0IdxTerm.eval_var, snoc4_0,
          snoc4_1, snoc4_2, snoc4_3, Rat.cast_neg, Rat.cast_one]
        by_cases hi : i.val < sys.numVars
        · by_cases hj : j.val < sys.numVars
          · by_cases hk : k.val < sys.numEqs
            · simp only [hi, hj, hk, ↓reduceDIte] at hc
              simp [CR, hi, hj, hk, hr0, hc]
            · simp [CR, hi, hj, hk, hr0]
          · simp [CR, hi, hj, hr0]
        · simp [CR, hi, hr0]
    · -- phiTopBit
      intro i j k r r'
      rw [FO0Formula.eval_imp]
      rintro ⟨⟨hr_in, hmax_in⟩, hsucc⟩
      have hr_lt : r.val < sys.bitWidth := by
        simpa [eInBit, snoc5_3] using hr_in
      have hr_top : r.val + 1 = sys.bitWidth := by
        by_contra hne
        have hlt : r.val + 1 < sys.bitWidth := by omega
        have hno := hmax_in (⟨r.val + 1, by omega⟩ : Fin D.size)
        rw [FO0Formula.eval_imp, evalFO0_foLt (hOrdExt CR CS Y Z)] at hno
        exact hno (by simp [snoc_eq_ite])
          (by simpa [eInBit, snoc_eq_ite] using hlt)
      have hr'_eq : r'.val = sys.bitWidth := by
        have h := (evalFO0_foIsSucc (hOrdExt CR CS Y Z) _ _ _).mp hsucc
        simp [snoc5_3, snoc5_4] at h; omega
      have hbw_ne : sys.bitWidth ≠ 0 := by omega
      have hbw_lt : sys.bitWidth - 1 < sys.bitWidth := by omega
      refine ⟨?_, ?_⟩ <;> rw [FO0Formula.eval_imp] <;> intro hc
      · rw [eRelC] at hc
        simp only [FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2, snoc5_4] at hc
        simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_rat, eFCR, FO0IdxTerm.eval_var, snoc5_0,
          snoc5_1, snoc5_2, snoc5_4, Rat.cast_one]
        by_cases hi : i.val < sys.numVars
        · by_cases hj : j.val < sys.numVars
          · by_cases hk : k.val < sys.numEqs
            · simp only [hi, hj, hk, ↓reduceDIte, hr'_eq, hbw_ne, hbw_lt, ↓reduceIte] at hc
              simp [CR, hi, hj, hk, hr'_eq, hbw_ne, QPSIntSystem.coeffMag, hbw_lt, hc]
            · simp only [hi, hj, hk, ↓reduceDIte] at hc
          · simp only [hi, hj, ↓reduceDIte] at hc
        · simp only [hi, ↓reduceDIte] at hc
      · change ¬(qpsRelC (.var 0) (.var 1) (.var 2) (.var 4)).eval D _ at hc
        rw [eRelC] at hc
        simp only [FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2, snoc5_4] at hc
        simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_rat, eFCR, FO0IdxTerm.eval_var, snoc5_0,
          snoc5_1, snoc5_2, snoc5_4, Rat.cast_zero]
        by_cases hi : i.val < sys.numVars
        · by_cases hj : j.val < sys.numVars
          · by_cases hk : k.val < sys.numEqs
            · simp only [hi, hj, hk, ↓reduceDIte, hr'_eq, hbw_ne, hbw_lt, ↓reduceIte] at hc
              simp [CR, hi, hj, hk, hr'_eq, hbw_ne, QPSIntSystem.coeffMag, hbw_lt, hc]
            · simp [CR, hi, hj, hk, hr'_eq, hbw_ne]
          · simp [CR, hi, hj, hr'_eq, hbw_ne]
        · simp [CR, hi, hr'_eq, hbw_ne]
    · -- phiBitStep
      intro i j k r r'
      rw [FO0Formula.eval_imp]
      rintro ⟨⟨hr_in, hsucc⟩, hnotMin⟩
      have hr_lt : r.val < sys.bitWidth := by
        simpa [eInBit, snoc5_3] using hr_in
      have hr'_eq : r'.val = r.val + 1 := by
        have h := (evalFO0_foIsSucc (hOrdExt CR CS Y Z) _ _ _).mp hsucc
        simpa [snoc5_3, snoc5_4] using h
      have hr_ne0 : r.val ≠ 0 := fun h0 =>
        hnotMin ((evalFO0_foIsMin (hOrdExt CR CS Y Z) _ _).mpr
          (by simpa [snoc5_3] using h0))
      have hr1_ne0 : r.val + 1 ≠ 0 := by omega
      have hrm1_lt : r.val - 1 < sys.bitWidth := by omega
      have hr_le : r.val ≤ sys.bitWidth := by omega
      have hr1_le : r.val + 1 ≤ sys.bitWidth := by omega
      have hsub : sys.bitWidth + 1 - r.val = (sys.bitWidth + 1 - (r.val + 1)) + 1 := by omega
      have hidx_eq : sys.bitWidth - (sys.bitWidth + 1 - (r.val + 1) + 1) = r.val - 1 := by omega
      refine ⟨?_, ?_⟩ <;> rw [FO0Formula.eval_imp] <;> intro hc
      · rw [eRelC] at hc
        simp only [FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2, snoc5_3] at hc
        simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_add, FO0NumTerm.eval_mul,
          FO0NumTerm.eval_rat, eFCR, FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2, snoc5_3,
          snoc5_4, Rat.cast_ofNat, Rat.cast_one]
        by_cases hi : i.val < sys.numVars
        · by_cases hj : j.val < sys.numVars
          · by_cases hk : k.val < sys.numEqs
            · simp only [hi, hj, hk, ↓reduceDIte, hr_ne0, hrm1_lt, ↓reduceIte] at hc
              simp only [CR, Matrix.cons_val, hi, hj, hk, ↓reduceDIte, hr_ne0, hr'_eq, hr1_ne0,
                hr_le, hr1_le, ↓reduceIte]
              rw [hsub]
              simp only [QPSIntSystem.coeffMag, hidx_eq, hrm1_lt, ↓reduceDIte, hc]
              push_cast; ring
            · simp only [hi, hj, hk, ↓reduceDIte] at hc
          · simp only [hi, hj, ↓reduceDIte] at hc
        · simp only [hi, ↓reduceDIte] at hc
      · change ¬(qpsRelC (.var 0) (.var 1) (.var 2) (.var 3)).eval D _ at hc
        rw [eRelC] at hc
        simp only [FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2, snoc5_3] at hc
        simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_mul, FO0NumTerm.eval_rat, eFCR,
          FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2, snoc5_3, snoc5_4, Rat.cast_ofNat]
        by_cases hi : i.val < sys.numVars
        · by_cases hj : j.val < sys.numVars
          · by_cases hk : k.val < sys.numEqs
            · simp only [hi, hj, hk, ↓reduceDIte, hr_ne0, hrm1_lt, ↓reduceIte] at hc
              simp only [CR, Matrix.cons_val, hi, hj, hk, ↓reduceDIte, hr_ne0, hr'_eq, hr1_ne0,
                hr_le, hr1_le, ↓reduceIte]
              rw [hsub]
              simp only [QPSIntSystem.coeffMag, hidx_eq, hrm1_lt, ↓reduceDIte,
                Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
              push_cast; ring
            · simp [CR, hi, hj, hk, hr_ne0, hr'_eq]
          · simp [CR, hi, hj, hr_ne0, hr'_eq]
        · simp [CR, hi, hr_ne0, hr'_eq]
    · -- phiSigned
      intro i j k
      refine ⟨fun r r' => ?_, ?_⟩
      · rw [FO0Formula.eval_imp]
        rintro ⟨hmin, hsucc⟩
        have hr0 : r.val = 0 := by
          have h := (evalFO0_foIsMin (hOrdExt CR CS Y Z) _ _).mp hmin
          simpa [snoc5_3] using h
        have hr1 : r'.val = 1 := by
          have h := (evalFO0_foIsSucc (hOrdExt CR CS Y Z) _ _ _).mp hsucc
          simp [snoc5_3, snoc5_4] at h; omega
        refine ⟨?_, ?_⟩ <;> rw [FO0Formula.eval_imp] <;> intro hbit
        · have hLpos : 0 < sys.bitWidth := by
            rw [eInBit] at hbit
            simpa [snoc5_3, hr0] using hbit
          simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_mul, eFCS, eFCR, FO0IdxTerm.eval_var,
            snoc5_0, snoc5_1, snoc5_2, snoc5_3, snoc5_4, hCS_app, hCR_app]
          by_cases hi : i.val < sys.numVars <;> by_cases hj : j.val < sys.numVars <;>
            by_cases hk : k.val < sys.numEqs <;>
            simp [hi, hj, hk, hr0, hr1, show 1 ≤ sys.bitWidth by omega, QPSIntSystem.coeffReal]
        · have hL0 : sys.bitWidth = 0 := by
            have : ¬(0 < sys.bitWidth) := by
              change ¬(qpsInBit (.var 3)).eval D _ at hbit
              rw [eInBit] at hbit
              simpa [snoc5_3, hr0] using hbit
            omega
          simp [eFCS, snoc5_1, snoc5_2, CS, QPSIntSystem.coeffReal, hL0]
      · rw [FO0Formula.eval_imp]
        intro hno
        have hL0 : sys.bitWidth = 0 := by
          by_contra hne
          exact hno ⟨(⟨0, hN_pos⟩ : Fin D.size), by
            rw [eInBit]; simp [snoc4_3]; omega⟩
        simp [eFCS, snoc_eq_ite, CS, QPSIntSystem.coeffReal, hL0]
    · -- phiY0
      intro i
      rw [FO0Formula.eval_imp]
      rintro ⟨hmin, _⟩
      have hi0 : i.val = 0 := by
        have h := (evalFO0_foIsMin (hOrdExt CR CS Y Z) _ _).mp hmin
        simp only [FO0IdxTerm.eval_var, snoc1_0] at h
        exact h
      simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_rat, eFY, FO0IdxTerm.eval_var, snoc1_0,
        hY_app, hi0, hn, ↓reduceDIte, Rat.cast_one]
      exact hx0 hn
    · -- phiZBase
      intro i k
      rw [FO0Formula.eval_imp]
      intro hmin
      have hi0 : i.val = 0 := by
        have h := (evalFO0_foIsMin (hOrdExt CR CS Y Z) _ _).mp hmin
        simp only [FO0IdxTerm.eval_var, snoc2_0] at h
        exact h
      simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_mul, eFZ, eFCS, eFY, FO0IdxTerm.eval_var,
        snoc2_0, snoc2_1, hZ_app, hi0, zero_mul, add_zero, psum, Nat.zero_add, Finset.range_one,
        Finset.sum_singleton, termFn, Nat.mul_pos hN_pos hN_pos, ↓reduceDIte, Nat.zero_div,
        Nat.zero_mod, hn, and_self, ↓reduceIte, csFn, yFn]
      have hiEq : i = ⟨0, hN_pos⟩ := Fin.ext hi0
      rw [hiEq]
      rfl
    · -- phiZStep
      intro i j i' j' k
      rw [FO0Formula.eval_imp]
      intro hsucc
      have hval := (evalFO0_foTupleSucc (hOrdExt CR CS Y Z) _ _ _).mp hsucc
      simp only [tupleVal_succ, tupleVal_zero, Fin.tail, Fin.succ_zero_eq_one, FO0IdxTerm.eval_var,
        snoc5_0, snoc5_1, snoc5_2, snoc5_3, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.pow_zero, Nat.pow_one, mul_one, zero_add] at hval
      have hidxEq : i'.val * N + j'.val = i.val * N + j.val + 1 := by
        change j'.val + i'.val * N = j.val + i.val * N + 1 at hval; omega
      have hi'_lt : i'.val < N := i'.isLt
      have hj'_lt : j'.val < N := j'.isLt
      have hlt : i'.val * N + j'.val < N * N := by
        have : (i'.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N hi'_lt
        linarith
      have hdiv : (i'.val * N + j'.val) / N = i'.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hj'_lt, add_zero]
      have hmod : (i'.val * N + j'.val) % N = j'.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj'_lt]
      refine ⟨?_, ?_⟩ <;> rw [FO0Formula.eval_imp] <;> intro hcond
      · have hvalid : i'.val < sys.numVars ∧ j'.val < sys.numVars := by
          simpa [eInVar, snoc5_2, snoc5_3] using hcond
        simp only [FO0Formula.eval_numEq, FO0NumTerm.eval_add, FO0NumTerm.eval_mul, eFZ, eFCS, eFY,
          FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2, snoc5_3, snoc5_4, hZ_app]
        rw [hidxEq, hpsum_succ csFn yFn k (i.val * N + j.val)]; dsimp only [termFn]
        simp only [← hidxEq, hlt, ↓reduceDIte, hdiv, hmod, hvalid, and_self, ↓reduceIte, csFn, yFn]
        rfl
      · have hvalid : ¬(i'.val < sys.numVars ∧ j'.val < sys.numVars) := by
          intro hv
          exact hcond (by simpa [eInVar, snoc5_2, snoc5_3] using hv)
        simp only [FO0Formula.eval_numEq, eFZ, FO0IdxTerm.eval_var, snoc5_0, snoc5_1, snoc5_2,
          snoc5_3, snoc5_4, hZ_app]
        rw [hidxEq, hpsum_succ csFn yFn k (i.val * N + j.val)]; dsimp only [termFn]
        simp only [← hidxEq, hlt, ↓reduceDIte, hdiv, hmod, hvalid, ↓reduceIte, add_zero]
    · -- phiZero
      intro m k
      rw [FO0Formula.eval_imp]
      rintro ⟨hmax, hk_in⟩
      have hm : m.val + 1 = N := by
        have h : m.val + 1 = D.size := by
          simpa [snoc_eq_ite] using
            (evalFO0_foIsMax (hOrdExt CR CS Y Z) _ _).mp hmax
        exact h.trans hD_size
      have hk_lt : k.val < sys.numEqs := by
        simpa [eInEq, snoc_eq_ite] using hk_in
      have hidxMax : m.val * N + m.val = N * N - 1 := by
        have hm' : m.val = N - 1 := by omega
        rw [hm', hNN_sub N hN_pos]
      suffices h0 : psum csFn yFn k (N * N - 1) = 0 by
        simpa [eFZ, snoc_eq_ite, Z, hidxMax] using h0
      have htot := hpsum_total csFn yFn ⟨k.val, hk_lt⟩
      have hkEq : (⟨k.val, lt_of_lt_of_le hk_lt hN_eqs⟩ : Fin N) = k := Fin.ext rfl
      rw [hkEq] at htot
      rw [htot, ← hsol ⟨k.val, hk_lt⟩]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [csFn, yFn, CS, Y, i.isLt, j.isLt, hk_lt]

end Papers.arxiv_2502_00680
