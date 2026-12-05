module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "On the Hardness
   of Order Finding and Equivalence Testing for ROABPs", arXiv:2509.13238,
   https://arxiv.org/abs/2509.13238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Papers.arxiv_2509_13238.BinaryEdgePoly
public import Papers.arxiv_2509_13238.WallHardness

import CslibFrontier.Computability.Circuit.Balanced
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log

/-!
# Inapproximability of ROABP Order-Finding (Section 3, Theorem 3.2)

This module formalizes Problem 1.1 (`intro.tex:20-22`), Problem 1.2 (`intro.tex:24-27`), and
Theorem 3.2 (`\label{thm:inapproximability}`, `inapprox.tex:9-16`, `intro.tex:39-46`) of
`arXiv:2509.13238`: for every constant `α ≥ 1`, distinguishing whether an arithmetic circuit of
degree at most `d` (with `n, d` in unary and `w` in binary) has an ROABP of width `≤ w` versus
every ROABP having width `> α * w` is `NP`-hard over every field `F`, unconditionally under
standard Lean axioms.

## Main definitions

* `Papers.arxiv_2509_13238.CktROWidthInstance`, `encCktROWidth`, `CktROWidth`, `CktROWidthInt`,
  `GapCktROWidth`, `GapCktROWidthInt`: circuit ROABP order-finding and its `α`-gap promise version.

## Main results

* `Papers.arxiv_2509_13238.GapCktROWidth_npHard`, `GapCktROWidthInt_npHard`: Theorem 3.2.
* `Papers.arxiv_2509_13238.CktROWidth_npHard`, `CktROWidthInt_npHard`: Problem 1.1 NP-hardness.
-/

public section

namespace Papers.arxiv_2509_13238

open MvPolynomial Finset Cslib.Circuits Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Circuit Order-Finding and Promise-Problem Inapproximability (Theorem 3.2) -/

section CktROWidthProblems

/-- An instance of circuit ROABP order-finding (`intro.tex:20-27`, `inapprox.tex:9-15`):
number of variables `numVars` and degree bound `degBound` in unary, an arithmetic circuit
computing a `numVars`-variate polynomial, and a binary width threshold `widthBound`. -/
structure CktROWidthInstance (R : Type) where
  /-- Number of variables `n` (encoded in unary inside `encCircuit`). -/
  numVars : ℕ
  /-- Upper bound `d` on the total degree of the polynomial (encoded in unary). -/
  degBound : ℕ
  /-- Arithmetic circuit over `R` computing `f ∈ F[x_1, …, x_n]`. -/
  circuit : Circuit (arithSignature R) numVars 1
  /-- Binary ROABP width threshold `w`. -/
  widthBound : ℕ

/-- Encoding of `CktROWidthInstance R`: `degBound` in unary, `(numVars, circuit)` via
`Circuit.encCircuit` (`numVars` in unary), and `widthBound` in binary. -/
def encCktROWidth {R : Type} (encR : R ↪ List Bool) : CktROWidthInstance R ↪ List Bool :=
  let equiv : CktROWidthInstance R ≃ ℕ × ((Σ n, Circuit (arithSignature R) n 1) × ℕ) :=
    { toFun := fun x => (x.degBound, (⟨x.numVars, x.circuit⟩, x.widthBound))
      invFun := fun t => ⟨t.2.1.1, t.1, t.2.1.2, t.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  equiv.toEmbedding.trans
    (encPair encUnary (encPair (Circuit.encCircuit (ArithOp.encoding encR) 1) encNat))

/-- Multivariate polynomial over `F` computed by an `R`-coefficient arithmetic circuit via a
coefficient map `cast : R → F`. -/
noncomputable def CktROWidthInstance.evalMvPolyWith {R : Type} {F : Type*} [CommSemiring F]
    (cast : R → F) (x : CktROWidthInstance R) : MvPolynomial (Fin x.numVars) F :=
  (x.circuit.eval (arithInterpretationWith R (MvPolynomial.C ∘ cast)) MvPolynomial.X) 0

/-- Polynomial computed by an `F`-coefficient arithmetic circuit. -/
noncomputable abbrev CktROWidthInstance.evalMvPoly {F : Type} [Field F]
    (x : CktROWidthInstance F) : MvPolynomial (Fin x.numVars) F :=
  x.evalMvPolyWith id

/-- Polynomial over an arbitrary field `F` computed by a `ℤ`-coefficient arithmetic circuit. -/
noncomputable abbrev CktROWidthInstance.evalMvPolyOver (F : Type*) [Field F]
    (x : CktROWidthInstance ℤ) : MvPolynomial (Fin x.numVars) F :=
  x.evalMvPolyWith Int.cast

/-- Exact decision problem **`CktROWidth`** (Problem 1.1, `intro.tex:20-22`) over an encodable
field `F`. -/
def CktROWidth (F : Type) [Field F] : Set (CktROWidthInstance F) :=
  { x | x.evalMvPoly.totalDegree ≤ x.degBound ∧
      ∃ R : ROABP F x.numVars, R.evalPoly = x.evalMvPoly ∧ R.width ≤ x.widthBound }

/-- Exact decision problem **`CktROWidth`** with `ℤ`-coefficient circuits over an arbitrary field
`F`. -/
def CktROWidthInt (F : Type*) [Field F] : Set (CktROWidthInstance ℤ) :=
  { x | (x.evalMvPolyOver F).totalDegree ≤ x.degBound ∧
      ∃ R : ROABP F x.numVars, R.evalPoly = x.evalMvPolyOver F ∧ R.width ≤ x.widthBound }

theorem mem_CktROWidthInt {F : Type*} [Field F] {x : CktROWidthInstance ℤ} :
    x ∈ CktROWidthInt F ↔
      (x.evalMvPolyOver F).totalDegree ≤ x.degBound ∧
        ∃ R : ROABP F x.numVars, R.evalPoly = x.evalMvPolyOver F ∧ R.width ≤ x.widthBound := by
  rfl

/-- The `α`-gap promise problem for **`CktROWidth`** (Theorem 3.2, `inapprox.tex:9-16`,
`intro.tex:39-46`) over an encodable field
`F`: YES instances have total degree `≤ d` and an ROABP of width `≤ w`, while NO instances have
total degree `≤ d` and every ROABP has width `> α * w`. -/
def GapCktROWidth (F : Type) [Field F] (α : ℝ) (hα : 1 ≤ α) :
    PromiseProblem (CktROWidthInstance F) where
  yes := { x | x.evalMvPoly.totalDegree ≤ x.degBound ∧
      ∃ R : ROABP F x.numVars, R.evalPoly = x.evalMvPoly ∧ R.width ≤ x.widthBound }
  no := { x | x.evalMvPoly.totalDegree ≤ x.degBound ∧
      ∀ R : ROABP F x.numVars, R.evalPoly = x.evalMvPoly →
        α * (x.widthBound : ℝ) < (R.width : ℝ) }
  disjoint := Set.disjoint_left.mpr fun x ⟨_, R, hR, hRw⟩ ⟨_, hno⟩ => by
    have hlt := hno R hR
    have h1 : (R.width : ℝ) ≤ (x.widthBound : ℝ) := Nat.cast_le.mpr hRw
    have h2 : (x.widthBound : ℝ) ≤ α * (x.widthBound : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) hα
    linarith

/-- The `α`-gap promise problem for **`CktROWidth`** with `ℤ`-coefficient circuits over an
arbitrary field `F : Type*`. -/
def GapCktROWidthInt (F : Type*) [Field F] (α : ℝ) (hα : 1 ≤ α) :
    PromiseProblem (CktROWidthInstance ℤ) where
  yes := { x | (x.evalMvPolyOver F).totalDegree ≤ x.degBound ∧
      ∃ R : ROABP F x.numVars, R.evalPoly = x.evalMvPolyOver F ∧ R.width ≤ x.widthBound }
  no := { x | (x.evalMvPolyOver F).totalDegree ≤ x.degBound ∧
      ∀ R : ROABP F x.numVars, R.evalPoly = x.evalMvPolyOver F →
        α * (x.widthBound : ℝ) < (R.width : ℝ) }
  disjoint := Set.disjoint_left.mpr fun x ⟨_, R, hR, hRw⟩ ⟨_, hno⟩ => by
    have hlt := hno R hR
    have h1 : (R.width : ℝ) ≤ (x.widthBound : ℝ) := Nat.cast_le.mpr hRw
    have h2 : (x.widthBound : ℝ) ≤ α * (x.widthBound : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) hα
    linarith

theorem mem_GapCktROWidthInt_yes {F : Type*} [Field F] {α : ℝ} {hα : 1 ≤ α}
    {x : CktROWidthInstance ℤ} :
    x ∈ (GapCktROWidthInt F α hα).yes ↔
      (x.evalMvPolyOver F).totalDegree ≤ x.degBound ∧
        ∃ R : ROABP F x.numVars, R.evalPoly = x.evalMvPolyOver F ∧ R.width ≤ x.widthBound := by
  rfl

theorem mem_GapCktROWidthInt_no {F : Type*} [Field F] {α : ℝ} {hα : 1 ≤ α}
    {x : CktROWidthInstance ℤ} :
    x ∈ (GapCktROWidthInt F α hα).no ↔
      (x.evalMvPolyOver F).totalDegree ≤ x.degBound ∧
        ∀ R : ROABP F x.numVars, R.evalPoly = x.evalMvPolyOver F →
          α * (x.widthBound : ℝ) < (R.width : ℝ) := by
  rfl

end CktROWidthProblems

/-! ### Polynomial-Time Arithmetic Circuit Construction & Proof of Theorem 3.2 -/

namespace InapproxReduction

/-- Fixed 2-input multiplication gate circuit over `arithSignature R`. -/
def mulGate (R : Type) : Circuit (arithSignature R) 2 1 :=
  Circuit.oneGate ArithOp.mul id

/-- Fixed 2-input addition gate circuit over `arithSignature R`. -/
def addGate (R : Type) : Circuit (arithSignature R) 2 1 :=
  Circuit.oneGate ArithOp.add id

/-- Constant `oneR` circuit on `n` inputs over `arithSignature R`. -/
def constOneCircuit (R : Type) (oneR : R) (n : ℕ) : Circuit (arithSignature R) n 1 :=
  Circuit.oneGate (ArithOp.const oneR) Fin.elim0

/-- Multiply two 1-output circuits on `n` inputs. -/
def mulCirc {R : Type} {n : ℕ} (c d : Circuit (arithSignature R) n 1) :
    Circuit (arithSignature R) n 1 :=
  (mulGate R).comp (c.append d)

/-- Add two 1-output circuits on `n` inputs. -/
def addCirc {R : Type} {n : ℕ} (c d : Circuit (arithSignature R) n 1) :
    Circuit (arithSignature R) n 1 :=
  (addGate R).comp (c.append d)

/-- Fixed 1-input circuit computing `x ↦ x ^ e` by repeated squaring (`O(log e)` gates). -/
def powCircuit (R : Type) (oneR : R) : ℕ → Circuit (arithSignature R) 1 1
  | 0 => constOneCircuit R oneR 1
  | 1 => Circuit.id (arithSignature R) 1
  | e + 2 =>
    let half := powCircuit R oneR ((e + 2) / 2)
    let sq := mulCirc half half
    if (e + 2) % 2 = 0 then sq else mulCirc (Circuit.id (arithSignature R) 1) sq

/-- Fixed 2-input circuit computing `1 + x_0 ^ ea * x_1 ^ eb`. -/
def edgeFactorCircuit (R : Type) (oneR : R) (ea eb : ℕ) : Circuit (arithSignature R) 2 1 :=
  let p0 := (powCircuit R oneR ea).comp (Circuit.wiring (arithSignature R) (fun _ => (0 : Fin 2)))
  let p1 := (powCircuit R oneR eb).comp (Circuit.wiring (arithSignature R) (fun _ => (1 : Fin 2)))
  addCirc (constOneCircuit R oneR 2) (mulCirc p0 p1)

private theorem eval_mulCirc {R : Type} {F : Type*} [CommSemiring F] (cast : R → F) {k n : ℕ}
    (c d : Circuit (arithSignature R) k 1) (x : Fin k → MvPolynomial (Fin n) F) :
    (mulCirc c d).eval (arithInterpretationWith R (MvPolynomial.C ∘ cast)) x 0 =
      c.eval (arithInterpretationWith R (MvPolynomial.C ∘ cast)) x 0 *
        d.eval (arithInterpretationWith R (MvPolynomial.C ∘ cast)) x 0 := by
  simp only [mulCirc, mulGate, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append,
    arithInterpretationWith_mul, id_eq]
  rfl

private theorem eval_addCirc {R : Type} {F : Type*} [CommSemiring F] (cast : R → F) {k n : ℕ}
    (c d : Circuit (arithSignature R) k 1) (x : Fin k → MvPolynomial (Fin n) F) :
    (addCirc c d).eval (arithInterpretationWith R (MvPolynomial.C ∘ cast)) x 0 =
      c.eval (arithInterpretationWith R (MvPolynomial.C ∘ cast)) x 0 +
        d.eval (arithInterpretationWith R (MvPolynomial.C ∘ cast)) x 0 := by
  simp only [addCirc, addGate, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append,
    arithInterpretationWith_add, id_eq]
  rfl

private theorem eval_constOneCircuit {R : Type} {F : Type*} [CommSemiring F] (cast : R → F)
    (oneR : R) (h1 : cast oneR = 1) {k n : ℕ} (x : Fin k → MvPolynomial (Fin n) F) :
    (constOneCircuit R oneR k).eval (arithInterpretationWith R (MvPolynomial.C ∘ cast)) x 0 =
      1 := by
  simp [constOneCircuit, Circuit.eval_oneGate, arithInterpretationWith_const, h1]

private theorem eval_powCircuit {R : Type} {F : Type*} [CommSemiring F] {n : ℕ} (cast : R → F)
    (oneR : R) (h1 : cast oneR = 1) (e : ℕ) (x : Fin 1 → MvPolynomial (Fin n) F) :
    (powCircuit R oneR e).eval (arithInterpretationWith R (MvPolynomial.C ∘ cast)) x 0 =
      (x 0) ^ e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    match e with
    | 0 => simp [powCircuit, constOneCircuit, Circuit.eval_oneGate, arithInterpretationWith_const,
      h1]
    | 1 => simp [powCircuit, Circuit.eval_wiring]
    | e + 2 =>
      have hlt : (e + 2) / 2 < e + 2 := by omega
      have hhalf := ih ((e + 2) / 2) hlt
      unfold powCircuit
      dsimp only
      split_ifs with heven
      · rw [eval_mulCirc, hhalf, ← pow_add]
        congr 1; omega
      · rw [eval_mulCirc, eval_mulCirc, hhalf]
        have hid : (Circuit.id (arithSignature R) 1).eval
            (arithInterpretationWith R (MvPolynomial.C ∘ cast)) x 0 = x 0 := by
          simp [Circuit.eval_wiring]
        rw [hid, ← pow_add, ← pow_succ']
        congr 1; omega

private theorem eval_edgeFactorCircuit {R : Type} {F : Type*} [CommSemiring F] {n : ℕ}
    (cast : R → F) (oneR : R) (h1 : cast oneR = 1) (ea eb : ℕ)
    (x : Fin 2 → MvPolynomial (Fin n) F) :
    (edgeFactorCircuit R oneR ea eb).eval (arithInterpretationWith R (MvPolynomial.C ∘ cast)) x 0 =
      1 + (x 0) ^ ea * (x 1) ^ eb := by
  unfold edgeFactorCircuit
  dsimp only
  rw [eval_addCirc, eval_constOneCircuit cast oneR h1, eval_mulCirc,
    Circuit.eval_comp, eval_powCircuit cast oneR h1, Circuit.eval_comp,
    eval_powCircuit cast oneR h1]
  simp [Circuit.eval_wiring]

/-- Computable 0-based neighbor index of `v` in `G`'s adjacency list for `u`. -/
def neighborIdxList (G : Cslib.Complexity.Graph) (u v : ℕ) : ℕ :=
  let vs := G.distinctVertices
  let n := vs.length
  let u' := min n u
  ((List.range n).flatMap fun w =>
    if decide (w < v) && G.adjBool (vs.getD u' 0) (vs.getD w 0) then [w] else []).length

/-- Computable boolean test for `HasMaxDegreeLe 3 G`. -/
def hasMaxDegreeLe3Bool (G : Cslib.Complexity.Graph) : Bool :=
  let vs := G.distinctVertices
  decide ((vs.flatMap fun u =>
    if (vs.flatMap fun v => if G.adjBool u v then [v] else []).length ≤ 3 then [] else [u]).length
    = 0)

/-- Select the fixed 2-input edge factor circuit for layer `k` and 0-based neighbor indices
`(iu, iv)` from the 9 fixed exponent pairs `{1, 2, 4} × {1, 2, 4}` scaled by `8 ^ k`. -/
def edgeFactorByIdx (R : Type) (oneR : R) (k iu iv : ℕ) : Circuit (arithSignature R) 2 1 :=
  if iu = 0 then
    if iv = 0 then edgeFactorCircuit R oneR (1 * 8 ^ k) (1 * 8 ^ k)
    else if iv = 1 then edgeFactorCircuit R oneR (1 * 8 ^ k) (2 * 8 ^ k)
    else edgeFactorCircuit R oneR (1 * 8 ^ k) (4 * 8 ^ k)
  else if iu = 1 then
    if iv = 0 then edgeFactorCircuit R oneR (2 * 8 ^ k) (1 * 8 ^ k)
    else if iv = 1 then edgeFactorCircuit R oneR (2 * 8 ^ k) (2 * 8 ^ k)
    else edgeFactorCircuit R oneR (2 * 8 ^ k) (4 * 8 ^ k)
  else
    if iv = 0 then edgeFactorCircuit R oneR (4 * 8 ^ k) (1 * 8 ^ k)
    else if iv = 1 then edgeFactorCircuit R oneR (4 * 8 ^ k) (2 * 8 ^ k)
    else edgeFactorCircuit R oneR (4 * 8 ^ k) (4 * 8 ^ k)

/-- Wire a 2-input edge-factor family `fac` onto endpoints `(u, v)` of `G`. -/
def edgeLeafCircuitOf {R : Type} (oneR : R) (fac : ℕ → ℕ → Circuit (arithSignature R) 2 1)
    (G : Cslib.Complexity.Graph) (u v : ℕ) :
    Circuit (arithSignature R) G.distinctVertices.length 1 :=
  let n := G.distinctVertices.length
  if h : u < n ∧ v < n then
    (fac (neighborIdxList G u v) (neighborIdxList G v u)).comp
      (Circuit.wiring (arithSignature R) fun a => if a = 0 then ⟨u, h.1⟩ else ⟨v, h.2⟩)
  else
    constOneCircuit R oneR n

/-- One edge-factor circuit for layer `k` on edge `(u, v)` of `G`, selecting among the 9 fixed
exponent pairs `{1, 2, 4} × {1, 2, 4}` scaled by `8 ^ k`. -/
def edgeLeafCircuit (R : Type) (oneR : R) (k : ℕ) (G : Cslib.Complexity.Graph) (u v : ℕ) :
    Circuit (arithSignature R) G.distinctVertices.length 1 :=
  edgeLeafCircuitOf oneR (edgeFactorByIdx R oneR k) G u v

/-- Balanced product circuit for the `k`-th tensor layer `f_G(x_1^{8^k}, …, x_n^{8^k})`. -/
def layerCircuit (R : Type) (oneR : R) (k : ℕ) (G : Cslib.Complexity.Graph) :
    Circuit (arithSignature R) G.distinctVertices.length 1 :=
  Circuit.balanced (mulGate R) (constOneCircuit R oneR G.distinctVertices.length)
    ((WallReduction.canonicalEdges G).map fun e => edgeLeafCircuit R oneR k G e.1 e.2)

/-- Arithmetic circuit for `tensorPoly 7 l (binaryEdgePoly F (idxGraph G))`. -/
def tensorEdgeCircuit (R : Type) (oneR : R) :
    ℕ → (G : Cslib.Complexity.Graph) → Circuit (arithSignature R) G.distinctVertices.length 1
  | 0, G => constOneCircuit R oneR G.distinctVertices.length
  | l + 1, G => mulCirc (tensorEdgeCircuit R oneR l G) (layerCircuit R oneR l G)

/-- Polynomial-time reduction from `CutWidth3` to `GapCktROWidth` (or `GapCktROWidthInt`) for a
fixed tensoring exponent `l`. -/
def toGapCktROWidth (R : Type) (oneR : R) (l : ℕ) (x : CutWidthInstance) :
    CktROWidthInstance R :=
  if !hasMaxDegreeLe3Bool x.graph then
    ⟨1, 0, constOneCircuit R oneR 1, 0⟩
  else if (WallReduction.canonicalEdges x.graph).length ≤ x.bound then
    ⟨1, 0, constOneCircuit R oneR 1, 1⟩
  else
    let n := x.graph.distinctVertices.length
    let m := (WallReduction.canonicalEdges x.graph).length
    ⟨n, 7 * n * 8 ^ l, tensorEdgeCircuit R oneR l x.graph, 2 ^ (l * min m x.bound)⟩

theorem hasMaxDegreeLe3Bool_eq_true_iff (G : Cslib.Complexity.Graph) :
    hasMaxDegreeLe3Bool G = true ↔ HasMaxDegreeLe 3 G := by
  unfold hasMaxDegreeLe3Bool
  rw [hasMaxDegreeLe_iff]
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  have hdeg_eq : ∀ (u : ℕ) (hu : u ∈ G.distinctVertices),
      (G.distinctVertices.flatMap fun v => if G.adjBool u v then [v] else []).length =
        G.induced.degree ⟨u, Graph.mem_distinctVertices.mp hu⟩ := by
    intro u hu
    have hnd : (G.distinctVertices.flatMap fun v => if G.adjBool u v then [v] else []).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun v _ => by split_ifs <;> simp,
        G.nodup_distinctVertices.imp_of_mem fun {v₁ v₂} _ _ hne w hw1 hw2 => by
          dsimp only at hw1 hw2
          split_ifs at hw1 hw2
          · simp only [List.mem_singleton] at hw1 hw2; exact hne (hw1.symm.trans hw2)
          all_goals exact absurd ‹_› List.not_mem_nil⟩
    rw [← List.toFinset_card_of_nodup hnd, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun v hv => ⟨v, Graph.mem_distinctVertices.mp (by
        have hm := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
        obtain ⟨w, hw, hvw⟩ := hm
        split_ifs at hvw
        · simp only [List.mem_singleton] at hvw; exact hvw ▸ hw
        · exact absurd hvw List.not_mem_nil)⟩)
      ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
    · intro v hv
      obtain ⟨w, hw, hvw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
      split_ifs at hvw with hadj
      · simp only [List.mem_singleton] at hvw
        subst hvw
        rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
        exact (Graph.adjBool_eq_true_iff G u v).mp hadj
      · exact absurd hvw List.not_mem_nil
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj] at hv
      have hv_mem : v.1 ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr v.2
      refine ⟨v.1, List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v.1, hv_mem, ?_⟩), rfl⟩
      rw [ite_eq_left ((Graph.adjBool_eq_true_iff G u v.1).mpr hv)]
      exact List.mem_singleton_self _
  constructor
  · intro hall v
    have hv := Graph.mem_distinctVertices.mpr v.2
    have hspec := hall v.1 hv
    by_cases hle :
        (G.distinctVertices.flatMap fun w => if G.adjBool v.1 w then [w] else []).length ≤ 3
    · rw [← hdeg_eq v.1 hv]; exact hle
    · rw [ite_eq_right hle] at hspec; exact absurd hspec (List.cons_ne_nil _ _)
  · intro hall u hu
    have hle : (G.distinctVertices.flatMap fun v => if G.adjBool u v then [v] else []).length ≤
      3 := by
      rw [hdeg_eq u hu]; exact hall ⟨u, Graph.mem_distinctVertices.mp hu⟩
    rw [ite_eq_left hle]

theorem neighborIdxList_eq (G : Cslib.Complexity.Graph)
    (u v : Fin G.distinctVertices.length) :
    neighborIdxList G u.val v.val = neighborIdx (WallReduction.idxGraph G) u v := by
  unfold neighborIdxList
  dsimp only
  rw [neighborIdx_eq]
  have hmin : min G.distinctVertices.length u.val = u.val := min_eq_right (le_of_lt u.isLt)
  rw [hmin]
  have hnd : ((List.range G.distinctVertices.length).flatMap fun w =>
      if decide (w < v.val) &&
        G.adjBool (G.distinctVertices.getD u.val 0) (G.distinctVertices.getD w 0) then [w]
      else []).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun _ _ => by split_ifs <;> simp,
      List.nodup_range.imp_of_mem fun {w₁ w₂} _ _ hne x hx1 hx2 => by
        dsimp only at hx1 hx2
        split_ifs at hx1 hx2
        · simp only [List.mem_singleton] at hx1 hx2; exact hne (hx1.symm.trans hx2)
        all_goals exact absurd ‹_› List.not_mem_nil⟩
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun w hw => ⟨w, by
      obtain ⟨w', hw', hww⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
      split_ifs at hww
      · simp only [List.mem_singleton] at hww; exact hww ▸ List.mem_range.mp hw'
      · exact absurd hww List.not_mem_nil⟩)
    ?_ (fun _ _ _ _ h => congrArg Fin.val h) ?_
  · intro w hw
    obtain ⟨w', hw', hww⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
    split_ifs at hww with hcnd
    · simp only [List.mem_singleton] at hww
      subst hww
      simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at hcnd
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hcnd.1⟩
      change G.toSimpleGraph.Adj (G.vertexEquiv u).1 (G.vertexEquiv _).1
      rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
      exact hcnd.2
    · exact absurd hww List.not_mem_nil
  · intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    refine ⟨w.val, List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨w.val,
      List.mem_range.mpr w.isLt, ?_⟩), rfl⟩
    have hcnd : (decide (w.val < v.val) &&
        G.adjBool (G.distinctVertices.getD u.val 0) (G.distinctVertices.getD w.val 0)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
      refine ⟨hw'.2, ?_⟩
      have h1 : G.toSimpleGraph.Adj (G.vertexEquiv u).1 (G.vertexEquiv w).1 := hw'.1
      rwa [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply] at h1
    rw [ite_eq_left hcnd]
    exact List.mem_singleton_self _

private theorem eval_tensorEdgeCircuit {R : Type} {F : Type*} [Field F]
    (cast : R → F) (oneR : R) (h1 : cast oneR = 1) (l : ℕ)
    (G : Cslib.Complexity.Graph) (hdeg : HasMaxDegreeLe 3 G) :
    ((tensorEdgeCircuit R oneR l G).eval
        (arithInterpretationWith R (MvPolynomial.C ∘ cast)) MvPolynomial.X) 0 =
      tensorPoly 7 l (binaryEdgePoly F (WallReduction.idxGraph G)) := by
  have hdegIdx : ∀ v : Fin G.distinctVertices.length, (WallReduction.idxGraph G).degree v ≤ 3 := by
    intro v
    have hiso := WallReduction.idxGraph_iso G
    rw [← hiso.symm.degree_eq v]
    exact (hasMaxDegreeLe_iff.mp hdeg) (hiso.symm v)
  have hlayer : ∀ k : ℕ,
      ((layerCircuit R oneR k G).eval
          (arithInterpretationWith R (MvPolynomial.C ∘ cast)) MvPolynomial.X) 0 =
        MvPolynomial.aeval (fun i => (X i : MvPolynomial (Fin G.distinctVertices.length) F) ^ 8 ^ k)
          (binaryEdgePoly F (WallReduction.idxGraph G)) := by
    intro k
    unfold layerCircuit
    rw [Circuit.eval_balanced]
    let I := arithInterpretationWith R
      (MvPolynomial.C (σ := Fin G.distinctVertices.length) ∘ cast)
    have hhom := List.balancedFold_hom
      (fun v : Fin 1 → MvPolynomial (Fin G.distinctVertices.length) F => v 0)
      (op := fun u v => (mulGate R).eval I (Fin.append u v))
      (e := (constOneCircuit R oneR G.distinctVertices.length).eval I MvPolynomial.X)
      (f := fun C : Circuit (arithSignature R) G.distinctVertices.length 1 =>
        C.eval I MvPolynomial.X)
      (op' := (· * ·))
      (fun u v => by
        simp only [I, mulGate, Circuit.eval_oneGate, arithInterpretationWith_mul, id_eq]
        rfl)
      ((WallReduction.canonicalEdges G).map fun e => edgeLeafCircuit R oneR k G e.1 e.2)
    rw [hhom]
    have hunit : (constOneCircuit R oneR G.distinctVertices.length).eval I MvPolynomial.X 0 = 1 :=
      eval_constOneCircuit cast oneR h1 MvPolynomial.X
    rw [hunit]
    have : Std.Associative (· * · : MvPolynomial (Fin G.distinctVertices.length) F → _ → _) :=
      ⟨mul_assoc⟩
    have : Std.LawfulLeftIdentity
        (· * · : MvPolynomial (Fin G.distinctVertices.length) F → _ → _) 1 := ⟨one_mul⟩
    have : Std.LawfulRightIdentity
        (· * · : MvPolynomial (Fin G.distinctVertices.length) F → _ → _) 1 := ⟨mul_one⟩
    have : Std.LawfulIdentity (· * · : MvPolynomial (Fin G.distinctVertices.length) F → _ → _) 1 :=
      ⟨⟩
    rw [List.balancedFold_eq_foldr]
    have hfold_prod : ∀ xs : List (MvPolynomial (Fin G.distinctVertices.length) F),
        xs.foldr (· * ·) 1 = xs.prod := by
      intro xs; induction xs with | nil => rfl | cons a t ih => simp [ih]
    rw [hfold_prod, List.map_map]
    -- Convert list product over `canonicalEdges G` to finset product over `edgeSet (idxGraph G)`.
    have hprod_finset :
        ((WallReduction.canonicalEdges G).map
          (fun e => (edgeLeafCircuit R oneR k G e.1 e.2).eval I MvPolynomial.X 0)).prod =
        ∏ e ∈ (WallReduction.canonicalEdges G).toFinset,
          (edgeLeafCircuit R oneR k G e.1 e.2).eval I MvPolynomial.X 0 := by
      rw [← List.prod_toFinset _ (WallReduction.nodup_canonicalEdges G)]
    dsimp only [Function.comp_def]
    rw [hprod_finset, binaryEdgePoly_eq, map_prod]
    refine Finset.prod_bij
      (fun e he =>
        have h := (WallReduction.canonicalEdges_mem_iff G e).mp (List.mem_toFinset.mp he)
        (⟨e.1, lt_trans h.1 h.2.1⟩, ⟨e.2, h.2.1⟩))
      ?_ ?_ ?_ ?_
    · intro e he
      have h := (WallReduction.canonicalEdges_mem_iff G e).mp (List.mem_toFinset.mp he)
      refine mem_edgeSet.mpr ⟨h.1, ?_⟩
      change G.toSimpleGraph.Adj (G.vertexEquiv ⟨e.1, lt_trans h.1 h.2.1⟩).1
        (G.vertexEquiv ⟨e.2, h.2.1⟩).1
      rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]
      exact h.2.2
    · intro e₁ _ e₂ _ heq
      exact Prod.ext (congrArg (fun p => p.1.val) heq) (congrArg (fun p => p.2.val) heq)
    · intro p hp
      have hp' := mem_edgeSet.mp hp
      refine ⟨(p.1.val, p.2.val), List.mem_toFinset.mpr
        ((WallReduction.canonicalEdges_mem_iff G _).mpr ⟨hp'.1, p.2.isLt, ?_⟩), by simp⟩
      have h1 : G.toSimpleGraph.Adj (G.vertexEquiv p.1).1 (G.vertexEquiv p.2).1 := hp'.2
      rwa [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply] at h1
    · intro e he
      have h := (WallReduction.canonicalEdges_mem_iff G e).mp (List.mem_toFinset.mp he)
      let u : Fin G.distinctVertices.length := ⟨e.1, lt_trans h.1 h.2.1⟩
      let v : Fin G.distinctVertices.length := ⟨e.2, h.2.1⟩
      have hadj : (WallReduction.idxGraph G).Adj u v := by
        change G.toSimpleGraph.Adj (G.vertexEquiv u).1 (G.vertexEquiv v).1
        rw [Graph.vertexEquiv_apply, Graph.vertexEquiv_apply]; exact h.2.2
      have hiu : neighborIdxList G e.1 e.2 = neighborIdx (WallReduction.idxGraph G) u v :=
        neighborIdxList_eq G u v
      have hiv : neighborIdxList G e.2 e.1 = neighborIdx (WallReduction.idxGraph G) v u :=
        neighborIdxList_eq G v u
      have hiu3 : neighborIdx (WallReduction.idxGraph G) u v < 3 :=
        lt_of_lt_of_le (neighborIdx_lt_degree _ hadj) (hdegIdx u)
      have hiv3 : neighborIdx (WallReduction.idxGraph G) v u < 3 :=
        lt_of_lt_of_le (neighborIdx_lt_degree _ hadj.symm) (hdegIdx v)
      unfold edgeLeafCircuit edgeLeafCircuitOf edgeFactorByIdx
      dsimp only
      rw [dite_eq_left ⟨lt_trans h.1 h.2.1, h.2.1⟩, Circuit.eval_comp]
      rw [hiu, hiv]
      have hcase : ∀ a b : ℕ, a < 3 → b < 3 →
          ((if a = 0 then
              if b = 0 then edgeFactorCircuit R oneR (1 * 8 ^ k) (1 * 8 ^ k)
              else if b = 1 then edgeFactorCircuit R oneR (1 * 8 ^ k) (2 * 8 ^ k)
              else edgeFactorCircuit R oneR (1 * 8 ^ k) (4 * 8 ^ k)
            else if a = 1 then
              if b = 0 then edgeFactorCircuit R oneR (2 * 8 ^ k) (1 * 8 ^ k)
              else if b = 1 then edgeFactorCircuit R oneR (2 * 8 ^ k) (2 * 8 ^ k)
              else edgeFactorCircuit R oneR (2 * 8 ^ k) (4 * 8 ^ k)
            else
              if b = 0 then edgeFactorCircuit R oneR (4 * 8 ^ k) (1 * 8 ^ k)
              else if b = 1 then edgeFactorCircuit R oneR (4 * 8 ^ k) (2 * 8 ^ k)
              else edgeFactorCircuit R oneR (4 * 8 ^ k) (4 * 8 ^ k)) =
            edgeFactorCircuit R oneR (2 ^ a * 8 ^ k) (2 ^ b * 8 ^ k)) := by
        intro a b ha hb
        interval_cases a <;> interval_cases b <;> rfl
      rw [hcase _ _ hiu3 hiv3, eval_edgeFactorCircuit cast oneR h1]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Circuit.eval_wiring, Function.comp_apply, ↓reduceIte, h10, map_add, map_one,
        map_mul, map_pow, MvPolynomial.aeval_X, ← pow_mul, mul_comm (8 ^ k)]
      rfl
  induction l with
  | zero =>
    rw [tensorEdgeCircuit, tensorPoly_zero]
    exact eval_constOneCircuit cast oneR h1 MvPolynomial.X
  | succ l ih =>
    rw [tensorEdgeCircuit, eval_mulCirc, ih, hlayer l, tensorPoly_succ_right]

/-! #### Polynomial-Time Computability of `toGapCktROWidth` -/

theorem computableInPolyTime_hasMaxDegreeLe3Bool :
    ComputableInPolyTime hasMaxDegreeLe3Bool encGraph encBool := by
  have hvs : ComputableInPolyTime (fun G : Graph => G.distinctVertices) encGraph (encList encNat) :=
    by fun_prop
  have hdegInner : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => if q.1.1.adjBool q.1.2 q.2 then [q.2] else [])
      (encPair (encPair encGraph encNat) encNat) (encList encNat) := by
    have hadj : ComputableInPolyTime
        (fun q : (Graph × ℕ) × ℕ => q.1.1.adjBool q.1.2 q.2)
        (encPair (encPair encGraph encNat) encNat) encBool := by fun_prop
    have hsing : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => [q.2])
        (encPair (encPair encGraph encNat) encNat) (encList encNat) :=
      (snd (encPair encGraph encNat) encNat).cons' (const [])
    exact (hadj.ite hsing (const (encOut := encList encNat) [])).of_enc_eq fun _ => rfl
  have hdeg : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (p.1.distinctVertices.flatMap fun v => if p.1.adjBool p.2 v then [v] else []).length)
      (encPair encGraph encNat) encUnary :=
    (length_list encNat).comp (flatMapWithInput (encA := encNat)
      (hvs.comp (fst encGraph encNat)) hdegInner)
  have hcond : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        decide ((p.1.distinctVertices.flatMap fun v =>
          if p.1.adjBool p.2 v then [v] else []).length ≤ 3))
      (encPair encGraph encNat) encBool := unary_le' hdeg (const 3)
  have hsingU : ComputableInPolyTime (fun p : Graph × ℕ => [p.2])
      (encPair encGraph encNat) (encList encNat) := (snd encGraph encNat).cons' (const [])
  have hbad : ComputableInPolyTime
      (fun G : Graph =>
        (G.distinctVertices.flatMap fun u =>
          if (G.distinctVertices.flatMap fun v =>
              if G.adjBool u v then [v] else []).length ≤ 3 then [] else [u]).length)
      encGraph encUnary :=
    (length_list encNat).comp (flatMapWithInput (encA := encNat) hvs
      ((hcond.ite (const (encOut := encList encNat) []) hsingU).of_enc_eq fun p =>
        congrArg (encList encNat) (by simp only [decide_eq_true_eq])))
  exact (unary_beq hbad (const 0)).of_enc_eq fun G =>
    congrArg encBool (by
      unfold hasMaxDegreeLe3Bool
      dsimp only
      generalize (G.distinctVertices.flatMap fun u =>
          if (G.distinctVertices.flatMap fun v =>
              if G.adjBool u v then [v] else []).length ≤ 3 then [] else [u]).length = k
      cases k <;> rfl)

theorem computableInPolyTime_neighborIdxList :
    ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => neighborIdxList q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph encNat) encNat) encUnary := by
  set encQ := encPair (encPair encGraph encNat) encNat
  have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1) encQ encGraph := by fun_prop
  have hn : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1.distinctVertices.length)
      encQ encUnary := by fun_prop
  have hinner : ComputableInPolyTime
      (fun r : ((Graph × ℕ) × ℕ) × ℕ =>
        if decide (r.2 < r.1.2) &&
          r.1.1.1.adjBool (r.1.1.1.distinctVertices.getD
            (min r.1.1.1.distinctVertices.length r.1.1.2) 0)
            (r.1.1.1.distinctVertices.getD r.2 0) then [r.2] else [])
      (encPair encQ encUnary) (encList encNat) := by
    have hGr : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.1.1)
        (encPair encQ encUnary) encGraph := by fun_prop
    have hvsr : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.1.1.distinctVertices)
        (encPair encQ encUnary) (encList encNat) := by fun_prop
    have hnr : ComputableInPolyTime
        (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.1.1.distinctVertices.length)
        (encPair encQ encUnary) encUnary := by fun_prop
    have hur : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.1.2)
        (encPair encQ encUnary) encNat := by fun_prop
    have hvr : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.2)
        (encPair encQ encUnary) encNat := by fun_prop
    have hwr : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.2)
        (encPair encQ encUnary) encUnary := by fun_prop
    have hu' : ComputableInPolyTime
        (fun r : ((Graph × ℕ) × ℕ) × ℕ => min r.1.1.1.distinctVertices.length r.1.1.2)
        (encPair encQ encUnary) encUnary := binary_min_unary' hnr hur
    have hlt : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => decide (r.2 < r.1.2))
        (encPair encQ encUnary) encBool := binary_lt' (unary_to_binary.comp hwr) hvr
    have hget1 : ComputableInPolyTime
        (fun r : ((Graph × ℕ) × ℕ) × ℕ =>
          r.1.1.1.distinctVertices.getD (min r.1.1.1.distinctVertices.length r.1.1.2) 0)
        (encPair encQ encUnary) encNat :=
      (listGetD (encA := encNat) 0).comp (hvsr.prod hu')
    have hget2 : ComputableInPolyTime
        (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.1.1.distinctVertices.getD r.2 0)
        (encPair encQ encUnary) encNat :=
      (listGetD (encA := encNat) 0).comp (hvsr.prod hwr)
    have hadj : ComputableInPolyTime
        (fun r : ((Graph × ℕ) × ℕ) × ℕ =>
          r.1.1.1.adjBool
            (r.1.1.1.distinctVertices.getD (min r.1.1.1.distinctVertices.length r.1.1.2) 0)
            (r.1.1.1.distinctVertices.getD r.2 0))
        (encPair encQ encUnary) encBool := by fun_prop
    have hcond : ComputableInPolyTime
        (fun r : ((Graph × ℕ) × ℕ) × ℕ =>
          decide (r.2 < r.1.2) &&
            r.1.1.1.adjBool
              (r.1.1.1.distinctVertices.getD (min r.1.1.1.distinctVertices.length r.1.1.2) 0)
              (r.1.1.1.distinctVertices.getD r.2 0))
        (encPair encQ encUnary) encBool := bool_and.comp (hlt.prod hadj)
    have hsing : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => [r.2])
        (encPair encQ encUnary) (encList encNat) :=
      (unary_to_binary.comp hwr).cons' (const [])
    exact (hcond.ite hsing (const (encOut := encList encNat) [])).of_enc_eq fun _ => rfl
  exact ((length_list encNat).comp
    (flatMapWithInput (encA := encUnary) (range.comp hn) hinner)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_select9 {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {iu iv : α → ℕ}
    (hiu : ComputableInPolyTime iu encIn encUnary)
    (hiv : ComputableInPolyTime iv encIn encUnary)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : β) :
    ComputableInPolyTime
      (fun x =>
        if iu x = 0 then
          if iv x = 0 then c00 else if iv x = 1 then c01 else c02
        else if iu x = 1 then
          if iv x = 0 then c10 else if iv x = 1 then c11 else c12
        else
          if iv x = 0 then c20 else if iv x = 1 then c21 else c22)
      encIn encOut := by
  have hiu0 : ComputableInPolyTime (fun x => decide (iu x = 0)) encIn encBool :=
    (unary_beq hiu (const 0)).of_enc_eq fun x =>
      congrArg encBool (by by_cases h : iu x = 0 <;> simp [h])
  have hiu1 : ComputableInPolyTime (fun x => decide (iu x = 1)) encIn encBool :=
    (unary_beq hiu (const 1)).of_enc_eq fun x =>
      congrArg encBool (by by_cases h : iu x = 1 <;> simp [h])
  have hiv0 : ComputableInPolyTime (fun x => decide (iv x = 0)) encIn encBool :=
    (unary_beq hiv (const 0)).of_enc_eq fun x =>
      congrArg encBool (by by_cases h : iv x = 0 <;> simp [h])
  have hiv1 : ComputableInPolyTime (fun x => decide (iv x = 1)) encIn encBool :=
    (unary_beq hiv (const 1)).of_enc_eq fun x =>
      congrArg encBool (by by_cases h : iv x = 1 <;> simp [h])
  have hite :=
    hiu0.ite (hiv0.ite (const (encOut := encOut) c00) (hiv1.ite (const c01) (const c02)))
    (hiu1.ite (hiv0.ite (const c10) (hiv1.ite (const c11) (const c12)))
      (hiv0.ite (const c20) (hiv1.ite (const c21) (const c22))))
  refine hite.of_enc_eq fun x => congrArg encOut ?_
  by_cases h1 : iu x = 0
  · by_cases h3 : iv x = 0 <;> by_cases h4 : iv x = 1 <;> simp [h1, h3, h4]
  · by_cases h2 : iu x = 1 <;> by_cases h3 : iv x = 0 <;> by_cases h4 : iv x = 1 <;>
      simp [h1, h2, h3, h4]

private theorem code_select9_circuit {σ : Signature} {n m : ℕ} (iu iv : ℕ)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 : Circuit σ n m) :
    (if iu = 0 then
      if iv = 0 then c00 else if iv = 1 then c01 else c02
    else if iu = 1 then
      if iv = 0 then c10 else if iv = 1 then c11 else c12
    else
      if iv = 0 then c20 else if iv = 1 then c21 else c22).code =
    if iu = 0 then
      if iv = 0 then c00.code else if iv = 1 then c01.code else c02.code
    else if iu = 1 then
      if iv = 0 then c10.code else if iv = 1 then c11.code else c12.code
    else
      if iv = 0 then c20.code else if iv = 1 then c21.code else c22.code := by
  split_ifs <;> rfl

private theorem computableInPolyTime_edgeFactorByIdx_code {R : Type} (encR : R ↪ List Bool)
    (oneR : R) (k : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ => (edgeFactorByIdx R oneR k p.1 p.2).code)
      (encPair encUnary encUnary) (Circuit.encCode (ArithOp.encoding encR)) := by
  let encOp : (arithSignature R).Op ↪ List Bool := ArithOp.encoding encR
  have hsel := computableInPolyTime_select9 (encOut := Circuit.encCode encOp)
    (fst encUnary encUnary) (snd encUnary encUnary)
    (edgeFactorCircuit R oneR (1 * 8 ^ k) (1 * 8 ^ k)).code
    (edgeFactorCircuit R oneR (1 * 8 ^ k) (2 * 8 ^ k)).code
    (edgeFactorCircuit R oneR (1 * 8 ^ k) (4 * 8 ^ k)).code
    (edgeFactorCircuit R oneR (2 * 8 ^ k) (1 * 8 ^ k)).code
    (edgeFactorCircuit R oneR (2 * 8 ^ k) (2 * 8 ^ k)).code
    (edgeFactorCircuit R oneR (2 * 8 ^ k) (4 * 8 ^ k)).code
    (edgeFactorCircuit R oneR (4 * 8 ^ k) (1 * 8 ^ k)).code
    (edgeFactorCircuit R oneR (4 * 8 ^ k) (2 * 8 ^ k)).code
    (edgeFactorCircuit R oneR (4 * 8 ^ k) (4 * 8 ^ k)).code
  refine hsel.of_enc_eq fun p => congrArg (Circuit.encCode encOp) ?_
  unfold edgeFactorByIdx
  exact code_select9_circuit p.1 p.2 _ _ _ _ _ _ _ _ _

private theorem edgeLeafCircuitOf_code_eq {R : Type} (oneR : R)
    (fac : ℕ → ℕ → Circuit (arithSignature R) 2 1) (p : Graph × (ℕ × ℕ)) :
    (if decide (p.2.1 < p.1.distinctVertices.length) &&
        decide (p.2.2 < p.1.distinctVertices.length) then
      Circuit.compCode p.1.distinctVertices.length
        (fac (neighborIdxList p.1 p.2.1 p.2.2) (neighborIdxList p.1 p.2.2 p.2.1)).code
        (([] : List ((arithSignature R).Op × List ℕ)), [p.2.1, p.2.2])
    else (constOneCircuit R oneR p.1.distinctVertices.length).code) =
    (edgeLeafCircuitOf oneR fac p.1 p.2.1 p.2.2).code := by
  unfold edgeLeafCircuitOf
  dsimp only
  by_cases h : p.2.1 < p.1.distinctVertices.length ∧ p.2.2 < p.1.distinctVertices.length
  · have hbt : (decide (p.2.1 < p.1.distinctVertices.length) &&
        decide (p.2.2 < p.1.distinctVertices.length)) = true := by simp [h.1, h.2]
    rw [ite_eq_left hbt, dite_eq_left h, Circuit.code_comp, Circuit.code_wiring]
    have hofFn : (List.ofFn fun a : Fin 2 =>
        ((if a = 0 then (⟨p.2.1, h.1⟩ : Fin p.1.distinctVertices.length) else ⟨p.2.2, h.2⟩)).val) =
        [p.2.1, p.2.2] := by
      simp [List.ofFn_succ]
    rw [hofFn]
  · have hbf : ¬ ((decide (p.2.1 < p.1.distinctVertices.length) &&
        decide (p.2.2 < p.1.distinctVertices.length)) = true) := by simp [h]
    rw [ite_eq_right hbf, dite_eq_right h]

private theorem computableInPolyTime_edgeLeafCircuitOf_code {R : Type} (encR : R ↪ List Bool)
    (oneR : R) (fac : ℕ → ℕ → Circuit (arithSignature R) 2 1)
    (hfac : ComputableInPolyTime (fun p : ℕ × ℕ => (fac p.1 p.2).code)
      (encPair encUnary encUnary) (Circuit.encCode (ArithOp.encoding encR))) :
    ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) => (edgeLeafCircuitOf oneR fac p.1 p.2.1 p.2.2).code)
      (encPair encGraph (encPair encNat encNat)) (Circuit.encCode (ArithOp.encoding encR)) := by
  have hG : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1)
      (encPair encGraph (encPair encNat encNat)) encGraph :=
    fst encGraph (encPair encNat encNat)
  have hnU : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.distinctVertices.length)
      (encPair encGraph (encPair encNat encNat)) encUnary := by fun_prop
  have hn : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1.distinctVertices.length)
      (encPair encGraph (encPair encNat encNat)) encNat := by
    simpa only [Function.comp_def] using unary_to_binary.comp hnU
  have hu : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.1)
      (encPair encGraph (encPair encNat encNat)) encNat := by
    simpa only [Function.comp_def] using
      (fst encNat encNat).comp (snd encGraph (encPair encNat encNat))
  have hv : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2.2)
      (encPair encGraph (encPair encNat encNat)) encNat := by
    simpa only [Function.comp_def] using
      (snd encNat encNat).comp (snd encGraph (encPair encNat encNat))
  have hiu : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => neighborIdxList p.1 p.2.1 p.2.2)
      (encPair encGraph (encPair encNat encNat)) encUnary := by
    simpa only [Function.comp_def] using
      computableInPolyTime_neighborIdxList.comp ((hG.prod hu).prod hv)
  have hiv : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => neighborIdxList p.1 p.2.2 p.2.1)
      (encPair encGraph (encPair encNat encNat)) encUnary := by
    simpa only [Function.comp_def] using
      computableInPolyTime_neighborIdxList.comp ((hG.prod hv).prod hu)
  have hfacCode : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) =>
        (fac (neighborIdxList p.1 p.2.1 p.2.2) (neighborIdxList p.1 p.2.2 p.2.1)).code)
      (encPair encGraph (encPair encNat encNat)) (Circuit.encCode (ArithOp.encoding encR)) := by
    simpa only [Function.comp_def] using hfac.comp (hiu.prod hiv)
  have hwireCode : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) =>
        (([] : List ((arithSignature R).Op × List ℕ)), [p.2.1, p.2.2]))
      (encPair encGraph (encPair encNat encNat)) (Circuit.encCode (ArithOp.encoding encR)) :=
    (const (encIn := encPair encGraph (encPair encNat encNat))
      (encOut := encList (Circuit.encGate (ArithOp.encoding encR))) []).prod
      (hu.cons' (hv.cons' (const (encIn := encPair encGraph (encPair encNat encNat))
        (encOut := encList encNat) [])))
  have hcompCode : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) =>
        Circuit.compCode p.1.distinctVertices.length
          (fac (neighborIdxList p.1 p.2.1 p.2.2) (neighborIdxList p.1 p.2.2 p.2.1)).code
          (([] : List ((arithSignature R).Op × List ℕ)), [p.2.1, p.2.2]))
      (encPair encGraph (encPair encNat encNat)) (Circuit.encCode (ArithOp.encoding encR)) :=
    Circuit.computableInPolyTime_compCode (encOp := ArithOp.encoding encR) hn hfacCode hwireCode
  have honeCode : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) => (constOneCircuit R oneR p.1.distinctVertices.length).code)
      (encPair encGraph (encPair encNat encNat)) (Circuit.encCode (ArithOp.encoding encR)) :=
    Circuit.computableInPolyTime_code_oneGate (σ := arithSignature R)
      (encOp := ArithOp.encoding encR) (ArithOp.const oneR) hn (fun j => j.elim0)
  have hlt1 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) =>
      decide (p.2.1 < p.1.distinctVertices.length))
      (encPair encGraph (encPair encNat encNat)) encBool := binary_lt' hu hn
  have hlt2 : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) =>
      decide (p.2.2 < p.1.distinctVertices.length))
      (encPair encGraph (encPair encNat encNat)) encBool := binary_lt' hv hn
  have hlt : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) =>
      decide (p.2.1 < p.1.distinctVertices.length) && decide (p.2.2 < p.1.distinctVertices.length))
      (encPair encGraph (encPair encNat encNat)) encBool := by
    simpa only [Function.comp_def] using bool_and.comp (hlt1.prod hlt2)
  exact (hlt.ite hcompCode honeCode).of_enc_eq fun p =>
    congrArg (Circuit.encCode (ArithOp.encoding encR)) (edgeLeafCircuitOf_code_eq oneR fac p).symm

private theorem computableInPolyTime_edgeLeafCircuit_code {R : Type} (encR : R ↪ List Bool)
    (oneR : R) (k : ℕ) :
    ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) => (edgeLeafCircuit R oneR k p.1 p.2.1 p.2.2).code)
      (encPair encGraph (encPair encNat encNat)) (Circuit.encCode (ArithOp.encoding encR)) :=
  computableInPolyTime_edgeLeafCircuitOf_code encR oneR (edgeFactorByIdx R oneR k)
    (computableInPolyTime_edgeFactorByIdx_code encR oneR k)

private theorem computableInPolyTime_layerCircuit_code {R : Type} (encR : R ↪ List Bool)
    (oneR : R) (k : ℕ) :
    ComputableInPolyTime (fun G : Graph => (layerCircuit R oneR k G).code)
      encGraph (Circuit.encCode (ArithOp.encoding encR)) := by
  let encOp : (arithSignature R).Op ↪ List Bool := ArithOp.encoding encR
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encNat :=
    unary_to_binary.comp (by fun_prop)
  have hop : ComputableInPolyTime (fun _ : Graph => (mulGate R).code)
      encGraph (Circuit.encCode encOp) := const (mulGate R).code
  have hunit : ComputableInPolyTime
      (fun G : Graph => (constOneCircuit R oneR G.distinctVertices.length).code)
      encGraph (Circuit.encCode encOp) :=
    Circuit.computableInPolyTime_code_oneGate (σ := arithSignature R) (encOp := encOp)
      (ArithOp.const oneR) hn (fun j => j.elim0)
  have hleaves : ComputableInPolyTime
      (fun G : Graph => ((WallReduction.canonicalEdges G).map
        fun e => edgeLeafCircuit R oneR k G e.1 e.2).map Circuit.code)
      encGraph (encList (Circuit.encCode encOp)) := by
    have hmap := mapWithInput (f := fun G e => (edgeLeafCircuit R oneR k G e.1 e.2).code)
      (encA := encPair encNat encNat)
      WallReduction.computableInPolyTime_canonicalEdges
      (computableInPolyTime_edgeLeafCircuit_code encR oneR k)
    exact hmap.of_enc_eq fun G => congrArg (encList (Circuit.encCode encOp))
      (by simp [List.map_map])
  exact Circuit.computableInPolyTime_code_balanced (σ := arithSignature R) (encOp := encOp)
    hn hop hunit hleaves

private theorem computableInPolyTime_tensorEdgeCircuit_code {R : Type} (encR : R ↪ List Bool)
    (oneR : R) (l : ℕ) :
    ComputableInPolyTime (fun G : Graph => (tensorEdgeCircuit R oneR l G).code)
      encGraph (Circuit.encCode (ArithOp.encoding encR)) := by
  let encOp : (arithSignature R).Op ↪ List Bool := ArithOp.encoding encR
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encNat :=
    unary_to_binary.comp (by fun_prop)
  induction l with
  | zero =>
    exact Circuit.computableInPolyTime_code_oneGate (σ := arithSignature R) (encOp := encOp)
      (ArithOp.const oneR) hn (fun j => j.elim0)
  | succ l ih =>
    have hlay := computableInPolyTime_layerCircuit_code encR oneR l
    have happ := Circuit.computableInPolyTime_code_append (σ := arithSignature R) (encOp := encOp)
      hn ih hlay
    exact (Circuit.computableInPolyTime_code_comp (σ := arithSignature R) (encOp := encOp) hn
      (const (mulGate R).code) happ).of_enc_eq fun _ => congrArg (Circuit.encCode encOp) rfl

/-- `toGapCktROWidth R oneR l` is computable in polynomial time for any coefficient type `R`,
any encoding `encR`, and any fixed tensoring exponent `l`. -/
theorem computableInPolyTime_toGapCktROWidth {R : Type} (encR : R ↪ List Bool)
    (oneR : R) (l : ℕ) :
    ComputableInPolyTime (toGapCktROWidth R oneR l) encCutWidth (encCktROWidth encR) := by
  let encOp : (arithSignature R).Op ↪ List Bool := ArithOp.encoding encR
  have hG : ComputableInPolyTime (fun x : CutWidthInstance => x.graph) encCutWidth encGraph :=
    encCutWidth_graph_polyTime id'
  have hb : ComputableInPolyTime (fun x : CutWidthInstance => x.bound) encCutWidth encNat :=
    encCutWidth_bound_polyTime id'
  have hnU : ComputableInPolyTime (fun x : CutWidthInstance => x.graph.distinctVertices.length)
      encCutWidth encUnary := by fun_prop
  have hmU : ComputableInPolyTime
      (fun x : CutWidthInstance => (WallReduction.canonicalEdges x.graph).length)
      encCutWidth encUnary :=
    (length_list (encPair encNat encNat)).comp
      (WallReduction.computableInPolyTime_canonicalEdges.comp hG)
  have hmB : ComputableInPolyTime
      (fun x : CutWidthInstance => (WallReduction.canonicalEdges x.graph).length)
      encCutWidth encNat := unary_to_binary.comp hmU
  have hnotDeg : ComputableInPolyTime (fun x : CutWidthInstance => !hasMaxDegreeLe3Bool x.graph)
      encCutWidth encBool := bool_not.comp (computableInPolyTime_hasMaxDegreeLe3Bool.comp hG)
  have hbig : ComputableInPolyTime
      (fun x : CutWidthInstance => decide ((WallReduction.canonicalEdges x.graph).length ≤ x.bound))
      encCutWidth encBool := binary_le' hmB hb
  have hdegBound : ComputableInPolyTime
      (fun x : CutWidthInstance => 7 * x.graph.distinctVertices.length * 8 ^ l)
      encCutWidth encUnary := by fun_prop
  have hcircPair : ComputableInPolyTime
      (fun x : CutWidthInstance =>
        (⟨x.graph.distinctVertices.length, tensorEdgeCircuit R oneR l x.graph⟩ :
          Σ n, Circuit (arithSignature R) n 1))
      encCutWidth (Circuit.encCircuit encOp 1) :=
    (hnU.prod ((computableInPolyTime_tensorEdgeCircuit_code encR oneR l).comp hG)).of_enc_eq
      fun _ => rfl
  have hminU : ComputableInPolyTime
      (fun x : CutWidthInstance => min (WallReduction.canonicalEdges x.graph).length x.bound)
      encCutWidth encUnary := binary_min_unary' hmU hb
  have hlminU : ComputableInPolyTime
      (fun x : CutWidthInstance => l * min (WallReduction.canonicalEdges x.graph).length x.bound)
      encCutWidth encUnary := unary_mul' (const l) hminU
  have hwBound : ComputableInPolyTime
      (fun x : CutWidthInstance =>
        2 ^ (l * min (WallReduction.canonicalEdges x.graph).length x.bound))
      encCutWidth encNat := binary_two_pow.comp hlminU
  have hmain : ComputableInPolyTime
      (fun x : CutWidthInstance =>
        (⟨x.graph.distinctVertices.length, 7 * x.graph.distinctVertices.length * 8 ^ l,
          tensorEdgeCircuit R oneR l x.graph,
          2 ^ (l * min (WallReduction.canonicalEdges x.graph).length x.bound)⟩ :
          CktROWidthInstance R))
      encCutWidth (encCktROWidth encR) :=
    (hdegBound.prod (hcircPair.prod hwBound)).of_enc_eq fun _ => rfl
  have hite := hnotDeg.ite (const ⟨1, 0, constOneCircuit R oneR 1, 0⟩)
    (hbig.ite (const ⟨1, 0, constOneCircuit R oneR 1, 1⟩) hmain)
  exact hite.of_enc_eq fun x => congrArg (encCktROWidth encR) (by
    unfold toGapCktROWidth
    dsimp only
    by_cases h1 : (!hasMaxDegreeLe3Bool x.graph) = true <;>
      by_cases h2 : (WallReduction.canonicalEdges x.graph).length ≤ x.bound <;>
      simp [h1, h2])

/-- Completeness and soundness of `toGapCktROWidth` over any field `F` via a `1`-preserving map
`cast : R → F`, whenever `α < 2 ^ l`. -/
theorem toGapCktROWidth_correct {R : Type} {F : Type*} [Field F]
    (cast : R → F) (oneR : R) (h1 : cast oneR = 1)
    {α : ℝ} {l : ℕ} (hl : α < (2 ^ l : ℝ)) (x : CutWidthInstance) :
    (x ∈ CutWidth3 →
      ((toGapCktROWidth R oneR l x).evalMvPolyWith cast).totalDegree ≤
          (toGapCktROWidth R oneR l x).degBound ∧
        ∃ A : ROABP F (toGapCktROWidth R oneR l x).numVars,
          A.evalPoly = (toGapCktROWidth R oneR l x).evalMvPolyWith cast ∧
          A.width ≤ (toGapCktROWidth R oneR l x).widthBound) ∧
    (x ∉ CutWidth3 →
      ((toGapCktROWidth R oneR l x).evalMvPolyWith cast).totalDegree ≤
          (toGapCktROWidth R oneR l x).degBound ∧
        ∀ A : ROABP F (toGapCktROWidth R oneR l x).numVars,
          A.evalPoly = (toGapCktROWidth R oneR l x).evalMvPolyWith cast →
          α * ((toGapCktROWidth R oneR l x).widthBound : ℝ) < (A.width : ℝ)) := by
  have htriv_eval : ∀ w : ℕ,
      ({ numVars := 1, degBound := 0, circuit := constOneCircuit R oneR 1, widthBound := w } :
        CktROWidthInstance R).evalMvPolyWith cast = (1 : MvPolynomial (Fin 1) F) := fun _ =>
    eval_constOneCircuit cast oneR h1 MvPolynomial.X
  have htriv_roabp : ∃ A : ROABP F 1, A.evalPoly = (1 : MvPolynomial (Fin 1) F) ∧ A.width ≤ 1 := by
    obtain ⟨A, _, heval, hlw⟩ :=
      exists_roabp_layerWidth_eq_nisanRank (F := F) (n := 1) (by omega) one_ne_zero (Equiv.refl _)
    refine ⟨A, heval, (ROABP.width_le_iff A).mpr fun k => ?_⟩
    rw [hlw k]
    have hk : k.val = 0 ∨ k.val = 1 := by omega
    rcases hk with h | h
    · rw [h, prefixSet_zero, nisanRank_empty one_ne_zero]
    · rw [h, prefixSet_self, nisanRank_univ one_ne_zero]
  by_cases hnotDeg : (!hasMaxDegreeLe3Bool x.graph) = true
  · have hdef : toGapCktROWidth R oneR l x = ⟨1, 0, constOneCircuit R oneR 1, 0⟩ := by
      unfold toGapCktROWidth; exact ite_eq_left hnotDeg
    rw [hdef]
    dsimp only
    have hnotMax : ¬ HasMaxDegreeLe 3 x.graph := by
      intro hmax
      have := (hasMaxDegreeLe3Bool_eq_true_iff x.graph).mpr hmax
      simp [this] at hnotDeg
    refine ⟨fun hx => absurd (mem_CutWidth3.mp hx).1 hnotMax, fun _ => ?_⟩
    rw [htriv_eval 0]
    refine ⟨by simp, fun A _ => ?_⟩
    have h1w : (1 : ℝ) ≤ (A.width : ℝ) := by exact_mod_cast A.one_le_width
    simp only [Nat.cast_zero, mul_zero]
    linarith
  · by_cases hbig : (WallReduction.canonicalEdges x.graph).length ≤ x.bound
    · have hdef : toGapCktROWidth R oneR l x = ⟨1, 0, constOneCircuit R oneR 1, 1⟩ := by
        unfold toGapCktROWidth; rw [ite_eq_right hnotDeg, ite_eq_left hbig]
      rw [hdef]
      dsimp only
      have hmax : HasMaxDegreeLe 3 x.graph := by
        have ht : hasMaxDegreeLe3Bool x.graph = true := by
          cases h : hasMaxDegreeLe3Bool x.graph
          · simp [h] at hnotDeg
          · rfl
        exact (hasMaxDegreeLe3Bool_eq_true_iff x.graph).mp ht
      have hmem : x ∈ CutWidth3 := by
        rw [mem_CutWidth3]
        refine ⟨hmax, ?_⟩
        have hm_eq := WallReduction.length_canonicalEdges_eq_card_edgeFinset x.graph
        exact (cutwidth_le_card_edgeFinset x.graph.induced).trans (by omega)
      refine ⟨fun _ => ?_, fun hnot => absurd hmem hnot⟩
      rw [htriv_eval 1]
      exact ⟨by simp, htriv_roabp⟩
    · have hdef : toGapCktROWidth R oneR l x =
          ⟨x.graph.distinctVertices.length, 7 * x.graph.distinctVertices.length * 8 ^ l,
            tensorEdgeCircuit R oneR l x.graph,
            2 ^ (l * min (WallReduction.canonicalEdges x.graph).length x.bound)⟩ := by
        unfold toGapCktROWidth; rw [ite_eq_right hnotDeg, ite_eq_right hbig]
      rw [hdef]
      push Not at hbig
      have hmax : HasMaxDegreeLe 3 x.graph := by
        have ht : hasMaxDegreeLe3Bool x.graph = true := by
          cases h : hasMaxDegreeLe3Bool x.graph
          · simp [h] at hnotDeg
          · rfl
        exact (hasMaxDegreeLe3Bool_eq_true_iff x.graph).mp ht
      have hdegIdx : ∀ v : Fin x.graph.distinctVertices.length,
          (WallReduction.idxGraph x.graph).degree v ≤ 3 := by
        intro v
        have hiso := WallReduction.idxGraph_iso x.graph
        rw [← hiso.symm.degree_eq v]
        exact (hasMaxDegreeLe_iff.mp hmax) (hiso.symm v)
      have hn_pos : 0 < x.graph.distinctVertices.length := by
        have hm_pos : 0 < (WallReduction.canonicalEdges x.graph).length := by omega
        have hmem := (WallReduction.canonicalEdges_mem_iff x.graph
          ((WallReduction.canonicalEdges x.graph)[0]'hm_pos)).mp (List.getElem_mem hm_pos)
        omega
      have heval_eq :
          ({ numVars := x.graph.distinctVertices.length,
             degBound := 7 * x.graph.distinctVertices.length * 8 ^ l,
             circuit := tensorEdgeCircuit R oneR l x.graph,
             widthBound := 2 ^ (l * min (WallReduction.canonicalEdges x.graph).length x.bound) } :
            CktROWidthInstance R).evalMvPolyWith cast =
          tensorPoly 7 l (binaryEdgePoly F (WallReduction.idxGraph x.graph)) :=
        eval_tensorEdgeCircuit cast oneR h1 l x.graph hmax
      have hdeg_ok :
          (tensorPoly 7 l (binaryEdgePoly F (WallReduction.idxGraph x.graph))).totalDegree ≤
            7 * x.graph.distinctVertices.length * 8 ^ l :=
        totalDegree_tensorPoly_le (by omega) (totalDegree_binaryEdgePoly_le F hdegIdx) l
      have hmin_eq : min (WallReduction.canonicalEdges x.graph).length x.bound = x.bound :=
        min_eq_right (le_of_lt hbig)
      have hro_eq :
          roWidth (tensorPoly 7 l (binaryEdgePoly F (WallReduction.idxGraph x.graph))) =
            2 ^ (l * cutwidth x.graph.induced) := by
        rw [roWidth_tensor_binaryEdgePoly F hn_pos hdegIdx l,
          Iso.cutwidth_eq (WallReduction.idxGraph_iso x.graph)]
      have hne : tensorPoly 7 l (binaryEdgePoly F (WallReduction.idxGraph x.graph)) ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval (0 : Fin _ → F)) h0
        rw [map_zero, eval_zero_tensorPoly, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
          binaryEdgePoly_coeff_zero, one_pow] at hev
        exact one_ne_zero hev
      rw [heval_eq]
      dsimp only
      rw [hmin_eq]
      refine ⟨fun hx => ?_, fun hnot => ?_⟩
      · have hcw : cutwidth x.graph.induced ≤ x.bound := (mem_CutWidth3.mp hx).2
        refine ⟨hdeg_ok, ?_⟩
        have hle : roWidth (tensorPoly 7 l (binaryEdgePoly F (WallReduction.idxGraph x.graph))) ≤
            2 ^ (l * x.bound) := by
          rw [hro_eq]
          exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left l hcw)
        obtain ⟨σ, hσ⟩ := (roWidth_le_iff hn_pos hne).mp hle
        obtain ⟨A, _, hevalA, hlwA⟩ := exists_roabp_layerWidth_eq_nisanRank hn_pos hne σ
        exact ⟨A, hevalA, (ROABP.width_le_iff A).mpr fun k => by rw [hlwA k]; exact hσ k⟩
      · refine ⟨hdeg_ok, fun A hA => ?_⟩
        have hcw_gt : x.bound + 1 ≤ cutwidth x.graph.induced := by
          by_contra hlt
          exact hnot (mem_CutWidth3.mpr ⟨hmax, by omega⟩)
        have hro_le_A :
            roWidth (tensorPoly 7 l (binaryEdgePoly F (WallReduction.idxGraph x.graph))) ≤
            A.width := by
          rw [roWidth_le_iff hn_pos hne]
          refine ⟨A.order, fun k => ?_⟩
          rw [← hA]
          exact A.nisanRank_le_width k
        have hpow_ge : 2 ^ l * 2 ^ (l * x.bound) ≤ A.width := by
          calc 2 ^ l * 2 ^ (l * x.bound)
              = 2 ^ (l * (x.bound + 1)) := by rw [mul_add, mul_one, pow_add, mul_comm (2 ^ l)]
            _ ≤ 2 ^ (l * cutwidth x.graph.induced) :=
                Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left l hcw_gt)
            _ = roWidth (tensorPoly 7 l (binaryEdgePoly F (WallReduction.idxGraph x.graph))) :=
                hro_eq.symm
            _ ≤ A.width := hro_le_A
        have hpos : (0 : ℝ) < ((2 ^ (l * x.bound) : ℕ) : ℝ) := by
          exact_mod_cast Nat.two_pow_pos (l * x.bound)
        have hmul_lt : α * ((2 ^ (l * x.bound) : ℕ) : ℝ) <
            ((2 ^ l : ℕ) : ℝ) * ((2 ^ (l * x.bound) : ℕ) : ℝ) := by
          have hl' : α < ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast hl
          exact mul_lt_mul_of_pos_right hl' hpos
        have hcast : ((2 ^ l : ℕ) : ℝ) * ((2 ^ (l * x.bound) : ℕ) : ℝ) ≤ (A.width : ℝ) := by
          exact_mod_cast hpow_ge
        linarith

end InapproxReduction

/-- **Theorem 3.2 (`\label{thm:inapproximability}`, `inapprox.tex:9-16`, `intro.tex:39-46`)**:
for every constant `α ≥ 1` and every encodable field `F`, the `α`-gap promise problem
`GapCktROWidth F α` is `NP`-hard unconditionally under standard Lean axioms. -/
theorem GapCktROWidth_npHard (F : Type) [Field F] (encF : F ↪ List Bool)
    (α : ℝ) (hα : 1 ≤ α) :
    PromiseProblem.NPHard (encCktROWidth encF) (GapCktROWidth F α hα) := by
  let l : ℕ := Nat.clog 2 (Nat.ceil α + 1) + 1
  have hl : α < (2 ^ l : ℝ) := by
    have h1 : α ≤ (Nat.ceil α : ℝ) := Nat.le_ceil α
    have h2 : Nat.ceil α + 1 ≤ 2 ^ Nat.clog 2 (Nat.ceil α + 1) :=
      Nat.le_pow_clog (by omega) _
    have h3 : 2 ^ Nat.clog 2 (Nat.ceil α + 1) ≤ 2 ^ l :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have h4 : Nat.ceil α < 2 ^ l := by omega
    have h4' : (Nat.ceil α : ℝ) < (2 ^ l : ℝ) := by exact_mod_cast h4
    linarith
  have hred : PromiseProblem.PolyTimeReducible encCutWidth (encCktROWidth encF)
      (PromiseProblem.ofSet CutWidth3) (GapCktROWidth F α hα) := by
    refine ⟨InapproxReduction.toGapCktROWidth F (1 : F) l,
      InapproxReduction.computableInPolyTime_toGapCktROWidth encF (1 : F) l, ?_, ?_⟩
    · intro x hx
      exact (InapproxReduction.toGapCktROWidth_correct id (1 : F) rfl hl x).1 hx
    · intro x hx
      exact (InapproxReduction.toGapCktROWidth_correct id (1 : F) rfl hl x).2 hx
  exact ((PromiseProblem.npHard_ofSet_iff).mpr CutWidth3_npHard).trans hred

/-- **Theorem 3.2 over arbitrary fields** (`inapprox.tex:9-16`, `intro.tex:39-46`):
for EVERY constant `α ≥ 1` and EVERY field `F : Type*` (including uncountable fields), the
`α`-gap promise problem `GapCktROWidthInt F α` with `ℤ`-coefficient arithmetic circuits is
`NP`-hard unconditionally under standard Lean axioms. -/
theorem GapCktROWidthInt_npHard (F : Type*) [Field F] (α : ℝ) (hα : 1 ≤ α) :
    PromiseProblem.NPHard (encCktROWidth encIntBin) (GapCktROWidthInt F α hα) := by
  let l : ℕ := Nat.clog 2 (Nat.ceil α + 1) + 1
  have hl : α < (2 ^ l : ℝ) := by
    have h1 : α ≤ (Nat.ceil α : ℝ) := Nat.le_ceil α
    have h2 : Nat.ceil α + 1 ≤ 2 ^ Nat.clog 2 (Nat.ceil α + 1) :=
      Nat.le_pow_clog (by omega) _
    have h3 : 2 ^ Nat.clog 2 (Nat.ceil α + 1) ≤ 2 ^ l :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have h4 : Nat.ceil α < 2 ^ l := by omega
    have h4' : (Nat.ceil α : ℝ) < (2 ^ l : ℝ) := by exact_mod_cast h4
    linarith
  have hred : PromiseProblem.PolyTimeReducible encCutWidth (encCktROWidth encIntBin)
      (PromiseProblem.ofSet CutWidth3) (GapCktROWidthInt F α hα) := by
    refine ⟨InapproxReduction.toGapCktROWidth ℤ (1 : ℤ) l,
      InapproxReduction.computableInPolyTime_toGapCktROWidth encIntBin (1 : ℤ) l, ?_, ?_⟩
    · intro x hx
      exact (InapproxReduction.toGapCktROWidth_correct
        (Int.cast : ℤ → F) (1 : ℤ) Int.cast_one hl x).1 hx
    · intro x hx
      exact (InapproxReduction.toGapCktROWidth_correct
        (Int.cast : ℤ → F) (1 : ℤ) Int.cast_one hl x).2 hx
  exact ((PromiseProblem.npHard_ofSet_iff).mpr CutWidth3_npHard).trans hred

/-- Exact decision problem **`CktROWidth`** (Problem 1.1, `intro.tex:20-22`) is `NP`-hard over
every encodable field `F`. -/
theorem CktROWidth_npHard (F : Type) [Field F] (encF : F ↪ List Bool) :
    NPHard (encCktROWidth encF) (CktROWidth F) :=
  (GapCktROWidth_npHard F encF 1 le_rfl).npHard_of_subset
    (fun _ hx => hx)
    (Set.disjoint_left.mpr fun x hx hno => by
      obtain ⟨_, R, hR, hRw⟩ := hx
      have hlt := hno.2 R hR
      have hle : (R.width : ℝ) ≤ (x.widthBound : ℝ) := Nat.cast_le.mpr hRw
      linarith)

/-- Exact decision problem **`CktROWidthInt`** is `NP`-hard over every field `F : Type*`. -/
theorem CktROWidthInt_npHard (F : Type*) [Field F] :
    NPHard (encCktROWidth encIntBin) (CktROWidthInt F) :=
  (GapCktROWidthInt_npHard F 1 le_rfl).npHard_of_subset
    (fun _ hx => hx)
    (Set.disjoint_left.mpr fun x hx hno => by
      obtain ⟨_, R, hR, hRw⟩ := hx
      have hlt := hno.2 R hR
      have hle : (R.width : ℝ) ≤ (x.widthBound : ℝ) := Nat.cast_le.mpr hRw
      linarith)

end Papers.arxiv_2509_13238

