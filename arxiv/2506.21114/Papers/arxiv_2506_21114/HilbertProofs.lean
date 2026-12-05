module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Prunescu, "Polynomial fingerprinting for trees and formulas", arXiv:2506.21114
(EPTCS 427, 2025, pp. 33-43, DOI: 10.4204/EPTCS.427.3), https://arxiv.org/abs/2506.21114.
Original paper copyright (c) 2025 Mihai Prunescu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2506_21114.ElementaryMatrices
public import Papers.arxiv_2506_21114.Fingerprints
public import Papers.arxiv_2506_21114.Trees

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Formalized Hilbert Proof of $A \to A$ and Recursive Fingerprint Propagation

This module formalizes Section 6 (and the homomorphic proof-verification procedure of Section 2)
of Mihai Prunescu, *Polynomial fingerprinting for trees and formulas* (`arXiv:2506.21114`):

1. **Łukasiewicz propositional Hilbert calculus** (`HilbertDeriv`) with axiom schemas $K, S, N$
   and Modus Ponens, together with the classic derivation of $A \to A$ (`hilbertSelfImpDeriv`,
   Theorem 6.1).
2. **Inductive soundness of recursive Modus Ponens fingerprint propagation**
   (`HilbertDeriv.derivedFingerprint`, `HilbertDeriv.evalFingerprint_sound`): encoding only the
   axioms at the leaves via `PropFormula.evalFingerprint` and propagating fingerprints through
   every Modus Ponens node via `PropFingerprint.modusPonens` produces the exact evaluated
   fingerprint of the conclusion.
3. **Schematic substitution-plus-MP Hilbert derivations** (`HilbertSubstDeriv`,
   `HilbertSubstDeriv.derivedFingerprint`,
   `HilbertSubstDeriv.derivedFingerprint_eq_evalFingerprint`, `hilbertSubstSelfImpDeriv`):
   starting solely from the three atomic base axioms $K(x, y)$, $S(x, y, z)$, and $N(x, y)$ and
   applying uniform variable substitution (`PropFingerprint.substOp`) and Modus Ponens
   (`PropFingerprint.modusPonens`).
4. **Section 6 algebraic fingerprint verification & finite-field witness**
   (`section6_eval_translation`, `section6_matches_formula_eval`,
   `hilbertSelfImp_eval_zmod5_witness`): exact correspondence between the seven formula encodings
   of Section 6 and the two Modus Ponens inverse-matrix identities, instantiated concretely over
   $\mathbb{F}_5$.

## Main declarations

- `Papers.arxiv_2506_21114.HilbertDeriv`,
  `Papers.arxiv_2506_21114.hilbertSelfImpDeriv`,
  `Papers.arxiv_2506_21114.HilbertDeriv.derivedFingerprint`,
  `Papers.arxiv_2506_21114.HilbertDeriv.evalFingerprint_sound`.
- `Papers.arxiv_2506_21114.HilbertSubstDeriv`,
  `Papers.arxiv_2506_21114.HilbertSubstDeriv.derivedFingerprint`,
  `Papers.arxiv_2506_21114.HilbertSubstDeriv.derivedFingerprint_eq_evalFingerprint`,
  `Papers.arxiv_2506_21114.propVar3Tuple`,
  `Papers.arxiv_2506_21114.hilbertSubstSelfImpDeriv`.
- `Papers.arxiv_2506_21114.section6_eval_translation`,
  `Papers.arxiv_2506_21114.section6_matches_formula_eval`,
  `Papers.arxiv_2506_21114.hilbertSelfImp_eval_zmod5_witness`.

## Source correspondence

- `fingerprinting.tex`:
  - Section 2, primitive verification procedure (lines 116–130):
    `HilbertSubstDeriv`, `HilbertSubstDeriv.derivedFingerprint`,
    `HilbertSubstDeriv.derivedFingerprint_eq_evalFingerprint`.
  - Section 6 (lines 428–480, Theorem 6.1 $A \to A$):
    `HilbertDeriv`, `hilbertSelfImpDeriv`, `HilbertDeriv.derivedFingerprint`,
    `HilbertDeriv.evalFingerprint_sound`, `hilbertSubstSelfImpDeriv`,
    `section6_eval_translation`, `section6_matches_formula_eval`,
    `hilbertSelfImp_eval_zmod5_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_21114

open Matrix MvPolynomial

section HilbertProofExample

/-- Classical Łukasiewicz propositional Hilbert derivation using axiom schemas $K, S, N$ and Modus
Ponens. -/
inductive HilbertDeriv (V : Type*) : PropFormula V → Type _
  | axK (α β : PropFormula V) :
      HilbertDeriv V (α.imp (β.imp α))
  | axS (α β γ : PropFormula V) :
      HilbertDeriv V ((α.imp (β.imp γ)).imp ((α.imp β).imp (α.imp γ)))
  | axN (α β : PropFormula V) :
      HilbertDeriv V (((α.neg).imp (β.neg)).imp (β.imp α))
  | mp {φ ψ : PropFormula V} (hφ : HilbertDeriv V φ) (himp : HilbertDeriv V (φ.imp ψ)) :
      HilbertDeriv V ψ

/-- Classic Łukasiewicz Hilbert derivation of $A \to A$ using $S(A, A \to A, A)$,
$K(A, A \to A)$, $K(A, A)$, and two Modus Ponens steps. -/
def hilbertSelfImpDeriv {V : Type*} (A : PropFormula V) :
    HilbertDeriv V (A.imp A) :=
  let B := A.imp A
  let hS := HilbertDeriv.axS A B A
  let hKAB := HilbertDeriv.axK A B
  let hKAA := HilbertDeriv.axK A A
  let hC := HilbertDeriv.mp hKAB hS
  HilbertDeriv.mp hKAA hC

/-- **Recursive evaluated-fingerprint computation along a Hilbert derivation**:
axioms at the leaves are encoded directly via `PropFormula.evalFingerprint`, while every Modus
Ponens step computes the conclusion fingerprint algebraically via `PropFingerprint.modusPonens`
from the recursively computed fingerprints of its two premise sub-derivations. -/
noncomputable def HilbertDeriv.derivedFingerprint {V F : Type*} [DecidableEq V] [Field F]
    (r : PropEdgeVar V → F) {k : ℕ} (xs : Fin k → V) :
    {φ : PropFormula V} → HilbertDeriv V φ → PropFingerprint F k
  | _, .axK α β => (α.imp (β.imp α)).evalFingerprint (R := ℤ) (Int.castRingHom F) r xs
  | _, .axS α β γ =>
    ((α.imp (β.imp γ)).imp ((α.imp β).imp (α.imp γ))).evalFingerprint
      (R := ℤ) (Int.castRingHom F) r xs
  | _, .axN α β =>
    (((α.neg).imp (β.neg)).imp (β.imp α)).evalFingerprint
      (R := ℤ) (Int.castRingHom F) r xs
  | _, .mp hφ himp =>
    PropFingerprint.modusPonens (r .impNode) (r .impLeft) (r .impRight)⁻¹
      (hφ.derivedFingerprint r xs) (himp.derivedFingerprint r xs)

/-- **Soundness of recursive fingerprint propagation across any Hilbert derivation**:
for any field evaluation $r : \mathrm{PropEdgeVar}\,V \to F$ with $r(I_2) \ne 0$, propagating
fingerprints from the axioms through every Modus Ponens step via `HilbertDeriv.derivedFingerprint`
produces the exact evaluated fingerprint `φ.evalFingerprint` of the conclusion $\varphi$. -/
theorem HilbertDeriv.evalFingerprint_sound {V F : Type*} [DecidableEq V] [Field F]
    (r : PropEdgeVar V → F) (hr : r .impRight ≠ 0) {k : ℕ} (xs : Fin k → V)
    {φ : PropFormula V} (d : HilbertDeriv V φ) :
    d.derivedFingerprint r xs = φ.evalFingerprint (R := ℤ) (Int.castRingHom F) r xs := by
  induction d with
  | axK _ _ => rfl
  | axS _ _ _ => rfl
  | axN _ _ => rfl
  | mp hφ himp ihφ ihimp =>
    simp only [HilbertDeriv.derivedFingerprint, ihφ, ihimp]
    exact (PropFormula.modusPonens_fingerprint_field (Int.castRingHom F) r hr xs _ _).symm

/-- Propositional Hilbert derivation system over a tracked variable tuple `xs : Fin k → V`
generated solely from atomic base axioms $K(x_{i_0}, x_{i_1})$, $S(x_{i_0}, x_{i_1}, x_{i_2})$, and
$N(x_{i_0}, x_{i_1})$ by **uniform variable substitution** and **Modus Ponens**. -/
inductive HilbertSubstDeriv {V : Type*} [DecidableEq V] {k : ℕ} (xs : Fin k → V) :
    PropFormula V → Type _
  | axKBase (i₀ i₁ : Fin k) :
      HilbertSubstDeriv xs ((PropFormula.var (xs i₀)).imp
        ((PropFormula.var (xs i₁)).imp (PropFormula.var (xs i₀))))
  | axSBase (i₀ i₁ i₂ : Fin k) :
      HilbertSubstDeriv xs
        (((PropFormula.var (xs i₀)).imp
            ((PropFormula.var (xs i₁)).imp (PropFormula.var (xs i₂)))).imp
          (((PropFormula.var (xs i₀)).imp (PropFormula.var (xs i₁))).imp
            ((PropFormula.var (xs i₀)).imp (PropFormula.var (xs i₂)))))
  | axNBase (i₀ i₁ : Fin k) :
      HilbertSubstDeriv xs
        ((((PropFormula.var (xs i₀)).neg).imp ((PropFormula.var (xs i₁)).neg)).imp
          ((PropFormula.var (xs i₁)).imp (PropFormula.var (xs i₀))))
  | subst {φ : PropFormula V} (i : Fin k) (ψ : PropFormula V)
      (hφ : HilbertSubstDeriv xs φ) :
      HilbertSubstDeriv xs (φ.subst (xs i) ψ)
  | mp {φ ψ : PropFormula V}
      (hφ : HilbertSubstDeriv xs φ) (himp : HilbertSubstDeriv xs (φ.imp ψ)) :
      HilbertSubstDeriv xs ψ

/-- **Recursive homomorphic fingerprint evaluator for `HilbertSubstDeriv`**:
encodes only the three atomic base axioms directly via `PropFormula.evalFingerprint`, and computes
every substitution step via `PropFingerprint.substOp` and every Modus Ponens step via
`PropFingerprint.modusPonens`. -/
noncomputable def HilbertSubstDeriv.derivedFingerprint {V F : Type*} [DecidableEq V] [Field F]
    (r : PropEdgeVar V → F) {k : ℕ} {xs : Fin k → V} :
    {φ : PropFormula V} → HilbertSubstDeriv xs φ → PropFingerprint F k
  | _, .axKBase i₀ i₁ =>
    ((PropFormula.var (xs i₀)).imp
      ((PropFormula.var (xs i₁)).imp (PropFormula.var (xs i₀)))).evalFingerprint
      (R := ℤ) (Int.castRingHom F) r xs
  | _, .axSBase i₀ i₁ i₂ =>
    (((PropFormula.var (xs i₀)).imp
        ((PropFormula.var (xs i₁)).imp (PropFormula.var (xs i₂)))).imp
      (((PropFormula.var (xs i₀)).imp (PropFormula.var (xs i₁))).imp
        ((PropFormula.var (xs i₀)).imp (PropFormula.var (xs i₂))))).evalFingerprint
      (R := ℤ) (Int.castRingHom F) r xs
  | _, .axNBase i₀ i₁ =>
    ((((PropFormula.var (xs i₀)).neg).imp ((PropFormula.var (xs i₁)).neg)).imp
      ((PropFormula.var (xs i₁)).imp (PropFormula.var (xs i₀)))).evalFingerprint
      (R := ℤ) (Int.castRingHom F) r xs
  | _, .subst i ψ hφ =>
    PropFingerprint.substOp i (elemMatrix (r (.atomVar (xs i))))
      (hφ.derivedFingerprint r)
      (ψ.evalFingerprint (R := ℤ) (Int.castRingHom F) r xs)
  | _, .mp hφ himp =>
    PropFingerprint.modusPonens (r .impNode) (r .impLeft) (r .impRight)⁻¹
      (hφ.derivedFingerprint r) (himp.derivedFingerprint r)

/-- **Inductive soundness of homomorphic `Subst_i` + `MP` fingerprint verification**:
for pairwise distinct tracked variables `xs` and any field evaluation `r` with `r .impRight ≠ 0`,
computing fingerprints from the three base axioms via `HilbertSubstDeriv.derivedFingerprint` agrees
identically with directly encoding the derived conclusion `φ`. -/
theorem HilbertSubstDeriv.derivedFingerprint_eq_evalFingerprint {V F : Type*} [DecidableEq V]
    [Field F] (r : PropEdgeVar V → F) (hr : r .impRight ≠ 0)
    {k : ℕ} {xs : Fin k → V} (hxs : Function.Injective xs)
    {φ : PropFormula V} (d : HilbertSubstDeriv xs φ) :
    d.derivedFingerprint r = φ.evalFingerprint (R := ℤ) (Int.castRingHom F) r xs := by
  induction d with
  | axKBase _ _ => rfl
  | axSBase _ _ => rfl
  | axNBase _ _ => rfl
  | subst i ψ hφ ih =>
    simp only [HilbertSubstDeriv.derivedFingerprint, ih]
    exact (PropFormula.evalFingerprint_subst (Int.castRingHom F) r hxs i _ ψ).symm
  | mp hφ himp ihφ ihimp =>
    simp only [HilbertSubstDeriv.derivedFingerprint, ihφ, ihimp]
    exact (PropFormula.modusPonens_fingerprint_field (Int.castRingHom F) r hr xs _ _).symm

/-- Canonical enumeration `(x, y, z)` of `PropVar3`. -/
def propVar3Tuple : Fin 3 → PropVar3
  | ⟨0, _⟩ => .x
  | ⟨1, _⟩ => .y
  | ⟨2, _⟩ => .z

/-- `propVar3Tuple` is injective (`x, y, z` are pairwise distinct). -/
lemma propVar3Tuple_injective : Function.Injective propVar3Tuple := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [propVar3Tuple] at h ⊢

/-- Derivation of $x \to x$ in `HilbertSubstDeriv propVar3Tuple` starting strictly from the atomic
base axioms $S(x, y, z)$ and $K(x, y)$ via explicit substitutions and Modus Ponens. -/
def hilbertSubstSelfImpDeriv :
    HilbertSubstDeriv propVar3Tuple (PropFormula.imp (.var .x) (.var .x)) :=
  let xF : PropFormula PropVar3 := PropFormula.var PropVar3.x
  let B : PropFormula PropVar3 := xF.imp xF
  have hS2_eq :
      ((((PropFormula.var (propVar3Tuple 0)).imp
          ((PropFormula.var (propVar3Tuple 1)).imp (PropFormula.var (propVar3Tuple 2)))).imp
        (((PropFormula.var (propVar3Tuple 0)).imp (PropFormula.var (propVar3Tuple 1))).imp
          ((PropFormula.var (propVar3Tuple 0)).imp (PropFormula.var (propVar3Tuple 2))))).subst
        (propVar3Tuple 2) xF).subst (propVar3Tuple 1) B =
      (xF.imp (B.imp xF)).imp ((xF.imp B).imp B) := by
    simp [propVar3Tuple, xF, B]
  have hKAB_eq :
      ((PropFormula.var (propVar3Tuple 0)).imp
        ((PropFormula.var (propVar3Tuple 1)).imp (PropFormula.var (propVar3Tuple 0)))).subst
        (propVar3Tuple 1) B =
      xF.imp (B.imp xF) := by
    simp [propVar3Tuple, xF, B]
  have hKAA_eq :
      ((PropFormula.var (propVar3Tuple 0)).imp
        ((PropFormula.var (propVar3Tuple 1)).imp (PropFormula.var (propVar3Tuple 0)))).subst
        (propVar3Tuple 1) xF =
      xF.imp B := by
    simp [propVar3Tuple, xF, B]
  let hS2 : HilbertSubstDeriv propVar3Tuple ((xF.imp (B.imp xF)).imp ((xF.imp B).imp B)) :=
    hS2_eq ▸ HilbertSubstDeriv.subst 1 B
      (HilbertSubstDeriv.subst 2 xF
        (HilbertSubstDeriv.axSBase (xs := propVar3Tuple) 0 1 2))
  let hKAB : HilbertSubstDeriv propVar3Tuple (xF.imp (B.imp xF)) :=
    hKAB_eq ▸ HilbertSubstDeriv.subst 1 B
      (HilbertSubstDeriv.axKBase (xs := propVar3Tuple) 0 1)
  let hKAA : HilbertSubstDeriv propVar3Tuple (xF.imp B) :=
    hKAA_eq ▸ HilbertSubstDeriv.subst 1 xF
      (HilbertSubstDeriv.axKBase (xs := propVar3Tuple) 0 1)
  HilbertSubstDeriv.mp hKAA (HilbertSubstDeriv.mp hKAB hS2)

/-- **Algebraic fingerprint verification of $A \to A$**:
over any field $F$ and assignment $a, i, i_1, i_2 \in F$ with $i_2 \neq 0$, starting from the
evaluated matrices of $S(A, B, A)$, $K(A, B)$, and $K(A, A)$ (where $B = A \to A$), the two Modus
Ponens algebraic steps compute $[C]$ and finally $[A \to A]$ identically. -/
theorem section6_eval_translation {F : Type*} [Field F] (a i i₁ i₂ : F) (hi₂ : i₂ ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) F := elemMatrix a
    let I : Matrix (Fin 2) (Fin 2) F := elemMatrix i
    let I₁ : Matrix (Fin 2) (Fin 2) F := elemMatrix i₁
    let I₂inv : Matrix (Fin 2) (Fin 2) F := elemMatrixInv i₂
    let I₂ : Matrix (Fin 2) (Fin 2) F := elemMatrix i₂
    let B := I + I₁ * A + I₂ * A
    let BA := I + I₁ * B + I₂ * A
    let KAB := I + I₁ * A + I₂ * BA
    let KAA := I + I₁ * A + I₂ * B
    let C := I + I₁ * KAA + I₂ * B
    let SABA := I + I₁ * KAB + I₂ * C
    I₂inv * (SABA - I - I₁ * KAB) = C ∧
    I₂inv * (C - I - I₁ * KAA) = B := by
  intro A I I₁ I₂inv I₂ B BA KAB KAA C SABA
  have hinv : I₂inv * I₂ = 1 := elemMatrixInv_mul_elemMatrix hi₂
  constructor
  · have hsub : SABA - I - I₁ * KAB = I₂ * C := by
      dsimp only [SABA]; noncomm_ring
    rw [hsub, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  · have hsub : C - I - I₁ * KAA = I₂ * B := by
      dsimp only [C]; noncomm_ring
    rw [hsub, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- Every matrix definition `[A]`, `[B]`, `[B → A]`, `[K(A, B)]`, `[K(A, A)]`, `[C]`, `[S(A, B, A)]`
in the algebraic translation of $A \to A$ coincides with evaluating `PropFormula.encodeMatrix` on
the corresponding formula in `hilbertSelfImpDeriv (.var ())`. -/
theorem section6_matches_formula_eval {F : Type*} [Field F] (a i i₁ i₂ : F) :
    let r : PropEdgeVar Unit → F := fun e ↦
      match e with
      | .atomVar _ => a
      | .negNode => 0
      | .negChild => 0
      | .impNode => i
      | .impLeft => i₁
      | .impRight => i₂
    let evalMat := fun φ : PropFormula Unit ↦
      φ.encodeMatrix (R := ℤ).map (MvPolynomial.eval₂ (Int.castRingHom F) r)
    let fA : PropFormula Unit := .var ()
    let fB : PropFormula Unit := fA.imp fA
    let fBA : PropFormula Unit := fB.imp fA
    let fKAB : PropFormula Unit := fA.imp fBA
    let fKAA : PropFormula Unit := fA.imp fB
    let fC : PropFormula Unit := fKAA.imp fB
    let fSABA : PropFormula Unit := fKAB.imp fC
    let A := elemMatrix a
    let I := elemMatrix i
    let I₁ := elemMatrix i₁
    let I₂ := elemMatrix i₂
    let B := I + I₁ * A + I₂ * A
    let BA := I + I₁ * B + I₂ * A
    let KAB := I + I₁ * A + I₂ * BA
    let KAA := I + I₁ * A + I₂ * B
    let C := I + I₁ * KAA + I₂ * B
    let SABA := I + I₁ * KAB + I₂ * C
    evalMat fA = A ∧
    evalMat fB = B ∧
    evalMat fBA = BA ∧
    evalMat fKAB = KAB ∧
    evalMat fKAA = KAA ∧
    evalMat fC = C ∧
    evalMat fSABA = SABA := by
  intro r evalMat fA fB fBA fKAB fKAA fC fSABA A I I₁ I₂ B BA KAB KAA C SABA
  have hA : evalMat fA = A := by
    dsimp only [evalMat, fA, A]
    rw [PropFormula.encodeMatrix_var, map_eval₂_elemMatrixVar]
  have hImp : ∀ φ ψ : PropFormula Unit,
      evalMat (φ.imp ψ) = I + I₁ * evalMat φ + I₂ * evalMat ψ := fun φ ψ ↦ by
    dsimp only [evalMat, I, I₁, I₂]
    rw [PropFormula.encodeMatrix_imp, map_eval₂_add, map_eval₂_add, map_eval₂_mul, map_eval₂_mul,
      map_eval₂_elemMatrixVar, map_eval₂_elemMatrixVar, map_eval₂_elemMatrixVar]
  have hB : evalMat fB = B := by dsimp only [fB, B]; rw [hImp, hA]
  have hBA : evalMat fBA = BA := by dsimp only [fBA, BA]; rw [hImp, hB, hA]
  have hKAB : evalMat fKAB = KAB := by dsimp only [fKAB, KAB]; rw [hImp, hA, hBA]
  have hKAA : evalMat fKAA = KAA := by dsimp only [fKAA, KAA]; rw [hImp, hA, hB]
  have hC : evalMat fC = C := by dsimp only [fC, C]; rw [hImp, hKAA, hB]
  have hSABA : evalMat fSABA = SABA := by dsimp only [fSABA, SABA]; rw [hImp, hKAB, hC]
  exact ⟨hA, hB, hBA, hKAB, hKAA, hC, hSABA⟩

/-- **Concrete finite-field non-vacuity witness over $\mathbb{F}_5$**:
explicit edge-variable assignment $r : \mathrm{PropEdgeVar}\,\mathrm{PropVar3} \to \mathbb{F}_5$
with $r(I_2) \neq 0$ for which both the schematic substitution-plus-MP derivation
`hilbertSubstSelfImpDeriv` and the direct Hilbert derivation `hilbertSelfImpDeriv (.var .x)`
produce the exact evaluated fingerprint of $x \to x$, and distinguish $x \to x$ from $x$. -/
theorem hilbertSelfImp_eval_zmod5_witness :
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ r : PropEdgeVar PropVar3 → ZMod 5,
      r .impRight ≠ 0 ∧
      hilbertSubstSelfImpDeriv.derivedFingerprint r =
        (PropFormula.imp (.var .x) (.var .x)).evalFingerprint
          (R := ℤ) (Int.castRingHom (ZMod 5)) r propVar3Tuple ∧
      (hilbertSelfImpDeriv (.var PropVar3.x)).derivedFingerprint r propVar3Tuple =
        (PropFormula.imp (.var .x) (.var .x)).evalFingerprint
          (R := ℤ) (Int.castRingHom (ZMod 5)) r propVar3Tuple ∧
      (PropFormula.imp (.var .x) (.var .x)).evalFingerprint
          (R := ℤ) (Int.castRingHom (ZMod 5)) r propVar3Tuple ≠
        (PropFormula.var PropVar3.x).evalFingerprint
          (R := ℤ) (Int.castRingHom (ZMod 5)) r propVar3Tuple := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let r : PropEdgeVar PropVar3 → ZMod 5 := fun e ↦
    match e with
    | .atomVar .x => 2
    | .atomVar .y => 3
    | .atomVar .z => 4
    | .negNode => 1
    | .negChild => 1
    | .impNode => 1
    | .impLeft => 2
    | .impRight => 3
  have hr : r .impRight ≠ 0 := by
    change (3 : ZMod 5) ≠ 0
    decide
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · exact HilbertSubstDeriv.derivedFingerprint_eq_evalFingerprint
      r hr propVar3Tuple_injective hilbertSubstSelfImpDeriv
  · exact HilbertDeriv.evalFingerprint_sound
      r hr propVar3Tuple (hilbertSelfImpDeriv (.var PropVar3.x))
  · intro heq
    have h00 := congrArg (fun fp : PropFingerprint (ZMod 5) 3 ↦ fp.mat 0 0) heq
    simp only [PropFormula.evalFingerprint_mat, PropFormula.encodeMatrix_imp,
      PropFormula.encodeMatrix_var, map_eval₂_add, map_eval₂_mul, map_eval₂_elemMatrixVar,
      Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, elemMatrix_zero_zero,
      elemMatrix_zero_one, elemMatrix_one_zero, r] at h00
    revert h00
    decide

end HilbertProofExample

end Papers.arxiv_2506_21114
