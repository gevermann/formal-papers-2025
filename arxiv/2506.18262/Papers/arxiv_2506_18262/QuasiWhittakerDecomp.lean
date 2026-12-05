module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Li, Cunguang Cheng, Shiyuan Liu,
   Rencai Lü, Kaiming Zhao, Yueqiang Zhao, "Simple smooth modules over the Lie algebras of
   polynomial vector fields", arXiv:2506.18262, https://arxiv.org/abs/2506.18262, DOI:
   https://doi.org/10.1112/jlms.70543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2506_18262.Defs

import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# Degree-Zero and Degree-One Decomposition and Characters of `W_2^+`

This module formalizes the explicit degree-`0` and degree-`1` structure of the non-negative
two-variable polynomial Witt subalgebra `𝔤_{≥ 0} = wittGe K (Fin 2) 0`, its irreducible `𝔤_0`-module
decomposition `𝔤_1 = V(3) ⊕ V(1)`, the derived-ideal identity `[𝔤_{≥ 1}, 𝔤_{≥ 1}] = 𝔤_{≥ 2}`, and
the parameterization of Lie characters `φ : 𝔤_{≥ 1} → K` from the first half of Section 7.2 of
`arXiv:2506.18262` (`smooth-module-over-Witt-algebra-1-23.tex`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_18262.wittZeroSub`,
  `Papers.arxiv_2506_18262.isCompl_wittZeroSub_wittGeIdeal_one`,
  `Papers.arxiv_2506_18262.witt2E`, `Papers.arxiv_2506_18262.witt2I`,
  `Papers.arxiv_2506_18262.witt2H`, `Papers.arxiv_2506_18262.witt2F`,
  `Papers.arxiv_2506_18262.wittZeroSubBasis`
* `Papers.arxiv_2506_18262.witt2P0`, `Papers.arxiv_2506_18262.witt2P1`,
  `Papers.arxiv_2506_18262.witt2P2`, `Papers.arxiv_2506_18262.witt2P3`,
  `Papers.arxiv_2506_18262.witt2Q0`, `Papers.arxiv_2506_18262.witt2Q1`,
  `Papers.arxiv_2506_18262.witt2DegOne`, `Papers.arxiv_2506_18262.witt2DegOneBasis`
* `Papers.arxiv_2506_18262.witt2V3`, `Papers.arxiv_2506_18262.witt2V1`,
  `Papers.arxiv_2506_18262.isCompl_witt2V3_witt2V1`,
  `Papers.arxiv_2506_18262.isIrreducible_witt2V3`,
  `Papers.arxiv_2506_18262.isIrreducible_witt2V1`
* `Papers.arxiv_2506_18262.lie_top_top_wittGeIdeal_one_eq`,
  `Papers.arxiv_2506_18262.lieCharacter_wittGeIdeal_one_eq_zero_of_mem_wittGeIdeal_two`,
  `Papers.arxiv_2506_18262.mkWitt2Char`,
  `Papers.arxiv_2506_18262.lieCharacter_wittGeIdeal_one_eq_mkWitt2Char`,
  `Papers.arxiv_2506_18262.existsUnique_lieCharacter_wittGeIdeal_one`

## Source correspondence

In `smooth-module-over-Witt-algebra-1-23.tex` (`arXiv:2506.18262`):
* Section 7.2, `𝔤_0` and `𝔤_1` generators and `𝔤_0`-decomposition `𝔤_1 = V(3) ⊕ V(1)`
  (L1069–1085): `wittZeroSub`, `witt2E`..`witt2F`, `wittZeroSubBasis`, `witt2P0`..`witt2Q1`,
  `witt2DegOne`, `witt2DegOneBasis`, `witt2V3`, `witt2V1`, `isCompl_witt2V3_witt2V1`,
  `isIrreducible_witt2V3`, `isIrreducible_witt2V1`.
* Section 7.2, `[𝔤_{≥ 1}, 𝔤_{≥ 1}] = 𝔤_{≥ 2}` and Lie characters of `𝔤_{≥ 1}` (L1089):
  `lie_top_top_wittGeIdeal_one_eq`,
  `lieCharacter_wittGeIdeal_one_eq_zero_of_mem_wittGeIdeal_two`, `mkWitt2Char`,
  `lieCharacter_wittGeIdeal_one_eq_mkWitt2Char`, `existsUnique_lieCharacter_wittGeIdeal_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_18262

open MvPolynomial

/-! ## Section 7.2.1: Explicit generators of `𝔤_0` and `𝔤_1` for `W_2^+` -/

section Witt2Structure

variable (K : Type*) [CommRing K]

local notation "W₂" => Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)
local notation "G₀" => wittGe K (Fin 2) 0
local notation "B₁" => LieIdeal.toLieSubalgebra K (wittGe K (Fin 2) 0) (wittGeIdeal K (Fin 2) 1)

/-- The degree-`0` Lie subalgebra `𝔤_0` viewed inside `𝔤_{≥ 0} = wittGe K (Fin 2) 0`. -/
def wittZeroSub : LieSubalgebra K G₀ where
  carrier := { D | (D : W₂) ∈ wittZero K (Fin 2) }
  add_mem' {_ _} h₁ h₂ := (wittZero K (Fin 2)).add_mem h₁ h₂
  zero_mem' := (wittZero K (Fin 2)).zero_mem
  smul_mem' c {_} hD := (wittZero K (Fin 2)).smul_mem c hD
  lie_mem' {_ _} h₁ h₂ := (wittZero K (Fin 2)).lie_mem h₁ h₂

@[simp, grind =]
theorem mem_wittZeroSub_iff {D : G₀} :
    D ∈ wittZeroSub K ↔ (D : W₂) ∈ wittZero K (Fin 2) := by
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- `wittZeroSub K` and `wittGeIdeal K (Fin 2) 1` are complementary submodules of `𝔤_{≥ 0}`. -/
theorem isCompl_wittZeroSub_wittGeIdeal_one :
    IsCompl (wittZeroSub K : Submodule K G₀) (wittGeIdeal K (Fin 2) 1 : Submodule K G₀) := by
  refine ⟨Submodule.disjoint_def.mpr fun D h0 h1 ↦ Subtype.ext ?_,
    codisjoint_iff_le_sup.mpr fun D _ ↦ ?_⟩
  · ext i α
    change (D.1 (X i)).coeff α = ((0 : W₂) (X i)).coeff α
    rw [zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hα : α.degree = 1
    · exact h1 i α (by omega)
    · exact h0 i α (by omega)
  · let M := wittGeZeroToMatrix K (Fin 2) D
    let D₀ : G₀ := ⟨((wittZeroLieEquivMatrix K (Fin 2)).symm M).1,
      wittPiece_le_wittGe K (Fin 2) le_rfl ((wittZeroLieEquivMatrix K (Fin 2)).symm M).2⟩
    have hD₀ : D₀ ∈ (wittZeroSub K : Submodule K G₀) :=
      ((wittZeroLieEquivMatrix K (Fin 2)).symm M).2
    have hD₁ : D - D₀ ∈ wittGeIdeal K (Fin 2) 1 := by
      rw [← ker_wittGeZeroToMatrix K (Fin 2), LieHom.mem_ker, map_sub, sub_eq_zero]
      ext i j
      exact (congrFun (congrFun ((wittZeroLieEquivMatrix K (Fin 2)).apply_symm_apply M) i) j).symm
    exact Submodule.mem_sup.mpr ⟨D₀, hD₀, D - D₀, hD₁, add_sub_cancel D₀ D⟩

variable {K}

/-- Degree-`0` generator `e = t_0 ∂_1` in `wittGe K (Fin 2) 0`. -/
def witt2E : G₀ :=
  ⟨derivationMonomial K (Finsupp.single (0 : Fin 2) 1) 1,
    derivationMonomial_mem_wittGe K (Fin 2) (by simp) 1⟩

/-- Degree-`0` Euler generator `I = t_0 ∂_0 + t_1 ∂_1` in `wittGe K (Fin 2) 0`. -/
def witt2I : G₀ := ⟨wittEuler K (Fin 2), wittEuler_mem_wittGe_zero K (Fin 2)⟩

/-- Degree-`0` Cartan generator `h = t_0 ∂_0 - t_1 ∂_1` in `wittGe K (Fin 2) 0`. -/
def witt2H : G₀ :=
  ⟨derivationMonomial K (Finsupp.single (0 : Fin 2) 1) 0 -
      derivationMonomial K (Finsupp.single (1 : Fin 2) 1) 1,
    (wittGe K (Fin 2) 0).sub_mem (derivationMonomial_mem_wittGe K (Fin 2) (by simp) 0)
      (derivationMonomial_mem_wittGe K (Fin 2) (by simp) 1)⟩

/-- Degree-`0` generator `f = t_1 ∂_0` in `wittGe K (Fin 2) 0`. -/
def witt2F : G₀ :=
  ⟨derivationMonomial K (Finsupp.single (1 : Fin 2) 1) 0,
    derivationMonomial_mem_wittGe K (Fin 2) (by simp) 0⟩

@[simp]
theorem coe_witt2E :
    ((witt2E : G₀) : W₂) = derivationMonomial K (Finsupp.single (0 : Fin 2) 1) 1 := by
  rfl

@[simp]
theorem coe_witt2I : ((witt2I : G₀) : W₂) = wittEuler K (Fin 2) := by
  rfl

@[simp]
theorem coe_witt2H :
    ((witt2H : G₀) : W₂) =
      derivationMonomial K (Finsupp.single (0 : Fin 2) 1) 0 -
        derivationMonomial K (Finsupp.single (1 : Fin 2) 1) 1 := by
  rfl

@[simp]
theorem coe_witt2F :
    ((witt2F : G₀) : W₂) = derivationMonomial K (Finsupp.single (1 : Fin 2) 1) 0 := by
  rfl

/-- `witt2E` belongs to `wittZeroSub K`. -/
theorem witt2E_mem_wittZeroSub : (witt2E : G₀) ∈ wittZeroSub K := by
  rw [mem_wittZeroSub_iff, coe_witt2E]
  exact derivationMonomial_single_mem_wittZero K (Fin 2) 0 1

/-- `witt2I` belongs to `wittZeroSub K`. -/
theorem witt2I_mem_wittZeroSub : (witt2I : G₀) ∈ wittZeroSub K := by
  rw [mem_wittZeroSub_iff, coe_witt2I]
  exact wittEuler_mem_wittZero K (Fin 2)

/-- `witt2H` belongs to `wittZeroSub K`. -/
theorem witt2H_mem_wittZeroSub : (witt2H : G₀) ∈ wittZeroSub K := by
  rw [mem_wittZeroSub_iff, coe_witt2H]
  exact (wittZero K (Fin 2)).sub_mem (derivationMonomial_single_mem_wittZero K (Fin 2) 0 0)
    (derivationMonomial_single_mem_wittZero K (Fin 2) 1 1)

/-- `witt2F` belongs to `wittZeroSub K`. -/
theorem witt2F_mem_wittZeroSub : (witt2F : G₀) ∈ wittZeroSub K := by
  rw [mem_wittZeroSub_iff, coe_witt2F]
  exact derivationMonomial_single_mem_wittZero K (Fin 2) 1 0

private abbrev e00 : Fin 2 →₀ ℕ := Finsupp.single 0 2
private abbrev e01 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
private abbrev e11 : Fin 2 →₀ ℕ := Finsupp.single 1 2

private lemma e00_ne_e01 : e00 ≠ e01 := fun h ↦ by
  simpa [e00, e01] using DFunLike.congr_fun h 1
private lemma e00_ne_e11 : e00 ≠ e11 := fun h ↦ by
  simpa [e00, e11] using DFunLike.congr_fun h 0
private lemma e01_ne_e11 : e01 ≠ e11 := fun h ↦ by
  simpa [e01, e11] using DFunLike.congr_fun h 0

private def mkB1 (D : W₂) (h : D ∈ wittPiece K (Fin 2) 1) : B₁ :=
  ⟨⟨D, wittPiece_le_wittGe K (Fin 2) (by norm_num) h⟩, wittPiece_le_wittGe K (Fin 2) le_rfl h⟩

private lemma dm_p1 {α : Fin 2 →₀ ℕ} (hα : α.degree = 2) (i : Fin 2) :
    derivationMonomial K α i ∈ wittPiece K (Fin 2) 1 :=
  derivationMonomial_mem_wittPiece K (Fin 2) (by omega) i

/-- Degree-`1` generator `p_0 = t_0² ∂_1` in `(wittGeIdeal K (Fin 2) 1).toLieSubalgebra`. -/
def witt2P0 : B₁ := mkB1 (derivationMonomial K e00 1) (dm_p1 (by simp [e00]) 1)

/-- Degree-`1` generator `p_1 = 2 t_0 t_1 ∂_1 - t_0² ∂_0` in
`(wittGeIdeal K (Fin 2) 1).toLieSubalgebra`. -/
def witt2P1 : B₁ :=
  mkB1 ((2 : K) • derivationMonomial K e01 1 - derivationMonomial K e00 0) <|
    (wittPiece K (Fin 2) 1).sub_mem ((wittPiece K (Fin 2) 1).smul_mem _ (dm_p1 (by simp [e01]) 1))
      (dm_p1 (by simp [e00]) 0)

/-- Degree-`1` generator `p_2 = 2 t_1² ∂_1 - 4 t_0 t_1 ∂_0` in
`(wittGeIdeal K (Fin 2) 1).toLieSubalgebra`. -/
def witt2P2 : B₁ :=
  mkB1 ((2 : K) • derivationMonomial K e11 1 - (4 : K) • derivationMonomial K e01 0) <|
    (wittPiece K (Fin 2) 1).sub_mem ((wittPiece K (Fin 2) 1).smul_mem _ (dm_p1 (by simp [e11]) 1))
      ((wittPiece K (Fin 2) 1).smul_mem _ (dm_p1 (by simp [e01]) 0))

/-- Degree-`1` generator `p_3 = -6 t_1² ∂_0` in `(wittGeIdeal K (Fin 2) 1).toLieSubalgebra`. -/
def witt2P3 : B₁ :=
  mkB1 ((-6 : K) • derivationMonomial K e11 0) <|
    (wittPiece K (Fin 2) 1).smul_mem _ (dm_p1 (by simp [e11]) 0)

/-- Degree-`1` generator `q_0 = t_0² ∂_0 + t_0 t_1 ∂_1` in
`(wittGeIdeal K (Fin 2) 1).toLieSubalgebra`. -/
def witt2Q0 : B₁ :=
  mkB1 (derivationMonomial K e00 0 + derivationMonomial K e01 1) <|
    (wittPiece K (Fin 2) 1).add_mem (dm_p1 (by simp [e00]) 0) (dm_p1 (by simp [e01]) 1)

/-- Degree-`1` generator `q_1 = t_1² ∂_1 + t_0 t_1 ∂_0` in
`(wittGeIdeal K (Fin 2) 1).toLieSubalgebra`. -/
def witt2Q1 : B₁ :=
  mkB1 (derivationMonomial K e11 1 + derivationMonomial K e01 0) <|
    (wittPiece K (Fin 2) 1).add_mem (dm_p1 (by simp [e11]) 1) (dm_p1 (by simp [e01]) 0)

@[simp]
theorem coe_witt2P0 :
    (((witt2P0 : B₁) : G₀) : W₂) = derivationMonomial K (Finsupp.single 0 2) 1 := by
  rfl

@[simp]
theorem coe_witt2P1 :
    (((witt2P1 : B₁) : G₀) : W₂) =
      (2 : K) • derivationMonomial K (Finsupp.single 0 1 + Finsupp.single 1 1) 1 -
        derivationMonomial K (Finsupp.single 0 2) 0 := by
  rfl

@[simp]
theorem coe_witt2P2 :
    (((witt2P2 : B₁) : G₀) : W₂) =
      (2 : K) • derivationMonomial K (Finsupp.single 1 2) 1 -
        (4 : K) • derivationMonomial K (Finsupp.single 0 1 + Finsupp.single 1 1) 0 := by
  rfl

@[simp]
theorem coe_witt2P3 :
    (((witt2P3 : B₁) : G₀) : W₂) = (-6 : K) • derivationMonomial K (Finsupp.single 1 2) 0 := by
  rfl

@[simp]
theorem coe_witt2Q0 :
    (((witt2Q0 : B₁) : G₀) : W₂) =
      derivationMonomial K (Finsupp.single 0 2) 0 +
        derivationMonomial K (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
  rfl

@[simp]
theorem coe_witt2Q1 :
    (((witt2Q1 : B₁) : G₀) : W₂) =
      derivationMonomial K (Finsupp.single 1 2) 1 +
        derivationMonomial K (Finsupp.single 0 1 + Finsupp.single 1 1) 0 := by
  rfl

private lemma witt2P0_p1 : (((witt2P0 : B₁) : G₀) : W₂) ∈ wittPiece K (Fin 2) 1 :=
  dm_p1 (by simp [e00]) 1
private lemma witt2P1_p1 : (((witt2P1 : B₁) : G₀) : W₂) ∈ wittPiece K (Fin 2) 1 :=
  (wittPiece K (Fin 2) 1).sub_mem ((wittPiece K (Fin 2) 1).smul_mem _ (dm_p1 (by simp [e01]) 1))
    (dm_p1 (by simp [e00]) 0)
private lemma witt2P2_p1 : (((witt2P2 : B₁) : G₀) : W₂) ∈ wittPiece K (Fin 2) 1 :=
  (wittPiece K (Fin 2) 1).sub_mem ((wittPiece K (Fin 2) 1).smul_mem _ (dm_p1 (by simp [e11]) 1))
    ((wittPiece K (Fin 2) 1).smul_mem _ (dm_p1 (by simp [e01]) 0))
private lemma witt2P3_p1 : (((witt2P3 : B₁) : G₀) : W₂) ∈ wittPiece K (Fin 2) 1 :=
  (wittPiece K (Fin 2) 1).smul_mem _ (dm_p1 (by simp [e11]) 0)
private lemma witt2Q0_p1 : (((witt2Q0 : B₁) : G₀) : W₂) ∈ wittPiece K (Fin 2) 1 :=
  (wittPiece K (Fin 2) 1).add_mem (dm_p1 (by simp [e00]) 0) (dm_p1 (by simp [e01]) 1)
private lemma witt2Q1_p1 : (((witt2Q1 : B₁) : G₀) : W₂) ∈ wittPiece K (Fin 2) 1 :=
  (wittPiece K (Fin 2) 1).add_mem (dm_p1 (by simp [e11]) 1) (dm_p1 (by simp [e01]) 0)

private def qpoly (a b c d e : ℤ) : MvPolynomial (Fin 2) K :=
  (a : MvPolynomial (Fin 2) K) * X 0 + (b : MvPolynomial (Fin 2) K) * X 1 +
  (c : MvPolynomial (Fin 2) K) * X 0 ^ 2 + (d : MvPolynomial (Fin 2) K) * (X 0 * X 1) +
  (e : MvPolynomial (Fin 2) K) * X 1 ^ 2

private def lpoly0 (a c d : ℤ) : MvPolynomial (Fin 2) K :=
  (a : MvPolynomial (Fin 2) K) + 2 * (c : MvPolynomial (Fin 2) K) * X 0 +
  (d : MvPolynomial (Fin 2) K) * X 1

private def lpoly1 (b d e : ℤ) : MvPolynomial (Fin 2) K :=
  (b : MvPolynomial (Fin 2) K) + (d : MvPolynomial (Fin 2) K) * X 0 +
  2 * (e : MvPolynomial (Fin 2) K) * X 1

private def IsQuad (D : G₀) (a0 b0 c0 d0 e0 a1 b1 c1 d1 e1 : ℤ) : Prop :=
  D.1 (X 0) = qpoly a0 b0 c0 d0 e0 ∧ D.1 (X 1) = qpoly a1 b1 c1 d1 e1

private lemma pderiv0_qpoly (a b c d e : ℤ) :
    pderiv (0 : Fin 2) (qpoly (K := K) a b c d e) = lpoly0 a c d := by
  have hz : ∀ n : ℤ, pderiv (0 : Fin 2) (n : MvPolynomial (Fin 2) K) = 0 := fun n ↦ by
    rw [← map_intCast (C (R := K) (σ := Fin 2)) n]; exact pderiv_C
  have hX1 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  simp only [qpoly, lpoly0, map_add, Derivation.leibniz, sq, smul_eq_mul, hz, pderiv_X_self, hX1]
  ring

private lemma pderiv1_qpoly (a b c d e : ℤ) :
    pderiv (1 : Fin 2) (qpoly (K := K) a b c d e) = lpoly1 b d e := by
  have hz : ∀ n : ℤ, pderiv (1 : Fin 2) (n : MvPolynomial (Fin 2) K) = 0 := fun n ↦ by
    rw [← map_intCast (C (R := K) (σ := Fin 2)) n]; exact pderiv_C
  have hX0 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  simp only [qpoly, lpoly1, map_add, Derivation.leibniz, sq, smul_eq_mul, hz, pderiv_X_self, hX0]
  ring

private lemma quad_bracket_eq {A B C : G₀}
    {a0 b0 c0 d0 e0 a1 b1 c1 d1 e1 u0 v0 w0 x0 y0 u1 v1 w1 x1 y1
      p0 q0 r0 s0 t0 p1 q1 r1 s1 t1 : ℤ}
    (hA : IsQuad A a0 b0 c0 d0 e0 a1 b1 c1 d1 e1)
    (hB : IsQuad B u0 v0 w0 x0 y0 u1 v1 w1 x1 y1)
    (hC : IsQuad C p0 q0 r0 s0 t0 p1 q1 r1 s1 t1)
    (h0 : qpoly (K := K) a0 b0 c0 d0 e0 * lpoly0 u0 w0 x0 +
        qpoly (K := K) a1 b1 c1 d1 e1 * lpoly1 v0 x0 y0 -
        (qpoly (K := K) u0 v0 w0 x0 y0 * lpoly0 a0 c0 d0 +
        qpoly (K := K) u1 v1 w1 x1 y1 * lpoly1 b0 d0 e0) =
        qpoly (K := K) p0 q0 r0 s0 t0)
    (h1 : qpoly (K := K) a0 b0 c0 d0 e0 * lpoly0 u1 w1 x1 +
        qpoly (K := K) a1 b1 c1 d1 e1 * lpoly1 v1 x1 y1 -
        (qpoly (K := K) u0 v0 w0 x0 y0 * lpoly0 a1 c1 d1 +
        qpoly (K := K) u1 v1 w1 x1 y1 * lpoly1 b1 d1 e1) =
        qpoly (K := K) p1 q1 r1 s1 t1) : ⁅A, B⁆ = C := by
  have evalA : ∀ f, A.1 f =
      qpoly a0 b0 c0 d0 e0 * pderiv 0 f + qpoly a1 b1 c1 d1 e1 * pderiv 1 f := fun f ↦ by
    conv_lhs => rw [derivation_eq_sum_pderiv K (Fin 2) A.1]
    simp only [Fin.sum_univ_two, add_apply, smul_apply, hA.1, hA.2, smul_eq_mul]
  have evalB : ∀ f, B.1 f =
      qpoly u0 v0 w0 x0 y0 * pderiv 0 f + qpoly u1 v1 w1 x1 y1 * pderiv 1 f := fun f ↦ by
    conv_lhs => rw [derivation_eq_sum_pderiv K (Fin 2) B.1]
    simp only [Fin.sum_univ_two, add_apply, smul_apply, hB.1, hB.2, smul_eq_mul]
  apply Subtype.ext
  refine MvPolynomial.derivation_ext fun k ↦ ?_
  fin_cases k
  · change ⁅A, B⁆.1 (X 0) = C.1 (X 0)
    rw [LieSubalgebra.coe_bracket, Derivation.commutator_apply, hB.1, hA.1, evalA, evalB,
      pderiv0_qpoly, pderiv1_qpoly, pderiv0_qpoly, pderiv1_qpoly, hC.1, h0]
  · change ⁅A, B⁆.1 (X 1) = C.1 (X 1)
    rw [LieSubalgebra.coe_bracket, Derivation.commutator_apply, hB.2, hA.2, evalA, evalB,
      pderiv0_qpoly, pderiv1_qpoly, pderiv0_qpoly, pderiv1_qpoly, hC.2, h1]

private lemma isQuad_zero : IsQuad (0 : G₀) 0 0 0 0 0 0 0 0 0 0 :=
  ⟨by simp [qpoly], by simp [qpoly]⟩

private lemma isQuad_smul (c : K) (n : ℤ) (hc : c = (n : K)) {D : G₀}
    {a0 b0 c0 d0 e0 a1 b1 c1 d1 e1 : ℤ}
    (h : IsQuad D a0 b0 c0 d0 e0 a1 b1 c1 d1 e1) :
    IsQuad (c • D) (n * a0) (n * b0) (n * c0) (n * d0) (n * e0)
      (n * a1) (n * b1) (n * c1) (n * d1) (n * e1) :=
  ⟨by simp only [hc, SetLike.val_smul, smul_apply, h.1, qpoly, Algebra.smul_def, map_intCast,
      Int.cast_mul]; ring,
   by simp only [hc, SetLike.val_smul, smul_apply, h.2, qpoly, Algebra.smul_def, map_intCast,
      Int.cast_mul]; ring⟩

private lemma isQuad_neg {D : G₀} {a0 b0 c0 d0 e0 a1 b1 c1 d1 e1 : ℤ}
    (h : IsQuad D a0 b0 c0 d0 e0 a1 b1 c1 d1 e1) :
    IsQuad (-D) (-a0) (-b0) (-c0) (-d0) (-e0) (-a1) (-b1) (-c1) (-d1) (-e1) := by
  simpa only [neg_one_smul, neg_one_mul] using isQuad_smul (-1) (-1) (by norm_num) h

private lemma mon_e00 : (monomial e00 (1 : K) : MvPolynomial (Fin 2) K) = X 0 ^ 2 := by
  rw [sq, X, monomial_mul_monomial, mul_one, ← Finsupp.single_add]
private lemma mon_e01 : (monomial e01 (1 : K) : MvPolynomial (Fin 2) K) = X 0 * X 1 := by
  rw [X, X, monomial_mul_monomial, mul_one]
private lemma mon_e11 : (monomial e11 (1 : K) : MvPolynomial (Fin 2) K) = X 1 ^ 2 := by
  rw [sq, X, monomial_mul_monomial, mul_one, ← Finsupp.single_add]

private lemma witt2E_q : IsQuad (witt2E : G₀) 0 0 0 0 0 1 0 0 0 0 :=
  ⟨by rw [coe_witt2E, derivationMonomial_X_of_ne _ _ (by decide)]; simp [qpoly],
   by rw [coe_witt2E, derivationMonomial_X_self]; simp [qpoly, X]⟩
private lemma witt2H_q : IsQuad (witt2H : G₀) 1 0 0 0 0 0 (-1) 0 0 0 :=
  ⟨by rw [coe_witt2H, sub_apply, derivationMonomial_X_self,
      derivationMonomial_X_of_ne _ _ (by decide), sub_zero]; simp [qpoly, X],
   by rw [coe_witt2H, sub_apply, derivationMonomial_X_of_ne _ _ (by decide),
      derivationMonomial_X_self, zero_sub]; simp [qpoly, X]⟩
private lemma witt2F_q : IsQuad (witt2F : G₀) 0 1 0 0 0 0 0 0 0 0 :=
  ⟨by rw [coe_witt2F, derivationMonomial_X_self]; simp [qpoly, X],
   by rw [coe_witt2F, derivationMonomial_X_of_ne _ _ (by decide)]; simp [qpoly]⟩
private lemma witt2P0_q : IsQuad ((witt2P0 : B₁) : G₀) 0 0 0 0 0 0 0 1 0 0 :=
  ⟨by rw [coe_witt2P0, derivationMonomial_X_of_ne _ _ (by decide)]; simp [qpoly],
   by rw [coe_witt2P0, derivationMonomial_X_self, mon_e00]; simp [qpoly]⟩
private lemma witt2P1_q : IsQuad ((witt2P1 : B₁) : G₀) 0 0 (-1) 0 0 0 0 0 2 0 :=
  ⟨by rw [coe_witt2P1, sub_apply, smul_apply, derivationMonomial_X_of_ne _ _ (by decide), smul_zero,
      zero_sub, derivationMonomial_X_self, mon_e00]; simp [qpoly],
   by rw [coe_witt2P1, sub_apply, smul_apply, derivationMonomial_X_self,
      derivationMonomial_X_of_ne _ _ (by decide), sub_zero, mon_e01, Algebra.smul_def, map_ofNat]
      simp [qpoly]⟩
private lemma witt2P2_q : IsQuad ((witt2P2 : B₁) : G₀) 0 0 0 (-4) 0 0 0 0 0 2 :=
  ⟨by rw [coe_witt2P2, sub_apply, smul_apply, smul_apply,
      derivationMonomial_X_of_ne _ _ (by decide), smul_zero, zero_sub, derivationMonomial_X_self,
      mon_e01, Algebra.smul_def, map_ofNat]; simp [qpoly],
   by rw [coe_witt2P2, sub_apply, smul_apply, smul_apply, derivationMonomial_X_self,
      derivationMonomial_X_of_ne _ _ (by decide), smul_zero, sub_zero, mon_e11, Algebra.smul_def,
      map_ofNat]; simp [qpoly]⟩
private lemma witt2P3_q : IsQuad ((witt2P3 : B₁) : G₀) 0 0 0 0 (-6) 0 0 0 0 0 :=
  ⟨by rw [coe_witt2P3, smul_apply, derivationMonomial_X_self, mon_e11, neg_smul, Algebra.smul_def,
      map_ofNat]; simp [qpoly],
   by rw [coe_witt2P3, smul_apply, derivationMonomial_X_of_ne _ _ (by decide), smul_zero]
      simp [qpoly]⟩
private lemma witt2Q0_q : IsQuad ((witt2Q0 : B₁) : G₀) 0 0 1 0 0 0 0 0 1 0 :=
  ⟨by rw [coe_witt2Q0, add_apply, derivationMonomial_X_self,
      derivationMonomial_X_of_ne _ _ (by decide), add_zero, mon_e00]; simp [qpoly],
   by rw [coe_witt2Q0, add_apply, derivationMonomial_X_of_ne _ _ (by decide), zero_add,
      derivationMonomial_X_self, mon_e01]; simp [qpoly]⟩
private lemma witt2Q1_q : IsQuad ((witt2Q1 : B₁) : G₀) 0 0 0 1 0 0 0 0 0 1 :=
  ⟨by rw [coe_witt2Q1, add_apply, derivationMonomial_X_of_ne _ _ (by decide), zero_add,
      derivationMonomial_X_self, mon_e01]; simp [qpoly],
   by rw [coe_witt2Q1, add_apply, derivationMonomial_X_self,
      derivationMonomial_X_of_ne _ _ (by decide), add_zero, mon_e11]; simp [qpoly]⟩

private lemma lie_witt2I_of_p1 {x : G₀} (hx : (x : W₂) ∈ wittPiece K (Fin 2) 1) :
    ⁅(witt2I : G₀), x⁆ = x := Subtype.ext <| by
  change ⁅wittEuler K (Fin 2), x.1⁆ = x.1
  rw [lie_wittEuler_of_mem_wittPiece K (Fin 2) hx, Int.cast_one, one_smul]

/-! ### Bracket table between `{e, I, h, f}` and `{p_0, p_1, p_2, p_3, q_0, q_1}` -/

/-- `[e, p_0] = 0`. -/
theorem lie_witt2E_witt2P0 : ⁅(witt2E : G₀), ((witt2P0 : B₁) : G₀)⁆ = 0 :=
  quad_bracket_eq witt2E_q witt2P0_q isQuad_zero (by dsimp only [qpoly, lpoly0, lpoly1]; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; ring)

/-- `[e, p_1] = 3 p_0`. -/
theorem lie_witt2E_witt2P1 :
    ⁅(witt2E : G₀), ((witt2P1 : B₁) : G₀)⁆ = (3 : K) • ((witt2P0 : B₁) : G₀) :=
  quad_bracket_eq witt2E_q witt2P1_q (isQuad_smul 3 3 (by norm_num) witt2P0_q)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[e, p_2] = 4 p_1`. -/
theorem lie_witt2E_witt2P2 :
    ⁅(witt2E : G₀), ((witt2P2 : B₁) : G₀)⁆ = (4 : K) • ((witt2P1 : B₁) : G₀) :=
  quad_bracket_eq witt2E_q witt2P2_q (isQuad_smul 4 4 (by norm_num) witt2P1_q)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[e, p_3] = 3 p_2`. -/
theorem lie_witt2E_witt2P3 :
    ⁅(witt2E : G₀), ((witt2P3 : B₁) : G₀)⁆ = (3 : K) • ((witt2P2 : B₁) : G₀) :=
  quad_bracket_eq witt2E_q witt2P3_q (isQuad_smul 3 3 (by norm_num) witt2P2_q)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[e, q_0] = 0`. -/
theorem lie_witt2E_witt2Q0 : ⁅(witt2E : G₀), ((witt2Q0 : B₁) : G₀)⁆ = 0 :=
  quad_bracket_eq witt2E_q witt2Q0_q isQuad_zero
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[e, q_1] = q_0`. -/
theorem lie_witt2E_witt2Q1 : ⁅(witt2E : G₀), ((witt2Q1 : B₁) : G₀)⁆ = ((witt2Q0 : B₁) : G₀) :=
  quad_bracket_eq witt2E_q witt2Q1_q witt2Q0_q
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[I, p_0] = p_0`. -/
theorem lie_witt2I_witt2P0 : ⁅(witt2I : G₀), ((witt2P0 : B₁) : G₀)⁆ = ((witt2P0 : B₁) : G₀) :=
  lie_witt2I_of_p1 witt2P0_p1
/-- `[I, p_1] = p_1`. -/
theorem lie_witt2I_witt2P1 : ⁅(witt2I : G₀), ((witt2P1 : B₁) : G₀)⁆ = ((witt2P1 : B₁) : G₀) :=
  lie_witt2I_of_p1 witt2P1_p1
/-- `[I, p_2] = p_2`. -/
theorem lie_witt2I_witt2P2 : ⁅(witt2I : G₀), ((witt2P2 : B₁) : G₀)⁆ = ((witt2P2 : B₁) : G₀) :=
  lie_witt2I_of_p1 witt2P2_p1
/-- `[I, p_3] = p_3`. -/
theorem lie_witt2I_witt2P3 : ⁅(witt2I : G₀), ((witt2P3 : B₁) : G₀)⁆ = ((witt2P3 : B₁) : G₀) :=
  lie_witt2I_of_p1 witt2P3_p1
/-- `[I, q_0] = q_0`. -/
theorem lie_witt2I_witt2Q0 : ⁅(witt2I : G₀), ((witt2Q0 : B₁) : G₀)⁆ = ((witt2Q0 : B₁) : G₀) :=
  lie_witt2I_of_p1 witt2Q0_p1
/-- `[I, q_1] = q_1`. -/
theorem lie_witt2I_witt2Q1 : ⁅(witt2I : G₀), ((witt2Q1 : B₁) : G₀)⁆ = ((witt2Q1 : B₁) : G₀) :=
  lie_witt2I_of_p1 witt2Q1_p1

/-- `[h, p_0] = 3 p_0`. -/
theorem lie_witt2H_witt2P0 :
    ⁅(witt2H : G₀), ((witt2P0 : B₁) : G₀)⁆ = (3 : K) • ((witt2P0 : B₁) : G₀) :=
  quad_bracket_eq witt2H_q witt2P0_q (isQuad_smul 3 3 (by norm_num) witt2P0_q)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[h, p_1] = p_1`. -/
theorem lie_witt2H_witt2P1 : ⁅(witt2H : G₀), ((witt2P1 : B₁) : G₀)⁆ = ((witt2P1 : B₁) : G₀) :=
  quad_bracket_eq witt2H_q witt2P1_q witt2P1_q
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[h, p_2] = -p_2`. -/
theorem lie_witt2H_witt2P2 : ⁅(witt2H : G₀), ((witt2P2 : B₁) : G₀)⁆ = -((witt2P2 : B₁) : G₀) :=
  quad_bracket_eq witt2H_q witt2P2_q (isQuad_neg witt2P2_q)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[h, p_3] = -3 p_3`. -/
theorem lie_witt2H_witt2P3 :
    ⁅(witt2H : G₀), ((witt2P3 : B₁) : G₀)⁆ = (-3 : K) • ((witt2P3 : B₁) : G₀) :=
  quad_bracket_eq witt2H_q witt2P3_q (isQuad_smul (-3) (-3) (by norm_num) witt2P3_q)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[h, q_0] = q_0`. -/
theorem lie_witt2H_witt2Q0 : ⁅(witt2H : G₀), ((witt2Q0 : B₁) : G₀)⁆ = ((witt2Q0 : B₁) : G₀) :=
  quad_bracket_eq witt2H_q witt2Q0_q witt2Q0_q
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[h, q_1] = -q_1`. -/
theorem lie_witt2H_witt2Q1 : ⁅(witt2H : G₀), ((witt2Q1 : B₁) : G₀)⁆ = -((witt2Q1 : B₁) : G₀) :=
  quad_bracket_eq witt2H_q witt2Q1_q (isQuad_neg witt2Q1_q)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[f, p_0] = p_1`. -/
theorem lie_witt2F_witt2P0 : ⁅(witt2F : G₀), ((witt2P0 : B₁) : G₀)⁆ = ((witt2P1 : B₁) : G₀) :=
  quad_bracket_eq witt2F_q witt2P0_q witt2P1_q
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[f, p_1] = p_2`. -/
theorem lie_witt2F_witt2P1 : ⁅(witt2F : G₀), ((witt2P1 : B₁) : G₀)⁆ = ((witt2P2 : B₁) : G₀) :=
  quad_bracket_eq witt2F_q witt2P1_q witt2P2_q
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[f, p_2] = p_3`. -/
theorem lie_witt2F_witt2P2 : ⁅(witt2F : G₀), ((witt2P2 : B₁) : G₀)⁆ = ((witt2P3 : B₁) : G₀) :=
  quad_bracket_eq witt2F_q witt2P2_q witt2P3_q
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[f, p_3] = 0`. -/
theorem lie_witt2F_witt2P3 : ⁅(witt2F : G₀), ((witt2P3 : B₁) : G₀)⁆ = 0 :=
  quad_bracket_eq witt2F_q witt2P3_q isQuad_zero
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[f, q_0] = q_1`. -/
theorem lie_witt2F_witt2Q0 : ⁅(witt2F : G₀), ((witt2Q0 : B₁) : G₀)⁆ = ((witt2Q1 : B₁) : G₀) :=
  quad_bracket_eq witt2F_q witt2Q0_q witt2Q1_q
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

/-- `[f, q_1] = 0`. -/
theorem lie_witt2F_witt2Q1 : ⁅(witt2F : G₀), ((witt2Q1 : B₁) : G₀)⁆ = 0 :=
  quad_bracket_eq witt2F_q witt2Q1_q isQuad_zero
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)
    (by dsimp only [qpoly, lpoly0, lpoly1]; push_cast; ring)

variable (K)

/-- The degree-`1` homogeneous piece `𝔤_1` viewed as a `wittZeroSub K`-Lie submodule of
`𝔤_{≥ 0}`. -/
def witt2DegOne : LieSubmodule K (wittZeroSub K) G₀ where
  carrier := { D | (D : W₂) ∈ wittPiece K (Fin 2) 1 }
  add_mem' {_ _} h₁ h₂ := (wittPiece K (Fin 2) 1).add_mem h₁ h₂
  zero_mem' := (wittPiece K (Fin 2) 1).zero_mem
  smul_mem' c {_} hD := (wittPiece K (Fin 2) 1).smul_mem c hD
  lie_mem {x _} hD := by
    change ⁅x.1.1, _⁆ ∈ wittPiece K (Fin 2) 1
    simpa only [zero_add] using lie_mem_wittPiece K (Fin 2) x.2 hD

@[simp, grind =]
theorem mem_witt2DegOne_iff {D : G₀} : D ∈ witt2DegOne K ↔ (D : W₂) ∈ wittPiece K (Fin 2) 1 := by
  rfl

end Witt2Structure

/-! ## Section 7.2.2: Bases, `𝔤_1 = V(3) ⊕ V(1)`, and Lie characters of `𝔤_{≥ 1}` -/

section Witt2CharZero

variable (K : Type*) [Field K] [CharZero K]

local notation "W₂" => Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)
local notation "G₀" => wittGe K (Fin 2) 0
local notation "B₁" => LieIdeal.toLieSubalgebra K (wittGe K (Fin 2) 0) (wittGeIdeal K (Fin 2) 1)

omit [CharZero K] in
private lemma coeff_dm_X (α β : Fin 2 →₀ ℕ) (i j : Fin 2) :
    (derivationMonomial K α i (X j)).coeff β = if i = j ∧ α = β then 1 else 0 := by
  rw [derivationMonomial_X]; by_cases hij : i = j
  · subst hij; simp [coeff_monomial]
  · simp [hij]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The ordered `K`-basis `![e, I, h, f]` of `wittZeroSub K`. -/
def wittZeroSubBasis : Module.Basis (Fin 4) K (wittZeroSub K) :=
  Module.Basis.ofEquivFun
    { toFun := fun D ↦
        ![(D.1.1 (X 1)).coeff (Finsupp.single 0 1),
          ((D.1.1 (X 0)).coeff (Finsupp.single 0 1) +
            (D.1.1 (X 1)).coeff (Finsupp.single 1 1)) / 2,
          ((D.1.1 (X 0)).coeff (Finsupp.single 0 1) -
            (D.1.1 (X 1)).coeff (Finsupp.single 1 1)) / 2,
          (D.1.1 (X 0)).coeff (Finsupp.single 1 1)]
      invFun := fun a ↦
        a 0 • ⟨witt2E (K := K), witt2E_mem_wittZeroSub⟩ +
        a 1 • ⟨witt2I (K := K), witt2I_mem_wittZeroSub⟩ +
        a 2 • ⟨witt2H (K := K), witt2H_mem_wittZeroSub⟩ +
        a 3 • ⟨witt2F (K := K), witt2F_mem_wittZeroSub⟩
      map_add' := fun _ _ ↦ by
        ext i; fin_cases i <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Pi.add_apply] <;>
          simp only [AddMemClass.coe_add, add_apply, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply] <;>
          ring
      map_smul' := fun _ _ ↦ by
        ext i; fin_cases i <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Pi.smul_apply,
            RingHom.id_apply] <;>
          simp only [SetLike.val_smul, smul_apply, coeff_smul, smul_eq_mul] <;> ring
      left_inv := fun D ↦ by
        apply Subtype.ext; apply Subtype.ext
        have hmat : D.1.1 = ∑ i : Fin 2, ∑ j : Fin 2,
            (D.1.1 (X j)).coeff (Finsupp.single i 1) •
              derivationMonomial K (Finsupp.single i 1) j := by
          have h := congrArg (fun x : wittZero K (Fin 2) ↦ x.1)
            ((wittZeroLieEquivMatrix K (Fin 2)).symm_apply_apply ⟨D.1.1, D.2⟩)
          simpa only [wittZeroLieEquivMatrix_symm_apply, wittZeroLieEquivMatrix_apply] using h.symm
        have h01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
          intro h; have := DFunLike.congr_fun h 0; simp at this
        ext k α; fin_cases k
        · change _ = (D.1.1 (X 0)).coeff α
          conv_rhs => rw [hmat]
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
          simp only [Fin.sum_univ_two, AddMemClass.coe_add, SetLike.val_smul, add_apply, smul_apply,
            sub_apply, coe_witt2E, coe_witt2I, coe_witt2H, coe_witt2F, wittEuler_X,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sub,
            Finsupp.sub_apply, coeff_smul, smul_eq_mul, coeff_dm_X, coeff_X,
            show (1 : Fin 2) ≠ 0 by decide, false_and, ↓reduceIte]
          rcases eq_or_ne α (Finsupp.single 0 1) with rfl | hα0
          · simp [h01.symm]; ring
          · rcases eq_or_ne α (Finsupp.single 1 1) with rfl | hα1
            · simp [h01]
            · simp [Ne.symm hα0, Ne.symm hα1]
        · change _ = (D.1.1 (X 1)).coeff α
          conv_rhs => rw [hmat]
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
          simp only [Fin.sum_univ_two, AddMemClass.coe_add, SetLike.val_smul, add_apply, smul_apply,
            sub_apply, coe_witt2E, coe_witt2I, coe_witt2H, coe_witt2F, wittEuler_X,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sub,
            Finsupp.sub_apply, coeff_smul, smul_eq_mul, coeff_dm_X, coeff_X,
            show (0 : Fin 2) ≠ 1 by decide, false_and, ↓reduceIte]
          rcases eq_or_ne α (Finsupp.single 0 1) with rfl | hα0
          · simp [h01.symm]
          · rcases eq_or_ne α (Finsupp.single 1 1) with rfl | hα1
            · simp [h01]; ring
            · simp [Ne.symm hα0, Ne.symm hα1]
      right_inv := fun a ↦ by
        ext i; fin_cases i <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
          simp only [AddMemClass.coe_add, SetLike.val_smul, add_apply, smul_apply, sub_apply,
            coe_witt2E, coe_witt2I, coe_witt2H, coe_witt2F, wittEuler_X,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sub,
            Finsupp.sub_apply, coeff_smul, smul_eq_mul, coeff_dm_X, coeff_X,
            Finsupp.single_left_inj one_ne_zero, show (0 : Fin 2) ≠ 1 by decide,
            show (1 : Fin 2) ≠ 0 by decide, and_self, and_false, false_and, ↓reduceIte] <;>
          ring }

@[simp]
theorem coe_wittZeroSubBasis_zero : (wittZeroSubBasis K 0 : G₀) = witt2E (K := K) := by
  rw [wittZeroSubBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.coe_symm_mk]
  simp

@[simp]
theorem coe_wittZeroSubBasis_one : (wittZeroSubBasis K 1 : G₀) = witt2I (K := K) := by
  rw [wittZeroSubBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.coe_symm_mk]
  simp

@[simp]
theorem coe_wittZeroSubBasis_two : (wittZeroSubBasis K 2 : G₀) = witt2H (K := K) := by
  rw [wittZeroSubBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.coe_symm_mk]
  simp

@[simp]
theorem coe_wittZeroSubBasis_three : (wittZeroSubBasis K 3 : G₀) = witt2F (K := K) := by
  rw [wittZeroSubBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.coe_symm_mk]
  simp

private def degOneP0 : witt2DegOne K := ⟨(witt2P0 (K := K) : B₁).1, witt2P0_p1⟩
private def degOneP1 : witt2DegOne K := ⟨(witt2P1 (K := K) : B₁).1, witt2P1_p1⟩
private def degOneP2 : witt2DegOne K := ⟨(witt2P2 (K := K) : B₁).1, witt2P2_p1⟩
private def degOneP3 : witt2DegOne K := ⟨(witt2P3 (K := K) : B₁).1, witt2P3_p1⟩
private def degOneQ0 : witt2DegOne K := ⟨(witt2Q0 (K := K) : B₁).1, witt2Q0_p1⟩
private def degOneQ1 : witt2DegOne K := ⟨(witt2Q1 (K := K) : B₁).1, witt2Q1_p1⟩

private lemma wittZeroSub_eq_lincomb (x : wittZeroSub K) :
    ∃ a0 a1 a2 a3 : K,
      (x : G₀) = a0 • witt2E (K := K) + a1 • witt2I (K := K) +
        a2 • witt2H (K := K) + a3 • witt2F (K := K) := by
  let c := (wittZeroSubBasis K).repr x
  refine ⟨c 0, c 1, c 2, c 3, ?_⟩
  have hsum := congrArg Subtype.val ((wittZeroSubBasis K).sum_repr x).symm
  simpa only [Fin.sum_univ_four, AddMemClass.coe_add, SetLike.val_smul,
    coe_wittZeroSubBasis_zero, coe_wittZeroSubBasis_one, coe_wittZeroSubBasis_two,
    coe_wittZeroSubBasis_three, add_assoc] using hsum

/-- The `4`-dimensional `𝔤_0`-submodule `V(3) = span_K {p_0, p_1, p_2, p_3}` of `𝔤_1`. -/
def witt2V3 : LieSubmodule K (wittZeroSub K) (witt2DegOne K) where
  carrier := { v | ∃ c0 c1 c2 c3 : K,
    (v : G₀) = c0 • (witt2P0 (K := K) : B₁) + c1 • (witt2P1 (K := K) : B₁) +
      c2 • (witt2P2 (K := K) : B₁) + c3 • (witt2P3 (K := K) : B₁) }
  add_mem' := by
    rintro u v ⟨a0, a1, a2, a3, hu⟩ ⟨b0, b1, b2, b3, hv⟩
    refine ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, ?_⟩
    rw [AddMemClass.coe_add, hu, hv]; module
  zero_mem' := ⟨0, 0, 0, 0, by simp⟩
  smul_mem' := by
    rintro r v ⟨c0, c1, c2, c3, hv⟩
    refine ⟨r * c0, r * c1, r * c2, r * c3, ?_⟩
    rw [SetLike.val_smul, hv]; module
  lie_mem := by
    rintro x v ⟨c0, c1, c2, c3, hv⟩
    obtain ⟨a0, a1, a2, a3, hx⟩ := wittZeroSub_eq_lincomb K x
    refine ⟨3 * a0 * c1 + a1 * c0 + 3 * a2 * c0,
      4 * a0 * c2 + a1 * c1 + a2 * c1 + a3 * c0,
      3 * a0 * c3 + a1 * c2 - a2 * c2 + a3 * c1,
      a1 * c3 - 3 * a2 * c3 + a3 * c2, ?_⟩
    change ⁅(x : G₀), (v : G₀)⁆ = _
    rw [hx, hv]
    simp only [add_lie, smul_lie, lie_add, lie_smul,
      lie_witt2E_witt2P0, lie_witt2E_witt2P1, lie_witt2E_witt2P2, lie_witt2E_witt2P3,
      lie_witt2I_witt2P0, lie_witt2I_witt2P1, lie_witt2I_witt2P2, lie_witt2I_witt2P3,
      lie_witt2H_witt2P0, lie_witt2H_witt2P1, lie_witt2H_witt2P2, lie_witt2H_witt2P3,
      lie_witt2F_witt2P0, lie_witt2F_witt2P1, lie_witt2F_witt2P2, lie_witt2F_witt2P3]
    module

@[simp, grind =]
theorem mem_witt2V3_iff {v : witt2DegOne K} :
    v ∈ witt2V3 K ↔ ∃ c0 c1 c2 c3 : K,
      (v : G₀) = c0 • (witt2P0 (K := K) : B₁) + c1 • (witt2P1 (K := K) : B₁) +
        c2 • (witt2P2 (K := K) : B₁) + c3 • (witt2P3 (K := K) : B₁) := by
  rfl

/-- The `2`-dimensional `𝔤_0`-submodule `V(1) = span_K {q_0, q_1}` of `𝔤_1`. -/
def witt2V1 : LieSubmodule K (wittZeroSub K) (witt2DegOne K) where
  carrier := { v | ∃ d0 d1 : K,
    (v : G₀) = d0 • (witt2Q0 (K := K) : B₁) + d1 • (witt2Q1 (K := K) : B₁) }
  add_mem' := by
    rintro u v ⟨a0, a1, hu⟩ ⟨b0, b1, hv⟩
    refine ⟨a0 + b0, a1 + b1, ?_⟩
    rw [AddMemClass.coe_add, hu, hv]; module
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro r v ⟨d0, d1, hv⟩
    refine ⟨r * d0, r * d1, ?_⟩
    rw [SetLike.val_smul, hv]; module
  lie_mem := by
    rintro x v ⟨d0, d1, hv⟩
    obtain ⟨a0, a1, a2, a3, hx⟩ := wittZeroSub_eq_lincomb K x
    refine ⟨a0 * d1 + a1 * d0 + a2 * d0, a1 * d1 - a2 * d1 + a3 * d0, ?_⟩
    change ⁅(x : G₀), (v : G₀)⁆ = _
    rw [hx, hv]
    simp only [add_lie, smul_lie, lie_add, lie_smul,
      lie_witt2E_witt2Q0, lie_witt2E_witt2Q1, lie_witt2I_witt2Q0, lie_witt2I_witt2Q1,
      lie_witt2H_witt2Q0, lie_witt2H_witt2Q1, lie_witt2F_witt2Q0, lie_witt2F_witt2Q1]
    module

@[simp, grind =]
theorem mem_witt2V1_iff {v : witt2DegOne K} :
    v ∈ witt2V1 K ↔ ∃ d0 d1 : K,
      (v : G₀) = d0 • (witt2Q0 (K := K) : B₁) + d1 • (witt2Q1 (K := K) : B₁) := by
  rfl

omit [CharZero K] in
private lemma lincomb_coeff (c0 c1 c2 c3 d0 d1 : K) (j : Fin 2) (α : Fin 2 →₀ ℕ) :
    ((c0 • witt2P0 (K := K) + c1 • witt2P1 (K := K) + c2 • witt2P2 (K := K) +
      c3 • witt2P3 (K := K) + d0 • witt2Q0 (K := K) + d1 • witt2Q1 (K := K)).1.1 (X j)).coeff α =
      c0 * (if (1 : Fin 2) = j ∧ e00 = α then 1 else 0) +
      c1 * (2 * (if (1 : Fin 2) = j ∧ e01 = α then 1 else 0) -
        (if (0 : Fin 2) = j ∧ e00 = α then 1 else 0)) +
      c2 * (2 * (if (1 : Fin 2) = j ∧ e11 = α then 1 else 0) -
        4 * (if (0 : Fin 2) = j ∧ e01 = α then 1 else 0)) +
      c3 * ((-6 : K) * (if (0 : Fin 2) = j ∧ e11 = α then 1 else 0)) +
      d0 * ((if (0 : Fin 2) = j ∧ e00 = α then 1 else 0) +
        (if (1 : Fin 2) = j ∧ e01 = α then 1 else 0)) +
      d1 * ((if (1 : Fin 2) = j ∧ e11 = α then 1 else 0) +
        (if (0 : Fin 2) = j ∧ e01 = α then 1 else 0)) := by
  simp only [AddMemClass.coe_add, SetLike.val_smul, add_apply, sub_apply, smul_apply,
    coe_witt2P0, coe_witt2P1, coe_witt2P2, coe_witt2P3, coe_witt2Q0, coe_witt2Q1,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    coeff_smul, smul_eq_mul, coeff_dm_X]

private def degOnePPart (x : B₁) : B₁ :=
  (x.1.1 (X 1)).coeff e00 • witt2P0 (K := K) +
  (((x.1.1 (X 1)).coeff e01 - (x.1.1 (X 0)).coeff e00) / 3) • witt2P1 (K := K) +
  (((x.1.1 (X 1)).coeff e11 - (x.1.1 (X 0)).coeff e01) / 6) • witt2P2 (K := K) +
  (-(x.1.1 (X 0)).coeff e11 / 6) • witt2P3 (K := K)

private def degOneQPart (x : B₁) : B₁ :=
  (((x.1.1 (X 1)).coeff e01 + 2 * (x.1.1 (X 0)).coeff e00) / 3) • witt2Q0 (K := K) +
  ((2 * (x.1.1 (X 1)).coeff e11 + (x.1.1 (X 0)).coeff e01) / 3) • witt2Q1 (K := K)

private lemma deg2_coords_linear_indep {c0 c1 c2 c3 d0 d1 : K}
    (h : c0 • degOneP0 K + c1 • degOneP1 K + c2 • degOneP2 K + c3 • degOneP3 K +
      (d0 • degOneQ0 K + d1 • degOneQ1 K) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ d0 = 0 ∧ d1 = 0 := by
  have hzero : ∀ (j : Fin 2) (α : Fin 2 →₀ ℕ),
      ((c0 • witt2P0 (K := K) + c1 • witt2P1 (K := K) + c2 • witt2P2 (K := K) +
        c3 • witt2P3 (K := K) + d0 • witt2Q0 (K := K) +
        d1 • witt2Q1 (K := K)).1.1 (X j)).coeff α = 0 := fun j α ↦ by
    have hD : (c0 • witt2P0 (K := K) + c1 • witt2P1 (K := K) + c2 • witt2P2 (K := K) +
        c3 • witt2P3 (K := K) + d0 • witt2Q0 (K := K) + d1 • witt2Q1 (K := K)).1 = 0 := by
      simpa only [degOneP0, degOneP1, degOneP2, degOneP3, degOneQ0, degOneQ1,
        AddMemClass.coe_add, SetLike.val_smul, ZeroMemClass.coe_zero, add_assoc] using
        congrArg Subtype.val h
    rw [hD, ZeroMemClass.coe_zero, zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply]
  have e1 := hzero 1 e00; have e2 := hzero 1 e01; have e3 := hzero 0 e00
  have e4 := hzero 1 e11; have e5 := hzero 0 e01; have e6 := hzero 0 e11
  simp only [lincomb_coeff, e00_ne_e01, e00_ne_e11, e01_ne_e11, e00_ne_e01.symm, e00_ne_e11.symm,
    e01_ne_e11.symm, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, and_self,
    and_false, false_and, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, sub_zero, zero_sub]
    at e1 e2 e3 e4 e5 e6
  have hc1 : (3 : K) * c1 = 0 := by
    calc (3 : K) * c1 = (c1 * 2 + d0) - (c1 * -1 + d0) := by ring
      _ = 0 := by rw [e2, e3, sub_self]
  have hd0 : (3 : K) * d0 = 0 := by
    calc (3 : K) * d0 = (c1 * 2 + d0) + 2 * (c1 * -1 + d0) := by ring
      _ = 0 := by rw [e2, e3]; ring
  have hc2 : (6 : K) * c2 = 0 := by
    calc (6 : K) * c2 = (c2 * 2 + d1) - (c2 * -4 + d1) := by ring
      _ = 0 := by rw [e4, e5, sub_self]
  have hd1 : (3 : K) * d1 = 0 := by
    calc (3 : K) * d1 = 2 * (c2 * 2 + d1) + (c2 * -4 + d1) := by ring
      _ = 0 := by rw [e4, e5]; ring
  exact ⟨e1, (mul_eq_zero.mp hc1).resolve_left (by norm_num),
    (mul_eq_zero.mp hc2).resolve_left (by norm_num),
    (mul_eq_zero.mp e6).resolve_right (by norm_num),
    (mul_eq_zero.mp hd0).resolve_left (by norm_num),
    (mul_eq_zero.mp hd1).resolve_left (by norm_num)⟩

private lemma fin2_deg2_cases {α : Fin 2 →₀ ℕ} (hα : α.degree = 2) :
    α = e00 ∨ α = e01 ∨ α = e11 := by
  have hsum : α 0 + α 1 = 2 := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hα
  have h0 : α 0 = 2 ∧ α 1 = 0 ∨ α 0 = 1 ∧ α 1 = 1 ∨ α 0 = 0 ∧ α 1 = 2 := by omega
  rcases h0 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext k; fin_cases k <;> simp [e00, h0, h1]
  · right; left; ext k; fin_cases k <;> simp [e01, h0, h1]
  · right; right; ext k; fin_cases k <;> simp [e11, h0, h1]

private lemma degOne_decompose (x : B₁) :
    (x - (degOnePPart K x + degOneQPart K x)).1 ∈ wittGeIdeal K (Fin 2) 2 := by
  intro j α hα
  change (x.1.1 (X j) - (degOnePPart K x + degOneQPart K x).1.1 (X j)).coeff α = 0
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero]
  rcases Nat.lt_or_eq_of_le (by omega : α.degree ≤ 2) with hdeg | hdeg
  · rw [x.2 j α (by omega), (degOnePPart K x + degOneQPart K x).2 j α (by omega)]
  · have hlin : degOnePPart K x + degOneQPart K x =
        (x.1.1 (X 1)).coeff e00 • witt2P0 (K := K) +
        (((x.1.1 (X 1)).coeff e01 - (x.1.1 (X 0)).coeff e00) / 3) • witt2P1 (K := K) +
        (((x.1.1 (X 1)).coeff e11 - (x.1.1 (X 0)).coeff e01) / 6) • witt2P2 (K := K) +
        (-(x.1.1 (X 0)).coeff e11 / 6) • witt2P3 (K := K) +
        (((x.1.1 (X 1)).coeff e01 + 2 * (x.1.1 (X 0)).coeff e00) / 3) • witt2Q0 (K := K) +
        ((2 * (x.1.1 (X 1)).coeff e11 + (x.1.1 (X 0)).coeff e01) / 3) • witt2Q1 (K := K) := by
      simp only [degOnePPart, degOneQPart, add_assoc]
    rw [hlin, lincomb_coeff]
    rcases fin2_deg2_cases hdeg with rfl | rfl | rfl <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, e00_ne_e01, e00_ne_e11, e01_ne_e11, e00_ne_e01.symm,
        e00_ne_e11.symm, e01_ne_e11.symm, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, and_self, and_false, false_and, ↓reduceIte] <;> ring

/-- Every element of `𝔤_{≥ 1}` is congruent modulo `𝔤_{≥ 2}` to an explicit linear combination of
`p_0, p_1, p_2, p_3` and `q_0, q_1`. -/
theorem exists_sub_mem_wittGeIdeal_two (x : B₁) :
    ∃ (c : Fin 4 → K) (d : Fin 2 → K),
      (((x - (c 0 • witt2P0 (K := K) + c 1 • witt2P1 (K := K) + c 2 • witt2P2 (K := K) +
        c 3 • witt2P3 (K := K) + d 0 • witt2Q0 (K := K) +
        d 1 • witt2Q1 (K := K))) : B₁) : G₀) ∈ wittGeIdeal K (Fin 2) 2 := by
  refine ⟨![(x.1.1 (X 1)).coeff e00,
      ((x.1.1 (X 1)).coeff e01 - (x.1.1 (X 0)).coeff e00) / 3,
      ((x.1.1 (X 1)).coeff e11 - (x.1.1 (X 0)).coeff e01) / 6,
      -(x.1.1 (X 0)).coeff e11 / 6],
    ![((x.1.1 (X 1)).coeff e01 + 2 * (x.1.1 (X 0)).coeff e00) / 3,
      (2 * (x.1.1 (X 1)).coeff e11 + (x.1.1 (X 0)).coeff e01) / 3], ?_⟩
  have h := degOne_decompose K x
  dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simpa only [degOnePPart, degOneQPart, add_assoc] using h

/-- The ordered `K`-basis `![p_0, p_1, p_2, p_3, q_0, q_1]` of `witt2DegOne K`. -/
def witt2DegOneBasis : Module.Basis (Fin 6) K (witt2DegOne K) :=
  Module.Basis.ofEquivFun
    { toFun := fun v ↦
        ![(v.1.1 (X 1)).coeff e00,
          ((v.1.1 (X 1)).coeff e01 - (v.1.1 (X 0)).coeff e00) / 3,
          ((v.1.1 (X 1)).coeff e11 - (v.1.1 (X 0)).coeff e01) / 6,
          -(v.1.1 (X 0)).coeff e11 / 6,
          ((v.1.1 (X 1)).coeff e01 + 2 * (v.1.1 (X 0)).coeff e00) / 3,
          (2 * (v.1.1 (X 1)).coeff e11 + (v.1.1 (X 0)).coeff e01) / 3]
      invFun := fun a ↦
        a 0 • degOneP0 K + a 1 • degOneP1 K + a 2 • degOneP2 K + a 3 • degOneP3 K +
        a 4 • degOneQ0 K + a 5 • degOneQ1 K
      map_add' := fun _ _ ↦ by
        ext i; fin_cases i <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Pi.add_apply] <;>
          simp only [AddMemClass.coe_add, add_apply, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply] <;>
          ring
      map_smul' := fun _ _ ↦ by
        ext i; fin_cases i <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Pi.smul_apply,
            RingHom.id_apply] <;>
          simp only [SetLike.val_smul, smul_apply, coeff_smul, smul_eq_mul] <;>
          ring
      left_inv := fun v ↦ by
        let x : B₁ := ⟨v.1, wittPiece_le_wittGe K (Fin 2) le_rfl v.2⟩
        let v3 : witt2DegOne K := ⟨(degOnePPart K x).1, by
          simp only [degOnePPart, AddMemClass.coe_add, SetLike.val_smul]
          exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ witt2P0_p1)
            (Submodule.smul_mem _ _ witt2P1_p1)) (Submodule.smul_mem _ _ witt2P2_p1))
            (Submodule.smul_mem _ _ witt2P3_p1)⟩
        let v1 : witt2DegOne K := ⟨(degOneQPart K x).1, by
          simp only [degOneQPart, AddMemClass.coe_add, SetLike.val_smul]
          exact add_mem (Submodule.smul_mem _ _ witt2Q0_p1) (Submodule.smul_mem _ _ witt2Q1_p1)⟩
        have hv_eq : v = v3 + v1 := by
          apply Subtype.ext; apply Subtype.ext; ext j α
          have hge2 : (v.1 - (v3.1 + v1.1)).1 ∈ wittGe K (Fin 2) 2 := degOne_decompose K x
          have hzero : ((v.1 - (v3.1 + v1.1)).1 (X j)).coeff α = 0 := by
            by_cases hα : (α.degree : ℤ) = 2
            · exact hge2 j α (by omega)
            · exact (v - (v3 + v1)).2 j α (by omega)
          exact sub_eq_zero.mp (by
            simpa only [AddSubgroupClass.coe_sub, sub_apply, AddMonoidAlgebra.coeff_sub,
              Finsupp.sub_apply, AddMemClass.coe_add] using hzero)
        exact (Subtype.ext (by
          dsimp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            v3, v1, x, degOnePPart, degOneQPart, degOneP0, degOneP1, degOneP2, degOneP3, degOneQ0,
            degOneQ1]
          simp only [SetLike.val_smul, AddMemClass.coe_add, add_assoc])).trans hv_eq.symm
      right_inv := fun a ↦ by
        have hc : ∀ (j : Fin 2) (α : Fin 2 →₀ ℕ),
            (((a 0 • degOneP0 K + a 1 • degOneP1 K + a 2 • degOneP2 K + a 3 • degOneP3 K +
              a 4 • degOneQ0 K + a 5 • degOneQ1 K).1.1) (X j)).coeff α =
            ((a 0 • witt2P0 (K := K) + a 1 • witt2P1 (K := K) + a 2 • witt2P2 (K := K) +
              a 3 • witt2P3 (K := K) + a 4 • witt2Q0 (K := K) +
              a 5 • witt2Q1 (K := K)).1.1 (X j)).coeff α := fun j α ↦ by
          simp only [degOneP0, degOneP1, degOneP2, degOneP3, degOneQ0, degOneQ1,
            AddMemClass.coe_add, SetLike.val_smul]
        ext i; fin_cases i <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
          simp only [hc, lincomb_coeff, e00_ne_e01, e00_ne_e11, e01_ne_e11, e00_ne_e01.symm,
            e00_ne_e11.symm, e01_ne_e11.symm, show (0 : Fin 2) ≠ 1 by decide,
            show (1 : Fin 2) ≠ 0 by decide, and_self, and_false, false_and, ↓reduceIte] <;>
          ring }

@[simp]
theorem coe_witt2DegOneBasis_zero : (witt2DegOneBasis K 0 : G₀) = (witt2P0 (K := K) : B₁) := by
  rw [witt2DegOneBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.coe_symm_mk]
  simp [degOneP0]

@[simp]
theorem coe_witt2DegOneBasis_one : (witt2DegOneBasis K 1 : G₀) = (witt2P1 (K := K) : B₁) := by
  rw [witt2DegOneBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.coe_symm_mk]
  simp [degOneP1]

@[simp]
theorem coe_witt2DegOneBasis_two : (witt2DegOneBasis K 2 : G₀) = (witt2P2 (K := K) : B₁) := by
  rw [witt2DegOneBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.coe_symm_mk]
  simp [degOneP2]

@[simp]
theorem coe_witt2DegOneBasis_three : (witt2DegOneBasis K 3 : G₀) = (witt2P3 (K := K) : B₁) := by
  rw [witt2DegOneBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.coe_symm_mk]
  simp [degOneP3]

@[simp]
theorem coe_witt2DegOneBasis_four : (witt2DegOneBasis K 4 : G₀) = (witt2Q0 (K := K) : B₁) := by
  rw [witt2DegOneBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.coe_symm_mk]
  simp [degOneQ0]

@[simp]
theorem coe_witt2DegOneBasis_five : (witt2DegOneBasis K 5 : G₀) = (witt2Q1 (K := K) : B₁) := by
  rw [witt2DegOneBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.coe_symm_mk]
  simp [degOneQ1]

/-- For any `y ∈ wittZeroSub K` and scalars `d_0, d_1 : K`, `[y, d_0 q_0 + d_1 q_1]` is again a
`K`-linear combination of `q_0` and `q_1`. -/
theorem exists_lie_witt2Q_eq {y : G₀} (hy : y ∈ wittZeroSub K) (d0 d1 : K) :
    ∃ e0 e1 : K,
      ⁅y, ((d0 • witt2Q0 (K := K) + d1 • witt2Q1 (K := K) : B₁) : G₀)⁆ =
        ((e0 • witt2Q0 (K := K) + e1 • witt2Q1 (K := K) : B₁) : G₀) := by
  have hmem : ⁅(⟨y, hy⟩ : wittZeroSub K), d0 • degOneQ0 K + d1 • degOneQ1 K⁆ ∈ witt2V1 K :=
    (witt2V1 K).lie_mem ⟨d0, d1, by simp [degOneQ0, degOneQ1]⟩
  obtain ⟨e0, e1, he⟩ := hmem
  refine ⟨e0, e1, ?_⟩
  change ⁅y, ((d0 • degOneQ0 K + d1 • degOneQ1 K : witt2DegOne K) : G₀)⁆ = _ at he
  simpa only [degOneQ0, degOneQ1, AddMemClass.coe_add, SetLike.val_smul] using he

/-- The degree-`1` piece `𝔤_1` decomposes as the direct sum `V(3) ⊕ V(1)` of `𝔤_0`-submodules. -/
theorem isCompl_witt2V3_witt2V1 : IsCompl (witt2V3 K) (witt2V1 K) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]; intro v ⟨⟨c0, c1, c2, c3, hc⟩, ⟨d0, d1, hd⟩⟩
    rw [LieSubmodule.mem_bot]
    have hc' : v = c0 • degOneP0 K + c1 • degOneP1 K + c2 • degOneP2 K + c3 • degOneP3 K :=
      Subtype.ext (by simpa only [degOneP0, degOneP1, degOneP2, degOneP3,
        AddMemClass.coe_add, SetLike.val_smul] using hc)
    have hd' : v = d0 • degOneQ0 K + d1 • degOneQ1 K :=
      Subtype.ext (by simpa only [degOneQ0, degOneQ1, AddMemClass.coe_add,
        SetLike.val_smul] using hd)
    have h0 : c0 • degOneP0 K + c1 • degOneP1 K + c2 • degOneP2 K + c3 • degOneP3 K +
        ((-d0) • degOneQ0 K + (-d1) • degOneQ1 K) = 0 := by
      simp only [neg_smul, ← neg_add, ← hc', ← hd', add_neg_cancel]
    obtain ⟨rfl, rfl, rfl, rfl, _, _⟩ := deg2_coords_linear_indep K h0
    rw [hc']; simp only [zero_smul, add_zero]
  · rw [eq_top_iff]; intro v _
    let x : B₁ := ⟨v.1, wittPiece_le_wittGe K (Fin 2) le_rfl v.2⟩
    let v3 : witt2DegOne K := ⟨(degOnePPart K x).1, by
      simp only [degOnePPart, AddMemClass.coe_add, SetLike.val_smul]
      exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ witt2P0_p1)
        (Submodule.smul_mem _ _ witt2P1_p1)) (Submodule.smul_mem _ _ witt2P2_p1))
        (Submodule.smul_mem _ _ witt2P3_p1)⟩
    let v1 : witt2DegOne K := ⟨(degOneQPart K x).1, by
      simp only [degOneQPart, AddMemClass.coe_add, SetLike.val_smul]
      exact add_mem (Submodule.smul_mem _ _ witt2Q0_p1) (Submodule.smul_mem _ _ witt2Q1_p1)⟩
    have hv_eq : v = v3 + v1 := by
      apply Subtype.ext; apply Subtype.ext; ext j α
      have hge2 : (v.1 - (v3.1 + v1.1)).1 ∈ wittGe K (Fin 2) 2 := degOne_decompose K x
      have hzero : ((v.1 - (v3.1 + v1.1)).1 (X j)).coeff α = 0 := by
        by_cases hα : (α.degree : ℤ) = 2
        · exact hge2 j α (by omega)
        · exact (v - (v3 + v1)).2 j α (by omega)
      exact sub_eq_zero.mp (by
        simpa only [AddSubgroupClass.coe_sub, sub_apply, AddMonoidAlgebra.coeff_sub,
          Finsupp.sub_apply, AddMemClass.coe_add] using hzero)
    rw [hv_eq]
    have hv3 : v3 ∈ witt2V3 K :=
      ⟨(x.1.1 (X 1)).coeff e00,
        ((x.1.1 (X 1)).coeff e01 - (x.1.1 (X 0)).coeff e00) / 3,
        ((x.1.1 (X 1)).coeff e11 - (x.1.1 (X 0)).coeff e01) / 6,
        -(x.1.1 (X 0)).coeff e11 / 6,
        by simp only [v3, degOnePPart, AddMemClass.coe_add, SetLike.val_smul]⟩
    have hv1 : v1 ∈ witt2V1 K :=
      ⟨((x.1.1 (X 1)).coeff e01 + 2 * (x.1.1 (X 0)).coeff e00) / 3,
        (2 * (x.1.1 (X 1)).coeff e11 + (x.1.1 (X 0)).coeff e01) / 3,
        by simp only [v1, degOneQPart, AddMemClass.coe_add, SetLike.val_smul]⟩
    exact add_mem ((le_sup_left : witt2V3 K ≤ witt2V3 K ⊔ witt2V1 K) hv3)
      ((le_sup_right : witt2V1 K ≤ witt2V3 K ⊔ witt2V1 K) hv1)

private def v3P0 : witt2V3 K := ⟨degOneP0 K, 1, 0, 0, 0, by simp [degOneP0]⟩
private def v3P1 : witt2V3 K := ⟨degOneP1 K, 0, 1, 0, 0, by simp [degOneP1]⟩
private def v3P2 : witt2V3 K := ⟨degOneP2 K, 0, 0, 1, 0, by simp [degOneP2]⟩
private def v3P3 : witt2V3 K := ⟨degOneP3 K, 0, 0, 0, 1, by simp [degOneP3]⟩

private def v3Lin (c0 c1 c2 c3 : K) : witt2V3 K :=
  ⟨c0 • degOneP0 K + c1 • degOneP1 K + c2 • degOneP2 K + c3 • degOneP3 K,
    c0, c1, c2, c3, by simp [degOneP0, degOneP1, degOneP2, degOneP3]⟩

private lemma v3_ext {u w : witt2V3 K}
    (h : ((u : witt2DegOne K) : G₀) = ((w : witt2DegOne K) : G₀)) : u = w :=
  Subtype.ext (Subtype.ext h)
private lemma coe_v3_smul (r : K) (u : witt2V3 K) :
    (((r • u : witt2V3 K) : witt2DegOne K) : G₀) = r • ((u : witt2DegOne K) : G₀) := by
  simp only [SetLike.val_smul]
private lemma coe_v3_add (u w : witt2V3 K) :
    (((u + w : witt2V3 K) : witt2DegOne K) : G₀) =
      ((u : witt2DegOne K) : G₀) + ((w : witt2DegOne K) : G₀) := by
  simp only [AddMemClass.coe_add]
private lemma coe_v3_lie (x : wittZeroSub K) (u : witt2V3 K) :
    (((⁅x, u⁆ : witt2V3 K) : witt2DegOne K) : G₀) = ⁅(x : G₀), ((u : witt2DegOne K) : G₀)⁆ := by
  rw [LieSubmodule.coe_bracket]; rfl
private lemma coe_v3P0 : ((v3P0 K : witt2DegOne K) : G₀) = (witt2P0 (K := K) : B₁) := rfl
private lemma coe_v3P1 : ((v3P1 K : witt2DegOne K) : G₀) = (witt2P1 (K := K) : B₁) := rfl
private lemma coe_v3P2 : ((v3P2 K : witt2DegOne K) : G₀) = (witt2P2 (K := K) : B₁) := rfl
private lemma coe_v3P3 : ((v3P3 K : witt2DegOne K) : G₀) = (witt2P3 (K := K) : B₁) := rfl

private lemma coe_v3Lin (c0 c1 c2 c3 : K) :
    ((v3Lin K c0 c1 c2 c3 : witt2DegOne K) : G₀) =
      c0 • (witt2P0 (K := K) : B₁) + c1 • (witt2P1 (K := K) : B₁) +
      c2 • (witt2P2 (K := K) : B₁) + c3 • (witt2P3 (K := K) : B₁) := by
  simp only [v3Lin, degOneP0, degOneP1, degOneP2, degOneP3, AddMemClass.coe_add, SetLike.val_smul]
private lemma v3Lin_zero : v3Lin K 0 0 0 0 = 0 := v3_ext K (by simp [coe_v3Lin])

private lemma v3_p0_mem_of_v3Lin {N : LieSubmodule K (wittZeroSub K) (witt2V3 K)} {r : K}
    (hr : r ≠ 0) (h : v3Lin K r 0 0 0 ∈ N) : v3P0 K ∈ N := by
  have heq : r⁻¹ • v3Lin K r 0 0 0 = v3P0 K :=
    v3_ext K (by simp [coe_v3Lin, coe_v3P0, smul_smul, inv_mul_cancel₀ hr])
  exact Eq.mp (congrArg (· ∈ N) heq) (SMulMemClass.smul_mem r⁻¹ h)

private lemma v3_step_e {N : LieSubmodule K (wittZeroSub K) (witt2V3 K)} {c0 c1 c2 c3 : K}
    (h : v3Lin K c0 c1 c2 c3 ∈ N) : v3Lin K (3 * c1) (4 * c2) (3 * c3) 0 ∈ N := by
  let e0 : wittZeroSub K := ⟨witt2E (K := K), witt2E_mem_wittZeroSub⟩
  have hbr : ⁅e0, v3Lin K c0 c1 c2 c3⁆ = v3Lin K (3 * c1) (4 * c2) (3 * c3) 0 := v3_ext K <| by
    simp only [coe_v3_lie, coe_v3Lin, e0, lie_add, lie_smul, lie_witt2E_witt2P0,
      lie_witt2E_witt2P1, lie_witt2E_witt2P2, lie_witt2E_witt2P3]; module
  exact Eq.mp (congrArg (· ∈ N) hbr) (LieSubmodule.lie_mem N h)

private lemma v3_p1_mem {N : LieSubmodule K (wittZeroSub K) (witt2V3 K)}
    (h : v3P0 K ∈ N) : v3P1 K ∈ N := by
  let f0 : wittZeroSub K := ⟨witt2F (K := K), witt2F_mem_wittZeroSub⟩
  have hbr : ⁅f0, v3P0 K⁆ = v3P1 K :=
    v3_ext K (by simp only [coe_v3_lie, coe_v3P0, coe_v3P1, f0, lie_witt2F_witt2P0])
  exact Eq.mp (congrArg (· ∈ N) hbr) (LieSubmodule.lie_mem N h)
private lemma v3_p2_mem {N : LieSubmodule K (wittZeroSub K) (witt2V3 K)}
    (h : v3P1 K ∈ N) : v3P2 K ∈ N := by
  let f0 : wittZeroSub K := ⟨witt2F (K := K), witt2F_mem_wittZeroSub⟩
  have hbr : ⁅f0, v3P1 K⁆ = v3P2 K :=
    v3_ext K (by simp only [coe_v3_lie, coe_v3P1, coe_v3P2, f0, lie_witt2F_witt2P1])
  exact Eq.mp (congrArg (· ∈ N) hbr) (LieSubmodule.lie_mem N h)
private lemma v3_p3_mem {N : LieSubmodule K (wittZeroSub K) (witt2V3 K)}
    (h : v3P2 K ∈ N) : v3P3 K ∈ N := by
  let f0 : wittZeroSub K := ⟨witt2F (K := K), witt2F_mem_wittZeroSub⟩
  have hbr : ⁅f0, v3P2 K⁆ = v3P3 K :=
    v3_ext K (by simp only [coe_v3_lie, coe_v3P2, coe_v3P3, f0, lie_witt2F_witt2P2])
  exact Eq.mp (congrArg (· ∈ N) hbr) (LieSubmodule.lie_mem N h)

private lemma v3Lin_mem {N : LieSubmodule K (wittZeroSub K) (witt2V3 K)}
    (h0 : v3P0 K ∈ N) (h1 : v3P1 K ∈ N) (h2 : v3P2 K ∈ N) (h3 : v3P3 K ∈ N)
    (a0 a1 a2 a3 : K) : v3Lin K a0 a1 a2 a3 ∈ N := by
  have heq : a0 • v3P0 K + a1 • v3P1 K + a2 • v3P2 K + a3 • v3P3 K = v3Lin K a0 a1 a2 a3 :=
    v3_ext K (by simp only [coe_v3_add, coe_v3_smul, coe_v3P0, coe_v3P1, coe_v3P2, coe_v3P3,
      coe_v3Lin])
  exact Eq.mp (congrArg (· ∈ N) heq)
    (add_mem (add_mem (add_mem (SMulMemClass.smul_mem a0 h0) (SMulMemClass.smul_mem a1 h1))
      (SMulMemClass.smul_mem a2 h2)) (SMulMemClass.smul_mem a3 h3))

omit [Field K] [CharZero K] in
private lemma mk_isIrreducible_of_forall_mem {R L M : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M]
    (m0 : M) (hm0 : m0 ≠ 0)
    (hspan : ∀ (N : LieSubmodule R L M) (v : M), v ∈ N → v ≠ 0 → ∀ w : M, w ∈ N) :
    LieModule.IsIrreducible R L M := by
  have : Nontrivial M := ⟨⟨m0, 0, hm0⟩⟩
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  have hex : ∃ v : M, v ∈ N ∧ v ≠ 0 := by
    by_contra h; push Not at h; exact hN ((LieSubmodule.eq_bot_iff N).mpr h)
  obtain ⟨v, hvN, hv0⟩ := hex
  exact LieSubmodule.ext_iff.mpr fun w ↦
    ⟨fun _ ↦ LieSubmodule.mem_top w, fun _ ↦ hspan N v hvN hv0 w⟩

private lemma v3P0_ne_zero : v3P0 K ≠ 0 := fun h ↦ one_ne_zero
  (deg2_coords_linear_indep K (c0 := 1) (c1 := 0) (c2 := 0) (c3 := 0) (d0 := 0) (d1 := 0)
    (by
      have hv : degOneP0 K = 0 := congrArg Subtype.val h
      simp only [hv, smul_zero, zero_smul, add_zero])).1

private lemma v3_decomp (v : witt2V3 K) : ∃ c0 c1 c2 c3 : K, v = v3Lin K c0 c1 c2 c3 := by
  obtain ⟨c0, c1, c2, c3, hv⟩ := v.2
  exact ⟨c0, c1, c2, c3, v3_ext K (hv.trans (coe_v3Lin K c0 c1 c2 c3).symm)⟩

attribute [irreducible] v3P0 v3P1 v3P2 v3P3 v3Lin

private lemma v3Lin_congr {a0 a1 a2 a3 b0 b1 b2 b3 : K}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    v3Lin K a0 a1 a2 a3 = v3Lin K b0 b1 b2 b3 :=
  ((congrArg (fun x ↦ v3Lin K x a1 a2 a3) h0).trans
    (congrArg (fun x ↦ v3Lin K b0 x a2 a3) h1)).trans
    ((congrArg (fun x ↦ v3Lin K b0 b1 x a3) h2).trans
      (congrArg (fun x ↦ v3Lin K b0 b1 b2 x) h3))

private lemma v3_p0_mem_of_ne_zero {N : LieSubmodule K (wittZeroSub K) (witt2V3 K)}
    {v : witt2V3 K} (hvN : v ∈ N) (hv0 : v ≠ 0) : v3P0 K ∈ N := by
  obtain ⟨c0, c1, c2, c3, hv⟩ := v3_decomp K v
  have hvN' : v3Lin K c0 c1 c2 c3 ∈ N := Eq.mp (congrArg (· ∈ N) hv) hvN
  by_cases h3 : c3 = 0
  · by_cases h2 : c2 = 0
    · by_cases h1 : c1 = 0
      · have h0 : c0 ≠ 0 := fun hc0 ↦
          hv0 (hv.trans ((v3Lin_congr K hc0 h1 h2 h3).trans (v3Lin_zero K)))
        exact v3_p0_mem_of_v3Lin K h0
          (Eq.mp (congrArg (· ∈ N) (v3Lin_congr K rfl h1 h2 h3)) hvN')
      · exact v3_p0_mem_of_v3Lin K (mul_ne_zero (by norm_num : (3 : K) ≠ 0) h1)
          (Eq.mp (congrArg (· ∈ N) (v3Lin_congr K rfl (by rw [h2]; ring) (by rw [h3]; ring) rfl))
            (v3_step_e K hvN'))
    · exact v3_p0_mem_of_v3Lin K (mul_ne_zero (by norm_num : (12 : K) ≠ 0) h2)
        (Eq.mp (congrArg (· ∈ N)
            (v3Lin_congr K (by ring) (by rw [h3]; ring) (by ring) rfl))
          (v3_step_e K (v3_step_e K hvN')))
  · exact v3_p0_mem_of_v3Lin K (mul_ne_zero (by norm_num : (36 : K) ≠ 0) h3)
      (Eq.mp (congrArg (· ∈ N) (v3Lin_congr K (by ring) (by ring) (by ring) rfl))
        (v3_step_e K (v3_step_e K (v3_step_e K hvN'))))

/-- `V(3)` is an irreducible `𝔤_0`-module. -/
theorem isIrreducible_witt2V3 : LieModule.IsIrreducible K (wittZeroSub K) (witt2V3 K) :=
  mk_isIrreducible_of_forall_mem (v3P0 K) (v3P0_ne_zero K) fun N v hvN hv0 w ↦ by
    have hp0N := v3_p0_mem_of_ne_zero K hvN hv0
    obtain ⟨a0, a1, a2, a3, hw⟩ := v3_decomp K w
    exact Eq.mp (congrArg (· ∈ N) hw.symm)
      (v3Lin_mem K hp0N (v3_p1_mem K hp0N) (v3_p2_mem K (v3_p1_mem K hp0N))
        (v3_p3_mem K (v3_p2_mem K (v3_p1_mem K hp0N))) a0 a1 a2 a3)

private def v1Q0 : witt2V1 K := ⟨degOneQ0 K, 1, 0, by simp [degOneQ0]⟩
private def v1Q1 : witt2V1 K := ⟨degOneQ1 K, 0, 1, by simp [degOneQ1]⟩
private def v1Lin (d0 d1 : K) : witt2V1 K :=
  ⟨d0 • degOneQ0 K + d1 • degOneQ1 K, d0, d1, by simp [degOneQ0, degOneQ1]⟩

private lemma v1_ext {u w : witt2V1 K}
    (h : ((u : witt2DegOne K) : G₀) = ((w : witt2DegOne K) : G₀)) : u = w :=
  Subtype.ext (Subtype.ext h)
private lemma coe_v1_smul (r : K) (u : witt2V1 K) :
    (((r • u : witt2V1 K) : witt2DegOne K) : G₀) = r • ((u : witt2DegOne K) : G₀) := by
  simp only [SetLike.val_smul]
private lemma coe_v1_add (u w : witt2V1 K) :
    (((u + w : witt2V1 K) : witt2DegOne K) : G₀) =
      ((u : witt2DegOne K) : G₀) + ((w : witt2DegOne K) : G₀) := by
  simp only [AddMemClass.coe_add]
private lemma coe_v1_lie (x : wittZeroSub K) (u : witt2V1 K) :
    (((⁅x, u⁆ : witt2V1 K) : witt2DegOne K) : G₀) = ⁅(x : G₀), ((u : witt2DegOne K) : G₀)⁆ := by
  rw [LieSubmodule.coe_bracket]; rfl
private lemma coe_v1Q0 : ((v1Q0 K : witt2DegOne K) : G₀) = (witt2Q0 (K := K) : B₁) := rfl
private lemma coe_v1Q1 : ((v1Q1 K : witt2DegOne K) : G₀) = (witt2Q1 (K := K) : B₁) := rfl

private lemma coe_v1Lin (d0 d1 : K) :
    ((v1Lin K d0 d1 : witt2DegOne K) : G₀) =
      d0 • (witt2Q0 (K := K) : B₁) + d1 • (witt2Q1 (K := K) : B₁) := by
  simp only [v1Lin, degOneQ0, degOneQ1, AddMemClass.coe_add, SetLike.val_smul]

private lemma v1Lin_zero : v1Lin K 0 0 = 0 := v1_ext K (by simp [coe_v1Lin])

private lemma v1_q0_mem_of_v1Lin {N : LieSubmodule K (wittZeroSub K) (witt2V1 K)} {r : K}
    (hr : r ≠ 0) (h : v1Lin K r 0 ∈ N) : v1Q0 K ∈ N := by
  have heq : r⁻¹ • v1Lin K r 0 = v1Q0 K :=
    v1_ext K (by simp [coe_v1Lin, coe_v1Q0, smul_smul, inv_mul_cancel₀ hr])
  exact Eq.mp (congrArg (· ∈ N) heq) (SMulMemClass.smul_mem r⁻¹ h)

private lemma v1_step_e {N : LieSubmodule K (wittZeroSub K) (witt2V1 K)} {d0 d1 : K}
    (h : v1Lin K d0 d1 ∈ N) : v1Lin K d1 0 ∈ N := by
  let e0 : wittZeroSub K := ⟨witt2E (K := K), witt2E_mem_wittZeroSub⟩
  have hbr : ⁅e0, v1Lin K d0 d1⁆ = v1Lin K d1 0 :=
    v1_ext K <| by
      simp only [coe_v1_lie, coe_v1Lin, e0, lie_add, lie_smul, lie_witt2E_witt2Q0,
        lie_witt2E_witt2Q1]
      module
  exact Eq.mp (congrArg (· ∈ N) hbr) (LieSubmodule.lie_mem N h)

private lemma v1_q1_mem {N : LieSubmodule K (wittZeroSub K) (witt2V1 K)}
    (h : v1Q0 K ∈ N) : v1Q1 K ∈ N := by
  let f0 : wittZeroSub K := ⟨witt2F (K := K), witt2F_mem_wittZeroSub⟩
  have hbr : ⁅f0, v1Q0 K⁆ = v1Q1 K :=
    v1_ext K (by simp only [coe_v1_lie, coe_v1Q0, coe_v1Q1, f0, lie_witt2F_witt2Q0])
  exact Eq.mp (congrArg (· ∈ N) hbr) (LieSubmodule.lie_mem N h)

private lemma v1Lin_mem {N : LieSubmodule K (wittZeroSub K) (witt2V1 K)}
    (h0 : v1Q0 K ∈ N) (h1 : v1Q1 K ∈ N) (a0 a1 : K) : v1Lin K a0 a1 ∈ N := by
  have heq : a0 • v1Q0 K + a1 • v1Q1 K = v1Lin K a0 a1 :=
    v1_ext K (by simp only [coe_v1_add, coe_v1_smul, coe_v1Q0, coe_v1Q1, coe_v1Lin])
  exact Eq.mp (congrArg (· ∈ N) heq)
    (add_mem (SMulMemClass.smul_mem a0 h0) (SMulMemClass.smul_mem a1 h1))

private lemma v1Q0_ne_zero : v1Q0 K ≠ 0 := fun h ↦ one_ne_zero
  (deg2_coords_linear_indep K (c0 := 0) (c1 := 0) (c2 := 0) (c3 := 0) (d0 := 1) (d1 := 0)
    (by
      have hv : degOneQ0 K = 0 := congrArg Subtype.val h
      simp only [hv, smul_zero, zero_smul, add_zero])).2.2.2.2.1

private lemma v1_decomp (v : witt2V1 K) : ∃ d0 d1 : K, v = v1Lin K d0 d1 := by
  obtain ⟨d0, d1, hv⟩ := v.2
  exact ⟨d0, d1, v1_ext K (hv.trans (coe_v1Lin K d0 d1).symm)⟩

attribute [irreducible] v1Q0 v1Q1 v1Lin

private lemma v1Lin_congr {a0 a1 b0 b1 : K} (h0 : a0 = b0) (h1 : a1 = b1) :
    v1Lin K a0 a1 = v1Lin K b0 b1 :=
  (congrArg (fun x ↦ v1Lin K x a1) h0).trans (congrArg (fun x ↦ v1Lin K b0 x) h1)

private lemma v1_q0_mem_of_ne_zero {N : LieSubmodule K (wittZeroSub K) (witt2V1 K)}
    {v : witt2V1 K} (hvN : v ∈ N) (hv0 : v ≠ 0) : v1Q0 K ∈ N := by
  obtain ⟨d0, d1, hv⟩ := v1_decomp K v
  have hvN' : v1Lin K d0 d1 ∈ N := Eq.mp (congrArg (· ∈ N) hv) hvN
  by_cases h1 : d1 = 0
  · have h0 : d0 ≠ 0 := fun hd0 ↦
      hv0 (hv.trans ((v1Lin_congr K hd0 h1).trans (v1Lin_zero K)))
    exact v1_q0_mem_of_v1Lin K h0 (Eq.mp (congrArg (· ∈ N) (v1Lin_congr K rfl h1)) hvN')
  · exact v1_q0_mem_of_v1Lin K h1 (v1_step_e K hvN')

/-- `V(1)` is an irreducible `𝔤_0`-module. -/
theorem isIrreducible_witt2V1 : LieModule.IsIrreducible K (wittZeroSub K) (witt2V1 K) :=
  mk_isIrreducible_of_forall_mem (v1Q0 K) (v1Q0_ne_zero K) fun N v hvN hv0 w ↦ by
    have hq0N := v1_q0_mem_of_ne_zero K hvN hv0
    obtain ⟨a0, a1, hw⟩ := v1_decomp K w
    exact Eq.mp (congrArg (· ∈ N) hw.symm) (v1Lin_mem K hq0N (v1_q1_mem K hq0N) a0 a1)

private def wittGeIdealOneEquiv : B₁ ≃ₗ⁅K⁆ wittGe K (Fin 2) 1 where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, wittGe_antitone K (Fin 2) (by norm_num : (0 : ℤ) ≤ 1) y.2⟩, y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inside `𝔤_{≥ 1} = (wittGeIdeal K (Fin 2) 1).toLieSubalgebra`, the derived ideal equals
`𝔤_{≥ 2}`: `[𝔤_{≥ 1}, 𝔤_{≥ 1}] = 𝔤_{≥ 2}`. -/
theorem lie_top_top_wittGeIdeal_one_eq :
    ⁅(⊤ : LieIdeal K B₁), (⊤ : LieIdeal K B₁)⁆ =
      LieIdeal.comap (wittGeIdeal K (Fin 2) 1).toLieSubalgebra.incl (wittGeIdeal K (Fin 2) 2) := by
  apply le_antisymm
  · rw [LieSubmodule.lie_le_iff]; intro x _ y _
    change ⁅x.1.1, y.1.1⁆ ∈ wittGe K (Fin 2) 2
    simpa only [show (2 : ℤ) = 1 + 1 by norm_num] using
      lie_mem_wittGe K (Fin 2) (r := 1) (s := 1) x.2 y.2
  · intro x hx
    have hspan : wittGeIdealOneEquiv K x ∈
        Submodule.span K {⁅a, b⁆ | (a : wittGe K (Fin 2) 1) (b : wittGe K (Fin 2) 1)} := by
      rw [← LieAlgebra.coe_derivedSeries_one_eq]
      exact mem_derived_wittGe_one_of_mem_wittGe_two K (Fin 2) (by decide) hx
    have hmap : ∀ y : wittGe K (Fin 2) 1,
        y ∈ Submodule.span K {⁅a, b⁆ | (a : wittGe K (Fin 2) 1) (b : wittGe K (Fin 2) 1)} →
        (wittGeIdealOneEquiv K).symm y ∈ ⁅(⊤ : LieIdeal K B₁), (⊤ : LieIdeal K B₁)⁆ := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ ha =>
        obtain ⟨a, b, rfl⟩ := ha; rw [(wittGeIdealOneEquiv K).symm.map_lie]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      | zero => simp
      | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
      | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
    simpa only [LieEquiv.symm_apply_apply] using hmap _ hspan

/-- Every Lie character of `𝔤_{≥ 1}` vanishes on `𝔤_{≥ 2}`. -/
theorem lieCharacter_wittGeIdeal_one_eq_zero_of_mem_wittGeIdeal_two
    (φ : LieAlgebra.LieCharacter K B₁) {x : B₁}
    (hx : (x : G₀) ∈ wittGeIdeal K (Fin 2) 2) : φ x = 0 := by
  apply LieAlgebra.lieCharacter_apply_of_mem_derived φ
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, lie_top_top_wittGeIdeal_one_eq K]
  exact hx

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Construct the unique Lie character of `𝔤_{≥ 1}` taking values `c 0..3` on `p_0..3`, values
`d 0..1` on `q_0..1`, and vanishing on `𝔤_{≥ 2}`. -/
def mkWitt2Char (c : Fin 4 → K) (d : Fin 2 → K) : LieAlgebra.LieCharacter K B₁ where
  toFun x :=
    (x.1.1 (X 1)).coeff e00 * c 0 + (x.1.1 (X 1)).coeff e01 * ((c 1 + d 0) / 3) +
    (x.1.1 (X 0)).coeff e00 * ((2 * d 0 - c 1) / 3) +
    (x.1.1 (X 1)).coeff e11 * ((4 * d 1 + c 2) / 6) +
    (x.1.1 (X 0)).coeff e01 * ((2 * d 1 - c 2) / 6) - (x.1.1 (X 0)).coeff e11 * (c 3 / 6)
  map_add' _ _ := by
    simp only [AddMemClass.coe_add, add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]; ring
  map_smul' _ _ := by
    simp only [SetLike.val_smul, smul_apply, coeff_smul, smul_eq_mul, RingHom.id_apply]; ring
  map_lie' {x y} := by
    have hbr : ⁅x.1.1, y.1.1⁆ ∈ wittGe K (Fin 2) 2 := by
      simpa only [show (2 : ℤ) = 1 + 1 by norm_num] using
        lie_mem_wittGe K (Fin 2) (r := 1) (s := 1) x.2 y.2
    rw [LieRing.of_associative_ring_bracket,
      show (↑↑⁅x, y⁆ : W₂) = ⁅x.1.1, y.1.1⁆ from rfl,
      hbr 1 e00 (by simp [e00]), hbr 1 e01 (by simp [e01]), hbr 0 e00 (by simp [e00]),
      hbr 1 e11 (by simp [e11]), hbr 0 e01 (by simp [e01]), hbr 0 e11 (by simp [e11])]
    ring

/-- Defining formula for `mkWitt2Char`. -/
theorem mkWitt2Char_def (c : Fin 4 → K) (d : Fin 2 → K) (x : B₁) :
    mkWitt2Char K c d x =
      (x.1.1 (X 1)).coeff (Finsupp.single 0 2) * c 0 +
      (x.1.1 (X 1)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * ((c 1 + d 0) / 3) +
      (x.1.1 (X 0)).coeff (Finsupp.single 0 2) * ((2 * d 0 - c 1) / 3) +
      (x.1.1 (X 1)).coeff (Finsupp.single 1 2) * ((4 * d 1 + c 2) / 6) +
      (x.1.1 (X 0)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * ((2 * d 1 - c 2) / 6) -
      (x.1.1 (X 0)).coeff (Finsupp.single 1 2) * (c 3 / 6) := by
  rfl

private lemma mkWitt2Char_lincomb (c : Fin 4 → K) (d : Fin 2 → K) (a0 a1 a2 a3 b0 b1 : K) :
    mkWitt2Char K c d (a0 • witt2P0 (K := K) + a1 • witt2P1 (K := K) + a2 • witt2P2 (K := K) +
        a3 • witt2P3 (K := K) + b0 • witt2Q0 (K := K) + b1 • witt2Q1 (K := K)) =
      a0 * c 0 + a1 * c 1 + a2 * c 2 + a3 * c 3 + b0 * d 0 + b1 * d 1 := by
  rw [mkWitt2Char_def]
  simp only [lincomb_coeff, e00_ne_e01, e00_ne_e11, e01_ne_e11, e00_ne_e01.symm, e00_ne_e11.symm,
    e01_ne_e11.symm, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, and_self,
    and_false, false_and, ↓reduceIte]
  ring

@[simp]
theorem mkWitt2Char_witt2P0 (c : Fin 4 → K) (d : Fin 2 → K) :
    mkWitt2Char K c d (witt2P0 (K := K)) = c 0 := by
  simpa using mkWitt2Char_lincomb K c d 1 0 0 0 0 0

@[simp]
theorem mkWitt2Char_witt2P1 (c : Fin 4 → K) (d : Fin 2 → K) :
    mkWitt2Char K c d (witt2P1 (K := K)) = c 1 := by
  simpa using mkWitt2Char_lincomb K c d 0 1 0 0 0 0

@[simp]
theorem mkWitt2Char_witt2P2 (c : Fin 4 → K) (d : Fin 2 → K) :
    mkWitt2Char K c d (witt2P2 (K := K)) = c 2 := by
  simpa using mkWitt2Char_lincomb K c d 0 0 1 0 0 0

@[simp]
theorem mkWitt2Char_witt2P3 (c : Fin 4 → K) (d : Fin 2 → K) :
    mkWitt2Char K c d (witt2P3 (K := K)) = c 3 := by
  simpa using mkWitt2Char_lincomb K c d 0 0 0 1 0 0

@[simp]
theorem mkWitt2Char_witt2Q0 (c : Fin 4 → K) (d : Fin 2 → K) :
    mkWitt2Char K c d (witt2Q0 (K := K)) = d 0 := by
  simpa using mkWitt2Char_lincomb K c d 0 0 0 0 1 0

@[simp]
theorem mkWitt2Char_witt2Q1 (c : Fin 4 → K) (d : Fin 2 → K) :
    mkWitt2Char K c d (witt2Q1 (K := K)) = d 1 := by
  simpa using mkWitt2Char_lincomb K c d 0 0 0 0 0 1

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Every Lie character of `𝔤_{≥ 1}` is uniquely determined by its values on
`p_0, p_1, p_2, p_3, q_0, q_1`. -/
theorem lieCharacter_wittGeIdeal_one_eq_mkWitt2Char (φ : LieAlgebra.LieCharacter K B₁) :
    φ = mkWitt2Char K
      ![φ (witt2P0 (K := K)), φ (witt2P1 (K := K)), φ (witt2P2 (K := K)), φ (witt2P3 (K := K))]
      ![φ (witt2Q0 (K := K)), φ (witt2Q1 (K := K))] := by
  ext x
  have h0 := lieCharacter_wittGeIdeal_one_eq_zero_of_mem_wittGeIdeal_two K φ (degOne_decompose K x)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, mkWitt2Char_def]
  simp only [degOnePPart, degOneQPart, map_add, map_smul, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Any six scalars `(c_0, c_1, c_2, c_3, d_0, d_1)` determine a unique Lie character of `𝔤_{≥ 1}`
taking those values on `(p_0, p_1, p_2, p_3, q_0, q_1)`. -/
theorem existsUnique_lieCharacter_wittGeIdeal_one (c : Fin 4 → K) (d : Fin 2 → K) :
    ∃! φ : LieAlgebra.LieCharacter K B₁,
      φ (witt2P0 (K := K)) = c 0 ∧ φ (witt2P1 (K := K)) = c 1 ∧
      φ (witt2P2 (K := K)) = c 2 ∧ φ (witt2P3 (K := K)) = c 3 ∧
      φ (witt2Q0 (K := K)) = d 0 ∧ φ (witt2Q1 (K := K)) = d 1 := by
  refine ⟨mkWitt2Char K c d, ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩, ?_⟩
  rintro φ ⟨h0, h1, h2, h3, hq0, hq1⟩
  rw [lieCharacter_wittGeIdeal_one_eq_mkWitt2Char K φ]
  congr 1
  · ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  · ext j; fin_cases j <;> simp [hq0, hq1]

end Witt2CharZero

end Papers.arxiv_2506_18262
