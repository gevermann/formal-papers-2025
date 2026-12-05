module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Auffarth, Jorge Duque Franco, "On
   the Picard number and the extension degree of period matrices of complex tori",
   arXiv:2503.21642, https://arxiv.org/abs/2503.21642, DOI:
   https://doi.org/10.1016/j.jpaa.2025.108097. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Isogeny
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.NeronSeveri
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.PeriodMatrix
public import Papers.arxiv_2503_21642.PeriodExtension
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ENat.Basic

import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.PoincareReducibility
import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.SimplePicardBounds
import Papers.arxiv_2503_21642.PicardRankMatrix
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Picard Number Upper Bounds and Structure Theorems for Period Degree Three

This module formalizes the Picard number upper bounds for abelian varieties from Poincaré
decompositions, the odd period-degree corollary, the sharp structure dichotomy for polarizable
complex tori with `ρ(X) = g(g + 1) / 2` and no CM elliptic subtorus, the elimination of simple
abelian surfaces with period extension degree `3`, the main cubic period-degree structure theorem,
and an intended-domain non-vacuity witness for every dimension `g ≥ 2`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_21642.two_mul_picardNumber_pow_le_of_isSimple`,
  `Papers.arxiv_2503_21642.picardNumber_pow_le_of_isSimple`.
- `Papers.arxiv_2503_21642.prop_1303_nat`, `Papers.arxiv_2503_21642.prop_1303_rat`,
  `Papers.arxiv_2503_21642.two_mul_picardNumber_le_of_no_cm_elliptic`,
  `Papers.arxiv_2503_21642.picardNumber_le_half_dim_mul_succ_of_no_cm_elliptic`.
- `Papers.arxiv_2503_21642.no_cm_elliptic_of_odd_periodDegree`,
  `Papers.arxiv_2503_21642.cor_1303`,
  `Papers.arxiv_2503_21642.cor_1303_of_periodMatrixDegree`.
- `Papers.arxiv_2503_21642.structure_dichotomy_of_picardNumber_eq_half_dim_mul_succ`.
- `Papers.arxiv_2503_21642.not_exists_simple_surface_periodDegree_three`,
  `Papers.arxiv_2503_21642.thm_main_of_periodDegree`,
  `Papers.arxiv_2503_21642.thm_main`,
  `Papers.arxiv_2503_21642.thm_main_nonvacuous`.

## Source correspondence

- `arXiv:2503.21642`, `s3.tex`:
  - Lines 67–70 (`\label{eq:1102}`, Hulek–Laface Corollary 2.5):
    `two_mul_picardNumber_pow_le_of_isSimple`, `picardNumber_pow_le_of_isSimple`.
  - Lines 74–110: `prop_1303_nat`, `prop_1303_rat`,
    `two_mul_picardNumber_le_of_no_cm_elliptic`,
    `picardNumber_le_half_dim_mul_succ_of_no_cm_elliptic`.
  - Lines 114–121: `no_cm_elliptic_of_odd_periodDegree`, `cor_1303`,
    `cor_1303_of_periodMatrixDegree`.
  - Lines 127–161 (proof of `\label{thm:main}` and Remark 3.4):
    `structure_dichotomy_of_picardNumber_eq_half_dim_mul_succ`,
    `not_exists_simple_surface_periodDegree_three`, `thm_main_of_periodDegree`.
- `arXiv:2503.21642`, `intro.tex`:
  - Lines 32–37: `thm_main`, `thm_main_nonvacuous`.
-/

public section
noncomputable section

universe u

namespace Papers.arxiv_2503_21642

open PaperLib.AlgebraicGeometry PaperLib.AlgebraicGeometry.ComplexTorus Function
open scoped IntermediateField

/-! ### 1. Hulek–Laface upper bound for powers of a simple abelian variety -/

/-- Hulek–Laface Picard bound for a power of a simple polarizable complex torus, in natural-number
form `2 * ρ(A^k) ≤ dim(A) * k * (2 * k + 1)`. -/
theorem two_mul_picardNumber_pow_le_of_isSimple {A : ComplexTorus.{u}} (hA : A.IsSimple)
    (hp : A.IsPolarizable) (k : ℕ) :
    2 * (A.pow k).picardNumber ≤ A.dim * k * (2 * k + 1) :=
  IsSimple.two_mul_picardNumber_pow_le hA hp k

/-- Hulek–Laface Picard bound for a power of a simple polarizable complex torus, in rational form
`ρ(A^k) ≤ (1 / 2) * dim(A) * k * (2 * k + 1)`. -/
theorem picardNumber_pow_le_of_isSimple {A : ComplexTorus.{u}} (hA : A.IsSimple)
    (hp : A.IsPolarizable) (k : ℕ) :
    ((A.pow k).picardNumber : ℚ) ≤
      (1 / 2 : ℚ) * (A.dim : ℚ) * (k : ℚ) * (2 * (k : ℚ) + 1) := by
  have hnat : (2 * (A.pow k).picardNumber : ℚ) ≤ (A.dim * k * (2 * k + 1) : ℚ) := by
    exact_mod_cast two_mul_picardNumber_pow_le_of_isSimple hA hp k
  linarith

/-! ### 2. Picard number upper bound from Poincaré decomposition -/

private lemma sum_sq_le_sq_sum_aux {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]; omega

private lemma two_mul_sq_eq_self_add_sq_add_mul_pred (k : ℕ) :
    2 * k ^ 2 = k + k ^ 2 + k * (k - 1) := by
  cases k with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel]; ring

private lemma picardNumber_add_finPi_pow {l m : ℕ} {A : Fin l → ComplexTorus.{u}}
    {kA : Fin l → ℕ} {E : Fin m → ComplexTorus.{u}} {kE : Fin m → ℕ}
    (hApol : ∀ i, (A i).IsPolarizable) (hAsim : ∀ i, (A i).IsSimple)
    (hEpol : ∀ j, (E j).IsPolarizable) (hEsim : ∀ j, (E j).IsSimple)
    (hpairA : Pairwise fun i₁ i₂ ↦ ¬ (A i₁).AreIsogenous (A i₂))
    (hpairE : Pairwise fun j₁ j₂ ↦ ¬ (E j₁).AreIsogenous (E j₂))
    (hpairAE : ∀ i j, ¬ (A i).AreIsogenous (E j)) :
    ((finPi fun i ↦ (A i).pow (kA i)).prod (finPi fun j ↦ (E j).pow (kE j))).picardNumber =
      (∑ i : Fin l, ((A i).pow (kA i)).picardNumber) +
        (∑ j : Fin m, ((E j).pow (kE j)).picardNumber) := by
  let B : Fin (l + m) → ComplexTorus.{u} := Fin.addCases A E
  let k : Fin (l + m) → ℕ := Fin.addCases kA kE
  have hBpol : ∀ x : Fin (l + m), (B x).IsPolarizable :=
    Fin.addCases (motive := fun x ↦ (B x).IsPolarizable)
      (fun i ↦ by simpa [B] using hApol i) (fun j ↦ by simpa [B] using hEpol j)
  have hBsim : ∀ x : Fin (l + m), (B x).IsSimple :=
    Fin.addCases (motive := fun x ↦ (B x).IsSimple)
      (fun i ↦ by simpa [B] using hAsim i) (fun j ↦ by simpa [B] using hEsim j)
  have hBpair : Pairwise fun x y ↦ ¬ (B x).AreIsogenous (B y) := by
    intro x y hxy
    refine Fin.addCases (motive := fun x ↦ x ≠ y → ¬ (B x).AreIsogenous (B y))
      (fun i ↦ Fin.addCases (motive := fun y ↦ Fin.castAdd m i ≠ y →
          ¬ (B (Fin.castAdd m i)).AreIsogenous (B y))
        (fun i' hne ↦ by
          simpa [B] using hpairA fun h ↦ hne (congrArg (Fin.castAdd m) h))
        (fun j _ ↦ by simpa [B] using hpairAE i j) y)
      (fun j ↦ Fin.addCases (motive := fun y ↦ Fin.natAdd l j ≠ y →
          ¬ (B (Fin.natAdd l j)).AreIsogenous (B y))
        (fun i _ h ↦ hpairAE i j (by simpa [B] using h.symm))
        (fun j' hne ↦ by
          simpa [B] using hpairE fun h ↦ hne (congrArg (Fin.natAdd l) h)) y) x hxy
  have hiso : (finPi fun x : Fin (l + m) ↦ (B x).pow (k x)).Iso
      ((finPi fun i ↦ (A i).pow (kA i)).prod (finPi fun j ↦ (E j).pow (kE j))) := by
    simpa [B, k] using finPiAddIso (fun x : Fin (l + m) ↦ (B x).pow (k x))
  rw [← hiso.picardNumber_eq,
    picardNumber_finPi_pow_of_pairwise_not_areIsogenous k hBpol hBsim hBpair,
    Fin.sum_univ_add]
  simp [B, k]

private lemma two_mul_picardNumber_sum_simple_le {l : ℕ} {A : Fin l → ComplexTorus.{u}}
    {kA : Fin l → ℕ} (hApol : ∀ i, (A i).IsPolarizable) (hAsim : ∀ i, (A i).IsSimple)
    (hAnoCM : ∀ i, ¬ (A i).HasComplexMultiplication) :
    let s₁ : Finset (Fin l) := Finset.univ.filter fun i ↦ 2 ≤ (A i).dim
    let s₂ : Finset (Fin l) := Finset.univ.filter fun i ↦ (A i).dim = 1
    Disjoint s₁ s₂ ∧ s₁ ∪ s₂ = Finset.univ ∧
      (∑ i : Fin l, ((A i).pow (kA i)).dim) =
        (∑ i ∈ s₁, (A i).dim * kA i) + (∑ i ∈ s₂, kA i) ∧
      (∑ i : Fin l, 2 * ((A i).pow (kA i)).picardNumber) ≤
        ((∑ i ∈ s₁, (A i).dim * kA i) + (∑ i ∈ s₂, kA i)) +
          (2 * (∑ i ∈ s₁, (A i).dim * kA i ^ 2) + (∑ i ∈ s₂, kA i ^ 2)) := by
  classical
  intro s₁ s₂
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext i; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have hpos : 0 < (A i).dim := ((A i).isSimple_iff.mp (hAsim i)).1
    omega
  have hdim : (∑ i : Fin l, ((A i).pow (kA i)).dim) =
      (∑ i ∈ s₁, (A i).dim * kA i) + (∑ i ∈ s₂, kA i) := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [dim_pow, mul_comm]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        rw [dim_pow, (Finset.mem_filter.mp hi).2, mul_one]
  have hs₁ : ∑ i ∈ s₁, 2 * ((A i).pow (kA i)).picardNumber ≤
      (∑ i ∈ s₁, (A i).dim * kA i) + 2 * (∑ i ∈ s₁, (A i).dim * kA i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      have h := two_mul_picardNumber_pow_le_of_isSimple (hAsim i) (hApol i) (kA i)
      linarith [show (A i).dim * kA i * (2 * kA i + 1) =
        (A i).dim * kA i + 2 * ((A i).dim * kA i ^ 2) by ring]
  have hs₂ : ∑ i ∈ s₂, 2 * ((A i).pow (kA i)).picardNumber =
      (∑ i ∈ s₂, kA i) + (∑ i ∈ s₂, kA i ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hell : (A i).IsEllipticCurve := (A i).isEllipticCurve_iff.mpr (Finset.mem_filter.mp hi).2
    rw [hell.two_mul_picardNumber_pow_of_not_hasComplexMultiplication (hAnoCM i) (kA i)]; ring
  refine ⟨hdisj, hunion, hdim, ?_⟩
  rw [← hunion, Finset.sum_union hdisj, hs₂]; omega

/-- Explicit Poincaré-decomposition upper bound on the Picard number in natural-number form:
when `X` is isogenous to a product of powers of pairwise non-isogenous simple abelian varieties
`A_i` (none of which is a CM elliptic curve) and CM elliptic curves `E_j`, we have
`2 * ρ(X) ≤ g(g + 1) + ∑ j, kE j * (kE j - 1)`. -/
theorem prop_1303_nat {X : ComplexTorus.{u}} {l m : ℕ} {A : Fin l → ComplexTorus.{u}}
    {kA : Fin l → ℕ} {E : Fin m → ComplexTorus.{u}} {kE : Fin m → ℕ}
    (hA : ∀ i : Fin l, (A i).IsPolarizable ∧ (A i).IsSimple ∧
      ¬ (A i).HasComplexMultiplication ∧ 1 ≤ kA i)
    (hE : ∀ j : Fin m, (E j).IsEllipticCurve ∧ (E j).HasComplexMultiplication ∧ 1 ≤ kE j)
    (hpairA : Pairwise fun i₁ i₂ ↦ ¬ (A i₁).AreIsogenous (A i₂))
    (hpairE : Pairwise fun j₁ j₂ ↦ ¬ (E j₁).AreIsogenous (E j₂))
    (hpairAE : ∀ i j, ¬ (A i).AreIsogenous (E j))
    (hiso : X.AreIsogenous
      ((finPi fun i ↦ (A i).pow (kA i)).prod (finPi fun j ↦ (E j).pow (kE j)))) :
    2 * X.picardNumber ≤ X.dim * (X.dim + 1) + ∑ j : Fin m, kE j * (kE j - 1) := by
  classical
  have hpic : X.picardNumber =
      (∑ i : Fin l, ((A i).pow (kA i)).picardNumber) +
        (∑ j : Fin m, ((E j).pow (kE j)).picardNumber) := by
    rw [hiso.picardNumber_eq]
    exact picardNumber_add_finPi_pow (fun i ↦ (hA i).1) (fun i ↦ (hA i).2.1)
      (fun j ↦ (hE j).1.isPolarizable) (fun j ↦ (hE j).1.isSimple) hpairA hpairE hpairAE
  obtain ⟨_, _, hA_dim, hA_pic⟩ := two_mul_picardNumber_sum_simple_le
    (fun i ↦ (hA i).1) (fun i ↦ (hA i).2.1) (fun i ↦ (hA i).2.2.1) (kA := kA)
  set s₁ : Finset (Fin l) := Finset.univ.filter fun i ↦ 2 ≤ (A i).dim
  set s₂ : Finset (Fin l) := Finset.univ.filter fun i ↦ (A i).dim = 1
  have hdim_eq : X.dim =
      (∑ i ∈ s₁, (A i).dim * kA i) + (∑ i ∈ s₂, kA i) + (∑ j : Fin m, kE j) := by
    rw [hiso.dim_eq, dim_prod, dim_finPi, dim_finPi, hA_dim]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [dim_pow, (E j).isEllipticCurve_iff.mp (hE j).1, mul_one]
  have hE_eq : ∑ j : Fin m, 2 * ((E j).pow (kE j)).picardNumber =
      (∑ j : Fin m, kE j) + (∑ j : Fin m, kE j ^ 2) + (∑ j : Fin m, kE j * (kE j - 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [(hE j).1.picardNumber_pow_of_hasComplexMultiplication (hE j).2.1 (kE j)]
      exact two_mul_sq_eq_self_add_sq_add_mul_pred (kE j)
  have hsq1 : 2 * (∑ i ∈ s₁, (A i).dim * kA i ^ 2) ≤ (∑ i ∈ s₁, (A i).dim * kA i) ^ 2 := by
    have hstep : 2 * (∑ i ∈ s₁, (A i).dim * kA i ^ 2) ≤ ∑ i ∈ s₁, ((A i).dim * kA i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ by nlinarith [(Finset.mem_filter.mp hi).2]
    exact hstep.trans (sum_sq_le_sq_sum_aux s₁ fun i ↦ (A i).dim * kA i)
  have hsq2 : (∑ i ∈ s₂, kA i ^ 2) ≤ (∑ i ∈ s₂, kA i) ^ 2 := sum_sq_le_sq_sum_aux s₂ kA
  have hsq3 : (∑ j : Fin m, kE j ^ 2) ≤ (∑ j : Fin m, kE j) ^ 2 :=
    sum_sq_le_sq_sum_aux Finset.univ kE
  have hsq_all : 2 * (∑ i ∈ s₁, (A i).dim * kA i ^ 2) + (∑ i ∈ s₂, kA i ^ 2) +
      (∑ j : Fin m, kE j ^ 2) ≤ X.dim ^ 2 := by
    rw [hdim_eq]
    set a := ∑ i ∈ s₁, (A i).dim * kA i
    set b := ∑ i ∈ s₂, kA i
    set c := ∑ j : Fin m, kE j
    have htri : a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by nlinarith
    omega
  rw [hpic, mul_add, Finset.mul_sum, Finset.mul_sum, hE_eq]
  have hdim_sq : X.dim + X.dim ^ 2 = X.dim * (X.dim + 1) := by ring
  omega

/-- Rational form of the Poincaré-decomposition upper bound on the Picard number:
`ρ(X) ≤ (1 / 2) * (g(g + 1) + ∑ j, kE j * (kE j - 1))`. -/
theorem prop_1303_rat {X : ComplexTorus.{u}} {l m : ℕ} {A : Fin l → ComplexTorus.{u}}
    {kA : Fin l → ℕ} {E : Fin m → ComplexTorus.{u}} {kE : Fin m → ℕ}
    (hA : ∀ i : Fin l, (A i).IsPolarizable ∧ (A i).IsSimple ∧
      ¬ (A i).HasComplexMultiplication ∧ 1 ≤ kA i)
    (hE : ∀ j : Fin m, (E j).IsEllipticCurve ∧ (E j).HasComplexMultiplication ∧ 1 ≤ kE j)
    (hpairA : Pairwise fun i₁ i₂ ↦ ¬ (A i₁).AreIsogenous (A i₂))
    (hpairE : Pairwise fun j₁ j₂ ↦ ¬ (E j₁).AreIsogenous (E j₂))
    (hpairAE : ∀ i j, ¬ (A i).AreIsogenous (E j))
    (hiso : X.AreIsogenous
      ((finPi fun i ↦ (A i).pow (kA i)).prod (finPi fun j ↦ (E j).pow (kE j)))) :
    (X.picardNumber : ℚ) ≤
      (1 / 2 : ℚ) * ((X.dim : ℚ) * ((X.dim : ℚ) + 1) +
        ∑ j : Fin m, (kE j : ℚ) * ((kE j : ℚ) - 1)) := by
  have hnat : ((2 * X.picardNumber : ℕ) : ℚ) ≤
      ((X.dim * (X.dim + 1) + ∑ j : Fin m, kE j * (kE j - 1) : ℕ) : ℚ) :=
    Nat.cast_le.mpr (prop_1303_nat hA hE hpairA hpairE hpairAE hiso)
  have hsum : ((∑ j : Fin m, kE j * (kE j - 1) : ℕ) : ℚ) =
      ∑ j : Fin m, (kE j : ℚ) * ((kE j : ℚ) - 1) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_sub (hE j).2.2, Nat.cast_one]
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    hsum] at hnat
  linarith

private lemma no_cm_factor_of_no_cm_subtorus {X : ComplexTorus.{u}} {r : ℕ}
    {B : Fin r → ComplexTorus.{u}} {k : Fin r → ℕ}
    (hsim : ∀ i : Fin r, (B i).IsSimple) (hk : ∀ i : Fin r, 1 ≤ k i)
    (hiso : X.AreIsogenous (finPi fun i : Fin r ↦ (B i).pow (k i)))
    (hnoCM : ¬ ∃ (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W),
      (X.subtorus W hW).IsEllipticCurve ∧ (X.subtorus W hW).HasComplexMultiplication) :
    ∀ i : Fin r, ¬ (B i).HasComplexMultiplication := by
  intro i hCM
  have hsub : ∃ (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W),
      (X.subtorus W hW).AreIsogenous (B i) :=
    (exists_subtorus_areIsogenous_iff_exists_factor (hsim i) hsim hk hiso).mpr
      ⟨i, AreIsogenous.refl (B i)⟩
  obtain ⟨W, hW, hWB⟩ := hsub
  exact hnoCM ⟨W, hW, hWB.isEllipticCurve_iff.mpr ((B i).hasComplexMultiplication_iff.mp hCM).1,
    hWB.hasComplexMultiplication_iff.mpr hCM⟩

/-- If a polarizable complex torus `X` contains no elliptic curve with complex multiplication, then
`2 * ρ(X) ≤ dim(X) * (dim(X) + 1)`. -/
theorem two_mul_picardNumber_le_of_no_cm_elliptic {X : ComplexTorus.{u}} (hX : X.IsPolarizable)
    (hnoCM : ¬ ∃ (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W),
      (X.subtorus W hW).IsEllipticCurve ∧ (X.subtorus W hW).HasComplexMultiplication) :
    2 * X.picardNumber ≤ X.dim * (X.dim + 1) := by
  obtain ⟨r, B, k, hBk, hpair, hiso⟩ := hX.exists_simple_pow_decomposition
  have hnoCM_B := no_cm_factor_of_no_cm_subtorus (fun i ↦ (hBk i).2.1) (fun i ↦ (hBk i).2.2)
    hiso hnoCM
  let E0 : Fin 0 → ComplexTorus.{u} := Fin.elim0
  let k0 : Fin 0 → ℕ := Fin.elim0
  let Y : Fin (r + 0) → ComplexTorus.{u} := fun i ↦ (B i).pow (k i)
  have hprod : X.AreIsogenous
      ((finPi fun i : Fin r ↦ (B i).pow (k i)).prod
        (finPi fun j : Fin 0 ↦ (E0 j).pow (k0 j))) := by
    have h1 : (finPi Y).Iso
        ((finPi fun i : Fin r ↦ (B i).pow (k i)).prod
          (finPi fun j : Fin 0 ↦ (E0 j).pow (k0 j))) := by
      have heq : (finPi fun j : Fin 0 ↦ Y (Fin.natAdd r j)) =
          (finPi fun j : Fin 0 ↦ (E0 j).pow (k0 j)) := by
        congr 1; funext j; exact Fin.elim0 j
      simpa [Y, heq] using finPiAddIso Y
    exact hiso.trans h1.areIsogenous
  have hbound := prop_1303_nat (A := B) (kA := k) (E := E0) (kE := k0)
    (fun i ↦ ⟨(hBk i).1, (hBk i).2.1, hnoCM_B i, (hBk i).2.2⟩)
    (fun j ↦ Fin.elim0 j) hpair (fun j ↦ Fin.elim0 j) (fun _ j ↦ Fin.elim0 j) hprod
  simpa using hbound

/-- Integer-division form of the Picard number bound for polarizable complex tori without CM
elliptic subtori: `ρ(X) ≤ dim(X) * (dim(X) + 1) / 2`. -/
theorem picardNumber_le_half_dim_mul_succ_of_no_cm_elliptic {X : ComplexTorus.{u}}
    (hX : X.IsPolarizable)
    (hnoCM : ¬ ∃ (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W),
      (X.subtorus W hW).IsEllipticCurve ∧ (X.subtorus W hW).HasComplexMultiplication) :
    X.picardNumber ≤ X.dim * (X.dim + 1) / 2 := by
  have h := two_mul_picardNumber_le_of_no_cm_elliptic hX hnoCM
  omega

/-! ### 3. Odd period extension degree corollary -/

/-- If a complex torus `X` has finite odd period extension degree, then `X` contains no elliptic
curve with complex multiplication. -/
theorem no_cm_elliptic_of_odd_periodDegree {X : ComplexTorus.{u}} {d : ℕ}
    (hd : periodDegree X = (d : ℕ∞)) (hodd : Odd d) :
    ¬ ∃ (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W),
      (X.subtorus W hW).IsEllipticCurve ∧ (X.subtorus W hW).HasComplexMultiplication := by
  rintro ⟨W, hW, hE, hCM⟩
  let E := X.subtorus W hW
  have hdE : periodDegree E = ((2 : ℕ) : ℕ∞) :=
    (IsEllipticCurve.hasComplexMultiplication_iff_periodDegree_eq_two hE).mp hCM
  obtain ⟨_, hfdX, hfrX⟩ := (periodDegree_eq_natCast_iff X).mp hd
  obtain ⟨_, hfdE, hfrE⟩ := (periodDegree_eq_natCast_iff E).mp hdE
  have hle : periodField E ≤ periodField X := periodField_subtorus_le X W hW
  let _ : Algebra (periodField E) (periodField X) :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ (periodField E) (periodField X) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext rfl
  have _ : FiniteDimensional (periodField E) (periodField X) :=
    FiniteDimensional.right ℚ (periodField E) (periodField X)
  have hmul : Module.finrank ℚ (periodField E) *
      Module.finrank (periodField E) (periodField X) = Module.finrank ℚ (periodField X) :=
    Module.finrank_mul_finrank ℚ (periodField E) (periodField X)
  rw [hfrE, hfrX] at hmul
  obtain ⟨k, rfl⟩ := hodd
  omega

/-- If an abelian variety `X` of dimension `g` has normalized period matrix `τ` and finite odd
period extension degree `d`, then `2 * ρ(X) ≤ g * (g + 1)` and `ρ(X) ≤ g * (g + 1) / 2`. -/
theorem cor_1303 {X : ComplexTorus.{u}} {g d : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsPolarizable) (hτ : X.HasPeriodMatrix g τ)
    (hd : periodDegree X = (d : ℕ∞)) (hodd : Odd d) :
    2 * X.picardNumber ≤ g * (g + 1) ∧ X.picardNumber ≤ g * (g + 1) / 2 := by
  have hnoCM := no_cm_elliptic_of_odd_periodDegree hd hodd
  have h2 := two_mul_picardNumber_le_of_no_cm_elliptic hX hnoCM
  rw [hτ.dim_eq] at h2
  exact ⟨h2, by omega⟩

/-- Equivalent formulation of the odd period-degree Picard bound taking `periodMatrixDegree τ`. -/
theorem cor_1303_of_periodMatrixDegree {X : ComplexTorus.{u}} {g d : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsPolarizable) (hτ : X.HasPeriodMatrix g τ)
    (hd : periodMatrixDegree τ = (d : ℕ∞)) (hodd : Odd d) :
    2 * X.picardNumber ≤ g * (g + 1) ∧ X.picardNumber ≤ g * (g + 1) / 2 :=
  cor_1303 hX hτ ((HasPeriodMatrix.periodDegree_eq hτ).trans hd) hodd

/-! ### 4. Sharp structure dichotomy at `ρ(X) = g(g + 1) / 2` without CM elliptic subtori -/

private lemma simple_surface_picardNumber_eq_three {A : ComplexTorus.{u}} {k : ℕ}
    (hApol : A.IsPolarizable) (hAsim : A.IsSimple) (hAdim : A.dim = 2) (hk : 1 ≤ k)
    (hρ : 2 * (A.pow k).picardNumber = (2 * k) * (2 * k + 1)) : A.picardNumber = 3 := by
  have hpow := two_mul_picardNumber_pow hApol k
  have hρle : 2 * A.picardNumber ≤ 6 := by
    have := hAsim.two_mul_picardNumber_le_three_mul_dim hApol; omega
  have hendle : Module.finrank ℤ A.End ≤ 4 := by
    have := hAsim.finrank_end_le_two_mul_dim; omega
  have h1 : 2 * k * A.picardNumber ≤ 6 * k := by nlinarith
  have h2 : k * (k - 1) * Module.finrank ℤ A.End ≤ k * (k - 1) * 4 :=
    Nat.mul_le_mul_left (k * (k - 1)) hendle
  have hsplit : 6 * k + k * (k - 1) * 4 = (2 * k) * (2 * k + 1) := by
    cases k with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; ring
  nlinarith

private lemma areIsogenous_of_finPi_card_one {X : ComplexTorus.{u}} {r : ℕ}
    {Y : Fin r → ComplexTorus.{u}} (hr1 : r = 1) (i₀ : Fin r) (hiso : X.AreIsogenous (finPi Y)) :
    X.AreIsogenous (Y i₀) := by
  let eqv : Fin 1 ≃ Fin r :=
    { toFun := fun _ ↦ i₀, invFun := fun _ ↦ 0
      left_inv := fun x ↦ Fin.ext (by omega), right_inv := fun y ↦ Fin.ext (by omega) }
  exact hiso.trans ((finPiCongr eqv Y).symm.areIsogenous.trans
    (finPiOneIso (fun _ : Fin 1 ↦ Y i₀)).areIsogenous)

/-- **Structure dichotomy at `ρ(X) = g(g + 1) / 2` without CM elliptic subtori**: if `X` is a
polarizable complex torus of dimension `g ≥ 2` with `2 * ρ(X) = g * (g + 1)` containing no CM
elliptic curve, then either `X` is isogenous to `E^g` for a non-CM elliptic curve `E`, or `g = 2k`
is even and `X` is isogenous to `A^k` for a simple polarizable abelian surface `A` with
`ρ(A) = 3`. -/
theorem structure_dichotomy_of_picardNumber_eq_half_dim_mul_succ {X : ComplexTorus.{u}}
    (hX : X.IsPolarizable) (hg : 2 ≤ X.dim)
    (hρ : 2 * X.picardNumber = X.dim * (X.dim + 1))
    (hnoCM : ¬ ∃ (W : Submodule ℂ X.space) (hW : X.IsSubtorusSubspace W),
      (X.subtorus W hW).IsEllipticCurve ∧ (X.subtorus W hW).HasComplexMultiplication) :
    (∃ E : ComplexTorus.{u}, E.IsEllipticCurve ∧ ¬ E.HasComplexMultiplication ∧
      X.AreIsogenous (E.pow X.dim)) ∨
    (∃ (A : ComplexTorus.{u}) (k : ℕ), A.IsPolarizable ∧ A.IsSimple ∧ A.dim = 2 ∧
      A.picardNumber = 3 ∧ 1 ≤ k ∧ X.dim = 2 * k ∧ X.AreIsogenous (A.pow k)) := by
  classical
  obtain ⟨r, B, k, hBk, hpair, hiso⟩ := hX.exists_simple_pow_decomposition
  have hnoCM_B := no_cm_factor_of_no_cm_subtorus (fun i ↦ (hBk i).2.1) (fun i ↦ (hBk i).2.2)
    hiso hnoCM
  obtain ⟨hdisj, hunion, hB_dim, hB_pic⟩ := two_mul_picardNumber_sum_simple_le
    (fun i ↦ (hBk i).1) (fun i ↦ (hBk i).2.1) hnoCM_B (kA := k)
  set s₁ : Finset (Fin r) := Finset.univ.filter fun i ↦ 2 ≤ (B i).dim
  set s₂ : Finset (Fin r) := Finset.univ.filter fun i ↦ (B i).dim = 1
  have hr_eq : r = s₁.card + s₂.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let l := s₁.card; let m := s₂.card
  let e₁ : Fin l ≃ s₁ := s₁.equivFin.symm; let e₂ : Fin m ≃ s₂ := s₂.equivFin.symm
  let n : Fin l → ℕ := fun a ↦ (B (e₁ a).1).dim
  let kA : Fin l → ℕ := fun a ↦ k (e₁ a).1
  let kE : Fin m → ℕ := fun b ↦ k (e₂ b).1
  have hn : ∀ a : Fin l, 2 ≤ n a := fun a ↦ (Finset.mem_filter.mp (e₁ a).2).2
  have hkA : ∀ a : Fin l, 1 ≤ kA a := fun a ↦ (hBk (e₁ a).1).2.2
  have hkE : ∀ b : Fin m, 1 ≤ kE b := fun b ↦ (hBk (e₂ b).1).2.2
  have hs₁_d : ∑ i ∈ s₁, (B i).dim * k i = ∑ a : Fin l, n a * kA a :=
    (Finset.sum_attach s₁ _).symm.trans (Equiv.sum_comp e₁ fun x : s₁ ↦ (B x.1).dim * k x.1).symm
  have hs₁_s : ∑ i ∈ s₁, (B i).dim * k i ^ 2 = ∑ a : Fin l, n a * kA a ^ 2 :=
    (Finset.sum_attach s₁ _).symm.trans
      (Equiv.sum_comp e₁ fun x : s₁ ↦ (B x.1).dim * k x.1 ^ 2).symm
  have hs₂_d : ∑ i ∈ s₂, k i = ∑ b : Fin m, kE b :=
    (Finset.sum_attach s₂ _).symm.trans (Equiv.sum_comp e₂ fun x : s₂ ↦ k x.1).symm
  have hs₂_s : ∑ i ∈ s₂, k i ^ 2 = ∑ b : Fin m, kE b ^ 2 :=
    (Finset.sum_attach s₂ _).symm.trans (Equiv.sum_comp e₂ fun x : s₂ ↦ k x.1 ^ 2).symm
  have hdim_eq : X.dim = (∑ a : Fin l, n a * kA a) + (∑ b : Fin m, kE b) := by
    rw [hiso.dim_eq, dim_finPi, hB_dim, hs₁_d, hs₂_d]
  have hpic_eq : X.picardNumber = ∑ i : Fin r, ((B i).pow (k i)).picardNumber := by
    rw [hiso.picardNumber_eq]
    exact picardNumber_finPi_pow_of_pairwise_not_areIsogenous k
      (fun i ↦ (hBk i).1) (fun i ↦ (hBk i).2.1) hpair
  have h2pic_le : 2 * X.picardNumber ≤
      X.dim + (2 * (∑ a : Fin l, n a * kA a ^ 2) + (∑ b : Fin m, kE b ^ 2)) := by
    rw [hpic_eq, Finset.mul_sum, hdim_eq, ← hs₁_d, ← hs₁_s, ← hs₂_d, ← hs₂_s]; exact hB_pic
  have hsq_le := fin_two_mul_sum_sq_add_sum_sq_le (kA := kA) (kE := kE) hn
  have hsq_eq : 2 * (∑ a : Fin l, n a * kA a ^ 2) + (∑ b : Fin m, kE b ^ 2) =
      ((∑ a : Fin l, n a * kA a) + (∑ b : Fin m, kE b)) ^ 2 := by
    have hdim_sq : X.dim * (X.dim + 1) = X.dim + X.dim ^ 2 := by ring
    rw [hdim_sq] at hρ; rw [← hdim_eq] at hsq_le ⊢; omega
  have hlm : 1 ≤ l + m := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hiso.dim_eq, dim_finPi] at hg; subst hr0; simp at hg
  rcases (fin_two_mul_sum_sq_add_sum_sq_eq_iff hn hkA hkE hlm).mp hsq_eq with
    ⟨hl1, hm0, hn2⟩ | ⟨hl0, hm1⟩
  · right
    let a₀ : Fin l := ⟨0, by omega⟩
    let i₀ : Fin r := (e₁ a₀).1
    have hAdim : (B i₀).dim = 2 := hn2 a₀
    have hiso_pow : X.AreIsogenous ((B i₀).pow (k i₀)) :=
      areIsogenous_of_finPi_card_one (by omega) i₀ hiso
    have hXdim : X.dim = 2 * k i₀ := by rw [hiso_pow.dim_eq, dim_pow, hAdim]; ring
    have hAρ : (B i₀).picardNumber = 3 :=
      simple_surface_picardNumber_eq_three (hBk i₀).1 (hBk i₀).2.1 hAdim (hBk i₀).2.2
        (by rw [← hiso_pow.picardNumber_eq, hρ, hXdim])
    exact ⟨B i₀, k i₀, (hBk i₀).1, (hBk i₀).2.1, hAdim, hAρ, (hBk i₀).2.2, hXdim, hiso_pow⟩
  · left
    let b₀ : Fin m := ⟨0, by omega⟩
    let i₀ : Fin r := (e₂ b₀).1
    have hEdim : (B i₀).dim = 1 := (Finset.mem_filter.mp (e₂ b₀).2).2
    have hiso_pow : X.AreIsogenous ((B i₀).pow (k i₀)) :=
      areIsogenous_of_finPi_card_one (by omega) i₀ hiso
    have hXdim : X.dim = k i₀ := by rw [hiso_pow.dim_eq, dim_pow, hEdim, mul_one]
    exact ⟨B i₀, (B i₀).isEllipticCurve_iff.mpr hEdim, hnoCM_B i₀, hXdim ▸ hiso_pow⟩

/-! ### 5. Elimination of simple abelian surfaces with period degree three and main theorem -/

private def finTwoEquivFinOneSum : Fin 2 ≃ Fin 1 ⊕ Fin 1 where
  toFun := ![Sum.inl 0, Sum.inr 0]
  invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  left_inv i := by fin_cases i <;> rfl
  right_inv s := by rcases s with i | i <;> fin_cases i <;> rfl

private def spanSingletonLinearEquiv {V : Type u} [AddCommGroup V] [Module ℂ V]
    (v₀ : V) (hv₀ : v₀ ≠ 0) : ℂ ≃ₗ[ℂ] Submodule.span ℂ ({v₀} : Set V) :=
  LinearEquiv.ofBijective
    { toFun z := ⟨z • v₀, Submodule.smul_mem _ z (Submodule.subset_span (Set.mem_singleton v₀))⟩
      map_add' z₁ z₂ := Subtype.ext (add_smul z₁ z₂ v₀)
      map_smul' c z := Subtype.ext (mul_smul c z v₀) }
    ⟨fun z₁ z₂ h ↦ by
      have h' : (z₁ - z₂) • v₀ = 0 := by
        rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val h
      exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hv₀),
     fun ⟨w, hw⟩ ↦ by
      obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact ⟨z, rfl⟩⟩

private def ellipticCurveInSpace {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (v₀ : V) (hv₀ : v₀ ≠ 0) (τ₀ : ℂ) (hτ₀ : τ₀.im ≠ 0) : ComplexTorus.{u} :=
  let L := Submodule.span ℂ ({v₀} : Set V)
  let e : ℂ ≃ₗ[ℂ] L := spanSingletonLinearEquiv v₀ hv₀
  let bR : Module.Basis (Fin 1 ⊕ Fin 1) ℝ L :=
    ((upperHalfPlaneBasis τ₀ hτ₀).map (e.restrictScalars ℝ)).reindex finTwoEquivFinOneSum
  let Λ : Submodule ℤ L := Submodule.span ℤ (Set.range bR)
  let _ : DiscreteTopology Λ := inferInstance
  { space := L
    lattice := Λ
    isZLattice := ⟨by rw [Submodule.span_span_of_tower, bR.span_eq]⟩ }

private lemma hasPeriodMatrix_ellipticCurveInSpace {V : Type u} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (v₀ : V) (hv₀ : v₀ ≠ 0) (τ₀ : ℂ) (hτ₀ : τ₀.im ≠ 0) :
    (ellipticCurveInSpace v₀ hv₀ τ₀ hτ₀).HasPeriodMatrix 1 (Matrix.of fun _ _ ↦ τ₀) := by
  let L := Submodule.span ℂ ({v₀} : Set V)
  let e : ℂ ≃ₗ[ℂ] L := spanSingletonLinearEquiv v₀ hv₀
  let bR : Module.Basis (Fin 1 ⊕ Fin 1) ℝ L :=
    ((upperHalfPlaneBasis τ₀ hτ₀).map (e.restrictScalars ℝ)).reindex finTwoEquivFinOneSum
  have hliZ : LinearIndependent ℤ bR := bR.linearIndependent.restrict_scalars' ℤ
  let v : Module.Basis (Fin 1) ℂ L := (Module.Basis.singleton (Fin 1) ℂ).map e
  let bL : Module.Basis (Fin 1 ⊕ Fin 1) ℤ (Submodule.span ℤ (Set.range bR)) :=
    Module.Basis.span (R := ℤ) (M := L) hliZ
  refine ⟨v, bL, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    change ((bL (Sum.inr 0)).1 : L) = v 0
    rw [congrArg Subtype.val (Module.Basis.span_apply hliZ (Sum.inr 0))]
    simp [bR, v, finTwoEquivFinOneSum]
  · fin_cases j
    change ((bL (Sum.inl 0)).1 : L) = ∑ i : Fin 1, τ₀ • v i
    rw [congrArg Subtype.val (Module.Basis.span_apply hliZ (Sum.inl 0))]
    simp [bR, v, finTwoEquivFinOneSum, ← map_smul]

private lemma not_areIsogenous_prod_pow_elliptic {A Y E : ComplexTorus.{u}} {m : ℕ}
    (hAsim : A.IsSimple) (hAdim : A.dim = 2) (hE : E.IsEllipticCurve)
    (hiso : (A.prod Y).AreIsogenous (E.pow m)) : False := by
  obtain ⟨f, hf⟩ := hiso
  let h : A.Hom (E.pow m) := f.comp (inl A Y)
  have hh_inj : Injective h.analyticRep := by
    dsimp only [h]
    rw [analyticRep_comp, analyticRep_inl]
    exact (f.isIsogeny_iff_bijective_analyticRep.mp hf).1.comp LinearMap.inl_injective
  have _ : Nontrivial A.space := Module.nontrivial_of_finrank_pos (by omega : 0 < A.dim)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : A.space)
  have hhv₀ : h.analyticRep v₀ ≠ 0 := fun h0 ↦
    hv₀ (hh_inj (h0.trans (map_zero h.analyticRep).symm))
  have hex : ∃ i : Fin m, (h.analyticRep v₀ : Fin m → E.space) i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hhv₀ (funext hall)
  obtain ⟨i, hi⟩ := hex
  let proj : (E.pow m).Hom E :=
    Hom.ofAnalytic (X := E.pow m) (Y := E)
      (LinearMap.proj i : (E.pow m).space →ₗ[ℂ] E.space) fun _ hv ↦ hv i trivial
  let q : A.Hom E := proj.comp h
  have hq_ne : q ≠ 0 := fun hq0 ↦ hi <| by
    have h0 : q.analyticRep v₀ = 0 := by rw [hq0, map_zero, LinearMap.zero_apply]
    dsimp only [q] at h0
    rw [analyticRep_comp, LinearMap.comp_apply] at h0
    have hp := LinearMap.congr_fun (analyticRep_ofAnalytic (X := E.pow m) (Y := E)
      (LinearMap.proj i : (E.pow m).space →ₗ[ℂ] E.space) (fun _ hv ↦ hv i trivial))
      (h.analyticRep v₀)
    exact hp.symm.trans h0
  have hAE : A.AreIsogenous E := ⟨q, Hom.isIsogeny_of_isSimple hAsim hE.isSimple hq_ne⟩
  have hdim_eq : A.dim = E.dim := hAE.dim_eq
  have hEdim : E.dim = 1 := E.isEllipticCurve_iff.mp hE
  omega

/-- No simple polarizable abelian surface has period extension degree `3`. -/
theorem not_exists_simple_surface_periodDegree_three {A : ComplexTorus.{u}}
    (hApol : A.IsPolarizable) (hAsim : A.IsSimple) (hAdim : A.dim = 2)
    (hd : periodDegree A = 3) : False := by
  obtain ⟨τA, hτA⟩ : ∃ τ : Matrix (Fin 2) (Fin 2) ℂ, A.HasPeriodMatrix 2 τ :=
    hAdim ▸ A.exists_hasPeriodMatrix
  obtain ⟨i₀, j₀, hτ₀⟩ := IsPeriodMatrix.exists_entry_im_ne_zero hτA.isPeriodMatrix (by decide)
  let τ₀ : ℂ := τA i₀ j₀
  have _ : Nontrivial A.space := Module.nontrivial_of_finrank_pos (by omega : 0 < A.dim)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : A.space)
  let Y : ComplexTorus.{u} := ellipticCurveInSpace v₀ hv₀ τ₀ hτ₀
  have hτY : Y.HasPeriodMatrix 1 (Matrix.of fun _ _ ↦ τ₀) :=
    hasPeriodMatrix_ellipticCurveInSpace v₀ hv₀ τ₀ hτ₀
  have hYell : Y.IsEllipticCurve := Y.isEllipticCurve_iff.mpr hτY.dim_eq
  have hYpol : Y.IsPolarizable := hYell.isPolarizable
  have hFY_le : periodField Y ≤ periodField A := by
    rw [HasPeriodMatrix.periodField_eq hτY, periodMatrixField_fin_one]
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (HasPeriodMatrix.entry_mem_periodField hτA i₀ j₀))
  let Z : ComplexTorus.{u} := A.prod Y
  have hFZ : periodField Z = periodField A := by
    rw [periodField_prod, sup_eq_left.mpr hFY_le]
  have hdZ : periodDegree Z = ((3 : ℕ) : ℕ∞) := by
    rw [periodDegree_eq_rank, hFZ, ← periodDegree_eq_rank]; exact hd
  have hZpol : Z.IsPolarizable := hApol.prod hYpol
  have hZdim : Z.dim = 3 := by rw [dim_prod, hAdim, hτY.dim_eq]
  have hτZ := hτA.prod hτY
  have hlow_rat := picardNumber_rat_ge_of_periodDegree_eq_nat hτZ hdZ
  have hlow_nat : 6 ≤ Z.picardNumber := by
    have h := hlow_rat.1.trans hlow_rat.2
    norm_num at h
    exact h
  have hup := (cor_1303 hZpol hτZ hdZ (by decide : Odd 3)).1
  have hρZ : 2 * Z.picardNumber = Z.dim * (Z.dim + 1) := by rw [hZdim]; omega
  have hnoCM_Z := no_cm_elliptic_of_odd_periodDegree hdZ (by decide : Odd 3)
  rcases structure_dichotomy_of_picardNumber_eq_half_dim_mul_succ hZpol (by omega) hρZ hnoCM_Z with
    ⟨E, hE, _, hiso⟩ | ⟨B, k, _, _, _, _, _, h2k, _⟩
  · exact not_areIsogenous_prod_pow_elliptic hAsim hAdim hE hiso
  · omega

/-- **Main cubic period-degree structure theorem** (intrinsic period-degree form): if `X` is a
polarizable complex torus of dimension `g ≥ 2` with `periodDegree X = 3`, then `X` is isogenous
to `E^g` for an elliptic curve `E` without complex multiplication, and
`2 * ρ(X) = g * (g + 1)` (equivalently `ρ(X) = g * (g + 1) / 2`). -/
theorem thm_main_of_periodDegree {X : ComplexTorus.{u}} (hX : X.IsPolarizable) (hg : 2 ≤ X.dim)
    (hd : periodDegree X = 3) :
    (∃ E : ComplexTorus.{u}, E.IsEllipticCurve ∧ ¬ E.HasComplexMultiplication ∧
      X.AreIsogenous (E.pow X.dim)) ∧
    2 * X.picardNumber = X.dim * (X.dim + 1) ∧ X.picardNumber = X.dim * (X.dim + 1) / 2 := by
  obtain ⟨τ, hτ⟩ := X.exists_hasPeriodMatrix
  have hd3 : periodDegree X = ((3 : ℕ) : ℕ∞) := hd
  have hlow_rat := picardNumber_rat_ge_of_periodDegree_eq_nat hτ hd3
  have hlow_q : ((X.dim * (X.dim + 1) : ℕ) : ℚ) ≤ ((2 * X.picardNumber : ℕ) : ℚ) := by
    have h := hlow_rat.1.trans hlow_rat.2
    push_cast; linarith
  have hlow : X.dim * (X.dim + 1) ≤ 2 * X.picardNumber := Nat.cast_le.mp hlow_q
  have hup := (cor_1303 hX hτ hd3 (by decide : Odd 3)).1
  have hρ : 2 * X.picardNumber = X.dim * (X.dim + 1) := by omega
  have hnoCM := no_cm_elliptic_of_odd_periodDegree hd3 (by decide : Odd 3)
  rcases structure_dichotomy_of_picardNumber_eq_half_dim_mul_succ hX hg hρ hnoCM with
    hE | ⟨A, k, hApol, hAsim, hAdim, _, hk, _, hiso⟩
  · exact ⟨hE, hρ, by omega⟩
  · have hdA : periodDegree A = 3 := by
      rw [← periodDegree_pow_pos A hk, ← AreIsogenous.periodDegree_eq hiso]; exact hd
    exact False.elim (not_exists_simple_surface_periodDegree_three hApol hAsim hAdim hdA)

/-- **Main cubic period-degree structure theorem**: if `X` is an abelian variety of dimension
`g ≥ 2` with normalized period matrix `τ` satisfying `periodMatrixDegree τ = 3`, then `X` is
isogenous to `E^g` for an elliptic curve `E` without complex multiplication, and
`2 * ρ(X) = g * (g + 1)` (equivalently `ρ(X) = g * (g + 1) / 2`). -/
theorem thm_main {X : ComplexTorus.{u}} {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsPolarizable) (hg : 2 ≤ g) (hτ : X.HasPeriodMatrix g τ)
    (hd : periodMatrixDegree τ = 3) :
    (∃ E : ComplexTorus.{u}, E.IsEllipticCurve ∧ ¬ E.HasComplexMultiplication ∧
      X.AreIsogenous (E.pow g)) ∧
    2 * X.picardNumber = g * (g + 1) ∧ X.picardNumber = g * (g + 1) / 2 := by
  have hdim : X.dim = g := hτ.dim_eq
  have hdX : periodDegree X = 3 := (HasPeriodMatrix.periodDegree_eq hτ).trans hd
  rw [← hdim] at hg ⊢
  exact thm_main_of_periodDegree hX hg hdX

/-! ### 6. Intended-domain non-vacuity witness for every dimension `g ≥ 2` -/

private lemma no_rat_cube_eq_two (q : ℚ) : q ^ 3 ≠ 2 := by
  intro hq
  have hmul : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
  have hcube_q : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    rw [hmul, mul_pow, hq]
  have hcube_z : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hcube_q
  have hcube_n : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    have h1 := congrArg Int.natAbs hcube_z
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  have h2num_cube : 2 ∣ q.num.natAbs ^ 3 := ⟨q.den ^ 3, hcube_n⟩
  have h2num : 2 ∣ q.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2num_cube
  obtain ⟨k, hk⟩ := h2num
  have hden_cube : q.den ^ 3 = 4 * k ^ 3 := by
    rw [hk] at hcube_n; linarith [show (2 * k) ^ 3 = 8 * k ^ 3 by ring]
  have h2den_cube : 2 ∣ q.den ^ 3 := ⟨2 * k ^ 3, by linarith⟩
  have h2den : 2 ∣ q.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2den_cube
  have h2gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h2den
  rw [q.reduced] at h2gcd
  exact absurd (Nat.le_of_dvd (by decide) h2gcd) (by decide)

private lemma irreducible_X_pow_three_sub_two :
    Irreducible (Polynomial.X ^ 3 - Polynomial.C (2 : ℚ)) := by
  let p : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.C 2
  change Irreducible p
  have hdeg : p.natDegree = 3 := by simp [p]
  have hp0 : p ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hno_root : ∀ q : ℚ, ¬ p.IsRoot q := fun q hr ↦ by
    have : q ^ 3 - 2 = 0 := by simpa [p, Polynomial.IsRoot] using hr
    exact no_rat_cube_eq_two q (sub_eq_zero.mp this)
  refine ⟨fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
    fun f g hfg ↦ ?_⟩
  have hf0 : f ≠ 0 := fun h0 ↦ hp0 (by rw [hfg, h0, zero_mul])
  have hg0 : g ≠ 0 := fun h0 ↦ hp0 (by rw [hfg, h0, mul_zero])
  have hadd : f.natDegree + g.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul hf0 hg0, ← hfg, hdeg]
  by_cases hf : f.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_natDegree hf0).trans (by simp [hf])))
  · by_cases hg : g.natDegree = 0
    · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
        ((Polynomial.degree_eq_natDegree hg0).trans (by simp [hg])))
    · have h1 : f.natDegree = 1 ∨ g.natDegree = 1 := by omega
      rcases h1 with hf1 | hg1
      · obtain ⟨q, hq⟩ := Polynomial.exists_root_of_degree_eq_one
          ((Polynomial.degree_eq_natDegree hf0).trans (by simp [hf1]))
        exact False.elim (hno_root q (by
          rw [Polynomial.IsRoot, hfg, Polynomial.eval_mul, hq.eq_zero, zero_mul]))
      · obtain ⟨q, hq⟩ := Polynomial.exists_root_of_degree_eq_one
          ((Polynomial.degree_eq_natDegree hg0).trans (by simp [hg1]))
        exact False.elim (hno_root q (by
          rw [Polynomial.IsRoot, hfg, Polynomial.eval_mul, hq.eq_zero, mul_zero]))

/-- **Intended-domain non-vacuity witness**: for every dimension `g ≥ 2`, the self-product
`E^g` of the elliptic curve with period `τ₃ = 2^(1/3) * (-1/2 + (√3/2) i)` is a polarizable
complex torus with normalized `g × g` diagonal period matrix `τ` satisfying
`periodMatrixDegree τ = 3`. -/
theorem thm_main_nonvacuous (g : ℕ) (hg : 2 ≤ g) :
    ∃ (X : ComplexTorus.{0}) (τ : Matrix (Fin g) (Fin g) ℂ),
      X.IsPolarizable ∧ X.HasPeriodMatrix g τ ∧ periodMatrixDegree τ = 3 := by
  let r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  let ω : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  let τ₃ : ℂ := (r : ℂ) * ω
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hτ₃_im : τ₃.im ≠ 0 := by
    have him : τ₃.im = r * (Real.sqrt 3 / 2) := by
      simp [τ₃, ω, Complex.mul_im]
    rw [him]
    exact mul_ne_zero hr_pos.ne' (div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num))
  have hr3 : r ^ 3 = 2 := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul zero_le_two]; norm_num
  have hω3 : ω ^ 3 = 1 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext
    · simp only [pow_succ, pow_zero, one_mul, ω, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re]
      nlinarith [hsq]
    · simp only [pow_succ, pow_zero, one_mul, ω, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_im]
      linear_combination -(Real.sqrt 3 / 8) * hsq
  have hτ₃_cube : τ₃ ^ 3 = 2 := by
    calc τ₃ ^ 3 = (r : ℂ) ^ 3 * ω ^ 3 := mul_pow _ _ 3
      _ = ((r ^ 3 : ℝ) : ℂ) * 1 := by rw [← Complex.ofReal_pow, hω3]
      _ = 2 := by rw [hr3]; norm_num
  let p : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.C 2
  have hmonic : p.Monic := Polynomial.monic_X_pow_sub_C 2 (by decide)
  have haeval : Polynomial.aeval τ₃ p = 0 := by simp [p, hτ₃_cube]
  have hint : IsIntegral ℚ τ₃ := ⟨p, hmonic, haeval⟩
  have hmin : minpoly ℚ τ₃ = p :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_pow_three_sub_two haeval hmonic).symm
  have hfd : FiniteDimensional ℚ ℚ⟮τ₃⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hfr : Module.finrank ℚ ℚ⟮τ₃⟯ = 3 := by
    rw [IntermediateField.adjoin.finrank hint, hmin]
    simp [p]
  let E : ComplexTorus.{0} := ofUpperHalfPlane τ₃ hτ₃_im
  let X : ComplexTorus.{0} := E.pow g
  let τ : Matrix (Fin g) (Fin g) ℂ := Matrix.diagonal fun _ : Fin g ↦ τ₃
  have hXpol : X.IsPolarizable := (isEllipticCurve_ofUpperHalfPlane τ₃ hτ₃_im).isPolarizable.pow g
  have hτX : X.HasPeriodMatrix g τ := (hasPeriodMatrix_ofUpperHalfPlane τ₃ hτ₃_im).pow_one g
  have hdE : periodDegree E = ((3 : ℕ) : ℕ∞) := by
    rw [periodDegree_eq_natCast_iff]
    refine ⟨by decide, ?_, ?_⟩
    · dsimp only [E]; rw [periodField_ofUpperHalfPlane]; exact hfd
    · dsimp only [E]; rw [periodField_ofUpperHalfPlane]; exact hfr
  have hdτ : periodMatrixDegree τ = 3 := by
    rw [← HasPeriodMatrix.periodDegree_eq hτX, periodDegree_pow_pos E (by omega : 1 ≤ g)]
    exact hdE
  exact ⟨X, τ, hXpol, hτX, hdτ⟩

end Papers.arxiv_2503_21642
