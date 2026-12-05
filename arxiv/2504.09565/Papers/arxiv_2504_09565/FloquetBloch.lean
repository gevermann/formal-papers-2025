module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09565.InterfaceConfig

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Floquet–Bloch Operators for Type-I and Type-II Interfaces

Bounded self-adjoint analytic 1D Floquet–Bloch Hamiltonian families $\widehat{H}_{\mathrm{I}}(k)$
and $\widehat{H}_{\mathrm{II}}(k)$, their first-order $k = 0$ derivatives
$\widehat{H}_{\mathrm{I}}^{(1)}$ and $\widehat{H}_{\mathrm{II}}^{(1)}$, and exact Floquet–Bloch
reductions from the 2D tight-binding Hamiltonian $\widehat{H}_{\mathrm{full}}$ in Borui Miao and
Yi Zhu, *Zero-energy Edge States of Tight-Binding Models for Generalized Honeycomb-Structured
Materials* (`arXiv:2504.09565v2`, `Manuscript_rev2.tex`,
Subsection 2.3).

## Main declarations

* `Papers.«arxiv-2504.09565».hamI0`, `Papers.«arxiv-2504.09565».hamIPlus`,
  `Papers.«arxiv-2504.09565».hamIMinus`, `Papers.«arxiv-2504.09565».hamI`,
  `Papers.«arxiv-2504.09565».hamIDeriv0`: Type-I Floquet–Bloch Hamiltonian family and its $k = 0$
  derivative (`hamI_apply`, `isSelfAdjoint_hamI`, `analyticOnNhd_hamI`, `hasDerivAt_hamI_zero`,
  `hamIDeriv0_apply`).
* `Papers.«arxiv-2504.09565».hamII0`, `Papers.«arxiv-2504.09565».hamIIPlus`,
  `Papers.«arxiv-2504.09565».hamIIMinus`, `Papers.«arxiv-2504.09565».hamII`,
  `Papers.«arxiv-2504.09565».hamIIDeriv0`: Type-II Floquet–Bloch Hamiltonian family and its
  $k = 0$ derivative (`hamII_apply`, `isSelfAdjoint_hamII`, `analyticOnNhd_hamII`,
  `hasDerivAt_hamII_zero`, `hamIIDeriv0_apply`).
* `Papers.«arxiv-2504.09565».typeIFullHamiltonian`,
  `Papers.«arxiv-2504.09565».typeIIFullHamiltonian`,
  `Papers.«arxiv-2504.09565».fullHamiltonianFormal`,
  `Papers.«arxiv-2504.09565».fullHamiltonian_typeI_floquet`,
  `Papers.«arxiv-2504.09565».fullHamiltonian_typeII_floquet`: 2D interface Hamiltonians and
  exact Floquet–Bloch reduction on Bloch-ansatz wavefunctions.

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, Subsection 2.3 (`L310–382`),
together with first-order derivative formulas (`L828–842`, `L1444–1459`),
`\label{eqn:OneHamiltonian}`, `\label{eqn:TwoHamiltonian}`.

## Formalization notes

None in Subsection 2.3.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. Type-I 1D Floquet–Bloch operator $\widehat{H}_{\mathrm{I}}(k)$ -/

/-- `k`-independent part $H_{\mathrm{I},0}$ of $\widehat{H}_{\mathrm{I}}(k)$. -/
def hamI0 (bPlus δPlus bMinus δMinus c : ℝ) : EdgeState →L[ℂ] EdgeState :=
  let B := interfaceBound bPlus δPlus bMinus δMinus c
  let hB := interfaceBound_nonneg bPlus δPlus bMinus δMinus c
  let hb : ∀ n : ℤ, ‖(-(bI bPlus bMinus n : ℝ) : ℂ)‖ ≤ B := fun n ↦ by
    simpa using abs_bI_le bPlus δPlus bMinus δMinus c n
  let hc : ∀ n : ℤ, ‖(-(cI bPlus δPlus bMinus δMinus c n : ℝ) : ℂ)‖ ≤ B := fun n ↦ by
    simpa [cI_def] using abs_aI_le bPlus δPlus bMinus δMinus c (n + 1)
  hopPair 0 3 (fun n ↦ -(bI bPlus bMinus n : ℂ)) hB hb (Equiv.refl _) +
  hopPair 0 4 (fun n ↦ -(bI bPlus bMinus n : ℂ)) hB hb (Equiv.refl _) +
  hopPair 1 3 (fun n ↦ -(bI bPlus bMinus n : ℂ)) hB hb (Equiv.refl _) +
  hopPair 1 5 (fun n ↦ -(bI bPlus bMinus n : ℂ)) hB hb (Equiv.refl _) +
  hopPair 2 4 (fun n ↦ -(bI bPlus bMinus n : ℂ)) hB hb (Equiv.refl _) +
  hopPair 2 5 (fun n ↦ -(bI bPlus bMinus n : ℂ)) hB hb (Equiv.refl _) +
  hopPair 2 3 (fun n ↦ -(cI bPlus δPlus bMinus δMinus c n : ℂ)) hB hc (shiftZ 1)

/-- $e^{ik}$-coefficient $H_{\mathrm{I},+}$ of $\widehat{H}_{\mathrm{I}}(k)$. -/
def hamIPlus (bPlus δPlus bMinus δMinus c : ℝ) : EdgeState →L[ℂ] EdgeState :=
  let B := interfaceBound bPlus δPlus bMinus δMinus c
  let hB := interfaceBound_nonneg bPlus δPlus bMinus δMinus c
  let hd : ∀ n : ℤ, ‖(-(dI bPlus δPlus bMinus δMinus n : ℝ) : ℂ)‖ ≤ B := fun n ↦ by
    simpa using abs_dI_le bPlus δPlus bMinus δMinus c n
  let hc : ∀ n : ℤ, ‖(-(cI bPlus δPlus bMinus δMinus c n : ℝ) : ℂ)‖ ≤ B := fun n ↦ by
    simpa [cI_def] using abs_aI_le bPlus δPlus bMinus δMinus c (n + 1)
  hopOp 1 4 (fun n ↦ -(dI bPlus δPlus bMinus δMinus n : ℂ)) hB hd (Equiv.refl _) +
    hopOp 5 0 (fun n ↦ -(cI bPlus δPlus bMinus δMinus c n : ℂ)) hB hc (shiftZ 1)

/-- $e^{-ik}$-coefficient $H_{\mathrm{I},-}$ of $\widehat{H}_{\mathrm{I}}(k)$. -/
def hamIMinus (bPlus δPlus bMinus δMinus c : ℝ) : EdgeState →L[ℂ] EdgeState :=
  (hamIPlus bPlus δPlus bMinus δMinus c)†

/-- The 1D Floquet–Bloch Hamiltonian $\widehat{H}_{\mathrm{I}}(k)$ for Type-I interface
(`eqn:OneHamiltonian`, extended analytically to all $k \in \mathbb{C}$). -/
def hamI (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) : EdgeState →L[ℂ] EdgeState :=
  hamI0 bPlus δPlus bMinus δMinus c +
    Complex.exp (Complex.I * k) • hamIPlus bPlus δPlus bMinus δMinus c +
    Complex.exp (-Complex.I * k) • hamIMinus bPlus δPlus bMinus δMinus c

/-- Unfolding lemma for `hamI`. -/
theorem hamI_def (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    hamI bPlus δPlus bMinus δMinus c k =
      hamI0 bPlus δPlus bMinus δMinus c +
        Complex.exp (Complex.I * k) • hamIPlus bPlus δPlus bMinus δMinus c +
        Complex.exp (-Complex.I * k) • hamIMinus bPlus δPlus bMinus δMinus c := by
  rw [hamI]

private lemma hamIMinus_eq (bPlus δPlus bMinus δMinus c : ℝ) :
    hamIMinus bPlus δPlus bMinus δMinus c =
      hopOp 4 1 (fun n ↦ -(dI bPlus δPlus bMinus δMinus n : ℂ))
        (interfaceBound_nonneg bPlus δPlus bMinus δMinus c)
        (fun n ↦ by simpa using abs_dI_le bPlus δPlus bMinus δMinus c n) (Equiv.refl _) +
      hopOp 0 5 (fun n ↦ -(cI bPlus δPlus bMinus δMinus c (n - 1) : ℂ))
        (interfaceBound_nonneg bPlus δPlus bMinus δMinus c)
        (fun n ↦ by simpa [cI_def] using abs_aI_le bPlus δPlus bMinus δMinus c (n - 1 + 1))
        (shiftZ (-1)) := by
  rw [hamIMinus, hamIPlus, map_add, adjoint_hopOp, adjoint_hopOp]
  simp only [Equiv.refl_symm, Equiv.refl_apply, Complex.star_def, map_neg,
    Complex.conj_ofReal, shiftZ_symm_apply]
  ext u m j
  simp [hopOp_apply, sub_eq_add_neg]

/-- Coordinatewise formulas `(L316–325)` (`\label{eqn:OneHamiltonian}`) for `hamI`. -/
theorem hamI_apply (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (u : EdgeState) (n : ℤ) :
    (hamI bPlus δPlus bMinus δMinus c k u n 0 =
      -(bI bPlus bMinus n : ℂ) * u n 3 - (bI bPlus bMinus n : ℂ) * u n 4 -
        (cI bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
          Complex.exp (-Complex.I * k) * u (n - 1) 5) ∧
    (hamI bPlus δPlus bMinus δMinus c k u n 1 =
      -(bI bPlus bMinus n : ℂ) * u n 3 -
        (dI bPlus δPlus bMinus δMinus n : ℂ) * Complex.exp (Complex.I * k) * u n 4 -
        (bI bPlus bMinus n : ℂ) * u n 5) ∧
    (hamI bPlus δPlus bMinus δMinus c k u n 2 =
      -(cI bPlus δPlus bMinus δMinus c n : ℂ) * u (n + 1) 3 -
        (bI bPlus bMinus n : ℂ) * u n 4 - (bI bPlus bMinus n : ℂ) * u n 5) ∧
    (hamI bPlus δPlus bMinus δMinus c k u n 3 =
      -(bI bPlus bMinus n : ℂ) * u n 0 - (bI bPlus bMinus n : ℂ) * u n 1 -
        (cI bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * u (n - 1) 2) ∧
    (hamI bPlus δPlus bMinus δMinus c k u n 4 =
      -(bI bPlus bMinus n : ℂ) * u n 0 -
        (dI bPlus δPlus bMinus δMinus n : ℂ) * Complex.exp (-Complex.I * k) * u n 1 -
        (bI bPlus bMinus n : ℂ) * u n 2) ∧
    (hamI bPlus δPlus bMinus δMinus c k u n 5 =
      -(cI bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (Complex.I * k) * u (n + 1) 0 -
        (bI bPlus bMinus n : ℂ) * u n 1 - (bI bPlus bMinus n : ℂ) * u n 2) := by
  rw [hamI_def, hamIMinus_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [hamI0, hamIPlus, add_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hopPair_apply,
      hopOp_apply, Equiv.refl_symm, Equiv.refl_apply, shiftZ_apply, shiftZ_symm_apply]
    simp only [Fin.reduceEq, ↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal,
      ← sub_eq_add_neg]
    ring

/-- Self-adjointness of `hamI` for real quasi-momentum $k \in \mathbb{R}$. -/
theorem isSelfAdjoint_hamI (bPlus δPlus bMinus δMinus c : ℝ) (k : ℝ) :
    IsSelfAdjoint (hamI bPlus δPlus bMinus δMinus c (k : ℂ)) := by
  rw [hamI_def, ContinuousLinearMap.isSelfAdjoint_iff', map_add, map_add,
    map_smulₛₗ, map_smulₛₗ]
  have h0 : (hamI0 bPlus δPlus bMinus δMinus c)† = hamI0 bPlus δPlus bMinus δMinus c := by
    rw [← ContinuousLinearMap.isSelfAdjoint_iff']
    unfold hamI0
    exact IsSelfAdjoint.add (IsSelfAdjoint.add (IsSelfAdjoint.add (IsSelfAdjoint.add
      (IsSelfAdjoint.add (IsSelfAdjoint.add
        (isSelfAdjoint_hopPair _ _ _ _ _ _) (isSelfAdjoint_hopPair _ _ _ _ _ _))
        (isSelfAdjoint_hopPair _ _ _ _ _ _)) (isSelfAdjoint_hopPair _ _ _ _ _ _))
        (isSelfAdjoint_hopPair _ _ _ _ _ _)) (isSelfAdjoint_hopPair _ _ _ _ _ _))
        (isSelfAdjoint_hopPair _ _ _ _ _ _)
  have hstar1 : (starRingEnd ℂ) (Complex.exp (Complex.I * (k : ℂ))) =
      Complex.exp (-Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_conj]
    simp
  have hstar2 : (starRingEnd ℂ) (Complex.exp (-Complex.I * (k : ℂ))) =
      Complex.exp (Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_conj]
    simp
  have hadj : (hamIMinus bPlus δPlus bMinus δMinus c)† =
      hamIPlus bPlus δPlus bMinus δMinus c :=
    ContinuousLinearMap.adjoint_adjoint _
  rw [h0, hstar1, hstar2, hadj, ← hamIMinus]
  abel

/-- Entire analyticity of `k ↦ hamI ... k` on `ℂ`. -/
theorem analyticOnNhd_hamI (bPlus δPlus bMinus δMinus c : ℝ) :
    AnalyticOnNhd ℂ (hamI bPlus δPlus bMinus δMinus c) Set.univ := by
  rw [analyticOnNhd_univ_iff_differentiable]
  have heq : hamI bPlus δPlus bMinus δMinus c = fun k ↦
      hamI0 bPlus δPlus bMinus δMinus c +
        Complex.exp (Complex.I * k) • hamIPlus bPlus δPlus bMinus δMinus c +
        Complex.exp (-Complex.I * k) • hamIMinus bPlus δPlus bMinus δMinus c :=
    funext (hamI_def bPlus δPlus bMinus δMinus c)
  rw [heq]
  fun_prop

/-- First-order derivative $\widehat{H}_{\mathrm{I}}^{(1)} = \partial_k \widehat{H}_{\mathrm{I}}(0)$
(`L828–842`). -/
def hamIDeriv0 (bPlus δPlus bMinus δMinus c : ℝ) : EdgeState →L[ℂ] EdgeState :=
  Complex.I • hamIPlus bPlus δPlus bMinus δMinus c -
    Complex.I • hamIMinus bPlus δPlus bMinus δMinus c

/-- Unfolding lemma for `hamIDeriv0`. -/
theorem hamIDeriv0_def (bPlus δPlus bMinus δMinus c : ℝ) :
    hamIDeriv0 bPlus δPlus bMinus δMinus c =
      Complex.I • hamIPlus bPlus δPlus bMinus δMinus c -
        Complex.I • hamIMinus bPlus δPlus bMinus δMinus c := by
  rw [hamIDeriv0]

/-- Derivative of the Type-I Floquet–Bloch Hamiltonian `hamI` at `k = 0` equals `hamIDeriv0`. -/
theorem hasDerivAt_hamI_zero (bPlus δPlus bMinus δMinus c : ℝ) :
    HasDerivAt (hamI bPlus δPlus bMinus δMinus c) (hamIDeriv0 bPlus δPlus bMinus δMinus c) 0 := by
  have heq : hamI bPlus δPlus bMinus δMinus c = fun k ↦
      hamI0 bPlus δPlus bMinus δMinus c +
        Complex.exp (Complex.I * k) • hamIPlus bPlus δPlus bMinus δMinus c +
        Complex.exp (-Complex.I * k) • hamIMinus bPlus δPlus bMinus δMinus c :=
    funext (hamI_def bPlus δPlus bMinus δMinus c)
  rw [heq]
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * z)) Complex.I 0 := by
    simpa using ((hasDerivAt_id 0).const_mul Complex.I).cexp
  have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-Complex.I * z)) (-Complex.I) 0 := by
    simpa using ((hasDerivAt_id 0).const_mul (-Complex.I)).cexp
  have hsum := ((hasDerivAt_const 0 (hamI0 bPlus δPlus bMinus δMinus c)).add
    (h1.smul_const (hamIPlus bPlus δPlus bMinus δMinus c))).add
    (h2.smul_const (hamIMinus bPlus δPlus bMinus δMinus c))
  refine hsum.congr_deriv ?_
  simp [hamIDeriv0_def, sub_eq_add_neg, neg_smul]

/-- Coordinate formulas `(L828–842)` for `hamIDeriv0`. -/
theorem hamIDeriv0_apply (bPlus δPlus bMinus δMinus c : ℝ) (u : EdgeState) (n : ℤ) :
    (hamIDeriv0 bPlus δPlus bMinus δMinus c u n 0 =
      Complex.I * (cI bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * u (n - 1) 5) ∧
    (hamIDeriv0 bPlus δPlus bMinus δMinus c u n 1 =
      -Complex.I * (dI bPlus δPlus bMinus δMinus n : ℂ) * u n 4) ∧
    (hamIDeriv0 bPlus δPlus bMinus δMinus c u n 2 = 0) ∧
    (hamIDeriv0 bPlus δPlus bMinus δMinus c u n 3 = 0) ∧
    (hamIDeriv0 bPlus δPlus bMinus δMinus c u n 4 =
      Complex.I * (dI bPlus δPlus bMinus δMinus n : ℂ) * u n 1) ∧
    (hamIDeriv0 bPlus δPlus bMinus δMinus c u n 5 =
      -Complex.I * (cI bPlus δPlus bMinus δMinus c n : ℂ) * u (n + 1) 0) := by
  rw [hamIDeriv0_def, hamIMinus_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [hamIPlus, sub_apply, add_apply, smul_apply, lp.coeFn_sub, lp.coeFn_add,
      lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, hopOp_apply, Equiv.refl_apply, shiftZ_apply]
    simp only [Fin.reduceEq, ↓reduceIte, ← sub_eq_add_neg]
    ring

/-! ### 2. Type-II 1D Floquet–Bloch operator $\widehat{H}_{\mathrm{II}}(k)$ -/

/-- `k`-independent part $H_{\mathrm{II},0}$ of $\widehat{H}_{\mathrm{II}}(k)$. -/
def hamII0 (bPlus δPlus bMinus δMinus c : ℝ) : EdgeState →L[ℂ] EdgeState :=
  let B := interfaceBound bPlus δPlus bMinus δMinus c
  let hB := interfaceBound_nonneg bPlus δPlus bMinus δMinus c
  let hb : ∀ n : ℤ, ‖(-(bII bPlus bMinus n : ℝ) : ℂ)‖ ≤ B := fun n ↦ by
    simpa [bII_def, bI_def] using abs_bI_le bPlus δPlus bMinus δMinus c n
  let hc : ∀ n : ℤ, ‖(-(cII bPlus δPlus bMinus δMinus c n : ℝ) : ℂ)‖ ≤ B := fun n ↦ by
    simpa [cII_def] using abs_aII_le bPlus δPlus bMinus δMinus c n
  hopPair 0 3 (fun n ↦ -(bII bPlus bMinus n : ℂ)) hB hb (Equiv.refl _) +
  hopPair 0 4 (fun n ↦ -(bII bPlus bMinus n : ℂ)) hB hb (Equiv.refl _) +
  hopPair 1 3 (fun n ↦ -(bII bPlus bMinus n : ℂ)) hB hb (Equiv.refl _) +
  hopPair 1 5 (fun n ↦ -(bII bPlus bMinus n : ℂ)) hB hb (Equiv.refl _) +
  hopPair 2 4 (fun n ↦ -(bII bPlus bMinus n : ℂ)) hB hb (Equiv.refl _) +
  hopPair 2 5 (fun n ↦ -(bII bPlus bMinus n : ℂ)) hB hb (Equiv.refl _) +
  hopPair 2 3 (fun n ↦ -(cII bPlus δPlus bMinus δMinus c n : ℂ)) hB hc (shiftZ 1)

/-- $e^{ik}$-coefficient $H_{\mathrm{II},+}$ of $\widehat{H}_{\mathrm{II}}(k)$. -/
def hamIIPlus (bPlus δPlus bMinus δMinus c : ℝ) : EdgeState →L[ℂ] EdgeState :=
  let B := interfaceBound bPlus δPlus bMinus δMinus c
  let hB := interfaceBound_nonneg bPlus δPlus bMinus δMinus c
  let hd : ∀ n : ℤ, ‖(-(dII bPlus δPlus bMinus δMinus c (n - 2) : ℝ) : ℂ)‖ ≤ B := fun n ↦ by
    simpa using abs_dII_le bPlus δPlus bMinus δMinus c (n - 2)
  let hc : ∀ n : ℤ, ‖(-(cII bPlus δPlus bMinus δMinus c (n - 1) : ℝ) : ℂ)‖ ≤ B := fun n ↦ by
    simpa [cII_def] using abs_aII_le bPlus δPlus bMinus δMinus c (n - 1)
  hopOp 1 4 (fun n ↦ -(dII bPlus δPlus bMinus δMinus c (n - 2) : ℂ)) hB hd (shiftZ (-2)) +
    hopOp 5 0 (fun n ↦ -(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ)) hB hc (shiftZ (-1))

/-- $e^{-ik}$-coefficient $H_{\mathrm{II},-}$ of $\widehat{H}_{\mathrm{II}}(k)$. -/
def hamIIMinus (bPlus δPlus bMinus δMinus c : ℝ) : EdgeState →L[ℂ] EdgeState :=
  (hamIIPlus bPlus δPlus bMinus δMinus c)†

/-- The 1D Floquet–Bloch Hamiltonian $\widehat{H}_{\mathrm{II}}(k)$ for Type-II interface
(`eqn:TwoHamiltonian`, extended analytically to all $k \in \mathbb{C}$). -/
def hamII (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) : EdgeState →L[ℂ] EdgeState :=
  hamII0 bPlus δPlus bMinus δMinus c +
    Complex.exp (Complex.I * k) • hamIIPlus bPlus δPlus bMinus δMinus c +
    Complex.exp (-Complex.I * k) • hamIIMinus bPlus δPlus bMinus δMinus c

/-- Unfolding lemma for `hamII`. -/
theorem hamII_def (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) :
    hamII bPlus δPlus bMinus δMinus c k =
      hamII0 bPlus δPlus bMinus δMinus c +
        Complex.exp (Complex.I * k) • hamIIPlus bPlus δPlus bMinus δMinus c +
        Complex.exp (-Complex.I * k) • hamIIMinus bPlus δPlus bMinus δMinus c := by
  rw [hamII]

private lemma hamIIMinus_eq (bPlus δPlus bMinus δMinus c : ℝ) :
    hamIIMinus bPlus δPlus bMinus δMinus c =
      hopOp 4 1 (fun n ↦ -(dII bPlus δPlus bMinus δMinus c n : ℂ))
        (interfaceBound_nonneg bPlus δPlus bMinus δMinus c)
        (fun n ↦ by simpa using abs_dII_le bPlus δPlus bMinus δMinus c n) (shiftZ 2) +
      hopOp 0 5 (fun n ↦ -(cII bPlus δPlus bMinus δMinus c n : ℂ))
        (interfaceBound_nonneg bPlus δPlus bMinus δMinus c)
        (fun n ↦ by simpa [cII_def] using abs_aII_le bPlus δPlus bMinus δMinus c n) (shiftZ 1) := by
  rw [hamIIMinus, hamIIPlus, map_add, adjoint_hopOp, adjoint_hopOp]
  simp only [Complex.star_def, map_neg, Complex.conj_ofReal, shiftZ_symm_apply]
  congr 1
  · ext u m j
    simp [hopOp_apply, sub_neg_eq_add]
  · ext u m j
    simp [hopOp_apply, sub_neg_eq_add]

/-- Coordinatewise formulas `(L349–358)` (`\label{eqn:TwoHamiltonian}`) for `hamII`. -/
theorem hamII_apply (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ) (w : EdgeState) (n : ℤ) :
    (hamII bPlus δPlus bMinus δMinus c k w n 0 =
      -(bII bPlus bMinus n : ℂ) * w n 3 - (bII bPlus bMinus n : ℂ) * w n 4 -
        (cII bPlus δPlus bMinus δMinus c n : ℂ) *
          Complex.exp (-Complex.I * k) * w (n + 1) 5) ∧
    (hamII bPlus δPlus bMinus δMinus c k w n 1 =
      -(bII bPlus bMinus n : ℂ) * w n 3 -
        (dII bPlus δPlus bMinus δMinus c (n - 2) : ℂ) *
          Complex.exp (Complex.I * k) * w (n - 2) 4 -
        (bII bPlus bMinus n : ℂ) * w n 5) ∧
    (hamII bPlus δPlus bMinus δMinus c k w n 2 =
      -(cII bPlus δPlus bMinus δMinus c n : ℂ) * w (n + 1) 3 -
        (bII bPlus bMinus n : ℂ) * w n 4 - (bII bPlus bMinus n : ℂ) * w n 5) ∧
    (hamII bPlus δPlus bMinus δMinus c k w n 3 =
      -(bII bPlus bMinus n : ℂ) * w n 0 - (bII bPlus bMinus n : ℂ) * w n 1 -
        (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * w (n - 1) 2) ∧
    (hamII bPlus δPlus bMinus δMinus c k w n 4 =
      -(bII bPlus bMinus n : ℂ) * w n 0 -
        (dII bPlus δPlus bMinus δMinus c n : ℂ) * Complex.exp (-Complex.I * k) * w (n + 2) 1 -
        (bII bPlus bMinus n : ℂ) * w n 2) ∧
    (hamII bPlus δPlus bMinus δMinus c k w n 5 =
      -(cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) *
          Complex.exp (Complex.I * k) * w (n - 1) 0 -
        (bII bPlus bMinus n : ℂ) * w n 1 - (bII bPlus bMinus n : ℂ) * w n 2) := by
  rw [hamII_def, hamIIMinus_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [hamII0, hamIIPlus, add_apply, smul_apply, lp.coeFn_add, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hopPair_apply,
      hopOp_apply, Equiv.refl_symm, Equiv.refl_apply, shiftZ_apply, shiftZ_symm_apply]
    simp only [Fin.reduceEq, ↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal,
      ← sub_eq_add_neg]
    ring

/-- Self-adjointness of `hamII` for real quasi-momentum $k \in \mathbb{R}$. -/
theorem isSelfAdjoint_hamII (bPlus δPlus bMinus δMinus c : ℝ) (k : ℝ) :
    IsSelfAdjoint (hamII bPlus δPlus bMinus δMinus c (k : ℂ)) := by
  rw [hamII_def, ContinuousLinearMap.isSelfAdjoint_iff', map_add, map_add,
    map_smulₛₗ, map_smulₛₗ]
  have h0 : (hamII0 bPlus δPlus bMinus δMinus c)† = hamII0 bPlus δPlus bMinus δMinus c := by
    rw [← ContinuousLinearMap.isSelfAdjoint_iff']
    unfold hamII0
    exact IsSelfAdjoint.add (IsSelfAdjoint.add (IsSelfAdjoint.add (IsSelfAdjoint.add
      (IsSelfAdjoint.add (IsSelfAdjoint.add
        (isSelfAdjoint_hopPair _ _ _ _ _ _) (isSelfAdjoint_hopPair _ _ _ _ _ _))
        (isSelfAdjoint_hopPair _ _ _ _ _ _)) (isSelfAdjoint_hopPair _ _ _ _ _ _))
        (isSelfAdjoint_hopPair _ _ _ _ _ _)) (isSelfAdjoint_hopPair _ _ _ _ _ _))
        (isSelfAdjoint_hopPair _ _ _ _ _ _)
  have hstar1 : (starRingEnd ℂ) (Complex.exp (Complex.I * (k : ℂ))) =
      Complex.exp (-Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_conj]
    simp
  have hstar2 : (starRingEnd ℂ) (Complex.exp (-Complex.I * (k : ℂ))) =
      Complex.exp (Complex.I * (k : ℂ)) := by
    rw [← Complex.exp_conj]
    simp
  have hadj : (hamIIMinus bPlus δPlus bMinus δMinus c)† =
      hamIIPlus bPlus δPlus bMinus δMinus c :=
    ContinuousLinearMap.adjoint_adjoint _
  rw [h0, hstar1, hstar2, hadj, ← hamIIMinus]
  abel

/-- Entire analyticity of `k ↦ hamII ... k` on `ℂ`. -/
theorem analyticOnNhd_hamII (bPlus δPlus bMinus δMinus c : ℝ) :
    AnalyticOnNhd ℂ (hamII bPlus δPlus bMinus δMinus c) Set.univ := by
  rw [analyticOnNhd_univ_iff_differentiable]
  have heq : hamII bPlus δPlus bMinus δMinus c = fun k ↦
      hamII0 bPlus δPlus bMinus δMinus c +
        Complex.exp (Complex.I * k) • hamIIPlus bPlus δPlus bMinus δMinus c +
        Complex.exp (-Complex.I * k) • hamIIMinus bPlus δPlus bMinus δMinus c :=
    funext (hamII_def bPlus δPlus bMinus δMinus c)
  rw [heq]
  fun_prop

/-- First-order derivative $\widehat{H}_{\mathrm{II}}^{(1)} =
\partial_k \widehat{H}_{\mathrm{II}}(0)$ (`L1444–1459`). -/
def hamIIDeriv0 (bPlus δPlus bMinus δMinus c : ℝ) : EdgeState →L[ℂ] EdgeState :=
  Complex.I • hamIIPlus bPlus δPlus bMinus δMinus c -
    Complex.I • hamIIMinus bPlus δPlus bMinus δMinus c

/-- Unfolding lemma for `hamIIDeriv0`. -/
theorem hamIIDeriv0_def (bPlus δPlus bMinus δMinus c : ℝ) :
    hamIIDeriv0 bPlus δPlus bMinus δMinus c =
      Complex.I • hamIIPlus bPlus δPlus bMinus δMinus c -
        Complex.I • hamIIMinus bPlus δPlus bMinus δMinus c := by
  rw [hamIIDeriv0]

/-- Derivative of the Type-II Floquet–Bloch Hamiltonian `hamII` at `k = 0` equals `hamIIDeriv0`. -/
theorem hasDerivAt_hamII_zero (bPlus δPlus bMinus δMinus c : ℝ) :
    HasDerivAt (hamII bPlus δPlus bMinus δMinus c)
      (hamIIDeriv0 bPlus δPlus bMinus δMinus c) 0 := by
  have heq : hamII bPlus δPlus bMinus δMinus c = fun k ↦
      hamII0 bPlus δPlus bMinus δMinus c +
        Complex.exp (Complex.I * k) • hamIIPlus bPlus δPlus bMinus δMinus c +
        Complex.exp (-Complex.I * k) • hamIIMinus bPlus δPlus bMinus δMinus c :=
    funext (hamII_def bPlus δPlus bMinus δMinus c)
  rw [heq]
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * z)) Complex.I 0 := by
    simpa using ((hasDerivAt_id 0).const_mul Complex.I).cexp
  have h2 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-Complex.I * z)) (-Complex.I) 0 := by
    simpa using ((hasDerivAt_id 0).const_mul (-Complex.I)).cexp
  have hsum := ((hasDerivAt_const 0 (hamII0 bPlus δPlus bMinus δMinus c)).add
    (h1.smul_const (hamIIPlus bPlus δPlus bMinus δMinus c))).add
    (h2.smul_const (hamIIMinus bPlus δPlus bMinus δMinus c))
  refine hsum.congr_deriv ?_
  simp [hamIIDeriv0_def, sub_eq_add_neg, neg_smul]

/-- Coordinate formulas `(L1444–1459)` for `hamIIDeriv0`. -/
theorem hamIIDeriv0_apply (bPlus δPlus bMinus δMinus c : ℝ) (w : EdgeState) (n : ℤ) :
    (hamIIDeriv0 bPlus δPlus bMinus δMinus c w n 0 =
      Complex.I * (cII bPlus δPlus bMinus δMinus c n : ℂ) * w (n + 1) 5) ∧
    (hamIIDeriv0 bPlus δPlus bMinus δMinus c w n 1 =
      -Complex.I * (dII bPlus δPlus bMinus δMinus c (n - 2) : ℂ) * w (n - 2) 4) ∧
    (hamIIDeriv0 bPlus δPlus bMinus δMinus c w n 2 = 0) ∧
    (hamIIDeriv0 bPlus δPlus bMinus δMinus c w n 3 = 0) ∧
    (hamIIDeriv0 bPlus δPlus bMinus δMinus c w n 4 =
      Complex.I * (dII bPlus δPlus bMinus δMinus c n : ℂ) * w (n + 2) 1) ∧
    (hamIIDeriv0 bPlus δPlus bMinus δMinus c w n 5 =
      -Complex.I * (cII bPlus δPlus bMinus δMinus c (n - 1) : ℂ) * w (n - 1) 0) := by
  rw [hamIIDeriv0_def, hamIIMinus_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [hamIIPlus, sub_apply, add_apply, smul_apply, lp.coeFn_sub, lp.coeFn_add,
      lp.coeFn_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, hopOp_apply, shiftZ_apply]
    simp only [Fin.reduceEq, ↓reduceIte, ← sub_eq_add_neg]
    ring

/-! ### 3. Full 2D interface Hamiltonians and exact Floquet–Bloch reduction -/

/-- Full 2D Type-I interface Hamiltonian $\widehat{H}_{\mathrm{I}}$ on `FullState` (`L279–310`). -/
def typeIFullHamiltonian (bPlus δPlus bMinus δMinus c : ℝ) : FullState →L[ℂ] FullState :=
  fullHamiltonian
    (typeIHoppingA bPlus δPlus bMinus δMinus c)
    (typeIHoppingB bPlus bMinus)
    (typeIHoppingC bPlus δPlus bMinus δMinus c)
    (typeIHoppingD bPlus δPlus bMinus δMinus)
    (interfaceBound_nonneg bPlus δPlus bMinus δMinus c)
    (fun p ↦ by rw [typeIHoppingA_def]; exact abs_aI_le bPlus δPlus bMinus δMinus c _)
    (fun p ↦ by rw [typeIHoppingB_def]; exact abs_bI_le bPlus δPlus bMinus δMinus c _)
    (fun p ↦ by rw [typeIHoppingC_def]; exact abs_cI_le bPlus δPlus bMinus δMinus c _)
    (fun p ↦ by rw [typeIHoppingD_def]; exact abs_dI_le bPlus δPlus bMinus δMinus c _)

/-- Self-adjointness of the full 2D Type-I interface Hamiltonian `typeIFullHamiltonian`. -/
theorem isSelfAdjoint_typeIFullHamiltonian (bPlus δPlus bMinus δMinus c : ℝ) :
    IsSelfAdjoint (typeIFullHamiltonian bPlus δPlus bMinus δMinus c) := by
  rw [typeIFullHamiltonian]
  exact isSelfAdjoint_fullHamiltonian _ _ _ _ _ _ _ _ _

/-- Full 2D Type-II interface Hamiltonian $\widehat{H}_{\mathrm{II}}$ on `FullState`
(`L279–310`). -/
def typeIIFullHamiltonian (bPlus δPlus bMinus δMinus c : ℝ) : FullState →L[ℂ] FullState :=
  fullHamiltonian
    (typeIIHoppingA bPlus δPlus bMinus δMinus c)
    (typeIIHoppingB bPlus bMinus)
    (typeIIHoppingC bPlus δPlus bMinus δMinus c)
    (typeIIHoppingD bPlus δPlus bMinus δMinus c)
    (interfaceBound_nonneg bPlus δPlus bMinus δMinus c)
    (fun p ↦ by rw [typeIIHoppingA_def]; exact abs_aII_le bPlus δPlus bMinus δMinus c _)
    (fun p ↦ by rw [typeIIHoppingB_def]; exact abs_bII_le bPlus δPlus bMinus δMinus c _)
    (fun p ↦ by rw [typeIIHoppingC_def]; exact abs_cII_le bPlus δPlus bMinus δMinus c _)
    (fun p ↦ by rw [typeIIHoppingD_def]; exact abs_dII_le bPlus δPlus bMinus δMinus c _)

/-- Self-adjointness of the full 2D Type-II interface Hamiltonian `typeIIFullHamiltonian`. -/
theorem isSelfAdjoint_typeIIFullHamiltonian (bPlus δPlus bMinus δMinus c : ℝ) :
    IsSelfAdjoint (typeIIFullHamiltonian bPlus δPlus bMinus δMinus c) := by
  rw [typeIIFullHamiltonian]
  exact isSelfAdjoint_fullHamiltonian _ _ _ _ _ _ _ _ _

/-- Formal pointwise application of `fullHamiltonian` to a Bloch-ansatz function
`ψ_{j,p} = e^{ik m(p)} u_{j, n(p)}`. -/
def fullHamiltonianFormal (a b c d : ℤ × ℤ → ℝ) (ψ : ℤ × ℤ → Fin 6 → ℂ) (p : ℤ × ℤ) : Fin 6 → ℂ
  | 0 => -(b p : ℂ) * ψ p 3 - (b p : ℂ) * ψ p 4 - (a p : ℂ) * ψ (p.1 - 1, p.2) 5
  | 1 => -(b p : ℂ) * ψ p 3 - (d (p.1 + 1, p.2 - 1) : ℂ) * ψ (p.1 + 1, p.2 - 1) 4 -
      (b p : ℂ) * ψ p 5
  | 2 => -(c p : ℂ) * ψ (p.1, p.2 + 1) 3 - (b p : ℂ) * ψ p 4 - (b p : ℂ) * ψ p 5
  | 3 => -(b p : ℂ) * ψ p 0 - (b p : ℂ) * ψ p 1 - (c (p.1, p.2 - 1) : ℂ) * ψ (p.1, p.2 - 1) 2
  | 4 => -(b p : ℂ) * ψ p 0 - (d p : ℂ) * ψ (p.1 - 1, p.2 + 1) 1 - (b p : ℂ) * ψ p 2
  | 5 => -(a (p.1 + 1, p.2) : ℂ) * ψ (p.1 + 1, p.2) 0 - (b p : ℂ) * ψ p 1 - (b p : ℂ) * ψ p 2

/-- For `ψ ∈ FullState`, `fullHamiltonianFormal` agrees with `fullHamiltonian`. -/
theorem fullHamiltonian_eq_formal (a b c d : ℤ × ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ p, |a p| ≤ C) (hb : ∀ p, |b p| ≤ C) (hc : ∀ p, |c p| ≤ C) (hd : ∀ p, |d p| ≤ C)
    (ψ : FullState) (p : ℤ × ℤ) (j : Fin 6) :
    fullHamiltonian a b c d hC ha hb hc hd ψ p j =
      fullHamiltonianFormal a b c d (fun q i ↦ ψ q i) p j := by
  have h := fullHamiltonian_apply a b c d hC ha hb hc hd ψ p
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

/-- **Floquet–Bloch reduction for Type-I interface (`L311–347`):** evaluating the 2D tight-binding
operator on the Bloch mode `ψ(p, j) = e^{i k m} u(n, j)` where `p = m v_{α,I} + n v_{β,I}` yields
`e^{i k m} (hamI k u n j)`. -/
theorem fullHamiltonian_typeI_floquet (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (u : EdgeState) (m n : ℤ) (j : Fin 6) :
    fullHamiltonianFormal (typeIHoppingA bPlus δPlus bMinus δMinus c) (typeIHoppingB bPlus bMinus)
      (typeIHoppingC bPlus δPlus bMinus δMinus c) (typeIHoppingD bPlus δPlus bMinus δMinus)
      (fun p i ↦ Complex.exp (Complex.I * k * (typeICoordEquiv.symm p).1) *
        u (typeICoordEquiv.symm p).2 i) (typeICoordEquiv (m, n)) j =
      Complex.exp (Complex.I * k * m) * hamI bPlus δPlus bMinus δMinus c k u n j := by
  have h := hamI_apply bPlus δPlus bMinus δMinus c k u n
  have hexp1 : Complex.exp (Complex.I * k * ((m : ℂ) - 1)) =
      Complex.exp (Complex.I * k * m) * Complex.exp (-Complex.I * k) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp2 : Complex.exp (Complex.I * k * ((m : ℂ) + 1)) =
      Complex.exp (Complex.I * k * m) * Complex.exp (Complex.I * k) := by
    rw [← Complex.exp_add]; congr 1; ring
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h.1]; simp only [fullHamiltonianFormal, typeIHoppingA_def, typeIHoppingB_def,
      typeICoordEquiv_apply, typeICoordEquiv_symm_apply]
    simp only [show m + (n - m) = n by ring, show m - 1 + (n - m) = n - 1 by ring,
      cI_def, show n - 1 + 1 = n by ring, Int.cast_sub, Int.cast_one, hexp1]
    ring
  · rw [h.2.1]; simp only [fullHamiltonianFormal, typeIHoppingB_def, typeIHoppingD_def,
      typeICoordEquiv_apply, typeICoordEquiv_symm_apply]
    simp only [show m + (n - m) = n by ring, show m + 1 + (n - m - 1) = n by ring,
      Int.cast_add, Int.cast_one, hexp2]
    ring
  · rw [h.2.2.1]; simp only [fullHamiltonianFormal, typeIHoppingB_def, typeIHoppingC_def,
      typeICoordEquiv_apply, typeICoordEquiv_symm_apply]
    simp only [show m + (n - m) = n by ring, show m + (n - m + 1) = n + 1 by ring]
    ring
  · rw [h.2.2.2.1]; simp only [fullHamiltonianFormal, typeIHoppingB_def, typeIHoppingC_def,
      typeICoordEquiv_apply, typeICoordEquiv_symm_apply]
    simp only [show m + (n - m) = n by ring, show m + (n - m - 1) = n - 1 by ring]
    ring
  · rw [h.2.2.2.2.1]; simp only [fullHamiltonianFormal, typeIHoppingB_def, typeIHoppingD_def,
      typeICoordEquiv_apply, typeICoordEquiv_symm_apply]
    simp only [show m + (n - m) = n by ring, show m - 1 + (n - m + 1) = n by ring,
      Int.cast_sub, Int.cast_one, hexp1]
    ring
  · rw [h.2.2.2.2.2]; simp only [fullHamiltonianFormal, typeIHoppingA_def, typeIHoppingB_def,
      typeICoordEquiv_apply, typeICoordEquiv_symm_apply]
    simp only [show m + (n - m) = n by ring, show m + 1 + (n - m) = n + 1 by ring,
      cI_def, Int.cast_add, Int.cast_one, hexp2]
    ring

/-- **Floquet–Bloch reduction for Type-II interface (`L348–381`):** evaluating the 2D tight-binding
operator on the Bloch mode `ψ(p, j) = e^{i k m} w(n, j)` where `p = m v_{α,II} + n v_{β,II}`
yields `e^{i k m} (hamII k w n j)`. -/
theorem fullHamiltonian_typeII_floquet (bPlus δPlus bMinus δMinus c : ℝ) (k : ℂ)
    (w : EdgeState) (m n : ℤ) (j : Fin 6) :
    fullHamiltonianFormal (typeIIHoppingA bPlus δPlus bMinus δMinus c) (typeIIHoppingB bPlus bMinus)
      (typeIIHoppingC bPlus δPlus bMinus δMinus c) (typeIIHoppingD bPlus δPlus bMinus δMinus c)
      (fun p i ↦ Complex.exp (Complex.I * k * (typeIICoordEquiv.symm p).1) *
        w (typeIICoordEquiv.symm p).2 i) (typeIICoordEquiv (m, n)) j =
      Complex.exp (Complex.I * k * m) * hamII bPlus δPlus bMinus δMinus c k w n j := by
  have h := hamII_apply bPlus δPlus bMinus δMinus c k w n
  have hexp1 : Complex.exp (Complex.I * k * ((m : ℂ) - 1)) =
      Complex.exp (Complex.I * k * m) * Complex.exp (-Complex.I * k) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp2 : Complex.exp (Complex.I * k * ((m : ℂ) + 1)) =
      Complex.exp (Complex.I * k * m) * Complex.exp (Complex.I * k) := by
    rw [← Complex.exp_add]; congr 1; ring
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h.1]; simp only [fullHamiltonianFormal, typeIIHoppingA_def, typeIIHoppingB_def,
      typeIICoordEquiv_apply, typeIICoordEquiv_symm_apply]
    simp only [show m + n - m = n by ring, show m + n - (m - 1) = n + 1 by ring,
      cII_def, Int.cast_sub, Int.cast_one, hexp1]
    ring
  · rw [h.2.1]; simp only [fullHamiltonianFormal, typeIIHoppingB_def, typeIIHoppingD_def,
      typeIICoordEquiv_apply, typeIICoordEquiv_symm_apply]
    simp only [show m + n - m = n by ring, show m + n - 1 - (m + 1) = n - 2 by ring,
      Int.cast_add, Int.cast_one, hexp2]
    ring
  · rw [h.2.2.1]; simp only [fullHamiltonianFormal, typeIIHoppingB_def, typeIIHoppingC_def,
      typeIICoordEquiv_apply, typeIICoordEquiv_symm_apply]
    simp only [show m + n - m = n by ring, show m + n + 1 - m = n + 1 by ring]
    ring
  · rw [h.2.2.2.1]; simp only [fullHamiltonianFormal, typeIIHoppingB_def, typeIIHoppingC_def,
      typeIICoordEquiv_apply, typeIICoordEquiv_symm_apply]
    simp only [show m + n - m = n by ring, show m + n - 1 - m = n - 1 by ring]
    ring
  · rw [h.2.2.2.2.1]; simp only [fullHamiltonianFormal, typeIIHoppingB_def, typeIIHoppingD_def,
      typeIICoordEquiv_apply, typeIICoordEquiv_symm_apply]
    simp only [show m + n - m = n by ring, show m + n + 1 - (m - 1) = n + 2 by ring,
      Int.cast_sub, Int.cast_one, hexp1]
    ring
  · rw [h.2.2.2.2.2]; simp only [fullHamiltonianFormal, typeIIHoppingA_def, typeIIHoppingB_def,
      typeIICoordEquiv_apply, typeIICoordEquiv_symm_apply]
    simp only [show m + n - m = n by ring, show m + n - (m + 1) = n - 1 by ring,
      cII_def, Int.cast_add, Int.cast_one, hexp2]
    ring

end Papers.arxiv_2504_09565

end
