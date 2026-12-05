module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Downing, Jesper Lykke Jacobsen,
   Rongvoram Nivesvivat, Sylvain Ribault, Hubert Saleur, "Reflecting boundary conditions in
   critical loop models", arXiv:2512.10400 (v3), https://arxiv.org/abs/2512.10400. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_10400/README.md.
-/

public import PaperLib.Algebra.Virasoro.ConformalBlock
public import Papers.arxiv_2512_10400.BulkStructure
public import Papers.arxiv_2512_10400.DiscOnePoint
public import Papers.arxiv_2512_10400.ModularBootstrap

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bulk Two-Point Functions on the Disc and Crossing Symmetry

This module formalizes the bulk two-point functions on the disc, bulk-to-diagonal, mixed, and
diagonal OPE coefficients, boundary-channel spectra, leg-conservation rules, boundary identity
structure constant, Virasoro conformal block decompositions, and numerical-bootstrap conjectures
from Sections 2.2 (`\eqref{2pt-bulk}`, `\eqref{rprn}`, `\eqref{eq:CPr1s1r2s2}`,
`\eqref{eq:diag to non-diag OPE}`), 2.3 (`\eqref{2pt-bdy}`, `\eqref{s12}`, `\eqref{d11}`), 3.1
(`\eqref{bulkOPE}`, `\eqref{cref}`), 3.5 (`\eqref{b2b}`), 4 (`Claims 1–4`), and 6 of *Reflecting
boundary conditions in critical loop models* (`diag_bdy.tex`,
`arXiv:2512.10400v3`), under standard Lean axioms.

## Main declarations

* Bulk-channel structure constants: `bulkThreePointRef`, `bulkToDiagOPE`, `nonDiagDiagOPE`,
  `diagBulkOPE`, exact equivalences `bulkToDiagOPE_eq_ratio` and `diagBulkOPE_eq_ratio`,
  parity/symmetry identities (`bulkToDiagOPE_neg_momentum`, `nonDiagDiagOPE_neg_momentum`,
  `diagBulkOPE_neg_fst`, `diagBulkOPE_neg_snd`, `diagBulkOPE_neg_third`), and concrete
  non-vacuity `bulk_diagOPE_three_four_nonvacuous`.
* Boundary-channel spectrum & leg rules: `discTwoPointBdySpectrum`, `bulkToBdySpectrum`,
  `bulkLegs`, `bdyLegs`, `mem_discTwoPointBdySpectrum_iff_not_excluded`,
  `discTwoPointBdySpectrum_eq_inter_bulkToBdySpectrum`, `bdyLegs_ge_bulkLegs_and_even_diff`,
  `mem_discTwoPointBdySpectrum_one_one_iff`, `discTwoPoint_two_vertex_even_legs`, and
  `bdyIdentityStructConst_eq_discOnePoint_ratio`.
* Virasoro 4-point conformal blocks: `bdyChannelBlockSeries`, `bulkChannelBlockSeries`,
  `regConformalBlockCoeff`, `bdyDegBlock`, `bulkChannelBlock`, `discTwoPointBulk`,
  `discTwoPointDiagBulk`.
* Open numerical-bootstrap conjectures & unconditional structural consequences:
  `IsGeneralCrossingSol`, `IsBulkFixedCrossingSol`, `IsDiagBulkFixedCrossingSol`,
  `claim1Conjecture`, `claim2Conjecture`, `claim2_implies_claim1`, `claim3Conjecture`,
  `claim4Conjecture`, `claim4_error_eq_zero`, `claim4_elim_propagates`,
  `claim4_top_row_elimination`, and `discTwoPoint_two_vertex_three_one_legs`.

## Source correspondence

* Section 2.1 (`diag_bdy.tex`, lines 381–395): `\eqref{eq:diag rescale}`, `\eqref{odd}`, and
  `\eqref{eq:non-diag to diag}`.
* Section 2.2 (`sec:2pnt function`, `diag_bdy.tex`, lines 409–481): `\eqref{2pt-bulk}`,
  `\eqref{rprn}`, `s`-channel bulk blocks (line 440), `\eqref{eq:CPr1s1r2s2}`, and
  `\eqref{eq:diag to non-diag OPE}`.
* Section 2.3 (`sec:bndry fields`, `diag_bdy.tex`, lines 483–568): boundary field leg rule
  (`r - 1` arcs, line 509), `\eqref{2pt-bdy}`, `t`-channel boundary blocks (line 553),
  `\eqref{s12}`, and `\eqref{d11}`.
* Section 3.1 (`sec:scbc`, `diag_bdy.tex`, lines 722–746): `\eqref{bulkOPE}`, ratio formula
  `C^P = λ_P \tilde{C} / B_P` (line 735), `\eqref{cref}`, and diagonal specialization
  `(0, 2Pβ)` (line 744).
* Section 3.5 (`sec:bou`, `diag_bdy.tex`, lines 1039–1110): `\eqref{b2b}` and bulk-to-boundary
  leg addition (`2r₁ + 2r'`, lines 1067–1109).
* Section 4 (`sec:num checks`, `diag_bdy.tex`, lines 1111–1474): cross-ratio
  `z = |(z₁ - z₂) / (z₁ - \bar z₂)|² ∈ (0, 1)` with `s`/`t` blocks (lines 1121–1147),
  Claims 1–4, `claim2_implies_claim1` (line 1207), tables `\eqref{Cstu_wx}` and
  `\eqref{tablin}`, Claim-4 ratio error (lines 1375–1378), and top-row elimination
  (lines 1469–1473).
* Section 6 (`sec:con`, `diag_bdy.tex`, lines 1953–1970): combinatorial two-vertex disc
  leg-parity rule (`\langle V_{(3/2, 0)} V_{(1/2, 0)} \rangle`).

## Formalization notes

* `Complex.doubleGamma`-dependent OPE constants (`bulkThreePointRef`, `bulkToDiagOPE`,
  `nonDiagDiagOPE`, `diagBulkOPE`), bulk expansions (`discTwoPointBulk`, `discTwoPointDiagBulk`),
  and crossing predicates take `β : ℝ` (matching
  `PaperLib.Analysis.SpecialFunctions.DoubleGamma.Extension`), while Virasoro conformal blocks
  and `bdyIdentityStructConst` hold over `ℂ`.
* Section 4 Claims 1–4 are explicitly stated in the source as numerical-bootstrap conjectures and
  are formalized here as named `Prop` predicates together with their structural consequences.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_10400

open Filter
open scoped Real Topology

/-! ### 1. Bulk-channel OPE coefficients (`\eqref{cref}`, `\eqref{eq:CPr1s1r2s2}`,
`\eqref{eq:diag to non-diag OPE}`) -/

section BulkOPE

/-- Reference three-point structure constant `\tilde{C}_{(r₁,s₁)(r₂,s₂)(r₃,s₃)}`
(`\eqref{cref}`). -/
def bulkThreePointRef (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (r₃ : ℝ) (s₃ : ℂ) : ℂ :=
  ∏ ε₁ : Bool, ∏ ε₂ : Bool, ∏ ε₃ : Bool,
    (Complex.doubleGamma β
      (((β : ℂ) + (β : ℂ)⁻¹) / 2 +
        (β : ℂ) / 2 *
          (|(if ε₁ then (1 : ℝ) else -1) * r₁ + (if ε₂ then (1 : ℝ) else -1) * r₂ +
            (if ε₃ then (1 : ℝ) else -1) * r₃| : ℝ) +
        (β : ℂ)⁻¹ / 2 *
          ((if ε₁ then (1 : ℂ) else -1) * s₁ + (if ε₂ then (1 : ℂ) else -1) * s₂ +
            (if ε₃ then (1 : ℂ) else -1) * s₃)))⁻¹

/-- Defining equation for `bulkThreePointRef`. -/
theorem bulkThreePointRef_def :
    bulkThreePointRef = fun (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (r₃ : ℝ) (s₃ : ℂ) ↦
      ∏ ε₁ : Bool, ∏ ε₂ : Bool, ∏ ε₃ : Bool,
        (Complex.doubleGamma β
          (((β : ℂ) + (β : ℂ)⁻¹) / 2 +
            (β : ℂ) / 2 *
              (|(if ε₁ then (1 : ℝ) else -1) * r₁ + (if ε₂ then (1 : ℝ) else -1) * r₂ +
                (if ε₃ then (1 : ℝ) else -1) * r₃| : ℝ) +
            (β : ℂ)⁻¹ / 2 *
              ((if ε₁ then (1 : ℂ) else -1) * s₁ + (if ε₂ then (1 : ℂ) else -1) * s₂ +
                (if ε₃ then (1 : ℂ) else -1) * s₃)))⁻¹ := by rfl

/-- Evaluation formula for `bulkThreePointRef`. -/
@[simp]
theorem bulkThreePointRef_apply (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (r₃ : ℝ)
    (s₃ : ℂ) :
    bulkThreePointRef β r₁ s₁ r₂ s₂ r₃ s₃ =
      ∏ ε₁ : Bool, ∏ ε₂ : Bool, ∏ ε₃ : Bool,
        (Complex.doubleGamma β
          (((β : ℂ) + (β : ℂ)⁻¹) / 2 +
            (β : ℂ) / 2 *
              (|(if ε₁ then (1 : ℝ) else -1) * r₁ + (if ε₂ then (1 : ℝ) else -1) * r₂ +
                (if ε₃ then (1 : ℝ) else -1) * r₃| : ℝ) +
            (β : ℂ)⁻¹ / 2 *
              ((if ε₁ then (1 : ℂ) else -1) * s₁ + (if ε₂ then (1 : ℂ) else -1) * s₂ +
                (if ε₃ then (1 : ℂ) else -1) * s₃)))⁻¹ := by rfl

/-- Bulk-to-diagonal OPE coefficient `C^P_{(r₁,s₁)(r₂,s₂)}` (`\eqref{eq:CPr1s1r2s2}`,
`diag_bdy.tex:444–445`). -/
def bulkToDiagOPE (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (P : ℂ) : ℂ :=
  ((128 * P / ((β : ℂ)⁻¹ - (β : ℂ))) *
      (Complex.doubleGamma β (β : ℂ) ^ 2 * Complex.doubleGamma β (2 * P) /
        Complex.doubleGamma β (2 * (β : ℂ))) *
      (Complex.doubleGamma β ((β : ℂ)⁻¹) ^ 2 * Complex.doubleGamma β (-2 * P) /
        Complex.doubleGamma β (2 * (β : ℂ)⁻¹))) /
    ∏ ε₁ : Bool, ∏ ε₂ : Bool, ∏ ε₃ : Bool,
      Complex.doubleGamma β
        (((β : ℂ) + (β : ℂ)⁻¹) / 2 +
          (β : ℂ) / 2 *
            (|(if ε₁ then (1 : ℝ) else -1) * r₁ + (if ε₂ then (1 : ℝ) else -1) * r₂| : ℝ) +
          (β : ℂ)⁻¹ / 2 * ((if ε₁ then (1 : ℂ) else -1) * s₁ + (if ε₂ then (1 : ℂ) else -1) * s₂) +
          (if ε₃ then (1 : ℂ) else -1) * P)

/-- Defining equation for `bulkToDiagOPE`. -/
theorem bulkToDiagOPE_def :
    bulkToDiagOPE = fun (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (P : ℂ) ↦
      ((128 * P / ((β : ℂ)⁻¹ - (β : ℂ))) *
          (Complex.doubleGamma β (β : ℂ) ^ 2 * Complex.doubleGamma β (2 * P) /
            Complex.doubleGamma β (2 * (β : ℂ))) *
          (Complex.doubleGamma β ((β : ℂ)⁻¹) ^ 2 * Complex.doubleGamma β (-2 * P) /
            Complex.doubleGamma β (2 * (β : ℂ)⁻¹))) /
        ∏ ε₁ : Bool, ∏ ε₂ : Bool, ∏ ε₃ : Bool,
          Complex.doubleGamma β
            (((β : ℂ) + (β : ℂ)⁻¹) / 2 +
              (β : ℂ) / 2 *
                (|(if ε₁ then (1 : ℝ) else -1) * r₁ + (if ε₂ then (1 : ℝ) else -1) * r₂| : ℝ) +
              (β : ℂ)⁻¹ / 2 *
                ((if ε₁ then (1 : ℂ) else -1) * s₁ + (if ε₂ then (1 : ℂ) else -1) * s₂) +
              (if ε₃ then (1 : ℂ) else -1) * P) := by rfl

/-- Evaluation formula for `bulkToDiagOPE`. -/
@[simp]
theorem bulkToDiagOPE_apply (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (P : ℂ) :
    bulkToDiagOPE β r₁ s₁ r₂ s₂ P =
      ((128 * P / ((β : ℂ)⁻¹ - (β : ℂ))) *
          (Complex.doubleGamma β (β : ℂ) ^ 2 * Complex.doubleGamma β (2 * P) /
            Complex.doubleGamma β (2 * (β : ℂ))) *
          (Complex.doubleGamma β ((β : ℂ)⁻¹) ^ 2 * Complex.doubleGamma β (-2 * P) /
            Complex.doubleGamma β (2 * (β : ℂ)⁻¹))) /
        ∏ ε₁ : Bool, ∏ ε₂ : Bool, ∏ ε₃ : Bool,
          Complex.doubleGamma β
            (((β : ℂ) + (β : ℂ)⁻¹) / 2 +
              (β : ℂ) / 2 *
                (|(if ε₁ then (1 : ℝ) else -1) * r₁ + (if ε₂ then (1 : ℝ) else -1) * r₂| : ℝ) +
              (β : ℂ)⁻¹ / 2 *
                ((if ε₁ then (1 : ℂ) else -1) * s₁ + (if ε₂ then (1 : ℂ) else -1) * s₂) +
              (if ε₃ then (1 : ℂ) else -1) * P) := by rfl

/-- Mixed bulk-to-diagonal OPE coefficient `C^P_{(r₁,s₁) P₂}`
(`\eqref{eq:diag to non-diag OPE}`, `diag_bdy.tex:449`). -/
def nonDiagDiagOPE (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (P₂ P : ℂ) : ℂ :=
  fieldRenorm β P₂ * bulkToDiagOPE β r₁ s₁ 0 (2 * (β : ℂ) * P₂) P

/-- Defining equation for `nonDiagDiagOPE`. -/
theorem nonDiagDiagOPE_def :
    nonDiagDiagOPE = fun (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (P₂ P : ℂ) ↦
      fieldRenorm β P₂ * bulkToDiagOPE β r₁ s₁ 0 (2 * (β : ℂ) * P₂) P := by rfl

/-- Evaluation formula for `nonDiagDiagOPE`. -/
@[simp]
theorem nonDiagDiagOPE_apply (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (P₂ P : ℂ) :
    nonDiagDiagOPE β r₁ s₁ P₂ P =
      fieldRenorm β P₂ * bulkToDiagOPE β r₁ s₁ 0 (2 * (β : ℂ) * P₂) P := by rfl

/-- Diagonal-bulk OPE coefficient `C^P_{P₁,P₂}` (`\eqref{eq:diag to non-diag OPE}`,
`diag_bdy.tex:449`). -/
def diagBulkOPE (β : ℝ) (P₁ P₂ P : ℂ) : ℂ :=
  fieldRenorm β P₁ * fieldRenorm β P₂ *
    bulkToDiagOPE β 0 (2 * (β : ℂ) * P₁) 0 (2 * (β : ℂ) * P₂) P

/-- Defining equation for `diagBulkOPE`. -/
theorem diagBulkOPE_def :
    diagBulkOPE = fun (β : ℝ) (P₁ P₂ P : ℂ) ↦
      fieldRenorm β P₁ * fieldRenorm β P₂ *
        bulkToDiagOPE β 0 (2 * (β : ℂ) * P₁) 0 (2 * (β : ℂ) * P₂) P := by rfl

/-- Evaluation formula for `diagBulkOPE`. -/
@[simp]
theorem diagBulkOPE_apply (β : ℝ) (P₁ P₂ P : ℂ) :
    diagBulkOPE β P₁ P₂ P =
      fieldRenorm β P₁ * fieldRenorm β P₂ *
        bulkToDiagOPE β 0 (2 * (β : ℂ) * P₁) 0 (2 * (β : ℂ) * P₂) P := by rfl

/-- Symmetry of `bulkThreePointRef` in the first two field arguments. -/
theorem bulkThreePointRef_swap12 (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (r₃ : ℝ)
    (s₃ : ℂ) :
    bulkThreePointRef β r₁ s₁ r₂ s₂ r₃ s₃ = bulkThreePointRef β r₂ s₂ r₁ s₁ r₃ s₃ := by
  simp only [bulkThreePointRef_apply, Fintype.prod_bool]
  simp only [add_comm ((if _ then (1 : ℝ) else -1) * r₁) ((if _ then (1 : ℝ) else -1) * r₂),
    add_comm ((if _ then (1 : ℂ) else -1) * s₁) ((if _ then (1 : ℂ) else -1) * s₂)]
  ring

/-- Symmetry of `bulkThreePointRef` in the last two field arguments. -/
theorem bulkThreePointRef_swap23 (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (r₃ : ℝ)
    (s₃ : ℂ) :
    bulkThreePointRef β r₁ s₁ r₂ s₂ r₃ s₃ = bulkThreePointRef β r₁ s₁ r₃ s₃ r₂ s₂ := by
  simp only [bulkThreePointRef_apply, Fintype.prod_bool]
  simp only [add_assoc,
    add_comm ((if _ then (1 : ℝ) else -1) * r₂) ((if _ then (1 : ℝ) else -1) * r₃),
    add_comm ((if _ then (1 : ℂ) else -1) * s₂) ((if _ then (1 : ℂ) else -1) * s₃)]
  ring

/-- Cyclic invariance of `bulkThreePointRef` moving the first argument to the third slot. -/
theorem bulkThreePointRef_cycle (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (r₃ : ℝ)
    (s₃ : ℂ) :
    bulkThreePointRef β r₁ s₁ r₂ s₂ r₃ s₃ = bulkThreePointRef β r₂ s₂ r₃ s₃ r₁ s₁ :=
  (bulkThreePointRef_swap12 β r₁ s₁ r₂ s₂ r₃ s₃).trans
    (bulkThreePointRef_swap23 β r₂ s₂ r₁ s₁ r₃ s₃)

/-- `bulkThreePointRef` is invariant when negating all three `s` parameters. -/
theorem bulkThreePointRef_neg_s (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (r₃ : ℝ)
    (s₃ : ℂ) :
    bulkThreePointRef β r₁ (-s₁) r₂ (-s₂) r₃ (-s₃) =
      bulkThreePointRef β r₁ s₁ r₂ s₂ r₃ s₃ := by
  simp only [bulkThreePointRef_apply, Fintype.prod_bool, ite_true, ite_false,
    Bool.false_eq_true, one_mul, neg_one_mul, mul_neg, neg_neg]
  simp_rw [show ∀ a b c : ℝ, |-a + -b + -c| = |a + b + c| by
      intro a b c; rw [← abs_neg]; ring_nf,
    show ∀ a b c : ℝ, |-a + -b + c| = |a + b + -c| by
      intro a b c; rw [← abs_neg]; ring_nf,
    show ∀ a b c : ℝ, |-a + b + -c| = |a + -b + c| by
      intro a b c; rw [← abs_neg]; ring_nf,
    show ∀ a b c : ℝ, |a + -b + -c| = |-a + b + c| by
      intro a b c; rw [← abs_neg]; ring_nf]
  ring

/-- `bulkThreePointRef` for a diagonal third field `(0, 2βP)` equals the inverse denominator
of `bulkToDiagOPE` when `β ≠ 0`. -/
theorem bulkThreePointRef_diag_third {β : ℝ} (hβ : β ≠ 0) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ)
    (P : ℂ) :
    bulkThreePointRef β r₁ s₁ r₂ s₂ 0 (2 * (β : ℂ) * P) =
      (∏ ε₁ : Bool, ∏ ε₂ : Bool, ∏ ε₃ : Bool,
        Complex.doubleGamma β
          (((β : ℂ) + (β : ℂ)⁻¹) / 2 +
            (β : ℂ) / 2 *
              (|(if ε₁ then (1 : ℝ) else -1) * r₁ + (if ε₂ then (1 : ℝ) else -1) * r₂| : ℝ) +
            (β : ℂ)⁻¹ / 2 *
              ((if ε₁ then (1 : ℂ) else -1) * s₁ + (if ε₂ then (1 : ℂ) else -1) * s₂) +
            (if ε₃ then (1 : ℂ) else -1) * P))⁻¹ := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  rw [bulkThreePointRef_apply]
  simp_rw [Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun ε₁ _ ↦ Finset.prod_congr rfl fun ε₂ _ ↦
    Finset.prod_congr rfl fun ε₃ _ ↦ congrArg (Complex.doubleGamma β) ?_
  rw [mul_zero, add_zero]
  field_simp [hβc]
  ring

/-- Derivation of the explicit formula `\eqref{eq:CPr1s1r2s2}` from Section 3.1
(`diag_bdy.tex:735`): `C^P_{(r₁,s₁)(r₂,s₂)} = λ_P \tilde{C}_{(r₁,s₁)(r₂,s₂)(0,2βP)} / B_P`. -/
theorem bulkToDiagOPE_eq_ratio {β : ℝ} (hβ : β ≠ 0) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) {P : ℂ}
    (hs1 : Complex.sin (2 * ↑π * (β : ℂ) * P) ≠ 0)
    (hs2 : Complex.sin (2 * ↑π * (β : ℂ)⁻¹ * P) ≠ 0)
    (hb1 : Complex.sin (↑π * (β : ℂ) ^ 2) ≠ 0)
    (hb2 : Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹) ≠ 0) :
    fieldRenorm β P * bulkThreePointRef β r₁ s₁ r₂ s₂ 0 (2 * (β : ℂ) * P) / sphereTwoPoint β P =
      bulkToDiagOPE β r₁ s₁ r₂ s₂ P := by
  have hratio : fieldRenorm β P / sphereTwoPoint β P =
      (128 * P / ((β : ℂ)⁻¹ - (β : ℂ))) *
        (Complex.doubleGamma β (β : ℂ) ^ 2 * Complex.doubleGamma β (2 * P) /
          Complex.doubleGamma β (2 * (β : ℂ))) *
        (Complex.doubleGamma β ((β : ℂ)⁻¹) ^ 2 * Complex.doubleGamma β (-2 * P) /
          Complex.doubleGamma β (2 * (β : ℂ)⁻¹)) := by
    rw [fieldRenorm_apply, sphereTwoPoint_apply, div_neg, div_div_eq_mul_div, ← neg_div,
      div_eq_iff (mul_ne_zero hs1 hs2),
      show 128 * P / ((β : ℂ)⁻¹ - (β : ℂ)) = -(128 * P / ((β : ℂ) - (β : ℂ)⁻¹)) by
        rw [← div_neg]; congr 1; ring,
      show Complex.sin (2 * ↑π * P * (β : ℂ)) = Complex.sin (2 * ↑π * (β : ℂ) * P) by
        congr 1; ring,
      show Complex.sin (2 * ↑π * P * (β : ℂ)⁻¹) = Complex.sin (2 * ↑π * (β : ℂ)⁻¹ * P) by
        congr 1; ring]
    simp only [div_eq_mul_inv, mul_inv]
    calc
      _ = -(128 * P * ((β : ℂ) - (β : ℂ)⁻¹)⁻¹) *
          ((Complex.sin (↑π * (β : ℂ) ^ 2))⁻¹ * Complex.sin (↑π * (β : ℂ) ^ 2)) *
          ((Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹))⁻¹ * Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹)) *
          (Complex.doubleGamma β (β : ℂ) ^ 2 * Complex.doubleGamma β (2 * P) *
            (Complex.doubleGamma β (2 * (β : ℂ)))⁻¹ *
            (Complex.doubleGamma β ((β : ℂ)⁻¹) ^ 2 * Complex.doubleGamma β (-2 * P) *
              (Complex.doubleGamma β (2 * (β : ℂ)⁻¹))⁻¹) *
            (Complex.sin (2 * ↑π * (β : ℂ) * P) * Complex.sin (2 * ↑π * (β : ℂ)⁻¹ * P))) := by
          ring
      _ = _ := by rw [inv_mul_cancel₀ hb1, inv_mul_cancel₀ hb2]; ring
  rw [mul_div_right_comm, hratio, bulkThreePointRef_diag_third hβ, ← div_eq_mul_inv,
    bulkToDiagOPE_apply]

/-- `bulkToDiagOPE` is odd in the channel momentum `P`, matching `V_P = -V_{-P}` (`\eqref{odd}`). -/
theorem bulkToDiagOPE_neg_momentum (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (P : ℂ) :
    bulkToDiagOPE β r₁ s₁ r₂ s₂ (-P) = -bulkToDiagOPE β r₁ s₁ r₂ s₂ P := by
  simp only [bulkToDiagOPE_apply, mul_neg]
  have hden :
      (∏ ε₁ : Bool, ∏ ε₂ : Bool, ∏ ε₃ : Bool,
        Complex.doubleGamma β
          (((β : ℂ) + (β : ℂ)⁻¹) / 2 +
            (β : ℂ) / 2 *
              (|(if ε₁ then (1 : ℝ) else -1) * r₁ + (if ε₂ then (1 : ℝ) else -1) * r₂| : ℝ) +
            (β : ℂ)⁻¹ / 2 *
              ((if ε₁ then (1 : ℂ) else -1) * s₁ + (if ε₂ then (1 : ℂ) else -1) * s₂) +
            -((if ε₃ then (1 : ℂ) else -1) * P))) =
      ∏ ε₁ : Bool, ∏ ε₂ : Bool, ∏ ε₃ : Bool,
        Complex.doubleGamma β
          (((β : ℂ) + (β : ℂ)⁻¹) / 2 +
            (β : ℂ) / 2 *
              (|(if ε₁ then (1 : ℝ) else -1) * r₁ + (if ε₂ then (1 : ℝ) else -1) * r₂| : ℝ) +
            (β : ℂ)⁻¹ / 2 *
              ((if ε₁ then (1 : ℂ) else -1) * s₁ + (if ε₂ then (1 : ℂ) else -1) * s₂) +
            (if ε₃ then (1 : ℂ) else -1) * P) := by
    simp only [Fintype.prod_bool, ite_true, ite_false, Bool.false_eq_true, one_mul, neg_one_mul,
      neg_neg]
    simp_rw [← sub_eq_add_neg]
    ring
  rw [hden]
  simp only [neg_mul, neg_neg]
  ring

/-- `nonDiagDiagOPE` is odd in the channel momentum `P`, matching `\eqref{odd}`. -/
theorem nonDiagDiagOPE_neg_momentum (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (P₂ P : ℂ) :
    nonDiagDiagOPE β r₁ s₁ P₂ (-P) = -nonDiagDiagOPE β r₁ s₁ P₂ P := by
  simp only [nonDiagDiagOPE_apply, bulkToDiagOPE_neg_momentum, mul_neg]

/-- The product `C^P_{(r₁,s₁)(r₂,s₂)} * ⟨V_P⟩_σ` appearing in `\eqref{2pt-bulk}` is even in `P`. -/
theorem bulkToDiagOPE_mul_discOnePoint_even (β : ℝ) (σ r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ)
    (P : ℂ) :
    bulkToDiagOPE β r₁ s₁ r₂ s₂ (-P) * discOnePoint σ (-P) =
      bulkToDiagOPE β r₁ s₁ r₂ s₂ P * discOnePoint σ P := by
  rw [bulkToDiagOPE_neg_momentum, discOnePoint_odd, neg_mul_neg]

/-- Symmetry of `bulkToDiagOPE` under exchanging `(r₁, s₁)` and `(r₂, s₂)`. -/
theorem bulkToDiagOPE_swap (β : ℝ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (P : ℂ) :
    bulkToDiagOPE β r₁ s₁ r₂ s₂ P = bulkToDiagOPE β r₂ s₂ r₁ s₁ P := by
  simp only [bulkToDiagOPE_apply, Fintype.prod_bool, ite_true, ite_false, Bool.false_eq_true,
    one_mul, neg_one_mul]
  simp_rw [show -r₁ + r₂ = r₂ + -r₁ by ring, show r₁ + -r₂ = -r₂ + r₁ by ring,
    show -r₁ + -r₂ = -r₂ + -r₁ by ring, add_comm r₁ r₂,
    show -s₁ + s₂ = s₂ + -s₁ by ring, show s₁ + -s₂ = -s₂ + s₁ by ring,
    show -s₁ + -s₂ = -s₂ + -s₁ by ring, add_comm s₁ s₂]
  ring

private lemma bulkToDiagOPE_neg_fst_zero (β : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ P : ℂ) :
    bulkToDiagOPE β 0 (-s₁) r₂ s₂ P = bulkToDiagOPE β 0 s₁ r₂ s₂ P := by
  simp only [bulkToDiagOPE_apply, mul_zero, zero_add, Fintype.prod_bool, ite_true, ite_false,
    Bool.false_eq_true, one_mul, neg_one_mul, mul_neg, neg_neg]
  simp_rw [← sub_eq_add_neg, show -s₁ + s₂ = s₂ - s₁ by ring]
  ring

/-- Symmetry of `diagBulkOPE` under exchanging `P₁` and `P₂`. -/
theorem diagBulkOPE_comm (β : ℝ) (P₁ P₂ P : ℂ) :
    diagBulkOPE β P₁ P₂ P = diagBulkOPE β P₂ P₁ P := by
  simp only [diagBulkOPE_apply, bulkToDiagOPE_swap]
  ring

/-- Definitional relation between `diagBulkOPE β P₁ P₂ P` and
`bulkToDiagOPE β 0 (2βP₁) 0 (2βP₂) P` (`\eqref{eq:diag to non-diag OPE}`). -/
theorem diagBulkOPE_eq_mul_bulkToDiagOPE (β : ℝ) (P₁ P₂ P : ℂ) :
    diagBulkOPE β P₁ P₂ P =
      fieldRenorm β P₁ * fieldRenorm β P₂ *
        bulkToDiagOPE β 0 (2 * (β : ℂ) * P₁) 0 (2 * (β : ℂ) * P₂) P := by rfl

/-- Relation between `diagBulkOPE` and the reference 3-point / 2-point ratio
(`\eqref{eq:non-diag to diag}`, `\eqref{eq:diag to non-diag OPE}`, `diag_bdy.tex:735`). -/
theorem diagBulkOPE_eq_ratio {β : ℝ} (hβ : β ≠ 0) (P₁ P₂ : ℂ) {P : ℂ}
    (hs1 : Complex.sin (2 * ↑π * (β : ℂ) * P) ≠ 0)
    (hs2 : Complex.sin (2 * ↑π * (β : ℂ)⁻¹ * P) ≠ 0)
    (hb1 : Complex.sin (↑π * (β : ℂ) ^ 2) ≠ 0)
    (hb2 : Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹) ≠ 0) :
    fieldRenorm β P₁ * fieldRenorm β P₂ * fieldRenorm β P *
        bulkThreePointRef β 0 (2 * (β : ℂ) * P₁) 0 (2 * (β : ℂ) * P₂) 0 (2 * (β : ℂ) * P) /
        sphereTwoPoint β P =
      diagBulkOPE β P₁ P₂ P := by
  rw [mul_assoc (fieldRenorm β P₁ * fieldRenorm β P₂), mul_div_assoc,
    bulkToDiagOPE_eq_ratio hβ 0 (2 * (β : ℂ) * P₁) 0 (2 * (β : ℂ) * P₂) hs1 hs2 hb1 hb2,
    diagBulkOPE_apply]

/-- `diagBulkOPE` is odd in the first momentum `P₁` (`\eqref{odd}`). -/
theorem diagBulkOPE_neg_fst (β : ℝ) (P₁ P₂ P : ℂ) :
    diagBulkOPE β (-P₁) P₂ P = -diagBulkOPE β P₁ P₂ P := by
  simp only [diagBulkOPE_apply, fieldRenorm_neg, mul_neg,
    bulkToDiagOPE_neg_fst_zero β (2 * (β : ℂ) * P₁) 0 (2 * (β : ℂ) * P₂) P]
  ring

/-- `diagBulkOPE` is odd in the second momentum `P₂` (`\eqref{odd}`). -/
theorem diagBulkOPE_neg_snd (β : ℝ) (P₁ P₂ P : ℂ) :
    diagBulkOPE β P₁ (-P₂) P = -diagBulkOPE β P₁ P₂ P := by
  rw [diagBulkOPE_comm, diagBulkOPE_neg_fst, diagBulkOPE_comm]

/-- `diagBulkOPE` is odd in the channel momentum `P` (`\eqref{odd}`). -/
theorem diagBulkOPE_neg_third (β : ℝ) (P₁ P₂ P : ℂ) :
    diagBulkOPE β P₁ P₂ (-P) = -diagBulkOPE β P₁ P₂ P := by
  simp only [diagBulkOPE_apply, bulkToDiagOPE_neg_momentum, mul_neg]

private lemma ofReal_pos_ne_neg_lattice {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    ∀ m n : ℕ, (r : ℂ) ≠ -(m : ℂ) * (b : ℂ) - (n : ℂ) * ((b⁻¹ : ℝ) : ℂ) := by
  intro m n heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hm : 0 ≤ (m : ℝ) * b := mul_nonneg (Nat.cast_nonneg m) hb.le
  have hn : 0 ≤ (n : ℝ) * b⁻¹ := mul_nonneg (Nat.cast_nonneg n) (inv_pos.mpr hb).le
  linarith

private lemma complex_sin_ofReal_pos_lt_pi {r : ℝ} (hr0 : 0 < r) (hrpi : r < π) :
    Complex.sin (r : ℂ) ≠ 0 := by
  intro h0
  rw [← Complex.ofReal_sin, Complex.ofReal_eq_zero] at h0
  exact (Real.sin_pos_of_pos_of_lt_pi hr0 hrpi).ne' h0

/-- Concrete intended-domain non-vacuity witness at `β = 3 / 4`, `P = 1 / 10` showing all
nonvanishing hypotheses for `bulkToDiagOPE_eq_ratio` and `diagBulkOPE_eq_ratio` (alongside the
`doubleGamma` factors in `bulkToDiagOPE`, `fieldRenorm`, and `sphereTwoPoint`) are jointly
inhabited. -/
theorem bulk_diagOPE_three_four_nonvacuous :
    let β : ℝ := 3 / 4
    let P : ℂ := 1 / 10
    β ≠ 0 ∧ Complex.sin (2 * ↑π * (β : ℂ) * P) ≠ 0 ∧
      Complex.sin (2 * ↑π * (β : ℂ)⁻¹ * P) ≠ 0 ∧ Complex.sin (↑π * (β : ℂ) ^ 2) ≠ 0 ∧
      Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹) ≠ 0 ∧
      Complex.doubleGamma (3 / 4) (3 / 4) ≠ 0 ∧ Complex.doubleGamma (3 / 4) (4 / 3) ≠ 0 ∧
      Complex.doubleGamma (3 / 4) (3 / 2) ≠ 0 ∧ Complex.doubleGamma (3 / 4) (8 / 3) ≠ 0 ∧
      Complex.doubleGamma β (2 * P) ≠ 0 ∧ Complex.doubleGamma β (-2 * P) ≠ 0 ∧
      (∏ ε₁ : Bool, ∏ ε₂ : Bool, ∏ ε₃ : Bool,
        Complex.doubleGamma β
          (((β : ℂ) + (β : ℂ)⁻¹) / 2 +
            (β : ℂ) / 2 *
              (|(if ε₁ then (1 : ℝ) else -1) * 1 + (if ε₂ then (1 : ℝ) else -1) * 1| : ℝ) +
            (β : ℂ)⁻¹ / 2 * 0 + (if ε₃ then (1 : ℂ) else -1) * P)) ≠ 0 ∧
      sphereTwoPoint β P ≠ 0 ∧ fieldRenorm β P ≠ 0 := by
  intro β P
  have hβ0 : (0 : ℝ) < β := by norm_num [β]
  have hb1 : Complex.sin (↑π * (β : ℂ) ^ 2) ≠ 0 := by
    rw [show (↑π * (β : ℂ) ^ 2 : ℂ) = ((9 * π / 16 : ℝ) : ℂ) by
      simp only [β]; push_cast; ring]
    exact complex_sin_ofReal_pos_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hb2 : Complex.sin (↑π * ((β : ℂ) ^ 2)⁻¹) ≠ 0 := by
    rw [show (↑π * ((β : ℂ) ^ 2)⁻¹ : ℂ) = (-((2 * π / 9 : ℝ) : ℂ) + (1 : ℤ) * (2 * ↑π)) by
        simp only [β]; push_cast; ring,
      Complex.sin_add_int_mul_two_pi, Complex.sin_neg, neg_ne_zero]
    exact complex_sin_ofReal_pos_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs1_P : Complex.sin (2 * ↑π * (β : ℂ) * P) ≠ 0 := by
    rw [show (2 * ↑π * (β : ℂ) * P : ℂ) = ((3 * π / 20 : ℝ) : ℂ) by
      simp only [β, P]; push_cast; ring]
    exact complex_sin_ofReal_pos_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs2_P : Complex.sin (2 * ↑π * (β : ℂ)⁻¹ * P) ≠ 0 := by
    rw [show (2 * ↑π * (β : ℂ)⁻¹ * P : ℂ) = ((4 * π / 15 : ℝ) : ℂ) by
      simp only [β, P]; push_cast; ring]
    exact complex_sin_ofReal_pos_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hdg_pos : ∀ x : ℝ, 0 < x → Complex.doubleGamma β (x : ℂ) ≠ 0 :=
    fun x hx ↦ Complex.doubleGamma_ne_zero hβ0 (ofReal_pos_ne_neg_lattice hβ0 hx)
  have hgb : Complex.doubleGamma β (β : ℂ) ≠ 0 := hdg_pos β hβ0
  have hgbi : Complex.doubleGamma β ((β : ℂ)⁻¹) ≠ 0 := by
    rw [← Complex.ofReal_inv]; exact hdg_pos _ (inv_pos.mpr hβ0)
  have hg2b : Complex.doubleGamma β (2 * (β : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul]; exact hdg_pos _ (by linarith)
  have hg2bi : Complex.doubleGamma β (2 * (β : ℂ)⁻¹) ≠ 0 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul]
    exact hdg_pos _ (by positivity)
  have hdg2P : Complex.doubleGamma β (2 * P) ≠ 0 := by
    rw [show (2 * P : ℂ) = ((1 / 5 : ℝ) : ℂ) by simp only [P]; norm_num]
    exact hdg_pos _ (by norm_num)
  have hdgN2P : Complex.doubleGamma β (-2 * P) ≠ 0 := by
    rw [show (-2 * P : ℂ) = ((-1 / 5 : ℝ) : ℂ) by simp only [P]; norm_num]
    refine Complex.doubleGamma_ne_zero hβ0 fun m n heq ↦ ?_
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero, β] at hre
    have hnat : 45 * m + 80 * n = 12 := by
      exact_mod_cast (by linarith : 45 * (m : ℝ) + 80 * (n : ℝ) = 12)
    omega
  have hden_P : (∏ ε₁ : Bool, ∏ ε₂ : Bool, ∏ ε₃ : Bool,
      Complex.doubleGamma β
        (((β : ℂ) + (β : ℂ)⁻¹) / 2 +
          (β : ℂ) / 2 *
            (|(if ε₁ then (1 : ℝ) else -1) * 1 + (if ε₂ then (1 : ℝ) else -1) * 1| : ℝ) +
          (β : ℂ)⁻¹ / 2 * 0 + (if ε₃ then (1 : ℂ) else -1) * P)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun ε₁ _ ↦
      Finset.prod_ne_zero_iff.mpr fun ε₂ _ ↦ Finset.prod_ne_zero_iff.mpr fun ε₃ _ ↦ ?_
    let y : ℝ := (β + β⁻¹) / 2 +
      β / 2 * |(if ε₁ then (1 : ℝ) else -1) * 1 + (if ε₂ then (1 : ℝ) else -1) * 1| +
      (if ε₃ then (1 : ℝ) else -1) * (1 / 10)
    have hypos : 0 < y := by cases ε₁ <;> cases ε₂ <;> cases ε₃ <;> norm_num [y, β]
    have harg :
        (((β : ℂ) + (β : ℂ)⁻¹) / 2 +
          (β : ℂ) / 2 *
            (|(if ε₁ then (1 : ℝ) else -1) * 1 + (if ε₂ then (1 : ℝ) else -1) * 1| : ℝ) +
          (β : ℂ)⁻¹ / 2 * 0 + (if ε₃ then (1 : ℂ) else -1) * P) = (y : ℂ) := by
      simp only [y, P, mul_zero, add_zero]
      cases ε₁ <;> cases ε₂ <;> cases ε₃ <;>
        simp only [β, ite_true, ite_false, Bool.false_eq_true] <;> push_cast <;> ring
    exact harg ▸ hdg_pos y hypos
  have hsphere : sphereTwoPoint β P ≠ 0 := by
    rw [sphereTwoPoint_apply]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hs1_P hs2_P) (mul_ne_zero hb1 hb2))
  have hfr : fieldRenorm β P ≠ 0 := by
    rw [fieldRenorm_apply]
    exact mul_ne_zero (by simp only [β, P]; norm_num) (mul_ne_zero
      (div_ne_zero (mul_ne_zero (mul_ne_zero (by simpa only [mul_right_comm] using hs1_P) hdg2P)
        (pow_ne_zero 2 hgb)) (mul_ne_zero hb1 hg2b))
      (div_ne_zero (mul_ne_zero (mul_ne_zero (by simpa only [mul_right_comm] using hs2_P) hdgN2P)
        (pow_ne_zero 2 hgbi)) (mul_ne_zero hb2 hg2bi)))
  exact ⟨hβ0.ne', hs1_P, hs2_P, hb1, hb2,
    by rw [show (3 / 4 : ℂ) = (β : ℂ) by simp only [β]; norm_num]; exact hgb,
    by rw [show (4 / 3 : ℂ) = (β : ℂ)⁻¹ by simp only [β]; norm_num]; exact hgbi,
    by rw [show (3 / 2 : ℂ) = 2 * (β : ℂ) by simp only [β]; norm_num]; exact hg2b,
    by rw [show (8 / 3 : ℂ) = 2 * (β : ℂ)⁻¹ by simp only [β]; norm_num]; exact hg2bi,
    hdg2P, hdgN2P, hden_P, hsphere, hfr⟩

end BulkOPE

/-! ### 2. Boundary-channel spectrum, leg rules, and `D_{\langle 1,1\rangle}` -/

section BoundaryChannel

/-- Restricted boundary-channel spectrum `\mathcal{S}_S^{r_1,r_2}` (`\eqref{s12}`). -/
def discTwoPointBdySpectrum (S : ℕ) (r₁ r₂ : ℚ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p ∈ degBdySpectrum S ∧ ∃ k : ℕ, (p.1 : ℚ) = 2 * max r₁ r₂ + 1 + 2 * k}

/-- Defining equation for `discTwoPointBdySpectrum`. -/
theorem discTwoPointBdySpectrum_def :
    discTwoPointBdySpectrum = fun (S : ℕ) (r₁ r₂ : ℚ) ↦
      {p : ℕ × ℕ | p ∈ degBdySpectrum S ∧ ∃ k : ℕ, (p.1 : ℚ) = 2 * max r₁ r₂ + 1 + 2 * k} := by
  rfl

/-- Membership characterization for `discTwoPointBdySpectrum`. -/
@[simp]
theorem mem_discTwoPointBdySpectrum_iff (S : ℕ) (r₁ r₂ : ℚ) (p : ℕ × ℕ) :
    p ∈ discTwoPointBdySpectrum S r₁ r₂ ↔
      p ∈ degBdySpectrum S ∧ ∃ k : ℕ, (p.1 : ℚ) = 2 * max r₁ r₂ + 1 + 2 * k := by
  rfl

/-- Bulk-to-boundary OPE spectrum for `V_{(r_1, s_1)}` at discrete boundary `S` (`\eqref{b2b}`). -/
def bulkToBdySpectrum (S : ℕ) (r₁ : ℚ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p ∈ degBdySpectrum S ∧ ∃ k : ℕ, (p.1 : ℚ) = 2 * r₁ + 1 + 2 * k}

/-- Defining equation for `bulkToBdySpectrum`. -/
theorem bulkToBdySpectrum_def :
    bulkToBdySpectrum = fun (S : ℕ) (r₁ : ℚ) ↦
      {p : ℕ × ℕ | p ∈ degBdySpectrum S ∧ ∃ k : ℕ, (p.1 : ℚ) = 2 * r₁ + 1 + 2 * k} := by
  rfl

/-- Membership characterization for `bulkToBdySpectrum`. -/
@[simp]
theorem mem_bulkToBdySpectrum_iff (S : ℕ) (r₁ : ℚ) (p : ℕ × ℕ) :
    p ∈ bulkToBdySpectrum S r₁ ↔
      p ∈ degBdySpectrum S ∧ ∃ k : ℕ, (p.1 : ℚ) = 2 * r₁ + 1 + 2 * k := by
  rfl

/-- Number of legs `2r` carried by a bulk field `V_{(r,s)}` (Section 1, `diag_bdy.tex:228`;
Section 2.2, `diag_bdy.tex:430`). -/
def bulkLegs (r : ℚ) : ℚ := 2 * r

/-- Defining equation for `bulkLegs`. -/
theorem bulkLegs_def : bulkLegs = fun r : ℚ ↦ 2 * r := by rfl

/-- Evaluation formula for `bulkLegs`. -/
@[simp]
theorem bulkLegs_apply (r : ℚ) : bulkLegs r = 2 * r := by rfl

/-- Number of legs `r - 1` carried by a degenerate boundary field `\psi^d_{\langle r,s\rangle}`
(Section 2.3, `diag_bdy.tex:509`). -/
def bdyLegs (r : ℕ) : ℕ := r - 1

/-- Defining equation for `bdyLegs`. -/
theorem bdyLegs_def : bdyLegs = fun r : ℕ ↦ r - 1 := by rfl

/-- Evaluation formula for `bdyLegs`. -/
@[simp]
theorem bdyLegs_apply (r : ℕ) : bdyLegs r = r - 1 := by rfl

/-- Inclusion `\mathcal{S}_S^{r_1, r_2} \subset \mathcal{S}_S`. -/
theorem discTwoPointBdySpectrum_subset_degBdySpectrum (S : ℕ) (r₁ r₂ : ℚ) :
    discTwoPointBdySpectrum S r₁ r₂ ⊆ degBdySpectrum S := fun _ hp ↦ hp.1

/-- For half-integers `r₁ = n₁ / 2` and `r₂ = n₂ / 2`, `r₁ + r₂ ∈ ℕ` (`\eqref{rprn}`) holds if
and only if `n₁ ≡ n₂ (mod 2)` (`2 r₁ ≡ 2 r₂ mod 2`, `diag_bdy.tex:430–433, 1205`). -/
theorem half_int_add_nat_iff_modEq (n₁ n₂ : ℕ) :
    (∃ m : ℕ, (n₁ : ℚ) / 2 + (n₂ : ℚ) / 2 = m) ↔ n₁ % 2 = n₂ % 2 := by
  constructor
  · rintro ⟨m, hm⟩
    have hnat : n₁ + n₂ = 2 * m := by
      have hq : ((n₁ + n₂ : ℕ) : ℚ) = ((2 * m : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast hq
    omega
  · intro hmod
    refine ⟨(n₁ + n₂) / 2, ?_⟩
    have hnat : n₁ + n₂ = 2 * ((n₁ + n₂) / 2) := by omega
    have hq : ((n₁ + n₂ : ℕ) : ℚ) = ((2 * ((n₁ + n₂) / 2) : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    linarith

private lemma half_nat_le_half_nat {a b : ℕ} (h : a ≤ b) :
    ((a : ℚ) / 2) ≤ ((b : ℚ) / 2) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

/-- Equivalence between `\mathcal{S}_S^{r_1, r_2}` (`\eqref{s12}`) and the Claim-2 exclusion rule
`\neg(r ≤ 2 max(r₁, r₂) ∨ r ≡ 2 r₁ mod 2)` for `(r, s) ∈ \mathcal{S}_S`
(`diag_bdy.tex:1205`). -/
theorem mem_discTwoPointBdySpectrum_iff_not_excluded {S n₁ n₂ : ℕ} (hmod : n₁ % 2 = n₂ % 2)
    {p : ℕ × ℕ} (hp : p ∈ degBdySpectrum S) :
    p ∈ discTwoPointBdySpectrum S ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2) ↔
      ¬((p.1 : ℚ) ≤ 2 * max ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2) ∨ p.1 % 2 = n₁ % 2) := by
  have hmax : (2 * max ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2)) = ((max n₁ n₂ : ℕ) : ℚ) := by
    rcases le_total n₁ n₂ with h | h
    · rw [max_eq_right (half_nat_le_half_nat h), max_eq_right h]; ring
    · rw [max_eq_left (half_nat_le_half_nat h), max_eq_left h]; ring
  rw [mem_discTwoPointBdySpectrum_iff, hmax]
  constructor
  · rintro ⟨_, k, hk⟩
    have hk_nat : p.1 = max n₁ n₂ + 1 + 2 * k := by
      have hq : (p.1 : ℚ) = ((max n₁ n₂ + 1 + 2 * k : ℕ) : ℚ) := by
        rw [hk]; push_cast; rfl
      exact_mod_cast hq
    rintro (hle | hpar)
    · have hle_nat : p.1 ≤ max n₁ n₂ := by exact_mod_cast hle
      omega
    · omega
  · intro hnot
    refine ⟨hp, (p.1 - (max n₁ n₂ + 1)) / 2, ?_⟩
    have hgt : max n₁ n₂ < p.1 := by
      by_contra hle
      exact hnot (Or.inl (by exact_mod_cast not_lt.mp hle))
    have hne_par : p.1 % 2 ≠ n₁ % 2 := fun h ↦ hnot (Or.inr h)
    have hnat : p.1 = max n₁ n₂ + 1 + 2 * ((p.1 - (max n₁ n₂ + 1)) / 2) := by omega
    have hq : (p.1 : ℚ) = ((max n₁ n₂ + 1 + 2 * ((p.1 - (max n₁ n₂ + 1)) / 2) : ℕ) : ℚ) :=
      Nat.cast_inj.mpr hnat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hq

/-- Compatibility of the two-point boundary spectrum `\eqref{s12}` with the bulk-to-boundary OPE
`\eqref{b2b}`: `\mathcal{S}_S^{r_1, r_2} = \mathcal{S}_S^{r_1} ∩ \mathcal{S}_S^{r_2}`
(`diag_bdy.tex:1065`). -/
theorem discTwoPointBdySpectrum_eq_inter_bulkToBdySpectrum {S n₁ n₂ : ℕ} (hmod : n₁ % 2 = n₂ % 2) :
    discTwoPointBdySpectrum S ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2) =
      bulkToBdySpectrum S ((n₁ : ℚ) / 2) ∩ bulkToBdySpectrum S ((n₂ : ℚ) / 2) := by
  ext p
  simp only [Set.mem_inter_iff, mem_discTwoPointBdySpectrum_iff, mem_bulkToBdySpectrum_iff]
  constructor
  · rintro ⟨hp, k, hk⟩
    rcases le_total n₁ n₂ with h | h
    · rw [max_eq_right (half_nat_le_half_nat h)] at hk
      have hk_nat : p.1 = n₂ + 1 + 2 * k := by
        have hx : (p.1 : ℚ) = ((n₂ + 1 + 2 * k : ℕ) : ℚ) := by
          rw [hk]; push_cast; ring
        exact_mod_cast hx
      refine ⟨⟨hp, k + (n₂ - n₁) / 2, ?_⟩, ⟨hp, k, hk⟩⟩
      have hn : p.1 = n₁ + 1 + 2 * (k + (n₂ - n₁) / 2) := by omega
      have hx : (p.1 : ℚ) = ((n₁ + 1 + 2 * (k + (n₂ - n₁) / 2) : ℕ) : ℚ) :=
        Nat.cast_inj.mpr hn
      rw [hx]; push_cast; ring
    · rw [max_eq_left (half_nat_le_half_nat h)] at hk
      have hk_nat : p.1 = n₁ + 1 + 2 * k := by
        have hx : (p.1 : ℚ) = ((n₁ + 1 + 2 * k : ℕ) : ℚ) := by
          rw [hk]; push_cast; ring
        exact_mod_cast hx
      refine ⟨⟨hp, k, hk⟩, ⟨hp, k + (n₁ - n₂) / 2, ?_⟩⟩
      have hn : p.1 = n₂ + 1 + 2 * (k + (n₁ - n₂) / 2) := by omega
      have hx : (p.1 : ℚ) = ((n₂ + 1 + 2 * (k + (n₁ - n₂) / 2) : ℕ) : ℚ) :=
        Nat.cast_inj.mpr hn
      rw [hx]; push_cast; ring
  · rintro ⟨⟨hp, k₁, hk₁⟩, ⟨-, k₂, hk₂⟩⟩
    refine ⟨hp, ?_⟩
    rcases le_total n₁ n₂ with h | h
    · rw [max_eq_right (half_nat_le_half_nat h)]; exact ⟨k₂, hk₂⟩
    · rw [max_eq_left (half_nat_le_half_nat h)]; exact ⟨k₁, hk₁⟩

/-- In the bulk-to-boundary OPE `\eqref{b2b}` (`diag_bdy.tex:1060–1109`), leg numbers
(`bulkLegs` = `2r₁`, `bdyLegs` = `r - 1`) cannot decrease and increase only by even nonnegative
integers. -/
theorem bdyLegs_ge_bulkLegs_and_even_diff {S : ℕ} {r₁ : ℚ} {p : ℕ × ℕ}
    (hp : p ∈ bulkToBdySpectrum S r₁) :
    bulkLegs r₁ ≤ (bdyLegs p.1 : ℚ) ∧ ∃ k : ℕ, (bdyLegs p.1 : ℚ) - bulkLegs r₁ = 2 * k := by
  obtain ⟨hpS, k, hk⟩ := hp
  have hp1 : 1 ≤ p.1 := (mem_degBdySpectrum_iff S p).mp hpS |>.1
  have hsub : (bdyLegs p.1 : ℚ) = (p.1 : ℚ) - 1 := by
    rw [bdyLegs_apply, Nat.cast_sub hp1, Nat.cast_one]
  refine ⟨?_, k, ?_⟩
  · rw [hsub, bulkLegs_apply, hk]; linarith [show (0 : ℚ) ≤ 2 * k by positivity]
  · rw [hsub, bulkLegs_apply, hk]; ring

/-- The boundary identity field `\psi^d_{\langle 1,1\rangle}` lies in `\mathcal{S}_S^{r_1,r_2}`
(`1 ≤ S`, `0 ≤ r₁`, `0 ≤ r₂`) if and only if `r₁ = 0 ∧ r₂ = 0` (diagonal bulk fields). -/
theorem mem_discTwoPointBdySpectrum_one_one_iff {S : ℕ} (hS : 1 ≤ S) {r₁ r₂ : ℚ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (1, 1) ∈ discTwoPointBdySpectrum S r₁ r₂ ↔ r₁ = 0 ∧ r₂ = 0 := by
  have hdeg : (1, 1) ∈ degBdySpectrum S := by
    rw [mem_degBdySpectrum_iff]; exact ⟨le_rfl, 0, hS, rfl⟩
  rw [mem_discTwoPointBdySpectrum_iff]
  constructor
  · rintro ⟨-, k, hk⟩
    have hmax : max r₁ r₂ + (k : ℚ) = 0 := by
      simp only [Nat.cast_one] at hk; linarith
    have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    have hm0 : 0 ≤ max r₁ r₂ := le_max_of_le_left hr₁
    have hmax0 : max r₁ r₂ = 0 := by linarith
    exact ⟨le_antisymm (le_trans (le_max_left r₁ r₂) hmax0.le) hr₁,
      le_antisymm (le_trans (le_max_right r₁ r₂) hmax0.le) hr₂⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨hdeg, 0, by simp⟩

/-- Combinatorial two-vertex disc leg-parity rule (Section 6, `diag_bdy.tex:1953–1970`): for
half-integer `r₁ = n₁ / 2` and `r₂ = n₂ / 2`, `r₁ + r₂ ∈ ℕ` holds iff the total leg count
`n₁ + n₂` is even. -/
theorem discTwoPoint_two_vertex_even_legs (n₁ n₂ : ℕ) :
    (∃ m : ℕ, (n₁ : ℚ) / 2 + (n₂ : ℚ) / 2 = m) ↔ Even (n₁ + n₂) := by
  rw [half_int_add_nat_iff_modEq, Nat.even_iff]
  omega

/-- Analytic formula for the boundary identity structure constant `D_{\langle 1,1\rangle}`
(`\eqref{d11}`, `diag_bdy.tex:564`). -/
def bdyIdentityStructConst (β : ℂ) (S : ℕ) (P₁ P₂ : ℂ) : ℂ :=
  (Complex.sin (2 * ↑π * β⁻¹ * (S : ℂ) * P₁) * Complex.sin (2 * ↑π * β⁻¹ * (S : ℂ) * P₂)) /
    ((-1 : ℂ) ^ S * Complex.sin (↑π * (β ^ 2)⁻¹ * (S : ℂ)))

/-- Defining equation for `bdyIdentityStructConst`. -/
theorem bdyIdentityStructConst_def :
    bdyIdentityStructConst = fun (β : ℂ) (S : ℕ) (P₁ P₂ : ℂ) ↦
      (Complex.sin (2 * ↑π * β⁻¹ * (S : ℂ) * P₁) * Complex.sin (2 * ↑π * β⁻¹ * (S : ℂ) * P₂)) /
        ((-1 : ℂ) ^ S * Complex.sin (↑π * (β ^ 2)⁻¹ * (S : ℂ))) := by rfl

/-- Evaluation formula for `bdyIdentityStructConst`. -/
@[simp]
theorem bdyIdentityStructConst_apply (β : ℂ) (S : ℕ) (P₁ P₂ : ℂ) :
    bdyIdentityStructConst β S P₁ P₂ =
      (Complex.sin (2 * ↑π * β⁻¹ * (S : ℂ) * P₁) * Complex.sin (2 * ↑π * β⁻¹ * (S : ℂ) * P₂)) /
        ((-1 : ℂ) ^ S * Complex.sin (↑π * (β ^ 2)⁻¹ * (S : ℂ))) := by rfl

/-- Symmetry of `bdyIdentityStructConst` in `P₁` and `P₂`. -/
theorem bdyIdentityStructConst_comm (β : ℂ) (S : ℕ) (P₁ P₂ : ℂ) :
    bdyIdentityStructConst β S P₁ P₂ = bdyIdentityStructConst β S P₂ P₁ := by
  simp only [bdyIdentityStructConst_apply, mul_comm]

private lemma sin_sub_nat_mul_pi (z : ℂ) (S : ℕ) :
    Complex.sin (z - (S : ℂ) * ↑π) = (-1 : ℂ) ^ S * Complex.sin z := by
  induction S with
  | zero => simp
  | succ S ih =>
    push_cast
    rw [add_mul, one_mul, sub_add_eq_sub_sub, Complex.sin_sub_pi, ih, pow_succ']; ring

/-- Derivation of `\eqref{d11}` from the disc 1-point function `\eqref{sol}` and the discrete
characterization `\eqref{ass}` at `σ = P_{(0, S)}` (Section 4, `diag_bdy.tex:1296–1302`;
`β ≠ 0`). -/
theorem bdyIdentityStructConst_eq_discOnePoint_ratio {β : ℂ} (hβ : β ≠ 0) (S : ℕ) (P₁ P₂ : ℂ) :
    (discOnePoint (kacMomentum β 0 S) P₁ * discOnePoint (kacMomentum β 0 S) P₂) /
        discOnePoint (kacMomentum β 0 S) (kacMomentum β 1 1) =
      bdyIdentityStructConst β S P₁ P₂ := by
  have hnum1 : discOnePoint (kacMomentum β 0 S) P₁ =
      -Complex.sin (2 * ↑π * β⁻¹ * (S : ℂ) * P₁) := by
    rw [discOnePoint_apply, kacMomentum_zero_left,
      show 4 * ↑π * (-β⁻¹ * (S : ℂ) / 2) * P₁ = -(2 * ↑π * β⁻¹ * (S : ℂ) * P₁) by ring,
      Complex.sin_neg]
  have hnum2 : discOnePoint (kacMomentum β 0 S) P₂ =
      -Complex.sin (2 * ↑π * β⁻¹ * (S : ℂ) * P₂) := by
    rw [discOnePoint_apply, kacMomentum_zero_left,
      show 4 * ↑π * (-β⁻¹ * (S : ℂ) / 2) * P₂ = -(2 * ↑π * β⁻¹ * (S : ℂ) * P₂) by ring,
      Complex.sin_neg]
  have hden : discOnePoint (kacMomentum β 0 S) (kacMomentum β 1 1) =
      (-1 : ℂ) ^ S * Complex.sin (↑π * (β ^ 2)⁻¹ * (S : ℂ)) := by
    rw [discOnePoint_apply, kacMomentum_zero_left, kacMomentum_apply,
      show 4 * ↑π * (-β⁻¹ * (S : ℂ) / 2) * ((β * 1 - β⁻¹ * 1) / 2) =
        ↑π * (β ^ 2)⁻¹ * (S : ℂ) - (S : ℂ) * ↑π by field_simp [hβ]; ring,
      sin_sub_nat_mul_pi]
  rw [hnum1, hnum2, hden, neg_mul_neg, bdyIdentityStructConst_apply]

/-- Non-vacuity witness for `bdyIdentityStructConst` using the first row of table `\eqref{Cstu_wx}`
(`diag_bdy.tex:1320`; `β = 3/4`, `S = 1`, `P₁ = 1/12`, `P₂ = 1/13`). -/
theorem bdyIdentityStructConst_nonvacuous :
    let β : ℂ := 3 / 4
    let S : ℕ := 1
    let P₁ : ℂ := 1 / 12
    let P₂ : ℂ := 1 / 13
    β ≠ 0 ∧ discOnePoint (kacMomentum β 0 S) (kacMomentum β 1 1) ≠ 0 ∧
      bdyIdentityStructConst β S P₁ P₂ ≠ 0 := by
  intro β S P₁ P₂
  have hβ : β ≠ 0 := by norm_num [β]
  have hden : Complex.sin (↑π * (β ^ 2)⁻¹ * (S : ℂ)) ≠ 0 := by
    rw [show (↑π * (β ^ 2)⁻¹ * (S : ℂ) : ℂ) = (-((2 * π / 9 : ℝ) : ℂ) + (1 : ℤ) * (2 * ↑π)) by
        simp only [β, S]; push_cast; ring,
      Complex.sin_add_int_mul_two_pi, Complex.sin_neg, neg_ne_zero]
    exact complex_sin_ofReal_pos_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h11 : discOnePoint (kacMomentum β 0 S) (kacMomentum β 1 1) ≠ 0 := by
    rw [discOnePoint_apply, kacMomentum_zero_left, kacMomentum_apply,
      show 4 * ↑π * (-β⁻¹ * (S : ℂ) / 2) * ((β * 1 - β⁻¹ * 1) / 2) =
        ↑π * (β ^ 2)⁻¹ * (S : ℂ) - (S : ℂ) * ↑π by field_simp [hβ]; ring,
      sin_sub_nat_mul_pi]
    exact mul_ne_zero (pow_ne_zero S (by norm_num)) hden
  have hs1 : Complex.sin (2 * ↑π * β⁻¹ * (S : ℂ) * P₁) ≠ 0 := by
    rw [show (2 * ↑π * β⁻¹ * (S : ℂ) * P₁ : ℂ) = ((2 * π / 9 : ℝ) : ℂ) by
      simp only [β, S, P₁]; push_cast; ring]
    exact complex_sin_ofReal_pos_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs2 : Complex.sin (2 * ↑π * β⁻¹ * (S : ℂ) * P₂) ≠ 0 := by
    rw [show (2 * ↑π * β⁻¹ * (S : ℂ) * P₂ : ℂ) = ((8 * π / 39 : ℝ) : ℂ) by
      simp only [β, S, P₂]; push_cast; ring]
    exact complex_sin_ofReal_pos_lt_pi (by positivity) (by linarith [Real.pi_pos])
  refine ⟨hβ, h11, ?_⟩
  rw [bdyIdentityStructConst_apply]
  exact div_ne_zero (mul_ne_zero hs1 hs2) (mul_ne_zero (pow_ne_zero S (by norm_num)) hden)

end BoundaryChannel

/-! ### 3. Virasoro 4-point conformal block decompositions -/

section ConformalBlocks

/-- Boundary-channel (`t`-channel) 4-point Virasoro conformal block formal power series for
`\langle V_{(r_1,s_1)} V_{(r_2,s_2)} \rangle` with intermediate momentum `P`
(`\eqref{2pt-bdy}`, Section 4). -/
def bdyChannelBlockSeries (β r₁ s₁ r₂ s₂ P : ℂ) : PowerSeries ℂ :=
  LieAlgebra.Virasoro.conformalBlockSeries ℂ (centralCharge β) (conformalDimBeta β P)
    (conformalDimBeta β (kacMomentum β r₁ s₁)) (conformalDimBeta β (kacMomentum β r₁ (-s₁)))
    (conformalDimBeta β (kacMomentum β r₂ (-s₂))) (conformalDimBeta β (kacMomentum β r₂ s₂))

/-- Defining equation for `bdyChannelBlockSeries`. -/
theorem bdyChannelBlockSeries_def :
    bdyChannelBlockSeries = fun (β r₁ s₁ r₂ s₂ P : ℂ) ↦
      LieAlgebra.Virasoro.conformalBlockSeries ℂ (centralCharge β) (conformalDimBeta β P)
        (conformalDimBeta β (kacMomentum β r₁ s₁)) (conformalDimBeta β (kacMomentum β r₁ (-s₁)))
        (conformalDimBeta β (kacMomentum β r₂ (-s₂)))
        (conformalDimBeta β (kacMomentum β r₂ s₂)) := by rfl

/-- Bulk-channel (`s`-channel) 4-point Virasoro conformal block formal power series for
`\langle V_{(r_1,s_1)} V_{(r_2,s_2)} \rangle` with intermediate momentum `P`
(`\eqref{2pt-bulk}`, Section 4). -/
def bulkChannelBlockSeries (β r₁ s₁ r₂ s₂ P : ℂ) : PowerSeries ℂ :=
  LieAlgebra.Virasoro.conformalBlockSeries ℂ (centralCharge β) (conformalDimBeta β P)
    (conformalDimBeta β (kacMomentum β r₂ (-s₂))) (conformalDimBeta β (kacMomentum β r₁ (-s₁)))
    (conformalDimBeta β (kacMomentum β r₁ s₁)) (conformalDimBeta β (kacMomentum β r₂ s₂))

/-- Defining equation for `bulkChannelBlockSeries`. -/
theorem bulkChannelBlockSeries_def :
    bulkChannelBlockSeries = fun (β r₁ s₁ r₂ s₂ P : ℂ) ↦
      LieAlgebra.Virasoro.conformalBlockSeries ℂ (centralCharge β) (conformalDimBeta β P)
        (conformalDimBeta β (kacMomentum β r₂ (-s₂))) (conformalDimBeta β (kacMomentum β r₁ (-s₁)))
        (conformalDimBeta β (kacMomentum β r₁ s₁)) (conformalDimBeta β (kacMomentum β r₂ s₂)) := by
  rfl

/-- Level-0 normalization of the boundary-channel conformal block series. -/
@[simp]
theorem bdyChannelBlockSeries_coeff_zero (β r₁ s₁ r₂ s₂ P : ℂ) :
    PowerSeries.coeff 0 (bdyChannelBlockSeries β r₁ s₁ r₂ s₂ P) = 1 := by
  rw [bdyChannelBlockSeries_def]; simp

/-- Level-0 normalization of the bulk-channel conformal block series. -/
@[simp]
theorem bulkChannelBlockSeries_coeff_zero (β r₁ s₁ r₂ s₂ P : ℂ) :
    PowerSeries.coeff 0 (bulkChannelBlockSeries β r₁ s₁ r₂ s₂ P) = 1 := by
  rw [bulkChannelBlockSeries_def]; simp

/-- Level-1 boundary-channel conformal block coefficient in terms of conformal spins `r_1 s_1` and
`r_2 s_2`. -/
theorem bdyChannelBlockSeries_coeff_one {β : ℂ} (hβ : β ≠ 0) (r₁ s₁ r₂ s₂ P : ℂ)
    (hΔ : 2 * conformalDimBeta β P ≠ 0) :
    PowerSeries.coeff 1 (bdyChannelBlockSeries β r₁ s₁ r₂ s₂ P) =
      (conformalDimBeta β P + r₁ * s₁) * (conformalDimBeta β P + r₂ * s₂) /
        (2 * conformalDimBeta β P) := by
  rw [bdyChannelBlockSeries_def, LieAlgebra.Virasoro.coeff_conformalBlockSeries,
    LieAlgebra.Virasoro.conformalBlockCoeff_one _ _ _ _ _ _ hΔ]
  have h1 : conformalDimBeta β (kacMomentum β r₁ (-s₁)) - conformalDimBeta β (kacMomentum β r₁ s₁) =
      r₁ * s₁ := conformalSpin_kac hβ r₁ s₁
  have h2 : conformalDimBeta β (kacMomentum β r₂ (-s₂)) - conformalDimBeta β (kacMomentum β r₂ s₂) =
      r₂ * s₂ := conformalSpin_kac hβ r₂ s₂
  rw [show conformalDimBeta β P + conformalDimBeta β (kacMomentum β r₁ (-s₁)) -
      conformalDimBeta β (kacMomentum β r₁ s₁) = conformalDimBeta β P + r₁ * s₁ by
        linear_combination h1,
    show conformalDimBeta β P + conformalDimBeta β (kacMomentum β r₂ (-s₂)) -
      conformalDimBeta β (kacMomentum β r₂ s₂) = conformalDimBeta β P + r₂ * s₂ by
        linear_combination h2]

/-- Level-1 boundary-channel conformal block coefficient vanishes for the boundary identity
channel `P_{(1,1)}` when both external bulk fields are diagonal (`r_1 = r_2 = 0`, `β ≠ 0`). -/
theorem bdyChannelBlockSeries_diag_identity_coeff_one {β : ℂ} (hβ : β ≠ 0) (s₁ s₂ : ℂ) :
    PowerSeries.coeff 1 (bdyChannelBlockSeries β 0 s₁ 0 s₂ (kacMomentum β 1 1)) = 0 := by
  rw [bdyChannelBlockSeries_def, LieAlgebra.Virasoro.coeff_conformalBlockSeries,
    LieAlgebra.Virasoro.conformalBlockCoeff_def]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  have hk1 : (((LieAlgebra.Virasoro.descPartLevelEquiv 1).symm p).1) =
      LieAlgebra.Virasoro.DescPart.singleton 1 Nat.one_pos := by
    have hparts := LieAlgebra.Virasoro.descPartLevelEquiv_symm_coe_parts 1 p
    rw [Nat.Partition.partition_one_parts p] at hparts
    rcases List.length_eq_one_iff.mp (by simpa using congrArg Multiset.card hparts) with ⟨a, ha⟩
    have ha1 : a = 1 := by simpa [ha] using congrArg Multiset.sum hparts
    exact LieAlgebra.Virasoro.DescPart.ext (by simp [ha, ha1])
  rw [hk1, LieAlgebra.Virasoro.DescPart.singleton_def,
    LieAlgebra.Virasoro.descendantCoupling_cons, LieAlgebra.Virasoro.descendantCoupling_empty,
    LieAlgebra.Virasoro.DescPart.weight_empty,
    show kacMomentum β 0 (-s₁) = -kacMomentum β 0 s₁ by simp only [kacMomentum_apply]; ring,
    conformalDimBeta_neg, conformalDimBeta_kac_one_one hβ]
  simp

/-- `bulkChannelBlockSeries` is invariant under `P ↦ -P`. -/
theorem bulkChannelBlockSeries_neg_momentum (β r₁ s₁ r₂ s₂ P : ℂ) :
    bulkChannelBlockSeries β r₁ s₁ r₂ s₂ (-P) = bulkChannelBlockSeries β r₁ s₁ r₂ s₂ P := by
  simp only [bulkChannelBlockSeries_def, conformalDimBeta_neg]

/-- `bdyChannelBlockSeries` is symmetric under swapping external fields `(r₁, s₁)` and
`(r₂, s₂)`. -/
theorem bdyChannelBlockSeries_swap (β r₁ s₁ r₂ s₂ P : ℂ) :
    bdyChannelBlockSeries β r₁ s₁ r₂ s₂ P = bdyChannelBlockSeries β r₂ s₂ r₁ s₁ P := by
  simp only [bdyChannelBlockSeries_def]
  exact LieAlgebra.Virasoro.conformalBlockSeries_swap_pair ℂ _ _ _ _ _ _

/-- `bulkChannelBlockSeries` is invariant under simultaneous sector conjugation `s₁ ↦ -s₁`,
`s₂ ↦ -s₂`. -/
theorem bulkChannelBlockSeries_neg_s (β r₁ s₁ r₂ s₂ P : ℂ) :
    bulkChannelBlockSeries β r₁ s₁ r₂ s₂ P = bulkChannelBlockSeries β r₁ (-s₁) r₂ (-s₂) P := by
  simp only [bulkChannelBlockSeries_def, neg_neg]
  exact LieAlgebra.Virasoro.conformalBlockSeries_swap_pair ℂ _ _ _ _ _ _

/-- Regularized degree-`N` coefficient of a Virasoro conformal block at `Δ₀`: agrees with
`conformalBlockCoeff` whenever `det G_N(c, Δ₀) ≠ 0`, and removes any simple pole at `Δ₀`
otherwise (matching Zamolodchikov's degenerate conformal block regularization). -/
def regConformalBlockCoeff (c Δ₀ Δ₁ Δ₂ Δ₃ Δ₄ : ℂ) (N : ℕ) : ℂ :=
  if (LieAlgebra.Virasoro.shapovalovMatrix ℂ c Δ₀ N).det ≠ 0 then
    LieAlgebra.Virasoro.conformalBlockCoeff ℂ c Δ₀ Δ₁ Δ₂ Δ₃ Δ₄ N
  else
    Filter.limUnder (𝓝[≠] Δ₀) fun Δ' : ℂ ↦
      LieAlgebra.Virasoro.conformalBlockCoeff ℂ c Δ' Δ₁ Δ₂ Δ₃ Δ₄ N -
        (Filter.limUnder (𝓝[≠] Δ₀) fun w : ℂ ↦
          (w - Δ₀) * LieAlgebra.Virasoro.conformalBlockCoeff ℂ c w Δ₁ Δ₂ Δ₃ Δ₄ N) / (Δ' - Δ₀)

/-- Defining equation for `regConformalBlockCoeff`. -/
theorem regConformalBlockCoeff_def :
    regConformalBlockCoeff = fun (c Δ₀ Δ₁ Δ₂ Δ₃ Δ₄ : ℂ) (N : ℕ) ↦
      if (LieAlgebra.Virasoro.shapovalovMatrix ℂ c Δ₀ N).det ≠ 0 then
        LieAlgebra.Virasoro.conformalBlockCoeff ℂ c Δ₀ Δ₁ Δ₂ Δ₃ Δ₄ N
      else
        Filter.limUnder (𝓝[≠] Δ₀) fun Δ' : ℂ ↦
          LieAlgebra.Virasoro.conformalBlockCoeff ℂ c Δ' Δ₁ Δ₂ Δ₃ Δ₄ N -
            (Filter.limUnder (𝓝[≠] Δ₀) fun w : ℂ ↦
              (w - Δ₀) * LieAlgebra.Virasoro.conformalBlockCoeff ℂ c w Δ₁ Δ₂ Δ₃ Δ₄ N) /
              (Δ' - Δ₀) := by rfl

/-- At nonsingular levels (`det G_N(c, Δ₀) ≠ 0`), `regConformalBlockCoeff` equals
`conformalBlockCoeff`. -/
theorem regConformalBlockCoeff_of_det_ne_zero {c Δ₀ Δ₁ Δ₂ Δ₃ Δ₄ : ℂ} {N : ℕ}
    (hdet : (LieAlgebra.Virasoro.shapovalovMatrix ℂ c Δ₀ N).det ≠ 0) :
    regConformalBlockCoeff c Δ₀ Δ₁ Δ₂ Δ₃ Δ₄ N =
      LieAlgebra.Virasoro.conformalBlockCoeff ℂ c Δ₀ Δ₁ Δ₂ Δ₃ Δ₄ N := by
  rw [regConformalBlockCoeff_def]
  dsimp only
  exact ite_eq_left hdet

/-- Level-0 normalization `regConformalBlockCoeff ... 0 = 1`. -/
@[simp]
theorem regConformalBlockCoeff_zero (c Δ₀ Δ₁ Δ₂ Δ₃ Δ₄ : ℂ) :
    regConformalBlockCoeff c Δ₀ Δ₁ Δ₂ Δ₃ Δ₄ 0 = 1 := by
  rw [regConformalBlockCoeff_of_det_ne_zero
    (by rw [LieAlgebra.Virasoro.det_shapovalovMatrix_zero]; exact one_ne_zero),
    LieAlgebra.Virasoro.conformalBlockCoeff_zero]

/-- Regularized degree-`N` coefficient of the boundary-channel block at
`\psi^d_{\langle r, s\rangle}` for external fields `V_{(r_1,s_1)}` and `V_{(r_2,s_2)}`. -/
def bdyDegBlockCoeff (β r₁ s₁ r₂ s₂ : ℂ) (r s N : ℕ) : ℂ :=
  regConformalBlockCoeff (centralCharge β)
    (conformalDimBeta β (kacMomentum β r s))
    (conformalDimBeta β (kacMomentum β r₁ s₁))
    (conformalDimBeta β (kacMomentum β r₁ (-s₁)))
    (conformalDimBeta β (kacMomentum β r₂ (-s₂)))
    (conformalDimBeta β (kacMomentum β r₂ s₂)) N

/-- Defining equation for `bdyDegBlockCoeff`. -/
theorem bdyDegBlockCoeff_def :
    bdyDegBlockCoeff = fun (β r₁ s₁ r₂ s₂ : ℂ) (r s N : ℕ) ↦
      regConformalBlockCoeff (centralCharge β)
        (conformalDimBeta β (kacMomentum β r s))
        (conformalDimBeta β (kacMomentum β r₁ s₁))
        (conformalDimBeta β (kacMomentum β r₁ (-s₁)))
        (conformalDimBeta β (kacMomentum β r₂ (-s₂)))
        (conformalDimBeta β (kacMomentum β r₂ s₂)) N := by rfl

/-- Evaluated boundary-channel (`t`-channel) Virasoro conformal block
`\mathcal{F}^{(t)}_{\langle r,s\rangle}(z)` (power series in `1 - z`) for cross-ratio
`z = |(z₁ - z₂) / (z₁ - \bar z₂)|² ∈ (0, 1)` (`\eqref{2pt-bdy}`, Section 4). -/
def bdyDegBlock (β r₁ s₁ r₂ s₂ : ℂ) (r s : ℕ) (z : ℝ) : ℂ :=
  ((1 - z : ℝ) : ℂ) ^ (conformalDimBeta β (kacMomentum β r s) -
      conformalDimBeta β (kacMomentum β r₁ s₁) -
      conformalDimBeta β (kacMomentum β r₁ (-s₁))) *
    ∑' N : ℕ, bdyDegBlockCoeff β r₁ s₁ r₂ s₂ r s N * ((1 - z : ℝ) : ℂ) ^ N

/-- Defining equation for `bdyDegBlock`. -/
theorem bdyDegBlock_def :
    bdyDegBlock = fun (β r₁ s₁ r₂ s₂ : ℂ) (r s : ℕ) (z : ℝ) ↦
      ((1 - z : ℝ) : ℂ) ^ (conformalDimBeta β (kacMomentum β r s) -
          conformalDimBeta β (kacMomentum β r₁ s₁) -
          conformalDimBeta β (kacMomentum β r₁ (-s₁))) *
        ∑' N : ℕ, bdyDegBlockCoeff β r₁ s₁ r₂ s₂ r s N * ((1 - z : ℝ) : ℂ) ^ N := by rfl

/-- Evaluated bulk-channel (`s`-channel) Virasoro conformal block `\mathcal{F}^{(s)}_P(z)`
(power series in `z`) for cross-ratio `z = |(z₁ - z₂) / (z₁ - \bar z₂)|² ∈ (0, 1)`
(`\eqref{2pt-bulk}`, Section 4). -/
def bulkChannelBlock (β r₁ s₁ r₂ s₂ P : ℂ) (z : ℝ) : ℂ :=
  (z : ℂ) ^ (conformalDimBeta β P -
      conformalDimBeta β (kacMomentum β r₁ (-s₁)) -
      conformalDimBeta β (kacMomentum β r₂ (-s₂))) *
    ∑' N : ℕ, PowerSeries.coeff N (bulkChannelBlockSeries β r₁ s₁ r₂ s₂ P) * (z : ℂ) ^ N

/-- Defining equation for `bulkChannelBlock`. -/
theorem bulkChannelBlock_def :
    bulkChannelBlock = fun (β r₁ s₁ r₂ s₂ P : ℂ) (z : ℝ) ↦
      (z : ℂ) ^ (conformalDimBeta β P -
          conformalDimBeta β (kacMomentum β r₁ (-s₁)) -
          conformalDimBeta β (kacMomentum β r₂ (-s₂))) *
        ∑' N : ℕ, PowerSeries.coeff N (bulkChannelBlockSeries β r₁ s₁ r₂ s₂ P) * (z : ℂ) ^ N := by
  rfl

/-- `bulkChannelBlock` is even in the intermediate momentum `P`. -/
theorem bulkChannelBlock_neg_momentum (β r₁ s₁ r₂ s₂ P : ℂ) (z : ℝ) :
    bulkChannelBlock β r₁ s₁ r₂ s₂ (-P) z = bulkChannelBlock β r₁ s₁ r₂ s₂ P z := by
  simp only [bulkChannelBlock_def, conformalDimBeta_neg, bulkChannelBlockSeries_neg_momentum]

/-- Bulk-channel decomposition of the disc two-point function `\langle V_{(r_1,s_1)} V_{(r_2,s_2)}
\rangle_\sigma` with complex parameters `P₀, σ : ℂ` (`\eqref{2pt-bulk}`). -/
def discTwoPointBulk (β : ℝ) (P₀ σ : ℂ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (z : ℝ) : ℂ :=
  ∑' n : ℤ, bulkToDiagOPE β r₁ s₁ r₂ s₂ (P₀ + (β : ℂ)⁻¹ * n) *
    discOnePoint σ (P₀ + (β : ℂ)⁻¹ * n) *
    bulkChannelBlock β r₁ s₁ r₂ s₂ (P₀ + (β : ℂ)⁻¹ * n) z

/-- Defining equation for `discTwoPointBulk`. -/
theorem discTwoPointBulk_def :
    discTwoPointBulk = fun (β : ℝ) (P₀ σ : ℂ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ) (z : ℝ) ↦
      ∑' n : ℤ, bulkToDiagOPE β r₁ s₁ r₂ s₂ (P₀ + (β : ℂ)⁻¹ * n) *
        discOnePoint σ (P₀ + (β : ℂ)⁻¹ * n) *
        bulkChannelBlock β r₁ s₁ r₂ s₂ (P₀ + (β : ℂ)⁻¹ * n) z := by rfl

/-- Evaluation formula for `discTwoPointBulk`. -/
@[simp]
theorem discTwoPointBulk_apply (β : ℝ) (P₀ σ : ℂ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ)
    (z : ℝ) :
    discTwoPointBulk β P₀ σ r₁ s₁ r₂ s₂ z =
      ∑' n : ℤ, bulkToDiagOPE β r₁ s₁ r₂ s₂ (P₀ + (β : ℂ)⁻¹ * n) *
        discOnePoint σ (P₀ + (β : ℂ)⁻¹ * n) *
        bulkChannelBlock β r₁ s₁ r₂ s₂ (P₀ + (β : ℂ)⁻¹ * n) z := by rfl

/-- Bulk-channel decomposition for diagonal fields `\langle V_{P_1} V_{P_2}\rangle_\sigma`
using `diagBulkOPE` (`\eqref{2pt-bulk}`, `\eqref{eq:diag to non-diag OPE}`). -/
def discTwoPointDiagBulk (β : ℝ) (P₀ σ P₁ P₂ : ℂ) (z : ℝ) : ℂ :=
  ∑' n : ℤ, diagBulkOPE β P₁ P₂ (P₀ + (β : ℂ)⁻¹ * n) *
    discOnePoint σ (P₀ + (β : ℂ)⁻¹ * n) *
    bulkChannelBlock β 0 (2 * β * P₁) 0 (2 * β * P₂) (P₀ + (β : ℂ)⁻¹ * n) z

/-- Defining equation for `discTwoPointDiagBulk`. -/
theorem discTwoPointDiagBulk_def :
    discTwoPointDiagBulk = fun (β : ℝ) (P₀ σ P₁ P₂ : ℂ) (z : ℝ) ↦
      ∑' n : ℤ, diagBulkOPE β P₁ P₂ (P₀ + (β : ℂ)⁻¹ * n) *
        discOnePoint σ (P₀ + (β : ℂ)⁻¹ * n) *
        bulkChannelBlock β 0 (2 * β * P₁) 0 (2 * β * P₂) (P₀ + (β : ℂ)⁻¹ * n) z := by rfl

/-- Evaluation formula for `discTwoPointDiagBulk`. -/
@[simp]
theorem discTwoPointDiagBulk_apply (β : ℝ) (P₀ σ P₁ P₂ : ℂ) (z : ℝ) :
    discTwoPointDiagBulk β P₀ σ P₁ P₂ z =
      ∑' n : ℤ, diagBulkOPE β P₁ P₂ (P₀ + (β : ℂ)⁻¹ * n) *
        discOnePoint σ (P₀ + (β : ℂ)⁻¹ * n) *
        bulkChannelBlock β 0 (2 * β * P₁) 0 (2 * β * P₂) (P₀ + (β : ℂ)⁻¹ * n) z := by rfl

end ConformalBlocks

/-! ### 4. Crossing symmetry predicates, Claims 1–4, and structural theorems -/

section BootstrapConjectures

/-- Single-row boundary spectrum `\mathcal{S}_{s_0}^{r_1,r_2}` for fixed odd `s₀`
(Claim 4 consequence, `diag_bdy.tex:1473`). -/
def singleRowBdySpectrum (s₀ : ℕ) (r₁ r₂ : ℚ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | p.2 = s₀ ∧ ∃ k : ℕ, (p.1 : ℚ) = 2 * max r₁ r₂ + 1 + 2 * k}

/-- Defining equation for `singleRowBdySpectrum`. -/
theorem singleRowBdySpectrum_def :
    singleRowBdySpectrum = fun (s₀ : ℕ) (r₁ r₂ : ℚ) ↦
      {p : ℕ × ℕ | p.2 = s₀ ∧ ∃ k : ℕ, (p.1 : ℚ) = 2 * max r₁ r₂ + 1 + 2 * k} := by rfl

/-- Membership characterization for `singleRowBdySpectrum`. -/
@[simp]
theorem mem_singleRowBdySpectrum_iff (s₀ : ℕ) (r₁ r₂ : ℚ) (p : ℕ × ℕ) :
    p ∈ singleRowBdySpectrum s₀ r₁ r₂ ↔
      p.2 = s₀ ∧ ∃ k : ℕ, (p.1 : ℚ) = 2 * max r₁ r₂ + 1 + 2 * k := by rfl

/-- Inclusion of `singleRowBdySpectrum (2 * j + 1) r₁ r₂` in `\mathcal{S}_S^{r_1, r_2}` for
`j < S` when `0 ≤ max r₁ r₂`. -/
theorem singleRowBdySpectrum_subset_discTwoPointBdySpectrum {S j : ℕ} (hj : j < S)
    {r₁ r₂ : ℚ} (hr : 0 ≤ max r₁ r₂) :
    singleRowBdySpectrum (2 * j + 1) r₁ r₂ ⊆ discTwoPointBdySpectrum S r₁ r₂ := by
  rintro ⟨r, s⟩ ⟨rfl, k, hk⟩
  have h1 : 1 ≤ r := by
    have hq : (1 : ℚ) ≤ r := by
      have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
      linarith
    exact_mod_cast hq
  exact ⟨(mem_degBdySpectrum_iff S (r, 2 * j + 1)).mpr ⟨h1, j, hj, rfl⟩, k, hk⟩

/-- General crossing-symmetry equation `\sum_{n ∈ ℤ} A_n \mathcal{F}^{(s)} = \sum_{k ∈ ℬ} D_k
\mathcal{F}^{(t)}` with boundary spectrum `ℬ` and bulk/boundary coefficients `(A, D)`
(Section 4, `diag_bdy.tex:1144–1147`). -/
def IsGeneralCrossingSol (β : ℝ) (P₀ : ℂ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ)
    (ℬ : Set (ℕ × ℕ)) (A : ℤ → ℂ) (D : ℕ × ℕ → ℂ) : Prop :=
  (∀ k ∉ ℬ, D k = 0) ∧
    ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      Summable (fun n : ℤ ↦
          A n * bulkChannelBlock β r₁ s₁ r₂ s₂ (P₀ + (β : ℂ)⁻¹ * n) z) ∧
        Summable (fun k : ℕ × ℕ ↦ D k * bdyDegBlock β r₁ s₁ r₂ s₂ k.1 k.2 z) ∧
        ∑' n : ℤ, A n * bulkChannelBlock β r₁ s₁ r₂ s₂ (P₀ + (β : ℂ)⁻¹ * n) z =
          ∑' k : ℕ × ℕ, D k * bdyDegBlock β r₁ s₁ r₂ s₂ k.1 k.2 z

/-- Bulk-fixed crossing-symmetry equation `\eqref{2pt-bulk} = \eqref{2pt-bdy}` with bulk OPE
weights `C^P \langle V_P \rangle_\sigma` and unknown boundary structure constants `D`. -/
def IsBulkFixedCrossingSol (β : ℝ) (P₀ σ : ℂ) (r₁ : ℝ) (s₁ : ℂ) (r₂ : ℝ) (s₂ : ℂ)
    (ℬ : Set (ℕ × ℕ)) (D : ℕ × ℕ → ℂ) : Prop :=
  IsGeneralCrossingSol β P₀ r₁ s₁ r₂ s₂ ℬ
    (fun n ↦ bulkToDiagOPE β r₁ s₁ r₂ s₂ (P₀ + (β : ℂ)⁻¹ * n) *
      discOnePoint σ (P₀ + (β : ℂ)⁻¹ * n)) D

/-- Diagonal bulk-fixed crossing-symmetry equation using `diagBulkOPE`
(`\eqref{eq:diag to non-diag OPE}`). -/
def IsDiagBulkFixedCrossingSol (β : ℝ) (P₀ σ P₁ P₂ : ℂ) (ℬ : Set (ℕ × ℕ))
    (D : ℕ × ℕ → ℂ) : Prop :=
  IsGeneralCrossingSol β P₀ 0 (2 * β * P₁) 0 (2 * β * P₂) ℬ
    (fun n ↦ diagBulkOPE β P₁ P₂ (P₀ + (β : ℂ)⁻¹ * n) *
      discOnePoint σ (P₀ + (β : ℂ)⁻¹ * n)) D

/-- Uniqueness of solution to `\eqref{2pt-bulk} = \eqref{2pt-bdy}` over `\mathcal{S}_S^{r_1,r_2}`
(`\eqref{s12}`) (Claim 1, `diag_bdy.tex:1157–1159`). -/
def claim1Conjecture (β : ℝ) (P₀ : ℂ) : Prop :=
  ∀ (S n₁ n₂ : ℕ) (s₁ s₂ : ℂ), 1 ≤ S → n₁ % 2 = n₂ % 2 →
    ∃! D : ℕ × ℕ → ℂ,
      IsBulkFixedCrossingSol β P₀ (kacMomentum β 0 S) ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂
        (discTwoPointBdySpectrum S ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2)) D

/-- Unique crossing solution over `\mathcal{S}_S` (`\eqref{ss}`) and vanishing on
`r ≤ 2 max(r₁, r₂)` or `r ≡ 2r₁ (mod 2)` (Claim 2, `diag_bdy.tex:1204–1206`). -/
def claim2Conjecture (β : ℝ) (P₀ : ℂ) : Prop :=
  ∀ (S n₁ n₂ : ℕ) (s₁ s₂ : ℂ), 1 ≤ S → n₁ % 2 = n₂ % 2 →
    (∃! D : ℕ × ℕ → ℂ,
      IsBulkFixedCrossingSol β P₀ (kacMomentum β 0 S) ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂
        (degBdySpectrum S) D) ∧
      ∀ D : ℕ × ℕ → ℂ,
        IsBulkFixedCrossingSol β P₀ (kacMomentum β 0 S) ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂
          (degBdySpectrum S) D →
        ∀ r s : ℕ, ((r : ℝ) ≤ 2 * max ((n₁ : ℝ) / 2) ((n₂ : ℝ) / 2) ∨ r % 2 = n₁ % 2) →
          D (r, s) = 0

private lemma half_max_cast_le {r n₁ n₂ : ℕ}
    (h : (r : ℚ) ≤ 2 * max ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2)) :
    (r : ℝ) ≤ 2 * max ((n₁ : ℝ) / 2) ((n₂ : ℝ) / 2) := by
  have h1 : (2 * max ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2)) = ((max n₁ n₂ : ℕ) : ℚ) := by
    rcases le_total n₁ n₂ with h12 | h12
    · rw [max_eq_right (half_nat_le_half_nat h12), max_eq_right h12]; ring
    · rw [max_eq_left (half_nat_le_half_nat h12), max_eq_left h12]; ring
  have hnat : r ≤ max n₁ n₂ := by rw [h1] at h; exact_mod_cast h
  rcases le_total n₁ n₂ with h12 | h12
  · rw [max_eq_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr h12) (by norm_num))]
    have : (r : ℝ) ≤ n₂ := by exact_mod_cast (hnat.trans_eq (max_eq_right h12))
    linarith
  · rw [max_eq_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h12) (by norm_num))]
    have : (r : ℝ) ≤ n₁ := by exact_mod_cast (hnat.trans_eq (max_eq_left h12))
    linarith

/-- Claim 2 implies Claim 1 (`diag_bdy.tex:1207`): the unique crossing solution over
`\mathcal{S}_S` restricts to `\mathcal{S}_S^{r_1, r_2}` (`\eqref{s12}`) and remains unique over
`\mathcal{S}_S^{r_1, r_2}`. -/
theorem claim2_implies_claim1 {β : ℝ} {P₀ : ℂ} (h2 : claim2Conjecture β P₀) :
    claim1Conjecture β P₀ := by
  intro S n₁ n₂ s₁ s₂ hS hmod
  obtain ⟨⟨D, hD_deg, huniq_deg⟩, hvanish⟩ := h2 S n₁ n₂ s₁ s₂ hS hmod
  have hD_disc : IsBulkFixedCrossingSol β P₀ (kacMomentum β 0 S) ((n₁ : ℝ) / 2) s₁
      ((n₂ : ℝ) / 2) s₂ (discTwoPointBdySpectrum S ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2)) D := by
    refine ⟨fun ⟨r, s⟩ hnot ↦ ?_, hD_deg.2⟩
    by_cases hdeg : (r, s) ∈ degBdySpectrum S
    · have hnot_ex := (mem_discTwoPointBdySpectrum_iff_not_excluded hmod hdeg).not.mp hnot
      rw [not_not] at hnot_ex
      exact hvanish D hD_deg r s (hnot_ex.elim (fun hle ↦ Or.inl (half_max_cast_le hle)) Or.inr)
    · exact hD_deg.1 (r, s) hdeg
  refine ⟨D, hD_disc, fun D' hD' ↦ huniq_deg D' ⟨fun k hk ↦ ?_, hD'.2⟩⟩
  exact hD'.1 k fun hmem ↦ hk (discTwoPointBdySpectrum_subset_degBdySpectrum S _ _ hmem)

/-- Analytic prediction for `D_{\langle 1,1\rangle}` (`\eqref{d11}`) in diagonal 2-point functions
over `\mathcal{S}_S^{0, 0}` (`\eqref{2pt-bdy}`, Claim 3, `diag_bdy.tex:1292–1294`). -/
def claim3Conjecture (β : ℝ) (P₀ : ℂ) : Prop :=
  ∀ (S : ℕ) (P₁ P₂ : ℂ) (D : ℕ × ℕ → ℂ), 1 ≤ S →
    IsDiagBulkFixedCrossingSol β P₀ (kacMomentum β 0 S) P₁ P₂ (discTwoPointBdySpectrum S 0 0) D →
    D (1, 1) = bdyIdentityStructConst β S P₁ P₂

/-- `S`-independence of boundary structure-constant ratios `D_{\langle r,s\rangle} /
D_{\langle r',s\rangle}` across discrete boundaries `S, S' ≥ 1` (Claim 4,
`diag_bdy.tex:1349–1352`). -/
def claim4Conjecture (β : ℝ) (P₀ : ℂ) : Prop :=
  ∀ (S S' n₁ n₂ : ℕ) (s₁ s₂ : ℂ) (D_S D_S' : ℕ × ℕ → ℂ),
    1 ≤ S → 1 ≤ S' → n₁ % 2 = n₂ % 2 →
    IsBulkFixedCrossingSol β P₀ (kacMomentum β 0 S) ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂
      (discTwoPointBdySpectrum S ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2)) D_S →
    IsBulkFixedCrossingSol β P₀ (kacMomentum β 0 S') ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂
      (discTwoPointBdySpectrum S' ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2)) D_S' →
    ∀ r r' j : ℕ, j < S → j < S' →
      D_S (r', 2 * j + 1) ≠ 0 → D_S' (r', 2 * j + 1) ≠ 0 →
      D_S (r, 2 * j + 1) / D_S (r', 2 * j + 1) =
        D_S' (r, 2 * j + 1) / D_S' (r', 2 * j + 1)

/-- Vanishing of the Claim-4 cross-ratio error (`diag_bdy.tex:1375–1378`, table `\eqref{tablin}`)
comparing boundary `S` against `S = 1`. -/
theorem claim4_error_eq_zero
    {β : ℝ} {P₀ : ℂ} (h4 : claim4Conjecture β P₀)
    {S r r' n₁ n₂ : ℕ} {s₁ s₂ : ℂ} (hS1 : 1 ≤ S) (hmod : n₁ % 2 = n₂ % 2)
    {D_S D_1 : ℕ × ℕ → ℂ}
    (hDS : IsBulkFixedCrossingSol β P₀ (kacMomentum β 0 S) ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂
      (discTwoPointBdySpectrum S ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2)) D_S)
    (hD1 : IsBulkFixedCrossingSol β P₀ (kacMomentum β 0 1) ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂
      (discTwoPointBdySpectrum 1 ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2)) D_1)
    (hS_ne : D_S (r, 1) ≠ 0) (h1_ne : D_1 (r, 1) ≠ 0) (h1'_ne : D_1 (r', 1) ≠ 0) :
    ‖1 - (D_S (r', 1) / D_S (r, 1)) * (D_1 (r, 1) / D_1 (r', 1))‖ = 0 := by
  have hratio := h4 S 1 n₁ n₂ s₁ s₂ D_S D_1 hS1 le_rfl hmod hDS
    (by simpa only [Nat.cast_one] using hD1) r' r 0 hS1 Nat.one_pos hS_ne h1_ne
  simp only [mul_zero, zero_add] at hratio
  rw [hratio]
  field_simp [h1_ne, h1'_ne]
  simp

private lemma not_mem_discTwoPointBdySpectrum_of_le {S' j r : ℕ} (hle : S' ≤ j) (r₁ r₂ : ℚ) :
    (r, 2 * j + 1) ∉ discTwoPointBdySpectrum S' r₁ r₂ := by
  intro hmem
  obtain ⟨_, k, hk, heq⟩ := (mem_degBdySpectrum_iff S' _).mp hmem.1
  dsimp only at heq
  omega

/-- Propagation of lower-row cancellation (`diag_bdy.tex:1472–1473`): under Claim 4, if a
linear combination `∑_{S'=1}^S c_{S'} D^{(S')}` vanishes on all lower rows `s = 2j + 1`
(`j < S - 1`) at a single nondegenerate column `r₀`, it vanishes at every `r : ℕ`. -/
theorem claim4_elim_propagates
    {β : ℝ} {P₀ : ℂ} (h4 : claim4Conjecture β P₀)
    {S n₁ n₂ r₀ : ℕ} {s₁ s₂ : ℂ} (hmod : n₁ % 2 = n₂ % 2)
    (D : ℕ → ℕ × ℕ → ℂ)
    (hD : ∀ S' ∈ Finset.Icc 1 S,
      IsBulkFixedCrossingSol β P₀ (kacMomentum β 0 S') ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂
        (discTwoPointBdySpectrum S' ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2)) (D S'))
    (hnondeg : ∀ S' ∈ Finset.Icc 1 S, ∀ j < S', D S' (r₀, 2 * j + 1) ≠ 0)
    (c : ℕ → ℂ)
    (hc : ∀ j < S - 1, ∑ S' ∈ Finset.Icc 1 S, c S' * D S' (r₀, 2 * j + 1) = 0) :
    ∀ r : ℕ, ∀ j < S - 1, ∑ S' ∈ Finset.Icc 1 S, c S' * D S' (r, 2 * j + 1) = 0 := by
  intro r j hj
  have hjS : j < S := by omega
  have hS1 : 1 ≤ S := by omega
  have hS_mem : S ∈ Finset.Icc 1 S := Finset.mem_Icc.mpr ⟨hS1, le_rfl⟩
  have hS_ne : D S (r₀, 2 * j + 1) ≠ 0 := hnondeg S hS_mem j hjS
  have hfactor : ∀ S' ∈ Finset.Icc 1 S,
      D S' (r, 2 * j + 1) =
        (D S (r, 2 * j + 1) / D S (r₀, 2 * j + 1)) * D S' (r₀, 2 * j + 1) := by
    intro S' hS'
    by_cases hjS' : j < S'
    · have hS'_ne := hnondeg S' hS' j hjS'
      exact (div_eq_iff hS'_ne).mp (h4 S' S n₁ n₂ s₁ s₂ (D S') (D S)
        (Finset.mem_Icc.mp hS').1 hS1 hmod (hD S' hS') (hD S hS_mem) r r₀ j hjS' hjS hS'_ne hS_ne)
    · have hle : S' ≤ j := Nat.le_of_not_lt hjS'
      rw [(hD S' hS').1 _ (not_mem_discTwoPointBdySpectrum_of_le hle _ _),
        (hD S' hS').1 _ (not_mem_discTwoPointBdySpectrum_of_le hle _ _), mul_zero]
  calc ∑ S' ∈ Finset.Icc 1 S, c S' * D S' (r, 2 * j + 1)
      = ∑ S' ∈ Finset.Icc 1 S,
          (D S (r, 2 * j + 1) / D S (r₀, 2 * j + 1)) * (c S' * D S' (r₀, 2 * j + 1)) :=
        Finset.sum_congr rfl fun S' hS' ↦ by rw [hfactor S' hS']; ring
    _ = (D S (r, 2 * j + 1) / D S (r₀, 2 * j + 1)) *
          ∑ S' ∈ Finset.Icc 1 S, c S' * D S' (r₀, 2 * j + 1) := (Finset.mul_sum _ _ _).symm
    _ = 0 := by rw [hc j hj, mul_zero]

private noncomputable def elimCoeffAux (S : ℕ) (D : ℕ → ℕ × ℕ → ℂ) (r₀ : ℕ) : ℕ → ℂ
  | 0 => 1
  | d + 1 =>
    if d + 1 < S then
      -(D (S - (d + 1)) (r₀, 2 * (S - (d + 1)) - 1))⁻¹ *
        ∑ k : Fin (d + 1),
          elimCoeffAux S D r₀ (k : ℕ) * D (S - (k : ℕ)) (r₀, 2 * (S - (d + 1)) - 1)
    else 0
termination_by d => d
decreasing_by exact k.2

/-- Top-row linear-combination elimination (`diag_bdy.tex:1469–1473`): under Claim 4 and
nondegeneracy at `r₀`, there exist coefficients `c_1, ..., c_S` with `c_S = 1` such that
`∑_{S'=1}^S c_{S'} ⟨V_1 V_2⟩_{P_{(0,S')}}` is supported on the single top row
`s = 2S - 1` (`singleRowBdySpectrum (2 * S - 1) ...`) and is nonvanishing at `(r₀, 2S - 1)`. -/
theorem claim4_top_row_elimination
    {β : ℝ} {P₀ : ℂ} (h4 : claim4Conjecture β P₀)
    {S n₁ n₂ r₀ : ℕ} {s₁ s₂ : ℂ} (hS : 1 ≤ S) (hmod : n₁ % 2 = n₂ % 2)
    (D : ℕ → ℕ × ℕ → ℂ)
    (hD : ∀ S' ∈ Finset.Icc 1 S,
      IsBulkFixedCrossingSol β P₀ (kacMomentum β 0 S') ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂
        (discTwoPointBdySpectrum S' ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2)) (D S'))
    (hnondeg : ∀ S' ∈ Finset.Icc 1 S, ∀ j < S', D S' (r₀, 2 * j + 1) ≠ 0) :
    ∃ c : ℕ → ℂ, c S = 1 ∧
      let D_comb : ℕ × ℕ → ℂ := fun k ↦ ∑ S' ∈ Finset.Icc 1 S, c S' * D S' k
      (∀ k ∉ singleRowBdySpectrum (2 * S - 1) ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2), D_comb k = 0) ∧
      D_comb (r₀, 2 * S - 1) ≠ 0 ∧
      ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        Summable (fun k : ℕ × ℕ ↦
          D_comb k * bdyDegBlock β ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂ k.1 k.2 z) ∧
        (∑' k : ℕ × ℕ,
          D_comb k * bdyDegBlock β ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂ k.1 k.2 z) =
          ∑ S' ∈ Finset.Icc 1 S,
            c S' * discTwoPointBulk β P₀ (kacMomentum β 0 S') ((n₁ : ℝ) / 2) s₁
              ((n₂ : ℝ) / 2) s₂ z := by
  let c : ℕ → ℂ := fun S' ↦ if S' ≤ S then elimCoeffAux S D r₀ (S - S') else 0
  have hcS : c S = 1 := by dsimp only [c]; rw [ite_eq_left le_rfl, Nat.sub_self, elimCoeffAux.eq_1]
  have hc_rec : ∀ S' : ℕ, 1 ≤ S' → S' < S →
      c S' = -(D S' (r₀, 2 * S' - 1))⁻¹ *
        ∑ T ∈ Finset.Ioc S' S, c T * D T (r₀, 2 * S' - 1) := by
    intro S' hS'1 hS'lt
    have hle : S' ≤ S := hS'lt.le
    have hsub : S - S' = (S - S' - 1) + 1 := by omega
    have hlt_S : S - S' - 1 + 1 < S := by omega
    have hSS' : S - (S - S' - 1 + 1) = S' := by omega
    have hsum_eq :
        ∑ k : Fin (S - S'), elimCoeffAux S D r₀ (k : ℕ) * D (S - (k : ℕ)) (r₀, 2 * S' - 1) =
          ∑ T ∈ Finset.Ioc S' S, c T * D T (r₀, 2 * S' - 1) := by
      rw [← Finset.sum_range (fun k ↦ elimCoeffAux S D r₀ k * D (S - k) (r₀, 2 * S' - 1))]
      exact Finset.sum_bij (fun k _ ↦ S - k)
        (fun k hk ↦ Finset.mem_Ioc.mpr (by rw [Finset.mem_range] at hk; omega))
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
        (fun T hT ↦
          ⟨S - T, Finset.mem_range.mpr (by rw [Finset.mem_Ioc] at hT; omega),
            by rw [Finset.mem_Ioc] at hT; omega⟩)
        (fun k hk ↦ by
          rw [Finset.mem_range] at hk
          simp only [c, Nat.sub_le S k, ↓reduceIte, show S - (S - k) = k by omega])
    dsimp only [c]
    rw [ite_eq_left hle, hsub, elimCoeffAux.eq_2, ite_eq_left hlt_S, hSS', ← hsub, hsum_eq]
  have hc_r0 : ∀ j < S - 1, ∑ T ∈ Finset.Icc 1 S, c T * D T (r₀, 2 * j + 1) = 0 := by
    intro j hj
    let S' : ℕ := j + 1
    have hS'1 : 1 ≤ S' := Nat.succ_pos j
    have hS'lt : S' < S := by omega
    have h2S' : 2 * S' - 1 = 2 * j + 1 := by omega
    have hD_ne := hnondeg S' (Finset.mem_Icc.mpr ⟨hS'1, hS'lt.le⟩) j (by omega)
    have hsplit : Finset.Icc 1 S = Finset.Ico 1 S' ∪ Finset.Icc S' S := by
      ext T; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico 1 S') (Finset.Icc S' S) :=
      Finset.disjoint_left.mpr fun T h1 h2 ↦ by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
    have hlow : ∑ T ∈ Finset.Ico 1 S', c T * D T (r₀, 2 * j + 1) = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hTm := Finset.mem_Ico.mp hT
      rw [(hD T (Finset.mem_Icc.mpr ⟨hTm.1, hTm.2.le.trans hS'lt.le⟩)).1 _
        (not_mem_discTwoPointBdySpectrum_of_le (by omega) _ _), mul_zero]
    have hIcc_ins : Finset.Icc S' S = insert S' (Finset.Ioc S' S) := by
      ext T; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_union hdisj, hlow, zero_add, hIcc_ins,
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), hc_rec S' hS'1 hS'lt, h2S']
    field_simp [hD_ne]
    ring
  have hc_all := claim4_elim_propagates h4 hmod D hD hnondeg c hc_r0
  refine ⟨c, hcS, ?_, ?_, ?_⟩
  · rintro ⟨r, s⟩ hk
    dsimp only
    by_cases hex : ∃ T ∈ Finset.Icc 1 S,
        (r, s) ∈ discTwoPointBdySpectrum T ((n₁ : ℚ) / 2) ((n₂ : ℚ) / 2)
    · obtain ⟨T, hT, hdeg, m, hm⟩ := hex
      have hTle : T ≤ S := (Finset.mem_Icc.mp hT).2
      obtain ⟨_, j, hjT, rfl⟩ := (mem_degBdySpectrum_iff T _).mp hdeg
      have hj_lt : j < S - 1 := by
        by_contra hj_ge; exact hk ⟨by dsimp only; omega, m, hm⟩
      exact hc_all r j hj_lt
    · push Not at hex
      exact Finset.sum_eq_zero fun T hT ↦ by rw [(hD T hT).1 _ (hex T hT), mul_zero]
  · dsimp only
    have h2S : 2 * S - 1 = 2 * (S - 1) + 1 := by omega
    have hS_mem : S ∈ Finset.Icc 1 S := Finset.mem_Icc.mpr ⟨hS, le_rfl⟩
    rw [h2S, Finset.sum_eq_single S]
    · rw [hcS, one_mul]; exact hnondeg S hS_mem (S - 1) (by omega)
    · intro T hT hTS
      have hTle : T ≤ S - 1 := by have := (Finset.mem_Icc.mp hT).2; omega
      rw [(hD T hT).1 _ (not_mem_discTwoPointBdySpectrum_of_le hTle _ _), mul_zero]
    · exact fun habs ↦ absurd hS_mem habs
  · intro z hz
    have hr₁ : (((n₁ : ℝ) / 2 : ℝ) : ℂ) = ((n₁ : ℝ) : ℂ) / 2 := by push_cast; rfl
    have hr₂ : (((n₂ : ℝ) / 2 : ℝ) : ℂ) = ((n₂ : ℝ) : ℂ) / 2 := by push_cast; rfl
    have hsumm_T : ∀ S' ∈ Finset.Icc 1 S,
        Summable fun k : ℕ × ℕ ↦
          (c S' * D S' k) * bdyDegBlock β ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂ k.1 k.2 z := by
      intro S' hS'
      simpa only [mul_assoc, hr₁, hr₂] using ((hD S' hS').2 z hz).2.1.mul_left (c S')
    have hterm : (fun k : ℕ × ℕ ↦
        (∑ S' ∈ Finset.Icc 1 S, c S' * D S' k) *
          bdyDegBlock β ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂ k.1 k.2 z) =
        fun k ↦ ∑ S' ∈ Finset.Icc 1 S,
          (c S' * D S' k) * bdyDegBlock β ((n₁ : ℝ) / 2) s₁ ((n₂ : ℝ) / 2) s₂ k.1 k.2 z := by
      ext k; exact Finset.sum_mul _ _ _
    rw [hterm]
    refine ⟨summable_sum hsumm_T, ?_⟩
    rw [Summable.tsum_finsetSum hsumm_T]
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    simp_rw [mul_assoc, tsum_mul_left, ← hr₁, ← hr₂]
    rw [← ((hD S' hS').2 z hz).2.2, discTwoPointBulk_apply]

/-- Concrete Section 6 check (`diag_bdy.tex:1955–1966`): the disc 2-point function
`\langle V_{(3/2, 0)} V_{(1/2, 0)}\rangle` carries `3 + 1 = 4` legs (even), so `r₁ + r₂ ∈ ℕ`. -/
theorem discTwoPoint_two_vertex_three_one_legs :
    (∃ m : ℕ, (3 : ℚ) / 2 + (1 : ℚ) / 2 = m) ∧ Even (3 + 1) :=
  ⟨⟨2, by norm_num⟩, by decide⟩

end BootstrapConjectures

end Papers.arxiv_2512_10400

end
