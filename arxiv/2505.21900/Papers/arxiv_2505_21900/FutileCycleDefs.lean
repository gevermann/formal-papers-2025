module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Diego Rojas La Luz, Gheorghe
   Craciun, "Asymptotic Robustness in Biochemical Systems", arXiv:2505.21900,
   https://arxiv.org/abs/2505.21900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21900.MainTheorems

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Phosphorylation-Dephosphorylation Futile Cycle: Definitions and Conservation Laws

This module defines the six-species phosphorylation--dephosphorylation futile cycle
$(S, P, E, F, SE, PF)$ in both its unmodified six-reaction form and its fully reversible
eight-reaction modified form, together with its three conservation laws $T_1, T_2, T_3$,
stoichiometric compatibility class characterizations, and structural Theorem 5.3 consequences from
Hong, Rojas La Luz, and Craciun, *Asymptotic Robustness in Biochemical Systems*
(`arXiv:2505.21900`), under standard Lean axioms.

## Main declarations

- `FutileCycleRates`, `FutileCycleRates.IsPositive`, `FutileCycleRates.IsPositiveUnmodified`,
  `FutileCycleRates.unit`, `FutileCycleRates.unitUnmodified`: kinetic rate constants
  $(k_1, k_{-1}, k_2, k_{-2}, k_3, k_{-3}, k_4, k_{-4})$ indexed on `Fin 6` (`0 = S`, `1 = P`,
  `2 = E`, `3 = F`, `4 = SE`, `5 = PF`).
- `futileCycleUnmodifiedCRN`, `futileCycleUnmodifiedRates`, `futileCycleUnmodifiedSys`,
  `futileCycleModifiedCRN`, `futileCycleModifiedRates`, `futileCycleModifiedSys`,
  `futileCycleUnmodifiedCRN_massActionRHS_coords`, `futileCycleModifiedCRN_massActionRHS_coords`:
  reaction networks, rational reaction systems, and explicit coordinate ODEs.
- `futileAlpha1`, `futileAlpha2`, `futileAlpha3`: positive conservation laws $T_1 = [S] + [P] +
  [SE] + [PF]$, $T_2 = [E] + [SE]$, $T_3 = [F] + [PF]$, their supports, compatibility-class
  descriptions, and Theorem 5.3 corollaries.
- `futileA`, `futileB`, `futileC`, `futilePosQuadRoot`: effective kinetic parameter ratios and
  positive quadratic root helper.

## Source correspondence

From `supp_arXiv_251031.tex`:
- Section 1.1 (lines 30--46): conservation laws and structural Theorem 5.3 consequences.
- Section 2.1.1 (lines 268--308): coordinate mass-action ODEs and effective parameter ratios
  $a, b, c$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2505_21900

attribute [local simp] ChemicalReactionNetwork.mem_complexes_source
/-! ### 1. Kinetic rates, networks, and mass-action ODEs (`d = 6` species) -/

/-- Kinetic rate constants `(k1, km1, k2, km2, k3, km3, k4, km4)` for the six-species
phosphorylation--dephosphorylation futile cycle (`0 = S`, `1 = P`, `2 = E`, `3 = F`, `4 = SE`,
`5 = PF`). For the unmodified network `km2 = 0` and `km4 = 0`; for the modified reversible
network all eight constants are strictly positive. -/
@[ext]
structure FutileCycleRates where
  /-- Rate constant `k₁` for `S + E → SE`. -/
  k1 : ℝ
  /-- Rate constant `k_{-1}` for `SE → S + E`. -/
  km1 : ℝ
  /-- Rate constant `k₂` for `SE → P + E`. -/
  k2 : ℝ
  /-- Rate constant `k_{-2}` for `P + E → SE` in the modified reversible network. -/
  km2 : ℝ
  /-- Rate constant `k₃` for `P + F → PF`. -/
  k3 : ℝ
  /-- Rate constant `k_{-3}` for `PF → P + F`. -/
  km3 : ℝ
  /-- Rate constant `k₄` for `PF → S + F`. -/
  k4 : ℝ
  /-- Rate constant `k_{-4}` for `S + F → PF` in the modified reversible network. -/
  km4 : ℝ

/-- Predicate asserting that all eight kinetic rate constants of `FutileCycleRates` are strictly
positive (the regime for the fully reversible modified futile cycle). -/
def FutileCycleRates.IsPositive (r : FutileCycleRates) : Prop :=
  0 < r.k1 ∧ 0 < r.km1 ∧ 0 < r.k2 ∧ 0 < r.km2 ∧ 0 < r.k3 ∧ 0 < r.km3 ∧ 0 < r.k4 ∧ 0 < r.km4

theorem FutileCycleRates.isPositive_def (r : FutileCycleRates) : r.IsPositive ↔
    0 < r.k1 ∧ 0 < r.km1 ∧ 0 < r.k2 ∧ 0 < r.km2 ∧ 0 < r.k3 ∧ 0 < r.km3 ∧ 0 < r.k4 ∧ 0 < r.km4 :=
  Iff.rfl

@[simp]
theorem FutileCycleRates.isPositive_iff (r : FutileCycleRates) : r.IsPositive ↔
    0 < r.k1 ∧ 0 < r.km1 ∧ 0 < r.k2 ∧ 0 < r.km2 ∧ 0 < r.k3 ∧ 0 < r.km3 ∧ 0 < r.k4 ∧ 0 < r.km4 :=
  Iff.rfl

/-- Predicate asserting that the six active rate constants of the unmodified futile cycle are
strictly positive and the two reverse catalytic rates `km2`, `km4` vanish. -/
def FutileCycleRates.IsPositiveUnmodified (r : FutileCycleRates) : Prop :=
  0 < r.k1 ∧ 0 < r.km1 ∧ 0 < r.k2 ∧ 0 < r.k3 ∧ 0 < r.km3 ∧ 0 < r.k4 ∧ r.km2 = 0 ∧ r.km4 = 0

theorem FutileCycleRates.isPositiveUnmodified_def (r : FutileCycleRates) :
    r.IsPositiveUnmodified ↔ 0 < r.k1 ∧ 0 < r.km1 ∧ 0 < r.k2 ∧ 0 < r.k3 ∧ 0 < r.km3 ∧
      0 < r.k4 ∧ r.km2 = 0 ∧ r.km4 = 0 := Iff.rfl

@[simp]
theorem FutileCycleRates.isPositiveUnmodified_iff (r : FutileCycleRates) :
    r.IsPositiveUnmodified ↔ 0 < r.k1 ∧ 0 < r.km1 ∧ 0 < r.k2 ∧ 0 < r.k3 ∧ 0 < r.km3 ∧
      0 < r.k4 ∧ r.km2 = 0 ∧ r.km4 = 0 := Iff.rfl

/-- Unit rate-constant witness (`1` for all eight rate constants). -/
def FutileCycleRates.unit : FutileCycleRates where
  k1 := 1; km1 := 1; k2 := 1; km2 := 1; k3 := 1; km3 := 1; k4 := 1; km4 := 1

theorem FutileCycleRates.unit_isPositive : FutileCycleRates.unit.IsPositive := by
  simp [FutileCycleRates.unit]

/-- Unit rate-constant witness for the unmodified network (`km2 = 0`, `km4 = 0`, all other rates
equal to `1`). -/
def FutileCycleRates.unitUnmodified : FutileCycleRates where
  k1 := 1; km1 := 1; k2 := 1; km2 := 0; k3 := 1; km3 := 1; k4 := 1; km4 := 0

theorem FutileCycleRates.unitUnmodified_isPositiveUnmodified :
    FutileCycleRates.unitUnmodified.IsPositiveUnmodified := by
  simp [FutileCycleRates.unitUnmodified]

private abbrev fcCplxSE : Fin 6 → ℕ := ![1, 0, 1, 0, 0, 0]
private abbrev fcCplxB1 : Fin 6 → ℕ := ![0, 0, 0, 0, 1, 0]
private abbrev fcCplxPE : Fin 6 → ℕ := ![0, 1, 1, 0, 0, 0]
private abbrev fcCplxPF : Fin 6 → ℕ := ![0, 1, 0, 1, 0, 0]
private abbrev fcCplxB2 : Fin 6 → ℕ := ![0, 0, 0, 0, 0, 1]
private abbrev fcCplxSF : Fin 6 → ℕ := ![1, 0, 0, 1, 0, 0]

private def fcUnmodifiedReactionList : List ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
  [(fcCplxSE, fcCplxB1), (fcCplxB1, fcCplxSE), (fcCplxB1, fcCplxPE),
   (fcCplxPF, fcCplxB2), (fcCplxB2, fcCplxPF), (fcCplxB2, fcCplxSF)]

private def fcModifiedReactionList : List ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
  (fcCplxPE, fcCplxB1) :: (fcCplxSF, fcCplxB2) :: fcUnmodifiedReactionList

private lemma fcUnmodifiedReactionList_nodup : fcUnmodifiedReactionList.Nodup := by decide
private lemma fcModifiedReactionList_nodup : fcModifiedReactionList.Nodup := by decide

/-- Unmodified six-reaction phosphorylation--dephosphorylation futile cycle network on six species
(`0 = S`, `1 = P`, `2 = E`, `3 = F`, `4 = SE`, `5 = PF`). -/
def futileCycleUnmodifiedCRN : ChemicalReactionNetwork 6 where
  complexes := {![1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0]}
  reactions := {(![1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0]),
    (![0, 0, 0, 0, 1, 0], ![1, 0, 1, 0, 0, 0]), (![0, 0, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0]),
    (![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1]), (![0, 0, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0]),
    (![0, 0, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0])}
  mem_complexes_source := by decide
  mem_complexes_target := by decide
  loopless := by decide

/-- Fully reversible eight-reaction phosphorylation--dephosphorylation futile cycle network adding
`P + E → SE` and `S + F → PF`. -/
def futileCycleModifiedCRN : ChemicalReactionNetwork 6 where
  complexes := {![1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0]}
  reactions := {(![0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0]),
    (![1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1]), (![1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0]),
    (![0, 0, 0, 0, 1, 0], ![1, 0, 1, 0, 0, 0]), (![0, 0, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0]),
    (![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1]), (![0, 0, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0]),
    (![0, 0, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0])}
  mem_complexes_source := by decide
  mem_complexes_target := by decide
  loopless := by decide

private lemma futileCycleUnmodifiedCRN_reactions_eq :
    futileCycleUnmodifiedCRN.reactions = fcUnmodifiedReactionList.toFinset := by decide

private lemma futileCycleModifiedCRN_reactions_eq :
    futileCycleModifiedCRN.reactions = fcModifiedReactionList.toFinset := by decide

/-- Mass-action rate-constant assignment on `futileCycleUnmodifiedCRN`. -/
def futileCycleUnmodifiedRates (r : FutileCycleRates) (e : (Fin 6 → ℕ) × (Fin 6 → ℕ)) : ℝ :=
  if e = (![1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0]) then r.k1
  else if e = (![0, 0, 0, 0, 1, 0], ![1, 0, 1, 0, 0, 0]) then r.km1
  else if e = (![0, 0, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0]) then r.k2
  else if e = (![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1]) then r.k3
  else if e = (![0, 0, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0]) then r.km3
  else if e = (![0, 0, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0]) then r.k4
  else 0

/-- Mass-action rate-constant assignment on `futileCycleModifiedCRN`. -/
def futileCycleModifiedRates (r : FutileCycleRates) (e : (Fin 6 → ℕ) × (Fin 6 → ℕ)) : ℝ :=
  if e = (![0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0]) then r.km2
  else if e = (![1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1]) then r.km4
  else futileCycleUnmodifiedRates r e

/-- Rational reaction system induced by the unmodified futile cycle mass-action network. -/
def futileCycleUnmodifiedSys (r : FutileCycleRates) : RationalReactionSystem 6 :=
  futileCycleUnmodifiedCRN.toRationalReactionSystem (futileCycleUnmodifiedRates r)

theorem futileCycleUnmodifiedSys_def (r : FutileCycleRates) : futileCycleUnmodifiedSys r =
    futileCycleUnmodifiedCRN.toRationalReactionSystem (futileCycleUnmodifiedRates r) := rfl

/-- Rational reaction system induced by the modified reversible futile cycle mass-action network. -/
def futileCycleModifiedSys (r : FutileCycleRates) : RationalReactionSystem 6 :=
  futileCycleModifiedCRN.toRationalReactionSystem (futileCycleModifiedRates r)

theorem futileCycleModifiedSys_def (r : FutileCycleRates) : futileCycleModifiedSys r =
    futileCycleModifiedCRN.toRationalReactionSystem (futileCycleModifiedRates r) := rfl

private lemma futileCycleUnmodifiedRates_eval (r : FutileCycleRates) :
    futileCycleUnmodifiedRates r (fcCplxSE, fcCplxB1) = r.k1 ∧
    futileCycleUnmodifiedRates r (fcCplxB1, fcCplxSE) = r.km1 ∧
    futileCycleUnmodifiedRates r (fcCplxB1, fcCplxPE) = r.k2 ∧
    futileCycleUnmodifiedRates r (fcCplxPF, fcCplxB2) = r.k3 ∧
    futileCycleUnmodifiedRates r (fcCplxB2, fcCplxPF) = r.km3 ∧
    futileCycleUnmodifiedRates r (fcCplxB2, fcCplxSF) = r.k4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [futileCycleUnmodifiedRates] <;>
    repeat (first | exact ite_eq_left rfl | rw [ite_eq_right (by decide)])

private lemma futileCycleUnmodifiedCRN_massActionRHS_apply
    (r : FutileCycleRates) (x : EuclideanSpace ℝ (Fin 6)) (j : Fin 6) :
    futileCycleUnmodifiedCRN.massActionRHS (futileCycleUnmodifiedRates r) x j =
      r.k1 * (x 0 * x 2) * ((fcCplxB1 j : ℝ) - fcCplxSE j) +
      r.km1 * x 4 * ((fcCplxSE j : ℝ) - fcCplxB1 j) +
      r.k2 * x 4 * ((fcCplxPE j : ℝ) - fcCplxB1 j) +
      r.k3 * (x 1 * x 3) * ((fcCplxB2 j : ℝ) - fcCplxPF j) +
      r.km3 * x 5 * ((fcCplxPF j : ℝ) - fcCplxB2 j) +
      r.k4 * x 5 * ((fcCplxSF j : ℝ) - fcCplxB2 j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := futileCycleUnmodifiedRates_eval r
  rw [ChemicalReactionNetwork.massActionRHS_apply, futileCycleUnmodifiedCRN_reactions_eq,
    List.sum_toFinset _ fcUnmodifiedReactionList_nodup]
  simp [fcUnmodifiedReactionList, h1, h2, h3, h4, h5, h6, monomialRate_def, Fin.prod_univ_six]
  ring

private lemma futileCycleModifiedCRN_massActionRHS_apply
    (r : FutileCycleRates) (x : EuclideanSpace ℝ (Fin 6)) (j : Fin 6) :
    futileCycleModifiedCRN.massActionRHS (futileCycleModifiedRates r) x j =
      r.km2 * (x 1 * x 2) * ((fcCplxB1 j : ℝ) - fcCplxPE j) +
      r.km4 * (x 0 * x 3) * ((fcCplxB2 j : ℝ) - fcCplxSF j) +
      futileCycleUnmodifiedCRN.massActionRHS (futileCycleUnmodifiedRates r) x j := by
  have h1 : futileCycleModifiedRates r (fcCplxPE, fcCplxB1) = r.km2 := ite_eq_left rfl
  have h2 : futileCycleModifiedRates r (fcCplxSF, fcCplxB2) = r.km4 := by
    rw [futileCycleModifiedRates, ite_eq_right (by decide), ite_eq_left rfl]
  have htail : ∀ e ∈ fcUnmodifiedReactionList,
      futileCycleModifiedRates r e = futileCycleUnmodifiedRates r e := by
    intro e he
    simp only [fcUnmodifiedReactionList, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (ite_eq_right (by decide)).trans (ite_eq_right (by decide))
  rw [ChemicalReactionNetwork.massActionRHS_apply, futileCycleModifiedCRN_reactions_eq,
    List.sum_toFinset _ fcModifiedReactionList_nodup, fcModifiedReactionList,
    List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, h1, h2,
    List.map_congr_left (fun e he ↦ by rw [htail e he]),
    ← List.sum_toFinset _ fcUnmodifiedReactionList_nodup, ← futileCycleUnmodifiedCRN_reactions_eq,
    ← ChemicalReactionNetwork.massActionRHS_apply]
  simp [monomialRate_def, Fin.prod_univ_six]; ring

/-- Explicit coordinate ODE formulas for the unmodified futile cycle mass-action vector field. -/
theorem futileCycleUnmodifiedCRN_massActionRHS_coords
    (r : FutileCycleRates) (x : EuclideanSpace ℝ (Fin 6)) :
    let rhs := futileCycleUnmodifiedCRN.massActionRHS (futileCycleUnmodifiedRates r) x
    rhs 0 = -r.k1 * x 0 * x 2 + r.km1 * x 4 + r.k4 * x 5 ∧
    rhs 1 = -r.k3 * x 1 * x 3 + r.km3 * x 5 + r.k2 * x 4 ∧
    rhs 2 = -r.k1 * x 0 * x 2 + (r.km1 + r.k2) * x 4 ∧
    rhs 3 = -r.k3 * x 1 * x 3 + (r.km3 + r.k4) * x 5 ∧
    rhs 4 = r.k1 * x 0 * x 2 - (r.km1 + r.k2) * x 4 ∧
    rhs 5 = r.k3 * x 1 * x 3 - (r.km3 + r.k4) * x 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [futileCycleUnmodifiedCRN_massActionRHS_apply]; simp; ring

/-- Explicit coordinate ODE formulas for the modified reversible futile cycle mass-action vector
field. -/
theorem futileCycleModifiedCRN_massActionRHS_coords
    (r : FutileCycleRates) (x : EuclideanSpace ℝ (Fin 6)) :
    let rhs := futileCycleModifiedCRN.massActionRHS (futileCycleModifiedRates r) x
    rhs 0 = -r.k1 * x 0 * x 2 + r.km1 * x 4 - r.km4 * x 0 * x 3 + r.k4 * x 5 ∧
    rhs 1 = -r.k3 * x 1 * x 3 + r.km3 * x 5 - r.km2 * x 1 * x 2 + r.k2 * x 4 ∧
    rhs 2 = -r.k1 * x 0 * x 2 - r.km2 * x 1 * x 2 + (r.km1 + r.k2) * x 4 ∧
    rhs 3 = -r.k3 * x 1 * x 3 - r.km4 * x 0 * x 3 + (r.km3 + r.k4) * x 5 ∧
    rhs 4 = r.k1 * x 0 * x 2 + r.km2 * x 1 * x 2 - (r.km1 + r.k2) * x 4 ∧
    rhs 5 = r.k3 * x 1 * x 3 + r.km4 * x 0 * x 3 - (r.km3 + r.k4) * x 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [futileCycleModifiedCRN_massActionRHS_apply, futileCycleUnmodifiedCRN_massActionRHS_apply]
      simp; ring

/-! ### 2. Conservation laws and structural Theorem 5.3 consequences -/

/-- Conservation-law vector `(1, 1, 0, 0, 1, 1)` for total substrate `T₁ = [S]+[P]+[SE]+[PF]`. -/
def futileAlpha1 : EuclideanSpace ℝ (Fin 6) :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![1, 1, 0, 0, 1, 1]

theorem futileAlpha1_def :
    futileAlpha1 = (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![1, 1, 0, 0, 1, 1] := rfl

@[simp]
theorem futileAlpha1_apply (k : Fin 6) :
    futileAlpha1 k = (![1, 1, 0, 0, 1, 1] : Fin 6 → ℝ) k := rfl

/-- Conservation-law vector `(0, 0, 1, 0, 1, 0)` for total kinase `T₂ = [E]+[SE]`. -/
def futileAlpha2 : EuclideanSpace ℝ (Fin 6) :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![0, 0, 1, 0, 1, 0]

theorem futileAlpha2_def :
    futileAlpha2 = (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![0, 0, 1, 0, 1, 0] := rfl

@[simp]
theorem futileAlpha2_apply (k : Fin 6) :
    futileAlpha2 k = (![0, 0, 1, 0, 1, 0] : Fin 6 → ℝ) k := rfl

/-- Conservation-law vector `(0, 0, 0, 1, 0, 1)` for total phosphatase `T₃ = [F]+[PF]`. -/
def futileAlpha3 : EuclideanSpace ℝ (Fin 6) :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![0, 0, 0, 1, 0, 1]

theorem futileAlpha3_def :
    futileAlpha3 = (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![0, 0, 0, 1, 0, 1] := rfl

@[simp]
theorem futileAlpha3_apply (k : Fin 6) :
    futileAlpha3 k = (![0, 0, 0, 1, 0, 1] : Fin 6 → ℝ) k := rfl

/-- Inner product with `futileAlpha1` equals total substrate concentration `x 0 + x 1 + x 4 + x 5`.
-/
theorem inner_futileAlpha1 (x : EuclideanSpace ℝ (Fin 6)) :
    ⟪futileAlpha1, x⟫_ℝ = x 0 + x 1 + x 4 + x 5 := by
  rw [PiLp.inner_apply, Fin.sum_univ_six]; simp [futileAlpha1_apply]

/-- Inner product with `futileAlpha2` equals total kinase concentration `x 2 + x 4`. -/
theorem inner_futileAlpha2 (x : EuclideanSpace ℝ (Fin 6)) :
    ⟪futileAlpha2, x⟫_ℝ = x 2 + x 4 := by
  rw [PiLp.inner_apply, Fin.sum_univ_six]; simp [futileAlpha2_apply]

/-- Inner product with `futileAlpha3` equals total phosphatase concentration `x 3 + x 5`. -/
theorem inner_futileAlpha3 (x : EuclideanSpace ℝ (Fin 6)) :
    ⟪futileAlpha3, x⟫_ℝ = x 3 + x 5 := by
  rw [PiLp.inner_apply, Fin.sum_univ_six]; simp [futileAlpha3_apply]

/-- The support of `futileAlpha1` is `{0, 1, 4, 5}` (`{S, P, SE, PF}`). -/
@[simp]
theorem conservationSupport_futileAlpha1 :
    conservationSupport futileAlpha1 = ({0, 1, 4, 5} : Finset (Fin 6)) := by
  ext k; fin_cases k <;> simp [mem_conservationSupport_iff]

/-- The support of `futileAlpha2` is `{2, 4}` (`{E, SE}`). -/
@[simp]
theorem conservationSupport_futileAlpha2 :
    conservationSupport futileAlpha2 = ({2, 4} : Finset (Fin 6)) := by
  ext k; fin_cases k <;> simp [mem_conservationSupport_iff]

/-- The support of `futileAlpha3` is `{3, 5}` (`{F, PF}`). -/
@[simp]
theorem conservationSupport_futileAlpha3 :
    conservationSupport futileAlpha3 = ({3, 5} : Finset (Fin 6)) := by
  ext k; fin_cases k <;> simp [mem_conservationSupport_iff]

private lemma futile_isPositiveConservationLaw_of_list
    {G : ChemicalReactionNetwork 6} (κ : (Fin 6 → ℕ) × (Fin 6 → ℕ) → ℝ)
    (hG : G.reactions ⊆ fcModifiedReactionList.toFinset)
    {α : EuclideanSpace ℝ (Fin 6)} (hnonneg : ∀ k : Fin 6, 0 ≤ α k) {k₀ : Fin 6}
    (hk₀ : α k₀ ≠ 0) (horth : ∀ e ∈ fcModifiedReactionList, ⟪α, reactionVector e⟫_ℝ = 0) :
    (G.toRationalReactionSystem κ).IsPositiveConservationLaw α := by
  rw [RationalReactionSystem.isPositiveConservationLaw_iff,
    ChemicalReactionNetwork.isConservationLaw_toRationalReactionSystem_iff]
  refine ⟨fun e he ↦ horth e (List.mem_toFinset.mp (hG he)), hnonneg, fun hzero ↦ hk₀ ?_⟩
  simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v k₀) hzero

private lemma futileUnmodified_reactions_sub :
    futileCycleUnmodifiedCRN.reactions ⊆ fcModifiedReactionList.toFinset := by
  intro e he; rw [futileCycleUnmodifiedCRN_reactions_eq, List.mem_toFinset] at he
  rw [List.mem_toFinset]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)

private lemma futileModified_reactions_sub :
    futileCycleModifiedCRN.reactions ⊆ fcModifiedReactionList.toFinset := by
  rw [futileCycleModifiedCRN_reactions_eq]

private lemma futileAlpha1_orth :
    ∀ e ∈ fcModifiedReactionList, ⟪futileAlpha1, reactionVector e⟫_ℝ = 0 := by
  intro e he
  simp only [fcModifiedReactionList, fcUnmodifiedReactionList, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [inner_futileAlpha1, reactionVector_apply]

private lemma futileAlpha2_orth :
    ∀ e ∈ fcModifiedReactionList, ⟪futileAlpha2, reactionVector e⟫_ℝ = 0 := by
  intro e he
  simp only [fcModifiedReactionList, fcUnmodifiedReactionList, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [inner_futileAlpha2, reactionVector_apply]

private lemma futileAlpha3_orth :
    ∀ e ∈ fcModifiedReactionList, ⟪futileAlpha3, reactionVector e⟫_ℝ = 0 := by
  intro e he
  simp only [fcModifiedReactionList, fcUnmodifiedReactionList, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [inner_futileAlpha3, reactionVector_apply]

/-- `futileAlpha1` is a positive conservation law of `futileCycleUnmodifiedSys r`. -/
theorem futileCycleUnmodifiedSys_isPositiveConservationLaw_1 (r : FutileCycleRates) :
    (futileCycleUnmodifiedSys r).IsPositiveConservationLaw futileAlpha1 :=
  futile_isPositiveConservationLaw_of_list (futileCycleUnmodifiedRates r)
    futileUnmodified_reactions_sub (fun k ↦ by fin_cases k <;> simp) (k₀ := 0) (by simp)
    futileAlpha1_orth

/-- `futileAlpha2` is a positive conservation law of `futileCycleUnmodifiedSys r`. -/
theorem futileCycleUnmodifiedSys_isPositiveConservationLaw_2 (r : FutileCycleRates) :
    (futileCycleUnmodifiedSys r).IsPositiveConservationLaw futileAlpha2 :=
  futile_isPositiveConservationLaw_of_list (futileCycleUnmodifiedRates r)
    futileUnmodified_reactions_sub (fun k ↦ by fin_cases k <;> simp) (k₀ := 2) (by simp)
    futileAlpha2_orth

/-- `futileAlpha3` is a positive conservation law of `futileCycleUnmodifiedSys r`. -/
theorem futileCycleUnmodifiedSys_isPositiveConservationLaw_3 (r : FutileCycleRates) :
    (futileCycleUnmodifiedSys r).IsPositiveConservationLaw futileAlpha3 :=
  futile_isPositiveConservationLaw_of_list (futileCycleUnmodifiedRates r)
    futileUnmodified_reactions_sub (fun k ↦ by fin_cases k <;> simp) (k₀ := 3) (by simp)
    futileAlpha3_orth

/-- `futileAlpha1` is a positive conservation law of `futileCycleModifiedSys r`. -/
theorem futileCycleModifiedSys_isPositiveConservationLaw_1 (r : FutileCycleRates) :
    (futileCycleModifiedSys r).IsPositiveConservationLaw futileAlpha1 :=
  futile_isPositiveConservationLaw_of_list (futileCycleModifiedRates r)
    futileModified_reactions_sub (fun k ↦ by fin_cases k <;> simp) (k₀ := 0) (by simp)
    futileAlpha1_orth

/-- `futileAlpha2` is a positive conservation law of `futileCycleModifiedSys r`. -/
theorem futileCycleModifiedSys_isPositiveConservationLaw_2 (r : FutileCycleRates) :
    (futileCycleModifiedSys r).IsPositiveConservationLaw futileAlpha2 :=
  futile_isPositiveConservationLaw_of_list (futileCycleModifiedRates r)
    futileModified_reactions_sub (fun k ↦ by fin_cases k <;> simp) (k₀ := 2) (by simp)
    futileAlpha2_orth

/-- `futileAlpha3` is a positive conservation law of `futileCycleModifiedSys r`. -/
theorem futileCycleModifiedSys_isPositiveConservationLaw_3 (r : FutileCycleRates) :
    (futileCycleModifiedSys r).IsPositiveConservationLaw futileAlpha3 :=
  futile_isPositiveConservationLaw_of_list (futileCycleModifiedRates r)
    futileModified_reactions_sub (fun k ↦ by fin_cases k <;> simp) (k₀ := 3) (by simp)
    futileAlpha3_orth

private lemma futile_mem_stoichiometricSubspace_of_inner_eq_zero
    {z : EuclideanSpace ℝ (Fin 6)} (h1 : ⟪futileAlpha1, z⟫_ℝ = 0)
    (h2 : ⟪futileAlpha2, z⟫_ℝ = 0) (h3 : ⟪futileAlpha3, z⟫_ℝ = 0) :
    z ∈ futileCycleUnmodifiedCRN.stoichiometricSubspace := by
  rw [inner_futileAlpha1] at h1; rw [inner_futileAlpha2] at h2; rw [inner_futileAlpha3] at h3
  have hz_eq : z = (-z 0) • reactionVector (fcCplxSE, fcCplxB1) +
      (-z 0 - z 4) • reactionVector (fcCplxB1, fcCplxPE) +
      z 5 • reactionVector (fcCplxPF, fcCplxB2) := by
    ext k; fin_cases k <;> simp [reactionVector_apply] <;> linarith
  rw [hz_eq]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _
      (futileCycleUnmodifiedCRN.reactionVector_mem_stoichiometricSubspace (by decide)))
    (Submodule.smul_mem _ _
      (futileCycleUnmodifiedCRN.reactionVector_mem_stoichiometricSubspace (by decide))))
    (Submodule.smul_mem _ _
      (futileCycleUnmodifiedCRN.reactionVector_mem_stoichiometricSubspace (by decide)))

/-- Stoichiometric compatibility classes of `futileCycleUnmodifiedSys r` are level sets of the
three conservation laws `futileAlpha1`, `futileAlpha2`, `futileAlpha3`. -/
theorem futileCycleUnmodified_mem_stoichiometricCompatibilityClass_iff
    (r : FutileCycleRates) (x₀ x : EuclideanSpace ℝ (Fin 6)) :
    x ∈ (futileCycleUnmodifiedSys r).stoichiometricCompatibilityClass x₀ ↔
      ⟪futileAlpha1, x⟫_ℝ = ⟪futileAlpha1, x₀⟫_ℝ ∧
      ⟪futileAlpha2, x⟫_ℝ = ⟪futileAlpha2, x₀⟫_ℝ ∧
      ⟪futileAlpha3, x⟫_ℝ = ⟪futileAlpha3, x₀⟫_ℝ := by
  refine ⟨fun hx ↦
    ⟨inner_eq_of_mem_stoichiometricCompatibilityClass
      (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r).1 hx,
     inner_eq_of_mem_stoichiometricCompatibilityClass
      (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r).1 hx,
     inner_eq_of_mem_stoichiometricCompatibilityClass
      (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r).1 hx⟩,
    fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  rw [futileCycleUnmodifiedSys_def,
    ChemicalReactionNetwork.toRationalReactionSystem_stoichiometricCompatibilityClass,
    ChemicalReactionNetwork.mem_stoichiometricCompatibilityClass_iff]
  exact futile_mem_stoichiometricSubspace_of_inner_eq_zero
    (by rw [inner_sub_right, h1, sub_self]) (by rw [inner_sub_right, h2, sub_self])
    (by rw [inner_sub_right, h3, sub_self])

/-- Stoichiometric compatibility classes of `futileCycleModifiedSys r` are level sets of the
three conservation laws `futileAlpha1`, `futileAlpha2`, `futileAlpha3`. -/
theorem futileCycleModified_mem_stoichiometricCompatibilityClass_iff
    (r : FutileCycleRates) (x₀ x : EuclideanSpace ℝ (Fin 6)) :
    x ∈ (futileCycleModifiedSys r).stoichiometricCompatibilityClass x₀ ↔
      ⟪futileAlpha1, x⟫_ℝ = ⟪futileAlpha1, x₀⟫_ℝ ∧
      ⟪futileAlpha2, x⟫_ℝ = ⟪futileAlpha2, x₀⟫_ℝ ∧
      ⟪futileAlpha3, x⟫_ℝ = ⟪futileAlpha3, x₀⟫_ℝ := by
  refine ⟨fun hx ↦
    ⟨inner_eq_of_mem_stoichiometricCompatibilityClass
      (futileCycleModifiedSys_isPositiveConservationLaw_1 r).1 hx,
     inner_eq_of_mem_stoichiometricCompatibilityClass
      (futileCycleModifiedSys_isPositiveConservationLaw_2 r).1 hx,
     inner_eq_of_mem_stoichiometricCompatibilityClass
      (futileCycleModifiedSys_isPositiveConservationLaw_3 r).1 hx⟩,
    fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  rw [futileCycleModifiedSys_def,
    ChemicalReactionNetwork.toRationalReactionSystem_stoichiometricCompatibilityClass,
    ChemicalReactionNetwork.mem_stoichiometricCompatibilityClass_iff]
  have hsub : futileCycleUnmodifiedCRN.stoichiometricSubspace ≤
      futileCycleModifiedCRN.stoichiometricSubspace := by
    rw [ChemicalReactionNetwork.stoichiometricSubspace_def,
      ChemicalReactionNetwork.stoichiometricSubspace_def]
    exact Submodule.span_mono (Set.image_mono fun e he ↦ futileUnmodified_reactions_sub he)
  exact hsub (futile_mem_stoichiometricSubspace_of_inner_eq_zero
    (by rw [inner_sub_right, h1, sub_self]) (by rw [inner_sub_right, h2, sub_self])
    (by rw [inner_sub_right, h3, sub_self]))

private lemma futile_exists_admitsAACRAt_of_law
    (sys : RationalReactionSystem 6) (α : EuclideanSpace ℝ (Fin 6))
    (hα : sys.IsPositiveConservationLaw α) {S : Finset (Fin 6)}
    (hS : conservationSupport α = S) {i : Fin 6} (hi : i ∉ S)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : ∀ k, 0 < x₀ k)
    (hdose : sys.HasWellDefinedDoseResponseAt i x₀) :
    ∃ j ∈ S, sys.AdmitsAACRAt i j x₀ := by
  simpa [hS] using exists_admitsAACRAt_of_positiveConservationLaw sys i x₀ hx₀ hdose α hα (hS ▸ hi)

/-- Structural consequence for `futileCycleUnmodifiedSys`: for input `i ∈ {E, F}` (`{2, 3}`),
at least one species in `Σ_{T₁} = {S, P, SE, PF}` (`{0, 1, 4, 5}`) admits aACR with respect to
`i`. -/
theorem futileCycleUnmodified_exists_admitsAACRAt_T1 (r : FutileCycleRates)
    {i : Fin 6} (hi : i ∈ ({2, 3} : Finset (Fin 6))) {x₀ : EuclideanSpace ℝ (Fin 6)}
    (hx₀ : ∀ k, 0 < x₀ k)
    (hdose : (futileCycleUnmodifiedSys r).HasWellDefinedDoseResponseAt i x₀) :
    ∃ j ∈ ({0, 1, 4, 5} : Finset (Fin 6)), (futileCycleUnmodifiedSys r).AdmitsAACRAt i j x₀ :=
  futile_exists_admitsAACRAt_of_law (futileCycleUnmodifiedSys r) futileAlpha1
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_1 r) conservationSupport_futileAlpha1
    (by fin_cases i <;> simp_all) hx₀ hdose

/-- Structural consequence for `futileCycleUnmodifiedSys`: for input `i ∈ {S, P, F, PF}`
(`{0, 1, 3, 5}`), at least one species in `Σ_{T₂} = {E, SE}` (`{2, 4}`) admits aACR with
respect to `i`. -/
theorem futileCycleUnmodified_exists_admitsAACRAt_T2 (r : FutileCycleRates)
    {i : Fin 6} (hi : i ∈ ({0, 1, 3, 5} : Finset (Fin 6))) {x₀ : EuclideanSpace ℝ (Fin 6)}
    (hx₀ : ∀ k, 0 < x₀ k)
    (hdose : (futileCycleUnmodifiedSys r).HasWellDefinedDoseResponseAt i x₀) :
    ∃ j ∈ ({2, 4} : Finset (Fin 6)), (futileCycleUnmodifiedSys r).AdmitsAACRAt i j x₀ :=
  futile_exists_admitsAACRAt_of_law (futileCycleUnmodifiedSys r) futileAlpha2
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_2 r) conservationSupport_futileAlpha2
    (by fin_cases i <;> simp_all) hx₀ hdose

/-- Structural consequence for `futileCycleUnmodifiedSys`: for input `i ∈ {S, P, E, SE}`
(`{0, 1, 2, 4}`), at least one species in `Σ_{T₃} = {F, PF}` (`{3, 5}`) admits aACR with
respect to `i`. -/
theorem futileCycleUnmodified_exists_admitsAACRAt_T3 (r : FutileCycleRates)
    {i : Fin 6} (hi : i ∈ ({0, 1, 2, 4} : Finset (Fin 6))) {x₀ : EuclideanSpace ℝ (Fin 6)}
    (hx₀ : ∀ k, 0 < x₀ k)
    (hdose : (futileCycleUnmodifiedSys r).HasWellDefinedDoseResponseAt i x₀) :
    ∃ j ∈ ({3, 5} : Finset (Fin 6)), (futileCycleUnmodifiedSys r).AdmitsAACRAt i j x₀ :=
  futile_exists_admitsAACRAt_of_law (futileCycleUnmodifiedSys r) futileAlpha3
    (futileCycleUnmodifiedSys_isPositiveConservationLaw_3 r) conservationSupport_futileAlpha3
    (by fin_cases i <;> simp_all) hx₀ hdose

/-- Structural consequence for `futileCycleModifiedSys`: for input `i ∈ {E, F}` (`{2, 3}`),
at least one species in `Σ_{T₁} = {S, P, SE, PF}` (`{0, 1, 4, 5}`) admits aACR with respect to
`i`. -/
theorem futileCycleModified_exists_admitsAACRAt_T1 (r : FutileCycleRates)
    {i : Fin 6} (hi : i ∈ ({2, 3} : Finset (Fin 6))) {x₀ : EuclideanSpace ℝ (Fin 6)}
    (hx₀ : ∀ k, 0 < x₀ k) (hdose : (futileCycleModifiedSys r).HasWellDefinedDoseResponseAt i x₀) :
    ∃ j ∈ ({0, 1, 4, 5} : Finset (Fin 6)), (futileCycleModifiedSys r).AdmitsAACRAt i j x₀ :=
  futile_exists_admitsAACRAt_of_law (futileCycleModifiedSys r) futileAlpha1
    (futileCycleModifiedSys_isPositiveConservationLaw_1 r) conservationSupport_futileAlpha1
    (by fin_cases i <;> simp_all) hx₀ hdose

/-- Structural consequence for `futileCycleModifiedSys`: for input `i ∈ {S, P, F, PF}`
(`{0, 1, 3, 5}`), at least one species in `Σ_{T₂} = {E, SE}` (`{2, 4}`) admits aACR with
respect to `i`. -/
theorem futileCycleModified_exists_admitsAACRAt_T2 (r : FutileCycleRates)
    {i : Fin 6} (hi : i ∈ ({0, 1, 3, 5} : Finset (Fin 6))) {x₀ : EuclideanSpace ℝ (Fin 6)}
    (hx₀ : ∀ k, 0 < x₀ k) (hdose : (futileCycleModifiedSys r).HasWellDefinedDoseResponseAt i x₀) :
    ∃ j ∈ ({2, 4} : Finset (Fin 6)), (futileCycleModifiedSys r).AdmitsAACRAt i j x₀ :=
  futile_exists_admitsAACRAt_of_law (futileCycleModifiedSys r) futileAlpha2
    (futileCycleModifiedSys_isPositiveConservationLaw_2 r) conservationSupport_futileAlpha2
    (by fin_cases i <;> simp_all) hx₀ hdose

/-- Structural consequence for `futileCycleModifiedSys`: for input `i ∈ {S, P, E, SE}`
(`{0, 1, 2, 4}`), at least one species in `Σ_{T₃} = {F, PF}` (`{3, 5}`) admits aACR with
respect to `i`. -/
theorem futileCycleModified_exists_admitsAACRAt_T3 (r : FutileCycleRates)
    {i : Fin 6} (hi : i ∈ ({0, 1, 2, 4} : Finset (Fin 6))) {x₀ : EuclideanSpace ℝ (Fin 6)}
    (hx₀ : ∀ k, 0 < x₀ k) (hdose : (futileCycleModifiedSys r).HasWellDefinedDoseResponseAt i x₀) :
    ∃ j ∈ ({3, 5} : Finset (Fin 6)), (futileCycleModifiedSys r).AdmitsAACRAt i j x₀ :=
  futile_exists_admitsAACRAt_of_law (futileCycleModifiedSys r) futileAlpha3
    (futileCycleModifiedSys_isPositiveConservationLaw_3 r) conservationSupport_futileAlpha3
    (by fin_cases i <;> simp_all) hx₀ hdose

/-! ### 3. Effective parameter ratios and quadratic helper -/

/-- Effective Michaelis--Menten affinity ratio `a = k1 / (km1 + k2)` for kinase binding. -/
def futileA (r : FutileCycleRates) : ℝ := r.k1 / (r.km1 + r.k2)
theorem futileA_def (r : FutileCycleRates) : futileA r = r.k1 / (r.km1 + r.k2) := rfl

/-- Effective Michaelis--Menten affinity ratio `b = k3 / (km3 + k4)` for phosphatase binding. -/
def futileB (r : FutileCycleRates) : ℝ := r.k3 / (r.km3 + r.k4)
theorem futileB_def (r : FutileCycleRates) : futileB r = r.k3 / (r.km3 + r.k4) := rfl

/-- Catalytic turnover ratio `c = k2 / k4` between kinase and phosphatase steps. -/
def futileC (r : FutileCycleRates) : ℝ := r.k2 / r.k4
theorem futileC_def (r : FutileCycleRates) : futileC r = r.k2 / r.k4 := rfl

/-- Positive root `2 * C / (B + sqrt (B ^ 2 + 4 * A * C))` of `A * x ^ 2 + B * x - C = 0`. -/
def futilePosQuadRoot (A B C : ℝ) : ℝ := 2 * C / (B + Real.sqrt (B ^ 2 + 4 * A * C))

theorem futilePosQuadRoot_def (A B C : ℝ) :
    futilePosQuadRoot A B C = 2 * C / (B + Real.sqrt (B ^ 2 + 4 * A * C)) := rfl

theorem futilePosQuadRoot_den_pos {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (B : ℝ) :
    0 < B + Real.sqrt (B ^ 2 + 4 * A * C) := by
  have hsqrt_lt : |B| < Real.sqrt (B ^ 2 + 4 * A * C) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg B) (by linarith [mul_pos hA hC])
  linarith [neg_le_abs B]

theorem futilePosQuadRoot_pos {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (B : ℝ) :
    0 < futilePosQuadRoot A B C :=
  div_pos (mul_pos zero_lt_two hC) (futilePosQuadRoot_den_pos hA hC B)

theorem futilePosQuadRoot_eq_sub {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (B : ℝ) :
    futilePosQuadRoot A B C = (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := by
  have hden := (futilePosQuadRoot_den_pos hA hC B).ne'
  set s := Real.sqrt (B ^ 2 + 4 * A * C)
  have hsq : s ^ 2 = B ^ 2 + 4 * A * C := Real.sq_sqrt (by positivity)
  rw [futilePosQuadRoot_def, div_eq_div_iff hden (by positivity)]
  linear_combination -hsq

theorem futilePosQuadRoot_eq_zero {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (B : ℝ) :
    A * (futilePosQuadRoot A B C) ^ 2 + B * (futilePosQuadRoot A B C) - C = 0 := by
  rw [futilePosQuadRoot_eq_sub hA hC B]
  set s := Real.sqrt (B ^ 2 + 4 * A * C)
  have hsq : s ^ 2 = B ^ 2 + 4 * A * C := Real.sq_sqrt (by positivity)
  field_simp; linear_combination hsq

theorem futilePosQuadRoot_unique {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (B p : ℝ)
    (hp : 0 < p) (hroot : A * p ^ 2 + B * p - C = 0) : p = futilePosQuadRoot A B C := by
  set q := futilePosQuadRoot A B C
  have hden := futilePosQuadRoot_den_pos hA hC B
  have hAq : A * q = (-B + Real.sqrt (B ^ 2 + 4 * A * C)) / 2 := by
    dsimp [q]; rw [futilePosQuadRoot_eq_sub hA hC B]; field_simp
  have hsum_pos : 0 < A * (p + q) + B := by
    have hp_pos := mul_pos hA hp
    linarith
  have hfac : (p - q) * (A * (p + q) + B) = 0 := by
    linear_combination hroot - futilePosQuadRoot_eq_zero hA hC B
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_pos.ne')

end Papers.arxiv_2505_21900
