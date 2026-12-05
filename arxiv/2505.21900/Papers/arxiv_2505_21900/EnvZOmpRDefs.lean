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

import Mathlib.Tactic.FinCases

/-!
# E. coli EnvZ-OmpR Osmoregulation System: Networks, Conservation Laws, and Constants

This module defines the seven-species *E. coli* EnvZ--OmpR osmoregulation mass-action networks
(unmodified 9-reaction and reversible-modification 10-reaction systems), their kinetic rate-constant
parameters, conserved quantities $T_1$ and $T_2$, compatibility-class characterizations, structural
aACR corollaries, and steady-state parameter ratios from Hong, Rojas La Luz, and Craciun,
*Asymptotic Robustness in Biochemical Systems* (`arXiv:2505.21900`), under standard Lean axioms.

## Main declarations

- `EnvZRates`, `EnvZRates.IsPositive`, `EnvZRates.IsPositiveUnmodified`, `EnvZRates.unit`,
  `EnvZRates.benchmark`: kinetic rate constants
  $(k_1, k_{-1}, k_2, k_{-2}, k_3, k_{-3}, k_4, k_5, k_{-5}, k_6)$ for
  $(X, XT, X_\mathrm{P}, Y, Y_\mathrm{P}, X_\mathrm{P}Y, XTY_\mathrm{P})$ indexed by `Fin 7`.
- `envZUnmodifiedCRN`, `envZModifiedCRN`, `envZUnmodifiedRate`, `envZModifiedRate`,
  `envZUnmodifiedSys`, `envZModifiedSys`, `envZUnmodifiedCRN_massActionRHS_coords`,
  `envZModifiedCRN_massActionRHS_coords`: reaction networks, rational reaction systems, and
  explicit coordinate mass-action ODEs.
- `envZAlphaX`, `envZAlphaY`, `envZUnmodifiedSys_isPositiveConservationLaw_X`,
  `envZUnmodifiedSys_isPositiveConservationLaw_Y`, `envZModifiedSys_isPositiveConservationLaw_X`,
  `envZModifiedSys_isPositiveConservationLaw_Y`: positive conservation laws $T_1, T_2$, exact
  compatibility-class descriptions, and structural aACR corollaries.
- `envZc`, `envZd`, `envZa`, `envZb`: steady-state algebraic constants for the unmodified
  EnvZ--OmpR network.

## Source correspondence

- `main_arXiv_251031.tex`: Section 4.2 (`\label{fig:biochem-example}`, Fig. 3), Section 5.3
  (Example 5.9, lines 562--579), Section 5.4 (`\label{ex:analysis-biochem-unmod}`, Example 5.10,
  lines 586--640).
- `supp_arXiv_251031.tex`: Section 2.1 (lines 51--77).

## Formalization Notes

- `main_arXiv_251031.tex:588-596` misprints several rate-constant subscripts in the displayed
  ODEs; `envZUnmodifiedCRN` and `envZModifiedCRN` encode the network of Fig. 3a,d matching the
  steady-state variety formulas (lines 615--621). See `Errata.lean`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_2505_21900

attribute [local simp] ChemicalReactionNetwork.mem_complexes_source
/-! ### 1. Rate constants and network construction (`d = 7` species) -/

/-- Kinetic rate constants `(k1, km1, k2, km2, k3, km3, k4, k5, km5, k6)` for the seven-species
*E. coli* EnvZ--OmpR network (`0`: `X`, `1`: `XT`, `2`: `X_P`, `3`: `Y`, `4`: `Y_P`, `5`: `X_PY`,
`6`: `XTY_P`). -/
@[ext]
structure EnvZRates where
  /-- Rate constant `k₁` for `X → XT`. -/
  k1 : ℝ
  /-- Rate constant `k_{-1}` for `XT → X`. -/
  km1 : ℝ
  /-- Rate constant `k₂` for `XT → X_P`. -/
  k2 : ℝ
  /-- Rate constant `k_{-2}` for the reverse reaction `X_P → XT` in the modified network. -/
  km2 : ℝ
  /-- Rate constant `k₃` for `X_P + Y → X_PY`. -/
  k3 : ℝ
  /-- Rate constant `k_{-3}` for `X_PY → X_P + Y`. -/
  km3 : ℝ
  /-- Rate constant `k₄` for `X_PY → X + Y_P`. -/
  k4 : ℝ
  /-- Rate constant `k₅` for `XT + Y_P → XTY_P`. -/
  k5 : ℝ
  /-- Rate constant `k_{-5}` for `XTY_P → XT + Y_P`. -/
  km5 : ℝ
  /-- Rate constant `k₆` for `XTY_P → XT + Y`. -/
  k6 : ℝ

/-- Predicate asserting that all ten kinetic rate constants of `EnvZRates` are strictly positive. -/
def EnvZRates.IsPositive (r : EnvZRates) : Prop :=
  0 < r.k1 ∧ 0 < r.km1 ∧ 0 < r.k2 ∧ 0 < r.km2 ∧ 0 < r.k3 ∧
    0 < r.km3 ∧ 0 < r.k4 ∧ 0 < r.k5 ∧ 0 < r.km5 ∧ 0 < r.k6

theorem EnvZRates.isPositive_def (r : EnvZRates) :
    r.IsPositive ↔ 0 < r.k1 ∧ 0 < r.km1 ∧ 0 < r.k2 ∧ 0 < r.km2 ∧ 0 < r.k3 ∧
      0 < r.km3 ∧ 0 < r.k4 ∧ 0 < r.k5 ∧ 0 < r.km5 ∧ 0 < r.k6 := Iff.rfl

theorem EnvZRates.isPositive_iff (r : EnvZRates) :
    r.IsPositive ↔ 0 < r.k1 ∧ 0 < r.km1 ∧ 0 < r.k2 ∧ 0 < r.km2 ∧ 0 < r.k3 ∧
      0 < r.km3 ∧ 0 < r.k4 ∧ 0 < r.k5 ∧ 0 < r.km5 ∧ 0 < r.k6 := Iff.rfl

/-- Predicate asserting that all nine active rate constants of `envZUnmodifiedCRN` are positive. -/
def EnvZRates.IsPositiveUnmodified (r : EnvZRates) : Prop :=
  0 < r.k1 ∧ 0 < r.km1 ∧ 0 < r.k2 ∧ 0 < r.k3 ∧ 0 < r.km3 ∧
    0 < r.k4 ∧ 0 < r.k5 ∧ 0 < r.km5 ∧ 0 < r.k6

theorem EnvZRates.isPositiveUnmodified_def (r : EnvZRates) :
    r.IsPositiveUnmodified ↔ 0 < r.k1 ∧ 0 < r.km1 ∧ 0 < r.k2 ∧ 0 < r.k3 ∧ 0 < r.km3 ∧
      0 < r.k4 ∧ 0 < r.k5 ∧ 0 < r.km5 ∧ 0 < r.k6 := Iff.rfl

theorem EnvZRates.isPositiveUnmodified_iff (r : EnvZRates) :
    r.IsPositiveUnmodified ↔ 0 < r.k1 ∧ 0 < r.km1 ∧ 0 < r.k2 ∧ 0 < r.k3 ∧ 0 < r.km3 ∧
      0 < r.k4 ∧ 0 < r.k5 ∧ 0 < r.km5 ∧ 0 < r.k6 := Iff.rfl

theorem EnvZRates.IsPositive.isPositiveUnmodified {r : EnvZRates} (hr : r.IsPositive) :
    r.IsPositiveUnmodified :=
  ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2⟩

/-- Unit rate-constant witness (`1` for all ten rate constants). -/
def EnvZRates.unit : EnvZRates := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

theorem EnvZRates.unit_isPositive : EnvZRates.unit.IsPositive := by
  simp [EnvZRates.isPositive_iff, EnvZRates.unit]

/-- Benchmark rate constants with `k₂ = 2` and all other rates equal to `1`. -/
def EnvZRates.benchmark : EnvZRates := ⟨1, 1, 2, 1, 1, 1, 1, 1, 1, 1⟩

theorem EnvZRates.benchmark_isPositive : EnvZRates.benchmark.IsPositive := by
  simp [EnvZRates.isPositive_iff, EnvZRates.benchmark]

/-- Unmodified nine-reaction *E. coli* EnvZ--OmpR chemical reaction network on seven species. -/
def envZUnmodifiedCRN : ChemicalReactionNetwork 7 where
  complexes :=
    {![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
     ![0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0],
     ![0, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0, 0]}
  reactions :=
    {(![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0]),
     (![0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0]),
     (![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0]),
     (![0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0]),
     (![0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 1, 0, 0, 0]),
     (![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0]),
     (![0, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1]),
     (![0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0, 0]),
     (![0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0, 0])}
  mem_complexes_source := by decide
  mem_complexes_target := by decide
  loopless := by decide

/-- Modified ten-reaction *E. coli* EnvZ--OmpR chemical reaction network adding `X_P → XT`. -/
def envZModifiedCRN : ChemicalReactionNetwork 7 where
  complexes :=
    {![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0],
     ![0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0],
     ![0, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0, 0]}
  reactions :=
    {(![0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0]),
     (![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0]),
     (![0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0]),
     (![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0]),
     (![0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0]),
     (![0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 1, 0, 0, 0]),
     (![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0]),
     (![0, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1]),
     (![0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0, 0]),
     (![0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0, 0])}
  mem_complexes_source := by decide
  mem_complexes_target := by decide
  loopless := by decide

/-- Rate-constant assignment on `envZUnmodifiedCRN`. -/
def envZUnmodifiedRate (r : EnvZRates) (e : (Fin 7 → ℕ) × (Fin 7 → ℕ)) : ℝ :=
  if e = (![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0]) then r.k1
  else if e = (![0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0]) then r.km1
  else if e = (![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0]) then r.k2
  else if e = (![0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0]) then r.k3
  else if e = (![0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 1, 0, 0, 0]) then r.km3
  else if e = (![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0]) then r.k4
  else if e = (![0, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1]) then r.k5
  else if e = (![0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0, 0]) then r.km5
  else if e = (![0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0, 0]) then r.k6
  else 0

/-- Rate-constant assignment on `envZModifiedCRN` (assigning `r.km2` to `X_P → XT`). -/
def envZModifiedRate (r : EnvZRates) (e : (Fin 7 → ℕ) × (Fin 7 → ℕ)) : ℝ :=
  if e = (![0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0]) then r.km2 else envZUnmodifiedRate r e

/-- Rational reaction system induced by the unmodified EnvZ--OmpR mass-action network. -/
def envZUnmodifiedSys (r : EnvZRates) : RationalReactionSystem 7 :=
  envZUnmodifiedCRN.toRationalReactionSystem (envZUnmodifiedRate r)

theorem envZUnmodifiedSys_def (r : EnvZRates) :
    envZUnmodifiedSys r = envZUnmodifiedCRN.toRationalReactionSystem (envZUnmodifiedRate r) := rfl

/-- Rational reaction system induced by the modified EnvZ--OmpR mass-action network. -/
def envZModifiedSys (r : EnvZRates) : RationalReactionSystem 7 :=
  envZModifiedCRN.toRationalReactionSystem (envZModifiedRate r)

theorem envZModifiedSys_def (r : EnvZRates) :
    envZModifiedSys r = envZModifiedCRN.toRationalReactionSystem (envZModifiedRate r) := rfl

private abbrev envZCplxX : Fin 7 → ℕ := ![1, 0, 0, 0, 0, 0, 0]
private abbrev envZCplxXT : Fin 7 → ℕ := ![0, 1, 0, 0, 0, 0, 0]
private abbrev envZCplxXP : Fin 7 → ℕ := ![0, 0, 1, 0, 0, 0, 0]
private abbrev envZCplxXPY : Fin 7 → ℕ := ![0, 0, 1, 1, 0, 0, 0]
private abbrev envZCplxXPYb : Fin 7 → ℕ := ![0, 0, 0, 0, 0, 1, 0]
private abbrev envZCplxXYP : Fin 7 → ℕ := ![1, 0, 0, 0, 1, 0, 0]
private abbrev envZCplxXTYP : Fin 7 → ℕ := ![0, 1, 0, 0, 1, 0, 0]
private abbrev envZCplxXTYPb : Fin 7 → ℕ := ![0, 0, 0, 0, 0, 0, 1]
private abbrev envZCplxXTY : Fin 7 → ℕ := ![0, 1, 0, 1, 0, 0, 0]

private def envZUnmodifiedReactionList : List ((Fin 7 → ℕ) × (Fin 7 → ℕ)) :=
  [(envZCplxX, envZCplxXT), (envZCplxXT, envZCplxX), (envZCplxXT, envZCplxXP),
   (envZCplxXPY, envZCplxXPYb), (envZCplxXPYb, envZCplxXPY), (envZCplxXPYb, envZCplxXYP),
   (envZCplxXTYP, envZCplxXTYPb), (envZCplxXTYPb, envZCplxXTYP), (envZCplxXTYPb, envZCplxXTY)]

private def envZModifiedReactionList : List ((Fin 7 → ℕ) × (Fin 7 → ℕ)) :=
  (envZCplxXP, envZCplxXT) :: envZUnmodifiedReactionList

private lemma envZUnmodifiedReactionList_nodup : envZUnmodifiedReactionList.Nodup := by decide
private lemma envZModifiedReactionList_nodup : envZModifiedReactionList.Nodup := by decide
private lemma envZUnmodifiedCRN_reactions_eq :
    envZUnmodifiedCRN.reactions = envZUnmodifiedReactionList.toFinset := by decide
private lemma envZModifiedCRN_reactions_eq :
    envZModifiedCRN.reactions = envZModifiedReactionList.toFinset := by decide

private lemma envZUnmodifiedRate_eval (r : EnvZRates) :
    envZUnmodifiedRate r (envZCplxX, envZCplxXT) = r.k1 ∧
    envZUnmodifiedRate r (envZCplxXT, envZCplxX) = r.km1 ∧
    envZUnmodifiedRate r (envZCplxXT, envZCplxXP) = r.k2 ∧
    envZUnmodifiedRate r (envZCplxXPY, envZCplxXPYb) = r.k3 ∧
    envZUnmodifiedRate r (envZCplxXPYb, envZCplxXPY) = r.km3 ∧
    envZUnmodifiedRate r (envZCplxXPYb, envZCplxXYP) = r.k4 ∧
    envZUnmodifiedRate r (envZCplxXTYP, envZCplxXTYPb) = r.k5 ∧
    envZUnmodifiedRate r (envZCplxXTYPb, envZCplxXTYP) = r.km5 ∧
    envZUnmodifiedRate r (envZCplxXTYPb, envZCplxXTY) = r.k6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [envZUnmodifiedRate] <;>
    repeat (first | exact ite_eq_left rfl | rw [ite_eq_right (by decide)])

private lemma envZUnmodifiedCRN_massActionRHS_apply
    (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) (j : Fin 7) :
    envZUnmodifiedCRN.massActionRHS (envZUnmodifiedRate r) x j =
      r.k1 * x 0 * ((envZCplxXT j : ℝ) - envZCplxX j) +
      r.km1 * x 1 * ((envZCplxX j : ℝ) - envZCplxXT j) +
      r.k2 * x 1 * ((envZCplxXP j : ℝ) - envZCplxXT j) +
      r.k3 * (x 2 * x 3) * ((envZCplxXPYb j : ℝ) - envZCplxXPY j) +
      r.km3 * x 5 * ((envZCplxXPY j : ℝ) - envZCplxXPYb j) +
      r.k4 * x 5 * ((envZCplxXYP j : ℝ) - envZCplxXPYb j) +
      r.k5 * (x 1 * x 4) * ((envZCplxXTYPb j : ℝ) - envZCplxXTYP j) +
      r.km5 * x 6 * ((envZCplxXTYP j : ℝ) - envZCplxXTYPb j) +
      r.k6 * x 6 * ((envZCplxXTY j : ℝ) - envZCplxXTYPb j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := envZUnmodifiedRate_eval r
  rw [ChemicalReactionNetwork.massActionRHS_apply, envZUnmodifiedCRN_reactions_eq,
    List.sum_toFinset _ envZUnmodifiedReactionList_nodup]
  simp [envZUnmodifiedReactionList, h1, h2, h3, h4, h5, h6, h7, h8, h9, monomialRate_def,
    Fin.prod_univ_seven]
  ring

private lemma envZModifiedCRN_massActionRHS_apply
    (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) (j : Fin 7) :
    envZModifiedCRN.massActionRHS (envZModifiedRate r) x j =
      r.km2 * x 2 * ((envZCplxXT j : ℝ) - envZCplxXP j) +
      envZUnmodifiedCRN.massActionRHS (envZUnmodifiedRate r) x j := by
  have hhead : envZModifiedRate r (envZCplxXP, envZCplxXT) = r.km2 := ite_eq_left rfl
  have htail : ∀ e ∈ envZUnmodifiedReactionList, envZModifiedRate r e = envZUnmodifiedRate r e := by
    intro e he
    simp only [envZUnmodifiedReactionList, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ite_eq_right (by decide)
  rw [ChemicalReactionNetwork.massActionRHS_apply, envZModifiedCRN_reactions_eq,
    List.sum_toFinset _ envZModifiedReactionList_nodup, envZModifiedReactionList,
    List.map_cons, List.sum_cons, hhead, List.map_congr_left (fun e he ↦ by rw [htail e he]),
    ← List.sum_toFinset _ envZUnmodifiedReactionList_nodup, ← envZUnmodifiedCRN_reactions_eq,
    ← ChemicalReactionNetwork.massActionRHS_apply]
  simp [monomialRate_def, Fin.prod_univ_seven]

/-- Explicit coordinate ODE formulas for `envZUnmodifiedCRN.massActionRHS (envZUnmodifiedRate r)`.
-/
theorem envZUnmodifiedCRN_massActionRHS_coords (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) :
    let rhs := envZUnmodifiedCRN.massActionRHS (envZUnmodifiedRate r) x
    rhs 0 = -r.k1 * x 0 + r.km1 * x 1 + r.k4 * x 5 ∧
    rhs 1 = r.k1 * x 0 - (r.km1 + r.k2) * x 1 - r.k5 * x 1 * x 4 + (r.km5 + r.k6) * x 6 ∧
    rhs 2 = r.k2 * x 1 - r.k3 * x 2 * x 3 + r.km3 * x 5 ∧
    rhs 3 = r.k6 * x 6 - r.k3 * x 2 * x 3 + r.km3 * x 5 ∧
    rhs 4 = r.k4 * x 5 - r.k5 * x 1 * x 4 + r.km5 * x 6 ∧
    rhs 5 = r.k3 * x 2 * x 3 - (r.km3 + r.k4) * x 5 ∧
    rhs 6 = r.k5 * x 1 * x 4 - (r.km5 + r.k6) * x 6 := by
  refine ⟨by rw [envZUnmodifiedCRN_massActionRHS_apply]; simp, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [envZUnmodifiedCRN_massActionRHS_apply]; simp; ring

/-- Explicit coordinate ODE formulas for `envZModifiedCRN.massActionRHS (envZModifiedRate r)`.
-/
theorem envZModifiedCRN_massActionRHS_coords (r : EnvZRates) (x : EuclideanSpace ℝ (Fin 7)) :
    let rhs := envZModifiedCRN.massActionRHS (envZModifiedRate r) x
    rhs 0 = -r.k1 * x 0 + r.km1 * x 1 + r.k4 * x 5 ∧
    rhs 1 = r.k1 * x 0 - (r.km1 + r.k2) * x 1 + r.km2 * x 2 - r.k5 * x 1 * x 4 +
      (r.km5 + r.k6) * x 6 ∧
    rhs 2 = r.k2 * x 1 - r.km2 * x 2 - r.k3 * x 2 * x 3 + r.km3 * x 5 ∧
    rhs 3 = r.k6 * x 6 - r.k3 * x 2 * x 3 + r.km3 * x 5 ∧
    rhs 4 = r.k4 * x 5 - r.k5 * x 1 * x 4 + r.km5 * x 6 ∧
    rhs 5 = r.k3 * x 2 * x 3 - (r.km3 + r.k4) * x 5 ∧
    rhs 6 = r.k5 * x 1 * x 4 - (r.km5 + r.k6) * x 6 := by
  refine ⟨by rw [envZModifiedCRN_massActionRHS_apply, envZUnmodifiedCRN_massActionRHS_apply]; simp,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [envZModifiedCRN_massActionRHS_apply, envZUnmodifiedCRN_massActionRHS_apply]
      simp; ring

/-! ### 2. Conservation laws and structural applications of Theorem 5.3 -/

/-- Conservation-law vector `(1, 1, 1, 0, 0, 1, 1)` for total `X`-containing species. -/
def envZAlphaX : EuclideanSpace ℝ (Fin 7) :=
  (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![1, 1, 1, 0, 0, 1, 1]

theorem envZAlphaX_def :
    envZAlphaX = (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![1, 1, 1, 0, 0, 1, 1] := rfl

@[simp]
theorem envZAlphaX_apply (k : Fin 7) :
    envZAlphaX k = (![1, 1, 1, 0, 0, 1, 1] : Fin 7 → ℝ) k := rfl

/-- Conservation-law vector `(0, 0, 0, 1, 1, 1, 1)` for total `Y`-containing species. -/
def envZAlphaY : EuclideanSpace ℝ (Fin 7) :=
  (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![0, 0, 0, 1, 1, 1, 1]

theorem envZAlphaY_def :
    envZAlphaY = (WithLp.equiv 2 (Fin 7 → ℝ)).symm ![0, 0, 0, 1, 1, 1, 1] := rfl

@[simp]
theorem envZAlphaY_apply (k : Fin 7) :
    envZAlphaY k = (![0, 0, 0, 1, 1, 1, 1] : Fin 7 → ℝ) k := rfl

/-- Inner product with `envZAlphaX` equals total `X`-species concentration. -/
theorem inner_envZAlphaX (x : EuclideanSpace ℝ (Fin 7)) :
    ⟪envZAlphaX, x⟫_ℝ = x 0 + x 1 + x 2 + x 5 + x 6 := by
  rw [PiLp.inner_apply, Fin.sum_univ_seven]; simp [envZAlphaX_apply]

/-- Inner product with `envZAlphaY` equals total `Y`-species concentration. -/
theorem inner_envZAlphaY (x : EuclideanSpace ℝ (Fin 7)) :
    ⟪envZAlphaY, x⟫_ℝ = x 3 + x 4 + x 5 + x 6 := by
  rw [PiLp.inner_apply, Fin.sum_univ_seven]; simp [envZAlphaY_apply]

@[simp]
theorem conservationSupport_envZAlphaX :
    conservationSupport envZAlphaX = ({0, 1, 2, 5, 6} : Finset (Fin 7)) := by
  ext k; fin_cases k <;> simp [mem_conservationSupport_iff]

@[simp]
theorem conservationSupport_envZAlphaY :
    conservationSupport envZAlphaY = ({3, 4, 5, 6} : Finset (Fin 7)) := by
  ext k; fin_cases k <;> simp [mem_conservationSupport_iff]

private lemma envZ_inner_reactionVector_eq_zero {α : EuclideanSpace ℝ (Fin 7)}
    (h : ∀ e ∈ envZModifiedReactionList, ⟪α, reactionVector e⟫_ℝ = 0) :
    (∀ e ∈ envZUnmodifiedCRN.reactions, ⟪α, reactionVector e⟫_ℝ = 0) ∧
      (∀ e ∈ envZModifiedCRN.reactions, ⟪α, reactionVector e⟫_ℝ = 0) := by
  have hmod : ∀ e ∈ envZModifiedCRN.reactions, ⟪α, reactionVector e⟫_ℝ = 0 := by
    intro e he; rw [envZModifiedCRN_reactions_eq, List.mem_toFinset] at he; exact h e he
  refine ⟨fun e he ↦ hmod e ?_, hmod⟩
  rw [envZUnmodifiedCRN_reactions_eq, List.mem_toFinset] at he
  rw [envZModifiedCRN_reactions_eq, List.mem_toFinset]; exact List.mem_cons_of_mem _ he

private lemma envZAlphaX_inner_reactionVector :
    ∀ e ∈ envZModifiedReactionList, ⟪envZAlphaX, reactionVector e⟫_ℝ = 0 := by
  intro e he
  simp only [envZModifiedReactionList, envZUnmodifiedReactionList, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [inner_envZAlphaX, reactionVector_apply]

private lemma envZAlphaY_inner_reactionVector :
    ∀ e ∈ envZModifiedReactionList, ⟪envZAlphaY, reactionVector e⟫_ℝ = 0 := by
  intro e he
  simp only [envZModifiedReactionList, envZUnmodifiedReactionList, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [inner_envZAlphaY, reactionVector_apply]

private lemma envZ_isPositiveConservationLaw
    {crn : ChemicalReactionNetwork 7} {rate : ((Fin 7 → ℕ) × (Fin 7 → ℕ)) → ℝ}
    {α : EuclideanSpace ℝ (Fin 7)} (h1 : ∀ e ∈ crn.reactions, ⟪α, reactionVector e⟫_ℝ = 0)
    (h2 : ∀ k, 0 ≤ α k) (k0 : Fin 7) (hk0 : α k0 ≠ 0) :
    (crn.toRationalReactionSystem rate).IsPositiveConservationLaw α := by
  rw [RationalReactionSystem.isPositiveConservationLaw_iff,
    ChemicalReactionNetwork.isConservationLaw_toRationalReactionSystem_iff]
  refine ⟨h1, h2, fun hzero ↦ hk0 ?_⟩
  simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 7) ↦ v k0) hzero

/-- `envZAlphaX` is a positive conservation law of `envZUnmodifiedSys r`. -/
theorem envZUnmodifiedSys_isPositiveConservationLaw_X (r : EnvZRates) :
    (envZUnmodifiedSys r).IsPositiveConservationLaw envZAlphaX :=
  envZ_isPositiveConservationLaw
    (envZ_inner_reactionVector_eq_zero envZAlphaX_inner_reactionVector).1
    (fun k ↦ by fin_cases k <;> simp) 0 (by simp)

/-- `envZAlphaY` is a positive conservation law of `envZUnmodifiedSys r`. -/
theorem envZUnmodifiedSys_isPositiveConservationLaw_Y (r : EnvZRates) :
    (envZUnmodifiedSys r).IsPositiveConservationLaw envZAlphaY :=
  envZ_isPositiveConservationLaw
    (envZ_inner_reactionVector_eq_zero envZAlphaY_inner_reactionVector).1
    (fun k ↦ by fin_cases k <;> simp) 3 (by simp)

/-- `envZAlphaX` is a positive conservation law of `envZModifiedSys r`. -/
theorem envZModifiedSys_isPositiveConservationLaw_X (r : EnvZRates) :
    (envZModifiedSys r).IsPositiveConservationLaw envZAlphaX :=
  envZ_isPositiveConservationLaw
    (envZ_inner_reactionVector_eq_zero envZAlphaX_inner_reactionVector).2
    (fun k ↦ by fin_cases k <;> simp) 0 (by simp)

/-- `envZAlphaY` is a positive conservation law of `envZModifiedSys r`. -/
theorem envZModifiedSys_isPositiveConservationLaw_Y (r : EnvZRates) :
    (envZModifiedSys r).IsPositiveConservationLaw envZAlphaY :=
  envZ_isPositiveConservationLaw
    (envZ_inner_reactionVector_eq_zero envZAlphaY_inner_reactionVector).2
    (fun k ↦ by fin_cases k <;> simp) 3 (by simp)

private lemma envZ_mem_stoichiometricSubspace_of_inner_eq_zero {z : EuclideanSpace ℝ (Fin 7)}
    (hX : ⟪envZAlphaX, z⟫_ℝ = 0) (hY : ⟪envZAlphaY, z⟫_ℝ = 0) :
    z ∈ envZUnmodifiedCRN.stoichiometricSubspace := by
  rw [inner_envZAlphaX] at hX; rw [inner_envZAlphaY] at hY
  have he1 : (envZCplxX, envZCplxXT) ∈ envZUnmodifiedCRN.reactions := by decide
  have he2 : (envZCplxXT, envZCplxXP) ∈ envZUnmodifiedCRN.reactions := by decide
  have he3 : (envZCplxXPY, envZCplxXPYb) ∈ envZUnmodifiedCRN.reactions := by decide
  have he4 : (envZCplxXPYb, envZCplxXYP) ∈ envZUnmodifiedCRN.reactions := by decide
  have he5 : (envZCplxXTYP, envZCplxXTYPb) ∈ envZUnmodifiedCRN.reactions := by decide
  have hz_eq : z =
      (z 1 + z 2 + z 4 + z 5 + 2 * z 6) • reactionVector (envZCplxX, envZCplxXT) +
      (z 2 + z 4 + z 5 + z 6) • reactionVector (envZCplxXT, envZCplxXP) +
      (z 4 + z 5 + z 6) • reactionVector (envZCplxXPY, envZCplxXPYb) +
      (z 4 + z 6) • reactionVector (envZCplxXPYb, envZCplxXYP) +
      z 6 • reactionVector (envZCplxXTYP, envZCplxXTYPb) := by
    ext k; fin_cases k <;> simp [reactionVector_apply] <;> linarith
  rw [hz_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (envZUnmodifiedCRN.reactionVector_mem_stoichiometricSubspace he1))
    (Submodule.smul_mem _ _ (envZUnmodifiedCRN.reactionVector_mem_stoichiometricSubspace he2)))
    (Submodule.smul_mem _ _ (envZUnmodifiedCRN.reactionVector_mem_stoichiometricSubspace he3)))
    (Submodule.smul_mem _ _ (envZUnmodifiedCRN.reactionVector_mem_stoichiometricSubspace he4)))
    (Submodule.smul_mem _ _ (envZUnmodifiedCRN.reactionVector_mem_stoichiometricSubspace he5))

private lemma envZ_mem_stoichiometricCompatibilityClass_iff
    {crn : ChemicalReactionNetwork 7} {rate : ((Fin 7 → ℕ) × (Fin 7 → ℕ)) → ℝ}
    (hX_law : (crn.toRationalReactionSystem rate).IsPositiveConservationLaw envZAlphaX)
    (hY_law : (crn.toRationalReactionSystem rate).IsPositiveConservationLaw envZAlphaY)
    (hsub : envZUnmodifiedCRN.stoichiometricSubspace ≤ crn.stoichiometricSubspace)
    (x₀ x : EuclideanSpace ℝ (Fin 7)) :
    x ∈ (crn.toRationalReactionSystem rate).stoichiometricCompatibilityClass x₀ ↔
      ⟪envZAlphaX, x⟫_ℝ = ⟪envZAlphaX, x₀⟫_ℝ ∧ ⟪envZAlphaY, x⟫_ℝ = ⟪envZAlphaY, x₀⟫_ℝ := by
  refine ⟨fun hx ↦ ⟨inner_eq_of_mem_stoichiometricCompatibilityClass hX_law.1 hx,
    inner_eq_of_mem_stoichiometricCompatibilityClass hY_law.1 hx⟩, fun ⟨hX, hY⟩ ↦ ?_⟩
  rw [ChemicalReactionNetwork.toRationalReactionSystem_stoichiometricCompatibilityClass,
    ChemicalReactionNetwork.mem_stoichiometricCompatibilityClass_iff]
  exact hsub (envZ_mem_stoichiometricSubspace_of_inner_eq_zero
    (by rw [inner_sub_right, hX, sub_self]) (by rw [inner_sub_right, hY, sub_self]))

/-- Stoichiometric compatibility classes of `envZUnmodifiedSys r` are determined by the two
conservation laws `envZAlphaX` and `envZAlphaY`. -/
theorem envZUnmodified_mem_stoichiometricCompatibilityClass_iff
    (r : EnvZRates) (x₀ x : EuclideanSpace ℝ (Fin 7)) :
    x ∈ (envZUnmodifiedSys r).stoichiometricCompatibilityClass x₀ ↔
      ⟪envZAlphaX, x⟫_ℝ = ⟪envZAlphaX, x₀⟫_ℝ ∧ ⟪envZAlphaY, x⟫_ℝ = ⟪envZAlphaY, x₀⟫_ℝ :=
  envZ_mem_stoichiometricCompatibilityClass_iff
    (envZUnmodifiedSys_isPositiveConservationLaw_X r)
    (envZUnmodifiedSys_isPositiveConservationLaw_Y r) le_rfl x₀ x

/-- Stoichiometric compatibility classes of `envZModifiedSys r` are determined by the two
conservation laws `envZAlphaX` and `envZAlphaY`. -/
theorem envZModified_mem_stoichiometricCompatibilityClass_iff
    (r : EnvZRates) (x₀ x : EuclideanSpace ℝ (Fin 7)) :
    x ∈ (envZModifiedSys r).stoichiometricCompatibilityClass x₀ ↔
      ⟪envZAlphaX, x⟫_ℝ = ⟪envZAlphaX, x₀⟫_ℝ ∧ ⟪envZAlphaY, x⟫_ℝ = ⟪envZAlphaY, x₀⟫_ℝ := by
  refine envZ_mem_stoichiometricCompatibilityClass_iff
    (envZModifiedSys_isPositiveConservationLaw_X r)
    (envZModifiedSys_isPositiveConservationLaw_Y r) ?_ x₀ x
  rw [ChemicalReactionNetwork.stoichiometricSubspace_def,
    ChemicalReactionNetwork.stoichiometricSubspace_def]
  refine Submodule.span_mono (Set.image_mono fun e he ↦ ?_)
  simp only [Finset.mem_coe, envZUnmodifiedCRN_reactions_eq, envZModifiedCRN_reactions_eq,
    List.mem_toFinset] at he ⊢
  exact List.mem_cons_of_mem _ he

private lemma envZ_exists_admitsAACRAt (sys : RationalReactionSystem 7)
    (α : EuclideanSpace ℝ (Fin 7)) (hlaw : sys.IsPositiveConservationLaw α)
    {S : Finset (Fin 7)} (hsupp : conservationSupport α = S) {i : Fin 7} (hi_not : i ∉ S)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : ∀ k, 0 < x₀ k)
    (hdose : sys.HasWellDefinedDoseResponseAt i x₀) :
    ∃ j ∈ S, sys.AdmitsAACRAt i j x₀ := by
  subst hsupp
  exact exists_admitsAACRAt_of_positiveConservationLaw sys i x₀ hx₀ hdose α hlaw hi_not

/-- Structural conservation-law aACR consequence for `envZUnmodifiedSys`: for input
`i ∈ {Y, Y_P}` (`{3, 4}`) where the dose-response curve is well-defined, at least one species in
`Σ_{T₁}` admits aACR. -/
theorem envZUnmodified_exists_admitsAACRAt_X_of_input_Y (r : EnvZRates)
    {i : Fin 7} (hi : i ∈ ({3, 4} : Finset (Fin 7)))
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : ∀ k, 0 < x₀ k)
    (hdose : (envZUnmodifiedSys r).HasWellDefinedDoseResponseAt i x₀) :
    ∃ j ∈ ({0, 1, 2, 5, 6} : Finset (Fin 7)), (envZUnmodifiedSys r).AdmitsAACRAt i j x₀ :=
  envZ_exists_admitsAACRAt _ envZAlphaX (envZUnmodifiedSys_isPositiveConservationLaw_X r)
    conservationSupport_envZAlphaX (by fin_cases i <;> simp_all) hx₀ hdose

/-- Structural conservation-law aACR consequence for `envZUnmodifiedSys`: for input
`i ∈ {X, XT, X_P}` where the dose-response curve is well-defined, at least one species in
`Σ_{T₂}` admits aACR. -/
theorem envZUnmodified_exists_admitsAACRAt_Y_of_input_X (r : EnvZRates)
    {i : Fin 7} (hi : i ∈ ({0, 1, 2} : Finset (Fin 7)))
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : ∀ k, 0 < x₀ k)
    (hdose : (envZUnmodifiedSys r).HasWellDefinedDoseResponseAt i x₀) :
    ∃ j ∈ ({3, 4, 5, 6} : Finset (Fin 7)), (envZUnmodifiedSys r).AdmitsAACRAt i j x₀ :=
  envZ_exists_admitsAACRAt _ envZAlphaY (envZUnmodifiedSys_isPositiveConservationLaw_Y r)
    conservationSupport_envZAlphaY (by fin_cases i <;> simp_all) hx₀ hdose

/-- Structural conservation-law aACR consequence for `envZModifiedSys`: for input `i ∈ {Y, Y_P}`
(`{3, 4}`) where the dose-response curve is well-defined, at least one species in `Σ_{T₁}` admits
aACR. -/
theorem envZModified_exists_admitsAACRAt_X_of_input_Y_of_hdose (r : EnvZRates)
    {i : Fin 7} (hi : i ∈ ({3, 4} : Finset (Fin 7)))
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : ∀ k, 0 < x₀ k)
    (hdose : (envZModifiedSys r).HasWellDefinedDoseResponseAt i x₀) :
    ∃ j ∈ ({0, 1, 2, 5, 6} : Finset (Fin 7)), (envZModifiedSys r).AdmitsAACRAt i j x₀ :=
  envZ_exists_admitsAACRAt _ envZAlphaX (envZModifiedSys_isPositiveConservationLaw_X r)
    conservationSupport_envZAlphaX (by fin_cases i <;> simp_all) hx₀ hdose

/-- Structural conservation-law aACR consequence for `envZModifiedSys`: for input
`i ∈ {X, XT, X_P}` where the dose-response curve is well-defined, at least one species in
`Σ_{T₂}` admits aACR. -/
theorem envZModified_exists_admitsAACRAt_Y_of_input_X_of_hdose (r : EnvZRates)
    {i : Fin 7} (hi : i ∈ ({0, 1, 2} : Finset (Fin 7)))
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : ∀ k, 0 < x₀ k)
    (hdose : (envZModifiedSys r).HasWellDefinedDoseResponseAt i x₀) :
    ∃ j ∈ ({3, 4, 5, 6} : Finset (Fin 7)), (envZModifiedSys r).AdmitsAACRAt i j x₀ :=
  envZ_exists_admitsAACRAt _ envZAlphaY (envZModifiedSys_isPositiveConservationLaw_Y r)
    conservationSupport_envZAlphaY (by fin_cases i <;> simp_all) hx₀ hdose

/-! ### 3. Shared constants and algebraic helpers -/

/-- Exact ACR steady-state concentration `c = k2 * (km5 + k6) / (k5 * k6)` of `Y_P`. -/
def envZc (r : EnvZRates) : ℝ := r.k2 * (r.km5 + r.k6) / (r.k5 * r.k6)

theorem envZc_def (r : EnvZRates) : envZc r = r.k2 * (r.km5 + r.k6) / (r.k5 * r.k6) := rfl

/-- Auxiliary steady-state constant `d = 1 + k4 / k6` for the unmodified EnvZ--OmpR network. -/
def envZd (r : EnvZRates) : ℝ := 1 + r.k4 / r.k6

theorem envZd_def (r : EnvZRates) : envZd r = 1 + r.k4 / r.k6 := rfl

/-- Auxiliary steady-state constant `a = (km1 + k2) * k4 / (k1 * k2) + k4 / k2 + 1 + k4 / k6`. -/
def envZa (r : EnvZRates) : ℝ :=
  (r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) + r.k4 / r.k2 + 1 + r.k4 / r.k6

theorem envZa_def (r : EnvZRates) :
    envZa r = (r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) + r.k4 / r.k2 + 1 + r.k4 / r.k6 := rfl

/-- Auxiliary steady-state constant `b = (km3 + k4) / k3` for the unmodified EnvZ--OmpR network. -/
def envZb (r : EnvZRates) : ℝ := (r.km3 + r.k4) / r.k3

theorem envZb_def (r : EnvZRates) : envZb r = (r.km3 + r.k4) / r.k3 := rfl

theorem envZc_pos {r : EnvZRates} (hr : r.IsPositiveUnmodified) : 0 < envZc r := by
  obtain ⟨_, _, hk2, _, _, _, hk5, hkm5, hk6⟩ := hr; rw [envZc_def]; positivity

theorem envZd_pos {r : EnvZRates} (hr : r.IsPositiveUnmodified) : 0 < envZd r := by
  obtain ⟨_, _, _, _, _, hk4, _, _, hk6⟩ := hr; rw [envZd_def]; positivity

theorem envZa_pos {r : EnvZRates} (hr : r.IsPositiveUnmodified) : 0 < envZa r := by
  obtain ⟨hk1, hkm1, hk2, _, _, hk4, _, _, hk6⟩ := hr; rw [envZa_def]; positivity

theorem envZb_pos {r : EnvZRates} (hr : r.IsPositiveUnmodified) : 0 < envZb r := by
  obtain ⟨_, _, _, hk3, hkm3, hk4, _, _, _⟩ := hr; rw [envZb_def]; positivity

theorem envZd_lt_envZa {r : EnvZRates} (hr : r.IsPositiveUnmodified) : envZd r < envZa r := by
  obtain ⟨hk1, hkm1, hk2, _, _, hk4, _, _, _⟩ := hr; rw [envZd_def, envZa_def]
  have h1 : 0 < (r.km1 + r.k2) * r.k4 / (r.k1 * r.k2) + r.k4 / r.k2 := by positivity
  linarith

end Papers.arxiv_2505_21900
