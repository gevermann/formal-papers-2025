module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Tenna, "Relaxation Schemes for
   Flows in Networks: Application to Shallow Water and Blood Flow Equations", arXiv:2512.02989
   (v1), https://arxiv.org/abs/2512.02989. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.KineticFlux
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2512_02989.DiscreteKinetic
public import Papers.arxiv_2512_02989.Models

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of the 2-Canal Relaxation Scheme (`arXiv:2512.02989v1`, Section 4.4 Proposition 1)

Formalization under standard Lean axioms of the explicit 2-canal discrete-kinetic relaxation
schemes (homogeneous, Audusse–Perthame shallow water well-balanced, and Delestre–Lagrée arterial
blood flow well-balanced) and the discrete mass conservation half of Proposition 1 in Section 4.4
(`main_Tenna.tex:600-718`) of Tommaso Tenna (2025), *Relaxation Schemes for Flows in Networks:
Application to Shallow Water and Blood Flow Equations* (`arXiv:2512.02989v1`). Positivity
preservation and CFL counterexamples are in `SchemePositivity.lean`; exact well-balancing
(Proposition 3) is in `WellBalanced.lean`.

## Main declarations

* `extLeft`, `extRight`, `twoCanalStep`, `twoCanalIter`: explicit homogeneous 2-canal scheme.
* `extTopoLeft`, `extTopoRight`, `swWBFluxLeft`, `swWBFluxRight`, `twoCanalStepSWWB`,
  `twoCanalIterSWWB`: well-balanced shallow water 2-canal scheme.
* `bfWBFluxLeft`, `bfWBFluxRight`, `twoCanalStepBFWB`, `twoCanalIterBFWB`: well-balanced arterial
  blood flow 2-canal scheme.
* `twoCanalStep_mass_conservation`, `twoCanalIter_sw_mass_conservation`,
  `twoCanalIter_bf_mass_conservation`, `twoCanalStepSWWB_mass_conservation`,
  `twoCanalIterSWWB_mass_conservation`, `twoCanalStepBFWB_mass_conservation`,
  `twoCanalIterBFWB_mass_conservation`: discrete mass conservation (Proposition 1).

## Source correspondence

* `\label{Section:Well_Balanced}`, `\label{Source_Term_WB_Arterial}`:
  `twoCanalStepSWWB`, `twoCanalIterSWWB`, `twoCanalStepBFWB`, `twoCanalIterBFWB`.
* Proposition 1 (`main_Tenna.tex:702-718`): discrete mass conservation theorems above; positivity
  preservation is in `SchemePositivity.lean`, and Proposition 3 (`main_Tenna.tex:748-754`) is in
  `WellBalanced.lean`.

## Formalization notes

* In `main_Tenna.tex:595`, the text states that hydrostatic reconstruction is performed after
  solving the junction system; however, `swWBFluxLeft`/`swWBFluxRight` and
  `bfWBFluxLeft`/`bfWBFluxRight` perform hydrostatic reconstruction (`reconstructSWStates` /
  `reconstructBFStates`) *before* calling `junctionSolveSW` at the junction interface, which is
  necessary for discontinuous-topography lake-at-rest preservation (`main_Tenna.tex:1067-1075`,
  `counterexample_solve_before_reconstruct_not_lake_at_rest` in `WellBalanced.lean`).
-/

public section

noncomputable section

open NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2512_02989

/-! ### 1. Explicit 2-Canal Network Scheme Operators -/

section SchemeOperators

/-- Ghost-extended state profile on the incoming (left) canal `1 ≤ i ≤ NL`. -/
def extLeft (NL : ℤ) (lamL lamR : ℝ) (UL UR : ℤ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  if i ≤ 0 then reflectiveGhost (UL 1) else if i ≤ NL then UL i
  else junctionSolveSW lamL lamR (UL NL) (UR 1)
/-- Ghost-extended state profile on the outgoing (right) canal `1 ≤ i ≤ NR`. -/
def extRight (NL NR : ℤ) (lamL lamR : ℝ) (UL UR : ℤ → Fin 2 → ℝ) (i : ℤ) : Fin 2 → ℝ :=
  if i ≤ 0 then junctionSolveSW lamL lamR (UL NL) (UR 1) else if i ≤ NR then UR i
  else reflectiveGhost (UR NR)
theorem extLeft_def (NL : ℤ) (lamL lamR : ℝ) (UL UR : ℤ → Fin 2 → ℝ) (i : ℤ) :
    extLeft NL lamL lamR UL UR i = if i ≤ 0 then reflectiveGhost (UL 1)
      else if i ≤ NL then UL i else junctionSolveSW lamL lamR (UL NL) (UR 1) := by rfl
theorem extRight_def (NL NR : ℤ) (lamL lamR : ℝ) (UL UR : ℤ → Fin 2 → ℝ) (i : ℤ) :
    extRight NL NR lamL lamR UL UR i = if i ≤ 0 then junctionSolveSW lamL lamR (UL NL) (UR 1)
      else if i ≤ NR then UR i else reflectiveGhost (UR NR) := by rfl
@[simp] theorem extLeft_of_le_zero (NL : ℤ) (lamL lamR : ℝ) (UL UR : ℤ → Fin 2 → ℝ) {i : ℤ}
    (hi : i ≤ 0) : extLeft NL lamL lamR UL UR i = reflectiveGhost (UL 1) := by
  rw [extLeft_def, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
@[simp] theorem extLeft_of_mem_Icc {NL : ℤ} (lamL lamR : ℝ) (UL UR : ℤ → Fin 2 → ℝ) {i : ℤ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ NL) : extLeft NL lamL lamR UL UR i = UL i := by
  simp [extLeft_def, show ¬i ≤ 0 by omega, hi2]
@[simp] theorem extLeft_of_gt {NL : ℤ} (lamL lamR : ℝ) (UL UR : ℤ → Fin 2 → ℝ) {i : ℤ}
    (hNL : 0 ≤ NL) (hi : NL < i) :
    extLeft NL lamL lamR UL UR i = junctionSolveSW lamL lamR (UL NL) (UR 1) := by
  simp [extLeft_def, show ¬i ≤ 0 by omega, show ¬i ≤ NL by omega]
@[simp] theorem extRight_of_le_zero (NL NR : ℤ) (lamL lamR : ℝ) (UL UR : ℤ → Fin 2 → ℝ) {i : ℤ}
    (hi : i ≤ 0) : extRight NL NR lamL lamR UL UR i =
      junctionSolveSW lamL lamR (UL NL) (UR 1) := by
  rw [extRight_def, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
@[simp] theorem extRight_of_mem_Icc (NL : ℤ) {NR : ℤ} (lamL lamR : ℝ) (UL UR : ℤ → Fin 2 → ℝ)
    {i : ℤ} (hi1 : 1 ≤ i) (hi2 : i ≤ NR) : extRight NL NR lamL lamR UL UR i = UR i := by
  simp [extRight_def, show ¬i ≤ 0 by omega, hi2]
@[simp] theorem extRight_of_gt (NL : ℤ) {NR : ℤ} (lamL lamR : ℝ) (UL UR : ℤ → Fin 2 → ℝ) {i : ℤ}
    (hNR : 0 ≤ NR) (hi : NR < i) :
    extRight NL NR lamL lamR UL UR i = reflectiveGhost (UR NR) := by
  simp [extRight_def, show ¬i ≤ 0 by omega, show ¬i ≤ NR by omega]

/-- One explicit Lax–Friedrichs / discrete-kinetic relaxation step on a 2-canal network. -/
def twoCanalStep (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (NL NR : ℤ) (dt dx lamL lamR : ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) : (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ) :=
  let uL := extLeft NL lamL lamR UL UR; let uR := extRight NL NR lamL lamR UL UR
  (fun i ↦ conservativeUpdate dt dx uL (fun k ↦ laxFriedrichsFlux F lamL (uL k) (uL (k + 1))) i,
   fun i ↦ conservativeUpdate dt dx uR (fun k ↦ laxFriedrichsFlux F lamR (uR k) (uR (k + 1))) i)
theorem twoCanalStep_def (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (NL NR : ℤ) (dt dx lamL lamR : ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) : twoCanalStep F NL NR dt dx lamL lamR UL UR =
      let uL := extLeft NL lamL lamR UL UR; let uR := extRight NL NR lamL lamR UL UR
      (fun i ↦
        conservativeUpdate dt dx uL (fun k ↦ laxFriedrichsFlux F lamL (uL k) (uL (k + 1))) i,
       fun i ↦ conservativeUpdate dt dx uR
        (fun k ↦ laxFriedrichsFlux F lamR (uR k) (uR (k + 1))) i) := by rfl
@[simp, grind =] theorem twoCanalStep_fst_apply (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (NL NR : ℤ)
    (dt dx lamL lamR : ℝ) (UL UR : ℤ → Fin 2 → ℝ) (i : ℤ) :
    (twoCanalStep F NL NR dt dx lamL lamR UL UR).1 i = let uL := extLeft NL lamL lamR UL UR
      conservativeUpdate dt dx uL
        (fun k ↦ laxFriedrichsFlux F lamL (uL k) (uL (k + 1))) i := by rfl
@[simp, grind =] theorem twoCanalStep_snd_apply (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (NL NR : ℤ)
    (dt dx lamL lamR : ℝ) (UL UR : ℤ → Fin 2 → ℝ) (i : ℤ) :
    (twoCanalStep F NL NR dt dx lamL lamR UL UR).2 i = let uR := extRight NL NR lamL lamR UL UR
      conservativeUpdate dt dx uR
        (fun k ↦ laxFriedrichsFlux F lamR (uR k) (uR (k + 1))) i := by rfl

/-- Multi-step evolution of the homogeneous 2-canal relaxation scheme. -/
def twoCanalIter (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (NL NR : ℤ) (dx : ℝ)
    (dt lamL lamR : ℕ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) : ℕ → (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)
  | 0 => (UL₀, UR₀)
  | n + 1 => let p := twoCanalIter F NL NR dx dt lamL lamR UL₀ UR₀ n
    twoCanalStep F NL NR (dt n) dx (lamL n) (lamR n) p.1 p.2
@[simp, grind =] theorem twoCanalIter_zero (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (NL NR : ℤ) (dx : ℝ)
    (dt lamL lamR : ℕ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) :
    twoCanalIter F NL NR dx dt lamL lamR UL₀ UR₀ 0 = (UL₀, UR₀) := by rfl
@[simp, grind =] theorem twoCanalIter_succ (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (NL NR : ℤ) (dx : ℝ)
    (dt lamL lamR : ℕ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) (n : ℕ) :
    twoCanalIter F NL NR dx dt lamL lamR UL₀ UR₀ (n + 1) =
      let p := twoCanalIter F NL NR dx dt lamL lamR UL₀ UR₀ n
      twoCanalStep F NL NR (dt n) dx (lamL n) (lamR n) p.1 p.2 := by rfl

/-- Ghost-extended topography or reference cross-section profile on the incoming canal. -/
def extTopoLeft (NL : ℤ) (zL zR : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i ≤ 0 then zL 1 else if i ≤ NL then zL i else zR 1
/-- Ghost-extended topography or reference cross-section profile on the outgoing canal. -/
def extTopoRight (NL NR : ℤ) (zL zR : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i ≤ 0 then zL NL else if i ≤ NR then zR i else zR NR
theorem extTopoLeft_def (NL : ℤ) (zL zR : ℤ → ℝ) (i : ℤ) :
    extTopoLeft NL zL zR i = if i ≤ 0 then zL 1 else if i ≤ NL then zL i else zR 1 := by rfl
theorem extTopoRight_def (NL NR : ℤ) (zL zR : ℤ → ℝ) (i : ℤ) : extTopoRight NL NR zL zR i =
    if i ≤ 0 then zL NL else if i ≤ NR then zR i else zR NR := by rfl
@[simp] theorem extTopoLeft_of_le_zero (NL : ℤ) (zL zR : ℤ → ℝ) {i : ℤ} (hi : i ≤ 0) :
    extTopoLeft NL zL zR i = zL 1 := by
  rw [extTopoLeft_def, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
@[simp] theorem extTopoLeft_of_mem_Icc {NL : ℤ} (zL zR : ℤ → ℝ) {i : ℤ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ NL) : extTopoLeft NL zL zR i = zL i := by
  simp [extTopoLeft_def, show ¬i ≤ 0 by omega, hi2]
@[simp] theorem extTopoLeft_of_gt {NL : ℤ} (zL zR : ℤ → ℝ) {i : ℤ} (hNL : 0 ≤ NL)
    (hi : NL < i) : extTopoLeft NL zL zR i = zR 1 := by
  simp [extTopoLeft_def, show ¬i ≤ 0 by omega, show ¬i ≤ NL by omega]
@[simp] theorem extTopoRight_of_le_zero (NL NR : ℤ) (zL zR : ℤ → ℝ) {i : ℤ} (hi : i ≤ 0) :
    extTopoRight NL NR zL zR i = zL NL := by
  rw [extTopoRight_def, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
@[simp] theorem extTopoRight_of_mem_Icc (NL : ℤ) {NR : ℤ} (zL zR : ℤ → ℝ) {i : ℤ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ NR) : extTopoRight NL NR zL zR i = zR i := by
  simp [extTopoRight_def, show ¬i ≤ 0 by omega, hi2]
@[simp] theorem extTopoRight_of_gt (NL : ℤ) {NR : ℤ} (zL zR : ℤ → ℝ) {i : ℤ}
    (hNR : 0 ≤ NR) (hi : NR < i) : extTopoRight NL NR zL zR i = zR NR := by
  simp [extTopoRight_def, show ¬i ≤ 0 by omega, show ¬i ≤ NR by omega]

/-- Numerical interface flux on the incoming canal for the well-balanced shallow water scheme. -/
def swWBFluxLeft (g : ℝ) (NL : ℤ) (lamL lamR : ℝ) (zL zR : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) (k : ℤ) : Fin 2 → ℝ :=
  if k = NL then let j := reconstructSWStates (zL NL) (zR 1) (UL NL) (UR 1)
    laxFriedrichsFlux (swFlux g) lamL j.1 (junctionSolveSW lamL lamR j.1 j.2)
  else let u := extLeft NL lamL lamR UL UR; let z := extTopoLeft NL zL zR
    let p := reconstructSWStates (z k) (z (k + 1)) (u k) (u (k + 1))
    laxFriedrichsFlux (swFlux g) lamL p.1 p.2
/-- Numerical interface flux on the outgoing canal for the well-balanced shallow water scheme. -/
def swWBFluxRight (g : ℝ) (NL NR : ℤ) (lamL lamR : ℝ) (zL zR : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) (k : ℤ) : Fin 2 → ℝ :=
  if k = 0 then let j := reconstructSWStates (zL NL) (zR 1) (UL NL) (UR 1)
    laxFriedrichsFlux (swFlux g) lamR (junctionSolveSW lamL lamR j.1 j.2) j.2
  else let u := extRight NL NR lamL lamR UL UR; let z := extTopoRight NL NR zL zR
    let p := reconstructSWStates (z k) (z (k + 1)) (u k) (u (k + 1))
    laxFriedrichsFlux (swFlux g) lamR p.1 p.2
theorem swWBFluxLeft_def (g : ℝ) (NL : ℤ) (lamL lamR : ℝ) (zL zR : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) (k : ℤ) : swWBFluxLeft g NL lamL lamR zL zR UL UR k =
    if k = NL then let j := reconstructSWStates (zL NL) (zR 1) (UL NL) (UR 1)
      laxFriedrichsFlux (swFlux g) lamL j.1 (junctionSolveSW lamL lamR j.1 j.2)
    else let u := extLeft NL lamL lamR UL UR; let z := extTopoLeft NL zL zR
      let p := reconstructSWStates (z k) (z (k + 1)) (u k) (u (k + 1))
      laxFriedrichsFlux (swFlux g) lamL p.1 p.2 := by rfl
theorem swWBFluxRight_def (g : ℝ) (NL NR : ℤ) (lamL lamR : ℝ) (zL zR : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) (k : ℤ) : swWBFluxRight g NL NR lamL lamR zL zR UL UR k =
    if k = 0 then let j := reconstructSWStates (zL NL) (zR 1) (UL NL) (UR 1)
      laxFriedrichsFlux (swFlux g) lamR (junctionSolveSW lamL lamR j.1 j.2) j.2
    else let u := extRight NL NR lamL lamR UL UR; let z := extTopoRight NL NR zL zR
      let p := reconstructSWStates (z k) (z (k + 1)) (u k) (u (k + 1))
      laxFriedrichsFlux (swFlux g) lamR p.1 p.2 := by rfl

/-- One step of the Audusse–Perthame well-balanced shallow water 2-canal relaxation scheme. -/
def twoCanalStepSWWB (g : ℝ) (NL NR : ℤ) (dt dx lamL lamR : ℝ) (zL zR : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) : (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ) :=
  let uL := extLeft NL lamL lamR UL UR; let uR := extRight NL NR lamL lamR UL UR
  let zExtL := extTopoLeft NL zL zR; let zExtR := extTopoRight NL NR zL zR
  (fun i ↦ conservativeUpdate dt dx uL (swWBFluxLeft g NL lamL lamR zL zR UL UR) i +
    (dt / dx) • swWellBalancedSource g (zExtL (i - 1)) (zExtL i) (zExtL (i + 1)) (uL i 0),
   fun i ↦ conservativeUpdate dt dx uR (swWBFluxRight g NL NR lamL lamR zL zR UL UR) i +
    (dt / dx) • swWellBalancedSource g (zExtR (i - 1)) (zExtR i) (zExtR (i + 1)) (uR i 0))
theorem twoCanalStepSWWB_def (g : ℝ) (NL NR : ℤ) (dt dx lamL lamR : ℝ) (zL zR : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) : twoCanalStepSWWB g NL NR dt dx lamL lamR zL zR UL UR =
      let uL := extLeft NL lamL lamR UL UR; let uR := extRight NL NR lamL lamR UL UR
      let zExtL := extTopoLeft NL zL zR; let zExtR := extTopoRight NL NR zL zR
      (fun i ↦ conservativeUpdate dt dx uL (swWBFluxLeft g NL lamL lamR zL zR UL UR) i +
        (dt / dx) • swWellBalancedSource g (zExtL (i - 1)) (zExtL i) (zExtL (i + 1)) (uL i 0),
       fun i ↦ conservativeUpdate dt dx uR (swWBFluxRight g NL NR lamL lamR zL zR UL UR) i +
        (dt / dx) • swWellBalancedSource g (zExtR (i - 1)) (zExtR i) (zExtR (i + 1))
          (uR i 0)) := by rfl
@[simp, grind =] theorem twoCanalStepSWWB_fst_apply (g : ℝ) (NL NR : ℤ) (dt dx lamL lamR : ℝ)
    (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (i : ℤ) :
    (twoCanalStepSWWB g NL NR dt dx lamL lamR zL zR UL UR).1 i =
      let uL := extLeft NL lamL lamR UL UR; let zExtL := extTopoLeft NL zL zR
      conservativeUpdate dt dx uL (swWBFluxLeft g NL lamL lamR zL zR UL UR) i + (dt / dx) •
        swWellBalancedSource g (zExtL (i - 1)) (zExtL i) (zExtL (i + 1)) (uL i 0) := by rfl
@[simp, grind =] theorem twoCanalStepSWWB_snd_apply (g : ℝ) (NL NR : ℤ) (dt dx lamL lamR : ℝ)
    (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (i : ℤ) :
    (twoCanalStepSWWB g NL NR dt dx lamL lamR zL zR UL UR).2 i =
      let uR := extRight NL NR lamL lamR UL UR; let zExtR := extTopoRight NL NR zL zR
      conservativeUpdate dt dx uR (swWBFluxRight g NL NR lamL lamR zL zR UL UR) i + (dt / dx) •
        swWellBalancedSource g (zExtR (i - 1)) (zExtR i) (zExtR (i + 1)) (uR i 0) := by rfl

/-- Multi-step evolution of the well-balanced shallow water 2-canal relaxation scheme. -/
def twoCanalIterSWWB (g : ℝ) (NL NR : ℤ) (dx : ℝ) (dt lamL lamR : ℕ → ℝ) (zL zR : ℤ → ℝ)
    (UL₀ UR₀ : ℤ → Fin 2 → ℝ) : ℕ → (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)
  | 0 => (UL₀, UR₀)
  | n + 1 => let p := twoCanalIterSWWB g NL NR dx dt lamL lamR zL zR UL₀ UR₀ n
    twoCanalStepSWWB g NL NR (dt n) dx (lamL n) (lamR n) zL zR p.1 p.2
@[simp, grind =] theorem twoCanalIterSWWB_zero (g : ℝ) (NL NR : ℤ) (dx : ℝ)
    (dt lamL lamR : ℕ → ℝ) (zL zR : ℤ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) :
    twoCanalIterSWWB g NL NR dx dt lamL lamR zL zR UL₀ UR₀ 0 = (UL₀, UR₀) := by rfl
@[simp, grind =] theorem twoCanalIterSWWB_succ (g : ℝ) (NL NR : ℤ) (dx : ℝ)
    (dt lamL lamR : ℕ → ℝ) (zL zR : ℤ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) (n : ℕ) :
    twoCanalIterSWWB g NL NR dx dt lamL lamR zL zR UL₀ UR₀ (n + 1) =
      let p := twoCanalIterSWWB g NL NR dx dt lamL lamR zL zR UL₀ UR₀ n
      twoCanalStepSWWB g NL NR (dt n) dx (lamL n) (lamR n) zL zR p.1 p.2 := by rfl

/-- Numerical interface flux on the incoming canal for the well-balanced arterial scheme. -/
def bfWBFluxLeft (α β ρ : ℝ) (NL : ℤ) (lamL lamR : ℝ) (a0L a0R : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) (k : ℤ) : Fin 2 → ℝ :=
  if k = NL then let j := reconstructBFStates (a0L NL) (a0R 1) (UL NL) (UR 1)
    laxFriedrichsFlux (bfDelestreFlux α β ρ) lamL j.1 (junctionSolveSW lamL lamR j.1 j.2)
  else let u := extLeft NL lamL lamR UL UR; let a0 := extTopoLeft NL a0L a0R
    let p := reconstructBFStates (a0 k) (a0 (k + 1)) (u k) (u (k + 1))
    laxFriedrichsFlux (bfDelestreFlux α β ρ) lamL p.1 p.2
/-- Numerical interface flux on the outgoing canal for the well-balanced arterial scheme. -/
def bfWBFluxRight (α β ρ : ℝ) (NL NR : ℤ) (lamL lamR : ℝ) (a0L a0R : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) (k : ℤ) : Fin 2 → ℝ :=
  if k = 0 then let j := reconstructBFStates (a0L NL) (a0R 1) (UL NL) (UR 1)
    laxFriedrichsFlux (bfDelestreFlux α β ρ) lamR (junctionSolveSW lamL lamR j.1 j.2) j.2
  else let u := extRight NL NR lamL lamR UL UR; let a0 := extTopoRight NL NR a0L a0R
    let p := reconstructBFStates (a0 k) (a0 (k + 1)) (u k) (u (k + 1))
    laxFriedrichsFlux (bfDelestreFlux α β ρ) lamR p.1 p.2
theorem bfWBFluxLeft_def (α β ρ : ℝ) (NL : ℤ) (lamL lamR : ℝ) (a0L a0R : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) (k : ℤ) : bfWBFluxLeft α β ρ NL lamL lamR a0L a0R UL UR k =
    if k = NL then let j := reconstructBFStates (a0L NL) (a0R 1) (UL NL) (UR 1)
      laxFriedrichsFlux (bfDelestreFlux α β ρ) lamL j.1 (junctionSolveSW lamL lamR j.1 j.2)
    else let u := extLeft NL lamL lamR UL UR; let a0 := extTopoLeft NL a0L a0R
      let p := reconstructBFStates (a0 k) (a0 (k + 1)) (u k) (u (k + 1))
      laxFriedrichsFlux (bfDelestreFlux α β ρ) lamL p.1 p.2 := by rfl
theorem bfWBFluxRight_def (α β ρ : ℝ) (NL NR : ℤ) (lamL lamR : ℝ) (a0L a0R : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) (k : ℤ) : bfWBFluxRight α β ρ NL NR lamL lamR a0L a0R UL UR k =
    if k = 0 then let j := reconstructBFStates (a0L NL) (a0R 1) (UL NL) (UR 1)
      laxFriedrichsFlux (bfDelestreFlux α β ρ) lamR (junctionSolveSW lamL lamR j.1 j.2) j.2
    else let u := extRight NL NR lamL lamR UL UR; let a0 := extTopoRight NL NR a0L a0R
      let p := reconstructBFStates (a0 k) (a0 (k + 1)) (u k) (u (k + 1))
      laxFriedrichsFlux (bfDelestreFlux α β ρ) lamR p.1 p.2 := by rfl

/-- One step of the Delestre–Lagrée well-balanced arterial blood flow 2-canal scheme. -/
def twoCanalStepBFWB (α β ρ : ℝ) (NL NR : ℤ) (dt dx lamL lamR : ℝ) (a0L a0R : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) : (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ) :=
  let uL := extLeft NL lamL lamR UL UR; let uR := extRight NL NR lamL lamR UL UR
  let a0ExtL := extTopoLeft NL a0L a0R; let a0ExtR := extTopoRight NL NR a0L a0R
  (fun i ↦ conservativeUpdate dt dx uL (bfWBFluxLeft α β ρ NL lamL lamR a0L a0R UL UR) i +
    (dt / dx) • bfWellBalancedSource β ρ (a0ExtL (i - 1)) (a0ExtL i) (a0ExtL (i + 1)) (uL i 0),
   fun i ↦ conservativeUpdate dt dx uR (bfWBFluxRight α β ρ NL NR lamL lamR a0L a0R UL UR) i +
    (dt / dx) • bfWellBalancedSource β ρ (a0ExtR (i - 1)) (a0ExtR i) (a0ExtR (i + 1)) (uR i 0))
theorem twoCanalStepBFWB_def (α β ρ : ℝ) (NL NR : ℤ) (dt dx lamL lamR : ℝ) (a0L a0R : ℤ → ℝ)
    (UL UR : ℤ → Fin 2 → ℝ) : twoCanalStepBFWB α β ρ NL NR dt dx lamL lamR a0L a0R UL UR =
      let uL := extLeft NL lamL lamR UL UR; let uR := extRight NL NR lamL lamR UL UR
      let a0ExtL := extTopoLeft NL a0L a0R; let a0ExtR := extTopoRight NL NR a0L a0R
      (fun i ↦ conservativeUpdate dt dx uL (bfWBFluxLeft α β ρ NL lamL lamR a0L a0R UL UR) i +
        (dt / dx) • bfWellBalancedSource β ρ (a0ExtL (i - 1)) (a0ExtL i) (a0ExtL (i + 1))
          (uL i 0),
       fun i ↦ conservativeUpdate dt dx uR (bfWBFluxRight α β ρ NL NR lamL lamR a0L a0R UL UR) i +
        (dt / dx) • bfWellBalancedSource β ρ (a0ExtR (i - 1)) (a0ExtR i) (a0ExtR (i + 1))
          (uR i 0)) := by rfl
@[simp, grind =] theorem twoCanalStepBFWB_fst_apply (α β ρ : ℝ) (NL NR : ℤ) (dt dx lamL lamR : ℝ)
    (a0L a0R : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (i : ℤ) :
    (twoCanalStepBFWB α β ρ NL NR dt dx lamL lamR a0L a0R UL UR).1 i =
      let uL := extLeft NL lamL lamR UL UR; let a0ExtL := extTopoLeft NL a0L a0R
      conservativeUpdate dt dx uL (bfWBFluxLeft α β ρ NL lamL lamR a0L a0R UL UR) i + (dt / dx) •
        bfWellBalancedSource β ρ (a0ExtL (i - 1)) (a0ExtL i) (a0ExtL (i + 1)) (uL i 0) := by rfl
@[simp, grind =] theorem twoCanalStepBFWB_snd_apply (α β ρ : ℝ) (NL NR : ℤ) (dt dx lamL lamR : ℝ)
    (a0L a0R : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (i : ℤ) :
    (twoCanalStepBFWB α β ρ NL NR dt dx lamL lamR a0L a0R UL UR).2 i =
      let uR := extRight NL NR lamL lamR UL UR; let a0ExtR := extTopoRight NL NR a0L a0R
      conservativeUpdate dt dx uR (bfWBFluxRight α β ρ NL NR lamL lamR a0L a0R UL UR) i +
        (dt / dx) • bfWellBalancedSource β ρ (a0ExtR (i - 1)) (a0ExtR i) (a0ExtR (i + 1))
          (uR i 0) := by rfl

/-- Multi-step evolution of the well-balanced arterial blood flow 2-canal relaxation scheme. -/
def twoCanalIterBFWB (α β ρ : ℝ) (NL NR : ℤ) (dx : ℝ) (dt lamL lamR : ℕ → ℝ)
    (a0L a0R : ℤ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) : ℕ → (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)
  | 0 => (UL₀, UR₀)
  | n + 1 => let p := twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ n
    twoCanalStepBFWB α β ρ NL NR (dt n) dx (lamL n) (lamR n) a0L a0R p.1 p.2
@[simp, grind =] theorem twoCanalIterBFWB_zero (α β ρ : ℝ) (NL NR : ℤ) (dx : ℝ)
    (dt lamL lamR : ℕ → ℝ) (a0L a0R : ℤ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) :
    twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ 0 = (UL₀, UR₀) := by rfl
@[simp, grind =] theorem twoCanalIterBFWB_succ (α β ρ : ℝ) (NL NR : ℤ) (dx : ℝ)
    (dt lamL lamR : ℕ → ℝ) (a0L a0R : ℤ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) (n : ℕ) :
    twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ (n + 1) =
      let p := twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ n
      twoCanalStepBFWB α β ρ NL NR (dt n) dx (lamL n) (lamR n) a0L a0R p.1 p.2 := by rfl

end SchemeOperators

/-! ### 2. Proposition 1, Part 1: Exact Discrete Mass Conservation -/

section MassConservation

private def idRecon (_ _ : ℝ) (u1 u2 : Fin 2 → ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (u1, u2)
private def genWBFluxL (F : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (recon : ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (NL : ℤ)
    (lamL lamR : ℝ) (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (k : ℤ) : Fin 2 → ℝ :=
  if k = NL then let p := recon (zL NL) (zR 1) (UL NL) (UR 1)
    laxFriedrichsFlux F lamL p.1 (junctionSolveSW lamL lamR p.1 p.2)
  else let u := extLeft NL lamL lamR UL UR; let z := extTopoLeft NL zL zR
    let p := recon (z k) (z (k + 1)) (u k) (u (k + 1)); laxFriedrichsFlux F lamL p.1 p.2
private def genWBFluxR (F : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (recon : ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (NL NR : ℤ)
    (lamL lamR : ℝ) (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) (k : ℤ) : Fin 2 → ℝ :=
  if k = 0 then let p := recon (zL NL) (zR 1) (UL NL) (UR 1)
    laxFriedrichsFlux F lamR (junctionSolveSW lamL lamR p.1 p.2) p.2
  else let u := extRight NL NR lamL lamR UL UR; let z := extTopoRight NL NR zL zR
    let p := recon (z k) (z (k + 1)) (u k) (u (k + 1)); laxFriedrichsFlux F lamR p.1 p.2
private lemma genWBFluxL_at {F recon NL lamL lamR zL zR UL UR} :
    genWBFluxL F recon NL lamL lamR zL zR UL UR NL =
      let j := recon (zL NL) (zR 1) (UL NL) (UR 1)
      laxFriedrichsFlux F lamL j.1 (junctionSolveSW lamL lamR j.1 j.2) := by simp [genWBFluxL]
private lemma genWBFluxL_ne {F recon NL lamL lamR zL zR UL UR} {k : ℤ} (hk : k ≠ NL) :
    genWBFluxL F recon NL lamL lamR zL zR UL UR k =
      let p := recon (extTopoLeft NL zL zR k) (extTopoLeft NL zL zR (k + 1))
        (extLeft NL lamL lamR UL UR k) (extLeft NL lamL lamR UL UR (k + 1))
      laxFriedrichsFlux F lamL p.1 p.2 := by simp [genWBFluxL, hk]
private lemma genWBFluxR_at {F recon NL NR lamL lamR zL zR UL UR} :
    genWBFluxR F recon NL NR lamL lamR zL zR UL UR 0 =
      let j := recon (zL NL) (zR 1) (UL NL) (UR 1)
      laxFriedrichsFlux F lamR (junctionSolveSW lamL lamR j.1 j.2) j.2 := by simp [genWBFluxR]
private lemma genWBFluxR_ne {F recon NL NR lamL lamR zL zR UL UR} {k : ℤ} (hk : k ≠ 0) :
    genWBFluxR F recon NL NR lamL lamR zL zR UL UR k =
      let p := recon (extTopoRight NL NR zL zR k) (extTopoRight NL NR zL zR (k + 1))
        (extRight NL NR lamL lamR UL UR k) (extRight NL NR lamL lamR UL UR (k + 1))
      laxFriedrichsFlux F lamR p.1 p.2 := by simp [genWBFluxR, hk]
private lemma genWBFluxL_idRecon (F : (Fin 2 → ℝ) → Fin 2 → ℝ) {NL : ℤ} (hNL : 1 ≤ NL)
    (lamL lamR : ℝ) (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) :
    genWBFluxL F idRecon NL lamL lamR zL zR UL UR = fun k ↦ laxFriedrichsFlux F lamL
      (extLeft NL lamL lamR UL UR k) (extLeft NL lamL lamR UL UR (k + 1)) := by
  funext k; by_cases hk : k = NL
  · rw [hk, genWBFluxL_at]; simp [idRecon, hNL, show (0 : ℤ) ≤ NL by omega]
  · rw [genWBFluxL_ne hk]; rfl
private lemma genWBFluxR_idRecon (F : (Fin 2 → ℝ) → Fin 2 → ℝ) (NL : ℤ) {NR : ℤ} (hNR : 1 ≤ NR)
    (lamL lamR : ℝ) (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) :
    genWBFluxR F idRecon NL NR lamL lamR zL zR UL UR = fun k ↦ laxFriedrichsFlux F lamR
      (extRight NL NR lamL lamR UL UR k) (extRight NL NR lamL lamR UL UR (k + 1)) := by
  funext k; by_cases hk : k = 0
  · rw [hk, genWBFluxR_at]; simp [idRecon, hNR]
  · rw [genWBFluxR_ne hk]; rfl
private lemma sum_Icc_conservativeUpdate_zero {NL : ℤ} (hNL : 1 ≤ NL) (dt dx : ℝ)
    (u f : ℤ → Fin 2 → ℝ) : ∑ i ∈ Finset.Icc 1 NL, conservativeUpdate dt dx u f i 0 =
      (∑ i ∈ Finset.Icc 1 NL, u i 0) - (dt / dx) * (f NL 0 - f 0 0) := by
  simpa [Finset.sum_apply] using congrFun (sum_Icc_conservativeUpdate dt dx u f hNL) 0
private lemma iter_mass_conservation_aux {step : ℕ → (ℤ → Fin 2 → ℝ) × (ℤ → Fin 2 → ℝ)}
    {NL NR : ℤ} (dx : ℝ) (hstep : ∀ n, (∑ i ∈ Finset.Icc 1 NL, (step (n + 1)).1 i 0) +
      (∑ i ∈ Finset.Icc 1 NR, (step (n + 1)).2 i 0) = (∑ i ∈ Finset.Icc 1 NL, (step n).1 i 0) +
      (∑ i ∈ Finset.Icc 1 NR, (step n).2 i 0)) (n : ℕ) :
    dx * ∑ i ∈ Finset.Icc 1 NL, (step n).1 i 0 + dx * ∑ i ∈ Finset.Icc 1 NR, (step n).2 i 0 =
      dx * ∑ i ∈ Finset.Icc 1 NL, (step 0).1 i 0 +
        dx * ∑ i ∈ Finset.Icc 1 NR, (step 0).2 i 0 := by
  rw [← mul_add, ← mul_add]; congr 1
  induction n with | zero => rfl | succ k ih => exact (hstep k).trans ih
private lemma refl_recon_mom_symm {h : ℝ} {u1 u2 : Fin 2 → ℝ} (h0 : u1 0 = u2 0)
    (h1 : u1 1 = -u2 1) : (if u1 0 = 0 then (0 : ℝ) else h * (u1 1 / u1 0)) =
      -(if u2 0 = 0 then (0 : ℝ) else h * (u2 1 / u2 0)) := by
  by_cases hz : u1 0 = 0 <;> simp [hz, ← h0, h1]; ring
private lemma twoCanalStepWB_mass_conservation_aux {F : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hF : ∀ u, F u 0 = u 1)
    (recon : ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (hrefl : ∀ z u1 u2, u1 0 = u2 0 → u1 1 = -u2 1 → (recon z z u1 u2).1 0 = (recon z z u1 u2).2 0
      ∧ (recon z z u1 u2).1 1 = -(recon z z u1 u2).2 1)
    {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR) (dt dx : ℝ) {lamL lamR : ℝ} (hL : lamL ≠ 0)
    (hR : lamR ≠ 0) (hLR : lamL + lamR ≠ 0) (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) :
    (∑ i ∈ Finset.Icc 1 NL, conservativeUpdate dt dx (extLeft NL lamL lamR UL UR)
        (genWBFluxL F recon NL lamL lamR zL zR UL UR) i 0) +
      (∑ j ∈ Finset.Icc 1 NR, conservativeUpdate dt dx (extRight NL NR lamL lamR UL UR)
        (genWBFluxR F recon NL NR lamL lamR zL zR UL UR) j 0) =
      (∑ i ∈ Finset.Icc 1 NL, UL i 0) + (∑ j ∈ Finset.Icc 1 NR, UR j 0) := by
  let jP := recon (zL NL) (zR 1) (UL NL) (UR 1)
  have hs := junctionSolveSW_spec hL hR hLR jP.1 jP.2
  have hj := junctionSolveSW_massFlux_eq hF hL hR jP.1 jP.2 _ _ hs.1 hs.2
  have hbL : genWBFluxL F recon NL lamL lamR zL zR UL UR 0 0 = 0 := by
    have h := hrefl (zL 1) (reflectiveGhost (UL 1)) (UL 1) (reflectiveGhost_zero _)
      (reflectiveGhost_one _)
    rw [genWBFluxL_ne (by omega)]; simp [hNL, laxFriedrichsFlux_def, hF, h.1, h.2]
  have hbR : genWBFluxR F recon NL NR lamL lamR zL zR UL UR NR 0 = 0 := by
    have h := hrefl (zR NR) (UR NR) (reflectiveGhost (UR NR)) (reflectiveGhost_zero _).symm
      (by simp [reflectiveGhost_one])
    rw [genWBFluxR_ne (by omega)]
    simp [hNR, show (0 : ℤ) ≤ NR by omega, laxFriedrichsFlux_def, hF, h.1, h.2]
  have hJ : genWBFluxL F recon NL lamL lamR zL zR UL UR NL 0 =
      genWBFluxR F recon NL NR lamL lamR zL zR UL UR 0 0 := by
    rw [genWBFluxL_at, genWBFluxR_at]; exact hj.1.trans hj.2.symm
  have hsumL : ∑ i ∈ Finset.Icc 1 NL, extLeft NL lamL lamR UL UR i 0 =
      ∑ i ∈ Finset.Icc 1 NL, UL i 0 :=
    Finset.sum_congr rfl fun _ h ↦ by simp [(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2]
  have hsumR : ∑ j ∈ Finset.Icc 1 NR, extRight NL NR lamL lamR UL UR j 0 =
      ∑ j ∈ Finset.Icc 1 NR, UR j 0 :=
    Finset.sum_congr rfl fun _ h ↦ by simp [(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2]
  rw [sum_Icc_conservativeUpdate_zero hNL, sum_Icc_conservativeUpdate_zero hNR, hsumL, hsumR,
    hbL, hbR, hJ]; ring

/-- Single-step discrete mass conservation for the homogeneous 2-canal relaxation scheme
whenever the flux mass component equals discharge (`F u 0 = u 1`). -/
theorem twoCanalStep_mass_conservation {F : (Fin 2 → ℝ) → Fin 2 → ℝ} (hF : ∀ u, F u 0 = u 1)
    {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR) (dt dx : ℝ) {lamL lamR : ℝ} (hL : lamL ≠ 0)
    (hR : lamR ≠ 0) (hLR : lamL + lamR ≠ 0) (UL UR : ℤ → Fin 2 → ℝ) :
    (∑ i ∈ Finset.Icc 1 NL, (twoCanalStep F NL NR dt dx lamL lamR UL UR).1 i 0) +
        (∑ i ∈ Finset.Icc 1 NR, (twoCanalStep F NL NR dt dx lamL lamR UL UR).2 i 0) =
      (∑ i ∈ Finset.Icc 1 NL, UL i 0) + (∑ i ∈ Finset.Icc 1 NR, UR i 0) := by
  simpa only [twoCanalStep_fst_apply, twoCanalStep_snd_apply,
    ← genWBFluxL_idRecon F hNL lamL lamR (fun _ ↦ 0) (fun _ ↦ 0) UL UR,
    ← genWBFluxR_idRecon F NL hNR lamL lamR (fun _ ↦ 0) (fun _ ↦ 0) UL UR] using
    twoCanalStepWB_mass_conservation_aux hF idRecon (fun _ _ _ h0 h1 ↦ ⟨h0, h1⟩)
      hNL hNR dt dx hL hR hLR (fun _ ↦ 0) (fun _ ↦ 0) UL UR

/-- `n`-step discrete mass conservation (Proposition 1) for the homogeneous shallow water
2-canal relaxation scheme. -/
theorem twoCanalIter_sw_mass_conservation (g : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    (dx : ℝ) (dt lamL lamR : ℕ → ℝ) (hL : ∀ n, lamL n ≠ 0) (hR : ∀ n, lamR n ≠ 0)
    (hLR : ∀ n, lamL n + lamR n ≠ 0) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) (n : ℕ) :
    let p := twoCanalIter (swFlux g) NL NR dx dt lamL lamR UL₀ UR₀ n
    dx * ∑ i ∈ Finset.Icc 1 NL, p.1 i 0 + dx * ∑ i ∈ Finset.Icc 1 NR, p.2 i 0 =
      dx * ∑ i ∈ Finset.Icc 1 NL, UL₀ i 0 + dx * ∑ i ∈ Finset.Icc 1 NR, UR₀ i 0 :=
  iter_mass_conservation_aux dx (fun k ↦
    twoCanalStep_mass_conservation (swFlux_zero g) hNL hNR (dt k) dx (hL k) (hR k) (hLR k) _ _) n

/-- `n`-step discrete mass conservation (Proposition 1) for the homogeneous arterial blood flow
2-canal relaxation scheme. -/
theorem twoCanalIter_bf_mass_conservation (α β ρ a₀ : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL)
    (hNR : 1 ≤ NR) (dx : ℝ) (dt lamL lamR : ℕ → ℝ) (hL : ∀ n, lamL n ≠ 0)
    (hR : ∀ n, lamR n ≠ 0) (hLR : ∀ n, lamL n + lamR n ≠ 0) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) (n : ℕ) :
    let p := twoCanalIter (bfFlux α β ρ a₀) NL NR dx dt lamL lamR UL₀ UR₀ n
    dx * ∑ i ∈ Finset.Icc 1 NL, p.1 i 0 + dx * ∑ i ∈ Finset.Icc 1 NR, p.2 i 0 =
      dx * ∑ i ∈ Finset.Icc 1 NL, UL₀ i 0 + dx * ∑ i ∈ Finset.Icc 1 NR, UR₀ i 0 :=
  iter_mass_conservation_aux dx (fun k ↦ twoCanalStep_mass_conservation
    (bfFlux_zero α β ρ a₀) hNL hNR (dt k) dx (hL k) (hR k) (hLR k) _ _) n

/-- Single-step discrete mass conservation for the well-balanced shallow water 2-canal scheme. -/
theorem twoCanalStepSWWB_mass_conservation (g : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    (dt dx : ℝ) {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0) (hLR : lamL + lamR ≠ 0)
    (zL zR : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) :
    (∑ i ∈ Finset.Icc 1 NL, (twoCanalStepSWWB g NL NR dt dx lamL lamR zL zR UL UR).1 i 0) +
        (∑ i ∈ Finset.Icc 1 NR, (twoCanalStepSWWB g NL NR dt dx lamL lamR zL zR UL UR).2 i 0) =
      (∑ i ∈ Finset.Icc 1 NL, UL i 0) + (∑ i ∈ Finset.Icc 1 NR, UR i 0) := by
  simp only [twoCanalStepSWWB_fst_apply, twoCanalStepSWWB_snd_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, swWellBalancedSource_zero, mul_zero, add_zero]
  refine twoCanalStepWB_mass_conservation_aux (swFlux_zero g) reconstructSWStates ?_ hNL hNR dt dx
    hL hR hLR zL zR UL UR
  intro z u1 u2 h0 h1; refine ⟨?_, ?_⟩
  · rw [reconstructSWStates_fst_zero, reconstructSWStates_snd_zero]
    exact hydrostaticDepth_lake_at_rest (by rw [h0])
  · simp [reconstructSWStates_fst_one, reconstructSWStates_snd_one,
      hydrostaticDepth_lake_at_rest (show u1 0 + z = u2 0 + z by rw [h0]),
      refl_recon_mom_symm h0 h1]

/-- `n`-step discrete mass conservation for the well-balanced shallow water 2-canal scheme. -/
theorem twoCanalIterSWWB_mass_conservation (g : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    (dx : ℝ) (dt lamL lamR : ℕ → ℝ) (hL : ∀ n, lamL n ≠ 0) (hR : ∀ n, lamR n ≠ 0)
    (hLR : ∀ n, lamL n + lamR n ≠ 0) (zL zR : ℤ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) (n : ℕ) :
    let p := twoCanalIterSWWB g NL NR dx dt lamL lamR zL zR UL₀ UR₀ n
    dx * ∑ i ∈ Finset.Icc 1 NL, p.1 i 0 + dx * ∑ i ∈ Finset.Icc 1 NR, p.2 i 0 =
      dx * ∑ i ∈ Finset.Icc 1 NL, UL₀ i 0 + dx * ∑ i ∈ Finset.Icc 1 NR, UR₀ i 0 :=
  iter_mass_conservation_aux dx (fun k ↦
    twoCanalStepSWWB_mass_conservation g hNL hNR (dt k) dx (hL k) (hR k) (hLR k) zL zR _ _) n

/-- Single-step discrete mass conservation for the well-balanced arterial blood flow
2-canal scheme. -/
theorem twoCanalStepBFWB_mass_conservation (α β ρ : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    (dt dx : ℝ) {lamL lamR : ℝ} (hL : lamL ≠ 0) (hR : lamR ≠ 0) (hLR : lamL + lamR ≠ 0)
    (a0L a0R : ℤ → ℝ) (UL UR : ℤ → Fin 2 → ℝ) :
    (∑ i ∈ Finset.Icc 1 NL, (twoCanalStepBFWB α β ρ NL NR dt dx lamL lamR a0L a0R UL UR).1 i 0) +
        (∑ i ∈ Finset.Icc 1 NR,
          (twoCanalStepBFWB α β ρ NL NR dt dx lamL lamR a0L a0R UL UR).2 i 0) =
      (∑ i ∈ Finset.Icc 1 NL, UL i 0) + (∑ i ∈ Finset.Icc 1 NR, UR i 0) := by
  simp only [twoCanalStepBFWB_fst_apply, twoCanalStepBFWB_snd_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, bfWellBalancedSource_zero, mul_zero, add_zero]
  refine twoCanalStepWB_mass_conservation_aux (bfDelestreFlux_zero α β ρ) reconstructBFStates ?_
    hNL hNR dt dx hL hR hLR a0L a0R UL UR
  intro z u1 u2 h0 h1; refine ⟨?_, ?_⟩
  · rw [reconstructBFStates_fst_zero, reconstructBFStates_snd_zero]
    exact bfHydrostaticArea_eternal_rest (by rw [h0])
  · simp [reconstructBFStates_fst_one, reconstructBFStates_snd_one,
      bfHydrostaticArea_eternal_rest (show Real.sqrt (u1 0) - Real.sqrt z =
        Real.sqrt (u2 0) - Real.sqrt z by rw [h0]), refl_recon_mom_symm h0 h1]

/-- `n`-step discrete mass conservation for the well-balanced arterial blood flow
2-canal scheme. -/
theorem twoCanalIterBFWB_mass_conservation (α β ρ : ℝ) {NL NR : ℤ} (hNL : 1 ≤ NL) (hNR : 1 ≤ NR)
    (dx : ℝ) (dt lamL lamR : ℕ → ℝ) (hL : ∀ n, lamL n ≠ 0) (hR : ∀ n, lamR n ≠ 0)
    (hLR : ∀ n, lamL n + lamR n ≠ 0) (a0L a0R : ℤ → ℝ) (UL₀ UR₀ : ℤ → Fin 2 → ℝ) (n : ℕ) :
    let p := twoCanalIterBFWB α β ρ NL NR dx dt lamL lamR a0L a0R UL₀ UR₀ n
    dx * ∑ i ∈ Finset.Icc 1 NL, p.1 i 0 + dx * ∑ i ∈ Finset.Icc 1 NR, p.2 i 0 =
      dx * ∑ i ∈ Finset.Icc 1 NL, UL₀ i 0 + dx * ∑ i ∈ Finset.Icc 1 NR, UR₀ i 0 :=
  iter_mass_conservation_aux dx (fun k ↦ twoCanalStepBFWB_mass_conservation α β ρ hNL hNR
    (dt k) dx (hL k) (hR k) (hLR k) a0L a0R _ _) n

end MassConservation

end Papers.arxiv_2512_02989
