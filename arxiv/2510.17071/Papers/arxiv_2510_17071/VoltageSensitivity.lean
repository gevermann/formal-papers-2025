module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Daniel Turizo, Sergio A.
   Dorado-Rojas, Rahul K. Gupta, Daniel K. Molzahn, "Differentiating Through Power Flow
   Solutions for Admittance and Topology Control", arXiv:2510.17071 (v1),
   https://arxiv.org/abs/2510.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.ImplicitSensitivity
public import PaperLib.Analysis.Complex.WirtingerJacobian
public import Papers.arxiv_2510_17071.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Implicit Voltage Sensitivities for AC Power Flow

Formalization of Section III-A (`\label{sec:diff-v-wrt-w}`, Eqs. (11)--(14)) of Talkington,
Turizo, Dorado-Rojas, Gupta, and Molzahn,
*Differentiating Through Power Flow Solutions for Admittance and Topology Control*
(`arXiv:2510.17071v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_17071.contDiff_reducedKappaProd`,
  `Papers.arxiv_2510_17071.hasStrictFDerivAt_reducedKappaProd`: $C^\infty$ smoothness and strict
  Fréchet differentiability of the slack-reduced mismatch `reducedKappaProd`.
- `Papers.arxiv_2510_17071.isInvertible_stateDeriv_of_noVoltageCollapse`,
  `Papers.arxiv_2510_17071.implicitReducedState`,
  `Papers.arxiv_2510_17071.implicitVoltageMag`,
  `Papers.arxiv_2510_17071.implicitAngleRed`,
  `Papers.arxiv_2510_17071.implicitAngle`,
  `Papers.arxiv_2510_17071.implicitComplexVoltage`: state-derivative invertibility and Banach
  implicit solution maps for PQ voltage magnitudes, non-slack and full bus phase angles, and
  rectangular complex bus voltages.
- `Papers.arxiv_2510_17071.thm_dvdw_at_base`,
  `Papers.arxiv_2510_17071.thm_dvdw_eventually_solves`,
  `Papers.arxiv_2510_17071.thm_dvdw_eventually_eq_iff`,
  `Papers.arxiv_2510_17071.thm_dvdw_contDiffAt`,
  `Papers.arxiv_2510_17071.thm_dvdw_hasStrictFDerivAt`,
  `Papers.arxiv_2510_17071.thm_dvdw_jacobian_eq`,
  `Papers.arxiv_2510_17071.differentiableAt_implicitComplexVoltage`,
  `Papers.arxiv_2510_17071.thm_dvdw_wirtinger`,
  `Papers.arxiv_2510_17071.wirtingerJacobian_implicitComplexVoltage`,
  `conjWirtingerJacobian_implicitComplexVoltage`: Theorem 1, coordinate sensitivity Jacobian Eq.
  (13), polar Wirtinger sensitivities
  Eqs. (14a)--(14d), and rectangular complex voltage Wirtinger Jacobian entries.
- `Papers.arxiv_2510_17071.twoBusPartition`,
  `Papers.arxiv_2510_17071.twoBusIncidence`,
  `Papers.arxiv_2510_17071.twoBus_noVoltageCollapse_witness`: concrete two-bus non-vacuity
  witness verifying `NoVoltageCollapse` with `stateJacobian = ![![1, 1], ![-1, 1]]` and
  determinant `2 ≠ 0`.

## Source correspondence

Section III-A (`sec:diff-v-wrt-w`) of `main_r4.tex`
(`arXiv:2510.17071v1`):
- `assum:no-voltage-collapse`: `NoVoltageCollapse` (`Defs.lean`),
  `twoBus_noVoltageCollapse_witness`.
- `thm:dvdw`, Eqs. (11)--(13): `thm_dvdw_at_base`, `thm_dvdw_eventually_solves`,
  `thm_dvdw_eventually_eq_iff`, `thm_dvdw_contDiffAt`, `thm_dvdw_hasStrictFDerivAt`,
  `thm_dvdw_jacobian_eq`.
- Eqs. (14a)--(14d) and complex voltage Jacobians: `thm_dvdw_wirtinger`,
  `wirtingerJacobian_implicitComplexVoltage`, `conjWirtingerJacobian_implicitComplexVoltage`.

## Formalization Notes

See `Papers/arxiv_2510_17071/Defs.lean` for the unreduced slack-bus gauge singularity witness on
Eq. (11).
-/

public section

open Filter Matrix Topology
open scoped ContDiff

namespace Papers.arxiv_2510_17071

/-! ### 1. Smoothness and Strict Differentiability of `reducedKappaProd` -/

section ReducedSmoothness

private lemma contDiff_assembleVoltageMag {n : ℕ} (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (k : Fin n) :
    ContDiff ℝ ⊤ (fun q : Fin bp.pSet.card → ℝ ↦ assembleVoltageMag bp q vV k) := by
  by_cases hk : k ∈ bp.pSet
  · simp only [assembleVoltageMag_apply_mem_pSet bp _ vV hk]
    exact contDiff_apply ℝ _ (bp.pOrder.symm ⟨k, hk⟩)
  · have hv : k ∈ bp.vSet :=
      (Finset.mem_union.mp (bp.union_univ ▸ Finset.mem_univ k)).resolve_right hk
    simp only [assembleVoltageMag_apply_mem_vSet bp _ vV hv]
    exact contDiff_const

private lemma contDiff_assembleAngle {n : ℕ} (bp : BusPartition n) (δSlack : ℝ) (k : Fin n) :
    ContDiff ℝ ⊤ (fun q : Fin (n - 1) → ℝ ↦ assembleAngle bp δSlack q k) := by
  by_cases hk : k = bp.slack
  · subst hk
    simp only [assembleAngle_slack]
    exact contDiff_const
  · simp only [assembleAngle_of_ne bp δSlack _ hk]
    exact contDiff_apply ℝ _ (bp.nonSlackOrder.symm ⟨k, hk⟩)

private lemma contDiff_polarVoltage {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v δ : E → V → ℝ}
    (hv : ∀ i : V, ContDiff ℝ ⊤ (fun x ↦ v x i))
    (hδ : ∀ i : V, ContDiff ℝ ⊤ (fun x ↦ δ x i)) (i : V) :
    ContDiff ℝ ⊤ (fun x ↦ ElectricalNetwork.polarVoltage (v x) (δ x) i) := by
  simp only [ElectricalNetwork.polarVoltage_apply]
  have hvC : ContDiff ℝ ⊤ (fun x ↦ (v x i : ℂ)) := Complex.ofRealCLM.contDiff.comp (hv i)
  have hδC : ContDiff ℝ ⊤ (fun x ↦ Complex.I * (δ x i : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hδ i))
  exact hvC.mul hδC.cexp

/-- The slack-reduced power-flow mismatch `reducedKappaProd` is $C^\infty$ on the full product
space `(R ⊕ R → ℝ) × (Fin ((n - 1) + bp.pSet.card) → ℝ)`. -/
theorem contDiff_reducedKappaProd {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ) :
    ContDiff ℝ ⊤ (reducedKappaProd A bp vV δSlack pSpec qSpec) := by
  let Q := (R ⊕ R → ℝ) × (Fin ((n - 1) + bp.pSet.card) → ℝ)
  have hv : ∀ i : Fin n, ContDiff ℝ ⊤
      (fun q : Q ↦ assembleVoltageMag bp (unpackMagState bp q.2) vV i) := by
    intro i
    have hpack : ContDiff ℝ ⊤ (fun q : Q ↦ unpackMagState bp q.2) := by
      rw [contDiff_pi]
      intro j
      have hfn : (fun q : Q ↦ unpackMagState bp q.2 j) =
          (fun f : Fin ((n - 1) + bp.pSet.card) → ℝ ↦
            f (finSumFinEquiv (Sum.inr j))) ∘ Prod.snd :=
        funext fun q ↦ by simp [unpackMagState_apply]
      rw [hfn]
      exact (contDiff_apply ℝ _ (finSumFinEquiv (Sum.inr j))).comp contDiff_snd
    exact (contDiff_assembleVoltageMag bp vV i).comp hpack
  have hδ : ∀ i : Fin n, ContDiff ℝ ⊤
      (fun q : Q ↦ assembleAngle bp δSlack (unpackAngleState bp q.2) i) := by
    intro i
    have hpack : ContDiff ℝ ⊤ (fun q : Q ↦ unpackAngleState bp q.2) := by
      rw [contDiff_pi]
      intro j
      have hfn : (fun q : Q ↦ unpackAngleState bp q.2 j) =
          (fun f : Fin ((n - 1) + bp.pSet.card) → ℝ ↦
            f (finSumFinEquiv (Sum.inl j))) ∘ Prod.snd :=
        funext fun q ↦ by simp [unpackAngleState_apply]
      rw [hfn]
      exact (contDiff_apply ℝ _ (finSumFinEquiv (Sum.inl j))).comp contDiff_snd
    exact (contDiff_assembleAngle bp δSlack i).comp hpack
  have hx : ∀ i : Fin n, ContDiff ℝ ⊤
      (fun q : Q ↦ ElectricalNetwork.polarVoltage
        (assembleVoltageMag bp (unpackMagState bp q.2) vV)
        (assembleAngle bp δSlack (unpackAngleState bp q.2)) i) :=
    contDiff_polarVoltage hv hδ
  have hstar : ∀ i : Fin n, ContDiff ℝ ⊤
      (fun q : Q ↦ star (ElectricalNetwork.polarVoltage
        (assembleVoltageMag bp (unpackMagState bp q.2) vV)
        (assembleAngle bp δSlack (unpackAngleState bp q.2)) i)) := fun i ↦
    Complex.conjCLE.contDiff.comp (hx i)
  have hs : ∀ i : Fin n, ContDiff ℝ ⊤
      (fun q : Q ↦ (ElectricalNetwork.powerFlowMatrix A
        (ElectricalNetwork.polarVoltage
          (assembleVoltageMag bp (unpackMagState bp q.2) vV)
          (assembleAngle bp δSlack (unpackAngleState bp q.2))) *ᵥ
        complexWeightOfReal (fun r ↦ q.1 (Sum.inl r)) (fun r ↦ q.1 (Sum.inr r))) i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, ElectricalNetwork.powerFlowMatrix_apply,
      complexWeightOfReal_apply]
    refine ContDiff.sum fun r _ ↦ ?_
    have hAx : ContDiff ℝ ⊤
        (fun q : Q ↦ (A *ᵥ ElectricalNetwork.polarVoltage
          (assembleVoltageMag bp (unpackMagState bp q.2) vV)
          (assembleAngle bp δSlack (unpackAngleState bp q.2))) r) := by
      simp only [Matrix.mulVec, dotProduct]
      exact ContDiff.sum fun j _ ↦ contDiff_const.mul (hx j)
    have hF : ContDiff ℝ ⊤
        (fun q : Q ↦ star (ElectricalNetwork.polarVoltage
          (assembleVoltageMag bp (unpackMagState bp q.2) vV)
          (assembleAngle bp δSlack (unpackAngleState bp q.2)) i) *
          star (A r i) *
          (A *ᵥ ElectricalNetwork.polarVoltage
            (assembleVoltageMag bp (unpackMagState bp q.2) vV)
            (assembleAngle bp δSlack (unpackAngleState bp q.2))) r) :=
      ((hstar i).mul contDiff_const).mul hAx
    have hw : ContDiff ℝ ⊤
        (fun q : Q ↦ (q.1 (Sum.inl r) : ℂ) + Complex.I * (q.1 (Sum.inr r) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ _ (Sum.inl r)).comp contDiff_fst)).add
        (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ _ (Sum.inr r)).comp contDiff_fst)))
    exact hF.mul hw
  rw [contDiff_pi]
  intro k
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · have hfun :
        (fun q : Q ↦ reducedKappaProd A bp vV δSlack pSpec qSpec q (finSumFinEquiv (Sum.inl i))) =
        fun q : Q ↦ ((ElectricalNetwork.powerFlowMatrix A
          (ElectricalNetwork.polarVoltage
            (assembleVoltageMag bp (unpackMagState bp q.2) vV)
            (assembleAngle bp δSlack (unpackAngleState bp q.2))) *ᵥ
          complexWeightOfReal (fun r ↦ q.1 (Sum.inl r)) (fun r ↦ q.1 (Sum.inr r)))
            (bp.nonSlackOrder i).1).re - pSpec i := by
      ext q
      rw [reducedKappaProd_apply, reducedKappa_apply_inl]
    rw [hfun]
    exact (Complex.reCLM.contDiff.comp (hs (bp.nonSlackOrder i).1)).sub contDiff_const
  · have hfun :
        (fun q : Q ↦ reducedKappaProd A bp vV δSlack pSpec qSpec q (finSumFinEquiv (Sum.inr j))) =
        fun q : Q ↦ ((ElectricalNetwork.powerFlowMatrix A
          (ElectricalNetwork.polarVoltage
            (assembleVoltageMag bp (unpackMagState bp q.2) vV)
            (assembleAngle bp δSlack (unpackAngleState bp q.2))) *ᵥ
          complexWeightOfReal (fun r ↦ q.1 (Sum.inl r)) (fun r ↦ q.1 (Sum.inr r)))
            (bp.pOrder j).1).im + qSpec j := by
      ext q
      rw [reducedKappaProd_apply, reducedKappa_apply_inr]
    rw [hfun]
    exact (Complex.imCLM.contDiff.comp (hs (bp.pOrder j).1)).add contDiff_const

/-- Strict Fréchet differentiability of `reducedKappaProd` at `(Sum.elim g₀ b₀, packReducedState bp
δRed₀ vP₀)`. -/
theorem hasStrictFDerivAt_reducedKappaProd {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP₀ : Fin bp.pSet.card → ℝ) (δRed₀ : Fin (n - 1) → ℝ) (g₀ b₀ : R → ℝ) :
    HasStrictFDerivAt (reducedKappaProd A bp vV δSlack pSpec qSpec)
      (fderiv ℝ (reducedKappaProd A bp vV δSlack pSpec qSpec)
        (Sum.elim g₀ b₀, packReducedState bp δRed₀ vP₀))
      (Sum.elim g₀ b₀, packReducedState bp δRed₀ vP₀) :=
  (contDiff_reducedKappaProd A bp vV δSlack pSpec qSpec).hasStrictFDerivAt (by simp)

end ReducedSmoothness

/-! ### 2. Implicit Power-Flow Solution Maps (`thm:dvdw`) -/

section ImplicitSolutionMaps

/-- Invertibility of the state Fréchet partial derivative of `reducedKappaProd` under
`NoVoltageCollapse`. -/
theorem isInvertible_stateDeriv_of_noVoltageCollapse
    {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    (fderiv ℝ (reducedKappaProd A bp vV δSlack pSpec qSpec)
        (Sum.elim g₀ b₀, packReducedState bp δRed₀ vP₀) ∘L
      ContinuousLinearMap.inr ℝ (R ⊕ R → ℝ)
        (Fin ((n - 1) + bp.pSet.card) → ℝ)).IsInvertible :=
  Analysis.isInvertible_inr_of_isUnit_det (by
    simpa only [stateJacobian_def] using (noVoltageCollapse_iff ..).mp hCollapse)

/-- Banach implicit reduced state map `(g, b) ↦ (δ_red(g, b), v_P(g, b))` solving
`reducedKappa = 0` near `(g₀, b₀)` under `NoVoltageCollapse`. -/
noncomputable def implicitReducedState {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    (R ⊕ R → ℝ) → Fin ((n - 1) + bp.pSet.card) → ℝ :=
  Analysis.implicitSolution
    (hasStrictFDerivAt_reducedKappaProd A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (isInvertible_stateDeriv_of_noVoltageCollapse hCollapse)

/-- Implicit PQ voltage-magnitude solution branch `v_P(g, b)`. -/
noncomputable def implicitVoltageMag {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (g b : R → ℝ) : Fin bp.pSet.card → ℝ :=
  unpackMagState bp (implicitReducedState hCollapse (Sum.elim g b))

/-- Implicit reduced non-slack voltage-angle solution branch `δ_red(g, b)`. -/
noncomputable def implicitAngleRed {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (g b : R → ℝ) : Fin (n - 1) → ℝ :=
  unpackAngleState bp (implicitReducedState hCollapse (Sum.elim g b))

/-- Full implicit nodal voltage-angle solution branch `δ(g, b)` including the fixed slack angle. -/
noncomputable def implicitAngle {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (g b : R → ℝ) : Fin n → ℝ :=
  assembleAngle bp δSlack (implicitAngleRed hCollapse g b)

/-- Full implicit rectangular complex nodal voltage solution branch
`x(g, b) = polarVoltage (assembleVoltageMag bp (v_P(g, b)) v_V) (δ(g, b))`. -/
noncomputable def implicitComplexVoltage {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (g b : R → ℝ) : Fin n → ℂ :=
  ElectricalNetwork.polarVoltage
    (assembleVoltageMag bp (implicitVoltageMag hCollapse g b) vV)
    (implicitAngle hCollapse g b)

theorem implicitReducedState_def {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    implicitReducedState hCollapse = Analysis.implicitSolution
      (hasStrictFDerivAt_reducedKappaProd A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
      (isInvertible_stateDeriv_of_noVoltageCollapse hCollapse) := by rfl

theorem implicitVoltageMag_def {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    implicitVoltageMag hCollapse = fun g b ↦
      unpackMagState bp (implicitReducedState hCollapse (Sum.elim g b)) := by rfl

@[simp, grind =]
theorem implicitVoltageMag_apply {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (g b : R → ℝ) (j : Fin bp.pSet.card) :
    implicitVoltageMag hCollapse g b j =
      unpackMagState bp (implicitReducedState hCollapse (Sum.elim g b)) j := by rfl

theorem implicitAngleRed_def {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    implicitAngleRed hCollapse = fun g b ↦
      unpackAngleState bp (implicitReducedState hCollapse (Sum.elim g b)) := by rfl

@[simp, grind =]
theorem implicitAngleRed_apply {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (g b : R → ℝ) (i : Fin (n - 1)) :
    implicitAngleRed hCollapse g b i =
      unpackAngleState bp (implicitReducedState hCollapse (Sum.elim g b)) i := by rfl

theorem implicitAngle_def {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    implicitAngle hCollapse = fun g b ↦
      assembleAngle bp δSlack (implicitAngleRed hCollapse g b) := by rfl

@[simp, grind =]
theorem implicitAngle_apply {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (g b : R → ℝ) (k : Fin n) :
    implicitAngle hCollapse g b k =
      assembleAngle bp δSlack (implicitAngleRed hCollapse g b) k := by rfl

theorem implicitComplexVoltage_def {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    implicitComplexVoltage hCollapse = fun g b ↦
      ElectricalNetwork.polarVoltage
        (assembleVoltageMag bp (implicitVoltageMag hCollapse g b) vV)
        (implicitAngle hCollapse g b) := by rfl

@[simp, grind =]
theorem implicitComplexVoltage_apply {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (g b : R → ℝ) (k : Fin n) :
    implicitComplexVoltage hCollapse g b k =
      ElectricalNetwork.polarVoltage
        (assembleVoltageMag bp (implicitVoltageMag hCollapse g b) vV)
        (implicitAngle hCollapse g b) k := by rfl

end ImplicitSolutionMaps

/-! ### 3. Theorem 1 (`thm:dvdw`) and Voltage Sensitivity Formulas -/

section TheoremDvdW

private def sumProdEquiv {R : Type*} : (R ⊕ R → ℝ) ≃L[ℝ] (R → ℝ) × (R → ℝ) :=
  ContinuousLinearEquiv.sumPiEquivProdPi ℝ R R (fun _ ↦ ℝ)

private lemma sumProdEquiv_symm_apply {R : Type*} (gb : (R → ℝ) × (R → ℝ)) :
    (sumProdEquiv (R := R)).symm gb = Sum.elim gb.1 gb.2 := by
  ext x
  rcases x with r | r <;> rfl

private def reducedStateSplitEquiv {n : ℕ} (bp : BusPartition n) :
    (Fin ((n - 1) + bp.pSet.card) → ℝ) ≃L[ℝ]
      (Fin (n - 1) → ℝ) × (Fin bp.pSet.card → ℝ) where
  toFun s := (unpackAngleState bp s, unpackMagState bp s)
  invFun p := packReducedState bp p.1 p.2
  left_inv s := packReducedState_unpack bp s
  right_inv p := Prod.ext (unpackAngleState_packReducedState bp p.1 p.2)
    (unpackMagState_packReducedState bp p.1 p.2)
  map_add' s t := by ext i <;> simp
  map_smul' c s := by ext i <;> simp
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · rw [continuous_pi_iff]
      intro i
      have hfn : (fun s : Fin ((n - 1) + bp.pSet.card) → ℝ ↦ unpackAngleState bp s i) =
          fun s ↦ s (finSumFinEquiv (Sum.inl i)) :=
        funext fun s ↦ unpackAngleState_apply bp s i
      rw [hfn]
      exact continuous_apply (finSumFinEquiv (Sum.inl i))
    · rw [continuous_pi_iff]
      intro j
      have hfn : (fun s : Fin ((n - 1) + bp.pSet.card) → ℝ ↦ unpackMagState bp s j) =
          fun s ↦ s (finSumFinEquiv (Sum.inr j)) :=
        funext fun s ↦ unpackMagState_apply bp s j
      rw [hfn]
      exact continuous_apply (finSumFinEquiv (Sum.inr j))
  continuous_invFun := by
    rw [continuous_pi_iff]
    intro k
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · have hfn : (fun p : (Fin (n - 1) → ℝ) × (Fin bp.pSet.card → ℝ) ↦
          packReducedState bp p.1 p.2 (finSumFinEquiv (Sum.inl i))) = fun p ↦ p.1 i :=
        funext fun p ↦ by simp
      rw [hfn]
      exact (continuous_apply i).comp continuous_fst
    · have hfn : (fun p : (Fin (n - 1) → ℝ) × (Fin bp.pSet.card → ℝ) ↦
          packReducedState bp p.1 p.2 (finSumFinEquiv (Sum.inr j))) = fun p ↦ p.2 j :=
        funext fun p ↦ by simp
      rw [hfn]
      exact (continuous_apply j).comp continuous_snd

private lemma reducedStateSplitEquiv_apply {n : ℕ} (bp : BusPartition n)
    (s : Fin ((n - 1) + bp.pSet.card) → ℝ) :
    reducedStateSplitEquiv bp s = (unpackAngleState bp s, unpackMagState bp s) :=
  rfl

private lemma reducedKappa_eq_reducedKappaProd {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix R (Fin n) ℂ) (bp : BusPartition n)
    (vV : Fin bp.vSet.card → ℝ) (δSlack : ℝ)
    (pSpec : Fin (n - 1) → ℝ) (qSpec : Fin bp.pSet.card → ℝ)
    (vP : Fin bp.pSet.card → ℝ) (δRed : Fin (n - 1) → ℝ) (g b : R → ℝ) :
    reducedKappa A bp vV δSlack pSpec qSpec vP δRed g b =
      reducedKappaProd A bp vV δSlack pSpec qSpec
        (Sum.elim g b, packReducedState bp δRed vP) := by
  rw [reducedKappaProd_apply, unpackMagState_packReducedState, unpackAngleState_packReducedState]
  have hg : (fun r ↦ Sum.elim g b (Sum.inl r)) = g := rfl
  have hb : (fun r ↦ Sum.elim g b (Sum.inr r)) = b := rfl
  rw [hg, hb]

/-- Theorem 1 (`\label{thm:dvdw}`, base-point identity): at `(g₀, b₀)`, all implicit voltage
branches agree with the nominal operating point. -/
theorem thm_dvdw_at_base {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    implicitVoltageMag hCollapse g₀ b₀ = vP₀ ∧
      implicitAngleRed hCollapse g₀ b₀ = δRed₀ ∧
      implicitAngle hCollapse g₀ b₀ = assembleAngle bp δSlack δRed₀ ∧
      implicitComplexVoltage hCollapse g₀ b₀ =
        ElectricalNetwork.polarVoltage
          (assembleVoltageMag bp vP₀ vV) (assembleAngle bp δSlack δRed₀) := by
  have hbase : implicitReducedState hCollapse (Sum.elim g₀ b₀) =
      packReducedState bp δRed₀ vP₀ := by
    rw [implicitReducedState_def]
    exact Analysis.implicitSolution_apply_self _ _
  have hv : implicitVoltageMag hCollapse g₀ b₀ = vP₀ := by
    ext j; rw [implicitVoltageMag_apply, hbase, unpackMagState_packReducedState]
  have hδr : implicitAngleRed hCollapse g₀ b₀ = δRed₀ := by
    ext i; rw [implicitAngleRed_apply, hbase, unpackAngleState_packReducedState]
  have hδ : implicitAngle hCollapse g₀ b₀ = assembleAngle bp δSlack δRed₀ := by
    ext k; rw [implicitAngle_apply, hδr]
  refine ⟨hv, hδr, hδ, ?_⟩
  ext k
  rw [implicitComplexVoltage_apply, hv, hδ]

/-- Theorem 1 (`\label{thm:dvdw}`, local solution property): on a neighborhood of `(g₀, b₀)`,
`(implicitVoltageMag, implicitAngleRed)` solves `reducedKappa = 0`. -/
theorem thm_dvdw_eventually_solves {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hSol : reducedKappa A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀ = 0)
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    ∀ᶠ gb : (R → ℝ) × (R → ℝ) in nhds (g₀, b₀),
      reducedKappa A bp vV δSlack pSpec qSpec
        (implicitVoltageMag hCollapse gb.1 gb.2)
        (implicitAngleRed hCollapse gb.1 gb.2) gb.1 gb.2 = 0 := by
  have hev := Analysis.eventually_implicitSolution_eq
    (hasStrictFDerivAt_reducedKappaProd A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (isInvertible_stateDeriv_of_noVoltageCollapse hCollapse)
  have hsymm : (fun gb : (R → ℝ) × (R → ℝ) ↦ Sum.elim gb.1 gb.2) =
      ⇑(sumProdEquiv (R := R)).symm := funext fun gb ↦ (sumProdEquiv_symm_apply gb).symm
  have htend : Tendsto (fun gb : (R → ℝ) × (R → ℝ) ↦ Sum.elim gb.1 gb.2)
      (nhds (g₀, b₀)) (nhds (Sum.elim g₀ b₀)) := by
    rw [hsymm]
    exact ((sumProdEquiv (R := R)).symm.continuous.continuousAt (x := (g₀, b₀))).tendsto
  filter_upwards [htend.eventually hev] with gb hgb
  rw [← implicitReducedState_def hCollapse] at hgb
  rw [reducedKappa_eq_reducedKappaProd]
  have hpack : packReducedState bp (implicitAngleRed hCollapse gb.1 gb.2)
      (implicitVoltageMag hCollapse gb.1 gb.2) =
      implicitReducedState hCollapse (Sum.elim gb.1 gb.2) := by
    rw [implicitAngleRed_def, implicitVoltageMag_def, packReducedState_unpack]
  rw [hpack, hgb, ← reducedKappa_eq_reducedKappaProd, hSol]

/-- Theorem 1 (`\label{thm:dvdw}`, local uniqueness): on a neighborhood of
`((g₀, b₀), (vP₀, δRed₀))`, `reducedKappa vP δRed g b = 0` holds iff
`(vP, δRed) = (implicitVoltageMag ... g b, implicitAngleRed ... g b)`. -/
theorem thm_dvdw_eventually_eq_iff {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hSol : reducedKappa A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀ = 0)
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    ∀ᶠ z : ((R → ℝ) × (R → ℝ)) × (Fin bp.pSet.card → ℝ) × (Fin (n - 1) → ℝ) in
        nhds ((g₀, b₀), (vP₀, δRed₀)),
      reducedKappa A bp vV δSlack pSpec qSpec z.2.1 z.2.2 z.1.1 z.1.2 = 0 ↔
        z.2 = (implicitVoltageMag hCollapse z.1.1 z.1.2,
          implicitAngleRed hCollapse z.1.1 z.1.2) := by
  have hev := Analysis.eventually_eq_implicitSolution_iff
    (hasStrictFDerivAt_reducedKappaProd A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (isInvertible_stateDeriv_of_noVoltageCollapse hCollapse)
  let Φ : ((R → ℝ) × (R → ℝ)) × (Fin bp.pSet.card → ℝ) × (Fin (n - 1) → ℝ) →
      (R ⊕ R → ℝ) × (Fin ((n - 1) + bp.pSet.card) → ℝ) :=
    fun z ↦ ((sumProdEquiv (R := R)).symm z.1,
      (reducedStateSplitEquiv bp).symm (z.2.2, z.2.1))
  have hΦ_cont : Continuous Φ :=
    ((sumProdEquiv (R := R)).symm.continuous.comp continuous_fst).prodMk
      ((reducedStateSplitEquiv bp).symm.continuous.comp
        ((continuous_snd.comp continuous_snd).prodMk
          (continuous_fst.comp continuous_snd)))
  have hΦ_at : Φ ((g₀, b₀), (vP₀, δRed₀)) = (Sum.elim g₀ b₀, packReducedState bp δRed₀ vP₀) := by
    refine Prod.ext (sumProdEquiv_symm_apply (g₀, b₀)) ?_
    apply (reducedStateSplitEquiv bp).injective
    simp only [Φ, ContinuousLinearEquiv.apply_symm_apply, reducedStateSplitEquiv_apply,
      unpackAngleState_packReducedState, unpackMagState_packReducedState]
  have htend : Tendsto Φ (nhds ((g₀, b₀), (vP₀, δRed₀)))
      (nhds (Sum.elim g₀ b₀, packReducedState bp δRed₀ vP₀)) :=
    hΦ_at ▸ hΦ_cont.continuousAt.tendsto
  filter_upwards [htend.eventually hev] with z hz
  have hΦ_eq : Φ z = (Sum.elim z.1.1 z.1.2, packReducedState bp z.2.2 z.2.1) := by
    refine Prod.ext (sumProdEquiv_symm_apply z.1) ?_
    apply (reducedStateSplitEquiv bp).injective
    simp only [Φ, ContinuousLinearEquiv.apply_symm_apply, reducedStateSplitEquiv_apply,
      unpackAngleState_packReducedState, unpackMagState_packReducedState]
  rw [hΦ_eq] at hz
  rw [← reducedKappa_eq_reducedKappaProd, ← reducedKappa_eq_reducedKappaProd, hSol] at hz
  rw [hz, ← implicitReducedState_def hCollapse]
  constructor
  · intro heq
    have hv : z.2.1 = implicitVoltageMag hCollapse z.1.1 z.1.2 := by
      ext j; rw [implicitVoltageMag_apply, heq, unpackMagState_packReducedState]
    have hδ : z.2.2 = implicitAngleRed hCollapse z.1.1 z.1.2 := by
      ext i; rw [implicitAngleRed_apply, heq, unpackAngleState_packReducedState]
    exact Prod.ext hv hδ
  · intro heq
    have hv : implicitVoltageMag hCollapse z.1.1 z.1.2 = z.2.1 := congrArg Prod.fst heq.symm
    have hδ : implicitAngleRed hCollapse z.1.1 z.1.2 = z.2.2 := congrArg Prod.snd heq.symm
    rw [← hv, ← hδ, implicitVoltageMag_def, implicitAngleRed_def, packReducedState_unpack]

/-- Theorem 1 (`\label{thm:dvdw}`, $C^\infty$ regularity): the solution branch
`(g, b) ↦ (implicitAngleRed ... g b, implicitVoltageMag ... g b)` is $C^\infty$ at `(g₀, b₀)`. -/
theorem thm_dvdw_contDiffAt {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    ContDiffAt ℝ ⊤
      (fun gb : (R → ℝ) × (R → ℝ) ↦
        (implicitAngleRed hCollapse gb.1 gb.2, implicitVoltageMag hCollapse gb.1 gb.2))
      (g₀, b₀) := by
  have hsol_cd : ContDiffAt ℝ ⊤ (implicitReducedState hCollapse) (Sum.elim g₀ b₀) := by
    rw [implicitReducedState_def]
    exact Analysis.contDiffAt_implicitSolution
      (hasStrictFDerivAt_reducedKappaProd A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
      (isInvertible_stateDeriv_of_noVoltageCollapse hCollapse)
      (contDiff_reducedKappaProd A bp vV δSlack pSpec qSpec).contDiffAt (by simp)
  have hinner : ContDiffAt ℝ ⊤
      ((implicitReducedState hCollapse) ∘ (sumProdEquiv (R := R)).symm) (g₀, b₀) := by
    rw [← sumProdEquiv_symm_apply (g₀, b₀)] at hsol_cd
    exact hsol_cd.comp (g₀, b₀) (sumProdEquiv (R := R)).symm.contDiff.contDiffAt
  have hcomp : ContDiffAt ℝ ⊤
      ((reducedStateSplitEquiv bp) ∘ (implicitReducedState hCollapse) ∘
        (sumProdEquiv (R := R)).symm)
      (g₀, b₀) :=
    (reducedStateSplitEquiv bp).contDiff.contDiffAt.comp (g₀, b₀) hinner
  have hfun :
      ((reducedStateSplitEquiv bp) ∘ (implicitReducedState hCollapse) ∘
        (sumProdEquiv (R := R)).symm) =
      fun gb : (R → ℝ) × (R → ℝ) ↦
        (implicitAngleRed hCollapse gb.1 gb.2, implicitVoltageMag hCollapse gb.1 gb.2) := by
    ext gb i
    · simp [Function.comp_def, reducedStateSplitEquiv_apply, sumProdEquiv_symm_apply]
    · simp [Function.comp_def, reducedStateSplitEquiv_apply, sumProdEquiv_symm_apply]
  rwa [← hfun]

/-- Theorem 1 (`\label{thm:dvdw}`, strict Fréchet differentiability): the solution branch
`(g, b) ↦ (implicitAngleRed ... g b, implicitVoltageMag ... g b)` is strictly Fréchet
differentiable at `(g₀, b₀)`. -/
theorem thm_dvdw_hasStrictFDerivAt {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    HasStrictFDerivAt
      (fun gb : (R → ℝ) × (R → ℝ) ↦
        (implicitAngleRed hCollapse gb.1 gb.2, implicitVoltageMag hCollapse gb.1 gb.2))
      (fderiv ℝ
        (fun gb : (R → ℝ) × (R → ℝ) ↦
          (implicitAngleRed hCollapse gb.1 gb.2, implicitVoltageMag hCollapse gb.1 gb.2))
        (g₀, b₀))
      (g₀, b₀) :=
  (thm_dvdw_contDiffAt hCollapse).hasStrictFDerivAt_fderiv (by simp)

/-- Theorem 1, Eq. (13): entrywise coordinate
sensitivity matrix identity
`[∂δ_red/∂g  ∂δ_red/∂b; ∂v_P/∂g  ∂v_P/∂b] = -(stateJacobian)⁻¹ * paramJacobian`. -/
theorem thm_dvdw_jacobian_eq {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    let J := stateJacobian A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀
    let K := paramJacobian A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀
    let sens := -(J⁻¹ * K)
    (∀ (i : Fin (n - 1)) (r : R),
      deriv (fun t ↦ implicitAngleRed hCollapse (Function.update g₀ r t) b₀ i) (g₀ r) =
        sens (finSumFinEquiv (Sum.inl i)) (Sum.inl r) ∧
      deriv (fun t ↦ implicitAngleRed hCollapse g₀ (Function.update b₀ r t) i) (b₀ r) =
        sens (finSumFinEquiv (Sum.inl i)) (Sum.inr r)) ∧
    (∀ (j : Fin bp.pSet.card) (r : R),
      deriv (fun t ↦ implicitVoltageMag hCollapse (Function.update g₀ r t) b₀ j) (g₀ r) =
        sens (finSumFinEquiv (Sum.inr j)) (Sum.inl r) ∧
      deriv (fun t ↦ implicitVoltageMag hCollapse g₀ (Function.update b₀ r t) j) (b₀ r) =
        sens (finSumFinEquiv (Sum.inr j)) (Sum.inr r)) := by
  have hcd : ContDiffAt ℝ ⊤ (implicitReducedState hCollapse) (Sum.elim g₀ b₀) := by
    rw [implicitReducedState_def]
    exact Analysis.contDiffAt_implicitSolution
      (hasStrictFDerivAt_reducedKappaProd A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
      (isInvertible_stateDeriv_of_noVoltageCollapse hCollapse)
      (contDiff_reducedKappaProd A bp vV δSlack pSpec qSpec).contDiffAt (by simp)
  have hdiff : DifferentiableAt ℝ (implicitReducedState hCollapse) (Sum.elim g₀ b₀) :=
    hcd.differentiableAt (by simp)
  have hJx : IsUnit
      (Matrix.of fun r c : Fin ((n - 1) + bp.pSet.card) ↦
        fderiv ℝ (reducedKappaProd A bp vV δSlack pSpec qSpec)
          (Sum.elim g₀ b₀, packReducedState bp δRed₀ vP₀) (0, Pi.single c 1) r).det := by
    simpa only [stateJacobian_def] using (noVoltageCollapse_iff ..).mp hCollapse
  have hcoord : ∀ (row : Fin ((n - 1) + bp.pSet.card)) (col : R ⊕ R),
      fderiv ℝ (implicitReducedState hCollapse) (Sum.elim g₀ b₀) (Pi.single col 1) row =
        (-((stateJacobian A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)⁻¹ *
          paramJacobian A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)) row col := by
    intro row col
    rw [implicitReducedState_def, stateJacobian_def, paramJacobian_def]
    exact Analysis.fderiv_implicitSolution_coord_eq
      (hasStrictFDerivAt_reducedKappaProd A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
      hJx row col
  have hderiv_g : ∀ (row : Fin ((n - 1) + bp.pSet.card)) (r : R),
      deriv (fun t ↦ implicitReducedState hCollapse (Sum.elim (Function.update g₀ r t) b₀) row)
          (g₀ r) =
        (-((stateJacobian A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)⁻¹ *
          paramJacobian A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)) row (Sum.inl r) := by
    intro row r
    have hcurve : HasDerivAt (fun t : ℝ ↦ Sum.elim (Function.update g₀ r t) b₀)
        (Pi.single (Sum.inl r) (1 : ℝ)) (g₀ r) := by
      rw [hasDerivAt_pi]
      intro c
      rcases c with r' | r'
      · by_cases hr : r' = r
        · subst hr; simp only [Sum.elim_inl, Function.update_self, Pi.single_eq_same]
          exact hasDerivAt_id (g₀ r')
        · simp [hr, hasDerivAt_const]
      · simp [hasDerivAt_const]
    have heval : Sum.elim (Function.update g₀ r (g₀ r)) b₀ = Sum.elim g₀ b₀ := by
      simp [Function.update_eq_self]
    have hproj := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin ((n - 1) + bp.pSet.card) ↦ ℝ) row).hasFDerivAt.comp
        (Sum.elim g₀ b₀) hdiff.hasFDerivAt
    rw [← heval] at hproj
    have hcomp := hproj.comp_hasDerivAt (g₀ r) hcurve
    simp only [Function.comp_def, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      heval] at hcomp
    rw [hcomp.deriv]
    exact hcoord row (Sum.inl r)
  have hderiv_b : ∀ (row : Fin ((n - 1) + bp.pSet.card)) (r : R),
      deriv (fun t ↦ implicitReducedState hCollapse (Sum.elim g₀ (Function.update b₀ r t)) row)
          (b₀ r) =
        (-((stateJacobian A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)⁻¹ *
          paramJacobian A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)) row (Sum.inr r) := by
    intro row r
    have hcurve : HasDerivAt (fun t : ℝ ↦ Sum.elim g₀ (Function.update b₀ r t))
        (Pi.single (Sum.inr r) (1 : ℝ)) (b₀ r) := by
      rw [hasDerivAt_pi]
      intro c
      rcases c with r' | r'
      · simp [hasDerivAt_const]
      · by_cases hr : r' = r
        · subst hr; simp only [Sum.elim_inr, Function.update_self, Pi.single_eq_same]
          exact hasDerivAt_id (b₀ r')
        · simp [hr, hasDerivAt_const]
    have heval : Sum.elim g₀ (Function.update b₀ r (b₀ r)) = Sum.elim g₀ b₀ := by
      simp [Function.update_eq_self]
    have hproj := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin ((n - 1) + bp.pSet.card) ↦ ℝ) row).hasFDerivAt.comp
        (Sum.elim g₀ b₀) hdiff.hasFDerivAt
    rw [← heval] at hproj
    have hcomp := hproj.comp_hasDerivAt (b₀ r) hcurve
    simp only [Function.comp_def, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      heval] at hcomp
    rw [hcomp.deriv]
    exact hcoord row (Sum.inr r)
  refine ⟨fun i r ↦ ⟨?_, ?_⟩, fun j r ↦ ⟨?_, ?_⟩⟩
  · simpa only [implicitAngleRed_apply, unpackAngleState_apply] using
      hderiv_g (finSumFinEquiv (Sum.inl i)) r
  · simpa only [implicitAngleRed_apply, unpackAngleState_apply] using
      hderiv_b (finSumFinEquiv (Sum.inl i)) r
  · simpa only [implicitVoltageMag_apply, unpackMagState_apply] using
      hderiv_g (finSumFinEquiv (Sum.inr j)) r
  · simpa only [implicitVoltageMag_apply, unpackMagState_apply] using
      hderiv_b (finSumFinEquiv (Sum.inr j)) r

end TheoremDvdW

/-! ### 4. Wirtinger Voltage Sensitivities (Eqs. (14a)--(14d)) and Complex Voltage Jacobians -/

section WirtingerSensitivities

private lemma contDiffAt_implicitAngleRed {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    ContDiffAt ℝ ⊤
      (fun w : R → ℂ ↦ implicitAngleRed hCollapse (fun r ↦ (w r).re) (fun r ↦ (w r).im))
      (complexWeightOfReal g₀ b₀) := by
  let L : (R → ℂ) →L[ℝ] (R → ℝ) × (R → ℝ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun r ↦ Complex.reCLM.comp (ContinuousLinearMap.proj r))
      (ContinuousLinearMap.pi fun r ↦ Complex.imCLM.comp (ContinuousLinearMap.proj r))
  have hL : ∀ w : R → ℂ, L w = (fun r ↦ (w r).re, fun r ↦ (w r).im) := fun w ↦ by
    ext r <;> rfl
  have hEval : L (complexWeightOfReal g₀ b₀) = (g₀, b₀) := by
    rw [hL]; ext r <;> simp
  have hfst := (thm_dvdw_contDiffAt hCollapse).fst
  rw [← hEval] at hfst
  have hcd := hfst.comp (complexWeightOfReal g₀ b₀) L.contDiff.contDiffAt
  refine hcd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [hL]

private lemma contDiffAt_implicitVoltageMag {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    ContDiffAt ℝ ⊤
      (fun w : R → ℂ ↦ implicitVoltageMag hCollapse (fun r ↦ (w r).re) (fun r ↦ (w r).im))
      (complexWeightOfReal g₀ b₀) := by
  let L : (R → ℂ) →L[ℝ] (R → ℝ) × (R → ℝ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun r ↦ Complex.reCLM.comp (ContinuousLinearMap.proj r))
      (ContinuousLinearMap.pi fun r ↦ Complex.imCLM.comp (ContinuousLinearMap.proj r))
  have hL : ∀ w : R → ℂ, L w = (fun r ↦ (w r).re, fun r ↦ (w r).im) := fun w ↦ by
    ext r <;> rfl
  have hEval : L (complexWeightOfReal g₀ b₀) = (g₀, b₀) := by
    rw [hL]; ext r <;> simp
  have hsnd := (thm_dvdw_contDiffAt hCollapse).snd
  rw [← hEval] at hsnd
  have hcd := hsnd.comp (complexWeightOfReal g₀ b₀) L.contDiff.contDiffAt
  refine hcd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [hL]

private lemma contDiffAt_implicitAngle {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    ContDiffAt ℝ ⊤
      (fun w : R → ℂ ↦ implicitAngle hCollapse (fun r ↦ (w r).re) (fun r ↦ (w r).im))
      (complexWeightOfReal g₀ b₀) := by
  rw [contDiffAt_pi]
  intro k
  by_cases hk : k = bp.slack
  · subst hk
    simp only [implicitAngle_apply, assembleAngle_slack]
    exact contDiffAt_const
  · simp only [implicitAngle_apply, assembleAngle_of_ne bp δSlack _ hk]
    exact (contDiffAt_pi.mp (contDiffAt_implicitAngleRed hCollapse))
      (bp.nonSlackOrder.symm ⟨k, hk⟩)

/-- Differentiability of the complexified implicit voltage branch `w ↦ implicitComplexVoltage ...
(re ∘ w) (im ∘ w)` at `w₀ = g₀ + i b₀`. -/
theorem differentiableAt_implicitComplexVoltage
    {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    DifferentiableAt ℝ
      (fun w : R → ℂ ↦ implicitComplexVoltage hCollapse (fun r ↦ (w r).re) (fun r ↦ (w r).im))
      (complexWeightOfReal g₀ b₀) := by
  have hv_cd : ContDiffAt ℝ ⊤
      (fun w : R → ℂ ↦
        assembleVoltageMag bp (implicitVoltageMag hCollapse (fun r ↦ (w r).re) (fun r ↦ (w r).im))
          vV)
      (complexWeightOfReal g₀ b₀) := by
    rw [contDiffAt_pi]
    intro k
    by_cases hk : k ∈ bp.pSet
    · simp only [assembleVoltageMag_apply_mem_pSet bp _ vV hk]
      exact (contDiffAt_pi.mp (contDiffAt_implicitVoltageMag hCollapse))
        (bp.pOrder.symm ⟨k, hk⟩)
    · have hv : k ∈ bp.vSet :=
        (Finset.mem_union.mp (bp.union_univ ▸ Finset.mem_univ k)).resolve_right hk
      simp only [assembleVoltageMag_apply_mem_vSet bp _ vV hv]
      exact contDiffAt_const
  have hδ_cd := contDiffAt_implicitAngle hCollapse
  rw [differentiableAt_pi]
  intro k
  simp only [implicitComplexVoltage_apply, ElectricalNetwork.polarVoltage_apply]
  have hv_diff : DifferentiableAt ℝ
      (fun w : R → ℂ ↦
        ((assembleVoltageMag bp
          (implicitVoltageMag hCollapse (fun r ↦ (w r).re) (fun r ↦ (w r).im)) vV k : ℝ) : ℂ))
      (complexWeightOfReal g₀ b₀) :=
    Complex.ofRealCLM.differentiableAt.comp _
      ((contDiffAt_pi.mp hv_cd k).differentiableAt (by simp))
  have hδ_diff : DifferentiableAt ℝ
      (fun w : R → ℂ ↦
        Complex.I * ((implicitAngle hCollapse (fun r ↦ (w r).re) (fun r ↦ (w r).im) k : ℝ) : ℂ))
      (complexWeightOfReal g₀ b₀) :=
    (Complex.ofRealCLM.differentiableAt.comp _
      ((contDiffAt_pi.mp hδ_cd k).differentiableAt (by simp))).const_mul Complex.I
  exact hv_diff.mul hδ_diff.cexp

private lemma fun_update_re_eq {R : Type*} [DecidableEq R] (g₀ b₀ : R → ℝ) (r : R) (t : ℝ) :
    (fun s ↦
      (Function.update (complexWeightOfReal g₀ b₀) r
        ((t : ℂ) + Complex.I * (b₀ r : ℂ)) s).re) =
      Function.update g₀ r t := by
  ext s
  by_cases hs : s = r
  · subst hs; simp
  · simp [hs]

private lemma fun_update_re_im_eq {R : Type*} [DecidableEq R] (g₀ b₀ : R → ℝ) (r : R) (t : ℝ) :
    (fun s ↦
      (Function.update (complexWeightOfReal g₀ b₀) r
        ((t : ℂ) + Complex.I * (b₀ r : ℂ)) s).im) =
      b₀ := by
  ext s
  by_cases hs : s = r
  · subst hs; simp
  · simp [hs]

private lemma fun_update_im_re_eq {R : Type*} [DecidableEq R] (g₀ b₀ : R → ℝ) (r : R) (t : ℝ) :
    (fun s ↦
      (Function.update (complexWeightOfReal g₀ b₀) r
        ((g₀ r : ℂ) + Complex.I * (t : ℂ)) s).re) =
      g₀ := by
  ext s
  by_cases hs : s = r
  · subst hs; simp
  · simp [hs]

private lemma fun_update_im_eq {R : Type*} [DecidableEq R] (g₀ b₀ : R → ℝ) (r : R) (t : ℝ) :
    (fun s ↦
      (Function.update (complexWeightOfReal g₀ b₀) r
        ((g₀ r : ℂ) + Complex.I * (t : ℂ)) s).im) =
      Function.update b₀ r t := by
  ext s
  by_cases hs : s = r
  · subst hs; simp
  · simp [hs]

private lemma differentiableAt_update_re {R : Type*} [Finite R] [DecidableEq R]
    (φ : (R → ℝ) → (R → ℝ) → ℝ) {g₀ b₀ : R → ℝ} (r : R)
    (hφ : let _ := Fintype.ofFinite R
      DifferentiableAt ℝ (fun w : R → ℂ ↦ φ (fun s ↦ (w s).re) (fun s ↦ (w s).im))
        (complexWeightOfReal g₀ b₀)) :
    DifferentiableAt ℝ (fun t : ℝ ↦ φ (Function.update g₀ r t) b₀) (g₀ r) := by
  let _ := Fintype.ofFinite R
  have hline : HasDerivAt
      (fun t : ℝ ↦
        Function.update (complexWeightOfReal g₀ b₀) r ((t : ℂ) + Complex.I * (b₀ r : ℂ)))
      (Pi.single r (1 : ℂ)) (g₀ r) := by
    rw [hasDerivAt_pi]
    intro s
    by_cases hs : s = r
    · subst hs
      simp only [Function.update_self, Pi.single_eq_same]
      have hre : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (g₀ s) :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (g₀ s) (hasDerivAt_id (g₀ s))).congr_deriv
          (by simp)
      simpa using hre.add_const (Complex.I * (b₀ s : ℂ))
    · simp [hs, hasDerivAt_const]
  have heval :
      Function.update (complexWeightOfReal g₀ b₀) r ((g₀ r : ℂ) + Complex.I * (b₀ r : ℂ)) =
        complexWeightOfReal g₀ b₀ := by
    ext s
    by_cases hs : s = r
    · subst hs; simp
    · simp [hs]
  have hF : HasFDerivAt (fun w : R → ℂ ↦ φ (fun s ↦ (w s).re) (fun s ↦ (w s).im))
      (fderiv ℝ (fun w : R → ℂ ↦ φ (fun s ↦ (w s).re) (fun s ↦ (w s).im))
        (complexWeightOfReal g₀ b₀))
      (Function.update (complexWeightOfReal g₀ b₀) r
        ((g₀ r : ℂ) + Complex.I * (b₀ r : ℂ))) := by
    rw [heval]
    exact hφ.hasFDerivAt
  have hcomp := hF.comp_hasDerivAt (g₀ r) hline
  simpa only [Function.comp_def, fun_update_re_eq, fun_update_re_im_eq] using hcomp.differentiableAt

private lemma differentiableAt_update_im {R : Type*} [Finite R] [DecidableEq R]
    (φ : (R → ℝ) → (R → ℝ) → ℝ) {g₀ b₀ : R → ℝ} (r : R)
    (hφ : let _ := Fintype.ofFinite R
      DifferentiableAt ℝ (fun w : R → ℂ ↦ φ (fun s ↦ (w s).re) (fun s ↦ (w s).im))
        (complexWeightOfReal g₀ b₀)) :
    DifferentiableAt ℝ (fun t : ℝ ↦ φ g₀ (Function.update b₀ r t)) (b₀ r) := by
  let _ := Fintype.ofFinite R
  have hline : HasDerivAt
      (fun t : ℝ ↦
        Function.update (complexWeightOfReal g₀ b₀) r ((g₀ r : ℂ) + Complex.I * (t : ℂ)))
      (Pi.single r Complex.I) (b₀ r) := by
    rw [hasDerivAt_pi]
    intro s
    by_cases hs : s = r
    · subst hs
      simp only [Function.update_self, Pi.single_eq_same]
      have him : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 (b₀ s) :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (b₀ s) (hasDerivAt_id (b₀ s))).congr_deriv
          (by simp)
      simpa using (him.const_mul Complex.I).const_add (g₀ s : ℂ)
    · simp [hs, hasDerivAt_const]
  have heval :
      Function.update (complexWeightOfReal g₀ b₀) r ((g₀ r : ℂ) + Complex.I * (b₀ r : ℂ)) =
        complexWeightOfReal g₀ b₀ := by
    ext s
    by_cases hs : s = r
    · subst hs; simp
    · simp [hs]
  have hF : HasFDerivAt (fun w : R → ℂ ↦ φ (fun s ↦ (w s).re) (fun s ↦ (w s).im))
      (fderiv ℝ (fun w : R → ℂ ↦ φ (fun s ↦ (w s).re) (fun s ↦ (w s).im))
        (complexWeightOfReal g₀ b₀))
      (Function.update (complexWeightOfReal g₀ b₀) r
        ((g₀ r : ℂ) + Complex.I * (b₀ r : ℂ))) := by
    rw [heval]
    exact hφ.hasFDerivAt
  have hcomp := hF.comp_hasDerivAt (b₀ r) hline
  simpa only [Function.comp_def, fun_update_im_re_eq, fun_update_im_eq] using hcomp.differentiableAt

private lemma deriv_ofReal_comp {φ : ℝ → ℝ} {x : ℝ} (hφ : DifferentiableAt ℝ φ x) :
    deriv (fun t : ℝ ↦ (φ t : ℂ)) x = ((deriv φ x : ℝ) : ℂ) :=
  (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hφ.hasDerivAt).deriv

/-- Theorem 1, Eqs. (14a)--(14d): coordinate Wirtinger sensitivities of the implicit nodal angles
`δ_i(w)` and PQ voltage magnitudes `(v_P)_j(w)` with respect to `w_r = g_r + i b_r` and
`\bar{w}_r` at `w₀ = g₀ + i b₀`. -/
theorem thm_dvdw_wirtinger {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀) :
    let w₀ : R → ℂ := complexWeightOfReal g₀ b₀
    let δW : Fin n → (R → ℂ) → ℂ :=
      fun i w ↦ (implicitAngle hCollapse (fun r ↦ (w r).re) (fun r ↦ (w r).im) i : ℂ)
    let vPW : Fin bp.pSet.card → (R → ℂ) → ℂ :=
      fun j w ↦ (implicitVoltageMag hCollapse (fun r ↦ (w r).re) (fun r ↦ (w r).im) j : ℂ)
    (∀ (i : Fin n) (r : R),
      Complex.wirtingerCoord (δW i) w₀ r =
        (2 : ℂ)⁻¹ *
          ((deriv (fun t : ℝ ↦ implicitAngle hCollapse (Function.update g₀ r t) b₀ i)
              (g₀ r) : ℂ) -
            Complex.I *
              (deriv (fun t : ℝ ↦ implicitAngle hCollapse g₀ (Function.update b₀ r t) i)
                (b₀ r) : ℂ)) ∧
      Complex.conjWirtingerCoord (δW i) w₀ r =
        (2 : ℂ)⁻¹ *
          ((deriv (fun t : ℝ ↦ implicitAngle hCollapse (Function.update g₀ r t) b₀ i)
              (g₀ r) : ℂ) +
            Complex.I *
              (deriv (fun t : ℝ ↦ implicitAngle hCollapse g₀ (Function.update b₀ r t) i)
                (b₀ r) : ℂ))) ∧
    (∀ (j : Fin bp.pSet.card) (r : R),
      Complex.wirtingerCoord (vPW j) w₀ r =
        (2 : ℂ)⁻¹ *
          ((deriv (fun t : ℝ ↦ implicitVoltageMag hCollapse (Function.update g₀ r t) b₀ j)
              (g₀ r) : ℂ) -
            Complex.I *
              (deriv (fun t : ℝ ↦ implicitVoltageMag hCollapse g₀ (Function.update b₀ r t) j)
                (b₀ r) : ℂ)) ∧
      Complex.conjWirtingerCoord (vPW j) w₀ r =
        (2 : ℂ)⁻¹ *
          ((deriv (fun t : ℝ ↦ implicitVoltageMag hCollapse (Function.update g₀ r t) b₀ j)
              (g₀ r) : ℂ) +
            Complex.I *
              (deriv (fun t : ℝ ↦ implicitVoltageMag hCollapse g₀ (Function.update b₀ r t) j)
                (b₀ r) : ℂ))) := by
  have hδ_cd := contDiffAt_implicitAngle hCollapse
  have hv_cd := contDiffAt_implicitVoltageMag hCollapse
  have hδ_diff : ∀ i : Fin n, DifferentiableAt ℝ
      (fun w : R → ℂ ↦ implicitAngle hCollapse (fun s ↦ (w s).re) (fun s ↦ (w s).im) i)
      (complexWeightOfReal g₀ b₀) :=
    fun i ↦ (contDiffAt_pi.mp hδ_cd i).differentiableAt (by simp)
  have hv_diff : ∀ j : Fin bp.pSet.card, DifferentiableAt ℝ
      (fun w : R → ℂ ↦ implicitVoltageMag hCollapse (fun s ↦ (w s).re) (fun s ↦ (w s).im) j)
      (complexWeightOfReal g₀ b₀) :=
    fun j ↦ (contDiffAt_pi.mp hv_cd j).differentiableAt (by simp)
  refine ⟨fun i r ↦ ?_, fun j r ↦ ?_⟩
  · have hφ_diff : DifferentiableAt ℝ
        (fun w : R → ℂ ↦
          (implicitAngle hCollapse (fun s ↦ (w s).re) (fun s ↦ (w s).im) i : ℂ))
        (complexWeightOfReal g₀ b₀) :=
      Complex.ofRealCLM.differentiableAt.comp _ (hδ_diff i)
    have hre_line :=
      differentiableAt_update_re (fun g b ↦ implicitAngle hCollapse g b i) r (hδ_diff i)
    have him_line :=
      differentiableAt_update_im (fun g b ↦ implicitAngle hCollapse g b i) r (hδ_diff i)
    constructor
    · rw [Complex.wirtingerCoord_eq_deriv_real_sub_I_mul_imag hφ_diff r]
      simp only [complexWeightOfReal_re, complexWeightOfReal_im, fun_update_re_eq,
        fun_update_re_im_eq, fun_update_im_re_eq, fun_update_im_eq,
        deriv_ofReal_comp hre_line, deriv_ofReal_comp him_line]
    · rw [Complex.conjWirtingerCoord_eq_deriv_real_add_I_mul_imag hφ_diff r]
      simp only [complexWeightOfReal_re, complexWeightOfReal_im, fun_update_re_eq,
        fun_update_re_im_eq, fun_update_im_re_eq, fun_update_im_eq,
        deriv_ofReal_comp hre_line, deriv_ofReal_comp him_line]
  · have hφ_diff : DifferentiableAt ℝ
        (fun w : R → ℂ ↦
          (implicitVoltageMag hCollapse (fun s ↦ (w s).re) (fun s ↦ (w s).im) j : ℂ))
        (complexWeightOfReal g₀ b₀) :=
      Complex.ofRealCLM.differentiableAt.comp _ (hv_diff j)
    have hre_line :=
      differentiableAt_update_re (fun g b ↦ implicitVoltageMag hCollapse g b j) r (hv_diff j)
    have him_line :=
      differentiableAt_update_im (fun g b ↦ implicitVoltageMag hCollapse g b j) r (hv_diff j)
    constructor
    · rw [Complex.wirtingerCoord_eq_deriv_real_sub_I_mul_imag hφ_diff r]
      simp only [complexWeightOfReal_re, complexWeightOfReal_im, fun_update_re_eq,
        fun_update_re_im_eq, fun_update_im_re_eq, fun_update_im_eq,
        deriv_ofReal_comp hre_line, deriv_ofReal_comp him_line]
    · rw [Complex.conjWirtingerCoord_eq_deriv_real_add_I_mul_imag hφ_diff r]
      simp only [complexWeightOfReal_re, complexWeightOfReal_im, fun_update_re_eq,
        fun_update_re_im_eq, fun_update_im_re_eq, fun_update_im_eq,
        deriv_ofReal_comp hre_line, deriv_ofReal_comp him_line]

/-- Entrywise Wirtinger Jacobian `∂x_i/∂w_r` of the rectangular complex bus voltage map
`w ↦ implicitComplexVoltage ... (re ∘ w) (im ∘ w)` in terms of its real and imaginary
admittance partial derivatives. -/
theorem wirtingerJacobian_implicitComplexVoltage
    {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (i : Fin n) (r : R) :
    Complex.wirtingerJacobian
        (fun w : R → ℂ ↦ implicitComplexVoltage hCollapse (fun s ↦ (w s).re) (fun s ↦ (w s).im))
        (complexWeightOfReal g₀ b₀) i r =
      (2 : ℂ)⁻¹ *
        (deriv (fun t : ℝ ↦ implicitComplexVoltage hCollapse (Function.update g₀ r t) b₀ i)
            (g₀ r) -
          Complex.I *
            deriv (fun t : ℝ ↦ implicitComplexVoltage hCollapse g₀ (Function.update b₀ r t) i)
              (b₀ r)) := by
  have hi : DifferentiableAt ℝ
      (fun w : R → ℂ ↦ implicitComplexVoltage hCollapse (fun s ↦ (w s).re) (fun s ↦ (w s).im) i)
      (complexWeightOfReal g₀ b₀) :=
    (differentiableAt_pi.mp (differentiableAt_implicitComplexVoltage hCollapse)) i
  rw [Complex.wirtingerJacobian_apply, Complex.wirtingerCoord_eq_deriv_real_sub_I_mul_imag hi r]
  simp only [complexWeightOfReal_re, complexWeightOfReal_im, fun_update_re_eq,
    fun_update_re_im_eq, fun_update_im_re_eq, fun_update_im_eq]

/-- Entrywise conjugate Wirtinger Jacobian `∂x_i/∂\bar{w}_r` of the rectangular complex bus
voltage map `w ↦ implicitComplexVoltage ... (re ∘ w) (im ∘ w)` in terms of its real and
imaginary admittance partial derivatives. -/
theorem conjWirtingerJacobian_implicitComplexVoltage
    {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    {A : Matrix R (Fin n) ℂ} {bp : BusPartition n}
    {vV : Fin bp.vSet.card → ℝ} {δSlack : ℝ}
    {pSpec : Fin (n - 1) → ℝ} {qSpec : Fin bp.pSet.card → ℝ}
    {vP₀ : Fin bp.pSet.card → ℝ} {δRed₀ : Fin (n - 1) → ℝ} {g₀ b₀ : R → ℝ}
    (hCollapse : NoVoltageCollapse A bp vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀)
    (i : Fin n) (r : R) :
    Complex.conjWirtingerJacobian
        (fun w : R → ℂ ↦ implicitComplexVoltage hCollapse (fun s ↦ (w s).re) (fun s ↦ (w s).im))
        (complexWeightOfReal g₀ b₀) i r =
      (2 : ℂ)⁻¹ *
        (deriv (fun t : ℝ ↦ implicitComplexVoltage hCollapse (Function.update g₀ r t) b₀ i)
            (g₀ r) +
          Complex.I *
            deriv (fun t : ℝ ↦ implicitComplexVoltage hCollapse g₀ (Function.update b₀ r t) i)
              (b₀ r)) := by
  have hi : DifferentiableAt ℝ
      (fun w : R → ℂ ↦ implicitComplexVoltage hCollapse (fun s ↦ (w s).re) (fun s ↦ (w s).im) i)
      (complexWeightOfReal g₀ b₀) :=
    (differentiableAt_pi.mp (differentiableAt_implicitComplexVoltage hCollapse)) i
  rw [Complex.conjWirtingerJacobian_apply,
    Complex.conjWirtingerCoord_eq_deriv_real_add_I_mul_imag hi r]
  simp only [complexWeightOfReal_re, complexWeightOfReal_im, fun_update_re_eq,
    fun_update_re_im_eq, fun_update_im_re_eq, fun_update_im_eq]

end WirtingerSensitivities

/-! ### 5. Non-Vacuity Witness for `NoVoltageCollapse` -/

section NonVacuityWitness

/-- Two-bus partition with slack bus `0`, `vSet = {0}`, and PQ bus `pSet = {1}`. -/
def twoBusPartition : BusPartition 2 where
  vSet := {0}
  pSet := {1}
  disjoint := by decide
  union_univ := by decide
  slack := 0
  slack_mem := by simp
  vOrder := {
    toFun := fun _ ↦ ⟨0, by simp⟩
    invFun := fun _ ↦ ⟨0, by decide⟩
    left_inv := fun x ↦ Fin.ext (by revert x; decide)
    right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
      have hx0 : x = 0 := by simpa using hx
      exact hx0.symm)
  }
  pOrder := {
    toFun := fun _ ↦ ⟨1, by simp⟩
    invFun := fun _ ↦ ⟨0, by decide⟩
    left_inv := fun x ↦ Fin.ext (by revert x; decide)
    right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
      have hx1 : x = 1 := by simpa using hx
      exact hx1.symm)
  }
  nonSlackOrder := {
    toFun := fun _ ↦ ⟨1, by decide⟩
    invFun := fun _ ↦ 0
    left_inv := fun x ↦ Fin.ext (by omega)
    right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
      fin_cases x
      · exact absurd rfl hx
      · rfl)
  }

/-- Single-branch incidence matrix from bus `0` to bus `1` for the two-bus witness. -/
def twoBusIncidence : Matrix (Fin 1) (Fin 2) ℂ :=
  ElectricalNetwork.generalizedIncidenceMatrix (fun _ : Fin 1 ↦ (0 : Fin 2))
    (fun _ : Fin 1 ↦ (1 : Fin 2)) 1 1

private lemma twoBus_pSet_card : twoBusPartition.pSet.card = 1 := by decide

private lemma twoBus_reducedKappa_eval (vP : Fin twoBusPartition.pSet.card → ℝ)
    (δRed : Fin 1 → ℝ) (g b : Fin 1 → ℝ) :
    let vV : Fin twoBusPartition.vSet.card → ℝ := fun _ ↦ 1
    let pSpec : Fin 1 → ℝ := ![0]
    let qSpec : Fin twoBusPartition.pSet.card → ℝ := fun _ ↦ 0
    let j₀ : Fin twoBusPartition.pSet.card := ⟨0, by decide⟩
    reducedKappa twoBusIncidence twoBusPartition vV 0 pSpec qSpec vP δRed g b =
      fun row ↦ if row.1 = 0 then
        vP j₀ ^ 2 * g 0 - vP j₀ * Real.cos (δRed 0) * g 0 - vP j₀ * Real.sin (δRed 0) * b 0
      else
        vP j₀ ^ 2 * b 0 - vP j₀ * Real.cos (δRed 0) * b 0 +
          vP j₀ * Real.sin (δRed 0) * g 0 := by
  intro vV pSpec qSpec j₀
  have hpol0 :
      ElectricalNetwork.polarVoltage
        (assembleVoltageMag twoBusPartition vP vV)
        (assembleAngle twoBusPartition 0 δRed) 0 = (1 : ℂ) := by
    change ElectricalNetwork.polarVoltage
      (assembleVoltageMag twoBusPartition vP vV)
      (assembleAngle twoBusPartition 0 δRed) twoBusPartition.slack = 1
    rw [ElectricalNetwork.polarVoltage_apply,
      assembleVoltageMag_apply_mem_vSet twoBusPartition vP vV twoBusPartition.slack_mem,
      assembleAngle_slack]
    simp [vV]
  have hpol1 :
      ElectricalNetwork.polarVoltage
        (assembleVoltageMag twoBusPartition vP vV)
        (assembleAngle twoBusPartition 0 δRed) 1 =
      (vP j₀ : ℂ) * ((Real.cos (δRed 0) : ℂ) + Complex.I * (Real.sin (δRed 0) : ℂ)) := by
    have h1_mem : (1 : Fin 2) ∈ twoBusPartition.pSet := by decide
    have h1_ne : (1 : Fin 2) ≠ twoBusPartition.slack := by decide
    rw [ElectricalNetwork.polarVoltage_apply,
      assembleVoltageMag_apply_mem_pSet twoBusPartition vP vV h1_mem,
      assembleAngle_of_ne twoBusPartition 0 δRed h1_ne]
    have hp0 : twoBusPartition.pOrder.symm ⟨1, h1_mem⟩ = j₀ := Fin.ext rfl
    have hn0 : twoBusPartition.nonSlackOrder.symm ⟨1, h1_ne⟩ = (0 : Fin 1) := Fin.ext rfl
    rw [hp0, hn0, mul_comm Complex.I, Complex.exp_mul_I]
    simp [mul_comm]
  ext ⟨ri, hri⟩
  have hri2 : ri < 2 := by simpa [twoBus_pSet_card] using hri
  interval_cases ri
  · have hrow : (⟨0, hri⟩ : Fin (1 + twoBusPartition.pSet.card)) = finSumFinEquiv (Sum.inl 0) :=
      Fin.ext rfl
    rw [hrow, reducedKappa_apply_inl]
    have hns : (twoBusPartition.nonSlackOrder 0).1 = 1 := rfl
    rw [hns]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique,
      ElectricalNetwork.powerFlowMatrix_apply, complexWeightOfReal_apply,
      twoBusIncidence, ElectricalNetwork.generalizedIncidenceMatrix_apply]
    rw [Fin.sum_univ_two, hpol0, hpol1]
    dsimp only [pSpec]
    norm_num [Complex.conj_ofReal, Complex.conj_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    calc _ = vP j₀ ^ 2 * (Real.cos (δRed 0) ^ 2 + Real.sin (δRed 0) ^ 2) * g 0 -
            vP j₀ * Real.cos (δRed 0) * g 0 - vP j₀ * Real.sin (δRed 0) * b 0 := by ring
      _ = vP j₀ ^ 2 * g 0 - vP j₀ * Real.cos (δRed 0) * g 0 -
            vP j₀ * Real.sin (δRed 0) * b 0 := by rw [Real.cos_sq_add_sin_sq]; ring
  · have hrow : (⟨1, hri⟩ : Fin (1 + twoBusPartition.pSet.card)) = finSumFinEquiv (Sum.inr j₀) :=
      Fin.ext rfl
    rw [hrow, reducedKappa_apply_inr]
    have hp : (twoBusPartition.pOrder j₀).1 = 1 := rfl
    rw [hp]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique,
      ElectricalNetwork.powerFlowMatrix_apply, complexWeightOfReal_apply,
      twoBusIncidence, ElectricalNetwork.generalizedIncidenceMatrix_apply]
    rw [Fin.sum_univ_two, hpol0, hpol1]
    dsimp only [qSpec]
    norm_num [Complex.conj_ofReal, Complex.conj_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    calc _ = vP j₀ ^ 2 * (Real.cos (δRed 0) ^ 2 + Real.sin (δRed 0) ^ 2) * b 0 -
            vP j₀ * Real.cos (δRed 0) * b 0 + vP j₀ * Real.sin (δRed 0) * g 0 := by ring
      _ = vP j₀ ^ 2 * b 0 - vP j₀ * Real.cos (δRed 0) * b 0 +
            vP j₀ * Real.sin (δRed 0) * g 0 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Concrete two-bus non-vacuity witness for `NoVoltageCollapse`: with `slack = 0`, `vSet = {0}`,
`pSet = {1}`, single branch `(0, 1)` of admittance `1 - i`, flat voltage `vP₀ = 1`, `δRed₀ = 0`,
and `pSpec = 0`, `qSpec = 0`, we have `reducedKappa = 0`, explicit state Jacobian
`![![1, 1], ![1, -1]]` with determinant `-2 ≠ 0`, and `NoVoltageCollapse`. -/
theorem twoBus_noVoltageCollapse_witness :
    let g₀ : Fin 1 → ℝ := fun _ ↦ 1
    let b₀ : Fin 1 → ℝ := fun _ ↦ -1
    let vV : Fin twoBusPartition.vSet.card → ℝ := fun _ ↦ 1
    let δSlack : ℝ := 0
    let pSpec : Fin 1 → ℝ := ![0]
    let qSpec : Fin twoBusPartition.pSet.card → ℝ := fun _ ↦ 0
    let vP₀ : Fin twoBusPartition.pSet.card → ℝ := fun _ ↦ 1
    let δRed₀ : Fin 1 → ℝ := ![0]
    let J := stateJacobian twoBusIncidence twoBusPartition vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀
    reducedKappa twoBusIncidence twoBusPartition vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀ = 0 ∧
      (∀ r c : Fin (1 + twoBusPartition.pSet.card),
        J r c = if r.1 = 0 then 1 else (if c.1 = 0 then 1 else -1)) ∧
      J.det = -2 ∧
      NoVoltageCollapse twoBusIncidence twoBusPartition vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀ := by
  intro g₀ b₀ vV δSlack pSpec qSpec vP₀ δRed₀ J
  let j₀ : Fin twoBusPartition.pSet.card := ⟨0, by decide⟩
  let c₀ : Fin (1 + twoBusPartition.pSet.card) := ⟨0, by decide⟩
  let c₁ : Fin (1 + twoBusPartition.pSet.card) := ⟨1, by decide⟩
  have hsol :
      reducedKappa twoBusIncidence twoBusPartition vV δSlack pSpec qSpec vP₀ δRed₀ g₀ b₀ = 0 := by
    rw [twoBus_reducedKappa_eval]
    ext ⟨ri, hri⟩
    have hri2 : ri < 2 := by simpa [twoBus_pSet_card] using hri
    interval_cases ri <;> simp [vP₀, δRed₀, g₀, b₀]
  have hDiff :
      HasStrictFDerivAt (reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec)
        (fderiv ℝ (reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec)
          (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀))
        (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀) :=
    hasStrictFDerivAt_reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec
      vP₀ δRed₀ g₀ b₀
  have hcurve0 : HasDerivAt
      (fun t : ℝ ↦
        (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀ + t • Pi.single c₀ 1))
      ((0, Pi.single c₀ (1 : ℝ))) 0 := by
    refine HasDerivAt.prodMk (hasDerivAt_const 0 _) ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c₀ (1 : ℝ))).const_add
      (packReducedState twoBusPartition δRed₀ vP₀)
  have hcurve1 : HasDerivAt
      (fun t : ℝ ↦
        (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀ + t • Pi.single c₁ 1))
      ((0, Pi.single c₁ (1 : ℝ))) 0 := by
    refine HasDerivAt.prodMk (hasDerivAt_const 0 _) ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c₁ (1 : ℝ))).const_add
      (packReducedState twoBusPartition δRed₀ vP₀)
  have hinl : finSumFinEquiv (Sum.inl (0 : Fin 1)) = c₀ := Fin.ext (by decide)
  have hinr : finSumFinEquiv (Sum.inr j₀) = c₁ := Fin.ext (by decide)
  have hc01 : c₁ ≠ c₀ := by decide
  have hc10 : c₀ ≠ c₁ := by decide
  have heval0 : ∀ t : ℝ,
      reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec
        (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀ + t • Pi.single c₀ 1) =
      fun r : Fin (1 + twoBusPartition.pSet.card) ↦
        if r.1 = 0 then 1 - Real.cos t + Real.sin t else -(1 - Real.cos t - Real.sin t) := by
    intro t
    rw [reducedKappaProd_apply, twoBus_reducedKappa_eval]
    have hmag : unpackMagState twoBusPartition
        (packReducedState twoBusPartition δRed₀ vP₀ + t • Pi.single c₀ 1) j₀ = 1 := by
      rw [unpackMagState_apply, Pi.add_apply, packReducedState_apply,
        finSumFinEquiv.symm_apply_apply, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hinr,
        Pi.single_eq_of_ne hc01, mul_zero, add_zero]
    have hang : unpackAngleState twoBusPartition
        (packReducedState twoBusPartition δRed₀ vP₀ + t • Pi.single c₀ 1) 0 = t := by
      rw [unpackAngleState_apply, Pi.add_apply, packReducedState_apply,
        finSumFinEquiv.symm_apply_apply, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, hinl,
        Pi.single_eq_same, mul_one]
      simp [δRed₀]
    ext ⟨ri, hri⟩
    have hri2 : ri < 2 := by simpa [twoBus_pSet_card] using hri
    rw [hmag, hang]
    interval_cases ri
    · simp [g₀, b₀]
    · simp [g₀, b₀]; ring
  have heval1 : ∀ t : ℝ,
      reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec
        (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀ + t • Pi.single c₁ 1) =
      fun r : Fin (1 + twoBusPartition.pSet.card) ↦
        if r.1 = 0 then (1 + t) ^ 2 - (1 + t) else -((1 + t) ^ 2 - (1 + t)) := by
    intro t
    rw [reducedKappaProd_apply, twoBus_reducedKappa_eval]
    have hmag : unpackMagState twoBusPartition
        (packReducedState twoBusPartition δRed₀ vP₀ + t • Pi.single c₁ 1) j₀ = 1 + t := by
      rw [unpackMagState_apply, Pi.add_apply, packReducedState_apply,
        finSumFinEquiv.symm_apply_apply, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hinr,
        Pi.single_eq_same, mul_one]
    have hang : unpackAngleState twoBusPartition
        (packReducedState twoBusPartition δRed₀ vP₀ + t • Pi.single c₁ 1) 0 = 0 := by
      rw [unpackAngleState_apply, Pi.add_apply, packReducedState_apply,
        finSumFinEquiv.symm_apply_apply, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, hinl,
        Pi.single_eq_of_ne hc10, mul_zero, add_zero]
      simp [δRed₀]
    ext ⟨ri, hri⟩
    have hri2 : ri < 2 := by simpa [twoBus_pSet_card] using hri
    rw [hmag, hang]
    interval_cases ri
    · simp [g₀, b₀]
    · simp [g₀, b₀]; ring
  have hz0 : packReducedState twoBusPartition δRed₀ vP₀ + (0 : ℝ) • Pi.single c₀ 1 =
      packReducedState twoBusPartition δRed₀ vP₀ := by simp
  have hz1 : packReducedState twoBusPartition δRed₀ vP₀ + (0 : ℝ) • Pi.single c₁ 1 =
      packReducedState twoBusPartition δRed₀ vP₀ := by simp
  have hF0 : HasFDerivAt (reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec)
      (fderiv ℝ (reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec)
        (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀))
      (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀ + (0 : ℝ) • Pi.single c₀ 1) := by
    rw [hz0]; exact hDiff.hasFDerivAt
  have hF1 : HasFDerivAt (reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec)
      (fderiv ℝ (reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec)
        (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀))
      (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀ + (0 : ℝ) • Pi.single c₁ 1) := by
    rw [hz1]; exact hDiff.hasFDerivAt
  have hd0 := hF0.comp_hasDerivAt 0 hcurve0
  have hd1 := hF1.comp_hasDerivAt 0 hcurve1
  have hcol0 : ∀ r : Fin (1 + twoBusPartition.pSet.card),
      fderiv ℝ (reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec)
        (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀) (0, Pi.single c₀ 1) r = 1 := by
    have hd0_exp : HasDerivAt
        (fun t : ℝ ↦ fun r : Fin (1 + twoBusPartition.pSet.card) ↦
          if r.1 = 0 then 1 - Real.cos t + Real.sin t else -(1 - Real.cos t - Real.sin t))
        (fun _ : Fin (1 + twoBusPartition.pSet.card) ↦ (1 : ℝ)) 0 := by
      rw [hasDerivAt_pi]
      intro ⟨ri, hri⟩
      have hri2 : ri < 2 := by simpa [twoBus_pSet_card] using hri
      have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (0 : ℝ) := hasDerivAt_const 0 (1 : ℝ)
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos t) (-Real.sin 0) 0 := Real.hasDerivAt_cos 0
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin t) (Real.cos 0) 0 := Real.hasDerivAt_sin 0
      interval_cases ri
      · have hcomb0 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t + Real.sin t)
            (0 - -Real.sin 0 + Real.cos 0) 0 :=
          (hconst.fun_sub hcos).fun_add hsin
        simpa using hcomb0
      · have hcomb1 : HasDerivAt (fun t : ℝ ↦ -(1 - Real.cos t - Real.sin t))
            (-(0 - -Real.sin 0 - Real.cos 0)) 0 :=
          ((hconst.fun_sub hcos).fun_sub hsin).neg
        simpa using hcomb1
    have hd0' : HasDerivAt
        (fun t : ℝ ↦ fun r : Fin (1 + twoBusPartition.pSet.card) ↦
          if r.1 = 0 then 1 - Real.cos t + Real.sin t else -(1 - Real.cos t - Real.sin t))
        (fderiv ℝ (reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec)
          (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀) (0, Pi.single c₀ 1)) 0 := by
      simpa only [Function.comp_def, heval0] using hd0
    exact congrFun (hd0'.unique hd0_exp)
  have hcol1 : ∀ r : Fin (1 + twoBusPartition.pSet.card),
      fderiv ℝ (reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec)
        (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀) (0, Pi.single c₁ 1) r =
        if r.1 = 0 then (1 : ℝ) else -1 := by
    have hd1_exp : HasDerivAt
        (fun t : ℝ ↦ fun r : Fin (1 + twoBusPartition.pSet.card) ↦
          if r.1 = 0 then (1 + t) ^ 2 - (1 + t) else -((1 + t) ^ 2 - (1 + t)))
        (fun r : Fin (1 + twoBusPartition.pSet.card) ↦ if r.1 = 0 then (1 : ℝ) else -1) 0 := by
      rw [hasDerivAt_pi]
      intro ⟨ri, hri⟩
      have hri2 : ri < 2 := by simpa [twoBus_pSet_card] using hri
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
      have hpoly : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2 - (1 + t)) 1 (0 : ℝ) :=
        ((hlin.fun_pow 2).fun_sub hlin).congr_deriv (by norm_num)
      interval_cases ri
      · simpa using hpoly
      · simp only [one_ne_zero, ↓reduceIte]
        convert hpoly.neg using 1
    have hd1' : HasDerivAt
        (fun t : ℝ ↦ fun r : Fin (1 + twoBusPartition.pSet.card) ↦
          if r.1 = 0 then (1 + t) ^ 2 - (1 + t) else -((1 + t) ^ 2 - (1 + t)))
        (fderiv ℝ (reducedKappaProd twoBusIncidence twoBusPartition vV δSlack pSpec qSpec)
          (Sum.elim g₀ b₀, packReducedState twoBusPartition δRed₀ vP₀) (0, Pi.single c₁ 1)) 0 := by
      simpa only [Function.comp_def, heval1] using hd1
    exact congrFun (hd1'.unique hd1_exp)
  have hJ : ∀ r c : Fin (1 + twoBusPartition.pSet.card),
      J r c = if r.1 = 0 then 1 else (if c.1 = 0 then 1 else -1) := by
    intro r ⟨ci, hci⟩
    have hci2 : ci < 2 := by simpa [twoBus_pSet_card] using hci
    interval_cases ci
    · have hc0 : (⟨0, hci⟩ : Fin (1 + twoBusPartition.pSet.card)) = c₀ := rfl
      simpa [J, stateJacobian_apply, hc0] using hcol0 r
    · have hc1 : (⟨1, hci⟩ : Fin (1 + twoBusPartition.pSet.card)) = c₁ := rfl
      simpa [J, stateJacobian_apply, hc1] using hcol1 r
  have heq : Matrix.reindex (finCongr (by decide : 1 + twoBusPartition.pSet.card = 2))
      (finCongr (by decide : 1 + twoBusPartition.pSet.card = 2)) J = ![![1, 1], ![1, -1]] := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Matrix.reindex_apply, Matrix.submatrix_apply, hJ]
  have hdet : J.det = -2 := by
    have hdet' := congrArg Matrix.det heq
    rw [Matrix.det_reindex_self] at hdet'
    have hdet2 : (Matrix.of ![![(1 : ℝ), 1], ![1, -1]]).det = -2 := by
      rw [Matrix.det_fin_two]; norm_num
    change J.det = (Matrix.of ![![(1 : ℝ), 1], ![1, -1]]).det at hdet'
    exact hdet'.trans hdet2
  refine ⟨hsol, hJ, hdet, ?_⟩
  rw [noVoltageCollapse_iff]
  change IsUnit J.det
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

end NonVacuityWitness

end Papers.arxiv_2510_17071
