module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Anna L. Mazzucato, Helena J. Nussenzveig Lopes, "Pseudomeasure distributions for
   nonseparable, nonlocal mean field games", arXiv:2512.11210 (v1),
   https://arxiv.org/abs/2512.11210v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11210.Assumptions

import all Papers.arxiv_2512_11210.Assumptions
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Contraction Mapping Existence Theory for Nonseparable Nonlocal Mean Field Games

This module formalizes Section 4 of `arXiv:2512.11210v1`, proving
existence and local-ball uniqueness of mild solutions $(v, m) \in (\mathcal{B}_{\alpha T})^d \times
\mathcal{PM}^\alpha$ under small terminal payoff constants (`\label{Main1}`, part (a), superlinear
Hamiltonians) or small Hamiltonian constants (`\label{Main1}`, part (b)) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_11210.mfgCenter`, `Papers.arxiv_2512_11210.mfgInitialRadius`,
  `Papers.arxiv_2512_11210.mfgInitialRadius_le`: linear heat center, $R_1$, and `\eqref{R1Bound}`.
* `Papers.arxiv_2512_11210.mfgUpsilon`, `Papers.arxiv_2512_11210.mfgUpsilonTilde`,
  `Papers.arxiv_2512_11210.mapsTo_mfgMap_closedBall`,
  `Papers.arxiv_2512_11210.norm_mfgMap1_sub_le`,
  `Papers.arxiv_2512_11210.norm_mfgMap2_sub_le`: Section 4 self-map and Lipschitz estimates.
* `Papers.arxiv_2512_11210.exists_unique_mildSolution_of_small_payoff_uniform`,
  `Papers.arxiv_2512_11210.exists_unique_mildSolution_of_small_payoff`,
  `Papers.arxiv_2512_11210.exists_unique_mildSolution_of_small_hamiltonian`: Theorem 1(a)-(b).

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped Real ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2512_11210

/-! ### 1. Linear Evolution Center, Initial Radius, and Ball Norm Bounds (`R1Bound`) -/

section Center

variable {d : ℕ} {T α : ℝ}

/-- Linear heat evolution center in $(\mathcal{B}_{\alpha T})^d \times \mathcal{PM}^\alpha$. -/
def mfgCenter (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)) (m₀ : PseudomeasureSpace d 0) :
    VecSpaceTimeWiener d T (α * T) × SpaceTimePseudomeasure d T α :=
  (backwardHeatGrad hT (mul_nonneg hα0 hT)
      (G ((forwardHeatPM hT hα0 hα1.le m₀).sliceTerminal hT)), forwardHeatPM hT hα0 hα1.le m₀)

@[simp] theorem mfgCenter_fst (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)) (m₀ : PseudomeasureSpace d 0) :
    (mfgCenter hT hα0 hα1 G m₀).1 = backwardHeatGrad hT (mul_nonneg hα0 hT)
      (G ((forwardHeatPM hT hα0 hα1.le m₀).sliceTerminal hT)) := by rfl

@[simp] theorem mfgCenter_snd (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)) (m₀ : PseudomeasureSpace d 0) :
    (mfgCenter hT hα0 hα1 G m₀).2 = forwardHeatPM hT hα0 hα1.le m₀ := by rfl

/-- Initial radius $R_1 = \|(\mathrm{mfgCenter}).1\|_{(\mathcal{B}_{\alpha T})^d}$. -/
def mfgInitialRadius (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)) (m₀ : PseudomeasureSpace d 0) :
    ℝ := ‖(mfgCenter hT hα0 hα1 G m₀).1‖

/-- Non-negativity of the initial radius $R_1 \ge 0$. -/
theorem mfgInitialRadius_nonneg (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)) (m₀ : PseudomeasureSpace d 0) :
    0 ≤ mfgInitialRadius hT hα0 hα1 G m₀ := norm_nonneg _

/-- Payoff growth estimate `\eqref{R1Bound}` (`arXiv:2512.11210v1`). -/
theorem mfgInitialRadius_le (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)} {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG : ℝ}
    (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG) (m₀ : PseudomeasureSpace d 0) :
    mfgInitialRadius hT hα0 hα1 G m₀ ≤ Real.sqrt d * cG * ‖m₀‖ * Ψ₁ ‖m₀‖ := by
  rcases payoffAssumption_iff.1 hG with ⟨⟨_, hΨ₁_mono, hΨ₁_nonneg⟩, _, hcG, _, hG_growth, _⟩
  let mT := (forwardHeatPM hT hα0 hα1.le m₀).sliceTerminal hT
  have hmT : ‖mT‖ ≤ ‖m₀‖ := norm_sliceTerminal_forwardHeatPM_le hT hα0 hα1.le m₀
  have hGmT := (hG_growth mT).trans <| mul_le_mul (mul_le_mul_of_nonneg_left hmT hcG)
    (hΨ₁_mono (norm_nonneg mT) (norm_nonneg m₀) hmT) (hΨ₁_nonneg _ (norm_nonneg mT)) (by positivity)
  exact (norm_backwardHeatGrad_le hT (mul_nonneg hα0 hT) (G mT)).trans
    ((mul_le_mul_of_nonneg_left hGmT (Real.sqrt_nonneg d)).trans_eq (by ring))

/-- First-component norm bound $\|\nu\|_{(\mathcal{B}_{\alpha T})^d} \le 2\rho$ on the ball. -/
theorem norm_fst_le_of_mem_closedBall_mfgCenter {hT : 0 ≤ T} {hα0 : 0 ≤ α} {hα1 : α < 1}
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)} {m₀ : PseudomeasureSpace d 0}
    {ρ : ℝ} {ν : VecSpaceTimeWiener d T (α * T)} {μ : SpaceTimePseudomeasure d T α}
    (hp : (ν, μ) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ)
    (hρ : mfgInitialRadius hT hα0 hα1 G m₀ ≤ ρ) : ‖ν‖ ≤ 2 * ρ := by
  have h1 : ‖ν - (mfgCenter hT hα0 hα1 G m₀).1‖ ≤ ρ := by
    rw [← dist_eq_norm]
    exact (le_max_left _ (dist μ _)).trans (Prod.dist_eq.symm.le.trans (Metric.mem_closedBall.1 hp))
  have hsub := norm_sub_norm_le ν (mfgCenter hT hα0 hα1 G m₀).1
  change ‖ν‖ - mfgInitialRadius hT hα0 hα1 G m₀ ≤ _ at hsub
  linarith only [hsub, h1, hρ]

/-- Second-component norm bound $\|\mu\|_{\mathcal{PM}^\alpha} \le \|m_0\|_{PM^0} + \rho$. -/
theorem norm_snd_le_of_mem_closedBall_mfgCenter {hT : 0 ≤ T} {hα0 : 0 ≤ α} {hα1 : α < 1}
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)} {m₀ : PseudomeasureSpace d 0}
    {ρ : ℝ} {ν : VecSpaceTimeWiener d T (α * T)} {μ : SpaceTimePseudomeasure d T α}
    (hp : (ν, μ) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ) : ‖μ‖ ≤ ‖m₀‖ + ρ := by
  have h2 : ‖μ - (mfgCenter hT hα0 hα1 G m₀).2‖ ≤ ρ := by
    have hd : dist μ (mfgCenter hT hα0 hα1 G m₀).2 ≤ ρ :=
      (le_max_right (dist ν _) _).trans (Prod.dist_eq.symm.le.trans (Metric.mem_closedBall.1 hp))
    rwa [dist_eq_norm] at hd
  have hsub := norm_sub_norm_le μ (mfgCenter hT hα0 hα1 G m₀).2
  rw [mfgCenter_snd, norm_forwardHeatPM_eq hT hα0 hα1.le m₀] at hsub
  rw [mfgCenter_snd] at h2
  linarith only [hsub, h2]

end Center

private lemma norm_sub_add_le_two_mul_dist {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (p q : E × F) : ‖p.1 - q.1‖ + ‖p.2 - q.2‖ ≤ 2 * dist p q := by
  rw [Prod.dist_eq, ← dist_eq_norm, ← dist_eq_norm]
  linarith only [le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

/-! ### 2. Self-Map Bounds on the Contraction Ball (`T1MapsXToX` -- `XtoXSecondConclusion`) -/

/-- Payoff-modulus factor $\Upsilon$ (`\eqref{UpsilonDefinition}`, `arXiv:2512.11210v1`). -/
def mfgUpsilon (Ψ₂ : ℝ → ℝ) (α cf₂ pf₂ cg₂ pg₂ R₀ ρ : ℝ) : ℝ :=
  Ψ₂ (2 * R₀ + (1 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (R₀ + ρ) ^ 2)

theorem mfgUpsilon_def (Ψ₂ : ℝ → ℝ) (α cf₂ pf₂ cg₂ pg₂ R₀ ρ : ℝ) :
    mfgUpsilon Ψ₂ α cf₂ pf₂ cg₂ pg₂ R₀ ρ =
      Ψ₂ (2 * R₀ + (1 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (R₀ + ρ) ^ 2) := by rfl

/-- Difference payoff-modulus factor $\tilde{\Upsilon}$ (`\eqref{UpsilonDefinition}`). -/
def mfgUpsilonTilde (Ψ₂ : ℝ → ℝ) (α cf₂ pf₂ cg₂ pg₂ R₀ ρ : ℝ) : ℝ :=
  Ψ₂ (2 * R₀ + (2 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (R₀ + ρ) ^ 2)

theorem mfgUpsilonTilde_def (Ψ₂ : ℝ → ℝ) (α cf₂ pf₂ cg₂ pg₂ R₀ ρ : ℝ) :
    mfgUpsilonTilde Ψ₂ α cf₂ pf₂ cg₂ pg₂ R₀ ρ =
      Ψ₂ (2 * R₀ + (2 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (R₀ + ρ) ^ 2) := by rfl

section BallEstimates

variable {d : ℕ} {T α : ℝ}
  {f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T)}
  {g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T)}
  {cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' : ℝ}
  {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)} {m₀ : PseudomeasureSpace d 0}
  {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG ρ : ℝ}
  {ν ν₁ ν₂ : VecSpaceTimeWiener d T (α * T)} {μ μ₁ μ₂ : SpaceTimePseudomeasure d T α}

private lemma norm_backwardHeatGrad_payoff_sub_le (hT : 0 ≤ T) (hα0 : 0 ≤ α)
    (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG) {ω₁ ω₂ : PseudomeasureSpace d (α * T)} {D S : ℝ}
    (hd : ‖ω₁ - ω₂‖ ≤ D) (hs : ‖ω₁‖ + ‖ω₂‖ ≤ S) :
    ‖backwardHeatGrad hT (mul_nonneg hα0 hT) (G ω₁ - G ω₂)‖ ≤
      Real.sqrt d * cTildeG * Ψ₂ S * D := by
  rcases payoffAssumption_iff.1 hG with ⟨_, ⟨_, hΨ₂_mono, hΨ₂_nonneg⟩, _, hcTildeG, _, hG_lip⟩
  have hs0 : 0 ≤ ‖ω₁‖ + ‖ω₂‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hGlip := (hG_lip ω₁ ω₂).trans <| mul_le_mul (mul_le_mul_of_nonneg_left hd hcTildeG)
    (hΨ₂_mono hs0 (hs0.trans hs) hs) (hΨ₂_nonneg _ hs0)
    (mul_nonneg hcTildeG ((norm_nonneg _).trans hd))
  exact (norm_backwardHeatGrad_le hT (mul_nonneg hα0 hT) _).trans
    ((mul_le_mul_of_nonneg_left hGlip (Real.sqrt_nonneg d)).trans_eq (by ring))

/-- Triangle-inequality decomposition `\eqref{T1MapsXToX}` (`arXiv:2512.11210v1`). -/
theorem norm_mfgMap1_sub_mfgCenter_le (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (m₀ : PseudomeasureSpace d 0) (ν : VecSpaceTimeWiener d T (α * T))
    (μ : SpaceTimePseudomeasure d T α) :
    ‖mfgMap1 hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ ν μ - (mfgCenter hT hα0 hα1 G m₀).1‖ ≤
      ‖backwardHeatGrad hT (mul_nonneg hα0 hT) (G (terminalDist hT hα0 hα1 f₂ g₂ m₀ ν μ) -
        G ((forwardHeatPM hT hα0 hα1.le m₀).sliceTerminal hT))‖ +
        ‖duhamelMinus hT hα0 (nonlocalHamiltonian1 hT hα0 f₁ g₁ ν μ)‖ :=
  (le_of_eq <| congrArg norm <| by rw [mfgMap1_def, mfgCenter_fst, map_sub]; abel).trans
    (norm_add_le _ _)

/-- Forward Duhamel deviation bound (`arXiv:2512.11210v1`, Section 4) on the contraction ball. -/
theorem norm_mfgMap2_sub_mfgCenter_le (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂') (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    (hp : (ν, μ) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ)
    (hρ : mfgInitialRadius hT hα0 hα1 G m₀ ≤ ρ) :
    ‖mfgMap2 hT hα0 hα1 f₂ g₂ m₀ ν μ - (mfgCenter hT hα0 hα1 G m₀).2‖ ≤
      (1 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2 := by
  have hρ0 : 0 ≤ ρ := (mfgInitialRadius_nonneg hT hα0 hα1 G m₀).trans hρ
  rcases isPowerLipschitz_iff.1 hf₂ with ⟨hcf₂, hpf₂, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₂ with ⟨hcg₂, hpg₂, _, _, _, _⟩
  have hμ := norm_snd_le_of_mem_closedBall_mfgCenter hp
  have hH₂ := (norm_nonlocalHamiltonian2_le hT hα0 hf₂ hg₂ ν μ).trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg ν)
      (norm_fst_le_of_mem_closedBall_mfgCenter hp hρ) (add_nonneg hpf₂ hpg₂))
      (mul_nonneg hcf₂ hcg₂)) hμ (norm_nonneg μ) (by positivity)
  rw [mfgMap2_def, mfgCenter_snd, add_sub_cancel_left]
  exact (norm_duhamelPlus_apply_le hT hα0 hα1 _ μ).trans <|
    (mul_le_mul (mul_le_mul_of_nonneg_left hH₂ (by positivity)) hμ (norm_nonneg μ)
      (by positivity)).trans_eq (by ring)

/-- Bound on $\|\Omega(\nu, \mu)\|_{PM^{\alpha T}}$ on the contraction ball. -/
theorem norm_terminalDist_le_of_mem_closedBall (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂') (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    (hp : (ν, μ) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ)
    (hρ : mfgInitialRadius hT hα0 hα1 G m₀ ≤ ρ) :
    ‖terminalDist hT hα0 hα1 f₂ g₂ m₀ ν μ‖ ≤
      ‖m₀‖ + (1 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2 := by
  let c := mfgCenter hT hα0 hα1 G m₀
  refine (le_of_eq <| congrArg norm (a₂ := c.2.sliceTerminal hT +
      (mfgMap2 hT hα0 hα1 f₂ g₂ m₀ ν μ - c.2).sliceTerminal hT) ?_).trans
    ((norm_add_le _ _).trans <| add_le_add (norm_sliceTerminal_forwardHeatPM_le hT hα0 hα1.le m₀)
      ((SpaceTimePseudomeasure.norm_sliceTerminal_le hT _).trans
        (norm_mfgMap2_sub_mfgCenter_le hT hα0 hα1 hf₂ hg₂ hp hρ)))
  rw [← sliceTerminal_mfgMap2, ← SpaceTimePseudomeasure.sliceTerminal_add, add_sub_cancel]

/-- Payoff self-map bound `\eqref{finalFirstTermT1XToX}` (`arXiv:2512.11210v1`). -/
theorem norm_backwardHeatGrad_terminalDist_sub_center_le (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂') (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG)
    (hp : (ν, μ) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ)
    (hρ : mfgInitialRadius hT hα0 hα1 G m₀ ≤ ρ) :
    ‖backwardHeatGrad hT (mul_nonneg hα0 hT) (G (terminalDist hT hα0 hα1 f₂ g₂ m₀ ν μ) -
      G ((forwardHeatPM hT hα0 hα1.le m₀).sliceTerminal hT))‖ ≤
      Real.sqrt d * cTildeG * cf₂ * cg₂ * mfgUpsilon Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ *
        (1 / (1 - α)) * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2 := by
  have hdiff := (le_of_eq <| congrArg norm (a₁ := terminalDist hT hα0 hα1 f₂ g₂ m₀ ν μ -
      (forwardHeatPM hT hα0 hα1.le m₀).sliceTerminal hT) <| by
      rw [← sliceTerminal_mfgMap2, ← mfgCenter_snd hT hα0 hα1 G m₀,
        ← SpaceTimePseudomeasure.sliceTerminal_sub]).trans <|
    (SpaceTimePseudomeasure.norm_sliceTerminal_le hT _).trans
      (norm_mfgMap2_sub_mfgCenter_le hT hα0 hα1 hf₂ hg₂ hp hρ)
  exact (norm_backwardHeatGrad_payoff_sub_le (S := 2 * ‖m₀‖ +
      (1 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2) hT hα0 hG hdiff
    ((add_le_add (norm_terminalDist_le_of_mem_closedBall hT hα0 hα1 hf₂ hg₂ hp hρ)
      (norm_sliceTerminal_forwardHeatPM_le hT hα0 hα1.le m₀)).trans_eq (by ring))).trans_eq
    (by rw [mfgUpsilon_def]; ring)

/-- Backward Duhamel self-map bound `\eqref{finalSecondTermT1XToX}` (`arXiv:2512.11210v1`). -/
theorem norm_duhamelMinus_nonlocalHamiltonian1_le (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hf₁ : IsPowerLipschitz f₁ cf₁ pf₁ cf₁' pf₁') (hg₁ : IsPowerLipschitz g₁ cg₁ pg₁ cg₁' pg₁')
    (hp : (ν, μ) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ)
    (hρ : mfgInitialRadius hT hα0 hα1 G m₀ ≤ ρ) :
    ‖duhamelMinus hT hα0 (nonlocalHamiltonian1 hT hα0 f₁ g₁ ν μ)‖ ≤
      (d : ℝ) * cf₁ * cg₁ * (2 * ρ) ^ (pf₁ + pg₁) * (‖m₀‖ + ρ) := by
  have hρ0 : 0 ≤ ρ := (mfgInitialRadius_nonneg hT hα0 hα1 G m₀).trans hρ
  rcases isPowerLipschitz_iff.1 hf₁ with ⟨hcf₁, hpf₁, _, _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₁ with ⟨hcg₁, hpg₁, _, _, _, _⟩
  refine (norm_duhamelMinus_apply_le hT hα0 _).trans <|
    (mul_le_mul_of_nonneg_left (norm_nonlocalHamiltonian1_le hT hα0 hf₁ hg₁ ν μ)
      (Nat.cast_nonneg d)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg ν) (norm_fst_le_of_mem_closedBall_mfgCenter hp hρ)
      (add_nonneg hpf₁ hpg₁)) (mul_nonneg hcf₁ hcg₁))
    (norm_snd_le_of_mem_closedBall_mfgCenter hp) (norm_nonneg μ) (by positivity))
    (Nat.cast_nonneg d)).trans_eq (by ring)

/-- First-component half-radius bound `\eqref{XtoXFirstConclusion}` (`arXiv:2512.11210v1`). -/
theorem norm_mfgMap1_sub_mfgCenter_le_half (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hH : HamiltonianAssumptionAt f₁ f₂ g₁ g₂
      cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂')
    (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG) (hρ : mfgInitialRadius hT hα0 hα1 G m₀ ≤ ρ)
    (hb1 : Real.sqrt d * cTildeG * cf₂ * cg₂ * mfgUpsilon Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ *
      (1 / (1 - α)) * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2 ≤ ρ / 4)
    (hb2 : (d : ℝ) * cf₁ * cg₁ * (2 * ρ) ^ (pf₁ + pg₁) * (‖m₀‖ + ρ) ≤ ρ / 4)
    (hp : (ν, μ) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ) :
    ‖mfgMap1 hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ ν μ - (mfgCenter hT hα0 hα1 G m₀).1‖ ≤ ρ / 2 := by
  rcases hH with ⟨hf₁, hg₁, hf₂, hg₂⟩
  exact (norm_mfgMap1_sub_mfgCenter_le hT hα0 hα1 m₀ ν μ).trans <|
    (add_le_add ((norm_backwardHeatGrad_terminalDist_sub_center_le hT hα0 hα1 hf₂ hg₂ hG hp
      hρ).trans hb1) ((norm_duhamelMinus_nonlocalHamiltonian1_le hT hα0 hα1 hf₁ hg₁ hp
      hρ).trans hb2)).trans_eq (by ring)

/-- Self-map invariance (`\eqref{XtoXFirstConclusion}` and `\eqref{XtoXSecondConclusion}`). -/
theorem mapsTo_mfgMap_closedBall (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hH : HamiltonianAssumptionAt f₁ f₂ g₁ g₂
      cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂')
    (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG) (m₀ : PseudomeasureSpace d 0)
    (hρ : mfgInitialRadius hT hα0 hα1 G m₀ ≤ ρ)
    (hb1 : Real.sqrt d * cTildeG * cf₂ * cg₂ * mfgUpsilon Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ *
      (1 / (1 - α)) * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2 ≤ ρ / 4)
    (hb2 : (d : ℝ) * cf₁ * cg₁ * (2 * ρ) ^ (pf₁ + pg₁) * (‖m₀‖ + ρ) ≤ ρ / 4)
    (hb3 : (1 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2 ≤ ρ / 2) :
    Set.MapsTo (mfgMap hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀)
      (Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ)
      (Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ) := by
  intro p hp
  have hρ0 : 0 ≤ ρ := (mfgInitialRadius_nonneg hT hα0 hα1 G m₀).trans hρ
  rcases hH with ⟨hf₁, hg₁, hf₂, hg₂⟩
  rw [Metric.mem_closedBall, Prod.dist_eq, mfgMap_fst, mfgMap_snd, dist_eq_norm, dist_eq_norm]
  exact max_le ((norm_mfgMap1_sub_mfgCenter_le_half hT hα0 hα1 ⟨hf₁, hg₁, hf₂, hg₂⟩ hG hρ hb1
    hb2 hp).trans (half_le_self hρ0))
    (((norm_mfgMap2_sub_mfgCenter_le hT hα0 hα1 hf₂ hg₂ hp hρ).trans hb3).trans (half_le_self hρ0))

/-! ### 3. Lipschitz Difference Bounds on the Contraction Ball -/

/-- Triangle-inequality difference decomposition `\eqref{T1Contracting}` (`arXiv:2512.11210v1`). -/
theorem norm_mfgMap1_sub_le (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (m₀ : PseudomeasureSpace d 0) (ν₁ ν₂ : VecSpaceTimeWiener d T (α * T))
    (μ₁ μ₂ : SpaceTimePseudomeasure d T α) :
    ‖mfgMap1 hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ ν₁ μ₁ - mfgMap1 hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ ν₂ μ₂‖ ≤
      ‖backwardHeatGrad hT (mul_nonneg hα0 hT) (G (terminalDist hT hα0 hα1 f₂ g₂ m₀ ν₁ μ₁) -
        G (terminalDist hT hα0 hα1 f₂ g₂ m₀ ν₂ μ₂))‖ +
        ‖duhamelMinus hT hα0 (nonlocalHamiltonian1 hT hα0 f₁ g₁ ν₁ μ₁) -
          duhamelMinus hT hα0 (nonlocalHamiltonian1 hT hα0 f₁ g₁ ν₂ μ₂)‖ :=
  (le_of_eq <| congrArg norm <| by rw [mfgMap1_def, mfgMap1_def, map_sub]; abel).trans
    (norm_add_le _ _)

/-- Forward Duhamel Lipschitz bound `\eqref{LipschitzBoundI+}` (`arXiv:2512.11210v1`). -/
theorem norm_mfgMap2_sub_le (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂') (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    (hp₁ : (ν₁, μ₁) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ)
    (hp₂ : (ν₂, μ₂) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ)
    (hρ : mfgInitialRadius hT hα0 hα1 G m₀ ≤ ρ) :
    ‖mfgMap2 hT hα0 hα1 f₂ g₂ m₀ ν₁ μ₁ - mfgMap2 hT hα0 hα1 f₂ g₂ m₀ ν₂ μ₂‖ ≤
      (2 / (1 - α)) * (‖m₀‖ + ρ) *
        (cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) + cf₂ * cg₂' * (2 * ρ) ^ (pf₂ + pg₂') * (‖m₀‖ + ρ) +
          cf₂' * cg₂ * (2 * ρ) ^ (pf₂' + pg₂) * (‖m₀‖ + ρ)) * (‖μ₁ - μ₂‖ + ‖ν₁ - ν₂‖) := by
  have hρ0 : 0 ≤ ρ := (mfgInitialRadius_nonneg hT hα0 hα1 G m₀).trans hρ
  have hν₁ := norm_fst_le_of_mem_closedBall_mfgCenter hp₁ hρ
  have hν₂ := norm_fst_le_of_mem_closedBall_mfgCenter hp₂ hρ
  have hμ₁ := norm_snd_le_of_mem_closedBall_mfgCenter hp₁
  have hμ₂ := norm_snd_le_of_mem_closedBall_mfgCenter hp₂
  rcases isPowerLipschitz_iff.1 hf₂ with ⟨hcf₂, hpf₂, hcf₂', _, _, _⟩
  rcases isPowerLipschitz_iff.1 hg₂ with ⟨hcg₂, hpg₂, hcg₂', _, _, _⟩
  let H₂₁ := nonlocalHamiltonian2 hT hα0 f₂ g₂ ν₁ μ₁
  let H₂₂ := nonlocalHamiltonian2 hT hα0 f₂ g₂ ν₂ μ₂
  have hH₂_b := (norm_nonlocalHamiltonian2_le hT hα0 hf₂ hg₂ ν₁ μ₁).trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg ν₁) hν₁ (add_nonneg hpf₂ hpg₂))
      (mul_nonneg hcf₂ hcg₂)) hμ₁ (norm_nonneg μ₁) (by positivity)
  have hH₂_l : ‖H₂₁ - H₂₂‖ ≤ (2 * cf₂ * cg₂' * (2 * ρ) ^ (pf₂ + pg₂') * (‖m₀‖ + ρ) +
      2 * cf₂' * cg₂ * (2 * ρ) ^ (pf₂' + pg₂) * (‖m₀‖ + ρ) +
      cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂)) * (‖ν₁ - ν₂‖ + ‖μ₁ - μ₂‖) :=
    (norm_nonlocalHamiltonian2_sub_le hT hα0 hf₂ hg₂ hν₁ hν₂ hμ₁ hμ₂).trans_eq
      (by rw [add_comm pg₂ pf₂']; ring)
  have hI₁ := (norm_duhamelPlus_apply_le hT hα0 hα1 H₂₁ (μ₁ - μ₂)).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH₂_b (by positivity)) (norm_nonneg _)
  have hI₂ := (norm_duhamelPlus_apply_le hT hα0 hα1 (H₂₁ - H₂₂) μ₂).trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left hH₂_l (by positivity)) hμ₂ (norm_nonneg μ₂) (by positivity)
  refine (le_of_eq <| congrArg norm (a₂ := duhamelPlus hT hα0 hα1 H₂₁ (μ₁ - μ₂) +
      duhamelPlus hT hα0 hα1 (H₂₁ - H₂₂) μ₂) ?_).trans
    ((norm_add_le _ _).trans <| (add_le_add hI₁ hI₂).trans <| sub_nonneg.1 ?_)
  · rw [mfgMap2_def, mfgMap2_def, (duhamelPlus hT hα0 hα1 H₂₁).map_sub μ₁ μ₂,
      (duhamelPlus hT hα0 hα1).map_sub₂ H₂₁ H₂₂ μ₂]; abel
  · rw [show (2 : ℝ) / (1 - α) = 2 * (1 / (1 - α)) by ring]
    exact (show 0 ≤ (1 / (1 - α)) * (‖m₀‖ + ρ) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) *
      ‖ν₁ - ν₂‖ by positivity).trans_eq (by ring)

/-- Payoff Lipschitz difference bound `\eqref{LipschitzBoundPayoff}` (`arXiv:2512.11210v1`). -/
theorem norm_backwardHeatGrad_terminalDist_sub_le (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hf₂ : IsPowerLipschitz f₂ cf₂ pf₂ cf₂' pf₂') (hg₂ : IsPowerLipschitz g₂ cg₂ pg₂ cg₂' pg₂')
    (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG)
    (hp₁ : (ν₁, μ₁) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ)
    (hp₂ : (ν₂, μ₂) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ)
    (hρ : mfgInitialRadius hT hα0 hα1 G m₀ ≤ ρ) :
    ‖backwardHeatGrad hT (mul_nonneg hα0 hT) (G (terminalDist hT hα0 hα1 f₂ g₂ m₀ ν₁ μ₁) -
      G (terminalDist hT hα0 hα1 f₂ g₂ m₀ ν₂ μ₂))‖ ≤
      Real.sqrt d * cTildeG * mfgUpsilonTilde Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ * (2 / (1 - α)) *
        (‖m₀‖ + ρ) * (cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) +
          cf₂ * cg₂' * (2 * ρ) ^ (pf₂ + pg₂') * (‖m₀‖ + ρ) +
          cf₂' * cg₂ * (2 * ρ) ^ (pf₂' + pg₂) * (‖m₀‖ + ρ)) * (‖μ₁ - μ₂‖ + ‖ν₁ - ν₂‖) := by
  have hω_sub := (le_of_eq <| congrArg norm (a₁ := terminalDist hT hα0 hα1 f₂ g₂ m₀ ν₁ μ₁ -
      terminalDist hT hα0 hα1 f₂ g₂ m₀ ν₂ μ₂) <| by
      rw [← sliceTerminal_mfgMap2, ← sliceTerminal_mfgMap2,
        ← SpaceTimePseudomeasure.sliceTerminal_sub]).trans <|
    (SpaceTimePseudomeasure.norm_sliceTerminal_le hT _).trans
      (norm_mfgMap2_sub_le hT hα0 hα1 hf₂ hg₂ hp₁ hp₂ hρ)
  exact (norm_backwardHeatGrad_payoff_sub_le (S := 2 * ‖m₀‖ +
      (2 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2) hT hα0 hG hω_sub
    ((add_le_add (norm_terminalDist_le_of_mem_closedBall hT hα0 hα1 hf₂ hg₂ hp₁ hρ)
      (norm_terminalDist_le_of_mem_closedBall hT hα0 hα1 hf₂ hg₂ hp₂ hρ)).trans_eq
      (by ring))).trans_eq (by rw [mfgUpsilonTilde_def]; ring)

/-- Backward Duhamel Lipschitz bound `\eqref{LipschitzBoundI-}` (`arXiv:2512.11210v1`). -/
theorem norm_duhamelMinus_nonlocalHamiltonian1_sub_le (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hf₁ : IsPowerLipschitz f₁ cf₁ pf₁ cf₁' pf₁') (hg₁ : IsPowerLipschitz g₁ cg₁ pg₁ cg₁' pg₁')
    (hp₁ : (ν₁, μ₁) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ)
    (hp₂ : (ν₂, μ₂) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ)
    (hρ : mfgInitialRadius hT hα0 hα1 G m₀ ≤ ρ) :
    ‖duhamelMinus hT hα0 (nonlocalHamiltonian1 hT hα0 f₁ g₁ ν₁ μ₁) -
        duhamelMinus hT hα0 (nonlocalHamiltonian1 hT hα0 f₁ g₁ ν₂ μ₂)‖ ≤
      (d : ℝ) * (2 * cf₁ * cg₁' * (2 * ρ) ^ (pf₁ + pg₁') * (‖m₀‖ + ρ) +
        2 * cg₁ * cf₁' * (2 * ρ) ^ (pg₁ + pf₁') * (‖m₀‖ + ρ) +
        cf₁ * cg₁ * (2 * ρ) ^ (pf₁ + pg₁)) * (‖ν₁ - ν₂‖ + ‖μ₁ - μ₂‖) := by
  rw [← map_sub]
  exact (norm_duhamelMinus_apply_le hT hα0 _).trans <| (mul_le_mul_of_nonneg_left
    (norm_nonlocalHamiltonian1_sub_le hT hα0 hf₁ hg₁
      (norm_fst_le_of_mem_closedBall_mfgCenter hp₁ hρ)
      (norm_fst_le_of_mem_closedBall_mfgCenter hp₂ hρ)
      (norm_snd_le_of_mem_closedBall_mfgCenter hp₁)
      (norm_snd_le_of_mem_closedBall_mfgCenter hp₂)) (Nat.cast_nonneg d)).trans_eq (by ring)

/-! ### 4. Contraction Synthesis and Main Existence Theorem (`Main1`) -/

private def mfgFactorBound (d : ℕ) (α B cTildeBar Υbar : ℝ) : ℝ :=
  max (max (Real.sqrt d * cTildeBar * Υbar * (1 / (1 - α)) * B ^ 2) ((d : ℝ) * B))
    (max (max ((1 / (1 - α)) * B ^ 2) (Real.sqrt d * cTildeBar * Υbar * (2 / (1 - α)) * B))
      (max (d : ℝ) ((2 / (1 - α)) * B)))

private lemma mfgFactorBound_nonneg (d : ℕ) (α B cTildeBar Υbar : ℝ) :
    0 ≤ mfgFactorBound d α B cTildeBar Υbar :=
  (Nat.cast_nonneg d).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

private lemma mfgFactorBound_ge_payoff_grow (d : ℕ) (α B cTildeBar Υbar : ℝ) :
    Real.sqrt d * cTildeBar * Υbar * (1 / (1 - α)) * B ^ 2 ≤
      mfgFactorBound d α B cTildeBar Υbar :=
  (le_max_left _ _).trans (le_max_left _ _)

private lemma mfgFactorBound_ge_dB (d : ℕ) (α B cTildeBar Υbar : ℝ) :
    (d : ℝ) * B ≤ mfgFactorBound d α B cTildeBar Υbar :=
  (le_max_right _ _).trans (le_max_left _ _)

private lemma mfgFactorBound_ge_duhamel_grow (d : ℕ) (α B cTildeBar Υbar : ℝ) :
    (1 / (1 - α)) * B ^ 2 ≤ mfgFactorBound d α B cTildeBar Υbar :=
  (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

private lemma mfgFactorBound_ge_payoff_lip (d : ℕ) (α B cTildeBar Υbar : ℝ) :
    Real.sqrt d * cTildeBar * Υbar * (2 / (1 - α)) * B ≤
      mfgFactorBound d α B cTildeBar Υbar :=
  (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

private lemma mfgFactorBound_ge_d (d : ℕ) (α B cTildeBar Υbar : ℝ) :
    (d : ℝ) ≤ mfgFactorBound d α B cTildeBar Υbar :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma mfgFactorBound_ge_duhamel_lip (d : ℕ) (α B cTildeBar Υbar : ℝ) :
    (2 / (1 - α)) * B ≤ mfgFactorBound d α B cTildeBar Υbar :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma hamiltonian_nonneg (hH : HamiltonianAssumptionAt f₁ f₂ g₁ g₂
    cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂') :
    0 ≤ cf₁ ∧ 0 ≤ cf₁' ∧ 0 ≤ cg₁ ∧ 0 ≤ cg₁' ∧ 0 ≤ cf₂ ∧ 0 ≤ cf₂' ∧ 0 ≤ cg₂ ∧ 0 ≤ cg₂' := by
  rcases hH with ⟨hf₁, hg₁, hf₂, hg₂⟩
  exact ⟨hf₁.1, hf₁.2.2.1, hg₁.1, hg₁.2.2.1, hf₂.1, hf₂.2.2.1, hg₂.1, hg₂.2.2.1⟩

private lemma mul_le_div_of_le_mul {x a b M num k : ℝ} (hxa : x = a * b) (hb0 : 0 ≤ b)
    (haM : a ≤ M) (hk : 0 < k) (h : k * M * b ≤ num) : x ≤ num / k := by
  rw [hxa, le_div_iff₀ hk]
  exact ((show a * b * k = a * (k * b) by ring).le.trans
    (mul_le_mul_of_nonneg_right haM (mul_nonneg hk.le hb0))).trans
    ((show M * (k * b) = k * M * b by ring).le.trans h)

private lemma mfgUpsilonTilde_le_of_bounds {R₀ B Q : ℝ} (hα1 : α < 1)
    (hΨ₂_mono : MonotoneOn Ψ₂ (Set.Ici 0)) (hm₀ : ‖m₀‖ ≤ R₀) (hρ0 : 0 ≤ ρ) (hm₀ρ : ‖m₀‖ + ρ ≤ B)
    (hcf₂ : 0 ≤ cf₂) (hcg₂ : 0 ≤ cg₂) (hQ0 : 0 ≤ Q)
    (hQ : cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) ≤ Q) :
    mfgUpsilonTilde Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ ≤
      Ψ₂ (2 * R₀ + (2 / (1 - α)) * Q * B ^ 2) := by
  have hR₀ : 0 ≤ R₀ := (norm_nonneg m₀).trans hm₀
  have hB0 : 0 ≤ B := (add_nonneg (norm_nonneg m₀) hρ0).trans hm₀ρ
  have hp := mul_le_mul_of_nonneg_left (mul_le_mul hQ (pow_le_pow_left₀ (by positivity) hm₀ρ 2)
    (sq_nonneg _) hQ0) (by positivity : 0 ≤ 2 / (1 - α))
  refine hΨ₂_mono (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) ?_
  calc 2 * ‖m₀‖ + (2 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2
      = 2 * ‖m₀‖ + (2 / (1 - α)) * (cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2) := by ring
    _ ≤ 2 * R₀ + (2 / (1 - α)) * (Q * B ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hm₀ zero_le_two) hp
    _ = 2 * R₀ + (2 / (1 - α)) * Q * B ^ 2 := by ring

private lemma contractingWith_half_closedBall_fixedPt {E : Type*} [MetricSpace E]
    [CompleteSpace E] {c : E} {ρ : ℝ} (hρ : 0 ≤ ρ) {T : E → E}
    (hsf : Set.MapsTo T (Metric.closedBall c ρ) (Metric.closedBall c ρ))
    (hlip : ∀ p ∈ Metric.closedBall c ρ, ∀ q ∈ Metric.closedBall c ρ,
      dist (T p) (T q) ≤ (1 / 2 : ℝ) * dist p q) :
    ∃ z ∈ Metric.closedBall c ρ, Function.IsFixedPt T z ∧
      ∀ w ∈ Metric.closedBall c ρ, Function.IsFixedPt T w → w = z := by
  have hcontr : ContractingWith (1 / 2 : ℝ≥0)
      (hsf.restrict T (Metric.closedBall c ρ) (Metric.closedBall c ρ)) :=
    ⟨by norm_num, lipschitzWith_iff_dist_le_mul.2 fun p q ↦ hlip p.1 p.2 q.1 q.2⟩
  have : CompleteSpace (Metric.closedBall c ρ) :=
    Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty (Metric.closedBall c ρ) := ⟨⟨c, Metric.mem_closedBall_self hρ⟩⟩
  let z := hcontr.fixedPoint (hsf.restrict T (Metric.closedBall c ρ) (Metric.closedBall c ρ))
  refine ⟨z.1, z.2, congrArg Subtype.val hcontr.fixedPoint_isFixedPt, fun w hw hfw ↦ ?_⟩
  have hfw' : Function.IsFixedPt
      (hsf.restrict T (Metric.closedBall c ρ) (Metric.closedBall c ρ)) ⟨w, hw⟩ :=
    Subtype.ext hfw
  exact congrArg Subtype.val <| hcontr.fixedPoint_unique hfw'

private lemma exists_unique_mildSolution_of_factor_bounds (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hH : HamiltonianAssumptionAt f₁ f₂ g₁ g₂
      cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂')
    (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG) (m₀ : PseudomeasureSpace d 0)
    {B cTildeBar Υbar : ℝ} (hρ_pos : 0 < ρ) (hρ : mfgInitialRadius hT hα0 hα1 G m₀ ≤ ρ)
    (hm₀ρ : ‖m₀‖ + ρ ≤ B) (hcTilde : cTildeG ≤ cTildeBar)
    (hΥt : mfgUpsilonTilde Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ ≤ Υbar)
    (hgrow1 : 4 * mfgFactorBound d α B cTildeBar Υbar * (cf₁ * cg₁ * (2 * ρ) ^ (pf₁ + pg₁)) ≤ ρ)
    (hgrow2 : 4 * mfgFactorBound d α B cTildeBar Υbar * (cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂)) ≤ ρ)
    (hlip1 : 8 * mfgFactorBound d α B cTildeBar Υbar *
      (2 * cf₁ * cg₁' * (2 * ρ) ^ (pf₁ + pg₁') * (‖m₀‖ + ρ) +
        2 * cg₁ * cf₁' * (2 * ρ) ^ (pg₁ + pf₁') * (‖m₀‖ + ρ) +
        cf₁ * cg₁ * (2 * ρ) ^ (pf₁ + pg₁)) ≤ 1)
    (hlip2 : 8 * mfgFactorBound d α B cTildeBar Υbar *
      (cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) + cf₂ * cg₂' * (2 * ρ) ^ (pf₂ + pg₂') * (‖m₀‖ + ρ) +
        cf₂' * cg₂ * (2 * ρ) ^ (pf₂' + pg₂) * (‖m₀‖ + ρ)) ≤ 1) :
    ∃ v m, (v, m) ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ ∧
      IsMildSolution hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m ∧
      ∀ v' m', (v', m') ∈ Metric.closedBall (mfgCenter hT hα0 hα1 G m₀) ρ →
        IsMildSolution hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v' m' → v' = v ∧ m' = m := by
  have : Fact (0 ≤ α * T) := ⟨mul_nonneg hα0 hT⟩
  obtain ⟨hcf₁, hcf₁', hcg₁, hcg₁', hcf₂, hcf₂', hcg₂, hcg₂'⟩ := hamiltonian_nonneg hH
  rcases hH with ⟨hf₁, hg₁, hf₂, hg₂⟩
  rcases payoffAssumption_iff.1 hG with ⟨_, ⟨_, hΨ₂_mono, hΨ₂_nonneg⟩, _, hcTildeG0, _, _⟩
  have hB0 : 0 ≤ B := (add_nonneg (norm_nonneg m₀) hρ_pos.le).trans hm₀ρ
  have hm₀ρ0 : 0 ≤ ‖m₀‖ + ρ := add_nonneg (norm_nonneg m₀) hρ_pos.le
  have hm₀ρ_sq : (‖m₀‖ + ρ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hm₀ρ0 hm₀ρ 2
  have hcTildeBar0 : 0 ≤ cTildeBar := hcTildeG0.trans hcTilde
  have h1a : 0 ≤ 1 / (1 - α) := one_div_nonneg.2 (sub_nonneg.2 hα1.le)
  have h2a : 0 ≤ 2 / (1 - α) := div_nonneg zero_le_two (sub_nonneg.2 hα1.le)
  have hΥt0 : 0 ≤ mfgUpsilonTilde Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ := hΨ₂_nonneg _ (by positivity)
  have hΥbar0 : 0 ≤ Υbar := hΥt0.trans hΥt
  have hΥ_le : mfgUpsilon Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ ≤ Υbar := by
    refine (hΨ₂_mono (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (by positivity)) ?_).trans hΥt
    refine sub_nonneg.1 ((show 0 ≤ (1 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) *
      (‖m₀‖ + ρ) ^ 2 by positivity).trans_eq ?_)
    rw [show (2 : ℝ) / (1 - α) = 2 * (1 / (1 - α)) by ring]; ring
  have hΥ0 : 0 ≤ mfgUpsilon Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ := hΨ₂_nonneg _ (by positivity)
  have hG1 : Real.sqrt d * cTildeG * mfgUpsilon Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ ≤
      Real.sqrt d * cTildeBar * Υbar :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcTilde (Real.sqrt_nonneg d)) hΥ_le hΥ0
      (mul_nonneg (Real.sqrt_nonneg d) hcTildeBar0)
  have hG2 : Real.sqrt d * cTildeG * mfgUpsilonTilde Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ ≤
      Real.sqrt d * cTildeBar * Υbar :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcTilde (Real.sqrt_nonneg d)) hΥt hΥt0
      (mul_nonneg (Real.sqrt_nonneg d) hcTildeBar0)
  set M := mfgFactorBound d α B cTildeBar Υbar
  set Q₁ := 2 * cf₁ * cg₁' * (2 * ρ) ^ (pf₁ + pg₁') * (‖m₀‖ + ρ) +
    2 * cg₁ * cf₁' * (2 * ρ) ^ (pg₁ + pf₁') * (‖m₀‖ + ρ) + cf₁ * cg₁ * (2 * ρ) ^ (pf₁ + pg₁)
  set Q₂ := cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) +
    cf₂ * cg₂' * (2 * ρ) ^ (pf₂ + pg₂') * (‖m₀‖ + ρ) +
    cf₂' * cg₂ * (2 * ρ) ^ (pf₂' + pg₂) * (‖m₀‖ + ρ)
  have hQ₁0 : 0 ≤ Q₁ := by positivity
  have hQ₂0 : 0 ≤ Q₂ := by positivity
  have hl1 : Real.sqrt d * cTildeG * mfgUpsilonTilde Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ *
      (2 / (1 - α)) * (‖m₀‖ + ρ) * Q₂ ≤ 1 / 8 := by
    have haM : Real.sqrt d * cTildeG * mfgUpsilonTilde Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ *
        (2 / (1 - α)) * (‖m₀‖ + ρ) ≤ M :=
      (mul_le_mul (mul_le_mul_of_nonneg_right hG2 h2a) hm₀ρ hm₀ρ0
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) hcTildeBar0) hΥbar0) h2a)).trans
        (mfgFactorBound_ge_payoff_lip d α B cTildeBar Υbar)
    exact (mul_le_div_of_le_mul rfl hQ₂0 haM (by norm_num) hlip2).trans_eq (by norm_num)
  have hl2 : (d : ℝ) * Q₁ ≤ 1 / 8 :=
    (mul_le_div_of_le_mul rfl hQ₁0 (mfgFactorBound_ge_d d α B cTildeBar Υbar)
      (by norm_num) hlip1).trans_eq (by norm_num)
  have hl3 : (2 / (1 - α)) * (‖m₀‖ + ρ) * Q₂ ≤ 1 / 4 := by
    have haM : (2 / (1 - α)) * (‖m₀‖ + ρ) ≤ M :=
      (mul_le_mul_of_nonneg_left hm₀ρ h2a).trans
        (mfgFactorBound_ge_duhamel_lip d α B cTildeBar Υbar)
    have h8 : (2 / (1 - α)) * (‖m₀‖ + ρ) * Q₂ ≤ 1 / 8 :=
      mul_le_div_of_le_mul rfl hQ₂0 haM (by norm_num) hlip2
    linarith only [h8]
  have hb1 : Real.sqrt d * cTildeG * cf₂ * cg₂ * mfgUpsilon Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ *
      (1 / (1 - α)) * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2 ≤ ρ / 4 := by
    have haM : Real.sqrt d * cTildeG * mfgUpsilon Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ *
        (1 / (1 - α)) * (‖m₀‖ + ρ) ^ 2 ≤ M :=
      (mul_le_mul (mul_le_mul_of_nonneg_right hG1 h1a) hm₀ρ_sq (sq_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg d) hcTildeBar0) hΥbar0) h1a)).trans
        (mfgFactorBound_ge_payoff_grow d α B cTildeBar Υbar)
    exact mul_le_div_of_le_mul (by ring) (by positivity) haM (by norm_num) hgrow2
  have hb2 : (d : ℝ) * cf₁ * cg₁ * (2 * ρ) ^ (pf₁ + pg₁) * (‖m₀‖ + ρ) ≤ ρ / 4 := by
    have haM : (d : ℝ) * (‖m₀‖ + ρ) ≤ M :=
      (mul_le_mul_of_nonneg_left hm₀ρ (Nat.cast_nonneg d)).trans
        (mfgFactorBound_ge_dB d α B cTildeBar Υbar)
    exact mul_le_div_of_le_mul (by ring) (by positivity) haM (by norm_num) hgrow1
  have hb3 : (1 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2 ≤ ρ / 2 := by
    have haM : (1 / (1 - α)) * (‖m₀‖ + ρ) ^ 2 ≤ M :=
      (mul_le_mul_of_nonneg_left hm₀ρ_sq h1a).trans
        (mfgFactorBound_ge_duhamel_grow d α B cTildeBar Υbar)
    have h4 : (1 / (1 - α)) * cf₂ * cg₂ * (2 * ρ) ^ (pf₂ + pg₂) * (‖m₀‖ + ρ) ^ 2 ≤ ρ / 4 :=
      mul_le_div_of_le_mul (by ring) (by positivity) haM (by norm_num) hgrow2
    linarith only [h4, hρ_pos]
  let c₀ := mfgCenter hT hα0 hα1 G m₀
  let Tmap := mfgMap hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀
  have hsf := mapsTo_mfgMap_closedBall hT hα0 hα1 ⟨hf₁, hg₁, hf₂, hg₂⟩ hG m₀ hρ hb1 hb2 hb3
  have hlip : ∀ p ∈ Metric.closedBall c₀ ρ, ∀ q ∈ Metric.closedBall c₀ ρ,
      dist (Tmap p) (Tmap q) ≤ (1 / 2 : ℝ) * dist p q := fun p hp q hq ↦ by
    have hsum : ‖p.1 - q.1‖ + ‖p.2 - q.2‖ ≤ 2 * dist p q := norm_sub_add_le_two_mul_dist p q
    have hsum0 : 0 ≤ ‖p.1 - q.1‖ + ‖p.2 - q.2‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsum0' : 0 ≤ ‖p.2 - q.2‖ + ‖p.1 - q.1‖ := by linarith only [hsum0]
    have hT1_1 : ‖backwardHeatGrad hT (mul_nonneg hα0 hT)
        (G (terminalDist hT hα0 hα1 f₂ g₂ m₀ p.1 p.2) -
          G (terminalDist hT hα0 hα1 f₂ g₂ m₀ q.1 q.2))‖ ≤
        (1 / 8 : ℝ) * (‖p.2 - q.2‖ + ‖p.1 - q.1‖) :=
      (norm_backwardHeatGrad_terminalDist_sub_le hT hα0 hα1 hf₂ hg₂ hG hp hq hρ).trans
        (mul_le_mul_of_nonneg_right hl1 hsum0')
    have hT1_2 : ‖duhamelMinus hT hα0 (nonlocalHamiltonian1 hT hα0 f₁ g₁ p.1 p.2) -
        duhamelMinus hT hα0 (nonlocalHamiltonian1 hT hα0 f₁ g₁ q.1 q.2)‖ ≤
        (1 / 8 : ℝ) * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) :=
      (norm_duhamelMinus_nonlocalHamiltonian1_sub_le hT hα0 hα1 hf₁ hg₁ hp hq hρ).trans
        (mul_le_mul_of_nonneg_right hl2 hsum0)
    have hT1 : ‖(Tmap p).1 - (Tmap q).1‖ ≤ (1 / 2 : ℝ) * dist p q := by
      rw [mfgMap_fst, mfgMap_fst]
      have htri := norm_mfgMap1_sub_le (f₁ := f₁) (g₁ := g₁) (f₂ := f₂) (g₂ := g₂) (G := G)
        hT hα0 hα1 m₀ p.1 q.1 p.2 q.2
      calc ‖mfgMap1 hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ p.1 p.2 -
              mfgMap1 hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ q.1 q.2‖
          ≤ _ := htri
        _ ≤ (1 / 8 : ℝ) * (‖p.2 - q.2‖ + ‖p.1 - q.1‖) +
              (1 / 8 : ℝ) * (‖p.1 - q.1‖ + ‖p.2 - q.2‖) := add_le_add hT1_1 hT1_2
        _ ≤ (1 / 2 : ℝ) * dist p q := by linarith only [hsum]
    have hT2 : ‖(Tmap p).2 - (Tmap q).2‖ ≤ (1 / 2 : ℝ) * dist p q := by
      rw [mfgMap_snd, mfgMap_snd]
      have h2 := (norm_mfgMap2_sub_le hT hα0 hα1 hf₂ hg₂ hp hq hρ).trans
        (mul_le_mul_of_nonneg_right hl3 hsum0')
      linarith only [h2, hsum]
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_le hT1 hT2
  obtain ⟨z, hz_mem, hz_fp, hz_uniq⟩ := contractingWith_half_closedBall_fixedPt hρ_pos.le hsf hlip
  refine ⟨z.1, z.2, hz_mem,
    (isMildSolution_iff_isFixedPt hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ z.1 z.2).2 hz_fp,
    fun v' m' hm' hsol' ↦ ?_⟩
  exact Prod.ext_iff.1 <| hz_uniq (v', m') hm'
    ((isMildSolution_iff_isFixedPt hT hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v' m').1 hsol')

private lemma exists_pos_mul_rpow_le (C : ℝ) {q bound : ℝ} (hq : 0 < q) (hbound : 0 < bound) :
    ∃ r > 0, ∀ x, 0 ≤ x → x ≤ r → C * x ^ q ≤ bound := by
  let M := max C 0 + 1; have hM : 0 < M := by positivity
  refine ⟨(bound / M) ^ (1 / q), Real.rpow_pos_of_pos (div_pos hbound hM) _, fun x hx0 hxr ↦ ?_⟩
  have hxq : x ^ q ≤ bound / M := (Real.rpow_le_rpow hx0 hxr hq.le).trans_eq <|
    (Real.rpow_mul (div_nonneg hbound.le hM.le) _ _).symm.trans
      (by rw [one_div_mul_cancel hq.ne', Real.rpow_one])
  exact (mul_le_mul_of_nonneg_right ((le_max_left C 0).trans (by dsimp [M]; linarith only []))
    (Real.rpow_nonneg hx0 q)).trans ((mul_le_mul_of_nonneg_left hxq hM.le).trans_eq
      (mul_div_cancel₀ bound hM.ne'))

private lemma mul_lip_le_one₁ {M C a₁ a₂ a₃ w₁ w₂ w₃ mρ B W : ℝ}
    (hM : 0 ≤ M) (hmρ0 : 0 ≤ mρ) (hmρB : mρ ≤ B) (hW : 0 ≤ W)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hw₁ : w₁ ≤ W) (hw₂ : w₂ ≤ W) (hw₃ : w₃ ≤ W) (haC : a₁ * B + a₂ * B + a₃ ≤ C)
    (hMC : 8 * M * C * W ≤ 1) : 8 * M * (a₁ * w₁ * mρ + a₂ * w₂ * mρ + a₃ * w₃) ≤ 1 := by
  have h1 := ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₁ ha₁) hmρ0).trans
    (mul_le_mul_of_nonneg_left hmρB (mul_nonneg ha₁ hW))).trans_eq (mul_right_comm a₁ W B)
  have h2 := ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw₂ ha₂) hmρ0).trans
    (mul_le_mul_of_nonneg_left hmρB (mul_nonneg ha₂ hW))).trans_eq (mul_right_comm a₂ W B)
  have hs : a₁ * w₁ * mρ + a₂ * w₂ * mρ + a₃ * w₃ ≤ (a₁ * B + a₂ * B + a₃) * W := by
    linarith only [h1, h2, mul_le_mul_of_nonneg_left hw₃ ha₃]
  exact ((mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right haC hW))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hM)).trans_eq (by ring)).trans hMC

private lemma mul_lip_le_one₂ {M C a₁ a₂ a₃ w₁ w₂ w₃ mρ B W : ℝ}
    (hM : 0 ≤ M) (hmρ0 : 0 ≤ mρ) (hmρB : mρ ≤ B) (hW : 0 ≤ W)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (hw₁ : w₁ ≤ W) (hw₂ : w₂ ≤ W) (hw₃ : w₃ ≤ W) (haC : a₁ * B + a₂ * B + a₃ ≤ C)
    (hMC : 8 * M * C * W ≤ 1) : 8 * M * (a₃ * w₃ + a₁ * w₁ * mρ + a₂ * w₂ * mρ) ≤ 1 :=
  (show 8 * M * (a₃ * w₃ + a₁ * w₁ * mρ + a₂ * w₂ * mρ) =
    8 * M * (a₁ * w₁ * mρ + a₂ * w₂ * mρ + a₃ * w₃) by ring).le.trans
    (mul_lip_le_one₁ hM hmρ0 hmρB hW ha₁ ha₂ ha₃ hw₁ hw₂ hw₃ haC hMC)

/-- Uniform-in-$R_0$ small-payoff existence and local uniqueness (`\label{Main1}`, part (a)). -/
theorem exists_unique_mildSolution_of_small_payoff_uniform (hT : 0 < T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hH : HamiltonianAssumptionAt f₁ f₂ g₁ g₂
      cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂')
    (hpf₁g₁ : 1 < pf₁ + pg₁) (hpf₂g₂ : 1 < pf₂ + pg₂)
    (hpf₁g₁' : 0 < pf₁ + pg₁') (hpf₁'g₁ : 0 < pf₁' + pg₁)
    (hpf₂g₂' : 0 < pf₂ + pg₂') (hpf₂'g₂ : 0 < pf₂' + pg₂)
    (hΨ₁ : IsPayoffModulus Ψ₁) (hΨ₂ : IsPayoffModulus Ψ₂)
    {R₀ ρ_max : ℝ} (hR₀ : 0 ≤ R₀) (hρ_max : 0 < ρ_max) :
    ∃ ε > 0, ∀ (m₀ : PseudomeasureSpace d 0), ‖m₀‖ ≤ R₀ →
      ∀ (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)) (cG cTildeG : ℝ),
        PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG → cG + cTildeG < ε →
        ∃ ρ > 0, ∃ v m, (v, m) ∈ Metric.closedBall (mfgCenter hT.le hα0 hα1 G m₀) ρ ∧
          IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m ∧
          ‖v‖ ≤ ρ_max ∧ ‖m‖ ≤ R₀ + ρ_max ∧
          (∀ v' m', (v', m') ∈ Metric.closedBall (mfgCenter hT.le hα0 hα1 G m₀) ρ →
            IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v' m' → v' = v ∧ m' = m) := by
  obtain ⟨hcf₁, hcf₁', hcg₁, hcg₁', hcf₂, hcf₂', hcg₂, hcg₂'⟩ := hamiltonian_nonneg hH
  rcases hΨ₁ with ⟨_, hΨ₁_mono, hΨ₁_nonneg⟩; rcases hΨ₂ with ⟨_, hΨ₂_mono, _⟩
  let qmin := min (min (pf₁ + pg₁ - 1) (pf₂ + pg₂ - 1))
    (min (min (pf₁ + pg₁') (pf₁' + pg₁)) (min (pf₂ + pg₂') (pf₂' + pg₂)))
  have hqmin_pos : 0 < qmin := lt_min (lt_min (sub_pos.2 hpf₁g₁) (sub_pos.2 hpf₂g₂))
    (lt_min (lt_min hpf₁g₁' hpf₁'g₁) (lt_min hpf₂g₂' hpf₂'g₂))
  let B := R₀ + 1; have hB0 : 0 ≤ B := by dsimp [B]; positivity
  let Υbar := Ψ₂ (2 * R₀ + (2 / (1 - α)) * (cf₂ * cg₂) * B ^ 2)
  let M := mfgFactorBound d α B 1 Υbar; have hM0 := mfgFactorBound_nonneg d α B 1 Υbar
  let K := cf₁ * cg₁ + cf₂ * cg₂ + 2 * cf₁ * cg₁' * B + 2 * cg₁ * cf₁' * B +
    cf₂ * cg₂' * B + cf₂' * cg₂ * B
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := exists_pos_mul_rpow_le (8 * M * K) hqmin_pos zero_lt_one
  let x₀ := min (min 1 ρ_max) r₀
  have hx₀_pos : 0 < x₀ := lt_min (lt_min zero_lt_one hρ_max) hr₀_pos
  have hx₀_le_one : x₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hx₀_le_ρmax : x₀ ≤ ρ_max := (min_le_left _ _).trans (min_le_right _ _)
  let ρ := x₀ / 2; have hρ_pos : 0 < ρ := half_pos hx₀_pos
  have h2ρ_eq : 2 * ρ = x₀ := mul_div_cancel₀ x₀ two_ne_zero
  have hMK : 8 * M * K * x₀ ^ qmin ≤ 1 := hr₀ x₀ hx₀_pos.le (min_le_right _ _)
  have hxp {p : ℝ} (hp : qmin ≤ p) : (2 * ρ) ^ p ≤ x₀ ^ qmin := by
    rw [h2ρ_eq]; exact Real.rpow_le_rpow_of_exponent_ge hx₀_pos hx₀_le_one hp
  have hq1 : qmin ≤ pf₁ + pg₁ - 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hq2 : qmin ≤ pf₂ + pg₂ - 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hq12' : qmin ≤ pg₁ + pf₁' := by
    rw [add_comm]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hΨ₁R₀ : 0 ≤ Ψ₁ R₀ := hΨ₁_nonneg R₀ hR₀
  let D := Real.sqrt d * R₀ * Ψ₁ R₀ + 1; have hD_pos : 0 < D := by positivity
  refine ⟨min 1 (ρ / D), lt_min zero_lt_one (div_pos hρ_pos hD_pos),
    fun m₀ hm₀ G cG cTildeG hG hcG_lt ↦ ?_⟩
  rcases payoffAssumption_iff.1 hG with ⟨_, _, hcG0, hcTildeG0, _, _⟩
  have hcTilde1 : cTildeG ≤ 1 := by linarith only [hcG_lt, hcG0, min_le_left 1 (ρ / D)]
  have hR₁_le : mfgInitialRadius hT.le hα0 hα1 G m₀ ≤ ρ := by
    have hm₀0 : 0 ≤ ‖m₀‖ := norm_nonneg m₀; have hΨm₀0 : 0 ≤ Ψ₁ ‖m₀‖ := hΨ₁_nonneg _ hm₀0
    have hm₀_Ψ := mul_le_mul_of_nonneg_left
      (mul_le_mul hm₀ (hΨ₁_mono hm₀0 hR₀ hm₀) hΨm₀0 hR₀) (Real.sqrt_nonneg d)
    have hcG_le : cG ≤ ρ / D :=
      (by linarith only [hcG_lt, hcTildeG0] : cG ≤ min 1 (ρ / D)).trans (min_le_right _ _)
    exact ((mfgInitialRadius_le hT.le hα0 hα1 hG m₀).trans_eq
      (show _ = cG * (Real.sqrt d * (‖m₀‖ * Ψ₁ ‖m₀‖)) by ring)).trans <|
      (mul_le_mul hcG_le (by dsimp [D]; linarith only [hm₀_Ψ]) (by positivity)
        (div_nonneg hρ_pos.le hD_pos.le)).trans_eq (div_mul_cancel₀ ρ hD_pos.ne')
  have hm₀ρ : ‖m₀‖ + ρ ≤ B := by dsimp [B, ρ]; linarith only [hm₀, hx₀_le_one]
  have hΥt : mfgUpsilonTilde Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ ≤ Υbar :=
    mfgUpsilonTilde_le_of_bounds hα1 hΨ₂_mono hm₀ hρ_pos.le hm₀ρ hcf₂ hcg₂ (by positivity) <| by
      rw [h2ρ_eq]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one hx₀_pos.le hx₀_le_one
        (zero_lt_one.trans hpf₂g₂).le) (by positivity)).trans_eq (mul_one _)
  have hgrow {c p : ℝ} (hc0 : 0 ≤ c) (hcK : c ≤ K) (hq : qmin ≤ p - 1) :
      4 * M * (c * (2 * ρ) ^ p) ≤ ρ := by
    rw [h2ρ_eq, show p = (p - 1) + 1 by ring, Real.rpow_add hx₀_pos, Real.rpow_one]
    have hc1 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcK (by positivity))
      (Real.rpow_nonneg hx₀_pos.le qmin)).trans hMK
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hx₀_pos hx₀_le_one hq) hx₀_pos.le) hc0)
      (by positivity)).trans_eq (by rw [← h2ρ_eq]; ring)).trans
      ((mul_le_mul_of_nonneg_right hc1 hρ_pos.le).trans_eq (one_mul ρ))
  have hgrow1 := hgrow (mul_nonneg hcf₁ hcg₁) (sub_nonneg.1 (by dsimp [K]; ring_nf; positivity)) hq1
  have hgrow2 := hgrow (mul_nonneg hcf₂ hcg₂) (sub_nonneg.1 (by dsimp [K]; ring_nf; positivity)) hq2
  obtain ⟨v, m, hvm_mem, hvm_sol, hvm_uniq⟩ := exists_unique_mildSolution_of_factor_bounds
    hT.le hα0 hα1 hH hG m₀ hρ_pos hR₁_le hm₀ρ hcTilde1 hΥt hgrow1 hgrow2
    (mul_lip_le_one₁ hM0 (by positivity) hm₀ρ (Real.rpow_nonneg hx₀_pos.le qmin) (by positivity)
      (by positivity) (by positivity)
      (hxp ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) (hxp hq12')
      (hxp (by linarith only [hq1])) (sub_nonneg.1 (by dsimp [K]; ring_nf; positivity)) hMK)
    (mul_lip_le_one₂ hM0 (by positivity) hm₀ρ (Real.rpow_nonneg hx₀_pos.le qmin) (by positivity)
      (by positivity) (by positivity)
      (hxp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (hxp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      (hxp (by linarith only [hq2])) (sub_nonneg.1 (by dsimp [K]; ring_nf; positivity)) hMK)
  exact ⟨ρ, hρ_pos, v, m, hvm_mem, hvm_sol,
    (norm_fst_le_of_mem_closedBall_mfgCenter hvm_mem hR₁_le).trans (h2ρ_eq.le.trans hx₀_le_ρmax),
    (norm_snd_le_of_mem_closedBall_mfgCenter hvm_mem).trans
      (add_le_add hm₀ (by dsimp [ρ]; linarith only [hx₀_pos, hx₀_le_ρmax])), hvm_uniq⟩

/-- Small-payoff existence and local uniqueness (`\label{Main1}`, part (a)). -/
theorem exists_unique_mildSolution_of_small_payoff (hT : 0 < T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hH : HamiltonianAssumptionAt f₁ f₂ g₁ g₂
      cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂')
    (hpf₁g₁ : 1 < pf₁ + pg₁) (hpf₂g₂ : 1 < pf₂ + pg₂)
    (hpf₁g₁' : 0 < pf₁ + pg₁') (hpf₁'g₁ : 0 < pf₁' + pg₁)
    (hpf₂g₂' : 0 < pf₂ + pg₂') (hpf₂'g₂ : 0 < pf₂' + pg₂)
    (hΨ₁ : IsPayoffModulus Ψ₁) (hΨ₂ : IsPayoffModulus Ψ₂) (m₀ : PseudomeasureSpace d 0) :
    ∃ ε > 0, ∀ (G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)) (cG cTildeG : ℝ),
      PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG → cG + cTildeG < ε →
      ∃ ρ > 0, ∃ v m, (v, m) ∈ Metric.closedBall (mfgCenter hT.le hα0 hα1 G m₀) ρ ∧
        IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m ∧
        (∀ v' m', (v', m') ∈ Metric.closedBall (mfgCenter hT.le hα0 hα1 G m₀) ρ →
          IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v' m' → v' = v ∧ m' = m) := by
  obtain ⟨ε, hε, hunif⟩ := exists_unique_mildSolution_of_small_payoff_uniform hT hα0 hα1 hH
    hpf₁g₁ hpf₂g₂ hpf₁g₁' hpf₁'g₁ hpf₂g₂' hpf₂'g₂ hΨ₁ hΨ₂ (norm_nonneg m₀) zero_lt_one
  refine ⟨ε, hε, fun G cG cTildeG hG hcG ↦ ?_⟩
  obtain ⟨ρ, hρ, v, m, hmem, hsol, _, _, huniq⟩ := hunif m₀ le_rfl G cG cTildeG hG hcG
  exact ⟨ρ, hρ, v, m, hmem, hsol, huniq⟩

end BallEstimates

/-- Small-Hamiltonian existence and local uniqueness (`\label{Main1}`, part (b)). -/
theorem exists_unique_mildSolution_of_small_hamiltonian {d : ℕ} {T α : ℝ}
    (hT : 0 < T) (hα0 : 0 ≤ α) (hα1 : α < 1) {pf₁ pf₁' pg₁ pg₁' pf₂ pf₂' pg₂ pg₂' : ℝ}
    (hpf₁ : 0 ≤ pf₁) (hpf₁' : 0 ≤ pf₁') (hpg₁ : 0 ≤ pg₁) (hpg₁' : 0 ≤ pg₁')
    (hpf₂ : 0 ≤ pf₂) (hpf₂' : 0 ≤ pf₂') (hpg₂ : 0 ≤ pg₂) (hpg₂' : 0 ≤ pg₂')
    {G : PseudomeasureSpace d (α * T) → WienerC1Space d (α * T)} {Ψ₁ Ψ₂ : ℝ → ℝ} {cG cTildeG : ℝ}
    (hG : PayoffAssumption G Ψ₁ Ψ₂ cG cTildeG) (m₀ : PseudomeasureSpace d 0) :
    ∃ ε > 0,
      ∀ (f₁ f₂ g₁ : VecSpaceTimeWiener d T (α * T) → SpaceTimeWiener d T (α * T))
        (g₂ : VecSpaceTimeWiener d T (α * T) → VecSpaceTimeWiener d T (α * T))
        (cf₁ cf₁' cg₁ cg₁' cf₂ cf₂' cg₂ cg₂' : ℝ),
        HamiltonianAssumptionAt f₁ f₂ g₁ g₂
          cf₁ pf₁ cf₁' pf₁' cg₁ pg₁ cg₁' pg₁' cf₂ pf₂ cf₂' pf₂' cg₂ pg₂ cg₂' pg₂' →
        cf₁ * cg₁ + cf₂ * cg₂ + cf₁' * cg₁ + cf₁ * cg₁' + cf₂ * cg₂' + cf₂' * cg₂ < ε →
        ∃ ρ > 0, ∃ v m, (v, m) ∈ Metric.closedBall (mfgCenter hT.le hα0 hα1 G m₀) ρ ∧
          IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v m ∧
          (∀ v' m', (v', m') ∈ Metric.closedBall (mfgCenter hT.le hα0 hα1 G m₀) ρ →
            IsMildSolution hT.le hα0 hα1 f₁ g₁ f₂ g₂ G m₀ v' m' → v' = v ∧ m' = m) := by
  rcases payoffAssumption_iff.1 hG with ⟨_, ⟨_, hΨ₂_mono, _⟩, _, _, _, _⟩
  let ρ := mfgInitialRadius hT.le hα0 hα1 G m₀ + 1
  have hρ_ge_one : 1 ≤ ρ := by dsimp [ρ]; linarith only [mfgInitialRadius_nonneg hT.le hα0 hα1 G m₀]
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ_ge_one
  have h2ρ_ge_one : 1 ≤ 2 * ρ := by linarith only [hρ_ge_one]
  let B := ‖m₀‖ + ρ; have hB0 : 0 ≤ B := add_nonneg (norm_nonneg m₀) hρ_pos.le
  let P := pf₁ + pf₁' + pg₁ + pg₁' + pf₂ + pf₂' + pg₂ + pg₂'
  let W := (2 * ρ) ^ P; have hW0 : 0 ≤ W := Real.rpow_nonneg (by positivity) P
  have hw {p : ℝ} (hp : p ≤ P) : (2 * ρ) ^ p ≤ W := Real.rpow_le_rpow_of_exponent_le h2ρ_ge_one hp
  have hp1 : pf₁ + pg₁ ≤ P := by dsimp [P]; linarith only [hpf₁', hpg₁', hpf₂, hpf₂', hpg₂, hpg₂']
  have hp2 : pf₂ + pg₂ ≤ P := by dsimp [P]; linarith only [hpf₁, hpf₁', hpg₁, hpg₁', hpf₂', hpg₂']
  let Υbar := Ψ₂ (2 * ‖m₀‖ + (2 / (1 - α)) * W * B ^ 2)
  let M := mfgFactorBound d α B cTildeG Υbar; have hM0 := mfgFactorBound_nonneg d α B cTildeG Υbar
  let Kmax := 8 * M * (2 * B + 1) * W + 1; have hKmax_pos : 0 < Kmax := by dsimp [Kmax]; positivity
  refine ⟨min 1 (1 / Kmax), lt_min zero_lt_one (div_pos zero_lt_one hKmax_pos),
    fun f₁ f₂ g₁ g₂ cf₁ cf₁' cg₁ cg₁' cf₂ cf₂' cg₂ cg₂' hH hS_lt ↦ ?_⟩
  obtain ⟨hcf₁, hcf₁', hcg₁, hcg₁', hcf₂, hcf₂', hcg₂, hcg₂'⟩ := hamiltonian_nonneg hH
  let S := cf₁ * cg₁ + cf₂ * cg₂ + cf₁' * cg₁ + cf₁ * cg₁' + cf₂ * cg₂' + cf₂' * cg₂
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hKS : 8 * M * ((2 * B + 1) * S) * W ≤ 1 := by
    have hle : 8 * M * (2 * B + 1) * W ≤ Kmax := by dsimp [Kmax]; linarith only []
    exact ((show 8 * M * ((2 * B + 1) * S) * W = 8 * M * (2 * B + 1) * W * S by ring).le.trans
      (mul_le_mul_of_nonneg_right hle hS0)).trans <|
      (mul_le_mul_of_nonneg_left (hS_lt.le.trans (min_le_right _ _)) hKmax_pos.le).trans_eq
        (mul_div_cancel₀ 1 hKmax_pos.ne')
  have hc11 : cf₁ * cg₁ ≤ S := sub_nonneg.1 (by dsimp [S]; ring_nf; positivity)
  have hc22 : cf₂ * cg₂ ≤ S := sub_nonneg.1 (by dsimp [S]; ring_nf; positivity)
  have hΥt : mfgUpsilonTilde Ψ₂ α cf₂ pf₂ cg₂ pg₂ ‖m₀‖ ρ ≤ Υbar :=
    mfgUpsilonTilde_le_of_bounds hα1 hΨ₂_mono le_rfl hρ_pos.le le_rfl hcf₂ hcg₂ hW0 <|
      (mul_le_mul (hc22.trans (hS_lt.le.trans (min_le_left _ _))) (hw hp2) (by positivity)
        zero_le_one).trans_eq (one_mul W)
  have hSW_le : 4 * M * (S * W) ≤ 8 * M * ((2 * B + 1) * S) * W :=
    sub_nonneg.1 <| (show 0 ≤ (16 * B + 4) * M * W * S by positivity).trans_eq (by ring)
  have hgrow1 := ((mul_le_mul_of_nonneg_left (mul_le_mul hc11 (hw hp1) (by positivity) hS0)
    (by positivity)).trans hSW_le).trans (hKS.trans hρ_ge_one)
  have hgrow2 := ((mul_le_mul_of_nonneg_left (mul_le_mul hc22 (hw hp2) (by positivity) hS0)
    (by positivity)).trans hSW_le).trans (hKS.trans hρ_ge_one)
  obtain ⟨v, m, hvm_mem, hvm_sol, hvm_uniq⟩ := exists_unique_mildSolution_of_factor_bounds
    hT.le hα0 hα1 hH hG m₀ hρ_pos (by dsimp [ρ]; linarith only []) le_rfl le_rfl hΥt hgrow1 hgrow2
    (mul_lip_le_one₁ hM0 hB0 le_rfl hW0 (by positivity) (by positivity) (by positivity)
      (hw (by dsimp [P]; linarith only [hpf₁', hpg₁, hpf₂, hpf₂', hpg₂, hpg₂']))
      (hw (by dsimp [P]; linarith only [hpf₁, hpg₁', hpf₂, hpf₂', hpg₂, hpg₂'])) (hw hp1)
      (sub_nonneg.1 <| (show 0 ≤ 2 * B * cf₁ * cg₁ + (2 * B + 1) * (cf₂ * cg₂ + cf₂ * cg₂' +
        cf₂' * cg₂) + cf₁ * cg₁' + cg₁ * cf₁' by positivity).trans_eq (by dsimp [S]; ring)) hKS)
    (mul_lip_le_one₂ hM0 hB0 le_rfl hW0 (by positivity) (by positivity) (by positivity)
      (hw (by dsimp [P]; linarith only [hpf₁, hpf₁', hpg₁, hpg₁', hpf₂', hpg₂]))
      (hw (by dsimp [P]; linarith only [hpf₁, hpf₁', hpg₁, hpg₁', hpf₂, hpg₂'])) (hw hp2)
      (sub_nonneg.1 <| (show 0 ≤ 2 * B * cf₂ * cg₂ + (2 * B + 1) * (cf₁ * cg₁ + cf₁' * cg₁ +
        cf₁ * cg₁') + (B + 1) * (cf₂ * cg₂' + cf₂' * cg₂) by positivity).trans_eq
        (by dsimp [S]; ring)) hKS)
  exact ⟨ρ, hρ_pos, v, m, hvm_mem, hvm_sol, hvm_uniq⟩

end Papers.arxiv_2512_11210
