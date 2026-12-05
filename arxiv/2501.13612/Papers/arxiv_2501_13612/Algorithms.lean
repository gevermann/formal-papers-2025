/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matilde Gargiani, Francesco Micheli, Anastasios Tsiamis, and John Lygeros, "Semismooth Newton
Methods for Risk-Averse Markov Decision Processes", arXiv:2501.13612v1 (2025-01-23),
https://arxiv.org/abs/2501.13612. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.PiecewiseSmooth
public import Papers.arxiv_2501_13612.NewtonApproximations

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Semismooth Newton Algorithms (SNMI–III) and Risk-Averse Optimistic Policy Iteration

Formalization of Sections 4–6 (`\label{sec:SNM1}`–`\label{sec:SNM3}`) of *Semismooth Newton Methods
for Risk-Averse Markov Decision Processes*:

1. **SNM I (`\label{sec:SNM1}`, `Algorithm 1`, `Theorem 6`)**:
   - `IsSNMISeq`, equivalence with `newtonApproxSet1`, existence `exists_isSNMISeq`, global
     monotone convergence `snm1_convergence` (`v_k ≤ v_{k+1}` for `k ≥ 1`, `v_{k+1} ≤ v*`,
     `v_k → v*`), condition `(40)`, and local Q-quadratic convergence
     `snm1_local_quadratic_convergence`.
2. **SNM II, Ruszczyński Inner Loop, and Risk-Averse OPI (`\label{sec:SNM2}`, `Algorithms 2–3`,
   `Theorem 7`)**:
   - `IsSNMIISeq`, equivalence with `newtonApproxSet2`, existence `exists_isSNMIISeq`, monotone
     Q-linear policy-iteration convergence `snm2_convergence` (`k ≥ 1`), Ruszczyński inner loop
     `IsSNMIIInnerSeq` and global monotone convergence `snm2_inner_convergence` (by specialization
     of `snm1_convergence`), condition `(56)`, and `snm2_local_quadratic_convergence`.
   - `IsRiskOPISeq`, specialization to value iteration at `w_k = 1` (`riskOPI_eq_vi_of_const_one`),
     and global convergence `riskOPI_convergence` (`Theorem 7`) for arbitrary `v₀` and `w_k > 0`.
3. **SNM III (`\label{sec:SNM3}`, `Algorithm 4`, `Theorem 8`)**:
   - `IsSNMIIISeq`, equivalence with `newtonApproxSet3`, linear-system characterization
     `(1 - γ • P_π^{v_k}) *ᵥ v_{k+1} = g_π`, condition `(58)`, and
     `snm3_local_quadratic_convergence`.
   - Concrete `Fin 2 × Fin 2` tie counterexample `exists_literal_theorem8_nonunique_fin_two`
     refuting the literal sequence-uniqueness claim of `Theorem 8`.
   - Repaired local Q-superlinear convergence `snm3_local_q_superlinear`: when each
     `v ↦ χ v (P s a)` is locally `PC¹` at `v*`, there exists `ρ > 0` such that every SNM III
     sequence starting in `Metric.ball v* ρ` remains in `Metric.ball v* ρ` and converges
     Q-superlinearly to `v*`.

## Main declarations

- `Papers.arxiv_2501_13612.IsSNMISeq`,
  `Papers.arxiv_2501_13612.exists_isSNMISeq`,
  `Papers.arxiv_2501_13612.snm1_convergence`,
  `Papers.arxiv_2501_13612.snm1_local_quadratic_convergence`.
- `Papers.arxiv_2501_13612.IsSNMIISeq`,
  `Papers.arxiv_2501_13612.exists_isSNMIISeq`,
  `Papers.arxiv_2501_13612.snm2_convergence`,
  `Papers.arxiv_2501_13612.IsSNMIIInnerSeq`,
  `Papers.arxiv_2501_13612.snm2_inner_convergence`,
  `Papers.arxiv_2501_13612.snm2_local_quadratic_convergence`.
- `Papers.arxiv_2501_13612.IsRiskOPISeq`,
  `Papers.arxiv_2501_13612.riskOPI_eq_vi_of_const_one`,
  `Papers.arxiv_2501_13612.riskOPI_convergence`.
- `Papers.arxiv_2501_13612.IsSNMIIISeq`,
  `Papers.arxiv_2501_13612.isSNMIIISeq_iff_linearSystem`,
  `Papers.arxiv_2501_13612.snm3_local_quadratic_convergence`,
  `Papers.arxiv_2501_13612.exists_literal_theorem8_nonunique_fin_two`,
  `Papers.arxiv_2501_13612.snm3_local_q_superlinear`.

## Source correspondence

Formalizes Sections 4–6 (`\label{sec:SNM1}`–`\label{sec:SNM3}`) of
`autosam.tex`:
- Algorithm 1 (`\label{alg:Newton1}`), `(32)`–`(33)` (`\label{eq:newtonupdate_1}`), and Theorem 4.1
  (`\label{th:snm1}`): `IsSNMISeq`, `exists_isSNMISeq`, `snm1_convergence`.
- `(40)` (`\label{eq:ss_snm1}`): `norm_residual_add_newtonApproxMap1_eq`,
  `snm1_local_quadratic_convergence`.
- `(13)`–`(14)` (`\label{eq:policy_evaluation}`), Algorithm 2 (`\label{alg:snm2}`), `(42)`
  (`\label{eq:newton_update2}`), `(43)` (`\label{eq:newton_inneriteration}`), and `(56)`
  (`\label{eq:ss_snm2}`): `IsSNMIISeq`, `snm2_convergence`, `IsSNMIIInnerSeq`,
  `snm2_inner_convergence`, `norm_residual_add_newtonApproxMap2_eq`,
  `snm2_local_quadratic_convergence`.
- `(44)`, Algorithm 3 (`\label{alg:riskaverse_opi}`), and Theorem 5.1 (`\label{th:ra_opi}`):
  `IsRiskOPISeq`, `riskOPI_eq_vi_of_const_one`, `riskOPI_convergence`.
- Algorithm 4 (`\label{alg:Newton3}`), `(57)` (`\label{eq:newtonupdate_3}`), `(58)`
  (`\label{eq:ss_snm3}`), and Theorem 6.1 (`\label{th:Qsuperlinear_contraction}`): `IsSNMIIISeq`,
  `snm3_local_quadratic_convergence`, `exists_literal_theorem8_nonunique_fin_two` (counterexample),
  `snm3_local_q_superlinear` (repaired local Q-superlinear convergence).
-/

@[expose] public section

open Filter Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2501_13612

/-! ### Section 4: Semismooth Newton Method I (SNMI) -/

section SNMI

variable {S A : Type*} [Fintype S]

/-- A sequence `v : ℕ → S → ℝ` satisfies the SNMI recursion if at every step `k` there is a
worst-case kernel `K` at `v k` with `v (k + 1) = auxOptRiskOp K g avail γ hAvail (v (k + 1))`. -/
def IsSNMISeq (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : ℕ → S → ℝ) : Prop :=
  ∀ k : ℕ, ∃ K : S → A → PMF S, IsWorstCaseKernel χ P avail (v k) K ∧
    v (k + 1) = auxOptRiskOp K g avail γ hAvail (v (k + 1))

theorem isSNMISeq_def (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (v : ℕ → S → ℝ) :
    IsSNMISeq χ P g avail γ hAvail v =
      ∀ k : ℕ, ∃ K : S → A → PMF S, IsWorstCaseKernel χ P avail (v k) K ∧
        v (k + 1) = auxOptRiskOp K g avail γ hAvail (v (k + 1)) := rfl

@[simp, grind =]
theorem isSNMISeq_iff {χ : (S → ℝ) → PMF S → ℝ} {P : S → A → PMF S} {g : S → A → ℝ}
    {avail : S → Finset A} {γ : ℝ} {hAvail : ∀ s : S, (avail s).Nonempty} {v : ℕ → S → ℝ} :
    IsSNMISeq χ P g avail γ hAvail v ↔
      ∀ k : ℕ, ∃ K : S → A → PMF S, IsWorstCaseKernel χ P avail (v k) K ∧
        v (k + 1) = auxOptRiskOp K g avail γ hAvail (v (k + 1)) := Iff.rfl

/-- Equivalence between the SNMI fixed-point update and the `newtonApproxSet1` Newton equation
`r(v_k) + ξ(v_{k+1} - v_k) = 0`. -/
theorem isSNMISeq_iff_exists_newtonApproxSet1 (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : ℕ → S → ℝ) :
    IsSNMISeq χ P g avail γ hAvail v ↔
      ∀ k : ℕ, ∃ ξ ∈ newtonApproxSet1 χ P g avail γ hAvail (v k),
        riskBellmanResidual χ P g avail γ hAvail (v k) + ξ (v (k + 1) - v k) = 0 := by
  refine forall_congr' fun k ↦ ?_
  constructor
  · rintro ⟨K, hK, hfix⟩
    refine ⟨newtonApproxMap1 χ P K g avail γ hAvail (v k), ⟨K, hK, rfl⟩, ?_⟩
    have hsum : riskBellmanResidual χ P g avail γ hAvail (v k) +
        newtonApproxMap1 χ P K g avail γ hAvail (v k) (v (k + 1) - v k) =
        v (k + 1) - auxOptRiskOp K g avail γ hAvail (v (k + 1)) := by
      rw [riskBellmanResidual_def, newtonApproxMap1_def, add_sub_cancel]
      abel
    rw [hsum, ← hfix, sub_self]
  · rintro ⟨ξ, ⟨K, hK, rfl⟩, hres⟩
    refine ⟨K, hK, ?_⟩
    have hsum : riskBellmanResidual χ P g avail γ hAvail (v k) +
        newtonApproxMap1 χ P K g avail γ hAvail (v k) (v (k + 1) - v k) =
        v (k + 1) - auxOptRiskOp K g avail γ hAvail (v (k + 1)) := by
      rw [riskBellmanResidual_def, newtonApproxMap1_def, add_sub_cancel]
      abel
    rw [hsum, sub_eq_zero] at hres
    exact hres

/-- Existence of an SNMI sequence starting from any `v₀ : S → ℝ`. -/
theorem exists_isSNMISeq {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) (v₀ : S → ℝ) :
    ∃ v : ℕ → S → ℝ, v 0 = v₀ ∧ IsSNMISeq χ P g avail γ hAvail v := by
  classical
  let step : (S → ℝ) → (S → ℝ) := fun u ↦
    let K := (exists_isWorstCaseKernel hχ P avail u).choose
    auxOptRiskValue K g avail hγ₀ hγ₁ hAvail
  let v : ℕ → S → ℝ := Nat.rec v₀ (fun _ u ↦ step u)
  refine ⟨v, rfl, fun k ↦ ?_⟩
  let hK := exists_isWorstCaseKernel hχ P avail (v k)
  refine ⟨hK.choose, hK.choose_spec, ?_⟩
  change auxOptRiskValue hK.choose g avail hγ₀ hγ₁ hAvail =
    auxOptRiskOp hK.choose g avail γ hAvail (auxOptRiskValue hK.choose g avail hγ₀ hγ₁ hAvail)
  exact (auxOptRiskOp_auxOptRiskValue hK.choose g avail hγ₀ hγ₁ hAvail).symm

/-- Global monotone convergence of SNMI: every sequence satisfying `IsSNMISeq` satisfies
`v (k + 1) ≤ optRiskValue ...`, is monotone nondecreasing for `1 ≤ k`, and converges to
`optRiskValue ...`. -/
theorem snm1_convergence {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    {P : S → A → PMF S} {g : S → A → ℝ} {avail : S → Finset A} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {hAvail : ∀ s : S, (avail s).Nonempty} {v : ℕ → S → ℝ}
    (hv : IsSNMISeq χ P g avail γ hAvail v) :
    let vStar := optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    (∀ k : ℕ, v (k + 1) ≤ vStar) ∧
    (∀ k : ℕ, 1 ≤ k → v k ≤ v (k + 1)) ∧
    Tendsto v atTop (𝓝 vStar) := by
  intro vStar
  choose K hK hfix using hv
  have hv_eq : ∀ k : ℕ, v (k + 1) = auxOptRiskValue (K k) g avail hγ₀ hγ₁ hAvail := fun k ↦
    auxOptRiskValue_unique (K k) g avail hγ₀ hγ₁ hAvail (hfix k).symm
  have hub : ∀ k : ℕ, v (k + 1) ≤ vStar := fun k ↦ by
    rw [hv_eq k]
    refine optRiskValue_le_of_optRiskOp_le expectedRisk (K k) g avail
      isRiskTransitionMap_expectedRisk hγ₀ hγ₁ hAvail ?_
    calc auxOptRiskOp (K k) g avail γ hAvail vStar
        ≤ optRiskOp χ P g avail γ hAvail vStar :=
          auxOptRiskOp_le_optRiskOp g avail hγ₀ hAvail (hK k) vStar
      _ = vStar := optRiskOp_optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
  have hsucc_mono : ∀ k : ℕ, v (k + 1) ≤ v (k + 2) := fun k ↦ by
    have hle : v (k + 1) ≤ auxOptRiskOp (K (k + 1)) g avail γ hAvail (v (k + 1)) := by
      calc v (k + 1)
          = auxOptRiskOp (K k) g avail γ hAvail (v (k + 1)) := hfix k
        _ ≤ optRiskOp χ P g avail γ hAvail (v (k + 1)) :=
            auxOptRiskOp_le_optRiskOp g avail hγ₀ hAvail (hK k) (v (k + 1))
        _ = auxOptRiskOp (K (k + 1)) g avail γ hAvail (v (k + 1)) :=
            (auxOptRiskOp_self_eq g avail γ hAvail (hK (k + 1))).symm
    rw [hv_eq (k + 1)]
    exact le_optRiskValue_of_le_optRiskOp expectedRisk (K (k + 1)) g avail
      isRiskTransitionMap_expectedRisk hγ₀ hγ₁ hAvail hle
  have hmono : ∀ k : ℕ, 1 ≤ k → v k ≤ v (k + 1) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact hsucc_mono m
  let w : ℕ → S → ℝ := fun k ↦ v (k + 1)
  have hw_mono : Monotone w := monotone_nat_of_le_succ hsucc_mono
  have hw_bdd : ∀ s : S, BddAbove (Set.range fun k ↦ w k s) := fun s ↦
    ⟨vStar s, by rintro _ ⟨k, rfl⟩; exact hub k s⟩
  let vHat : S → ℝ := fun s ↦ ⨆ k : ℕ, w k s
  have hw_lim : Tendsto w atTop (𝓝 vHat) := tendsto_pi_nhds.2 fun s ↦
    tendsto_atTop_ciSup (fun a b hab ↦ hw_mono hab s) (hw_bdd s)
  have hD_cont : Continuous (optRiskOp χ P g avail γ hAvail) :=
    (contractingWith_optRiskOp χ P g avail hχ hγ₀ hγ₁ hAvail).2.continuous
  have hD_lim : Tendsto (fun k ↦ optRiskOp χ P g avail γ hAvail (w k)) atTop
      (𝓝 (optRiskOp χ P g avail γ hAvail vHat)) :=
    (hD_cont.tendsto vHat).comp hw_lim
  have hle_D : ∀ k : ℕ, w k ≤ optRiskOp χ P g avail γ hAvail (w k) := fun k ↦ by
    calc w k = auxOptRiskOp (K k) g avail γ hAvail (w k) := hfix k
      _ ≤ optRiskOp χ P g avail γ hAvail (w k) :=
          auxOptRiskOp_le_optRiskOp g avail hγ₀ hAvail (hK k) (w k)
  have hD_le : ∀ k : ℕ, optRiskOp χ P g avail γ hAvail (w k) ≤ w (k + 1) := fun k ↦ by
    calc optRiskOp χ P g avail γ hAvail (w k)
        = auxOptRiskOp (K (k + 1)) g avail γ hAvail (w k) :=
          (auxOptRiskOp_self_eq g avail γ hAvail (hK (k + 1))).symm
      _ ≤ auxOptRiskOp (K (k + 1)) g avail γ hAvail (w (k + 1)) :=
          auxOptRiskOp_mono (K (k + 1)) g avail hγ₀ hAvail (hw_mono (Nat.le_succ k))
      _ = w (k + 1) := (hfix (k + 1)).symm
  have hvHat_fix : optRiskOp χ P g avail γ hAvail vHat = vHat := by
    ext s
    refine le_antisymm ?_ ?_
    · exact le_of_tendsto_of_tendsto ((continuous_apply s).tendsto _ |>.comp hD_lim)
        ((continuous_apply s).tendsto _ |>.comp (hw_lim.comp (tendsto_add_atTop_nat 1)))
        (Eventually.of_forall fun k ↦ hD_le k s)
    · exact le_of_tendsto_of_tendsto ((continuous_apply s).tendsto _ |>.comp hw_lim)
        ((continuous_apply s).tendsto _ |>.comp hD_lim)
        (Eventually.of_forall fun k ↦ hle_D k s)
  have hvHat_eq : vHat = vStar := optRiskValue_unique χ P g avail hχ hγ₀ hγ₁ hAvail hvHat_fix
  have hlim : Tendsto v atTop (𝓝 vStar) := by
    rw [← tendsto_add_atTop_iff_nat 1, ← hvHat_eq]
    exact hw_lim
  exact ⟨hub, hmono, hlim⟩

/-- Residual-approximation norm identity for `newtonApproxMap1`:
`‖r(v) + ξ₁(v, v* - v) - r(v*)‖ = ‖v* - auxOptRiskOp K g avail γ hAvail v*‖`. -/
theorem norm_residual_add_newtonApproxMap1_eq (χ : (S → ℝ) → PMF S → ℝ) (P K : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hχ : IsRiskTransitionMap χ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) (v : S → ℝ) :
    let vStar := optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    ‖riskBellmanResidual χ P g avail γ hAvail v +
        newtonApproxMap1 χ P K g avail γ hAvail v (vStar - v) -
        riskBellmanResidual χ P g avail γ hAvail vStar‖ =
      ‖vStar - auxOptRiskOp K g avail γ hAvail vStar‖ := by
  intro vStar
  have hres : riskBellmanResidual χ P g avail γ hAvail v +
      newtonApproxMap1 χ P K g avail γ hAvail v (vStar - v) =
      vStar - auxOptRiskOp K g avail γ hAvail vStar := by
    rw [riskBellmanResidual_def, newtonApproxMap1_def]
    simp only [add_sub_cancel]
    abel
  rw [hres, riskBellmanResidual_optRiskValue, sub_zero]

/-- Local Q-quadratic convergence for SNMI under a quadratic approximation bound on
`v* - auxOptRiskOp K g avail γ hAvail v*` inside a ball contained in `U'`. -/
theorem snm1_local_quadratic_convergence {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    {P : S → A → PMF S} {g : S → A → ℝ} {avail : S → Finset A} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {hAvail : ∀ s : S, (avail s).Nonempty}
    {U' : Set (S → ℝ)} {ρ C₁ : ℝ}
    (hBall : Metric.ball (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) ρ ⊆ U') (hC₁ : 0 ≤ C₁)
    (hApprox : ∀ u ∈ U', ∀ K : S → A → PMF S, IsWorstCaseKernel χ P avail u K →
      ‖optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail -
        auxOptRiskOp K g avail γ hAvail (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail)‖ ≤
        C₁ * ‖u - optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail‖ ^ 2)
    {v : ℕ → S → ℝ} (hv : IsSNMISeq χ P g avail γ hAvail v)
    (hv0_ball : v 0 ∈ Metric.ball (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) ρ)
    (hv0_rate : (1 - γ)⁻¹ * C₁ * ‖v 0 - optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail‖ < 1) :
    let vStar := optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    let δ := (1 - γ)⁻¹ * C₁ * ‖v 0 - vStar‖
    (∀ k : ℕ, v k ∈ Metric.ball vStar ρ) ∧
    (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ δ * ‖v k - vStar‖) ∧
    (∀ k : ℕ, ‖v k - vStar‖ ≤ δ ^ k * ‖v 0 - vStar‖) ∧
    (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ (1 - γ)⁻¹ * C₁ * ‖v k - vStar‖ ^ 2) ∧
    Tendsto v atTop (𝓝 vStar) ∧
    Optimization.ConvergesQSuperlinearlyTo v vStar := by
  classical
  intro vStar δ
  have h1γ₀ : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.2 (sub_pos.2 hγ₁).le
  have hSeq_set := (isSNMISeq_iff_exists_newtonApproxSet1 χ P g avail γ hAvail v).1 hv
  choose ξseq hξseq using hSeq_set
  refine newtonApprox_quadratic_convergence
    (r := riskBellmanResidual χ P g avail γ hAvail) (vStar := vStar)
    (riskBellmanResidual_optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail)
    (Ξ := newtonApproxSet1 χ P g avail γ hAvail)
    h1γ₀ (fun u ξ hξ d₁ d₂ ↦ by
      obtain ⟨_, -, -, -, -, hinvLip, -⟩ := newtonApproxSet1_spec P g avail hγ₀ hγ₁ hAvail u hξ
      exact hinvLip d₁ d₂)
    hBall hC₁ ?_ hξseq hv0_ball hv0_rate
  intro u huU ξ hξ
  obtain ⟨K, hK, rfl⟩ := hξ
  rw [norm_residual_add_newtonApproxMap1_eq χ P K g avail hχ hγ₀ hγ₁ hAvail u]
  exact hApprox u huU K hK

end SNMI

/-! ### Section 5: Semismooth Newton Method II (SNMII), Inner Loop, and Risk-Averse OPI -/

section SNMIIAndOPIDefs

variable {S A : Type*}

/-- A sequence `v : ℕ → S → ℝ` satisfies the SNMII (risk-averse policy iteration) recursion if
at every step `k` there is a greedy policy `π` at `v k` with
`v (k + 1) = policyRiskOp χ P g avail γ π (v (k + 1))`. -/
def IsSNMIISeq (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : ℕ → S → ℝ) : Prop :=
  ∀ k : ℕ, ∃ π : RiskPolicy avail, IsRiskGreedyPolicy χ P g avail γ hAvail (v k) π ∧
    v (k + 1) = policyRiskOp χ P g avail γ π (v (k + 1))

theorem isSNMIISeq_def (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (v : ℕ → S → ℝ) :
    IsSNMIISeq χ P g avail γ hAvail v =
      ∀ k : ℕ, ∃ π : RiskPolicy avail, IsRiskGreedyPolicy χ P g avail γ hAvail (v k) π ∧
        v (k + 1) = policyRiskOp χ P g avail γ π (v (k + 1)) := rfl

@[simp, grind =]
theorem isSNMIISeq_iff {χ : (S → ℝ) → PMF S → ℝ} {P : S → A → PMF S} {g : S → A → ℝ}
    {avail : S → Finset A} {γ : ℝ} {hAvail : ∀ s : S, (avail s).Nonempty} {v : ℕ → S → ℝ} :
    IsSNMIISeq χ P g avail γ hAvail v ↔
      ∀ k : ℕ, ∃ π : RiskPolicy avail, IsRiskGreedyPolicy χ P g avail γ hAvail (v k) π ∧
        v (k + 1) = policyRiskOp χ P g avail γ π (v (k + 1)) := Iff.rfl

/-- Equivalence between the SNMII policy-iteration update and the `newtonApproxSet2` Newton
equation `r(v_k) + ξ(v_{k+1} - v_k) = 0`. -/
theorem isSNMIISeq_iff_exists_newtonApproxSet2 (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : ℕ → S → ℝ) :
    IsSNMIISeq χ P g avail γ hAvail v ↔
      ∀ k : ℕ, ∃ ξ ∈ newtonApproxSet2 χ P g avail γ hAvail (v k),
        riskBellmanResidual χ P g avail γ hAvail (v k) + ξ (v (k + 1) - v k) = 0 := by
  refine forall_congr' fun k ↦ ?_
  constructor
  · rintro ⟨π, hπ, hfix⟩
    refine ⟨newtonApproxMap2 χ P g avail γ hAvail π (v k), ⟨π, hπ, rfl⟩, ?_⟩
    have hsum : riskBellmanResidual χ P g avail γ hAvail (v k) +
        newtonApproxMap2 χ P g avail γ hAvail π (v k) (v (k + 1) - v k) =
        v (k + 1) - policyRiskOp χ P g avail γ π (v (k + 1)) := by
      rw [riskBellmanResidual_def, newtonApproxMap2_def, add_sub_cancel]
      abel
    rw [hsum, ← hfix, sub_self]
  · rintro ⟨ξ, ⟨π, hπ, rfl⟩, hres⟩
    refine ⟨π, hπ, ?_⟩
    have hsum : riskBellmanResidual χ P g avail γ hAvail (v k) +
        newtonApproxMap2 χ P g avail γ hAvail π (v k) (v (k + 1) - v k) =
        v (k + 1) - policyRiskOp χ P g avail γ π (v (k + 1)) := by
      rw [riskBellmanResidual_def, newtonApproxMap2_def, add_sub_cancel]
      abel
    rw [hsum, sub_eq_zero] at hres
    exact hres

/-- Risk-averse optimistic policy iteration: at each step `k`, `π` is greedy at `v k` and
`v (k + 1) = (policyRiskOp χ P g avail γ π)^[w k] (v k)`. -/
def IsRiskOPISeq (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (w : ℕ → ℕ) (v : ℕ → S → ℝ) : Prop :=
  ∀ k : ℕ, ∃ π : RiskPolicy avail, IsRiskGreedyPolicy χ P g avail γ hAvail (v k) π ∧
    v (k + 1) = (policyRiskOp χ P g avail γ π)^[w k] (v k)

theorem isRiskOPISeq_def (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (w : ℕ → ℕ) (v : ℕ → S → ℝ) :
    IsRiskOPISeq χ P g avail γ hAvail w v =
      ∀ k : ℕ, ∃ π : RiskPolicy avail, IsRiskGreedyPolicy χ P g avail γ hAvail (v k) π ∧
        v (k + 1) = (policyRiskOp χ P g avail γ π)^[w k] (v k) := rfl

@[simp, grind =]
theorem isRiskOPISeq_iff {χ : (S → ℝ) → PMF S → ℝ} {P : S → A → PMF S} {g : S → A → ℝ}
    {avail : S → Finset A} {γ : ℝ} {hAvail : ∀ s : S, (avail s).Nonempty}
    {w : ℕ → ℕ} {v : ℕ → S → ℝ} :
    IsRiskOPISeq χ P g avail γ hAvail w v ↔
      ∀ k : ℕ, ∃ π : RiskPolicy avail, IsRiskGreedyPolicy χ P g avail γ hAvail (v k) π ∧
        v (k + 1) = (policyRiskOp χ P g avail γ π)^[w k] (v k) := Iff.rfl

/-- Existence of a risk-averse OPI sequence starting from any `v₀ : S → ℝ`. -/
theorem exists_isRiskOPISeq (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (w : ℕ → ℕ)
    (v₀ : S → ℝ) :
    ∃ v : ℕ → S → ℝ, v 0 = v₀ ∧ IsRiskOPISeq χ P g avail γ hAvail w v := by
  let v : ℕ → S → ℝ := Nat.rec v₀ fun k u ↦
    (policyRiskOp χ P g avail γ (riskGreedyPolicy χ P g avail γ hAvail u))^[w k] u
  refine ⟨v, rfl, fun k ↦ ⟨riskGreedyPolicy χ P g avail γ hAvail (v k),
    isRiskGreedyPolicy_riskGreedyPolicy χ P g avail γ hAvail (v k), rfl⟩⟩

/-- When `w k = 1` for all `k`, risk-averse OPI recovers risk-averse value iteration
`v k = D^[k] v₀`. -/
theorem riskOPI_eq_vi_of_const_one (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) {v : ℕ → S → ℝ}
    (hv : IsRiskOPISeq χ P g avail γ hAvail (fun _ ↦ 1) v) (k : ℕ) :
    v k = (optRiskOp χ P g avail γ hAvail)^[k] (v 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨π, hπ, hstep⟩ := hv k
    rw [hstep, Function.iterate_one, (isRiskGreedyPolicy_iff _ _ _ _ _ _ _ _).1 hπ, ih,
      Function.iterate_succ_apply']

private lemma iterate_optRiskOp_le_iterate_policyRiskOp {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hAvail : ∀ s : S, (avail s).Nonempty) (π : RiskPolicy avail)
    (m : ℕ) (u : S → ℝ) :
    (optRiskOp χ P g avail γ hAvail)^[m] u ≤ (policyRiskOp χ P g avail γ π)^[m] u := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (optRiskOp_mono χ P g avail hχ hγ₀ hAvail ih).trans
      (optRiskOp_le_policyRiskOp χ P g avail γ hAvail π _)

private lemma iterate_policyRiskOp_le_of_le {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : RiskPolicy avail) {u : S → ℝ}
    (hu : policyRiskOp χ P g avail γ π u ≤ u) (m : ℕ) :
    (policyRiskOp χ P g avail γ π)^[m + 1] u ≤ policyRiskOp χ P g avail γ π u ∧
      policyRiskOp χ P g avail γ π ((policyRiskOp χ P g avail γ π)^[m + 1] u) ≤
        (policyRiskOp χ P g avail γ π)^[m + 1] u := by
  induction m with
  | zero =>
    simpa only [Function.iterate_one] using
      ⟨le_rfl, policyRiskOp_mono χ P g avail hχ hγ₀ π hu⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih.2.trans ih.1, policyRiskOp_mono χ P g avail hχ hγ₀ π ih.2⟩

/-- Existence of an SNMII (risk-averse policy iteration) sequence from any `v₀ : S → ℝ`. -/
theorem exists_isSNMIISeq [Finite S] {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) (v₀ : S → ℝ) :
    ∃ v : ℕ → S → ℝ, v 0 = v₀ ∧ IsSNMIISeq χ P g avail γ hAvail v := by
  have : Fintype S := Fintype.ofFinite S
  let step : (S → ℝ) → (S → ℝ) := fun u ↦
    policyRiskValue χ P g avail hχ hγ₀ hγ₁ (riskGreedyPolicy χ P g avail γ hAvail u)
  let v : ℕ → S → ℝ := Nat.rec v₀ (fun _ u ↦ step u)
  refine ⟨v, rfl, fun k ↦ ⟨riskGreedyPolicy χ P g avail γ hAvail (v k),
    isRiskGreedyPolicy_riskGreedyPolicy χ P g avail γ hAvail (v k), ?_⟩⟩
  change policyRiskValue χ P g avail hχ hγ₀ hγ₁ _ =
    policyRiskOp χ P g avail γ _ (policyRiskValue χ P g avail hχ hγ₀ hγ₁ _)
  exact (policyRiskOp_policyRiskValue χ P g avail hχ hγ₀ hγ₁ _).symm

end SNMIIAndOPIDefs

section SNMIIAndOPI

variable {S A : Type*} [Fintype S]

/-- Global antitone Q-linear convergence of SNMII (Ruszczyński's risk-averse policy iteration):
for `k ≥ 1`, `v* ≤ v_k`, `v_{k+1} ≤ D v_k ≤ v_k`, `‖v_{k+1} - v*‖ ≤ γ * ‖v_k - v*‖`, and
`v_k → v*` geometrically. -/
theorem snm2_convergence {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    {P : S → A → PMF S} {g : S → A → ℝ} {avail : S → Finset A} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {hAvail : ∀ s : S, (avail s).Nonempty} {v : ℕ → S → ℝ}
    (hv : IsSNMIISeq χ P g avail γ hAvail v) :
    let vStar := optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    (∀ k : ℕ, vStar ≤ v (k + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → v (k + 1) ≤ v k) ∧
    (∀ k : ℕ, 1 ≤ k → v (k + 1) ≤ optRiskOp χ P g avail γ hAvail (v k)) ∧
    (∀ k : ℕ, 1 ≤ k → ‖v (k + 1) - vStar‖ ≤ γ * ‖v k - vStar‖) ∧
    (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ γ ^ k * ‖v 1 - vStar‖) ∧
    Tendsto v atTop (𝓝 vStar) := by
  intro vStar
  choose π hπ hfix using hv
  have hv_eq : ∀ k : ℕ, v (k + 1) = policyRiskValue χ P g avail hχ hγ₀ hγ₁ (π k) := fun k ↦
    policyRiskValue_unique χ P g avail hχ hγ₀ hγ₁ (π k) (hfix k).symm
  have hlb : ∀ k : ℕ, vStar ≤ v (k + 1) := fun k ↦ by
    rw [hv_eq k]
    exact optRiskValue_le_policyRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail (π k)
  have hsucc_anti : ∀ k : ℕ, v (k + 2) ≤ v (k + 1) := fun k ↦ by
    have hD_le : policyRiskOp χ P g avail γ (π (k + 1)) (v (k + 1)) ≤ v (k + 1) := by
      calc policyRiskOp χ P g avail γ (π (k + 1)) (v (k + 1))
          = optRiskOp χ P g avail γ hAvail (v (k + 1)) :=
            (isRiskGreedyPolicy_iff _ _ _ _ _ _ _ _).1 (hπ (k + 1))
        _ ≤ policyRiskOp χ P g avail γ (π k) (v (k + 1)) :=
            optRiskOp_le_policyRiskOp χ P g avail γ hAvail (π k) (v (k + 1))
        _ = v (k + 1) := (hfix k).symm
    rw [hv_eq (k + 1)]
    exact policyRiskValue_le_of_policyRiskOp_le χ P g avail hχ hγ₀ hγ₁ (π (k + 1)) hD_le
  have hanti : ∀ k : ℕ, 1 ≤ k → v (k + 1) ≤ v k := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact hsucc_anti m
  have hle_D : ∀ k : ℕ, 1 ≤ k → v (k + 1) ≤ optRiskOp χ P g avail γ hAvail (v k) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    calc v (m + 2)
        = policyRiskOp χ P g avail γ (π (m + 1)) (v (m + 2)) := hfix (m + 1)
      _ ≤ policyRiskOp χ P g avail γ (π (m + 1)) (v (m + 1)) :=
          policyRiskOp_mono χ P g avail hχ hγ₀ (π (m + 1)) (hsucc_anti m)
      _ = optRiskOp χ P g avail γ hAvail (v (m + 1)) :=
          (isRiskGreedyPolicy_iff _ _ _ _ _ _ _ _).1 (hπ (m + 1))
  have hlin : ∀ k : ℕ, 1 ≤ k → ‖v (k + 1) - vStar‖ ≤ γ * ‖v k - vStar‖ := fun k hk ↦ by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))).2 fun s ↦ ?_
    have h0 : 0 ≤ v (k + 1) s - vStar s := sub_nonneg.2 (by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact hlb (m + 1) s)
    have hup : v (k + 1) s - vStar s ≤
        optRiskOp χ P g avail γ hAvail (v k) s - optRiskOp χ P g avail γ hAvail vStar s := by
      have h1 := hle_D k hk s
      have h2 : optRiskOp χ P g avail γ hAvail vStar s = vStar s :=
        congrFun (optRiskOp_optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) s
      linarith
    have hcontr : |optRiskOp χ P g avail γ hAvail (v k) s -
        optRiskOp χ P g avail γ hAvail vStar s| ≤ γ * ‖v k - vStar‖ :=
      (norm_le_pi_norm (optRiskOp χ P g avail γ hAvail (v k) -
        optRiskOp χ P g avail γ hAvail vStar) s).trans
        (norm_optRiskOp_sub_le χ P g avail hχ hγ₀ hAvail (v k) vStar)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg h0]
    exact hup.trans ((le_abs_self _).trans hcontr)
  have hpow : ∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ γ ^ k * ‖v 1 - vStar‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖v (k + 2) - vStar‖
          ≤ γ * ‖v (k + 1) - vStar‖ := hlin (k + 1) (Nat.succ_pos k)
        _ ≤ γ * (γ ^ k * ‖v 1 - vStar‖) := mul_le_mul_of_nonneg_left ih hγ₀
        _ = γ ^ (k + 1) * ‖v 1 - vStar‖ := by rw [pow_succ']; ring
  have hlim : Tendsto v atTop (𝓝 vStar) := by
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hpow ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const ‖v 1 - vStar‖
  exact ⟨hlb, hanti, hle_D, hlin, hpow, hlim⟩

/-- Inner policy-evaluation iteration for SNMII: at each step `i`, `v (i + 1)` solves the linear
system `g_π + γ • P_π^{v_i} *ᵥ v (i + 1)` for a worst-case kernel `K` at `v i`. -/
def IsSNMIIInnerSeq (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (π : RiskPolicy avail) (v : ℕ → S → ℝ) : Prop :=
  ∀ i : ℕ, ∃ K : S → A → PMF S, IsWorstCaseKernel χ P avail (v i) K ∧
    v (i + 1) = (fun s ↦ g s (π.act s)) + γ • (worstCaseKernelMatrix K π *ᵥ v (i + 1))

theorem isSNMIIInnerSeq_def (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (π : RiskPolicy avail) (v : ℕ → S → ℝ) :
    IsSNMIIInnerSeq χ P g avail γ π v =
      ∀ i : ℕ, ∃ K : S → A → PMF S, IsWorstCaseKernel χ P avail (v i) K ∧
        v (i + 1) = (fun s ↦ g s (π.act s)) + γ • (worstCaseKernelMatrix K π *ᵥ v (i + 1)) := rfl

@[simp, grind =]
theorem isSNMIIInnerSeq_iff {χ : (S → ℝ) → PMF S → ℝ} {P : S → A → PMF S} {g : S → A → ℝ}
    {avail : S → Finset A} {γ : ℝ} {π : RiskPolicy avail} {v : ℕ → S → ℝ} :
    IsSNMIIInnerSeq χ P g avail γ π v ↔
      ∀ i : ℕ, ∃ K : S → A → PMF S, IsWorstCaseKernel χ P avail (v i) K ∧
        v (i + 1) = (fun s ↦ g s (π.act s)) + γ • (worstCaseKernelMatrix K π *ᵥ v (i + 1)) :=
  Iff.rfl

/-- Existence of Ruszczyński's inner policy-evaluation sequence from any `v₀ : S → ℝ`. -/
theorem exists_isSNMIIInnerSeq {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (π : RiskPolicy avail) (v₀ : S → ℝ) :
    ∃ v : ℕ → S → ℝ, v 0 = v₀ ∧ IsSNMIIInnerSeq χ P g avail γ π v := by
  classical
  let step : (S → ℝ) → (S → ℝ) := fun u ↦
    let K := (exists_isWorstCaseKernel hχ P avail u).choose
    auxPolicyRiskValue K g avail hγ₀ hγ₁ π
  let v : ℕ → S → ℝ := Nat.rec v₀ (fun _ u ↦ step u)
  refine ⟨v, rfl, fun i ↦ ?_⟩
  let hK := exists_isWorstCaseKernel hχ P avail (v i)
  refine ⟨hK.choose, hK.choose_spec, ?_⟩
  have hfix : auxPolicyRiskValue hK.choose g avail hγ₀ hγ₁ π =
      auxPolicyRiskOp hK.choose g avail γ π (auxPolicyRiskValue hK.choose g avail hγ₀ hγ₁ π) :=
    (auxPolicyRiskOp_auxPolicyRiskValue hK.choose g avail hγ₀ hγ₁ π).symm
  rw [auxPolicyRiskOp_eq_add_smul_mulVec] at hfix
  exact hfix

/-- Global monotone convergence of the SNMII inner policy-evaluation loop: for any policy `π`,
`v (i + 1) ≤ policyRiskValue ... π`, `v i ≤ v (i + 1)` for `1 ≤ i`, and
`v i → policyRiskValue ... π`, obtained by specializing `snm1_convergence` to `{π.act s}`. -/
theorem snm2_inner_convergence {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    {P : S → A → PMF S} {g : S → A → ℝ} {avail : S → Finset A} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {π : RiskPolicy avail} {v : ℕ → S → ℝ}
    (hv : IsSNMIIInnerSeq χ P g avail γ π v) :
    let vPi := policyRiskValue χ P g avail hχ hγ₀ hγ₁ π
    (∀ i : ℕ, v (i + 1) ≤ vPi) ∧
    (∀ i : ℕ, 1 ≤ i → v i ≤ v (i + 1)) ∧
    Tendsto v atTop (𝓝 vPi) := by
  classical
  intro vPi
  let avail' : S → Finset A := fun s ↦ {π.act s}
  have hAvail' : ∀ s : S, (avail' s).Nonempty := fun s ↦ ⟨π.act s, Finset.mem_singleton_self _⟩
  have hopt_aux : ∀ (K : S → A → PMF S) (w : S → ℝ),
      auxOptRiskOp K g avail' γ hAvail' w = auxPolicyRiskOp K g avail γ π w := fun K w ↦ by
    ext s
    simp [avail', auxOptRiskOp_apply, auxPolicyRiskOp_apply, Finset.inf'_singleton]
  have hopt_val : optRiskValue χ P g avail' hχ hγ₀ hγ₁ hAvail' = vPi := by
    symm
    refine optRiskValue_unique χ P g avail' hχ hγ₀ hγ₁ hAvail' ?_
    ext s
    have hfix : policyRiskOp χ P g avail γ π vPi s = vPi s :=
      congrFun (policyRiskOp_policyRiskValue χ P g avail hχ hγ₀ hγ₁ π) s
    simpa [avail', optRiskOp_apply, policyRiskOp_apply, riskActionVal_def, Finset.inf'_singleton]
      using hfix
  have hv_snm1 : IsSNMISeq χ P g avail' γ hAvail' v := fun i ↦ by
    obtain ⟨K, hK, hstep⟩ := hv i
    refine ⟨K, fun s a ha ↦ ?_, ?_⟩
    · have ha_eq : a = π.act s := Finset.mem_singleton.1 ha
      subst ha_eq
      exact hK s (π.act s) (π.mem s)
    · rw [hopt_aux K (v (i + 1)), auxPolicyRiskOp_eq_add_smul_mulVec]
      exact hstep
  simpa only [hopt_val] using snm1_convergence hχ hγ₀ hγ₁ hv_snm1

/-- Residual-approximation norm identity for `newtonApproxMap2`:
`‖r(v) + ξ₂(v, v* - v) - r(v*)‖ = ‖v* - policyRiskOp χ P g avail γ π v*‖`. -/
theorem norm_residual_add_newtonApproxMap2_eq (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hχ : IsRiskTransitionMap χ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty)
    (π : RiskPolicy avail) (v : S → ℝ) :
    let vStar := optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    ‖riskBellmanResidual χ P g avail γ hAvail v +
        newtonApproxMap2 χ P g avail γ hAvail π v (vStar - v) -
        riskBellmanResidual χ P g avail γ hAvail vStar‖ =
      ‖vStar - policyRiskOp χ P g avail γ π vStar‖ := by
  intro vStar
  have hres : riskBellmanResidual χ P g avail γ hAvail v +
      newtonApproxMap2 χ P g avail γ hAvail π v (vStar - v) =
      vStar - policyRiskOp χ P g avail γ π vStar := by
    rw [riskBellmanResidual_def, newtonApproxMap2_def]
    simp only [add_sub_cancel]
    abel
  rw [hres, riskBellmanResidual_optRiskValue, sub_zero]

/-- Local Q-quadratic convergence for SNMII under a quadratic approximation bound on
`v* - policyRiskOp χ P g avail γ π v*` inside a ball contained in `U'`. -/
theorem snm2_local_quadratic_convergence {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    {P : S → A → PMF S} {g : S → A → ℝ} {avail : S → Finset A} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {hAvail : ∀ s : S, (avail s).Nonempty}
    {U' : Set (S → ℝ)} {ρ C₂ : ℝ}
    (hBall : Metric.ball (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) ρ ⊆ U') (hC₂ : 0 ≤ C₂)
    (hApprox : ∀ u ∈ U', ∀ π : RiskPolicy avail, IsRiskGreedyPolicy χ P g avail γ hAvail u π →
      ‖optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail -
        policyRiskOp χ P g avail γ π (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail)‖ ≤
        C₂ * ‖u - optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail‖ ^ 2)
    {v : ℕ → S → ℝ} (hv : IsSNMIISeq χ P g avail γ hAvail v)
    (hv0_ball : v 0 ∈ Metric.ball (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) ρ)
    (hv0_rate : (1 - γ)⁻¹ * C₂ * ‖v 0 - optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail‖ < 1) :
    let vStar := optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    let δ := (1 - γ)⁻¹ * C₂ * ‖v 0 - vStar‖
    (∀ k : ℕ, v k ∈ Metric.ball vStar ρ) ∧
    (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ δ * ‖v k - vStar‖) ∧
    (∀ k : ℕ, ‖v k - vStar‖ ≤ δ ^ k * ‖v 0 - vStar‖) ∧
    (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ (1 - γ)⁻¹ * C₂ * ‖v k - vStar‖ ^ 2) ∧
    Tendsto v atTop (𝓝 vStar) ∧
    Optimization.ConvergesQSuperlinearlyTo v vStar := by
  classical
  intro vStar δ
  have h1γ₀ : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.2 (sub_pos.2 hγ₁).le
  have hSeq_set := (isSNMIISeq_iff_exists_newtonApproxSet2 χ P g avail γ hAvail v).1 hv
  choose ξseq hξseq using hSeq_set
  refine newtonApprox_quadratic_convergence
    (r := riskBellmanResidual χ P g avail γ hAvail) (vStar := vStar)
    (riskBellmanResidual_optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail)
    (Ξ := newtonApproxSet2 χ P g avail γ hAvail)
    h1γ₀ (fun u ξ hξ d₁ d₂ ↦ by
      obtain ⟨_, -, -, -, -, hinvLip, -⟩ :=
        newtonApproxSet2_spec hχ P g avail hγ₀ hγ₁ hAvail u hξ
      exact hinvLip d₁ d₂)
    hBall hC₂ ?_ hξseq hv0_ball hv0_rate
  intro u huU ξ hξ
  obtain ⟨π, hπ, rfl⟩ := hξ
  rw [norm_residual_add_newtonApproxMap2_eq χ P g avail hχ hγ₀ hγ₁ hAvail π u]
  exact hApprox u huU π hπ

/-- Global convergence of risk-averse optimistic policy iteration: for any initial vector
`v 0 : S → ℝ` and any schedule of positive inner step counts `w k > 0`, every sequence satisfying
`IsRiskOPISeq` converges to `optRiskValue ...`. -/
theorem riskOPI_convergence {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    {P : S → A → PMF S} {g : S → A → ℝ} {avail : S → Finset A} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {hAvail : ∀ s : S, (avail s).Nonempty} {w : ℕ → ℕ} (hw : ∀ k : ℕ, 0 < w k)
    {v : ℕ → S → ℝ} (hv : IsRiskOPISeq χ P g avail γ hAvail w v) :
    Tendsto v atTop (𝓝 (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail)) := by
  by_cases hne : Nonempty S
  · let vStar := optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    have h1γ : 0 < 1 - γ := sub_pos.2 hγ₁
    let b : ℝ := ‖optRiskOp χ P g avail γ hAvail (v 0) - v 0‖ / (1 - γ)
    let W : ℕ → ℕ := fun k ↦ ∑ j ∈ Finset.range k, w j
    let vBar : ℕ → S → ℝ := fun k ↦ v k + Function.const S (γ ^ W k * b)
    have hW_ge : ∀ k : ℕ, k ≤ W k := fun k ↦ by
      induction k with
      | zero => simp [W]
      | succ k ih =>
        have hw1 : 1 ≤ w k := hw k
        simp only [W, Finset.sum_range_succ] at ih ⊢
        omega
    have hvBar0 : optRiskOp χ P g avail γ hAvail (vBar 0) ≤ vBar 0 := fun s ↦ by
      have hW0 : W 0 = 0 := by simp [W]
      have hadd := congrFun (optRiskOp_add_const χ P g avail hχ γ hAvail (v 0) b) s
      simp only [vBar, hW0, pow_zero, one_mul, Pi.add_apply, Function.const_apply] at hadd ⊢
      have hnorm : optRiskOp χ P g avail γ hAvail (v 0) s - v 0 s ≤
          ‖optRiskOp χ P g avail γ hAvail (v 0) - v 0‖ :=
        (le_abs_self _).trans (norm_le_pi_norm (optRiskOp χ P g avail γ hAvail (v 0) - v 0) s)
      have hb_eq : (1 - γ) * b = ‖optRiskOp χ P g avail γ hAvail (v 0) - v 0‖ :=
        mul_div_cancel₀ _ h1γ.ne'
      linarith
    choose π hπ hstep using hv
    have hvBar_step : ∀ k : ℕ,
        IsRiskGreedyPolicy χ P g avail γ hAvail (vBar k) (π k) ∧
          vBar (k + 1) = (policyRiskOp χ P g avail γ (π k))^[w k] (vBar k) := fun k ↦ by
      refine ⟨(isRiskGreedyPolicy_add_const χ P g avail hχ γ hAvail (v k)
        (γ ^ W k * b) (π k)).2 (hπ k), ?_⟩
      dsimp only [vBar]
      rw [iterate_policyRiskOp_add_const χ P g avail hχ γ (π k) (w k) (v k) (γ ^ W k * b),
        ← hstep k, ← mul_assoc, ← pow_add, show w k + W k = W (k + 1) by
          simp only [W, Finset.sum_range_succ]; omega]
    have hvBar_upper : ∀ k : ℕ,
        optRiskOp χ P g avail γ hAvail (vBar k) ≤ vBar k ∧
          vBar k ≤ (optRiskOp χ P g avail γ hAvail)^[k] (vBar 0) := fun k ↦ by
      induction k with
      | zero => exact ⟨hvBar0, le_rfl⟩
      | succ k ih =>
        obtain ⟨hπk, hstepk⟩ := hvBar_step k
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (hw k)
        have hgreedy : policyRiskOp χ P g avail γ (π k) (vBar k) ≤ vBar k := by
          rw [(isRiskGreedyPolicy_iff _ _ _ _ _ _ _ _).1 hπk]
          exact ih.1
        have hiter := iterate_policyRiskOp_le_of_le hχ P g avail hγ₀ (π k) hgreedy m
        have hstep_eq : (policyRiskOp χ P g avail γ (π k))^[w k] (vBar k) =
            (policyRiskOp χ P g avail γ (π k))^[m + 1] (vBar k) := by rw [hm]
        have hv_le_D : vBar (k + 1) ≤ optRiskOp χ P g avail γ hAvail (vBar k) := by
          rw [hstepk, hstep_eq, ← (isRiskGreedyPolicy_iff _ _ _ _ _ _ _ _).1 hπk]
          exact hiter.1
        have hD_le_v : optRiskOp χ P g avail γ hAvail (vBar (k + 1)) ≤ vBar (k + 1) := by
          calc optRiskOp χ P g avail γ hAvail (vBar (k + 1))
              ≤ policyRiskOp χ P g avail γ (π k) (vBar (k + 1)) :=
                optRiskOp_le_policyRiskOp χ P g avail γ hAvail (π k) (vBar (k + 1))
            _ ≤ vBar (k + 1) := by
                rw [hstepk, hstep_eq]
                exact hiter.2
        refine ⟨hD_le_v, ?_⟩
        rw [Function.iterate_succ_apply']
        exact hv_le_D.trans (optRiskOp_mono χ P g avail hχ hγ₀ hAvail ih.2)
    have hvBar_lower : ∀ k : ℕ,
        (optRiskOp χ P g avail γ hAvail)^[W k] (vBar 0) ≤ vBar k := fun k ↦ by
      induction k with
      | zero => simp [W]
      | succ k ih =>
        have hW_succ : W (k + 1) = w k + W k := by
          simp only [W, Finset.sum_range_succ]; omega
        rw [hW_succ, Function.iterate_add_apply, (hvBar_step k).2]
        have hmono_D : Monotone ((optRiskOp χ P g avail γ hAvail)^[w k]) :=
          (optRiskOp_mono χ P g avail hχ hγ₀ hAvail).iterate (w k)
        exact (hmono_D ih).trans (iterate_optRiskOp_le_iterate_policyRiskOp hχ P g avail hγ₀
          hAvail (π k) (w k) (vBar k))
    have hD_lim : Tendsto (fun m : ℕ ↦ (optRiskOp χ P g avail γ hAvail)^[m] (vBar 0))
        atTop (𝓝 vStar) :=
      (contractingWith_optRiskOp χ P g avail hχ hγ₀ hγ₁ hAvail).tendsto_iterate_fixedPoint (vBar 0)
    have hW_top : Tendsto W atTop atTop := tendsto_atTop_mono hW_ge tendsto_id
    have hDW_lim : Tendsto (fun k : ℕ ↦ (optRiskOp χ P g avail γ hAvail)^[W k] (vBar 0))
        atTop (𝓝 vStar) := hD_lim.comp hW_top
    have hvBar_lim : Tendsto vBar atTop (𝓝 vStar) := tendsto_pi_nhds.2 fun s ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        ((continuous_apply s).tendsto _ |>.comp hDW_lim)
        ((continuous_apply s).tendsto _ |>.comp hD_lim)
        (fun k ↦ hvBar_lower k s) (fun k ↦ (hvBar_upper k).2 s)
    have hshift_zero : Tendsto (fun k : ℕ ↦ Function.const S (γ ^ W k * b)) atTop (𝓝 0) := by
      have hpow_le : ∀ᶠ k in atTop, ‖Function.const S (γ ^ W k * b)‖ ≤ γ ^ k * b := by
        refine eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩
        have hkW : k ≤ W k := hW_ge k
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkW
        have hpow_dec : γ ^ W k ≤ γ ^ k := by
          rw [hd, pow_add]
          exact mul_le_of_le_one_right (pow_nonneg hγ₀ k) (pow_le_one₀ hγ₀ hγ₁.le)
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg (pow_nonneg hγ₀ k) (div_nonneg (norm_nonneg _)
          h1γ.le))).2 fun _ ↦ ?_
        rw [Function.const_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ _),
          abs_of_nonneg (div_nonneg (norm_nonneg _) h1γ.le)]
        exact mul_le_mul_of_nonneg_right hpow_dec (div_nonneg (norm_nonneg _) h1γ.le)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hpow_le
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const b)
    have hv_eq : v = fun k ↦ vBar k - Function.const S (γ ^ W k * b) := funext fun k ↦ by
      dsimp only [vBar]; abel
    rw [hv_eq]
    simpa using hvBar_lim.sub hshift_zero
  · rw [not_nonempty_iff] at hne
    have hconst : v = fun _ ↦ optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail := by
      ext k s; exact False.elim (hne.false s)
    rw [hconst]
    exact tendsto_const_nhds

end SNMIIAndOPI

private lemma convexOn_riskTransitionMap {S : Type*} {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (q : PMF S) :
    ConvexOn ℝ Set.univ (fun v : S → ℝ ↦ χ v q) := by
  refine ⟨convex_univ, fun u _ w _ a b ha hb _ ↦ ?_⟩
  calc χ (a • u + b • w) q
      ≤ χ (a • u) q + χ (b • w) q := hχ.map_add_le q (a • u) (b • w)
    _ = a * χ u q + b * χ w q := by
        rw [hχ.map_smul_of_nonneg q ha u, hχ.map_smul_of_nonneg q hb w]

/-! ### Section 6: Semismooth Newton Method III (SNMIII) and Theorem 8 -/

section SNMIII

variable {S A : Type*} [Fintype S]

/-- A sequence `v : ℕ → S → ℝ` satisfies the SNMIII recursion if at every step `k` there are a
worst-case kernel `K` at `v k` and a greedy policy `π` at `v k` with
`v (k + 1) = auxPolicyRiskOp K g avail γ π (v (k + 1))`. -/
def IsSNMIIISeq (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : ℕ → S → ℝ) : Prop :=
  ∀ k : ℕ, ∃ (K : S → A → PMF S) (π : RiskPolicy avail),
    IsWorstCaseKernel χ P avail (v k) K ∧ IsRiskGreedyPolicy χ P g avail γ hAvail (v k) π ∧
    v (k + 1) = auxPolicyRiskOp K g avail γ π (v (k + 1))

theorem isSNMIIISeq_def (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S) (g : S → A → ℝ)
    (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty) (v : ℕ → S → ℝ) :
    IsSNMIIISeq χ P g avail γ hAvail v =
      ∀ k : ℕ, ∃ (K : S → A → PMF S) (π : RiskPolicy avail),
        IsWorstCaseKernel χ P avail (v k) K ∧ IsRiskGreedyPolicy χ P g avail γ hAvail (v k) π ∧
        v (k + 1) = auxPolicyRiskOp K g avail γ π (v (k + 1)) := rfl

@[simp, grind =]
theorem isSNMIIISeq_iff {χ : (S → ℝ) → PMF S → ℝ} {P : S → A → PMF S} {g : S → A → ℝ}
    {avail : S → Finset A} {γ : ℝ} {hAvail : ∀ s : S, (avail s).Nonempty} {v : ℕ → S → ℝ} :
    IsSNMIIISeq χ P g avail γ hAvail v ↔
      ∀ k : ℕ, ∃ (K : S → A → PMF S) (π : RiskPolicy avail),
        IsWorstCaseKernel χ P avail (v k) K ∧ IsRiskGreedyPolicy χ P g avail γ hAvail (v k) π ∧
        v (k + 1) = auxPolicyRiskOp K g avail γ π (v (k + 1)) := Iff.rfl

/-- Equivalence between the SNMIII fixed-point update and the `newtonApproxSet3` Newton
equation `r(v_k) + ξ(v_{k+1} - v_k) = 0`. -/
theorem isSNMIIISeq_iff_exists_newtonApproxSet3 (χ : (S → ℝ) → PMF S → ℝ) (P : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ) (hAvail : ∀ s : S, (avail s).Nonempty)
    (v : ℕ → S → ℝ) :
    IsSNMIIISeq χ P g avail γ hAvail v ↔
      ∀ k : ℕ, ∃ ξ ∈ newtonApproxSet3 χ P g avail γ hAvail (v k),
        riskBellmanResidual χ P g avail γ hAvail (v k) + ξ (v (k + 1) - v k) = 0 := by
  refine forall_congr' fun k ↦ ?_
  constructor
  · rintro ⟨K, π, hK, hπ, hfix⟩
    refine ⟨newtonApproxMap3 χ P K g avail γ hAvail π (v k), ⟨K, π, hK, hπ, rfl⟩, ?_⟩
    have hsum : riskBellmanResidual χ P g avail γ hAvail (v k) +
        newtonApproxMap3 χ P K g avail γ hAvail π (v k) (v (k + 1) - v k) =
        v (k + 1) - auxPolicyRiskOp K g avail γ π (v (k + 1)) := by
      rw [riskBellmanResidual_def, newtonApproxMap3_def, add_sub_cancel]
      abel
    rw [hsum, ← hfix, sub_self]
  · rintro ⟨ξ, ⟨K, π, hK, hπ, rfl⟩, hres⟩
    refine ⟨K, π, hK, hπ, ?_⟩
    have hsum : riskBellmanResidual χ P g avail γ hAvail (v k) +
        newtonApproxMap3 χ P K g avail γ hAvail π (v k) (v (k + 1) - v k) =
        v (k + 1) - auxPolicyRiskOp K g avail γ π (v (k + 1)) := by
      rw [riskBellmanResidual_def, newtonApproxMap3_def, add_sub_cancel]
      abel
    rw [hsum, sub_eq_zero] at hres
    exact hres

/-- Linear-system characterization of SNMIII:
`v (k + 1) = auxPolicyRiskOp K g avail γ π (v (k + 1))` iff
`(1 - γ • worstCaseKernelMatrix K π) *ᵥ v (k + 1) = fun s ↦ g s (π.act s)`. -/
theorem isSNMIIISeq_iff_linearSystem [DecidableEq S] (χ : (S → ℝ) → PMF S → ℝ)
    (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A) (γ : ℝ)
    (hAvail : ∀ s : S, (avail s).Nonempty) (v : ℕ → S → ℝ) :
    IsSNMIIISeq χ P g avail γ hAvail v ↔
      ∀ k : ℕ, ∃ (K : S → A → PMF S) (π : RiskPolicy avail),
        IsWorstCaseKernel χ P avail (v k) K ∧ IsRiskGreedyPolicy χ P g avail γ hAvail (v k) π ∧
        ((1 : Matrix S S ℝ) - γ • worstCaseKernelMatrix K π) *ᵥ v (k + 1) =
          fun s ↦ g s (π.act s) := by
  refine forall_congr' fun k ↦ exists₂_congr fun K π ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [auxPolicyRiskOp_eq_add_smul_mulVec]
  constructor
  · intro h
    ext s
    have hs := congrFun h s
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
    linarith
  · intro h
    ext s
    have hs := congrFun h s
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
    linarith

/-- Existence of an SNMIII sequence starting from any `v₀ : S → ℝ`. -/
theorem exists_isSNMIIISeq {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) (v₀ : S → ℝ) :
    ∃ v : ℕ → S → ℝ, v 0 = v₀ ∧ IsSNMIIISeq χ P g avail γ hAvail v := by
  classical
  let step : (S → ℝ) → (S → ℝ) := fun u ↦
    let K := (exists_isWorstCaseKernel hχ P avail u).choose
    let π := riskGreedyPolicy χ P g avail γ hAvail u
    auxPolicyRiskValue K g avail hγ₀ hγ₁ π
  let v : ℕ → S → ℝ := Nat.rec v₀ (fun _ u ↦ step u)
  refine ⟨v, rfl, fun k ↦ ?_⟩
  let hK := exists_isWorstCaseKernel hχ P avail (v k)
  let π := riskGreedyPolicy χ P g avail γ hAvail (v k)
  refine ⟨hK.choose, π, hK.choose_spec,
    isRiskGreedyPolicy_riskGreedyPolicy χ P g avail γ hAvail _, ?_⟩
  change auxPolicyRiskValue hK.choose g avail hγ₀ hγ₁ π =
    auxPolicyRiskOp hK.choose g avail γ π (auxPolicyRiskValue hK.choose g avail hγ₀ hγ₁ π)
  exact (auxPolicyRiskOp_auxPolicyRiskValue hK.choose g avail hγ₀ hγ₁ π).symm

/-- Residual-approximation norm identity for `newtonApproxMap3`:
`‖r(v) + ξ₃(v, v* - v) - r(v*)‖ = ‖v* - auxPolicyRiskOp K g avail γ π v*‖`. -/
theorem norm_residual_add_newtonApproxMap3_eq (χ : (S → ℝ) → PMF S → ℝ) (P K : S → A → PMF S)
    (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hχ : IsRiskTransitionMap χ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty)
    (π : RiskPolicy avail) (v : S → ℝ) :
    let vStar := optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    ‖riskBellmanResidual χ P g avail γ hAvail v +
        newtonApproxMap3 χ P K g avail γ hAvail π v (vStar - v) -
        riskBellmanResidual χ P g avail γ hAvail vStar‖ =
      ‖vStar - auxPolicyRiskOp K g avail γ π vStar‖ := by
  intro vStar
  have hres : riskBellmanResidual χ P g avail γ hAvail v +
      newtonApproxMap3 χ P K g avail γ hAvail π v (vStar - v) =
      vStar - auxPolicyRiskOp K g avail γ π vStar := by
    rw [riskBellmanResidual_def, newtonApproxMap3_def]
    simp only [add_sub_cancel]
    abel
  rw [hres, riskBellmanResidual_optRiskValue, sub_zero]

/-- Local Q-quadratic convergence for SNMIII under a quadratic approximation bound on
`v* - auxPolicyRiskOp K g avail γ π v*` inside a ball contained in `U'`. -/
theorem snm3_local_quadratic_convergence {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    {P : S → A → PMF S} {g : S → A → ℝ} {avail : S → Finset A} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {hAvail : ∀ s : S, (avail s).Nonempty}
    {U' : Set (S → ℝ)} {ρ C₃ : ℝ}
    (hBall : Metric.ball (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) ρ ⊆ U') (hC₃ : 0 ≤ C₃)
    (hApprox : ∀ u ∈ U', ∀ (K : S → A → PMF S) (π : RiskPolicy avail),
      IsWorstCaseKernel χ P avail u K → IsRiskGreedyPolicy χ P g avail γ hAvail u π →
      ‖optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail -
        auxPolicyRiskOp K g avail γ π (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail)‖ ≤
        C₃ * ‖u - optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail‖ ^ 2)
    {v : ℕ → S → ℝ} (hv : IsSNMIIISeq χ P g avail γ hAvail v)
    (hv0_ball : v 0 ∈ Metric.ball (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) ρ)
    (hv0_rate : (1 - γ)⁻¹ * C₃ * ‖v 0 - optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail‖ < 1) :
    let vStar := optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    let δ := (1 - γ)⁻¹ * C₃ * ‖v 0 - vStar‖
    (∀ k : ℕ, v k ∈ Metric.ball vStar ρ) ∧
    (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ δ * ‖v k - vStar‖) ∧
    (∀ k : ℕ, ‖v k - vStar‖ ≤ δ ^ k * ‖v 0 - vStar‖) ∧
    (∀ k : ℕ, ‖v (k + 1) - vStar‖ ≤ (1 - γ)⁻¹ * C₃ * ‖v k - vStar‖ ^ 2) ∧
    Tendsto v atTop (𝓝 vStar) ∧
    Optimization.ConvergesQSuperlinearlyTo v vStar := by
  classical
  intro vStar δ
  have h1γ₀ : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.2 (sub_pos.2 hγ₁).le
  have hSeq_set := (isSNMIIISeq_iff_exists_newtonApproxSet3 χ P g avail γ hAvail v).1 hv
  choose ξseq hξseq using hSeq_set
  refine newtonApprox_quadratic_convergence
    (r := riskBellmanResidual χ P g avail γ hAvail) (vStar := vStar)
    (riskBellmanResidual_optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail)
    (Ξ := newtonApproxSet3 χ P g avail γ hAvail)
    h1γ₀ (fun u ξ hξ d₁ d₂ ↦ by
      obtain ⟨_, _, -, -, -, -, -, hinvLip, -⟩ :=
        newtonApproxSet3_spec P g avail hγ₀ hγ₁ hAvail u hξ
      exact hinvLip d₁ d₂)
    hBall hC₃ ?_ hξseq hv0_ball hv0_rate
  intro u huU ξ hξ
  obtain ⟨K, π, hK, hπ, rfl⟩ := hξ
  rw [norm_residual_add_newtonApproxMap3_eq χ P K g avail hχ hγ₀ hγ₁ hAvail π u]
  exact hApprox u huU K π hK hπ

private noncomputable def expectedRiskCLM (q : PMF S) : (S → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ expectedRisk v q
      map_add' := fun u v ↦ by
        simp only [expectedRisk_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [expectedRisk_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring }
    1
    fun v ↦ by
      rw [one_mul, Real.norm_eq_abs]
      calc |expectedRisk v q|
          = |∑ s : S, v s * (q s).toReal| := by rw [expectedRisk_def]
        _ ≤ ∑ s : S, |v s * (q s).toReal| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : S, ‖v‖ * (q s).toReal := Finset.sum_le_sum fun s _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v s) ENNReal.toReal_nonneg
        _ = ‖v‖ * ∑ s : S, (q s).toReal := (Finset.mul_sum _ _ _).symm
        _ = ‖v‖ := by rw [PMF.sum_toReal_eq_one, mul_one]

@[simp]
private lemma expectedRiskCLM_apply (q : PMF S) (v : S → ℝ) :
    expectedRiskCLM q v = expectedRisk v q := rfl

/-- Counterexample on a `Fin 2 × Fin 2` MDP with smooth (`IsPiecewiseC1At`) risk-neutral
expectation transitions showing that greedy-policy ties break sequence uniqueness under
`IsSNMIIISeq`: starting from `v₀ = 0`, two distinct greedy choices at step `0` produce two
distinct trajectories with `vA 1 0 = 0 ≠ 1 = vB 1 0`. -/
theorem exists_literal_theorem8_nonunique_fin_two :
    let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun s a ↦
      if s = 0 then (if a = 0 then PMF.pure 0 else PMF.pure 1) else PMF.pure 1
    let g : Fin 2 → Fin 2 → ℝ := fun s _ ↦ if s = 0 then 0 else 1
    let avail : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let hAvail : ∀ s : Fin 2, (avail s).Nonempty := fun _ ↦ ⟨0, Finset.mem_univ 0⟩
    let γ : ℝ := 1 / 2
    (∀ (u : Fin 2 → ℝ) (s a : Fin 2),
      Optimization.IsPiecewiseC1At (fun v : Fin 2 → ℝ ↦ expectedRisk v (P s a)) u) ∧
    ∃ vA vB : ℕ → Fin 2 → ℝ,
      vA 0 = 0 ∧ vB 0 = 0 ∧ vA ≠ vB ∧
      IsSNMIIISeq expectedRisk P g avail γ hAvail vA ∧
      IsSNMIIISeq expectedRisk P g avail γ hAvail vB := by
  classical
  intro P g avail hAvail γ
  refine ⟨fun u s a ↦
    Optimization.isPiecewiseC1At_of_contDiffAt (expectedRiskCLM (P s a)).contDiff.contDiffAt, ?_⟩
  let vA : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then 0 else ![0, 2]
  let vB : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then ![1, 2] else ![0, 2]
  let πA : RiskPolicy avail := fun _ ↦ ⟨0, Finset.mem_univ 0⟩
  let πB : RiskPolicy avail := fun s ↦
    if s = 0 then ⟨1, Finset.mem_univ 1⟩ else ⟨0, Finset.mem_univ 0⟩
  have hπA_act : ∀ s : Fin 2, πA.act s = 0 := fun _ ↦ rfl
  have hπB_act : πB.act 0 = 1 ∧ πB.act 1 = 0 := ⟨rfl, rfl⟩
  have hK_all : ∀ u : Fin 2 → ℝ, IsWorstCaseKernel expectedRisk P avail u P :=
    fun u s a _ ↦ by
      refine ⟨⟨⟨fun _ ↦ ENNReal.toReal_nonneg, PMF.sum_toReal_eq_one _⟩, fun w ↦ ?_⟩, ?_⟩
      · simp only [expectedRisk_def, dotProduct, le_rfl]
      · simp only [expectedRisk_def, dotProduct]
  have hπA_zero : IsRiskGreedyPolicy expectedRisk P g avail γ hAvail 0 πA := by
    rw [isRiskGreedyPolicy_iff_forall]
    intro s a _
    fin_cases s <;> fin_cases a <;>
      simp [riskActionVal_def, expectedRisk_def, hπA_act, P, g, γ]
  have hπB_zero : IsRiskGreedyPolicy expectedRisk P g avail γ hAvail 0 πB := by
    rw [isRiskGreedyPolicy_iff_forall]
    intro s a _
    fin_cases s <;> fin_cases a <;>
      simp [riskActionVal_def, expectedRisk_def, hπB_act, P, g, γ]
  have hπA_v1 : IsRiskGreedyPolicy expectedRisk P g avail γ hAvail ![0, 2] πA := by
    rw [isRiskGreedyPolicy_iff_forall]
    intro s a _
    fin_cases s <;> fin_cases a <;>
      simp [riskActionVal_def, expectedRisk_def, hπA_act, P, g, γ, PMF.pure_apply]
  have hπA_vB1 : IsRiskGreedyPolicy expectedRisk P g avail γ hAvail ![1, 2] πA := by
    rw [isRiskGreedyPolicy_iff_forall]
    intro s a _
    fin_cases s <;> fin_cases a <;>
      simp [riskActionVal_def, expectedRisk_def, hπA_act, P, g, γ, PMF.pure_apply]
    norm_num
  have hfix_A : auxPolicyRiskOp P g avail γ πA ![0, 2] = ![0, 2] := by
    ext s
    fin_cases s <;>
      simp [auxPolicyRiskOp_apply, expectedRisk_def, hπA_act, P, g, γ, PMF.pure_apply]
    norm_num
  have hfix_B : auxPolicyRiskOp P g avail γ πB ![1, 2] = ![1, 2] := by
    ext s
    fin_cases s <;>
      simp [auxPolicyRiskOp_apply, expectedRisk_def, hπB_act, P, g, γ, PMF.pure_apply]
    norm_num
  have hvA_ne : vA ≠ vB := fun h ↦ by
    have h0 := congrFun (congrFun h 1) 0
    simp [vA, vB] at h0
  refine ⟨vA, vB, rfl, rfl, hvA_ne, fun k ↦ ?_, fun k ↦ ?_⟩
  · cases k with
    | zero =>
      refine ⟨P, πA, hK_all (vA 0), ?_, ?_⟩
      · simpa [vA] using hπA_zero
      · simpa [vA] using hfix_A.symm
    | succ m =>
      refine ⟨P, πA, hK_all (vA (m + 1)), ?_, ?_⟩
      · simpa [vA] using hπA_v1
      · simpa [vA] using hfix_A.symm
  · cases k with
    | zero =>
      refine ⟨P, πB, hK_all (vB 0), ?_, ?_⟩
      · simpa [vB] using hπB_zero
      · simpa [vB] using hfix_B.symm
    | succ m =>
      cases m with
      | zero =>
        refine ⟨P, πA, hK_all (vB 1), ?_, ?_⟩
        · simpa [vB] using hπA_vB1
        · simpa [vB] using hfix_A.symm
      | succ n =>
        refine ⟨P, πA, hK_all (vB (n + 2)), ?_, ?_⟩
        · simpa [vB] using hπA_v1
        · simpa [vB] using hfix_A.symm

private lemma expectedRiskCLM_mem_clarkeJacobian {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) {P K : S → A → PMF S} {avail : S → Finset A} {y : S → ℝ}
    (hK : IsWorstCaseKernel χ P avail y K) (s : S) {a : A} (ha : a ∈ avail s) :
    expectedRiskCLM (K s a) ∈
      VariationalAnalysis.clarkeJacobian (fun v : S → ℝ ↦ χ v (P s a)) y := by
  let f : (S → ℝ) → ℝ := fun v ↦ χ v (P s a)
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_riskTransitionMap hχ (P s a)
  have hf_cont : Continuous f := hχ.continuous (P s a)
  have hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f y :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hf_conv
      hf_cont.continuousAt
  rw [VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hf_lip,
    VariationalAnalysis.clarkeSubdiff_eq_subdifferential_of_convexOn hf_conv hf_cont.continuousAt,
    TauCeti.mem_subdifferential_coe_iff]
  intro z
  rw [VariationalAnalysis.evalPairing_apply, expectedRiskCLM_apply]
  have hy_eq : f y = expectedRisk y (K s a) := by
    simpa [f, expectedRisk_def, dotProduct, mul_comm] using ((hK s a ha).2).symm
  have hz_le : expectedRisk z (K s a) ≤ f z := by
    simpa [f, expectedRisk_def, dotProduct, mul_comm] using (hK s a ha).1.2 z
  have hadd : expectedRisk y (K s a) + expectedRisk (z - y) (K s a) = expectedRisk z (K s a) := by
    simp only [expectedRisk_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hy_eq, hadd]
  exact hz_le

private lemma exists_ball_isRiskGreedyPolicy_at_opt {χ : (S → ℝ) → PMF S → ℝ}
    (hχ : IsRiskTransitionMap χ) (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty) :
    let vStar := optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    ∃ ρ > 0, ∀ v ∈ Metric.ball vStar ρ, ∀ π : RiskPolicy avail,
      IsRiskGreedyPolicy χ P g avail γ hAvail v π →
      IsRiskGreedyPolicy χ P g avail γ hAvail vStar π := by
  classical
  intro vStar
  let subopt : Finset (S × A) :=
    Finset.univ.biUnion fun s : S ↦
      ((avail s).filter fun a ↦ vStar s < riskActionVal χ P g γ vStar s a).image (fun a ↦ (s, a))
  by_cases hne : subopt.Nonempty
  · let gap : ℝ := subopt.inf' hne fun p ↦ riskActionVal χ P g γ vStar p.1 p.2 - vStar p.1
    have hgap : 0 < gap := (Finset.lt_inf'_iff hne).2 fun p hp ↦ by
      simp only [subopt, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
        true_and] at hp
      rcases hp with ⟨s, a, ⟨_, hlt⟩, rfl⟩
      exact sub_pos.2 hlt
    refine ⟨gap / 3, by positivity, fun v hv π hπ ↦ ?_⟩
    rw [isRiskGreedyPolicy_iff_forall]
    intro s a ha
    have hv_norm : ‖v - vStar‖ < gap / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hvStar_eq : optRiskOp χ P g avail γ hAvail vStar s = vStar s :=
      congrFun (optRiskOp_optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) s
    obtain ⟨a₀, ha₀_mem, ha₀_val⟩ := Finset.exists_mem_eq_inf' (hAvail s)
      (fun b ↦ riskActionVal χ P g γ vStar s b)
    have ha₀_eq : riskActionVal χ P g γ vStar s a₀ = vStar s := by
      simpa only [optRiskOp_apply] using ha₀_val.symm.trans hvStar_eq
    have hnot_lt : ¬ vStar s < riskActionVal χ P g γ vStar s (π.act s) := fun hlt ↦ by
      have hp_mem : (s, π.act s) ∈ subopt := by
        simp only [subopt, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
          true_and]
        exact ⟨s, π.act s, ⟨π.mem s, hlt⟩, rfl⟩
      have hgap_le : gap ≤ riskActionVal χ P g γ vStar s (π.act s) - vStar s :=
        Finset.inf'_le (fun p : S × A ↦ riskActionVal χ P g γ vStar p.1 p.2 - vStar p.1) hp_mem
      have hdiff_a₀ : |riskActionVal χ P g γ v s a₀ - riskActionVal χ P g γ vStar s a₀| ≤
          γ * ‖v - vStar‖ := abs_riskActionVal_sub_le χ P g hχ hγ₀ v vStar s a₀
      have hdiff_π : |riskActionVal χ P g γ v s (π.act s) -
          riskActionVal χ P g γ vStar s (π.act s)| ≤ γ * ‖v - vStar‖ :=
        abs_riskActionVal_sub_le χ P g hχ hγ₀ v vStar s (π.act s)
      have hle_π : riskActionVal χ P g γ v s (π.act s) ≤ riskActionVal χ P g γ v s a₀ :=
        (isRiskGreedyPolicy_iff_forall _ _ _ _ _ _ _ _).1 hπ s a₀ ha₀_mem
      have hγnorm : γ * ‖v - vStar‖ < gap / 3 := by
        calc γ * ‖v - vStar‖ ≤ 1 * ‖v - vStar‖ :=
              mul_le_mul_of_nonneg_right hγ₁.le (norm_nonneg _)
          _ = ‖v - vStar‖ := one_mul _
          _ < gap / 3 := hv_norm
      linarith [(abs_le.1 hdiff_a₀).2, (abs_le.1 hdiff_π).1]
    have hact_le : riskActionVal χ P g γ vStar s (π.act s) ≤ vStar s := not_lt.1 hnot_lt
    have hv_le_a : vStar s ≤ riskActionVal χ P g γ vStar s a := by
      rw [← hvStar_eq]
      exact optRiskOp_le_riskActionVal χ P g avail γ hAvail vStar s ha
    exact hact_le.trans hv_le_a
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun _ _ π _ ↦ ?_⟩
    rw [isRiskGreedyPolicy_iff_forall]
    intro s a ha
    have hno : (s, π.act s) ∉ subopt := by rw [hne]; exact Finset.notMem_empty _
    simp only [subopt, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
      true_and, not_exists, not_and, Prod.mk.injEq] at hno
    have hact_le : riskActionVal χ P g γ vStar s (π.act s) ≤ vStar s := by
      by_contra hlt
      push Not at hlt
      exact hno s (π.act s) ⟨π.mem s, hlt⟩ rfl rfl
    have hvStar_eq : optRiskOp χ P g avail γ hAvail vStar s = vStar s :=
      congrFun (optRiskOp_optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) s
    exact hact_le.trans (hvStar_eq ▸ optRiskOp_le_riskActionVal χ P g avail γ hAvail vStar s ha)

private lemma exists_ball_clarke_remainder_all {χ : (S → ℝ) → PMF S → ℝ}
    {P : S → A → PMF S} {avail : S → Finset A} {vStar : S → ℝ}
    (hPC1 : ∀ s : S, ∀ a ∈ avail s,
      Optimization.IsPiecewiseC1At (fun v : S → ℝ ↦ χ v (P s a)) vStar)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ y ∈ Metric.ball vStar ρ, ∀ s : S, ∀ a ∈ avail s,
      ∀ L ∈ VariationalAnalysis.clarkeJacobian (fun v : S → ℝ ↦ χ v (P s a)) y,
        |χ y (P s a) - χ vStar (P s a) - L (y - vStar)| ≤ δ * ‖y - vStar‖ := by
  classical
  have hall : ∀ᶠ y in 𝓝 vStar, ∀ s : S, ∀ a ∈ avail s,
      ∀ L ∈ VariationalAnalysis.clarkeJacobian (fun v : S → ℝ ↦ χ v (P s a)) y,
        |χ y (P s a) - χ vStar (P s a) - L (y - vStar)| ≤ δ * ‖y - vStar‖ := by
    refine Filter.eventually_all.2 fun s ↦ ?_
    have hs : ∀ a : avail s, ∀ᶠ y in 𝓝 vStar,
        ∀ L ∈ VariationalAnalysis.clarkeJacobian (fun v : S → ℝ ↦ χ v (P s a.1)) y,
          |χ y (P s a.1) - χ vStar (P s a.1) - L (y - vStar)| ≤ δ * ‖y - vStar‖ := fun a ↦ by
      simpa only [Real.norm_eq_abs] using
        (hPC1 s a.1 a.2).eventually_norm_sub_le_of_clarkeJacobian hδ
    exact (Filter.eventually_all.2 hs).mono fun y hy a ha ↦ hy ⟨a, ha⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hall
  exact ⟨ρ, hρ, fun y hy s a ha L hL ↦ hball hy s a ha L hL⟩

private lemma snm3_step_bound_of_ball {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    {P K : S → A → PMF S} {g : S → A → ℝ} {avail : S → Finset A} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {hAvail : ∀ s : S, (avail s).Nonempty} {u u' : S → ℝ}
    {π : RiskPolicy avail} (hK : IsWorstCaseKernel χ P avail u K)
    (hπ_opt : IsRiskGreedyPolicy χ P g avail γ hAvail
      (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) π)
    (hfix : u' = auxPolicyRiskOp K g avail γ π u')
    {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hrem : ∀ s : S, ∀ a ∈ avail s,
      ∀ L ∈ VariationalAnalysis.clarkeJacobian (fun v : S → ℝ ↦ χ v (P s a)) u,
        |χ u (P s a) - χ (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) (P s a) -
          L (u - optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail)| ≤
          δ * ‖u - optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail‖) :
    let vStar := optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    ‖u' - vStar‖ ≤ (1 - γ)⁻¹ * (γ * δ) * ‖u - vStar‖ := by
  classical
  intro vStar
  by_cases hne : Nonempty S
  · set M := worstCaseKernelMatrix K π
    have hM : M ∈ Matrix.rowStochastic ℝ S := worstCaseKernelMatrix_mem_rowStochastic K π
    have hdet : IsUnit ((1 : Matrix S S ℝ) - γ • M).det :=
      ((Matrix.isUnit_iff_isUnit_det _).1
        (Matrix.isUnit_one_sub_smul_of_mem_rowStochastic hM (abs_lt.2 ⟨by linarith, hγ₁⟩)))
    have hv_fix : auxPolicyRiskValue K g avail hγ₀ hγ₁ π = u' :=
      (auxPolicyRiskValue_unique K g avail hγ₀ hγ₁ π hfix.symm).symm
    have hres_u' : ((1 : Matrix S S ℝ) - γ • M) *ᵥ u' = fun s ↦ g s (π.act s) := by
      rw [← hv_fix, auxPolicyRiskValue_eq_inv_one_sub_smul_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hπ_eq : ∀ s : S, vStar s = g s (π.act s) + γ * χ vStar (P s (π.act s)) := fun s ↦ by
      have h1 : policyRiskOp χ P g avail γ π vStar s = optRiskOp χ P g avail γ hAvail vStar s :=
        congrFun ((isRiskGreedyPolicy_iff _ _ _ _ _ _ _ _).1 hπ_opt) s
      have h2 : optRiskOp χ P g avail γ hAvail vStar s = vStar s :=
        congrFun (optRiskOp_optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail) s
      simpa [policyRiskOp_apply] using (h1.trans h2).symm
    let res : S → ℝ := ((1 : Matrix S S ℝ) - γ • M) *ᵥ (u' - vStar)
    have hres_bound : ‖res‖ ≤ (γ * δ) * ‖u - vStar‖ := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hγ₀ hδ₀) (norm_nonneg _))).2
        fun s ↦ ?_
      have hmul_vStar : (((1 : Matrix S S ℝ) - γ • M) *ᵥ vStar) s =
          vStar s - γ * expectedRisk vStar (K s (π.act s)) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        dsimp only [M]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          worstCaseKernelMatrix_apply, expectedRisk_def]
        rw [show (∑ x : S, (K s (π.act s) x).toReal * vStar x) =
            ∑ t : S, vStar t * (K s (π.act s) t).toReal from
          Finset.sum_congr rfl fun t _ ↦ mul_comm _ _]
      have hres_s : res s = γ * (expectedRisk vStar (K s (π.act s)) -
          χ vStar (P s (π.act s))) := by
        change (((1 : Matrix S S ℝ) - γ • M) *ᵥ (u' - vStar)) s = _
        rw [Matrix.mulVec_sub, Pi.sub_apply, hres_u', hmul_vStar, hπ_eq s]
        ring
      have hu_eq : expectedRisk u (K s (π.act s)) = χ u (P s (π.act s)) := by
        simpa [expectedRisk_def, dotProduct, mul_comm] using (hK s (π.act s) (π.mem s)).2
      have hrem_s := hrem s (π.act s) (π.mem s) (expectedRiskCLM (K s (π.act s)))
        (expectedRiskCLM_mem_clarkeJacobian hχ hK s (π.mem s))
      have hclm_eq : expectedRiskCLM (K s (π.act s)) (u - vStar) =
          χ u (P s (π.act s)) - expectedRisk vStar (K s (π.act s)) := by
        rw [expectedRiskCLM_apply, ← hu_eq]
        simp only [expectedRisk_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have hdiff_eq : χ u (P s (π.act s)) - χ vStar (P s (π.act s)) -
          expectedRiskCLM (K s (π.act s)) (u - vStar) =
          expectedRisk vStar (K s (π.act s)) - χ vStar (P s (π.act s)) := by
        rw [hclm_eq]
        ring
      rw [hres_s, Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀, ← hdiff_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hrem_s hγ₀
    have hsol : u' - vStar = ((1 : Matrix S S ℝ) - γ • M)⁻¹ *ᵥ res := by
      dsimp only [res]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    rw [hsol]
    calc ‖((1 : Matrix S S ℝ) - γ • M)⁻¹ *ᵥ res‖
        ≤ (1 - γ)⁻¹ * ‖res‖ := norm_inv_one_sub_smul_mulVec_le hM hγ₀ hγ₁ res
      _ ≤ (1 - γ)⁻¹ * ((γ * δ) * ‖u - vStar‖) :=
          mul_le_mul_of_nonneg_left hres_bound (inv_nonneg.2 (sub_pos.2 hγ₁).le)
      _ = (1 - γ)⁻¹ * (γ * δ) * ‖u - vStar‖ := by ring
  · rw [not_nonempty_iff] at hne
    have hz : u' - vStar = 0 := by ext s; exact False.elim (hne.false s)
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 (sub_pos.2 hγ₁).le) (mul_nonneg hγ₀ hδ₀))
      (norm_nonneg _)

/-- Local Q-superlinear convergence of SNMIII: if every transition risk map `v ↦ χ v (P s a)`
(`a ∈ avail s`) is locally `PC¹` at `v*`, then there exists an open ball `Metric.ball v* ρ`
(`ρ > 0`) such that every trajectory satisfying `IsSNMIIISeq` with `v 0 ∈ Metric.ball v* ρ` stays
in `Metric.ball v* ρ`, converges to `v*`, and converges Q-superlinearly to `v*`. -/
theorem snm3_local_q_superlinear {χ : (S → ℝ) → PMF S → ℝ} (hχ : IsRiskTransitionMap χ)
    (P : S → A → PMF S) (g : S → A → ℝ) (avail : S → Finset A) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hAvail : ∀ s : S, (avail s).Nonempty)
    (hPC1 : ∀ s : S, ∀ a ∈ avail s,
      Optimization.IsPiecewiseC1At (fun v : S → ℝ ↦ χ v (P s a))
        (optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail)) :
    let vStar := optRiskValue χ P g avail hχ hγ₀ hγ₁ hAvail
    ∃ ρ > 0, ∀ v : ℕ → S → ℝ, IsSNMIIISeq χ P g avail γ hAvail v →
      v 0 ∈ Metric.ball vStar ρ →
      (∀ k : ℕ, v k ∈ Metric.ball vStar ρ) ∧
      Tendsto v atTop (𝓝 vStar) ∧
      Optimization.ConvergesQSuperlinearlyTo v vStar := by
  intro vStar
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ₁
  obtain ⟨ρg, hρg, hgreedy⟩ := exists_ball_isRiskGreedyPolicy_at_opt hχ P g avail hγ₀ hγ₁ hAvail
  obtain ⟨ρc, hρc, hclarke⟩ := exists_ball_clarke_remainder_all hPC1 (half_pos h1γ)
  let ρ : ℝ := Min.min ρg ρc
  have hρ : 0 < ρ := lt_min hρg hρc
  refine ⟨ρ, hρ, fun v hv hv0 ↦ ?_⟩
  have hinv_half : (1 - γ)⁻¹ * (γ * ((1 - γ) / 2)) ≤ 1 / 2 := by
    have hmul : (1 - γ)⁻¹ * (γ * ((1 - γ) / 2)) = γ / 2 := by
      field_simp [h1γ.ne']
    rw [hmul]
    linarith
  have hstay : ∀ k : ℕ,
      v k ∈ Metric.ball vStar ρ ∧ ‖v (k + 1) - vStar‖ ≤ (1 / 2) * ‖v k - vStar‖ := by
    intro k
    induction k with
    | zero =>
      refine ⟨hv0, ?_⟩
      obtain ⟨K, π, hK, hπ, hfix⟩ := hv 0
      have hv0_g : v 0 ∈ Metric.ball vStar ρg := Metric.ball_subset_ball (min_le_left _ _) hv0
      have hv0_c : v 0 ∈ Metric.ball vStar ρc := Metric.ball_subset_ball (min_le_right _ _) hv0
      have hstep := snm3_step_bound_of_ball hχ hγ₀ hγ₁ hK (hgreedy (v 0) hv0_g π hπ) hfix
        (half_pos h1γ).le (hclarke (v 0) hv0_c)
      exact hstep.trans (mul_le_mul_of_nonneg_right hinv_half (norm_nonneg _))
    | succ k ih =>
      have hk1_ball : v (k + 1) ∈ Metric.ball vStar ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hk_dist : ‖v k - vStar‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using ih.1
        calc ‖v (k + 1) - vStar‖ ≤ (1 / 2) * ‖v k - vStar‖ := ih.2
          _ ≤ 1 * ‖v k - vStar‖ := mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
          _ = ‖v k - vStar‖ := one_mul _
          _ < ρ := hk_dist
      refine ⟨hk1_ball, ?_⟩
      obtain ⟨K, π, hK, hπ, hfix⟩ := hv (k + 1)
      have hk1_g : v (k + 1) ∈ Metric.ball vStar ρg :=
        Metric.ball_subset_ball (min_le_left _ _) hk1_ball
      have hk1_c : v (k + 1) ∈ Metric.ball vStar ρc :=
        Metric.ball_subset_ball (min_le_right _ _) hk1_ball
      have hstep := snm3_step_bound_of_ball hχ hγ₀ hγ₁ hK (hgreedy (v (k + 1)) hk1_g π hπ) hfix
        (half_pos h1γ).le (hclarke (v (k + 1)) hk1_c)
      exact hstep.trans (mul_le_mul_of_nonneg_right hinv_half (norm_nonneg _))
  have hball_all : ∀ k : ℕ, v k ∈ Metric.ball vStar ρ := fun k ↦ (hstay k).1
  have hpow : ∀ k : ℕ, ‖v k - vStar‖ ≤ (1 / 2 : ℝ) ^ k * ‖v 0 - vStar‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ‖v (k + 1) - vStar‖
          ≤ (1 / 2) * ‖v k - vStar‖ := (hstay k).2
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * ‖v 0 - vStar‖) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖v 0 - vStar‖ := by rw [pow_succ']; ring
  have hlim : Tendsto v atTop (𝓝 vStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hpow ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const ‖v 0 - vStar‖
  refine ⟨hball_all, hlim, fun r hr ↦ ?_⟩
  let δ : ℝ := r * (1 - γ)
  have hδ : 0 < δ := mul_pos hr h1γ
  obtain ⟨ρr, hρr, hclarke_r⟩ := exists_ball_clarke_remainder_all hPC1 hδ
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds vStar (lt_min hρg hρr))] with k hk
  obtain ⟨K, π, hK, hπ, hfix⟩ := hv k
  have hk_g : v k ∈ Metric.ball vStar ρg := Metric.ball_subset_ball (min_le_left _ _) hk
  have hk_r : v k ∈ Metric.ball vStar ρr := Metric.ball_subset_ball (min_le_right _ _) hk
  have hstep := snm3_step_bound_of_ball hχ hγ₀ hγ₁ hK (hgreedy (v k) hk_g π hπ) hfix hδ.le
    (hclarke_r (v k) hk_r)
  have hrate : (1 - γ)⁻¹ * (γ * δ) ≤ r := by
    have hmul : (1 - γ)⁻¹ * (γ * δ) = γ * r := by
      dsimp only [δ]
      field_simp [h1γ.ne']
    rw [hmul]
    exact mul_le_of_le_one_left hr.le hγ₁.le
  rw [dist_eq_norm, dist_eq_norm]
  exact hstep.trans (mul_le_mul_of_nonneg_right hrate (norm_nonneg _))

end SNMIII

end Papers.arxiv_2501_13612
