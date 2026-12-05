module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. O. Tijani, I. Ghosh, S. D. Oloniiju, H.
   O. Fatoyinbo, "Disrupting the scammer lifecycle: A dynamically-consistent numerical analysis
   of a compartment model for scam-victim dynamics", arXiv:2508.19817,
   https://arxiv.org/abs/2508.19817. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19817.Model
public import PaperLib.Analysis.ODE.LocalStability

import PaperLib.Analysis.ODE.Compartmental
import PaperLib.Analysis.ODE.IntegratingFactor
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Qualitative Analysis: Positivity, Boundedness, Next-Generation Matrix, and SFE Stability

This module formalizes Section 3.1 and the local stability results of Section 3.2 of Tijani, Ghosh,
Oloniiju, and Fatoyinbo (`arXiv:2508.19817`):

1. **Positivity and integrating-factor lower bounds (Theorem 3.2)**:
   - `nonneg_of_isSolution`: forward invariance of the non-negative orthant $\mathbb{R}_+^5$ for
     all $t \ge 0$, proved via `ODE.mem_nonnegOrthant_of_inward` on a hypercube-clamped vector
     field together with boundary inwardness `rhs_boundary_nonneg`.
   - `susceptible_ge_init_exp_neg_integral`, `victim_ge_init_exp`, `recovered_ge_init_exp`,
     `activeScammer_ge_init_exp`, `removedScammer_ge_init`: explicit integrating-factor lower
     bounds on each compartment from the proof of Theorem 3.2.
2. **Boundedness and forward invariance of $\Gamma(t)$ (Theorem 3.1)**:
   - `totalPop_le_init_exp`: $N(x(t)) \le N(x(0)) e^{\delta t}$ for all $t \ge 0$.
   - `totalPop_pos_of_pos`: strict positivity $0 < N(x(t))$ when $0 < N(x(0))$.
   - `mem_gammaAt_of_isSolution`: forward invariance of $\Gamma(t)$ for $t \ge 0$.
3. **Next-generation matrix and basic reproduction number (Section 3.2)**:
   - `nextGenV_mul_nextGenVInv`, `nextGenVInv_mul_nextGenV`, `nextGenF_mul_nextGenVInv`,
     `charpoly_nextGenK`, `aeval_charpoly_nextGenK_iff`.
4. **Local stability of the scam-free equilibrium $\phi_0 = (N, 0, 0, 0, 0)$ (Theorem 3.3)**:
   - `sfeJacobian`, `hasFDerivAt_rhs_sfe`, `sfeInfectedSubmatrix`, `charpoly_sfeJacobian`.
   - `isHurwitzStable_sfeInfectedSubmatrix_iff` and
     `exists_pos_root_sfeInfectedSubmatrix_of_one_lt`.
   - `exists_localExpDecay_infectedRecovered_sfe`: Poincaré–Lyapunov local exponential stability
     of the $(V, R, A_s)$ subsystem at $0$ when $\mathcal{R}_0 < 1$.

## Main declarations

- `Papers.arxiv_2508_19817.nonneg_of_isSolution`
- `Papers.arxiv_2508_19817.susceptible_ge_init_exp_neg_integral`,
  `Papers.arxiv_2508_19817.victim_ge_init_exp`,
  `Papers.arxiv_2508_19817.recovered_ge_init_exp`,
  `Papers.arxiv_2508_19817.activeScammer_ge_init_exp`,
  `Papers.arxiv_2508_19817.removedScammer_ge_init`
- `Papers.arxiv_2508_19817.totalPop_le_init_exp`,
  `Papers.arxiv_2508_19817.totalPop_pos_of_pos`,
  `Papers.arxiv_2508_19817.mem_gammaAt_of_isSolution`
- `Papers.arxiv_2508_19817.charpoly_nextGenK`,
  `Papers.arxiv_2508_19817.aeval_charpoly_nextGenK_iff`
- `Papers.arxiv_2508_19817.sfeJacobian`,
  `Papers.arxiv_2508_19817.hasFDerivAt_rhs_sfe`,
  `Papers.arxiv_2508_19817.sfeInfectedSubmatrix`,
  `Papers.arxiv_2508_19817.charpoly_sfeJacobian`,
  `Papers.arxiv_2508_19817.isHurwitzStable_sfeInfectedSubmatrix_iff`,
  `Papers.arxiv_2508_19817.exists_pos_root_sfeInfectedSubmatrix_of_one_lt`,
  `Papers.arxiv_2508_19817.exists_localExpDecay_infectedRecovered_sfe`

## Source correspondence

- `scammain.tex` (`arXiv:2508.19817`):
  - Section 3.1, Theorem 3.1 (`\label{eqn:Gamma}`, `\label{eq:dNdt}`, lines 273–288):
    `totalPop_le_init_exp`, `totalPop_pos_of_pos`, `mem_gammaAt_of_isSolution`.
  - Section 3.1, Theorem 3.2 (`\label{thm:positivity}`, lines 290–335):
    `nonneg_of_isSolution`, `susceptible_ge_init_exp_neg_integral`, `victim_ge_init_exp`,
    `recovered_ge_init_exp`, `activeScammer_ge_init_exp`, `removedScammer_ge_init`.
  - Section 3.2, Next-generation matrix (lines 366–390):
    `nextGenV_mul_nextGenVInv`, `nextGenVInv_mul_nextGenV`, `nextGenF_mul_nextGenVInv`,
    `charpoly_nextGenK`, `aeval_charpoly_nextGenK_iff`.
  - Section 3.2, Theorem 3.3 (lines 392–428):
    `sfeJacobian`, `hasFDerivAt_rhs_sfe`, `sfeInfectedSubmatrix`, `charpoly_sfeJacobian`,
    `isHurwitzStable_sfeInfectedSubmatrix_iff`, `exists_pos_root_sfeInfectedSubmatrix_of_one_lt`,
    `exists_localExpDecay_infectedRecovered_sfe`.
-/

public section

namespace Papers.arxiv_2508_19817

open Filter MeasureTheory Polynomial Set Topology

/-! ### 1. Positivity and Integrating-Factor Lower Bounds (Theorem 3.2) -/

private lemma exists_coord_bound_on_Icc {x : ℝ → Fin 5 → ℝ}
    (hx : ContinuousOn x (Ici 0)) (t : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) t, ∀ i : Fin 5, |x s i| ≤ M := by
  have hbound_i : ∀ i : Fin 5, ∃ Mᵢ : ℝ, ∀ s ∈ Icc (0 : ℝ) t, |x s i| ≤ Mᵢ := by
    intro i
    have hcont_i : ContinuousOn (fun s ↦ |x s i|) (Icc 0 t) :=
      ((continuous_apply i).comp_continuousOn (hx.mono Icc_subset_Ici_self)).abs
    obtain ⟨Mᵢ, hMᵢ⟩ := isCompact_Icc.bddAbove_image hcont_i
    exact ⟨Mᵢ, fun s hs ↦ hMᵢ ⟨s, hs, rfl⟩⟩
  choose Mᵢ hMᵢ using hbound_i
  let M : ℝ := max 0 (max (Mᵢ 0) (max (Mᵢ 1) (max (Mᵢ 2) (max (Mᵢ 3) (Mᵢ 4)))))
  refine ⟨M, le_max_left _ _, fun s hs i ↦ (hMᵢ i s hs).trans ?_⟩
  fin_cases i
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  · exact le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_max_right _ _)
  · exact le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      (le_max_right _ _)
  · exact le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      (le_max_right _ _)

private lemma lipschitz_clamped_rhs (p : Params) {M : ℝ} (hM0 : 0 ≤ M) :
    ∃ L : ℝ, ∀ y z : EuclideanSpace ℝ (Fin 5),
      ‖(WithLp.toLp 2 (rhs p (ODE.clampCube (by linarith : -M ≤ M) y).ofLp) :
          EuclideanSpace ℝ (Fin 5)) -
        WithLp.toLp 2 (rhs p (ODE.clampCube (by linarith : -M ≤ M) z).ofLp)‖ ≤
          L * ‖y - z‖ := by
  have hM : -M ≤ M := by linarith
  let C : ℝ := 2 * p.β * M + p.σ + p.γ + p.ψ + p.δ + p.μ + p.lam
  have hC0 : 0 ≤ C := by
    have := p.hβ; have := p.hσ; have := p.hγ; have := p.hψ
    have := p.hδ; have := p.hμ; have := p.hlam
    dsimp [C]; positivity
  refine ⟨3 * C, fun y z ↦ ?_⟩
  let yc := ODE.clampCube hM y
  let zc := ODE.clampCube hM z
  have hyc_bd : ∀ i : Fin 5, |yc i| ≤ M := fun i ↦
    abs_le.mpr (ODE.clampCube_mem_boxCube hM y i)
  have hzc_bd : ∀ i : Fin 5, |zc i| ≤ M := fun i ↦
    abs_le.mpr (ODE.clampCube_mem_boxCube hM z i)
  have hdiff_le : ∀ i : Fin 5, |yc i - zc i| ≤ ‖y - z‖ := fun i ↦ by
    calc |yc i - zc i| = ‖(yc - zc) i‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖yc - zc‖ := PiLp.norm_apply_le (yc - zc) i
      _ ≤ ‖y - z‖ := by
          simpa [dist_eq_norm] using (ODE.lipschitzWith_one_clampCube hM).dist_le_mul y z
  have hquad : |yc 0 * yc 3 - zc 0 * zc 3| ≤ (2 * M) * ‖y - z‖ := by
    have hsplit : yc 0 * yc 3 - zc 0 * zc 3 =
        (yc 0 - zc 0) * yc 3 + zc 0 * (yc 3 - zc 3) := by ring
    rw [hsplit]
    calc |(yc 0 - zc 0) * yc 3 + zc 0 * (yc 3 - zc 3)|
        ≤ |(yc 0 - zc 0) * yc 3| + |zc 0 * (yc 3 - zc 3)| := abs_add_le _ _
      _ = |yc 0 - zc 0| * |yc 3| + |zc 0| * |yc 3 - zc 3| := by rw [abs_mul, abs_mul]
      _ ≤ ‖y - z‖ * M + M * ‖y - z‖ :=
          add_le_add (mul_le_mul (hdiff_le 0) (hyc_bd 3) (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul (hzc_bd 0) (hdiff_le 3) (abs_nonneg _) hM0)
      _ = (2 * M) * ‖y - z‖ := by ring
  have hcoord : ∀ i : Fin 5, |rhs p yc.ofLp i - rhs p zc.ofLp i| ≤ C * ‖y - z‖ := by
    have hβ := p.hβ; have hσ := p.hσ; have hγ := p.hγ; have hψ := p.hψ
    have hδ := p.hδ; have hμ := p.hμ; have hlam := p.hlam
    intro i
    fin_cases i
    · change |rhs p yc.ofLp 0 - rhs p zc.ofLp 0| ≤ C * ‖y - z‖
      simp only [rhs_apply_zero]
      have hre : -p.β * yc 0 * yc 3 + p.σ * yc 2 - (-p.β * zc 0 * zc 3 + p.σ * zc 2) =
          (-p.β) * (yc 0 * yc 3 - zc 0 * zc 3) + p.σ * (yc 2 - zc 2) := by ring
      rw [hre]
      calc |(-p.β) * (yc 0 * yc 3 - zc 0 * zc 3) + p.σ * (yc 2 - zc 2)|
          ≤ p.β * |yc 0 * yc 3 - zc 0 * zc 3| + p.σ * |yc 2 - zc 2| := by
            simpa [abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_nonneg hσ] using
              abs_add_le ((-p.β) * (yc 0 * yc 3 - zc 0 * zc 3)) (p.σ * (yc 2 - zc 2))
        _ ≤ p.β * ((2 * M) * ‖y - z‖) + p.σ * ‖y - z‖ := by
            gcongr; exact hdiff_le 2
        _ ≤ C * ‖y - z‖ := by
            dsimp [C]; nlinarith [norm_nonneg (y - z)]
    · change |rhs p yc.ofLp 1 - rhs p zc.ofLp 1| ≤ C * ‖y - z‖
      simp only [rhs_apply_one]
      have hre : p.β * yc 0 * yc 3 - p.γ * yc 1 - p.ψ * yc 1 -
          (p.β * zc 0 * zc 3 - p.γ * zc 1 - p.ψ * zc 1) =
          p.β * (yc 0 * yc 3 - zc 0 * zc 3) + (-(p.γ + p.ψ)) * (yc 1 - zc 1) := by ring
      rw [hre]
      calc |p.β * (yc 0 * yc 3 - zc 0 * zc 3) + (-(p.γ + p.ψ)) * (yc 1 - zc 1)|
          ≤ |p.β * (yc 0 * yc 3 - zc 0 * zc 3)| + |(-(p.γ + p.ψ)) * (yc 1 - zc 1)| :=
            abs_add_le _ _
        _ = p.β * |yc 0 * yc 3 - zc 0 * zc 3| + (p.γ + p.ψ) * |yc 1 - zc 1| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_nonneg (add_nonneg hγ hψ)]
        _ ≤ p.β * ((2 * M) * ‖y - z‖) + (p.γ + p.ψ) * ‖y - z‖ := by
            gcongr; exact hdiff_le 1
        _ ≤ C * ‖y - z‖ := by
            dsimp [C]; nlinarith [norm_nonneg (y - z), hM0]
    · change |rhs p yc.ofLp 2 - rhs p zc.ofLp 2| ≤ C * ‖y - z‖
      simp only [rhs_apply_two]
      have hre : p.γ * yc 1 - p.σ * yc 2 - (p.γ * zc 1 - p.σ * zc 2) =
          p.γ * (yc 1 - zc 1) + (-p.σ) * (yc 2 - zc 2) := by ring
      rw [hre]
      calc |p.γ * (yc 1 - zc 1) + (-p.σ) * (yc 2 - zc 2)|
          ≤ p.γ * |yc 1 - zc 1| + p.σ * |yc 2 - zc 2| := by
            simpa [abs_mul, abs_neg, abs_of_nonneg hγ, abs_of_nonneg hσ] using
              abs_add_le (p.γ * (yc 1 - zc 1)) ((-p.σ) * (yc 2 - zc 2))
        _ ≤ p.γ * ‖y - z‖ + p.σ * ‖y - z‖ := by
            gcongr
            · exact hdiff_le 1
            · exact hdiff_le 2
        _ ≤ (p.γ + p.σ) * ‖y - z‖ := by ring_nf; exact le_rfl
        _ ≤ C * ‖y - z‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (y - z))
            dsimp [C]; nlinarith [hβ, hM0]
    · change |rhs p yc.ofLp 3 - rhs p zc.ofLp 3| ≤ C * ‖y - z‖
      simp only [rhs_apply_three]
      have hre : p.δ * yc 3 - p.μ * yc 3 - p.lam * yc 3 + p.ψ * yc 1 -
          (p.δ * zc 3 - p.μ * zc 3 - p.lam * zc 3 + p.ψ * zc 1) =
          p.δ * (yc 3 - zc 3) + (-(p.μ + p.lam)) * (yc 3 - zc 3) + p.ψ * (yc 1 - zc 1) := by ring
      rw [hre]
      have htri1 : |p.δ * (yc 3 - zc 3) + (-(p.μ + p.lam)) * (yc 3 - zc 3)| ≤
          p.δ * |yc 3 - zc 3| + (p.μ + p.lam) * |yc 3 - zc 3| := by
        calc |p.δ * (yc 3 - zc 3) + (-(p.μ + p.lam)) * (yc 3 - zc 3)|
            ≤ |p.δ * (yc 3 - zc 3)| + |(-(p.μ + p.lam)) * (yc 3 - zc 3)| := abs_add_le _ _
          _ = p.δ * |yc 3 - zc 3| + (p.μ + p.lam) * |yc 3 - zc 3| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hδ, abs_of_nonneg (add_nonneg hμ hlam)]
      calc |p.δ * (yc 3 - zc 3) + (-(p.μ + p.lam)) * (yc 3 - zc 3) + p.ψ * (yc 1 - zc 1)|
          ≤ |p.δ * (yc 3 - zc 3) + (-(p.μ + p.lam)) * (yc 3 - zc 3)| +
              |p.ψ * (yc 1 - zc 1)| := abs_add_le _ _
        _ ≤ (p.δ * |yc 3 - zc 3| + (p.μ + p.lam) * |yc 3 - zc 3|) + p.ψ * |yc 1 - zc 1| := by
            gcongr
            simp [abs_mul, abs_of_nonneg hψ]
        _ ≤ (p.δ * ‖y - z‖ + (p.μ + p.lam) * ‖y - z‖) + p.ψ * ‖y - z‖ := by
            gcongr
            · exact hdiff_le 3
            · exact hdiff_le 3
            · exact hdiff_le 1
        _ = (p.δ + p.μ + p.lam + p.ψ) * ‖y - z‖ := by ring
        _ ≤ C * ‖y - z‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (y - z))
            dsimp [C]; nlinarith [hβ, hM0]
    · change |rhs p yc.ofLp 4 - rhs p zc.ofLp 4| ≤ C * ‖y - z‖
      simp only [rhs_apply_four]
      rw [← mul_sub, abs_mul, abs_of_nonneg hlam]
      calc p.lam * |yc 3 - zc 3| ≤ p.lam * ‖y - z‖ :=
            mul_le_mul_of_nonneg_left (hdiff_le 3) hlam
        _ ≤ C * ‖y - z‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (y - z))
            dsimp [C]; nlinarith [hβ, hM0]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin 5, ((WithLp.toLp 2 (rhs p yc.ofLp) - WithLp.toLp 2 (rhs p zc.ofLp)) i) ^ 2
      = ∑ i : Fin 5, |rhs p yc.ofLp i - rhs p zc.ofLp i| ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sq_abs]
        rfl
    _ ≤ ∑ _ : Fin 5, (C * ‖y - z‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    _ = 5 * (C * ‖y - z‖) ^ 2 := by simp
    _ ≤ (3 * C * ‖y - z‖) ^ 2 := by nlinarith [sq_nonneg (C * ‖y - z‖)]

/-- **Forward invariance of the non-negative orthant (Theorem 3.2)**: if $x(0) \in \mathbb{R}_+^5$,
then every solution $x$ of system (2.1) satisfies $x(t) \in \mathbb{R}_+^5$ for all $t \ge 0$. -/
theorem nonneg_of_isSolution {p : Params} {x : ℝ → Fin 5 → ℝ}
    (hx : IsSolution p x) (hx0 : x 0 ∈ nonnegOrthant5) :
    ∀ t ≥ (0 : ℝ), x t ∈ nonnegOrthant5 := by
  intro t ht
  obtain ⟨M, hM0, hM⟩ := exists_coord_bound_on_Icc hx.continuousOn t
  have hM_le : -M ≤ M := by linarith
  obtain ⟨L, hL⟩ := lipschitz_clamped_rhs p hM0
  let e : (Fin 5 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  let ySol : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ e (x s)
  let v : ℝ → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
    fun _ y ↦ e (rhs p (ODE.clampCube hM_le y).ofLp)
  have hy_cont : ContinuousOn ySol (Icc 0 t) :=
    e.continuous.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)
  have hy_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt ySol (v s (ySol s)) s := by
    intro s hs
    have hbox : ySol s ∈ ODE.boxCube (Fin 5) (-M) M := fun i ↦
      abs_le.mp (hM s (Ioo_subset_Icc_self hs) i)
    have hclamp : (ODE.clampCube hM_le (ySol s)).ofLp = x s := by
      rw [ODE.clampCube_eq_self hM_le hbox]
      rfl
    have hd : HasDerivAt ySol (e (rhs p (x s))) s :=
      (e : (Fin 5 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 5)).hasFDerivAt.comp_hasDerivAt s
        (hx.hasDerivAt_of_pos hs.1)
    simpa only [v, hclamp] using hd
  have hy0 : ySol 0 ∈ ODE.nonnegOrthant (Fin 5) := fun i ↦
    mem_nonnegOrthant5_iff.mp hx0 i
  have hv_inward : ∀ s ∈ Ioo (0 : ℝ) t, ∀ y ∈ ODE.nonnegOrthant (Fin 5),
      ∀ i : Fin 5, y i = 0 → 0 ≤ v s y i := by
    intro _ _ y hy i hyi
    let yc := ODE.clampCube hM_le y
    have hyc_nn : yc.ofLp ∈ nonnegOrthant5 := by
      rw [mem_nonnegOrthant5_iff]
      intro j
      change 0 ≤ (projIcc (-M) M hM_le (y j) : ℝ)
      rcases le_total (y j) (-M) with hle | hge
      · rw [projIcc_of_le_left hM_le hle]
        linarith [hy j]
      · rcases le_total (y j) M with hleM | hgeM
        · rw [projIcc_of_mem hM_le ⟨hge, hleM⟩]
          exact hy j
        · rw [projIcc_of_right_le hM_le hgeM]
          exact hM0
    have hyci : yc.ofLp i = 0 := by
      change (projIcc (-M) M hM_le (y i) : ℝ) = 0
      rw [hyi, projIcc_of_mem hM_le ⟨by linarith, hM0⟩]
    exact rhs_boundary_nonneg p hyc_nn i hyci
  have hinv := ODE.mem_nonnegOrthant_of_inward hy_cont hy_deriv hy0 (fun _ _ y z ↦ hL y z)
    hv_inward t ⟨ht, le_rfl⟩
  exact mem_nonnegOrthant5_iff.mpr fun i ↦ hinv i

private lemma ge_init_mul_exp_integral_of_hasDerivWithinAt {g h y : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hh : ContinuousOn h (Ici 0))
    (hh_nn : ∀ s ≥ (0 : ℝ), 0 ≤ h s)
    (hy : ∀ s ≥ (0 : ℝ), HasDerivWithinAt y (g s * y s + h s) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) :
    y 0 * Real.exp (∫ ξ in (0 : ℝ)..t, g ξ) ≤ y t := by
  have heq := ODE.eq_forwardIntegratingFactor_of_hasDerivWithinAt ordConnected_Ici
    (le_rfl : (0 : ℝ) ∈ Ici 0) hg hh rfl hy t ht
  rw [heq, ODE.forwardIntegratingFactor_apply]
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, Real.exp (∫ ξ in τ..t, g ξ) * h τ :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦
      mul_nonneg (Real.exp_pos _).le (hh_nn τ hτ.1)
  linarith

/-- **Susceptible integrating-factor lower bound (Theorem 3.2(i))**:
$S(t) \ge S(0) \exp(-\int_0^t \beta A_s(\tau)\,d\tau)$ for all $t \ge 0$. -/
theorem susceptible_ge_init_exp_neg_integral {p : Params} {x : ℝ → Fin 5 → ℝ}
    (hx : IsSolution p x) (hx0 : x 0 ∈ nonnegOrthant5) {t : ℝ} (ht : 0 ≤ t) :
    x 0 0 * Real.exp (-∫ τ in (0 : ℝ)..t, p.β * x τ 3) ≤ x t 0 := by
  have hx3_cont : ContinuousOn (fun s ↦ x s 3) (Ici 0) :=
    (continuous_apply 3).comp_continuousOn hx.continuousOn
  have hx2_cont : ContinuousOn (fun s ↦ x s 2) (Ici 0) :=
    (continuous_apply 2).comp_continuousOn hx.continuousOn
  have hge := ge_init_mul_exp_integral_of_hasDerivWithinAt
    (g := fun s ↦ -p.β * x s 3) (h := fun s ↦ p.σ * x s 2) (y := fun s ↦ x s 0)
    (continuousOn_const.mul hx3_cont) (continuousOn_const.mul hx2_cont)
    (fun s hs ↦ mul_nonneg p.hσ (mem_nonnegOrthant5_iff.mp (nonneg_of_isSolution hx hx0 s hs) 2))
    (fun s hs ↦ (hx.hasDerivWithinAt_coord hs 0).congr_deriv (by simp; ring)) ht
  have hint_neg : (∫ ξ in (0 : ℝ)..t, -p.β * x ξ 3) = -∫ τ in (0 : ℝ)..t, p.β * x τ 3 := by
    have hfun : (fun ξ ↦ -p.β * x ξ 3) = fun ξ ↦ -(p.β * x ξ 3) := by ext ξ; ring
    rw [hfun, intervalIntegral.integral_neg]
  rwa [hint_neg] at hge

/-- **Victim integrating-factor lower bound (Theorem 3.2(ii))**:
$V(t) \ge V(0) \exp(-(\gamma + \psi) t)$ for all $t \ge 0$. -/
theorem victim_ge_init_exp {p : Params} {x : ℝ → Fin 5 → ℝ}
    (hx : IsSolution p x) (hx0 : x 0 ∈ nonnegOrthant5) {t : ℝ} (ht : 0 ≤ t) :
    x 0 1 * Real.exp (-(p.γ + p.ψ) * t) ≤ x t 1 := by
  have hx0_cont : ContinuousOn (fun s ↦ x s 0) (Ici 0) :=
    (continuous_apply 0).comp_continuousOn hx.continuousOn
  have hx3_cont : ContinuousOn (fun s ↦ x s 3) (Ici 0) :=
    (continuous_apply 3).comp_continuousOn hx.continuousOn
  have hge := ge_init_mul_exp_integral_of_hasDerivWithinAt
    (g := fun _ ↦ -(p.γ + p.ψ)) (h := fun s ↦ p.β * x s 0 * x s 3) (y := fun s ↦ x s 1)
    continuousOn_const ((continuousOn_const.mul hx0_cont).mul hx3_cont)
    (fun s hs ↦ mul_nonneg
      (mul_nonneg p.hβ (mem_nonnegOrthant5_iff.mp (nonneg_of_isSolution hx hx0 s hs) 0))
      (mem_nonnegOrthant5_iff.mp (nonneg_of_isSolution hx hx0 s hs) 3))
    (fun s hs ↦ (hx.hasDerivWithinAt_coord hs 1).congr_deriv (by simp; ring)) ht
  have hint : (∫ _ in (0 : ℝ)..t, -(p.γ + p.ψ)) = -(p.γ + p.ψ) * t := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rwa [hint] at hge

/-- **Recovered integrating-factor lower bound (Theorem 3.2(iii))**:
$R(t) \ge R(0) \exp(-\sigma t)$ for all $t \ge 0$. -/
theorem recovered_ge_init_exp {p : Params} {x : ℝ → Fin 5 → ℝ}
    (hx : IsSolution p x) (hx0 : x 0 ∈ nonnegOrthant5) {t : ℝ} (ht : 0 ≤ t) :
    x 0 2 * Real.exp (-p.σ * t) ≤ x t 2 := by
  have hx1_cont : ContinuousOn (fun s ↦ x s 1) (Ici 0) :=
    (continuous_apply 1).comp_continuousOn hx.continuousOn
  have hge := ge_init_mul_exp_integral_of_hasDerivWithinAt
    (g := fun _ ↦ -p.σ) (h := fun s ↦ p.γ * x s 1) (y := fun s ↦ x s 2)
    continuousOn_const (continuousOn_const.mul hx1_cont)
    (fun s hs ↦ mul_nonneg p.hγ (mem_nonnegOrthant5_iff.mp (nonneg_of_isSolution hx hx0 s hs) 1))
    (fun s hs ↦ (hx.hasDerivWithinAt_coord hs 2).congr_deriv (by simp; ring)) ht
  have hint : (∫ _ in (0 : ℝ)..t, -p.σ) = -p.σ * t := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rwa [hint] at hge

/-- **Active-scammer integrating-factor lower bound (Theorem 3.2(iv))**:
$A_s(t) \ge A_s(0) \exp(-(\mu + \lambda) t)$ for all $t \ge 0$. -/
theorem activeScammer_ge_init_exp {p : Params} {x : ℝ → Fin 5 → ℝ}
    (hx : IsSolution p x) (hx0 : x 0 ∈ nonnegOrthant5) {t : ℝ} (ht : 0 ≤ t) :
    x 0 3 * Real.exp (-(p.μ + p.lam) * t) ≤ x t 3 := by
  have hx1_cont : ContinuousOn (fun s ↦ x s 1) (Ici 0) :=
    (continuous_apply 1).comp_continuousOn hx.continuousOn
  have hx3_cont : ContinuousOn (fun s ↦ x s 3) (Ici 0) :=
    (continuous_apply 3).comp_continuousOn hx.continuousOn
  have hge := ge_init_mul_exp_integral_of_hasDerivWithinAt
    (g := fun _ ↦ -(p.μ + p.lam)) (h := fun s ↦ p.δ * x s 3 + p.ψ * x s 1)
    (y := fun s ↦ x s 3)
    continuousOn_const ((continuousOn_const.mul hx3_cont).add (continuousOn_const.mul hx1_cont))
    (fun s hs ↦ add_nonneg
      (mul_nonneg p.hδ (mem_nonnegOrthant5_iff.mp (nonneg_of_isSolution hx hx0 s hs) 3))
      (mul_nonneg p.hψ (mem_nonnegOrthant5_iff.mp (nonneg_of_isSolution hx hx0 s hs) 1)))
    (fun s hs ↦ (hx.hasDerivWithinAt_coord hs 3).congr_deriv (by simp; ring)) ht
  have hint : (∫ _ in (0 : ℝ)..t, -(p.μ + p.lam)) = -(p.μ + p.lam) * t := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rwa [hint] at hge

/-- **Removed-scammer monotonicity lower bound (Theorem 3.2(iv))**:
$R_s(t) \ge R_s(0)$ for all $t \ge 0$. -/
theorem removedScammer_ge_init {p : Params} {x : ℝ → Fin 5 → ℝ}
    (hx : IsSolution p x) (hx0 : x 0 ∈ nonnegOrthant5) {t : ℝ} (ht : 0 ≤ t) :
    x 0 4 ≤ x t 4 := by
  have hx3_cont : ContinuousOn (fun s ↦ x s 3) (Ici 0) :=
    (continuous_apply 3).comp_continuousOn hx.continuousOn
  have hge := ge_init_mul_exp_integral_of_hasDerivWithinAt
    (g := fun _ ↦ (0 : ℝ)) (h := fun s ↦ p.lam * x s 3) (y := fun s ↦ x s 4)
    continuousOn_const (continuousOn_const.mul hx3_cont)
    (fun s hs ↦ mul_nonneg p.hlam (mem_nonnegOrthant5_iff.mp (nonneg_of_isSolution hx hx0 s hs) 3))
    (fun s hs ↦ (hx.hasDerivWithinAt_coord hs 4).congr_deriv (by simp)) ht
  simpa using hge

/-! ### 2. Boundedness and Positive Invariance of $\Gamma(t)$ (Theorem 3.1) -/

/-- **Exponential upper bound on total population (Theorem 3.1)**:
for any solution starting in $\mathbb{R}_+^5$, $N(x(t)) \le N(x(0)) \exp(\delta t)$ for all
$t \ge 0$. -/
theorem totalPop_le_init_exp {p : Params} {x : ℝ → Fin 5 → ℝ}
    (hx : IsSolution p x) (hx0 : x 0 ∈ nonnegOrthant5) {t : ℝ} (ht : 0 ≤ t) :
    totalPop (x t) ≤ totalPop (x 0) * Real.exp (p.δ * t) := by
  have hN_cont : ContinuousOn (fun s ↦ totalPop (x s)) (Ici 0) := by
    have hc : ∀ i : Fin 5, ContinuousOn (fun s ↦ x s i) (Ici 0) :=
      fun i ↦ (continuous_apply i).comp_continuousOn hx.continuousOn
    simp only [totalPop_def]
    exact ((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).add (hc 4)
  have hN_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ totalPop (x τ)) ((p.δ - p.μ) * x s 3) (Ici s) s :=
    fun s hs ↦ (hasDerivWithinAt_totalPop hx hs).mono (Ici_subset_Ici.mpr hs)
  have hle : ∀ s ∈ Ici (0 : ℝ), (p.δ - p.μ) * x s 3 ≤ -(-p.δ) * totalPop (x s) := by
    intro s hs
    have hnn := mem_nonnegOrthant5_iff.mp (nonneg_of_isSolution hx hx0 s hs)
    have hx3_le : x s 3 ≤ totalPop (x s) := by
      rw [totalPop_def]
      linarith [hnn 0, hnn 1, hnn 2, hnn 4]
    have h1 : (p.δ - p.μ) * x s 3 ≤ p.δ * x s 3 :=
      mul_le_mul_of_nonneg_right (by linarith [p.hμ]) (hnn 3)
    have h2 : p.δ * x s 3 ≤ p.δ * totalPop (x s) :=
      mul_le_mul_of_nonneg_left hx3_le p.hδ
    linarith
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hN_cont hN_deriv hle ht
  simpa using hcomp

/-- **Strict positivity of total population**: if $x(0) \in \mathbb{R}_+^5$ and $0 < N(x(0))$,
then $0 < N(x(t))$ for all $t \ge 0$. -/
theorem totalPop_pos_of_pos {p : Params} {x : ℝ → Fin 5 → ℝ}
    (hx : IsSolution p x) (hx0 : x 0 ∈ nonnegOrthant5)
    (hN0 : 0 < totalPop (x 0)) {t : ℝ} (ht : 0 ≤ t) :
    0 < totalPop (x t) := by
  have hN_cont : ContinuousOn (fun s ↦ -totalPop (x s)) (Ici 0) := by
    have hc : ∀ i : Fin 5, ContinuousOn (fun s ↦ x s i) (Ici 0) :=
      fun i ↦ (continuous_apply i).comp_continuousOn hx.continuousOn
    simp only [totalPop_def]
    exact (((((hc 0).add (hc 1)).add (hc 2)).add (hc 3)).add (hc 4)).neg
  have hN_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ -totalPop (x τ)) (-((p.δ - p.μ) * x s 3)) (Ici s) s :=
    fun s hs ↦ ((hasDerivWithinAt_totalPop hx hs).mono (Ici_subset_Ici.mpr hs)).neg
  have hle : ∀ s ∈ Ici (0 : ℝ), -((p.δ - p.μ) * x s 3) ≤ -p.μ * (-totalPop (x s)) := by
    intro s hs
    have hnn := mem_nonnegOrthant5_iff.mp (nonneg_of_isSolution hx hx0 s hs)
    have hx3_le : x s 3 ≤ totalPop (x s) := by
      rw [totalPop_def]
      linarith [hnn 0, hnn 1, hnn 2, hnn 4]
    have h1 : -p.μ * x s 3 ≤ (p.δ - p.μ) * x s 3 :=
      mul_le_mul_of_nonneg_right (by linarith [p.hδ]) (hnn 3)
    have h2 : p.μ * x s 3 ≤ p.μ * totalPop (x s) :=
      mul_le_mul_of_nonneg_left hx3_le p.hμ
    linarith
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hN_cont hN_deriv hle ht
  simp only [sub_zero] at hcomp
  have hpos : 0 < totalPop (x 0) * Real.exp (-p.μ * t) := mul_pos hN0 (Real.exp_pos _)
  linarith

/-- **Positive invariance of $\Gamma(t)$ (Theorems 3.1 and 3.2)**: if $x(0) \in \Gamma(0)$, then
$x(t) \in \Gamma(t)$ for all $t \ge 0$. -/
theorem mem_gammaAt_of_isSolution {p : Params} {x : ℝ → Fin 5 → ℝ}
    (hx : IsSolution p x) (hx0 : x 0 ∈ gammaAt p (totalPop (x 0)) 0)
    {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ gammaAt p (totalPop (x 0)) t := by
  have hx0_nn : x 0 ∈ nonnegOrthant5 := mem_nonnegOrthant5_iff.mpr (mem_gammaAt_iff.mp hx0).1
  have hN0 : 0 < totalPop (x 0) := (mem_gammaAt_iff.mp hx0).2.1
  rw [mem_gammaAt_iff]
  exact ⟨mem_nonnegOrthant5_iff.mp (nonneg_of_isSolution hx hx0_nn t ht),
    totalPop_pos_of_pos hx hx0_nn hN0 ht,
    totalPop_le_init_exp hx hx0_nn ht⟩

/-! ### 3. Next-Generation Matrix and Spectral Radius (Section 3.2) -/

/-- Right-inverse identity $V V^{-1} = I_2$ for the transition matrix `nextGenV`. -/
theorem nextGenV_mul_nextGenVInv (p : Params)
    (hγψ : p.γ + p.ψ ≠ 0) (hμlamδ : p.μ + p.lam - p.δ ≠ 0) :
    nextGenV p * nextGenVInv p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hγψ, hμlamδ]
  ring

/-- Left-inverse identity $V^{-1} V = I_2$ for the transition matrix `nextGenV`. -/
theorem nextGenVInv_mul_nextGenV (p : Params)
    (hγψ : p.γ + p.ψ ≠ 0) (hμlamδ : p.μ + p.lam - p.δ ≠ 0) :
    nextGenVInv p * nextGenV p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hγψ, hμlamδ]
  ring

/-- Product formula $F V^{-1} = K$ for the next-generation matrix `nextGenK`. -/
theorem nextGenF_mul_nextGenVInv (p : Params) (Sstar : ℝ) (hγψ : p.γ + p.ψ ≠ 0) :
    nextGenF p Sstar * nextGenVInv p = nextGenK p Sstar := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · field_simp [hγψ]

/-- Characteristic polynomial of the next-generation matrix:
$\det(\lambda I_2 - K) = \lambda(\lambda - \mathcal{R}_0)$. -/
theorem charpoly_nextGenK (p : Params) (Sstar : ℝ) :
    (nextGenK p Sstar).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (basicReproNum p Sstar)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [basicReproNum_def]
  ring

/-- Eigenvalues of the next-generation matrix `nextGenK p Sstar` are precisely $0$ and
$\mathcal{R}_0(S^*)$. -/
theorem aeval_charpoly_nextGenK_iff (p : Params) (Sstar z : ℝ) :
    Polynomial.aeval z (nextGenK p Sstar).charpoly = 0 ↔
      z = 0 ∨ z = basicReproNum p Sstar := by
  rw [charpoly_nextGenK]
  simp [mul_eq_zero, sub_eq_zero]

/-! ### 4. Local Stability of the Scam-Free Equilibrium (Theorem 3.3) -/

/-- Jacobian matrix $J$ of the scam-victim vector field `rhs p` evaluated at the scam-free
equilibrium $\phi_0 = (N, 0, 0, 0, 0)$. -/
def sfeJacobian (p : Params) (N : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 2 => p.σ
    | 0, 3 => -p.β * N
    | 1, 1 => -(p.γ + p.ψ)
    | 1, 3 => p.β * N
    | 2, 1 => p.γ
    | 2, 2 => -p.σ
    | 3, 1 => p.ψ
    | 3, 3 => p.δ - p.μ - p.lam
    | 4, 3 => p.lam
    | _, _ => 0

@[simp]
theorem sfeJacobian_apply (p : Params) (N : ℝ) (i j : Fin 5) :
    sfeJacobian p N i j = match i, j with
      | 0, 2 => p.σ
      | 0, 3 => -p.β * N
      | 1, 1 => -(p.γ + p.ψ)
      | 1, 3 => p.β * N
      | 2, 1 => p.γ
      | 2, 2 => -p.σ
      | 3, 1 => p.ψ
      | 3, 3 => p.δ - p.μ - p.lam
      | 4, 3 => p.lam
      | _, _ => 0 := by rfl

/-- Fréchet derivative of `rhs p` at the scam-free equilibrium `sfe N` is given by multiplication
by `sfeJacobian p N`. -/
theorem hasFDerivAt_rhs_sfe (p : Params) (N : ℝ) :
    HasFDerivAt (rhs p) (LinearMap.toContinuousLinearMap (sfeJacobian p N).mulVecLin) (sfe N) := by
  let proj (j : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) j
  have hproj (j : Fin 5) : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x j) (proj j) (sfe N) :=
    (proj j).hasFDerivAt
  have hm03 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ x 0 * x 3)
      (sfe N 0 • proj 3 + sfe N 3 • proj 0) (sfe N) := (hproj 0).mul (hproj 3)
  have hc0 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ rhs p x 0)
      ((-p.β) • (sfe N 0 • proj 3 + sfe N 3 • proj 0) + p.σ • proj 2) (sfe N) := by
    convert (hm03.const_mul (-p.β)).add ((hproj 2).const_mul p.σ) using 1
    ext x; simp only [rhs_apply_zero, Pi.add_apply]; ring
  have hc1 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ rhs p x 1)
      (p.β • (sfe N 0 • proj 3 + sfe N 3 • proj 0) - p.γ • proj 1 - p.ψ • proj 1) (sfe N) := by
    convert ((hm03.const_mul p.β).sub ((hproj 1).const_mul p.γ)).sub
      ((hproj 1).const_mul p.ψ) using 1
    ext x; simp only [rhs_apply_one, Pi.sub_apply]; ring
  have hc2 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ rhs p x 2)
      (p.γ • proj 1 - p.σ • proj 2) (sfe N) := by
    convert ((hproj 1).const_mul p.γ).sub ((hproj 2).const_mul p.σ) using 1
    ext x; simp
  have hc3 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ rhs p x 3)
      (p.δ • proj 3 - p.μ • proj 3 - p.lam • proj 3 + p.ψ • proj 1) (sfe N) := by
    convert ((((hproj 3).const_mul p.δ).sub ((hproj 3).const_mul p.μ)).sub
      ((hproj 3).const_mul p.lam)).add ((hproj 1).const_mul p.ψ) using 1
    ext x; simp
  have hc4 : HasFDerivAt (fun x : Fin 5 → ℝ ↦ rhs p x 4) (p.lam • proj 3) (sfe N) := by
    convert (hproj 3).const_mul p.lam using 1
    ext x; simp
  have hpi : HasFDerivAt (rhs p)
      (ContinuousLinearMap.pi fun i : Fin 5 ↦ match i with
        | 0 => (-p.β) • (sfe N 0 • proj 3 + sfe N 3 • proj 0) + p.σ • proj 2
        | 1 => p.β • (sfe N 0 • proj 3 + sfe N 3 • proj 0) - p.γ • proj 1 - p.ψ • proj 1
        | 2 => p.γ • proj 1 - p.σ • proj 2
        | 3 => p.δ • proj 3 - p.μ • proj 3 - p.lam • proj 3 + p.ψ • proj 1
        | 4 => p.lam • proj 3) (sfe N) := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  convert hpi using 1
  ext h i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, proj] <;> ring

/-- The $2 \times 2$ scammed-compartment submatrix of `sfeJacobian p N` on $(V, A_s)$. -/
def sfeInfectedSubmatrix (p : Params) (N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(p.γ + p.ψ)
    | 0, 1 => p.β * N
    | 1, 0 => p.ψ
    | 1, 1 => p.δ - p.μ - p.lam

@[simp]
theorem sfeInfectedSubmatrix_apply (p : Params) (N : ℝ) (i j : Fin 2) :
    sfeInfectedSubmatrix p N i j = match i, j with
      | 0, 0 => -(p.γ + p.ψ)
      | 0, 1 => p.β * N
      | 1, 0 => p.ψ
      | 1, 1 => p.δ - p.μ - p.lam := by rfl

private lemma det_five_sfe_block (x a02 a03 a11 a13 a21 a22 a31 a33 a43 : ℝ) :
    (Matrix.of ![![x, 0, -a02, -a03, 0],
                 ![0, x - a11, 0, -a13, 0],
                 ![0, -a21, x - a22, 0, 0],
                 ![0, -a31, 0, x - a33, 0],
                 ![0, 0, 0, -a43, x]]).det =
      x ^ 2 * (x - a22) *
        (Matrix.of ![![x - a11, -a13], ![-a31, x - a33]]).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp_rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove]
  simp; ring

/-- Factorization of the $5 \times 5$ characteristic polynomial of `sfeJacobian p N`:
$\det(\varepsilon I_5 - J) = \varepsilon^2 (\varepsilon + \sigma)
\det(\varepsilon I_2 - J_{\mathrm{inf}})$. -/
theorem charpoly_sfeJacobian (p : Params) (N : ℝ) :
    (sfeJacobian p N).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C p.σ) *
        (sfeInfectedSubmatrix p N).charpoly := by
  refine Polynomial.funext fun x ↦ ?_
  have heval_jac : (sfeJacobian p N).charpoly.eval x =
      (Matrix.scalar (Fin 5) x - sfeJacobian p N).det := by
    rw [← Matrix.eval_charpoly]
  have heval_sub : (sfeInfectedSubmatrix p N).charpoly.eval x =
      (Matrix.scalar (Fin 2) x - sfeInfectedSubmatrix p N).det := by
    rw [← Matrix.eval_charpoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, heval_jac, heval_sub]
  have hM5 : Matrix.scalar (Fin 5) x - sfeJacobian p N =
      Matrix.of ![![x, 0, -p.σ, -(-p.β * N), 0],
                   ![0, x - (-(p.γ + p.ψ)), 0, -(p.β * N), 0],
                   ![0, -p.γ, x - (-p.σ), 0, 0],
                   ![0, -p.ψ, 0, x - (p.δ - p.μ - p.lam), 0],
                   ![0, 0, 0, -p.lam, x]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.scalar_apply, sfeJacobian_apply]
  have hM2 : Matrix.scalar (Fin 2) x - sfeInfectedSubmatrix p N =
      Matrix.of ![![x - (-(p.γ + p.ψ)), -(p.β * N)],
                   ![-p.ψ, x - (p.δ - p.μ - p.lam)]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.scalar_apply, sfeInfectedSubmatrix_apply]
  rw [hM5, hM2, det_five_sfe_block]
  ring

private lemma charpoly_sfeInfectedSubmatrix (p : Params) (N : ℝ) :
    (sfeInfectedSubmatrix p N).charpoly =
      Polynomial.X ^ 2 +
        Polynomial.C ((p.γ + p.ψ) + (p.μ + p.lam - p.δ)) * Polynomial.X +
        Polynomial.C ((p.γ + p.ψ) * (p.μ + p.lam - p.δ) - p.β * p.ψ * N) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp
  ring

/-- Discriminant identity $\Delta = (p_1 + p_2)^2 - 4(p_1 p_2 - \beta N \psi) =
(p_1 - p_2)^2 + 4\beta N \psi > 0$ from the proof of Theorem 3.3, showing that the quadratic
characteristic polynomial of `sfeInfectedSubmatrix` always has real roots when $\beta, \psi, N > 0$.
-/
theorem sfeInfectedSubmatrix_discriminant_pos (p : Params) {N : ℝ}
    (hβ : 0 < p.β) (hψ : 0 < p.ψ) (hN : 0 < N) :
    let p₁ := -(p.γ + p.ψ)
    let p₂ := p.δ - p.μ - p.lam
    (p₁ + p₂) ^ 2 - 4 * (p₁ * p₂ - p.β * N * p.ψ) =
      (p₁ - p₂) ^ 2 + 4 * p.β * N * p.ψ ∧
      0 < (p₁ - p₂) ^ 2 + 4 * p.β * N * p.ψ := by
  dsimp only
  refine ⟨by ring, ?_⟩
  have h1 : 0 ≤ (-(p.γ + p.ψ) - (p.δ - p.μ - p.lam)) ^ 2 := sq_nonneg _
  have h2 : 0 < 4 * p.β * N * p.ψ := by positivity
  linarith

private lemma isHurwitzStable_sfeInfectedSubmatrix_of_lt_one {p : Params} {N : ℝ}
    (hγψ : 0 < p.γ + p.ψ) (hδμlam : p.δ < p.μ + p.lam) (hR0 : basicReproNum p N < 1) :
    (sfeInfectedSubmatrix p N).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  have hden : 0 < (p.γ + p.ψ) * (p.μ + p.lam - p.δ) := mul_pos hγψ (sub_pos.mpr hδμlam)
  have hc_pos : 0 < (p.γ + p.ψ) * (p.μ + p.lam - p.δ) - p.β * p.ψ * N := by
    rw [basicReproNum_def, div_lt_one hden] at hR0
    linarith
  have hb_pos : 0 < (p.γ + p.ψ) + (p.μ + p.lam - p.δ) := add_pos hγψ (sub_pos.mpr hδμlam)
  rw [charpoly_sfeInfectedSubmatrix] at hz
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hz
  have hre : z.re ^ 2 - z.im ^ 2 +
      ((p.γ + p.ψ) + (p.μ + p.lam - p.δ)) * z.re +
      ((p.γ + p.ψ) * (p.μ + p.lam - p.δ) - p.β * p.ψ * N) = 0 := by
    have := congrArg Complex.re hz
    simp [sq, Complex.mul_re, Complex.add_re] at this
    linarith
  have him : (2 * z.re + ((p.γ + p.ψ) + (p.μ + p.lam - p.δ))) * z.im = 0 := by
    have := congrArg Complex.im hz
    simp [sq, Complex.mul_im, Complex.add_im] at this
    linarith
  rcases mul_eq_zero.mp him with h1 | h2
  · linarith
  · rw [h2] at hre
    nlinarith

/-- **Threshold equivalence for the infected submatrix (Theorem 3.3)**:
the $2 \times 2$ submatrix on $(V, A_s)$ is Hurwitz stable if and only if $\mathcal{R}_0 < 1$. -/
theorem isHurwitzStable_sfeInfectedSubmatrix_iff {p : Params} {N : ℝ}
    (_hβ : 0 < p.β) (_hψ : 0 < p.ψ) (_hN : 0 < N)
    (hγψ : 0 < p.γ + p.ψ) (hδμlam : p.δ < p.μ + p.lam) :
    (sfeInfectedSubmatrix p N).IsHurwitzStable ↔ basicReproNum p N < 1 := by
  refine ⟨fun hstab ↦ ?_, isHurwitzStable_sfeInfectedSubmatrix_of_lt_one hγψ hδμlam⟩
  by_contra hnot
  push Not at hnot
  have hden : 0 < (p.γ + p.ψ) * (p.μ + p.lam - p.δ) := mul_pos hγψ (sub_pos.mpr hδμlam)
  have hc_nonpos : (p.γ + p.ψ) * (p.μ + p.lam - p.δ) - p.β * p.ψ * N ≤ 0 := by
    rw [basicReproNum_def, one_le_div hden] at hnot
    linarith
  have hb_pos : 0 < (p.γ + p.ψ) + (p.μ + p.lam - p.δ) := add_pos hγψ (sub_pos.mpr hδμlam)
  let b : ℝ := (p.γ + p.ψ) + (p.μ + p.lam - p.δ)
  let c : ℝ := (p.γ + p.ψ) * (p.μ + p.lam - p.δ) - p.β * p.ψ * N
  let f : ℝ → ℝ := fun r ↦ r ^ 2 + b * r + c
  have hf0 : f 0 ≤ 0 := by simp [f, c, hc_nonpos]
  let r₁ : ℝ := -c + 1
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hfr₁ : 0 ≤ f r₁ := by
    dsimp [f, r₁]
    nlinarith [sq_nonneg c]
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ r₁)
    (by fun_prop : Continuous f).continuousOn ⟨hf0, hfr₁⟩
  have haeval : Polynomial.aeval (r : ℂ) (sfeInfectedSubmatrix p N).charpoly = 0 := by
    rw [charpoly_sfeInfectedSubmatrix]
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    have hcomplex : ((f r : ℝ) : ℂ) = 0 := by exact_mod_cast hfr
    simpa [f, b, c] using hcomplex
  have hlt := Matrix.isHurwitzStable_iff.mp hstab (r : ℂ) haeval
  simp only [Complex.ofReal_re] at hlt
  linarith [hr_mem.1]

/-- **Instability of the SFE for $\mathcal{R}_0 > 1$ (Theorem 3.3)**:
when $\mathcal{R}_0 > 1$, the infected submatrix possesses a strictly positive real eigenvalue. -/
theorem exists_pos_root_sfeInfectedSubmatrix_of_one_lt {p : Params} {N : ℝ}
    (hR0 : 1 < basicReproNum p N) (hδμlam : p.δ < p.μ + p.lam) (hγψ : 0 < p.γ + p.ψ) :
    ∃ r : ℝ, 0 < r ∧ Polynomial.aeval r (sfeInfectedSubmatrix p N).charpoly = 0 := by
  have hden : 0 < (p.γ + p.ψ) * (p.μ + p.lam - p.δ) := mul_pos hγψ (sub_pos.mpr hδμlam)
  have hc_neg : (p.γ + p.ψ) * (p.μ + p.lam - p.δ) - p.β * p.ψ * N < 0 := by
    rw [basicReproNum_def, one_lt_div hden] at hR0
    linarith
  have hb_pos : 0 < (p.γ + p.ψ) + (p.μ + p.lam - p.δ) := add_pos hγψ (sub_pos.mpr hδμlam)
  let b : ℝ := (p.γ + p.ψ) + (p.μ + p.lam - p.δ)
  let c : ℝ := (p.γ + p.ψ) * (p.μ + p.lam - p.δ) - p.β * p.ψ * N
  let f : ℝ → ℝ := fun r ↦ r ^ 2 + b * r + c
  have hf0 : f 0 < 0 := by simp [f, c, hc_neg]
  let r₁ : ℝ := -c + 1
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hfr₁ : 0 < f r₁ := by
    dsimp [f, r₁]
    nlinarith [sq_nonneg c]
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ r₁)
    (by fun_prop : Continuous f).continuousOn ⟨hf0.le, hfr₁.le⟩
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr_mem.1 ?_
    intro h0
    rw [← h0] at hfr
    linarith
  refine ⟨r, hr_pos, ?_⟩
  rw [charpoly_sfeInfectedSubmatrix]
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  simpa [f, b, c] using hfr

/-- **Local exponential stability of the $(V, R, A_s)$ subsystem at the SFE (Theorem 3.3)**:
when $\sigma > 0$, $\delta < \mu + \lambda$, $\gamma + \psi > 0$, and $\mathcal{R}_0 < 1$,
solutions of the reduced $(V, R, A_s)$ subsystem starting sufficiently close to $0$ decay
exponentially to $0$. -/
theorem exists_localExpDecay_infectedRecovered_sfe {p : Params} {N : ℝ}
    (hσ : 0 < p.σ) (hδμlam : p.δ < p.μ + p.lam) (hγψ : 0 < p.γ + p.ψ)
    (hR0 : basicReproNum p N < 1) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → Fin 3 → ℝ, ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y
            ![rhs p ![N, y t 0, y t 1, y t 2, 0] 1,
              rhs p ![N, y t 0, y t 1, y t 2, 0] 2,
              rhs p ![N, y t 0, y t 1, y t 2, 0] 3]
            (Set.Ici 0) t) →
        ‖y 0 - 0‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖y t - 0‖ ≤ K * Real.exp (-α * t) * ‖y 0 - 0‖ := by
  let Jsub : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(p.γ + p.ψ)
      | 0, 2 => p.β * N
      | 1, 0 => p.γ
      | 1, 1 => -p.σ
      | 2, 0 => p.ψ
      | 2, 2 => p.δ - p.μ - p.lam
      | _, _ => 0
  let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap Jsub.mulVecLin
  have hsub_eq :
      (fun y : Fin 3 → ℝ ↦
        ![rhs p ![N, y 0, y 1, y 2, 0] 1,
          rhs p ![N, y 0, y 1, y 2, 0] 2,
          rhs p ![N, y 0, y 1, y 2, 0] 3]) = A := by
    ext y i
    fin_cases i <;>
      simp [A, Jsub, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hf0 :
      (![rhs p ![N, (0 : Fin 3 → ℝ) 0, (0 : Fin 3 → ℝ) 1, (0 : Fin 3 → ℝ) 2, 0] 1,
        rhs p ![N, (0 : Fin 3 → ℝ) 0, (0 : Fin 3 → ℝ) 1, (0 : Fin 3 → ℝ) 2, 0] 2,
        rhs p ![N, (0 : Fin 3 → ℝ) 0, (0 : Fin 3 → ℝ) 1, (0 : Fin 3 → ℝ) 2, 0] 3] :
        Fin 3 → ℝ) = 0 := by
    rw [congrFun hsub_eq 0, map_zero]
  have hfderiv : HasFDerivAt
      (fun y : Fin 3 → ℝ ↦
        ![rhs p ![N, y 0, y 1, y 2, 0] 1,
          rhs p ![N, y 0, y 1, y 2, 0] 2,
          rhs p ![N, y 0, y 1, y 2, 0] 3]) A 0 := by
    rw [hsub_eq]
    exact A.hasFDerivAt
  have hchar : Jsub.charpoly =
      (Polynomial.X + Polynomial.C p.σ) * (sfeInfectedSubmatrix p N).charpoly := by
    rw [Matrix.charpoly, Matrix.det_succ_column _ (1 : Fin 3), Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.charmatrix_apply, Matrix.diagonal_apply, Jsub,
      Matrix.of_apply, Fin.val_one]
    simp [Matrix.det_fin_two, Matrix.charpoly, Matrix.submatrix_apply]
  have hinf := isHurwitzStable_sfeInfectedSubmatrix_of_lt_one hγψ hδμlam hR0
  have hJsub : Jsub.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    rw [hchar] at hz
    simp only [map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero] at hz
    rcases hz with h1 | h2
    · have hre := congrArg Complex.re h1
      simp at hre
      linarith
    · exact Matrix.isHurwitzStable_iff.mp hinf z h2
  have hA : A.IsHurwitzStable :=
    (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff Jsub).mpr hJsub
  exact ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hA

end Papers.arxiv_2508_19817
