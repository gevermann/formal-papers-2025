module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binqiang Xie, Yueyang Feng, Ying Zhang,
   "The stability of current vortex sheets with transverse magnetic field", arXiv:2504.18303,
   https://arxiv.org/abs/2504.18303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18303.FrontSymbolBounds
public import Papers.arxiv_2504_18303.HalfSpaceBochner

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# Pseudo-Differential Front Estimates and Well-Posedness

This module formalizes Section 6 and the main linear stability result (Theorem 2.2) of Binqiang
Xie, Yueyang Feng, and Ying Zhang, *"The stability of current vortex sheets with transverse
magnetic field"*, `arXiv:2504.18303v1`, in Lean under standard Lean axioms.

Given a stationary rectilinear current-vortex sheet configuration `cfg : RectilinearConfig` in the
supersonic magneto-acoustic regime $\sqrt{2} < M_B$, we establish the boundedness, Kreiss-type a
priori estimate, and unique solvability of the second-order pseudo-differential front symbol
equation $\Sigma(\tau, \eta)\,\hat{\tilde{f}} = \hat{\tilde{g}}$ on the exponentially weighted
tangential Sobolev spaces $H^s_\gamma(\mathbb{R}^2)$, prove the global combined resolvent-symbol
multiplier bound, deduce existence, uniqueness, and the $\gamma^3$-weighted energy estimate for
the inhomogeneous front equation driven by half-space data
$\mathcal{K}^\pm \in L^2(\mathbb{R}^\pm; H^s_\gamma(\mathbb{R}^2))$, and exhibit a concrete
polytropic supersonic witness with nonzero transverse magnetic field whose unique front solution is
strictly nonzero.

## Main declarations

- **Laplace–Fourier frequency and pseudo-differential front operator**:
  `laplaceFreq`, `SolvesFrontSymbolEq`, `solvesFrontSymbolEq_iff_rawFrontSymbol`,
  `frontSymbolOp`, `solvesFrontSymbolEq_frontSymbolOp`, `exists_frontSymbol_upper_sobolev_bound`.
- **Kreiss–Lopatinskii a priori estimate and unique symbol inversion**:
  `frontSymbol_apriori_estimate_s_add_one`, `frontSymbol_apriori_estimate`,
  `existsUnique_solvesFrontSymbolEq`, `existsUnique_solution_solvesFrontSymbolEq`.
- **Boundary ratio singularity, Euler lower-bound counterexample, and combined resolvent bound**:
  `not_exists_muMinus_div_sum_bound_on_Xi`, `exists_supersonic_re_muPlus_lt_euler_bound`,
  `exists_combined_resolvent_frontSymbol_bound`.
- **Inhomogeneous front forcing and well-posedness**:
  `frontForcingW`, `SolvesRepairedFrontEq`, `SolvesPrintedFrontEq`,
  `solvesPrintedFrontEq_iff_repaired_smul`, `front_wellPosedness`, `printed_front_wellPosedness`.
- **Joint intended-domain non-vacuity witness**:
  `exists_supersonic_transverseMHD_wellPosedness_witness`.

## Source correspondence

All references are to `main.tex` (`arXiv:2504.18303v1`):
- Section 2, Theorem 2.2 (`(3.9*)`, `(3.10*)`, `(3.13*)`, lines 683–701) and Section 3 (`(3.16)`,
  `(3.155)`, lines 943–952): `frontForcingW`, `SolvesRepairedFrontEq`, `SolvesPrintedFrontEq`,
  `front_wellPosedness`, `printed_front_wellPosedness`.
- Section 6, Lemma 6.1 (`(6.1)`, lines 1237–1258): `SolvesFrontSymbolEq`, `frontSymbolOp`,
  `exists_frontSymbol_upper_sobolev_bound`.
- Section 6, Theorem 6.2 (`(6.2)`, lines 1260–1294): `frontSymbol_apriori_estimate`.
- Section 6, Theorem 6.3 (lines 1298–1304): `existsUnique_solvesFrontSymbolEq`.
- Section 6, Proof of Theorem 2.2 (lines 1307–1344): `not_exists_muMinus_div_sum_bound_on_Xi`,
  `exists_supersonic_re_muPlus_lt_euler_bound`, `exists_combined_resolvent_frontSymbol_bound`,
  `front_wellPosedness`.

## Formalization Notes

- In `arXiv:2504.18303v1`, Section 6 (lines 1309–1342) first applies Theorem 6.3 to
  $\Sigma \hat{f} = \hat{g}$ and then applies Plancherel and Cauchy–Schwarz directly to $g_1$
  without dividing by $\Sigma$, asserting $|\mu^- / (\mu^+ + \mu^-)|^2 \le C$ for all
  $(\tau, \eta) \in \Xi$ (line 1331). When $M_B > \sqrt{2}$ and $\eta \neq 0$, Lemma 4.2 gives
  $\mu^+(0, \eta) + \mu^-(0, \eta) = 0$ while $\mu^-(0, \eta) \neq 0$, so
  $|\mu^- / (\mu^+ + \mu^-)| \to +\infty$ along $\tau_n = i / (n + 1)$, $\eta = 1$
  (`not_exists_muMinus_div_sum_bound_on_Xi`). Because $\Sigma(0, \eta) =
  ((\dot{v}_1^+)^2 - 2\bar{C}_B^2)\eta^2 \neq 0$ is elliptic on $\{\tau = 0, \eta \neq 0\}$ and its
  zeros $\tau = \pm i X_1 \eta$ are disjoint from $\{\tau = 0\}$ on $\Xi_1$, the combined
  resolvent-symbol multipliers $\mu^\mp / ((\mu^+ + \mu^-)\Sigma)$ satisfy the global sharp bound
  $\le C / (\gamma \Lambda(\tau, \eta))$ on $\Xi \cap \{\mathrm{Re}\,\tau > 0\}$
  (`exists_combined_resolvent_frontSymbol_bound`), yielding Theorem 2.2 (`front_wellPosedness`).
- Section 6 (lines 1333–1336) also claims $\mathrm{Re}\,\mu^+ \ge \gamma / (\sqrt{2}\,c)$,
  which fails whenever $\bar{C}_B > \sqrt{2}\,c$: on `ofPolytropic 2 1 4 2 2` ($c^2 = 2$,
  $\bar{C}_B^2 = 6$, $\sqrt{2} < M_B$) at $(\tau, \eta) = (1, 0) \in \Xi$, we have
  $\mathrm{Re}\,\mu^+(1, 0) = 1 / \sqrt{6} < 1 / 2 = \gamma / (\sqrt{2}\,c)$
  (`exists_supersonic_re_muPlus_lt_euler_bound`). `front_wellPosedness` uses the valid bound
  $\gamma / \bar{C}_B \le \mathrm{Re}\,\mu^+$ (`re_div_le_re_muPlus`).
- Equations `(3.9*)` (line 684) and `(3.155)` (line 950) omit the factor $\bar{C}_B^2$ in front of
  $\frac{\mu^+ \mu^-}{\mu^+ + \mu^-} W$, whereas Section 6 (line 1319, modulo a copy-paste
  repetition of $\hat{g}_1$ in the display for $\hat{g}_2$) uses the $\bar{C}_B^2$-cancelled
  integrals $\hat{g}_1 - \hat{g}_2$. We formalize Theorem 2.2 for both `SolvesRepairedFrontEq`
  (`front_wellPosedness`) and `SolvesPrintedFrontEq` (`printed_front_wellPosedness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_18303

open Complex Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### 1. Laplace–Fourier Frequency and Pseudo-Differential Front Operator -/

/-- Complex Laplace–Fourier time frequency $\tau = \gamma + i \xi_0$ associated with damping
parameter $\gamma \in \mathbb{R}$ and tangential frequency $\xi = (\delta, \eta) \in \mathbb{R}^2$.
-/
def laplaceFreq (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (γ : ℂ) + I * (ξ 0 : ℂ)

/-- Definitional unfolding of `laplaceFreq`. -/
theorem laplaceFreq_def (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    laplaceFreq γ ξ = (γ : ℂ) + I * (ξ 0 : ℂ) := by
  unfold laplaceFreq; rfl

@[simp, grind =]
theorem re_laplaceFreq (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (laplaceFreq γ ξ).re = γ := by
  rw [laplaceFreq_def]; simp

@[simp, grind =]
theorem im_laplaceFreq (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (laplaceFreq γ ξ).im = ξ 0 := by
  rw [laplaceFreq_def]; simp

/-- Nonvanishing of `laplaceFreq γ ξ` when `0 < γ`. -/
theorem laplaceFreq_ne_zero {γ : ℝ} (hγ : 0 < γ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    laplaceFreq γ ξ ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [re_laplaceFreq, Complex.zero_re] at hre
  linarith

/-- Membership `(laplaceFreq γ ξ, ξ 1) ∈ Xi` for every `ξ` whenever `0 < γ`. -/
theorem laplaceFreq_mem_Xi {γ : ℝ} (hγ : 0 < γ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (laplaceFreq γ ξ, ξ 1) ∈ Xi := by
  rw [mem_Xi, re_laplaceFreq]
  exact ⟨hγ.le, fun h ↦ laplaceFreq_ne_zero hγ ξ (Prod.mk.inj h).1⟩

/-- Norm-squared identity `‖laplaceFreq γ ξ‖ ^ 2 + ξ 1 ^ 2 = freqWeightSq γ ξ`. -/
theorem norm_laplaceFreq_sq_add_sq (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖laplaceFreq γ ξ‖ ^ 2 + ξ 1 ^ 2 = freqWeightSq γ ξ := by
  rw [laplaceFreq_def, ← freqWeightSq_eq_complex_norm_sq_add_sq]

/-- Radius identity `Real.sqrt (‖laplaceFreq γ ξ‖ ^ 2 + ξ 1 ^ 2) = freqWeight γ ξ`. -/
theorem sqrt_norm_laplaceFreq_sq_add_sq (γ : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (‖laplaceFreq γ ξ‖ ^ 2 + ξ 1 ^ 2) = freqWeight γ ξ := by
  rw [norm_laplaceFreq_sq_add_sq, ← freqWeight_def]

/-- Continuity of `ξ ↦ laplaceFreq γ ξ`. -/
@[fun_prop]
theorem continuous_laplaceFreq (γ : ℝ) : Continuous (laplaceFreq γ) := by
  unfold laplaceFreq
  have hp : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ξ 0 : ℂ) :=
    Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  exact continuous_const.add (continuous_const.mul hp)

/-- Continuity of `ξ ↦ muPlus cfg (laplaceFreq γ ξ) (ξ 1)` when `0 < γ`. -/
@[fun_prop]
theorem continuous_muPlus_laplaceFreq (cfg : RectilinearConfig) {γ : ℝ} (hγ : 0 < γ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ muPlus cfg (laplaceFreq γ ξ) (ξ 1) := by
  let emb : EuclideanSpace ℝ (Fin 2) → ℂ × ℝ := fun ξ ↦ (laplaceFreq γ ξ, ξ 1)
  have hemb : Continuous emb :=
    (continuous_laplaceFreq γ).prodMk (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact continuousOn_univ.mp
    ((continuousOn_muPlus cfg).comp hemb.continuousOn fun ξ _ ↦ laplaceFreq_mem_Xi hγ ξ)

/-- Continuity of `ξ ↦ muMinus cfg (laplaceFreq γ ξ) (ξ 1)` when `0 < γ`. -/
@[fun_prop]
theorem continuous_muMinus_laplaceFreq (cfg : RectilinearConfig) {γ : ℝ} (hγ : 0 < γ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ muMinus cfg (laplaceFreq γ ξ) (ξ 1) := by
  let emb : EuclideanSpace ℝ (Fin 2) → ℂ × ℝ := fun ξ ↦ (laplaceFreq γ ξ, ξ 1)
  have hemb : Continuous emb :=
    (continuous_laplaceFreq γ).prodMk (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact continuousOn_univ.mp
    ((continuousOn_muMinus cfg).comp hemb.continuousOn fun ξ _ ↦ laplaceFreq_mem_Xi hγ ξ)

/-- Continuity of `ξ ↦ frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)` when `0 < γ`. -/
@[fun_prop]
theorem continuous_frontSymbol_laplaceFreq (cfg : RectilinearConfig) {γ : ℝ} (hγ : 0 < γ) :
    Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) := by
  let emb : EuclideanSpace ℝ (Fin 2) → ℂ × ℝ := fun ξ ↦ (laplaceFreq γ ξ, ξ 1)
  have hemb : Continuous emb :=
    (continuous_laplaceFreq γ).prodMk (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact continuousOn_univ.mp
    ((continuousOn_frontSymbol cfg).comp hemb.continuousOn fun ξ _ ↦ laplaceFreq_mem_Xi hγ ξ)

/-- Frequency-space pseudo-differential front symbol equation
$\Sigma(\tau, \eta)\,\hat{\tilde{f}}(\xi) = \hat{\tilde{g}}(\xi)$ a.e. on $\mathbb{R}^2$, where
$\tau = \gamma + i \xi_0$ and $\eta = \xi_1$. -/
def SolvesFrontSymbolEq (cfg : RectilinearConfig) {s₁ s₂ γ : ℝ}
    (f : WeightedSobolevSpace s₁ γ) (g : WeightedSobolevSpace s₂ γ) : Prop :=
  dampedFourier g =ᵐ[volume]
    fun ξ ↦ frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ

/-- Definitional unfolding of `SolvesFrontSymbolEq`. -/
theorem SolvesFrontSymbolEq_def (cfg : RectilinearConfig) {s₁ s₂ γ : ℝ}
    (f : WeightedSobolevSpace s₁ γ) (g : WeightedSobolevSpace s₂ γ) :
    SolvesFrontSymbolEq cfg f g =
      (dampedFourier g =ᵐ[volume]
        fun ξ ↦ frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ) := by
  unfold SolvesFrontSymbolEq; rfl

@[simp, grind =]
theorem solvesFrontSymbolEq_iff (cfg : RectilinearConfig) {s₁ s₂ γ : ℝ}
    (f : WeightedSobolevSpace s₁ γ) (g : WeightedSobolevSpace s₂ γ) :
    SolvesFrontSymbolEq cfg f g ↔
      dampedFourier g =ᵐ[volume]
        fun ξ ↦ frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ := by
  rw [SolvesFrontSymbolEq_def]

/-- For `0 < γ`, `SolvesFrontSymbolEq` coincides identically with the unsimplified symbol
equation using `rawFrontSymbol`, since `muPlus + muMinus` never vanishes on `0 < Re τ`. -/
theorem solvesFrontSymbolEq_iff_rawFrontSymbol (cfg : RectilinearConfig) {s₁ s₂ γ : ℝ}
    (hγ : 0 < γ) (f : WeightedSobolevSpace s₁ γ) (g : WeightedSobolevSpace s₂ γ) :
    SolvesFrontSymbolEq cfg f g ↔
      dampedFourier g =ᵐ[volume]
        fun ξ ↦ rawFrontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ := by
  rw [solvesFrontSymbolEq_iff]
  have hEq : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ) =
      fun ξ ↦ rawFrontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ := by
    ext ξ
    have hre : 0 < (laplaceFreq γ ξ).re := by simpa using hγ
    rw [rawFrontSymbol_eq_frontSymbol_of_re_pos cfg (ξ 1) hre]
  rw [hEq]

/-- Compatibility of `SolvesFrontSymbolEq` with `weightedSobolevInclusion` in the first argument. -/
theorem solvesFrontSymbolEq_inclusion_left (cfg : RectilinearConfig) {s₁ s₁' s₂ γ : ℝ}
    [Fact (0 < γ)] (hs : s₁' ≤ s₁) (f : WeightedSobolevSpace s₁ γ)
    (g : WeightedSobolevSpace s₂ γ) :
    SolvesFrontSymbolEq cfg (weightedSobolevInclusion hs f) g ↔
      SolvesFrontSymbolEq cfg f g := by
  simp only [solvesFrontSymbolEq_iff]
  have hae : (fun ξ ↦ frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) *
      dampedFourier (weightedSobolevInclusion hs f) ξ) =ᵐ[volume]
      fun ξ ↦ frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ :=
    (dampedFourier_weightedSobolevInclusion_ae hs f).mono fun ξ hξ ↦ by dsimp only; rw [hξ]
  exact ⟨fun h ↦ h.trans hae, fun h ↦ h.trans hae.symm⟩

private def frontSymbolUpperConst (cfg : RectilinearConfig) : ℝ :=
  (exists_frontSymbol_upper_bound_Xi cfg).choose

private lemma frontSymbolUpperConst_pos (cfg : RectilinearConfig) :
    0 < frontSymbolUpperConst cfg :=
  (exists_frontSymbol_upper_bound_Xi cfg).choose_spec.1

private lemma norm_frontSymbol_laplaceFreq_le (cfg : RectilinearConfig) {γ : ℝ} (hγ : 0 < γ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)‖ ≤
      frontSymbolUpperConst cfg * freqWeight γ ξ ^ 2 := by
  have hb := (exists_frontSymbol_upper_bound_Xi cfg).choose_spec.2
    (laplaceFreq γ ξ) (ξ 1) (laplaceFreq_mem_Xi hγ ξ)
  rwa [norm_laplaceFreq_sq_add_sq, ← sq_freqWeight] at hb

private lemma frontSymbolOp_memLp_and_bound (cfg : RectilinearConfig) (s γ : ℝ)
    [hγ : Fact (0 < γ)] (f : WeightedSobolevSpace (s + 2) γ) :
    ∃ hF : MemLp (fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s : ℝ) : ℂ) *
        (frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ)) 2 volume,
      ‖ofDampedFourier s γ
        (fun ξ ↦ frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ) hF‖ ≤
        frontSymbolUpperConst cfg * ‖f‖ := by
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ) volume :=
    ((continuous_frontSymbol_laplaceFreq cfg hγ.out).measurable.mul
      (measurable_dampedFourier f)).aestronglyMeasurable
  refine memLp_and_norm_ofDampedFourier_le_of_ae_bound f hmeas (.of_forall fun ξ ↦ ?_)
  have hsym := norm_frontSymbol_laplaceFreq_le cfg hγ.out ξ
  have hw_nn : 0 ≤ freqWeight γ ξ ^ s := Real.rpow_nonneg (freqWeight_nonneg γ ξ) s
  have hsplit : freqWeight γ ξ ^ (s + 2) = freqWeight γ ξ ^ s * freqWeight γ ξ ^ 2 := by
    rw [freqWeight_rpow_add hγ.out s 2 ξ, Real.rpow_two]
  rw [norm_mul, hsplit]
  calc freqWeight γ ξ ^ s * (‖frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)‖ * ‖dampedFourier f ξ‖)
      = (freqWeight γ ξ ^ s * ‖dampedFourier f ξ‖) *
          ‖frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)‖ := by ring
    _ ≤ (freqWeight γ ξ ^ s * ‖dampedFourier f ξ‖) *
          (frontSymbolUpperConst cfg * freqWeight γ ξ ^ 2) :=
        mul_le_mul_of_nonneg_left hsym (mul_nonneg hw_nn (norm_nonneg _))
    _ = frontSymbolUpperConst cfg *
          (freqWeight γ ξ ^ s * freqWeight γ ξ ^ 2 * ‖dampedFourier f ξ‖) := by ring

private def frontSymbolOpFun (cfg : RectilinearConfig) (s γ : ℝ) [Fact (0 < γ)]
    (f : WeightedSobolevSpace (s + 2) γ) : WeightedSobolevSpace s γ :=
  ofDampedFourier s γ
    (fun ξ ↦ frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ)
    (frontSymbolOp_memLp_and_bound cfg s γ f).choose

private lemma dampedFourier_frontSymbolOpFun_ae (cfg : RectilinearConfig) (s γ : ℝ)
    [Fact (0 < γ)] (f : WeightedSobolevSpace (s + 2) γ) :
    dampedFourier (frontSymbolOpFun cfg s γ f) =ᵐ[volume]
      fun ξ ↦ frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ :=
  dampedFourier_ofDampedFourier_ae s γ _ (frontSymbolOp_memLp_and_bound cfg s γ f).choose

/-- Continuous linear pseudo-differential front operator
$H^{s+2}_\gamma(\mathbb{R}^2) \to H^s_\gamma(\mathbb{R}^2)$ acting on damped Fourier transforms by
multiplication with $\Sigma(\gamma + i \xi_0, \xi_1)$. -/
def frontSymbolOp (cfg : RectilinearConfig) (s γ : ℝ) [Fact (0 < γ)] :
    WeightedSobolevSpace (s + 2) γ →L[ℂ] WeightedSobolevSpace s γ :=
  LinearMap.mkContinuous
    { toFun := frontSymbolOpFun cfg s γ
      map_add' f₁ f₂ := by
        apply eq_of_dampedFourier_ae_eq
        filter_upwards [dampedFourier_frontSymbolOpFun_ae cfg s γ (f₁ + f₂),
          dampedFourier_add_ae (frontSymbolOpFun cfg s γ f₁) (frontSymbolOpFun cfg s γ f₂),
          dampedFourier_frontSymbolOpFun_ae cfg s γ f₁,
          dampedFourier_frontSymbolOpFun_ae cfg s γ f₂,
          dampedFourier_add_ae f₁ f₂] with ξ h12 hadd h1 h2 hfadd
        rw [h12, hadd, Pi.add_apply, h1, h2, hfadd, Pi.add_apply, mul_add]
      map_smul' c f := by
        apply eq_of_dampedFourier_ae_eq
        filter_upwards [dampedFourier_frontSymbolOpFun_ae cfg s γ (c • f),
          dampedFourier_smul_ae c (frontSymbolOpFun cfg s γ f),
          dampedFourier_frontSymbolOpFun_ae cfg s γ f,
          dampedFourier_smul_ae c f] with ξ hcf hcsmul hf hsmul
        rw [RingHom.id_apply, hcf, hcsmul, Pi.smul_apply, hf, hsmul, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
        ring }
    (frontSymbolUpperConst cfg)
    (fun f ↦ (frontSymbolOp_memLp_and_bound cfg s γ f).choose_spec)

/-- Almost-everywhere Fourier multiplier action of `frontSymbolOp`. -/
theorem dampedFourier_frontSymbolOp_ae (cfg : RectilinearConfig) (s γ : ℝ) [Fact (0 < γ)]
    (f : WeightedSobolevSpace (s + 2) γ) :
    dampedFourier (frontSymbolOp cfg s γ f) =ᵐ[volume]
      fun ξ ↦ frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ :=
  dampedFourier_frontSymbolOpFun_ae cfg s γ f

/-- For every `f : WeightedSobolevSpace (s + 2) γ`, `frontSymbolOp cfg s γ f` solves the
front symbol equation. -/
theorem solvesFrontSymbolEq_frontSymbolOp (cfg : RectilinearConfig) (s γ : ℝ) [Fact (0 < γ)]
    (f : WeightedSobolevSpace (s + 2) γ) :
    SolvesFrontSymbolEq cfg f (frontSymbolOp cfg s γ f) := by
  rw [solvesFrontSymbolEq_iff]
  exact dampedFourier_frontSymbolOp_ae cfg s γ f

/-- Uniqueness of the image `g : WeightedSobolevSpace s γ` solving `SolvesFrontSymbolEq cfg f g`
for a given `f : WeightedSobolevSpace (s + 2) γ`. -/
theorem eq_frontSymbolOp_of_solvesFrontSymbolEq {cfg : RectilinearConfig} {s γ : ℝ}
    [Fact (0 < γ)] {f : WeightedSobolevSpace (s + 2) γ} {g : WeightedSobolevSpace s γ}
    (h : SolvesFrontSymbolEq cfg f g) :
    g = frontSymbolOp cfg s γ f :=
  eq_of_dampedFourier_ae_eq
    ((solvesFrontSymbolEq_iff cfg f g).mp h |>.trans
      (dampedFourier_frontSymbolOp_ae cfg s γ f).symm)

/-! ### 2. Sobolev Upper Bound for the Front Operator -/

/-- Uniform $H^{s+2}_\gamma \to H^s_\gamma$ boundedness of the pseudo-differential front symbol
operator with constant $C > 0$ depending only on `cfg` (independent of $s$, $\gamma \ge 1$, and
$f$). -/
theorem exists_frontSymbol_upper_sobolev_bound (cfg : RectilinearConfig) :
    ∃ C > (0 : ℝ), ∀ (s γ : ℝ) [Fact (1 ≤ γ)] (f : WeightedSobolevSpace (s + 2) γ),
      (∃! g : WeightedSobolevSpace s γ, SolvesFrontSymbolEq cfg f g) ∧
      (∀ g : WeightedSobolevSpace s γ, SolvesFrontSymbolEq cfg f g → ‖g‖ ≤ C * ‖f‖) ∧
      ‖frontSymbolOp cfg s γ f‖ ≤ C * ‖f‖ := by
  refine ⟨frontSymbolUpperConst cfg, frontSymbolUpperConst_pos cfg, fun s γ _ f ↦ ?_⟩
  have hop : ‖frontSymbolOp cfg s γ f‖ ≤ frontSymbolUpperConst cfg * ‖f‖ :=
    (frontSymbolOp_memLp_and_bound cfg s γ f).choose_spec
  refine ⟨⟨frontSymbolOp cfg s γ f, solvesFrontSymbolEq_frontSymbolOp cfg s γ f,
      fun g hg ↦ eq_frontSymbolOp_of_solvesFrontSymbolEq hg⟩,
    fun g hg ↦ ?_, hop⟩
  rwa [eq_frontSymbolOp_of_solvesFrontSymbolEq hg]

/-! ### 3. Supersonic Kreiss–Lopatinskii A Priori Estimate and Symbol Inversion -/

private lemma kreiss_laplaceFreq_bound {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ c > (0 : ℝ), ∀ {γ : ℝ}, 0 < γ → ∀ ξ : EuclideanSpace ℝ (Fin 2),
      c * γ * freqWeight γ ξ ≤ ‖frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)‖ := by
  obtain ⟨c, hc, hbound⟩ := exists_frontSymbol_kreiss_bound_Xi hmach
  refine ⟨c, hc, fun {γ} hγ ξ ↦ ?_⟩
  have h := hbound (laplaceFreq γ ξ) (ξ 1) (laplaceFreq_mem_Xi hγ ξ)
  rwa [re_laplaceFreq, sqrt_norm_laplaceFreq_sq_add_sq] at h

private lemma frontSymbol_laplaceFreq_ne_zero {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) {γ : ℝ} (hγ : 0 < γ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) ≠ 0 := by
  obtain ⟨c, hc, hbound⟩ := kreiss_laplaceFreq_bound hmach
  have hpos : 0 < ‖frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)‖ :=
    lt_of_lt_of_le (mul_pos (mul_pos hc hγ) (freqWeight_pos hγ ξ)) (hbound hγ ξ)
  exact norm_pos_iff.mp hpos

/-- Supersonic Kreiss–Lopatinskii a priori estimate $\gamma \|f\|_{H^{s+1}_\gamma} \le
C \|g\|_{H^s_\gamma}$ for any $f \in H^{s+1}_\gamma(\mathbb{R}^2)$ and
$g \in H^s_\gamma(\mathbb{R}^2)$ satisfying `SolvesFrontSymbolEq cfg f g`. -/
theorem frontSymbol_apriori_estimate_s_add_one {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ C > (0 : ℝ), ∀ (s γ : ℝ) [Fact (1 ≤ γ)]
      (f : WeightedSobolevSpace (s + 1) γ) (g : WeightedSobolevSpace s γ),
      SolvesFrontSymbolEq cfg f g → γ * ‖f‖ ≤ C * ‖g‖ := by
  obtain ⟨c, hc, hkreiss⟩ := kreiss_laplaceFreq_bound hmach
  refine ⟨c⁻¹, inv_pos.mpr hc, fun s γ _ f g hsol ↦ ?_⟩
  have hγ : 0 < γ := (Fact.out : 0 < γ)
  have hcγ_pos : 0 < c * γ := mul_pos hc hγ
  have hle : ‖f‖ ≤ (c * γ)⁻¹ * ‖g‖ := by
    rw [← norm_weightedFourierIso (s + 1) γ f, ← norm_weightedFourierIso s γ g]
    refine MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [coeFn_weightedFourierIso (s + 1) γ f, coeFn_weightedFourierIso s γ g,
      (solvesFrontSymbolEq_iff cfg f g).mp hsol] with ξ hf hg hfg
    have hp1 : 0 ≤ (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ (s + 1) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _)
    have hp0 : 0 ≤ (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _)
    rw [hf, hg, hfg, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hp1, Real.norm_of_nonneg hp0,
      freqWeight_rpow_add hγ s 1 ξ, Real.rpow_one]
    have hk := hkreiss hγ ξ
    have hmul : c * γ *
        ((2 * Real.pi)⁻¹ * (freqWeight γ ξ ^ s * freqWeight γ ξ) * ‖dampedFourier f ξ‖) ≤
        (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s *
          (‖frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)‖ * ‖dampedFourier f ξ‖) := by
      calc c * γ *
            ((2 * Real.pi)⁻¹ * (freqWeight γ ξ ^ s * freqWeight γ ξ) * ‖dampedFourier f ξ‖)
          = ((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s * ‖dampedFourier f ξ‖) *
              (c * γ * freqWeight γ ξ) := by ring
        _ ≤ ((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s * ‖dampedFourier f ξ‖) *
              ‖frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)‖ :=
            mul_le_mul_of_nonneg_left hk (mul_nonneg hp0 (norm_nonneg _))
        _ = (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ s *
              (‖frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)‖ * ‖dampedFourier f ξ‖) := by ring
    exact (le_inv_mul_iff₀ hcγ_pos).mpr hmul
  calc γ * ‖f‖
      ≤ γ * ((c * γ)⁻¹ * ‖g‖) := mul_le_mul_of_nonneg_left hle hγ.le
    _ = c⁻¹ * ‖g‖ := by field_simp [hc.ne', hγ.ne']

/-- Supersonic Kreiss–Lopatinskii a priori estimate $\gamma \|f\|_{H^{s+1}_\gamma} \le
C \|g\|_{H^s_\gamma}$ for $f \in H^{s+2}_\gamma(\mathbb{R}^2)$ and
$g \in H^s_\gamma(\mathbb{R}^2)$ solving `SolvesFrontSymbolEq cfg f g`, with $C > 0$ depending
only on `cfg`. -/
theorem frontSymbol_apriori_estimate {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ C > (0 : ℝ), ∀ (s γ : ℝ) [Fact (1 ≤ γ)]
      (f : WeightedSobolevSpace (s + 2) γ) (g : WeightedSobolevSpace s γ),
      SolvesFrontSymbolEq cfg f g →
        γ * ‖weightedSobolevInclusion (by linarith : s + 1 ≤ s + 2) f‖ ≤ C * ‖g‖ := by
  obtain ⟨C, hC, hap⟩ := frontSymbol_apriori_estimate_s_add_one hmach
  refine ⟨C, hC, fun s γ _ f g hsol ↦ hap s γ _ g ?_⟩
  exact (solvesFrontSymbolEq_inclusion_left cfg (by linarith : s + 1 ≤ s + 2) f g).mpr hsol

/-- Unique solvability of the pseudo-differential front symbol equation
$\Sigma(\tau, \eta)\,\hat{\tilde{f}} = \hat{\tilde{g}}$ in $H^{s+1}_\gamma(\mathbb{R}^2)$ for
every $g \in H^s_\gamma(\mathbb{R}^2)$ in the supersonic regime $\sqrt{2} < M_B$, together with
the uniform Kreiss estimate $\gamma \|f\|_{H^{s+1}_\gamma} \le C \|g\|_{H^s_\gamma}$. -/
theorem existsUnique_solvesFrontSymbolEq {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ C > (0 : ℝ), ∀ (s γ : ℝ) [Fact (1 ≤ γ)] (g : WeightedSobolevSpace s γ),
      ∃ f : WeightedSobolevSpace (s + 1) γ,
        SolvesFrontSymbolEq cfg f g ∧
        γ * ‖f‖ ≤ C * ‖g‖ ∧
        ∀ f' : WeightedSobolevSpace (s + 1) γ, SolvesFrontSymbolEq cfg f' g → f' = f := by
  obtain ⟨c, hc, hkreiss⟩ := kreiss_laplaceFreq_bound hmach
  refine ⟨c⁻¹, inv_pos.mpr hc, fun s γ _ g ↦ ?_⟩
  have hγ : 0 < γ := (Fact.out : 0 < γ)
  have hcγ_pos : 0 < c * γ := mul_pos hc hγ
  let F : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun ξ ↦ dampedFourier g ξ / frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)
  have hF_meas : AEStronglyMeasurable F volume :=
    ((measurable_dampedFourier g).div
      (continuous_frontSymbol_laplaceFreq cfg hγ).measurable).aestronglyMeasurable
  obtain ⟨hF, hnorm⟩ :=
    memLp_and_norm_ofDampedFourier_le_of_ae_bound (s₂ := s + 1) (C := (c * γ)⁻¹) g hF_meas
      (.of_forall fun ξ ↦ by
        dsimp only [F]
        have hk := hkreiss hγ ξ
        have hfw_pos : 0 < freqWeight γ ξ := freqWeight_pos hγ ξ
        have hden_pos : 0 < c * γ * freqWeight γ ξ := mul_pos hcγ_pos hfw_pos
        have hsym_pos : 0 < ‖frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)‖ := lt_of_lt_of_le hden_pos hk
        have hdiv : ‖dampedFourier g ξ‖ / ‖frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)‖ ≤
            ‖dampedFourier g ξ‖ / (c * γ * freqWeight γ ξ) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hk
        rw [norm_div, freqWeight_rpow_add hγ s 1 ξ, Real.rpow_one]
        calc freqWeight γ ξ ^ s * freqWeight γ ξ *
              (‖dampedFourier g ξ‖ / ‖frontSymbol cfg (laplaceFreq γ ξ) (ξ 1)‖)
            ≤ freqWeight γ ξ ^ s * freqWeight γ ξ *
                (‖dampedFourier g ξ‖ / (c * γ * freqWeight γ ξ)) :=
              mul_le_mul_of_nonneg_left hdiv
                (mul_nonneg (Real.rpow_nonneg hfw_pos.le s) hfw_pos.le)
          _ = (c * γ)⁻¹ * (freqWeight γ ξ ^ s * ‖dampedFourier g ξ‖) := by
              field_simp [hc.ne', hγ.ne', hfw_pos.ne'])
  let f : WeightedSobolevSpace (s + 1) γ := ofDampedFourier (s + 1) γ F hF
  have hsol : SolvesFrontSymbolEq cfg f g := by
    rw [solvesFrontSymbolEq_iff]
    filter_upwards [dampedFourier_ofDampedFourier_ae (s + 1) γ F hF] with ξ hξ
    rw [hξ]
    dsimp only [F]
    exact (mul_div_cancel₀ _ (frontSymbol_laplaceFreq_ne_zero hmach hγ ξ)).symm
  have hest : γ * ‖f‖ ≤ c⁻¹ * ‖g‖ := by
    calc γ * ‖f‖
        ≤ γ * ((c * γ)⁻¹ * ‖g‖) := mul_le_mul_of_nonneg_left hnorm hγ.le
      _ = c⁻¹ * ‖g‖ := by field_simp [hc.ne', hγ.ne']
  refine ⟨f, hsol, hest, fun f' hf' ↦ eq_of_dampedFourier_ae_eq ?_⟩
  filter_upwards [(solvesFrontSymbolEq_iff cfg f' g).mp hf',
    (solvesFrontSymbolEq_iff cfg f g).mp hsol] with ξ h1 h2
  exact mul_left_cancel₀ (frontSymbol_laplaceFreq_ne_zero hmach hγ ξ) (h1.symm.trans h2)

/-- Existence and uniqueness predicate `∃! f` for `SolvesFrontSymbolEq` when `√2 < M_B`. -/
theorem existsUnique_solution_solvesFrontSymbolEq {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) (s γ : ℝ) [Fact (1 ≤ γ)]
    (g : WeightedSobolevSpace s γ) :
    ∃! f : WeightedSobolevSpace (s + 1) γ, SolvesFrontSymbolEq cfg f g := by
  obtain ⟨_, _, hex⟩ := existsUnique_solvesFrontSymbolEq hmach
  obtain ⟨f, hsol, _, huniq⟩ := hex s γ g
  exact ⟨f, hsol, huniq⟩

/-! ### 4. Ratio Unboundedness on `Xi` and Global Combined Resolvent-Symbol Bound -/

/-- **Counterexample to uniform boundedness of `muMinus / (muPlus + muMinus)` on `Xi`**:
in the supersonic regime $\sqrt{2} < M_B$, there is no real constant $C$ bounding
$\|\mu^-(\tau, \eta) / (\mu^+(\tau, \eta) + \mu^-(\tau, \eta))\|^2 \le C$ over all
$(\tau, \eta) \in \Xi$, since along $\tau_n = i / (n + 1)$, $\eta = 1$ the denominator
$\mu^+ + \mu^-$ is nonzero for every $n$ and converges to $0$ while $\mu^-(0, 1) \neq 0$. -/
theorem not_exists_muMinus_div_sum_bound_on_Xi {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ¬ ∃ C : ℝ, ∀ τ : ℂ, ∀ η : ℝ, (τ, η) ∈ Xi →
      ‖muMinus cfg τ η / (muPlus cfg τ η + muMinus cfg τ η)‖ ^ 2 ≤ C := by
  rintro ⟨C, hC⟩
  have hCB := cfg.magnetoAcousticSpeed_pos
  have hv_gt : Real.sqrt 2 * cfg.magnetoAcousticSpeed < cfg.v₁Pos := by
    rwa [RectilinearConfig.machNumberB_def, lt_div_iff₀ hCB] at hmach
  have hv2_gt : 2 * cfg.magnetoAcousticSpeed ^ 2 < cfg.v₁Pos ^ 2 := by
    have hsq := pow_lt_pow_left₀ hv_gt (by positivity) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt zero_le_two] at hsq
  have hv_pos : 0 < cfg.v₁Pos := lt_trans (by positivity) hv_gt
  have hv_ge : cfg.magnetoAcousticSpeed ≤ cfg.v₁Pos := by nlinarith
  let τ : ℕ → ℂ := fun n ↦ I * ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hτ_ne : ∀ n : ℕ, τ n ≠ 0 := fun n ↦
    mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Nat.cast_add_one_pos n).ne'))
  have hXi_n : ∀ n : ℕ, (τ n, (1 : ℝ)) ∈ Xi := fun n ↦ by
    rw [mem_Xi]
    refine ⟨?_, fun h ↦ one_ne_zero (Prod.mk.inj h).2⟩
    dsimp only [τ]; simp
  have hsum_ne : ∀ n : ℕ, muPlus cfg (τ n) 1 + muMinus cfg (τ n) 1 ≠ 0 := by
    intro n h0
    have hsq0 : muPlus cfg (τ n) 1 ^ 2 - muMinus cfg (τ n) 1 ^ 2 = 0 := by
      rw [sq_sub_sq, h0, zero_mul]
    rw [muPlus_sq_sub_muMinus_sq] at hsq0
    have hnum0 := (div_eq_zero_iff.mp hsq0).resolve_right
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hCB.ne'))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hv_pos.ne')) (hτ_ne n))
      (Complex.ofReal_ne_zero.mpr one_ne_zero) hnum0
  have hstep : ∀ n : ℕ,
      ‖muMinus cfg (τ n) 1‖ ^ 2 ≤ C * ‖muPlus cfg (τ n) 1 + muMinus cfg (τ n) 1‖ ^ 2 := by
    intro n
    have hb := hC (τ n) 1 (hXi_n n)
    have hden_pos : 0 < ‖muPlus cfg (τ n) 1 + muMinus cfg (τ n) 1‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hsum_ne n))
    rw [norm_div, div_pow, div_le_iff₀ hden_pos] at hb
    exact hb
  have ht_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht_τ : Tendsto τ atTop (𝓝 0) := by
    have h0 := tendsto_const_nhds (x := I).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp ht_inv)
    simpa [τ] using h0
  have ht_Xi : Tendsto (fun n : ℕ ↦ (τ n, (1 : ℝ))) atTop (𝓝[Xi] ((0 : ℂ), (1 : ℝ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_τ.prodMk_nhds tendsto_const_nhds, .of_forall hXi_n⟩
  have hXi0 : ((0 : ℂ), (1 : ℝ)) ∈ Xi := by
    rw [mem_Xi]; exact ⟨by simp, fun h ↦ one_ne_zero (Prod.mk.inj h).2⟩
  have ht_muP : Tendsto (fun n : ℕ ↦ muPlus cfg (τ n) 1) atTop (𝓝 (muPlus cfg 0 1)) :=
    ((continuousOn_muPlus cfg).continuousWithinAt hXi0).tendsto.comp ht_Xi
  have ht_muM : Tendsto (fun n : ℕ ↦ muMinus cfg (τ n) 1) atTop (𝓝 (muMinus cfg 0 1)) :=
    ((continuousOn_muMinus cfg).continuousWithinAt hXi0).tendsto.comp ht_Xi
  have ht_lhs : Tendsto (fun n : ℕ ↦ ‖muMinus cfg (τ n) 1‖ ^ 2) atTop
      (𝓝 (‖muMinus cfg 0 1‖ ^ 2)) := (ht_muM.norm).pow 2
  have ht_rhs : Tendsto (fun n : ℕ ↦ C * ‖muPlus cfg (τ n) 1 + muMinus cfg (τ n) 1‖ ^ 2) atTop
      (𝓝 0) := by
    have hsum0 : muPlus cfg 0 1 + muMinus cfg 0 1 = 0 :=
      muPlus_add_muMinus_zero_eta cfg hv_ge one_ne_zero
    have ht_sum := ((ht_muP.add ht_muM).norm.pow 2).const_mul C
    simpa [hsum0] using ht_sum
  have hle0 : ‖muMinus cfg 0 1‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto ht_lhs ht_rhs (.of_forall hstep)
  have hmuM0_ne : muMinus cfg 0 1 ≠ 0 := by
    intro hm0
    have hsq := muMinus_sq cfg 0 1
    rw [hm0, zero_pow two_ne_zero, cfg.v₁Neg_eq_neg] at hsq
    simp only [Complex.ofReal_one] at hsq
    have hre := congrArg Complex.re hsq
    have hval : ((0 + I * ((-cfg.v₁Pos : ℝ) : ℂ) * (1 : ℂ)) ^ 2 /
        (cfg.magnetoAcousticSpeed : ℂ) ^ 2 + (1 : ℂ) ^ 2) =
        ((1 - cfg.v₁Pos ^ 2 / cfg.magnetoAcousticSpeed ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [hCB.ne']; ring_nf; simp only [Complex.I_sq]; ring
    rw [hval, Complex.zero_re, Complex.ofReal_re] at hre
    have hdiv : cfg.v₁Pos ^ 2 = cfg.magnetoAcousticSpeed ^ 2 := by
      have : cfg.v₁Pos ^ 2 / cfg.magnetoAcousticSpeed ^ 2 = 1 := by linarith
      exact (div_eq_one_iff_eq (sq_pos_of_pos hCB).ne').mp this
    nlinarith [sq_pos_of_pos hCB]
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hmuM0_ne)]

/-- **Counterexample to the Euler-type lower bound $\mathrm{Re}\,\mu^+ \ge \gamma / (\sqrt{2}\,c)$
in the proof of Theorem 2.2 (`main.tex` lines 1333–1336)**: on the polytropic supersonic
current-vortex-sheet configuration `RectilinearConfig.ofPolytropic 2 1 4 2 2`
($\gamma_{\mathrm{gas}} = 2$, $\dot{\rho} = 1$, $\dot{v}_1^+ = 4$, $\dot{B}_2^\pm = 2$, so
$c^2 = 2$, $\bar{C}_B^2 = 6$, and $M_B = 4 / \sqrt{6} > \sqrt{2}$), at $(\tau, \eta) = (1, 0) \in
\Xi$ ($\gamma = 1 > 0$) we have $\mathrm{Re}\,\mu^+(1, 0) = 1 / \sqrt{6} < 1 / 2 =
\gamma / (\sqrt{2}\,c)$. Thus the paper's citation of Euler Lemma 5.8 fails whenever
$\bar{C}_B > \sqrt{2}\,c$; `front_wellPosedness` instead uses the valid bound
`τ.re / cfg.magnetoAcousticSpeed ≤ (muPlus cfg τ η).re` (`re_div_le_re_muPlus`). -/
theorem exists_supersonic_re_muPlus_lt_euler_bound :
    ∃ (cfg : RectilinearConfig) (τ : ℂ) (η : ℝ),
      cfg.B₂Pos ≠ 0 ∧ cfg.B₂Neg ≠ 0 ∧
      Real.sqrt 2 < cfg.machNumberB ∧
      (τ, η) ∈ Xi ∧ 0 < τ.re ∧
      (muPlus cfg τ η).re < τ.re / (Real.sqrt 2 * cfg.c) := by
  let cfg := RectilinearConfig.ofPolytropic 2 1 4 2 2 (by norm_num) zero_lt_one rfl
  have hc_sq : cfg.c ^ 2 = 2 := by
    change soundSpeed (fun r ↦ r ^ (2 : ℝ)) 1 ^ 2 = 2
    rw [soundSpeed_sq_eq_logSoundSpeedSq (by norm_num) zero_lt_one]
    simp
  have hCB_sq : cfg.magnetoAcousticSpeed ^ 2 = 6 := by
    rw [cfg.magnetoAcousticSpeed_sq, RectilinearConfig.magnetoAcousticSpeedSq_def,
      RectilinearConfig.alfvenSpeedSq_def, hc_sq]
    simp [cfg]; norm_num
  have hmach : Real.sqrt 2 < cfg.machNumberB := by
    rw [RectilinearConfig.machNumberB_def, lt_div_iff₀ cfg.magnetoAcousticSpeed_pos]
    have hlt : (Real.sqrt 2 * cfg.magnetoAcousticSpeed) ^ 2 < cfg.v₁Pos ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, hCB_sq]; simp [cfg]; norm_num
    have hv_pos : (0 : ℝ) ≤ cfg.v₁Pos := by simp [cfg]
    nlinarith [Real.sqrt_nonneg 2, cfg.magnetoAcousticSpeed_pos]
  have hBNeg : cfg.B₂Neg ≠ 0 := by
    intro h0; have hsq := cfg.B₂Neg_sq_eq; simp [cfg, h0] at hsq; norm_num at hsq
  have hXi : ((1 : ℂ), (0 : ℝ)) ∈ Xi := by
    rw [mem_Xi]; exact ⟨by simp, fun h ↦ one_ne_zero (Prod.mk.inj h).1⟩
  have hmu : (muPlus cfg 1 0).re = (1 : ℝ) / cfg.magnetoAcousticSpeed := by
    rw [muPlus_eta_zero cfg (by simp)]
    simp
  have hlt_denom : Real.sqrt 2 * cfg.c < cfg.magnetoAcousticSpeed := by
    have hsq : (Real.sqrt 2 * cfg.c) ^ 2 < cfg.magnetoAcousticSpeed ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, hc_sq, hCB_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 2, cfg.hc, cfg.magnetoAcousticSpeed_pos]
  refine ⟨cfg, 1, 0, by simp [cfg], hBNeg, hmach, hXi, by simp, ?_⟩
  rw [hmu, Complex.one_re]
  exact div_lt_div_of_pos_left zero_lt_one (mul_pos (Real.sqrt_pos.mpr zero_lt_two) cfg.hc)
    hlt_denom

private lemma exists_muMinus_combined_resolvent_frontSymbol_bound {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ C > (0 : ℝ), ∀ τ : ℂ, ∀ η : ℝ, (τ, η) ∈ Xi → 0 < τ.re →
      ‖muMinus cfg τ η / ((muPlus cfg τ η + muMinus cfg τ η) * frontSymbol cfg τ η)‖ ≤
        C / (τ.re * Real.sqrt (‖τ‖ ^ 2 + η ^ 2)) := by
  set X₁ := rootSpeedX1 cfg
  have hX₁ : 0 < X₁ := rootSpeedX1_pos hmach
  set ε₀ : ℝ := X₁ / (2 * (1 + X₁))
  have hε₀ : 0 < ε₀ := div_pos hX₁ (by positivity)
  let K₀ : Set (ℂ × ℝ) := {q | q ∈ Xi1 ∧ ‖q.1‖ ≤ ε₀}
  have hK₀_closed : IsClosed K₀ :=
    isClosed_Xi1.inter (isClosed_le (continuous_norm.comp continuous_fst) continuous_const)
  have hK₀_compact : IsCompact K₀ := isCompact_Xi1.of_isClosed_subset hK₀_closed fun _ h ↦ h.1
  have hK₀_ne : K₀.Nonempty := ⟨(0, 1), by simp [K₀, hε₀.le]⟩
  have hcont : ContinuousOn (fun q : ℂ × ℝ ↦ ‖frontSymbol cfg q.1 q.2‖) K₀ :=
    continuous_norm.comp_continuousOn
      ((continuousOn_frontSymbol cfg).mono fun _ h ↦ Xi1_subset_Xi h.1)
  obtain ⟨q₀, hq₀, hmin₀⟩ := hK₀_compact.exists_isMinOn hK₀_ne hcont
  set c₁ := ‖frontSymbol cfg q₀.1 q₀.2‖
  have hc₁ : 0 < c₁ := by
    rw [norm_pos_iff]
    intro h0
    have hroots := (frontSymbol_eq_zero_iff hmach (Xi1_subset_Xi hq₀.1)).mp h0
    have hnorm_sq : ‖q₀.1‖ ^ 2 = X₁ ^ 2 * q₀.2 ^ 2 := by
      rcases hroots with hA | hB
      · rw [hA, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hX₁.le, Real.norm_eq_abs, mul_pow, sq_abs]
      · rw [hB, neg_mul, neg_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hX₁.le, Real.norm_eq_abs,
          mul_pow, sq_abs]
    have hunit := (mem_Xi1.mp hq₀.1).1
    have hrel : (1 + X₁ ^ 2) * ‖q₀.1‖ ^ 2 = X₁ ^ 2 := by nlinarith
    have hle_sq : ‖q₀.1‖ ^ 2 ≤ ε₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq₀.2 2
    have hub : (1 + X₁) ^ 2 * ε₀ ^ 2 = X₁ ^ 2 / 4 := by
      dsimp only [ε₀]; field_simp [(show (1 + X₁ : ℝ) ≠ 0 by linarith)]; ring
    have h1X : 1 + X₁ ^ 2 ≤ (1 + X₁) ^ 2 := by nlinarith
    have hcontr : X₁ ^ 2 ≤ X₁ ^ 2 / 4 := by
      calc X₁ ^ 2
          = (1 + X₁ ^ 2) * ‖q₀.1‖ ^ 2 := hrel.symm
        _ ≤ (1 + X₁) ^ 2 * ε₀ ^ 2 := mul_le_mul h1X hle_sq (sq_nonneg _) (by positivity)
        _ = X₁ ^ 2 / 4 := hub
    nlinarith [sq_pos_of_pos hX₁]
  obtain ⟨C₃, hC₃, hres⟩ := exists_muMinus_resolvent_bound hmach
  obtain ⟨c₂, hc₂, hkreiss⟩ := exists_frontSymbol_kreiss_bound_Xi hmach
  set C := max (C₃ / c₁) (C₃ / (ε₀ * c₂))
  have hC_pos : 0 < C := lt_max_of_lt_left (div_pos hC₃ hc₁)
  refine ⟨C, hC_pos, fun τ η hXi hre_pos ↦ ?_⟩
  set r := xiRadius τ η
  set q := xiProj τ η
  have hr : 0 < r := xiRadius_pos_of_mem_Xi hXi
  have hq : q ∈ Xi1 := xiProj_mem_Xi1 hXi
  obtain ⟨hτ_eq, hη_eq⟩ := Prod.mk.inj (eq_xiRadius_smul_xiProj hXi)
  rw [Complex.real_smul] at hτ_eq
  have hτ_ne : τ ≠ 0 := fun hz ↦ by rw [hz, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  have hre_le_norm : τ.re ≤ ‖τ‖ := Complex.re_le_norm τ
  have hnorm_τ_pos : 0 < ‖τ‖ := lt_of_lt_of_le hre_pos hre_le_norm
  have hrew : ‖muMinus cfg τ η / ((muPlus cfg τ η + muMinus cfg τ η) * frontSymbol cfg τ η)‖ =
      ‖muMinus cfg τ η / (muPlus cfg τ η + muMinus cfg τ η)‖ / ‖frontSymbol cfg τ η‖ := by
    rw [← div_div, norm_div]
  rw [hrew, ← xiRadius_def]
  change _ ≤ C / (τ.re * r)
  rcases le_total ‖q.1‖ ε₀ with hle | hge
  · have hqK₀ : q ∈ K₀ := ⟨hq, hle⟩
    have hmin_q : c₁ ≤ ‖frontSymbol cfg q.1 q.2‖ := hmin₀ hqK₀
    have hsym_hom : ‖frontSymbol cfg τ η‖ = r ^ 2 * ‖frontSymbol cfg q.1 q.2‖ := by
      have hsf : frontSymbol cfg τ η = (r : ℂ) ^ 2 * frontSymbol cfg q.1 q.2 := by
        conv_lhs => rw [hτ_eq]; arg 3; rw [hη_eq]
        exact frontSymbol_smul cfg hr.le q.1 q.2
      rw [hsf, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hsym_ge : c₁ * r ^ 2 ≤ ‖frontSymbol cfg τ η‖ := by
      rw [hsym_hom, mul_comm]; exact mul_le_mul_of_nonneg_left hmin_q (sq_nonneg r)
    have hres_le : ‖muMinus cfg τ η / (muPlus cfg τ η + muMinus cfg τ η)‖ ≤ C₃ * r / τ.re := by
      calc ‖muMinus cfg τ η / (muPlus cfg τ η + muMinus cfg τ η)‖
          ≤ C₃ * r / ‖τ‖ := by simpa [r, xiRadius_def] using hres τ η hXi hτ_ne
        _ ≤ C₃ * r / τ.re :=
            div_le_div_of_nonneg_left (mul_nonneg hC₃.le hr.le) hre_pos hre_le_norm
    calc ‖muMinus cfg τ η / (muPlus cfg τ η + muMinus cfg τ η)‖ / ‖frontSymbol cfg τ η‖
        ≤ (C₃ * r / τ.re) / (c₁ * r ^ 2) :=
          div_le_div₀ (by positivity) hres_le (mul_pos hc₁ (sq_pos_of_pos hr)) hsym_ge
      _ = (C₃ / c₁) / (τ.re * r) := by field_simp [hc₁.ne', hr.ne', hre_pos.ne']
      _ ≤ C / (τ.re * r) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (mul_pos hre_pos hr).le
  · have hnorm_τ_ge : ε₀ * r ≤ ‖τ‖ := by
      have h1 : ‖τ‖ = r * ‖q.1‖ := by
        conv_lhs => rw [hτ_eq]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [h1, mul_comm r]; exact mul_le_mul_of_nonneg_right hge hr.le
    have hres_le : ‖muMinus cfg τ η / (muPlus cfg τ η + muMinus cfg τ η)‖ ≤ C₃ / ε₀ := by
      calc ‖muMinus cfg τ η / (muPlus cfg τ η + muMinus cfg τ η)‖
          ≤ C₃ * r / ‖τ‖ := by simpa [r, xiRadius_def] using hres τ η hXi hτ_ne
        _ ≤ C₃ * r / (ε₀ * r) :=
            div_le_div_of_nonneg_left (mul_nonneg hC₃.le hr.le) (mul_pos hε₀ hr) hnorm_τ_ge
        _ = C₃ / ε₀ := by field_simp [hε₀.ne', hr.ne']
    have hsym_ge : c₂ * τ.re * r ≤ ‖frontSymbol cfg τ η‖ := by
      simpa [r, xiRadius_def] using hkreiss τ η hXi
    calc ‖muMinus cfg τ η / (muPlus cfg τ η + muMinus cfg τ η)‖ / ‖frontSymbol cfg τ η‖
        ≤ (C₃ / ε₀) / (c₂ * τ.re * r) :=
          div_le_div₀ (by positivity) hres_le (mul_pos (mul_pos hc₂ hre_pos) hr) hsym_ge
      _ = (C₃ / (ε₀ * c₂)) / (τ.re * r) := by field_simp [hε₀.ne', hc₂.ne', hre_pos.ne', hr.ne']
      _ ≤ C / (τ.re * r) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (mul_pos hre_pos hr).le

/-- **Sharp global combined resolvent-symbol multiplier bound**: in the supersonic regime
$\sqrt{2} < M_B$, there exists $C > 0$ depending only on `cfg` such that both combined multipliers
$\mu^\mp / ((\mu^+ + \mu^-)\Sigma)$ are bounded by $C / (\mathrm{Re}\,\tau \cdot \Lambda(\tau,
\eta))$ across all $(\tau, \eta) \in \Xi$ with $0 < \mathrm{Re}\,\tau$. -/
theorem exists_combined_resolvent_frontSymbol_bound {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ C > (0 : ℝ), ∀ τ : ℂ, ∀ η : ℝ, (τ, η) ∈ Xi → 0 < τ.re →
      ‖muMinus cfg τ η / ((muPlus cfg τ η + muMinus cfg τ η) * frontSymbol cfg τ η)‖ ≤
        C / (τ.re * Real.sqrt (‖τ‖ ^ 2 + η ^ 2)) ∧
      ‖muPlus cfg τ η / ((muPlus cfg τ η + muMinus cfg τ η) * frontSymbol cfg τ η)‖ ≤
        C / (τ.re * Real.sqrt (‖τ‖ ^ 2 + η ^ 2)) := by
  obtain ⟨C, hC, hb⟩ := exists_muMinus_combined_resolvent_frontSymbol_bound hmach
  refine ⟨C, hC, fun τ η hXi hre ↦ ⟨hb τ η hXi hre, ?_⟩⟩
  have hXi_neg : (τ, -η) ∈ Xi := by
    rw [mem_Xi] at hXi ⊢
    exact ⟨hXi.1, fun h ↦ hXi.2 (Prod.ext (Prod.mk.inj h).1 (neg_eq_zero.mp (Prod.mk.inj h).2))⟩
  have h := hb τ (-η) hXi_neg hre
  rwa [muMinus_neg_eta, muPlus_neg_eta, frontSymbol_neg_eta, add_comm (muMinus cfg τ η),
    even_two.neg_pow] at h

/-! ### 5. Inhomogeneous Front Forcing and Main Well-Posedness Theorem -/

/-- Boundary forcing integral $W(\tau, \eta)$ evaluated at $\tau = \gamma + i \xi_0$,
$\eta = \xi_1$, induced by interior half-space data
`Kpos : UpperHalfSpaceSobolev s γ` and `Kneg : LowerHalfSpaceSobolev s γ`. -/
def frontForcingW (cfg : RectilinearConfig) {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let τ := laplaceFreq γ ξ
  let η := ξ 1
  (muPlus cfg τ η * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
      (∫ y in Set.Ioi (0 : ℝ),
        Complex.exp (-muPlus cfg τ η * (y : ℂ)) * upperHalfFourierHat Kpos ξ y) -
    (muMinus cfg τ η * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
      (∫ y in Set.Ioi (0 : ℝ),
        Complex.exp (-muMinus cfg τ η * (y : ℂ)) * lowerHalfFourierHat Kneg ξ y)

/-- Definitional unfolding of `frontForcingW`. -/
theorem frontForcingW_def (cfg : RectilinearConfig) {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ) :
    frontForcingW cfg Kpos Kneg = fun ξ ↦
      let τ := laplaceFreq γ ξ
      let η := ξ 1
      (muPlus cfg τ η * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          (∫ y in Set.Ioi (0 : ℝ),
            Complex.exp (-muPlus cfg τ η * (y : ℂ)) * upperHalfFourierHat Kpos ξ y) -
        (muMinus cfg τ η * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          (∫ y in Set.Ioi (0 : ℝ),
            Complex.exp (-muMinus cfg τ η * (y : ℂ)) * lowerHalfFourierHat Kneg ξ y) := by
  unfold frontForcingW; rfl

@[simp, grind =]
theorem frontForcingW_apply (cfg : RectilinearConfig) {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    frontForcingW cfg Kpos Kneg ξ =
      (muPlus cfg (laplaceFreq γ ξ) (ξ 1) * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          (∫ y in Set.Ioi (0 : ℝ),
            Complex.exp (-muPlus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
              upperHalfFourierHat Kpos ξ y) -
        (muMinus cfg (laplaceFreq γ ξ) (ξ 1) * (cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ *
          (∫ y in Set.Ioi (0 : ℝ),
            Complex.exp (-muMinus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
              lowerHalfFourierHat Kneg ξ y) := by
  rw [frontForcingW_def]

/-- Measurability of `frontForcingW cfg Kpos Kneg`. -/
@[fun_prop]
theorem measurable_frontForcingW (cfg : RectilinearConfig) {s γ : ℝ} [hγ : Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ) :
    Measurable (frontForcingW cfg Kpos Kneg) := by
  rw [funext (frontForcingW_apply cfg Kpos Kneg)]
  have hμP := (continuous_muPlus_laplaceFreq cfg hγ.out).measurable
  have hμM := (continuous_muMinus_laplaceFreq cfg hγ.out).measurable
  have h1 := ((hμP.mul_const ((cfg.magnetoAcousticSpeed : ℂ) ^ 2)).inv).mul
    (measurable_integral_exp_mul_upperHalfFourierHat Kpos hμP)
  have h2 := ((hμM.mul_const ((cfg.magnetoAcousticSpeed : ℂ) ^ 2)).inv).mul
    (measurable_integral_exp_mul_lowerHalfFourierHat Kneg hμM)
  exact h1.sub h2

/-- Repaired frequency-space inhomogeneous front equation consistent with the normal-derivative
jump elimination and the decomposition $\hat{g} = \hat{g}_1 - \hat{g}_2$. -/
def SolvesRepairedFrontEq (cfg : RectilinearConfig) {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ)
    (f : WeightedSobolevSpace (s + 1) γ) : Prop :=
  ∀ᵐ ξ ∂volume,
    rawFrontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ +
      (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
        (muPlus cfg (laplaceFreq γ ξ) (ξ 1) * muMinus cfg (laplaceFreq γ ξ) (ξ 1) /
          (muPlus cfg (laplaceFreq γ ξ) (ξ 1) + muMinus cfg (laplaceFreq γ ξ) (ξ 1))) *
        frontForcingW cfg Kpos Kneg ξ = 0

/-- Definitional unfolding of `SolvesRepairedFrontEq`. -/
theorem SolvesRepairedFrontEq_def (cfg : RectilinearConfig) {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ)
    (f : WeightedSobolevSpace (s + 1) γ) :
    SolvesRepairedFrontEq cfg Kpos Kneg f =
      (∀ᵐ ξ ∂volume,
        rawFrontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ +
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
            (muPlus cfg (laplaceFreq γ ξ) (ξ 1) * muMinus cfg (laplaceFreq γ ξ) (ξ 1) /
              (muPlus cfg (laplaceFreq γ ξ) (ξ 1) + muMinus cfg (laplaceFreq γ ξ) (ξ 1))) *
            frontForcingW cfg Kpos Kneg ξ = 0) := by
  unfold SolvesRepairedFrontEq; rfl

@[simp, grind =]
theorem solvesRepairedFrontEq_iff (cfg : RectilinearConfig) {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ)
    (f : WeightedSobolevSpace (s + 1) γ) :
    SolvesRepairedFrontEq cfg Kpos Kneg f ↔
      ∀ᵐ ξ ∂volume,
        rawFrontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ +
          (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
            (muPlus cfg (laplaceFreq γ ξ) (ξ 1) * muMinus cfg (laplaceFreq γ ξ) (ξ 1) /
              (muPlus cfg (laplaceFreq γ ξ) (ξ 1) + muMinus cfg (laplaceFreq γ ξ) (ξ 1))) *
            frontForcingW cfg Kpos Kneg ξ = 0 := by
  rw [SolvesRepairedFrontEq_def]

/-- Literal printed frequency-space inhomogeneous front equation without the $\bar{C}_B^2$
prefactor on $W$. -/
def SolvesPrintedFrontEq (cfg : RectilinearConfig) {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ)
    (f : WeightedSobolevSpace (s + 1) γ) : Prop :=
  ∀ᵐ ξ ∂volume,
    rawFrontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ +
      (muPlus cfg (laplaceFreq γ ξ) (ξ 1) * muMinus cfg (laplaceFreq γ ξ) (ξ 1) /
        (muPlus cfg (laplaceFreq γ ξ) (ξ 1) + muMinus cfg (laplaceFreq γ ξ) (ξ 1))) *
      frontForcingW cfg Kpos Kneg ξ = 0

/-- Definitional unfolding of `SolvesPrintedFrontEq`. -/
theorem SolvesPrintedFrontEq_def (cfg : RectilinearConfig) {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ)
    (f : WeightedSobolevSpace (s + 1) γ) :
    SolvesPrintedFrontEq cfg Kpos Kneg f =
      (∀ᵐ ξ ∂volume,
        rawFrontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ +
          (muPlus cfg (laplaceFreq γ ξ) (ξ 1) * muMinus cfg (laplaceFreq γ ξ) (ξ 1) /
            (muPlus cfg (laplaceFreq γ ξ) (ξ 1) + muMinus cfg (laplaceFreq γ ξ) (ξ 1))) *
          frontForcingW cfg Kpos Kneg ξ = 0) := by
  unfold SolvesPrintedFrontEq; rfl

@[simp, grind =]
theorem solvesPrintedFrontEq_iff (cfg : RectilinearConfig) {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ)
    (f : WeightedSobolevSpace (s + 1) γ) :
    SolvesPrintedFrontEq cfg Kpos Kneg f ↔
      ∀ᵐ ξ ∂volume,
        rawFrontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ +
          (muPlus cfg (laplaceFreq γ ξ) (ξ 1) * muMinus cfg (laplaceFreq γ ξ) (ξ 1) /
            (muPlus cfg (laplaceFreq γ ξ) (ξ 1) + muMinus cfg (laplaceFreq γ ξ) (ξ 1))) *
          frontForcingW cfg Kpos Kneg ξ = 0 := by
  rw [SolvesPrintedFrontEq_def]

/-- Exact rescaling equivalence between `SolvesPrintedFrontEq` and `SolvesRepairedFrontEq` via
multiplication by `(cfg.magnetoAcousticSpeed : ℂ) ^ 2`. -/
theorem solvesPrintedFrontEq_iff_repaired_smul (cfg : RectilinearConfig) {s γ : ℝ} [Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ)
    (f : WeightedSobolevSpace (s + 1) γ) :
    SolvesPrintedFrontEq cfg Kpos Kneg f ↔
      SolvesRepairedFrontEq cfg Kpos Kneg (((cfg.magnetoAcousticSpeed : ℂ) ^ 2) • f) := by
  have hc_ne : (cfg.magnetoAcousticSpeed : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne')
  rw [solvesPrintedFrontEq_iff, solvesRepairedFrontEq_iff]
  have hsmul := dampedFourier_smul_ae ((cfg.magnetoAcousticSpeed : ℂ) ^ 2) f
  constructor
  · intro h
    filter_upwards [h, hsmul] with ξ hξ hsξ
    rw [hsξ, Pi.smul_apply, smul_eq_mul]
    linear_combination (cfg.magnetoAcousticSpeed : ℂ) ^ 2 * hξ
  · intro h
    filter_upwards [h, hsmul] with ξ hξ hsξ
    rw [hsξ, Pi.smul_apply, smul_eq_mul] at hξ
    apply mul_left_cancel₀ hc_ne
    rw [mul_zero]
    linear_combination hξ

private lemma repaired_forcing_eq_g1_sub_g2 (cfg : RectilinearConfig) {s γ : ℝ} [hγ : Fact (0 < γ)]
    (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    (cfg.magnetoAcousticSpeed : ℂ) ^ 2 *
        (muPlus cfg (laplaceFreq γ ξ) (ξ 1) * muMinus cfg (laplaceFreq γ ξ) (ξ 1) /
          (muPlus cfg (laplaceFreq γ ξ) (ξ 1) + muMinus cfg (laplaceFreq γ ξ) (ξ 1))) *
        frontForcingW cfg Kpos Kneg ξ =
      (muMinus cfg (laplaceFreq γ ξ) (ξ 1) /
          (muPlus cfg (laplaceFreq γ ξ) (ξ 1) + muMinus cfg (laplaceFreq γ ξ) (ξ 1))) *
        (∫ y in Set.Ioi (0 : ℝ),
          Complex.exp (-muPlus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
            upperHalfFourierHat Kpos ξ y) -
      (muPlus cfg (laplaceFreq γ ξ) (ξ 1) /
          (muPlus cfg (laplaceFreq γ ξ) (ξ 1) + muMinus cfg (laplaceFreq γ ξ) (ξ 1))) *
        (∫ y in Set.Ioi (0 : ℝ),
          Complex.exp (-muMinus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
            lowerHalfFourierHat Kneg ξ y) := by
  set τ := laplaceFreq γ ξ
  set η := ξ 1
  have hre : 0 < τ.re := by simpa [τ] using hγ.out
  have hμP_ne : muPlus cfg τ η ≠ 0 := fun h0 ↦ by
    have := re_muPlus_pos cfg η hre; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
  have hμM_ne : muMinus cfg τ η ≠ 0 := fun h0 ↦ by
    have := re_muMinus_pos cfg η hre; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
  have hsum_ne : muPlus cfg τ η + muMinus cfg τ η ≠ 0 :=
    muPlus_add_muMinus_ne_zero_of_re_pos cfg η hre
  have hC_ne : (cfg.magnetoAcousticSpeed : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr cfg.magnetoAcousticSpeed_pos.ne'
  rw [frontForcingW_apply]
  field_simp [τ, η, hμP_ne, hμM_ne, hsum_ne, hC_ne]
  dsimp only [τ, η]
  ring

/-- **Well-posedness of the linearized current-vortex sheet front equation (repaired form)**:
in the supersonic magneto-acoustic regime $\sqrt{2} < M_B$, there exists $C > 0$ depending only on
`cfg` (independent of $s$, $\gamma$, and $\mathcal{K}^\pm$) such that for all $s \in \mathbb{R}$,
$\gamma \ge 1$, $\mathcal{K}^+ \in L^2(\mathbb{R}^+; H^s_\gamma(\mathbb{R}^2))$, and
$\mathcal{K}^- \in L^2(\mathbb{R}^-; H^s_\gamma(\mathbb{R}^2))$, there exists a unique solution
$f \in H^{s+1}_\gamma(\mathbb{R}^2)$ of `SolvesRepairedFrontEq` satisfying
$\gamma^3 \|f\|_{H^{s+1}_\gamma}^2 \le C (\|\mathcal{K}^+\|^2 + \|\mathcal{K}^-\|^2)$. -/
theorem front_wellPosedness {cfg : RectilinearConfig} (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ C > (0 : ℝ), ∀ (s γ : ℝ) [Fact (1 ≤ γ)]
      (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ),
      ∃ f : WeightedSobolevSpace (s + 1) γ,
        SolvesRepairedFrontEq cfg Kpos Kneg f ∧
        γ ^ 3 * ‖f‖ ^ 2 ≤ C * (‖Kpos‖ ^ 2 + ‖Kneg‖ ^ 2) ∧
        ∀ f' : WeightedSobolevSpace (s + 1) γ, SolvesRepairedFrontEq cfg Kpos Kneg f' → f' = f := by
  obtain ⟨C₀, hC₀, hcomb⟩ := exists_combined_resolvent_frontSymbol_bound hmach
  have hCB := cfg.magnetoAcousticSpeed_pos
  set C := C₀ ^ 2 * cfg.magnetoAcousticSpeed
  have hC_pos : 0 < C := mul_pos (sq_pos_of_pos hC₀) hCB
  refine ⟨C, hC_pos, fun s γ _ Kpos Kneg ↦ ?_⟩
  have hγ : 0 < γ := (Fact.out : 0 < γ)
  let Ipos : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
    ∫ y in Set.Ioi (0 : ℝ),
      Complex.exp (-muPlus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) * upperHalfFourierHat Kpos ξ y
  let Ineg : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
    ∫ y in Set.Ioi (0 : ℝ),
      Complex.exp (-muMinus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) * lowerHalfFourierHat Kneg ξ y
  let mMinus : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
    muMinus cfg (laplaceFreq γ ξ) (ξ 1) /
      ((muPlus cfg (laplaceFreq γ ξ) (ξ 1) + muMinus cfg (laplaceFreq γ ξ) (ξ 1)) *
        frontSymbol cfg (laplaceFreq γ ξ) (ξ 1))
  let mPlus : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
    muPlus cfg (laplaceFreq γ ξ) (ξ 1) /
      ((muPlus cfg (laplaceFreq γ ξ) (ξ 1) + muMinus cfg (laplaceFreq γ ξ) (ξ 1)) *
        frontSymbol cfg (laplaceFreq γ ξ) (ξ 1))
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦ -(mMinus ξ * Ipos ξ) + mPlus ξ * Ineg ξ
  have hμP_meas := (continuous_muPlus_laplaceFreq cfg hγ).measurable
  have hμM_meas := (continuous_muMinus_laplaceFreq cfg hγ).measurable
  have hsym_meas := (continuous_frontSymbol_laplaceFreq cfg hγ).measurable
  have hF_meas : Measurable F := by
    refine (((hμM_meas.div ((hμP_meas.add hμM_meas).mul hsym_meas)).mul
      (measurable_integral_exp_mul_upperHalfFourierHat Kpos hμP_meas)).neg).add ?_
    exact (hμP_meas.div ((hμP_meas.add hμM_meas).mul hsym_meas)).mul
      (measurable_integral_exp_mul_lowerHalfFourierHat Kneg hμM_meas)
  let W : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun ξ ↦ (((2 * Real.pi)⁻¹ * freqWeight γ ξ ^ (s + 1) : ℝ) : ℂ) * F ξ
  have hW_meas : Measurable W :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (measurable_freqWeight_rpow hγ (s + 1)))).mul hF_meas
  let dom : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦
    (C / γ ^ 3) *
      ((2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s) *
          (∫ y in Set.Ioi (0 : ℝ), ‖upperHalfFourierHat Kpos ξ y‖ ^ 2) +
        (2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s) *
          (∫ y in Set.Ioi (0 : ℝ), ‖lowerHalfFourierHat Kneg ξ y‖ ^ 2))
  have hdom_int : Integrable dom volume :=
    ((integrable_freqWeight_upperHalfFourierHat Kpos).add
      (integrable_freqWeight_lowerHalfFourierHat Kneg)).const_mul (C / γ ^ 3)
  have hpt : ∀ᵐ ξ ∂volume, ‖W ξ‖ ^ 2 ≤ dom ξ := by
    filter_upwards [ae_memLp_upperHalfFourierHat Kpos, ae_memLp_lowerHalfFourierHat Kneg]
      with ξ hmemP hmemM
    have hre_pos : 0 < (laplaceFreq γ ξ).re := by simpa using hγ
    obtain ⟨hbM, hbP⟩ := hcomb (laplaceFreq γ ξ) (ξ 1) (laplaceFreq_mem_Xi hγ ξ) hre_pos
    rw [re_laplaceFreq, sqrt_norm_laplaceFreq_sq_add_sq] at hbM hbP
    have hfw_pos : 0 < freqWeight γ ξ := freqWeight_pos hγ ξ
    have hF_norm : freqWeight γ ξ * ‖F ξ‖ ≤ (C₀ / γ) * (‖Ipos ξ‖ + ‖Ineg ξ‖) := by
      have h1 : ‖F ξ‖ ≤ ‖mMinus ξ‖ * ‖Ipos ξ‖ + ‖mPlus ξ‖ * ‖Ineg ξ‖ := by
        dsimp only [F]
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_mul, norm_mul]
      calc freqWeight γ ξ * ‖F ξ‖
          ≤ freqWeight γ ξ * (‖mMinus ξ‖ * ‖Ipos ξ‖ + ‖mPlus ξ‖ * ‖Ineg ξ‖) :=
            mul_le_mul_of_nonneg_left h1 hfw_pos.le
        _ ≤ freqWeight γ ξ *
              ((C₀ / (γ * freqWeight γ ξ)) * ‖Ipos ξ‖ +
                (C₀ / (γ * freqWeight γ ξ)) * ‖Ineg ξ‖) := by
            refine mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right hbM (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hbP (norm_nonneg _))) hfw_pos.le
        _ = (C₀ / γ) * (‖Ipos ξ‖ + ‖Ineg ξ‖) := by
            field_simp [hγ.ne', hfw_pos.ne']
    have hIpos_sq : ‖Ipos ξ‖ ^ 2 ≤
        (cfg.magnetoAcousticSpeed / (2 * γ)) *
          ∫ y in Set.Ioi (0 : ℝ), ‖upperHalfFourierHat Kpos ξ y‖ ^ 2 := by
      have hcs := norm_integral_exp_neg_mul_Ioi_sq_le
        (re_muPlus_pos cfg (ξ 1) hre_pos) hmemP
      have hre_ge := re_div_le_re_muPlus cfg (ξ 1) hre_pos.le
      rw [re_laplaceFreq] at hre_ge
      have hinv : (2 * (muPlus cfg (laplaceFreq γ ξ) (ξ 1)).re)⁻¹ ≤
          cfg.magnetoAcousticSpeed / (2 * γ) := by
        have hpos1 : 0 < 2 * (γ / cfg.magnetoAcousticSpeed) := by positivity
        calc (2 * (muPlus cfg (laplaceFreq γ ξ) (ξ 1)).re)⁻¹
            ≤ (2 * (γ / cfg.magnetoAcousticSpeed))⁻¹ :=
              inv_anti₀ hpos1 (by linarith)
          _ = cfg.magnetoAcousticSpeed / (2 * γ) := by field_simp [hγ.ne', hCB.ne']
      exact hcs.trans (mul_le_mul_of_nonneg_right hinv
        (integral_nonneg fun y ↦ sq_nonneg _))
    have hIneg_sq : ‖Ineg ξ‖ ^ 2 ≤
        (cfg.magnetoAcousticSpeed / (2 * γ)) *
          ∫ y in Set.Ioi (0 : ℝ), ‖lowerHalfFourierHat Kneg ξ y‖ ^ 2 := by
      have hcs := norm_integral_exp_neg_mul_Ioi_sq_le
        (re_muMinus_pos cfg (ξ 1) hre_pos) hmemM
      have hre_ge := re_div_le_re_muMinus cfg (ξ 1) hre_pos.le
      rw [re_laplaceFreq] at hre_ge
      have hinv : (2 * (muMinus cfg (laplaceFreq γ ξ) (ξ 1)).re)⁻¹ ≤
          cfg.magnetoAcousticSpeed / (2 * γ) := by
        have hpos1 : 0 < 2 * (γ / cfg.magnetoAcousticSpeed) := by positivity
        calc (2 * (muMinus cfg (laplaceFreq γ ξ) (ξ 1)).re)⁻¹
            ≤ (2 * (γ / cfg.magnetoAcousticSpeed))⁻¹ :=
              inv_anti₀ hpos1 (by linarith)
          _ = cfg.magnetoAcousticSpeed / (2 * γ) := by field_simp [hγ.ne', hCB.ne']
      exact hcs.trans (mul_le_mul_of_nonneg_right hinv
        (integral_nonneg fun y ↦ sq_nonneg _))
    have hF_sq : (freqWeight γ ξ * ‖F ξ‖) ^ 2 ≤
        (C / γ ^ 3) *
          ((∫ y in Set.Ioi (0 : ℝ), ‖upperHalfFourierHat Kpos ξ y‖ ^ 2) +
            ∫ y in Set.Ioi (0 : ℝ), ‖lowerHalfFourierHat Kneg ξ y‖ ^ 2) := by
      have h2sq : (‖Ipos ξ‖ + ‖Ineg ξ‖) ^ 2 ≤ 2 * (‖Ipos ξ‖ ^ 2 + ‖Ineg ξ‖ ^ 2) := by
        nlinarith [sq_nonneg (‖Ipos ξ‖ - ‖Ineg ξ‖)]
      calc (freqWeight γ ξ * ‖F ξ‖) ^ 2
          ≤ ((C₀ / γ) * (‖Ipos ξ‖ + ‖Ineg ξ‖)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hF_norm 2
        _ = (C₀ / γ) ^ 2 * (‖Ipos ξ‖ + ‖Ineg ξ‖) ^ 2 := mul_pow _ _ 2
        _ ≤ (C₀ / γ) ^ 2 * (2 * (‖Ipos ξ‖ ^ 2 + ‖Ineg ξ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h2sq (sq_nonneg _)
        _ ≤ (C₀ / γ) ^ 2 *
              (2 * ((cfg.magnetoAcousticSpeed / (2 * γ)) *
                (∫ y in Set.Ioi (0 : ℝ), ‖upperHalfFourierHat Kpos ξ y‖ ^ 2) +
                (cfg.magnetoAcousticSpeed / (2 * γ)) *
                  ∫ y in Set.Ioi (0 : ℝ), ‖lowerHalfFourierHat Kneg ξ y‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (add_le_add hIpos_sq hIneg_sq) zero_le_two)
              (sq_nonneg _)
        _ = (C / γ ^ 3) *
              ((∫ y in Set.Ioi (0 : ℝ), ‖upperHalfFourierHat Kpos ξ y‖ ^ 2) +
                ∫ y in Set.Ioi (0 : ℝ), ‖lowerHalfFourierHat Kneg ξ y‖ ^ 2) := by
            dsimp only [C]; field_simp [hγ.ne']
    have hp1 : 0 ≤ (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ (s + 1) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hfw_pos.le _)
    have hW_eq : ‖W ξ‖ ^ 2 =
        ((2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s)) * (freqWeight γ ξ * ‖F ξ‖) ^ 2 := by
      dsimp only [W]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1, freqWeight_rpow_add hγ s 1 ξ,
        Real.rpow_one, mul_pow, mul_pow, mul_pow, sq_freqWeight_rpow s γ ξ]
      ring
    rw [hW_eq]
    calc ((2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s)) * (freqWeight γ ξ * ‖F ξ‖) ^ 2
        ≤ ((2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s)) *
            ((C / γ ^ 3) *
              ((∫ y in Set.Ioi (0 : ℝ), ‖upperHalfFourierHat Kpos ξ y‖ ^ 2) +
                ∫ y in Set.Ioi (0 : ℝ), ‖lowerHalfFourierHat Kneg ξ y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hF_sq
            (mul_nonneg (by positivity) (Real.rpow_nonneg hfw_pos.le _))
      _ = dom ξ := by dsimp only [dom]; ring
  have hW_sq_int : Integrable (fun ξ ↦ ‖W ξ‖ ^ 2) volume :=
    hdom_int.mono' (hW_meas.norm.pow_const 2).aestronglyMeasurable
      (hpt.mono fun ξ hξ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hξ)
  have hW_memLp : MemLp W 2 volume :=
    (memLp_two_iff_integrable_sq_norm hW_meas.aestronglyMeasurable).mpr hW_sq_int
  let f : WeightedSobolevSpace (s + 1) γ := ofDampedFourier (s + 1) γ F hW_memLp
  have hsol : SolvesRepairedFrontEq cfg Kpos Kneg f := by
    rw [solvesRepairedFrontEq_iff]
    filter_upwards [dampedFourier_ofDampedFourier_ae (s + 1) γ F hW_memLp] with ξ hξ
    have hre : 0 < (laplaceFreq γ ξ).re := by simpa using hγ
    have hraw := rawFrontSymbol_eq_frontSymbol_of_re_pos cfg (ξ 1) hre
    have hsym_ne := frontSymbol_laplaceFreq_ne_zero hmach hγ ξ
    have hsum_ne := muPlus_add_muMinus_ne_zero_of_re_pos cfg (ξ 1) hre
    rw [hraw, hξ, repaired_forcing_eq_g1_sub_g2]
    dsimp only [F, mMinus, mPlus, Ipos, Ineg]
    field_simp [hsym_ne, hsum_ne]
    ring
  have hest : γ ^ 3 * ‖f‖ ^ 2 ≤ C * (‖Kpos‖ ^ 2 + ‖Kneg‖ ^ 2) := by
    have hnorm_sq : ‖f‖ ^ 2 ≤ ∫ ξ, dom ξ := by
      dsimp only [f]
      rw [norm_sq_ofDampedFourier, ← integral_const_mul]
      have hf_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          (2 * Real.pi)⁻¹ ^ 2 * (freqWeight γ ξ ^ (2 * (s + 1)) * ‖F ξ‖ ^ 2)) volume := by
        refine hW_sq_int.congr (.of_forall fun ξ ↦ ?_)
        dsimp only [W]
        have hp1 : 0 ≤ (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ (s + 1) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1, mul_pow, mul_pow,
          sq_freqWeight_rpow (s + 1) γ ξ, mul_assoc]
      refine integral_mono_ae hf_int hdom_int (hpt.mono fun ξ hξ ↦ ?_)
      dsimp only [W] at hξ
      have hp1 : 0 ≤ (2 * Real.pi)⁻¹ * freqWeight γ ξ ^ (s + 1) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1, mul_pow, mul_pow,
        sq_freqWeight_rpow (s + 1) γ ξ, mul_assoc] at hξ
      exact hξ
    have hint_dom : (∫ ξ, dom ξ) = (C / γ ^ 3) * (‖Kpos‖ ^ 2 + ‖Kneg‖ ^ 2) := by
      dsimp only [dom]
      rw [integral_const_mul, integral_add (integrable_freqWeight_upperHalfFourierHat Kpos)
        (integrable_freqWeight_lowerHalfFourierHat Kneg),
        integral_freqWeight_upperHalfFourierHat_eq_norm_sq,
        integral_freqWeight_lowerHalfFourierHat_eq_norm_sq]
    have hγ3 : 0 < γ ^ 3 := pow_pos hγ 3
    calc γ ^ 3 * ‖f‖ ^ 2
        ≤ γ ^ 3 * ((C / γ ^ 3) * (‖Kpos‖ ^ 2 + ‖Kneg‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hnorm_sq.trans_eq hint_dom) hγ3.le
      _ = C * (‖Kpos‖ ^ 2 + ‖Kneg‖ ^ 2) := by field_simp [hγ.ne']
  refine ⟨f, hsol, hest, fun f' hf' ↦ eq_of_dampedFourier_ae_eq ?_⟩
  filter_upwards [(solvesRepairedFrontEq_iff cfg Kpos Kneg f').mp hf',
    (solvesRepairedFrontEq_iff cfg Kpos Kneg f).mp hsol] with ξ h1 h2
  have hre : 0 < (laplaceFreq γ ξ).re := by simpa using hγ
  rw [rawFrontSymbol_eq_frontSymbol_of_re_pos cfg (ξ 1) hre] at h1 h2
  have hdiff : frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f' ξ =
      frontSymbol cfg (laplaceFreq γ ξ) (ξ 1) * dampedFourier f ξ := by
    linear_combination h1 - h2
  exact mul_left_cancel₀ (frontSymbol_laplaceFreq_ne_zero hmach hγ ξ) hdiff

/-- **Well-posedness of the linearized current-vortex sheet front equation (literal printed form)**:
under $\sqrt{2} < M_B$, there exists $C > 0$ depending only on `cfg` such that for all
$s \in \mathbb{R}$, $\gamma \ge 1$, and half-space data $\mathcal{K}^\pm$, there exists a unique
solution $f \in H^{s+1}_\gamma(\mathbb{R}^2)$ of `SolvesPrintedFrontEq` satisfying
$\gamma^3 \|f\|_{H^{s+1}_\gamma}^2 \le C (\|\mathcal{K}^+\|^2 + \|\mathcal{K}^-\|^2)$. -/
theorem printed_front_wellPosedness {cfg : RectilinearConfig}
    (hmach : Real.sqrt 2 < cfg.machNumberB) :
    ∃ C > (0 : ℝ), ∀ (s γ : ℝ) [Fact (1 ≤ γ)]
      (Kpos : UpperHalfSpaceSobolev s γ) (Kneg : LowerHalfSpaceSobolev s γ),
      ∃ f : WeightedSobolevSpace (s + 1) γ,
        SolvesPrintedFrontEq cfg Kpos Kneg f ∧
        γ ^ 3 * ‖f‖ ^ 2 ≤ C * (‖Kpos‖ ^ 2 + ‖Kneg‖ ^ 2) ∧
        ∀ f' : WeightedSobolevSpace (s + 1) γ, SolvesPrintedFrontEq cfg Kpos Kneg f' → f' = f := by
  obtain ⟨C, hC, hwell⟩ := front_wellPosedness hmach
  have hCB := cfg.magnetoAcousticSpeed_pos
  have hc_ne : (cfg.magnetoAcousticSpeed : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hCB.ne')
  refine ⟨C / cfg.magnetoAcousticSpeed ^ 4, div_pos hC (pow_pos hCB 4),
    fun s γ _ Kpos Kneg ↦ ?_⟩
  obtain ⟨f_rep, hsol_rep, hest_rep, huniq_rep⟩ := hwell s γ Kpos Kneg
  let f : WeightedSobolevSpace (s + 1) γ := ((cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ • f_rep
  have hsmul_f : ((cfg.magnetoAcousticSpeed : ℂ) ^ 2) • f = f_rep :=
    smul_inv_smul₀ hc_ne f_rep
  have hsol : SolvesPrintedFrontEq cfg Kpos Kneg f := by
    rw [solvesPrintedFrontEq_iff_repaired_smul, hsmul_f]
    exact hsol_rep
  have hest : γ ^ 3 * ‖f‖ ^ 2 ≤
      (C / cfg.magnetoAcousticSpeed ^ 4) * (‖Kpos‖ ^ 2 + ‖Kneg‖ ^ 2) := by
    have hnorm_f : ‖f‖ ^ 2 = (cfg.magnetoAcousticSpeed ^ 4)⁻¹ * ‖f_rep‖ ^ 2 := by
      dsimp only [f]
      rw [norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hCB.le, mul_pow]
      ring
    rw [hnorm_f]
    calc γ ^ 3 * ((cfg.magnetoAcousticSpeed ^ 4)⁻¹ * ‖f_rep‖ ^ 2)
        = (cfg.magnetoAcousticSpeed ^ 4)⁻¹ * (γ ^ 3 * ‖f_rep‖ ^ 2) := by ring
      _ ≤ (cfg.magnetoAcousticSpeed ^ 4)⁻¹ * (C * (‖Kpos‖ ^ 2 + ‖Kneg‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hest_rep (by positivity)
      _ = (C / cfg.magnetoAcousticSpeed ^ 4) * (‖Kpos‖ ^ 2 + ‖Kneg‖ ^ 2) := by ring
  refine ⟨f, hsol, hest, fun f' hf' ↦ ?_⟩
  have hrep' := (solvesPrintedFrontEq_iff_repaired_smul cfg Kpos Kneg f').mp hf'
  have heq := huniq_rep _ hrep'
  calc f' = ((cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ •
        (((cfg.magnetoAcousticSpeed : ℂ) ^ 2) • f') := (inv_smul_smul₀ hc_ne f').symm
    _ = ((cfg.magnetoAcousticSpeed : ℂ) ^ 2)⁻¹ • f_rep := by rw [heq]
    _ = f := rfl

/-! ### 6. Joint Intended-Domain Supersonic Non-Vacuity Witness -/

private lemma integral_exp_neg_mul_Ioo_zero_one {μ : ℂ} (hμ : 0 < μ.re) :
    (∫ y in Set.Ioo (0 : ℝ) 1, Complex.exp (-μ * (y : ℂ))) = (1 - Complex.exp (-μ)) / μ := by
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hμ; exact lt_irrefl 0 hμ
  have hderiv : ∀ y : ℝ,
      HasDerivAt (fun t : ℝ ↦ -μ⁻¹ * Complex.exp (-μ * (t : ℂ)))
        (Complex.exp (-μ * (y : ℂ))) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ -μ * (t : ℂ)) (-μ * 1) y := h1.const_mul (-μ)
    have h3 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ)))
        (Complex.exp (-μ * (y : ℂ)) * (-μ * 1)) y := (Complex.hasDerivAt_exp _).comp y h2
    convert h3.const_mul (-μ⁻¹) using 1
    field_simp [hμ_ne]
  have hint : IntervalIntegrable (fun y : ℝ ↦ Complex.exp (-μ * (y : ℂ))) volume 0 1 :=
    (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (-μ * (y : ℂ))).intervalIntegrable 0 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y) hint]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
  field_simp [hμ_ne]
  ring

private lemma one_sub_exp_neg_ne_zero {μ : ℂ} (hμ : 0 < μ.re) :
    1 - Complex.exp (-μ) ≠ 0 := by
  intro h0
  have hexp : Complex.exp (-μ) = 1 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖Complex.exp (-μ)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
    linarith
  rw [hexp, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma ae_laplace_lowerHalfFourierHat_zero {s γ : ℝ} [hγ : Fact (0 < γ)]
    (cfg : RectilinearConfig) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      (∫ y in Set.Ioi (0 : ℝ),
        Complex.exp (-muMinus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
          lowerHalfFourierHat (0 : LowerHalfSpaceSobolev s γ) ξ y) = 0 := by
  have hint := integrable_freqWeight_lowerHalfFourierHat (0 : LowerHalfSpaceSobolev s γ)
  have heq0 := integral_freqWeight_lowerHalfFourierHat_eq_norm_sq (0 : LowerHalfSpaceSobolev s γ)
  rw [norm_zero, zero_pow two_ne_zero] at heq0
  have hae0 : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s) *
        ∫ y in Set.Ioi (0 : ℝ),
          ‖lowerHalfFourierHat (0 : LowerHalfSpaceSobolev s γ) ξ y‖ ^ 2) =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun ξ ↦ ?_) hint).mp heq0
    exact mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (freqWeight_nonneg γ ξ) _)) (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [hae0, ae_memLp_lowerHalfFourierHat (0 : LowerHalfSpaceSobolev s γ)]
    with ξ hξ0 hmem
  have hre : 0 < (laplaceFreq γ ξ).re := by simpa using hγ.out
  have hcoef_ne : (2 * Real.pi)⁻¹ ^ 2 * freqWeight γ ξ ^ (2 * s) ≠ 0 :=
    mul_ne_zero (by positivity) (Real.rpow_pos_of_pos (freqWeight_pos hγ.out ξ) _).ne'
  have hint_sq0 : (∫ y in Set.Ioi (0 : ℝ),
      ‖lowerHalfFourierHat (0 : LowerHalfSpaceSobolev s γ) ξ y‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hξ0).resolve_left hcoef_ne
  have hcs := norm_integral_exp_neg_mul_Ioi_sq_le (re_muMinus_pos cfg (ξ 1) hre) hmem
  rw [hint_sq0, mul_zero] at hcs
  have hnorm0 : ‖∫ y in Set.Ioi (0 : ℝ),
      Complex.exp (-muMinus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
        lowerHalfFourierHat (0 : LowerHalfSpaceSobolev s γ) ξ y‖ = 0 := by
    nlinarith [norm_nonneg (∫ y in Set.Ioi (0 : ℝ),
      Complex.exp (-muMinus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
        lowerHalfFourierHat (0 : LowerHalfSpaceSobolev s γ) ξ y)]
  exact norm_eq_zero.mp hnorm0

private lemma ae_laplace_upperHalfSpaceWitness {s γ : ℝ} [hγ : Fact (0 < γ)]
    (cfg : RectilinearConfig) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      (∫ y in Set.Ioi (0 : ℝ),
        Complex.exp (-muPlus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
          upperHalfFourierHat (upperHalfSpaceWitness s γ) ξ y) =
        ((1 - Complex.exp (-muPlus cfg (laplaceFreq γ ξ) (ξ 1))) /
          muPlus cfg (laplaceFreq γ ξ) (ξ 1)) *
          dampedFourier (weightedSobolevWitness s γ) ξ := by
  let μpos := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let ν₂ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  let Kpos := upperHalfSpaceWitness s γ
  let w := weightedSobolevWitness s γ
  have hK_coe : (Kpos : ℝ → WeightedSobolevSpace s γ) =ᵐ[μpos]
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ w) := by
    dsimp only [Kpos]
    rw [upperHalfSpaceWitness_def]
    exact MeasureTheory.indicatorConstLp_coeFn
  have hd0 : dampedFourier (0 : WeightedSobolevSpace s γ) =ᵐ[ν₂] 0 := by
    rw [dampedFourier_def, WeightedSobolevSpace.dampedSobolev_zero]
    exact sobolevFourierHat_zero_ae s
  have hae_y : ∀ᵐ y ∂μpos, ∀ᵐ ξ ∂ν₂,
      upperHalfFourierHat Kpos ξ y =
        (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) y * dampedFourier w ξ := by
    filter_upwards [upperHalfFourierHat_ae_eq_dampedFourier Kpos, hK_coe] with y hy₁ hy₂
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · filter_upwards [hy₁] with ξ hξ
      rw [hξ, hy₂, Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul]
    · filter_upwards [hy₁, hd0] with ξ hξ h0ξ
      rw [hξ, hy₂, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul, h0ξ,
        Pi.zero_apply]
  have hm1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      upperHalfFourierHat Kpos p.2 p.1 :=
    (measurable_uncurry_upperHalfFourierHat Kpos).comp measurable_swap
  have hm2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) p.1 * dampedFourier w p.2 :=
    ((measurable_const.indicator measurableSet_Ioo).comp measurable_fst).mul
      ((measurable_dampedFourier w).comp measurable_snd)
  have hae_prod : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin 2) ∂(μpos.prod ν₂),
      upperHalfFourierHat Kpos p.2 p.1 =
        (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) p.1 * dampedFourier w p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm1 hm2)).mpr hae_y
  have hae_swap : ∀ᵐ q : EuclideanSpace ℝ (Fin 2) × ℝ ∂(ν₂.prod μpos),
      upperHalfFourierHat Kpos q.1 q.2 =
        (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) q.2 * dampedFourier w q.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_prod
  filter_upwards [Measure.ae_ae_of_ae_prod hae_swap] with ξ hξ
  have hre : 0 < (laplaceFreq γ ξ).re := by simpa using hγ.out
  have hμP := re_muPlus_pos cfg (ξ 1) hre
  have heq_int : (∫ y in Set.Ioi (0 : ℝ),
      Complex.exp (-muPlus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
        upperHalfFourierHat Kpos ξ y) =
      ∫ y in Set.Ioi (0 : ℝ),
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun y ↦ Complex.exp (-muPlus cfg (laplaceFreq γ ξ) (ξ 1) * (y : ℂ)) *
            dampedFourier w ξ) y := by
    refine integral_congr_ae (hξ.mono fun y hy ↦ ?_)
    dsimp only
    rw [hy]
    by_cases hm : y ∈ Set.Ioo (0 : ℝ) 1
    · simp [Set.indicator_of_mem hm]
    · simp [Set.indicator_of_notMem hm]
  rw [heq_int, MeasureTheory.integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self,
    integral_mul_const, integral_exp_neg_mul_Ioo_zero_one hμP]

/-- **Joint intended-domain supersonic non-vacuity witness**: there exist an explicit polytropic
rectilinear current-vortex sheet configuration `cfg` ($\gamma_{\mathrm{gas}} = 2$, $\dot{\rho} = 1$,
$\dot{v}_1^+ = 4$, $\dot{B}_2^\pm = 1 \neq 0$) satisfying the classical compressible inviscid MHD
equations on $\Omega^\pm$, the Kelvin–Helmholtz jump conditions across $\{x_3 = 0\}$, and the
supersonic stability condition $\sqrt{2} < M_B$, together with nonzero forcing data
`Kpos = upperHalfSpaceWitness 1 2` (`0 < ‖Kpos‖`) and `Kneg = 0` at `s = 1`, `γ = 2` (`1 ≤ γ`),
such that the unique solutions $f, f_{\mathrm{print}} \in H^2_2(\mathbb{R}^2)$ of
`SolvesRepairedFrontEq` and `SolvesPrintedFrontEq` both satisfy $0 < \|f\|$ and
$0 < \|f_{\mathrm{print}}\|$. -/
theorem exists_supersonic_transverseMHD_wellPosedness_witness :
    ∃ (cfg : RectilinearConfig),
      cfg.B₂Pos ≠ 0 ∧
      cfg.B₂Neg ≠ 0 ∧
      IsClassicalMHDSolutionOn (fun r ↦ r ^ (2 : ℝ)) Set.univ upperHalfSpace
        (fun _ _ ↦ cfg.ρ₀) (fun _ _ ↦ cfg.upperVelVec) (fun _ _ ↦ cfg.upperMagVec) ∧
      IsClassicalMHDSolutionOn (fun r ↦ r ^ (2 : ℝ)) Set.univ lowerHalfSpace
        (fun _ _ ↦ cfg.ρ₀) (fun _ _ ↦ cfg.lowerVelVec) (fun _ _ ↦ cfg.lowerMagVec) ∧
      (∀ t : ℝ, SatisfiesKHBoundary (fun r ↦ r ^ (2 : ℝ)) 0 t
        (fun _ _ ↦ cfg.ρ₀) (fun _ _ ↦ cfg.ρ₀)
        (fun _ _ ↦ cfg.upperVelVec) (fun _ _ ↦ cfg.lowerVelVec)
        (fun _ _ ↦ cfg.upperMagVec) (fun _ _ ↦ cfg.lowerMagVec)) ∧
      Real.sqrt 2 < cfg.machNumberB ∧
      ∃ (_ : Fact ((1 : ℝ) ≤ 2)),
        let Kpos : UpperHalfSpaceSobolev 1 2 := upperHalfSpaceWitness 1 2
        let Kneg : LowerHalfSpaceSobolev 1 2 := 0
        0 < ‖Kpos‖ ∧
        ∃ (f f_print : WeightedSobolevSpace (1 + 1) 2),
          SolvesRepairedFrontEq cfg Kpos Kneg f ∧
          0 < ‖f‖ ∧
          SolvesPrintedFrontEq cfg Kpos Kneg f_print ∧
          0 < ‖f_print‖ := by
  let cfg := RectilinearConfig.ofPolytropic 2 1 4 1 1 (by norm_num) zero_lt_one rfl
  have hc_sq : cfg.c ^ 2 = 2 := by
    change soundSpeed (fun r ↦ r ^ (2 : ℝ)) 1 ^ 2 = 2
    rw [soundSpeed_sq_eq_logSoundSpeedSq (by norm_num) zero_lt_one]
    simp
  have hCB_sq : cfg.magnetoAcousticSpeed ^ 2 = 3 := by
    rw [cfg.magnetoAcousticSpeed_sq, RectilinearConfig.magnetoAcousticSpeedSq_def,
      RectilinearConfig.alfvenSpeedSq_def, hc_sq]
    simp [cfg]; norm_num
  have hmach : Real.sqrt 2 < cfg.machNumberB := by
    rw [RectilinearConfig.machNumberB_def, lt_div_iff₀ cfg.magnetoAcousticSpeed_pos]
    have hlt : (Real.sqrt 2 * cfg.magnetoAcousticSpeed) ^ 2 < cfg.v₁Pos ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, hCB_sq]; simp [cfg]; norm_num
    have hv_pos : (0 : ℝ) ≤ cfg.v₁Pos := by simp [cfg]
    nlinarith [Real.sqrt_nonneg 2, cfg.magnetoAcousticSpeed_pos]
  have hBNeg : cfg.B₂Neg ≠ 0 := by
    intro h0
    have hsq := cfg.B₂Neg_sq_eq
    simp [cfg, h0] at hsq
  have : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  let Kpos : UpperHalfSpaceSobolev 1 2 := upperHalfSpaceWitness 1 2
  let Kneg : LowerHalfSpaceSobolev 1 2 := 0
  obtain ⟨_, _, hwell⟩ := front_wellPosedness hmach
  obtain ⟨f, hsol_f, _, _⟩ := hwell 1 2 Kpos Kneg
  obtain ⟨_, _, hwell_p⟩ := printed_front_wellPosedness hmach
  obtain ⟨f_print, hsol_p, _, _⟩ := hwell_p 1 2 Kpos Kneg
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hdf0 : dampedFourier f =ᵐ[volume] 0 := by
      rw [hf0, dampedFourier_def, WeightedSobolevSpace.dampedSobolev_zero]
      exact sobolevFourierHat_zero_ae (1 + 1)
    have hw_zero : dampedFourier (weightedSobolevWitness 1 2) =ᵐ[volume]
        dampedFourier (0 : WeightedSobolevSpace 1 2) := by
      have hd0 : dampedFourier (0 : WeightedSobolevSpace 1 2) =ᵐ[volume] 0 := by
        rw [dampedFourier_def, WeightedSobolevSpace.dampedSobolev_zero]
        exact sobolevFourierHat_zero_ae 1
      filter_upwards [(solvesRepairedFrontEq_iff cfg Kpos Kneg f).mp hsol_f, hdf0,
        ae_laplace_upperHalfSpaceWitness (s := 1) (γ := 2) cfg,
        ae_laplace_lowerHalfFourierHat_zero (s := 1) (γ := 2) cfg, hd0]
        with ξ heq hf0ξ hupξ hloξ hd0ξ
      rw [hf0ξ, Pi.zero_apply, mul_zero, zero_add, repaired_forcing_eq_g1_sub_g2,
        hupξ, hloξ, mul_zero, sub_zero] at heq
      have hre : 0 < (laplaceFreq 2 ξ).re := by simp
      have hμP_pos := re_muPlus_pos cfg (ξ 1) hre
      have hμM_pos := re_muMinus_pos cfg (ξ 1) hre
      have hμP_ne : muPlus cfg (laplaceFreq 2 ξ) (ξ 1) ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hμP_pos; exact lt_irrefl 0 hμP_pos
      have hμM_ne : muMinus cfg (laplaceFreq 2 ξ) (ξ 1) ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hμM_pos; exact lt_irrefl 0 hμM_pos
      have hsum_ne := muPlus_add_muMinus_ne_zero_of_re_pos cfg (ξ 1) hre
      have h1_ne := div_ne_zero hμM_ne hsum_ne
      have h2_ne := div_ne_zero (one_sub_exp_neg_ne_zero hμP_pos) hμP_ne
      rw [← mul_assoc] at heq
      have hwξ := (mul_eq_zero.mp heq).resolve_left (mul_ne_zero h1_ne h2_ne)
      rw [hwξ, hd0ξ, Pi.zero_apply]
    have hw_eq0 : weightedSobolevWitness 1 2 = 0 := eq_of_dampedFourier_ae_eq hw_zero
    have hw_pos := norm_weightedSobolevWitness_pos 1 2
    rw [hw_eq0, norm_zero] at hw_pos
    exact lt_irrefl 0 hw_pos
  have hfp_ne : f_print ≠ 0 := by
    intro hfp0
    have hrep0 : SolvesRepairedFrontEq cfg Kpos Kneg 0 := by
      have h := (solvesPrintedFrontEq_iff_repaired_smul cfg Kpos Kneg f_print).mp hsol_p
      rwa [hfp0, smul_zero] at h
    obtain ⟨f_u, _, _, huniq⟩ := hwell 1 2 Kpos Kneg
    exact hf_ne ((huniq f hsol_f).trans (huniq 0 hrep0).symm)
  refine ⟨cfg, by simp [cfg], hBNeg,
    cfg.isClassicalMHDSolutionOn_upper _ _,
    cfg.isClassicalMHDSolutionOn_lower _ _,
    cfg.satisfiesKHBoundary _,
    hmach, this,
    norm_upperHalfSpaceWitness_pos 1 2,
    f, f_print, hsol_f, norm_pos_iff.mpr hf_ne, hsol_p, norm_pos_iff.mpr hfp_ne⟩

end Papers.arxiv_2504_18303
