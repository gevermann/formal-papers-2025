module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tino Laidin, "A space-time hybrid parareal
   method for kinetic equations in the diffusive scaling", arXiv:2511.13386,
   https://arxiv.org/abs/2511.13386. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.MultiscaleParareal
public import Papers.arxiv_2511_13386.ChapmanEnskog
public import Papers.arxiv_2511_13386.DiscreteSchemes

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiscale Kinetic Parareal Algorithm, Mass Conservation, and Parallel Cost Model

This module formalizes the multiscale parallel-in-time algorithm, its discrete mass
conservation theorem, and the parallel runtime model from Sections 3 and 4 of Tino Laidin,
*A space-time hybrid parareal method for kinetic equations in the diffusive scaling*
(`arXiv:2511.13386`):
1. The discrete lifting operator
   $(\mathcal{L}^L \rho)_{ij} = \sum_{l=1}^L \varepsilon^l h^{(l)}_{ij}$ (`Section 3.3`) and
   preservation of discrete zero velocity mass $\langle (\mathcal{L}^L \rho)_i \rangle_\Delta = 0$.
2. The multiscale kinetic parareal iteration (`Algorithm 1`) constructed on
   `NumericalAnalysis.multiscalePararealIter`, coupling the coarse drift-diffusion solver
   $\mathcal{S}^0$ with the lifted hybrid micro-macro solver $\mathcal{S}^{\mathrm{HMM}}$ via the
   sequential predictor-corrector recurrence $\mathcal{S}^0(\rho^{n-1,k+1}) + \Delta^{n,k}$,
   together with the literal Jacobi-like update variant `literalAlgo1Iter` printed on Algorithm 1
   line 14 (cf. `Errata.lean`).
3. **Lemma 1 (`Conservation of mass`)**: exact discrete mass conservation
   $m^{n,k+1} = m^{0,0}$ for all $k \ge 0$ and all $n \in \{0, \dots, N_g\}$ under exact mass
   conservation of $\mathcal{S}^{\mathrm{HMM}}$, together with end-to-end instantiation on the
   concrete schemes of `DiscreteSchemes.lean` and finite-horizon convergence in $N_g$ iterations.
4. The ideal parallel runtime formula $T_{\mathrm{Parareal}}$ and exact integer iteration threshold
   $k \le \lfloor R_{\mathrm{opt}} \rfloor$ (together with the necessary ceiling bound
   $k \le \lceil R_{\mathrm{opt}} \rceil$) for speedup over a sequential kinetic simulation
   (`Section 4`; cf. `Errata.lean`).

## Main declarations

- `discreteLifting`, `quad_discreteLifting_eq_zero`: discrete Chapman-Enskog lifting operator
  and discrete zero-mass preservation.
- `MacroDensity`, `KineticMicroMacroState`, `multiscaleKineticParareal`, `literalAlgo1Iter`:
  macroscopic and micro-macro state spaces and multiscale kinetic parareal iterates.
- `discreteMass`, `discreteMass_multiscaleKineticParareal_zero_node`,
  `discreteMass_pararealStep_eq`, `lemma_massCons`, `lemma_massCons_of_concrete_schemes`,
  `multiscaleKineticParareal_converges_in_horizon`: discrete mass functional, Lemma 1
  (`m^{n,k+1} = m^{0,0}`), concrete scheme mass conservation, and finite-horizon convergence.
- `pararealIdealRuntime`, `pararealOptimalIterRatio`, `pararealIdealRuntime_le_iff_le_ratio`,
  `pararealIdealRuntime_le_iff_le_floor`, `pararealIdealRuntime_le_imp_le_ceil`: ideal parallel
  runtime and optimal iteration bound.

## Source correspondence

- Section 3.2–3.3, Definition 1 and discrete lifting (`SpaceTimeHybrid.tex`,
  lines 416–430): `discreteLifting`, `quad_discreteLifting_eq_zero`.
- Section 3.3, Algorithm 1 (`SpaceTimeHybrid.tex`, lines 436–462): `multiscaleKineticParareal`,
  `literalAlgo1Iter`.
- Section 3.3, Lemma 1 (`SpaceTimeHybrid.tex`, lines 464–492):
  `discreteMass`, `lemma_massCons`, `lemma_massCons_of_concrete_schemes`.
- Section 4 runtime and optimal iteration bound (`SpaceTimeHybrid.tex`, lines 505–517):
  `pararealIdealRuntime`, `pararealOptimalIterRatio`, `pararealIdealRuntime_le_iff_le_floor`.
-/

@[expose] public section

namespace Papers.arxiv_2511_13386

section DiscreteLiftingAndAlgorithm

/-- Macroscopic discrete density vector $(\rho_i)_{i \in \mathrm{ZMod}\, N_x}$. -/
abbrev MacroDensity (N_x : ℕ) := ZMod N_x → ℝ

/-- Coupled micro-macro phase-space state $(\rho, g)$ combining macroscopic density $\rho$ and
kinetic velocity perturbation $g$. -/
abbrev KineticMicroMacroState (N_x N_v : ℕ) :=
  (ZMod N_x → ℝ) × (ZMod N_x → VelIdx N_v → ℝ)

/-- Discrete lifting operator $(\mathcal{L}^L \rho)_{ij} = \sum_{l=1}^L \varepsilon^l h^{(l)}_{ij}$
(`Section 3.3`, line 428) applied to the discrete local Maxwellian $f_{0,ij} = \rho_i M_j$. -/
def discreteLifting {N_x N_v : ℕ}
    (dt T : (ZMod N_x → VelIdx N_v → ℝ) → (ZMod N_x → VelIdx N_v → ℝ))
    (L : ℕ) (ε : ℝ) (M : VelIdx N_v → ℝ) (ρ : MacroDensity N_x) :
    ZMod N_x → VelIdx N_v → ℝ :=
  liftingOp dt T L ε (fun i j ↦ ρ i * M j)

/-- Discrete zero-mass property of `discreteLifting` (`Section 3.3`, line 430): if every discrete
Chapman-Enskog corrector $h^{(l)}_i$ has zero discrete velocity integral
$\langle h^{(l)}_i \rangle_\Delta = 0$ for $1 \le l \le L$, then
$\langle (\mathcal{L}^L \rho)_i \rangle_\Delta = 0$ at every spatial cell $i$. -/
theorem quad_discreteLifting_eq_zero {N_x N_v : ℕ}
    (dt T : (ZMod N_x → VelIdx N_v → ℝ) → (ZMod N_x → VelIdx N_v → ℝ))
    (L : ℕ) (ε dv : ℝ) (M : VelIdx N_v → ℝ) (ρ : MacroDensity N_x)
    (i : ZMod N_x)
    (h_corr : ∀ l ∈ Finset.Icc 1 L,
      velQuad dv (chapmanEnskogCorrector dt T (fun k j ↦ ρ k * M j) l i) = 0) :
    velQuad dv (discreteLifting dt T L ε M ρ i) = 0 := by
  let quadAt : (ZMod N_x → VelIdx N_v → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ velQuad dv (g i)
      map_add' := fun g₁ g₂ ↦ velQuad_add dv (g₁ i) (g₂ i)
      map_smul' := fun c g ↦ velQuad_const_mul dv c (g i) }
  exact map_liftingOp_eq_zero dt T L ε (fun k j ↦ ρ k * M j) quadAt h_corr

/-- Multiscale kinetic parareal iteration (`Algorithm 1`, `\label{algo:paraMS}`):
couples a coarse macroscopic propagator $G_n : \mathrm{MacroDensity}\, N_x \to
\mathrm{MacroDensity}\, N_x$ (the drift-diffusion solver $\mathcal{S}^0$) with a fine
micro-macro propagator $F_n : \mathrm{KineticMicroMacroState}\, N_x\, N_v \to
\mathrm{KineticMicroMacroState}\, N_x\, N_v$ (the hybrid solver $\mathcal{S}^{\mathrm{HMM}}$)
via lifting $\rho \mapsto (\rho, \mathcal{L}_n(\rho))$ and macroscopic projection
$(\rho, g) \mapsto \rho$. -/
def multiscaleKineticParareal {N_x N_v : ℕ}
    (G : ℕ → MacroDensity N_x → MacroDensity N_x)
    (F : ℕ → KineticMicroMacroState N_x N_v → KineticMicroMacroState N_x N_v)
    (lift : ℕ → MacroDensity N_x → (ZMod N_x → VelIdx N_v → ℝ))
    (ρ₀ : MacroDensity N_x) : ℕ → ℕ → MacroDensity N_x :=
  NumericalAnalysis.multiscalePararealIter G F
    (fun n ρ ↦ (ρ, lift n ρ)) (fun _ s ↦ s.1) ρ₀

/-- Unfolding of `multiscaleKineticParareal`. -/
lemma multiscaleKineticParareal_def {N_x N_v : ℕ}
    (G : ℕ → MacroDensity N_x → MacroDensity N_x)
    (F : ℕ → KineticMicroMacroState N_x N_v → KineticMicroMacroState N_x N_v)
    (lift : ℕ → MacroDensity N_x → (ZMod N_x → VelIdx N_v → ℝ))
    (ρ₀ : MacroDensity N_x) :
    multiscaleKineticParareal G F lift ρ₀ =
      NumericalAnalysis.multiscalePararealIter G F
        (fun n ρ ↦ (ρ, lift n ρ)) (fun _ s ↦ s.1) ρ₀ := rfl

/-- Literal Jacobi-like recurrence written on line 14 of `Algorithm 1` (`SpaceTimeHybrid.tex`,
line 454): $\rho^{n, 0} = \mathcal{T}_G(\rho_0)(n)$ and
$\rho^{n+1, k+1} = G_n(\rho^{n, k}) + (F_n(\rho^{n, k}, \mathcal{L}_n(\rho^{n, k})).1 -
G_n(\rho^{n, k}))$. -/
def literalAlgo1Iter {N_x N_v : ℕ}
    (G : ℕ → MacroDensity N_x → MacroDensity N_x)
    (F : ℕ → KineticMicroMacroState N_x N_v → KineticMicroMacroState N_x N_v)
    (lift : ℕ → MacroDensity N_x → (ZMod N_x → VelIdx N_v → ℝ))
    (ρ₀ : MacroDensity N_x) : ℕ → ℕ → MacroDensity N_x
  | 0 => seqTraj G ρ₀
  | k + 1 => fun n ↦
    match n with
    | 0 => ρ₀
    | m + 1 =>
      let prev := literalAlgo1Iter G F lift ρ₀ k m
      G m prev + ((F m (prev, lift m prev)).1 - G m prev)

/-- Zeroth outer iterate of `literalAlgo1Iter` is the coarse sequential trajectory. -/
lemma literalAlgo1Iter_zero {N_x N_v : ℕ}
    (G : ℕ → MacroDensity N_x → MacroDensity N_x)
    (F : ℕ → KineticMicroMacroState N_x N_v → KineticMicroMacroState N_x N_v)
    (lift : ℕ → MacroDensity N_x → (ZMod N_x → VelIdx N_v → ℝ))
    (ρ₀ : MacroDensity N_x) :
    literalAlgo1Iter G F lift ρ₀ 0 = seqTraj G ρ₀ := rfl

/-- Step evaluation of `literalAlgo1Iter` at outer iteration `k + 1` and time node `m + 1`. -/
lemma literalAlgo1Iter_succ_succ {N_x N_v : ℕ}
    (G : ℕ → MacroDensity N_x → MacroDensity N_x)
    (F : ℕ → KineticMicroMacroState N_x N_v → KineticMicroMacroState N_x N_v)
    (lift : ℕ → MacroDensity N_x → (ZMod N_x → VelIdx N_v → ℝ))
    (ρ₀ : MacroDensity N_x) (k m : ℕ) :
    literalAlgo1Iter G F lift ρ₀ (k + 1) (m + 1) =
      let prev := literalAlgo1Iter G F lift ρ₀ k m
      G m prev + ((F m (prev, lift m prev)).1 - G m prev) := rfl

end DiscreteLiftingAndAlgorithm

section ConservationOfMass

/-- Total discrete spatial mass $m(\rho) = \sum_{i \in \mathrm{ZMod}\, N_x} \rho_i \, \Delta x$
(`Lemma 1`, line 467). -/
def discreteMass {N_x : ℕ} [NeZero N_x] (dx : ℝ) (ρ : MacroDensity N_x) : ℝ :=
  ∑ i : ZMod N_x, ρ i * dx

/-- Linearity of `discreteMass` with respect to addition of density fields. -/
lemma discreteMass_add {N_x : ℕ} [NeZero N_x] (dx : ℝ) (ρ₁ ρ₂ : MacroDensity N_x) :
    discreteMass dx (ρ₁ + ρ₂) = discreteMass dx ρ₁ + discreteMass dx ρ₂ := by
  simp [discreteMass, add_mul, Finset.sum_add_distrib]

/-- Linearity of `discreteMass` with respect to subtraction of density fields. -/
lemma discreteMass_sub {N_x : ℕ} [NeZero N_x] (dx : ℝ) (ρ₁ ρ₂ : MacroDensity N_x) :
    discreteMass dx (ρ₁ - ρ₂) = discreteMass dx ρ₁ - discreteMass dx ρ₂ := by
  simp [discreteMass, sub_mul, Finset.sum_sub_distrib]

/-- Sequential trajectory mass conservation: if every step propagator $\Phi_n$ preserves
`discreteMass dx`, then $\mathcal{T}_\Phi(\rho_0)(n)$ has mass `discreteMass dx ρ₀` for all $n$. -/
theorem discreteMass_seqTraj_eq {N_x : ℕ} [NeZero N_x] (dx : ℝ)
    (Φ : ℕ → MacroDensity N_x → MacroDensity N_x)
    (hΦ : ∀ n ρ, discreteMass dx (Φ n ρ) = discreteMass dx ρ)
    (ρ₀ : MacroDensity N_x) (n : ℕ) :
    discreteMass dx (seqTraj Φ ρ₀ n) = discreteMass dx ρ₀ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [seqTraj_succ, hΦ, ih]

/-- Single parareal sweep mass conservation: if $G_n$ and $F_n$ preserve `discreteMass dx` and
the input sequence $y$ has constant mass $m_0$ at every time node $n$, then `pararealStep G F ρ₀ y`
also has mass $m_0$ at every time node $n$ (`Lemma 1`, lines 484-491). -/
theorem discreteMass_pararealStep_eq {N_x : ℕ} [NeZero N_x] (dx : ℝ)
    (G F : ℕ → MacroDensity N_x → MacroDensity N_x)
    (hG : ∀ n ρ, discreteMass dx (G n ρ) = discreteMass dx ρ)
    (hF : ∀ n ρ, discreteMass dx (F n ρ) = discreteMass dx ρ)
    (ρ₀ : MacroDensity N_x) (y : ℕ → MacroDensity N_x)
    (hy0 : discreteMass dx ρ₀ = discreteMass dx (y 0))
    (hy : ∀ n, discreteMass dx (y n) = discreteMass dx (y 0)) (n : ℕ) :
    discreteMass dx (pararealStep G F ρ₀ y n) = discreteMass dx (y 0) := by
  induction n with
  | zero =>
    rw [pararealStep_zero, ← hy0]
  | succ m ih =>
    rw [pararealStep_succ, discreteMass_add, discreteMass_sub, hG, ih, hF, hG, hy m]
    ring

/-- Initial-time mass invariance (`\label{eq:massInit}`, line 477): at $t^0$ ($n = 0$),
$m^{0, k} = m^{0, 0}$ for every parareal iteration $k \ge 0$. -/
theorem discreteMass_multiscaleKineticParareal_zero_node {N_x N_v : ℕ} [NeZero N_x] (dx : ℝ)
    (G : ℕ → MacroDensity N_x → MacroDensity N_x)
    (F : ℕ → KineticMicroMacroState N_x N_v → KineticMicroMacroState N_x N_v)
    (lift : ℕ → MacroDensity N_x → (ZMod N_x → VelIdx N_v → ℝ))
    (ρ₀ : MacroDensity N_x) (k : ℕ) :
    discreteMass dx (multiscaleKineticParareal G F lift ρ₀ k 0) = discreteMass dx ρ₀ := by
  cases k with
  | zero =>
    rw [multiscaleKineticParareal, NumericalAnalysis.multiscalePararealIter_zero, seqTraj_zero]
  | succ k =>
    rw [multiscaleKineticParareal, NumericalAnalysis.multiscalePararealIter_succ,
      pararealStep_zero]

/-- **Lemma 1 (`Conservation of mass`, `\label{lem:massCons}`, `\label{eq:MassCons}`)**:
Let $(\rho_i^{n,k})$ be generated by the multiscale kinetic parareal algorithm (`Algorithm 1`)
with coarse drift-diffusion solver $G$ and fine hybrid solver $F$. Assuming exact discrete mass
conservation of $G$ and of the hybrid scheme $F$ (`\label{eq:schemeCons}`), for all $k \ge 0$
(in particular all $k > 0$) and all $n \in \{0, \dots, N_g\}$,
$$m^{n, k+1} = m^{0, 0}.$$ -/
theorem lemma_massCons {N_x N_v : ℕ} [NeZero N_x] (dx : ℝ)
    (G : ℕ → MacroDensity N_x → MacroDensity N_x)
    (F : ℕ → KineticMicroMacroState N_x N_v → KineticMicroMacroState N_x N_v)
    (lift : ℕ → MacroDensity N_x → (ZMod N_x → VelIdx N_v → ℝ))
    (hG : ∀ n ρ, discreteMass dx (G n ρ) = discreteMass dx ρ)
    (hF : ∀ n ρ, discreteMass dx (F n (ρ, lift n ρ)).1 = discreteMass dx ρ)
    (ρ₀ : MacroDensity N_x) (N_g k n : ℕ) (_hn : n ≤ N_g) :
    discreteMass dx (multiscaleKineticParareal G F lift ρ₀ (k + 1) n) =
      discreteMass dx ρ₀ := by
  have hall (m : ℕ) :
      ∀ j, discreteMass dx (multiscaleKineticParareal G F lift ρ₀ m j) = discreteMass dx ρ₀ := by
    induction m with
    | zero =>
      intro j
      rw [multiscaleKineticParareal, NumericalAnalysis.multiscalePararealIter_zero]
      exact discreteMass_seqTraj_eq dx G hG ρ₀ j
    | succ m ih =>
      intro j
      rw [multiscaleKineticParareal, NumericalAnalysis.multiscalePararealIter_succ]
      have h0 : discreteMass dx (multiscaleKineticParareal G F lift ρ₀ m 0) =
          discreteMass dx ρ₀ := ih 0
      have hF' : ∀ r (u : MacroDensity N_x),
          discreteMass dx
            (NumericalAnalysis.multiscaleFineProp (fun _ s ↦ s.1) F (fun q w ↦ (w, lift q w)) r u) =
          discreteMass dx u := fun r u ↦ hF r u
      have hstep := discreteMass_pararealStep_eq dx G
        (NumericalAnalysis.multiscaleFineProp (fun _ s ↦ s.1) F (fun r u ↦ (u, lift r u)))
        hG hF' ρ₀ (multiscaleKineticParareal G F lift ρ₀ m) h0.symm
        (fun r ↦ (ih r).trans h0.symm) j
      exact hstep.trans h0
  exact hall (k + 1) n

/-- End-to-end concrete mass conservation of `multiscaleKineticParareal` instantiated with the
concrete drift-diffusion solver `limitDensityStep` ($\mathcal{S}^0$) and hybrid solver
`hybridDensityStep` ($\mathcal{S}^{\mathrm{HMM}}$) under interface flux matching. -/
theorem lemma_massCons_of_concrete_schemes {N_x N_v : ℕ} [NeZero N_x]
    (ε m2 dt dx dv : ℝ)
    (regime : ℕ → ZMod N_x → DomainRegime)
    (ξ : VelIdx N_v → ℝ)
    (g_step : ℕ → MacroDensity N_x → (ZMod N_x → VelIdx N_v → ℝ))
    (J_step : ℕ → MacroDensity N_x → (ZMod N_x → ℝ))
    (lift : ℕ → MacroDensity N_x → (ZMod N_x → VelIdx N_v → ℝ))
    (hmatch : ∀ n (ρ : MacroDensity N_x) (i : ZMod N_x),
      hybridInterfaceFlux ε m2 dv (fun _ ↦ regime n i) ξ (g_step n ρ) (J_step n ρ) (i - 1) =
        hybridInterfaceFlux ε m2 dv (regime n) ξ (g_step n ρ) (J_step n ρ) (i - 1))
    (ρ₀ : MacroDensity N_x) (k n : ℕ) :
    discreteMass dx
      (multiscaleKineticParareal
        (fun r ρ ↦ limitDensityStep m2 dt dx ρ (J_step r ρ))
        (fun r s ↦
          (hybridDensityStep ε m2 dt dx dv (regime r) ξ s.1 (g_step r s.1) (J_step r s.1),
            g_step r s.1))
        lift ρ₀ (k + 1) n) =
      discreteMass dx ρ₀ := by
  refine lemma_massCons dx _ _ lift ?_ ?_ ρ₀ n k n le_rfl
  · intro r ρ
    exact mass_limitDensityStep_eq m2 dt dx ρ (J_step r ρ)
  · intro r ρ
    exact mass_hybridDensityStep_eq_of_fluxMatched ε m2 dt dx dv (regime r) ξ ρ
      (g_step r ρ) (J_step r ρ) (hmatch r ρ)

/-- Discrete mass variation
$\Delta m^n = \sum_{i \in \mathrm{ZMod}\, N_x} (\rho^n_i - \rho^0_i)\Delta x$
(`Section 5.3`, equation at line 667). -/
def discreteMassVariation {N_x : ℕ} [NeZero N_x] (dx : ℝ)
    (ρ_n ρ_0 : MacroDensity N_x) : ℝ :=
  ∑ i : ZMod N_x, (ρ_n i - ρ_0 i) * dx

/-- `discreteMassVariation` equals `discreteMass dx ρ_n - discreteMass dx ρ_0`. -/
lemma discreteMassVariation_eq_sub {N_x : ℕ} [NeZero N_x] (dx : ℝ)
    (ρ_n ρ_0 : MacroDensity N_x) :
    discreteMassVariation dx ρ_n ρ_0 = discreteMass dx ρ_n - discreteMass dx ρ_0 := by
  simp [discreteMassVariation, discreteMass, sub_mul, Finset.sum_sub_distrib]

/-- When `discreteMass dx ρ_n = discreteMass dx ρ_0`, the discrete mass variation vanishes
identically (`Section 5.3`, line 669). -/
theorem discreteMassVariation_eq_zero_of_mass_eq {N_x : ℕ} [NeZero N_x] (dx : ℝ)
    {ρ_n ρ_0 : MacroDensity N_x} (hm : discreteMass dx ρ_n = discreteMass dx ρ_0) :
    discreteMassVariation dx ρ_n ρ_0 = 0 := by
  rw [discreteMassVariation_eq_sub, hm, sub_self]

/-- The literal update `literalAlgo1Iter` from `Algorithm 1` line 14 also conserves total
discrete mass at every outer iteration $k$ and time slice $n$. -/
theorem discreteMass_literalAlgo1Iter_eq {N_x N_v : ℕ} [NeZero N_x] (dx : ℝ)
    (G : ℕ → MacroDensity N_x → MacroDensity N_x)
    (F : ℕ → KineticMicroMacroState N_x N_v → KineticMicroMacroState N_x N_v)
    (lift : ℕ → MacroDensity N_x → (ZMod N_x → VelIdx N_v → ℝ))
    (hG : ∀ n ρ, discreteMass dx (G n ρ) = discreteMass dx ρ)
    (hF : ∀ n ρ, discreteMass dx (F n (ρ, lift n ρ)).1 = discreteMass dx ρ)
    (ρ₀ : MacroDensity N_x) (k n : ℕ) :
    discreteMass dx (literalAlgo1Iter G F lift ρ₀ k n) = discreteMass dx ρ₀ := by
  induction k generalizing n with
  | zero =>
    exact discreteMass_seqTraj_eq dx G hG ρ₀ n
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ m =>
      dsimp only [literalAlgo1Iter]
      rw [discreteMass_add, discreteMass_sub, hG, hF]
      ring_nf
      exact ih m

/-- Exact finite-horizon convergence of `multiscaleKineticParareal`: after $k \ge N_g$ parareal
iterations, the multiscale parareal solution agrees identically with the sequential hybrid
trajectory at every coarse time node $n \le N_g$. -/
theorem multiscaleKineticParareal_converges_in_horizon {N_x N_v : ℕ}
    (G : ℕ → MacroDensity N_x → MacroDensity N_x)
    (F : ℕ → KineticMicroMacroState N_x N_v → KineticMicroMacroState N_x N_v)
    (lift : ℕ → MacroDensity N_x → (ZMod N_x → VelIdx N_v → ℝ))
    (ρ₀ : MacroDensity N_x) {N_g k : ℕ} (hNk : N_g ≤ k) {n : ℕ} (hn : n ≤ N_g) :
    multiscaleKineticParareal G F lift ρ₀ k n =
      seqTraj (NumericalAnalysis.multiscaleFineProp (fun _ s ↦ s.1) F (fun r u ↦ (u, lift r u)))
        ρ₀ n :=
  NumericalAnalysis.multiscalePararealIter_eq_seqTraj_of_horizon
    G F (fun r ρ ↦ (ρ, lift r ρ)) (fun _ s ↦ s.1) ρ₀ hNk hn

end ConservationOfMass

section ParallelCostModel

/-- Ideal parallel runtime $T_{\mathrm{Parareal}}$ of `Algorithm 1` on $N_p$ threads with $N_g$
sub-time intervals and $k$ parareal iterations (`Section 4`, line 508):
$$T_{\mathrm{Parareal}} = T_{\mathrm{Fluid}} +
  N_g k \left(\frac{T_{\mathrm{Lift}} + T_{\mathrm{HMM}} + T_{\mathrm{Fluid}}}{N_p}
    + T_{\mathrm{Fluid}}\right).$$ -/
noncomputable def pararealIdealRuntime (Ng Np k : ℕ) (TFluid TLift THMM : ℝ) : ℝ :=
  TFluid + (Ng : ℝ) * (k : ℝ) * ((TLift + THMM + TFluid) / (Np : ℝ) + TFluid)

/-- Unfolding of `pararealIdealRuntime`. -/
lemma pararealIdealRuntime_def (Ng Np k : ℕ) (TFluid TLift THMM : ℝ) :
    pararealIdealRuntime Ng Np k TFluid TLift THMM =
      TFluid + (Ng : ℝ) * (k : ℝ) * ((TLift + THMM + TFluid) / (Np : ℝ) + TFluid) := rfl

/-- Critical real iteration ratio $R_{\mathrm{opt}}$ from `Section 4` (line 516):
$$R_{\mathrm{opt}} = \frac{N_g T_{\mathrm{HMM}} - T_{\mathrm{Fluid}}}{N_g
  \left(\frac{T_{\mathrm{Lift}} + T_{\mathrm{HMM}} + T_{\mathrm{Fluid}}}{N_p}
    + T_{\mathrm{Fluid}}\right)}.$$ -/
noncomputable def pararealOptimalIterRatio (Ng Np : ℕ) (TFluid TLift THMM : ℝ) : ℝ :=
  ((Ng : ℝ) * THMM - TFluid) /
    ((Ng : ℝ) * ((TLift + THMM + TFluid) / (Np : ℝ) + TFluid))

/-- Unfolding of `pararealOptimalIterRatio`. -/
lemma pararealOptimalIterRatio_def (Ng Np : ℕ) (TFluid TLift THMM : ℝ) :
    pararealOptimalIterRatio Ng Np TFluid TLift THMM =
      ((Ng : ℝ) * THMM - TFluid) /
        ((Ng : ℝ) * ((TLift + THMM + TFluid) / (Np : ℝ) + TFluid)) := rfl

/-- Exact real-valued equivalence for the parallel speedup inequality
$T_{\mathrm{Parareal}} \le N_g T_{\mathrm{HMM}}$ (`Section 4`, lines 512-516). -/
theorem pararealIdealRuntime_le_iff_le_ratio {Ng Np k : ℕ} (hNg : 0 < Ng) (hNp : 0 < Np)
    {TFluid TLift THMM : ℝ} (hFluid : 0 < TFluid) (hLift : 0 ≤ TLift) (hHMM : 0 ≤ THMM) :
    pararealIdealRuntime Ng Np k TFluid TLift THMM ≤ (Ng : ℝ) * THMM ↔
      (k : ℝ) ≤ pararealOptimalIterRatio Ng Np TFluid TLift THMM := by
  unfold pararealIdealRuntime pararealOptimalIterRatio
  have hNgR : (0 : ℝ) < (Ng : ℝ) := Nat.cast_pos.mpr hNg
  have hNpR : (0 : ℝ) < (Np : ℝ) := Nat.cast_pos.mpr hNp
  have hstep_pos : 0 < (TLift + THMM + TFluid) / (Np : ℝ) + TFluid := by
    positivity
  have hden_pos : 0 < (Ng : ℝ) * ((TLift + THMM + TFluid) / (Np : ℝ) + TFluid) :=
    mul_pos hNgR hstep_pos
  rw [le_div_iff₀ hden_pos]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- Sharp integer equivalence: for $k \in \mathbb{N}$,
$T_{\mathrm{Parareal}} \le N_g T_{\mathrm{HMM}}$ holds if and only if
$(k : \mathbb{Z}) \le \lfloor R_{\mathrm{opt}} \rfloor$. -/
theorem pararealIdealRuntime_le_iff_le_floor {Ng Np k : ℕ} (hNg : 0 < Ng) (hNp : 0 < Np)
    {TFluid TLift THMM : ℝ} (hFluid : 0 < TFluid) (hLift : 0 ≤ TLift) (hHMM : 0 ≤ THMM) :
    pararealIdealRuntime Ng Np k TFluid TLift THMM ≤ (Ng : ℝ) * THMM ↔
      (k : ℤ) ≤ ⌊pararealOptimalIterRatio Ng Np TFluid TLift THMM⌋ := by
  rw [pararealIdealRuntime_le_iff_le_ratio hNg hNp hFluid hLift hHMM, Int.le_floor]
  norm_cast

/-- Necessary bound with ceiling (`Section 4`, line 516):
$T_{\mathrm{Parareal}} \le N_g T_{\mathrm{HMM}}$ implies
$(k : \mathbb{Z}) \le \lceil R_{\mathrm{opt}} \rceil$. -/
theorem pararealIdealRuntime_le_imp_le_ceil {Ng Np k : ℕ} (hNg : 0 < Ng) (hNp : 0 < Np)
    {TFluid TLift THMM : ℝ} (hFluid : 0 < TFluid) (hLift : 0 ≤ TLift) (hHMM : 0 ≤ THMM)
    (h : pararealIdealRuntime Ng Np k TFluid TLift THMM ≤ (Ng : ℝ) * THMM) :
    (k : ℤ) ≤ ⌈pararealOptimalIterRatio Ng Np TFluid TLift THMM⌉ := by
  have hfl : (k : ℤ) ≤ ⌊pararealOptimalIterRatio Ng Np TFluid TLift THMM⌋ :=
    (pararealIdealRuntime_le_iff_le_floor hNg hNp hFluid hLift hHMM).mp h
  exact hfl.trans (Int.floor_le_ceil _)

end ParallelCostModel

end Papers.arxiv_2511_13386
