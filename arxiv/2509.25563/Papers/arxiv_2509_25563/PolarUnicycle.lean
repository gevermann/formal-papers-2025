module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Velimir Todorovski, Miroslav
   Krstić, "Inverse Optimal Feedback and Gain Margins for Unicycle Stabilization",
   arXiv:2509.25563, https://arxiv.org/abs/2509.25563v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar Unicycle Kinematics and Global Strict Control Lyapunov Function

This module formalizes Section II of Kim, Todorovski, and Krstić (*Inverse Optimal Feedback and
Gain Margins for Unicycle Stabilization*, `arXiv:2509.25563v1`) under standard Lean axioms:

- **Polar unicycle kinematics**: state carrier `PolarState := EuclideanSpace ℝ (Fin 3)` with
  coordinates $(\rho, \delta, \gamma)$, input vector fields $g_1, g_2$, the desingularized vector
  field $\bar{g}_1 = \rho g_1$, and the Cartesian-to-polar kinematic bridge
  `hasDerivAt_mkPolarState_of_cartesian`.
- **Global strict CLF**: the smooth positive definite, radially unbounded Lyapunov function
  $$V(\rho, \delta, \gamma) = \rho^2 + \delta^2 +
    \left(\gamma + \tfrac{1}{2}\arctan(2\delta)\right)^2,$$
  explicit quadratic $\mathcal{K}_\infty$ sandwich bounds
  $\frac{1}{3}\|\Xi\|^2 \le V(\Xi) \le 3\|\Xi\|^2$, and radial unboundedness along
  `Bornology.cobounded PolarState`.
- **Desingularized Lie derivatives and strict CLF property**: exact Fréchet derivative of $V$,
  closed-form identities for $-L_{\bar{g}_1}V/2$ and $-L_{g_2}V/2$, the characterization
  $L_{\bar{g}_1}V(\Xi) = L_{g_2}V(\Xi) = 0 \iff \Xi = 0$, and the strict CLF property on
  $\{\rho > 0\} \times \mathbb{R}^2$.
-/

@[expose] public section

namespace Papers.arxiv_2509_25563

open Filter Topology

/-! ### Polar State Space -/

/-- State space $\mathbb{R}^3$ for the unicycle in polar coordinates $(\rho, \delta, \gamma)$,
equipped with the standard Euclidean inner-product norm. -/
abbrev PolarState := EuclideanSpace ℝ (Fin 3)

/-- Radial distance coordinate $\rho$ of a polar unicycle state. -/
def rho (Ξ : PolarState) : ℝ := Ξ 0

/-- Polar angle coordinate $\delta$ of a polar unicycle state. -/
def delta (Ξ : PolarState) : ℝ := Ξ 1

/-- Line-of-sight angle coordinate $\gamma$ of a polar unicycle state. -/
def gamma (Ξ : PolarState) : ℝ := Ξ 2

/-- Construct a polar unicycle state from its coordinates $(\rho, \delta, \gamma)$. -/
def mkPolarState (ρ δ γ : ℝ) : PolarState := !₂[ρ, δ, γ]

theorem rho_def (Ξ : PolarState) : rho Ξ = Ξ 0 := rfl

theorem delta_def (Ξ : PolarState) : delta Ξ = Ξ 1 := rfl

theorem gamma_def (Ξ : PolarState) : gamma Ξ = Ξ 2 := rfl

theorem mkPolarState_def (ρ δ γ : ℝ) : mkPolarState ρ δ γ = !₂[ρ, δ, γ] := rfl

@[simp]
theorem rho_mkPolarState (ρ δ γ : ℝ) : rho (mkPolarState ρ δ γ) = ρ := rfl

@[simp]
theorem delta_mkPolarState (ρ δ γ : ℝ) : delta (mkPolarState ρ δ γ) = δ := rfl

@[simp]
theorem gamma_mkPolarState (ρ δ γ : ℝ) : gamma (mkPolarState ρ δ γ) = γ := rfl

@[simp]
theorem mkPolarState_rho_delta_gamma (Ξ : PolarState) :
    mkPolarState (rho Ξ) (delta Ξ) (gamma Ξ) = Ξ := by
  ext i
  fin_cases i <;> rfl

theorem polarState_ext_iff {Ξ₁ Ξ₂ : PolarState} :
    Ξ₁ = Ξ₂ ↔ rho Ξ₁ = rho Ξ₂ ∧ delta Ξ₁ = delta Ξ₂ ∧ gamma Ξ₁ = gamma Ξ₂ := by
  refine ⟨fun h ↦ by simp [h], fun ⟨hρ, hδ, hγ⟩ ↦ ?_⟩
  ext i
  fin_cases i
  · exact hρ
  · exact hδ
  · exact hγ

@[simp]
theorem mkPolarState_zero : mkPolarState 0 0 0 = 0 := by
  rw [polarState_ext_iff]
  exact ⟨rfl, rfl, rfl⟩

@[simp]
theorem rho_zero : rho 0 = 0 := rfl

@[simp]
theorem delta_zero : delta 0 = 0 := rfl

@[simp]
theorem gamma_zero : gamma 0 = 0 := rfl

@[simp]
theorem rho_add (Ξ₁ Ξ₂ : PolarState) : rho (Ξ₁ + Ξ₂) = rho Ξ₁ + rho Ξ₂ := rfl

@[simp]
theorem delta_add (Ξ₁ Ξ₂ : PolarState) : delta (Ξ₁ + Ξ₂) = delta Ξ₁ + delta Ξ₂ := rfl

@[simp]
theorem gamma_add (Ξ₁ Ξ₂ : PolarState) : gamma (Ξ₁ + Ξ₂) = gamma Ξ₁ + gamma Ξ₂ := rfl

@[simp]
theorem rho_smul (c : ℝ) (Ξ : PolarState) : rho (c • Ξ) = c * rho Ξ := rfl

@[simp]
theorem delta_smul (c : ℝ) (Ξ : PolarState) : delta (c • Ξ) = c * delta Ξ := rfl

@[simp]
theorem gamma_smul (c : ℝ) (Ξ : PolarState) : gamma (c • Ξ) = c * gamma Ξ := rfl

/-- Squared Euclidean norm of a polar unicycle state in coordinates. -/
theorem norm_sq_polarState (Ξ : PolarState) :
    ‖Ξ‖ ^ 2 = (rho Ξ) ^ 2 + (delta Ξ) ^ 2 + (gamma Ξ) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [rho_def, delta_def, gamma_def, add_assoc]

@[simp]
theorem norm_sq_mkPolarState (ρ δ γ : ℝ) :
    ‖mkPolarState ρ δ γ‖ ^ 2 = ρ ^ 2 + δ ^ 2 + γ ^ 2 := by
  simp [norm_sq_polarState]

/-! ### Polar Unicycle Input Vector Fields and Cartesian Bridge -/

/-- Forward-velocity input vector field
$g_1(\Xi) = [-\cos\gamma, \sin\gamma/\rho, \sin\gamma/\rho]^\top$ of the polar unicycle
system. -/
noncomputable def vecField1 (Ξ : PolarState) : PolarState :=
  mkPolarState (-Real.cos (gamma Ξ)) (Real.sin (gamma Ξ) / rho Ξ) (Real.sin (gamma Ξ) / rho Ξ)

/-- Desingularized forward-velocity input vector field
$\bar{g}_1(\Xi) = [-\rho\cos\gamma, \sin\gamma, \sin\gamma]^\top = \rho g_1(\Xi)$. -/
noncomputable def desingularizedVecField1 (Ξ : PolarState) : PolarState :=
  mkPolarState (-rho Ξ * Real.cos (gamma Ξ)) (Real.sin (gamma Ξ)) (Real.sin (gamma Ξ))

/-- Angular-velocity input vector field $g_2 = [0, 0, -1]^\top$. -/
def vecField2 : PolarState := mkPolarState 0 0 (-1)

/-- Right-hand side $g_1(\Xi) v + g_2 \omega$ of the polar unicycle dynamics. -/
noncomputable def polarUnicycleRhs (Ξ : PolarState) (v ω : ℝ) : PolarState :=
  v • vecField1 Ξ + ω • vecField2

/-- Right-hand side $\bar{g}_1(\Xi) u_1 + g_2 u_2$ of the desingularized polar unicycle dynamics
with scaled forward input $u_1 = v / \rho$ and steering input $u_2 = \omega$. -/
noncomputable def desingularizedRhs (Ξ : PolarState) (u₁ u₂ : ℝ) : PolarState :=
  u₁ • desingularizedVecField1 Ξ + u₂ • vecField2

theorem vecField1_def (Ξ : PolarState) :
    vecField1 Ξ = mkPolarState (-Real.cos (gamma Ξ)) (Real.sin (gamma Ξ) / rho Ξ)
      (Real.sin (gamma Ξ) / rho Ξ) := rfl

theorem desingularizedVecField1_def (Ξ : PolarState) :
    desingularizedVecField1 Ξ =
      mkPolarState (-rho Ξ * Real.cos (gamma Ξ)) (Real.sin (gamma Ξ)) (Real.sin (gamma Ξ)) := rfl

theorem vecField2_def : vecField2 = mkPolarState 0 0 (-1) := rfl

theorem polarUnicycleRhs_def (Ξ : PolarState) (v ω : ℝ) :
    polarUnicycleRhs Ξ v ω = v • vecField1 Ξ + ω • vecField2 := rfl

theorem desingularizedRhs_def (Ξ : PolarState) (u₁ u₂ : ℝ) :
    desingularizedRhs Ξ u₁ u₂ = u₁ • desingularizedVecField1 Ξ + u₂ • vecField2 := rfl

@[simp]
theorem rho_vecField1 (Ξ : PolarState) : rho (vecField1 Ξ) = -Real.cos (gamma Ξ) := rfl

@[simp]
theorem delta_vecField1 (Ξ : PolarState) :
    delta (vecField1 Ξ) = Real.sin (gamma Ξ) / rho Ξ := rfl

@[simp]
theorem gamma_vecField1 (Ξ : PolarState) :
    gamma (vecField1 Ξ) = Real.sin (gamma Ξ) / rho Ξ := rfl

@[simp]
theorem rho_desingularizedVecField1 (Ξ : PolarState) :
    rho (desingularizedVecField1 Ξ) = -rho Ξ * Real.cos (gamma Ξ) := rfl

@[simp]
theorem delta_desingularizedVecField1 (Ξ : PolarState) :
    delta (desingularizedVecField1 Ξ) = Real.sin (gamma Ξ) := rfl

@[simp]
theorem gamma_desingularizedVecField1 (Ξ : PolarState) :
    gamma (desingularizedVecField1 Ξ) = Real.sin (gamma Ξ) := rfl

@[simp]
theorem rho_vecField2 : rho vecField2 = 0 := rfl

@[simp]
theorem delta_vecField2 : delta vecField2 = 0 := rfl

@[simp]
theorem gamma_vecField2 : gamma vecField2 = -1 := rfl

@[simp]
theorem desingularizedVecField1_zero : desingularizedVecField1 0 = 0 := by
  rw [polarState_ext_iff]
  simp

@[simp]
theorem rho_polarUnicycleRhs (Ξ : PolarState) (v ω : ℝ) :
    rho (polarUnicycleRhs Ξ v ω) = -v * Real.cos (gamma Ξ) := by
  simp [polarUnicycleRhs_def]

@[simp]
theorem delta_polarUnicycleRhs (Ξ : PolarState) (v ω : ℝ) :
    delta (polarUnicycleRhs Ξ v ω) = v * (Real.sin (gamma Ξ) / rho Ξ) := by
  simp [polarUnicycleRhs_def]

@[simp]
theorem gamma_polarUnicycleRhs (Ξ : PolarState) (v ω : ℝ) :
    gamma (polarUnicycleRhs Ξ v ω) = v * (Real.sin (gamma Ξ) / rho Ξ) - ω := by
  simp [polarUnicycleRhs_def, sub_eq_add_neg]

@[simp]
theorem rho_desingularizedRhs (Ξ : PolarState) (u₁ u₂ : ℝ) :
    rho (desingularizedRhs Ξ u₁ u₂) = -u₁ * rho Ξ * Real.cos (gamma Ξ) := by
  simp [desingularizedRhs_def, mul_assoc]

@[simp]
theorem delta_desingularizedRhs (Ξ : PolarState) (u₁ u₂ : ℝ) :
    delta (desingularizedRhs Ξ u₁ u₂) = u₁ * Real.sin (gamma Ξ) := by
  simp [desingularizedRhs_def]

@[simp]
theorem gamma_desingularizedRhs (Ξ : PolarState) (u₁ u₂ : ℝ) :
    gamma (desingularizedRhs Ξ u₁ u₂) = u₁ * Real.sin (gamma Ξ) - u₂ := by
  simp [desingularizedRhs_def, sub_eq_add_neg]

/-- Away from the origin $\rho = 0$, $g_1(\Xi) = \rho(\Xi)^{-1} \bar{g}_1(\Xi)$. -/
theorem vecField1_eq_inv_rho_smul {Ξ : PolarState} (hρ : rho Ξ ≠ 0) :
    vecField1 Ξ = (rho Ξ)⁻¹ • desingularizedVecField1 Ξ := by
  rw [polarState_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [inv_mul_cancel_left₀ hρ]
  · simp [div_eq_inv_mul]
  · simp [div_eq_inv_mul]

/-- Equivalence between the polar unicycle vector field $g_1(\Xi) v + g_2 \omega$ and its
desingularized form $\bar{g}_1(\Xi)(v/\rho) + g_2 \omega$ whenever $\rho(\Xi) \neq 0$. -/
theorem polarUnicycleRhs_eq_desingularizedRhs {Ξ : PolarState} (hρ : rho Ξ ≠ 0) (v ω : ℝ) :
    polarUnicycleRhs Ξ v ω = desingularizedRhs Ξ (v / rho Ξ) ω := by
  rw [polarUnicycleRhs_def, desingularizedRhs_def, vecField1_eq_inv_rho_smul hρ, smul_smul,
    div_eq_mul_inv]

/-- Perturbed polar unicycle dynamics $\dot{\Xi} = (b_1 v) g_1(\Xi) + (b_2 \omega) g_2$ with
unknown positive input multipliers $b_1, b_2 > 0$. -/
noncomputable def perturbedPlantRhs (b₁ b₂ : ℝ) (Ξ : PolarState) (v ω : ℝ) : PolarState :=
  (b₁ * v) • vecField1 Ξ + (b₂ * ω) • vecField2

theorem perturbedPlantRhs_def (b₁ b₂ : ℝ) (Ξ : PolarState) (v ω : ℝ) :
    perturbedPlantRhs b₁ b₂ Ξ v ω = (b₁ * v) • vecField1 Ξ + (b₂ * ω) • vecField2 := rfl

theorem perturbedPlantRhs_eq_polarUnicycleRhs (b₁ b₂ : ℝ) (Ξ : PolarState) (v ω : ℝ) :
    perturbedPlantRhs b₁ b₂ Ξ v ω = polarUnicycleRhs Ξ (b₁ * v) (b₂ * ω) := rfl

@[simp]
theorem rho_perturbedPlantRhs (b₁ b₂ : ℝ) (Ξ : PolarState) (v ω : ℝ) :
    rho (perturbedPlantRhs b₁ b₂ Ξ v ω) = -(b₁ * v) * Real.cos (gamma Ξ) := by
  rw [perturbedPlantRhs_eq_polarUnicycleRhs, rho_polarUnicycleRhs]

theorem perturbedPlantRhs_eq_desingularizedRhs {b₁ b₂ : ℝ} {Ξ : PolarState}
    (hρ : rho Ξ ≠ 0) (v ω : ℝ) :
    perturbedPlantRhs b₁ b₂ Ξ v ω = desingularizedRhs Ξ (b₁ * v / rho Ξ) (b₂ * ω) :=
  polarUnicycleRhs_eq_desingularizedRhs hρ (b₁ * v) (b₂ * ω)

theorem continuous_rho : Continuous rho :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous

theorem continuous_delta : Continuous delta :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).continuous

theorem continuous_gamma : Continuous gamma :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous

/-- Continuity of the desingularized forward-velocity vector field $\bar{g}_1$ on `PolarState`. -/
theorem continuous_desingularizedVecField1 : Continuous desingularizedVecField1 := by
  have hpi : Continuous (fun Ξ : PolarState ↦
      ![-rho Ξ * Real.cos (gamma Ξ), Real.sin (gamma Ξ), Real.sin (gamma Ξ)]) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact (continuous_rho.neg).mul (Real.continuous_cos.comp continuous_gamma)
    · exact Real.continuous_sin.comp continuous_gamma
    · exact Real.continuous_sin.comp continuous_gamma
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hpi

/-- Cartesian-to-polar kinematic bridge: if a differentiable Cartesian unicycle trajectory
$(x(t), y(t), \theta(t))$ satisfying $\dot{x} = v\cos\theta$, $\dot{y} = v\sin\theta$,
$\dot{\theta} = \omega$ is represented by differentiable polar coordinates
$x(s) = -\rho(s)\cos\delta(s)$, $y(s) = -\rho(s)\sin\delta(s)$, $\theta(s) = \delta(s) - \gamma(s)$
with $\rho(t) > 0$, then $(\rho, \delta, \gamma)$ satisfies the polar unicycle kinematics
$\dot{\Xi} = g_1(\Xi)v + g_2\omega$. -/
theorem hasDerivAt_mkPolarState_of_cartesian
    {x y θ ρ δ γ : ℝ → ℝ} {t ρ' δ' γ' v ω : ℝ}
    (hρ_pos : 0 < ρ t)
    (hx_eq : ∀ᶠ s in 𝓝 t, x s = -ρ s * Real.cos (δ s))
    (hy_eq : ∀ᶠ s in 𝓝 t, y s = -ρ s * Real.sin (δ s))
    (hθ_eq : ∀ᶠ s in 𝓝 t, θ s = δ s - γ s)
    (hx : HasDerivAt x (v * Real.cos (θ t)) t)
    (hy : HasDerivAt y (v * Real.sin (θ t)) t)
    (hθ : HasDerivAt θ ω t)
    (hρ : HasDerivAt ρ ρ' t)
    (hδ : HasDerivAt δ δ' t)
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ mkPolarState (ρ s) (δ s) (γ s))
      (polarUnicycleRhs (mkPolarState (ρ t) (δ t) (γ t)) v ω) t := by
  have hθt : θ t = δ t - γ t := hθ_eq.self_of_nhds
  have hx_polar : HasDerivAt (fun s ↦ -ρ s * Real.cos (δ s))
      (-ρ' * Real.cos (δ t) + -ρ t * (-Real.sin (δ t) * δ')) t :=
    (hρ.neg.mul (hδ.cos))
  have hy_polar : HasDerivAt (fun s ↦ -ρ s * Real.sin (δ s))
      (-ρ' * Real.sin (δ t) + -ρ t * (Real.cos (δ t) * δ')) t :=
    (hρ.neg.mul (hδ.sin))
  have hθ_polar : HasDerivAt (fun s ↦ δ s - γ s) (δ' - γ') t := hδ.sub hγ
  have eq1 : -ρ' * Real.cos (δ t) + ρ t * Real.sin (δ t) * δ' = v * Real.cos (δ t - γ t) := by
    have h := (hx.congr_of_eventuallyEq (hx_eq.mono fun _ h ↦ h.symm)).unique hx_polar
    rw [hθt] at h
    linarith
  have eq2 : -ρ' * Real.sin (δ t) - ρ t * Real.cos (δ t) * δ' = v * Real.sin (δ t - γ t) := by
    have h := (hy.congr_of_eventuallyEq (hy_eq.mono fun _ h ↦ h.symm)).unique hy_polar
    rw [hθt] at h
    linarith
  have eq3 : δ' - γ' = ω :=
    hθ_polar.unique (hθ.congr_of_eventuallyEq (hθ_eq.mono fun _ h ↦ h.symm))
  have hρ_deriv : ρ' = -v * Real.cos (γ t) := by
    have htrig := Real.sin_sq_add_cos_sq (δ t)
    have hcos := Real.cos_sub (δ t) (γ t)
    have hsin := Real.sin_sub (δ t) (γ t)
    linear_combination -Real.cos (δ t) * eq1 - Real.sin (δ t) * eq2 -
      (ρ' + v * Real.cos (γ t)) * htrig - v * Real.cos (δ t) * hcos - v * Real.sin (δ t) * hsin
  have hρ_ne : ρ t ≠ 0 := hρ_pos.ne'
  have hδ_deriv : δ' = v * (Real.sin (γ t) / ρ t) := by
    have hprod : ρ t * δ' = v * Real.sin (γ t) := by
      have htrig := Real.sin_sq_add_cos_sq (δ t)
      have hcos := Real.cos_sub (δ t) (γ t)
      have hsin := Real.sin_sub (δ t) (γ t)
      linear_combination Real.sin (δ t) * eq1 - Real.cos (δ t) * eq2 -
        (ρ t * δ' - v * Real.sin (γ t)) * htrig + v * Real.sin (δ t) * hcos -
        v * Real.cos (δ t) * hsin
    rw [← mul_div_assoc, ← hprod, mul_div_cancel_left₀ _ hρ_ne]
  have hγ_deriv : γ' = v * (Real.sin (γ t) / ρ t) - ω := by linarith
  have hpi : HasDerivAt (fun s (i : Fin 3) ↦ mkPolarState (ρ s) (δ s) (γ s) i)
      (fun i ↦ polarUnicycleRhs (mkPolarState (ρ t) (δ t) (γ t)) v ω i) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun s ↦ rho (mkPolarState (ρ s) (δ s) (γ s)))
        (rho (polarUnicycleRhs (mkPolarState (ρ t) (δ t) (γ t)) v ω)) t
      rw [rho_polarUnicycleRhs, gamma_mkPolarState, ← hρ_deriv]
      exact hρ
    · change HasDerivAt (fun s ↦ delta (mkPolarState (ρ s) (δ s) (γ s)))
        (delta (polarUnicycleRhs (mkPolarState (ρ t) (δ t) (γ t)) v ω)) t
      rw [delta_polarUnicycleRhs, gamma_mkPolarState, rho_mkPolarState, ← hδ_deriv]
      exact hδ
    · change HasDerivAt (fun s ↦ gamma (mkPolarState (ρ s) (δ s) (γ s)))
        (gamma (polarUnicycleRhs (mkPolarState (ρ t) (δ t) (γ t)) v ω)) t
      rw [gamma_polarUnicycleRhs, gamma_mkPolarState, rho_mkPolarState, ← hγ_deriv]
      exact hγ
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2
    (fun i ↦ mkPolarState (ρ t) (δ t) (γ t) i)).comp_hasDerivAt t hpi

/-! ### Global Strict Control Lyapunov Function -/

/-- Auxiliary angle variable $z = \gamma + \frac{1}{2}\arctan(2\delta)$. -/
noncomputable def auxAngle (δ γ : ℝ) : ℝ :=
  γ + Real.arctan (2 * δ) / 2

/-- Global strict Control Lyapunov Function
$V(\rho, \delta, \gamma) = \rho^2 + \delta^2 + \left(\gamma + \frac{1}{2}\arctan(2\delta)\right)^2$
for the polar unicycle. -/
noncomputable def globalCLF (Ξ : PolarState) : ℝ :=
  (rho Ξ) ^ 2 + (delta Ξ) ^ 2 + (auxAngle (delta Ξ) (gamma Ξ)) ^ 2

theorem auxAngle_def (δ γ : ℝ) : auxAngle δ γ = γ + Real.arctan (2 * δ) / 2 := rfl

theorem globalCLF_def (Ξ : PolarState) :
    globalCLF Ξ = (rho Ξ) ^ 2 + (delta Ξ) ^ 2 + (auxAngle (delta Ξ) (gamma Ξ)) ^ 2 := rfl

@[simp]
theorem auxAngle_zero : auxAngle 0 0 = 0 := by
  simp [auxAngle_def]

@[simp]
theorem globalCLF_zero : globalCLF 0 = 0 := by
  simp [globalCLF_def]

theorem globalCLF_mkPolarState (ρ δ γ : ℝ) :
    globalCLF (mkPolarState ρ δ γ) = ρ ^ 2 + δ ^ 2 + (γ + Real.arctan (2 * δ) / 2) ^ 2 := by
  simp [globalCLF_def, auxAngle_def]

/-- Nonnegativity of the global strict CLF $V(\Xi) \ge 0$. -/
theorem globalCLF_nonneg (Ξ : PolarState) : 0 ≤ globalCLF Ξ := by
  rw [globalCLF_def]
  positivity

/-- Positive definiteness: $V(\Xi) = 0 \iff \Xi = 0$. -/
@[simp]
theorem globalCLF_eq_zero_iff (Ξ : PolarState) : globalCLF Ξ = 0 ↔ Ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [globalCLF_def] at h
  have h1 : (rho Ξ) ^ 2 = 0 := by
    nlinarith [sq_nonneg (delta Ξ), sq_nonneg (auxAngle (delta Ξ) (gamma Ξ))]
  have h2 : (delta Ξ) ^ 2 = 0 := by
    nlinarith [sq_nonneg (rho Ξ), sq_nonneg (auxAngle (delta Ξ) (gamma Ξ))]
  have h3 : (auxAngle (delta Ξ) (gamma Ξ)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (rho Ξ), sq_nonneg (delta Ξ)]
  have hρ : rho Ξ = 0 := sq_eq_zero_iff.mp h1
  have hδ : delta Ξ = 0 := sq_eq_zero_iff.mp h2
  have hz : auxAngle (delta Ξ) (gamma Ξ) = 0 := sq_eq_zero_iff.mp h3
  simp only [auxAngle_def, hδ, mul_zero, Real.arctan_zero, zero_div, add_zero] at hz
  rw [polarState_ext_iff]
  exact ⟨hρ, hδ, hz⟩

theorem globalCLF_pos_of_ne_zero {Ξ : PolarState} (hΞ : Ξ ≠ 0) : 0 < globalCLF Ξ :=
  lt_of_le_of_ne (globalCLF_nonneg Ξ) (Ne.symm (mt (globalCLF_eq_zero_iff Ξ).mp hΞ))

private theorem abs_arctan_le_abs (x : ℝ) : |Real.arctan x| ≤ |x| := by
  have hbound : ∀ y ∈ Set.univ, ‖(1 : ℝ) / (1 + y ^ 2)‖ ≤ (1 : ℝ) := by
    intro y _
    rw [Real.norm_eq_abs, abs_div, abs_one, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg y]) (by positivity)
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (Real.hasDerivAt_arctan y).hasDerivWithinAt) hbound (Set.mem_univ 0) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hmvt

/-- Quadratic lower $\mathcal{K}_\infty$ bound $\frac{1}{3}\|\Xi\|^2 \le V(\Xi)$. -/
theorem one_third_norm_sq_le_globalCLF (Ξ : PolarState) :
    (1 / 3 : ℝ) * ‖Ξ‖ ^ 2 ≤ globalCLF Ξ := by
  have habs : |Real.arctan (2 * delta Ξ) / 2| ≤ |delta Ξ| := by
    calc
      |Real.arctan (2 * delta Ξ) / 2| = |Real.arctan (2 * delta Ξ)| / 2 := by
        rw [abs_div, abs_two]
      _ ≤ |2 * delta Ξ| / 2 := div_le_div_of_nonneg_right (abs_arctan_le_abs _) (by norm_num)
      _ = |delta Ξ| := by rw [abs_mul, abs_two]; ring
  have hb_sq : (Real.arctan (2 * delta Ξ) / 2) ^ 2 ≤ (delta Ξ) ^ 2 :=
    sq_le_sq.mpr habs
  have hγ_sq : (gamma Ξ) ^ 2 ≤
      2 * (auxAngle (delta Ξ) (gamma Ξ)) ^ 2 + 2 * (delta Ξ) ^ 2 := by
    rw [auxAngle_def]
    nlinarith [sq_nonneg (gamma Ξ + Real.arctan (2 * delta Ξ))]
  rw [norm_sq_polarState, globalCLF_def]
  linarith [sq_nonneg (rho Ξ), sq_nonneg (delta Ξ), sq_nonneg (auxAngle (delta Ξ) (gamma Ξ))]

/-- Quadratic upper $\mathcal{K}_\infty$ bound $V(\Xi) \le 3\|\Xi\|^2$. -/
theorem globalCLF_le_three_mul_norm_sq (Ξ : PolarState) :
    globalCLF Ξ ≤ 3 * ‖Ξ‖ ^ 2 := by
  have habs : |Real.arctan (2 * delta Ξ) / 2| ≤ |delta Ξ| := by
    calc
      |Real.arctan (2 * delta Ξ) / 2| = |Real.arctan (2 * delta Ξ)| / 2 := by
        rw [abs_div, abs_two]
      _ ≤ |2 * delta Ξ| / 2 := div_le_div_of_nonneg_right (abs_arctan_le_abs _) (by norm_num)
      _ = |delta Ξ| := by rw [abs_mul, abs_two]; ring
  have hb_sq : (Real.arctan (2 * delta Ξ) / 2) ^ 2 ≤ (delta Ξ) ^ 2 :=
    sq_le_sq.mpr habs
  have hz_sq : (auxAngle (delta Ξ) (gamma Ξ)) ^ 2 ≤
      2 * (gamma Ξ) ^ 2 + 2 * (delta Ξ) ^ 2 := by
    rw [auxAngle_def]
    nlinarith [sq_nonneg (gamma Ξ - Real.arctan (2 * delta Ξ) / 2)]
  rw [norm_sq_polarState, globalCLF_def]
  linarith [sq_nonneg (rho Ξ), sq_nonneg (delta Ξ), sq_nonneg (gamma Ξ)]

/-- Continuity of the global strict CLF $V$ on `PolarState`. -/
theorem continuous_globalCLF : Continuous globalCLF := by
  have haux : Continuous fun Ξ ↦ auxAngle (delta Ξ) (gamma Ξ) :=
    continuous_gamma.add
      ((Real.continuous_arctan.comp (continuous_const.mul continuous_delta)).div_const 2)
  exact ((continuous_rho.pow 2).add (continuous_delta.pow 2)).add (haux.pow 2)

/-- Radial unboundedness of $V$: $V(\Xi) \to +\infty$ as $\|\Xi\| \to +\infty$. -/
theorem tendsto_globalCLF_cobounded :
    Tendsto globalCLF (Bornology.cobounded PolarState) atTop := by
  have hnorm : Tendsto (fun Ξ : PolarState ↦ (1 / 3 : ℝ) * ‖Ξ‖ ^ 2)
      (Bornology.cobounded PolarState) atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (tendsto_norm_cobounded_atTop (E := PolarState))).const_mul_atTop (by norm_num)
  exact tendsto_atTop_mono one_third_norm_sq_le_globalCLF hnorm

/-! ### Fréchet Derivative, Lie Derivatives, and Strict CLF Property -/

/-- Exact Fréchet derivative $DV(\Xi) \in (\mathbb{R}^3)^*$ of `globalCLF` at $\Xi$. -/
noncomputable def globalCLFFDeriv (Ξ : PolarState) : PolarState →L[ℝ] ℝ :=
  (2 * rho Ξ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
  (2 * (delta Ξ + auxAngle (delta Ξ) (gamma Ξ) / (1 + 4 * (delta Ξ) ^ 2))) •
    EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 +
  (2 * auxAngle (delta Ξ) (gamma Ξ)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2

theorem globalCLFFDeriv_def (Ξ : PolarState) :
    globalCLFFDeriv Ξ =
      (2 * rho Ξ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
      (2 * (delta Ξ + auxAngle (delta Ξ) (gamma Ξ) / (1 + 4 * (delta Ξ) ^ 2))) •
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 +
      (2 * auxAngle (delta Ξ) (gamma Ξ)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 := rfl

@[simp]
theorem globalCLFFDeriv_apply (Ξ h : PolarState) :
    globalCLFFDeriv Ξ h =
      2 * rho Ξ * rho h +
      2 * (delta Ξ + auxAngle (delta Ξ) (gamma Ξ) / (1 + 4 * (delta Ξ) ^ 2)) * delta h +
      2 * auxAngle (delta Ξ) (gamma Ξ) * gamma h := by
  simp [globalCLFFDeriv_def, rho_def, delta_def, gamma_def, mul_assoc]

/-- `globalCLF` is Fréchet differentiable everywhere with derivative `globalCLFFDeriv Ξ`. -/
theorem hasFDerivAt_globalCLF (Ξ : PolarState) :
    HasFDerivAt globalCLF (globalCLFFDeriv Ξ) Ξ := by
  have hρ : HasFDerivAt rho (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) Ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt
  have hδ : HasFDerivAt delta (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) Ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt
  have hγ : HasFDerivAt gamma (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) Ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt
  have hρ2 : HasFDerivAt (fun x ↦ (rho x) ^ 2)
      ((2 * rho Ξ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) Ξ := by
    simpa only [pow_two, two_mul, add_smul] using hρ.fun_mul hρ
  have hδ2 : HasFDerivAt (fun x ↦ (delta x) ^ 2)
      ((2 * delta Ξ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) Ξ := by
    simpa only [pow_two, two_mul, add_smul] using hδ.fun_mul hδ
  have hatan : HasFDerivAt (fun x ↦ Real.arctan (2 * delta x) / 2)
      ((1 / (1 + 4 * (delta Ξ) ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) Ξ := by
    have h1 := ((hδ.const_mul (2 : ℝ)).arctan).const_mul (2⁻¹ : ℝ)
    have hfn : (fun x ↦ 2⁻¹ * Real.arctan (2 * delta x)) =
        (fun x ↦ Real.arctan (2 * delta x) / 2) := by
      ext x
      ring
    rw [hfn] at h1
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    have hsq : (2 * delta Ξ) ^ 2 = 4 * (delta Ξ) ^ 2 := by ring
    rw [hsq]
    ring
  have hz : HasFDerivAt (fun x ↦ auxAngle (delta x) (gamma x))
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 +
        (1 / (1 + 4 * (delta Ξ) ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) Ξ :=
    hγ.fun_add hatan
  have hz2 : HasFDerivAt (fun x ↦ (auxAngle (delta x) (gamma x)) ^ 2)
      ((2 * auxAngle (delta Ξ) (gamma Ξ)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 +
          (1 / (1 + 4 * (delta Ξ) ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)) Ξ := by
    simpa only [pow_two, two_mul, add_smul] using hz.fun_mul hz
  refine ((hρ2.fun_add hδ2).fun_add hz2).congr_fderiv ?_
  ext v
  simp only [globalCLFFDeriv_apply, add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
    rho_def, delta_def, gamma_def]
  ring

/-- Lie derivative $L_{\bar{g}_1} V(\Xi) = DV(\Xi)\,\bar{g}_1(\Xi)$ along the desingularized
forward-velocity vector field. -/
noncomputable def lieDerivBarG1 (Ξ : PolarState) : ℝ :=
  globalCLFFDeriv Ξ (desingularizedVecField1 Ξ)

/-- Lie derivative $L_{g_2} V(\Xi) = DV(\Xi)\,g_2$ along the steering vector field. -/
noncomputable def lieDerivG2 (Ξ : PolarState) : ℝ :=
  globalCLFFDeriv Ξ vecField2

theorem lieDerivBarG1_def (Ξ : PolarState) :
    lieDerivBarG1 Ξ = globalCLFFDeriv Ξ (desingularizedVecField1 Ξ) := rfl

theorem lieDerivG2_def (Ξ : PolarState) :
    lieDerivG2 Ξ = globalCLFFDeriv Ξ vecField2 := rfl

@[simp]
theorem lieDerivBarG1_zero : lieDerivBarG1 0 = 0 := by
  simp [lieDerivBarG1_def]

@[simp]
theorem lieDerivG2_zero : lieDerivG2 0 = 0 := by
  simp [lieDerivG2_def]

/-- Closed-form expression for $-L_{\bar{g}_1}V(\Xi)/2$:
$$-L_{\bar{g}_1}V(\Xi)/2 = \rho^2\cos\gamma -
  \sin\gamma\left[\delta + \left(1 + \frac{1}{1 + 4\delta^2}\right)z\right].$$ -/
theorem neg_half_lieDerivBarG1 (Ξ : PolarState) :
    -lieDerivBarG1 Ξ / 2 =
      (rho Ξ) ^ 2 * Real.cos (gamma Ξ) -
        Real.sin (gamma Ξ) *
          (delta Ξ + (1 + 1 / (1 + 4 * (delta Ξ) ^ 2)) * auxAngle (delta Ξ) (gamma Ξ)) := by
  rw [lieDerivBarG1_def, globalCLFFDeriv_apply, rho_desingularizedVecField1,
    delta_desingularizedVecField1, gamma_desingularizedVecField1]
  ring

/-- Closed-form expression $-L_{g_2}V(\Xi)/2 = z$ for the steering Lie derivative. -/
theorem neg_half_lieDerivG2 (Ξ : PolarState) :
    -lieDerivG2 Ξ / 2 = auxAngle (delta Ξ) (gamma Ξ) := by
  rw [lieDerivG2_def, globalCLFFDeriv_apply, rho_vecField2, delta_vecField2, gamma_vecField2]
  ring

/-- Continuity of the desingularized Lie derivative $L_{\bar{g}_1}V$ on `PolarState`. -/
theorem continuous_lieDerivBarG1 : Continuous lieDerivBarG1 := by
  have heq : lieDerivBarG1 = fun Ξ ↦
      -2 * ((rho Ξ) ^ 2 * Real.cos (gamma Ξ) -
        Real.sin (gamma Ξ) *
          (delta Ξ + (1 + 1 / (1 + 4 * (delta Ξ) ^ 2)) * auxAngle (delta Ξ) (gamma Ξ))) := by
    ext Ξ
    linarith [neg_half_lieDerivBarG1 Ξ]
  rw [heq]
  have haux : Continuous fun Ξ ↦ auxAngle (delta Ξ) (gamma Ξ) :=
    continuous_gamma.add
      ((Real.continuous_arctan.comp (continuous_const.mul continuous_delta)).div_const 2)
  have hden : Continuous fun Ξ : PolarState ↦ 1 + 4 * (delta Ξ) ^ 2 :=
    continuous_const.add (continuous_const.mul (continuous_delta.pow 2))
  refine continuous_const.mul
    (((continuous_rho.pow 2).mul (Real.continuous_cos.comp continuous_gamma)).sub
      ((Real.continuous_sin.comp continuous_gamma).mul
        (continuous_delta.add ((continuous_const.add
          (continuous_const.div hden fun Ξ ↦ by positivity)).mul haux))))

/-- Continuity of the steering Lie derivative $L_{g_2}V$ on `PolarState`. -/
theorem continuous_lieDerivG2 : Continuous lieDerivG2 := by
  have heq : lieDerivG2 = fun Ξ ↦ -2 * auxAngle (delta Ξ) (gamma Ξ) := by
    ext Ξ
    linarith [neg_half_lieDerivG2 Ξ]
  rw [heq]
  exact continuous_const.mul
    (continuous_gamma.add
      ((Real.continuous_arctan.comp (continuous_const.mul continuous_delta)).div_const 2))

/-- Counterexample in the standing domain $\{\rho > 0\} \times \mathbb{R}^2$ showing that if the
auxiliary angle $z$ were defined with a gain $k_2 \neq 1$ as
$z_{k_2} = \gamma + \frac{1}{2}\arctan(2 k_2 \delta)$, the identity for $-L_{\bar{g}_1}V/2$ in
Eq. `(3a)` would fail; it requires $k_2 = 1$ as in Eq. `(2)`. -/
theorem neg_half_lieDerivBarG1_k2_ne_one_counterexample :
    let Ξ := mkPolarState 1 1 (Real.pi / 2);
    let k₂ : ℝ := 2;
    let z_k2 := gamma Ξ + Real.arctan (2 * k₂ * delta Ξ) / 2;
    0 < rho Ξ ∧
      -lieDerivBarG1 Ξ / 2 ≠
        (rho Ξ) ^ 2 * Real.cos (gamma Ξ) -
          Real.sin (gamma Ξ) *
            (delta Ξ + (1 + 1 / (1 + 4 * (delta Ξ) ^ 2)) * z_k2) := by
  intro Ξ k₂ z_k2
  refine ⟨by simp [Ξ], ?_⟩
  rw [neg_half_lieDerivBarG1]
  dsimp only [Ξ, k₂, z_k2]
  rw [rho_mkPolarState, delta_mkPolarState, gamma_mkPolarState, auxAngle_def, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  intro h
  have harctan : Real.arctan 2 = Real.arctan 4 := by linarith
  exact (Real.arctan_strictMono.injective.ne (by norm_num : (2 : ℝ) ≠ 4)) harctan

/-- Time derivative of $V(\Xi(t))$ along any differentiable trajectory solving the desingularized
polar unicycle system $\dot{\Xi}(t) = \bar{g}_1(\Xi(t)) u_1(t) + g_2 u_2(t)$. -/
theorem hasDerivAt_globalCLF_comp {Ξ : ℝ → PolarState} {u₁ u₂ : ℝ → ℝ} {t : ℝ}
    (hΞ : HasDerivAt Ξ (desingularizedRhs (Ξ t) (u₁ t) (u₂ t)) t) :
    HasDerivAt (fun s ↦ globalCLF (Ξ s))
      (lieDerivBarG1 (Ξ t) * u₁ t + lieDerivG2 (Ξ t) * u₂ t) t := by
  refine ((hasFDerivAt_globalCLF (Ξ t)).comp_hasDerivAt t hΞ).congr_deriv ?_
  rw [desingularizedRhs_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    lieDerivBarG1_def, lieDerivG2_def]
  ring

/-- Time derivative of $V(\Xi(t))$ along any differentiable trajectory solving the polar unicycle
system $\dot{\Xi}(t) = g_1(\Xi(t)) v(t) + g_2 \omega(t)$ away from $\rho = 0$. -/
theorem hasDerivAt_globalCLF_comp_polar {Ξ : ℝ → PolarState} {v ω : ℝ → ℝ} {t : ℝ}
    (hρ : rho (Ξ t) ≠ 0)
    (hΞ : HasDerivAt Ξ (polarUnicycleRhs (Ξ t) (v t) (ω t)) t) :
    HasDerivAt (fun s ↦ globalCLF (Ξ s))
      (lieDerivBarG1 (Ξ t) * (v t / rho (Ξ t)) + lieDerivG2 (Ξ t) * ω t) t :=
  hasDerivAt_globalCLF_comp (u₁ := fun s ↦ v s / rho (Ξ s)) (u₂ := ω)
    (hΞ.congr_deriv (polarUnicycleRhs_eq_desingularizedRhs hρ (v t) (ω t)))

/-- Positive definiteness of the Lie-derivative pair:
$L_{\bar{g}_1}V(\Xi) = 0 \wedge L_{g_2}V(\Xi) = 0 \iff \Xi = 0$. -/
theorem lieDeriv_eq_zero_iff (Ξ : PolarState) :
    lieDerivBarG1 Ξ = 0 ∧ lieDerivG2 Ξ = 0 ↔ Ξ = 0 := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  have hz : auxAngle (delta Ξ) (gamma Ξ) = 0 := by
    have h2' := neg_half_lieDerivG2 Ξ
    rw [h2] at h2'
    linarith
  have hγ_eq : gamma Ξ = -Real.arctan (2 * delta Ξ) / 2 := by
    rw [auxAngle_def] at hz
    linarith
  have hatan_lt : Real.arctan (2 * delta Ξ) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hatan_gt : -(Real.pi / 2) < Real.arctan (2 * delta Ξ) := Real.neg_pi_div_two_lt_arctan _
  have hγ_mem : gamma Ξ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [hγ_eq]
    constructor <;> linarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos (gamma Ξ) := Real.cos_pos_of_mem_Ioo hγ_mem
  have hbal : (rho Ξ) ^ 2 * Real.cos (gamma Ξ) = delta Ξ * Real.sin (gamma Ξ) := by
    have h1' := neg_half_lieDerivBarG1 Ξ
    rw [h1, hz] at h1'
    linarith
  have hδ_sin_nonpos : delta Ξ * Real.sin (gamma Ξ) ≤ 0 := by
    rcases lt_trichotomy (delta Ξ) 0 with hδ_lt | hδ_eq | hδ_gt
    · have hatan_neg : Real.arctan (2 * delta Ξ) < 0 :=
        Real.arctan_lt_zero.mpr (by linarith)
      have hγ_pos : 0 < gamma Ξ := by rw [hγ_eq]; linarith
      have hsin_pos : 0 < Real.sin (gamma Ξ) :=
        Real.sin_pos_of_pos_of_lt_pi hγ_pos (by linarith [Real.pi_pos, hγ_mem.2])
      exact mul_nonpos_of_nonpos_of_nonneg hδ_lt.le hsin_pos.le
    · simp [hδ_eq]
    · have hatan_pos : 0 < Real.arctan (2 * delta Ξ) :=
        Real.arctan_pos.mpr (by linarith)
      have hγ_neg : gamma Ξ < 0 := by rw [hγ_eq]; linarith
      have hsin_neg : Real.sin (gamma Ξ) < 0 := by
        have hpos : 0 < Real.sin (-gamma Ξ) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos, hγ_mem.1])
        rw [Real.sin_neg] at hpos
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hδ_gt.le hsin_neg.le
  have hρ_cos_nonneg : 0 ≤ (rho Ξ) ^ 2 * Real.cos (gamma Ξ) :=
    mul_nonneg (sq_nonneg _) hcos_pos.le
  have hρ_cos_zero : (rho Ξ) ^ 2 * Real.cos (gamma Ξ) = 0 := by linarith
  have hρ_zero : rho Ξ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hρ_cos_zero).resolve_right hcos_pos.ne')
  have hδ_zero : delta Ξ = 0 := by
    by_contra hδ_ne
    have hsin_zero : Real.sin (gamma Ξ) = 0 :=
      (mul_eq_zero.mp (hbal.symm.trans hρ_cos_zero)).resolve_left hδ_ne
    rcases lt_or_gt_of_ne hδ_ne with hδ_lt | hδ_gt
    · have hatan_neg : Real.arctan (2 * delta Ξ) < 0 :=
        Real.arctan_lt_zero.mpr (by linarith)
      have hγ_pos : 0 < gamma Ξ := by rw [hγ_eq]; linarith
      have hsin_pos : 0 < Real.sin (gamma Ξ) :=
        Real.sin_pos_of_pos_of_lt_pi hγ_pos (by linarith [Real.pi_pos, hγ_mem.2])
      linarith
    · have hatan_pos : 0 < Real.arctan (2 * delta Ξ) :=
        Real.arctan_pos.mpr (by linarith)
      have hγ_neg : gamma Ξ < 0 := by rw [hγ_eq]; linarith
      have hsin_neg : Real.sin (gamma Ξ) < 0 := by
        have hpos : 0 < Real.sin (-gamma Ξ) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos, hγ_mem.1])
        rw [Real.sin_neg] at hpos
        linarith
      linarith
  have hγ_zero : gamma Ξ = 0 := by simp [hγ_eq, hδ_zero]
  rw [polarState_ext_iff]
  exact ⟨hρ_zero, hδ_zero, hγ_zero⟩

/-- **Proposition 1** (Strict CLF property of `globalCLF` on $\{\rho > 0\} \times \mathbb{R}^2$):
for every polar state $\Xi$ with $\rho(\Xi) > 0$, there exist forward and angular velocities
$(v, \omega) \in \mathbb{R}^2$—explicitly $v = -\rho(\Xi) L_{\bar{g}_1}V(\Xi)$ and
$\omega = -L_{g_2}V(\Xi)$—making the Lie derivative $\dot{V}(\Xi) < 0$. -/
theorem globalCLF_isStrictCLF {Ξ : PolarState} (hρ : 0 < rho Ξ) :
    ∃ v ω : ℝ, lieDerivBarG1 Ξ * (v / rho Ξ) + lieDerivG2 Ξ * ω < 0 := by
  refine ⟨-rho Ξ * lieDerivBarG1 Ξ, -lieDerivG2 Ξ, ?_⟩
  have hΞ_ne : Ξ ≠ 0 := fun h ↦ by simp [h] at hρ
  have hnot_zero : ¬(lieDerivBarG1 Ξ = 0 ∧ lieDerivG2 Ξ = 0) :=
    mt (lieDeriv_eq_zero_iff Ξ).mp hΞ_ne
  have hdiv : (-rho Ξ * lieDerivBarG1 Ξ) / rho Ξ = -lieDerivBarG1 Ξ := by
    rw [neg_mul, neg_div, mul_div_cancel_left₀ _ hρ.ne']
  rw [hdiv]
  have hsum_pos : 0 < (lieDerivBarG1 Ξ) ^ 2 + (lieDerivG2 Ξ) ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : lieDerivBarG1 Ξ = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (lieDerivG2 Ξ)])
    have h2 : lieDerivG2 Ξ = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (lieDerivBarG1 Ξ)])
    exact hnot_zero ⟨h1, h2⟩
  linarith

/-- **Proposition 1** (Direct Fréchet-derivative strict CLF formulation on
$\{\rho > 0\} \times \mathbb{R}^2$): for every $\Xi$ with $\rho(\Xi) > 0$, there exist
$(v, \omega) \in \mathbb{R}^2$ such that $DV(\Xi)\,(g_1(\Xi) v + g_2 \omega) < 0$. -/
theorem globalCLF_strictCLF_fderiv {Ξ : PolarState} (hρ : 0 < rho Ξ) :
    ∃ v ω : ℝ, globalCLFFDeriv Ξ (polarUnicycleRhs Ξ v ω) < 0 := by
  obtain ⟨v, ω, hlt⟩ := globalCLF_isStrictCLF hρ
  refine ⟨v, ω, ?_⟩
  rw [polarUnicycleRhs_eq_desingularizedRhs hρ.ne', desingularizedRhs_def, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, ← lieDerivBarG1_def, ← lieDerivG2_def]
  linarith

/-- Non-radial-unboundedness of the Lie-derivative pair `(L_{\bar{g}_1}V, L_{g_2}V)`
(`root.tex`, line 169): along the diverging sequence
$\Xi_n = (n + 1, 0, \pi / 2) \in \{\rho > 0\} \times \mathbb{R}^2$, one has $\|\Xi_n\| \to \infty$
while $L_{\bar{g}_1}V(\Xi_n) = 2\pi$ and $L_{g_2}V(\Xi_n) = -\pi$ remain constant. -/
theorem not_tendsto_lieDeriv_cobounded :
    ¬ Tendsto (fun Ξ : PolarState ↦ ‖(lieDerivBarG1 Ξ, lieDerivG2 Ξ)‖)
      (Bornology.cobounded PolarState) atTop := by
  intro htend
  let seq : ℕ → PolarState := fun n ↦ mkPolarState (n + 1 : ℝ) 0 (Real.pi / 2)
  have hseq_norm : ∀ n : ℕ, (n : ℝ) + 1 ≤ ‖seq n‖ := fun n ↦ by
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ ‖seq n‖ ^ 2 := by
      rw [norm_sq_mkPolarState]
      nlinarith [sq_nonneg (Real.pi / 2)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hseq_cob : Tendsto seq atTop (Bornology.cobounded PolarState) :=
    tendsto_norm_atTop_iff_cobounded.mp
      (tendsto_atTop_mono hseq_norm (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hcomp : Tendsto (fun n : ℕ ↦ ‖(lieDerivBarG1 (seq n), lieDerivG2 (seq n))‖)
      atTop atTop := htend.comp hseq_cob
  have hconst : (fun n : ℕ ↦ ‖(lieDerivBarG1 (seq n), lieDerivG2 (seq n))‖) =
      fun _ : ℕ ↦ ‖(2 * Real.pi, -Real.pi)‖ := by
    ext n
    have h1 : lieDerivBarG1 (seq n) = 2 * Real.pi := by
      have hneg := neg_half_lieDerivBarG1 (seq n)
      simp only [seq, rho_mkPolarState, delta_mkPolarState, gamma_mkPolarState, auxAngle_def,
        mul_zero, Real.arctan_zero, zero_div, add_zero, Real.cos_pi_div_two,
        Real.sin_pi_div_two] at hneg
      linarith
    have h2 : lieDerivG2 (seq n) = -Real.pi := by
      have hneg := neg_half_lieDerivG2 (seq n)
      simp only [seq, delta_mkPolarState, gamma_mkPolarState, auxAngle_def, mul_zero,
        Real.arctan_zero, zero_div, add_zero] at hneg
      linarith
    rw [h1, h2]
  rw [hconst] at hcomp
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds hcomp

end Papers.arxiv_2509_25563

end
