module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "Safe
   Stabilization of the Stefan Problem with a High-Order Moving Boundary Dynamics by PDE
   Backstepping", arXiv:2510.06571, https://arxiv.org/abs/2510.06571v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2510_06571.Defs
public import Papers.arxiv_2510_06571.Lemma1

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Backstepping Transformation, Gain Conditions, and Proposition 1 (`prop:safety`)

Formalizes Section III (`Control_1.tex`, Eqs. (11)–(34)) of Koga and Krstic (`arXiv:2510.06571`):

- Reference error states $u(x, t) = T(x, t) - T_{\mathrm{m}}$,
  $X(t) = [s(t) - s_{\mathrm{r}},\, \dot{s}(t)]^\top$, and state-space matrices $(A, B)$
  (Eqs. (11)–(16)).
- Volterra backstepping transformation $w(x, t)$ with gain kernels $k_{\mathrm{bkst}}(x)$ and
  $\phi(x) = K x$ (Eqs. (17)–(28)), together with verification of the target PDE/BC/ODE system
  (Eqs. (37)–(40)) and boundary control law $q_{\mathrm{c}}(t)$ (Eqs. (25), (29)).
- Setpoint lower bound $\underline{s}_{\mathrm{r}}(s_0, v_0, T_0)$ (`IsValidSetpointSecondOrder`,
  Assumption 3, Eqs. (30)–(31)) and safe gain condition (`IsSafeGainSecondOrder`, Assumption 4,
  Eq. (32)).
- **Proposition 1 (`prop:safety`)**: control derivative identity (Eq. (34)), strict positivity
  $q_{\mathrm{c}}(t) > 0$, temperature non-freezing $T(x, t) \ge T_{\mathrm{m}}$, nonnegative
  interface velocity $\dot{s}(t) \ge 0$, and interface safety $s_0 \le s(t) \le s_{\mathrm{r}}$
  (Eq. (33)).
-/

@[expose] public section

namespace Papers.arxiv_2510_06571

open MeasureTheory Set Filter Topology Matrix

/-! ### 1. Reference Error System and Backstepping Transformation (Eqs. (11)–(29)) -/

/-- Reference temperature error state $u(x, t) = T(x, t) - T_{\mathrm{m}}$ (Eq. (11)). -/
def refErrorTemp (p : StefanSecondOrderParams) (T : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  T x t - p.T_m

theorem refErrorTemp_def (p : StefanSecondOrderParams) (T : ℝ → ℝ → ℝ) (x t : ℝ) :
    refErrorTemp p T x t = T x t - p.T_m :=
  rfl

/-- Reference moving-boundary error state $X(t) = [s(t) - s_{\mathrm{r}},\, \dot{s}(t)]^\top$
(Eq. (11)). -/
def refErrorState (s_r : ℝ) (s sDot : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![s t - s_r, sDot t]

theorem refErrorState_def (s_r : ℝ) (s sDot : ℝ → ℝ) (t : ℝ) :
    refErrorState s_r s sDot t = ![s t - s_r, sDot t] :=
  rfl

/-- Plant matrix $A = \begin{bmatrix} 0 & 1 \\ 0 & -\varepsilon^{-1} \end{bmatrix}$
(Eq. (16)). -/
noncomputable def plantMat2 (p : StefanSecondOrderParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, -p.ε⁻¹]

theorem plantMat2_def (p : StefanSecondOrderParams) :
    plantMat2 p = !![0, 1; 0, -p.ε⁻¹] :=
  rfl

/-- Input vector $B = \begin{bmatrix} 0 \\ -\varepsilon^{-1} \beta \end{bmatrix}$ (Eq. (16)). -/
noncomputable def inputVec2 (p : StefanSecondOrderParams) : Fin 2 → ℝ :=
  ![0, -p.ε⁻¹ * p.β]

theorem inputVec2_def (p : StefanSecondOrderParams) :
    inputVec2 p = ![0, -p.ε⁻¹ * p.β] :=
  rfl

/-- State feedback gain vector $K = \frac{1}{\beta} \begin{bmatrix} c_1 \\ \varepsilon c_2
\end{bmatrix}$ (Eq. (28)). -/
noncomputable def gainVec2 (p : StefanSecondOrderParams) (c₁ c₂ : ℝ) : Fin 2 → ℝ :=
  ![c₁ / p.β, p.ε * c₂ / p.β]

theorem gainVec2_def (p : StefanSecondOrderParams) (c₁ c₂ : ℝ) :
    gainVec2 p c₁ c₂ = ![c₁ / p.β, p.ε * c₂ / p.β] :=
  rfl

/-- Vector backstepping kernel $\phi(x) = K x$ solving (23)–(24) under (26) (Eq. (27)). -/
noncomputable def bkstPhi (p : StefanSecondOrderParams) (c₁ c₂ x : ℝ) : Fin 2 → ℝ :=
  x • gainVec2 p c₁ c₂

theorem bkstPhi_def (p : StefanSecondOrderParams) (c₁ c₂ x : ℝ) :
    bkstPhi p c₁ c₂ x = x • gainVec2 p c₁ c₂ :=
  rfl

/-- Scalar Volterra backstepping kernel $k_{\mathrm{bkst}}(x) = -\frac{1}{\alpha}\phi(x)^\top B =
\frac{c_2}{\alpha} x$ (Eq. (22)). -/
noncomputable def bkstKernel (p : StefanSecondOrderParams) (c₂ x : ℝ) : ℝ :=
  (c₂ / p.α) * x

theorem bkstKernel_def (p : StefanSecondOrderParams) (c₂ x : ℝ) :
    bkstKernel p c₂ x = (c₂ / p.α) * x :=
  rfl

/-- Identity $k_{\mathrm{bkst}}(x) = -\frac{1}{\alpha}\phi(x)^\top B$ (Eq. (22)). -/
theorem bkstKernel_eq_neg_inv_alpha_dot (p : StefanSecondOrderParams) (c₁ c₂ x : ℝ) :
    bkstKernel p c₂ x = -(1 / p.α) * (bkstPhi p c₁ c₂ x ⬝ᵥ inputVec2 p) := by
  simp only [bkstKernel, bkstPhi, gainVec2, inputVec2, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  have hε : p.ε ≠ 0 := p.hε.ne'
  have hβ : p.β ≠ 0 := p.hβ.ne'
  field_simp [hε, hβ]; ring

/-- Backstepping-transformed PDE state $w(x, t)$ (Eq. (17)):
$w(x, t) = u(x, t) - \int_x^{s(t)} k_{\mathrm{bkst}}(x - y) u(y, t)\,dy -
\phi(x - s(t))^\top X(t)$. -/
noncomputable def bkstState (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (T : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (x t : ℝ) : ℝ :=
  refErrorTemp p T x t -
    (∫ y in x..(s t), bkstKernel p c₂ (x - y) * refErrorTemp p T y t) -
    (bkstPhi p c₁ c₂ (x - s t) ⬝ᵥ refErrorState s_r s sDot t)

/-- First spatial derivative of the backstepping state:
$w_x(x, t) = T_x(x, t) - \frac{c_2}{\alpha} \int_x^{s(t)} (T(y, t) - T_{\mathrm{m}})\,dy -
K^\top X(t)$. -/
noncomputable def bkstStateDx (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (T Tx : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Tx x t - (c₂ / p.α) * (∫ y in x..(s t), refErrorTemp p T y t) -
    (gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r s sDot t)

theorem bkstStateDx_def (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (T Tx : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (x t : ℝ) :
    bkstStateDx p s_r c₁ c₂ T Tx s sDot x t =
      Tx x t - (c₂ / p.α) * (∫ y in x..(s t), refErrorTemp p T y t) -
        (gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r s sDot t) :=
  rfl

/-- Second spatial derivative of the backstepping state:
$w_{xx}(x, t) = T_{xx}(x, t) + \frac{c_2}{\alpha} (T(x, t) - T_{\mathrm{m}})$. -/
noncomputable def bkstStateDxx (p : StefanSecondOrderParams) (c₂ : ℝ)
    (T Txx : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Txx x t + (c₂ / p.α) * refErrorTemp p T x t

theorem bkstStateDxx_def (p : StefanSecondOrderParams) (c₂ : ℝ)
    (T Txx : ℝ → ℝ → ℝ) (x t : ℝ) :
    bkstStateDxx p c₂ T Txx x t = Txx x t + (c₂ / p.α) * refErrorTemp p T x t :=
  rfl

/-- Temporal derivative of the backstepping state (RHS of Eq. (37)):
$w_t(x, t) = \alpha w_{xx}(x, t) - (x - s(t)) K^\top A X(t) + \dot{s}(t) K^\top X(t)$. -/
noncomputable def bkstStateDt (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (T Txx : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (x t : ℝ) : ℝ :=
  p.α * bkstStateDxx p c₂ T Txx x t -
    (x - s t) * (gainVec2 p c₁ c₂ ⬝ᵥ (plantMat2 p *ᵥ refErrorState s_r s sDot t)) +
    sDot t * (gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r s sDot t)

theorem bkstStateDt_def (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (T Txx : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (x t : ℝ) :
    bkstStateDt p s_r c₁ c₂ T Txx s sDot x t =
      p.α * bkstStateDxx p c₂ T Txx x t -
        (x - s t) * (gainVec2 p c₁ c₂ ⬝ᵥ (plantMat2 p *ᵥ refErrorState s_r s sDot t)) +
        sDot t * (gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r s sDot t) :=
  rfl

/-- Reference ODE $\dot{X}(t) = A X(t) + B T_x(s(t), t)$ (Eq. (15)). -/
theorem ClassicalStefanSol.refErrorState_hasDerivAt {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ} (sol : ClassicalStefanSol p cfg qc)
    (s_r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (refErrorState s_r sol.s sol.sDot)
      (plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t +
        sol.Tx (sol.s t) t • inputVec2 p) t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (refErrorState s_r sol.s sol.sDot)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ
        ((plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t +
          sol.Tx (sol.s t) t • inputVec2 p) i)) t := by
    rw [hasFDerivAt_pi]
    intro i
    rw [← hasDerivAt_iff_hasFDerivAt]
    fin_cases i
    · simpa [refErrorState, plantMat2, inputVec2, mulVec, dotProduct] using
        (sol.hs_deriv t ht).sub_const s_r
    · have hode := sol.hode t ht
      have hε : p.ε ≠ 0 := p.hε.ne'
      have hval : sol.sDDot t = -p.ε⁻¹ * sol.sDot t + sol.Tx (sol.s t) t * (-p.ε⁻¹ * p.β) := by
        have h1 : p.ε * (sol.sDDot t - (-p.ε⁻¹ * sol.sDot t +
            sol.Tx (sol.s t) t * (-p.ε⁻¹ * p.β))) = 0 := by
          calc p.ε * (sol.sDDot t - (-p.ε⁻¹ * sol.sDot t +
                sol.Tx (sol.s t) t * (-p.ε⁻¹ * p.β)))
              = p.ε * sol.sDDot t + (p.ε * p.ε⁻¹) * sol.sDot t +
                  (p.ε * p.ε⁻¹) * p.β * sol.Tx (sol.s t) t := by ring
            _ = p.ε * sol.sDDot t + sol.sDot t + p.β * sol.Tx (sol.s t) t := by
                  rw [mul_inv_cancel₀ hε]; ring
            _ = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hε)
      refine (sol.hsDot_deriv t ht).congr_deriv ?_
      simp [refErrorState, plantMat2, inputVec2, hval]; ring
  convert hpi using 1
  ext x; simp

/-- Spatial derivative verification: $x \mapsto w(x, t)$ has derivative $w_x(x, t)$ within
$[0, s(t)]$. -/
theorem ClassicalStefanSol.bkstState_hasDerivWithinAt_x {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ} (sol : ClassicalStefanSol p cfg qc)
    (s_r c₁ c₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : x ∈ Icc 0 (sol.s t)) :
    HasDerivWithinAt (fun y ↦ bkstState p s_r c₁ c₂ sol.T sol.s sol.sDot y t)
      (bkstStateDx p s_r c₁ c₂ sol.T sol.Tx sol.s sol.sDot x t) (Icc 0 (sol.s t)) x := by
  have hu_cont : ContinuousOn (fun y ↦ refErrorTemp p sol.T y t) (Icc 0 (sol.s t)) :=
    (sol.hT_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ ⟨ht, hy⟩).sub continuousOn_const
  have hyu_cont : ContinuousOn (fun y ↦ y * refErrorTemp p sol.T y t) (Icc 0 (sol.s t)) :=
    continuousOn_id.mul hu_cont
  have hsplit : ∀ y ∈ Icc 0 (sol.s t),
      (∫ z in y..(sol.s t), bkstKernel p c₂ (y - z) * refErrorTemp p sol.T z t) =
      (c₂ / p.α) * (y * (∫ z in y..(sol.s t), refErrorTemp p sol.T z t) -
        (∫ z in y..(sol.s t), z * refErrorTemp p sol.T z t)) := fun y hy ↦ by
    have hsub := uIcc_subset_Icc hy ⟨(sol.hs_pos t ht).le, le_rfl⟩
    have hi1 : IntervalIntegrable (fun z ↦ y * refErrorTemp p sol.T z t) volume y (sol.s t) :=
      ((hu_cont.mono hsub).intervalIntegrable).const_mul y
    have hi2 : IntervalIntegrable (fun z ↦ z * refErrorTemp p sol.T z t) volume y (sol.s t) :=
      (hyu_cont.mono hsub).intervalIntegrable
    have hfun : (fun z ↦ bkstKernel p c₂ (y - z) * refErrorTemp p sol.T z t) =
        fun z ↦ (c₂ / p.α) * (y * refErrorTemp p sol.T z t - z * refErrorTemp p sol.T z t) := by
      ext z; dsimp [bkstKernel]; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul]
  let clamp : ℝ → ℝ := fun z ↦ max 0 (min z (sol.s t))
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ z : ℝ, clamp z ∈ Icc 0 (sol.s t) := fun z ↦
    ⟨le_max_left _ _, max_le (sol.hs_pos t ht).le (min_le_right _ _)⟩
  have hclamp_eq : ∀ z ∈ Icc 0 (sol.s t), clamp z = z := fun z hz ↦ by
    dsimp [clamp]; rw [min_eq_left hz.2, max_eq_right hz.1]
  have hd_I0 : HasDerivWithinAt (fun y ↦ ∫ z in y..(sol.s t), refErrorTemp p sol.T z t)
      (-refErrorTemp p sol.T x t) (Icc 0 (sol.s t)) x := by
    let f0 : ℝ → ℝ := fun z ↦ refErrorTemp p sol.T (clamp z) t
    have hf0_cont : Continuous f0 := hu_cont.comp_continuous hclamp_cont hclamp_mem
    have hcongr : ∀ y ∈ Icc 0 (sol.s t),
        (∫ z in y..(sol.s t), refErrorTemp p sol.T z t) = ∫ z in y..(sol.s t), f0 z :=
      fun y hy ↦ intervalIntegral.integral_congr fun z hz ↦ by
        have hz' : z ∈ Icc 0 (sol.s t) := uIcc_subset_Icc hy ⟨(sol.hs_pos t ht).le, le_rfl⟩ hz
        dsimp [f0]; rw [hclamp_eq z hz']
    have hd : HasDerivAt (fun y ↦ ∫ z in y..(sol.s t), f0 z) (-f0 x) x :=
      intervalIntegral.integral_hasDerivAt_left
        (hf0_cont.intervalIntegrable x (sol.s t))
        hf0_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hf0_cont.continuousAt
    have hd_w := hd.hasDerivWithinAt (s := Icc 0 (sol.s t))
    have hf0x : f0 x = refErrorTemp p sol.T x t := by dsimp [f0]; rw [hclamp_eq x hx]
    rw [hf0x] at hd_w
    exact hd_w.congr_of_eventuallyEq (eventuallyEq_of_mem self_mem_nhdsWithin hcongr) (hcongr x hx)
  have hd_I1 : HasDerivWithinAt (fun y ↦ ∫ z in y..(sol.s t), z * refErrorTemp p sol.T z t)
      (-(x * refErrorTemp p sol.T x t)) (Icc 0 (sol.s t)) x := by
    let f1 : ℝ → ℝ := fun z ↦ clamp z * refErrorTemp p sol.T (clamp z) t
    have hf1_cont : Continuous f1 := hyu_cont.comp_continuous hclamp_cont hclamp_mem
    have hcongr : ∀ y ∈ Icc 0 (sol.s t),
        (∫ z in y..(sol.s t), z * refErrorTemp p sol.T z t) = ∫ z in y..(sol.s t), f1 z :=
      fun y hy ↦ intervalIntegral.integral_congr fun z hz ↦ by
        have hz' : z ∈ Icc 0 (sol.s t) := uIcc_subset_Icc hy ⟨(sol.hs_pos t ht).le, le_rfl⟩ hz
        dsimp [f1]; rw [hclamp_eq z hz']
    have hd : HasDerivAt (fun y ↦ ∫ z in y..(sol.s t), f1 z) (-f1 x) x :=
      intervalIntegral.integral_hasDerivAt_left
        (hf1_cont.intervalIntegrable x (sol.s t))
        hf1_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hf1_cont.continuousAt
    have hd_w := hd.hasDerivWithinAt (s := Icc 0 (sol.s t))
    have hf1x : f1 x = x * refErrorTemp p sol.T x t := by dsimp [f1]; rw [hclamp_eq x hx]
    rw [hf1x] at hd_w
    exact hd_w.congr_of_eventuallyEq (eventuallyEq_of_mem self_mem_nhdsWithin hcongr) (hcongr x hx)
  have hd_int : HasDerivWithinAt
      (fun y ↦ ∫ z in y..(sol.s t), bkstKernel p c₂ (y - z) * refErrorTemp p sol.T z t)
      ((c₂ / p.α) * (∫ z in x..(sol.s t), refErrorTemp p sol.T z t)) (Icc 0 (sol.s t)) x := by
    have hprod := (hasDerivWithinAt_id x (Icc 0 (sol.s t))).mul hd_I0
    have hsub := (hprod.sub hd_I1).const_mul (c₂ / p.α)
    refine (hsub.congr_of_eventuallyEq (eventuallyEq_of_mem self_mem_nhdsWithin hsplit)
      (hsplit x hx)).congr_deriv ?_
    simp only [id_eq]; ring
  have hd_u : HasDerivWithinAt (fun y ↦ refErrorTemp p sol.T y t)
      (sol.Tx x t) (Icc 0 (sol.s t)) x :=
    (sol.hT_dx_Icc t ht x hx).sub_const p.T_m
  have hd_phi : HasDerivWithinAt
      (fun y ↦ bkstPhi p c₁ c₂ (y - sol.s t) ⬝ᵥ refErrorState s_r sol.s sol.sDot t)
      (gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot t) (Icc 0 (sol.s t)) x := by
    have hlin : (fun y ↦ bkstPhi p c₁ c₂ (y - sol.s t) ⬝ᵥ refErrorState s_r sol.s sol.sDot t) =
        fun y ↦ (y - sol.s t) * (gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot t) := by
      ext y; simp [bkstPhi, dotProduct, Fin.sum_univ_two]; ring
    rw [hlin]
    simpa using ((hasDerivWithinAt_id x (Icc 0 (sol.s t))).sub_const (sol.s t)).mul_const _
  exact (hd_u.sub hd_int).sub hd_phi

/-- Boundary condition $w(s(t), t) = 0$ (Eq. (39)). -/
theorem bkstState_at_interface (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (T : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) {t : ℝ} (hTs : T (s t) t = p.T_m) :
    bkstState p s_r c₁ c₂ T s sDot (s t) t = 0 := by
  simp [bkstState, refErrorTemp, bkstPhi, hTs]

/-- Boundary condition at $x = 0$ (Eqs. (25), (29), (38)): under the feedback heat flux law
`feedbackHeatFlux`, $w_x(0, t) = 0$ for all $t > 0$. -/
theorem ClosedLoopStefanSol.bkstStateDx_zero {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {s_r c₁ c₂ : ℝ} (sol : ClosedLoopStefanSol p cfg s_r c₁ c₂)
    {t : ℝ} (ht : 0 < t) :
    bkstStateDx p s_r c₁ c₂ sol.T sol.Tx sol.s sol.sDot 0 t = 0 := by
  have hbc := sol.toClassical.hbc_left t ht
  rw [sol.hTx_eq] at hbc
  dsimp [bkstStateDx, refErrorTemp, gainVec2, refErrorState]
  rw [feedbackHeatFlux_def] at hbc
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hk : p.k ≠ 0 := p.hk.ne'
  have h1 : p.k * (sol.Tx 0 t -
      ((c₂ / p.α) * (∫ x in (0 : ℝ)..(sol.s t), (sol.T x t - p.T_m)) +
        ((c₁ / p.β) * (sol.s t - s_r) + (p.ε * c₂ / p.β) * sol.sDot t))) = 0 := by
    calc p.k * (sol.Tx 0 t -
          ((c₂ / p.α) * (∫ x in (0 : ℝ)..(sol.s t), (sol.T x t - p.T_m)) +
            ((c₁ / p.β) * (sol.s t - s_r) + (p.ε * c₂ / p.β) * sol.sDot t)))
        = -(-p.k * sol.Tx 0 t -
            ((-(p.k * c₂ / p.α) * (∫ x in (0 : ℝ)..(sol.s t), (sol.T x t - p.T_m))) -
              (p.k / p.β) * (c₁ * (sol.s t - s_r) + c₂ * p.ε * sol.sDot t))) := by ring
      _ = 0 := by rw [hbc, sub_self, neg_zero]
  have hTx0 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hk)
  linarith

/-- Interface spatial derivative relation $w_x(s(t), t) = T_x(s(t), t) - K^\top X(t)$
(yielding $\dot{X}(t) = (A + BK) X(t) + B w_x(s(t), t)$ in Eq. (40)). -/
theorem bkstStateDx_at_interface (p : StefanSecondOrderParams) (s_r c₁ c₂ : ℝ)
    (T Tx : ℝ → ℝ → ℝ) (s sDot : ℝ → ℝ) (t : ℝ) :
    bkstStateDx p s_r c₁ c₂ T Tx s sDot (s t) t =
      Tx (s t) t - (gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r s sDot t) := by
  simp [bkstStateDx]

/-- Second spatial derivative verification: $x \mapsto w_x(x, t)$ has derivative
$w_{xx}(x, t) = T_{xx}(x, t) + \frac{c_2}{\alpha}(T(x, t) - T_{\mathrm{m}})$ on $(0, s(t))$. -/
theorem ClassicalStefanSol.bkstStateDx_hasDerivAt_x {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ} (sol : ClassicalStefanSol p cfg qc)
    (s_r c₁ c₂ : ℝ) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Ioo 0 (sol.s t)) :
    HasDerivAt (fun y ↦ bkstStateDx p s_r c₁ c₂ sol.T sol.Tx sol.s sol.sDot y t)
      (bkstStateDxx p c₂ sol.T sol.Txx x t) x := by
  have hu_cont : ContinuousOn (fun y ↦ refErrorTemp p sol.T y t) (Icc 0 (sol.s t)) :=
    (sol.hT_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ ⟨ht.le, hy⟩).sub continuousOn_const
  let clamp : ℝ → ℝ := fun z ↦ max 0 (min z (sol.s t))
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ z : ℝ, clamp z ∈ Icc 0 (sol.s t) := fun z ↦
    ⟨le_max_left _ _, max_le (sol.hs_pos t ht.le).le (min_le_right _ _)⟩
  have hclamp_eq : ∀ z ∈ Icc 0 (sol.s t), clamp z = z := fun z hz ↦ by
    dsimp [clamp]; rw [min_eq_left hz.2, max_eq_right hz.1]
  let f0 : ℝ → ℝ := fun z ↦ refErrorTemp p sol.T (clamp z) t
  have hf0_cont : Continuous f0 := hu_cont.comp_continuous hclamp_cont hclamp_mem
  have hcongr : ∀ᶠ y in 𝓝 x,
      (∫ z in y..(sol.s t), refErrorTemp p sol.T z t) = ∫ z in y..(sol.s t), f0 z := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    have hz' : z ∈ Icc 0 (sol.s t) := uIcc_subset_Icc hy ⟨(sol.hs_pos t ht.le).le, le_rfl⟩ hz
    dsimp [f0]; rw [hclamp_eq z hz']
  have hd_int : HasDerivAt (fun y ↦ ∫ z in y..(sol.s t), refErrorTemp p sol.T z t)
      (-refErrorTemp p sol.T x t) x := by
    have hd := intervalIntegral.integral_hasDerivAt_left
      (hf0_cont.intervalIntegrable x (sol.s t))
      hf0_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hf0_cont.continuousAt
    have hf0x : f0 x = refErrorTemp p sol.T x t := by
      dsimp [f0]; rw [hclamp_eq x (Ioo_subset_Icc_self hx)]
    rw [hf0x] at hd
    exact hd.congr_of_eventuallyEq hcongr
  have h1 := ((sol.hTx_dx t ht x hx).sub (hd_int.const_mul (c₂ / p.α))).sub_const
    (gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot t)
  refine h1.congr_deriv ?_
  dsimp [bkstStateDxx]; ring

/-- Target PDE verification (Eq. (37)): for $t > 0$ and $x \in (0, s(t))$,
$t \mapsto w(x, t)$ has derivative
$w_t(x, t) = \alpha w_{xx}(x, t) - (x - s(t)) K^\top A X(t) + \dot{s}(t) K^\top X(t)$. -/
theorem ClassicalStefanSol.bkstState_hasDerivAt_t {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {qc : ℝ → ℝ} (sol : ClassicalStefanSol p cfg qc)
    (s_r c₁ c₂ : ℝ) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Ioo 0 (sol.s t)) :
    HasDerivAt (fun r ↦ bkstState p s_r c₁ c₂ sol.T sol.s sol.sDot x r)
      (bkstStateDt p s_r c₁ c₂ sol.T sol.Txx sol.s sol.sDot x t) t := by
  obtain ⟨δ_s, hδ_s, hs_near⟩ := Metric.continuousAt_iff.mp
    ((sol.hs_deriv t ht).continuousAt) ((sol.s t - x) / 2) (by linarith [hx.2])
  let t₁ : ℝ := max (t / 2) (t - δ_s / 2)
  let t₂ : ℝ := t + δ_s / 2
  have ht₁ : t₁ < t := max_lt (by linarith) (by linarith)
  have ht₂ : t < t₂ := by dsimp [t₂]; linarith
  have hx_lt_Icc : ∀ r ∈ Icc t₁ t₂, x < sol.s r := fun r hr ↦ by
    have hr1 : t - δ_s / 2 ≤ r := (le_max_right (t / 2) (t - δ_s / 2)).trans hr.1
    have hr2 : r ≤ t + δ_s / 2 := hr.2
    have hd : dist r t < δ_s := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hsd := hs_near hd
    rw [Real.dist_eq] at hsd
    linarith [(abs_lt.mp hsd).1, hx.2]
  have ht_pos_Icc : ∀ r ∈ Icc t₁ t₂, 0 < r := fun r hr ↦
    lt_of_lt_of_le (by positivity) ((le_max_left (t / 2) (t - δ_s / 2)).trans hr.1)
  have hs_cont : ContinuousOn sol.s (Icc t₁ t₂) := fun r hr ↦
    (sol.hs_deriv r (ht_pos_Icc r hr)).continuousAt.continuousWithinAt
  let F : ℝ → ℝ → ℝ := fun y r ↦ bkstKernel p c₂ (x - y) * refErrorTemp p sol.T y r
  let Ft : ℝ → ℝ → ℝ := fun y r ↦ bkstKernel p c₂ (x - y) * sol.Tt y r
  have hF_cont : ContinuousOn (Function.uncurry F)
      {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc x (sol.s q.2)} := by
    have hk_cont : Continuous (fun q : ℝ × ℝ ↦ bkstKernel p c₂ (x - q.1)) :=
      continuous_const.mul (continuous_const.sub continuous_fst)
    have hsub_dom : {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc x (sol.s q.2)} ⊆
        {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
      fun q hq ↦ ⟨(ht_pos_Icc q.2 hq.1).le, hx.1.le.trans hq.2.1, hq.2.2⟩
    have hT_sub : ContinuousOn (fun q : ℝ × ℝ ↦ refErrorTemp p sol.T q.1 q.2)
        {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc x (sol.s q.2)} :=
      (sol.hT_cont.mono hsub_dom).sub continuousOn_const
    exact hk_cont.continuousOn.mul hT_sub
  have hFt_cont : ContinuousOn (Function.uncurry Ft)
      {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc x (sol.s q.2)} := by
    have hk_cont : Continuous (fun q : ℝ × ℝ ↦ bkstKernel p c₂ (x - q.1)) :=
      continuous_const.mul (continuous_const.sub continuous_fst)
    have hsub_dom : {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc x (sol.s q.2)} ⊆
        {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
      fun q hq ↦ ⟨ht_pos_Icc q.2 hq.1, hx.1.le.trans hq.2.1, hq.2.2⟩
    have hTt_sub : ContinuousOn (fun q : ℝ × ℝ ↦ sol.Tt q.1 q.2)
        {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc x (sol.s q.2)} :=
      sol.hTt_cont.mono hsub_dom
    exact hk_cont.continuousOn.mul hTt_sub
  have hd_int := hasDerivAt_integral_upper_moving (F := F) (Ft := Ft) ht₁ ht₂ hs_cont
    hx_lt_Icc hF_cont hFt_cont
    (fun y r hr hy ↦ ((sol.hT_dt r (ht_pos_Icc r (Ioo_subset_Icc_self hr)) y
      ⟨hx.1.trans hy.1, hy.2⟩).sub_const p.T_m).const_mul _)
    (sol.hs_deriv t ht)
  have hFs : F (sol.s t) t = 0 := by
    simp [F, refErrorTemp, sol.hbc_right t ht.le]
  -- Evaluate ∫_x^{s(t)} k(x - y) T_t(y, t) dy via PDE T_t = α T_xx and antiderivative
  -- G(y) = (x - y) T_x(y, t) + T(y, t)
  have hibp : (∫ y in x..(sol.s t), Ft y t) =
      c₂ * ((x - sol.s t) * sol.Tx (sol.s t) t - refErrorTemp p sol.T x t) := by
    have h_ae : ∀ᵐ y ∂volume, y ∈ uIoc x (sol.s t) → Ft y t = c₂ * ((x - y) * sol.Txx y t) := by
      filter_upwards [ae_iff.2 (show volume {y : ℝ | ¬ y ≠ sol.s t} = 0 by simp)] with y hne hy
      rw [uIoc_of_le hx.2.le] at hy
      have hy_Ioo : y ∈ Ioo 0 (sol.s t) := ⟨hx.1.trans hy.1, lt_of_le_of_ne hy.2 hne⟩
      dsimp [Ft, bkstKernel]
      rw [sol.hpde t ht y hy_Ioo]
      have hα : p.α ≠ 0 := p.hα.ne'
      field_simp [hα]
    rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_const_mul]
    let G : ℝ → ℝ := fun y ↦ (x - y) * sol.Tx y t + sol.T y t
    have hG_cont : ContinuousOn G (Icc x (sol.s t)) := by
      have hsub : Icc x (sol.s t) ⊆ Icc 0 (sol.s t) := fun _ hy ↦ ⟨hx.1.le.trans hy.1, hy.2⟩
      have hTx_s : ContinuousOn (fun y ↦ sol.Tx y t) (Icc x (sol.s t)) :=
        (sol.hTx_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hy ↦ ⟨ht.le, hsub hy⟩)
      have hT_s : ContinuousOn (fun y ↦ sol.T y t) (Icc x (sol.s t)) :=
        (sol.hT_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hy ↦ ⟨ht.le, hsub hy⟩)
      exact ((continuousOn_const.sub continuousOn_id).mul hTx_s).add hT_s
    have hG_deriv : ∀ y ∈ Ioo x (sol.s t), HasDerivAt G ((x - y) * sol.Txx y t) y := fun y hy ↦ by
      have hy_Ioo : y ∈ Ioo 0 (sol.s t) := ⟨hx.1.trans hy.1, hy.2⟩
      have hd1 : HasDerivAt (fun z ↦ (x - z) * sol.Tx z t)
          ((-1) * sol.Tx y t + (x - y) * sol.Txx y t) y :=
        ((hasDerivAt_id y).const_sub x).mul (sol.hTx_dx t ht y hy_Ioo)
      have hd2 : HasDerivAt (fun z ↦ sol.T z t) (sol.Tx y t) y :=
        (sol.hT_dx_Icc t ht.le y (Ioo_subset_Icc_self hy_Ioo)).hasDerivAt
          (Icc_mem_nhds hy_Ioo.1 hy_Ioo.2)
      exact (hd1.add hd2).congr_deriv (by ring)
    have hTxx_s : ContinuousOn (fun y ↦ (x - y) * sol.Txx y t) (uIcc x (sol.s t)) := by
      rw [uIcc_of_le hx.2.le]
      have hsub : Icc x (sol.s t) ⊆ Icc 0 (sol.s t) := fun _ hy ↦ ⟨hx.1.le.trans hy.1, hy.2⟩
      exact (continuousOn_const.sub continuousOn_id).mul
        (sol.hTxx_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hy ↦ ⟨ht, hsub hy⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2.le hG_cont hG_deriv
      hTxx_s.intervalIntegrable]
    dsimp [G, refErrorTemp]
    rw [sol.hbc_right t ht.le, sub_self, zero_mul, zero_add]
    ring
  have hd_u : HasDerivAt (fun r ↦ refErrorTemp p sol.T x r) (sol.Tt x t) t :=
    (sol.hT_dt t ht x hx).sub_const p.T_m
  have hd_phi : HasDerivAt
      (fun r ↦ bkstPhi p c₁ c₂ (x - sol.s r) ⬝ᵥ refErrorState s_r sol.s sol.sDot r)
      ((-sol.sDot t) * (gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot t) +
        (x - sol.s t) * (gainVec2 p c₁ c₂ ⬝ᵥ
          (plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t +
            sol.Tx (sol.s t) t • inputVec2 p))) t := by
    have hfun : (fun r ↦ bkstPhi p c₁ c₂ (x - sol.s r) ⬝ᵥ refErrorState s_r sol.s sol.sDot r) =
        fun r ↦ (x - sol.s r) * (gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot r) := by
      ext r; simp [bkstPhi, dotProduct, Fin.sum_univ_two]; ring
    rw [hfun]
    have hd1 : HasDerivAt (fun r ↦ x - sol.s r) (-sol.sDot t) t :=
      (sol.hs_deriv t ht).const_sub x
    have hd2 : HasDerivAt (fun r ↦ gainVec2 p c₁ c₂ ⬝ᵥ refErrorState s_r sol.s sol.sDot r)
        (gainVec2 p c₁ c₂ ⬝ᵥ
          (plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t +
            sol.Tx (sol.s t) t • inputVec2 p)) t := by
      have hX_pi : HasFDerivAt (refErrorState s_r sol.s sol.sDot)
          (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ
            ((plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t +
              sol.Tx (sol.s t) t • inputVec2 p) i)) t := by
        convert (sol.refErrorState_hasDerivAt s_r ht).hasFDerivAt using 1
        ext x; simp
      have hX := hasFDerivAt_pi.mp hX_pi
      simp only [dotProduct, Fin.sum_univ_two]
      refine (((hX 0).hasDerivAt.const_mul _).add ((hX 1).hasDerivAt.const_mul _)).congr_deriv ?_
      simp
    exact hd1.mul hd2
  refine ((hd_u.sub hd_int).sub hd_phi).congr_deriv ?_
  rw [hFs, zero_mul, zero_add, hibp, sol.hpde t ht x hx]
  dsimp [bkstStateDt, bkstStateDxx]
  have hKB : gainVec2 p c₁ c₂ ⬝ᵥ (plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t +
      sol.Tx (sol.s t) t • inputVec2 p) =
      (gainVec2 p c₁ c₂ ⬝ᵥ (plantMat2 p *ᵥ refErrorState s_r sol.s sol.sDot t)) -
        c₂ * sol.Tx (sol.s t) t := by
    simp only [gainVec2, inputVec2, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    have hε : p.ε ≠ 0 := p.hε.ne'
    have hβ : p.β ≠ 0 := p.hβ.ne'
    field_simp [hε, hβ]; ring
  rw [hKB]
  have hα : p.α ≠ 0 := p.hα.ne'
  field_simp [hα]; ring

/-! ### 2. Setpoint and Gain Conditions (Assumptions 3–4) and Proposition 1 (`prop:safety`) -/

/-- Setpoint lower bound $\underline{s}_{\mathrm{r}}(s_0, v_0, T_0)$ (Eq. (31)):
$\underline{s}_{\mathrm{r}}(s_0, v_0, T_0) := s_0 + \varepsilon v_0 +
\frac{\beta}{\alpha} \int_0^{s_0} (T_0(x) - T_{\mathrm{m}})\,dx$. -/
noncomputable def setpointLowerBoundSecondOrder (p : StefanSecondOrderParams)
    (cfg : StefanInitialConfig) : ℝ :=
  cfg.s₀ + p.ε * cfg.v₀ + (p.β / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m))

/-- Lower bound $\underline{s}_{\mathrm{r}}(s_0, v_0, T_0) \ge s_0$ under Assumptions 1–2
(Eq. (31)). -/
theorem setpointLowerBoundSecondOrder_ge_s₀ {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} (hinit : IsAdmissibleStefanInitial p cfg)
    (hv₀ : IsNonnegInitialVelocity cfg) :
    cfg.s₀ ≤ setpointLowerBoundSecondOrder p cfg := by
  have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m) :=
    intervalIntegral.integral_nonneg hinit.1.le fun x hx ↦
      sub_nonneg.mpr (hinit.2.2.2.1 x hx)
  dsimp [setpointLowerBoundSecondOrder]
  have h1 : 0 ≤ p.ε * cfg.v₀ := mul_nonneg p.hε.le hv₀
  have h2 : 0 ≤ (p.β / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m)) :=
    mul_nonneg (div_pos p.hβ p.hα).le hint_nonneg
  linarith

/-- **Assumption 3 (`ass:setpoint`)**: $s_{\mathrm{r}} > \underline{s}_{\mathrm{r}}(s_0, v_0, T_0)$
(Eq. (30)). -/
def IsValidSetpointSecondOrder (p : StefanSecondOrderParams) (cfg : StefanInitialConfig)
    (s_r : ℝ) : Prop :=
  setpointLowerBoundSecondOrder p cfg < s_r

/-- **Assumption 4 (`ass:gain-safe`)**: safe control gain condition
$0 < c_1 \le c_2$ and $c_2(\underline{s}_{\mathrm{r}} - s_0) < c_1(s_{\mathrm{r}} - s_0)$
(Eq. (32), written division-free so the boundary case $\underline{s}_{\mathrm{r}} = s_0$
with upper bound $+\infty$ is handled uniformly). -/
def IsSafeGainSecondOrder (p : StefanSecondOrderParams) (cfg : StefanInitialConfig)
    (s_r c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂ ∧
    c₂ * (setpointLowerBoundSecondOrder p cfg - cfg.s₀) < c₁ * (s_r - cfg.s₀)

/-- Equivalence with the paper's ratio form in Eq. (32) whenever
$\underline{s}_{\mathrm{r}}(s_0, v_0, T_0) > s_0$. -/
theorem isSafeGainSecondOrder_iff_ratio {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {s_r c₁ c₂ : ℝ}
    (hstrict : cfg.s₀ < setpointLowerBoundSecondOrder p cfg) :
    IsSafeGainSecondOrder p cfg s_r c₁ c₂ ↔
      0 < c₁ ∧ c₁ ≤ c₂ ∧
        c₂ < c₁ * (1 + (s_r - setpointLowerBoundSecondOrder p cfg) /
          (setpointLowerBoundSecondOrder p cfg - cfg.s₀)) := by
  have hden : 0 < setpointLowerBoundSecondOrder p cfg - cfg.s₀ := sub_pos.mpr hstrict
  simp only [IsSafeGainSecondOrder]
  refine and_congr_right fun hc₁ ↦ and_congr_right fun _ ↦ ?_
  have h1 : c₁ * (1 + (s_r - setpointLowerBoundSecondOrder p cfg) /
      (setpointLowerBoundSecondOrder p cfg - cfg.s₀)) =
      c₁ * (s_r - cfg.s₀) / (setpointLowerBoundSecondOrder p cfg - cfg.s₀) := by
    field_simp [hden.ne']; ring
  rw [h1, lt_div_iff₀ hden]

/-- Strict positivity of the initial control input $q_{\mathrm{c}}(0) > 0$ under Assumptions 1–4. -/
theorem ClosedLoopStefanSol.feedbackHeatFlux_zero_pos {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {s_r c₁ c₂ : ℝ}
    (hsafe : IsSafeGainSecondOrder p cfg s_r c₁ c₂)
    (sol : ClosedLoopStefanSol p cfg s_r c₁ c₂) :
    0 < feedbackHeatFlux p s_r c₁ c₂ sol.T sol.s sol.sDot 0 := by
  have hs0 : sol.s 0 = cfg.s₀ := sol.hs_eq ▸ sol.toClassical.hic_s
  have hv0 : sol.sDot 0 = cfg.v₀ := sol.hsDot_eq ▸ sol.toClassical.hic_sDot
  have hs0_pos : 0 < sol.s 0 := sol.hs_eq ▸ sol.toClassical.hs_pos 0 le_rfl
  have hint_eq : (∫ x in (0 : ℝ)..(sol.s 0), (sol.T x 0 - p.T_m)) =
      ∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m) := by
    rw [hs0]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    have hTx0 := sol.toClassical.hic_T x hx
    rw [sol.hT_eq] at hTx0
    rw [hTx0]
  rw [feedbackHeatFlux_def]
  rw [hint_eq, hs0, hv0]
  have hgap := hsafe.2.2
  dsimp [setpointLowerBoundSecondOrder] at hgap
  have hα : p.α ≠ 0 := p.hα.ne'
  have hβ : p.β ≠ 0 := p.hβ.ne'
  have hident : -(p.k * c₂ / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m)) -
      (p.k / p.β) * (c₁ * (cfg.s₀ - s_r) + c₂ * p.ε * cfg.v₀) =
      (p.k / p.β) * (c₁ * (s_r - cfg.s₀) -
        c₂ * (cfg.s₀ + p.ε * cfg.v₀ +
          (p.β / p.α) * (∫ x in (0 : ℝ)..cfg.s₀, (cfg.T₀ x - p.T_m)) - cfg.s₀)) := by
    field_simp [hα, hβ]; ring
  rw [hident]
  exact mul_pos (div_pos p.hk p.hβ) (sub_pos.mpr hgap)

/-- Time-derivative identity for the closed-loop control law (Eq. (34)):
$\dot{q}_{\mathrm{c}}(t) = -c_2 q_{\mathrm{c}}(t) + \frac{k}{\beta}(c_2 - c_1)\dot{s}(t)$
for all $t > 0$. -/
theorem ClosedLoopStefanSol.feedbackHeatFlux_hasDerivAt {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {s_r c₁ c₂ : ℝ}
    (sol : ClosedLoopStefanSol p cfg s_r c₁ c₂) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (feedbackHeatFlux p s_r c₁ c₂ sol.T sol.s sol.sDot)
      (-c₂ * feedbackHeatFlux p s_r c₁ c₂ sol.T sol.s sol.sDot t +
        (p.k / p.β) * (c₂ - c₁) * sol.sDot t) t := by
  let cl := sol.toClassical
  have hs_pos_all : ∀ r ≥ 0, 0 < sol.s r := fun r hr ↦ sol.hs_eq ▸ cl.hs_pos r hr
  have hs_deriv_all : ∀ r > 0, HasDerivAt sol.s (sol.sDot r) r := fun r hr ↦ by
    have hd := cl.hs_deriv r hr
    rwa [sol.hs_eq, sol.hsDot_eq] at hd
  have hsDot_deriv_all : ∀ r > 0, HasDerivAt sol.sDot (sol.sDDot r) r := fun r hr ↦ by
    have hd := cl.hsDot_deriv r hr
    rwa [sol.hsDot_eq, sol.hsDDot_eq] at hd
  let t₁ : ℝ := t / 2
  let t₂ : ℝ := t + 1
  have ht₁ : t₁ < t := by dsimp [t₁]; linarith
  have ht₂ : t < t₂ := by dsimp [t₂]; linarith
  have ht_pos_Icc : ∀ r ∈ Icc t₁ t₂, 0 < r := fun r hr ↦
    lt_of_lt_of_le (by positivity) hr.1
  have hs_cont : ContinuousOn sol.s (Icc t₁ t₂) := fun r hr ↦
    (hs_deriv_all r (ht_pos_Icc r hr)).continuousAt.continuousWithinAt
  have hT_cont_s : ContinuousOn (Function.uncurry sol.T)
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
    convert cl.hT_cont
    · dsimp [cl]; rw [sol.hT_eq]
    · dsimp [cl]; rw [sol.hs_eq]
  have hTt_cont_s : ContinuousOn (Function.uncurry sol.Tt)
      {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
    convert cl.hTt_cont
    · dsimp [cl]; rw [sol.hTt_eq]
    · dsimp [cl]; rw [sol.hs_eq]
  have hsub_dom1 : {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)} ⊆
      {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
    fun q hq ↦ ⟨(ht_pos_Icc q.2 hq.1).le, hq.2⟩
  have hsub_dom2 : {q : ℝ × ℝ | q.2 ∈ Icc t₁ t₂ ∧ q.1 ∈ Icc 0 (sol.s q.2)} ⊆
      {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} :=
    fun q hq ↦ ⟨ht_pos_Icc q.2 hq.1, hq.2⟩
  have hd_int := hasDerivAt_integral_upper_moving
    (F := fun x r ↦ sol.T x r - p.T_m) (Ft := fun x r ↦ sol.Tt x r)
    ht₁ ht₂ hs_cont
    (fun r hr ↦ hs_pos_all r (ht_pos_Icc r hr).le)
    ((hT_cont_s.mono hsub_dom1).sub continuousOn_const)
    (hTt_cont_s.mono hsub_dom2)
    (fun x r hr hx ↦ by
      have hx' : x ∈ Ioo 0 (cl.s r) := by rwa [sol.hs_eq]
      have hdt := cl.hT_dt r (ht_pos_Icc r (Ioo_subset_Icc_self hr)) x hx'
      rw [sol.hT_eq, sol.hTt_eq] at hdt
      exact hdt.sub_const p.T_m)
    (hs_deriv_all t ht)
  have hFs : sol.T (sol.s t) t - p.T_m = 0 := by
    have hbc := cl.hbc_right t ht.le
    rw [sol.hT_eq, sol.hs_eq] at hbc
    linarith
  have hftc : (∫ x in (0 : ℝ)..(sol.s t), sol.Tt x t) =
      p.α * (sol.Tx (sol.s t) t - sol.Tx 0 t) := by
    have h_ae : ∀ᵐ x ∂volume, x ∈ uIoc 0 (sol.s t) → sol.Tt x t = p.α * sol.Txx x t := by
      filter_upwards [ae_iff.2 (show volume {x : ℝ | ¬ x ≠ sol.s t} = 0 by simp)] with x hne hx
      rw [uIoc_of_le (hs_pos_all t ht.le).le] at hx
      have hx_Ioo : x ∈ Ioo 0 (cl.s t) := by
        rw [sol.hs_eq]; exact ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
      have hp := cl.hpde t ht x hx_Ioo
      rwa [sol.hTt_eq, sol.hTxx_eq] at hp
    rw [intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_const_mul]
    have hTx_c : ContinuousOn (fun x ↦ sol.Tx x t) (Icc 0 (sol.s t)) := by
      have h1 : ContinuousOn (Function.uncurry sol.Tx)
          {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
        convert cl.hTx_cont
        · dsimp [cl]; rw [sol.hTx_eq]
        · dsimp [cl]; rw [sol.hs_eq]
      exact h1.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨ht.le, hx⟩
    have hTxx_c : ContinuousOn (fun x ↦ sol.Txx x t) (uIcc 0 (sol.s t)) := by
      rw [uIcc_of_le (hs_pos_all t ht.le).le]
      have h1 : ContinuousOn (Function.uncurry sol.Txx)
          {q : ℝ × ℝ | 0 < q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
        convert cl.hTxx_cont
        · dsimp [cl]; rw [sol.hTxx_eq]
        · dsimp [cl]; rw [sol.hs_eq]
      exact h1.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨ht, hx⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hs_pos_all t ht.le).le hTx_c
      (fun x hx ↦ by
        have hx' : x ∈ Ioo 0 (cl.s t) := by rwa [sol.hs_eq]
        have hd := cl.hTx_dx t ht x hx'
        rwa [sol.hTx_eq, sol.hTxx_eq] at hd)
      hTxx_c.intervalIntegrable]
  have hd_lin : HasDerivAt (fun r ↦ c₁ * (sol.s r - s_r) + c₂ * p.ε * sol.sDot r)
      (c₁ * sol.sDot t + c₂ * p.ε * sol.sDDot t) t :=
    (((hs_deriv_all t ht).sub_const s_r).const_mul c₁).add
      ((hsDot_deriv_all t ht).const_mul (c₂ * p.ε))
  refine (((hd_int.const_mul (-(p.k * c₂ / p.α))).sub
    (hd_lin.const_mul (p.k / p.β)))).congr_deriv ?_
  rw [hFs, zero_mul, zero_add, hftc]
  have hbc0 : -p.k * sol.Tx 0 t = feedbackHeatFlux p s_r c₁ c₂ sol.T sol.s sol.sDot t := by
    have h := cl.hbc_left t ht
    rwa [sol.hTx_eq] at h
  have hode : p.ε * sol.sDDot t = -sol.sDot t - p.β * sol.Tx (sol.s t) t := by
    have h := cl.hode t ht
    rwa [sol.hsDDot_eq, sol.hsDot_eq, sol.hTx_eq, sol.hs_eq] at h
  rw [feedbackHeatFlux_def] at hbc0 ⊢
  have hα : p.α ≠ 0 := p.hα.ne'
  have hβ : p.β ≠ 0 := p.hβ.ne'
  have h1 : -(p.k * c₂ / p.α) * (p.α * (sol.Tx (sol.s t) t - sol.Tx 0 t)) =
      -p.k * c₂ * sol.Tx (sol.s t) t - c₂ * (-p.k * sol.Tx 0 t) := by
    field_simp [hα]; ring
  have h2 : (p.k / p.β) * (c₁ * sol.sDot t + c₂ * p.ε * sol.sDDot t) =
      -((p.k / p.β) * (c₂ - c₁) * sol.sDot t + p.k * c₂ * sol.Tx (sol.s t) t) := by
    calc (p.k / p.β) * (c₁ * sol.sDot t + c₂ * p.ε * sol.sDDot t)
        = (p.k / p.β) * (c₁ * sol.sDot t + c₂ * (p.ε * sol.sDDot t)) := by ring
      _ = (p.k / p.β) * (c₁ * sol.sDot t + c₂ * (-sol.sDot t - p.β * sol.Tx (sol.s t) t)) := by
            rw [hode]
      _ = -((p.k / p.β) * (c₂ - c₁) * sol.sDot t + p.k * c₂ * sol.Tx (sol.s t) t) := by
            field_simp [hβ]; ring
  rw [h1, h2, ← hbc0]
  ring

/-- Continuity of `feedbackHeatFlux` on $[0, \infty)$ (including at $t = 0$). -/
theorem ClosedLoopStefanSol.feedbackHeatFlux_continuousOn {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {s_r c₁ c₂ : ℝ}
    (sol : ClosedLoopStefanSol p cfg s_r c₁ c₂) :
    ContinuousOn (feedbackHeatFlux p s_r c₁ c₂ sol.T sol.s sol.sDot) (Ici 0) := by
  intro t₀ ht₀
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · -- Continuity at t = 0 from the right via uniform continuity of T on [0, 1] × [0, s(t)]
    let cl := sol.toClassical
    have hs_cont : ContinuousOn sol.s (Icc 0 1) := fun r hr ↦ by
      have hd := cl.hs_deriv_Ici r hr.1
      rw [sol.hs_eq, sol.hsDot_eq] at hd
      exact hd.continuousWithinAt.mono fun _ h ↦ h.1
    have hsDot_cont : ContinuousOn sol.sDot (Icc 0 1) := fun r hr ↦ by
      have hd := cl.hsDot_deriv_Ici r hr.1
      rw [sol.hsDot_eq, sol.hsDDot_eq] at hd
      exact hd.continuousWithinAt.mono fun _ h ↦ h.1
    have hT_cont : ContinuousOn (Function.uncurry sol.T)
        {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
      convert cl.hT_cont
      · dsimp [cl]; rw [sol.hT_eq]
      · dsimp [cl]; rw [sol.hs_eq]
    have hint_cont : ContinuousWithinAt
        (fun t ↦ ∫ x in (0 : ℝ)..(sol.s t), (sol.T x t - p.T_m)) (Ici 0) 0 := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hs_cont
      set Smax : ℝ := sol.s t_max
      have hs_le : ∀ t ∈ Icc 0 1, sol.s t ≤ Smax := fun t ht ↦ isMaxOn_iff.mp ht_max t ht
      have hK_prod : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
      have hφ : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1 * sol.s q.2, q.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        (continuousOn_fst.mul
          (hs_cont.comp continuousOn_snd
            (fun (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ hq.2))).prodMk
          continuousOn_snd
      have himg_sub : (fun q : ℝ × ℝ ↦ (q.1 * sol.s q.2, q.2)) ''
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆
          {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.1 ∈ Icc 0 (sol.s q.2)} := by
        rintro _ ⟨⟨ξ, t⟩, ⟨⟨hξ0, hξ1⟩, ht⟩, rfl⟩
        have hst : 0 < sol.s t := sol.hs_eq ▸ cl.hs_pos t ht.1
        exact ⟨ht.1, mul_nonneg hξ0 hst.le, by nlinarith⟩
      have hcomp_img := hK_prod.image_of_continuousOn hφ
      have hF_comp : ContinuousOn (fun q : ℝ × ℝ ↦ sol.T (q.1 * sol.s q.2) q.2 - p.T_m)
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
        ((hT_cont.mono himg_sub).comp hφ (mapsTo_image _ _)).sub continuousOn_const
      obtain ⟨qM, _, hqM⟩ :=
        hK_prod.exists_isMaxOn ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
          (continuous_norm.comp_continuousOn hF_comp)
      set MF : ℝ := ‖sol.T (qM.1 * sol.s qM.2) qM.2 - p.T_m‖
      have hF_bd : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc 0 (sol.s t), |sol.T x t - p.T_m| ≤ MF :=
        fun t ht x hx ↦ by
          have hst : 0 < sol.s t := sol.hs_eq ▸ cl.hs_pos t ht.1
          have hmem : (x / sol.s t, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
            ⟨⟨div_nonneg hx.1 hst.le, (div_le_one hst).mpr hx.2⟩, ht⟩
          have heq : (x / sol.s t) * sol.s t = x := div_mul_cancel₀ x hst.ne'
          dsimp [MF]; rw [← Real.norm_eq_abs, ← heq]
          exact isMaxOn_iff.mp hqM (x / sol.s t, t) hmem
      have huc := Metric.uniformContinuousOn_iff.mp
        (hcomp_img.uniformContinuousOn_of_continuous (hT_cont.mono himg_sub))
      have hs0_pos : 0 < sol.s 0 := sol.hs_eq ▸ cl.hs_pos 0 le_rfl
      have hlen_pos : 0 < sol.s 0 + 1 := by linarith
      obtain ⟨δ₁, hδ₁, hT_unif⟩ := huc (ε / (4 * (sol.s 0 + 1))) (by positivity)
      obtain ⟨δ₂, hδ₂, hs_near⟩ := Metric.continuousWithinAt_iff.mp
        (hs_cont 0 ⟨le_rfl, zero_le_one⟩) (min 1 (ε / (4 * (MF + 1)))) (by positivity)
      refine ⟨min 1 (min δ₁ δ₂), by positivity, fun t ht_ici ht_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht_ici] at ht_dist
      have ht_Icc : t ∈ Icc 0 1 := ⟨ht_ici, ht_dist.le.trans (min_le_left _ _)⟩
      have hst_close : |sol.s t - sol.s 0| < min 1 (ε / (4 * (MF + 1))) := by
        simpa [Real.dist_eq] using hs_near ht_Icc (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht_ici]
          exact ht_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      set μ : ℝ := min (sol.s t) (sol.s 0)
      have hμ_pos : 0 < μ := lt_min (sol.hs_eq ▸ cl.hs_pos t ht_ici) hs0_pos
      have hμ_le_t : μ ≤ sol.s t := min_le_left _ _
      have hμ_le_0 : μ ≤ sol.s 0 := min_le_right _ _
      have hi_t : ∀ a b, a ∈ Icc 0 (sol.s t) → b ∈ Icc 0 (sol.s t) →
          IntervalIntegrable (fun x ↦ sol.T x t - p.T_m) volume a b := fun a b ha hb ↦ by
        have hc : ContinuousOn (fun x ↦ sol.T x t - p.T_m) (Icc 0 (sol.s t)) :=
          (hT_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun _ hx ↦ ⟨ht_ici, hx⟩).sub continuousOn_const
        exact (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
      have hi_0 : ∀ a b, a ∈ Icc 0 (sol.s 0) → b ∈ Icc 0 (sol.s 0) →
          IntervalIntegrable (fun x ↦ sol.T x 0 - p.T_m) volume a b := fun a b ha hb ↦ by
        have hc : ContinuousOn (fun x ↦ sol.T x 0 - p.T_m) (Icc 0 (sol.s 0)) :=
          (hT_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun _ hx ↦ ⟨le_rfl, hx⟩).sub continuousOn_const
        exact (hc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
      have hadj_t := (intervalIntegral.integral_add_adjacent_intervals
        (hi_t 0 μ ⟨le_rfl, (sol.hs_eq ▸ cl.hs_pos t ht_ici).le⟩ ⟨hμ_pos.le, hμ_le_t⟩)
        (hi_t μ (sol.s t) ⟨hμ_pos.le, hμ_le_t⟩
          ⟨(sol.hs_eq ▸ cl.hs_pos t ht_ici).le, le_rfl⟩)).symm
      have hadj_0 := (intervalIntegral.integral_add_adjacent_intervals
        (hi_0 0 μ ⟨le_rfl, hs0_pos.le⟩ ⟨hμ_pos.le, hμ_le_0⟩)
        (hi_0 μ (sol.s 0) ⟨hμ_pos.le, hμ_le_0⟩ ⟨hs0_pos.le, le_rfl⟩)).symm
      have hsub := intervalIntegral.integral_sub
        (hi_t 0 μ ⟨le_rfl, (sol.hs_eq ▸ cl.hs_pos t ht_ici).le⟩ ⟨hμ_pos.le, hμ_le_t⟩)
        (hi_0 0 μ ⟨le_rfl, hs0_pos.le⟩ ⟨hμ_pos.le, hμ_le_0⟩)
      have hI1 : |∫ x in (0 : ℝ)..μ, ((sol.T x t - p.T_m) - (sol.T x 0 - p.T_m))| ≤
          ε / 4 := by
        have hpt : ∀ x ∈ uIoc 0 μ, ‖(sol.T x t - p.T_m) - (sol.T x 0 - p.T_m)‖ ≤
            ε / (4 * (sol.s 0 + 1)) := fun x hx ↦ by
          rw [uIoc_of_le hμ_pos.le] at hx
          have hxt_mem : (x, t) ∈ (fun q : ℝ × ℝ ↦ (q.1 * sol.s q.2, q.2)) ''
              (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
            have hst : 0 < sol.s t := sol.hs_eq ▸ cl.hs_pos t ht_ici
            refine ⟨(x / sol.s t, t), ⟨⟨div_nonneg hx.1.le hst.le,
              (div_le_one hst).mpr (hx.2.trans hμ_le_t)⟩, ht_Icc⟩, ?_⟩
            simp [div_mul_cancel₀ x hst.ne']
          have hx0_mem : (x, (0 : ℝ)) ∈ (fun q : ℝ × ℝ ↦ (q.1 * sol.s q.2, q.2)) ''
              (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
            refine ⟨(x / sol.s 0, 0), ⟨⟨div_nonneg hx.1.le hs0_pos.le,
              (div_le_one hs0_pos).mpr (hx.2.trans hμ_le_0)⟩, le_rfl, zero_le_one⟩, ?_⟩
            simp [div_mul_cancel₀ x hs0_pos.ne']
          have hpd : dist (x, t) (x, (0 : ℝ)) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero,
              abs_of_nonneg ht_ici]
            exact ht_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have hbd := hT_unif (x, t) hxt_mem (x, 0) hx0_mem hpd
          rw [Real.norm_eq_abs]
          have heq : (sol.T x t - p.T_m) - (sol.T x 0 - p.T_m) = sol.T x t - sol.T x 0 := by ring
          rw [heq, ← Real.dist_eq]; exact hbd.le
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hμ_pos.le] at hle
        calc |∫ x in (0 : ℝ)..μ, ((sol.T x t - p.T_m) - (sol.T x 0 - p.T_m))|
            ≤ (ε / (4 * (sol.s 0 + 1))) * μ := hle
          _ ≤ (ε / (4 * (sol.s 0 + 1))) * (sol.s 0 + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε / 4 := by field_simp [hlen_pos.ne']
      have hI2 : |∫ x in μ..(sol.s t), (sol.T x t - p.T_m)| ≤ ε / 4 := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun x ↦ sol.T x t - p.T_m) (C := MF) fun x hx ↦ by
            rw [uIoc_of_le hμ_le_t] at hx
            rw [Real.norm_eq_abs]
            exact hF_bd t ht_Icc x ⟨hμ_pos.le.trans hx.1.le, hx.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hμ_le_t)] at hle
        have hdiff : sol.s t - μ ≤ |sol.s t - sol.s 0| := by
          dsimp [μ]
          rcases le_total (sol.s t) (sol.s 0) with hle' | hle'
          · rw [min_eq_left hle', sub_self]; exact abs_nonneg _
          · rw [min_eq_right hle', abs_of_nonneg (sub_nonneg.mpr hle')]
        have hMF1 : 0 < MF + 1 := by
          positivity [norm_nonneg (sol.T (qM.1 * sol.s qM.2) qM.2 - p.T_m)]
        calc |∫ x in μ..(sol.s t), (sol.T x t - p.T_m)|
            ≤ MF * (sol.s t - μ) := hle
          _ ≤ (MF + 1) * (ε / (4 * (MF + 1))) :=
              mul_le_mul (by linarith) (hdiff.trans (hst_close.le.trans (min_le_right _ _)))
                (sub_nonneg.mpr hμ_le_t) (by positivity)
          _ = ε / 4 := by field_simp [hMF1.ne']
      have hI3 : |∫ x in μ..(sol.s 0), (sol.T x 0 - p.T_m)| ≤ ε / 4 := by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun x ↦ sol.T x 0 - p.T_m) (C := MF) fun x hx ↦ by
            rw [uIoc_of_le hμ_le_0] at hx
            rw [Real.norm_eq_abs]
            exact hF_bd 0 ⟨le_rfl, zero_le_one⟩ x ⟨hμ_pos.le.trans hx.1.le, hx.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hμ_le_0)] at hle
        have hdiff : sol.s 0 - μ ≤ |sol.s t - sol.s 0| := by
          dsimp [μ]
          rcases le_total (sol.s t) (sol.s 0) with hle' | hle'
          · rw [min_eq_left hle', abs_of_nonpos (sub_nonpos.mpr hle'), neg_sub]
          · rw [min_eq_right hle', sub_self]; exact abs_nonneg _
        have hMF1 : 0 < MF + 1 := by
          positivity [norm_nonneg (sol.T (qM.1 * sol.s qM.2) qM.2 - p.T_m)]
        calc |∫ x in μ..(sol.s 0), (sol.T x 0 - p.T_m)|
            ≤ MF * (sol.s 0 - μ) := hle
          _ ≤ (MF + 1) * (ε / (4 * (MF + 1))) :=
              mul_le_mul (by linarith) (hdiff.trans (hst_close.le.trans (min_le_right _ _)))
                (sub_nonneg.mpr hμ_le_0) (by positivity)
          _ = ε / 4 := by field_simp [hMF1.ne']
      rw [Real.dist_eq, hadj_t, hadj_0]
      have hsplit : (∫ x in (0 : ℝ)..μ, (sol.T x t - p.T_m)) +
          (∫ x in μ..(sol.s t), (sol.T x t - p.T_m)) -
          ((∫ x in (0 : ℝ)..μ, (sol.T x 0 - p.T_m)) +
            (∫ x in μ..(sol.s 0), (sol.T x 0 - p.T_m))) =
          (∫ x in (0 : ℝ)..μ, ((sol.T x t - p.T_m) - (sol.T x 0 - p.T_m))) +
            (∫ x in μ..(sol.s t), (sol.T x t - p.T_m)) -
            (∫ x in μ..(sol.s 0), (sol.T x 0 - p.T_m)) := by
        rw [hsub]; ring
      rw [hsplit]
      have ht1 := abs_sub_le
        ((∫ x in (0 : ℝ)..μ, ((sol.T x t - p.T_m) - (sol.T x 0 - p.T_m))) +
          (∫ x in μ..(sol.s t), (sol.T x t - p.T_m)))
        0
        (∫ x in μ..(sol.s 0), (sol.T x 0 - p.T_m))
      rw [sub_zero, zero_sub, abs_neg] at ht1
      have ht2 := abs_add_le
        (∫ x in (0 : ℝ)..μ, ((sol.T x t - p.T_m) - (sol.T x 0 - p.T_m)))
        (∫ x in μ..(sol.s t), (sol.T x t - p.T_m))
      calc |((∫ x in (0 : ℝ)..μ, ((sol.T x t - p.T_m) - (sol.T x 0 - p.T_m))) +
              (∫ x in μ..(sol.s t), (sol.T x t - p.T_m))) -
            (∫ x in μ..(sol.s 0), (sol.T x 0 - p.T_m))|
          ≤ |(∫ x in (0 : ℝ)..μ, ((sol.T x t - p.T_m) - (sol.T x 0 - p.T_m))) +
              (∫ x in μ..(sol.s t), (sol.T x t - p.T_m))| +
            |∫ x in μ..(sol.s 0), (sol.T x 0 - p.T_m)| := ht1
        _ ≤ (|∫ x in (0 : ℝ)..μ, ((sol.T x t - p.T_m) - (sol.T x 0 - p.T_m))| +
              |∫ x in μ..(sol.s t), (sol.T x t - p.T_m)|) +
            |∫ x in μ..(sol.s 0), (sol.T x 0 - p.T_m)| := add_le_add_left ht2 _
        _ ≤ (ε / 4 + ε / 4) + ε / 4 := add_le_add (add_le_add hI1 hI2) hI3
        _ < ε := by linarith
    have hs0_c : ContinuousWithinAt sol.s (Ici 0) 0 :=
      (hs_cont 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    have hsDot0_c : ContinuousWithinAt sol.sDot (Ici 0) 0 :=
      (hsDot_cont 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
    exact (continuousWithinAt_const.mul hint_cont).sub
      (continuousWithinAt_const.mul
        ((continuousWithinAt_const.mul (hs0_c.sub continuousWithinAt_const)).add
          (continuousWithinAt_const.mul hsDot0_c)))
  · exact (sol.feedbackHeatFlux_hasDerivAt ht₀_pos).continuousAt.continuousWithinAt

/-- **Proposition 1 (`prop:safety`, part 1 — Eq. (9))**: under Assumptions 1–4, the boundary heat
flux control law remains strictly positive $q_{\mathrm{c}}(t) > 0$ for all $t \ge 0$. -/
theorem ClosedLoopStefanSol.feedbackHeatFlux_pos {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {s_r c₁ c₂ : ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) (hv₀ : IsNonnegInitialVelocity cfg)
    (hsafe : IsSafeGainSecondOrder p cfg s_r c₁ c₂)
    (sol : ClosedLoopStefanSol p cfg s_r c₁ c₂) {t : ℝ} (ht : 0 ≤ t) :
    0 < feedbackHeatFlux p s_r c₁ c₂ sol.T sol.s sol.sDot t := by
  let qc := feedbackHeatFlux p s_r c₁ c₂ sol.T sol.s sol.sDot
  by_contra hle
  push Not at hle
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ qc r ≤ 0}
  have hS_ne : S.Nonempty := ⟨t, ht, hle⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1⟩
  set tStar : ℝ := sInf S
  have htStar_nonneg : 0 ≤ tStar := le_csInf hS_ne fun _ hr ↦ hr.1
  have hqc_cont := sol.feedbackHeatFlux_continuousOn
  have hqc_tStar_le : qc tStar ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp
      (hqc_cont tStar htStar_nonneg) (qc tStar / 2) (by linarith)
    have hlt_inf : tStar < tStar + δ / 2 := by linarith
    obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt_inf
    have hr_ge : tStar ≤ r := csInf_le hS_bdd hr_mem
    have hdist : dist r tStar < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr_ge)]; linarith
    have hclose := hnear hr_mem.1 hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1, hr_mem.2]
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_nonneg with h0 | hpos
    · have h0_pos := sol.feedbackHeatFlux_zero_pos hsafe
      rw [h0] at h0_pos
      linarith
    · exact hpos
  have hqc_nonneg_on : ∀ r ∈ Icc 0 tStar, 0 ≤ qc r := fun r hr ↦ by
    by_contra hneg
    push Not at hneg
    have hr_le : tStar ≤ r := csInf_le hS_bdd ⟨hr.1, hneg.le⟩
    have hr_eq : r = tStar := le_antisymm hr.2 hr_le
    subst hr_eq
    have hcont_tStar := hqc_cont tStar hr.1
    rw [Metric.continuousWithinAt_iff] at hcont_tStar
    obtain ⟨δ, hδ, hnear⟩ := hcont_tStar (|qc tStar| / 2)
      (by positivity [abs_pos.mpr hneg.ne])
    let u : ℝ := max (tStar / 2) (tStar - δ / 2)
    have hu_nonneg : 0 ≤ u := le_trans (by positivity) (le_max_left _ _)
    have hu_lt : u < tStar := max_lt (by linarith) (by linarith)
    have hu_pos : 0 < qc u := by
      by_contra hle'
      push Not at hle'
      exact absurd (csInf_le hS_bdd ⟨hu_nonneg, hle'⟩) (not_le.mpr hu_lt)
    have hdist : dist u tStar < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_lt.le)]
      linarith [le_max_right (tStar / 2) (tStar - δ / 2)]
    have hclose := hnear hu_nonneg hdist
    rw [Real.dist_eq, abs_of_neg hneg] at hclose
    linarith [(abs_lt.mp hclose).2]
  have hsDot_nonneg_on : ∀ r ∈ Icc 0 tStar, 0 ≤ sol.sDot r := fun r hr ↦ by
    have hcl := sol.toClassical.interfaceVel_nonneg_on hinit hv₀ htStar_pos.le
      (fun u hu ↦ hqc_nonneg_on u ⟨hu.1.le, hu.2⟩) hr
    rwa [sol.hsDot_eq] at hcl
  let g : ℝ → ℝ := fun r ↦ Real.exp (c₂ * r) * qc r
  have hg_cont : ContinuousOn g (Icc 0 tStar) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hqc_cont.mono fun _ hr ↦ hr.1)
  have hg_deriv : ∀ r ∈ Ioo 0 tStar, 0 ≤ deriv g r := fun r hr ↦ by
    have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (c₂ * u)) (c₂ * Real.exp (c₂ * r)) r :=
      (((hasDerivAt_id r).const_mul c₂).exp).congr_deriv (by simp [mul_comm])
    have hd_g : HasDerivAt g
        (Real.exp (c₂ * r) * ((p.k / p.β) * (c₂ - c₁) * sol.sDot r)) r := by
      refine (hd_exp.mul (sol.feedbackHeatFlux_hasDerivAt hr.1)).congr_deriv ?_
      ring
    rw [hd_g.deriv]
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (div_pos p.hk p.hβ).le (sub_nonneg.mpr hsafe.2.1))
        (hsDot_nonneg_on r (Ioo_subset_Icc_self hr)))
  have hmono : MonotoneOn g (Icc 0 tStar) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 tStar) hg_cont
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (c₂ * u)) (c₂ * Real.exp (c₂ * r)) r :=
          (((hasDerivAt_id r).const_mul c₂).exp).congr_deriv (by simp [mul_comm])
        exact (hd_exp.mul
          (sol.feedbackHeatFlux_hasDerivAt hr.1)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact hg_deriv r hr)
  have h0t := hmono ⟨le_rfl, htStar_pos.le⟩ ⟨htStar_pos.le, le_rfl⟩ htStar_pos.le
  dsimp [g] at h0t
  rw [mul_zero, Real.exp_zero, one_mul] at h0t
  have h0_pos : 0 < qc 0 := sol.feedbackHeatFlux_zero_pos hsafe
  have htStar_le : Real.exp (c₂ * tStar) * qc tStar ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hqc_tStar_le
  linarith

/-- **Proposition 1 (`prop:safety`, Eq. (33))**: Let Assumptions 1–4
(`IsAdmissibleStefanInitial`, `IsNonnegInitialVelocity`, `IsValidSetpointSecondOrder`,
`IsSafeGainSecondOrder`) hold. Then any closed-loop solution of (1)–(6) with control law (29)
satisfies for all $t \ge 0$:
1. $0 < q_{\mathrm{c}}(t)$ (hence $0 \le q_{\mathrm{c}}(t)$, Eq. (9)),
2. $T(x, t) \ge T_{\mathrm{m}}$ for all $x \in [0, s(t)]$ (Eq. (7)),
3. $\dot{s}(t) \ge 0$ (Eq. (10)),
4. $s_0 \le s(t) \le s_{\mathrm{r}}$ (Eq. (33)). -/
theorem ClosedLoopStefanSol.safety_and_positivity {p : StefanSecondOrderParams}
    {cfg : StefanInitialConfig} {s_r c₁ c₂ : ℝ}
    (hinit : IsAdmissibleStefanInitial p cfg) (hv₀ : IsNonnegInitialVelocity cfg)
    (hsafe : IsSafeGainSecondOrder p cfg s_r c₁ c₂)
    (sol : ClosedLoopStefanSol p cfg s_r c₁ c₂) :
    (∀ t ≥ 0, 0 < feedbackHeatFlux p s_r c₁ c₂ sol.T sol.s sol.sDot t) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc 0 (sol.s t), p.T_m ≤ sol.T x t) ∧
      (∀ t ≥ 0, 0 ≤ sol.sDot t) ∧
      (∀ t ≥ 0, cfg.s₀ ≤ sol.s t ∧ sol.s t ≤ s_r) := by
  have hqc_pos : ∀ t ≥ 0, 0 < feedbackHeatFlux p s_r c₁ c₂ sol.T sol.s sol.sDot t :=
    fun _ ht ↦ sol.feedbackHeatFlux_pos hinit hv₀ hsafe ht
  have hT_ge : ∀ t ≥ 0, ∀ x ∈ Icc 0 (sol.s t), p.T_m ≤ sol.T x t := fun t ht x hx ↦ by
    have hcl := sol.toClassical.temp_ge_meltingTemp hinit
      (fun r hr ↦ (hqc_pos r hr).le) ht (by simpa [sol.hs_eq] using hx)
    rwa [sol.hT_eq] at hcl
  have hsDot_ge : ∀ t ≥ 0, 0 ≤ sol.sDot t := fun t ht ↦ by
    have hcl := sol.toClassical.interfaceVel_nonneg hinit hv₀
      (fun r hr ↦ (hqc_pos r hr).le) ht
    rwa [sol.hsDot_eq] at hcl
  have hs_bounds : ∀ t ≥ 0, cfg.s₀ ≤ sol.s t ∧ sol.s t ≤ s_r := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have hs_cont : ContinuousOn sol.s (Icc 0 t) := fun r hr ↦ by
        have hd := sol.toClassical.hs_deriv_Ici r hr.1
        rw [sol.hs_eq, sol.hsDot_eq] at hd
        exact hd.continuousWithinAt.mono fun _ h ↦ h.1
      have hmono : MonotoneOn sol.s (Icc 0 t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hs_cont
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            have hd := sol.toClassical.hs_deriv r hr.1
            rw [sol.hs_eq, sol.hsDot_eq] at hd
            exact hd.differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            have hd := sol.toClassical.hs_deriv r hr.1
            rw [sol.hs_eq, sol.hsDot_eq] at hd
            rw [hd.deriv]
            exact hsDot_ge r hr.1.le)
      have h0t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      have hs0 := sol.toClassical.hic_s
      rw [sol.hs_eq] at hs0
      linarith
    · have hq := (hqc_pos t ht).le
      rw [feedbackHeatFlux_def] at hq
      have hint_nonneg : 0 ≤ ∫ x in (0 : ℝ)..(sol.s t), (sol.T x t - p.T_m) :=
        intervalIntegral.integral_nonneg (sol.hs_eq ▸ sol.toClassical.hs_pos t ht).le
          fun x hx ↦ sub_nonneg.mpr (hT_ge t ht x hx)
      have hc₁_pos : 0 < c₁ := hsafe.1
      have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos hsafe.2.1
      have hterm1 : 0 ≤ (p.k * c₂ / p.α) * (∫ x in (0 : ℝ)..(sol.s t), (sol.T x t - p.T_m)) :=
        mul_nonneg (div_pos (mul_pos p.hk hc₂_pos) p.hα).le hint_nonneg
      have hterm2 : 0 ≤ (p.k / p.β) * (c₂ * p.ε * sol.sDot t) :=
        mul_nonneg (div_pos p.hk p.hβ).le
          (mul_nonneg (mul_nonneg hc₂_pos.le p.hε.le) (hsDot_ge t ht))
      have hprod : (p.k / p.β) * c₁ * (sol.s t - s_r) ≤ 0 := by
        linarith [show (p.k / p.β) * (c₁ * (sol.s t - s_r) + c₂ * p.ε * sol.sDot t) =
          (p.k / p.β) * c₁ * (sol.s t - s_r) + (p.k / p.β) * (c₂ * p.ε * sol.sDot t) by ring]
      have hkc₁_pos : 0 < (p.k / p.β) * c₁ := mul_pos (div_pos p.hk p.hβ) hc₁_pos
      have hsub_le : sol.s t - s_r ≤ 0 :=
        nonpos_of_mul_nonpos_right hprod hkc₁_pos
      linarith
  exact ⟨hqc_pos, hT_ge, hsDot_ge, hs_bounds⟩

end Papers.arxiv_2510_06571
