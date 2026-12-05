module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Puntini, "Instability of the
   halocline at the North Pole", arXiv:2509.21378 (v3), https://arxiv.org/abs/2509.21378.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.Rodrigues
public import Papers.arxiv_2509_21378.VorticityAndMeans

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Short-Wavelength WKB Instability and Rodrigues Reduction for North Pole Pollard Waves

Formalizes Section 3 (`new2.tex:318–649`) up to the autonomous planar reduction `\eqref{reduced
explicit}` of Christian Puntini, *"Instability of the halocline at the North Pole"*
(`arXiv:2509.21378v3`).

## Main declarations
* `coriolisMatrix`, `wkbTransportRHS`, `wkb_leading_order_eikonal_and_pressure`,
  `wkb_subleading_velocity_of_parallel`, `wkb_subleading_pressure_and_transport`,
  `hasDerivAt_dotProduct_wkb_eq_zero` — Coriolis operator $\Ell$, WKB $\epsilon$-order balance,
  leading-order eikonal and amplitude transport ODEs, and orthogonality invariance
  (`\eqref{linearized}`–`\eqref{constraint}`).
* `HaloclineWaveParams.basicFlowGrad`, `HaloclineWaveParams.basicFlowGrad_eq_velocityGradient`,
  `HaloclineWaveParams.basicFlowGrad_relations`,
  `HaloclineWaveParams.invJacobianMatrix_mul_hasDerivAt_jacobianMatrix` — Eulerian velocity
  gradient tensor $\nabla\mathbf{U}$ shared by $\mathscr{H}(t)$ and $\mathscr{M}(t)$
  (`\eqref{nablaU}`, `\eqref{relation}`, `new2.tex:417–476`).
* `HaloclineWaveParams.waveVectorInit`, `HaloclineWaveParams.waveVectorInit_dotProduct_self`,
  `HaloclineWaveParams.xiPropagatorUnscaled`, `HaloclineWaveParams.xiPropagator`,
  `HaloclineWaveParams.xiPropagator_eq_invJacobian_mul_jacobian_zero`,
  `HaloclineWaveParams.xiPropagator_mulVec_waveVectorInit`,
  `HaloclineWaveParams.hasDerivAt_xiPropagator_mulVec`,
  `HaloclineWaveParams.xiPropagatorUnscaled_mulVec_waveVectorInit`,
  `HaloclineWaveParams.xiPropagatorUnscaled_mulVec_waveVectorInit_ne` — unit initial wave vector
  $\boldsymbol{\xi}_0$, fundamental wave-vector propagator $\Xi(t) = J(t)^{-1} J(0)$, and
  invariance $\boldsymbol{\xi}(t) \equiv \boldsymbol{\xi}_0$ (`new2.tex:481`, `\eqref{XI}`,
  `\eqref{xiT}`).
* `HaloclineWaveParams.amplitudeMatrix`,
  `HaloclineWaveParams.wkbTransportRHS_eq_amplitudeMatrix_mulVec`,
  `HaloclineWaveParams.amp_one_eq_neg_ratio_amp_two_of_ode` — non-autonomous amplitude ODE
  matrix $M(t)$ and invariant $A_2(t) = -\frac{fm}{k^2\csf} A_3(t)$ (`\eqref{50}`–`\eqref{A2A3}`,
  `new2.tex:507–534`).
* `HaloclineWaveParams.rodriguesAngle`, `HaloclineWaveParams.rodriguesMatrix`,
  `HaloclineWaveParams.rodriguesMatrix_eq_exp_crossProductMatrix`,
  `HaloclineWaveParams.derivRodriguesTranspose_mul_rodriguesMatrix`,
  `HaloclineWaveParams.rotatedSystemMatrix`, `HaloclineWaveParams.planarMatrix`,
  `HaloclineWaveParams.rotatedSystemMatrix_planar_entries`,
  `HaloclineWaveParams.planar_ode_iff_amplitude_ode` — Rodrigues rotation
  $\mathcal{R}(t) \in \mathrm{SO}(3)$ about $\boldsymbol{\xi}_0$ and exact reduction to the
  autonomous $2 \times 2$ planar system $\dot{Q}_{\mathrm{red}} = \Pi Q_{\mathrm{red}}$
  (`\eqref{R}`–`\eqref{reduced explicit}`, `new2.tex:549–649`).

## Source correspondence
* `new2.tex` (`arXiv:2509.21378v3`), Section 3:
  - `\eqref{linearized}`–`\eqref{constraint}` (`new2.tex:322–402`): `coriolisMatrix`,
    `wkbTransportRHS`, `wkb_leading_order_eikonal_and_pressure`,
    `wkb_subleading_velocity_of_parallel`, `wkb_subleading_pressure_and_transport`,
    `hasDerivAt_dotProduct_wkb_eq_zero`.
  - `\eqref{nablaU}`, `\eqref{relation}` (`new2.tex:417–476`): `basicFlowGrad`,
    `basicFlowGrad_eq_velocityGradient`, `basicFlowGrad_relations`,
    `invJacobianMatrix_mul_hasDerivAt_jacobianMatrix`.
  - `new2.tex:481`, `\eqref{XI}`–`\eqref{xiT}` (`new2.tex:484–505`): `waveVectorInit`,
    `xiPropagator`, `xiPropagator_mulVec_waveVectorInit`, `hasDerivAt_xiPropagator_mulVec`,
    `xiPropagatorUnscaled_mulVec_waveVectorInit_ne`.
  - `\eqref{50}`–`\eqref{A2A3}` (`new2.tex:507–534`): `amplitudeMatrix`,
    `wkbTransportRHS_eq_amplitudeMatrix_mulVec`, `amp_one_eq_neg_ratio_amp_two_of_ode`.
  - `\eqref{R}`–`\eqref{reduced explicit}` (`new2.tex:549–649`): `rodriguesMatrix`,
    `rodriguesMatrix_eq_exp_crossProductMatrix`, `derivRodriguesTranspose_mul_rodriguesMatrix`,
    `rotatedSystemMatrix`, `planarMatrix`, `rotatedSystemMatrix_planar_entries`,
    `planar_ode_iff_amplitude_ode`.

## Source notes
* **Omitted $\Delta^{-1}$ factor in `\eqref{XI}` (`new2.tex:484–501`)**: The fundamental solution
  $\Xi(t) = J(t)^{-1} J(0)$ of $\dot{\boldsymbol{\xi}} = -(\nabla\mathbf{U})^T \boldsymbol{\xi}$
  with $\Xi(0) = I_3$ carries the factor $\Delta(s)^{-1} = (1 - m^2 a^2 e^{-2ms})^{-1}$ on rows
  $1$ and $3$; in `\eqref{XI}` (`new2.tex:484–501`), $\Delta^{-1}$ is omitted from rows $1$ and
  $3$, so the printed matrix satisfies $\Xi_{\mathrm{printed}}(t) \boldsymbol{\xi}_0 =
  (0, k/m, \Delta(s) f / (k\csf))^T \neq \boldsymbol{\xi}_0$ whenever $m a e^{-ms} \neq 0$
  (`xiPropagatorUnscaled_mulVec_waveVectorInit_ne`). Restoring $\Delta(s)^{-1}$ yields
  `xiPropagator`, which satisfies $\Xi(0) = I_3$, $\dot{\Xi} = -(\nabla\mathbf{U})^T \Xi$, and
  $\Xi(t) \boldsymbol{\xi}_0 = \boldsymbol{\xi}_0$.
* **Minor typography in `\eqref{252}` (`new2.tex:351, 379`)**: $\Ell A$ stands for
  $\Ell\mathbf{A}$.
-/

public noncomputable section
namespace Papers.arxiv_2509_21378

open scoped Matrix

/-! ### 1. Coriolis operator and WKB leading-order asymptotic reduction (Section 3.1) -/

/-- Horizontal Coriolis matrix $\Ell = \begin{pmatrix} 0 & -f & 0 \\ f & 0 & 0 \\ 0 & 0 & 0
\end{pmatrix}$ in the North Pole $f$-plane approximation. -/
def coriolisMatrix (f : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => -f
    | 1, 0 => f
    | _, _ => 0

lemma coriolisMatrix_apply (f : ℝ) (i j : Fin 3) :
    coriolisMatrix f i j = match i, j with
      | 0, 1 => -f
      | 1, 0 => f
      | _, _ => 0 := by rfl

/-- `coriolisMatrix f` coincides with the cross-product hat matrix of `(0, 0, f)`. -/
theorem coriolisMatrix_eq_crossProductMatrix (f : ℝ) :
    coriolisMatrix f = TauCeti.crossProductMatrix ℝ ![0, 0, f] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coriolisMatrix_apply, TauCeti.crossProductMatrix_apply]

/-- The Coriolis matrix is skew-symmetric: $\Ell^T = -\Ell$. -/
theorem coriolisMatrix_transpose (f : ℝ) : (coriolisMatrix f)ᵀ = -coriolisMatrix f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coriolisMatrix_apply]

/-- Right-hand side $-(\nabla\mathbf{U})\mathbf{A} - \Ell\mathbf{A} +
\frac{\boldsymbol{\xi} \cdot [2(\nabla\mathbf{U})\mathbf{A} + \Ell\mathbf{A}]}{\boldsymbol{\xi}
\cdot \boldsymbol{\xi}} \boldsymbol{\xi}$ of the leading-order WKB amplitude transport ODE. -/
def wkbTransportRHS (gradU : Matrix (Fin 3) (Fin 3) ℝ) (f : ℝ) (ξ A : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  -(gradU *ᵥ A) - coriolisMatrix f *ᵥ A +
    ((ξ ⬝ᵥ (2 • (gradU *ᵥ A) + coriolisMatrix f *ᵥ A)) / (ξ ⬝ᵥ ξ)) • ξ

lemma wkbTransportRHS_def (gradU : Matrix (Fin 3) (Fin 3) ℝ) (f : ℝ) (ξ A : Fin 3 → ℝ) :
    wkbTransportRHS gradU f ξ A =
      -(gradU *ᵥ A) - coriolisMatrix f *ᵥ A +
        ((ξ ⬝ᵥ (2 • (gradU *ᵥ A) + coriolisMatrix f *ᵥ A)) / (ξ ⬝ᵥ ξ)) • ξ := by rfl

/-- Leading-order $O(\epsilon^{-1})$ WKB balance: for $\mathbf{A} \neq 0$ and
$\boldsymbol{\xi} = \nabla\Phi \neq 0$, the divergence constraint
$\mathbf{A} \cdot \boldsymbol{\xi} = 0$ together with
$(\Phi_t + \mathbf{U}\cdot\boldsymbol{\xi})\mathbf{A} = -(B/\rho)\boldsymbol{\xi}$ forces $B = 0$
and the eikonal equation $\Phi_t + \mathbf{U}\cdot\boldsymbol{\xi} = 0$. -/
theorem wkb_leading_order_eikonal_and_pressure {ξ A : Fin 3 → ℝ} {eikonal B ρ : ℝ}
    (hξ : ξ ⬝ᵥ ξ ≠ 0) (hA : A ≠ 0) (hρ : ρ ≠ 0)
    (horth : A ⬝ᵥ ξ = 0) (hmom : eikonal • A = -(B / ρ) • ξ) :
    B = 0 ∧ eikonal = 0 := by
  have hB : B = 0 := by
    have hdot := congrArg (fun v ↦ v ⬝ᵥ ξ) hmom
    simp only [smul_dotProduct, horth, smul_eq_mul, mul_zero] at hdot
    have hdiv : -(B / ρ) = 0 := by
      rcases mul_eq_zero.mp hdot.symm with h | h
      · exact h
      · exact absurd h hξ
    have hdiv0 : B / ρ = 0 := neg_eq_zero.mp hdiv
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hρ
  refine ⟨hB, ?_⟩
  have hA_dot : A ⬝ᵥ A ≠ 0 := fun h ↦ hA (dotProduct_self_eq_zero.mp h)
  have hdotA := congrArg (fun v ↦ v ⬝ᵥ A) hmom
  simp only [hB, zero_div, neg_zero, zero_smul, smul_dotProduct, zero_dotProduct,
    smul_eq_mul] at hdotA
  exact (mul_eq_zero.mp hdotA).resolve_right hA_dot

/-- Subleading $O(1)$ incompressibility balance $\nabla \cdot \mathbf{A} + i \mathcal{A} \cdot
\boldsymbol{\xi} = 0$: when $\mathcal{A}$ is parallel to $\boldsymbol{\xi} \neq 0$,
$\mathcal{A} = i \frac{\nabla \cdot \mathbf{A}}{\|\boldsymbol{\xi}\|^2} \boldsymbol{\xi}$. -/
theorem wkb_subleading_velocity_of_parallel {ξ : Fin 3 → ℝ} {dA : ℝ} {subAmp : Fin 3 → ℂ}
    (hξ : ξ ⬝ᵥ ξ ≠ 0)
    (hdiv : (dA : ℂ) + Complex.I * (subAmp ⬝ᵥ fun i ↦ (ξ i : ℂ)) = 0)
    (hpar : ∃ c : ℂ, subAmp = c • fun i ↦ (ξ i : ℂ)) :
    subAmp = (Complex.I * ((dA : ℂ) / ((ξ ⬝ᵥ ξ : ℝ) : ℂ))) • fun i ↦ (ξ i : ℂ) := by
  obtain ⟨c, rfl⟩ := hpar
  have hdot_eq : ((fun i ↦ (ξ i : ℂ)) ⬝ᵥ fun i ↦ (ξ i : ℂ)) = ((ξ ⬝ᵥ ξ : ℝ) : ℂ) := by
    simp [dotProduct, Fin.sum_univ_three]
  have hξc : ((ξ ⬝ᵥ ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  simp only [smul_dotProduct, hdot_eq, smul_eq_mul] at hdiv
  have hc : c = Complex.I * ((dA : ℂ) / ((ξ ⬝ᵥ ξ : ℝ) : ℂ)) := by
    have h1 : Complex.I * (c * ((ξ ⬝ᵥ ξ : ℝ) : ℂ)) = -(dA : ℂ) := eq_neg_of_add_eq_zero_right hdiv
    have h2 : -(Complex.I * (Complex.I * (c * ((ξ ⬝ᵥ ξ : ℝ) : ℂ)))) =
        -(Complex.I * -(dA : ℂ)) := congrArg (fun z ↦ -(Complex.I * z)) h1
    have h3 : c * ((ξ ⬝ᵥ ξ : ℝ) : ℂ) = Complex.I * (dA : ℂ) := by
      calc c * ((ξ ⬝ᵥ ξ : ℝ) : ℂ)
          = -(Complex.I * (Complex.I * (c * ((ξ ⬝ᵥ ξ : ℝ) : ℂ)))) := by
              rw [← mul_assoc, Complex.I_mul_I]; ring
        _ = -(Complex.I * -(dA : ℂ)) := h2
        _ = Complex.I * (dA : ℂ) := by ring
    exact ((eq_div_iff hξc).mpr h3).trans (mul_div_assoc _ _ _)
  rw [hc]

/-- Subleading $O(1)$ momentum balance along a trajectory solving $\frac{D\boldsymbol{\xi}}{Dt} =
-(\nabla\mathbf{U})^T \boldsymbol{\xi}$: differentiating $\mathbf{A} \cdot \boldsymbol{\xi} = 0$
uniquely determines the subleading pressure $\mathcal{B} = i\rho \frac{\boldsymbol{\xi} \cdot
[2(\nabla\mathbf{U})\mathbf{A} + \Ell\mathbf{A}]}{\|\boldsymbol{\xi}\|^2}$ and yields the
leading-order WKB amplitude transport equation. -/
theorem wkb_subleading_pressure_and_transport {gradU : Matrix (Fin 3) (Fin 3) ℝ} {f : ℝ}
    {ξ A dtA : Fin 3 → ℝ} {ρ : ℝ} {subPress : ℂ}
    (hξ : ξ ⬝ᵥ ξ ≠ 0) (hρ : ρ ≠ 0)
    (hsub : ∀ i, ((dtA i + (gradU *ᵥ A) i + (coriolisMatrix f *ᵥ A) i : ℝ) : ℂ) =
      -(Complex.I * (subPress / (ρ : ℂ)) * (ξ i : ℂ)))
    (horth_dt : dtA ⬝ᵥ ξ + A ⬝ᵥ (-(gradUᵀ *ᵥ ξ)) = 0) :
    subPress = Complex.I * (ρ : ℂ) *
      (((ξ ⬝ᵥ (2 • (gradU *ᵥ A) + coriolisMatrix f *ᵥ A)) / (ξ ⬝ᵥ ξ) : ℝ) : ℂ) ∧
    dtA = wkbTransportRHS gradU f ξ A := by
  have hξc : ((ξ ⬝ᵥ ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hdot_alg : A ⬝ᵥ (gradUᵀ *ᵥ ξ) = ξ ⬝ᵥ (gradU *ᵥ A) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  have hdtA_dot : dtA ⬝ᵥ ξ = ξ ⬝ᵥ (gradU *ᵥ A) := by
    rw [dotProduct_neg, hdot_alg] at horth_dt
    linarith
  have hsum_c : (((dtA + gradU *ᵥ A + coriolisMatrix f *ᵥ A) ⬝ᵥ ξ : ℝ) : ℂ) =
      -(Complex.I * (subPress / (ρ : ℂ)) * ((ξ ⬝ᵥ ξ : ℝ) : ℂ)) := by
    have hlin : ∑ i : Fin 3,
        ((dtA i + (gradU *ᵥ A) i + (coriolisMatrix f *ᵥ A) i : ℝ) : ℂ) * (ξ i : ℂ) =
        ∑ i : Fin 3, -(Complex.I * (subPress / (ρ : ℂ)) * (ξ i : ℂ)) * (ξ i : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hsub i]
    have hL : (((dtA + gradU *ᵥ A + coriolisMatrix f *ᵥ A) ⬝ᵥ ξ : ℝ) : ℂ) =
        ∑ i : Fin 3,
          ((dtA i + (gradU *ᵥ A) i + (coriolisMatrix f *ᵥ A) i : ℝ) : ℂ) * (ξ i : ℂ) := by
      simp [dotProduct, Fin.sum_univ_three]
    have hR : ∑ i : Fin 3, -(Complex.I * (subPress / (ρ : ℂ)) * (ξ i : ℂ)) * (ξ i : ℂ) =
        -(Complex.I * (subPress / (ρ : ℂ)) *
          ((ξ ⬝ᵥ ξ : ℝ) : ℂ)) := by
      simp only [dotProduct, Fin.sum_univ_three,
        Complex.ofReal_add, Complex.ofReal_mul]
      ring
    rw [hL, hlin, hR]
  have hreal_dot : (dtA + gradU *ᵥ A + coriolisMatrix f *ᵥ A) ⬝ᵥ ξ =
      ξ ⬝ᵥ (2 • (gradU *ᵥ A) + coriolisMatrix f *ᵥ A) := by
    simp only [add_dotProduct, hdtA_dot, dotProduct_add, dotProduct_smul,
      dotProduct_comm (gradU *ᵥ A) ξ, dotProduct_comm (coriolisMatrix f *ᵥ A) ξ]
    ring
  rw [hreal_dot] at hsum_c
  set numR : ℝ := ξ ⬝ᵥ (2 • (gradU *ᵥ A) + coriolisMatrix f *ᵥ A)
  have hsubPress : subPress = Complex.I * (ρ : ℂ) * ((numR / (ξ ⬝ᵥ ξ) : ℝ) : ℂ) := by
    have h1 : Complex.I * (subPress / (ρ : ℂ)) * ((ξ ⬝ᵥ ξ : ℝ) : ℂ) = -(numR : ℂ) :=
      neg_eq_iff_eq_neg.mp hsum_c.symm
    have h2 : -(Complex.I * (Complex.I * (subPress / (ρ : ℂ)) * ((ξ ⬝ᵥ ξ : ℝ) : ℂ))) =
        -(Complex.I * -(numR : ℂ)) := congrArg (fun z ↦ -(Complex.I * z)) h1
    have h3 : (subPress / (ρ : ℂ)) * ((ξ ⬝ᵥ ξ : ℝ) : ℂ) = Complex.I * (numR : ℂ) := by
      calc (subPress / (ρ : ℂ)) * ((ξ ⬝ᵥ ξ : ℝ) : ℂ)
          = -(Complex.I * (Complex.I * (subPress / (ρ : ℂ)) * ((ξ ⬝ᵥ ξ : ℝ) : ℂ))) := by
              rw [← mul_assoc, ← mul_assoc, Complex.I_mul_I]; ring
        _ = -(Complex.I * -(numR : ℂ)) := h2
        _ = Complex.I * (numR : ℂ) := by ring
    have h4 : subPress / (ρ : ℂ) = Complex.I * ((numR / (ξ ⬝ᵥ ξ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]
      exact ((eq_div_iff hξc).mpr h3).trans (mul_div_assoc _ _ _)
    exact (div_eq_iff hρc).mp h4 |>.trans (by ring)
  refine ⟨hsubPress, ?_⟩
  ext i
  have hi := hsub i
  rw [hsubPress, Complex.ofReal_div] at hi
  have hi_simp : ((dtA i + (gradU *ᵥ A) i + (coriolisMatrix f *ᵥ A) i : ℝ) : ℂ) =
      (((numR / (ξ ⬝ᵥ ξ)) * ξ i : ℝ) : ℂ) := by
    rw [hi, Complex.ofReal_mul, Complex.ofReal_div]
    have hcancel : -(Complex.I * (Complex.I * (ρ : ℂ) * ((numR : ℂ) / ((ξ ⬝ᵥ ξ : ℝ) : ℂ)) /
        (ρ : ℂ)) * (ξ i : ℂ)) =
        -(Complex.I * Complex.I) * ((ρ : ℂ) / (ρ : ℂ)) *
          ((numR : ℂ) / ((ξ ⬝ᵥ ξ : ℝ) : ℂ)) * (ξ i : ℂ) := by ring
    rw [hcancel, Complex.I_mul_I, div_self hρc]
    ring
  have hreal_i := Complex.ofReal_injective hi_simp
  rw [wkbTransportRHS_def, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Any trajectory $(\boldsymbol{\xi}(t), \mathbf{A}(t))$ solving the leading-order WKB system
preserves the orthogonality constraint $\mathbf{A}(t) \cdot \boldsymbol{\xi}(t) = 0$. -/
theorem hasDerivAt_dotProduct_wkb_eq_zero {gradU : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {f : ℝ}
    {ξ A : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hξ : ∀ i, HasDerivAt (fun s ↦ ξ s i) ((-(gradU t)ᵀ *ᵥ ξ t) i) t)
    (hA : ∀ i, HasDerivAt (fun s ↦ A s i) (wkbTransportRHS (gradU t) f (ξ t) (A t) i) t) :
    HasDerivAt (fun s ↦ A s ⬝ᵥ ξ s) 0 t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 3, A s i * ξ s i)
      (∑ i : Fin 3, (wkbTransportRHS (gradU t) f (ξ t) (A t) i * ξ t i +
        A t i * (-(gradU t)ᵀ *ᵥ ξ t) i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hA i).mul (hξ i)
  have hfn : (fun s ↦ A s ⬝ᵥ ξ s) = fun s ↦ ∑ i : Fin 3, A s i * ξ s i := by
    ext s; simp [dotProduct]
  rw [hfn]
  refine hsum.congr_deriv ?_
  have hsum_eq : ∑ i : Fin 3, (wkbTransportRHS (gradU t) f (ξ t) (A t) i * ξ t i +
      A t i * (-(gradU t)ᵀ *ᵥ ξ t) i) =
      wkbTransportRHS (gradU t) f (ξ t) (A t) ⬝ᵥ ξ t + A t ⬝ᵥ (-(gradU t)ᵀ *ᵥ ξ t) := by
    simp [dotProduct, Finset.sum_add_distrib]
  rw [hsum_eq, wkbTransportRHS_def, add_dotProduct, sub_dotProduct, neg_dotProduct,
    smul_dotProduct, smul_eq_mul]
  have hadj : A t ⬝ᵥ (-(gradU t)ᵀ *ᵥ ξ t) = -((gradU t *ᵥ A t) ⬝ᵥ ξ t) := by
    simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]
    ring
  rw [hadj]
  by_cases hξ0 : ξ t ⬝ᵥ ξ t = 0
  · have hξ_zero : ξ t = 0 := dotProduct_self_eq_zero.mp hξ0
    simp [hξ_zero]
  · rw [div_mul_cancel₀ _ hξ0, dotProduct_add, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat,
      dotProduct_comm (ξ t) (gradU t *ᵥ A t), dotProduct_comm (ξ t) (coriolisMatrix f *ᵥ A t)]
    ring

/-! ### 2. Eulerian velocity gradient and wave-vector evolution (Section 3.2) -/

namespace HaloclineWaveParams

/-- Eulerian velocity gradient tensor $\nabla\mathbf{U} = \begin{pmatrix} U_x & 0 & U_z \\
V_x & 0 & V_z \\ W_x & 0 & W_z \end{pmatrix}$ shared by both $\mathscr{H}(t)$ and
$\mathscr{M}(t)$. -/
def basicFlowGrad (p : HaloclineWaveParams) (q s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (p.jacobianDet s)⁻¹ * match i, j with
    | 0, 0 => -p.m * p.a * p.c * p.k * Real.exp (-p.m * s) * Real.sin (p.phase q t)
    | 0, 2 => p.m ^ 2 * p.a * p.c * Real.exp (-p.m * s) *
        (p.m * p.a * Real.exp (-p.m * s) - Real.cos (p.phase q t))
    | 1, 0 => p.f * p.m * p.a * Real.exp (-p.m * s) *
        (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s))
    | 1, 2 => -(p.f * p.m ^ 2 * p.a / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t)
    | 2, 0 => -p.k ^ 2 * p.c * p.a * Real.exp (-p.m * s) *
        (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s))
    | 2, 2 => p.k * p.m * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)
    | _, _ => 0

lemma basicFlowGrad_apply (p : HaloclineWaveParams) (q s t : ℝ) (i j : Fin 3) :
    p.basicFlowGrad q s t i j = (p.jacobianDet s)⁻¹ * match i, j with
      | 0, 0 => -p.m * p.a * p.c * p.k * Real.exp (-p.m * s) * Real.sin (p.phase q t)
      | 0, 2 => p.m ^ 2 * p.a * p.c * Real.exp (-p.m * s) *
          (p.m * p.a * Real.exp (-p.m * s) - Real.cos (p.phase q t))
      | 1, 0 => p.f * p.m * p.a * Real.exp (-p.m * s) *
          (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s))
      | 1, 2 => -(p.f * p.m ^ 2 * p.a / p.k) * Real.exp (-p.m * s) * Real.sin (p.phase q t)
      | 2, 0 => -p.k ^ 2 * p.c * p.a * Real.exp (-p.m * s) *
          (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s))
      | 2, 2 => p.k * p.m * p.c * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t)
      | _, _ => 0 := by rfl

/-- `basicFlowGrad` coincides with `velocityGradient` from Section 2.5. -/
theorem basicFlowGrad_eq_velocityGradient (p : HaloclineWaveParams) (q s t : ℝ) :
    p.basicFlowGrad q s t = p.velocityGradient q s t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basicFlowGrad_apply, velocityGradient_apply]

/-- Incompressibility and proportionality relations $U_x = -W_z$, $V_x = -\frac{fm}{k^2\csf} W_x$,
and $V_z = -\frac{fm}{k^2\csf} W_z$. -/
theorem basicFlowGrad_relations (p : HaloclineWaveParams) (q s t : ℝ) :
    p.basicFlowGrad q s t 0 0 = -p.basicFlowGrad q s t 2 2 ∧
    p.basicFlowGrad q s t 1 0 = -(p.f * p.m / (p.k ^ 2 * p.c)) * p.basicFlowGrad q s t 2 0 ∧
    p.basicFlowGrad q s t 1 2 = -(p.f * p.m / (p.k ^ 2 * p.c)) * p.basicFlowGrad q s t 2 2 := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hc : p.c ≠ 0 := p.hc
  simp only [basicFlowGrad_apply]
  refine ⟨by ring, ?_, ?_⟩
  · field_simp [hk, hc]
  · field_simp [hk, hc]

/-- Initial wave vector $\boldsymbol{\xi}_0 = (0, k/m, f/(k\csf))$. -/
def waveVectorInit (p : HaloclineWaveParams) : Fin 3 → ℝ :=
  ![0, p.k / p.m, p.f / (p.k * p.c)]

@[simp]
lemma waveVectorInit_zero (p : HaloclineWaveParams) : p.waveVectorInit 0 = 0 := by rfl

@[simp]
lemma waveVectorInit_one (p : HaloclineWaveParams) : p.waveVectorInit 1 = p.k / p.m := by rfl

@[simp]
lemma waveVectorInit_two (p : HaloclineWaveParams) :
    p.waveVectorInit 2 = p.f / (p.k * p.c) := by rfl

private lemma nonzero_kmc (p : HaloclineWaveParams) : p.k ≠ 0 ∧ p.m ≠ 0 ∧ p.c ≠ 0 :=
  ⟨ne_of_gt p.hk, ne_of_gt p.hm, p.hc⟩

/-- The initial wave vector $\boldsymbol{\xi}_0$ has unit Euclidean norm:
$\boldsymbol{\xi}_0 \cdot \boldsymbol{\xi}_0 = 1$. -/
theorem waveVectorInit_dotProduct_self (p : HaloclineWaveParams) :
    p.waveVectorInit ⬝ᵥ p.waveVectorInit = 1 := by
  obtain ⟨hk, hm, hc⟩ := p.nonzero_kmc
  have hrel := p.m_sq_mul_sub_f_sq
  simp only [dotProduct, Fin.sum_univ_three, waveVectorInit_zero, waveVectorInit_one,
    waveVectorInit_two]
  field_simp [hk, hm, hc]
  linarith

/-- Auxiliary ratio identity $\frac{f^2 m^2}{f^2 m^2 + k^4 \csf^2} = \frac{f^2}{k^2 \csf^2}$
used in simplifying the WKB transport operator. -/
theorem f_sq_mul_m_sq_div_eq (p : HaloclineWaveParams) :
    p.f ^ 2 * p.m ^ 2 / (p.f ^ 2 * p.m ^ 2 + p.k ^ 4 * p.c ^ 2) =
      p.f ^ 2 / (p.k ^ 2 * p.c ^ 2) := by
  obtain ⟨hk, _, hc⟩ := p.nonzero_kmc
  have hrel := p.m_sq_mul_sub_f_sq
  have hden : p.f ^ 2 * p.m ^ 2 + p.k ^ 4 * p.c ^ 2 ≠ 0 := by
    have h1 : 0 < p.f ^ 2 * p.m ^ 2 := mul_pos (sq_pos_of_pos p.hf) (sq_pos_of_pos p.hm)
    have h2 : 0 ≤ p.k ^ 4 * p.c ^ 2 := mul_nonneg (by positivity) (sq_nonneg p.c)
    linarith
  field_simp [hden, hk, hc]
  linear_combination p.f ^ 2 * hrel

/-- The initial wave vector $\boldsymbol{\xi}_0$ lies in the kernel of $(\nabla\mathbf{U})^T$,
so the constant trajectory $t \mapsto \boldsymbol{\xi}_0$ solves
$\frac{d\boldsymbol{\xi}}{dt} = -(\nabla\mathbf{U})^T \boldsymbol{\xi}$. -/
theorem basicFlowGrad_transpose_mulVec_waveVectorInit (p : HaloclineWaveParams) (q s t : ℝ) :
    (p.basicFlowGrad q s t)ᵀ *ᵥ p.waveVectorInit = 0 := by
  obtain ⟨hk, hm, hc⟩ := p.nonzero_kmc
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, basicFlowGrad_apply]
    field_simp [hk, hm, hc]; ring
  · simp [Matrix.mulVec, dotProduct, basicFlowGrad_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, basicFlowGrad_apply]
    field_simp [hk, hm, hc]; ring

/-- The Jacobian matrix $J(q, s, t)$ fixes $\boldsymbol{\xi}_0$:
$J(q, s, t) \boldsymbol{\xi}_0 = \boldsymbol{\xi}_0$. -/
theorem jacobianMatrix_mulVec_waveVectorInit (p : HaloclineWaveParams) (q s t : ℝ) :
    p.jacobianMatrix q s t *ᵥ p.waveVectorInit = p.waveVectorInit := by
  obtain ⟨hk, hm, hc⟩ := p.nonzero_kmc
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, jacobianMatrix_apply]
    field_simp [hk, hm, hc]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, jacobianMatrix_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, jacobianMatrix_apply]
    field_simp [hk, hm, hc]; ring

/-- Unscaled wave-vector propagator matrix without the $\Delta(s)^{-1}$ factor on rows $0$
and $2$. -/
def xiPropagatorUnscaled (p : HaloclineWaveParams) (q s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 + p.m * p.a * Real.exp (-p.m * s) * (Real.cos (p.phase q t) - Real.cos (p.k * q)) -
        p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) * Real.cos (p.k * p.c * t)
    | 0, 1 => (p.f / (p.k * p.c)) *
        (p.m * p.a * Real.exp (-p.m * s) * (Real.sin (p.phase q t) - Real.sin (p.k * q)) -
          p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) * Real.sin (p.k * p.c * t))
    | 0, 2 => p.k * p.a * Real.exp (-p.m * s) * (Real.sin (p.k * q) - Real.sin (p.phase q t)) +
        p.m * p.k * p.a ^ 2 * Real.exp (-2 * p.m * s) * Real.sin (p.k * p.c * t)
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => 0
    | 2, 0 => (p.m ^ 2 * p.a / p.k) * Real.exp (-p.m * s) *
        (Real.sin (p.k * q) - Real.sin (p.phase q t)) -
        (p.m ^ 3 * p.a ^ 2 / p.k) * Real.exp (-2 * p.m * s) * Real.sin (p.k * p.c * t)
    | 2, 1 => (p.f / (p.k ^ 2 * p.c)) *
        (p.m ^ 3 * p.a ^ 2 * Real.exp (-2 * p.m * s) * (Real.cos (p.k * p.c * t) - 1) +
          p.m ^ 2 * p.a * Real.exp (-p.m * s) * (Real.cos (p.phase q t) - Real.cos (p.k * q)))
    | 2, 2 => 1 - p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) * Real.cos (p.k * p.c * t) -
        p.m * p.a * Real.exp (-p.m * s) * (Real.cos (p.phase q t) - Real.cos (p.k * q))

lemma xiPropagatorUnscaled_apply (p : HaloclineWaveParams) (q s t : ℝ) (i j : Fin 3) :
    p.xiPropagatorUnscaled q s t i j = match i, j with
      | 0, 0 => 1 + p.m * p.a * Real.exp (-p.m * s) *
          (Real.cos (p.phase q t) - Real.cos (p.k * q)) -
          p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) * Real.cos (p.k * p.c * t)
      | 0, 1 => (p.f / (p.k * p.c)) *
          (p.m * p.a * Real.exp (-p.m * s) * (Real.sin (p.phase q t) - Real.sin (p.k * q)) -
            p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) * Real.sin (p.k * p.c * t))
      | 0, 2 => p.k * p.a * Real.exp (-p.m * s) * (Real.sin (p.k * q) - Real.sin (p.phase q t)) +
          p.m * p.k * p.a ^ 2 * Real.exp (-2 * p.m * s) * Real.sin (p.k * p.c * t)
      | 1, 0 => 0
      | 1, 1 => 1
      | 1, 2 => 0
      | 2, 0 => (p.m ^ 2 * p.a / p.k) * Real.exp (-p.m * s) *
          (Real.sin (p.k * q) - Real.sin (p.phase q t)) -
          (p.m ^ 3 * p.a ^ 2 / p.k) * Real.exp (-2 * p.m * s) * Real.sin (p.k * p.c * t)
      | 2, 1 => (p.f / (p.k ^ 2 * p.c)) *
          (p.m ^ 3 * p.a ^ 2 * Real.exp (-2 * p.m * s) * (Real.cos (p.k * p.c * t) - 1) +
            p.m ^ 2 * p.a * Real.exp (-p.m * s) * (Real.cos (p.phase q t) - Real.cos (p.k * q)))
      | 2, 2 => 1 - p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) * Real.cos (p.k * p.c * t) -
          p.m * p.a * Real.exp (-p.m * s) * (Real.cos (p.phase q t) - Real.cos (p.k * q)) := by rfl

/-- Fundamental wave-vector propagator $\Xi(t) = J(q, s, t)^{-1} J(q, s, 0)$ with the
$\Delta(s)^{-1}$ factor restored on rows $0$ and $2$. -/
def xiPropagator (p : HaloclineWaveParams) (q s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i with
    | 1 => p.xiPropagatorUnscaled q s t 1 j
    | _ => (p.jacobianDet s)⁻¹ * p.xiPropagatorUnscaled q s t i j

lemma xiPropagator_apply (p : HaloclineWaveParams) (q s t : ℝ) (i j : Fin 3) :
    p.xiPropagator q s t i j = match i with
      | 1 => p.xiPropagatorUnscaled q s t 1 j
      | _ => (p.jacobianDet s)⁻¹ * p.xiPropagatorUnscaled q s t i j := by rfl

/-- Trigonometric identity $\sin(kq)\cos\Theta - \cos(kq)\sin\Theta = \sin(k\csf t)$ and
$\cos(kq)\cos\Theta + \sin(kq)\sin\Theta = \cos(k\csf t)$ for $\Theta = k(q - \csf t)$. -/
private lemma trig_phase_diffs (p : HaloclineWaveParams) (q t : ℝ) :
    Real.sin (p.k * q) * Real.cos (p.phase q t) - Real.cos (p.k * q) * Real.sin (p.phase q t) =
      Real.sin (p.k * p.c * t) ∧
    Real.cos (p.k * q) * Real.cos (p.phase q t) + Real.sin (p.k * q) * Real.sin (p.phase q t) =
      Real.cos (p.k * p.c * t) := by
  have hdiff : p.k * q - p.phase q t = p.k * p.c * t := by rw [phase_def]; ring
  refine ⟨?_, ?_⟩
  · rw [← Real.sin_sub, hdiff]
  · rw [← Real.cos_sub, hdiff]

/-- Exact factorization $\Xi(q, s, t) = J(q, s, t)^{-1} J(q, s, 0)$ whenever $\Delta(s) \neq 0$. -/
theorem xiPropagator_eq_invJacobian_mul_jacobian_zero (p : HaloclineWaveParams) (q s t : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) :
    p.xiPropagator q s t = p.invJacobianMatrix q s t * p.jacobianMatrix q s 0 := by
  obtain ⟨hk, _, hc⟩ := p.nonzero_kmc
  have hexp : Real.exp (-2 * p.m * s) = Real.exp (-p.m * s) ^ 2 := by
    rw [show -2 * p.m * s = (-p.m * s) + (-p.m * s) by ring, Real.exp_add, sq]
  have hph0 : p.phase q 0 = p.k * q := by rw [phase_def]; ring
  obtain ⟨hsin_d, hcos_d⟩ := trig_phase_diffs p q t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply,
      Fin.sum_univ_three, xiPropagator_apply, xiPropagatorUnscaled_apply,
      invJacobianMatrix_apply, jacobianMatrix_apply, hph0, hexp, ← hsin_d, ← hcos_d] <;>
    generalize Real.exp (-p.m * s) = E <;>
    field_simp [hk, hc, hΔ] <;>
    ring

/-- At $t = 0$, $\Xi(q, s, 0) = I_3$ whenever $\Delta(s) \neq 0$. -/
theorem xiPropagator_zero (p : HaloclineWaveParams) (q s : ℝ) (hΔ : p.jacobianDet s ≠ 0) :
    p.xiPropagator q s 0 = 1 := by
  rw [xiPropagator_eq_invJacobian_mul_jacobian_zero p q s 0 hΔ,
    p.invJacobianMatrix_mul_jacobianMatrix q s 0 hΔ]

/-- The corrected propagator fixes $\boldsymbol{\xi}_0$:
$\Xi(q, s, t) \boldsymbol{\xi}_0 = \boldsymbol{\xi}_0$ when $\Delta(s) \neq 0$. -/
theorem xiPropagator_mulVec_waveVectorInit (p : HaloclineWaveParams) (q s t : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) :
    p.xiPropagator q s t *ᵥ p.waveVectorInit = p.waveVectorInit := by
  rw [xiPropagator_eq_invJacobian_mul_jacobian_zero p q s t hΔ, ← Matrix.mulVec_mulVec,
    jacobianMatrix_mulVec_waveVectorInit]
  calc p.invJacobianMatrix q s t *ᵥ p.waveVectorInit
      = p.invJacobianMatrix q s t *ᵥ (p.jacobianMatrix q s t *ᵥ p.waveVectorInit) := by
          rw [jacobianMatrix_mulVec_waveVectorInit]
    _ = (p.invJacobianMatrix q s t * p.jacobianMatrix q s t) *ᵥ p.waveVectorInit := by
          rw [Matrix.mulVec_mulVec]
    _ = p.waveVectorInit := by
          rw [p.invJacobianMatrix_mul_jacobianMatrix q s t hΔ, Matrix.one_mulVec]

/-- Time derivative of the Jacobian matrix $J(q, s, t)$ equals
$\left(\frac{\partial(U, V, W)}{\partial(q, r, s)}\right)^T$, and $J^{-1} \frac{dJ}{dt} =
(\nabla \mathbf{U})^T$. -/
theorem invJacobianMatrix_mul_hasDerivAt_jacobianMatrix (p : HaloclineWaveParams)
    (q s t : ℝ) :
    (∀ i j, HasDerivAt (fun t' ↦ p.jacobianMatrix q s t' i j)
      ((p.velocityPartials q s t)ᵀ i j) t) ∧
    p.invJacobianMatrix q s t * (p.velocityPartials q s t)ᵀ =
      (p.basicFlowGrad q s t)ᵀ := by
  obtain ⟨hk, _, hc⟩ := p.nonzero_kmc
  have hθ := hasDerivAt_phase_t p q t
  refine ⟨fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, jacobianMatrix_apply,
        Matrix.transpose_apply, velocityPartials_apply]
    · have hfn : (fun t' ↦ 1 - p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t')) =
          fun t' ↦ 1 - (p.m * p.a * Real.exp (-p.m * s)) * Real.cos (p.phase q t') := by
        ext t'; ring
      rw [hfn]
      refine ((hasDerivAt_const t (1 : ℝ)).sub
        ((hθ.cos).const_mul (p.m * p.a * Real.exp (-p.m * s)))).congr_deriv ?_
      ring
    · have hfn : (fun t' ↦ -p.f * (p.m * p.a / (p.k * p.c)) * Real.exp (-p.m * s) *
            Real.sin (p.phase q t')) =
          fun t' ↦ (-p.f * (p.m * p.a / (p.k * p.c)) * Real.exp (-p.m * s)) *
            Real.sin (p.phase q t') := by
        ext t'; ring
      rw [hfn]
      refine ((hθ.sin).const_mul _).congr_deriv ?_
      field_simp [hk, hc]
    · have hfn : (fun t' ↦ p.k * p.a * Real.exp (-p.m * s) * Real.sin (p.phase q t')) =
          fun t' ↦ (p.k * p.a * Real.exp (-p.m * s)) * Real.sin (p.phase q t') := by
        ext t'; ring
      rw [hfn]
      refine ((hθ.sin).const_mul _).congr_deriv ?_
      ring
    · exact hasDerivAt_const t _
    · exact hasDerivAt_const t _
    · exact hasDerivAt_const t _
    · have hfn : (fun t' ↦ (p.m ^ 2 * p.a / p.k) * Real.exp (-p.m * s) *
            Real.sin (p.phase q t')) =
          fun t' ↦ ((p.m ^ 2 * p.a / p.k) * Real.exp (-p.m * s)) *
            Real.sin (p.phase q t') := by
        ext t'; ring
      rw [hfn]
      refine ((hθ.sin).const_mul _).congr_deriv ?_
      field_simp [hk]
    · have hfn : (fun t' ↦ -p.f * (p.m ^ 2 * p.a / (p.k ^ 2 * p.c)) * Real.exp (-p.m * s) *
            Real.cos (p.phase q t')) =
          fun t' ↦ (-p.f * (p.m ^ 2 * p.a / (p.k ^ 2 * p.c)) * Real.exp (-p.m * s)) *
            Real.cos (p.phase q t') := by
        ext t'; ring
      rw [hfn]
      refine ((hθ.cos).const_mul _).congr_deriv ?_
      field_simp [hk, hc]
    · have hfn : (fun t' ↦ 1 + p.m * p.a * Real.exp (-p.m * s) * Real.cos (p.phase q t')) =
          fun t' ↦ 1 + (p.m * p.a * Real.exp (-p.m * s)) * Real.cos (p.phase q t') := by
        ext t'; ring
      rw [hfn]
      refine ((hasDerivAt_const t (1 : ℝ)).add
        ((hθ.cos).const_mul (p.m * p.a * Real.exp (-p.m * s)))).congr_deriv ?_
      ring
  · rw [p.invJacobianMatrix_mul_velocityPartials_transpose, p.basicFlowGrad_eq_velocityGradient]

/-- For any initial vector $\boldsymbol{\xi}_0$, the trajectory
$\boldsymbol{\xi}(t) = \Xi(q, s, t) \boldsymbol{\xi}_0$ solves the WKB wave-vector ODE
$\frac{d\boldsymbol{\xi}}{dt} = -(\nabla\mathbf{U})^T \boldsymbol{\xi}$. -/
theorem hasDerivAt_xiPropagator_mulVec (p : HaloclineWaveParams) (q s t : ℝ)
    (hΔ : p.jacobianDet s ≠ 0) (ξ₀ : Fin 3 → ℝ) :
    ∀ i, HasDerivAt (fun t' ↦ (p.xiPropagator q s t' *ᵥ ξ₀) i)
      ((-(p.basicFlowGrad q s t)ᵀ *ᵥ (p.xiPropagator q s t *ᵥ ξ₀)) i) t := by
  have hdiff_mat : ∀ i j, DifferentiableAt ℝ (fun t' ↦ p.xiPropagator q s t' i j) t := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [xiPropagator_apply, xiPropagatorUnscaled_apply, phase_def] <;>
      fun_prop
  have hdiff_vec : ∀ j, DifferentiableAt ℝ (fun t' ↦ (p.xiPropagator q s t' *ᵥ ξ₀) j) t := by
    intro j
    have hfn : (fun t' ↦ (p.xiPropagator q s t' *ᵥ ξ₀) j) =
        fun t' ↦ ∑ k : Fin 3, p.xiPropagator q s t' j k * ξ₀ k := by
      ext t'; simp [Matrix.mulVec, dotProduct]
    rw [hfn]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hdiff_mat j k).mul_const (ξ₀ k)
  obtain ⟨hdJ, hinvJ_dJ⟩ := p.invJacobianMatrix_mul_hasDerivAt_jacobianMatrix q s t
  let dv : Fin 3 → ℝ := fun j ↦ deriv (fun t' ↦ (p.xiPropagator q s t' *ᵥ ξ₀) j) t
  have hprod_const : ∀ t' i,
      (p.jacobianMatrix q s t' *ᵥ (p.xiPropagator q s t' *ᵥ ξ₀)) i =
        (p.jacobianMatrix q s 0 *ᵥ ξ₀) i := by
    intro t' i
    rw [Matrix.mulVec_mulVec, p.xiPropagator_eq_invJacobian_mul_jacobian_zero q s t' hΔ,
      ← Matrix.mul_assoc, p.jacobianMatrix_mul_invJacobianMatrix q s t' hΔ, Matrix.one_mul]
  have hderiv_zero : ∀ i,
      ((p.velocityPartials q s t)ᵀ *ᵥ (p.xiPropagator q s t *ᵥ ξ₀) +
        p.jacobianMatrix q s t *ᵥ dv) i = 0 := by
    intro i
    have hsum : HasDerivAt
        (fun t' ↦ ∑ j : Fin 3, p.jacobianMatrix q s t' i j *
          (p.xiPropagator q s t' *ᵥ ξ₀) j)
        (∑ j : Fin 3, ((p.velocityPartials q s t)ᵀ i j * (p.xiPropagator q s t *ᵥ ξ₀) j +
          p.jacobianMatrix q s t i j * dv j)) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hdJ i j).mul (hdiff_vec j).hasDerivAt
    have hfn : (fun t' ↦ ∑ j : Fin 3, p.jacobianMatrix q s t' i j *
          (p.xiPropagator q s t' *ᵥ ξ₀) j) =
        fun _ ↦ (p.jacobianMatrix q s 0 *ᵥ ξ₀) i := by
      ext t'; simpa [Matrix.mulVec, dotProduct] using hprod_const t' i
    rw [hfn] at hsum
    have h0 := hsum.unique (hasDerivAt_const t _)
    have hlhs : ∑ j : Fin 3,
        ((p.velocityPartials q s t)ᵀ i j * (p.xiPropagator q s t *ᵥ ξ₀) j +
          p.jacobianMatrix q s t i j * dv j) =
        ((p.velocityPartials q s t)ᵀ *ᵥ (p.xiPropagator q s t *ᵥ ξ₀) +
          p.jacobianMatrix q s t *ᵥ dv) i := by
      rw [Finset.sum_add_distrib]
      rfl
    rw [hlhs] at h0
    exact h0
  have hvec_eq : p.jacobianMatrix q s t *ᵥ dv =
      -((p.velocityPartials q s t)ᵀ *ᵥ (p.xiPropagator q s t *ᵥ ξ₀)) := by
    ext i
    have hi := hderiv_zero i
    simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢
    linarith
  have hdv_eq : dv = -(p.basicFlowGrad q s t)ᵀ *ᵥ (p.xiPropagator q s t *ᵥ ξ₀) := by
    calc dv
        = (p.invJacobianMatrix q s t * p.jacobianMatrix q s t) *ᵥ dv := by
            rw [p.invJacobianMatrix_mul_jacobianMatrix q s t hΔ, Matrix.one_mulVec]
      _ = p.invJacobianMatrix q s t *ᵥ (p.jacobianMatrix q s t *ᵥ dv) := by
            rw [Matrix.mulVec_mulVec]
      _ = p.invJacobianMatrix q s t *ᵥ
            (-((p.velocityPartials q s t)ᵀ *ᵥ (p.xiPropagator q s t *ᵥ ξ₀))) := by
            rw [hvec_eq]
      _ = -((p.invJacobianMatrix q s t * (p.velocityPartials q s t)ᵀ) *ᵥ
            (p.xiPropagator q s t *ᵥ ξ₀)) := by
            rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      _ = -(p.basicFlowGrad q s t)ᵀ *ᵥ (p.xiPropagator q s t *ᵥ ξ₀) := by
            rw [hinvJ_dJ, Matrix.neg_mulVec]
  intro i
  rw [← hdv_eq]
  exact (hdiff_vec i).hasDerivAt

/-- Acting on $\boldsymbol{\xi}_0$, the unscaled printed matrix rescales the vertical component by
$\Delta(s)$, failing to preserve $\boldsymbol{\xi}_0$ when $m a e^{-ms} \neq 0$. -/
theorem xiPropagatorUnscaled_mulVec_waveVectorInit (p : HaloclineWaveParams) (q s t : ℝ) :
    p.xiPropagatorUnscaled q s t *ᵥ p.waveVectorInit =
      ![0, p.k / p.m, p.jacobianDet s * (p.f / (p.k * p.c))] := by
  obtain ⟨hk, hm, hc⟩ := p.nonzero_kmc
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, xiPropagatorUnscaled_apply]
    field_simp [hk, hm, hc]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, xiPropagatorUnscaled_apply]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, xiPropagatorUnscaled_apply,
      jacobianDet_def]
    field_simp [hk, hm, hc]; ring

/-- Since $m, a, e^{-ms} > 0$, $\Delta(s) < 1$ and $\frac{f}{k\csf} \neq 0$, so the unscaled
matrix strictly fails to preserve $\boldsymbol{\xi}_0$. -/
theorem xiPropagatorUnscaled_mulVec_waveVectorInit_ne (p : HaloclineWaveParams) (q s t : ℝ) :
    p.xiPropagatorUnscaled q s t *ᵥ p.waveVectorInit ≠ p.waveVectorInit := by
  intro heq
  have h2 := congrFun heq 2
  rw [xiPropagatorUnscaled_mulVec_waveVectorInit] at h2
  simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, waveVectorInit_two] at h2
  have hΔ_lt : p.jacobianDet s < 1 := by
    rw [jacobianDet_def]
    have hpos : 0 < p.m ^ 2 * p.a ^ 2 * Real.exp (-2 * p.m * s) :=
      mul_pos (mul_pos (sq_pos_of_pos p.hm) (sq_pos_of_pos p.ha)) (Real.exp_pos _)
    linarith
  have hfrac : p.f / (p.k * p.c) ≠ 0 :=
    div_ne_zero (ne_of_gt p.hf) (mul_ne_zero (ne_of_gt p.hk) p.hc)
  have h1 : p.jacobianDet s = 1 :=
    mul_right_cancel₀ hfrac (h2.trans (one_mul _).symm)
  linarith

/-! ### 3. Non-autonomous amplitude ODE matrix $M(t)$ and invariant (Section 3.2) -/

/-- Amplitude evolution matrix $M(q, s, t)$ for $\boldsymbol{\xi}(t) \equiv \boldsymbol{\xi}_0$. -/
def amplitudeMatrix (p : HaloclineWaveParams) (q s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (p.m * p.a * p.c * p.k * Real.exp (-p.m * s) / p.jacobianDet s) *
        Real.sin (p.phase q t)
    | 0, 1 => p.f
    | 0, 2 => -(p.m ^ 2 * p.a * p.c / p.jacobianDet s) * Real.exp (-p.m * s) *
        (p.m * p.a * Real.exp (-p.m * s) - Real.cos (p.phase q t))
    | 1, 0 => -(p.f * p.m * p.a / p.jacobianDet s) * Real.exp (-p.m * s) *
        (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s)) - p.f ^ 3 / (p.k ^ 2 * p.c ^ 2)
    | 1, 2 => (p.f * p.m ^ 2 * p.a / (p.k * p.jacobianDet s)) * Real.exp (-p.m * s) *
        Real.sin (p.phase q t)
    | 2, 0 => (p.k ^ 2 * p.c * p.a / p.jacobianDet s) * Real.exp (-p.m * s) *
        (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s)) + p.f ^ 2 / (p.c * p.m)
    | 2, 2 => -(p.k * p.m * p.c * p.a / p.jacobianDet s) * Real.exp (-p.m * s) *
        Real.sin (p.phase q t)
    | _, _ => 0

lemma amplitudeMatrix_apply (p : HaloclineWaveParams) (q s t : ℝ) (i j : Fin 3) :
    p.amplitudeMatrix q s t i j = match i, j with
      | 0, 0 => (p.m * p.a * p.c * p.k * Real.exp (-p.m * s) / p.jacobianDet s) *
          Real.sin (p.phase q t)
      | 0, 1 => p.f
      | 0, 2 => -(p.m ^ 2 * p.a * p.c / p.jacobianDet s) * Real.exp (-p.m * s) *
          (p.m * p.a * Real.exp (-p.m * s) - Real.cos (p.phase q t))
      | 1, 0 => -(p.f * p.m * p.a / p.jacobianDet s) * Real.exp (-p.m * s) *
          (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s)) - p.f ^ 3 / (p.k ^ 2 * p.c ^ 2)
      | 1, 2 => (p.f * p.m ^ 2 * p.a / (p.k * p.jacobianDet s)) * Real.exp (-p.m * s) *
          Real.sin (p.phase q t)
      | 2, 0 => (p.k ^ 2 * p.c * p.a / p.jacobianDet s) * Real.exp (-p.m * s) *
          (Real.cos (p.phase q t) + p.m * p.a * Real.exp (-p.m * s)) + p.f ^ 2 / (p.c * p.m)
      | 2, 2 => -(p.k * p.m * p.c * p.a / p.jacobianDet s) * Real.exp (-p.m * s) *
          Real.sin (p.phase q t)
      | _, _ => 0 := by rfl

/-- Evaluating the leading-order WKB transport right-hand side at $\boldsymbol{\xi}_0$ and
$\nabla\mathbf{U}$ produces $M(q, s, t) \mathbf{A}$. -/
theorem wkbTransportRHS_eq_amplitudeMatrix_mulVec (p : HaloclineWaveParams)
    (q s t : ℝ) (A : Fin 3 → ℝ) :
    wkbTransportRHS (p.basicFlowGrad q s t) p.f p.waveVectorInit A =
      p.amplitudeMatrix q s t *ᵥ A := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hc : p.c ≠ 0 := p.hc
  have hsub : p.k ^ 2 * p.c ^ 2 - p.f ^ 2 ≠ 0 := ne_of_gt p.sub_f_sq_pos
  have hunit := p.waveVectorInit_dotProduct_self
  rw [wkbTransportRHS_def, hunit, div_one]
  ext i
  fin_cases i
  · refine mul_left_cancel₀ hk ?_
    dsimp only
    simp only [Fin.zero_eta, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      basicFlowGrad_apply, coriolisMatrix_apply, waveVectorInit_zero, waveVectorInit_one,
      waveVectorInit_two, amplitudeMatrix_apply, smul_eq_mul]
    generalize Real.exp (-p.m * s) = E
    field_simp [hk, hm, hc]
    ring_nf
  · refine mul_left_cancel₀ hk ?_
    dsimp only
    simp only [Fin.mk_one, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      basicFlowGrad_apply, coriolisMatrix_apply, waveVectorInit_zero, waveVectorInit_one,
      waveVectorInit_two, amplitudeMatrix_apply, smul_eq_mul]
    generalize Real.exp (-p.m * s) = E
    field_simp [hk, hm, hc]
    ring_nf
    have hm3 : p.m ^ 3 = p.m * p.m ^ 2 := by ring
    simp only [hm3, p.hm_sq]
    field_simp [hk, hm, hc, hsub]
    ring
  · refine mul_left_cancel₀ hk ?_
    dsimp only
    simp only [Fin.reduceFinMk, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      basicFlowGrad_apply, coriolisMatrix_apply, waveVectorInit_zero, waveVectorInit_one,
      waveVectorInit_two, amplitudeMatrix_apply, smul_eq_mul]
    generalize Real.exp (-p.m * s) = E
    field_simp [hk, hm, hc]
    ring_nf
    simp only [p.hm_sq]
    field_simp [hk, hm, hc, hsub]
    ring

/-- Row $1$ of $M(q, s, t) \mathbf{A}$ equals $-\frac{fm}{k^2\csf}$ times row $2$. -/
theorem amplitudeMatrix_mulVec_row_one_eq (p : HaloclineWaveParams)
    (q s t : ℝ) (A : Fin 3 → ℝ) :
    (p.amplitudeMatrix q s t *ᵥ A) 1 =
      -(p.f * p.m / (p.k ^ 2 * p.c)) * (p.amplitudeMatrix q s t *ᵥ A) 2 := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hc : p.c ≠ 0 := p.hc
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, amplitudeMatrix_apply]
  field_simp [hk, hm, hc]
  ring

/-- Any solution $\mathbf{A}(t)$ of $\dot{\mathbf{A}}(t) = M(q, s, t) \mathbf{A}(t)$ satisfying
$A_2(0) = -\frac{fm}{k^2\csf} A_3(0)$ preserves $A_2(t) = -\frac{fm}{k^2\csf} A_3(t)$ for all
$t \in \mathbb{R}$. -/
theorem amp_one_eq_neg_ratio_amp_two_of_ode (p : HaloclineWaveParams) (q s : ℝ)
    {A : ℝ → Fin 3 → ℝ}
    (hA : ∀ t i, HasDerivAt (fun t' ↦ A t' i) ((p.amplitudeMatrix q s t *ᵥ A t) i) t)
    (h0 : A 0 1 = -(p.f * p.m / (p.k ^ 2 * p.c)) * A 0 2) (t : ℝ) :
    A t 1 = -(p.f * p.m / (p.k ^ 2 * p.c)) * A t 2 := by
  let r : ℝ := -(p.f * p.m / (p.k ^ 2 * p.c))
  have hderiv : ∀ τ, HasDerivAt (fun t' ↦ A t' 1 - r * A t' 2) 0 τ := fun τ ↦ by
    refine ((hA τ 1).sub ((hA τ 2).const_mul r)).congr_deriv ?_
    rw [amplitudeMatrix_mulVec_row_one_eq]
    dsimp only [r]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hderiv τ).differentiableAt)
    (fun τ ↦ (hderiv τ).deriv) t 0
  have hinit : A 0 1 - r * A 0 2 = 0 := sub_eq_zero.mpr h0
  exact sub_eq_zero.mp (hconst.trans hinit)

/-- Any vector $\mathbf{A} \in \mathbb{R}^3$ satisfying $A_2 = -\frac{fm}{k^2\csf} A_3$ is
orthogonal to $\boldsymbol{\xi}_0$. -/
theorem orth_waveVectorInit_of_amp_one_eq (p : HaloclineWaveParams) (A : Fin 3 → ℝ)
    (hrel : A 1 = -(p.f * p.m / (p.k ^ 2 * p.c)) * A 2) :
    A ⬝ᵥ p.waveVectorInit = 0 := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hc : p.c ≠ 0 := p.hc
  simp only [dotProduct, Fin.sum_univ_three, waveVectorInit_zero, waveVectorInit_one,
    waveVectorInit_two, hrel]
  field_simp [hk, hm, hc]
  ring

/-- Choosing $A_2(0) = 0$ together with $\mathbf{A}_0 \cdot \boldsymbol{\xi}_0 = 0$ forces
$A_3(0) = 0$, so $\mathbf{A}_0 = (a_1, 0, 0)$. -/
theorem orth_waveVectorInit_and_amp_one_zero_iff (p : HaloclineWaveParams) (A : Fin 3 → ℝ) :
    A ⬝ᵥ p.waveVectorInit = 0 ∧ A 1 = 0 ↔ A 1 = 0 ∧ A 2 = 0 := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hf : p.f ≠ 0 := ne_of_gt p.hf
  have hc : p.c ≠ 0 := p.hc
  simp only [dotProduct, Fin.sum_univ_three, waveVectorInit_zero, waveVectorInit_one,
    waveVectorInit_two, mul_zero, zero_add]
  constructor
  · rintro ⟨hdot, h1⟩
    rw [h1, zero_mul, zero_add] at hdot
    have hfrac : p.f / (p.k * p.c) ≠ 0 := div_ne_zero hf (mul_ne_zero hk hc)
    exact ⟨h1, (mul_eq_zero.mp hdot).resolve_right hfrac⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-! ### 4. Rodrigues rotation and autonomous $2 \times 2$ planar reduction (Section 3.2) -/

/-- Rodrigues rotation angle $\beta(t) = -k\csf t / 2$. -/
def rodriguesAngle (p : HaloclineWaveParams) (t : ℝ) : ℝ := -p.k * p.c * t / 2

lemma rodriguesAngle_def (p : HaloclineWaveParams) (t : ℝ) :
    p.rodriguesAngle t = -p.k * p.c * t / 2 := by rfl

/-- Rodrigues rotation matrix $\mathcal{R}(t)$ by angle $\beta(t) = -k\csf t / 2$ about the unit
wave vector $\boldsymbol{\xi}_0 = (0, k/m, f/(k\csf))$. -/
def rodriguesMatrix (p : HaloclineWaveParams) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos (p.rodriguesAngle t)
    | 0, 1 => -(p.f / (p.k * p.c)) * Real.sin (p.rodriguesAngle t)
    | 0, 2 => (p.k / p.m) * Real.sin (p.rodriguesAngle t)
    | 1, 0 => (p.f / (p.k * p.c)) * Real.sin (p.rodriguesAngle t)
    | 1, 1 => 1 - (p.f ^ 2 / (p.k ^ 2 * p.c ^ 2)) * (1 - Real.cos (p.rodriguesAngle t))
    | 1, 2 => (p.f / (p.c * p.m)) * (1 - Real.cos (p.rodriguesAngle t))
    | 2, 0 => -(p.k / p.m) * Real.sin (p.rodriguesAngle t)
    | 2, 1 => (p.f / (p.c * p.m)) * (1 - Real.cos (p.rodriguesAngle t))
    | 2, 2 => 1 - (p.k ^ 2 / p.m ^ 2) * (1 - Real.cos (p.rodriguesAngle t))

lemma rodriguesMatrix_apply (p : HaloclineWaveParams) (t : ℝ) (i j : Fin 3) :
    p.rodriguesMatrix t i j = match i, j with
      | 0, 0 => Real.cos (p.rodriguesAngle t)
      | 0, 1 => -(p.f / (p.k * p.c)) * Real.sin (p.rodriguesAngle t)
      | 0, 2 => (p.k / p.m) * Real.sin (p.rodriguesAngle t)
      | 1, 0 => (p.f / (p.k * p.c)) * Real.sin (p.rodriguesAngle t)
      | 1, 1 => 1 - (p.f ^ 2 / (p.k ^ 2 * p.c ^ 2)) * (1 - Real.cos (p.rodriguesAngle t))
      | 1, 2 => (p.f / (p.c * p.m)) * (1 - Real.cos (p.rodriguesAngle t))
      | 2, 0 => -(p.k / p.m) * Real.sin (p.rodriguesAngle t)
      | 2, 1 => (p.f / (p.c * p.m)) * (1 - Real.cos (p.rodriguesAngle t))
      | 2, 2 => 1 - (p.k ^ 2 / p.m ^ 2) * (1 - Real.cos (p.rodriguesAngle t)) := by rfl

/-- Identification of $\mathcal{R}(t)$ with the Lie-group exponential
$\exp(\beta(t)\widehat{\boldsymbol{\xi}_0})$ via Rodrigues' formula. -/
theorem rodriguesMatrix_eq_exp_crossProductMatrix (p : HaloclineWaveParams) (t : ℝ) :
    p.rodriguesMatrix t =
      NormedSpace.exp (p.rodriguesAngle t • TauCeti.crossProductMatrix ℝ p.waveVectorInit) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hc : p.c ≠ 0 := p.hc
  have hrel := p.m_sq_mul_sub_f_sq
  rw [Matrix.exp_smul_crossProductMatrix_of_unit p.waveVectorInit_dotProduct_self
    (p.rodriguesAngle t), Matrix.crossProductMatrix_sq, p.waveVectorInit_dotProduct_self, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    dsimp only <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rodriguesMatrix_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      TauCeti.crossProductMatrix_apply, Matrix.vecMulVec_apply, waveVectorInit_zero,
      waveVectorInit_one, waveVectorInit_two, Matrix.of_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
      OfNat.ofNat_ne_zero, zero_ne_one, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte] <;>
    field_simp [hk, hm, hc]
  · ring
  · ring
  · ring
  · ring
  · linear_combination (1 - Real.cos (p.rodriguesAngle t)) * hrel
  · ring
  · ring
  · ring
  · linear_combination (1 - Real.cos (p.rodriguesAngle t)) * hrel

/-- Every $\mathcal{R}(t)$ lies in $\mathrm{SO}(3)$. -/
theorem rodriguesMatrix_mem_specialOrthogonalGroup (p : HaloclineWaveParams) (t : ℝ) :
    p.rodriguesMatrix t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let θ : ℝ := -p.rodriguesAngle t
  let n := p.waveVectorInit
  let q : Quaternion ℝ := ⟨Real.cos (θ / 2), Real.sin (θ / 2) * n 0,
    Real.sin (θ / 2) * n 1, Real.sin (θ / 2) * n 2⟩
  have hq_norm : q.normSq = 1 := by
    rw [Quaternion.normSq_eq_re_sq_add_dotProduct_imVec]
    have him : Quaternion.imVec q = Real.sin (θ / 2) • n := by ext i; fin_cases i <;> simp [q]
    rw [him, dotProduct_smul, smul_dotProduct, p.waveVectorInit_dotProduct_self,
      smul_eq_mul, smul_eq_mul]
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hR_eq : p.rodriguesMatrix t = Quaternion.toSO3 q := by
    rw [Quaternion.toSO3_cos_sin_half p.waveVectorInit_dotProduct_self θ,
      show -(θ • TauCeti.crossProductMatrix ℝ n) =
        p.rodriguesAngle t • TauCeti.crossProductMatrix ℝ p.waveVectorInit by
          simp [θ, n, neg_smul],
      ← p.rodriguesMatrix_eq_exp_crossProductMatrix t]
  rw [hR_eq]
  exact Quaternion.toSO3_mem_specialOrthogonalGroup hq_norm

/-- Orthogonality $\mathcal{R}(t)^T \mathcal{R}(t) = I_3$ and
$\mathcal{R}(t) \mathcal{R}(t)^T = I_3$. -/
theorem rodriguesMatrix_orth (p : HaloclineWaveParams) (t : ℝ) :
    (p.rodriguesMatrix t)ᵀ * p.rodriguesMatrix t = 1 ∧
    p.rodriguesMatrix t * (p.rodriguesMatrix t)ᵀ = 1 :=
  ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mp (p.rodriguesMatrix_mem_specialOrthogonalGroup t).1,
   (Matrix.mem_orthogonalGroup_iff _ _).mp (p.rodriguesMatrix_mem_specialOrthogonalGroup t).1⟩

/-- $\mathcal{R}(t)$ and $\mathcal{R}(t)^T$ preserve the wave vector $\boldsymbol{\xi}_0$. -/
theorem rodriguesMatrix_mulVec_waveVectorInit (p : HaloclineWaveParams) (t : ℝ) :
    p.rodriguesMatrix t *ᵥ p.waveVectorInit = p.waveVectorInit ∧
    (p.rodriguesMatrix t)ᵀ *ᵥ p.waveVectorInit = p.waveVectorInit := by
  have h1 : p.rodriguesMatrix t *ᵥ p.waveVectorInit = p.waveVectorInit := by
    rw [rodriguesMatrix_eq_exp_crossProductMatrix,
      Matrix.exp_smul_crossProductMatrix_mulVec_of_unit p.waveVectorInit_dotProduct_self,
      cross_self, p.waveVectorInit_dotProduct_self]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
  refine ⟨h1, ?_⟩
  calc (p.rodriguesMatrix t)ᵀ *ᵥ p.waveVectorInit
      = (p.rodriguesMatrix t)ᵀ *ᵥ (p.rodriguesMatrix t *ᵥ p.waveVectorInit) := by rw [h1]
    _ = ((p.rodriguesMatrix t)ᵀ * p.rodriguesMatrix t) *ᵥ p.waveVectorInit :=
          Matrix.mulVec_mulVec _ _ _
    _ = p.waveVectorInit := by rw [(p.rodriguesMatrix_orth t).1, Matrix.one_mulVec]

/-- Constant skew-symmetric angular-velocity matrix $\frac{d\mathcal{R}^T}{dt} \mathcal{R}(t)$. -/
def rodriguesCoriolisShift (p : HaloclineWaveParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => -p.f / 2
    | 0, 2 => p.k ^ 2 * p.c / (2 * p.m)
    | 1, 0 => p.f / 2
    | 2, 0 => -p.k ^ 2 * p.c / (2 * p.m)
    | _, _ => 0

lemma rodriguesCoriolisShift_apply (p : HaloclineWaveParams) (i j : Fin 3) :
    p.rodriguesCoriolisShift i j = match i, j with
      | 0, 1 => -p.f / 2
      | 0, 2 => p.k ^ 2 * p.c / (2 * p.m)
      | 1, 0 => p.f / 2
      | 2, 0 => -p.k ^ 2 * p.c / (2 * p.m)
      | _, _ => 0 := by rfl

private lemma hasDerivAt_rodriguesMatrix_transpose (p : HaloclineWaveParams) (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun t' ↦ (p.rodriguesMatrix t')ᵀ i j)
      ((p.rodriguesCoriolisShift * (p.rodriguesMatrix t)ᵀ) i j) t := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hc : p.c ≠ 0 := p.hc
  have hsub : p.k ^ 2 * p.c ^ 2 - p.f ^ 2 ≠ 0 := ne_of_gt p.sub_f_sq_pos
  have hβ : HasDerivAt (fun t' ↦ p.rodriguesAngle t') (-p.k * p.c / 2) t := by
    have hfn : (fun t' ↦ p.rodriguesAngle t') = fun t' ↦ -p.k * p.c / 2 * t' := by
      ext t'; rw [rodriguesAngle_def]; ring
    rw [hfn]; simpa using (hasDerivAt_id t).const_mul (-p.k * p.c / 2)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.transpose_apply,
      rodriguesMatrix_apply]
  · refine (hβ.cos).congr_deriv ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      rodriguesCoriolisShift_apply, rodriguesMatrix_apply]
    field_simp [hk, hm, hc]; ring_nf; simp only [p.hm_sq]; field_simp [hk, hm, hc, hsub]; ring
  · refine ((hβ.sin).const_mul (p.f / (p.k * p.c))).congr_deriv ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      rodriguesCoriolisShift_apply, rodriguesMatrix_apply]
    field_simp [hk, hm, hc]; ring_nf; simp only [p.hm_sq]; field_simp [hk, hm, hc, hsub]; ring
  · refine ((hβ.sin).const_mul (-(p.k / p.m))).congr_deriv ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      rodriguesCoriolisShift_apply, rodriguesMatrix_apply]
    field_simp [hk, hm, hc]; ring_nf; simp only [p.hm_sq]; field_simp [hk, hm, hc, hsub]; ring
  · refine ((hβ.sin).const_mul (-(p.f / (p.k * p.c)))).congr_deriv ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      rodriguesCoriolisShift_apply, rodriguesMatrix_apply]; field_simp [hk, hc]
  · refine (((hβ.cos.const_sub 1).const_mul
      (p.f ^ 2 / (p.k ^ 2 * p.c ^ 2))).const_sub 1).congr_deriv ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      rodriguesCoriolisShift_apply, rodriguesMatrix_apply]; field_simp [hk, hc]
  · refine ((hβ.cos.const_sub 1).const_mul (p.f / (p.c * p.m))).congr_deriv ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      rodriguesCoriolisShift_apply, rodriguesMatrix_apply]; field_simp [hk, hm, hc]
  · refine ((hβ.sin).const_mul (p.k / p.m)).congr_deriv ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      rodriguesCoriolisShift_apply, rodriguesMatrix_apply]; field_simp [hk, hm, hc]
  · refine ((hβ.cos.const_sub 1).const_mul (p.f / (p.c * p.m))).congr_deriv ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      rodriguesCoriolisShift_apply, rodriguesMatrix_apply]; field_simp [hk, hm, hc]
  · refine (((hβ.cos.const_sub 1).const_mul (p.k ^ 2 / p.m ^ 2)).const_sub 1).congr_deriv ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      rodriguesCoriolisShift_apply, rodriguesMatrix_apply]; field_simp [hk, hm, hc]

/-- Matrix product $\frac{d\mathcal{R}^T}{dt} \mathcal{R}(t)$ is constant. -/
theorem derivRodriguesTranspose_mul_rodriguesMatrix (p : HaloclineWaveParams) (t : ℝ) :
    Matrix.of (fun i j ↦ deriv (fun t' ↦ (p.rodriguesMatrix t')ᵀ i j) t) *
      p.rodriguesMatrix t = p.rodriguesCoriolisShift := by
  have hd : Matrix.of (fun i j ↦ deriv (fun t' ↦ (p.rodriguesMatrix t')ᵀ i j) t) =
      p.rodriguesCoriolisShift * (p.rodriguesMatrix t)ᵀ := by
    ext i j; exact (hasDerivAt_rodriguesMatrix_transpose p t i j).deriv
  rw [hd, Matrix.mul_assoc, (p.rodriguesMatrix_orth t).1, Matrix.mul_one]

/-- Rotated $3 \times 3$ system matrix $\mathcal{E}(t) = \frac{d\mathcal{R}^T}{dt}\mathcal{R}(t) +
\mathcal{R}(t)^T M(q, s, t) \mathcal{R}(t)$. -/
def rotatedSystemMatrix (p : HaloclineWaveParams) (q s t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  p.rodriguesCoriolisShift + (p.rodriguesMatrix t)ᵀ * p.amplitudeMatrix q s t * p.rodriguesMatrix t

lemma rotatedSystemMatrix_def (p : HaloclineWaveParams) (q s t : ℝ) :
    p.rotatedSystemMatrix q s t =
      p.rodriguesCoriolisShift +
        (p.rodriguesMatrix t)ᵀ * p.amplitudeMatrix q s t * p.rodriguesMatrix t := by rfl

/-- Time-independent $2 \times 2$ reduced planar matrix $\Pi(q, s)$. -/
def planarMatrix (p : HaloclineWaveParams) (q s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (p.k * p.m * p.c * p.a / p.jacobianDet s) * Real.exp (-p.m * s) * Real.sin (p.k * q)
    | 0, 1 => (p.m ^ 2 * p.c * p.a / p.jacobianDet s) * Real.exp (-p.m * s) * Real.cos (p.k * q) +
        (p.k ^ 2 * p.c ^ 2 * p.m - 2 * p.f ^ 2 * p.m) / (2 * p.k ^ 2 * p.c) -
        (p.m ^ 3 * p.c * p.a ^ 2 / p.jacobianDet s) * Real.exp (-2 * p.m * s)
    | 1, 0 => (p.k ^ 2 * p.c * p.a / p.jacobianDet s) * Real.exp (-p.m * s) * Real.cos (p.k * q) +
        (2 * p.f ^ 2 - p.k ^ 2 * p.c ^ 2) / (2 * p.c * p.m) +
        (p.k ^ 2 * p.c * p.m * p.a ^ 2 / p.jacobianDet s) * Real.exp (-2 * p.m * s)
    | 1, 1 => -(p.k * p.m * p.c * p.a / p.jacobianDet s) * Real.exp (-p.m * s) * Real.sin (p.k * q)

lemma planarMatrix_apply (p : HaloclineWaveParams) (q s : ℝ) (i j : Fin 2) :
    p.planarMatrix q s i j = match i, j with
      | 0, 0 => (p.k * p.m * p.c * p.a / p.jacobianDet s) * Real.exp (-p.m * s) * Real.sin (p.k * q)
      | 0, 1 => (p.m ^ 2 * p.c * p.a / p.jacobianDet s) * Real.exp (-p.m * s) * Real.cos (p.k * q) +
          (p.k ^ 2 * p.c ^ 2 * p.m - 2 * p.f ^ 2 * p.m) / (2 * p.k ^ 2 * p.c) -
          (p.m ^ 3 * p.c * p.a ^ 2 / p.jacobianDet s) * Real.exp (-2 * p.m * s)
      | 1, 0 => (p.k ^ 2 * p.c * p.a / p.jacobianDet s) * Real.exp (-p.m * s) * Real.cos (p.k * q) +
          (2 * p.f ^ 2 - p.k ^ 2 * p.c ^ 2) / (2 * p.c * p.m) +
          (p.k ^ 2 * p.c * p.m * p.a ^ 2 / p.jacobianDet s) * Real.exp (-2 * p.m * s)
      | 1, 1 => -(p.k * p.m * p.c * p.a / p.jacobianDet s) *
          Real.exp (-p.m * s) * Real.sin (p.k * q) := by rfl

private lemma phase_trig_rodrigues (p : HaloclineWaveParams) (q t : ℝ) :
    Real.sin (p.phase q t) = Real.sin (p.k * q) *
      (1 - 2 * Real.sin (p.rodriguesAngle t) ^ 2) +
      Real.cos (p.k * q) * (2 * Real.sin (p.rodriguesAngle t) * Real.cos (p.rodriguesAngle t)) ∧
    Real.cos (p.phase q t) = Real.cos (p.k * q) *
      (1 - 2 * Real.sin (p.rodriguesAngle t) ^ 2) -
      Real.sin (p.k * q) * (2 * Real.sin (p.rodriguesAngle t) * Real.cos (p.rodriguesAngle t)) ∧
    Real.cos (p.rodriguesAngle t) ^ 2 = 1 - Real.sin (p.rodriguesAngle t) ^ 2 := by
  have htrig : Real.cos (p.rodriguesAngle t) ^ 2 = 1 - Real.sin (p.rodriguesAngle t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (p.rodriguesAngle t)]
  have hθ : p.phase q t = p.k * q + 2 * p.rodriguesAngle t := by
    rw [phase_def, rodriguesAngle_def]; ring
  refine ⟨?_, ?_, htrig⟩
  · rw [hθ, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul', htrig]; ring
  · rw [hθ, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul', htrig]; ring

private lemma rotatedSystemMatrix_planar_00 (p : HaloclineWaveParams) (q s t : ℝ) :
    p.rotatedSystemMatrix q s t 0 0 = p.planarMatrix q s 0 0 := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hc : p.c ≠ 0 := p.hc
  by_cases hΔ : p.jacobianDet s = 0
  · simp [rotatedSystemMatrix, planarMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three, rodriguesCoriolisShift_apply,
      rodriguesMatrix_apply, amplitudeMatrix_apply, hΔ]
    field_simp [hk, hm, hc]
    linear_combination p.f ^ 2 * Real.sin (p.rodriguesAngle t) *
      Real.cos (p.rodriguesAngle t) * p.m_sq_mul_sub_f_sq
  · have hsub : p.k ^ 2 * p.c ^ 2 - p.f ^ 2 ≠ 0 := ne_of_gt p.sub_f_sq_pos
    have hsub' : p.c ^ 2 * p.k ^ 2 - p.f ^ 2 ≠ 0 := by
      rw [mul_comm (p.c ^ 2)]; exact hsub
    have hsub2 : -(p.c ^ 2 * p.k ^ 2 * p.f ^ 2 * 2) + p.c ^ 4 * p.k ^ 4 + p.f ^ 4 ≠ 0 := by
      have : -(p.c ^ 2 * p.k ^ 2 * p.f ^ 2 * 2) + p.c ^ 4 * p.k ^ 4 + p.f ^ 4 =
          (p.k ^ 2 * p.c ^ 2 - p.f ^ 2) ^ 2 := by ring
      rw [this]; exact pow_ne_zero 2 hsub
    obtain ⟨hsinθ, hcosθ, htrig⟩ := phase_trig_rodrigues p q t
    simp only [rotatedSystemMatrix, planarMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_three, rodriguesCoriolisShift_apply,
      rodriguesMatrix_apply, amplitudeMatrix_apply, hsinθ, hcosθ]
    generalize Real.exp (-p.m * s) = E
    generalize Real.sin (p.rodriguesAngle t) = sb at htrig ⊢
    generalize Real.cos (p.rodriguesAngle t) = cb at htrig ⊢
    field_simp [hk, hm, hc, hΔ]
    ring_nf
    have hm3 : p.m ^ 3 = p.m * p.m ^ 2 := by ring
    have hm4 : p.m ^ 4 = (p.m ^ 2) ^ 2 := by ring
    simp only [hm3, hm4, p.hm_sq]
    field_simp [hk, hm, hc, hsub, hsub', hsub2, hΔ]
    ring_nf
    rw [show cb ^ 3 = cb * cb ^ 2 by ring]
    simp only [htrig]
    ring

private lemma rotatedSystemMatrix_planar_01 (p : HaloclineWaveParams) (q s t : ℝ) :
    -(p.f * p.m / (p.k ^ 2 * p.c)) * p.rotatedSystemMatrix q s t 0 1 +
      p.rotatedSystemMatrix q s t 0 2 = p.planarMatrix q s 0 1 := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hc : p.c ≠ 0 := p.hc
  have hsub : p.k ^ 2 * p.c ^ 2 - p.f ^ 2 ≠ 0 := ne_of_gt p.sub_f_sq_pos
  have hexp : Real.exp (-2 * p.m * s) = Real.exp (-p.m * s) ^ 2 := by
    rw [show -2 * p.m * s = (-p.m * s) + (-p.m * s) by ring, Real.exp_add, sq]
  obtain ⟨hsinθ, hcosθ, htrig⟩ := phase_trig_rodrigues p q t
  simp only [rotatedSystemMatrix, planarMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, rodriguesCoriolisShift_apply,
    rodriguesMatrix_apply, amplitudeMatrix_apply, hexp, hsinθ, hcosθ]
  generalize Real.exp (-p.m * s) = E
  generalize Real.sin (p.rodriguesAngle t) = sb at htrig ⊢
  generalize Real.cos (p.rodriguesAngle t) = cb at htrig ⊢
  field_simp [hk, hm, hc]
  ring_nf
  have hm3 : p.m ^ 3 = p.m * p.m ^ 2 := by ring
  have hm4 : p.m ^ 4 = (p.m ^ 2) ^ 2 := by ring
  have hm5 : p.m ^ 5 = p.m * (p.m ^ 2) ^ 2 := by ring
  have hm6 : p.m ^ 6 = (p.m ^ 2) ^ 3 := by ring
  simp only [hm3, hm4, hm5, hm6, p.hm_sq]
  field_simp [hk, hm, hc, hsub]
  ring_nf
  rw [show cb ^ 3 = cb * cb ^ 2 by ring]
  simp only [htrig]
  ring

private lemma rotatedSystemMatrix_planar_row2 (p : HaloclineWaveParams) (q s t : ℝ) :
    p.rotatedSystemMatrix q s t 2 0 = p.planarMatrix q s 1 0 ∧
    -(p.f * p.m / (p.k ^ 2 * p.c)) * p.rotatedSystemMatrix q s t 2 1 +
      p.rotatedSystemMatrix q s t 2 2 = p.planarMatrix q s 1 1 := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hc : p.c ≠ 0 := p.hc
  have hsub : p.k ^ 2 * p.c ^ 2 - p.f ^ 2 ≠ 0 := ne_of_gt p.sub_f_sq_pos
  have hexp : Real.exp (-2 * p.m * s) = Real.exp (-p.m * s) ^ 2 := by
    rw [show -2 * p.m * s = (-p.m * s) + (-p.m * s) by ring, Real.exp_add, sq]
  obtain ⟨hsinθ, hcosθ, htrig⟩ := phase_trig_rodrigues p q t
  simp only [rotatedSystemMatrix, planarMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, rodriguesCoriolisShift_apply,
    rodriguesMatrix_apply, amplitudeMatrix_apply, hexp, hsinθ, hcosθ]
  generalize Real.exp (-p.m * s) = E
  generalize Real.sin (p.rodriguesAngle t) = sb at htrig ⊢
  generalize Real.cos (p.rodriguesAngle t) = cb at htrig ⊢
  refine ⟨?_, ?_⟩
  · field_simp [hk, hm, hc]
    ring_nf
    have hm3 : p.m ^ 3 = p.m * p.m ^ 2 := by ring
    have hm4 : p.m ^ 4 = (p.m ^ 2) ^ 2 := by ring
    simp only [hm3, hm4, p.hm_sq]
    field_simp [hk, hm, hc, hsub]
    ring_nf
    rw [show cb ^ 3 = cb * cb ^ 2 by ring]
    simp only [htrig]
    ring
  · field_simp [hk, hm, hc]
    ring_nf
    have hm3 : p.m ^ 3 = p.m * p.m ^ 2 := by ring
    have hm4 : p.m ^ 4 = (p.m ^ 2) ^ 2 := by ring
    have hm5 : p.m ^ 5 = p.m * (p.m ^ 2) ^ 2 := by ring
    have hm6 : p.m ^ 6 = (p.m ^ 2) ^ 3 := by ring
    simp only [hm3, hm4, hm5, hm6, p.hm_sq]
    field_simp [hk, hm, hc, hsub]
    ring_nf
    rw [show cb ^ 3 = cb * cb ^ 2 by ring]
    simp only [htrig]
    ring

/-- Exact elimination of time dependence: the four planar combinations of $\mathcal{E}(t)$ equal
the time-independent entries of $\Pi(q, s)$. -/
theorem rotatedSystemMatrix_planar_entries (p : HaloclineWaveParams) (q s t : ℝ) :
    p.rotatedSystemMatrix q s t 0 0 = p.planarMatrix q s 0 0 ∧
    -(p.f * p.m / (p.k ^ 2 * p.c)) * p.rotatedSystemMatrix q s t 0 1 +
      p.rotatedSystemMatrix q s t 0 2 = p.planarMatrix q s 0 1 ∧
    p.rotatedSystemMatrix q s t 2 0 = p.planarMatrix q s 1 0 ∧
    -(p.f * p.m / (p.k ^ 2 * p.c)) * p.rotatedSystemMatrix q s t 2 1 +
      p.rotatedSystemMatrix q s t 2 2 = p.planarMatrix q s 1 1 :=
  ⟨p.rotatedSystemMatrix_planar_00 q s t, p.rotatedSystemMatrix_planar_01 q s t,
   (p.rotatedSystemMatrix_planar_row2 q s t).1,
   (p.rotatedSystemMatrix_planar_row2 q s t).2⟩

/-- Lifting a planar vector $(Q_1, Q_3) \in \mathbb{R}^2$ to
$(Q_1, -\frac{fm}{k^2\csf} Q_3, Q_3) \in \mathbb{R}^3$. -/
def liftPlanarVec (p : HaloclineWaveParams) (q2 : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![q2 0, -(p.f * p.m / (p.k ^ 2 * p.c)) * q2 1, q2 1]

@[simp]
lemma liftPlanarVec_zero (p : HaloclineWaveParams) (q2 : Fin 2 → ℝ) :
    p.liftPlanarVec q2 0 = q2 0 := by rfl

@[simp]
lemma liftPlanarVec_one (p : HaloclineWaveParams) (q2 : Fin 2 → ℝ) :
    p.liftPlanarVec q2 1 = -(p.f * p.m / (p.k ^ 2 * p.c)) * q2 1 := by rfl

@[simp]
lemma liftPlanarVec_two (p : HaloclineWaveParams) (q2 : Fin 2 → ℝ) :
    p.liftPlanarVec q2 2 = q2 1 := by rfl

/-- Equivalence of solutions: a differentiable planar curve $Q_{\mathrm{red}}(t)$ solves
$\dot{Q}_{\mathrm{red}} = \Pi(q, s) Q_{\mathrm{red}}$ iff
$\mathbf{A}(t) = \mathcal{R}(t) \cdot (Q_{\mathrm{red},1}(t), -\frac{fm}{k^2\csf}
Q_{\mathrm{red},2}(t), Q_{\mathrm{red},2}(t))^T$ solves $\dot{\mathbf{A}}(t) = M(q, s, t)
\mathbf{A}(t)$ (and satisfies $\mathbf{A}(t) \cdot \boldsymbol{\xi}_0 = 0$). -/
theorem planar_ode_iff_amplitude_ode (p : HaloclineWaveParams) (q s : ℝ)
    {qRed : ℝ → Fin 2 → ℝ} (hq : ∀ t j, DifferentiableAt ℝ (fun t' ↦ qRed t' j) t) :
    (∀ t j, HasDerivAt (fun t' ↦ qRed t' j) ((p.planarMatrix q s *ᵥ qRed t) j) t) ↔
      (∀ t i, HasDerivAt (fun t' ↦ (p.rodriguesMatrix t' *ᵥ p.liftPlanarVec (qRed t')) i)
        ((p.amplitudeMatrix q s t *ᵥ (p.rodriguesMatrix t *ᵥ p.liftPlanarVec (qRed t))) i) t) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hm : p.m ≠ 0 := ne_of_gt p.hm
  have hc : p.c ≠ 0 := p.hc
  have hdR : ∀ t i j, HasDerivAt (fun t' ↦ p.rodriguesMatrix t' i j)
      ((-(p.rodriguesMatrix t * p.rodriguesCoriolisShift)) i j) t := fun t i j ↦ by
    have h1 := hasDerivAt_rodriguesMatrix_transpose p t j i
    have hmul : (-(p.rodriguesMatrix t * p.rodriguesCoriolisShift)) i j =
        (p.rodriguesCoriolisShift * (p.rodriguesMatrix t)ᵀ) j i := by
      have hskew : p.rodriguesCoriolisShiftᵀ = -p.rodriguesCoriolisShift := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [rodriguesCoriolisShift_apply] <;> ring
      calc (-(p.rodriguesMatrix t * p.rodriguesCoriolisShift)) i j
          = ((-(p.rodriguesMatrix t * p.rodriguesCoriolisShift))ᵀ) j i := rfl
        _ = (p.rodriguesCoriolisShift * (p.rodriguesMatrix t)ᵀ) j i := by
              rw [Matrix.transpose_neg, Matrix.transpose_mul, hskew, Matrix.neg_mul, neg_neg]
    simpa [Matrix.transpose_apply, hmul] using h1
  have hQ_deriv : ∀ t i, HasDerivAt (fun t' ↦ p.liftPlanarVec (qRed t') i)
      (p.liftPlanarVec (fun j ↦ deriv (fun t' ↦ qRed t' j) t) i) t := fun t i ↦ by
    fin_cases i
    · exact (hq t 0).hasDerivAt
    · exact ((hq t 1).hasDerivAt).const_mul (-(p.f * p.m / (p.k ^ 2 * p.c)))
    · exact (hq t 1).hasDerivAt
  have hA_deriv : ∀ t i,
      HasDerivAt (fun t' ↦ (p.rodriguesMatrix t' *ᵥ p.liftPlanarVec (qRed t')) i)
        ((-(p.rodriguesMatrix t * p.rodriguesCoriolisShift) *ᵥ p.liftPlanarVec (qRed t) +
          p.rodriguesMatrix t *ᵥ p.liftPlanarVec (fun j ↦ deriv (fun t' ↦ qRed t' j) t)) i) t :=
    fun t i ↦ by
      have hsum : HasDerivAt
          (fun t' ↦ ∑ k : Fin 3, p.rodriguesMatrix t' i k * p.liftPlanarVec (qRed t') k)
          (∑ k : Fin 3, ((-(p.rodriguesMatrix t * p.rodriguesCoriolisShift)) i k *
            p.liftPlanarVec (qRed t) k +
            p.rodriguesMatrix t i k *
              p.liftPlanarVec (fun j ↦ deriv (fun t' ↦ qRed t' j) t) k)) t :=
        HasDerivAt.fun_sum fun k _ ↦ (hdR t i k).mul (hQ_deriv t k)
      refine hsum.congr_deriv ?_
      simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  have hred_rel : ∀ t,
      (p.rotatedSystemMatrix q s t *ᵥ p.liftPlanarVec (qRed t)) 0 =
        (p.planarMatrix q s *ᵥ qRed t) 0 ∧
      (p.rotatedSystemMatrix q s t *ᵥ p.liftPlanarVec (qRed t)) 2 =
        (p.planarMatrix q s *ᵥ qRed t) 1 ∧
      (p.rotatedSystemMatrix q s t *ᵥ p.liftPlanarVec (qRed t)) 1 =
        -(p.f * p.m / (p.k ^ 2 * p.c)) *
          (p.rotatedSystemMatrix q s t *ᵥ p.liftPlanarVec (qRed t)) 2 :=
    fun t ↦ by
      obtain ⟨he00, he01, he20, he21⟩ := p.rotatedSystemMatrix_planar_entries q s t
      have horth_E : (p.rotatedSystemMatrix q s t *ᵥ p.liftPlanarVec (qRed t)) ⬝ᵥ
          p.waveVectorInit = 0 := by
        have hQ_orth : p.liftPlanarVec (qRed t) ⬝ᵥ p.waveVectorInit = 0 :=
          p.orth_waveVectorInit_of_amp_one_eq _ rfl
        have hA_orth :
            (p.rodriguesMatrix t *ᵥ p.liftPlanarVec (qRed t)) ⬝ᵥ p.waveVectorInit = 0 := by
          calc (p.rodriguesMatrix t *ᵥ p.liftPlanarVec (qRed t)) ⬝ᵥ p.waveVectorInit
              = p.liftPlanarVec (qRed t) ⬝ᵥ ((p.rodriguesMatrix t)ᵀ *ᵥ p.waveVectorInit) := by
                  simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]; ring
            _ = 0 := by rw [(p.rodriguesMatrix_mulVec_waveVectorInit t).2, hQ_orth]
        have hMA_orth : (p.amplitudeMatrix q s t *ᵥ
            (p.rodriguesMatrix t *ᵥ p.liftPlanarVec (qRed t))) ⬝ᵥ p.waveVectorInit = 0 :=
          p.orth_waveVectorInit_of_amp_one_eq _ (p.amplitudeMatrix_mulVec_row_one_eq q s t _)
        simp only [rotatedSystemMatrix, Matrix.add_mulVec, add_dotProduct]
        have h1 :
            (p.rodriguesCoriolisShift *ᵥ p.liftPlanarVec (qRed t)) ⬝ᵥ p.waveVectorInit = 0 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, rodriguesCoriolisShift_apply,
            waveVectorInit_zero, waveVectorInit_one, waveVectorInit_two]
          field_simp [hk, hm, hc]; ring
        have h2 : (((p.rodriguesMatrix t)ᵀ * p.amplitudeMatrix q s t * p.rodriguesMatrix t) *ᵥ
            p.liftPlanarVec (qRed t)) ⬝ᵥ p.waveVectorInit = 0 := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          calc ((p.rodriguesMatrix t)ᵀ *ᵥ (p.amplitudeMatrix q s t *ᵥ
                (p.rodriguesMatrix t *ᵥ p.liftPlanarVec (qRed t)))) ⬝ᵥ p.waveVectorInit
              = (p.amplitudeMatrix q s t *ᵥ (p.rodriguesMatrix t *ᵥ p.liftPlanarVec (qRed t))) ⬝ᵥ
                  (p.rodriguesMatrix t *ᵥ p.waveVectorInit) := by
                    simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply,
                      Fin.sum_univ_three]; ring
            _ = 0 := by rw [(p.rodriguesMatrix_mulVec_waveVectorInit t).1, hMA_orth]
        rw [h1, h2, add_zero]
      refine ⟨?_, ?_, ?_⟩
      · calc (p.rotatedSystemMatrix q s t *ᵥ p.liftPlanarVec (qRed t)) 0
            = p.rotatedSystemMatrix q s t 0 0 * qRed t 0 +
                (-(p.f * p.m / (p.k ^ 2 * p.c)) * p.rotatedSystemMatrix q s t 0 1 +
                  p.rotatedSystemMatrix q s t 0 2) * qRed t 1 := by
                simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, liftPlanarVec]; ring
          _ = (p.planarMatrix q s *ᵥ qRed t) 0 := by
                rw [he00, he01]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · calc (p.rotatedSystemMatrix q s t *ᵥ p.liftPlanarVec (qRed t)) 2
            = p.rotatedSystemMatrix q s t 2 0 * qRed t 0 +
                (-(p.f * p.m / (p.k ^ 2 * p.c)) * p.rotatedSystemMatrix q s t 2 1 +
                  p.rotatedSystemMatrix q s t 2 2) * qRed t 1 := by
                simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, liftPlanarVec]; ring
          _ = (p.planarMatrix q s *ᵥ qRed t) 1 := by
                rw [he20, he21]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [dotProduct, Fin.sum_univ_three, waveVectorInit_zero, waveVectorInit_one,
          waveVectorInit_two, mul_zero, zero_add] at horth_E
        field_simp [hk, hm, hc] at horth_E ⊢
        linarith
  have hvec_iff : ∀ t,
      (-(p.rodriguesMatrix t * p.rodriguesCoriolisShift) *ᵥ p.liftPlanarVec (qRed t) +
        p.rodriguesMatrix t *ᵥ p.liftPlanarVec (fun j ↦ deriv (fun t' ↦ qRed t' j) t)) =
      p.amplitudeMatrix q s t *ᵥ (p.rodriguesMatrix t *ᵥ p.liftPlanarVec (qRed t)) ↔
      (∀ j, deriv (fun t' ↦ qRed t' j) t = (p.planarMatrix q s *ᵥ qRed t) j) := fun t ↦ by
    have hmul_iff : ∀ u v : Fin 3 → ℝ,
        p.rodriguesMatrix t *ᵥ u = v ↔ u = (p.rodriguesMatrix t)ᵀ *ᵥ v := fun u v ↦ by
      constructor
      · rintro rfl
        rw [Matrix.mulVec_mulVec, (p.rodriguesMatrix_orth t).1, Matrix.one_mulVec]
      · rintro rfl
        rw [Matrix.mulVec_mulVec, (p.rodriguesMatrix_orth t).2, Matrix.one_mulVec]
    have hrew : (-(p.rodriguesMatrix t * p.rodriguesCoriolisShift) *ᵥ p.liftPlanarVec (qRed t) +
        p.rodriguesMatrix t *ᵥ p.liftPlanarVec (fun j ↦ deriv (fun t' ↦ qRed t' j) t)) =
        p.rodriguesMatrix t *ᵥ (-(p.rodriguesCoriolisShift *ᵥ p.liftPlanarVec (qRed t)) +
          p.liftPlanarVec (fun j ↦ deriv (fun t' ↦ qRed t' j) t)) := by
      rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_neg, Matrix.mulVec_add]
    rw [hrew, hmul_iff]
    have heq : (p.rodriguesMatrix t)ᵀ *ᵥ (p.amplitudeMatrix q s t *ᵥ
        (p.rodriguesMatrix t *ᵥ p.liftPlanarVec (qRed t))) =
        p.rotatedSystemMatrix q s t *ᵥ p.liftPlanarVec (qRed t) -
          p.rodriguesCoriolisShift *ᵥ p.liftPlanarVec (qRed t) := by
      simp [rotatedSystemMatrix, Matrix.add_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [heq]
    obtain ⟨hr0, hr1, hr2⟩ := hred_rel t
    constructor
    · intro hv j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · have h0 := congrFun hv 0
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at h0
        rw [hr0] at h0
        simp only [liftPlanarVec, Matrix.cons_val_zero] at h0
        linarith
      · have h2 := congrFun hv 2
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at h2
        rw [hr1] at h2
        simp only [liftPlanarVec, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
        linarith
    · intro hj
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
        Pi.neg_apply, Pi.sub_apply]
      · rw [hr0]; simp [liftPlanarVec, hj 0]; ring
      · rw [hr2, hr1]; simp [liftPlanarVec, hj 1]; ring
      · rw [hr1]; simp [liftPlanarVec, hj 1]; ring
  constructor
  · intro h t i
    refine (hA_deriv t i).congr_deriv ?_
    have hderiv_j : ∀ j, deriv (fun t' ↦ qRed t' j) t = (p.planarMatrix q s *ᵥ qRed t) j :=
      fun j ↦ (h t j).deriv
    exact congrFun ((hvec_iff t).mpr hderiv_j) i
  · intro h t j
    refine ((hq t j).hasDerivAt).congr_deriv ?_
    have hderiv_i :
        (-(p.rodriguesMatrix t * p.rodriguesCoriolisShift) *ᵥ p.liftPlanarVec (qRed t) +
          p.rodriguesMatrix t *ᵥ p.liftPlanarVec (fun j ↦ deriv (fun t' ↦ qRed t' j) t)) =
        p.amplitudeMatrix q s t *ᵥ (p.rodriguesMatrix t *ᵥ p.liftPlanarVec (qRed t)) := by
      ext i; exact (hA_deriv t i).unique (h t i)
    exact (hvec_iff t).mp hderiv_i j

end HaloclineWaveParams
end Papers.arxiv_2509_21378
