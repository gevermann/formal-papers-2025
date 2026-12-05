module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Augusto Paredes Salazar, James
   Usevitch, Ankit Goel, "Predictive Control Barrier Functions for Discrete-Time Linear Systems
   with Unmodeled Delays", arXiv:2510.01059 (v1), https://arxiv.org/abs/2510.01059. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2510_01059.HighOrderCBF
public import Papers.arxiv_2510_01059.LqrIntegrator
public import Papers.arxiv_2510_01059.PredictiveCBF

/-!
# Planar Bicopter Lateral Flight with Decoupled Predictive Control Barrier Functions

Formalization of Section V.B (`\label{subsec:ex_multicopter}`, lines 1192–1517) of
`arXiv:2510.01059v1`:

1. **Planar bicopter dynamics & rotor allocation (`\label{eq:bicopter_dyn_1}`–
   `\label{eq:bicopter_dyn_6}`)**: `bicopterTotalThrust`, `bicopterTotalTorque`,
   `bicopterRotorThrusts`, `bicopterRotorThrusts_inverse`, `bicopterVectorField`,
   `bicopterHover_equilibrium`, `IsBicopterTrajectory`, `bicopterSampledHoriz`,
   `bicopterSampledVert`, `bicopterSampledAtt`, and `bicopterVectorField_zoh_eq_of_mem_Ico`.
2. **Decoupled discretized subsystems & LQR-integrator controllers (`\label{eq:bicopter_dsg_1}`–
   `\label{eq:bicopter_dsg_3}`)**: `bicopterPosA`, `bicopterPosB`, `bicopterAttB`,
   `bicopterPosPredA`, `bicopterPosPredB`, `bicopterPosA_pow`, `bicopterPosPredB_eq_sum`,
   `bicopterPosStep`, `bicopterAttStep`, `bicopterOuterHorizStep`, `bicopterOuterVertStep`,
   `bicopterInnerAttStep`, and equilibrium fixed points.
3. **Nonlinear outer-to-inner mapping `f_map` & exact decoupling**: `bicopterFMap`,
   `bicopterFMap_sin_identity`, `bicopterFMap_cos_identity`,
   `bicopterVectorField_decoupled_of_fMap`, `double_integrator_exact_step`,
   `bicopter_sampled_translational_step_of_fMap`, and `bicopter_sampled_attitude_step`.
4. **Separable 2D PCBF QP solver (`\label{eq:bicopter_cbf_f_1}`–`\label{eq:bicopter_cbf_f_3}`)**:
   `bicopterCbfMatrix`, `bicopterCbfRHS` (matching `main.tex` line 1400 verbatim),
   `bicopterAxisFeasible_iff_mem_Icc` (wired directly to `pcbfFilterMatrix`/`pcbfFilterRHS`),
   `bicopter_pcbf_closedLoop_safe`, `bicopterSqDist`, `bicopterDecoupledQP`,
   `bicopterDecoupledQP_le`, `bicopterDecoupledQP_norm_le`, and `bicopterDecoupledQP_unique`.
5. **Feasible & infeasible lateral flight simulation regimes**: `bicopterSimTs`,
   `bicopterSimGamma`, `bicopterSimHorizonShort`, `bicopterSimHorizonLong`,
   `bicopterSimRefTarget`, `bicopterSimGainH`, `bicopterSimGainV`, `bicopterSimGainAtt`,
   `bicopterFeasibleTarget_mem_safeSets`, `bicopterInfeasibleTarget_notMem_safeSets`, and
   `bicopterInfeasible_no_tracking_safe_state`.

## Main declarations

- `Papers.arxiv_2510_01059.bicopterTotalThrust`, `Papers.arxiv_2510_01059.bicopterTotalTorque`,
  `Papers.arxiv_2510_01059.bicopterRotorThrusts`,
  `Papers.arxiv_2510_01059.bicopterRotorThrusts_inverse`,
  `Papers.arxiv_2510_01059.bicopterVectorField`,
  `Papers.arxiv_2510_01059.bicopterHover_equilibrium`,
  `Papers.arxiv_2510_01059.IsBicopterTrajectory`.
- `Papers.arxiv_2510_01059.bicopterPosA`, `Papers.arxiv_2510_01059.bicopterPosB`,
  `Papers.arxiv_2510_01059.bicopterAttB`, `Papers.arxiv_2510_01059.bicopterPosA_pow`,
  `Papers.arxiv_2510_01059.bicopterPosPredB_eq_sum`,
  `Papers.arxiv_2510_01059.bicopterPosStep`, `Papers.arxiv_2510_01059.bicopterAttStep`,
  `Papers.arxiv_2510_01059.bicopterOuterHorizStep`,
  `Papers.arxiv_2510_01059.bicopterOuterVertStep`,
  `Papers.arxiv_2510_01059.bicopterInnerAttStep`.
- `Papers.arxiv_2510_01059.bicopterFMap`, `Papers.arxiv_2510_01059.bicopterFMap_sin_identity`,
  `Papers.arxiv_2510_01059.bicopterFMap_cos_identity`,
  `Papers.arxiv_2510_01059.bicopterVectorField_decoupled_of_fMap`,
  `Papers.arxiv_2510_01059.double_integrator_exact_step`,
  `Papers.arxiv_2510_01059.bicopter_sampled_translational_step_of_fMap`,
  `Papers.arxiv_2510_01059.bicopter_sampled_attitude_step`.
- `Papers.arxiv_2510_01059.bicopterCbfMatrix`, `Papers.arxiv_2510_01059.bicopterCbfRHS`,
  `Papers.arxiv_2510_01059.bicopterAxisFeasible_iff_mem_Icc`,
  `Papers.arxiv_2510_01059.bicopter_pcbf_closedLoop_safe`,
  `Papers.arxiv_2510_01059.bicopterDecoupledQP`,
  `Papers.arxiv_2510_01059.bicopterDecoupledQP_le`,
  `Papers.arxiv_2510_01059.bicopterDecoupledQP_norm_le`,
  `Papers.arxiv_2510_01059.bicopterDecoupledQP_unique`.
- `Papers.arxiv_2510_01059.bicopterFeasibleTarget_mem_safeSets`,
  `Papers.arxiv_2510_01059.bicopterInfeasibleTarget_notMem_safeSets`,
  `Papers.arxiv_2510_01059.bicopterInfeasible_no_tracking_safe_state`.

## Source correspondence

In `main.tex` (`arXiv:2510.01059v1`):
- Section V.B `\label{subsec:ex_multicopter}`, `\label{fig:bicopter_diagram}`,
  `\label{bicopter_cbf_blk_diag}`, `\label{eq:bicopter_dyn_1}`–`\label{eq:bicopter_dyn_6}`,
  `\label{eq:bicopter_dsg_1}`–`\label{eq:bicopter_dsg_3}`,
  `\label{eq:bicopter_cbf_f_1}`–`\label{eq:bicopter_cbf_f_3}` (lines 1192–1517):
  `bicopterTotalThrust`, `bicopterTotalTorque`, `bicopterRotorThrusts`,
  `bicopterRotorThrusts_inverse`, `bicopterVectorField`, `bicopterHover_equilibrium`,
  `IsBicopterTrajectory`, `bicopterSampledHoriz`, `bicopterSampledVert`, `bicopterSampledAtt`,
  `bicopterVectorField_zoh_eq_of_mem_Ico`, `bicopterPosA`, `bicopterPosB`, `bicopterAttB`,
  `bicopterPosA_pow`, `bicopterPosPredB_eq_sum`, `bicopterPosStep`, `bicopterAttStep`,
  `bicopterOuterHorizStep`, `bicopterOuterVertStep`, `bicopterInnerAttStep`, `bicopterFMap`,
  `bicopterFMap_sin_identity`, `bicopterFMap_cos_identity`,
  `bicopterVectorField_decoupled_of_fMap`, `double_integrator_exact_step`,
  `bicopter_sampled_translational_step_of_fMap`, `bicopter_sampled_attitude_step`,
  `bicopterCbfMatrix`, `bicopterCbfRHS`, `bicopterAxisFeasible_iff_mem_Icc`,
  `bicopter_pcbf_closedLoop_safe`, `bicopterDecoupledQP`, `bicopterDecoupledQP_le`,
  `bicopterDecoupledQP_norm_le`, `bicopterDecoupledQP_unique`,
  `bicopterFeasibleTarget_mem_safeSets`, `bicopterInfeasibleTarget_notMem_safeSets`,
  `bicopterInfeasible_no_tracking_safe_state`.
-/

public section

namespace Papers.arxiv_2510_01059

open Matrix Set

/-! ### 1. Planar bicopter continuous-time dynamics and rotor allocation -/

section BicopterDynamics

/-- Total thrust $T = T_1 + T_2$ generated by the left and right bicopter rotors. -/
def bicopterTotalThrust (T₁ T₂ : ℝ) : ℝ := T₁ + T₂

@[simp, grind =]
lemma bicopterTotalThrust_apply (T₁ T₂ : ℝ) : bicopterTotalThrust T₁ T₂ = T₁ + T₂ := by rfl

/-- Total pitching moment $\tau = (T_1 - T_2) / \ell_{\mathrm{mc}}$ generated by rotor thrusts
$T_1, T_2$ separated by arm length $\ell_{\mathrm{mc}}$ (line 1200 of `main.tex`). -/
noncomputable def bicopterTotalTorque (l_mc T₁ T₂ : ℝ) : ℝ := (T₁ - T₂) / l_mc

@[simp, grind =]
lemma bicopterTotalTorque_apply (l_mc T₁ T₂ : ℝ) :
    bicopterTotalTorque l_mc T₁ T₂ = (T₁ - T₂) / l_mc := by rfl

/-- Inverse rotor thrust allocation $(T_1, T_2) = ((T + \ell_{\mathrm{mc}} \tau) / 2,
(T - \ell_{\mathrm{mc}} \tau) / 2)$ realizing total thrust $T$ and total moment $\tau$. -/
noncomputable def bicopterRotorThrusts (l_mc T τ : ℝ) : ℝ × ℝ :=
  ((T + l_mc * τ) / 2, (T - l_mc * τ) / 2)

theorem bicopterRotorThrusts_def (l_mc T τ : ℝ) :
    bicopterRotorThrusts l_mc T τ = ((T + l_mc * τ) / 2, (T - l_mc * τ) / 2) := by rfl

@[simp, grind =]
lemma bicopterRotorThrusts_fst (l_mc T τ : ℝ) :
    (bicopterRotorThrusts l_mc T τ).1 = (T + l_mc * τ) / 2 := by rfl

@[simp, grind =]
lemma bicopterRotorThrusts_snd (l_mc T τ : ℝ) :
    (bicopterRotorThrusts l_mc T τ).2 = (T - l_mc * τ) / 2 := by rfl

/-- Round-trip inversion of rotor allocation for $\ell_{\mathrm{mc}} \ne 0$: the thrusts
$(T_1, T_2) = \mathrm{bicopterRotorThrusts}(\ell_{\mathrm{mc}}, T, \tau)$ satisfy
$T_1 + T_2 = T$ and $(T_1 - T_2) / \ell_{\mathrm{mc}} = \tau$. -/
theorem bicopterRotorThrusts_inverse {l_mc T τ : ℝ} (hl : l_mc ≠ 0) :
    let p := bicopterRotorThrusts l_mc T τ
    (bicopterTotalThrust p.1 p.2 = T ∧ bicopterTotalTorque l_mc p.1 p.2 = τ) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp only [bicopterTotalThrust_apply, bicopterRotorThrusts_fst, bicopterRotorThrusts_snd]
    ring
  · simp only [bicopterTotalTorque_apply, bicopterRotorThrusts_fst, bicopterRotorThrusts_snd]
    field_simp [hl]
    ring

/-- Continuous-time vector field (`\label{eq:bicopter_dyn_1}`–`\label{eq:bicopter_dyn_6}`) for
state $x = [p_{\mathrm{h}}, v_{\mathrm{h}}, p_{\mathrm{v}}, v_{\mathrm{v}}, \theta, \omega]^\top
\in \mathbb{R}^6$, with $p_{\mathrm{v}}$ downward and gravity $g$ in $+p_{\mathrm{v}}$. -/
noncomputable def bicopterVectorField (m J g T τ : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![x 1, (T / m) * Real.sin (x 4), x 3, -(T / m) * Real.cos (x 4) + g, x 5, τ / J]

theorem bicopterVectorField_def (m J g T τ : ℝ) (x : Fin 6 → ℝ) :
    bicopterVectorField m J g T τ x =
      ![x 1, (T / m) * Real.sin (x 4), x 3, -(T / m) * Real.cos (x 4) + g, x 5, τ / J] := by
  rfl

@[simp, grind =]
lemma bicopterVectorField_zero (m J g T τ : ℝ) (x : Fin 6 → ℝ) :
    bicopterVectorField m J g T τ x 0 = x 1 := by rfl

@[simp, grind =]
lemma bicopterVectorField_one (m J g T τ : ℝ) (x : Fin 6 → ℝ) :
    bicopterVectorField m J g T τ x 1 = (T / m) * Real.sin (x 4) := by rfl

@[simp, grind =]
lemma bicopterVectorField_two (m J g T τ : ℝ) (x : Fin 6 → ℝ) :
    bicopterVectorField m J g T τ x 2 = x 3 := by rfl

@[simp, grind =]
lemma bicopterVectorField_three (m J g T τ : ℝ) (x : Fin 6 → ℝ) :
    bicopterVectorField m J g T τ x 3 = -(T / m) * Real.cos (x 4) + g := by rfl

@[simp, grind =]
lemma bicopterVectorField_four (m J g T τ : ℝ) (x : Fin 6 → ℝ) :
    bicopterVectorField m J g T τ x 4 = x 5 := by rfl

@[simp, grind =]
lemma bicopterVectorField_five (m J g T τ : ℝ) (x : Fin 6 → ℝ) :
    bicopterVectorField m J g T τ x 5 = τ / J := by rfl

/-- Trajectory predicate stating that $x : \mathbb{R} \to \mathbb{R}^6$ solves the continuous-time
bicopter equations (`\label{eq:bicopter_dyn_1}`–`\label{eq:bicopter_dyn_6}`) under $T, \tau$. -/
def IsBicopterTrajectory (m J g : ℝ) (T τ : ℝ → ℝ) (x : ℝ → Fin 6 → ℝ) : Prop :=
  ∀ (t : ℝ) (i : Fin 6),
    HasDerivAt (fun s ↦ x s i) (bicopterVectorField m J g (T t) (τ t) (x t) i) t

theorem isBicopterTrajectory_def (m J g : ℝ) (T τ : ℝ → ℝ) (x : ℝ → Fin 6 → ℝ) :
    IsBicopterTrajectory m J g T τ x ↔
      ∀ (t : ℝ) (i : Fin 6),
        HasDerivAt (fun s ↦ x s i) (bicopterVectorField m J g (T t) (τ t) (x t) i) t :=
  Iff.rfl

/-- Sampled horizontal state $x_{\mathrm{h}, k} = [p_{\mathrm{h}, k}, v_{\mathrm{h}, k}]^\top$ at
period $T_s$. -/
def bicopterSampledHoriz (T_s : ℝ) (x : ℝ → Fin 6 → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  ![sampledSignal T_s (fun t ↦ x t 0) k, sampledSignal T_s (fun t ↦ x t 1) k]

theorem bicopterSampledHoriz_def (T_s : ℝ) (x : ℝ → Fin 6 → ℝ) (k : ℕ) :
    bicopterSampledHoriz T_s x k =
      ![sampledSignal T_s (fun t ↦ x t 0) k, sampledSignal T_s (fun t ↦ x t 1) k] := by rfl

@[simp, grind =]
lemma bicopterSampledHoriz_zero (T_s : ℝ) (x : ℝ → Fin 6 → ℝ) (k : ℕ) :
    bicopterSampledHoriz T_s x k 0 = x ((k : ℝ) * T_s) 0 := by simp [bicopterSampledHoriz_def]

@[simp, grind =]
lemma bicopterSampledHoriz_one (T_s : ℝ) (x : ℝ → Fin 6 → ℝ) (k : ℕ) :
    bicopterSampledHoriz T_s x k 1 = x ((k : ℝ) * T_s) 1 := by simp [bicopterSampledHoriz_def]

/-- Sampled vertical state $x_{\mathrm{v}, k} = [p_{\mathrm{v}, k}, v_{\mathrm{v}, k}]^\top$ at
period $T_s$. -/
def bicopterSampledVert (T_s : ℝ) (x : ℝ → Fin 6 → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  ![sampledSignal T_s (fun t ↦ x t 2) k, sampledSignal T_s (fun t ↦ x t 3) k]

theorem bicopterSampledVert_def (T_s : ℝ) (x : ℝ → Fin 6 → ℝ) (k : ℕ) :
    bicopterSampledVert T_s x k =
      ![sampledSignal T_s (fun t ↦ x t 2) k, sampledSignal T_s (fun t ↦ x t 3) k] := by rfl

@[simp, grind =]
lemma bicopterSampledVert_zero (T_s : ℝ) (x : ℝ → Fin 6 → ℝ) (k : ℕ) :
    bicopterSampledVert T_s x k 0 = x ((k : ℝ) * T_s) 2 := by simp [bicopterSampledVert_def]

@[simp, grind =]
lemma bicopterSampledVert_one (T_s : ℝ) (x : ℝ → Fin 6 → ℝ) (k : ℕ) :
    bicopterSampledVert T_s x k 1 = x ((k : ℝ) * T_s) 3 := by simp [bicopterSampledVert_def]

/-- Sampled attitude state $x_{\mathrm{att}, k} = [\theta_k, \omega_k]^\top$ at period $T_s$. -/
def bicopterSampledAtt (T_s : ℝ) (x : ℝ → Fin 6 → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  ![sampledSignal T_s (fun t ↦ x t 4) k, sampledSignal T_s (fun t ↦ x t 5) k]

theorem bicopterSampledAtt_def (T_s : ℝ) (x : ℝ → Fin 6 → ℝ) (k : ℕ) :
    bicopterSampledAtt T_s x k =
      ![sampledSignal T_s (fun t ↦ x t 4) k, sampledSignal T_s (fun t ↦ x t 5) k] := by rfl

@[simp, grind =]
lemma bicopterSampledAtt_zero (T_s : ℝ) (x : ℝ → Fin 6 → ℝ) (k : ℕ) :
    bicopterSampledAtt T_s x k 0 = x ((k : ℝ) * T_s) 4 := by simp [bicopterSampledAtt_def]

@[simp, grind =]
lemma bicopterSampledAtt_one (T_s : ℝ) (x : ℝ → Fin 6 → ℝ) (k : ℕ) :
    bicopterSampledAtt T_s x k 1 = x ((k : ℝ) * T_s) 5 := by simp [bicopterSampledAtt_def]

/-- Under zero-order hold inputs with $T_s > 0$, `bicopterVectorField` on $[k T_s, (k + 1) T_s)$
evaluates at the constant discrete inputs $(T_{\mathrm{seq}}\;k, \tau_{\mathrm{seq}}\;k)$. -/
theorem bicopterVectorField_zoh_eq_of_mem_Ico {T_s : ℝ} (hT : 0 < T_s) (m J g : ℝ)
    (T_seq τ_seq : ℕ → ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) * T_s) (((k + 1 : ℕ) : ℝ) * T_s)) (x : Fin 6 → ℝ) :
    bicopterVectorField m J g (zohSignal T_s T_seq t) (zohSignal T_s τ_seq t) x =
      bicopterVectorField m J g (T_seq k) (τ_seq k) x := by
  rw [zohSignal_eq_of_mem_Ico hT T_seq k ht, zohSignal_eq_of_mem_Ico hT τ_seq k ht]

/-- **Initial hover equilibrium (`main.tex` line 1433)**: at $x = 0$, $T = m g$, $\tau = 0$
(with $m \neq 0$), `bicopterVectorField` vanishes identically. -/
theorem bicopterHover_equilibrium {m : ℝ} (hm : m ≠ 0) (J g : ℝ) :
    bicopterVectorField m J g (m * g) 0 0 = 0 := by
  ext i
  fin_cases i <;> simp [mul_div_cancel_left₀ _ hm]

end BicopterDynamics

/-! ### 2. Decoupled discretized subsystems and LQR-integrator controllers -/

section DecoupledDiscreteSystems

/-- Discretized double-integrator state matrix $A_{\mathrm{pos}} = A_{\mathrm{att}} =
\begin{bmatrix} 1 & T_s \\ 0 & 1 \end{bmatrix}$. -/
def bicopterPosA (T_s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, T_s], ![0, 1]]

@[simp, grind =]
lemma bicopterPosA_apply (T_s : ℝ) (i j : Fin 2) :
    bicopterPosA T_s i j = (![![1, T_s], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i j := by rfl

/-- Discretized translational input matrix $B_{\mathrm{pos}} = [T_s^2 / (2m), \; T_s / m]^\top$. -/
noncomputable def bicopterPosB (m T_s : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![T_s ^ 2 / (2 * m)], ![T_s / m]]

@[simp, grind =]
lemma bicopterPosB_apply (m T_s : ℝ) (i : Fin 2) (j : Fin 1) :
    bicopterPosB m T_s i j = (![![T_s ^ 2 / (2 * m)], ![T_s / m]] : Fin 2 → Fin 1 → ℝ) i j := by rfl

/-- Discretized attitude input matrix $B_{\mathrm{att}} = [T_s^2 / (2J), \; T_s / J]^\top$. -/
noncomputable def bicopterAttB (J T_s : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![T_s ^ 2 / (2 * J)], ![T_s / J]]

@[simp, grind =]
lemma bicopterAttB_apply (J T_s : ℝ) (i : Fin 2) (j : Fin 1) :
    bicopterAttB J T_s i j = (![![T_s ^ 2 / (2 * J)], ![T_s / J]] : Fin 2 → Fin 1 → ℝ) i j := by rfl

/-- Closed-form $\ell_h$-step state transition matrix
$A_{\ell_h} = \begin{bmatrix} 1 & \ell_h T_s \\ 0 & 1 \end{bmatrix}$. -/
def bicopterPosPredA (T_s : ℝ) (l_h : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, (l_h : ℝ) * T_s], ![0, 1]]

@[simp, grind =]
lemma bicopterPosPredA_apply (T_s : ℝ) (l_h : ℕ) (i j : Fin 2) :
    bicopterPosPredA T_s l_h i j =
      (![![1, (l_h : ℝ) * T_s], ![0, 1]] : Fin 2 → Fin 2 → ℝ) i j := by rfl

/-- Closed-form $\ell_h$-step constant-input prediction matrix
$B_{\ell_h} = [\ell_h^2 T_s^2 / (2m), \; \ell_h T_s / m]^\top$. -/
noncomputable def bicopterPosPredB (m T_s : ℝ) (l_h : ℕ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![(l_h : ℝ) ^ 2 * T_s ^ 2 / (2 * m)], ![(l_h : ℝ) * T_s / m]]

@[simp, grind =]
lemma bicopterPosPredB_apply (m T_s : ℝ) (l_h : ℕ) (i : Fin 2) (j : Fin 1) :
    bicopterPosPredB m T_s l_h i j =
      (![![(l_h : ℝ) ^ 2 * T_s ^ 2 / (2 * m)], ![(l_h : ℝ) * T_s / m]] :
        Fin 2 → Fin 1 → ℝ) i j := by rfl

/-- Closed-form power identity $A_{\mathrm{pos}}^{\ell_h} = A_{\ell_h}$. -/
theorem bicopterPosA_pow (T_s : ℝ) (l_h : ℕ) :
    (bicopterPosA T_s) ^ l_h = bicopterPosPredA T_s l_h := by
  induction l_h with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [bicopterPosPredA_apply]
  | succ l_h ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, bicopterPosPredA_apply, bicopterPosA_apply]
    ring

/-- Bridge identifying `bicopterPosPredA` with `predStateMatrix` from Section IV. -/
theorem bicopterPosPredA_eq_predStateMatrix (T_s : ℝ) (l_h : ℕ) :
    bicopterPosPredA T_s l_h = predStateMatrix (bicopterPosA T_s) l_h := by
  rw [predStateMatrix_def]
  exact (bicopterPosA_pow T_s l_h).symm

/-- Closed-form horizon input matrix identity
$B_{\ell_h} = \left(\sum_{i=0}^{\ell_h - 1} A_{\mathrm{pos}}^i\right) B_{\mathrm{pos}}$
(`\label{eq:B_pred}`). -/
theorem bicopterPosPredB_eq_sum (m T_s : ℝ) (l_h : ℕ) :
    bicopterPosPredB m T_s l_h =
      (∑ i ∈ Finset.range l_h, (bicopterPosA T_s) ^ i) * bicopterPosB m T_s := by
  induction l_h with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bicopterPosPredB_apply]
  | succ l_h ih =>
    rw [Finset.sum_range_succ, Matrix.add_mul, ← ih, bicopterPosA_pow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two, bicopterPosPredB_apply, bicopterPosPredA_apply,
        bicopterPosB_apply]; ring)

/-- Bridge identifying `bicopterPosPredB` with `predInputMatrix` from Section IV. -/
theorem bicopterPosPredB_eq_predInputMatrix (m T_s : ℝ) (l_h : ℕ) :
    bicopterPosPredB m T_s l_h = predInputMatrix (bicopterPosA T_s) (bicopterPosB m T_s) l_h := by
  rw [predInputMatrix_def]
  exact bicopterPosPredB_eq_sum m T_s l_h

/-- One-step discrete-time update $x_{k+1} = A_{\mathrm{pos}} x_k + B_{\mathrm{pos}} u_k$
for a 2D translational subsystem (`\label{eq:bicopter_dsg_1}`–`\label{eq:bicopter_dsg_2}`). -/
noncomputable def bicopterPosStep (m T_s : ℝ) (x : Fin 2 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  bicopterPosA T_s *ᵥ x + bicopterPosB m T_s *ᵥ ![u]

@[simp, grind =]
lemma bicopterPosStep_zero (m T_s : ℝ) (x : Fin 2 → ℝ) (u : ℝ) :
    bicopterPosStep m T_s x u 0 = x 0 + T_s * x 1 + (T_s ^ 2 / (2 * m)) * u := by
  simp [bicopterPosStep, mulVec, dotProduct, Fin.sum_univ_two, bicopterPosA_apply,
    bicopterPosB_apply]

@[simp, grind =]
lemma bicopterPosStep_one (m T_s : ℝ) (x : Fin 2 → ℝ) (u : ℝ) :
    bicopterPosStep m T_s x u 1 = x 1 + (T_s / m) * u := by
  simp [bicopterPosStep, mulVec, dotProduct, Fin.sum_univ_two, bicopterPosA_apply,
    bicopterPosB_apply]

/-- One-step discrete-time update $x_{\mathrm{att}, k+1} = A_{\mathrm{att}} x_{\mathrm{att}, k}
+ B_{\mathrm{att}} \tau_k$ for the 2D attitude subsystem (`\label{eq:bicopter_dsg_3}`). -/
noncomputable def bicopterAttStep (J T_s : ℝ) (x : Fin 2 → ℝ) (τ : ℝ) : Fin 2 → ℝ :=
  bicopterPosA T_s *ᵥ x + bicopterAttB J T_s *ᵥ ![τ]

@[simp, grind =]
lemma bicopterAttStep_zero (J T_s : ℝ) (x : Fin 2 → ℝ) (τ : ℝ) :
    bicopterAttStep J T_s x τ 0 = x 0 + T_s * x 1 + (T_s ^ 2 / (2 * J)) * τ := by
  simp [bicopterAttStep, mulVec, dotProduct, Fin.sum_univ_two, bicopterPosA_apply,
    bicopterAttB_apply]

@[simp, grind =]
lemma bicopterAttStep_one (J T_s : ℝ) (x : Fin 2 → ℝ) (τ : ℝ) :
    bicopterAttStep J T_s x τ 1 = x 1 + (T_s / J) * τ := by
  simp [bicopterAttStep, mulVec, dotProduct, Fin.sum_univ_two, bicopterPosA_apply,
    bicopterAttB_apply]

/-- Anti-windup gain $\eta_{\mathrm{aw}} = 0.2$ (lines 1286, 1290, 1320 of `main.tex`). -/
def bicopterAntiWindupGain : ℝ := 0.2

/-- Integrator output selection matrix $C_{\mathrm{int}} = [1 \;\; 0]$ (lines 1286, 1290, 1320). -/
def bicopterIntegratorOutputMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![1, 0]]

@[simp, grind =]
lemma bicopterIntegratorOutputMatrix_apply (i : Fin 1) (j : Fin 2) :
    bicopterIntegratorOutputMatrix i j = (![![1, 0]] : Fin 1 → Fin 2 → ℝ) i j := by rfl

private noncomputable def bicopterAxisLqrStep (K_lqr : Matrix (Fin 1) (Fin 3) ℝ) (T_s : ℝ)
    (r r_prev : ℝ) (x x_prev : Fin 2 → ℝ) (u_prev e_int_prev : ℝ) : ℝ × ℝ :=
  let res :=
    lqrIntStep (![r, 0] - x) (![r_prev, 0] - x_prev) ![u_prev] ![e_int_prev]
      (lqrGainFromFin K_lqr) bicopterAntiWindupGain bicopterIntegratorOutputMatrix T_s
  (res.1 0, res.2 0)

private lemma bicopterAxisLqrStep_fixedPoint (K_lqr : Matrix (Fin 1) (Fin 3) ℝ) (T_s r u : ℝ) :
    bicopterAxisLqrStep K_lqr T_s r r ![r, 0] ![r, 0] u u = (u, u) := by
  dsimp only [bicopterAxisLqrStep]
  rw [sub_self, lqrIntStep_fixedPoint_of_zero_error ![u] (lqrGainFromFin K_lqr)
    bicopterAntiWindupGain bicopterIntegratorOutputMatrix T_s]
  simp

/-- Outer-loop horizontal `LQR_int` step returning $(u_{\mathrm{r}, \mathrm{h}, k},
e_{\mathrm{int}, \mathrm{h}, k})$ (line 1284 of `main.tex`). -/
noncomputable def bicopterOuterHorizStep (K_lqr_h : Matrix (Fin 1) (Fin 3) ℝ) (T_s : ℝ)
    (r_h r_h_prev : ℝ) (x_h x_h_prev : Fin 2 → ℝ) (u_h_prev e_int_h_prev : ℝ) : ℝ × ℝ :=
  bicopterAxisLqrStep K_lqr_h T_s r_h r_h_prev x_h x_h_prev u_h_prev e_int_h_prev

/-- Outer-loop vertical `LQR_int` step returning $(u_{\mathrm{r}, \mathrm{v}, k},
e_{\mathrm{int}, \mathrm{v}, k})$ (line 1288 of `main.tex`). -/
noncomputable def bicopterOuterVertStep (K_lqr_v : Matrix (Fin 1) (Fin 3) ℝ) (T_s : ℝ)
    (r_v r_v_prev : ℝ) (x_v x_v_prev : Fin 2 → ℝ) (u_v_prev e_int_v_prev : ℝ) : ℝ × ℝ :=
  bicopterAxisLqrStep K_lqr_v T_s r_v r_v_prev x_v x_v_prev u_v_prev e_int_v_prev

/-- Inner-loop attitude `LQR_int` step returning $(\tau_k, e_{\mathrm{int}, \mathrm{att}, k})$
(line 1318 of `main.tex`). -/
noncomputable def bicopterInnerAttStep (K_lqr_att : Matrix (Fin 1) (Fin 3) ℝ) (T_s : ℝ)
    (θ_r θ_r_prev : ℝ) (x_att x_att_prev : Fin 2 → ℝ) (τ_prev e_int_att_prev : ℝ) : ℝ × ℝ :=
  bicopterAxisLqrStep K_lqr_att T_s θ_r θ_r_prev x_att x_att_prev τ_prev e_int_att_prev

/-- Equilibrium fixed-point invariance of `bicopterOuterHorizStep`. -/
theorem bicopterOuterHorizStep_fixedPoint (K_lqr_h : Matrix (Fin 1) (Fin 3) ℝ) (T_s r_h u : ℝ) :
    bicopterOuterHorizStep K_lqr_h T_s r_h r_h ![r_h, 0] ![r_h, 0] u u = (u, u) :=
  bicopterAxisLqrStep_fixedPoint K_lqr_h T_s r_h u

/-- Equilibrium fixed-point invariance of `bicopterOuterVertStep`. -/
theorem bicopterOuterVertStep_fixedPoint (K_lqr_v : Matrix (Fin 1) (Fin 3) ℝ) (T_s r_v u : ℝ) :
    bicopterOuterVertStep K_lqr_v T_s r_v r_v ![r_v, 0] ![r_v, 0] u u = (u, u) :=
  bicopterAxisLqrStep_fixedPoint K_lqr_v T_s r_v u

/-- Equilibrium fixed-point invariance of `bicopterInnerAttStep`. -/
theorem bicopterInnerAttStep_fixedPoint (K_lqr_att : Matrix (Fin 1) (Fin 3) ℝ) (T_s θ_r τ : ℝ) :
    bicopterInnerAttStep K_lqr_att T_s θ_r θ_r ![θ_r, 0] ![θ_r, 0] τ τ = (τ, τ) :=
  bicopterAxisLqrStep_fixedPoint K_lqr_att T_s θ_r τ

end DecoupledDiscreteSystems

/-! ### 3. Nonlinear outer-to-inner mapping `f_map` and exact decoupling -/

section NonlinearMapping

/-- Nonlinear outer-to-inner mapping $f_{\mathrm{map}}(u_{\mathrm{h}}, u_{\mathrm{v}}) =
(\sqrt{u_{\mathrm{h}}^2 + (m g - u_{\mathrm{v}})^2},\;
\mathrm{atan2}(u_{\mathrm{h}}, m g - u_{\mathrm{v}}))$ (line 1310 of `main.tex`). -/
noncomputable def bicopterFMap (m g : ℝ) (u : Fin 2 → ℝ) : ℝ × ℝ :=
  (Real.sqrt ((u 0) ^ 2 + (m * g - u 1) ^ 2), Real.arctan2 (u 0) (m * g - u 1))

@[simp, grind =]
lemma bicopterFMap_fst (m g : ℝ) (u : Fin 2 → ℝ) :
    (bicopterFMap m g u).1 = Real.sqrt ((u 0) ^ 2 + (m * g - u 1) ^ 2) := by rfl

@[simp, grind =]
lemma bicopterFMap_snd (m g : ℝ) (u : Fin 2 → ℝ) :
    (bicopterFMap m g u).2 = Real.arctan2 (u 0) (m * g - u 1) := by rfl

/-- Total thrust $T = (f_{\mathrm{map}}(u))_1$ is always nonnegative. -/
theorem bicopterFMap_thrust_nonneg (m g : ℝ) (u : Fin 2 → ℝ) : 0 ≤ (bicopterFMap m g u).1 :=
  Real.sqrt_nonneg _

/-- Reference tilt $\theta_{\mathrm{r}} = (f_{\mathrm{map}}(u))_2$ lies in $(-\pi, \pi]$. -/
theorem bicopterFMap_tilt_mem_Ioc (m g : ℝ) (u : Fin 2 → ℝ) :
    (bicopterFMap m g u).2 ∈ Ioc (-Real.pi) Real.pi :=
  Real.arctan2_mem_Ioc _ _

/-- Horizontal trigonometric decoupling $(T / m) \sin \theta_{\mathrm{r}} = u_{\mathrm{h}} / m$. -/
theorem bicopterFMap_sin_identity (m g : ℝ) (u : Fin 2 → ℝ) :
    let p := bicopterFMap m g u
    ((p.1 / m) * Real.sin p.2 = u 0 / m) := by
  dsimp only
  rw [bicopterFMap_fst, bicopterFMap_snd, div_mul_eq_mul_div, add_comm,
    Real.norm_mul_sin_arctan2]

/-- Vertical trigonometric decoupling $-(T / m) \cos \theta_{\mathrm{r}} + g = u_{\mathrm{v}} / m$
for $m \ne 0$. -/
theorem bicopterFMap_cos_identity {m : ℝ} (hm : m ≠ 0) (g : ℝ) (u : Fin 2 → ℝ) :
    let p := bicopterFMap m g u
    (-(p.1 / m) * Real.cos p.2 + g = u 1 / m) := by
  dsimp only
  have hcos :
      Real.sqrt ((u 0) ^ 2 + (m * g - u 1) ^ 2) * Real.cos (Real.arctan2 (u 0) (m * g - u 1)) =
        m * g - u 1 := by
    rw [add_comm]
    exact Real.norm_mul_cos_arctan2 (u 0) (m * g - u 1)
  rw [bicopterFMap_fst, bicopterFMap_snd]
  calc
    -(Real.sqrt ((u 0) ^ 2 + (m * g - u 1) ^ 2) / m) *
          Real.cos (Real.arctan2 (u 0) (m * g - u 1)) + g
        = -(Real.sqrt ((u 0) ^ 2 + (m * g - u 1) ^ 2) *
            Real.cos (Real.arctan2 (u 0) (m * g - u 1))) / m + g := by ring
    _ = -(m * g - u 1) / m + g := by rw [hcos]
    _ = u 1 / m := by field_simp [hm]; ring

/-- Feedback linearization of `bicopterVectorField` when $T = (f_{\mathrm{map}}(u))_1$ and
$\theta = (f_{\mathrm{map}}(u))_2$ ($m \ne 0$). -/
theorem bicopterVectorField_decoupled_of_fMap {m : ℝ} (hm : m ≠ 0) (J g τ : ℝ) (u : Fin 2 → ℝ)
    (x : Fin 6 → ℝ) (hθ : x 4 = (bicopterFMap m g u).2) :
    bicopterVectorField m J g (bicopterFMap m g u).1 τ x =
      ![x 1, u 0 / m, x 3, u 1 / m, x 5, τ / J] := by
  ext i
  fin_cases i
  · simp
  · simpa [hθ] using bicopterFMap_sin_identity m g u
  · simp
  · simpa [hθ] using bicopterFMap_cos_identity hm g u
  · simp
  · simp

private lemma eq_of_hasDerivAt_on_Icc {a b : ℝ} (hab : a ≤ b) {f g df : ℝ → ℝ}
    (h0 : f a = g a) (hf : ∀ t ∈ Icc a b, HasDerivAt f (df t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (df t) t) {t : ℝ} (ht : t ∈ Icc a b) :
    f t = g t := by
  have hzero : ∀ s ∈ Icc a b, HasDerivWithinAt (fun r ↦ f r - g r) 0 (Icc a b) s := fun s hs ↦ by
    have hsub : HasDerivWithinAt (fun r ↦ f r - g r) (df s - df s) (Icc a b) s :=
      ((hf s hs).sub (hg s hs)).hasDerivWithinAt
    rwa [sub_self] at hsub
  have hlip : LipschitzOnWith 0 (fun r ↦ f r - g r) (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hzero (fun _ _ ↦ by simp)
  have hdist : dist (f t - g t) (f a - g a) ≤ 0 := by
    simpa using hlip.dist_le_mul t ht a ⟨le_rfl, hab⟩
  have hsub0 : f t - g t = f a - g a := dist_le_zero.mp hdist
  linarith

/-- Exact continuous-to-discrete double-integrator integration over $T_s \ge 0$: if
$\dot{p}(t) = v(t)$ and $\dot{v}(t) = u / m$ on $[t_0, t_0 + T_s]$, then
$[p(t_0 + T_s), v(t_0 + T_s)]^\top = \mathrm{bicopterPosStep}\;m\;T_s\;[p(t_0), v(t_0)]^\top\;u$. -/
theorem double_integrator_exact_step {p v : ℝ → ℝ} {m t₀ T_s u : ℝ} (hT : 0 ≤ T_s)
    (hp : ∀ t ∈ Icc t₀ (t₀ + T_s), HasDerivAt p (v t) t)
    (hv : ∀ t ∈ Icc t₀ (t₀ + T_s), HasDerivAt v (u / m) t) :
    ![p (t₀ + T_s), v (t₀ + T_s)] = bicopterPosStep m T_s ![p t₀, v t₀] u := by
  have hab : t₀ ≤ t₀ + T_s := by linarith
  let v_ref : ℝ → ℝ := fun t ↦ v t₀ + (t - t₀) * (u / m)
  have hv_ref : ∀ t : ℝ, HasDerivAt v_ref (u / m) t := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ v t₀ + (s - t₀) * (u / m))
        (0 + (1 - 0) * (u / m)) t :=
      (hasDerivAt_const t (v t₀)).add (((hasDerivAt_id t).sub (hasDerivAt_const t t₀)).mul_const _)
    simpa [v_ref] using hd
  have hv_eq : ∀ t ∈ Icc t₀ (t₀ + T_s), v t = v_ref t := fun t ht ↦
    eq_of_hasDerivAt_on_Icc hab (by simp [v_ref]) hv (fun s _ ↦ hv_ref s) ht
  let p_ref : ℝ → ℝ := fun t ↦ p t₀ + (t - t₀) * v t₀ + (t - t₀) ^ 2 / 2 * (u / m)
  have hp_ref : ∀ t : ℝ, HasDerivAt p_ref (v_ref t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ p t₀ + (s - t₀) * v t₀) (0 + (1 - 0) * v t₀) t :=
      (hasDerivAt_const t (p t₀)).add (((hasDerivAt_id t).sub (hasDerivAt_const t t₀)).mul_const _)
    have hpow : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2) (2 * (t - t₀) ^ 1 * (1 - 0)) t :=
      ((hasDerivAt_id t).sub (hasDerivAt_const t t₀)).pow 2
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2 / 2 * (u / m))
        (2 * (t - t₀) ^ 1 * (1 - 0) / 2 * (u / m)) t :=
      (hpow.div_const 2).mul_const (u / m)
    convert h1.add h2 using 1
    dsimp [v_ref]
    ring
  have hp_eq : p (t₀ + T_s) = p_ref (t₀ + T_s) :=
    eq_of_hasDerivAt_on_Icc hab (by simp [p_ref])
      (fun s hs ↦ by rw [← hv_eq s hs]; exact hp s hs) (fun s _ ↦ hp_ref s) ⟨hab, le_rfl⟩
  have hv_end : v (t₀ + T_s) = v_ref (t₀ + T_s) := hv_eq (t₀ + T_s) ⟨hab, le_rfl⟩
  ext i
  fin_cases i
  · simp [hp_eq, p_ref, bicopterPosStep_zero]; ring
  · simp [hv_end, v_ref, bicopterPosStep_one]; ring

/-- Exact decoupled sampled translational updates (`\label{eq:bicopter_dsg_1}`–
`\label{eq:bicopter_dsg_2}`) when $(T, \theta) = f_{\mathrm{map}}(u_k)$ on
$[k T_s, (k + 1) T_s]$. -/
theorem bicopter_sampled_translational_step_of_fMap {m : ℝ} (hm : m ≠ 0) {T_s : ℝ} (hT : 0 < T_s)
    (J g : ℝ) (T τ : ℝ → ℝ) (x : ℝ → Fin 6 → ℝ) (hx : IsBicopterTrajectory m J g T τ x)
    (k : ℕ) (u_k : Fin 2 → ℝ)
    (hT_hold : ∀ t ∈ Icc ((k : ℝ) * T_s) (((k + 1 : ℕ) : ℝ) * T_s),
      T t = (bicopterFMap m g u_k).1)
    (hθ_hold : ∀ t ∈ Icc ((k : ℝ) * T_s) (((k + 1 : ℕ) : ℝ) * T_s),
      x t 4 = (bicopterFMap m g u_k).2) :
    bicopterSampledHoriz T_s x (k + 1) =
        bicopterPosStep m T_s (bicopterSampledHoriz T_s x k) (u_k 0) ∧
      bicopterSampledVert T_s x (k + 1) =
        bicopterPosStep m T_s (bicopterSampledVert T_s x k) (u_k 1) := by
  have hk_end : ((k + 1 : ℕ) : ℝ) * T_s = (k : ℝ) * T_s + T_s := by push_cast; ring
  have hdec : ∀ t ∈ Icc ((k : ℝ) * T_s) ((k : ℝ) * T_s + T_s),
      bicopterVectorField m J g (T t) (τ t) (x t) =
        ![x t 1, u_k 0 / m, x t 3, u_k 1 / m, x t 5, τ t / J] := by
    intro t ht
    rw [← hk_end] at ht
    rw [hT_hold t ht, bicopterVectorField_decoupled_of_fMap hm J g (τ t) u_k (x t) (hθ_hold t ht)]
  refine ⟨?_, ?_⟩
  · have hstep := double_integrator_exact_step (p := fun t ↦ x t 0) (v := fun t ↦ x t 1)
      (m := m) (t₀ := (k : ℝ) * T_s) (T_s := T_s) (u := u_k 0) hT.le
      (fun t ht ↦ by have hd := hx t 0; rwa [hdec t ht] at hd)
      (fun t ht ↦ by have hd := hx t 1; rwa [hdec t ht] at hd)
    have hh_k : bicopterSampledHoriz T_s x k = ![x ((k : ℝ) * T_s) 0, x ((k : ℝ) * T_s) 1] := by
      ext j; fin_cases j <;> simp
    have hh_succ : bicopterSampledHoriz T_s x (k + 1) =
        ![x ((k : ℝ) * T_s + T_s) 0, x ((k : ℝ) * T_s + T_s) 1] := by
      ext j
      fin_cases j
      · simp only [Fin.zero_eta, bicopterSampledHoriz_zero, Matrix.cons_val_zero, hk_end]
      · simp only [Fin.mk_one, bicopterSampledHoriz_one, Matrix.cons_val_one,
          Matrix.cons_val_zero, hk_end]
    rw [hh_k, hh_succ]
    exact hstep
  · have hstep := double_integrator_exact_step (p := fun t ↦ x t 2) (v := fun t ↦ x t 3)
      (m := m) (t₀ := (k : ℝ) * T_s) (T_s := T_s) (u := u_k 1) hT.le
      (fun t ht ↦ by have hd := hx t 2; rwa [hdec t ht] at hd)
      (fun t ht ↦ by have hd := hx t 3; rwa [hdec t ht] at hd)
    have hv_k : bicopterSampledVert T_s x k = ![x ((k : ℝ) * T_s) 2, x ((k : ℝ) * T_s) 3] := by
      ext j; fin_cases j <;> simp
    have hv_succ : bicopterSampledVert T_s x (k + 1) =
        ![x ((k : ℝ) * T_s + T_s) 2, x ((k : ℝ) * T_s + T_s) 3] := by
      ext j
      fin_cases j
      · simp only [Fin.zero_eta, bicopterSampledVert_zero, Matrix.cons_val_zero, hk_end]
      · simp only [Fin.mk_one, bicopterSampledVert_one, Matrix.cons_val_one,
          Matrix.cons_val_zero, hk_end]
    rw [hv_k, hv_succ]
    exact hstep

/-- Exact sampled attitude update (`\label{eq:bicopter_dsg_3}`): under constant torque
$\tau(t) = \tau_k$ on $[k T_s, (k + 1) T_s]$, the sampled attitude state satisfies
$x_{\mathrm{att}, k+1} = A_{\mathrm{att}} x_{\mathrm{att}, k} + B_{\mathrm{att}} \tau_k$. -/
theorem bicopter_sampled_attitude_step {T_s : ℝ} (hT : 0 < T_s) (m J g : ℝ)
    (T τ : ℝ → ℝ) (x : ℝ → Fin 6 → ℝ) (hx : IsBicopterTrajectory m J g T τ x)
    (k : ℕ) (τ_k : ℝ)
    (hτ_hold : ∀ t ∈ Icc ((k : ℝ) * T_s) (((k + 1 : ℕ) : ℝ) * T_s), τ t = τ_k) :
    bicopterSampledAtt T_s x (k + 1) =
      bicopterAttStep J T_s (bicopterSampledAtt T_s x k) τ_k := by
  have hk_end : ((k + 1 : ℕ) : ℝ) * T_s = (k : ℝ) * T_s + T_s := by push_cast; ring
  have hstep := double_integrator_exact_step (p := fun t ↦ x t 4) (v := fun t ↦ x t 5)
    (m := J) (t₀ := (k : ℝ) * T_s) (T_s := T_s) (u := τ_k) hT.le
    (fun t _ ↦ by simpa using hx t 4)
    (fun t ht ↦ by
      rw [← hk_end] at ht
      simpa [hτ_hold t ht] using hx t 5)
  ext j
  fin_cases j
  · have h0 := congrFun hstep 0
    simp only [Fin.zero_eta, bicopterSampledAtt_zero, bicopterAttStep_zero, bicopterSampledAtt_one,
      hk_end]
    simpa [bicopterPosStep_zero] using h0
  · have h1 := congrFun hstep 1
    simp only [Fin.mk_one, bicopterSampledAtt_one, bicopterAttStep_one, hk_end]
    simpa [bicopterPosStep_one] using h1

end NonlinearMapping

/-! ### 4. Separable 2D PCBF quadratic program solver -/

section BicopterPCBF

/-- Box CBF constraint matrix $A_{\mathrm{cbf}} = \begin{bmatrix} 1 & 0 \\ -1 & 0 \\ 0 & 1 \\
0 & -1 \end{bmatrix}$ matching `main.tex` line 1400 verbatim. -/
def bicopterCbfMatrix : Matrix (Fin 4) (Fin 2) ℝ := boxPolytopeMatrix

@[simp, grind =]
lemma bicopterCbfMatrix_apply (i : Fin 4) (j : Fin 2) :
    bicopterCbfMatrix i j = boxPolytopeMatrix i j := by rfl

/-- Box CBF offset vector $b_{\mathrm{cbf}} = [-p_{\min}, p_{\max}, -v_{\min}, v_{\max}]^\top$
matching `main.tex` line 1400 verbatim. -/
def bicopterCbfRHS (p_min p_max v_min v_max : ℝ) : Fin 4 → ℝ :=
  ![-p_min, p_max, -v_min, v_max]

@[simp, grind =]
lemma bicopterCbfRHS_apply (p_min p_max v_min v_max : ℝ) (i : Fin 4) :
    bicopterCbfRHS p_min p_max v_min v_max i =
      ![-p_min, p_max, -v_min, v_max] i := by rfl

/-- Nonnegativity $A_{\mathrm{cbf}} x + b_{\mathrm{cbf}} \ge 0$ (`lines 1394–1395`) is
equivalent to $p_{\min} \le p \le p_{\max}$ and $v_{\min} \le v \le v_{\max}$. -/
theorem bicopterCbf_nonneg_iff (p_min p_max v_min v_max : ℝ) (x : Fin 2 → ℝ) :
    0 ≤ bicopterCbfMatrix *ᵥ x + bicopterCbfRHS p_min p_max v_min v_max ↔
      (p_min ≤ x 0 ∧ x 0 ≤ p_max) ∧ (v_min ≤ x 1 ∧ x 1 ≤ v_max) := by
  have hfin4 : ∀ P : Fin 4 → Prop, (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [Pi.le_def, hfin4]
  simp only [Pi.zero_apply, Pi.add_apply, bicopterCbfMatrix, boxPolytopeMatrix_mulVec,
    bicopterCbfRHS_apply]
  change (0 ≤ x 0 + -p_min ∧ 0 ≤ -x 0 + p_max ∧ 0 ≤ x 1 + -v_min ∧ 0 ≤ -x 1 + v_max) ↔ _
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hp1, hp2⟩, ⟨hv1, hv2⟩⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Single-axis PCBF scalar lower bound $L_{\mathrm{cbf}}$ induced by
`\label{eq:bicopter_cbf_f_3}`. -/
noncomputable def bicopterAxisLowerBound (m T_s γ p_min v_min : ℝ) (l_h : ℕ)
    (x : Fin 2 → ℝ) : ℝ :=
  let rhs0 := (γ - 1) * x 0 - (l_h : ℝ) * T_s * x 1 + (1 - γ) * p_min
  let rhs2 := (γ - 1) * x 1 + (1 - γ) * v_min
  max (rhs0 / ((l_h : ℝ) ^ 2 * T_s ^ 2 / (2 * m))) (rhs2 / ((l_h : ℝ) * T_s / m))

/-- Single-axis PCBF scalar upper bound $U_{\mathrm{cbf}}$ induced by
`\label{eq:bicopter_cbf_f_3}`. -/
noncomputable def bicopterAxisUpperBound (m T_s γ p_max v_max : ℝ) (l_h : ℕ)
    (x : Fin 2 → ℝ) : ℝ :=
  let rhs1 := -(γ - 1) * x 0 + (l_h : ℝ) * T_s * x 1 - (1 - γ) * p_max
  let rhs3 := -(γ - 1) * x 1 - (1 - γ) * v_max
  min (-rhs1 / ((l_h : ℝ) ^ 2 * T_s ^ 2 / (2 * m))) (-rhs3 / ((l_h : ℝ) * T_s / m))

/-- Equivalence of the 4-row single-axis PCBF inequality (`\label{eq:bicopter_cbf_f_3}`),
expressed via `pcbfFilterMatrix` and `pcbfFilterRHS`, with
$\nu \in [L_{\mathrm{cbf}}, U_{\mathrm{cbf}}]$ for $m > 0$, $T_s > 0$, and $\ell_h \ge 1$. -/
theorem bicopterAxisFeasible_iff_mem_Icc {m T_s : ℝ} (hm : 0 < m) (hT : 0 < T_s)
    {l_h : ℕ} (hl : 1 ≤ l_h) (γ p_min p_max v_min v_max : ℝ) (x : Fin 2 → ℝ) (ν : ℝ) :
    pcbfFilterRHS (bicopterPosA T_s) bicopterCbfMatrix
        (bicopterCbfRHS p_min p_max v_min v_max) l_h γ x ≤
      pcbfFilterMatrix (bicopterPosA T_s) (bicopterPosB m T_s) bicopterCbfMatrix l_h *ᵥ ![ν] ↔
      ν ∈ Icc (bicopterAxisLowerBound m T_s γ p_min v_min l_h x)
        (bicopterAxisUpperBound m T_s γ p_max v_max l_h x) := by
  have hl_pos : (0 : ℝ) < (l_h : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hl)
  have hcp : 0 < (l_h : ℝ) ^ 2 * T_s ^ 2 / (2 * m) := by positivity
  have hcv : 0 < (l_h : ℝ) * T_s / m := by positivity
  have hfin4 : ∀ P : Fin 4 → Prop, (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [pcbfFilterRHS_def, pcbfFilterMatrix_def, ← bicopterPosPredA_eq_predStateMatrix,
    ← bicopterPosPredB_eq_predInputMatrix, Pi.le_def, hfin4]
  simp only [bicopterCbfMatrix_apply, boxPolytopeMatrix_apply, bicopterPosPredB_apply,
    bicopterPosPredA_apply, bicopterCbfRHS_apply, mulVec, dotProduct,
    Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Pi.sub_apply,
    Pi.smul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, ite_true, ite_false, zero_ne_one, one_ne_zero, smul_eq_mul,
    bicopterAxisLowerBound, bicopterAxisUpperBound, mem_Icc, max_le_iff, le_min_iff,
    div_le_iff₀ hcp, div_le_iff₀ hcv, le_div_iff₀ hcp, le_div_iff₀ hcv]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · rintro ⟨⟨h0, h2⟩, ⟨h1, h3⟩⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Closed-loop box invariance for a bicopter translational axis under PCBF**: wiring
`pcbf_closedLoop_mem_cbfSafeSet` to the decoupled bicopter horizon dynamics. -/
theorem bicopter_pcbf_closedLoop_safe (m T_s : ℝ) (l_h : ℕ) {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (p_min p_max v_min v_max : ℝ) {χ₀ : Fin 2 → ℝ}
    (v : ℕ → Fin 1 → ℝ)
    (hx₀ : χ₀ ∈ polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS p_min p_max v_min v_max))
    (hfilter : ∀ j : ℕ,
      pcbfFilterRHS (bicopterPosA T_s) bicopterCbfMatrix
          (bicopterCbfRHS p_min p_max v_min v_max) l_h γ
          (Matrix.controlTrajectory (predStateMatrix (bicopterPosA T_s) l_h)
            (predInputMatrix (bicopterPosA T_s) (bicopterPosB m T_s) l_h) χ₀ v j) ≤
        pcbfFilterMatrix (bicopterPosA T_s) (bicopterPosB m T_s) bicopterCbfMatrix l_h *ᵥ v j)
    (j : ℕ) :
    Matrix.controlTrajectory (predStateMatrix (bicopterPosA T_s) l_h)
        (predInputMatrix (bicopterPosA T_s) (bicopterPosB m T_s) l_h) χ₀ v j ∈
      polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS p_min p_max v_min v_max) := by
  have hx₀' : χ₀ ∈ cbfSafeSet
      (polytopicBarrier bicopterCbfMatrix (bicopterCbfRHS p_min p_max v_min v_max)) := by
    rw [mem_cbfSafeSet_iff]
    intro i
    rw [polytopicBarrier_apply]
    exact ((bicopterCbf_nonneg_iff p_min p_max v_min v_max χ₀).mpr
      ((mem_polytopicSet_boxPolytope_iff p_min p_max v_min v_max χ₀).mp hx₀)) i
  have hmem := pcbf_closedLoop_mem_cbfSafeSet (bicopterPosA T_s) (bicopterPosB m T_s)
    bicopterCbfMatrix (bicopterCbfRHS p_min p_max v_min v_max) l_h hγ v hx₀' hfilter j
  rw [mem_cbfSafeSet_iff] at hmem
  exact (mem_polytopicSet_boxPolytope_iff p_min p_max v_min v_max _).mpr
    ((bicopterCbf_nonneg_iff p_min p_max v_min v_max _).mp fun i ↦ by
      simpa only [polytopicBarrier_apply, Pi.zero_apply, Pi.add_apply] using hmem i)

/-- Squared Euclidean distance $\lVert \nu - u_{\mathrm{r}} \rVert_2^2 =
(\nu_1 - u_{\mathrm{r}, 1})^2 + (\nu_2 - u_{\mathrm{r}, 2})^2$ (`\label{eq:bicopter_cbf_f_1}`). -/
def bicopterSqDist (u_r ν : Fin 2 → ℝ) : ℝ :=
  (ν 0 - u_r 0) ^ 2 + (ν 1 - u_r 1) ^ 2

/-- Exact agreement between `bicopterSqDist u_r ν` and `EuclideanSpace ℝ (Fin 2)` norm squared. -/
theorem bicopterSqDist_eq_norm_sq (u_r ν : Fin 2 → ℝ) :
    bicopterSqDist u_r ν = ‖WithLp.toLp 2 ν - WithLp.toLp 2 u_r‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [bicopterSqDist, Real.norm_eq_abs, sq_abs]

private lemma projIcc_sq_sub_le {L U : ℝ} (hLU : L ≤ U) (u₀ y : ℝ) (hy : y ∈ Icc L U) :
    ((projIcc L U hLU u₀ : ℝ) - u₀) ^ 2 + (y - (projIcc L U hLU u₀ : ℝ)) ^ 2 ≤
      (y - u₀) ^ 2 := by
  have hvar : 0 ≤ (y - (projIcc L U hLU u₀ : ℝ)) * ((projIcc L U hLU u₀ : ℝ) - u₀) := by
    rcases le_total u₀ L with hL | hL
    · rw [projIcc_of_le_left hLU hL]
      exact mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hL)
    · rcases le_total U u₀ with hU | hU
      · rw [projIcc_of_right_le hLU hU]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy.2) (sub_nonpos.mpr hU)
      · rw [projIcc_of_mem hLU ⟨hL, hU⟩, sub_self, mul_zero]
  have hid : (y - u₀) ^ 2 =
      ((projIcc L U hLU u₀ : ℝ) - u₀) ^ 2 + (y - (projIcc L U hLU u₀ : ℝ)) ^ 2 +
        2 * ((y - (projIcc L U hLU u₀ : ℝ)) * ((projIcc L U hLU u₀ : ℝ) - u₀)) := by ring
  linarith

/-- Closed-form global minimizer of the separable 2D PCBF least-squares problem
(`\label{eq:bicopter_cbf_f_1}`–`\label{eq:bicopter_cbf_f_3}`) via `scalarLinearProjector`. -/
noncomputable def bicopterDecoupledQP (L_h U_h L_v U_v : ℝ) (h_h : L_h ≤ U_h) (h_v : L_v ≤ U_v)
    (u_r : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![scalarLinearProjector L_h U_h h_h (u_r 0), scalarLinearProjector L_v U_v h_v (u_r 1)]

@[simp, grind =]
lemma bicopterDecoupledQP_zero (L_h U_h L_v U_v : ℝ) (h_h : L_h ≤ U_h) (h_v : L_v ≤ U_v)
    (u_r : Fin 2 → ℝ) :
    bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r 0 = (projIcc L_h U_h h_h (u_r 0) : ℝ) := by
  rw [bicopterDecoupledQP, Matrix.cons_val_zero, scalarLinearProjector_def]

@[simp, grind =]
lemma bicopterDecoupledQP_one (L_h U_h L_v U_v : ℝ) (h_h : L_h ≤ U_h) (h_v : L_v ≤ U_v)
    (u_r : Fin 2 → ℝ) :
    bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r 1 = (projIcc L_v U_v h_v (u_r 1) : ℝ) := by
  rw [bicopterDecoupledQP, Matrix.cons_val_one, Matrix.cons_val_zero, scalarLinearProjector_def]

/-- Feasibility of `bicopterDecoupledQP` in both decoupled axis intervals. -/
theorem bicopterDecoupledQP_mem (L_h U_h L_v U_v : ℝ) (h_h : L_h ≤ U_h) (h_v : L_v ≤ U_v)
    (u_r : Fin 2 → ℝ) :
    bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r 0 ∈ Icc L_h U_h ∧
      bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r 1 ∈ Icc L_v U_v :=
  ⟨scalarLinearProjector_mem_Icc L_h U_h h_h (u_r 0),
    scalarLinearProjector_mem_Icc L_v U_v h_v (u_r 1)⟩

private lemma bicopterDecoupledQP_pythagoras {L_h U_h L_v U_v : ℝ} (h_h : L_h ≤ U_h)
    (h_v : L_v ≤ U_v) (u_r ν : Fin 2 → ℝ) (hν0 : ν 0 ∈ Icc L_h U_h) (hν1 : ν 1 ∈ Icc L_v U_v) :
    bicopterSqDist u_r (bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r) +
        ((ν 0 - bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r 0) ^ 2 +
          (ν 1 - bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r 1) ^ 2) ≤
      bicopterSqDist u_r ν := by
  have h0 := projIcc_sq_sub_le h_h (u_r 0) (ν 0) hν0
  have h1 := projIcc_sq_sub_le h_v (u_r 1) (ν 1) hν1
  simp only [bicopterSqDist, bicopterDecoupledQP_zero, bicopterDecoupledQP_one]
  linarith

/-- Global optimality of `bicopterDecoupledQP` over $[L_{\mathrm{h}}, U_{\mathrm{h}}] \times
[L_{\mathrm{v}}, U_{\mathrm{v}}]$ (`\label{eq:bicopter_cbf_f_1}`). -/
theorem bicopterDecoupledQP_le {L_h U_h L_v U_v : ℝ} (h_h : L_h ≤ U_h) (h_v : L_v ≤ U_v)
    (u_r ν : Fin 2 → ℝ) (hν0 : ν 0 ∈ Icc L_h U_h) (hν1 : ν 1 ∈ Icc L_v U_v) :
    bicopterSqDist u_r (bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r) ≤
      bicopterSqDist u_r ν := by
  have hpy := bicopterDecoupledQP_pythagoras h_h h_v u_r ν hν0 hν1
  have hsq : 0 ≤ (ν 0 - bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r 0) ^ 2 +
      (ν 1 - bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r 1) ^ 2 := by positivity
  linarith

/-- **Euclidean $\ell_2$-norm optimality (`\label{eq:bicopter_cbf_f_1}`)**: `bicopterDecoupledQP`
minimizes $\lVert \nu - u_{\mathrm{r}} \rVert_2$ in `EuclideanSpace ℝ (Fin 2)` over all feasible
$\nu \in [L_{\mathrm{h}}, U_{\mathrm{h}}] \times [L_{\mathrm{v}}, U_{\mathrm{v}}]$. -/
theorem bicopterDecoupledQP_norm_le {L_h U_h L_v U_v : ℝ} (h_h : L_h ≤ U_h) (h_v : L_v ≤ U_v)
    (u_r ν : Fin 2 → ℝ) (hν0 : ν 0 ∈ Icc L_h U_h) (hν1 : ν 1 ∈ Icc L_v U_v) :
    ‖WithLp.toLp 2 (bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r) - WithLp.toLp 2 u_r‖ ≤
      ‖WithLp.toLp 2 ν - WithLp.toLp 2 u_r‖ := by
  have hsq := bicopterDecoupledQP_le h_h h_v u_r ν hν0 hν1
  rw [bicopterSqDist_eq_norm_sq, bicopterSqDist_eq_norm_sq] at hsq
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Uniqueness of the global minimizer `bicopterDecoupledQP`. -/
theorem bicopterDecoupledQP_unique {L_h U_h L_v U_v : ℝ} (h_h : L_h ≤ U_h) (h_v : L_v ≤ U_v)
    (u_r ν : Fin 2 → ℝ) (hν0 : ν 0 ∈ Icc L_h U_h) (hν1 : ν 1 ∈ Icc L_v U_v)
    (hopt : bicopterSqDist u_r ν ≤
      bicopterSqDist u_r (bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r)) :
    ν = bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r := by
  have hpy := bicopterDecoupledQP_pythagoras h_h h_v u_r ν hν0 hν1
  have hsq0 : 0 ≤ (ν 0 - bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r 0) ^ 2 := sq_nonneg _
  have hsq1 : 0 ≤ (ν 1 - bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r 1) ^ 2 := sq_nonneg _
  have hz0 : (ν 0 - bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r 0) ^ 2 = 0 := by linarith
  have hz1 : (ν 1 - bicopterDecoupledQP L_h U_h L_v U_v h_h h_v u_r 1) ^ 2 = 0 := by linarith
  ext i
  fin_cases i <;> exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by assumption))

end BicopterPCBF

/-! ### 5. Feasible and infeasible lateral flight simulation regimes -/

section BicopterSimulations

/-- Simulation sampling period $T_s = 0.005\;\mathrm{s}$ (line 1443 of `main.tex`). -/
def bicopterSimTs : ℝ := 0.005
/-- PCBF decay parameter $\gamma = 0.8$ (lines 1456, 1488 of `main.tex`). -/
def bicopterSimGamma : ℝ := 0.8
/-- Short prediction horizon pair $(\ell_{\mathrm{h}, \mathrm{h}}, \ell_{\mathrm{h}, \mathrm{v}}) =
(8, 8)$ (`\label{fig:pcbf_ex_2_v1}`, `\label{fig:pcbf_ex_2_v2}`). -/
def bicopterSimHorizonShort : ℕ × ℕ := (8, 8)
/-- Long prediction horizon pair $(\ell_{\mathrm{h}, \mathrm{h}}, \ell_{\mathrm{h}, \mathrm{v}}) =
(20, 80)$ achieving constraint satisfaction across all $k \ge 0$. -/
def bicopterSimHorizonLong : ℕ × ℕ := (20, 80)
/-- Steady-state lateral flight position reference $(r_{\mathrm{h}}, r_{\mathrm{v}}) = (2, -1)$
(lines 1454, 1486 of `main.tex`). -/
def bicopterSimRefTarget : ℝ × ℝ := (2, -1)
/-- Horizontal outer-loop LQR-integrator gain $K_{\mathrm{lqr}, \mathrm{h}}$ (line 1439). -/
def bicopterSimGainH : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0.397, 0.918, 0.032]]
/-- Vertical outer-loop LQR-integrator gain $K_{\mathrm{lqr}, \mathrm{v}}$ (line 1439). -/
def bicopterSimGainV : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![10.705, 6.3849, 1.392]]
/-- Inner-loop attitude LQR-integrator gain $K_{\mathrm{lqr}, \mathrm{att}}$ (line 1439). -/
def bicopterSimGainAtt : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![21.307, 4.182, 0.670]]

/-- Feasible-regime horizontal safe polytope $p_{\mathrm{h}} \in [-3, 3], v_{\mathrm{h}} \in
[-0.3, 0.3]$ (`\label{fig:pcbf_ex_2_v1}`, line 1454). -/
def bicopterFeasibleHorizSafeSet : Set (Fin 2 → ℝ) :=
  polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS (-3) 3 (-0.3) 0.3)
/-- Feasible-regime vertical safe polytope $p_{\mathrm{v}} \in [-3, 3], v_{\mathrm{v}} \in
[-0.4, 0.4]$ (`\label{fig:pcbf_ex_2_v1}`, line 1454). -/
def bicopterFeasibleVertSafeSet : Set (Fin 2 → ℝ) :=
  polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS (-3) 3 (-0.4) 0.4)
/-- Infeasible-regime horizontal safe polytope $p_{\mathrm{h}} \in [-1.5, 1.5], v_{\mathrm{h}} \in
[-0.3, 0.3]$ (`\label{fig:pcbf_ex_2_v2}`, line 1486). -/
def bicopterInfeasibleHorizSafeSet : Set (Fin 2 → ℝ) :=
  polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS (-1.5) 1.5 (-0.3) 0.3)
/-- Infeasible-regime vertical safe polytope $p_{\mathrm{v}} \in [-0.75, 0.75], v_{\mathrm{v}} \in
[-0.4, 0.4]$ (`\label{fig:pcbf_ex_2_v2}`, line 1486). -/
def bicopterInfeasibleVertSafeSet : Set (Fin 2 → ℝ) :=
  polytopicSet boxPolytopeMatrix (boxPolytopeUpperRHS (-0.75) 0.75 (-0.4) 0.4)

/-- Feasible lateral flight target membership: $[2, 0]^\top$ and $[-1, 0]^\top$ lie strictly
inside the feasible horizontal and vertical safe polytopes. -/
theorem bicopterFeasibleTarget_mem_safeSets :
    (![(2 : ℝ), 0] ∈ bicopterFeasibleHorizSafeSet ∧
        (-3 < (2 : ℝ) ∧ (2 : ℝ) < 3) ∧ (-0.3 < (0 : ℝ) ∧ (0 : ℝ) < 0.3)) ∧
      (![(-1 : ℝ), 0] ∈ bicopterFeasibleVertSafeSet ∧
        (-3 < (-1 : ℝ) ∧ (-1 : ℝ) < 3) ∧ (-0.4 < (0 : ℝ) ∧ (0 : ℝ) < 0.4)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [bicopterFeasibleHorizSafeSet, mem_polytopicSet_boxPolytope_iff]; norm_num
  · norm_num
  · rw [bicopterFeasibleVertSafeSet, mem_polytopicSet_boxPolytope_iff]; norm_num
  · norm_num

/-- Infeasible lateral flight target violation: neither $[2, 0]^\top$ nor $[-1, 0]^\top$
belongs to the tighter horizontal or vertical safe polytope. -/
theorem bicopterInfeasibleTarget_notMem_safeSets :
    ![(2 : ℝ), 0] ∉ bicopterInfeasibleHorizSafeSet ∧
      ![(-1 : ℝ), 0] ∉ bicopterInfeasibleVertSafeSet := by
  refine ⟨?_, ?_⟩
  · rw [bicopterInfeasibleHorizSafeSet, mem_polytopicSet_boxPolytope_iff]; norm_num
  · rw [bicopterInfeasibleVertSafeSet, mem_polytopicSet_boxPolytope_iff]; norm_num

/-- Impossibility of safe steady-state tracking in the infeasible regime: no safe state pair
$(x_{\mathrm{h}}, x_{\mathrm{v}})$ can track $(r_{\mathrm{h}}, r_{\mathrm{v}}) = (2, -1)$. -/
theorem bicopterInfeasible_no_tracking_safe_state :
    ¬ ∃ (x_h x_v : Fin 2 → ℝ),
      x_h ∈ bicopterInfeasibleHorizSafeSet ∧ x_v ∈ bicopterInfeasibleVertSafeSet ∧
        x_h 0 = bicopterSimRefTarget.1 ∧ x_v 0 = bicopterSimRefTarget.2 := by
  rintro ⟨x_h, x_v, hh, hv, hxh, hxv⟩
  rw [bicopterInfeasibleHorizSafeSet, mem_polytopicSet_boxPolytope_iff] at hh
  rw [bicopterInfeasibleVertSafeSet, mem_polytopicSet_boxPolytope_iff] at hv
  simp only [bicopterSimRefTarget] at hxh hxv
  linarith [hh.1.2, hv.1.1]

end BicopterSimulations

end Papers.arxiv_2510_01059
