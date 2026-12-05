module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis Rousseas, Haejoon Lee, Dimos V.
   Dimarogonas, Dimitra Panagou, "Feasibility Analysis and Constraint Selection in
   Optimization-Based Controllers", arXiv:2505.05502v2, https://arxiv.org/abs/2505.05502v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05502.Defs
public import Papers.arxiv_2505_05502.HybridController
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Planar CBF-CLF-QP Navigation Setup and Safety Invariance (`arXiv:2505.05502`)

Formalizes Section 5 (`main.tex`, lines 972–995) of Panagiotis
Rousseas, Haejoon Lee, Dimos V. Dimarogonas, and Dimitra Panagou, *Feasibility Analysis and
Constraint Selection in Optimization-Based Controllers*, `arXiv:2505.05502`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2505.05502».cbfZone`, `Papers.«arxiv-2505.05502».clfGoal`: circular obstacle
  avoidance barrier $h_i(x) = \|x - y_i\|_2^2 - r^2$ and goal-reaching Control Lyapunov Function
  $V(x) = \|x - x_g\|_2^2$.
- `Papers.«arxiv-2505.05502».hasFDerivAt_cbfZone`, `Papers.«arxiv-2505.05502».fderiv_cbfZone_apply`,
  `Papers.«arxiv-2505.05502».hasFDerivAt_clfGoal`, `Papers.«arxiv-2505.05502».fderiv_clfGoal_apply`:
  exact Fréchet derivatives of $h_i$ and $V$.
- `Papers.«arxiv-2505.05502».navMatrix`, `Papers.«arxiv-2505.05502».navRHS`,
  `Papers.«arxiv-2505.05502».mem_configAdmissibleSet_hardConfig_nav_iff`,
  `Papers.«arxiv-2505.05502».mem_admissibleSet_nav_iff`: combined hard (CLF + box input bounds
  $[-1, 1]^2$) and soft (static and moving circular obstacle CBF) affine input constraints.
- `Papers.«arxiv-2505.05502».nav_hard_compatible_witness`,
  `Papers.«arxiv-2505.05502».nav_all_feasible_witness`,
  `Papers.«arxiv-2505.05502».nav_conflict_jump_witness`: concrete joint witnesses for
  hard-constraint compatibility, full feasibility, and obstacle-induced infeasibility requiring
  constraint relaxation.
- `Papers.«arxiv-2505.05502».nav_static_safe_forwardInvariant`,
  `Papers.«arxiv-2505.05502».nav_static_qpController_safe_forwardInvariant`: closed-loop forward
  invariance of the multi-obstacle safe set via `ODE.isForwardInvariantOn_barrierSafeSet_of_cbf`.

## Source correspondence

- Section 5 (`main.tex`, lines 972–995): `cbfZone`, `clfGoal`, `hasFDerivAt_cbfZone`,
  `fderiv_cbfZone_apply`, `hasFDerivAt_clfGoal`, `fderiv_clfGoal_apply`, `navMatrix`, `navRHS`,
  `nav_hard_compatible_witness`, `nav_all_feasible_witness`, `nav_conflict_jump_witness`,
  `nav_static_safe_forwardInvariant`, `nav_static_qpController_safe_forwardInvariant`.
-/

public section

namespace Papers.arxiv_2505_05502

open scoped Matrix InnerProductSpace

section NavigationModel

/-- Circular obstacle avoidance barrier function $h_i(x) = \|x - y_i\|_2^2 - r^2$ (`main.tex`,
line 979). -/
noncomputable def cbfZone (r : ℝ) (y x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - y‖ ^ 2 - r ^ 2

/-- Definitional unfolding of `cbfZone`. -/
lemma cbfZone_def (r : ℝ) (y x : EuclideanSpace ℝ (Fin 2)) :
    cbfZone r y x = ‖x - y‖ ^ 2 - r ^ 2 := by
  rfl

/-- Evaluation of `cbfZone` as a sum of coordinate squares minus $r^2$. -/
theorem cbfZone_eq_sum (r : ℝ) (y x : EuclideanSpace ℝ (Fin 2)) :
    cbfZone r y x = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 - r ^ 2 := by
  rw [cbfZone_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- Goal-reaching Control Lyapunov Function $V(x) = \|x - x_g\|_2^2$ (`main.tex`, line 981). -/
noncomputable def clfGoal (x_g x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - x_g‖ ^ 2

/-- Definitional unfolding of `clfGoal`. -/
lemma clfGoal_def (x_g x : EuclideanSpace ℝ (Fin 2)) :
    clfGoal x_g x = ‖x - x_g‖ ^ 2 := by
  rfl

/-- `clfGoal` equals `cbfZone 0`. -/
theorem clfGoal_eq_cbfZone_zero (x_g x : EuclideanSpace ℝ (Fin 2)) :
    clfGoal x_g x = cbfZone 0 x_g x := by
  simp [clfGoal_def, cbfZone_def]

/-- Exact Fréchet derivative of `cbfZone r y` at `x`. -/
theorem hasFDerivAt_cbfZone (r : ℝ) (y x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (cbfZone r y) (2 • innerSL ℝ (x - y)) x := by
  have hfun : cbfZone r y = fun z ↦ ‖z - y‖ ^ 2 - r ^ 2 := funext (cbfZone_def r y)
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z - y‖ ^ 2)
      (2 • (innerSL ℝ (x - y)).comp (ContinuousLinearMap.id ℝ _)) x :=
    ((hasFDerivAt_id x).sub_const y).norm_sq
  rw [hfun]
  simpa using hsq.sub_const (r ^ 2)

/-- `cbfZone r y` is everywhere differentiable. -/
theorem differentiableAt_cbfZone (r : ℝ) (y x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (cbfZone r y) x :=
  (hasFDerivAt_cbfZone r y x).differentiableAt

/-- Directional Fréchet derivative identity `fderiv ℝ (cbfZone r y) x dx = 2 * ⟪x - y, dx⟫_ℝ`. -/
theorem fderiv_cbfZone_apply (r : ℝ) (y x dx : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (cbfZone r y) x dx = 2 * ⟪x - y, dx⟫_ℝ := by
  rw [(hasFDerivAt_cbfZone r y x).fderiv]
  simp [inner_sub_left]

/-- Exact Fréchet derivative of `clfGoal x_g` at `x`. -/
theorem hasFDerivAt_clfGoal (x_g x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (clfGoal x_g) (2 • innerSL ℝ (x - x_g)) x := by
  have hfun : clfGoal x_g = cbfZone 0 x_g := funext (clfGoal_eq_cbfZone_zero x_g)
  rw [hfun]
  exact hasFDerivAt_cbfZone 0 x_g x

/-- `clfGoal x_g` is everywhere differentiable. -/
theorem differentiableAt_clfGoal (x_g x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (clfGoal x_g) x :=
  (hasFDerivAt_clfGoal x_g x).differentiableAt

/-- Directional Fréchet derivative identity `fderiv ℝ (clfGoal x_g) x dx = 2 * ⟪x - x_g, dx⟫_ℝ`. -/
theorem fderiv_clfGoal_apply (x_g x dx : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (clfGoal x_g) x dx = 2 * ⟪x - x_g, dx⟫_ℝ := by
  have hfun : clfGoal x_g = cbfZone 0 x_g := funext (clfGoal_eq_cbfZone_zero x_g)
  rw [hfun]
  exact fderiv_cbfZone_apply 0 x_g x dx

/-- Navigation constraint matrix (`main.tex`, lines 985–994) combining 5 hard constraints
(index 0: CLF decay; indices 1–4: input box bounds $u \in [-1, 1]^2$) and `n_obs` soft
obstacle CBF constraints (indices `5 .. n_obs + 4`). -/
noncomputable def navMatrix {n_obs : ℕ} (y : Fin n_obs → EuclideanSpace ℝ (Fin 2))
    (x_g x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin (n_obs + 5)) ℝ :=
  Matrix.of fun (k : Fin 2) (i : Fin (n_obs + 5)) ↦
    if hi : (i : ℕ) < 5 then
      if (i : ℕ) = 0 then 2 * (x.ofLp k - x_g.ofLp k)
      else if (i : ℕ) = 1 then (if k = 0 then 1 else 0)
      else if (i : ℕ) = 2 then (if k = 1 then 1 else 0)
      else if (i : ℕ) = 3 then (if k = 0 then -1 else 0)
      else (if k = 1 then -1 else 0)
    else
      -2 * (x.ofLp k - (y ⟨(i : ℕ) - 5, by omega⟩).ofLp k)

/-- Definitional unfolding of `navMatrix`. -/
lemma navMatrix_def {n_obs : ℕ} (y : Fin n_obs → EuclideanSpace ℝ (Fin 2))
    (x_g x : EuclideanSpace ℝ (Fin 2)) :
    navMatrix y x_g x = Matrix.of fun (k : Fin 2) (i : Fin (n_obs + 5)) ↦
      if hi : (i : ℕ) < 5 then
        if (i : ℕ) = 0 then 2 * (x.ofLp k - x_g.ofLp k)
        else if (i : ℕ) = 1 then (if k = 0 then 1 else 0)
        else if (i : ℕ) = 2 then (if k = 1 then 1 else 0)
        else if (i : ℕ) = 3 then (if k = 0 then -1 else 0)
        else (if k = 1 then -1 else 0)
      else
        -2 * (x.ofLp k - (y ⟨(i : ℕ) - 5, by omega⟩).ofLp k) := by rfl

/-- Navigation constraint right-hand side vector (`main.tex`, lines 985–994) corresponding to
`navMatrix`. -/
noncomputable def navRHS {n_obs : ℕ} (r : ℝ) (y v : Fin n_obs → EuclideanSpace ℝ (Fin 2))
    (α_obs : Fin n_obs → ℝ → ℝ) (x_g : EuclideanSpace ℝ (Fin 2)) (α_clf : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Fin (n_obs + 5) → ℝ :=
  fun i : Fin (n_obs + 5) ↦
    if hi : (i : ℕ) < 5 then
      if (i : ℕ) = 0 then -α_clf (clfGoal x_g x) else 1
    else
      let j : Fin n_obs := ⟨(i : ℕ) - 5, by omega⟩;
      α_obs j (cbfZone r (y j) x) - 2 * ⟪x - y j, v j⟫_ℝ

/-- Definitional unfolding of `navRHS`. -/
lemma navRHS_def {n_obs : ℕ} (r : ℝ) (y v : Fin n_obs → EuclideanSpace ℝ (Fin 2))
    (α_obs : Fin n_obs → ℝ → ℝ) (x_g : EuclideanSpace ℝ (Fin 2)) (α_clf : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    navRHS r y v α_obs x_g α_clf x = fun i : Fin (n_obs + 5) ↦
      if hi : (i : ℕ) < 5 then
        if (i : ℕ) = 0 then -α_clf (clfGoal x_g x) else 1
      else
        let j : Fin n_obs := ⟨(i : ℕ) - 5, by omega⟩;
        α_obs j (cbfZone r (y j) x) - 2 * ⟪x - y j, v j⟫_ℝ := by rfl

private lemma navMatrix_transpose_mulVec_zero {n_obs : ℕ}
    (y : Fin n_obs → EuclideanSpace ℝ (Fin 2)) (x_g x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 2 → ℝ) :
    ((navMatrix y x_g x)ᵀ *ᵥ u) ⟨0, by omega⟩ = 2 * ⟪x - x_g, WithLp.toLp 2 u⟫_ℝ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, navMatrix_def, Matrix.of_apply,
    Fin.sum_univ_two, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  norm_num
  ring

private lemma navMatrix_transpose_mulVec_box {n_obs : ℕ}
    (y : Fin n_obs → EuclideanSpace ℝ (Fin 2)) (x_g x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 2 → ℝ) :
    ((navMatrix y x_g x)ᵀ *ᵥ u) ⟨1, by omega⟩ = u 0 ∧
      ((navMatrix y x_g x)ᵀ *ᵥ u) ⟨2, by omega⟩ = u 1 ∧
      ((navMatrix y x_g x)ᵀ *ᵥ u) ⟨3, by omega⟩ = -u 0 ∧
      ((navMatrix y x_g x)ᵀ *ᵥ u) ⟨4, by omega⟩ = -u 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, navMatrix_def, Matrix.of_apply,
        Fin.sum_univ_two]
      norm_num

private lemma navMatrix_transpose_mulVec_obs {n_obs : ℕ}
    (y : Fin n_obs → EuclideanSpace ℝ (Fin 2)) (x_g x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 2 → ℝ) (j : Fin n_obs) :
    ((navMatrix y x_g x)ᵀ *ᵥ u) ⟨(j : ℕ) + 5, by omega⟩ =
      -2 * ⟪x - y j, WithLp.toLp 2 u⟫_ℝ := by
  have hnot : ¬ ((j : ℕ) + 5 < 5) := by omega
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, navMatrix_def, Matrix.of_apply,
    Fin.sum_univ_two, hnot, ↓reduceDIte]
  have hj : (⟨((⟨(j : ℕ) + 5, by omega⟩ : Fin (n_obs + 5)) : ℕ) - 5, by omega⟩ : Fin n_obs) =
      j := by ext; simp
  simp only [hj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    Fin.sum_univ_two]
  ring

/-- Characterization of hard-constraint admissibility for the navigation CBF-CLF-QP:
box input bounds $u \in [-1, 1]^2$ and CLF decrease
$2 \langle x - x_g, u \rangle \le -\alpha_{\mathrm{clf}}(V(x))$. -/
theorem mem_configAdmissibleSet_hardConfig_nav_iff {n_obs : ℕ} {r : ℝ}
    {y v : Fin n_obs → EuclideanSpace ℝ (Fin 2)} {α_obs : Fin n_obs → ℝ → ℝ}
    {x_g : EuclideanSpace ℝ (Fin 2)} {α_clf : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {u : Fin 2 → ℝ} :
    u ∈ configAdmissibleSet (navMatrix y x_g x) (navRHS r y v α_obs x_g α_clf x)
      (hardConfig (n_obs + 5) 5) ↔
      (∀ k : Fin 2, |u k| ≤ 1) ∧ 2 * ⟪x - x_g, WithLp.toLp 2 u⟫_ℝ ≤ -α_clf (clfGoal x_g x) := by
  rw [mem_configAdmissibleSet_iff_of_isConfig (isConfig_hardConfig (n_obs + 5) 5)]
  have hbox := navMatrix_transpose_mulVec_box y x_g x u
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩ (hardConfig_apply_of_lt (i := ⟨0, by omega⟩) (by simp))
    have h1 := h ⟨1, by omega⟩ (hardConfig_apply_of_lt (i := ⟨1, by omega⟩) (by simp))
    have h2 := h ⟨2, by omega⟩ (hardConfig_apply_of_lt (i := ⟨2, by omega⟩) (by simp))
    have h3 := h ⟨3, by omega⟩ (hardConfig_apply_of_lt (i := ⟨3, by omega⟩) (by simp))
    have h4 := h ⟨4, by omega⟩ (hardConfig_apply_of_lt (i := ⟨4, by omega⟩) (by simp))
    rw [navMatrix_transpose_mulVec_zero, navRHS_def] at h0
    rw [hbox.1, navRHS_def] at h1
    rw [hbox.2.1, navRHS_def] at h2
    rw [hbox.2.2.1, navRHS_def] at h3
    rw [hbox.2.2.2, navRHS_def] at h4
    norm_num at h0 h1 h2 h3 h4
    exact ⟨Fin.forall_fin_two.2 ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩, h0⟩
  · rintro ⟨hk, hclf⟩ ⟨idx, hidx⟩ hi
    have hilt : idx < 5 := by
      by_contra hge
      rw [hardConfig_apply_of_ge (not_lt.mp hge)] at hi
      norm_num at hi
    have hk0 := abs_le.mp (hk 0)
    have hk1 := abs_le.mp (hk 1)
    interval_cases idx
    · rw [navMatrix_transpose_mulVec_zero, navRHS_def]; norm_num; exact hclf
    · rw [hbox.1, navRHS_def]; norm_num; exact hk0.2
    · rw [hbox.2.1, navRHS_def]; norm_num; exact hk1.2
    · rw [hbox.2.2.1, navRHS_def]; norm_num; linarith [hk0.1]
    · rw [hbox.2.2.2, navRHS_def]; norm_num; linarith [hk1.1]

/-- Characterization of full admissibility (`admissibleSet`) for the navigation CBF-CLF-QP. -/
theorem mem_admissibleSet_nav_iff {n_obs : ℕ} {r : ℝ}
    {y v : Fin n_obs → EuclideanSpace ℝ (Fin 2)} {α_obs : Fin n_obs → ℝ → ℝ}
    {x_g : EuclideanSpace ℝ (Fin 2)} {α_clf : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    {u : Fin 2 → ℝ} :
    u ∈ admissibleSet (navMatrix y x_g x) (navRHS r y v α_obs x_g α_clf x) ↔
      (∀ k : Fin 2, |u k| ≤ 1) ∧
        2 * ⟪x - x_g, WithLp.toLp 2 u⟫_ℝ ≤ -α_clf (clfGoal x_g x) ∧
        ∀ j : Fin n_obs, -2 * ⟪x - y j, WithLp.toLp 2 u⟫_ℝ ≤
          α_obs j (cbfZone r (y j) x) - 2 * ⟪x - y j, v j⟫_ℝ := by
  rw [← configAdmissibleSet_ones, mem_configAdmissibleSet_iff_of_isConfig isConfig_ones]
  have hhard_iff := mem_configAdmissibleSet_hardConfig_nav_iff (n_obs := n_obs) (r := r)
    (y := y) (v := v) (α_obs := α_obs) (x_g := x_g) (α_clf := α_clf) (x := x) (u := u)
  rw [mem_configAdmissibleSet_iff_of_isConfig (isConfig_hardConfig (n_obs + 5) 5)] at hhard_iff
  constructor
  · intro h
    have h1 := hhard_iff.mp fun i _ ↦ h i rfl
    refine ⟨h1.1, h1.2, fun j ↦ ?_⟩
    have hj := h ⟨(j : ℕ) + 5, by omega⟩ rfl
    have hnot : ¬ ((j : ℕ) + 5 < 5) := by omega
    rw [navMatrix_transpose_mulVec_obs, navRHS_def] at hj
    simp only [hnot, ↓reduceDIte] at hj
    have hj_eq : (⟨((⟨(j : ℕ) + 5, by omega⟩ : Fin (n_obs + 5)) : ℕ) - 5, by omega⟩ :
        Fin n_obs) = j := by ext; simp
    simpa [hj_eq] using hj
  · rintro ⟨hk, hclf, hobs⟩ i _
    by_cases hilt : (i : ℕ) < 5
    · exact hhard_iff.mpr ⟨hk, hclf⟩ i (hardConfig_apply_of_lt hilt)
    · let j : Fin n_obs := ⟨(i : ℕ) - 5, by omega⟩
      have hi_eq : i = ⟨(j : ℕ) + 5, by omega⟩ := by ext; dsimp [j]; omega
      have hnot : ¬ ((j : ℕ) + 5 < 5) := by omega
      rw [hi_eq, navMatrix_transpose_mulVec_obs, navRHS_def]
      simp only [hnot, ↓reduceDIte]
      have hj_eq : (⟨((⟨(j : ℕ) + 5, by omega⟩ : Fin (n_obs + 5)) : ℕ) - 5, by omega⟩ :
          Fin n_obs) = j := by ext; simp
      simpa [hj_eq] using hobs j

/-- **Concrete hard-constraint compatibility witness (`nav_hard_compatible_witness`)**: for any
`n_obs`, `r`, `y`, `v`, `α_obs`, at `x_g = 0`, `x = WithLp.toLp 2 ![1, 0]`, `α_clf = (1 / 2) * ·`,
the input `u = ![-1, 0]` simultaneously satisfies $u \in [-1, 1]^2$ and the CLF decrease condition,
establishing `HardConstraintsCompatible (navMatrix y 0 x) (navRHS r y v α_obs 0 α_clf x) 5`. -/
theorem nav_hard_compatible_witness (n_obs : ℕ) (r : ℝ)
    (y v : Fin n_obs → EuclideanSpace ℝ (Fin 2)) (α_obs : Fin n_obs → ℝ → ℝ) :
    let x_g : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let α_clf : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s
    let u : Fin 2 → ℝ := ![-1, 0]
    (∀ k : Fin 2, |u k| ≤ 1) ∧
      2 * ⟪x - x_g, WithLp.toLp 2 u⟫_ℝ ≤ -α_clf (clfGoal x_g x) ∧
      HardConstraintsCompatible (navMatrix y x_g x) (navRHS r y v α_obs x_g α_clf x) 5 := by
  intro x_g x α_clf u
  have hbox : ∀ k : Fin 2, |u k| ≤ 1 := fun k ↦ by fin_cases k <;> norm_num [u]
  have hinner : ⟪x - x_g, WithLp.toLp 2 u⟫_ℝ = -1 := by
    simp [x, x_g, u, PiLp.inner_apply, Fin.sum_univ_two]
  have hV : clfGoal x_g x = 1 := by
    rw [clfGoal_eq_cbfZone_zero, cbfZone_eq_sum]
    simp [x, x_g]
  have hclf : 2 * ⟪x - x_g, WithLp.toLp 2 u⟫_ℝ ≤ -α_clf (clfGoal x_g x) := by
    rw [hinner, hV]
    norm_num [α_clf]
  refine ⟨hbox, hclf, isFeasibleConfig_iff.mpr ⟨isConfig_hardConfig (n_obs + 5) 5, u, ?_⟩⟩
  exact mem_configAdmissibleSet_hardConfig_nav_iff.mpr ⟨hbox, hclf⟩

/-- Concrete joint full-feasibility witness (`n_obs = 1`, `r = 3 / 2`, static obstacle at
`(0, 3)`): `u = ![-1, 0]` satisfies all hard and soft constraints simultaneously outside the
obstacle disk. -/
theorem nav_all_feasible_witness :
    let r : ℝ := 3 / 2
    let y : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 3]
    let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := 0
    let α_obs : Fin 1 → ℝ → ℝ := fun _ s ↦ s
    let x_g : EuclideanSpace ℝ (Fin 2) := 0
    let α_clf : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    0 < cbfZone r (y 0) x ∧
      ![-1, 0] ∈ admissibleSet (navMatrix y x_g x) (navRHS r y v α_obs x_g α_clf x) ∧
      IsFeasibleConfig (navMatrix y x_g x) (navRHS r y v α_obs x_g α_clf x) (fun _ ↦ 1) := by
  intro r y v α_obs x_g α_clf x
  have hzone : cbfZone r (y 0) x = 31 / 4 := by
    rw [cbfZone_eq_sum]; simp [r, y, x]; norm_num
  have hhard := nav_hard_compatible_witness 1 r y v α_obs
  dsimp only at hhard
  have hadm : ![-1, 0] ∈ admissibleSet (navMatrix y x_g x) (navRHS r y v α_obs x_g α_clf x) := by
    rw [mem_admissibleSet_nav_iff]
    refine ⟨hhard.1, hhard.2.1, fun j ↦ ?_⟩
    fin_cases j
    have hinner : ⟪x - y 0, WithLp.toLp 2 ![-1, 0]⟫_ℝ = -1 := by
      simp [x, y, PiLp.inner_apply, Fin.sum_univ_two]
    rw [hinner, hzone]
    simp [v, α_obs]
    norm_num
  refine ⟨by linarith, hadm, isFeasibleConfig_iff.mpr ⟨isConfig_ones, ?_⟩⟩
  rw [configAdmissibleSet_ones]
  exact ⟨![-1, 0], hadm⟩

/-- Concrete conflict-and-jump witness (`n_obs = 1`, `r = 3 / 2`, obstacle at `(-1, 0)` between
robot `(1, 0)` and goal `(0, 0)`): the robot lies safely outside the obstacle, hard constraints
remain compatible, yet enforcing all constraints (`P = 1`) is infeasible. -/
theorem nav_conflict_jump_witness :
    let r : ℝ := 3 / 2
    let y : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![-1, 0]
    let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := 0
    let α_obs : Fin 1 → ℝ → ℝ := fun _ s ↦ (1 / 2 : ℝ) * s
    let x_g : EuclideanSpace ℝ (Fin 2) := 0
    let α_clf : ℝ → ℝ := fun s ↦ 2 * s
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    0 < cbfZone r (y 0) x ∧
      HardConstraintsCompatible (navMatrix y x_g x) (navRHS r y v α_obs x_g α_clf x) 5 ∧
      ¬ IsFeasibleConfig (navMatrix y x_g x) (navRHS r y v α_obs x_g α_clf x) (fun _ ↦ 1) := by
  intro r y v α_obs x_g α_clf x
  have hzone : cbfZone r (y 0) x = 7 / 4 := by
    rw [cbfZone_eq_sum]; simp [r, y, x]; norm_num
  have hV : clfGoal x_g x = 1 := by
    rw [clfGoal_eq_cbfZone_zero, cbfZone_eq_sum]; simp [x, x_g]
  have hhard :
      HardConstraintsCompatible (navMatrix y x_g x) (navRHS r y v α_obs x_g α_clf x) 5 := by
    refine isFeasibleConfig_iff.mpr ⟨isConfig_hardConfig 6 5, ![-1, 0], ?_⟩
    rw [mem_configAdmissibleSet_hardConfig_nav_iff]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩
    have hinner : ⟪x - x_g, WithLp.toLp 2 ![-1, 0]⟫_ℝ = -1 := by
      simp [x, x_g, PiLp.inner_apply, Fin.sum_univ_two]
    rw [hinner, hV]
    norm_num [α_clf]
  refine ⟨by linarith, hhard, ?_⟩
  rintro ⟨_, u, hu⟩
  rw [configAdmissibleSet_ones, mem_admissibleSet_nav_iff] at hu
  rcases hu with ⟨_, hclf, hobs⟩
  have hinner_clf : ⟪x - x_g, WithLp.toLp 2 u⟫_ℝ = u 0 := by
    simp [x, x_g, PiLp.inner_apply, Fin.sum_univ_two]
  have hinner_obs : ⟪x - y 0, WithLp.toLp 2 u⟫_ℝ = 2 * u 0 := by
    simp [x, y, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hobs0 := hobs 0
  rw [hinner_clf, hV] at hclf
  rw [hinner_obs, hzone] at hobs0
  simp only [v, Pi.zero_apply, inner_zero_right, mul_zero, sub_zero, α_obs] at hobs0
  dsimp [α_clf] at hclf
  linarith

private lemma controlAffineField_single_fin2 (u : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ODE.controlAffineField (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      (fun ℓ _ ↦ EuclideanSpace.single ℓ (1 : ℝ)) u x = WithLp.toLp 2 u := by
  rw [ODE.controlAffineField_apply, zero_add, Fin.sum_univ_two]
  ext k
  fin_cases k <;> simp

/-- Static-obstacle safety forward invariance (`ODE.isForwardInvariantOn_barrierSafeSet_of_cbf`):
under linear obstacle CBF rate `0 < α` (`v = 0`), any feedback controller `k : E → Fin 2 → ℝ`
staying inside `admissibleSet (navMatrix y x_g x) (navRHS r y 0 (fun _ s ↦ α * s) x_g α_clf x)`
on `X` renders the multi-obstacle safe set `{x | ∀ i, 0 ≤ cbfZone r (y i) x}` forward invariant
for the closed-loop integrator dynamics $\dot{x} = k(x)$ on `X`. -/
theorem nav_static_safe_forwardInvariant {n_obs : ℕ} {r α : ℝ} (hα : 0 < α)
    (y : Fin n_obs → EuclideanSpace ℝ (Fin 2)) (x_g : EuclideanSpace ℝ (Fin 2))
    (α_clf : ℝ → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2)))
    (k : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
    (hk : ∀ x ∈ X, k x ∈ admissibleSet (navMatrix y x_g x)
      (navRHS r y 0 (fun _ s ↦ α * s) x_g α_clf x)) :
    ODE.IsForwardInvariantOn (fun x ↦ WithLp.toLp 2 (k x)) X
      {x | ∀ i : Fin n_obs, 0 ≤ cbfZone r (y i) x} := by
  let F₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let B : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun ℓ _ ↦ EuclideanSpace.single ℓ (1 : ℝ)
  let g : Fin n_obs → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ -cbfZone r (y i) x
  let h : Empty → EuclideanSpace ℝ (Fin 2) → ℝ := Empty.elim
  let U : Set (Fin 2 → ℝ) := {u | ∀ ℓ : Fin 2, |u ℓ| ≤ 1}
  have hsafe : ODE.barrierSafeSet g h = {x | ∀ i : Fin n_obs, 0 ≤ cbfZone r (y i) x} := by
    ext x
    rw [ODE.mem_barrierSafeSet_iff]
    simp only [g, neg_nonpos, Set.mem_ofPred_eq]
    exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, fun j ↦ j.elim⟩⟩
  have hk_cbf : ∀ x ∈ X, k x ∈ ODE.cbfInputSet F₀ B g h α U x := by
    intro x hx
    have hmem := mem_admissibleSet_nav_iff.mp (hk x hx)
    rw [ODE.mem_cbfInputSet_iff]
    refine ⟨hmem.1, fun i ↦ ?_, fun j ↦ j.elim⟩
    rw [controlAffineField_single_fin2]
    have hderiv : HasFDerivAt (g i) (-(2 • innerSL ℝ (x - y i))) x :=
      (hasFDerivAt_cbfZone r (y i) x).neg
    have hfderiv : fderiv ℝ (g i) x (WithLp.toLp 2 (k x)) =
        -(2 * ⟪x - y i, WithLp.toLp 2 (k x)⟫_ℝ) := by
      rw [hderiv.fderiv]
      simp [inner_sub_left]
    rw [hfderiv]
    have hi := hmem.2.2 i
    simp only [Pi.zero_apply, inner_zero_right, mul_zero, sub_zero] at hi
    dsimp [g]
    linarith
  have hvcbf : ODE.IsVectorControlBarrier F₀ B g h α U X :=
    ⟨hα, fun x _ ↦ ⟨fun i ↦ (differentiableAt_cbfZone r (y i) x).neg, fun j ↦ j.elim⟩,
      fun x hx ↦ ⟨k x, hk_cbf x hx⟩⟩
  have hinv := ODE.isForwardInvariantOn_barrierSafeSet_of_cbf hvcbf hk_cbf
  simpa only [hsafe, F₀, B, controlAffineField_single_fin2] using hinv

/-- Specialization of `nav_static_safe_forwardInvariant` to `qpController`: when `P = 1` is
feasible on `X`, the closed-loop QP controller preserves obstacle avoidance on `X`. -/
theorem nav_static_qpController_safe_forwardInvariant {n_obs : ℕ} {r α : ℝ} (hα : 0 < α)
    (y : Fin n_obs → EuclideanSpace ℝ (Fin 2)) (x_g : EuclideanSpace ℝ (Fin 2))
    (α_clf : ℝ → ℝ) (uRef : Fin 2 → ℝ) (X : Set (EuclideanSpace ℝ (Fin 2)))
    (hfeas : ∀ x ∈ X, IsFeasibleConfig (navMatrix y x_g x)
      (navRHS r y 0 (fun _ s ↦ α * s) x_g α_clf x) (fun _ ↦ 1)) :
    let A := fun (z : Fin 2 → ℝ) (_ : ℝ) ↦ navMatrix y x_g (WithLp.toLp 2 z)
    let B := fun (z : Fin 2 → ℝ) (_ : ℝ) ↦
      navRHS r y 0 (fun _ s ↦ α * s) x_g α_clf (WithLp.toLp 2 z)
    ODE.IsForwardInvariantOn
      (fun x ↦ WithLp.toLp 2 (qpController A B uRef (fun _ ↦ 1) x.ofLp 0)) X
      {x | ∀ i : Fin n_obs, 0 ≤ cbfZone r (y i) x} := by
  intro A B
  refine nav_static_safe_forwardInvariant hα y x_g α_clf X
    (fun x ↦ qpController A B uRef (fun _ ↦ 1) x.ofLp 0) fun x hx ↦ ?_
  rw [← configAdmissibleSet_ones]
  have hfx : IsFeasibleConfig (A x.ofLp 0) (B x.ofLp 0) (fun _ ↦ 1) := by
    simpa [A, B] using hfeas x hx
  simpa [A, B] using qpController_mem_configAdmissibleSet hfx

end NavigationModel

end Papers.arxiv_2505_05502
