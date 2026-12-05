/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugur G. Abdulla, Jose H. Rodrigues, "Cancer
   Detection via Electrical Impedance Tomography and Optimal Control of Elliptic PDEs",
   arXiv:2509.02050, https://arxiv.org/abs/2509.02050. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02050.OptimalControl

/-!
# Gradient Projection Method (GPM) Updates, Projections, and Barzilai–Borwein Steps

Formalizes the Gradient Projection Method (GPM) stopping criterion, pointwise conductivity box
projection onto `[μ, R]`, orthogonal projection onto the grounded electrode-voltage hyperplane
`W = {U ∈ ℝᵐ | ∑ l, U_l = 0}`, Fréchet gradient descent and projection steps, and Barzilai–Borwein
adaptive learning rates from Section 2.2 and Section 3 of `arXiv:2509.02050`
(`main.tex`).

## Main declarations

* `Papers.arxiv_2509_02050.gpmRelError`, `Papers.arxiv_2509_02050.gpmStoppingCriterion`:
  combined relative-error termination functional (`\eqref{rel_err}`) across objective value,
  boundary electrode voltage, and `L²(Q)` conductivity, with nonnegativity and zero-step vanishing.
* `Papers.arxiv_2509_02050.boxProject`, `Papers.arxiv_2509_02050.boxProject_variational_ineq`:
  pointwise projection onto `[μ, R]`, piecewise characterizations, idempotence, and nearest-point
  variational inequality.
* `Papers.arxiv_2509_02050.groundingProject`,
  `Papers.arxiv_2509_02050.inner_sub_groundingProject_eq_zero`,
  `Papers.arxiv_2509_02050.norm_sub_groundingProject_le`: orthogonal projection onto the grounded
  voltage hyperplane `W` and Euclidean best-approximation optimality.
* `Papers.arxiv_2509_02050.gpmStepGradSigma`, `Papers.arxiv_2509_02050.gpmStepGradU`,
  `Papers.arxiv_2509_02050.gpmRawUpdateSigma`, `Papers.arxiv_2509_02050.gpmRawUpdateU`,
  `Papers.arxiv_2509_02050.gpmProjectSigma`, `Papers.arxiv_2509_02050.gpmProjectU`:
  Fréchet gradient components (`\eqref{grad_A}`–`\eqref{grad_U}`), raw gradient descent steps, and
  projected GPM iterates preserving `[μ, R]` and `W`.
* `Papers.arxiv_2509_02050.barzilaiBorweinU`, `Papers.arxiv_2509_02050.barzilaiBorweinSigma`:
  symmetric Barzilai–Borwein learning-rate averages for electrode voltages and conductivities, with
  nonnegativity, strict positivity, and positive-scaling invariance.

## Source correspondence

* `main.tex` lines 163–165, 181–193, 196–255, 304–318;
  `gpmStepGradU` uses the complete Fréchet gradient `\eqref{grad_U}` from line 184 (the Step 6
  discrepancy at line 238 is documented in `README.md` Formalization Notes and `Errata.lean`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2509_02050

/-! ### 1. Relative Error Stopping Criterion (`\eqref{rel_err}`) -/

section StoppingCriterion

variable {n m : ℕ} (D : ElectrodeDomain n m)

/-- Combined relative-error functional (`\eqref{rel_err}`) comparing consecutive GPM iterates
`(K_prev, U_prev, σ_prev)` and `(K_curr, U_curr, σ_curr)` in scalar cost, Euclidean voltage norm,
and `L²(Q)` conductivity norm. -/
def gpmRelError (K_prev K_curr : ℝ) (U_prev U_curr : EuclideanSpace ℝ (Fin m))
    (σ_prev σ_curr : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) : ℝ :=
  max (|K_curr - K_prev| / |K_prev|)
    (max (‖U_curr - U_prev‖ / ‖U_prev‖) (‖σ_curr - σ_prev‖ / ‖σ_prev‖))

/-- Definitional unfolding of `gpmRelError`. -/
theorem gpmRelError_def (K_prev K_curr : ℝ) (U_prev U_curr : EuclideanSpace ℝ (Fin m))
    (σ_prev σ_curr : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :
    gpmRelError D K_prev K_curr U_prev U_curr σ_prev σ_curr =
      max (|K_curr - K_prev| / |K_prev|)
        (max (‖U_curr - U_prev‖ / ‖U_prev‖) (‖σ_curr - σ_prev‖ / ‖σ_prev‖)) := by rfl

/-- GPM relative-error termination predicate (`\eqref{rel_err}`): `gpmRelError ... < ε`. -/
def gpmStoppingCriterion (K_prev K_curr : ℝ) (U_prev U_curr : EuclideanSpace ℝ (Fin m))
    (σ_prev σ_curr : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (ε : ℝ) : Prop :=
  gpmRelError D K_prev K_curr U_prev U_curr σ_prev σ_curr < ε

/-- Definitional unfolding of `gpmStoppingCriterion`. -/
theorem gpmStoppingCriterion_def (K_prev K_curr : ℝ) (U_prev U_curr : EuclideanSpace ℝ (Fin m))
    (σ_prev σ_curr : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (ε : ℝ) :
    gpmStoppingCriterion D K_prev K_curr U_prev U_curr σ_prev σ_curr ε =
      (gpmRelError D K_prev K_curr U_prev U_curr σ_prev σ_curr < ε) := by rfl

/-- Characterization of `gpmStoppingCriterion`. -/
@[simp, grind =]
theorem gpmStoppingCriterion_iff {K_prev K_curr : ℝ} {U_prev U_curr : EuclideanSpace ℝ (Fin m)}
    {σ_prev σ_curr : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    {ε : ℝ} :
    gpmStoppingCriterion D K_prev K_curr U_prev U_curr σ_prev σ_curr ε ↔
      gpmRelError D K_prev K_curr U_prev U_curr σ_prev σ_curr < ε := Iff.rfl

/-- Nonnegativity of `gpmRelError` for nonzero previous iterates. -/
theorem gpmRelError_nonneg {K_prev : ℝ} (hK : K_prev ≠ 0) (K_curr : ℝ)
    {U_prev : EuclideanSpace ℝ (Fin m)} (hU : U_prev ≠ 0) (U_curr : EuclideanSpace ℝ (Fin m))
    {σ_prev : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    (hσ : σ_prev ≠ 0)
    (σ_curr : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :
    0 ≤ gpmRelError D K_prev K_curr U_prev U_curr σ_prev σ_curr := by
  have h1 : 0 ≤ |K_curr - K_prev| / |K_prev| :=
    div_nonneg (abs_nonneg _) (abs_pos.mpr hK).le
  have h2 : 0 ≤ ‖U_curr - U_prev‖ / ‖U_prev‖ :=
    div_nonneg (norm_nonneg _) (norm_pos_iff.mpr hU).le
  have h3 : 0 ≤ ‖σ_curr - σ_prev‖ / ‖σ_prev‖ :=
    div_nonneg (norm_nonneg _) (norm_pos_iff.mpr hσ).le
  have hsum_nn : 0 ≤ |K_curr - K_prev| / |K_prev| +
      ‖U_curr - U_prev‖ / ‖U_prev‖ + ‖σ_curr - σ_prev‖ / ‖σ_prev‖ :=
    add_nonneg (add_nonneg h1 h2) h3
  have hm1 : |K_curr - K_prev| / |K_prev| ≤
      gpmRelError D K_prev K_curr U_prev U_curr σ_prev σ_curr := by
    rw [gpmRelError_def]
    exact le_max_left _ _
  have hm2 : ‖U_curr - U_prev‖ / ‖U_prev‖ ≤
      gpmRelError D K_prev K_curr U_prev U_curr σ_prev σ_curr := by
    rw [gpmRelError_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hm3 : ‖σ_curr - σ_prev‖ / ‖σ_prev‖ ≤
      gpmRelError D K_prev K_curr U_prev U_curr σ_prev σ_curr := by
    rw [gpmRelError_def]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hsum_le : |K_curr - K_prev| / |K_prev| +
      ‖U_curr - U_prev‖ / ‖U_prev‖ + ‖σ_curr - σ_prev‖ / ‖σ_prev‖ ≤
      3 * gpmRelError D K_prev K_curr U_prev U_curr σ_prev σ_curr := by
    linarith [hm1, hm2, hm3]
  have h3nn : 0 ≤ 3 * gpmRelError D K_prev K_curr U_prev U_curr σ_prev σ_curr :=
    hsum_nn.trans hsum_le
  linarith [h3nn]

/-- Zero-step vanishing of `gpmRelError` on identical nonzero iterates. -/
@[simp]
theorem gpmRelError_self {K : ℝ} (hK : K ≠ 0) {U : EuclideanSpace ℝ (Fin m)} (hU : U ≠ 0)
    {σ : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))} (hσ : σ ≠ 0) :
    gpmRelError D K K U U σ σ = 0 := by
  have hk0 : |K - K| / |K| = 0 :=
    (div_eq_iff (abs_ne_zero.mpr hK)).mpr (by rw [sub_self, abs_zero, zero_mul])
  have hu0 : ‖U - U‖ / ‖U‖ = 0 :=
    (div_eq_iff (norm_ne_zero_iff.mpr hU)).mpr (by rw [sub_self, norm_zero, zero_mul])
  have hσ0 : ‖σ - σ‖ / ‖σ‖ = 0 :=
    (div_eq_iff (norm_ne_zero_iff.mpr hσ)).mpr (by rw [sub_self, norm_zero, zero_mul])
  rw [gpmRelError_def, hk0, hu0, hσ0, max_self, max_self]

end StoppingCriterion

/-! ### 2. Box Projection onto `[μ, R]` -/

section BoxProjection

/-- Pointwise box projection `s ↦ max μ (min R s)` onto the closed interval `[μ, R]`
(Step 7, eq. (21)). -/
def boxProject (μ R s : ℝ) : ℝ :=
  max μ (min R s)

/-- Definitional unfolding of `boxProject`. -/
theorem boxProject_def (μ R s : ℝ) : boxProject μ R s = max μ (min R s) := by rfl

/-- Lower clamping: if `μ ≤ R` and `s ≤ μ`, then `boxProject μ R s = μ`. -/
theorem boxProject_of_le {μ R : ℝ} (hμR : μ ≤ R) {s : ℝ} (hs : s ≤ μ) :
    boxProject μ R s = μ := by
  rw [boxProject_def, min_eq_right (hs.trans hμR), max_eq_left hs]

/-- Interior identity: if `s ∈ [μ, R]`, then `boxProject μ R s = s`. -/
theorem boxProject_of_mem_Icc {μ R s : ℝ} (hs : s ∈ Set.Icc μ R) :
    boxProject μ R s = s := by
  rw [boxProject_def, min_eq_right hs.2, max_eq_right hs.1]

/-- Upper clamping: if `μ ≤ R` and `R ≤ s`, then `boxProject μ R s = R`. -/
theorem boxProject_of_ge {μ R : ℝ} (hμR : μ ≤ R) {s : ℝ} (hs : R ≤ s) :
    boxProject μ R s = R := by
  rw [boxProject_def, min_eq_left hs, max_eq_right hμR]

/-- For `μ ≤ R`, `boxProject μ R s` always lies in `Set.Icc μ R`. -/
theorem boxProject_mem_Icc {μ R : ℝ} (hμR : μ ≤ R) (s : ℝ) :
    boxProject μ R s ∈ Set.Icc μ R := by
  rw [Set.mem_Icc, boxProject_def]
  exact ⟨le_max_left μ (min R s), max_le hμR (min_le_left R s)⟩

/-- Fixed-point property of `boxProject` on `Set.Icc μ R`. -/
@[simp]
theorem boxProject_eq_self_of_mem_Icc {μ R s : ℝ} (hs : s ∈ Set.Icc μ R) :
    boxProject μ R s = s :=
  boxProject_of_mem_Icc hs

/-- Idempotence of `boxProject` whenever `μ ≤ R`. -/
@[simp]
theorem boxProject_idempotent {μ R : ℝ} (hμR : μ ≤ R) (s : ℝ) :
    boxProject μ R (boxProject μ R s) = boxProject μ R s :=
  boxProject_of_mem_Icc (boxProject_mem_Icc hμR s)

/-- Nearest-point variational inequality on `Set.Icc μ R`:
`(s - boxProject μ R s) * (τ - boxProject μ R s) ≤ 0` for all `τ ∈ [μ, R]`. -/
theorem boxProject_variational_ineq {μ R : ℝ} (hμR : μ ≤ R) (s : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc μ R) :
    (s - boxProject μ R s) * (τ - boxProject μ R s) ≤ 0 := by
  rcases le_total s μ with hsμ | hμs
  · rw [boxProject_of_le hμR hsμ]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsμ) (sub_nonneg.mpr hτ.1)
  · rcases le_total R s with hRs | hsR
    · rw [boxProject_of_ge hμR hRs]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hRs) (sub_nonpos.mpr hτ.2)
    · rw [boxProject_of_mem_Icc ⟨hμs, hsR⟩, sub_self, zero_mul]

/-- Nearest-point metric projection property of `boxProject` on `Set.Icc μ R`:
`|s - boxProject μ R s| ≤ |s - τ|` for every `τ ∈ [μ, R]`. -/
theorem abs_sub_boxProject_le {μ R : ℝ} (hμR : μ ≤ R) (s : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc μ R) :
    |s - boxProject μ R s| ≤ |s - τ| := by
  have hvi := boxProject_variational_ineq hμR s hτ
  have hsq : (s - boxProject μ R s) ^ 2 ≤ (s - τ) ^ 2 := by
    have hid : (s - τ) ^ 2 - (s - boxProject μ R s) ^ 2 =
        (τ - boxProject μ R s) ^ 2 - 2 * ((s - boxProject μ R s) * (τ - boxProject μ R s)) := by
      ring
    have hnn : 0 ≤ (τ - boxProject μ R s) ^ 2 := sq_nonneg _
    linarith
  exact sq_le_sq.mp hsq

end BoxProjection

/-! ### 3. Orthogonal Projection onto the Grounded Voltage Hyperplane `W` -/

section GroundingProjection

/-- Orthogonal projection `U ↦ (U_k - (1 / m) ∑ l, U_l)_{k=1}^m` onto the grounded voltage
hyperplane `W = {U ∈ ℝᵐ | ∑ l, U_l = 0}` (Step 7, eq. (22)). -/
def groundingProject {m : ℕ} (U : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm fun k ↦ U k - (1 / (m : ℝ)) * ∑ l : Fin m, U l

/-- Definitional unfolding of `groundingProject`. -/
theorem groundingProject_def {m : ℕ} (U : EuclideanSpace ℝ (Fin m)) :
    groundingProject U =
      (EuclideanSpace.equiv (Fin m) ℝ).symm fun k ↦ U k - (1 / (m : ℝ)) * ∑ l : Fin m, U l := by
  rfl

/-- Coordinate evaluation of `groundingProject`. -/
@[simp, grind =]
theorem groundingProject_apply {m : ℕ} (U : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    groundingProject U k = U k - (1 / (m : ℝ)) * ∑ l : Fin m, U l := by
  rw [groundingProject_def]
  rfl

/-- For `0 < m`, the coordinates of `groundingProject U` sum to zero. -/
theorem sum_groundingProject_eq_zero {m : ℕ} (hm : 0 < m) (U : EuclideanSpace ℝ (Fin m)) :
    ∑ k : Fin m, groundingProject U k = 0 := by
  simp only [groundingProject_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm_ne]
  ring

/-- For `0 < m`, `groundingProject U` belongs to `groundedSubspace m`. -/
theorem groundingProject_mem_groundedSubspace {m : ℕ} (hm : 0 < m)
    (U : EuclideanSpace ℝ (Fin m)) :
    groundingProject U ∈ groundedSubspace m :=
  (mem_groundedSubspace_iff (groundingProject U)).mpr (sum_groundingProject_eq_zero hm U)

/-- `groundingProject` fixes every vector already in `groundedSubspace m`. -/
theorem groundingProject_eq_self_of_mem {m : ℕ} {U : EuclideanSpace ℝ (Fin m)}
    (hU : U ∈ groundedSubspace m) :
    groundingProject U = U := by
  ext k
  rw [groundingProject_apply, (mem_groundedSubspace_iff U).mp hU, mul_zero, sub_zero]

/-- Idempotence of `groundingProject` for `0 < m`. -/
@[simp]
theorem groundingProject_idempotent {m : ℕ} (hm : 0 < m) (U : EuclideanSpace ℝ (Fin m)) :
    groundingProject (groundingProject U) = groundingProject U :=
  groundingProject_eq_self_of_mem (groundingProject_mem_groundedSubspace hm U)

/-- Residual orthogonality: `U - groundingProject U` is orthogonal to every
`V ∈ groundedSubspace m`. -/
theorem inner_sub_groundingProject_eq_zero {m : ℕ} (_hm : 0 < m)
    (U : EuclideanSpace ℝ (Fin m)) {V : EuclideanSpace ℝ (Fin m)}
    (hV : V ∈ groundedSubspace m) :
    ⟪U - groundingProject U, V⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  have hcoord : ∀ k : Fin m,
      ⟪(U - groundingProject U) k, V k⟫_ℝ =
        ((1 / (m : ℝ)) * ∑ l : Fin m, U l) * V k := fun k ↦ by
    rw [PiLp.sub_apply, groundingProject_apply, sub_sub_cancel, RCLike.inner_apply,
      RCLike.conj_to_real, mul_comm]
  simp only [hcoord, ← Finset.mul_sum, (mem_groundedSubspace_iff V).mp hV, mul_zero]

/-- Pythagorean decomposition for `groundingProject` with respect to any
`V ∈ groundedSubspace m`. -/
theorem norm_sub_groundingProject_sq_add {m : ℕ} (hm : 0 < m)
    (U : EuclideanSpace ℝ (Fin m)) {V : EuclideanSpace ℝ (Fin m)}
    (hV : V ∈ groundedSubspace m) :
    ‖U - groundingProject U‖ ^ 2 + ‖groundingProject U - V‖ ^ 2 = ‖U - V‖ ^ 2 := by
  have hsub : U - V = (U - groundingProject U) + (groundingProject U - V) := by abel
  have hmem : groundingProject U - V ∈ groundedSubspace m :=
    (groundedSubspace m).sub_mem (groundingProject_mem_groundedSubspace hm U) hV
  have horth : ⟪U - groundingProject U, groundingProject U - V⟫_ℝ = 0 :=
    inner_sub_groundingProject_eq_zero hm U hmem
  rw [hsub, norm_add_sq_real, horth]
  ring

/-- Euclidean best-approximation optimality of `groundingProject`:
`‖U - groundingProject U‖ ≤ ‖U - V‖` for all `V ∈ groundedSubspace m`. -/
theorem norm_sub_groundingProject_le {m : ℕ} (hm : 0 < m)
    (U : EuclideanSpace ℝ (Fin m)) {V : EuclideanSpace ℝ (Fin m)}
    (hV : V ∈ groundedSubspace m) :
    ‖U - groundingProject U‖ ≤ ‖U - V‖ := by
  have hpyth := norm_sub_groundingProject_sq_add hm U hV
  have hsq : ‖U - groundingProject U‖ ^ 2 ≤ ‖U - V‖ ^ 2 := by
    have hnn : 0 ≤ ‖groundingProject U - V‖ ^ 2 := sq_nonneg _
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end GroundingProjection

/-! ### 4. Projected Gradient Method (GPM) Updates (Steps 2–7) -/

section GPMUpdates

variable {n m : ℕ} (D : ElectrodeDomain n m)

/-- Pointwise conductivity Fréchet gradient component (`\eqref{grad_A}`):
`𝒦'_σ(σ, U)(x) = - ∑ j, ⟪∇ψ^j(x), ∇u^j(x)⟫`. -/
def gpmStepGradSigma (u ψ : Fin m → W1p volume D.domain 2)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ j : Fin m, ⟪W1p.gradient (ψ j) x, W1p.gradient (u j) x⟫_ℝ

/-- Definitional unfolding of `gpmStepGradSigma`. -/
theorem gpmStepGradSigma_def (u ψ : Fin m → W1p volume D.domain 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    gpmStepGradSigma D u ψ x =
      -∑ j : Fin m, ⟪W1p.gradient (ψ j) x, W1p.gradient (u j) x⟫_ℝ := by rfl

/-- Boundary-voltage Fréchet gradient vector (`\eqref{grad_U}`):
`(𝒦'_U(σ, U))_k = ∑_{j, l} 2 (I_l(U^j, u^j) - I^j_l) I_l(e_{θ_{kj}}, w^{θ_{kj}}) + 2β(U_k - U^*_k)`.
-/
def gpmStepGradU (β : ℝ) (I : Fin m → EuclideanSpace ℝ (Fin m))
    (U_star U : EuclideanSpace ℝ (Fin m))
    (u w : Fin m → W1p volume D.domain 2) : EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm fun k ↦
    (∑ j : Fin m, ∑ l : Fin m,
      2 * (elecCurrentFlux D (rotVec j U) (u j) l - I j l) *
        elecCurrentFlux D (EuclideanSpace.single (rotIndex k j) 1) (w (rotIndex k j)) l) +
      2 * β * (U k - U_star k)

/-- Definitional unfolding of `gpmStepGradU`. -/
theorem gpmStepGradU_def (β : ℝ) (I : Fin m → EuclideanSpace ℝ (Fin m))
    (U_star U : EuclideanSpace ℝ (Fin m))
    (u w : Fin m → W1p volume D.domain 2) :
    gpmStepGradU D β I U_star U u w =
      (EuclideanSpace.equiv (Fin m) ℝ).symm fun k ↦
        (∑ j : Fin m, ∑ l : Fin m,
          2 * (elecCurrentFlux D (rotVec j U) (u j) l - I j l) *
            elecCurrentFlux D (EuclideanSpace.single (rotIndex k j) 1) (w (rotIndex k j)) l) +
          2 * β * (U k - U_star k) := by rfl

/-- Coordinate evaluation of `gpmStepGradU`. -/
@[simp, grind =]
theorem gpmStepGradU_apply (β : ℝ) (I : Fin m → EuclideanSpace ℝ (Fin m))
    (U_star U : EuclideanSpace ℝ (Fin m))
    (u w : Fin m → W1p volume D.domain 2) (k : Fin m) :
    gpmStepGradU D β I U_star U u w k =
      (∑ j : Fin m, ∑ l : Fin m,
        2 * (elecCurrentFlux D (rotVec j U) (u j) l - I j l) *
          elecCurrentFlux D (EuclideanSpace.single (rotIndex k j) 1) (w (rotIndex k j)) l) +
        2 * β * (U k - U_star k) := by
  rw [gpmStepGradU_def]
  rfl

/-- Unprojected Step 6 conductivity update (line 234–235):
`σ̃(x) = σ(x) + γ ∑ j, ⟪∇ψ^j(x), ∇u^j(x)⟫`. -/
def gpmRawUpdateSigma (σ : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (u ψ : Fin m → W1p volume D.domain 2) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  σ x + γ * ∑ j : Fin m, ⟪W1p.gradient (ψ j) x, W1p.gradient (u j) x⟫_ℝ

/-- Definitional unfolding of `gpmRawUpdateSigma`. -/
theorem gpmRawUpdateSigma_def (σ : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (u ψ : Fin m → W1p volume D.domain 2) (x : EuclideanSpace ℝ (Fin n)) :
    gpmRawUpdateSigma D σ γ u ψ x =
      σ x + γ * ∑ j : Fin m, ⟪W1p.gradient (ψ j) x, W1p.gradient (u j) x⟫_ℝ := by rfl

/-- Gradient descent form `gpmRawUpdateSigma D σ γ u ψ x = σ x - γ * gpmStepGradSigma D u ψ x`. -/
theorem gpmRawUpdateSigma_eq_sub_grad (σ : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (u ψ : Fin m → W1p volume D.domain 2) (x : EuclideanSpace ℝ (Fin n)) :
    gpmRawUpdateSigma D σ γ u ψ x = σ x - γ * gpmStepGradSigma D u ψ x := by
  rw [gpmRawUpdateSigma_def, gpmStepGradSigma_def]
  ring

/-- Unprojected Step 6 electrode-voltage gradient descent step (line 236–240):
`Ũ = U - γ • gpmStepGradU D β I U_star U u w`. -/
def gpmRawUpdateU (β γ : ℝ) (I : Fin m → EuclideanSpace ℝ (Fin m))
    (U_star U : EuclideanSpace ℝ (Fin m))
    (u w : Fin m → W1p volume D.domain 2) : EuclideanSpace ℝ (Fin m) :=
  U - γ • gpmStepGradU D β I U_star U u w

/-- Definitional unfolding of `gpmRawUpdateU`. -/
theorem gpmRawUpdateU_def (β γ : ℝ) (I : Fin m → EuclideanSpace ℝ (Fin m))
    (U_star U : EuclideanSpace ℝ (Fin m))
    (u w : Fin m → W1p volume D.domain 2) :
    gpmRawUpdateU D β γ I U_star U u w = U - γ • gpmStepGradU D β I U_star U u w := by rfl

/-- Step 7 projected conductivity update (`boxProject μ R ∘ gpmRawUpdateSigma ...`, eq. (21)). -/
def gpmProjectSigma (μ R : ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (u ψ : Fin m → W1p volume D.domain 2) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  boxProject μ R (gpmRawUpdateSigma D σ γ u ψ x)

/-- Definitional unfolding of `gpmProjectSigma`. -/
theorem gpmProjectSigma_def (μ R : ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (u ψ : Fin m → W1p volume D.domain 2) :
    gpmProjectSigma D μ R σ γ u ψ = boxProject μ R ∘ gpmRawUpdateSigma D σ γ u ψ := by rfl

/-- Step 7 projected electrode-voltage update (`groundingProject (gpmRawUpdateU ...)`, eq. (22)).
-/
def gpmProjectU (β γ : ℝ) (I : Fin m → EuclideanSpace ℝ (Fin m))
    (U_star U : EuclideanSpace ℝ (Fin m))
    (u w : Fin m → W1p volume D.domain 2) : EuclideanSpace ℝ (Fin m) :=
  groundingProject (gpmRawUpdateU D β γ I U_star U u w)

/-- Definitional unfolding of `gpmProjectU`. -/
theorem gpmProjectU_def (β γ : ℝ) (I : Fin m → EuclideanSpace ℝ (Fin m))
    (U_star U : EuclideanSpace ℝ (Fin m))
    (u w : Fin m → W1p volume D.domain 2) :
    gpmProjectU D β γ I U_star U u w = groundingProject (gpmRawUpdateU D β γ I U_star U u w) := by
  rfl

/-- For `μ ≤ R`, the Step 7 projected conductivity iterate `gpmProjectSigma` stays pointwise inside
`Set.Icc μ R`. -/
theorem gpmProjectSigma_mem_Icc {μ R : ℝ} (hμR : μ ≤ R)
    (σ : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (u ψ : Fin m → W1p volume D.domain 2) (x : EuclideanSpace ℝ (Fin n)) :
    gpmProjectSigma D μ R σ γ u ψ x ∈ Set.Icc μ R :=
  boxProject_mem_Icc hμR (gpmRawUpdateSigma D σ γ u ψ x)

/-- The Step 7 projected voltage iterate `gpmProjectU` always lies in `groundedSubspace m`. -/
theorem gpmProjectU_mem_groundedSubspace (β γ : ℝ) (I : Fin m → EuclideanSpace ℝ (Fin m))
    (U_star U : EuclideanSpace ℝ (Fin m))
    (u w : Fin m → W1p volume D.domain 2) :
    gpmProjectU D β γ I U_star U u w ∈ groundedSubspace m :=
  groundingProject_mem_groundedSubspace D.elec_pos (gpmRawUpdateU D β γ I U_star U u w)

end GPMUpdates

/-! ### 5. Barzilai–Borwein Adaptive Learning Rates (`main.tex` eq. (26)) -/

section BarzilaiBorwein

/-- Barzilai–Borwein learning rate `α_U` for the electrode-voltage update (eq. (26)):
`(1 / 2) * (‖dU‖² / |⟪dU, dGU⟫| + |⟪dU, dGU⟫| / ‖dGU‖²)`. -/
def barzilaiBorweinU {m : ℕ} (dU dGU : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2) * (‖dU‖ ^ 2 / |⟪dU, dGU⟫_ℝ| + |⟪dU, dGU⟫_ℝ| / ‖dGU‖ ^ 2)

/-- Definitional unfolding of `barzilaiBorweinU`. -/
theorem barzilaiBorweinU_def {m : ℕ} (dU dGU : EuclideanSpace ℝ (Fin m)) :
    barzilaiBorweinU dU dGU =
      (1 / 2) * (‖dU‖ ^ 2 / |⟪dU, dGU⟫_ℝ| + |⟪dU, dGU⟫_ℝ| / ‖dGU‖ ^ 2) := by rfl

/-- Nonnegativity of `barzilaiBorweinU` away from zero denominators. -/
theorem barzilaiBorweinU_nonneg {m : ℕ} (dU dGU : EuclideanSpace ℝ (Fin m))
    (hinner : ⟪dU, dGU⟫_ℝ ≠ 0) :
    0 ≤ barzilaiBorweinU dU dGU := by
  have hdGU : dGU ≠ 0 := by
    rintro rfl
    rw [inner_zero_right] at hinner
    exact hinner rfl
  have habs : 0 < |⟪dU, dGU⟫_ℝ| := abs_pos.mpr hinner
  have hnorm : 0 < ‖dGU‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdGU)
  rw [barzilaiBorweinU_def]
  have h1 : 0 ≤ ‖dU‖ ^ 2 / |⟪dU, dGU⟫_ℝ| := div_nonneg (sq_nonneg _) habs.le
  have h2 : 0 < |⟪dU, dGU⟫_ℝ| / ‖dGU‖ ^ 2 := div_pos habs hnorm
  linarith

/-- Strict positivity of `barzilaiBorweinU` whenever `0 < ⟪dU, dGU⟫_ℝ`. -/
theorem barzilaiBorweinU_pos {m : ℕ} {dU dGU : EuclideanSpace ℝ (Fin m)}
    (h : 0 < ⟪dU, dGU⟫_ℝ) :
    0 < barzilaiBorweinU dU dGU := by
  have hdU : dU ≠ 0 := by
    rintro rfl
    rw [inner_zero_left] at h
    exact lt_irrefl 0 h
  have hdGU : dGU ≠ 0 := by
    rintro rfl
    rw [inner_zero_right] at h
    exact lt_irrefl 0 h
  have hnorm : 0 < ‖dU‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdU)
  have hnorm_g : 0 < ‖dGU‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdGU)
  have habs : 0 < |⟪dU, dGU⟫_ℝ| := abs_pos.mpr h.ne'
  rw [barzilaiBorweinU_def]
  have h1 : 0 < ‖dU‖ ^ 2 / |⟪dU, dGU⟫_ℝ| := div_pos hnorm habs
  have h2 : 0 < |⟪dU, dGU⟫_ℝ| / ‖dGU‖ ^ 2 := div_pos habs hnorm_g
  linarith

/-- Positive-scaling invariance of `barzilaiBorweinU` away from degenerate denominators. -/
theorem barzilaiBorweinU_smul {m : ℕ} {c : ℝ} (hc : 0 < c)
    (dU dGU : EuclideanSpace ℝ (Fin m)) (hinner : ⟪dU, dGU⟫_ℝ ≠ 0) (hdGU : dGU ≠ 0) :
    barzilaiBorweinU (c • dU) (c • dGU) = barzilaiBorweinU dU dGU := by
  have hc2 : c ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'
  have habs : |⟪dU, dGU⟫_ℝ| ≠ 0 := abs_ne_zero.mpr hinner
  have hdGU2 : ‖dGU‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hdGU)
  have hterm1 : ‖c • dU‖ ^ 2 / |⟪c • dU, c • dGU⟫_ℝ| = ‖dU‖ ^ 2 / |⟪dU, dGU⟫_ℝ| := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, ← mul_assoc, ← sq, abs_mul, abs_sq,
      div_eq_div_iff (mul_ne_zero hc2 habs) habs]
    ring
  have hterm2 : |⟪c • dU, c • dGU⟫_ℝ| / ‖c • dGU‖ ^ 2 = |⟪dU, dGU⟫_ℝ| / ‖dGU‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, ← mul_assoc, ← sq, abs_mul, abs_sq,
      div_eq_div_iff (mul_ne_zero hc2 hdGU2) hdGU2]
    ring
  rw [barzilaiBorweinU_def, barzilaiBorweinU_def, hterm1, hterm2]

variable {n m : ℕ} (D : ElectrodeDomain n m)

/-- Barzilai–Borwein learning rate `α_σ` for the `L²(Q)` conductivity update (eq. (26)):
`(1 / 2) * (‖dσ‖² / ⟪dσ, dGσ⟫ + ⟪dσ, dGσ⟫ / ‖dGσ‖²)`. -/
def barzilaiBorweinSigma
    (dσ dGσ : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) : ℝ :=
  (1 / 2) * (‖dσ‖ ^ 2 / ⟪dσ, dGσ⟫_ℝ + ⟪dσ, dGσ⟫_ℝ / ‖dGσ‖ ^ 2)

/-- Definitional unfolding of `barzilaiBorweinSigma`. -/
theorem barzilaiBorweinSigma_def
    (dσ dGσ : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))) :
    barzilaiBorweinSigma D dσ dGσ =
      (1 / 2) * (‖dσ‖ ^ 2 / ⟪dσ, dGσ⟫_ℝ + ⟪dσ, dGσ⟫_ℝ / ‖dGσ‖ ^ 2) := by rfl

/-- Strict positivity of `barzilaiBorweinSigma` whenever `0 < ⟪dσ, dGσ⟫_ℝ`. -/
theorem barzilaiBorweinSigma_pos
    {dσ dGσ : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    (h : 0 < ⟪dσ, dGσ⟫_ℝ) :
    0 < barzilaiBorweinSigma D dσ dGσ := by
  have hdσ : dσ ≠ 0 := by
    rintro rfl
    rw [inner_zero_left] at h
    exact lt_irrefl 0 h
  have hdGσ : dGσ ≠ 0 := by
    rintro rfl
    rw [inner_zero_right] at h
    exact lt_irrefl 0 h
  have hnorm : 0 < ‖dσ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdσ)
  have hnorm_g : 0 < ‖dGσ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdGσ)
  rw [barzilaiBorweinSigma_def]
  have h1 : 0 < ‖dσ‖ ^ 2 / ⟪dσ, dGσ⟫_ℝ := div_pos hnorm h
  have h2 : 0 < ⟪dσ, dGσ⟫_ℝ / ‖dGσ‖ ^ 2 := div_pos h hnorm_g
  linarith

/-- Nonnegativity of `barzilaiBorweinSigma` when `0 < ⟪dσ, dGσ⟫_ℝ`. -/
theorem barzilaiBorweinSigma_nonneg
    {dσ dGσ : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n))))}
    (h : 0 < ⟪dσ, dGσ⟫_ℝ) :
    0 ≤ barzilaiBorweinSigma D dσ dGσ :=
  (barzilaiBorweinSigma_pos D h).le

/-- Positive-scaling invariance of `barzilaiBorweinSigma` away from degenerate denominators. -/
theorem barzilaiBorweinSigma_smul {c : ℝ} (hc : 0 < c)
    (dσ dGσ : Lp ℝ 2 (volume.restrict (D.domain : Set (EuclideanSpace ℝ (Fin n)))))
    (hinner : ⟪dσ, dGσ⟫_ℝ ≠ 0) (hdGσ : dGσ ≠ 0) :
    barzilaiBorweinSigma D (c • dσ) (c • dGσ) = barzilaiBorweinSigma D dσ dGσ := by
  have hc2 : c ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'
  have hdGσ2 : ‖dGσ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hdGσ)
  have hterm1 : ‖c • dσ‖ ^ 2 / ⟪c • dσ, c • dGσ⟫_ℝ = ‖dσ‖ ^ 2 / ⟪dσ, dGσ⟫_ℝ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, ← mul_assoc, ← sq, div_eq_div_iff (mul_ne_zero hc2 hinner) hinner]
    ring
  have hterm2 : ⟪c • dσ, c • dGσ⟫_ℝ / ‖c • dGσ‖ ^ 2 = ⟪dσ, dGσ⟫_ℝ / ‖dGσ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, ← mul_assoc, ← sq, div_eq_div_iff (mul_ne_zero hc2 hdGσ2) hdGσ2]
    ring
  rw [barzilaiBorweinSigma_def, barzilaiBorweinSigma_def, hterm1, hterm2]

end BarzilaiBorwein

end Papers.arxiv_2509_02050
