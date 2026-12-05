module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Fabio Pasqualetti,
   "Dynamics-aware Diffusion Models for Planning and Control", arXiv:2504.00236 (v1),
   https://arxiv.org/abs/2504.00236. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2504_00236.ProjectionDenoising

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Closed-Loop Linear Feedback Law, Mahalanobis Errata, and Sharp Contraction (Theorem 1)

Formalizes Subsection III.A of Gadginmath and
Pasqualetti (`arXiv:2504.00236v1`), together with exact errata counterexamples to Equation (14)
and sharp repaired contraction theorems:

1. **Closed-loop trajectories**: $x(t+1) = (A + B K(t)) x(t) + B c(t) + w(t)$ under
   $u(t) = K(t) x(t) + c(t)$, equivalence with `noisyStateTrajectory`, admissibility
   $\mu_{\mathcal{T}|\mathcal{E}} \in \mathcal{S}$, and $\tau(w) = \mu_{\mathcal{T}|\mathcal{E}} +
   G_{\mathrm{cl}} w$.
2. **Closed-loop Gaussian law (Theorem 1)**: pushing $w \sim \mathcal{N}(0, I)$ through
   `closedLoopTrajectory` yields $\mathcal{N}(\mu_{\mathcal{T}|\mathcal{E}},
   G_{\mathrm{cl}} G_{\mathrm{cl}}^\top)$ with state covariance recursion
   $\Sigma_x(t+1) = \tilde{A}(t)\Sigma_x(t)\tilde{A}(t)^\top + I$.
3. **Errata to Equation (14)**: positive-definite $W \succ 0$ with $d_M(\tau'_1; 0, W) = 4 < 5 =
   d_M(\tau'_0; 0, W)$; noisy reverse step increasing $d_M$; and singular
   $\Sigma_{\mathcal{T}|\mathcal{E}}$ for $m \ge 1, T \ge 1$.
4. **Sharp repaired contractions**: terminal Euclidean contraction
   $\|\tau'_0 - \mu\|^2 \le \|\hat{\tau}_0 - \mu\|^2$, Mahalanobis contraction when $W \succeq 0$
   commutes with $P_{\mathcal{S}}$, and unconditional contraction under $P_{\mathcal{S}}^W$.

## Formalization Notes

- Subsection III.A (line 358) writes $\tilde{A}(t) = A - B K(t \mid \mathcal{E})$ for $u(t) =
  K(t \mid \mathcal{E}) x(t)$ and omits transpose/centering in $\mathrm{Cov}[u(t)]$; the exact
  closed-loop matrix is $A + B K(t)$.
- Equation (14) fails for general $W \succ 0$ and noisy steps, and
  $\Sigma_{\mathcal{T}|\mathcal{E}}$ is singular whenever $m \ge 1, T \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2504_00236

open scoped Matrix
open MeasureTheory ProbabilityTheory

/-! ### Closed-loop linear and affine feedback trajectories -/

section ClosedLoopDynamics

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (K : ℕ → Matrix (Fin m) (Fin n) ℝ)

private lemma packTrajectory_inl {T : ℕ} (x : Fin (T + 1) → Fin n → ℝ)
    (u : Fin T → Fin m → ℝ) (t : Fin (T + 1)) (i : Fin n) :
    packTrajectory x u (Sum.inl (t, i)) = x t i := rfl
private lemma packTrajectory_inr {T : ℕ} (x : Fin (T + 1) → Fin n → ℝ)
    (u : Fin T → Fin m → ℝ) (t : Fin T) (k : Fin m) :
    packTrajectory x u (Sum.inr (t, k)) = u t k := rfl
private lemma unpackState_eq {T : ℕ} (τ : TrajIdx T n m → ℝ) (t : Fin (T + 1)) (i : Fin n) :
    unpackState τ t i = τ (Sum.inl (t, i)) := rfl
private lemma unpackControl_eq {T : ℕ} (τ : TrajIdx T n m → ℝ) (t : Fin T) (k : Fin m) :
    unpackControl τ t k = τ (Sum.inr (t, k)) := rfl
private lemma knownDynamicsDenoiseIter_zero {T L : ℕ}
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (β : ℕ → ℝ) (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (τInit : EuclideanSpace ℝ (TrajIdx T n m)) :
    knownDynamicsDenoiseIter A B T L μθ β ε τInit 0 = τInit := rfl
private lemma knownDynamicsDenoiseIter_succ {T L : ℕ}
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (β : ℕ → ℝ) (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    (τInit : EuclideanSpace ℝ (TrajIdx T n m)) (k : ℕ) :
    knownDynamicsDenoiseIter A B T L μθ β ε τInit (k + 1) =
      scaledProjector (admissibleSubspace A B T) (β (L - k - 1))
        (μθ (knownDynamicsDenoiseIter A B T L μθ β ε τInit k) (L - k) +
          Real.sqrt (β (L - k)) • ε (L - k)) := rfl

/-- Closed-loop state transition matrix $\tilde{A}(t) = A + B K(t)$. -/
def closedLoopMatrix (t : ℕ) : Matrix (Fin n) (Fin n) ℝ := A + B * K t
theorem closedLoopMatrix_def (t : ℕ) : closedLoopMatrix A B K t = A + B * K t := rfl

/-- Recursive closed-loop state trajectory $x(0) = x_0$,
$x(t+1) = (A + B K(t)) x(t) + B c(t) + w(t)$. -/
def closedLoopStateTrajectory (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (w : ℕ → Fin n → ℝ)
    (t : ℕ) : Fin n → ℝ :=
  Nat.rec x₀ (fun k xk ↦ closedLoopMatrix A B K k *ᵥ xk + B *ᵥ c k + w k) t
theorem closedLoopStateTrajectory_def (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (w : ℕ → Fin n → ℝ)
    (t : ℕ) : closedLoopStateTrajectory A B K c x₀ w t =
      Nat.rec x₀ (fun k xk ↦ closedLoopMatrix A B K k *ᵥ xk + B *ᵥ c k + w k) t := rfl
@[simp, grind =]
lemma closedLoopStateTrajectory_zero (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (w : ℕ → Fin n → ℝ) :
    closedLoopStateTrajectory A B K c x₀ w 0 = x₀ := rfl
@[simp, grind =]
lemma closedLoopStateTrajectory_succ (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (w : ℕ → Fin n → ℝ)
    (t : ℕ) : closedLoopStateTrajectory A B K c x₀ w (t + 1) =
      closedLoopMatrix A B K t *ᵥ closedLoopStateTrajectory A B K c x₀ w t + B *ᵥ c t + w t := rfl

/-- Affine state-feedback control law $u(t) = K(t) x(t) + c(t)$. -/
def closedLoopControl (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (w : ℕ → Fin n → ℝ)
    (t : ℕ) : Fin m → ℝ := K t *ᵥ closedLoopStateTrajectory A B K c x₀ w t + c t
theorem closedLoopControl_def (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (w : ℕ → Fin n → ℝ)
    (t : ℕ) : closedLoopControl A B K c x₀ w t =
      K t *ᵥ closedLoopStateTrajectory A B K c x₀ w t + c t := rfl

/-- Closed-loop state evolution coincides with `noisyStateTrajectory` under
$u(t) = K(t) x(t) + c(t)$. -/
theorem closedLoopStateTrajectory_eq_noisyStateTrajectory (c : ℕ → Fin m → ℝ)
    (x₀ : Fin n → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    closedLoopStateTrajectory A B K c x₀ w t =
      noisyStateTrajectory A B x₀ (closedLoopControl A B K c x₀ w) w t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [closedLoopStateTrajectory_succ, noisyStateTrajectory_succ, ih]
    simp only [closedLoopMatrix_def, closedLoopControl_def, ih, Matrix.add_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_add]; abel

/-- Pure linear state feedback ($c = 0$, $u(t) = K(t) x(t)$) specialization. -/
theorem closedLoopStateTrajectory_linear_eq_noisyStateTrajectory
    (x₀ : Fin n → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    closedLoopStateTrajectory A B K 0 x₀ w t =
      noisyStateTrajectory A B x₀
        (fun s ↦ K s *ᵥ closedLoopStateTrajectory A B K 0 x₀ w s) w t := by
  rw [closedLoopStateTrajectory_eq_noisyStateTrajectory]; congr 1; funext s
  simp [closedLoopControl_def]

private lemma closedLoopStateTrajectory_add_decomp (c : ℕ → Fin m → ℝ)
    (x₀ : Fin n → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    closedLoopStateTrajectory A B K c x₀ w t =
      closedLoopStateTrajectory A B K c x₀ 0 t + closedLoopStateTrajectory A B K 0 0 w t := by
  induction t with
  | zero => simp
  | succ k ih =>
    simp only [closedLoopStateTrajectory_succ, ih, Matrix.mulVec_add, Pi.zero_apply,
      Matrix.mulVec_zero, add_zero]; abel
private lemma closedLoopStateTrajectory_zero_noise (t : ℕ) :
    closedLoopStateTrajectory A B K 0 0 0 t = 0 := by
  induction t with | zero => rfl | succ s ih => simp [ih]
private lemma closedLoopStateTrajectory_noise_linear (r : ℝ) (w₁ w₂ : ℕ → Fin n → ℝ) (t : ℕ) :
    closedLoopStateTrajectory A B K 0 0 (r • w₁ + w₂) t =
      r • closedLoopStateTrajectory A B K 0 0 w₁ t + closedLoopStateTrajectory A B K 0 0 w₂ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    simp only [closedLoopStateTrajectory_succ, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.zero_apply, Matrix.mulVec_zero, add_zero, Pi.add_apply, Pi.smul_apply, smul_add]; abel

/-- Extracts a `ℕ`-indexed process noise sequence from a Euclidean noise vector on `[0, T)`. -/
def noiseSeqOfVec {T : ℕ} (w : EuclideanSpace ℝ (NoiseSeqIdx T n)) (t : ℕ) (i : Fin n) : ℝ :=
  if ht : t < T then w.ofLp (⟨t, ht⟩, i) else 0
private lemma noiseSeqOfVec_linear {T : ℕ} (r : ℝ) (w₁ w₂ : EuclideanSpace ℝ (NoiseSeqIdx T n)) :
    noiseSeqOfVec (r • w₁ + w₂) = r • noiseSeqOfVec w₁ + noiseSeqOfVec w₂ := by
  funext t i; by_cases ht : t < T <;> simp [noiseSeqOfVec, ht]
private lemma noiseSeqOfVec_zero {T : ℕ} :
    noiseSeqOfVec (0 : EuclideanSpace ℝ (NoiseSeqIdx T n)) = 0 := by
  funext t i; by_cases ht : t < T <;> simp [noiseSeqOfVec, ht]

/-- Stacked closed-loop state-control trajectory $\tau(w) = [x(0:T)^\top \ u(0:T-1)^\top]^\top
\in \mathbb{R}^{n(T+1)+mT}$ under $u(t) = K(t) x(t) + c(t)$. -/
noncomputable def closedLoopTrajectory (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (T : ℕ)
    (w : EuclideanSpace ℝ (NoiseSeqIdx T n)) : EuclideanSpace ℝ (TrajIdx T n m) :=
  WithLp.toLp 2 (packTrajectory
    (fun t : Fin (T + 1) ↦ closedLoopStateTrajectory A B K c x₀ (noiseSeqOfVec w) t)
    (fun t : Fin T ↦ closedLoopControl A B K c x₀ (noiseSeqOfVec w) t))
theorem closedLoopTrajectory_def (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (T : ℕ)
    (w : EuclideanSpace ℝ (NoiseSeqIdx T n)) :
    closedLoopTrajectory A B K c x₀ T w = WithLp.toLp 2 (packTrajectory
      (fun t : Fin (T + 1) ↦ closedLoopStateTrajectory A B K c x₀ (noiseSeqOfVec w) t)
      (fun t : Fin T ↦ closedLoopControl A B K c x₀ (noiseSeqOfVec w) t)) := rfl

/-- Noiseless ($w = 0$) closed-loop mean trajectory $\mu_{\mathcal{T}|\mathcal{E}}$. -/
noncomputable def closedLoopMeanTraj (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (T : ℕ) :
    EuclideanSpace ℝ (TrajIdx T n m) := closedLoopTrajectory A B K c x₀ T 0
theorem closedLoopMeanTraj_def (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (T : ℕ) :
    closedLoopMeanTraj A B K c x₀ T = closedLoopTrajectory A B K c x₀ T 0 := rfl

/-- **Admissibility of the closed-loop mean trajectory**:
$\mu_{\mathcal{T}|\mathcal{E}} \in \mathcal{S} = \mathrm{im}(\mathcal{F})$. -/
theorem closedLoopMeanTraj_mem_admissibleSubspace (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (T : ℕ) :
    closedLoopMeanTraj A B K c x₀ T ∈ admissibleSubspace A B T := by
  rw [mem_admissibleSubspace_iff]; intro t
  simp only [closedLoopMeanTraj_def, closedLoopTrajectory_def, WithLp.ofLp_toLp,
    unpackState_packTrajectory, unpackControl_packTrajectory, Fin.val_succ, Fin.val_castSucc]
  rw [closedLoopStateTrajectory_eq_noisyStateTrajectory,
    closedLoopStateTrajectory_eq_noisyStateTrajectory, noisyStateTrajectory_succ,
    noiseSeqOfVec_zero, Pi.zero_apply, add_zero]

/-- Continuous linear map $G_{\mathrm{cl}} : \mathbb{R}^{nT} \to_L \mathbb{R}^{n(T+1)+mT}$
mapping process noise $w(0:T-1)$ to the zero-initial-state closed-loop perturbation. -/
noncomputable def noiseToTrajCLM (T : ℕ) :
    EuclideanSpace ℝ (NoiseSeqIdx T n) →L[ℝ] EuclideanSpace ℝ (TrajIdx T n m) :=
  LinearMap.toContinuousLinearMap
    { toFun := closedLoopTrajectory A B K 0 0 T
      map_add' := fun w₁ w₂ ↦ by
        have hlin := noiseSeqOfVec_linear (1 : ℝ) w₁ w₂; rw [one_smul] at hlin
        ext idx; rcases idx with (⟨t, i⟩ | ⟨t, k⟩) <;>
        · have hst := closedLoopStateTrajectory_noise_linear A B K 1
            (noiseSeqOfVec w₁) (noiseSeqOfVec w₂) t; rw [one_smul, one_smul] at hst
          simp [closedLoopTrajectory_def, packTrajectory_inl, packTrajectory_inr,
            closedLoopControl_def, hlin, hst, Matrix.mulVec_add]
      map_smul' := fun r w ↦ by
        have hlin := noiseSeqOfVec_linear r w 0
        rw [add_zero, noiseSeqOfVec_zero, add_zero] at hlin
        ext idx; rcases idx with (⟨t, i⟩ | ⟨t, k⟩) <;>
        · have hst := closedLoopStateTrajectory_noise_linear A B K r (noiseSeqOfVec w) 0 t
          rw [add_zero, closedLoopStateTrajectory_zero_noise, add_zero] at hst
          simp [closedLoopTrajectory_def, packTrajectory_inl, packTrajectory_inr,
            closedLoopControl_def, hlin, hst, Matrix.mulVec_smul] }
@[simp] theorem noiseToTrajCLM_apply (T : ℕ) (w : EuclideanSpace ℝ (NoiseSeqIdx T n)) :
    noiseToTrajCLM A B K T w = closedLoopTrajectory A B K 0 0 T w := rfl

/-- Exact affine decomposition $\tau(w) = \mu_{\mathcal{T}|\mathcal{E}} + G_{\mathrm{cl}} w$. -/
theorem closedLoopTrajectory_eq_mean_add_noiseToTraj (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ)
    (T : ℕ) (w : EuclideanSpace ℝ (NoiseSeqIdx T n)) :
    closedLoopTrajectory A B K c x₀ T w =
      closedLoopMeanTraj A B K c x₀ T + noiseToTrajCLM A B K T w := by
  ext idx; rcases idx with (⟨t, i⟩ | ⟨t, k⟩)
  · simp only [closedLoopTrajectory_def, closedLoopMeanTraj_def, noiseToTrajCLM_apply,
      packTrajectory_inl, noiseSeqOfVec_zero, WithLp.ofLp_add, WithLp.ofLp_toLp, Pi.add_apply]
    rw [closedLoopStateTrajectory_add_decomp, Pi.add_apply]
  · simp only [closedLoopTrajectory_def, closedLoopMeanTraj_def, noiseToTrajCLM_apply,
      packTrajectory_inr, noiseSeqOfVec_zero, closedLoopControl_def, WithLp.ofLp_add,
      WithLp.ofLp_toLp, Pi.add_apply, Pi.zero_apply]
    rw [closedLoopStateTrajectory_add_decomp, Matrix.mulVec_add]; simp only [Pi.add_apply]; abel

end ClosedLoopDynamics

/-! ### Closed-loop Gaussian trajectory distribution and state covariance recursion -/

section ClosedLoopGaussian

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (K : ℕ → Matrix (Fin m) (Fin n) ℝ)

/-- Matrix representation $G_{\mathrm{cl}} \in \mathbb{R}^{(n(T+1)+mT) \times nT}$ of
`noiseToTrajCLM A B K T`. -/
noncomputable def closedLoopNoiseMapMat (T : ℕ) : Matrix (TrajIdx T n m) (NoiseSeqIdx T n) ℝ :=
  Matrix.of fun idx j ↦ (noiseToTrajCLM A B K T (EuclideanSpace.single j 1)).ofLp idx

private lemma noiseToTrajCLM_ofLp_eq_mulVec (T : ℕ) (w : EuclideanSpace ℝ (NoiseSeqIdx T n)) :
    (noiseToTrajCLM A B K T w).ofLp = closedLoopNoiseMapMat A B K T *ᵥ w.ofLp := by
  have hw : w = ∑ j : NoiseSeqIdx T n, w.ofLp j • EuclideanSpace.single j 1 := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hw, map_sum]
  ext idx; simp [closedLoopNoiseMapMat, Matrix.mulVec, dotProduct, mul_comm]

private lemma adjoint_noiseToTrajCLM_ofLp_eq_mulVec (T : ℕ)
    (u : EuclideanSpace ℝ (TrajIdx T n m)) :
    ((noiseToTrajCLM A B K T).adjoint u).ofLp = (closedLoopNoiseMapMat A B K T)ᵀ *ᵥ u.ofLp := by
  have hvec : (noiseToTrajCLM A B K T).adjoint u =
      WithLp.toLp 2 ((closedLoopNoiseMapMat A B K T)ᵀ *ᵥ u.ofLp) := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      noiseToTrajCLM_ofLp_eq_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact congrArg WithLp.ofLp hvec

/-- Closed-loop trajectory covariance matrix
$\Sigma_{\mathcal{T}|\mathcal{E}} = G_{\mathrm{cl}} G_{\mathrm{cl}}^\top$. -/
noncomputable def closedLoopTrajCov (T : ℕ) : Matrix (TrajIdx T n m) (TrajIdx T n m) ℝ :=
  closedLoopNoiseMapMat A B K T * (closedLoopNoiseMapMat A B K T)ᵀ
theorem closedLoopTrajCov_def (T : ℕ) :
    closedLoopTrajCov A B K T =
      closedLoopNoiseMapMat A B K T * (closedLoopNoiseMapMat A B K T)ᵀ := rfl

/-- The closed-loop trajectory covariance matrix is symmetric positive semidefinite. -/
theorem closedLoopTrajCov_posSemidef (T : ℕ) : (closedLoopTrajCov A B K T).PosSemidef := by
  simpa [closedLoopTrajCov_def] using
    Matrix.posSemidef_self_mul_conjTranspose (closedLoopNoiseMapMat A B K T)

/-- **Theorem 1 (Closed-loop Gaussian trajectory law $\mathbb{P}(\mathcal{T}|\mathcal{E})$)**:
pushing white Gaussian noise $w \sim \mathcal{N}(0, I)$ through the closed-loop trajectory map
under affine feedback $u(t) = K(t) x(t) + c(t)$ yields
$\mathcal{N}(\mu_{\mathcal{T}|\mathcal{E}}, \Sigma_{\mathcal{T}|\mathcal{E}})$. -/
theorem law_closedLoopTraj_eq_multivariateGaussian (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (T : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (NoiseSeqIdx T n))).map (closedLoopTrajectory A B K c x₀ T) =
      multivariateGaussian (closedLoopMeanTraj A B K c x₀ T) (closedLoopTrajCov A B K T) := by
  set γ := stdGaussian (EuclideanSpace ℝ (NoiseSeqIdx T n))
  set G := noiseToTrajCLM A B K T; set μ := closedLoopMeanTraj A B K c x₀ T
  have hcomp : closedLoopTrajectory A B K c x₀ T = (fun x ↦ μ + x) ∘ G := by
    funext w; exact closedLoopTrajectory_eq_mean_add_noiseToTraj A B K c x₀ T w
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  refine IsGaussian.ext ?_ ?_
  · have hG_int : Integrable (fun w ↦ G w) γ := G.integrable_comp IsGaussian.integrable_id
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    simp only [id_eq]
    rw [integral_add (integrable_const μ) hG_int, integral_const,
      G.integral_comp_comm (φ := fun x ↦ x) IsGaussian.integrable_id, integral_id_stdGaussian,
      integral_id_multivariateGaussian, map_zero, add_zero, probReal_univ, one_smul]
  · rw [covarianceBilin_map_const_add]; ext u v
    rw [covarianceBilin_map (IsGaussian.memLp_id γ 2 (by norm_num)) G u v,
      covarianceBilin_stdGaussian,
      covarianceBilin_multivariateGaussian (closedLoopTrajCov_posSemidef A B K T)]
    have hadj := adjoint_noiseToTrajCLM_ofLp_eq_mulVec A B K T
    calc innerSL ℝ (G.adjoint u) (G.adjoint v)
        = (G.adjoint u).ofLp ⬝ᵥ (G.adjoint v).ofLp := by
            simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            exact dotProduct_comm _ _
      _ = ((closedLoopNoiseMapMat A B K T)ᵀ *ᵥ u.ofLp) ⬝ᵥ
            ((closedLoopNoiseMapMat A B K T)ᵀ *ᵥ v.ofLp) := by rw [hadj u, hadj v]
      _ = u.ofLp ᵥ* closedLoopNoiseMapMat A B K T ⬝ᵥ
            ((closedLoopNoiseMapMat A B K T)ᵀ *ᵥ v.ofLp) := by rw [Matrix.mulVec_transpose]
      _ = u.ofLp ⬝ᵥ (closedLoopTrajCov A B K T *ᵥ v.ofLp) := by
            rw [Matrix.dotProduct_mulVec, closedLoopTrajCov_def,
              Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]

/-- Noiseless closed-loop state mean trajectory $\bar{x}(t)$. -/
def closedLoopMeanState (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  closedLoopStateTrajectory A B K c x₀ 0 t
/-- One-step recursion $\bar{x}(t+1) = (A + B K(t)) \bar{x}(t) + B c(t)$. -/
theorem closedLoopMeanState_succ (c : ℕ → Fin m → ℝ) (x₀ : Fin n → ℝ) (t : ℕ) :
    closedLoopMeanState A B K c x₀ (t + 1) =
      closedLoopMatrix A B K t *ᵥ closedLoopMeanState A B K c x₀ t + B *ᵥ c t := by
  simp [closedLoopMeanState]

/-- Recursive closed-loop state covariance $\Sigma_x(0) = \mathrm{cov}_0$,
$\Sigma_x(t+1) = \tilde{A}(t) \Sigma_x(t) \tilde{A}(t)^\top + I$. -/
def closedLoopStateCov (cov₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Nat.rec cov₀ (fun k covK ↦ closedLoopMatrix A B K k * covK * (closedLoopMatrix A B K k)ᵀ + 1) t
/-- One-step recursion $\Sigma_x(t+1) = (A + B K(t)) \Sigma_x(t) (A + B K(t))^\top + I$. -/
theorem closedLoopCovState_succ (cov₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    closedLoopStateCov A B K cov₀ (t + 1) =
      closedLoopMatrix A B K t * closedLoopStateCov A B K cov₀ t *
        (closedLoopMatrix A B K t)ᵀ + 1 := rfl

private lemma closedLoopStateTrajectory_zero_of_lt (w : ℕ → Fin n → ℝ) {k : ℕ}
    (hw : ∀ s < k, w s = 0) : closedLoopStateTrajectory A B K 0 0 w k = 0 := by
  induction k with
  | zero => rfl
  | succ s ih =>
    rw [closedLoopStateTrajectory_succ,
      ih (fun r hr ↦ hw r (Nat.lt_succ_of_lt hr)), hw s (Nat.lt_succ_self s)]; simp

private lemma closedLoopTrajCov_state_block_aux (T : ℕ) :
    ∀ (k : ℕ) (hk : k < T + 1) (i j : Fin n),
      closedLoopTrajCov A B K T (Sum.inl (⟨k, hk⟩, i)) (Sum.inl (⟨k, hk⟩, j)) =
        closedLoopStateCov A B K 0 k i j
  | 0, hk, i, j => by
    simp [closedLoopTrajCov_def, closedLoopNoiseMapMat, noiseToTrajCLM_apply,
      closedLoopTrajectory_def, packTrajectory_inl, Matrix.mul_apply, closedLoopStateCov]
  | k + 1, hk, i, j => by
    have hk' : k < T + 1 := Nat.lt_of_succ_lt hk
    have hkT : k < T := Nat.succ_lt_succ_iff.mp hk
    set G := closedLoopNoiseMapMat A B K T; set At := closedLoopMatrix A B K k
    let p₀ : Fin n → NoiseSeqIdx T n := fun r ↦ (⟨k, hkT⟩, r)
    have hstep : ∀ (r : Fin n) (p : NoiseSeqIdx T n),
        G (Sum.inl (⟨k + 1, hk⟩, r)) p =
          (∑ l : Fin n, At r l * G (Sum.inl (⟨k, hk'⟩, l)) p) + (if p = p₀ r then 1 else 0) := by
      intro r p
      have hG_succ : G (Sum.inl (⟨k + 1, hk⟩, r)) p =
          (∑ l : Fin n, At r l * G (Sum.inl (⟨k, hk'⟩, l)) p) +
            noiseSeqOfVec (EuclideanSpace.single p 1) k r := by
        simp [G, At, closedLoopNoiseMapMat, noiseToTrajCLM_apply, closedLoopTrajectory_def,
          packTrajectory_inl, closedLoopStateTrajectory_succ, Matrix.mulVec, dotProduct]
      rw [hG_succ]; congr 1
      by_cases hp : p = p₀ r
      · subst hp; simp [noiseSeqOfVec, hkT, p₀]
      · have hne : ¬((⟨k, hkT⟩, r) = p) := fun h ↦ hp h.symm; simp [noiseSeqOfVec, hkT, hp, hne]
    have hzero_at_p₀ : ∀ (r l : Fin n), G (Sum.inl (⟨k, hk'⟩, l)) (p₀ r) = 0 := by
      intro r l
      have hw_lt : ∀ s < k, noiseSeqOfVec (EuclideanSpace.single (p₀ r) 1) s = 0 := by
        intro s hs; funext q
        have hsne : (⟨s, Nat.lt_trans hs hkT⟩ : Fin T) ≠ ⟨k, hkT⟩ :=
          fun h ↦ Nat.ne_of_lt hs (congrArg Fin.val h)
        simp [noiseSeqOfVec, Nat.lt_trans hs hkT, p₀, hsne]
      simpa [G, closedLoopNoiseMapMat, noiseToTrajCLM_apply, closedLoopTrajectory_def,
        packTrajectory_inl] using congrFun (closedLoopStateTrajectory_zero_of_lt A B K
          (noiseSeqOfVec (EuclideanSpace.single (p₀ r) 1)) hw_lt) l
    simp only [closedLoopTrajCov_def, Matrix.mul_apply, Matrix.transpose_apply]
    change ∑ p : NoiseSeqIdx T n, G (Sum.inl (⟨k + 1, hk⟩, i)) p * G (Sum.inl (⟨k + 1, hk⟩, j)) p =
      (At * closedLoopStateCov A B K 0 k * Atᵀ + 1) i j
    simp_rw [hstep]
    have hsum_split :
        ∑ p : NoiseSeqIdx T n,
          ((∑ l : Fin n, At i l * G (Sum.inl (⟨k, hk'⟩, l)) p) + (if p = p₀ i then 1 else 0)) *
          ((∑ l : Fin n, At j l * G (Sum.inl (⟨k, hk'⟩, l)) p) + (if p = p₀ j then 1 else 0)) =
        (∑ p : NoiseSeqIdx T n, (∑ l : Fin n, At i l * G (Sum.inl (⟨k, hk'⟩, l)) p) *
            (∑ l' : Fin n, At j l' * G (Sum.inl (⟨k, hk'⟩, l')) p)) +
        ∑ p : NoiseSeqIdx T n, (if p = p₀ i then (1 : ℝ) else 0) * (if p = p₀ j then 1 else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hpi : p = p₀ i <;> by_cases hpj : p = p₀ j
      · subst hpi; simp [hpj, hzero_at_p₀]
      · subst hpi; simp [hpj, hzero_at_p₀]
      · subst hpj; simp [hpi, hzero_at_p₀]
      · simp [hpi, hpj]
    rw [hsum_split, Matrix.add_apply]; congr 1
    · have hcomm :
          (∑ p : NoiseSeqIdx T n, (∑ l : Fin n, At i l * G (Sum.inl (⟨k, hk'⟩, l)) p) *
              (∑ l' : Fin n, At j l' * G (Sum.inl (⟨k, hk'⟩, l')) p)) =
          ∑ l : Fin n, ∑ l' : Fin n, At i l * (∑ p : NoiseSeqIdx T n,
              G (Sum.inl (⟨k, hk'⟩, l)) p * G (Sum.inl (⟨k, hk'⟩, l')) p) * At j l' := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hcomm, Finset.sum_comm]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hih := closedLoopTrajCov_state_block_aux T k hk' l l'
      simp only [closedLoopTrajCov_def, Matrix.mul_apply, Matrix.transpose_apply] at hih; rw [hih]
    · rw [Finset.sum_eq_single (p₀ i)]
      · by_cases hij : i = j
        · subst hij; simp
        · have hpij : p₀ i ≠ p₀ j := fun h ↦ hij (Prod.mk.inj h).2; simp [hij, hpij]
      · intro p _ hp; simp [hp]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The $(t, t)$ state diagonal block of `closedLoopTrajCov A B K T` satisfies
`closedLoopStateCov A B K 0 t`. -/
theorem closedLoopTrajCov_diag_state_block (T : ℕ) (t : Fin (T + 1)) (i j : Fin n) :
    closedLoopTrajCov A B K T (Sum.inl (t, i)) (Sum.inl (t, j)) =
      closedLoopStateCov A B K 0 t i j :=
  closedLoopTrajCov_state_block_aux A B K T t.1 t.2 i j

end ClosedLoopGaussian

/-! ### Mahalanobis quadratic form and Errata counterexamples to Equation (14) -/

section MahalanobisErrata

/-- Matrix-induced Mahalanobis squared distance
$d_M(\tau; \mu, W) = (\tau - \mu)^\top W (\tau - \mu)$ on `EuclideanSpace ℝ ι`. -/
def mahalanobisSq {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (μ τ : EuclideanSpace ℝ ι) : ℝ :=
  star (τ.ofLp - μ.ofLp) ⬝ᵥ (W *ᵥ (τ.ofLp - μ.ofLp))
theorem mahalanobisSq_def {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ) (μ τ : EuclideanSpace ℝ ι) :
    mahalanobisSq W μ τ = star (τ.ofLp - μ.ofLp) ⬝ᵥ (W *ᵥ (τ.ofLp - μ.ofLp)) := rfl

/-- Operator-induced Mahalanobis squared distance
$d_M(\tau; \mu, W) = \langle \tau - \mu, W (\tau - \mu) \rangle$. -/
def mahalanobisSqCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : E →L[ℝ] E) (μ τ : E) : ℝ := inner ℝ (τ - μ) (W (τ - μ))
theorem mahalanobisSqCLM_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : E →L[ℝ] E) (μ τ : E) : mahalanobisSqCLM W μ τ = inner ℝ (τ - μ) (W (τ - μ)) := rfl

@[simp] theorem mahalanobisSq_self {ι : Type*} [Fintype ι] (W : Matrix ι ι ℝ)
    (μ : EuclideanSpace ℝ ι) : mahalanobisSq W μ μ = 0 := by simp [mahalanobisSq_def]
@[simp] theorem mahalanobisSqCLM_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : E →L[ℝ] E) (μ : E) : mahalanobisSqCLM W μ μ = 0 := by simp [mahalanobisSqCLM_def]

/-- Positive-definite precision matrix
$W = \mathrm{diag}(1) \oplus \begin{bmatrix} 1 & 1 \\ 1 & 2 \end{bmatrix}$ on `TrajIdx 1 1 1`. -/
noncomputable def counterexamplePrecisionMat : Matrix (TrajIdx 1 1 1) (TrajIdx 1 1 1) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | Sum.inl (0, 0), Sum.inl (0, 0) | Sum.inl (1, 0), Sum.inl (1, 0)
    | Sum.inl (1, 0), Sum.inr (0, 0) | Sum.inr (0, 0), Sum.inl (1, 0) => 1
    | Sum.inr (0, 0), Sum.inr (0, 0) => 2
    | _, _ => 0

private lemma counterexamplePrecisionMat_quad (v : TrajIdx 1 1 1 → ℝ) :
    star v ⬝ᵥ (counterexamplePrecisionMat *ᵥ v) =
      v (Sum.inl (0, 0)) ^ 2 + (v (Sum.inl (1, 0)) + v (Sum.inr (0, 0))) ^ 2 +
        v (Sum.inr (0, 0)) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_one, counterexamplePrecisionMat, Matrix.of_apply]
  simp; ring

private lemma counterexamplePrecisionMat_posDef : counterexamplePrecisionMat.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext a b
    rcases a with (⟨⟨_ | _ | _, _⟩, ⟨_ | _, _⟩⟩) | ⟨⟨_ | _, _⟩, ⟨_ | _, _⟩⟩ <;>
    rcases b with (⟨⟨_ | _ | _, _⟩, ⟨_ | _, _⟩⟩) | ⟨⟨_ | _, _⟩, ⟨_ | _, _⟩⟩ <;>
    simp [counterexamplePrecisionMat]
  · intro v hv; rw [counterexamplePrecisionMat_quad]
    have hne : ∃ idx, v idx ≠ 0 := by by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hne with ⟨idx, hidx⟩
    fin_cases idx <;> simp only [Fin.zero_eta, Fin.mk_one] at hidx
    all_goals nlinarith [sq_pos_of_ne_zero hidx, sq_nonneg (v (Sum.inl (0, 0))),
      sq_nonneg (v (Sum.inl (1, 0)) + v (Sum.inr (0, 0))), sq_nonneg (v (Sum.inr (0, 0)))]

private lemma mem_admissibleSubspace_zero_one_iff (τ : EuclideanSpace ℝ (TrajIdx 1 1 1)) :
    τ ∈ admissibleSubspace (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ↔
      τ.ofLp (Sum.inl (1, 0)) = τ.ofLp (Sum.inr (0, 0)) := by
  rw [mem_admissibleSubspace_iff]; refine ⟨fun h ↦ ?_, fun h t ↦ ?_⟩
  · simpa [unpackState_eq, unpackControl_eq] using congrFun (h 0) 0
  · fin_cases t; ext i; fin_cases i; simpa [unpackState_eq, unpackControl_eq] using h

/-- **Errata Counterexample 1 to Equation (14)**: for $n = 1, m = 1, T = 1$, $A = 0$, $B = 1$,
$L = 1$ with linear schedule $\beta_0 = 0, \beta_1 = 1$, $\mu = 0 \in \mathcal{S}$, $\mu_\theta =
\mathrm{id}$, zero diffusion noise $\epsilon_1 = 0$, and $W \succ 0$, the terminal projection
step $\tau'_0 = P_{\mathcal{S}}\tau'_1$ satisfies
$d_M(\tau'_1; 0, W) = 4 < 5 = d_M(\tau'_0; 0, W)$. -/
theorem mahalanobisSq_behaviorProjector_not_mono_counterexample :
    ∃ (W : Matrix (TrajIdx 1 1 1) (TrajIdx 1 1 1) ℝ)
      (μ τInit : EuclideanSpace ℝ (TrajIdx 1 1 1)), W.PosDef ∧
      μ ∈ admissibleSubspace (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ∧
      τInit ∉ admissibleSubspace (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ∧
      let τ0 := knownDynamicsDenoiseIter
        (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1
        (fun τ _ ↦ τ) (linearSchedule 1) 0 τInit 1
      mahalanobisSq W μ τInit = 4 ∧ mahalanobisSq W μ τ0 = 5 ∧
        mahalanobisSq W μ τInit < mahalanobisSq W μ τ0 := by
  let τInit : EuclideanSpace ℝ (TrajIdx 1 1 1) := WithLp.toLp 2 fun idx ↦
    match idx with | Sum.inl (0, 0) => 0 | Sum.inl (1, 0) => 2 | Sum.inr (0, 0) => 0
  let τProj : EuclideanSpace ℝ (TrajIdx 1 1 1) := WithLp.toLp 2 fun idx ↦
    match idx with | Sum.inl (0, 0) => 0 | Sum.inl (1, 0) => 1 | Sum.inr (0, 0) => 1
  have hProj_mem : τProj ∈ admissibleSubspace (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := (mem_admissibleSubspace_zero_one_iff _).mpr rfl
  have hInit_not_mem : τInit ∉ admissibleSubspace (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    rw [mem_admissibleSubspace_zero_one_iff]; simp [τInit]
  have hbp : behaviorProjector (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      τInit = τProj := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hProj_mem fun w hw ↦ ?_
    have hw0 := (mem_admissibleSubspace_zero_one_iff w).mp hw
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.succ_zero_eq_one, WithLp.ofLp_sub, Pi.sub_apply]
    dsimp only [τInit, τProj]; rw [hw0]; ring
  refine ⟨counterexamplePrecisionMat, 0, τInit, counterexamplePrecisionMat_posDef,
    (admissibleSubspace _ _ 1).zero_mem, hInit_not_mem, ?_⟩
  have hτ0 : knownDynamicsDenoiseIter (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 1 (fun τ _ ↦ τ) (linearSchedule 1) 0 τInit 1 = τProj := by
    simp only [knownDynamicsDenoiseIter_succ, knownDynamicsDenoiseIter_zero, Nat.sub_zero,
      Nat.sub_self, linearSchedule_zero, scaledProjector_zero, Pi.zero_apply, smul_zero, add_zero]
    exact hbp
  rw [hτ0]
  have hm1 : mahalanobisSq counterexamplePrecisionMat 0 τInit = 4 := by
    rw [mahalanobisSq_def, WithLp.ofLp_zero, sub_zero, counterexamplePrecisionMat_quad]
    simp [τInit]; norm_num
  have hm0 : mahalanobisSq counterexamplePrecisionMat 0 τProj = 5 := by
    rw [mahalanobisSq_def, WithLp.ofLp_zero, sub_zero, counterexamplePrecisionMat_quad]
    simp [τProj]; norm_num
  exact ⟨hm1, hm0, by linarith⟩

/-- **Errata Counterexample 2 to Equation (14)**: even with isotropic precision $W = I$ and
$\tau'_1 = \mu \in \mathcal{S}$, adding nonzero reverse diffusion noise
$\sqrt{\beta_1}\epsilon_1 \neq 0$ produces $d_M(\tau'_0; \mu, I) > 0 = d_M(\tau'_1; \mu, I)$. -/
theorem mahalanobisSq_noisy_step_not_mono_counterexample :
    ∃ (μ : EuclideanSpace ℝ (TrajIdx 1 1 1)) (ε : ℕ → EuclideanSpace ℝ (TrajIdx 1 1 1)),
      μ ∈ admissibleSubspace (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ∧
      let τ0 := knownDynamicsDenoiseIter
        (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1
        (fun τ _ ↦ τ) (linearSchedule 1) ε μ 1
      mahalanobisSq (1 : Matrix (TrajIdx 1 1 1) (TrajIdx 1 1 1) ℝ) μ μ = 0 ∧
      mahalanobisSq (1 : Matrix (TrajIdx 1 1 1) (TrajIdx 1 1 1) ℝ) μ τ0 = 1 ∧
      mahalanobisSq (1 : Matrix (TrajIdx 1 1 1) (TrajIdx 1 1 1) ℝ) μ μ <
        mahalanobisSq (1 : Matrix (TrajIdx 1 1 1) (TrajIdx 1 1 1) ℝ) μ τ0 := by
  let e₀ : EuclideanSpace ℝ (TrajIdx 1 1 1) := EuclideanSpace.single (Sum.inl (0, 0)) 1
  have he₀_mem : e₀ ∈ admissibleSubspace (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
    rw [mem_admissibleSubspace_zero_one_iff]; simp [e₀]
  refine ⟨0, fun _ ↦ e₀, (admissibleSubspace _ _ 1).zero_mem, ?_⟩
  have hτ0 : knownDynamicsDenoiseIter (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      1 1 (fun τ _ ↦ τ) (linearSchedule 1) (fun _ ↦ e₀) 0 1 = e₀ := by
    simp only [knownDynamicsDenoiseIter_succ, knownDynamicsDenoiseIter_zero, Nat.sub_zero,
      Nat.sub_self, linearSchedule_zero, linearSchedule_self, zero_lt_one, Real.sqrt_one,
      one_smul, zero_add, scaledProjector_zero]
    exact Submodule.starProjection_eq_self_iff.mpr he₀_mem
  rw [hτ0]
  have hm0 : mahalanobisSq (1 : Matrix (TrajIdx 1 1 1) (TrajIdx 1 1 1) ℝ) 0 e₀ = 1 := by
    simp [mahalanobisSq_def, e₀, Pi.single_apply, dotProduct]
  refine ⟨mahalanobisSq_self _ 0, hm0, ?_⟩; rw [mahalanobisSq_self, hm0]; norm_num

/-- **Errata Counterexample 3 to Equation (14)**: for $T \ge 1$ and $m \ge 1$ with deterministic
$x_0$, $\Sigma_{\mathcal{T}|\mathcal{E}} = G_{\mathrm{cl}} G_{\mathrm{cl}}^\top$ has nontrivial
kernel (perturbations in $u(0)$ violate $u(0) = K(0) x(0) = 0$) and is singular. -/
theorem closedLoopTrajCov_not_invertible_of_pos_control {n m T : ℕ}
    (hm : 0 < m) (hT : 0 < T) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    ¬ IsUnit (closedLoopTrajCov A B K T) := by
  let idx₀ : TrajIdx T n m := Sum.inr (⟨0, hT⟩, ⟨0, hm⟩)
  let v : TrajIdx T n m → ℝ := Pi.single idx₀ 1
  have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrFun h idx₀; simp [v] at h0
  have hker : closedLoopTrajCov A B K T *ᵥ v = 0 := by
    have htr : (closedLoopNoiseMapMat A B K T)ᵀ *ᵥ v = 0 := by
      funext j
      simp [v, idx₀, closedLoopNoiseMapMat, noiseToTrajCLM_apply, closedLoopTrajectory_def,
        packTrajectory_inr, closedLoopControl_def, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [closedLoopTrajCov_def, ← Matrix.mulVec_mulVec, htr, Matrix.mulVec_zero]
  rintro ⟨U, hU⟩
  have h1 : (↑U⁻¹ : Matrix (TrajIdx T n m) (TrajIdx T n m) ℝ) * closedLoopTrajCov A B K T = 1 := by
    rw [← hU, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinv := congrArg (fun M ↦ M *ᵥ v) h1
  rw [← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero, Matrix.one_mulVec] at hinv
  exact hv_ne hinv.symm

end MahalanobisErrata

/-! ### Sharp repaired contraction theorems -/

section RepairedContraction

variable {n m : ℕ}

/-- **Sharp Repair 1 (Terminal Euclidean contraction)**: for $\mu \in \mathcal{S}$ (such as
$\mu_{\mathcal{T}|\mathcal{E}}$) and schedule `(C1)` ($\beta_0 = 0$) with $L \ge 1$, the
terminal projection satisfies $\|\tau'_0 - \mu\|^2 \le \|\hat{\tau}_0 - \mu\|^2$, with strict
inequality whenever $\hat{\tau}_0 \notin \mathcal{S}$. -/
theorem norm_sub_mean_terminal_le (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) {L : ℕ} (hL : 0 < L)
    (μθ : EuclideanSpace ℝ (TrajIdx T n m) → ℕ → EuclideanSpace ℝ (TrajIdx T n m))
    {β : ℕ → ℝ} (hβ : IsVarianceSchedule L β)
    (ε : ℕ → EuclideanSpace ℝ (TrajIdx T n m)) (τInit : EuclideanSpace ℝ (TrajIdx T n m))
    {μ : EuclideanSpace ℝ (TrajIdx T n m)} (hμ : μ ∈ admissibleSubspace A B T) :
    let τ1 := knownDynamicsDenoiseIter A B T L μθ β ε τInit (L - 1)
    let τHat0 := μθ τ1 1 + Real.sqrt (β 1) • ε 1
    let τ0 := knownDynamicsDenoiseIter A B T L μθ β ε τInit L
    ‖τ0 - μ‖ ^ 2 ≤ ‖τHat0 - μ‖ ^ 2 ∧
      (τHat0 ∉ admissibleSubspace A B T → ‖τ0 - μ‖ ^ 2 < ‖τHat0 - μ‖ ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  have h1 : k + 1 - k = 1 := by omega
  let τ1 := knownDynamicsDenoiseIter A B T (k + 1) μθ β ε τInit k
  let τHat0 := μθ τ1 1 + Real.sqrt (β 1) • ε 1
  have hτ0 : knownDynamicsDenoiseIter A B T (k + 1) μθ β ε τInit (k + 1) =
      behaviorProjector A B T τHat0 := by
    simp only [knownDynamicsDenoiseIter_succ, h1, Nat.sub_self, hβ.beta_zero, scaledProjector_zero]
    rfl
  rw [Nat.succ_sub_one]
  change ‖knownDynamicsDenoiseIter A B T (k + 1) μθ β ε τInit (k + 1) - μ‖ ^ 2 ≤
      ‖τHat0 - μ‖ ^ 2 ∧ (τHat0 ∉ admissibleSubspace A B T →
      ‖knownDynamicsDenoiseIter A B T (k + 1) μθ β ε τInit (k + 1) - μ‖ ^ 2 < ‖τHat0 - μ‖ ^ 2)
  rw [hτ0]
  have horth : inner ℝ (τHat0 - behaviorProjector A B T τHat0)
      (behaviorProjector A B T τHat0 - μ) = 0 :=
    (admissibleSubspace A B T).starProjection_inner_eq_zero τHat0 _
      (Submodule.sub_mem _ ((admissibleSubspace A B T).starProjection_apply_mem τHat0) hμ)
  have hpyth : ‖τHat0 - μ‖ ^ 2 = ‖τHat0 - behaviorProjector A B T τHat0‖ ^ 2 +
      ‖behaviorProjector A B T τHat0 - μ‖ ^ 2 := by
    rw [show τHat0 - μ = (τHat0 - behaviorProjector A B T τHat0) +
      (behaviorProjector A B T τHat0 - μ) by abel, norm_add_sq_real, horth]; ring
  refine ⟨by nlinarith [sq_nonneg ‖τHat0 - behaviorProjector A B T τHat0‖], fun hnot ↦ ?_⟩
  have hne : τHat0 - behaviorProjector A B T τHat0 ≠ 0 := fun hzero ↦
    hnot ((sub_eq_zero.mp hzero) ▸ (admissibleSubspace A B T).starProjection_apply_mem τHat0)
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hne)]

/-- **Sharp Repair 2 (Commuting precision operator)**: whenever $W \succeq 0$ commutes with
$P_{\mathcal{S}}$ (in particular for isotropic $W = c I$, $c \ge 0$) and $\mu \in \mathcal{S}$,
$d_M(P_{\mathcal{S}}\hat{\tau}; \mu, W) \le d_M(\hat{\tau}; \mu, W)$. -/
theorem mahalanobisSq_behaviorProjector_le_of_commute (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ)
    (W : EuclideanSpace ℝ (TrajIdx T n m) →L[ℝ] EuclideanSpace ℝ (TrajIdx T n m))
    (hW_pos : ∀ x, 0 ≤ inner ℝ x (W x))
    (hW_comm : W ∘L behaviorProjector A B T = behaviorProjector A B T ∘L W)
    {μ : EuclideanSpace ℝ (TrajIdx T n m)} (hμ : μ ∈ admissibleSubspace A B T)
    (τHat : EuclideanSpace ℝ (TrajIdx T n m)) :
    mahalanobisSqCLM W μ (behaviorProjector A B T τHat) ≤ mahalanobisSqCLM W μ τHat := by
  let S := admissibleSubspace A B T
  let P : EuclideanSpace ℝ (TrajIdx T n m) →L[ℝ] EuclideanSpace ℝ (TrajIdx T n m) :=
    S.starProjection
  have hcomm : W ∘L P = P ∘L W := hW_comm
  let ePerp := τHat - P τHat; let ePar := P τHat - μ
  have hP_ePerp : P ePerp = 0 := by
    have hidem : P (P τHat) = P τHat :=
      Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem τHat)
    simp [ePerp, hidem]
  have hP_ePar : P ePar = ePar := Submodule.starProjection_eq_self_iff.mpr
    (Submodule.sub_mem S (S.starProjection_apply_mem τHat) hμ)
  have hW_ePar_mem : W ePar ∈ S := by
    have hca := DFunLike.congr_fun hcomm ePar
    simp only [ContinuousLinearMap.comp_apply, hP_ePar] at hca
    rw [hca]; exact S.starProjection_apply_mem (W ePar)
  have horth1 : inner ℝ ePerp (W ePar) = 0 :=
    S.starProjection_inner_eq_zero τHat (W ePar) hW_ePar_mem
  have horth2 : inner ℝ ePar (W ePerp) = 0 := by
    have hca := DFunLike.congr_fun hcomm ePerp
    simp only [ContinuousLinearMap.comp_apply, hP_ePerp, map_zero] at hca
    have hself : inner ℝ (P ePar) (W ePerp) = inner ℝ ePar (P (W ePerp)) :=
      (isSelfAdjoint_starProjection S).isSymmetric ePar (W ePerp)
    rw [← hP_ePar, hself, ← hca, inner_zero_right]
  simp only [mahalanobisSqCLM_def]
  change inner ℝ ePar (W ePar) ≤ inner ℝ (τHat - μ) (W (τHat - μ))
  rw [show τHat - μ = ePerp + ePar by simp only [ePerp, ePar]; abel, map_add, inner_add_left,
    inner_add_right, inner_add_right, horth1, horth2]
  linarith [hW_pos ePerp]

/-- Isotropic specialization $W = c I$ ($c \ge 0$) of
`mahalanobisSq_behaviorProjector_le_of_commute`. -/
theorem mahalanobisSq_behaviorProjector_le_isotropic (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ) {c : ℝ} (hc : 0 ≤ c)
    {μ : EuclideanSpace ℝ (TrajIdx T n m)} (hμ : μ ∈ admissibleSubspace A B T)
    (τHat : EuclideanSpace ℝ (TrajIdx T n m)) :
    mahalanobisSqCLM (c • ContinuousLinearMap.id ℝ _) μ (behaviorProjector A B T τHat) ≤
      mahalanobisSqCLM (c • ContinuousLinearMap.id ℝ _) μ τHat := by
  refine mahalanobisSq_behaviorProjector_le_of_commute A B T _ ?_ ?_ hμ τHat
  · intro x; simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right]
    exact mul_nonneg hc real_inner_self_nonneg
  · ext x; simp

/-- **Sharp Repair 3a (Abstract $W$-orthogonal projection contraction)**: for any symmetric
positive operator $W \succeq 0$, $\mu \in \mathcal{S}$, and $W$-orthogonal projection
$\tau_{\mathrm{proj}} \in \mathcal{S}$, $d_M(\tau_{\mathrm{proj}}; \mu, W) \le
d_M(\hat{\tau}; \mu, W)$. -/
theorem mahalanobisSqCLM_weightedProjector_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : E →L[ℝ] E)
    (hW_symm : ∀ x y, inner ℝ x (W y) = inner ℝ y (W x))
    (hW_pos : ∀ x, 0 ≤ inner ℝ x (W x))
    (S : Submodule ℝ E) {μ : E} (hμ : μ ∈ S)
    {τHat τProj : E} (hProj_mem : τProj ∈ S)
    (hProj_orth : ∀ s ∈ S, inner ℝ (τHat - τProj) (W s) = 0) :
    mahalanobisSqCLM W μ τProj ≤ mahalanobisSqCLM W μ τHat := by
  have h1 : inner ℝ (τHat - τProj) (W (τProj - μ)) = 0 :=
    hProj_orth _ (Submodule.sub_mem S hProj_mem hμ)
  have h2 : inner ℝ (τProj - μ) (W (τHat - τProj)) = 0 := by rw [hW_symm]; exact h1
  simp only [mahalanobisSqCLM_def]
  rw [show τHat - μ = (τHat - τProj) + (τProj - μ) by abel, map_add, inner_add_left,
    inner_add_right, inner_add_right, h1, h2]
  linarith [hW_pos (τHat - τProj)]

/-- Spectral square-root whitening equivalence $R : \mathbb{R}^d \simeq_L \mathbb{R}^d$ for a
positive definite matrix $W \succ 0$, satisfying $u^\top W v = \langle R u, R v \rangle$. -/
noncomputable def posDefWhiteningCLE {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (hW : W.PosDef) : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  let b := hW.isHermitian.eigenvectorBasis
  let d : ι → ℝ := fun j ↦ Real.sqrt (hW.isHermitian.eigenvalues j)
  let scale : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.piCongrRight fun j ↦
      LinearEquiv.smulOfNeZero ℝ ℝ (d j) (ne_of_gt (Real.sqrt_pos.mpr (hW.eigenvalues_pos j)))
  (b.repr.toLinearEquiv.trans
    ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).trans
      (scale.trans (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm))).toContinuousLinearEquiv

private lemma posDefWhiteningCLE_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (hW : W.PosDef) (u v : EuclideanSpace ℝ ι) :
    inner ℝ (posDefWhiteningCLE W hW u) (posDefWhiteningCLE W hW v) =
      star u.ofLp ⬝ᵥ (W *ᵥ v.ofLp) := by
  set hH := hW.isHermitian; set b := hH.eigenvectorBasis
  have hlhs :
      inner ℝ (posDefWhiteningCLE W hW u) (posDefWhiteningCLE W hW v) =
        ∑ j : ι, hH.eigenvalues j * b.repr u j * b.repr v j := by
    dsimp only [posDefWhiteningCLE]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq : Real.sqrt (hH.eigenvalues j) * Real.sqrt (hH.eigenvalues j) = hH.eigenvalues j :=
      Real.mul_self_sqrt (le_of_lt (hW.eigenvalues_pos j))
    calc Real.sqrt (hH.eigenvalues j) * b.repr v j * (Real.sqrt (hH.eigenvalues j) * b.repr u j)
        = (Real.sqrt (hH.eigenvalues j) * Real.sqrt (hH.eigenvalues j)) *
            b.repr u j * b.repr v j := by ring
      _ = hH.eigenvalues j * b.repr u j * b.repr v j := by rw [hsq]
  have hWv : W *ᵥ v.ofLp = ∑ j : ι, (hH.eigenvalues j * b.repr v j) • (b j).ofLp := by
    conv_lhs => rw [(b.sum_repr v).symm, WithLp.ofLp_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis j, smul_smul, mul_comm]
  have hrhs :
      star u.ofLp ⬝ᵥ (W *ᵥ v.ofLp) = ∑ j : ι, hH.eigenvalues j * b.repr u j * b.repr v j := by
    rw [hWv, dotProduct_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
    have hinner_bj : star u.ofLp ⬝ᵥ (b j).ofLp = b.repr u j := by
      have hb : (b.repr u).ofLp j = inner ℝ (b j) u := b.repr_apply_apply u j
      simpa [EuclideanSpace.inner_eq_star_dotProduct] using hb.symm
    rw [hinner_bj]; ring
  rw [hlhs, hrhs]

/-- The $W$-weighted orthogonal projector $P_{\mathcal{S}}^W$ onto `admissibleSubspace A B T`
for a symmetric positive definite precision matrix $W \succ 0$. -/
noncomputable def weightedBehaviorProjector (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ)
    (W : Matrix (TrajIdx T n m) (TrajIdx T n m) ℝ) (hW : W.PosDef) :
    EuclideanSpace ℝ (TrajIdx T n m) →L[ℝ] EuclideanSpace ℝ (TrajIdx T n m) :=
  let R := posDefWhiteningCLE W hW
  let S' : Submodule ℝ (EuclideanSpace ℝ (TrajIdx T n m)) :=
    (admissibleSubspace A B T).map R.toLinearMap
  have : CompleteSpace S' := Submodule.isClosed_of_finiteDimensional S' |>.completeSpace_coe
  R.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    S'.starProjection ∘L R.toContinuousLinearMap

/-- **Sharp Repair 3b (Unconditional Mahalanobis contraction under $P_{\mathcal{S}}^W$)**: for
any positive definite precision matrix $W \succ 0$ and $\mu \in \mathcal{S}$, the $W$-orthogonal
projection $\tau'_W = P_{\mathcal{S}}^W \hat{\tau}$ lies in $\mathcal{S}$ and satisfies
$d_M(\tau'_W; \mu, W) \le d_M(\hat{\tau}; \mu, W)$, with strict inequality when
$\hat{\tau} \notin \mathcal{S}$. -/
theorem mahalanobisSq_weightedBehaviorProjector_le (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℕ)
    (W : Matrix (TrajIdx T n m) (TrajIdx T n m) ℝ) (hW : W.PosDef)
    {μ : EuclideanSpace ℝ (TrajIdx T n m)} (hμ : μ ∈ admissibleSubspace A B T)
    (τHat : EuclideanSpace ℝ (TrajIdx T n m)) :
    let τProj := weightedBehaviorProjector A B T W hW τHat
    τProj ∈ admissibleSubspace A B T ∧ mahalanobisSq W μ τProj ≤ mahalanobisSq W μ τHat ∧
      (τHat ∉ admissibleSubspace A B T → mahalanobisSq W μ τProj < mahalanobisSq W μ τHat) := by
  let R := posDefWhiteningCLE W hW
  let S' : Submodule ℝ (EuclideanSpace ℝ (TrajIdx T n m)) :=
    (admissibleSubspace A B T).map R.toLinearMap
  have : CompleteSpace S' := Submodule.isClosed_of_finiteDimensional S' |>.completeSpace_coe
  let τProj := weightedBehaviorProjector A B T W hW τHat
  have hProj_def : τProj = R.symm (S'.starProjection (R τHat)) := rfl
  have hR_Proj : R τProj = S'.starProjection (R τHat) := by
    rw [hProj_def, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨y, hy_mem, hy_eq⟩ := Submodule.mem_map.mp (S'.starProjection_apply_mem (R τHat))
  have hProj_mem : τProj ∈ admissibleSubspace A B T := by
    have : τProj = y := by rw [hProj_def, ← hy_eq]; exact R.symm_apply_apply y
    rwa [this]
  have hsq_norm : ∀ a b : EuclideanSpace ℝ (TrajIdx T n m),
      mahalanobisSq W a b = ‖R (b - a)‖ ^ 2 := fun a b ↦ by
    rw [mahalanobisSq_def, ← WithLp.ofLp_sub, ← posDefWhiteningCLE_inner W hW,
      real_inner_self_eq_norm_sq]
  have horth : inner ℝ (R τHat - S'.starProjection (R τHat))
      (S'.starProjection (R τHat) - R μ) = 0 :=
    S'.starProjection_inner_eq_zero (R τHat) _
      (Submodule.sub_mem S' (S'.starProjection_apply_mem (R τHat))
        (Submodule.mem_map.mpr ⟨μ, hμ, rfl⟩))
  have hpyth : mahalanobisSq W μ τHat = mahalanobisSq W τProj τHat + mahalanobisSq W μ τProj := by
    rw [hsq_norm, hsq_norm, hsq_norm, map_sub, map_sub, map_sub, hR_Proj,
      show R τHat - R μ = (R τHat - S'.starProjection (R τHat)) +
        (S'.starProjection (R τHat) - R μ) by abel, norm_add_sq_real, horth]; ring
  have hnonneg : 0 ≤ mahalanobisSq W τProj τHat := by rw [hsq_norm]; exact sq_nonneg _
  refine ⟨hProj_mem, by linarith, fun hnot ↦ ?_⟩
  have hne : τHat.ofLp - τProj.ofLp ≠ 0 := fun hzero ↦ by
    have heq : τProj = τHat := by ext idx; exact (sub_eq_zero.mp (congrFun hzero idx)).symm
    exact hnot (heq ▸ hProj_mem)
  have hpos : 0 < mahalanobisSq W τProj τHat := hW.dotProduct_mulVec_pos hne
  linarith

end RepairedContraction

end Papers.arxiv_2504_00236
