module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijeet, Mohamed Naveed Gul Mohamed,
   Aayushman Sharma, Suman Chakravorty, "Optimal Control with Lyapunov Stability Guarantees for
   Space Applications", arXiv:2510.08854 (v1), https://arxiv.org/abs/2510.08854v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_08854/README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.InfiniteHorizonBellman
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2510_08854.BellmanCLF

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linearization, Spectral DARE Positivity, and Local Nonlinear LQR Invariance

Formalization of the linearization and local LQR terminal-region foundations in Section 2.1
(`\label{sec:background}`, Eq. `\eqref{eq.terminal_lqr}`, and Assumption 3
`\label{assump.3 linear controllability}`) of Abhijeet, Mohamed Naveed Gul Mohamed, Aayushman
Sharma, and Suman Chakravorty, *Optimal Control with Lyapunov Stability Guarantees for Space
Applications* (`arXiv:2510.08854`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Jacobian linearization and second-order cost expansion around `(0, 0)`**:
   `linearizedStateMatrix`, `linearizedInputMatrix`, `LinearizationControllable`, directional
   Fréchet derivative `fderiv_uncurry_zero_apply`, first-order stationarity
   `CostPositiveDefinite.fderiv_zero_eq_zero`, second-order directional nonnegativity
   `CostPositiveDefinite.secondDeriv_dir_nonneg`, and symmetric positive-semidefinite quadratic
   expansion matrices `Q_of_cost`, `R_of_cost`, and `quadraticExpansionMatrices_of_cost`.
2. **Spectral factorization and DARE existence/uniqueness for general `Q.PosDef`**:
   `exists_invertible_transpose_mul_self_of_posDef` via the real spectral theorem and eigenvalue
   positivity, `isObservable_of_isUnit`, and `existsUnique_posDef_dare_of_posDef` removing the
   explicit `Cᵀ * C` and observability hypotheses.
3. **Second-order Taylor remainder bound and local nonlinear LQR ellipsoidal invariance**:
   `norm_sub_fderiv_zero_le_of_contDiffAt` for `ContDiffAt ℝ 2` maps between normed spaces and
   `local_nonlinear_lqr_ellipsoid_invariant_of_contDiff` establishing positive invariance and
   strict Lyapunov decrease on small sublevel ellipsoids `Ω_M = {x | xᵀ P x ≤ M}` for smooth
   nonlinear dynamics `f` with `f 0 0 = 0`.
4. **Non-degenerate smooth nonlinear witness**: `nonlinearOscillatorStep` and
   `nonlinearOscillatorStep_local_lqr_nonvacuous` verifying joint satisfiability on a 2-state
   nonlinear discrete-time oscillator with non-diagonal stage cost `Q`.
-/

public section

open Filter Matrix
open scoped Topology Matrix

namespace Papers.arxiv_2510_08854

/-! ### 1. Linearization of discrete-time nonlinear dynamics around `(0, 0)` -/

section Linearization

variable {n m : Type*}

/-- State Jacobian matrix `A = D_x f(0, 0) : Matrix n n ℝ` of discrete-time nonlinear dynamics
`f : (n → ℝ) → (m → ℝ) → (n → ℝ)` around `(0, 0)`. -/
noncomputable def linearizedStateMatrix [Fintype n] [DecidableEq n]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) : Matrix n n ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun x ↦ f x 0) 0)

/-- Definitional characterization of `linearizedStateMatrix`. -/
theorem linearizedStateMatrix_def [Fintype n] [DecidableEq n]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) :
    linearizedStateMatrix f = LinearMap.toMatrix' (fderiv ℝ (fun x ↦ f x 0) 0) := by
  unfold linearizedStateMatrix; rfl

/-- Entrywise evaluation of `linearizedStateMatrix`. -/
@[simp, grind =]
lemma linearizedStateMatrix_apply [Fintype n] [DecidableEq n]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (i j : n) :
    linearizedStateMatrix f i j = (fderiv ℝ (fun x ↦ f x 0) 0) (Pi.single j 1) i := by
  rw [linearizedStateMatrix_def, LinearMap.toMatrix'_apply]
  rfl

/-- Matrix-vector product `linearizedStateMatrix f *ᵥ x` equals the Fréchet derivative
`fderiv ℝ (fun z ↦ f z 0) 0 x`. -/
theorem linearizedStateMatrix_mulVec [Fintype n] [DecidableEq n]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (x : n → ℝ) :
    linearizedStateMatrix f *ᵥ x = fderiv ℝ (fun z ↦ f z 0) 0 x := by
  rw [linearizedStateMatrix_def]
  exact LinearMap.toMatrix'_mulVec (fderiv ℝ (fun z ↦ f z 0) 0 : (n → ℝ) →ₗ[ℝ] (n → ℝ)) x

/-- Input Jacobian matrix `B = D_u f(0, 0) : Matrix n m ℝ` of discrete-time nonlinear dynamics
`f : (n → ℝ) → (m → ℝ) → (n → ℝ)` around `(0, 0)`. -/
noncomputable def linearizedInputMatrix [Fintype m] [DecidableEq m]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) : Matrix n m ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun u ↦ f 0 u) 0)

/-- Definitional characterization of `linearizedInputMatrix`. -/
theorem linearizedInputMatrix_def [Fintype m] [DecidableEq m]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) :
    linearizedInputMatrix f = LinearMap.toMatrix' (fderiv ℝ (fun u ↦ f 0 u) 0) := by
  unfold linearizedInputMatrix; rfl

/-- Entrywise evaluation of `linearizedInputMatrix`. -/
@[simp, grind =]
lemma linearizedInputMatrix_apply [Fintype m] [DecidableEq m]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (i : n) (j : m) :
    linearizedInputMatrix f i j = (fderiv ℝ (fun u ↦ f 0 u) 0) (Pi.single j 1) i := by
  rw [linearizedInputMatrix_def, LinearMap.toMatrix'_apply]
  rfl

/-- Matrix-vector product `linearizedInputMatrix f *ᵥ u` equals the Fréchet derivative
`fderiv ℝ (fun v ↦ f 0 v) 0 u`. -/
theorem linearizedInputMatrix_mulVec [Fintype m] [DecidableEq m]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) (u : m → ℝ) :
    linearizedInputMatrix f *ᵥ u = fderiv ℝ (fun v ↦ f 0 v) 0 u := by
  rw [linearizedInputMatrix_def]
  exact LinearMap.toMatrix'_mulVec (fderiv ℝ (fun v ↦ f 0 v) 0 : (m → ℝ) →ₗ[ℝ] (n → ℝ)) u

/-- Assumption 3: controllability of the Jacobian
linearization `(linearizedStateMatrix f, linearizedInputMatrix f)` around `(0, 0)`. -/
def LinearizationControllable [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) : Prop :=
  Matrix.IsControllable (linearizedStateMatrix f) (linearizedInputMatrix f)

/-- Definitional unfolding of `LinearizationControllable`. -/
theorem linearizationControllable_def [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (f : (n → ℝ) → (m → ℝ) → (n → ℝ)) :
    LinearizationControllable f =
      Matrix.IsControllable (linearizedStateMatrix f) (linearizedInputMatrix f) := by
  unfold LinearizationControllable; rfl

/-- Decomposition of the joint Fréchet derivative `fderiv ℝ (Function.uncurry f) (0, 0) (x, u)` into
`linearizedStateMatrix f *ᵥ x + linearizedInputMatrix f *ᵥ u`. -/
theorem fderiv_uncurry_zero_apply [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (0, 0)) (x : n → ℝ) (u : m → ℝ) :
    fderiv ℝ (Function.uncurry f) (0, 0) (x, u) =
      linearizedStateMatrix f *ᵥ x + linearizedInputMatrix f *ᵥ u := by
  let inl : (n → ℝ) →L[ℝ] (n → ℝ) × (m → ℝ) := ContinuousLinearMap.inl ℝ (n → ℝ) (m → ℝ)
  let inr : (m → ℝ) →L[ℝ] (n → ℝ) × (m → ℝ) := ContinuousLinearMap.inr ℝ (n → ℝ) (m → ℝ)
  have hA : fderiv ℝ (fun z ↦ f z 0) 0 = (fderiv ℝ (Function.uncurry f) (0, 0)).comp inl := by
    simpa [Function.comp_def, inl] using
      (hf.hasFDerivAt.comp (0 : n → ℝ) inl.hasFDerivAt).fderiv
  have hB : fderiv ℝ (fun v ↦ f 0 v) 0 = (fderiv ℝ (Function.uncurry f) (0, 0)).comp inr := by
    simpa [Function.comp_def, inr] using
      (hf.hasFDerivAt.comp (0 : m → ℝ) inr.hasFDerivAt).fderiv
  rw [linearizedStateMatrix_mulVec, linearizedInputMatrix_mulVec, hA, hB]
  simp only [ContinuousLinearMap.comp_apply, inl, inr, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  rw [← map_add]
  simp

/-- Assumption 1 first-order stationarity: any `CostPositiveDefinite`
stage cost differentiable at `(0, 0)` has vanishing joint and partial Fréchet derivatives at
`(0, 0)`. -/
theorem CostPositiveDefinite.fderiv_zero_eq_zero [Finite n] [Finite m]
    {c : (n → ℝ) → (m → ℝ) → ℝ} (hc : CostPositiveDefinite c)
    (hdiff : DifferentiableAt ℝ (Function.uncurry c) (0, 0)) :
    HasFDerivAt (Function.uncurry c) (0 : ((n → ℝ) × (m → ℝ)) →L[ℝ] ℝ) (0, 0) ∧
      HasFDerivAt (fun x ↦ c x 0) (0 : (n → ℝ) →L[ℝ] ℝ) 0 ∧
      HasFDerivAt (fun u ↦ c 0 u) (0 : (m → ℝ) →L[ℝ] ℝ) 0 := by
  let _ := Fintype.ofFinite n
  let _ := Fintype.ofFinite m
  have hc0 : c 0 0 = 0 := (costPositiveDefinite_def c ▸ hc).1
  have hjoint : fderiv ℝ (Function.uncurry c) (0, 0) = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨x, u⟩
    let γ : ℝ → (n → ℝ) × (m → ℝ) := fun t ↦ t • (x, u)
    have hγ : HasDerivAt γ (x, u) 0 := by
      simpa [γ] using (hasDerivAt_id (0 : ℝ)).smul_const (x, u)
    have hcomp : HasDerivAt (Function.uncurry c ∘ γ)
        (fderiv ℝ (Function.uncurry c) (0, 0) (x, u)) 0 := by
      have h0 : γ 0 = (0, 0) := by simp [γ]
      have hfd : HasFDerivAt (Function.uncurry c) (fderiv ℝ (Function.uncurry c) (0, 0)) (γ 0) := by
        rw [h0]; exact hdiff.hasFDerivAt
      exact hfd.comp_hasDerivAt (0 : ℝ) hγ
    have hmin_t : IsLocalMin (Function.uncurry c ∘ γ) 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        change c (0 • x) (0 • u) ≤ c (t • x) (t • u)
        rw [zero_smul, zero_smul, hc0]
        exact hc.nonneg (t • x) (t • u)
    rw [← hcomp.deriv]
    exact hmin_t.deriv_eq_zero
  have hJ : HasFDerivAt (Function.uncurry c) (0 : ((n → ℝ) × (m → ℝ)) →L[ℝ] ℝ) (0, 0) := by
    simpa [hjoint] using hdiff.hasFDerivAt
  let inl : (n → ℝ) →L[ℝ] (n → ℝ) × (m → ℝ) := ContinuousLinearMap.inl ℝ (n → ℝ) (m → ℝ)
  let inr : (m → ℝ) →L[ℝ] (n → ℝ) × (m → ℝ) := ContinuousLinearMap.inr ℝ (n → ℝ) (m → ℝ)
  have hx : HasFDerivAt (fun x ↦ c x 0) (0 : (n → ℝ) →L[ℝ] ℝ) 0 := by
    simpa [Function.comp_def, inl, ContinuousLinearMap.zero_comp] using
      hJ.comp (0 : n → ℝ) inl.hasFDerivAt
  have hu : HasFDerivAt (fun u ↦ c 0 u) (0 : (m → ℝ) →L[ℝ] ℝ) 0 := by
    simpa [Function.comp_def, inr, ContinuousLinearMap.zero_comp] using
      hJ.comp (0 : m → ℝ) inr.hasFDerivAt
  exact ⟨hJ, hx, hu⟩

private lemma hasDerivAt_fderiv_dir [Fintype n] [Fintype m]
    {c : (n → ℝ) → (m → ℝ) → ℝ} (hdiff : ContDiffAt ℝ 2 (Function.uncurry c) (0, 0))
    (dx : n → ℝ) (du : m → ℝ) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ (Function.uncurry c) (t • (dx, du)) (dx, du))
      (fderiv ℝ (fun q ↦ fderiv ℝ (Function.uncurry c) q) (0, 0) (dx, du) (dx, du)) 0 := by
  let g := Function.uncurry c
  let p : (n → ℝ) × (m → ℝ) := (dx, du)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) (0, 0) :=
    (hdiff.fderiv_right_succ (n := 1)).differentiableAt (by decide)
  have hγ : HasDerivAt (fun t : ℝ ↦ t • p) p 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const p
  have h0_eq : (0 : ℝ) • p = (0, 0) := by rw [zero_smul]; rfl
  have hfd0 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (0, 0)) ((0 : ℝ) • p) := by
    rw [h0_eq]; exact hfd_diff.hasFDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
    ((ContinuousLinearMap.apply ℝ ℝ p).hasFDerivAt).comp_hasDerivAt 0
      (hfd0.comp_hasDerivAt 0 hγ)

/-- Assumption 1 second-order directional nonnegativity: if `c` is
`CostPositiveDefinite` and `C²` at `(0, 0)`, then the second directional derivative of `c` at
`(0, 0)` along any `(dx, du)` is nonnegative. -/
theorem CostPositiveDefinite.secondDeriv_dir_nonneg [Fintype n] [Fintype m]
    {c : (n → ℝ) → (m → ℝ) → ℝ} (hc : CostPositiveDefinite c)
    (hdiff : ContDiffAt ℝ 2 (Function.uncurry c) (0, 0)) (dx : n → ℝ) (du : m → ℝ) :
    0 ≤ deriv (fun t : ℝ ↦ fderiv ℝ (Function.uncurry c) (t • (dx, du)) (dx, du)) 0 := by
  let g := Function.uncurry c
  let p : (n → ℝ) × (m → ℝ) := (dx, du)
  let φ : ℝ → ℝ := fun t ↦ g (t • p)
  let φ' : ℝ → ℝ := fun t ↦ fderiv ℝ g (t • p) p
  have happ := hasDerivAt_fderiv_dir hdiff dx du
  rw [happ.deriv]; by_contra hlt; push Not at hlt
  have h0_eq : (0 : ℝ) • p = (0, 0) := by rw [zero_smul]; rfl
  have h0_deriv : φ' 0 = 0 := by
    have hfd0 := (CostPositiveDefinite.fderiv_zero_eq_zero hc
      (hdiff.differentiableAt (by decide))).1.fderiv
    simp [φ', g, h0_eq, hfd0]
  have hev_neg : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ * (φ' t - φ' 0) < 0 :=
    (happ.tendsto_slope_zero.congr fun t ↦
      by simp [φ', g, p, smul_eq_mul, Prod.zero_eq_mk]).eventually (gt_mem_nhds hlt)
  have ht_ev : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 g (t • p) := by
    have ht_cont : ContinuousAt (fun t : ℝ ↦ t • p) 0 := by fun_prop
    exact ht_cont.tendsto.eventually (by simpa [h0_eq] using hdiff.eventually (by decide))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  rw [Metric.eventually_nhds_iff] at ht_ev
  obtain ⟨r₁, hr₁, hball₁⟩ := hev_neg; obtain ⟨r₂, hr₂, hball₂⟩ := ht_ev
  let b : ℝ := min r₁ r₂ / 2
  have hb_pos : 0 < b := by positivity
  have hmin_pos : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hb_lt1 : b < r₁ := by dsimp [b]; linarith [min_le_left r₁ r₂]
  have hb_lt2 : b < r₂ := by dsimp [b]; linarith [min_le_right r₁ r₂]
  have hdiff_on : ∀ t ∈ Set.Icc (0 : ℝ) b, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hdist : dist t 0 < r₂ := by
      rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]; exact ht.2.trans_lt hb_lt2
    exact ((hball₂ hdist).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const p)
  obtain ⟨s, hs_mem, hs_slope⟩ := exists_hasDerivAt_eq_slope φ φ' hb_pos
    (fun t ht ↦ (hdiff_on t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ hdiff_on t ⟨ht.1.le, ht.2.le⟩
  have hs_neg : φ' s < 0 := by
    have hdist : dist s 0 < r₁ := by
      rw [Real.dist_0_eq_abs, abs_of_pos hs_mem.1]; exact hs_mem.2.trans hb_lt1
    have hinv : s⁻¹ * (φ' s - φ' 0) < 0 := hball₁ hdist hs_mem.1.ne'
    rw [h0_deriv, sub_zero] at hinv
    have hmul := mul_lt_mul_of_pos_left hinv hs_mem.1
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hs_mem.1.ne', one_mul] at hmul
  have hφ0 : φ 0 = 0 := by simp [φ, g, h0_eq, ((costPositiveDefinite_def c).mp hc).1]
  have hφb_neg : φ b < 0 := by
    have hmul := mul_lt_mul_of_pos_right hs_neg hb_pos
    rwa [hs_slope, hφ0, sub_zero, sub_zero, div_mul_cancel₀ _ hb_pos.ne', zero_mul] at hmul
  exact (hc.nonneg (b • dx) (b • du)).not_gt hφb_neg

/-- State Hessian quadratic-expansion matrix `Q = (1/2) D²_{xx} c(0, 0) : Matrix n n ℝ`
associated with a `C²` incremental stage cost `c`. -/
noncomputable def Q_of_cost [DecidableEq n]
    (c : (n → ℝ) → (m → ℝ) → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) *
    fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry c) p) (0, 0) (Pi.single i 1, 0) (Pi.single j 1, 0)

/-- Definitional characterization of `Q_of_cost`. -/
theorem Q_of_cost_def [DecidableEq n]
    (c : (n → ℝ) → (m → ℝ) → ℝ) :
    Q_of_cost c = Matrix.of fun i j ↦ (1 / 2 : ℝ) * fderiv ℝ (fun p ↦
      fderiv ℝ (Function.uncurry c) p) (0, 0) (Pi.single i 1, 0) (Pi.single j 1, 0) := by
  unfold Q_of_cost; rfl

/-- Entrywise evaluation of `Q_of_cost`. -/
@[simp, grind =]
lemma Q_of_cost_apply [DecidableEq n]
    (c : (n → ℝ) → (m → ℝ) → ℝ) (i j : n) :
    Q_of_cost c i j = (1 / 2 : ℝ) * fderiv ℝ (fun p ↦
      fderiv ℝ (Function.uncurry c) p) (0, 0) (Pi.single i 1, 0) (Pi.single j 1, 0) := by
  rw [Q_of_cost_def]; rfl

/-- Control Hessian quadratic-expansion matrix `R = (1/2) D²_{uu} c(0, 0) : Matrix m m ℝ`
associated with a `C²` incremental stage cost `c`. -/
noncomputable def R_of_cost [DecidableEq m]
    (c : (n → ℝ) → (m → ℝ) → ℝ) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) *
    fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry c) p) (0, 0) (0, Pi.single i 1) (0, Pi.single j 1)

/-- Definitional characterization of `R_of_cost`. -/
theorem R_of_cost_def [DecidableEq m]
    (c : (n → ℝ) → (m → ℝ) → ℝ) :
    R_of_cost c = Matrix.of fun i j ↦ (1 / 2 : ℝ) * fderiv ℝ (fun p ↦
      fderiv ℝ (Function.uncurry c) p) (0, 0) (0, Pi.single i 1) (0, Pi.single j 1) := by
  unfold R_of_cost; rfl

/-- Entrywise evaluation of `R_of_cost`. -/
@[simp, grind =]
lemma R_of_cost_apply [DecidableEq m]
    (c : (n → ℝ) → (m → ℝ) → ℝ) (i j : m) :
    R_of_cost c i j = (1 / 2 : ℝ) * fderiv ℝ (fun p ↦
      fderiv ℝ (Function.uncurry c) p) (0, 0) (0, Pi.single i 1) (0, Pi.single j 1) := by
  rw [R_of_cost_def]; rfl

/-- Quadratic-form identification `xᵀ (Q_of_cost c) y = (1/2) B₂ (x, 0) (y, 0)`. -/
theorem Q_of_cost_dotProduct_mulVec [Fintype n] [DecidableEq n]
    (c : (n → ℝ) → (m → ℝ) → ℝ) (x y : n → ℝ) :
    x ⬝ᵥ (Q_of_cost c *ᵥ y) = (1 / 2 : ℝ) *
      fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry c) p) (0, 0) (x, 0) (y, 0) := by
  let B₂ := fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry c) p) (0, 0)
  have hx : (x, (0 : m → ℝ)) = ∑ i : n, x i • (Pi.single i (1 : ℝ), (0 : m → ℝ)) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  have hy : (y, (0 : m → ℝ)) = ∑ j : n, y j • (Pi.single j (1 : ℝ), (0 : m → ℝ)) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  change x ⬝ᵥ (Q_of_cost c *ᵥ y) = (1 / 2 : ℝ) * B₂ (x, 0) (y, 0)
  rw [hx]; simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  simp_rw [hy, map_sum, map_smul, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, Q_of_cost_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic-form identification `uᵀ (R_of_cost c) v = (1/2) B₂ (0, u) (0, v)`. -/
theorem R_of_cost_dotProduct_mulVec [Fintype m] [DecidableEq m]
    (c : (n → ℝ) → (m → ℝ) → ℝ) (u v : m → ℝ) :
    u ⬝ᵥ (R_of_cost c *ᵥ v) = (1 / 2 : ℝ) *
      fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry c) p) (0, 0) (0, u) (0, v) := by
  let B₂ := fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry c) p) (0, 0)
  have hu : ((0 : n → ℝ), u) = ∑ i : m, u i • ((0 : n → ℝ), Pi.single i (1 : ℝ)) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  have hv : ((0 : n → ℝ), v) = ∑ j : m, v j • ((0 : n → ℝ), Pi.single j (1 : ℝ)) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  change u ⬝ᵥ (R_of_cost c *ᵥ v) = (1 / 2 : ℝ) * B₂ (0, u) (0, v)
  rw [hu]; simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  simp_rw [hv, map_sum, map_smul, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, R_of_cost_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Assumption 1 quadratic-expansion matrices**: when `c` satisfies
`CostPositiveDefinite c` and is `C²` at `(0, 0)`, the Hessian matrices `Q_of_cost c` and
`R_of_cost c` representing `(1/2) D²_{xx} c(0, 0)` and `(1/2) D²_{uu} c(0, 0)` are symmetric and
positive semidefinite (`PosSemidef`). -/
theorem quadraticExpansionMatrices_of_cost [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {c : (n → ℝ) → (m → ℝ) → ℝ} (hc : CostPositiveDefinite c)
    (hdiff : ContDiffAt ℝ 2 (Function.uncurry c) (0, 0)) :
    (Q_of_cost c).IsSymm ∧ (R_of_cost c).IsSymm ∧
      (Q_of_cost c).PosSemidef ∧ (R_of_cost c).PosSemidef := by
  have hsymm := hdiff.isSymmSndFDerivAt (by simp)
  have hQ_symm : (Q_of_cost c).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Q_of_cost_apply]
    rw [hsymm.eq (Pi.single j 1, (0 : m → ℝ)) (Pi.single i 1, (0 : m → ℝ))]
  have hR_symm : (R_of_cost c).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, R_of_cost_apply]
    rw [hsymm.eq ((0 : n → ℝ), Pi.single j 1) ((0 : n → ℝ), Pi.single i 1)]
  have hQ_herm : (Q_of_cost c).IsHermitian := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ_symm.eq
  have hR_herm : (R_of_cost c).IsHermitian := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hR_symm.eq
  refine ⟨hQ_symm, hR_symm, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQ_herm fun x ↦ ?_,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hR_herm fun u ↦ ?_⟩
  · simp only [star_trivial, Q_of_cost_dotProduct_mulVec, ← (hasDerivAt_fderiv_dir hdiff x 0).deriv]
    exact mul_nonneg (by norm_num) (CostPositiveDefinite.secondDeriv_dir_nonneg hc hdiff x 0)
  · simp only [star_trivial, R_of_cost_dotProduct_mulVec, ← (hasDerivAt_fderiv_dir hdiff 0 u).deriv]
    exact mul_nonneg (by norm_num) (CostPositiveDefinite.secondDeriv_dir_nonneg hc hdiff 0 u)

end Linearization

/-! ### 2. Spectral square-root factorization and DARE existence/uniqueness for `Q.PosDef` -/

section SpectralDARE

variable {n m : Type*}

/-- **Spectral square-root factorization**: every real positive-definite matrix `Q : Matrix n n ℝ`
factors as `Q = Cᵀ * C` for an invertible square matrix `C : Matrix n n ℝ`. -/
theorem exists_invertible_transpose_mul_self_of_posDef [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ C : Matrix n n ℝ, IsUnit C ∧ Cᵀ * C = Q := by
  let U := hQ.isHermitian.eigenvectorUnitary
  let U₀ : Matrix n n ℝ := (U : Matrix n n ℝ)
  let d : n → ℝ := fun i ↦ √(hQ.isHermitian.eigenvalues i)
  let dinv : n → ℝ := fun i ↦ (√(hQ.isHermitian.eigenvalues i))⁻¹
  let Dsqrt : Matrix n n ℝ := diagonal d
  let Dinv : Matrix n n ℝ := diagonal dinv
  have hd_pos : ∀ i : n, 0 < d i := fun i ↦ Real.sqrt_pos.mpr (hQ.eigenvalues_pos i)
  have hD_mul : Dsqrt * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Dsqrt, Dinv, d, dinv, mul_inv_cancel₀ (hd_pos i).ne']
    · simp [Dsqrt, Dinv, hij]
  have hDinv_mul : Dinv * Dsqrt = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Dsqrt, Dinv, d, dinv, inv_mul_cancel₀ (hd_pos i).ne']
    · simp [Dsqrt, Dinv, hij]
  have hD_unit : IsUnit Dsqrt := ⟨⟨Dsqrt, Dinv, hD_mul, hDinv_mul⟩, rfl⟩
  have hU_mul : U₀ * U₀ᵀ = 1 := by
    have h1 := Unitary.coe_mul_star_self U
    simpa [U₀, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h1
  have hUt_mul : U₀ᵀ * U₀ = 1 := by
    have h1 := Unitary.coe_star_mul_self U
    simpa [U₀, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h1
  have hUt_unit : IsUnit U₀ᵀ := ⟨⟨U₀ᵀ, U₀, hUt_mul, hU_mul⟩, rfl⟩
  refine ⟨Dsqrt * U₀ᵀ, hD_unit.mul hUt_unit, ?_⟩
  have hD_sq : Dsqrt * Dsqrt = diagonal hQ.isHermitian.eigenvalues := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Dsqrt, d, Real.mul_self_sqrt (hQ.eigenvalues_pos i).le]
    · simp [Dsqrt, hij]
  calc
    (Dsqrt * U₀ᵀ)ᵀ * (Dsqrt * U₀ᵀ)
      = (U₀ * Dsqrtᵀ) * (Dsqrt * U₀ᵀ) := by rw [transpose_mul, transpose_transpose]
    _ = U₀ * (Dsqrt * Dsqrt) * U₀ᵀ := by
      dsimp [Dsqrt]
      rw [diagonal_transpose]
      simp only [Matrix.mul_assoc]
    _ = U₀ * diagonal hQ.isHermitian.eigenvalues * star U₀ := by
      rw [hD_sq, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    _ = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U
          (diagonal (RCLike.ofReal ∘ hQ.isHermitian.eigenvalues)) := by
      rw [Unitary.conjStarAlgAut_apply]
      rfl
    _ = Q := hQ.isHermitian.spectral_theorem.symm

/-- Any invertible output matrix `C : Matrix n n ℝ` renders `(A, C)` observable. -/
theorem isObservable_of_isUnit [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {C : Matrix n n ℝ} (hC : IsUnit C) :
    Matrix.IsObservable A C := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have h0 : C *ᵥ x = 0 := by simpa using hx 0
  calc
    x = 1 *ᵥ x := (one_mulVec x).symm
    _ = (C⁻¹ * C) *ᵥ x := by
      rw [Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hC)]
    _ = C⁻¹ *ᵥ (C *ᵥ x) := (mulVec_mulVec x C⁻¹ C).symm
    _ = 0 := by rw [h0, mulVec_zero]

/-- **DARE existence and uniqueness for arbitrary `Q.PosDef`**: if `(A, B)` is controllable,
`Q.PosDef`, and `R.PosDef`, then there exists a unique stabilizing DARE solution `P`
(`Matrix.IsStabilizingDARE A B Q R P`), and `P` is strictly positive definite (`P.PosDef`). -/
theorem existsUnique_posDef_dare_of_posDef [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hctrl : Matrix.IsControllable A B) :
    ∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R P ∧ P.PosDef := by
  obtain ⟨C, hC_unit, rfl⟩ := exists_invertible_transpose_mul_self_of_posDef hQ
  exact existsUnique_posDef_dare_of_isControllable hR hctrl (isObservable_of_isUnit A hC_unit)

end SpectralDARE

/-! ### 3. Second-order Taylor remainder bound and local nonlinear LQR invariance -/

section SmoothLocalLQR

variable {n m : Type*}

/-- **Second-order Taylor remainder bound at `0`**: if `g : E → F` between real normed spaces
satisfies `g 0 = 0` and `ContDiffAt ℝ 2 g 0`, then there exist `r > 0` and `C ≥ 0` such that
`‖g z - fderiv ℝ g 0 z‖ ≤ C * ‖z‖ ^ 2` for all `z` with `‖z‖ ≤ r`. -/
theorem norm_sub_fderiv_zero_le_of_contDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg0 : g 0 = 0) (hg : ContDiffAt ℝ 2 g 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ z : E, ‖z‖ ≤ r → ‖g z - fderiv ℝ g 0 z‖ ≤ C * ‖z‖ ^ 2 := by
  have hg_ev : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 2 g y := hg.eventually (by decide)
  rw [Metric.nhds_basis_closedBall.eventually_iff] at hg_ev
  obtain ⟨r₁, hr₁, hball₁⟩ := hg_ev
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
    (hg.fderiv_right_succ (n := 1)).differentiableAt (by decide)
  have hO := hfderiv_diff.hasFDerivAt.isBigO_sub
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C₀, hC₀⟩ := hO
  rw [Metric.nhds_basis_closedBall.eventually_iff] at hC₀
  obtain ⟨r₂, hr₂, hball₂⟩ := hC₀
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, max C₀ 0, le_max_right _ _, fun z hz ↦ ?_⟩
  let h : E → F := fun x ↦ g x - fderiv ℝ g 0 x
  have hh0 : h 0 = 0 := by simp [h, hg0]
  have hh_deriv : ∀ x ∈ Metric.closedBall (0 : E) ‖z‖,
      HasFDerivWithinAt h (fderiv ℝ g x - fderiv ℝ g 0) (Metric.closedBall (0 : E) ‖z‖) x := by
    intro x hx
    have hx_le : ‖x‖ ≤ ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hxr₁ : x ∈ Metric.closedBall (0 : E) r₁ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_le.trans (hz.trans (min_le_left _ _))
    have hxg : DifferentiableAt ℝ g x := (hball₁ hxr₁).differentiableAt (by decide)
    exact (hxg.hasFDerivAt.sub (fderiv ℝ g 0).hasFDerivAt).hasFDerivWithinAt
  have hh_bound : ∀ x ∈ Metric.closedBall (0 : E) ‖z‖,
      ‖fderiv ℝ g x - fderiv ℝ g 0‖ ≤ max C₀ 0 * ‖z‖ := by
    intro x hx
    have hx_le : ‖x‖ ≤ ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hxr₂ : x ∈ Metric.closedBall (0 : E) r₂ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_le.trans (hz.trans (min_le_right _ _))
    calc
      ‖fderiv ℝ g x - fderiv ℝ g 0‖ ≤ C₀ * ‖x - 0‖ := hball₂ hxr₂
      _ = C₀ * ‖x‖ := by rw [sub_zero]
      _ ≤ max C₀ 0 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
      _ ≤ max C₀ 0 * ‖z‖ := mul_le_mul_of_nonneg_left hx_le (le_max_right _ _)
  have hz_mem : z ∈ Metric.closedBall (0 : E) ‖z‖ := by
    simp [Metric.mem_closedBall, dist_zero_right]
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hh_deriv hh_bound
    (convex_closedBall (0 : E) ‖z‖) (Metric.mem_closedBall_self (norm_nonneg z)) hz_mem
  rw [hh0, sub_zero, sub_zero] at hmv
  calc
    ‖g z - fderiv ℝ g 0 z‖ ≤ max C₀ 0 * ‖z‖ * ‖z‖ := hmv
    _ = max C₀ 0 * ‖z‖ ^ 2 := by ring

private lemma mulVec_norm_le {n m : Type*} [Fintype n] [Fintype m]
    (K : Matrix m n ℝ) :
    ∃ L ≥ 0, ∀ x : n → ℝ, ‖K *ᵥ x‖ ≤ L * ‖x‖ := by
  let B : ℝ := ∑ i : m, ∑ j : n, |K i j|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hK_le : ∀ i j, |K i j| ≤ B := fun i j ↦
    (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (K i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ j' : n, |K i' j'|)
        (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  refine ⟨(Fintype.card n : ℝ) * B, mul_nonneg (Nat.cast_nonneg _) hB_nn, fun x ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB_nn) (norm_nonneg x))]
  intro i
  dsimp [Matrix.mulVec, dotProduct]
  calc
    ‖∑ j : n, K i j * x j‖ ≤ ∑ j : n, ‖K i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : n, B * ‖x‖ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hK_le i j) (norm_le_pi_norm x j) (abs_nonneg _) hB_nn
    _ = (Fintype.card n : ℝ) * B * ‖x‖ := by simp [mul_assoc]

/-- **Local nonlinear LQR ellipsoidal invariance for `ContDiffAt ℝ 2` dynamics**: if
`f : (n → ℝ) → (m → ℝ) → (n → ℝ)` satisfies `f 0 0 = 0` and is `C²` at `(0, 0)`, and `P.PosDef`
solves `Matrix.IsStabilizingDARE A B Q R P` for the linearization `(A, B)` around `(0, 0)` with
`Q.PosDef` and `R.PosDef`, then for all sufficiently small `M > 0` the sublevel ellipsoid
`Ω_M = {x | xᵀ P x ≤ M}` contains `0` in its interior, is positively invariant under the linear
feedback `x ↦ f x (-K x)`, and `W(x) = xᵀ P x` strictly decreases on `Ω_M \ {0}`. -/
theorem local_nonlinear_lqr_ellipsoid_invariant_of_contDiff
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)}
    (hf0 : f 0 0 = 0)
    (hfsmooth : ContDiffAt ℝ 2 (Function.uncurry f) (0, 0))
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    (hP : Matrix.IsStabilizingDARE (linearizedStateMatrix f) (linearizedInputMatrix f) Q R P)
    (hP_pos : P.PosDef) :
    let A := linearizedStateMatrix f
    let B := linearizedInputMatrix f
    let π_loc : (n → ℝ) → (m → ℝ) := fun x ↦ -(Matrix.lqrGain A B R P *ᵥ x)
    let W : (n → ℝ) → ℝ := fun x ↦ x ⬝ᵥ (P *ᵥ x)
    ∃ M₀ > 0, ∀ M : ℝ, 0 < M → M ≤ M₀ →
      (0 : n → ℝ) ∈ interior (Dynamics.hittingLevelSet W M) ∧
      Dynamics.IsPositiveInvariantSet (fun x ↦ f x (π_loc x)) Set.univ
        (Dynamics.hittingLevelSet W M) ∧
      (∀ r > 0, ∃ η > 0, ∀ x ∈ Dynamics.hittingLevelSet W M, r ≤ ‖x‖ →
        η ≤ W x - W (f x (π_loc x))) := by
  intro A B π_loc W
  obtain ⟨r₁, hr₁, C₁, hC₁_nn, hbound₁⟩ :=
    norm_sub_fderiv_zero_le_of_contDiffAt (g := Function.uncurry f) hf0 hfsmooth
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) (0, 0) :=
    hfsmooth.differentiableAt (by decide)
  obtain ⟨L_K, -, hK_bound⟩ := mulVec_norm_le (Matrix.lqrGain A B R P)
  let L_pair : ℝ := max 1 L_K
  have hLpair_ge_one : 1 ≤ L_pair := le_max_left 1 L_K
  have hLpair_pos : 0 < L_pair := lt_of_lt_of_le zero_lt_one hLpair_ge_one
  let rem : (n → ℝ) → (m → ℝ) → (n → ℝ) := fun x u ↦ f x u - (A *ᵥ x + B *ᵥ u)
  let r_loc : ℝ := r₁ / L_pair
  have hr_loc : 0 < r_loc := div_pos hr₁ hLpair_pos
  let C_rem : ℝ := C₁ * L_pair ^ 2
  have hrem_bound : ∀ x : n → ℝ, ‖x‖ ≤ r_loc →
      ‖rem x (linearFeedbackPolicy A B R P x)‖ ≤ C_rem * ‖x‖ ^ 2 := by
    intro x hx
    have hpi_norm : ‖linearFeedbackPolicy A B R P x‖ ≤ L_K * ‖x‖ := by
      rw [linearFeedbackPolicy_def, norm_neg]
      exact hK_bound x
    have hpair_norm : ‖(x, linearFeedbackPolicy A B R P x)‖ ≤ L_pair * ‖x‖ := by
      rw [Prod.norm_def, max_le_iff]
      refine ⟨?_, hpi_norm.trans (mul_le_mul_of_nonneg_right (le_max_right 1 L_K) (norm_nonneg x))⟩
      calc
        ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
        _ ≤ L_pair * ‖x‖ := mul_le_mul_of_nonneg_right hLpair_ge_one (norm_nonneg x)
    have hpair_r1 : ‖(x, linearFeedbackPolicy A B R P x)‖ ≤ r₁ := by
      calc
        ‖(x, linearFeedbackPolicy A B R P x)‖ ≤ L_pair * ‖x‖ := hpair_norm
        _ ≤ L_pair * (r₁ / L_pair) := mul_le_mul_of_nonneg_left hx hLpair_pos.le
        _ = r₁ := mul_div_cancel₀ r₁ hLpair_pos.ne'
    have hrem_eq : rem x (linearFeedbackPolicy A B R P x) =
        Function.uncurry f (x, linearFeedbackPolicy A B R P x) -
          fderiv ℝ (Function.uncurry f) (0, 0) (x, linearFeedbackPolicy A B R P x) := by
      rw [fderiv_uncurry_zero_apply hdiff]
      rfl
    rw [hrem_eq]
    calc
      ‖Function.uncurry f (x, linearFeedbackPolicy A B R P x) -
          fderiv ℝ (Function.uncurry f) (0, 0) (x, linearFeedbackPolicy A B R P x)‖
        ≤ C₁ * ‖(x, linearFeedbackPolicy A B R P x)‖ ^ 2 := hbound₁ _ hpair_r1
      _ ≤ C₁ * (L_pair * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpair_norm 2) hC₁_nn
      _ = C_rem * ‖x‖ ^ 2 := by dsimp [C_rem]; ring
  obtain ⟨M₀, hM₀_pos, hM₀⟩ :=
    local_nonlinear_lqr_ellipsoid_invariant hQ hR hP hP_pos hr_loc hrem_bound
  have hf_eq : ∀ x u, A *ᵥ x + B *ᵥ u + rem x u = f x u := fun x u ↦ add_sub_cancel _ (f x u)
  have hpi_eq : ∀ x, linearFeedbackPolicy A B R P x = π_loc x :=
    fun x ↦ linearFeedbackPolicy_def A B R P x
  have hW_eq : linearTerminalCost P = W := funext fun x ↦ linearTerminalCost_def P x
  refine ⟨M₀, hM₀_pos, fun M hM_pos hM_le ↦ ?_⟩
  obtain ⟨h0, hinv, hdec⟩ := hM₀ M hM_pos hM_le
  refine ⟨?_, ?_, fun r hr ↦ ?_⟩
  · rw [← hW_eq]
    exact h0
  · rw [Dynamics.isPositiveInvariantSet_iff] at hinv ⊢
    refine ⟨hW_eq ▸ hinv.1, fun x hx ↦ ?_⟩
    rw [← hW_eq, ← hpi_eq, ← hf_eq]
    exact hinv.2 x (hW_eq ▸ hx)
  · obtain ⟨η, hη_pos, hη⟩ := hdec r hr
    refine ⟨η, hη_pos, fun x hx hxr ↦ ?_⟩
    rw [← hW_eq, ← hpi_eq, ← hf_eq]
    exact hη x (hW_eq ▸ hx) hxr

end SmoothLocalLQR

/-! ### 4. Concrete non-degenerate smooth nonlinear LQR witness -/

section NonVacuityWitness

/-- Two-state nonlinear discrete-time oscillator dynamics `x₀' = x₀ + x₁`,
`x₁' = x₁ - sin(x₀) + u₀` used to witness joint satisfiability of smooth local LQR stabilization. -/
noncomputable def nonlinearOscillatorStep (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![x 0 + x 1, x 1 - Real.sin (x 0) + u 0]

/-- Definitional unfolding of `nonlinearOscillatorStep`. -/
theorem nonlinearOscillatorStep_def (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    nonlinearOscillatorStep x u = ![x 0 + x 1, x 1 - Real.sin (x 0) + u 0] := by
  unfold nonlinearOscillatorStep; rfl

/-- Pointwise evaluation of `nonlinearOscillatorStep`. -/
@[simp, grind =]
lemma nonlinearOscillatorStep_apply (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    nonlinearOscillatorStep x u = ![x 0 + x 1, x 1 - Real.sin (x 0) + u 0] := by
  unfold nonlinearOscillatorStep; rfl

private lemma nonlinearOscillatorStep_zero : nonlinearOscillatorStep 0 0 = 0 := by
  ext i
  fin_cases i <;> simp

private lemma nonlinearOscillatorStep_contDiffAt :
    ContDiffAt ℝ 2 (Function.uncurry nonlinearOscillatorStep) (0, 0) := by
  have hcont : ContDiff ℝ 2 (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
      ![p.1 0 + p.1 1, p.1 1 - Real.sin (p.1 0) + p.2 0]) := by
    refine contDiff_pi' fun i ↦ ?_
    fin_cases i <;> dsimp <;> fun_prop
  have heq : Function.uncurry nonlinearOscillatorStep =
      fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
        ![p.1 0 + p.1 1, p.1 1 - Real.sin (p.1 0) + p.2 0] := by
    ext p i
    fin_cases i <;> simp [Function.uncurry]
  rw [heq]
  exact hcont.contDiffAt

private lemma nonlinearOscillatorStep_linearizedStateMatrix :
    linearizedStateMatrix nonlinearOscillatorStep = !![1, 1; -1, 1] := by
  let p2 : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ ![x 0 + x 1, x 1 - x 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring
      cont := by rw [continuous_pi_iff]; intro i; fin_cases i <;> dsimp <;> fun_prop }
  have hderiv : HasFDerivAt (fun x ↦ nonlinearOscillatorStep x 0) L 0 := by
    refine hasFDerivAt_pi'' fun i ↦ ?_
    fin_cases i <;> dsimp
    · have h0 : (fun x : Fin 2 → ℝ ↦ nonlinearOscillatorStep x 0 0) = fun x ↦ x 0 + x 1 := by
        ext x; simp
      have hL0 : p2 0 ∘SL L = p2 0 + p2 1 := by
        ext v; simp [L, p2]
      rw [h0, hL0]
      exact (p2 0).hasFDerivAt.add (p2 1).hasFDerivAt
    · have h1 : (fun x : Fin 2 → ℝ ↦ nonlinearOscillatorStep x 0 1) =
          fun x ↦ x 1 - Real.sin (x 0) := by
        ext x; simp
      have hL1 : p2 1 ∘SL L = p2 1 - (Real.cos 0) • p2 0 := by
        ext v; simp [L, p2]
      have hsin : HasFDerivAt (fun x : Fin 2 → ℝ ↦ Real.sin (x 0)) ((Real.cos 0) • p2 0) 0 := by
        change HasFDerivAt (Real.sin ∘ ⇑(p2 0)) ((Real.cos 0) • p2 0) 0
        exact (Real.hasDerivAt_sin (0 : ℝ)).comp_hasFDerivAt (0 : Fin 2 → ℝ) (p2 0).hasFDerivAt
      rw [h1, hL1]
      exact (p2 1).hasFDerivAt.sub hsin
  rw [linearizedStateMatrix_def, hderiv.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L]

private lemma nonlinearOscillatorStep_linearizedInputMatrix :
    linearizedInputMatrix nonlinearOscillatorStep = !![0; 1] := by
  let p2 : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  let p1 : Fin 1 → (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  let L : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun u ↦ ![0, u 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp
      cont := by rw [continuous_pi_iff]; intro i; fin_cases i <;> dsimp <;> fun_prop }
  have hderiv : HasFDerivAt (fun u ↦ nonlinearOscillatorStep 0 u) L 0 := by
    refine hasFDerivAt_pi'' fun i ↦ ?_
    fin_cases i <;> dsimp
    · have h0 : (fun u : Fin 1 → ℝ ↦ nonlinearOscillatorStep 0 u 0) = fun _ ↦ 0 := by
        ext u; simp
      have hL0 : p2 0 ∘SL L = 0 := by
        ext v; simp [L, p2]
      rw [h0, hL0]
      exact (0 : (Fin 1 → ℝ) →L[ℝ] ℝ).hasFDerivAt
    · have h1 : (fun u : Fin 1 → ℝ ↦ nonlinearOscillatorStep 0 u 1) = fun u ↦ u 0 := by
        ext u; simp
      have hL1 : p2 1 ∘SL L = p1 0 := by
        ext v; simp [L, p2, p1]
      rw [h1, hL1]
      exact (p1 0).hasFDerivAt
  rw [linearizedInputMatrix_def, hderiv.fderiv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L]

private lemma nonlinearOscillatorStep_linearizationControllable :
    LinearizationControllable nonlinearOscillatorStep := by
  rw [linearizationControllable_def, nonlinearOscillatorStep_linearizedStateMatrix,
    nonlinearOscillatorStep_linearizedInputMatrix,
    Matrix.isControllable_iff_forall_exists_control_zero]
  intro y
  let u : ℕ → Fin 1 → ℝ := fun k ↦ if k = 0 then ![y 0] else ![y 1 - y 0]
  refine ⟨2, u, ?_⟩
  have h1 : Matrix.controlTrajectory !![1, 1; -1, 1] !![0; 1] 0 u 1 = ![0, y 0] := by
    ext i
    fin_cases i <;> simp [u]
  rw [Matrix.controlTrajectory_succ, h1]
  ext i
  fin_cases i <;> simp [u]

/-- **Non-vacuity witness**: for `nonlinearOscillatorStep` with non-diagonal stage cost
`Q = !![2, 1; 1, 2]` and `R = 1`, all hypotheses of `existsUnique_posDef_dare_of_posDef` and
`local_nonlinear_lqr_ellipsoid_invariant_of_contDiff` are jointly satisfied, yielding a unique
positive-definite stabilizing DARE solution `P` and positively invariant decreasing ellipsoids. -/
theorem nonlinearOscillatorStep_local_lqr_nonvacuous :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A := linearizedStateMatrix nonlinearOscillatorStep
    let B := linearizedInputMatrix nonlinearOscillatorStep
    Q.PosDef ∧ R.PosDef ∧ LinearizationControllable nonlinearOscillatorStep ∧
      ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        Matrix.IsStabilizingDARE A B Q R P ∧ P.PosDef ∧
          let π_loc : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x ↦ -(Matrix.lqrGain A B R P *ᵥ x)
          let W : (Fin 2 → ℝ) → ℝ := fun x ↦ x ⬝ᵥ (P *ᵥ x)
          ∃ M₀ > 0, ∀ M : ℝ, 0 < M → M ≤ M₀ →
            (0 : Fin 2 → ℝ) ∈ interior (Dynamics.hittingLevelSet W M) ∧
            Dynamics.IsPositiveInvariantSet (fun x ↦ nonlinearOscillatorStep x (π_loc x))
              Set.univ (Dynamics.hittingLevelSet W M) ∧
            (∀ r > 0, ∃ η > 0, ∀ x ∈ Dynamics.hittingLevelSet W M, r ≤ ‖x‖ →
              η ≤ W x - W (nonlinearOscillatorStep x (π_loc x))) := by
  intro Q R A B
  have hQ : Q.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Q]
    · have hquad : star x ⬝ᵥ (Q *ᵥ x) =
          (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
        simp only [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hquad]
      by_contra hle
      push Not at hle
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (by ext i; fin_cases i <;> simp [hx0, hx1])
  have hR : R.PosDef := PosDef.one
  have hctrl : LinearizationControllable nonlinearOscillatorStep :=
    nonlinearOscillatorStep_linearizationControllable
  obtain ⟨P, ⟨hP, hP_pos⟩, -⟩ := existsUnique_posDef_dare_of_posDef hQ hR hctrl
  exact ⟨hQ, hR, hctrl, P, hP, hP_pos,
    local_nonlinear_lqr_ellipsoid_invariant_of_contDiff nonlinearOscillatorStep_zero
      nonlinearOscillatorStep_contDiffAt hQ hR hP hP_pos⟩

end NonVacuityWitness

end Papers.arxiv_2510_08854
