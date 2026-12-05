module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchao Xu, Jing Liu, Weiping Ding,
   Zhongwei Shen, Isao Ishikawa, "Reinforcement-Learning-Guided Data-Driven Estimation of
   Spectral Properties of Stochastic Koopman Semigroups", arXiv:2509.04265,
   https://arxiv.org/abs/2509.04265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stochastic Koopman Operator and SDMD

Formalization of the preliminaries on stochastic Koopman semigroups, their infinitesimal
generators, the second-order Kolmogorov generator for Itô diffusions, and Stochastic Dynamic
Mode Decomposition (SDMD), under standard Lean axioms.

## Source correspondence

- `StochasticKoopmanSemigroup`: strongly continuous complex-linear stochastic Koopman semigroup
  $(\mathcal{K}^t)_{t \ge 0}$ on a complex Banach space $\mathcal{F}$
  (`ass:str_cont_semigroup_K`).
- `StochasticKoopmanSemigroup.dense_generatorDomain`,
  `StochasticKoopmanSemigroup.isClosed_generator`: density of the generator domain
  $\mathcal{D}(\mathcal{A})$ and closedness of $\mathcal{A}$.
- `StochasticKoopmanSemigroup.semigroup_apply_of_generator_eigenfunction`: eigenfunction
  exponentiation $\mathcal{K}^t \phi = e^{t\lambda} \phi$ for $\mathcal{A}\phi = \lambda\phi$
  (`rem:spectral_mapping_eigenfunctions`).
- `kolmogorovGenerator`: second-order Itô / Kolmogorov differential generator $\mathcal{A}f$ for
  drift $b$ and diffusion $\sigma$.
- `snapshotMatrix`, `generatorSnapshotMatrix`, `sdmdGramMatrix`, `sdmdCrossMatrix`,
  `sdmdRegGramMatrix`, `sdmdKoopmanMatrix`, `sdmdRegKoopmanMatrix`, `koopmanConsistencyLoss`:
  SDMD snapshot matrices, Gram and cross-generator matrices, regularized Gram matrix, finite-rank
  Koopman approximation $\widehat{K}_{N,\Delta t,m}$, and Koopman consistency objective $J(\theta)$.
-/

public section

namespace Papers.arxiv_2509_04265

open scoped NNReal Matrix Matrix.Norms.Frobenius ComplexOrder
open TauCeti.Semigroups Filter Topology

/-! ## Stochastic Koopman Semigroup and Infinitesimal Generator -/

/-- A strongly continuous complex-linear stochastic Koopman semigroup $(\mathcal{K}^t)_{t \ge 0}$
on a complex Banach space `X` (such as $L^2(\mathcal{M}, \rho)$). -/
structure StochasticKoopmanSemigroup (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] where
  /-- The underlying strongly continuous one-parameter operator semigroup. -/
  semigroup : StronglyContinuousSemigroup X
  /-- Complex-linearity of each semigroup operator $\mathcal{K}^t$. -/
  isComplexLinear : semigroup.IsComplexLinear

namespace StochasticKoopmanSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Each Koopman operator $\mathcal{K}^t$ ($t \ge 0$) bundled as a continuous complex-linear
operator on `X`. -/
noncomputable def operator (K : StochasticKoopmanSemigroup X) (t : ℝ≥0) : X →L[ℂ] X :=
  K.semigroup.complexLinearOperator K.isComplexLinear t

@[simp]
theorem operator_apply (K : StochasticKoopmanSemigroup X) (t : ℝ≥0) (x : X) :
    K.operator t x = K.semigroup t x :=
  K.semigroup.complexLinearOperator_apply K.isComplexLinear t x

/-- The domain $\mathcal{D}(\mathcal{A})$ of the infinitesimal generator, as a complex
submodule of `X`. -/
noncomputable def generatorDomain (K : StochasticKoopmanSemigroup X) : Submodule ℂ X :=
  K.semigroup.complexDomain K.isComplexLinear

@[simp]
theorem mem_generatorDomain_iff (K : StochasticKoopmanSemigroup X) (x : X) :
    x ∈ K.generatorDomain ↔ x ∈ K.semigroup.domain :=
  K.semigroup.mem_complexDomain_iff K.isComplexLinear x

@[simp]
theorem coe_generatorDomain (K : StochasticKoopmanSemigroup X) :
    ((K.generatorDomain : Submodule ℂ X) : Set X) = (K.semigroup.domain : Set X) :=
  K.semigroup.coe_complexDomain K.isComplexLinear

/-- The infinitesimal generator $\mathcal{A} f = \lim_{t \downarrow 0} (\mathcal{K}^t f - f) / t$,
bundled as a complex-linear partial map on `X`. -/
noncomputable def generator (K : StochasticKoopmanSemigroup X) : X →ₗ.[ℂ] X :=
  K.semigroup.complexGenerator K.isComplexLinear

@[simp]
theorem generator_domain (K : StochasticKoopmanSemigroup X) :
    K.generator.domain = K.generatorDomain :=
  K.semigroup.complexGenerator_domain K.isComplexLinear

@[simp]
theorem generator_apply (K : StochasticKoopmanSemigroup X) (x : K.generator.domain) :
    K.generator x = K.semigroup.complexGenerator K.isComplexLinear
      ⟨(x : X), by
        have hx : (x : X) ∈ K.generator.domain := x.property
        simp only [K.generator_domain] at hx
        rwa [K.semigroup.complexGenerator_domain K.isComplexLinear]⟩ := by
  dsimp [generator]
  rfl

/-- Strong continuity implies that the generator domain $\mathcal{D}(\mathcal{A})$ is dense
in `X`. -/
theorem dense_generatorDomain (K : StochasticKoopmanSemigroup X) :
    Dense (K.generatorDomain : Set X) :=
  K.semigroup.dense_complexDomain K.isComplexLinear

/-- Strong continuity implies that the infinitesimal generator $\mathcal{A}$ is a closed
operator on `X`. -/
theorem isClosed_generator (K : StochasticKoopmanSemigroup X) :
    K.generator.IsClosed :=
  K.semigroup.isClosed_complexGenerator K.isComplexLinear

/-- Real-time eigenfunction propagation: if $\phi \in \mathcal{D}(\mathcal{A})$ satisfies
$\mathcal{A}\phi = \lambda \phi$, then $\mathcal{K}^t \phi = e^{t\lambda}\phi$ for all $t \ge 0$.
-/
theorem realOperator_apply_of_generator_eigenfunction (K : StochasticKoopmanSemigroup X)
    {φ : X} (hφ : φ ∈ K.generatorDomain) {lam : ℂ}
    (heig : K.generator ⟨φ, by rw [K.generator_domain]; exact hφ⟩ = lam • φ)
    {t : ℝ} (ht : 0 ≤ t) :
    K.semigroup.realOperator t φ = Complex.exp (t • lam) • φ := by
  have hφR : φ ∈ K.semigroup.domain := (K.mem_generatorDomain_iff φ).mp hφ
  have hgenR : K.semigroup.generator ⟨φ, by rw [K.semigroup.generator_domain]; exact hφR⟩ =
      lam • φ := by
    simpa [generator_apply, StronglyContinuousSemigroup.complexGenerator_apply] using heig
  let c : ℝ → ℂ := fun s => Complex.exp (-(s • lam))
  let u : ℝ → X := fun s => K.semigroup.realOperator s φ
  let g : ℝ → X := fun s => c s • u s
  have hderiv_zero : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (0 : X) (Set.Ici 0) s := by
    intro s hs
    have hc_lin : HasDerivAt (fun r : ℝ => -(r • lam)) (-lam) s := by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * lam) (1 * lam) s := h1.mul_const lam
      have h3 : HasDerivAt (fun r : ℝ => r • lam) lam s := by
        simpa [Complex.real_smul, one_mul] using h2
      exact h3.neg
    have hc : HasDerivWithinAt c (-(lam * c s)) (Set.Ici 0) s := by
      have hcexp : HasDerivAt c (Complex.exp (-(s • lam)) * (-lam)) s :=
        (Complex.hasDerivAt_exp (-(s • lam))).comp s hc_lin
      have hcexp' : HasDerivAt c (-(lam * c s)) s := by
        convert hcexp using 1
        dsimp [c]
        ring
      exact hcexp'.hasDerivWithinAt
    have hu : HasDerivWithinAt u (lam • u s) (Set.Ici 0) s := by
      have hu0 := K.semigroup.realOperator_hasDerivWithinAt_Ici ⟨φ, hφR⟩ hs
      rw [K.semigroup.realOperator_generator_map ⟨φ, hφR⟩, hgenR,
        K.isComplexLinear.realOperator_map_smul] at hu0
      exact hu0
    have hsmul : HasDerivWithinAt g (c s • (lam • u s) + (-(lam * c s)) • u s) (Set.Ici 0) s :=
      hc.smul hu
    have hzero_vec : c s • (lam • u s) + (-(lam * c s)) • u s = 0 := by
      rw [mul_comm lam (c s), neg_smul, smul_smul, add_neg_cancel]
    rwa [hzero_vec] at hsmul
  have hconst : g t = g 0 :=
    Convex.is_const_of_fderivWithin_eq_zero (convex_Ici (0 : ℝ))
      (fun s hs => (hderiv_zero s hs).differentiableWithinAt)
      (fun s hs => by
        rw [(hderiv_zero s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 s hs)]
        simp)
      ht le_rfl
  have hg0 : g 0 = φ := by
    simp [g, c, u]
  have hgt : Complex.exp (-(t • lam)) • K.semigroup.realOperator t φ = φ := by
    simpa [g, c, u, hg0] using hconst
  calc
    K.semigroup.realOperator t φ
        = (Complex.exp (t • lam) * Complex.exp (-(t • lam))) • K.semigroup.realOperator t φ := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
    _ = Complex.exp (t • lam) • (Complex.exp (-(t • lam)) • K.semigroup.realOperator t φ) := by
          rw [smul_smul]
    _ = Complex.exp (t • lam) • φ := by
          rw [hgt]

/-- Eigenfunction propagation for the stochastic Koopman semigroup: if
$\phi \in \mathcal{D}(\mathcal{A})$ satisfies $\mathcal{A}\phi = \lambda\phi$, then
$\mathcal{K}^t\phi = e^{t\lambda}\phi$ for all $t \in \mathbb{R}_{\ge 0}$. -/
theorem semigroup_apply_of_generator_eigenfunction (K : StochasticKoopmanSemigroup X)
    {φ : X} (hφ : φ ∈ K.generatorDomain) {lam : ℂ}
    (heig : K.generator ⟨φ, by rw [K.generator_domain]; exact hφ⟩ = lam • φ) (t : ℝ≥0) :
    K.semigroup t φ = Complex.exp ((t : ℝ) • lam) • φ := by
  rw [← K.semigroup.realOperator_coe t]
  exact K.realOperator_apply_of_generator_eigenfunction hφ heig t.coe_nonneg

end StochasticKoopmanSemigroup

/-! ## Second-Order Kolmogorov Generator -/

/-- The second-order Kolmogorov (Itô) generator
$$(\mathcal{A}f)(x) = \sum_{i=1}^d b_i(x) \frac{\partial f}{\partial x_i}(x)
  + \frac{1}{2} \sum_{i,j=1}^d (\sigma(x)\sigma(x)^\top)_{ij}
    \frac{\partial^2 f}{\partial x_i \partial x_j}(x)$$
associated with the SDE $\mathrm{d}X_t = b(X_t)\,\mathrm{d}t + \sigma(X_t)\,\mathrm{d}W_t$. -/
noncomputable def kolmogorovGenerator {d r : ℕ}
    (b : (Fin d → ℝ) → (Fin d → ℝ))
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, b x i * fderiv ℝ f x (Pi.single i 1) +
    (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      (σ x * (σ x)ᵀ) i j *
        fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1)

theorem kolmogorovGenerator_def {d r : ℕ}
    (b : (Fin d → ℝ) → (Fin d → ℝ))
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) :
    kolmogorovGenerator b σ = fun f x =>
      ∑ i : Fin d, b x i * fderiv ℝ f x (Pi.single i 1) +
        (2 : ℝ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
          (σ x * (σ x)ᵀ) i j *
            fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1) := by
  ext f x
  simp [kolmogorovGenerator, one_div]

@[simp]
theorem kolmogorovGenerator_apply {d r : ℕ}
    (b : (Fin d → ℝ) → (Fin d → ℝ))
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    kolmogorovGenerator b σ f x =
      ∑ i : Fin d, b x i * fderiv ℝ f x (Pi.single i 1) +
        (2 : ℝ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
          (σ x * (σ x)ᵀ) i j *
            fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1) := by
  simp [kolmogorovGenerator, one_div]

/-- The Kolmogorov generator annihilates constant observables. -/
theorem kolmogorovGenerator_const {d r : ℕ}
    (b : (Fin d → ℝ) → (Fin d → ℝ))
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ)
    (c : ℝ) (x : Fin d → ℝ) :
    kolmogorovGenerator b σ (fun _ => c) x = 0 := by
  have h1 : fderiv ℝ (fun _ : Fin d → ℝ => c) = 0 := fderiv_const c
  simp [kolmogorovGenerator_apply, h1]

/-- The Kolmogorov generator annihilates the zero observable. -/
theorem kolmogorovGenerator_zero {d r : ℕ}
    (b : (Fin d → ℝ) → (Fin d → ℝ))
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ)
    (x : Fin d → ℝ) :
    kolmogorovGenerator b σ 0 x = 0 :=
  kolmogorovGenerator_const b σ 0 x

/-- Scalar homogeneity of the Kolmogorov generator. -/
theorem kolmogorovGenerator_smul {d r : ℕ}
    (b : (Fin d → ℝ) → (Fin d → ℝ))
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ)
    (c : ℝ) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    kolmogorovGenerator b σ (c • f) x = c * kolmogorovGenerator b σ f x := by
  have h1 : ∀ y, fderiv ℝ (c • f) y = c • fderiv ℝ f y := fun y =>
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) y
  have h2 : ∀ i : Fin d,
      fderiv ℝ (fun y => c * fderiv ℝ f y (Pi.single i 1)) x =
        c • fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x := fun i =>
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun y => fderiv ℝ f y (Pi.single i 1)) c) x
  simp only [kolmogorovGenerator_apply, h1, h2, smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun i _ => ?_
    ring
  · refine Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun i _ => ?_
    refine Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun j _ => ?_
    ring

/-- Additivity of the Kolmogorov generator on twice continuously differentiable observables. -/
theorem kolmogorovGenerator_add {d r : ℕ}
    (b : (Fin d → ℝ) → (Fin d → ℝ))
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ)
    {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    kolmogorovGenerator b σ (f + g) x =
      kolmogorovGenerator b σ f x + kolmogorovGenerator b σ g x := by
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by decide)
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by decide)
  have hfd_add : fderiv ℝ (f + g : (Fin d → ℝ) → ℝ) x = fderiv ℝ f x + fderiv ℝ g x :=
    fderiv_add hf1 hg1
  have hfd2_add : ∀ i : Fin d,
      fderiv ℝ (fun y => fderiv ℝ (f + g) y (Pi.single i 1)) x =
        fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x +
          fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) x := by
    intro i
    have hev : (fun y => fderiv ℝ (f + g) y (Pi.single i 1)) =ᶠ[𝓝 x]
        ((fun y => fderiv ℝ f y (Pi.single i 1)) +
          (fun y => fderiv ℝ g y (Pi.single i 1))) := by
      filter_upwards [(hf.eventually (by decide)).and (hg.eventually (by decide))] with y hy
      have hfy : DifferentiableAt ℝ f y := hy.1.differentiableAt (by decide)
      have hgy : DifferentiableAt ℝ g y := hy.2.differentiableAt (by decide)
      simp [fderiv_add hfy hgy]
    have hdiff_f : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x :=
      (hf.hasFDerivAt_fderiv_apply le_rfl (Pi.single i 1)).differentiableAt
    have hdiff_g : DifferentiableAt ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) x :=
      (hg.hasFDerivAt_fderiv_apply le_rfl (Pi.single i 1)).differentiableAt
    rw [hev.fderiv_eq, fderiv_add hdiff_f hdiff_g]
  simp only [kolmogorovGenerator_apply, hfd_add, hfd2_add, add_apply]
  have hsum1 : ∑ i : Fin d, b x i * (fderiv ℝ f x (Pi.single i 1) + fderiv ℝ g x (Pi.single i 1)) =
      (∑ i : Fin d, b x i * fderiv ℝ f x (Pi.single i 1)) +
        (∑ i : Fin d, b x i * fderiv ℝ g x (Pi.single i 1)) := by
    simp [mul_add, Finset.sum_add_distrib]
  have hsum2 : ∑ i : Fin d, ∑ j : Fin d,
      (σ x * (σ x)ᵀ) i j *
        (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1) +
          fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) x (Pi.single j 1)) =
      (∑ i : Fin d, ∑ j : Fin d,
        (σ x * (σ x)ᵀ) i j *
          fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1)) +
      (∑ i : Fin d, ∑ j : Fin d,
        (σ x * (σ x)ᵀ) i j *
          fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1)) x (Pi.single j 1)) := by
    simp [mul_add, Finset.sum_add_distrib]
  rw [hsum1, hsum2]
  ring

/-! ## Stochastic Dynamic Mode Decomposition (SDMD) -/

/-- The dictionary snapshot matrix $[\Psi_X]_{kj} = \psi_j(x_k) \in \mathbb{C}^{m \times N}$
evaluated at sample states $\{x_k\}_{k=1}^m$. -/
def snapshotMatrix {S : Type*} {m N : ℕ} (ψ : Fin N → S → ℂ) (x : Fin m → S) :
    Matrix (Fin m) (Fin N) ℂ :=
  Matrix.of fun k j => ψ j (x k)

@[simp]
theorem snapshotMatrix_apply {S : Type*} {m N : ℕ} (ψ : Fin N → S → ℂ) (x : Fin m → S)
    (k : Fin m) (j : Fin N) :
    snapshotMatrix ψ x k j = ψ j (x k) := by
  rw [snapshotMatrix]
  rfl

/-- The generator snapshot matrix
$[\Psi'_X]_{kj} = (\mathcal{A}\psi_j)(x_k) \in \mathbb{C}^{m \times N}$ evaluated at sample
states $\{x_k\}_{k=1}^m$. -/
def generatorSnapshotMatrix {S : Type*} {m N : ℕ} (Aψ : Fin N → S → ℂ) (x : Fin m → S) :
    Matrix (Fin m) (Fin N) ℂ :=
  Matrix.of fun k j => Aψ j (x k)

@[simp]
theorem generatorSnapshotMatrix_apply {S : Type*} {m N : ℕ} (Aψ : Fin N → S → ℂ) (x : Fin m → S)
    (k : Fin m) (j : Fin N) :
    generatorSnapshotMatrix Aψ x k j = Aψ j (x k) := by
  rw [generatorSnapshotMatrix]
  rfl

/-- The empirical SDMD Gram matrix $\widehat{G} = \frac{1}{m} \Psi_X^* \Psi_X$. -/
noncomputable def sdmdGramMatrix {m N : ℕ} (Ψ_X : Matrix (Fin m) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (1 / (m : ℂ)) • (Ψ_Xᴴ * Ψ_X)

theorem sdmdGramMatrix_def {m N : ℕ} (Ψ_X : Matrix (Fin m) (Fin N) ℂ) :
    sdmdGramMatrix Ψ_X = (1 / (m : ℂ)) • (Ψ_Xᴴ * Ψ_X) := by
  rw [sdmdGramMatrix]

@[simp]
theorem sdmdGramMatrix_apply {m N : ℕ} (Ψ_X : Matrix (Fin m) (Fin N) ℂ) (i j : Fin N) :
    sdmdGramMatrix Ψ_X i j = (m : ℂ)⁻¹ * ∑ k : Fin m, star (Ψ_X k i) * Ψ_X k j := by
  simp [sdmdGramMatrix, Matrix.mul_apply]

/-- The empirical SDMD cross-generator matrix $\widehat{H} = \frac{1}{m} \Psi_X^* \Psi'_X$. -/
noncomputable def sdmdCrossMatrix {m N : ℕ} (Ψ_X Ψ'_X : Matrix (Fin m) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (1 / (m : ℂ)) • (Ψ_Xᴴ * Ψ'_X)

theorem sdmdCrossMatrix_def {m N : ℕ} (Ψ_X Ψ'_X : Matrix (Fin m) (Fin N) ℂ) :
    sdmdCrossMatrix Ψ_X Ψ'_X = (1 / (m : ℂ)) • (Ψ_Xᴴ * Ψ'_X) := by
  rw [sdmdCrossMatrix]

@[simp]
theorem sdmdCrossMatrix_apply {m N : ℕ} (Ψ_X Ψ'_X : Matrix (Fin m) (Fin N) ℂ) (i j : Fin N) :
    sdmdCrossMatrix Ψ_X Ψ'_X i j = (m : ℂ)⁻¹ * ∑ k : Fin m, star (Ψ_X k i) * Ψ'_X k j := by
  simp [sdmdCrossMatrix, Matrix.mul_apply]

/-- The Tikhonov-regularized SDMD Gram matrix $\widehat{G} + \gamma_{\mathrm{reg}} I$. -/
noncomputable def sdmdRegGramMatrix {m N : ℕ} (Ψ_X : Matrix (Fin m) (Fin N) ℂ) (γ_reg : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  sdmdGramMatrix Ψ_X + (γ_reg : ℂ) • 1

theorem sdmdRegGramMatrix_def {m N : ℕ} (Ψ_X : Matrix (Fin m) (Fin N) ℂ) (γ_reg : ℝ) :
    sdmdRegGramMatrix Ψ_X γ_reg = sdmdGramMatrix Ψ_X + (γ_reg : ℂ) • 1 := by
  rw [sdmdRegGramMatrix]

@[simp]
theorem sdmdRegGramMatrix_apply {m N : ℕ} (Ψ_X : Matrix (Fin m) (Fin N) ℂ) (γ_reg : ℝ)
    (i j : Fin N) :
    sdmdRegGramMatrix Ψ_X γ_reg i j =
      sdmdGramMatrix Ψ_X i j + (γ_reg : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
  simp [sdmdRegGramMatrix]

/-- The empirical SDMD Gram matrix $\widehat{G} = \frac{1}{m}\Psi_X^*\Psi_X$ is positive
semidefinite. -/
theorem sdmdGramMatrix_posSemidef {m N : ℕ} (Ψ_X : Matrix (Fin m) (Fin N) ℂ) :
    (sdmdGramMatrix Ψ_X).PosSemidef := by
  have hbase : (Ψ_Xᴴ * Ψ_X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Ψ_X
  have hnonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have hsmul : ((1 / (m : ℝ) : ℝ) • (Ψ_Xᴴ * Ψ_X)).PosSemidef := hbase.smul hnonneg
  have heq : ((1 / (m : ℝ) : ℝ) • (Ψ_Xᴴ * Ψ_X)) = sdmdGramMatrix Ψ_X := by
    ext i j
    simp [sdmdGramMatrix, Complex.real_smul]
  rwa [heq] at hsmul

/-- The empirical SDMD Gram matrix $\widehat{G}$ is Hermitian. -/
theorem sdmdGramMatrix_isHermitian {m N : ℕ} (Ψ_X : Matrix (Fin m) (Fin N) ℂ) :
    (sdmdGramMatrix Ψ_X).IsHermitian :=
  (sdmdGramMatrix_posSemidef Ψ_X).isHermitian

/-- For any positive regularization parameter $\gamma_{\mathrm{reg}} > 0$ (and $m > 0$), the
regularized Gram matrix $\widehat{G} + \gamma_{\mathrm{reg}} I$ is positive definite. -/
theorem sdmdRegGramMatrix_posDef {m N : ℕ} (Ψ_X : Matrix (Fin m) (Fin N) ℂ)
    (_hm : 0 < m) {γ_reg : ℝ} (hγ : 0 < γ_reg) :
    (sdmdRegGramMatrix Ψ_X γ_reg).PosDef := by
  have hone : (1 : Matrix (Fin N) (Fin N) ℂ).PosDef := Matrix.PosDef.one
  have hreg : ((γ_reg : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosDef := hone.smul hγ
  have heq : ((γ_reg : ℝ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      (γ_reg : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    simp [Complex.real_smul]
  rw [heq] at hreg
  exact Matrix.PosDef.posSemidef_add (sdmdGramMatrix_posSemidef Ψ_X) hreg

/-- For $\gamma_{\mathrm{reg}} > 0$ and $m > 0$, the regularized Gram matrix
$\widehat{G} + \gamma_{\mathrm{reg}} I$ is invertible. -/
theorem sdmdRegGramMatrix_isUnit {m N : ℕ} (Ψ_X : Matrix (Fin m) (Fin N) ℂ)
    (hm : 0 < m) {γ_reg : ℝ} (hγ : 0 < γ_reg) :
    IsUnit (sdmdRegGramMatrix Ψ_X γ_reg) :=
  (sdmdRegGramMatrix_posDef Ψ_X hm hγ).isUnit

/-- The first-order SDMD approximation of the lag-$\Delta t$ Koopman operator:
$$\widehat{K}_{N,\Delta t,m} = I + \Delta t\,\widehat{G}^{-1}\widehat{H}.$$ -/
noncomputable def sdmdKoopmanMatrix {m N : ℕ} (Ψ_X Ψ'_X : Matrix (Fin m) (Fin N) ℂ)
    (Δt : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  1 + (Δt : ℂ) • ((sdmdGramMatrix Ψ_X)⁻¹ * sdmdCrossMatrix Ψ_X Ψ'_X)

theorem sdmdKoopmanMatrix_def {m N : ℕ} (Ψ_X Ψ'_X : Matrix (Fin m) (Fin N) ℂ) (Δt : ℝ) :
    sdmdKoopmanMatrix Ψ_X Ψ'_X Δt =
      1 + (Δt : ℂ) • ((sdmdGramMatrix Ψ_X)⁻¹ * sdmdCrossMatrix Ψ_X Ψ'_X) := by
  rw [sdmdKoopmanMatrix]

@[simp]
theorem sdmdKoopmanMatrix_apply {m N : ℕ} (Ψ_X Ψ'_X : Matrix (Fin m) (Fin N) ℂ)
    (Δt : ℝ) (i j : Fin N) :
    sdmdKoopmanMatrix Ψ_X Ψ'_X Δt i j =
      (1 : Matrix (Fin N) (Fin N) ℂ) i j +
        (Δt : ℂ) * ((sdmdGramMatrix Ψ_X)⁻¹ * sdmdCrossMatrix Ψ_X Ψ'_X) i j := by
  simp [sdmdKoopmanMatrix]

/-- The regularized first-order SDMD Koopman approximation
$I + \Delta t (\widehat{G} + \gamma_{\mathrm{reg}} I)^{-1} \widehat{H}$. -/
noncomputable def sdmdRegKoopmanMatrix {m N : ℕ} (Ψ_X Ψ'_X : Matrix (Fin m) (Fin N) ℂ)
    (Δt γ_reg : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  1 + (Δt : ℂ) • ((sdmdRegGramMatrix Ψ_X γ_reg)⁻¹ * sdmdCrossMatrix Ψ_X Ψ'_X)

theorem sdmdRegKoopmanMatrix_def {m N : ℕ} (Ψ_X Ψ'_X : Matrix (Fin m) (Fin N) ℂ)
    (Δt γ_reg : ℝ) :
    sdmdRegKoopmanMatrix Ψ_X Ψ'_X Δt γ_reg =
      1 + (Δt : ℂ) • ((sdmdRegGramMatrix Ψ_X γ_reg)⁻¹ * sdmdCrossMatrix Ψ_X Ψ'_X) := by
  rw [sdmdRegKoopmanMatrix]

@[simp]
theorem sdmdRegKoopmanMatrix_apply {m N : ℕ} (Ψ_X Ψ'_X : Matrix (Fin m) (Fin N) ℂ)
    (Δt γ_reg : ℝ) (i j : Fin N) :
    sdmdRegKoopmanMatrix Ψ_X Ψ'_X Δt γ_reg i j =
      (1 : Matrix (Fin N) (Fin N) ℂ) i j +
        (Δt : ℂ) * ((sdmdRegGramMatrix Ψ_X γ_reg)⁻¹ * sdmdCrossMatrix Ψ_X Ψ'_X) i j := by
  simp [sdmdRegKoopmanMatrix]

@[simp]
theorem sdmdRegKoopmanMatrix_zero {m N : ℕ} (Ψ_X Ψ'_X : Matrix (Fin m) (Fin N) ℂ) (Δt : ℝ) :
    sdmdRegKoopmanMatrix Ψ_X Ψ'_X Δt 0 = sdmdKoopmanMatrix Ψ_X Ψ'_X Δt := by
  simp [sdmdRegKoopmanMatrix, sdmdKoopmanMatrix, sdmdRegGramMatrix]

/-- The Koopman-consistency loss for a parameterized dictionary $\Psi(\cdot;\theta)$:
$$J(\theta) = \|\Psi_Y(\theta) - \Psi_X(\theta)\widehat{K}_{N,\Delta t,m}(\theta)\|_F^2
  + \lambda_{\mathrm{reg}}\mathcal{R}_{\widehat{K}}.$$ -/
noncomputable def koopmanConsistencyLoss {Θ : Type*} {m N : ℕ}
    (Ψ_X Ψ_Y : Θ → Matrix (Fin m) (Fin N) ℂ)
    (K_hat : Θ → Matrix (Fin N) (Fin N) ℂ)
    (lam_reg : ℝ) (reg : Matrix (Fin N) (Fin N) ℂ → ℝ) (θ : Θ) : ℝ :=
  ‖Ψ_Y θ - Ψ_X θ * K_hat θ‖ ^ 2 + lam_reg * reg (K_hat θ)

theorem koopmanConsistencyLoss_def {Θ : Type*} {m N : ℕ}
    (Ψ_X Ψ_Y : Θ → Matrix (Fin m) (Fin N) ℂ)
    (K_hat : Θ → Matrix (Fin N) (Fin N) ℂ)
    (lam_reg : ℝ) (reg : Matrix (Fin N) (Fin N) ℂ → ℝ) :
    koopmanConsistencyLoss Ψ_X Ψ_Y K_hat lam_reg reg = fun θ =>
      ‖Ψ_Y θ - Ψ_X θ * K_hat θ‖ ^ 2 + lam_reg * reg (K_hat θ) := by
  ext θ
  rw [koopmanConsistencyLoss]

@[simp]
theorem koopmanConsistencyLoss_apply {Θ : Type*} {m N : ℕ}
    (Ψ_X Ψ_Y : Θ → Matrix (Fin m) (Fin N) ℂ)
    (K_hat : Θ → Matrix (Fin N) (Fin N) ℂ)
    (lam_reg : ℝ) (reg : Matrix (Fin N) (Fin N) ℂ → ℝ) (θ : Θ) :
    koopmanConsistencyLoss Ψ_X Ψ_Y K_hat lam_reg reg θ =
      (∑ k : Fin m, ∑ j : Fin N, ‖(Ψ_Y θ - Ψ_X θ * K_hat θ) k j‖ ^ 2) +
        lam_reg * reg (K_hat θ) := by
  rw [koopmanConsistencyLoss_def]
  dsimp only
  rw [Matrix.frobenius_norm_def, ← Real.rpow_two, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Nonnegativity of the Koopman-consistency objective under nonnegative regularization weight
and penalty. -/
theorem koopmanConsistencyLoss_nonneg {Θ : Type*} {m N : ℕ}
    (Ψ_X Ψ_Y : Θ → Matrix (Fin m) (Fin N) ℂ)
    (K_hat : Θ → Matrix (Fin N) (Fin N) ℂ)
    {lam_reg : ℝ} (hlam : 0 ≤ lam_reg)
    {reg : Matrix (Fin N) (Fin N) ℂ → ℝ} {θ : Θ} (hreg : 0 ≤ reg (K_hat θ)) :
    0 ≤ koopmanConsistencyLoss Ψ_X Ψ_Y K_hat lam_reg reg θ := by
  rw [koopmanConsistencyLoss_def]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hlam hreg)

end Papers.arxiv_2509_04265

end
