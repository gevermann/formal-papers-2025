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

public import Papers.arxiv_2509_04265.StochasticKoopman
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stochastic Benchmark Systems

Formalization of the three stochastic benchmark dynamical systems from Section 4 of the paper,
under standard Lean axioms:

## Source correspondence

- Section 4.1 (`doubleWellPotential`, `doubleWellDrift`, `doubleWellDiffusion`,
  `doubleWellDomain`, `doubleWellActionCount`, `doubleWellPotential_eq_zero_iff`,
  `doubleWellDrift_eq_zero_iff`, `doubleWell_kolmogorovGenerator`): 2D double-well potential
  system $\mathrm{d}X_t = -\nabla V(X_t)\,\mathrm{d}t + \Sigma\,\mathrm{d}W_t$ with
  $V(x, y) = (x^2 - 1)^2 + y^2$ and $\Sigma = 1.09 I_2$.
- Section 4.2 (`duffingDrift`, `duffingDiffusion`, `duffingDrift_eq_zero_iff_default`,
  `duffingEnergy`, `duffingEnergy_dissipation`, `duffing_kolmogorovGenerator`): stochastic damped
  Duffing oscillator with degenerate velocity forcing and Hamiltonian Lyapunov dissipation.
- Section 4.3 (`fhnDrift`, `fhnDiffusion`, `fhnNullcline`, `fhnNullcline_fold_iff`,
  `existsUnique_fhn_equilibrium_default`, `fhn_equilibrium_default_bounds`,
  `fhn_kolmogorovGenerator`): stochastic FitzHugh-Nagumo fast-slow relaxation system, cubic
  nullcline fold points, unique unstable equilibrium near $(-0.549, -0.494)$, and diagonal
  Kolmogorov generator.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_04265

open scoped Matrix
open Finset Set

/-! ## Private Differentiation Helpers on $\mathbb{R}^2$ -/

private theorem hasFDerivAt_coord (x : Fin 2 → ℝ) (i : Fin 2) :
    HasFDerivAt (fun y : Fin 2 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) i).hasFDerivAt

private theorem hasFDerivAt_coord_sq (x : Fin 2 → ℝ) (i : Fin 2) :
    HasFDerivAt (fun y : Fin 2 → ℝ => y i ^ 2)
      ((2 * x i) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) i) x := by
  simpa [Nat.cast_ofNat] using (hasFDerivAt_coord x i).pow 2

private theorem hasFDerivAt_coord_pow_four (x : Fin 2 → ℝ) (i : Fin 2) :
    HasFDerivAt (fun y : Fin 2 → ℝ => y i ^ 4)
      ((4 * x i ^ 3) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) i) x := by
  simpa [Nat.cast_ofNat] using (hasFDerivAt_coord x i).pow 4

private theorem proj_single_eq (i j : Fin 2) :
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) j)
        (Pi.single i 1) = if i = j then 1 else 0 := by
  simp only [ContinuousLinearMap.proj_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-! ## Section 4.1: 2D Double-Well Potential System -/

/-- The 2D double-well potential $V(x, y) = (x^2 - 1)^2 + y^2$. -/
def doubleWellPotential (x : Fin 2 → ℝ) : ℝ :=
  (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2

theorem doubleWellPotential_def :
    doubleWellPotential = fun x : Fin 2 → ℝ => (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2 := by
  ext x
  simp [doubleWellPotential]

@[simp]
theorem doubleWellPotential_apply (x : Fin 2 → ℝ) :
    doubleWellPotential x = (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2 := by
  simp [doubleWellPotential]

/-- The negative-gradient drift $-\nabla V(x, y) = (-4x(x^2 - 1), -2y)$ of the double-well
system. -/
def doubleWellDrift (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-4 * x 0 * (x 0 ^ 2 - 1), -2 * x 1]

theorem doubleWellDrift_def :
    doubleWellDrift = fun x : Fin 2 → ℝ => ![-4 * x 0 * (x 0 ^ 2 - 1), -2 * x 1] := by
  ext x i
  simp [doubleWellDrift]

@[simp]
theorem doubleWellDrift_apply (x : Fin 2 → ℝ) :
    doubleWellDrift x = ![-4 * x 0 * (x 0 ^ 2 - 1), -2 * x 1] := by
  simp [doubleWellDrift]

/-- Fréchet derivative of the double-well potential. -/
theorem doubleWellPotential_hasFDerivAt (x : Fin 2 → ℝ) :
    HasFDerivAt doubleWellPotential
      ((4 * x 0 * (x 0 ^ 2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) 0 +
        (2 * x 1) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) 1) x := by
  have h0 : HasFDerivAt (fun y : Fin 2 → ℝ => (y 0 ^ 2 - 1) ^ 2)
      ((2 * (x 0 ^ 2 - 1)) • ((2 * x 0) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) 0)) x := by
    simpa [Nat.cast_ofNat] using ((hasFDerivAt_coord_sq x 0).sub_const (1 : ℝ)).pow 2
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1 ^ 2)
      ((2 * x 1) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) 1) x :=
    hasFDerivAt_coord_sq x 1
  have heq : doubleWellPotential = fun y : Fin 2 → ℝ => (y 0 ^ 2 - 1) ^ 2 + y 1 ^ 2 :=
    doubleWellPotential_def
  rw [heq]
  convert h0.add h1 using 1
  ext v
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Partial derivatives of `doubleWellPotential` equal the negative components of
`doubleWellDrift`. -/
theorem hasFDerivAt_doubleWellPotential (x : Fin 2 → ℝ) (i : Fin 2) :
    fderiv ℝ doubleWellPotential x (Pi.single i 1) = -doubleWellDrift x i := by
  rw [(doubleWellPotential_hasFDerivAt x).fderiv]
  simp only [add_apply, smul_apply, proj_single_eq,
    smul_eq_mul, doubleWellDrift_apply]
  fin_cases i <;> norm_num

/-- Isotropic diffusion matrix $\Sigma = 1.09 I_2$ for the double-well system. -/
def doubleWellDiffusion : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ => (1.09 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem doubleWellDiffusion_def :
    doubleWellDiffusion = fun _ : Fin 2 → ℝ => (1.09 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext x i j
  simp [doubleWellDiffusion]

@[simp]
theorem doubleWellDiffusion_apply (x : Fin 2 → ℝ) :
    doubleWellDiffusion x = (1.09 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp [doubleWellDiffusion]

/-- State-space domain $[-3, 3] \times [-4, 4]$ for the double-well experiment. -/
def doubleWellDomain : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Icc (-3 : ℝ) 3 ∧ x 1 ∈ Icc (-4 : ℝ) 4}

/-- Number of grid subdivisions per coordinate ($32$) in the double-well discretization. -/
def doubleWellGridSize : ℕ := 32

/-- Total number of bandit grid actions ($32 \times 32 = 1024$) in the double-well experiment. -/
def doubleWellActionCount : ℕ := doubleWellGridSize * doubleWellGridSize

theorem doubleWellActionCount_eq : doubleWellActionCount = 1024 := by
  simp [doubleWellActionCount, doubleWellGridSize]

/-- $\varepsilon$-greedy parameter $\varepsilon = 0.35$ in the double-well bandit experiment. -/
def doubleWellEpsGreedy : ℝ := 0.35

/-- Exploration bonus coefficient $\alpha_{\mathrm{exp}} = 0.15$ in the double-well experiment. -/
def doubleWellExplorationCoeff : ℝ := 0.15

/-- Nonnegativity of the double-well potential $V(x, y) \ge 0$. -/
theorem doubleWellPotential_nonneg (x : Fin 2 → ℝ) : 0 ≤ doubleWellPotential x := by
  rw [doubleWellPotential_apply]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Global minima of the double-well potential are the two wells $(\pm 1, 0)$. -/
theorem doubleWellPotential_eq_zero_iff (x : Fin 2 → ℝ) :
    doubleWellPotential x = 0 ↔ x = ![-1, 0] ∨ x = ![1, 0] := by
  simp only [doubleWellPotential_apply]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    sub_eq_zero, sq_eq_one_iff]
  constructor
  · rintro ⟨h0 | h0, h1⟩
    · right
      ext i
      fin_cases i <;> simp [h0, h1]
    · left
      ext i
      fin_cases i <;> simp [h0, h1]
  · rintro (rfl | rfl) <;> norm_num

/-- Equilibria of the double-well drift are the two wells $(\pm 1, 0)$ and the saddle $(0, 0)$. -/
theorem doubleWellDrift_eq_zero_iff (x : Fin 2 → ℝ) :
    doubleWellDrift x = 0 ↔ x = ![-1, 0] ∨ x = ![0, 0] ∨ x = ![1, 0] := by
  constructor
  · intro hx
    have h0 : -4 * x 0 * (x 0 ^ 2 - 1) = 0 := by
      simpa [doubleWellDrift_apply] using congrFun hx 0
    have h1 : -2 * x 1 = 0 := by
      simpa [doubleWellDrift_apply] using congrFun hx 1
    have hx1 : x 1 = 0 := by linarith
    have hfac : x 0 = 0 ∨ x 0 ^ 2 = 1 := by
      rcases mul_eq_zero.mp h0 with h | h
      · left; linarith
      · right; linarith
    rcases hfac with hx0 | hx0sq
    · right; left
      ext i; fin_cases i <;> simp [hx0, hx1]
    · rcases sq_eq_one_iff.mp hx0sq with hx0 | hx0
      · right; right
        ext i; fin_cases i <;> simp [hx0, hx1]
      · left
        ext i; fin_cases i <;> simp [hx0, hx1]
  · rintro (rfl | rfl | rfl) <;> ext i <;> fin_cases i <;> norm_num

/-- Barrier height $V(0, 0) = 1$ at the saddle point. -/
theorem doubleWellPotential_saddle : doubleWellPotential ![0, 0] = 1 := by
  norm_num [doubleWellPotential_apply]

/-- Explicit Kolmogorov generator for the 2D double-well system. -/
theorem doubleWell_kolmogorovGenerator (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    kolmogorovGenerator doubleWellDrift doubleWellDiffusion f x =
      (-4 * x 0 * (x 0 ^ 2 - 1)) * fderiv ℝ f x (Pi.single 0 1) +
        (-2 * x 1) * fderiv ℝ f x (Pi.single 1 1) +
        (1 / 2 : ℝ) * (1.09 : ℝ) ^ 2 *
          (fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 0 1)) x (Pi.single 0 1) +
            fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 1 1)) x (Pi.single 1 1)) := by
  have hdiff : doubleWellDiffusion x * (doubleWellDiffusion x)ᵀ =
      ((1.09 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [doubleWellDiffusion_apply, Matrix.mul_apply, Fin.sum_univ_two, sq]
  simp only [kolmogorovGenerator_apply, doubleWellDrift_apply, hdiff, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  norm_num
  ring

/-! ## Section 4.2: Stochastic Duffing Oscillator -/

/-- Deterministic drift $b(x, v) = (v, -\delta v - \alpha x - \beta x^3)$ of the damped Duffing
oscillator. -/
def duffingDrift (δ α β : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -δ * x 1 - α * x 0 - β * x 0 ^ 3]

theorem duffingDrift_def (δ α β : ℝ) :
    duffingDrift δ α β = fun x : Fin 2 → ℝ => ![x 1, -δ * x 1 - α * x 0 - β * x 0 ^ 3] := by
  ext x i
  simp [duffingDrift]

@[simp]
theorem duffingDrift_apply (δ α β : ℝ) (x : Fin 2 → ℝ) :
    duffingDrift δ α β x = ![x 1, -δ * x 1 - α * x 0 - β * x 0 ^ 3] := by
  simp [duffingDrift]

/-- Degenerate $2 \times 1$ diffusion matrix $\sigma_{\mathrm{mat}} = (0, \sigma)^\top$ forcing
only the velocity coordinate. -/
def duffingDiffusion (σ : ℝ) : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ :=
  fun _ => Matrix.of ![![0], ![σ]]

theorem duffingDiffusion_def (σ : ℝ) :
    duffingDiffusion σ = fun _ : Fin 2 → ℝ => Matrix.of ![![0], ![σ]] := by
  ext x i j
  simp [duffingDiffusion]

@[simp]
theorem duffingDiffusion_apply (σ : ℝ) (x : Fin 2 → ℝ) :
    duffingDiffusion σ x = Matrix.of ![![0], ![σ]] := by
  simp [duffingDiffusion]

/-- Default damping parameter $\delta = 0.5$ in the Duffing experiment. -/
def duffingDefaultDelta : ℝ := 0.5

/-- Default linear stiffness parameter $\alpha = -1$ in the Duffing experiment. -/
def duffingDefaultAlpha : ℝ := -1

/-- Default cubic stiffness parameter $\beta = 1$ in the Duffing experiment. -/
def duffingDefaultBeta : ℝ := 1

/-- Default noise intensity $\sigma = 0.15$ in the Duffing experiment. -/
def duffingDefaultSigma : ℝ := 0.15

/-- Equilibria of the default Duffing drift ($\delta = 0.5, \alpha = -1, \beta = 1$) are the
two stable wells $(\pm 1, 0)$ and the saddle $(0, 0)$. -/
theorem duffingDrift_eq_zero_iff_default (x : Fin 2 → ℝ) :
    duffingDrift 0.5 (-1) 1 x = 0 ↔ x = ![-1, 0] ∨ x = ![0, 0] ∨ x = ![1, 0] := by
  constructor
  · intro hx
    have hx1 : x 1 = 0 := by
      simpa [duffingDrift_apply] using congrFun hx 0
    have h1 : -0.5 * x 1 - (-1) * x 0 - 1 * x 0 ^ 3 = 0 := by
      simpa [duffingDrift_apply] using congrFun hx 1
    have hcub : x 0 * (1 - x 0 ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hcub with hx0 | hsq
    · right; left
      ext i; fin_cases i <;> simp [hx0, hx1]
    · have hx0sq : x 0 ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hx0sq with hx0 | hx0
      · right; right
        ext i; fin_cases i <;> simp [hx0, hx1]
      · left
        ext i; fin_cases i <;> simp [hx0, hx1]
  · rintro (rfl | rfl | rfl) <;> ext i <;> fin_cases i <;> norm_num

/-- Total Hamiltonian / Lyapunov energy
$E(x, v) = \frac{1}{2} v^2 + \frac{1}{2}\alpha x^2 + \frac{1}{4}\beta x^4$ of the Duffing
oscillator. -/
def duffingEnergy (α β : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * α * x 0 ^ 2 + (1 / 4 : ℝ) * β * x 0 ^ 4

theorem duffingEnergy_def (α β : ℝ) :
    duffingEnergy α β = fun x : Fin 2 → ℝ =>
      (1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * α * x 0 ^ 2 + (1 / 4 : ℝ) * β * x 0 ^ 4 := by
  ext x
  simp [duffingEnergy]

@[simp]
theorem duffingEnergy_apply (α β : ℝ) (x : Fin 2 → ℝ) :
    duffingEnergy α β x =
      (1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * α * x 0 ^ 2 + (1 / 4 : ℝ) * β * x 0 ^ 4 := by
  simp [duffingEnergy]

/-- Fréchet derivative of the Duffing Hamiltonian energy. -/
theorem duffingEnergy_hasFDerivAt (α β : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (duffingEnergy α β)
      ((α * x 0 + β * x 0 ^ 3) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) 0 +
        x 1 •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) 1) x := by
  have h1 : HasFDerivAt (fun y : Fin 2 → ℝ => (1 / 2 : ℝ) * y 1 ^ 2)
      (((1 / 2 : ℝ) * (2 * x 1)) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) 1) x := by
    simpa [smul_smul] using (hasFDerivAt_coord_sq x 1).const_mul (1 / 2 : ℝ)
  have h0a : HasFDerivAt (fun y : Fin 2 → ℝ => (1 / 2 : ℝ) * α * y 0 ^ 2)
      (((1 / 2 : ℝ) * α * (2 * x 0)) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) 0) x := by
    simpa [smul_smul] using (hasFDerivAt_coord_sq x 0).const_mul ((1 / 2 : ℝ) * α)
  have h0b : HasFDerivAt (fun y : Fin 2 → ℝ => (1 / 4 : ℝ) * β * y 0 ^ 4)
      (((1 / 4 : ℝ) * β * (4 * x 0 ^ 3)) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ : Fin 2 => ℝ) 0) x := by
    simpa [smul_smul] using (hasFDerivAt_coord_pow_four x 0).const_mul ((1 / 4 : ℝ) * β)
  have heq : duffingEnergy α β = fun y : Fin 2 → ℝ =>
      (1 / 2 : ℝ) * y 1 ^ 2 + (1 / 2 : ℝ) * α * y 0 ^ 2 + (1 / 4 : ℝ) * β * y 0 ^ 4 :=
    duffingEnergy_def α β
  rw [heq]
  convert (h1.add h0a).add h0b using 1
  ext v
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Deterministic energy dissipation identity $\nabla E(x) \cdot b(x) = -\delta v^2$. -/
theorem duffingEnergy_dissipation (δ α β : ℝ) (x : Fin 2 → ℝ) :
    ∑ i : Fin 2, fderiv ℝ (duffingEnergy α β) x (Pi.single i 1) * duffingDrift δ α β x i =
      -δ * x 1 ^ 2 := by
  rw [(duffingEnergy_hasFDerivAt α β x).fderiv]
  simp only [Fin.sum_univ_two, add_apply, smul_apply,
    proj_single_eq, smul_eq_mul, duffingDrift_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num
  ring

/-- Non-positivity of deterministic Duffing energy dissipation for damping $\delta \ge 0$. -/
theorem duffingEnergy_dissipation_nonpos {δ : ℝ} (hδ : 0 ≤ δ) (α β : ℝ) (x : Fin 2 → ℝ) :
    ∑ i : Fin 2, fderiv ℝ (duffingEnergy α β) x (Pi.single i 1) * duffingDrift δ α β x i ≤ 0 := by
  rw [duffingEnergy_dissipation]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (sq_nonneg _)

/-- Explicit degenerate Kolmogorov generator for the stochastic Duffing oscillator, showing that
second-order diffusion acts exclusively in the velocity coordinate $x_1$. -/
theorem duffing_kolmogorovGenerator (δ α β σ : ℝ) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    kolmogorovGenerator (duffingDrift δ α β) (duffingDiffusion σ) f x =
      x 1 * fderiv ℝ f x (Pi.single 0 1) +
        (-δ * x 1 - α * x 0 - β * x 0 ^ 3) * fderiv ℝ f x (Pi.single 1 1) +
        (1 / 2 : ℝ) * σ ^ 2 *
          fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 1 1)) x (Pi.single 1 1) := by
  have hdiff00 : (duffingDiffusion σ x * (duffingDiffusion σ x)ᵀ) 0 0 = 0 := by
    simp [duffingDiffusion_apply, Matrix.mul_apply]
  have hdiff01 : (duffingDiffusion σ x * (duffingDiffusion σ x)ᵀ) 0 1 = 0 := by
    simp [duffingDiffusion_apply, Matrix.mul_apply]
  have hdiff10 : (duffingDiffusion σ x * (duffingDiffusion σ x)ᵀ) 1 0 = 0 := by
    simp [duffingDiffusion_apply, Matrix.mul_apply]
  have hdiff11 : (duffingDiffusion σ x * (duffingDiffusion σ x)ᵀ) 1 1 = σ ^ 2 := by
    simp [duffingDiffusion_apply, Matrix.mul_apply, sq]
  simp only [kolmogorovGenerator_apply, duffingDrift_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, hdiff00, hdiff01, hdiff10, hdiff11]
  norm_num
  ring

/-! ## Section 4.3: Stochastic FitzHugh-Nagumo Model -/

/-- Deterministic drift $b(x, y) = (x - \frac{1}{3} x^3 - y, \varepsilon(x + a_1 - a_2 y))$ of
the FitzHugh-Nagumo model. -/
def fhnDrift (ε a₁ a₂ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 - (1 / 3 : ℝ) * x 0 ^ 3 - x 1, ε * (x 0 + a₁ - a₂ * x 1)]

theorem fhnDrift_def (ε a₁ a₂ : ℝ) :
    fhnDrift ε a₁ a₂ = fun x : Fin 2 → ℝ =>
      ![x 0 - (1 / 3 : ℝ) * x 0 ^ 3 - x 1, ε * (x 0 + a₁ - a₂ * x 1)] := by
  ext x i
  simp [fhnDrift]

@[simp]
theorem fhnDrift_apply (ε a₁ a₂ : ℝ) (x : Fin 2 → ℝ) :
    fhnDrift ε a₁ a₂ x = ![x 0 - (1 / 3 : ℝ) * x 0 ^ 3 - x 1, ε * (x 0 + a₁ - a₂ * x 1)] := by
  simp [fhnDrift]

/-- Diagonal diffusion matrix $\mathrm{diag}(\sigma_1, \sigma_2)$ of the stochastic
FitzHugh-Nagumo model. -/
def fhnDiffusion (σ₁ σ₂ : ℝ) : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ => Matrix.diagonal ![σ₁, σ₂]

theorem fhnDiffusion_def (σ₁ σ₂ : ℝ) :
    fhnDiffusion σ₁ σ₂ = fun _ : Fin 2 → ℝ => Matrix.diagonal ![σ₁, σ₂] := by
  ext x i j
  simp [fhnDiffusion]

@[simp]
theorem fhnDiffusion_apply (σ₁ σ₂ : ℝ) (x : Fin 2 → ℝ) :
    fhnDiffusion σ₁ σ₂ x = Matrix.diagonal ![σ₁, σ₂] := by
  simp [fhnDiffusion]

/-- Default timescale separation $\varepsilon = 0.01$ in the FitzHugh-Nagumo experiment. -/
def fhnDefaultEps : ℝ := 0.01

/-- Default excitability shift $a_1 = 0.5$ in the FitzHugh-Nagumo experiment. -/
def fhnDefaultA₁ : ℝ := 0.5

/-- Default recovery damping $a_2 = 0.1$ in the FitzHugh-Nagumo experiment. -/
def fhnDefaultA₂ : ℝ := 0.1

/-- Default fast-variable noise intensity $\sigma_1 = 10^{-3}$. -/
def fhnDefaultSigma₁ : ℝ := 1e-3

/-- Default slow-variable noise intensity $\sigma_2 = 10^{-5}$. -/
def fhnDefaultSigma₂ : ℝ := 1e-5

/-- Larger-noise regime fast-variable noise intensity $\sigma_1 = 0.5$. -/
def fhnLargeNoiseSigma₁ : ℝ := 0.5

/-- Larger-noise regime slow-variable noise intensity $\sigma_2 = 0.5$. -/
def fhnLargeNoiseSigma₂ : ℝ := 0.5

/-- Cubic $x$-nullcline $y = x - \frac{1}{3} x^3$ of the FitzHugh-Nagumo fast subsystem. -/
def fhnNullcline (x : ℝ) : ℝ :=
  x - (1 / 3 : ℝ) * x ^ 3

theorem fhnNullcline_def :
    fhnNullcline = fun x : ℝ => x - (1 / 3 : ℝ) * x ^ 3 := by
  ext x
  simp [fhnNullcline]

@[simp]
theorem fhnNullcline_apply (x : ℝ) :
    fhnNullcline x = x - (1 / 3 : ℝ) * x ^ 3 := by
  simp [fhnNullcline]

/-- Derivative of the cubic $x$-nullcline is $1 - x^2$. -/
theorem hasDerivAt_fhnNullcline (x : ℝ) :
    HasDerivAt fhnNullcline (1 - x ^ 2) x := by
  have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hcube : HasDerivAt (fun t : ℝ => (1 / 3 : ℝ) * t ^ 3) ((1 / 3 : ℝ) * (3 * x ^ 2)) x := by
    simpa [Nat.cast_ofNat] using (hx.pow 3).const_mul (1 / 3 : ℝ)
  rw [fhnNullcline_def]
  convert hx.sub hcube using 1
  ring

/-- The fold points of the cubic $x$-nullcline occur at $x = \pm 1$. -/
theorem fhnNullcline_fold_iff (x : ℝ) :
    1 - x ^ 2 = 0 ↔ x = -1 ∨ x = 1 := by
  constructor
  · intro h
    have hxsq : x ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hxsq with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2
  · rintro (rfl | rfl) <;> norm_num

private def fhnReducedPoly (t : ℝ) : ℝ :=
  (1 / 3 : ℝ) * t ^ 3 + 9 * t + 5

private theorem strictMono_fhnReducedPoly : StrictMono fhnReducedPoly := by
  intro a b hab
  have hdiff : fhnReducedPoly b - fhnReducedPoly a =
      (b - a) * ((1 / 3 : ℝ) * ((b + (1 / 2 : ℝ) * a) ^ 2 + (3 / 4 : ℝ) * a ^ 2) + 9) := by
    dsimp [fhnReducedPoly]
    ring
  have hpos : 0 < (b - a) *
      ((1 / 3 : ℝ) * ((b + (1 / 2 : ℝ) * a) ^ 2 + (3 / 4 : ℝ) * a ^ 2) + 9) := by
    refine mul_pos (sub_pos.mpr hab) ?_
    nlinarith [sq_nonneg (b + (1 / 2 : ℝ) * a), sq_nonneg a]
  linarith

private theorem fhnDrift_default_eq_zero_iff (x : Fin 2 → ℝ) :
    fhnDrift 0.01 0.5 0.1 x = 0 ↔ fhnReducedPoly (x 0) = 0 ∧ x 1 = 10 * x 0 + 5 := by
  constructor
  · intro hx
    have h0 : x 0 - (1 / 3 : ℝ) * x 0 ^ 3 - x 1 = 0 := by
      simpa [fhnDrift_apply] using congrFun hx 0
    have h1 : 0.01 * (x 0 + 0.5 - 0.1 * x 1) = 0 := by
      simpa [fhnDrift_apply] using congrFun hx 1
    have hy : x 1 = 10 * x 0 + 5 := by linarith
    refine ⟨?_, hy⟩
    dsimp [fhnReducedPoly]
    linarith
  · rintro ⟨hg, hy⟩
    dsimp [fhnReducedPoly] at hg
    ext i
    fin_cases i
    · simp only [fhnDrift_apply, Fin.zero_eta, Matrix.cons_val_zero, Pi.zero_apply]
      linarith
    · simp only [fhnDrift_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        Pi.zero_apply]
      rw [hy]
      ring

/-- Tight localization of any default FitzHugh-Nagumo equilibrium near $(-0.549, -0.494)$. -/
theorem fhn_equilibrium_default_bounds {x : Fin 2 → ℝ} (hx : fhnDrift 0.01 0.5 0.1 x = 0) :
    (-0.550 < x 0 ∧ x 0 < -0.548) ∧ (-0.50 < x 1 ∧ x 1 < -0.48) := by
  obtain ⟨hg, hy⟩ := (fhnDrift_default_eq_zero_iff x).mp hx
  have hlo : fhnReducedPoly (-0.550) < fhnReducedPoly (x 0) := by
    rw [hg]
    norm_num [fhnReducedPoly]
  have hhi : fhnReducedPoly (x 0) < fhnReducedPoly (-0.548) := by
    rw [hg]
    norm_num [fhnReducedPoly]
  have hx0_lo : -0.550 < x 0 := strictMono_fhnReducedPoly.lt_iff_lt.mp hlo
  have hx0_hi : x 0 < -0.548 := strictMono_fhnReducedPoly.lt_iff_lt.mp hhi
  exact ⟨⟨hx0_lo, hx0_hi⟩, ⟨by linarith, by linarith⟩⟩

/-- Existence and uniqueness of the deterministic FitzHugh-Nagumo fixed point for default
parameters $\varepsilon = 0.01, a_1 = 0.5, a_2 = 0.1$. -/
theorem existsUnique_fhn_equilibrium_default :
    ∃! x : Fin 2 → ℝ, fhnDrift 0.01 0.5 0.1 x = 0 := by
  have hcont : Continuous fhnReducedPoly := by
    unfold fhnReducedPoly
    fun_prop
  have hneg : fhnReducedPoly (-0.550) ≤ 0 := by norm_num [fhnReducedPoly]
  have hpos : 0 ≤ fhnReducedPoly (-0.548) := by norm_num [fhnReducedPoly]
  have hmem : (0 : ℝ) ∈ Icc (fhnReducedPoly (-0.550)) (fhnReducedPoly (-0.548)) := ⟨hneg, hpos⟩
  obtain ⟨t₀, _, ht₀⟩ :=
    intermediate_value_Icc (by norm_num : (-0.550 : ℝ) ≤ -0.548) hcont.continuousOn hmem
  refine ⟨![t₀, 10 * t₀ + 5], ?_, ?_⟩
  · exact (fhnDrift_default_eq_zero_iff _).mpr ⟨ht₀, rfl⟩
  · intro x hx
    obtain ⟨hg, hy⟩ := (fhnDrift_default_eq_zero_iff x).mp hx
    have hxt : x 0 = t₀ := strictMono_fhnReducedPoly.injective (hg.trans ht₀.symm)
    ext i
    fin_cases i
    · simpa using hxt
    · simp [hy, hxt]

/-- Explicit diagonal Kolmogorov generator for the stochastic FitzHugh-Nagumo model. -/
theorem fhn_kolmogorovGenerator (ε a₁ a₂ σ₁ σ₂ : ℝ) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    kolmogorovGenerator (fhnDrift ε a₁ a₂) (fhnDiffusion σ₁ σ₂) f x =
      (x 0 - (1 / 3 : ℝ) * x 0 ^ 3 - x 1) * fderiv ℝ f x (Pi.single 0 1) +
        (ε * (x 0 + a₁ - a₂ * x 1)) * fderiv ℝ f x (Pi.single 1 1) +
        (1 / 2 : ℝ) *
          (σ₁ ^ 2 * fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 0 1)) x (Pi.single 0 1) +
            σ₂ ^ 2 * fderiv ℝ (fun y => fderiv ℝ f y (Pi.single 1 1)) x (Pi.single 1 1)) := by
  have hdiff : fhnDiffusion σ₁ σ₂ x * (fhnDiffusion σ₁ σ₂ x)ᵀ =
      Matrix.diagonal ![σ₁ ^ 2, σ₂ ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fhnDiffusion_apply, Matrix.mul_apply, Matrix.diagonal_apply, sq]
  simp only [kolmogorovGenerator_apply, fhnDrift_apply, hdiff, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply]
  norm_num

end Papers.arxiv_2509_04265
