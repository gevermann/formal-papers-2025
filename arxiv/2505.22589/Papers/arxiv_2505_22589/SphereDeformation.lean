module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_22589.GeneralizedRicciFlow

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sphere Deformation Building Blocks and Diagonal Curvature Reduction

This module formalizes the universal sphere deformation functions and the diagonal generalized
Ricci flow calculus used for all-$N$ even and odd sphere flows in Section 2.3 and Section 3.3 of
Bychkov and Litvinov, *On dual regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models*
(`arXiv:2505.22589v2`), proved under standard Lean axioms:

1. **Universal sphere deformation functions**: `sinProdSq`, `sphereF`, `sphereS`, `sphereS0`,
   `sphereB`, and `sphereBIm` for arbitrary $N \ge 1$, together with the logarithmic derivative
   identity `sphereB_eq_neg_half_I_mul_deriv_log_sphereS`.
2. **Diagonal curvature and flux divergence**: `diagLogHalf`, `ricciTensorCoord_diagonal_of_ne`,
   `ricciTensorCoord_diagonal_self`, `divH_diagonal`, and the real-to-complex reduction
   `solvesGeneralizedRicciFlowAt_of_real_diag_imag_B`.
3. **Derivative table and telescoping identities**: partial derivatives of `sphereF` and `sphereS`,
   auxiliary indexing functions `pExt`, `mNat`, `dNat`, `kNat`, `psiNat`, and the telescoping
   identity `sphere_telescope_step`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Filter Matrix Set
open scoped Topology

/-! ### 1. Universal Sphere Deformation Building Blocks -/

/-- Partial sine-squared product $P_k(\boldsymbol{\theta}) = \prod_{j < k} \sin^2 \theta_j$. -/
@[expose] def sinProdSq (N : ℕ) (θ : Fin N → ℝ) (k : Fin N) : ℝ :=
  ∏ j ∈ Finset.univ.filter (· < k), Real.sin (θ j) ^ 2

theorem sinProdSq_def (N : ℕ) (θ : Fin N → ℝ) (k : Fin N) :
    sinProdSq N θ k = ∏ j ∈ Finset.univ.filter (· < k), Real.sin (θ j) ^ 2 := rfl

@[simp] theorem sinProdSq_apply (N : ℕ) (θ : Fin N → ℝ) (k : Fin N) :
    sinProdSq N θ k = ∏ j ∈ Finset.univ.filter (· < k), Real.sin (θ j) ^ 2 := rfl

/-- Deformation denominator factor
$F_k(\boldsymbol{\theta}) =
\bigl(1 - \kappa^2 P_k(\boldsymbol{\theta})^2 \sin^2\theta_k\bigr)^{-1}$. -/
@[expose] def sphereF (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) : ℝ :=
  (1 - κ ^ 2 * sinProdSq N θ k ^ 2 * Real.sin (θ k) ^ 2)⁻¹

theorem sphereF_def (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) :
    sphereF N κ θ k = (1 - κ ^ 2 * sinProdSq N θ k ^ 2 * Real.sin (θ k) ^ 2)⁻¹ := rfl

@[simp] theorem sphereF_apply (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) :
    sphereF N κ θ k = (1 - κ ^ 2 * sinProdSq N θ k ^ 2 * Real.sin (θ k) ^ 2)⁻¹ := rfl

/-- Deformed polar metric coefficient
$S_k(\boldsymbol{\theta}) = \kappa P_k(\boldsymbol{\theta}) F_k(\boldsymbol{\theta})$. -/
@[expose] def sphereS (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) : ℝ :=
  κ * sinProdSq N θ k * sphereF N κ θ k

theorem sphereS_def (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) :
    sphereS N κ θ k = κ * sinProdSq N θ k * sphereF N κ θ k := rfl

@[simp] theorem sphereS_apply (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) :
    sphereS N κ θ k = κ * sinProdSq N θ k * sphereF N κ θ k := rfl

/-- Odd-sphere $\chi$-fiber metric coefficient
$S_0(\boldsymbol{\theta}) = \kappa \prod_{j=1}^N \sin^2\theta_j$. -/
@[expose] def sphereS0 (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) : ℝ := κ * ∏ j : Fin N, Real.sin (θ j) ^ 2

theorem sphereS0_def (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) :
    sphereS0 N κ θ = κ * ∏ j : Fin N, Real.sin (θ j) ^ 2 := rfl

@[simp] theorem sphereS0_apply (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) :
    sphereS0 N κ θ = κ * ∏ j : Fin N, Real.sin (θ j) ^ 2 := rfl

/-- Deformed Kalb-Ramond 2-form coefficient
$b_k(\boldsymbol{\theta}) = -\frac{i \kappa^2}{2} P_k(\boldsymbol{\theta})^2 \sin(2\theta_k)
F_k(\boldsymbol{\theta})$. -/
@[expose] def sphereB (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) : ℂ :=
  -(Complex.I * (κ : ℂ) ^ 2 / 2) *
    (sinProdSq N θ k ^ 2 * Real.sin (2 * θ k) * sphereF N κ θ k : ℝ)

theorem sphereB_def (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) :
    sphereB N κ θ k = -(Complex.I * (κ : ℂ) ^ 2 / 2) *
      (sinProdSq N θ k ^ 2 * Real.sin (2 * θ k) * sphereF N κ θ k : ℝ) := rfl

@[simp] theorem sphereB_apply (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) :
    sphereB N κ θ k = -(Complex.I * (κ : ℂ) ^ 2 / 2) *
      (sinProdSq N θ k ^ 2 * Real.sin (2 * θ k) * sphereF N κ θ k : ℝ) := rfl

theorem sinProdSq_nonneg (N : ℕ) (θ : Fin N → ℝ) (k : Fin N) : 0 ≤ sinProdSq N θ k :=
  Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

theorem sinProdSq_le_one (N : ℕ) (θ : Fin N → ℝ) (k : Fin N) : sinProdSq N θ k ≤ 1 := by
  rw [sinProdSq_apply]
  exact (Finset.prod_induction (fun j : Fin N ↦ Real.sin (θ j) ^ 2) (fun z ↦ 0 ≤ z ∧ z ≤ 1)
    (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦ ⟨mul_nonneg ha0 hb0, by nlinarith⟩)
    ⟨zero_le_one, le_rfl⟩ fun _ _ ↦ ⟨sq_nonneg _, Real.sin_sq_le_one _⟩).2

theorem sinProdSq_pos {N : ℕ} {θ : Fin N → ℝ} (k : Fin N)
    (hsin : ∀ j : Fin N, j < k → Real.sin (θ j) ≠ 0) : 0 < sinProdSq N θ k :=
  Finset.prod_pos fun j hj ↦ sq_pos_of_ne_zero (hsin j (Finset.mem_filter.mp hj).2)

theorem sinProdSq_update_of_ge {N : ℕ} (θ : Fin N → ℝ) {a k : Fin N} (hak : k ≤ a) (s : ℝ) :
    sinProdSq N (Function.update θ a s) k = sinProdSq N θ k := by
  rw [sinProdSq_apply, sinProdSq_apply]
  exact Finset.prod_congr rfl fun j hj ↦ by
    simp [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hak))]

theorem one_sub_sphereDenom_pos {N : ℕ} {κ : ℝ} (hκ : |κ| < 1) (θ : Fin N → ℝ) (k : Fin N) :
    0 < 1 - κ ^ 2 * sinProdSq N θ k ^ 2 * Real.sin (θ k) ^ 2 := by
  obtain ⟨hκl, hκu⟩ := abs_lt.mp hκ
  have hP2 : sinProdSq N θ k ^ 2 ≤ 1 :=
    pow_le_one₀ (sinProdSq_nonneg N θ k) (sinProdSq_le_one N θ k)
  have hprod : sinProdSq N θ k ^ 2 * Real.sin (θ k) ^ 2 ≤ 1 := by
    simpa using mul_le_mul hP2 (Real.sin_sq_le_one _) (sq_nonneg _) zero_le_one
  have hmul := mul_le_of_le_one_right (sq_nonneg κ) hprod
  nlinarith

theorem sphereF_pos {N : ℕ} {κ : ℝ} (hκ : |κ| < 1) (θ : Fin N → ℝ) (k : Fin N) :
    0 < sphereF N κ θ k :=
  inv_pos.mpr (one_sub_sphereDenom_pos hκ θ k)

/-- Exact logarithmic derivative representation
$b_k(\boldsymbol{\theta}) = -\frac{i}{2}\frac{\partial}{\partial \theta_k}
\log S_k(\boldsymbol{\theta})$ on the nondegenerate locus. -/
theorem sphereB_eq_neg_half_I_mul_deriv_log_sphereS {N : ℕ} {κ : ℝ} {θ : Fin N → ℝ} {k : Fin N}
    (hκ : κ ≠ 0) (hsin : ∀ j : Fin N, j < k → Real.sin (θ j) ≠ 0)
    (hden : 1 - κ ^ 2 * sinProdSq N θ k ^ 2 * Real.sin (θ k) ^ 2 ≠ 0) :
    -(Complex.I / 2) *
        Complex.ofReal (deriv (fun s : ℝ ↦ Real.log (sphereS N κ (Function.update θ k s) k))
          (θ k)) =
      sphereB N κ θ k := by
  set P := sinProdSq N θ k
  have hP : P ≠ 0 := (sinProdSq_pos k hsin).ne'
  have hd_sin2 : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin (θ k) * Real.cos (θ k))
      (θ k) := by
    convert (Real.hasDerivAt_sin (θ k)).mul (Real.hasDerivAt_sin (θ k)) using 1
    · ext s; simp [sq]
    · ring
  have hd_den : HasDerivAt (fun s : ℝ ↦ 1 - κ ^ 2 * P ^ 2 * Real.sin s ^ 2)
      (-(κ ^ 2 * P ^ 2 * (2 * Real.sin (θ k) * Real.cos (θ k)))) (θ k) := by
    simpa using (hd_sin2.const_mul (κ ^ 2 * P ^ 2)).const_sub 1
  have hd_S : HasDerivAt (fun s : ℝ ↦ sphereS N κ (Function.update θ k s) k)
      (κ * P * (κ ^ 2 * P ^ 2 * (2 * Real.sin (θ k) * Real.cos (θ k)) /
        (1 - κ ^ 2 * P ^ 2 * Real.sin (θ k) ^ 2) ^ 2)) (θ k) := by
    have hfun : (fun s : ℝ ↦ sphereS N κ (Function.update θ k s) k) =
        fun s : ℝ ↦ κ * P * (1 - κ ^ 2 * P ^ 2 * Real.sin s ^ 2)⁻¹ := by
      ext s; simp only [sphereS_apply, sphereF_apply, sinProdSq_update_of_ge θ le_rfl s,
        Function.update_self, P]
    rw [hfun]; simpa [neg_div, div_eq_mul_inv] using (hd_den.inv hden).const_mul (κ * P)
  have hS_ne : sphereS N κ (Function.update θ k (θ k)) k ≠ 0 := by
    rw [Function.update_eq_self, sphereS_apply, sphereF_apply]
    exact mul_ne_zero (mul_ne_zero hκ hP) (inv_ne_zero hden)
  rw [(hd_S.log hS_ne).deriv, Function.update_eq_self, sphereB_apply, Real.sin_two_mul,
    sphereS_apply, sphereF_apply]
  have hreal : κ * P * (κ ^ 2 * P ^ 2 * (2 * Real.sin (θ k) * Real.cos (θ k)) /
        (1 - κ ^ 2 * P ^ 2 * Real.sin (θ k) ^ 2) ^ 2) /
      (κ * P * (1 - κ ^ 2 * P ^ 2 * Real.sin (θ k) ^ 2)⁻¹) =
      κ ^ 2 * P ^ 2 * (2 * Real.sin (θ k) * Real.cos (θ k)) *
        (1 - κ ^ 2 * P ^ 2 * Real.sin (θ k) ^ 2)⁻¹ := by field_simp
  rw [hreal]; push_cast; ring

/-! ### 2. Diagonal Curvature, Flux Divergence, and Real-to-Complex Reduction -/

/-- Logarithmic partial derivative $\frac{1}{2} \partial_\alpha \log d_\mu(y)$ of a diagonal
metric profile `d`. -/
def diagLogHalf {n : ℕ} (d : (Fin n → ℝ) → (Fin n → ℝ)) (α μ : Fin n) (y : Fin n → ℝ) : ℝ :=
  coordDeriv α (fun z ↦ d z μ) y / (2 * d y μ)

theorem diagLogHalf_def {n : ℕ} (d : (Fin n → ℝ) → (Fin n → ℝ)) (α μ : Fin n) :
    diagLogHalf d α μ = fun y ↦ coordDeriv α (fun z ↦ d z μ) y / (2 * d y μ) := by rfl

theorem diagLogHalf_apply {n : ℕ} (d : (Fin n → ℝ) → (Fin n → ℝ)) (α μ : Fin n) (y : Fin n → ℝ) :
    diagLogHalf d α μ y = coordDeriv α (fun z ↦ d z μ) y / (2 * d y μ) := by rfl

private theorem deriv_ofReal_eq (f : ℝ → ℝ) (s : ℝ) :
    deriv (fun r : ℝ ↦ (f r : ℂ)) s = Complex.ofReal (deriv f s) := by
  by_cases hf : DifferentiableAt ℝ f s
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).deriv
  · have hnc : ¬DifferentiableAt ℝ (fun r : ℝ ↦ (f r : ℂ)) s := fun hc ↦
      hf ((Complex.reCLM.differentiableAt.comp s hc).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ (Complex.ofReal_re (f r)).symm))
    simp [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnc]

private theorem coordDeriv_ofReal_eq {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDeriv i (fun y ↦ (f y : ℂ)) x = Complex.ofReal (coordDeriv i f x) := by
  simp only [coordDeriv_apply]; exact deriv_ofReal_eq (fun s ↦ f (Function.update x i s)) (x i)

private theorem coordDeriv_inv_diag {n : ℕ} (d : (Fin n → ℝ) → Fin n → ℝ) {x : Fin n → ℝ}
    (r : Fin n) (hd : d x r ≠ 0)
    (hdiff : DifferentiableAt ℝ (fun s ↦ d (Function.update x r s) r) (x r)) :
    HasDerivAt (fun s ↦ (d (Function.update x r s) r)⁻¹)
      (-(coordDeriv r (fun z ↦ d z r) x) / d x r ^ 2) (x r) := by
  simpa [coordDeriv_apply, Function.update_eq_self] using
    hdiff.hasDerivAt.fun_inv (by simpa [Function.update_eq_self] using hd)

private theorem christoffel_diag_trace {n : ℕ} (d : ℝ → (Fin n → ℝ) → Fin n → ℝ) {t : ℝ}
    {x : Fin n → ℝ} (hx : ∀ i, d t x i ≠ 0) (lam rho : Fin n) :
    christoffel (fun s y ↦ Matrix.diagonal (d s y)) t x lam lam rho =
      diagLogHalf (d t) rho lam x := by
  by_cases h : lam = rho
  · subst h; exact christoffel_diagonal_self d hx lam
  · exact christoffel_diagonal_fst d hx h

/-- Off-diagonal coordinate Ricci tensor `ricciTensorCoord` of a diagonal metric. -/
theorem ricciTensorCoord_diagonal_of_ne {n : ℕ} (d : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    {t : ℝ} {x : Fin n → ℝ} (hd : ∀ᶠ y in 𝓝 x, ∀ i, d t y i ≠ 0) {mu nu : Fin n} (hmn : mu ≠ nu) :
    ricciTensorCoord (fun s y ↦ Matrix.diagonal (d s y)) t x mu nu =
      coordDeriv mu (diagLogHalf (d t) nu mu) x - coordDeriv nu (diagLogHalf (d t) mu mu) x +
        ∑ rho ∈ (Finset.univ.erase mu).erase nu, (-coordDeriv nu (diagLogHalf (d t) mu rho) x -
          diagLogHalf (d t) nu rho x * diagLogHalf (d t) mu rho x +
          diagLogHalf (d t) mu rho x * diagLogHalf (d t) nu mu x +
          diagLogHalf (d t) nu rho x * diagLogHalf (d t) mu nu x) := by
  have hdx := hd.self_of_nhds
  rw [ricciTensorCoord_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ nu), riemannTensor_self,
    zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hmn, Finset.mem_univ mu⟩),
    Finset.erase_right_comm]; congr 1
  · have hc1 : coordDeriv mu (fun y ↦ christoffel (fun s z ↦ Matrix.diagonal (d s z)) t y mu nu mu)
        x = coordDeriv mu (diagLogHalf (d t) nu mu) x :=
      coordDeriv_congr_nhds mu (hd.mono fun _ hy ↦ christoffel_diagonal_snd d hy hmn.symm)
    have hc2 : coordDeriv nu (fun y ↦ christoffel (fun s z ↦ Matrix.diagonal (d s z)) t y mu mu mu)
        x = coordDeriv nu (diagLogHalf (d t) mu mu) x :=
      coordDeriv_congr_nhds nu (hd.mono fun _ hy ↦ christoffel_diagonal_self d hy mu)
    rw [riemannTensor_apply, hc1, hc2, ← Finset.add_sum_erase _ _ (Finset.mem_univ mu),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hmn.symm, Finset.mem_univ nu⟩)]
    have hrest : ∑ lam ∈ (Finset.univ.erase mu).erase nu,
        (christoffel (fun s z ↦ Matrix.diagonal (d s z)) t x mu mu lam *
          christoffel (fun s z ↦ Matrix.diagonal (d s z)) t x lam nu mu -
        christoffel (fun s z ↦ Matrix.diagonal (d s z)) t x mu nu lam *
          christoffel (fun s z ↦ Matrix.diagonal (d s z)) t x lam mu mu) = 0 :=
      Finset.sum_eq_zero fun lam hl ↦ by
        rw [christoffel_diagonal_of_ne d hdx (Finset.mem_erase.mp hl).1
          (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 hmn.symm,
          christoffel_diagonal_of_ne d hdx hmn
          (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
          (Finset.mem_erase.mp hl).1.symm]; ring
    rw [hrest, add_zero, christoffel_diagonal_fst d hdx hmn,
      christoffel_diagonal_fst d hdx hmn.symm, christoffel_diagonal_pair d hdx hmn,
      christoffel_diagonal_pair d hdx hmn.symm]; ring
  · refine Finset.sum_congr rfl fun rho hrho ↦ ?_
    have hrn := (Finset.mem_erase.mp hrho).1
    have hrm := (Finset.mem_erase.mp (Finset.mem_erase.mp hrho).2).1
    have hc : coordDeriv nu (fun y ↦ christoffel (fun s z ↦ Matrix.diagonal (d s z)) t y rho rho mu)
        x = coordDeriv nu (diagLogHalf (d t) mu rho) x :=
      coordDeriv_congr_nhds nu (hd.mono fun _ hy ↦ christoffel_diagonal_fst d hy hrm)
    rw [riemannTensor_apply, coordDeriv_congr_nhds rho (hd.mono fun _ hy ↦
        christoffel_diagonal_of_ne d hy hrn hrm hmn.symm), coordDeriv_const, hc,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ mu),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hmn.symm, Finset.mem_univ nu⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨hrn, Finset.mem_erase.mpr ⟨hrm, Finset.mem_univ rho⟩⟩)]
    have hrest : ∑ lam ∈ ((Finset.univ.erase mu).erase nu).erase rho,
        (christoffel (fun s z ↦ Matrix.diagonal (d s z)) t x rho rho lam *
          christoffel (fun s z ↦ Matrix.diagonal (d s z)) t x lam nu mu -
        christoffel (fun s z ↦ Matrix.diagonal (d s z)) t x rho nu lam *
          christoffel (fun s z ↦ Matrix.diagonal (d s z)) t x lam rho mu) = 0 :=
      Finset.sum_eq_zero fun lam hl ↦ by
        have hlr := (Finset.mem_erase.mp hl).1
        have hln := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hlm := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
        rw [christoffel_diagonal_of_ne d hdx hln hlm hmn.symm,
          christoffel_diagonal_of_ne d hdx hrn hlr.symm hln.symm]; ring
    rw [hrest, add_zero, christoffel_diagonal_fst d hdx hrm,
      christoffel_diagonal_snd d hdx hmn.symm, christoffel_diagonal_of_ne d hdx hrn hrm hmn.symm,
      christoffel_diagonal_fst d hdx hrn, christoffel_diagonal_fst d hdx hmn.symm,
      christoffel_diagonal_of_ne d hdx hrn.symm hmn.symm hrm,
      christoffel_diagonal_snd d hdx hrn.symm]
    simp only [diagLogHalf, div_eq_mul_inv]; ring

/-- Diagonal coordinate Ricci tensor `ricciTensorCoord` of a diagonal metric. -/
theorem ricciTensorCoord_diagonal_self {n : ℕ} (d : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    {t : ℝ} {x : Fin n → ℝ} (hd : ∀ᶠ y in 𝓝 x, ∀ i, d t y i ≠ 0) (mu : Fin n)
    (hdiff_d : ∀ rho, rho ≠ mu →
      DifferentiableAt ℝ (fun s ↦ d t (Function.update x rho s) mu) (x rho) ∧
      DifferentiableAt ℝ (fun s ↦ d t (Function.update x rho s) rho) (x rho) ∧
      DifferentiableAt ℝ (fun s ↦ diagLogHalf (d t) rho mu (Function.update x rho s)) (x rho)) :
    ricciTensorCoord (fun s y ↦ Matrix.diagonal (d s y)) t x mu mu =
      -(∑ rho ∈ Finset.univ.erase mu, (coordDeriv mu (diagLogHalf (d t) mu rho) x +
          diagLogHalf (d t) mu rho x ^ 2 - diagLogHalf (d t) mu rho x *
            diagLogHalf (d t) mu mu x)) -
        d t x mu * ∑ rho ∈ Finset.univ.erase mu, (d t x rho)⁻¹ *
          (coordDeriv rho (diagLogHalf (d t) rho mu) x + diagLogHalf (d t) rho mu x *
            ((∑ lam, diagLogHalf (d t) rho lam x) - 2 * diagLogHalf (d t) rho rho x)) := by
  have hdx := hd.self_of_nhds
  rw [ricciTensorCoord_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ mu),
    riemannTensor_self, zero_add]
  have hterm : ∀ rho ∈ Finset.univ.erase mu,
      riemannTensor (fun s y ↦ Matrix.diagonal (d s y)) t x rho mu rho mu =
        -(coordDeriv mu (diagLogHalf (d t) mu rho) x + diagLogHalf (d t) mu rho x ^ 2 -
          diagLogHalf (d t) mu rho x * diagLogHalf (d t) mu mu x) -
        d t x mu * (d t x rho)⁻¹ * (coordDeriv rho (diagLogHalf (d t) rho mu) x +
          diagLogHalf (d t) rho mu x ^ 2 -
            diagLogHalf (d t) rho rho x * diagLogHalf (d t) rho mu x) -
        ∑ lam ∈ (Finset.univ.erase mu).erase rho,
          d t x mu * (d t x lam)⁻¹ * diagLogHalf (d t) lam rho x *
            diagLogHalf (d t) lam mu x := by
    intro rho hrho; have hrm := (Finset.mem_erase.mp hrho).1
    obtain ⟨hddm, hddr, hdu⟩ := hdiff_d rho hrm; rw [riemannTensor_apply]
    have h1 : coordDeriv rho
        (fun y ↦ christoffel (fun s z ↦ Matrix.diagonal (d s z)) t y rho mu mu) x =
        -(d t x mu * (d t x rho)⁻¹) * (coordDeriv rho (diagLogHalf (d t) rho mu) x +
          2 * diagLogHalf (d t) rho mu x ^ 2 -
          2 * diagLogHalf (d t) rho rho x * diagLogHalf (d t) rho mu x) := by
      have hev : (fun y ↦ -coordDeriv rho (fun z ↦ d t z mu) y / (2 * d t y rho)) =ᶠ[𝓝 x]
          fun y ↦ -(d t y mu * (d t y rho)⁻¹ * diagLogHalf (d t) rho mu y) := by
        filter_upwards [hd] with y hy
        simp only [diagLogHalf]; field_simp [hy mu]
      rw [coordDeriv_congr_nhds rho (hd.mono fun _ hy ↦ christoffel_diagonal_pair d hy hrm),
        coordDeriv_congr_nhds rho hev]
      have hd_prod := ((hddm.hasDerivAt.mul (coordDeriv_inv_diag (d t) rho (hdx rho) hddr)).mul
        hdu.hasDerivAt).neg
      rw [coordDeriv_apply, show (fun s ↦ -(d t (Function.update x rho s) mu *
            (d t (Function.update x rho s) rho)⁻¹ *
              diagLogHalf (d t) rho mu (Function.update x rho s))) =
          -(((fun s ↦ d t (Function.update x rho s) mu) *
            fun s ↦ (d t (Function.update x rho s) rho)⁻¹) *
            fun s ↦ diagLogHalf (d t) rho mu (Function.update x rho s)) by ext s; rfl,
        hd_prod.deriv]
      simp only [Pi.mul_apply, Function.update_eq_self, coordDeriv_apply, diagLogHalf]
      field_simp [hdx mu, hdx rho]; ring
    have h2 : coordDeriv mu
        (fun y ↦ christoffel (fun s z ↦ Matrix.diagonal (d s z)) t y rho rho mu) x =
        coordDeriv mu (diagLogHalf (d t) mu rho) x :=
      coordDeriv_congr_nhds mu (hd.mono fun _ hy ↦ christoffel_diagonal_fst d hy hrm)
    rw [h1, h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ mu),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrm, Finset.mem_univ rho⟩)]
    have hrest : ∑ lam ∈ (Finset.univ.erase mu).erase rho,
        (christoffel (fun s z ↦ Matrix.diagonal (d s z)) t x rho rho lam *
          christoffel (fun s z ↦ Matrix.diagonal (d s z)) t x lam mu mu -
        christoffel (fun s z ↦ Matrix.diagonal (d s z)) t x rho mu lam *
          christoffel (fun s z ↦ Matrix.diagonal (d s z)) t x lam rho mu) =
        -(∑ lam ∈ (Finset.univ.erase mu).erase rho,
          d t x mu * (d t x lam)⁻¹ * diagLogHalf (d t) lam rho x *
            diagLogHalf (d t) lam mu x) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun lam hl ↦ ?_
      rw [christoffel_diagonal_fst d hdx (Finset.mem_erase.mp hl).1.symm,
        christoffel_diagonal_pair d hdx (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1,
        christoffel_diagonal_of_ne d hdx hrm (Finset.mem_erase.mp hl).1.symm
          (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm]
      simp only [diagLogHalf]; field_simp [hdx lam, hdx mu]; ring
    rw [hrest, christoffel_diagonal_fst d hdx hrm, christoffel_diagonal_self d hdx mu,
      christoffel_diagonal_pair d hdx hrm, christoffel_diagonal_self d hdx rho,
      christoffel_diagonal_snd d hdx hrm, christoffel_diagonal_snd d hdx hrm.symm]
    simp only [diagLogHalf]; field_simp [hdx mu, hdx rho]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  let f : Fin n → Fin n → ℝ := fun rho lam ↦
    d t x mu * (d t x lam)⁻¹ * diagLogHalf (d t) lam rho x * diagLogHalf (d t) lam mu x
  have hswap : (∑ rho ∈ Finset.univ.erase mu, ∑ lam ∈ (Finset.univ.erase mu).erase rho, f rho lam) =
      ∑ rho ∈ Finset.univ.erase mu, d t x mu * (d t x rho)⁻¹ * diagLogHalf (d t) rho mu x *
        ((∑ lam, diagLogHalf (d t) rho lam x) - diagLogHalf (d t) rho mu x -
          diagLogHalf (d t) rho rho x) := by
    have hite : ∀ rho ∈ Finset.univ.erase mu,
        (∑ lam ∈ (Finset.univ.erase mu).erase rho, f rho lam) =
          ∑ lam ∈ Finset.univ.erase mu, if lam = rho then 0 else f rho lam := fun rho hrho ↦ by
      rw [← Finset.add_sum_erase _ _ hrho]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun lam hl ↦ (ite_eq_right_iff.mpr fun h ↦
        False.elim ((Finset.mem_erase.mp hl).1 h)).symm
    rw [Finset.sum_congr rfl hite, Finset.sum_comm]; refine Finset.sum_congr rfl fun lam hl ↦ ?_
    have hlm := (Finset.mem_erase.mp hl).1
    rw [← Finset.add_sum_erase _ _ hl]
    simp only [↓reduceIte, zero_add]
    rw [show (∑ rho ∈ (Finset.univ.erase mu).erase lam, if lam = rho then 0 else f rho lam) =
        d t x mu * (d t x lam)⁻¹ * diagLogHalf (d t) lam mu x *
          ∑ rho ∈ (Finset.univ.erase mu).erase lam, diagLogHalf (d t) lam rho x by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun rho hr ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((Finset.mem_erase.mp hr).1 h.symm)]
        dsimp [f]; ring]
    have htot : (∑ rho, diagLogHalf (d t) lam rho x) = diagLogHalf (d t) lam mu x +
        (diagLogHalf (d t) lam lam x +
          ∑ rho ∈ (Finset.univ.erase mu).erase lam, diagLogHalf (d t) lam rho x) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mu),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hlm, Finset.mem_univ lam⟩)]
    linarith [congr_arg (fun z ↦ d t x mu * (d t x lam)⁻¹ * diagLogHalf (d t) lam mu x * z) htot]
  rw [show (∑ r ∈ Finset.univ.erase mu, ∑ l ∈ (Finset.univ.erase mu).erase r,
      d t x mu * (d t x l)⁻¹ * diagLogHalf (d t) l r x * diagLogHalf (d t) l mu x) =
    ∑ r ∈ Finset.univ.erase mu, ∑ l ∈ (Finset.univ.erase mu).erase r, f r l from rfl, hswap,
    sub_sub, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Skew-symmetry of `hForm` in the first two indices for a skew-symmetric 2-form `β`. -/
theorem hForm_skew_12 {n : ℕ} {β : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hβ : ∀ y i j, β t y i j = -β t y j i) (y : Fin n → ℝ) (a b c : Fin n) :
    hForm β t y a b c = -hForm β t y b a c := by
  have hneg : ∀ d i j, coordDeriv d (fun z ↦ β t z i j) y = -coordDeriv d (fun z ↦ β t z j i) y :=
    fun d i j ↦ by
      rw [show (fun z ↦ β t z i j) = fun z ↦ (-1 : ℝ) * β t z j i by ext z; simp [hβ z i j],
        coordDeriv_const_mul]; ring
  simp only [hForm_apply]; rw [hneg a b c, hneg b c a, hneg c a b]; ring

private theorem hForm_self_12 {n : ℕ} {β : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hβ : ∀ y i j, β t y i j = -β t y j i) (y : Fin n → ℝ) (a c : Fin n) :
    hForm β t y a a c = 0 := by linarith [hForm_skew_12 hβ y a a c]

private theorem hForm_self_23 {n : ℕ} {β : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hβ : ∀ y i j, β t y i j = -β t y j i) (y : Fin n → ℝ) (a b : Fin n) :
    hForm β t y a b b = 0 := by rw [hForm_cyclic]; exact hForm_self_12 hβ y b a

private theorem hUpper1_diag_ev {n : ℕ} (d : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (β : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) {t : ℝ} {x : Fin n → ℝ}
    (hd : ∀ᶠ y in 𝓝 x, ∀ i, d t y i ≠ 0) (a b c : Fin n) :
    (fun y ↦ hUpper1 (fun s z ↦ Matrix.diagonal (d s z)) β t y a b c) =ᶠ[𝓝 x]
      fun y ↦ (d t y a)⁻¹ * hForm β t y a b c := by
  filter_upwards [hd] with y hy
  rw [hUpper1_apply, inv_diagonal_of_ne_zero hy, Finset.sum_eq_single a]
  · simp
  · intro r _ hr; simp [Matrix.diagonal_apply_ne _ hr.symm]
  · intro hm; exact False.elim (hm (Finset.mem_univ a))

/-- Closed-form divergence `divH` of the Kalb-Ramond flux on a diagonal metric. -/
theorem divH_diagonal {n : ℕ} (d : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    {β : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hβ : ∀ y i j, β t y i j = -β t y j i)
    {x : Fin n → ℝ} (hd : ∀ᶠ y in 𝓝 x, ∀ i, d t y i ≠ 0) (mu nu : Fin n)
    (hdiff : ∀ lam, lam ≠ mu → lam ≠ nu →
      DifferentiableAt ℝ (fun s ↦ d t (Function.update x lam s) lam) (x lam) ∧
      DifferentiableAt ℝ (fun s ↦ hForm β t (Function.update x lam s) lam mu nu) (x lam)) :
    divH (fun s y ↦ Matrix.diagonal (d s y)) β t x mu nu =
      ∑ lam ∈ (Finset.univ.erase mu).erase nu, (d t x lam)⁻¹ *
        (coordDeriv lam (fun y ↦ hForm β t y lam mu nu) x +
          ((∑ rho, diagLogHalf (d t) lam rho x) - 2 * diagLogHalf (d t) lam lam x -
            2 * diagLogHalf (d t) lam mu x - 2 * diagLogHalf (d t) lam nu x) *
            hForm β t x lam mu nu) := by
  set G : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun s y ↦ Matrix.diagonal (d s y)
  have hdx := hd.self_of_nhds
  have hh1 : ∀ a b c, hUpper1 G β t x a b c = (d t x a)⁻¹ * hForm β t x a b c :=
    fun a b c ↦ (hUpper1_diag_ev d β hd a b c).self_of_nhds
  by_cases hmn : mu = nu
  · subst hmn; rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hForm_self_23 hβ, coordDeriv_const],
      divH_apply]
    refine Finset.sum_eq_zero fun lam _ ↦ ?_
    have hc0 : coordDeriv lam (fun y ↦ hUpper1 G β t y lam mu mu) x = 0 := by
      rw [coordDeriv_congr_nhds lam ((hUpper1_diag_ev d β hd lam mu mu).mono fun y hy ↦
        (hy.trans (by dsimp only; rw [hForm_self_23 hβ, mul_zero]) :
          hUpper1 G β t y lam mu mu = 0)),
        coordDeriv_const]
    have hs1 : ∑ rho, christoffel G t x lam lam rho * hUpper1 G β t x rho mu mu = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp [hh1, hForm_self_23 hβ]
    have hs23 : ∑ rho, christoffel G t x rho lam mu * hUpper1 G β t x lam rho mu +
        ∑ rho, christoffel G t x rho lam mu * hUpper1 G β t x lam mu rho = 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun rho _ ↦ ?_
      rw [hh1, hh1, hForm_cyclic β t x lam mu rho, hForm_skew_12 hβ x mu rho lam,
        ← hForm_cyclic β t x lam rho mu]; ring
    linarith
  · rw [divH_apply]; simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hS1 : (∑ lam, coordDeriv lam (fun y ↦ hUpper1 G β t y lam mu nu) x) =
        ∑ lam ∈ (Finset.univ.erase mu).erase nu,
          ((d t x lam)⁻¹ * coordDeriv lam (fun y ↦ hForm β t y lam mu nu) x -
            2 * diagLogHalf (d t) lam lam x * (d t x lam)⁻¹ * hForm β t x lam mu nu) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mu),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hmn, Finset.mem_univ nu⟩),
        coordDeriv_congr_nhds mu ((hUpper1_diag_ev d β hd mu mu nu).mono fun y hy ↦
          (hy.trans (by dsimp only; rw [hForm_self_12 hβ, mul_zero]) :
            hUpper1 G β t y mu mu nu = 0)),
        coordDeriv_const,
        coordDeriv_congr_nhds nu ((hUpper1_diag_ev d β hd nu mu nu).mono fun y hy ↦
          (hy.trans (by dsimp only; rw [hForm_cyclic, hForm_self_23 hβ, mul_zero]) :
            hUpper1 G β t y nu mu nu = 0)),
        coordDeriv_const, zero_add, zero_add]
      refine Finset.sum_congr rfl fun lam hl ↦ ?_
      obtain ⟨hddl, hdh⟩ := hdiff lam
        (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1
      rw [coordDeriv_congr_nhds lam (hUpper1_diag_ev d β hd lam mu nu), coordDeriv_apply,
        show (fun s ↦ (d t (Function.update x lam s) lam)⁻¹ *
            hForm β t (Function.update x lam s) lam mu nu) =
          (fun s ↦ (d t (Function.update x lam s) lam)⁻¹) *
            fun s ↦ hForm β t (Function.update x lam s) lam mu nu from rfl,
        ((coordDeriv_inv_diag (d t) lam (hdx lam) hddl).mul hdh.hasDerivAt).deriv]
      simp only [Function.update_eq_self, coordDeriv_apply, diagLogHalf]
      field_simp [hdx lam]; ring
    have hS2 : (∑ lam, ∑ rho, christoffel G t x lam lam rho * hUpper1 G β t x rho mu nu) =
        ∑ lam ∈ (Finset.univ.erase mu).erase nu,
          (∑ rho, diagLogHalf (d t) lam rho x) * (d t x lam)⁻¹ * hForm β t x lam mu nu := by
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ mu),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hmn, Finset.mem_univ nu⟩),
        Finset.sum_eq_zero fun _ _ ↦ by rw [hh1, hForm_self_12 hβ, mul_zero, mul_zero],
        Finset.sum_eq_zero fun _ _ ↦ by
          rw [hh1, hForm_cyclic, hForm_self_23 hβ, mul_zero, mul_zero], zero_add, zero_add]
      refine Finset.sum_congr rfl fun rho _ ↦ ?_; rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun lam _ ↦ by
        rw [christoffel_diag_trace d hdx lam rho, hh1]; ring
    have hS_lower : ∀ a b : Fin n, a ≠ b →
        (∑ lam, ∑ rho, christoffel G t x rho lam a * hUpper1 G β t x lam rho b) =
          2 * ∑ lam ∈ (Finset.univ.erase a).erase b,
            diagLogHalf (d t) lam a x * (d t x lam)⁻¹ * hForm β t x lam a b := fun a b hab ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have ha_part : (∑ rho, christoffel G t x rho a a * hUpper1 G β t x a rho b) =
          ∑ lam ∈ (Finset.univ.erase a).erase b,
            diagLogHalf (d t) lam a x * (d t x lam)⁻¹ * hForm β t x lam a b := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          show christoffel G t x a a a * hUpper1 G β t x a a b = 0 by
            rw [hh1, hForm_self_12 hβ, mul_zero, mul_zero],
          show christoffel G t x b a a * hUpper1 G β t x a b b = 0 by
            rw [hh1, hForm_self_23 hβ, mul_zero, mul_zero], zero_add, zero_add]
        refine Finset.sum_congr rfl fun rho hr ↦ ?_
        rw [christoffel_diagonal_pair d hdx (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
          hh1, hForm_skew_12 hβ x a rho b]; simp only [diagLogHalf]; field_simp [hdx a, hdx rho]
      have hb_part : (∑ rho, christoffel G t x rho b a * hUpper1 G β t x b rho b) = 0 :=
        Finset.sum_eq_zero fun rho _ ↦ by
          rw [hh1, hForm_cyclic, hForm_self_23 hβ, mul_zero, mul_zero]
      have hrest : (∑ lam ∈ (Finset.univ.erase a).erase b,
            ∑ rho, christoffel G t x rho lam a * hUpper1 G β t x lam rho b) =
          ∑ lam ∈ (Finset.univ.erase a).erase b,
            diagLogHalf (d t) lam a x * (d t x lam)⁻¹ * hForm β t x lam a b := by
        refine Finset.sum_congr rfl fun lam hl ↦ ?_
        have hla := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hla, Finset.mem_univ lam⟩),
          show christoffel G t x lam lam a * hUpper1 G β t x lam lam b = 0 by
            rw [hh1, hForm_self_12 hβ, mul_zero, mul_zero],
          Finset.sum_eq_zero fun rho hr ↦ by
            rw [christoffel_diagonal_of_ne d hdx (Finset.mem_erase.mp hr).1
              (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 hla, zero_mul],
          add_zero, add_zero, christoffel_diagonal_snd d hdx hla, hh1]
        simp only [diagLogHalf]; ring
      rw [ha_part, hb_part, zero_add, hrest]; ring
    have hS4 : (∑ lam, ∑ rho, christoffel G t x rho lam nu * hUpper1 G β t x lam mu rho) =
        2 * ∑ lam ∈ (Finset.univ.erase mu).erase nu,
          diagLogHalf (d t) lam nu x * (d t x lam)⁻¹ * hForm β t x lam mu nu := by
      rw [show (∑ lam, ∑ rho, christoffel G t x rho lam nu * hUpper1 G β t x lam mu rho) =
          -(∑ lam, ∑ rho, christoffel G t x rho lam nu * hUpper1 G β t x lam rho mu) by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun rho _ ↦ ?_
        rw [hh1, hh1, hForm_cyclic β t x lam mu rho, hForm_skew_12 hβ x mu rho lam,
          ← hForm_cyclic β t x lam rho mu]; ring,
        hS_lower nu mu (Ne.symm hmn), Finset.erase_right_comm, Finset.mul_sum,
        ← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [hForm_cyclic β t x lam nu mu, hForm_skew_12 hβ x nu mu lam,
        ← hForm_cyclic β t x lam mu nu]; ring
    rw [hS1, hS2, hS_lower mu nu hmn, hS4, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Reduction of `SolvesGeneralizedRicciFlowAt` for a real diagonal metric and purely imaginary
Kalb-Ramond 2-form and gauge 1-form to real coordinate equations. -/
theorem solvesGeneralizedRicciFlowAt_of_real_diag_imag_B {n : ℕ}
    (d : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (β : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (v w : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) {t : ℝ} {x : Fin n → ℝ}
    (hd : ∀ᶠ y in 𝓝 x, ∀ i, d t y i ≠ 0)
    (hG_eq : ∀ mu nu, -(if mu = nu then deriv (fun s ↦ d s x mu) t else 0) =
      ricciTensorCoord (fun s y ↦ Matrix.diagonal (d s y)) t x mu nu +
        (1 / 4 : ℝ) * hSquared (fun s y ↦ Matrix.diagonal (d s y)) β t x mu nu +
        covDerivCovector (fun s y ↦ Matrix.diagonal (d s y)) v t x mu nu +
        covDerivCovector (fun s y ↦ Matrix.diagonal (d s y)) v t x nu mu)
    (hB_eq : ∀ mu nu, -deriv (fun s ↦ β s x mu nu) t =
      (∑ lam, (d t x lam)⁻¹ * v t x lam * hForm β t x lam mu nu) -
        (1 / 2 : ℝ) * divH (fun s y ↦ Matrix.diagonal (d s y)) β t x mu nu +
        coordDeriv mu (fun y ↦ w t y nu) x - coordDeriv nu (fun y ↦ w t y mu) x) :
    SolvesGeneralizedRicciFlowAt (fun s y ↦ Matrix.diagonal (fun i ↦ (d s y i : ℂ)))
      (fun s y i j ↦ Complex.I * (β s y i j : ℂ))
      (fun s y i ↦ (v s y i : ℂ)) (fun s y i ↦ Complex.I * (w s y i : ℂ)) t x := by
  set G_R := fun s y ↦ Matrix.diagonal (d s y)
  set G_C : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
    fun s y ↦ Matrix.diagonal (fun i ↦ (d s y i : ℂ))
  set B_C : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ := fun s y i j ↦ Complex.I * (β s y i j : ℂ)
  set V_C : ℝ → (Fin n → ℝ) → Fin n → ℂ := fun s y i ↦ (v s y i : ℂ)
  set W_C : ℝ → (Fin n → ℝ) → Fin n → ℂ := fun s y i ↦ Complex.I * (w s y i : ℂ)
  have hdx := hd.self_of_nhds
  have hdC : ∀ᶠ y in 𝓝 x, ∀ i, (d t y i : ℂ) ≠ 0 :=
    hd.mono fun y hy i ↦ Complex.ofReal_ne_zero.mpr (hy i)
  have hdxC := hdC.self_of_nhds
  have hchr_ev : ∀ lam mu nu, (fun y ↦ christoffel G_C t y lam mu nu) =ᶠ[𝓝 x]
      fun y ↦ Complex.ofReal (christoffel G_R t y lam mu nu) := fun lam mu nu ↦ by
    filter_upwards [hd, hdC] with y hy hyC
    rw [christoffel_diagonal (fun s z i ↦ (d s z i : ℂ)) hyC, christoffel_diagonal d hy]
    have hif : ∀ (P : Prop) [Decidable P] (a : Fin n) (f : (Fin n → ℝ) → ℝ),
        (if P then coordDeriv a (fun z ↦ (f z : ℂ)) y else 0) =
          Complex.ofReal (if P then coordDeriv a f y else 0) := fun P _ a f ↦ by
      split_ifs <;> [exact coordDeriv_ofReal_eq _ _ _; simp]
    rw [hif (lam = nu) mu (fun z ↦ d t z lam), hif (lam = mu) nu (fun z ↦ d t z lam),
      hif (mu = nu) lam (fun z ↦ d t z mu)]; push_cast; rfl
  have hchr : ∀ lam mu nu,
      christoffel G_C t x lam mu nu = Complex.ofReal (christoffel G_R t x lam mu nu) :=
    fun lam mu nu ↦ (hchr_ev lam mu nu).self_of_nhds
  have hric : ∀ mu nu,
      ricciTensorCoord G_C t x mu nu = Complex.ofReal (ricciTensorCoord G_R t x mu nu) := by
    intro mu nu; rw [ricciTensorCoord_apply, ricciTensorCoord_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun rho _ ↦ ?_
    rw [riemannTensor_apply, riemannTensor_apply, coordDeriv_congr_nhds rho (hchr_ev rho nu mu),
      coordDeriv_congr_nhds nu (hchr_ev rho rho mu), coordDeriv_ofReal_eq, coordDeriv_ofReal_eq]
    simp only [hchr, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add]
  have hcovV : ∀ mu nu, covDerivCovector G_C V_C t x mu nu =
      Complex.ofReal (covDerivCovector G_R v t x mu nu) := fun mu nu ↦ by
    rw [covDerivCovector_apply, covDerivCovector_apply, coordDeriv_ofReal_eq]
    simp only [V_C, hchr, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]
  have hhForm : ∀ y a b c,
      hForm B_C t y a b c = Complex.I * Complex.ofReal (hForm β t y a b c) := fun y a b c ↦ by
    rw [hForm_apply, hForm_apply]; dsimp only [B_C]
    simp only [coordDeriv_const_mul, coordDeriv_ofReal_eq]; push_cast; ring
  have hhsq : ∀ mu nu,
      hSquared G_C B_C t x mu nu = -Complex.ofReal (hSquared G_R β t x mu nu) := fun mu nu ↦ by
    rw [hSquared_apply, hSquared_apply, inv_diagonal_of_ne_zero hdxC, inv_diagonal_of_ne_zero hdx,
      Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k1 _ ↦ ?_
    rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k2 _ ↦ ?_
    rw [Finset.sum_eq_single k1 _ (fun hm ↦ False.elim (hm (Finset.mem_univ k1))),
      Finset.sum_eq_single k2 _ (fun hm ↦ False.elim (hm (Finset.mem_univ k2))),
      Finset.sum_eq_single k1 _ (fun hm ↦ False.elim (hm (Finset.mem_univ k1))),
      Finset.sum_eq_single k2 _ (fun hm ↦ False.elim (hm (Finset.mem_univ k2)))]
    · simp only [Matrix.diagonal_apply_eq, hhForm, Complex.ofReal_mul, Complex.ofReal_inv]
      linear_combination ((d t x k1 : ℂ)⁻¹ * (d t x k2 : ℂ)⁻¹ *
        Complex.ofReal (hForm β t x mu k1 k2) *
        Complex.ofReal (hForm β t x nu k1 k2)) * Complex.I_sq
    all_goals (intro r _ hr; simp [Matrix.diagonal_apply_ne _ hr.symm])
  have hh1_ev : ∀ a b c, (fun y ↦ hUpper1 G_C B_C t y a b c) =ᶠ[𝓝 x]
      fun y ↦ Complex.I * Complex.ofReal (hUpper1 G_R β t y a b c) := fun a b c ↦ by
    filter_upwards [hd, hdC] with y hy hyC
    rw [hUpper1_apply, hUpper1_apply, inv_diagonal_of_ne_zero hyC, inv_diagonal_of_ne_zero hy,
      Finset.sum_eq_single a _ (fun hm ↦ False.elim (hm (Finset.mem_univ a))),
      Finset.sum_eq_single a _ (fun hm ↦ False.elim (hm (Finset.mem_univ a)))]
    · simp only [Matrix.diagonal_apply_eq, hhForm, Complex.ofReal_mul, Complex.ofReal_inv]; ring
    all_goals (intro r _ hr; simp [Matrix.diagonal_apply_ne _ hr.symm])
  have hh1 : ∀ a b c,
      hUpper1 G_C B_C t x a b c = Complex.I * Complex.ofReal (hUpper1 G_R β t x a b c) :=
    fun a b c ↦ (hh1_ev a b c).self_of_nhds
  have hdiv : ∀ mu nu, divH G_C B_C t x mu nu = Complex.I * Complex.ofReal (divH G_R β t x mu nu) :=
    fun mu nu ↦ by
      rw [divH_apply, divH_apply, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [coordDeriv_congr_nhds lam (hh1_ev lam mu nu), coordDeriv_const_mul, coordDeriv_ofReal_eq]
      simp only [hchr, hh1, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_sum,
        Complex.ofReal_mul, mul_add, mul_sub, Finset.mul_sum]
      simp_rw [show ∀ a b : ℂ, a * (Complex.I * b) = Complex.I * (a * b) from fun _ _ ↦ by ring]
  rw [solvesGeneralizedRicciFlowAt_iff]; refine ⟨fun mu nu ↦ ?_, fun mu nu ↦ ?_⟩
  · have hLHS : -deriv (fun s ↦ G_C s x mu nu) t =
        Complex.ofReal (-(if mu = nu then deriv (fun s ↦ d s x mu) t else 0)) := by
      by_cases hmn : mu = nu <;> [ (subst hmn; simp [G_C, deriv_ofReal_eq]); simp [G_C, hmn] ]
    rw [hLHS, hG_eq mu nu, hric, hhsq, hcovV, hcovV]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_one]; ring
  · have hLHS : -deriv (fun s ↦ B_C s x mu nu) t =
        Complex.I * Complex.ofReal (-deriv (fun s ↦ β s x mu nu) t) := by
      simp only [B_C, deriv_const_mul_field, deriv_ofReal_eq]; push_cast; ring
    have hVH : (∑ lam, ∑ rho, (G_C t x)⁻¹ lam rho * V_C t x rho * hForm B_C t x lam mu nu) =
        Complex.I * Complex.ofReal (∑ lam, (d t x lam)⁻¹ * v t x lam * hForm β t x lam mu nu) := by
      rw [inv_diagonal_of_ne_zero hdxC, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [Finset.sum_eq_single lam]
      · simp only [Matrix.diagonal_apply_eq, hhForm, V_C, Complex.ofReal_mul, Complex.ofReal_inv]
        ring
      · intro rho _ hrl; simp [Matrix.diagonal_apply_ne _ hrl.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ lam))
    have hW := covDerivCovector_sub_symm (G := G_C) W_C (x := x)
      (Filter.Eventually.of_forall fun y ↦ Matrix.isSymm_diagonal (fun i ↦ (d t y i : ℂ))) mu nu
    simp only [W_C, coordDeriv_const_mul, coordDeriv_ofReal_eq] at hW
    rw [hLHS, hB_eq mu nu, hVH, hdiv]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    linear_combination -hW

/-! ### 3. Unified Warped-Sphere Derivative Table and Telescoping Curvature Proof -/

/-- Real imaginary part of the sphere Kalb-Ramond coefficient:
`sphereBIm N κ θ k = -(κ ^ 2 / 2) * (P_k^2 sin(2θ_k) F_k)`. -/
def sphereBIm (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) : ℝ :=
  -(κ ^ 2 / 2) * (sinProdSq N θ k ^ 2 * Real.sin (2 * θ k) * sphereF N κ θ k)

theorem sphereBIm_def (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) :
    sphereBIm N κ θ k =
      -(κ ^ 2 / 2) * (sinProdSq N θ k ^ 2 * Real.sin (2 * θ k) * sphereF N κ θ k) := by rfl

@[simp] theorem sphereBIm_apply (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) :
    sphereBIm N κ θ k =
      -(κ ^ 2 / 2) * (sinProdSq N θ k ^ 2 * Real.sin (2 * θ k) * sphereF N κ θ k) := by rfl

/-- Imaginary factoring `sphereB N κ θ k = I * sphereBIm N κ θ k`. -/
theorem sphereB_eq_I_mul_sphereBIm (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (k : Fin N) :
    sphereB N κ θ k = Complex.I * Complex.ofReal (sphereBIm N κ θ k) := by
  simp only [sphereB_apply, sphereBIm_apply]; push_cast; ring

/-- Cotangent quotient identity `cot s = cos s / sin s`. -/
theorem cot_eq_cos_div_sin (s : ℝ) : Real.cot s = Real.cos s / Real.sin s := by
  have h2 := congr_arg Inv.inv (Real.cot_inv_eq_tan (x := s) |>.trans (Real.tan_eq_sin_div_cos s))
  rwa [inv_inv, inv_div] at h2

/-- Cotangent form `sphereBIm N κ θ k = -cot θ_k * (sphereF N κ θ k - 1)`. -/
theorem sphereBIm_eq_neg_cot_mul_sub_one {N : ℕ} (κ : ℝ) {θ : Fin N → ℝ} {k : Fin N}
    (hκ : |κ| < 1) (hsin : Real.sin (θ k) ≠ 0) :
    sphereBIm N κ θ k = -Real.cot (θ k) * (sphereF N κ θ k - 1) := by
  have hden := (one_sub_sphereDenom_pos hκ θ k).ne'
  rw [sphereBIm_apply, Real.sin_two_mul, cot_eq_cos_div_sin, sphereF_apply]
  field_simp [hsin, hden]; ring

/-- Derivative of `fun s ↦ Real.sin s ^ 2`. -/
theorem hasDerivAt_sin_sq (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin s ^ 2) (2 * Real.sin s₀ * Real.cos s₀) s₀ := by
  convert (Real.hasDerivAt_sin s₀).mul (Real.hasDerivAt_sin s₀) using 1
  · ext s; simp [sq]
  · ring

/-- Derivative of `fun s ↦ Real.cos s ^ 2`. -/
theorem hasDerivAt_cos_sq (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos s ^ 2) (-2 * Real.sin s₀ * Real.cos s₀) s₀ := by
  convert (Real.hasDerivAt_cos s₀).mul (Real.hasDerivAt_cos s₀) using 1
  · ext s; simp [sq]
  · ring

/-- Derivative of `Real.cot` away from zeroes of `Real.sin`. -/
theorem hasDerivAt_cot_of_ne {s₀ : ℝ} (hsin : Real.sin s₀ ≠ 0) :
    HasDerivAt Real.cot (-(1 + Real.cot s₀ ^ 2)) s₀ := by
  rw [show Real.cot = fun s : ℝ ↦ Real.cos s / Real.sin s from funext cot_eq_cos_div_sin]
  have hq := (Real.hasDerivAt_cos s₀).div (Real.hasDerivAt_sin s₀) hsin
  rwa [show (-Real.sin s₀ * Real.sin s₀ - Real.cos s₀ * Real.cos s₀) / Real.sin s₀ ^ 2 =
    -(1 + (Real.cos s₀ / Real.sin s₀) ^ 2) by field_simp [hsin]; ring] at hq

/-- Derivative of `(Real.cot ·)⁻¹` away from zeroes of `Real.cos`. -/
theorem hasDerivAt_inv_cot_of_ne {s₀ : ℝ} (hcos : Real.cos s₀ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (Real.cot s)⁻¹) (1 + (Real.cot s₀)⁻¹ ^ 2) s₀ := by
  rw [show (fun s : ℝ ↦ (Real.cot s)⁻¹) = fun s : ℝ ↦ Real.sin s / Real.cos s by
    ext s; rw [Real.cot_inv_eq_tan, Real.tan_eq_sin_div_cos]]
  have hq := (Real.hasDerivAt_sin s₀).div (Real.hasDerivAt_cos s₀) hcos
  rwa [show (Real.cos s₀ * Real.cos s₀ - Real.sin s₀ * -Real.sin s₀) / Real.cos s₀ ^ 2 =
    1 + (Real.cot s₀)⁻¹ ^ 2 by
      rw [Real.cot_inv_eq_tan, Real.tan_eq_sin_div_cos]; field_simp [hcos]; ring] at hq

private theorem hasDerivAt_sinProdSq_lt {N : ℕ} {θ : Fin N → ℝ} {a k : Fin N} (hak : a < k)
    (hsin : Real.sin (θ a) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ sinProdSq N (Function.update θ a s) k)
      (2 * Real.cot (θ a) * sinProdSq N θ k) (θ a) := by
  have ha_mem : a ∈ Finset.univ.filter (· < k) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hak⟩
  set Q := ∏ j ∈ (Finset.univ.filter (· < k)).erase a, Real.sin (θ j) ^ 2
  have hfun : (fun s : ℝ ↦ sinProdSq N (Function.update θ a s) k) =
      fun s : ℝ ↦ Real.sin s ^ 2 * Q := by
    ext s; rw [sinProdSq_apply, ← Finset.mul_prod_erase _ _ ha_mem, Function.update_self]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hP : sinProdSq N θ k = Real.sin (θ a) ^ 2 * Q := by
    simpa [Function.update_eq_self] using congr_fun hfun (θ a)
  rw [hfun]; have hd := (hasDerivAt_sin_sq (θ a)).mul_const Q
  rwa [show 2 * Real.sin (θ a) * Real.cos (θ a) * Q = 2 * Real.cot (θ a) * sinProdSq N θ k by
    rw [hP, cot_eq_cos_div_sin]; field_simp [hsin]] at hd

/-- Derivative of `sphereF` with respect to $\theta_a$ when $k < a$. -/
theorem hasDerivAt_sphereF_of_gt {N : ℕ} (κ : ℝ) (θ : Fin N → ℝ) {a k : Fin N}
    (hka : k < a) : HasDerivAt (fun s : ℝ ↦ sphereF N κ (Function.update θ a s) k) 0 (θ a) := by
  rw [show (fun s : ℝ ↦ sphereF N κ (Function.update θ a s) k) = fun _ ↦ sphereF N κ θ k by
    ext s; simp only [sphereF_apply, sinProdSq_update_of_ge θ hka.le s,
      Function.update_of_ne hka.ne]]
  exact hasDerivAt_const (θ a) _

/-- Derivative of `sphereF` with respect to its own angle $\theta_k$. -/
theorem hasDerivAt_sphereF_self {N : ℕ} {κ : ℝ} (hκ : |κ| < 1) {θ : Fin N → ℝ} (k : Fin N)
    (hsin : Real.sin (θ k) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ sphereF N κ (Function.update θ k s) k)
      (2 * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1)) (θ k) := by
  have hden := (one_sub_sphereDenom_pos hκ θ k).ne'
  rw [show (fun s : ℝ ↦ sphereF N κ (Function.update θ k s) k) =
      fun s : ℝ ↦ (1 - κ ^ 2 * sinProdSq N θ k ^ 2 * Real.sin s ^ 2)⁻¹ by
    ext s; simp only [sphereF_apply, sinProdSq_update_of_ge θ le_rfl s, Function.update_self]]
  have hd := (((hasDerivAt_sin_sq (θ k)).const_mul
    (κ ^ 2 * sinProdSq N θ k ^ 2)).const_sub 1).fun_inv hden
  rwa [show -(-(κ ^ 2 * sinProdSq N θ k ^ 2 * (2 * Real.sin (θ k) * Real.cos (θ k)))) /
        (1 - κ ^ 2 * sinProdSq N θ k ^ 2 * Real.sin (θ k) ^ 2) ^ 2 =
      2 * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1) by
    rw [cot_eq_cos_div_sin, sphereF_apply]; field_simp [hsin, hden]; ring] at hd

/-- Derivative of `sphereF` with respect to an earlier angle $\theta_a$ ($a < k$). -/
theorem hasDerivAt_sphereF_of_lt {N : ℕ} {κ : ℝ} (hκ : |κ| < 1) {θ : Fin N → ℝ}
    {a k : Fin N} (hak : a < k) (hsin : Real.sin (θ a) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ sphereF N κ (Function.update θ a s) k)
      (4 * Real.cot (θ a) * sphereF N κ θ k * (sphereF N κ θ k - 1)) (θ a) := by
  have hden := (one_sub_sphereDenom_pos hκ θ k).ne'
  have hdP := hasDerivAt_sinProdSq_lt hak hsin
  have hdP2 : HasDerivAt (fun s : ℝ ↦ sinProdSq N (Function.update θ a s) k ^ 2)
      (4 * Real.cot (θ a) * sinProdSq N θ k ^ 2) (θ a) := by
    convert hdP.mul hdP using 1
    · ext s; simp [sq]
    · simp only [Function.update_eq_self]; ring
  rw [show (fun s : ℝ ↦ sphereF N κ (Function.update θ a s) k) =
      fun s : ℝ ↦ (1 - κ ^ 2 * sinProdSq N (Function.update θ a s) k ^ 2 * Real.sin (θ k) ^ 2)⁻¹ by
    ext s; simp only [sphereF_apply, Function.update_of_ne hak.ne']]
  have hd := (((hdP2.const_mul (κ ^ 2)).mul_const (Real.sin (θ k) ^ 2)).const_sub 1).fun_inv
    (by simpa [Function.update_eq_self] using hden)
  rwa [show -(-(κ ^ 2 * (4 * Real.cot (θ a) * sinProdSq N θ k ^ 2) * Real.sin (θ k) ^ 2)) /
        (1 - κ ^ 2 * sinProdSq N (Function.update θ a (θ a)) k ^ 2 * Real.sin (θ k) ^ 2) ^ 2 =
      4 * Real.cot (θ a) * sphereF N κ θ k * (sphereF N κ θ k - 1) by
    rw [Function.update_eq_self, sphereF_apply]; field_simp [hden]; ring] at hd

/-- Natural-indexed partial sine-squared product $\prod_{j < a} \sin^2 \theta_j$. -/
def pExt (N : ℕ) (θ : Fin N → ℝ) (a : ℕ) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < a), Real.sin (θ j) ^ 2

theorem pExt_def (N : ℕ) (θ : Fin N → ℝ) (a : ℕ) :
    pExt N θ a = ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < a), Real.sin (θ j) ^ 2 := by rfl

@[simp] theorem pExt_apply (N : ℕ) (θ : Fin N → ℝ) (a : ℕ) :
    pExt N θ a = ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < a), Real.sin (θ j) ^ 2 := by rfl

/-- Boundary value `pExt N θ 0 = 1`. -/
theorem pExt_zero (N : ℕ) (θ : Fin N → ℝ) : pExt N θ 0 = 1 := by simp [pExt_apply]

/-- Identification `pExt N θ k.1 = sinProdSq N θ k`. -/
theorem pExt_fin {N : ℕ} (θ : Fin N → ℝ) (k : Fin N) :
    pExt N θ k.1 = sinProdSq N θ k := by simp only [pExt_apply, sinProdSq_apply]; rfl

private theorem pExt_succ {N : ℕ} (θ : Fin N → ℝ) (a : Fin N) :
    pExt N θ (a.1 + 1) = pExt N θ a.1 * Real.sin (θ a) ^ 2 := by
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.1 < a.1 + 1) =
      insert a (Finset.univ.filter (fun j : Fin N ↦ j.1 < a.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [pExt_apply, hfilt, Finset.prod_insert (by simp), ← pExt_apply, mul_comm]

/-- Effective azimuthal multiplicity at index `a` (`m0` at `a = 0`, `1` for `a > 0`). -/
def mNat (m0 : ℝ) (a : ℕ) : ℝ := if a = 0 then m0 else 1

theorem mNat_def (m0 : ℝ) (a : ℕ) : mNat m0 a = if a = 0 then m0 else 1 := by rfl

@[simp] theorem mNat_apply (m0 : ℝ) (a : ℕ) : mNat m0 a = if a = 0 then m0 else 1 := by rfl

/-- Remaining sphere dimension weight `2 * (N - 1 - a) + mChi` below level `a`. -/
def dNat (N : ℕ) (mChi : ℝ) (a : ℕ) : ℝ := 2 * ((N : ℝ) - 1 - a) + mChi

theorem dNat_def (N : ℕ) (mChi : ℝ) (a : ℕ) :
    dNat N mChi a = 2 * ((N : ℝ) - 1 - a) + mChi := by rfl

@[simp] theorem dNat_apply (N : ℕ) (mChi : ℝ) (a : ℕ) :
    dNat N mChi a = 2 * ((N : ℝ) - 1 - a) + mChi := by rfl

/-- Total sphere dimension weight `dNat N mChi a + mNat m0 a` at level `a`. -/
def kNat (N : ℕ) (m0 mChi : ℝ) (a : ℕ) : ℝ := dNat N mChi a + mNat m0 a

theorem kNat_def (N : ℕ) (m0 mChi : ℝ) (a : ℕ) :
    kNat N m0 mChi a = dNat N mChi a + mNat m0 a := by rfl

@[simp] theorem kNat_apply (N : ℕ) (m0 mChi : ℝ) (a : ℕ) :
    kNat N m0 mChi a = dNat N mChi a + mNat m0 a := by rfl

/-- Telescoping potential `psiNat` along the warped-sphere hierarchy. -/
def psiNat (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (m0 mChi : ℝ) (a : ℕ) : ℝ :=
  kNat N m0 mChi a * ((κ * pExt N θ a)⁻¹ - κ * pExt N θ a)

theorem psiNat_def (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (m0 mChi : ℝ) (a : ℕ) :
    psiNat N κ θ m0 mChi a = kNat N m0 mChi a * ((κ * pExt N θ a)⁻¹ - κ * pExt N θ a) := by rfl

@[simp] theorem psiNat_apply (N : ℕ) (κ : ℝ) (θ : Fin N → ℝ) (m0 mChi : ℝ) (a : ℕ) :
    psiNat N κ θ m0 mChi a = kNat N m0 mChi a * ((κ * pExt N θ a)⁻¹ - κ * pExt N θ a) := by rfl

private theorem sphereF_sub_one {N : ℕ} {κ : ℝ} (hκ1 : |κ| < 1) (θ : Fin N → ℝ) (k : Fin N) :
    sphereF N κ θ k - 1 = κ ^ 2 * sinProdSq N θ k ^ 2 * Real.sin (θ k) ^ 2 * sphereF N κ θ k := by
  have hF : sphereF N κ θ k * (1 - κ ^ 2 * sinProdSq N θ k ^ 2 * Real.sin (θ k) ^ 2) = 1 :=
    inv_mul_cancel₀ (one_sub_sphereDenom_pos hκ1 θ k).ne'
  linear_combination hF

/-- Fundamental telescoping step relating inverse metric weights to differences of `psiNat`. -/
theorem sphere_telescope_step {N : ℕ} {κ : ℝ} (hκ0 : κ ≠ 0) (hκ1 : |κ| < 1)
    {θ : Fin N → ℝ} (hsin : ∀ j, Real.sin (θ j) ≠ 0) (m0 mChi : ℝ) (a : Fin N) :
    (sphereS N κ θ a)⁻¹ *
        ((1 + mNat m0 a.1) + Real.cot (θ a) ^ 2 * kNat N m0 mChi a.1 -
          Real.cot (θ a) ^ 2 * (2 * dNat N mChi a.1 + mNat m0 a.1 - 1) * sphereF N κ θ a) =
      psiNat N κ θ m0 mChi a.1 - psiNat N κ θ m0 mChi (a.1 + 1) := by
  have hP0 : sinProdSq N θ a ≠ 0 := (sinProdSq_pos a fun j _ ↦ hsin j).ne'
  have hsa := hsin a; have hden := (one_sub_sphereDenom_pos hκ1 θ a).ne'
  have hm_succ : mNat m0 (a.1 + 1) = 1 := by simp [mNat_apply]
  have hd_succ : dNat N mChi (a.1 + 1) = dNat N mChi a.1 - 2 := by
    simp only [dNat_apply, Nat.cast_add, Nat.cast_one]; ring
  rw [psiNat_apply, psiNat_apply, pExt_succ θ a, pExt_fin θ a, kNat_apply, kNat_apply, hm_succ,
    hd_succ, cot_eq_cos_div_sin, sphereS_apply, sphereF_apply]; field_simp [hκ0, hP0, hsa, hden]
  rw [show Real.cos (θ a) ^ 2 = 1 - Real.sin (θ a) ^ 2 by linarith [Real.sin_sq_add_cos_sq (θ a)]]
  ring

/-- Identity `1 - cot^2 θ_k (F_k - 1) = F_k (1 - κ^2 P_k^2)`. -/
theorem one_sub_cot_sq_mul_sphereF_sub_one {N : ℕ} {κ : ℝ} (hκ1 : |κ| < 1)
    {θ : Fin N → ℝ} {k : Fin N} (hsin : Real.sin (θ k) ≠ 0) :
    1 - Real.cot (θ k) ^ 2 * (sphereF N κ θ k - 1) =
      sphereF N κ θ k * (1 - κ ^ 2 * sinProdSq N θ k ^ 2) := by
  have hF : sphereF N κ θ k * (1 - κ ^ 2 * sinProdSq N θ k ^ 2 * Real.sin (θ k) ^ 2) = 1 :=
    inv_mul_cancel₀ (one_sub_sphereDenom_pos hκ1 θ k).ne'
  rw [sphereF_sub_one hκ1, cot_eq_cos_div_sin]; field_simp [hsin]
  rw [show Real.cos (θ k) ^ 2 = 1 - Real.sin (θ k) ^ 2 by linarith [Real.sin_sq_add_cos_sq (θ k)]]
  linear_combination -hF

/-- Finite telescoping sum over `j < m`. -/
theorem sum_filter_lt_telescope {N : ℕ} (f : ℕ → ℝ) : ∀ m : ℕ, m ≤ N →
    (∑ a ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), (f a.1 - f (a.1 + 1))) = f 0 - f m
  | 0, _ => by simp
  | m + 1, hm => by
    let a₀ : Fin N := ⟨m, hm⟩
    have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.1 < m + 1) =
        insert a₀ (Finset.univ.filter (fun j : Fin N ↦ j.1 < m)) := by
      ext j; simp only [a₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp [a₀]),
      sum_filter_lt_telescope f m (Nat.le_of_succ_le hm)]; simp only [a₀]; ring

/-- Identity `cot^2 θ_k F_k (F_k - 1) = S_k^2 cos^2 θ_k`. -/
theorem cot_sq_mul_sphereF_sub_one {N : ℕ} {κ : ℝ} (hκ1 : |κ| < 1) {θ : Fin N → ℝ}
    {k : Fin N} (hsin : Real.sin (θ k) ≠ 0) :
    Real.cot (θ k) ^ 2 * sphereF N κ θ k * (sphereF N κ θ k - 1) =
      sphereS N κ θ k ^ 2 * Real.cos (θ k) ^ 2 := by
  rw [cot_eq_cos_div_sin, sphereF_sub_one hκ1, sphereS_apply]; field_simp [hsin]

/-- Diagonal-$\phi$ cancellation identity relating $S_k \cos^2 \theta_k$ to `psiNat`. -/
theorem cos_sq_mul_uPhi_self {N : ℕ} {κ : ℝ} (hκ0 : κ ≠ 0) (hκ1 : |κ| < 1)
    {θ : Fin N → ℝ} {k : Fin N} (hsin : ∀ j, Real.sin (θ j) ≠ 0) (hcos : Real.cos (θ k) ≠ 0)
    (m0 mChi : ℝ) (hm : mNat m0 k.1 = 1) :
    2 * (dNat N mChi k.1 + 1) * sphereS N κ θ k * Real.cos (θ k) ^ 2 *
        (Real.cot (θ k) * (sphereF N κ θ k - 1) - (Real.cot (θ k))⁻¹) =
      -2 * Real.cot (θ k) * sphereF N κ θ k * (sphereF N κ θ k - 1) *
        psiNat N κ θ m0 mChi k.1 := by
  have hP0 := (sinProdSq_pos k fun j _ ↦ hsin j).ne'; have hsk := hsin k
  have hF : sphereF N κ θ k * (1 - κ ^ 2 * sinProdSq N θ k ^ 2 * Real.sin (θ k) ^ 2) = 1 :=
    inv_mul_cancel₀ (one_sub_sphereDenom_pos hκ1 θ k).ne'
  have hcore : Real.cos (θ k) ^ 2 * (sphereF N κ θ k - 1) - Real.sin (θ k) ^ 2 =
      -Real.sin (θ k) ^ 2 * sphereF N κ θ k * (1 - κ ^ 2 * sinProdSq N θ k ^ 2) := by
    rw [sphereF_sub_one hκ1, show Real.cos (θ k) ^ 2 = 1 - Real.sin (θ k) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (θ k)]]; linear_combination Real.sin (θ k) ^ 2 * hF
  have hsub : Real.cos (θ k) ^ 2 *
        (Real.cot (θ k) * (sphereF N κ θ k - 1) - (Real.cot (θ k))⁻¹) =
      -Real.sin (θ k) * Real.cos (θ k) * sphereF N κ θ k * (1 - κ ^ 2 * sinProdSq N θ k ^ 2) := by
    rw [show Real.cos (θ k) ^ 2 * (Real.cot (θ k) * (sphereF N κ θ k - 1) - (Real.cot (θ k))⁻¹) =
        (Real.cos (θ k) / Real.sin (θ k)) *
          (Real.cos (θ k) ^ 2 * (sphereF N κ θ k - 1) - Real.sin (θ k) ^ 2) by
      rw [Real.cot_inv_eq_tan, Real.tan_eq_sin_div_cos, cot_eq_cos_div_sin]; field_simp [hsk, hcos],
      hcore]; field_simp [hsk]
  rw [mul_assoc (2 * (dNat N mChi k.1 + 1) * sphereS N κ θ k), hsub, psiNat_apply, kNat_apply, hm,
    pExt_fin, cot_eq_cos_div_sin, sphereF_sub_one hκ1, sphereS_apply]; field_simp [hκ0, hP0, hsk]

/-- `HasDerivAt` for finite sums. -/
theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ)
    (x₀ : ℝ) (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x₀) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x₀ (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Derivative of `sphereS` with respect to its own angle $\theta_k$. -/
theorem hasDerivAt_sphereS_self {N : ℕ} {κ : ℝ} (hκ : |κ| < 1) {θ : Fin N → ℝ}
    (k : Fin N) (hsin : Real.sin (θ k) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ sphereS N κ (Function.update θ k s) k)
      (2 * Real.cot (θ k) * sphereS N κ θ k * (sphereF N κ θ k - 1)) (θ k) := by
  rw [show (fun s : ℝ ↦ sphereS N κ (Function.update θ k s) k) =
      fun s : ℝ ↦ (κ * sinProdSq N θ k) * sphereF N κ (Function.update θ k s) k by
    ext s; simp only [sphereS_apply, sinProdSq_update_of_ge θ le_rfl s]]
  convert (hasDerivAt_sphereF_self hκ k hsin).const_mul (κ * sinProdSq N θ k) using 1
  rw [sphereS_apply]; ring

/-- Derivative of `sphereS` with respect to an earlier angle $\theta_a$ ($a < k$). -/
theorem hasDerivAt_sphereS_of_lt {N : ℕ} {κ : ℝ} (hκ : |κ| < 1) {θ : Fin N → ℝ}
    {a k : Fin N} (hak : a < k) (hsin : Real.sin (θ a) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ sphereS N κ (Function.update θ a s) k)
      (2 * Real.cot (θ a) * sphereS N κ θ k * (2 * sphereF N κ θ k - 1)) (θ a) := by
  convert (((hasDerivAt_sinProdSq_lt hak hsin).const_mul κ).mul
      (hasDerivAt_sphereF_of_lt hκ hak hsin)) using 1
  · ext s; simp [sphereS_apply, mul_assoc]
  · simp only [Function.update_eq_self, sphereS_apply]; ring

/-- Derivative of `sphereS` with respect to a later angle $\theta_a$ ($k < a$). -/
theorem hasDerivAt_sphereS_of_gt {N : ℕ} (κ : ℝ) (θ : Fin N → ℝ) {a k : Fin N}
    (hka : k < a) : HasDerivAt (fun s : ℝ ↦ sphereS N κ (Function.update θ a s) k) 0 (θ a) := by
  rw [show (fun s : ℝ ↦ sphereS N κ (Function.update θ a s) k) = fun _ ↦ sphereS N κ θ k by
    ext s; simp only [sphereS_apply, sinProdSq_update_of_ge θ hka.le s, sphereF_apply,
      Function.update_of_ne hka.ne]]
  exact hasDerivAt_const (θ a) _

/-- RG-time derivative of `sphereF` along `κ' = rate * (κ^2 - 1)`. -/
theorem hasDerivAt_sphereF_kappa {N : ℕ} {κ : ℝ → ℝ} {t rate : ℝ}
    (hdκ : HasDerivAt κ (rate * (κ t ^ 2 - 1)) t) (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1)
    (θ : Fin N → ℝ) (k : Fin N) :
    HasDerivAt (fun s : ℝ ↦ sphereF N (κ s) θ k)
      (-2 * rate * ((1 - κ t ^ 2) / κ t) * sphereF N (κ t) θ k *
        (sphereF N (κ t) θ k - 1)) t := by
  set c := sinProdSq N θ k ^ 2 * Real.sin (θ k) ^ 2
  have hden : 1 - κ t ^ 2 * c ≠ 0 := by
    simpa [c, mul_assoc] using (one_sub_sphereDenom_pos hκ1 θ k).ne'
  have hd2 : HasDerivAt (fun s : ℝ ↦ κ s ^ 2) (2 * κ t * (rate * (κ t ^ 2 - 1))) t := by
    convert hdκ.mul hdκ using 1
    · ext s; simp [sq]
    · ring
  rw [show (fun s : ℝ ↦ sphereF N (κ s) θ k) = fun s : ℝ ↦ (1 - κ s ^ 2 * c)⁻¹ by
    ext s; simp [sphereF_apply, c, mul_assoc]]
  convert (((hd2.mul_const c).const_sub 1).fun_inv hden) using 1
  have hFdef : (1 - κ t ^ 2 * c)⁻¹ = sphereF N (κ t) θ k := by simp [sphereF_apply, c, mul_assoc]
  have hc_eq : c * sphereF N (κ t) θ k = (sphereF N (κ t) θ k - 1) / κ t ^ 2 := by
    field_simp [hκ0]; dsimp only [c]; linear_combination -(sphereF_sub_one hκ1 θ k)
  rw [show -(-(2 * κ t * (rate * (κ t ^ 2 - 1)) * c)) / (1 - κ t ^ 2 * c) ^ 2 =
      2 * κ t * (rate * (κ t ^ 2 - 1)) * (c * sphereF N (κ t) θ k) * sphereF N (κ t) θ k by
    rw [← hFdef]; field_simp [hden], hc_eq]; field_simp [hκ0]; ring

/-- RG-time derivative of `sphereS` along `κ' = rate * (κ^2 - 1)`. -/
theorem hasDerivAt_sphereS_kappa {N : ℕ} {κ : ℝ → ℝ} {t rate : ℝ}
    (hdκ : HasDerivAt κ (rate * (κ t ^ 2 - 1)) t) (hκ0 : κ t ≠ 0) (hκ1 : |κ t| < 1)
    (θ : Fin N → ℝ) (k : Fin N) :
    HasDerivAt (fun s : ℝ ↦ sphereS N (κ s) θ k)
      (-rate * ((1 - κ t ^ 2) / κ t) * sphereS N (κ t) θ k * (2 * sphereF N (κ t) θ k - 1)) t := by
  convert ((hdκ.mul_const (sinProdSq N θ k)).mul (hasDerivAt_sphereF_kappa hdκ hκ0 hκ1 θ k)) using 1
  · ext s; simp [sphereS_apply]
  · simp only [sphereS_apply]; field_simp [hκ0]; ring

end Papers.arxiv_2505_22589
