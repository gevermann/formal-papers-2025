module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Setty, "A Quantum Linear Systems
   Pathway for Solving Differential Equations", arXiv:2510.06837,
   https://arxiv.org/abs/2510.06837, DOI: https://doi.org/10.1088/1751-8121/ae5cef. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Finite Difference Discretization of the 1D Heat Equation (`arXiv:2510.06837`, §4.2 & App. D)

This module formalizes Section 4.2 (`sec:heat_equation`) and Appendix D (`sec:FDE_heat`) of
Abhishek Setty, *A Quantum Linear Systems Pathway for Solving Differential Equations*
(`arXiv:2510.06837`), under standard Lean axioms:

- Explicit (`eq:heat_explicit`) and implicit (`eq:heat_implicit`) finite-difference recurrences for
  $\partial_t u = \nu \partial_{xx} u$ with CFL parameter $\lambda = \nu \Delta t / \Delta x^2$.
- Exact von Neumann Fourier amplification factors and stability characterizations
  (`eq:heat_von_Neumann`): the explicit scheme is stable iff $0 \le \lambda \le 1/2$
  ($\Delta t \le \Delta x^2 / (2\nu)$), whereas the implicit scheme is unconditionally stable for
  all $\lambda \ge 0$.
- The mixed left-Dirichlet / right-Neumann ghost-point linear system `heatMatrix m λ`
  (`eq:heat_A`, `eq:heat_LSE`), proved equivalent to `eq:heat_implicit` + boundary conditions,
  strictly diagonally dominant with margin $\ge 1$, $\ell^\infty$-contractive, and invertible for
  every $m \ge 1$ and $\lambda \ge 0$.
- The $8 \times 8$ benchmark instance (`eq:heat_A_numerical`: $\nu = 0.01, \Delta x = 0.125,
  \Delta t = 1, \lambda = 0.64$), confirming explicit instability ($\Delta t > 25/32$) and implicit
  invertibility.
-/

public section

namespace Papers.arxiv_2510_06837

open Matrix

/-! ### Explicit and Implicit Finite-Difference Schemes (`eq:heat_explicit`, `eq:heat_implicit`) -/

/-- Diffusion CFL parameter $\lambda = \nu \Delta t / \Delta x^2$ (`sec:FDE_heat`). -/
noncomputable def heatLambda (ν Δt Δx : ℝ) : ℝ :=
  ν * Δt / Δx ^ 2

/-- One explicit finite-difference step (`eq:heat_explicit`):
$u_i^{n+1} = \lambda u_{i+1}^n + (1 - 2\lambda) u_i^n + \lambda u_{i-1}^n$. -/
def heatExplicitStep (lam : ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  lam * u (i + 1) + (1 - 2 * lam) * u i + lam * u (i - 1)

/-- Rearrangement equivalence between the forward-time central-space difference equation and
`eq:heat_explicit`. -/
theorem heatExplicitStep_iff_ftcs {ν Δt Δx : ℝ} (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0)
    (uPrev uNext : ℤ → ℝ) (i : ℤ) :
    (uNext i - uPrev i) / Δt =
      ν * ((uPrev (i + 1) - 2 * uPrev i + uPrev (i - 1)) / Δx ^ 2) ↔
    uNext i = heatExplicitStep (heatLambda ν Δt Δx) uPrev i := by
  have hΔx2 : Δx ^ 2 ≠ 0 := pow_ne_zero 2 hΔx
  simp only [heatExplicitStep, heatLambda]
  constructor
  · intro h
    have h1 := congrArg (· * Δt) h
    field_simp [hΔt, hΔx2] at h1 ⊢
    linarith
  · intro h
    field_simp [hΔt, hΔx2] at h ⊢
    linarith

/-- Implicit finite-difference relation (`eq:heat_implicit`):
$-\lambda u_{i-1}^{n+1} + (1 + 2\lambda) u_i^{n+1} - \lambda u_{i+1}^{n+1} = u_i^n$. -/
def heatImplicitRel (lam : ℝ) (uPrev uNext : ℤ → ℝ) (i : ℤ) : Prop :=
  -lam * uNext (i - 1) + (1 + 2 * lam) * uNext i - lam * uNext (i + 1) = uPrev i

/-- Rearrangement equivalence between `eq:heat_implicit_discretize` and `eq:heat_implicit`. -/
theorem heatImplicitRel_iff_btcs {ν Δt Δx : ℝ} (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0)
    (uPrev uNext : ℤ → ℝ) (i : ℤ) :
    (uNext i - uPrev i) / Δt =
      ν * ((uNext (i + 1) - 2 * uNext i + uNext (i - 1)) / Δx ^ 2) ↔
    heatImplicitRel (heatLambda ν Δt Δx) uPrev uNext i := by
  have hΔx2 : Δx ^ 2 ≠ 0 := pow_ne_zero 2 hΔx
  simp only [heatImplicitRel, heatLambda]
  constructor
  · intro h
    field_simp [hΔt, hΔx2] at h ⊢
    linarith
  · intro h
    field_simp [hΔt, hΔx2] at h ⊢
    linarith

/-! ### Von Neumann Stability Analysis (`eq:heat_von_Neumann`) -/

/-- Von Neumann amplification factor for the explicit scheme on Fourier mode $e^{i j \theta}$:
$G_{\mathrm{exp}}(\lambda, \theta) = 1 - 4\lambda \sin^2(\theta/2)$. -/
noncomputable def explicitAmpFactor (lam θ : ℝ) : ℝ :=
  1 - 4 * lam * Real.sin (θ / 2) ^ 2

/-- Von Neumann amplification factor for the implicit scheme on Fourier mode $e^{i j \theta}$:
$G_{\mathrm{imp}}(\lambda, \theta) = (1 + 4\lambda \sin^2(\theta/2))^{-1}$. -/
noncomputable def implicitAmpFactor (lam θ : ℝ) : ℝ :=
  (1 + 4 * lam * Real.sin (θ / 2) ^ 2)⁻¹

/-- Complex Fourier mode identity for the explicit stencil:
$\lambda e^{i(j+1)\theta} + (1 - 2\lambda) e^{ij\theta} + \lambda e^{i(j-1)\theta} =
(1 - 4\lambda \sin^2(\theta/2)) e^{ij\theta}$. -/
theorem explicit_fourier_mode (lam θ : ℝ) (j : ℤ) :
    (lam : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℤ) : ℂ) * θ) +
      ((1 - 2 * lam : ℝ) : ℂ) * Complex.exp (Complex.I * (j : ℂ) * θ) +
      (lam : ℂ) * Complex.exp (Complex.I * ((j - 1 : ℤ) : ℂ) * θ) =
    (explicitAmpFactor lam θ : ℂ) * Complex.exp (Complex.I * (j : ℂ) * θ) := by
  have hplus : Complex.exp (Complex.I * ((j + 1 : ℤ) : ℂ) * θ) =
      Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * (j : ℂ) * θ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hminus : Complex.exp (Complex.I * ((j - 1 : ℤ) : ℂ) * θ) =
      Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * (j : ℂ) * θ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcos : Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) =
      2 * ((Real.cos θ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    ring_nf
  have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hplus, hminus]
  calc (lam : ℂ) * (Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * (j : ℂ) * θ)) +
        ((1 - 2 * lam : ℝ) : ℂ) * Complex.exp (Complex.I * (j : ℂ) * θ) +
        (lam : ℂ) * (Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * (j : ℂ) * θ))
      = ((lam : ℂ) * (Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ))) +
          ((1 - 2 * lam : ℝ) : ℂ)) * Complex.exp (Complex.I * (j : ℂ) * θ) := by ring
    _ = ((lam : ℂ) * (2 * ((Real.cos θ : ℝ) : ℂ)) + ((1 - 2 * lam : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (j : ℂ) * θ) := by rw [hcos]
    _ = (explicitAmpFactor lam θ : ℂ) * Complex.exp (Complex.I * (j : ℂ) * θ) := by
        simp only [explicitAmpFactor, hhalf]
        push_cast; ring

/-- Complex Fourier mode identity for the implicit stencil:
$-\lambda e^{i(j-1)\theta} + (1 + 2\lambda) e^{ij\theta} - \lambda e^{i(j+1)\theta} =
(1 + 4\lambda \sin^2(\theta/2)) e^{ij\theta}$. -/
theorem implicit_fourier_mode (lam θ : ℝ) (j : ℤ) :
    -(lam : ℂ) * Complex.exp (Complex.I * ((j - 1 : ℤ) : ℂ) * θ) +
      ((1 + 2 * lam : ℝ) : ℂ) * Complex.exp (Complex.I * (j : ℂ) * θ) -
      (lam : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℤ) : ℂ) * θ) =
    ((1 + 4 * lam * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (j : ℂ) * θ) := by
  have h := explicit_fourier_mode (-lam) θ j
  simp only [explicitAmpFactor, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat] at h ⊢
  linear_combination h

/-- **Von Neumann conditional stability of the explicit heat scheme (`eq:heat_von_Neumann`)**:
for $\lambda \ge 0$, $|G_{\mathrm{exp}}(\lambda, \theta)| \le 1$ holds for all wavenumbers
$\theta \in \mathbb{R}$ if and only if $\lambda \le 1/2$. -/
theorem heat_explicit_von_neumann_stability_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, |explicitAmpFactor lam θ| ≤ 1) ↔ lam ≤ 1 / 2 := by
  constructor
  · intro h
    have hpi := h Real.pi
    simp only [explicitAmpFactor, Real.sin_pi_div_two, one_pow, mul_one] at hpi
    rw [abs_le] at hpi
    linarith
  · intro hle θ
    simp only [explicitAmpFactor]
    have hsin0 : 0 ≤ Real.sin (θ / 2) ^ 2 := sq_nonneg _
    have hsin1 : Real.sin (θ / 2) ^ 2 ≤ 1 := by
      have := Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith [sq_nonneg (Real.cos (θ / 2))]
    rw [abs_le]
    constructor <;> nlinarith

/-- Time-step form of `eq:heat_von_Neumann`: for $\nu > 0$, $\Delta x > 0$, and $\Delta t \ge 0$,
the explicit scheme is von Neumann stable iff $\Delta t \le \Delta x^2 / (2\nu)$. -/
theorem heat_explicit_max_dt_iff {ν Δt Δx : ℝ} (hν : 0 < ν) (hΔt : 0 ≤ Δt) (hΔx : 0 < Δx) :
    (∀ θ : ℝ, |explicitAmpFactor (heatLambda ν Δt Δx) θ| ≤ 1) ↔
      Δt ≤ Δx ^ 2 / (2 * ν) := by
  have hlam : 0 ≤ heatLambda ν Δt Δx := by
    unfold heatLambda; positivity
  rw [heat_explicit_von_neumann_stability_iff hlam, heatLambda]
  have hΔx2 : 0 < Δx ^ 2 := sq_pos_of_pos hΔx
  rw [div_le_iff₀ hΔx2, le_div_iff₀ (by positivity : 0 < 2 * ν)]
  constructor <;> intro h <;> linarith

/-- Explicit checkerboard instability whenever $\lambda > 1/2$: at $\theta = \pi$,
$|G_{\mathrm{exp}}(\lambda, \pi)| = 4\lambda - 1 > 1$. -/
theorem heat_explicit_unstable_of_gt_half {lam : ℝ} (hlam : 1 / 2 < lam) :
    1 < |explicitAmpFactor lam Real.pi| := by
  simp only [explicitAmpFactor, Real.sin_pi_div_two, one_pow, mul_one]
  rw [abs_of_neg (by linarith)]
  linarith

/-- **Unconditional von Neumann stability of the implicit heat scheme (`sec:FDE_heat`)**:
for every $\lambda \ge 0$ and every wavenumber $\theta \in \mathbb{R}$,
$0 < G_{\mathrm{imp}}(\lambda, \theta) \le 1$. -/
theorem heat_implicit_unconditional_stability {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    0 < implicitAmpFactor lam θ ∧ implicitAmpFactor lam θ ≤ 1 := by
  unfold implicitAmpFactor
  have hden : 1 ≤ 1 + 4 * lam * Real.sin (θ / 2) ^ 2 := by
    have : 0 ≤ 4 * lam * Real.sin (θ / 2) ^ 2 := by positivity
    linarith
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ hden⟩

/-! ### Mixed Dirichlet–Neumann System Matrix (`eq:heat_A`, `eq:heat_LSE`) -/

/-- Coefficient matrix $A \in \mathbb{R}^{m \times m}$ (`eq:heat_A`) for the implicit 1D heat
equation with left Dirichlet and right Neumann ghost-point boundary conditions. -/
def heatMatrix (m : ℕ) (lam : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 + 2 * lam
    else if i.val + 1 = m ∧ j.val + 2 = m then -2 * lam
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -lam
    else 0

/-- Right-hand side vector $\vec{b}^n \in \mathbb{R}^m$ (`main.tex:583`) incorporating left
Dirichlet value $D_B^l$ and right Neumann flux $N_B^r$. -/
def heatRHS (m : ℕ) (lam : ℝ) (uPrev : ℕ → ℝ) (D_l N_r Δx : ℝ) : Fin m → ℝ :=
  fun k ↦
    uPrev (k.val + 1) +
      (if k.val = 0 then lam * D_l else 0) +
      (if k.val + 1 = m then 2 * lam * N_r * Δx else 0)

/-- Entrywise characterization of `heatMatrix m lam`. -/
theorem heatMatrix_apply (m : ℕ) (lam : ℝ) (i j : Fin m) :
    heatMatrix m lam i j =
      if i = j then 1 + 2 * lam
      else if i.val + 1 = m ∧ j.val + 2 = m then -2 * lam
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -lam
      else 0 := by
  simp [heatMatrix]

/-- Exact equivalence between the ghost-point implicit recurrence (`eq:heat_implicit` + boundary
conditions `main.tex:578`--`583`) and the matrix equation `eq:heat_LSE` (`A *ᵥ uNext = b`) for
every grid size $m \ge 2$. -/
theorem heatMatrix_mulVec_eq_heatRHS_iff {m : ℕ} (hm : 2 ≤ m) (lam D_l N_r Δx : ℝ)
    (uPrev uNext : ℕ → ℝ) (hleft : uNext 0 = D_l)
    (hright : uNext (m + 1) = uNext (m - 1) + 2 * N_r * Δx) :
    (∀ k : Fin m,
      -lam * uNext k.val + (1 + 2 * lam) * uNext (k.val + 1) - lam * uNext (k.val + 2) =
        uPrev (k.val + 1)) ↔
    heatMatrix m lam *ᵥ (fun k : Fin m ↦ uNext (k.val + 1)) =
      heatRHS m lam uPrev D_l N_r Δx := by
  have hrow : ∀ k : Fin m,
      (heatMatrix m lam *ᵥ (fun j : Fin m ↦ uNext (j.val + 1))) k =
        (if k.val = 0 then
            (1 + 2 * lam) * uNext 1 - lam * uNext 2
          else if k.val + 1 = m then
            -2 * lam * uNext (m - 1) + (1 + 2 * lam) * uNext m
          else
            -lam * uNext k.val + (1 + 2 * lam) * uNext (k.val + 1) - lam * uNext (k.val + 2)) := by
    intro k
    rw [Matrix.mulVec, dotProduct]
    by_cases hk0 : k.val = 0
    · let j1 : Fin m := ⟨1, by omega⟩
      have hk1 : j1 ≠ k := by intro h; have := congrArg Fin.val h; simp [j1] at this; omega
      have hsupp : ∀ j : Fin m, j ∉ ({k, j1} : Finset (Fin m)) →
          heatMatrix m lam k j * uNext (j.val + 1) = 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hkj : k ≠ j := Ne.symm hj.1
        have hj1 : j.val ≠ 1 := fun hv ↦ hj.2 (Fin.ext hv)
        have hnot1 : ¬ (k.val + 1 = m ∧ j.val + 2 = m) := by omega
        have hnot2 : ¬ (k.val + 1 = j.val ∨ j.val + 1 = k.val) := by omega
        simp [heatMatrix_apply, hkj, hnot1, hnot2]
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ hsupp j hj),
        Finset.sum_pair hk1.symm]
      have h1m : (1 : ℕ) ≠ m := by omega
      simp [hk0, heatMatrix_apply, hk1.symm, h1m, j1]
      ring
    · by_cases hkm : k.val + 1 = m
      · have hprev_lt : m - 2 < m := by omega
        let jprev : Fin m := ⟨m - 2, hprev_lt⟩
        have hjprev_ne : jprev ≠ k := by
          intro h; have := congrArg Fin.val h; simp [jprev] at this; omega
        have hsupp : ∀ j : Fin m, j ∉ ({k, jprev} : Finset (Fin m)) →
            heatMatrix m lam k j * uNext (j.val + 1) = 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hkj : k ≠ j := Ne.symm hj.1
          have hjp : j.val ≠ m - 2 := fun hv ↦ hj.2 (Fin.ext hv)
          have hnot1 : ¬ (k.val + 1 = m ∧ j.val + 2 = m) := by omega
          have hnot2 : ¬ (k.val + 1 = j.val ∨ j.val + 1 = k.val) := by omega
          simp [heatMatrix_apply, hkj, hnot1, hnot2]
        rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ hsupp j hj),
          Finset.sum_pair hjprev_ne.symm]
        have hcond : k.val + 1 = m ∧ jprev.val + 2 = m := by simp [jprev]; omega
        have hjv : jprev.val + 1 = m - 1 := by simp [jprev]; omega
        simp [hk0, hkm, heatMatrix_apply, hjprev_ne.symm, hcond, hjv]
        ring
      · have hlt1 : k.val - 1 < m := by omega
        have hlt2 : k.val + 1 < m := by omega
        let j1 : Fin m := ⟨k.val - 1, hlt1⟩
        let j2 : Fin m := ⟨k.val + 1, hlt2⟩
        have hk_ne_j1 : k ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j1] at this; omega
        have hk_ne_j2 : k ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j2] at this
        have hj1_ne_j2 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j1, j2] at this
        have hsupp : ∀ j : Fin m, j ∉ ({k, j1, j2} : Finset (Fin m)) →
            heatMatrix m lam k j * uNext (j.val + 1) = 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hkj : k ≠ j := Ne.symm hj.1
          have hj1 : j.val ≠ k.val - 1 := fun hv ↦ hj.2.1 (Fin.ext hv)
          have hj2 : j.val ≠ k.val + 1 := fun hv ↦ hj.2.2 (Fin.ext hv)
          have hnot1 : ¬ (k.val + 1 = m ∧ j.val + 2 = m) := by omega
          have hnot2 : ¬ (k.val + 1 = j.val ∨ j.val + 1 = k.val) := by omega
          simp [heatMatrix_apply, hkj, hnot1, hnot2]
        rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ hsupp j hj),
          Finset.sum_insert (by simp [hk_ne_j1, hk_ne_j2]), Finset.sum_pair hj1_ne_j2]
        have hj1v : j1.val + 1 = k.val := by simp [j1]; omega
        have hj2eq : j2.val = k.val + 1 := rfl
        simp [hk0, hkm, heatMatrix_apply, hk_ne_j1, hk_ne_j2, hj1v, hj2eq]
        ring
  constructor
  · intro h
    ext k
    rw [hrow k]
    have hk := h k
    by_cases hk0 : k.val = 0
    · have hnotm : 0 + 1 ≠ m := by omega
      simp only [heatRHS, hk0, hnotm, ↓reduceIte, add_zero]
      rw [hk0, hleft] at hk
      linarith
    · by_cases hkm : k.val + 1 = m
      · simp only [heatRHS, hk0, hkm, ↓reduceIte, add_zero]
        have hkval : k.val = m - 1 := by omega
        have hm1 : m - 1 + 1 = m := by omega
        have hm2 : m - 1 + 2 = m + 1 := by omega
        rw [hkval, hm1, hm2, hright] at hk
        linarith
      · simp only [heatRHS, hk0, hkm, ↓reduceIte, add_zero]
        exact hk
  · intro h k
    have hk := congrFun h k
    rw [hrow k] at hk
    by_cases hk0 : k.val = 0
    · have hnotm : 0 + 1 ≠ m := by omega
      simp only [heatRHS, hk0, hnotm, ↓reduceIte, add_zero] at hk
      rw [hk0, hleft]
      linarith
    · by_cases hkm : k.val + 1 = m
      · simp only [heatRHS, hk0, hkm, ↓reduceIte, add_zero] at hk
        have hkval : k.val = m - 1 := by omega
        have hm1 : m - 1 + 1 = m := by omega
        have hm2 : m - 1 + 2 = m + 1 := by omega
        rw [hkval, hm1, hm2, hright]
        linarith
      · simp only [heatRHS, hk0, hkm, ↓reduceIte, add_zero] at hk
        exact hk

/-- Strict diagonal dominance of `heatMatrix m lam` for every $m \in \mathbb{N}$ and
$\lambda \ge 0$: the sum of off-diagonal magnitudes in every row is at most $2\lambda$, strictly
less than the diagonal entry $1 + 2\lambda$ by margin at least $1$. -/
theorem heatMatrix_offDiag_sum_le {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin m) :
    ∑ j ∈ Finset.univ.erase i, |heatMatrix m lam i j| ≤ 2 * lam := by
  by_cases hm : m ≤ 1
  · have hcard : (Finset.univ.erase i).card = 0 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    linarith
  · push Not at hm
    by_cases hi0 : i.val = 0
    · have hlt : 1 < m := by omega
      let j1 : Fin m := ⟨1, hlt⟩
      have hj1_mem : j1 ∈ Finset.univ.erase i := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h; have := congrArg Fin.val h; simp [j1] at this; omega
      have hsupp : ∀ j ∈ Finset.univ.erase i, j ≠ j1 → |heatMatrix m lam i j| = 0 := by
        intro j hj hne
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hj1 : j.val ≠ 1 := fun hv ↦ hne (Fin.ext hv)
        have hnot1 : ¬ (i.val + 1 = m ∧ j.val + 2 = m) := by omega
        have hnot2 : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
        simp [heatMatrix_apply, hji.symm, hnot1, hnot2]
      rw [Finset.sum_eq_single j1 hsupp (fun h ↦ absurd hj1_mem h)]
      have hij : i ≠ j1 := (Finset.mem_erase.mp hj1_mem).1.symm
      have hnot1 : ¬ (i.val + 1 = m ∧ j1.val + 2 = m) := by omega
      have hadj : i.val + 1 = j1.val ∨ j1.val + 1 = i.val := Or.inl (by simp [j1]; omega)
      simp only [heatMatrix_apply, hij, hnot1, hadj, ↓reduceIte, abs_neg, abs_of_nonneg hlam]
      linarith
    · by_cases him : i.val + 1 = m
      · have hlt : m - 2 < m := by omega
        let jp : Fin m := ⟨m - 2, hlt⟩
        have hjp_mem : jp ∈ Finset.univ.erase i := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; have := congrArg Fin.val h; simp [jp] at this; omega
        have hsupp : ∀ j ∈ Finset.univ.erase i, j ≠ jp → |heatMatrix m lam i j| = 0 := by
          intro j hj hne
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hjp : j.val ≠ m - 2 := fun hv ↦ hne (Fin.ext hv)
          have hnot1 : ¬ (i.val + 1 = m ∧ j.val + 2 = m) := by omega
          have hnot2 : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
          simp [heatMatrix_apply, hji.symm, hnot1, hnot2]
        rw [Finset.sum_eq_single jp hsupp (fun h ↦ absurd hjp_mem h)]
        have hij : i ≠ jp := (Finset.mem_erase.mp hjp_mem).1.symm
        have hcond : i.val + 1 = m ∧ jp.val + 2 = m := by simp [jp]; omega
        simp only [heatMatrix_apply, hij, hcond, and_self, ↓reduceIte, neg_mul, abs_neg, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hlam, le_refl]
      · have hlt1 : i.val - 1 < m := by omega
        have hlt2 : i.val + 1 < m := by omega
        let j1 : Fin m := ⟨i.val - 1, hlt1⟩
        let j2 : Fin m := ⟨i.val + 1, hlt2⟩
        have hj1_ne_i : j1 ≠ i := by intro h; have := congrArg Fin.val h; simp [j1] at this; omega
        have hj2_ne_i : j2 ≠ i := by intro h; have := congrArg Fin.val h; simp [j2] at this
        have hj1_ne_j2 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; simp [j1, j2] at this
        have hsub : ({j1, j2} : Finset (Fin m)) ⊆ Finset.univ.erase i := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [hj1_ne_i, hj2_ne_i]
        have hsupp : ∀ j ∈ Finset.univ.erase i, j ∉ ({j1, j2} : Finset (Fin m)) →
            |heatMatrix m lam i j| = 0 := by
          intro j hj hnot
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have h1 : j.val ≠ i.val - 1 := fun hv ↦ hnot.1 (Fin.ext hv)
          have h2 : j.val ≠ i.val + 1 := fun hv ↦ hnot.2 (Fin.ext hv)
          have hnot1 : ¬ (i.val + 1 = m ∧ j.val + 2 = m) := by omega
          have hnot2 : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by omega
          simp [heatMatrix_apply, hji.symm, hnot1, hnot2]
        rw [← Finset.sum_subset hsub hsupp, Finset.sum_pair hj1_ne_j2]
        have hnot1 : ¬ (i.val + 1 = m ∧ j1.val + 2 = m) := by omega
        have hnot2 : ¬ (i.val + 1 = m ∧ j2.val + 2 = m) := by omega
        have hadj1 : i.val + 1 = j1.val ∨ j1.val + 1 = i.val := Or.inr (by simp [j1]; omega)
        have hadj2 : i.val + 1 = j2.val ∨ j2.val + 1 = i.val := Or.inl (by simp [j2])
        simp only [heatMatrix_apply, hj1_ne_i.symm, hj2_ne_i.symm, hnot1, hnot2, hadj1, hadj2,
          ↓reduceIte, abs_neg, abs_of_nonneg hlam]
        linarith

/-- $\ell^\infty$-contraction / coercivity bound for `heatMatrix m lam`: for every $\lambda \ge 0$
and every vector $u \in \mathbb{R}^m$,
$\max_i |u_i| \le \max_i |(A u)_i|$. -/
theorem heatMatrix_linfty_coercive {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (u : Fin m → ℝ) (i : Fin m) :
    ∃ k : Fin m, |u i| ≤ |(heatMatrix m lam *ᵥ u) k| := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |u j|) hne
  refine ⟨k, ?_⟩
  have hdiag : heatMatrix m lam k k = 1 + 2 * lam := by simp [heatMatrix_apply]
  have hrow : (heatMatrix m lam *ᵥ u) k =
      (1 + 2 * lam) * u k + ∑ j ∈ Finset.univ.erase k, heatMatrix m lam k j * u j := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hdiag]
  have hoff_le : |∑ j ∈ Finset.univ.erase k, heatMatrix m lam k j * u j| ≤
      2 * lam * |u k| := by
    calc |∑ j ∈ Finset.univ.erase k, heatMatrix m lam k j * u j|
        ≤ ∑ j ∈ Finset.univ.erase k, |heatMatrix m lam k j * u j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase k, |heatMatrix m lam k j| * |u j| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, |heatMatrix m lam k j| * |u k| := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hkmax j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase k, |heatMatrix m lam k j|) * |u k| :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * lam) * |u k| :=
          mul_le_mul_of_nonneg_right (heatMatrix_offDiag_sum_le hlam k) (abs_nonneg _)
  have hrev : |(1 + 2 * lam) * u k| - |∑ j ∈ Finset.univ.erase k, heatMatrix m lam k j * u j| ≤
      |(heatMatrix m lam *ᵥ u) k| := by
    rw [hrow]
    have htri := abs_add_le ((1 + 2 * lam) * u k +
      ∑ j ∈ Finset.univ.erase k, heatMatrix m lam k j * u j)
      (-(∑ j ∈ Finset.univ.erase k, heatMatrix m lam k j * u j))
    simp only [add_neg_cancel_right, abs_neg] at htri
    linarith
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + 2 * lam)] at hrev
  have hi_le : |u i| ≤ |u k| := hkmax i (Finset.mem_univ i)
  linarith

/-- Unconditional invertibility of the implicit heat-equation matrix `heatMatrix m lam`
(`eq:heat_A`) for every grid size $m \in \mathbb{N}$ and every $\lambda \ge 0$. -/
theorem heatMatrix_isUnit (m : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsUnit (heatMatrix m lam) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  by_contra hnot
  have hdet0 : (heatMatrix m lam).det = 0 := by
    by_contra hne
    exact hnot (isUnit_iff_ne_zero.mpr hne)
  obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hzero : u = 0 := by
    ext i
    obtain ⟨k, hk⟩ := heatMatrix_linfty_coercive hlam u i
    rw [hu_zero, Pi.zero_apply, abs_zero] at hk
    exact abs_nonpos_iff.mp hk
  exact hu_ne hzero

/-! ### Numerical $8 \times 8$ Benchmark (`sec:heat_equation`, `eq:heat_A_numerical`) -/

/-- Exact verification of the $8 \times 8$ heat-equation benchmark parameters
(`main.tex:272`--`286`, `eq:heat_A_numerical`): $\nu = 0.01$, $\Delta x = 0.125$, $\Delta t = 1$
give $\lambda = 0.64$, violating the explicit CFL threshold
$\Delta t_{\mathrm{exp}}^{\max} = 25/32 = 0.78125 < 1$, while the implicit matrix
`heatMatrix 8 (16/25)` has diagonal $2.28$, off-diagonals $-0.64$, bottom subdiagonal $-1.28$,
and is unconditionally invertible. -/
theorem heat_benchmark_8x8 :
    heatLambda (1 / 100) 1 (1 / 8) = 16 / 25 ∧
    (1 / 8 : ℝ) ^ 2 / (2 * (1 / 100)) = 25 / 32 ∧
    1 < |explicitAmpFactor (16 / 25) Real.pi| ∧
    IsUnit (heatMatrix 8 (16 / 25)) ∧
    heatMatrix 8 (16 / 25) 0 0 = 57 / 25 ∧
    heatMatrix 8 (16 / 25) 0 1 = -(16 / 25) ∧
    heatMatrix 8 (16 / 25) 7 6 = -(32 / 25) ∧
    heatMatrix 8 (16 / 25) 7 7 = 57 / 25 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold heatLambda; norm_num
  · norm_num
  · exact heat_explicit_unstable_of_gt_half (by norm_num)
  · exact heatMatrix_isUnit 8 (by norm_num)
  · simp [heatMatrix_apply]; norm_num
  · simp [heatMatrix_apply]
  · simp [heatMatrix_apply]; norm_num
  · simp [heatMatrix_apply]; norm_num

end Papers.arxiv_2510_06837
