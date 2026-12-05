module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Smain Amari,
   "Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics",
   arXiv:2512.20119 (v1), https://arxiv.org/abs/2512.20119. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2512_20119.Sectoral

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Tesseral and Zonal Modes from the Ladder Construction

Formalization of Section 4 of Mustafa Bakr and Smain Amari,
*Group-Theoretical Origin of the Sectoral-Tesseral-Zonal Trichotomy in Spherical Harmonics*
(`arXiv:2512.20119v1`).

## Main Definitions and Results

- Direct lowering of the sectoral mode (`angularLMinus_sectoralMode`), iterated lowering
  `loweredSectoralMode ν k = angularLMinus^[k] (sectoralMode ν)`, and iterated raising
  `raisedSectoralModeNeg ν k = angularLPlus^[k] (sectoralModeNeg ν)`.
- Exact Rodrigues representation `loweredSectoralMode_eq_rodrigues` expressing
  $(L_-)^k \psi_\nu(\theta, \phi)$ via
  `rodriguesProfile ν k θ = (sin θ)^{k - ν} (d^k / dx^k)[(1 - x^2)^ν]|_{x = cos θ}`,
  together with the exact eigenvalue ladder for $L_z$, $\mathrm{L}^2$, and $L_+$.
- Abstract $\mathfrak{so}(3)/\mathfrak{sl}_2$ highest-weight ladder theory and integrality
  theorem (`abstract_integrality_requirement`).
- Coordinate Integrality Requirement (`theorem_integrality_requirement`): for $\nu \ge 0$, the
  iterated lowering chain $(L_-)^k \psi_\nu$ terminates if and only if $\nu \in \mathbb{N}$,
  producing $2\ell + 1$ linearly independent eigenfunctions of $\mathrm{L}^2$ with eigenvalue
  $\ell(\ell + 1)$ when $\nu = \ell \in \mathbb{N}$, and an infinite linearly independent family
  otherwise.
- Integer spherical harmonic ladder proportionality
  (`sphericalHarmonicMode_proportional_loweredSectoralMode`) and the zonal Legendre bridge
  (`zonal_loweredSectoralMode_eq_legendre`).
- Continuous tesseral diagonal construction (`exists_poly_rodriguesProfile_add` and
  `loweredSectoralMode_tesseral_regular`) for real $m > 0$ and $k \in \mathbb{N}$ with
  $\nu = m + k$.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_20119

open scoped Real Topology

/-! ### Private Calculus, Polynomial, and Linear Independence Helpers -/

private lemma hasDerivAt_sin_rpow_local (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    HasDerivAt (fun s : ℝ ↦ Real.sin s ^ m) (m * Real.sin θ ^ (m - 1) * Real.cos θ) θ := by
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    (Real.hasDerivAt_sin θ).rpow_const (Or.inl hsin_ne)

private lemma cos_mem_Ioo_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le (le_refl π) hθ.2,
   by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hθ.2.le hθ.1⟩

private lemma arccos_mem_Ioo_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.arccos x ∈ Set.Ioo 0 π :=
  ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩

private lemma contDiffAt_iterate_deriv_one_sub_sq_rpow (ν : ℝ) :
    ∀ (k n : ℕ) {x : ℝ}, x ∈ Set.Ioo (-1 : ℝ) 1 →
      ContDiffAt ℝ n (deriv^[k] (fun t : ℝ ↦ (1 - t ^ 2) ^ ν)) x := by
  intro k
  induction k with
  | zero =>
    intro n x hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact ((contDiff_const.sub (contDiff_id.pow 2)).contDiffAt).rpow_const_of_ne (ne_of_gt hpos)
  | succ k ih =>
    intro n x hx
    rw [Function.iterate_succ_apply']
    exact (ih (n + 1) hx).derivWithin (m := n) (by norm_cast)

private lemma iterate_deriv_poly_eval (p : Polynomial ℝ) :
    ∀ k : ℕ, deriv^[k] (fun x : ℝ ↦ p.eval x) =
      fun x : ℝ ↦ (Polynomial.derivative^[k] p).eval x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext x
    exact (Polynomial.hasDerivAt _ x).deriv

private lemma exists_mem_Ioo_eval_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, p.eval x ≠ 0 := by
  have hinf : (Set.Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨x, hxI, hxR⟩ := (hinf.sdiff (Finset.finite_toSet p.roots.toFinset)).nonempty
  refine ⟨x, hxI, fun hzero ↦ hxR ?_⟩
  simp [Polynomial.mem_roots hp, Polynomial.IsRoot.def, hzero]

private lemma polynomial_eq_of_eqOn_Ioo {p q : Polynomial ℝ}
    (h : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, p.eval x = q.eval x) : p = q := by
  by_contra hne
  obtain ⟨x, hx, hne'⟩ := exists_mem_Ioo_eval_ne_zero (sub_ne_zero.mpr hne)
  exact hne' (by simp [h x hx])

private lemma exists_poly_antideriv (q : Polynomial ℝ) :
    ∃ R : Polynomial ℝ, Polynomial.derivative R = q := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨R₁, hR₁⟩ := h₁
    obtain ⟨R₂, hR₂⟩ := h₂
    exact ⟨R₁ + R₂, by rw [map_add, hR₁, hR₂]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / ((n : ℝ) + 1)), ?_⟩
    rw [Polynomial.derivative_monomial]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [div_mul_cancel₀ a hne]

private lemma eq_poly_of_iterate_deriv_eq_zero_on_Ioo :
    ∀ (N : ℕ) {f : ℝ → ℝ},
      (∀ j < N, DifferentiableOn ℝ (deriv^[j] f) (Set.Ioo (-1 : ℝ) 1)) →
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, deriv^[N] f x = 0) →
      ∃ P : Polynomial ℝ, ∀ x ∈ Set.Ioo (-1 : ℝ) 1, f x = P.eval x := by
  intro N
  induction N with
  | zero =>
    intro f _ hzero
    exact ⟨0, fun x hx ↦ by simpa using hzero x hx⟩
  | succ N ih =>
    intro f hdiff hzero
    have hdiff' : ∀ j < N, DifferentiableOn ℝ (deriv^[j] (deriv f)) (Set.Ioo (-1 : ℝ) 1) := by
      intro j hj
      rw [← Function.iterate_succ_apply]
      exact hdiff (j + 1) (Nat.succ_lt_succ hj)
    have hzero' : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, deriv^[N] (deriv f) x = 0 := by
      intro x hx
      rw [← Function.iterate_succ_apply]
      exact hzero x hx
    obtain ⟨Q, hQ⟩ := ih hdiff' hzero'
    obtain ⟨R, hR⟩ := exists_poly_antideriv Q
    let g : ℝ → ℝ := fun t ↦ f t - R.eval t
    have hR' : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ R.eval t) (Q.eval x) x := fun x ↦ by
      simpa [hR] using Polynomial.hasDerivAt R x
    have hg_diff : DifferentiableOn ℝ g (Set.Ioo (-1 : ℝ) 1) := fun x hx ↦
      (((hdiff 0 (Nat.zero_lt_succ N)).differentiableAt (isOpen_Ioo.mem_nhds hx)).sub
        (hR' x).differentiableAt).differentiableWithinAt
    have hg_deriv : Set.EqOn (deriv g) 0 (Set.Ioo (-1 : ℝ) 1) := fun x hx ↦ by
      have hf0 : DifferentiableAt ℝ f x :=
        (hdiff 0 (Nat.zero_lt_succ N)).differentiableAt (isOpen_Ioo.mem_nhds hx)
      rw [(hf0.hasDerivAt.fun_sub (hR' x)).deriv, hQ x hx, sub_self, Pi.zero_apply]
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨R + Polynomial.C (g 0), fun x hx ↦ ?_⟩
    have hgx := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg_diff hg_deriv hx h0mem
    simp only [g, Polynomial.eval_add, Polynomial.eval_C] at hgx ⊢
    linarith

private lemma linearIndependent_exp_modes {ι : Type*} (μ : ι → ℝ) (hμ : Function.Injective μ)
    (h : ι → ℝ → ℂ) (h_ne : ∀ i, ∃ θ ∈ Set.Ioo 0 π, h i θ ≠ 0) :
    LinearIndependent ℂ
      (fun i : ι ↦ fun p : Set.Ioo (0 : ℝ) π × ℝ ↦
        h i p.1.1 * Complex.exp (Complex.I * (μ i : ℂ) * (p.2 : ℂ))) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum
  have hexp_indep : ∀ (t : Finset ι) (a : ι → ℂ),
      (∀ φ : ℝ, ∑ i ∈ t, a i * Complex.exp (Complex.I * (μ i : ℂ) * (φ : ℂ)) = 0) →
      ∀ i ∈ t, a i = 0 := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro _ _ _ hi
      exact absurd hi (Finset.notMem_empty _)
    | @insert i₀ t hi₀ ih =>
      intro a hzero
      have hderiv : ∀ φ : ℝ, ∑ i ∈ insert i₀ t,
          (a i * (Complex.I * (μ i : ℂ))) *
            Complex.exp (Complex.I * (μ i : ℂ) * (φ : ℂ)) = 0 := by
        intro φ
        have hd : HasDerivAt
            (fun r : ℝ ↦ ∑ i ∈ insert i₀ t,
              a i * Complex.exp (Complex.I * (μ i : ℂ) * (r : ℂ)))
            (∑ i ∈ insert i₀ t,
              (a i * (Complex.I * (μ i : ℂ))) *
                Complex.exp (Complex.I * (μ i : ℂ) * (φ : ℂ))) φ := by
          refine HasDerivAt.fun_sum fun i _ ↦ ?_
          have h1 : HasDerivAt (fun r : ℝ ↦ Complex.I * (μ i : ℂ) * (r : ℂ))
              (Complex.I * (μ i : ℂ)) φ := by
            simpa using ((hasDerivAt_id φ).ofReal_comp).const_mul (Complex.I * (μ i : ℂ))
          exact ((h1.cexp).const_mul (a i)).congr_deriv (by ring)
        rw [← hd.deriv, show (fun r : ℝ ↦ ∑ i ∈ insert i₀ t,
            a i * Complex.exp (Complex.I * (μ i : ℂ) * (r : ℂ))) = fun _ ↦ 0 from funext hzero,
          deriv_const]
      have hred : ∀ φ : ℝ, ∑ i ∈ t, (a i * (Complex.I * ((μ i : ℂ) - (μ i₀ : ℂ)))) *
          Complex.exp (Complex.I * (μ i : ℂ) * (φ : ℂ)) = 0 := by
        intro φ
        have h1 := hderiv φ
        have h2 := congrArg (fun z : ℂ ↦ Complex.I * (μ i₀ : ℂ) * z) (hzero φ)
        simp only [mul_zero, Finset.mul_sum] at h2
        have hsub : ∑ i ∈ insert i₀ t,
            ((a i * (Complex.I * (μ i : ℂ))) *
              Complex.exp (Complex.I * (μ i : ℂ) * (φ : ℂ)) -
            Complex.I * (μ i₀ : ℂ) *
              (a i * Complex.exp (Complex.I * (μ i : ℂ) * (φ : ℂ)))) = 0 := by
          rw [Finset.sum_sub_distrib, h1, h2, sub_zero]
        rw [Finset.sum_insert hi₀, show (a i₀ * (Complex.I * (μ i₀ : ℂ))) *
            Complex.exp (Complex.I * (μ i₀ : ℂ) * (φ : ℂ)) -
            Complex.I * (μ i₀ : ℂ) *
              (a i₀ * Complex.exp (Complex.I * (μ i₀ : ℂ) * (φ : ℂ))) = 0 by ring,
          zero_add] at hsub
        rw [← hsub]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have ht_zero : ∀ i ∈ t, a i = 0 := fun i hi ↦ by
        have hmul := ih (fun j ↦ a j * (Complex.I * ((μ j : ℂ) - (μ i₀ : ℂ)))) hred i hi
        have hfac : Complex.I * ((μ i : ℂ) - (μ i₀ : ℂ)) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero fun hd ↦
            hi₀ ((hμ (Complex.ofReal_injective (sub_eq_zero.mp hd))) ▸ hi)
        exact (mul_eq_zero.mp hmul).resolve_right hfac
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · have h0 := hzero 0
        rw [Finset.sum_insert hi₀, Finset.sum_eq_zero fun j hj ↦ by rw [ht_zero j hj, zero_mul]]
          at h0
        simpa using h0
      · exact ht_zero i hit
  intro i hi
  obtain ⟨θ, hθ, hne⟩ := h_ne i
  have hpt : ∀ φ : ℝ,
      ∑ j ∈ s, (c j * h j θ) * Complex.exp (Complex.I * (μ j : ℂ) * (φ : ℂ)) = 0 := fun φ ↦ by
    have hval := congrFun hsum (⟨θ, hθ⟩, φ)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hval
    simpa [mul_assoc] using hval
  exact (mul_eq_zero.mp (hexp_indep s (fun j ↦ c j * h j θ) hpt i hi)).resolve_right hne

private lemma linearIndependent_of_eigenvectors {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} {T : Module.End ℂ V} {v : ι → V} {μ : ι → ℂ}
    (hμ : Function.Injective μ) (hv_ne : ∀ i, v i ≠ 0)
    (heig : ∀ i, T (v i) = μ i • v i) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _ _ _ hi
    exact absurd hi (Finset.notMem_empty _)
  | @insert i₀ s hi₀ ih =>
    intro c hsum
    have h1 : ∑ i ∈ insert i₀ s, (c i * μ i) • v i = 0 := by
      have hT := congrArg T hsum
      rw [map_sum, map_zero] at hT
      simpa [map_smul, heig, smul_smul] using hT
    have h2 : ∑ i ∈ insert i₀ s, (c i * μ i₀) • v i = 0 := by
      have := congrArg (fun w : V ↦ μ i₀ • w) hsum
      simp only [Finset.smul_sum, smul_smul, smul_zero] at this
      simpa [mul_comm] using this
    have hsub : ∑ i ∈ s, (c i * (μ i - μ i₀)) • v i = 0 := by
      have hdiff : ∑ i ∈ insert i₀ s, ((c i * μ i) • v i - (c i * μ i₀) • v i) = 0 := by
        rw [Finset.sum_sub_distrib, h1, h2, sub_zero]
      have hrew : ∑ i ∈ insert i₀ s, (c i * (μ i - μ i₀)) • v i = 0 := by
        rw [← hdiff]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_sub, sub_smul]
      simpa [Finset.sum_insert hi₀] using hrew
    have hs_zero : ∀ i ∈ s, c i = 0 := fun i hi ↦ by
      have hmul := ih (fun j ↦ c j * (μ j - μ i₀)) hsub i hi
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr fun heq ↦ hi₀ (hμ heq ▸ hi))
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · rw [Finset.sum_insert hi₀, Finset.sum_eq_zero fun j hj ↦ by rw [hs_zero j hj, zero_smul],
        add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (hv_ne i)
    · exact hs_zero i his

/-! ### Section 1: Direct Lowering of Sectoral Modes -/

/-- Direct action of the lowering operator on the sectoral mode:
$L_- \psi_m = -2 m \cos\theta (\sin\theta)^{m - 1} e^{i(m - 1)\phi}$ on $\theta \in (0, \pi)$. -/
theorem angularLMinus_sectoralMode (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angularLMinus (sectoralMode m) θ φ =
      ((-2 * m * Real.cos θ * Real.sin θ ^ (m - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((m - 1 : ℝ) : ℂ) * (φ : ℂ)) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  have hd := (hasDerivAt_sin_rpow_local m hθ).ofReal_comp
  have hrpow : Real.sin θ ^ (m - 1) = Real.sin θ ^ m / Real.sin θ := by
    rw [Real.rpow_sub hsin_pos, Real.rpow_one]
  rw [sectoralMode_eq_separableMode, angularLMinus_separableMode, hd.deriv]
  have hcoeff : -((m * Real.sin θ ^ (m - 1) * Real.cos θ : ℝ) : ℂ) -
      (m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * ((Real.sin θ ^ m : ℝ) : ℂ) =
      ((-2 * m * Real.cos θ * Real.sin θ ^ (m - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_sub]
    congr 1
    rw [hrpow]
    field_simp
    ring
  rw [hcoeff, mul_comm]

/-- Iterated lowering of the highest-weight sectoral mode:
`loweredSectoralMode ν k = (L_-)^k \psi_\nu`. -/
def loweredSectoralMode (ν : ℝ) (k : ℕ) : ℝ → ℝ → ℂ :=
  angularLMinus^[k] (sectoralMode ν)

/-- Definitional unfolding of `loweredSectoralMode`. -/
theorem loweredSectoralMode_def (ν : ℝ) (k : ℕ) :
    loweredSectoralMode ν k = angularLMinus^[k] (sectoralMode ν) := by rfl

@[simp]
theorem loweredSectoralMode_zero (ν : ℝ) :
    loweredSectoralMode ν 0 = sectoralMode ν := by
  rw [loweredSectoralMode_def]
  rfl

@[simp]
theorem loweredSectoralMode_succ (ν : ℝ) (k : ℕ) :
    loweredSectoralMode ν (k + 1) = angularLMinus (loweredSectoralMode ν k) := by
  rw [loweredSectoralMode_def, loweredSectoralMode_def, Function.iterate_succ_apply']

/-- Iterated raising of the lowest-weight sectoral mode:
`raisedSectoralModeNeg ν k = (L_+)^k \psi_{-\nu}`. -/
def raisedSectoralModeNeg (ν : ℝ) (k : ℕ) : ℝ → ℝ → ℂ :=
  angularLPlus^[k] (sectoralModeNeg ν)

/-- Definitional unfolding of `raisedSectoralModeNeg`. -/
theorem raisedSectoralModeNeg_def (ν : ℝ) (k : ℕ) :
    raisedSectoralModeNeg ν k = angularLPlus^[k] (sectoralModeNeg ν) := by rfl

@[simp]
theorem raisedSectoralModeNeg_zero (ν : ℝ) :
    raisedSectoralModeNeg ν 0 = sectoralModeNeg ν := by
  rw [raisedSectoralModeNeg_def]
  rfl

@[simp]
theorem raisedSectoralModeNeg_succ (ν : ℝ) (k : ℕ) :
    raisedSectoralModeNeg ν (k + 1) = angularLPlus (raisedSectoralModeNeg ν k) := by
  rw [raisedSectoralModeNeg_def, raisedSectoralModeNeg_def, Function.iterate_succ_apply']

/-! ### Section 2: Rodrigues Formula and Eigenvalue Ladder -/

/-- Polar Rodrigues profile
$(\sin\theta)^{k - \nu} \frac{d^k}{dx^k}[(1 - x^2)^\nu]\big|_{x = \cos\theta}$. -/
def rodriguesProfile (ν : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  Real.sin θ ^ ((k : ℝ) - ν) * (deriv^[k] (fun x : ℝ ↦ (1 - x ^ 2) ^ ν) (Real.cos θ))

/-- Definitional unfolding of `rodriguesProfile`. -/
theorem rodriguesProfile_def (ν : ℝ) (k : ℕ) (θ : ℝ) :
    rodriguesProfile ν k θ =
      Real.sin θ ^ ((k : ℝ) - ν) * (deriv^[k] (fun x : ℝ ↦ (1 - x ^ 2) ^ ν) (Real.cos θ)) := by
  rfl

private lemma contDiffAt_rodriguesProfile_c (ν : ℝ) (k n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    ContDiffAt ℝ n (fun s : ℝ ↦ ((rodriguesProfile ν k s : ℝ) : ℂ)) θ := by
  have heq : (fun s : ℝ ↦ ((rodriguesProfile ν k s : ℝ) : ℂ)) =
      fun s : ℝ ↦ ((Real.sin s ^ ((k : ℝ) - ν) *
        deriv^[k] (fun t : ℝ ↦ (1 - t ^ 2) ^ ν) (Real.cos s) : ℝ) : ℂ) := by
    ext s
    rw [rodriguesProfile_def]
  rw [heq]
  have h1 : ContDiffAt ℝ n (fun s : ℝ ↦ Real.sin s ^ ((k : ℝ) - ν)) θ :=
    (Real.contDiff_sin (n := n)).contDiffAt.rpow_const_of_ne
      (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
  have h2 : ContDiffAt ℝ n
      (fun s : ℝ ↦ deriv^[k] (fun t : ℝ ↦ (1 - t ^ 2) ^ ν) (Real.cos s)) θ :=
    (contDiffAt_iterate_deriv_one_sub_sq_rpow ν k n (cos_mem_Ioo_of_mem_Ioo hθ)).comp θ
      (Real.contDiff_cos (n := n)).contDiffAt
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp θ (h1.mul h2)

/-- Exact Rodrigues identity for iterated lowering of the sectoral mode: for all real $\nu$,
$k \in \mathbb{N}$, $\theta \in (0, \pi)$, and $\phi \in \mathbb{R}$,
$(L_-)^k \psi_\nu(\theta, \phi) =
  \mathrm{rodriguesProfile}(\nu, k, \theta)\, e^{i(\nu - k)\phi}$. -/
theorem loweredSectoralMode_eq_rodrigues (ν : ℝ) (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    loweredSectoralMode ν k θ φ =
      ((rodriguesProfile ν k θ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ν - (k : ℝ)) : ℂ) * (φ : ℂ)) := by
  induction k generalizing θ φ with
  | zero =>
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [loweredSectoralMode_zero, sectoralMode_def, rodriguesProfile_def]
    simp only [Nat.cast_zero, zero_sub, Function.iterate_zero, id_eq, Complex.ofReal_zero,
      sub_zero]
    congr 1
    congr 1
    have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsq, ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin_pos.le,
      ← Real.rpow_add hsin_pos]
    congr 1
    norm_num
    ring
  | succ k ih =>
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
    rw [loweredSectoralMode_succ]
    have hcongr : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
        loweredSectoralMode ν k s t =
          separableMode (fun u ↦ ((rodriguesProfile ν k u : ℝ) : ℂ)) (ν - k) s t := by
      intro s hs t
      rw [ih hs t, separableMode_def]
      simp only [Complex.ofReal_sub, Complex.ofReal_natCast]
    rw [angularLMinus_congr_polar hθ hcongr, angularLMinus_separableMode]
    let g : ℝ → ℝ := deriv^[k] (fun t : ℝ ↦ (1 - t ^ 2) ^ ν)
    have hg_c1 := contDiffAt_iterate_deriv_one_sub_sq_rpow ν k 1 (cos_mem_Ioo_of_mem_Ioo hθ)
    have hg_diff : DifferentiableAt ℝ g (Real.cos θ) := hg_c1.differentiableAt (by norm_num)
    have hprof_real : HasDerivAt (rodriguesProfile ν k)
        ((((k : ℝ) - ν) * Real.sin θ ^ ((k : ℝ) - ν - 1) * Real.cos θ) * g (Real.cos θ) +
          Real.sin θ ^ ((k : ℝ) - ν) * (deriv g (Real.cos θ) * (-Real.sin θ))) θ := by
      have heq : rodriguesProfile ν k = fun s ↦ Real.sin s ^ ((k : ℝ) - ν) * g (Real.cos s) := by
        ext s
        rw [rodriguesProfile_def]
      rw [heq]
      exact (hasDerivAt_sin_rpow_local ((k : ℝ) - ν) hθ).mul
        (hg_diff.hasDerivAt.comp θ (Real.hasDerivAt_cos θ))
    rw [hprof_real.ofReal_comp.deriv, rodriguesProfile_def, rodriguesProfile_def,
      Function.iterate_succ_apply']
    have hexp : Complex.exp (Complex.I * ((ν - (k : ℝ) - 1 : ℝ) : ℂ) * (φ : ℂ)) =
        Complex.exp (Complex.I * ((ν - ((k + 1 : ℕ) : ℝ)) : ℂ) * (φ : ℂ)) := by
      congr 2
      push_cast
      ring
    rw [hexp, mul_comm]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_sub]
    congr 1
    have hrpow1 : Real.sin θ ^ ((k : ℝ) - ν - 1) = Real.sin θ ^ ((k : ℝ) - ν) / Real.sin θ := by
      rw [Real.rpow_sub hsin_pos, Real.rpow_one]
    have hexp_k : (((k + 1 : ℕ) : ℝ) - ν) = ((k : ℝ) - ν) + 1 := by
      push_cast
      ring
    have hrpow2 : Real.sin θ ^ (((k + 1 : ℕ) : ℝ) - ν) =
        Real.sin θ ^ ((k : ℝ) - ν) * Real.sin θ := by
      rw [hexp_k, Real.rpow_add hsin_pos, Real.rpow_one]
    rw [hrpow1, hrpow2]
    dsimp only [g]
    field_simp
    ring

/-- Azimuthal eigenvalue relation $L_z ((L_-)^k \psi_\nu) = (\nu - k) (L_-)^k \psi_\nu$ on
$(0, \pi) \times \mathbb{R}$. -/
theorem angularLz_loweredSectoralMode (ν : ℝ) (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (φ : ℝ) :
    angularLz (loweredSectoralMode ν k) θ φ =
      ((ν - (k : ℝ) : ℝ) : ℂ) * loweredSectoralMode ν k θ φ := by
  have hfun : (fun t : ℝ ↦ loweredSectoralMode ν k θ t) =
      fun t : ℝ ↦ separableMode (fun s ↦ ((rodriguesProfile ν k s : ℝ) : ℂ)) (ν - k) θ t := by
    ext t
    rw [loweredSectoralMode_eq_rodrigues ν k hθ t, separableMode_def]
    simp only [Complex.ofReal_sub, Complex.ofReal_natCast]
  rw [angularLz_def, hfun, ← angularLz_def, angularLz_separableMode,
    loweredSectoralMode_eq_rodrigues ν k hθ φ, separableMode_def]
  simp only [Complex.ofReal_sub, Complex.ofReal_natCast]

/-- Casimir eigenvalue relation $\mathrm{L}^2 ((L_-)^k \psi_\nu) = \nu(\nu+1) (L_-)^k \psi_\nu$
on $(0, \pi) \times \mathbb{R}$. -/
theorem angularCasimir_loweredSectoralMode (ν : ℝ) (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (φ : ℝ) :
    angularCasimir (loweredSectoralMode ν k) θ φ =
      ((ν * (ν + 1) : ℝ) : ℂ) * loweredSectoralMode ν k θ φ := by
  induction k generalizing θ φ with
  | zero =>
    rw [loweredSectoralMode_zero]
    exact angularCasimir_sectoralMode ν hθ φ
  | succ k ih =>
    rw [loweredSectoralMode_succ]
    have hcongr : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
        loweredSectoralMode ν k s t =
          separableMode (fun u ↦ ((rodriguesProfile ν k u : ℝ) : ℂ)) (ν - k) s t := by
      intro s hs t
      rw [loweredSectoralMode_eq_rodrigues ν k hs t, separableMode_def]
      simp only [Complex.ofReal_sub, Complex.ofReal_natCast]
    have hlm_congr : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
        angularLMinus (loweredSectoralMode ν k) s t =
          angularLMinus
            (separableMode (fun u ↦ ((rodriguesProfile ν k u : ℝ) : ℂ)) (ν - k)) s t :=
      fun s hs _ ↦ angularLMinus_congr_polar hs hcongr
    rw [angularCasimir_congr_polar hθ hlm_congr,
      angularCasimir_angularLMinus_separableMode (contDiffAt_rodriguesProfile_c ν k 3 hθ) hθ]
    have hcas_congr : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
        angularCasimir
            (separableMode (fun u ↦ ((rodriguesProfile ν k u : ℝ) : ℂ)) (ν - k)) s t =
          ((ν * (ν + 1) : ℝ) : ℂ) * loweredSectoralMode ν k s t := fun s hs t ↦ by
      rw [← angularCasimir_congr_polar hs hcongr, ih hs t]
    rw [angularLMinus_congr_polar hθ hcas_congr, angularLMinus_const_mul]

/-- Raising-after-lowering relation
$L_+ ((L_-)^{k+1} \psi_\nu) = (k+1)(2\nu - k) (L_-)^k \psi_\nu$
on $(0, \pi) \times \mathbb{R}$. -/
theorem angularLPlus_loweredSectoralMode_succ (ν : ℝ) (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (φ : ℝ) :
    angularLPlus (loweredSectoralMode ν (k + 1)) θ φ =
      (((k + 1 : ℕ) : ℂ) * ((2 * ν - (k : ℝ) : ℝ) : ℂ)) * loweredSectoralMode ν k θ φ := by
  induction k generalizing θ φ with
  | zero =>
    have hcongr : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
        loweredSectoralMode ν 0 s t =
          separableMode (fun u ↦ ((rodriguesProfile ν 0 u : ℝ) : ℂ)) (ν - 0) s t := by
      intro s hs t
      rw [loweredSectoralMode_eq_rodrigues ν 0 hs t, separableMode_def]
      simp
    have hlm_congr : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
        loweredSectoralMode ν 1 s t =
          angularLMinus
            (separableMode (fun u ↦ ((rodriguesProfile ν 0 u : ℝ) : ℂ)) (ν - 0)) s t := by
      intro s hs _
      rw [loweredSectoralMode_succ]
      exact angularLMinus_congr_polar hs hcongr
    have hc2 := contDiffAt_rodriguesProfile_c ν 0 2 hθ
    have hcomm := comm_angularLPlus_angularLMinus_separableMode (m := ν - 0) (φ := φ)
      (hc2.differentiableAt (by norm_num))
      ((hc2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)) hθ
    have hlp_zero : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
        angularLPlus
          (separableMode (fun u ↦ ((rodriguesProfile ν 0 u : ℝ) : ℂ)) (ν - 0)) s t = 0 := by
      intro s hs t
      rw [← angularLPlus_congr_polar hs hcongr, loweredSectoralMode_zero]
      exact angularLPlus_sectoralMode ν hs t
    rw [← angularLPlus_congr_polar hθ hlm_congr, angularLMinus_congr_polar hθ hlp_zero,
      angularLMinus_zero, sub_zero, angularLz_separableMode, ← hcongr θ hθ φ] at hcomm
    rw [hcomm]
    push_cast
    ring
  | succ k ih =>
    have hcongr : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
        loweredSectoralMode ν (k + 1) s t =
          separableMode (fun u ↦ ((rodriguesProfile ν (k + 1) u : ℝ) : ℂ))
            (ν - ((k + 1 : ℕ) : ℝ)) s t := by
      intro s hs t
      rw [loweredSectoralMode_eq_rodrigues ν (k + 1) hs t, separableMode_def]
      simp only [Complex.ofReal_sub, Complex.ofReal_natCast]
    have hlm_congr : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
        loweredSectoralMode ν (k + 2) s t =
          angularLMinus
            (separableMode (fun u ↦ ((rodriguesProfile ν (k + 1) u : ℝ) : ℂ))
              (ν - ((k + 1 : ℕ) : ℝ))) s t := by
      intro s hs _
      rw [loweredSectoralMode_succ]
      exact angularLMinus_congr_polar hs hcongr
    have hc2 := contDiffAt_rodriguesProfile_c ν (k + 1) 2 hθ
    have hcomm := comm_angularLPlus_angularLMinus_separableMode
      (m := ν - ((k + 1 : ℕ) : ℝ)) (φ := φ)
      (hc2.differentiableAt (by norm_num))
      ((hc2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)) hθ
    have hlp_ih : ∀ s ∈ Set.Ioo 0 π, ∀ t : ℝ,
        angularLPlus
          (separableMode (fun u ↦ ((rodriguesProfile ν (k + 1) u : ℝ) : ℂ))
            (ν - ((k + 1 : ℕ) : ℝ))) s t =
          (((k + 1 : ℕ) : ℂ) * ((2 * ν - (k : ℝ) : ℝ) : ℂ)) * loweredSectoralMode ν k s t := by
      intro s hs t
      rw [← angularLPlus_congr_polar hs hcongr]
      exact ih hs t
    rw [← angularLPlus_congr_polar hθ hlm_congr, angularLMinus_congr_polar hθ hlp_ih,
      angularLMinus_const_mul, ← loweredSectoralMode_succ, angularLz_separableMode,
      ← hcongr θ hθ φ] at hcomm
    have hres : angularLPlus (loweredSectoralMode ν (k + 2)) θ φ =
        (((k + 1 : ℕ) : ℂ) * ((2 * ν - (k : ℝ) : ℝ) : ℂ)) * loweredSectoralMode ν (k + 1) θ φ +
        2 * ((ν - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * loweredSectoralMode ν (k + 1) θ φ := by
      linear_combination hcomm
    rw [hres]
    push_cast
    ring

/-! ### Section 3: Abstract $\mathfrak{so}(3) / \mathfrak{sl}_2$ Integrality Theorem -/

section AbstractLadder

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Action of $L_z$ on the abstract lowered chain $L_-^k v_0$. -/
theorem lz_iterate_lm {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Lz Lm : Module.End ℂ V} (h_z_m : ⁅Lz, Lm⁆ = -Lm)
    {v₀ : V} {ℓ : ℝ} (hv₀_z : Lz v₀ = (ℓ : ℂ) • v₀) (k : ℕ) :
    Lz (Lm^[k] v₀) = ((ℓ - (k : ℝ) : ℝ) : ℂ) • (Lm^[k] v₀) := by
  have hzm : ∀ v : V, Lz (Lm v) = Lm (Lz v) - Lm v := fun v ↦ by
    have h := congrFun (congrArg DFunLike.coe h_z_m) v
    rw [Ring.lie_def] at h
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply] at h
    calc
      Lz (Lm v) = (Lz (Lm v) - Lm (Lz v)) + Lm (Lz v) := by abel
      _ = -Lm v + Lm (Lz v) := by rw [h]
      _ = Lm (Lz v) - Lm v := by abel
  induction k with
  | zero => simpa using hv₀_z
  | succ k ih =>
    rw [Function.iterate_succ_apply', hzm, ih, map_smul]
    push_cast
    module

/-- Action of $L_+$ on $L_-^{k+1} v_0$ for an abstract highest-weight vector $v_0$. -/
theorem lp_iterate_lm_succ {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Lz Lp Lm : Module.End ℂ V} (h_z_m : ⁅Lz, Lm⁆ = -Lm) (h_p_m : ⁅Lp, Lm⁆ = (2 : ℂ) • Lz)
    {v₀ : V} {ℓ : ℝ} (hv₀_z : Lz v₀ = (ℓ : ℂ) • v₀) (hv₀_p : Lp v₀ = 0) (k : ℕ) :
    Lp (Lm^[k + 1] v₀) = (((k + 1 : ℕ) : ℂ) * ((2 * ℓ - (k : ℝ) : ℝ) : ℂ)) • (Lm^[k] v₀) := by
  have hpm : ∀ v : V, Lp (Lm v) = Lm (Lp v) + (2 : ℂ) • Lz v := fun v ↦ by
    have h := congrFun (congrArg DFunLike.coe h_p_m) v
    rw [Ring.lie_def] at h
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h
    exact eq_add_of_sub_eq' h
  induction k with
  | zero =>
    rw [Function.iterate_succ_apply', Function.iterate_zero_apply, hpm, hv₀_p, map_zero,
      zero_add, hv₀_z, smul_smul]
    congr 1
    push_cast
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', hpm, ih, map_smul,
      lz_iterate_lm h_z_m hv₀_z (k + 1), smul_smul,
      ← Function.iterate_succ_apply' (f := (Lm : V → V)), ← add_smul]
    congr 1
    push_cast
    ring

/-- Casimir eigenvalue on the abstract lowered chain $L_-^k v_0$. -/
theorem casimir_iterate_lm {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Lz Lp Lm : Module.End ℂ V} (h_z_m : ⁅Lz, Lm⁆ = -Lm) (h_p_m : ⁅Lp, Lm⁆ = (2 : ℂ) • Lz)
    {v₀ : V} {ℓ : ℝ} (hv₀_z : Lz v₀ = (ℓ : ℂ) • v₀) (hv₀_p : Lp v₀ = 0) (k : ℕ) :
    (Lm * Lp + Lz * Lz + Lz) (Lm^[k] v₀) = ((ℓ * (ℓ + 1) : ℝ) : ℂ) • (Lm^[k] v₀) := by
  simp only [LinearMap.add_apply, mul_apply_eq_comp]
  cases k with
  | zero =>
    simp only [Function.iterate_zero_apply, hv₀_p, map_zero, zero_add, hv₀_z, map_smul,
      smul_smul, ← add_smul]
    congr 1
    push_cast
    ring
  | succ k =>
    rw [lp_iterate_lm_succ h_z_m h_p_m hv₀_z hv₀_p k, map_smul,
      ← Function.iterate_succ_apply' (f := (Lm : V → V)),
      lz_iterate_lm h_z_m hv₀_z (k + 1), map_smul, lz_iterate_lm h_z_m hv₀_z (k + 1),
      smul_smul, ← add_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- Distinct $L_z$ eigenvalues force any nonzero initial segment of the lowered chain to be
linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_iterate_lm_of_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Lz Lm : Module.End ℂ V} (h_z_m : ⁅Lz, Lm⁆ = -Lm)
    {v₀ : V} {ℓ : ℝ} (hv₀_z : Lz v₀ = (ℓ : ℂ) • v₀)
    {N : ℕ} (hN : ∀ k < N, Lm^[k] v₀ ≠ 0) :
    LinearIndependent ℂ (fun k : Fin N ↦ Lm^[k.1] v₀) := by
  refine linearIndependent_of_eigenvectors (T := Lz) (μ := fun k : Fin N ↦ ((ℓ - k.1 : ℝ) : ℂ))
    ?_ (fun k ↦ hN k.1 k.2) (fun k ↦ lz_iterate_lm h_z_m hv₀_z k.1)
  intro i j hij
  have hr : ℓ - (i.1 : ℝ) = ℓ - (j.1 : ℝ) := Complex.ofReal_injective hij
  exact Fin.ext (Nat.cast_injective (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))

/-- Termination of the abstract lowered chain forces $2\ell \in \mathbb{N}$. -/
theorem two_mul_eq_nat_of_iterate_lm_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Lz Lp Lm : Module.End ℂ V} (h_z_m : ⁅Lz, Lm⁆ = -Lm) (h_p_m : ⁅Lp, Lm⁆ = (2 : ℂ) • Lz)
    {v₀ : V} {ℓ : ℝ} (hv₀_ne : v₀ ≠ 0) (hv₀_z : Lz v₀ = (ℓ : ℂ) • v₀) (hv₀_p : Lp v₀ = 0)
    (hterm : ∃ N : ℕ, Lm^[N] v₀ = 0) :
    ∃ n : ℕ, 2 * ℓ = n := by
  classical
  let N := Nat.find hterm
  have hN_zero : Lm^[N] v₀ = 0 := Nat.find_spec hterm
  have hN_ne : N ≠ 0 := fun h0 ↦ hv₀_ne (by simpa [h0] using hN_zero)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN_ne
  change N = m + 1 at hm
  have hm_ne : Lm^[m] v₀ ≠ 0 := Nat.find_min hterm (by omega : m < N)
  have hlp := lp_iterate_lm_succ h_z_m h_p_m hv₀_z hv₀_p m
  rw [← hm, hN_zero, map_zero] at hlp
  have hcoeff := (smul_eq_zero.mp hlp.symm).resolve_right hm_ne
  have hdiff := (mul_eq_zero.mp hcoeff).resolve_left (Nat.cast_ne_zero.mpr hN_ne)
  exact ⟨m, sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hdiff)⟩

/-- Abstract $\mathfrak{so}(3) / \mathfrak{sl}_2$ Integrality Requirement: a terminating
highest-weight ladder satisfying $2\pi$-single-valuedness $e^{2\pi i \ell} = 1$ forces
$\ell = n \in \mathbb{N}$, terminates at step $2n + 1$, and yields $2n + 1$ linearly independent
Casimir eigenfunctions with eigenvalue $n(n + 1)$. -/
theorem abstract_integrality_requirement {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Lz Lp Lm : Module.End ℂ V} (h_z_m : ⁅Lz, Lm⁆ = -Lm) (h_p_m : ⁅Lp, Lm⁆ = (2 : ℂ) • Lz)
    {v₀ : V} {ℓ : ℝ} (hv₀_ne : v₀ ≠ 0) (hv₀_z : Lz v₀ = (ℓ : ℂ) • v₀) (hv₀_p : Lp v₀ = 0)
    (hterm : ∃ N : ℕ, Lm^[N] v₀ = 0)
    (hsingle : Complex.exp (2 * (π : ℂ) * Complex.I * (ℓ : ℂ)) = 1) :
    ∃ n : ℕ, ℓ = n ∧
      Lm^[2 * n + 1] v₀ = 0 ∧
      (∀ k < 2 * n + 1, Lm^[k] v₀ ≠ 0) ∧
      LinearIndependent ℂ (fun k : Fin (2 * n + 1) ↦ Lm^[k.1] v₀) ∧
      (∀ k : Fin (2 * n + 1),
        (Lm * Lp + Lz * Lz + Lz) (Lm^[k.1] v₀) =
          (((n : ℝ) * ((n : ℝ) + 1) : ℝ) : ℂ) • Lm^[k.1] v₀) := by
  classical
  let N := Nat.find hterm
  have hN_zero : Lm^[N] v₀ = 0 := Nat.find_spec hterm
  have hN_ne : N ≠ 0 := fun h0 ↦ hv₀_ne (by simpa [h0] using hN_zero)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN_ne
  change N = m + 1 at hm
  have hm_ne : Lm^[m] v₀ ≠ 0 := Nat.find_min hterm (by omega : m < N)
  have hlp := lp_iterate_lm_succ h_z_m h_p_m hv₀_z hv₀_p m
  rw [← hm, hN_zero, map_zero] at hlp
  have h2l : 2 * ℓ = (m : ℝ) :=
    sub_eq_zero.mp (Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp ((smul_eq_zero.mp hlp.symm).resolve_right hm_ne)).resolve_left
        (Nat.cast_ne_zero.mpr hN_ne)))
  rw [Complex.exp_eq_one_iff] at hsingle
  obtain ⟨z, hz⟩ := hsingle
  have h2piI : (2 : ℂ) * (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hlz_c : (ℓ : ℂ) * ((2 : ℂ) * (π : ℂ) * Complex.I) =
      (z : ℂ) * ((2 : ℂ) * (π : ℂ) * Complex.I) := by linear_combination hz
  have hlz : ℓ = (z : ℝ) :=
    Complex.ofReal_injective (by simpa using mul_right_cancel₀ h2piI hlz_c)
  have hz_nonneg : 0 ≤ z := by
    have : (0 : ℝ) ≤ (z : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast this
  have hl_eq : ℓ = (z.toNat : ℝ) := by
    rw [hlz]
    exact_mod_cast (Int.toNat_of_nonneg hz_nonneg).symm
  have hm_cast : (m : ℝ) = ((2 * z.toNat : ℕ) : ℝ) := by
    rw [← h2l, hl_eq]
    push_cast
    ring
  have hm_eq : m = 2 * z.toNat := Nat.cast_injective hm_cast
  have hN_eq : N = 2 * z.toNat + 1 := by omega
  have hlt_ne : ∀ k < 2 * z.toNat + 1, Lm^[k] v₀ ≠ 0 := fun k hk ↦
    Nat.find_min hterm (by omega : k < N)
  have hN_zero' : Lm^[2 * z.toNat + 1] v₀ = 0 := by
    rw [← hN_eq]
    exact hN_zero
  refine ⟨z.toNat, hl_eq, hN_zero', hlt_ne,
    linearIndependent_iterate_lm_of_ne_zero h_z_m hv₀_z hlt_ne, fun k ↦ ?_⟩
  simpa [hl_eq] using casimir_iterate_lm h_z_m h_p_m hv₀_z hv₀_p k.1

end AbstractLadder

/-! ### Section 4: Coordinate Integrality Requirement on the Sphere (Theorem 4.1) -/

private lemma natDegree_one_sub_X_sq_pow (n : ℕ) :
    ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ n).natDegree = 2 * n ∧
      ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ n).leadingCoeff = (-1 : ℝ) ^ n := by
  have hbase_deg : (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := by
    have h1 : (Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := Polynomial.natDegree_X_pow 2
    rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp),
      Polynomial.natDegree_neg, h1]
  have hbase_lc : (1 - Polynomial.X ^ 2 : Polynomial ℝ).leadingCoeff = -1 := by
    rw [Polynomial.leadingCoeff, hbase_deg]
    simp [Polynomial.coeff_one]
  exact ⟨by rw [Polynomial.natDegree_pow, hbase_deg, mul_comm],
    by rw [Polynomial.leadingCoeff_pow, hbase_lc]⟩

private lemma iterate_deriv_one_sub_sq_nat_eq (n k : ℕ) :
    deriv^[k] (fun x : ℝ ↦ (1 - x ^ 2) ^ (n : ℝ)) =
      fun x : ℝ ↦
        (Polynomial.derivative^[k] ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ n)).eval x := by
  have heq : (fun x : ℝ ↦ (1 - x ^ 2) ^ (n : ℝ)) =
      fun x : ℝ ↦ ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ n).eval x := by
    ext x
    simp [Real.rpow_natCast]
  rw [heq, iterate_deriv_poly_eval]

private lemma loweredSectoralMode_nat_eq_zero_of_gt (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (φ : ℝ) :
    loweredSectoralMode (n : ℝ) (2 * n + 1) θ φ = 0 := by
  rw [loweredSectoralMode_eq_rodrigues (n : ℝ) (2 * n + 1) hθ φ, rodriguesProfile_def,
    iterate_deriv_one_sub_sq_nat_eq]
  have hdeg : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ n).natDegree < 2 * n + 1 := by
    rw [(natDegree_one_sub_X_sq_pow n).1]
    omega
  rw [Polynomial.iterate_derivative_eq_zero hdeg]
  simp

private lemma exists_loweredSectoralMode_nat_ne_zero (n : ℕ) {k : ℕ} (hk : k < 2 * n + 1) :
    ∃ θ ∈ Set.Ioo 0 π, loweredSectoralMode (n : ℝ) k θ 0 ≠ 0 := by
  let p : Polynomial ℝ := (1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ n
  have hdeg : p.natDegree = 2 * n := (natDegree_one_sub_X_sq_pow n).1
  have hlc : p.leadingCoeff = (-1 : ℝ) ^ n := (natDegree_one_sub_X_sq_pow n).2
  have hq_ne : Polynomial.derivative^[k] p ≠ 0 := by
    intro hzero
    have hcoeff : (Polynomial.derivative^[k] p).coeff (2 * n - k) = 0 := by
      rw [hzero, Polynomial.coeff_zero]
    rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel (by omega : k ≤ 2 * n),
      ← hdeg, Polynomial.coeff_natDegree, hlc, hdeg, nsmul_eq_mul] at hcoeff
    have hdesc : (2 * n).descFactorial k ≠ 0 :=
      mt Nat.descFactorial_eq_zero_iff_lt.mp (by omega)
    have hmul : ((2 * n).descFactorial k : ℝ) * (-1 : ℝ) ^ n ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hdesc) (pow_ne_zero n (by norm_num))
    exact hmul hcoeff
  obtain ⟨x, hx, hxeval⟩ := exists_mem_Ioo_eval_ne_zero hq_ne
  have hθ := arccos_mem_Ioo_of_mem_Ioo hx
  refine ⟨Real.arccos x, hθ, ?_⟩
  rw [loweredSectoralMode_eq_rodrigues (n : ℝ) k hθ 0, rodriguesProfile_def,
    iterate_deriv_one_sub_sq_nat_eq, Real.cos_arccos (le_of_lt hx.1) (le_of_lt hx.2)]
  have hpow_ne : Real.sin (Real.arccos x) ^ ((k : ℝ) - (n : ℝ)) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) _)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hpow_ne hxeval))
    (Complex.exp_ne_zero _)

private lemma not_half_int_eq_poly (n : ℕ) (P : Polynomial ℝ)
    (hP : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, (1 - x ^ 2) ^ ((n : ℝ) + 1 / 2) = P.eval x) : False := by
  have hpoly : P ^ 2 = (1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (2 * n + 1) := by
    refine polynomial_eq_of_eqOn_Ioo fun x hx ↦ ?_
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hexp : ((n : ℝ) + 1 / 2) * (2 : ℕ) = ((2 * n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [Polynomial.eval_pow, ← hP x hx, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le,
      hexp, Real.rpow_natCast]
    simp
  have hbase_fac : (1 - Polynomial.X ^ 2 : Polynomial ℝ) =
      (-1) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) := by
    simp only [map_one]
    ring
  have hfac : (1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (2 * n + 1) =
      (-1 : Polynomial ℝ) ^ (2 * n + 1) *
        (Polynomial.X - Polynomial.C 1) ^ (2 * n + 1) *
        (Polynomial.X + Polynomial.C 1) ^ (2 * n + 1) := by
    rw [hbase_fac, mul_pow, mul_pow]
  have hrhs_ne : (1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (2 * n + 1) ≠ 0 := fun h0 ↦ by
    have hval := congrArg (Polynomial.eval 0) h0
    norm_num at hval
  have hP_ne : P ≠ 0 := fun h0 ↦ hrhs_ne (by rw [← hpoly, h0, zero_pow (by norm_num)])
  have hmul_lhs :
      Polynomial.rootMultiplicity 1 (P ^ 2) = 2 * Polynomial.rootMultiplicity 1 P := by
    rw [pow_two, Polynomial.rootMultiplicity_mul (mul_ne_zero hP_ne hP_ne), two_mul]
  have hunit_ne : (-1 : Polynomial ℝ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hxsub_ne : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (2 * n + 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1)
  have hxadd_ne : (Polynomial.X + Polynomial.C (1 : ℝ)) ^ (2 * n + 1) ≠ 0 := fun h0 ↦ by
    have hval := congrArg (Polynomial.eval 1) h0
    norm_num at hval
  have hrm_unit : Polynomial.rootMultiplicity 1 ((-1 : Polynomial ℝ) ^ (2 * n + 1)) = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot.def])
  have hrm_add : Polynomial.rootMultiplicity 1
      ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ (2 * n + 1)) = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by
      simp only [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      norm_num)
  have hmul_rhs : Polynomial.rootMultiplicity 1
      ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ (2 * n + 1)) = 2 * n + 1 := by
    have hprod_ne := mul_ne_zero (mul_ne_zero hunit_ne hxsub_ne) hxadd_ne
    rw [hfac, Polynomial.rootMultiplicity_mul hprod_ne,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hunit_ne hxsub_ne),
      hrm_unit, Polynomial.rootMultiplicity_X_sub_C_pow, hrm_add, zero_add, add_zero]
  have heq_rm : 2 * Polynomial.rootMultiplicity 1 P = 2 * n + 1 := by
    rw [← hmul_lhs, hpoly, hmul_rhs]
  omega

/-- Coordinate Integrality Requirement (Theorem 4.1, first form): for $\nu \ge 0$, the iterated
lowering chain $(L_-)^k \psi_\nu$ terminates on $(0, \pi) \times \mathbb{R}$ if and only if
$\nu$ is a non-negative integer. -/
theorem loweredSectoralMode_terminates_iff {ν : ℝ} (hν : 0 ≤ ν) :
    (∃ N : ℕ, ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ, loweredSectoralMode ν N θ φ = 0) ↔
      ∃ n : ℕ, ν = n := by
  constructor
  · intro hterm
    classical
    let N := Nat.find hterm
    have hN_zero : ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ, loweredSectoralMode ν N θ φ = 0 :=
      Nat.find_spec hterm
    have hN_ne : N ≠ 0 := by
      intro h0
      have hpi2 : π / 2 ∈ Set.Ioo 0 π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hzero := hN_zero (π / 2) hpi2 0
      rw [h0, loweredSectoralMode_zero] at hzero
      exact sectoralMode_ne_zero ν hpi2 0 hzero
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN_ne
    change N = m + 1 at hm
    have hm_not : ¬ ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ, loweredSectoralMode ν m θ φ = 0 :=
      Nat.find_min hterm (by omega : m < N)
    push Not at hm_not
    obtain ⟨θ₀, hθ₀, φ₀, hne⟩ := hm_not
    have hlp_zero : angularLPlus (loweredSectoralMode ν (m + 1)) θ₀ φ₀ = 0 := by
      rw [← hm, angularLPlus_congr_polar hθ₀ hN_zero, angularLPlus_zero]
    rw [angularLPlus_loweredSectoralMode_succ ν m hθ₀ φ₀] at hlp_zero
    have h2ν : 2 * ν = (m : ℝ) :=
      sub_eq_zero.mp (Complex.ofReal_eq_zero.mp
        ((mul_eq_zero.mp ((mul_eq_zero.mp hlp_zero).resolve_right hne)).resolve_left
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))))
    rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · refine ⟨n, ?_⟩
      push_cast at h2ν
      linarith
    · exfalso
      have hν_half : ν = (n : ℝ) + 1 / 2 := by
        push_cast at h2ν
        linarith
      have hderiv_zero : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
          deriv^[N] (fun t : ℝ ↦ (1 - t ^ 2) ^ ν) x = 0 := by
        intro x hx
        have hθ := arccos_mem_Ioo_of_mem_Ioo hx
        have hval := hN_zero (Real.arccos x) hθ 0
        rw [loweredSectoralMode_eq_rodrigues ν N hθ 0, rodriguesProfile_def,
          Real.cos_arccos (le_of_lt hx.1) (le_of_lt hx.2)] at hval
        have hprof := Complex.ofReal_eq_zero.mp
          ((mul_eq_zero.mp hval).resolve_right (Complex.exp_ne_zero _))
        exact (mul_eq_zero.mp hprof).resolve_left
          (ne_of_gt (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) _))
      have hdiff : ∀ j < N,
          DifferentiableOn ℝ (deriv^[j] (fun t : ℝ ↦ (1 - t ^ 2) ^ ν)) (Set.Ioo (-1 : ℝ) 1) :=
        fun j _ x hx ↦ ((contDiffAt_iterate_deriv_one_sub_sq_rpow ν j 1 hx).differentiableAt
          (by norm_num)).differentiableWithinAt
      obtain ⟨P, hP⟩ := eq_poly_of_iterate_deriv_eq_zero_on_Ioo N hdiff hderiv_zero
      exact not_half_int_eq_poly n P (hν_half ▸ hP)
  · rintro ⟨n, rfl⟩
    exact ⟨2 * n + 1, fun _ hθ φ ↦ loweredSectoralMode_nat_eq_zero_of_gt n hθ φ⟩

/-- Coordinate Integrality Requirement (Theorem 4.1):
1. For $\nu \ge 0$, the lowering chain terminates if and only if $\nu = n \in \mathbb{N}$.
2. For $\nu = n \in \mathbb{N}$, the chain has exact length $2n + 1$: the first $2n + 1$ modes
   are nonzero, linearly independent eigenfunctions of $\mathrm{L}^2$ (eigenvalue $n(n+1)$) and
   $L_z$ (eigenvalues $n - k$), and the $(2n + 1)$-th mode vanishes identically.
3. For $\nu \ge 0$ not in $\mathbb{N}$, every mode $(L_-)^k \psi_\nu$ is nonzero and the full
   sequence $\{ (L_-)^k \psi_\nu \}_{k \in \mathbb{N}}$ is infinitely linearly independent. -/
theorem theorem_integrality_requirement {ν : ℝ} (hν : 0 ≤ ν) :
    ((∃ N : ℕ, ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ, loweredSectoralMode ν N θ φ = 0) ↔
      ∃ n : ℕ, ν = n) ∧
    (∀ n : ℕ, ν = n →
      (∀ k < 2 * n + 1, ∃ θ ∈ Set.Ioo 0 π, loweredSectoralMode ν k θ 0 ≠ 0) ∧
      (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ, loweredSectoralMode ν (2 * n + 1) θ φ = 0) ∧
      LinearIndependent ℂ
        (fun k : Fin (2 * n + 1) ↦ fun p : Set.Ioo (0 : ℝ) π × ℝ ↦
          loweredSectoralMode ν k.1 p.1.1 p.2) ∧
      (∀ k : Fin (2 * n + 1), ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
        angularCasimir (loweredSectoralMode ν k.1) θ φ =
          (((n : ℝ) * ((n : ℝ) + 1) : ℝ) : ℂ) * loweredSectoralMode ν k.1 θ φ ∧
        angularLz (loweredSectoralMode ν k.1) θ φ =
          (((n : ℝ) - (k.1 : ℝ) : ℝ) : ℂ) * loweredSectoralMode ν k.1 θ φ)) ∧
    ((¬ ∃ n : ℕ, ν = n) →
      (∀ k : ℕ, ∃ θ ∈ Set.Ioo 0 π, loweredSectoralMode ν k θ 0 ≠ 0) ∧
      LinearIndependent ℂ
        (fun k : ℕ ↦ fun p : Set.Ioo (0 : ℝ) π × ℝ ↦ loweredSectoralMode ν k p.1.1 p.2)) := by
  refine ⟨loweredSectoralMode_terminates_iff hν, ?_, ?_⟩
  · rintro n rfl
    refine ⟨fun k hk ↦ exists_loweredSectoralMode_nat_ne_zero n hk,
      fun _ hθ φ ↦ loweredSectoralMode_nat_eq_zero_of_gt n hθ φ, ?_,
      fun k θ hθ φ ↦ ⟨angularCasimir_loweredSectoralMode (n : ℝ) k.1 hθ φ,
        angularLz_loweredSectoralMode (n : ℝ) k.1 hθ φ⟩⟩
    have heq : (fun k : Fin (2 * n + 1) ↦ fun p : Set.Ioo (0 : ℝ) π × ℝ ↦
          loweredSectoralMode (n : ℝ) k.1 p.1.1 p.2) =
        (fun k : Fin (2 * n + 1) ↦ fun p : Set.Ioo (0 : ℝ) π × ℝ ↦
          ((rodriguesProfile (n : ℝ) k.1 p.1.1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((n : ℝ) - (k.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ))) := by
      ext k p
      rw [loweredSectoralMode_eq_rodrigues (n : ℝ) k.1 p.1.2 p.2]
      simp only [Complex.ofReal_sub, Complex.ofReal_natCast]
    rw [heq]
    refine linearIndependent_exp_modes
      (fun k : Fin (2 * n + 1) ↦ (n : ℝ) - (k.1 : ℝ))
      (fun i j hij ↦ Fin.ext (Nat.cast_injective (by linarith : (i.1 : ℝ) = (j.1 : ℝ))))
      (fun k θ ↦ ((rodriguesProfile (n : ℝ) k.1 θ : ℝ) : ℂ)) fun k ↦ ?_
    obtain ⟨θ, hθ, hne⟩ := exists_loweredSectoralMode_nat_ne_zero n k.2
    rw [loweredSectoralMode_eq_rodrigues (n : ℝ) k.1 hθ 0] at hne
    exact ⟨θ, hθ, left_ne_zero_of_mul hne⟩
  · intro hnot
    have hall : ∀ k : ℕ, ∃ θ ∈ Set.Ioo 0 π, loweredSectoralMode ν k θ 0 ≠ 0 := by
      intro k
      by_contra hzero
      push Not at hzero
      have hterm : ∃ N : ℕ, ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ, loweredSectoralMode ν N θ φ = 0 := by
        refine ⟨k, fun θ hθ φ ↦ ?_⟩
        have h0 := hzero θ hθ
        rw [loweredSectoralMode_eq_rodrigues ν k hθ 0] at h0
        have hprof := (mul_eq_zero.mp h0).resolve_right (Complex.exp_ne_zero _)
        rw [loweredSectoralMode_eq_rodrigues ν k hθ φ, hprof, zero_mul]
      exact hnot ((loweredSectoralMode_terminates_iff hν).mp hterm)
    refine ⟨hall, ?_⟩
    have heq : (fun k : ℕ ↦ fun p : Set.Ioo (0 : ℝ) π × ℝ ↦ loweredSectoralMode ν k p.1.1 p.2) =
        (fun k : ℕ ↦ fun p : Set.Ioo (0 : ℝ) π × ℝ ↦
          ((rodriguesProfile ν k p.1.1 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((ν - (k : ℝ) : ℝ) : ℂ) * (p.2 : ℂ))) := by
      ext k p
      rw [loweredSectoralMode_eq_rodrigues ν k p.1.2 p.2]
      simp only [Complex.ofReal_sub, Complex.ofReal_natCast]
    rw [heq]
    refine linearIndependent_exp_modes
      (fun k : ℕ ↦ ν - (k : ℝ))
      (fun i j hij ↦ Nat.cast_injective (by linarith : (i : ℝ) = (j : ℝ)))
      (fun k θ ↦ ((rodriguesProfile ν k θ : ℝ) : ℂ)) fun k ↦ ?_
    obtain ⟨θ, hθ, hne⟩ := hall k
    rw [loweredSectoralMode_eq_rodrigues ν k hθ 0] at hne
    exact ⟨θ, hθ, left_ne_zero_of_mul hne⟩

/-! ### Section 5: Integer Spherical Harmonic Ladder and Zonal Legendre Bridge -/

private lemma sphericalHarmonicMode_proportional_lowered_aux (ℓ : ℕ) :
    ∀ k : ℕ, k ≤ 2 * ℓ →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
        sphericalHarmonicMode ℓ ((ℓ : ℤ) - (k : ℤ)) θ φ =
          c * loweredSectoralMode (ℓ : ℝ) k θ φ := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa [loweredSectoralMode_zero] using
      sphericalHarmonicMode_highest_eq_const_mul_sectoralMode ℓ
  | succ k ih =>
    intro hk
    obtain ⟨c, hc_ne, hc⟩ := ih (by omega)
    have hrad_pos : 0 < (ℓ : ℝ) * ((ℓ : ℝ) + 1) -
        (((ℓ : ℤ) - (k : ℤ) : ℤ) : ℝ) * ((((ℓ : ℤ) - (k : ℤ) : ℤ) : ℝ) - 1) := by
      have hfac : (ℓ : ℝ) * ((ℓ : ℝ) + 1) -
          (((ℓ : ℤ) - (k : ℤ) : ℤ) : ℝ) * ((((ℓ : ℤ) - (k : ℤ) : ℤ) : ℝ) - 1) =
          ((k : ℝ) + 1) * (2 * (ℓ : ℝ) - (k : ℝ)) := by
        push_cast
        ring
      rw [hfac]
      have hk2 : (0 : ℝ) < 2 * (ℓ : ℝ) - (k : ℝ) := by
        have hlt : (k : ℝ) < (2 * ℓ : ℕ) := by exact_mod_cast (show k < 2 * ℓ by omega)
        push_cast at hlt
        linarith
      exact mul_pos (by positivity) hk2
    let s : ℂ := ((Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) -
      (((ℓ : ℤ) - (k : ℤ) : ℤ) : ℝ) * ((((ℓ : ℤ) - (k : ℤ) : ℤ) : ℝ) - 1)) : ℝ) : ℂ)
    have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hrad_pos))
    refine ⟨s⁻¹ * c, mul_ne_zero (inv_ne_zero hs_ne) hc_ne, fun θ hθ φ ↦ ?_⟩
    have hlm := angularLMinus_sphericalHarmonicMode (ℓ := ℓ) (m := (ℓ : ℤ) - (k : ℤ))
      (by omega) hθ φ
    rw [angularLMinus_congr_polar hθ hc, angularLMinus_const_mul, ← loweredSectoralMode_succ,
      show (ℓ : ℤ) - (k : ℤ) - 1 = (ℓ : ℤ) - ((k + 1 : ℕ) : ℤ) by omega] at hlm
    have hmul := congrArg (fun z : ℂ ↦ s⁻¹ * z) hlm.symm
    dsimp only [s] at hmul ⊢
    rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul, ← mul_assoc] at hmul
    exact hmul

/-- Ladder construction of integer spherical harmonics: for every $\ell \in \mathbb{N}$ and
$|m| \le \ell$, $Y_\ell^m$ is a nonzero constant multiple of $(L_-)^{\ell - m} \psi_\ell$ on
$(0, \pi) \times \mathbb{R}$. -/
theorem sphericalHarmonicMode_proportional_loweredSectoralMode (ℓ : ℕ) {m : ℤ}
    (hm : |m| ≤ (ℓ : ℤ)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
      sphericalHarmonicMode ℓ m θ φ =
        c * loweredSectoralMode (ℓ : ℝ) ((ℓ : ℤ) - m).toNat θ φ := by
  have hk_le : ((ℓ : ℤ) - m).toNat ≤ 2 * ℓ := by
    have hlo := neg_le_of_abs_le hm
    omega
  have hk_eq : (ℓ : ℤ) - (((ℓ : ℤ) - m).toNat : ℤ) = m := by
    have hhi := le_of_abs_le hm
    omega
  obtain ⟨c, hc_ne, hc⟩ :=
    sphericalHarmonicMode_proportional_lowered_aux ℓ ((ℓ : ℤ) - m).toNat hk_le
  refine ⟨c, hc_ne, fun θ hθ φ ↦ ?_⟩
  have h := hc θ hθ φ
  rw [hk_eq] at h
  exact h

/-- Zonal construction and Legendre bridge: $(L_-)^\ell \psi_\ell$ is a nonzero constant multiple
of the Legendre polynomial $P_\ell(\cos\theta)$ on $(0, \pi) \times \mathbb{R}$. -/
theorem zonal_loweredSectoralMode_eq_legendre (ℓ : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
      loweredSectoralMode (ℓ : ℝ) ℓ θ φ =
        c * (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ) := by
  obtain ⟨c₁, hc₁_ne, hc₁⟩ :=
    sphericalHarmonicMode_proportional_loweredSectoralMode ℓ (m := 0) (by simp)
  have hnorm_pos : 0 < Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) :=
    Real.sqrt_pos.mpr (div_pos (by positivity) (by linarith [Real.pi_pos]))
  refine ⟨c₁⁻¹ * ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) : ℝ) : ℂ),
    mul_ne_zero (inv_ne_zero hc₁_ne) (Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)),
    fun θ hθ φ ↦ ?_⟩
  have hval := hc₁ θ hθ φ
  simp only [sub_zero, Int.toNat_natCast] at hval
  rw [sphericalHarmonicMode_def, SphericalHarmonic.sphericalHarmonic_zero_right] at hval
  have hmul := congrArg (fun z : ℂ ↦ c₁⁻¹ * z) hval.symm
  rw [← mul_assoc, inv_mul_cancel₀ hc₁_ne, one_mul, Complex.ofReal_mul, ← mul_assoc] at hmul
  exact hmul

/-! ### Section 6: Continuous Tesseral Diagonal Construction -/

private lemma exists_poly_iterate_deriv_add :
    ∀ k : ℕ, ∀ α : ℝ, 0 < α →
      ∃ P : Polynomial ℝ, P.eval 1 ≠ 0 ∧
        ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
          deriv^[k] (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + (k : ℝ))) x =
            (1 - x ^ 2) ^ α * P.eval x := by
  intro k
  induction k with
  | zero =>
    intro α _
    exact ⟨1, by simp, fun x _ ↦ by simp⟩
  | succ k ih =>
    intro α hα
    obtain ⟨Q, hQ1, hQ⟩ := ih (α + 1) (by linarith)
    let P : Polynomial ℝ :=
      -Polynomial.C (2 * (α + 1)) * Polynomial.X * Q +
        (1 - Polynomial.X ^ 2) * Polynomial.derivative Q
    refine ⟨P, ?_, ?_⟩
    · simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow]
      simpa using mul_ne_zero (show -(2 * (α + 1)) ≠ 0 by linarith) hQ1
    · intro x hx
      have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hfun_eq : (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + ((k + 1 : ℕ) : ℝ))) =
          fun t : ℝ ↦ (1 - t ^ 2) ^ ((α + 1) + (k : ℝ)) := by
        ext t
        congr 1
        push_cast
        ring
      rw [hfun_eq, Function.iterate_succ_apply']
      have hev : deriv^[k] (fun t : ℝ ↦ (1 - t ^ 2) ^ ((α + 1) + (k : ℝ))) =ᶠ[𝓝 x]
          fun t : ℝ ↦ (1 - t ^ 2) ^ (α + 1) * Q.eval t := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        exact hQ t ht
      rw [hev.deriv_eq]
      have hd_base : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
        exact h.congr_deriv (by ring)
      have hd_pow : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + 1))
          ((α + 1) * (1 - x ^ 2) ^ α * (-2 * x)) x :=
        (hd_base.rpow_const (p := α + 1) (Or.inl (ne_of_gt hpos))).congr_deriv (by
          rw [add_sub_cancel_right]
          ring)
      rw [(hd_pow.fun_mul (Polynomial.hasDerivAt Q x)).deriv]
      have hrpow : (1 - x ^ 2) ^ (α + 1) = (1 - x ^ 2) ^ α * (1 - x ^ 2) := by
        rw [Real.rpow_add hpos, Real.rpow_one]
      rw [hrpow]
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow]
      ring

/-- Polynomial factorization of the continuous tesseral diagonal profile: for any real $m > 0$
and $k \in \mathbb{N}$, there exists a nonzero polynomial $P \in \mathbb{R}[x]$ such that
`rodriguesProfile (m + k) k θ = (sin θ)^m * P(cos θ)` on $\theta \in (0, \pi)$. -/
theorem exists_poly_rodriguesProfile_add (m : ℝ) (hm : 0 < m) (k : ℕ) :
    ∃ P : Polynomial ℝ, P ≠ 0 ∧ ∀ θ ∈ Set.Ioo 0 π,
      rodriguesProfile (m + (k : ℝ)) k θ = Real.sin θ ^ m * P.eval (Real.cos θ) := by
  obtain ⟨P, hP1, hP⟩ := exists_poly_iterate_deriv_add k m hm
  refine ⟨P, fun h0 ↦ hP1 (by rw [h0, Polynomial.eval_zero]), fun θ hθ ↦ ?_⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [rodriguesProfile_def, hP (Real.cos θ) (cos_mem_Ioo_of_mem_Ioo hθ)]
  have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hsq, ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin_pos.le, ← mul_assoc,
    ← Real.rpow_add hsin_pos]
  congr 2
  norm_num
  ring

/-- Regularity and spectral properties of the continuous tesseral diagonal modes
$(L_-)^k \psi_{m + k}$ for any real $m > 0$ and $k \in \mathbb{N}$: the mode is nonzero,
regular (vanishing) at both poles $\theta \to 0^+$ and $\theta \to \pi^-$, and satisfies the
exact $L_z$ and Casimir eigenvalue equations with parameters $m$ and $\nu = m + k$. -/
theorem loweredSectoralMode_tesseral_regular {m : ℝ} (hm : 0 < m) (k : ℕ) :
    (∃ θ ∈ Set.Ioo 0 π, loweredSectoralMode (m + (k : ℝ)) k θ 0 ≠ 0) ∧
    Filter.Tendsto (fun θ ↦ rodriguesProfile (m + (k : ℝ)) k θ) (𝓝[>] 0) (𝓝 0) ∧
    Filter.Tendsto (fun θ ↦ rodriguesProfile (m + (k : ℝ)) k θ) (𝓝[<] π) (𝓝 0) ∧
    (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
      angularLz (loweredSectoralMode (m + (k : ℝ)) k) θ φ =
        (m : ℂ) * loweredSectoralMode (m + (k : ℝ)) k θ φ) ∧
    (∀ θ ∈ Set.Ioo 0 π, ∀ φ : ℝ,
      angularCasimir (loweredSectoralMode (m + (k : ℝ)) k) θ φ =
        (((m + (k : ℝ)) * (m + (k : ℝ) + 1) : ℝ) : ℂ) *
          loweredSectoralMode (m + (k : ℝ)) k θ φ) := by
  obtain ⟨P, hP_ne, hP⟩ := exists_poly_rodriguesProfile_add m hm k
  refine ⟨?_, ?_, ?_,
    fun θ hθ φ ↦ by simpa using angularLz_loweredSectoralMode (m + (k : ℝ)) k hθ φ,
    fun θ hθ φ ↦ angularCasimir_loweredSectoralMode (m + (k : ℝ)) k hθ φ⟩
  · obtain ⟨x, hx, hxP⟩ := exists_mem_Ioo_eval_ne_zero hP_ne
    have hθ := arccos_mem_Ioo_of_mem_Ioo hx
    refine ⟨Real.arccos x, hθ, ?_⟩
    rw [loweredSectoralMode_eq_rodrigues (m + (k : ℝ)) k hθ 0, hP _ hθ,
      Real.cos_arccos (le_of_lt hx.1) (le_of_lt hx.2)]
    exact mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero
        (ne_of_gt (Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) m)) hxP))
      (Complex.exp_ne_zero _)
  · have hlim : Filter.Tendsto (fun θ : ℝ ↦ Real.sin θ ^ m * P.eval (Real.cos θ))
        (𝓝[>] 0) (𝓝 (0 * P.eval (Real.cos 0))) :=
      (tendsto_sin_rpow_zero hm).mul
        (((P.continuous.comp Real.continuous_cos).tendsto 0).mono_left nhdsWithin_le_nhds)
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
    exact (hP θ hθ).symm
  · have hlim : Filter.Tendsto (fun θ : ℝ ↦ Real.sin θ ^ m * P.eval (Real.cos θ))
        (𝓝[<] π) (𝓝 (0 * P.eval (Real.cos π))) :=
      (tendsto_sin_rpow_pi hm).mul
        (((P.continuous.comp Real.continuous_cos).tendsto π).mono_left nhdsWithin_le_nhds)
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with θ hθ
    exact (hP θ hθ).symm

/-- Explicit $k = 1$ tesseral diagonal Rodrigues profile:
`rodriguesProfile (m + 1) 1 θ = -2 (m + 1) cos θ (sin θ)^m` on $\theta \in (0, \pi)$. -/
theorem rodriguesProfile_add_one (m : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    rodriguesProfile (m + 1) 1 θ = -2 * (m + 1) * Real.cos θ * Real.sin θ ^ m := by
  have hlm := angularLMinus_sectoralMode (m + 1) hθ 0
  have hrod := loweredSectoralMode_eq_rodrigues (m + 1) 1 hθ 0
  rw [loweredSectoralMode_succ, loweredSectoralMode_zero] at hrod
  have hEq := hrod.symm.trans hlm
  simp only [Nat.cast_one, add_sub_cancel_right, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one] at hEq
  exact Complex.ofReal_injective hEq

end Papers.arxiv_2512_20119
